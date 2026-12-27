#!/usr/bin/env python3
"""
Cross-Platform Custom Minecraft Launcher
  - Step 1: Full Client Launching Support (vanilla, fabric, forge, neoforge, quilt, custom)
  - Step 2: Full Server Launching Support (vanilla, fabric, forge, neoforge, spigot, paper, arclight, custom)
            + Opt-In Port Forwarding (UPnP IGD / NAT-PMP) & Port Tunneling (playit, bore, ngrok, cloudflared, ssh)
  - Step 3: Multi-Source Content Installation (mods, datapacks, resourcepacks, shaderpacks,
            server plugins, modpacks, and data+resourcepack combos) from Modrinth, CurseForge,
            Hangar (PaperMC), Spiget (SpigotMC), GitHub Releases, direct URLs, and local files
  - Step 4: Multi-Source Content Search, Filtering, Sorting, Detailed Inspection, and
            Interactive / Direct Installation from Search Results
  - Step 5: Dedicated CLI with Subcommands, Saved Client/Server Profiles, Auth/Version/Cache
            Management, Environment Diagnostics (`doctor`), and Interactive CLI Shell (`shell`)
  - Step 6: Interactive Full-Screen TUI (`tui`) using `blessed` if installed, with an automatic
            zero-dependency pure-stdlib cross-platform ANSI fallback
  - Step 7: Desktop GUI (`gui`) using `pygame` if installed, with an automatic zero-dependency
            `tkinter` fallback and graceful handling for headless environments

Uses ONLY the Python standard library (Python 3.8+); optionally uses `blessed` (TUI) or `pygame` (GUI) if installed.
Works from Bash (Linux/macOS), Batch/CMD (Windows), and PowerShell.

Examples:
    # Launch the desktop GUI (Step 7: pygame primary, stdlib tkinter fallback)
    python fabric.py gui

    # Launch the full-screen TUI (Step 6)
    python fabric.py tui

    # Interactive step-by-step wizard (no arguments)
    python fabric.py

    # Dedicated CLI subcommands (Step 5)
    python fabric.py play -l fabric -v 1.21.4 -p ./instances/survival
    python fabric.py server -l paper -v 1.21.4 -d ./servers/smp --accept-eula --tunnel bore
    python fabric.py search sodium -t mod -l fabric -v 1.21.4 --sort downloads
    python fabric.py install modrinth:sodium modrinth:lithium -l fabric -v 1.21.4 -p ./instances/survival
    python fabric.py info modrinth:sodium
    python fabric.py list -p ./instances/survival
    python fabric.py remove sodium -p ./instances/survival
    python fabric.py profile create smp --server -l paper -v 1.21.4 --dir ./servers/smp
    python fabric.py server smp --accept-eula
    python fabric.py modpack inspect ./pack.mrpack
    python fabric.py auth status
    python fabric.py versions paper 1.21.4
    python fabric.py cache info
    python fabric.py doctor
    python fabric.py shell

    # Legacy flat flags also remain 100% supported
    python fabric.py --loader fabric --mc-version 1.21.11
    python fabric.py --search sodium --content-type mod --loader fabric --mc-version 1.21.4
"""

from __future__ import annotations

import argparse
import atexit
import concurrent.futures
import datetime
import hashlib
import io
import ipaddress
import json
import os
import platform
import queue
import re
import shlex
import shutil
import socket
import stat
import struct
import subprocess
import sys
import tarfile
import tempfile
import textwrap
import threading
import time
import traceback
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import uuid
import webbrowser
import xml.etree.ElementTree as ET
from pathlib import Path
from zipfile import BadZipFile, ZIP_DEFLATED, ZipFile

if sys.version_info < (3, 8):
    sys.stderr.write(
        f"[ERROR] Python 3.8+ is required (detected "
        f"{sys.version_info.major}.{sys.version_info.minor}).\n"
    )
    sys.exit(1)


# ============================================================
# DEFAULT CONFIG & CONSTANTS
# ============================================================

DEFAULT_MC_DIR = Path.home() / ".minecraft"
DEFAULT_SERVER_DIR = Path.cwd() / "minecraft-server"
DEFAULT_MC_VERSION = "1.21.11"
DEFAULT_CLIENT_LOADER = "fabric"
DEFAULT_SERVER_LOADER = "paper"
DEFAULT_LOADER_VERSION = None
DEFAULT_SERVER_PORT = 25565

CLIENT_LOADERS = ("vanilla", "fabric", "forge", "neoforge", "quilt", "custom")
SERVER_LOADERS = (
    "vanilla",
    "fabric",
    "forge",
    "neoforge",
    "spigot",
    "paper",
    "arclight",
    "custom",
)
TUNNEL_PROVIDERS = ("playit", "bore", "ngrok", "cloudflared", "ssh", "custom")
ARCLIGHT_MOD_LOADERS = ("fabric", "neoforge", "forge")

CONTENT_TYPES = (
    "auto",
    "mod",
    "plugin",
    "resourcepack",
    "shaderpack",
    "datapack",
    "modpack",
    "combo",
)
INSTALL_SOURCES = (
    "auto",
    "modrinth",
    "curseforge",
    "hangar",
    "spiget",
    "github",
    "url",
    "local",
)
SEARCH_SOURCES = (
    "auto",
    "all",
    "modrinth",
    "curseforge",
    "hangar",
    "spiget",
    "github",
)
SEARCH_SORT_OPTIONS = (
    "relevance",
    "downloads",
    "follows",
    "updated",
    "newest",
    "name",
)
SIDE_FILTER_OPTIONS = ("any", "client", "server", "both")

# Optional custom Azure AD Client ID (only needed if overriding default Live flow)
DEFAULT_MS_CLIENT_ID = os.environ.get("MC_CLIENT_ID")
# Optional CurseForge API key for CurseForge .zip modpacks (fallback used if unset)
DEFAULT_CF_API_KEY = os.environ.get("CF_API_KEY")
DEFAULT_MODS_CACHE_DIR = Path(
    os.environ.get("MC_MODS_CACHE", str(Path.home() / ".mcmodscache"))
)

MIN_MEMORY = "512M"
MAX_MEMORY = "2G"
DEFAULT_JAVA_MAJOR = 21

LAUNCHER_VERSION = "2.5.0"
# PaperMC Fill v3 requires a descriptive User-Agent with contact/project URL
USER_AGENT = f"CustomMinecraftLauncher/{LAUNCHER_VERSION} (+https://github.com/custom-mc-launcher)"
HTTP_TIMEOUT = 30
DOWNLOAD_TIMEOUT = 120


# ============================================================
# ENDPOINT URLS
# ============================================================

MOJANG_MANIFEST_URL = "https://piston-meta.mojang.com/mc/game/version_manifest_v2.json"
MOJANG_RESOURCES_URL = "https://resources.download.minecraft.net"

FABRIC_META_URL = "https://meta.fabricmc.net/v2/versions/loader"
FABRIC_INSTALLER_META_URL = "https://meta.fabricmc.net/v2/versions/installer"
QUILT_META_URL = "https://meta.quiltmc.org/v3/versions/loader"

FORGE_PROMOS_URL = (
    "https://files.minecraftforge.net/net/minecraftforge/forge/promotions_slim.json"
)
FORGE_MAVEN_URL = "https://maven.minecraftforge.net/net/minecraftforge/forge"

NEOFORGE_VERSIONS_URL = (
    "https://maven.neoforged.net/api/maven/versions/releases/net/neoforged/neoforge"
)
NEOFORGE_MAVEN_URL = "https://maven.neoforged.net/releases/net/neoforged/neoforge"

PAPER_FILL_V3_URL = "https://fill.papermc.io/v3/projects/paper"
PAPER_API_V2_URL = "https://api.papermc.io/v2/projects/paper"

SPIGOT_BUILDTOOLS_URL = (
    "https://hub.spigotmc.org/jenkins/job/BuildTools/lastSuccessfulBuild/"
    "artifact/target/BuildTools.jar"
)
ARCLIGHT_RELEASES_URL = (
    "https://api.github.com/repos/IzzelAliz/Arclight/releases?per_page=40"
)
PLAYIT_LATEST_RELEASE_URL = (
    "https://api.github.com/repos/playit-cloud/playit-agent/releases/latest"
)
BORE_LATEST_RELEASE_URL = (
    "https://api.github.com/repos/ekzhang/bore/releases/latest"
)

MODRINTH_API_BASE = "https://api.modrinth.com/v2"
HANGAR_API_BASE = "https://hangar.papermc.io/api/v1"
SPIGET_API_BASE = "https://api.spiget.org/v2"
GITHUB_API_BASE = "https://api.github.com"

CURSEFORGE_CLASS_TO_TYPE = {
    5: "plugin",        # Bukkit Plugins
    6: "mod",           # Mods
    12: "resourcepack", # Resource Packs
    4471: "modpack",    # Modpacks
    6552: "shaderpack", # Shaders
    6945: "datapack",   # Data Packs
}

CONTENT_TYPE_TO_CF_CLASS = {
    "plugin": 5,
    "mod": 6,
    "resourcepack": 12,
    "modpack": 4471,
    "shaderpack": 6552,
    "datapack": 6945,
}

CURSEFORGE_SORT_FIELD_MAP = {
    "relevance": 1,   # Featured / Relevance
    "follows": 2,     # Popularity
    "updated": 3,     # LastUpdated
    "name": 4,        # Name
    "downloads": 6,   # TotalDownloads
    "newest": 11,     # ReleasedDate
}

MODRINTH_SORT_MAP = {
    "relevance": "relevance",
    "downloads": "downloads",
    "follows": "follows",
    "updated": "updated",
    "newest": "newest",
    "name": "relevance",  # Sorted client-side by title
}

HANGAR_SORT_MAP = {
    "relevance": None,
    "downloads": "-downloads",
    "follows": "-stars",
    "updated": "-updated",
    "newest": "-newest",
    "name": "name",
}

SPIGET_SORT_MAP = {
    "relevance": "-downloads",
    "downloads": "-downloads",
    "follows": "-likes",
    "updated": "-updateDate",
    "newest": "-releaseDate",
    "name": "+name",
}

CURSEFORGE_SECTION_TO_TYPE = {
    "mc-mods": "mod",
    "bukkit-plugins": "plugin",
    "texture-packs": "resourcepack",
    "shaders": "shaderpack",
    "data-packs": "datapack",
    "modpacks": "modpack",
    "customization": "combo",
}

CURSEFORGE_LOADER_ENUM = {
    "forge": 1,
    "fabric": 4,
    "quilt": 5,
    "neoforge": 6,
}

FALLBACK_MAVEN_REPOS = (
    "https://libraries.minecraft.net/",
    "https://maven.fabricmc.net/",
    "https://maven.quiltmc.org/repository/release/",
    "https://maven.minecraftforge.net/",
    "https://maven.neoforged.net/releases/",
    "https://repo1.maven.org/maven2/",
)

ADOPTIUM_API_TEMPLATE = "https://api.adoptium.net/v3/assets/latest/{major}/hotspot"

# Microsoft / Xbox Live / Minecraft Authentication Endpoints
LIVE_CLIENT_ID = "00000000441cc96b"
LIVE_DEVICE_CODE_URL = "https://login.live.com/oauth20_connect.srf"
LIVE_TOKEN_URL = "https://login.live.com/oauth20_token.srf"
LIVE_SCOPE = "service::user.auth.xboxlive.com::MBI_SSL"

MS_DEVICE_CODE_URL = "https://login.microsoftonline.com/consumers/oauth2/v2.0/devicecode"
MS_TOKEN_URL = "https://login.microsoftonline.com/consumers/oauth2/v2.0/token"
XBL_AUTH_URL = "https://user.auth.xboxlive.com/user/authenticate"
XSTS_AUTH_URL = "https://xsts.auth.xboxlive.com/xsts/authorize"
MC_LOGIN_URL = "https://api.minecraftservices.com/authentication/login_with_xbox"
MC_PROFILE_URL = "https://api.minecraftservices.com/minecraft/profile"

XSTS_ERROR_MESSAGES = {
    2148916233: (
        "This Microsoft account does not have an Xbox profile. "
        "Sign in at https://www.xbox.com to create one, then try again."
    ),
    2148916235: "Xbox Live is not available in your account's country/region.",
    2148916236: "This account requires adult verification on Xbox before signing in.",
    2148916237: "This account requires adult verification on Xbox before signing in.",
    2148916238: (
        "This account belongs to a minor (under 18) and must be added to a "
        "Microsoft Family group by an adult before signing in."
    ),
}


# ============================================================
# PATH, PLATFORM & SECURITY HELPERS
# ============================================================

def strip_quotes(value: str) -> str:
    """Strips surrounding whitespace and matching single/double quotes (drag-and-drop paths)."""
    cleaned = value.strip()
    if len(cleaned) >= 2 and cleaned[0] == cleaned[-1] and cleaned[0] in ("'", '"'):
        cleaned = cleaned[1:-1].strip()
    return cleaned


def resolve_path(path_str: str) -> Path:
    """
    Expands environment variables ($VAR, %VAR%), user home (~), and relative
    segments into a normalized absolute Path, stripping surrounding quotes
    from drag-and-drop paths in PowerShell/CMD/Bash.
    """
    cleaned = strip_quotes(path_str)
    expanded = os.path.expandvars(cleaned)
    return Path(expanded).expanduser().resolve()


def is_url(value: str) -> bool:
    """Returns True if value is an http:// or https:// URL."""
    parsed = urllib.parse.urlparse(strip_quotes(value))
    return parsed.scheme in ("http", "https") and bool(parsed.netloc)


def get_os_name() -> str:
    """Returns Mojang-style OS name: 'windows', 'osx', or 'linux'."""
    system = platform.system().lower()
    if system == "windows":
        return "windows"
    if system == "darwin":
        return "osx"
    return "linux"


def get_os_arch() -> str:
    """Returns normalized CPU architecture ('x86_64', 'arm64', 'x86', etc.)."""
    machine = platform.machine().lower()
    if machine in ("x86_64", "amd64"):
        return "x86_64"
    if machine in ("aarch64", "arm64"):
        return "arm64"
    if machine in ("i386", "i686", "x86"):
        return "x86"
    return machine


def get_adoptium_os_arch(java_major: int = DEFAULT_JAVA_MAJOR) -> tuple[str, str]:
    """Maps current OS & CPU architecture to Adoptium API query parameters."""
    system = platform.system().lower()
    machine = platform.machine().lower()

    if system == "windows":
        adoptium_os = "windows"
    elif system == "darwin":
        adoptium_os = "mac"
    elif system == "linux":
        adoptium_os = "linux"
    else:
        raise RuntimeError(
            f"Automatic Java download is not supported on OS '{system}'. "
            f"Install Java {java_major} manually and set JAVA_HOME or --java-path."
        )

    if machine in ("x86_64", "amd64"):
        adoptium_arch = "x64"
    elif machine in ("aarch64", "arm64"):
        adoptium_arch = "aarch64"
    else:
        raise RuntimeError(
            f"Automatic Java download is not supported on CPU '{machine}'. "
            f"Install Java {java_major} manually and set JAVA_HOME or --java-path."
        )

    return adoptium_os, adoptium_arch


def safe_join(base_dir: Path, relative_path: str) -> Path:
    """Safely joins relative_path under base_dir, preventing path traversal (Zip Slip)."""
    base_resolved = base_dir.resolve()
    target = (base_resolved / relative_path).resolve()
    try:
        target.relative_to(base_resolved)
    except ValueError as exc:
        raise ValueError(
            f"Unsafe path detected outside target directory: {relative_path}"
        ) from exc
    return target


def safe_chmod(path: Path, mode: int) -> None:
    """Attempts chmod on Unix without failing on filesystems that don't support it."""
    if get_os_name() == "windows":
        return
    try:
        path.chmod(mode)
    except OSError:
        pass


# ============================================================
# HTTP, HASHING & MODS CACHE HELPERS (~/.mcmodscache)
# ============================================================

def get_json(
    url: str,
    quiet: bool = False,
    headers: dict[str, str] | None = None,
):
    """Fetches and parses JSON from the specified URL using stdlib urllib."""
    if not quiet:
        print(f"[HTTP] {url}")
    req_headers = {"User-Agent": USER_AGENT, "Accept": "application/json"}
    if headers:
        req_headers.update(headers)
    request = urllib.request.Request(url, headers=req_headers)
    try:
        with urllib.request.urlopen(request, timeout=HTTP_TIMEOUT) as response:
            return json.loads(response.read().decode("utf-8"))
    except urllib.error.HTTPError as err:
        body = err.read().decode("utf-8", errors="replace")[:300]
        raise RuntimeError(f"HTTP {err.code} fetching {url}: {body}") from err
    except urllib.error.URLError as err:
        raise RuntimeError(f"Network error fetching {url}: {err.reason}") from err


def download(
    url: str,
    dest: Path,
    force: bool = False,
    quiet: bool = False,
) -> None:
    """
    Downloads a file from url to dest atomically via a temporary .part file.
    Skips download if dest already exists unless force=True.
    """
    dest = Path(dest)
    dest.parent.mkdir(parents=True, exist_ok=True)

    if dest.exists() and not force:
        return

    if not quiet:
        print(f"[DOWNLOAD] {url}")
        print(f"           -> {dest}")

    tmp_dest = dest.with_name(f"{dest.name}.{os.getpid()}.part")
    request = urllib.request.Request(
        url,
        headers={"User-Agent": USER_AGENT},
    )
    try:
        with urllib.request.urlopen(request, timeout=DOWNLOAD_TIMEOUT) as response:
            with open(tmp_dest, "wb") as f:
                while True:
                    chunk = response.read(1024 * 1024)
                    if not chunk:
                        break
                    f.write(chunk)
        os.replace(tmp_dest, dest)
    except Exception:
        if tmp_dest.exists():
            tmp_dest.unlink(missing_ok=True)
        raise


def compute_hash(file_path: Path, algo: str = "sha1") -> str:
    """Computes the lowercase hex digest of file_path using the given hash algorithm."""
    hasher = hashlib.new(algo)
    with open(file_path, "rb") as f:
        while True:
            chunk = f.read(1024 * 1024)
            if not chunk:
                break
            hasher.update(chunk)
    return hasher.hexdigest().lower()


def file_matches_hashes(file_path: Path, hashes: dict | None) -> bool:
    """Verifies file_path against sha512, sha256, or sha1 hashes."""
    if not file_path.is_file() or not hashes:
        return False

    for algo in ("sha512", "sha256", "sha1"):
        expected = hashes.get(algo)
        if expected:
            return compute_hash(file_path, algo) == str(expected).lower()
    return False


def url_to_mod_cache_path(
    url: str,
    dest: Path | None = None,
    cache_dir: Path | None = None,
) -> Path:
    """
    Maps a download URL to a deterministic, cross-platform cache file path:
        ~/.mcmodscache/<encoded_url>.<ext>

    Preserves the file extension (.jar, .zip, etc.) and safely truncates with a
    SHA-256 suffix when needed to stay well within Windows/macOS/Linux path limits.
    """
    cache_root = (cache_dir or DEFAULT_MODS_CACHE_DIR).expanduser().resolve()
    raw_url = url.strip()
    parsed = urllib.parse.urlparse(raw_url)
    url_path = urllib.parse.unquote(parsed.path)

    url_ext = Path(url_path).suffix
    dest_ext = dest.suffix if dest else ""
    ext = url_ext or dest_ext

    # Keep only short, valid extensions like .jar, .zip, .mrpack, .litemod
    if ext and (len(ext) > 12 or not re.fullmatch(r"\.[A-Za-z0-9_+-]+", ext)):
        ext = dest_ext if (dest_ext and len(dest_ext) <= 12) else ""

    base_url = raw_url
    if ext and base_url.lower().endswith(ext.lower()):
        base_url = base_url[: -len(ext)]

    # Percent-encode unsafe path chars (/, :, ?, *, etc.) while staying collision-free
    encoded = urllib.parse.quote(base_url, safe=".-_+~")

    # Guard against Windows 260-char MAX_PATH and Unix 255-byte filename limits
    max_by_path = max(64, 240 - len(str(cache_root)) - 1 - len(ext))
    max_base_len = min(190 - len(ext), max_by_path)
    if len(encoded) > max_base_len:
        digest = hashlib.sha256(raw_url.encode("utf-8")).hexdigest()[:16]
        keep = max(16, max_base_len - 17)
        encoded = f"{encoded[:keep]}_{digest}"

    if not ext:
        encoded = encoded.rstrip(". ")
    return cache_root / f"{encoded}{ext}"


def download_mod_cached(
    urls: list[str],
    dest: Path,
    hashes: dict | None = None,
    cache_dir: Path | None = None,
    quiet: bool = False,
) -> Path:
    """
    Downloads a mod or content file using the global ~/.mcmodscache/<url>.<ext> cache.
      1. If dest already exists and is valid, seeds the cache (if missing) and returns.
      2. Checks ~/.mcmodscache for any candidate URL; on a valid hit, copies to dest.
      3. On cache miss, downloads into ~/.mcmodscache, validates hashes, and copies to dest.
    """
    cache_root = (cache_dir or DEFAULT_MODS_CACHE_DIR).expanduser().resolve()
    cache_root.mkdir(parents=True, exist_ok=True)
    dest = Path(dest)

    # 1. Reuse existing destination file if already valid, and seed cache if absent
    if dest.is_file() and (
        file_matches_hashes(dest, hashes) if hashes else dest.stat().st_size > 0
    ):
        if urls:
            primary_cache = url_to_mod_cache_path(urls[0], dest=dest, cache_dir=cache_root)
            if not primary_cache.is_file():
                try:
                    shutil.copy2(dest, primary_cache)
                except OSError:
                    pass
        return dest

    # 2. Check ~/.mcmodscache before downloading from the network
    for url in urls:
        cache_path = url_to_mod_cache_path(url, dest=dest, cache_dir=cache_root)
        if not cache_path.is_file():
            continue
        is_valid = (
            file_matches_hashes(cache_path, hashes)
            if hashes
            else cache_path.stat().st_size > 0
        )
        if is_valid:
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(cache_path, dest)
            if not quiet:
                print(f"[MODS-CACHE] Hit: {dest.name} <- {cache_path.name}")
            return dest
        # Remove corrupted or stale cache entry
        cache_path.unlink(missing_ok=True)

    # 3. Cache miss: download into ~/.mcmodscache, verify, then copy into dest
    last_error: Exception | None = None
    for url in urls:
        cache_path = url_to_mod_cache_path(url, dest=dest, cache_dir=cache_root)
        try:
            download(url, cache_path, force=True, quiet=quiet)
            if hashes and not file_matches_hashes(cache_path, hashes):
                cache_path.unlink(missing_ok=True)
                raise RuntimeError(f"Hash mismatch after downloading {url}")
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(cache_path, dest)
            return dest
        except Exception as exc:
            last_error = exc
            if not quiet:
                print(f"[MODPACK] Download failed from {url}: {exc}")

    raise RuntimeError(
        f"Failed to download {dest.name} from all candidate URLs."
    ) from last_error


# ============================================================
# MICROSOFT / XBOX LIVE / MINECRAFT AUTHENTICATION
# ============================================================

def post_form(url: str, data: dict) -> tuple[int, dict]:
    """Sends an application/x-www-form-urlencoded POST and returns (status, json_dict)."""
    encoded = urllib.parse.urlencode(data).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=encoded,
        headers={
            "Content-Type": "application/x-www-form-urlencoded",
            "Accept": "application/json",
            "User-Agent": USER_AGENT,
        },
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=HTTP_TIMEOUT) as resp:
            return resp.status, json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as err:
        body = err.read().decode("utf-8", errors="replace")
        try:
            return err.code, json.loads(body)
        except json.JSONDecodeError:
            raise RuntimeError(f"HTTP {err.code} from {url}: {body[:300]}") from err
    except urllib.error.URLError as err:
        raise RuntimeError(f"Network error contacting {url}: {err.reason}") from err


def post_json(url: str, payload: dict) -> tuple[int, dict]:
    """Sends an application/json POST and returns (status, json_dict)."""
    encoded = json.dumps(payload).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=encoded,
        headers={
            "Content-Type": "application/json",
            "Accept": "application/json",
            "User-Agent": USER_AGENT,
        },
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=HTTP_TIMEOUT) as resp:
            return resp.status, json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as err:
        body = err.read().decode("utf-8", errors="replace")
        try:
            return err.code, json.loads(body)
        except json.JSONDecodeError:
            raise RuntimeError(f"HTTP {err.code} from {url}: {body[:300]}") from err
    except urllib.error.URLError as err:
        raise RuntimeError(f"Network error contacting {url}: {err.reason}") from err


def live_device_code_login() -> dict:
    """
    Runs Microsoft Live OAuth 2.0 Device Code flow (no Azure App registration needed).
    Opens the sign-in URL with the one-time code pre-filled and polls until approved.
    """
    status, data = post_form(
        LIVE_DEVICE_CODE_URL,
        {
            "scope": LIVE_SCOPE,
            "client_id": LIVE_CLIENT_ID,
            "response_type": "device_code",
        },
    )
    if status != 200 or "device_code" not in data:
        raise RuntimeError(f"Failed to start Microsoft Live login: {data}")

    verification_uri = data["verification_uri"]
    user_code = data["user_code"]
    prefilled_url = f"{verification_uri}?otc={urllib.parse.quote(user_code)}"

    print()
    print("=" * 60)
    print(" Microsoft Account Sign-In")
    print("=" * 60)
    print(f"  1. Open : {prefilled_url}")
    print(f"  2. Code : {user_code} (auto-filled via link above)")
    print("  Waiting for browser sign-in...")
    print()

    try:
        webbrowser.open(prefilled_url)
    except Exception:
        pass

    device_code = data["device_code"]
    interval = max(1, int(data.get("interval", 5)))
    deadline = time.time() + int(data.get("expires_in", 900))
    poll_url = f"{LIVE_TOKEN_URL}?client_id={LIVE_CLIENT_ID}"

    while time.time() < deadline:
        time.sleep(interval)
        code, token_data = post_form(
            poll_url,
            {
                "client_id": LIVE_CLIENT_ID,
                "device_code": device_code,
                "grant_type": "urn:ietf:params:oauth:grant-type:device_code",
            },
        )
        if code == 200 and token_data.get("access_token"):
            return token_data

        err = token_data.get("error")
        if err in ("authorization_pending", "pending"):
            continue
        if err == "slow_down":
            interval += 5
            continue
        if err:
            raise RuntimeError(
                f"Microsoft login failed: {token_data.get('error_description', err)}"
            )

    raise RuntimeError("Microsoft sign-in timed out. Please run again.")


def live_refresh_token(refresh_token: str) -> dict | None:
    """Refreshes a Microsoft Live token. Returns new token payload or None."""
    try:
        code, data = post_form(
            LIVE_TOKEN_URL,
            {
                "scope": LIVE_SCOPE,
                "client_id": LIVE_CLIENT_ID,
                "grant_type": "refresh_token",
                "refresh_token": refresh_token,
            },
        )
        return data if (code == 200 and data.get("access_token")) else None
    except Exception:
        return None


def ms_device_code_login(client_id: str) -> dict:
    """Runs Azure AD OAuth 2.0 Device Code flow when a custom --client-id is supplied."""
    status, data = post_form(
        MS_DEVICE_CODE_URL,
        {
            "client_id": client_id,
            "scope": "XboxLive.signin offline_access",
        },
    )
    if status != 200 or "device_code" not in data:
        desc = data.get("error_description") or str(data)
        raise RuntimeError(
            f"Failed to start Azure Microsoft login (check public client flow setting): {desc}"
        )

    verification_uri = data["verification_uri"]
    user_code = data["user_code"]

    print()
    print("=" * 60)
    print(" Microsoft Account Sign-In (Azure Client ID)")
    print("=" * 60)
    print(f"  1. Open : {verification_uri}")
    print(f"  2. Code : {user_code}")
    print("  Waiting for browser sign-in...")
    print()

    try:
        webbrowser.open(verification_uri)
    except Exception:
        pass

    device_code = data["device_code"]
    interval = max(1, int(data.get("interval", 5)))
    deadline = time.time() + int(data.get("expires_in", 900))

    while time.time() < deadline:
        time.sleep(interval)
        code, token_data = post_form(
            MS_TOKEN_URL,
            {
                "grant_type": "urn:ietf:params:oauth:grant-type:device_code",
                "client_id": client_id,
                "device_code": device_code,
            },
        )
        if code == 200 and token_data.get("access_token"):
            return token_data

        err = token_data.get("error")
        if err == "authorization_pending":
            continue
        if err == "slow_down":
            interval += 5
            continue
        raise RuntimeError(
            f"Microsoft login failed: {token_data.get('error_description', err)}"
        )

    raise RuntimeError("Microsoft sign-in timed out. Please try again.")


def ms_refresh_token(client_id: str, refresh_token: str) -> dict | None:
    """Refreshes an Azure AD Microsoft token. Returns new token payload or None."""
    try:
        code, data = post_form(
            MS_TOKEN_URL,
            {
                "client_id": client_id,
                "refresh_token": refresh_token,
                "grant_type": "refresh_token",
                "scope": "XboxLive.signin offline_access",
            },
        )
        return data if (code == 200 and data.get("access_token")) else None
    except Exception:
        return None


def exchange_ms_for_minecraft(ms_access_token: str, use_d_prefix: bool = False) -> dict:
    """Exchanges a Microsoft access token -> Xbox Live -> XSTS -> Minecraft profile."""
    rps_ticket = f"d={ms_access_token}" if use_d_prefix else ms_access_token

    # 1. Xbox Live User Token
    status, xbl = post_json(
        XBL_AUTH_URL,
        {
            "Properties": {
                "AuthMethod": "RPS",
                "SiteName": "user.auth.xboxlive.com",
                "RpsTicket": rps_ticket,
            },
            "RelyingParty": "http://auth.xboxlive.com",
            "TokenType": "JWT",
        },
    )
    if status != 200 or "Token" not in xbl:
        raise RuntimeError(f"Xbox Live authentication failed (HTTP {status}): {xbl}")

    xbl_token = xbl["Token"]
    user_hash = xbl["DisplayClaims"]["xui"][0]["uhs"]

    # 2. XSTS Token for Minecraft Services
    status, xsts = post_json(
        XSTS_AUTH_URL,
        {
            "Properties": {
                "SandboxId": "RETAIL",
                "UserTokens": [xbl_token],
            },
            "RelyingParty": "rp://api.minecraftservices.com/",
            "TokenType": "JWT",
        },
    )
    if status != 200 or "Token" not in xsts:
        xerr = xsts.get("XErr")
        if xerr in XSTS_ERROR_MESSAGES:
            raise RuntimeError(XSTS_ERROR_MESSAGES[xerr])
        raise RuntimeError(
            f"Xbox XSTS authorization failed (HTTP {status}, XErr={xerr}): "
            f"{xsts.get('Message') or xsts}"
        )

    xsts_token = xsts["Token"]

    # 3. Minecraft Services Access Token
    status, mc_auth = post_json(
        MC_LOGIN_URL,
        {"identityToken": f"XBL3.0 x={user_hash};{xsts_token}"},
    )
    if status != 200 or "access_token" not in mc_auth:
        raise RuntimeError(
            f"Minecraft Services login failed (HTTP {status}): {mc_auth}"
        )

    mc_token = mc_auth["access_token"]
    expires_at = time.time() + int(mc_auth.get("expires_in", 86400))

    # 4. Minecraft Profile (username + UUID)
    req = urllib.request.Request(
        MC_PROFILE_URL,
        headers={
            "Authorization": f"Bearer {mc_token}",
            "User-Agent": USER_AGENT,
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=HTTP_TIMEOUT) as resp:
            profile = json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as err:
        if err.code == 404:
            raise RuntimeError(
                "This Microsoft account does not own Minecraft: Java Edition "
                "(or has not created a Java profile yet)."
            ) from err
        body = err.read().decode("utf-8", errors="replace")[:300]
        raise RuntimeError(
            f"Failed to fetch Minecraft profile (HTTP {err.code}): {body}"
        ) from err

    return {
        "username": profile["name"],
        "uuid": profile["id"],
        "access_token": mc_token,
        "expires_at": expires_at,
        "user_type": "msa",
    }


def authenticate(
    meta_dir: Path,
    client_id: str | None = None,
    force_reauth: bool = False,
) -> dict:
    """
    Authenticates the user with Microsoft/Xbox/Minecraft.
    Uses cached tokens in `<meta_dir>/auth_cache.json`, silently refreshes expired
    sessions, and falls back to interactive Device Code sign-in when needed.
    """
    auth_mode = f"azure:{client_id}" if client_id else "live"
    cache_path = meta_dir / "auth_cache.json"
    cached: dict = {}

    if cache_path.is_file() and not force_reauth:
        try:
            loaded = json.loads(cache_path.read_text(encoding="utf-8"))
            if loaded.get("auth_mode", "live") == auth_mode:
                cached = loaded
        except Exception:
            cached = {}

    # 1. Reuse cached Minecraft access token if still valid (5-minute buffer)
    if (
        cached.get("access_token")
        and cached.get("username")
        and cached.get("uuid")
        and cached.get("expires_at", 0) > time.time() + 300
    ):
        print(f"[AUTH] Using cached session for {cached['username']}.")
        return cached

    # 2. Try silent refresh if we have a refresh token
    ms_tokens: dict | None = None
    if cached.get("refresh_token") and not force_reauth:
        print("[AUTH] Refreshing Microsoft session...")
        if client_id:
            ms_tokens = ms_refresh_token(client_id, cached["refresh_token"])
        else:
            ms_tokens = live_refresh_token(cached["refresh_token"])

    # 3. Interactive sign-in
    if not ms_tokens:
        if client_id:
            ms_tokens = ms_device_code_login(client_id)
        else:
            ms_tokens = live_device_code_login()

    mc_session = exchange_ms_for_minecraft(
        ms_tokens["access_token"],
        use_d_prefix=bool(client_id),
    )
    mc_session["refresh_token"] = ms_tokens.get("refresh_token", cached.get("refresh_token"))
    mc_session["auth_mode"] = auth_mode

    meta_dir.mkdir(parents=True, exist_ok=True)
    with open(cache_path, "w", encoding="utf-8") as f:
        json.dump(mc_session, f, indent=2)
    safe_chmod(cache_path, 0o600)

    print(f"[AUTH] Logged in as {mc_session['username']}.")
    return mc_session

# ============================================================
# MINECRAFT SKIN LIBRARY & MOJANG SKIN API
# ============================================================

MC_SKINS_URL = "https://api.minecraftservices.com/minecraft/profile/skins"
MC_SKINS_ACTIVE_URL = "https://api.minecraftservices.com/minecraft/profile/skins/active"
MOJANG_USERNAME_UUID_URL = "https://api.mojang.com/users/profiles/minecraft"
MOJANG_SESSION_PROFILE_URL = "https://sessionserver.mojang.com/session/minecraft/profile"
SKIN_VARIANTS = ("classic", "slim")


def _skins_dir(meta_dir: Path) -> Path:
    d = meta_dir / "skins"
    d.mkdir(parents=True, exist_ok=True)
    return d


def _skins_index_path(meta_dir: Path) -> Path:
    return _skins_dir(meta_dir) / "library.json"


def normalize_skin_variant(variant: str | None) -> str:
    """Normalizes skin model variant to 'classic' (Steve) or 'slim' (Alex)."""
    v = str(variant or "classic").strip().lower()
    if v in ("slim", "alex", "thin", "3px"):
        return "slim"
    return "classic"


def validate_skin_png_bytes(data: bytes) -> tuple[int, int]:
    """
    Validates raw bytes as a Minecraft PNG skin using pure stdlib (no Pillow needed).
    Returns (width, height) if valid, or raises RuntimeError with a clear message.
    """
    if not data or len(data) < 24:
        raise RuntimeError("Skin file is empty or too small to be a valid PNG.")
    if data[:8] != b"\x89PNG\r\n\x1a\n":
        raise RuntimeError("Skin must be a PNG image (.png).")
    if data[12:16] != b"IHDR":
        raise RuntimeError("Corrupted PNG file (missing IHDR header).")
    width, height = struct.unpack(">II", data[16:24])
    if (width, height) not in ((64, 64), (64, 32)):
        raise RuntimeError(
            f"Unsupported Minecraft skin dimensions {width}x{height}. "
            "Mojang requires 64x64 (modern) or 64x32 (legacy) PNG skins."
        )
    if len(data) > 512 * 1024:
        raise RuntimeError("Skin PNG is unexpectedly large (> 512 KB).")
    return width, height


def load_skin_library(meta_dir: Path) -> list[dict]:
    """Loads saved skin metadata entries from `<meta_dir>/skins/library.json`."""
    idx_path = _skins_index_path(meta_dir)
    if not idx_path.is_file():
        return []
    try:
        raw = json.loads(idx_path.read_text(encoding="utf-8"))
        if not isinstance(raw, list):
            return []
        skins_root = _skins_dir(meta_dir)
        valid: list[dict] = []
        for entry in raw:
            if not isinstance(entry, dict):
                continue
            fname = str(entry.get("filename") or "")
            if fname and (skins_root / fname).is_file():
                entry["variant"] = normalize_skin_variant(entry.get("variant"))
                valid.append(entry)
        return valid
    except Exception:
        return []


def save_skin_library(meta_dir: Path, entries: list[dict]) -> None:
    """Atomically persists the local skin library index."""
    idx_path = _skins_index_path(meta_dir)
    tmp = idx_path.with_suffix(".json.part")
    tmp.write_text(json.dumps(entries, indent=2), encoding="utf-8")
    os.replace(tmp, idx_path)


def get_skin_file_path(meta_dir: Path, entry: dict) -> Path:
    return _skins_dir(meta_dir) / str(entry["filename"])


def find_library_skin(meta_dir: Path, query: str) -> dict | None:
    """Looks up a saved library skin by exact ID or case-insensitive name."""
    q = query.strip().lower()
    entries = load_skin_library(meta_dir)
    for e in entries:
        if str(e.get("id") or "").lower() == q:
            return e
    for e in entries:
        if str(e.get("name") or "").lower() == q:
            return e
    for e in entries:
        if q and q in str(e.get("name") or "").lower():
            return e
    return None


def add_skin_bytes_to_library(
    meta_dir: Path,
    png_bytes: bytes,
    name: str,
    variant: str = "classic",
    source_url: str | None = None,
) -> dict:
    """Validates PNG bytes, saves to `<meta_dir>/skins/`, and records in `library.json`."""
    w, h = validate_skin_png_bytes(png_bytes)
    norm_var = normalize_skin_variant(variant)
    clean_name = name.strip() or "Unnamed Skin"
    skin_id = uuid.uuid4().hex[:10]
    fname = f"{skin_id}.png"
    dest = _skins_dir(meta_dir) / fname
    dest.write_bytes(png_bytes)

    entry = {
        "id": skin_id,
        "name": clean_name,
        "variant": norm_var,
        "filename": fname,
        "width": w,
        "height": h,
        "source_url": source_url or "",
        "added_at": time.strftime("%Y-%m-%d %H:%M", time.localtime()),
    }
    entries = load_skin_library(meta_dir)
    entries.insert(0, entry)
    save_skin_library(meta_dir, entries)
    print(f"[SKIN] Saved '{clean_name}' ({w}x{h}, {norm_var}) to skin library [{skin_id}].")
    return entry


def add_skin_from_file(
    meta_dir: Path,
    file_path_str: str,
    name: str | None = None,
    variant: str = "classic",
) -> dict:
    """Adds a local PNG file to the local skin library."""
    p = resolve_path(file_path_str)
    if not p.is_file():
        raise FileNotFoundError(f"Skin file not found: {p}")
    png_bytes = p.read_bytes()
    skin_name = (name or "").strip() or p.stem
    return add_skin_bytes_to_library(meta_dir, png_bytes, skin_name, variant=variant)


def _download_skin_url_bytes(url: str) -> bytes:
    cleaned = strip_quotes(url)
    if not is_url(cleaned):
        raise RuntimeError(f"Invalid skin URL: '{url}'. Must start with http:// or https://.")
    req = urllib.request.Request(
        cleaned,
        headers={"User-Agent": USER_AGENT, "Accept": "image/png,image/*,*/*;q=0.8"},
    )
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            data = resp.read(1024 * 1024)
    except urllib.error.HTTPError as err:
        raise RuntimeError(f"HTTP {err.code} downloading skin from {cleaned}") from err
    except urllib.error.URLError as err:
        raise RuntimeError(f"Network error downloading skin: {err.reason}") from err
    validate_skin_png_bytes(data)
    return data


def add_skin_from_url(
    meta_dir: Path,
    url: str,
    name: str | None = None,
    variant: str = "classic",
) -> dict:
    """Downloads a PNG skin from a URL, validates it, and saves it to the local library."""
    cleaned = strip_quotes(url)
    data = _download_skin_url_bytes(cleaned)
    guessed = Path(urllib.parse.urlparse(cleaned).path).stem or "url-skin"
    skin_name = (name or "").strip() or sanitize_filename(guessed, fallback="url-skin")
    return add_skin_bytes_to_library(
        meta_dir, data, skin_name, variant=variant, source_url=cleaned
    )


def add_skin_from_player(
    meta_dir: Path,
    mc_username: str,
    name: str | None = None,
) -> dict:
    """Fetches any Minecraft Java player's current skin by username and adds it to the library."""
    import base64

    uname = mc_username.strip()
    if not uname:
        raise RuntimeError("Minecraft username is required.")
    profile_stub = get_json(
        f"{MOJANG_USERNAME_UUID_URL}/{urllib.parse.quote(uname, safe='')}",
        quiet=True,
    )
    uid = profile_stub.get("id")
    real_name = profile_stub.get("name") or uname
    if not uid:
        raise RuntimeError(f"Minecraft player '{uname}' was not found.")

    sess = get_json(f"{MOJANG_SESSION_PROFILE_URL}/{uid}", quiet=True)
    tex_b64 = None
    for prop in sess.get("properties") or []:
        if prop.get("name") == "textures" and prop.get("value"):
            tex_b64 = prop["value"]
            break
    if not tex_b64:
        raise RuntimeError(f"No skin texture data found for player '{real_name}'.")

    tex_payload = json.loads(base64.b64decode(tex_b64).decode("utf-8"))
    skin_obj = ((tex_payload.get("textures") or {}).get("SKIN")) or {}
    skin_url = skin_obj.get("url")
    if not skin_url:
        raise RuntimeError(f"Player '{real_name}' is using a default skin (no custom skin URL).")

    model = str(((skin_obj.get("metadata") or {}).get("model")) or "classic").lower()
    variant = "slim" if model == "slim" else "classic"
    data = _download_skin_url_bytes(skin_url)
    return add_skin_bytes_to_library(
        meta_dir,
        data,
        (name or "").strip() or real_name,
        variant=variant,
        source_url=skin_url,
    )


def delete_skin_from_library(meta_dir: Path, skin_id_or_name: str) -> dict:
    """Removes a skin from the local library and deletes its cached PNG."""
    target = find_library_skin(meta_dir, skin_id_or_name)
    if not target:
        raise RuntimeError(f"Skin '{skin_id_or_name}' not found in local skin library.")
    entries = [e for e in load_skin_library(meta_dir) if e.get("id") != target.get("id")]
    save_skin_library(meta_dir, entries)
    png_path = get_skin_file_path(meta_dir, target)
    if png_path.is_file():
        png_path.unlink(missing_ok=True)
    print(f"[SKIN] Removed '{target.get('name')}' [{target.get('id')}] from skin library.")
    return target


def toggle_library_skin_variant(meta_dir: Path, skin_id_or_name: str) -> dict:
    """Toggles a saved library skin between 'classic' (Steve) and 'slim' (Alex)."""
    target = find_library_skin(meta_dir, skin_id_or_name)
    if not target:
        raise RuntimeError(f"Skin '{skin_id_or_name}' not found in local skin library.")
    entries = load_skin_library(meta_dir)
    updated = target
    for e in entries:
        if e.get("id") == target.get("id"):
            e["variant"] = "slim" if normalize_skin_variant(e.get("variant")) == "classic" else "classic"
            updated = e
            break
    save_skin_library(meta_dir, entries)
    return updated


def _require_mc_access_token(
    meta_dir: Path,
    client_id: str | None = None,
    allow_interactive: bool = True,
) -> tuple[str, str]:
    """Returns (access_token, username) for Mojang skin API calls."""
    if not allow_interactive:
        cache_path = meta_dir / "auth_cache.json"
        if not cache_path.is_file():
            raise RuntimeError("Not signed in to a Microsoft account.")
        cached = json.loads(cache_path.read_text(encoding="utf-8"))
        if cached.get("access_token") and cached.get("expires_at", 0) > time.time() + 60:
            return str(cached["access_token"]), str(cached.get("username") or "?")
        raise RuntimeError("Microsoft session expired. Sign in again to refresh.")
    session = authenticate(meta_dir, client_id=client_id or DEFAULT_MS_CLIENT_ID)
    return str(session["access_token"]), str(session["username"])


def fetch_active_mc_skin(
    meta_dir: Path,
    allow_interactive: bool = False,
) -> dict | None:
    """
    Fetches the currently active Minecraft skin & profile info for the signed-in
    Microsoft account from `MC_PROFILE_URL`. Returns None if not signed in when
    `allow_interactive=False`.
    """
    try:
        token, _ = _require_mc_access_token(meta_dir, allow_interactive=allow_interactive)
    except Exception:
        if not allow_interactive:
            return None
        raise

    req = urllib.request.Request(
        MC_PROFILE_URL,
        headers={
            "Authorization": f"Bearer {token}",
            "User-Agent": USER_AGENT,
            "Accept": "application/json",
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=HTTP_TIMEOUT) as resp:
            prof = json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as err:
        body = err.read().decode("utf-8", errors="replace")[:300]
        raise RuntimeError(f"Failed to query Minecraft profile (HTTP {err.code}): {body}") from err

    skins = prof.get("skins") or []
    active_skin = next((s for s in skins if str(s.get("state", "")).upper() == "ACTIVE"), None)
    if not active_skin and skins:
        active_skin = skins[0]

    capes = prof.get("capes") or []
    active_cape = next((c for c in capes if str(c.get("state", "")).upper() == "ACTIVE"), None)

    return {
        "username": prof.get("name") or "?",
        "uuid": prof.get("id") or "",
        "url": (active_skin or {}).get("url") or "",
        "variant": normalize_skin_variant((active_skin or {}).get("variant")),
        "skin_id": (active_skin or {}).get("id") or "",
        "active_cape": (active_cape or {}).get("alias") or "",
        "capes": [{"id": c.get("id"), "alias": c.get("alias"), "state": c.get("state")} for c in capes],
    }


def upload_skin_bytes_to_mojang(
    meta_dir: Path,
    png_bytes: bytes,
    variant: str = "classic",
    filename: str = "skin.png",
) -> dict:
    """Uploads raw PNG bytes directly to Mojang's Minecraft Services API via multipart/form-data."""
    validate_skin_png_bytes(png_bytes)
    norm_var = normalize_skin_variant(variant)
    token, username = _require_mc_access_token(meta_dir, allow_interactive=True)

    boundary = f"----MCLSkinBoundary{uuid.uuid4().hex}"
    safe_fname = sanitize_filename(filename, fallback="skin.png")
    if not safe_fname.lower().endswith(".png"):
        safe_fname += ".png"

    parts: list[bytes] = [
        f"--{boundary}\r\n"
        f'Content-Disposition: form-data; name="variant"\r\n\r\n'
        f"{norm_var}\r\n".encode("utf-8"),
        f"--{boundary}\r\n"
        f'Content-Disposition: form-data; name="file"; filename="{safe_fname}"\r\n'
        f"Content-Type: image/png\r\n\r\n".encode("utf-8"),
        png_bytes,
        f"\r\n--{boundary}--\r\n".encode("utf-8"),
    ]
    body = b"".join(parts)

    req = urllib.request.Request(
        MC_SKINS_URL,
        data=body,
        headers={
            "Authorization": f"Bearer {token}",
            "Content-Type": f"multipart/form-data; boundary={boundary}",
            "User-Agent": USER_AGENT,
            "Accept": "application/json",
        },
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=HTTP_TIMEOUT) as resp:
            raw = resp.read().decode("utf-8", errors="replace")
            print(f"[SKIN] Uploaded skin file to Minecraft account '{username}' (variant: {norm_var}).")
            return json.loads(raw) if raw.strip() else {"ok": True}
    except urllib.error.HTTPError as err:
        err_body = err.read().decode("utf-8", errors="replace")[:400]
        raise RuntimeError(f"Mojang skin file upload failed (HTTP {err.code}): {err_body}") from err


def apply_skin_from_file(
    meta_dir: Path,
    file_path_str: str,
    variant: str = "classic",
    save_to_library: bool = False,
    name: str | None = None,
) -> dict:
    """Uploads a local PNG skin file to the user's Minecraft account (optionally saving to library)."""
    p = resolve_path(file_path_str)
    if not p.is_file():
        raise FileNotFoundError(f"Skin file not found: {p}")
    png_bytes = p.read_bytes()
    res = upload_skin_bytes_to_mojang(meta_dir, png_bytes, variant=variant, filename=p.name)
    if save_to_library:
        add_skin_bytes_to_library(meta_dir, png_bytes, (name or "").strip() or p.stem, variant=variant)
    return res


def apply_skin_from_url(
    meta_dir: Path,
    url: str,
    variant: str = "classic",
    save_to_library: bool = False,
    name: str | None = None,
) -> dict:
    """Applies a skin directly from a public PNG URL via Mojang's JSON skin endpoint."""
    cleaned = strip_quotes(url)
    if not is_url(cleaned):
        raise RuntimeError(f"Invalid skin URL: '{url}'. Must start with http:// or https://.")
    norm_var = normalize_skin_variant(variant)
    token, username = _require_mc_access_token(meta_dir, allow_interactive=True)

    payload = json.dumps({"variant": norm_var, "url": cleaned}).encode("utf-8")
    req = urllib.request.Request(
        MC_SKINS_URL,
        data=payload,
        headers={
            "Authorization": f"Bearer {token}",
            "Content-Type": "application/json",
            "User-Agent": USER_AGENT,
            "Accept": "application/json",
        },
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=HTTP_TIMEOUT) as resp:
            raw = resp.read().decode("utf-8", errors="replace")
            print(f"[SKIN] Applied skin from URL to '{username}' (variant: {norm_var}).")
            result = json.loads(raw) if raw.strip() else {"ok": True}
    except urllib.error.HTTPError as err:
        err_body = err.read().decode("utf-8", errors="replace")[:400]
        raise RuntimeError(f"Mojang skin URL upload failed (HTTP {err.code}): {err_body}") from err

    if save_to_library:
        try:
            add_skin_from_url(meta_dir, cleaned, name=name, variant=norm_var)
        except Exception as exc:
            print(f"[SKIN] Note: Applied on Mojang, but could not cache locally: {exc}")
    return result


def apply_library_skin(meta_dir: Path, skin_id_or_name: str) -> dict:
    """Applies a saved skin from the local library to the user's Minecraft account."""
    entry = find_library_skin(meta_dir, skin_id_or_name)
    if not entry:
        raise RuntimeError(f"Skin '{skin_id_or_name}' not found in local skin library.")
    png_path = get_skin_file_path(meta_dir, entry)
    if not png_path.is_file():
        raise FileNotFoundError(f"Saved skin PNG missing: {png_path}")
    return upload_skin_bytes_to_mojang(
        meta_dir,
        png_path.read_bytes(),
        variant=entry.get("variant") or "classic",
        filename=png_path.name,
    )


def reset_mc_skin(meta_dir: Path) -> None:
    """Resets the signed-in Minecraft account's skin to Mojang's default."""
    token, username = _require_mc_access_token(meta_dir, allow_interactive=True)
    req = urllib.request.Request(
        MC_SKINS_ACTIVE_URL,
        headers={
            "Authorization": f"Bearer {token}",
            "User-Agent": USER_AGENT,
        },
        method="DELETE",
    )
    try:
        with urllib.request.urlopen(req, timeout=HTTP_TIMEOUT):
            print(f"[SKIN] Reset skin to default for '{username}'.")
    except urllib.error.HTTPError as err:
        err_body = err.read().decode("utf-8", errors="replace")[:300]
        raise RuntimeError(f"Mojang skin reset failed (HTTP {err.code}): {err_body}") from err



SKIN_BROWSER_SOURCES = ("all", "mineskin", "skindex", "mcskinsnet", "skinmc", "player")
MINESKIN_V2_SKINS_URL = "https://api.mineskin.org/v2/skins"
DEFAULT_MINESKIN_API_KEY = os.environ.get("MINESKIN_API_KEY")
_SKIN_PREVIEW_CACHE_LOCK = threading.Lock()
_SKIN_PREVIEW_CACHE: dict[str, bytes] = {}


def _fetch_html_page(url: str, timeout: int = 12) -> str:
    """Fetches a public HTML page with browser-like headers using stdlib urllib."""
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": (
                "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
                "AppleWebKit/537.36 (KHTML, like Gecko) "
                "Chrome/131.0.0.0 Safari/537.36"
            ),
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
            "Accept-Language": "en-US,en;q=0.9",
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return resp.read(2 * 1024 * 1024).decode("utf-8", errors="replace")
    except urllib.error.HTTPError as err:
        raise RuntimeError(f"HTTP {err.code} from {urllib.parse.urlparse(url).netloc}") from err
    except urllib.error.URLError as err:
        raise RuntimeError(f"Network error contacting {urllib.parse.urlparse(url).netloc}: {err.reason}") from err


def fetch_skin_preview_png_bytes(url: str, meta_dir: Path | None = None) -> bytes:
    """
    Downloads and caches a remote skin PNG for CORS-free WebUI canvas rendering
    and pygame face previews. Validates that the response is a genuine PNG.
    """
    cleaned = strip_quotes(url)
    if not is_url(cleaned):
        raise RuntimeError("Invalid skin image URL.")
    with _SKIN_PREVIEW_CACHE_LOCK:
        cached = _SKIN_PREVIEW_CACHE.get(cleaned)
        if cached is not None:
            return cached

    disk_path: Path | None = None
    if meta_dir is not None:
        cdir = meta_dir / "skins" / "preview_cache"
        cdir.mkdir(parents=True, exist_ok=True)
        digest = hashlib.sha256(cleaned.encode("utf-8")).hexdigest()[:24]
        disk_path = cdir / f"{digest}.png"
        if disk_path.is_file() and 24 <= disk_path.stat().st_size <= 512 * 1024:
            raw = disk_path.read_bytes()
            if raw[:8] == b"\x89PNG\r\n\x1a\n":
                with _SKIN_PREVIEW_CACHE_LOCK:
                    _SKIN_PREVIEW_CACHE[cleaned] = raw
                return raw

    req = urllib.request.Request(
        cleaned,
        headers={
            "User-Agent": (
                "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
                "AppleWebKit/537.36 (KHTML, like Gecko) "
                "Chrome/131.0.0.0 Safari/537.36"
            ),
            "Accept": "image/png,image/*,*/*;q=0.8",
        },
    )
    with urllib.request.urlopen(req, timeout=12) as resp:
        raw = resp.read(512 * 1024 + 1)
    validate_skin_png_bytes(raw)

    if disk_path is not None:
        try:
            tmp = disk_path.with_suffix(".png.part")
            tmp.write_bytes(raw)
            os.replace(tmp, disk_path)
        except OSError:
            pass
    with _SKIN_PREVIEW_CACHE_LOCK:
        if len(_SKIN_PREVIEW_CACHE) > 200:
            _SKIN_PREVIEW_CACHE.clear()
        _SKIN_PREVIEW_CACHE[cleaned] = raw
    return raw


def _browse_mineskin(
    query: str = "",
    limit: int = 20,
    after: str | None = None,
) -> tuple[list[dict], str | None]:
    """Queries MineSkin v2 public skins API (optional MINESKIN_API_KEY)."""
    params: dict[str, object] = {"size": max(1, min(int(limit), 64))}
    if query.strip():
        params["filter"] = query.strip()
    if after:
        params["after"] = after
    headers = {"MineSkin-User-Agent": USER_AGENT}
    if DEFAULT_MINESKIN_API_KEY:
        headers["Authorization"] = f"Bearer {DEFAULT_MINESKIN_API_KEY}"

    data = get_json(
        f"{MINESKIN_V2_SKINS_URL}?{urllib.parse.urlencode(params)}",
        quiet=True,
        headers=headers,
    )
    skins = data.get("skins") or []
    next_cursor = ((data.get("pagination") or {}).get("next") or {}).get("after")

    results: list[dict] = []
    for sk in skins:
        tex_hash = str(sk.get("texture") or "").strip()
        if not tex_hash:
            continue
        uid = str(sk.get("uuid") or sk.get("shortId") or tex_hash[:12])
        short_id = str(sk.get("shortId") or uid[:8])
        raw_name = str(sk.get("name") or "").strip()
        title = raw_name or f"MineSkin #{short_id}"
        tex_url = f"https://textures.minecraft.net/texture/{tex_hash}"
        var = normalize_skin_variant(sk.get("variant"))
        results.append({
            "source": "mineskin",
            "id": uid,
            "name": title,
            "author": "MineSkin",
            "variant": var,
            "skin_url": tex_url,
            "page_url": f"https://mineskin.org/skins/{short_id}",
        })
    return results, next_cursor


def _browse_skindex(query: str = "", page: int = 1, limit: int = 20) -> list[dict]:
    """Browses or searches The Skindex (minecraftskins.com) public gallery."""
    q = query.strip()
    p = max(1, int(page))
    if q:
        url = f"https://www.minecraftskins.com/search/skin/{urllib.parse.quote(q, safe='')}/{p}/"
    else:
        url = f"https://www.minecraftskins.com/top/latest/{p}/"

    html = _fetch_html_page(url)
    seen: set[str] = set()
    results: list[dict] = []
    for m in re.finditer(r'href="/skin/(\d+)/([^/"?#]+)/?"', html):
        sid, slug = m.group(1), m.group(2)
        if sid in seen:
            continue
        seen.add(sid)
        clean_title = urllib.parse.unquote(slug).replace("-", " ").strip().title() or f"Skindex #{sid}"
        results.append({
            "source": "skindex",
            "id": sid,
            "name": clean_title,
            "author": "Skindex",
            "variant": "classic",
            "skin_url": f"https://www.minecraftskins.com/skin/download/{sid}",
            "page_url": f"https://www.minecraftskins.com/skin/{sid}/{slug}/",
        })
        if len(results) >= limit:
            break
    return results


def _browse_mcskinsnet(query: str = "", page: int = 1, limit: int = 20) -> list[dict]:
    """Browses or searches MinecraftSkins.net public gallery."""
    q = query.strip()
    p = max(1, int(page))
    if q:
        url = f"https://www.minecraftskins.net/search/{urllib.parse.quote(q, safe='')}"
        if p > 1:
            url += f"?page={p}"
    else:
        url = "https://www.minecraftskins.net/" if p == 1 else f"https://www.minecraftskins.net/?page={p}"

    html = _fetch_html_page(url)
    skip_slugs = {
        "search", "category", "categories", "tag", "tags", "skin-editor", "editor",
        "privacy", "terms", "contact", "about", "login", "register", "upload",
    }
    seen: set[str] = set()
    results: list[dict] = []
    # Match skin card links pointing to /<slug> with an accompanying card title or download link
    for m in re.finditer(r'href="(?:https://www\.minecraftskins\.net)?/([a-z0-9][a-z0-9-]{2,60})/download"', html, re.I):
        slug = m.group(1).lower()
        if slug in seen or slug in skip_slugs:
            continue
        seen.add(slug)
        results.append({
            "source": "mcskinsnet",
            "id": slug,
            "name": slug.replace("-", " ").title(),
            "author": "MinecraftSkins.net",
            "variant": "classic",
            "skin_url": f"https://www.minecraftskins.net/{slug}/download",
            "page_url": f"https://www.minecraftskins.net/{slug}",
        })
        if len(results) >= limit:
            break

    if not results:
        for m in re.finditer(r'class="card-title"[^>]*>\s*<a[^>]+href="/([a-z0-9][a-z0-9-]{2,60})"[^>]*>([^<]+)</a>', html, re.I):
            slug = m.group(1).lower()
            title = m.group(2).strip()
            if slug in seen or slug in skip_slugs:
                continue
            seen.add(slug)
            results.append({
                "source": "mcskinsnet",
                "id": slug,
                "name": title or slug.replace("-", " ").title(),
                "author": "MinecraftSkins.net",
                "variant": "classic",
                "skin_url": f"https://www.minecraftskins.net/{slug}/download",
                "page_url": f"https://www.minecraftskins.net/{slug}",
            })
            if len(results) >= limit:
                break
    return results


def _browse_skinmc(query: str = "", page: int = 1, limit: int = 20) -> list[dict]:
    """Browses or searches SkinMC (skinmc.net) community skins."""
    q = query.strip()
    p = max(1, int(page))
    if q:
        url = f"https://skinmc.net/skins/search?q={urllib.parse.quote(q, safe='')}&page={p}"
    else:
        url = f"https://skinmc.net/skins/popular?page={p}"

    html = _fetch_html_page(url)
    seen: set[str] = set()
    results: list[dict] = []
    for m in re.finditer(r'href="/skin/(\d+)/?([^"#?]*)"', html):
        sid = m.group(1)
        slug = m.group(2).strip("/")
        if sid in seen:
            continue
        seen.add(sid)
        title = urllib.parse.unquote(slug).replace("-", " ").strip().title() if slug else f"SkinMC #{sid}"
        results.append({
            "source": "skinmc",
            "id": sid,
            "name": title,
            "author": "SkinMC",
            "variant": "classic",
            "skin_url": f"https://skinmc.net/skins/{sid}/download",
            "page_url": f"https://skinmc.net/skin/{sid}",
        })
        if len(results) >= limit:
            break
    return results


def _browse_player_skins(query: str = "", limit: int = 12) -> list[dict]:
    """
    Looks up Minecraft Java player skins directly from Mojang's official session servers.
    Accepts one or more comma/space-separated usernames, or shows iconic community
    usernames when query is blank.
    """
    import base64

    raw_q = query.strip()
    if raw_q:
        names = [tok.strip() for tok in re.split(r"[\s,]+", raw_q) if re.fullmatch(r"[A-Za-z0-9_]{3,16}", tok.strip())]
    else:
        names = ["Notch", "jeb_", "Dinnerbone", "Technoblade", "Dream", "Grian", "MumboJumbo", "Ph1LzA"]

    results: list[dict] = []
    for uname in names[:limit]:
        try:
            stub = get_json(f"{MOJANG_USERNAME_UUID_URL}/{urllib.parse.quote(uname, safe='')}", quiet=True)
            uid = stub.get("id")
            real_name = stub.get("name") or uname
            if not uid:
                continue
            sess = get_json(f"{MOJANG_SESSION_PROFILE_URL}/{uid}", quiet=True)
            tex_b64 = next(
                (prop.get("value") for prop in (sess.get("properties") or []) if prop.get("name") == "textures" and prop.get("value")),
                None,
            )
            if not tex_b64:
                continue
            tex_obj = json.loads(base64.b64decode(tex_b64).decode("utf-8"))
            skin_meta = ((tex_obj.get("textures") or {}).get("SKIN")) or {}
            skin_url = skin_meta.get("url")
            if not skin_url:
                continue
            model = str(((skin_meta.get("metadata") or {}).get("model")) or "classic").lower()
            results.append({
                "source": "player",
                "id": uid,
                "name": real_name,
                "author": "Mojang Player",
                "variant": "slim" if model == "slim" else "classic",
                "skin_url": skin_url,
                "page_url": f"https://namemc.com/profile/{urllib.parse.quote(real_name)}",
            })
        except Exception:
            continue
    return results


def search_online_skins(
    query: str = "",
    source: str = "all",
    page: int = 1,
    limit: int = 20,
    after: str | None = None,
) -> tuple[list[dict], list[str], str | None]:
    """
    Searches online Minecraft skin repositories in parallel and returns:
      (results_list, warnings_list, mineskin_next_cursor)
    """
    src = (source or "all").strip().lower()
    if src not in SKIN_BROWSER_SOURCES:
        raise RuntimeError(
            f"Unknown skin source '{source}'. Choose from: {', '.join(SKIN_BROWSER_SOURCES)}."
        )

    targets = ["mineskin", "skindex", "mcskinsnet", "skinmc"] if src == "all" else [src]
    if src == "all" and query.strip() and re.fullmatch(r"[A-Za-z0-9_]{3,16}", query.strip()):
        targets.append("player")

    per_src = max(6, int(limit) if len(targets) == 1 else (int(limit) // max(1, len(targets)) + 4))
    results: list[dict] = []
    warnings: list[str] = []
    next_cursor: str | None = None

    def _run_one(name: str):
        if name == "mineskin":
            return name, _browse_mineskin(query=query, limit=per_src, after=after)
        if name == "skindex":
            return name, (_browse_skindex(query=query, page=page, limit=per_src), None)
        if name == "mcskinsnet":
            return name, (_browse_mcskinsnet(query=query, page=page, limit=per_src), None)
        if name == "skinmc":
            return name, (_browse_skinmc(query=query, page=page, limit=per_src), None)
        if name == "player":
            return name, (_browse_player_skins(query=query, limit=per_src), None)
        return name, ([], None)

    buckets: dict[str, list[dict]] = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=len(targets)) as pool:
        futs = [pool.submit(_run_one, t) for t in targets]
        for fut in concurrent.futures.as_completed(futs):
            try:
                tname, (items, cur) = fut.result()
                buckets[tname] = items
                if tname == "mineskin" and cur:
                    next_cursor = cur
            except Exception as exc:
                warnings.append(str(exc))

    # Interleave results across sources so all repositories are visible together
    seen_urls: set[str] = set()
    max_len = max((len(v) for v in buckets.values()), default=0)
    for i in range(max_len):
        for t in targets:
            arr = buckets.get(t) or []
            if i < len(arr):
                it = arr[i]
                u = it.get("skin_url") or ""
                if u and u not in seen_urls:
                    seen_urls.add(u)
                    results.append(it)
                    if len(results) >= limit:
                        return results, warnings, next_cursor

    return results, warnings, next_cursor



# ---- Pure-Stdlib 64x64 RGBA PNG Encoder / Decoder & Starter Skin Template ----

SKIN_EDITOR_PALETTE = (
    (244, 198, 160, 255),  # Light skin
    (217, 160, 118, 255),  # Warm skin
    (166, 111, 74, 255),   # Tan skin
    (102, 62, 42, 255),    # Deep skin
    (24, 26, 32, 255),     # Charcoal / Ink
    (242, 245, 250, 255),  # Pure white
    (148, 163, 184, 255),  # Steel gray
    (71, 85, 105, 255),    # Slate
    (239, 68, 68, 255),    # Crimson
    (249, 115, 22, 255),   # Orange
    (250, 204, 21, 255),   # Gold
    (27, 217, 106, 255),   # Modrinth Emerald
    (56, 189, 248, 255),   # Sky Cyan
    (59, 130, 246, 255),   # Royal Blue
    (167, 139, 250, 255),  # Violet
    (236, 72, 153, 255),   # Magenta
)

# (x, y, w, h, short_label) for Minecraft 64x64 skin UV regions
SKIN_UV_REGIONS = (
    (0, 0, 32, 16, "HEAD"),
    (32, 0, 32, 16, "HAT"),
    (0, 16, 16, 16, "R.LEG"),
    (16, 16, 24, 16, "TORSO"),
    (40, 16, 16, 16, "R.ARM"),
    (0, 32, 16, 16, "R.PANT"),
    (16, 32, 24, 16, "JACKET"),
    (40, 32, 16, 16, "R.SLV"),
    (0, 48, 16, 16, "L.PANT"),
    (16, 48, 16, 16, "L.LEG"),
    (32, 48, 16, 16, "L.ARM"),
    (48, 48, 16, 16, "L.SLV"),
)


def encode_rgba_png(width: int, height: int, rgba: bytes | bytearray) -> bytes:
    """Encodes raw RGBA bytes (width * height * 4) into a valid PNG using only stdlib zlib/struct."""
    import zlib

    expected = width * height * 4
    if len(rgba) != expected:
        raise ValueError(f"Expected {expected} RGBA bytes, got {len(rgba)}.")

    def _chunk(ctype: bytes, payload: bytes) -> bytes:
        crc = zlib.crc32(ctype + payload) & 0xFFFFFFFF
        return struct.pack(">I", len(payload)) + ctype + payload + struct.pack(">I", crc)

    raw_rows = bytearray()
    stride = width * 4
    for y in range(height):
        raw_rows.append(0)  # Filter type 0 (None)
        raw_rows.extend(rgba[y * stride : (y + 1) * stride])

    ihdr = struct.pack(">IIBBBBB", width, height, 8, 6, 0, 0, 0)  # 8-bit RGBA
    idat = zlib.compress(bytes(raw_rows), level=6)
    return b"\x89PNG\r\n\x1a\n" + _chunk(b"IHDR", ihdr) + _chunk(b"IDAT", idat) + _chunk(b"IEND", b"")


def decode_skin_png_to_rgba64(png_bytes: bytes) -> bytearray:
    """
    Decodes a 64x64 or 64x32 Minecraft PNG skin into a 64x64 RGBA bytearray.
    Uses Pillow if installed, else a pure-stdlib PNG decoder (8-bit RGB, RGBA,
    Grayscale, Grayscale+Alpha, and Indexed/Palette with tRNS).
    """
    validate_skin_png_bytes(png_bytes)
    try:
        from PIL import Image  # type: ignore[import-not-found]
        im = Image.open(io.BytesIO(png_bytes)).convert("RGBA")
        out = Image.new("RGBA", (64, 64), (0, 0, 0, 0))
        out.paste(im, (0, 0))
        return bytearray(out.tobytes())
    except Exception:
        pass

    import zlib

    pos = 8
    w = h = bit_depth = color_type = 0
    idat_chunks: list[bytes] = []
    palette: list[tuple[int, int, int]] = []
    trns = b""

    while pos + 8 <= len(png_bytes):
        length, ctype = struct.unpack(">I4s", png_bytes[pos : pos + 8])
        cdata = png_bytes[pos + 8 : pos + 8 + length]
        pos += 12 + length
        if ctype == b"IHDR":
            w, h, bit_depth, color_type, _comp, _flt, interlace = struct.unpack(">IIBBBBB", cdata)
            if interlace != 0 or bit_depth != 8:
                raise RuntimeError("Pure-stdlib PNG decoder requires non-interlaced 8-bit PNG (install Pillow for exotic PNGs).")
        elif ctype == b"PLTE":
            palette = [(cdata[i], cdata[i + 1], cdata[i + 2]) for i in range(0, len(cdata) - 2, 3)]
        elif ctype == b"tRNS":
            trns = cdata
        elif ctype == b"IDAT":
            idat_chunks.append(cdata)
        elif ctype == b"IEND":
            break

    bpp_map = {0: 1, 2: 3, 3: 1, 4: 2, 6: 4}
    if color_type not in bpp_map:
        raise RuntimeError(f"Unsupported PNG color type: {color_type}")
    bpp = bpp_map[color_type]
    stride = w * bpp
    raw = zlib.decompress(b"".join(idat_chunks))

    def _paeth(a: int, b: int, c: int) -> int:
        p = a + b - c
        pa, pb, pc = abs(p - a), abs(p - b), abs(p - c)
        if pa <= pb and pa <= pc:
            return a
        return b if pb <= pc else c

    recon = bytearray(h * stride)
    in_off = 0
    for y in range(h):
        ftype = raw[in_off]
        in_off += 1
        row_start = y * stride
        prev_start = (y - 1) * stride
        for x in range(stride):
            v = raw[in_off]
            in_off += 1
            a = recon[row_start + x - bpp] if x >= bpp else 0
            b = recon[prev_start + x] if y > 0 else 0
            c = recon[prev_start + x - bpp] if (y > 0 and x >= bpp) else 0
            if ftype == 0:
                recon[row_start + x] = v
            elif ftype == 1:
                recon[row_start + x] = (v + a) & 0xFF
            elif ftype == 2:
                recon[row_start + x] = (v + b) & 0xFF
            elif ftype == 3:
                recon[row_start + x] = (v + ((a + b) >> 1)) & 0xFF
            elif ftype == 4:
                recon[row_start + x] = (v + _paeth(a, b, c)) & 0xFF
            else:
                raise RuntimeError(f"Unsupported PNG filter type: {ftype}")

    rgba = bytearray(64 * 64 * 4)
    for y in range(min(h, 64)):
        for x in range(min(w, 64)):
            si = y * stride + x * bpp
            di = (y * 64 + x) * 4
            if color_type == 6:
                rgba[di : di + 4] = recon[si : si + 4]
            elif color_type == 2:
                rgba[di : di + 3] = recon[si : si + 3]
                rgba[di + 3] = 255
            elif color_type == 3:
                idx = recon[si]
                r, g, b = palette[idx] if idx < len(palette) else (0, 0, 0)
                a = trns[idx] if idx < len(trns) else 255
                rgba[di : di + 4] = bytes((r, g, b, a))
            elif color_type == 0:
                v = recon[si]
                rgba[di : di + 4] = bytes((v, v, v, 255))
            elif color_type == 4:
                v, a = recon[si], recon[si + 1]
                rgba[di : di + 4] = bytes((v, v, v, a))
    return rgba


def create_starter_skin_rgba64() -> bytearray:
    """Generates a clean 64x64 starter character skin (emerald hoodie + jeans) ready for editing."""
    buf = bytearray(64 * 64 * 4)

    def _fill(x0: int, y0: int, w: int, h: int, col: tuple[int, int, int, int]) -> None:
        r, g, b, a = col
        for yy in range(max(0, y0), min(64, y0 + h)):
            for xx in range(max(0, x0), min(64, x0 + w)):
                i = (yy * 64 + xx) * 4
                buf[i] = r
                buf[i + 1] = g
                buf[i + 2] = b
                buf[i + 3] = a

    skin = (232, 186, 148, 255)
    hair = (54, 40, 32, 255)
    eye_w = (242, 245, 250, 255)
    eye_p = (46, 146, 232, 255)
    mouth = (168, 108, 84, 255)
    shirt = (27, 186, 96, 255)
    shirt_dk = (19, 138, 72, 255)
    pants = (52, 78, 136, 255)
    shoes = (42, 46, 56, 255)

    # Head base + hair + face
    _fill(0, 8, 32, 8, skin)
    _fill(8, 0, 16, 8, hair)
    _fill(0, 8, 32, 2, hair)
    _fill(16, 8, 16, 6, hair)
    _fill(9, 11, 1, 1, eye_w)
    _fill(10, 11, 1, 1, eye_p)
    _fill(13, 11, 1, 1, eye_p)
    _fill(14, 11, 1, 1, eye_w)
    _fill(11, 13, 2, 1, mouth)

    # Torso (emerald hoodie)
    _fill(16, 16, 24, 16, shirt)
    _fill(20, 20, 8, 2, shirt_dk)
    _fill(23, 22, 2, 10, shirt_dk)

    # Right & Left Arms (sleeves + hands)
    for ax, ay in ((40, 16), (32, 48)):
        _fill(ax, ay, 16, 12, shirt)
        _fill(ax, ay + 12, 16, 4, skin)

    # Right & Left Legs (jeans + sneakers)
    for lx, ly in ((0, 16), (16, 48)):
        _fill(lx, ly, 16, 13, pants)
        _fill(lx, ly + 13, 16, 3, shoes)

    return buf


def flood_fill_rgba64(
    rgba: bytearray,
    start_x: int,
    start_y: int,
    new_col: tuple[int, int, int, int],
) -> bool:
    """4-way flood fill on a 64x64 RGBA buffer. Returns True if any pixel changed."""
    if not (0 <= start_x < 64 and 0 <= start_y < 64):
        return False
    si = (start_y * 64 + start_x) * 4
    target = (rgba[si], rgba[si + 1], rgba[si + 2], rgba[si + 3])
    if target == new_col:
        return False
    r, g, b, a = new_col
    stack = [(start_x, start_y)]
    visited: set[tuple[int, int]] = set()
    while stack:
        x, y = stack.pop()
        if (x, y) in visited or not (0 <= x < 64 and 0 <= y < 64):
            continue
        i = (y * 64 + x) * 4
        if (rgba[i], rgba[i + 1], rgba[i + 2], rgba[i + 3]) != target:
            continue
        visited.add((x, y))
        rgba[i] = r
        rgba[i + 1] = g
        rgba[i + 2] = b
        rgba[i + 3] = a
        stack.extend(((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)))
    return bool(visited)


def _browse_skin_png_dialog() -> str | None:
    """Opens a native PNG file picker via stdlib tkinter (returns None if unavailable)."""
    try:
        import tkinter as tk
        from tkinter import filedialog
        root = tk.Tk()
        root.withdraw()
        try:
            root.attributes("-topmost", True)
        except Exception:
            pass
        selected = filedialog.askopenfilename(
            title="Select Minecraft Skin PNG (64x64 or 64x32)",
            filetypes=[("Minecraft Skin PNG", "*.png"), ("All Files", "*.*")],
        )
        root.destroy()
        return selected or None
    except Exception:
        return None



# ============================================================
# JAVA RUNTIME MANAGER (LOCAL DISCOVERY + ADOPTIUM TEMURIN)
# ============================================================

def get_java_executable(java_dir: Path) -> Path:
    """Locates the java executable inside java_dir for the current OS."""
    os_name = get_os_name()
    if os_name == "windows":
        candidates = [java_dir / "bin" / "java.exe"]
    elif os_name == "osx":
        candidates = [
            java_dir / "Contents" / "Home" / "bin" / "java",
            java_dir / "bin" / "java",
        ]
    else:
        candidates = [java_dir / "bin" / "java"]

    for candidate in candidates:
        if candidate.is_file():
            return candidate

    target_name = "java.exe" if os_name == "windows" else "java"
    for match in java_dir.rglob(target_name):
        if match.is_file() and match.parent.name == "bin":
            return match

    return candidates[0]


def get_java_major_version(java_exe: Path) -> int | None:
    """Runs `java -version` and returns its major version (e.g., 8, 17, 21) or None."""
    try:
        proc = subprocess.run(
            [str(java_exe), "-version"],
            capture_output=True,
            text=True,
            timeout=10,
        )
    except (OSError, subprocess.SubprocessError):
        return None

    output = f"{proc.stdout}\n{proc.stderr}"
    match = re.search(r'version\s+"(\d+)(?:\.(\d+))?', output)
    if not match:
        return None

    major = int(match.group(1))
    if major == 1 and match.group(2):
        return int(match.group(2))
    return major


def get_launcher_java_search_dirs(
    meta_dir: Path,
    required_major: int,
) -> list[tuple[str, Path]]:
    """Returns ordered (label, directory) pairs where launchers store Java runtimes."""
    os_name = get_os_name()
    home = Path.home()

    dirs: list[tuple[str, Path]] = [
        ("Cached Runtime", meta_dir / "runtime" / f"java-{required_major}"),
        ("Meta (Modrinth)", meta_dir / "java_versions"),
        ("Meta (Official)", meta_dir / "runtime"),
        ("Meta (Prism/MultiMC)", meta_dir / "java"),
        ("Meta (CurseForge)", meta_dir / "Install" / "runtime"),
        ("Meta (ATLauncher)", meta_dir / "runtimes" / "minecraft"),
    ]

    if os_name == "windows":
        appdata = Path(os.environ["APPDATA"]) if os.environ.get("APPDATA") else None
        localappdata = (
            Path(os.environ["LOCALAPPDATA"]) if os.environ.get("LOCALAPPDATA") else None
        )
        prog_x86 = (
            Path(os.environ["ProgramFiles(x86)"])
            if os.environ.get("ProgramFiles(x86)")
            else None
        )

        if appdata:
            dirs.extend([
                ("ModrinthApp", appdata / "ModrinthApp" / "meta" / "java_versions"),
                ("ModrinthApp (Legacy)", appdata / "com.modrinth.theseus" / "meta" / "java_versions"),
                ("Prism Launcher", appdata / "PrismLauncher" / "java"),
                ("Official Launcher", appdata / ".minecraft" / "runtime"),
                ("ATLauncher", appdata / "ATLauncher" / "runtimes" / "minecraft"),
                ("GDLauncher", appdata / "gdlauncher_next" / "java"),
                ("MultiMC", appdata / "MultiMC" / "java"),
                ("Feather Launcher", appdata / ".feather" / "java"),
            ])
        if localappdata:
            dirs.extend([
                (
                    "Official Launcher (MS Store)",
                    localappdata
                    / "Packages"
                    / "Microsoft.4297127D64EC6_8wekyb3d8bbwe"
                    / "LocalCache"
                    / "Local"
                    / "runtime",
                ),
                ("Official Launcher (Mojang)", localappdata / "Mojang" / "runtime"),
                ("GDLauncher Carbon", localappdata / "gdlauncher_carbon" / "java"),
            ])
        if prog_x86:
            dirs.append(
                ("Official Launcher (Program Files)", prog_x86 / "Minecraft Launcher" / "runtime")
            )
        dirs.extend([
            ("CurseForge", home / "curseforge" / "minecraft" / "Install" / "runtime"),
            ("Lunar Client", home / ".lunarclient" / "jre"),
        ])

    elif os_name == "osx":
        app_support = home / "Library" / "Application Support"
        dirs.extend([
            ("ModrinthApp", app_support / "ModrinthApp" / "meta" / "java_versions"),
            ("ModrinthApp (Legacy)", app_support / "com.modrinth.theseus" / "meta" / "java_versions"),
            ("Prism Launcher", app_support / "PrismLauncher" / "java"),
            ("Official Launcher", app_support / "minecraft" / "runtime"),
            ("CurseForge", home / "Documents" / "curseforge" / "minecraft" / "Install" / "runtime"),
            ("ATLauncher", app_support / "ATLauncher" / "runtimes" / "minecraft"),
            ("GDLauncher", app_support / "gdlauncher_next" / "java"),
            ("Lunar Client", home / ".lunarclient" / "jre"),
        ])

    else:
        local_share = home / ".local" / "share"
        config_dir = home / ".config"
        dirs.extend([
            ("ModrinthApp", local_share / "ModrinthApp" / "meta" / "java_versions"),
            ("ModrinthApp (Legacy)", config_dir / "com.modrinth.theseus" / "meta" / "java_versions"),
            ("ModrinthApp (Legacy)", local_share / "com.modrinth.theseus" / "meta" / "java_versions"),
            ("Prism Launcher", local_share / "PrismLauncher" / "java"),
            (
                "Prism Launcher (Flatpak)",
                home / ".var" / "app" / "org.prismlauncher.PrismLauncher" / "data" / "PrismLauncher" / "java",
            ),
            ("Official Launcher", home / ".minecraft" / "runtime"),
            ("CurseForge", home / "curseforge" / "minecraft" / "Install" / "runtime"),
            ("ATLauncher", local_share / "ATLauncher" / "runtimes" / "minecraft"),
            ("GDLauncher", config_dir / "gdlauncher_next" / "java"),
            ("GDLauncher", local_share / "gdlauncher_next" / "java"),
            ("Lunar Client", home / ".lunarclient" / "jre"),
        ])

    return dirs


def find_existing_java(
    meta_dir: Path,
    required_major: int = DEFAULT_JAVA_MAJOR,
) -> tuple[Path, str] | None:
    """
    Searches launcher-managed runtimes, JAVA_HOME, and PATH for a Java runtime
    matching required_major. Returns (java_exe, source_label) or None.
    """
    target_name = "java.exe" if get_os_name() == "windows" else "java"
    seen: set[Path] = set()

    def check_candidate(candidate: Path, label: str) -> tuple[Path, str] | None:
        try:
            resolved = candidate.resolve()
        except OSError:
            return None
        if resolved in seen or not resolved.is_file():
            return None
        seen.add(resolved)
        if get_java_major_version(resolved) == required_major:
            return resolved, label
        return None

    for label, search_dir in get_launcher_java_search_dirs(meta_dir, required_major):
        if not search_dir.is_dir():
            continue
        try:
            for match in search_dir.rglob(target_name):
                if match.parent.name != "bin":
                    continue
                found = check_candidate(match, label)
                if found:
                    return found
        except OSError:
            continue

    java_home = os.environ.get("JAVA_HOME")
    if java_home:
        found = check_candidate(Path(java_home) / "bin" / target_name, "JAVA_HOME")
        if found:
            return found

    path_java = shutil.which(target_name)
    if path_java:
        found = check_candidate(Path(path_java), "System PATH")
        if found:
            return found

    return None


def ensure_java(
    meta_dir: Path,
    required_major: int = DEFAULT_JAVA_MAJOR,
    custom_java_path: str | None = None,
) -> tuple[Path, int]:
    """
    Ensures a Java runtime matching required_major is available.
    Checks --java-path, existing launchers/system, or downloads Adoptium Temurin.
    Returns (java_exe_path, detected_major_version).
    """
    if custom_java_path:
        custom_exe = resolve_path(custom_java_path)
        if custom_exe.is_dir():
            custom_exe = get_java_executable(custom_exe)
        if not custom_exe.is_file():
            raise FileNotFoundError(f"Custom Java executable not found: {custom_exe}")
        detected = get_java_major_version(custom_exe) or required_major
        print(f"[JAVA] Using custom Java ({detected}): {custom_exe}")
        return custom_exe, detected

    existing = find_existing_java(meta_dir, required_major)
    if existing:
        java_exe, source = existing
        print(f"[JAVA] Using existing Java {required_major} ({source}): {java_exe}")
        return java_exe, required_major

    java_dir = meta_dir / "runtime" / f"java-{required_major}"
    print()
    print("=" * 60)
    print(f" Downloading Java {required_major} (Adoptium Temurin)")
    print("=" * 60)

    adoptium_os, adoptium_arch = get_adoptium_os_arch(required_major)
    api_url = ADOPTIUM_API_TEMPLATE.format(major=required_major)
    query = urllib.parse.urlencode({
        "architecture": adoptium_arch,
        "image_type": "jre",
        "os": adoptium_os,
        "vendor": "eclipse",
    })
    releases = get_json(f"{api_url}?{query}")
    if not releases:
        # Fallback to JDK if JRE is unavailable for that version/platform
        query_jdk = urllib.parse.urlencode({
            "architecture": adoptium_arch,
            "image_type": "jdk",
            "os": adoptium_os,
            "vendor": "eclipse",
        })
        releases = get_json(f"{api_url}?{query_jdk}")
    if not releases:
        raise RuntimeError(
            f"No Adoptium Java {required_major} build found for {adoptium_os}/{adoptium_arch}. "
            f"Install Java {required_major} manually and pass --java-path."
        )

    pkg = releases[0]["binary"]["package"]
    download_url = pkg["link"]
    archive_name = pkg["name"]

    java_dir.mkdir(parents=True, exist_ok=True)
    archive_path = java_dir / archive_name

    try:
        download(download_url, archive_path, force=True)
        print(f"[JAVA] Extracting {archive_name}...")
        if archive_name.endswith(".zip"):
            with ZipFile(archive_path, "r") as zf:
                zf.extractall(java_dir)
        elif archive_name.endswith((".tar.gz", ".tgz")):
            with tarfile.open(archive_path, "r:gz") as tf:
                if sys.version_info >= (3, 12):
                    tf.extractall(java_dir, filter="data")
                else:
                    tf.extractall(java_dir)
        else:
            raise RuntimeError(f"Unsupported Java archive format: {archive_name}")
    finally:
        if archive_path.exists():
            archive_path.unlink(missing_ok=True)

    java_exe = get_java_executable(java_dir)
    if not java_exe.is_file():
        raise RuntimeError(f"Java executable not found after extraction in {java_dir}")

    if get_os_name() != "windows":
        try:
            current_mode = java_exe.stat().st_mode
            safe_chmod(
                java_exe,
                current_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH,
            )
        except OSError:
            pass

    detected = get_java_major_version(java_exe) or required_major
    print(f"[JAVA] Ready: {java_exe} (Java {detected})")
    return java_exe, detected


# ============================================================
# LOCAL LAUNCHER METADATA DISCOVERY
# ============================================================

def get_launcher_meta_search_dirs(meta_dir: Path) -> list[tuple[str, Path]]:
    """
    Returns deduplicated (label, root_dir) pairs for local Minecraft launchers
    so version JSONs, client JARs, libraries, and assets can be reused instead
    of re-downloaded.
    """
    os_name = get_os_name()
    home = Path.home()

    candidates: list[tuple[str, Path]] = [
        ("Primary Meta", meta_dir),
    ]

    if os_name == "windows":
        appdata = Path(os.environ["APPDATA"]) if os.environ.get("APPDATA") else None
        if appdata:
            candidates.extend([
                ("Official Launcher", appdata / ".minecraft"),
                ("ModrinthApp", appdata / "ModrinthApp" / "meta"),
                ("ModrinthApp (Legacy)", appdata / "com.modrinth.theseus" / "meta"),
                ("Prism Launcher", appdata / "PrismLauncher"),
                ("MultiMC", appdata / "MultiMC"),
                ("ATLauncher", appdata / "ATLauncher"),
                ("GDLauncher", appdata / "gdlauncher_next" / "datastore"),
            ])
        candidates.extend([
            ("Default ~/.minecraft", home / ".minecraft"),
            ("CurseForge", home / "curseforge" / "minecraft" / "Install"),
        ])
    elif os_name == "osx":
        app_support = home / "Library" / "Application Support"
        candidates.extend([
            ("Official Launcher", app_support / "minecraft"),
            ("Default ~/.minecraft", home / ".minecraft"),
            ("ModrinthApp", app_support / "ModrinthApp" / "meta"),
            ("ModrinthApp (Legacy)", app_support / "com.modrinth.theseus" / "meta"),
            ("Prism Launcher", app_support / "PrismLauncher"),
            ("ATLauncher", app_support / "ATLauncher"),
            ("CurseForge", home / "Documents" / "curseforge" / "minecraft" / "Install"),
        ])
    else:
        local_share = home / ".local" / "share"
        config_dir = home / ".config"
        candidates.extend([
            ("Official Launcher", home / ".minecraft"),
            ("ModrinthApp", local_share / "ModrinthApp" / "meta"),
            ("ModrinthApp (Legacy)", config_dir / "com.modrinth.theseus" / "meta"),
            ("ModrinthApp (Legacy)", local_share / "com.modrinth.theseus" / "meta"),
            ("Prism Launcher", local_share / "PrismLauncher"),
            (
                "Prism Launcher (Flatpak)",
                home / ".var" / "app" / "org.prismlauncher.PrismLauncher" / "data" / "PrismLauncher",
            ),
            ("ATLauncher", local_share / "ATLauncher"),
            ("CurseForge", home / "curseforge" / "minecraft" / "Install"),
        ])

    unique: list[tuple[str, Path]] = []
    seen: set[Path] = set()
    for label, path in candidates:
        try:
            resolved = path.resolve()
        except OSError:
            continue
        if resolved in seen:
            continue
        if label == "Primary Meta" or resolved.is_dir():
            seen.add(resolved)
            unique.append((label, resolved))
    return unique


def find_existing_meta_file(
    rel_paths: list[str],
    meta_search_dirs: list[tuple[str, Path]],
    expected_sha1: str | None = None,
) -> tuple[Path, str] | None:
    """
    Searches discovered meta directories for any of rel_paths.
    Optionally verifies SHA-1 if expected_sha1 is provided.
    Returns (found_path, source_label) or None.
    """
    expected = expected_sha1.lower() if expected_sha1 else None
    for label, root in meta_search_dirs:
        for rel in rel_paths:
            candidate = root / rel
            if not candidate.is_file():
                continue
            if expected:
                try:
                    if compute_hash(candidate, "sha1") != expected:
                        continue
                except OSError:
                    continue
            return candidate, label
    return None


def scan_existing_meta_summary(
    meta_dir: Path,
    mc_version: str,
    loader: str,
) -> list[tuple[str, Path]]:
    """Discovers existing local Minecraft launcher meta folders and logs reusable ones."""
    search_dirs = get_launcher_meta_search_dirs(meta_dir)
    external = [(lbl, p) for lbl, p in search_dirs if lbl != "Primary Meta"]
    if external:
        print(
            f"[META] Found {len(external)} local launcher metadata folder(s) "
            f"to check for Minecraft {mc_version} ({loader}) files:"
        )
        for lbl, p in external:
            print(f"       - {lbl}: {p}")
    return search_dirs


# ============================================================
# UNIVERSAL MODPACK INSPECTOR & INSTALLER
# (Modrinth .mrpack, CurseForge .zip, Prism/MultiMC .zip,
#  ATLauncher .zip, Technic .zip)
# ============================================================

SUPPORTED_MODPACK_FORMATS = (
    "Modrinth (.mrpack)",
    "CurseForge (.zip)",
    "Prism/MultiMC (.zip)",
    "ATLauncher (.zip)",
    "Technic (.zip)",
)

CURSEFORGE_API_BASE = "https://api.curseforge.com/v1"
CURSETOOLS_API_BASE = os.environ.get(
    "CF_API_BASE_URL", "https://api.curse.tools/v1/cf"
).rstrip("/")
CFWIDGET_API_BASE = "https://api.cfwidget.com"


def _cf_cdn_urls(file_id: int, file_name: str) -> list[str]:
    """Builds candidate CurseForge ForgeCDN fallback URLs for a file ID and filename."""
    part1 = file_id // 1000
    part2 = file_id % 1000
    encoded_name = urllib.parse.quote(file_name)
    return [
        f"https://edge.forgecdn.net/files/{part1}/{part2}/{encoded_name}",
        f"https://mediafilez.forgecdn.net/files/{part1}/{part2}/{encoded_name}",
    ]


def _cf_api_get(path: str, cf_api_key: str | None = None, quiet: bool = True):
    """
    Calls the CurseForge v1 REST API.
    Uses official api.curseforge.com when cf_api_key is set, or the keyless
    api.curse.tools/v1/cf proxy otherwise.
    """
    rel = path if path.startswith("/") else f"/{path}"
    if cf_api_key:
        return get_json(
            f"{CURSEFORGE_API_BASE}{rel}",
            quiet=quiet,
            headers={"x-api-key": cf_api_key},
        )
    try:
        return get_json(f"{CURSETOOLS_API_BASE}{rel}", quiet=quiet)
    except Exception as exc:
        raise RuntimeError(
            f"Keyless CurseForge proxy ({CURSETOOLS_API_BASE}) failed: {exc}. "
            "Pass --cf-api-key (or set CF_API_KEY) to query api.curseforge.com directly."
        ) from exc


def _cf_api_post(path: str, payload: dict, cf_api_key: str | None = None):
    """
    Sends a JSON POST to the CurseForge v1 REST API (official with key, or
    keyless api.curse.tools/v1/cf proxy otherwise).
    """
    rel = path if path.startswith("/") else f"/{path}"
    base = CURSEFORGE_API_BASE if cf_api_key else CURSETOOLS_API_BASE
    headers = {
        "Content-Type": "application/json",
        "Accept": "application/json",
        "User-Agent": USER_AGENT,
    }
    if cf_api_key:
        headers["x-api-key"] = cf_api_key
    req = urllib.request.Request(
        f"{base}{rel}",
        data=json.dumps(payload).encode("utf-8"),
        headers=headers,
        method="POST",
    )
    with urllib.request.urlopen(req, timeout=HTTP_TIMEOUT) as resp:
        return json.loads(resp.read().decode("utf-8"))


def _find_archive_member(zf: ZipFile, target_name: str) -> tuple[str, str] | None:
    """
    Finds target_name at the archive root or inside a single top-level wrapper folder.
    Returns (member_path, root_prefix) or None if not found.
    """
    names = zf.namelist()
    if target_name in names:
        return target_name, ""

    # Check one directory level deep (common when users zip an instance folder)
    suffix = f"/{target_name}"
    for name in names:
        if name.endswith(suffix):
            prefix = name[: -len(target_name)]
            if prefix.count("/") == 1:
                return name, prefix
    return None


def _parse_loader_id_string(loader_id: str) -> tuple[str | None, str | None]:
    """
    Parses CurseForge/ATLauncher/Technic loader ID strings like:
      'fabric-0.16.9', 'forge-47.3.0', 'neoforge-21.4.123', 'quilt-0.26.4',
      '1.12.2-forge-14.23.5.2859', 'vanilla'.
    Returns (loader_name, loader_version).
    """
    raw = loader_id.strip()
    lower = raw.lower()

    for prefix, canonical in (
        ("neoforge-", "neoforge"),
        ("fabric-", "fabric"),
        ("quilt-", "quilt"),
        ("forge-", "forge"),
    ):
        if lower.startswith(prefix):
            return canonical, raw[len(prefix):]

    # Handle IDs like '1.20.1-forge-47.2.0' or 'fabric-loader-0.15.11-1.20.4'
    m = re.search(r"(neoforge|fabric-loader|fabric|quilt-loader|quilt|forge)[-_]([A-Za-z0-9.+_-]+)", raw, re.I)
    if m:
        kind = m.group(1).lower().replace("-loader", "")
        ver = m.group(2)
        return kind, ver

    if lower == "vanilla":
        return "vanilla", None

    return None, None


def inspect_modpack_archive(archive_path: Path) -> dict:
    """
    Inspects a local modpack archive (.mrpack or .zip) without modifying profile_dir.
    Detects format and extracts pack name, version, Minecraft version, loader,
    and loader version.
    """
    if not archive_path.is_file():
        raise FileNotFoundError(f"Modpack file not found: {archive_path}")

    try:
        zf = ZipFile(archive_path, "r")
    except Exception as exc:
        raise RuntimeError(f"Could not open modpack archive '{archive_path}': {exc}") from exc

    with zf:
        # 1. Modrinth (.mrpack)
        found = _find_archive_member(zf, "modrinth.index.json")
        if found:
            member, prefix = found
            index = json.loads(zf.read(member).decode("utf-8"))
            deps = index.get("dependencies") or {}
            mc_ver = deps.get("minecraft")

            loader = "vanilla"
            loader_ver = None
            if "fabric-loader" in deps:
                loader, loader_ver = "fabric", deps["fabric-loader"]
            elif "quilt-loader" in deps:
                loader, loader_ver = "quilt", deps["quilt-loader"]
            elif "neoforge" in deps:
                loader, loader_ver = "neoforge", deps["neoforge"]
            elif "forge" in deps:
                loader, loader_ver = "forge", deps["forge"]

            return {
                "format": "modrinth",
                "format_label": "Modrinth (.mrpack)",
                "prefix": prefix,
                "name": index.get("name") or archive_path.stem,
                "version_id": index.get("versionId", ""),
                "mc_version": mc_ver,
                "loader": loader,
                "loader_version": loader_ver,
            }

        # 2. CurseForge (.zip with manifest.json)
        found = _find_archive_member(zf, "manifest.json")
        if found:
            member, prefix = found
            manifest = json.loads(zf.read(member).decode("utf-8"))
            if "minecraft" in manifest or manifest.get("manifestType") == "minecraftModpack":
                mc_info = manifest.get("minecraft") or {}
                mc_ver = mc_info.get("version")
                mod_loaders = mc_info.get("modLoaders") or []

                selected_id = None
                for entry in mod_loaders:
                    if entry.get("primary") and entry.get("id"):
                        selected_id = entry["id"]
                        break
                if not selected_id and mod_loaders:
                    selected_id = mod_loaders[0].get("id")

                loader, loader_ver = (
                    _parse_loader_id_string(selected_id) if selected_id else ("vanilla", None)
                )
                return {
                    "format": "curseforge",
                    "format_label": "CurseForge (.zip)",
                    "prefix": prefix,
                    "name": manifest.get("name") or archive_path.stem,
                    "version_id": str(manifest.get("version") or ""),
                    "mc_version": mc_ver,
                    "loader": loader or "vanilla",
                    "loader_version": loader_ver,
                }

        # 3. Prism / MultiMC instance (.zip with mmc-pack.json)
        found = _find_archive_member(zf, "mmc-pack.json")
        if found:
            member, prefix = found
            mmc = json.loads(zf.read(member).decode("utf-8"))
            mc_ver = None
            loader = "vanilla"
            loader_ver = None

            for comp in mmc.get("components") or []:
                uid = (comp.get("uid") or "").lower()
                ver = comp.get("version")
                if uid == "net.minecraft":
                    mc_ver = ver
                elif uid == "net.fabricmc.fabric-loader":
                    loader, loader_ver = "fabric", ver
                elif uid == "org.quiltmc.quilt-loader":
                    loader, loader_ver = "quilt", ver
                elif uid in ("net.neoforged", "net.neoforged.neoforge"):
                    loader, loader_ver = "neoforge", ver
                elif uid == "net.minecraftforge":
                    loader, loader_ver = "forge", ver

            pack_name = archive_path.stem
            cfg_member = f"{prefix}instance.cfg"
            if cfg_member in zf.namelist():
                cfg_text = zf.read(cfg_member).decode("utf-8", errors="replace")
                for line in cfg_text.splitlines():
                    if line.startswith("name="):
                        pack_name = line.split("=", 1)[1].strip() or pack_name
                        break

            return {
                "format": "prism",
                "format_label": "Prism / MultiMC (.zip)",
                "prefix": prefix,
                "name": pack_name,
                "version_id": "",
                "mc_version": mc_ver,
                "loader": loader,
                "loader_version": loader_ver,
            }

        # 4. ATLauncher instance (.zip with instance.json)
        found = _find_archive_member(zf, "instance.json")
        if found:
            member, prefix = found
            atl = json.loads(zf.read(member).decode("utf-8"))
            launcher_block = atl.get("launcher") or {}
            mc_ver = atl.get("id") or launcher_block.get("minecraft")

            loader = "vanilla"
            loader_ver = None
            lv = launcher_block.get("loaderVersion") or {}
            if isinstance(lv, dict) and lv.get("type"):
                ltype = str(lv["type"]).lower()
                if "neoforge" in ltype:
                    loader = "neoforge"
                elif "fabric" in ltype:
                    loader = "fabric"
                elif "quilt" in ltype:
                    loader = "quilt"
                elif "forge" in ltype:
                    loader = "forge"
                loader_ver = lv.get("version")

            return {
                "format": "atlauncher",
                "format_label": "ATLauncher (.zip)",
                "prefix": prefix,
                "name": launcher_block.get("name") or archive_path.stem,
                "version_id": str(launcher_block.get("version") or ""),
                "mc_version": mc_ver,
                "loader": loader,
                "loader_version": loader_ver,
            }

        # 5. Technic pack (.zip with bin/modpack.jar or bin/version.json)
        found = _find_archive_member(zf, "bin/modpack.jar") or _find_archive_member(
            zf, "bin/version.json"
        )
        if found:
            member, prefix = found
            mc_ver = None
            loader = "forge"
            loader_ver = None

            ver_data = None
            if member.endswith("version.json"):
                try:
                    ver_data = json.loads(zf.read(member).decode("utf-8"))
                except Exception:
                    ver_data = None
            else:
                try:
                    with ZipFile(io.BytesIO(zf.read(member)), "r") as inner_zf:
                        if "version.json" in inner_zf.namelist():
                            ver_data = json.loads(
                                inner_zf.read("version.json").decode("utf-8")
                            )
                except Exception:
                    ver_data = None

            if isinstance(ver_data, dict):
                mc_ver = ver_data.get("inheritsFrom")
                vid = ver_data.get("id", "")
                parsed_loader, parsed_ver = _parse_loader_id_string(vid)
                if parsed_loader:
                    loader = parsed_loader
                if parsed_ver:
                    loader_ver = parsed_ver
                if not mc_ver and vid:
                    m_mc = re.match(r"(\d+\.\d+(?:\.\d+)?)", vid)
                    if m_mc:
                        mc_ver = m_mc.group(1)

            return {
                "format": "technic",
                "format_label": "Technic (.zip)",
                "prefix": prefix,
                "name": archive_path.stem,
                "version_id": "",
                "mc_version": mc_ver,
                "loader": loader,
                "loader_version": loader_ver,
            }

    raise RuntimeError(
        f"Unrecognized modpack format in '{archive_path.name}'. "
        f"Supported formats: {', '.join(SUPPORTED_MODPACK_FORMATS)}."
    )


def inspect_modpack_source(modpack_source: str) -> tuple[dict, Path, bool]:
    """
    Resolves a local path or downloads a URL modpack to a temporary file, then
    inspects its metadata.
    Returns (metadata_dict, local_archive_path, is_temp_file).
    Caller is responsible for deleting local_archive_path if is_temp_file is True.
    """
    cleaned = strip_quotes(modpack_source)
    if is_url(cleaned):
        suffix = ".mrpack" if cleaned.lower().endswith(".mrpack") else ".zip"
        tmp = tempfile.NamedTemporaryFile(suffix=suffix, delete=False)
        tmp.close()
        temp_path = Path(tmp.name)
        try:
            download(cleaned, temp_path, force=True)
            info = inspect_modpack_archive(temp_path)
            return info, temp_path, True
        except Exception:
            temp_path.unlink(missing_ok=True)
            raise

    local_path = resolve_path(cleaned)
    info = inspect_modpack_archive(local_path)
    return info, local_path, False


def _extract_zip_subtree(
    zf: ZipFile,
    src_prefix: str,
    dest_dir: Path,
    skip_top_dirs: set[str] | None = None,
) -> int:
    """Extracts all files under src_prefix inside zf into dest_dir safely."""
    count = 0
    for member in zf.namelist():
        if not member.startswith(src_prefix) or member.endswith("/"):
            continue
        rel_target = member[len(src_prefix):]
        if not rel_target:
            continue
        first_seg = rel_target.split("/", 1)[0]
        if skip_top_dirs and first_seg in skip_top_dirs:
            continue
        target = safe_join(dest_dir, rel_target)
        target.parent.mkdir(parents=True, exist_ok=True)
        with zf.open(member, "r") as src, open(target, "wb") as dst:
            shutil.copyfileobj(src, dst)
        count += 1
    return count


def _install_mrpack_archive(
    zf: ZipFile,
    prefix: str,
    profile_dir: Path,
    mods_cache_dir: Path | None = None,
    side: str = "client",
) -> None:
    """Installs files and overrides from an opened Modrinth .mrpack ZipFile."""
    index = json.loads(zf.read(f"{prefix}modrinth.index.json").decode("utf-8"))
    files = index.get("files") or []
    print(f"[MODPACK] Processing {len(files)} Modrinth file(s) for {side}...")

    for entry in files:
        env = entry.get("env") or {}
        if env.get(side) == "unsupported":
            continue

        relative_path = entry["path"]
        destination = safe_join(profile_dir, relative_path)
        hashes = entry.get("hashes") or {}
        urls = entry.get("downloads") or []

        if destination.is_file() and file_matches_hashes(destination, hashes):
            # Seed global ~/.mcmodscache if this file isn't cached yet
            if urls:
                cache_path = url_to_mod_cache_path(
                    urls[0], dest=destination, cache_dir=mods_cache_dir
                )
                if not cache_path.is_file():
                    try:
                        cache_path.parent.mkdir(parents=True, exist_ok=True)
                        shutil.copy2(destination, cache_path)
                    except OSError:
                        pass
            print(f"[MODPACK] [CACHE] {relative_path}")
            continue

        if not urls:
            raise RuntimeError(
                f"No download URLs provided for mrpack file: {relative_path}"
            )

        download_mod_cached(
            urls=urls,
            dest=destination,
            hashes=hashes,
            cache_dir=mods_cache_dir,
        )

    override_dirs = (
        ("overrides/", "server-overrides/")
        if side == "server"
        else ("overrides/", "client-overrides/")
    )
    for sub in override_dirs:
        extracted = _extract_zip_subtree(zf, f"{prefix}{sub}", profile_dir)
        if extracted:
            print(f"[MODPACK] Extracted {extracted} file(s) from {sub}")


def _cf_target_subdir(file_name: str, class_id: int | None = None) -> str:
    """Determines destination folder inside profile_dir for a CurseForge file."""
    if class_id == 12:
        return "resourcepacks"
    if class_id == 6552:
        return "shaderpacks"
    if file_name.lower().endswith(".jar"):
        return "mods"
    if file_name.lower().endswith(".zip"):
        return "resourcepacks"
    return "mods"


def _install_curseforge_archive(
    zf: ZipFile,
    prefix: str,
    profile_dir: Path,
    cf_api_key: str | None = None,
    mods_cache_dir: Path | None = None,
) -> None:
    """
    Installs a CurseForge modpack .zip:
      1. Downloads mod/resource files via CurseForge API (if --cf-api-key / CF_API_KEY)
         or falls back to public CFWidget metadata + CurseForge CDN URLs, using
         the ~/.mcmodscache/<url>.<ext> cache.
      2. Extracts overrides directory into profile_dir.
      3. Reports any third-party-restricted mods cleanly with manual download links.
    """
    manifest = json.loads(zf.read(f"{prefix}manifest.json").decode("utf-8"))
    files = manifest.get("files") or []
    print(f"[MODPACK] Processing {len(files)} CurseForge file(s)...")

    file_meta_map: dict[int, dict] = {}

    # Batch lookup via CurseForge API (official if key set, else keyless api.curse.tools proxy)
    if files:
        file_ids = [int(f["fileID"]) for f in files if "fileID" in f]
        for i in range(0, len(file_ids), 100):
            batch = file_ids[i : i + 100]
            try:
                payload = _cf_api_post(
                    "/mods/files", {"fileIds": batch}, cf_api_key=cf_api_key
                )
                for item in payload.get("data") or []:
                    file_meta_map[int(item["id"])] = item
            except Exception as exc:
                print(f"[MODPACK] CurseForge API batch lookup warning: {exc}")

    manual_links: list[str] = []
    project_cache: dict[int, dict] = {}

    for idx, entry in enumerate(files, start=1):
        project_id = int(entry["projectID"])
        file_id = int(entry["fileID"])
        required = entry.get("required", True)

        dl_url: str | None = None
        file_name: str | None = None
        expected_sha1: str | None = None
        class_id: int | None = None

        # 1. From official CurseForge API metadata
        api_item = file_meta_map.get(file_id)
        if api_item:
            file_name = api_item.get("fileName")
            dl_url = api_item.get("downloadUrl")
            for h in api_item.get("hashes") or []:
                if h.get("algo") == 1:
                    expected_sha1 = h.get("value")

        # 2. Fallback: public CFWidget metadata -> edge.forgecdn.net CDN URL
        if not file_name:
            if project_id not in project_cache:
                try:
                    project_cache[project_id] = get_json(
                        f"{CFWIDGET_API_BASE}/{project_id}", quiet=True
                    )
                except Exception:
                    project_cache[project_id] = {}
            proj = project_cache.get(project_id) or {}
            proj_type = str(proj.get("type") or "").lower()
            if "resource" in proj_type:
                class_id = 12
            elif "shader" in proj_type:
                class_id = 6552

            for f_obj in proj.get("files") or []:
                if int(f_obj.get("id", -1)) == file_id:
                    file_name = f_obj.get("name")
                    break

        if file_name and not dl_url:
            dl_urls = _cf_cdn_urls(file_id, file_name)
        elif dl_url:
            dl_urls = [dl_url] + (_cf_cdn_urls(file_id, file_name) if file_name else [])
        else:
            dl_urls = []

        if file_name and dl_urls:
            subdir = _cf_target_subdir(file_name, class_id)
            dest = safe_join(profile_dir, f"{subdir}/{file_name}")
            cf_hashes = {"sha1": expected_sha1} if expected_sha1 else None
            try:
                download_mod_cached(
                    urls=dl_urls,
                    dest=dest,
                    hashes=cf_hashes,
                    cache_dir=mods_cache_dir,
                    quiet=True,
                )
                if idx % 20 == 0 or idx == len(files):
                    print(f"[MODPACK] CurseForge progress: {idx}/{len(files)}")
                continue
            except Exception:
                pass

        if required:
            manual_links.append(
                f"https://www.curseforge.com/projects/{project_id}/files/{file_id}"
            )

    # Extract overrides folder
    overrides_name = (manifest.get("overrides") or "overrides").strip("/")
    extracted = _extract_zip_subtree(zf, f"{prefix}{overrides_name}/", profile_dir)
    if extracted:
        print(f"[MODPACK] Extracted {extracted} file(s) from {overrides_name}/")

    if manual_links:
        print()
        print(
            f"[MODPACK] Warning: {len(manual_links)} CurseForge file(s) could not be "
            "downloaded automatically (author disabled 3rd-party downloads or API key needed)."
        )
        print("          Download them into your profile's mods/ folder:")
        for link in manual_links[:15]:
            print(f"            - {link}")
        if len(manual_links) > 15:
            print(f"            ... and {len(manual_links) - 15} more.")
        if not cf_api_key:
            print("          Tip: Pass --cf-api-key or set CF_API_KEY for full CurseForge API lookup.")


def _install_prism_archive(zf: ZipFile, prefix: str, profile_dir: Path) -> None:
    """Installs a Prism Launcher / MultiMC instance .zip into profile_dir."""
    extracted = 0
    for game_sub in (".minecraft/", "minecraft/"):
        count = _extract_zip_subtree(zf, f"{prefix}{game_sub}", profile_dir)
        if count:
            extracted += count
            print(f"[MODPACK] Extracted {count} file(s) from {game_sub}")
    if extracted == 0:
        print("[MODPACK] No bundled .minecraft/ files found in Prism/MultiMC archive.")


def _install_atlauncher_archive(zf: ZipFile, prefix: str, profile_dir: Path) -> None:
    """Installs an ATLauncher instance .zip into profile_dir."""
    skip = {"instance.json", "logs", "crash-reports"}
    extracted = _extract_zip_subtree(zf, prefix, profile_dir, skip_top_dirs=skip)
    print(f"[MODPACK] Extracted {extracted} file(s) from ATLauncher pack.")


def _install_technic_archive(zf: ZipFile, prefix: str, profile_dir: Path) -> None:
    """Installs a Technic modpack .zip into profile_dir (skipping bin/)."""
    extracted = _extract_zip_subtree(zf, prefix, profile_dir, skip_top_dirs={"bin"})
    print(f"[MODPACK] Extracted {extracted} file(s) from Technic pack.")


def install_modpack(
    modpack_source: str,
    profile_dir: Path,
    cf_api_key: str | None = None,
    cached_archive: Path | None = None,
    mods_cache_dir: Path | None = None,
    side: str = "client",
) -> dict:
    """
    Universal modpack installer supporting:
      - Modrinth (.mrpack)
      - CurseForge (.zip)
      - Prism / MultiMC (.zip)
      - ATLauncher (.zip)
      - Technic (.zip)

    Accepts a local file path or http(s) URL. Tracks installation state in
    `<profile_dir>/.modpack_installed.json` so subsequent launches skip re-installing.
    Returns dict with: {"format", "name", "version_id", "mc_version", "loader", "loader_version"}.
    """
    profile_dir.mkdir(parents=True, exist_ok=True)
    marker_path = profile_dir / ".modpack_installed.json"
    legacy_marker_path = profile_dir / ".mrpack_installed.json"

    cleaned_source = strip_quotes(modpack_source)
    source_is_url = is_url(cleaned_source)
    canonical_source = (
        cleaned_source if source_is_url else str(resolve_path(cleaned_source))
    )

    for existing_marker in (marker_path, legacy_marker_path):
        if existing_marker.is_file():
            try:
                marker = json.loads(existing_marker.read_text(encoding="utf-8"))
                if (
                    marker.get("source") == canonical_source
                    and marker.get("side", "client") == side
                ):
                    print(
                        f"[MODPACK] Already installed ({marker.get('name', 'unknown')} "
                        f"{marker.get('versionId', '')}). Skipping installation."
                    )
                    return {
                        "format": marker.get("format", "modrinth"),
                        "name": marker.get("name"),
                        "version_id": marker.get("versionId", ""),
                        "mc_version": marker.get("mc_version"),
                        "loader": marker.get("loader"),
                        "loader_version": marker.get("loader_version"),
                    }
            except Exception as exc:
                print(f"[MODPACK] Warning: Could not read marker file ({exc}). Re-installing.")

    temp_file_path: Path | None = None
    try:
        if cached_archive and cached_archive.is_file():
            archive_path = cached_archive
            info = inspect_modpack_archive(archive_path)
        else:
            info, archive_path, is_temp = inspect_modpack_source(cleaned_source)
            if is_temp:
                temp_file_path = archive_path

        print()
        print("=" * 60)
        print(f" Installing {info['format_label']} Modpack ({side})")
        print("=" * 60)
        print(f"[MODPACK] Pack    : {info['name']} {info.get('version_id', '')}".strip())
        print(f"[MODPACK] MC Ver  : {info.get('mc_version') or 'unknown'}")
        loader_desc = info.get("loader") or "unknown"
        if info.get("loader_version"):
            loader_desc += f" ({info['loader_version']})"
        print(f"[MODPACK] Loader  : {loader_desc}")

        prefix = info.get("prefix", "")
        fmt = info["format"]

        with ZipFile(archive_path, "r") as zf:
            if fmt == "modrinth":
                _install_mrpack_archive(
                    zf,
                    prefix,
                    profile_dir,
                    mods_cache_dir=mods_cache_dir,
                    side=side,
                )
            elif fmt == "curseforge":
                _install_curseforge_archive(
                    zf,
                    prefix,
                    profile_dir,
                    cf_api_key=cf_api_key,
                    mods_cache_dir=mods_cache_dir,
                )
            elif fmt == "prism":
                _install_prism_archive(zf, prefix, profile_dir)
            elif fmt == "atlauncher":
                _install_atlauncher_archive(zf, prefix, profile_dir)
            elif fmt == "technic":
                _install_technic_archive(zf, prefix, profile_dir)
            else:
                raise RuntimeError(f"Unsupported modpack format: {fmt}")

        marker_data = {
            "source": canonical_source,
            "side": side,
            "format": fmt,
            "name": info["name"],
            "versionId": info.get("version_id", ""),
            "mc_version": info.get("mc_version"),
            "loader": info.get("loader"),
            "loader_version": info.get("loader_version"),
        }
        with open(marker_path, "w", encoding="utf-8") as f:
            json.dump(marker_data, f, indent=2)

        print("[MODPACK] Installation complete.")
        return info
    finally:
        if temp_file_path and temp_file_path.exists():
            temp_file_path.unlink(missing_ok=True)


# Backwards-compatible alias
install_mrpack = install_modpack


# ============================================================
# MAVEN & JAR MANIFEST HELPERS
# ============================================================

def maven_coord_to_path(coord: str) -> str:
    """
    Converts a Maven coordinate 'group:artifact:version[:classifier][@ext]'
    into a relative repository path.
    """
    ext = "jar"
    if "@" in coord:
        coord, ext = coord.rsplit("@", 1)

    parts = coord.split(":")
    if len(parts) < 3:
        raise ValueError(f"Invalid Maven coordinate: {coord}")

    group = parts[0].replace(".", "/")
    artifact = parts[1]
    version = parts[2]
    classifier = f"-{parts[3]}" if len(parts) >= 4 and parts[3] else ""

    return f"{group}/{artifact}/{version}/{artifact}-{version}{classifier}.{ext}"


def maven_dedup_key(coord: str) -> str:
    """
    Returns 'group:artifact[:classifier][:ext]' so loaders override vanilla versions
    of the same library while preserving distinct classifiers (e.g., natives/srg).
    """
    ext = "jar"
    if "@" in coord:
        coord, ext = coord.rsplit("@", 1)
    parts = coord.split(":")
    if len(parts) >= 4 and parts[3]:
        return f"{parts[0]}:{parts[1]}:{parts[3]}:{ext}"
    if len(parts) >= 2:
        return f"{parts[0]}:{parts[1]}::{ext}"
    return coord


def read_jar_manifest(jar_path: Path) -> dict[str, str]:
    """Parses META-INF/MANIFEST.MF from a JAR, unfolding RFC-style wrapped lines."""
    props: dict[str, str] = {}
    with ZipFile(jar_path, "r") as zf:
        if "META-INF/MANIFEST.MF" not in zf.namelist():
            return props
        raw = zf.read("META-INF/MANIFEST.MF").decode("utf-8", errors="replace")

    unfolded: list[str] = []
    for line in raw.splitlines():
        if line.startswith(" ") and unfolded:
            unfolded[-1] += line[1:]
        else:
            unfolded.append(line)

    for line in unfolded:
        if ":" in line:
            key, val = line.split(":", 1)
            props[key.strip()] = val.strip()
    return props


def version_sort_key(ver: str) -> tuple:
    """Converts a version string like '21.4.123-beta' into a comparable sort tuple."""
    tokens = re.split(r"[.\-+_]", ver)
    key = []
    for tok in tokens:
        if tok.isdigit():
            key.append((1, int(tok), ""))
        else:
            key.append((0, 0, tok.lower()))
    return tuple(key)


# ============================================================
# MOJANG METADATA & CLIENT JAR
# ============================================================

def resolve_mc_version(mc_version: str | None) -> str:
    """
    Resolves 'latest' / 'latest-release' / 'latest-snapshot' via Mojang's manifest.
    Returns explicit versions unchanged.
    """
    ver = (mc_version or DEFAULT_MC_VERSION).strip()
    lower = ver.lower()
    if lower in ("latest", "latest-release", "release"):
        manifest = get_json(MOJANG_MANIFEST_URL)
        latest = (manifest.get("latest") or {}).get("release")
        if not latest:
            raise RuntimeError("Could not determine latest Minecraft release from Mojang.")
        print(f"[MOJANG] Resolved '{ver}' -> {latest}")
        return latest
    if lower in ("latest-snapshot", "snapshot"):
        manifest = get_json(MOJANG_MANIFEST_URL)
        snap = (manifest.get("latest") or {}).get("snapshot")
        if not snap:
            raise RuntimeError("Could not determine latest Minecraft snapshot from Mojang.")
        print(f"[MOJANG] Resolved '{ver}' -> {snap}")
        return snap
    return ver


def get_mojang_version_json(
    mc_version: str,
    meta_dir: Path,
    meta_search_dirs: list[tuple[str, Path]],
) -> dict:
    """Loads from local meta dirs or downloads the Mojang version JSON."""
    rel = f"versions/{mc_version}/{mc_version}.json"
    found = find_existing_meta_file([rel], meta_search_dirs)
    if found:
        found_path, label = found
        if label != "Primary Meta":
            print(f"[META] Reusing {mc_version}.json from {label}: {found_path}")
        with open(found_path, "r", encoding="utf-8") as f:
            return json.load(f)

    manifest = get_json(MOJANG_MANIFEST_URL)
    for v in manifest.get("versions", []):
        if v.get("id") == mc_version:
            version_data = get_json(v["url"])
            version_json_path = meta_dir / "versions" / mc_version / f"{mc_version}.json"
            version_json_path.parent.mkdir(parents=True, exist_ok=True)
            with open(version_json_path, "w", encoding="utf-8") as f:
                json.dump(version_data, f, indent=2)
            return version_data

    raise RuntimeError(
        f"Minecraft version '{mc_version}' was not found in Mojang's version manifest."
    )


def ensure_client_jar(
    mc_version: str,
    mojang_json: dict,
    meta_dir: Path,
    meta_search_dirs: list[tuple[str, Path]],
) -> Path:
    """Reuses or downloads the vanilla client JAR for mc_version."""
    client_dl = mojang_json["downloads"]["client"]
    expected_sha1 = client_dl.get("sha1")
    rel = f"versions/{mc_version}/{mc_version}.jar"

    found = find_existing_meta_file([rel], meta_search_dirs, expected_sha1=expected_sha1)
    if found:
        found_path, label = found
        if label != "Primary Meta":
            print(f"[META] Reusing {mc_version}.jar from {label}: {found_path}")
        return found_path

    client_jar = meta_dir / "versions" / mc_version / f"{mc_version}.jar"
    download(client_dl["url"], client_jar)
    return client_jar


# ============================================================
# CLIENT LOADERS: FABRIC, QUILT, FORGE, NEOFORGE, CUSTOM
# ============================================================

def resolve_fabric_loader_version(mc_version: str, loader_version: str | None) -> str:
    """Resolves Fabric Loader version (explicit or latest stable for mc_version)."""
    if loader_version:
        return loader_version

    entries = get_json(f"{FABRIC_META_URL}/{mc_version}")
    if not entries:
        raise RuntimeError(f"No Fabric Loader versions found for Minecraft {mc_version}.")

    for entry in entries:
        loader = entry.get("loader", {})
        if loader.get("stable"):
            return loader["version"]
    return entries[0]["loader"]["version"]


def get_fabric_profile_json(
    mc_version: str,
    loader_version: str,
    meta_dir: Path,
    meta_search_dirs: list[tuple[str, Path]],
) -> dict:
    """Reuses or downloads the Fabric profile JSON."""
    profile_id = f"fabric-loader-{loader_version}-{mc_version}"
    rel = f"versions/{profile_id}/{profile_id}.json"

    found = find_existing_meta_file([rel], meta_search_dirs)
    if found:
        found_path, label = found
        if label != "Primary Meta":
            print(f"[META] Reusing Fabric profile from {label}: {found_path}")
        with open(found_path, "r", encoding="utf-8") as f:
            return json.load(f)

    url = f"{FABRIC_META_URL}/{mc_version}/{loader_version}/profile/json"
    data = get_json(url)
    dest = meta_dir / "versions" / profile_id / f"{profile_id}.json"
    dest.parent.mkdir(parents=True, exist_ok=True)
    with open(dest, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2)
    return data


def resolve_quilt_loader_version(mc_version: str, loader_version: str | None) -> str:
    """Resolves Quilt Loader version (explicit or latest non-beta for mc_version)."""
    if loader_version:
        return loader_version

    entries = get_json(f"{QUILT_META_URL}/{mc_version}")
    if not entries:
        raise RuntimeError(f"No Quilt Loader versions found for Minecraft {mc_version}.")

    for entry in entries:
        ver = entry.get("loader", {}).get("version", "")
        if ver and "beta" not in ver.lower() and "alpha" not in ver.lower():
            return ver
    return entries[0]["loader"]["version"]


def get_quilt_profile_json(
    mc_version: str,
    loader_version: str,
    meta_dir: Path,
    meta_search_dirs: list[tuple[str, Path]],
) -> dict:
    """Reuses or downloads the Quilt profile JSON."""
    profile_id = f"quilt-loader-{loader_version}-{mc_version}"
    rel = f"versions/{profile_id}/{profile_id}.json"

    found = find_existing_meta_file([rel], meta_search_dirs)
    if found:
        found_path, label = found
        if label != "Primary Meta":
            print(f"[META] Reusing Quilt profile from {label}: {found_path}")
        with open(found_path, "r", encoding="utf-8") as f:
            return json.load(f)

    url = f"{QUILT_META_URL}/{mc_version}/{loader_version}/profile/json"
    data = get_json(url)
    dest = meta_dir / "versions" / profile_id / f"{profile_id}.json"
    dest.parent.mkdir(parents=True, exist_ok=True)
    with open(dest, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2)
    return data


def resolve_forge_version(mc_version: str, loader_version: str | None) -> str:
    """Resolves Forge version (explicit or recommended/latest from promotions_slim.json)."""
    if loader_version:
        prefix = f"{mc_version}-"
        if loader_version.startswith(prefix):
            return loader_version[len(prefix):]
        return loader_version

    promos_data = get_json(FORGE_PROMOS_URL)
    promos = promos_data.get("promos") or {}
    for suffix in ("recommended", "latest"):
        key = f"{mc_version}-{suffix}"
        if key in promos:
            return str(promos[key])

    raise RuntimeError(
        f"No Forge version found for Minecraft {mc_version}. "
        "Try specifying an explicit version with --loader-version."
    )


def resolve_neoforge_version(mc_version: str, loader_version: str | None) -> str:
    """
    Resolves NeoForge version matching mc_version.
    For MC 1.<minor>.<patch> -> NeoForge <minor>.<patch>.* (e.g., 1.21.4 -> 21.4.*).
    For MC 1.<minor> -> NeoForge <minor>.0.* (e.g., 1.21 -> 21.0.*).
    """
    if loader_version:
        return loader_version

    data = get_json(NEOFORGE_VERSIONS_URL)
    versions: list[str] = data.get("versions") or []
    if not versions:
        raise RuntimeError("Could not retrieve NeoForge version list.")

    mc_parts = mc_version.split(".")
    if len(mc_parts) >= 2 and mc_parts[0] == "1":
        minor = mc_parts[1]
        patch = mc_parts[2] if len(mc_parts) >= 3 else "0"
        prefix = f"{minor}.{patch}."
    else:
        prefix = f"{mc_version}."

    matching = [v for v in versions if v.startswith(prefix)]
    if not matching:
        raise RuntimeError(
            f"No NeoForge releases found for Minecraft {mc_version} (looked for prefix '{prefix}')."
        )

    stable = [v for v in matching if "beta" not in v.lower() and "alpha" not in v.lower()]
    pool = stable if stable else matching
    pool.sort(key=version_sort_key)
    return pool[-1]


def ensure_installer_library(
    lib: dict,
    libraries_dir: Path,
    meta_search_dirs: list[tuple[str, Path]],
    installer_zf: ZipFile | None = None,
) -> Path | None:
    """
    Ensures a library entry from install_profile.json or version.json exists in libraries_dir.
    Checks:
      1. Already in primary libraries_dir
      2. Embedded inside installer JAR under `maven/<rel_path>`
      3. Existing in any discovered local launcher meta directory
      4. Download from artifact URL or fallback Maven repos
    Returns Path to the library file (or None if URL is empty and file is processor-generated).
    """
    name = lib.get("name", "")
    downloads = lib.get("downloads") or {}
    artifact = downloads.get("artifact") or {}

    rel_path = artifact.get("path")
    if not rel_path and name:
        rel_path = maven_coord_to_path(name)
    if not rel_path:
        return None

    dest = libraries_dir / rel_path
    expected_sha1 = artifact.get("sha1")

    # 1. Already present in primary libraries_dir
    if dest.is_file():
        if not expected_sha1 or compute_hash(dest, "sha1") == expected_sha1.lower():
            return dest

    # 2. Bundled inside the installer JAR under maven/
    if installer_zf is not None:
        bundled_member = f"maven/{rel_path}"
        if bundled_member in installer_zf.namelist():
            dest.parent.mkdir(parents=True, exist_ok=True)
            with installer_zf.open(bundled_member, "r") as src, open(dest, "wb") as dst:
                shutil.copyfileobj(src, dst)
            return dest

    # 3. Search existing local launcher libraries directories
    found = find_existing_meta_file(
        [f"libraries/{rel_path}"],
        meta_search_dirs,
        expected_sha1=expected_sha1,
    )
    if found:
        found_path, _ = found
        if found_path.resolve() != dest.resolve():
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(found_path, dest)
        return dest

    # 4. Download from explicit artifact URL
    if "artifact" in downloads:
        url = artifact.get("url", "")
        if not url:
            # Empty URL in Forge/NeoForge means it will be generated by a processor
            return dest
        download(url, dest)
        return dest

    # 5. Maven-style library entry without downloads.artifact
    candidate_urls: list[str] = []
    if lib.get("url"):
        base = lib["url"]
        if not base.endswith("/"):
            base += "/"
        candidate_urls.append(base + rel_path)
    for repo in FALLBACK_MAVEN_REPOS:
        url = repo + rel_path
        if url not in candidate_urls:
            candidate_urls.append(url)

    last_err: Exception | None = None
    for url in candidate_urls:
        try:
            download(url, dest)
            return dest
        except Exception as exc:
            last_err = exc
            continue

    raise RuntimeError(
        f"Failed to download library '{name or rel_path}' from all repositories."
    ) from last_err


def run_forge_style_installer(
    installer_jar: Path,
    mc_version: str,
    client_jar: Path,
    java_exe: Path,
    meta_dir: Path,
    meta_search_dirs: list[tuple[str, Path]],
    loader_label: str,
) -> dict:
    """
    Pure-Python headless installer for Forge (legacy & modern) and NeoForge.
    Extracts version.json, downloads installer libraries, and executes client-side
    processors (BinaryPatcher, JarSplitter, AutoRenamingTool, etc.) using java_exe.
    Returns the extracted loader version JSON dict.
    """
    libraries_dir = meta_dir / "libraries"
    libraries_dir.mkdir(parents=True, exist_ok=True)

    with ZipFile(installer_jar, "r") as zf:
        if "install_profile.json" not in zf.namelist():
            raise RuntimeError(
                f"Invalid {loader_label} installer JAR: missing install_profile.json"
            )

        install_profile = json.loads(zf.read("install_profile.json").decode("utf-8"))

        # --- Legacy Forge format (pre-1.13: contains 'install' + 'versionInfo') ---
        if "versionInfo" in install_profile and "install" in install_profile:
            install_info = install_profile["install"]
            version_json = install_profile["versionInfo"]
            version_id = version_json["id"]

            # Extract universal Forge JAR into libraries/
            universal_member = install_info.get("filePath")
            universal_coord = install_info.get("path")
            if universal_member and universal_coord and universal_member in zf.namelist():
                target_lib = libraries_dir / maven_coord_to_path(universal_coord)
                target_lib.parent.mkdir(parents=True, exist_ok=True)
                with zf.open(universal_member, "r") as src, open(target_lib, "wb") as dst:
                    shutil.copyfileobj(src, dst)

            out_json_path = meta_dir / "versions" / version_id / f"{version_id}.json"
            out_json_path.parent.mkdir(parents=True, exist_ok=True)
            with open(out_json_path, "w", encoding="utf-8") as f:
                json.dump(version_json, f, indent=2)
            print(f"[{loader_label.upper()}] Legacy profile prepared: {version_id}")
            return version_json

        # --- Modern Forge / NeoForge format (spec 0 / spec 1) ---
        json_member = install_profile.get("json", "/version.json").lstrip("/")
        if json_member not in zf.namelist():
            raise RuntimeError(
                f"Invalid {loader_label} installer JAR: missing '{json_member}'"
            )

        version_json = json.loads(zf.read(json_member).decode("utf-8"))
        version_id = version_json.get("id") or install_profile.get("version")
        if not version_id:
            raise RuntimeError(f"Could not determine version ID from {loader_label} installer.")

        out_json_path = meta_dir / "versions" / version_id / f"{version_id}.json"
        marker_path = meta_dir / "versions" / version_id / ".installer_complete.json"

        # Fast-path: check if processors already completed for this installer
        installer_sha1 = compute_hash(installer_jar, "sha1")
        if out_json_path.is_file() and marker_path.is_file():
            try:
                marker = json.loads(marker_path.read_text(encoding="utf-8"))
                if marker.get("installer_sha1") == installer_sha1:
                    print(
                        f"[{loader_label.upper()}] Already installed ({version_id}). "
                        "Skipping processors."
                    )
                    return json.loads(out_json_path.read_text(encoding="utf-8"))
            except Exception:
                pass

        print()
        print("=" * 60)
        print(f" Running {loader_label} Client Installer ({version_id})")
        print("=" * 60)

        # 1. Download all installer libraries
        installer_libs = install_profile.get("libraries") or []
        print(f"[{loader_label.upper()}] Ensuring {len(installer_libs)} installer library(s)...")
        for lib in installer_libs:
            ensure_installer_library(lib, libraries_dir, meta_search_dirs, installer_zf=zf)

        # 2. Resolve data tokens & extract embedded files (e.g., /data/client.lzma)
        with tempfile.TemporaryDirectory(prefix="mc_installer_") as tmp_dir_str:
            tmp_dir = Path(tmp_dir_str)

            def resolve_bracket_coord(token: str) -> str:
                inner = token[1:-1]
                return str(libraries_dir / maven_coord_to_path(inner))

            data_vars: dict[str, str] = {
                "SIDE": "client",
                "MINECRAFT_JAR": str(client_jar),
                "MINECRAFT_VERSION": mc_version,
                "ROOT": str(meta_dir),
                "INSTALLER": str(installer_jar),
                "LIBRARY_DIR": str(libraries_dir),
            }

            raw_data = install_profile.get("data") or {}
            for key, side_map in raw_data.items():
                if not isinstance(side_map, dict) or "client" not in side_map:
                    continue
                val = str(side_map["client"])
                if len(val) >= 2 and val.startswith("'") and val.endswith("'"):
                    data_vars[key] = val[1:-1]
                elif len(val) >= 2 and val.startswith("[") and val.endswith("]"):
                    data_vars[key] = resolve_bracket_coord(val)
                elif val.startswith("/"):
                    member = val.lstrip("/")
                    if member in zf.namelist():
                        extracted = safe_join(tmp_dir, member)
                        extracted.parent.mkdir(parents=True, exist_ok=True)
                        with zf.open(member, "r") as src, open(extracted, "wb") as dst:
                            shutil.copyfileobj(src, dst)
                        data_vars[key] = str(extracted)
                    else:
                        data_vars[key] = val
                else:
                    data_vars[key] = val

            def resolve_arg_token(token: str) -> str:
                # Replace {VAR} placeholders
                def repl_var(match: re.Match) -> str:
                    var_name = match.group(1)
                    return data_vars.get(var_name, match.group(0))

                resolved = re.sub(r"\{([A-Za-z0-9_]+)\}", repl_var, token)

                # Resolve standalone or embedded [group:artifact:version[:classifier][@ext]]
                def repl_coord(match: re.Match) -> str:
                    coord = match.group(1)
                    try:
                        return str(libraries_dir / maven_coord_to_path(coord))
                    except ValueError:
                        return match.group(0)

                resolved = re.sub(
                    r"\[([A-Za-z0-9._-]+:[A-Za-z0-9._-]+:[A-Za-z0-9._+-]+"
                    r"(?::[A-Za-z0-9._+-]+)?(?:@[A-Za-z0-9._-]+)?)\]",
                    repl_coord,
                    resolved,
                )
                return resolved

            # 3. Execute client processors in order
            processors = install_profile.get("processors") or []
            client_processors = [
                p for p in processors
                if not p.get("sides") or "client" in p["sides"]
            ]

            for idx, proc in enumerate(client_processors, start=1):
                # Check if processor outputs are already valid (skip if cached)
                outputs = proc.get("outputs") or {}
                if outputs:
                    all_valid = True
                    for out_path_tok, expected_hash_tok in outputs.items():
                        out_file = Path(resolve_arg_token(out_path_tok))
                        expected_hash = resolve_arg_token(expected_hash_tok).strip("'\"").lower()
                        if not out_file.is_file() or compute_hash(out_file, "sha1") != expected_hash:
                            all_valid = False
                            break
                    if all_valid:
                        print(
                            f"[{loader_label.upper()}] Processor {idx}/{len(client_processors)} "
                            "outputs already valid (cached)."
                        )
                        continue

                jar_coord = proc["jar"]
                jar_path = libraries_dir / maven_coord_to_path(jar_coord)
                if not jar_path.is_file():
                    raise RuntimeError(
                        f"{loader_label} processor JAR missing: {jar_path} ({jar_coord})"
                    )

                manifest = read_jar_manifest(jar_path)
                main_class = manifest.get("Main-Class")
                if not main_class:
                    raise RuntimeError(
                        f"{loader_label} processor JAR has no Main-Class: {jar_path}"
                    )

                cp_list = [str(jar_path)]
                for cp_coord in proc.get("classpath") or []:
                    cp_path = libraries_dir / maven_coord_to_path(cp_coord)
                    cp_list.append(str(cp_path))

                resolved_args = [resolve_arg_token(a) for a in (proc.get("args") or [])]

                print(
                    f"[{loader_label.upper()}] Running processor "
                    f"{idx}/{len(client_processors)}: {jar_coord.split(':')[1]}..."
                )
                cmd = [
                    str(java_exe),
                    "-cp",
                    os.pathsep.join(cp_list),
                    main_class,
                    *resolved_args,
                ]
                result = subprocess.run(cmd, capture_output=True, text=True)
                if result.returncode != 0:
                    stderr_tail = (result.stderr or result.stdout or "")[-1200:]
                    raise RuntimeError(
                        f"{loader_label} installer processor failed ({jar_coord}, "
                        f"exit {result.returncode}):\n{stderr_tail}"
                    )

        # Save version JSON & completion marker
        out_json_path.parent.mkdir(parents=True, exist_ok=True)
        with open(out_json_path, "w", encoding="utf-8") as f:
            json.dump(version_json, f, indent=2)
        with open(marker_path, "w", encoding="utf-8") as f:
            json.dump(
                {"version_id": version_id, "installer_sha1": installer_sha1},
                f,
                indent=2,
            )

        print(f"[{loader_label.upper()}] Client installation complete: {version_id}")
        return version_json


def install_and_get_forge_json(
    mc_version: str,
    forge_version: str,
    client_jar: Path,
    java_exe: Path,
    meta_dir: Path,
    meta_search_dirs: list[tuple[str, Path]],
) -> dict:
    """Downloads Forge installer JAR (if needed) and runs headless client setup."""
    cache_dir = meta_dir / "installers"
    cache_dir.mkdir(parents=True, exist_ok=True)

    full_candidates = [
        f"{mc_version}-{forge_version}",
        f"{mc_version}-{forge_version}-{mc_version}",
    ]
    installer_jar: Path | None = None
    last_err: Exception | None = None

    for full_ver in full_candidates:
        target = cache_dir / f"forge-{full_ver}-installer.jar"
        if target.is_file():
            installer_jar = target
            break
        url = f"{FORGE_MAVEN_URL}/{full_ver}/forge-{full_ver}-installer.jar"
        try:
            download(url, target)
            installer_jar = target
            break
        except Exception as exc:
            last_err = exc
            continue

    if installer_jar is None:
        raise RuntimeError(
            f"Could not download Forge installer for Minecraft {mc_version} "
            f"(Forge {forge_version})."
        ) from last_err

    return run_forge_style_installer(
        installer_jar=installer_jar,
        mc_version=mc_version,
        client_jar=client_jar,
        java_exe=java_exe,
        meta_dir=meta_dir,
        meta_search_dirs=meta_search_dirs,
        loader_label="Forge",
    )


def install_and_get_neoforge_json(
    mc_version: str,
    neoforge_version: str,
    client_jar: Path,
    java_exe: Path,
    meta_dir: Path,
    meta_search_dirs: list[tuple[str, Path]],
) -> dict:
    """Downloads NeoForge installer JAR (if needed) and runs headless client setup."""
    cache_dir = meta_dir / "installers"
    cache_dir.mkdir(parents=True, exist_ok=True)

    installer_jar = cache_dir / f"neoforge-{neoforge_version}-installer.jar"
    if not installer_jar.is_file():
        url = (
            f"{NEOFORGE_MAVEN_URL}/{neoforge_version}/"
            f"neoforge-{neoforge_version}-installer.jar"
        )
        download(url, installer_jar)

    return run_forge_style_installer(
        installer_jar=installer_jar,
        mc_version=mc_version,
        client_jar=client_jar,
        java_exe=java_exe,
        meta_dir=meta_dir,
        meta_search_dirs=meta_search_dirs,
        loader_label="NeoForge",
    )


def load_custom_client_spec(
    custom_path_str: str,
    custom_main_class: str | None = None,
) -> dict:
    """
    Inspects a user-provided custom client path:
      - .json file : Version/loader profile JSON (with optional inheritsFrom)
      - directory  : Searches for <dirname>.json (or single .json) + optional .jar
      - .jar file  : Custom client JAR or Java agent JAR (detected via Premain-Class)
    Returns a spec dict describing how to merge and launch it.
    """
    path = resolve_path(custom_path_str)
    if not path.exists():
        raise FileNotFoundError(f"Custom loader path not found: {path}")

    spec: dict = {
        "profile_json": None,
        "override_client_jar": None,
        "extra_cp_jars": [],
        "java_agents": [],
        "main_class_override": custom_main_class,
        "inferred_mc_version": None,
    }

    if path.is_dir():
        preferred_json = path / f"{path.name}.json"
        json_file: Path | None = preferred_json if preferred_json.is_file() else None
        if json_file is None:
            jsons = sorted(path.glob("*.json"))
            if len(jsons) == 1:
                json_file = jsons[0]
            elif len(jsons) > 1:
                raise RuntimeError(
                    f"Multiple .json files found in '{path}'. "
                    "Pass the exact .json file path to --custom-path."
                )

        if json_file is None:
            raise RuntimeError(
                f"No version profile .json found in custom directory: {path}"
            )

        data = json.loads(json_file.read_text(encoding="utf-8"))
        spec["profile_json"] = data
        spec["inferred_mc_version"] = data.get("inheritsFrom") or data.get("id")

        preferred_jar = path / f"{json_file.stem}.jar"
        if preferred_jar.is_file():
            spec["override_client_jar"] = preferred_jar
        return spec

    suffix = path.suffix.lower()
    if suffix == ".json":
        data = json.loads(path.read_text(encoding="utf-8"))
        spec["profile_json"] = data
        spec["inferred_mc_version"] = data.get("inheritsFrom") or data.get("id")
        sibling_jar = path.with_suffix(".jar")
        if sibling_jar.is_file():
            spec["override_client_jar"] = sibling_jar
        return spec

    if suffix == ".jar":
        manifest = read_jar_manifest(path)
        if manifest.get("Premain-Class") and not custom_main_class:
            print(f"[CUSTOM] Detected Java Agent JAR (Premain-Class): {path.name}")
            spec["java_agents"].append(path)
        else:
            print(f"[CUSTOM] Using custom client JAR: {path}")
            spec["override_client_jar"] = path
            if not custom_main_class and manifest.get("Main-Class"):
                spec["main_class_override"] = manifest["Main-Class"]
        return spec

    raise RuntimeError(
        f"Unsupported --custom-path file type '{path.suffix}'. "
        "Provide a .json profile, a version directory, or a .jar file."
    )


# ============================================================
# RULES, LIBRARIES, NATIVES, ASSETS & PROFILE MERGING
# ============================================================

def rules_allow(rules: list | None) -> bool:
    """Evaluates Mojang rule arrays for the current OS and CPU architecture."""
    if not rules:
        return True

    os_name = get_os_name()
    os_arch = get_os_arch()
    os_ver = platform.version()
    allowed = False

    for rule in rules:
        action = rule.get("action")
        os_rule = rule.get("os")
        features = rule.get("features")

        # Skip optional launcher feature flags (demo mode, custom resolution, quick play)
        if features:
            continue

        matches = True
        if os_rule:
            if "name" in os_rule and os_rule["name"] != os_name:
                matches = False
            if "arch" in os_rule:
                rule_arch = os_rule["arch"]
                if rule_arch == "x86" and os_arch != "x86":
                    matches = False
                elif rule_arch in ("arm64", "aarch64") and os_arch != "arm64":
                    matches = False
            if "version" in os_rule:
                try:
                    if not re.search(os_rule["version"], os_ver):
                        matches = False
                except re.error:
                    pass

        if matches:
            allowed = (action == "allow")

    return allowed


def extract_native_jar(jar_path: Path, natives_dir: Path) -> None:
    """Extracts native shared libraries (.dll/.so/.dylib) skipping META-INF."""
    with ZipFile(jar_path, "r") as zf:
        for member in zf.namelist():
            if member.startswith("META-INF/") or member.endswith("/"):
                continue
            target = safe_join(natives_dir, member)
            if target.is_file():
                continue
            target.parent.mkdir(parents=True, exist_ok=True)
            with zf.open(member, "r") as src, open(target, "wb") as dst:
                shutil.copyfileobj(src, dst)


def merge_profile_jsons(parent: dict, child: dict | None) -> dict:
    """
    Merges a base Mojang version JSON with an optional loader/custom child JSON.
    Child overrides mainClass/id/type and appends libraries and arguments.
    """
    if not child:
        return parent

    merged = dict(parent)
    if child.get("id"):
        merged["id"] = child["id"]
    if child.get("mainClass"):
        merged["mainClass"] = child["mainClass"]
    if child.get("type"):
        merged["type"] = child["type"]
    if child.get("logging"):
        merged["logging"] = child["logging"]

    # Combine libraries (parent first, then child so child versions override duplicates)
    merged["libraries"] = list(parent.get("libraries") or []) + list(child.get("libraries") or [])

    # Merge modern arguments structure
    parent_args = parent.get("arguments") or {}
    child_args = child.get("arguments") or {}
    if parent_args or child_args:
        merged["arguments"] = {
            "jvm": list(parent_args.get("jvm") or []) + list(child_args.get("jvm") or []),
            "game": list(parent_args.get("game") or []) + list(child_args.get("game") or []),
        }

    # Support legacy minecraftArguments (pre-1.13)
    if child.get("minecraftArguments"):
        merged["minecraftArguments"] = child["minecraftArguments"]

    return merged


def download_libraries_and_natives(
    merged_json: dict,
    meta_dir: Path,
    meta_search_dirs: list[tuple[str, Path]],
    version_id: str,
) -> tuple[list[Path], Path]:
    """
    Downloads/reuses all required libraries and extracts OS-specific natives.
    Returns (classpath_paths, natives_dir).
    """
    libraries_dir = meta_dir / "libraries"
    libraries_dir.mkdir(parents=True, exist_ok=True)
    natives_dir = meta_dir / "versions" / version_id / "natives"
    natives_dir.mkdir(parents=True, exist_ok=True)

    os_name = get_os_name()
    arch_bits = "32" if get_os_arch() == "x86" else "64"

    cp_map: dict[str, Path] = {}

    for lib in merged_json.get("libraries") or []:
        if not rules_allow(lib.get("rules")):
            continue

        downloads = lib.get("downloads") or {}
        name = lib.get("name", "")
        key = maven_dedup_key(name) if name else None

        # Primary artifact
        if "artifact" in downloads or not downloads:
            lib_path = ensure_installer_library(lib, libraries_dir, meta_search_dirs)
            if lib_path and lib_path.is_file():
                cp_map[key or str(lib_path)] = lib_path

        # Legacy classifier-based natives
        natives = lib.get("natives") or {}
        classifier_key = natives.get(os_name)
        if classifier_key:
            classifier_key = classifier_key.replace("${arch}", arch_bits)
            classifiers = downloads.get("classifiers") or {}
            native_info = classifiers.get(classifier_key)
            if native_info and native_info.get("path") and native_info.get("url"):
                rel_native = native_info["path"]
                native_jar = libraries_dir / rel_native
                found = find_existing_meta_file(
                    [f"libraries/{rel_native}"],
                    meta_search_dirs,
                    expected_sha1=native_info.get("sha1"),
                )
                if found:
                    native_jar = found[0]
                else:
                    download(native_info["url"], native_jar)
                extract_native_jar(native_jar, natives_dir)

    return list(cp_map.values()), natives_dir


def download_assets(
    mojang_json: dict,
    meta_dir: Path,
    meta_search_dirs: list[tuple[str, Path]],
) -> tuple[str, Path]:
    """
    Reuses existing assets directory if complete or downloads missing asset objects
    into `<meta_dir>/assets`. Returns (asset_index_id, assets_dir).
    """
    asset_index = mojang_json["assetIndex"]
    index_id = asset_index["id"]
    index_url = asset_index["url"]
    index_sha1 = asset_index.get("sha1")

    assets_dir = meta_dir / "assets"
    indexes_dir = assets_dir / "indexes"
    objects_dir = assets_dir / "objects"
    index_path = indexes_dir / f"{index_id}.json"

    if not index_path.is_file():
        found_idx = find_existing_meta_file(
            [f"assets/indexes/{index_id}.json"],
            meta_search_dirs,
            expected_sha1=index_sha1,
        )
        if found_idx:
            index_path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(found_idx[0], index_path)
            if found_idx[1] != "Primary Meta":
                print(f"[META] Reusing asset index {index_id}.json from {found_idx[1]}")
        else:
            download(index_url, index_path)

    with open(index_path, "r", encoding="utf-8") as f:
        index_data = json.load(f)

    objects = index_data.get("objects") or {}

    # Check if an existing launcher already has ALL asset objects for this index
    for label, root in meta_search_dirs:
        cand_assets = root / "assets"
        cand_objects = cand_assets / "objects"
        cand_index = cand_assets / "indexes" / f"{index_id}.json"
        if not cand_objects.is_dir() or not cand_index.is_file():
            continue
        all_present = True
        for obj_info in objects.values():
            h = obj_info["hash"]
            if not (cand_objects / h[:2] / h).is_file():
                all_present = False
                break
        if all_present:
            if label != "Primary Meta":
                print(
                    f"[META] Reusing complete assets ({len(objects)} objects) "
                    f"from {label}: {cand_assets}"
                )
            else:
                print(f"[ASSETS] All {len(objects)} asset(s) cached.")
            return index_id, cand_assets

    # Otherwise copy any locally found objects and download the remaining missing ones
    missing: list[tuple[str, str, Path]] = []
    reused_count = 0
    for obj_info in objects.values():
        obj_hash = obj_info["hash"]
        prefix = obj_hash[:2]
        obj_path = objects_dir / prefix / obj_hash
        if obj_path.is_file():
            continue

        found_obj = find_existing_meta_file(
            [f"assets/objects/{prefix}/{obj_hash}"],
            meta_search_dirs,
        )
        if found_obj:
            obj_path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(found_obj[0], obj_path)
            reused_count += 1
        else:
            missing.append((prefix, obj_hash, obj_path))

    if reused_count:
        print(f"[META] Copied {reused_count} cached asset object(s) from local launchers.")

    if missing:
        print(f"[ASSETS] Downloading {len(missing)} missing asset object(s)...")
        for i, (prefix, obj_hash, obj_path) in enumerate(missing, start=1):
            url = f"{MOJANG_RESOURCES_URL}/{prefix}/{obj_hash}"
            download(url, obj_path, quiet=True)
            if i % 100 == 0 or i == len(missing):
                print(f"[ASSETS] Progress: {i}/{len(missing)}")
    else:
        print(f"[ASSETS] All {len(objects)} asset(s) ready.")

    return index_id, assets_dir


# ============================================================
# ARGUMENT BUILDER & CLIENT LAUNCHER
# ============================================================

def expand_arg_entries(entries: list, variables: dict[str, str]) -> list[str]:
    """Expands Mojang arguments array (strings + ruled objects) and substitutes ${vars}."""
    expanded: list[str] = []

    def substitute(text: str) -> str:
        def repl(match: re.Match) -> str:
            key = match.group(1)
            return variables.get(key, match.group(0))

        return re.sub(r"\$\{([A-Za-z0-9_]+)\}", repl, text)

    for entry in entries:
        if isinstance(entry, str):
            expanded.append(substitute(entry))
        elif isinstance(entry, dict):
            if not rules_allow(entry.get("rules")):
                continue
            val = entry.get("value")
            if isinstance(val, str):
                expanded.append(substitute(val))
            elif isinstance(val, list):
                for item in val:
                    if isinstance(item, str):
                        expanded.append(substitute(item))
    return expanded


_ACTIVE_SERVER_LOCK = threading.Lock()
_ACTIVE_SERVER_PROCS: set[subprocess.Popen] = set()


def _terminate_server_proc(proc: subprocess.Popen, graceful_timeout: float = 4.0) -> None:
    """Gracefully stops a server process (`stop\\n`), then terminates and kills it if still alive."""
    if proc.poll() is not None:
        return
    # 1. Try clean Minecraft server shutdown so worlds save
    if proc.stdin is not None:
        try:
            proc.stdin.write("stop\n")
            proc.stdin.flush()
        except Exception:
            pass
        try:
            proc.wait(timeout=graceful_timeout)
            return
        except subprocess.TimeoutExpired:
            pass
    # 2. Terminate signal
    if proc.poll() is None:
        try:
            proc.terminate()
            proc.wait(timeout=2.0)
            return
        except Exception:
            pass
    # 3. Force kill if still running
    if proc.poll() is None:
        try:
            proc.kill()
            proc.wait(timeout=2.0)
        except Exception:
            pass


def shutdown_active_servers(graceful_timeout: float = 4.0) -> None:
    """Stops and kills all tracked Minecraft server processes (never touches clients)."""
    with _ACTIVE_SERVER_LOCK:
        procs = [p for p in _ACTIVE_SERVER_PROCS if p.poll() is None]
    for proc in procs:
        _terminate_server_proc(proc, graceful_timeout=graceful_timeout)
    with _ACTIVE_SERVER_LOCK:
        _ACTIVE_SERVER_PROCS.difference_update(procs)


atexit.register(shutdown_active_servers)


def _client_detach_kwargs() -> dict:
    """Returns OS-specific Popen kwargs so client processes stay alive if the UI/terminal closes."""
    if get_os_name() == "windows":
        flags = getattr(subprocess, "CREATE_NEW_PROCESS_GROUP", 0)
        return {"creationflags": flags} if flags else {}
    return {"start_new_session": True}


def _run_managed_subprocess(
    cmd: list[str],
    cwd: Path,
    is_server: bool = False,
    process_callback=None,
    cancel_event: threading.Event | None = None,
    stream_output: bool = False,
) -> int:
    """
    Runs a Minecraft client or server subprocess.
    - Server processes are tracked in `_ACTIVE_SERVER_PROCS` so closing any GUI,
      WebUI, or TUI cleanly stops/kills them.
    - Client processes are detached into their own process group/session so they
      stay running even if the GUI, WebUI, or TUI is closed.
    """
    if cancel_event is not None and cancel_event.is_set():
        print("[LAUNCHER] Launch cancelled before process start.")
        return 130

    extra_kwargs = {} if is_server else _client_detach_kwargs()

    if not stream_output and process_callback is None:
        proc = subprocess.Popen(cmd, cwd=str(cwd), **extra_kwargs)
        if is_server:
            with _ACTIVE_SERVER_LOCK:
                _ACTIVE_SERVER_PROCS.add(proc)
        try:
            return proc.wait()
        finally:
            if is_server:
                with _ACTIVE_SERVER_LOCK:
                    _ACTIVE_SERVER_PROCS.discard(proc)

    proc = subprocess.Popen(
        cmd,
        cwd=str(cwd),
        stdin=subprocess.PIPE if is_server else None,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        encoding="utf-8",
        errors="replace",
        bufsize=1,
        **extra_kwargs,
    )
    if is_server:
        with _ACTIVE_SERVER_LOCK:
            _ACTIVE_SERVER_PROCS.add(proc)
    if process_callback is not None:
        try:
            process_callback(proc, is_server)
        except Exception:
            pass

    try:
        if proc.stdout is not None:
            for raw_line in iter(proc.stdout.readline, ""):
                print(raw_line.rstrip("\r\n"))
        return proc.wait()
    finally:
        if is_server:
            with _ACTIVE_SERVER_LOCK:
                _ACTIVE_SERVER_PROCS.discard(proc)
        if process_callback is not None:
            try:
                process_callback(None, is_server)
            except Exception:
                pass


def build_and_launch_client(
    meta_dir: Path,
    profile_dir: Path,
    loader: str,
    mc_version: str | None,
    loader_version: str | None,
    custom_path: str | None,
    custom_main_class: str | None,
    java_path: str | None,
    username: str,
    player_uuid: str,
    access_token: str,
    user_type: str,
    min_memory: str,
    max_memory: str,
    extra_jvm_args: list[str],
    extra_game_args: list[str],
    debug: bool = False,
    process_callback=None,
    cancel_event: threading.Event | None = None,
    stream_output: bool = False,
) -> int:
    """
    Prepares Java, Mojang metadata, selected client loader (vanilla, fabric, quilt,
    forge, neoforge, or custom), libraries, natives, and assets, then launches Minecraft.
    """
    meta_dir.mkdir(parents=True, exist_ok=True)
    profile_dir.mkdir(parents=True, exist_ok=True)

    # 0. Inspect custom spec early so we can infer mc_version if omitted
    custom_spec: dict | None = None
    if loader == "custom":
        if not custom_path:
            raise RuntimeError("--loader custom requires --custom-path <file_or_dir>.")
        custom_spec = load_custom_client_spec(custom_path, custom_main_class)
        if not mc_version and custom_spec.get("inferred_mc_version"):
            mc_version = custom_spec["inferred_mc_version"]

    mc_version = resolve_mc_version(mc_version)

    # 1. Scan local launcher metadata locations for reuse
    meta_search_dirs = scan_existing_meta_summary(meta_dir, mc_version, loader)

    # 2. Fetch base Mojang version JSON
    print()
    print("=" * 60)
    print(f" Preparing Minecraft {mc_version} ({loader})")
    print("=" * 60)
    mojang_json = get_mojang_version_json(mc_version, meta_dir, meta_search_dirs)

    # 3. Determine required Java major version from Mojang metadata and ensure Java
    required_java = int(
        (mojang_json.get("javaVersion") or {}).get("majorVersion", DEFAULT_JAVA_MAJOR)
    )
    java_exe, java_major = ensure_java(
        meta_dir,
        required_major=required_java,
        custom_java_path=java_path,
    )

    # 4. Ensure base client JAR
    client_jar = ensure_client_jar(mc_version, mojang_json, meta_dir, meta_search_dirs)

    # 5. Prepare loader-specific profile JSON
    child_json: dict | None = None
    resolved_loader_ver: str | None = None

    if loader == "vanilla":
        print(f"[LOADER] Vanilla Minecraft {mc_version}")

    elif loader == "fabric":
        resolved_loader_ver = resolve_fabric_loader_version(mc_version, loader_version)
        print(f"[FABRIC] Loader version: {resolved_loader_ver}")
        child_json = get_fabric_profile_json(
            mc_version, resolved_loader_ver, meta_dir, meta_search_dirs
        )

    elif loader == "quilt":
        resolved_loader_ver = resolve_quilt_loader_version(mc_version, loader_version)
        print(f"[QUILT] Loader version: {resolved_loader_ver}")
        child_json = get_quilt_profile_json(
            mc_version, resolved_loader_ver, meta_dir, meta_search_dirs
        )

    elif loader == "forge":
        resolved_loader_ver = resolve_forge_version(mc_version, loader_version)
        print(f"[FORGE] Version: {mc_version}-{resolved_loader_ver}")
        child_json = install_and_get_forge_json(
            mc_version=mc_version,
            forge_version=resolved_loader_ver,
            client_jar=client_jar,
            java_exe=java_exe,
            meta_dir=meta_dir,
            meta_search_dirs=meta_search_dirs,
        )

    elif loader == "neoforge":
        resolved_loader_ver = resolve_neoforge_version(mc_version, loader_version)
        print(f"[NEOFORGE] Version: {resolved_loader_ver}")
        child_json = install_and_get_neoforge_json(
            mc_version=mc_version,
            neoforge_version=resolved_loader_ver,
            client_jar=client_jar,
            java_exe=java_exe,
            meta_dir=meta_dir,
            meta_search_dirs=meta_search_dirs,
        )

    elif loader == "custom":
        assert custom_spec is not None
        child_json = custom_spec.get("profile_json")
        if custom_spec.get("override_client_jar"):
            client_jar = custom_spec["override_client_jar"]
        print(f"[CUSTOM] Loaded custom client configuration from {custom_path}")

    else:
        raise RuntimeError(
            f"Unsupported client loader '{loader}'. "
            f"Choose one of: {', '.join(CLIENT_LOADERS)}."
        )

    # 6. Merge parent Mojang JSON + child loader JSON
    merged_json = merge_profile_jsons(mojang_json, child_json)
    version_id = merged_json.get("id") or mc_version
    main_class = (
        (custom_spec.get("main_class_override") if custom_spec else None)
        or merged_json["mainClass"]
    )

    # 7. Download/reuse libraries & extract natives
    print("[LIBS] Checking libraries and natives...")
    cp_entries, natives_dir = download_libraries_and_natives(
        merged_json, meta_dir, meta_search_dirs, version_id
    )
    if custom_spec and custom_spec.get("extra_cp_jars"):
        cp_entries.extend(custom_spec["extra_cp_jars"])
    cp_entries.append(client_jar)

    # Deduplicate classpath preserving order
    unique_cp: list[str] = []
    seen_cp: set[str] = set()
    for p in cp_entries:
        s = str(p)
        if s not in seen_cp:
            seen_cp.add(s)
            unique_cp.append(s)
    classpath_str = os.pathsep.join(unique_cp)

    # 8. Download/reuse assets
    asset_index_id, assets_dir = download_assets(mojang_json, meta_dir, meta_search_dirs)

    # 9. Build JVM and Game arguments from merged profile JSON
    variables = {
        "auth_player_name": username,
        "version_name": version_id,
        "game_directory": str(profile_dir),
        "assets_root": str(assets_dir),
        "game_assets": str(assets_dir / "virtual" / "legacy"),
        "assets_index_name": asset_index_id,
        "auth_uuid": player_uuid,
        "auth_access_token": access_token,
        "auth_session": f"token:{access_token}:{player_uuid}",
        "clientid": "",
        "auth_xuid": "",
        "user_type": user_type,
        "version_type": merged_json.get("type", "release"),
        "user_properties": "{}",
        "natives_directory": str(natives_dir),
        "launcher_name": "custom-mc-launcher",
        "launcher_version": "2.0",
        "classpath": classpath_str,
        "library_directory": str(meta_dir / "libraries"),
        "classpath_separator": os.pathsep,
    }

    jvm_args: list[str] = [
        f"-Xms{min_memory}",
        f"-Xmx{max_memory}",
    ]

    if custom_spec and custom_spec.get("java_agents"):
        for agent_jar in custom_spec["java_agents"]:
            jvm_args.append(f"-javaagent:{agent_jar}")

    merged_args = merged_json.get("arguments") or {}
    raw_jvm = merged_args.get("jvm") or []
    if raw_jvm:
        jvm_args.extend(expand_arg_entries(raw_jvm, variables))
    else:
        # Legacy pre-1.13 JSON without arguments.jvm
        if get_os_name() == "osx":
            jvm_args.append("-XstartOnFirstThread")
        jvm_args.extend([
            f"-Djava.library.path={natives_dir}",
            "-Dminecraft.launcher.brand=custom-mc-launcher",
            "-Dminecraft.launcher.version=2.0",
            "-cp",
            classpath_str,
        ])

    # Ensure -cp is present if profile JSON omitted it
    if "-cp" not in jvm_args and "-classpath" not in jvm_args:
        jvm_args.extend(["-cp", classpath_str])

    # Prevent BootstrapLauncher (Forge 1.17+ / NeoForge) duplicate-module conflict
    # when the vanilla client JAR name differs from ${version_name}.jar
    if "bootstraplauncher" in main_class.lower():
        for i, arg in enumerate(jvm_args):
            if arg.startswith("-DignoreList=") and client_jar.name not in arg:
                jvm_args[i] = f"{arg},{client_jar.name}"
                break

    if extra_jvm_args:
        # Insert user extra JVM args before -cp so they always apply to the JVM
        cp_idx = jvm_args.index("-cp") if "-cp" in jvm_args else len(jvm_args)
        jvm_args = jvm_args[:cp_idx] + list(extra_jvm_args) + jvm_args[cp_idx:]

    raw_game = merged_args.get("game") or []
    if raw_game:
        game_args = expand_arg_entries(raw_game, variables)
    elif merged_json.get("minecraftArguments"):
        legacy_tokens = merged_json["minecraftArguments"].split()
        game_args = expand_arg_entries(legacy_tokens, variables)
    else:
        game_args = [
            "--username", username,
            "--version", version_id,
            "--gameDir", str(profile_dir),
            "--assetsDir", str(assets_dir),
            "--assetIndex", asset_index_id,
            "--uuid", player_uuid,
            "--accessToken", access_token,
            "--userType", user_type,
            "--versionType", merged_json.get("type", "release"),
        ]

    if extra_game_args:
        game_args.extend(extra_game_args)

    full_args = [*jvm_args, main_class, *game_args]

    print()
    print("=" * 60)
    print(" Launching Minecraft Client")
    print("=" * 60)
    print(f"  Loader     : {loader}" + (f" ({resolved_loader_ver})" if resolved_loader_ver else ""))
    print(f"  Version    : {version_id}")
    print(f"  Meta Dir   : {meta_dir}")
    print(f"  Profile Dir: {profile_dir}")
    print(f"  Java       : {java_exe} (Java {java_major})")
    print(f"  Player     : {username} ({'offline' if user_type == 'legacy' else 'Microsoft'})")
    print()

    # On Windows, use a Java 9+ @argfile if the command line could exceed CreateProcess limits
    argfile_path: Path | None = None
    try:
        estimated_len = len(str(java_exe)) + sum(len(a) + 3 for a in full_args)
        if get_os_name() == "windows" and java_major >= 9 and estimated_len > 24000:
            tmp = tempfile.NamedTemporaryFile(
                mode="w",
                encoding="utf-8",
                prefix="mc_launch_",
                suffix=".args",
                delete=False,
            )
            with tmp:
                for token in full_args:
                    escaped = token.replace("\\", "\\\\").replace('"', '\\"')
                    tmp.write(f'"{escaped}"\n')
            argfile_path = Path(tmp.name)
            cmd = [str(java_exe), f"@{argfile_path}"]
        else:
            cmd = [str(java_exe), *full_args]

        if debug:
            print("[DEBUG] Launch command:")
            print(" ", " ".join(cmd))
            print()

        return _run_managed_subprocess(
            cmd,
            cwd=profile_dir,
            is_server=False,
            process_callback=process_callback,
            cancel_event=cancel_event,
            stream_output=stream_output,
        )
    finally:
        if argfile_path and argfile_path.exists():
            argfile_path.unlink(missing_ok=True)


# ============================================================
# OPT-IN PORT FORWARDING (PURE-STDLIB UPnP IGD & NAT-PMP)
# ============================================================

def get_local_lan_ip() -> str:
    """Determines the active local LAN IPv4 address without sending network traffic."""
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        sock.connect(("8.8.8.8", 80))
        return sock.getsockname()[0]
    except OSError:
        try:
            return socket.gethostbyname(socket.gethostname())
        except OSError:
            return "127.0.0.1"
    finally:
        sock.close()


def _detect_default_gateway(local_ip: str) -> str | None:
    """
    Attempts to detect the default IPv4 gateway for NAT-PMP fallback.
    Falls back to `<a.b.c>.1` derived from local_ip if OS routing lookup fails.
    """
    os_name = get_os_name()
    try:
        if os_name == "linux":
            proc_route = Path("/proc/net/route")
            if proc_route.is_file():
                for line in proc_route.read_text(encoding="utf-8", errors="ignore").splitlines()[1:]:
                    cols = line.split()
                    if len(cols) >= 3 and cols[1] == "00000000":
                        gw_hex = cols[2]
                        gw_bytes = bytes.fromhex(gw_hex)[::-1]
                        return str(ipaddress.IPv4Address(gw_bytes))
        elif os_name == "osx":
            proc = subprocess.run(
                ["route", "-n", "get", "default"],
                capture_output=True,
                text=True,
                timeout=3,
            )
            m = re.search(r"gateway:\s*(\d+\.\d+\.\d+\.\d+)", proc.stdout)
            if m:
                return m.group(1)
        elif os_name == "windows":
            proc = subprocess.run(
                ["route", "print", "0.0.0.0"],
                capture_output=True,
                text=True,
                timeout=3,
            )
            m = re.search(
                r"0\.0\.0\.0\s+0\.0\.0\.0\s+(\d+\.\d+\.\d+\.\d+)", proc.stdout
            )
            if m:
                return m.group(1)
    except Exception:
        pass

    # Fallback heuristic: x.x.x.1
    try:
        parts = local_ip.split(".")
        if len(parts) == 4 and all(p.isdigit() for p in parts):
            return f"{parts[0]}.{parts[1]}.{parts[2]}.1"
    except Exception:
        pass
    return None


def _upnp_discover_locations(timeout: float = 2.5) -> list[str]:
    """Discovers UPnP Internet Gateway Device description URLs via SSDP M-SEARCH."""
    search_targets = (
        "urn:schemas-upnp-org:device:InternetGatewayDevice:1",
        "urn:schemas-upnp-org:device:InternetGatewayDevice:2",
        "urn:schemas-upnp-org:service:WANIPConnection:1",
        "urn:schemas-upnp-org:service:WANPPPConnection:1",
    )
    locations: list[str] = []
    seen: set[str] = set()

    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM, socket.IPPROTO_UDP)
    try:
        sock.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_TTL, 2)
        sock.settimeout(timeout)

        for st in search_targets:
            msg = (
                "M-SEARCH * HTTP/1.1\r\n"
                "HOST: 239.255.255.250:1900\r\n"
                'MAN: "ssdp:discover"\r\n'
                "MX: 2\r\n"
                f"ST: {st}\r\n"
                "\r\n"
            ).encode("ascii")
            try:
                sock.sendto(msg, ("239.255.255.250", 1900))
            except OSError:
                continue

        deadline = time.time() + timeout
        while time.time() < deadline:
            remaining = max(0.1, deadline - time.time())
            sock.settimeout(remaining)
            try:
                data, _ = sock.recvfrom(65535)
            except socket.timeout:
                break
            except OSError:
                break
            text = data.decode("utf-8", errors="ignore")
            for line in text.splitlines():
                if line.lower().startswith("location:"):
                    loc = line.split(":", 1)[1].strip()
                    if loc and loc not in seen:
                        seen.add(loc)
                        locations.append(loc)
    finally:
        sock.close()

    return locations


def _upnp_find_wan_service(location_url: str) -> tuple[str, str] | None:
    """
    Fetches a UPnP device XML at location_url and returns (control_url, service_type)
    for WANIPConnection or WANPPPConnection, or None if not found.
    """
    wanted_types = (
        "urn:schemas-upnp-org:service:WANIPConnection:2",
        "urn:schemas-upnp-org:service:WANIPConnection:1",
        "urn:schemas-upnp-org:service:WANPPPConnection:1",
    )
    req = urllib.request.Request(location_url, headers={"User-Agent": USER_AGENT})
    try:
        with urllib.request.urlopen(req, timeout=5) as resp:
            xml_bytes = resp.read()
        root = ET.fromstring(xml_bytes)
    except Exception:
        return None

    for elem in root.iter():
        if not elem.tag.lower().endswith("service"):
            continue
        svc_type: str | None = None
        ctrl_url: str | None = None
        for child in elem:
            tag = child.tag.rsplit("}", 1)[-1].lower()
            if tag == "servicetype" and child.text:
                svc_type = child.text.strip()
            elif tag == "controlurl" and child.text:
                ctrl_url = child.text.strip()
        if svc_type in wanted_types and ctrl_url:
            return urllib.parse.urljoin(location_url, ctrl_url), svc_type

    return None


def _upnp_soap_call(
    control_url: str,
    service_type: str,
    action: str,
    fields: dict[str, str],
) -> tuple[int, str]:
    """Executes a UPnP SOAP 1.1 action against control_url and returns (status, xml_text)."""
    inner = "".join(f"<{k}>{v}</{k}>" for k, v in fields.items())
    envelope = (
        '<?xml version="1.0"?>'
        '<s:Envelope xmlns:s="http://schemas.xmlsoap.org/soap/envelope/" '
        's:encodingStyle="http://schemas.xmlsoap.org/soap/encoding/">'
        "<s:Body>"
        f'<u:{action} xmlns:u="{service_type}">'
        f"{inner}"
        f"</u:{action}>"
        "</s:Body>"
        "</s:Envelope>"
    ).encode("utf-8")

    req = urllib.request.Request(
        control_url,
        data=envelope,
        headers={
            "Content-Type": 'text/xml; charset="utf-8"',
            "SOAPAction": f'"{service_type}#{action}"',
            "User-Agent": USER_AGENT,
        },
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=6) as resp:
            return resp.status, resp.read().decode("utf-8", errors="replace")
    except urllib.error.HTTPError as err:
        return err.code, err.read().decode("utf-8", errors="replace")


def _natpmp_request(gateway: str, payload: bytes, timeout: float = 2.0) -> bytes | None:
    """Sends a single NAT-PMP UDP request to gateway:5351 and returns response bytes."""
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        sock.settimeout(timeout)
        sock.sendto(payload, (gateway, 5351))
        data, _ = sock.recvfrom(64)
        return data
    except OSError:
        return None
    finally:
        sock.close()


class PortForwardSession:
    """Tracks an active UPnP or NAT-PMP port mapping so it can be cleanly removed on exit."""

    def __init__(
        self,
        method: str,
        external_ip: str | None,
        external_port: int,
        internal_ip: str,
        internal_port: int,
        protocol: str = "TCP",
        control_url: str | None = None,
        service_type: str | None = None,
        gateway_ip: str | None = None,
    ) -> None:
        self.method = method
        self.external_ip = external_ip
        self.external_port = external_port
        self.internal_ip = internal_ip
        self.internal_port = internal_port
        self.protocol = protocol
        self.control_url = control_url
        self.service_type = service_type
        self.gateway_ip = gateway_ip
        self._closed = False

    def close(self) -> None:
        """Removes the port mapping from the router."""
        if self._closed:
            return
        self._closed = True
        try:
            if self.method == "upnp" and self.control_url and self.service_type:
                _upnp_soap_call(
                    self.control_url,
                    self.service_type,
                    "DeletePortMapping",
                    {
                        "NewRemoteHost": "",
                        "NewExternalPort": str(self.external_port),
                        "NewProtocol": self.protocol,
                    },
                )
                print(
                    f"[PORT-FWD] Removed UPnP mapping "
                    f"{self.protocol} {self.external_port} -> {self.internal_ip}:{self.internal_port}."
                )
            elif self.method == "natpmp" and self.gateway_ip:
                # Lifetime = 0 deletes the NAT-PMP mapping
                pkt = struct.pack("!BBHHHI", 0, 2, 0, self.internal_port, 0, 0)
                _natpmp_request(self.gateway_ip, pkt, timeout=1.5)
                print(f"[PORT-FWD] Removed NAT-PMP mapping for port {self.internal_port}.")
        except Exception:
            pass


def setup_port_forward(
    internal_port: int,
    external_port: int | None = None,
    description: str = "Minecraft Server",
    keep_on_exit: bool = False,
) -> PortForwardSession | None:
    """
    Opt-in automatic router port forwarding using UPnP IGD first, then NAT-PMP fallback.
    Returns a PortForwardSession on success, or None (with clear diagnostics) on failure.
    """
    ext_port = external_port or internal_port
    local_ip = get_local_lan_ip()
    print()
    print("=" * 60)
    print(" Setting Up Automatic Port Forwarding (UPnP / NAT-PMP)")
    print("=" * 60)
    print(f"[PORT-FWD] Local LAN IP : {local_ip}:{internal_port}")

    # 1. Try UPnP IGD discovery
    locations = _upnp_discover_locations()
    for loc in locations:
        svc = _upnp_find_wan_service(loc)
        if not svc:
            continue
        control_url, service_type = svc

        # Try permanent lease (0) first, then 1-hour lease (3600) for strict routers
        mapped = False
        for lease in ("0", "3600"):
            status, _ = _upnp_soap_call(
                control_url,
                service_type,
                "AddPortMapping",
                {
                    "NewRemoteHost": "",
                    "NewExternalPort": str(ext_port),
                    "NewProtocol": "TCP",
                    "NewInternalPort": str(internal_port),
                    "NewInternalClient": local_ip,
                    "NewEnabled": "1",
                    "NewPortMappingDescription": description,
                    "NewLeaseDuration": lease,
                },
            )
            if status == 200:
                mapped = True
                break

        if not mapped:
            continue

        # Query public external IP from router
        external_ip: str | None = None
        ip_status, ip_xml = _upnp_soap_call(
            control_url, service_type, "GetExternalIPAddress", {}
        )
        if ip_status == 200:
            m_ip = re.search(r"<NewExternalIPAddress>([^<]+)</NewExternalIPAddress>", ip_xml)
            if m_ip:
                external_ip = m_ip.group(1).strip()

        session = PortForwardSession(
            method="upnp",
            external_ip=external_ip,
            external_port=ext_port,
            internal_ip=local_ip,
            internal_port=internal_port,
            protocol="TCP",
            control_url=control_url,
            service_type=service_type,
        )
        if not keep_on_exit:
            atexit.register(session.close)

        addr = f"{external_ip}:{ext_port}" if external_ip else f"<your-public-ip>:{ext_port}"
        print(f"[PORT-FWD] UPnP mapping active: TCP {ext_port} -> {local_ip}:{internal_port}")
        print(f"[PORT-FWD] Shareable address  : {addr}")
        if external_ip:
            try:
                ip_obj = ipaddress.IPv4Address(external_ip)
                if ip_obj.is_private or (ip_obj in ipaddress.IPv4Network("100.64.0.0/10")):
                    print(
                        "[PORT-FWD] Warning: Your router's WAN IP appears to be private/CGNAT "
                        f"({external_ip}). Friends outside your network may not be able to reach "
                        "it directly—use `--tunnel playit` or `--tunnel bore` instead."
                    )
            except ValueError:
                pass
        return session

    # 2. Fallback: NAT-PMP (RFC 6886)
    gateway = _detect_default_gateway(local_ip)
    if gateway:
        pub_resp = _natpmp_request(gateway, struct.pack("!BB", 0, 0))
        ext_ip: str | None = None
        if pub_resp and len(pub_resp) >= 12:
            _, op, res_code, _, ip_raw = struct.unpack("!BBHI4s", pub_resp[:12])
            if op == 128 and res_code == 0:
                ext_ip = str(ipaddress.IPv4Address(ip_raw))

        map_pkt = struct.pack("!BBHHHI", 0, 2, 0, internal_port, ext_port, 3600)
        map_resp = _natpmp_request(gateway, map_pkt)
        if map_resp and len(map_resp) >= 16:
            _, op, res_code, _, _, granted_ext_port, _ = struct.unpack(
                "!BBHIHHI", map_resp[:16]
            )
            if op == 130 and res_code == 0:
                session = PortForwardSession(
                    method="natpmp",
                    external_ip=ext_ip,
                    external_port=granted_ext_port,
                    internal_ip=local_ip,
                    internal_port=internal_port,
                    protocol="TCP",
                    gateway_ip=gateway,
                )
                if not keep_on_exit:
                    atexit.register(session.close)
                addr = (
                    f"{ext_ip}:{granted_ext_port}"
                    if ext_ip
                    else f"<your-public-ip>:{granted_ext_port}"
                )
                print(
                    f"[PORT-FWD] NAT-PMP mapping active: "
                    f"TCP {granted_ext_port} -> {local_ip}:{internal_port}"
                )
                print(f"[PORT-FWD] Shareable address     : {addr}")
                return session

    print("[PORT-FWD] Warning: Could not configure UPnP or NAT-PMP on your router.")
    print("           Common causes: UPnP is disabled in router settings, double-NAT, or CGNAT.")
    print("           Tip: Run with `--tunnel playit` or `--tunnel bore` to bypass port forwarding.")
    return None


# ============================================================
# OPT-IN PORT TUNNELING (playit, bore, ngrok, cloudflared, ssh, custom)
# ============================================================

def _download_github_tool_asset(
    release_api_url: str,
    tool_dir: Path,
    asset_matcher,
    expected_bin_names: tuple[str, ...],
    tool_label: str,
) -> Path:
    """
    Downloads and extracts a release binary from GitHub into tool_dir.
    Reuses an existing cached binary if already present.
    """
    tool_dir.mkdir(parents=True, exist_ok=True)
    for name in expected_bin_names:
        direct = tool_dir / name
        if direct.is_file():
            return direct
        for nested in tool_dir.rglob(name):
            if nested.is_file():
                return nested

    print(f"[TUNNEL] Fetching latest {tool_label} release metadata...")
    release = get_json(release_api_url)
    assets = release.get("assets") or []

    chosen: dict | None = asset_matcher(assets)
    if not chosen:
        raise RuntimeError(
            f"No compatible {tool_label} binary found for "
            f"{get_os_name()}/{get_os_arch()} in latest release. "
            f"Install {tool_label} manually and ensure it is on your PATH."
        )

    asset_name: str = chosen["name"]
    asset_url: str = chosen["browser_download_url"]
    dl_path = tool_dir / asset_name
    download(asset_url, dl_path, force=True)

    lower = asset_name.lower()
    if lower.endswith(".zip"):
        try:
            with ZipFile(dl_path, "r") as zf:
                zf.extractall(tool_dir)
        finally:
            dl_path.unlink(missing_ok=True)
    elif lower.endswith((".tar.gz", ".tgz")):
        try:
            with tarfile.open(dl_path, "r:gz") as tf:
                if sys.version_info >= (3, 12):
                    tf.extractall(tool_dir, filter="data")
                else:
                    tf.extractall(tool_dir)
        finally:
            dl_path.unlink(missing_ok=True)
    else:
        # Standalone binary executable
        safe_chmod(dl_path, 0o755)
        return dl_path

    for name in expected_bin_names:
        for match in tool_dir.rglob(name):
            if match.is_file():
                safe_chmod(match, 0o755)
                return match

    raise RuntimeError(
        f"Downloaded {asset_name} for {tool_label}, but could not locate executable in {tool_dir}."
    )


def _ensure_bore_binary(meta_dir: Path) -> Path:
    """Finds `bore` on PATH or downloads the official release binary into `<meta_dir>/tools/bore`."""
    bin_name = "bore.exe" if get_os_name() == "windows" else "bore"
    existing = shutil.which(bin_name) or shutil.which("bore")
    if existing:
        return Path(existing)

    os_name = get_os_name()
    arch = get_os_arch()

    def matcher(assets: list[dict]) -> dict | None:
        os_tokens = {
            "windows": ("windows",),
            "linux": ("linux",),
            "osx": ("apple-darwin", "darwin", "macos"),
        }[os_name]
        arch_tokens = {
            "x86_64": ("x86_64", "amd64"),
            "arm64": ("aarch64", "arm64"),
        }.get(arch, (arch,))

        for asset in assets:
            n = asset.get("name", "").lower()
            if n.endswith((".sha256", ".sig", ".asc")):
                continue
            if any(t in n for t in os_tokens) and any(a in n for a in arch_tokens):
                return asset
        return None

    return _download_github_tool_asset(
        BORE_LATEST_RELEASE_URL,
        meta_dir / "tools" / "bore",
        matcher,
        (bin_name,),
        "bore",
    )


def _ensure_playit_binary(meta_dir: Path) -> Path:
    """Finds `playit` on PATH or downloads the official playit-agent release binary."""
    for candidate in ("playit", "playit-cli", "playit.exe"):
        found = shutil.which(candidate)
        if found:
            return Path(found)

    os_name = get_os_name()
    arch = get_os_arch()
    tool_dir = meta_dir / "tools" / "playit"

    if tool_dir.is_dir():
        for f in sorted(tool_dir.iterdir()):
            if f.is_file() and f.name.lower().startswith("playit"):
                safe_chmod(f, 0o755)
                return f

    def matcher(assets: list[dict]) -> dict | None:
        arch_tokens = {
            "x86_64": ("x86_64", "amd64"),
            "arm64": ("aarch64", "arm64"),
            "x86": ("i686", "x86"),
        }.get(arch, (arch,))

        candidates: list[tuple[int, dict]] = []
        for asset in assets:
            n = asset.get("name", "").lower()
            if n.endswith((".pkg", ".deb", ".rpm", ".apk", ".sha256", ".msi")):
                continue
            if os_name == "linux" and "linux" in n:
                if any(a in n for a in arch_tokens):
                    score = 10 if "cli" in n else 5
                    candidates.append((score, asset))
            elif os_name == "windows" and "windows" in n and n.endswith(".exe"):
                # Avoid matching x86 when we want x86_64
                if arch == "x86_64" and "x86_64" not in n and "amd64" not in n:
                    continue
                if arch != "x86_64" and not any(a in n for a in arch_tokens):
                    continue
                score = (10 if "cli" in n else 5) + (2 if "signed" in n else 0)
                candidates.append((score, asset))
            elif os_name == "osx" and ("macos" in n or "darwin" in n):
                if n.endswith((".tar.gz", ".zip")) or "universal" in n or any(a in n for a in arch_tokens):
                    score = 10 if "cli" in n else 5
                    candidates.append((score, asset))

        if not candidates:
            return None
        candidates.sort(key=lambda item: item[0], reverse=True)
        return candidates[0][1]

    expected_names = ("playit.exe",) if os_name == "windows" else ("playit", "playit-cli")
    return _download_github_tool_asset(
        PLAYIT_LATEST_RELEASE_URL,
        tool_dir,
        matcher,
        expected_names,
        "playit.gg",
    )


class TunnelSession:
    """Manages a background port-tunneling subprocess and cleanly stops it on exit."""

    def __init__(self, provider: str, proc: subprocess.Popen) -> None:
        self.provider = provider
        self.proc = proc
        self._closed = False
        self.public_address: str | None = None

    def close(self) -> None:
        """Terminates the background tunnel process gracefully."""
        if self._closed:
            return
        self._closed = True
        if self.proc.poll() is None:
            print(f"[TUNNEL] Stopping {self.provider} tunnel...")
            try:
                self.proc.terminate()
                self.proc.wait(timeout=5)
            except Exception:
                try:
                    self.proc.kill()
                except Exception:
                    pass


def _stream_tunnel_output(session: TunnelSession, ready_event: threading.Event) -> None:
    """Reads tunnel stdout/stderr in a daemon thread and highlights public URLs/addresses."""
    assert session.proc.stdout is not None
    url_patterns = (
        re.compile(r"(bore\.pub:\d+)", re.I),
        re.compile(r"(tcp://[^\s]+)", re.I),
        re.compile(r"(https://playit\.gg/claim/[^\s]+)", re.I),
        re.compile(r"([A-Za-z0-9.-]+\.joinmc\.link(?::\d+)?)", re.I),
        re.compile(r"([A-Za-z0-9.-]+\.gl\.joinmc\.link(?::\d+)?)", re.I),
        re.compile(r"(https://[A-Za-z0-9.-]+\.trycloudflare\.com)", re.I),
        re.compile(r"Forwarding TCP connections from\s+([^\s]+)", re.I),
    )

    try:
        for raw_line in iter(session.proc.stdout.readline, ""):
            line = raw_line.strip()
            if not line:
                continue
            print(f"[TUNNEL:{session.provider}] {line}")
            for pat in url_patterns:
                m = pat.search(line)
                if m:
                    session.public_address = m.group(1)
                    ready_event.set()
                    break
    except Exception:
        pass
    finally:
        ready_event.set()


def start_port_tunnel(
    provider: str,
    local_port: int,
    meta_dir: Path,
    target: str | None = None,
    custom_cmd: str | None = None,
) -> TunnelSession | None:
    """
    Opt-in port tunneling setup. Only called when `--tunnel <provider>` is specified.
    Supported providers: playit, bore, ngrok, cloudflared, ssh, custom.
    """
    provider = provider.lower().strip()
    print()
    print("=" * 60)
    print(f" Starting Port Tunnel ({provider}) -> localhost:{local_port}")
    print("=" * 60)

    cmd: list[str]
    if provider == "bore":
        bore_exe = _ensure_bore_binary(meta_dir)
        remote_host = target or "bore.pub"
        cmd = [str(bore_exe), "local", str(local_port), "--to", remote_host]

    elif provider == "playit":
        playit_exe = _ensure_playit_binary(meta_dir)
        cmd = [str(playit_exe)]
        print(
            "[TUNNEL] Note: On first run, open the playit.gg claim link printed below "
            f"and point your Minecraft Java tunnel to 127.0.0.1:{local_port}."
        )

    elif provider == "ngrok":
        ngrok_exe = shutil.which("ngrok")
        if not ngrok_exe:
            raise RuntimeError(
                "ngrok was not found on PATH. Install it from https://ngrok.com/download "
                "and run `ngrok config add-authtoken <token>`, or try `--tunnel bore` / `--tunnel playit`."
            )
        cmd = [ngrok_exe, "tcp", str(local_port), "--log=stdout"]

    elif provider == "cloudflared":
        cf_exe = shutil.which("cloudflared")
        if not cf_exe:
            raise RuntimeError(
                "cloudflared was not found on PATH. Install it from "
                "https://developers.cloudflare.com/cloudflare-one/connections/connect-networks/downloads/ "
                "or try `--tunnel bore` / `--tunnel playit`."
            )
        cmd = [cf_exe, "tunnel", "--url", f"tcp://127.0.0.1:{local_port}"]

    elif provider == "ssh":
        ssh_exe = shutil.which("ssh")
        if not ssh_exe:
            raise RuntimeError("`ssh` client was not found on PATH.")
        if not target:
            raise RuntimeError(
                "`--tunnel ssh` requires `--tunnel-target` (e.g., `user@your-vps.com` or `serveo.net`)."
            )
        # Allow target format `host` or `remote_port:user@host`
        remote_port = local_port
        ssh_dest = target
        if ":" in target and target.split(":", 1)[0].isdigit():
            port_part, ssh_dest = target.split(":", 1)
            remote_port = int(port_part)
        cmd = [
            ssh_exe,
            "-o", "ExitOnForwardFailure=yes",
            "-o", "ServerAliveInterval=30",
            "-N",
            "-R", f"{remote_port}:127.0.0.1:{local_port}",
            ssh_dest,
        ]

    elif provider == "custom":
        if not custom_cmd:
            raise RuntimeError(
                "`--tunnel custom` requires `--tunnel-cmd` (you can use `{port}` as a placeholder)."
            )
        rendered = custom_cmd.replace("{port}", str(local_port))
        cmd = shlex.split(rendered)

    else:
        raise RuntimeError(
            f"Unsupported tunnel provider '{provider}'. "
            f"Choose one of: {', '.join(TUNNEL_PROVIDERS)}."
        )

    proc = subprocess.Popen(
        cmd,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        bufsize=1,
    )
    session = TunnelSession(provider, proc)
    atexit.register(session.close)

    ready_event = threading.Event()
    reader = threading.Thread(
        target=_stream_tunnel_output,
        args=(session, ready_event),
        daemon=True,
    )
    reader.start()

    # Briefly wait for address banner (or ngrok local API) before launching server
    ready_event.wait(timeout=4.0)

    if provider == "ngrok" and not session.public_address:
        for _ in range(5):
            if proc.poll() is not None:
                break
            try:
                data = get_json("http://127.0.0.1:4040/api/tunnels", quiet=True)
                tunnels = data.get("tunnels") or []
                if tunnels and tunnels[0].get("public_url"):
                    session.public_address = tunnels[0]["public_url"]
                    break
            except Exception:
                time.sleep(0.5)

    if proc.poll() is not None:
        raise RuntimeError(
            f"Tunnel provider '{provider}' exited immediately (code {proc.returncode}). "
            "Check the tunnel output above."
        )

    if session.public_address:
        print(f"[TUNNEL] Active public address: {session.public_address}")
    else:
        print(f"[TUNNEL] {provider} tunnel started (PID {proc.pid}).")
    return session


# ============================================================
# SERVER LOADERS & SERVER LAUNCHER
# (vanilla, fabric, forge, neoforge, spigot, paper, arclight, custom)
# ============================================================

def ensure_vanilla_server_jar(
    mc_version: str,
    mojang_json: dict,
    meta_dir: Path,
) -> Path:
    """Downloads (or reuses cached) Mojang official vanilla server JAR."""
    server_dl = (mojang_json.get("downloads") or {}).get("server")
    if not server_dl or not server_dl.get("url"):
        raise RuntimeError(
            f"Mojang version '{mc_version}' does not provide an official server JAR."
        )

    cache_jar = meta_dir / "servers" / "vanilla" / f"minecraft_server.{mc_version}.jar"
    expected_sha1 = server_dl.get("sha1")
    if cache_jar.is_file():
        if not expected_sha1 or compute_hash(cache_jar, "sha1") == expected_sha1.lower():
            print(f"[SERVER] Using cached Vanilla server JAR: {cache_jar}")
            return cache_jar

    download(server_dl["url"], cache_jar, force=True)
    return cache_jar


def resolve_fabric_installer_version() -> str:
    """Fetches the newest stable Fabric Installer version from Fabric Meta API."""
    entries = get_json(FABRIC_INSTALLER_META_URL)
    if not entries:
        raise RuntimeError("Could not fetch Fabric Installer versions.")
    for entry in entries:
        if entry.get("stable") and entry.get("version"):
            return str(entry["version"])
    return str(entries[0]["version"])


def ensure_fabric_server_jar(
    mc_version: str,
    loader_version: str | None,
    meta_dir: Path,
) -> tuple[Path, str]:
    """
    Downloads (or reuses cached) single-JAR Fabric Server Launcher from Fabric Meta API.
    Returns (jar_path, resolved_loader_version).
    """
    resolved_loader = resolve_fabric_loader_version(mc_version, loader_version)
    installer_ver = resolve_fabric_installer_version()
    cache_jar = (
        meta_dir
        / "servers"
        / "fabric"
        / f"fabric-server-mc.{mc_version}-loader.{resolved_loader}-launcher.{installer_ver}.jar"
    )
    if cache_jar.is_file():
        print(f"[SERVER] Using cached Fabric server JAR: {cache_jar}")
        return cache_jar, resolved_loader

    url = (
        f"{FABRIC_META_URL}/{mc_version}/{resolved_loader}/"
        f"{installer_ver}/server/jar"
    )
    download(url, cache_jar, force=True)
    return cache_jar, resolved_loader


def ensure_paper_server_jar(
    mc_version: str,
    build_override: str | None,
    meta_dir: Path,
) -> tuple[Path, str]:
    """
    Downloads (or reuses cached) PaperMC server JAR using PaperMC Fill v3 API,
    falling back to PaperMC Downloads API v2 if needed.
    Returns (jar_path, resolved_build_str).
    """
    paper_cache_dir = meta_dir / "servers" / "paper"
    paper_cache_dir.mkdir(parents=True, exist_ok=True)

    # 1. Try PaperMC Fill v3 API (current official API)
    try:
        builds = get_json(f"{PAPER_FILL_V3_URL}/versions/{mc_version}/builds")
        if isinstance(builds, dict) and builds.get("ok") is False:
            raise RuntimeError(builds.get("message") or f"PaperMC has no builds for {mc_version}")

        if isinstance(builds, list) and builds:
            selected = None
            if build_override:
                for b in builds:
                    if str(b.get("id")) == str(build_override):
                        selected = b
                        break
                if selected is None:
                    raise RuntimeError(
                        f"Paper build '{build_override}' not found for Minecraft {mc_version}."
                    )
            else:
                # Prefer newest STABLE build, fall back to newest build
                stable = [b for b in builds if str(b.get("channel", "")).upper() == "STABLE"]
                pool = stable if stable else builds
                pool.sort(key=lambda b: int(b.get("id", 0)))
                selected = pool[-1]

            build_id = str(selected["id"])
            dl_info = (selected.get("downloads") or {}).get("server:default") or {}
            dl_url = dl_info.get("url")
            expected_sha256 = (dl_info.get("checksums") or {}).get("sha256")
            if dl_url:
                jar_path = paper_cache_dir / f"paper-{mc_version}-{build_id}.jar"
                if jar_path.is_file():
                    if not expected_sha256 or compute_hash(jar_path, "sha256") == expected_sha256.lower():
                        print(f"[SERVER] Using cached Paper server JAR: {jar_path}")
                        return jar_path, build_id
                download(dl_url, jar_path, force=True)
                return jar_path, build_id
    except Exception as v3_exc:
        print(f"[PAPER] Fill v3 lookup note ({v3_exc}); trying PaperMC v2 fallback...")

    # 2. Fallback: PaperMC Downloads API v2
    try:
        v2_data = get_json(f"{PAPER_API_V2_URL}/versions/{mc_version}/builds")
        v2_builds = v2_data.get("builds") or []
        if not v2_builds:
            raise RuntimeError(f"No Paper builds found for Minecraft {mc_version}.")

        if build_override:
            chosen = next(
                (b for b in v2_builds if str(b.get("build")) == str(build_override)),
                None,
            )
            if not chosen:
                raise RuntimeError(
                    f"Paper build '{build_override}' not found for Minecraft {mc_version}."
                )
        else:
            default_builds = [b for b in v2_builds if b.get("channel") == "default"]
            chosen = (default_builds or v2_builds)[-1]

        build_num = str(chosen["build"])
        app_info = (chosen.get("downloads") or {}).get("application") or {}
        jar_name = app_info.get("name") or f"paper-{mc_version}-{build_num}.jar"
        expected_sha256 = app_info.get("sha256")

        jar_path = paper_cache_dir / jar_name
        if jar_path.is_file():
            if not expected_sha256 or compute_hash(jar_path, "sha256") == expected_sha256.lower():
                print(f"[SERVER] Using cached Paper server JAR: {jar_path}")
                return jar_path, build_num

        dl_url = (
            f"{PAPER_API_V2_URL}/versions/{mc_version}/builds/{build_num}/"
            f"downloads/{jar_name}"
        )
        download(dl_url, jar_path, force=True)
        return jar_path, build_num
    except Exception as exc:
        raise RuntimeError(
            f"Failed to download PaperMC server for Minecraft {mc_version}. "
            f"Verify that Paper supports {mc_version}."
        ) from exc


def _find_git_executable() -> str | None:
    """Finds git on PATH or common Windows Git installation directories."""
    found = shutil.which("git")
    if found:
        return found
    if get_os_name() == "windows":
        candidates = [
            Path(os.environ.get("ProgramFiles", r"C:\Program Files")) / "Git" / "cmd" / "git.exe",
            Path(os.environ.get("ProgramFiles(x86)", r"C:\Program Files (x86)")) / "Git" / "cmd" / "git.exe",
            Path.home() / "AppData" / "Local" / "Programs" / "Git" / "cmd" / "git.exe",
        ]
        for cand in candidates:
            if cand.is_file():
                return str(cand)
    return None


def ensure_spigot_server_jar(
    mc_version: str,
    java_exe: Path,
    meta_dir: Path,
) -> Path:
    """
    Returns a cached Spigot server JAR or builds it officially using SpigotMC BuildTools.
    Requires Git to be installed (checked cleanly up front).
    """
    spigot_cache = meta_dir / "servers" / "spigot"
    spigot_cache.mkdir(parents=True, exist_ok=True)
    cached_jar = spigot_cache / f"spigot-{mc_version}.jar"

    if cached_jar.is_file():
        print(f"[SERVER] Using cached Spigot server JAR: {cached_jar}")
        return cached_jar

    git_exe = _find_git_executable()
    if not git_exe:
        raise RuntimeError(
            "Building Spigot with official BuildTools requires Git, which was not found.\n"
            "Options:\n"
            "  1. Install Git (https://git-scm.com/downloads) and re-run.\n"
            "  2. Use `--loader paper` (drop-in Spigot/Bukkit plugin compatible, instant download).\n"
            "  3. Provide an existing Spigot JAR with `--loader custom --custom-path <spigot.jar>`."
        )

    work_dir = spigot_cache / "buildtools"
    work_dir.mkdir(parents=True, exist_ok=True)
    bt_jar = work_dir / "BuildTools.jar"
    if not bt_jar.is_file():
        download(SPIGOT_BUILDTOOLS_URL, bt_jar, force=True)

    print()
    print("=" * 60)
    print(f" Building Spigot {mc_version} via Official BuildTools (First Run Only)")
    print("=" * 60)
    print("[SPIGOT] This compiles Spigot once and caches it for future launches...")

    env = os.environ.copy()
    git_dir = str(Path(git_exe).parent)
    if git_dir not in env.get("PATH", ""):
        env["PATH"] = git_dir + os.pathsep + env.get("PATH", "")

    cmd = [
        str(java_exe),
        "-jar",
        str(bt_jar),
        "--rev",
        mc_version,
        "--output-dir",
        str(spigot_cache),
    ]
    res = subprocess.run(cmd, cwd=str(work_dir), env=env)
    if res.returncode != 0:
        raise RuntimeError(
            f"Spigot BuildTools exited with code {res.returncode}. "
            f"Check that Spigot supports Minecraft {mc_version} and Java version matches."
        )

    if cached_jar.is_file():
        return cached_jar

    # Fallback: locate generated spigot-*.jar inside output or work dir
    for search_root in (spigot_cache, work_dir):
        matches = sorted(search_root.glob(f"spigot-{mc_version}*.jar"))
        if matches:
            if matches[0].resolve() != cached_jar.resolve():
                shutil.copy2(matches[0], cached_jar)
            return cached_jar

    raise RuntimeError(
        f"BuildTools completed, but spigot-{mc_version}.jar was not found in {spigot_cache}."
    )


def ensure_arclight_server_jar(
    mc_version: str,
    arclight_loader: str | None,
    loader_version: str | None,
    meta_dir: Path,
) -> tuple[Path, str]:
    """
    Finds and downloads an Arclight hybrid (Mods + Bukkit/Paper Plugins) server JAR
    matching mc_version from IzzelAliz/Arclight GitHub Releases.
    Returns (jar_path, resolved_label).
    """
    cache_dir = meta_dir / "servers" / "arclight"
    cache_dir.mkdir(parents=True, exist_ok=True)
    preferred_loader = arclight_loader.lower() if arclight_loader else None

    print(f"[ARCLIGHT] Searching GitHub releases for Minecraft {mc_version}...")
    releases = get_json(ARCLIGHT_RELEASES_URL)
    if not isinstance(releases, list):
        raise RuntimeError("Unexpected response from Arclight GitHub releases API.")

    # Match releases whose assets or release metadata reference mc_version
    mc_pattern = re.compile(rf"(?<![0-9.]){re.escape(mc_version)}(?![0-9.])")

    candidates: list[tuple[int, str, dict]] = []
    for rel in releases:
        tag = str(rel.get("tag_name") or "")
        body = str(rel.get("body") or "")
        name = str(rel.get("name") or "")
        is_prerelease = bool(rel.get("prerelease"))

        if loader_version and loader_version.lower() not in tag.lower():
            continue

        for asset in rel.get("assets") or []:
            aname: str = asset.get("name") or ""
            alower = aname.lower()
            if not alower.endswith(".jar") or "arclight" not in alower:
                continue
            if any(skip in alower for skip in ("sources", "javadoc", "api")):
                continue

            # Determine mod loader flavor from filename
            flavor = "forge"
            for fl in ("neoforge", "fabric", "forge"):
                if fl in alower:
                    flavor = fl
                    break

            if preferred_loader and flavor != preferred_loader:
                continue

            # Check Minecraft version match in filename first, then release title/body
            in_filename = bool(mc_pattern.search(aname))
            in_release_text = bool(mc_pattern.search(f"{name}\n{body}"))
            if not in_filename and not in_release_text:
                continue

            score = 0
            if in_filename:
                score += 100
            if not is_prerelease:
                score += 20
            if flavor == "fabric":
                score += 3
            elif flavor == "neoforge":
                score += 2
            elif flavor == "forge":
                score += 1

            candidates.append((score, f"{flavor} ({tag})", asset))

    if not candidates:
        flavor_note = f" ({preferred_loader})" if preferred_loader else ""
        raise RuntimeError(
            f"No Arclight release found for Minecraft {mc_version}{flavor_note}. "
            "Check supported versions at https://github.com/IzzelAliz/Arclight/releases "
            "or download a nightly JAR from https://arclight.izzel.io/ and use `--loader custom`."
        )

    candidates.sort(key=lambda item: item[0], reverse=True)
    _, label, chosen_asset = candidates[0]
    jar_name = chosen_asset["name"]
    dl_url = chosen_asset["browser_download_url"]
    jar_path = cache_dir / jar_name

    if jar_path.is_file():
        print(f"[SERVER] Using cached Arclight JAR ({label}): {jar_path}")
        return jar_path, label

    download(dl_url, jar_path, force=True)
    return jar_path, label


def _locate_forge_neoforge_server_launch(
    server_dir: Path,
    flavor: str,
    full_version: str,
) -> list[str] | None:
    """
    Locates the launch arguments for an installed Forge or NeoForge server:
      - Modern (1.17+): `['@libraries/.../win_args.txt']` or `unix_args.txt`
      - Legacy (<=1.16.5): `['-jar', '<forge-universal.jar>']`
    Returns argument list (to follow JVM memory flags) or None if not yet installed.
    """
    args_filename = "win_args.txt" if get_os_name() == "windows" else "unix_args.txt"
    if flavor == "neoforge":
        expected = (
            server_dir
            / "libraries"
            / "net"
            / "neoforged"
            / "neoforge"
            / full_version
            / args_filename
        )
    else:
        expected = (
            server_dir
            / "libraries"
            / "net"
            / "minecraftforge"
            / "forge"
            / full_version
            / args_filename
        )

    if expected.is_file():
        return [f"@{expected}"]

    # Search libraries/ in case version naming differs slightly (e.g. -mc_version suffix)
    libs_root = server_dir / "libraries"
    if libs_root.is_dir():
        matches = sorted(libs_root.rglob(args_filename))
        for m in matches:
            if full_version in str(m):
                return [f"@{m}"]
        if matches:
            return [f"@{matches[-1]}"]

    # Legacy Forge server JARs in server_dir root
    for pattern in (
        f"forge-{full_version}*.jar",
        "forge-*-universal.jar",
        "forge-*.jar",
    ):
        for jar in sorted(server_dir.glob(pattern)):
            if "installer" not in jar.name.lower():
                return ["-jar", str(jar)]

    return None


def prepare_forge_server(
    mc_version: str,
    loader_version: str | None,
    java_exe: Path,
    meta_dir: Path,
    server_dir: Path,
) -> tuple[list[str], str]:
    """Downloads Forge installer and runs headless `--installServer` into server_dir."""
    forge_ver = resolve_forge_version(mc_version, loader_version)
    full_ver = f"{mc_version}-{forge_ver}"

    existing = _locate_forge_neoforge_server_launch(server_dir, "forge", full_ver)
    if existing:
        print(f"[FORGE] Server already installed ({full_ver}).")
        return existing, full_ver

    cache_dir = meta_dir / "installers"
    cache_dir.mkdir(parents=True, exist_ok=True)

    installer_jar: Path | None = None
    last_err: Exception | None = None
    for candidate_ver in (full_ver, f"{full_ver}-{mc_version}"):
        target = cache_dir / f"forge-{candidate_ver}-installer.jar"
        if target.is_file():
            installer_jar = target
            break
        url = f"{FORGE_MAVEN_URL}/{candidate_ver}/forge-{candidate_ver}-installer.jar"
        try:
            download(url, target)
            installer_jar = target
            break
        except Exception as exc:
            last_err = exc

    if installer_jar is None:
        raise RuntimeError(
            f"Could not download Forge server installer for {full_ver}."
        ) from last_err

    print()
    print("=" * 60)
    print(f" Installing Forge Server ({full_ver})")
    print("=" * 60)
    res = subprocess.run(
        [str(java_exe), "-jar", str(installer_jar), "--installServer"],
        cwd=str(server_dir),
    )
    if res.returncode != 0:
        raise RuntimeError(f"Forge server installer failed (exit {res.returncode}).")

    launch_args = _locate_forge_neoforge_server_launch(server_dir, "forge", full_ver)
    if not launch_args:
        raise RuntimeError(
            f"Forge server installer finished, but no launch JAR or args file was found in {server_dir}."
        )
    return launch_args, full_ver


def prepare_neoforge_server(
    mc_version: str,
    loader_version: str | None,
    java_exe: Path,
    meta_dir: Path,
    server_dir: Path,
) -> tuple[list[str], str]:
    """Downloads NeoForge installer and runs headless `--installServer` into server_dir."""
    nf_ver = resolve_neoforge_version(mc_version, loader_version)

    existing = _locate_forge_neoforge_server_launch(server_dir, "neoforge", nf_ver)
    if existing:
        print(f"[NEOFORGE] Server already installed ({nf_ver}).")
        return existing, nf_ver

    cache_dir = meta_dir / "installers"
    cache_dir.mkdir(parents=True, exist_ok=True)
    installer_jar = cache_dir / f"neoforge-{nf_ver}-installer.jar"
    if not installer_jar.is_file():
        url = f"{NEOFORGE_MAVEN_URL}/{nf_ver}/neoforge-{nf_ver}-installer.jar"
        download(url, installer_jar)

    print()
    print("=" * 60)
    print(f" Installing NeoForge Server ({nf_ver})")
    print("=" * 60)
    res = subprocess.run(
        [str(java_exe), "-jar", str(installer_jar), "--installServer"],
        cwd=str(server_dir),
    )
    if res.returncode != 0:
        raise RuntimeError(f"NeoForge server installer failed (exit {res.returncode}).")

    launch_args = _locate_forge_neoforge_server_launch(server_dir, "neoforge", nf_ver)
    if not launch_args:
        raise RuntimeError(
            f"NeoForge server installer finished, but no launch args file was found in {server_dir}."
        )
    return launch_args, nf_ver


def prepare_custom_server(
    custom_path_str: str,
    java_exe: Path,
    min_memory: str,
    max_memory: str,
    extra_jvm_args: list[str],
    extra_server_args: list[str],
) -> tuple[list[str], Path | None]:
    """
    Prepares launch command for `--server --loader custom --custom-path <path>`.
    Supports:
      - .jar file        -> java -Xms -Xmx ... -jar <jar> [args]
      - .txt args file   -> java -Xms -Xmx ... @<args.txt> [args]
      - .sh/.bat/.cmd    -> runs startup script directly
      - directory        -> detects win_args.txt/unix_args.txt or server .jar inside
    Returns (full_cmd, optional_override_cwd).
    """
    path = resolve_path(custom_path_str)
    if not path.exists():
        raise FileNotFoundError(f"Custom server path not found: {path}")

    if path.is_dir():
        args_file_name = "win_args.txt" if get_os_name() == "windows" else "unix_args.txt"
        libs_args = sorted((path / "libraries").rglob(args_file_name)) if (path / "libraries").is_dir() else []
        if libs_args:
            return (
                [
                    str(java_exe),
                    f"-Xms{min_memory}",
                    f"-Xmx{max_memory}",
                    *extra_jvm_args,
                    f"@{libs_args[-1]}",
                    *extra_server_args,
                ],
                path,
            )

        jars = [
            j for j in sorted(path.glob("*.jar"))
            if "installer" not in j.name.lower()
        ]
        if len(jars) == 1:
            return (
                [
                    str(java_exe),
                    f"-Xms{min_memory}",
                    f"-Xmx{max_memory}",
                    *extra_jvm_args,
                    "-jar",
                    str(jars[0]),
                    *extra_server_args,
                ],
                path,
            )
        if len(jars) > 1:
            raise RuntimeError(
                f"Multiple .jar files found in '{path}'. Pass the exact .jar file to --custom-path."
            )
        raise RuntimeError(
            f"No server .jar or {args_file_name} found in custom directory: {path}"
        )

    suffix = path.suffix.lower()
    if suffix == ".jar":
        return (
            [
                str(java_exe),
                f"-Xms{min_memory}",
                f"-Xmx{max_memory}",
                *extra_jvm_args,
                "-jar",
                str(path),
                *extra_server_args,
            ],
            None,
        )
    if suffix == ".txt":
        return (
            [
                str(java_exe),
                f"-Xms{min_memory}",
                f"-Xmx{max_memory}",
                *extra_jvm_args,
                f"@{path}",
                *extra_server_args,
            ],
            None,
        )
    if suffix in (".bat", ".cmd"):
        if get_os_name() != "windows":
            raise RuntimeError(f"Cannot run Windows batch script '{path.name}' on {get_os_name()}.")
        return ["cmd", "/c", str(path), *extra_server_args], path.parent
    if suffix == ".sh":
        if get_os_name() == "windows":
            raise RuntimeError(f"Cannot run Unix shell script '{path.name}' directly on Windows.")
        return ["sh", str(path), *extra_server_args], path.parent

    raise RuntimeError(
        f"Unsupported custom server path '{path.name}'. "
        "Provide a .jar, args .txt, startup script (.sh/.bat), or server directory."
    )


def is_server_eula_accepted(server_dir: Path) -> bool:
    """Returns True if `<server_dir>/eula.txt` already contains `eula=true`."""
    eula_path = server_dir / "eula.txt"
    if not eula_path.is_file():
        return False
    try:
        content = eula_path.read_text(encoding="utf-8", errors="ignore")
        for line in content.splitlines():
            stripped = line.strip()
            if stripped.startswith("#"):
                continue
            if stripped.lower().replace(" ", "") == "eula=true":
                return True
    except OSError:
        return False
    return False


def _resolve_server_eula_dir(prof: dict) -> Path:
    """Determines the directory where `eula.txt` resides for a saved server profile."""
    inst_dir = resolve_path(prof["dir"])
    if prof.get("loader") == "custom" and prof.get("custom_path"):
        try:
            cp = resolve_path(prof["custom_path"])
            if cp.is_dir():
                return cp
            if cp.suffix.lower() in (".sh", ".bat", ".cmd"):
                return cp.parent
        except Exception:
            pass
    return inst_dir


def ensure_server_eula(server_dir: Path, accept_eula: bool = False) -> None:
    """
    Ensures `<server_dir>/eula.txt` has `eula=true`.
    If not yet accepted, accepts via `--accept-eula` or prompts interactively.
    """
    eula_path = server_dir / "eula.txt"
    if is_server_eula_accepted(server_dir):
        return

    if not accept_eula:
        if sys.stdin.isatty():
            print()
            print("[EULA] By running a Minecraft server, you agree to Mojang's EULA:")
            print("       https://aka.ms/MinecraftEULA")
            if not prompt_yes_no("Do you accept the Minecraft EULA?", default=False):
                raise RuntimeError("Minecraft EULA was not accepted. Server launch cancelled.")
        else:
            raise RuntimeError(
                f"Minecraft EULA is not accepted in {eula_path}.\n"
                "Pass --accept-eula (indicating agreement to https://aka.ms/MinecraftEULA) "
                "or set eula=true in eula.txt."
            )

    eula_path.write_text(
        "# Generated by CustomMinecraftLauncher\n"
        "# By setting eula=true you indicate agreement to https://aka.ms/MinecraftEULA\n"
        "eula=true\n",
        encoding="utf-8",
    )
    print(f"[EULA] Wrote eula=true to {eula_path}")


def resolve_and_configure_server_port(
    server_dir: Path,
    explicit_port: int | None = None,
) -> int:
    """
    Reads `server-port` from `<server_dir>/server.properties` (default 25565).
    If explicit_port is provided, updates or creates `server.properties` with that port.
    """
    props_path = server_dir / "server.properties"
    lines: list[str] = []
    current_port: int | None = None

    if props_path.is_file():
        lines = props_path.read_text(encoding="utf-8", errors="ignore").splitlines()
        for line in lines:
            stripped = line.strip()
            if stripped.startswith("#") or "=" not in stripped:
                continue
            k, v = stripped.split("=", 1)
            if k.strip() == "server-port":
                try:
                    current_port = int(v.strip())
                except ValueError:
                    pass

    if explicit_port is None:
        return current_port or DEFAULT_SERVER_PORT

    if not (1 <= explicit_port <= 65535):
        raise ValueError(f"Invalid server port: {explicit_port} (must be 1-65535).")

    updated = False
    new_lines: list[str] = []
    for line in lines:
        stripped = line.strip()
        if not stripped.startswith("#") and "=" in stripped:
            k, _ = stripped.split("=", 1)
            if k.strip() == "server-port":
                new_lines.append(f"server-port={explicit_port}")
                updated = True
                continue
        new_lines.append(line)

    if not updated:
        new_lines.append(f"server-port={explicit_port}")

    props_path.write_text("\n".join(new_lines) + "\n", encoding="utf-8")
    print(f"[SERVER] Configured server-port={explicit_port} in {props_path}")
    return explicit_port


def build_and_launch_server(
    meta_dir: Path,
    server_dir: Path,
    loader: str,
    mc_version: str | None,
    loader_version: str | None,
    arclight_loader: str | None,
    custom_path: str | None,
    java_path: str | None,
    min_memory: str,
    max_memory: str,
    extra_jvm_args: list[str],
    extra_server_args: list[str],
    accept_eula: bool = False,
    server_port: int | None = None,
    show_gui: bool = False,
    port_forward: bool = False,
    keep_port_forward: bool = False,
    tunnel: str | None = None,
    tunnel_target: str | None = None,
    tunnel_cmd: str | None = None,
    debug: bool = False,
    process_callback=None,
    cancel_event: threading.Event | None = None,
    stream_output: bool = False,
) -> int:
    """
    Prepares Java and the selected Minecraft server loader (vanilla, fabric, forge,
    neoforge, spigot, paper, arclight, or custom), optionally configures port forwarding
    or tunneling if explicitly requested, and launches the server.
    """
    meta_dir.mkdir(parents=True, exist_ok=True)
    server_dir.mkdir(parents=True, exist_ok=True)

    resolved_mc: str | None = None
    mojang_json: dict | None = None
    required_java = DEFAULT_JAVA_MAJOR

    if loader != "custom" or mc_version:
        resolved_mc = resolve_mc_version(mc_version)
        meta_search_dirs = scan_existing_meta_summary(meta_dir, resolved_mc, f"server:{loader}")
        try:
            mojang_json = get_mojang_version_json(resolved_mc, meta_dir, meta_search_dirs)
            required_java = int(
                (mojang_json.get("javaVersion") or {}).get("majorVersion", DEFAULT_JAVA_MAJOR)
            )
        except Exception as exc:
            if loader == "vanilla":
                raise
            print(
                f"[SERVER] Note: Could not read Mojang metadata for '{resolved_mc}' ({exc}); "
                f"defaulting to Java {DEFAULT_JAVA_MAJOR}."
            )

    java_exe, java_major = ensure_java(
        meta_dir,
        required_major=required_java,
        custom_java_path=java_path,
    )

    server_game_args = list(extra_server_args)
    if not show_gui and "nogui" not in server_game_args and "--nogui" not in server_game_args:
        server_game_args.append("nogui")

    print()
    print("=" * 60)
    print(f" Preparing Minecraft Server ({loader} {resolved_mc or ''})".rstrip() + ")")
    print("=" * 60)

    resolved_loader_label: str | None = None
    launch_cwd = server_dir
    cmd: list[str]

    if loader == "vanilla":
        assert resolved_mc and mojang_json
        jar_path = ensure_vanilla_server_jar(resolved_mc, mojang_json, meta_dir)
        cmd = [
            str(java_exe),
            f"-Xms{min_memory}",
            f"-Xmx{max_memory}",
            *extra_jvm_args,
            "-jar",
            str(jar_path),
            *server_game_args,
        ]

    elif loader == "fabric":
        assert resolved_mc
        jar_path, resolved_loader_label = ensure_fabric_server_jar(
            resolved_mc, loader_version, meta_dir
        )
        cmd = [
            str(java_exe),
            f"-Xms{min_memory}",
            f"-Xmx{max_memory}",
            *extra_jvm_args,
            "-jar",
            str(jar_path),
            *server_game_args,
        ]

    elif loader == "paper":
        assert resolved_mc
        jar_path, build_id = ensure_paper_server_jar(
            resolved_mc, loader_version, meta_dir
        )
        resolved_loader_label = f"build {build_id}"
        cmd = [
            str(java_exe),
            f"-Xms{min_memory}",
            f"-Xmx{max_memory}",
            *extra_jvm_args,
            "-jar",
            str(jar_path),
            *server_game_args,
        ]

    elif loader == "spigot":
        assert resolved_mc
        jar_path = ensure_spigot_server_jar(resolved_mc, java_exe, meta_dir)
        cmd = [
            str(java_exe),
            f"-Xms{min_memory}",
            f"-Xmx{max_memory}",
            *extra_jvm_args,
            "-jar",
            str(jar_path),
            *server_game_args,
        ]

    elif loader == "arclight":
        assert resolved_mc
        jar_path, resolved_loader_label = ensure_arclight_server_jar(
            resolved_mc, arclight_loader, loader_version, meta_dir
        )
        cmd = [
            str(java_exe),
            f"-Xms{min_memory}",
            f"-Xmx{max_memory}",
            *extra_jvm_args,
            "-jar",
            str(jar_path),
            *server_game_args,
        ]

    elif loader == "forge":
        assert resolved_mc
        loader_launch_args, resolved_loader_label = prepare_forge_server(
            resolved_mc, loader_version, java_exe, meta_dir, server_dir
        )
        cmd = [
            str(java_exe),
            f"-Xms{min_memory}",
            f"-Xmx{max_memory}",
            *extra_jvm_args,
            *loader_launch_args,
            *server_game_args,
        ]

    elif loader == "neoforge":
        assert resolved_mc
        loader_launch_args, resolved_loader_label = prepare_neoforge_server(
            resolved_mc, loader_version, java_exe, meta_dir, server_dir
        )
        cmd = [
            str(java_exe),
            f"-Xms{min_memory}",
            f"-Xmx{max_memory}",
            *extra_jvm_args,
            *loader_launch_args,
            *server_game_args,
        ]

    elif loader == "custom":
        if not custom_path:
            raise RuntimeError("--server --loader custom requires --custom-path <file_or_dir>.")
        cmd, override_cwd = prepare_custom_server(
            custom_path,
            java_exe,
            min_memory,
            max_memory,
            extra_jvm_args,
            server_game_args,
        )
        if override_cwd:
            launch_cwd = override_cwd
        resolved_loader_label = str(resolve_path(custom_path).name)

    else:
        raise RuntimeError(
            f"Unsupported server loader '{loader}'. "
            f"Choose one of: {', '.join(SERVER_LOADERS)}."
        )

    # Ensure EULA is accepted and resolve active port
    ensure_server_eula(launch_cwd, accept_eula=accept_eula)
    active_port = resolve_and_configure_server_port(launch_cwd, explicit_port=server_port)

    # Opt-in networking (OFF by default unless --port-forward or --tunnel is passed)
    pf_session: PortForwardSession | None = None
    tunnel_session: TunnelSession | None = None

    try:
        if port_forward:
            pf_session = setup_port_forward(
                internal_port=active_port,
                external_port=active_port,
                description=f"Minecraft Server ({loader})",
                keep_on_exit=keep_port_forward,
            )

        if tunnel:
            tunnel_session = start_port_tunnel(
                provider=tunnel,
                local_port=active_port,
                meta_dir=meta_dir,
                target=tunnel_target,
                custom_cmd=tunnel_cmd,
            )

        print()
        print("=" * 60)
        print(" Launching Minecraft Server")
        print("=" * 60)
        print(
            f"  Loader     : {loader}"
            + (f" ({resolved_loader_label})" if resolved_loader_label else "")
        )
        if resolved_mc:
            print(f"  MC Version : {resolved_mc}")
        print(f"  Server Dir : {launch_cwd}")
        print(f"  Port       : {active_port} (LAN: {get_local_lan_ip()}:{active_port})")
        if pf_session and pf_session.external_ip:
            print(f"  Public IP  : {pf_session.external_ip}:{pf_session.external_port} (UPnP/NAT-PMP)")
        if tunnel_session and tunnel_session.public_address:
            print(f"  Tunnel     : {tunnel_session.public_address} ({tunnel_session.provider})")
        print(f"  Java       : {java_exe} (Java {java_major})")
        print(f"  Memory     : {min_memory} - {max_memory}")
        print()

        if debug:
            print("[DEBUG] Server launch command:")
            print(" ", " ".join(cmd))
            print()

        return _run_managed_subprocess(
            cmd,
            cwd=launch_cwd,
            is_server=True,
            process_callback=process_callback,
            cancel_event=cancel_event,
            stream_output=stream_output,
        )
    finally:
        if tunnel_session:
            tunnel_session.close()
        if pf_session and not keep_port_forward:
            pf_session.close()


# ============================================================
# MULTI-SOURCE CONTENT INSTALLER (STEP 3)
# Mods, Datapacks, Resourcepacks, Shaderpacks, Server Plugins,
# Modpacks, and Data+Resourcepack Combos
# ============================================================

CONTENT_TYPE_ALIASES = {
    "auto": "auto",
    "mod": "mod",
    "mods": "mod",
    "plugin": "plugin",
    "plugins": "plugin",
    "serverplugin": "plugin",
    "serverplugins": "plugin",
    "server-plugin": "plugin",
    "server-plugins": "plugin",
    "resourcepack": "resourcepack",
    "resourcepacks": "resourcepack",
    "resource-pack": "resourcepack",
    "resource-packs": "resourcepack",
    "rp": "resourcepack",
    "texturepack": "resourcepack",
    "texturepacks": "resourcepack",
    "shader": "shaderpack",
    "shaders": "shaderpack",
    "shaderpack": "shaderpack",
    "shaderpacks": "shaderpack",
    "shader-pack": "shaderpack",
    "shader-packs": "shaderpack",
    "datapack": "datapack",
    "datapacks": "datapack",
    "data-pack": "datapack",
    "data-packs": "datapack",
    "dp": "datapack",
    "modpack": "modpack",
    "modpacks": "modpack",
    "combo": "combo",
    "dual": "combo",
    "data+resource": "combo",
    "data+resourcepack": "combo",
    "data+resource_pack": "combo",
    "datapack+resourcepack": "combo",
    "data-resource": "combo",
    "data-resource-combo": "combo",
}

PLUGIN_ONLY_LOADERS = {"paper", "spigot", "purpur", "bukkit", "folia", "velocity", "bungeecord", "waterfall"}
MOD_LOADERS_SET = {"fabric", "forge", "neoforge", "quilt"}


def normalize_content_type(value: str | None) -> str:
    """Normalizes content type names and aliases to a canonical CONTENT_TYPES value."""
    if not value:
        return "auto"
    key = value.strip().lower().replace(" ", "")
    if key in CONTENT_TYPE_ALIASES:
        return CONTENT_TYPE_ALIASES[key]
    raise RuntimeError(
        f"Unknown content type '{value}'. "
        f"Supported types: {', '.join(CONTENT_TYPES)}."
    )


def sanitize_filename(name: str, fallback: str = "download.bin") -> str:
    """Strips directory components and illegal filesystem characters from a filename."""
    base = Path(urllib.parse.unquote(name)).name.strip()
    cleaned = re.sub(r'[<>:"/\\|?*\x00-\x1f]', "_", base).strip(". ")
    return cleaned or fallback


def is_zip_or_jar_file(file_path: Path) -> bool:
    """Checks for ZIP/JAR magic bytes (PK\\x03\\x04 or empty ZIP PK\\x05\\x06)."""
    try:
        with open(file_path, "rb") as f:
            sig = f.read(4)
        return sig in (b"PK\x03\x04", b"PK\x05\x06", b"PK\x07\x08")
    except OSError:
        return False


def _mc_minor_prefix(mc_version: str | None) -> str | None:
    """Returns '1.21' from '1.21.4' for soft minor-version compatibility checks."""
    if not mc_version:
        return None
    parts = mc_version.strip().split(".")
    if len(parts) >= 2:
        return f"{parts[0]}.{parts[1]}"
    return mc_version.strip()


def _mc_version_matches(
    available_versions: list[str],
    target_mc: str | None,
    allow_minor_fallback: bool = False,
) -> bool:
    """Checks whether target_mc is present in available_versions (optionally matching 1.X)."""
    if not target_mc:
        return True
    if not available_versions:
        return False
    norm = {str(v).strip().lower() for v in available_versions}
    t = target_mc.strip().lower()
    if t in norm:
        return True
    if allow_minor_fallback:
        minor = _mc_minor_prefix(t)
        if minor and any(v == minor or v.startswith(f"{minor}.") for v in norm):
            return True
    return False


def inspect_pack_zip(archive_path: Path) -> dict:
    """
    Inspects a local .zip or .mrpack archive to classify Minecraft pack types:
      - 'modpack'     : Modrinth, CurseForge, Prism/MultiMC, ATLauncher, or Technic pack
      - 'dual'        : Single pack zip containing BOTH data/ and assets/ (+ pack.mcmeta)
      - 'bundle_zips' : Zip wrapping nested datapack .zip(s) and/or resourcepack .zip(s)
      - 'bundle_dirs' : Zip containing separate datapack/ and resourcepack/ subfolders
      - 'datapack'    : Standard Minecraft datapack (pack.mcmeta + data/)
      - 'resourcepack': Standard Minecraft resourcepack (pack.mcmeta + assets/)
      - 'shaderpack'  : Shader pack containing shaders/
      - 'unknown'     : Could not classify
    """
    result: dict = {
        "kind": "unknown",
        "prefix": "",
        "has_data": False,
        "has_assets": False,
        "has_shaders": False,
        "nested_datapacks": [],
        "nested_resourcepacks": [],
        "nested_duals": [],
        "datapack_dirs": [],
        "resourcepack_dirs": [],
    }
    if not archive_path.is_file() or not is_zip_or_jar_file(archive_path):
        return result

    try:
        with ZipFile(archive_path, "r") as zf:
            names = zf.namelist()

            # 1. Check for modpack markers first
            for marker in (
                "modrinth.index.json",
                "manifest.json",
                "mmc-pack.json",
                "instance.json",
                "bin/modpack.jar",
                "bin/version.json",
            ):
                if _find_archive_member(zf, marker):
                    if marker == "manifest.json":
                        found = _find_archive_member(zf, marker)
                        assert found is not None
                        try:
                            mdata = json.loads(zf.read(found[0]).decode("utf-8"))
                            if "minecraft" not in mdata and mdata.get("manifestType") != "minecraftModpack":
                                continue
                        except Exception:
                            continue
                    result["kind"] = "modpack"
                    return result

            # 2. Check for pack.mcmeta at root or one wrapper folder deep
            mcmeta = _find_archive_member(zf, "pack.mcmeta")
            if mcmeta:
                _, prefix = mcmeta
                result["prefix"] = prefix
                has_data = any(
                    n.startswith(f"{prefix}data/") and not n.endswith("/") for n in names
                )
                has_assets = any(
                    n.startswith(f"{prefix}assets/") and not n.endswith("/") for n in names
                )
                result["has_data"] = has_data
                result["has_assets"] = has_assets
                if has_data and has_assets:
                    result["kind"] = "dual"
                    return result
                if has_data:
                    result["kind"] = "datapack"
                    return result
                if has_assets:
                    result["kind"] = "resourcepack"
                    return result

            # 3. Check for shaderpack (shaders/ folder at root or 1 level deep)
            has_shaders = any(
                n.startswith("shaders/")
                or (n.count("/") >= 2 and n.split("/", 2)[1] == "shaders")
                for n in names
                if not n.endswith("/")
            )
            if has_shaders and not mcmeta:
                result["has_shaders"] = True
                result["kind"] = "shaderpack"
                return result

            # 4. Check for bundle of nested .zip files (e.g., combo pack containing *_dp.zip + *_rp.zip)
            nested_zips = [
                n for n in names
                if n.lower().endswith(".zip")
                and not n.endswith("/")
                and not n.startswith("__MACOSX/")
            ]
            for nz in nested_zips:
                info = zf.getinfo(nz)
                # Skip excessively large nested blobs in memory (>150 MB)
                if info.file_size > 150 * 1024 * 1024:
                    continue
                try:
                    with ZipFile(io.BytesIO(zf.read(nz)), "r") as inner:
                        inames = inner.namelist()
                        imc = _find_archive_member(inner, "pack.mcmeta")
                        ipref = imc[1] if imc else ""
                        idata = any(
                            x.startswith(f"{ipref}data/") and not x.endswith("/")
                            for x in inames
                        )
                        iassets = any(
                            x.startswith(f"{ipref}assets/") and not x.endswith("/")
                            for x in inames
                        )
                        if idata and iassets:
                            result["nested_duals"].append(nz)
                        elif idata:
                            result["nested_datapacks"].append(nz)
                        elif iassets:
                            result["nested_resourcepacks"].append(nz)
                except (BadZipFile, OSError):
                    continue

            if (
                result["nested_duals"]
                or (result["nested_datapacks"] and result["nested_resourcepacks"])
                or result["nested_datapacks"]
                or result["nested_resourcepacks"]
            ):
                result["kind"] = "bundle_zips"
                return result

            # 5. Check for bundle of separate subfolders containing pack.mcmeta
            sub_mcmetas = [
                n for n in names
                if n.endswith("/pack.mcmeta") and not n.startswith("__MACOSX/")
            ]
            for sm in sub_mcmetas:
                sub_prefix = sm[: -len("pack.mcmeta")]
                sdata = any(
                    x.startswith(f"{sub_prefix}data/") and not x.endswith("/")
                    for x in names
                )
                sassets = any(
                    x.startswith(f"{sub_prefix}assets/") and not x.endswith("/")
                    for x in names
                )
                if sdata:
                    result["datapack_dirs"].append(sub_prefix)
                if sassets:
                    result["resourcepack_dirs"].append(sub_prefix)

            if result["datapack_dirs"] or result["resourcepack_dirs"]:
                result["kind"] = "bundle_dirs"
                return result

    except (BadZipFile, OSError):
        pass

    return result


def _repack_zip_prefix(src_zf: ZipFile, prefix: str, dest_zip: Path) -> None:
    """Packages all files under `prefix` in src_zf into a clean root-level zip at dest_zip."""
    dest_zip.parent.mkdir(parents=True, exist_ok=True)
    tmp_zip = dest_zip.with_name(f"{dest_zip.name}.{os.getpid()}.part")
    try:
        with ZipFile(tmp_zip, "w", compression=ZIP_DEFLATED) as out_zf:
            for member in src_zf.namelist():
                if not member.startswith(prefix) or member.endswith("/"):
                    continue
                rel = member[len(prefix):]
                if not rel:
                    continue
                out_zf.writestr(rel, src_zf.read(member))
        os.replace(tmp_zip, dest_zip)
    except Exception:
        tmp_zip.unlink(missing_ok=True)
        raise


def _read_server_level_name(server_dir: Path) -> str:
    """Reads `level-name` from `<server_dir>/server.properties`, defaulting to 'world'."""
    props = server_dir / "server.properties"
    if props.is_file():
        for line in props.read_text(encoding="utf-8", errors="ignore").splitlines():
            stripped = line.strip()
            if stripped.startswith("#") or "=" not in stripped:
                continue
            k, v = stripped.split("=", 1)
            if k.strip() == "level-name" and v.strip():
                return v.strip()
    return "world"


def resolve_datapack_dirs(
    instance_dir: Path,
    is_server: bool,
    world: str | None = None,
) -> list[Path]:
    """
    Determines the destination `datapacks/` folder(s) for datapacks or combos.
      - Server: `<server_dir>/<level-name>/datapacks` (or `--world` override)
      - Client:
          * `--world all` -> every save in `<profile>/saves/*/datapacks`
          * `--world <name_or_path>` -> that world's `datapacks/`
          * omitted -> single existing save if 1 exists, interactive prompt if multiple
            in a TTY, or `<profile>/datapacks/` staging folder otherwise.
    """
    if world:
        cleaned = strip_quotes(world)
        if cleaned.lower() == "all" and not is_server:
            saves_dir = instance_dir / "saves"
            worlds = [
                d / "datapacks"
                for d in sorted(saves_dir.iterdir())
                if d.is_dir() and (d / "level.dat").is_file()
            ] if saves_dir.is_dir() else []
            if worlds:
                return worlds
            print(
                f"[DATAPACK] No worlds found in {saves_dir}; "
                f"staging in {instance_dir / 'datapacks'}."
            )
            return [instance_dir / "datapacks"]

        # Check if user passed an explicit filesystem path
        if os.path.sep in cleaned or "/" in cleaned or cleaned.startswith((".", "~")):
            p = resolve_path(cleaned)
            return [p if p.name.lower() == "datapacks" else (p / "datapacks")]

        if is_server:
            return [safe_join(instance_dir, f"{cleaned}/datapacks")]
        return [safe_join(instance_dir, f"saves/{cleaned}/datapacks")]

    if is_server:
        level_name = _read_server_level_name(instance_dir)
        return [safe_join(instance_dir, f"{level_name}/datapacks")]

    # Client with no explicit --world: inspect saves/
    saves_dir = instance_dir / "saves"
    existing_worlds: list[Path] = []
    if saves_dir.is_dir():
        existing_worlds = [
            d for d in sorted(saves_dir.iterdir())
            if d.is_dir() and (d / "level.dat").is_file()
        ]

    if len(existing_worlds) == 1:
        print(f"[DATAPACK] Auto-selected client world: {existing_worlds[0].name}")
        return [existing_worlds[0] / "datapacks"]

    if len(existing_worlds) > 1 and sys.stdin.isatty():
        print()
        print("[DATAPACK] Multiple client worlds found:")
        for idx, wdir in enumerate(existing_worlds, start=1):
            print(f"  {idx}. {wdir.name}")
        print("  A. All worlds")
        print(f"  S. Shared folder ({instance_dir / 'datapacks'})")
        choice = (prompt_value("Install datapack to which world?", "1") or "1").strip()
        if choice.lower() in ("a", "all"):
            return [w / "datapacks" for w in existing_worlds]
        if choice.lower() in ("s", "shared"):
            return [instance_dir / "datapacks"]
        if choice.isdigit() and 1 <= int(choice) <= len(existing_worlds):
            return [existing_worlds[int(choice) - 1] / "datapacks"]
        return [safe_join(instance_dir, f"saves/{choice}/datapacks")]

    staged = instance_dir / "datapacks"
    print(
        f"[DATAPACK] Note: No single world selected; installing into {staged}. "
        "Pass --world <world_name> (or --world all) to target a specific save."
    )
    return [staged]


def _copy_to_dest(src: Path, dest_dir: Path, filename: str) -> Path:
    """Safely copies src into dest_dir/filename and returns the destination Path."""
    dest_dir.mkdir(parents=True, exist_ok=True)
    target = safe_join(dest_dir, sanitize_filename(filename, fallback=src.name))
    if src.resolve() != target.resolve():
        shutil.copy2(src, target)
    return target


def place_content_file(
    src_file: Path,
    dest_filename: str,
    content_type: str,
    instance_dir: Path,
    is_server: bool,
    loader: str | None = None,
    world: str | None = None,
    cf_api_key: str | None = None,
    mods_cache_dir: Path | None = None,
) -> tuple[str, list[Path]]:
    """
    Routes a downloaded or local file to the correct destination folder(s) inside
    instance_dir, including full handling for modpacks and data+resourcepack combos.
    Returns (resolved_content_type, list_of_installed_paths).
    """
    ctype = normalize_content_type(content_type)
    safe_name = sanitize_filename(dest_filename, fallback=src_file.name)
    lower_name = safe_name.lower()

    # 1. Inspect archive if it's a .mrpack or .zip
    zip_info: dict | None = None
    if lower_name.endswith((".mrpack", ".zip")) and is_zip_or_jar_file(src_file):
        zip_info = inspect_pack_zip(src_file)

    # 2. Modpack handling
    if ctype == "modpack" or (
        ctype == "auto" and (lower_name.endswith(".mrpack") or (zip_info and zip_info["kind"] == "modpack"))
    ):
        install_modpack(
            str(src_file),
            instance_dir,
            cf_api_key=cf_api_key,
            cached_archive=src_file,
            mods_cache_dir=mods_cache_dir,
            side="server" if is_server else "client",
        )
        return "modpack", [instance_dir / ".modpack_installed.json"]

    # 3. Data + Resource Pack Combo handling (auto-detected or explicitly requested)
    if zip_info and zip_info["kind"] in ("dual", "bundle_zips", "bundle_dirs") and ctype in (
        "combo", "auto", "datapack", "resourcepack"
    ):
        installed: list[Path] = []
        rp_dir = instance_dir / "resourcepacks"
        dp_dirs = resolve_datapack_dirs(instance_dir, is_server, world)
        kind = zip_info["kind"]

        if kind == "dual":
            # Single pack with both data/ and assets/ -> place in BOTH folders
            if zip_info.get("prefix"):
                # Repack wrapper folder so pack.mcmeta is at root
                rp_target = safe_join(rp_dir, safe_name)
                with ZipFile(src_file, "r") as zf:
                    _repack_zip_prefix(zf, zip_info["prefix"], rp_target)
                installed.append(rp_target)
                print(f"[COMBO] Installed resourcepack half -> {rp_target}")
                for dp_dir in dp_dirs:
                    dp_target = _copy_to_dest(rp_target, dp_dir, safe_name)
                    installed.append(dp_target)
                    print(f"[COMBO] Installed datapack half     -> {dp_target}")
            else:
                rp_target = _copy_to_dest(src_file, rp_dir, safe_name)
                installed.append(rp_target)
                print(f"[COMBO] Installed resourcepack half -> {rp_target}")
                for dp_dir in dp_dirs:
                    dp_target = _copy_to_dest(src_file, dp_dir, safe_name)
                    installed.append(dp_target)
                    print(f"[COMBO] Installed datapack half     -> {dp_target}")
            return "combo", installed

        if kind == "bundle_zips":
            with ZipFile(src_file, "r") as zf:
                for member in zip_info["nested_duals"]:
                    mname = sanitize_filename(Path(member).name)
                    rp_target = safe_join(rp_dir, mname)
                    rp_target.parent.mkdir(parents=True, exist_ok=True)
                    with zf.open(member, "r") as s, open(rp_target, "wb") as d:
                        shutil.copyfileobj(s, d)
                    installed.append(rp_target)
                    print(f"[COMBO] Extracted dual resourcepack -> {rp_target}")
                    for dp_dir in dp_dirs:
                        dp_target = _copy_to_dest(rp_target, dp_dir, mname)
                        installed.append(dp_target)
                        print(f"[COMBO] Extracted dual datapack     -> {dp_target}")

                for member in zip_info["nested_resourcepacks"]:
                    mname = sanitize_filename(Path(member).name)
                    rp_target = safe_join(rp_dir, mname)
                    rp_target.parent.mkdir(parents=True, exist_ok=True)
                    with zf.open(member, "r") as s, open(rp_target, "wb") as d:
                        shutil.copyfileobj(s, d)
                    installed.append(rp_target)
                    print(f"[COMBO] Extracted resourcepack      -> {rp_target}")

                for member in zip_info["nested_datapacks"]:
                    mname = sanitize_filename(Path(member).name)
                    for dp_dir in dp_dirs:
                        dp_target = safe_join(dp_dir, mname)
                        dp_target.parent.mkdir(parents=True, exist_ok=True)
                        with zf.open(member, "r") as s, open(dp_target, "wb") as d:
                            shutil.copyfileobj(s, d)
                        installed.append(dp_target)
                        print(f"[COMBO] Extracted datapack          -> {dp_target}")
            return "combo", installed

        if kind == "bundle_dirs":
            stem = Path(safe_name).stem
            with ZipFile(src_file, "r") as zf:
                for idx, sub_prefix in enumerate(zip_info["resourcepack_dirs"], start=1):
                    sub_name = sanitize_filename(sub_prefix.strip("/").replace("/", "_"))
                    out_name = f"{stem}_{sub_name}.zip" if sub_name else f"{stem}_rp{idx}.zip"
                    rp_target = safe_join(rp_dir, out_name)
                    _repack_zip_prefix(zf, sub_prefix, rp_target)
                    installed.append(rp_target)
                    print(f"[COMBO] Packed resourcepack folder  -> {rp_target}")

                for idx, sub_prefix in enumerate(zip_info["datapack_dirs"], start=1):
                    sub_name = sanitize_filename(sub_prefix.strip("/").replace("/", "_"))
                    out_name = f"{stem}_{sub_name}.zip" if sub_name else f"{stem}_dp{idx}.zip"
                    for dp_dir in dp_dirs:
                        dp_target = safe_join(dp_dir, out_name)
                        _repack_zip_prefix(zf, sub_prefix, dp_target)
                        installed.append(dp_target)
                        print(f"[COMBO] Packed datapack folder      -> {dp_target}")
            return "combo", installed

    # 4. Auto-detect remaining content types if ctype == "auto" or single-half "combo"
    if ctype in ("auto", "combo"):
        if zip_info and zip_info["kind"] == "datapack":
            if ctype == "combo":
                print(
                    f"[COMBO] Note: '{safe_name}' contains only a datapack (data/); "
                    "installing to datapacks/."
                )
            ctype = "datapack"
        elif zip_info and zip_info["kind"] == "resourcepack":
            if ctype == "combo":
                print(
                    f"[COMBO] Note: '{safe_name}' contains only a resourcepack (assets/); "
                    "installing to resourcepacks/."
                )
            ctype = "resourcepack"
        elif zip_info and zip_info["kind"] == "shaderpack":
            ctype = "shaderpack"
        elif lower_name.endswith(".jar"):
            ctype = "plugin" if (is_server and loader in PLUGIN_ONLY_LOADERS) else "mod"
        else:
            ctype = "resourcepack" if lower_name.endswith(".zip") else "mod"

    # 5. Standard single-destination routing
    if ctype == "datapack":
        dp_dirs = resolve_datapack_dirs(instance_dir, is_server, world)
        installed = []
        for dp_dir in dp_dirs:
            target = _copy_to_dest(src_file, dp_dir, safe_name)
            installed.append(target)
            print(f"[INSTALL] datapack -> {target}")
        return "datapack", installed

    folder_map = {
        "mod": "mods",
        "plugin": "plugins",
        "resourcepack": "resourcepacks",
        "shaderpack": "shaderpacks",
    }
    subdir = folder_map.get(ctype, "mods")
    target = _copy_to_dest(src_file, instance_dir / subdir, safe_name)
    print(f"[INSTALL] {ctype} -> {target}")
    return ctype, [target]


# ============================================================
# INSTALLED CONTENT MANIFEST (<instance>/.installed_content.json)
# ============================================================

def _manifest_path(instance_dir: Path) -> Path:
    return instance_dir / ".installed_content.json"


def load_installed_manifest(instance_dir: Path) -> list[dict]:
    """Loads the list of tracked installed content records in instance_dir."""
    path = _manifest_path(instance_dir)
    if not path.is_file():
        return []
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        return data if isinstance(data, list) else []
    except Exception:
        return []


def save_installed_manifest(instance_dir: Path, entries: list[dict]) -> None:
    """Writes tracked installed content records to `<instance_dir>/.installed_content.json`."""
    instance_dir.mkdir(parents=True, exist_ok=True)
    _manifest_path(instance_dir).write_text(
        json.dumps(entries, indent=2),
        encoding="utf-8",
    )


def record_installed_content(
    instance_dir: Path,
    source: str,
    project_id: str,
    title: str,
    content_type: str,
    version: str,
    files: list[Path],
    mc_version: str | None = None,
    loader: str | None = None,
) -> None:
    """Adds or updates an installed content entry in `.installed_content.json`."""
    entries = load_installed_manifest(instance_dir)
    key = f"{source}:{project_id}"
    rel_files: list[str] = []
    base = instance_dir.resolve()
    for f in files:
        try:
            rel_files.append(str(f.resolve().relative_to(base)))
        except ValueError:
            rel_files.append(str(f.resolve()))

    new_record = {
        "key": key,
        "source": source,
        "project_id": project_id,
        "title": title,
        "content_type": content_type,
        "version": version,
        "mc_version": mc_version,
        "loader": loader,
        "files": rel_files,
        "installed_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    }

    entries = [e for e in entries if e.get("key") != key]
    entries.append(new_record)
    save_installed_manifest(instance_dir, entries)


def list_installed_content(instance_dir: Path) -> int:
    """Prints all content items tracked in `<instance_dir>/.installed_content.json`."""
    entries = load_installed_manifest(instance_dir)
    print()
    print("=" * 60)
    print(f" Installed Content in {instance_dir}")
    print("=" * 60)
    if not entries:
        print("  (No content installed via launcher yet.)")
        return 0
    for idx, entry in enumerate(entries, start=1):
        files_str = ", ".join(entry.get("files") or [])
        print(
            f"  {idx:>2}. [{entry.get('content_type', '?')}] {entry.get('title', '?')} "
            f"({entry.get('source', '?')}:{entry.get('project_id', '?')} @ {entry.get('version', '?')})"
        )
        if files_str:
            print(f"      -> {files_str}")
    return 0


def uninstall_content(instance_dir: Path, query: str) -> int:
    """Removes a tracked installed item by key, project_id, or title (case-insensitive)."""
    entries = load_installed_manifest(instance_dir)
    q = query.strip().lower()
    matched = [
        e for e in entries
        if q in (
            str(e.get("key", "")).lower(),
            str(e.get("project_id", "")).lower(),
            str(e.get("title", "")).lower(),
        )
    ]
    if not matched:
        raise RuntimeError(
            f"No tracked content matching '{query}' found in {instance_dir}. "
            "Run --list-installed to see installed items."
        )

    remaining = [e for e in entries if e not in matched]
    for entry in matched:
        for rel in entry.get("files") or []:
            try:
                p = Path(rel)
                target = p if p.is_absolute() else safe_join(instance_dir, rel)
                if target.is_file():
                    target.unlink()
                    print(f"[UNINSTALL] Removed {target}")
            except Exception as exc:
                print(f"[UNINSTALL] Warning removing {rel}: {exc}")
        print(f"[UNINSTALL] Uninstalled {entry.get('title')} ({entry.get('key')}).")

    save_installed_manifest(instance_dir, remaining)
    return 0


# ============================================================
# CONTENT SPEC PARSER (URLS, PREFIXES, LOCAL PATHS, BARE IDS)
# ============================================================

def parse_content_spec(
    raw_spec: str,
    default_source: str = "auto",
    content_type_hint: str = "auto",
) -> dict:
    """
    Parses a user install spec into:
      {"source", "identifier", "version", "hint_type", "cf_section"}

    Accepted formats:
      - modrinth:<slug_or_id>[@<version>]   (alias: mr:)
      - curseforge:<id_or_slug>[@<file_id>] (alias: cf:)
      - hangar:<[owner/]slug>[@<version>]
      - spiget:<resource_id>                (alias: spigot:)
      - github:<owner>/<repo>[@<tag>]       (alias: gh:)
      - url:<https://...>  or bare https://...
      - file:<path>        or existing local file path
      - bare slug/id (uses default_source or infers modrinth/hangar/github)
    """
    spec = strip_quotes(raw_spec)
    if not spec:
        raise ValueError("Empty content install specification.")

    # 1. Explicit prefix (avoid treating Windows drive letters like C:\... as prefix)
    if ":" in spec and not re.match(r"^[A-Za-z]:[\\/]", spec):
        prefix, rest = spec.split(":", 1)
        plower = prefix.lower()
        if plower in ("http", "https"):
            return _parse_url_spec(spec)
        if plower in ("modrinth", "mr"):
            ident, ver = _split_at_version(rest)
            return {"source": "modrinth", "identifier": ident, "version": ver, "hint_type": None, "cf_section": None}
        if plower in ("curseforge", "cf"):
            ident, ver = _split_at_version(rest)
            cf_section = None
            hint = None
            if "/" in ident:
                sec, slug = ident.split("/", 1)
                if sec.lower() in CURSEFORGE_SECTION_TO_TYPE:
                    cf_section = sec.lower()
                    hint = CURSEFORGE_SECTION_TO_TYPE[cf_section]
                    ident = slug
            return {"source": "curseforge", "identifier": ident, "version": ver, "hint_type": hint, "cf_section": cf_section}
        if plower == "hangar":
            ident, ver = _split_at_version(rest)
            return {"source": "hangar", "identifier": ident, "version": ver, "hint_type": "plugin", "cf_section": None}
        if plower in ("spiget", "spigot"):
            ident, ver = _split_at_version(rest)
            return {"source": "spiget", "identifier": ident, "version": ver, "hint_type": "plugin", "cf_section": None}
        if plower in ("github", "gh"):
            ident, ver = _split_at_version(rest)
            return {"source": "github", "identifier": ident, "version": ver, "hint_type": None, "cf_section": None}
        if plower == "url":
            return {"source": "url", "identifier": rest.strip(), "version": None, "hint_type": None, "cf_section": None}
        if plower in ("file", "local"):
            return {"source": "local", "identifier": rest.strip(), "version": None, "hint_type": None, "cf_section": None}

    # 2. Existing local file path
    try:
        candidate = resolve_path(spec)
        if candidate.is_file():
            return {"source": "local", "identifier": str(candidate), "version": None, "hint_type": None, "cf_section": None}
    except OSError:
        pass

    # 3. Bare identifier
    ident, ver = _split_at_version(spec)
    src = default_source.lower() if default_source else "auto"
    if src == "auto":
        if "/" in ident and ident.count("/") == 1:
            src = "hangar" if content_type_hint == "plugin" else "github"
        elif ident.isdigit() and content_type_hint == "plugin":
            src = "spiget"
        else:
            src = "modrinth"

    return {"source": src, "identifier": ident, "version": ver, "hint_type": None, "cf_section": None}


def _split_at_version(value: str) -> tuple[str, str | None]:
    """Splits 'slug@version' into ('slug', 'version') or ('slug', None)."""
    val = value.strip()
    if "@" in val:
        ident, ver = val.rsplit("@", 1)
        if ident and ver:
            return ident.strip(), ver.strip()
    return val, None


def _parse_url_spec(url: str) -> dict:
    """Detects Modrinth, CurseForge, Hangar, SpigotMC, GitHub, or direct download URLs."""
    parsed = urllib.parse.urlparse(url)
    host = parsed.netloc.lower()
    parts = [p for p in parsed.path.split("/") if p]

    # Modrinth project / version page
    if host in ("modrinth.com", "www.modrinth.com") and len(parts) >= 2:
        section = parts[0].lower()
        slug = parts[1]
        ver = parts[3] if (len(parts) >= 4 and parts[2].lower() in ("version", "versions")) else None
        mr_type_map = {
            "mod": "mod",
            "plugin": "plugin",
            "datapack": "datapack",
            "resourcepack": "resourcepack",
            "shader": "shaderpack",
            "modpack": "modpack",
        }
        if section in mr_type_map:
            return {
                "source": "modrinth",
                "identifier": slug,
                "version": ver,
                "hint_type": mr_type_map[section],
                "cf_section": None,
            }

    # CurseForge page
    if "curseforge.com" in host and len(parts) >= 3 and parts[0].lower() == "minecraft":
        section = parts[1].lower()
        slug = parts[2]
        file_id = parts[4] if (len(parts) >= 5 and parts[3].lower() == "files" and parts[4].isdigit()) else None
        return {
            "source": "curseforge",
            "identifier": slug,
            "version": file_id,
            "hint_type": CURSEFORGE_SECTION_TO_TYPE.get(section),
            "cf_section": section,
        }

    # Hangar (PaperMC) page
    if host == "hangar.papermc.io" and len(parts) >= 2:
        ident = f"{parts[0]}/{parts[1]}"
        ver = parts[3] if (len(parts) >= 4 and parts[2].lower() == "versions") else None
        return {
            "source": "hangar",
            "identifier": ident,
            "version": ver,
            "hint_type": "plugin",
            "cf_section": None,
        }

    # SpigotMC resource page
    if "spigotmc.org" in host and len(parts) >= 2 and parts[0].lower() == "resources":
        m = re.search(r"\.(\d+)$", parts[1])
        res_id = m.group(1) if m else (parts[1] if parts[1].isdigit() else None)
        if res_id:
            return {
                "source": "spiget",
                "identifier": res_id,
                "version": None,
                "hint_type": "plugin",
                "cf_section": None,
            }

    # GitHub repository / release tag page (NOT direct /releases/download/ binary URLs)
    if host in ("github.com", "www.github.com") and len(parts) >= 2:
        if not (len(parts) >= 5 and parts[2] == "releases" and parts[3] == "download"):
            tag = None
            if len(parts) >= 5 and parts[2] == "releases" and parts[3] == "tag":
                tag = parts[4]
            return {
                "source": "github",
                "identifier": f"{parts[0]}/{parts[1]}",
                "version": tag,
                "hint_type": None,
                "cf_section": None,
            }

    return {"source": "url", "identifier": url, "version": None, "hint_type": None, "cf_section": None}


# ============================================================
# SOURCE INSTALLERS: MODRINTH, CURSEFORGE, HANGAR, SPIGET, GITHUB, URL, LOCAL
# ============================================================

def _modrinth_loaders_for(content_type: str, loader: str | None, is_server: bool) -> list[str]:
    """Returns candidate Modrinth loader filter tags for the requested content_type and loader."""
    if content_type == "datapack":
        return ["datapack"]
    if content_type == "resourcepack":
        return ["minecraft"]
    if content_type == "shaderpack":
        return ["iris", "optifine", "canvas", "minecraft"]
    if content_type == "combo":
        return ["datapack", "minecraft"]
    if content_type == "plugin":
        if loader == "paper":
            return ["paper", "purpur", "spigot", "bukkit"]
        if loader == "spigot":
            return ["spigot", "bukkit"]
        if loader == "arclight":
            return ["paper", "spigot", "bukkit"]
        return ["paper", "spigot", "bukkit", "purpur", "folia"]
    if content_type in ("mod", "modpack"):
        if loader == "quilt":
            return ["quilt", "fabric"]
        if loader in MOD_LOADERS_SET:
            return [loader]
        if loader == "arclight":
            return ["fabric", "neoforge", "forge"]
    return []


def _infer_modrinth_content_type(
    project: dict,
    version_obj: dict | None,
    requested_type: str,
    is_server: bool,
    loader: str | None,
) -> str:
    """Maps a Modrinth project/version to a canonical content type."""
    if requested_type not in ("auto",):
        return requested_type

    ptype = str(project.get("project_type") or "").lower()
    v_loaders = {str(x).lower() for x in ((version_obj or {}).get("loaders") or project.get("loaders") or [])}

    if ptype == "modpack":
        return "modpack"
    if ptype == "shader":
        return "shaderpack"
    if ptype == "resourcepack":
        return "combo" if "datapack" in v_loaders else "resourcepack"
    if ptype == "datapack":
        return "combo" if "minecraft" in v_loaders else "datapack"
    if ptype == "plugin":
        return "plugin"

    # Modrinth stores datapacks and server plugins under project_type == "mod" as well
    if "datapack" in v_loaders and not (v_loaders & MOD_LOADERS_SET):
        return "combo" if "minecraft" in v_loaders else "datapack"
    if (v_loaders & PLUGIN_ONLY_LOADERS) and (
        not (v_loaders & MOD_LOADERS_SET) or (is_server and loader in PLUGIN_ONLY_LOADERS)
    ):
        return "plugin"
    return "mod"


def install_from_modrinth(
    identifier: str,
    version_spec: str | None,
    instance_dir: Path,
    content_type: str = "auto",
    mc_version: str | None = None,
    loader: str | None = None,
    is_server: bool = False,
    world: str | None = None,
    resolve_deps: bool = True,
    force_reinstall: bool = False,
    mods_cache_dir: Path | None = None,
    cf_api_key: str | None = None,
    _visited: set[str] | None = None,
) -> list[Path]:
    """
    Installs a project (and optional required dependencies) from Modrinth.
    Supports mods, plugins, datapacks, resourcepacks, shaderpacks, modpacks, and combos.
    """
    visited = _visited if _visited is not None else set()
    encoded_id = urllib.parse.quote(identifier, safe="")
    project = get_json(f"{MODRINTH_API_BASE}/project/{encoded_id}")
    proj_id = project["id"]
    proj_slug = project.get("slug") or proj_id
    proj_title = project.get("title") or proj_slug

    if proj_id in visited:
        return []
    visited.add(proj_id)

    # Skip if already tracked and not forcing reinstall
    if not force_reinstall:
        for entry in load_installed_manifest(instance_dir):
            if entry.get("key") == f"modrinth:{proj_id}":
                all_exist = all(
                    (instance_dir / rel).is_file() for rel in (entry.get("files") or [])
                )
                if all_exist and entry.get("files"):
                    print(
                        f"[MODRINTH] Already installed: {proj_title} "
                        f"({entry.get('version')}). Use --force-reinstall to overwrite."
                    )
                    return [instance_dir / rel for rel in entry["files"]]

    # Resolve target version
    chosen_version: dict | None = None
    if version_spec:
        # Try direct version ID lookup first, else match version_number
        try:
            chosen_version = get_json(
                f"{MODRINTH_API_BASE}/version/{urllib.parse.quote(version_spec, safe='')}",
                quiet=True,
            )
        except Exception:
            all_vers = get_json(f"{MODRINTH_API_BASE}/project/{proj_id}/version", quiet=True)
            for v in all_vers:
                if version_spec in (v.get("id"), v.get("version_number"), v.get("name")):
                    chosen_version = v
                    break
        if not chosen_version:
            raise RuntimeError(
                f"Modrinth version '{version_spec}' not found for '{proj_title}'."
            )
    else:
        inferred_for_query = _infer_modrinth_content_type(
            project, None, content_type, is_server, loader
        )
        loader_filter = _modrinth_loaders_for(inferred_for_query, loader, is_server)

        def fetch_versions(use_loaders: bool, use_mc: bool) -> list[dict]:
            params: dict[str, str] = {}
            if use_loaders and loader_filter:
                params["loaders"] = json.dumps(loader_filter)
            if use_mc and mc_version:
                params["game_versions"] = json.dumps([mc_version])
            qs = f"?{urllib.parse.urlencode(params)}" if params else ""
            return get_json(f"{MODRINTH_API_BASE}/project/{proj_id}/version{qs}", quiet=True)

        versions = fetch_versions(use_loaders=True, use_mc=True)

        # Fallback 1: minor MC version match for plugins/resourcepacks/shaderpacks/datapacks
        if not versions and mc_version and inferred_for_query in (
            "plugin", "resourcepack", "shaderpack", "datapack", "combo"
        ):
            unfiltered = fetch_versions(use_loaders=True, use_mc=False)
            versions = [
                v for v in unfiltered
                if _mc_version_matches(v.get("game_versions") or [], mc_version, allow_minor_fallback=True)
            ]

        # Fallback 2: drop loader filter if project uses non-standard loader tags (e.g. shaders/packs)
        if not versions and inferred_for_query in ("resourcepack", "shaderpack", "datapack", "combo"):
            versions = fetch_versions(use_loaders=False, use_mc=True)
            if not versions and mc_version:
                unfiltered = fetch_versions(use_loaders=False, use_mc=False)
                versions = [
                    v for v in unfiltered
                    if _mc_version_matches(v.get("game_versions") or [], mc_version, allow_minor_fallback=True)
                ]

        if not versions:
            avail_mc = sorted(set(project.get("game_versions") or []))[-8:]
            avail_ld = project.get("loaders") or []
            raise RuntimeError(
                f"No compatible Modrinth version found for '{proj_title}' "
                f"(requested MC={mc_version or 'any'}, loader={loader or 'any'}, type={inferred_for_query}).\n"
                f"  Available loaders     : {', '.join(avail_ld) or 'none'}\n"
                f"  Recent MC versions    : {', '.join(avail_mc) or 'none'}"
            )

        # Prefer release > beta > alpha while preserving Modrinth's newest-first ordering
        releases = [v for v in versions if v.get("version_type") == "release"]
        chosen_version = releases[0] if releases else versions[0]

    resolved_type = _infer_modrinth_content_type(
        project, chosen_version, content_type, is_server, loader
    )
    ver_num = chosen_version.get("version_number") or chosen_version.get("id")
    print(f"[MODRINTH] Installing '{proj_title}' ({ver_num}) as {resolved_type}...")

    files = chosen_version.get("files") or []
    if not files:
        raise RuntimeError(f"Modrinth version '{ver_num}' for '{proj_title}' has no downloadable files.")

    # Select files to download:
    # - For combos (or when multiple .zip files exist in a pack version), download all pack files
    # - Otherwise download the primary file (or first file)
    if resolved_type == "combo" and len(files) > 1:
        selected_files = files
    else:
        primary = [f for f in files if f.get("primary")]
        selected_files = primary if primary else [files[0]]

    installed_paths: list[Path] = []
    final_type = resolved_type

    with tempfile.TemporaryDirectory(prefix="mc_mr_dl_") as tmp_str:
        tmp_dir = Path(tmp_str)
        for f_entry in selected_files:
            fname = sanitize_filename(f_entry.get("filename") or f"{proj_slug}.jar")
            dl_url = f_entry["url"]
            hashes = f_entry.get("hashes") or {}
            staged = tmp_dir / fname

            download_mod_cached(
                urls=[dl_url],
                dest=staged,
                hashes=hashes,
                cache_dir=mods_cache_dir,
            )
            placed_type, paths = place_content_file(
                src_file=staged,
                dest_filename=fname,
                content_type=resolved_type if len(selected_files) == 1 else "auto",
                instance_dir=instance_dir,
                is_server=is_server,
                loader=loader,
                world=world,
                cf_api_key=cf_api_key,
                mods_cache_dir=mods_cache_dir,
            )
            if len(selected_files) == 1:
                final_type = placed_type
            installed_paths.extend(paths)

    record_installed_content(
        instance_dir=instance_dir,
        source="modrinth",
        project_id=proj_id,
        title=proj_title,
        content_type=final_type,
        version=str(ver_num),
        files=installed_paths,
        mc_version=mc_version,
        loader=loader,
    )

    # Resolve required dependencies recursively
    if resolve_deps and final_type != "modpack":
        deps = [
            d for d in (chosen_version.get("dependencies") or [])
            if d.get("dependency_type") == "required"
        ]
        for dep in deps:
            dep_pid = dep.get("project_id")
            dep_vid = dep.get("version_id")
            if not dep_pid and dep_vid:
                try:
                    dv = get_json(f"{MODRINTH_API_BASE}/version/{dep_vid}", quiet=True)
                    dep_pid = dv.get("project_id")
                except Exception:
                    continue
            if not dep_pid or dep_pid in visited:
                continue
            print(f"[MODRINTH] Resolving required dependency: {dep_pid}...")
            try:
                dep_paths = install_from_modrinth(
                    identifier=dep_pid,
                    version_spec=dep_vid,
                    instance_dir=instance_dir,
                    content_type="auto",
                    mc_version=mc_version,
                    loader=loader,
                    is_server=is_server,
                    world=world,
                    resolve_deps=True,
                    force_reinstall=force_reinstall,
                    mods_cache_dir=mods_cache_dir,
                    cf_api_key=cf_api_key,
                    _visited=visited,
                )
                installed_paths.extend(dep_paths)
            except Exception as exc:
                print(f"[MODRINTH] Warning: Could not install dependency '{dep_pid}': {exc}")

    return installed_paths


def install_from_curseforge(
    identifier: str,
    file_id_spec: str | None,
    instance_dir: Path,
    content_type: str = "auto",
    cf_section: str | None = None,
    mc_version: str | None = None,
    loader: str | None = None,
    is_server: bool = False,
    world: str | None = None,
    resolve_deps: bool = True,
    force_reinstall: bool = False,
    mods_cache_dir: Path | None = None,
    cf_api_key: str | None = None,
    _visited: set[int] | None = None,
) -> list[Path]:
    """
    Installs content from CurseForge using official v1 API (when --cf-api-key /
    CF_API_KEY is set) or the keyless api.curse.tools/v1/cf proxy, with automatic
    fallback to public CFWidget metadata + ForgeCDN.
    """
    visited = _visited if _visited is not None else set()

    # Path A: CurseForge v1 API (official with key, or keyless api.curse.tools proxy)
    try:
        if identifier.isdigit():
            mod_data = _cf_api_get(f"/mods/{identifier}", cf_api_key=cf_api_key)["data"]
        else:
            qs = urllib.parse.urlencode({"gameId": 432, "slug": identifier})
            results = _cf_api_get(f"/mods/search?{qs}", cf_api_key=cf_api_key).get("data") or []
            if not results:
                raise RuntimeError(f"CurseForge project '{identifier}' not found.")
            mod_data = results[0]

        proj_id = int(mod_data["id"])
        proj_title = mod_data.get("name") or identifier
        if proj_id in visited:
            return []
        visited.add(proj_id)

        resolved_type = (
            content_type
            if content_type != "auto"
            else CURSEFORGE_CLASS_TO_TYPE.get(int(mod_data.get("classId") or 0), "mod")
        )

        chosen_file: dict | None = None
        if file_id_spec and file_id_spec.isdigit():
            chosen_file = _cf_api_get(
                f"/mods/{proj_id}/files/{file_id_spec}",
                cf_api_key=cf_api_key,
            ).get("data")
        else:
            params: dict[str, object] = {"pageSize": 25}
            if mc_version:
                params["gameVersion"] = mc_version
            if resolved_type == "mod" and loader in CURSEFORGE_LOADER_ENUM:
                params["modLoaderType"] = CURSEFORGE_LOADER_ENUM[loader]
            files_resp = _cf_api_get(
                f"/mods/{proj_id}/files?{urllib.parse.urlencode(params)}",
                cf_api_key=cf_api_key,
            ).get("data") or []
            if not files_resp and "modLoaderType" in params:
                params.pop("modLoaderType")
                files_resp = _cf_api_get(
                    f"/mods/{proj_id}/files?{urllib.parse.urlencode(params)}",
                    cf_api_key=cf_api_key,
                ).get("data") or []
            if not files_resp:
                raise RuntimeError(
                    f"No compatible CurseForge files found for '{proj_title}' "
                    f"(MC={mc_version or 'any'}, loader={loader or 'any'})."
                )
            # Prefer Release (1) > Beta (2) > Alpha (3)
            files_resp.sort(key=lambda f: (f.get("releaseType", 9), -int(f.get("id", 0))))
            chosen_file = files_resp[0]

        assert chosen_file is not None
        fid = int(chosen_file["id"])
        fname = sanitize_filename(chosen_file.get("fileName") or f"{proj_id}-{fid}.jar")
        primary_dl = chosen_file.get("downloadUrl")
        dl_urls = ([primary_dl] if primary_dl else []) + _cf_cdn_urls(fid, fname)
        sha1 = next(
            (h.get("value") for h in (chosen_file.get("hashes") or []) if h.get("algo") == 1),
            None,
        )
        hashes = {"sha1": sha1} if sha1 else None

        print(f"[CURSEFORGE] Installing '{proj_title}' ({fname}) as {resolved_type}...")
        with tempfile.TemporaryDirectory(prefix="mc_cf_dl_") as tmp_str:
            staged = Path(tmp_str) / fname
            try:
                download_mod_cached(
                    urls=dl_urls,
                    dest=staged,
                    hashes=hashes,
                    cache_dir=mods_cache_dir,
                )
            except Exception as exc:
                raise RuntimeError(
                    f"Failed to download '{fname}' from CurseForge (author may restrict 3rd-party downloads).\n"
                    f"  Manual URL: https://www.curseforge.com/projects/{proj_id}/files/{fid}"
                ) from exc
            final_type, installed_paths = place_content_file(
                src_file=staged,
                dest_filename=fname,
                content_type=resolved_type,
                instance_dir=instance_dir,
                is_server=is_server,
                loader=loader,
                world=world,
                cf_api_key=cf_api_key,
                mods_cache_dir=mods_cache_dir,
            )

        record_installed_content(
            instance_dir=instance_dir,
            source="curseforge",
            project_id=str(proj_id),
            title=proj_title,
            content_type=final_type,
            version=str(fid),
            files=installed_paths,
            mc_version=mc_version,
            loader=loader,
        )

        # Required dependencies (relationType == 3)
        if resolve_deps and final_type != "modpack":
            for dep in chosen_file.get("dependencies") or []:
                if dep.get("relationType") == 3 and dep.get("modId"):
                    dep_id = int(dep["modId"])
                    if dep_id in visited:
                        continue
                    print(f"[CURSEFORGE] Resolving required dependency: {dep_id}...")
                    try:
                        installed_paths.extend(
                            install_from_curseforge(
                                identifier=str(dep_id),
                                file_id_spec=None,
                                instance_dir=instance_dir,
                                content_type="auto",
                                mc_version=mc_version,
                                loader=loader,
                                is_server=is_server,
                                world=world,
                                resolve_deps=True,
                                force_reinstall=force_reinstall,
                                mods_cache_dir=mods_cache_dir,
                                cf_api_key=cf_api_key,
                                _visited=visited,
                            )
                        )
                    except Exception as exc:
                        print(f"[CURSEFORGE] Warning: Could not install dependency {dep_id}: {exc}")

        return installed_paths
    except Exception as api_exc:
        if cf_api_key or "No compatible CurseForge files" in str(api_exc) or "Manual URL:" in str(api_exc):
            raise
        print(f"[CURSEFORGE] API proxy unavailable ({api_exc}); trying CFWidget fallback...")

    # Path B: Secondary fallback via public CFWidget metadata + ForgeCDN
    if identifier.isdigit():
        widget_url = f"{CFWIDGET_API_BASE}/{identifier}"
    else:
        section = cf_section
        if not section:
            type_to_sec = {
                "mod": "mc-mods",
                "plugin": "bukkit-plugins",
                "resourcepack": "texture-packs",
                "shaderpack": "shaders",
                "datapack": "data-packs",
                "modpack": "modpacks",
            }
            section = type_to_sec.get(content_type, "mc-mods")
        widget_url = f"{CFWIDGET_API_BASE}/minecraft/{section}/{urllib.parse.quote(identifier, safe='')}"

    proj = get_json(widget_url)
    proj_id = int(proj["id"])
    proj_title = proj.get("title") or identifier
    proj_type_str = str(proj.get("type") or "").lower()

    resolved_type = content_type
    if resolved_type == "auto":
        if "modpack" in proj_type_str:
            resolved_type = "modpack"
        elif "resource" in proj_type_str or "texture" in proj_type_str:
            resolved_type = "resourcepack"
        elif "shader" in proj_type_str:
            resolved_type = "shaderpack"
        elif "data" in proj_type_str:
            resolved_type = "datapack"
        elif "plugin" in proj_type_str or "bukkit" in proj_type_str:
            resolved_type = "plugin"
        else:
            resolved_type = "mod"

    files = proj.get("files") or []
    if not files:
        raise RuntimeError(
            f"No files returned by CFWidget for CurseForge project '{proj_title}'. "
            "Pass --cf-api-key (or set CF_API_KEY) for direct CurseForge API access."
        )

    chosen: dict | None = None
    if file_id_spec and file_id_spec.isdigit():
        chosen = next((f for f in files if str(f.get("id")) == file_id_spec), None)
        if not chosen:
            raise RuntimeError(f"CurseForge file ID {file_id_spec} not found in '{proj_title}'.")
    else:
        candidates = list(files)
        if mc_version:
            mc_matched = [
                f for f in candidates
                if _mc_version_matches(f.get("versions") or [], mc_version, allow_minor_fallback=(resolved_type != "mod"))
            ]
            if mc_matched:
                candidates = mc_matched
        if resolved_type == "mod" and loader in MOD_LOADERS_SET:
            ld_matched = [
                f for f in candidates
                if any(str(v).lower() == loader for v in (f.get("versions") or []))
            ]
            if ld_matched:
                candidates = ld_matched
        candidates.sort(key=lambda f: int(f.get("id", 0)), reverse=True)
        chosen = candidates[0]

    fid = int(chosen["id"])
    fname = sanitize_filename(chosen.get("name") or f"{proj_id}-{fid}.jar")
    dl_urls = _cf_cdn_urls(fid, fname)
    print(f"[CURSEFORGE] Installing '{proj_title}' ({fname}) via CDN as {resolved_type}...")

    with tempfile.TemporaryDirectory(prefix="mc_cf_dl_") as tmp_str:
        staged = Path(tmp_str) / fname
        try:
            download_mod_cached(urls=dl_urls, dest=staged, cache_dir=mods_cache_dir)
        except Exception as exc:
            raise RuntimeError(
                f"Failed to download '{fname}' from CurseForge CDN (author may restrict 3rd-party downloads).\n"
                f"  Manual URL: https://www.curseforge.com/projects/{proj_id}/files/{fid}"
            ) from exc
        final_type, installed_paths = place_content_file(
            src_file=staged,
            dest_filename=fname,
            content_type=resolved_type,
            instance_dir=instance_dir,
            is_server=is_server,
            loader=loader,
            world=world,
            cf_api_key=cf_api_key,
            mods_cache_dir=mods_cache_dir,
        )

    record_installed_content(
        instance_dir=instance_dir,
        source="curseforge",
        project_id=str(proj_id),
        title=proj_title,
        content_type=final_type,
        version=str(fid),
        files=installed_paths,
        mc_version=mc_version,
        loader=loader,
    )
    return installed_paths


def install_from_hangar(
    identifier: str,
    version_spec: str | None,
    instance_dir: Path,
    mc_version: str | None = None,
    loader: str | None = None,
    is_server: bool = True,
    resolve_deps: bool = True,
    force_reinstall: bool = False,
    mods_cache_dir: Path | None = None,
    _visited: set[str] | None = None,
) -> list[Path]:
    """Installs a Paper/Velocity/Waterfall server plugin from PaperMC Hangar API v1."""
    visited = _visited if _visited is not None else set()
    slug = identifier.strip().strip("/")
    if "/" in slug:
        slug = slug.split("/")[-1]
    slug_key = slug.lower()
    if slug_key in visited:
        return []
    visited.add(slug_key)

    proj = get_json(f"{HANGAR_API_BASE}/projects/{urllib.parse.quote(slug, safe='')}")
    proj_name = proj.get("name") or slug
    proj_slug = (proj.get("namespace") or {}).get("slug") or slug

    # Determine Hangar platform
    platform_key = "PAPER"
    if loader in ("velocity", "waterfall"):
        platform_key = loader.upper()

    if version_spec:
        chosen = get_json(
            f"{HANGAR_API_BASE}/projects/{urllib.parse.quote(proj_slug, safe='')}"
            f"/versions/{urllib.parse.quote(version_spec, safe='')}"
        )
    else:
        qs = urllib.parse.urlencode({"platform": platform_key, "limit": 25})
        ver_resp = get_json(
            f"{HANGAR_API_BASE}/projects/{urllib.parse.quote(proj_slug, safe='')}/versions?{qs}"
        )
        results = ver_resp.get("result") or []
        if not results:
            raise RuntimeError(f"No Hangar versions found for '{proj_name}' on {platform_key}.")

        chosen = None
        if mc_version:
            for v in results:
                pdeps = (v.get("platformDependencies") or {}).get(platform_key) or []
                if _mc_version_matches(pdeps, mc_version, allow_minor_fallback=True):
                    chosen = v
                    break
        if chosen is None:
            chosen = results[0]

    ver_name = chosen.get("name") or "latest"
    dl_map = chosen.get("downloads") or {}
    dl_entry = dl_map.get(platform_key) or next(iter(dl_map.values()), None)
    if not dl_entry:
        raise RuntimeError(f"Hangar version '{ver_name}' of '{proj_name}' has no download entry.")

    dl_url = dl_entry.get("downloadUrl") or dl_entry.get("externalUrl")
    if not dl_url:
        raise RuntimeError(f"Hangar version '{ver_name}' of '{proj_name}' has no download URL.")

    file_info = dl_entry.get("fileInfo") or {}
    fname = sanitize_filename(
        file_info.get("name") or Path(urllib.parse.urlparse(dl_url).path).name or f"{proj_slug}-{ver_name}.jar"
    )
    sha256 = file_info.get("sha256Hash")
    hashes = {"sha256": sha256} if sha256 else None

    print(f"[HANGAR] Installing plugin '{proj_name}' ({ver_name})...")
    with tempfile.TemporaryDirectory(prefix="mc_hangar_dl_") as tmp_str:
        staged = Path(tmp_str) / fname
        download_mod_cached(urls=[dl_url], dest=staged, hashes=hashes, cache_dir=mods_cache_dir)
        _, installed_paths = place_content_file(
            src_file=staged,
            dest_filename=fname,
            content_type="plugin",
            instance_dir=instance_dir,
            is_server=True,
            loader=loader,
            mods_cache_dir=mods_cache_dir,
        )

    record_installed_content(
        instance_dir=instance_dir,
        source="hangar",
        project_id=proj_slug,
        title=proj_name,
        content_type="plugin",
        version=ver_name,
        files=installed_paths,
        mc_version=mc_version,
        loader=loader,
    )

    if resolve_deps:
        pdeps = (chosen.get("pluginDependencies") or {}).get(platform_key) or []
        for dep in pdeps:
            if not dep.get("required"):
                continue
            dep_slug = dep.get("name")
            if not dep_slug or dep_slug.lower() in visited or dep.get("externalUrl"):
                continue
            print(f"[HANGAR] Resolving required plugin dependency: {dep_slug}...")
            try:
                installed_paths.extend(
                    install_from_hangar(
                        identifier=dep_slug,
                        version_spec=None,
                        instance_dir=instance_dir,
                        mc_version=mc_version,
                        loader=loader,
                        is_server=is_server,
                        resolve_deps=True,
                        force_reinstall=force_reinstall,
                        mods_cache_dir=mods_cache_dir,
                        _visited=visited,
                    )
                )
            except Exception as exc:
                print(f"[HANGAR] Warning: Could not install dependency '{dep_slug}': {exc}")

    return installed_paths


def install_from_spiget(
    resource_id: str,
    instance_dir: Path,
    mc_version: str | None = None,
    loader: str | None = None,
    mods_cache_dir: Path | None = None,
) -> list[Path]:
    """Installs a SpigotMC server plugin by resource ID via the public Spiget API."""
    rid = resource_id.strip()
    if not rid.isdigit():
        raise RuntimeError(
            f"Spiget requires a numeric SpigotMC resource ID (got '{rid}'). "
            "Example: spiget:9089 or https://www.spigotmc.org/resources/essentialsx.9089/"
        )

    meta = get_json(f"{SPIGET_API_BASE}/resources/{rid}")
    title = meta.get("name") or f"spigot-{rid}"
    if meta.get("premium"):
        raise RuntimeError(
            f"SpigotMC resource '{title}' (#{rid}) is a paid/premium plugin and cannot be downloaded automatically."
        )

    file_meta = meta.get("file") or {}
    file_type = str(file_meta.get("type") or ".jar")
    ext = file_type if file_type.startswith(".") else ".jar"
    ver_id = str((meta.get("version") or {}).get("id") or "latest")
    fname = sanitize_filename(f"{title}-{ver_id}{ext}")

    dl_url = f"{SPIGET_API_BASE}/resources/{rid}/download"
    if file_type == "external":
        ext_url = file_meta.get("externalUrl")
        if ext_url and is_url(ext_url):
            # If external URL points to GitHub/Modrinth/Hangar, route through its handler
            sub_spec = _parse_url_spec(ext_url)
            if sub_spec["source"] in ("github", "modrinth", "hangar"):
                print(f"[SPIGET] Resource '{title}' is hosted externally -> {ext_url}")
                return install_content_spec(
                    raw_spec=ext_url,
                    instance_dir=instance_dir,
                    content_type="plugin",
                    mc_version=mc_version,
                    loader=loader,
                    is_server=True,
                    mods_cache_dir=mods_cache_dir,
                )

    print(f"[SPIGET] Installing plugin '{title}' (#{rid})...")
    with tempfile.TemporaryDirectory(prefix="mc_spiget_dl_") as tmp_str:
        staged = Path(tmp_str) / fname
        try:
            download_mod_cached(urls=[dl_url], dest=staged, cache_dir=mods_cache_dir)
        except Exception as exc:
            raise RuntimeError(
                f"Spiget could not download '{title}' (#{rid}): {exc}\n"
                f"  Download manually from: https://www.spigotmc.org/resources/{rid}/"
            ) from exc

        # Guard against Cloudflare HTML challenge pages masquerading as .jar files
        if ext in (".jar", ".zip") and not is_zip_or_jar_file(staged):
            cache_bad = url_to_mod_cache_path(dl_url, dest=staged, cache_dir=mods_cache_dir)
            cache_bad.unlink(missing_ok=True)
            raise RuntimeError(
                f"Downloaded file for '{title}' (#{rid}) is not a valid JAR/ZIP "
                "(SpigotMC/Cloudflare may have blocked direct proxy download).\n"
                f"  Download manually from: https://www.spigotmc.org/resources/{rid}/"
            )

        _, installed_paths = place_content_file(
            src_file=staged,
            dest_filename=fname,
            content_type="plugin",
            instance_dir=instance_dir,
            is_server=True,
            loader=loader,
            mods_cache_dir=mods_cache_dir,
        )

    record_installed_content(
        instance_dir=instance_dir,
        source="spiget",
        project_id=rid,
        title=title,
        content_type="plugin",
        version=ver_id,
        files=installed_paths,
        mc_version=mc_version,
        loader=loader,
    )
    return installed_paths


def install_from_github(
    repo_slug: str,
    tag_spec: str | None,
    instance_dir: Path,
    content_type: str = "auto",
    mc_version: str | None = None,
    loader: str | None = None,
    is_server: bool = False,
    world: str | None = None,
    mods_cache_dir: Path | None = None,
    cf_api_key: str | None = None,
) -> list[Path]:
    """Installs a mod, plugin, pack, or modpack asset from a GitHub repository's Releases."""
    slug = repo_slug.strip().strip("/")
    if slug.count("/") != 1:
        raise RuntimeError(f"GitHub spec must be 'owner/repo' (got '{slug}').")

    if tag_spec:
        rel = get_json(
            f"{GITHUB_API_BASE}/repos/{slug}/releases/tags/{urllib.parse.quote(tag_spec, safe='')}"
        )
        releases = [rel]
    else:
        releases = get_json(f"{GITHUB_API_BASE}/repos/{slug}/releases?per_page=20")
        if not isinstance(releases, list) or not releases:
            raise RuntimeError(f"No GitHub releases found for '{slug}'.")

    mc_pat = re.compile(rf"(?<![0-9.]){re.escape(mc_version)}(?![0-9.])") if mc_version else None
    wanted_exts = {
        "mod": (".jar",),
        "plugin": (".jar",),
        "resourcepack": (".zip",),
        "shaderpack": (".zip",),
        "datapack": (".zip",),
        "combo": (".zip",),
        "modpack": (".mrpack", ".zip"),
        "auto": (".mrpack", ".jar", ".zip"),
    }.get(content_type, (".mrpack", ".jar", ".zip"))

    scored: list[tuple[int, str, dict]] = []
    for rel in releases:
        tag = str(rel.get("tag_name") or "")
        rtext = f"{rel.get('name') or ''}\n{tag}\n{rel.get('body') or ''}"
        is_pre = bool(rel.get("prerelease"))
        for asset in rel.get("assets") or []:
            aname = str(asset.get("name") or "")
            alower = aname.lower()
            if not any(alower.endswith(ext) for ext in wanted_exts):
                continue
            if any(bad in alower for bad in ("-sources", "-javadoc", "-dev.", "-dev-", "-slim", ".asc", ".sha")):
                continue
            score = 0
            if not is_pre:
                score += 10
            if mc_pat and mc_pat.search(aname):
                score += 50
            elif mc_pat and mc_pat.search(rtext):
                score += 20
            if loader and loader.lower() in alower:
                score += 30
            if content_type == "modpack" and alower.endswith(".mrpack"):
                score += 40
            scored.append((score, tag, asset))

    if not scored:
        raise RuntimeError(
            f"No matching downloadable assets ({', '.join(wanted_exts)}) found in GitHub releases of '{slug}'."
        )

    scored.sort(key=lambda item: item[0], reverse=True)
    _, chosen_tag, chosen_asset = scored[0]
    fname = sanitize_filename(chosen_asset["name"])
    dl_url = chosen_asset["browser_download_url"]

    print(f"[GITHUB] Installing '{slug}' ({chosen_tag} -> {fname})...")
    with tempfile.TemporaryDirectory(prefix="mc_gh_dl_") as tmp_str:
        staged = Path(tmp_str) / fname
        download_mod_cached(urls=[dl_url], dest=staged, cache_dir=mods_cache_dir)
        final_type, installed_paths = place_content_file(
            src_file=staged,
            dest_filename=fname,
            content_type=content_type,
            instance_dir=instance_dir,
            is_server=is_server,
            loader=loader,
            world=world,
            cf_api_key=cf_api_key,
            mods_cache_dir=mods_cache_dir,
        )

    record_installed_content(
        instance_dir=instance_dir,
        source="github",
        project_id=slug,
        title=slug,
        content_type=final_type,
        version=chosen_tag,
        files=installed_paths,
        mc_version=mc_version,
        loader=loader,
    )
    return installed_paths


def install_from_direct_url(
    url: str,
    instance_dir: Path,
    content_type: str = "auto",
    mc_version: str | None = None,
    loader: str | None = None,
    is_server: bool = False,
    world: str | None = None,
    mods_cache_dir: Path | None = None,
    cf_api_key: str | None = None,
) -> list[Path]:
    """Downloads a direct http(s) URL via ~/.mcmodscache and installs it."""
    parsed = urllib.parse.urlparse(url)
    guessed_name = Path(urllib.parse.unquote(parsed.path)).name
    if not guessed_name or "." not in guessed_name:
        ext = ".zip" if content_type in ("resourcepack", "shaderpack", "datapack", "combo") else ".jar"
        guessed_name = f"download_{hashlib.sha256(url.encode('utf-8')).hexdigest()[:10]}{ext}"
    fname = sanitize_filename(guessed_name)

    print(f"[URL] Installing {url}...")
    with tempfile.TemporaryDirectory(prefix="mc_url_dl_") as tmp_str:
        staged = Path(tmp_str) / fname
        download_mod_cached(urls=[url], dest=staged, cache_dir=mods_cache_dir)
        final_type, installed_paths = place_content_file(
            src_file=staged,
            dest_filename=fname,
            content_type=content_type,
            instance_dir=instance_dir,
            is_server=is_server,
            loader=loader,
            world=world,
            cf_api_key=cf_api_key,
            mods_cache_dir=mods_cache_dir,
        )

    record_installed_content(
        instance_dir=instance_dir,
        source="url",
        project_id=hashlib.sha256(url.encode("utf-8")).hexdigest()[:12],
        title=fname,
        content_type=final_type,
        version="direct",
        files=installed_paths,
        mc_version=mc_version,
        loader=loader,
    )
    return installed_paths


def install_from_local_file(
    file_path_str: str,
    instance_dir: Path,
    content_type: str = "auto",
    mc_version: str | None = None,
    loader: str | None = None,
    is_server: bool = False,
    world: str | None = None,
    mods_cache_dir: Path | None = None,
    cf_api_key: str | None = None,
) -> list[Path]:
    """Installs a local .jar, .zip, or .mrpack file into instance_dir."""
    src = resolve_path(file_path_str)
    if not src.is_file():
        raise FileNotFoundError(f"Local content file not found: {src}")

    final_type, installed_paths = place_content_file(
        src_file=src,
        dest_filename=src.name,
        content_type=content_type,
        instance_dir=instance_dir,
        is_server=is_server,
        loader=loader,
        world=world,
        cf_api_key=cf_api_key,
        mods_cache_dir=mods_cache_dir,
    )
    record_installed_content(
        instance_dir=instance_dir,
        source="local",
        project_id=src.stem,
        title=src.name,
        content_type=final_type,
        version="local",
        files=installed_paths,
        mc_version=mc_version,
        loader=loader,
    )
    return installed_paths


def install_content_spec(
    raw_spec: str,
    instance_dir: Path,
    content_type: str = "auto",
    default_source: str = "auto",
    mc_version: str | None = None,
    loader: str | None = None,
    is_server: bool = False,
    world: str | None = None,
    resolve_deps: bool = True,
    force_reinstall: bool = False,
    mods_cache_dir: Path | None = None,
    cf_api_key: str | None = None,
) -> list[Path]:
    """
    Unified entrypoint for installing any Minecraft content item from any supported source:
    Modrinth, CurseForge, Hangar, Spiget, GitHub Releases, direct URL, or local file.
    """
    norm_type = normalize_content_type(content_type)
    parsed = parse_content_spec(
        raw_spec,
        default_source=default_source,
        content_type_hint=norm_type,
    )
    source = parsed["source"]
    ident = parsed["identifier"]
    ver = parsed["version"]
    effective_type = norm_type if norm_type != "auto" else (parsed["hint_type"] or "auto")

    if source == "modrinth":
        return install_from_modrinth(
            identifier=ident,
            version_spec=ver,
            instance_dir=instance_dir,
            content_type=effective_type,
            mc_version=mc_version,
            loader=loader,
            is_server=is_server,
            world=world,
            resolve_deps=resolve_deps,
            force_reinstall=force_reinstall,
            mods_cache_dir=mods_cache_dir,
            cf_api_key=cf_api_key,
        )
    if source == "curseforge":
        return install_from_curseforge(
            identifier=ident,
            file_id_spec=ver,
            instance_dir=instance_dir,
            content_type=effective_type,
            cf_section=parsed.get("cf_section"),
            mc_version=mc_version,
            loader=loader,
            is_server=is_server,
            world=world,
            resolve_deps=resolve_deps,
            force_reinstall=force_reinstall,
            mods_cache_dir=mods_cache_dir,
            cf_api_key=cf_api_key,
        )
    if source == "hangar":
        return install_from_hangar(
            identifier=ident,
            version_spec=ver,
            instance_dir=instance_dir,
            mc_version=mc_version,
            loader=loader,
            is_server=True,
            resolve_deps=resolve_deps,
            force_reinstall=force_reinstall,
            mods_cache_dir=mods_cache_dir,
        )
    if source == "spiget":
        return install_from_spiget(
            resource_id=ident,
            instance_dir=instance_dir,
            mc_version=mc_version,
            loader=loader,
            mods_cache_dir=mods_cache_dir,
        )
    if source == "github":
        return install_from_github(
            repo_slug=ident,
            tag_spec=ver,
            instance_dir=instance_dir,
            content_type=effective_type,
            mc_version=mc_version,
            loader=loader,
            is_server=is_server,
            world=world,
            mods_cache_dir=mods_cache_dir,
            cf_api_key=cf_api_key,
        )
    if source == "url":
        return install_from_direct_url(
            url=ident,
            instance_dir=instance_dir,
            content_type=effective_type,
            mc_version=mc_version,
            loader=loader,
            is_server=is_server,
            world=world,
            mods_cache_dir=mods_cache_dir,
            cf_api_key=cf_api_key,
        )
    if source == "local":
        return install_from_local_file(
            file_path_str=ident,
            instance_dir=instance_dir,
            content_type=effective_type,
            mc_version=mc_version,
            loader=loader,
            is_server=is_server,
            world=world,
            mods_cache_dir=mods_cache_dir,
            cf_api_key=cf_api_key,
        )

    raise RuntimeError(f"Unsupported install source: '{source}'.")


# ============================================================
# MULTI-SOURCE CONTENT SEARCH, FILTERING, SORTING & INSPECTION (STEP 4)
# ============================================================

def parse_iso_timestamp(value: str | int | float | None) -> float:
    """
    Parses an ISO-8601 date string or Unix timestamp into a UTC float timestamp.
    Compatible with Python 3.8+ (handles trailing 'Z' and millisecond precision).
    """
    if value is None:
        return 0.0
    if isinstance(value, (int, float)):
        ts = float(value)
        # Convert millisecond timestamps (e.g., 1700000000000) to seconds
        return ts / 1000.0 if ts > 1e11 else ts

    text = str(value).strip()
    if not text:
        return 0.0
    if text.isdigit():
        return parse_iso_timestamp(int(text))

    try:
        normalized = text[:-1] + "+00:00" if text.endswith("Z") else text
        # Normalize fractional seconds to 6 digits max for Python 3.8-3.10 compatibility
        normalized = re.sub(
            r"(\.\d{6})\d+",
            r"\1",
            normalized,
        )
        dt = datetime.datetime.fromisoformat(normalized)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=datetime.timezone.utc)
        return dt.timestamp()
    except Exception:
        pass

    for fmt in ("%Y-%m-%dT%H:%M:%S", "%Y-%m-%d"):
        try:
            dt = datetime.datetime.strptime(text[:19], fmt).replace(
                tzinfo=datetime.timezone.utc
            )
            return dt.timestamp()
        except Exception:
            continue
    return 0.0


def format_timestamp_date(ts: float) -> str:
    """Formats a Unix timestamp as YYYY-MM-DD, or '-' if unavailable."""
    if not ts or ts <= 0:
        return "-"
    try:
        return datetime.datetime.fromtimestamp(
            ts, tz=datetime.timezone.utc
        ).strftime("%Y-%m-%d")
    except Exception:
        return "-"


def format_compact_count(num: int | float | None) -> str:
    """Formats large counts compactly (e.g., 12500 -> '12.5K', 4200000 -> '4.2M')."""
    n = int(num or 0)
    if n >= 1_000_000_000:
        return f"{n / 1_000_000_000:.1f}B"
    if n >= 1_000_000:
        return f"{n / 1_000_000:.1f}M"
    if n >= 1_000:
        return f"{n / 1_000:.1f}K"
    return str(n)


def _truncate_text(text: str, width: int) -> str:
    """Collapses whitespace and truncates text cleanly to display width with '...'."""
    cleaned = " ".join(str(text or "").split())
    return _fit_display(cleaned, width, pad=False)


def _char_display_width(ch: str) -> int:
    """Returns terminal column width of a single Unicode character (0, 1, or 2)."""
    if not ch or ch in ("\r", "\n"):
        return 0
    if unicodedata.combining(ch):
        return 0
    cat = unicodedata.category(ch)
    if cat in ("Cc", "Cf", "Mn", "Me"):
        return 0
    if unicodedata.east_asian_width(ch) in ("W", "F"):
        return 2
    return 1


def _display_width(text: str) -> int:
    """Calculates visual terminal column width accounting for wide CJK/emoji chars."""
    return sum(_char_display_width(ch) for ch in str(text or ""))


def _fit_display(text: str, width: int, pad: bool = False) -> str:
    """
    Fits text to at most `width` terminal columns while preserving internal spaces,
    stripping control chars, and accurately handling double-width characters (e.g. CJK).
    """
    if width <= 0:
        return ""
    raw = str(text or "").replace("\r", "").replace("\n", " ").replace("\t", "    ")
    s = "".join(ch for ch in raw if unicodedata.category(ch) != "Cc")
    cur_w = _display_width(s)
    if cur_w <= width:
        if pad:
            return s + (" " * (width - cur_w))
        return s

    if width <= 3:
        out: list[str] = []
        used = 0
        for ch in s:
            cw = _char_display_width(ch)
            if used + cw > width:
                break
            out.append(ch)
            used += cw
        res = "".join(out)
        return res + (" " * max(0, width - used)) if pad else res

    limit = width - 3
    out = []
    used = 0
    for ch in s:
        cw = _char_display_width(ch)
        if used + cw > limit:
            break
        out.append(ch)
        used += cw
    res = "".join(out).rstrip() + "..."
    if pad:
        rem = width - _display_width(res)
        if rem > 0:
            res += " " * rem
    return res


def _pad_cell(
    text: str,
    width: int,
    align: str = "left",
    collapse_ws: bool = True,
) -> str:
    """Formats a table cell to exact display column width with left or right alignment."""
    raw = " ".join(str(text or "").split()) if collapse_ws else str(text or "")
    fitted = _fit_display(raw, width, pad=False)
    rem = max(0, width - _display_width(fitted))
    if align == "right":
        return (" " * rem) + fitted
    return fitted + (" " * rem)


def _markdown_to_lines(md_text: str, width: int) -> list[str]:
    """Converts Markdown/HTML project descriptions or changelogs into wrapped plain lines."""
    width = max(20, int(width))
    if not md_text or not str(md_text).strip():
        return ["(No description or changelog provided.)"]

    text = str(md_text).replace("\r\n", "\n").replace("\r", "\n")
    # Convert line breaks & strip inline HTML tags (badges, images, wrappers)
    text = re.sub(r"<br\s*/?>", "\n", text, flags=re.I)
    text = re.sub(r"</(p|div|li|h[1-6]|tr)>", "\n", text, flags=re.I)
    text = re.sub(r"<[^>]+>", "", text)
    # Strip markdown images ![alt](url) and simplify links [label](url) -> label
    text = re.sub(r"!\[([^\]]*)\]\([^)]+\)", "", text)
    text = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", text)
    # Remove bold/italic/code markers lightly
    text = re.sub(r"(\*\*|__|`)", "", text)

    lines: list[str] = []
    for raw_line in text.splitlines():
        stripped = raw_line.strip()
        if not stripped:
            if lines and lines[-1] != "":
                lines.append("")
            continue
        if stripped.startswith("#"):
            heading = stripped.lstrip("#").strip()
            if heading:
                if lines and lines[-1] != "":
                    lines.append("")
                lines.append(f"=== {heading} ===")
            continue
        bullet_prefix = ""
        body_part = stripped
        if stripped.startswith(("- ", "* ", "+ ")):
            bullet_prefix = "  - "
            body_part = stripped[2:].strip()
        wrapped = textwrap.wrap(
            body_part,
            width=max(12, width - len(bullet_prefix)),
            replace_whitespace=True,
        )
        if not wrapped:
            continue
        for idx, wline in enumerate(wrapped):
            prefix = bullet_prefix if idx == 0 else (" " * len(bullet_prefix))
            lines.append(prefix + wline)

    return lines or ["(No description or changelog provided.)"]


def resolve_search_sources(
    sources_spec: str | list[str] | None,
    content_type: str = "auto",
    loader: str | None = None,
    is_server: bool = False,
    cf_api_key: str | None = None,
) -> list[str]:
    """
    Expands 'auto', 'all', or comma-separated source lists into an ordered list of
    concrete search providers: ['modrinth', 'curseforge', 'hangar', 'spiget', 'github'].
    """
    raw_tokens: list[str] = []
    if isinstance(sources_spec, list):
        for item in sources_spec:
            raw_tokens.extend(t.strip().lower() for t in str(item).split(",") if t.strip())
    elif isinstance(sources_spec, str) and sources_spec.strip():
        raw_tokens.extend(t.strip().lower() for t in sources_spec.split(",") if t.strip())

    if not raw_tokens:
        raw_tokens = ["auto"]

    valid_concrete = ("modrinth", "curseforge", "hangar", "spiget", "github")
    aliases = {"mr": "modrinth", "cf": "curseforge", "spigot": "spiget", "gh": "github"}

    resolved: list[str] = []
    for tok in raw_tokens:
        tok = aliases.get(tok, tok)
        if tok == "auto":
            if content_type == "plugin" or (is_server and loader in PLUGIN_ONLY_LOADERS):
                auto_list = ["modrinth", "hangar", "spiget"]
            else:
                auto_list = ["modrinth"]
            if cf_api_key:
                auto_list.append("curseforge")
            for s in auto_list:
                if s not in resolved:
                    resolved.append(s)
        elif tok == "all":
            if content_type == "plugin":
                all_list = ["modrinth", "curseforge", "hangar", "spiget", "github"]
            elif content_type in ("mod", "modpack", "resourcepack", "shaderpack", "datapack", "combo"):
                all_list = ["modrinth", "curseforge", "github"]
            else:
                all_list = ["modrinth", "curseforge", "hangar", "spiget", "github"]
            for s in all_list:
                if s not in resolved:
                    resolved.append(s)
        elif tok in valid_concrete:
            if tok not in resolved:
                resolved.append(tok)
        else:
            raise RuntimeError(
                f"Unknown search source '{tok}'. "
                f"Choose from: {', '.join(SEARCH_SOURCES)} (comma-separated allowed)."
            )

    return resolved


_MODRINTH_ORG_CACHE: dict[str, str] = {}


def _resolve_modrinth_org_name(
    project_id: str | None = None,
    org_id: str | None = None,
) -> str:
    """
    Resolves the Modrinth organization display name (matching what the Modrinth App
    displays as the project maker) with in-memory caching.
    """
    cache_key = org_id or (f"proj:{project_id}" if project_id else "")
    if cache_key and cache_key in _MODRINTH_ORG_CACHE:
        return _MODRINTH_ORG_CACHE[cache_key]

    name = ""
    if org_id:
        try:
            org_data = get_json(
                f"https://api.modrinth.com/v3/organization/{urllib.parse.quote(org_id, safe='')}",
                quiet=True,
            )
            if isinstance(org_data, dict) and org_data.get("name"):
                name = str(org_data["name"]).strip()
        except Exception:
            pass

    if not name and project_id:
        try:
            qs = urllib.parse.urlencode({
                "facets": json.dumps([[f"project_id:{project_id}"]]),
                "limit": 1,
            })
            sdata = get_json(f"{MODRINTH_API_BASE}/search?{qs}", quiet=True)
            hits = sdata.get("hits") or []
            if hits and hits[0].get("organization"):
                name = str(hits[0]["organization"]).strip()
        except Exception:
            pass

    if cache_key and name:
        _MODRINTH_ORG_CACHE[cache_key] = name
    return name


def _search_modrinth(
    query: str,
    content_type: str = "auto",
    mc_version: str | None = None,
    loader: str | None = None,
    categories: list[str] | None = None,
    side_filter: str = "any",
    open_source: bool = False,
    license_filter: str | None = None,
    sort_by: str = "relevance",
    limit: int = 15,
    page: int = 1,
    is_server: bool = False,
) -> list[dict]:
    """Queries Modrinth /v2/search with facets, sorting, and pagination."""
    facets: list[list[str]] = []

    # Project type & loader facets
    if content_type == "mod":
        facets.append(["project_type:mod"])
        if loader and loader in MOD_LOADERS_SET:
            facets.append([f"categories:{loader}"])
        elif loader == "arclight":
            facets.append(["categories:fabric", "categories:neoforge", "categories:forge"])
    elif content_type == "modpack":
        facets.append(["project_type:modpack"])
        if loader and loader in MOD_LOADERS_SET:
            facets.append([f"categories:{loader}"])
    elif content_type == "resourcepack":
        facets.append(["project_type:resourcepack"])
    elif content_type == "shaderpack":
        facets.append(["project_type:shader"])
    elif content_type == "datapack":
        facets.append(["categories:datapack"])
    elif content_type == "combo":
        # Combos on Modrinth are typically datapacks paired with resourcepacks
        facets.append(["categories:datapack", "project_type:resourcepack"])
    elif content_type == "plugin":
        if loader in PLUGIN_ONLY_LOADERS:
            facets.append([f"categories:{loader}"])
        else:
            facets.append([
                "categories:paper",
                "categories:spigot",
                "categories:bukkit",
                "categories:purpur",
                "categories:folia",
            ])
    else:
        # content_type == "auto": scope to mods/plugins when a specific loader is active
        # so modpacks are not mixed into mod search results (user can still pick type=modpack)
        if is_server and loader in PLUGIN_ONLY_LOADERS:
            facets.append(["project_type:mod"])
            facets.append([f"categories:{loader}"])
        elif loader == "arclight":
            facets.append(["project_type:mod"])
            facets.append([
                "categories:fabric",
                "categories:neoforge",
                "categories:forge",
                "categories:paper",
                "categories:spigot",
            ])
        elif loader == "quilt":
            facets.append(["project_type:mod"])
            facets.append(["categories:quilt", "categories:fabric"])
        elif loader in MOD_LOADERS_SET:
            facets.append(["project_type:mod"])
            facets.append([f"categories:{loader}"])
        elif loader and loader not in ("vanilla", "custom"):
            facets.append([f"categories:{loader}"])

    if mc_version:
        facets.append([f"versions:{mc_version}"])

    for cat in categories or []:
        c = cat.strip().lower()
        if c:
            facets.append([f"categories:{c}"])

    if side_filter == "client":
        facets.append(["client_side:required", "client_side:optional"])
    elif side_filter == "server":
        facets.append(["server_side:required", "server_side:optional"])
    elif side_filter == "both":
        facets.append(["client_side:required", "client_side:optional"])
        facets.append(["server_side:required", "server_side:optional"])

    if open_source:
        facets.append(["open_source:true"])

    if license_filter:
        facets.append([f"license:{license_filter.strip()}"])

    eff_limit = max(1, min(int(limit), 100))
    offset = max(0, (max(1, int(page)) - 1) * eff_limit)

    effective_query = query.strip()
    if content_type == "combo" and not effective_query:
        effective_query = "resource pack"

    params: dict[str, object] = {
        "index": MODRINTH_SORT_MAP.get(sort_by, "relevance"),
        "limit": eff_limit,
        "offset": offset,
    }
    if effective_query:
        params["query"] = effective_query
    if facets:
        params["facets"] = json.dumps(facets)

    url = f"{MODRINTH_API_BASE}/search?{urllib.parse.urlencode(params)}"
    data = get_json(url, quiet=True)
    hits = data.get("hits") or []

    results: list[dict] = []
    known_loaders = MOD_LOADERS_SET | PLUGIN_ONLY_LOADERS | {"datapack", "iris", "optifine", "canvas"}
    for idx, hit in enumerate(hits):
        slug = hit.get("slug") or hit.get("project_id") or ""
        pid = hit.get("project_id") or slug
        raw_cats = [str(c).lower() for c in (hit.get("categories") or [])]
        hit_loaders = [c for c in raw_cats if c in known_loaders]
        display_cats = [
            str(c) for c in (hit.get("display_categories") or raw_cats)
            if str(c).lower() not in known_loaders
        ]

        raw_ptype = str(hit.get("project_type") or "mod").lower()
        if raw_ptype == "shader":
            norm_type = "shaderpack"
        elif raw_ptype == "modpack":
            norm_type = "modpack"
        elif raw_ptype == "resourcepack":
            norm_type = "combo" if "datapack" in raw_cats else "resourcepack"
        elif "datapack" in raw_cats and not (set(raw_cats) & MOD_LOADERS_SET):
            desc_l = str(hit.get("description") or "").lower()
            norm_type = (
                "combo"
                if ("resourcepack" in desc_l or "resource pack" in desc_l)
                else "datapack"
            )
        elif (set(raw_cats) & PLUGIN_ONLY_LOADERS) and (
            not (set(raw_cats) & MOD_LOADERS_SET) or content_type == "plugin" or is_server
        ):
            norm_type = "plugin"
        else:
            norm_type = "mod"

        updated_ts = parse_iso_timestamp(hit.get("date_modified"))
        created_ts = parse_iso_timestamp(hit.get("date_created"))
        url_section = {
            "mod": "mod",
            "plugin": "plugin",
            "datapack": "datapack",
            "resourcepack": "resourcepack",
            "shaderpack": "shader",
            "modpack": "modpack",
            "combo": "datapack" if "datapack" in raw_cats else "resourcepack",
        }.get(norm_type, "mod")

        # Match Modrinth App maker display: prefer owning Organization name over individual author
        org_name = str(hit.get("organization") or "").strip()
        org_id = hit.get("organization_id")
        if org_name and org_id:
            _MODRINTH_ORG_CACHE[str(org_id)] = org_name
        elif not org_name and org_id:
            org_name = _resolve_modrinth_org_name(project_id=pid, org_id=str(org_id))
        lead_author = str(hit.get("author") or "").strip() or "unknown"
        maker_name = org_name or lead_author

        results.append({
            "source": "modrinth",
            "id": pid,
            "slug": slug,
            "install_spec": f"modrinth:{slug}",
            "title": hit.get("title") or slug,
            "author": maker_name,
            "organization": org_name,
            "lead_author": lead_author,
            "description": hit.get("description") or "",
            "icon_url": str(hit.get("icon_url") or ""),
            "content_type": norm_type,
            "downloads": int(hit.get("downloads") or 0),
            "follows": int(hit.get("follows") or 0),
            "updated_ts": updated_ts,
            "created_ts": created_ts,
            "updated_str": format_timestamp_date(updated_ts),
            "mc_versions": list(hit.get("versions") or []),
            "loaders": hit_loaders,
            "categories": display_cats,
            "client_side": str(hit.get("client_side") or "unknown"),
            "server_side": str(hit.get("server_side") or "unknown"),
            "license": str(hit.get("license") or ""),
            "url": f"https://modrinth.com/{url_section}/{slug}",
            "premium": False,
            "relevance_rank": idx,
        })

    return results


def _search_curseforge(
    query: str,
    cf_api_key: str | None,
    content_type: str = "auto",
    mc_version: str | None = None,
    loader: str | None = None,
    sort_by: str = "relevance",
    sort_order: str = "desc",
    limit: int = 15,
    page: int = 1,
) -> list[dict]:
    """
    Queries CurseForge /mods/search using official api.curseforge.com when
    cf_api_key is set, or the keyless api.curse.tools/v1/cf proxy otherwise.
    """
    eff_limit = max(1, min(int(limit), 50))
    offset = max(0, (max(1, int(page)) - 1) * eff_limit)

    params: dict[str, object] = {
        "gameId": 432,
        "sortField": CURSEFORGE_SORT_FIELD_MAP.get(sort_by, 1),
        "sortOrder": "asc" if sort_order == "asc" else "desc",
        "index": offset,
        "pageSize": eff_limit,
    }
    if query.strip():
        params["searchFilter"] = query.strip()
    if content_type in CONTENT_TYPE_TO_CF_CLASS:
        params["classId"] = CONTENT_TYPE_TO_CF_CLASS[content_type]
    if mc_version:
        params["gameVersion"] = mc_version
    if content_type in ("auto", "mod", "modpack") and loader in CURSEFORGE_LOADER_ENUM:
        params["modLoaderType"] = CURSEFORGE_LOADER_ENUM[loader]

    payload = _cf_api_get(
        f"/mods/search?{urllib.parse.urlencode(params)}",
        cf_api_key=cf_api_key,
        quiet=True,
    )
    items = payload.get("data") or []

    results: list[dict] = []
    loader_id_to_name = {v: k for k, v in CURSEFORGE_LOADER_ENUM.items()}
    for idx, mod in enumerate(items):
        mid = str(mod.get("id") or "")
        slug = str(mod.get("slug") or mid)
        authors = mod.get("authors") or []
        author_name = authors[0].get("name", "unknown") if authors else "unknown"
        norm_type = CURSEFORGE_CLASS_TO_TYPE.get(int(mod.get("classId") or 0), "mod")

        mc_vers: list[str] = []
        loaders_found: list[str] = []
        for fidx in mod.get("latestFilesIndexes") or []:
            gv = fidx.get("gameVersion")
            if gv and gv not in mc_vers:
                mc_vers.append(str(gv))
            ml = loader_id_to_name.get(fidx.get("modLoader"))
            if ml and ml not in loaders_found:
                loaders_found.append(ml)

        cats = [str(c.get("name")) for c in (mod.get("categories") or []) if c.get("name")]
        updated_ts = parse_iso_timestamp(mod.get("dateModified"))
        created_ts = parse_iso_timestamp(mod.get("dateCreated"))
        web_url = (mod.get("links") or {}).get("websiteUrl") or f"https://www.curseforge.com/projects/{mid}"
        logo_obj = mod.get("logo") or {}
        cf_icon_url = str(logo_obj.get("thumbnailUrl") or logo_obj.get("url") or "")

        results.append({
            "source": "curseforge",
            "id": mid,
            "slug": slug,
            "install_spec": f"curseforge:{mid}",
            "title": mod.get("name") or slug,
            "author": author_name,
            "description": mod.get("summary") or "",
            "icon_url": cf_icon_url,
            "content_type": norm_type,
            "downloads": int(mod.get("downloadCount") or 0),
            "follows": int(mod.get("thumbsUpCount") or 0),
            "updated_ts": updated_ts,
            "created_ts": created_ts,
            "updated_str": format_timestamp_date(updated_ts),
            "mc_versions": mc_vers,
            "loaders": loaders_found,
            "categories": cats,
            "client_side": "unknown",
            "server_side": "unknown",
            "license": "",
            "url": web_url,
            "premium": False,
            "relevance_rank": idx,
        })

    return results


def _search_hangar(
    query: str,
    mc_version: str | None = None,
    loader: str | None = None,
    categories: list[str] | None = None,
    sort_by: str = "relevance",
    limit: int = 15,
    page: int = 1,
) -> list[dict]:
    """Queries PaperMC Hangar API v1 /projects (server plugins)."""
    eff_limit = max(1, min(int(limit), 25))
    offset = max(0, (max(1, int(page)) - 1) * eff_limit)

    params: dict[str, object] = {
        "limit": eff_limit,
        "offset": offset,
    }
    if query.strip():
        params["q"] = query.strip()

    hangar_sort = HANGAR_SORT_MAP.get(sort_by)
    if hangar_sort:
        params["sort"] = hangar_sort

    if loader in ("velocity", "waterfall"):
        params["platform"] = loader.upper()
    elif loader in ("paper", "spigot", "purpur", "bukkit", "arclight"):
        params["platform"] = "PAPER"

    if mc_version:
        params["version"] = mc_version
    if categories:
        params["category"] = categories[0].strip().lower()

    url = f"{HANGAR_API_BASE}/projects?{urllib.parse.urlencode(params)}"
    payload = get_json(url, quiet=True)
    items = payload.get("result") or []

    results: list[dict] = []
    for idx, proj in enumerate(items):
        ns = proj.get("namespace") or {}
        owner = ns.get("owner") or "unknown"
        slug = ns.get("slug") or proj.get("name") or ""
        stats = proj.get("stats") or {}

        supported = proj.get("supportedPlatforms") or {}
        loaders_found = [str(k).lower() for k in supported.keys()]
        mc_vers: list[str] = []
        for ver_list in supported.values():
            if isinstance(ver_list, list):
                for v in ver_list:
                    if str(v) not in mc_vers:
                        mc_vers.append(str(v))

        updated_ts = parse_iso_timestamp(proj.get("lastUpdated"))
        created_ts = parse_iso_timestamp(proj.get("createdAt"))
        cat = str(proj.get("category") or "")

        results.append({
            "source": "hangar",
            "id": f"{owner}/{slug}",
            "slug": slug,
            "install_spec": f"hangar:{owner}/{slug}",
            "title": proj.get("name") or slug,
            "author": owner,
            "description": proj.get("description") or "",
            "icon_url": str(proj.get("avatarUrl") or ""),
            "content_type": "plugin",
            "downloads": int(stats.get("downloads") or 0),
            "follows": int(stats.get("stars") or 0),
            "updated_ts": updated_ts,
            "created_ts": created_ts,
            "updated_str": format_timestamp_date(updated_ts),
            "mc_versions": mc_vers,
            "loaders": loaders_found or ["paper"],
            "categories": [cat] if cat else [],
            "client_side": "unsupported",
            "server_side": "required",
            "license": str(((proj.get("settings") or {}).get("license") or {}).get("type") or ""),
            "url": f"https://hangar.papermc.io/{owner}/{slug}",
            "premium": False,
            "relevance_rank": idx,
        })

    return results


def _search_spiget(
    query: str,
    mc_version: str | None = None,
    sort_by: str = "relevance",
    limit: int = 15,
    page: int = 1,
    include_premium: bool = False,
) -> list[dict]:
    """Queries Spiget API v2 for SpigotMC server plugins."""
    # Fetch slightly more if filtering out premium or by MC version
    fetch_size = max(1, min(int(limit) * (2 if (mc_version or not include_premium) else 1), 100))
    spiget_sort = SPIGET_SORT_MAP.get(sort_by, "-downloads")
    params: dict[str, object] = {
        "size": fetch_size,
        "page": max(1, int(page)),
        "sort": spiget_sort,
        "fields": "id,name,tag,downloads,likes,releaseDate,updateDate,testedVersions,premium,author,icon",
    }

    q = query.strip()
    if q:
        params["field"] = "name"
        url = (
            f"{SPIGET_API_BASE}/search/resources/{urllib.parse.quote(q, safe='')}"
            f"?{urllib.parse.urlencode(params)}"
        )
    else:
        url = f"{SPIGET_API_BASE}/resources?{urllib.parse.urlencode(params)}"

    try:
        items = get_json(url, quiet=True)
    except RuntimeError as exc:
        # Spiget returns HTTP 404 when a search query has 0 matching resources
        if "HTTP 404" in str(exc):
            return []
        raise

    if not isinstance(items, list):
        return []

    results: list[dict] = []
    for idx, res in enumerate(items):
        is_premium = bool(res.get("premium"))
        if is_premium and not include_premium:
            continue

        tested = [str(v) for v in (res.get("testedVersions") or [])]
        if mc_version and tested and not _mc_version_matches(
            tested, mc_version, allow_minor_fallback=True
        ):
            continue

        rid = str(res.get("id") or "")
        updated_ts = parse_iso_timestamp(res.get("updateDate"))
        created_ts = parse_iso_timestamp(res.get("releaseDate"))
        author_obj = res.get("author") or {}
        author_id = str(author_obj.get("id") or "spigot")
        raw_icon = str((res.get("icon") or {}).get("url") or "").strip()
        spiget_icon = (
            raw_icon
            if raw_icon.startswith(("http://", "https://"))
            else (f"https://www.spigotmc.org/{raw_icon.lstrip('/')}" if raw_icon else "")
        )

        results.append({
            "source": "spiget",
            "id": rid,
            "slug": rid,
            "install_spec": f"spiget:{rid}",
            "title": str(res.get("name") or f"Spigot #{rid}") + (" [PREMIUM]" if is_premium else ""),
            "author": f"author#{author_id}",
            "description": str(res.get("tag") or ""),
            "icon_url": spiget_icon,
            "content_type": "plugin",
            "downloads": int(res.get("downloads") or 0),
            "follows": int(res.get("likes") or 0),
            "updated_ts": updated_ts,
            "created_ts": created_ts,
            "updated_str": format_timestamp_date(updated_ts),
            "mc_versions": tested,
            "loaders": ["spigot", "paper"],
            "categories": [],
            "client_side": "unsupported",
            "server_side": "required",
            "license": "",
            "url": f"https://www.spigotmc.org/resources/{rid}/",
            "premium": is_premium,
            "relevance_rank": idx,
        })
        if len(results) >= limit:
            break

    return results


def _search_github(
    query: str,
    content_type: str = "auto",
    loader: str | None = None,
    sort_by: str = "relevance",
    sort_order: str = "desc",
    limit: int = 15,
    page: int = 1,
) -> list[dict]:
    """Queries GitHub Search Repositories API for Minecraft mods, plugins, packs, or shaders."""
    terms: list[str] = []
    q = query.strip()
    if q:
        terms.append(q)
    if "minecraft" not in q.lower():
        terms.append("minecraft")
    type_keywords = {
        "mod": "mod",
        "plugin": "plugin",
        "resourcepack": "resourcepack",
        "shaderpack": "shader",
        "datapack": "datapack",
        "modpack": "modpack",
        "combo": "datapack resourcepack",
    }
    if content_type in type_keywords and type_keywords[content_type] not in q.lower():
        terms.append(type_keywords[content_type])
    if loader and loader not in ("vanilla", "custom") and loader not in q.lower():
        terms.append(loader)

    params: dict[str, object] = {
        "q": " ".join(terms),
        "per_page": max(1, min(int(limit), 100)),
        "page": max(1, int(page)),
        "order": "asc" if sort_order == "asc" else "desc",
    }
    if sort_by in ("downloads", "follows"):
        params["sort"] = "stars"
    elif sort_by in ("updated", "newest"):
        params["sort"] = "updated"

    url = f"{GITHUB_API_BASE}/search/repositories?{urllib.parse.urlencode(params)}"
    payload = get_json(url, quiet=True)
    items = payload.get("items") or []

    results: list[dict] = []
    for idx, repo in enumerate(items):
        full_name = str(repo.get("full_name") or "")
        owner = (repo.get("owner") or {}).get("login") or "unknown"
        stars = int(repo.get("stargazers_count") or 0)
        updated_ts = parse_iso_timestamp(repo.get("pushed_at") or repo.get("updated_at"))
        created_ts = parse_iso_timestamp(repo.get("created_at"))
        topics = [str(t).lower() for t in (repo.get("topics") or [])]
        lic = str((repo.get("license") or {}).get("spdx_id") or "")

        inferred_type = content_type
        if inferred_type == "auto":
            if "plugin" in topics or "paper" in topics or "spigot" in topics:
                inferred_type = "plugin"
            elif "shader" in topics or "shaders" in topics:
                inferred_type = "shaderpack"
            elif "resourcepack" in topics or "resource-pack" in topics:
                inferred_type = "resourcepack"
            elif "datapack" in topics:
                inferred_type = "datapack"
            elif "modpack" in topics:
                inferred_type = "modpack"
            else:
                inferred_type = "mod"

        results.append({
            "source": "github",
            "id": full_name,
            "slug": full_name,
            "install_spec": f"github:{full_name}",
            "title": repo.get("name") or full_name,
            "author": owner,
            "description": repo.get("description") or "",
            "icon_url": str((repo.get("owner") or {}).get("avatar_url") or ""),
            "content_type": inferred_type,
            "downloads": stars,  # GitHub repo search exposes stars rather than release downloads
            "follows": stars,
            "updated_ts": updated_ts,
            "created_ts": created_ts,
            "updated_str": format_timestamp_date(updated_ts),
            "mc_versions": [],
            "loaders": [t for t in topics if t in (MOD_LOADERS_SET | PLUGIN_ONLY_LOADERS)],
            "categories": topics[:5],
            "client_side": "unknown",
            "server_side": "unknown",
            "license": lic if lic != "NOASSERTION" else "",
            "url": repo.get("html_url") or f"https://github.com/{full_name}",
            "premium": False,
            "relevance_rank": idx,
        })

    return results


def search_content(
    query: str,
    sources_spec: str | list[str] | None = "auto",
    content_type: str = "auto",
    mc_version: str | None = None,
    loader: str | None = None,
    categories: list[str] | None = None,
    author: str | None = None,
    min_downloads: int = 0,
    side_filter: str = "any",
    open_source: bool = False,
    license_filter: str | None = None,
    include_premium: bool = False,
    sort_by: str = "relevance",
    sort_order: str = "desc",
    limit: int = 15,
    page: int = 1,
    is_server: bool = False,
    cf_api_key: str | None = None,
) -> tuple[list[dict], list[str]]:
    """
    Searches one or more repositories in parallel (Modrinth, CurseForge, Hangar,
    Spiget, GitHub), applies unified post-filters and sorting, and returns
    (normalized_results, warnings).
    """
    norm_type = normalize_content_type(content_type)
    sources = resolve_search_sources(
        sources_spec=sources_spec,
        content_type=norm_type,
        loader=loader,
        is_server=is_server,
        cf_api_key=cf_api_key,
    )
    sort_by = (sort_by or "relevance").lower()
    if sort_by not in SEARCH_SORT_OPTIONS:
        raise RuntimeError(
            f"Unsupported sort option '{sort_by}'. "
            f"Choose one of: {', '.join(SEARCH_SORT_OPTIONS)}."
        )
    sort_order = "asc" if str(sort_order).lower() == "asc" else "desc"

    def run_single_source(src: str) -> list[dict]:
        if src == "modrinth":
            return _search_modrinth(
                query=query,
                content_type=norm_type,
                mc_version=mc_version,
                loader=loader,
                categories=categories,
                side_filter=side_filter,
                open_source=open_source,
                license_filter=license_filter,
                sort_by=sort_by,
                limit=limit,
                page=page,
                is_server=is_server,
            )
        if src == "curseforge":
            return _search_curseforge(
                query=query,
                cf_api_key=cf_api_key,
                content_type=norm_type,
                mc_version=mc_version,
                loader=loader,
                sort_by=sort_by,
                sort_order=sort_order,
                limit=limit,
                page=page,
            )
        if src == "hangar":
            return _search_hangar(
                query=query,
                mc_version=mc_version,
                loader=loader,
                categories=categories,
                sort_by=sort_by,
                limit=limit,
                page=page,
            )
        if src == "spiget":
            return _search_spiget(
                query=query,
                mc_version=mc_version,
                sort_by=sort_by,
                limit=limit,
                page=page,
                include_premium=include_premium,
            )
        if src == "github":
            return _search_github(
                query=query,
                content_type=norm_type,
                loader=loader,
                sort_by=sort_by,
                sort_order=sort_order,
                limit=limit,
                page=page,
            )
        return []

    combined: list[dict] = []
    warnings: list[str] = []

    if len(sources) == 1:
        src = sources[0]
        try:
            combined.extend(run_single_source(src))
        except Exception as exc:
            warnings.append(f"[{src}] {exc}")
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=len(sources)) as pool:
            future_map = {pool.submit(run_single_source, src): src for src in sources}
            for fut in concurrent.futures.as_completed(future_map):
                src = future_map[fut]
                try:
                    combined.extend(fut.result())
                except Exception as exc:
                    warnings.append(f"[{src}] {exc}")

    # Unified client-side filters (ensures consistent behavior across all repositories)
    author_q = author.strip().lower() if author else None
    lic_q = license_filter.strip().lower() if license_filter else None
    cat_qs = [c.strip().lower() for c in (categories or []) if c.strip()]

    filtered: list[dict] = []
    for item in combined:
        if min_downloads and int(item.get("downloads") or 0) < int(min_downloads):
            continue
        if author_q:
            author_haystack = " ".join(
                str(item.get(k) or "").lower()
                for k in ("author", "organization", "lead_author")
            )
            if author_q not in author_haystack:
                continue
        if lic_q:
            item_lic = str(item.get("license") or "").lower()
            if item_lic and lic_q not in item_lic:
                continue
        if open_source and item["source"] == "github" and not item.get("license"):
            continue
        if cat_qs and item["source"] not in ("modrinth", "hangar"):
            haystack = " ".join(
                [str(c).lower() for c in (item.get("categories") or [])]
                + [str(item.get("description") or "").lower()]
            )
            if not all(c in haystack for c in cat_qs):
                continue
        if side_filter != "any":
            cs = item.get("client_side", "unknown")
            ss = item.get("server_side", "unknown")
            if side_filter == "client" and cs == "unsupported":
                continue
            if side_filter == "server" and ss == "unsupported":
                continue
            if side_filter == "both" and (cs == "unsupported" or ss == "unsupported"):
                continue
        filtered.append(item)

    # Unified sorting across merged multi-source results
    reverse = sort_order == "desc"
    if sort_by == "downloads":
        filtered.sort(key=lambda r: (int(r.get("downloads") or 0), int(r.get("follows") or 0)), reverse=reverse)
    elif sort_by == "follows":
        filtered.sort(key=lambda r: (int(r.get("follows") or 0), int(r.get("downloads") or 0)), reverse=reverse)
    elif sort_by == "updated":
        filtered.sort(key=lambda r: float(r.get("updated_ts") or 0.0), reverse=reverse)
    elif sort_by == "newest":
        filtered.sort(key=lambda r: float(r.get("created_ts") or 0.0), reverse=reverse)
    elif sort_by == "name":
        # Default alphabetical order is A->Z unless user explicitly requests desc?
        # Honor sort_order cleanly: name defaults well with asc/desc, or use title lowercase
        filtered.sort(key=lambda r: str(r.get("title") or "").lower(), reverse=(sort_order == "desc"))
    else:
        # Relevance: interleave by rank across sources, breaking ties by downloads
        filtered.sort(
            key=lambda r: (int(r.get("relevance_rank", 9999)), -int(r.get("downloads") or 0))
        )
        if sort_order == "asc":
            filtered.reverse()

    # Cap total displayed results to limit * len(sources) when multi-source, or limit for single
    max_total = max(1, int(limit)) if len(sources) == 1 else max(1, int(limit) * 2)
    return filtered[:max_total], warnings


def print_search_results(
    results: list[dict],
    query: str,
    page: int,
    sort_by: str,
    sort_order: str,
    warnings: list[str] | None = None,
) -> None:
    """Renders search results in a clean, readable terminal table."""
    print()
    print("=" * 96)
    q_label = f'"{query}"' if query else "(browse)"
    print(f" Search Results for {q_label}  |  Page {page}  |  Sort: {sort_by} ({sort_order})")
    print("=" * 96)

    for w in warnings or []:
        print(f"  [WARN] {w}")

    if not results:
        print("  No matching results found. Try broadening your query, version, or filters.")
        print("=" * 96)
        return

    header = (
        f"  {'#':>2}  {'Source':<10} {'Type':<12} {'Title':<28} "
        f"{'Author':<14} {'DL/★':>7}  {'Updated':<10}"
    )
    print(header)
    print("  " + "-" * 92)

    for idx, item in enumerate(results, start=1):
        dl_label = (
            f"★{format_compact_count(item['follows'])}"
            if item["source"] == "github"
            else format_compact_count(item["downloads"])
        )
        print(
            f"  {idx:>2}. {item['source']:<10} {item['content_type']:<12} "
            f"{_pad_cell(item['title'], 28)} "
            f"{_pad_cell(item['author'], 14)} "
            f"{dl_label:>7}  {item['updated_str']:<10}"
        )
        desc = _truncate_text(item.get("description") or "", 88)
        spec_line = f"      spec: {item['install_spec']}"
        if desc:
            spec_line += f"  —  {_truncate_text(desc, 62)}"
        print(spec_line)

    print("=" * 96)


def parse_pick_selection(selection: str, max_index: int) -> list[int]:
    """
    Parses selection expressions like '1', '1,3,5', '1-3', '1,3-5' into a deduplicated
    list of 1-based indices within [1, max_index].
    """
    chosen: list[int] = []
    seen: set[int] = set()
    for part in selection.replace(" ", ",").split(","):
        tok = part.strip()
        if not tok:
            continue
        if "-" in tok:
            bounds = tok.split("-", 1)
            if not (bounds[0].isdigit() and bounds[1].isdigit()):
                raise ValueError(f"Invalid range '{tok}'. Use numbers like 1-3.")
            start, end = int(bounds[0]), int(bounds[1])
            if start > end:
                start, end = end, start
            for n in range(start, end + 1):
                if not (1 <= n <= max_index):
                    raise ValueError(f"Selection {n} is out of range (1..{max_index}).")
                if n not in seen:
                    seen.add(n)
                    chosen.append(n)
        elif tok.isdigit():
            n = int(tok)
            if not (1 <= n <= max_index):
                raise ValueError(f"Selection {n} is out of range (1..{max_index}).")
            if n not in seen:
                seen.add(n)
                chosen.append(n)
        else:
            raise ValueError(f"Invalid selection token '{tok}'.")
    return chosen


def inspect_content_info(
    raw_spec: str,
    default_source: str = "auto",
    cf_api_key: str | None = None,
) -> dict:
    """
    Fetches detailed metadata for a single project (Modrinth, CurseForge, Hangar,
    Spiget, or GitHub) and prints a formatted summary card.
    """
    parsed = parse_content_spec(raw_spec, default_source=default_source)
    source = parsed["source"]
    ident = parsed["identifier"]
    info: dict = {"source": source, "identifier": ident}

    if source == "modrinth":
        proj = get_json(f"{MODRINTH_API_BASE}/project/{urllib.parse.quote(ident, safe='')}", quiet=True)
        vers = get_json(f"{MODRINTH_API_BASE}/project/{proj['id']}/version", quiet=True)

        creators: list[str] = []
        org_name = ""
        if proj.get("organization"):
            org_name = _resolve_modrinth_org_name(
                project_id=proj.get("id"),
                org_id=str(proj["organization"]),
            )
            if org_name:
                creators.append(f"{org_name} (Organization)")

        lead_member = ""
        try:
            members = get_json(
                f"{MODRINTH_API_BASE}/project/{proj['id']}/members", quiet=True
            )
            if isinstance(members, list):
                members.sort(key=lambda m: int(m.get("ordering") or 0))
                for m in members[:8]:
                    uname = (m.get("user") or {}).get("username") or "?"
                    if not lead_member and uname != "?":
                        lead_member = uname
                    role = m.get("role") or ""
                    creators.append(f"{uname} ({role})" if role else uname)
        except Exception:
            pass

        links: dict[str, str] = {}
        for k, lbl in (
            ("source_url", "Source"),
            ("issues_url", "Issues"),
            ("wiki_url", "Wiki"),
            ("discord_url", "Discord"),
        ):
            if proj.get(k):
                links[lbl] = str(proj[k])
        for don in (proj.get("donation_urls") or [])[:2]:
            if don.get("url"):
                links[str(don.get("platform") or "Donate")] = str(don["url"])

        lic_obj = proj.get("license") or {}
        lic_str = lic_obj.get("name") or lic_obj.get("id") or ""
        if lic_str == "LicenseRef-All-Rights-Reserved":
            lic_str = "All Rights Reserved"

        all_game_vers = list(proj.get("game_versions") or [])
        info.update({
            "title": proj.get("title"),
            "slug": proj.get("slug"),
            "id": proj.get("id"),
            "author": org_name or lead_member or "unknown",
            "organization": org_name,
            "icon_url": str(proj.get("icon_url") or ""),
            "project_type": proj.get("project_type"),
            "description": proj.get("description"),
            "body": proj.get("body") or "",
            "downloads": proj.get("downloads"),
            "follows": proj.get("followers"),
            "client_side": proj.get("client_side"),
            "server_side": proj.get("server_side"),
            "loaders": proj.get("loaders") or [],
            "game_versions": all_game_vers[-16:],
            "all_game_versions": all_game_vers,
            "categories": proj.get("categories") or [],
            "creators": creators,
            "links": links,
            "license": lic_str,
            "published": format_timestamp_date(parse_iso_timestamp(proj.get("published"))),
            "updated": format_timestamp_date(parse_iso_timestamp(proj.get("updated"))),
            "source_url": proj.get("source_url") or "",
            "url": f"https://modrinth.com/{proj.get('project_type', 'mod')}/{proj.get('slug', ident)}",
            "install_spec": f"modrinth:{proj.get('slug') or proj.get('id')}",
            "recent_versions": [
                {
                    "id": v.get("id"),
                    "version": v.get("version_number"),
                    "name": v.get("name") or v.get("version_number"),
                    "version_type": v.get("version_type") or "release",
                    "downloads": int(v.get("downloads") or 0),
                    "loaders": v.get("loaders") or [],
                    "mc": list(v.get("game_versions") or []),
                    "date": format_timestamp_date(parse_iso_timestamp(v.get("date_published"))),
                    "changelog": v.get("changelog") or "",
                    "install_spec": f"modrinth:{proj.get('slug') or proj.get('id')}@{v.get('id')}",
                }
                for v in (vers or [])[:30]
            ],
        })
    elif source == "hangar":
        slug = ident.split("/")[-1]
        proj = get_json(f"{HANGAR_API_BASE}/projects/{urllib.parse.quote(slug, safe='')}", quiet=True)
        ns = proj.get("namespace") or {}
        owner = ns.get("owner") or ""
        pslug = ns.get("slug") or slug
        stats = proj.get("stats") or {}
        vers_list: list[dict] = []
        try:
            vresp = get_json(
                f"{HANGAR_API_BASE}/projects/{urllib.parse.quote(pslug, safe='')}/versions?limit=20",
                quiet=True,
            )
            for v in (vresp.get("result") or []):
                vname = v.get("name") or "?"
                pdeps = v.get("platformDependencies") or {}
                v_loaders = [k.lower() for k in pdeps.keys()]
                v_mc: list[str] = []
                for mcs in pdeps.values():
                    if isinstance(mcs, list):
                        for m in mcs:
                            if str(m) not in v_mc:
                                v_mc.append(str(m))
                vers_list.append({
                    "id": vname,
                    "version": vname,
                    "name": vname,
                    "version_type": str((v.get("channel") or {}).get("name") or "release").lower(),
                    "downloads": int((v.get("stats") or {}).get("totalDownloads") or 0),
                    "loaders": v_loaders,
                    "mc": v_mc,
                    "date": format_timestamp_date(parse_iso_timestamp(v.get("createdAt"))),
                    "changelog": v.get("description") or "",
                    "install_spec": f"hangar:{owner}/{pslug}@{vname}",
                })
        except Exception:
            pass
        info.update({
            "title": proj.get("name"),
            "slug": pslug,
            "id": f"{owner}/{pslug}",
            "icon_url": str(proj.get("avatarUrl") or ""),
            "project_type": "plugin",
            "description": proj.get("description"),
            "body": proj.get("description") or "",
            "downloads": stats.get("downloads"),
            "follows": stats.get("stars"),
            "client_side": "unsupported",
            "server_side": "required",
            "loaders": [k.lower() for k in (proj.get("supportedPlatforms") or {}).keys()],
            "categories": [proj.get("category")] if proj.get("category") else [],
            "creators": [owner] if owner else [],
            "published": format_timestamp_date(parse_iso_timestamp(proj.get("createdAt"))),
            "updated": format_timestamp_date(parse_iso_timestamp(proj.get("lastUpdated"))),
            "license": str(((proj.get("settings") or {}).get("license") or {}).get("type") or ""),
            "url": f"https://hangar.papermc.io/{owner}/{pslug}",
            "install_spec": f"hangar:{owner}/{pslug}",
            "recent_versions": vers_list,
        })
    elif source == "spiget":
        if not ident.isdigit():
            raise RuntimeError(f"Spiget info requires a numeric resource ID (got '{ident}').")
        meta = get_json(f"{SPIGET_API_BASE}/resources/{ident}", quiet=True)
        raw_sp_icon = str((meta.get("icon") or {}).get("url") or "").strip()
        sp_icon = (
            raw_sp_icon
            if raw_sp_icon.startswith(("http://", "https://"))
            else (f"https://www.spigotmc.org/{raw_sp_icon.lstrip('/')}" if raw_sp_icon else "")
        )
        info.update({
            "title": meta.get("name"),
            "id": ident,
            "icon_url": sp_icon,
            "project_type": "plugin",
            "description": meta.get("tag"),
            "downloads": meta.get("downloads"),
            "follows": meta.get("likes"),
            "game_versions": meta.get("testedVersions") or [],
            "premium": bool(meta.get("premium")),
            "url": f"https://www.spigotmc.org/resources/{ident}/",
            "install_spec": f"spiget:{ident}",
        })
    elif source == "curseforge":
        try:
            if ident.isdigit():
                mod = _cf_api_get(f"/mods/{ident}", cf_api_key=cf_api_key, quiet=True)["data"]
            else:
                qs = urllib.parse.urlencode({"gameId": 432, "slug": ident})
                res = _cf_api_get(f"/mods/search?{qs}", cf_api_key=cf_api_key, quiet=True).get("data") or []
                if not res:
                    raise RuntimeError(f"CurseForge project '{ident}' not found.")
                mod = res[0]
            info.update({
                "title": mod.get("name"),
                "slug": mod.get("slug"),
                "id": str(mod.get("id")),
                "icon_url": str((mod.get("logo") or {}).get("thumbnailUrl") or (mod.get("logo") or {}).get("url") or ""),
                "project_type": CURSEFORGE_CLASS_TO_TYPE.get(int(mod.get("classId") or 0), "mod"),
                "description": mod.get("summary"),
                "downloads": mod.get("downloadCount"),
                "follows": mod.get("thumbsUpCount"),
                "categories": [c.get("name") for c in (mod.get("categories") or []) if c.get("name")],
                "url": (mod.get("links") or {}).get("websiteUrl") or f"https://www.curseforge.com/projects/{mod.get('id')}",
                "install_spec": f"curseforge:{mod.get('id')}",
            })
        except Exception:
            if cf_api_key:
                raise
            wurl = (
                f"{CFWIDGET_API_BASE}/{ident}"
                if ident.isdigit()
                else f"{CFWIDGET_API_BASE}/minecraft/{parsed.get('cf_section') or 'mc-mods'}/{urllib.parse.quote(ident, safe='')}"
            )
            proj = get_json(wurl, quiet=True)
            info.update({
                "title": proj.get("title"),
                "id": str(proj.get("id")),
                "icon_url": str(proj.get("thumbnail") or ""),
                "project_type": proj.get("type"),
                "description": proj.get("summary"),
                "downloads": (proj.get("downloads") or {}).get("total"),
                "categories": proj.get("categories") or [],
                "url": proj.get("urls", {}).get("curseforge") or f"https://www.curseforge.com/projects/{proj.get('id')}",
                "install_spec": f"curseforge:{proj.get('id')}",
            })
    elif source == "github":
        repo = get_json(f"{GITHUB_API_BASE}/repos/{ident}", quiet=True)
        rels = get_json(f"{GITHUB_API_BASE}/repos/{ident}/releases?per_page=15", quiet=True)
        info.update({
            "title": repo.get("full_name"),
            "id": repo.get("full_name"),
            "icon_url": str((repo.get("owner") or {}).get("avatar_url") or ""),
            "project_type": "github",
            "description": repo.get("description"),
            "body": repo.get("description") or "",
            "downloads": repo.get("stargazers_count"),
            "follows": repo.get("stargazers_count"),
            "categories": repo.get("topics") or [],
            "creators": [(repo.get("owner") or {}).get("login")] if (repo.get("owner") or {}).get("login") else [],
            "license": (repo.get("license") or {}).get("spdx_id") or "",
            "published": format_timestamp_date(parse_iso_timestamp(repo.get("created_at"))),
            "updated": format_timestamp_date(parse_iso_timestamp(repo.get("pushed_at") or repo.get("updated_at"))),
            "url": repo.get("html_url") or f"https://github.com/{ident}",
            "install_spec": f"github:{ident}",
            "recent_versions": [
                {
                    "id": r.get("tag_name"),
                    "version": r.get("tag_name"),
                    "name": r.get("name") or r.get("tag_name"),
                    "version_type": "prerelease" if r.get("prerelease") else "release",
                    "downloads": sum(int(a.get("download_count") or 0) for a in (r.get("assets") or [])),
                    "loaders": [],
                    "mc": [],
                    "date": format_timestamp_date(parse_iso_timestamp(r.get("published_at"))),
                    "changelog": r.get("body") or "",
                    "install_spec": f"github:{ident}@{r.get('tag_name')}",
                }
                for r in (rels if isinstance(rels, list) else [])[:15]
            ],
        })
    else:
        raise RuntimeError(f"Detailed --info inspection is not supported for source '{source}'.")

    return info


def print_content_info(info: dict) -> None:
    """Prints a formatted summary card for an inspected project."""
    print()
    print("=" * 78)
    print(f" {info.get('title', 'Unknown')}  [{info.get('source', '?')}:{info.get('id', '?')}]")
    print("=" * 78)
    if info.get("description"):
        print(f"  Summary      : {info['description']}")
    print(f"  Install Spec : {info.get('install_spec', '-')}")
    print(f"  Type         : {info.get('project_type', '-')}")
    if info.get("creators"):
        print(f"  Creators     : {', '.join(info['creators'][:6])}")
    elif info.get("author"):
        print(f"  Author       : {info['author']}")
    if info.get("downloads") is not None:
        metric = "Stars" if info.get("source") == "github" else "Downloads"
        print(f"  {metric:<12} : {format_compact_count(info['downloads'])}")
    if info.get("follows") is not None and info.get("source") != "github":
        print(f"  Follows/Likes: {format_compact_count(info['follows'])}")
    if info.get("loaders"):
        print(f"  Loaders      : {', '.join(info['loaders'])}")
    if info.get("game_versions"):
        print(f"  MC Versions  : {', '.join(info['game_versions'][-10:])}")
    if info.get("categories"):
        print(f"  Categories   : {', '.join(str(c) for c in info['categories'][:10])}")
    if info.get("client_side") or info.get("server_side"):
        print(
            f"  Environment  : client={info.get('client_side', '?')}, "
            f"server={info.get('server_side', '?')}"
        )
    if info.get("license"):
        print(f"  License      : {info['license']}")
    if info.get("updated"):
        print(f"  Updated      : {info['updated']}")
    if info.get("url"):
        print(f"  URL          : {info['url']}")

    recent = info.get("recent_versions") or []
    if recent:
        print()
        print("  Recent Versions:")
        for v in recent[:8]:
            v_ld = ",".join(v.get("loaders") or []) or "-"
            v_mc = ",".join((v.get("mc") or [])[-3:]) or "-"
            print(
                f"    - {str(v.get('version') or '?'):<24} [{v.get('version_type', 'release')}] "
                f"loaders={v_ld}  mc={v_mc}  ({v.get('date', '-')})"
            )
    print("=" * 78)


def run_interactive_search(
    query: str,
    instance_dir: Path,
    sources_spec: str = "auto",
    content_type: str = "auto",
    mc_version: str | None = None,
    loader: str | None = None,
    categories: list[str] | None = None,
    author: str | None = None,
    min_downloads: int = 0,
    side_filter: str = "any",
    open_source: bool = False,
    license_filter: str | None = None,
    include_premium: bool = False,
    sort_by: str = "relevance",
    sort_order: str = "desc",
    limit: int = 15,
    page: int = 1,
    is_server: bool = False,
    world: str | None = None,
    resolve_deps: bool = True,
    force_reinstall: bool = False,
    mods_cache_dir: Path | None = None,
    cf_api_key: str | None = None,
) -> int:
    """Interactive terminal search browser with paging, re-sorting, inspection, and install."""
    cur_query = query
    cur_page = max(1, page)
    cur_sort = sort_by
    cur_order = sort_order
    cur_type = content_type
    cur_sources = sources_spec
    cur_mc = mc_version
    cur_loader = loader

    while True:
        results, warnings = search_content(
            query=cur_query,
            sources_spec=cur_sources,
            content_type=cur_type,
            mc_version=cur_mc,
            loader=cur_loader,
            categories=categories,
            author=author,
            min_downloads=min_downloads,
            side_filter=side_filter,
            open_source=open_source,
            license_filter=license_filter,
            include_premium=include_premium,
            sort_by=cur_sort,
            sort_order=cur_order,
            limit=limit,
            page=cur_page,
            is_server=is_server,
            cf_api_key=cf_api_key,
        )
        print_search_results(results, cur_query, cur_page, cur_sort, cur_order, warnings)

        if not sys.stdin.isatty():
            return 0

        print("  Commands: <# or 1,3-5> install | i <#> info | n/p next/prev page | "
              "s <sort> | q <query> | f filters | Enter quit")
        try:
            raw = input("  search> ").strip()
        except (EOFError, KeyboardInterrupt):
            print()
            return 0

        if not raw or raw.lower() in ("quit", "exit"):
            return 0

        parts = raw.split(None, 1)
        cmd = parts[0].lower()
        arg = parts[1].strip() if len(parts) > 1 else ""

        if cmd == "n":
            cur_page += 1
        elif cmd == "p":
            cur_page = max(1, cur_page - 1)
        elif cmd == "q":
            cur_query = arg
            cur_page = 1
        elif cmd == "s":
            if arg.lower() in SEARCH_SORT_OPTIONS:
                cur_sort = arg.lower()
                cur_page = 1
            else:
                print(f"  Sort options: {', '.join(SEARCH_SORT_OPTIONS)}")
        elif cmd == "f":
            cur_type = prompt_value("Content type", cur_type) or cur_type
            cur_sources = prompt_value("Sources (auto/all/modrinth,curseforge,hangar,spiget,github)", cur_sources) or cur_sources
            cur_mc = prompt_value("Minecraft version (or 'none')", cur_mc or "none")
            if cur_mc and cur_mc.lower() == "none":
                cur_mc = None
            cur_loader = prompt_value("Loader (or 'none')", cur_loader or "none")
            if cur_loader and cur_loader.lower() == "none":
                cur_loader = None
            cur_page = 1
        elif cmd == "i":
            if not arg.isdigit() or not (1 <= int(arg) <= len(results)):
                print(f"  Usage: i <1..{len(results)}>")
                continue
            item = results[int(arg) - 1]
            try:
                info = inspect_content_info(item["install_spec"], cf_api_key=cf_api_key)
                print_content_info(info)
            except Exception as exc:
                print(f"  [ERROR] Could not inspect {item['install_spec']}: {exc}")
        else:
            if not results:
                print("  No results to install.")
                continue
            try:
                picks = parse_pick_selection(raw, len(results))
            except ValueError as exc:
                print(f"  [ERROR] {exc}")
                continue
            for idx in picks:
                item = results[idx - 1]
                try:
                    install_content_spec(
                        raw_spec=item["install_spec"],
                        instance_dir=instance_dir,
                        content_type=item.get("content_type") or cur_type,
                        mc_version=cur_mc,
                        loader=cur_loader,
                        is_server=is_server,
                        world=world,
                        resolve_deps=resolve_deps,
                        force_reinstall=force_reinstall,
                        mods_cache_dir=mods_cache_dir,
                        cf_api_key=cf_api_key,
                    )
                except Exception as exc:
                    print(f"  [ERROR] Failed to install {item['title']}: {exc}")


# ============================================================
# INTERACTIVE PROMPT HELPERS (USED BY WIZARD, EULA & CLI)
# ============================================================

def prompt_value(label: str, default: str | None = None) -> str | None:
    """Prompts for a string value in the terminal, returning default on empty Enter."""
    shown = default if (default is not None and default != "") else "none"
    try:
        raw = input(f"  {label} [{shown}]: ").strip()
    except EOFError:
        return default
    if not raw:
        return default
    return strip_quotes(raw)


def prompt_yes_no(label: str, default: bool = False) -> bool:
    """Prompts for a yes/no confirmation with a clear [Y/n] or [y/N] indicator."""
    hint = "Y/n" if default else "y/N"
    try:
        raw = input(f"  {label} [{hint}]: ").strip().lower()
    except EOFError:
        return default
    if not raw:
        return default
    return raw in ("y", "yes", "1", "true")


def prompt_choice(label: str, choices: tuple[str, ...], default: str) -> str:
    """Prompts until the user enters one of choices (or Enter for default)."""
    opts = "/".join(choices)
    while True:
        val = (prompt_value(f"{label} ({opts})", default) or default).lower()
        if val in choices:
            return val
        print(f"  Invalid choice '{val}'. Choose one of: {', '.join(choices)}.")


# ============================================================
# CLI COLOR STYLING & SAVED PROFILES STORE (STEP 5)
# ============================================================

_COLOR_ENABLED = False


def init_cli_color(no_color: bool = False) -> bool:
    """Enables ANSI terminal colors when stdout is a TTY (including Windows VT100)."""
    global _COLOR_ENABLED
    if no_color or os.environ.get("NO_COLOR") or not sys.stdout.isatty():
        _COLOR_ENABLED = False
        return False
    if get_os_name() == "windows":
        try:
            import ctypes
            kernel32 = ctypes.windll.kernel32  # type: ignore[attr-defined]
            handle = kernel32.GetStdHandle(-11)  # STD_OUTPUT_HANDLE
            mode = ctypes.c_uint32()
            if kernel32.GetConsoleMode(handle, ctypes.byref(mode)):
                kernel32.SetConsoleMode(handle, mode.value | 0x0004)
        except Exception:
            pass
    _COLOR_ENABLED = True
    return True


def style_text(text: str, code: str) -> str:
    """Wraps text in an ANSI SGR escape code if CLI colors are enabled."""
    if not _COLOR_ENABLED:
        return text
    return f"\033[{code}m{text}\033[0m"


def _profiles_store_path(meta_dir: Path) -> Path:
    """Uses a dedicated JSON file so Mojang's launcher_profiles.json is never touched."""
    return meta_dir / "launcher_profiles_cli.json"


def load_saved_profiles(meta_dir: Path) -> dict[str, dict]:
    """Loads named client/server instance profiles from `<meta_dir>/launcher_profiles_cli.json`."""
    path = _profiles_store_path(meta_dir)
    if not path.is_file():
        return {}
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        return data if isinstance(data, dict) else {}
    except Exception:
        return {}


def save_saved_profiles(meta_dir: Path, profiles: dict[str, dict]) -> None:
    """Persists named client/server instance profiles atomically."""
    meta_dir.mkdir(parents=True, exist_ok=True)
    path = _profiles_store_path(meta_dir)
    tmp = path.with_suffix(".json.part")
    tmp.write_text(json.dumps(profiles, indent=2), encoding="utf-8")
    os.replace(tmp, path)


def get_saved_profile(meta_dir: Path, name: str) -> dict | None:
    """Looks up a saved profile by exact or case-insensitive name."""
    profiles = load_saved_profiles(meta_dir)
    if name in profiles:
        return profiles[name]
    low = name.lower()
    for k, v in profiles.items():
        if k.lower() == low:
            return v
    return None


def _dir_size_and_count(root: Path) -> tuple[int, int]:
    """Returns (total_bytes, file_count) for a directory tree safely."""
    total = 0
    count = 0
    if not root.is_dir():
        return 0, 0
    for p in root.rglob("*"):
        if p.is_file():
            count += 1
            try:
                total += p.stat().st_size
            except OSError:
                pass
    return total, count


def format_bytes(num: int) -> str:
    """Formats a byte count into human-readable units."""
    val = float(max(0, num))
    for unit in ("B", "KB", "MB", "GB", "TB"):
        if val < 1024.0 or unit == "TB":
            return f"{val:.1f} {unit}"
        val /= 1024.0
    return f"{val:.1f} TB"


# ============================================================
# STEP 5 CLI SUBCOMMAND HANDLERS
# ============================================================

def _fetch_loader_versions(kind: str, mc_version: str | None = None, limit: int = 20) -> list[str]:
    """Fetches recent available versions for mc, fabric, quilt, forge, neoforge, or paper."""
    kind = kind.lower()
    if kind in ("mc", "minecraft", "vanilla"):
        manifest = get_json(MOJANG_MANIFEST_URL, quiet=True)
        vers = [
            f"{v['id']} ({v.get('type', '?')})"
            for v in (manifest.get("versions") or [])
            if v.get("type") == "release"
        ]
        return vers[:limit]

    if kind == "fabric":
        mc = resolve_mc_version(mc_version)
        entries = get_json(f"{FABRIC_META_URL}/{mc}", quiet=True)
        return [
            f"{e['loader']['version']}" + (" [stable]" if e["loader"].get("stable") else "")
            for e in entries[:limit]
            if e.get("loader")
        ]

    if kind == "quilt":
        mc = resolve_mc_version(mc_version)
        entries = get_json(f"{QUILT_META_URL}/{mc}", quiet=True)
        return [str(e["loader"]["version"]) for e in entries[:limit] if e.get("loader")]

    if kind == "forge":
        promos = (get_json(FORGE_PROMOS_URL, quiet=True).get("promos") or {})
        if mc_version:
            return [f"{k}: {v}" for k, v in promos.items() if k.startswith(f"{mc_version}-")]
        items = sorted(promos.items(), reverse=True)
        return [f"{k}: {v}" for k, v in items[:limit]]

    if kind == "neoforge":
        vers = list((get_json(NEOFORGE_VERSIONS_URL, quiet=True).get("versions") or []))
        if mc_version:
            parts = mc_version.split(".")
            pref = f"{parts[1]}.{parts[2] if len(parts) > 2 else '0'}." if len(parts) >= 2 and parts[0] == "1" else f"{mc_version}."
            vers = [v for v in vers if v.startswith(pref)]
        vers.sort(key=version_sort_key, reverse=True)
        return vers[:limit]

    if kind == "paper":
        if mc_version:
            try:
                builds = get_json(f"{PAPER_FILL_V3_URL}/versions/{mc_version}/builds", quiet=True)
                if isinstance(builds, list):
                    builds.sort(key=lambda b: int(b.get("id", 0)), reverse=True)
                    return [
                        f"build {b['id']} ({b.get('channel', 'DEFAULT')})"
                        for b in builds[:limit]
                    ]
            except Exception:
                v2 = get_json(f"{PAPER_API_V2_URL}/versions/{mc_version}/builds", quiet=True)
                blds = list(reversed(v2.get("builds") or []))
                return [f"build {b['build']} ({b.get('channel', 'default')})" for b in blds[:limit]]
        v2_proj = get_json(PAPER_API_V2_URL, quiet=True)
        vers = list(reversed(v2_proj.get("versions") or []))
        return vers[:limit]

    raise RuntimeError(
        f"Unsupported versions target '{kind}'. "
        "Choose one of: mc, fabric, quilt, forge, neoforge, paper."
    )


def run_doctor(meta_dir: Path, mods_cache_dir: Path) -> int:
    """Prints a diagnostic summary of Python, OS, Java runtimes, Git, tunnels, and caches."""
    print()
    print(style_text("=" * 64, "1;36"))
    print(style_text(f" Minecraft Launcher Doctor (v{LAUNCHER_VERSION})", "1;36"))
    print(style_text("=" * 64, "1;36"))
    print(f"  Python         : {sys.version.split()[0]} ({sys.executable})")
    print(f"  Platform       : {platform.system()} {platform.release()} ({get_os_name()}/{get_os_arch()})")
    print(f"  Meta Dir       : {meta_dir} ({'exists' if meta_dir.is_dir() else 'will create'})")
    print(f"  Mods Cache     : {mods_cache_dir} ({'exists' if mods_cache_dir.is_dir() else 'empty'})")

    # Check Java 8, 17, 21
    for jver in (21, 17, 8):
        found = find_existing_java(meta_dir, jver)
        if found:
            print(f"  Java {jver:<2}        : {style_text('OK', '32')} ({found[1]} -> {found[0]})")
        else:
            print(f"  Java {jver:<2}        : {style_text('Not installed', '33')} (auto-downloads Adoptium when needed)")

    # Check optional TUI library
    try:
        import blessed  # type: ignore[import-not-found]
        print(f"  TUI (blessed)  : {style_text('Installed', '32')} ({getattr(blessed, '__version__', 'ok')})")
    except Exception:
        print(f"  TUI (blessed)  : {style_text('Not installed', '33')} (pure-stdlib ANSI fallback ready)")

    # Check optional pygame GUI & built-in tkinter fallback
    try:
        os.environ.setdefault("PYGAME_HIDE_SUPPORT_PROMPT", "1")
        import pygame  # type: ignore[import-not-found]
        print(f"  GUI (pygame)   : {style_text('Installed', '32')} ({getattr(pygame, '__version__', 'ok')})")
    except Exception:
        print(f"  GUI (pygame)   : {style_text('Not installed', '33')} (will fall back to built-in tkinter)")
    try:
        import tkinter  # noqa: F401
        print(f"  GUI (tkinter)  : {style_text('Available', '32')} (stdlib fallback ready)")
    except Exception:
        print(f"  GUI (tkinter)  : {style_text('Unavailable', '33')} (use `tui` or CLI)")

    # Check Git & Tunnel tools
    git_exe = _find_git_executable()
    print(f"  Git (Spigot)   : {style_text('OK', '32') + f' ({git_exe})' if git_exe else style_text('Not found', '33')}")
    for tool in ("bore", "playit", "ngrok", "cloudflared", "ssh"):
        found_t = shutil.which(tool)
        if not found_t and tool in ("bore", "playit"):
            local_t = meta_dir / "tools" / tool
            if local_t.is_dir() and any(local_t.rglob(f"{tool}*")):
                found_t = str(local_t)
        status = style_text(f"OK ({found_t})", "32") if found_t else "not on PATH"
        print(f"  Tunnel {tool:<11}: {status}")

    # Auth cache status
    auth_file = meta_dir / "auth_cache.json"
    if auth_file.is_file():
        try:
            adata = json.loads(auth_file.read_text(encoding="utf-8"))
            valid = adata.get("expires_at", 0) > time.time() + 60
            st = style_text("valid", "32") if valid else style_text("expired (will auto-refresh)", "33")
            print(f"  MS Auth Cache  : {adata.get('username', '?')} ({st})")
        except Exception:
            print("  MS Auth Cache  : unreadable")
    else:
        print("  MS Auth Cache  : not signed in")

    # Local launcher meta dirs
    meta_dirs = get_launcher_meta_search_dirs(meta_dir)
    print(f"  Local Meta Dirs: {len(meta_dirs)} detected")
    for lbl, p in meta_dirs:
        print(f"    - {lbl}: {p}")

    # Saved profiles count
    profs = load_saved_profiles(meta_dir)
    print(f"  Saved Profiles : {len(profs)}")
    print("=" * 64)
    return 0


def run_interactive_wizard(
    meta_dir: Path,
    mods_cache_dir: Path,
    cf_api_key: str | None = None,
) -> int:
    """No-args step-by-step interactive wizard for client, server, search, TUI, or GUI."""
    print()
    print("=" * 60)
    print(f" Interactive Minecraft Launcher Wizard (v{LAUNCHER_VERSION})")
    print("=" * 60)
    action = prompt_choice(
        "Action",
        ("client", "server", "search", "tui", "gui", "webui"),
        "client",
    )
    if action == "tui":
        return run_tui(meta_dir=meta_dir, mods_cache_dir=mods_cache_dir, cf_api_key=cf_api_key)
    if action == "gui":
        return run_gui(meta_dir=meta_dir, mods_cache_dir=mods_cache_dir, cf_api_key=cf_api_key)
    if action == "webui":
        return run_webui(meta_dir=meta_dir, mods_cache_dir=mods_cache_dir, cf_api_key=cf_api_key)

    if action == "search":
        q = prompt_value("Search query (blank to browse)", "") or ""
        is_srv = prompt_yes_no("Search for a server?", default=False)
        inst_dir = resolve_path(
            prompt_value(
                "Target instance directory",
                str(DEFAULT_SERVER_DIR if is_srv else DEFAULT_MC_DIR),
            )
            or str(DEFAULT_SERVER_DIR if is_srv else DEFAULT_MC_DIR)
        )
        ctype = prompt_choice("Content type", CONTENT_TYPES, "plugin" if is_srv else "auto")
        mc_v = prompt_value("Minecraft version (or 'none')", DEFAULT_MC_VERSION)
        if mc_v and mc_v.lower() == "none":
            mc_v = None
        ld = prompt_value("Loader (or 'none')", DEFAULT_SERVER_LOADER if is_srv else DEFAULT_CLIENT_LOADER)
        if ld and ld.lower() == "none":
            ld = None
        return run_interactive_search(
            query=q,
            instance_dir=inst_dir,
            content_type=ctype,
            mc_version=mc_v,
            loader=ld,
            is_server=is_srv,
            mods_cache_dir=mods_cache_dir,
            cf_api_key=cf_api_key,
        )

    is_server = action == "server"
    base_default = str(DEFAULT_SERVER_DIR if is_server else DEFAULT_MC_DIR)
    target_dir = resolve_path(
        prompt_value("Server directory" if is_server else "Game/profile directory", base_default)
        or base_default
    )
    chosen_meta = resolve_path(
        prompt_value("Shared meta directory", str(meta_dir)) or str(meta_dir)
    )

    modpack_src = prompt_value("Modpack path or URL (.mrpack/.zip, optional)", "none")
    if modpack_src and modpack_src.lower() == "none":
        modpack_src = None

    extracted_mc: str | None = None
    extracted_loader: str | None = None
    extracted_loader_ver: str | None = None
    cached_pack_path: Path | None = None
    cached_pack_temp = False

    if modpack_src:
        try:
            pack_info, cached_pack_path, cached_pack_temp = inspect_modpack_source(modpack_src)
            print(f"  Detected {pack_info['format_label']}: {pack_info['name']}")
            print(
                f"    MC: {pack_info.get('mc_version') or '?'} | "
                f"Loader: {pack_info.get('loader') or '?'} "
                f"({pack_info.get('loader_version') or 'latest'})"
            )
            if prompt_yes_no("Use extracted modpack version & loader?", default=True):
                extracted_mc = pack_info.get("mc_version")
                extracted_loader = pack_info.get("loader")
                extracted_loader_ver = pack_info.get("loader_version")
        except Exception as exc:
            print(f"  [WARN] Could not pre-inspect modpack: {exc}")

    try:
        loaders_tuple = SERVER_LOADERS if is_server else CLIENT_LOADERS
        default_ld = extracted_loader if (extracted_loader in loaders_tuple) else (
            DEFAULT_SERVER_LOADER if is_server else DEFAULT_CLIENT_LOADER
        )
        loader = extracted_loader if (extracted_loader in loaders_tuple) else prompt_choice(
            "Server loader" if is_server else "Client loader",
            loaders_tuple,
            default_ld,
        )
        mc_ver = extracted_mc or prompt_value("Minecraft version", DEFAULT_MC_VERSION) or DEFAULT_MC_VERSION
        loader_ver = extracted_loader_ver
        if not loader_ver and loader not in ("vanilla", "spigot", "custom"):
            lv_in = prompt_value(f"{loader} version (Enter = latest)", "latest")
            loader_ver = None if (not lv_in or lv_in.lower() == "latest") else lv_in

        custom_path: str | None = None
        if loader == "custom":
            custom_path = prompt_value("Custom file/directory path", "")

        arclight_ld: str | None = None
        if is_server and loader == "arclight":
            arclight_ld = prompt_choice("Arclight mod loader flavor", ARCLIGHT_MOD_LOADERS, "fabric")

        min_mem = prompt_value("Min memory (-Xms)", MIN_MEMORY) or MIN_MEMORY
        max_mem = prompt_value("Max memory (-Xmx)", MAX_MEMORY) or MAX_MEMORY

        if modpack_src:
            install_modpack(
                modpack_src,
                target_dir,
                cf_api_key=cf_api_key,
                cached_archive=cached_pack_path,
                mods_cache_dir=mods_cache_dir,
                side="server" if is_server else "client",
            )

        if is_server:
            port_str = prompt_value("Server port", str(DEFAULT_SERVER_PORT)) or str(DEFAULT_SERVER_PORT)
            srv_port = int(port_str) if port_str.isdigit() else DEFAULT_SERVER_PORT
            do_pf = prompt_yes_no("Enable automatic UPnP/NAT-PMP port forwarding?", default=False)
            do_tun = prompt_yes_no("Enable port tunneling?", default=False)
            tun_prov = (
                prompt_choice("Tunnel provider", TUNNEL_PROVIDERS, "playit") if do_tun else None
            )
            tun_target = (
                prompt_value("Tunnel target (optional)", "none") if tun_prov in ("ssh", "bore") else None
            )
            if tun_target and tun_target.lower() == "none":
                tun_target = None
            return build_and_launch_server(
                meta_dir=chosen_meta,
                server_dir=target_dir,
                loader=loader,
                mc_version=mc_ver,
                loader_version=loader_ver,
                arclight_loader=arclight_ld,
                custom_path=custom_path,
                java_path=None,
                min_memory=min_mem,
                max_memory=max_mem,
                extra_jvm_args=[],
                extra_server_args=[],
                accept_eula=False,
                server_port=srv_port,
                port_forward=do_pf,
                tunnel=tun_prov,
                tunnel_target=tun_target,
            )

        offline_name = prompt_value("Offline username (Enter = Microsoft sign-in)", "none")
        if offline_name and offline_name.lower() != "none":
            auth = {
                "username": offline_name,
                "uuid": uuid.uuid3(uuid.NAMESPACE_DNS, f"OfflinePlayer:{offline_name}").hex,
                "access_token": "0",
                "user_type": "legacy",
            }
        else:
            auth = authenticate(chosen_meta, client_id=DEFAULT_MS_CLIENT_ID)

        return build_and_launch_client(
            meta_dir=chosen_meta,
            profile_dir=target_dir,
            loader=loader,
            mc_version=mc_ver,
            loader_version=loader_ver,
            custom_path=custom_path,
            custom_main_class=None,
            java_path=None,
            username=auth["username"],
            player_uuid=auth["uuid"],
            access_token=auth["access_token"],
            user_type=auth.get("user_type", "msa"),
            min_memory=min_mem,
            max_memory=max_mem,
            extra_jvm_args=[],
            extra_game_args=[],
        )
    finally:
        if cached_pack_temp and cached_pack_path and cached_pack_path.exists():
            cached_pack_path.unlink(missing_ok=True)


# ============================================================
# STEP 6: INTERACTIVE FULL-SCREEN TUI (blessed + STDLIB FALLBACK)
# ============================================================

class _KeyEvent:
    """Normalized keystroke event shared between blessed and pure-stdlib backends."""

    def __init__(self, text: str = "", name: str | None = None) -> None:
        self.text = text
        self.name = name

    @property
    def is_sequence(self) -> bool:
        return self.name is not None

    def __str__(self) -> str:
        return self.text


class _StdlibTerminal:
    """
    Zero-dependency cross-platform terminal backend for the TUI:
      - Windows: msvcrt + VT100 console mode via ctypes
      - macOS/Linux: termios + tty + select
    """

    backend_name = "stdlib"

    def __init__(self) -> None:
        self._is_win = get_os_name() == "windows"
        self._orig_termios = None
        self._fd = None

    @property
    def width(self) -> int:
        try:
            return max(40, shutil.get_terminal_size((100, 30)).columns)
        except OSError:
            return 100

    @property
    def height(self) -> int:
        try:
            return max(16, shutil.get_terminal_size((100, 30)).lines)
        except OSError:
            return 30

    def enter(self) -> None:
        if self._is_win:
            init_cli_color(no_color=False)
        else:
            import termios
            import tty
            self._fd = sys.stdin.fileno()
            self._orig_termios = termios.tcgetattr(self._fd)
            tty.setcbreak(self._fd)
        sys.stdout.write("\x1b[?1049h\x1b[?25l\x1b[2J\x1b[H")
        sys.stdout.flush()

    def exit(self) -> None:
        sys.stdout.write("\x1b[0m\x1b[?25h\x1b[?1049l")
        sys.stdout.flush()
        if not self._is_win and self._orig_termios is not None and self._fd is not None:
            import termios
            try:
                termios.tcsetattr(self._fd, termios.TCSADRAIN, self._orig_termios)
            except Exception:
                pass
            self._orig_termios = None

    def read_key(self, timeout: float | None = 0.25) -> _KeyEvent | None:
        if self._is_win:
            import msvcrt
            deadline = None if timeout is None else (time.monotonic() + timeout)
            while True:
                if msvcrt.kbhit():
                    ch = msvcrt.getwch()
                    if ch in ("\x00", "\xe0"):
                        code = msvcrt.getwch()
                        mapping = {
                            "H": "KEY_UP",
                            "P": "KEY_DOWN",
                            "K": "KEY_LEFT",
                            "M": "KEY_RIGHT",
                            "I": "KEY_PGUP",
                            "Q": "KEY_PGDOWN",
                            "G": "KEY_HOME",
                            "O": "KEY_END",
                            "S": "KEY_DELETE",
                        }
                        return _KeyEvent("", mapping.get(code, f"KEY_EXT_{ord(code)}"))
                    if ch in ("\r", "\n"):
                        return _KeyEvent("\n", "KEY_ENTER")
                    if ch == "\x08":
                        return _KeyEvent("", "KEY_BACKSPACE")
                    if ch == "\t":
                        return _KeyEvent("\t", "KEY_TAB")
                    if ch == "\x1b":
                        return _KeyEvent("", "KEY_ESCAPE")
                    if ch == "\x03":
                        raise KeyboardInterrupt
                    return _KeyEvent(ch, None)
                if deadline is not None and time.monotonic() >= deadline:
                    return None
                time.sleep(0.015)

        import select
        assert self._fd is not None
        rlist, _, _ = select.select([self._fd], [], [], timeout)
        if not rlist:
            return None
        b = os.read(self._fd, 1)
        if not b:
            return None
        if b == b"\x03":
            raise KeyboardInterrupt
        if b in (b"\r", b"\n"):
            return _KeyEvent("\n", "KEY_ENTER")
        if b in (b"\x7f", b"\x08"):
            return _KeyEvent("", "KEY_BACKSPACE")
        if b == b"\t":
            return _KeyEvent("\t", "KEY_TAB")
        if b == b"\x1b":
            # Read escape sequence if more bytes follow immediately
            seq = b""
            while True:
                r2, _, _ = select.select([self._fd], [], [], 0.02)
                if not r2:
                    break
                seq += os.read(self._fd, 1)
                if len(seq) >= 6:
                    break
            seq_map = {
                b"[A": "KEY_UP",
                b"[B": "KEY_DOWN",
                b"[C": "KEY_RIGHT",
                b"[D": "KEY_LEFT",
                b"[Z": "KEY_BTAB",
                b"[5~": "KEY_PGUP",
                b"[6~": "KEY_PGDOWN",
                b"[3~": "KEY_DELETE",
                b"[H": "KEY_HOME",
                b"[F": "KEY_END",
                b"OA": "KEY_UP",
                b"OB": "KEY_DOWN",
                b"OC": "KEY_RIGHT",
                b"OD": "KEY_LEFT",
            }
            if not seq:
                return _KeyEvent("", "KEY_ESCAPE")
            return _KeyEvent("", seq_map.get(seq, "KEY_UNKNOWN"))

        # Decode UTF-8 multi-byte character if needed
        raw = b
        if raw[0] >= 0xC0:
            needed = 1 if raw[0] < 0xE0 else (2 if raw[0] < 0xF0 else 3)
            for _ in range(needed):
                r3, _, _ = select.select([self._fd], [], [], 0.02)
                if not r3:
                    break
                raw += os.read(self._fd, 1)
        return _KeyEvent(raw.decode("utf-8", errors="replace"), None)


class _BlessedTerminalAdapter:
    """Thin adapter around `blessed.Terminal` exposing the same interface as _StdlibTerminal."""

    backend_name = "blessed"

    def __init__(self, term) -> None:
        self._term = term
        self._ctx_stack: list = []

    @property
    def width(self) -> int:
        return max(40, int(self._term.width or 100))

    @property
    def height(self) -> int:
        return max(16, int(self._term.height or 30))

    def enter(self) -> None:
        if get_os_name() == "windows":
            init_cli_color(no_color=False)
        for ctx in (self._term.fullscreen(), self._term.cbreak(), self._term.hidden_cursor()):
            ctx.__enter__()
            self._ctx_stack.append(ctx)
        sys.stdout.write("\x1b[2J\x1b[H")
        sys.stdout.flush()

    def exit(self) -> None:
        sys.stdout.write("\x1b[0m")
        sys.stdout.flush()
        while self._ctx_stack:
            ctx = self._ctx_stack.pop()
            try:
                ctx.__exit__(None, None, None)
            except Exception:
                pass

    def read_key(self, timeout: float | None = 0.25) -> _KeyEvent | None:
        k = self._term.inkey(timeout=timeout)
        if not k:
            return None
        if k.name:
            return _KeyEvent(str(k), k.name)
        s = str(k)
        if s in ("\r", "\n"):
            return _KeyEvent("\n", "KEY_ENTER")
        if s == "\t":
            return _KeyEvent("\t", "KEY_TAB")
        if s == "\x1b":
            return _KeyEvent("", "KEY_ESCAPE")
        if s in ("\x7f", "\x08"):
            return _KeyEvent("", "KEY_BACKSPACE")
        return _KeyEvent(s, None)


def _create_tui_backend(force_stdlib: bool = False):
    """Creates a blessed backend if available (unless force_stdlib), else pure-stdlib."""
    if not force_stdlib:
        try:
            import blessed  # type: ignore[import-not-found]
            return _BlessedTerminalAdapter(blessed.Terminal())
        except Exception:
            pass
    return _StdlibTerminal()


class LauncherTUI:
    """
    Full-screen interactive Terminal UI with 5 tabs:
      1: Profiles        - Create/edit/delete/launch saved client & server instances
      2: Search          - Multi-source search, filters, Modrinth-style Info modal & install
      3: Installed       - Manage tracked content in active profile
      4: Modpacks        - Inspect, install, or create profiles from modpacks
      5: Account & Tools - Microsoft auth, cache cleanup, and environment diagnostics

    Uses flicker-free atomic ANSI line rendering with a 1-column right-edge margin so
    Windows PowerShell / Windows Terminal never auto-wrap and merge adjacent rows.
    """

    TABS = ("1:Profiles", "2:Search", "3:Installed", "4:Modpacks", "5:Account & Tools")

    def __init__(
        self,
        backend,
        meta_dir: Path,
        mods_cache_dir: Path,
        cf_api_key: str | None = None,
    ) -> None:
        self.term = backend
        self.meta_dir = meta_dir
        self.mods_cache_dir = mods_cache_dir
        self.cf_api_key = cf_api_key

        self.tab = 0
        self.status_msg = "Welcome! Use 1-5 or Tab to switch views, ? for help, q to quit."
        self.running = True

        # Profiles state
        self.profiles: dict[str, dict] = load_saved_profiles(meta_dir)
        self.profile_names: list[str] = sorted(self.profiles.keys())
        self.profile_idx = 0
        self.active_profile_name: str | None = self.profile_names[0] if self.profile_names else None

        # Search state
        self.search_query = ""
        self.search_type = "auto"
        self.search_source = "auto"
        self.search_sort = "downloads"
        self.search_mc: str | None = None
        self.search_loader: str | None = None
        self.search_page = 1
        self.search_results: list[dict] = []
        self.search_warnings: list[str] = []
        self.search_idx = 0
        self._sync_search_context_from_active()

        # Installed tab state
        self.installed_items: list[dict] = []
        self.installed_idx = 0

        # Modpack tab state
        self.modpack_source: str | None = None
        self.modpack_info: dict | None = None

        # Diagnostics cache
        self.diag_lines: list[str] = []
        self._refresh_installed()
        self._refresh_diagnostics()

    def _active_profile(self) -> dict | None:
        if self.active_profile_name and self.active_profile_name in self.profiles:
            return self.profiles[self.active_profile_name]
        if self.profile_names:
            self.active_profile_name = self.profile_names[0]
            return self.profiles[self.active_profile_name]
        return None

    def _active_instance_dir(self) -> Path:
        prof = self._active_profile()
        if prof and prof.get("dir"):
            return resolve_path(prof["dir"])
        return self.meta_dir

    def _sync_search_context_from_active(self) -> None:
        prof = self._active_profile()
        if prof:
            self.search_mc = prof.get("mc_version") or DEFAULT_MC_VERSION
            self.search_loader = prof.get("loader") or DEFAULT_CLIENT_LOADER
        else:
            self.search_mc = DEFAULT_MC_VERSION
            self.search_loader = DEFAULT_CLIENT_LOADER

    def _reload_profiles(self, select_name: str | None = None) -> None:
        self.profiles = load_saved_profiles(self.meta_dir)
        self.profile_names = sorted(self.profiles.keys())
        if select_name and select_name in self.profiles:
            self.active_profile_name = select_name
            self.profile_idx = self.profile_names.index(select_name)
        elif self.active_profile_name in self.profiles:
            self.profile_idx = self.profile_names.index(self.active_profile_name)
        elif self.profile_names:
            self.profile_idx = min(self.profile_idx, len(self.profile_names) - 1)
            self.active_profile_name = self.profile_names[self.profile_idx]
        else:
            self.profile_idx = 0
            self.active_profile_name = None
        self._sync_search_context_from_active()
        self._refresh_installed()

    def _refresh_installed(self) -> None:
        self.installed_items = load_installed_manifest(self._active_instance_dir())
        if self.installed_items:
            self.installed_idx = min(self.installed_idx, len(self.installed_items) - 1)
        else:
            self.installed_idx = 0

    def _refresh_diagnostics(self) -> None:
        lines: list[str] = []
        auth_file = self.meta_dir / "auth_cache.json"
        if auth_file.is_file():
            try:
                ad = json.loads(auth_file.read_text(encoding="utf-8"))
                valid = ad.get("expires_at", 0) > time.time() + 60
                lines.append(
                    f"Microsoft Account : {ad.get('username', '?')} "
                    f"({'Active' if valid else 'Expired - will auto-refresh'})"
                )
            except Exception:
                lines.append("Microsoft Account : Cache unreadable")
        else:
            lines.append("Microsoft Account : Not signed in (press 'l' to sign in)")

        mc_sz, mc_cnt = _dir_size_and_count(self.mods_cache_dir)
        lines.append(
            f"Mods Cache        : {self.mods_cache_dir} ({mc_cnt} files, {format_bytes(mc_sz)})"
        )
        lines.append(f"Meta Directory    : {self.meta_dir}")
        for jv in (21, 17, 8):
            found = find_existing_java(self.meta_dir, jv)
            lines.append(
                f"Java {jv:<2}           : "
                + (f"Found ({found[1]} -> {found[0]})" if found else "Auto-download on demand")
            )
        git_exe = _find_git_executable()
        lines.append(f"Git (Spigot)      : {git_exe or 'Not found'}")
        lines.append(
            f"Platform / Python : {get_os_name()}/{get_os_arch()} | Python {sys.version.split()[0]}"
        )
        self.diag_lines = lines

    # ---- Atomic flicker-free rendering engine ----

    def _draw_frame(self, overlay: list[tuple[int, int, str, str]] | None = None) -> None:
        """
        Renders the entire screen (plus optional modal overlay) into one buffered ANSI
        write using exact 1-based cursor positioning and a 1-column right-edge margin
        so lines never auto-wrap on Windows terminals.
        """
        w = self.term.width
        h = self.term.height
        # Keep 1 column spare at the right edge to prevent Windows terminal pending-wrap
        safe_w = max(20, w - 1)

        # Each row is (text, ansi_style)
        rows: list[tuple[str, str]] = [("", "0") for _ in range(h)]

        # Row 0: Header banner
        prof = self._active_profile()
        active_desc = (
            f"Active: {self.active_profile_name} ({prof.get('loader', '?')}/{prof.get('mc_version', '?')})"
            if prof
            else "Active: (none - press 'n' to create)"
        )
        header_txt = f" MINECRAFT LAUNCHER TUI v{LAUNCHER_VERSION} [{self.term.backend_name}]  |  {active_desc}"
        rows[0] = (_fit_display(header_txt, safe_w, pad=True), "1;97;44")

        # Row 1: Tab bar (rendered specially with per-tab highlight)
        tab_bar_ansi = self._build_tab_bar_ansi(safe_w)

        # Row 2: Divider
        rows[2] = ("-" * safe_w, "90")

        # Body area: rows 3 .. h-3
        body_top = 3
        body_bottom = max(body_top + 1, h - 2)
        body_rows = self._render_active_tab_rows(safe_w, body_bottom - body_top)
        for i in range(body_bottom - body_top):
            if i < len(body_rows):
                txt, st = body_rows[i]
                rows[body_top + i] = (_fit_display(txt, safe_w, pad=True), st)
            else:
                rows[body_top + i] = (" " * safe_w, "0")

        # Status bar & footer hints
        if h >= 5:
            rows[h - 2] = (_fit_display(f" {self.status_msg}", safe_w, pad=True), "30;47")
            rows[h - 1] = (_fit_display(f" {self._footer_hints()}", safe_w, pad=True), "96")

        # Build single atomic write buffer with synchronized-update markers
        buf: list[str] = ["\x1b[?2026h\x1b[?25l"]
        for r_idx in range(h):
            buf.append(f"\x1b[{r_idx + 1};1H")
            if r_idx == 1:
                buf.append(tab_bar_ansi)
                buf.append("\x1b[0m\x1b[K")
            else:
                txt, st = rows[r_idx]
                buf.append(f"\x1b[{st}m{txt}\x1b[0m\x1b[K")

        # Apply optional modal overlay entries: (row, col, text, ansi_style)
        if overlay:
            for r_idx, c_idx, o_txt, o_st in overlay:
                if 0 <= r_idx < h and 0 <= c_idx < safe_w:
                    clipped = _fit_display(o_txt, safe_w - c_idx, pad=False)
                    buf.append(f"\x1b[{r_idx + 1};{c_idx + 1}H\x1b[{o_st}m{clipped}\x1b[0m")

        buf.append("\x1b[?2026l")
        sys.stdout.write("".join(buf))
        sys.stdout.flush()

    def _build_tab_bar_ansi(self, safe_w: int) -> str:
        parts: list[str] = []
        used = 0
        for idx, label in enumerate(self.TABS):
            chunk = f"  {label}  "
            cw = _display_width(chunk)
            if used + cw > safe_w:
                break
            if idx == self.tab:
                parts.append(f"\x1b[1;30;46m{chunk}\x1b[0m")
            else:
                parts.append(f"\x1b[37m{chunk}\x1b[0m")
            used += cw
        if used < safe_w:
            parts.append(" " * (safe_w - used))
        return "".join(parts)

    def _footer_hints(self) -> str:
        if self.tab == 0:
            return "Enter:Launch | n:New | e:Edit | d:Delete | p:PortFwd | t:Tunnel | a:EULA | o:Offline | ?:Help | q:Quit"
        if self.tab == 1:
            return "/:Query | Enter:Install | i:Info | t:Type | s:Source | o:Sort | v:MC | L:Loader | [/]:Page | q:Quit"
        if self.tab == 2:
            return "a:Install Spec | d:Uninstall | r:Refresh | Tab:Switch Tab | ?:Help | q:Quit"
        if self.tab == 3:
            return "m:Inspect Modpack | i:Install into Active | c:Create Profile from Pack | q:Quit"
        return "l:MS Login | R:Re-auth | x:Logout | c:Clear Mods Cache | C:Clear Installers | r:Refresh | q:Quit"

    def _render_active_tab_rows(self, safe_w: int, body_h: int) -> list[tuple[str, str]]:
        if self.tab == 0:
            return self._render_profiles_tab(safe_w, body_h)
        if self.tab == 1:
            return self._render_search_tab(safe_w, body_h)
        if self.tab == 2:
            return self._render_installed_tab(safe_w, body_h)
        if self.tab == 3:
            return self._render_modpacks_tab(safe_w, body_h)
        return self._render_account_tab(safe_w, body_h)

    def _render_profiles_tab(self, safe_w: int, body_h: int) -> list[tuple[str, str]]:
        out: list[tuple[str, str]] = []
        hdr = (
            f"  {_pad_cell('Name', 18)} {_pad_cell('Side', 7)} {_pad_cell('Loader', 10)} "
            f"{_pad_cell('MC Ver', 10)} {_pad_cell('Memory', 11)} Directory"
        )
        out.append((hdr, "1;33"))
        out.append(("-" * safe_w, "90"))

        if not self.profile_names:
            out.append(("  No saved profiles yet. Press 'n' to create a client or server profile.", "37"))
            return out

        list_h = max(3, body_h - 6)
        start = max(0, self.profile_idx - list_h // 2)
        end = min(len(self.profile_names), start + list_h)

        for idx in range(start, end):
            name = self.profile_names[idx]
            p = self.profiles[name]
            side = "server" if p.get("server") else "client"
            mem = f"{p.get('min_mem', MIN_MEMORY)}-{p.get('max_mem', MAX_MEMORY)}"
            prefix = "> " if idx == self.profile_idx else "  "
            line = (
                f"{prefix}{_pad_cell(name, 18)} {_pad_cell(side, 7)} "
                f"{_pad_cell(p.get('loader', '?'), 10)} {_pad_cell(p.get('mc_version', '?'), 10)} "
                f"{_pad_cell(mem, 11)} {p.get('dir', '')}"
            )
            st = "1;30;42" if idx == self.profile_idx else "0"
            out.append((line, st))

        # Detail footer for selected profile
        while len(out) < max(0, body_h - 4):
            out.append(("", "0"))
        sel = self.profiles[self.profile_names[self.profile_idx]]
        out.append(("-" * safe_w, "90"))
        if sel.get("server"):
            out.append((
                f"  Server Options: Port={sel.get('server_port', DEFAULT_SERVER_PORT)} | "
                f"EULA={'Auto' if sel.get('accept_eula') else 'Prompt'} | "
                f"PortFwd={'ON' if sel.get('port_forward') else 'OFF'} | "
                f"Tunnel={sel.get('tunnel') or 'OFF'}",
                "36",
            ))
        else:
            out.append((
                f"  Client Options: Auth={'Offline (' + sel['offline'] + ')' if sel.get('offline') else 'Microsoft Account'} | "
                f"Loader Ver={sel.get('loader_version') or 'latest'}",
                "36",
            ))
        if sel.get("custom_path"):
            out.append((f"  Custom Path   : {sel['custom_path']}", "37"))
        return out[:body_h]

    def _render_search_tab(self, safe_w: int, body_h: int) -> list[tuple[str, str]]:
        out: list[tuple[str, str]] = []
        bar = (
            f' Query: "{self.search_query}" | Type(t): {self.search_type} | '
            f"Src(s): {self.search_source} | Sort(o): {self.search_sort} | "
            f"MC(v): {self.search_mc or 'any'} | Loader(L): {self.search_loader or 'any'} | "
            f"Pg: {self.search_page}"
        )
        out.append((bar, "1;36"))

        # Adaptive column widths that ALWAYS fit inside safe_w
        fixed_cols = 2 + 3 + 1 + 9 + 1 + 11 + 1 + 16 + 1 + 8 + 1 + 10
        title_w = max(14, safe_w - fixed_cols - 2)
        hdr = (
            f"  {_pad_cell('#', 3, 'right')} {_pad_cell('Source', 9)} {_pad_cell('Type', 11)} "
            f"{_pad_cell('Title', title_w)} {_pad_cell('Author', 16)} "
            f"{_pad_cell('DL/★', 8, 'right')} {_pad_cell('Updated', 10)}"
        )
        out.append((hdr, "1;33"))

        for warn in self.search_warnings[:2]:
            out.append((f"  [WARN] {warn}", "33"))

        detail_h = 4
        list_h = max(3, body_h - len(out) - detail_h)

        if not self.search_results:
            out.append(("  Press '/' to search (or leave blank to browse popular content).", "37"))
        else:
            start = max(0, self.search_idx - list_h // 2)
            end = min(len(self.search_results), start + list_h)
            for idx in range(start, end):
                it = self.search_results[idx]
                dl_lbl = (
                    f"★{format_compact_count(it['follows'])}"
                    if it["source"] == "github"
                    else format_compact_count(it["downloads"])
                )
                prefix = "> " if idx == self.search_idx else "  "
                line = (
                    f"{prefix}{_pad_cell(str(idx + 1), 3, 'right')} "
                    f"{_pad_cell(it['source'], 9)} {_pad_cell(it['content_type'], 11)} "
                    f"{_pad_cell(it['title'], title_w)} {_pad_cell(it['author'], 16)} "
                    f"{_pad_cell(dl_lbl, 8, 'right')} {_pad_cell(it['updated_str'], 10)}"
                )
                st = "1;30;42" if idx == self.search_idx else "0"
                out.append((line, st))

        while len(out) < max(0, body_h - detail_h):
            out.append(("", "0"))

        out.append(("-" * safe_w, "90"))
        if self.search_results and 0 <= self.search_idx < len(self.search_results):
            sel = self.search_results[self.search_idx]
            out.append((f"  Spec: {sel['install_spec']}  |  {sel.get('url', '')}", "36"))
            out.append((f"  Desc: {sel.get('description', '')}", "37"))
        else:
            out.append(("  No result selected.", "90"))
            out.append(("", "0"))
        return out[:body_h]

    def _render_installed_tab(self, safe_w: int, body_h: int) -> list[tuple[str, str]]:
        out: list[tuple[str, str]] = []
        out.append((f"  Instance Directory: {self._active_instance_dir()}", "1;36"))
        hdr = (
            f"  {_pad_cell('#', 3, 'right')} {_pad_cell('Type', 12)} "
            f"{_pad_cell('Title', 28)} {_pad_cell('Source:ID', 24)} Version"
        )
        out.append((hdr, "1;33"))
        out.append(("-" * safe_w, "90"))

        if not self.installed_items:
            out.append(("  No tracked content installed in this profile. Press 'a' or use Search.", "37"))
            return out

        list_h = max(3, body_h - 6)
        start = max(0, self.installed_idx - list_h // 2)
        end = min(len(self.installed_items), start + list_h)
        for idx in range(start, end):
            e = self.installed_items[idx]
            prefix = "> " if idx == self.installed_idx else "  "
            line = (
                f"{prefix}{_pad_cell(str(idx + 1), 3, 'right')} "
                f"{_pad_cell(e.get('content_type', '?'), 12)} "
                f"{_pad_cell(e.get('title', '?'), 28)} "
                f"{_pad_cell(e.get('key', '?'), 24)} {e.get('version', '?')}"
            )
            st = "1;30;42" if idx == self.installed_idx else "0"
            out.append((line, st))

        while len(out) < max(0, body_h - 3):
            out.append(("", "0"))
        sel = self.installed_items[self.installed_idx]
        out.append(("-" * safe_w, "90"))
        out.append((f"  Files: {', '.join(sel.get('files') or [])}", "36"))
        return out[:body_h]

    def _render_modpacks_tab(self, safe_w: int, body_h: int) -> list[tuple[str, str]]:
        out: list[tuple[str, str]] = [
            ("  Supported Modpack Formats: " + ", ".join(SUPPORTED_MODPACK_FORMATS), "1;36"),
            ("-" * safe_w, "90"),
        ]
        if not self.modpack_info:
            out.append(("  No modpack loaded yet.", "37"))
            out.append(("  Press 'm' to inspect a local .mrpack/.zip path or URL.", "37"))
            return out

        info = self.modpack_info
        out.append((f"  Source         : {self.modpack_source}", "37"))
        out.append((f"  Format         : {info.get('format_label', '?')}", "32"))
        out.append((f"  Name           : {info.get('name', '?')} {info.get('version_id', '')}", "1;37"))
        out.append((f"  Minecraft Ver  : {info.get('mc_version') or 'unknown'}", "36"))
        out.append((
            f"  Loader         : {info.get('loader') or 'unknown'} "
            f"({info.get('loader_version') or 'latest'})",
            "36",
        ))
        out.append(("", "0"))
        out.append(("  Actions: [i] Install into active profile  |  [c] Create new profile & install", "33"))
        return out[:body_h]

    def _render_account_tab(self, safe_w: int, body_h: int) -> list[tuple[str, str]]:
        out: list[tuple[str, str]] = [
            ("  Account, Cache & Environment Diagnostics", "1;36"),
            ("-" * safe_w, "90"),
        ]
        for line in self.diag_lines:
            out.append((f"  {line}", "37"))
        out.append(("", "0"))
        out.append(("  [l] Sign in with Microsoft   [R] Force re-auth   [x] Logout", "33"))
        out.append(("  [c] Clear ~/.mcmodscache     [C] Clear installers cache   [r] Refresh", "33"))
        return out[:body_h]

    # ---- Flicker-free modal dialogs (redraw ONLY on keystroke or resize) ----

    def _build_box_overlay(
        self,
        title: str,
        body_lines: list[tuple[str, str]],
        box_w: int | None = None,
    ) -> list[tuple[int, int, str, str]]:
        safe_w = max(24, self.term.width - 1)
        h = self.term.height
        bw = min(safe_w - 4, box_w or min(76, safe_w - 6))
        bw = max(24, bw)
        inner_w = bw - 2
        bh = min(h - 2, len(body_lines) + 2)
        top = max(1, (h - bh) // 2)
        left = max(1, (safe_w - bw) // 2)

        overlay: list[tuple[int, int, str, str]] = []
        title_str = _fit_display(f" {title} ", inner_w - 2, pad=False)
        top_border = "+" + "-" + title_str + "-" * max(0, inner_w - 1 - _display_width(title_str)) + "+"
        overlay.append((top, left, top_border, "1;36;40"))

        max_body = bh - 2
        for i in range(max_body):
            txt, st = body_lines[i] if i < len(body_lines) else ("", "37;40")
            padded = _fit_display(txt, inner_w, pad=True)
            overlay.append((top + 1 + i, left, f"|{padded}|", st))

        overlay.append((top + bh - 1, left, "+" + ("-" * inner_w) + "+", "1;36;40"))
        return overlay

    def _prompt_input(self, title: str, initial: str = "", hint: str = "Enter:OK | Esc:Cancel") -> str | None:
        buf = initial
        last_size = (self.term.width, self.term.height)
        dirty = True
        while True:
            cur_size = (self.term.width, self.term.height)
            if cur_size != last_size:
                last_size = cur_size
                dirty = True
            if dirty:
                safe_w = max(24, cur_size[0] - 1)
                bw = min(74, safe_w - 4)
                vis_w = max(12, bw - 6)
                shown = buf if _display_width(buf) <= vis_w else ("..." + buf[-(vis_w - 3):])
                ov = self._build_box_overlay(
                    title,
                    [
                        ("", "37;40"),
                        (f"  > {shown}_", "1;97;40"),
                        ("", "37;40"),
                        (f"  {hint}", "90;40"),
                    ],
                    box_w=bw,
                )
                self._draw_frame(overlay=ov)
                dirty = False

            ev = self.term.read_key(timeout=0.25)
            if ev is None:
                continue
            if ev.name == "KEY_ESCAPE":
                return None
            if ev.name == "KEY_ENTER":
                return strip_quotes(buf)
            if ev.name == "KEY_BACKSPACE":
                if buf:
                    buf = buf[:-1]
                    dirty = True
            elif not ev.is_sequence and ev.text and ev.text.isprintable():
                buf += ev.text
                dirty = True

    def _prompt_confirm(self, title: str, message: str) -> bool:
        last_size = (self.term.width, self.term.height)
        dirty = True
        while True:
            cur_size = (self.term.width, self.term.height)
            if cur_size != last_size:
                last_size = cur_size
                dirty = True
            if dirty:
                ov = self._build_box_overlay(
                    title,
                    [
                        ("", "37;40"),
                        (f"  {message}", "1;97;40"),
                        ("", "37;40"),
                        ("  [y] Yes   [n / Esc] No", "33;40"),
                    ],
                )
                self._draw_frame(overlay=ov)
                dirty = False

            ev = self.term.read_key(timeout=0.25)
            if ev is None:
                continue
            if ev.name == "KEY_ESCAPE" or ev.text.lower() == "n":
                return False
            if ev.text.lower() == "y" or ev.name == "KEY_ENTER":
                return True

    def _prompt_choice(self, title: str, options: tuple[str, ...], current: str) -> str | None:
        idx = options.index(current) if current in options else 0
        last_size = (self.term.width, self.term.height)
        dirty = True
        while True:
            cur_size = (self.term.width, self.term.height)
            if cur_size != last_size:
                last_size = cur_size
                dirty = True
            if dirty:
                lines: list[tuple[str, str]] = []
                for i, opt in enumerate(options):
                    mark = "> " if i == idx else "  "
                    st = "1;30;46" if i == idx else "37;40"
                    lines.append((f"  {mark}{opt}", st))
                lines.append(("  Up/Down:Select | Enter:OK | Esc:Cancel", "90;40"))
                ov = self._build_box_overlay(title, lines, box_w=46)
                self._draw_frame(overlay=ov)
                dirty = False

            ev = self.term.read_key(timeout=0.25)
            if ev is None:
                continue
            if ev.name == "KEY_ESCAPE":
                return None
            if ev.name == "KEY_ENTER":
                return options[idx]
            if ev.name == "KEY_UP" or ev.text == "k":
                idx = (idx - 1) % len(options)
                dirty = True
            elif ev.name == "KEY_DOWN" or ev.text == "j":
                idx = (idx + 1) % len(options)
                dirty = True

    def _show_text_modal(self, title: str, lines: list[str]) -> None:
        scroll = 0
        last_size = (self.term.width, self.term.height)
        dirty = True
        while True:
            cur_size = (self.term.width, self.term.height)
            if cur_size != last_size:
                last_size = cur_size
                dirty = True
            view_h = max(6, cur_size[1] - 7)
            max_scroll = max(0, len(lines) - view_h)
            scroll = min(scroll, max_scroll)
            if dirty:
                chunk = [(f"  {ln}", "37;40") for ln in lines[scroll : scroll + view_h]]
                chunk.append((f"  Up/Down/PgUp/PgDn:Scroll ({scroll + 1}/{max(1, len(lines))}) | Esc/Enter:Close", "90;40"))
                ov = self._build_box_overlay(title, chunk, box_w=min(88, cur_size[0] - 5))
                self._draw_frame(overlay=ov)
                dirty = False

            ev = self.term.read_key(timeout=0.25)
            if ev is None:
                continue
            if ev.name in ("KEY_ESCAPE", "KEY_ENTER") or ev.text.lower() == "q":
                return
            if ev.name == "KEY_UP" or ev.text == "k":
                if scroll > 0:
                    scroll -= 1
                    dirty = True
            elif ev.name == "KEY_DOWN" or ev.text == "j":
                if scroll < max_scroll:
                    scroll += 1
                    dirty = True
            elif ev.name == "KEY_PGUP":
                scroll = max(0, scroll - view_h)
                dirty = True
            elif ev.name == "KEY_PGDOWN":
                scroll = min(max_scroll, scroll + view_h)
                dirty = True

    def _show_project_info_modal(self, info: dict) -> str | None:
        """
        Modrinth-style interactive project modal with 3 sub-tabs:
          1: Description  |  2: Versions (Enter to install chosen version)  |  3: Links & Details
        Returns an install_spec if the user chooses to install a specific version, else None.
        """
        sub_tab = 0
        scroll = 0
        ver_idx = 0
        versions = info.get("recent_versions") or []
        last_size = (self.term.width, self.term.height)
        dirty = True

        while True:
            cur_size = (self.term.width, self.term.height)
            if cur_size != last_size:
                last_size = cur_size
                dirty = True
            bw = min(96, max(44, cur_size[0] - 5))
            view_h = max(8, cur_size[1] - 9)

            if dirty:
                header_lines: list[tuple[str, str]] = [
                    (
                        f"  {info.get('title', '?')}  |  by {info.get('author') or (info.get('creators') or ['?'])[0]}  |  "
                        f"DL: {format_compact_count(info.get('downloads'))}  |  Follows: {format_compact_count(info.get('follows'))}",
                        "1;97;40",
                    ),
                    (
                        "  " + "   ".join(
                            f"[{lbl}]" if i == sub_tab else f" {lbl} "
                            for i, lbl in enumerate(("1:Description", f"2:Versions ({len(versions)})", "3:Details & Links"))
                        ),
                        "1;36;40",
                    ),
                    ("  " + "-" * (bw - 6), "90;40"),
                ]

                body: list[tuple[str, str]] = []
                if sub_tab == 0:
                    md_src = info.get("body") or info.get("description") or ""
                    wrapped = _markdown_to_lines(md_src, bw - 6)
                    max_scroll = max(0, len(wrapped) - view_h)
                    scroll = min(scroll, max_scroll)
                    for ln in wrapped[scroll : scroll + view_h]:
                        body.append((f"  {ln}", "37;40"))
                elif sub_tab == 1:
                    if not versions:
                        body.append(("  No versions list available for this source.", "37;40"))
                    else:
                        ver_idx = min(ver_idx, len(versions) - 1)
                        list_h = max(4, view_h - 4)
                        start = max(0, ver_idx - list_h // 2)
                        for idx in range(start, min(len(versions), start + list_h)):
                            v = versions[idx]
                            mark = "> " if idx == ver_idx else "  "
                            v_ld = ",".join(v.get("loaders") or []) or "-"
                            v_mc = ",".join((v.get("mc") or [])[-3:]) or "-"
                            row = (
                                f"  {mark}{_pad_cell(str(v.get('version') or '?'), 24)} "
                                f"{_pad_cell(str(v.get('version_type', 'rel')), 8)} "
                                f"{_pad_cell(v_ld, 16)} {_pad_cell(v_mc, 16)} {v.get('date', '-')}"
                            )
                            body.append((row, "1;30;42" if idx == ver_idx else "37;40"))
                        sel_v = versions[ver_idx]
                        body.append(("  " + "-" * (bw - 6), "90;40"))
                        chg = _markdown_to_lines(sel_v.get("changelog") or "(No changelog)", bw - 6)
                        for ln in chg[:3]:
                            body.append((f"  {ln}", "36;40"))
                else:
                    det_lines = [
                        f"Install Spec : {info.get('install_spec', '-')}",
                        f"Type         : {info.get('project_type', '-')}",
                        f"Creators     : {', '.join(info.get('creators') or [info.get('author') or '?'])}",
                        f"Loaders      : {', '.join(info.get('loaders') or ['-'])}",
                        f"MC Versions  : {', '.join((info.get('game_versions') or ['-'])[-12:])}",
                        f"Categories   : {', '.join(str(c) for c in (info.get('categories') or ['-']))}",
                        f"Environment  : client={info.get('client_side', '?')} / server={info.get('server_side', '?')}",
                        f"License      : {info.get('license') or '-'}",
                        f"Published    : {info.get('published') or '-'}   Updated: {info.get('updated') or '-'}",
                        f"Page URL     : {info.get('url') or '-'}",
                    ]
                    for k, u in (info.get("links") or {}).items():
                        det_lines.append(f"Link ({k:<7}): {u}")
                    for ln in det_lines[:view_h]:
                        body.append((f"  {ln}", "37;40"))

                while len(body) < view_h:
                    body.append(("", "37;40"))

                hint = (
                    "  1-3/Tab:Section | Up/Down:Select | Enter:Install Version | Esc:Close"
                    if sub_tab == 1
                    else "  1-3/Tab:Section | Up/Down:Scroll | Enter:Install Latest | Esc:Close"
                )
                ov = self._build_box_overlay(
                    f"Project Info [{info.get('source', '?')}]",
                    header_lines + body + [(hint, "90;40")],
                    box_w=bw,
                )
                self._draw_frame(overlay=ov)
                dirty = False

            ev = self.term.read_key(timeout=0.25)
            if ev is None:
                continue
            if ev.name == "KEY_ESCAPE" or ev.text.lower() == "q":
                return None
            if ev.name == "KEY_TAB":
                sub_tab = (sub_tab + 1) % 3
                scroll = 0
                dirty = True
            elif ev.text in ("1", "2", "3"):
                sub_tab = int(ev.text) - 1
                scroll = 0
                dirty = True
            elif ev.name == "KEY_UP" or ev.text == "k":
                if sub_tab == 1 and versions:
                    ver_idx = (ver_idx - 1) % len(versions)
                elif scroll > 0:
                    scroll -= 1
                dirty = True
            elif ev.name == "KEY_DOWN" or ev.text == "j":
                if sub_tab == 1 and versions:
                    ver_idx = (ver_idx + 1) % len(versions)
                else:
                    scroll += 1
                dirty = True
            elif ev.name == "KEY_ENTER":
                if sub_tab == 1 and versions:
                    return versions[ver_idx].get("install_spec") or info.get("install_spec")
                return info.get("install_spec")

    def _run_suspended(self, fn, pause_after: bool = True) -> None:
        """Temporarily exits the TUI alternate screen to run interactive/launch tasks cleanly."""
        self.term.exit()
        try:
            fn()
        except KeyboardInterrupt:
            print("\n[TUI] Interrupted.")
        except Exception as exc:
            print(f"\n[ERROR] {exc}")
        finally:
            if pause_after:
                try:
                    input("\nPress Enter to return to TUI...")
                except (EOFError, KeyboardInterrupt):
                    pass
            self.term.enter()
            self._reload_profiles(self.active_profile_name)
            self._refresh_diagnostics()

    # ---- Tab action handlers ----

    def _do_search(self) -> None:
        self.status_msg = f'Searching "{self.search_query or "(browse)"}"...'
        self._draw_frame()
        prof = self._active_profile()
        is_srv = bool(prof.get("server")) if prof else False
        try:
            res, warns = search_content(
                query=self.search_query,
                sources_spec=self.search_source,
                content_type=self.search_type,
                mc_version=self.search_mc,
                loader=self.search_loader,
                sort_by=self.search_sort,
                limit=20,
                page=self.search_page,
                is_server=is_srv,
                cf_api_key=self.cf_api_key,
            )
            self.search_results = res
            self.search_warnings = warns
            self.search_idx = 0
            self.status_msg = f"Found {len(res)} result(s) (Page {self.search_page})."
        except Exception as exc:
            self.status_msg = f"Search error: {exc}"

    def _create_or_edit_profile(self, edit_existing: bool = False) -> None:
        existing = self._active_profile() if edit_existing else None
        if edit_existing and not existing:
            self.status_msg = "No profile selected to edit."
            return

        if edit_existing:
            name = self.active_profile_name
            assert name is not None and existing is not None
        else:
            name = self._prompt_input("New Profile Name", "")
            if not name:
                return
            if name in self.profiles:
                self.status_msg = f"Profile '{name}' already exists."
                return

        side = self._prompt_choice(
            "Profile Side",
            ("client", "server"),
            "server" if (existing and existing.get("server")) else "client",
        )
        if not side:
            return
        is_srv = side == "server"
        loaders = SERVER_LOADERS if is_srv else CLIENT_LOADERS
        cur_ld = (existing.get("loader") if existing else None) or (
            DEFAULT_SERVER_LOADER if is_srv else DEFAULT_CLIENT_LOADER
        )
        if cur_ld not in loaders:
            cur_ld = loaders[0]
        loader = self._prompt_choice("Loader", loaders, cur_ld)
        if not loader:
            return
        mc_ver = self._prompt_input(
            "Minecraft Version",
            (existing.get("mc_version") if existing else None) or DEFAULT_MC_VERSION,
        )
        if not mc_ver:
            return
        default_dir = (existing.get("dir") if existing else None) or str(
            (Path.cwd() / ("servers" if is_srv else "instances") / sanitize_filename(name))
        )
        inst_dir = self._prompt_input("Instance Directory", default_dir)
        if not inst_dir:
            return
        max_mem = self._prompt_input(
            "Max Memory (-Xmx)",
            (existing.get("max_mem") if existing else None) or MAX_MEMORY,
        ) or MAX_MEMORY

        custom_path = existing.get("custom_path") if existing else None
        if loader == "custom":
            custom_path = self._prompt_input("Custom Loader Path (.json/.jar/dir)", custom_path or "")

        rec = dict(existing or {})
        rec.update({
            "name": name,
            "server": is_srv,
            "loader": loader,
            "mc_version": mc_ver,
            "dir": str(resolve_path(inst_dir)),
            "min_mem": rec.get("min_mem") or MIN_MEMORY,
            "max_mem": max_mem,
            "custom_path": custom_path,
        })
        self.profiles[name] = rec
        save_saved_profiles(self.meta_dir, self.profiles)
        self._reload_profiles(select_name=name)
        self.status_msg = f"Saved profile '{name}' ({side}/{loader}/{mc_ver})."

    def _launch_active_profile(self) -> None:
        prof = self._active_profile()
        if not prof:
            self.status_msg = "No active profile. Press 'n' to create one."
            return

        def _do_launch() -> None:
            inst_dir = resolve_path(prof["dir"])
            if prof.get("server"):
                build_and_launch_server(
                    meta_dir=self.meta_dir,
                    server_dir=inst_dir,
                    loader=prof.get("loader") or DEFAULT_SERVER_LOADER,
                    mc_version=prof.get("mc_version") or DEFAULT_MC_VERSION,
                    loader_version=prof.get("loader_version"),
                    arclight_loader=prof.get("arclight_loader"),
                    custom_path=prof.get("custom_path"),
                    java_path=prof.get("java_path"),
                    min_memory=prof.get("min_mem") or MIN_MEMORY,
                    max_memory=prof.get("max_mem") or MAX_MEMORY,
                    extra_jvm_args=[],
                    extra_server_args=[],
                    accept_eula=bool(prof.get("accept_eula")),
                    server_port=prof.get("server_port"),
                    port_forward=bool(prof.get("port_forward")),
                    tunnel=prof.get("tunnel"),
                )
            else:
                if prof.get("offline"):
                    off = str(prof["offline"])
                    auth = {
                        "username": off,
                        "uuid": uuid.uuid3(uuid.NAMESPACE_DNS, f"OfflinePlayer:{off}").hex,
                        "access_token": "0",
                        "user_type": "legacy",
                    }
                else:
                    auth = authenticate(self.meta_dir, client_id=DEFAULT_MS_CLIENT_ID)
                build_and_launch_client(
                    meta_dir=self.meta_dir,
                    profile_dir=inst_dir,
                    loader=prof.get("loader") or DEFAULT_CLIENT_LOADER,
                    mc_version=prof.get("mc_version") or DEFAULT_MC_VERSION,
                    loader_version=prof.get("loader_version"),
                    custom_path=prof.get("custom_path"),
                    custom_main_class=None,
                    java_path=prof.get("java_path"),
                    username=auth["username"],
                    player_uuid=auth["uuid"],
                    access_token=auth["access_token"],
                    user_type=auth.get("user_type", "msa"),
                    min_memory=prof.get("min_mem") or MIN_MEMORY,
                    max_memory=prof.get("max_mem") or MAX_MEMORY,
                    extra_jvm_args=[],
                    extra_game_args=[],
                )

        self._run_suspended(_do_launch, pause_after=True)
        self.status_msg = f"Finished running '{self.active_profile_name}'."

    def _install_spec_into_active(self, spec: str, ctype: str = "auto") -> None:
        prof = self._active_profile()
        inst_dir = self._active_instance_dir()
        is_srv = bool(prof.get("server")) if prof else False
        mc_v = self.search_mc or (prof.get("mc_version") if prof else DEFAULT_MC_VERSION)
        ld = self.search_loader or (prof.get("loader") if prof else DEFAULT_CLIENT_LOADER)

        def _do_install() -> None:
            install_content_spec(
                raw_spec=spec,
                instance_dir=inst_dir,
                content_type=ctype,
                mc_version=mc_v,
                loader=ld,
                is_server=is_srv,
                mods_cache_dir=self.mods_cache_dir,
                cf_api_key=self.cf_api_key,
            )

        self._run_suspended(_do_install, pause_after=True)
        self._refresh_installed()
        self.status_msg = f"Installed {spec} into {inst_dir.name}."

    def _handle_key(self, ev: _KeyEvent) -> bool:
        """Handles a single keystroke. Returns True if screen should redraw."""
        ch = ev.text
        name = ev.name

        # Global keys
        if ch == "q":
            self.running = False
            return False
        if ch == "?":
            self._show_text_modal(
                "TUI Keyboard Shortcuts",
                [
                    "Global:",
                    "  1-5 / Tab / Shift-Tab : Switch tabs",
                    "  Up/Down or j/k        : Move selection",
                    "  ?                     : Show this help",
                    "  q                     : Quit TUI",
                    "",
                    "Profiles Tab:",
                    "  Enter                 : Launch selected client or server",
                    "  n / e / d             : New / Edit / Delete profile",
                    "  p / t / a             : Toggle server PortFwd / Tunnel / EULA",
                    "  o                     : Set/clear client offline username",
                    "",
                    "Search Tab:",
                    "  /                     : Enter search query",
                    "  Enter / i             : Install selected / Open Project Info",
                    "  t / s / o / v / L     : Change Type / Source / Sort / MC / Loader",
                    "  [ / ]                 : Previous / Next page",
                ],
            )
            return True
        if name == "KEY_TAB":
            self.tab = (self.tab + 1) % len(self.TABS)
            return True
        if name == "KEY_BTAB":
            self.tab = (self.tab - 1) % len(self.TABS)
            return True
        if ch in ("1", "2", "3", "4", "5"):
            self.tab = int(ch) - 1
            return True

        # Tab 0: Profiles
        if self.tab == 0:
            if (name == "KEY_UP" or ch == "k") and self.profile_names:
                self.profile_idx = (self.profile_idx - 1) % len(self.profile_names)
                self.active_profile_name = self.profile_names[self.profile_idx]
                self._sync_search_context_from_active()
                self._refresh_installed()
                return True
            if (name == "KEY_DOWN" or ch == "j") and self.profile_names:
                self.profile_idx = (self.profile_idx + 1) % len(self.profile_names)
                self.active_profile_name = self.profile_names[self.profile_idx]
                self._sync_search_context_from_active()
                self._refresh_installed()
                return True
            if ch in ("n", "N"):
                self._create_or_edit_profile(edit_existing=False)
                return True
            if ch in ("e", "E"):
                self._create_or_edit_profile(edit_existing=True)
                return True
            if ch == "d" and self.active_profile_name:
                if self._prompt_confirm("Delete Profile", f"Remove saved profile '{self.active_profile_name}' (files kept)?"):
                    del self.profiles[self.active_profile_name]
                    save_saved_profiles(self.meta_dir, self.profiles)
                    self._reload_profiles()
                    self.status_msg = "Profile removed from launcher list."
                return True
            if name == "KEY_ENTER":
                self._launch_active_profile()
                return True
            prof = self._active_profile()
            if prof and ch == "p" and prof.get("server"):
                prof["port_forward"] = not bool(prof.get("port_forward"))
                save_saved_profiles(self.meta_dir, self.profiles)
                self.status_msg = f"Port forwarding: {'ON' if prof['port_forward'] else 'OFF'}"
                return True
            if prof and ch == "a" and prof.get("server"):
                prof["accept_eula"] = not bool(prof.get("accept_eula"))
                save_saved_profiles(self.meta_dir, self.profiles)
                self.status_msg = f"Auto-accept EULA: {'ON' if prof['accept_eula'] else 'OFF'}"
                return True
            if prof and ch == "t" and prof.get("server"):
                opts = ("off",) + TUNNEL_PROVIDERS
                cur = prof.get("tunnel") or "off"
                picked = self._prompt_choice("Port Tunnel Provider", opts, cur)
                if picked is not None:
                    prof["tunnel"] = None if picked == "off" else picked
                    save_saved_profiles(self.meta_dir, self.profiles)
                    self.status_msg = f"Tunnel provider set to: {picked}"
                return True
            if prof and ch == "o" and not prof.get("server"):
                off = self._prompt_input("Offline Username (blank = Microsoft Login)", prof.get("offline") or "")
                if off is not None:
                    prof["offline"] = off or None
                    save_saved_profiles(self.meta_dir, self.profiles)
                    self.status_msg = f"Offline mode: {off or 'disabled (Microsoft)'}"
                return True
            return False

        # Tab 1: Search
        if self.tab == 1:
            if (name == "KEY_UP" or ch == "k") and self.search_results:
                self.search_idx = (self.search_idx - 1) % len(self.search_results)
                return True
            if (name == "KEY_DOWN" or ch == "j") and self.search_results:
                self.search_idx = (self.search_idx + 1) % len(self.search_results)
                return True
            if ch == "/":
                q = self._prompt_input("Search Query (blank to browse)", self.search_query)
                if q is not None:
                    self.search_query = q
                    self.search_page = 1
                    self._do_search()
                return True
            if ch == "t":
                picked = self._prompt_choice("Content Type", CONTENT_TYPES, self.search_type)
                if picked:
                    self.search_type = picked
                    self.search_page = 1
                    self._do_search()
                return True
            if ch == "s":
                picked = self._prompt_choice("Search Source", SEARCH_SOURCES, self.search_source)
                if picked:
                    self.search_source = picked
                    self.search_page = 1
                    self._do_search()
                return True
            if ch == "o":
                picked = self._prompt_choice("Sort By", SEARCH_SORT_OPTIONS, self.search_sort)
                if picked:
                    self.search_sort = picked
                    self.search_page = 1
                    self._do_search()
                return True
            if ch == "v":
                val = self._prompt_input("Minecraft Version (blank = any)", self.search_mc or "")
                if val is not None:
                    self.search_mc = val or None
                    self.search_page = 1
                    self._do_search()
                return True
            if ch in ("L", "l"):
                val = self._prompt_input("Loader Filter (blank = any)", self.search_loader or "")
                if val is not None:
                    self.search_loader = val.lower() or None
                    self.search_page = 1
                    self._do_search()
                return True
            if ch == "[" and self.search_page > 1:
                self.search_page -= 1
                self._do_search()
                return True
            if ch == "]":
                self.search_page += 1
                self._do_search()
                return True
            if ch == "i" and self.search_results:
                item = self.search_results[self.search_idx]
                self.status_msg = f"Loading details for {item['title']}..."
                self._draw_frame()
                try:
                    info = inspect_content_info(item["install_spec"], cf_api_key=self.cf_api_key)
                    chosen_spec = self._show_project_info_modal(info)
                    if chosen_spec:
                        self._install_spec_into_active(chosen_spec, item.get("content_type") or self.search_type)
                except Exception as exc:
                    self.status_msg = f"Info error: {exc}"
                return True
            if name == "KEY_ENTER" and self.search_results:
                item = self.search_results[self.search_idx]
                self._install_spec_into_active(
                    item["install_spec"], item.get("content_type") or self.search_type
                )
                return True
            return False

        # Tab 2: Installed
        if self.tab == 2:
            if (name == "KEY_UP" or ch == "k") and self.installed_items:
                self.installed_idx = (self.installed_idx - 1) % len(self.installed_items)
                return True
            if (name == "KEY_DOWN" or ch == "j") and self.installed_items:
                self.installed_idx = (self.installed_idx + 1) % len(self.installed_items)
                return True
            if ch == "r":
                self._refresh_installed()
                self.status_msg = "Refreshed installed content list."
                return True
            if ch == "a":
                spec = self._prompt_input("Install Spec (e.g. modrinth:sodium, hangar:ViaVersion)", "")
                if spec:
                    self._install_spec_into_active(spec)
                return True
            if ch == "d" and self.installed_items:
                entry = self.installed_items[self.installed_idx]
                if self._prompt_confirm("Uninstall", f"Uninstall '{entry.get('title')}'?"):
                    try:
                        uninstall_content(self._active_instance_dir(), entry.get("key") or entry.get("title"))
                        self._refresh_installed()
                        self.status_msg = f"Uninstalled {entry.get('title')}."
                    except Exception as exc:
                        self.status_msg = f"Uninstall error: {exc}"
                return True
            return False

        # Tab 3: Modpacks
        if self.tab == 3:
            if ch == "m":
                src = self._prompt_input("Modpack Path or URL (.mrpack / .zip)", self.modpack_source or "")
                if src:
                    self.status_msg = "Inspecting modpack..."
                    self._draw_frame()
                    tmp_path = None
                    is_tmp = False
                    try:
                        info, tmp_path, is_tmp = inspect_modpack_source(src)
                        self.modpack_source = src
                        self.modpack_info = info
                        self.status_msg = f"Loaded {info['format_label']}: {info['name']}"
                    except Exception as exc:
                        self.status_msg = f"Modpack error: {exc}"
                    finally:
                        if is_tmp and tmp_path and tmp_path.exists():
                            tmp_path.unlink(missing_ok=True)
                return True
            if ch == "i" and self.modpack_source:
                inst_dir = self._active_instance_dir()
                prof = self._active_profile()
                is_srv = bool(prof.get("server")) if prof else False
                self._run_suspended(
                    lambda: install_modpack(
                        self.modpack_source or "",
                        inst_dir,
                        cf_api_key=self.cf_api_key,
                        mods_cache_dir=self.mods_cache_dir,
                        side="server" if is_srv else "client",
                    )
                )
                self.status_msg = f"Installed modpack into {inst_dir.name}."
                return True
            if ch == "c" and self.modpack_source and self.modpack_info:
                pname = self._prompt_input("New Profile Name", self.modpack_info.get("name") or "modpack")
                if pname:
                    pdir = str((Path.cwd() / "instances" / sanitize_filename(pname)).resolve())
                    self.profiles[pname] = {
                        "name": pname,
                        "server": False,
                        "loader": self.modpack_info.get("loader") or DEFAULT_CLIENT_LOADER,
                        "loader_version": self.modpack_info.get("loader_version"),
                        "mc_version": self.modpack_info.get("mc_version") or DEFAULT_MC_VERSION,
                        "dir": pdir,
                        "min_mem": MIN_MEMORY,
                        "max_mem": MAX_MEMORY,
                    }
                    save_saved_profiles(self.meta_dir, self.profiles)
                    self._reload_profiles(select_name=pname)
                    self._run_suspended(
                        lambda: install_modpack(
                            self.modpack_source or "",
                            Path(pdir),
                            cf_api_key=self.cf_api_key,
                            mods_cache_dir=self.mods_cache_dir,
                            side="client",
                        )
                    )
                    self.status_msg = f"Created & installed profile '{pname}'."
                return True
            return False

        # Tab 4: Account & Tools
        if self.tab == 4:
            if ch in ("l", "R"):
                force = ch == "R"
                self._run_suspended(
                    lambda: authenticate(self.meta_dir, client_id=DEFAULT_MS_CLIENT_ID, force_reauth=force)
                )
                self.status_msg = "Authentication complete."
                return True
            if ch == "x":
                auth_file = self.meta_dir / "auth_cache.json"
                if auth_file.is_file():
                    auth_file.unlink(missing_ok=True)
                    self._refresh_diagnostics()
                    self.status_msg = "Logged out (removed auth_cache.json)."
                else:
                    self.status_msg = "No cached Microsoft session found."
                return True
            if ch == "c":
                if self._prompt_confirm("Clear Mods Cache", f"Delete all files in {self.mods_cache_dir}?"):
                    if self.mods_cache_dir.is_dir():
                        shutil.rmtree(self.mods_cache_dir, ignore_errors=True)
                    self._refresh_diagnostics()
                    self.status_msg = "Cleared ~/.mcmodscache."
                return True
            if ch == "C":
                inst_cache = self.meta_dir / "installers"
                if self._prompt_confirm("Clear Installers Cache", f"Delete {inst_cache}?"):
                    if inst_cache.is_dir():
                        shutil.rmtree(inst_cache, ignore_errors=True)
                    self._refresh_diagnostics()
                    self.status_msg = "Cleared installers cache."
                return True
            if ch == "r":
                self._refresh_diagnostics()
                self.status_msg = "Diagnostics refreshed."
                return True
            return False

        return False

    def run(self) -> int:
        if not sys.stdin.isatty() or not sys.stdout.isatty():
            raise RuntimeError("TUI mode requires an interactive terminal (TTY).")
        self.term.enter()
        try:
            last_size = (self.term.width, self.term.height)
            dirty = True
            while self.running:
                cur_size = (self.term.width, self.term.height)
                if cur_size != last_size:
                    last_size = cur_size
                    dirty = True
                if dirty:
                    self._draw_frame()
                    dirty = False
                ev = self.term.read_key(timeout=0.25)
                if ev is None:
                    continue
                if self._handle_key(ev):
                    dirty = True
            return 0
        finally:
            shutdown_active_servers(graceful_timeout=3.0)
            self.term.exit()


def run_tui(
    meta_dir: Path,
    mods_cache_dir: Path,
    cf_api_key: str | None = None,
    force_stdlib: bool = False,
) -> int:
    """Starts the full-screen LauncherTUI using blessed (or pure-stdlib ANSI fallback)."""
    backend = _create_tui_backend(force_stdlib=force_stdlib)
    app = LauncherTUI(
        backend=backend,
        meta_dir=meta_dir,
        mods_cache_dir=mods_cache_dir,
        cf_api_key=cf_api_key,
    )
    return app.run()


# ============================================================
# STEP 7: DESKTOP GUI (pygame PRIMARY + STDLIB tkinter FALLBACK)
# ============================================================

class _QueueLogWriter:
    """Thread-safe stream tee that forwards writes to original stream and a GUI log queue."""

    def __init__(self, orig_stream, log_queue: queue.Queue) -> None:
        self._orig = orig_stream
        self._queue = log_queue
        self._buf = ""
        self._lock = threading.Lock()

    def write(self, data: str) -> int:
        if not data:
            return 0
        try:
            if self._orig is not None:
                self._orig.write(data)
        except Exception:
            pass
        with self._lock:
            self._buf += data.replace("\r\n", "\n").replace("\r", "\n")
            while "\n" in self._buf:
                line, self._buf = self._buf.split("\n", 1)
                self._queue.put(line)
        return len(data)

    def flush(self) -> None:
        try:
            if self._orig is not None:
                self._orig.flush()
        except Exception:
            pass
        with self._lock:
            if self._buf:
                self._queue.put(self._buf)
                self._buf = ""

    def isatty(self) -> bool:
        return False


class _GUIBackgroundRunner:
    """
    Executes blocking launcher actions (search, install, auth, modpacks, client/server
    launches) on a daemon thread while streaming logs safely into the GUI and tracking
    any running Minecraft client/server subprocess so it can be stopped cleanly.
    """

    def __init__(self) -> None:
        self.log_queue: queue.Queue = queue.Queue()
        self.event_queue: queue.Queue = queue.Queue()
        self._lock = threading.Lock()
        self._busy = False
        self.current_task = ""
        self._active_proc: subprocess.Popen | None = None
        self._active_is_server = False
        self._stop_requested = False
        self.cancel_event = threading.Event()

    @property
    def busy(self) -> bool:
        with self._lock:
            return self._busy

    @property
    def has_active_process(self) -> bool:
        with self._lock:
            return self._active_proc is not None and self._active_proc.poll() is None

    @property
    def stop_requested(self) -> bool:
        with self._lock:
            return self._stop_requested

    @property
    def active_pid(self) -> int | None:
        with self._lock:
            if self._active_proc is not None and self._active_proc.poll() is None:
                return self._active_proc.pid
            return None

    @property
    def active_is_server(self) -> bool:
        with self._lock:
            return (
                self._active_proc is not None
                and self._active_proc.poll() is None
                and self._active_is_server
            )

    def send_stdin(self, command: str) -> bool:
        """Sends a command line to a running server's stdin pipe and echoes it to the log."""
        line = command.strip()
        if not line:
            return False
        with self._lock:
            proc = self._active_proc
            is_srv = self._active_is_server
        if proc is None or proc.poll() is not None or not is_srv or proc.stdin is None:
            self.log_queue.put("[WARN] No running server console to receive input.")
            return False
        try:
            proc.stdin.write(line + "\n")
            proc.stdin.flush()
            self.log_queue.put(f"> {line}")
            return True
        except Exception as exc:
            self.log_queue.put(f"[ERROR] Failed to write to server console: {exc}")
            return False

    def register_process(self, proc: subprocess.Popen | None, is_server: bool = False) -> None:
        """Registers or clears the currently running client/server subprocess."""
        with self._lock:
            self._active_proc = proc
            self._active_is_server = bool(is_server)
            if proc is None:
                self._stop_requested = False

    def stop_active(self) -> str:
        """
        Stops the active client or server process:
          - 1st click on a server: sends `stop\\n` to stdin for a clean world save.
          - 1st click on a client: sends terminate().
          - 2nd click (Force Kill): sends kill().
          - Before process spawn: sets cancel_event so launch aborts cleanly.
        """
        with self._lock:
            proc = self._active_proc
            is_srv = self._active_is_server
            already_stopping = self._stop_requested
            busy = self._busy
            self.cancel_event.set()
            if proc is None or proc.poll() is not None:
                if busy:
                    self._stop_requested = True
                    self.log_queue.put("[GUI] Stop requested; cancelling before process launch...")
                    return "Cancel requested..."
                return "No running process to stop."
            self._stop_requested = True

        if not already_stopping:
            if is_srv and proc.stdin is not None:
                try:
                    proc.stdin.write("stop\n")
                    proc.stdin.flush()
                    self.log_queue.put(
                        "[GUI] Sent 'stop' to Minecraft server (saving world). "
                        "Click 'Force Kill' if it does not exit."
                    )
                    return "Stopping server gracefully..."
                except Exception:
                    pass
            try:
                proc.terminate()
                self.log_queue.put(
                    "[GUI] Sent terminate signal to process. Click 'Force Kill' if it hangs."
                )
                return "Stopping process..."
            except Exception as exc:
                self.log_queue.put(f"[ERROR] Failed to stop process: {exc}")
                return f"Stop error: {exc}"

        try:
            proc.kill()
            self.log_queue.put("[GUI] Force-killed running process.")
            return "Force-killed process."
        except Exception as exc:
            self.log_queue.put(f"[ERROR] Failed to force-kill process: {exc}")
            return f"Force-kill error: {exc}"

    def shutdown_server_on_exit(self, graceful_timeout: float = 4.0) -> None:
        """Kills any running server owned by this UI on exit, leaving clients running."""
        with self._lock:
            proc = self._active_proc
            is_srv = self._active_is_server
            if is_srv:
                self.cancel_event.set()
        if is_srv and proc is not None and proc.poll() is None:
            _terminate_server_proc(proc, graceful_timeout=graceful_timeout)
        shutdown_active_servers(graceful_timeout=graceful_timeout)

    def log(self, message: str) -> None:
        self.log_queue.put(str(message))

    def start(self, label: str, fn, on_done=None) -> bool:
        """Starts fn() in a background thread if idle. Returns False if another task is running."""
        with self._lock:
            if self._busy:
                self.log(f"[GUI] Busy with '{self.current_task}'. Wait for it to finish.")
                return False
            self._busy = True
            self.current_task = label
            self._active_proc = None
            self._active_is_server = False
            self._stop_requested = False
            self.cancel_event.clear()

        def _worker() -> None:
            orig_out, orig_err = sys.stdout, sys.stderr
            tee_out = _QueueLogWriter(orig_out, self.log_queue)
            tee_err = _QueueLogWriter(orig_err, self.log_queue)
            result = None
            err: Exception | None = None
            try:
                sys.stdout = tee_out  # type: ignore[assignment]
                sys.stderr = tee_err  # type: ignore[assignment]
                result = fn()
            except Exception as exc:
                err = exc
                self.log_queue.put(f"[ERROR] {exc}")
            finally:
                tee_out.flush()
                tee_err.flush()
                sys.stdout = orig_out
                sys.stderr = orig_err
                with self._lock:
                    self._busy = False
                    self.current_task = ""
                if on_done is not None:
                    self.event_queue.put((on_done, result, err))

        thread = threading.Thread(target=_worker, daemon=True)
        thread.start()
        return True


def _get_clipboard_text(pg_module=None) -> str:
    """Best-effort cross-platform clipboard read (pygame.scrap -> stdlib tkinter)."""
    if pg_module is not None:
        try:
            if pg_module.scrap.get_init():
                raw = pg_module.scrap.get(pg_module.SCRAP_TEXT)
                if raw:
                    return raw.decode("utf-8", errors="ignore").rstrip("\x00")
        except Exception:
            pass
    try:
        import tkinter as tk
        r = tk.Tk()
        r.withdraw()
        try:
            text = r.clipboard_get()
        finally:
            r.destroy()
        return str(text)
    except Exception:
        return ""


def _browse_modpack_file_dialog() -> str | None:
    """Opens a native file picker via stdlib tkinter (returns None if unavailable)."""
    try:
        import tkinter as tk
        from tkinter import filedialog
        root = tk.Tk()
        root.withdraw()
        try:
            root.attributes("-topmost", True)
        except Exception:
            pass
        selected = filedialog.askopenfilename(
            title="Select Modpack Archive",
            filetypes=[
                ("Minecraft Modpacks", "*.mrpack *.zip"),
                ("Modrinth Modpack", "*.mrpack"),
                ("ZIP Archive", "*.zip"),
                ("All Files", "*.*"),
            ],
        )
        root.destroy()
        return selected or None
    except Exception:
        return None


def _open_folder_in_os(path: Path) -> bool:
    """Opens a local directory in the OS file explorer (Explorer / Finder / xdg-open)."""
    try:
        target = Path(path).expanduser().resolve()
        target.mkdir(parents=True, exist_ok=True)
        os_name = get_os_name()
        if os_name == "windows":
            os.startfile(str(target))  # type: ignore[attr-defined]
        elif os_name == "osx":
            subprocess.Popen(["open", str(target)])
        else:
            subprocess.Popen(["xdg-open", str(target)])
        return True
    except Exception:
        return False


def _set_clipboard_text(text: str, pg_module=None) -> bool:
    """Best-effort cross-platform clipboard copy (pygame.scrap -> stdlib tkinter)."""
    if pg_module is not None:
        try:
            if pg_module.scrap.get_init():
                pg_module.scrap.put(pg_module.SCRAP_TEXT, text.encode("utf-8"))
                return True
        except Exception:
            pass
    try:
        import tkinter as tk
        r = tk.Tk()
        r.withdraw()
        try:
            r.clipboard_clear()
            r.clipboard_append(text)
            r.update()
        finally:
            r.destroy()
        return True
    except Exception:
        return False


def _build_diagnostics_list(meta_dir: Path, mods_cache_dir: Path) -> list[tuple[str, str]]:
    """Collects (label, value) diagnostic rows shared by both pygame and tkinter GUIs."""
    rows: list[tuple[str, str]] = []
    auth_file = meta_dir / "auth_cache.json"
    if auth_file.is_file():
        try:
            ad = json.loads(auth_file.read_text(encoding="utf-8"))
            valid = ad.get("expires_at", 0) > time.time() + 60
            rows.append((
                "Microsoft Account",
                f"{ad.get('username', '?')} ({'Active' if valid else 'Expired - auto-refresh'})",
            ))
        except Exception:
            rows.append(("Microsoft Account", "Cache unreadable"))
    else:
        rows.append(("Microsoft Account", "Not signed in"))

    mc_sz, mc_cnt = _dir_size_and_count(mods_cache_dir)
    inst_sz, inst_cnt = _dir_size_and_count(meta_dir / "installers")
    rows.append(("Mods Cache", f"{mods_cache_dir} ({mc_cnt} files, {format_bytes(mc_sz)})"))
    rows.append(("Installers Cache", f"{meta_dir / 'installers'} ({inst_cnt} files, {format_bytes(inst_sz)})"))
    rows.append(("Meta Directory", str(meta_dir)))

    for jv in (21, 17, 8):
        found = find_existing_java(meta_dir, jv)
        rows.append((
            f"Java {jv}",
            f"Found ({found[1]} -> {found[0]})" if found else "Auto-downloads Adoptium when needed",
        ))
    rows.append(("Git (Spigot)", _find_git_executable() or "Not found"))
    rows.append(("Platform", f"{platform.system()} {platform.release()} ({get_os_name()}/{get_os_arch()})"))
    rows.append(("Python", sys.version.split()[0]))
    return rows


# ---- Asynchronous Real Icon Downloader & Disk Cache (Shared by pygame & tkinter) ----

class _IconCacheManager:
    """
    Non-blocking icon fetcher with on-disk caching (`<meta_dir>/icon_cache/`).
    Downloads remote project icons in a background thread pool and decodes them
    on-demand into rounded `pygame.Surface` or `tkinter.PhotoImage` objects.
    """

    MAX_ICON_BYTES = 2 * 1024 * 1024  # 2 MB cap per icon

    def __init__(self, meta_dir: Path) -> None:
        self.cache_dir = meta_dir / "icon_cache"
        self.cache_dir.mkdir(parents=True, exist_ok=True)
        self._lock = threading.Lock()
        self._raw_cache: dict[str, bytes | None] = {}
        self._pending: set[str] = set()
        self._pg_surfaces: dict[tuple[str, int], object | None] = {}
        self._tk_images: dict[tuple[str, int], object | None] = {}
        self._pool = concurrent.futures.ThreadPoolExecutor(
            max_workers=6,
            thread_name_prefix="mc_icon",
        )
        self.revision = 0

    def _disk_path(self, url: str) -> Path:
        digest = hashlib.sha256(url.encode("utf-8")).hexdigest()[:24]
        ext = Path(urllib.parse.urlparse(url).path).suffix.lower()
        if ext not in (".png", ".jpg", ".jpeg", ".webp", ".gif", ".bmp"):
            ext = ".img"
        return self.cache_dir / f"{digest}{ext}"

    def _fetch_url_bytes(self, url: str) -> None:
        data: bytes | None = None
        disk = self._disk_path(url)
        try:
            if disk.is_file() and 0 < disk.stat().st_size <= self.MAX_ICON_BYTES:
                data = disk.read_bytes()
            else:
                req = urllib.request.Request(
                    url,
                    headers={"User-Agent": USER_AGENT, "Accept": "image/*,*/*;q=0.8"},
                )
                with urllib.request.urlopen(req, timeout=8) as resp:
                    raw = resp.read(self.MAX_ICON_BYTES + 1)
                    if 0 < len(raw) <= self.MAX_ICON_BYTES:
                        data = raw
                        tmp = disk.with_suffix(disk.suffix + f".{os.getpid()}.part")
                        tmp.write_bytes(data)
                        os.replace(tmp, disk)
        except Exception:
            data = None
        finally:
            with self._lock:
                self._raw_cache[url] = data
                self._pending.discard(url)
                self.revision += 1

    def get_raw_bytes(self, source: str) -> bytes | None:
        """
        Returns cached bytes for a remote URL or local file path.
        If a remote URL is not cached yet, queues a background fetch and returns None.
        """
        if not source:
            return None
        if not is_url(source):
            with self._lock:
                if source in self._raw_cache:
                    return self._raw_cache[source]
            try:
                p = Path(source)
                data = p.read_bytes() if (p.is_file() and p.stat().st_size <= self.MAX_ICON_BYTES) else None
            except OSError:
                data = None
            with self._lock:
                self._raw_cache[source] = data
            return data

        with self._lock:
            if source in self._raw_cache:
                return self._raw_cache[source]
            if source not in self._pending:
                self._pending.add(source)
                try:
                    self._pool.submit(self._fetch_url_bytes, source)
                except RuntimeError:
                    self._pending.discard(source)
        return None

    def find_local_profile_icon(self, prof: dict | None) -> str | None:
        """Checks a saved profile for an explicit icon_path or local icon.png/server-icon.png/pack.png."""
        if not prof:
            return None
        explicit = prof.get("icon_path")
        if explicit:
            try:
                ep = resolve_path(str(explicit))
                if ep.is_file():
                    return str(ep)
            except OSError:
                pass
        pdir = prof.get("dir")
        if pdir:
            try:
                base = resolve_path(str(pdir))
                for fname in ("server-icon.png", "icon.png", "pack.png"):
                    cand = base / fname
                    if cand.is_file():
                        return str(cand)
            except OSError:
                pass
        return None

    def get_pygame_surface(self, pg, source: str, size: int, radius: int = 8):
        """Returns a rounded (size x size) pygame.Surface for source, or None if loading/unsupported."""
        if not source:
            return None
        key = (source, size)
        if key in self._pg_surfaces:
            return self._pg_surfaces[key]

        raw = self.get_raw_bytes(source)
        if raw is None:
            # Distinguish permanent failure vs still downloading
            with self._lock:
                if source in self._raw_cache and self._raw_cache[source] is None:
                    self._pg_surfaces[key] = None
            return None

        loaded = None
        try:
            loaded = pg.image.load(io.BytesIO(raw)).convert_alpha()
        except Exception:
            # Optional Pillow fallback for formats SDL_image may not support
            try:
                from PIL import Image  # type: ignore[import-not-found]
                im = Image.open(io.BytesIO(raw)).convert("RGBA")
                im = im.resize((size, size), getattr(Image, "Resampling", Image).LANCZOS)
                loaded = pg.image.fromstring(im.tobytes(), (size, size), "RGBA").convert_alpha()
            except Exception:
                loaded = None

        if loaded is None:
            self._pg_surfaces[key] = None
            return None

        try:
            if loaded.get_width() != size or loaded.get_height() != size:
                try:
                    scaled = pg.transform.smoothscale(loaded, (size, size))
                except Exception:
                    scaled = pg.transform.scale(loaded, (size, size))
            else:
                scaled = loaded

            # Apply rounded-corner alpha mask for Modrinth-style crisp icon tiles
            out = pg.Surface((size, size), pg.SRCALPHA)
            mask = pg.Surface((size, size), pg.SRCALPHA)
            try:
                pg.draw.rect(mask, (255, 255, 255, 255), pg.Rect(0, 0, size, size), border_radius=radius)
            except TypeError:
                pg.draw.rect(mask, (255, 255, 255, 255), pg.Rect(0, 0, size, size))
            out.blit(scaled, (0, 0))
            out.blit(mask, (0, 0), special_flags=pg.BLEND_RGBA_MIN)
            self._pg_surfaces[key] = out
            return out
        except Exception:
            self._pg_surfaces[key] = None
            return None

    def get_tk_image(self, tk_module, source: str, size: int = 24):
        """Returns a resized tkinter PhotoImage for source, or None if loading/unsupported."""
        if not source:
            return None
        key = (source, size)
        if key in self._tk_images:
            return self._tk_images[key]

        raw = self.get_raw_bytes(source)
        if raw is None:
            with self._lock:
                if source in self._raw_cache and self._raw_cache[source] is None:
                    self._tk_images[key] = None
            return None

        photo = None
        # Prefer Pillow if available (handles WebP, JPEG, PNG + high-quality Lanczos resize)
        try:
            from PIL import Image, ImageTk  # type: ignore[import-not-found]
            im = Image.open(io.BytesIO(raw)).convert("RGBA")
            im = im.resize((size, size), getattr(Image, "Resampling", Image).LANCZOS)
            photo = ImageTk.PhotoImage(im)
        except Exception:
            # Pure-stdlib tkinter fallback (native PNG/GIF)
            try:
                import base64
                b64 = base64.b64encode(raw).decode("ascii")
                img = tk_module.PhotoImage(data=b64)
                w, h = img.width(), img.height()
                if w > size or h > size:
                    fx = max(1, (w + size - 1) // size)
                    fy = max(1, (h + size - 1) // size)
                    img = img.subsample(fx, fy)
                photo = img
            except Exception:
                photo = None

        self._tk_images[key] = photo
        return photo

    def shutdown(self) -> None:
        try:
            self._pool.shutdown(wait=False)
        except Exception:
            pass


# ---- Primary Desktop GUI: pygame ----

class LauncherPygameGUI:
    """
    Modrinth-inspired, developer/TUI-first desktop launcher built with `pygame`.
    Design highlights:
      - Modrinth dark charcoal + emerald palette with crisp 1px borders and clipped scroll views
      - Left navigation rail with vector icons, section headers, key hints (1-5), and quick-launch dock
      - Home / Profiles: Responsive Modrinth-style card grid with procedural pixel icons + right-hand
        instance inspector (folder shortcut, server PortFwd/Tunnel/EULA toggles, offline/MS switch)
      - Discover / Search: True 2-column Modrinth layout (left Facets filter rail + rich project cards
        with source badges, descriptions, download/star metrics, Info & Install buttons)
      - Dev / TUI Superpowers:
          * Command Palette (`Ctrl+K` or `:` in NORMAL mode) with live fuzzy filtering
          * Full keyboard/Vim navigation (`1`-`5`, `j`/`k`, `/`, `i`, `n`, `e`, `` ` ``, `?`, `Enter`)
          * Interactive Dev Console drawer with syntax-colored logs + live server stdin (`>` prompt)
          * Neovim/tmux-style segmented bottom statusline (`NORMAL`/`INSERT`/`RUNNING`, active profile, PID)
    """

    NAV_ITEMS = (
        ("Profiles", "1", "grid"),
        ("Discover", "2", "search"),
        ("Library", "3", "layers"),
        ("Modpacks", "4", "box"),
        ("System", "5", "sliders"),
        ("Skins", "6", "user"),
    )

    # Modrinth Dark + Catppuccin/Tokyo-Night inspired dev palette
    C_BG = (19, 21, 26)
    C_RAIL = (24, 27, 33)
    C_SURFACE = (29, 32, 40)
    C_CARD = (35, 39, 49)
    C_CARD_HOVER = (43, 48, 60)
    C_CARD_ACTIVE = (28, 54, 44)
    C_BORDER = (50, 56, 70)
    C_BORDER_HI = (70, 78, 96)
    C_ACCENT = (27, 217, 106)        # Signature Modrinth Emerald
    C_ACCENT_HOVER = (52, 232, 126)
    C_ACCENT_DARK = (16, 42, 30)
    C_CYAN = (56, 189, 248)          # Dev Cyan / Info
    C_BLUE = (59, 130, 246)
    C_BLUE_HOVER = (86, 150, 250)
    C_PURPLE = (167, 139, 250)
    C_ORANGE = (249, 115, 22)
    C_AMBER = (245, 158, 11)
    C_DANGER = (239, 68, 68)
    C_DANGER_HOVER = (248, 102, 102)
    C_TEXT = (236, 240, 247)
    C_MUTED = (154, 165, 184)
    C_DIM = (104, 114, 134)
    C_INPUT_BG = (16, 18, 23)
    C_LOG_BG = (13, 15, 20)
    C_STATUS_BG = (22, 25, 31)

    SOURCE_COLORS = {
        "modrinth": (27, 217, 106),
        "curseforge": (249, 115, 22),
        "hangar": (56, 189, 248),
        "spiget": (245, 158, 11),
        "github": (167, 139, 250),
    }

    LOADER_COLORS = {
        "fabric": (219, 198, 160),
        "quilt": (182, 128, 255),
        "forge": (98, 138, 212),
        "neoforge": (244, 136, 72),
        "paper": (56, 189, 248),
        "spigot": (245, 158, 11),
        "arclight": (196, 132, 252),
        "vanilla": (27, 217, 106),
        "custom": (148, 163, 184),
    }

    def __init__(
        self,
        pg,
        meta_dir: Path,
        mods_cache_dir: Path,
        cf_api_key: str | None = None,
        width: int = 1240,
        height: int = 780,
    ) -> None:
        self.pg = pg
        self.meta_dir = meta_dir
        self.mods_cache_dir = mods_cache_dir
        self.cf_api_key = cf_api_key
        self.width = max(920, width)
        self.height = max(600, height)

        self.runner = _GUIBackgroundRunner()
        self.running = True
        self.tab = 0
        self.status_msg = "Ready — Press Ctrl+K for Command Palette, / to search, or ? for keybindings."

        # Dev Console Drawer state
        self.log_lines: list[str] = [
            f"[SYSTEM] Minecraft Launcher v{LAUNCHER_VERSION} [pygame {getattr(pg, '__version__', '')}] initialized.",
            "[TIP] Press Ctrl+K for Command Palette, ` to toggle Console, or 1-5 / j / k for TUI-style navigation.",
        ]
        self.log_open = True
        self.log_height = 175
        self.log_scroll_offset = 0  # 0 = pinned to bottom (auto-scroll)
        self.console_input = ""
        self.console_history: list[str] = []
        self.console_hist_idx = -1

        # Profiles state
        self.profiles: dict[str, dict] = load_saved_profiles(meta_dir)
        self.profile_names: list[str] = sorted(self.profiles.keys())
        self.profile_idx = 0
        self.active_profile_name: str | None = self.profile_names[0] if self.profile_names else None
        self.profile_scroll = 0

        # Discover / Search state
        self.search_query = ""
        self.search_type = "auto"
        self.search_source = "auto"
        self.search_sort = "downloads"
        self.search_mc: str | None = None
        self.search_loader: str | None = None
        self.search_page = 1
        self.search_results: list[dict] = []
        self.search_warnings: list[str] = []
        self.search_idx = 0
        self.search_scroll = 0
        self._sync_search_context()

        # Installed / Library state
        self.installed_items: list[dict] = []
        self.installed_idx = 0
        self.installed_scroll = 0

        # Modpacks state
        self.modpack_input = ""
        self.modpack_source: str | None = None
        self.modpack_info: dict | None = None

        # System / Diagnostics state
        self.diag_rows: list[tuple[str, str]] = []

        # Focus, Interaction & Modal state
        self.focused_input: str | None = None
        self.modal: dict | None = None
        self._hitboxes: list[tuple[object, object]] = []
        self._scroll_zones: list[tuple[object, object]] = []
        self._splitters: list[tuple[str, str, object]] = []
        self._mouse_pos = (0, 0)

        # Resizable panel layout state
        self.rail_width = 212
        self.inspector_width = 278
        self.facet_width = 212
        self._active_drag: dict | None = None
        self._cursor_kind = "arrow"
        self._console_expanded = False
        self._saved_log_height = self.log_height
        self._last_click_time = 0.0
        self._last_click_tag: str | None = None

        # Cache for procedural pixel-art profile icons
        self._icon_cache: dict[tuple[str, str], object] = {}

        # Toggleable real icons (remote project icons + local profile icons)
        self.show_real_icons = True
        self.icon_mgr = _IconCacheManager(meta_dir)

        # Top-level Skins tab & interactive 64x64 Skin Editor state
        self.skins_subtab = "library"
        self.skin_list: list[dict] = load_skin_library(meta_dir)
        self.skin_idx = 0
        self.skin_scroll = 0
        self.skin_variant = "classic"
        self.active_skin_info: dict | None = None
        self.skin_browse_query = ""
        self.skin_browse_source = "all"
        self.skin_browse_page = 1
        self.skin_browse_results: list[dict] = []
        self.skin_browse_warnings: list[str] = []
        self.skin_browse_idx = 0
        self.skin_browse_scroll = 0

        self.skin_ed_rgba: bytearray = create_starter_skin_rgba64()
        self.skin_ed_undo: list[bytes] = []
        self.skin_ed_redo: list[bytes] = []
        self.skin_ed_tool = "brush"
        self.skin_ed_color: tuple[int, int, int, int] = (27, 217, 106, 255)
        self.skin_ed_hex = "#1BD96A"
        self.skin_ed_name = "Custom Skin"
        self.skin_ed_variant = "classic"
        self.skin_ed_mirror = True
        self.skin_ed_grid = True
        self.skin_ed_uv = True
        self.skin_ed_dirty = True
        self._skin_ed_surf = None
        self._skin_canvas_rect = None
        self._skin_painting = False

        self._refresh_installed()
        self._refresh_diagnostics()

    # ---- State helpers ----

    def _active_profile(self) -> dict | None:
        if self.active_profile_name and self.active_profile_name in self.profiles:
            return self.profiles[self.active_profile_name]
        if self.profile_names:
            self.active_profile_name = self.profile_names[0]
            return self.profiles[self.active_profile_name]
        return None

    def _active_instance_dir(self) -> Path:
        prof = self._active_profile()
        if prof and prof.get("dir"):
            return resolve_path(prof["dir"])
        return self.meta_dir

    def _sync_search_context(self) -> None:
        prof = self._active_profile()
        if prof:
            self.search_mc = prof.get("mc_version") or DEFAULT_MC_VERSION
            self.search_loader = prof.get("loader") or DEFAULT_CLIENT_LOADER
        else:
            self.search_mc = DEFAULT_MC_VERSION
            self.search_loader = DEFAULT_CLIENT_LOADER

    def _reload_profiles(self, select_name: str | None = None) -> None:
        self.profiles = load_saved_profiles(self.meta_dir)
        self.profile_names = sorted(self.profiles.keys())
        if select_name and select_name in self.profiles:
            self.active_profile_name = select_name
            self.profile_idx = self.profile_names.index(select_name)
        elif self.active_profile_name in self.profiles:
            self.profile_idx = self.profile_names.index(self.active_profile_name)
        elif self.profile_names:
            self.profile_idx = min(self.profile_idx, len(self.profile_names) - 1)
            self.active_profile_name = self.profile_names[self.profile_idx]
        else:
            self.profile_idx = 0
            self.active_profile_name = None
        self._sync_search_context()
        self._refresh_installed()

    def _refresh_installed(self) -> None:
        self.installed_items = load_installed_manifest(self._active_instance_dir())
        self.installed_idx = (
            min(self.installed_idx, len(self.installed_items) - 1)
            if self.installed_items
            else 0
        )

    def _refresh_diagnostics(self) -> None:
        self.diag_rows = _build_diagnostics_list(self.meta_dir, self.mods_cache_dir)

    # ---- Typography, Vector Icons & Procedural Pixel Badges ----

    def _init_fonts(self) -> None:
        pg = self.pg
        ui_family = "inter,segoeui,sfprodisplay,ubuntu,dejavusans,arial"
        mono_family = "jetbrainsmono,cascadiacode,firacode,consolas,dejavusansmono,monospace"
        try:
            self.f_title = pg.font.SysFont(ui_family, 19, bold=True)
            self.f_heading = pg.font.SysFont(ui_family, 15, bold=True)
            self.f_body = pg.font.SysFont(ui_family, 13)
            self.f_bold = pg.font.SysFont(ui_family, 13, bold=True)
            self.f_small = pg.font.SysFont(ui_family, 11)
            self.f_small_b = pg.font.SysFont(ui_family, 11, bold=True)
            self.f_mono = pg.font.SysFont(mono_family, 12)
            self.f_mono_b = pg.font.SysFont(mono_family, 12, bold=True)
            self.f_mono_sm = pg.font.SysFont(mono_family, 11)
        except Exception:
            self.f_title = pg.font.Font(None, 23)
            self.f_heading = pg.font.Font(None, 19)
            self.f_body = pg.font.Font(None, 17)
            self.f_bold = pg.font.Font(None, 17)
            self.f_small = pg.font.Font(None, 14)
            self.f_small_b = pg.font.Font(None, 14)
            self.f_mono = pg.font.Font(None, 15)
            self.f_mono_b = pg.font.Font(None, 15)
            self.f_mono_sm = pg.font.Font(None, 13)

    def _get_profile_icon(self, name: str, loader: str, size: int = 40):
        """Generates a deterministic Modrinth/Minecraft-style symmetrical pixel tile icon."""
        key = (name, f"{loader}:{size}")
        cached = self._icon_cache.get(key)
        if cached is not None:
            return cached
        pg = self.pg
        surf = pg.Surface((size, size), pg.SRCALPHA)
        base_col = self.LOADER_COLORS.get(loader.lower(), self.C_ACCENT)
        dark_col = (
            max(14, base_col[0] // 5),
            max(16, base_col[1] // 5),
            max(20, base_col[2] // 5),
        )
        mid_col = (
            min(255, int(base_col[0] * 0.65)),
            min(255, int(base_col[1] * 0.65)),
            min(255, int(base_col[2] * 0.65)),
        )
        self._draw_rect(surf, dark_col, pg.Rect(0, 0, size, size), radius=8)

        digest = hashlib.sha256(f"{name}:{loader}".encode("utf-8")).digest()
        grid = 5
        pad = 6
        cell = max(3, (size - pad * 2) // grid)
        ox = (size - cell * grid) // 2
        oy = (size - cell * grid) // 2
        for gy in range(grid):
            for gx in range((grid + 1) // 2):
                bit = digest[(gy * 3 + gx) % len(digest)]
                if bit % 3 != 0:
                    col = base_col if (bit % 2 == 0) else mid_col
                    rx1 = ox + gx * cell
                    rx2 = ox + (grid - 1 - gx) * cell
                    ry = oy + gy * cell
                    pg.draw.rect(surf, col, pg.Rect(rx1, ry, cell - 1, cell - 1))
                    if rx2 != rx1:
                        pg.draw.rect(surf, col, pg.Rect(rx2, ry, cell - 1, cell - 1))

        self._draw_rect(surf, self.C_BORDER_HI, pg.Rect(0, 0, size, size), radius=8, border=1)
        self._icon_cache[key] = surf
        return surf

    def _get_profile_icon_display(self, name: str, prof: dict, size: int = 40):
        """Returns the profile's real local icon if toggled ON and present, else procedural pixel tile."""
        if self.show_real_icons:
            local_icon = self.icon_mgr.find_local_profile_icon(prof)
            if local_icon:
                real_surf = self.icon_mgr.get_pygame_surface(self.pg, local_icon, size, radius=8)
                if real_surf is not None:
                    return real_surf
        return self._get_profile_icon(name, str(prof.get("loader") or "vanilla"), size)

    def _toggle_real_icons(self) -> None:
        self.show_real_icons = not self.show_real_icons
        self.status_msg = f"Real icons: {'ON' if self.show_real_icons else 'OFF'}"

    def _draw_icon(self, surf, kind: str, cx: int, cy: int, color: tuple[int, int, int], s: int = 7) -> None:
        """Draws crisp minimalist vector icons for sidebar navigation and action buttons."""
        pg = self.pg
        if kind == "grid":
            for dx in (-s + 1, 1):
                for dy in (-s + 1, 1):
                    pg.draw.rect(surf, color, pg.Rect(cx + dx, cy + dy, s - 2, s - 2), 1)
        elif kind == "search":
            pg.draw.circle(surf, color, (cx - 2, cy - 2), s - 2, 2)
            pg.draw.line(surf, color, (cx + 2, cy + 2), (cx + s, cy + s), 2)
        elif kind == "layers":
            pg.draw.polygon(surf, color, [(cx, cy - s), (cx + s, cy - 2), (cx, cy + 2), (cx - s, cy - 2)], 1)
            pg.draw.lines(surf, color, False, [(cx - s, cy + 3), (cx, cy + s), (cx + s, cy + 3)], 1)
        elif kind == "box":
            pg.draw.rect(surf, color, pg.Rect(cx - s + 1, cy - s + 2, (s - 1) * 2, (s - 1) * 2 - 1), 1)
            pg.draw.line(surf, color, (cx - s + 1, cy - 1), (cx + s - 2, cy - 1), 1)
            pg.draw.line(surf, color, (cx, cy - 1), (cx, cy + s - 1), 1)
        elif kind == "sliders":
            for dy, kx in ((-4, -2), (0, 3), (4, -1)):
                pg.draw.line(surf, color, (cx - s, cy + dy), (cx + s, cy + dy), 1)
                pg.draw.circle(surf, color, (cx + kx, cy + dy), 2)
        elif kind == "play":
            pg.draw.polygon(surf, color, [(cx - 4, cy - 6), (cx + 6, cy), (cx - 4, cy + 6)])
        elif kind == "stop":
            pg.draw.rect(surf, color, pg.Rect(cx - 5, cy - 5, 10, 10))
        elif kind == "terminal":
            pg.draw.lines(surf, color, False, [(cx - 5, cy - 4), (cx - 1, cy), (cx - 5, cy + 4)], 2)
            pg.draw.line(surf, color, (cx + 1, cy + 4), (cx + 6, cy + 4), 2)
        elif kind == "folder":
            pg.draw.rect(surf, color, pg.Rect(cx - 6, cy - 3, 12, 8), 1)
            pg.draw.rect(surf, color, pg.Rect(cx - 6, cy - 5, 5, 3), 1)
        elif kind == "user":
            pg.draw.rect(surf, color, pg.Rect(cx - 3, cy - 6, 6, 6), 1)
            pg.draw.rect(surf, color, pg.Rect(cx - 5, cy + 1, 10, 5), 1)

    def _draw_rect(
        self,
        surf,
        color: tuple[int, int, int],
        rect,
        radius: int = 7,
        border: int = 0,
    ) -> None:
        try:
            self.pg.draw.rect(surf, color, rect, width=border, border_radius=radius)
        except TypeError:
            self.pg.draw.rect(surf, color, rect, border)

    def _clip_text(self, font, text: str, max_px: int) -> str:
        s = str(text or "").replace("\r", "").replace("\n", " ")
        if max_px <= 8 or not s:
            return ""
        if font.size(s)[0] <= max_px:
            return s
        ell = "..."
        ell_w = font.size(ell)[0]
        if max_px <= ell_w:
            return ""
        lo, hi = 0, len(s)
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if font.size(s[:mid])[0] + ell_w <= max_px:
                lo = mid
            else:
                hi = mid - 1
        return s[:lo].rstrip() + ell

    def _draw_text(
        self,
        surf,
        font,
        text: str,
        x: int,
        y: int,
        color: tuple[int, int, int] = C_TEXT,
        max_px: int | None = None,
    ) -> int:
        shown = self._clip_text(font, text, max_px) if max_px is not None else str(text or "")
        if not shown:
            return 0
        img = font.render(shown, True, color)
        surf.blit(img, (x, y))
        return img.get_width()

    def _draw_pill(
        self,
        surf,
        x: int,
        y: int,
        text: str,
        bg: tuple[int, int, int],
        fg: tuple[int, int, int],
        border: tuple[int, int, int] | None = None,
    ) -> int:
        """Draws a compact Modrinth/dev pill badge and returns its pixel width."""
        img = self.f_mono_sm.render(str(text), True, fg)
        pw = img.get_width() + 12
        ph = 18
        r = self.pg.Rect(x, y, pw, ph)
        self._draw_rect(surf, bg, r, radius=5)
        if border:
            self._draw_rect(surf, border, r, radius=5, border=1)
        surf.blit(img, (x + 6, y + (ph - img.get_height()) // 2))
        return pw

    def _draw_scrollbar(
        self,
        surf,
        track_rect,
        total_items: int,
        visible_items: int,
        scroll_pos: int,
    ) -> None:
        """Draws a crisp minimal scrollbar along the right edge of scrollable lists."""
        if total_items <= visible_items or track_rect.h < 24:
            return
        pg = self.pg
        bar = pg.Rect(track_rect.right - 7, track_rect.y + 6, 4, track_rect.h - 12)
        self._draw_rect(surf, (30, 34, 44), bar, radius=2)
        ratio = visible_items / float(total_items)
        thumb_h = max(24, int(bar.h * ratio))
        max_sc = max(1, total_items - visible_items)
        frac = max(0.0, min(1.0, scroll_pos / float(max_sc)))
        ty = bar.y + int((bar.h - thumb_h) * frac)
        self._draw_rect(surf, self.C_BORDER_HI, pg.Rect(bar.x, ty, bar.w, thumb_h), radius=2)

    def _button(
        self,
        surf,
        rect,
        label: str,
        on_click,
        bg: tuple[int, int, int] = C_CARD,
        hover_bg: tuple[int, int, int] = C_CARD_HOVER,
        fg: tuple[int, int, int] = C_TEXT,
        border_color: tuple[int, int, int] | None = C_BORDER,
        font=None,
        enabled: bool = True,
        register: bool = True,
        icon: str | None = None,
        align: str = "center",
    ) -> None:
        fnt = font or self.f_bold
        hovered = enabled and register and rect.collidepoint(self._mouse_pos)
        fill = (hover_bg if hovered else bg) if enabled else (24, 27, 34)
        text_col = fg if enabled else self.C_DIM
        self._draw_rect(surf, fill, rect, radius=7)
        if border_color is not None:
            bcol = self.C_BORDER_HI if (hovered and border_color == self.C_BORDER) else border_color
            self._draw_rect(surf, bcol, rect, radius=7, border=1)

        pad_icon = 22 if icon else 0
        shown = self._clip_text(fnt, label, rect.w - 14 - pad_icon)
        img = fnt.render(shown, True, text_col)
        ty = rect.y + (rect.h - img.get_height()) // 2
        if align == "left":
            tx = rect.x + 12 + pad_icon
            if icon:
                self._draw_icon(surf, icon, rect.x + 18, rect.y + rect.h // 2, text_col, s=6)
        else:
            total_w = img.get_width() + (18 if icon else 0)
            start_x = rect.x + (rect.w - total_w) // 2
            if icon:
                self._draw_icon(surf, icon, start_x + 6, rect.y + rect.h // 2, text_col, s=5)
                tx = start_x + 18
            else:
                tx = start_x
        surf.blit(img, (tx, ty))
        if enabled and register and on_click is not None:
            self._hitboxes.append((rect, on_click))

    def _input_box(
        self,
        surf,
        rect,
        key: str,
        value: str,
        placeholder: str = "",
        register: bool = True,
        mono: bool = False,
        prefix: str = "",
    ) -> None:
        focused = self.focused_input == key
        self._draw_rect(surf, self.C_INPUT_BG, rect, radius=6)
        bcol = self.C_ACCENT if focused else self.C_BORDER
        self._draw_rect(surf, bcol, rect, radius=6, border=2 if focused else 1)

        fnt = self.f_mono if mono else self.f_body
        px = rect.x + 10
        if prefix:
            pw = self._draw_text(
                surf, self.f_mono_b, prefix, px, rect.y + (rect.h - 14) // 2, self.C_ACCENT
            )
            px += pw + 6

        inner_w = max(20, rect.right - px - 10)
        caret = "_" if (mono and focused and int(time.time() * 2) % 2 == 0) else (
            "|" if (focused and int(time.time() * 2) % 2 == 0) else ""
        )
        if value:
            shown = value
            while shown and fnt.size(shown)[0] > inner_w - 8:
                shown = shown[1:]
            self._draw_text(
                surf, fnt, shown + caret, px, rect.y + (rect.h - fnt.get_height()) // 2, self.C_TEXT
            )
        else:
            self._draw_text(
                surf,
                fnt,
                caret + placeholder,
                px,
                rect.y + (rect.h - fnt.get_height()) // 2,
                self.C_DIM,
                max_px=inner_w,
            )

        if register:
            self._hitboxes.append((rect, lambda k=key: setattr(self, "focused_input", k)))

    def _is_double_click(self, tag: str) -> bool:
        now = time.monotonic()
        is_dbl = (self._last_click_tag == tag) and ((now - self._last_click_time) <= 0.35)
        self._last_click_tag = None if is_dbl else tag
        self._last_click_time = now
        return is_dbl

    # ---- Background actions ----

    def _stop_active_process(self) -> None:
        msg = self.runner.stop_active()
        self.status_msg = msg
        self.log_open = True

    def _launch_active_profile(self, eula_accepted_override: bool = False) -> None:
        prof = self._active_profile()
        if not prof:
            self.status_msg = "No active profile. Press 'n' or click '+ New Profile' first."
            return
        pname = self.active_profile_name or "profile"

        if prof.get("server") and not eula_accepted_override and not prof.get("accept_eula"):
            eula_dir = _resolve_server_eula_dir(prof)
            if not is_server_eula_accepted(eula_dir):
                self.modal = {
                    "kind": "eula_prompt",
                    "profile_name": pname,
                    "eula_path": str(eula_dir / "eula.txt"),
                }
                self.focused_input = None
                self.status_msg = "Review and accept the Minecraft EULA to launch this server."
                return

        def _task() -> int:
            inst_dir = resolve_path(prof["dir"])
            if prof.get("server"):
                return build_and_launch_server(
                    meta_dir=self.meta_dir,
                    server_dir=inst_dir,
                    loader=prof.get("loader") or DEFAULT_SERVER_LOADER,
                    mc_version=prof.get("mc_version") or DEFAULT_MC_VERSION,
                    loader_version=prof.get("loader_version"),
                    arclight_loader=prof.get("arclight_loader"),
                    custom_path=prof.get("custom_path"),
                    java_path=prof.get("java_path"),
                    min_memory=prof.get("min_mem") or MIN_MEMORY,
                    max_memory=prof.get("max_mem") or MAX_MEMORY,
                    extra_jvm_args=[],
                    extra_server_args=[],
                    accept_eula=bool(prof.get("accept_eula") or eula_accepted_override),
                    server_port=prof.get("server_port"),
                    port_forward=bool(prof.get("port_forward")),
                    tunnel=prof.get("tunnel"),
                    process_callback=self.runner.register_process,
                    cancel_event=self.runner.cancel_event,
                    stream_output=True,
                )
            if prof.get("offline"):
                off = str(prof["offline"])
                auth = {
                    "username": off,
                    "uuid": uuid.uuid3(uuid.NAMESPACE_DNS, f"OfflinePlayer:{off}").hex,
                    "access_token": "0",
                    "user_type": "legacy",
                }
            else:
                auth = authenticate(self.meta_dir, client_id=DEFAULT_MS_CLIENT_ID)
            return build_and_launch_client(
                meta_dir=self.meta_dir,
                profile_dir=inst_dir,
                loader=prof.get("loader") or DEFAULT_CLIENT_LOADER,
                mc_version=prof.get("mc_version") or DEFAULT_MC_VERSION,
                loader_version=prof.get("loader_version"),
                custom_path=prof.get("custom_path"),
                custom_main_class=None,
                java_path=prof.get("java_path"),
                username=auth["username"],
                player_uuid=auth["uuid"],
                access_token=auth["access_token"],
                user_type=auth.get("user_type", "msa"),
                min_memory=prof.get("min_mem") or MIN_MEMORY,
                max_memory=prof.get("max_mem") or MAX_MEMORY,
                extra_jvm_args=[],
                extra_game_args=[],
                process_callback=self.runner.register_process,
                cancel_event=self.runner.cancel_event,
                stream_output=True,
            )

        def _done(code, err) -> None:
            self._refresh_diagnostics()
            if err:
                self.status_msg = f"Launch failed: {err}"
            else:
                self.status_msg = f"'{pname}' exited with code {code}."

        if self.runner.start(f"Launch {pname}", _task, _done):
            self.log_open = True
            self.log_scroll_offset = 0
            self.status_msg = f"Preparing & launching '{pname}'..."

    def _run_search(self) -> None:
        prof = self._active_profile()
        is_srv = bool(prof.get("server")) if prof else False
        q = self.search_query
        src = self.search_source
        ctype = self.search_type
        mc_v = self.search_mc
        ld = self.search_loader
        sort_by = self.search_sort
        page = self.search_page

        def _task():
            return search_content(
                query=q,
                sources_spec=src,
                content_type=ctype,
                mc_version=mc_v,
                loader=ld,
                sort_by=sort_by,
                limit=25,
                page=page,
                is_server=is_srv,
                cf_api_key=self.cf_api_key,
            )

        def _done(res, err) -> None:
            if err:
                self.status_msg = f"Search error: {err}"
                return
            items, warns = res
            self.search_results = items
            self.search_warnings = warns
            self.search_idx = 0
            self.search_scroll = 0
            self.status_msg = f"Found {len(items)} result(s) on page {page}."

        if self.runner.start("Search", _task, _done):
            self.status_msg = f'Searching "{q or "(browse)"}"...'

    def _install_spec(self, spec: str, ctype: str = "auto") -> None:
        prof = self._active_profile()
        inst_dir = self._active_instance_dir()
        is_srv = bool(prof.get("server")) if prof else False
        mc_v = self.search_mc or (prof.get("mc_version") if prof else DEFAULT_MC_VERSION)
        ld = self.search_loader or (prof.get("loader") if prof else DEFAULT_CLIENT_LOADER)

        def _task():
            return install_content_spec(
                raw_spec=spec,
                instance_dir=inst_dir,
                content_type=ctype,
                mc_version=mc_v,
                loader=ld,
                is_server=is_srv,
                mods_cache_dir=self.mods_cache_dir,
                cf_api_key=self.cf_api_key,
            )

        def _done(_res, err) -> None:
            self._refresh_installed()
            self._refresh_diagnostics()
            if err:
                self.status_msg = f"Install failed: {err}"
            else:
                self.status_msg = f"Installed {spec} into {inst_dir.name}."

        if self.runner.start(f"Install {spec}", _task, _done):
            self.log_open = True
            self.log_scroll_offset = 0
            self.status_msg = f"Installing {spec}..."

    def _open_project_info(self, item: dict) -> None:
        spec = item["install_spec"]
        ctype = item.get("content_type") or self.search_type

        def _task():
            return inspect_content_info(spec, cf_api_key=self.cf_api_key)

        def _done(info, err) -> None:
            if err or not info:
                self.status_msg = f"Could not load project info: {err}"
                return
            self.modal = {
                "kind": "project_info",
                "info": info,
                "ctype": ctype,
                "sub_tab": 0,
                "scroll": 0,
                "ver_idx": 0,
            }
            self.focused_input = None
            self.status_msg = f"Inspecting {info.get('title', spec)}."

        if self.runner.start(f"Inspect {spec}", _task, _done):
            self.status_msg = f"Loading details for {item.get('title', spec)}..."

    def _inspect_modpack(self) -> None:
        src = strip_quotes(self.modpack_input)
        if not src:
            self.status_msg = "Enter or browse a .mrpack/.zip path or URL first."
            return

        def _task():
            info, tmp_p, is_tmp = inspect_modpack_source(src)
            if is_tmp and tmp_p.exists():
                tmp_p.unlink(missing_ok=True)
            return info

        def _done(info, err) -> None:
            if err:
                self.status_msg = f"Modpack inspect error: {err}"
                return
            self.modpack_source = src
            self.modpack_info = info
            self.status_msg = f"Loaded {info['format_label']}: {info['name']}"

        if self.runner.start("Inspect Modpack", _task, _done):
            self.status_msg = "Inspecting modpack..."

    def _install_loaded_modpack(self, create_new: bool = False) -> None:
        if not self.modpack_source or not self.modpack_info:
            self.status_msg = "Inspect a modpack first."
            return
        if create_new:
            default_name = self.modpack_info.get("name") or "modpack"
            self._open_text_input_modal(
                "Create Profile from Modpack",
                default_name,
                self._do_create_profile_from_modpack,
            )
            return

        inst_dir = self._active_instance_dir()
        prof = self._active_profile()
        is_srv = bool(prof.get("server")) if prof else False
        src = self.modpack_source

        def _task():
            return install_modpack(
                src,
                inst_dir,
                cf_api_key=self.cf_api_key,
                mods_cache_dir=self.mods_cache_dir,
                side="server" if is_srv else "client",
            )

        def _done(_res, err) -> None:
            self._refresh_diagnostics()
            self.status_msg = (
                f"Modpack install failed: {err}"
                if err
                else f"Installed modpack into {inst_dir.name}."
            )

        if self.runner.start("Install Modpack", _task, _done):
            self.log_open = True
            self.status_msg = f"Installing modpack into {inst_dir.name}..."

    def _do_create_profile_from_modpack(self, pname: str) -> None:
        if not pname or not self.modpack_source or not self.modpack_info:
            return
        pdir = str((Path.cwd() / "instances" / sanitize_filename(pname)).resolve())
        self.profiles[pname] = {
            "name": pname,
            "server": False,
            "loader": self.modpack_info.get("loader") or DEFAULT_CLIENT_LOADER,
            "loader_version": self.modpack_info.get("loader_version"),
            "mc_version": self.modpack_info.get("mc_version") or DEFAULT_MC_VERSION,
            "dir": pdir,
            "min_mem": MIN_MEMORY,
            "max_mem": MAX_MEMORY,
        }
        save_saved_profiles(self.meta_dir, self.profiles)
        self._reload_profiles(select_name=pname)
        src = self.modpack_source

        def _task():
            return install_modpack(
                src,
                Path(pdir),
                cf_api_key=self.cf_api_key,
                mods_cache_dir=self.mods_cache_dir,
                side="client",
            )

        def _done(_res, err) -> None:
            self._refresh_diagnostics()
            self.status_msg = (
                f"Modpack install failed: {err}"
                if err
                else f"Created & installed profile '{pname}'."
            )

        if self.runner.start(f"Install Modpack -> {pname}", _task, _done):
            self.log_open = True
            self.status_msg = f"Installing modpack into new profile '{pname}'..."

    # ---- Command Palette & Modals ----

    def _build_palette_commands(self) -> list[tuple[str, str, object]]:
        """Builds the live list of (title, category/shortcut, callback) entries for Ctrl+K."""
        cmds: list[tuple[str, str, object]] = [
            ("Launch Active Profile", "ACTION | Enter", self._launch_active_profile),
            ("Stop / Force Kill Running Process", "ACTION", self._stop_active_process),
            ("Create New Profile", "PROFILE | n", lambda: self._open_profile_modal(edit=False)),
            ("Edit Active Profile", "PROFILE | e", lambda: self._open_profile_modal(edit=True)),
            ("Open Active Instance Folder", "PROFILE", self._open_active_folder),
            ("Focus Discover Search", "NAV | /", self._focus_search_tab),
            ("Go to Profiles", "NAV | 1", lambda: self._switch_tab(0)),
            ("Go to Discover (Search)", "NAV | 2", lambda: self._switch_tab(1)),
            ("Go to Library (Installed)", "NAV | 3", lambda: self._switch_tab(2)),
            ("Go to Modpacks", "NAV | 4", lambda: self._switch_tab(3)),
            ("Go to System & Account", "NAV | 5", lambda: self._switch_tab(4)),
            ("Go to Skins (Library / Browser / Editor)", "NAV | 6", lambda: self._switch_tab(5)),
            ("Open 64x64 Skin Editor", "SKINS", lambda: self._open_skins_tab("editor")),
            ("Toggle Dev Console Drawer", "VIEW | `", self._toggle_console_drawer),
            ("Reset Resizable Panel Sizes", "VIEW", self._reset_panel_layout),
            (
                f"Toggle Real Icons (currently {'ON' if self.show_real_icons else 'OFF'})",
                "VIEW",
                self._toggle_real_icons,
            ),
            ("Clear Console Output", "VIEW", self._clear_console),
            ("Install Content by Spec...", "CONTENT", self._open_install_spec_modal),
            ("Open Skin Picker & Library", "SKINS", self._open_skin_picker_modal),
            ("Browse Online Skins (MineSkin/Skindex/SkinMC)", "SKINS", lambda: self._open_skin_picker_modal("browse")),
            ("Upload Skin from File...", "SKINS", lambda: self._pg_skin_upload_file(save_only=False)),
            ("Upload Skin from URL...", "SKINS", lambda: self._pg_skin_upload_url(save_only=False)),
            ("Import Skin from Player Username...", "SKINS", self._pg_skin_import_player),
            ("Microsoft Account Sign-In", "AUTH", lambda: self._run_auth(force=False)),
            ("Force Re-Authenticate Microsoft", "AUTH", lambda: self._run_auth(force=True)),
            ("Logout Microsoft Session", "AUTH", self._do_logout),
            ("Clear ~/.mcmodscache", "CACHE", self._confirm_clear_mods_cache),
            ("Refresh Environment Diagnostics", "SYSTEM", self._refresh_diagnostics),
            ("Show Keyboard Shortcuts", "HELP | ?", self._open_help_modal),
        ]
        for idx, pname in enumerate(self.profile_names):
            p = self.profiles[pname]
            tag = f"{'SRV' if p.get('server') else 'CLI'} {p.get('loader', '?')}/{p.get('mc_version', '?')}"
            cmds.append((f"Select Profile: {pname}", tag, lambda i=idx: self._select_profile_and_show(i)))
            cmds.append((f"Launch Profile: {pname}", tag, lambda i=idx: self._select_and_launch_profile(i)))
        return cmds

    def _open_command_palette(self) -> None:
        self.modal = {
            "kind": "palette",
            "query": "",
            "idx": 0,
            "commands": self._build_palette_commands(),
        }
        self.focused_input = "modal:palette"

    def _palette_filtered(self) -> list[tuple[str, str, object]]:
        if not self.modal or self.modal.get("kind") != "palette":
            return []
        q = self.modal["query"].strip().lower()
        cmds = self.modal["commands"]
        if not q:
            return cmds
        tokens = q.split()
        return [
            c for c in cmds
            if all(t in f"{c[0]} {c[1]}".lower() for t in tokens)
        ]

    def _execute_palette_selection(self) -> None:
        items = self._palette_filtered()
        if not items or not self.modal:
            self._close_modal()
            return
        idx = max(0, min(self.modal["idx"], len(items) - 1))
        cb = items[idx][2]
        self._close_modal()
        cb()

    def _open_help_modal(self) -> None:
        self.modal = {"kind": "help"}
        self.focused_input = None

    def _open_install_spec_modal(self) -> None:
        self._open_text_input_modal(
            "Install Spec (modrinth:sodium, hangar:ViaVersion, github:owner/repo, URL)",
            "",
            lambda spec: self._install_spec(spec) if spec else None,
        )

    def _open_profile_modal(self, edit: bool = False) -> None:
        existing = self._active_profile() if edit else None
        if edit and not existing:
            self.status_msg = "No profile selected to edit."
            return
        is_srv = bool(existing.get("server")) if existing else False
        self.modal = {
            "kind": "profile_form",
            "edit": edit,
            "orig_name": self.active_profile_name if edit else None,
            "server": is_srv,
            "loader": (existing.get("loader") if existing else None)
            or (DEFAULT_SERVER_LOADER if is_srv else DEFAULT_CLIENT_LOADER),
            "fields": {
                "name": (self.active_profile_name or "") if edit else "",
                "mc_version": (existing.get("mc_version") if existing else None) or DEFAULT_MC_VERSION,
                "dir": (existing.get("dir") if existing else None)
                or str((Path.cwd() / "instances" / "my-profile").resolve()),
                "max_mem": (existing.get("max_mem") if existing else None) or MAX_MEMORY,
                "custom_path": (existing.get("custom_path") or "") if existing else "",
            },
        }
        self.focused_input = "modal:mc_version" if edit else "modal:name"

    def _save_profile_modal(self) -> None:
        if not self.modal or self.modal.get("kind") != "profile_form":
            return
        fields = self.modal["fields"]
        name = fields["name"].strip()
        if not name:
            self.status_msg = "Profile name cannot be empty."
            return
        if not self.modal["edit"] and name in self.profiles:
            self.status_msg = f"Profile '{name}' already exists."
            return
        inst_dir = strip_quotes(fields["dir"]) or str(
            (Path.cwd() / ("servers" if self.modal["server"] else "instances") / sanitize_filename(name)).resolve()
        )
        orig_name = self.modal.get("orig_name")
        base = dict(self.profiles.get(orig_name, {})) if orig_name else {}
        if orig_name and orig_name != name and orig_name in self.profiles:
            del self.profiles[orig_name]
        base.update({
            "name": name,
            "server": bool(self.modal["server"]),
            "loader": self.modal["loader"],
            "mc_version": fields["mc_version"].strip() or DEFAULT_MC_VERSION,
            "dir": str(resolve_path(inst_dir)),
            "min_mem": base.get("min_mem") or MIN_MEMORY,
            "max_mem": fields["max_mem"].strip() or MAX_MEMORY,
            "custom_path": strip_quotes(fields["custom_path"]) or None,
        })
        self.profiles[name] = base
        save_saved_profiles(self.meta_dir, self.profiles)
        self._reload_profiles(select_name=name)
        self.modal = None
        self.focused_input = None
        self.status_msg = f"Saved profile '{name}'."

    def _open_text_input_modal(self, title: str, initial: str, on_submit) -> None:
        self.modal = {
            "kind": "text_input",
            "title": title,
            "value": initial,
            "on_submit": on_submit,
        }
        self.focused_input = "modal:value"

    def _submit_text_modal(self) -> None:
        if not self.modal or self.modal.get("kind") != "text_input":
            return
        cb = self.modal.get("on_submit")
        val = strip_quotes(self.modal.get("value", ""))
        self.modal = None
        self.focused_input = None
        if cb is not None:
            cb(val)

    def _open_confirm_modal(self, title: str, message: str, on_confirm) -> None:
        self.modal = {
            "kind": "confirm",
            "title": title,
            "message": message,
            "on_confirm": on_confirm,
        }
        self.focused_input = None

    def _get_panel_size(self, name: str) -> int:
        if name == "rail":
            return int(self.rail_width)
        if name == "console":
            return int(self.log_height)
        if name == "inspector":
            return int(self.inspector_width)
        if name == "facets":
            return int(self.facet_width)
        return 200

    def _apply_panel_drag(self, pos: tuple[int, int]) -> None:
        if not self._active_drag:
            return
        name = self._active_drag["name"]
        sx, sy = self._active_drag["start_pos"]
        start_val = int(self._active_drag["start_val"])
        dx = pos[0] - sx
        dy = pos[1] - sy

        if name == "rail":
            max_rail = max(180, min(380, self.width - 520))
            self.rail_width = max(156, min(max_rail, start_val + dx))
        elif name == "console":
            max_con = max(120, self.height - 220)
            self.log_height = max(96, min(max_con, start_val - dy))
            self._console_expanded = False
        elif name == "inspector":
            self.inspector_width = max(210, min(480, start_val - dx))
        elif name == "facets":
            self.facet_width = max(168, min(360, start_val + dx))

    def _draw_splitter(self, surf, name: str, orient: str, rect, active: bool) -> None:
        """Draws and registers a draggable splitter handle (orient: 'h' for left/right, 'v' for up/down)."""
        if not active:
            return
        pg = self.pg
        self._splitters.append((name, orient, rect))
        is_drag = bool(self._active_drag and self._active_drag.get("name") == name)
        hovered = is_drag or rect.collidepoint(self._mouse_pos)
        if hovered:
            col = self.C_ACCENT if is_drag else self.C_BORDER_HI
            if orient == "h":
                cx = rect.centerx
                pg.draw.line(surf, col, (cx, rect.y + 4), (cx, rect.bottom - 4), 2)
                pg.draw.rect(surf, col, pg.Rect(cx - 2, rect.centery - 14, 4, 28), border_radius=2)
            else:
                cy = rect.centery
                pg.draw.line(surf, col, (rect.x + 4, cy), (rect.right - 4, cy), 2)
                pg.draw.rect(surf, col, pg.Rect(rect.centerx - 18, cy - 2, 36, 4), border_radius=2)
        else:
            # Subtle centered grip pill so splitters are discoverable without visual clutter
            if orient == "h":
                pg.draw.rect(surf, self.C_BORDER, pg.Rect(rect.centerx - 1, rect.centery - 10, 2, 20))
            else:
                pg.draw.rect(surf, self.C_BORDER, pg.Rect(rect.centerx - 14, rect.centery - 1, 28, 2))

    def _update_cursor(self) -> None:
        """Switches the OS mouse cursor to a resize arrow when hovering or dragging a splitter."""
        pg = self.pg
        desired = "arrow"
        if self._active_drag:
            desired = "ew" if self._active_drag["orient"] == "h" else "ns"
        elif self.modal is None:
            for _name, orient, rect in self._splitters:
                if rect.collidepoint(self._mouse_pos):
                    desired = "ew" if orient == "h" else "ns"
                    break
        if desired == self._cursor_kind:
            return
        self._cursor_kind = desired
        try:
            cur_map = {
                "arrow": pg.SYSTEM_CURSOR_ARROW,
                "ew": pg.SYSTEM_CURSOR_SIZEWE,
                "ns": pg.SYSTEM_CURSOR_SIZENS,
            }
            pg.mouse.set_cursor(cur_map[desired])
        except Exception:
            pass

    def _toggle_console_expand_pg(self) -> None:
        max_con = max(160, self.height - 220)
        if not self._console_expanded:
            self._saved_log_height = self.log_height
            self.log_height = max(220, int(self.height * 0.62))
            self.log_height = min(self.log_height, max_con)
            self._console_expanded = True
        else:
            self.log_height = max(96, min(max_con, self._saved_log_height))
            self._console_expanded = False

    def _reset_panel_layout(self) -> None:
        self.rail_width = 212
        self.inspector_width = 278
        self.facet_width = 212
        self.log_height = 175
        self._console_expanded = False
        self.status_msg = "Reset all panel sizes to defaults."

    def _toggle_console_drawer(self) -> None:
        self.log_open = not self.log_open
        if self.log_open:
            self.log_scroll_offset = 0

    def _clear_console(self) -> None:
        self.log_lines.clear()
        self.log_scroll_offset = 0

    def _focus_search_tab(self) -> None:
        self.tab = 1
        self.focused_input = "search_query"

    def _open_active_folder(self) -> None:
        target = self._active_instance_dir()
        if _open_folder_in_os(target):
            self.status_msg = f"Opened folder: {target}"
        else:
            self.status_msg = f"Could not open folder: {target}"

    def _select_profile_and_show(self, idx: int) -> None:
        self._select_profile(idx)
        self.tab = 0

    def _switch_tab(self, idx: int) -> None:
        if 0 <= idx < len(self.NAV_ITEMS):
            self.tab = idx
            self.focused_input = None
            if idx == 2:
                self._refresh_installed()
            elif idx == 4:
                self._refresh_diagnostics()
            elif idx == 5:
                self._refresh_skins_tab()

    # ---- Main Layout Rendering ----

    def _render(self, screen) -> None:
        pg = self.pg
        self._hitboxes = []
        self._scroll_zones = []
        self._splitters = []
        screen.fill(self.C_BG)

        rail_w = max(156, min(380, int(self.rail_width), self.width - 520))
        header_h = 54
        status_h = 26
        max_drawer_h = max(110, self.height - header_h - status_h - 140)
        drawer_h = max(96, min(max_drawer_h, int(self.log_height))) if self.log_open else 0
        main_x = rail_w
        main_w = self.width - rail_w
        content_y = header_h
        content_h = max(140, self.height - header_h - drawer_h - status_h)
        bg_active = self.modal is None

        # 1. Left Modrinth-Style Navigation Rail
        pg.draw.rect(screen, self.C_RAIL, pg.Rect(0, 0, rail_w, self.height - status_h))
        pg.draw.line(screen, self.C_BORDER, (rail_w - 1, 0), (rail_w - 1, self.height - status_h))

        # Brand badge + title
        brand_box = pg.Rect(14, 12, 30, 30)
        self._draw_rect(screen, self.C_ACCENT_DARK, brand_box, radius=8)
        self._draw_rect(screen, self.C_ACCENT, brand_box, radius=8, border=1)
        self._draw_icon(screen, "grid", brand_box.centerx, brand_box.centery, self.C_ACCENT, s=6)
        self._draw_text(screen, self.f_heading, "MC Launcher", 52, 11, self.C_TEXT)
        self._draw_text(screen, self.f_mono_sm, f"v{LAUNCHER_VERSION} // dev", 52, 29, self.C_ACCENT)

        # Command Palette quick bar (VS Code / Modrinth / TUI style)
        pal_rect = pg.Rect(14, 54, rail_w - 28, 30)
        self._button(
            screen,
            pal_rect,
            "Commands...   ^K",
            self._open_command_palette,
            bg=self.C_INPUT_BG,
            hover_bg=self.C_CARD,
            fg=self.C_MUTED,
            border_color=self.C_BORDER,
            font=self.f_mono_sm,
            icon="terminal",
            align="left",
            register=bg_active,
        )

        self._draw_text(screen, self.f_mono_sm, "WORKSPACE", 16, 98, self.C_DIM)
        nav_y = 116
        for idx, (label, key_hint, icon_name) in enumerate(self.NAV_ITEMS):
            r = pg.Rect(12, nav_y + idx * 40, rail_w - 24, 34)
            is_cur = idx == self.tab
            hovered = bg_active and r.collidepoint(self._mouse_pos)
            fill = self.C_CARD_ACTIVE if is_cur else (self.C_CARD if hovered else self.C_RAIL)
            self._draw_rect(screen, fill, r, radius=7)
            if is_cur:
                pg.draw.rect(screen, self.C_ACCENT, pg.Rect(r.x, r.y + 6, 3, r.h - 12))
                self._draw_rect(screen, (36, 92, 64), r, radius=7, border=1)
            icon_col = self.C_ACCENT if is_cur else (self.C_TEXT if hovered else self.C_MUTED)
            txt_col = self.C_TEXT if (is_cur or hovered) else self.C_MUTED
            self._draw_icon(screen, icon_name, r.x + 20, r.y + r.h // 2, icon_col, s=6)
            self._draw_text(screen, self.f_bold if is_cur else self.f_body, label, r.x + 36, r.y + 9, txt_col)
            # Keyboard hint badge on right
            kh_img = self.f_mono_sm.render(key_hint, True, self.C_ACCENT if is_cur else self.C_DIM)
            screen.blit(kh_img, (r.right - kh_img.get_width() - 10, r.y + 10))
            if bg_active:
                self._hitboxes.append((r, lambda i=idx: self._switch_tab(i)))

        # Running / Active Instance Dock pinned near bottom of sidebar
        dock_h = 112
        dock_y = self.height - status_h - dock_h - 46
        if dock_y > nav_y + len(self.NAV_ITEMS) * 40 + 10:
            dock = pg.Rect(12, dock_y, rail_w - 24, dock_h)
            self._draw_rect(screen, self.C_SURFACE, dock, radius=8)
            self._draw_rect(
                screen,
                self.C_ACCENT if self.runner.has_active_process else self.C_BORDER,
                dock,
                radius=8,
                border=1,
            )
            prof = self._active_profile()
            dot_col = self.C_ACCENT if self.runner.has_active_process else (
                self.C_AMBER if self.runner.busy else self.C_DIM
            )
            pg.draw.circle(screen, dot_col, (dock.x + 15, dock.y + 16), 4)
            hdr_lbl = "RUNNING" if self.runner.has_active_process else ("BUSY" if self.runner.busy else "ACTIVE INSTANCE")
            self._draw_text(screen, self.f_mono_sm, hdr_lbl, dock.x + 25, dock.y + 10, dot_col)
            if prof and self.active_profile_name:
                icon_s = self._get_profile_icon_display(self.active_profile_name, prof, 32)
                screen.blit(icon_s, (dock.x + 10, dock.y + 30))
                self._draw_text(
                    screen, self.f_bold, self.active_profile_name, dock.x + 48, dock.y + 30, self.C_TEXT, max_px=dock.w - 56
                )
                self._draw_text(
                    screen,
                    self.f_mono_sm,
                    f"{prof.get('loader', '?')} {prof.get('mc_version', '?')}",
                    dock.x + 48,
                    dock.y + 47,
                    self.C_MUTED,
                    max_px=dock.w - 56,
                )
                self._button(
                    screen,
                    pg.Rect(dock.x + 10, dock.bottom - 32, dock.w - 20, 24),
                    "Open Folder",
                    self._open_active_folder,
                    bg=self.C_CARD,
                    hover_bg=self.C_CARD_HOVER,
                    fg=self.C_MUTED,
                    font=self.f_small,
                    icon="folder",
                    register=bg_active,
                )
            else:
                self._draw_text(screen, self.f_small, "No profile selected", dock.x + 12, dock.y + 38, self.C_MUTED)
                self._draw_text(screen, self.f_mono_sm, "Press 'n' to create", dock.x + 12, dock.y + 56, self.C_DIM)

        # Console drawer toggle button at bottom of sidebar
        con_btn = pg.Rect(12, self.height - status_h - 36, rail_w - 24, 28)
        self._button(
            screen,
            con_btn,
            "Console [`]  " + ("ON" if self.log_open else "OFF"),
            self._toggle_console_drawer,
            bg=self.C_CARD_ACTIVE if self.log_open else self.C_SURFACE,
            hover_bg=self.C_CARD,
            fg=self.C_ACCENT if self.log_open else self.C_MUTED,
            border_color=(36, 92, 64) if self.log_open else self.C_BORDER,
            font=self.f_mono_sm,
            icon="terminal",
            align="left",
            register=bg_active,
        )

        # 2. Top Header Bar
        pg.draw.rect(screen, self.C_SURFACE, pg.Rect(main_x, 0, main_w, header_h))
        pg.draw.line(screen, self.C_BORDER, (main_x, header_h - 1), (self.width, header_h - 1))

        tab_title = self.NAV_ITEMS[self.tab][0]
        self._draw_text(screen, self.f_title, tab_title, main_x + 20, 15, self.C_TEXT)

        if self.runner.busy:
            spinner = "|/-\\"[int(time.time() * 7) % 4]
            self._draw_pill(
                screen,
                main_x + 150,
                18,
                f"{spinner} {self.runner.current_task}",
                (48, 38, 18),
                self.C_AMBER,
                border=(120, 86, 24),
            )

        # Header Right Actions: Real Icons Toggle, Help (?), Stop/Force Kill, Play/Launch
        self._button(
            screen,
            pg.Rect(self.width - 428, 11, 88, 32),
            f"Icons: {'ON' if self.show_real_icons else 'OFF'}",
            self._toggle_real_icons,
            bg=self.C_CARD_ACTIVE if self.show_real_icons else self.C_CARD,
            hover_bg=self.C_CARD_ACTIVE if self.show_real_icons else self.C_CARD_HOVER,
            fg=self.C_ACCENT if self.show_real_icons else self.C_MUTED,
            border_color=self.C_ACCENT if self.show_real_icons else self.C_BORDER,
            font=self.f_mono_sm,
            register=bg_active,
        )

        self._button(
            screen,
            pg.Rect(self.width - 332, 11, 32, 32),
            "?",
            self._open_help_modal,
            bg=self.C_CARD,
            hover_bg=self.C_CARD_HOVER,
            fg=self.C_MUTED,
            font=self.f_mono_b,
            register=bg_active,
        )

        stop_label = (
            "Force Kill"
            if (self.runner.stop_requested and self.runner.has_active_process)
            else "Stop"
        )
        self._button(
            screen,
            pg.Rect(self.width - 292, 11, 112, 32),
            stop_label,
            self._stop_active_process,
            bg=self.C_DANGER,
            hover_bg=self.C_DANGER_HOVER,
            fg=self.C_TEXT,
            border_color=None,
            icon="stop",
            enabled=(self.runner.has_active_process or self.runner.busy),
            register=bg_active,
        )

        self._button(
            screen,
            pg.Rect(self.width - 172, 11, 156, 32),
            "Launch Active",
            self._launch_active_profile,
            bg=self.C_ACCENT,
            hover_bg=self.C_ACCENT_HOVER,
            fg=(10, 20, 14),
            border_color=None,
            icon="play",
            enabled=(self._active_profile() is not None and not self.runner.busy),
            register=bg_active,
        )

        # 3. Main Content Workspace
        body_rect = pg.Rect(main_x, content_y, main_w, content_h)
        if self.tab == 0:
            self._render_profiles(screen, body_rect, bg_active)
        elif self.tab == 1:
            self._render_search(screen, body_rect, bg_active)
        elif self.tab == 2:
            self._render_installed(screen, body_rect, bg_active)
        elif self.tab == 3:
            self._render_modpacks(screen, body_rect, bg_active)
        elif self.tab == 4:
            self._render_account(screen, body_rect, bg_active)
        else:
            self._render_skins_tab(screen, body_rect, bg_active)

        # 4. Interactive Dev Console Drawer
        if self.log_open and drawer_h > 0:
            drawer_rect = pg.Rect(main_x, self.height - status_h - drawer_h, main_w, drawer_h)
            self._render_console_drawer(screen, drawer_rect, bg_active)

        # Draggable splitters for Left Rail and Bottom Console Drawer
        self._draw_splitter(
            screen, "rail", "h", pg.Rect(rail_w - 4, 0, 8, self.height - status_h), bg_active
        )
        if self.log_open and drawer_h > 0:
            self._draw_splitter(
                screen,
                "console",
                "v",
                pg.Rect(main_x, self.height - status_h - drawer_h - 4, main_w, 8),
                bg_active,
            )

        # 5. Neovim / tmux-Style Bottom Statusline
        self._render_statusline(screen, pg.Rect(0, self.height - status_h, self.width, status_h))

        # 6. Modal Overlay
        if self.modal is not None:
            self._render_modal(screen)

    def _render_console_drawer(self, screen, rect, active: bool) -> None:
        pg = self.pg
        pg.draw.rect(screen, self.C_LOG_BG, rect)
        pg.draw.line(screen, self.C_BORDER, (rect.x, rect.y), (rect.right, rect.y))

        # Console header strip
        hdr = pg.Rect(rect.x, rect.y, rect.w, 26)
        pg.draw.rect(screen, self.C_SURFACE, hdr)
        self._draw_icon(screen, "terminal", hdr.x + 14, hdr.centery, self.C_ACCENT, s=5)
        lbl = "DEV CONSOLE"
        if self.runner.active_is_server and self.runner.active_pid:
            lbl += f"  (SERVER PID {self.runner.active_pid} — stdin live)"
        elif self.runner.active_pid:
            lbl += f"  (CLIENT PID {self.runner.active_pid})"
        self._draw_text(screen, self.f_mono_b, lbl, hdr.x + 26, hdr.y + 6, self.C_TEXT, max_px=hdr.w - 296)

        self._button(
            screen,
            pg.Rect(hdr.right - 224, hdr.y + 3, 70, 20),
            "Restore" if self._console_expanded else "Expand",
            self._toggle_console_expand_pg,
            bg=self.C_CARD,
            hover_bg=self.C_CARD_HOVER,
            fg=self.C_CYAN,
            font=self.f_mono_sm,
            register=active,
        )
        self._button(
            screen,
            pg.Rect(hdr.right - 148, hdr.y + 3, 66, 20),
            "Bottom",
            lambda: setattr(self, "log_scroll_offset", 0),
            bg=self.C_CARD,
            hover_bg=self.C_CARD_HOVER,
            fg=self.C_MUTED,
            font=self.f_mono_sm,
            enabled=self.log_scroll_offset > 0,
            register=active,
        )
        self._button(
            screen,
            pg.Rect(hdr.right - 76, hdr.y + 3, 66, 20),
            "Clear",
            self._clear_console,
            bg=self.C_CARD,
            hover_bg=self.C_CARD_HOVER,
            fg=self.C_MUTED,
            font=self.f_mono_sm,
            register=active,
        )

        # Log lines viewport (clipped)
        inp_h = 28
        log_view = pg.Rect(rect.x, hdr.bottom, rect.w, max(24, rect.h - hdr.h - inp_h))
        line_h = 16
        avail_lines = max(1, (log_view.h - 8) // line_h)
        max_off = max(0, len(self.log_lines) - avail_lines)
        self.log_scroll_offset = max(0, min(self.log_scroll_offset, max_off))

        if active:
            self._scroll_zones.append(
                (
                    log_view,
                    lambda d, mo=max_off: setattr(
                        self, "log_scroll_offset", max(0, min(mo, self.log_scroll_offset + d * 2))
                    ),
                )
            )

        end_idx = len(self.log_lines) - self.log_scroll_offset
        start_idx = max(0, end_idx - avail_lines)
        old_clip = screen.get_clip()
        screen.set_clip(log_view)
        ly = log_view.y + 4
        for ln in self.log_lines[start_idx:end_idx]:
            if "[ERROR]" in ln or "Exception" in ln or "Traceback" in ln:
                col = self.C_DANGER
            elif "[WARN]" in ln:
                col = self.C_AMBER
            elif ln.startswith("> "):
                col = self.C_ACCENT
            elif any(k in ln for k in ("[AUTH]", "[TUNNEL", "[PORT-FWD]", "[INSTALL]", "[COMBO]")):
                col = self.C_CYAN
            elif any(k in ln for k in ("[HTTP]", "[DOWNLOAD]", "[MODS-CACHE]", "[META]")):
                col = self.C_DIM
            else:
                col = self.C_MUTED
            self._draw_text(screen, self.f_mono, ln, log_view.x + 12, ly, col, max_px=log_view.w - 28)
            ly += line_h
        screen.set_clip(old_clip)
        self._draw_scrollbar(
            screen,
            log_view,
            len(self.log_lines),
            avail_lines,
            max(0, max_off - self.log_scroll_offset),
        )

        # Interactive server command input bar
        inp_rect = pg.Rect(rect.x + 8, rect.bottom - inp_h + 1, rect.w - 88, inp_h - 4)
        ph = (
            "Type server command (e.g. list, say hi, op Steve, stop) + Enter..."
            if self.runner.active_is_server
            else "Server console input (active when a Minecraft server is running)..."
        )
        self._input_box(
            screen,
            inp_rect,
            "console_input",
            self.console_input,
            ph,
            register=active,
            mono=True,
            prefix="mc>",
        )
        self._button(
            screen,
            pg.Rect(inp_rect.right + 6, rect.bottom - inp_h + 1, 66, inp_h - 4),
            "Send",
            self._send_console_input,
            bg=self.C_ACCENT_DARK if self.runner.active_is_server else self.C_CARD,
            hover_bg=self.C_CARD_ACTIVE,
            fg=self.C_ACCENT if self.runner.active_is_server else self.C_DIM,
            border_color=self.C_ACCENT if self.runner.active_is_server else self.C_BORDER,
            font=self.f_mono_sm,
            enabled=self.runner.active_is_server,
            register=active,
        )

    def _send_console_input(self) -> None:
        cmd = self.console_input.strip()
        if not cmd:
            return
        if self.runner.send_stdin(cmd):
            self.console_history.append(cmd)
            self.console_hist_idx = -1
            self.console_input = ""
            self.log_scroll_offset = 0

    def _render_statusline(self, screen, rect) -> None:
        pg = self.pg
        pg.draw.rect(screen, self.C_STATUS_BG, rect)
        pg.draw.line(screen, self.C_BORDER, (rect.x, rect.y), (rect.right, rect.y))

        # Mode segment (Vim/lualine style)
        if self.runner.has_active_process:
            mode_txt, mode_bg, mode_fg = " RUNNING ", self.C_ACCENT, (10, 20, 14)
        elif self.focused_input:
            mode_txt, mode_bg, mode_fg = " INSERT ", self.C_CYAN, (10, 18, 26)
        else:
            mode_txt, mode_bg, mode_fg = " NORMAL ", self.C_BLUE, self.C_TEXT

        m_img = self.f_mono_b.render(mode_txt, True, mode_fg)
        mx = rect.x
        mw = m_img.get_width() + 8
        pg.draw.rect(screen, mode_bg, pg.Rect(mx, rect.y + 1, mw, rect.h - 1))
        screen.blit(m_img, (mx + 4, rect.y + (rect.h - m_img.get_height()) // 2))
        cx = mx + mw

        # Active profile segment
        prof = self._active_profile()
        seg2 = (
            f" {self.active_profile_name} ({prof.get('loader', '?')}/{prof.get('mc_version', '?')}) "
            if (prof and self.active_profile_name)
            else " no-profile "
        )
        s2_img = self.f_mono_sm.render(seg2, True, self.C_TEXT)
        s2_w = s2_img.get_width() + 8
        pg.draw.rect(screen, self.C_CARD, pg.Rect(cx, rect.y + 1, s2_w, rect.h - 1))
        screen.blit(s2_img, (cx + 4, rect.y + (rect.h - s2_img.get_height()) // 2))
        cx += s2_w + 10

        # Right-aligned keybinding hints
        hints = "^K:Palette  /:Search  `:Console  ?:Keys"
        h_img = self.f_mono_sm.render(hints, True, self.C_DIM)
        hx = rect.right - h_img.get_width() - 12
        if hx > cx + 80:
            screen.blit(h_img, (hx, rect.y + (rect.h - h_img.get_height()) // 2))

        # Status message in center
        max_msg_w = max(40, hx - cx - 14)
        self._draw_text(
            screen,
            self.f_mono_sm,
            self.status_msg,
            cx,
            rect.y + (rect.h - 13) // 2,
            self.C_MUTED,
            max_px=max_msg_w,
        )

    # ---- Tab 0: Profiles (Modrinth Card Grid + Dev Inspector) ----

    def _render_profiles(self, screen, area, active: bool) -> None:
        pg = self.pg
        pad = 16
        x, y, w, h = area.x + pad, area.y + 12, area.w - pad * 2, area.h - 20

        # Top action bar
        self._button(
            screen,
            pg.Rect(x, y, 134, 32),
            "+ New Profile",
            lambda: self._open_profile_modal(edit=False),
            bg=self.C_ACCENT,
            hover_bg=self.C_ACCENT_HOVER,
            fg=(10, 20, 14),
            border_color=None,
            register=active,
        )
        self._draw_text(
            screen,
            self.f_mono_sm,
            f"{len(self.profile_names)} instance(s)  |  j/k:select  Enter:launch  n:new  e:edit",
            x + 148,
            y + 9,
            self.C_DIM,
            max_px=max(80, w - 160),
        )

        body_y = y + 44
        body_h = max(100, h - 44)
        inspector_w = max(210, min(480, int(self.inspector_width), w - 320)) if w >= 620 else 0
        grid_w = w - (inspector_w + 14 if inspector_w else 0)

        grid_rect = pg.Rect(x, body_y, grid_w, body_h)
        self._draw_rect(screen, self.C_SURFACE, grid_rect, radius=9)
        self._draw_rect(screen, self.C_BORDER, grid_rect, radius=9, border=1)

        if not self.profile_names:
            self._draw_text(
                screen,
                self.f_heading,
                "No profiles yet",
                grid_rect.x + 24,
                grid_rect.y + 28,
                self.C_TEXT,
            )
            self._draw_text(
                screen,
                self.f_body,
                "Click '+ New Profile' (or press 'n') to create a Minecraft client or server instance.",
                grid_rect.x + 24,
                grid_rect.y + 54,
                self.C_MUTED,
                max_px=grid_rect.w - 48,
            )
        else:
            cols = 3 if grid_rect.w >= 760 else (2 if grid_rect.w >= 460 else 1)
            gap = 12
            card_h = 104
            card_w = (grid_rect.w - 28 - gap * (cols - 1)) // cols
            total_rows = (len(self.profile_names) + cols - 1) // cols
            visible_rows = max(1, (grid_rect.h - 20) // (card_h + gap))
            max_scroll = max(0, total_rows - visible_rows)
            self.profile_scroll = max(0, min(self.profile_scroll, max_scroll))

            if active:
                self._scroll_zones.append(
                    (
                        grid_rect,
                        lambda d, ms=max_scroll: setattr(
                            self, "profile_scroll", max(0, min(ms, self.profile_scroll - d))
                        ),
                    )
                )

            old_clip = screen.get_clip()
            screen.set_clip(pg.Rect(grid_rect.x + 2, grid_rect.y + 2, grid_rect.w - 4, grid_rect.h - 4))
            start_i = self.profile_scroll * cols
            end_i = min(len(self.profile_names), (self.profile_scroll + visible_rows + 1) * cols)
            for idx in range(start_i, end_i):
                name = self.profile_names[idx]
                p = self.profiles[name]
                rel_row = (idx // cols) - self.profile_scroll
                col_i = idx % cols
                cx = grid_rect.x + 12 + col_i * (card_w + gap)
                cy = grid_rect.y + 12 + rel_row * (card_h + gap)
                card = pg.Rect(cx, cy, card_w, card_h)
                if card.y > grid_rect.bottom:
                    break

                is_sel = idx == self.profile_idx
                hovered = active and card.collidepoint(self._mouse_pos)
                fill = self.C_CARD_ACTIVE if is_sel else (self.C_CARD_HOVER if hovered else self.C_CARD)
                self._draw_rect(screen, fill, card, radius=9)
                self._draw_rect(
                    screen,
                    self.C_ACCENT if is_sel else (self.C_BORDER_HI if hovered else self.C_BORDER),
                    card,
                    radius=9,
                    border=2 if is_sel else 1,
                )

                # Register card hitbox FIRST so child Play button intercepts clicks properly
                if active and card.bottom <= grid_rect.bottom + 20:
                    self._hitboxes.append((card, lambda i=idx: self._on_profile_card_click(i)))

                # Profile icon tile (real local icon if enabled & found, else procedural)
                loader_name = str(p.get("loader") or "vanilla")
                icon_surf = self._get_profile_icon_display(name, p, 42)
                screen.blit(icon_surf, (card.x + 12, card.y + 12))

                # Title + Pills
                self._draw_text(
                    screen,
                    self.f_heading,
                    name,
                    card.x + 64,
                    card.y + 12,
                    self.C_TEXT,
                    max_px=card.w - 116,
                )
                px = card.x + 64
                side_bg = (30, 52, 86) if p.get("server") else self.C_ACCENT_DARK
                side_fg = self.C_CYAN if p.get("server") else self.C_ACCENT
                px += self._draw_pill(screen, px, card.y + 36, "SRV" if p.get("server") else "CLI", side_bg, side_fg) + 6
                ld_col = self.LOADER_COLORS.get(loader_name.lower(), self.C_MUTED)
                self._draw_pill(screen, px, card.y + 36, f"{loader_name} {p.get('mc_version', '?')}", (26, 30, 38), ld_col)

                # Bottom path + RAM metadata
                self._draw_text(
                    screen,
                    self.f_mono_sm,
                    f"RAM {p.get('min_mem', MIN_MEMORY)}-{p.get('max_mem', MAX_MEMORY)}  |  {Path(p.get('dir', '')).name}",
                    card.x + 12,
                    card.bottom - 24,
                    self.C_DIM,
                    max_px=card.w - 64,
                )

                # Compact round-ish Play button on card corner (Modrinth style)
                play_r = pg.Rect(card.right - 42, card.bottom - 40, 30, 28)
                self._button(
                    screen,
                    play_r,
                    "",
                    lambda i=idx: self._select_and_launch_profile(i),
                    bg=self.C_ACCENT if (is_sel or hovered) else self.C_SURFACE,
                    hover_bg=self.C_ACCENT_HOVER,
                    fg=(10, 20, 14) if (is_sel or hovered) else self.C_ACCENT,
                    border_color=None if (is_sel or hovered) else self.C_BORDER,
                    icon="play",
                    enabled=not self.runner.busy,
                    register=active,
                )
            screen.set_clip(old_clip)
            self._draw_scrollbar(screen, grid_rect, total_rows, visible_rows, self.profile_scroll)

        # Right-hand Instance Inspector Panel + Draggable Splitter
        if inspector_w > 0:
            self._draw_splitter(
                screen, "inspector", "h", pg.Rect(grid_rect.right + 3, body_y, 8, body_h), active
            )
            insp = pg.Rect(grid_rect.right + 14, body_y, inspector_w, body_h)
            self._draw_rect(screen, self.C_SURFACE, insp, radius=9)
            self._draw_rect(screen, self.C_BORDER, insp, radius=9, border=1)
            self._render_profile_inspector(screen, insp, active)

    def _render_profile_inspector(self, screen, rect, active: bool) -> None:
        pg = self.pg
        sel = self._active_profile()
        self._draw_text(screen, self.f_mono_sm, "INSTANCE INSPECTOR", rect.x + 14, rect.y + 12, self.C_DIM)
        pg.draw.line(screen, self.C_BORDER, (rect.x + 12, rect.y + 30), (rect.right - 12, rect.y + 30))

        if not sel or not self.active_profile_name:
            self._draw_text(screen, self.f_body, "Select a profile card to inspect settings.", rect.x + 14, rect.y + 44, self.C_MUTED, max_px=rect.w - 28)
            return

        y = rect.y + 40
        icon_s = self._get_profile_icon_display(self.active_profile_name, sel, 38)
        screen.blit(icon_s, (rect.x + 14, y))
        self._draw_text(screen, self.f_heading, self.active_profile_name, rect.x + 62, y + 2, self.C_TEXT, max_px=rect.w - 76)
        self._draw_text(
            screen,
            self.f_mono_sm,
            f"{'Dedicated Server' if sel.get('server') else 'Game Client'}",
            rect.x + 62,
            y + 22,
            self.C_CYAN if sel.get("server") else self.C_ACCENT,
        )
        y += 50

        meta_rows = [
            ("Loader", f"{sel.get('loader', '?')} ({sel.get('loader_version') or 'latest'})"),
            ("MC Ver", str(sel.get("mc_version", "?"))),
            ("Memory", f"{sel.get('min_mem', MIN_MEMORY)} -> {sel.get('max_mem', MAX_MEMORY)}"),
            ("Folder", str(sel.get("dir", ""))),
        ]
        if sel.get("custom_path"):
            meta_rows.append(("Custom", str(sel["custom_path"])))
        for k, v in meta_rows:
            self._draw_text(screen, self.f_mono_sm, f"{k:<7}", rect.x + 14, y, self.C_DIM)
            self._draw_text(screen, self.f_mono_sm, v, rect.x + 70, y, self.C_TEXT, max_px=rect.w - 84)
            y += 20

        y += 8
        pg.draw.line(screen, self.C_BORDER, (rect.x + 12, y), (rect.right - 12, y))
        y += 12

        # Context-specific toggles
        bw = rect.w - 28
        if sel.get("server"):
            pf_on = bool(sel.get("port_forward"))
            eula_on = bool(sel.get("accept_eula"))
            tun = sel.get("tunnel") or "OFF"
            self._button(
                screen,
                pg.Rect(rect.x + 14, y, bw, 28),
                f"UPnP Port Forward : {'ON' if pf_on else 'OFF'}",
                self._toggle_profile_port_forward,
                bg=self.C_CARD_ACTIVE if pf_on else self.C_CARD,
                fg=self.C_ACCENT if pf_on else self.C_TEXT,
                font=self.f_mono_sm,
                align="left",
                register=active,
            )
            y += 34
            self._button(
                screen,
                pg.Rect(rect.x + 14, y, bw, 28),
                f"Port Tunnel       : {tun}",
                self._cycle_profile_tunnel,
                bg=self.C_CARD_ACTIVE if sel.get("tunnel") else self.C_CARD,
                fg=self.C_ACCENT if sel.get("tunnel") else self.C_TEXT,
                font=self.f_mono_sm,
                align="left",
                register=active,
            )
            y += 34
            self._button(
                screen,
                pg.Rect(rect.x + 14, y, bw, 28),
                f"Auto-Accept EULA  : {'ON' if eula_on else 'Prompt'}",
                self._toggle_profile_eula,
                bg=self.C_CARD_ACTIVE if eula_on else self.C_CARD,
                fg=self.C_ACCENT if eula_on else self.C_TEXT,
                font=self.f_mono_sm,
                align="left",
                register=active,
            )
            y += 38
        else:
            off_lbl = f"Auth: Offline ({sel['offline']})" if sel.get("offline") else "Auth: Microsoft Account"
            self._button(
                screen,
                pg.Rect(rect.x + 14, y, bw, 28),
                off_lbl,
                lambda: self._open_text_input_modal(
                    "Offline Username (leave blank for Microsoft)",
                    sel.get("offline") or "",
                    self._set_profile_offline,
                ),
                font=self.f_mono_sm,
                align="left",
                register=active,
            )
            y += 38

        # Edit / Folder / Delete actions pinned neatly
        half = (bw - 8) // 2
        if y + 68 <= rect.bottom:
            self._button(
                screen,
                pg.Rect(rect.x + 14, y, half, 30),
                "Edit [e]",
                lambda: self._open_profile_modal(edit=True),
                font=self.f_small_b,
                register=active,
            )
            self._button(
                screen,
                pg.Rect(rect.x + 14 + half + 8, y, half, 30),
                "Folder",
                self._open_active_folder,
                font=self.f_small_b,
                icon="folder",
                register=active,
            )
            y += 38
            self._button(
                screen,
                pg.Rect(rect.x + 14, y, bw, 30),
                "Delete Profile",
                self._confirm_delete_profile,
                bg=(52, 24, 28),
                hover_bg=self.C_DANGER,
                fg=self.C_DANGER_HOVER,
                border_color=(110, 42, 46),
                font=self.f_small_b,
                register=active,
            )

    def _on_profile_card_click(self, idx: int) -> None:
        self._select_profile(idx)
        if self._is_double_click(f"profile:{idx}") and not self.runner.busy:
            self._launch_active_profile()

    def _select_profile(self, idx: int) -> None:
        if 0 <= idx < len(self.profile_names):
            self.profile_idx = idx
            self.active_profile_name = self.profile_names[idx]
            self._sync_search_context()
            self._refresh_installed()

    def _select_and_launch_profile(self, idx: int) -> None:
        self._select_profile(idx)
        self._launch_active_profile()

    def _confirm_delete_profile(self) -> None:
        if not self.active_profile_name:
            return
        pname = self.active_profile_name

        def _do() -> None:
            if pname in self.profiles:
                del self.profiles[pname]
                save_saved_profiles(self.meta_dir, self.profiles)
                self._reload_profiles()
                self.status_msg = f"Removed profile '{pname}' (files kept on disk)."

        self._open_confirm_modal("Delete Profile", f"Remove saved profile '{pname}'? (Files on disk are kept)", _do)

    def _toggle_profile_port_forward(self) -> None:
        prof = self._active_profile()
        if prof and prof.get("server"):
            prof["port_forward"] = not bool(prof.get("port_forward"))
            save_saved_profiles(self.meta_dir, self.profiles)
            self.status_msg = f"Port forwarding: {'ON' if prof['port_forward'] else 'OFF'}"

    def _toggle_profile_eula(self) -> None:
        prof = self._active_profile()
        if prof and prof.get("server"):
            prof["accept_eula"] = not bool(prof.get("accept_eula"))
            save_saved_profiles(self.meta_dir, self.profiles)
            self.status_msg = f"Auto-accept EULA: {'ON' if prof['accept_eula'] else 'OFF'}"

    def _cycle_profile_tunnel(self) -> None:
        prof = self._active_profile()
        if prof and prof.get("server"):
            opts = (None,) + TUNNEL_PROVIDERS
            cur = prof.get("tunnel")
            nxt = opts[(opts.index(cur) + 1) % len(opts)] if cur in opts else opts[1]
            prof["tunnel"] = nxt
            save_saved_profiles(self.meta_dir, self.profiles)
            self.status_msg = f"Tunnel provider: {nxt or 'OFF'}"

    def _set_profile_offline(self, val: str) -> None:
        prof = self._active_profile()
        if prof and not prof.get("server"):
            prof["offline"] = val.strip() or None
            save_saved_profiles(self.meta_dir, self.profiles)
            self.status_msg = f"Offline mode: {prof['offline'] or 'disabled (Microsoft)'}"

    # ---- Tab 1: Discover / Search (True Modrinth 2-Column Facet Layout) ----

    def _render_search(self, screen, area, active: bool) -> None:
        pg = self.pg
        pad = 14
        x, y, w, h = area.x + pad, area.y + 12, area.w - pad * 2, area.h - 20

        facet_w = max(168, min(360, int(self.facet_width), w - 380)) if w >= 620 else 0
        feed_x = x + (facet_w + 14 if facet_w else 0)
        feed_w = w - (facet_w + 14 if facet_w else 0)

        # Left Facet Filter Sidebar (Modrinth App style) + Draggable Splitter
        if facet_w > 0:
            facet_rect = pg.Rect(x, y, facet_w, h)
            self._draw_rect(screen, self.C_SURFACE, facet_rect, radius=9)
            self._draw_rect(screen, self.C_BORDER, facet_rect, radius=9, border=1)
            self._render_search_facets(screen, facet_rect, active)
            self._draw_splitter(
                screen, "facets", "h", pg.Rect(x + facet_w + 3, y, 8, h), active
            )

        # Top Search Bar + Sort + Pagination
        q_w = max(140, feed_w - 222)
        self._input_box(
            screen,
            pg.Rect(feed_x, y, q_w, 34),
            "search_query",
            self.search_query,
            "Search mods, plugins, packs, shaders... (Enter)",
            register=active,
            prefix="/",
        )
        self._button(
            screen,
            pg.Rect(feed_x + q_w + 8, y, 88, 34),
            "Search",
            self._run_search,
            bg=self.C_ACCENT,
            hover_bg=self.C_ACCENT_HOVER,
            fg=(10, 20, 14),
            border_color=None,
            enabled=not self.runner.busy,
            register=active,
        )
        # Pagination pills
        px = feed_x + q_w + 104
        self._button(
            screen,
            pg.Rect(px, y, 32, 34),
            "<",
            self._prev_search_page,
            font=self.f_mono_b,
            enabled=(self.search_page > 1 and not self.runner.busy),
            register=active,
        )
        self._draw_text(screen, self.f_mono_sm, f"P{self.search_page}", px + 40, y + 10, self.C_MUTED)
        self._button(
            screen,
            pg.Rect(px + 76, y, 32, 34),
            ">",
            self._next_search_page,
            font=self.f_mono_b,
            enabled=not self.runner.busy,
            register=active,
        )

        # Results Feed Container
        list_rect = pg.Rect(feed_x, y + 44, feed_w, max(80, h - 44))
        self._draw_rect(screen, self.C_SURFACE, list_rect, radius=9)
        self._draw_rect(screen, self.C_BORDER, list_rect, radius=9, border=1)

        if not self.search_results:
            msg = (
                self.search_warnings[0]
                if self.search_warnings
                else "Enter a query (or leave blank to browse popular projects) and press Enter."
            )
            self._draw_text(
                screen,
                self.f_body,
                msg,
                list_rect.x + 18,
                list_rect.y + 22,
                self.C_AMBER if self.search_warnings else self.C_MUTED,
                max_px=list_rect.w - 36,
            )
            self._draw_text(
                screen,
                self.f_mono_sm,
                "Shortcuts: [/] focus query  |  [j/k] select  |  [i] inspect  |  [Enter] install",
                list_rect.x + 18,
                list_rect.y + 46,
                self.C_DIM,
                max_px=list_rect.w - 36,
            )
            return

        row_h = 84
        visible = max(1, (list_rect.h - 14) // row_h)
        max_scroll = max(0, len(self.search_results) - visible)
        self.search_scroll = max(0, min(self.search_scroll, max_scroll))
        if active:
            self._scroll_zones.append(
                (
                    list_rect,
                    lambda d, ms=max_scroll: setattr(
                        self, "search_scroll", max(0, min(ms, self.search_scroll - d))
                    ),
                )
            )

        old_clip = screen.get_clip()
        screen.set_clip(pg.Rect(list_rect.x + 2, list_rect.y + 2, list_rect.w - 4, list_rect.h - 4))
        for i in range(self.search_scroll, min(len(self.search_results), self.search_scroll + visible + 1)):
            it = self.search_results[i]
            ry = list_rect.y + 8 + (i - self.search_scroll) * row_h
            card = pg.Rect(list_rect.x + 10, ry, list_rect.w - 24, row_h - 8)
            if card.y > list_rect.bottom:
                break
            is_sel = i == self.search_idx
            hovered = active and card.collidepoint(self._mouse_pos)
            fill = self.C_CARD_ACTIVE if is_sel else (self.C_CARD_HOVER if hovered else self.C_CARD)
            self._draw_rect(screen, fill, card, radius=8)
            self._draw_rect(
                screen,
                self.C_ACCENT if is_sel else (self.C_BORDER_HI if hovered else self.C_BORDER),
                card,
                radius=8,
                border=1,
            )

            # Register card hitbox BEFORE Info/Install buttons
            if active and card.bottom <= list_rect.bottom + 12:
                self._hitboxes.append((card, lambda idx=i: self._on_search_card_click(idx)))

            # Left Icon Tile (real remote project icon when toggled ON, else colored source emblem)
            src = it["source"]
            scol = self.SOURCE_COLORS.get(src, self.C_CYAN)
            emblem = pg.Rect(card.x + 10, card.y + 12, 46, 46)
            real_icon = (
                self.icon_mgr.get_pygame_surface(pg, it.get("icon_url") or "", 46, radius=8)
                if self.show_real_icons
                else None
            )
            if real_icon is not None:
                screen.blit(real_icon, (emblem.x, emblem.y))
                self._draw_rect(screen, self.C_BORDER_HI, emblem, radius=8, border=1)
            else:
                mono_code = {"modrinth": "M", "curseforge": "CF", "hangar": "H", "spiget": "SP", "github": "GH"}.get(src, "?")
                self._draw_rect(screen, (scol[0] // 6, scol[1] // 6, scol[2] // 6), emblem, radius=8)
                self._draw_rect(screen, scol, emblem, radius=8, border=1)
                e_img = self.f_title.render(mono_code, True, scol)
                screen.blit(e_img, (emblem.centerx - e_img.get_width() // 2, emblem.centery - e_img.get_height() // 2))

            # Title + Author
            tx = card.x + 66
            text_max = card.w - 252
            tw = self._draw_text(screen, self.f_heading, it["title"], tx, card.y + 8, self.C_TEXT, max_px=max(80, text_max - 90))
            self._draw_text(
                screen,
                self.f_small,
                f"by {it['author']}",
                tx + tw + 8,
                card.y + 11,
                self.C_MUTED,
                max_px=max(40, text_max - tw - 12),
            )

            # Description line
            self._draw_text(
                screen,
                self.f_small,
                it.get("description", ""),
                tx,
                card.y + 30,
                self.C_MUTED,
                max_px=text_max,
            )

            # Bottom tags + metrics bar
            bx = tx
            bx += self._draw_pill(screen, bx, card.bottom - 24, it["content_type"], (24, 28, 36), scol) + 6
            dl_lbl = (
                f"*{format_compact_count(it['follows'])} stars"
                if src == "github"
                else f"{format_compact_count(it['downloads'])} DL"
            )
            bx += self._draw_pill(screen, bx, card.bottom - 24, dl_lbl, (24, 28, 36), self.C_TEXT) + 6
            self._draw_text(screen, self.f_mono_sm, f"upd {it['updated_str']}", bx + 2, card.bottom - 21, self.C_DIM)

            # Action buttons
            self._button(
                screen,
                pg.Rect(card.right - 170, card.y + 21, 72, 32),
                "Info",
                lambda item=it: self._open_project_info(item),
                bg=self.C_SURFACE,
                hover_bg=self.C_BLUE,
                font=self.f_small_b,
                enabled=not self.runner.busy,
                register=active,
            )
            self._button(
                screen,
                pg.Rect(card.right - 90, card.y + 21, 80, 32),
                "Install",
                lambda item=it: self._install_spec(item["install_spec"], item.get("content_type") or self.search_type),
                bg=self.C_ACCENT,
                hover_bg=self.C_ACCENT_HOVER,
                fg=(10, 20, 14),
                border_color=None,
                font=self.f_small_b,
                enabled=not self.runner.busy,
                register=active,
            )
        screen.set_clip(old_clip)
        self._draw_scrollbar(screen, list_rect, len(self.search_results), visible, self.search_scroll)

    def _render_search_facets(self, screen, rect, active: bool) -> None:
        pg = self.pg
        x = rect.x + 12
        y = rect.y + 12
        bw = rect.w - 24

        self._draw_text(screen, self.f_mono_sm, "FILTERS & FACETS", x, y, self.C_DIM)
        y += 22

        # Helper to render compact 2-column facet chip groups
        def _chip_group(title: str, options: tuple[str, ...], current: str, attr: str) -> None:
            nonlocal y
            if y + 40 > rect.bottom:
                return
            self._draw_text(screen, self.f_small_b, title, x, y, self.C_MUTED)
            y += 18
            cw = (bw - 6) // 2
            for idx, opt in enumerate(options):
                if y + 24 > rect.bottom:
                    break
                cx = x + (idx % 2) * (cw + 6)
                is_on = opt == current
                self._button(
                    screen,
                    pg.Rect(cx, y, cw, 23),
                    opt,
                    lambda a=attr, v=opt: self._set_facet(a, v),
                    bg=self.C_CARD_ACTIVE if is_on else self.C_CARD,
                    hover_bg=self.C_CARD_ACTIVE if is_on else self.C_CARD_HOVER,
                    fg=self.C_ACCENT if is_on else self.C_MUTED,
                    border_color=self.C_ACCENT if is_on else self.C_BORDER,
                    font=self.f_mono_sm,
                    register=active,
                )
                if idx % 2 == 1 or idx == len(options) - 1:
                    y += 27
            y += 6

        _chip_group("Content Type", CONTENT_TYPES, self.search_type, "search_type")
        _chip_group("Repository", SEARCH_SOURCES, self.search_source, "search_source")
        _chip_group("Sort By", SEARCH_SORT_OPTIONS, self.search_sort, "search_sort")

        # Environment filters (MC Version & Loader)
        if y + 84 <= rect.bottom:
            self._draw_text(screen, self.f_small_b, "Compatibility", x, y, self.C_MUTED)
            y += 18
            self._button(
                screen,
                pg.Rect(x, y, bw, 26),
                f"MC Version : {self.search_mc or 'any'}",
                lambda: self._open_text_input_modal(
                    "Minecraft Version Filter (blank = any)",
                    self.search_mc or "",
                    lambda v: self._set_search_filter("search_mc", v),
                ),
                font=self.f_mono_sm,
                align="left",
                register=active,
            )
            y += 30
            self._button(
                screen,
                pg.Rect(x, y, bw, 26),
                f"Loader     : {self.search_loader or 'any'}",
                lambda: self._open_text_input_modal(
                    "Loader Filter (blank = any)",
                    self.search_loader or "",
                    lambda v: self._set_search_filter("search_loader", v.lower()),
                ),
                font=self.f_mono_sm,
                align="left",
                register=active,
            )
            y += 30
            if y + 24 <= rect.bottom:
                self._button(
                    screen,
                    pg.Rect(x, y, bw, 24),
                    "Sync to Active Profile",
                    self._sync_search_and_run,
                    bg=self.C_INPUT_BG,
                    hover_bg=self.C_CARD,
                    fg=self.C_CYAN,
                    font=self.f_mono_sm,
                    register=active,
                )

    def _set_facet(self, attr: str, value: str) -> None:
        setattr(self, attr, value)
        self.search_page = 1
        self._run_search()

    def _sync_search_and_run(self) -> None:
        self._sync_search_context()
        self.search_page = 1
        self.status_msg = f"Synced filters to {self.search_loader}/{self.search_mc}."
        if self.search_results or self.search_query:
            self._run_search()

    def _on_search_card_click(self, idx: int) -> None:
        self.search_idx = idx
        if self._is_double_click(f"search:{idx}") and not self.runner.busy and 0 <= idx < len(self.search_results):
            self._open_project_info(self.search_results[idx])

    def _set_search_filter(self, attr: str, value: str) -> None:
        setattr(self, attr, value.strip() or None)
        self.search_page = 1
        self._run_search()

    def _prev_search_page(self) -> None:
        if self.search_page > 1:
            self.search_page -= 1
            self._run_search()

    def _next_search_page(self) -> None:
        self.search_page += 1
        self._run_search()

    # ---- Tab 2: Library / Installed Content ----

    def _render_installed(self, screen, area, active: bool) -> None:
        pg = self.pg
        x, y, w, h = area.x + 16, area.y + 12, area.w - 32, area.h - 20

        self._button(
            screen,
            pg.Rect(x, y, 154, 32),
            "+ Install by Spec",
            self._open_install_spec_modal,
            bg=self.C_ACCENT,
            hover_bg=self.C_ACCENT_HOVER,
            fg=(10, 20, 14),
            border_color=None,
            enabled=not self.runner.busy,
            register=active,
        )
        self._button(
            screen,
            pg.Rect(x + 164, y, 92, 32),
            "Refresh",
            self._refresh_installed,
            register=active,
        )
        self._button(
            screen,
            pg.Rect(x + 266, y, 118, 32),
            "Open Folder",
            self._open_active_folder,
            icon="folder",
            register=active,
        )
        self._draw_text(
            screen,
            self.f_mono_sm,
            f"{len(self.installed_items)} item(s) in {self._active_instance_dir()}",
            x + 398,
            y + 9,
            self.C_DIM,
            max_px=max(60, w - 404),
        )

        list_rect = pg.Rect(x, y + 44, w, max(80, h - 44))
        self._draw_rect(screen, self.C_SURFACE, list_rect, radius=9)
        self._draw_rect(screen, self.C_BORDER, list_rect, radius=9, border=1)

        if not self.installed_items:
            self._draw_text(
                screen,
                self.f_body,
                "No tracked content installed in this profile yet. Open Discover (2) or click '+ Install by Spec'.",
                list_rect.x + 18,
                list_rect.y + 22,
                self.C_MUTED,
            )
            return

        row_h = 58
        visible = max(1, (list_rect.h - 14) // row_h)
        max_scroll = max(0, len(self.installed_items) - visible)
        self.installed_scroll = max(0, min(self.installed_scroll, max_scroll))
        if active:
            self._scroll_zones.append(
                (
                    list_rect,
                    lambda d, ms=max_scroll: setattr(
                        self, "installed_scroll", max(0, min(ms, self.installed_scroll - d))
                    ),
                )
            )

        old_clip = screen.get_clip()
        screen.set_clip(pg.Rect(list_rect.x + 2, list_rect.y + 2, list_rect.w - 4, list_rect.h - 4))
        for i in range(self.installed_scroll, min(len(self.installed_items), self.installed_scroll + visible + 1)):
            e = self.installed_items[i]
            ry = list_rect.y + 8 + (i - self.installed_scroll) * row_h
            card = pg.Rect(list_rect.x + 10, ry, list_rect.w - 24, row_h - 6)
            if card.y > list_rect.bottom:
                break
            is_sel = i == self.installed_idx
            self._draw_rect(screen, self.C_CARD_ACTIVE if is_sel else self.C_CARD, card, radius=7)
            self._draw_rect(screen, self.C_ACCENT if is_sel else self.C_BORDER, card, radius=7, border=1)

            if active:
                self._hitboxes.append((card, lambda idx=i: setattr(self, "installed_idx", idx)))

            scol = self.SOURCE_COLORS.get(str(e.get("source") or ""), self.C_CYAN)
            pw = self._draw_pill(screen, card.x + 12, card.y + 8, e.get("content_type", "?"), (24, 28, 36), scol)
            self._draw_text(
                screen,
                self.f_bold,
                f"{e.get('title', '?')}  ({e.get('version', '?')})",
                card.x + 18 + pw,
                card.y + 8,
                self.C_TEXT,
                max_px=card.w - 150 - pw,
            )
            files_str = ", ".join(e.get("files") or [])
            self._draw_text(
                screen,
                self.f_mono_sm,
                f"{e.get('key', '?')}  ->  {files_str}",
                card.x + 12,
                card.y + 31,
                self.C_DIM,
                max_px=card.w - 130,
            )
            self._button(
                screen,
                pg.Rect(card.right - 96, card.y + 11, 84, 30),
                "Remove",
                lambda entry=e: self._confirm_uninstall(entry),
                bg=(52, 24, 28),
                hover_bg=self.C_DANGER,
                fg=self.C_DANGER_HOVER,
                border_color=(110, 42, 46),
                font=self.f_small_b,
                enabled=not self.runner.busy,
                register=active,
            )
        screen.set_clip(old_clip)
        self._draw_scrollbar(screen, list_rect, len(self.installed_items), visible, self.installed_scroll)

    def _confirm_uninstall(self, entry: dict) -> None:
        title = entry.get("title") or entry.get("key") or "item"

        def _do() -> None:
            try:
                uninstall_content(self._active_instance_dir(), entry.get("key") or title)
                self._refresh_installed()
                self.status_msg = f"Uninstalled {title}."
            except Exception as exc:
                self.status_msg = f"Uninstall error: {exc}"

        self._open_confirm_modal("Uninstall Content", f"Delete installed files for '{title}'?", _do)

    # ---- Tab 3: Modpacks ----

    def _render_modpacks(self, screen, area, active: bool) -> None:
        pg = self.pg
        x, y, w, h = area.x + 16, area.y + 12, area.w - 32, area.h - 20

        self._draw_text(
            screen,
            self.f_mono_sm,
            "FORMATS: " + "  |  ".join(SUPPORTED_MODPACK_FORMATS),
            x,
            y,
            self.C_DIM,
            max_px=w,
        )

        inp_y = y + 22
        inp_rect = pg.Rect(x, inp_y, w - 214, 34)
        self._input_box(
            screen,
            inp_rect,
            "modpack_input",
            self.modpack_input,
            "Local .mrpack/.zip path or URL...",
            register=active,
            mono=True,
        )
        self._button(
            screen,
            pg.Rect(inp_rect.right + 8, inp_y, 94, 34),
            "Browse...",
            self._browse_modpack,
            register=active,
        )
        self._button(
            screen,
            pg.Rect(inp_rect.right + 110, inp_y, 104, 34),
            "Inspect",
            self._inspect_modpack,
            bg=self.C_BLUE,
            hover_bg=self.C_BLUE_HOVER,
            border_color=None,
            enabled=not self.runner.busy,
            register=active,
        )

        card = pg.Rect(x, inp_y + 46, w, max(140, h - 72))
        self._draw_rect(screen, self.C_SURFACE, card, radius=9)
        self._draw_rect(screen, self.C_BORDER, card, radius=9, border=1)

        if not self.modpack_info:
            self._draw_text(
                screen,
                self.f_body,
                "Browse or paste a modpack path/URL and click Inspect to auto-extract its Minecraft version & loader.",
                card.x + 20,
                card.y + 24,
                self.C_MUTED,
                max_px=card.w - 40,
            )
            return

        info = self.modpack_info
        rows = [
            ("Source", str(self.modpack_source or "")),
            ("Format", str(info.get("format_label", "?"))),
            ("Pack Name", f"{info.get('name', '?')} {info.get('version_id', '')}".strip()),
            ("Minecraft", str(info.get("mc_version") or "unknown")),
            ("Loader", f"{info.get('loader') or 'unknown'} ({info.get('loader_version') or 'latest'})"),
        ]
        ry = card.y + 20
        for k, v in rows:
            self._draw_text(screen, self.f_mono_b, f"{k:<12}", card.x + 20, ry, self.C_DIM)
            self._draw_text(screen, self.f_body, v, card.x + 145, ry, self.C_TEXT, max_px=card.w - 165)
            ry += 28

        by = ry + 14
        self._button(
            screen,
            pg.Rect(card.x + 20, by, 215, 36),
            "Install into Active Profile",
            lambda: self._install_loaded_modpack(create_new=False),
            bg=self.C_BLUE,
            hover_bg=self.C_BLUE_HOVER,
            border_color=None,
            enabled=not self.runner.busy,
            register=active,
        )
        self._button(
            screen,
            pg.Rect(card.x + 248, by, 245, 36),
            "Create New Profile & Install",
            lambda: self._install_loaded_modpack(create_new=True),
            bg=self.C_ACCENT,
            hover_bg=self.C_ACCENT_HOVER,
            fg=(10, 20, 14),
            border_color=None,
            enabled=not self.runner.busy,
            register=active,
        )

    def _browse_modpack(self) -> None:
        chosen = _browse_modpack_file_dialog()
        if chosen:
            self.modpack_input = chosen
            self._inspect_modpack()
        else:
            self.status_msg = "Paste or type a .mrpack/.zip path (file dialog cancelled or unavailable)."

    # ---- Tab 4: System, Account & Diagnostics ----

    def _render_account(self, screen, area, active: bool) -> None:
        pg = self.pg
        x, y, w, h = area.x + 16, area.y + 12, area.w - 32, area.h - 20

        bx = x
        self._button(
            screen,
            pg.Rect(bx, y, 166, 34),
            "Sign In (Microsoft)",
            lambda: self._run_auth(force=False),
            bg=self.C_ACCENT,
            hover_bg=self.C_ACCENT_HOVER,
            fg=(10, 20, 14),
            border_color=None,
            enabled=not self.runner.busy,
            register=active,
        )
        bx += 174
        self._button(
            screen,
            pg.Rect(bx, y, 122, 34),
            "Force Re-Auth",
            lambda: self._run_auth(force=True),
            enabled=not self.runner.busy,
            register=active,
        )
        bx += 130
        self._button(
            screen,
            pg.Rect(bx, y, 88, 34),
            "Logout",
            self._do_logout,
            bg=(52, 24, 28),
            hover_bg=self.C_DANGER,
            fg=self.C_DANGER_HOVER,
            border_color=(110, 42, 46),
            register=active,
        )
        bx += 102
        self._button(
            screen,
            pg.Rect(bx, y, 148, 34),
            "Clear Mods Cache",
            self._confirm_clear_mods_cache,
            enabled=not self.runner.busy,
            register=active,
        )
        bx += 156
        self._button(
            screen,
            pg.Rect(bx, y, 96, 34),
            "Refresh",
            self._refresh_diagnostics,
            register=active,
        )

        card = pg.Rect(x, y + 48, w, max(140, h - 52))
        self._draw_rect(screen, self.C_SURFACE, card, radius=9)
        self._draw_rect(screen, self.C_BORDER, card, radius=9, border=1)

        self._draw_text(screen, self.f_mono_sm, "ENVIRONMENT DIAGNOSTICS", card.x + 18, card.y + 14, self.C_DIM)
        pg.draw.line(screen, self.C_BORDER, (card.x + 16, card.y + 34), (card.right - 16, card.y + 34))

        ry = card.y + 44
        for k, v in self.diag_rows:
            if ry + 24 > card.bottom:
                break
            self._draw_text(screen, self.f_mono_b, f"{k:<18}", card.x + 18, ry, self.C_CYAN)
            vcol = self.C_ACCENT if ("Found" in v or "Active" in v) else self.C_TEXT
            self._draw_text(screen, self.f_mono, v, card.x + 184, ry, vcol, max_px=card.w - 202)
            ry += 25

    def _run_auth(self, force: bool = False) -> None:
        def _task():
            return authenticate(self.meta_dir, client_id=DEFAULT_MS_CLIENT_ID, force_reauth=force)

        def _done(res, err) -> None:
            self._refresh_diagnostics()
            if err:
                self.status_msg = f"Auth failed: {err}"
            else:
                self.status_msg = f"Signed in as {res.get('username', '?')}."

        if self.runner.start("Microsoft Sign-In", _task, _done):
            self.log_open = True
            self.status_msg = "Check your browser & Dev Console to complete Microsoft sign-in..."


    def _get_skin_head_surface(self, png_path: str, size: int = 40):
        """Extracts the 8x8 Minecraft face (+ hat overlay) from a 64x64/64x32 PNG for crisp display."""
        key = ("skin_head:" + png_path, str(size))
        cached = self._icon_cache.get(key)
        if cached is not None:
            return cached
        pg = self.pg
        try:
            raw_surf = pg.image.load(png_path).convert_alpha()
            w, h = raw_surf.get_size()
            if w >= 64 and h >= 32:
                head = pg.Surface((8, 8), pg.SRCALPHA)
                head.blit(raw_surf, (0, 0), pg.Rect(8, 8, 8, 8))
                head.blit(raw_surf, (0, 0), pg.Rect(40, 8, 8, 8))
                scaled = pg.transform.scale(head, (size, size))
                self._draw_rect(scaled, self.C_BORDER_HI, pg.Rect(0, 0, size, size), radius=6, border=1)
                self._icon_cache[key] = scaled
                return scaled
        except Exception:
            pass
        return None


    def _get_skin_head_from_url(self, url: str, size: int = 40):
        """Extracts a crisp 8x8 Minecraft face+hat surface from a remote skin URL (async cached)."""
        if not url:
            return None
        key = ("skin_head_url:" + url, str(size))
        if key in self._icon_cache:
            return self._icon_cache[key]
        raw = self.icon_mgr.get_raw_bytes(url)
        if raw is None:
            return None
        pg = self.pg
        try:
            raw_surf = pg.image.load(io.BytesIO(raw)).convert_alpha()
            w, h = raw_surf.get_size()
            if w >= 64 and h >= 32:
                head = pg.Surface((8, 8), pg.SRCALPHA)
                head.blit(raw_surf, (0, 0), pg.Rect(8, 8, 8, 8))
                head.blit(raw_surf, (0, 0), pg.Rect(40, 8, 8, 8))
                scaled = pg.transform.scale(head, (size, size))
                self._draw_rect(scaled, self.C_BORDER_HI, pg.Rect(0, 0, size, size), radius=6, border=1)
                self._icon_cache[key] = scaled
                return scaled
        except Exception:
            self._icon_cache[key] = None
        return None

    def _pg_skin_browse_search(self) -> None:
        q = str(self.skin_browse_query or "")
        src = str(self.skin_browse_source or "all")
        pg_num = int(self.skin_browse_page or 1)

        def _task():
            return search_online_skins(query=q, source=src, page=pg_num, limit=24)

        def _done(res, err):
            if err:
                self.status_msg = f"Skin browser error: {err}"
                return
            items, warns, _cur = res
            self.skin_browse_results = items
            self.skin_browse_warnings = warns
            self.skin_browse_idx = 0
            self.skin_browse_scroll = 0
            self.status_msg = f"Found {len(items)} online skin(s)."

        if self.runner.start("Browse Online Skins", _task, _done):
            self.status_msg = f'Browsing online skins ({src}) for "{q or "popular"}"...'

    def _pg_skin_save_online(self, item: dict, apply_now: bool = False) -> None:
        url = str(item.get("skin_url") or "")
        nm = str(item.get("name") or "Online Skin")
        var = str(item.get("variant") or self.skin_variant or "classic")
        if apply_now:
            def _task():
                return apply_skin_from_url(self.meta_dir, url, variant=var, save_to_library=True, name=nm)
            def _done(_r, err):
                self._refresh_skins_tab()
                self.status_msg = f"Apply failed: {err}" if err else f"Applied & saved '{nm}'!"
            if self.runner.start(f"Apply Skin ({nm})", _task, _done):
                self.log_open = True
                self.status_msg = f"Applying '{nm}'..."
        else:
            def _task():
                return add_skin_from_url(self.meta_dir, url, name=nm, variant=var)
            def _done(_r, err):
                self._refresh_skins_tab()
                self.status_msg = f"Save failed: {err}" if err else f"Saved '{nm}' to skin library!"
            if self.runner.start(f"Save Skin ({nm})", _task, _done):
                self.status_msg = f"Downloading '{nm}' to library..."

    def _open_skin_picker_modal(self, initial_mode: str = "library") -> None:
        self._open_skins_tab(initial_mode)


    def _refresh_skin_picker_modal(self) -> None:
        self._refresh_skins_tab()
    # ---- Tab 5: Top-Level Skins (My Library | Browse Online | Skin Editor) ----

    def _open_skins_tab(self, subtab: str = "library") -> None:
        self.tab = 5
        self.skins_subtab = subtab
        self.focused_input = "skin_browse_query" if subtab == "browse" else None
        self._refresh_skins_tab()
        if subtab == "browse" and not self.skin_browse_results and not self.runner.busy:
            self._pg_skin_browse_search()

    def _refresh_skins_tab(self) -> None:
        self.skin_list = load_skin_library(self.meta_dir)
        self.skin_idx = min(self.skin_idx, max(0, len(self.skin_list) - 1)) if self.skin_list else 0
        if self.active_skin_info is None and not self.runner.busy:
            def _fetch():
                return fetch_active_mc_skin(self.meta_dir, allow_interactive=False)
            def _done(res, _err):
                self.active_skin_info = res
            self.runner.start("Load Active Skin", _fetch, _done)

    def _skin_ed_push_undo(self) -> None:
        self.skin_ed_undo.append(bytes(self.skin_ed_rgba))
        if len(self.skin_ed_undo) > 40:
            self.skin_ed_undo = self.skin_ed_undo[-40:]
        self.skin_ed_redo.clear()

    def _skin_ed_undo_action(self) -> None:
        if not self.skin_ed_undo:
            self.status_msg = "Nothing to undo."
            return
        self.skin_ed_redo.append(bytes(self.skin_ed_rgba))
        self.skin_ed_rgba = bytearray(self.skin_ed_undo.pop())
        self.skin_ed_dirty = True
        self.status_msg = "Undid stroke."

    def _skin_ed_redo_action(self) -> None:
        if not self.skin_ed_redo:
            self.status_msg = "Nothing to redo."
            return
        self.skin_ed_undo.append(bytes(self.skin_ed_rgba))
        self.skin_ed_rgba = bytearray(self.skin_ed_redo.pop())
        self.skin_ed_dirty = True
        self.status_msg = "Redid stroke."

    def _skin_ed_load_rgba(self, rgba: bytearray, name: str, variant: str = "classic") -> None:
        self._skin_ed_push_undo()
        self.skin_ed_rgba = bytearray(rgba)
        self.skin_ed_name = name
        self.skin_ed_variant = normalize_skin_variant(variant)
        self.skin_ed_dirty = True
        self.skins_subtab = "editor"
        self.tab = 5
        self.status_msg = f"Loaded '{name}' into Skin Editor."

    def _skin_ed_load_library_entry(self, sk: dict) -> None:
        try:
            raw = get_skin_file_path(self.meta_dir, sk).read_bytes()
            rgba = decode_skin_png_to_rgba64(raw)
            self._skin_ed_load_rgba(rgba, sk.get("name") or "Edited Skin", sk.get("variant") or "classic")
        except Exception as exc:
            self.status_msg = f"Could not load skin into editor: {exc}"

    def _skin_ed_load_online_item(self, item: dict) -> None:
        url = str(item.get("skin_url") or "")
        nm = str(item.get("name") or "Online Skin")
        var = str(item.get("variant") or "classic")
        def _task():
            raw = fetch_skin_preview_png_bytes(url, meta_dir=self.meta_dir)
            return decode_skin_png_to_rgba64(raw)
        def _done(rgba, err):
            if err or rgba is None:
                self.status_msg = f"Load into editor failed: {err}"
                return
            self._skin_ed_load_rgba(rgba, nm, var)
        if self.runner.start(f"Load Skin ({nm})", _task, _done):
            self.status_msg = f"Loading '{nm}' into Skin Editor..."

    def _skin_ed_apply_hex(self) -> None:
        h = self.skin_ed_hex.strip().lstrip("#")
        if len(h) == 6 and all(c in "0123456789abcdefABCDEF" for c in h):
            self.skin_ed_color = (int(h[0:2], 16), int(h[2:4], 16), int(h[4:6], 16), 255)
            self.status_msg = f"Set brush color to #{h.upper()}"
        else:
            self.status_msg = "Enter a 6-digit hex color like #1BD96A."

    def _skin_ed_save(self, apply_now: bool = False) -> None:
        try:
            png_bytes = encode_rgba_png(64, 64, self.skin_ed_rgba)
            nm = self.skin_ed_name.strip() or "Custom Skin"
            var = normalize_skin_variant(self.skin_ed_variant)
            entry = add_skin_bytes_to_library(self.meta_dir, png_bytes, nm, variant=var)
            self.skin_list = load_skin_library(self.meta_dir)
            if not apply_now:
                self.status_msg = f"Saved '{entry['name']}' to Skin Library!"
                return
            def _task():
                return upload_skin_bytes_to_mojang(self.meta_dir, png_bytes, variant=var, filename=f"{entry['id']}.png")
            def _done(_r, err):
                self.status_msg = f"Upload failed: {err}" if err else f"Saved & applied '{nm}' to Mojang!"
            if self.runner.start(f"Upload Skin ({nm})", _task, _done):
                self.log_open = True
                self.status_msg = f"Uploading '{nm}' to Mojang..."
        except Exception as exc:
            self.status_msg = f"Skin save error: {exc}"

    def _skin_ed_rebuild_surface(self) -> None:
        pg = self.pg
        if self._skin_ed_surf is None or self.skin_ed_dirty:
            self._skin_ed_surf = pg.image.frombuffer(bytes(self.skin_ed_rgba), (64, 64), "RGBA").convert_alpha()
            self.skin_ed_dirty = False

    def _skin_ed_paint_at(self, screen_pos: tuple[int, int], button: int = 1, is_press: bool = False) -> bool:
        r = self._skin_canvas_rect
        if r is None or not r.collidepoint(screen_pos):
            return False
        cell = max(1, r.w // 64)
        px = (screen_pos[0] - r.x) // cell
        py = (screen_pos[1] - r.y) // cell
        if not (0 <= px < 64 and 0 <= py < 64):
            return False

        # Right click = instant eyedropper
        if button == 3 or self.skin_ed_tool == "eyedrop":
            i = (py * 64 + px) * 4
            if self.skin_ed_rgba[i + 3] > 0:
                self.skin_ed_color = (self.skin_ed_rgba[i], self.skin_ed_rgba[i + 1], self.skin_ed_rgba[i + 2], 255)
                self.skin_ed_hex = f"#{self.skin_ed_color[0]:02X}{self.skin_ed_color[1]:02X}{self.skin_ed_color[2]:02X}"
                self.status_msg = f"Picked color {self.skin_ed_hex}"
                if self.skin_ed_tool == "eyedrop":
                    self.skin_ed_tool = "brush"
            return True

        col = (0, 0, 0, 0) if self.skin_ed_tool == "eraser" else self.skin_ed_color
        if is_press:
            self._skin_ed_push_undo()

        if self.skin_ed_tool == "fill":
            if is_press:
                if flood_fill_rgba64(self.skin_ed_rgba, px, py, col):
                    self.skin_ed_dirty = True
            return True

        def _set_px(xx: int, yy: int) -> None:
            if 0 <= xx < 64 and 0 <= yy < 64:
                idx = (yy * 64 + xx) * 4
                self.skin_ed_rgba[idx] = col[0]
                self.skin_ed_rgba[idx + 1] = col[1]
                self.skin_ed_rgba[idx + 2] = col[2]
                self.skin_ed_rgba[idx + 3] = col[3]

        _set_px(px, py)
        if self.skin_ed_mirror:
            # Mirror horizontally inside common front/back faces (head 8..15, torso 20..27, hat 40..47)
            for rx, ry, rw, rh in (
                (8, 8, 8, 8), (24, 8, 8, 8), (40, 8, 8, 8), (56, 8, 8, 8),
                (20, 20, 8, 12), (32, 20, 8, 12), (20, 36, 8, 12), (32, 36, 8, 12),
            ):
                if rx <= px < rx + rw and ry <= py < ry + rh:
                    _set_px(rx + (rw - 1 - (px - rx)), py)
                    break
        self.skin_ed_dirty = True
        return True

    def _draw_skin_char_preview_pg(self, screen, rect, back: bool = False) -> None:
        pg = self.pg
        self._skin_ed_rebuild_surface()
        tex = self._skin_ed_surf
        if tex is None:
            return
        self._draw_rect(screen, self.C_INPUT_BG, rect, radius=7)
        self._draw_rect(screen, self.C_BORDER, rect, radius=7, border=1)
        arm_w = 3 if self.skin_ed_variant == "slim" else 4
        s = max(2, min((rect.w - 12) // 16, (rect.h - 24) // 32))
        ox = rect.x + (rect.w - 16 * s) // 2
        oy = rect.y + 18

        def _part(sx: int, sy: int, sw: int, sh: int, dx: int, dy: int) -> None:
            sub = tex.subsurface(pg.Rect(sx, sy, sw, sh))
            scaled = pg.transform.scale(sub, (sw * s, sh * s))
            screen.blit(scaled, (ox + dx * s, oy + dy * s))

        self._draw_text(screen, self.f_mono_sm, "BACK" if back else "FRONT", rect.x + 8, rect.y + 4, self.C_DIM)
        if not back:
            _part(8, 8, 8, 8, 4, 0)
            _part(20, 20, 8, 12, 4, 8)
            _part(44, 20, arm_w, 12, 4 - arm_w, 8)
            _part(36, 52, arm_w, 12, 12, 8)
            _part(4, 20, 4, 12, 4, 20)
            _part(20, 52, 4, 12, 8, 20)
            # Overlays
            _part(40, 8, 8, 8, 4, 0)
            _part(20, 36, 8, 12, 4, 8)
            _part(44, 36, arm_w, 12, 4 - arm_w, 8)
            _part(52, 52, arm_w, 12, 12, 8)
            _part(4, 36, 4, 12, 4, 20)
            _part(4, 52, 4, 12, 8, 20)
        else:
            _part(24, 8, 8, 8, 4, 0)
            _part(32, 20, 8, 12, 4, 8)
            _part(44 + arm_w + 4, 20, arm_w, 12, 12, 8)
            _part(36 + arm_w + 4, 52, arm_w, 12, 4 - arm_w, 8)
            _part(12, 20, 4, 12, 8, 20)
            _part(28, 52, 4, 12, 4, 20)
            # Overlays
            _part(56, 8, 8, 8, 4, 0)
            _part(32, 36, 8, 12, 4, 8)

    def _render_skins_tab(self, screen, area, active: bool) -> None:
        pg = self.pg
        self._skin_canvas_rect = None
        x, y, w, h = area.x + 16, area.y + 12, area.w - 32, area.h - 20

        # Top sub-tab bar: My Library | Browse Online | Skin Editor
        sub = self.skins_subtab
        bx = x
        for key, lbl in (
            ("library", f"My Library ({len(self.skin_list)})"),
            ("browse", "Browse Online"),
            ("editor", "Skin Editor"),
        ):
            bw_btn = 138 if key != "editor" else 118
            self._button(
                screen,
                pg.Rect(bx, y, bw_btn, 32),
                lbl,
                lambda k=key: self._open_skins_tab(k),
                bg=self.C_CARD_ACTIVE if sub == key else self.C_CARD,
                fg=self.C_ACCENT if sub == key else self.C_MUTED,
                border_color=self.C_ACCENT if sub == key else self.C_BORDER,
                font=self.f_small_b,
                register=active,
            )
            bx += bw_btn + 8

        act = self.active_skin_info
        act_txt = (
            f"Mojang: {act['username']} ({act['variant']})"
            if act
            else "Sign in on System tab to upload skins"
        )
        self._draw_text(screen, self.f_mono_sm, act_txt, bx + 8, y + 9, self.C_CYAN, max_px=max(60, x + w - bx - 12))

        body = pg.Rect(x, y + 42, w, max(120, h - 42))
        if sub == "library":
            self._render_skins_library_subtab(screen, body, active)
        elif sub == "browse":
            self._render_skins_browse_subtab(screen, body, active)
        else:
            self._render_skins_editor_subtab(screen, body, active)

    def _render_skins_library_subtab(self, screen, rect, active: bool) -> None:
        pg = self.pg
        x, y, w, h = rect.x, rect.y, rect.w, rect.h
        ax = x
        cur_var = self.skin_variant
        self._button(
            screen,
            pg.Rect(ax, y, 114, 30),
            f"Model: {cur_var}",
            lambda: setattr(self, "skin_variant", "slim" if cur_var == "classic" else "classic"),
            bg=self.C_CARD_ACTIVE,
            fg=self.C_ACCENT,
            font=self.f_mono_sm,
            register=active,
        )
        ax += 122
        self._button(
            screen,
            pg.Rect(ax, y, 128, 30),
            "Upload File...",
            lambda: self._pg_skin_upload_file(save_only=False),
            bg=self.C_ACCENT,
            hover_bg=self.C_ACCENT_HOVER,
            fg=(10, 20, 14),
            border_color=None,
            font=self.f_small_b,
            enabled=not self.runner.busy,
            register=active,
        )
        ax += 136
        self._button(
            screen,
            pg.Rect(ax, y, 118, 30),
            "Upload URL...",
            lambda: self._pg_skin_upload_url(save_only=False),
            bg=self.C_BLUE,
            hover_bg=self.C_BLUE_HOVER,
            border_color=None,
            font=self.f_small_b,
            enabled=not self.runner.busy,
            register=active,
        )
        ax += 126
        self._button(
            screen,
            pg.Rect(ax, y, 108, 30),
            "+ Save File",
            lambda: self._pg_skin_upload_file(save_only=True),
            font=self.f_small_b,
            register=active,
        )
        ax += 116
        self._button(
            screen,
            pg.Rect(ax, y, 116, 30),
            "+ Player Skin",
            self._pg_skin_import_player,
            font=self.f_small_b,
            enabled=not self.runner.busy,
            register=active,
        )
        if ax + 190 <= x + w:
            self._button(
                screen,
                pg.Rect(x + w - 82, y, 82, 30),
                "Reset",
                self._pg_skin_reset,
                bg=(52, 24, 28),
                hover_bg=self.C_DANGER,
                fg=self.C_DANGER_HOVER,
                border_color=(110, 42, 46),
                font=self.f_small_b,
                enabled=not self.runner.busy,
                register=active,
            )

        view_rect = pg.Rect(x, y + 40, w, max(80, h - 40))
        self._draw_rect(screen, self.C_SURFACE, view_rect, radius=9)
        self._draw_rect(screen, self.C_BORDER, view_rect, radius=9, border=1)

        skins = self.skin_list
        if not skins:
            self._draw_text(
                screen,
                self.f_body,
                "Your skin library is empty. Upload a file/URL, browse online skins, or paint one in Skin Editor!",
                view_rect.x + 18,
                view_rect.y + 22,
                self.C_MUTED,
                max_px=view_rect.w - 36,
            )
            return

        row_h = 58
        vis = max(1, (view_rect.h - 14) // row_h)
        max_sc = max(0, len(skins) - vis)
        self.skin_scroll = max(0, min(self.skin_scroll, max_sc))
        if active:
            self._scroll_zones.append(
                (view_rect, lambda d, ms=max_sc: setattr(self, "skin_scroll", max(0, min(ms, self.skin_scroll - d))))
            )
        old_clip = screen.get_clip()
        screen.set_clip(pg.Rect(view_rect.x + 2, view_rect.y + 2, view_rect.w - 4, view_rect.h - 4))
        for i in range(self.skin_scroll, min(len(skins), self.skin_scroll + vis + 1)):
            sk = skins[i]
            ry = view_rect.y + 8 + (i - self.skin_scroll) * row_h
            sr = pg.Rect(view_rect.x + 10, ry, view_rect.w - 24, row_h - 6)
            if sr.y > view_rect.bottom:
                break
            is_s = i == self.skin_idx
            self._draw_rect(screen, self.C_CARD_ACTIVE if is_s else self.C_CARD, sr, radius=7)
            self._draw_rect(screen, self.C_ACCENT if is_s else self.C_BORDER, sr, radius=7, border=1)
            if active:
                self._hitboxes.append((sr, lambda idx=i: setattr(self, "skin_idx", idx)))

            head_surf = self._get_skin_head_surface(str(get_skin_file_path(self.meta_dir, sk)), 40)
            if head_surf is not None:
                screen.blit(head_surf, (sr.x + 8, sr.y + 6))
            self._draw_text(screen, self.f_bold, sk.get("name", "?"), sr.x + 58, sr.y + 7, self.C_TEXT, max_px=max(80, sr.w - 376))
            self._draw_text(
                screen,
                self.f_mono_sm,
                f"[{sk.get('variant', 'classic')}]  {sk.get('width', 64)}x{sk.get('height', 64)}  |  added {sk.get('added_at', '')}",
                sr.x + 58,
                sr.y + 27,
                self.C_DIM,
                max_px=max(80, sr.w - 376),
            )
            self._button(
                screen,
                pg.Rect(sr.right - 306, sr.y + 11, 64, 30),
                "Edit",
                lambda item=sk: self._skin_ed_load_library_entry(item),
                bg=self.C_SURFACE,
                hover_bg=self.C_BLUE,
                font=self.f_small_b,
                register=active,
            )
            self._button(
                screen,
                pg.Rect(sr.right - 236, sr.y + 11, 74, 30),
                sk.get("variant", "classic"),
                lambda sid=sk["id"]: (toggle_library_skin_variant(self.meta_dir, sid), self._refresh_skins_tab()),
                font=self.f_mono_sm,
                register=active,
            )
            self._button(
                screen,
                pg.Rect(sr.right - 156, sr.y + 11, 74, 30),
                "Apply",
                lambda sid=sk["id"], sn=sk.get("name", "skin"): self._pg_skin_apply_selected(sid, sn),
                bg=self.C_ACCENT,
                hover_bg=self.C_ACCENT_HOVER,
                fg=(10, 20, 14),
                border_color=None,
                font=self.f_small_b,
                enabled=not self.runner.busy,
                register=active,
            )
            self._button(
                screen,
                pg.Rect(sr.right - 76, sr.y + 11, 66, 30),
                "Delete",
                lambda sid=sk["id"]: (delete_skin_from_library(self.meta_dir, sid), self._refresh_skins_tab()),
                bg=(52, 24, 28),
                hover_bg=self.C_DANGER,
                fg=self.C_DANGER_HOVER,
                border_color=(110, 42, 46),
                font=self.f_small_b,
                register=active,
            )
        screen.set_clip(old_clip)
        self._draw_scrollbar(screen, view_rect, len(skins), vis, self.skin_scroll)

    def _render_skins_browse_subtab(self, screen, rect, active: bool) -> None:
        pg = self.pg
        x, y, w, h = rect.x, rect.y, rect.w, rect.h
        q_w = max(160, w - 314)
        self._input_box(
            screen,
            pg.Rect(x, y, q_w, 32),
            "skin_browse_query",
            self.skin_browse_query,
            "Search online skins (knight, cyberpunk, cat, or Java player name)...",
            register=active,
            prefix="/",
        )
        cur_src = self.skin_browse_source
        self._button(
            screen,
            pg.Rect(x + q_w + 8, y, 130, 32),
            f"Src: {cur_src}",
            lambda s=cur_src: setattr(
                self,
                "skin_browse_source",
                SKIN_BROWSER_SOURCES[(SKIN_BROWSER_SOURCES.index(s) + 1) % len(SKIN_BROWSER_SOURCES)],
            ),
            font=self.f_mono_sm,
            register=active,
        )
        self._button(
            screen,
            pg.Rect(x + q_w + 146, y, 82, 32),
            "Search",
            lambda: (setattr(self, "skin_browse_page", 1), self._pg_skin_browse_search()),
            bg=self.C_ACCENT,
            hover_bg=self.C_ACCENT_HOVER,
            fg=(10, 20, 14),
            border_color=None,
            font=self.f_small_b,
            enabled=not self.runner.busy,
            register=active,
        )
        self._button(
            screen,
            pg.Rect(x + q_w + 236, y, 34, 32),
            "<",
            lambda: (setattr(self, "skin_browse_page", max(1, self.skin_browse_page - 1)), self._pg_skin_browse_search()),
            font=self.f_mono_b,
            enabled=(self.skin_browse_page > 1 and not self.runner.busy),
            register=active,
        )
        self._button(
            screen,
            pg.Rect(x + q_w + 276, y, 34, 32),
            ">",
            lambda: (setattr(self, "skin_browse_page", self.skin_browse_page + 1), self._pg_skin_browse_search()),
            font=self.f_mono_b,
            enabled=not self.runner.busy,
            register=active,
        )

        view_rect = pg.Rect(x, y + 42, w, max(80, h - 42))
        self._draw_rect(screen, self.C_SURFACE, view_rect, radius=9)
        self._draw_rect(screen, self.C_BORDER, view_rect, radius=9, border=1)

        results = self.skin_browse_results
        if not results:
            msg = self.skin_browse_warnings[0] if self.skin_browse_warnings else "Click Search (or leave blank for popular online skins)."
            self._draw_text(screen, self.f_body, msg, view_rect.x + 18, view_rect.y + 22, self.C_AMBER if self.skin_browse_warnings else self.C_MUTED, max_px=view_rect.w - 36)
            return

        row_h = 58
        vis = max(1, (view_rect.h - 14) // row_h)
        max_sc = max(0, len(results) - vis)
        self.skin_browse_scroll = max(0, min(self.skin_browse_scroll, max_sc))
        if active:
            self._scroll_zones.append(
                (view_rect, lambda d, ms=max_sc: setattr(self, "skin_browse_scroll", max(0, min(ms, self.skin_browse_scroll - d))))
            )
        old_clip = screen.get_clip()
        screen.set_clip(pg.Rect(view_rect.x + 2, view_rect.y + 2, view_rect.w - 4, view_rect.h - 4))
        for i in range(self.skin_browse_scroll, min(len(results), self.skin_browse_scroll + vis + 1)):
            it = results[i]
            ry = view_rect.y + 8 + (i - self.skin_browse_scroll) * row_h
            sr = pg.Rect(view_rect.x + 10, ry, view_rect.w - 24, row_h - 6)
            if sr.y > view_rect.bottom:
                break
            is_s = i == self.skin_browse_idx
            self._draw_rect(screen, self.C_CARD_ACTIVE if is_s else self.C_CARD, sr, radius=7)
            self._draw_rect(screen, self.C_ACCENT if is_s else self.C_BORDER, sr, radius=7, border=1)
            if active:
                self._hitboxes.append((sr, lambda idx=i: setattr(self, "skin_browse_idx", idx)))

            head_surf = self._get_skin_head_from_url(it.get("skin_url") or "", 40)
            if head_surf is not None:
                screen.blit(head_surf, (sr.x + 8, sr.y + 6))
            self._draw_text(screen, self.f_bold, it.get("name", "?"), sr.x + 58, sr.y + 7, self.C_TEXT, max_px=max(80, sr.w - 370))
            self._draw_text(
                screen,
                self.f_mono_sm,
                f"[{it.get('source', '?')}]  {it.get('variant', 'classic')}  |  {it.get('author', '')}",
                sr.x + 58,
                sr.y + 27,
                self.C_DIM,
                max_px=max(80, sr.w - 370),
            )
            self._button(
                screen,
                pg.Rect(sr.right - 306, sr.y + 11, 64, 30),
                "Edit",
                lambda item=it: self._skin_ed_load_online_item(item),
                bg=self.C_SURFACE,
                hover_bg=self.C_BLUE,
                font=self.f_small_b,
                enabled=not self.runner.busy,
                register=active,
            )
            self._button(
                screen,
                pg.Rect(sr.right - 236, sr.y + 11, 72, 30),
                "Save",
                lambda item=it: self._pg_skin_save_online(item, apply_now=False),
                font=self.f_small_b,
                enabled=not self.runner.busy,
                register=active,
            )
            self._button(
                screen,
                pg.Rect(sr.right - 158, sr.y + 11, 74, 30),
                "Apply",
                lambda item=it: self._pg_skin_save_online(item, apply_now=True),
                bg=self.C_ACCENT,
                hover_bg=self.C_ACCENT_HOVER,
                fg=(10, 20, 14),
                border_color=None,
                font=self.f_small_b,
                enabled=not self.runner.busy,
                register=active,
            )
            self._button(
                screen,
                pg.Rect(sr.right - 78, sr.y + 11, 68, 30),
                "Page",
                lambda u=it.get("page_url", ""): webbrowser.open(u) if u else None,
                font=self.f_small_b,
                register=active,
            )
        screen.set_clip(old_clip)
        self._draw_scrollbar(screen, view_rect, len(results), vis, self.skin_browse_scroll)

    def _render_skins_editor_subtab(self, screen, rect, active: bool) -> None:
        pg = self.pg
        x, y, w, h = rect.x, rect.y, rect.w, rect.h
        left_w = 204
        right_w = 224 if w >= 760 else 0
        mid_x = x + left_w + 12
        mid_w = max(200, w - left_w - (right_w + 24 if right_w else 12))

        # Left Tool & Palette Panel
        lpanel = pg.Rect(x, y, left_w, h)
        self._draw_rect(screen, self.C_SURFACE, lpanel, radius=9)
        self._draw_rect(screen, self.C_BORDER, lpanel, radius=9, border=1)

        ty = lpanel.y + 12
        lx = lpanel.x + 12
        lbw = left_w - 24
        self._draw_text(screen, self.f_mono_sm, "TOOLS (Right-Click=Pick)", lx, ty, self.C_DIM)
        ty += 20
        half = (lbw - 6) // 2
        for idx, (tk_id, tk_lbl) in enumerate((("brush", "Brush"), ("eraser", "Eraser"), ("fill", "Fill"), ("eyedrop", "Picker"))):
            tx = lx + (idx % 2) * (half + 6)
            is_on = self.skin_ed_tool == tk_id
            self._button(
                screen,
                pg.Rect(tx, ty, half, 26),
                tk_lbl,
                lambda t=tk_id: setattr(self, "skin_ed_tool", t),
                bg=self.C_CARD_ACTIVE if is_on else self.C_CARD,
                fg=self.C_ACCENT if is_on else self.C_TEXT,
                border_color=self.C_ACCENT if is_on else self.C_BORDER,
                font=self.f_small_b,
                register=active,
            )
            if idx % 2 == 1:
                ty += 31

        ty += 4
        for attr, lbl in (("skin_ed_mirror", "Mirror X"), ("skin_ed_grid", "Grid"), ("skin_ed_uv", "UV Guide")):
            val = bool(getattr(self, attr))
            self._button(
                screen,
                pg.Rect(lx, ty, lbw, 24),
                f"{lbl}: {'ON' if val else 'OFF'}",
                lambda a=attr: setattr(self, a, not bool(getattr(self, a))),
                bg=self.C_CARD_ACTIVE if val else self.C_CARD,
                fg=self.C_ACCENT if val else self.C_MUTED,
                border_color=self.C_ACCENT if val else self.C_BORDER,
                font=self.f_mono_sm,
                register=active,
            )
            ty += 28

        # Undo / Redo
        self._button(screen, pg.Rect(lx, ty, half, 24), "Undo ^Z", self._skin_ed_undo_action, font=self.f_mono_sm, enabled=bool(self.skin_ed_undo), register=active)
        self._button(screen, pg.Rect(lx + half + 6, ty, half, 24), "Redo ^Y", self._skin_ed_redo_action, font=self.f_mono_sm, enabled=bool(self.skin_ed_redo), register=active)
        ty += 32

        # Active Color + Hex Input + Swatches
        self._draw_text(screen, self.f_mono_sm, "COLOR", lx, ty, self.C_DIM)
        ty += 18
        pg.draw.rect(screen, self.skin_ed_color[:3], pg.Rect(lx, ty, 28, 28), border_radius=5)
        self._draw_rect(screen, self.C_BORDER_HI, pg.Rect(lx, ty, 28, 28), radius=5, border=1)
        self._input_box(screen, pg.Rect(lx + 34, ty, lbw - 78, 28), "skin_ed_hex", self.skin_ed_hex, "#1BD96A", register=active, mono=True)
        self._button(screen, pg.Rect(lx + lbw - 40, ty, 40, 28), "Set", self._skin_ed_apply_hex, font=self.f_mono_sm, register=active)
        ty += 36

        sw_sz = (lbw - 18) // 4
        for idx, col in enumerate(SKIN_EDITOR_PALETTE):
            if ty + sw_sz > lpanel.bottom - 10:
                break
            sx = lx + (idx % 4) * (sw_sz + 6)
            sy = ty + (idx // 4) * (sw_sz + 6)
            sr = pg.Rect(sx, sy, sw_sz, sw_sz)
            pg.draw.rect(screen, col[:3], sr, border_radius=4)
            is_c = self.skin_ed_color[:3] == col[:3]
            self._draw_rect(screen, self.C_TEXT if is_c else self.C_BORDER, sr, radius=4, border=2 if is_c else 1)
            if active:
                self._hitboxes.append((
                    sr,
                    lambda c=col: (
                        setattr(self, "skin_ed_color", c),
                        setattr(self, "skin_ed_hex", f"#{c[0]:02X}{c[1]:02X}{c[2]:02X}"),
                        setattr(self, "skin_ed_tool", "brush") if self.skin_ed_tool == "eraser" else None,
                    ),
                ))

        # Center 64x64 Interactive Pixel Canvas
        mpanel = pg.Rect(mid_x, y, mid_w, h)
        self._draw_rect(screen, self.C_SURFACE, mpanel, radius=9)
        self._draw_rect(screen, self.C_BORDER, mpanel, radius=9, border=1)

        cell = max(3, min((mpanel.w - 28) // 64, (mpanel.h - 46) // 64))
        c_sz = cell * 64
        cx = mpanel.x + (mpanel.w - c_sz) // 2
        cy = mpanel.y + 28 + max(0, (mpanel.h - 36 - c_sz) // 2)
        crect = pg.Rect(cx, cy, c_sz, c_sz)
        self._skin_canvas_rect = crect

        self._draw_text(
            screen,
            self.f_mono_sm,
            f"64x64 TEXTURE CANVAS ({cell}x zoom) — Left-drag: Paint | Right-click: Eyedropper",
            mpanel.x + 12,
            mpanel.y + 8,
            self.C_DIM,
            max_px=mpanel.w - 24,
        )

        # Checkerboard transparency backdrop
        chk = max(4, cell * 2)
        for yy in range(0, c_sz, chk):
            for xx in range(0, c_sz, chk):
                c_bg = (34, 38, 48) if ((xx // chk + yy // chk) % 2 == 0) else (24, 27, 35)
                pg.draw.rect(screen, c_bg, pg.Rect(cx + xx, cy + yy, min(chk, c_sz - xx), min(chk, c_sz - yy)))

        self._skin_ed_rebuild_surface()
        if self._skin_ed_surf is not None:
            scaled = pg.transform.scale(self._skin_ed_surf, (c_sz, c_sz))
            screen.blit(scaled, (cx, cy))

        if self.skin_ed_grid and cell >= 4:
            for g in range(0, 65, 2 if cell < 6 else 1):
                col_g = (44, 50, 64) if (g % 8 != 0) else (66, 76, 98)
                pg.draw.line(screen, col_g, (cx + g * cell, cy), (cx + g * cell, cy + c_sz))
                pg.draw.line(screen, col_g, (cx, cy + g * cell), (cx + c_sz, cy + g * cell))

        if self.skin_ed_uv:
            for ux, uy, uw, uh, ulbl in SKIN_UV_REGIONS:
                ur = pg.Rect(cx + ux * cell, cy + uy * cell, uw * cell, uh * cell)
                pg.draw.rect(screen, (56, 189, 248), ur, 1)
                self._draw_text(screen, self.f_mono_sm, ulbl, ur.x + 3, ur.y + 2, (56, 189, 248))

        pg.draw.rect(screen, self.C_BORDER_HI, crect, 1)

        # Right Preview & Save Panel
        if right_w > 0:
            rpanel = pg.Rect(mpanel.right + 12, y, right_w, h)
            self._draw_rect(screen, self.C_SURFACE, rpanel, radius=9)
            self._draw_rect(screen, self.C_BORDER, rpanel, radius=9, border=1)

            rx = rpanel.x + 12
            ry = rpanel.y + 12
            rbw = right_w - 24
            self._draw_text(screen, self.f_mono_sm, "LIVE PREVIEW", rx, ry, self.C_DIM)
            ry += 18
            pw = (rbw - 8) // 2
            ph = min(175, max(108, h - 240))
            self._draw_skin_char_preview_pg(screen, pg.Rect(rx, ry, pw, ph), back=False)
            self._draw_skin_char_preview_pg(screen, pg.Rect(rx + pw + 8, ry, pw, ph), back=True)
            ry += ph + 12

            self._draw_text(screen, self.f_mono_sm, "Skin Name", rx, ry, self.C_DIM)
            ry += 16
            self._input_box(screen, pg.Rect(rx, ry, rbw, 28), "skin_ed_name", self.skin_ed_name, "Custom Skin", register=active)
            ry += 34
            self._button(
                screen,
                pg.Rect(rx, ry, rbw, 26),
                f"Model: {self.skin_ed_variant}",
                lambda: setattr(self, "skin_ed_variant", "slim" if self.skin_ed_variant == "classic" else "classic"),
                font=self.f_mono_sm,
                register=active,
            )
            ry += 32
            half_r = (rbw - 6) // 2
            self._button(
                screen,
                pg.Rect(rx, ry, half_r, 26),
                "Starter",
                lambda: self._skin_ed_load_rgba(create_starter_skin_rgba64(), "Starter Skin", self.skin_ed_variant),
                font=self.f_small_b,
                register=active,
            )
            self._button(
                screen,
                pg.Rect(rx + half_r + 6, ry, half_r, 26),
                "Blank",
                lambda: self._skin_ed_load_rgba(bytearray(64 * 64 * 4), "Blank Skin", self.skin_ed_variant),
                font=self.f_small_b,
                register=active,
            )
            ry += 34
            self._button(
                screen,
                pg.Rect(rx, ry, rbw, 30),
                "Save to Library",
                lambda: self._skin_ed_save(apply_now=False),
                bg=self.C_BLUE,
                hover_bg=self.C_BLUE_HOVER,
                border_color=None,
                font=self.f_small_b,
                register=active,
            )
            ry += 36
            self._button(
                screen,
                pg.Rect(rx, ry, rbw, 32),
                "Save & Apply Mojang",
                lambda: self._skin_ed_save(apply_now=True),
                bg=self.C_ACCENT,
                hover_bg=self.C_ACCENT_HOVER,
                fg=(10, 20, 14),
                border_color=None,
                font=self.f_small_b,
                enabled=not self.runner.busy,
                register=active,
            )


    def _pg_skin_upload_file(self, save_only: bool = False) -> None:
        variant = self.skin_variant or "classic"
        chosen = _browse_skin_png_dialog()
        if not chosen:
            self.status_msg = "Skin file selection cancelled."
            return
        if save_only:
            try:
                entry = add_skin_from_file(self.meta_dir, chosen, variant=variant)
                self._refresh_skin_picker_modal()
                self.status_msg = f"Added '{entry['name']}' to skin library."
            except Exception as exc:
                self.status_msg = f"Skin add failed: {exc}"
            return

        def _task():
            return apply_skin_from_file(self.meta_dir, chosen, variant=variant, save_to_library=True)
        def _done(_r, err):
            self._refresh_skin_picker_modal()
            self.status_msg = f"Skin upload failed: {err}" if err else "Uploaded skin from file & saved to library!"
        if self.runner.start("Upload Skin File", _task, _done):
            self.log_open = True
            self.status_msg = "Uploading skin file to Mojang..."

    def _pg_skin_upload_url(self, save_only: bool = False) -> None:
        variant = self.skin_variant or "classic"
        title = "Add Skin to Library from PNG URL" if save_only else "Upload & Apply Skin from PNG URL"

        def _submit(url: str) -> None:
            if not url:
                return
            if save_only:
                def _task():
                    return add_skin_from_url(self.meta_dir, url, variant=variant)
                def _done(entry, err):
                    self._open_skin_picker_modal()
                    self.status_msg = f"Skin URL error: {err}" if err else f"Saved '{entry['name']}' to library."
                self.runner.start("Save Skin URL", _task, _done)
            else:
                def _task():
                    return apply_skin_from_url(self.meta_dir, url, variant=variant, save_to_library=True)
                def _done(_r, err):
                    self._open_skin_picker_modal()
                    self.status_msg = f"Skin URL upload failed: {err}" if err else "Applied skin from URL!"
                if self.runner.start("Upload Skin URL", _task, _done):
                    self.log_open = True
                    self.status_msg = "Applying skin from URL..."

        self._open_text_input_modal(title, "", _submit)

    def _pg_skin_import_player(self) -> None:
        def _submit(uname: str) -> None:
            if not uname:
                return
            def _task():
                return add_skin_from_player(self.meta_dir, uname)
            def _done(entry, err):
                self._open_skin_picker_modal()
                self.status_msg = f"Player import failed: {err}" if err else f"Imported skin for '{entry['name']}'."
            self.runner.start(f"Import Skin ({uname})", _task, _done)

        self._open_text_input_modal("Import Skin from Minecraft Username", "", _submit)

    def _pg_skin_apply_selected(self, skin_id: str, skin_name: str) -> None:
        def _task():
            return apply_library_skin(self.meta_dir, skin_id)
        def _done(_r, err):
            self.status_msg = f"Apply skin failed: {err}" if err else f"Applied skin '{skin_name}' to your account!"
        if self.runner.start(f"Apply Skin ({skin_name})", _task, _done):
            self.log_open = True
            self.status_msg = f"Uploading '{skin_name}' to Mojang..."

    def _pg_skin_reset(self) -> None:
        def _task():
            return reset_mc_skin(self.meta_dir)
        def _done(_r, err):
            self.status_msg = f"Reset skin failed: {err}" if err else "Reset skin to Mojang default."
        if self.runner.start("Reset Skin", _task, _done):
            self.log_open = True
            self.status_msg = "Resetting skin to default..."

    def _do_logout(self) -> None:
        auth_file = self.meta_dir / "auth_cache.json"
        if auth_file.is_file():
            auth_file.unlink(missing_ok=True)
            self._refresh_diagnostics()
            self.status_msg = "Logged out (removed auth_cache.json)."
        else:
            self.status_msg = "No cached Microsoft session found."

    def _confirm_clear_mods_cache(self) -> None:
        def _do() -> None:
            if self.mods_cache_dir.is_dir():
                shutil.rmtree(self.mods_cache_dir, ignore_errors=True)
            self._refresh_diagnostics()
            self.status_msg = "Cleared ~/.mcmodscache."

        self._open_confirm_modal("Clear Mods Cache", f"Delete all cached files in {self.mods_cache_dir}?", _do)

    # ---- Modal Rendering ----

    def _draw_modal_frame(self, screen, bw: int, bh: int, border_col=None):
        pg = self.pg
        box = pg.Rect((self.width - bw) // 2, (self.height - bh) // 2, bw, bh)
        shadow = pg.Rect(box.x + 6, box.y + 8, box.w, box.h)
        s_surf = pg.Surface((shadow.w, shadow.h), pg.SRCALPHA)
        self._draw_rect(s_surf, (0, 0, 0, 110), pg.Rect(0, 0, shadow.w, shadow.h), radius=12)
        screen.blit(s_surf, (shadow.x, shadow.y))
        self._draw_rect(screen, self.C_SURFACE, box, radius=10)
        self._draw_rect(screen, border_col or self.C_BORDER_HI, box, radius=10, border=1)
        return box

    def _render_modal(self, screen) -> None:
        pg = self.pg
        assert self.modal is not None

        dim = pg.Surface((self.width, self.height), pg.SRCALPHA)
        dim.fill((6, 8, 12, 175))
        screen.blit(dim, (0, 0))

        kind = self.modal["kind"]

        if kind == "palette":
            bw = min(620, self.width - 60)
            items = self._palette_filtered()
            vis = min(9, max(1, len(items)))
            bh = 82 + vis * 36
            box = pg.Rect((self.width - bw) // 2, max(48, (self.height - bh) // 3), bw, bh)
            self._draw_rect(screen, self.C_SURFACE, box, radius=10)
            self._draw_rect(screen, self.C_ACCENT, box, radius=10, border=1)

            self._input_box(
                screen,
                pg.Rect(box.x + 14, box.y + 14, bw - 28, 36),
                "modal:palette",
                self.modal["query"],
                "Type a command or profile name... (Up/Down, Enter, Esc)",
                mono=True,
                prefix=">",
            )
            pg.draw.line(screen, self.C_BORDER, (box.x + 10, box.y + 58), (box.right - 10, box.y + 58))

            if not items:
                self._draw_text(screen, self.f_mono, "No matching commands.", box.x + 20, box.y + 72, self.C_DIM)
                return

            self.modal["idx"] = max(0, min(self.modal["idx"], len(items) - 1))
            start = max(0, self.modal["idx"] - vis // 2)
            for j, (title, badge, cb) in enumerate(items[start : start + vis]):
                real_i = start + j
                row_r = pg.Rect(box.x + 12, box.y + 66 + j * 36, bw - 24, 32)
                is_sel = real_i == self.modal["idx"]
                hovered = row_r.collidepoint(self._mouse_pos)
                if is_sel or hovered:
                    self._draw_rect(screen, self.C_CARD_ACTIVE if is_sel else self.C_CARD, row_r, radius=6)
                self._draw_text(
                    screen,
                    self.f_bold if is_sel else self.f_body,
                    title,
                    row_r.x + 12,
                    row_r.y + 8,
                    self.C_ACCENT if is_sel else self.C_TEXT,
                    max_px=row_r.w - 170,
                )
                b_img = self.f_mono_sm.render(badge, True, self.C_DIM)
                screen.blit(b_img, (row_r.right - b_img.get_width() - 10, row_r.y + 9))
                self._hitboxes.append((row_r, lambda fn=cb: (self._close_modal(), fn())))
            return


        if kind == "skin_picker":
            mode = self.modal.get("mode", "library")
            skins = self.modal["skins"]
            bw = min(880, self.width - 50)
            bh = min(620, self.height - 50)
            box = self._draw_modal_frame(screen, bw, bh, self.C_ACCENT)
            self._draw_text(screen, self.f_title, "Skin Picker, Library & Online Browser", box.x + 20, box.y + 14, self.C_TEXT)

            # Mode Switcher Pills: My Library | Browse Online
            self._button(
                screen,
                pg.Rect(box.right - 292, box.y + 12, 126, 28),
                f"My Library ({len(skins)})",
                lambda: (self.modal.__setitem__("mode", "library"), setattr(self, "focused_input", None)),
                bg=self.C_CARD_ACTIVE if mode == "library" else self.C_CARD,
                fg=self.C_ACCENT if mode == "library" else self.C_MUTED,
                border_color=self.C_ACCENT if mode == "library" else self.C_BORDER,
                font=self.f_small_b,
            )
            self._button(
                screen,
                pg.Rect(box.right - 158, box.y + 12, 138, 28),
                "Browse Online",
                lambda: (self.modal.__setitem__("mode", "browse"), setattr(self, "focused_input", "modal:skin_query")),
                bg=self.C_CARD_ACTIVE if mode == "browse" else self.C_CARD,
                fg=self.C_ACCENT if mode == "browse" else self.C_MUTED,
                border_color=self.C_ACCENT if mode == "browse" else self.C_BORDER,
                font=self.f_small_b,
            )

            act = self.modal.get("active_skin")
            act_txt = (
                f"Active Mojang Account: {act['username']}  (model: {act['variant']})"
                if act
                else "Sign in with Microsoft to apply skins directly to your Minecraft account."
            )
            self._draw_text(screen, self.f_mono_sm, act_txt, box.x + 20, box.y + 42, self.C_CYAN, max_px=bw - 40)

            if mode == "browse":
                # Online Skin Browser toolbar
                ay = box.y + 66
                q_w = max(160, bw - 350)
                self._input_box(
                    screen,
                    pg.Rect(box.x + 20, ay, q_w, 32),
                    "modal:skin_query",
                    self.modal.get("browse_query", ""),
                    "Search skins (e.g. knight, cat, cyberpunk, or player name)...",
                    prefix="/",
                )
                cur_src = self.modal.get("browse_source", "all")
                self._button(
                    screen,
                    pg.Rect(box.x + 28 + q_w, ay, 130, 32),
                    f"Src: {cur_src}",
                    lambda s=cur_src: self.modal.__setitem__(
                        "browse_source",
                        SKIN_BROWSER_SOURCES[(SKIN_BROWSER_SOURCES.index(s) + 1) % len(SKIN_BROWSER_SOURCES)],
                    ),
                    font=self.f_mono_sm,
                )
                self._button(
                    screen,
                    pg.Rect(box.x + 166 + q_w, ay, 82, 32),
                    "Search",
                    lambda: (self.modal.__setitem__("browse_page", 1), self._pg_skin_browse_search()),
                    bg=self.C_ACCENT,
                    hover_bg=self.C_ACCENT_HOVER,
                    fg=(10, 20, 14),
                    border_color=None,
                    font=self.f_small_b,
                    enabled=not self.runner.busy,
                )
                self._button(
                    screen,
                    pg.Rect(box.x + 256 + q_w, ay, 28, 32),
                    "<",
                    lambda: (self.modal.__setitem__("browse_page", max(1, int(self.modal.get("browse_page", 1)) - 1)), self._pg_skin_browse_search()),
                    font=self.f_mono_b,
                    enabled=(int(self.modal.get("browse_page", 1)) > 1 and not self.runner.busy),
                )
                self._button(
                    screen,
                    pg.Rect(box.x + 290 + q_w, ay, 28, 32),
                    ">",
                    lambda: (self.modal.__setitem__("browse_page", int(self.modal.get("browse_page", 1)) + 1), self._pg_skin_browse_search()),
                    font=self.f_mono_b,
                    enabled=not self.runner.busy,
                )

                view_rect = pg.Rect(box.x + 20, box.y + 108, bw - 40, bh - 170)
                self._draw_rect(screen, self.C_INPUT_BG, view_rect, radius=7)
                self._draw_rect(screen, self.C_BORDER, view_rect, radius=7, border=1)

                results = self.modal.get("browse_results") or []
                if not results:
                    warns = self.modal.get("browse_warnings") or []
                    msg = warns[0] if warns else "Type a search term (or leave blank for popular skins) and click Search."
                    self._draw_text(screen, self.f_body, msg, view_rect.x + 16, view_rect.y + 20, self.C_AMBER if warns else self.C_MUTED, max_px=view_rect.w - 32)
                else:
                    row_h = 58
                    vis = max(1, (view_rect.h - 14) // row_h)
                    max_sc = max(0, len(results) - vis)
                    sc = max(0, min(int(self.modal.get("browse_scroll", 0)), max_sc))
                    self.modal["browse_scroll"] = sc
                    self._scroll_zones.append(
                        (view_rect, lambda d, ms=max_sc: self.modal.__setitem__("browse_scroll", max(0, min(ms, int(self.modal.get("browse_scroll", 0)) - d))))
                    )
                    old_clip = screen.get_clip()
                    screen.set_clip(pg.Rect(view_rect.x + 2, view_rect.y + 2, view_rect.w - 4, view_rect.h - 4))
                    for i in range(sc, min(len(results), sc + vis)):
                        it = results[i]
                        ry = view_rect.y + 8 + (i - sc) * row_h
                        sr = pg.Rect(view_rect.x + 10, ry, view_rect.w - 24, row_h - 6)
                        is_s = i == self.modal.get("browse_idx", 0)
                        self._draw_rect(screen, self.C_CARD_ACTIVE if is_s else self.C_CARD, sr, radius=7)
                        self._draw_rect(screen, self.C_ACCENT if is_s else self.C_BORDER, sr, radius=7, border=1)
                        self._hitboxes.append((sr, lambda idx=i: self.modal.__setitem__("browse_idx", idx)))

                        head_surf = self._get_skin_head_from_url(it.get("skin_url") or "", 40)
                        if head_surf is not None:
                            screen.blit(head_surf, (sr.x + 8, sr.y + 6))
                        self._draw_text(screen, self.f_bold, it.get("name", "?"), sr.x + 58, sr.y + 7, self.C_TEXT, max_px=sr.w - 310)
                        self._draw_text(
                            screen,
                            self.f_mono_sm,
                            f"[{it.get('source', '?')}]  {it.get('variant', 'classic')}  |  {it.get('author', '')}",
                            sr.x + 58,
                            sr.y + 27,
                            self.C_DIM,
                            max_px=sr.w - 310,
                        )
                        self._button(
                            screen,
                            pg.Rect(sr.right - 238, sr.y + 11, 74, 30),
                            "Save",
                            lambda item=it: self._pg_skin_save_online(item, apply_now=False),
                            font=self.f_small_b,
                            enabled=not self.runner.busy,
                        )
                        self._button(
                            screen,
                            pg.Rect(sr.right - 158, sr.y + 11, 74, 30),
                            "Apply",
                            lambda item=it: self._pg_skin_save_online(item, apply_now=True),
                            bg=self.C_ACCENT,
                            hover_bg=self.C_ACCENT_HOVER,
                            fg=(10, 20, 14),
                            border_color=None,
                            font=self.f_small_b,
                            enabled=not self.runner.busy,
                        )
                        self._button(
                            screen,
                            pg.Rect(sr.right - 78, sr.y + 11, 68, 30),
                            "Page",
                            lambda u=it.get("page_url", ""): webbrowser.open(u) if u else None,
                            font=self.f_small_b,
                        )
                    screen.set_clip(old_clip)
                    self._draw_scrollbar(screen, view_rect, len(results), vis, sc)

                self._button(
                    screen,
                    pg.Rect(box.x + 20, box.bottom - 48, 126, 34),
                    "Open NameMC",
                    lambda: webbrowser.open("https://namemc.com/minecraft-skins"),
                    font=self.f_small_b,
                )
                self._button(
                    screen,
                    pg.Rect(box.x + 154, box.bottom - 48, 156, 34),
                    "Open PlanetMC",
                    lambda: webbrowser.open("https://www.planetminecraft.com/skins/"),
                    font=self.f_small_b,
                )
                self._button(screen, pg.Rect(box.right - 102, box.bottom - 48, 82, 34), "Close", self._close_modal)
                return

            # Action bar: Variant toggle, Upload File, Upload URL, Add File, Import Player, Reset
            ay = box.y + 66
            ax = box.x + 20
            cur_var = self.modal.get("variant", "classic")
            self._button(
                screen,
                pg.Rect(ax, ay, 118, 30),
                f"Model: {cur_var}",
                lambda: self.modal.__setitem__("variant", "slim" if cur_var == "classic" else "classic"),
                bg=self.C_CARD_ACTIVE,
                fg=self.C_ACCENT,
                font=self.f_mono_sm,
            )
            ax += 126
            self._button(
                screen,
                pg.Rect(ax, ay, 134, 30),
                "Upload File...",
                lambda: self._pg_skin_upload_file(save_only=False),
                bg=self.C_ACCENT,
                hover_bg=self.C_ACCENT_HOVER,
                fg=(10, 20, 14),
                border_color=None,
                font=self.f_small_b,
                enabled=not self.runner.busy,
            )
            ax += 142
            self._button(
                screen,
                pg.Rect(ax, ay, 122, 30),
                "Upload URL...",
                lambda: self._pg_skin_upload_url(save_only=False),
                bg=self.C_BLUE,
                hover_bg=self.C_BLUE_HOVER,
                border_color=None,
                font=self.f_small_b,
                enabled=not self.runner.busy,
            )
            ax += 130
            self._button(
                screen,
                pg.Rect(ax, ay, 112, 30),
                "+ Save File",
                lambda: self._pg_skin_upload_file(save_only=True),
                font=self.f_small_b,
            )
            ax += 120
            self._button(
                screen,
                pg.Rect(ax, ay, 122, 30),
                "+ Player Skin",
                self._pg_skin_import_player,
                font=self.f_small_b,
                enabled=not self.runner.busy,
            )
            if ax + 130 <= box.right - 20:
                self._button(
                    screen,
                    pg.Rect(box.right - 98, ay, 78, 30),
                    "Reset",
                    self._pg_skin_reset,
                    bg=(52, 24, 28),
                    hover_bg=self.C_DANGER,
                    fg=self.C_DANGER_HOVER,
                    border_color=(110, 42, 46),
                    font=self.f_small_b,
                    enabled=not self.runner.busy,
                )

            # Library List
            view_rect = pg.Rect(box.x + 20, box.y + 108, bw - 40, bh - 170)
            self._draw_rect(screen, self.C_INPUT_BG, view_rect, radius=7)
            self._draw_rect(screen, self.C_BORDER, view_rect, radius=7, border=1)

            if not skins:
                self._draw_text(
                    screen,
                    self.f_body,
                    "Your skin library is empty. Switch to 'Browse Online' or upload a file/URL above.",
                    view_rect.x + 16,
                    view_rect.y + 20,
                    self.C_MUTED,
                    max_px=view_rect.w - 32,
                )
            else:
                row_h = 58
                vis = max(1, (view_rect.h - 14) // row_h)
                max_sc = max(0, len(skins) - vis)
                self.modal["scroll"] = max(0, min(self.modal["scroll"], max_sc))
                self._scroll_zones.append(
                    (view_rect, lambda d, ms=max_sc: self.modal.__setitem__("scroll", max(0, min(ms, self.modal["scroll"] - d))))
                )
                old_clip = screen.get_clip()
                screen.set_clip(pg.Rect(view_rect.x + 2, view_rect.y + 2, view_rect.w - 4, view_rect.h - 4))
                for i in range(self.modal["scroll"], min(len(skins), self.modal["scroll"] + vis)):
                    sk = skins[i]
                    ry = view_rect.y + 8 + (i - self.modal["scroll"]) * row_h
                    sr = pg.Rect(view_rect.x + 10, ry, view_rect.w - 24, row_h - 6)
                    is_s = i == self.modal["idx"]
                    self._draw_rect(screen, self.C_CARD_ACTIVE if is_s else self.C_CARD, sr, radius=7)
                    self._draw_rect(screen, self.C_ACCENT if is_s else self.C_BORDER, sr, radius=7, border=1)
                    self._hitboxes.append((sr, lambda idx=i: self.modal.__setitem__("idx", idx)))

                    head_surf = self._get_skin_head_surface(str(get_skin_file_path(self.meta_dir, sk)), 40)
                    if head_surf is not None:
                        screen.blit(head_surf, (sr.x + 8, sr.y + 6))
                    self._draw_text(screen, self.f_bold, sk.get("name", "?"), sr.x + 58, sr.y + 7, self.C_TEXT, max_px=sr.w - 300)
                    self._draw_text(
                        screen,
                        self.f_mono_sm,
                        f"[{sk.get('variant', 'classic')}]  {sk.get('width', 64)}x{sk.get('height', 64)}  |  added {sk.get('added_at', '')}",
                        sr.x + 58,
                        sr.y + 27,
                        self.C_DIM,
                        max_px=sr.w - 300,
                    )
                    self._button(
                        screen,
                        pg.Rect(sr.right - 236, sr.y + 11, 74, 30),
                        sk.get("variant", "classic"),
                        lambda sid=sk["id"]: (toggle_library_skin_variant(self.meta_dir, sid), self._refresh_skin_picker_modal()),
                        font=self.f_mono_sm,
                    )
                    self._button(
                        screen,
                        pg.Rect(sr.right - 156, sr.y + 11, 74, 30),
                        "Apply",
                        lambda sid=sk["id"], sn=sk.get("name", "skin"): self._pg_skin_apply_selected(sid, sn),
                        bg=self.C_ACCENT,
                        hover_bg=self.C_ACCENT_HOVER,
                        fg=(10, 20, 14),
                        border_color=None,
                        font=self.f_small_b,
                        enabled=not self.runner.busy,
                    )
                    self._button(
                        screen,
                        pg.Rect(sr.right - 76, sr.y + 11, 66, 30),
                        "Delete",
                        lambda sid=sk["id"]: (delete_skin_from_library(self.meta_dir, sid), self._refresh_skin_picker_modal()),
                        bg=(52, 24, 28),
                        hover_bg=self.C_DANGER,
                        fg=self.C_DANGER_HOVER,
                        border_color=(110, 42, 46),
                        font=self.f_small_b,
                    )
                screen.set_clip(old_clip)
                self._draw_scrollbar(screen, view_rect, len(skins), vis, self.modal["scroll"])

            self._button(screen, pg.Rect(box.right - 102, box.bottom - 48, 82, 34), "Close", self._close_modal)
            return


        if kind == "help":
            box = self._draw_modal_frame(screen, 580, 410, self.C_CYAN)
            self._draw_text(screen, self.f_title, "Keyboard & TUI Shortcuts", box.x + 20, box.y + 16, self.C_TEXT)
            rows = [
                ("Ctrl + K  or  :", "Open Command Palette (fuzzy search actions & profiles)"),
                ("1 - 5", "Switch Workspace Tabs (Profiles, Discover, Library, Modpacks, System)"),
                ("`  (backtick)", "Toggle Dev Console Drawer (supports live server stdin)"),
                ("/", "Jump to Discover & focus Search input"),
                ("j / k  or  Up / Down", "Move selection in Profiles, Discover, or Library"),
                ("Enter  /  Double-Click", "Launch Profile / Open Info / Install selected"),
                ("i", "Open Modrinth-style Project Info for selected Discover result"),
                ("n  /  e", "New Profile / Edit Active Profile"),
                ("Ctrl + V / C / A", "Paste / Copy / Clear while typing in any input field"),
                ("Esc", "Close modal or exit INSERT mode -> NORMAL mode"),
            ]
            ry = box.y + 56
            for k, desc in rows:
                self._draw_pill(screen, box.x + 20, ry, k, self.C_INPUT_BG, self.C_CYAN, border=self.C_BORDER)
                self._draw_text(screen, self.f_body, desc, box.x + 195, ry + 1, self.C_TEXT, max_px=box.w - 215)
                ry += 30
            self._button(screen, pg.Rect(box.right - 108, box.bottom - 48, 88, 32), "Close", self._close_modal)
            return

        if kind == "eula_prompt":
            box = self._draw_modal_frame(screen, 560, 235, self.C_ACCENT)
            self._draw_text(screen, self.f_title, "Accept Minecraft Server EULA", box.x + 20, box.y + 16, self.C_TEXT)
            self._draw_text(
                screen,
                self.f_body,
                f"To launch server '{self.modal['profile_name']}', you must agree to Mojang's EULA:",
                box.x + 20,
                box.y + 56,
                self.C_MUTED,
                max_px=box.w - 40,
            )
            self._draw_text(screen, self.f_bold, "https://aka.ms/MinecraftEULA", box.x + 20, box.y + 82, self.C_CYAN)
            self._draw_text(screen, self.f_small, "Clicking 'Accept & Launch' writes eula=true to:", box.x + 20, box.y + 114, self.C_MUTED)
            self._draw_text(screen, self.f_mono, self.modal["eula_path"], box.x + 20, box.y + 134, self.C_TEXT, max_px=box.w - 40)
            self._button(
                screen,
                pg.Rect(box.x + 20, box.bottom - 50, 175, 34),
                "Open EULA in Browser",
                lambda: webbrowser.open("https://aka.ms/MinecraftEULA"),
                font=self.f_small_b,
            )
            self._button(
                screen,
                pg.Rect(box.right - 252, box.bottom - 50, 92, 34),
                "Decline",
                self._decline_eula_modal,
                font=self.f_small_b,
            )
            self._button(
                screen,
                pg.Rect(box.right - 152, box.bottom - 50, 132, 34),
                "Accept & Launch",
                self._accept_eula_modal,
                bg=self.C_ACCENT,
                hover_bg=self.C_ACCENT_HOVER,
                fg=(10, 20, 14),
                border_color=None,
                font=self.f_small_b,
            )
            return

        if kind == "confirm":
            box = self._draw_modal_frame(screen, 480, 175)
            self._draw_text(screen, self.f_title, self.modal["title"], box.x + 20, box.y + 16, self.C_TEXT)
            self._draw_text(screen, self.f_body, self.modal["message"], box.x + 20, box.y + 62, self.C_MUTED, max_px=box.w - 40)
            cb = self.modal["on_confirm"]
            self._button(screen, pg.Rect(box.right - 208, box.bottom - 48, 92, 34), "Cancel", self._close_modal)
            self._button(
                screen,
                pg.Rect(box.right - 108, box.bottom - 48, 92, 34),
                "Confirm",
                lambda: self._finish_confirm(cb),
                bg=self.C_DANGER,
                hover_bg=self.C_DANGER_HOVER,
                border_color=None,
            )
            return

        if kind == "text_input":
            box = self._draw_modal_frame(screen, 560, 178)
            self._draw_text(screen, self.f_heading, self.modal["title"], box.x + 20, box.y + 18, self.C_TEXT, max_px=box.w - 40)
            self._input_box(screen, pg.Rect(box.x + 20, box.y + 56, box.w - 40, 36), "modal:value", self.modal["value"], mono=True)
            self._button(screen, pg.Rect(box.right - 208, box.bottom - 48, 92, 34), "Cancel", self._close_modal)
            self._button(
                screen,
                pg.Rect(box.right - 108, box.bottom - 48, 92, 34),
                "OK",
                self._submit_text_modal,
                bg=self.C_ACCENT,
                hover_bg=self.C_ACCENT_HOVER,
                fg=(10, 20, 14),
                border_color=None,
            )
            return

        if kind == "profile_form":
            box = self._draw_modal_frame(screen, 600, 425)
            title = "Edit Profile" if self.modal["edit"] else "Create New Profile"
            self._draw_text(screen, self.f_title, title, box.x + 20, box.y + 16, self.C_TEXT)

            f = self.modal["fields"]
            y = box.y + 58

            self._draw_text(screen, self.f_mono_sm, "Profile Name", box.x + 20, y + 9, self.C_MUTED)
            self._input_box(screen, pg.Rect(box.x + 150, y, box.w - 170, 32), "modal:name", f["name"], "e.g. survival")
            y += 44

            self._draw_text(screen, self.f_mono_sm, "Side / Loader", box.x + 20, y + 9, self.C_MUTED)
            side_lbl = "Server" if self.modal["server"] else "Client"
            self._button(
                screen,
                pg.Rect(box.x + 150, y, 114, 32),
                f"Side: {side_lbl}",
                self._toggle_modal_side,
                bg=self.C_BLUE if self.modal["server"] else self.C_CARD_ACTIVE,
                font=self.f_mono_sm,
            )
            self._button(
                screen,
                pg.Rect(box.x + 272, y, box.w - 292, 32),
                f"Loader: {self.modal['loader']} (click to cycle)",
                self._cycle_modal_loader,
                font=self.f_mono_sm,
            )
            y += 44

            self._draw_text(screen, self.f_mono_sm, "MC Version", box.x + 20, y + 9, self.C_MUTED)
            self._input_box(screen, pg.Rect(box.x + 150, y, 165, 32), "modal:mc_version", f["mc_version"], DEFAULT_MC_VERSION, mono=True)
            self._draw_text(screen, self.f_mono_sm, "Max RAM", box.x + 332, y + 9, self.C_MUTED)
            self._input_box(screen, pg.Rect(box.x + 404, y, box.w - 424, 32), "modal:max_mem", f["max_mem"], MAX_MEMORY, mono=True)
            y += 44

            self._draw_text(screen, self.f_mono_sm, "Directory", box.x + 20, y + 9, self.C_MUTED)
            self._input_box(screen, pg.Rect(box.x + 150, y, box.w - 170, 32), "modal:dir", f["dir"], mono=True)
            y += 44

            self._draw_text(screen, self.f_mono_sm, "Custom Path", box.x + 20, y + 9, self.C_MUTED)
            self._input_box(
                screen,
                pg.Rect(box.x + 150, y, box.w - 170, 32),
                "modal:custom_path",
                f["custom_path"],
                "(only when loader=custom)",
                mono=True,
            )

            self._draw_text(screen, self.f_mono_sm, "Tab: next field  |  Enter: save  |  Esc: cancel", box.x + 20, box.bottom - 38, self.C_DIM)
            self._button(screen, pg.Rect(box.right - 210, box.bottom - 50, 92, 34), "Cancel", self._close_modal)
            self._button(
                screen,
                pg.Rect(box.right - 110, box.bottom - 50, 92, 34),
                "Save",
                self._save_profile_modal,
                bg=self.C_ACCENT,
                hover_bg=self.C_ACCENT_HOVER,
                fg=(10, 20, 14),
                border_color=None,
            )
            return

        if kind == "project_info":
            info = self.modal["info"]
            versions = info.get("recent_versions") or []
            bw = min(860, self.width - 60)
            bh = min(610, self.height - 60)
            box = self._draw_modal_frame(screen, bw, bh)

            maker = info.get("author") or (info.get("creators") or ["?"])[0]
            info_icon = (
                self.icon_mgr.get_pygame_surface(pg, info.get("icon_url") or "", 48, radius=8)
                if self.show_real_icons
                else None
            )
            title_x = box.x + 20
            if info_icon is not None:
                screen.blit(info_icon, (box.x + 20, box.y + 12))
                self._draw_rect(screen, self.C_BORDER_HI, pg.Rect(box.x + 20, box.y + 12, 48, 48), radius=8, border=1)
                title_x = box.x + 78

            self._draw_text(
                screen,
                self.f_title,
                f"{info.get('title', '?')}  by {maker}",
                title_x,
                box.y + 14,
                self.C_TEXT,
                max_px=box.right - title_x - 20,
            )
            self._draw_text(
                screen,
                self.f_mono_sm,
                f"[{info.get('source', '?')}]  {format_compact_count(info.get('downloads'))} DL  |  "
                f"{format_compact_count(info.get('follows'))} follows  |  Updated {info.get('updated', '-')}",
                title_x,
                box.y + 42,
                self.C_ACCENT,
                max_px=box.right - title_x - 20,
            )

            sub = self.modal["sub_tab"]
            sub_labels = ("Description", f"Versions ({len(versions)})", "Details & Links")
            tx = box.x + 20
            for idx, sl in enumerate(sub_labels):
                self._button(
                    screen,
                    pg.Rect(tx, box.y + 68, 144, 28),
                    sl,
                    lambda i=idx: self._set_info_subtab(i),
                    bg=self.C_CARD_ACTIVE if idx == sub else self.C_CARD,
                    fg=self.C_ACCENT if idx == sub else self.C_TEXT,
                    border_color=self.C_ACCENT if idx == sub else self.C_BORDER,
                    font=self.f_small_b,
                )
                tx += 152

            view_rect = pg.Rect(box.x + 20, box.y + 106, bw - 40, bh - 168)
            self._draw_rect(screen, self.C_INPUT_BG, view_rect, radius=7)
            self._draw_rect(screen, self.C_BORDER, view_rect, radius=7, border=1)

            old_clip = screen.get_clip()
            screen.set_clip(pg.Rect(view_rect.x + 2, view_rect.y + 2, view_rect.w - 4, view_rect.h - 4))
            if sub == 0:
                lines = _markdown_to_lines(
                    info.get("body") or info.get("description") or "",
                    max(42, (view_rect.w - 30) // 7),
                )
                line_h = 19
                vis = max(1, (view_rect.h - 16) // line_h)
                max_sc = max(0, len(lines) - vis)
                self.modal["scroll"] = max(0, min(self.modal["scroll"], max_sc))
                self._scroll_zones.append(
                    (view_rect, lambda d, ms=max_sc: self.modal.__setitem__("scroll", max(0, min(ms, self.modal["scroll"] - d))))
                )
                ly = view_rect.y + 10
                for ln in lines[self.modal["scroll"] : self.modal["scroll"] + vis]:
                    lcol = self.C_CYAN if ln.startswith("=== ") else self.C_TEXT
                    self._draw_text(screen, self.f_body, ln, view_rect.x + 12, ly, lcol, max_px=view_rect.w - 28)
                    ly += line_h
                screen.set_clip(old_clip)
                self._draw_scrollbar(screen, view_rect, len(lines), vis, self.modal["scroll"])

            elif sub == 1:
                if not versions:
                    self._draw_text(screen, self.f_body, "No version list returned by this source.", view_rect.x + 14, view_rect.y + 16, self.C_MUTED)
                    screen.set_clip(old_clip)
                else:
                    row_h = 48
                    vis = max(1, (view_rect.h - 14) // row_h)
                    max_sc = max(0, len(versions) - vis)
                    self.modal["scroll"] = max(0, min(self.modal["scroll"], max_sc))
                    self._scroll_zones.append(
                        (view_rect, lambda d, ms=max_sc: self.modal.__setitem__("scroll", max(0, min(ms, self.modal["scroll"] - d))))
                    )
                    for i in range(self.modal["scroll"], min(len(versions), self.modal["scroll"] + vis)):
                        v = versions[i]
                        ry = view_rect.y + 7 + (i - self.modal["scroll"]) * row_h
                        vr = pg.Rect(view_rect.x + 8, ry, view_rect.w - 20, row_h - 6)
                        is_v = i == self.modal["ver_idx"]
                        self._draw_rect(screen, self.C_CARD_ACTIVE if is_v else self.C_CARD, vr, radius=6)
                        self._draw_rect(screen, self.C_ACCENT if is_v else self.C_BORDER, vr, radius=6, border=1)
                        v_ld = ", ".join(v.get("loaders") or []) or "-"
                        v_mc = ", ".join((v.get("mc") or [])[-4:]) or "-"
                        self._draw_text(
                            screen,
                            self.f_mono_b,
                            f"{v.get('version', '?')}  [{v.get('version_type', 'release')}]",
                            vr.x + 10,
                            vr.y + 5,
                            self.C_ACCENT if is_v else self.C_TEXT,
                            max_px=vr.w - 20,
                        )
                        self._draw_text(
                            screen,
                            self.f_mono_sm,
                            f"loaders: {v_ld}  |  mc: {v_mc}  |  {v.get('date', '-')}",
                            vr.x + 10,
                            vr.y + 24,
                            self.C_MUTED,
                            max_px=vr.w - 20,
                        )
                        self._hitboxes.append((vr, lambda idx=i: self.modal.__setitem__("ver_idx", idx)))
                    screen.set_clip(old_clip)
                    self._draw_scrollbar(screen, view_rect, len(versions), vis, self.modal["scroll"])
            else:
                det_rows = [
                    ("Install Spec", info.get("install_spec", "-")),
                    ("Type", info.get("project_type", "-")),
                    ("Creators", ", ".join(info.get("creators") or [maker])),
                    ("Loaders", ", ".join(info.get("loaders") or ["-"])),
                    ("MC Versions", ", ".join((info.get("game_versions") or ["-"])[-14:])),
                    ("Categories", ", ".join(str(c) for c in (info.get("categories") or ["-"]))),
                    ("Environment", f"client={info.get('client_side', '?')} / server={info.get('server_side', '?')}"),
                    ("License", info.get("license") or "-"),
                    ("Page URL", info.get("url") or "-"),
                ]
                for lk, lu in (info.get("links") or {}).items():
                    det_rows.append((f"Link ({lk})", lu))
                ly = view_rect.y + 14
                for k, v in det_rows:
                    if ly + 22 > view_rect.bottom:
                        break
                    self._draw_text(screen, self.f_mono_b, f"{k:<15}", view_rect.x + 14, ly, self.C_CYAN)
                    self._draw_text(screen, self.f_body, str(v), view_rect.x + 150, ly, self.C_TEXT, max_px=view_rect.w - 166)
                    ly += 24
                screen.set_clip(old_clip)

            if info.get("url"):
                self._button(
                    screen,
                    pg.Rect(box.x + 20, box.bottom - 48, 148, 34),
                    "Open in Browser",
                    lambda u=info["url"]: webbrowser.open(u),
                    font=self.f_small_b,
                )
            inst_lbl = "Install Selected Ver" if (sub == 1 and versions) else "Install Latest"
            self._button(
                screen,
                pg.Rect(box.right - 266, box.bottom - 48, 154, 34),
                inst_lbl,
                self._install_from_info_modal,
                bg=self.C_ACCENT,
                hover_bg=self.C_ACCENT_HOVER,
                fg=(10, 20, 14),
                border_color=None,
                font=self.f_small_b,
                enabled=not self.runner.busy,
            )
            self._button(
                screen,
                pg.Rect(box.right - 102, box.bottom - 48, 82, 34),
                "Close",
                self._close_modal,
                font=self.f_small_b,
            )

    def _finish_confirm(self, cb) -> None:
        self.modal = None
        cb()

    def _close_modal(self) -> None:
        self.modal = None
        self.focused_input = None

    def _decline_eula_modal(self) -> None:
        self.modal = None
        self.focused_input = None
        self.status_msg = "Minecraft EULA declined. Server launch cancelled."

    def _accept_eula_modal(self) -> None:
        self.modal = None
        self.focused_input = None
        self._launch_active_profile(eula_accepted_override=True)

    def _toggle_modal_side(self) -> None:
        if not self.modal:
            return
        self.modal["server"] = not bool(self.modal["server"])
        loaders = SERVER_LOADERS if self.modal["server"] else CLIENT_LOADERS
        if self.modal["loader"] not in loaders:
            self.modal["loader"] = DEFAULT_SERVER_LOADER if self.modal["server"] else DEFAULT_CLIENT_LOADER

    def _cycle_modal_loader(self) -> None:
        if not self.modal:
            return
        loaders = SERVER_LOADERS if self.modal["server"] else CLIENT_LOADERS
        cur = self.modal["loader"]
        self.modal["loader"] = loaders[(loaders.index(cur) + 1) % len(loaders)] if cur in loaders else loaders[0]

    def _set_info_subtab(self, idx: int) -> None:
        if self.modal:
            self.modal["sub_tab"] = idx
            self.modal["scroll"] = 0

    def _install_from_info_modal(self) -> None:
        if not self.modal or self.modal.get("kind") != "project_info":
            return
        info = self.modal["info"]
        ctype = self.modal["ctype"]
        versions = info.get("recent_versions") or []
        if self.modal["sub_tab"] == 1 and versions:
            spec = versions[self.modal["ver_idx"]].get("install_spec") or info.get("install_spec")
        else:
            spec = info.get("install_spec")
        self._close_modal()
        if spec:
            self._install_spec(spec, ctype)

    # ---- Keyboard & TUI Navigation Routing ----

    def _get_focused_value(self) -> str:
        if self.focused_input == "search_query":
            return self.search_query
        if self.focused_input == "modpack_input":
            return self.modpack_input
        if self.focused_input == "console_input":
            return self.console_input
        if self.focused_input == "skin_browse_query":
            return self.skin_browse_query
        if self.focused_input == "skin_ed_name":
            return self.skin_ed_name
        if self.focused_input == "skin_ed_hex":
            return self.skin_ed_hex
        if self.modal and self.focused_input and self.focused_input.startswith("modal:"):
            subk = self.focused_input.split(":", 1)[1]
            if self.modal["kind"] == "palette" and subk == "palette":
                return self.modal["query"]
            if self.modal["kind"] == "text_input" and subk == "value":
                return self.modal["value"]
            if self.modal["kind"] == "skin_picker" and subk == "skin_query":
                return self.modal.get("browse_query", "")
            if self.modal["kind"] == "profile_form" and subk in self.modal["fields"]:
                return self.modal["fields"][subk]
        return ""

    def _set_focused_value(self, new_val: str) -> None:
        if self.focused_input == "search_query":
            self.search_query = new_val
        elif self.focused_input == "modpack_input":
            self.modpack_input = new_val
        elif self.focused_input == "console_input":
            self.console_input = new_val
        elif self.focused_input == "skin_browse_query":
            self.skin_browse_query = new_val
        elif self.focused_input == "skin_ed_name":
            self.skin_ed_name = new_val
        elif self.focused_input == "skin_ed_hex":
            self.skin_ed_hex = new_val
        elif self.modal and self.focused_input and self.focused_input.startswith("modal:"):
            subk = self.focused_input.split(":", 1)[1]
            if self.modal["kind"] == "palette" and subk == "palette":
                self.modal["query"] = new_val
                self.modal["idx"] = 0
            elif self.modal["kind"] == "text_input" and subk == "value":
                self.modal["value"] = new_val
            elif self.modal["kind"] == "skin_picker" and subk == "skin_query":
                self.modal["browse_query"] = new_val
            elif self.modal["kind"] == "profile_form" and subk in self.modal["fields"]:
                self.modal["fields"][subk] = new_val

    def _handle_keydown(self, event) -> None:
        pg = self.pg
        mods = pg.key.get_mods()
        ctrl = bool(mods & (pg.KMOD_CTRL | pg.KMOD_META))

        # Global Ctrl+K Command Palette toggle
        if ctrl and event.key == pg.K_k:
            if self.modal and self.modal.get("kind") == "palette":
                self._close_modal()
            else:
                self._open_command_palette()
            return

        if event.key == pg.K_ESCAPE:
            if self.modal is not None:
                self._close_modal()
            else:
                self.focused_input = None
            return

        # Command Palette navigation while typing
        if self.modal and self.modal.get("kind") == "palette":
            if event.key == pg.K_DOWN:
                items = self._palette_filtered()
                if items:
                    self.modal["idx"] = (self.modal["idx"] + 1) % len(items)
                return
            if event.key == pg.K_UP:
                items = self._palette_filtered()
                if items:
                    self.modal["idx"] = (self.modal["idx"] - 1) % len(items)
                return
            if event.key in (pg.K_RETURN, pg.K_KP_ENTER):
                self._execute_palette_selection()
                return

        if event.key in (pg.K_RETURN, pg.K_KP_ENTER):
            if self.modal:
                if self.modal["kind"] == "text_input":
                    self._submit_text_modal()
                elif self.modal["kind"] == "profile_form":
                    self._save_profile_modal()
                elif self.modal["kind"] == "eula_prompt":
                    self._accept_eula_modal()
                elif self.modal["kind"] == "help":
                    self._close_modal()
                elif self.modal["kind"] == "skin_picker" and self.modal.get("mode") == "browse":
                    self.modal["browse_page"] = 1
                    self._pg_skin_browse_search()
                return
            if self.focused_input == "search_query":
                self.search_page = 1
                self._run_search()
                return
            if self.focused_input == "modpack_input":
                self._inspect_modpack()
                return
            if self.focused_input == "console_input":
                self._send_console_input()
                return
            if self.focused_input == "skin_browse_query":
                self.skin_browse_page = 1
                self._pg_skin_browse_search()
                return
            if self.focused_input == "skin_ed_hex":
                self._skin_ed_apply_hex()
                return

        # INSERT MODE: Text editing in focused inputs
        if self.focused_input:
            # Console command history with Up/Down
            if self.focused_input == "console_input" and self.console_history:
                if event.key == pg.K_UP:
                    if self.console_hist_idx < 0:
                        self.console_hist_idx = len(self.console_history) - 1
                    else:
                        self.console_hist_idx = max(0, self.console_hist_idx - 1)
                    self.console_input = self.console_history[self.console_hist_idx]
                    return
                if event.key == pg.K_DOWN:
                    if self.console_hist_idx >= 0:
                        self.console_hist_idx += 1
                        if self.console_hist_idx >= len(self.console_history):
                            self.console_hist_idx = -1
                            self.console_input = ""
                        else:
                            self.console_input = self.console_history[self.console_hist_idx]
                    return

            if event.key == pg.K_TAB and self.modal and self.modal["kind"] == "profile_form":
                order = ("modal:name", "modal:mc_version", "modal:max_mem", "modal:dir", "modal:custom_path")
                if self.focused_input in order:
                    self.focused_input = order[(order.index(self.focused_input) + 1) % len(order)]
                return

            if ctrl and event.key == pg.K_v:
                clip = _get_clipboard_text(pg).replace("\r", "").replace("\n", "")
                if clip:
                    self._set_focused_value(self._get_focused_value() + clip)
                return
            if ctrl and event.key == pg.K_c:
                _set_clipboard_text(self._get_focused_value(), pg)
                return
            if ctrl and event.key == pg.K_a:
                self._set_focused_value("")
                return
            if event.key == pg.K_BACKSPACE:
                cur = self._get_focused_value()
                if ctrl:
                    # Delete last word like a terminal
                    self._set_focused_value(re.sub(r"\S+\s*$", "", cur))
                elif cur:
                    self._set_focused_value(cur[:-1])
                return
            if event.unicode and event.unicode.isprintable():
                self._set_focused_value(self._get_focused_value() + event.unicode)
            return

        # NORMAL MODE (no text input focused): Dev / TUI Keyboard Navigation!
        if self.modal is not None:
            if self.modal.get("kind") == "project_info":
                if event.unicode in ("1", "2", "3"):
                    self._set_info_subtab(int(event.unicode) - 1)
                elif event.key in (pg.K_DOWN, pg.K_j):
                    if self.modal["sub_tab"] == 1:
                        vs = self.modal["info"].get("recent_versions") or []
                        if vs:
                            self.modal["ver_idx"] = (self.modal["ver_idx"] + 1) % len(vs)
                    else:
                        self.modal["scroll"] += 2
                elif event.key in (pg.K_UP, pg.K_k):
                    if self.modal["sub_tab"] == 1:
                        vs = self.modal["info"].get("recent_versions") or []
                        if vs:
                            self.modal["ver_idx"] = (self.modal["ver_idx"] - 1) % len(vs)
                    else:
                        self.modal["scroll"] = max(0, self.modal["scroll"] - 2)
            return

        if ctrl and self.tab == 5 and self.skins_subtab == "editor":
            if event.key == pg.K_z:
                self._skin_ed_undo_action()
                return
            if event.key == pg.K_y:
                self._skin_ed_redo_action()
                return

        ch = event.unicode or ""
        if ch in ("1", "2", "3", "4", "5", "6"):
            self._switch_tab(int(ch) - 1)
            return
        if ch == ":":
            self._open_command_palette()
            return
        if ch == "?":
            self._open_help_modal()
            return
        if ch == "`" or event.key == pg.K_BACKQUOTE:
            self._toggle_console_drawer()
            return
        if ch == "/":
            self._focus_search_tab()
            return
        if ch == "n":
            self._open_profile_modal(edit=False)
            return
        if ch == "e" and self.tab == 0:
            self._open_profile_modal(edit=True)
            return

        # Tab-specific Vim/Arrow navigation
        if self.tab == 0 and self.profile_names:
            if event.key in (pg.K_DOWN, pg.K_RIGHT, pg.K_j):
                self._select_profile((self.profile_idx + 1) % len(self.profile_names))
            elif event.key in (pg.K_UP, pg.K_LEFT, pg.K_k):
                self._select_profile((self.profile_idx - 1) % len(self.profile_names))
            elif event.key in (pg.K_RETURN, pg.K_KP_ENTER) and not self.runner.busy:
                self._launch_active_profile()
        elif self.tab == 1 and self.search_results:
            if event.key in (pg.K_DOWN, pg.K_j):
                self.search_idx = (self.search_idx + 1) % len(self.search_results)
            elif event.key in (pg.K_UP, pg.K_k):
                self.search_idx = (self.search_idx - 1) % len(self.search_results)
            elif ch == "i" and not self.runner.busy:
                self._open_project_info(self.search_results[self.search_idx])
            elif event.key in (pg.K_RETURN, pg.K_KP_ENTER) and not self.runner.busy:
                it = self.search_results[self.search_idx]
                self._install_spec(it["install_spec"], it.get("content_type") or self.search_type)
        elif self.tab == 2 and self.installed_items:
            if event.key in (pg.K_DOWN, pg.K_j):
                self.installed_idx = (self.installed_idx + 1) % len(self.installed_items)
            elif event.key in (pg.K_UP, pg.K_k):
                self.installed_idx = (self.installed_idx - 1) % len(self.installed_items)

    # ---- Main pygame loop ----

    def run(self) -> int:
        pg = self.pg
        pg.init()
        pg.font.init()
        try:
            screen = pg.display.set_mode((self.width, self.height), pg.RESIZABLE)
            pg.display.set_caption(f"Minecraft Launcher v{LAUNCHER_VERSION}")
            try:
                pg.scrap.init()
            except Exception:
                pass
            pg.key.set_repeat(320, 32)
            self._init_fonts()
            clock = pg.time.Clock()

            while self.running:
                while True:
                    try:
                        ln = self.runner.log_queue.get_nowait()
                        self.log_lines.append(ln)
                        if len(self.log_lines) > 600:
                            self.log_lines = self.log_lines[-600:]
                    except queue.Empty:
                        break
                while True:
                    try:
                        cb, res, err = self.runner.event_queue.get_nowait()
                        cb(res, err)
                    except queue.Empty:
                        break

                self._mouse_pos = pg.mouse.get_pos()

                for event in pg.event.get():
                    if event.type == pg.QUIT:
                        self.running = False
                    elif event.type == pg.VIDEORESIZE:
                        self.width = max(920, event.w)
                        self.height = max(600, event.h)
                        screen = pg.display.set_mode((self.width, self.height), pg.RESIZABLE)
                    elif event.type == pg.KEYDOWN:
                        self._handle_keydown(event)
                    elif hasattr(pg, "MOUSEWHEEL") and event.type == pg.MOUSEWHEEL:
                        for z_rect, z_cb in reversed(self._scroll_zones):
                            if z_rect.collidepoint(self._mouse_pos):
                                z_cb(event.y)
                                break
                    elif event.type == pg.MOUSEMOTION:
                        if self._active_drag is not None:
                            self._apply_panel_drag(event.pos)
                        elif self._skin_painting and self.modal is None and self.tab == 5 and self.skins_subtab == "editor":
                            self._skin_ed_paint_at(event.pos, button=1, is_press=False)
                    elif event.type == pg.MOUSEBUTTONUP:
                        if event.button == 1:
                            self._active_drag = None
                            self._skin_painting = False
                    elif event.type == pg.MOUSEBUTTONDOWN:
                        if event.button == 3 and self.modal is None and self.tab == 5 and self.skins_subtab == "editor":
                            if self._skin_ed_paint_at(event.pos, button=3, is_press=True):
                                continue
                        if event.button == 1:
                            if self.modal is None and self.tab == 5 and self.skins_subtab == "editor":
                                if self._skin_ed_paint_at(event.pos, button=1, is_press=True):
                                    self._skin_painting = True
                                    self.focused_input = None
                                    continue
                            started_drag = False
                            if self.modal is None:
                                for s_name, s_orient, s_rect in self._splitters:
                                    if s_rect.collidepoint(event.pos):
                                        self._active_drag = {
                                            "name": s_name,
                                            "orient": s_orient,
                                            "start_pos": event.pos,
                                            "start_val": self._get_panel_size(s_name),
                                        }
                                        started_drag = True
                                        break
                            if started_drag:
                                continue
                            clicked_any = False
                            for rect, cb in reversed(self._hitboxes):
                                if rect.collidepoint(event.pos):
                                    cb()
                                    clicked_any = True
                                    break
                            if not clicked_any:
                                self.focused_input = None
                        elif event.button in (4, 5):
                            delta = 1 if event.button == 4 else -1
                            for z_rect, z_cb in reversed(self._scroll_zones):
                                if z_rect.collidepoint(event.pos):
                                    z_cb(delta)
                                    break

                self._render(screen)
                self._update_cursor()
                pg.display.flip()
                clock.tick(30)
            return 0
        finally:
            self.runner.shutdown_server_on_exit()
            self.icon_mgr.shutdown()
            try:
                pg.quit()
            except Exception:
                pass


# ---- Zero-Dependency Stdlib Fallback GUI: tkinter ----

class LauncherTkGUI:
    """
    Zero-dependency fallback desktop GUI using Python's built-in `tkinter` + `ttk`.
    Automatically used when `pygame` is not installed (or when `--no-pygame` is passed).
    """

    def __init__(
        self,
        meta_dir: Path,
        mods_cache_dir: Path,
        cf_api_key: str | None = None,
        width: int = 1080,
        height: int = 720,
    ) -> None:
        import tkinter as tk
        from tkinter import ttk, messagebox, simpledialog, filedialog

        self.tk = tk
        self.ttk = ttk
        self.messagebox = messagebox
        self.simpledialog = simpledialog
        self.filedialog = filedialog

        self.meta_dir = meta_dir
        self.mods_cache_dir = mods_cache_dir
        self.cf_api_key = cf_api_key
        self.runner = _GUIBackgroundRunner()

        self.profiles: dict[str, dict] = load_saved_profiles(meta_dir)
        self.active_profile_name: str | None = sorted(self.profiles.keys())[0] if self.profiles else None
        self.search_results: list[dict] = []
        self.search_page = 1
        self.modpack_source: str | None = None
        self.modpack_info: dict | None = None
        self.console_history: list[str] = []
        self.console_hist_idx = -1
        self._console_expanded = False
        self._saved_sash_pos: int | None = None
        self.icon_mgr = _IconCacheManager(meta_dir)
        self._last_icon_rev = -1
        self._tk_icon_refs: list = []

        try:
            self.root = tk.Tk()
        except Exception as exc:
            raise RuntimeError(
                f"Cannot open graphical display ({exc}). Use `fabric.py tui` or `fabric.py wizard`."
            ) from exc

        self.root.title(f"Minecraft Launcher v{LAUNCHER_VERSION} [tkinter fallback]")
        self.root.geometry(f"{width}x{height}")
        self.root.minsize(820, 560)
        self.show_real_icons_var = tk.BooleanVar(value=True)
        try:
            style = ttk.Style(self.root)
            style.configure("Treeview", rowheight=30)
        except Exception:
            pass

        self._build_ui()
        self._refresh_profiles_tree()
        self._refresh_installed_tree()
        self._refresh_diag_box()
        self.root.after(100, self._poll_worker)

    def _active_profile(self) -> dict | None:
        if self.active_profile_name and self.active_profile_name in self.profiles:
            return self.profiles[self.active_profile_name]
        return None

    def _active_instance_dir(self) -> Path:
        prof = self._active_profile()
        return resolve_path(prof["dir"]) if (prof and prof.get("dir")) else self.meta_dir

    def _set_status(self, text: str) -> None:
        self.status_var.set(text)

    def _append_log(self, line: str) -> None:
        self.log_text.configure(state="normal")
        self.log_text.insert("end", line + "\n")
        self.log_text.see("end")
        self.log_text.configure(state="disabled")

    def _poll_worker(self) -> None:
        while True:
            try:
                ln = self.runner.log_queue.get_nowait()
                self._append_log(ln)
            except queue.Empty:
                break
        while True:
            try:
                cb, res, err = self.runner.event_queue.get_nowait()
                cb(res, err)
            except queue.Empty:
                break
        if hasattr(self, "launch_btn") and hasattr(self, "stop_btn"):
            self.launch_btn.configure(
                state="disabled" if (self.runner.busy or self._active_profile() is None) else "normal"
            )
            can_stop = self.runner.has_active_process or self.runner.busy
            stop_txt = (
                "Force Kill"
                if (self.runner.stop_requested and self.runner.has_active_process)
                else "Stop"
            )
            self.stop_btn.configure(
                state="normal" if can_stop else "disabled",
                text=stop_txt,
            )
        if hasattr(self, "console_entry") and hasattr(self, "console_send_btn"):
            srv_live = self.runner.active_is_server
            desired_state = "normal" if srv_live else "disabled"
            if str(self.console_entry.cget("state")) != desired_state:
                self.console_entry.configure(state=desired_state)
                self.console_send_btn.configure(state=desired_state)
            if hasattr(self, "log_frame"):
                pid = self.runner.active_pid
                title = (
                    f"Activity Log & Server Console (PID {pid} — stdin live)"
                    if (srv_live and pid)
                    else (f"Activity Log (Client PID {pid})" if pid else "Activity Log & Server Console")
                )
                if self.log_frame.cget("text") != title:
                    self.log_frame.configure(text=title)
        if self.show_real_icons_var.get() and self.icon_mgr.revision != self._last_icon_rev:
            self._last_icon_rev = self.icon_mgr.revision
            self._apply_tk_search_icons()
        self.root.after(100, self._poll_worker)

    def _on_toggle_real_icons_tk(self) -> None:
        """Toggles real project/profile icons on or off in the tkinter GUI."""
        enabled = bool(self.show_real_icons_var.get())
        self.srch_tree.configure(show="tree headings" if enabled else "headings")
        self.prof_tree.configure(show="tree headings" if enabled else "headings")
        if enabled:
            self._apply_tk_profile_icons()
            self._apply_tk_search_icons()
        else:
            for iid in self.srch_tree.get_children():
                self.srch_tree.item(iid, image="")
            for iid in self.prof_tree.get_children():
                self.prof_tree.item(iid, image="")
        self._set_status(f"Real icons: {'ON' if enabled else 'OFF'}")

    def _apply_tk_profile_icons(self) -> None:
        if not self.show_real_icons_var.get():
            return
        for name in self.prof_tree.get_children():
            prof = self.profiles.get(name)
            local_icon = self.icon_mgr.find_local_profile_icon(prof)
            if local_icon:
                img = self.icon_mgr.get_tk_image(self.tk, local_icon, size=24)
                if img is not None:
                    self._tk_icon_refs.append(img)
                    self.prof_tree.item(name, image=img)

    def _apply_tk_search_icons(self) -> None:
        if not self.show_real_icons_var.get() or not self.search_results:
            return
        for idx, it in enumerate(self.search_results):
            iid = str(idx)
            if not self.srch_tree.exists(iid):
                continue
            url = it.get("icon_url") or ""
            if not url:
                continue
            img = self.icon_mgr.get_tk_image(self.tk, url, size=24)
            if img is not None:
                self._tk_icon_refs.append(img)
                self.srch_tree.item(iid, image=img)

    def _send_console_input(self, _ev=None) -> None:
        """Sends the command in the tkinter console input box to the running server's stdin."""
        cmd = self.console_var.get().strip()
        if not cmd:
            return
        if self.runner.send_stdin(cmd):
            self.console_history.append(cmd)
            self.console_hist_idx = -1
            self.console_var.set("")
            self._set_status(f"Sent server command: {cmd}")
        else:
            self._set_status("No running server console to receive input.")

    def _console_history_up(self, _ev=None) -> str:
        """Cycles backward through previously sent server commands."""
        if not self.console_history:
            return "break"
        if self.console_hist_idx < 0:
            self.console_hist_idx = len(self.console_history) - 1
        else:
            self.console_hist_idx = max(0, self.console_hist_idx - 1)
        self.console_var.set(self.console_history[self.console_hist_idx])
        self.console_entry.icursor("end")
        return "break"

    def _console_history_down(self, _ev=None) -> str:
        """Cycles forward through previously sent server commands."""
        if not self.console_history or self.console_hist_idx < 0:
            return "break"
        self.console_hist_idx += 1
        if self.console_hist_idx >= len(self.console_history):
            self.console_hist_idx = -1
            self.console_var.set("")
        else:
            self.console_var.set(self.console_history[self.console_hist_idx])
            self.console_entry.icursor("end")
        return "break"

    def _clear_log(self) -> None:
        """Clears the tkinter Activity Log output box."""
        self.log_text.configure(state="normal")
        self.log_text.delete("1.0", "end")
        self.log_text.configure(state="disabled")

    def _toggle_console_expand(self) -> None:
        """Toggles the resizable console pane between expanded (~78% height) and normal."""
        try:
            total_h = self.paned.winfo_height()
            if total_h <= 120:
                return
            if not self._console_expanded:
                self._saved_sash_pos = self.paned.sashpos(0)
                self.paned.sashpos(0, max(80, int(total_h * 0.22)))
                self._console_expanded = True
                self.console_expand_btn.configure(text="Restore")
            else:
                target = (
                    self._saved_sash_pos
                    if self._saved_sash_pos is not None
                    else int(total_h * 0.68)
                )
                target = max(100, min(total_h - 120, target))
                self.paned.sashpos(0, target)
                self._console_expanded = False
                self.console_expand_btn.configure(text="Expand")
        except Exception:
            pass

    def _build_ui(self) -> None:
        tk, ttk = self.tk, self.ttk

        # Top bar
        top = ttk.Frame(self.root, padding=8)
        top.pack(fill="x")
        self.active_lbl_var = tk.StringVar(value="Active: (none)")
        ttk.Label(top, textvariable=self.active_lbl_var, font=("", 11, "bold")).pack(side="left")
        self.launch_btn = ttk.Button(top, text="Launch Active", command=self._launch_active)
        self.launch_btn.pack(side="right", padx=(4, 0))
        self.stop_btn = ttk.Button(top, text="Stop", command=self._stop_active, state="disabled")
        self.stop_btn.pack(side="right", padx=(4, 0))
        ttk.Checkbutton(
            top,
            text="Real Icons",
            variable=self.show_real_icons_var,
            command=self._on_toggle_real_icons_tk,
        ).pack(side="right", padx=(0, 10))

        # Status bar (packed at bottom first so it stays visible at any split ratio)
        self.status_var = tk.StringVar(value=f"Minecraft Launcher GUI v{LAUNCHER_VERSION} [tkinter] ready.")
        ttk.Label(self.root, textvariable=self.status_var, relief="sunken", anchor="w", padding=4).pack(
            side="bottom", fill="x"
        )

        # Resizable vertical split between Main Tabs and Activity Log / Server Console
        self.paned = ttk.PanedWindow(self.root, orient="vertical")
        self.paned.pack(fill="both", expand=True, padx=8, pady=(0, 4))

        # Main Notebook (top pane)
        self.notebook = ttk.Notebook(self.paned)
        self.paned.add(self.notebook, weight=3)

        self._build_profiles_tab()
        self._build_search_tab()
        self._build_installed_tab()
        self._build_modpacks_tab()
        self._build_account_tab()
        self._build_skins_tab()

        # Resizable Activity Log + Interactive Server Console (bottom pane)
        self.log_frame = ttk.LabelFrame(self.paned, text="Activity Log & Server Console", padding=4)
        self.paned.add(self.log_frame, weight=1)

        log_box = ttk.Frame(self.log_frame)
        log_box.pack(fill="both", expand=True)
        log_scroll = ttk.Scrollbar(log_box, orient="vertical")
        self.log_text = tk.Text(
            log_box,
            height=8,
            bg="#11141b",
            fg="#dce4f0",
            state="disabled",
            wrap="word",
            yscrollcommand=log_scroll.set,
        )
        log_scroll.configure(command=self.log_text.yview)
        self.log_text.pack(side="left", fill="both", expand=True)
        log_scroll.pack(side="right", fill="y")

        cmd_bar = ttk.Frame(self.log_frame)
        cmd_bar.pack(fill="x", pady=(4, 0))
        ttk.Label(cmd_bar, text="mc>", font=("Consolas", 10, "bold")).pack(side="left", padx=(2, 6))
        self.console_var = tk.StringVar()
        self.console_entry = ttk.Entry(cmd_bar, textvariable=self.console_var, state="disabled")
        self.console_entry.pack(side="left", fill="x", expand=True, padx=(0, 6))
        self.console_entry.bind("<Return>", self._send_console_input)
        self.console_entry.bind("<Up>", self._console_history_up)
        self.console_entry.bind("<Down>", self._console_history_down)
        self.console_send_btn = ttk.Button(
            cmd_bar, text="Send", command=self._send_console_input, state="disabled"
        )
        self.console_send_btn.pack(side="left", padx=(0, 4))
        self.console_expand_btn = ttk.Button(
            cmd_bar, text="Expand", command=self._toggle_console_expand
        )
        self.console_expand_btn.pack(side="left", padx=(0, 4))
        ttk.Button(cmd_bar, text="Clear Log", command=self._clear_log).pack(side="left")

    def _build_profiles_tab(self) -> None:
        ttk = self.ttk
        tab = ttk.Frame(self.notebook, padding=8)
        self.notebook.add(tab, text="1. Profiles")

        bar = ttk.Frame(tab)
        bar.pack(fill="x", pady=(0, 6))
        ttk.Button(bar, text="+ New Profile", command=lambda: self._profile_dialog(False)).pack(side="left", padx=2)
        ttk.Button(bar, text="Edit", command=lambda: self._profile_dialog(True)).pack(side="left", padx=2)
        ttk.Button(bar, text="Delete", command=self._delete_profile).pack(side="left", padx=2)
        ttk.Button(bar, text="Toggle PortFwd", command=self._toggle_pf).pack(side="left", padx=6)
        ttk.Button(bar, text="Cycle Tunnel", command=self._cycle_tun).pack(side="left", padx=2)
        ttk.Button(bar, text="Toggle EULA", command=self._toggle_eula).pack(side="left", padx=2)
        ttk.Button(bar, text="Set Offline", command=self._set_offline).pack(side="left", padx=2)

        cols = ("name", "side", "loader", "mc", "ram", "dir")
        self.prof_tree = ttk.Treeview(tab, columns=cols, show="tree headings")
        self.prof_tree.heading("#0", text="")
        self.prof_tree.column("#0", width=40, minwidth=36, stretch=False, anchor="center")
        for c, txt, w in (
            ("name", "Name", 150),
            ("side", "Side", 70),
            ("loader", "Loader", 95),
            ("mc", "MC Ver", 85),
            ("ram", "RAM", 100),
            ("dir", "Directory", 380),
        ):
            self.prof_tree.heading(c, text=txt)
            self.prof_tree.column(c, width=w)
        self.prof_tree.pack(fill="both", expand=True)
        self.prof_tree.bind("<<TreeviewSelect>>", self._on_profile_select)
        self.prof_tree.bind("<Double-1>", lambda _e: self._launch_active())

    def _build_search_tab(self) -> None:
        tk, ttk = self.tk, self.ttk
        tab = ttk.Frame(self.notebook, padding=8)
        self.notebook.add(tab, text="2. Search")

        r1 = ttk.Frame(tab)
        r1.pack(fill="x", pady=(0, 4))
        self.q_var = tk.StringVar()
        ent = ttk.Entry(r1, textvariable=self.q_var)
        ent.pack(side="left", fill="x", expand=True, padx=(0, 6))
        ent.bind("<Return>", lambda _e: self._run_search())
        ttk.Button(r1, text="Search", command=self._run_search).pack(side="left")

        r2 = ttk.Frame(tab)
        r2.pack(fill="x", pady=(0, 6))
        self.st_type = tk.StringVar(value="auto")
        self.st_src = tk.StringVar(value="auto")
        self.st_sort = tk.StringVar(value="downloads")
        self.st_mc = tk.StringVar(value=DEFAULT_MC_VERSION)
        self.st_ld = tk.StringVar(value=DEFAULT_CLIENT_LOADER)
        for lbl, var, vals, w in (
            ("Type:", self.st_type, CONTENT_TYPES, 11),
            ("Src:", self.st_src, SEARCH_SOURCES, 10),
            ("Sort:", self.st_sort, SEARCH_SORT_OPTIONS, 10),
        ):
            ttk.Label(r2, text=lbl).pack(side="left")
            ttk.Combobox(r2, textvariable=var, values=vals, width=w, state="readonly").pack(side="left", padx=(2, 8))
        ttk.Label(r2, text="MC:").pack(side="left")
        ttk.Entry(r2, textvariable=self.st_mc, width=9).pack(side="left", padx=(2, 8))
        ttk.Label(r2, text="Loader:").pack(side="left")
        ttk.Entry(r2, textvariable=self.st_ld, width=10).pack(side="left", padx=(2, 8))
        ttk.Button(r2, text="Info", command=self._inspect_selected_search).pack(side="right", padx=2)
        ttk.Button(r2, text="Install Selected", command=self._install_selected_search).pack(side="right", padx=2)

        cols = ("src", "type", "title", "author", "dl", "updated")
        self.srch_tree = ttk.Treeview(tab, columns=cols, show="tree headings")
        self.srch_tree.heading("#0", text="")
        self.srch_tree.column("#0", width=40, minwidth=36, stretch=False, anchor="center")
        for c, txt, w in (
            ("src", "Source", 85),
            ("type", "Type", 95),
            ("title", "Title", 320),
            ("author", "Author", 150),
            ("dl", "DL / Stars", 85),
            ("updated", "Updated", 95),
        ):
            self.srch_tree.heading(c, text=txt)
            self.srch_tree.column(c, width=w)
        self.srch_tree.pack(fill="both", expand=True)

    def _build_installed_tab(self) -> None:
        ttk = self.ttk
        tab = ttk.Frame(self.notebook, padding=8)
        self.notebook.add(tab, text="3. Installed")

        bar = ttk.Frame(tab)
        bar.pack(fill="x", pady=(0, 6))
        ttk.Button(bar, text="+ Install Spec", command=self._prompt_install_spec).pack(side="left", padx=2)
        ttk.Button(bar, text="Uninstall Selected", command=self._uninstall_selected).pack(side="left", padx=2)
        ttk.Button(bar, text="Refresh", command=self._refresh_installed_tree).pack(side="left", padx=2)

        cols = ("type", "title", "key", "ver", "files")
        self.inst_tree = ttk.Treeview(tab, columns=cols, show="headings")
        for c, txt, w in (
            ("type", "Type", 95),
            ("title", "Title", 220),
            ("key", "Source:ID", 190),
            ("ver", "Version", 130),
            ("files", "Files", 260),
        ):
            self.inst_tree.heading(c, text=txt)
            self.inst_tree.column(c, width=w)
        self.inst_tree.pack(fill="both", expand=True)

    def _build_modpacks_tab(self) -> None:
        tk, ttk = self.tk, self.ttk
        tab = ttk.Frame(self.notebook, padding=8)
        self.notebook.add(tab, text="4. Modpacks")

        bar = ttk.Frame(tab)
        bar.pack(fill="x", pady=(0, 6))
        self.mp_var = tk.StringVar()
        ttk.Entry(bar, textvariable=self.mp_var).pack(side="left", fill="x", expand=True, padx=(0, 6))
        ttk.Button(bar, text="Browse...", command=self._browse_mp).pack(side="left", padx=2)
        ttk.Button(bar, text="Inspect", command=self._inspect_mp).pack(side="left", padx=2)

        self.mp_text = tk.Text(tab, height=10, state="disabled", wrap="word")
        self.mp_text.pack(fill="both", expand=True, pady=(0, 6))

        acts = ttk.Frame(tab)
        acts.pack(fill="x")
        ttk.Button(acts, text="Install into Active Profile", command=lambda: self._install_mp(False)).pack(side="left", padx=2)
        ttk.Button(acts, text="Create New Profile & Install", command=lambda: self._install_mp(True)).pack(side="left", padx=4)

    def _build_account_tab(self) -> None:
        tk, ttk = self.tk, self.ttk
        tab = ttk.Frame(self.notebook, padding=8)
        self.notebook.add(tab, text="5. Account & Tools")

        bar = ttk.Frame(tab)
        bar.pack(fill="x", pady=(0, 6))
        ttk.Button(bar, text="Sign In (Microsoft)", command=lambda: self._tk_auth(False)).pack(side="left", padx=2)
        ttk.Button(bar, text="Force Re-Auth", command=lambda: self._tk_auth(True)).pack(side="left", padx=2)
        ttk.Button(bar, text="Logout", command=self._tk_logout).pack(side="left", padx=2)
        ttk.Button(bar, text="Clear Mods Cache", command=self._tk_clear_cache).pack(side="left", padx=8)
        ttk.Button(bar, text="Refresh", command=self._refresh_diag_box).pack(side="left", padx=2)

        self.diag_text = tk.Text(tab, height=12, state="disabled", wrap="word")
        self.diag_text.pack(fill="both", expand=True)

    # ---- Tkinter callbacks ----

    def _refresh_profiles_tree(self) -> None:
        self.profiles = load_saved_profiles(self.meta_dir)
        for item in self.prof_tree.get_children():
            self.prof_tree.delete(item)
        for name in sorted(self.profiles.keys()):
            p = self.profiles[name]
            side = "server" if p.get("server") else "client"
            ram = f"{p.get('min_mem', MIN_MEMORY)}-{p.get('max_mem', MAX_MEMORY)}"
            self.prof_tree.insert("", "end", iid=name, values=(name, side, p.get("loader", "?"), p.get("mc_version", "?"), ram, p.get("dir", "")))
        self._apply_tk_profile_icons()
        if self.active_profile_name in self.profiles:
            self.prof_tree.selection_set(self.active_profile_name)
        elif self.profiles:
            self.active_profile_name = sorted(self.profiles.keys())[0]
            self.prof_tree.selection_set(self.active_profile_name)
        else:
            self.active_profile_name = None
        self._update_active_header()

    def _update_active_header(self) -> None:
        p = self._active_profile()
        if p and self.active_profile_name:
            self.active_lbl_var.set(
                f"Active: {self.active_profile_name} ({'server' if p.get('server') else 'client'} | {p.get('loader')}/{p.get('mc_version')})"
            )
            self.st_mc.set(p.get("mc_version") or DEFAULT_MC_VERSION)
            self.st_ld.set(p.get("loader") or DEFAULT_CLIENT_LOADER)
        else:
            self.active_lbl_var.set("Active: (none)")

    def _on_profile_select(self, _ev=None) -> None:
        sel = self.prof_tree.selection()
        if sel:
            self.active_profile_name = sel[0]
            self._update_active_header()
            self._refresh_installed_tree()

    def _profile_dialog(self, edit: bool) -> None:
        tk, ttk = self.tk, self.ttk
        existing = self._active_profile() if edit else None
        if edit and not existing:
            return
        dlg = tk.Toplevel(self.root)
        dlg.title("Edit Profile" if edit else "New Profile")
        dlg.transient(self.root)
        dlg.grab_set()

        v_name = tk.StringVar(value=(self.active_profile_name or "") if edit else "")
        v_side = tk.StringVar(value="server" if (existing and existing.get("server")) else "client")
        v_ld = tk.StringVar(value=(existing.get("loader") if existing else None) or DEFAULT_CLIENT_LOADER)
        v_mc = tk.StringVar(value=(existing.get("mc_version") if existing else None) or DEFAULT_MC_VERSION)
        v_dir = tk.StringVar(value=(existing.get("dir") if existing else None) or str((Path.cwd() / "instances" / "my-profile").resolve()))
        v_mem = tk.StringVar(value=(existing.get("max_mem") if existing else None) or MAX_MEMORY)
        v_custom = tk.StringVar(value=(existing.get("custom_path") or "") if existing else "")

        frm = ttk.Frame(dlg, padding=12)
        frm.pack(fill="both", expand=True)
        ld_combo = None

        def _sync_loaders(*_a) -> None:
            if ld_combo is not None:
                vals = SERVER_LOADERS if v_side.get() == "server" else CLIENT_LOADERS
                ld_combo.configure(values=vals)
                if v_ld.get() not in vals:
                    v_ld.set(vals[0])

        rows = [
            ("Name:", ttk.Entry(frm, textvariable=v_name, width=38)),
            ("Side:", ttk.Combobox(frm, textvariable=v_side, values=("client", "server"), state="readonly", width=35)),
            ("Loader:", ttk.Combobox(frm, textvariable=v_ld, values=CLIENT_LOADERS, state="readonly", width=35)),
            ("MC Version:", ttk.Entry(frm, textvariable=v_mc, width=38)),
            ("Directory:", ttk.Entry(frm, textvariable=v_dir, width=38)),
            ("Max RAM:", ttk.Entry(frm, textvariable=v_mem, width=38)),
            ("Custom Path:", ttk.Entry(frm, textvariable=v_custom, width=38)),
        ]
        ld_combo = rows[2][1]
        v_side.trace_add("write", _sync_loaders)
        _sync_loaders()

        for r_idx, (lbl, widget) in enumerate(rows):
            ttk.Label(frm, text=lbl).grid(row=r_idx, column=0, sticky="w", pady=3, padx=(0, 8))
            widget.grid(row=r_idx, column=1, sticky="ew", pady=3)

        def _save() -> None:
            nm = v_name.get().strip()
            if not nm:
                self.messagebox.showerror("Error", "Profile name is required.", parent=dlg)
                return
            rec = dict(existing or {})
            if edit and self.active_profile_name and self.active_profile_name != nm:
                self.profiles.pop(self.active_profile_name, None)
            rec.update({
                "name": nm,
                "server": v_side.get() == "server",
                "loader": v_ld.get(),
                "mc_version": v_mc.get().strip() or DEFAULT_MC_VERSION,
                "dir": str(resolve_path(v_dir.get() or str(Path.cwd() / "instances" / sanitize_filename(nm)))),
                "min_mem": rec.get("min_mem") or MIN_MEMORY,
                "max_mem": v_mem.get().strip() or MAX_MEMORY,
                "custom_path": strip_quotes(v_custom.get()) or None,
            })
            self.profiles[nm] = rec
            save_saved_profiles(self.meta_dir, self.profiles)
            self.active_profile_name = nm
            self._refresh_profiles_tree()
            dlg.destroy()

        btns = ttk.Frame(frm)
        btns.grid(row=len(rows), column=0, columnspan=2, sticky="e", pady=(10, 0))
        ttk.Button(btns, text="Cancel", command=dlg.destroy).pack(side="left", padx=4)
        ttk.Button(btns, text="Save", command=_save).pack(side="left")

    def _delete_profile(self) -> None:
        if not self.active_profile_name:
            return
        if self.messagebox.askyesno("Delete Profile", f"Remove saved profile '{self.active_profile_name}'?"):
            self.profiles.pop(self.active_profile_name, None)
            save_saved_profiles(self.meta_dir, self.profiles)
            self._refresh_profiles_tree()

    def _toggle_pf(self) -> None:
        p = self._active_profile()
        if p and p.get("server"):
            p["port_forward"] = not bool(p.get("port_forward"))
            save_saved_profiles(self.meta_dir, self.profiles)
            self._set_status(f"Port forwarding: {'ON' if p['port_forward'] else 'OFF'}")

    def _toggle_eula(self) -> None:
        p = self._active_profile()
        if p and p.get("server"):
            p["accept_eula"] = not bool(p.get("accept_eula"))
            save_saved_profiles(self.meta_dir, self.profiles)
            self._set_status(f"Auto-accept EULA: {'ON' if p['accept_eula'] else 'OFF'}")

    def _cycle_tun(self) -> None:
        p = self._active_profile()
        if p and p.get("server"):
            opts = (None,) + TUNNEL_PROVIDERS
            cur = p.get("tunnel")
            p["tunnel"] = opts[(opts.index(cur) + 1) % len(opts)] if cur in opts else opts[1]
            save_saved_profiles(self.meta_dir, self.profiles)
            self._set_status(f"Tunnel provider: {p['tunnel'] or 'OFF'}")

    def _set_offline(self) -> None:
        p = self._active_profile()
        if p and not p.get("server"):
            val = self.simpledialog.askstring(
                "Offline Username",
                "Enter offline username (blank = Microsoft):",
                initialvalue=p.get("offline") or "",
            )
            if val is not None:
                p["offline"] = val.strip() or None
                save_saved_profiles(self.meta_dir, self.profiles)
                self._set_status(f"Offline mode: {p['offline'] or 'disabled (Microsoft)'}")

    def _stop_active(self) -> None:
        msg = self.runner.stop_active()
        self._set_status(msg)

    def _show_eula_dialog(self, pname: str, eula_dir: Path) -> None:
        tk, ttk = self.tk, self.ttk
        dlg = tk.Toplevel(self.root)
        dlg.title("Accept Minecraft Server EULA")
        dlg.transient(self.root)
        dlg.grab_set()
        dlg.resizable(False, False)

        frm = ttk.Frame(dlg, padding=14)
        frm.pack(fill="both", expand=True)
        ttk.Label(
            frm,
            text=f"To launch server '{pname}', you must agree to Mojang's Minecraft EULA:",
            wraplength=460,
        ).pack(anchor="w", pady=(0, 6))
        ttk.Label(
            frm,
            text="https://aka.ms/MinecraftEULA",
            foreground="#2563eb",
            font=("", 10, "bold"),
        ).pack(anchor="w", pady=(0, 8))
        ttk.Label(
            frm,
            text=f"Clicking 'Accept & Launch' writes eula=true to:\n{eula_dir / 'eula.txt'}",
            wraplength=460,
        ).pack(anchor="w", pady=(0, 12))

        btns = ttk.Frame(frm)
        btns.pack(fill="x")
        ttk.Button(
            btns,
            text="Open EULA in Browser",
            command=lambda: webbrowser.open("https://aka.ms/MinecraftEULA"),
        ).pack(side="left")

        def _accept() -> None:
            dlg.destroy()
            self._launch_active(eula_accepted_override=True)

        def _decline() -> None:
            dlg.destroy()
            self._set_status("Minecraft EULA declined. Server launch cancelled.")

        ttk.Button(btns, text="Accept & Launch", command=_accept).pack(side="right", padx=(6, 0))
        ttk.Button(btns, text="Decline", command=_decline).pack(side="right")

    def _launch_active(self, eula_accepted_override: bool = False) -> None:
        prof = self._active_profile()
        if not prof:
            self._set_status("Create or select a profile first.")
            return
        pname = self.active_profile_name or "profile"

        if prof.get("server") and not eula_accepted_override and not prof.get("accept_eula"):
            eula_dir = _resolve_server_eula_dir(prof)
            if not is_server_eula_accepted(eula_dir):
                self._show_eula_dialog(pname, eula_dir)
                return

        def _task():
            inst_dir = resolve_path(prof["dir"])
            if prof.get("server"):
                return build_and_launch_server(
                    meta_dir=self.meta_dir,
                    server_dir=inst_dir,
                    loader=prof.get("loader") or DEFAULT_SERVER_LOADER,
                    mc_version=prof.get("mc_version") or DEFAULT_MC_VERSION,
                    loader_version=prof.get("loader_version"),
                    arclight_loader=prof.get("arclight_loader"),
                    custom_path=prof.get("custom_path"),
                    java_path=prof.get("java_path"),
                    min_memory=prof.get("min_mem") or MIN_MEMORY,
                    max_memory=prof.get("max_mem") or MAX_MEMORY,
                    extra_jvm_args=[],
                    extra_server_args=[],
                    accept_eula=bool(prof.get("accept_eula") or eula_accepted_override),
                    server_port=prof.get("server_port"),
                    port_forward=bool(prof.get("port_forward")),
                    tunnel=prof.get("tunnel"),
                    process_callback=self.runner.register_process,
                    cancel_event=self.runner.cancel_event,
                    stream_output=True,
                )
            if prof.get("offline"):
                off = str(prof["offline"])
                auth = {
                    "username": off,
                    "uuid": uuid.uuid3(uuid.NAMESPACE_DNS, f"OfflinePlayer:{off}").hex,
                    "access_token": "0",
                    "user_type": "legacy",
                }
            else:
                auth = authenticate(self.meta_dir, client_id=DEFAULT_MS_CLIENT_ID)
            return build_and_launch_client(
                meta_dir=self.meta_dir,
                profile_dir=inst_dir,
                loader=prof.get("loader") or DEFAULT_CLIENT_LOADER,
                mc_version=prof.get("mc_version") or DEFAULT_MC_VERSION,
                loader_version=prof.get("loader_version"),
                custom_path=prof.get("custom_path"),
                custom_main_class=None,
                java_path=prof.get("java_path"),
                username=auth["username"],
                player_uuid=auth["uuid"],
                access_token=auth["access_token"],
                user_type=auth.get("user_type", "msa"),
                min_memory=prof.get("min_mem") or MIN_MEMORY,
                max_memory=prof.get("max_mem") or MAX_MEMORY,
                extra_jvm_args=[],
                extra_game_args=[],
                process_callback=self.runner.register_process,
                cancel_event=self.runner.cancel_event,
                stream_output=True,
            )

        if self.runner.start(
            f"Launch {pname}",
            _task,
            lambda c, e: self._set_status(f"Launch failed: {e}" if e else f"'{pname}' exited ({c})."),
        ):
            self._set_status(f"Launching '{pname}'...")

    def _run_search(self) -> None:
        prof = self._active_profile()
        is_srv = bool(prof.get("server")) if prof else False
        q, src, ct, sort_b = self.q_var.get(), self.st_src.get(), self.st_type.get(), self.st_sort.get()
        mc_v = self.st_mc.get().strip() or None
        ld = self.st_ld.get().strip().lower() or None

        def _task():
            return search_content(
                query=q,
                sources_spec=src,
                content_type=ct,
                mc_version=mc_v,
                loader=ld,
                sort_by=sort_b,
                limit=25,
                page=self.search_page,
                is_server=is_srv,
                cf_api_key=self.cf_api_key,
            )

        def _done(res, err) -> None:
            if err:
                self._set_status(f"Search error: {err}")
                return
            items, warns = res
            self.search_results = items
            for row in self.srch_tree.get_children():
                self.srch_tree.delete(row)
            for idx, it in enumerate(items):
                dl = f"*{format_compact_count(it['follows'])}" if it["source"] == "github" else format_compact_count(it["downloads"])
                self.srch_tree.insert("", "end", iid=str(idx), values=(it["source"], it["content_type"], it["title"], it["author"], dl, it["updated_str"]))
            self._tk_icon_refs.clear()
            self._apply_tk_profile_icons()
            self._apply_tk_search_icons()
            for w in warns:
                self._append_log(f"[WARN] {w}")
            self._set_status(f"Found {len(items)} result(s).")

        if self.runner.start("Search", _task, _done):
            self._set_status("Searching...")

    def _install_selected_search(self) -> None:
        sel = self.srch_tree.selection()
        if not sel:
            return
        it = self.search_results[int(sel[0])]
        self._tk_install_spec(it["install_spec"], it.get("content_type") or self.st_type.get())

    def _inspect_selected_search(self) -> None:
        sel = self.srch_tree.selection()
        if not sel:
            return
        it = self.search_results[int(sel[0])]

        def _done(info, err) -> None:
            if err or not info:
                self._set_status(f"Info error: {err}")
                return
            win = self.tk.Toplevel(self.root)
            win.title(f"{info.get('title', '?')} [{info.get('source', '?')}]")
            win.geometry("680x480")
            if self.show_real_icons_var.get() and info.get("icon_url"):
                hdr = self.ttk.Frame(win, padding=(10, 10, 10, 4))
                hdr.pack(fill="x")
                ic_img = self.icon_mgr.get_tk_image(self.tk, info["icon_url"], size=52)
                if ic_img is not None:
                    win._icon_ref = ic_img  # keep reference alive for tk
                    self.ttk.Label(hdr, image=ic_img).pack(side="left", padx=(0, 10))
                self.ttk.Label(
                    hdr,
                    text=f"{info.get('title', '?')}  by {info.get('author') or (info.get('creators') or ['?'])[0]}",
                    font=("", 12, "bold"),
                ).pack(side="left", anchor="w")
            txt = self.tk.Text(win, wrap="word", padx=10, pady=10)
            txt.pack(fill="both", expand=True)
            lines = [
                f"{info.get('title', '?')} by {info.get('author') or (info.get('creators') or ['?'])[0]}",
                f"Spec: {info.get('install_spec', '-')}  |  DL: {format_compact_count(info.get('downloads'))}  |  Updated: {info.get('updated', '-')}",
                f"URL: {info.get('url', '-')}",
                "-" * 60,
                *_markdown_to_lines(info.get("body") or info.get("description") or "", 78),
            ]
            txt.insert("1.0", "\n".join(lines))
            txt.configure(state="disabled")

        self.runner.start("Inspect", lambda: inspect_content_info(it["install_spec"], cf_api_key=self.cf_api_key), _done)

    def _tk_install_spec(self, spec: str, ctype: str = "auto") -> None:
        prof = self._active_profile()
        inst_dir = self._active_instance_dir()
        is_srv = bool(prof.get("server")) if prof else False
        mc_v = self.st_mc.get().strip() or (prof.get("mc_version") if prof else DEFAULT_MC_VERSION)
        ld = self.st_ld.get().strip().lower() or (prof.get("loader") if prof else DEFAULT_CLIENT_LOADER)

        def _task():
            return install_content_spec(
                raw_spec=spec,
                instance_dir=inst_dir,
                content_type=ctype,
                mc_version=mc_v,
                loader=ld,
                is_server=is_srv,
                mods_cache_dir=self.mods_cache_dir,
                cf_api_key=self.cf_api_key,
            )

        def _done(_r, e) -> None:
            self._refresh_installed_tree()
            self._refresh_diag_box()
            self._set_status(f"Install failed: {e}" if e else f"Installed {spec}.")

        if self.runner.start(f"Install {spec}", _task, _done):
            self._set_status(f"Installing {spec}...")

    def _refresh_installed_tree(self) -> None:
        items = load_installed_manifest(self._active_instance_dir())
        for row in self.inst_tree.get_children():
            self.inst_tree.delete(row)
        for idx, e in enumerate(items):
            self.inst_tree.insert(
                "", "end", iid=str(idx),
                values=(e.get("content_type", "?"), e.get("title", "?"), e.get("key", "?"), e.get("version", "?"), ", ".join(e.get("files") or [])),
            )

    def _prompt_install_spec(self) -> None:
        spec = self.simpledialog.askstring("Install Content", "Enter spec (e.g. modrinth:sodium, hangar:ViaVersion):")
        if spec:
            self._tk_install_spec(spec)

    def _uninstall_selected(self) -> None:
        sel = self.inst_tree.selection()
        if not sel:
            return
        vals = self.inst_tree.item(sel[0], "values")
        key = vals[2]
        if self.messagebox.askyesno("Uninstall", f"Uninstall '{vals[1]}'?"):
            try:
                uninstall_content(self._active_instance_dir(), key)
                self._refresh_installed_tree()
                self._set_status(f"Uninstalled {vals[1]}.")
            except Exception as exc:
                self._set_status(f"Uninstall error: {exc}")

    def _browse_mp(self) -> None:
        f = self.filedialog.askopenfilename(filetypes=[("Modpacks", "*.mrpack *.zip"), ("All", "*.*")])
        if f:
            self.mp_var.set(f)
            self._inspect_mp()

    def _inspect_mp(self) -> None:
        src = strip_quotes(self.mp_var.get())
        if not src:
            return

        def _task():
            info, tmp_p, is_tmp = inspect_modpack_source(src)
            if is_tmp and tmp_p.exists():
                tmp_p.unlink(missing_ok=True)
            return info

        def _done(info, err) -> None:
            if err:
                self._set_status(f"Modpack error: {err}")
                return
            self.modpack_source = src
            self.modpack_info = info
            self.mp_text.configure(state="normal")
            self.mp_text.delete("1.0", "end")
            self.mp_text.insert(
                "1.0",
                f"Source : {src}\nFormat : {info.get('format_label')}\n"
                f"Name   : {info.get('name')} {info.get('version_id', '')}\n"
                f"MC Ver : {info.get('mc_version')}\n"
                f"Loader : {info.get('loader')} ({info.get('loader_version') or 'latest'})\n",
            )
            self.mp_text.configure(state="disabled")
            self._set_status(f"Inspected {info.get('name')}.")

        self.runner.start("Inspect Modpack", _task, _done)

    def _install_mp(self, create_new: bool) -> None:
        if not self.modpack_source or not self.modpack_info:
            self._set_status("Inspect a modpack first.")
            return
        src = self.modpack_source
        if create_new:
            pname = self.simpledialog.askstring("New Profile", "Profile name:", initialvalue=self.modpack_info.get("name") or "modpack")
            if not pname:
                return
            pdir = Path.cwd() / "instances" / sanitize_filename(pname)
            self.profiles[pname] = {
                "name": pname,
                "server": False,
                "loader": self.modpack_info.get("loader") or DEFAULT_CLIENT_LOADER,
                "loader_version": self.modpack_info.get("loader_version"),
                "mc_version": self.modpack_info.get("mc_version") or DEFAULT_MC_VERSION,
                "dir": str(pdir.resolve()),
                "min_mem": MIN_MEMORY,
                "max_mem": MAX_MEMORY,
            }
            save_saved_profiles(self.meta_dir, self.profiles)
            self.active_profile_name = pname
            self._refresh_profiles_tree()
            target_dir = pdir.resolve()
            side = "client"
        else:
            target_dir = self._active_instance_dir()
            prof = self._active_profile()
            side = "server" if (prof and prof.get("server")) else "client"

        self.runner.start(
            "Install Modpack",
            lambda: install_modpack(src, target_dir, cf_api_key=self.cf_api_key, mods_cache_dir=self.mods_cache_dir, side=side),
            lambda _r, e: self._set_status(f"Modpack failed: {e}" if e else f"Installed modpack into {target_dir.name}."),
        )

    def _tk_auth(self, force: bool) -> None:
        self.runner.start(
            "Microsoft Login",
            lambda: authenticate(self.meta_dir, client_id=DEFAULT_MS_CLIENT_ID, force_reauth=force),
            lambda r, e: (
                self._refresh_diag_box(),
                self._set_status(f"Auth failed: {e}" if e else f"Signed in as {r.get('username', '?')}."),
            ),
        )

    def _tk_logout(self) -> None:
        af = self.meta_dir / "auth_cache.json"
        if af.is_file():
            af.unlink(missing_ok=True)
            self._refresh_diag_box()
            self._set_status("Logged out.")

    def _tk_clear_cache(self) -> None:
        if self.messagebox.askyesno("Clear Cache", f"Delete all files in {self.mods_cache_dir}?"):
            if self.mods_cache_dir.is_dir():
                shutil.rmtree(self.mods_cache_dir, ignore_errors=True)
            self._refresh_diag_box()
            self._set_status("Cleared ~/.mcmodscache.")

    def _refresh_diag_box(self) -> None:
        rows = _build_diagnostics_list(self.meta_dir, self.mods_cache_dir)
        self.diag_text.configure(state="normal")
        self.diag_text.delete("1.0", "end")
        for k, v in rows:
            self.diag_text.insert("end", f"{k:<18}: {v}\n")
        self.diag_text.configure(state="disabled")
    def _build_skins_tab(self) -> None:
        tk, ttk = self.tk, self.ttk
        tab = ttk.Frame(self.notebook, padding=6)
        self.notebook.add(tab, text="6. Skins")

        sub_nb = ttk.Notebook(tab)
        sub_nb.pack(fill="both", expand=True)

        # Sub-tab A: My Skin Library
        lib_tab = ttk.Frame(sub_nb, padding=8)
        sub_nb.add(lib_tab, text="My Library")

        top = ttk.Frame(lib_tab)
        top.pack(fill="x", pady=(0, 6))
        self.tk_skin_variant = tk.StringVar(value="classic")
        ttk.Label(top, text="Model:").pack(side="left")
        ttk.Combobox(top, textvariable=self.tk_skin_variant, values=SKIN_VARIANTS, width=9, state="readonly").pack(side="left", padx=(4, 10))
        ttk.Button(top, text="Upload File...", command=lambda: self._tk_skin_upload_file(False)).pack(side="left", padx=2)
        ttk.Button(top, text="Upload URL...", command=lambda: self._tk_skin_upload_url(False)).pack(side="left", padx=2)
        ttk.Button(top, text="+ Save File", command=lambda: self._tk_skin_upload_file(True)).pack(side="left", padx=6)
        ttk.Button(top, text="+ Save URL", command=lambda: self._tk_skin_upload_url(True)).pack(side="left", padx=2)
        ttk.Button(top, text="+ Player Skin", command=self._tk_skin_import_player).pack(side="left", padx=2)
        ttk.Button(top, text="Reset Skin", command=self._tk_skin_reset).pack(side="right", padx=2)

        mid = ttk.Frame(lib_tab)
        mid.pack(fill="x", pady=(0, 6))
        self.tk_active_skin_var = tk.StringVar(value="Active Mojang Skin: (click Refresh Active)")
        ttk.Label(mid, textvariable=self.tk_active_skin_var, font=("", 10, "bold")).pack(side="left")
        ttk.Button(mid, text="Refresh Active", command=self._tk_refresh_active_skin).pack(side="right", padx=2)
        ttk.Button(mid, text="Delete Selected", command=self._tk_skin_delete_selected).pack(side="right", padx=2)
        ttk.Button(mid, text="Toggle Model", command=self._tk_skin_toggle_selected).pack(side="right", padx=2)
        ttk.Button(mid, text="Apply Selected", command=self._tk_skin_apply_selected).pack(side="right", padx=2)

        cols = ("name", "variant", "size", "added", "id")
        self.skin_tree = ttk.Treeview(lib_tab, columns=cols, show="headings")
        for c, txt, w in (
            ("name", "Skin Name", 240),
            ("variant", "Model", 90),
            ("size", "Dimensions", 95),
            ("added", "Added", 150),
            ("id", "ID", 110),
        ):
            self.skin_tree.heading(c, text=txt)
            self.skin_tree.column(c, width=w)
        self.skin_tree.pack(fill="both", expand=True)
        self.skin_tree.bind("<Double-1>", lambda _e: self._tk_skin_apply_selected())
        self._refresh_skins_tree()

        # Sub-tab B: Browse Online Skins
        br_tab = ttk.Frame(sub_nb, padding=8)
        sub_nb.add(br_tab, text="Browse Online")

        b1 = ttk.Frame(br_tab)
        b1.pack(fill="x", pady=(0, 6))
        self.tk_skin_q = tk.StringVar()
        self.tk_skin_src = tk.StringVar(value="all")
        self.tk_skin_page = 1
        self.tk_skin_browse_items: list[dict] = []

        q_ent = ttk.Entry(b1, textvariable=self.tk_skin_q)
        q_ent.pack(side="left", fill="x", expand=True, padx=(0, 6))
        q_ent.bind("<Return>", lambda _e: self._tk_skin_browse(1))
        ttk.Label(b1, text="Source:").pack(side="left")
        ttk.Combobox(b1, textvariable=self.tk_skin_src, values=SKIN_BROWSER_SOURCES, width=11, state="readonly").pack(side="left", padx=(4, 6))
        ttk.Button(b1, text="Search", command=lambda: self._tk_skin_browse(1)).pack(side="left", padx=2)
        ttk.Button(b1, text="<", width=3, command=lambda: self._tk_skin_browse(max(1, self.tk_skin_page - 1))).pack(side="left", padx=2)
        ttk.Button(b1, text=">", width=3, command=lambda: self._tk_skin_browse(self.tk_skin_page + 1)).pack(side="left", padx=2)

        b2 = ttk.Frame(br_tab)
        b2.pack(fill="x", pady=(0, 6))
        ttk.Button(b2, text="Save Selected to Library", command=lambda: self._tk_skin_browse_action(False)).pack(side="left", padx=2)
        ttk.Button(b2, text="Apply Selected to Account", command=lambda: self._tk_skin_browse_action(True)).pack(side="left", padx=2)
        ttk.Button(b2, text="Open Skin Page", command=self._tk_skin_browse_open_page).pack(side="left", padx=6)
        ttk.Button(b2, text="NameMC", command=lambda: webbrowser.open("https://namemc.com/minecraft-skins")).pack(side="right", padx=2)
        ttk.Button(b2, text="PlanetMC", command=lambda: webbrowser.open("https://www.planetminecraft.com/skins/")).pack(side="right", padx=2)

        bcols = ("src", "name", "variant", "author", "url")
        self.skin_browse_tree = ttk.Treeview(br_tab, columns=bcols, show="headings")
        for c, txt, w in (
            ("src", "Source", 95),
            ("name", "Skin Name", 240),
            ("variant", "Model", 75),
            ("author", "Author", 120),
            ("url", "Skin PNG URL", 320),
        ):
            self.skin_browse_tree.heading(c, text=txt)
            self.skin_browse_tree.column(c, width=w)
        self.skin_browse_tree.pack(fill="both", expand=True)
        # Sub-tab C: 64x64 Pixel-Art Skin Editor
        ed_tab = ttk.Frame(sub_nb, padding=8)
        sub_nb.add(ed_tab, text="Skin Editor")
        self._build_tk_skin_editor(ed_tab)


    def _tk_skin_browse(self, page: int = 1) -> None:
        self.tk_skin_page = max(1, int(page))
        q = self.tk_skin_q.get().strip()
        src = self.tk_skin_src.get()

        def _done(res, err):
            if err:
                self._set_status(f"Skin search failed: {err}")
                return
            items, warns, _cur = res
            self.tk_skin_browse_items = items
            for row in self.skin_browse_tree.get_children():
                self.skin_browse_tree.delete(row)
            for idx, it in enumerate(items):
                self.skin_browse_tree.insert(
                    "", "end", iid=str(idx),
                    values=(it.get("source"), it.get("name"), it.get("variant"), it.get("author"), it.get("skin_url")),
                )
            for w in warns:
                self._append_log(f"[SKIN-BROWSE WARN] {w}")
            self._set_status(f"Found {len(items)} online skin(s) (Page {self.tk_skin_page}).")

        if self.runner.start("Browse Online Skins", lambda: search_online_skins(query=q, source=src, page=self.tk_skin_page, limit=25), _done):
            self._set_status(f"Searching {src} skins...")

    def _tk_skin_browse_action(self, apply_now: bool) -> None:
        sel = self.skin_browse_tree.selection()
        if not sel:
            return
        it = self.tk_skin_browse_items[int(sel[0])]
        url, nm, var = it["skin_url"], it["name"], it.get("variant", "classic")
        if apply_now:
            self.runner.start(
                f"Apply Skin ({nm})",
                lambda: apply_skin_from_url(self.meta_dir, url, variant=var, save_to_library=True, name=nm),
                lambda _r, e: (self._refresh_skins_tree(), self._set_status(f"Apply failed: {e}" if e else f"Applied & saved '{nm}'!")),
            )
        else:
            self.runner.start(
                f"Save Skin ({nm})",
                lambda: add_skin_from_url(self.meta_dir, url, name=nm, variant=var),
                lambda _r, e: (self._refresh_skins_tree(), self._set_status(f"Save failed: {e}" if e else f"Saved '{nm}' to library!")),
            )

    def _tk_skin_browse_open_page(self) -> None:
        sel = self.skin_browse_tree.selection()
        if not sel:
            return
        it = self.tk_skin_browse_items[int(sel[0])]
        if it.get("page_url"):
            webbrowser.open(it["page_url"])
    def _build_tk_skin_editor(self, parent) -> None:
        tk, ttk = self.tk, self.ttk
        self.tk_ed_rgba = create_starter_skin_rgba64()
        self.tk_ed_undo: list[bytes] = []
        self.tk_ed_redo: list[bytes] = []
        self.tk_ed_color = (27, 217, 106, 255)
        self.tk_ed_tool = tk.StringVar(value="brush")
        self.tk_ed_mirror = tk.BooleanVar(value=True)
        self.tk_ed_uv = tk.BooleanVar(value=True)
        self.tk_ed_name = tk.StringVar(value="Custom Skin")
        self.tk_ed_variant = tk.StringVar(value="classic")
        self._tk_ed_cell = 5
        self._tk_ed_rects: list[list[int]] = []

        top = ttk.Frame(parent)
        top.pack(fill="x", pady=(0, 6))
        for val, lbl in (("brush", "Brush"), ("eraser", "Eraser"), ("fill", "Fill"), ("eyedrop", "Picker")):
            ttk.Radiobutton(top, text=lbl, value=val, variable=self.tk_ed_tool).pack(side="left", padx=3)
        ttk.Checkbutton(top, text="Mirror X", variable=self.tk_ed_mirror).pack(side="left", padx=6)
        ttk.Checkbutton(top, text="UV Guide", variable=self.tk_ed_uv, command=self._tk_ed_redraw_uv).pack(side="left", padx=4)
        ttk.Button(top, text="Color...", command=self._tk_ed_pick_color).pack(side="left", padx=6)
        self.tk_ed_swatch = tk.Label(top, text="   ", bg="#1bd96a", relief="solid", borderwidth=1)
        self.tk_ed_swatch.pack(side="left", padx=(0, 8))
        ttk.Button(top, text="Undo", command=self._tk_ed_undo).pack(side="left", padx=2)
        ttk.Button(top, text="Redo", command=self._tk_ed_redo).pack(side="left", padx=2)
        ttk.Button(top, text="Starter", command=lambda: self._tk_ed_load_rgba(create_starter_skin_rgba64(), "Starter Skin")).pack(side="right", padx=2)
        ttk.Button(top, text="Blank", command=lambda: self._tk_ed_load_rgba(bytearray(64 * 64 * 4), "Blank Skin")).pack(side="right", padx=2)

        body = ttk.Frame(parent)
        body.pack(fill="both", expand=True)

        c_px = 64 * self._tk_ed_cell
        self.tk_ed_canvas = tk.Canvas(body, width=c_px, height=c_px, bg="#1a1e28", highlightthickness=1, highlightbackground="#464e60")
        self.tk_ed_canvas.pack(side="left", padx=(0, 12), anchor="n")
        self.tk_ed_canvas.bind("<Button-1>", lambda e: self._tk_ed_pointer(e, 1, True))
        self.tk_ed_canvas.bind("<B1-Motion>", lambda e: self._tk_ed_pointer(e, 1, False))
        self.tk_ed_canvas.bind("<Button-3>", lambda e: self._tk_ed_pointer(e, 3, True))

        # Pre-allocate 64x64 pixel rectangles for fast updates
        cs = self._tk_ed_cell
        self._tk_ed_rects = []
        for y in range(64):
            row_ids: list[int] = []
            for x in range(64):
                rid = self.tk_ed_canvas.create_rectangle(x * cs, y * cs, (x + 1) * cs, (y + 1) * cs, outline="", fill="")
                row_ids.append(rid)
            self._tk_ed_rects.append(row_ids)

        side = ttk.Frame(body)
        side.pack(side="left", fill="y", expand=True)
        ttk.Label(side, text="Skin Name:").pack(anchor="w")
        ttk.Entry(side, textvariable=self.tk_ed_name, width=22).pack(anchor="w", pady=(2, 6))
        ttk.Label(side, text="Model:").pack(anchor="w")
        ttk.Combobox(side, textvariable=self.tk_ed_variant, values=SKIN_VARIANTS, width=19, state="readonly").pack(anchor="w", pady=(2, 8))

        # Quick swatches
        pal_f = ttk.Frame(side)
        pal_f.pack(anchor="w", pady=(0, 10))
        for idx, col in enumerate(SKIN_EDITOR_PALETTE):
            hx = f"#{col[0]:02x}{col[1]:02x}{col[2]:02x}"
            b = tk.Button(pal_f, bg=hx, width=2, height=1, relief="flat", command=lambda c=col, h=hx: self._tk_ed_set_color(c, h))
            b.grid(row=idx // 4, column=idx % 4, padx=2, pady=2)

        ttk.Button(side, text="Load Selected Library Skin", command=self._tk_ed_load_selected_lib).pack(fill="x", pady=2)
        ttk.Button(side, text="Save to Library", command=lambda: self._tk_ed_save(False)).pack(fill="x", pady=2)
        ttk.Button(side, text="Save & Apply to Mojang", command=lambda: self._tk_ed_save(True)).pack(fill="x", pady=4)

        self._tk_ed_refresh_all()

    def _tk_ed_set_color(self, col: tuple[int, int, int, int], hx: str) -> None:
        self.tk_ed_color = col
        self.tk_ed_swatch.configure(bg=hx)
        if self.tk_ed_tool.get() == "eraser":
            self.tk_ed_tool.set("brush")

    def _tk_ed_pick_color(self) -> None:
        from tkinter import colorchooser
        rgb, hx = colorchooser.askcolor(color=self.tk_ed_swatch.cget("bg"), title="Pick Skin Color")
        if rgb and hx:
            self._tk_ed_set_color((int(rgb[0]), int(rgb[1]), int(rgb[2]), 255), hx)

    def _tk_ed_refresh_pixel(self, x: int, y: int) -> None:
        i = (y * 64 + x) * 4
        a = self.tk_ed_rgba[i + 3]
        if a == 0:
            fill = "#222630" if ((x // 2 + y // 2) % 2 == 0) else "#181b23"
        else:
            fill = f"#{self.tk_ed_rgba[i]:02x}{self.tk_ed_rgba[i+1]:02x}{self.tk_ed_rgba[i+2]:02x}"
        self.tk_ed_canvas.itemconfigure(self._tk_ed_rects[y][x], fill=fill)

    def _tk_ed_redraw_uv(self) -> None:
        self.tk_ed_canvas.delete("uv_guide")
        if not self.tk_ed_uv.get():
            return
        cs = self._tk_ed_cell
        for ux, uy, uw, uh, _lbl in SKIN_UV_REGIONS:
            self.tk_ed_canvas.create_rectangle(
                ux * cs, uy * cs, (ux + uw) * cs, (uy + uh) * cs,
                outline="#38bdf8", width=1, tags="uv_guide",
            )

    def _tk_ed_refresh_all(self) -> None:
        for y in range(64):
            for x in range(64):
                self._tk_ed_refresh_pixel(x, y)
        self._tk_ed_redraw_uv()

    def _tk_ed_load_rgba(self, rgba: bytearray, name: str, variant: str | None = None) -> None:
        self.tk_ed_undo.append(bytes(self.tk_ed_rgba))
        self.tk_ed_redo.clear()
        self.tk_ed_rgba = bytearray(rgba)
        self.tk_ed_name.set(name)
        if variant:
            self.tk_ed_variant.set(normalize_skin_variant(variant))
        self._tk_ed_refresh_all()
        self._set_status(f"Loaded '{name}' into Skin Editor.")

    def _tk_ed_load_selected_lib(self) -> None:
        sel = self.skin_tree.selection()
        if not sel:
            self._set_status("Select a skin on the My Library tab first.")
            return
        sk = find_library_skin(self.meta_dir, sel[0])
        if not sk:
            return
        try:
            rgba = decode_skin_png_to_rgba64(get_skin_file_path(self.meta_dir, sk).read_bytes())
            self._tk_ed_load_rgba(rgba, sk.get("name") or "Edited Skin", sk.get("variant"))
        except Exception as exc:
            self.messagebox.showerror("Skin Editor", str(exc))

    def _tk_ed_undo(self) -> None:
        if not self.tk_ed_undo:
            return
        self.tk_ed_redo.append(bytes(self.tk_ed_rgba))
        self.tk_ed_rgba = bytearray(self.tk_ed_undo.pop())
        self._tk_ed_refresh_all()

    def _tk_ed_redo(self) -> None:
        if not self.tk_ed_redo:
            return
        self.tk_ed_undo.append(bytes(self.tk_ed_rgba))
        self.tk_ed_rgba = bytearray(self.tk_ed_redo.pop())
        self._tk_ed_refresh_all()

    def _tk_ed_pointer(self, ev, button: int, is_press: bool) -> None:
        cs = self._tk_ed_cell
        px, py = ev.x // cs, ev.y // cs
        if not (0 <= px < 64 and 0 <= py < 64):
            return
        tool = self.tk_ed_tool.get()
        if button == 3 or tool == "eyedrop":
            i = (py * 64 + px) * 4
            if self.tk_ed_rgba[i + 3] > 0:
                col = (self.tk_ed_rgba[i], self.tk_ed_rgba[i + 1], self.tk_ed_rgba[i + 2], 255)
                self._tk_ed_set_color(col, f"#{col[0]:02x}{col[1]:02x}{col[2]:02x}")
            return
        if is_press:
            self.tk_ed_undo.append(bytes(self.tk_ed_rgba))
            if len(self.tk_ed_undo) > 30:
                self.tk_ed_undo = self.tk_ed_undo[-30:]
            self.tk_ed_redo.clear()
        col = (0, 0, 0, 0) if tool == "eraser" else self.tk_ed_color
        if tool == "fill":
            if is_press and flood_fill_rgba64(self.tk_ed_rgba, px, py, col):
                self._tk_ed_refresh_all()
            return
        def _put(xx: int, yy: int) -> None:
            if 0 <= xx < 64 and 0 <= yy < 64:
                i = (yy * 64 + xx) * 4
                self.tk_ed_rgba[i : i + 4] = bytes(col)
                self._tk_ed_refresh_pixel(xx, yy)
        _put(px, py)
        if self.tk_ed_mirror.get():
            for rx, ry, rw, rh in (
                (8, 8, 8, 8), (24, 8, 8, 8), (40, 8, 8, 8), (56, 8, 8, 8),
                (20, 20, 8, 12), (32, 20, 8, 12), (20, 36, 8, 12), (32, 36, 8, 12),
            ):
                if rx <= px < rx + rw and ry <= py < ry + rh:
                    _put(rx + (rw - 1 - (px - rx)), py)
                    break

    def _tk_ed_save(self, apply_now: bool) -> None:
        try:
            png_bytes = encode_rgba_png(64, 64, self.tk_ed_rgba)
            nm = self.tk_ed_name.get().strip() or "Custom Skin"
            var = normalize_skin_variant(self.tk_ed_variant.get())
            entry = add_skin_bytes_to_library(self.meta_dir, png_bytes, nm, variant=var)
            self._refresh_skins_tree()
            if not apply_now:
                self._set_status(f"Saved '{entry['name']}' to Skin Library!")
                return
            self.runner.start(
                f"Upload Skin ({nm})",
                lambda: upload_skin_bytes_to_mojang(self.meta_dir, png_bytes, variant=var, filename=f"{entry['id']}.png"),
                lambda _r, e: self._set_status(f"Upload failed: {e}" if e else f"Saved & applied '{nm}' to Mojang!"),
            )
        except Exception as exc:
            self.messagebox.showerror("Skin Editor Error", str(exc))



    def _refresh_skins_tree(self) -> None:
        if not hasattr(self, "skin_tree"):
            return
        for row in self.skin_tree.get_children():
            self.skin_tree.delete(row)
        for sk in load_skin_library(self.meta_dir):
            self.skin_tree.insert(
                "", "end", iid=sk["id"],
                values=(sk.get("name", "?"), sk.get("variant", "classic"), f"{sk.get('width', 64)}x{sk.get('height', 64)}", sk.get("added_at", ""), sk["id"]),
            )

    def _tk_refresh_active_skin(self) -> None:
        def _done(res, err):
            if err:
                self._set_status(f"Active skin check failed: {err}")
                return
            if not res:
                self.tk_active_skin_var.set("Active Mojang Skin: Not signed in to Microsoft")
            else:
                self.tk_active_skin_var.set(f"Active Mojang Skin: {res['username']} ({res['variant']}) — {res['url'] or 'default'}")
        self.runner.start("Check Active Skin", lambda: fetch_active_mc_skin(self.meta_dir, allow_interactive=False), _done)

    def _tk_skin_upload_file(self, save_only: bool) -> None:
        fp = self.filedialog.askopenfilename(title="Select Minecraft Skin PNG", filetypes=[("PNG Images", "*.png"), ("All Files", "*.*")])
        if not fp:
            return
        var = self.tk_skin_variant.get()
        if save_only:
            try:
                entry = add_skin_from_file(self.meta_dir, fp, variant=var)
                self._refresh_skins_tree()
                self._set_status(f"Saved '{entry['name']}' to skin library.")
            except Exception as exc:
                self.messagebox.showerror("Skin Error", str(exc))
            return
        self.runner.start(
            "Upload Skin File",
            lambda: apply_skin_from_file(self.meta_dir, fp, variant=var, save_to_library=True),
            lambda _r, e: (self._refresh_skins_tree(), self._set_status(f"Upload failed: {e}" if e else "Uploaded skin from file!")),
        )

    def _tk_skin_upload_url(self, save_only: bool) -> None:
        url = self.simpledialog.askstring("Skin URL", "Enter direct PNG skin URL (https://...):")
        if not url:
            return
        var = self.tk_skin_variant.get()
        if save_only:
            self.runner.start(
                "Save Skin URL",
                lambda: add_skin_from_url(self.meta_dir, url, variant=var),
                lambda r, e: (self._refresh_skins_tree(), self._set_status(f"Error: {e}" if e else f"Saved '{r['name']}' to library.")),
            )
            return
        self.runner.start(
            "Upload Skin URL",
            lambda: apply_skin_from_url(self.meta_dir, url, variant=var, save_to_library=True),
            lambda _r, e: (self._refresh_skins_tree(), self._set_status(f"URL upload failed: {e}" if e else "Applied skin from URL!")),
        )

    def _tk_skin_import_player(self) -> None:
        uname = self.simpledialog.askstring("Import Player Skin", "Enter Minecraft Java username:")
        if not uname:
            return
        self.runner.start(
            f"Import Skin ({uname})",
            lambda: add_skin_from_player(self.meta_dir, uname),
            lambda r, e: (self._refresh_skins_tree(), self._set_status(f"Import failed: {e}" if e else f"Imported '{r['name']}' to library.")),
        )

    def _tk_skin_apply_selected(self) -> None:
        sel = self.skin_tree.selection()
        if not sel:
            return
        sid = sel[0]
        self.runner.start(
            "Apply Skin",
            lambda: apply_library_skin(self.meta_dir, sid),
            lambda _r, e: self._set_status(f"Apply failed: {e}" if e else "Applied selected skin to your Minecraft account!"),
        )

    def _tk_skin_toggle_selected(self) -> None:
        sel = self.skin_tree.selection()
        if not sel:
            return
        try:
            entry = toggle_library_skin_variant(self.meta_dir, sel[0])
            self._refresh_skins_tree()
            self._set_status(f"Set '{entry['name']}' model to {entry['variant']}.")
        except Exception as exc:
            self._set_status(f"Error: {exc}")

    def _tk_skin_delete_selected(self) -> None:
        sel = self.skin_tree.selection()
        if not sel:
            return
        if self.messagebox.askyesno("Delete Skin", "Remove selected skin from your local library?"):
            try:
                delete_skin_from_library(self.meta_dir, sel[0])
                self._refresh_skins_tree()
                self._set_status("Deleted skin from library.")
            except Exception as exc:
                self._set_status(f"Error: {exc}")

    def _tk_skin_reset(self) -> None:
        if self.messagebox.askyesno("Reset Skin", "Reset your Minecraft account skin to Mojang's default?"):
            self.runner.start(
                "Reset Skin",
                lambda: reset_mc_skin(self.meta_dir),
                lambda _r, e: self._set_status(f"Reset failed: {e}" if e else "Reset skin to default."),
            )


    def run(self) -> int:
        try:
            self.root.mainloop()
            return 0
        finally:
            self.runner.shutdown_server_on_exit()
            self.icon_mgr.shutdown()


def run_gui(
    meta_dir: Path,
    mods_cache_dir: Path,
    cf_api_key: str | None = None,
    backend: str = "auto",
    width: int = 1180,
    height: int = 760,
) -> int:
    """
    Starts the Desktop GUI:
      - 'auto'   : Uses `pygame` if installed, else falls back cleanly to stdlib `tkinter`
      - 'pygame' : Forces `pygame` (fails with clear instructions if unavailable)
      - 'tk'     : Forces built-in `tkinter` fallback
    """
    choice = (backend or "auto").lower()
    if choice not in ("auto", "pygame", "tk"):
        raise RuntimeError(f"Unsupported GUI backend '{backend}'. Choose: auto, pygame, or tk.")

    if choice in ("auto", "pygame"):
        try:
            os.environ.setdefault("PYGAME_HIDE_SUPPORT_PROMPT", "1")
            import pygame  # type: ignore[import-not-found]
            app = LauncherPygameGUI(
                pg=pygame,
                meta_dir=meta_dir,
                mods_cache_dir=mods_cache_dir,
                cf_api_key=cf_api_key,
                width=width,
                height=height,
            )
            return app.run()
        except ImportError:
            if choice == "pygame":
                raise RuntimeError(
                    "pygame is not installed. Install it (`pip install pygame`), "
                    "or omit `--backend pygame` to use the built-in tkinter GUI, or run `fabric.py tui`."
                )
            print("[GUI] pygame is not installed; falling back to built-in tkinter GUI...")
        except Exception as exc:
            if choice == "pygame":
                raise RuntimeError(
                    f"Could not start pygame GUI ({exc}). "
                    "Try `--backend tk` or `fabric.py tui`."
                ) from exc
            print(f"[GUI] pygame display error ({exc}); trying built-in tkinter fallback...")

    # Stdlib tkinter fallback
    try:
        tk_app = LauncherTkGUI(
            meta_dir=meta_dir,
            mods_cache_dir=mods_cache_dir,
            cf_api_key=cf_api_key,
            width=min(width, 1180),
            height=min(height, 760),
        )
        return tk_app.run()
    except ImportError as exc:
        raise RuntimeError(
            "Neither pygame nor tkinter is available in this Python environment.\n"
            "Run the terminal UI instead (`python fabric.py tui`) or install pygame (`pip install pygame`)."
        ) from exc




# ============================================================
# STEP 8: ZERO-DEPENDENCY BROWSER WEB UI (`webui` / `web`)
# ============================================================

WEBUI_HTML = """<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<title>Minecraft Launcher WebUI</title>
<style>
  :root {
    --bg: #13151a;
    --rail: #181b21;
    --surface: #1d2028;
    --card: #232731;
    --card-hover: #2b303c;
    --card-active: #1c362c;
    --border: #323846;
    --border-hi: #464e60;
    --accent: #1bd96a;
    --accent-hover: #34e87e;
    --accent-dark: #102a1e;
    --cyan: #38bdf8;
    --blue: #3b82f6;
    --amber: #f59e0b;
    --danger: #ef4444;
    --danger-hover: #f86666;
    --text: #ecf0f7;
    --muted: #9aa5b8;
    --dim: #687286;
    --input: #101217;
    --log-bg: #0d0f14;
    --rail-w: 224px;
    --console-h: 195px;
  }
  * { box-sizing: border-box; }
  html, body {
    margin: 0; padding: 0; height: 100%; overflow: hidden;
    background: var(--bg); color: var(--text);
    font-family: Inter, "Segoe UI", system-ui, -apple-system, sans-serif;
    font-size: 13px;
  }
  .mono { font-family: "JetBrains Mono", "Cascadia Code", Consolas, ui-monospace, monospace; }

  .app { display: flex; flex-direction: column; height: 100vh; width: 100vw; }
  .main-row { display: flex; flex: 1; min-height: 0; overflow: hidden; }

  /* Left Navigation Rail */
  .rail {
    width: var(--rail-w); min-width: 165px; max-width: 380px;
    background: var(--rail); border-right: 1px solid var(--border);
    display: flex; flex-direction: column; padding: 12px; gap: 10px;
    flex-shrink: 0;
  }
  .brand { display: flex; align-items: center; gap: 10px; padding: 2px 4px; }
  .brand-badge {
    width: 32px; height: 32px; border-radius: 8px;
    background: var(--accent-dark); border: 1px solid var(--accent);
    color: var(--accent); display: grid; place-items: center; font-weight: 800;
  }
  .brand-title { font-weight: 700; font-size: 14px; line-height: 1.1; }
  .brand-sub { color: var(--accent); font-size: 11px; }

  .cmd-trigger {
    background: var(--input); border: 1px solid var(--border); color: var(--muted);
    border-radius: 7px; padding: 7px 10px; cursor: pointer;
    display: flex; justify-content: space-between; align-items: center; font-size: 11px;
  }
  .cmd-trigger:hover { border-color: var(--border-hi); color: var(--text); }

  .nav-label { color: var(--dim); font-size: 10px; letter-spacing: .08em; padding: 4px 6px 0; }
  .nav-list { display: flex; flex-direction: column; gap: 4px; }
  .nav-btn {
    background: transparent; border: 1px solid transparent; color: var(--muted);
    border-radius: 7px; padding: 8px 10px; cursor: pointer; text-align: left;
    display: flex; justify-content: space-between; align-items: center; font-weight: 500;
  }
  .nav-btn:hover { background: var(--card); color: var(--text); }
  .nav-btn.active {
    background: var(--card-active); border-color: #245c40; color: var(--text); font-weight: 600;
  }
  .nav-btn.active .nav-key { color: var(--accent); }
  .nav-key { font-size: 11px; color: var(--dim); }

  .active-dock {
    margin-top: auto; background: var(--surface); border: 1px solid var(--border);
    border-radius: 8px; padding: 10px; display: flex; flex-direction: column; gap: 6px;
  }
  .active-dock.running { border-color: var(--accent); }
  .dock-hdr { display: flex; align-items: center; gap: 6px; font-size: 10px; color: var(--dim); }
  .dot { width: 7px; height: 7px; border-radius: 50%; background: var(--dim); }
  .dot.running { background: var(--accent); box-shadow: 0 0 8px var(--accent); }
  .dot.busy { background: var(--amber); }

  /* Splitters */
  .splitter-v {
    width: 6px; cursor: col-resize; background: transparent; flex-shrink: 0;
    position: relative; margin: 0 -3px; z-index: 5;
  }
  .splitter-v:hover::after, .splitter-v.dragging::after {
    content: ""; position: absolute; inset: 0 2px; background: var(--accent);
  }
  .splitter-h {
    height: 6px; cursor: row-resize; background: transparent; flex-shrink: 0;
    position: relative; margin: -3px 0; z-index: 5;
  }
  .splitter-h:hover::after, .splitter-h.dragging::after {
    content: ""; position: absolute; inset: 2px 0; background: var(--accent);
  }

  /* Right Workspace */
  .workspace { flex: 1; min-width: 0; display: flex; flex-direction: column; overflow: hidden; }
  .topbar {
    height: 54px; background: var(--surface); border-bottom: 1px solid var(--border);
    padding: 0 18px; display: flex; align-items: center; gap: 10px; flex-shrink: 0;
  }
  .topbar-title { font-size: 17px; font-weight: 700; }
  .busy-pill {
    font-size: 11px; padding: 3px 9px; border-radius: 999px;
    background: #302612; border: 1px solid #785618; color: var(--amber);
    display: none;
  }
  .busy-pill.show { display: inline-flex; align-items: center; gap: 6px; }
  .topbar-actions { margin-left: auto; display: flex; align-items: center; gap: 8px; }

  /* Buttons & Inputs */
  .btn {
    background: var(--card); border: 1px solid var(--border); color: var(--text);
    border-radius: 7px; padding: 7px 12px; cursor: pointer; font-weight: 600;
    font-size: 12px; display: inline-flex; align-items: center; gap: 6px;
  }
  .btn:hover:not(:disabled) { background: var(--card-hover); border-color: var(--border-hi); }
  .btn:disabled { opacity: .45; cursor: not-allowed; }
  .btn-primary { background: var(--accent); border-color: var(--accent); color: #0a140e; }
  .btn-primary:hover:not(:disabled) { background: var(--accent-hover); border-color: var(--accent-hover); }
  .btn-blue { background: var(--blue); border-color: var(--blue); color: #fff; }
  .btn-danger { background: var(--danger); border-color: var(--danger); color: #fff; }
  .btn-danger:hover:not(:disabled) { background: var(--danger-hover); }
  .btn-ghost-danger { background: #34181c; border-color: #6e2a2e; color: #f87171; }
  .btn-ghost-danger:hover:not(:disabled) { background: var(--danger); color: #fff; }
  .btn-on { background: var(--card-active); border-color: var(--accent); color: var(--accent); }
  .btn-sm { padding: 4px 9px; font-size: 11px; }

  input[type="text"], input[type="number"], input[type="password"], select {
    background: var(--input); border: 1px solid var(--border); color: var(--text);
    border-radius: 6px; padding: 7px 10px; font-size: 12px; outline: none;
  }
  input:focus, select:focus { border-color: var(--accent); }

  /* Content Views */
  .view-area { flex: 1; min-height: 0; overflow: hidden; padding: 14px 16px; display: flex; flex-direction: column; }
  .view { display: none; flex: 1; min-height: 0; flex-direction: column; gap: 12px; overflow: hidden; }
  .view.active { display: flex; }

  .toolbar { display: flex; align-items: center; gap: 8px; flex-wrap: wrap; }
  .panel {
    background: var(--surface); border: 1px solid var(--border); border-radius: 9px;
    padding: 12px; overflow: auto;
  }

  /* Profiles Grid + Inspector */
  .profiles-layout { display: flex; gap: 14px; flex: 1; min-height: 0; overflow: hidden; }
  .profile-grid-wrap { flex: 1; min-width: 0; overflow: auto; }
  .profile-grid {
    display: grid; grid-template-columns: repeat(auto-fill, minmax(230px, 1fr)); gap: 12px;
  }
  .pcard {
    background: var(--card); border: 1px solid var(--border); border-radius: 9px;
    padding: 12px; cursor: pointer; display: flex; flex-direction: column; gap: 8px;
    transition: border-color .12s, background .12s;
  }
  .pcard:hover { background: var(--card-hover); border-color: var(--border-hi); }
  .pcard.selected { background: var(--card-active); border-color: var(--accent); }
  .pcard-top { display: flex; gap: 10px; align-items: center; }
  .tile-icon {
    width: 42px; height: 42px; border-radius: 8px; flex-shrink: 0;
    background: var(--input); border: 1px solid var(--border-hi);
    display: grid; place-items: center; font-weight: 800; overflow: hidden;
  }
  .tile-icon img { width: 100%; height: 100%; object-fit: cover; display: block; }
  .pill {
    display: inline-block; padding: 2px 7px; border-radius: 5px; font-size: 11px;
    background: #181c24; border: 1px solid var(--border); color: var(--muted);
  }
  .pill.cli { background: var(--accent-dark); color: var(--accent); border-color: #245c40; }
  .pill.srv { background: #1e3456; color: var(--cyan); border-color: #2c4c7c; }
  .inspector { width: 290px; flex-shrink: 0; display: flex; flex-direction: column; gap: 8px; overflow: auto; }
  .kv-row { display: flex; justify-content: space-between; gap: 8px; font-size: 12px; }
  .kv-k { color: var(--dim); }
  .kv-v { color: var(--text); text-align: right; word-break: break-all; }

  /* Discover 2-Column Layout */
  .discover-layout { display: flex; gap: 14px; flex: 1; min-height: 0; overflow: hidden; }
  .facets { width: 224px; flex-shrink: 0; overflow: auto; display: flex; flex-direction: column; gap: 12px; }
  .facet-title { font-size: 11px; font-weight: 700; color: var(--muted); margin-bottom: 6px; }
  .chip-grid { display: grid; grid-template-columns: 1fr 1fr; gap: 5px; }
  .chip {
    background: var(--card); border: 1px solid var(--border); color: var(--muted);
    border-radius: 6px; padding: 4px 6px; font-size: 11px; cursor: pointer; text-align: center;
  }
  .chip:hover { background: var(--card-hover); color: var(--text); }
  .chip.on { background: var(--card-active); border-color: var(--accent); color: var(--accent); }
  .feed-col { flex: 1; min-width: 0; display: flex; flex-direction: column; gap: 10px; overflow: hidden; }
  .results-list { flex: 1; overflow: auto; display: flex; flex-direction: column; gap: 8px; }
  .rcard {
    background: var(--card); border: 1px solid var(--border); border-radius: 8px;
    padding: 10px 12px; display: flex; gap: 12px; align-items: center;
  }
  .rcard:hover { background: var(--card-hover); border-color: var(--border-hi); }
  .rcard-body { flex: 1; min-width: 0; display: flex; flex-direction: column; gap: 4px; }
  .rcard-title { font-weight: 700; font-size: 14px; display: flex; align-items: baseline; gap: 8px; flex-wrap: wrap; }
  .rcard-author { font-size: 11px; color: var(--muted); font-weight: 400; }
  .rcard-desc { color: var(--muted); font-size: 12px; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
  .rcard-meta { display: flex; gap: 8px; align-items: center; flex-wrap: wrap; font-size: 11px; color: var(--dim); }
  .rcard-actions { display: flex; gap: 6px; flex-shrink: 0; }

  /* Table-like rows for Library & Diagnostics */
  .item-row {
    background: var(--card); border: 1px solid var(--border); border-radius: 7px;
    padding: 9px 12px; display: flex; align-items: center; gap: 10px;
  }

  /* Bottom Dev Console Drawer */
  .console-drawer {
    height: var(--console-h); min-height: 92px; max-height: 78vh;
    background: var(--log-bg); border-top: 1px solid var(--border);
    display: flex; flex-direction: column; flex-shrink: 0;
  }
  .console-drawer.hidden { display: none; }
  .console-hdr {
    height: 30px; background: var(--surface); border-bottom: 1px solid var(--border);
    padding: 0 12px; display: flex; align-items: center; gap: 8px; flex-shrink: 0;
    font-size: 11px;
  }
  .console-log {
    flex: 1; overflow: auto; padding: 8px 12px; font-size: 12px; line-height: 1.45;
    white-space: pre-wrap; word-break: break-word;
  }
  .log-err { color: var(--danger); }
  .log-warn { color: var(--amber); }
  .log-cmd { color: var(--accent); }
  .log-info { color: var(--cyan); }
  .log-dim { color: var(--dim); }
  .console-input-bar {
    display: flex; align-items: center; gap: 6px; padding: 6px 10px;
    border-top: 1px solid var(--border); background: #12151c;
  }
  .console-input-bar input { flex: 1; }

  /* Statusline */
  .statusline {
    height: 24px; background: #16191f; border-top: 1px solid var(--border);
    display: flex; align-items: center; font-size: 11px; flex-shrink: 0;
  }
  .mode-badge {
    height: 100%; padding: 0 10px; display: flex; align-items: center; font-weight: 700;
    background: var(--blue); color: #fff;
  }
  .mode-badge.running { background: var(--accent); color: #0a140e; }
  .status-seg { padding: 0 10px; color: var(--muted); white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
  .status-right { margin-left: auto; padding: 0 12px; color: var(--dim); }

  /* Modals */
  .modal-backdrop {
    position: fixed; inset: 0; background: rgba(6, 8, 12, .72);
    display: none; align-items: center; justify-content: center; z-index: 100; padding: 20px;
  }
  .modal-backdrop.open { display: flex; }
  .modal {
    background: var(--surface); border: 1px solid var(--border-hi); border-radius: 10px;
    width: 100%; max-width: 620px; max-height: 86vh; display: flex; flex-direction: column;
    box-shadow: 0 18px 48px rgba(0, 0, 0, .55); overflow: hidden;
  }
  .modal.wide { max-width: 820px; }
  .modal-hdr {
    padding: 14px 18px; border-bottom: 1px solid var(--border);
    display: flex; align-items: center; justify-content: space-between; gap: 10px;
    font-weight: 700; font-size: 15px;
  }
  .modal-body { padding: 16px 18px; overflow: auto; display: flex; flex-direction: column; gap: 10px; }
  .modal-ftr {
    padding: 12px 18px; border-top: 1px solid var(--border);
    display: flex; justify-content: flex-end; gap: 8px;
  }
  .form-grid { display: grid; grid-template-columns: 125px 1fr; gap: 10px; align-items: center; }
  .form-grid label { color: var(--muted); font-size: 12px; }

  .palette-list { display: flex; flex-direction: column; gap: 4px; max-height: 320px; overflow: auto; }
  .pal-item {
    padding: 8px 10px; border-radius: 6px; cursor: pointer;
    display: flex; justify-content: space-between; align-items: center;
  }
  .pal-item:hover, .pal-item.sel { background: var(--card-active); color: var(--accent); }
</style>
</head>
<body>
<div class="app">
  <div class="main-row">
    <!-- Left Navigation Rail -->
    <aside class="rail" id="rail">
      <div class="brand">
        <div class="brand-badge mono">MC</div>
        <div>
          <div class="brand-title">MC Launcher</div>
          <div class="brand-sub mono" id="brandVer">WebUI</div>
        </div>
      </div>

      <button class="cmd-trigger mono" onclick="openPalette()">
        <span>&gt;_ Commands...</span><span>Ctrl+K</span>
      </button>

      <div class="nav-label mono">WORKSPACE</div>
      <div class="nav-list">
        <button class="nav-btn active" data-tab="profiles" onclick="switchTab('profiles')"><span>Profiles</span><span class="nav-key mono">1</span></button>
        <button class="nav-btn" data-tab="discover" onclick="switchTab('discover')"><span>Discover</span><span class="nav-key mono">2</span></button>
        <button class="nav-btn" data-tab="library" onclick="switchTab('library')"><span>Library</span><span class="nav-key mono">3</span></button>
        <button class="nav-btn" data-tab="modpacks" onclick="switchTab('modpacks')"><span>Modpacks</span><span class="nav-key mono">4</span></button>
        <button class="nav-btn" data-tab="system" onclick="switchTab('system')"><span>System</span><span class="nav-key mono">5</span></button>
        <button class="nav-btn" data-tab="skins" onclick="switchTab('skins')"><span>Skins</span><span class="nav-key mono">6</span></button>
      </div>

      <div class="active-dock" id="activeDock">
        <div class="dock-hdr mono"><span class="dot" id="dockDot"></span><span id="dockState">ACTIVE INSTANCE</span></div>
        <div id="dockName" style="font-weight:700;">No profile</div>
        <div id="dockMeta" class="mono" style="font-size:11px;color:var(--muted);">Create one to start</div>
      </div>

      <button class="btn btn-sm mono" id="consoleToggleBtn" onclick="toggleConsole()">Console [`] ON</button>
    </aside>

    <div class="splitter-v" id="railSplitter" title="Drag to resize sidebar"></div>

    <!-- Main Workspace -->
    <div class="workspace">
      <header class="topbar">
        <div class="topbar-title" id="topTitle">Profiles</div>
        <div class="busy-pill mono" id="busyPill">Working...</div>
        <div class="topbar-actions">
          <button class="btn btn-sm mono btn-on" id="iconsToggleBtn" onclick="toggleRealIcons()">Icons: ON</button>
          <button class="btn btn-danger" id="stopBtn" onclick="stopActive()" disabled>Stop</button>
          <button class="btn btn-primary" id="launchBtn" onclick="launchActive(false)">Launch Active</button>
        </div>
      </header>

      <main class="view-area">
        <!-- View 1: Profiles -->
        <section class="view active" id="view-profiles">
          <div class="toolbar">
            <button class="btn btn-primary" onclick="openProfileModal(false)">+ New Profile</button>
            <span class="mono" style="color:var(--dim);font-size:11px;" id="profCountLabel">0 instance(s)</span>
          </div>
          <div class="profiles-layout">
            <div class="panel profile-grid-wrap">
              <div class="profile-grid" id="profileGrid"></div>
            </div>
            <div class="panel inspector" id="profileInspector"></div>
          </div>
        </section>

        <!-- View 2: Discover -->
        <section class="view" id="view-discover">
          <div class="discover-layout">
            <div class="panel facets">
              <div class="mono" style="font-size:10px;color:var(--dim);">FILTERS &amp; FACETS</div>
              <div>
                <div class="facet-title">Content Type</div>
                <div class="chip-grid" id="facetType"></div>
              </div>
              <div>
                <div class="facet-title">Repository</div>
                <div class="chip-grid" id="facetSource"></div>
              </div>
              <div>
                <div class="facet-title">Sort By</div>
                <div class="chip-grid" id="facetSort"></div>
              </div>
              <div style="display:flex;flex-direction:column;gap:6px;">
                <div class="facet-title">Compatibility</div>
                <input type="text" id="filterMc" class="mono" placeholder="MC Version (e.g. 1.21.4)" onchange="runSearch(1)" />
                <input type="text" id="filterLoader" class="mono" placeholder="Loader (e.g. fabric)" onchange="runSearch(1)" />
                <button class="btn btn-sm mono" onclick="syncSearchToActive()">Sync to Active Profile</button>
              </div>
            </div>
            <div class="feed-col">
              <div class="toolbar">
                <input type="text" id="searchQuery" style="flex:1;" placeholder="Search mods, plugins, packs, shaders... (Enter)" onkeydown="if(event.key==='Enter')runSearch(1)" />
                <button class="btn btn-primary" onclick="runSearch(1)">Search</button>
                <button class="btn btn-sm mono" onclick="changeSearchPage(-1)">&lt;</button>
                <span class="mono" id="searchPageLbl" style="color:var(--muted);">P1</span>
                <button class="btn btn-sm mono" onclick="changeSearchPage(1)">&gt;</button>
              </div>
              <div class="panel results-list" id="searchResults">
                <div style="color:var(--muted);">Enter a query (or leave blank to browse popular content) and click Search.</div>
              </div>
            </div>
          </div>
        </section>

        <!-- View 3: Library (Installed) -->
        <section class="view" id="view-library">
          <div class="toolbar">
            <button class="btn btn-primary" onclick="openInstallSpecModal()">+ Install by Spec</button>
            <button class="btn" onclick="loadInstalled()">Refresh</button>
            <span class="mono" style="color:var(--dim);font-size:11px;" id="instDirLabel"></span>
          </div>
          <div class="panel results-list" id="installedList"></div>
        </section>

        <!-- View 4: Modpacks -->
        <section class="view" id="view-modpacks">
          <div class="mono" style="color:var(--dim);font-size:11px;">
            Supported: Modrinth (.mrpack) | CurseForge (.zip) | Prism/MultiMC (.zip) | ATLauncher (.zip) | Technic (.zip)
          </div>
          <div class="toolbar">
            <input type="text" id="modpackInput" class="mono" style="flex:1;" placeholder="Local .mrpack / .zip path or https:// URL..." onkeydown="if(event.key==='Enter')inspectModpack()" />
            <button class="btn btn-blue" onclick="inspectModpack()">Inspect</button>
          </div>
          <div class="panel" id="modpackPanel" style="flex:1;display:flex;flex-direction:column;gap:10px;">
            <div style="color:var(--muted);">Paste a modpack path or URL and click Inspect to view its Minecraft version &amp; loader.</div>
          </div>
        </section>

        <!-- View 5: System & Account -->
        <section class="view" id="view-system">
          <div class="toolbar">
            <button class="btn btn-primary" onclick="runAuth(false)">Sign In (Microsoft)</button>
            <button class="btn" onclick="runAuth(true)">Force Re-Auth</button>
            <button class="btn btn-ghost-danger" onclick="runLogout()">Logout</button>
            <button class="btn" onclick="clearCache('mods')">Clear Mods Cache</button>
            <button class="btn" onclick="clearCache('installers')">Clear Installers Cache</button>
            <button class="btn" onclick="loadDiagnostics()">Refresh</button>
          </div>
          <div class="panel" id="diagPanel" style="flex:1;display:flex;flex-direction:column;gap:8px;"></div>
        </section>
        <!-- View 6: Skins Picker & Library -->
        <section class="view" id="view-skins">
          <div style="display:flex;gap:14px;flex-wrap:wrap;align-items:stretch;">
            <div class="panel" style="display:flex;gap:14px;align-items:center;min-width:280px;">
              <canvas id="activeSkinCanvas" width="72" height="144" style="image-rendering:pixelated;background:var(--input);border:1px solid var(--border-hi);border-radius:8px;flex-shrink:0;"></canvas>
              <div style="display:flex;flex-direction:column;gap:6px;">
                <div class="mono" style="font-size:10px;color:var(--dim);">ACTIVE MOJANG SKIN</div>
                <div id="activeSkinUser" style="font-weight:700;font-size:15px;">Not signed in</div>
                <div id="activeSkinMeta" class="mono" style="font-size:11px;color:var(--muted);">Sign in on System tab to apply skins</div>
                <div style="display:flex;gap:6px;margin-top:4px;flex-wrap:wrap;">
                  <button class="btn btn-sm" onclick="loadSkins()">Refresh</button>
                  <button class="btn btn-sm btn-ghost-danger" onclick="resetActiveSkin()">Reset Default</button>
                </div>
              </div>
            </div>

            <div class="panel" style="flex:1;min-width:320px;display:flex;flex-direction:column;gap:8px;">
              <div class="mono" style="font-size:10px;color:var(--dim);">UPLOAD OR ADD SKIN</div>
              <div class="toolbar">
                <label class="mono" style="font-size:11px;color:var(--muted);">Model:</label>
                <select id="skinVariantSelect" class="mono">
                  <option value="classic">Classic (Steve)</option>
                  <option value="slim">Slim (Alex)</option>
                </select>
                <input type="text" id="skinNameInput" placeholder="Optional name..." style="width:150px;" />
                <input type="file" id="skinFileInput" accept=".png,image/png" style="display:none;" onchange="handleSkinFilePicked()" />
                <button class="btn btn-primary btn-sm" onclick="triggerSkinFile(false)">Upload File &amp; Apply</button>
                <button class="btn btn-sm" onclick="triggerSkinFile(true)">+ Save File to Library</button>
              </div>
              <div class="toolbar">
                <input type="text" id="skinUrlInput" class="mono" style="flex:1;" placeholder="Direct PNG skin URL (https://...)..." />
                <button class="btn btn-blue btn-sm" onclick="uploadSkinUrl(false)">Upload URL &amp; Apply</button>
                <button class="btn btn-sm" onclick="uploadSkinUrl(true)">+ Save URL</button>
              </div>
              <div class="toolbar">
                <input type="text" id="skinPlayerInput" class="mono" style="flex:1;" placeholder="Import any player's skin by Minecraft username..." onkeydown="if(event.key==='Enter')importPlayerSkin()" />
                <button class="btn btn-sm" onclick="importPlayerSkin()">+ Import Player Skin</button>
              </div>
            </div>
          </div>

          <div class="toolbar">
            <button class="btn btn-sm btn-on" id="skinSubLibBtn" onclick="switchSkinSubTab('library')">My Library</button>
            <button class="btn btn-sm" id="skinSubBrowseBtn" onclick="switchSkinSubTab('browse')">Browse Online Skins</button>
            <button class="btn btn-sm" id="skinSubEditorBtn" onclick="switchSkinSubTab('editor')">Skin Editor</button>
            <span class="mono" style="margin-left:auto;font-size:11px;color:var(--dim);">
              External:
              <a href="https://namemc.com/minecraft-skins" target="_blank" style="color:var(--cyan);">NameMC</a> |
              <a href="https://www.planetminecraft.com/skins/" target="_blank" style="color:var(--cyan);">PlanetMC</a> |
              <a href="https://www.minecraftskins.com/" target="_blank" style="color:var(--cyan);">Skindex</a> |
              <a href="https://skinmc.net/" target="_blank" style="color:var(--cyan);">SkinMC</a>
            </span>
          </div>

          <div class="panel" id="skinLibPanel" style="flex:1;min-height:0;overflow:auto;">
            <div class="mono" style="font-size:10px;color:var(--dim);margin-bottom:10px;" id="skinLibHeader">SKIN LIBRARY</div>
            <div class="profile-grid" id="skinLibraryGrid"></div>
          </div>

          <div class="panel" id="skinBrowsePanel" style="display:none;flex:1;min-height:0;flex-direction:column;gap:10px;overflow:hidden;">
            <div class="toolbar">
              <input type="text" id="skinBrowseQuery" style="flex:1;" placeholder="Search online skins (e.g. knight, anime, cyberpunk, fox, or a Minecraft username)..." onkeydown="if(event.key==='Enter')browseOnlineSkins(1)" />
              <select id="skinBrowseSource" class="mono" onchange="browseOnlineSkins(1)">
                <option value="all">All Sources</option>
                <option value="mineskin">MineSkin</option>
                <option value="skindex">The Skindex</option>
                <option value="mcskinsnet">MinecraftSkins.net</option>
                <option value="skinmc">SkinMC</option>
                <option value="player">Player Lookup</option>
              </select>
              <button class="btn btn-primary btn-sm" onclick="browseOnlineSkins(1)">Search</button>
              <button class="btn btn-sm mono" onclick="browseOnlineSkins(Math.max(1, skinBrowsePage - 1))">&lt;</button>
              <span class="mono" id="skinBrowsePageLbl" style="color:var(--muted);">P1</span>
              <button class="btn btn-sm mono" onclick="browseOnlineSkins(skinBrowsePage + 1)">&gt;</button>
            </div>
            <div id="skinBrowseWarns" class="mono" style="font-size:11px;color:var(--amber);"></div>
            <div style="flex:1;overflow:auto;">
              <div class="profile-grid" id="skinBrowseGrid">
                <div style="color:var(--muted);">Click <b>Search</b> (or leave blank to browse popular community skins from MineSkin, Skindex, MinecraftSkins.net, and SkinMC).</div>
              </div>
            </div>
          </div>
          <div class="panel" id="skinEditorPanel" style="display:none;flex:1;min-height:0;gap:14px;overflow:auto;">
            <div style="display:flex;gap:14px;align-items:flex-start;flex-wrap:wrap;width:100%;">
              <!-- Tools & Palette -->
              <div style="width:205px;display:flex;flex-direction:column;gap:8px;flex-shrink:0;">
                <div class="mono" style="font-size:10px;color:var(--dim);">TOOLS (Right-Click = Picker)</div>
                <div style="display:grid;grid-template-columns:1fr 1fr;gap:6px;">
                  <button class="btn btn-sm btn-on" id="edTool_brush" onclick="setEdTool('brush')">Brush</button>
                  <button class="btn btn-sm" id="edTool_eraser" onclick="setEdTool('eraser')">Eraser</button>
                  <button class="btn btn-sm" id="edTool_fill" onclick="setEdTool('fill')">Fill</button>
                  <button class="btn btn-sm" id="edTool_eyedrop" onclick="setEdTool('eyedrop')">Picker</button>
                </div>
                <button class="btn btn-sm mono btn-on" id="edMirrorBtn" onclick="edMirror=!edMirror;this.textContent='Mirror X: '+(edMirror?'ON':'OFF');this.classList.toggle('btn-on',edMirror);">Mirror X: ON</button>
                <button class="btn btn-sm mono btn-on" id="edGridBtn" onclick="edGrid=!edGrid;this.textContent='Grid: '+(edGrid?'ON':'OFF');this.classList.toggle('btn-on',edGrid);renderSkinEditorCanvas();">Grid: ON</button>
                <button class="btn btn-sm mono btn-on" id="edUvBtn" onclick="edUv=!edUv;this.textContent='UV Guide: '+(edUv?'ON':'OFF');this.classList.toggle('btn-on',edUv);renderSkinEditorCanvas();">UV Guide: ON</button>
                <div style="display:flex;gap:6px;">
                  <button class="btn btn-sm mono" style="flex:1;" onclick="edUndo()">Undo ^Z</button>
                  <button class="btn btn-sm mono" style="flex:1;" onclick="edRedo()">Redo ^Y</button>
                </div>
                <div class="mono" style="font-size:10px;color:var(--dim);margin-top:4px;">COLOR</div>
                <div style="display:flex;gap:6px;align-items:center;">
                  <input type="color" id="edColorPicker" value="#1bd96a" style="width:42px;height:30px;padding:0;border:1px solid var(--border);background:none;cursor:pointer;" oninput="setEdColor(this.value)" />
                  <input type="text" id="edColorHex" class="mono" value="#1BD96A" style="flex:1;" onchange="setEdColor(this.value)" />
                </div>
                <div id="edSwatches" style="display:grid;grid-template-columns:repeat(4,1fr);gap:5px;"></div>
              </div>

              <!-- 64x64 Interactive Pixel Canvas -->
              <div style="display:flex;flex-direction:column;gap:6px;align-items:center;">
                <div class="mono" style="font-size:10px;color:var(--dim);">64x64 TEXTURE CANVAS (Left-drag: Paint | Right-click: Eyedropper)</div>
                <canvas id="skinEditorCanvas" width="448" height="448" style="image-rendering:pixelated;border:1px solid var(--border-hi);border-radius:6px;cursor:crosshair;background:#181b23;"></canvas>
              </div>

              <!-- Live Preview & Save -->
              <div style="width:220px;display:flex;flex-direction:column;gap:8px;flex-shrink:0;">
                <div class="mono" style="font-size:10px;color:var(--dim);">LIVE PREVIEW (FRONT / BACK)</div>
                <div style="display:flex;gap:8px;">
                  <canvas id="edPreviewFront" width="96" height="192" style="image-rendering:pixelated;background:var(--input);border:1px solid var(--border-hi);border-radius:7px;"></canvas>
                  <canvas id="edPreviewBack" width="96" height="192" style="image-rendering:pixelated;background:var(--input);border:1px solid var(--border-hi);border-radius:7px;"></canvas>
                </div>
                <input type="text" id="edSkinName" value="Custom Skin" placeholder="Skin name" />
                <select id="edSkinVariant" class="mono" onchange="renderSkinEditorPreview()">
                  <option value="classic">Classic (Steve)</option>
                  <option value="slim">Slim (Alex)</option>
                </select>
                <div style="display:flex;gap:6px;">
                  <button class="btn btn-sm" style="flex:1;" onclick="edLoadStarter()">Starter</button>
                  <button class="btn btn-sm" style="flex:1;" onclick="edClearCanvas()">Blank</button>
                  <button class="btn btn-sm" style="flex:1;" onclick="edDownloadPng()">Export</button>
                </div>
                <button class="btn btn-blue btn-sm" onclick="edSaveSkin(false)">Save to Library</button>
                <button class="btn btn-primary btn-sm" onclick="edSaveSkin(true)">Save &amp; Apply to Mojang</button>
              </div>
            </div>
          </div>

        </section>
      </main>

      <!-- Resizable Bottom Dev Console Drawer -->
      <div class="splitter-h" id="consoleSplitter" title="Drag to resize console"></div>
      <section class="console-drawer" id="consoleDrawer">
        <div class="console-hdr mono">
          <span style="color:var(--accent);font-weight:700;">&gt;_ DEV CONSOLE</span>
          <span id="consoleMeta" style="color:var(--muted);"></span>
          <div style="margin-left:auto;display:flex;gap:6px;">
            <button class="btn btn-sm mono" id="consoleExpandBtn" onclick="toggleConsoleExpand()">Expand</button>
            <button class="btn btn-sm mono" onclick="clearConsole()">Clear</button>
          </div>
        </div>
        <div class="console-log mono" id="consoleLog"></div>
        <div class="console-input-bar">
          <span class="mono" style="color:var(--accent);font-weight:700;">mc&gt;</span>
          <input type="text" id="consoleInput" class="mono" disabled placeholder="Server console input (active when a Minecraft server is running)..." />
          <button class="btn btn-sm btn-on mono" id="consoleSendBtn" onclick="sendConsoleCmd()" disabled>Send</button>
        </div>
      </section>
    </div>
  </div>

  <footer class="statusline mono">
    <div class="mode-badge" id="modeBadge">NORMAL</div>
    <div class="status-seg" id="statusProf">no-profile</div>
    <div class="status-seg" id="statusMsg" style="flex:1;color:var(--text);">Ready.</div>
    <div class="status-right">Ctrl+K:Palette | 1-5:Tabs | `:Console</div>
  </footer>
</div>

<!-- Generic Modal Container -->
<div class="modal-backdrop" id="modalBackdrop" onclick="if(event.target===this)closeModal()">
  <div class="modal" id="modalBox">
    <div class="modal-hdr">
      <span id="modalTitle">Modal</span>
      <button class="btn btn-sm" onclick="closeModal()">Esc</button>
    </div>
    <div class="modal-body" id="modalBody"></div>
    <div class="modal-ftr" id="modalFooter"></div>
  </div>
</div>

<script>
const CONTENT_TYPES = ["auto","mod","plugin","resourcepack","shaderpack","datapack","modpack","combo"];
const SEARCH_SOURCES = ["auto","all","modrinth","curseforge","hangar","spiget","github"];
const SEARCH_SORTS = ["relevance","downloads","follows","updated","newest","name"];
const CLIENT_LOADERS = ["vanilla","fabric","forge","neoforge","quilt","custom"];
const SERVER_LOADERS = ["vanilla","fabric","forge","neoforge","spigot","paper","arclight","custom"];

let state = {
  version: "",
  profiles: {},
  active_profile: null,
  busy: false,
  current_task: "",
  has_process: false,
  is_server: false,
  pid: null,
  stop_requested: false,
  log_id: 0,
};
let curTab = "profiles";
let showRealIcons = localStorage.getItem("mcl_real_icons") !== "0";
let searchState = { type: "auto", source: "auto", sort: "downloads", page: 1, results: [] };
let modpackState = { source: "", info: null };
let consoleOpen = true;
let consoleExpanded = false;
let savedConsoleH = 195;
let cmdHistory = [];
let cmdHistIdx = -1;
let authToken = localStorage.getItem("mcl_web_token") || "";

function esc(s) {
  return String(s ?? "").replace(/&/g,"&amp;").replace(/</g,"&lt;").replace(/>/g,"&gt;").replace(/"/g,"&quot;");
}
function fmtCount(n) {
  n = Number(n || 0);
  if (n >= 1e9) return (n/1e9).toFixed(1) + "B";
  if (n >= 1e6) return (n/1e6).toFixed(1) + "M";
  if (n >= 1e3) return (n/1e3).toFixed(1) + "K";
  return String(Math.floor(n));
}
function setStatus(msg) {
  document.getElementById("statusMsg").textContent = msg;
}

async function api(path, body = null) {
  const opts = { headers: { "Content-Type": "application/json" } };
  if (authToken) opts.headers["X-MCL-Token"] = authToken;
  if (body !== null) {
    opts.method = "POST";
    opts.body = JSON.stringify(body);
  }
  const resp = await fetch(path, opts);
  if (resp.status === 401) {
    openTokenModal();
    throw new Error("Access token required.");
  }
  const data = await resp.json();
  if (!resp.ok || data.error) {
    throw new Error(data.error || ("HTTP " + resp.status));
  }
  return data;
}

function switchTab(tab) {
  curTab = tab;
  document.querySelectorAll(".nav-btn").forEach(b => b.classList.toggle("active", b.dataset.tab === tab));
  document.querySelectorAll(".view").forEach(v => v.classList.toggle("active", v.id === "view-" + tab));
  const titles = { profiles: "Profiles", discover: "Discover", library: "Library", modpacks: "Modpacks", system: "System & Account", skins: "Skins & Library" };
  document.getElementById("topTitle").textContent = titles[tab] || tab;
  if (tab === "library") loadInstalled();
  if (tab === "system") loadDiagnostics();
  if (tab === "skins") loadSkins();
}

function toggleRealIcons() {
  showRealIcons = !showRealIcons;
  localStorage.setItem("mcl_real_icons", showRealIcons ? "1" : "0");
  updateIconsBtn();
  renderSearchResults();
  setStatus("Real icons: " + (showRealIcons ? "ON" : "OFF"));
}
function updateIconsBtn() {
  const b = document.getElementById("iconsToggleBtn");
  b.textContent = "Icons: " + (showRealIcons ? "ON" : "OFF");
  b.classList.toggle("btn-on", showRealIcons);
}

/* ---------- Polling & State Sync ---------- */
async function pollState() {
  try {
    const data = await api("/api/state?since=" + state.log_id);
    const profilesChanged = JSON.stringify(data.profiles) !== JSON.stringify(state.profiles) || data.active_profile !== state.active_profile;
    state.version = data.version || state.version;
    state.profiles = data.profiles || {};
    state.active_profile = data.active_profile;
    state.busy = !!data.busy;
    state.current_task = data.current_task || "";
    state.has_process = !!data.has_process;
    state.is_server = !!data.is_server;
    state.pid = data.pid;
    state.stop_requested = !!data.stop_requested;
    state.log_id = data.next_log_id ?? state.log_id;

    document.getElementById("brandVer").textContent = "v" + state.version + " // web";
    updateLiveChrome();
    if (profilesChanged) {
      renderProfiles();
      if (!document.getElementById("filterMc").value && state.active_profile && state.profiles[state.active_profile]) {
        syncSearchToActive(false);
      }
    }
    if (data.new_logs && data.new_logs.length) {
      appendLogs(data.new_logs);
    }
  } catch (e) {
    // Keep polling quietly on transient disconnects
  }
}

function updateLiveChrome() {
  const bp = document.getElementById("busyPill");
  bp.classList.toggle("show", state.busy);
  if (state.busy) bp.textContent = "Working: " + (state.current_task || "task");

  const stopBtn = document.getElementById("stopBtn");
  stopBtn.disabled = !(state.has_process || state.busy);
  stopBtn.textContent = (state.stop_requested && state.has_process) ? "Force Kill" : "Stop";

  const launchBtn = document.getElementById("launchBtn");
  launchBtn.disabled = !state.active_profile || state.busy;

  const dock = document.getElementById("activeDock");
  const dot = document.getElementById("dockDot");
  const dState = document.getElementById("dockState");
  dock.classList.toggle("running", state.has_process);
  dot.className = "dot" + (state.has_process ? " running" : (state.busy ? " busy" : ""));
  dState.textContent = state.has_process ? "RUNNING" : (state.busy ? "BUSY" : "ACTIVE INSTANCE");

  const prof = state.active_profile ? state.profiles[state.active_profile] : null;
  document.getElementById("dockName").textContent = prof ? state.active_profile : "No profile";
  document.getElementById("dockMeta").textContent = prof ? `${prof.loader || "?"} ${prof.mc_version || "?"}` : "Create one to start";

  const mb = document.getElementById("modeBadge");
  mb.textContent = state.has_process ? "RUNNING" : "NORMAL";
  mb.classList.toggle("running", state.has_process);
  document.getElementById("statusProf").textContent = prof ? `${state.active_profile} (${prof.loader}/${prof.mc_version})` : "no-profile";

  const conIn = document.getElementById("consoleInput");
  const conBtn = document.getElementById("consoleSendBtn");
  const srvLive = state.has_process && state.is_server;
  conIn.disabled = !srvLive;
  conBtn.disabled = !srvLive;
  document.getElementById("consoleMeta").textContent = srvLive
    ? `(SERVER PID ${state.pid} — stdin live)`
    : (state.pid ? `(CLIENT PID ${state.pid})` : "");
}

function appendLogs(lines) {
  const el = document.getElementById("consoleLog");
  const atBottom = (el.scrollHeight - el.scrollTop - el.clientHeight) < 40;
  for (const ln of lines) {
    const div = document.createElement("div");
    if (ln.includes("[ERROR]") || ln.includes("Traceback")) div.className = "log-err";
    else if (ln.includes("[WARN]")) div.className = "log-warn";
    else if (ln.startsWith("> ")) div.className = "log-cmd";
    else if (/\\[(AUTH|TUNNEL|PORT-FWD|INSTALL|COMBO)\\]/.test(ln)) div.className = "log-info";
    else if (/\\[(HTTP|DOWNLOAD|MODS-CACHE|META)\\]/.test(ln)) div.className = "log-dim";
    div.textContent = ln;
    el.appendChild(div);
  }
  while (el.childNodes.length > 800) el.removeChild(el.firstChild);
  if (atBottom) el.scrollTop = el.scrollHeight;
}

/* ---------- Profiles ---------- */
function renderProfiles() {
  const names = Object.keys(state.profiles).sort();
  document.getElementById("profCountLabel").textContent = `${names.length} instance(s)`;
  const grid = document.getElementById("profileGrid");
  if (!names.length) {
    grid.innerHTML = `<div style="color:var(--muted);">No profiles yet. Click <b>+ New Profile</b> to create a client or server instance.</div>`;
  } else {
    grid.innerHTML = names.map(nm => {
      const p = state.profiles[nm];
      const isSel = nm === state.active_profile;
      const sideCls = p.server ? "srv" : "cli";
      const sideTxt = p.server ? "SRV" : "CLI";
      const badge = (p.loader || "mc").slice(0, 2).toUpperCase();
      return `
        <div class="pcard ${isSel ? "selected" : ""}" onclick="selectProfile('${esc(nm)}')" ondblclick="selectAndLaunch('${esc(nm)}')">
          <div class="pcard-top">
            <div class="tile-icon mono" style="color:var(--accent);">${esc(badge)}</div>
            <div style="min-width:0;flex:1;">
              <div style="font-weight:700;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;">${esc(nm)}</div>
              <div style="display:flex;gap:5px;margin-top:4px;flex-wrap:wrap;">
                <span class="pill mono ${sideCls}">${sideTxt}</span>
                <span class="pill mono">${esc(p.loader || "?")} ${esc(p.mc_version || "?")}</span>
              </div>
            </div>
          </div>
          <div style="display:flex;justify-content:space-between;align-items:center;margin-top:4px;">
            <span class="mono" style="font-size:11px;color:var(--dim);">RAM ${esc(p.min_mem || "512M")}-${esc(p.max_mem || "2G")}</span>
            <button class="btn btn-sm btn-primary" onclick="event.stopPropagation();selectAndLaunch('${esc(nm)}')">Play</button>
          </div>
        </div>`;
    }).join("");
  }
  renderInspector();
}

function renderInspector() {
  const box = document.getElementById("profileInspector");
  const nm = state.active_profile;
  const p = nm ? state.profiles[nm] : null;
  if (!p) {
    box.innerHTML = `<div class="mono" style="font-size:10px;color:var(--dim);">INSTANCE INSPECTOR</div><div style="color:var(--muted);">Select a profile card to inspect settings.</div>`;
    return;
  }
  const toggles = p.server ? `
    <button class="btn btn-sm mono ${p.port_forward ? "btn-on" : ""}" onclick="toggleProfileOpt('port_forward')">UPnP Port Forward: ${p.port_forward ? "ON" : "OFF"}</button>
    <button class="btn btn-sm mono ${p.tunnel ? "btn-on" : ""}" onclick="toggleProfileOpt('tunnel')">Port Tunnel: ${esc(p.tunnel || "OFF")}</button>
    <button class="btn btn-sm mono ${p.accept_eula ? "btn-on" : ""}" onclick="toggleProfileOpt('accept_eula')">Auto-Accept EULA: ${p.accept_eula ? "ON" : "Prompt"}</button>
  ` : `
    <button class="btn btn-sm mono" onclick="openOfflineModal()">Auth: ${p.offline ? ("Offline (" + esc(p.offline) + ")") : "Microsoft Account"}</button>
  `;
  box.innerHTML = `
    <div class="mono" style="font-size:10px;color:var(--dim);">INSTANCE INSPECTOR</div>
    <div style="font-size:16px;font-weight:700;">${esc(nm)}</div>
    <div class="mono" style="font-size:11px;color:${p.server ? "var(--cyan)" : "var(--accent)"};">${p.server ? "Dedicated Server" : "Game Client"}</div>
    <hr style="border:0;border-top:1px solid var(--border);width:100%;" />
    <div class="kv-row mono"><span class="kv-k">Loader</span><span class="kv-v">${esc(p.loader || "?")}</span></div>
    <div class="kv-row mono"><span class="kv-k">MC Ver</span><span class="kv-v">${esc(p.mc_version || "?")}</span></div>
    <div class="kv-row mono"><span class="kv-k">Memory</span><span class="kv-v">${esc(p.min_mem || "512M")} - ${esc(p.max_mem || "2G")}</span></div>
    <div class="kv-row mono"><span class="kv-k">Folder</span><span class="kv-v">${esc(p.dir || "")}</span></div>
    <hr style="border:0;border-top:1px solid var(--border);width:100%;" />
    <div style="display:flex;flex-direction:column;gap:6px;">${toggles}</div>
    <div style="display:flex;gap:6px;margin-top:8px;">
      <button class="btn btn-sm" style="flex:1;" onclick="openProfileModal(true)">Edit</button>
      <button class="btn btn-sm btn-ghost-danger" style="flex:1;" onclick="confirmDeleteProfile('${esc(nm)}')">Delete</button>
    </div>`;
}

async function selectProfile(name) {
  try {
    await api("/api/profiles/select", { name });
    state.active_profile = name;
    renderProfiles();
    syncSearchToActive(false);
  } catch (e) { setStatus("Error: " + e.message); }
}

async function selectAndLaunch(name) {
  await selectProfile(name);
  await launchActive(false);
}

async function toggleProfileOpt(field) {
  try {
    await api("/api/profiles/toggle", { name: state.active_profile, field });
    await pollState();
  } catch (e) { setStatus("Error: " + e.message); }
}

async function launchActive(acceptEulaOverride) {
  try {
    const res = await api("/api/launch", { accept_eula_override: !!acceptEulaOverride });
    if (res.eula_required) {
      openEulaModal(res.profile_name, res.eula_path);
      return;
    }
    setStatus(res.message || "Launching...");
    if (!consoleOpen) toggleConsole();
    await pollState();
  } catch (e) { setStatus("Launch error: " + e.message); }
}

async function stopActive() {
  try {
    const res = await api("/api/stop", {});
    setStatus(res.message || "Stop requested.");
    await pollState();
  } catch (e) { setStatus("Stop error: " + e.message); }
}

/* ---------- Discover / Search ---------- */
function renderFacets() {
  const mk = (id, list, cur, key) => {
    document.getElementById(id).innerHTML = list.map(v =>
      `<button class="chip mono ${v === cur ? "on" : ""}" onclick="setFacet('${key}','${v}')">${esc(v)}</button>`
    ).join("");
  };
  mk("facetType", CONTENT_TYPES, searchState.type, "type");
  mk("facetSource", SEARCH_SOURCES, searchState.source, "source");
  mk("facetSort", SEARCH_SORTS, searchState.sort, "sort");
}
function setFacet(key, val) {
  searchState[key] = val;
  renderFacets();
  runSearch(1);
}
function syncSearchToActive(trigger = true) {
  const p = state.active_profile ? state.profiles[state.active_profile] : null;
  if (p) {
    document.getElementById("filterMc").value = p.mc_version || "";
    document.getElementById("filterLoader").value = p.loader || "";
  }
  if (trigger) runSearch(1);
}
function changeSearchPage(delta) {
  const next = Math.max(1, searchState.page + delta);
  if (next !== searchState.page) runSearch(next);
}

async function runSearch(page = 1) {
  searchState.page = page;
  document.getElementById("searchPageLbl").textContent = "P" + page;
  setStatus("Searching...");
  try {
    const res = await api("/api/search", {
      query: document.getElementById("searchQuery").value,
      content_type: searchState.type,
      sources: searchState.source,
      sort: searchState.sort,
      mc_version: document.getElementById("filterMc").value.trim() || null,
      loader: document.getElementById("filterLoader").value.trim().toLowerCase() || null,
      page,
    });
    searchState.results = res.results || [];
    renderSearchResults(res.warnings || []);
    setStatus(`Found ${searchState.results.length} result(s) on page ${page}.`);
  } catch (e) { setStatus("Search error: " + e.message); }
}

function renderSearchResults(warnings = []) {
  const box = document.getElementById("searchResults");
  let html = "";
  for (const w of warnings) {
    html += `<div class="mono" style="color:var(--amber);font-size:11px;">[WARN] ${esc(w)}</div>`;
  }
  if (!searchState.results.length) {
    box.innerHTML = html + `<div style="color:var(--muted);">No results found.</div>`;
    return;
  }
  const srcCode = { modrinth: "M", curseforge: "CF", hangar: "H", spiget: "SP", github: "GH" };
  html += searchState.results.map((it, idx) => {
    const dl = it.source === "github" ? (`★${fmtCount(it.follows)} stars`) : (`${fmtCount(it.downloads)} DL`);
    const iconHtml = (showRealIcons && it.icon_url)
      ? `<img src="${esc(it.icon_url)}" alt="" onerror="this.remove()" />`
      : `<span>${esc(srcCode[it.source] || "?")}</span>`;
    return `
      <div class="rcard">
        <div class="tile-icon mono" style="color:var(--accent);">${iconHtml}</div>
        <div class="rcard-body">
          <div class="rcard-title"><span>${esc(it.title)}</span><span class="rcard-author">by ${esc(it.author)}</span></div>
          <div class="rcard-desc">${esc(it.description || "")}</div>
          <div class="rcard-meta mono">
            <span class="pill">${esc(it.source)}</span>
            <span class="pill">${esc(it.content_type)}</span>
            <span>${esc(dl)}</span>
            <span>upd ${esc(it.updated_str || "-")}</span>
          </div>
        </div>
        <div class="rcard-actions">
          <button class="btn btn-sm" onclick="inspectItem(${idx})">Info</button>
          <button class="btn btn-sm btn-primary" onclick="installSpec('${esc(it.install_spec)}','${esc(it.content_type || searchState.type)}')">Install</button>
        </div>
      </div>`;
  }).join("");
  box.innerHTML = html;
}

async function inspectItem(idx) {
  const it = searchState.results[idx];
  if (!it) return;
  setStatus("Loading project info...");
  try {
    const info = await api("/api/info", { spec: it.install_spec });
    openProjectInfoModal(info, it.content_type || searchState.type);
    setStatus("Inspecting " + (info.title || it.title));
  } catch (e) { setStatus("Info error: " + e.message); }
}

async function installSpec(spec, contentType = "auto") {
  try {
    const res = await api("/api/install", {
      spec,
      content_type: contentType,
      mc_version: document.getElementById("filterMc").value.trim() || null,
      loader: document.getElementById("filterLoader").value.trim().toLowerCase() || null,
    });
    setStatus(res.message || ("Installing " + spec + "..."));
    if (!consoleOpen) toggleConsole();
  } catch (e) { setStatus("Install error: " + e.message); }
}

/* ---------- Library (Installed) ---------- */
async function loadInstalled() {
  try {
    const res = await api("/api/installed");
    document.getElementById("instDirLabel").textContent = `${res.items.length} item(s) in ${res.dir}`;
    const box = document.getElementById("installedList");
    if (!res.items.length) {
      box.innerHTML = `<div style="color:var(--muted);">No tracked content installed in this profile yet.</div>`;
      return;
    }
    box.innerHTML = res.items.map(e => `
      <div class="item-row">
        <span class="pill mono">${esc(e.content_type || "?")}</span>
        <div style="flex:1;min-width:0;">
          <div style="font-weight:700;">${esc(e.title || "?")} <span class="mono" style="color:var(--muted);font-weight:400;">(${esc(e.version || "?")})</span></div>
          <div class="mono" style="font-size:11px;color:var(--dim);overflow:hidden;text-overflow:ellipsis;">${esc(e.key || "")} -&gt; ${esc((e.files || []).join(", "))}</div>
        </div>
        <button class="btn btn-sm btn-ghost-danger" onclick="confirmUninstall('${esc(e.key || e.title)}','${esc(e.title || e.key)}')">Remove</button>
      </div>`).join("");
  } catch (e) { setStatus("Library error: " + e.message); }
}

/* ---------- Modpacks ---------- */
async function inspectModpack() {
  const src = document.getElementById("modpackInput").value.trim();
  if (!src) return;
  setStatus("Inspecting modpack...");
  try {
    const info = await api("/api/modpack/inspect", { source: src });
    modpackState = { source: src, info };
    document.getElementById("modpackPanel").innerHTML = `
      <div class="kv-row mono"><span class="kv-k">Format</span><span class="kv-v">${esc(info.format_label || info.format)}</span></div>
      <div class="kv-row mono"><span class="kv-k">Name</span><span class="kv-v">${esc(info.name)} ${esc(info.version_id || "")}</span></div>
      <div class="kv-row mono"><span class="kv-k">Minecraft</span><span class="kv-v">${esc(info.mc_version || "unknown")}</span></div>
      <div class="kv-row mono"><span class="kv-k">Loader</span><span class="kv-v">${esc(info.loader || "unknown")} (${esc(info.loader_version || "latest")})</span></div>
      <div style="display:flex;gap:8px;margin-top:10px;">
        <button class="btn btn-blue" onclick="installModpack(false)">Install into Active Profile</button>
        <button class="btn btn-primary" onclick="openCreateModpackProfileModal()">Create New Profile &amp; Install</button>
      </div>`;
    setStatus("Inspected " + info.name);
  } catch (e) { setStatus("Modpack error: " + e.message); }
}

async function installModpack(createNew, newName = "") {
  try {
    const res = await api("/api/modpack/install", { source: modpackState.source, create_new: !!createNew, profile_name: newName });
    setStatus(res.message || "Installing modpack...");
    if (!consoleOpen) toggleConsole();
  } catch (e) { setStatus("Modpack install error: " + e.message); }
}

/* ---------- System & Account ---------- */
async function loadDiagnostics() {
  try {
    const res = await api("/api/diagnostics");
    document.getElementById("diagPanel").innerHTML = (res.rows || []).map(([k, v]) => `
      <div class="kv-row mono" style="padding:4px 0;border-bottom:1px solid #242934;">
        <span style="color:var(--cyan);font-weight:600;">${esc(k)}</span>
        <span style="color:var(--text);">${esc(v)}</span>
      </div>`).join("");
  } catch (e) { setStatus("Diagnostics error: " + e.message); }
}
async function runAuth(force) {
  try {
    const res = await api("/api/auth/login", { force: !!force });
    setStatus(res.message || "Check Dev Console & browser for Microsoft sign-in.");
    if (!consoleOpen) toggleConsole();
  } catch (e) { setStatus("Auth error: " + e.message); }
}
async function runLogout() {
  try {
    const res = await api("/api/auth/logout", {});
    setStatus(res.message || "Logged out.");
    loadDiagnostics();
  } catch (e) { setStatus("Logout error: " + e.message); }
}
async function clearCache(target) {
  openConfirmModal("Clear Cache", `Delete cached files in '${target}' cache?`, async () => {
    const res = await api("/api/cache/clear", { target });
    setStatus(res.message || "Cache cleared.");
    loadDiagnostics();
  });
}

/* ---------- Console ---------- */
function toggleConsole() {
  consoleOpen = !consoleOpen;
  document.getElementById("consoleDrawer").classList.toggle("hidden", !consoleOpen);
  document.getElementById("consoleSplitter").style.display = consoleOpen ? "block" : "none";
  document.getElementById("consoleToggleBtn").textContent = "Console [`] " + (consoleOpen ? "ON" : "OFF");
}
function toggleConsoleExpand() {
  const root = document.documentElement;
  if (!consoleExpanded) {
    savedConsoleH = document.getElementById("consoleDrawer").offsetHeight || 195;
    root.style.setProperty("--console-h", Math.round(window.innerHeight * 0.65) + "px");
    consoleExpanded = true;
    document.getElementById("consoleExpandBtn").textContent = "Restore";
  } else {
    root.style.setProperty("--console-h", savedConsoleH + "px");
    consoleExpanded = false;
    document.getElementById("consoleExpandBtn").textContent = "Expand";
  }
}
async function clearConsole() {
  document.getElementById("consoleLog").innerHTML = "";
  try { await api("/api/console/clear", {}); } catch (e) {}
}
async function sendConsoleCmd() {
  const inp = document.getElementById("consoleInput");
  const cmd = inp.value.trim();
  if (!cmd) return;
  try {
    await api("/api/console/send", { command: cmd });
    cmdHistory.push(cmd);
    cmdHistIdx = -1;
    inp.value = "";
  } catch (e) { setStatus("Console error: " + e.message); }
}

/* ---------- Modals ---------- */
function openModal(title, bodyHtml, footerHtml, wide = false) {
  document.getElementById("modalTitle").textContent = title;
  document.getElementById("modalBody").innerHTML = bodyHtml;
  document.getElementById("modalFooter").innerHTML = footerHtml;
  document.getElementById("modalBox").classList.toggle("wide", !!wide);
  document.getElementById("modalBackdrop").classList.add("open");
}
function closeModal() {
  document.getElementById("modalBackdrop").classList.remove("open");
}

function openConfirmModal(title, msg, onConfirm) {
  window._confirmCb = async () => { closeModal(); await onConfirm(); };
  openModal(title, `<div>${esc(msg)}</div>`,
    `<button class="btn" onclick="closeModal()">Cancel</button><button class="btn btn-danger" onclick="window._confirmCb()">Confirm</button>`);
}

function openEulaModal(profileName, eulaPath) {
  openModal("Accept Minecraft Server EULA", `
    <div>To launch server <b>${esc(profileName)}</b>, you must agree to Mojang's Minecraft EULA:</div>
    <div><a href="https://aka.ms/MinecraftEULA" target="_blank" style="color:var(--cyan);font-weight:700;">https://aka.ms/MinecraftEULA</a></div>
    <div style="color:var(--muted);font-size:12px;">Clicking <b>Accept &amp; Launch</b> writes <code>eula=true</code> to:</div>
    <div class="mono" style="background:var(--input);padding:8px;border-radius:6px;font-size:11px;">${esc(eulaPath)}</div>
  `, `
    <button class="btn" onclick="closeModal()">Decline</button>
    <button class="btn btn-primary" onclick="closeModal();launchActive(true)">Accept &amp; Launch</button>
  `);
}

function openProfileModal(edit) {
  const existing = (edit && state.active_profile) ? state.profiles[state.active_profile] : null;
  const isSrv = existing ? !!existing.server : false;
  const loaders = isSrv ? SERVER_LOADERS : CLIENT_LOADERS;
  const curLoader = existing ? (existing.loader || loaders[0]) : "fabric";
  openModal(edit ? "Edit Profile" : "Create New Profile", `
    <div class="form-grid">
      <label>Profile Name</label><input type="text" id="pfName" value="${esc(edit ? state.active_profile : "")}" placeholder="e.g. survival" />
      <label>Side</label>
      <select id="pfSide" onchange="syncProfileModalLoaders()">
        <option value="client" ${!isSrv ? "selected" : ""}>Client</option>
        <option value="server" ${isSrv ? "selected" : ""}>Server</option>
      </select>
      <label>Loader</label><select id="pfLoader">${loaders.map(l => `<option value="${l}" ${l===curLoader?"selected":""}>${l}</option>`).join("")}</select>
      <label>MC Version</label><input type="text" id="pfMc" class="mono" value="${esc(existing ? existing.mc_version : "1.21.11")}" />
      <label>Max RAM</label><input type="text" id="pfMem" class="mono" value="${esc(existing ? (existing.max_mem || "2G") : "2G")}" />
      <label>Directory</label><input type="text" id="pfDir" class="mono" value="${esc(existing ? existing.dir : "")}" placeholder="(leave blank for auto folder)" />
      <label>Custom Path</label><input type="text" id="pfCustom" class="mono" value="${esc(existing ? (existing.custom_path || "") : "")}" placeholder="(only when loader = custom)" />
    </div>
  `, `
    <button class="btn" onclick="closeModal()">Cancel</button>
    <button class="btn btn-primary" onclick="saveProfileModal(${!!edit},'${esc(edit ? state.active_profile : "")}')">Save</button>
  `);
}

function syncProfileModalLoaders() {
  const isSrv = document.getElementById("pfSide").value === "server";
  const loaders = isSrv ? SERVER_LOADERS : CLIENT_LOADERS;
  document.getElementById("pfLoader").innerHTML = loaders.map(l => `<option value="${l}">${l}</option>`).join("");
}

async function saveProfileModal(edit, origName) {
  try {
    await api("/api/profiles/save", {
      edit,
      orig_name: origName || null,
      name: document.getElementById("pfName").value.trim(),
      server: document.getElementById("pfSide").value === "server",
      loader: document.getElementById("pfLoader").value,
      mc_version: document.getElementById("pfMc").value.trim(),
      max_mem: document.getElementById("pfMem").value.trim(),
      dir: document.getElementById("pfDir").value.trim(),
      custom_path: document.getElementById("pfCustom").value.trim(),
    });
    closeModal();
    await pollState();
    setStatus("Saved profile.");
  } catch (e) { setStatus("Save error: " + e.message); }
}

function confirmDeleteProfile(name) {
  openConfirmModal("Delete Profile", `Remove saved profile '${name}' from launcher list? (Files on disk are kept)`, async () => {
    await api("/api/profiles/delete", { name });
    await pollState();
    setStatus("Removed profile " + name);
  });
}

function openOfflineModal() {
  const p = state.profiles[state.active_profile];
  openModal("Client Authentication", `
    <div style="color:var(--muted);">Enter an offline username, or leave blank to use Microsoft Account sign-in.</div>
    <input type="text" id="offUserInput" value="${esc(p?.offline || "")}" placeholder="Offline username (blank = Microsoft)" />
  `, `
    <button class="btn" onclick="closeModal()">Cancel</button>
    <button class="btn btn-primary" onclick="saveOfflineUser()">Save</button>
  `);
}
async function saveOfflineUser() {
  const val = document.getElementById("offUserInput").value.trim();
  await api("/api/profiles/toggle", { name: state.active_profile, field: "offline", value: val });
  closeModal();
  await pollState();
}

function openInstallSpecModal() {
  openModal("Install Content by Spec", `
    <div style="color:var(--muted);">Examples: <code>modrinth:sodium</code>, <code>curseforge:jei</code>, <code>hangar:ViaVersion</code>, <code>github:owner/repo</code>, or a direct URL.</div>
    <input type="text" id="specInput" class="mono" placeholder="modrinth:sodium" />
  `, `
    <button class="btn" onclick="closeModal()">Cancel</button>
    <button class="btn btn-primary" onclick="const v=document.getElementById('specInput').value.trim();if(v){closeModal();installSpec(v);}">Install</button>
  `);
}

function confirmUninstall(key, title) {
  openConfirmModal("Uninstall Content", `Delete installed files for '${title}'?`, async () => {
    await api("/api/uninstall", { query: key });
    loadInstalled();
    setStatus("Uninstalled " + title);
  });
}

function openCreateModpackProfileModal() {
  const def = modpackState.info?.name || "modpack";
  openModal("Create Profile from Modpack", `
    <input type="text" id="mpProfName" value="${esc(def)}" placeholder="Profile name" />
  `, `
    <button class="btn" onclick="closeModal()">Cancel</button>
    <button class="btn btn-primary" onclick="const n=document.getElementById('mpProfName').value.trim();if(n){closeModal();installModpack(true,n);}">Create &amp; Install</button>
  `);
}

function openProjectInfoModal(info, ctype) {
  const maker = info.author || (info.creators && info.creators[0]) || "unknown";
  const vers = info.recent_versions || [];
  const iconHtml = (showRealIcons && info.icon_url)
    ? `<img src="${esc(info.icon_url)}" style="width:48px;height:48px;border-radius:8px;border:1px solid var(--border-hi);" />` : "";
  const versHtml = vers.length ? vers.slice(0, 15).map(v => `
    <div class="item-row">
      <div style="flex:1;min-width:0;">
        <div class="mono" style="font-weight:700;">${esc(v.version || "?")} <span style="color:var(--muted);font-weight:400;">[${esc(v.version_type || "release")}]</span></div>
        <div class="mono" style="font-size:11px;color:var(--dim);">loaders: ${esc((v.loaders||[]).join(", ")||"-")} | mc: ${esc((v.mc||[]).slice(-4).join(", ")||"-")} | ${esc(v.date||"-")}</div>
      </div>
      <button class="btn btn-sm btn-primary" onclick="closeModal();installSpec('${esc(v.install_spec || info.install_spec)}','${esc(ctype)}')">Install</button>
    </div>`).join("") : `<div style="color:var(--muted);">No version list available for this source.</div>`;

  openModal(`${info.title || "?"} by ${maker}`, `
    <div style="display:flex;gap:12px;align-items:center;">
      ${iconHtml}
      <div>
        <div class="mono" style="color:var(--accent);font-size:12px;">[${esc(info.source)}] ${fmtCount(info.downloads)} DL | ${fmtCount(info.follows)} follows | Updated ${esc(info.updated || "-")}</div>
        <div style="color:var(--muted);margin-top:4px;">${esc(info.description || "")}</div>
      </div>
    </div>
    <div style="display:flex;gap:8px;flex-wrap:wrap;" class="mono">
      <span class="pill">License: ${esc(info.license || "-")}</span>
      <span class="pill">Loaders: ${esc((info.loaders||[]).join(", ") || "-")}</span>
      ${info.url ? `<a class="btn btn-sm" href="${esc(info.url)}" target="_blank">Open Page</a>` : ""}
    </div>
    <div style="font-weight:700;margin-top:6px;">Recent Versions</div>
    <div style="display:flex;flex-direction:column;gap:6px;">${versHtml}</div>
  `, `
    <button class="btn" onclick="closeModal()">Close</button>
    <button class="btn btn-primary" onclick="closeModal();installSpec('${esc(info.install_spec)}','${esc(ctype)}')">Install Latest</button>
  `, true);
}

function openTokenModal() {
  openModal("WebUI Access Token Required", `
    <div style="color:var(--muted);">This WebUI server was started with <code>--token</code>. Enter the access token to connect:</div>
    <input type="password" id="webTokInput" placeholder="Access token" />
  `, `
    <button class="btn btn-primary" onclick="authToken=document.getElementById('webTokInput').value.trim();localStorage.setItem('mcl_web_token',authToken);closeModal();pollState();">Connect</button>
  `);
}

function openPalette() {
  const cmds = [
    { label: "Launch Active Profile", tag: "ACTION", fn: () => launchActive(false) },
    { label: "Stop / Force Kill Process", tag: "ACTION", fn: () => stopActive() },
    { label: "Create New Profile", tag: "PROFILE", fn: () => openProfileModal(false) },
    { label: "Toggle Real Icons", tag: "VIEW", fn: () => toggleRealIcons() },
    { label: "Toggle Dev Console", tag: "VIEW", fn: () => toggleConsole() },
    { label: "Go to Profiles", tag: "NAV | 1", fn: () => switchTab("profiles") },
    { label: "Go to Discover (Search)", tag: "NAV | 2", fn: () => switchTab("discover") },
    { label: "Go to Library (Installed)", tag: "NAV | 3", fn: () => switchTab("library") },
    { label: "Go to Modpacks", tag: "NAV | 4", fn: () => switchTab("modpacks") },
    { label: "Go to System & Account", tag: "NAV | 5", fn: () => switchTab("system") },
    { label: "Go to Skins & Library", tag: "NAV | 6", fn: () => switchTab("skins") },
  ];
  for (const nm of Object.keys(state.profiles).sort()) {
    cmds.push({ label: "Launch Profile: " + nm, tag: "PROFILE", fn: () => selectAndLaunch(nm) });
  }
  window._palCmds = cmds;
  openModal("Command Palette", `
    <input type="text" id="palQuery" class="mono" placeholder="Type a command or profile..." oninput="filterPalette()" />
    <div class="palette-list" id="palList"></div>
  `, `<button class="btn" onclick="closeModal()">Close</button>`);
  filterPalette();
  setTimeout(() => document.getElementById("palQuery")?.focus(), 20);
}
function filterPalette() {
  const q = (document.getElementById("palQuery")?.value || "").trim().toLowerCase();
  const list = (window._palCmds || []).filter(c => (c.label + " " + c.tag).toLowerCase().includes(q));
  window._palFiltered = list;
  document.getElementById("palList").innerHTML = list.map((c, i) => `
    <div class="pal-item ${i===0?"sel":""}" onclick="closeModal();window._palFiltered[${i}].fn()">
      <span>${esc(c.label)}</span><span class="mono" style="font-size:11px;color:var(--dim);">${esc(c.tag)}</span>
    </div>`).join("") || `<div style="color:var(--dim);padding:8px;">No matching commands.</div>`;
}

/* ---------- Resizable Splitters & Shortcuts ---------- */
function initSplitters() {
  const railSp = document.getElementById("railSplitter");
  railSp.addEventListener("mousedown", e => {
    e.preventDefault();
    railSp.classList.add("dragging");
    const onMove = ev => {
      const w = Math.max(165, Math.min(380, ev.clientX));
      document.documentElement.style.setProperty("--rail-w", w + "px");
    };
    const onUp = () => {
      railSp.classList.remove("dragging");
      window.removeEventListener("mousemove", onMove);
      window.removeEventListener("mouseup", onUp);
    };
    window.addEventListener("mousemove", onMove);
    window.addEventListener("mouseup", onUp);
  });

  const conSp = document.getElementById("consoleSplitter");
  conSp.addEventListener("mousedown", e => {
    e.preventDefault();
    conSp.classList.add("dragging");
    const onMove = ev => {
      const h = Math.max(92, Math.min(window.innerHeight - 160, window.innerHeight - ev.clientY - 24));
      document.documentElement.style.setProperty("--console-h", h + "px");
      consoleExpanded = false;
      document.getElementById("consoleExpandBtn").textContent = "Expand";
    };
    const onUp = () => {
      conSp.classList.remove("dragging");
      window.removeEventListener("mousemove", onMove);
      window.removeEventListener("mouseup", onUp);
    };
    window.addEventListener("mousemove", onMove);
    window.addEventListener("mouseup", onUp);
  });
}

document.addEventListener("keydown", e => {
  if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === "k") {
    e.preventDefault();
    openPalette();
    return;
  }
  if (e.key === "Escape") { closeModal(); return; }
  const tag = (document.activeElement?.tagName || "").toLowerCase();
  if (tag === "input" || tag === "textarea" || tag === "select") return;
  if (e.key === "`") { toggleConsole(); return; }
  const tabMap = { "1": "profiles", "2": "discover", "3": "library", "4": "modpacks", "5": "system", "6": "skins" };
  if (tabMap[e.key]) switchTab(tabMap[e.key]);
});

document.getElementById("consoleInput").addEventListener("keydown", e => {
  if (e.key === "Enter") { sendConsoleCmd(); }
  else if (e.key === "ArrowUp" && cmdHistory.length) {
    e.preventDefault();
    cmdHistIdx = cmdHistIdx < 0 ? cmdHistory.length - 1 : Math.max(0, cmdHistIdx - 1);
    e.target.value = cmdHistory[cmdHistIdx];
  } else if (e.key === "ArrowDown" && cmdHistIdx >= 0) {
    e.preventDefault();
    cmdHistIdx++;
    e.target.value = cmdHistIdx >= cmdHistory.length ? (cmdHistIdx = -1, "") : cmdHistory[cmdHistIdx];
  }
});


/* ---------- Skins Picker & Library ---------- */
let skinFileSaveOnly = false;

function drawMcSkinPreview(canvas, imgUrl, variant = "classic") {
  if (!canvas) return;
  const ctx = canvas.getContext("2d");
  ctx.clearRect(0, 0, canvas.width, canvas.height);
  if (!imgUrl) return;
  const img = new Image();
  img.crossOrigin = "anonymous";
  img.onload = () => {
    ctx.clearRect(0, 0, canvas.width, canvas.height);
    ctx.imageSmoothingEnabled = false;
    const is64 = img.height >= 64;
    const slim = variant === "slim";
    const armW = slim ? 3 : 4;
    const s = Math.floor(Math.min(canvas.width / 16, canvas.height / 32));
    const ox = Math.floor((canvas.width - 16 * s) / 2);
    const oy = Math.floor((canvas.height - 32 * s) / 2);
    const p = (sx, sy, sw, sh, dx, dy, dw = sw, dh = sh) =>
      ctx.drawImage(img, sx, sy, sw, sh, ox + dx * s, oy + dy * s, dw * s, dh * s);

    // Base body layer (front)
    p(8, 8, 8, 8, 4, 0);                        // Head
    p(20, 20, 8, 12, 4, 8);                     // Torso
    p(44, 20, armW, 12, 4 - armW, 8);           // Right arm
    if (is64) {
      p(36, 52, armW, 12, 12, 8);               // Left arm
    } else {
      p(44, 20, armW, 12, 12, 8);
    }
    p(4, 20, 4, 12, 4, 20);                     // Right leg
    p(is64 ? 20 : 4, is64 ? 52 : 20, 4, 12, 8, 20); // Left leg

    // Overlay layers (hat, jacket, sleeves, pants)
    p(40, 8, 8, 8, 4, 0);                       // Hat
    if (is64) {
      p(20, 36, 8, 12, 4, 8);                   // Jacket
      p(44, 36, armW, 12, 4 - armW, 8);         // Right sleeve
      p(52, 52, armW, 12, 12, 8);               // Left sleeve
      p(4, 36, 4, 12, 4, 20);                   // Right pant
      p(4, 52, 4, 12, 8, 20);                   // Left pant
    }
  };
  img.src = imgUrl;
}

async function loadSkins() {
  try {
    const res = await api("/api/skins");
    const act = res.active;
    const actCanvas = document.getElementById("activeSkinCanvas");
    if (act && act.username) {
      document.getElementById("activeSkinUser").textContent = act.username;
      document.getElementById("activeSkinMeta").textContent =
        `Model: ${act.variant}` + (act.active_cape ? ` | Cape: ${act.active_cape}` : "");
      drawMcSkinPreview(actCanvas, act.url || "", act.variant);
    } else {
      document.getElementById("activeSkinUser").textContent = "Not signed in";
      document.getElementById("activeSkinMeta").textContent = "Sign in on System tab to view/apply Mojang skin";
      drawMcSkinPreview(actCanvas, "");
    }

    const skins = res.library || [];
    document.getElementById("skinLibHeader").textContent = `SKIN LIBRARY (${skins.length} saved)`;
    const grid = document.getElementById("skinLibraryGrid");
    if (!skins.length) {
      grid.innerHTML = `<div style="color:var(--muted);">No skins saved yet. Upload a PNG file, paste a PNG URL, or import any Minecraft player's skin above.</div>`;
      return;
    }
    grid.innerHTML = skins.map(sk => `
      <div class="pcard" style="cursor:default;">
        <div style="display:flex;gap:12px;align-items:center;">
          <canvas id="skc_${esc(sk.id)}" width="52" height="104" style="image-rendering:pixelated;background:var(--input);border:1px solid var(--border-hi);border-radius:7px;flex-shrink:0;"></canvas>
          <div style="min-width:0;flex:1;display:flex;flex-direction:column;gap:5px;">
            <div style="font-weight:700;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;">${esc(sk.name)}</div>
            <div class="mono" style="font-size:11px;color:var(--muted);">${esc(sk.variant)} | ${sk.width}x${sk.height}</div>
            <div class="mono" style="font-size:10px;color:var(--dim);">${esc(sk.added_at || "")}</div>
            <div style="display:flex;gap:5px;flex-wrap:wrap;margin-top:4px;">
              <button class="btn btn-sm btn-primary" onclick="applyLibrarySkin('${esc(sk.id)}','${esc(sk.name)}')">Apply</button>
              <button class="btn btn-sm" onclick="editSkinInEditor('/api/skins/file/${encodeURIComponent(sk.id)}.png'+(authToken?'?token='+encodeURIComponent(authToken):''),'${esc(sk.name)}','${esc(sk.variant)}')">Edit</button>
              <button class="btn btn-sm mono" onclick="toggleSkinVariant('${esc(sk.id)}')">${sk.variant === "slim" ? "Slim" : "Classic"}</button>
              <button class="btn btn-sm btn-ghost-danger" onclick="deleteLibrarySkin('${esc(sk.id)}','${esc(sk.name)}')">Del</button>
            </div>
          </div>
        </div>
      </div>`).join("");

    const tokQs = authToken ? ("?token=" + encodeURIComponent(authToken)) : "";
    for (const sk of skins) {
      drawMcSkinPreview(document.getElementById("skc_" + sk.id), `/api/skins/file/${encodeURIComponent(sk.id)}.png${tokQs}`, sk.variant);
    }
  } catch (e) { setStatus("Skins error: " + e.message); }
}

function triggerSkinFile(saveOnly) {
  skinFileSaveOnly = !!saveOnly;
  const inp = document.getElementById("skinFileInput");
  inp.value = "";
  inp.click();
}

function handleSkinFilePicked() {
  const inp = document.getElementById("skinFileInput");
  const file = inp.files && inp.files[0];
  if (!file) return;
  const reader = new FileReader();
  reader.onload = async () => {
    const b64 = String(reader.result || "").split(",")[1] || "";
    const variant = document.getElementById("skinVariantSelect").value;
    const name = document.getElementById("skinNameInput").value.trim() || file.name.replace(/\.png$/i, "");
    try {
      const endpoint = skinFileSaveOnly ? "/api/skins/add-file" : "/api/skins/upload-file";
      const res = await api(endpoint, { name, filename: file.name, variant, data_b64: b64, save: true });
      setStatus(res.message || "Skin processed.");
      document.getElementById("skinNameInput").value = "";
      loadSkins();
    } catch (e) { setStatus("Skin file error: " + e.message); }
  };
  reader.readAsDataURL(file);
}

async function uploadSkinUrl(saveOnly) {
  const url = document.getElementById("skinUrlInput").value.trim();
  if (!url) { setStatus("Paste a PNG skin URL first."); return; }
  const variant = document.getElementById("skinVariantSelect").value;
  const name = document.getElementById("skinNameInput").value.trim();
  try {
    const endpoint = saveOnly ? "/api/skins/add-url" : "/api/skins/upload-url";
    const res = await api(endpoint, { url, name, variant, save: true });
    setStatus(res.message || "Skin URL processed.");
    document.getElementById("skinUrlInput").value = "";
    loadSkins();
  } catch (e) { setStatus("Skin URL error: " + e.message); }
}

async function importPlayerSkin() {
  const username = document.getElementById("skinPlayerInput").value.trim();
  if (!username) return;
  setStatus("Importing skin for " + username + "...");
  try {
    const res = await api("/api/skins/add-player", { username });
    setStatus(res.message || "Imported player skin.");
    document.getElementById("skinPlayerInput").value = "";
    loadSkins();
  } catch (e) { setStatus("Import error: " + e.message); }
}

async function applyLibrarySkin(id, name) {
  try {
    const res = await api("/api/skins/apply", { id });
    setStatus(res.message || ("Applying " + name + "..."));
    if (!consoleOpen) toggleConsole();
    setTimeout(loadSkins, 1500);
  } catch (e) { setStatus("Apply skin error: " + e.message); }
}

async function toggleSkinVariant(id) {
  try {
    await api("/api/skins/toggle-variant", { id });
    loadSkins();
  } catch (e) { setStatus("Variant error: " + e.message); }
}

function deleteLibrarySkin(id, name) {
  openConfirmModal("Delete Skin", `Remove '${name}' from your local skin library?`, async () => {
    await api("/api/skins/delete", { id });
    loadSkins();
    setStatus("Deleted skin " + name);
  });
}


let skinBrowsePage = 1;
let skinBrowseResults = [];

function switchSkinSubTab(which) {
  document.getElementById("skinLibPanel").style.display = which === "library" ? "block" : "none";
  document.getElementById("skinBrowsePanel").style.display = which === "browse" ? "flex" : "none";
  document.getElementById("skinEditorPanel").style.display = which === "editor" ? "flex" : "none";
  document.getElementById("skinSubLibBtn").classList.toggle("btn-on", which === "library");
  document.getElementById("skinSubBrowseBtn").classList.toggle("btn-on", which === "browse");
  document.getElementById("skinSubEditorBtn").classList.toggle("btn-on", which === "editor");
  if (which === "browse" && !skinBrowseResults.length) browseOnlineSkins(1);
  if (which === "editor") initSkinEditor();
}
/* ---------- Interactive 64x64 WebUI Skin Editor ---------- */
const ED_PALETTE = [
  "#f4c6a0","#d9a076","#a66f4a","#663e2a",
  "#181a20","#f2f5fa","#94a3b8","#475569",
  "#ef4444","#f97316","#facc15","#1bd96a",
  "#38bdf8","#3b82f6","#a78bfa","#ec4899"
];
const ED_UV_BOXES = [
  [0,0,32,16,"HEAD"],[32,0,32,16,"HAT"],
  [0,16,16,16,"R.LEG"],[16,16,24,16,"TORSO"],[40,16,16,16,"R.ARM"],
  [0,32,16,16,"R.PANT"],[16,32,24,16,"JACKET"],[40,32,16,16,"R.SLV"],
  [0,48,16,16,"L.PANT"],[16,48,16,16,"L.LEG"],[32,48,16,16,"L.ARM"],[48,48,16,16,"L.SLV"]
];
const edSrcCanvas = document.createElement("canvas");
edSrcCanvas.width = 64; edSrcCanvas.height = 64;
const edSrcCtx = edSrcCanvas.getContext("2d", { willReadFrequently: true });
let edTool = "brush", edColor = "#1bd96a", edMirror = true, edGrid = true, edUv = true;
let edUndoStack = [], edRedoStack = [], edDrawing = false, edInitDone = false;

function initSkinEditor() {
  if (edInitDone) return;
  edInitDone = true;
  document.getElementById("edSwatches").innerHTML = ED_PALETTE.map(c =>
    `<button style="height:24px;border-radius:4px;border:1px solid var(--border);background:${c};cursor:pointer;" onclick="setEdColor('${c}')"></button>`
  ).join("");
  const cv = document.getElementById("skinEditorCanvas");
  cv.addEventListener("contextmenu", e => e.preventDefault());
  cv.addEventListener("mousedown", e => {
    edDrawing = true;
    handleEdPointer(e, e.button === 2 ? 3 : 1, true);
  });
  window.addEventListener("mouseup", () => { edDrawing = false; });
  cv.addEventListener("mousemove", e => {
    if (edDrawing) handleEdPointer(e, 1, false);
  });
  edLoadStarter();
}

function setEdTool(t) {
  edTool = t;
  ["brush","eraser","fill","eyedrop"].forEach(k => {
    document.getElementById("edTool_" + k)?.classList.toggle("btn-on", k === t);
  });
}

function setEdColor(hex) {
  if (!/^#?[0-9a-f]{6}$/i.test(hex.trim())) return;
  edColor = (hex.startsWith("#") ? hex : ("#" + hex)).toLowerCase();
  document.getElementById("edColorPicker").value = edColor;
  document.getElementById("edColorHex").value = edColor.toUpperCase();
  if (edTool === "eraser") setEdTool("brush");
}

function edPushUndo() {
  edUndoStack.push(edSrcCtx.getImageData(0, 0, 64, 64));
  if (edUndoStack.length > 40) edUndoStack.shift();
  edRedoStack = [];
}
function edUndo() {
  if (!edUndoStack.length) return;
  edRedoStack.push(edSrcCtx.getImageData(0, 0, 64, 64));
  edSrcCtx.putImageData(edUndoStack.pop(), 0, 0);
  renderSkinEditorCanvas();
}
function edRedo() {
  if (!edRedoStack.length) return;
  edUndoStack.push(edSrcCtx.getImageData(0, 0, 64, 64));
  edSrcCtx.putImageData(edRedoStack.pop(), 0, 0);
  renderSkinEditorCanvas();
}

function edClearCanvas() {
  edPushUndo();
  edSrcCtx.clearRect(0, 0, 64, 64);
  renderSkinEditorCanvas();
}

function edLoadStarter() {
  edPushUndo();
  edSrcCtx.clearRect(0, 0, 64, 64);
  const f = (x, y, w, h, c) => { edSrcCtx.fillStyle = c; edSrcCtx.fillRect(x, y, w, h); };
  f(0,8,32,8,"#e8ba94"); f(8,0,16,8,"#362820"); f(0,8,32,2,"#362820"); f(16,8,16,6,"#362820");
  f(9,11,1,1,"#f2f5fa"); f(10,11,1,1,"#2e92e8"); f(13,11,1,1,"#2e92e8"); f(14,11,1,1,"#f2f5fa"); f(11,13,2,1,"#a86c54");
  f(16,16,24,16,"#1bba60"); f(20,20,8,2,"#138a48"); f(23,22,2,10,"#138a48");
  [[40,16],[32,48]].forEach(([ax,ay]) => { f(ax,ay,16,12,"#1bba60"); f(ax,ay+12,16,4,"#e8ba94"); });
  [[0,16],[16,48]].forEach(([lx,ly]) => { f(lx,ly,16,13,"#344e88"); f(lx,ly+13,16,3,"#2a2e38"); });
  renderSkinEditorCanvas();
}

function editSkinInEditor(imgUrl, name, variant = "classic") {
  switchSkinSubTab("editor");
  initSkinEditor();
  const img = new Image();
  img.crossOrigin = "anonymous";
  img.onload = () => {
    edPushUndo();
    edSrcCtx.clearRect(0, 0, 64, 64);
    edSrcCtx.drawImage(img, 0, 0);
    document.getElementById("edSkinName").value = name || "Edited Skin";
    document.getElementById("edSkinVariant").value = variant === "slim" ? "slim" : "classic";
    renderSkinEditorCanvas();
    setStatus("Loaded '" + (name || "skin") + "' into Skin Editor.");
  };
  img.src = imgUrl;
}

function handleEdPointer(e, btn, isPress) {
  const cv = document.getElementById("skinEditorCanvas");
  const rect = cv.getBoundingClientRect();
  const px = Math.floor(((e.clientX - rect.left) / rect.width) * 64);
  const py = Math.floor(((e.clientY - rect.top) / rect.height) * 64);
  if (px < 0 || px >= 64 || py < 0 || py >= 64) return;

  if (btn === 3 || edTool === "eyedrop") {
    const d = edSrcCtx.getImageData(px, py, 1, 1).data;
    if (d[3] > 0) {
      const hx = "#" + [d[0],d[1],d[2]].map(v => v.toString(16).padStart(2, "0")).join("");
      setEdColor(hx);
      if (edTool === "eyedrop") setEdTool("brush");
    }
    return;
  }
  if (isPress) edPushUndo();

  if (edTool === "fill") {
    if (!isPress) return;
    const imgD = edSrcCtx.getImageData(0, 0, 64, 64);
    const d = imgD.data;
    const si = (py * 64 + px) * 4;
    const tr = d[si], tg = d[si+1], tb = d[si+2], ta = d[si+3];
    const nr = parseInt(edColor.slice(1,3),16), ng = parseInt(edColor.slice(3,5),16), nb = parseInt(edColor.slice(5,7),16), na = 255;
    if (tr===nr && tg===ng && tb===nb && ta===na) return;
    const st = [[px, py]], seen = new Uint8Array(4096);
    while (st.length) {
      const [x, y] = st.pop();
      if (x<0||x>=64||y<0||y>=64) continue;
      const k = y*64+x;
      if (seen[k]) continue;
      const i = k*4;
      if (d[i]!==tr||d[i+1]!==tg||d[i+2]!==tb||d[i+3]!==ta) continue;
      seen[k] = 1;
      d[i]=nr; d[i+1]=ng; d[i+2]=nb; d[i+3]=na;
      st.push([x+1,y],[x-1,y],[x,y+1],[x,y-1]);
    }
    edSrcCtx.putImageData(imgD, 0, 0);
    renderSkinEditorCanvas();
    return;
  }

  const paintPx = (xx, yy) => {
    if (edTool === "eraser") edSrcCtx.clearRect(xx, yy, 1, 1);
    else { edSrcCtx.fillStyle = edColor; edSrcCtx.fillRect(xx, yy, 1, 1); }
  };
  paintPx(px, py);
  if (edMirror) {
    const boxes = [[8,8,8,8],[24,8,8,8],[40,8,8,8],[56,8,8,8],[20,20,8,12],[32,20,8,12],[20,36,8,12],[32,36,8,12]];
    for (const [rx,ry,rw,rh] of boxes) {
      if (px>=rx && px<rx+rw && py>=ry && py<ry+rh) {
        paintPx(rx + (rw - 1 - (px - rx)), py);
        break;
      }
    }
  }
  renderSkinEditorCanvas();
}

function renderSkinEditorCanvas() {
  const cv = document.getElementById("skinEditorCanvas");
  const ctx = cv.getContext("2d");
  const s = 7;
  for (let y = 0; y < 64; y += 2) {
    for (let x = 0; x < 64; x += 2) {
      ctx.fillStyle = ((x/2 + y/2) % 2 === 0) ? "#222630" : "#181b23";
      ctx.fillRect(x * s, y * s, s * 2, s * 2);
    }
  }
  ctx.imageSmoothingEnabled = false;
  ctx.drawImage(edSrcCanvas, 0, 0, 64 * s, 64 * s);
  if (edGrid) {
    ctx.strokeStyle = "rgba(100,116,139,0.22)";
    ctx.lineWidth = 1;
    for (let i = 0; i <= 64; i++) {
      ctx.beginPath(); ctx.moveTo(i*s+0.5, 0); ctx.lineTo(i*s+0.5, 64*s); ctx.stroke();
      ctx.beginPath(); ctx.moveTo(0, i*s+0.5); ctx.lineTo(64*s, i*s+0.5); ctx.stroke();
    }
  }
  if (edUv) {
    ctx.strokeStyle = "#38bdf8";
    ctx.fillStyle = "#38bdf8";
    ctx.font = "bold 9px monospace";
    for (const [ux,uy,uw,uh,lbl] of ED_UV_BOXES) {
      ctx.strokeRect(ux*s+0.5, uy*s+0.5, uw*s-1, uh*s-1);
      ctx.fillText(lbl, ux*s+3, uy*s+10);
    }
  }
  renderSkinEditorPreview();
}

function renderSkinEditorPreview() {
  const varName = document.getElementById("edSkinVariant").value || "classic";
  const armW = varName === "slim" ? 3 : 4;
  const drawSide = (canvasId, back) => {
    const cv = document.getElementById(canvasId);
    const ctx = cv.getContext("2d");
    ctx.clearRect(0, 0, cv.width, cv.height);
    ctx.imageSmoothingEnabled = false;
    const s = 5, ox = 8, oy = 14;
    const p = (sx,sy,sw,sh,dx,dy) => ctx.drawImage(edSrcCanvas, sx,sy,sw,sh, ox+dx*s, oy+dy*s, sw*s, sh*s);
    if (!back) {
      p(8,8,8,8,4,0); p(20,20,8,12,4,8); p(44,20,armW,12,4-armW,8); p(36,52,armW,12,12,8); p(4,20,4,12,4,20); p(20,52,4,12,8,20);
      p(40,8,8,8,4,0); p(20,36,8,12,4,8); p(44,36,armW,12,4-armW,8); p(52,52,armW,12,12,8); p(4,36,4,12,4,20); p(4,52,4,12,8,20);
    } else {
      p(24,8,8,8,4,0); p(32,20,8,12,4,8); p(44+armW+4,20,armW,12,12,8); p(36+armW+4,52,armW,12,4-armW,8); p(12,20,4,12,8,20); p(28,52,4,12,4,20);
      p(56,8,8,8,4,0); p(32,36,8,12,4,8);
    }
  };
  drawSide("edPreviewFront", false);
  drawSide("edPreviewBack", true);
}

function edDownloadPng() {
  const a = document.createElement("a");
  a.href = edSrcCanvas.toDataURL("image/png");
  a.download = (document.getElementById("edSkinName").value.trim() || "minecraft-skin") + ".png";
  a.click();
}

async function edSaveSkin(applyNow) {
  const b64 = edSrcCanvas.toDataURL("image/png").split(",")[1];
  const name = document.getElementById("edSkinName").value.trim() || "Custom Skin";
  const variant = document.getElementById("edSkinVariant").value || "classic";
  try {
    const endpoint = applyNow ? "/api/skins/upload-file" : "/api/skins/add-file";
    const res = await api(endpoint, { name, filename: name + ".png", variant, data_b64: b64, save: true });
    setStatus(res.message || "Saved edited skin!");
    if (applyNow && !consoleOpen) toggleConsole();
    loadSkins();
  } catch (e) { setStatus("Skin editor save error: " + e.message); }
}


async function browseOnlineSkins(page = 1) {
  skinBrowsePage = Math.max(1, page);
  document.getElementById("skinBrowsePageLbl").textContent = "P" + skinBrowsePage;
  const query = document.getElementById("skinBrowseQuery").value.trim();
  const source = document.getElementById("skinBrowseSource").value;
  setStatus(`Browsing online skins (${source})...`);
  try {
    const res = await api("/api/skins/browse", { query, source, page: skinBrowsePage, limit: 24 });
    skinBrowseResults = res.results || [];
    const warns = res.warnings || [];
    document.getElementById("skinBrowseWarns").textContent = warns.length ? ("Note: " + warns.join(" | ")) : "";
    const grid = document.getElementById("skinBrowseGrid");
    if (!skinBrowseResults.length) {
      grid.innerHTML = `<div style="color:var(--muted);">No online skins matched. Try another source (like MineSkin or Player Lookup) or broader keywords.</div>`;
      setStatus("Found 0 online skins.");
      return;
    }
    grid.innerHTML = skinBrowseResults.map((it, idx) => `
      <div class="pcard" style="cursor:default;">
        <div style="display:flex;gap:12px;align-items:center;">
          <canvas id="skbr_${idx}" width="52" height="104" style="image-rendering:pixelated;background:var(--input);border:1px solid var(--border-hi);border-radius:7px;flex-shrink:0;"></canvas>
          <div style="min-width:0;flex:1;display:flex;flex-direction:column;gap:5px;">
            <div style="font-weight:700;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;" title="${esc(it.name)}">${esc(it.name)}</div>
            <div class="mono" style="font-size:11px;color:var(--cyan);">${esc(it.source)} <span style="color:var(--muted);">| ${esc(it.variant || "classic")}</span></div>
            <div style="display:flex;gap:5px;flex-wrap:wrap;margin-top:4px;">
              <button class="btn btn-sm btn-primary" onclick="useOnlineSkin(${idx}, true)">Apply</button>
              <button class="btn btn-sm" onclick="useOnlineSkin(${idx}, false)">Save</button>
              <button class="btn btn-sm" onclick="editSkinInEditor('/api/skins/proxy?url='+encodeURIComponent(skinBrowseResults[${idx}].skin_url)+(authToken?'&token='+encodeURIComponent(authToken):''),skinBrowseResults[${idx}].name,skinBrowseResults[${idx}].variant)">Edit</button>
              ${it.page_url ? `<a class="btn btn-sm" href="${esc(it.page_url)}" target="_blank">Page</a>` : ""}
            </div>
          </div>
        </div>
      </div>`).join("");

    const tokQs = authToken ? ("&token=" + encodeURIComponent(authToken)) : "";
    skinBrowseResults.forEach((it, idx) => {
      const proxyUrl = `/api/skins/proxy?url=${encodeURIComponent(it.skin_url)}${tokQs}`;
      drawMcSkinPreview(document.getElementById("skbr_" + idx), proxyUrl, it.variant || "classic");
    });
    setStatus(`Found ${skinBrowseResults.length} online skin(s) on page ${skinBrowsePage}.`);
  } catch (e) { setStatus("Skin browse error: " + e.message); }
}

async function useOnlineSkin(idx, applyNow) {
  const it = skinBrowseResults[idx];
  if (!it) return;
  try {
    const endpoint = applyNow ? "/api/skins/upload-url" : "/api/skins/add-url";
    const res = await api(endpoint, {
      url: it.skin_url,
      name: it.name,
      variant: it.variant || document.getElementById("skinVariantSelect").value || "classic",
      save: true,
    });
    setStatus(res.message || (applyNow ? `Applying ${it.name}...` : `Saved ${it.name} to library.`));
    if (applyNow && !consoleOpen) toggleConsole();
    loadSkins();
  } catch (e) { setStatus("Online skin error: " + e.message); }
}

function resetActiveSkin() {
  openConfirmModal("Reset Skin", "Reset your Minecraft account skin to Mojang's default?", async () => {
    const res = await api("/api/skins/reset", {});
    setStatus(res.message || "Resetting skin...");
    setTimeout(loadSkins, 1500);
  });
}

initSplitters();
updateIconsBtn();
renderFacets();
pollState();
setInterval(pollState, 600);
</script>
</body>
</html>
"""


class _WebUIState:
    """Thread-safe shared state backing the local WebUI HTTP server."""

    def __init__(
        self,
        meta_dir: Path,
        mods_cache_dir: Path,
        cf_api_key: str | None = None,
        auth_token: str | None = None,
    ) -> None:
        self.meta_dir = meta_dir
        self.mods_cache_dir = mods_cache_dir
        self.cf_api_key = cf_api_key
        self.auth_token = auth_token
        self.runner = _GUIBackgroundRunner()
        self._lock = threading.Lock()
        self.profiles: dict[str, dict] = load_saved_profiles(meta_dir)
        self.active_profile_name: str | None = (
            sorted(self.profiles.keys())[0] if self.profiles else None
        )
        self._logs: list[tuple[int, str]] = [
            (1, f"[SYSTEM] Minecraft Launcher WebUI v{LAUNCHER_VERSION} started."),
            (2, "[TIP] Press Ctrl+K for Command Palette, 1-5 for tabs, or drag panel borders to resize."),
        ]
        self._next_log_id = 3

    def pump_logs(self) -> None:
        while True:
            try:
                ln = self.runner.log_queue.get_nowait()
            except queue.Empty:
                break
            with self._lock:
                self._logs.append((self._next_log_id, ln))
                self._next_log_id += 1
                if len(self._logs) > 800:
                    self._logs = self._logs[-800:]
        while True:
            try:
                cb, res, err = self.runner.event_queue.get_nowait()
                cb(res, err)
            except queue.Empty:
                break

    def get_logs_since(self, since_id: int) -> tuple[list[str], int]:
        self.pump_logs()
        with self._lock:
            new_lines = [txt for lid, txt in self._logs if lid >= since_id]
            return new_lines, self._next_log_id

    def clear_logs(self) -> None:
        with self._lock:
            self._logs.clear()

    def reload_profiles(self, select_name: str | None = None) -> None:
        self.profiles = load_saved_profiles(self.meta_dir)
        if select_name and select_name in self.profiles:
            self.active_profile_name = select_name
        elif self.active_profile_name not in self.profiles:
            self.active_profile_name = sorted(self.profiles.keys())[0] if self.profiles else None

    def active_profile(self) -> dict | None:
        if self.active_profile_name and self.active_profile_name in self.profiles:
            return self.profiles[self.active_profile_name]
        return None

    def active_instance_dir(self) -> Path:
        prof = self.active_profile()
        return resolve_path(prof["dir"]) if (prof and prof.get("dir")) else self.meta_dir


def run_webui(
    meta_dir: Path,
    mods_cache_dir: Path,
    cf_api_key: str | None = None,
    host: str = "127.0.0.1",
    port: int = 8765,
    open_browser: bool = True,
    auth_token: str | None = None,
) -> int:
    """Starts the zero-dependency browser WebUI on http://<host>:<port>."""
    import http.server

    state = _WebUIState(
        meta_dir=meta_dir,
        mods_cache_dir=mods_cache_dir,
        cf_api_key=cf_api_key,
        auth_token=auth_token,
    )

    class _Handler(http.server.BaseHTTPRequestHandler):
        def log_message(self, _fmt: str, *_args) -> None:
            # Suppress noisy per-poll HTTP access logs in terminal
            return

        def _send_json(self, payload: dict, status: int = 200) -> None:
            raw = json.dumps(payload).encode("utf-8")
            self.send_response(status)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(raw)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(raw)

        def _read_json(self) -> dict:
            length = int(self.headers.get("Content-Length") or 0)
            if length <= 0:
                return {}
            raw = self.rfile.read(min(length, 4 * 1024 * 1024))
            return json.loads(raw.decode("utf-8"))

        def _check_auth(self) -> bool:
            if not state.auth_token:
                return True
            if self.headers.get("X-MCL-Token", "") == state.auth_token:
                return True
            qtok = (urllib.parse.parse_qs(urllib.parse.urlparse(self.path).query).get("token") or [""])[0]
            if qtok == state.auth_token:
                return True
            self._send_json({"error": "Unauthorized"}, status=401)
            return False

        def do_GET(self) -> None:
            parsed = urllib.parse.urlparse(self.path)
            path = parsed.path
            qs = urllib.parse.parse_qs(parsed.query)

            if path in ("/", "/index.html"):
                body = WEBUI_HTML.encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)
                return

            if not self._check_auth():
                return

            try:
                if path == "/api/state":
                    since = int((qs.get("since") or ["0"])[0])
                    new_logs, next_id = state.get_logs_since(since)
                    self._send_json({
                        "version": LAUNCHER_VERSION,
                        "profiles": state.profiles,
                        "active_profile": state.active_profile_name,
                        "busy": state.runner.busy,
                        "current_task": state.runner.current_task,
                        "has_process": state.runner.has_active_process,
                        "is_server": state.runner.active_is_server,
                        "pid": state.runner.active_pid,
                        "stop_requested": state.runner.stop_requested,
                        "new_logs": new_logs,
                        "next_log_id": next_id,
                    })
                elif path == "/api/installed":
                    inst_dir = state.active_instance_dir()
                    self._send_json({
                        "dir": str(inst_dir),
                        "items": load_installed_manifest(inst_dir),
                    })
                elif path == "/api/diagnostics":
                    self._send_json({
                        "rows": _build_diagnostics_list(state.meta_dir, state.mods_cache_dir),
                    })
                elif path == "/api/skins":
                    active = fetch_active_mc_skin(state.meta_dir, allow_interactive=False)
                    self._send_json({
                        "active": active,
                        "library": load_skin_library(state.meta_dir),
                    })
                elif path == "/api/skins/proxy":
                    target_url = (qs.get("url") or [""])[0]
                    raw_png = fetch_skin_preview_png_bytes(target_url, meta_dir=state.meta_dir)
                    self.send_response(200)
                    self.send_header("Content-Type", "image/png")
                    self.send_header("Content-Length", str(len(raw_png)))
                    self.send_header("Cache-Control", "public, max-age=3600")
                    self.end_headers()
                    self.wfile.write(raw_png)
                elif path.startswith("/api/skins/file/") and path.endswith(".png"):
                    sid = sanitize_filename(path[len("/api/skins/file/"):-4], fallback="")
                    png_p = _skins_dir(state.meta_dir) / f"{sid}.png"
                    if not sid or not png_p.is_file():
                        self._send_json({"error": "Skin file not found"}, status=404)
                        return
                    raw_png = png_p.read_bytes()
                    self.send_response(200)
                    self.send_header("Content-Type", "image/png")
                    self.send_header("Content-Length", str(len(raw_png)))
                    self.send_header("Cache-Control", "no-store")
                    self.end_headers()
                    self.wfile.write(raw_png)

                else:
                    self._send_json({"error": "Not found"}, status=404)
            except Exception as exc:
                self._send_json({"error": str(exc)}, status=500)

        def do_POST(self) -> None:
            parsed = urllib.parse.urlparse(self.path)
            path = parsed.path
            if not self._check_auth():
                return
            try:
                data = self._read_json()

                if path == "/api/profiles/select":
                    nm = str(data.get("name") or "")
                    if nm in state.profiles:
                        state.active_profile_name = nm
                    self._send_json({"ok": True, "active_profile": state.active_profile_name})

                elif path == "/api/profiles/save":
                    nm = str(data.get("name") or "").strip()
                    if not nm:
                        raise RuntimeError("Profile name is required.")
                    is_srv = bool(data.get("server"))
                    edit = bool(data.get("edit"))
                    orig = data.get("orig_name")
                    if not edit and nm in state.profiles:
                        raise RuntimeError(f"Profile '{nm}' already exists.")
                    rec = dict(state.profiles.get(orig, {})) if orig else {}
                    if orig and orig != nm:
                        state.profiles.pop(orig, None)
                    raw_dir = strip_quotes(str(data.get("dir") or ""))
                    inst_dir = raw_dir or str(
                        (Path.cwd() / ("servers" if is_srv else "instances") / sanitize_filename(nm)).resolve()
                    )
                    rec.update({
                        "name": nm,
                        "server": is_srv,
                        "loader": str(data.get("loader") or (DEFAULT_SERVER_LOADER if is_srv else DEFAULT_CLIENT_LOADER)),
                        "mc_version": str(data.get("mc_version") or DEFAULT_MC_VERSION).strip(),
                        "dir": str(resolve_path(inst_dir)),
                        "min_mem": rec.get("min_mem") or MIN_MEMORY,
                        "max_mem": str(data.get("max_mem") or MAX_MEMORY).strip(),
                        "custom_path": strip_quotes(str(data.get("custom_path") or "")) or None,
                    })
                    state.profiles[nm] = rec
                    save_saved_profiles(state.meta_dir, state.profiles)
                    state.reload_profiles(select_name=nm)
                    self._send_json({"ok": True})

                elif path == "/api/profiles/delete":
                    nm = str(data.get("name") or "")
                    if nm in state.profiles:
                        del state.profiles[nm]
                        save_saved_profiles(state.meta_dir, state.profiles)
                        state.reload_profiles()
                    self._send_json({"ok": True})

                elif path == "/api/profiles/toggle":
                    nm = str(data.get("name") or state.active_profile_name or "")
                    field = str(data.get("field") or "")
                    prof = state.profiles.get(nm)
                    if not prof:
                        raise RuntimeError("No active profile.")
                    if field == "port_forward":
                        prof["port_forward"] = not bool(prof.get("port_forward"))
                    elif field == "accept_eula":
                        prof["accept_eula"] = not bool(prof.get("accept_eula"))
                    elif field == "tunnel":
                        opts = (None,) + TUNNEL_PROVIDERS
                        cur = prof.get("tunnel")
                        prof["tunnel"] = opts[(opts.index(cur) + 1) % len(opts)] if cur in opts else opts[1]
                    elif field == "offline":
                        prof["offline"] = str(data.get("value") or "").strip() or None
                    save_saved_profiles(state.meta_dir, state.profiles)
                    self._send_json({"ok": True})

                elif path == "/api/launch":
                    prof = state.active_profile()
                    if not prof or not state.active_profile_name:
                        raise RuntimeError("Select or create a profile first.")
                    pname = state.active_profile_name
                    accept_override = bool(data.get("accept_eula_override"))
                    if prof.get("server") and not accept_override and not prof.get("accept_eula"):
                        eula_dir = _resolve_server_eula_dir(prof)
                        if not is_server_eula_accepted(eula_dir):
                            self._send_json({
                                "eula_required": True,
                                "profile_name": pname,
                                "eula_path": str(eula_dir / "eula.txt"),
                            })
                            return

                    def _launch_task() -> int:
                        inst_dir = resolve_path(prof["dir"])
                        if prof.get("server"):
                            return build_and_launch_server(
                                meta_dir=state.meta_dir,
                                server_dir=inst_dir,
                                loader=prof.get("loader") or DEFAULT_SERVER_LOADER,
                                mc_version=prof.get("mc_version") or DEFAULT_MC_VERSION,
                                loader_version=prof.get("loader_version"),
                                arclight_loader=prof.get("arclight_loader"),
                                custom_path=prof.get("custom_path"),
                                java_path=prof.get("java_path"),
                                min_memory=prof.get("min_mem") or MIN_MEMORY,
                                max_memory=prof.get("max_mem") or MAX_MEMORY,
                                extra_jvm_args=[],
                                extra_server_args=[],
                                accept_eula=bool(prof.get("accept_eula") or accept_override),
                                server_port=prof.get("server_port"),
                                port_forward=bool(prof.get("port_forward")),
                                tunnel=prof.get("tunnel"),
                                process_callback=state.runner.register_process,
                                cancel_event=state.runner.cancel_event,
                                stream_output=True,
                            )
                        if prof.get("offline"):
                            off = str(prof["offline"])
                            auth = {
                                "username": off,
                                "uuid": uuid.uuid3(uuid.NAMESPACE_DNS, f"OfflinePlayer:{off}").hex,
                                "access_token": "0",
                                "user_type": "legacy",
                            }
                        else:
                            auth = authenticate(state.meta_dir, client_id=DEFAULT_MS_CLIENT_ID)
                        return build_and_launch_client(
                            meta_dir=state.meta_dir,
                            profile_dir=inst_dir,
                            loader=prof.get("loader") or DEFAULT_CLIENT_LOADER,
                            mc_version=prof.get("mc_version") or DEFAULT_MC_VERSION,
                            loader_version=prof.get("loader_version"),
                            custom_path=prof.get("custom_path"),
                            custom_main_class=None,
                            java_path=prof.get("java_path"),
                            username=auth["username"],
                            player_uuid=auth["uuid"],
                            access_token=auth["access_token"],
                            user_type=auth.get("user_type", "msa"),
                            min_memory=prof.get("min_mem") or MIN_MEMORY,
                            max_memory=prof.get("max_mem") or MAX_MEMORY,
                            extra_jvm_args=[],
                            extra_game_args=[],
                            process_callback=state.runner.register_process,
                            cancel_event=state.runner.cancel_event,
                            stream_output=True,
                        )

                    started = state.runner.start(f"Launch {pname}", _launch_task)
                    if not started:
                        raise RuntimeError(f"Launcher is busy with '{state.runner.current_task}'.")
                    self._send_json({"ok": True, "message": f"Launching '{pname}'..."})

                elif path == "/api/stop":
                    msg = state.runner.stop_active()
                    self._send_json({"ok": True, "message": msg})

                elif path == "/api/console/send":
                    cmd = str(data.get("command") or "")
                    ok = state.runner.send_stdin(cmd)
                    self._send_json({"ok": ok})

                elif path == "/api/console/clear":
                    state.clear_logs()
                    self._send_json({"ok": True})

                elif path == "/api/search":
                    prof = state.active_profile()
                    items, warns = search_content(
                        query=str(data.get("query") or ""),
                        sources_spec=str(data.get("sources") or "auto"),
                        content_type=str(data.get("content_type") or "auto"),
                        mc_version=data.get("mc_version") or None,
                        loader=data.get("loader") or None,
                        sort_by=str(data.get("sort") or "downloads"),
                        limit=25,
                        page=int(data.get("page") or 1),
                        is_server=bool(prof.get("server")) if prof else False,
                        cf_api_key=state.cf_api_key,
                    )
                    self._send_json({"results": items, "warnings": warns})

                elif path == "/api/info":
                    spec = str(data.get("spec") or "")
                    info = inspect_content_info(spec, cf_api_key=state.cf_api_key)
                    self._send_json(info)

                elif path == "/api/install":
                    spec = str(data.get("spec") or "").strip()
                    if not spec:
                        raise RuntimeError("Install spec is required.")
                    prof = state.active_profile()
                    inst_dir = state.active_instance_dir()
                    is_srv = bool(prof.get("server")) if prof else False
                    mc_v = data.get("mc_version") or (prof.get("mc_version") if prof else DEFAULT_MC_VERSION)
                    ld = data.get("loader") or (prof.get("loader") if prof else DEFAULT_CLIENT_LOADER)
                    ctype = str(data.get("content_type") or "auto")

                    def _inst_task():
                        return install_content_spec(
                            raw_spec=spec,
                            instance_dir=inst_dir,
                            content_type=ctype,
                            mc_version=mc_v,
                            loader=ld,
                            is_server=is_srv,
                            mods_cache_dir=state.mods_cache_dir,
                            cf_api_key=state.cf_api_key,
                        )

                    if not state.runner.start(f"Install {spec}", _inst_task):
                        raise RuntimeError(f"Busy with '{state.runner.current_task}'.")
                    self._send_json({"ok": True, "message": f"Installing {spec}..."})

                elif path == "/api/uninstall":
                    q = str(data.get("query") or "")
                    uninstall_content(state.active_instance_dir(), q)
                    self._send_json({"ok": True})

                elif path == "/api/modpack/inspect":
                    src = strip_quotes(str(data.get("source") or ""))
                    info, tmp_p, is_tmp = inspect_modpack_source(src)
                    if is_tmp and tmp_p.exists():
                        tmp_p.unlink(missing_ok=True)
                    self._send_json(info)

                elif path == "/api/modpack/install":
                    src = strip_quotes(str(data.get("source") or ""))
                    create_new = bool(data.get("create_new"))
                    if create_new:
                        info, tmp_p, is_tmp = inspect_modpack_source(src)
                        if is_tmp and tmp_p.exists():
                            tmp_p.unlink(missing_ok=True)
                        pname = str(data.get("profile_name") or info.get("name") or "modpack").strip()
                        pdir = (Path.cwd() / "instances" / sanitize_filename(pname)).resolve()
                        state.profiles[pname] = {
                            "name": pname,
                            "server": False,
                            "loader": info.get("loader") or DEFAULT_CLIENT_LOADER,
                            "loader_version": info.get("loader_version"),
                            "mc_version": info.get("mc_version") or DEFAULT_MC_VERSION,
                            "dir": str(pdir),
                            "min_mem": MIN_MEMORY,
                            "max_mem": MAX_MEMORY,
                        }
                        save_saved_profiles(state.meta_dir, state.profiles)
                        state.reload_profiles(select_name=pname)
                        target_dir = pdir
                        side = "client"
                    else:
                        target_dir = state.active_instance_dir()
                        prof = state.active_profile()
                        side = "server" if (prof and prof.get("server")) else "client"

                    if not state.runner.start(
                        "Install Modpack",
                        lambda: install_modpack(
                            src,
                            target_dir,
                            cf_api_key=state.cf_api_key,
                            mods_cache_dir=state.mods_cache_dir,
                            side=side,
                        ),
                    ):
                        raise RuntimeError(f"Busy with '{state.runner.current_task}'.")
                    self._send_json({"ok": True, "message": f"Installing modpack into {target_dir.name}..."})

                elif path == "/api/auth/login":
                    force = bool(data.get("force"))
                    if not state.runner.start(
                        "Microsoft Sign-In",
                        lambda: authenticate(state.meta_dir, client_id=DEFAULT_MS_CLIENT_ID, force_reauth=force),
                    ):
                        raise RuntimeError(f"Busy with '{state.runner.current_task}'.")
                    self._send_json({"ok": True, "message": "Check browser & Dev Console to finish sign-in."})

                elif path == "/api/auth/logout":
                    af = state.meta_dir / "auth_cache.json"
                    if af.is_file():
                        af.unlink(missing_ok=True)
                    self._send_json({"ok": True, "message": "Logged out (removed auth_cache.json)."})

                elif path == "/api/cache/clear":
                    target = str(data.get("target") or "mods")
                    if target in ("mods", "all") and state.mods_cache_dir.is_dir():
                        shutil.rmtree(state.mods_cache_dir, ignore_errors=True)
                    if target in ("installers", "all") and (state.meta_dir / "installers").is_dir():
                        shutil.rmtree(state.meta_dir / "installers", ignore_errors=True)
                    self._send_json({"ok": True, "message": f"Cleared {target} cache."})
                elif path == "/api/skins/add-file":
                    import base64
                    png_bytes = base64.b64decode(str(data.get("data_b64") or ""))
                    entry = add_skin_bytes_to_library(
                        state.meta_dir,
                        png_bytes,
                        str(data.get("name") or Path(str(data.get("filename") or "skin.png")).stem),
                        variant=str(data.get("variant") or "classic"),
                    )
                    self._send_json({"ok": True, "entry": entry, "message": f"Saved '{entry['name']}' to library."})

                elif path == "/api/skins/upload-file":
                    import base64
                    png_bytes = base64.b64decode(str(data.get("data_b64") or ""))
                    validate_skin_png_bytes(png_bytes)
                    var = normalize_skin_variant(data.get("variant"))
                    fname = str(data.get("filename") or "skin.png")
                    nm = str(data.get("name") or Path(fname).stem)
                    if data.get("save", True):
                        add_skin_bytes_to_library(state.meta_dir, png_bytes, nm, variant=var)
                    if not state.runner.start(
                        f"Upload Skin ({nm})",
                        lambda: upload_skin_bytes_to_mojang(state.meta_dir, png_bytes, variant=var, filename=fname),
                    ):
                        raise RuntimeError(f"Busy with '{state.runner.current_task}'.")
                    self._send_json({"ok": True, "message": f"Uploading '{nm}' ({var}) to Mojang..."})

                elif path == "/api/skins/add-url":
                    entry = add_skin_from_url(
                        state.meta_dir,
                        str(data.get("url") or ""),
                        name=str(data.get("name") or ""),
                        variant=str(data.get("variant") or "classic"),
                    )
                    self._send_json({"ok": True, "entry": entry, "message": f"Saved '{entry['name']}' from URL."})

                elif path == "/api/skins/upload-url":
                    url = str(data.get("url") or "")
                    var = normalize_skin_variant(data.get("variant"))
                    nm = str(data.get("name") or "")
                    save_lib = bool(data.get("save", True))
                    if not state.runner.start(
                        "Upload Skin URL",
                        lambda: apply_skin_from_url(state.meta_dir, url, variant=var, save_to_library=save_lib, name=nm),
                    ):
                        raise RuntimeError(f"Busy with '{state.runner.current_task}'.")
                    self._send_json({"ok": True, "message": f"Applying skin from URL ({var})..."})

                elif path == "/api/skins/add-player":
                    entry = add_skin_from_player(state.meta_dir, str(data.get("username") or ""))
                    self._send_json({"ok": True, "entry": entry, "message": f"Imported skin for '{entry['name']}'."})

                elif path == "/api/skins/apply":
                    sid = str(data.get("id") or "")
                    entry = find_library_skin(state.meta_dir, sid)
                    if not entry:
                        raise RuntimeError("Skin not found in library.")
                    if not state.runner.start(
                        f"Apply Skin ({entry['name']})",
                        lambda: apply_library_skin(state.meta_dir, sid),
                    ):
                        raise RuntimeError(f"Busy with '{state.runner.current_task}'.")
                    self._send_json({"ok": True, "message": f"Applying '{entry['name']}' to Mojang..."})

                elif path == "/api/skins/toggle-variant":
                    entry = toggle_library_skin_variant(state.meta_dir, str(data.get("id") or ""))
                    self._send_json({"ok": True, "entry": entry})

                elif path == "/api/skins/delete":
                    delete_skin_from_library(state.meta_dir, str(data.get("id") or ""))
                    self._send_json({"ok": True})

                elif path == "/api/skins/browse":
                    items, warns, next_cur = search_online_skins(
                        query=str(data.get("query") or ""),
                        source=str(data.get("source") or "all"),
                        page=int(data.get("page") or 1),
                        limit=int(data.get("limit") or 24),
                        after=data.get("after") or None,
                    )
                    self._send_json({"results": items, "warnings": warns, "next_cursor": next_cur})

                elif path == "/api/skins/reset":
                    if not state.runner.start("Reset Skin", lambda: reset_mc_skin(state.meta_dir)):
                        raise RuntimeError(f"Busy with '{state.runner.current_task}'.")
                    self._send_json({"ok": True, "message": "Resetting Minecraft skin to default..."})


                else:
                    self._send_json({"error": "Not found"}, status=404)
            except Exception as exc:
                self._send_json({"error": str(exc)}, status=400)

    class _ThreadingServer(http.server.ThreadingHTTPServer):
        allow_reuse_address = True
        daemon_threads = True

    server = _ThreadingServer((host, int(port)), _Handler)
    actual_port = server.server_address[1]
    browse_host = "127.0.0.1" if host in ("0.0.0.0", "::", "") else host
    url = f"http://{browse_host}:{actual_port}"

    print()
    print("=" * 64)
    print(f" Minecraft Launcher WebUI v{LAUNCHER_VERSION}")
    print("=" * 64)
    print(f"  Local URL : {url}")
    if host == "0.0.0.0":
        print(f"  LAN URL   : http://{get_local_lan_ip()}:{actual_port}")
        if not auth_token:
            print("  [WARN] Bound to 0.0.0.0 without --token! Consider passing --token <secret>.")
    if auth_token:
        print("  Auth      : Token protection enabled (--token)")
    print("  Press Ctrl+C in this terminal to stop the WebUI server.")
    print("=" * 64)
    print()

    if open_browser:
        try:
            webbrowser.open(url)
        except Exception:
            pass

    try:
        server.serve_forever()
        return 0
    except KeyboardInterrupt:
        print("\n[WEBUI] Shutting down WebUI server...")
        return 0
    finally:
        state.runner.shutdown_server_on_exit()
        server.server_close()


# ============================================================
# CLI PARSERS (STEP 5 SUBCOMMANDS + LEGACY FLAT FLAGS) & MAIN
# ============================================================

SUBCOMMANDS = {
    "play",
    "server",
    "install",
    "search",
    "info",
    "list",
    "remove",
    "modpack",
    "auth",
    "profile",
    "versions",
    "cache",
    "skin",
    "skins",
    "doctor",
    "wizard",
    "shell",
    "tui",
    "gui",
    "webui",
    "web",
}


def build_legacy_parser() -> argparse.ArgumentParser:
    """Backwards-compatible flat-flag CLI parser (Steps 1-4)."""
    p = argparse.ArgumentParser(
        prog="fabric",
        description="Cross-platform Minecraft Client & Server Launcher (flat flags).",
    )
    p.add_argument("--meta", type=str, default=None, help="Shared metadata directory.")
    p.add_argument("--profile", type=str, default=None, help="Client profile/instance directory.")
    p.add_argument("--gamedir", type=str, default=None, help="Sets both --meta and --profile.")
    p.add_argument("--server", action="store_true", help="Run in dedicated server mode.")
    p.add_argument("--server-dir", type=str, default=None, help="Server instance directory.")
    p.add_argument("--loader", type=str, default=None, help="Client or server loader name.")
    p.add_argument("--mc-version", type=str, default=None, help="Minecraft version (or 'latest').")
    p.add_argument("--loader-version", "--fabric-loader", dest="loader_version", type=str, default=None)
    p.add_argument("--arclight-loader", type=str, default=None, choices=ARCLIGHT_MOD_LOADERS)
    p.add_argument("--custom-path", type=str, default=None, help="Path for --loader custom.")
    p.add_argument("--custom-main-class", type=str, default=None)
    p.add_argument("--java-path", type=str, default=None, help="Explicit Java binary/home path.")
    p.add_argument("--modpack", "--mrpack", dest="modpack", type=str, default=None)
    p.add_argument("--min-mem", type=str, default=MIN_MEMORY)
    p.add_argument("--max-mem", type=str, default=MAX_MEMORY)
    p.add_argument("--extra-jvm-args", type=str, default=None)
    p.add_argument("--extra-game-args", type=str, default=None)
    p.add_argument("--offline", type=str, default=None, help="Offline client username.")
    p.add_argument("--client-id", type=str, default=DEFAULT_MS_CLIENT_ID)
    p.add_argument("--reauth", action="store_true")
    p.add_argument("--accept-eula", action="store_true")
    p.add_argument("--server-port", type=int, default=None)
    p.add_argument("--gui", action="store_true", help="Show vanilla server GUI window.")
    p.add_argument("--port-forward", action="store_true", help="Opt-in UPnP/NAT-PMP port forwarding.")
    p.add_argument("--keep-port-forward", action="store_true")
    p.add_argument("--tunnel", type=str, default=None, choices=TUNNEL_PROVIDERS)
    p.add_argument("--tunnel-target", type=str, default=None)
    p.add_argument("--tunnel-cmd", type=str, default=None)
    p.add_argument("--install", action="append", default=[], help="Content spec to install (repeatable).")
    p.add_argument("--content-type", type=str, default="auto")
    p.add_argument("--source", type=str, default="auto")
    p.add_argument("--world", type=str, default=None)
    p.add_argument("--no-deps", action="store_true")
    p.add_argument("--force-reinstall", action="store_true")
    p.add_argument("--list-installed", action="store_true")
    p.add_argument("--uninstall", type=str, default=None)
    p.add_argument("--launch", action="store_true", help="Launch after installing/picking.")
    p.add_argument("--search", nargs="?", const="", default=None, help="Search content repositories.")
    p.add_argument("--search-source", type=str, default="auto")
    p.add_argument("--category", action="append", default=[])
    p.add_argument("--author", type=str, default=None)
    p.add_argument("--min-downloads", type=int, default=0)
    p.add_argument("--side-filter", type=str, default="any", choices=SIDE_FILTER_OPTIONS)
    p.add_argument("--open-source", action="store_true")
    p.add_argument("--license", type=str, default=None)
    p.add_argument("--include-premium", action="store_true")
    p.add_argument("--sort", type=str, default="relevance", choices=SEARCH_SORT_OPTIONS)
    p.add_argument("--sort-order", type=str, default="desc", choices=("asc", "desc"))
    p.add_argument("--limit", type=int, default=15)
    p.add_argument("--page", type=int, default=1)
    p.add_argument("--pick", type=str, default=None)
    p.add_argument("--no-prompt", action="store_true")
    p.add_argument("--info", type=str, default=None)
    p.add_argument("--json", action="store_true", dest="as_json")
    p.add_argument("--cf-api-key", type=str, default=DEFAULT_CF_API_KEY)
    p.add_argument("--mods-cache", type=str, default=str(DEFAULT_MODS_CACHE_DIR))
    p.add_argument("--no-color", action="store_true")
    p.add_argument("--debug", action="store_true")
    return p


def build_subcommand_parser() -> argparse.ArgumentParser:
    """Dedicated Step 5 CLI parser with structured subcommands."""
    p = argparse.ArgumentParser(
        prog="fabric",
        description=(
            f"Cross-Platform Minecraft Launcher CLI v{LAUNCHER_VERSION}\n"
            "Run with no arguments for the interactive wizard, `fabric gui` for the desktop GUI,\n"
            "`fabric tui` for the full-screen TUI, or `--legacy-help` for flat flags."
        ),
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    p.add_argument("--meta", type=str, default=None, help="Shared metadata directory.")
    p.add_argument("--mods-cache", type=str, default=str(DEFAULT_MODS_CACHE_DIR))
    p.add_argument("--cf-api-key", type=str, default=DEFAULT_CF_API_KEY)
    p.add_argument("--no-color", action="store_true")
    p.add_argument("--debug", action="store_true")
    p.add_argument("--legacy-help", action="store_true", help="Show flat-flag help.")

    sub = p.add_subparsers(dest="subcommand", title="Commands")

    # play
    sp_play = sub.add_parser("play", help="Launch a Minecraft client (or saved profile).")
    sp_play.add_argument("instance", nargs="?", default=None, help="Optional saved profile name.")
    sp_play.add_argument("-l", "--loader", type=str, default=None, choices=CLIENT_LOADERS)
    sp_play.add_argument("-v", "--mc-version", type=str, default=None)
    sp_play.add_argument("--loader-version", type=str, default=None)
    sp_play.add_argument("-p", "--profile", "--dir", dest="profile_dir", type=str, default=None)
    sp_play.add_argument("--modpack", "--mrpack", dest="modpack", type=str, default=None)
    sp_play.add_argument("--custom-path", type=str, default=None)
    sp_play.add_argument("--java-path", type=str, default=None)
    sp_play.add_argument("--min-mem", type=str, default=None)
    sp_play.add_argument("--max-mem", type=str, default=None)
    sp_play.add_argument("--offline", type=str, default=None)
    sp_play.add_argument("--client-id", type=str, default=DEFAULT_MS_CLIENT_ID)
    sp_play.add_argument("--reauth", action="store_true")

    # server
    sp_srv = sub.add_parser("server", help="Launch a Minecraft server (or saved server profile).")
    sp_srv.add_argument("instance", nargs="?", default=None, help="Optional saved server profile name.")
    sp_srv.add_argument("-l", "--loader", type=str, default=None, choices=SERVER_LOADERS)
    sp_srv.add_argument("-v", "--mc-version", type=str, default=None)
    sp_srv.add_argument("--loader-version", type=str, default=None)
    sp_srv.add_argument("--arclight-loader", type=str, default=None, choices=ARCLIGHT_MOD_LOADERS)
    sp_srv.add_argument("-d", "--dir", "--server-dir", dest="server_dir", type=str, default=None)
    sp_srv.add_argument("--modpack", "--mrpack", dest="modpack", type=str, default=None)
    sp_srv.add_argument("--custom-path", type=str, default=None)
    sp_srv.add_argument("--java-path", type=str, default=None)
    sp_srv.add_argument("--min-mem", type=str, default=None)
    sp_srv.add_argument("--max-mem", type=str, default=None)
    sp_srv.add_argument("--accept-eula", action="store_true")
    sp_srv.add_argument("--port", "--server-port", dest="server_port", type=int, default=None)
    sp_srv.add_argument("--gui", action="store_true")
    sp_srv.add_argument("--port-forward", action="store_true")
    sp_srv.add_argument("--keep-port-forward", action="store_true")
    sp_srv.add_argument("--tunnel", type=str, default=None, choices=TUNNEL_PROVIDERS)
    sp_srv.add_argument("--tunnel-target", type=str, default=None)
    sp_srv.add_argument("--tunnel-cmd", type=str, default=None)

    # install
    sp_inst = sub.add_parser("install", help="Install mods, plugins, packs, shaders, or combos.")
    sp_inst.add_argument("specs", nargs="+", help="Content specs or URLs.")
    sp_inst.add_argument("--instance", type=str, default=None, help="Target saved profile name.")
    sp_inst.add_argument("-p", "-d", "--profile", "--dir", dest="target_dir", type=str, default=None)
    sp_inst.add_argument("--server", action="store_true")
    sp_inst.add_argument("-t", "--content-type", type=str, default="auto")
    sp_inst.add_argument("-s", "--source", type=str, default="auto")
    sp_inst.add_argument("-l", "--loader", type=str, default=None)
    sp_inst.add_argument("-v", "--mc-version", type=str, default=None)
    sp_inst.add_argument("--world", type=str, default=None)
    sp_inst.add_argument("--no-deps", action="store_true")
    sp_inst.add_argument("--force-reinstall", action="store_true")

    # search
    sp_srch = sub.add_parser("search", help="Search repositories with filters, sorting & install.")
    sp_srch.add_argument("query", nargs="*", help="Search terms (blank to browse).")
    sp_srch.add_argument("--instance", type=str, default=None)
    sp_srch.add_argument("-p", "-d", "--profile", "--dir", dest="target_dir", type=str, default=None)
    sp_srch.add_argument("--server", action="store_true")
    sp_srch.add_argument("-t", "--content-type", type=str, default="auto")
    sp_srch.add_argument("-s", "--source", "--search-source", dest="search_source", type=str, default="auto")
    sp_srch.add_argument("-l", "--loader", type=str, default=None)
    sp_srch.add_argument("-v", "--mc-version", type=str, default=None)
    sp_srch.add_argument("--category", action="append", default=[])
    sp_srch.add_argument("--author", type=str, default=None)
    sp_srch.add_argument("--min-downloads", type=int, default=0)
    sp_srch.add_argument("--side-filter", type=str, default="any", choices=SIDE_FILTER_OPTIONS)
    sp_srch.add_argument("--open-source", action="store_true")
    sp_srch.add_argument("--license", type=str, default=None)
    sp_srch.add_argument("--include-premium", action="store_true")
    sp_srch.add_argument("--sort", type=str, default="relevance", choices=SEARCH_SORT_OPTIONS)
    sp_srch.add_argument("--sort-order", type=str, default="desc", choices=("asc", "desc"))
    sp_srch.add_argument("--limit", type=int, default=15)
    sp_srch.add_argument("--page", type=int, default=1)
    sp_srch.add_argument("--pick", type=str, default=None)
    sp_srch.add_argument("--world", type=str, default=None)
    sp_srch.add_argument("--no-prompt", action="store_true")
    sp_srch.add_argument("--json", action="store_true", dest="as_json")

    # info
    sp_info = sub.add_parser("info", help="Inspect detailed metadata for a project.")
    sp_info.add_argument("spec", type=str)
    sp_info.add_argument("--json", action="store_true", dest="as_json")

    # list / remove
    sp_list = sub.add_parser("list", help="List tracked installed content in an instance.")
    sp_list.add_argument("--instance", type=str, default=None)
    sp_list.add_argument("-p", "-d", "--profile", "--dir", dest="target_dir", type=str, default=None)
    sp_list.add_argument("--json", action="store_true", dest="as_json")

    sp_rem = sub.add_parser("remove", help="Uninstall tracked content from an instance.")
    sp_rem.add_argument("query", type=str)
    sp_rem.add_argument("--instance", type=str, default=None)
    sp_rem.add_argument("-p", "-d", "--profile", "--dir", dest="target_dir", type=str, default=None)

    # modpack
    sp_mp = sub.add_parser("modpack", help="Inspect or install a modpack archive/URL.")
    mp_sub = sp_mp.add_subparsers(dest="mp_cmd", required=True)
    mp_insp = mp_sub.add_parser("inspect", help="Inspect modpack metadata.")
    mp_insp.add_argument("source", type=str)
    mp_insp.add_argument("--json", action="store_true", dest="as_json")
    mp_inst = mp_sub.add_parser("install", help="Install modpack into a directory.")
    mp_inst.add_argument("source", type=str)
    mp_inst.add_argument("-p", "-d", "--dir", dest="target_dir", type=str, required=True)
    mp_inst.add_argument("--server", action="store_true")

    # auth
    sp_auth = sub.add_parser("auth", help="Manage Microsoft account login session.")
    auth_sub = sp_auth.add_subparsers(dest="auth_cmd", required=True)
    a_login = auth_sub.add_parser("login", help="Sign in with Microsoft.")
    a_login.add_argument("--reauth", action="store_true")
    a_login.add_argument("--client-id", type=str, default=DEFAULT_MS_CLIENT_ID)
    auth_sub.add_parser("status", help="Show cached authentication status.")
    auth_sub.add_parser("logout", help="Delete cached Microsoft session.")

    # profile
    sp_prof = sub.add_parser("profile", help="Manage saved client & server profiles.")
    pr_sub = sp_prof.add_subparsers(dest="prof_cmd", required=True)
    pr_list = pr_sub.add_parser("list", help="List saved profiles.")
    pr_list.add_argument("--json", action="store_true", dest="as_json")
    pr_create = pr_sub.add_parser("create", help="Create or update a saved profile.")
    pr_create.add_argument("name", type=str)
    pr_create.add_argument("--server", action="store_true")
    pr_create.add_argument("-l", "--loader", type=str, default=None)
    pr_create.add_argument("-v", "--mc-version", type=str, default=DEFAULT_MC_VERSION)
    pr_create.add_argument("--loader-version", type=str, default=None)
    pr_create.add_argument("-d", "--dir", dest="target_dir", type=str, required=True)
    pr_create.add_argument("--min-mem", type=str, default=MIN_MEMORY)
    pr_create.add_argument("--max-mem", type=str, default=MAX_MEMORY)
    pr_create.add_argument("--offline", type=str, default=None)
    pr_show = pr_sub.add_parser("show", help="Show profile JSON.")
    pr_show.add_argument("name", type=str)
    pr_del = pr_sub.add_parser("delete", help="Delete saved profile entry.")
    pr_del.add_argument("name", type=str)

    # versions
    sp_ver = sub.add_parser("versions", help="List available versions for MC/loaders.")
    sp_ver.add_argument("kind", choices=("mc", "fabric", "quilt", "forge", "neoforge", "paper"))
    sp_ver.add_argument("mc_version", nargs="?", default=None)
    sp_ver.add_argument("--limit", type=int, default=20)
    sp_ver.add_argument("--json", action="store_true", dest="as_json")

    # cache
    sp_cache = sub.add_parser("cache", help="Inspect or clear launcher caches.")
    c_sub = sp_cache.add_subparsers(dest="cache_cmd", required=True)
    c_sub.add_parser("info", help="Show cache directories and sizes.")
    c_clr = c_sub.add_parser("clear", help="Clear cached files.")
    c_clr.add_argument("target", choices=("mods", "installers", "all"), default="mods", nargs="?")

    # skin (picker / library / file & URL upload)
    sp_skin = sub.add_parser("skin", aliases=["skins"], help="Manage local skin library & upload skins to Mojang.")
    sk_sub = sp_skin.add_subparsers(dest="skin_cmd", required=True)
    sk_list = sk_sub.add_parser("list", help="List skins saved in your local library.")
    sk_list.add_argument("--json", action="store_true", dest="as_json")
    sk_cur = sk_sub.add_parser("current", help="Show your currently active Mojang skin.")
    sk_cur.add_argument("--json", action="store_true", dest="as_json")
    sk_af = sk_sub.add_parser("add-file", help="Add a local PNG skin to your library.")
    sk_af.add_argument("path", type=str)
    sk_af.add_argument("--name", type=str, default=None)
    sk_af.add_argument("--variant", choices=SKIN_VARIANTS, default="classic")
    sk_au = sk_sub.add_parser("add-url", help="Download a PNG skin from URL into your library.")
    sk_au.add_argument("url", type=str)
    sk_au.add_argument("--name", type=str, default=None)
    sk_au.add_argument("--variant", choices=SKIN_VARIANTS, default="classic")
    sk_ap = sk_sub.add_parser("add-player", help="Import any Minecraft player's current skin into your library.")
    sk_ap.add_argument("username", type=str)
    sk_ap.add_argument("--name", type=str, default=None)
    sk_uf = sk_sub.add_parser("upload-file", help="Upload & apply a local PNG skin to your Minecraft account.")
    sk_uf.add_argument("path", type=str)
    sk_uf.add_argument("--variant", choices=SKIN_VARIANTS, default="classic")
    sk_uf.add_argument("--save", action="store_true", help="Also save to local skin library.")
    sk_uf.add_argument("--name", type=str, default=None)
    sk_uu = sk_sub.add_parser("upload-url", help="Apply a skin from a public PNG URL to your Minecraft account.")
    sk_uu.add_argument("url", type=str)
    sk_uu.add_argument("--variant", choices=SKIN_VARIANTS, default="classic")
    sk_uu.add_argument("--save", action="store_true", help="Also save to local skin library.")
    sk_uu.add_argument("--name", type=str, default=None)
    sk_apply = sk_sub.add_parser("apply", help="Apply a saved library skin by ID or name.")
    sk_apply.add_argument("query", type=str)
    sk_del = sk_sub.add_parser("delete", help="Delete a saved skin from your local library.")
    sk_del.add_argument("query", type=str)
    sk_sub.add_parser("reset", help="Reset your Minecraft account skin to Mojang's default.")
    sk_br = sk_sub.add_parser("browse", help="Search & browse online skins (MineSkin, Skindex, MinecraftSkins.net, SkinMC, Player).")
    sk_br.add_argument("query", nargs="*", help="Optional search keywords (leave blank for popular skins).")
    sk_br.add_argument("-s", "--source", choices=SKIN_BROWSER_SOURCES, default="all")
    sk_br.add_argument("--page", type=int, default=1)
    sk_br.add_argument("--limit", type=int, default=20)
    sk_br.add_argument("--pick", type=int, default=None, help="1-based index of a result to save to library.")
    sk_br.add_argument("--apply", action="store_true", help="With --pick, also upload & apply to your Minecraft account.")
    sk_br.add_argument("--json", action="store_true", dest="as_json")

    # doctor, wizard, shell, tui, gui
    sub.add_parser("doctor", help="Check Java, Git, tunnels, caches, and local launchers.")
    sub.add_parser("wizard", help="Run the interactive step-by-step setup wizard.")
    sub.add_parser("shell", help="Start an interactive `mc>` CLI shell REPL.")
    sp_tui = sub.add_parser("tui", help="Launch the full-screen interactive Terminal UI.")
    sp_tui.add_argument("--no-blessed", action="store_true", help="Force pure-stdlib ANSI backend.")
    sp_gui = sub.add_parser("gui", help="Launch the desktop GUI (pygame primary, stdlib tkinter fallback).")
    sp_gui.add_argument(
        "--backend",
        choices=("auto", "pygame", "tk"),
        default="auto",
        help="GUI backend to use (default: auto -> pygame if installed, else tkinter).",
    )
    sp_gui.add_argument("--no-pygame", action="store_true", help="Skip pygame and use built-in tkinter.")
    sp_gui.add_argument("--width", type=int, default=1180, help="Initial window width (default: 1180).")
    sp_gui.add_argument("--height", type=int, default=760, help="Initial window height (default: 760).")
    sp_web = sub.add_parser(
        "webui",
        aliases=["web"],
        help="Launch the zero-dependency browser WebUI.",
    )
    sp_web.add_argument("--host", type=str, default="127.0.0.1", help="Bind address (default: 127.0.0.1; use 0.0.0.0 for LAN).")
    sp_web.add_argument("--port", type=int, default=8765, help="HTTP port (default: 8765; 0 = auto free port).")
    sp_web.add_argument("--no-browser", action="store_true", help="Do not automatically open the browser.")
    sp_web.add_argument("--token", type=str, default=None, help="Optional access token (recommended when using --host 0.0.0.0).")

    return p


def _dispatch_legacy(argv: list[str]) -> int:
    """Handles flat-flag invocations from Steps 1-4."""
    args = build_legacy_parser().parse_args(argv)
    init_cli_color(no_color=args.no_color)

    base_dir = resolve_path(args.gamedir) if args.gamedir else DEFAULT_MC_DIR.resolve()
    meta_dir = resolve_path(args.meta) if args.meta else base_dir
    mods_cache_dir = resolve_path(args.mods_cache) if args.mods_cache else DEFAULT_MODS_CACHE_DIR
    instance_dir = (
        resolve_path(args.server_dir)
        if (args.server and args.server_dir)
        else (
            DEFAULT_SERVER_DIR.resolve()
            if (args.server and not args.profile and not args.gamedir)
            else (resolve_path(args.profile) if args.profile else base_dir)
        )
    )

    if args.info:
        info = inspect_content_info(args.info, cf_api_key=args.cf_api_key)
        if args.as_json:
            print(json.dumps(info, indent=2))
        else:
            print_content_info(info)
        return 0

    if args.list_installed:
        return list_installed_content(instance_dir)

    if args.uninstall:
        return uninstall_content(instance_dir, args.uninstall)

    loader = args.loader or (DEFAULT_SERVER_LOADER if args.server else DEFAULT_CLIENT_LOADER)
    mc_ver = args.mc_version
    loader_ver = args.loader_version

    if args.search is not None:
        if args.as_json or args.no_prompt or args.pick:
            results, warnings = search_content(
                query=args.search,
                sources_spec=args.search_source,
                content_type=args.content_type,
                mc_version=mc_ver,
                loader=args.loader,
                categories=args.category,
                author=args.author,
                min_downloads=args.min_downloads,
                side_filter=args.side_filter,
                open_source=args.open_source,
                license_filter=args.license,
                include_premium=args.include_premium,
                sort_by=args.sort,
                sort_order=args.sort_order,
                limit=args.limit,
                page=args.page,
                is_server=args.server,
                cf_api_key=args.cf_api_key,
            )
            if args.as_json:
                print(json.dumps({"results": results, "warnings": warnings}, indent=2))
                return 0
            print_search_results(results, args.search, args.page, args.sort, args.sort_order, warnings)
            if args.pick:
                if not results:
                    raise RuntimeError("No search results available to install with --pick.")
                for idx in parse_pick_selection(args.pick, len(results)):
                    it = results[idx - 1]
                    install_content_spec(
                        raw_spec=it["install_spec"],
                        instance_dir=instance_dir,
                        content_type=it.get("content_type") or args.content_type,
                        mc_version=mc_ver,
                        loader=args.loader,
                        is_server=args.server,
                        world=args.world,
                        resolve_deps=not args.no_deps,
                        force_reinstall=args.force_reinstall,
                        mods_cache_dir=mods_cache_dir,
                        cf_api_key=args.cf_api_key,
                    )
            if not args.launch:
                return 0
        else:
            return run_interactive_search(
                query=args.search,
                instance_dir=instance_dir,
                sources_spec=args.search_source,
                content_type=args.content_type,
                mc_version=mc_ver,
                loader=args.loader,
                categories=args.category,
                author=args.author,
                min_downloads=args.min_downloads,
                side_filter=args.side_filter,
                open_source=args.open_source,
                license_filter=args.license,
                include_premium=args.include_premium,
                sort_by=args.sort,
                sort_order=args.sort_order,
                limit=args.limit,
                page=args.page,
                is_server=args.server,
                world=args.world,
                resolve_deps=not args.no_deps,
                force_reinstall=args.force_reinstall,
                mods_cache_dir=mods_cache_dir,
                cf_api_key=args.cf_api_key,
            )

    if args.install:
        print()
        print("=" * 60)
        print(f" Installing {len(args.install)} Content Item(s)")
        print("=" * 60)
        for spec in args.install:
            install_content_spec(
                raw_spec=spec,
                instance_dir=instance_dir,
                content_type=args.content_type,
                default_source=args.source,
                mc_version=mc_ver,
                loader=args.loader,
                is_server=args.server,
                world=args.world,
                resolve_deps=not args.no_deps,
                force_reinstall=args.force_reinstall,
                mods_cache_dir=mods_cache_dir,
                cf_api_key=args.cf_api_key,
            )
        print("\n[INSTALL] All requested content installed successfully.")
        if not args.launch:
            return 0

    if args.modpack:
        pack_info = install_modpack(
            args.modpack,
            instance_dir,
            cf_api_key=args.cf_api_key,
            mods_cache_dir=mods_cache_dir,
            side="server" if args.server else "client",
        )
        if not mc_ver and pack_info.get("mc_version"):
            mc_ver = pack_info["mc_version"]
        if not args.loader and pack_info.get("loader"):
            loader = pack_info["loader"]
        if not loader_ver and pack_info.get("loader_version"):
            loader_ver = pack_info["loader_version"]

    extra_jvm = shlex.split(args.extra_jvm_args) if args.extra_jvm_args else []
    extra_game = shlex.split(args.extra_game_args) if args.extra_game_args else []

    if args.server:
        return build_and_launch_server(
            meta_dir=meta_dir,
            server_dir=instance_dir,
            loader=loader,
            mc_version=mc_ver,
            loader_version=loader_ver,
            arclight_loader=args.arclight_loader,
            custom_path=args.custom_path,
            java_path=args.java_path,
            min_memory=args.min_mem,
            max_memory=args.max_mem,
            extra_jvm_args=extra_jvm,
            extra_server_args=extra_game,
            accept_eula=args.accept_eula,
            server_port=args.server_port,
            show_gui=args.gui,
            port_forward=args.port_forward,
            keep_port_forward=args.keep_port_forward,
            tunnel=args.tunnel,
            tunnel_target=args.tunnel_target,
            tunnel_cmd=args.tunnel_cmd,
            debug=args.debug,
        )

    if args.offline:
        auth = {
            "username": args.offline,
            "uuid": uuid.uuid3(uuid.NAMESPACE_DNS, f"OfflinePlayer:{args.offline}").hex,
            "access_token": "0",
            "user_type": "legacy",
        }
    else:
        auth = authenticate(meta_dir, client_id=args.client_id, force_reauth=args.reauth)

    return build_and_launch_client(
        meta_dir=meta_dir,
        profile_dir=instance_dir,
        loader=loader,
        mc_version=mc_ver,
        loader_version=loader_ver,
        custom_path=args.custom_path,
        custom_main_class=args.custom_main_class,
        java_path=args.java_path,
        username=auth["username"],
        player_uuid=auth["uuid"],
        access_token=auth["access_token"],
        user_type=auth.get("user_type", "msa"),
        min_memory=args.min_mem,
        max_memory=args.max_mem,
        extra_jvm_args=extra_jvm,
        extra_game_args=extra_game,
        debug=args.debug,
    )


def _dispatch_subcommand(argv: list[str]) -> int:
    """Handles Step 5 structured CLI subcommands and Step 6 `tui`."""
    parser = build_subcommand_parser()
    args = parser.parse_args(argv)
    init_cli_color(no_color=args.no_color)

    if args.legacy_help:
        build_legacy_parser().print_help()
        return 0

    meta_dir = resolve_path(args.meta) if args.meta else DEFAULT_MC_DIR.resolve()
    mods_cache_dir = resolve_path(args.mods_cache) if args.mods_cache else DEFAULT_MODS_CACHE_DIR
    cmd = args.subcommand

    if not cmd:
        parser.print_help()
        return 0

    if cmd == "tui":
        return run_tui(
            meta_dir=meta_dir,
            mods_cache_dir=mods_cache_dir,
            cf_api_key=args.cf_api_key,
            force_stdlib=args.no_blessed,
        )

    if cmd == "gui":
        chosen_backend = "tk" if args.no_pygame else args.backend
        return run_gui(
            meta_dir=meta_dir,
            mods_cache_dir=mods_cache_dir,
            cf_api_key=args.cf_api_key,
            backend=chosen_backend,
            width=args.width,
            height=args.height,
        )

    if cmd in ("webui", "web"):
        return run_webui(
            meta_dir=meta_dir,
            mods_cache_dir=mods_cache_dir,
            cf_api_key=args.cf_api_key,
            host=args.host,
            port=args.port,
            open_browser=not args.no_browser,
            auth_token=args.token,
        )

    if cmd == "wizard":
        return run_interactive_wizard(meta_dir, mods_cache_dir, cf_api_key=args.cf_api_key)

    if cmd in ("skin", "skins"):
        scmd = args.skin_cmd
        if scmd == "list":
            items = load_skin_library(meta_dir)
            if args.as_json:
                print(json.dumps(items, indent=2))
                return 0
            if not items:
                print("No skins in your local library yet. Use `skin add-file`, `skin add-url`, or `skin add-player`.")
                return 0
            print(f"\nSkin Library ({len(items)} saved in {_skins_dir(meta_dir)}):")
            for s in items:
                print(f"  - [{s['id']}] {s['name']:<22} ({s['variant']}, {s.get('width', 64)}x{s.get('height', 64)})  added {s.get('added_at', '')}")
            return 0
        if scmd == "current":
            info = fetch_active_mc_skin(meta_dir, allow_interactive=True)
            if args.as_json:
                print(json.dumps(info, indent=2))
                return 0
            print(f"  Username : {info['username']}")
            print(f"  Model    : {info['variant']}")
            print(f"  Skin URL : {info['url'] or '(default)'}")
            if info.get("active_cape"):
                print(f"  Cape     : {info['active_cape']}")
            return 0
        if scmd == "add-file":
            add_skin_from_file(meta_dir, args.path, name=args.name, variant=args.variant)
            return 0
        if scmd == "add-url":
            add_skin_from_url(meta_dir, args.url, name=args.name, variant=args.variant)
            return 0
        if scmd == "add-player":
            add_skin_from_player(meta_dir, args.username, name=args.name)
            return 0
        if scmd == "upload-file":
            apply_skin_from_file(meta_dir, args.path, variant=args.variant, save_to_library=args.save, name=args.name)
            return 0
        if scmd == "upload-url":
            apply_skin_from_url(meta_dir, args.url, variant=args.variant, save_to_library=args.save, name=args.name)
            return 0
        if scmd == "apply":
            apply_library_skin(meta_dir, args.query)
            return 0
        if scmd == "delete":
            delete_skin_from_library(meta_dir, args.query)
            return 0
        if scmd == "reset":
            reset_mc_skin(meta_dir)
            return 0
        if scmd == "browse":
            q_str = " ".join(args.query).strip()
            items, warns, _cur = search_online_skins(query=q_str, source=args.source, page=args.page, limit=args.limit)
            if args.as_json:
                print(json.dumps({"results": items, "warnings": warns}, indent=2))
                return 0
            for w in warns:
                print(f"[WARN] {w}")
            if not items:
                print("No online skins found. Try another --source or broader keywords.")
                return 0
            print(f"\nOnline Skins ({args.source}, page {args.page}):")
            for idx, it in enumerate(items, 1):
                print(f"  {idx:>2}. [{it['source']:<10}] {it['name']:<28} ({it['variant']})  {it['skin_url']}")
            if args.pick is not None:
                if not (1 <= args.pick <= len(items)):
                    raise RuntimeError(f"--pick must be between 1 and {len(items)}.")
                chosen = items[args.pick - 1]
                if args.apply:
                    apply_skin_from_url(meta_dir, chosen["skin_url"], variant=chosen.get("variant", "classic"), save_to_library=True, name=chosen["name"])
                else:
                    add_skin_from_url(meta_dir, chosen["skin_url"], name=chosen["name"], variant=chosen.get("variant", "classic"))
            return 0
        return 0

    if cmd == "doctor":
        return run_doctor(meta_dir, mods_cache_dir)

    if cmd == "shell":
        print(f"Minecraft Launcher Shell v{LAUNCHER_VERSION} (type 'help' or 'exit')")
        while True:
            try:
                line = input("mc> ").strip()
            except (EOFError, KeyboardInterrupt):
                print()
                return 0
            if not line:
                continue
            if line.lower() in ("exit", "quit", "q"):
                return 0
            if line.lower() == "help":
                parser.print_help()
                continue
            try:
                tokens = shlex.split(line)
                main(tokens)
            except SystemExit:
                pass
            except Exception as exc:
                print(f"[ERROR] {exc}")

    if cmd == "info":
        info = inspect_content_info(args.spec, cf_api_key=args.cf_api_key)
        if args.as_json:
            print(json.dumps(info, indent=2))
        else:
            print_content_info(info)
        return 0

    if cmd == "versions":
        vers = _fetch_loader_versions(args.kind, args.mc_version, limit=args.limit)
        if args.as_json:
            print(json.dumps(vers, indent=2))
        else:
            print(f"\nAvailable {args.kind} versions" + (f" (MC {args.mc_version})" if args.mc_version else "") + ":")
            for v in vers:
                print(f"  - {v}")
        return 0

    if cmd == "cache":
        if args.cache_cmd == "info":
            msz, mcnt = _dir_size_and_count(mods_cache_dir)
            isz, icnt = _dir_size_and_count(meta_dir / "installers")
            print(f"  Mods Cache       : {mods_cache_dir} ({mcnt} files, {format_bytes(msz)})")
            print(f"  Installers Cache : {meta_dir / 'installers'} ({icnt} files, {format_bytes(isz)})")
            return 0
        if args.cache_cmd == "clear":
            if args.target in ("mods", "all") and mods_cache_dir.is_dir():
                shutil.rmtree(mods_cache_dir, ignore_errors=True)
                print(f"[CACHE] Cleared {mods_cache_dir}")
            if args.target in ("installers", "all") and (meta_dir / "installers").is_dir():
                shutil.rmtree(meta_dir / "installers", ignore_errors=True)
                print(f"[CACHE] Cleared {meta_dir / 'installers'}")
            return 0

    if cmd == "auth":
        auth_file = meta_dir / "auth_cache.json"
        if args.auth_cmd == "login":
            authenticate(meta_dir, client_id=args.client_id, force_reauth=args.reauth)
            return 0
        if args.auth_cmd == "logout":
            if auth_file.is_file():
                auth_file.unlink()
                print("[AUTH] Logged out (deleted cached session).")
            else:
                print("[AUTH] No cached session found.")
            return 0
        if args.auth_cmd == "status":
            if not auth_file.is_file():
                print("[AUTH] Not signed in.")
                return 0
            ad = json.loads(auth_file.read_text(encoding="utf-8"))
            valid = ad.get("expires_at", 0) > time.time() + 60
            print(f"  Username : {ad.get('username', '?')}")
            print(f"  UUID     : {ad.get('uuid', '?')}")
            print(f"  Status   : {'Active' if valid else 'Expired (will auto-refresh)'}")
            return 0

    if cmd == "profile":
        profiles = load_saved_profiles(meta_dir)
        if args.prof_cmd == "list":
            if args.as_json:
                print(json.dumps(profiles, indent=2))
                return 0
            if not profiles:
                print("No saved profiles yet. Create one with `fabric profile create <name> --dir <path>`.")
                return 0
            for k in sorted(profiles):
                pr = profiles[k]
                side = "server" if pr.get("server") else "client"
                print(f"  - {k:<18} [{side}] {pr.get('loader')}/{pr.get('mc_version')} -> {pr.get('dir')}")
            return 0
        if args.prof_cmd == "create":
            ld = args.loader or (DEFAULT_SERVER_LOADER if args.server else DEFAULT_CLIENT_LOADER)
            profiles[args.name] = {
                "name": args.name,
                "server": bool(args.server),
                "loader": ld,
                "loader_version": args.loader_version,
                "mc_version": args.mc_version,
                "dir": str(resolve_path(args.target_dir)),
                "min_mem": args.min_mem,
                "max_mem": args.max_mem,
                "offline": args.offline,
            }
            save_saved_profiles(meta_dir, profiles)
            print(f"[PROFILE] Saved '{args.name}' -> {profiles[args.name]['dir']}")
            return 0
        if args.prof_cmd == "show":
            pr = get_saved_profile(meta_dir, args.name)
            if not pr:
                raise RuntimeError(f"Profile '{args.name}' not found.")
            print(json.dumps(pr, indent=2))
            return 0
        if args.prof_cmd == "delete":
            if args.name not in profiles:
                raise RuntimeError(f"Profile '{args.name}' not found.")
            del profiles[args.name]
            save_saved_profiles(meta_dir, profiles)
            print(f"[PROFILE] Deleted '{args.name}'.")
            return 0

    if cmd == "modpack":
        if args.mp_cmd == "inspect":
            info, tmp_p, is_tmp = inspect_modpack_source(args.source)
            try:
                if args.as_json:
                    print(json.dumps(info, indent=2))
                else:
                    print(f"  Format  : {info['format_label']}")
                    print(f"  Name    : {info['name']} {info.get('version_id', '')}".strip())
                    print(f"  MC Ver  : {info.get('mc_version') or 'unknown'}")
                    print(f"  Loader  : {info.get('loader') or 'unknown'} ({info.get('loader_version') or 'latest'})")
                return 0
            finally:
                if is_tmp and tmp_p.exists():
                    tmp_p.unlink(missing_ok=True)
        install_modpack(
            args.source,
            resolve_path(args.target_dir),
            cf_api_key=args.cf_api_key,
            mods_cache_dir=mods_cache_dir,
            side="server" if args.server else "client",
        )
        return 0

    # Resolve optional --instance profile for list, remove, install, search
    def _resolve_target(inst_name: str | None, explicit_dir: str | None, srv_flag: bool = False):
        pr = get_saved_profile(meta_dir, inst_name) if inst_name else None
        if inst_name and not pr:
            raise RuntimeError(f"Saved profile '{inst_name}' not found.")
        tdir = (
            resolve_path(explicit_dir)
            if explicit_dir
            else (resolve_path(pr["dir"]) if pr else (DEFAULT_SERVER_DIR if srv_flag else meta_dir))
        )
        is_srv = bool(srv_flag or (pr and pr.get("server")))
        return pr, tdir, is_srv

    if cmd == "list":
        _, tdir, _ = _resolve_target(args.instance, args.target_dir)
        if args.as_json:
            print(json.dumps(load_installed_manifest(tdir), indent=2))
            return 0
        return list_installed_content(tdir)

    if cmd == "remove":
        _, tdir, _ = _resolve_target(args.instance, args.target_dir)
        return uninstall_content(tdir, args.query)

    if cmd == "install":
        pr, tdir, is_srv = _resolve_target(args.instance, args.target_dir, args.server)
        mc_v = args.mc_version or (pr.get("mc_version") if pr else None)
        ld = args.loader or (pr.get("loader") if pr else None)
        for spec in args.specs:
            install_content_spec(
                raw_spec=spec,
                instance_dir=tdir,
                content_type=args.content_type,
                default_source=args.source,
                mc_version=mc_v,
                loader=ld,
                is_server=is_srv,
                world=args.world,
                resolve_deps=not args.no_deps,
                force_reinstall=args.force_reinstall,
                mods_cache_dir=mods_cache_dir,
                cf_api_key=args.cf_api_key,
            )
        return 0

    if cmd == "search":
        pr, tdir, is_srv = _resolve_target(args.instance, args.target_dir, args.server)
        mc_v = args.mc_version or (pr.get("mc_version") if pr else None)
        ld = args.loader or (pr.get("loader") if pr else None)
        q_str = " ".join(args.query).strip()
        if args.as_json or args.no_prompt or args.pick:
            results, warnings = search_content(
                query=q_str,
                sources_spec=args.search_source,
                content_type=args.content_type,
                mc_version=mc_v,
                loader=ld,
                categories=args.category,
                author=args.author,
                min_downloads=args.min_downloads,
                side_filter=args.side_filter,
                open_source=args.open_source,
                license_filter=args.license,
                include_premium=args.include_premium,
                sort_by=args.sort,
                sort_order=args.sort_order,
                limit=args.limit,
                page=args.page,
                is_server=is_srv,
                cf_api_key=args.cf_api_key,
            )
            if args.as_json:
                print(json.dumps({"results": results, "warnings": warnings}, indent=2))
                return 0
            print_search_results(results, q_str, args.page, args.sort, args.sort_order, warnings)
            if args.pick:
                for idx in parse_pick_selection(args.pick, len(results)):
                    it = results[idx - 1]
                    install_content_spec(
                        raw_spec=it["install_spec"],
                        instance_dir=tdir,
                        content_type=it.get("content_type") or args.content_type,
                        mc_version=mc_v,
                        loader=ld,
                        is_server=is_srv,
                        world=args.world,
                        mods_cache_dir=mods_cache_dir,
                        cf_api_key=args.cf_api_key,
                    )
            return 0
        return run_interactive_search(
            query=q_str,
            instance_dir=tdir,
            sources_spec=args.search_source,
            content_type=args.content_type,
            mc_version=mc_v,
            loader=ld,
            categories=args.category,
            author=args.author,
            min_downloads=args.min_downloads,
            side_filter=args.side_filter,
            open_source=args.open_source,
            license_filter=args.license,
            include_premium=args.include_premium,
            sort_by=args.sort,
            sort_order=args.sort_order,
            limit=args.limit,
            page=args.page,
            is_server=is_srv,
            world=args.world,
            mods_cache_dir=mods_cache_dir,
            cf_api_key=args.cf_api_key,
        )

    if cmd == "play":
        pr, pdir, _ = _resolve_target(args.instance, args.profile_dir, False)
        loader = args.loader or (pr.get("loader") if pr else DEFAULT_CLIENT_LOADER)
        mc_ver = args.mc_version or (pr.get("mc_version") if pr else None)
        ld_ver = args.loader_version or (pr.get("loader_version") if pr else None)
        if args.modpack:
            pinfo = install_modpack(
                args.modpack, pdir, cf_api_key=args.cf_api_key, mods_cache_dir=mods_cache_dir, side="client"
            )
            mc_ver = mc_ver or pinfo.get("mc_version")
            if not args.loader and pinfo.get("loader"):
                loader = pinfo["loader"]
            ld_ver = ld_ver or pinfo.get("loader_version")
        offline_u = args.offline or (pr.get("offline") if pr else None)
        if offline_u:
            auth = {
                "username": offline_u,
                "uuid": uuid.uuid3(uuid.NAMESPACE_DNS, f"OfflinePlayer:{offline_u}").hex,
                "access_token": "0",
                "user_type": "legacy",
            }
        else:
            auth = authenticate(meta_dir, client_id=args.client_id, force_reauth=args.reauth)
        return build_and_launch_client(
            meta_dir=meta_dir,
            profile_dir=pdir,
            loader=loader,
            mc_version=mc_ver,
            loader_version=ld_ver,
            custom_path=args.custom_path or (pr.get("custom_path") if pr else None),
            custom_main_class=None,
            java_path=args.java_path or (pr.get("java_path") if pr else None),
            username=auth["username"],
            player_uuid=auth["uuid"],
            access_token=auth["access_token"],
            user_type=auth.get("user_type", "msa"),
            min_memory=args.min_mem or (pr.get("min_mem") if pr else MIN_MEMORY),
            max_memory=args.max_mem or (pr.get("max_mem") if pr else MAX_MEMORY),
            extra_jvm_args=[],
            extra_game_args=[],
            debug=args.debug,
        )

    if cmd == "server":
        pr, sdir, _ = _resolve_target(args.instance, args.server_dir, True)
        loader = args.loader or (pr.get("loader") if pr else DEFAULT_SERVER_LOADER)
        mc_ver = args.mc_version or (pr.get("mc_version") if pr else None)
        ld_ver = args.loader_version or (pr.get("loader_version") if pr else None)
        if args.modpack:
            pinfo = install_modpack(
                args.modpack, sdir, cf_api_key=args.cf_api_key, mods_cache_dir=mods_cache_dir, side="server"
            )
            mc_ver = mc_ver or pinfo.get("mc_version")
            if not args.loader and pinfo.get("loader"):
                loader = pinfo["loader"]
            ld_ver = ld_ver or pinfo.get("loader_version")
        return build_and_launch_server(
            meta_dir=meta_dir,
            server_dir=sdir,
            loader=loader,
            mc_version=mc_ver,
            loader_version=ld_ver,
            arclight_loader=args.arclight_loader or (pr.get("arclight_loader") if pr else None),
            custom_path=args.custom_path or (pr.get("custom_path") if pr else None),
            java_path=args.java_path or (pr.get("java_path") if pr else None),
            min_memory=args.min_mem or (pr.get("min_mem") if pr else MIN_MEMORY),
            max_memory=args.max_mem or (pr.get("max_mem") if pr else MAX_MEMORY),
            extra_jvm_args=[],
            extra_server_args=[],
            accept_eula=bool(args.accept_eula or (pr and pr.get("accept_eula"))),
            server_port=args.server_port or (pr.get("server_port") if pr else None),
            show_gui=args.gui,
            port_forward=bool(args.port_forward or (pr and pr.get("port_forward"))),
            keep_port_forward=args.keep_port_forward,
            tunnel=args.tunnel or (pr.get("tunnel") if pr else None),
            tunnel_target=args.tunnel_target,
            tunnel_cmd=args.tunnel_cmd,
            debug=args.debug,
        )

    return 0


def main(argv: list[str] | None = None) -> int:
    """Routes no-arg invocations to the wizard, subcommands to Step 5/6, and flat flags to legacy."""
    args_list = list(sys.argv[1:] if argv is None else argv)

    if not args_list:
        init_cli_color(no_color=False)
        return run_interactive_wizard(
            meta_dir=DEFAULT_MC_DIR.resolve(),
            mods_cache_dir=DEFAULT_MODS_CACHE_DIR,
            cf_api_key=DEFAULT_CF_API_KEY,
        )

    # Detect whether a Step 5/6 subcommand or top-level help is being invoked
    first_pos = next((tok for tok in args_list if not tok.startswith("-")), None)
    if (
        first_pos in SUBCOMMANDS
        or "--legacy-help" in args_list
        or args_list in (["-h"], ["--help"])
    ):
        return _dispatch_subcommand(args_list)

    return _dispatch_legacy(args_list)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        print("\n[EXIT] Interrupted by user.")
        sys.exit(130)
    except Exception as exc:
        if "--debug" in sys.argv:
            traceback.print_exc()
        else:
            print(f"\n[ERROR] {exc}", file=sys.stderr)
        sys.exit(1)