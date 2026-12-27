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

Uses ONLY the Python standard library (Python 3.8+).
Works from Bash (Linux/macOS), Batch/CMD (Windows), and PowerShell.

Examples:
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
import threading
import time
import traceback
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

LAUNCHER_VERSION = "2.3.0"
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

        result = subprocess.run(cmd, cwd=str(profile_dir))
        return result.returncode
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


def ensure_server_eula(server_dir: Path, accept_eula: bool = False) -> None:
    """
    Ensures `<server_dir>/eula.txt` has `eula=true`.
    If not yet accepted, accepts via `--accept-eula` or prompts interactively.
    """
    eula_path = server_dir / "eula.txt"
    if eula_path.is_file():
        content = eula_path.read_text(encoding="utf-8", errors="ignore")
        for line in content.splitlines():
            stripped = line.strip()
            if stripped.startswith("#"):
                continue
            if stripped.lower().replace(" ", "") == "eula=true":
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

        result = subprocess.run(cmd, cwd=str(launch_cwd))
        return result.returncode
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
    """Collapses whitespace and truncates text cleanly with '...' if longer than width."""
    cleaned = " ".join(str(text or "").split())
    if len(cleaned) <= width:
        return cleaned
    if width <= 3:
        return cleaned[:width]
    return cleaned[: width - 3].rstrip() + "..."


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
        # content_type == "auto": apply loader filter if specific
        if loader and loader not in ("vanilla", "custom"):
            if loader == "arclight":
                facets.append([
                    "categories:fabric",
                    "categories:neoforge",
                    "categories:forge",
                    "categories:paper",
                    "categories:spigot",
                ])
            elif loader == "quilt":
                facets.append(["categories:quilt", "categories:fabric"])
            else:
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

        results.append({
            "source": "modrinth",
            "id": pid,
            "slug": slug,
            "install_spec": f"modrinth:{slug}",
            "title": hit.get("title") or slug,
            "author": hit.get("author") or "unknown",
            "description": hit.get("description") or "",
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

        results.append({
            "source": "curseforge",
            "id": mid,
            "slug": slug,
            "install_spec": f"curseforge:{mid}",
            "title": mod.get("name") or slug,
            "author": author_name,
            "description": mod.get("summary") or "",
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
        "fields": "id,name,tag,downloads,likes,releaseDate,updateDate,testedVersions,premium,author",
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

        results.append({
            "source": "spiget",
            "id": rid,
            "slug": rid,
            "install_spec": f"spiget:{rid}",
            "title": str(res.get("name") or f"Spigot #{rid}") + (" [PREMIUM]" if is_premium else ""),
            "author": f"author#{author_id}",
            "description": str(res.get("tag") or ""),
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
        if author_q and author_q not in str(item.get("author") or "").lower():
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
            f"{_truncate_text(item['title'], 28):<28} "
            f"{_truncate_text(item['author'], 14):<14} "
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
        info.update({
            "title": proj.get("title"),
            "slug": proj.get("slug"),
            "id": proj.get("id"),
            "project_type": proj.get("project_type"),
            "description": proj.get("description"),
            "downloads": proj.get("downloads"),
            "follows": proj.get("followers"),
            "client_side": proj.get("client_side"),
            "server_side": proj.get("server_side"),
            "loaders": proj.get("loaders") or [],
            "game_versions": (proj.get("game_versions") or [])[-12:],
            "categories": proj.get("categories") or [],
            "license": (proj.get("license") or {}).get("id") or "",
            "source_url": proj.get("source_url") or "",
            "url": f"https://modrinth.com/{proj.get('project_type', 'mod')}/{proj.get('slug', ident)}",
            "install_spec": f"modrinth:{proj.get('slug') or proj.get('id')}",
            "recent_versions": [
                {
                    "version": v.get("version_number"),
                    "loaders": v.get("loaders") or [],
                    "mc": (v.get("game_versions") or [])[:5],
                    "date": format_timestamp_date(parse_iso_timestamp(v.get("date_published"))),
                }
                for v in (vers or [])[:5]
            ],
        })
    elif source == "hangar":
        slug = ident.split("/")[-1]
        proj = get_json(f"{HANGAR_API_BASE}/projects/{urllib.parse.quote(slug, safe='')}", quiet=True)
        ns = proj.get("namespace") or {}
        owner = ns.get("owner") or ""
        pslug = ns.get("slug") or slug
        stats = proj.get("stats") or {}
        info.update({
            "title": proj.get("name"),
            "slug": pslug,
            "id": f"{owner}/{pslug}",
            "project_type": "plugin",
            "description": proj.get("description"),
            "downloads": stats.get("downloads"),
            "follows": stats.get("stars"),
            "loaders": list((proj.get("supportedPlatforms") or {}).keys()),
            "categories": [proj.get("category")] if proj.get("category") else [],
            "url": f"https://hangar.papermc.io/{owner}/{pslug}",
            "install_spec": f"hangar:{owner}/{pslug}",
        })
    elif source == "spiget":
        if not ident.isdigit():
            raise RuntimeError(f"Spiget info requires a numeric resource ID (got '{ident}').")
        meta = get_json(f"{SPIGET_API_BASE}/resources/{ident}", quiet=True)
        info.update({
            "title": meta.get("name"),
            "id": ident,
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
                "project_type": proj.get("type"),
                "description": proj.get("summary"),
                "downloads": (proj.get("downloads") or {}).get("total"),
                "categories": proj.get("categories") or [],
                "url": proj.get("urls", {}).get("curseforge") or f"https://www.curseforge.com/projects/{proj.get('id')}",
                "install_spec": f"curseforge:{proj.get('id')}",
            })
    elif source == "github":
        repo = get_json(f"{GITHUB_API_BASE}/repos/{ident}", quiet=True)
        rels = get_json(f"{GITHUB_API_BASE}/repos/{ident}/releases?per_page=5", quiet=True)
        info.update({
            "title": repo.get("full_name"),
            "id": repo.get("full_name"),
            "project_type": "github",
            "description": repo.get("description"),
            "downloads": repo.get("stargazers_count"),
            "follows": repo.get("stargazers_count"),
            "categories": repo.get("topics") or [],
            "license": (repo.get("license") or {}).get("spdx_id") or "",
            "url": repo.get("html_url"),
            "install_spec": f"github:{repo.get('full_name')}",
            "recent_versions": [
                {
                    "version": r.get("tag_name"),
                    "loaders": [],
                    "mc": [a.get("name") for a in (r.get("assets") or [])[:3]],
                    "date": format_timestamp_date(parse_iso_timestamp(r.get("published_at"))),
                }
                for r in (rels if isinstance(rels, list) else [])[:5]
            ],
        })
    else:
        raise RuntimeError(f"--info is supported for modrinth, curseforge, hangar, spiget, and github (got '{source}').")

    return info


def print_content_info(info: dict) -> None:
    """Prints a formatted details panel for a project returned by inspect_content_info()."""
    print()
    print("=" * 76)
    print(f" {info.get('title', 'Unknown')}  [{info.get('source', '?')} / {info.get('project_type', '?')}]")
    print("=" * 76)
    if info.get("description"):
        print(f"  Summary      : {info['description']}")
    print(f"  Install Spec : {info.get('install_spec', '-')}")
    if info.get("url"):
        print(f"  URL          : {info['url']}")
    if info.get("downloads") is not None:
        lbl = "Stars" if info.get("source") == "github" else "Downloads"
        print(f"  {lbl:<12} : {int(info['downloads']):,}")
    if info.get("follows") is not None and info.get("source") != "github":
        print(f"  Follows/★    : {int(info['follows']):,}")
    if info.get("client_side") or info.get("server_side"):
        print(f"  Sides        : client={info.get('client_side', '?')} | server={info.get('server_side', '?')}")
    if info.get("loaders"):
        print(f"  Loaders      : {', '.join(str(x) for x in info['loaders'])}")
    if info.get("game_versions"):
        print(f"  MC Versions  : {', '.join(str(x) for x in info['game_versions'])}")
    if info.get("categories"):
        print(f"  Categories   : {', '.join(str(x) for x in info['categories'])}")
    if info.get("license"):
        print(f"  License      : {info['license']}")
    if info.get("recent_versions"):
        print("  Recent Releases:")
        for rv in info["recent_versions"]:
            extra = ", ".join(str(x) for x in (rv.get("loaders") or rv.get("mc") or [])[:4])
            print(f"    - {rv.get('version', '?')} ({rv.get('date', '-')})" + (f" [{extra}]" if extra else ""))
    print("=" * 76)


def interactive_search_browser(
    initial_query: str,
    instance_dir: Path,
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
    world: str | None = None,
    resolve_deps: bool = True,
    force_reinstall: bool = False,
    mods_cache_dir: Path | None = None,
    cf_api_key: str | None = None,
) -> list[Path]:
    """
    Interactive terminal search browser: view results, paginate, re-sort, adjust filters,
    inspect individual entries, and install one or more items directly by index.
    """
    query = initial_query
    cur_sources = sources_spec
    cur_type = normalize_content_type(content_type)
    cur_mc = mc_version
    cur_loader = loader
    cur_cats = list(categories or [])
    cur_sort = sort_by
    cur_order = sort_order
    cur_page = max(1, int(page))
    installed_all: list[Path] = []

    while True:
        results, warnings = search_content(
            query=query,
            sources_spec=cur_sources,
            content_type=cur_type,
            mc_version=cur_mc,
            loader=cur_loader,
            categories=cur_cats,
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
        print_search_results(results, query, cur_page, cur_sort, cur_order, warnings)
        print(
            "  Commands: <1,3,5 or 1-3> install | i <#> info | n next | p prev | "
            "s <sort> | q <query> | f filters | Enter/0 quit"
        )
        try:
            raw_cmd = input("  search> ").strip()
        except EOFError:
            break

        if not raw_cmd or raw_cmd.lower() in ("0", "quit", "exit", "done"):
            break

        parts = raw_cmd.split(None, 1)
        head = parts[0].lower()
        rest = parts[1].strip() if len(parts) > 1 else ""

        if head in ("n", "next"):
            cur_page += 1
            continue
        if head in ("p", "prev", "back"):
            cur_page = max(1, cur_page - 1)
            continue
        if head in ("q", "query", "search"):
            query = rest if rest else (prompt_value("New search query (blank = browse)", "") or "")
            cur_page = 1
            continue
        if head in ("s", "sort"):
            new_sort = (rest or prompt_value(f"Sort ({'/'.join(SEARCH_SORT_OPTIONS)})", cur_sort) or cur_sort).lower()
            if new_sort in SEARCH_SORT_OPTIONS:
                cur_sort = new_sort
                cur_page = 1
            else:
                print(f"  Invalid sort '{new_sort}'. Choose from: {', '.join(SEARCH_SORT_OPTIONS)}")
            continue
        if head in ("f", "filter", "filters"):
            new_type = prompt_value(f"Content type ({'/'.join(CONTENT_TYPES)})", cur_type) or cur_type
            try:
                cur_type = normalize_content_type(new_type)
            except RuntimeError as exc:
                print(f"  {exc}")
            cur_sources = prompt_value(
                f"Sources ({'/'.join(SEARCH_SOURCES)}, comma-separated)",
                cur_sources if isinstance(cur_sources, str) else ",".join(cur_sources or ["auto"]),
            ) or "auto"
            mc_in = prompt_value("MC version (type 'any' to clear)", cur_mc or "any")
            cur_mc = None if (not mc_in or mc_in.lower() == "any") else mc_in
            ld_in = prompt_value("Loader (type 'any' to clear)", cur_loader or "any")
            cur_loader = None if (not ld_in or ld_in.lower() == "any") else ld_in.lower()
            cat_in = prompt_value("Categories (comma-separated, 'any' to clear)", ",".join(cur_cats) or "any")
            cur_cats = [] if (not cat_in or cat_in.lower() == "any") else [c.strip() for c in cat_in.split(",") if c.strip()]
            cur_page = 1
            continue
        if head in ("i", "info"):
            if not rest.isdigit() or not (1 <= int(rest) <= len(results)):
                print(f"  Provide a result number between 1 and {len(results)}.")
                continue
            target = results[int(rest) - 1]
            try:
                details = inspect_content_info(target["install_spec"], cf_api_key=cf_api_key)
                print_content_info(details)
                if prompt_yes_no(f"Install '{target['title']}' now?", default=False):
                    paths = install_content_spec(
                        raw_spec=target["install_spec"],
                        instance_dir=instance_dir,
                        content_type=cur_type if cur_type != "auto" else target["content_type"],
                        mc_version=cur_mc,
                        loader=cur_loader,
                        is_server=is_server,
                        world=world,
                        resolve_deps=resolve_deps,
                        force_reinstall=force_reinstall,
                        mods_cache_dir=mods_cache_dir,
                        cf_api_key=cf_api_key,
                    )
                    installed_all.extend(paths)
            except Exception as exc:
                print(f"  [ERROR] {exc}")
            continue

        # Otherwise treat input as numeric install selection (e.g., "1", "1,3", "1-3")
        if not results:
            print("  No results to install.")
            continue
        try:
            indices = parse_pick_selection(raw_cmd, len(results))
        except ValueError as exc:
            print(f"  {exc}")
            continue

        for idx in indices:
            target = results[idx - 1]
            try:
                paths = install_content_spec(
                    raw_spec=target["install_spec"],
                    instance_dir=instance_dir,
                    content_type=cur_type if cur_type != "auto" else target["content_type"],
                    mc_version=cur_mc,
                    loader=cur_loader,
                    is_server=is_server,
                    world=world,
                    resolve_deps=resolve_deps,
                    force_reinstall=force_reinstall,
                    mods_cache_dir=mods_cache_dir,
                    cf_api_key=cf_api_key,
                )
                installed_all.extend(paths)
            except Exception as exc:
                print(f"  [ERROR] Failed to install '{target['title']}': {exc}")

        if not prompt_yes_no("Continue searching?", default=False):
            break

    return installed_all


# ============================================================
# INTERACTIVE PROMPT MODE (WHEN RUN WITH NO ARGUMENTS)
# ============================================================

def prompt_value(label: str, default: str | None = None, required: bool = False) -> str | None:
    """Prompts the user for a single option, accepting Enter for the default."""
    suffix = f" [{default}]" if default else " [none]"
    while True:
        try:
            raw = input(f"  {label}{suffix}: ").strip()
        except EOFError:
            raw = ""
        if raw:
            return raw
        if default is not None:
            return default
        if not required:
            return None
        print("  (This value is required.)")


def prompt_yes_no(label: str, default: bool = False) -> bool:
    """Prompts for a yes/no boolean option."""
    hint = "Y/n" if default else "y/N"
    try:
        raw = input(f"  {label} [{hint}]: ").strip().lower()
    except EOFError:
        raw = ""
    if not raw:
        return default
    return raw in ("y", "yes", "1", "true")


def prompt_args_interactively() -> argparse.Namespace:
    """Walks the user through client launch, server launch, content install, or search."""
    print()
    print("=" * 60)
    print(" Interactive Minecraft Launcher Setup (Enter = default)")
    print("=" * 60)

    while True:
        mode = (
            prompt_value("Action (client / server / install / search)", "client") or "client"
        ).lower()
        if mode in ("client", "server", "install", "search"):
            break
        print("  Invalid choice. Enter 'client', 'server', 'install', or 'search'.")

    if mode == "search":
        target_side = (prompt_value("Target type (client / server)", "client") or "client").lower()
        is_server = target_side == "server"
        default_dir = str(DEFAULT_SERVER_DIR if is_server else DEFAULT_MC_DIR)
        target_dir = prompt_value(
            "Server directory" if is_server else "Profile/instance directory",
            default_dir,
        )
        query = prompt_value("Search query (Enter = browse popular)", "") or ""
        ctype_choices = "/".join(CONTENT_TYPES)
        while True:
            ctype = (prompt_value(f"Content type ({ctype_choices})", "auto") or "auto").lower()
            try:
                ctype = normalize_content_type(ctype)
                break
            except RuntimeError as exc:
                print(f"  {exc}")

        search_src = (
            prompt_value(f"Sources ({'/'.join(SEARCH_SOURCES)}, comma-separated)", "auto")
            or "auto"
        ).lower()
        mc_version = prompt_value("Minecraft version filter (Enter = any)", DEFAULT_MC_VERSION)
        default_ld = DEFAULT_SERVER_LOADER if is_server else DEFAULT_CLIENT_LOADER
        loader = prompt_value("Loader filter (Enter = any)", default_ld)
        sort_by = (
            prompt_value(f"Sort by ({'/'.join(SEARCH_SORT_OPTIONS)})", "relevance")
            or "relevance"
        ).lower()
        world = None
        if ctype in ("datapack", "combo", "auto"):
            world = prompt_value("World name/path for datapacks (Enter = auto)", None)

        return argparse.Namespace(
            server=is_server,
            mode="server" if is_server else "client",
            gamedir=None if is_server else target_dir,
            meta=str(DEFAULT_MC_DIR),
            profile=None if is_server else target_dir,
            server_dir=target_dir if is_server else None,
            mods_cache=str(DEFAULT_MODS_CACHE_DIR),
            modpack=None,
            mrpack=None,
            cf_api_key=DEFAULT_CF_API_KEY,
            _cached_pack_archive=None,
            _cached_pack_is_temp=False,
            loader=loader,
            mc_version=mc_version,
            loader_version=None,
            fabric_loader=None,
            arclight_loader=None,
            custom_path=None,
            custom_main_class=None,
            java_path=None,
            min_mem=MIN_MEMORY,
            max_mem=MAX_MEMORY,
            extra_jvm_args=None,
            extra_game_args=None,
            extra_server_args=None,
            client_id=DEFAULT_MS_CLIENT_ID,
            reauth=False,
            offline=None,
            accept_eula=False,
            server_port=None,
            gui=False,
            port_forward=False,
            keep_port_forward=False,
            tunnel=None,
            tunnel_target=None,
            tunnel_cmd=None,
            install=[],
            content_type=ctype,
            install_source="auto",
            world=world,
            no_deps=False,
            force_reinstall=False,
            launch=False,
            list_installed=False,
            uninstall=None,
            search=query,
            search_source=search_src,
            sort=sort_by if sort_by in SEARCH_SORT_OPTIONS else "relevance",
            sort_order="desc",
            limit=15,
            page=1,
            category=[],
            author=None,
            min_downloads=0,
            side_filter="any",
            open_source=False,
            license_filter=None,
            include_premium=False,
            pick=None,
            info=None,
            no_prompt=False,
            json_output=False,
            debug=False,
        )

    if mode == "install":
        target_side = (prompt_value("Target type (client / server)", "client") or "client").lower()
        is_server = target_side == "server"
        default_dir = str(DEFAULT_SERVER_DIR if is_server else DEFAULT_MC_DIR)
        target_dir = prompt_value(
            "Server directory" if is_server else "Profile/instance directory",
            default_dir,
        )
        ctype_choices = "/".join(CONTENT_TYPES)
        while True:
            ctype = (prompt_value(f"Content type ({ctype_choices})", "auto") or "auto").lower()
            try:
                ctype = normalize_content_type(ctype)
                break
            except RuntimeError as exc:
                print(f"  {exc}")

        src_choices = "/".join(INSTALL_SOURCES)
        install_source = (
            prompt_value(f"Default source ({src_choices})", "auto") or "auto"
        ).lower()

        mc_version = prompt_value("Minecraft version (--mc-version, Enter = any)", DEFAULT_MC_VERSION)
        default_ld = DEFAULT_SERVER_LOADER if is_server else DEFAULT_CLIENT_LOADER
        loader = prompt_value("Loader (--loader, Enter = default)", default_ld)
        world = None
        if ctype in ("datapack", "combo", "auto"):
            world = prompt_value(
                "World name/path for datapacks (--world, Enter = auto)",
                None,
            )

        specs: list[str] = []
        print("  Enter item(s) to install (e.g. modrinth:sodium, hangar:ViaVersion, spiget:9089,")
        print("  curseforge:jei, github:Owner/Repo, URL, or local file). Blank line to finish:")
        while True:
            item = prompt_value(f"Item #{len(specs) + 1}", None, required=(len(specs) == 0))
            if not item:
                break
            specs.append(item)

        resolve_deps = prompt_yes_no("Automatically install required dependencies?", default=True)
        return argparse.Namespace(
            server=is_server,
            mode="server" if is_server else "client",
            gamedir=None if is_server else target_dir,
            meta=str(DEFAULT_MC_DIR),
            profile=None if is_server else target_dir,
            server_dir=target_dir if is_server else None,
            mods_cache=str(DEFAULT_MODS_CACHE_DIR),
            modpack=None,
            mrpack=None,
            cf_api_key=DEFAULT_CF_API_KEY,
            _cached_pack_archive=None,
            _cached_pack_is_temp=False,
            loader=loader,
            mc_version=mc_version,
            loader_version=None,
            fabric_loader=None,
            arclight_loader=None,
            custom_path=None,
            custom_main_class=None,
            java_path=None,
            min_mem=MIN_MEMORY,
            max_mem=MAX_MEMORY,
            extra_jvm_args=None,
            extra_game_args=None,
            extra_server_args=None,
            client_id=DEFAULT_MS_CLIENT_ID,
            reauth=False,
            offline=None,
            accept_eula=False,
            server_port=None,
            gui=False,
            port_forward=False,
            keep_port_forward=False,
            tunnel=None,
            tunnel_target=None,
            tunnel_cmd=None,
            install=specs,
            content_type=ctype,
            install_source=install_source,
            world=world,
            no_deps=not resolve_deps,
            force_reinstall=False,
            launch=False,
            list_installed=False,
            uninstall=None,
            search=None,
            search_source="auto",
            sort="relevance",
            sort_order="desc",
            limit=15,
            page=1,
            category=[],
            author=None,
            min_downloads=0,
            side_filter="any",
            open_source=False,
            license_filter=None,
            include_premium=False,
            pick=None,
            info=None,
            no_prompt=False,
            json_output=False,
            debug=False,
        )

    is_server = mode == "server"

    if is_server:
        server_dir = prompt_value("Server directory (--server-dir)", str(DEFAULT_SERVER_DIR))
        meta = prompt_value("Shared meta directory (--meta)", str(DEFAULT_MC_DIR))
        gamedir = None
        profile = server_dir
    else:
        gamedir = prompt_value("Game directory (--gamedir)", str(DEFAULT_MC_DIR))
        meta = prompt_value("Shared meta directory (--meta)", gamedir)
        profile = prompt_value("Profile/instance directory (--profile)", gamedir)
        server_dir = None

    # Prompt for modpack (.mrpack, CurseForge .zip, Prism/MultiMC .zip, ATLauncher .zip, Technic .zip)
    # and immediately inspect it to extract Minecraft version, loader, and loader version.
    modpack: str | None = None
    pack_info: dict | None = None
    cached_pack_archive: Path | None = None
    cached_pack_is_temp = False

    while True:
        modpack = prompt_value(
            "Modpack path or URL (.mrpack / CurseForge / Prism / ATLauncher / Technic) (--modpack)",
            None,
        )
        if not modpack:
            break
        try:
            print("[MODPACK] Inspecting modpack metadata...")
            pack_info, cached_pack_archive, cached_pack_is_temp = inspect_modpack_source(modpack)
            loader_label = pack_info.get("loader") or "unknown"
            if pack_info.get("loader_version"):
                loader_label += f" {pack_info['loader_version']}"
            print(
                f"  -> Detected {pack_info['format_label']}: {pack_info['name']} "
                f"{pack_info.get('version_id', '')}".strip()
            )
            print(
                f"  -> Extracted Minecraft: {pack_info.get('mc_version') or 'unknown'} | "
                f"Loader: {loader_label}"
            )
            break
        except Exception as exc:
            print(f"  [ERROR] {exc}")
            print("  Please re-enter a valid modpack path/URL or press Enter to skip.")
            modpack = None
            pack_info = None

    cf_api_key = DEFAULT_CF_API_KEY
    if pack_info and pack_info.get("format") == "curseforge" and not cf_api_key:
        cf_api_key = prompt_value(
            "CurseForge API key (--cf-api-key, Enter = use public CDN fallback)",
            None,
        )

    valid_loaders = SERVER_LOADERS if is_server else CLIENT_LOADERS
    default_fallback_loader = DEFAULT_SERVER_LOADER if is_server else DEFAULT_CLIENT_LOADER

    use_extracted = False
    if (
        pack_info
        and pack_info.get("loader") in valid_loaders
        and pack_info.get("mc_version")
    ):
        summary = f"{pack_info['loader']}"
        if pack_info.get("loader_version"):
            summary += f" {pack_info['loader_version']}"
        summary += f" for Minecraft {pack_info['mc_version']}"
        use_extracted = prompt_yes_no(
            f"Use extracted loader & version ({summary})?",
            default=True,
        )

    custom_path = None
    custom_main_class = None
    arclight_loader = None

    if use_extracted and pack_info:
        loader = pack_info["loader"]
        mc_version = pack_info["mc_version"]
        loader_version = pack_info.get("loader_version")
    else:
        default_loader = (
            pack_info["loader"]
            if (pack_info and pack_info.get("loader") in valid_loaders)
            else default_fallback_loader
        )
        loader_choices = "/".join(valid_loaders)
        role_label = "Server loader" if is_server else "Client loader"
        while True:
            loader = (
                prompt_value(f"{role_label} ({loader_choices})", default_loader)
                or default_loader
            ).lower()
            if loader in valid_loaders:
                break
            print(f"  Invalid loader '{loader}'. Choose from: {', '.join(valid_loaders)}")

        if loader == "custom":
            custom_prompt = (
                "Custom server .jar, args .txt, startup script, or directory (--custom-path)"
                if is_server
                else "Custom profile .json, version folder, or .jar path (--custom-path)"
            )
            custom_path = prompt_value(custom_prompt, None, required=True)
            if not is_server:
                custom_main_class = prompt_value(
                    "Override Main-Class (--custom-main-class, optional)",
                    None,
                )

        if is_server and loader == "arclight":
            arclight_loader = prompt_value(
                "Arclight mod loader flavor (fabric/neoforge/forge, Enter = auto)",
                None,
            )
            if arclight_loader:
                arclight_loader = arclight_loader.lower()

        extracted_mc = pack_info.get("mc_version") if pack_info else None
        mc_default = extracted_mc if extracted_mc else (None if loader == "custom" else DEFAULT_MC_VERSION)
        mc_prompt = (
            "Minecraft version (--mc-version, Enter = auto/skip)"
            if mc_default is None
            else "Minecraft version (--mc-version, or 'latest')"
        )
        mc_version = prompt_value(mc_prompt, mc_default)

        loader_version = None
        if loader not in ("vanilla", "custom", "spigot"):
            extracted_lv = (
                pack_info.get("loader_version")
                if (pack_info and pack_info.get("loader") == loader)
                else None
            )
            lv_prompt = (
                f"{loader.capitalize()} version/build (--loader-version)"
                if extracted_lv
                else f"{loader.capitalize()} version/build (--loader-version, Enter = auto/latest)"
            )
            loader_version = prompt_value(lv_prompt, extracted_lv)

    min_mem = prompt_value("Minimum JVM memory (--min-mem)", MIN_MEMORY) or MIN_MEMORY
    max_mem = prompt_value("Maximum JVM memory (--max-mem)", MAX_MEMORY) or MAX_MEMORY
    java_path = prompt_value("Custom Java binary path (--java-path, Enter = auto)", None)

    # Server-only vs Client-only prompts
    offline = None
    reauth = False
    accept_eula = False
    server_port: int | None = None
    show_gui = False
    port_forward = False
    keep_port_forward = False
    tunnel: str | None = None
    tunnel_target: str | None = None
    tunnel_cmd: str | None = None

    if is_server:
        port_raw = prompt_value(
            "Server port (--server-port, Enter = keep server.properties / 25565)",
            None,
        )
        if port_raw:
            try:
                server_port = int(port_raw)
            except ValueError:
                print(f"  Invalid port '{port_raw}', using default.")
                server_port = None

        accept_eula = prompt_yes_no(
            "Accept Minecraft Server EULA (https://aka.ms/MinecraftEULA)?",
            default=False,
        )
        port_forward = prompt_yes_no(
            "Enable automatic router port forwarding (UPnP/NAT-PMP) (--port-forward)?",
            default=False,
        )
        if prompt_yes_no("Enable port tunneling (--tunnel)?", default=False):
            t_choices = "/".join(TUNNEL_PROVIDERS)
            while True:
                t_val = (prompt_value(f"Tunnel provider ({t_choices})", "bore") or "bore").lower()
                if t_val in TUNNEL_PROVIDERS:
                    tunnel = t_val
                    break
                print(f"  Invalid provider '{t_val}'. Choose from: {', '.join(TUNNEL_PROVIDERS)}")
            if tunnel == "ssh":
                tunnel_target = prompt_value(
                    "SSH tunnel target (e.g. user@vps.example.com or serveo.net)",
                    None,
                    required=True,
                )
            elif tunnel == "bore":
                tunnel_target = prompt_value("Bore server host (--tunnel-target)", "bore.pub")
            elif tunnel == "custom":
                tunnel_cmd = prompt_value(
                    "Custom tunnel command (use {port} placeholder)",
                    None,
                    required=True,
                )
    else:
        offline = prompt_value("Offline username (--offline, Enter = Microsoft login)", None)
        reauth = False if offline else prompt_yes_no("Force fresh Microsoft sign-in (--reauth)?", False)

    return argparse.Namespace(
        server=is_server,
        mode=mode,
        gamedir=gamedir,
        meta=meta,
        profile=profile,
        server_dir=server_dir,
        mods_cache=str(DEFAULT_MODS_CACHE_DIR),
        modpack=modpack,
        mrpack=None,
        cf_api_key=cf_api_key,
        _cached_pack_archive=cached_pack_archive,
        _cached_pack_is_temp=cached_pack_is_temp,
        loader=loader,
        mc_version=mc_version,
        loader_version=loader_version,
        fabric_loader=None,
        arclight_loader=arclight_loader,
        custom_path=custom_path,
        custom_main_class=custom_main_class,
        java_path=java_path,
        min_mem=min_mem,
        max_mem=max_mem,
        extra_jvm_args=None,
        extra_game_args=None,
        extra_server_args=None,
        client_id=DEFAULT_MS_CLIENT_ID,
        reauth=reauth,
        offline=offline,
        accept_eula=accept_eula,
        server_port=server_port,
        gui=show_gui,
        port_forward=port_forward,
        keep_port_forward=keep_port_forward,
        tunnel=tunnel,
        tunnel_target=tunnel_target,
        tunnel_cmd=tunnel_cmd,
        install=[],
        content_type="auto",
        install_source="auto",
        world=None,
        no_deps=False,
        force_reinstall=False,
        launch=True,
        list_installed=False,
        uninstall=None,
        search=None,
        search_source="auto",
        sort="relevance",
        sort_order="desc",
        limit=15,
        page=1,
        category=[],
        author=None,
        min_downloads=0,
        side_filter="any",
        open_source=False,
        license_filter=None,
        include_premium=False,
        pick=None,
        info=None,
        no_prompt=False,
        json_output=False,
        debug=False,
    )


# ============================================================
# DEDICATED CLI ENGINE (STEP 5)
# ANSI Styling, Saved Profiles Registry, Subcommands & Shell REPL
# ============================================================

CLI_COLOR_ENABLED = True


def _enable_windows_ansi() -> bool:
    """Enables VT100 ANSI escape processing on Windows 10/11 consoles using ctypes."""
    if get_os_name() != "windows":
        return True
    try:
        import ctypes
        kernel32 = ctypes.windll.kernel32
        handle = kernel32.GetStdHandle(-11)  # STD_OUTPUT_HANDLE
        mode = ctypes.c_uint32()
        if kernel32.GetConsoleMode(handle, ctypes.byref(mode)):
            # ENABLE_VIRTUAL_TERMINAL_PROCESSING = 0x0004
            return bool(kernel32.SetConsoleMode(handle, mode.value | 0x0004))
    except Exception:
        pass
    return False


def configure_cli_colors(disable_color: bool = False) -> None:
    """Configures terminal ANSI styling based on TTY, NO_COLOR, and --no-color."""
    global CLI_COLOR_ENABLED
    if disable_color or os.environ.get("NO_COLOR") or not sys.stdout.isatty():
        CLI_COLOR_ENABLED = False
        return
    CLI_COLOR_ENABLED = _enable_windows_ansi()


def cli_style(text: str, code: str) -> str:
    """Wraps text in an ANSI color/style sequence if CLI colors are enabled."""
    if not CLI_COLOR_ENABLED:
        return text
    return f"\033[{code}m{text}\033[0m"


def format_bytes(num_bytes: int) -> str:
    """Formats byte sizes cleanly (e.g., 1536 -> '1.5 KB')."""
    size = float(max(0, int(num_bytes)))
    for unit in ("B", "KB", "MB", "GB", "TB"):
        if size < 1024.0 or unit == "TB":
            return f"{size:.1f} {unit}" if unit != "B" else f"{int(size)} B"
        size /= 1024.0
    return f"{int(num_bytes)} B"


def _dir_stats(directory: Path) -> tuple[int, int]:
    """Returns (file_count, total_bytes) recursively for directory (0, 0 if missing)."""
    if not directory.is_dir():
        return 0, 0
    count = 0
    total = 0
    for root, _, files in os.walk(directory):
        for fname in files:
            try:
                total += (Path(root) / fname).stat().st_size
                count += 1
            except OSError:
                continue
    return count, total


# ------------------------------------------------------------
# Saved Client / Server Profiles Registry (<meta_dir>/launcher_profiles_cli.json)
# ------------------------------------------------------------

def _profiles_registry_path(meta_dir: Path) -> Path:
    """Uses a dedicated registry file so we never collide with Mojang's launcher_profiles.json."""
    return meta_dir / "launcher_profiles_cli.json"


def load_saved_profiles(meta_dir: Path) -> dict[str, dict]:
    """Loads saved named client/server profiles from `<meta_dir>/launcher_profiles_cli.json`."""
    path = _profiles_registry_path(meta_dir)
    if not path.is_file():
        return {}
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        return data if isinstance(data, dict) else {}
    except Exception:
        return {}


def save_saved_profiles(meta_dir: Path, profiles: dict[str, dict]) -> None:
    """Persists saved named client/server profiles."""
    meta_dir.mkdir(parents=True, exist_ok=True)
    _profiles_registry_path(meta_dir).write_text(
        json.dumps(profiles, indent=2, sort_keys=True),
        encoding="utf-8",
    )


def get_saved_profile(meta_dir: Path, name: str) -> dict | None:
    """Looks up a saved profile by exact name (or case-insensitive match)."""
    profiles = load_saved_profiles(meta_dir)
    if name in profiles:
        return profiles[name]
    lower = name.strip().lower()
    for k, val in profiles.items():
        if k.lower() == lower:
            return val
    return None


def _resolve_profile_context(
    args: argparse.Namespace,
    meta_dir: Path,
    default_is_server: bool = False,
) -> dict:
    """
    Resolves effective instance directory, mode (client/server), loader, MC version,
    loader version, and memory settings by merging an optional saved profile/instance
    with explicit CLI flags (CLI flags always take precedence).
    """
    inst_name = getattr(args, "instance", None) or getattr(args, "profile_name", None)
    saved: dict | None = None
    if inst_name:
        saved = get_saved_profile(meta_dir, inst_name)
        if saved is None:
            # For `play`/`server`, if the user passed an existing directory path positionally, allow it
            cand = resolve_path(inst_name)
            if cand.is_dir():
                saved = {"dir": str(cand), "mode": "server" if default_is_server else "client"}
            else:
                raise RuntimeError(
                    f"Saved profile '{inst_name}' not found in {_profiles_registry_path(meta_dir)}.\n"
                    f"Run `profile list` to view saved profiles or `profile create {inst_name}` to create one."
                )

    explicit_server = bool(getattr(args, "server", False))
    if explicit_server:
        is_server = True
    elif saved and saved.get("mode"):
        is_server = saved["mode"] == "server"
    else:
        is_server = default_is_server

    loader = getattr(args, "loader", None) or (saved.get("loader") if saved else None)
    if not is_server and loader in ("spigot", "paper", "arclight"):
        is_server = True

    mc_version = getattr(args, "mc_version", None) or (saved.get("mc_version") if saved else None)
    loader_version = (
        getattr(args, "loader_version", None)
        or (saved.get("loader_version") if saved else None)
    )

    if is_server:
        explicit_dir = getattr(args, "server_dir", None) or getattr(args, "profile", None)
        if explicit_dir:
            target_dir = resolve_path(explicit_dir)
        elif saved and saved.get("dir"):
            target_dir = resolve_path(saved["dir"])
        else:
            target_dir = DEFAULT_SERVER_DIR.resolve()
    else:
        explicit_dir = getattr(args, "profile", None) or getattr(args, "gamedir", None)
        if explicit_dir:
            target_dir = resolve_path(explicit_dir)
        elif saved and saved.get("dir"):
            target_dir = resolve_path(saved["dir"])
        else:
            target_dir = DEFAULT_MC_DIR.resolve()

    return {
        "saved": saved,
        "is_server": is_server,
        "target_dir": target_dir,
        "loader": loader,
        "mc_version": mc_version,
        "loader_version": loader_version,
        "arclight_loader": (
            getattr(args, "arclight_loader", None)
            or (saved.get("arclight_loader") if saved else None)
        ),
        "custom_path": (
            getattr(args, "custom_path", None)
            or (saved.get("custom_path") if saved else None)
        ),
        "custom_main_class": (
            getattr(args, "custom_main_class", None)
            or (saved.get("custom_main_class") if saved else None)
        ),
        "java_path": (
            getattr(args, "java_path", None)
            or (saved.get("java_path") if saved else None)
        ),
        "min_mem": getattr(args, "min_mem", None) or (saved.get("min_mem") if saved else None) or MIN_MEMORY,
        "max_mem": getattr(args, "max_mem", None) or (saved.get("max_mem") if saved else None) or MAX_MEMORY,
        "server_port": (
            getattr(args, "server_port", None)
            if getattr(args, "server_port", None) is not None
            else (saved.get("server_port") if saved else None)
        ),
        "offline": getattr(args, "offline", None) or (saved.get("offline") if saved else None),
        "extra_jvm_args": (
            getattr(args, "extra_jvm_args", None)
            or (saved.get("extra_jvm_args") if saved else None)
        ),
        "extra_game_args": (
            getattr(args, "extra_game_args", None)
            or (saved.get("extra_game_args") if saved else None)
        ),
        "extra_server_args": (
            getattr(args, "extra_server_args", None)
            or (saved.get("extra_server_args") if saved else None)
        ),
    }


# ------------------------------------------------------------
# Subcommand Handlers
# ------------------------------------------------------------

def _cmd_play(args: argparse.Namespace, meta_dir: Path, mods_cache_dir: Path) -> int:
    """Handler for `play` / `client` / `launch` / `run`."""
    if getattr(args, "gamedir", None) and not getattr(args, "meta_explicit", False):
        meta_dir = resolve_path(args.gamedir)

    ctx = _resolve_profile_context(args, meta_dir, default_is_server=False)
    profile_dir = ctx["target_dir"]
    loader = ctx["loader"]
    mc_version = ctx["mc_version"]
    loader_version = ctx["loader_version"]

    modpack_source = getattr(args, "modpack", None)
    if modpack_source:
        pack_info = install_modpack(
            modpack_source,
            profile_dir,
            cf_api_key=args.cf_api_key,
            mods_cache_dir=mods_cache_dir,
            side="client",
        )
        mc_version = mc_version or pack_info.get("mc_version")
        loader = loader or pack_info.get("loader")
        loader_version = loader_version or pack_info.get("loader_version")

    if not loader and ctx["custom_path"]:
        loader = "custom"
    loader = loader or DEFAULT_CLIENT_LOADER

    if loader not in CLIENT_LOADERS:
        raise RuntimeError(
            f"Loader '{loader}' is not a valid client loader. "
            f"Choose one of: {', '.join(CLIENT_LOADERS)}."
        )

    if ctx["offline"]:
        auth = {
            "username": ctx["offline"],
            "uuid": uuid.uuid3(uuid.NAMESPACE_DNS, f"OfflinePlayer:{ctx['offline']}").hex,
            "access_token": "0",
            "user_type": "legacy",
        }
    else:
        auth = authenticate(meta_dir, client_id=args.client_id, force_reauth=args.reauth)

    extra_jvm = shlex.split(ctx["extra_jvm_args"]) if ctx["extra_jvm_args"] else []
    extra_game = shlex.split(ctx["extra_game_args"]) if ctx["extra_game_args"] else []

    return build_and_launch_client(
        meta_dir=meta_dir,
        profile_dir=profile_dir,
        loader=loader,
        mc_version=mc_version,
        loader_version=loader_version,
        custom_path=ctx["custom_path"],
        custom_main_class=ctx["custom_main_class"],
        java_path=ctx["java_path"],
        username=auth["username"],
        player_uuid=auth["uuid"],
        access_token=auth["access_token"],
        user_type=auth.get("user_type", "msa"),
        min_memory=ctx["min_mem"],
        max_memory=ctx["max_mem"],
        extra_jvm_args=extra_jvm,
        extra_game_args=extra_game,
        debug=args.debug,
    )


def _cmd_server(args: argparse.Namespace, meta_dir: Path, mods_cache_dir: Path) -> int:
    """Handler for `server` / `srv` / `host`."""
    ctx = _resolve_profile_context(args, meta_dir, default_is_server=True)
    server_dir = ctx["target_dir"]
    loader = ctx["loader"]
    mc_version = ctx["mc_version"]
    loader_version = ctx["loader_version"]

    modpack_source = getattr(args, "modpack", None)
    if modpack_source:
        pack_info = install_modpack(
            modpack_source,
            server_dir,
            cf_api_key=args.cf_api_key,
            mods_cache_dir=mods_cache_dir,
            side="server",
        )
        mc_version = mc_version or pack_info.get("mc_version")
        loader = loader or pack_info.get("loader")
        loader_version = loader_version or pack_info.get("loader_version")

    if not loader and ctx["custom_path"]:
        loader = "custom"
    loader = loader or DEFAULT_SERVER_LOADER

    if loader not in SERVER_LOADERS:
        raise RuntimeError(
            f"Loader '{loader}' is not a valid server loader. "
            f"Choose one of: {', '.join(SERVER_LOADERS)}."
        )

    extra_jvm = shlex.split(ctx["extra_jvm_args"]) if ctx["extra_jvm_args"] else []
    extra_server = shlex.split(ctx["extra_server_args"]) if ctx["extra_server_args"] else []

    return build_and_launch_server(
        meta_dir=meta_dir,
        server_dir=server_dir,
        loader=loader,
        mc_version=mc_version,
        loader_version=loader_version,
        arclight_loader=ctx["arclight_loader"],
        custom_path=ctx["custom_path"],
        java_path=ctx["java_path"],
        min_memory=ctx["min_mem"],
        max_memory=ctx["max_mem"],
        extra_jvm_args=extra_jvm,
        extra_server_args=extra_server,
        accept_eula=args.accept_eula,
        server_port=ctx["server_port"],
        show_gui=args.gui,
        port_forward=args.port_forward,
        keep_port_forward=args.keep_port_forward,
        tunnel=args.tunnel,
        tunnel_target=args.tunnel_target,
        tunnel_cmd=args.tunnel_cmd,
        debug=args.debug,
    )


def _cmd_install(args: argparse.Namespace, meta_dir: Path, mods_cache_dir: Path) -> int:
    """Handler for `install` / `add` / `i`."""
    ctx = _resolve_profile_context(args, meta_dir, default_is_server=bool(args.server))
    is_server = ctx["is_server"]
    target_dir = ctx["target_dir"]
    resolved_mc = resolve_mc_version(ctx["mc_version"]) if ctx["mc_version"] else None
    install_loader = ctx["loader"] or (
        DEFAULT_SERVER_LOADER if is_server else DEFAULT_CLIENT_LOADER
    )

    print()
    print(cli_style("=" * 60, "36"))
    print(cli_style(f" Installing {len(args.specs)} Content Item(s) -> {target_dir}", "1;36"))
    print(cli_style("=" * 60, "36"))

    for spec in args.specs:
        install_content_spec(
            raw_spec=spec,
            instance_dir=target_dir,
            content_type=args.content_type,
            default_source=args.install_source,
            mc_version=resolved_mc,
            loader=install_loader,
            is_server=is_server,
            world=args.world,
            resolve_deps=not args.no_deps,
            force_reinstall=args.force_reinstall,
            mods_cache_dir=mods_cache_dir,
            cf_api_key=args.cf_api_key,
        )

    print(cli_style("\n[INSTALL] All requested content installed successfully.", "32"))
    if args.launch:
        launch_args = argparse.Namespace(
            profile_name=getattr(args, "instance", None),
            instance=getattr(args, "instance", None),
            gamedir=None,
            meta_explicit=True,
            profile=None if is_server else str(target_dir),
            server_dir=str(target_dir) if is_server else None,
            server=is_server,
            loader=install_loader,
            mc_version=resolved_mc,
            loader_version=ctx["loader_version"],
            arclight_loader=ctx["arclight_loader"],
            custom_path=ctx["custom_path"],
            custom_main_class=ctx["custom_main_class"],
            java_path=ctx["java_path"],
            min_mem=ctx["min_mem"],
            max_mem=ctx["max_mem"],
            extra_jvm_args=ctx["extra_jvm_args"],
            extra_game_args=ctx["extra_game_args"],
            extra_server_args=ctx["extra_server_args"],
            client_id=DEFAULT_MS_CLIENT_ID,
            reauth=False,
            offline=ctx["offline"],
            modpack=None,
            cf_api_key=args.cf_api_key,
            accept_eula=False,
            server_port=ctx["server_port"],
            gui=False,
            port_forward=False,
            keep_port_forward=False,
            tunnel=None,
            tunnel_target=None,
            tunnel_cmd=None,
            debug=args.debug,
        )
        return (
            _cmd_server(launch_args, meta_dir, mods_cache_dir)
            if is_server
            else _cmd_play(launch_args, meta_dir, mods_cache_dir)
        )
    return 0


def _cmd_search(args: argparse.Namespace, meta_dir: Path, mods_cache_dir: Path) -> int:
    """Handler for `search` / `find` / `s`."""
    ctx = _resolve_profile_context(args, meta_dir, default_is_server=bool(args.server))
    is_server = ctx["is_server"]
    target_dir = ctx["target_dir"]
    resolved_mc = resolve_mc_version(ctx["mc_version"]) if ctx["mc_version"] else None
    loader = ctx["loader"]
    query = " ".join(args.query).strip() if args.query else ""

    flat_categories: list[str] = []
    for raw_cat in args.category or []:
        flat_categories.extend(c.strip() for c in str(raw_cat).split(",") if c.strip())

    if (
        not args.pick
        and not args.json_output
        and not args.no_prompt
        and sys.stdin.isatty()
    ):
        interactive_search_browser(
            initial_query=query,
            instance_dir=target_dir,
            sources_spec=args.search_source,
            content_type=args.content_type,
            mc_version=resolved_mc,
            loader=loader,
            categories=flat_categories,
            author=args.author,
            min_downloads=args.min_downloads,
            side_filter=args.side_filter,
            open_source=args.open_source,
            license_filter=args.license_filter,
            include_premium=args.include_premium,
            sort_by=args.sort,
            sort_order=args.sort_order,
            limit=args.limit,
            page=args.page,
            is_server=is_server,
            world=args.world,
            resolve_deps=not args.no_deps,
            force_reinstall=args.force_reinstall,
            mods_cache_dir=mods_cache_dir,
            cf_api_key=args.cf_api_key,
        )
        return 0

    results, warnings = search_content(
        query=query,
        sources_spec=args.search_source,
        content_type=args.content_type,
        mc_version=resolved_mc,
        loader=loader,
        categories=flat_categories,
        author=args.author,
        min_downloads=args.min_downloads,
        side_filter=args.side_filter,
        open_source=args.open_source,
        license_filter=args.license_filter,
        include_premium=args.include_premium,
        sort_by=args.sort,
        sort_order=args.sort_order,
        limit=args.limit,
        page=args.page,
        is_server=is_server,
        cf_api_key=args.cf_api_key,
    )
    if args.json_output:
        print(json.dumps({"results": results, "warnings": warnings}, indent=2))
    else:
        print_search_results(results, query, args.page, args.sort, args.sort_order, warnings)

    if args.pick:
        if not results:
            raise RuntimeError("No search results available to install with --pick.")
        indices = parse_pick_selection(args.pick, len(results))
        install_loader = loader or (
            DEFAULT_SERVER_LOADER if is_server else DEFAULT_CLIENT_LOADER
        )
        for idx in indices:
            target = results[idx - 1]
            install_content_spec(
                raw_spec=target["install_spec"],
                instance_dir=target_dir,
                content_type=(
                    args.content_type
                    if normalize_content_type(args.content_type) != "auto"
                    else target["content_type"]
                ),
                mc_version=resolved_mc,
                loader=install_loader,
                is_server=is_server,
                world=args.world,
                resolve_deps=not args.no_deps,
                force_reinstall=args.force_reinstall,
                mods_cache_dir=mods_cache_dir,
                cf_api_key=args.cf_api_key,
            )
        print(cli_style("\n[INSTALL] Selected search result(s) installed successfully.", "32"))

    return 0


def _cmd_info(args: argparse.Namespace) -> int:
    """Handler for `info` / `show` / `inspect`."""
    details = inspect_content_info(
        args.spec,
        default_source=args.install_source,
        cf_api_key=args.cf_api_key,
    )
    if args.json_output:
        print(json.dumps(details, indent=2))
    else:
        print_content_info(details)
    return 0


def _cmd_list(args: argparse.Namespace, meta_dir: Path) -> int:
    """Handler for `list` / `ls` / `installed`."""
    ctx = _resolve_profile_context(args, meta_dir, default_is_server=bool(args.server))
    if args.json_output:
        entries = load_installed_manifest(ctx["target_dir"])
        print(json.dumps({"directory": str(ctx["target_dir"]), "installed": entries}, indent=2))
        return 0
    return list_installed_content(ctx["target_dir"])


def _cmd_remove(args: argparse.Namespace, meta_dir: Path) -> int:
    """Handler for `remove` / `uninstall` / `rm`."""
    ctx = _resolve_profile_context(args, meta_dir, default_is_server=bool(args.server))
    for target in args.targets:
        uninstall_content(ctx["target_dir"], target)
    return 0


def _cmd_modpack(args: argparse.Namespace, meta_dir: Path, mods_cache_dir: Path) -> int:
    """Handler for `modpack` (`inspect` | `install`)."""
    action = args.modpack_action
    if action == "inspect":
        info, local_path, is_temp = inspect_modpack_source(args.source)
        try:
            if args.json_output:
                print(json.dumps(info, indent=2))
            else:
                print()
                print(cli_style("=" * 60, "36"))
                print(cli_style(f" Modpack Info: {info['name']}", "1;36"))
                print(cli_style("=" * 60, "36"))
                print(f"  Format         : {info['format_label']}")
                if info.get("version_id"):
                    print(f"  Pack Version   : {info['version_id']}")
                print(f"  Minecraft Ver  : {info.get('mc_version') or 'unknown'}")
                print(f"  Loader         : {info.get('loader') or 'unknown'}")
                if info.get("loader_version"):
                    print(f"  Loader Version : {info['loader_version']}")
                print(cli_style("=" * 60, "36"))
            return 0
        finally:
            if is_temp and local_path.exists():
                local_path.unlink(missing_ok=True)

    if action == "install":
        ctx = _resolve_profile_context(args, meta_dir, default_is_server=bool(args.server))
        is_server = ctx["is_server"]
        target_dir = ctx["target_dir"]
        info = install_modpack(
            args.source,
            target_dir,
            cf_api_key=args.cf_api_key,
            mods_cache_dir=mods_cache_dir,
            side="server" if is_server else "client",
        )
        if args.json_output:
            print(json.dumps(info, indent=2))
        return 0

    raise RuntimeError(f"Unknown modpack action: {action}")


def _cmd_auth(args: argparse.Namespace, meta_dir: Path) -> int:
    """Handler for `auth` (`login` | `status` | `logout`)."""
    cache_path = meta_dir / "auth_cache.json"
    action = args.auth_action

    if action == "login":
        session = authenticate(meta_dir, client_id=args.client_id, force_reauth=args.reauth)
        if args.json_output:
            safe_out = {
                "username": session.get("username"),
                "uuid": session.get("uuid"),
                "auth_mode": session.get("auth_mode", "live"),
                "expires_at": session.get("expires_at"),
            }
            print(json.dumps(safe_out, indent=2))
        else:
            print(cli_style(f"[AUTH] Ready: {session['username']} ({session['uuid']})", "32"))
        return 0

    if action == "status":
        status_data: dict = {
            "logged_in": False,
            "cache_file": str(cache_path),
        }
        if cache_path.is_file():
            try:
                cached = json.loads(cache_path.read_text(encoding="utf-8"))
                now = time.time()
                expires_at = float(cached.get("expires_at") or 0)
                status_data.update({
                    "logged_in": bool(cached.get("username")),
                    "username": cached.get("username"),
                    "uuid": cached.get("uuid"),
                    "auth_mode": cached.get("auth_mode", "live"),
                    "token_valid": expires_at > now + 60,
                    "has_refresh_token": bool(cached.get("refresh_token")),
                    "expires_in_minutes": max(0, int((expires_at - now) / 60)),
                })
            except Exception as exc:
                status_data["error"] = str(exc)

        if args.json_output:
            print(json.dumps(status_data, indent=2))
        else:
            print()
            print(cli_style("=" * 60, "36"))
            print(cli_style(" Authentication Status", "1;36"))
            print(cli_style("=" * 60, "36"))
            if not status_data["logged_in"]:
                print("  Status     : Not signed in")
                print(f"  Cache File : {cache_path}")
                print("  Tip        : Run `auth login` to sign in with Microsoft.")
            else:
                tok_str = (
                    cli_style(f"Valid ({status_data['expires_in_minutes']}m remaining)", "32")
                    if status_data["token_valid"]
                    else cli_style("Expired (will auto-refresh)", "33")
                )
                print(f"  Player     : {status_data['username']}")
                print(f"  UUID       : {status_data['uuid']}")
                print(f"  Auth Mode  : {status_data['auth_mode']}")
                print(f"  Token      : {tok_str}")
                print(f"  Refresh    : {'Available' if status_data['has_refresh_token'] else 'None'}")
                print(f"  Cache File : {cache_path}")
            print(cli_style("=" * 60, "36"))
        return 0

    if action == "logout":
        if cache_path.is_file():
            cache_path.unlink()
            print(cli_style(f"[AUTH] Logged out and removed {cache_path}.", "32"))
        else:
            print("[AUTH] No cached session found.")
        return 0

    raise RuntimeError(f"Unknown auth action: {action}")


def _cmd_profile(args: argparse.Namespace, meta_dir: Path, mods_cache_dir: Path) -> int:
    """Handler for `profile` (`list` | `create` | `show` | `delete`)."""
    action = args.profile_action
    profiles = load_saved_profiles(meta_dir)

    if action == "list":
        if args.json_output:
            print(json.dumps(profiles, indent=2))
            return 0
        print()
        print(cli_style("=" * 84, "36"))
        print(cli_style(f" Saved Profiles ({len(profiles)})  |  Registry: {_profiles_registry_path(meta_dir)}", "1;36"))
        print(cli_style("=" * 84, "36"))
        if not profiles:
            print("  (No saved profiles yet. Create one with: profile create <name> -l fabric -v 1.21.4)")
            print(cli_style("=" * 84, "36"))
            return 0
        print(f"  {'Name':<18} {'Mode':<8} {'Loader':<12} {'MC Ver':<10} {'Directory'}")
        print("  " + "-" * 80)
        for name in sorted(profiles.keys(), key=str.lower):
            p = profiles[name]
            print(
                f"  {name:<18} {str(p.get('mode', 'client')):<8} "
                f"{str(p.get('loader') or '-'):<12} "
                f"{str(p.get('mc_version') or '-'):<10} {p.get('dir', '-')}"
            )
        print(cli_style("=" * 84, "36"))
        return 0

    if action == "create":
        name = args.name.strip()
        if not name or not re.fullmatch(r"[A-Za-z0-9._-]+", name):
            raise RuntimeError(
                f"Invalid profile name '{name}'. Use letters, digits, '.', '_', or '-'."
            )
        is_server = bool(args.server or (args.loader in ("spigot", "paper", "arclight")))
        default_root = (
            (meta_dir / "servers" / "instances" / name)
            if is_server
            else (meta_dir / "profiles" / name)
        )
        inst_dir = resolve_path(args.dir) if args.dir else default_root.resolve()
        inst_dir.mkdir(parents=True, exist_ok=True)

        loader = args.loader
        mc_version = args.mc_version
        loader_version = args.loader_version

        if args.modpack:
            pack_info = install_modpack(
                args.modpack,
                inst_dir,
                cf_api_key=args.cf_api_key,
                mods_cache_dir=mods_cache_dir,
                side="server" if is_server else "client",
            )
            mc_version = mc_version or pack_info.get("mc_version")
            loader = loader or pack_info.get("loader")
            loader_version = loader_version or pack_info.get("loader_version")

        loader = loader or (DEFAULT_SERVER_LOADER if is_server else DEFAULT_CLIENT_LOADER)
        valid_set = SERVER_LOADERS if is_server else CLIENT_LOADERS
        if loader not in valid_set:
            raise RuntimeError(
                f"Loader '{loader}' is not valid for {'server' if is_server else 'client'} profiles. "
                f"Choose from: {', '.join(valid_set)}."
            )

        record = {
            "name": name,
            "mode": "server" if is_server else "client",
            "dir": str(inst_dir),
            "loader": loader,
            "mc_version": mc_version or DEFAULT_MC_VERSION,
            "loader_version": loader_version,
            "arclight_loader": args.arclight_loader,
            "custom_path": str(resolve_path(args.custom_path)) if args.custom_path else None,
            "custom_main_class": args.custom_main_class,
            "java_path": str(resolve_path(args.java_path)) if args.java_path else None,
            "min_mem": args.min_mem,
            "max_mem": args.max_mem,
            "server_port": args.server_port,
            "offline": args.offline,
            "extra_jvm_args": args.extra_jvm_args,
            "extra_game_args": args.extra_game_args,
            "extra_server_args": args.extra_server_args,
            "updated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        }
        profiles[name] = record
        save_saved_profiles(meta_dir, profiles)

        if args.json_output:
            print(json.dumps(record, indent=2))
        else:
            launch_cmd = f"server {name}" if is_server else f"play {name}"
            print(cli_style(f"[PROFILE] Saved {record['mode']} profile '{name}' -> {inst_dir}", "32"))
            print(f"          Loader: {loader} | MC: {record['mc_version']} | Launch with: {launch_cmd}")
        return 0

    if action == "show":
        prof = get_saved_profile(meta_dir, args.name)
        if not prof:
            raise RuntimeError(f"Profile '{args.name}' not found.")
        inst_dir = Path(prof["dir"])
        installed = load_installed_manifest(inst_dir) if inst_dir.is_dir() else []
        if args.json_output:
            out = dict(prof)
            out["installed_count"] = len(installed)
            print(json.dumps(out, indent=2))
        else:
            print()
            print(cli_style("=" * 64, "36"))
            print(cli_style(f" Profile: {prof.get('name', args.name)} ({prof.get('mode', 'client')})", "1;36"))
            print(cli_style("=" * 64, "36"))
            for key, label in (
                ("dir", "Directory"),
                ("loader", "Loader"),
                ("mc_version", "MC Version"),
                ("loader_version", "Loader Version"),
                ("arclight_loader", "Arclight Flavor"),
                ("custom_path", "Custom Path"),
                ("java_path", "Java Path"),
                ("min_mem", "Min Memory"),
                ("max_mem", "Max Memory"),
                ("server_port", "Server Port"),
                ("offline", "Offline User"),
            ):
                if prof.get(key) is not None:
                    print(f"  {label:<15}: {prof[key]}")
            print(f"  {'Tracked Content':<15}: {len(installed)} item(s)")
            print(cli_style("=" * 64, "36"))
        return 0

    if action == "delete":
        prof = get_saved_profile(meta_dir, args.name)
        if not prof:
            raise RuntimeError(f"Profile '{args.name}' not found.")
        actual_key = next(k for k in profiles if k.lower() == args.name.strip().lower())
        inst_dir = Path(prof["dir"])
        del profiles[actual_key]
        save_saved_profiles(meta_dir, profiles)
        print(cli_style(f"[PROFILE] Removed '{actual_key}' from profile registry.", "32"))
        if args.delete_files and inst_dir.is_dir():
            if inst_dir.resolve() == DEFAULT_MC_DIR.resolve():
                raise RuntimeError("Refusing to delete default ~/.minecraft directory automatically.")
            if args.yes or (sys.stdin.isatty() and prompt_yes_no(f"Permanently delete directory {inst_dir}?", default=False)):
                shutil.rmtree(inst_dir)
                print(f"[PROFILE] Deleted directory: {inst_dir}")
        return 0

    raise RuntimeError(f"Unknown profile action: {action}")


def _cmd_versions(args: argparse.Namespace) -> int:
    """Handler for `versions` (mc, fabric, quilt, forge, neoforge, paper)."""
    target = args.target.lower()
    mc_ver = args.mc_version
    limit = max(1, int(args.limit))

    if target == "mc":
        manifest = get_json(MOJANG_MANIFEST_URL, quiet=True)
        latest = manifest.get("latest") or {}
        versions = manifest.get("versions") or []
        if not args.snapshots:
            versions = [v for v in versions if v.get("type") == "release"]
        subset = versions[:limit]
        if args.json_output:
            print(json.dumps({"latest": latest, "versions": subset}, indent=2))
            return 0
        print()
        print(cli_style(f" Minecraft Versions (latest release: {latest.get('release')}, snapshot: {latest.get('snapshot')})", "1;36"))
        print("  " + "-" * 58)
        for v in subset:
            rel_date = format_timestamp_date(parse_iso_timestamp(v.get("releaseTime")))
            print(f"  {v['id']:<20} {v.get('type', '?'):<12} {rel_date}")
        return 0

    if target == "fabric":
        if not mc_ver:
            raise RuntimeError("Specify a Minecraft version: `versions fabric <mc_version>`")
        entries = get_json(f"{FABRIC_META_URL}/{resolve_mc_version(mc_ver)}", quiet=True)
        subset = entries[:limit]
        if args.json_output:
            print(json.dumps(subset, indent=2))
            return 0
        print(cli_style(f"\n Fabric Loader versions for Minecraft {mc_ver}:", "1;36"))
        for e in subset:
            ld = e.get("loader") or {}
            tag = cli_style("stable", "32") if ld.get("stable") else cli_style("beta", "33")
            print(f"  {ld.get('version', '?'):<18} [{tag}]")
        return 0

    if target == "quilt":
        if not mc_ver:
            raise RuntimeError("Specify a Minecraft version: `versions quilt <mc_version>`")
        entries = get_json(f"{QUILT_META_URL}/{resolve_mc_version(mc_ver)}", quiet=True)
        subset = entries[:limit]
        if args.json_output:
            print(json.dumps(subset, indent=2))
            return 0
        print(cli_style(f"\n Quilt Loader versions for Minecraft {mc_ver}:", "1;36"))
        for e in subset:
            ld = e.get("loader") or {}
            print(f"  {ld.get('version', '?')}")
        return 0

    if target == "forge":
        promos = (get_json(FORGE_PROMOS_URL, quiet=True)).get("promos") or {}
        if mc_ver:
            resolved = resolve_mc_version(mc_ver)
            matched = {
                k: v for k, v in promos.items() if k.startswith(f"{resolved}-")
            }
            if args.json_output:
                print(json.dumps(matched, indent=2))
                return 0
            print(cli_style(f"\n Forge promotions for Minecraft {resolved}:", "1;36"))
            if not matched:
                print("  (No Forge promotions found for that version.)")
            for k, v in matched.items():
                print(f"  {k:<28} -> {v}")
            return 0
        grouped: dict[str, dict[str, str]] = {}
        for k, v in promos.items():
            if "-" in k:
                mv, kind = k.rsplit("-", 1)
                grouped.setdefault(mv, {})[kind] = str(v)
        sorted_mvs = sorted(grouped.keys(), key=version_sort_key, reverse=True)[:limit]
        out = {mv: grouped[mv] for mv in sorted_mvs}
        if args.json_output:
            print(json.dumps(out, indent=2))
            return 0
        print(cli_style("\n Forge Promotions (Recent Minecraft Versions):", "1;36"))
        for mv in sorted_mvs:
            rec = grouped[mv].get("recommended", "-")
            lat = grouped[mv].get("latest", "-")
            print(f"  {mv:<12} recommended: {rec:<16} latest: {lat}")
        return 0

    if target == "neoforge":
        versions = (get_json(NEOFORGE_VERSIONS_URL, quiet=True)).get("versions") or []
        if mc_ver:
            resolved = resolve_mc_version(mc_ver)
            parts = resolved.split(".")
            prefix = (
                f"{parts[1]}.{parts[2] if len(parts) >= 3 else '0'}."
                if len(parts) >= 2 and parts[0] == "1"
                else f"{resolved}."
            )
            versions = [v for v in versions if v.startswith(prefix)]
        versions.sort(key=version_sort_key, reverse=True)
        subset = versions[:limit]
        if args.json_output:
            print(json.dumps(subset, indent=2))
            return 0
        title = f"NeoForge versions for Minecraft {mc_ver}" if mc_ver else "Recent NeoForge versions"
        print(cli_style(f"\n {title}:", "1;36"))
        for v in subset:
            print(f"  {v}")
        return 0

    if target == "paper":
        if mc_ver:
            resolved = resolve_mc_version(mc_ver)
            try:
                builds = get_json(f"{PAPER_FILL_V3_URL}/versions/{resolved}/builds", quiet=True)
                if isinstance(builds, list):
                    builds.sort(key=lambda b: int(b.get("id", 0)), reverse=True)
                    subset = builds[:limit]
                    if args.json_output:
                        print(json.dumps(subset, indent=2))
                        return 0
                    print(cli_style(f"\n PaperMC builds for Minecraft {resolved}:", "1;36"))
                    for b in subset:
                        ch = str(b.get("channel", "?"))
                        dt = format_timestamp_date(parse_iso_timestamp(b.get("time")))
                        print(f"  build #{b.get('id'):<6} [{ch:<12}] {dt}")
                    return 0
            except Exception:
                pass
            v2 = get_json(f"{PAPER_API_V2_URL}/versions/{resolved}/builds", quiet=True)
            subset = list(reversed(v2.get("builds") or []))[:limit]
            if args.json_output:
                print(json.dumps(subset, indent=2))
                return 0
            print(cli_style(f"\n PaperMC builds for Minecraft {resolved}:", "1;36"))
            for b in subset:
                print(f"  build #{b.get('build'):<6} [{b.get('channel', '?')}]")
            return 0

        # List supported MC versions for Paper
        mc_list: list[str] = []
        try:
            proj = get_json(PAPER_FILL_V3_URL, quiet=True)
            vmap = proj.get("versions") or {}
            if isinstance(vmap, dict):
                for group_vers in vmap.values():
                    if isinstance(group_vers, list):
                        mc_list.extend(str(v) for v in group_vers)
        except Exception:
            proj_v2 = get_json(PAPER_API_V2_URL, quiet=True)
            mc_list = [str(v) for v in (proj_v2.get("versions") or [])]

        mc_list.sort(key=version_sort_key, reverse=True)
        subset = mc_list[:limit]
        if args.json_output:
            print(json.dumps(subset, indent=2))
            return 0
        print(cli_style("\n PaperMC Supported Minecraft Versions:", "1;36"))
        for v in subset:
            print(f"  {v}")
        return 0

    raise RuntimeError(f"Unsupported versions target: {target}")


def _cmd_cache(args: argparse.Namespace, meta_dir: Path, mods_cache_dir: Path) -> int:
    """Handler for `cache` (`info` | `clear`)."""
    action = args.cache_action
    buckets = {
        "mods_cache": mods_cache_dir,
        "installers": meta_dir / "installers",
        "servers_cache": meta_dir / "servers",
        "libraries": meta_dir / "libraries",
        "assets": meta_dir / "assets",
        "runtimes": meta_dir / "runtime",
    }

    if action == "info":
        report: dict[str, dict] = {}
        total_bytes = 0
        for key, path in buckets.items():
            cnt, sz = _dir_stats(path)
            total_bytes += sz
            report[key] = {"path": str(path), "files": cnt, "bytes": sz, "size": format_bytes(sz)}

        if args.json_output:
            print(json.dumps({"total_bytes": total_bytes, "caches": report}, indent=2))
            return 0

        print()
        print(cli_style("=" * 78, "36"))
        print(cli_style(f" Launcher Cache Usage (Total: {format_bytes(total_bytes)})", "1;36"))
        print(cli_style("=" * 78, "36"))
        for key, info in report.items():
            print(f"  {key:<15} {info['files']:>6} file(s)  {info['size']:>10}  {info['path']}")
        print(cli_style("=" * 78, "36"))
        return 0

    if action == "clear":
        targets: list[tuple[str, Path]] = []
        if args.all:
            targets = [
                ("mods_cache", mods_cache_dir),
                ("installers", meta_dir / "installers"),
                ("servers_cache", meta_dir / "servers"),
            ]
        elif args.installers:
            targets = [("installers", meta_dir / "installers")]
        else:
            targets = [("mods_cache", mods_cache_dir)]

        for label, path in targets:
            if not path.is_dir():
                print(f"[CACHE] {label} is already empty ({path}).")
                continue
            cnt, sz = _dir_stats(path)
            if not args.yes and sys.stdin.isatty():
                if not prompt_yes_no(
                    f"Clear {label} ({cnt} file(s), {format_bytes(sz)} at {path})?",
                    default=False,
                ):
                    print(f"[CACHE] Skipped {label}.")
                    continue
            shutil.rmtree(path)
            print(cli_style(f"[CACHE] Cleared {label} ({cnt} file(s), {format_bytes(sz)}).", "32"))
        return 0

    raise RuntimeError(f"Unknown cache action: {action}")


def _cmd_doctor(args: argparse.Namespace, meta_dir: Path, mods_cache_dir: Path) -> int:
    """Handler for `doctor` / `status` — inspects environment, Java, tools, auth, and caches."""
    java_info: dict[str, dict] = {}
    for major in (21, 17, 8):
        found = find_existing_java(meta_dir, major)
        java_info[f"java_{major}"] = (
            {"found": True, "source": found[1], "path": str(found[0])}
            if found
            else {"found": False}
        )

    git_path = _find_git_executable()
    meta_dirs = get_launcher_meta_search_dirs(meta_dir)
    auth_cache = meta_dir / "auth_cache.json"
    auth_user = None
    if auth_cache.is_file():
        try:
            auth_user = json.loads(auth_cache.read_text(encoding="utf-8")).get("username")
        except Exception:
            pass

    profiles = load_saved_profiles(meta_dir)
    mods_cnt, mods_sz = _dir_stats(mods_cache_dir)

    tools_status: dict[str, str | None] = {}
    for tool in ("bore", "playit", "ngrok", "cloudflared", "ssh"):
        found_tool = shutil.which(tool)
        if not found_tool and tool in ("bore", "playit"):
            tdir = meta_dir / "tools" / tool
            if tdir.is_dir():
                for f in tdir.rglob("*"):
                    if f.is_file() and tool in f.name.lower():
                        found_tool = str(f)
                        break
        tools_status[tool] = found_tool

    report = {
        "launcher_version": LAUNCHER_VERSION,
        "python": platform.python_version(),
        "os": get_os_name(),
        "arch": get_os_arch(),
        "meta_dir": str(meta_dir),
        "mods_cache": {"path": str(mods_cache_dir), "files": mods_cnt, "size": format_bytes(mods_sz)},
        "auth_user": auth_user,
        "saved_profiles": len(profiles),
        "git": git_path,
        "java": java_info,
        "local_launcher_metas": [{"label": lbl, "path": str(p)} for lbl, p in meta_dirs],
        "tunnel_tools": tools_status,
    }

    if args.json_output:
        print(json.dumps(report, indent=2))
        return 0

    print()
    print(cli_style("=" * 72, "36"))
    print(cli_style(f" Minecraft Launcher Doctor (v{LAUNCHER_VERSION})", "1;36"))
    print(cli_style("=" * 72, "36"))
    print(f"  Python         : {report['python']} ({report['os']}/{report['arch']})")
    print(f"  Meta Dir       : {meta_dir}")
    print(f"  Mods Cache     : {mods_cache_dir} ({mods_cnt} file(s), {format_bytes(mods_sz)})")
    print(
        f"  Microsoft Auth : "
        + (cli_style(f"Signed in as {auth_user}", "32") if auth_user else cli_style("Not signed in", "33"))
    )
    print(f"  Saved Profiles : {len(profiles)}")
    print(
        f"  Git (Spigot)   : "
        + (cli_style(git_path, "32") if git_path else cli_style("Not found (optional, only for Spigot BuildTools)", "33"))
    )
    print("  Java Runtimes  :")
    for major in (21, 17, 8):
        ji = java_info[f"java_{major}"]
        if ji["found"]:
            print(f"    - Java {major:<2}    : {cli_style('OK', '32')} ({ji['source']}) -> {ji['path']}")
        else:
            print(f"    - Java {major:<2}    : {cli_style('Not installed (auto-downloads via Adoptium when needed)', '33')}")
    print(f"  Launcher Metas : {len(meta_dirs)} folder(s) detected for file reuse")
    for lbl, p in meta_dirs:
        print(f"    - {lbl:<24}: {p}")
    print("  Tunnel Tools   :")
    for tool, tpath in tools_status.items():
        status_str = cli_style(tpath, "32") if tpath else "not installed (auto-downloads for bore/playit)"
        print(f"    - {tool:<12}: {status_str}")
    print(cli_style("=" * 72, "36"))
    return 0


def _split_repl_line(line: str) -> list[str]:
    """Splits a REPL command line while preserving Windows backslashes in paths."""
    if get_os_name() == "windows":
        return [strip_quotes(tok) for tok in shlex.split(line, posix=False)]
    return shlex.split(line, posix=True)


def _cmd_shell(meta_dir: Path, mods_cache_dir: Path, cf_api_key: str | None) -> int:
    """Interactive CLI REPL (`shell` / `repl`) allowing rapid sequential subcommands."""
    print()
    print(cli_style("=" * 68, "36"))
    print(cli_style(f" Minecraft Launcher Interactive CLI Shell (v{LAUNCHER_VERSION})", "1;36"))
    print(cli_style("=" * 68, "36"))
    print("  Type any CLI command (e.g. `search sodium`, `profile list`, `doctor`, `help`).")
    print("  Type `exit` or `quit` (or Ctrl+C / Ctrl+D) to leave.")
    print()

    while True:
        try:
            prompt_str = cli_style("mc> ", "1;32")
            raw_line = input(prompt_str).strip()
        except (EOFError, KeyboardInterrupt):
            print()
            return 0

        if not raw_line:
            continue
        if raw_line.lower() in ("exit", "quit", "q"):
            return 0
        if raw_line.lower() in ("clear", "cls"):
            os.system("cls" if get_os_name() == "windows" else "clear")
            continue

        try:
            tokens = _split_repl_line(raw_line)
        except ValueError as exc:
            print(cli_style(f"[ERROR] Parse error: {exc}", "31"))
            continue

        if not tokens:
            continue
        if tokens[0].lower() == "help":
            tokens = ["--help"] if len(tokens) == 1 else [*tokens[1:], "--help"]
        elif tokens[0].lower() in ("shell", "repl"):
            print("[SHELL] Already inside the interactive CLI shell.")
            continue

        # Inject session-level defaults if user didn't override them
        injected: list[str] = []
        if "--meta" not in tokens and not any(t.startswith("--meta=") for t in tokens):
            injected.extend(["--meta", str(meta_dir)])
        if "--mods-cache" not in tokens and not any(t.startswith("--mods-cache=") for t in tokens):
            injected.extend(["--mods-cache", str(mods_cache_dir)])
        if cf_api_key and "--cf-api-key" not in tokens:
            injected.extend(["--cf-api-key", cf_api_key])

        try:
            run_cli_subcommand([*injected, *tokens], in_shell=True)
        except SystemExit:
            # Keep shell alive after --help or argparse argument error
            continue
        except KeyboardInterrupt:
            print("\n[SHELL] Command cancelled.")
        except Exception as exc:
            print(cli_style(f"[ERROR] {exc}", "31"))


# ------------------------------------------------------------
# Dedicated Subcommand Parser Builder & Router
# ------------------------------------------------------------

CLI_SUBCOMMANDS = {
    "play", "client", "launch", "run",
    "server", "srv", "host",
    "install", "add", "i",
    "search", "find", "s",
    "info", "show", "inspect",
    "list", "ls", "installed",
    "remove", "uninstall", "rm",
    "modpack", "pack",
    "auth", "account", "login",
    "profile", "instance", "profiles", "inst",
    "versions", "vers",
    "cache",
    "wizard", "interactive",
    "doctor", "status",
    "shell", "repl",
}


def build_cli_parser() -> argparse.ArgumentParser:
    """Builds the Step 5 structured CLI parser with subcommands and short flags."""
    # Shared global options usable either BEFORE or AFTER the subcommand.
    # Subparsers use argparse.SUPPRESS so they never clobber root-level values.
    sub_global = argparse.ArgumentParser(add_help=False)
    sub_global.add_argument("--meta", type=str, default=argparse.SUPPRESS, help="Shared metadata directory.")
    sub_global.add_argument("--mods-cache", type=str, default=argparse.SUPPRESS, help="Global mod cache directory.")
    sub_global.add_argument("--cf-api-key", type=str, default=argparse.SUPPRESS, help="Optional CurseForge API key.")
    sub_global.add_argument("--no-color", action="store_true", default=argparse.SUPPRESS, help="Disable colored CLI output.")
    sub_global.add_argument("--debug", action="store_true", default=argparse.SUPPRESS, help="Show launch commands and tracebacks.")

    parser = argparse.ArgumentParser(
        prog="fabric",
        description=(
            f"Cross-Platform Minecraft Client & Server Launcher CLI (v{LAUNCHER_VERSION})\n"
            "  Client loaders : vanilla, fabric, forge, neoforge, quilt, custom\n"
            "  Server loaders : vanilla, fabric, forge, neoforge, spigot, paper, arclight, custom\n"
            "  Content sources: modrinth, curseforge, hangar, spiget, github, url, local\n\n"
            "Run with no arguments for the interactive wizard, or use `--legacy-help` for flat flags."
        ),
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument("-V", "--version", action="version", version=f"%(prog)s {LAUNCHER_VERSION}")
    parser.add_argument("--meta", type=str, default=None, help="Shared metadata directory (default: ~/.minecraft).")
    parser.add_argument("--mods-cache", type=str, default=str(DEFAULT_MODS_CACHE_DIR), help="Global mod/content download cache.")
    parser.add_argument("--cf-api-key", type=str, default=DEFAULT_CF_API_KEY, help="Optional CurseForge API key (or CF_API_KEY env).")
    parser.add_argument("--no-color", action="store_true", default=False, help="Disable ANSI colors.")
    parser.add_argument("--debug", action="store_true", default=False, help="Print full launch commands and tracebacks.")

    subparsers = parser.add_subparsers(dest="command", metavar="<command>")

    # 1. play (client launch)
    p_play = subparsers.add_parser(
        "play",
        aliases=["client", "launch", "run"],
        parents=[sub_global],
        help="Launch a Minecraft client (vanilla/fabric/forge/neoforge/quilt/custom).",
    )
    p_play.add_argument("profile_name", nargs="?", default=None, help="Optional saved profile name or instance directory.")
    p_play.add_argument("-l", "--loader", type=str.lower, choices=CLIENT_LOADERS, default=None, help="Client loader.")
    p_play.add_argument("-v", "--mc-version", type=str, default=None, help="Minecraft version or 'latest'.")
    p_play.add_argument("--loader-version", "--fabric-loader", dest="loader_version", type=str, default=None, help="Explicit loader version.")
    p_play.add_argument("-p", "--profile", type=str, default=None, help="Profile/instance directory.")
    p_play.add_argument("--gamedir", type=str, default=None, help="Set both --meta and --profile to this directory.")
    p_play.add_argument("--modpack", "--mrpack", dest="modpack", type=str, default=None, help="Modpack file path or URL to install.")
    p_play.add_argument("--custom-path", type=str, default=None, help="Custom client profile .json, folder, or .jar.")
    p_play.add_argument("--custom-main-class", type=str, default=None, help="Main-Class override for custom client.")
    p_play.add_argument("--java-path", type=str, default=None, help="Path to a specific Java executable.")
    p_play.add_argument("--min-mem", type=str, default=None, help=f"Minimum JVM memory (default: {MIN_MEMORY}).")
    p_play.add_argument("--max-mem", type=str, default=None, help=f"Maximum JVM memory (default: {MAX_MEMORY}).")
    p_play.add_argument("--extra-jvm-args", type=str, default=None, help="Extra JVM arguments string.")
    p_play.add_argument("--extra-game-args", type=str, default=None, help="Extra Minecraft client arguments string.")
    p_play.add_argument("--client-id", type=str, default=DEFAULT_MS_CLIENT_ID, help="Optional Azure AD Client ID.")
    p_play.add_argument("--reauth", action="store_true", help="Force fresh Microsoft login.")
    p_play.add_argument("--offline", type=str, default=None, help="Offline username (skips Microsoft login).")

    # 2. server (server launch + opt-in port forward / tunneling)
    p_srv = subparsers.add_parser(
        "server",
        aliases=["srv", "host"],
        parents=[sub_global],
        help="Launch a Minecraft server with optional UPnP port forwarding or port tunneling.",
    )
    p_srv.add_argument("profile_name", nargs="?", default=None, help="Optional saved server profile name or directory.")
    p_srv.add_argument("-l", "--loader", type=str.lower, choices=SERVER_LOADERS, default=None, help="Server loader.")
    p_srv.add_argument("-v", "--mc-version", type=str, default=None, help="Minecraft version or 'latest'.")
    p_srv.add_argument("--loader-version", type=str, default=None, help="Explicit loader version or Paper build.")
    p_srv.add_argument("--arclight-loader", type=str.lower, choices=ARCLIGHT_MOD_LOADERS, default=None, help="Arclight flavor.")
    p_srv.add_argument("-d", "--server-dir", type=str, default=None, help="Server directory.")
    p_srv.add_argument("--modpack", "--mrpack", dest="modpack", type=str, default=None, help="Server modpack file path or URL.")
    p_srv.add_argument("--custom-path", type=str, default=None, help="Custom server .jar, args .txt, script, or directory.")
    p_srv.add_argument("--java-path", type=str, default=None, help="Path to a specific Java executable.")
    p_srv.add_argument("--min-mem", type=str, default=None, help=f"Minimum JVM memory (default: {MIN_MEMORY}).")
    p_srv.add_argument("--max-mem", type=str, default=None, help=f"Maximum JVM memory (default: {MAX_MEMORY}).")
    p_srv.add_argument("--extra-jvm-args", type=str, default=None, help="Extra JVM arguments string.")
    p_srv.add_argument("--extra-server-args", type=str, default=None, help="Extra Minecraft server arguments string.")
    p_srv.add_argument("--accept-eula", action="store_true", help="Accept Mojang Server EULA automatically.")
    p_srv.add_argument("--port", "--server-port", dest="server_port", type=int, default=None, help="Server port (default: 25565).")
    p_srv.add_argument("--gui", action="store_true", help="Show server Swing GUI instead of passing nogui.")
    p_srv.add_argument("--port-forward", action="store_true", help="Opt-in: auto-configure UPnP/NAT-PMP port forwarding.")
    p_srv.add_argument("--keep-port-forward", action="store_true", help="Keep UPnP/NAT-PMP mapping after server exits.")
    p_srv.add_argument("--tunnel", type=str.lower, choices=TUNNEL_PROVIDERS, default=None, help="Opt-in: start a port tunnel.")
    p_srv.add_argument("--tunnel-target", type=str, default=None, help="Target host for bore/ssh tunnel.")
    p_srv.add_argument("--tunnel-cmd", type=str, default=None, help="Custom command for `--tunnel custom` ({port}).")

    # 3. install (multi-source content installation)
    all_loaders = sorted(set(CLIENT_LOADERS) | set(SERVER_LOADERS))
    p_inst = subparsers.add_parser(
        "install",
        aliases=["add", "i"],
        parents=[sub_global],
        help="Install mods, plugins, datapacks, resourcepacks, shaderpacks, modpacks, or combos.",
    )
    p_inst.add_argument("specs", nargs="+", help="One or more specs (modrinth:sodium, curseforge:jei, hangar:ViaVersion, spiget:9089, github:o/r, URL, or file).")
    p_inst.add_argument("-t", "--type", "--content-type", dest="content_type", type=str, default="auto", help="Content type (auto/mod/plugin/resourcepack/shaderpack/datapack/modpack/combo).")
    p_inst.add_argument("-s", "--source", "--install-source", dest="install_source", type=str.lower, choices=INSTALL_SOURCES, default="auto", help="Default source for bare names.")
    p_inst.add_argument("-v", "--mc-version", type=str, default=None, help="Target Minecraft version.")
    p_inst.add_argument("-l", "--loader", type=str.lower, choices=all_loaders, default=None, help="Target loader.")
    p_inst.add_argument("--instance", type=str, default=None, help="Target saved profile/server name.")
    p_inst.add_argument("-p", "--profile", type=str, default=None, help="Client profile directory.")
    p_inst.add_argument("-d", "--server-dir", type=str, default=None, help="Server directory.")
    p_inst.add_argument("--server", action="store_true", help="Target a server instance.")
    p_inst.add_argument("-w", "--world", type=str, default=None, help="World name, path, or 'all' for datapacks/combos.")
    p_inst.add_argument("--no-deps", action="store_true", help="Skip required dependency resolution.")
    p_inst.add_argument("-f", "--force", "--force-reinstall", dest="force_reinstall", action="store_true", help="Re-install even if already installed.")
    p_inst.add_argument("--launch", action="store_true", help="Launch client/server after installing.")

    # 4. search (multi-source search, filter, sort & install)
    p_search = subparsers.add_parser(
        "search",
        aliases=["find", "s"],
        parents=[sub_global],
        help="Search, filter, sort, inspect, and install content across repositories.",
    )
    p_search.add_argument("query", nargs="*", help="Search keywords (leave blank to browse popular items).")
    p_search.add_argument("-s", "--source", "--search-source", dest="search_source", type=str, default="auto", help="Sources (auto/all/modrinth/curseforge/hangar/spiget/github, comma-separated).")
    p_search.add_argument("-t", "--type", "--content-type", dest="content_type", type=str, default="auto", help="Content type filter.")
    p_search.add_argument("-v", "--mc-version", type=str, default=None, help="Minecraft version filter.")
    p_search.add_argument("-l", "--loader", type=str.lower, choices=all_loaders, default=None, help="Loader filter.")
    p_search.add_argument("-c", "--category", action="append", default=[], help="Category/tag filter (repeatable).")
    p_search.add_argument("--author", type=str, default=None, help="Author filter.")
    p_search.add_argument("--min-downloads", type=int, default=0, help="Minimum downloads (or GitHub stars).")
    p_search.add_argument("--side", "--side-filter", dest="side_filter", type=str.lower, choices=SIDE_FILTER_OPTIONS, default="any", help="Side support filter.")
    p_search.add_argument("--open-source", action="store_true", help="Only open-source projects.")
    p_search.add_argument("--license", dest="license_filter", type=str, default=None, help="License filter.")
    p_search.add_argument("--include-premium", action="store_true", help="Include paid SpigotMC plugins.")
    p_search.add_argument("--sort", type=str.lower, choices=SEARCH_SORT_OPTIONS, default="relevance", help="Sort field.")
    p_search.add_argument("--order", "--sort-order", dest="sort_order", type=str.lower, choices=("desc", "asc"), default="desc", help="Sort direction.")
    p_search.add_argument("-n", "--limit", type=int, default=15, help="Results per page/source.")
    p_search.add_argument("--page", type=int, default=1, help="1-based page number.")
    p_search.add_argument("--pick", type=str, default=None, help="Install result(s) directly (e.g. 1 or 1,3-5).")
    p_search.add_argument("--no-prompt", action="store_true", help="Print results without interactive prompt.")
    p_search.add_argument("--json", dest="json_output", action="store_true", help="Output JSON.")
    p_search.add_argument("--instance", type=str, default=None, help="Target saved profile/server name.")
    p_search.add_argument("-p", "--profile", type=str, default=None, help="Client profile directory.")
    p_search.add_argument("-d", "--server-dir", type=str, default=None, help="Server directory.")
    p_search.add_argument("--server", action="store_true", help="Target server content.")
    p_search.add_argument("-w", "--world", type=str, default=None, help="Target world for datapacks/combos.")
    p_search.add_argument("--no-deps", action="store_true", help="Skip required dependencies.")
    p_search.add_argument("-f", "--force", "--force-reinstall", dest="force_reinstall", action="store_true", help="Force reinstall.")

    # 5. info
    p_info = subparsers.add_parser(
        "info",
        aliases=["show", "inspect"],
        parents=[sub_global],
        help="Show detailed metadata and recent versions for a project.",
    )
    p_info.add_argument("spec", help="Project spec (e.g. modrinth:sodium, hangar:ViaVersion, github:owner/repo).")
    p_info.add_argument("-s", "--source", "--install-source", dest="install_source", type=str.lower, choices=INSTALL_SOURCES, default="auto")
    p_info.add_argument("--json", dest="json_output", action="store_true", help="Output JSON.")

    # 6. list
    p_list = subparsers.add_parser(
        "list",
        aliases=["ls", "installed"],
        parents=[sub_global],
        help="List content installed in a client profile or server directory.",
    )
    p_list.add_argument("--instance", type=str, default=None, help="Saved profile/server name.")
    p_list.add_argument("-p", "--profile", type=str, default=None, help="Client profile directory.")
    p_list.add_argument("-d", "--server-dir", type=str, default=None, help="Server directory.")
    p_list.add_argument("--server", action="store_true", help="List server instance content.")
    p_list.add_argument("--json", dest="json_output", action="store_true", help="Output JSON.")

    # 7. remove
    p_rm = subparsers.add_parser(
        "remove",
        aliases=["uninstall", "rm"],
        parents=[sub_global],
        help="Uninstall one or more tracked content items.",
    )
    p_rm.add_argument("targets", nargs="+", help="Content name(s), project ID(s), or keys to remove.")
    p_rm.add_argument("--instance", type=str, default=None, help="Saved profile/server name.")
    p_rm.add_argument("-p", "--profile", type=str, default=None, help="Client profile directory.")
    p_rm.add_argument("-d", "--server-dir", type=str, default=None, help="Server directory.")
    p_rm.add_argument("--server", action="store_true", help="Target server instance.")

    # 8. modpack
    p_mp = subparsers.add_parser(
        "modpack",
        aliases=["pack"],
        parents=[sub_global],
        help="Inspect or install a modpack (.mrpack, CurseForge, Prism/MultiMC, ATLauncher, Technic).",
    )
    mp_sub = p_mp.add_subparsers(dest="modpack_action", required=True, metavar="<action>")
    p_mp_insp = mp_sub.add_parser("inspect", parents=[sub_global], help="Inspect modpack metadata without installing.")
    p_mp_insp.add_argument("source", help="Local path or URL to modpack archive.")
    p_mp_insp.add_argument("--json", dest="json_output", action="store_true", help="Output JSON.")

    p_mp_inst = mp_sub.add_parser("install", parents=[sub_global], help="Install a modpack into a directory/instance.")
    p_mp_inst.add_argument("source", help="Local path or URL to modpack archive.")
    p_mp_inst.add_argument("--instance", type=str, default=None, help="Target saved profile/server name.")
    p_mp_inst.add_argument("-p", "--profile", type=str, default=None, help="Client profile directory.")
    p_mp_inst.add_argument("-d", "--server-dir", type=str, default=None, help="Server directory.")
    p_mp_inst.add_argument("--server", action="store_true", help="Install server-side files/overrides.")
    p_mp_inst.add_argument("--json", dest="json_output", action="store_true", help="Output JSON.")

    # 9. auth
    p_auth = subparsers.add_parser(
        "auth",
        aliases=["account", "login"],
        parents=[sub_global],
        help="Manage Microsoft / Minecraft authentication (login, status, logout).",
    )
    auth_sub = p_auth.add_subparsers(dest="auth_action", required=True, metavar="<action>")
    p_auth_login = auth_sub.add_parser("login", parents=[sub_global], help="Sign in with Microsoft and cache session.")
    p_auth_login.add_argument("--reauth", action="store_true", help="Force fresh sign-in.")
    p_auth_login.add_argument("--client-id", type=str, default=DEFAULT_MS_CLIENT_ID, help="Optional Azure AD Client ID.")
    p_auth_login.add_argument("--json", dest="json_output", action="store_true", help="Output JSON.")

    p_auth_status = auth_sub.add_parser("status", parents=[sub_global], help="Show cached Microsoft session status.")
    p_auth_status.add_argument("--json", dest="json_output", action="store_true", help="Output JSON.")

    auth_sub.add_parser("logout", parents=[sub_global], help="Clear cached Microsoft credentials.")

    # 10. profile
    p_prof = subparsers.add_parser(
        "profile",
        aliases=["instance", "profiles", "inst"],
        parents=[sub_global],
        help="Create, list, view, and delete saved client/server profiles.",
    )
    prof_sub = p_prof.add_subparsers(dest="profile_action", required=True, metavar="<action>")
    p_prof_ls = prof_sub.add_parser("list", parents=[sub_global], help="List all saved profiles.")
    p_prof_ls.add_argument("--json", dest="json_output", action="store_true", help="Output JSON.")

    p_prof_cr = prof_sub.add_parser("create", parents=[sub_global], help="Create or update a saved profile.")
    p_prof_cr.add_argument("name", help="Profile name (e.g. survival, smp, modded-121).")
    p_prof_cr.add_argument("--server", action="store_true", help="Create a server profile instead of client.")
    p_prof_cr.add_argument("-l", "--loader", type=str.lower, choices=all_loaders, default=None, help="Loader.")
    p_prof_cr.add_argument("-v", "--mc-version", type=str, default=None, help="Minecraft version.")
    p_prof_cr.add_argument("--loader-version", type=str, default=None, help="Loader version/build.")
    p_prof_cr.add_argument("--arclight-loader", type=str.lower, choices=ARCLIGHT_MOD_LOADERS, default=None)
    p_prof_cr.add_argument("--dir", type=str, default=None, help="Custom directory for this profile.")
    p_prof_cr.add_argument("--modpack", "--mrpack", dest="modpack", type=str, default=None, help="Optional modpack to install & extract version/loader from.")
    p_prof_cr.add_argument("--custom-path", type=str, default=None, help="Custom loader path.")
    p_prof_cr.add_argument("--custom-main-class", type=str, default=None, help="Custom client Main-Class.")
    p_prof_cr.add_argument("--java-path", type=str, default=None, help="Custom Java binary path.")
    p_prof_cr.add_argument("--min-mem", type=str, default=MIN_MEMORY, help="Minimum JVM memory.")
    p_prof_cr.add_argument("--max-mem", type=str, default=MAX_MEMORY, help="Maximum JVM memory.")
    p_prof_cr.add_argument("--port", "--server-port", dest="server_port", type=int, default=None, help="Server port.")
    p_prof_cr.add_argument("--offline", type=str, default=None, help="Default offline username.")
    p_prof_cr.add_argument("--extra-jvm-args", type=str, default=None)
    p_prof_cr.add_argument("--extra-game-args", type=str, default=None)
    p_prof_cr.add_argument("--extra-server-args", type=str, default=None)
    p_prof_cr.add_argument("--json", dest="json_output", action="store_true", help="Output JSON.")

    p_prof_show = prof_sub.add_parser("show", parents=[sub_global], help="Show details of a saved profile.")
    p_prof_show.add_argument("name", help="Profile name.")
    p_prof_show.add_argument("--json", dest="json_output", action="store_true", help="Output JSON.")

    p_prof_del = prof_sub.add_parser("delete", parents=[sub_global], help="Delete a saved profile.")
    p_prof_del.add_argument("name", help="Profile name.")
    p_prof_del.add_argument("--delete-files", action="store_true", help="Also permanently delete the profile folder.")
    p_prof_del.add_argument("-y", "--yes", action="store_true", help="Skip confirmation prompt.")

    # 11. versions
    p_ver = subparsers.add_parser(
        "versions",
        aliases=["vers"],
        parents=[sub_global],
        help="List available versions for mc, fabric, quilt, forge, neoforge, or paper.",
    )
    p_ver.add_argument("target", type=str.lower, choices=("mc", "fabric", "quilt", "forge", "neoforge", "paper"))
    p_ver.add_argument("mc_version", nargs="?", default=None, help="Optional Minecraft version.")
    p_ver.add_argument("--snapshots", action="store_true", help="Include snapshots (for `versions mc`).")
    p_ver.add_argument("-n", "--limit", type=int, default=20, help="Maximum entries to show.")
    p_ver.add_argument("--json", dest="json_output", action="store_true", help="Output JSON.")

    # 12. cache
    p_cache = subparsers.add_parser(
        "cache",
        parents=[sub_global],
        help="Inspect or clear launcher caches (~/.mcmodscache, installers, servers).",
    )
    cache_sub = p_cache.add_subparsers(dest="cache_action", required=True, metavar="<action>")
    p_cache_info = cache_sub.add_parser("info", parents=[sub_global], help="Show cache sizes and file counts.")
    p_cache_info.add_argument("--json", dest="json_output", action="store_true", help="Output JSON.")

    p_cache_clr = cache_sub.add_parser("clear", parents=[sub_global], help="Clear cached downloads.")
    p_cache_clr.add_argument("--installers", action="store_true", help="Clear Forge/NeoForge installer cache.")
    p_cache_clr.add_argument("--all", action="store_true", help="Clear mods cache, installers cache, and server JAR cache.")
    p_cache_clr.add_argument("-y", "--yes", action="store_true", help="Skip confirmation prompt.")

    # 13. doctor
    p_doc = subparsers.add_parser(
        "doctor",
        aliases=["status"],
        parents=[sub_global],
        help="Diagnose Python, Java runtimes, Git, auth, caches, local launchers, and tunnel tools.",
    )
    p_doc.add_argument("--json", dest="json_output", action="store_true", help="Output JSON.")

    # 14. wizard
    subparsers.add_parser(
        "wizard",
        aliases=["interactive"],
        parents=[sub_global],
        help="Start the interactive step-by-step setup wizard.",
    )

    # 15. shell (interactive CLI REPL)
    subparsers.add_parser(
        "shell",
        aliases=["repl"],
        parents=[sub_global],
        help="Start an interactive CLI command shell (`mc> `).",
    )

    return parser


def _detect_cli_mode(raw_argv: list[str]) -> str:
    """
    Determines whether raw_argv invokes the Step 5 subcommand CLI or legacy flat flags.
    Returns: 'subcommand', 'legacy_help', or 'legacy'.
    """
    i = 0
    while i < len(raw_argv):
        tok = raw_argv[i]
        if tok == "--legacy-help":
            return "legacy_help"
        if tok in ("-h", "--help", "-V", "--version"):
            return "subcommand"
        if tok in ("--no-color", "--debug"):
            i += 1
            continue
        if tok in ("--meta", "--mods-cache", "--cf-api-key"):
            i += 2
            continue
        if tok.startswith(("--meta=", "--mods-cache=", "--cf-api-key=")):
            i += 1
            continue
        if tok.lower() in CLI_SUBCOMMANDS:
            return "subcommand"
        return "legacy"
    return "subcommand"


def run_cli_subcommand(raw_argv: list[str], in_shell: bool = False) -> int:
    """Parses and executes a Step 5 CLI subcommand."""
    parser = build_cli_parser()
    args = parser.parse_args(raw_argv)

    configure_cli_colors(disable_color=bool(getattr(args, "no_color", False)))
    meta_explicit = args.meta is not None
    args.meta_explicit = meta_explicit
    meta_dir = resolve_path(args.meta) if args.meta else DEFAULT_MC_DIR.resolve()
    mods_cache_dir = (
        resolve_path(args.mods_cache)
        if getattr(args, "mods_cache", None)
        else DEFAULT_MODS_CACHE_DIR.resolve()
    )

    cmd = (args.command or "").lower()
    try:
        if cmd in ("play", "client", "launch", "run"):
            return _cmd_play(args, meta_dir, mods_cache_dir)
        if cmd in ("server", "srv", "host"):
            return _cmd_server(args, meta_dir, mods_cache_dir)
        if cmd in ("install", "add", "i"):
            return _cmd_install(args, meta_dir, mods_cache_dir)
        if cmd in ("search", "find", "s"):
            return _cmd_search(args, meta_dir, mods_cache_dir)
        if cmd in ("info", "show", "inspect"):
            return _cmd_info(args)
        if cmd in ("list", "ls", "installed"):
            return _cmd_list(args, meta_dir)
        if cmd in ("remove", "uninstall", "rm"):
            return _cmd_remove(args, meta_dir)
        if cmd in ("modpack", "pack"):
            return _cmd_modpack(args, meta_dir, mods_cache_dir)
        if cmd in ("auth", "account", "login"):
            return _cmd_auth(args, meta_dir)
        if cmd in ("profile", "instance", "profiles", "inst"):
            return _cmd_profile(args, meta_dir, mods_cache_dir)
        if cmd in ("versions", "vers"):
            return _cmd_versions(args)
        if cmd == "cache":
            return _cmd_cache(args, meta_dir, mods_cache_dir)
        if cmd in ("doctor", "status"):
            return _cmd_doctor(args, meta_dir, mods_cache_dir)
        if cmd in ("wizard", "interactive"):
            return _run_legacy_or_wizard(prompt_args_interactively())
        if cmd in ("shell", "repl"):
            if in_shell:
                print("[SHELL] Already inside the interactive CLI shell.")
                return 0
            return _cmd_shell(meta_dir, mods_cache_dir, args.cf_api_key)

        parser.print_help()
        return 0
    except Exception:
        if getattr(args, "debug", False):
            traceback.print_exc()
        raise


# ============================================================
# CLI ENTRYPOINT (LEGACY FLAT-FLAG PARSER + UNIFIED ROUTER)
# ============================================================

def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    """Parses command-line arguments."""
    all_loaders = sorted(set(CLIENT_LOADERS) | set(SERVER_LOADERS))
    parser = argparse.ArgumentParser(
        prog="fabric",
        description=(
            "Cross-platform Minecraft Client & Server Launcher.\n"
            "  Client loaders: vanilla, fabric, forge, neoforge, quilt, custom\n"
            "  Server loaders: vanilla, fabric, forge, neoforge, spigot, paper, arclight, custom\n"
            "Run with no arguments for interactive step-by-step prompts."
        ),
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )

    # Mode selection
    parser.add_argument(
        "--server",
        action="store_true",
        help="Launch a Minecraft server instead of a client.",
    )
    parser.add_argument(
        "--mode",
        type=str.lower,
        choices=("client", "server"),
        default=None,
        help="Explicitly choose 'client' or 'server' mode (default: client, or server if --server).",
    )

    # Version & loader selection
    parser.add_argument(
        "--loader",
        type=str.lower,
        choices=all_loaders,
        default=None,
        help=(
            "Mod/server loader to use. Client default: modpack or fabric. "
            "Server default: modpack or paper."
        ),
    )
    parser.add_argument(
        "--mc-version",
        type=str,
        default=None,
        help=f"Minecraft version or 'latest' (default: extracted from modpack/custom or {DEFAULT_MC_VERSION}).",
    )
    parser.add_argument(
        "--loader-version",
        type=str,
        default=None,
        help="Explicit loader version or Paper build number. Default: modpack or latest.",
    )
    parser.add_argument(
        "--fabric-loader",
        type=str,
        default=None,
        help="Alias for --loader-version when using Fabric.",
    )
    parser.add_argument(
        "--arclight-loader",
        type=str.lower,
        choices=ARCLIGHT_MOD_LOADERS,
        default=None,
        help="Arclight mod loader flavor when using `--server --loader arclight` (fabric/neoforge/forge).",
    )
    parser.add_argument(
        "--custom-path",
        type=str,
        default=None,
        help="Path to a custom client profile (.json/dir/.jar) or custom server (.jar/.txt/script/dir).",
    )
    parser.add_argument(
        "--custom-main-class",
        type=str,
        default=None,
        help="Optional Main-Class override when using client `--loader custom`.",
    )

    # Directories & modpacks
    parser.add_argument(
        "--meta",
        type=str,
        default=None,
        help="Shared metadata directory (Java, versions, libraries, assets, server JAR cache, auth cache).",
    )
    parser.add_argument(
        "--profile",
        type=str,
        default=None,
        help="Client profile/instance directory (mods, config, saves, logs).",
    )
    parser.add_argument(
        "--gamedir",
        type=str,
        default=None,
        help="Sets both --meta and --profile to the same directory (default: ~/.minecraft).",
    )
    parser.add_argument(
        "--server-dir",
        type=str,
        default=None,
        help=f"Server instance directory (default: {DEFAULT_SERVER_DIR}).",
    )
    parser.add_argument(
        "--modpack",
        type=str,
        default=None,
        help=(
            "Local path or http(s) URL to a modpack (.mrpack, CurseForge .zip, "
            "Prism/MultiMC .zip, ATLauncher .zip, or Technic .zip)."
        ),
    )
    parser.add_argument(
        "--mrpack",
        type=str,
        default=None,
        help="Alias for --modpack.",
    )
    parser.add_argument(
        "--cf-api-key",
        type=str,
        default=DEFAULT_CF_API_KEY,
        help="Optional CurseForge API key for CurseForge .zip modpacks (or set CF_API_KEY env var).",
    )
    parser.add_argument(
        "--mods-cache",
        type=str,
        default=str(DEFAULT_MODS_CACHE_DIR),
        help=f"Global mod/content download cache directory (default: {DEFAULT_MODS_CACHE_DIR}).",
    )

    # Java & JVM tuning
    parser.add_argument(
        "--java-path",
        type=str,
        default=None,
        help="Path to a specific java executable (overrides automatic Java discovery/download).",
    )
    parser.add_argument(
        "--min-mem",
        type=str,
        default=MIN_MEMORY,
        help=f"Minimum JVM memory (default: {MIN_MEMORY}).",
    )
    parser.add_argument(
        "--max-mem",
        type=str,
        default=MAX_MEMORY,
        help=f"Maximum JVM memory (default: {MAX_MEMORY}).",
    )
    parser.add_argument(
        "--extra-jvm-args",
        type=str,
        default=None,
        help="Extra JVM arguments string (e.g. \"-XX:+UseG1GC -Dfoo=bar\").",
    )
    parser.add_argument(
        "--extra-game-args",
        type=str,
        default=None,
        help="Extra Minecraft client arguments string (e.g. \"--width 1280 --height 720\").",
    )
    parser.add_argument(
        "--extra-server-args",
        type=str,
        default=None,
        help="Extra Minecraft server arguments string (e.g. \"--bonusChest --forceUpgrade\").",
    )

    # Client authentication
    parser.add_argument(
        "--client-id",
        type=str,
        default=DEFAULT_MS_CLIENT_ID,
        help="Optional Azure AD App Client ID (leave unset to use built-in Microsoft Live login).",
    )
    parser.add_argument(
        "--reauth",
        action="store_true",
        help="Force a fresh Microsoft sign-in instead of using cached credentials.",
    )
    parser.add_argument(
        "--offline",
        type=str,
        default=None,
        help="Launch client in offline mode with the given username (skips Microsoft sign-in).",
    )

    # Server options & Opt-in Networking (OFF by default)
    parser.add_argument(
        "--accept-eula",
        action="store_true",
        help="Accept Mojang's Minecraft Server EULA (https://aka.ms/MinecraftEULA) automatically.",
    )
    parser.add_argument(
        "--server-port",
        type=int,
        default=None,
        help="Set/override server-port in server.properties (default: existing or 25565).",
    )
    parser.add_argument(
        "--gui",
        action="store_true",
        help="Show the Minecraft server Swing GUI instead of passing `nogui`.",
    )
    parser.add_argument(
        "--port-forward",
        action="store_true",
        help="Opt-in: automatically set up router port forwarding via UPnP IGD / NAT-PMP (OFF by default).",
    )
    parser.add_argument(
        "--keep-port-forward",
        action="store_true",
        help="When used with --port-forward, keep the UPnP/NAT-PMP mapping active after the server stops.",
    )
    parser.add_argument(
        "--tunnel",
        type=str.lower,
        choices=TUNNEL_PROVIDERS,
        default=None,
        help=(
            "Opt-in: start a port tunnel for the server (playit, bore, ngrok, cloudflared, ssh, custom). "
            "OFF by default."
        ),
    )
    parser.add_argument(
        "--tunnel-target",
        type=str,
        default=None,
        help="Optional target for --tunnel (e.g. 'bore.pub' for bore, or 'user@vps.com' / '25565:serveo.net' for ssh).",
    )
    parser.add_argument(
        "--tunnel-cmd",
        type=str,
        default=None,
        help="Custom tunnel command when using `--tunnel custom` (supports `{port}` placeholder).",
    )

    # Content installation (Step 3)
    parser.add_argument(
        "--install",
        action="append",
        default=[],
        metavar="SPEC",
        help=(
            "Install content (repeatable). Accepts modrinth:<slug>, curseforge:<id|slug>, "
            "hangar:<slug>, spiget:<id>, github:<owner/repo>, a URL, or a local file path."
        ),
    )
    parser.add_argument(
        "--content-type",
        type=str,
        default="auto",
        help=(
            "Content type for --install: auto, mod, plugin, resourcepack, shaderpack, "
            "datapack, modpack, or combo (data+resourcepack combo). Default: auto."
        ),
    )
    parser.add_argument(
        "--install-source",
        type=str.lower,
        choices=INSTALL_SOURCES,
        default="auto",
        help="Default repository for bare --install names without a prefix (default: auto).",
    )
    parser.add_argument(
        "--world",
        type=str,
        default=None,
        help="World name, path, or 'all' (client) for installing datapacks or data+resource combos.",
    )
    parser.add_argument(
        "--no-deps",
        action="store_true",
        help="Skip automatic resolution of required dependencies during --install.",
    )
    parser.add_argument(
        "--force-reinstall",
        action="store_true",
        help="Re-install items even if already recorded in .installed_content.json.",
    )
    parser.add_argument(
        "--launch",
        action="store_true",
        help="Also launch the client/server after completing --install actions.",
    )
    parser.add_argument(
        "--list-installed",
        action="store_true",
        help="List all content installed in the target profile/server directory and exit.",
    )
    parser.add_argument(
        "--uninstall",
        type=str,
        default=None,
        metavar="NAME_OR_ID",
        help="Uninstall a tracked content item by key, project ID, or title and exit.",
    )

    # Content search, filtering, sorting, inspection & installing from results (Step 4)
    parser.add_argument(
        "--search",
        nargs="?",
        const="",
        default=None,
        metavar="QUERY",
        help=(
            "Search for mods, plugins, resourcepacks, shaderpacks, datapacks, modpacks, or combos. "
            "Pass an empty string or omit QUERY to browse top/popular items."
        ),
    )
    parser.add_argument(
        "--search-source",
        type=str,
        default="auto",
        help=(
            "Repository(ies) to search, comma-separated: auto, all, modrinth, curseforge, "
            "hangar, spiget, github (default: auto)."
        ),
    )
    parser.add_argument(
        "--sort",
        type=str.lower,
        choices=SEARCH_SORT_OPTIONS,
        default="relevance",
        help="Sort search results by: relevance, downloads, follows, updated, newest, name (default: relevance).",
    )
    parser.add_argument(
        "--sort-order",
        type=str.lower,
        choices=("desc", "asc"),
        default="desc",
        help="Sort direction: desc or asc (default: desc).",
    )
    parser.add_argument(
        "--limit",
        type=int,
        default=15,
        help="Maximum results per source/page (default: 15, max: 100).",
    )
    parser.add_argument(
        "--page",
        type=int,
        default=1,
        help="1-based results page number (default: 1).",
    )
    parser.add_argument(
        "--category",
        action="append",
        default=[],
        help="Filter search results by category/tag (repeatable or comma-separated, e.g. --category optimization).",
    )
    parser.add_argument(
        "--author",
        type=str,
        default=None,
        help="Filter search results by author name (case-insensitive substring).",
    )
    parser.add_argument(
        "--min-downloads",
        type=int,
        default=0,
        help="Filter search results to items with at least N downloads (or stars on GitHub).",
    )
    parser.add_argument(
        "--side-filter",
        type=str.lower,
        choices=SIDE_FILTER_OPTIONS,
        default="any",
        help="Filter by client/server environment support: any, client, server, both (default: any).",
    )
    parser.add_argument(
        "--open-source",
        action="store_true",
        help="Filter search results to open-source projects only.",
    )
    parser.add_argument(
        "--license",
        dest="license_filter",
        type=str,
        default=None,
        help="Filter search results by license identifier (e.g., MIT, LGPL-3.0, GPL-3.0).",
    )
    parser.add_argument(
        "--include-premium",
        action="store_true",
        help="Include paid/premium SpigotMC plugins in search results (excluded by default).",
    )
    parser.add_argument(
        "--pick",
        type=str,
        default=None,
        metavar="INDICES",
        help="Immediately install search result(s) by number (e.g. --pick 1 or --pick 1,3-5).",
    )
    parser.add_argument(
        "--info",
        type=str,
        default=None,
        metavar="SPEC",
        help="Show detailed metadata and recent versions for a project spec (e.g. modrinth:sodium) and exit.",
    )
    parser.add_argument(
        "--no-prompt",
        action="store_true",
        help="Print --search results and exit without opening the interactive install prompt.",
    )
    parser.add_argument(
        "--json",
        dest="json_output",
        action="store_true",
        help="Output --search or --info results as machine-readable JSON.",
    )

    parser.add_argument(
        "--debug",
        action="store_true",
        help="Print full launch command and tracebacks on error.",
    )

    return parser.parse_args(argv)


def _run_legacy_or_wizard(args: argparse.Namespace) -> int:
    """Executes an argparse.Namespace built by either the no-args wizard or legacy flat flags."""
    cached_pack_archive: Path | None = getattr(args, "_cached_pack_archive", None)
    cached_pack_is_temp: bool = getattr(args, "_cached_pack_is_temp", False)

    try:
        is_server = bool(args.server or args.mode == "server")
        # Auto-infer server mode if user passed server-only flags explicitly
        if not is_server and args.mode is None and (
            args.server_dir
            or args.accept_eula
            or args.port_forward
            or args.tunnel
            or (args.loader in ("spigot", "paper", "arclight"))
        ):
            is_server = True

        base_dir = resolve_path(args.gamedir) if args.gamedir else DEFAULT_MC_DIR.resolve()
        meta_dir = resolve_path(args.meta) if args.meta else base_dir
        profile_dir = resolve_path(args.profile) if args.profile else base_dir
        server_dir = (
            resolve_path(args.server_dir)
            if args.server_dir
            else (resolve_path(args.profile) if (is_server and args.profile) else DEFAULT_SERVER_DIR.resolve())
        )
        mods_cache_dir = (
            resolve_path(args.mods_cache)
            if getattr(args, "mods_cache", None)
            else DEFAULT_MODS_CACHE_DIR.resolve()
        )

        loader = args.loader
        mc_version = args.mc_version
        loader_version = args.loader_version or args.fabric_loader

        target_instance_dir = server_dir if is_server else profile_dir

        # Step 3: Content management & installation commands
        if getattr(args, "list_installed", False):
            return list_installed_content(target_instance_dir)

        if getattr(args, "uninstall", None):
            return uninstall_content(target_instance_dir, args.uninstall)

        # Step 4: Detailed project inspection (--info)
        if getattr(args, "info", None):
            details = inspect_content_info(
                args.info,
                default_source=args.install_source,
                cf_api_key=args.cf_api_key,
            )
            if getattr(args, "json_output", False):
                print(json.dumps(details, indent=2))
            else:
                print_content_info(details)
            return 0

        # Step 4: Multi-source content search, filtering, sorting & install-from-results (--search)
        if getattr(args, "search", None) is not None:
            resolved_mc_for_search = (
                resolve_mc_version(mc_version) if mc_version else None
            )
            flat_categories: list[str] = []
            for raw_cat in getattr(args, "category", None) or []:
                flat_categories.extend(
                    c.strip() for c in str(raw_cat).split(",") if c.strip()
                )

            if (
                not getattr(args, "pick", None)
                and not getattr(args, "json_output", False)
                and not getattr(args, "no_prompt", False)
                and sys.stdin.isatty()
            ):
                interactive_search_browser(
                    initial_query=args.search,
                    instance_dir=target_instance_dir,
                    sources_spec=args.search_source,
                    content_type=args.content_type,
                    mc_version=resolved_mc_for_search,
                    loader=loader,
                    categories=flat_categories,
                    author=args.author,
                    min_downloads=args.min_downloads,
                    side_filter=args.side_filter,
                    open_source=args.open_source,
                    license_filter=args.license_filter,
                    include_premium=args.include_premium,
                    sort_by=args.sort,
                    sort_order=args.sort_order,
                    limit=args.limit,
                    page=args.page,
                    is_server=is_server,
                    world=args.world,
                    resolve_deps=not args.no_deps,
                    force_reinstall=args.force_reinstall,
                    mods_cache_dir=mods_cache_dir,
                    cf_api_key=args.cf_api_key,
                )
            else:
                results, warnings = search_content(
                    query=args.search,
                    sources_spec=args.search_source,
                    content_type=args.content_type,
                    mc_version=resolved_mc_for_search,
                    loader=loader,
                    categories=flat_categories,
                    author=args.author,
                    min_downloads=args.min_downloads,
                    side_filter=args.side_filter,
                    open_source=args.open_source,
                    license_filter=args.license_filter,
                    include_premium=args.include_premium,
                    sort_by=args.sort,
                    sort_order=args.sort_order,
                    limit=args.limit,
                    page=args.page,
                    is_server=is_server,
                    cf_api_key=args.cf_api_key,
                )
                if getattr(args, "json_output", False):
                    print(json.dumps({"results": results, "warnings": warnings}, indent=2))
                else:
                    print_search_results(
                        results, args.search, args.page, args.sort, args.sort_order, warnings
                    )

                if getattr(args, "pick", None):
                    if not results:
                        raise RuntimeError("No search results available to install with --pick.")
                    indices = parse_pick_selection(args.pick, len(results))
                    install_loader = loader or (
                        DEFAULT_SERVER_LOADER if is_server else DEFAULT_CLIENT_LOADER
                    )
                    for idx in indices:
                        target = results[idx - 1]
                        install_content_spec(
                            raw_spec=target["install_spec"],
                            instance_dir=target_instance_dir,
                            content_type=(
                                args.content_type
                                if normalize_content_type(args.content_type) != "auto"
                                else target["content_type"]
                            ),
                            mc_version=resolved_mc_for_search,
                            loader=install_loader,
                            is_server=is_server,
                            world=args.world,
                            resolve_deps=not args.no_deps,
                            force_reinstall=args.force_reinstall,
                            mods_cache_dir=mods_cache_dir,
                            cf_api_key=args.cf_api_key,
                        )
                    print("\n[INSTALL] Selected search result(s) installed successfully.")

            if not getattr(args, "launch", False):
                return 0

        install_specs: list[str] = getattr(args, "install", None) or []
        if install_specs:
            resolved_mc_for_install = (
                resolve_mc_version(mc_version) if mc_version else None
            )
            install_loader = loader or (
                DEFAULT_SERVER_LOADER if is_server else DEFAULT_CLIENT_LOADER
            )
            print()
            print("=" * 60)
            print(f" Installing {len(install_specs)} Content Item(s)")
            print("=" * 60)
            for spec in install_specs:
                install_content_spec(
                    raw_spec=spec,
                    instance_dir=target_instance_dir,
                    content_type=args.content_type,
                    default_source=args.install_source,
                    mc_version=resolved_mc_for_install,
                    loader=install_loader,
                    is_server=is_server,
                    world=args.world,
                    resolve_deps=not args.no_deps,
                    force_reinstall=args.force_reinstall,
                    mods_cache_dir=mods_cache_dir,
                    cf_api_key=args.cf_api_key,
                )
            print("\n[INSTALL] All requested content installed successfully.")
            if not getattr(args, "launch", False):
                return 0

        modpack_source = args.modpack or args.mrpack
        if modpack_source:
            pack_info = install_modpack(
                modpack_source,
                target_instance_dir,
                cf_api_key=args.cf_api_key,
                cached_archive=cached_pack_archive,
                mods_cache_dir=mods_cache_dir,
                side="server" if is_server else "client",
            )
            if not mc_version and pack_info.get("mc_version"):
                mc_version = pack_info["mc_version"]
            if not loader and pack_info.get("loader"):
                loader = pack_info["loader"]
            if not loader_version and pack_info.get("loader_version"):
                loader_version = pack_info["loader_version"]

        # If user passed --custom-path without --loader, assume custom loader
        if not loader and args.custom_path:
            loader = "custom"

        extra_jvm = shlex.split(args.extra_jvm_args) if args.extra_jvm_args else []

        try:
            if is_server:
                loader = loader or DEFAULT_SERVER_LOADER
                if loader not in SERVER_LOADERS:
                    raise RuntimeError(
                        f"Loader '{loader}' is not a valid server loader. "
                        f"Choose one of: {', '.join(SERVER_LOADERS)}."
                    )
                extra_server = (
                    shlex.split(args.extra_server_args) if args.extra_server_args else []
                )
                return build_and_launch_server(
                    meta_dir=meta_dir,
                    server_dir=server_dir,
                    loader=loader,
                    mc_version=mc_version,
                    loader_version=loader_version,
                    arclight_loader=args.arclight_loader,
                    custom_path=args.custom_path,
                    java_path=args.java_path,
                    min_memory=args.min_mem,
                    max_memory=args.max_mem,
                    extra_jvm_args=extra_jvm,
                    extra_server_args=extra_server,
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

            loader = loader or DEFAULT_CLIENT_LOADER
            if loader not in CLIENT_LOADERS:
                raise RuntimeError(
                    f"Loader '{loader}' is not a valid client loader. "
                    f"Choose one of: {', '.join(CLIENT_LOADERS)}."
                )

            # Authenticate (or build offline profile)
            if args.offline:
                auth = {
                    "username": args.offline,
                    "uuid": uuid.uuid3(uuid.NAMESPACE_DNS, f"OfflinePlayer:{args.offline}").hex,
                    "access_token": "0",
                    "user_type": "legacy",
                }
            else:
                auth = authenticate(meta_dir, client_id=args.client_id, force_reauth=args.reauth)

            extra_game = shlex.split(args.extra_game_args) if args.extra_game_args else []

            return build_and_launch_client(
                meta_dir=meta_dir,
                profile_dir=profile_dir,
                loader=loader,
                mc_version=mc_version,
                loader_version=loader_version,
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
        except Exception:
            if args.debug:
                traceback.print_exc()
            raise
    finally:
        if cached_pack_is_temp and cached_pack_archive and cached_pack_archive.exists():
            cached_pack_archive.unlink(missing_ok=True)


def main(argv: list[str] | None = None) -> int:
    raw_argv = sys.argv[1:] if argv is None else argv
    if not raw_argv:
        configure_cli_colors(disable_color=False)
        return _run_legacy_or_wizard(prompt_args_interactively())

    cli_mode = _detect_cli_mode(raw_argv)
    if cli_mode == "legacy_help":
        parse_args(["--help"])
        return 0
    if cli_mode == "subcommand":
        return run_cli_subcommand(raw_argv)

    configure_cli_colors(disable_color="--no-color" in raw_argv)
    return _run_legacy_or_wizard(parse_args(raw_argv))


if __name__ == "__main__":
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        print("\n[EXIT] Interrupted by user.")
        sys.exit(130)
    except Exception as exc:
        print(f"\n[ERROR] {exc}", file=sys.stderr)
        sys.exit(1)