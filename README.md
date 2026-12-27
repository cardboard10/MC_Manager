# Minecraft Custom Launcher (`MCM.py`)

A single-file, cross-platform **Minecraft: Java Edition client & server launcher** written in Python using **only the Python standard library** (with optional enhancements if `pygame`, `blessed`, or `Pillow` are installed).

Manage client and server instances, search and install mods, plugins, packs, shaders, or modpacks across multiple repositories, forward or tunnel server ports on demand, browse/manage/paint skins, and drive everything from your choice of **CLI, Interactive Wizard, REPL Shell, Full-Screen TUI, Desktop GUI (`pygame` / `tkinter`), or Browser WebUI**.

---

## Features

### Client Launching
* **6 Client Loaders:** `vanilla`, `fabric`, `forge` (legacy & modern headless processor runner), `neoforge`, `quilt`, and `custom` (`.json` profile, `.jar`, Java agent, or version folder).
* **Version & Argument Support:** Supports explicit versions or `latest` / `latest-release` / `latest-snapshot`, configurable `-Xms`/`-Xmx` memory, custom JVM/game args, and Windows `@argfile` command-line handling.
* **Authentication:** Microsoft / Xbox Live OAuth 2.0 Device Code sign-in with local token caching & silent refresh (plus optional custom Azure client ID), or `--offline <username>` mode.
* **Smart Runtime & Metadata Reuse:**
  * Automatically locates existing Java 8 / 17 / 21 runtimes from system PATH, `JAVA_HOME`, or other installed launchers (Official, ModrinthApp, Prism, MultiMC, CurseForge, ATLauncher, GDLauncher, Lunar) and downloads Adoptium Temurin automatically if needed.
  * Reuses cached version JSONs, libraries, client JARs, and assets from existing local launchers to avoid redundant downloads.

### Server Hosting & Opt-In Networking
* **8 Server Loaders:** `vanilla`, `fabric`, `forge`, `neoforge`, `spigot` (official BuildTools), `paper` (Fill v3 + v2 fallback), `arclight` (`fabric`, `neoforge`, or `forge` hybrid), and `custom` (`.jar`, `@args.txt`, `.sh`/`.bat`/`.cmd`, or folder).
* **Opt-In Port Forwarding (`--port-forward`):** Pure-stdlib UPnP IGD and NAT-PMP router mapping with automatic cleanup on exit (`--keep-port-forward` to leave it active).
* **Opt-In Port Tunneling (`--tunnel`):** Built-in support for `playit`, `bore`, `ngrok`, `cloudflared`, `ssh`, and `custom` commands (auto-downloads `bore` and `playit` binaries on demand).
* **Interactive EULA & Port Management:** Prompts or writes `eula=true` (`--accept-eula`), reads/configures `server-port` in `server.properties`, and supports graceful `stop` shutdown plus live `mc>` server console input in the GUI/WebUI.

### Multi-Source Content Search, Installer & Modpacks
* **Content Types:** `mod`, `plugin`, `resourcepack`, `shaderpack`, `datapack` (with `--world <name>` or `--world all` targeting), `modpack`, and `combo` (data+resourcepack dual packs, nested zips, or multi-folder bundles).
* **Supported Sources & Specs:** Modrinth (`modrinth:` / `mr:`), CurseForge (`curseforge:` / `cf:` via API/proxy or CFWidget + ForgeCDN), Hangar (`hangar:`), Spiget (`spiget:` / `spigot:`), GitHub Releases (`github:` / `gh:`), direct URLs (`url:`), and local files (`file:` or path).
* **Filtering, Sorting & Inspection:** Filter by type, source, Minecraft version, loader, category, author, minimum downloads, side (`any`, `client`, `server`, `both`), open-source/license, or Spigot premium status; sort by `relevance`, `downloads`, `follows`, `updated`, `newest`, or `name` (`asc`/`desc`), inspect metadata/versions (`info`), and output JSON (`--json`).
* **5 Modpack Formats:** Modrinth (`.mrpack`), CurseForge (`.zip`), Prism / MultiMC (`.zip`), ATLauncher (`.zip`), and Technic (`.zip`)—automatically inspecting and extracting Minecraft version and loader metadata.
* **Dependency Resolution & Caching:** Resolves required dependencies, tracks installed files per instance (`.installed_content.json`) for clean `list` and `remove` / `--uninstall`, and caches downloads globally in `~/.mcmodscache` with hash verification.

### Skins Library, Online Browser & 64x64 Skin Editor
* **Local Skin Library (`skin` / `skins`):** Validates `64x64` and `64x32` PNG skins with `classic` or `slim` variants; add from local files (`add-file`), URLs (`add-url`), or any Minecraft Java username (`add-player`), toggle models, delete entries, inspect active Mojang skin/cape (`current`), apply (`apply`), or reset (`reset`).
* **Online Skin Browser:** Search and preview skins across `mineskin`, `skindex`, `mcskinsnet`, `skinmc`, and `player` lookups with preview caching.
* **64x64 Pixel-Art Skin Editor (GUI & WebUI):** Paint with brush, eraser, fill, and eyedropper tools, X-axis mirror, grid and UV region overlays, undo/redo, color swatches/hex input, starter/blank templates, front/back previews, PNG export, library saving, and Mojang upload.

### Multiple Frontends in One File
* **Desktop GUI (`gui`):** Modrinth-inspired dark `pygame` interface with resizable split panels, `Ctrl+K` Command Palette, Vim/TUI keyboard shortcuts (`1-6`, `j`/`k`, `/`, `i`, `` ` ``, `?`), live `mc>` server console, toggleable real project/profile icons, EULA popup, and Stop / Force Kill controls. Automatically falls back to Python's built-in `tkinter` if `pygame` is not installed (`--backend tk` / `--no-pygame`).
* **Browser WebUI (`webui` / `web`):** Zero-dependency embedded HTTP server (`127.0.0.1:8765` by default) mirroring the dark workspace, resizable panes, live server console, skin browser/editor, and optional `--token` protection for LAN (`--host 0.0.0.0`) access.
* **Full-Screen TUI (`tui`):** Flicker-free 5-tab terminal UI using `blessed` if installed or a built-in pure-stdlib ANSI backend (`--no-blessed`) for Windows PowerShell/CMD, macOS, and Linux.
* **CLI, Wizard & Shell:** Structured subcommands (`play`, `server`, `install`, `search`, `info`, `list`, `remove`, `modpack`, `profile`, `auth`, `skin`/`skins`, `versions`, `cache`, `doctor`, `wizard`, `shell`, `tui`, `gui`, `webui`/`web`), an interactive step-by-step wizard (default with no args), an interactive `mc>` REPL (`shell`), and backwards-compatible flat flags (`--legacy-help`).

---

## Requirements

* **Python 3.8+** (Windows, macOS, or Linux)
* **Required third-party packages:** None (100% Python standard library)
* **Optional packages:**
  * `pygame` — Enables the primary dark-mode Desktop GUI (`pip install pygame`)
  * `blessed` — Optional terminal input/sizing backend for `tui` (`pip install blessed`)
  * `Pillow` — Optional WebP/JPEG/exotic-PNG decoding for icons and skin previews (`pip install pillow`)
* **Git** — Only required if building Spigot servers via BuildTools (Paper, Fabric, Forge, NeoForge, Vanilla, and Arclight do not require Git).

---

## Quick Start

```bash
# 1. Run the interactive setup wizard (no arguments)
python MCM.py

# 2. Check your environment (Java, Git, caches, GUI/TUI backends)
python MCM.py doctor

# 3. Launch an interface
python MCM.py gui              # pygame (auto-falls back to tkinter)
python MCM.py gui --no-pygame  # force built-in tkinter GUI
python MCM.py webui            # browser WebUI at http://127.0.0.1:8765
python MCM.py tui              # full-screen terminal UI
python MCM.py shell            # interactive mc> CLI shell
```

---

## CLI Usage Examples

### Saved Profiles & Launching
```bash
# Create saved client and server profiles
python MCM.py profile create survival -l fabric -v 1.21.4 -d ./instances/survival
python MCM.py profile create smp --server -l paper -v 1.21.4 -d ./servers/smp

# Launch saved profiles
python MCM.py play survival
python MCM.py server smp --accept-eula

# One-off client launch (offline mode)
python MCM.py play -l neoforge -v 1.21.4 -p ./instances/test --offline TestPlayer

# One-off server launch with opt-in UPnP port forwarding or bore tunnel
python MCM.py server -l paper -v 1.21.4 -d ./servers/smp --accept-eula --port-forward
python MCM.py server -l fabric -v 1.21.4 -d ./servers/modded --accept-eula --tunnel bore
```

### Searching, Inspecting & Installing Content
```bash
# Interactive multi-source search
python MCM.py search sodium -t mod -l fabric -v 1.21.4 --sort downloads

# Non-interactive search across plugin repositories
python MCM.py search economy --server -t plugin -s modrinth,hangar,spiget --no-prompt

# Inspect project details & recent versions
python MCM.py info modrinth:sodium
python MCM.py info hangar:ViaVersion

# Install mods, plugins, datapacks, or GitHub releases
python MCM.py install modrinth:sodium modrinth:lithium --instance survival
python MCM.py install hangar:ViaVersion spiget:9089 --instance smp
python MCM.py install github:IrisShaders/Iris --instance survival

# Manage installed content
python MCM.py list --instance survival
python MCM.py remove sodium --instance survival
```

### Skins, Modpacks, Auth & Maintenance
```bash
# Skin library, player import, online browser & Mojang upload/reset
python MCM.py skin list
python MCM.py skin add-player Notch
python MCM.py skin browse cyberpunk -s all --pick 1 --apply
python MCM.py skin upload-file ./my-skin.png --variant slim --save
python MCM.py skin apply Notch
python MCM.py skin current

# Inspect or install any supported modpack (.mrpack / .zip / URL)
python MCM.py modpack inspect ./my-pack.mrpack
python MCM.py modpack install ./my-pack.mrpack -d ./instances/my-pack

# Manage Microsoft auth, loader versions, and caches
python MCM.py auth status
python MCM.py versions paper 1.21.4
python MCM.py cache info
python MCM.py cache clear mods
```

### Browser WebUI on LAN
```bash
# Bind to all interfaces with token authentication
python MCM.py webui --host 0.0.0.0 --port 8765 --token my-secret-token
```

Run `python MCM.py --help` for all subcommands, or `python MCM.py --legacy-help` for the backwards-compatible flat-flag interface.

---

## Configuration & Storage

| Path / Env Var | Purpose |
| :--- | :--- |
| `~/.minecraft` (override with `--meta`) | Shared Minecraft metadata, Java runtimes, auth cache (`auth_cache.json`), icon cache, skin library (`skins/`), and saved profiles (`launcher_profiles_cli.json`). |
| `~/.mcmodscache` (override with `MC_MODS_CACHE` or `--mods-cache`) | Global content/mod download cache shared across instances. |
| `CF_API_KEY` (or `--cf-api-key`) | Optional official CurseForge API key (keyless fallback is used automatically when unset). |
| `MC_CLIENT_ID` (or `--client-id`) | Optional custom Azure AD Client ID for Microsoft OAuth. |
| `MINESKIN_API_KEY` | Optional MineSkin API key used when browsing MineSkin. |

---

## Notes

* **Minecraft EULA:** Running a Minecraft server requires agreeing to the [Minecraft EULA](https://aka.ms/MinecraftEULA).
* **Mojang / Microsoft:** This project is an independent open-source tool and is not affiliated with Mojang AB or Microsoft.
* **WebUI Security:** `webui` binds to `127.0.0.1` (localhost) by default. Always pass `--token <secret>` if you expose it to your local network with `--host 0.0.0.0`.