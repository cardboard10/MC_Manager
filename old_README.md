# [Project Name]

A single-file, cross-platform **Minecraft: Java Edition client & server launcher** written in Python using **only the Python standard library** (with optional enhancements if `pygame`, `blessed`, or `Pillow` are installed).

Manage client and server instances, search and install mods/plugins/packs across multiple repositories, forward or tunnel server ports on demand, and drive everything from your choice of **CLI, Interactive Wizard, REPL Shell, Full-Screen TUI, Desktop GUI (`pygame` / `tkinter`), or Browser WebUI**.

---

## Features

### Client Launching
* **6 Client Loaders:** `vanilla`, `fabric`, `forge` (legacy & modern headless processor runner), `neoforge`, `quilt`, and `custom` (`.json` profile, `.jar`, Java agent, or version folder).
* **Authentication:** Microsoft / Xbox Live OAuth 2.0 Device Code sign-in with local token caching & silent refresh, plus `--offline <username>` mode.
* **Smart Runtime & Metadata Reuse:**
  * Automatically locates existing Java 8 / 17 / 21 runtimes from system PATH, `JAVA_HOME`, or other installed launchers (Official, ModrinthApp, Prism, MultiMC, CurseForge, ATLauncher, GDLauncher, Lunar) and downloads Adoptium Temurin automatically if needed.
  * Reuses cached version JSONs, libraries, client JARs, and assets from existing local launchers to avoid redundant downloads.

### Server Hosting & Opt-In Networking
* **8 Server Loaders:** `vanilla`, `fabric`, `forge`, `neoforge`, `spigot` (official BuildTools), `paper` (Fill v3 + v2 fallback), `arclight` (Fabric/NeoForge/Forge hybrid), and `custom` (`.jar`, `@args.txt`, `.sh`/`.bat`, or folder).
* **Opt-In Port Forwarding (`--port-forward`):** Pure-stdlib UPnP IGD and NAT-PMP router mapping with automatic cleanup on exit.
* **Opt-In Port Tunneling (`--tunnel`):** Built-in support for `playit`, `bore`, `ngrok`, `cloudflared`, `ssh`, and `custom` commands (auto-downloads `bore` and `playit` binaries on demand).
* **Interactive EULA & Port Management:** Prompts or writes `eula=true` (`--accept-eula`) and reads/configures `server-port` in `server.properties`.

### Multi-Source Content Search, Installer & Modpacks
* **Content Types:** Mods, server plugins, resourcepacks, shaderpacks, datapacks (with world targeting), modpacks, and data+resourcepack combos (dual packs, nested zips, or multi-folder bundles).
* **Supported Sources:** Modrinth, CurseForge (official API with key, keyless proxy, or CFWidget + ForgeCDN), Hangar (PaperMC), Spiget (SpigotMC), GitHub Releases, direct URLs, and local files.
* **5 Modpack Formats:** Modrinth (`.mrpack`), CurseForge (`.zip`), Prism / MultiMC (`.zip`), ATLauncher (`.zip`), and Technic (`.zip`)—automatically extracting Minecraft version and loader metadata.
* **Dependency Resolution & Caching:** Resolves required dependencies, tracks installed files per instance (`.installed_content.json`) for clean uninstalls, and caches downloads globally in `~/.mcmodscache`.

### Multiple Frontends in One File
* **Desktop GUI (`gui`):** Modrinth-inspired dark `pygame` interface with resizable split panels, `Ctrl+K` Command Palette, Vim/TUI keyboard shortcuts (`1-5`, `j`/`k`, `/`, `i`, `` ` ``, `?`), live `mc>` server console, toggleable real project/profile icons, EULA popup, and Stop / Force Kill controls. Automatically falls back to Python's built-in `tkinter` if `pygame` is not installed.
* **Browser WebUI (`webui` / `web`):** Zero-dependency embedded HTTP server (`127.0.0.1:8765` by default) mirroring the dark workspace, resizable panes, live server console, and optional `--token` protection for LAN (`--host 0.0.0.0`) access.
* **Full-Screen TUI (`tui`):** Flicker-free 5-tab terminal UI using `blessed` if installed or a built-in pure-stdlib ANSI backend (Windows PowerShell/CMD, macOS, Linux).
* **CLI, Wizard & Shell:** Structured subcommands (`play`, `server`, `install`, `search`, `info`, `list`, `remove`, `modpack`, `profile`, `auth`, `versions`, `cache`, `doctor`), an interactive step-by-step wizard (default with no args), an interactive `mc>` REPL (`shell`), and backwards-compatible flat flags.

---

## Requirements

* **Python 3.8+** (Windows, macOS, or Linux)
* **Required third-party packages:** None (100% Python standard library)
* **Optional packages:**
  * `pygame` — Enables the primary dark-mode Desktop GUI (`pip install pygame`)
  * `blessed` — Optional terminal input/sizing backend for `tui` (`pip install blessed`)
  * `Pillow` — Optional WebP/JPEG decoding for real icons in `tkinter` / `pygame` (`pip install pillow`)
* **Git** — Only required if building Spigot servers via BuildTools (Paper, Fabric, Forge, NeoForge, Vanilla, and Arclight do not require Git).

---

## Quick Start

```bash
# 1. Run the interactive setup wizard (no arguments)
python launcher.py

# 2. Check your environment (Java, Git, caches, GUI/TUI backends)
python launcher.py doctor

# 3. Launch a graphical interface
python launcher.py gui              # pygame (auto-falls back to tkinter)
python launcher.py gui --no-pygame  # force built-in tkinter GUI
python launcher.py webui            # browser WebUI at http://127.0.0.1:8765
python launcher.py tui              # full-screen terminal UI
```

---

## CLI Usage Examples

### Saved Profiles & Launching
```bash
# Create saved client and server profiles
python launcher.py profile create survival -l fabric -v 1.21.4 -d ./instances/survival
python launcher.py profile create smp --server -l paper -v 1.21.4 -d ./servers/smp

# Launch saved profiles
python launcher.py play survival
python launcher.py server smp --accept-eula

# One-off client launch (offline mode)
python launcher.py play -l neoforge -v 1.21.4 -p ./instances/test --offline TestPlayer

# One-off server launch with opt-in UPnP port forwarding or bore tunnel
python launcher.py server -l paper -v 1.21.4 -d ./servers/smp --accept-eula --port-forward
python launcher.py server -l fabric -v 1.21.4 -d ./servers/modded --accept-eula --tunnel bore
```

### Searching, Inspecting & Installing Content
```bash
# Interactive multi-source search
python launcher.py search sodium -t mod -l fabric -v 1.21.4 --sort downloads

# Non-interactive search across plugin repositories
python launcher.py search economy --server -t plugin -s modrinth,hangar,spiget --no-prompt

# Inspect project details & recent versions
python launcher.py info modrinth:sodium
python launcher.py info hangar:ViaVersion

# Install mods, plugins, datapacks, or GitHub releases
python launcher.py install modrinth:sodium modrinth:lithium --instance survival
python launcher.py install hangar:ViaVersion spiget:9089 --instance smp
python launcher.py install github:IrisShaders/Iris --instance survival

# Manage installed content
python launcher.py list --instance survival
python launcher.py remove sodium --instance survival
```

### Modpacks, Auth & Maintenance
```bash
# Inspect or install any supported modpack (.mrpack / .zip / URL)
python launcher.py modpack inspect ./my-pack.mrpack
python launcher.py modpack install ./my-pack.mrpack -d ./instances/my-pack

# Manage Microsoft auth, loader versions, and caches
python launcher.py auth status
python launcher.py versions paper 1.21.4
python launcher.py cache info
python launcher.py cache clear mods
```

### Browser WebUI on LAN
```bash
# Bind to all interfaces with token authentication
python launcher.py webui --host 0.0.0.0 --port 8765 --token my-secret-token
```

Run `python launcher.py --help` for all subcommands, or `python launcher.py --legacy-help` for the backwards-compatible flat-flag interface.

---

## Configuration & Storage

| Path / Env Var | Purpose |
| :--- | :--- |
| `~/.minecraft` (override with `--meta`) | Shared Minecraft metadata, Java runtimes, auth cache (`auth_cache.json`), icon cache, and saved profiles (`launcher_profiles_cli.json`). |
| `~/.mcmodscache` (override with `MC_MODS_CACHE` or `--mods-cache`) | Global content/mod download cache shared across instances. |
| `CF_API_KEY` (or `--cf-api-key`) | Optional official CurseForge API key (keyless fallback is used automatically when unset). |
| `MC_CLIENT_ID` (or `--client-id`) | Optional custom Azure AD Client ID for Microsoft OAuth. |

---

## Notes

* **Minecraft EULA:** Running a Minecraft server requires agreeing to the [Minecraft EULA](https://aka.ms/MinecraftEULA).
* **Mojang / Microsoft:** This project is an independent open-source tool and is not affiliated with Mojang AB or Microsoft.
* **WebUI Security:** `webui` binds to `127.0.0.1` (localhost) by default. Always pass `--token <secret>` if you expose it to your local network with `--host 0.0.0.0`.