"""Discover and verify independent Lean projects in the research monorepo."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
RESEARCH = ROOT / "research"
LAKE_CONFIGS = ("lakefile.toml", "lakefile.lean")
AUDIT = "scripts/AuditAxioms.lean"
SOURCE_TOKEN = re.compile(r'''/-|--[^\n]*|"(?:\\.|[^"\\])*"|«[^»]*»|[\w']+''', re.DOTALL)
COMMENT_DELIMITER = re.compile(r"/-|-/")
FORBIDDEN = {"sorry", "admit", "sorryAx", "axiom"}


def check_source(path):
    """Catch explicit holes even in examples and unused tactic alternatives."""
    source = path.read_text(encoding="utf-8-sig")
    depth = pos = 0
    while True:
        match = (COMMENT_DELIMITER if depth else SOURCE_TOKEN).search(source, pos)
        if match is None:
            break
        token = match.group()
        pos = match.end()
        if token == "/-":
            depth += 1
        elif depth:
            depth -= 1
        elif token in FORBIDDEN:
            line = source.count("\n", 0, match.start()) + 1
            raise SystemExit(f"{path}:{line}: {token}")
    if depth:
        raise SystemExit(f"{path}: unterminated block comment")


def find_elan():
    executable = shutil.which("elan")
    if executable:
        return executable
    home = Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan")
    executable = home / "bin" / ("elan.exe" if os.name == "nt" else "elan")
    if executable.is_file():
        return str(executable)
    raise SystemExit("Elan was not found. On Windows, run: "
                     "winget install --id Lean.Elan --exact --source winget")


def project_config(project):
    if sum((project / name).is_file() for name in LAKE_CONFIGS) != 1:
        raise SystemExit(f"{project.name}: expected exactly one Lake configuration")
    for name in ("lean-toolchain", AUDIT):
        if not (project / name).is_file():
            raise SystemExit(f"{project.name}: missing {name}")
    settings = project / "verification.json"
    config = json.loads(settings.read_text(encoding="utf-8")) if settings.is_file() else {}
    if "mathlib" in config:
        mathlib = config["mathlib"]
        if not re.fullmatch(r"[0-9a-f]{40}", mathlib["rev"]):
            raise SystemExit(f"{project.name}: Mathlib needs a full Git revision")
        if not mathlib["cache_sources"] or not all(
            (project / name).is_file() and Path(name).suffix == ".lean"
            for name in mathlib["cache_sources"]
        ):
            raise SystemExit(f"{project.name}: list existing Lean entry files for Mathlib cache")
    return config


def discover_projects():
    markers = (*LAKE_CONFIGS, "lean-toolchain", "verification.json")
    return [
        project for project in sorted(RESEARCH.iterdir())
        if project.is_dir() and any((project / name).is_file() for name in markers)
    ]


def matrix(projects):
    entries = []
    for project in projects:
        config = project_config(project)
        entries.append({
            "project": project.relative_to(ROOT).as_posix(),
            "name": project.name,
            "mathlib": config.get("mathlib", {}).get("rev", ""),
        })
    return {"include": entries}


def scan_sources(project):
    paths = subprocess.check_output(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", "*.lean"],
        cwd=project,
    ).split(b"\0")
    for path in sorted(set(paths) - {b""}):
        check_source(project / path.decode("utf-8"))
    print("Source scan passed for explicit sorry, admit, sorryAx and axiom tokens.", flush=True)


def verify(project, stage):
    print(f"== {project.name} / {stage} ==", flush=True)
    config = project_config(project)
    if stage in ("all", "prepare", "source"):
        scan_sources(project)
    if stage == "source":
        return

    toolchain_file = project / "lean-toolchain"
    toolchain = toolchain_file.read_text(encoding="utf-8").strip()
    elan = find_elan()
    env = dict(os.environ, ELAN_TOOLCHAIN=toolchain, MATHLIB_NO_CACHE_ON_UPDATE="1")
    env["PATH"] = str(Path(elan).parent) + os.pathsep + env["PATH"]

    def run(*args):
        subprocess.run(args, cwd=project, env=env, check=True)

    def lake(*args):
        run(elan, "run", toolchain, "lake", *args)

    if stage in ("all", "prepare"):
        run(elan, "--version")
        run(elan, "run", "--install", toolchain, "lean", "--version")
        lake("--version")
        if (project / "lake-manifest.json").is_file():
            lake("env", "lean", "--version")  # Materialize the locked dependencies.
        else:
            lake("--keep-toolchain", "update")

        if "mathlib" in config:
            mathlib = config["mathlib"]
            checkout = project / ".lake" / "packages" / "mathlib"
            rev = subprocess.check_output(
                ["git", "-C", checkout, "rev-parse", "HEAD"], text=True
            ).strip()
            if rev != mathlib["rev"]:
                raise SystemExit(f"Expected Mathlib {mathlib['rev']}, found {rev}")
            print(f"Mathlib {rev}", flush=True)
            lake("exe", "cache", "get", *mathlib["cache_sources"])
    if stage in ("all", "build"):
        lake("--wfail", "build")
    if stage in ("all", "audit"):
        lake("env", "lean", AUDIT)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, help="verify one project directory")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--matrix", action="store_true", help="print the GitHub Actions matrix")
    modes.add_argument("--stage", choices=("prepare", "build", "audit"),
                       help="run one stage, assuming earlier stages have succeeded")
    modes.add_argument("--source-only", action="store_true",
                        help="scan source tokens without installing dependencies or running Lean")
    args = parser.parse_args()
    projects = [args.project.resolve()] if args.project is not None else discover_projects()
    if not projects:
        parser.error("no Lean projects found under research/")
    if args.matrix:
        print(json.dumps(matrix(projects)))
        sys.exit(0)
    try:
        for project in projects:
            verify(project, "source" if args.source_only else args.stage or "all")
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
