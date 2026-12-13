#!/usr/bin/env python3
"""Export a new, source-only directory from HEAD. No remote or Git metadata is copied."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
FILES = {
    ".gitignore", "LICENSE", "README.md", "formalization.yaml", "comparator.json",
    "lean-toolchain", "lakefile.toml", "lake-manifest.json", "LatticeGrowth.lean",
    "Challenge.lean", "Solution.lean", "scripts/Audit.lean", "scripts/check-lean.sh",
    "scripts/compare.py", "docs/foundations.md", "docs/results.md",
    "docs/work-packages.md", "docs/verification.md",
}


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def main():
    if len(sys.argv) != 2:
        sys.exit("Usage: python3 scripts/export-source.py NEW_DIRECTORY")
    target = Path(sys.argv[1]).resolve()
    if ROOT == target or ROOT in target.parents:
        sys.exit("Choose a new directory outside the development checkout.")
    head = git("rev-parse", "HEAD").decode().strip()
    selected = {}
    for entry in git("ls-tree", "-r", "-z", head).split(b"\0"):
        if not entry:
            continue
        attributes, name = entry.decode().split("\t", 1)
        if name not in FILES and not (name.startswith("LatticeGrowth/") and name.endswith(".lean")):
            continue
        mode, kind, oid = attributes.split()
        if mode not in {"100644", "100755"} or kind != "blob":
            sys.exit(f"Expected a regular source file at {name}")
        selected[name] = (mode, oid)
    missing = FILES - selected.keys()
    if missing:
        sys.exit(f"Missing files at {head}: {sorted(missing)}")
    target.mkdir()
    for name, (mode, oid) in selected.items():
        path = target / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(git("cat-file", "blob", oid))
        path.chmod(0o755 if mode == "100755" else 0o644)
    print(f"Exported {len(selected)} tracked files from {head} to {target}")


if __name__ == "__main__":
    main()
