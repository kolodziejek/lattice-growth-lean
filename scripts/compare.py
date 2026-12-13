#!/usr/bin/env python3
"""Compare the eight statements with their proofs using the pinned Linux toolchain."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def main():
    root = Path(__file__).resolve().parents[1]
    if sys.platform != "linux" or not shutil.which("bwrap"):
        sys.exit("Run this check on Linux with Bubblewrap and user namespaces enabled.")
    tools = Path(subprocess.check_output(
        ["lean", "--print-prefix"], cwd=root, text=True
    ).strip()) / "bin"
    cfg = json.loads((root / "comparator.json").read_text(encoding="utf-8"))
    if set(cfg) != {"challenge_module", "solution_module", "theorem_names",
                    "definition_names", "permitted_axioms"}:
        sys.exit("Unexpected Comparator configuration keys.")
    if set(cfg["permitted_axioms"]) != {"propext", "Classical.choice", "Quot.sound"}:
        sys.exit("The allowed axiom list has changed.")
    if cfg["definition_names"]:
        sys.exit("All definitions must be specified in Challenge.")
    for name in ("lake", "leanexport", "leanchecker", "nanoda_bin", "con-ron"):
        if not (tools / name).is_file():
            sys.exit(f"Missing toolchain binary {tools / name}")
    cfg["external_kernels"] = {
        "nanoda": [str(tools / "nanoda_bin")],
        "con-ron": [str(tools / "con-ron")],
    }
    with tempfile.TemporaryDirectory(prefix="lattice-growth-") as directory:
        path = Path(directory) / "local.json"
        path.write_text(json.dumps(cfg), encoding="utf-8")
        subprocess.run([tools / "lake", "comparator", "--config", path], cwd=root, check=True)


if __name__ == "__main__":
    main()
