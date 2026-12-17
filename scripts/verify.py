"""Build the library, audit the compiled declarations and check the example."""

import argparse
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def lake(*args: str) -> None:
    subprocess.run(["lake", *args], cwd=ROOT, check=True)


def imports(source: Path, prefix: str) -> set[str]:
    return {
        line.removeprefix("public import ").strip()
        for line in source.read_text(encoding="utf-8").splitlines()
        if line.startswith("public import " + prefix)
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true",
                        help="fetch the mathlib cache for the library's imports first")
    args = parser.parse_args()
    sources = sorted((ROOT / "BPS").rglob("*.lean"))
    modules = {".".join(p.relative_to(ROOT).with_suffix("").parts) for p in sources}
    exported = imports(ROOT / "BPS.lean", "BPS.")
    if not modules or modules != exported:
        raise SystemExit(f"Check the public imports in BPS.lean: {sorted(modules ^ exported)}")

    if args.cache:
        deps = {name for p in sources for name in imports(p, "Mathlib.")}
        if not deps:
            raise SystemExit("No mathlib imports found")
        lake("exe", "cache", "get", *sorted(deps))
    lake("build")
    for path in ("scripts/Audit.lean", "examples/Acceptance.lean"):
        lake("env", "lean", "-DwarningAsError=true", path)
    print(f"Verified the library ({len(modules)} modules), axiom audit and example.")


if __name__ == "__main__":
    main()
