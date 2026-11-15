#!/usr/bin/env python3
"""Check the research proof and replay the stored greedy-link experiments.

Requires stock Coq 8.18, Python 3 and Cargo on PATH. Generated Coq files live
in a temporary directory; no cloud-specific activation or retained outputs
are needed. Build the main library with `make coq` before checking the proof.
"""

import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent.parent
NOTES = ROOT / "research_notes" / "Amortized greedy links"


def run(command, cwd=ROOT, combined=False):
    result = subprocess.run(command, cwd=cwd, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT if combined else None)
    if result.returncode:
        sys.stdout.buffer.write(result.stdout)
        result.check_returncode()
    return result.stdout


def check_coq():
    with tempfile.TemporaryDirectory(prefix="chain-budget-") as directory:
        scratch = Path(directory)
        source = scratch / "TieWitness.v"
        shutil.copyfile(NOTES / "TieWitness.v", source)
        loadpath = ["-Q", str(ROOT / "coq"), "Sunflower",
                    "-Q", str(scratch), "ChainResearch"]
        audit = run(["coqc", *loadpath, str(source)], cwd=scratch, combined=True).decode()
        print(audit, end="")
        # TieWitness.v prints assumptions for sunflower-freeness, the two
        # chain certificates, and unequal costs. Missing results must fail.
        if audit.count("Closed under the global context") != 4 or "Axioms:" in audit:
            raise RuntimeError("expected four closed research-proof assumption checks")
        census = run(["coqchk", *loadpath, "-o", "-silent", "-norec",
                      "ChainResearch.TieWitness"], cwd=scratch, combined=True).decode()
        print(census, end="")
        if any(line.startswith(("    ChainResearch.", "    Sunflower."))
               for line in census.splitlines()):
            raise RuntimeError("research kernel census contains a project axiom")
        for marker in ("relying on type-in-type: <none>",
                       "relying on unsafe (co)fixpoints: <none>",
                       "positivity is assumed: <none>"):
            if marker not in census:
                raise RuntimeError(f"research kernel census missing: {marker}")
    print("TieWitness: compiled, four closed audits, independent module check passed")


def check_experiments():
    experiments = [
        ([sys.executable, "tools/chain_budget.py", "--depth", "5", "--self-test", "--graphs"],
         ROOT, "results.jsonl"),
        (["cargo", "run", "--release", "--example", "chain_budget_search"],
         ROOT / "rust", "search_results.jsonl"),
    ]
    for command, cwd, name in experiments:
        actual = run(command, cwd=cwd)
        expected = (NOTES / name).read_bytes()
        if actual != expected:
            raise RuntimeError(f"experiment output differs from {NOTES / name}")
        print(f"{name}: experiment completed and output matches byte for byte")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--coq-only", action="store_true")
    group.add_argument("--experiments-only", action="store_true")
    args = parser.parse_args()
    if not args.experiments_only:
        check_coq()
    if not args.coq_only:
        check_experiments()


if __name__ == "__main__":
    main()
