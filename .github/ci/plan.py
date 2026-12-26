"""Check every entry and select the Lean projects affected by this event."""
import json
import os
import subprocess
from pathlib import Path

from catalogue import check
from verify import ROOT, TARGETS


def selected(paths):
    if paths is None:
        return sorted(TARGETS)
    jobs = set()
    for path in paths:
        parts = path.split("/")
        if parts[0] in ("lean", "results") and len(parts) >= 3:
            slug = parts[1]
            if parts[0] == "results" and parts[2:] == ["README.md"]:
                continue
            if slug not in TARGETS:
                return sorted(TARGETS)
            jobs.add(slug)
        elif path not in ("README.md", "CONTENTS.md") and parts[0] not in ("docs", "templates"):
            return sorted(TARGETS)
    return sorted(jobs)


def changes():
    base = os.getenv("BASE_SHA")
    if os.getenv("GITHUB_EVENT_NAME") not in {"pull_request", "push"} or not base or base == "0" * 40:
        return None
    diff = subprocess.run(["git", "diff", "-z", "--no-renames", "--name-only", base, "HEAD", "--"],
                          cwd=ROOT, stdout=subprocess.PIPE)
    if diff.returncode:
        # A force-updated or missing base must never skip proofs.
        return None
    return diff.stdout.decode().rstrip("\0").split("\0") if diff.stdout else []


def catalogue():
    errors = check(ROOT)
    dirs = {p.name for p in (ROOT / "lean").iterdir() if p.is_dir()}
    if dirs != set(TARGETS):
        errors.append(f"Reconcile proof targets for {sorted(dirs ^ set(TARGETS))}")
    for slug in sorted(dirs):
        paper = ROOT / "results" / slug / "paper"
        for pdf in paper.glob("*.pdf"):
            data = pdf.read_bytes()
            if not data.startswith(b"%PDF-") or b"%%EOF" not in data[-1024:]:
                errors.append(f"Invalid PDF envelope: {slug}")
        links = paper / "literature-links.jsonl"
        if links.exists():
            records = [json.loads(line) for line in links.read_text(encoding="utf-8-sig").splitlines()]
            if not records or any(not row["subject"] or not row["object"] for row in records):
                errors.append(f"Incomplete correspondence map: {slug}")
    if errors:
        raise SystemExit("\n".join(errors))


if __name__ == "__main__":
    catalogue()
    jobs = selected(changes())
    print("Selected proofs:", jobs)
    if "GITHUB_OUTPUT" in os.environ:
        with Path(os.environ["GITHUB_OUTPUT"]).open("a") as out:
            print("projects=" + json.dumps(jobs), file=out)
        with Path(os.environ["GITHUB_STEP_SUMMARY"]).open("a") as summary:
            print(f"Checked the catalogue for all {len(TARGETS)} entries.", file=summary)
            print(f"\nLean projects selected: {len(jobs)} of {len(TARGETS)}.\n", file=summary)
            for slug in jobs:
                print(f"- {slug}", file=summary)
