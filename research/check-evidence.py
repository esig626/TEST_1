"""Check the published index against the archive and Git history. No Lean jobs."""
import gzip
import hashlib
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LOGS = ROOT / "research/logs"
BASE = "0110369fe1b93810fab1290862ad7383290cf5b4327971776c61b0d8869afd8a"
PROTECTED = ["FROZEN.sha256", "Statement.lean", "lean-toolchain", "lakefile.toml",
             "lake-manifest.json", "scripts"]
LEAN = ("Lean (version 4.37.0-rc1, aarch64-unknown-linux-gnu, commit "
        "0b77e12952ad39077d80d8bd6b66d601f225c321, Release)")


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def require(test, detail):
    if not test:
        raise SystemExit(f"Evidence check failed for {detail}")


def compare_sources(before, after, module):
    """Compare the local import closure when the two validation commits differ."""
    changed = set(git("diff", "--name-only", before, after, "--",
                      "Statement.lean", "Statement").splitlines())
    seen, todo = set(), [module]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        path = name.replace(".", "/") + ".lean"
        require(path not in changed, f"{path} between {before} and {after}")
        code = git("show", f"{before}:{path}")
        todo.extend(re.findall(r"^(?:public )?import (Statement(?:\.[\w.]+)?)\b", code, re.M))
    print(f"  Identical local imports for {module} including the root, {len(seen)} files")


def check_log(link, repeat, args, count):
    match = re.fullmatch(r"\[([a-f0-9]+)\]\(logs/([a-z0-9-]+\.log)\)"
                         r"(?: \[full\]\(logs/([a-z0-9-]+\.log\.gz)\))?", link)
    require(match, link)
    rev, filename, archive = match.groups()
    require(filename.startswith("clean-") == repeat and filename.endswith(f"-{rev}.log"), link)
    data = (LOGS / filename).read_bytes()
    if archive:
        require(archive == filename + ".gz", link)
        full = gzip.decompress((LOGS / archive).read_bytes())
        require(hashlib.sha256(full).hexdigest().encode() in data.splitlines(), archive)
        data = full
    lines = data.decode().splitlines()
    commit = git("rev-parse", "--verify", rev + "^{commit}")
    require(not git("diff", "--name-only", BASE, commit, "--", *PROTECTED), rev)
    require(lines[0] == "$ bash scripts/verify.sh " + args and lines[6] == commit, filename)
    require(LEAN in lines and (not repeat or lines[7] == LEAN), filename)
    for name in PROTECTED[:-1]:
        require(lines.count(name + ": OK") >= 2, f"{filename} frozen check for {name}")
    if args == "statement":
        module, theorem = "Statement", "MinimaxTesting.MixtureTheorem"
        final = "Checked the statement and dependencies only."
    else:
        mode, module, theorem = args.split()
        final = f"Replayed {theorem}" + (" at the exact frozen type" if mode == "f1" else "")
        final += " in both kernels."
    evidence = [f"{theorem} in {module} depends on [propext, Classical.choice, Quot.sound]",
                "Lean default kernel accepts the solution", f"checked {count} declarations"]
    require(all(line in lines for line in evidence), filename)
    i, j, k = map(lines.index, evidence)
    require(i < j < k and lines[-2].startswith(final) and lines[-1] == "exit=0", filename)
    return rev, module, filename


def main():
    require(not git("diff", "--name-only", BASE, "--", *PROTECTED), "frozen working files")
    published, pending = set(), []
    for row in (ROOT / "research/VERIFICATION.md").read_text().splitlines():
        if not row.startswith("| ") or " | `" not in row or row.startswith("| Scope "):
            continue
        scope, args, first, second, count = map(str.strip, row.strip("|").split("|"))
        args = args.strip("`")
        previous = None
        for repeat, link in enumerate([first, second]):
            if args == "statement" and repeat and link == "Covered by F1":
                continue
            if link.startswith("Pending"):
                pending.append((scope, "repeat" if repeat else "first"))
                continue
            rev, module, filename = check_log(link, repeat, args, int(count.replace(",", "")))
            require(filename not in published, filename)
            published.add(filename)
            if previous and previous != rev:
                compare_sources(previous, rev, module)
            previous = rev
    archived = {p.name for p in LOGS.glob("*.log") if p.name != "streaming-89c35fb-exit137.log"}
    require(published and archived == published, f"unindexed or missing logs {archived ^ published}")
    print(f"Checked {len(published)} archived outputs and the corresponding frozen sources.")
    require(not pending, f"pending checks {pending}")


if __name__ == "__main__":
    main()
