"""Independent structural coverage check for the frozen Theorem 4 disproof.

Run from the proof checkout with arguments EXPORT SHA256 [SUPPORT_JSONL].
Use the SHA256 from the official disproof log. This does not check proofs.
Lean's kernel and Lean4Lean check the same export separately.
"""
import argparse
import hashlib
import json
import re
from array import array
from pathlib import Path


PROOF = ("MinimaxTesting", "Theorem4", "impossible")
TARGET = PROOF[:-1] + ("Target",)
AXIOMS = {("propext",), ("Quot", "sound"), ("Classical", "choice")}


def require(test, error):
    if not test:
        raise ValueError(error)


def source_names():
    """Read the explicit theorem headers in this revision's simple source style."""
    names = {}
    for path in sorted(Path("Statement/Theorem4").glob("*.lean")):
        # Finite has its own independent replay and is not imported by Result.
        if path.stem == "Finite":
            continue
        module = path.with_suffix("").parts
        stack = []
        for line in path.read_text().splitlines():
            if line.startswith("namespace "):
                stack.append(tuple(line.split()[1].split(".")))
            elif line in ("section", "noncomputable section"):
                stack.append(())
            elif line == "end" or line.startswith("end "):
                require(".".join(stack.pop()) == line[3:].strip(), path)
            elif m := re.match(r"^(private )?(?:theorem|lemma) (\w+)\b", line):
                prefix = ("_private", *module, 0) if m[1] else ()
                key = prefix + sum(stack, ()) + (m[2],)
                require(key not in names, key)
                names[key] = ".".join(module)
        require(not stack, path)
    require(PROOF in names, "Run in the source checkout")
    return names


def read_support(path, public):
    types = {}
    for line in path.read_text().splitlines():
        row = json.loads(line)
        key = tuple(row["theorem"].split("."))
        require(key not in types and public[key] == row["module"], key)
        require(row["type"].strip() and set(row["axioms"]) <= {".".join(a) for a in AXIOMS}, key)
        if key == PROOF:
            require(row["type"] == "Not MinimaxTesting.Theorem4.Target", key)
        types[key] = tuple(row["universes"])
    require(types.keys() == public.keys(), "Support list differs from source")
    return types


def check(export, digest, support=None):
    names = source_names()
    public = {key: mod for key, mod in names.items() if key[0] != "_private"}
    roster = Path(__file__).with_name("origins.txt").read_text().splitlines()
    require(sorted(roster) == sorted(mod + " " + ".".join(k) for k, mod in public.items()),
            "Roster differs from public source declarations")
    types = read_support(support, public) if support else {}

    # Keep only name prefixes relevant to this cross-check. A numeric component
    # and a string component are distinct, even if they print identically.
    wanted = names.keys() | AXIOMS | {TARGET, ("Not",), ("u",)}
    wanted.update((u,) for universes in types.values() for u in universes)
    prefixes = {k[:i] for k in wanted for i in range(1, len(k) + 1)}
    paths = {0: ()}
    name_count = 0
    levels, not_ids, target_ids, verdict_types = {}, set(), {}, {}
    seen, axioms = set(), set()

    # A bit marks an actual reference to one of our source theorems. Store
    # compact indices into a small table of distinct dependency sets.
    bit = {name: 1 << i for i, name in enumerate(names)}
    constants, masks, intern = {}, [0], {0: 0}
    refs = array("I")
    hash_state = hashlib.sha256()
    input_fields = {"app": ("fn", "arg"), "lam": ("type", "body"),
                    "forallE": ("type", "body"), "letE": ("type", "value", "body"),
                    "proj": ("struct",)}
    atoms = {"bvar", "sort", "natVal", "strVal"}

    with export.open("rb") as stream:
        for line, data in enumerate(stream, 1):
            hash_state.update(data)
            obj = json.loads(data)
            if "ie" in obj:
                i = obj.pop("ie")
                require(i == len(refs), line)
                ((op, arg),) = obj.items()
                deps = 0
                if op == "const":
                    ident = arg["name"]
                    deps = constants.get(ident, 0)
                    if paths.get(ident) == ("Not",) and not arg["us"]:
                        not_ids.add(i)
                    if paths.get(ident) == TARGET and len(arg["us"]) == 1:
                        target_ids[i] = levels.get(arg["us"][0])
                elif op in input_fields:
                    for field in input_fields[op]:
                        j = arg[field]
                        if type(j) is not int or not 0 <= j < i:
                            raise ValueError(f"Invalid expression at line {line}")
                        deps |= masks[refs[j]]
                    if op == "app" and arg["fn"] in not_ids and arg["arg"] in target_ids:
                        verdict_types[i] = target_ids[arg["arg"]]
                elif op not in atoms:
                    raise ValueError(op)
                if deps not in intern:
                    intern[deps] = len(masks)
                    masks.append(deps)
                refs.append(intern[deps])
            elif "in" in obj:
                name_count += 1
                require(obj["in"] == name_count, line)
                part = obj["str"] if "str" in obj else obj["num"]
                if part["pre"] in paths:
                    key = paths[part["pre"]] + (part.get("str", part.get("i")),)
                    if key in prefixes:
                        paths[name_count] = key
            elif "il" in obj:
                if "param" in obj:
                    levels[obj["il"]] = obj["param"]
            elif "meta" in obj:
                require(line == 1 and obj["meta"]["format"]["version"] == "3.1.0", line)
                require(obj["meta"]["lean"]["githash"] == "0b77e12952ad39077d80d8bd6b66d601f225c321", line)
            elif "inductive" in obj:
                continue  # No theorem declarations in these blocks.
            else:
                ((kind, decl),) = obj.items()
                ident = decl["name"]
                key = paths.get(ident)
                if kind == "axiom":
                    require(key in AXIOMS and key not in axioms, line)
                    axioms.add(key)
                if kind not in ("def", "thm", "opaque"):
                    require(kind in ("axiom", "quot") and key not in names, line)
                    continue
                ty, val = decl["type"], decl["value"]
                require(all(type(j) is int and 0 <= j < len(refs) for j in (ty, val)), line)
                deps = masks[refs[ty]] | masks[refs[val]]
                if key in names:
                    require(kind == "thm" and key not in seen and ident in decl["all"], key)
                    seen.add(key)
                    if key in types:
                        require(tuple(paths[j][0] for j in decl["levelParams"]) == types[key], key)
                    if key == PROOF:
                        (u,) = decl["levelParams"]
                        require(verdict_types.get(ty) == u and paths[u] == ("u",), line)
                        proof_mask = masks[refs[val]]
                        require(proof_mask == (sum(bit.values()) ^ bit[key]),
                                [k for k in names if k != key and not proof_mask & bit[k]])
                    deps |= bit[key]
                if deps:
                    constants[ident] = deps

    require(set(names) == seen, names.keys() - seen)
    require(axioms == AXIOMS, "Unexpected axiom roster")
    require(hash_state.hexdigest() == digest, "Wrong export digest")
    print("Export SHA256", digest)
    print("NDJSON lines", line, "expressions", len(refs), "names", name_count)
    print("Source theorems present and reachable from impossible, counting the root")
    print("Public", len(public), "private", len(seen) - len(public))
    print("Support records compared", len(types))
    print("Verdict shape Not (MinimaxTesting.Theorem4.Target.{u})")
    print("Exported axioms", sorted(".".join(k) for k in axioms))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("digest")
    parser.add_argument("support", type=Path, nargs="?")
    check(**vars(parser.parse_args()))
