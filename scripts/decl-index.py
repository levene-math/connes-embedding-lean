#!/usr/bin/env python3
"""Index the declarations cited in blueprint/src/content by their source line in this repository.

Writes website/find/decls.json, a map from each cited Lean name to a path and line, which
website/find/index.html uses to send a click on a declaration in the blueprint to its source.
Run from the repository root after changing the `\\lean{}` lists or the Lean files.
"""
import glob
import json
import re

names = set()
for p in glob.glob("blueprint/src/content/*.tex"):
    for m in re.finditer(r"\\lean(?:decl)?\{([^}]*)\}", open(p).read().replace("\n", " ")):
        names |= {x.strip() for x in m.group(1).split(",") if x.strip()}

KW = r"(?:theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|axiom)"
files = sorted(glob.glob("NonmatricialTrace/**/*.lean", recursive=True) + glob.glob("UnivCStar/**/*.lean", recursive=True))
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|public|nonrec)\s+)*" + KW + r"\s+([\w.']+)")
NS = re.compile(r"^\s*namespace\s+([\w.]+)")
SEC = re.compile(r"^\s*(?:(?:public|noncomputable)\s+)*section\b")
END = re.compile(r"^\s*end\b")

# Full name of every declaration, from the namespace stack, mapped to its first location.
located = {}
for f in files:
    stack = []
    for i, l in enumerate(open(f).read().split("\n")):
        if m := NS.match(l):
            stack.append(m.group(1).split("."))
        elif SEC.match(l):
            stack.append([])
        elif END.match(l):
            if stack:
                stack.pop()
        elif m := DECL.match(l):
            n = m.group(1)
            full = n[len("_root_."):] if n.startswith("_root_.") else ".".join([c for ns in stack for c in ns] + [n])
            located.setdefault(full, (f, i + 1))

index = {}
for name in sorted(names):
    if name.startswith(("MIPRE.", "HaltingGameValue.")):
        continue
    if name in located:
        f, line = located[name]
        index[name] = {"path": f, "line": line}
json.dump(index, open("website/find/decls.json", "w"), indent=1, sort_keys=True)
print(f"{len(index)} of {len(names)} names located in this repository")
