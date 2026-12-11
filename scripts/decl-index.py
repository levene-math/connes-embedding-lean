#!/usr/bin/env python3
"""Index the declarations cited in blueprint/src/content by their source line in this repository.

Writes website/find/decls.json, a map from each cited Lean name to a path and line (and, for MIPRE, the pinned commit), which
website/find/index.html uses to send a click on a declaration in the blueprint to its source.
Run from the repository root after changing the `\\lean{}` lists or the Lean files.
"""
import glob
import json
import os
import re
import subprocess
import tempfile

names = set()
for p in glob.glob("blueprint/src/content/*.tex"):
    for m in re.finditer(r"\\lean(?:decl)?\{([^}]*)\}", open(p).read().replace("\n", " ")):
        names |= {x.strip() for x in m.group(1).split(",") if x.strip()}

KW = r"(?:theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|axiom)"
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|public|nonrec)\s+)*" + KW + r"\s+([\w.']+)")
NS = re.compile(r"^\s*namespace\s+([\w.]+)")
SEC = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:public|noncomputable)\s+)*section\b")
END = re.compile(r"^\s*end\b")


def locate(files, root):
    """Full name of every declaration, from the namespace stack, mapped to its first (path, line)."""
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
                located.setdefault(full, (os.path.relpath(f, root), i + 1))
    return located


own = locate(sorted(glob.glob("NonmatricialTrace/**/*.lean", recursive=True) + glob.glob("UnivCStar/**/*.lean", recursive=True)), ".")

# The pinned MIPRE sources, from the fetched dependency or else cloned at the pinned commit.
# Entries carry that commit, so that links stay on the code that this repository builds against.
manifest = json.load(open("lake-manifest.json"))["packages"]
pkg = [p for p in manifest if p["name"] == "MIPRE"][0]
mipre_rev = pkg["rev"]
mipre_dir = os.environ.get("MIPRE_DIR", ".lake/packages/MIPRE")
if not os.path.isdir(mipre_dir):
    mipre_dir = tempfile.mkdtemp()
    subprocess.run(["git", "clone", "--quiet", pkg["url"], mipre_dir], check=True)
    subprocess.run(["git", "-C", mipre_dir, "checkout", "--quiet", mipre_rev], check=True)
mfiles = [f for f in glob.glob(mipre_dir + "/**/*.lean", recursive=True)
          if not any(x in os.path.relpath(f, mipre_dir).split(os.sep) for x in (".lake", "docbuild", "blueprint"))]
mipre = locate(sorted(mfiles), mipre_dir)

index = {}
missing = []
for name in sorted(names):
    if name.startswith(("MIPRE.", "HaltingGameValue.")):
        if name in mipre:
            f, line = mipre[name]
            index[name] = {"path": f, "line": line, "rev": mipre_rev}
        else:
            missing.append(name)
    elif name in own:
        f, line = own[name]
        index[name] = {"path": f, "line": line}
json.dump(index, open("website/find/decls.json", "w"), indent=1, sort_keys=True)
print(f"{len(index)} of {len(names)} names located; not located: {missing}")
