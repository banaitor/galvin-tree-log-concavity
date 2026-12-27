"""Build one Lean source file containing all project modules in dependency order."""
from pathlib import Path
import re

root = Path(__file__).resolve().parent
modules = re.findall(r'"(\w+)"', next(line for line in
    (root / "lakefile.toml").read_text(encoding="utf-8-sig").splitlines()
    if line.startswith("roots = ")))
imports = []
parts = []
seen = set()
assert modules[-1] == "PaperAudit"
for name in modules[:-1]:
    text = (root / (name + ".lean")).read_text(encoding="utf-8-sig")
    parts.append("-- " + name + ".lean")
    for line in text.splitlines():
        if line.startswith("import Mathlib."):
            if line not in imports:
                imports.append(line)
        elif line.startswith("import "):
            assert line.split()[1] in seen, line
        else:
            parts.append(line)
    seen.add(name)
    parts.append("")
target = root / "standalone" / "GalvinAudited.lean"
target.parent.mkdir(exist_ok=True)
# Retain the byte representation used for the audited build on Windows.
main = "\r\n".join(imports + [""] + parts)
audit = (root / "PaperAudit.lean").read_text(encoding="utf-8-sig")
assert audit.startswith("import MainTheorem\n")
target.write_bytes((main + "\n" + audit.split("\n",1)[1]).encode("utf-8"))
print(len(modules), "modules")
