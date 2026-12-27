import re
import subprocess

theorems = ["GalvinRuns.paper_window", "GalvinRuns.galvin_consecutive"]
source = "import PaperAudit\n" + "".join("#print axioms " + t + "\n" for t in theorems)
result = subprocess.run(["lake", "env", "lean", "--stdin"], input=source,
                        text=True, stdout=subprocess.PIPE)
print(result.stdout, end="")
result.check_returncode()
for theorem in theorems:
    pattern = rf"'{re.escape(theorem)}' depends on axioms:\s*\[([^\]]*)\]"
    match = re.search(pattern, result.stdout)
    if not match:
        raise SystemExit(f"Missing axiom report for {theorem}")
    axioms = {s.strip() for s in match[1].split(",")}
    if axioms != {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Unexpected axioms for {theorem}: {axioms}")
