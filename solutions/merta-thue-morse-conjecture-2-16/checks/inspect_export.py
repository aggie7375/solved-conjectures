"""Read the lean4export v3 stream and check the target and complete axiom list."""
import hashlib
import json
import sys

names = {0: ""}
axioms = []
digest = hashlib.sha256()
last = {}
with open(sys.argv[1], "rb") as stream:
    for line in stream:
        digest.update(line)
        if line.startswith(b'{"in":'):
            row = json.loads(line)
            part = row.get("str", row.get("num"))
            prefix = names[part["pre"]]
            names[row["in"]] = (prefix + "." if prefix else "") + str(
                part.get("str", part.get("num")))
        if line.startswith(b'{"axiom":'):
            axioms.append(names[json.loads(line)["axiom"]["name"]])
        last = line
target = names[json.loads(last)["thm"]["name"]]
print("Final exported theorem", target)
print("Axioms in export", sorted(axioms))
print("Export SHA-256", digest.hexdigest())
if target != "merta_conjecture_2_16" or sorted(axioms) != [
    "Classical.choice", "Quot.sound", "propext"
]:
    sys.exit("Unexpected export target or dependencies")
