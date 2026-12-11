"""Compare the two printed order-six arrays, archived JSON and minimal checker."""
from pathlib import Path
import json
import re
from ORDER6_MINIMAL_VERIFIER import WITNESSES

root = Path(__file__).resolve().parent
text = (root.parent / "manuscript" / "order6_euler_magic.tex").read_text(encoding="utf-8")
blocks = re.findall(r"\\begin\{pmatrix\}(.*?)\\end\{pmatrix\}", text, re.S)
data = json.loads((root / "ORDER6_WITNESSES.json").read_text(encoding="utf-8"))["witnesses"]
if len(blocks) != 2 or len(data) != 2:
    raise ValueError("Expected two matrices and two witness records")
for block, record, gamma in zip(blocks, data, (18500, 43290)):
    matrix = [[int(v) for v in row.split("&")] for row in block.strip().split(r"\\")]
    if record["gamma"] != gamma or matrix != record["entries"] or matrix != WITNESSES[gamma]:
        raise ValueError(f"Inconsistent matrix for gamma = {gamma}")
    print(f"gamma = {gamma} agrees in the paper, witness JSON and checker.")
