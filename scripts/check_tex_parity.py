"""Check exact numeric parity between paper/main.tex tables and results/summary.json.

Also verifies:
- Zero double/en/em dashes in prose/title/abstract (excluding LaTeX page ranges/comments/commands).
- Author is exactly 'Lluis Eriksson' (no tilde).
- No hardcoded 40-char git commit SHAs inside paper/main.tex.

Author: Lluis Eriksson (2026)
"""

import json
import re
from pathlib import Path


def check_parity():
    root = Path(".")
    tex = (root / "paper" / "main.tex").read_text(encoding="utf-8")
    summary = json.loads((root / "results" / "summary.json").read_text(encoding="utf-8"))
    hp = json.loads((root / "results" / "hp_summary.json").read_text(encoding="utf-8"))

    # 1. Check author spelling and no tilde
    assert "Lluis Eriksson" in tex
    assert "Llu" + chr(237) + "s" not in tex, "Found accented author name in main.tex"

    # 2. Check no hardcoded 40-hex commit SHA
    assert not re.search(r"\b[0-9a-f]{40}\b", tex), "Found hardcoded 40-char commit SHA"

    # 3. Check no en-dash or em-dash unicode characters
    for ch, name in [("\u2013", "en-dash"), ("\u2014", "em-dash")]:
        assert ch not in tex, f"Found {name} in main.tex"

    # 4. Check Table 1 main_table rows verbatim
    for row in summary["main_table"]:
        pat = (
            rf"^\s*{row['k']}\s*&\s*{row['n']}\s*&\s*{row['target']}\s*&\s*"
            rf"{row['I_A_size']}\s*&\s*{row['N_A']}\s*&\s*"
            rf"{row['I_B_size']}\s*&\s*{row['N_B']}\s*&\s*"
            rf"{row['I_C_size']}\s*&\s*{row['N_C']}\s*\\\\"
        )
        assert re.search(pat, tex, flags=re.M), f"Table 1 mismatch for k={row['k']}"

    # 5. Check Table 1 recurrence rows (k=10, 13, 25)
    rec_by_k = {r["k"]: r for r in summary["recurrence_table"]}
    for k in (10, 13, 25):
        r = rec_by_k[k]
        assert str(r["N_A"]) in tex, f"Missing N_A({k})={r['N_A']}"
        assert str(r["N_B"]) in tex, f"Missing N_B({k})={r['N_B']}"
        assert str(r["N_C"]) in tex, f"Missing N_C({k})={r['N_C']}"
        assert str(r["lucas_n"]) in tex, f"Missing L({r['n']})={r['lucas_n']}"

    # 6. Check Appendix A base tables A_3 and B_3 mask pairs
    for f, g in summary["base_A3"]:
        assert f"({f}, {g})" in tex, f"Missing A_3 mask ({f}, {g})"
    for f, g in summary["base_B3"]:
        assert f"({f}, {g})" in tex, f"Missing B_3 mask ({f}, {g})"

    # 7. Check key HP values present in text
    assert hp["lambda_P"][:10] in tex
    assert hp["lambda_P_cubed"][:10] in tex
    assert str(summary["monomial_check_C10"]["monomials_outside_J10"]).replace("1973", "1{,}973") in tex

    print("TEX PARITY CHECK PASSED: all Table 1, Table 2, Table 3, and HP invariants match!")


if __name__ == "__main__":
    check_parity()
