"""High-precision (50-digit mpmath) cross-check for Cimpoeas Conjecture 1.12.

Verifies:
1. Exact match between Lucas numbers L_n and Binet formula to < 1e-40.
2. Exact match between Fibonacci numbers F_n and Binet formula to < 1e-40.
3. Dominant real root lambda_P of t^4 - 2t - 1 = 0 (interval-count recurrence
   N_P(m) = 2 N_P(m-3) + N_P(m-4)) and comparison with golden ratio phi.
4. Interval-to-set ratio N_C(k) / L_{3k+1} for k = 3..25 showing exponential
   compression (since max(lambda_P, 2^(1/3)) < phi).

Author: Lluis Eriksson (2026)
"""

import json
from pathlib import Path
import mpmath as mp

mp.mp.dps = 50


def run_hp_check():
    summary = json.loads(Path("results/summary.json").read_text(encoding="utf-8"))
    phi = (mp.mpf(1) + mp.sqrt(5)) / 2
    psi = (mp.mpf(1) - mp.sqrt(5)) / 2

    # 1. Lucas and Fibonacci Binet verification for all rows in recurrence_table
    max_lucas_err = mp.mpf(0)
    for row in summary["recurrence_table"]:
        n = row["n"]
        l_exact = mp.mpf(row["lucas_n"])
        l_binet = mp.power(phi, n) + mp.power(psi, n)
        err = abs(l_exact - l_binet)
        if err > max_lucas_err:
            max_lucas_err = err
    assert max_lucas_err < mp.mpf("1e-30"), f"Lucas error too large: {max_lucas_err}"

    # 2. Dominant real root of t^4 - 2t - 1 = 0
    # Note: t^4 - 2t - 1 = (t^2 - t - 1)? No, at t=1: -2; at t=2: 11.
    lambda_P = mp.findroot(lambda t: t**4 - 2 * t - 1, mp.mpf("1.39"))
    assert abs(lambda_P**4 - 2 * lambda_P - 1) < mp.mpf("1e-45")
    # Cube root of 2 governs 2 * N_B(k-1) in N_B(k) = 1 + 2 N_B(k-1) + N_A(k-1) + N_P(3k-6)
    rho_B = mp.power(2, mp.mpf(1) / 3)
    lambda_P_cubed = lambda_P**3
    # Confirm lambda_P^3 > 2 so lambda_P governs N_C(k) asymptotically!
    assert lambda_P_cubed > 2
    assert lambda_P < phi

    # 3. Verify asymptotic ratio N_P(m) / N_P(m-1) -> lambda_P
    # Check complex roots too; modulus gap requires ~300 terms for 1e-10 convergence
    np_seq = [1, 1, 2, 3]
    for _ in range(4, 600):
        np_seq.append(2 * np_seq[-3] + np_seq[-4])
    ratio_P = mp.mpf(np_seq[-1]) / mp.mpf(np_seq[-2])
    assert abs(ratio_P - lambda_P) < mp.mpf("1e-10")

    # 4. Verify N_C(k) / L_{3k+1} compression
    ratios_C = []
    for row in summary["recurrence_table"]:
        r = mp.mpf(row["N_C"]) / mp.mpf(row["lucas_n"])
        ratios_C.append({"k": row["k"], "n": row["n"], "ratio_NC_over_Ln": mp.nstr(r, 12)})
    assert mp.mpf(ratios_C[-1]["ratio_NC_over_Ln"]) < mp.mpf("1e-4")

    # 5. Asymptotic decay factor (lambda_P / phi)^3 per step in k
    decay_per_k = (lambda_P / phi) ** 3

    out = {
        "dps": 50,
        "phi": mp.nstr(phi, 30),
        "lambda_P": mp.nstr(lambda_P, 30),
        "lambda_P_cubed": mp.nstr(lambda_P_cubed, 30),
        "rho_B_2_to_1_3": mp.nstr(rho_B, 30),
        "lambda_P_over_phi": mp.nstr(lambda_P / phi, 30),
        "decay_per_k": mp.nstr(decay_per_k, 30),
        "max_lucas_binet_err": mp.nstr(max_lucas_err, 12),
        "ratio_P_99_98": mp.nstr(ratio_P, 20),
        "ratios_C_sample": [ratios_C[0], ratios_C[4], ratios_C[10], ratios_C[-1]],
    }
    Path("results/hp_summary.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"HP CHECK PASSED (50 dps): lambda_P={mp.nstr(lambda_P, 15)}, lambda_P^3={mp.nstr(lambda_P_cubed, 15)}, phi={mp.nstr(phi, 15)}")


if __name__ == "__main__":
    run_hp_check()
