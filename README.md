# Cimpoeas Conjecture 1.12: Exact Stanley Depth of Edge Ideals of Cycles

**Complete unconditional resolution (characteristic-free, all n = 3k + 1 >= 10).**

Author: Lluis Eriksson (2026)  
License: MIT

## Main Result

Let $K$ be any field, $S = K[x_1, \dots, x_n]$, and $J_n = I(C_n) = (x_1 x_2, \dots, x_{n-1} x_n, x_n x_1)$ be the edge ideal of the $n$-cycle graph $C_n$. We prove Conjecture 1.12 of Mircea Cimpoeas (*Rom. J. Math. Comput. Sci.* 5(1), 2015, `arXiv:1411.0624v6`):

$$\operatorname{sdepth}_S(S/J_n) = \left\lceil \frac{n}{3} \right\rceil \quad \text{for all } n \ge 10 \text{ with } n \equiv 1 \pmod{3}.$$

Together with prior results, this classifies $\operatorname{sdepth}_S(S/J_n)$ for all $n \ge 3$ and establishes a permanent strict Stanley gap $\operatorname{sdepth}_S(S/J_{3k+1}) - \operatorname{depth}_S(S/J_{3k+1}) = 1$ for all $k \ge 3$.

## Verification Layers (Explicit Separation)

1. **Analytical proofs (`paper/main.pdf`):** Characteristic-free algebraic bridge to Stanley decompositions over any field $K$, direct non-squarefree upper bound via maximal independent sets, inductive proofs of Stefan's theorem, Theorem A ($P_{3k-2} \setminus \{A_k\}$), Theorem B ($P_{3k} \setminus \{B_k\}$), Main Theorem ($C_{3k+1}$), uniqueness of $B_k$, and exact interval-count recurrences.
2. **Exact integer Python verification (`verify_zero_float.py`):** AST zero-float `(0, 0, 0)`, verifying base cases `A_3` (10 intervals, 33 sets), `B_3` (11 intervals, 88 sets), `B_1`, `B_2`, `P_0..P_12`, full enumerations `k = 3..7` (`n = 10..22`), monomial direct-sum check for `S/J_10` up to degree 6 (`1,973` monomials), witnesses up to `k = 100`, uniqueness checks `k = 1..5`, and Cimpoeas alpha-vectors `k = 1..12`.
3. **High-precision cross-check (`hp_check.py`):** 50-digit `mpmath` check of Lucas Binet formula and characteristic root $\lambda_P \approx 1.3953369945$ of $t^4 - 2t - 1 = 0$.
4. **Automated tests (`tests/test_all.py`):** 9 tests passing under `pytest -W error`, plus `scripts/check_tex_parity.py`.
5. **Lean 4.36.0 pure-`Init` formalization (`lean/CimpoeasCycleSdepth.lean`):** Zero Mathlib, `autoImplicit = false`, `warningAsError = true`, zero `sorry`, zero `native_decide`, re-checked by `leanchecker --fresh`. All 25 audited declarations in `lean/AuditAxioms.lean` depend only on subsets of `{propext, Classical.choice, Quot.sound}` (5 depend only on `{propext}`). Does not formalize polynomial rings, Stanley modules, or `mpmath` asymptotics.

## Reproducibility

```bash
python verify_zero_float.py
python hp_check.py
python -m pytest -W error
python scripts/check_tex_parity.py
(cd lean && lake build && lake env lean --run AuditAxioms.lean && lake env leanchecker --fresh CimpoeasCycleSdepth)
sha256sum -c SHA256SUMS
```
