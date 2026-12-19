"""Generate publication-quality vector PDF figures for the Cimpoeas Conjecture 1.12 paper.

Outputs:
  figures/fig_cycle_decomp.pdf   : Structural diagram of the three-piece partition of I(C_{3k+1})
                                   and the exact small-cycle classification for n = 3..19.
  figures/fig_alpha_growth.pdf   : Left: Cimpoeas alpha_d(S/J_{3k+1}) showing the sign flip from -1
                                   at k=1,2 to strictly positive for k>=3.
                                   Right: Log-scale growth of |I(C_{3k+1})| = L_{3k+1} vs our
                                   explicit interval count N_C(k) and compression ratio N_C(k)/L_{3k+1}.

Author: Lluis Eriksson (2026)
"""

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches


def set_style():
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "legend.fontsize": 8.2,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })


def make_fig_decomp():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85), gridspec_kw={"width_ratios": [1.22, 1.0]})

    # Panel A: Schematic of the three-piece partition of I(C_{3k+1})
    ax1.set_xlim(0, 10)
    ax1.set_ylim(0, 5.4)
    ax1.axis("off")
    ax1.set_title("(a) Three-piece exact partition of $\\mathcal{I}(C_{3k+1})$ ($k \\geq 3$)", pad=8, weight="bold")

    # Root box
    root = mpatches.FancyBboxPatch((2.65, 4.32), 4.7, 0.78, boxstyle="round,pad=0.08,rounding_size=0.14",
                                   facecolor="#1e3a5f", edgecolor="#0f233b", linewidth=1.2)
    ax1.add_patch(root)
    ax1.text(5.0, 4.71, "$\\mathcal{I}(C_{3k+1})$, cardinality $L_{3k+1}$", ha="center", va="center",
             color="white", fontsize=9.8, fontweight="bold")

    # Branch lines
    targets = [1.65, 5.0, 8.35]
    for tx in targets:
        ax1.annotate("", xy=(tx, 3.56), xytext=(5.0, 4.28),
                     arrowprops=dict(arrowstyle="-|>", color="#4b5563", lw=1.15))

    # Piece 1 box
    p1 = mpatches.FancyBboxPatch((0.18, 2.02), 2.94, 1.48, boxstyle="round,pad=0.06,rounding_size=0.12",
                                 facecolor="#e8f1fa", edgecolor="#2563eb", linewidth=1.2)
    ax1.add_patch(p1)
    ax1.text(1.65, 3.16, "Piece 1: $3k+1 \\notin S,\\, S \\neq B_k$", ha="center", va="center",
             fontsize=8.2, fontweight="bold", color="#1e3a8a")
    ax1.text(1.65, 2.74, "$\\mathcal{I}(P_{3k}) \\setminus \\{B_k\\}$", ha="center", va="center",
             fontsize=8.8, color="#111827")
    ax1.text(1.65, 2.33, "Theorem B: depth $= k+1$\n$N_B(k)$ intervals", ha="center", va="center",
             fontsize=7.8, color="#374151")

    # Piece 2 box
    p2 = mpatches.FancyBboxPatch((3.53, 2.02), 2.94, 1.48, boxstyle="round,pad=0.06,rounding_size=0.12",
                                 facecolor="#fef3c7", edgecolor="#d97706", linewidth=1.2)
    ax1.add_patch(p2)
    ax1.text(5.0, 3.16, "Piece 2: Bridge 1-cube", ha="center", va="center",
             fontsize=8.2, fontweight="bold", color="#92400e")
    ax1.text(5.0, 2.74, "$[B_k,\\, B_k \\cup \\{3k+1\\}]$", ha="center", va="center",
             fontsize=8.6, color="#111827")
    ax1.text(5.0, 2.33, "$|G| = |B_k| + 1 = k+1$\n$1$ interval ($2$ sets)", ha="center", va="center",
             fontsize=7.8, color="#374151")

    # Piece 3 box
    p3 = mpatches.FancyBboxPatch((6.88, 2.02), 2.94, 1.48, boxstyle="round,pad=0.06,rounding_size=0.12",
                                 facecolor="#e6f6ec", edgecolor="#15803d", linewidth=1.2)
    ax1.add_patch(p3)
    ax1.text(8.35, 3.16, "Piece 3: $3k+1 \\in S,\\, S \\neq B_k^+$", ha="center", va="center",
             fontsize=8.2, fontweight="bold", color="#14532d")
    ax1.text(8.35, 2.74, "$\\{3k+1\\} \\cup (\\mathcal{I}(P_{3k-2})\\!\\setminus\\!\\{A_k\\})^{+1}$", ha="center", va="center",
             fontsize=7.9, color="#111827")
    ax1.text(8.35, 2.33, "Theorem A + 1: depth $= k+1$\n$N_A(k)$ intervals", ha="center", va="center",
             fontsize=7.8, color="#374151")

    # Bottom summary banner
    bot = mpatches.FancyBboxPatch((0.55, 0.36), 8.9, 1.05, boxstyle="round,pad=0.06,rounding_size=0.12",
                                  facecolor="#f3f4f6", edgecolor="#6b7280", linewidth=1.0)
    ax1.add_patch(bot)
    ax1.text(5.0, 1.06, "Disjoint union over any field $K$ gives $\\operatorname{sdepth}_S(S/J_{3k+1}) \\geq k+1$.",
             ha="center", va="center", fontsize=8.5, fontweight="bold", color="#111827")
    ax1.text(5.0, 0.65, "Maximal independent set $\\sigma_k = \\{1,4,\\dots,3k-2,3k\\}$ of size $k+1$ gives $\\operatorname{sdepth}_S(S/J_{3k+1}) \\leq k+1$.",
             ha="center", va="center", fontsize=7.9, color="#374151")

    # Panel B: Complete classification of depth and sdepth of S/J_n for n = 3..16
    ns = list(range(3, 17))
    depths = [n // 3 if n % 3 == 0 else (n + 1) // 3 for n in ns]
    sdepths = [
        n // 3 if n % 3 == 0 else
        (n + 1) // 3 if n % 3 == 2 else
        (n - 1) // 3 if n in (4, 7) else
        (n + 2) // 3
        for n in ns
    ]

    ax2.plot(ns, depths, marker="s", markersize=5.2, lw=1.4, color="#6b7280", linestyle="--",
             label="$\\operatorname{depth}_S(S/J_n) = \\lceil (n-1)/3 \\rceil$")
    for n, d, sd in zip(ns, depths, sdepths):
        if sd > d:
            ax2.plot([n, n], [d, sd], color="#dc2626", lw=1.8, zorder=2)
    normal_n = [n for n, d, sd in zip(ns, depths, sdepths) if sd == d]
    normal_sd = [sd for n, d, sd in zip(ns, depths, sdepths) if sd == d]
    gap_n = [n for n, d, sd in zip(ns, depths, sdepths) if sd > d]
    gap_sd = [sd for n, d, sd in zip(ns, depths, sdepths) if sd > d]

    ax2.scatter(normal_n, normal_sd, s=36, color="#1e3a5f", zorder=3,
                label="$\\operatorname{sdepth} = \\operatorname{depth}$")
    ax2.scatter(gap_n, gap_sd, s=46, color="#dc2626", zorder=4,
                label="$\\operatorname{sdepth} = \\operatorname{depth} + 1$ ($n=3k+1 \\geq 10$)")

    ax2.annotate("Gap = 1\nstarts at $n=10$", xy=(10, 4), xytext=(6.2, 5.25),
                 fontsize=7.6, color="#991b1b", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color="#dc2626", lw=1.0))

    ax2.set_title("(b) Depth and Stanley depth of $S/J_n$", pad=8, weight="bold")
    ax2.set_xlabel("Cycle length $n$")
    ax2.set_ylabel("Invariant value")
    ax2.set_xticks(ns)
    ax2.set_yticks(range(1, 7))
    ax2.set_ylim(0.6, 6.4)
    ax2.grid(axis="y", color="#e5e7eb", lw=0.7)
    ax2.legend(loc="lower right", frameon=True, facecolor="white", edgecolor="#d1d5db")

    fig.tight_layout(w_pad=1.6)
    Path("figures").mkdir(parents=True, exist_ok=True)
    fig.savefig("figures/fig_cycle_decomp.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig_alpha_growth():
    summary = json.loads(Path("results/summary.json").read_text(encoding="utf-8"))
    alpha_rows = summary["alpha_table"]
    rec_rows = summary["recurrence_table"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85))

    # Panel A: alpha_d(S/J_{3k+1}) for d = k+1, k = 1..10 (log-modulus scale)
    ks = [r["k"] for r in alpha_rows[:10]]
    vals = [r["alpha_d"] for r in alpha_rows[:10]]
    colors = ["#dc2626" if v < 0 else "#15803d" for v in vals]
    symlog_vals = [math.copysign(math.log10(abs(v) + 1), v) for v in vals]

    bars = ax1.bar(ks, symlog_vals, color=colors, width=0.66, edgecolor="#1f2937", linewidth=0.6)
    ax1.axhline(0, color="#111827", lw=0.9)
    for k, v, sv in zip(ks, vals, symlog_vals):
        y_off = -0.14 if v < 0 else 0.08
        va = "top" if v < 0 else "bottom"
        label = str(v) if abs(v) < 1000 else f"{v}"
        ax1.text(k, sv + y_off, label, ha="center", va=va, fontsize=6.9, color="#111827", rotation=0)

    ax1.set_title("(a) Top Cimpoeas entry $\\alpha_{k+1}(S/J_{3k+1})$", pad=8, weight="bold")
    ax1.set_xlabel("Parameter $k$ ($n = 3k + 1$)")
    ax1.set_ylabel("$\\operatorname{sgn}(\\alpha_{k+1}) \\log_{10}(|\\alpha_{k+1}| + 1)$")
    ax1.set_xticks(ks)
    ax1.set_ylim(-0.68, 4.15)
    ax1.grid(axis="y", color="#e5e7eb", lw=0.7)
    red_patch = mpatches.Patch(color="#dc2626", label="Obstructed ($\\alpha_{k+1} = -1$: $C_4, C_7$)")
    grn_patch = mpatches.Patch(color="#15803d", label="Non-obstructed ($\\alpha_{k+1} \\geq 1$: $k \\geq 3$)")
    ax1.legend(handles=[red_patch, grn_patch], loc="upper left", frameon=True, facecolor="white", edgecolor="#d1d5db")

    # Panel B: Log-scale growth of L_{3k+1} vs N_C(k) for k = 3..25
    rk = [r["k"] for r in rec_rows]
    log_L = [math.log10(r["lucas_n"]) for r in rec_rows]
    log_NC = [math.log10(r["N_C"]) for r in rec_rows]
    log_NB = [math.log10(r["N_B"]) for r in rec_rows]
    log_NA = [math.log10(r["N_A"]) for r in rec_rows]

    ax2.plot(rk, log_L, color="#1e3a5f", lw=1.9, marker="o", markersize=3.5,
             label="$|\\mathcal{I}(C_{3k+1})| = L_{3k+1} \\sim \\varphi^{3k+1}$")
    ax2.plot(rk, log_NC, color="#dc2626", lw=1.8, marker="s", markersize=3.4,
             label="Partition size $N_C(k) = N_B(k)+1+N_A(k)$")
    ax2.plot(rk, log_NB, color="#2563eb", lw=1.2, linestyle="--", label="$N_B(k)$ (Theorem B)")
    ax2.plot(rk, log_NA, color="#15803d", lw=1.2, linestyle=":", label="$N_A(k)$ (Theorem A)")

    # Highlight Lean + Python exact range k=3..7
    ax2.axvspan(2.6, 7.4, color="#fef3c7", alpha=0.55, zorder=0)
    ax2.text(5.0, 15.1, "Exact enum.\n$k=3..7$", ha="center", va="top", fontsize=7.2, color="#92400e")

    ax2.set_title("(b) Exponential compression of interval partitions", pad=8, weight="bold")
    ax2.set_xlabel("Parameter $k$ ($n = 3k + 1$)")
    ax2.set_ylabel("$\\log_{10}(\\text{count})$")
    ax2.set_xticks(list(range(3, 26, 2)))
    ax2.set_ylim(0.5, 16.5)
    ax2.grid(axis="y", color="#e5e7eb", lw=0.7)
    ax2.legend(loc="lower right", frameon=True, facecolor="white", edgecolor="#d1d5db", fontsize=7.5)

    fig.tight_layout(w_pad=1.6)
    fig.savefig("figures/fig_alpha_growth.pdf", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    set_style()
    make_fig_decomp()
    make_fig_alpha_growth()
    print("Generated figures/fig_cycle_decomp.pdf and figures/fig_alpha_growth.pdf")
