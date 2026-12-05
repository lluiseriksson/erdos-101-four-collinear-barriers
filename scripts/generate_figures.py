"""Generate 3 publication-quality 300-DPI PNG figures for Erdos Problem 101."""

import json
import os
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CERTS_DIR = os.path.join(ROOT, "artifacts", "certificates")
SCRIPTS_DIR = os.path.join(ROOT, "scripts")
ASSETS_DIR = os.path.join(ROOT, "assets")
os.makedirs(ASSETS_DIR, exist_ok=True)
sys.path.insert(0, SCRIPTS_DIR)

import verify_erdos101 as v  # noqa: E402


def load_cert(cid):
    with open(os.path.join(CERTS_DIR, f"{cid}.json"), "r", encoding="utf-8") as fh:
        return json.load(fh)["payload"]


def style_axes(ax):
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.grid(linestyle="--", alpha=0.32, color="#94a3b8")


def fig1_planar_configurations():
    """Fig 1: Complete 5-line arrangement (10 pts, 5 L4) and 5x5\\Diag (20 pts, 15 L4)."""
    c04 = load_cert("C04")
    pts10 = [tuple(p) for p in c04["points"]]
    st10 = v.line_incidence_stats(pts10)

    pts20 = [(x, y) for x in range(5) for y in range(5) if x != y]
    st20 = v.line_incidence_stats(pts20)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.0, 4.6), dpi=300)

    # Left: 5-line arrangement
    colors5 = ["#dc2626", "#2563eb", "#059669", "#d97706", "#7c3aed"]
    c_idx = 0
    for key, idxs in st10["lines"].items():
        if len(idxs) == 4:
            ordered = sorted([pts10[i] for i in idxs])
            xs = [p[0] for p in ordered]
            ys = [p[1] for p in ordered]
            ax1.plot(xs, ys, color=colors5[c_idx % len(colors5)], linewidth=2.0, alpha=0.82, zorder=2)
            c_idx += 1
    xs10 = [p[0] for p in pts10]
    ys10 = [p[1] for p in pts10]
    ax1.scatter(xs10, ys10, s=55, color="#0f172a", zorder=4)
    ax1.set_title(r"5-Line Arrangement ($n=10, L_4=5, L_3=0$)", fontsize=11, fontweight="bold", pad=10)
    ax1.set_xlabel("Integer coordinate x", fontsize=9.5)
    ax1.set_ylabel("Integer coordinate y", fontsize=9.5)
    style_axes(ax1)

    # Right: 5x5 \ Diag
    for key, idxs in st20["lines"].items():
        if len(idxs) == 4:
            ordered = sorted([pts20[i] for i in idxs])
            xs = [p[0] for p in ordered]
            ys = [p[1] for p in ordered]
            ax2.plot(xs, ys, color="#0d9488", linewidth=1.6, alpha=0.72, zorder=2)
    xs20 = [p[0] for p in pts20]
    ys20 = [p[1] for p in pts20]
    ax2.scatter(xs20, ys20, s=55, color="#1e3a8a", zorder=4)
    # Mark removed diagonal openly
    diag = [0, 1, 2, 3, 4]
    ax2.scatter(diag, diag, s=65, facecolors="none", edgecolors="#dc2626", linewidths=1.5, label="Removed diagonal", zorder=5)
    ax2.set_xticks(range(5))
    ax2.set_yticks(range(5))
    ax2.set_xlim(-0.45, 4.45)
    ax2.set_ylim(-0.45, 4.45)
    ax2.set_title(r"$5\times 5 \setminus \mathrm{Diag}$ ($n=20, L_4=15$)", fontsize=11, fontweight="bold", pad=10)
    ax2.set_xlabel("Lattice column x", fontsize=9.5)
    ax2.set_ylabel("Lattice row y", fontsize=9.5)
    style_axes(ax2)
    ax2.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.92, fontsize=8.5)

    fig.suptitle(
        r"Certified $\mathbb{Z}^2$ Four-Point Line Constructions With Zero 5-Collinear Quintuples",
        fontsize=12.5,
        fontweight="bold",
        y=1.03,
    )
    plt.tight_layout()
    out_path = os.path.join(ASSETS_DIR, "fig1_planar_configurations.png")
    fig.savefig(out_path, dpi=300, bbox_inches="tight", pad_inches=0.18)
    plt.close(fig)
    return out_path


def fig2_quadratic_occupancy_vs_pg23():
    """Fig 2: Pair-counting ceiling 12*L4/(n*(n-1)) trajectory and line-size census."""
    c11 = load_cert("C11")
    c12 = load_cert("C12")
    c15 = load_cert("C15")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.5), dpi=300)

    # Left: Occupancy 12*L4 / (n*(n-1))
    traj = c12["trajectory"]
    labels = ["PG(2,3)\n(F3)\nn=13"] + [
        f"{t['label'].replace('_', ' ')}\nn={t['n']}".replace("n=4 ", "")
        for t in traj
    ]
    labels = [
        "PG(2,3)\n(F_3, n=13)",
        "Single line\n(n=4)",
        "5-line\n(n=10)",
        "4x4 grid\n(n=16)",
        "5x5\\Diag\n(n=20)",
        "Cube proj\n(n=64)",
    ]
    pg_pct = 100.0 * c11["saturation_ratio"]["num"] / c11["saturation_ratio"]["den"]
    pcts = [pg_pct] + [
        100.0 * t["fraction_of_pair_ceiling"]["num"] / t["fraction_of_pair_ceiling"]["den"]
        for t in traj
    ]
    colors = ["#dc2626", "#64748b", "#2563eb", "#0284c7", "#0d9488", "#16a34a"]
    x = np.arange(len(labels))
    bars = ax1.bar(x, pcts, width=0.55, color=colors)
    for b, p_val in zip(bars, pcts):
        ax1.text(b.get_x() + b.get_width() / 2, p_val + 2.2, f"{p_val:.1f}%", ha="center", va="bottom", fontsize=8.5, fontweight="bold", color="#1e293b")
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, fontsize=8.2)
    ax1.set_ylim(0, 115)
    ax1.set_ylabel(r"Share of $n(n-1)/12$ ceiling (%)", fontsize=10)
    ax1.set_title(r"Quadratic Ceiling Occupancy vs $\mathrm{PG}(2,3)$", fontsize=11, fontweight="bold", pad=10)
    style_axes(ax1)

    # Right: Stacked / grouped line sizes (L2 ordinary vs L3 vs L4)
    ords = c15["ordinary_line_checks"]
    names_r = ["5-line\n(n=10)", "4x4 grid\n(n=16)", "5x5\\Diag\n(n=20)", "Cube proj\n(n=64)"]
    l2 = [r["ordinary_2_lines"] for r in ords]
    l3 = [r["three_lines"] for r in ords]
    l4 = [r["four_lines"] for r in ords]

    xr = np.arange(len(names_r))
    w = 0.25
    b2 = ax2.bar(xr - w, l2, width=w, color="#94a3b8", label=r"Ordinary 2-lines ($L_2$)")
    b3 = ax2.bar(xr, l3, width=w, color="#f59e0b", label=r"3-point lines ($L_3$)")
    b4 = ax2.bar(xr + w, l4, width=w, color="#1e3a8a", label=r"4-point lines ($L_4$)")
    for b in b2:
        ax2.text(b.get_x() + b.get_width() / 2, b.get_height() + 18, f"{int(b.get_height())}", ha="center", va="bottom", fontsize=7.8, color="#475569", fontweight="bold")
    for b in b4:
        ax2.text(b.get_x() + b.get_width() / 2, b.get_height() + 18, f"{int(b.get_height())}", ha="center", va="bottom", fontsize=7.8, color="#1e3a8a", fontweight="bold")

    ax2.set_xticks(xr)
    ax2.set_xticklabels(names_r, fontsize=8.8)
    ax2.set_ylim(0, max(l2) * 1.16)
    ax2.set_ylabel("Number of distinct planar lines", fontsize=10)
    ax2.set_title(r"Line Multiplicity Spectrum ($L_2, L_3, L_4$)", fontsize=11, fontweight="bold", pad=10)
    style_axes(ax2)
    ax2.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.92, fontsize=8.2)

    fig.suptitle(
        r"Sub-Quadratic Decay Relative to $n(n-1)/12$ and Sylvester Ordinary-Line Dominance",
        fontsize=12.5,
        fontweight="bold",
        y=1.03,
    )
    plt.tight_layout()
    out_path = os.path.join(ASSETS_DIR, "fig2_quadratic_occupancy_vs_pg23.png")
    fig.savefig(out_path, dpi=300, bbox_inches="tight", pad_inches=0.18)
    plt.close(fig)
    return out_path


def fig3_cubic_bezout_and_subgrids():
    """Fig 3: Ray-degree profiles across configs & 5x5 transversal subgrid L4 yield."""
    c09 = load_cert("C09")
    c13 = load_cert("C13")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.0, 4.5), dpi=300)

    # Left: Mean vs Max vertex L4 star degree vs theoretical (n-1)/3 ray ceiling
    bundles = c13["bundles"]
    names = ["5-line\n(n=10)", "4x4\n(n=16)", "5x5\\Diag\n(n=20)", "Cube3\n(n=64)"]
    max_deg = [b["max_deg4"] for b in bundles]
    mean_deg = [b["mean_deg4"]["num"] / b["mean_deg4"]["den"] for b in bundles]
    ceil_deg = [(b["n"] - 1) / 3.0 for b in bundles]

    x = np.arange(len(names))
    w = 0.27
    ax1.bar(x - w, mean_deg, width=w, color="#0d9488", label=r"Mean $\deg_4(q)$")
    ax1.bar(x, max_deg, width=w, color="#1e3a8a", label=r"Max $\deg_4(q)$")
    ax1.bar(x + w, ceil_deg, width=w, color="#fca5a5", edgecolor="#dc2626", linewidth=1.0, label=r"Ray cap $(n-1)/3$")

    for i_idx in range(len(names)):
        ax1.text(x[i_idx] - w, mean_deg[i_idx] + 0.35, f"{mean_deg[i_idx]:.1f}", ha="center", va="bottom", fontsize=8, fontweight="bold", color="#0f766e")
        ax1.text(x[i_idx], max_deg[i_idx] + 0.35, f"{int(max_deg[i_idx])}", ha="center", va="bottom", fontsize=8, fontweight="bold", color="#1e3a8a")
        ax1.text(x[i_idx] + w, ceil_deg[i_idx] + 0.35, f"{int(ceil_deg[i_idx])}", ha="center", va="bottom", fontsize=8, fontweight="bold", color="#991b1b")

    ax1.set_xticks(x)
    ax1.set_xticklabels(names, fontsize=9)
    ax1.set_ylim(0, max(ceil_deg) * 1.18)
    ax1.set_ylabel("Four-point lines incident to vertex", fontsize=10)
    ax1.set_title("Star Bundle Ray Cap vs Certified Degrees", fontsize=11, fontweight="bold", pad=10)
    style_axes(ax1)
    ax1.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.92, fontsize=8.2)

    # Right: 5x5 transversal removal sweep from C09
    subs = c09["subgrids"]
    rnames = ["x != y", "y != 2x", "y != 2x+1", "y != 2x+2", "y != 2x+3"]
    l4_vals = [s["L4"] for s in subs]
    l3_vals = [s["L3"] for s in subs]

    xs = np.arange(len(rnames))
    w2 = 0.34
    b_l4 = ax2.bar(xs - w2 / 2, l4_vals, width=w2, color="#2563eb", label=r"4-point lines ($L_4$)")
    b_l3 = ax2.bar(xs + w2 / 2, l3_vals, width=w2, color="#f59e0b", label=r"3-point lines ($L_3$)")
    for b in b_l4:
        ax2.text(b.get_x() + b.get_width() / 2, b.get_height() + 0.3, f"{int(b.get_height())}", ha="center", va="bottom", fontsize=8.5, fontweight="bold", color="#1d4ed8")
    for b in b_l3:
        ax2.text(b.get_x() + b.get_width() / 2, b.get_height() + 0.3, f"{int(b.get_height())}", ha="center", va="bottom", fontsize=8.5, fontweight="bold", color="#b45309")

    ax2.set_xticks(xs)
    ax2.set_xticklabels(rnames, fontsize=8.8)
    ax2.set_ylim(0, max(l3_vals + l4_vals) + 3.5)
    ax2.set_ylabel("Line count (all n=20, max_col=4)", fontsize=10)
    ax2.set_title(r"$5\times 5$ Modular Transversal Yield (C09)", fontsize=11, fontweight="bold", pad=10)
    style_axes(ax2)
    ax2.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.92, fontsize=8.2)

    fig.suptitle(
        r"Ray-Multiplicity Bounds and Modular Lattice Transversal Tradeoffs ($L_4$ vs $L_3$)",
        fontsize=12.5,
        fontweight="bold",
        y=1.03,
    )
    plt.tight_layout()
    out_path = os.path.join(ASSETS_DIR, "fig3_cubic_bezout_and_subgrids.png")
    fig.savefig(out_path, dpi=300, bbox_inches="tight", pad_inches=0.18)
    plt.close(fig)
    return out_path


if __name__ == "__main__":
    p1 = fig1_planar_configurations()
    p2 = fig2_quadratic_occupancy_vs_pg23()
    p3 = fig3_cubic_bezout_and_subgrids()
    print("GENERATED_FIGURES_101:")
    for p in (p1, p2, p3):
        print(" ", p, os.path.getsize(p))
