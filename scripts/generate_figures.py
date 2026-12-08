"""Generate publication-grade vector PDF figures for ARR-2026-6M8PMVHTMH8YZ9ND v2.
Reads verified rational data from data/exact_tables.json and plots smooth exact curves.
"""
from __future__ import annotations

import json
import math
import pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)
DATA = json.loads((ROOT / "data" / "exact_tables.json").read_text(encoding="utf-8"))

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.labelsize": 10,
    "axes.titlesize": 10.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "pdf.fonttype": 42,
})


def rho2_exact(beta: float, gamma: float) -> float:
    a, b = math.exp(beta), math.exp(-beta)
    A, B, C = (a + b) ** 2, (a - b) ** 2, a**2 - b**2
    cg, sg = math.cosh(gamma), math.sinh(gamma)
    D = math.sqrt(((A + B) * cg) ** 2 - 4.0 * A * B)
    lamP = 0.5 * ((A + B) * cg + D)
    muP = C * (cg + sg)
    return muP / lamP


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0), dpi=300)

    # Panel A: Blindness + Strong-Coupling Saturation at L = 2
    gammas = np.linspace(0.0, 2.5, 250)
    betas = [(0.4, r"$\beta = 0.4$", "#1f4e79"),
             (math.log(2.0), r"$\beta = \ln 2 \approx 0.693$", "#b03a2e"),
             (1.0, r"$\beta = 1.0$", "#1e8449")]
    for beta, lbl, col in betas:
        rhos = [rho2_exact(beta, g) for g in gammas]
        kap = math.tanh(2.0 * beta)
        ax1.plot(gammas, rhos, color=col, lw=2.0, label=rf"Exact $\rho_2(\beta,\gamma)$, {lbl}")
        ax1.axhline(kap, color=col, ls="--", lw=1.2, alpha=0.85)
        ax1.text(2.48, kap + 0.012, rf"$\kappa_1 = \tanh(2\beta) = {kap:.3f}$",
                 color=col, fontsize=7.6, ha="right", va="bottom")

    ax1.set_xlabel(r"Spatial coupling $\gamma$ (open bond at $L=2$)")
    ax1.set_ylabel(r"Spectral ratio / Birkhoff bound")
    ax1.set_title(r"(a) Blindness vs. Strong-Coupling Saturation ($L=2$)")
    ax1.set_xlim(0.0, 2.55)
    ax1.set_ylim(0.32, 1.04)
    ax1.grid(True, alpha=0.25, ls=":")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92)

    # Panel B: Multi-Step Logarithmic Blocking Wall (beta = ln 2, r = 3/5)
    r = 0.6
    Ls = np.arange(1, 33)
    for m, col, mk in [(1, "#b03a2e", "o"), (2, "#d68910", "s"), (4, "#1f4e79", "^"), (8, "#1e8449", "d")]:
        rm = r**m
        kappas = [((1.0 + rm)**L - (1.0 - rm)**L) / ((1.0 + rm)**L + (1.0 - rm)**L) for L in Ls]
        ax2.plot(Ls, kappas, color=col, lw=1.8, marker=mk, ms=3.5, markevery=3,
                 label=rf"$\kappa(K_L^{{{m}}})$ (true $r^{{{m}}} = {rm:.3f}$)")
        ax2.axhline(rm, color=col, ls=":", lw=1.0, alpha=0.7)

    ax2.axhline(0.5, color="#555555", ls="--", lw=0.9, alpha=0.7)
    ax2.text(31.5, 0.515, r"threshold $\kappa = 1/2$", fontsize=7.5, color="#555555", ha="right")
    ax2.set_xlabel(r"Spatial extent $L$")
    ax2.set_ylabel(r"$m$-step Birkhoff bound $\kappa(K_L^m)$")
    ax2.set_title(r"(b) Multi-Step Blocking Wall ($r = \tanh\beta = 3/5$)")
    ax2.set_xlim(1, 32)
    ax2.set_ylim(0.0, 1.04)
    ax2.grid(True, alpha=0.25, ls=":")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(FIG_DIR / "fig1_blindness_and_saturation.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0), dpi=300)

    # Panel A: Complete 4-eigenvalue normalized spectrum at L=2 (beta = ln 2)
    beta = math.log(2.0)
    a, b = math.exp(beta), math.exp(-beta)
    A, B, C = (a + b) ** 2, (a - b) ** 2, a**2 - b**2
    gammas = np.linspace(0.0, 2.2, 220)
    lamM_n, muM_n, muP_n = [], [], []
    for g in gammas:
        cg, sg = math.cosh(g), math.sinh(g)
        D = math.sqrt(((A + B) * cg) ** 2 - 4.0 * A * B)
        lp = 0.5 * ((A + B) * cg + D)
        lm = 0.5 * ((A + B) * cg - D)
        mp = C * (cg + sg)
        mm = C * (cg - sg)
        lamM_n.append(lm / lp)
        muM_n.append(mm / lp)
        muP_n.append(mp / lp)

    ax1.axhline(1.0, color="#111111", lw=1.6, label=r"$\lambda_+ / \lambda_+ = 1$ (unique vacuum)")
    ax1.plot(gammas, muP_n, color="#b03a2e", lw=2.0, label=r"$\mu_+ / \lambda_+ = \rho_2(\beta,\gamma)$ (odd $+$)")
    ax1.plot(gammas, muM_n, color="#1f4e79", lw=1.8, ls="-.", label=r"$\mu_- / \lambda_+$ (odd $-$)")
    ax1.plot(gammas, lamM_n, color="#1e8449", lw=1.8, ls="--", label=r"$\lambda_- / \lambda_+$ (even $-$)")
    ax1.axhline(math.tanh(2.0 * beta), color="#7d3c98", ls=":", lw=1.5,
                label=rf"$\kappa_1 = \tanh(2\beta) = 15/17 \approx {math.tanh(2*beta):.3f}$")
    ax1.set_xlabel(r"Spatial coupling $\gamma$ ($\beta = \ln 2$)")
    ax1.set_ylabel(r"Normalized eigenvalue $\eta / \lambda_+$")
    ax1.set_title(r"(a) Complete $L=2$ Spectrum ($0 < \lambda_- < \mu_- < \mu_+ < \lambda_+$)")
    ax1.set_xlim(0.0, 2.2)
    ax1.set_ylim(0.0, 1.06)
    ax1.grid(True, alpha=0.25, ls=":")
    ax1.legend(loc="center right", frameon=True, framealpha=0.92, fontsize=7.6)

    # Panel B: Step-2 Awakening & Ferromagnetic Worsening + L=2,3,4 Exact Benchmarks
    # Plot exact benchmarks from exact_tables.json for ordered_mod (u=3/2, v=2) & disordered_mid (u=3/2, v=3/2)
    b_map = {b["label"]: b for b in DATA["suite6_L234_exact_benchmarks"]["benchmarks"]}
    Ls = [2, 3, 4]
    for lbl, name, col, mk in [
        ("disordered_mid", r"Disordered ($u=\frac{3}{2}, v=\frac{3}{2}$, KW=$0.815$)", "#1f4e79", "o"),
        ("ordered_mod", r"Ordered ($u=\frac{3}{2}, v=2$, KW=$1.693$)", "#b03a2e", "s"),
    ]:
        cases_open = [c for c in b_map[lbl]["cases"] if c["bc"] == "open"]
        cases_per = [c for c in b_map[lbl]["cases"] if c["bc"] == "periodic"]
        rho_open = [float(c["rho_mid_dec"]) for c in cases_open]
        rho_per = [float(c["rho_mid_dec"]) for c in cases_per]
        ax2.plot(Ls, rho_open, color=col, lw=1.9, marker=mk, ms=5.5, label=rf"$\rho_L$ open, {name}")
        ax2.plot(Ls, rho_per, color=col, lw=1.4, ls="--", marker=mk, ms=4.5, mfc="white",
                 label=rf"$\rho_L$ periodic")

    # Add single-step blind kappa_1 and step-2 amortized sqrt(kappa_2) for ordered_mod open
    c_ord = [c for c in b_map["ordered_mod"]["cases"] if c["bc"] == "open"]
    kap1 = [float(c["kappa1_dec"]) for c in c_ord]
    kap2 = [float(c["sqrt_kappa2_dec"]) for c in c_ord]
    ax2.plot(Ls, kap1, color="#555555", lw=1.8, ls=":", marker="^", ms=5.5,
             label=r"Blind $\kappa_1 = \tanh(\beta L)$ (same for both!)")
    ax2.plot(Ls, kap2, color="#7d3c98", lw=1.6, ls="-.", marker="d", ms=5.0,
             label=r"Step-2 $\sqrt{\kappa(T_{\mathrm{open}}^2)}$ (ordered)")

    ax2.set_xticks(Ls)
    ax2.set_xlabel(r"Spatial extent $L$")
    ax2.set_ylabel(r"Spectral ratio $\rho_L$ / Birkhoff bound")
    ax2.set_title(r"(b) Exact $L \in \{2,3,4\}$ Benchmarks vs. Step-1 & Step-2 Bounds")
    ax2.set_ylim(0.55, 1.02)
    ax2.grid(True, alpha=0.25, ls=":")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.0)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(FIG_DIR / "fig2_spectrum_and_multistep_wall.pdf", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print("Generated fig1_blindness_and_saturation.pdf and fig2_spectrum_and_multistep_wall.pdf")
