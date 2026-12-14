"""Figure 1 of Pham and Toda, "Global Characterization of Equilibria in
Tirole's (1985) Model with a Dividend-Paying Asset".

Draws the equilibrium paths of Examples 3-5 in Section 4 (capital collapse,
bubble necessity, indeterminacy) as three panels of one figure.

Usage:
    python fig_examples.py            # Computer Modern via matplotlib mathtext
    python fig_examples.py --usetex   # typeset with the local LaTeX installation

Output: fig_examples.pdf in the same folder as this script.
"""

import argparse
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

# MATLAB default color order (first three colors)
C1 = (0.0000, 0.4470, 0.7410)
C2 = (0.8500, 0.3250, 0.0980)
C3 = (0.9290, 0.6940, 0.1250)

G = 1.0
T = 101  # number of plotted dates: t = 0, ..., T-1


def equilibrium_path(alpha, beta, x):
    """Equilibrium path from the auxiliary sequence x (Lemma 4.1).

    k_{t+1} = A alpha k_t^alpha / (G x_t),
    p_t     = (A alpha / rho) k_t^alpha - G k_{t+1},
    d_{t+1} = (A alpha / rho) k_{t+1}^alpha (x_t + rho / x_{t+1} - 1 - rho),
    with A = 1/(beta (1-alpha)), so the bubbleless steady state is k = 1,
    and k_0 equal to that steady state. Returns k, p, d for t = 0, ..., T-1
    (d_0 is undefined and set to NaN).
    """
    rho = alpha / (beta * (1 - alpha))
    A = 1 / (beta * (1 - alpha))
    k = np.empty(T + 1)
    p = np.empty(T)
    k[0] = (beta * A * (1 - alpha) / G) ** (1 / (1 - alpha))
    for t in range(T):
        k[t + 1] = A * alpha * k[t] ** alpha / (G * x[t])
        p[t] = (A * alpha / rho) * k[t] ** alpha - G * k[t + 1]
    d = np.full(T, np.nan)
    d[1:] = (A * alpha / rho) * k[1:T] ** alpha * (x[: T - 1] + rho / x[1:T] - 1 - rho)
    return k[:T], p, d


def examples():
    t = np.arange(T + 1)

    # Example 3: capital collapse (alpha = 2/3, beta = 1/2, C = 1 + rho, sigma = 1.1)
    alpha, beta, sigma = 2 / 3, 1 / 2, 1.1
    rho = alpha / (beta * (1 - alpha))
    collapse = equilibrium_path(alpha, beta, (1 + rho) * sigma**t)

    # Example 4: bubble necessity (alpha = 1/3, beta = 2/3, C = 1, sigma = 0.9)
    alpha, beta, sigma = 1 / 3, 2 / 3, 0.9
    bubbly = equilibrium_path(alpha, beta, 1 + sigma**t)

    # Example 5: indeterminacy (alpha = 1/3, beta = 2/3, C = 1, sigma = rho)
    alpha, beta = 1 / 3, 2 / 3
    rho = alpha / (beta * (1 - alpha))
    asym = equilibrium_path(alpha, beta, rho + rho**t)

    return [
        ("(a) Capital collapse", collapse),
        ("(b) Bubble necessity", bubbly),
        ("(c) Indeterminacy", asym),
    ]


def set_style(usetex):
    plt.rcParams.update(
        {
            "font.size": 14,
            "axes.titlesize": 14,
            "legend.fontsize": 14,
            "lines.linewidth": 2,
            "pdf.fonttype": 42,
            "xtick.direction": "in",  # MATLAB-style ticks
            "ytick.direction": "in",
        }
    )
    if usetex:
        plt.rcParams.update({"text.usetex": True, "font.family": "serif"})
    else:
        # Computer Modern without a LaTeX installation
        plt.rcParams.update(
            {
                "font.family": "serif",
                "font.serif": ["cmr10"],
                "mathtext.fontset": "cm",
                "axes.formatter.use_mathtext": True,
                "axes.unicode_minus": False,
            }
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--usetex", action="store_true", help="typeset text with LaTeX")
    parser.add_argument("--out", default=str(Path(__file__).with_name("fig_examples.pdf")))
    args = parser.parse_args()

    set_style(args.usetex)
    time = np.arange(T)
    fig, axes = plt.subplots(1, 3, figsize=(15, 4.4), constrained_layout=True)
    for ax, (title, (k, p, d)) in zip(axes, examples()):
        ax.plot(time, k, "-", color=C1, label="$k_t$")
        ax.plot(time, p, "--", color=C2, label="$p_t$")
        ax.plot(time, d, "-.", color=C3, label="$d_t$")
        ax.set_title(title)
        ax.set_xlabel("Time")
        ax.set_xlim(0, T - 1)
        ax.set_ylim(bottom=0)
        ax.legend(frameon=True)
    fig.savefig(args.out)
    print(f"Saved {args.out}")


if __name__ == "__main__":
    main()
