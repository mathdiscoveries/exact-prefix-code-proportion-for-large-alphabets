#!/usr/bin/env python3
"""Generate the page-1 wide hero banner (300 DPI, 1:1 print scale)."""

import hashlib
import json
import pathlib
from fractions import Fraction as Q
from math import factorial

import matplotlib

matplotlib.use('Agg')

import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
SIZE = (6.51, 1.75)
DPI = 300
MIN_PT = 8.0
INK, MUTED = '#1E293B', '#475569'
BLUE, ORANGE, TEAL, LIGHT_GRAY = '#2563EB', '#C2410C', '#0F766E', '#94A3B8'


def style(ax, title):
    """Recessive axes with a crisp left-aligned title."""
    ax.set_title(title, fontsize=8.3, color=INK, loc='left', pad=4)
    for side in ('top', 'right'):
        ax.spines[side].set_visible(False)
    for side in ('left', 'bottom'):
        ax.spines[side].set_color(MUTED)
    ax.tick_params(labelsize=MIN_PT, colors=MUTED, length=2, pad=2)


def panel_phase(ax):
    """(b, m) exactness map: b >= m (Thm. 1), b = m threshold, (2,5) (Thm. 4)."""
    xs = np.linspace(1.5, 8.6, 200)
    ax.fill_between(xs, 1.5, np.minimum(xs, 8.6), color=BLUE, alpha=0.11, lw=0)
    ax.fill_between(xs, np.minimum(xs, 8.6), 8.6, color=LIGHT_GRAY, alpha=0.12, lw=0)
    ax.plot([2, 8.4], [2, 8.4], color=INK, lw=1.1, ls='--')
    for b in range(2, 9):
        for m in range(2, 9):
            if b >= m:
                ax.plot([b], [m], 'o', ms=3.0, color=BLUE, zorder=3)
            elif (b, m) == (2, 5):
                ax.plot([b], [m], 's', ms=5.5, color=ORANGE, mec=INK, mew=0.8, zorder=5)
            elif (b, m) == (2, 3):
                ax.plot([b], [m], 'o', ms=3.8, color=TEAL, mec=INK, mew=0.6, zorder=4)
            else:
                ax.plot([b], [m], 'o', ms=2.4, mfc='white', mec=LIGHT_GRAY, mew=0.8, zorder=2)
    lbl_box = {'fc': 'white', 'ec': 'none', 'alpha': 0.88, 'pad': 0.8}
    ax.annotate(r'$(2,5): \frac{1}{160}$', xy=(2.18, 5.15), xytext=(2.85, 6.45),
                fontsize=7.2, color=ORANGE, weight='bold', bbox=lbl_box, zorder=6,
                arrowprops={'arrowstyle': '->', 'lw': 0.8, 'color': ORANGE,
                            'shrinkA': 2, 'shrinkB': 2})
    ax.text(5.45, 2.35, r'$b \geq m$', fontsize=7.5, color=BLUE, weight='bold',
            bbox=lbl_box, zorder=6)
    ax.text(1.62, 7.80, r'$b < m$', fontsize=7.0, color=MUTED,
            bbox=lbl_box, zorder=6)
    ax.set_xlim(1.5, 8.6)
    ax.set_ylim(1.5, 8.6)
    ax.set_xticks([2, 4, 6, 8])
    ax.set_yticks([2, 4, 6, 8])
    ax.set_xlabel(r'alphabet size $b$', fontsize=MIN_PT, color=INK, labelpad=1)
    ax.set_ylabel(r'words $m$', fontsize=MIN_PT, color=INK, labelpad=1)
    style(ax, r'Exact map in $(b, m)$')


def panel_diagonal(ax):
    """Exact diagonal xi_{m,m} vs Woryna (2018) Theorem 4 upper bound 1/m."""
    ms = list(range(2, 13))
    exact = [float(min((1 - Q(j, m)) ** (m - j) for j in range(1, m))) for m in ms]
    woryna = [1.0 / m for m in ms]
    ax.plot(ms, woryna, '--o', color=MUTED, lw=1.1, ms=2.8, label=r'$1/m$ (Woryna)')
    ax.plot(ms, exact, '-o', color=BLUE, lw=1.4, ms=3.2, label=r'$\xi_{m,m}$ (Thm. 1)')
    ax.set_yscale('log')
    ax.set_xlim(1.7, 12.4)
    ax.set_ylim(0.008, 0.85)
    ax.set_xticks([2, 4, 6, 8, 10, 12])
    ax.set_yticks([1e-2, 1e-1, 5e-1], [r'$10^{-2}$', r'$10^{-1}$', r'$0.5$'])
    ax.set_yticks([], minor=True)
    ax.set_xlabel(r'diagonal $b = m$', fontsize=MIN_PT, color=INK, labelpad=1)
    ax.legend(frameon=False, fontsize=6.9, loc='lower left', handlelength=1.4, borderpad=0.2)
    style(ax, r'Diagonal $\xi_{m,m}$ vs. $1/m$')
    return dict(zip(ms, [round(v, 6) for v in exact]))


def panel_binary(ax):
    """Binary bounds (Thm. 8 & Cor. 9): 2^{-m(m-1)/2}, 2^{-floor(m^2/4)}, 1/m!, and exact cells."""
    ms = list(range(2, 11))
    lo = [2.0 ** (-((m * (m - 1)) // 2)) for m in ms]
    hi_quad = [2.0 ** (-((m * m) // 4)) for m in ms]
    inv_fact = [1.0 / factorial(m) for m in ms]
    ax.fill_between(ms, lo, hi_quad, color=BLUE, alpha=0.10, lw=0)
    ax.plot(ms, hi_quad, '-', color=BLUE, lw=1.2, label=r'$2^{-\lfloor m^2/4\rfloor}$')
    ax.plot(ms, lo, ':', color=BLUE, lw=1.1, label=r'$2^{-m(m-1)/2}$')
    ax.plot(ms, inv_fact, '--', color=MUTED, lw=1.0, label=r'$1/m!$')
    ax.plot([2, 3], [0.5, 1.0 / 6.0], 'o', ms=3.6, color=TEAL, mec=INK, mew=0.6, zorder=4)
    ax.plot([5], [1.0 / 160.0], 's', ms=5.0, color=ORANGE, mec=INK, mew=0.8, zorder=5)
    ax.set_yscale('log')
    ax.set_xlim(1.7, 10.3)
    ax.set_ylim(1e-14, 1.5)
    ax.set_xticks([2, 4, 6, 8, 10])
    ax.set_yticks([1e-12, 1e-6, 1e0], [r'$10^{-12}$', r'$10^{-6}$', r'$1$'])
    ax.set_yticks([], minor=True)
    ax.set_xlabel(r'binary words $m$', fontsize=MIN_PT, color=INK, labelpad=1)
    ax.legend(frameon=False, fontsize=6.8, loc='lower left', handlelength=1.4, borderpad=0.2)
    style(ax, r'Binary $\xi_{2,m}$ bounds')
    return {'m2': 0.5, 'm3': round(1 / 6, 6), 'm5': 1 / 160}


def main():
    plt.rcParams.update({'font.size': MIN_PT, 'mathtext.fontset': 'dejavusans'})
    fig, axes = plt.subplots(1, 3, figsize=SIZE, dpi=DPI,
                             gridspec_kw={'width_ratios': [1.05, 1.05, 1.05]})
    panel_phase(axes[0])
    diag_data = panel_diagonal(axes[1])
    bin_data = panel_binary(axes[2])
    fig.subplots_adjust(left=0.065, right=0.985, top=0.84, bottom=0.245, wspace=0.29)
    out = HERE / 'hero.png'
    fig.savefig(out, dpi=DPI, facecolor='white', metadata={'Software': None})
    rec = {
        'file': out.name,
        'dpi': DPI,
        'size_in': list(SIZE),
        'aspect': round(SIZE[0] / SIZE[1], 3),
        'min_font_pt': MIN_PT,
        'diagonal_exact': diag_data,
        'binary_exact': bin_data,
        'sha256': hashlib.sha256(out.read_bytes()).hexdigest(),
    }
    (HERE / 'hero.out').write_text(json.dumps(rec, indent=2, sort_keys=True) + '\n')


if __name__ == '__main__':
    main()
