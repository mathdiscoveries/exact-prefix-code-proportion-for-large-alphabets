#!/usr/bin/env python3
"""Generate the Section 1 Discovery and Proof Architecture figure (300 DPI)."""

import hashlib
import json
import pathlib

import matplotlib

matplotlib.use('Agg')

import matplotlib.patches as patches  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
WIDTH, HEIGHT = 6.5, 3.32
DPI = 300
BODY, HEAD = 7.2, 8.2
INK, MUTED = '#1E293B', '#475569'
EDGE, FILL, BAND = '#475569', '#F8FAFC', '#E2E8F0'

ROWS = [
    ('(i) What was found', [
        (r'Large alphabets ($b \geq m$)', [
            r'$\xi_{b,m}=\min_{1\leq j\leq m-1}(1-j/b)^{m-j}$',
            r'exact for $m \geq 2$, $b \geq m$ (Thm. 1)',
        ]),
        (r'Threshold at $b = m$', [
            r'printed min $\leq 0 < \xi_{b,m}$ ($b < m$);',
            r'exact iff $b \geq m$ (Prop. 2, Cor. 3)',
        ]),
        ('Five binary words & bounds', [
            r'$\xi_{2,5} = 1/160$ (Thm. 4); $\xi_{2,m} < 1/m!$',
            r'for $m \geq 5$ (Cor. 9) & Thms. 8, 10',
        ]),
    ]),
    ('(ii) How AI systems found it', [
        ('Extension & reduction', [
            r'marked-word limit $\rho_b(L,N)\to f(L)$',
            r'$\xi_{b,m+1}=\inf(1-K_b)\rho_b$ (Thm. 5)',
        ]),
        (r'Algebraic peeling ($b \geq m$)', [
            'Weierstrass + 2nd Bonferroni:',
            r'$f(L) \geq \min(g(j), g(j+1))$',
        ]),
        ('14-node binary branch tree', [
            r'exact count $|\mathrm{UD}_2((1,2,3))|=20$;',
            r'slack & comp rules give $\geq 1/160$',
        ]),
    ]),
    ('(iii) How each part is proved (pure-kernel Lean 4)', [
        (r'Reduction & $b \geq m$ (Lean 4)', [
            'Thms. 1, 5, 6, Prop. 2, Cor. 3',
            'all proved in pure-kernel Lean 4',
        ]),
        ('Five binary words (Lean 4)', [
            r'Thm. 4 ($\xi_{2,5}=1/160$): kernel',
            'decide + 14-node tree (complete)',
        ]),
        ('Binary & general (Lean 4)', [
            'Lem. 7, Thms. 8, 10, Cor. 9,',
            'Props. 11–12: 12/12 exact (Sec. 5)',
        ]),
    ]),
]


def main():
    """Draw three bands of three cards and write the receipt."""
    plt.rcParams.update({'mathtext.fontset': 'dejavusans'})
    fig = plt.figure(figsize=(WIDTH, HEIGHT), dpi=DPI)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, WIDTH)
    ax.set_ylim(0, HEIGHT)
    ax.axis('off')
    left, gap, pad = 0.04, 0.18, 0.07
    card_w = (WIDTH - 2 * left - 2 * gap) / 3
    card_h, band_h, step = 0.64, 0.22, 1.04
    y = HEIGHT - 0.03
    texts, worst = [], 0.0
    for title, cards in ROWS:
        ax.add_patch(patches.Rectangle((left, y - band_h), WIDTH - 2 * left,
                                       band_h, fc=BAND, ec='none'))
        ax.text(left + pad, y - band_h / 2, title, fontsize=HEAD,
                weight='bold', color=INK, va='center')
        top = y - band_h - 0.05
        for k, (head, lines) in enumerate(cards):
            x = left + k * (card_w + gap)
            ax.add_patch(patches.Rectangle((x, top - card_h), card_w, card_h,
                                           fc=FILL, ec=EDGE, lw=0.8))
            htxt = ax.text(x + pad, top - 0.06, head, fontsize=HEAD - 0.7,
                           weight='bold', color=INK, va='top')
            texts.append((htxt, x + card_w - 0.04))
            for j, line in enumerate(lines):
                item = ax.text(x + pad, top - 0.24 - 0.195 * j, line,
                               fontsize=BODY, color=INK, va='top')
                texts.append((item, x + card_w - 0.04))
            if k:
                ax.annotate('', xy=(x - 0.03, top - card_h / 2),
                            xytext=(x - gap + 0.03, top - card_h / 2),
                            arrowprops={'arrowstyle': '-|>', 'lw': 1,
                                        'color': MUTED})
        y -= step
    ax.text(left, 0.10,
            r'No human mathematician has yet refereed the proof. '
            r'Not evaluated here: $2 \leq b < m$ except $(2,5)$; $(2,3)$ is due to Woryna.',
            fontsize=BODY - 0.2, color=MUTED, va='center')
    fig.canvas.draw()
    for item, right in texts:
        box = item.get_window_extent().transformed(ax.transData.inverted())
        worst = max(worst, box.x1 - right)
    assert worst <= 0.0, f'Card text overflowed by {worst:.4f} in'
    out = HERE / 'discovery_architecture.png'
    fig.savefig(out, dpi=DPI, facecolor='white', metadata={'Software': None})
    rec = {
        'file': out.name,
        'dpi': DPI,
        'size_in': [WIDTH, HEIGHT],
        'min_font_pt': BODY - 0.2,
        'max_card_overflow_in': round(max(worst, 0.0), 4),
        'sha256': hashlib.sha256(out.read_bytes()).hexdigest(),
    }
    (HERE / 'discovery_architecture.out').write_text(
        json.dumps(rec, indent=2, sort_keys=True) + '\n')


if __name__ == '__main__':
    main()
