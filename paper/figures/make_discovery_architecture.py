"""Show why an optimal tour can be retained during Laman completion."""

# Standard Library
from math import cos, pi, sin
from pathlib import Path

# Third Party
from matplotlib.backends.backend_agg import FigureCanvasAgg
from matplotlib.figure import Figure
from matplotlib.patches import Circle, Ellipse

INK = '#18344c'
TEAL = '#006b6b'
OCHRE = '#a13b12'
RULE = '#c1cfd6'
MINT = '#e1f0ee'


def label(ax, x, y, text, size=9.15, ink=INK, bold=False, align='left'):
    ax.text(x, y, text, va='center', ha=align, fontfamily='DejaVu Sans',
            fontweight='bold' if bold else 'normal', color=ink, fontsize=size)


def section(ax, y, title, *lines):
    label(ax, 58, y + 18, title, 10.1, TEAL, True)
    for j, text in enumerate(lines):
        label(ax, 58, y + 4 - 12 * j, text)


def path(ax, points, color, width=1.2):
    ax.plot(*zip(*points), color=color, lw=width, solid_capstyle='round')


def node(ax, p, radius=2.6, color=INK):
    ax.add_patch(Circle(p, radius, color=color, lw=0, zorder=5))


def cuts(ax, y):
    for x in (19, 35):
        ax.add_patch(Ellipse((x, y), 28, 35, facecolor='none',
                             edgecolor=OCHRE if x == 19 else TEAL, lw=1.45))
    for p in [(12, y), (27, y + 5), (27, y - 5), (42, y), (48, y + 18)]:
        node(ax, p, 2.35)


def tree(ax, y, tight=False):
    # Six leaves. Both outer pairs are cherries, and each split is a
    # cyclic interval in the order read around the outside.
    spine = [(x, y) for x in (12, 22, 32, 42)]
    leaves = [(8, y + 13), (22, y + 18), (32, y - 18),
              (49, y + 13), (49, y - 13), (8, y - 13)]
    for p, i in zip(leaves, [0, 1, 2, 3, 3, 0]):
        path(ax, [p, spine[i]], INK)
    path(ax, spine, INK)
    if tight:
        # Two consecutive leaves and their unique tree path.
        path(ax, [leaves[0], spine[0], spine[1], leaves[1]], TEAL, 2.65)
        ax.plot(*zip(leaves[0], leaves[1]), color=OCHRE, lw=1.45,
                linestyle=(0, (2, 1.6)))
    else:
        ax.add_patch(Ellipse((10, y), 17, 42, edgecolor=TEAL, lw=1.05,
                             facecolor='none', linestyle=(0, (2.5, 1.7))))
        path(ax, spine[:2], TEAL, 2.65)
    for p in spine:
        node(ax, p, 1.95)
    for p in leaves:
        node(ax, p, 2.7)


def split(ax, y):
    for x in (12, 43):
        for sign in (-1, 1):
            root = (x, y if x == 12 else y + 5 * sign)
            for side in (-1, 1):
                tip = (x + 8 * side, y + 16 * sign)
                path(ax, [tip, root], INK)
                node(ax, tip, 2)
            node(ax, root, 2)
    path(ax, [(43, y + 5), (43, y - 5)], OCHRE, 2.5)
    label(ax, 27, y, r'$\to$', 12, TEAL, align='center')


def fan(ax, y):
    n = 7
    xy = [(27 + 21 * sin(i * 2 * pi / n), y + 21 * cos(i * 2 * pi / n))
          for i in range(n)]
    path(ax, xy + xy[:1], TEAL, 2.1)
    for p in xy[2:-1]:
        path(ax, [xy[0], p], OCHRE, 1.35)
    for p in xy:
        node(ax, p, 2.5)


def main():
    fig = Figure(figsize=(3.2, 4.5), dpi=300, facecolor='white')
    FigureCanvasAgg(fig)
    ax = fig.add_axes((0, 0, 1, 1))
    ax.set(xlim=(0, 230.4), ylim=(0, 324))
    ax.set_axis_off()
    for y in (263, 203, 143, 83):
        path(ax, [(2, y), (228, y)], RULE, .7)
    cuts(ax, 293)
    section(ax, 293, 'Uncross the dual cuts',
            'Choose an optimal subtour dual',
            'minimizing weighted cut size.',
            'Uncrossing forces laminarity.')
    tree(ax, 233)
    section(ax, 233, 'Represent cuts by a tree',
            'Realize the cuts as tree edges.',
            'With exactness, optimal tours',
            'meet each positive cut twice.')
    tree(ax, 173, tight=True)
    section(ax, 173, 'Keep the tour tight',
            'Resolve nodes in tour order.',
            'The tour paths are independent',
            'and their lengths equal their costs.')
    split(ax, 113)
    section(ax, 113, 'Complete the tight set',
            'Keep tour edges tight as costs',
            'vary. Splits rule out high degrees',
            'at a generic optimum.')
    fan(ax, 53)
    section(ax, 53, 'A plane Laman graph',
            'A trivalent optimum gives $2n-3$',
            'tight pairs. Rank gives sparsity.',
            'Strict costs rule out crossings.')
    ax.axhspan(0, 23, color=MINT)
    label(ax, 115.2, 11.5, 'We leave the unrestricted conjecture open.',
          9.0, INK, align='center')
    fig.canvas.draw()
    for text in ax.texts:
        box = text.get_window_extent(fig.canvas.get_renderer())
        if not fig.bbox.contains(*box.min) or not fig.bbox.contains(*box.max):
            raise ValueError(f'clipped label {text.get_text()!r}')
    fig.savefig(Path(__file__).with_name('discovery_architecture.png'),
                dpi=300)


if __name__ == '__main__':
    main()
