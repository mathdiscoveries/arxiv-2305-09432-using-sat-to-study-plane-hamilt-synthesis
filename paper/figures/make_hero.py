"""A convex heptagon with integer costs and a fan completion."""

# Standard Library
from itertools import combinations
from math import cos, pi, sin
from pathlib import Path

# Third Party
from matplotlib.backends.backend_agg import FigureCanvasAgg
from matplotlib.figure import Figure
from matplotlib.patches import Circle

N = 7
INK = '#18344c'
TEAL = '#006b6b'
OCHRE = '#a13b12'
SLATE = '#587185'
RULE = '#c1cfd6'


def cost(i, j):
    span = abs(i - j)
    return span * (N - span)


def cycle(vertices):
    return list(zip(vertices, vertices[1:] + vertices[:1]))


def verify():
    for i, j, k, l in combinations(range(N), 4):
        cross = cost(i, k) + cost(j, l)
        if cross <= max(cost(i, j) + cost(k, l), cost(i, l) + cost(j, k)):
            raise ValueError('crossing is not strictly more expensive')
    tour = cycle(list(range(N)))
    fan = [(0, j) for j in range(2, N - 1)]
    graph = {tuple(sorted(e)) for e in tour + fan}
    if len(graph) != 2 * N - 3:
        raise ValueError('incorrect number of edges')
    for k in range(2, N + 1):
        for group in combinations(range(N), k):
            if len(graph.intersection(combinations(group, 2))) > 2 * k - 3:
                raise ValueError('sparsity failure')
    return tour, fan


def label(ax, x, y, text, size=9.4, color=INK, bold=False, **kwargs):
    ax.text(x, y, str(text), ha='center', va='center', fontsize=size,
            fontfamily='DejaVu Sans', color=color,
            fontweight='bold' if bold else 'normal', **kwargs)


def vertex(ax, point, name):
    ax.add_patch(Circle(point, 6.7, color=INK, zorder=3))
    label(ax, *point, name, 9.1, 'white', True, zorder=4)


def quadrilateral(ax):
    label(ax, 76, 106, r'Costs $w=s(7-s)$', 10.6, bold=True)
    order = [0, 2, 4, 6]
    xy = {0: (31, 85), 2: (121, 85), 4: (121, 30), 6: (31, 30)}
    for i, j in cycle(order) + [(0, 4), (2, 6)]:
        u, v = xy[i], xy[j]
        diag = abs(i - j) == 4
        color = OCHRE if diag else SLATE
        ax.plot(*zip(u, v), color=color, lw=2 if diag else 1.1)
        t = .255 if diag else .5
        x, y = [(1 - t) * a + t * b for a, b in zip(u, v)]
        label(ax, x, y, cost(i, j), 9.1, color, diag,
              bbox=dict(facecolor='white', edgecolor='none', pad=.45))
    for i in order:
        vertex(ax, xy[i], i)
    sums = [cost(i, j) + cost(k, l) for i, j, k, l in
            [(0, 4, 2, 6), (0, 2, 4, 6), (0, 6, 2, 4)]]
    label(ax, 76, 9, 'Crossing {} vs. {} and {}'.format(*sums), 9.25)


def heptagon(ax, x, tour, fan):
    label(ax, x, 106, 'Plane extension' if fan else 'Minimum tour', 10.6,
          bold=True)
    xy = {}
    for i in range(N):
        angle = pi / 2 - 2 * pi * i / N
        xy[i] = x + 43 * cos(angle), 56 + 32 * sin(angle)
    for edges, color, width in [(tour, TEAL, 2.5), (fan, OCHRE, 1.7)]:
        for i, j in edges:
            ax.plot(*zip(xy[i], xy[j]), color=color, lw=width)
    for i in range(N):
        vertex(ax, xy[i], i)
    if fan:
        text = f'{len(fan)} new edges, {len(tour + fan)} in all'
    else:
        price = sum(cost(i, j) for i, j in tour)
        text = f'{N} sides at {cost(0, 1)} each cost {price}'
    label(ax, x, 9, text)


def main():
    tour, fan = verify()
    fig = Figure(figsize=(6.51, 1.6), dpi=300, facecolor='white')
    FigureCanvasAgg(fig)
    ax = fig.add_axes((0, 0, 1, 1))
    ax.set(xlim=(0, 6.51 * 72), ylim=(0, 1.6 * 72))
    ax.set_axis_off()
    for x in (155, 313):
        ax.plot([x, x], [3, 112], color=RULE, lw=.75)
    quadrilateral(ax)
    heptagon(ax, 234, tour, [])
    heptagon(ax, 391, tour, fan)
    fig.savefig(Path(__file__).with_name('hero.png'), dpi=300)


if __name__ == '__main__':
    main()
