"""Rebuild the three Draft 2 figures from numbers.json and compute.py.

Every printed constant comes from ../numbers.json; every plotted curve uses
the exact Decimal helpers of ../compute.py, so the figures and the paper
cannot drift apart.

    python3 figures/make_figures.py            # writes the three PNGs here
"""

# Standard Library
from decimal import Decimal
import json
import pathlib
import sys

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.patheffects as pe  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402
import matplotlib.tri as mtri  # noqa: E402
import numpy as np  # noqa: E402

FIGDIR = pathlib.Path(__file__).resolve().parent
PAPERDIR = FIGDIR.parent
sys.path.insert(0, str(PAPERDIR))

# First Party
import compute as cp  # noqa: E402

DPI = 300
NAVY = '#1b3150'
TEAL = '#1f7a74'
ORANGE = '#c96a1e'
RED = '#b8392b'
GRAY = '#5b6878'
HALO = [pe.withStroke(linewidth=3.0, foreground='white')]

plt.rcParams.update({
    'font.family': 'DejaVu Sans',
    'font.size': 8,
    'mathtext.fontset': 'dejavusans',
    'axes.spines.top': False,
    'axes.spines.right': False,
    'axes.edgecolor': '#2f3b4c',
    'axes.grid': True,
    'grid.color': '#dfe4ec',
    'grid.linewidth': 0.7,
    'axes.titleweight': 'bold',
    'axes.titlecolor': NAVY,
    'legend.framealpha': 0.95,
    'legend.edgecolor': '#dfe4ec',
})


def load_values(infile=PAPERDIR / 'numbers.json'):
    """Return {key: raw string} from numbers.json."""
    out = json.loads(pathlib.Path(infile).read_text(encoding='utf-8'))
    return {k: v['raw'] for k, v in out['values'].items()}


def cm(m):
    return float(cp.d_cm(m))


def hero(vals, outfile):
    """Hero: c_m against m (A) and the strict ordering per m (B)."""
    fig, (ax, bx) = plt.subplots(
        1, 2, figsize=(9.6, 2.55), gridspec_kw={'width_ratios': [1.65, 1]})
    ms = np.arange(2, 41)
    c = np.array([cm(int(m)) for m in ms])
    q = 2 * (ms - 1) / ms
    me = np.arange(3, 41)
    r = np.array([float(cp.d_hilbert_edge_ceiling(int(m))) for m in me])
    c_inf = float(vals['c_inf'])

    ax.fill_between(ms, 1.0, c, color=TEAL, alpha=0.12, lw=0)
    ax.fill_between(ms, c, 2.05, color='#e9eef5', alpha=0.55, lw=0)
    ax.plot(ms, q, '-.', color=ORANGE, lw=1.6,
            label=r'Local quadratic $2(m-1)/m$')
    ax.plot(me, r, '--', color=GRAY, lw=1.4,
            label=r'Hilbert ceiling $r_m^{\mathrm{edge}}$')
    ax.plot(ms, c, '-', color=NAVY, lw=2.6,
            label=r'Sharp $c_m=(m-1)\log_2\frac{m}{m-1}$')
    mk = [2, 3, 4, 8, 16, 40]
    ax.plot(mk, [cm(m) for m in mk], 'o', color=NAVY, ms=4.5, mec='white',
            mew=0.8, zorder=5)
    ax.axhline(c_inf, ls=':', color=NAVY, lw=1.1)
    ax.text(39, c_inf + 0.035, rf'$1/\ln 2\approx {c_inf:.3f}$', ha='right',
            va='bottom', color=NAVY, fontsize=8.5)
    ax.axhline(1.0, ls='--', color=GRAY, lw=1.0)
    ax.text(9, 0.96, 'Jensen bound (1)', ha='left', va='top', color=GRAY,
            fontsize=8.5)
    ax.text(21, 1.70, r'Feasible: $I_{\mathrm{unif}}(P)\geq c_m\,'
            r'\overline{\mathrm{JS}}(P)$', ha='center', va='center',
            color=NAVY, fontsize=8.5,
            bbox=dict(boxstyle='round,pad=0.3', fc='white', ec='#dfe4ec'))
    c3 = float(vals['c_m3'])
    ax.annotate(rf'$c_3\approx {c3:.3f}$', xy=(3, c3), xytext=(6, 1.06),
                color=NAVY, fontsize=8.5,
                arrowprops=dict(arrowstyle='->', color=NAVY, lw=0.9))
    ax.set_xlim(1.5, 40.8)
    # Extra room below the Jensen line holds the legend clear of every curve.
    ax.set_ylim(0.38, 2.05)
    ax.set_yticks([1.0, 1.2, 1.4, 1.6, 1.8, 2.0])
    ax.set_xticks([5, 10, 15, 20, 25, 30, 35, 40])
    ax.set_xlabel(r'Number of distributions $m$')
    ax.set_ylabel(r'Ratio $I_{\mathrm{unif}}/\overline{\mathrm{JS}}$')
    ax.set_title(r'A. Sharp Lower Constant vs. Number of Distributions $m$',
                 fontsize=10)
    ax.legend(loc='lower right', fontsize=7)

    rows = [3, 4, 8, 16]
    for y, m in enumerate(rows):
        cv = float(vals[f'c_m{m}'])
        rv = float(vals[f'r_edge_m{m}'])
        qv = float(vals[f'q_m{m}'])
        bx.plot([1.0, cv], [y, y], color=TEAL, alpha=0.38, lw=4,
                solid_capstyle='round')
        bx.plot([cv, qv], [y, y], ':', color=ORANGE, lw=1.3)
        bx.plot(rv, y, 'D', color=GRAY, ms=6.5, mec='white', mew=0.7,
                label=r'Hilbert $r_m^{\mathrm{edge}}$' if y == 0 else None)
        bx.plot(cv, y, 'o', color=NAVY, ms=6, mec='white', mew=0.7,
                label=r'Sharp $c_m$ (at $e$)' if y == 0 else None, zorder=5)
        bx.plot(qv, y, 's', color=ORANGE, ms=6,
                label=r'Quadratic $q_m$' if y == 0 else None)
        # Right-aligned just past the dot so the label ends left of 1/ln 2.
        bx.text(cv + 0.004, y + 0.2, f'{cv:.3f}', ha='right', va='bottom',
                fontsize=8, fontweight='bold', color=NAVY, path_effects=HALO,
                zorder=6)
    bx.axvline(1.0, ls='--', color=GRAY, lw=1.0, zorder=0)
    bx.axvline(c_inf, ls=':', color=NAVY, lw=1.1, zorder=0)
    bx.set_yticks(range(len(rows)))
    bx.set_yticklabels([f'$m={m}$' for m in rows])
    bx.grid(axis='y', visible=False)
    bx.set_xlim(0.94, 1.97)
    bx.set_ylim(-0.6, len(rows) - 0.3)
    bx.set_xlabel('Constant value')
    bx.set_title(r'B. Strict Ordering $1<r_m^{\mathrm{edge}}<c_m<q_m$',
                 fontsize=10)
    bx.legend(loc='lower right', fontsize=7.5)
    fig.tight_layout(w_pad=2.0)
    fig.savefig(outfile, dpi=DPI)
    plt.close(fig)


def fig_loo(vals, outfile):
    """Leave-one-out profile f_n(u) (a) and boundary slice g_n(a) (b)."""
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(7.2, 3.05))
    for n, col in [(2, NAVY), (3, TEAL)]:
        c_n, c_np1 = cp.d_cm(n), cp.d_cm(n + 1)
        us = np.linspace(0, n + 1, 400)
        fs = [float(cp.d_loo_f(n, c_n, c_np1, Decimal(float(u))))
              for u in us]
        ax.plot(us, fs, color=col, lw=2.0,
                label=rf'$n={n}$ ($u\in[0,{n + 1}]$)')
    ax.axvspan(1, 4.15, color=TEAL, alpha=0.08, lw=0)
    ax.axvline(1, ls='--', color=GRAY, lw=1.2)
    ax.axhline(0, ls=':', color='#8c9ab5', lw=0.9)
    ax.plot(1, 0, 'o', color=RED, ms=7, zorder=5)
    ax.annotate(r'$f_n(1)=0$', xy=(1.05, 0), xytext=(1.55, -0.2),
                color=RED, fontsize=9,
                arrowprops=dict(arrowstyle='->', color=RED, lw=0.9))
    ax.text(2.65, 0.3, 'Convex half', ha='center', color=TEAL,
            fontweight='bold', fontsize=9)
    ax.text(2.65, 0.2, r"$f_n''(u)>0$", ha='center', color=TEAL, fontsize=9)
    ax.text(0.45, -0.62, 'Non-convex\n$[0,1]$', ha='center', color=GRAY,
            fontsize=8)
    ax.set_xlim(-0.08, 4.15)
    ax.set_xlabel(r'Normalized coordinate $u$')
    ax.set_ylabel(r'Leave-one-out potential $f_n(u)$')
    ax.set_title(r'(a) Half-convex profile of $f_n(u)$', fontsize=10)
    ax.legend(loc='upper right', fontsize=8.5)

    styles = {2: ('-', NAVY), 3: ('--', TEAL), 4: ('-.', ORANGE)}
    for n, (ls, col) in styles.items():
        c_n, c_np1 = cp.d_cm(n), cp.d_cm(n + 1)
        a_s = np.linspace(0, 1, 300)
        gs = [100 * float(cp.d_loo_g(n, c_n, c_np1, Decimal(float(a))))
              for a in a_s]
        bx.plot(a_s, gs, ls, color=col, lw=2.0, label=f'$n={n}$')
        dn = Decimal(n)
        t = (c_np1 - c_n) * (dn * dn - 1) / c_n
        bx.plot(float(t), 100 * float(cp.d_loo_g(n, c_n, c_np1, t)), 'o',
                color=col, ms=5, mec='white', mew=0.6, zorder=5)
    t2 = float(vals['tstar_n2'])
    bx.axvline(t2, ls=':', color='#6b7a99', lw=1.0)
    c2, c3 = cp.d_cm(2), cp.d_cm(3)
    g_t2 = 100 * float(cp.d_loo_g(2, c2, c3, Decimal(vals['tstar_n2'])))
    bx.annotate(rf'Inflection $t_2^*\approx {t2:.3f}$', xy=(t2 + 0.01, g_t2),
                xytext=(0.56, 2.2), color=NAVY, fontsize=8.5,
                arrowprops=dict(arrowstyle='->', color=NAVY, lw=0.9))
    bx.axhline(0, ls=':', color='#8c9ab5', lw=0.9)
    bx.plot([0, 1], [0, 0], 'o', color=RED, ms=7, zorder=6)
    bx.text(0.24, 3.05, 'Concave\n' + r"$g_n''<0$", ha='center',
            color=NAVY, fontsize=8.5)
    bx.text(0.82, 1.1, 'Convex\n' + r"$g_n''>0$", ha='center', color=TEAL,
            fontsize=8.5)
    box = dict(boxstyle='round,pad=0.2', fc='white', ec='none', alpha=1.0)
    bx.annotate(r'$g_n(0)=0$', xy=(0.02, -0.05), xytext=(0.08, -0.45),
                color=RED, fontsize=8.5, bbox=box,
                arrowprops=dict(arrowstyle='->', color=RED, lw=0.9))
    # Callout sits in a in [0.60, 0.94], right of the t_2* line, on white.
    bx.annotate(r"$g_n(1)=g_n'(1)=0$", xy=(0.985, -0.02),
                xytext=(0.61, -0.48), color=RED, fontsize=8, bbox=box,
                arrowprops=dict(arrowstyle='->', color=RED, lw=0.9),
                zorder=7)
    bx.set_xlim(-0.05, 1.05)
    bx.set_ylim(-0.7, 3.85)
    bx.set_xlabel(r'Slice parameter $a\in[0,1]$')
    bx.set_ylabel(r'Scaled slice $10^2\,g_n(a)$')
    bx.set_title(r'(b) Concave–convex slice $g_n(a)\geq 0$', fontsize=10)
    bx.legend(loc='upper right', fontsize=8.5)
    fig.tight_layout(w_pad=1.5)
    fig.savefig(outfile, dpi=DPI)
    plt.close(fig)


def ratio3(x):
    """Float R_3 = F_3/G_3 on simplex points (rows of x); NaN at center."""
    phi = np.where(x > 0, x * np.log(np.where(x > 0, x, 1.0)), 0.0)
    mean = x.mean(axis=1)
    phim = np.where(mean > 0, mean * np.log(np.where(mean > 0, mean, 1)), 0)
    f = phi.mean(axis=1) - phim
    g = np.zeros(len(x))
    for i in range(3):
        for j in range(i + 1, 3):
            mid = 0.5 * (x[:, i] + x[:, j])
            pm = np.where(mid > 0, mid * np.log(np.where(mid > 0, mid, 1)), 0)
            g += 0.5 * (phi[:, i] + phi[:, j]) - pm
    g /= 3.0
    with np.errstate(invalid='ignore', divide='ignore'):
        return np.where(g > 1e-13, f / g, np.nan)


def fig_sharpness(vals, outfile):
    """Ternary landscape of R_3 (a) and binary-channel excess (b)."""
    fig, (ax, bx) = plt.subplots(
        1, 2, figsize=(7.2, 3.25), gridspec_kw={'width_ratios': [1.1, 1]})
    c3 = float(vals['c_m3'])
    spike = float(vals['spike_m3'])
    nres = 240
    pts = [(i / nres, j / nres, (nres - i - j) / nres)
           for i in range(nres + 1) for j in range(nres + 1 - i)]
    bary = np.array(pts)
    corners = np.array([[0.5, np.sqrt(3) / 2], [0.0, 0.0], [1.0, 0.0]])
    xy = bary @ corners
    rr = ratio3(bary)
    keep = np.isfinite(rr)
    tri = mtri.Triangulation(xy[keep, 0], xy[keep, 1])
    levels = np.linspace(c3, spike, 15)
    cs = ax.tricontourf(tri, np.clip(rr[keep], c3, spike), levels=levels,
                        cmap='YlGnBu_r')
    ax.tricontour(tri, rr[keep], levels=levels[1::3], colors='white',
                  linewidths=0.6, alpha=0.8)
    ax.plot(*np.vstack([corners, corners[:1]]).T, color=NAVY, lw=1.6)
    mids = 0.5 * (corners + np.roll(corners, -1, axis=0))
    ax.plot(mids[:, 0], mids[:, 1], 'o', color=RED, ms=6, mec='white',
            mew=0.7, zorder=5, clip_on=False)
    center = corners.mean(axis=0)
    ax.plot(*center, 'D', color=ORANGE, ms=6, mec='white', mew=0.7, zorder=5)
    ax.annotate(r'Center $\frac{4}{3}$', xy=center, xytext=(0.66, 0.8),
                color='#8a4a0f', fontsize=8.5, fontweight='bold',
                bbox=dict(boxstyle='round,pad=0.25', fc='white', ec=ORANGE),
                arrowprops=dict(arrowstyle='->', color=ORANGE, lw=0.9))
    ax.text(0.5, 0.98, rf'Spike $(1,0,0)$: $\log_2 3\approx {spike:.4f}$',
            ha='center', va='bottom', color=NAVY, fontsize=8.5)
    ax.text(0.5, -0.1, r'Min $(0,\frac{1}{2},\frac{1}{2})$: '
            rf'$c_3\approx {c3:.4f}$', ha='center', va='top', color=RED,
            fontsize=8.5, fontweight='bold')
    ax.set_aspect('equal')
    ax.set_xlim(-0.05, 1.12)
    ax.set_ylim(-0.2, 1.1)
    ax.axis('off')
    cb = fig.colorbar(cs, ax=ax, fraction=0.05, pad=0.02)
    cb.set_ticks([c3, 1.25, 4 / 3, 1.45, spike])
    cb.set_ticklabels(['1.17', '1.25', '1.33', '1.45', '1.58'])
    cb.ax.tick_params(labelsize=8)
    cb.set_label(r'$R_3(x)$')
    ax.set_title(r'(a) Simplex landscape of $F_3(x)/G_3(x)$', fontsize=10)

    eps = np.logspace(-4, np.log10(0.25), 40)
    styles = {3: ('-', NAVY), 4: ('--', TEAL), 5: ('-.', ORANGE),
              8: (':', RED)}
    for m, (ls, col) in styles.items():
        cmd = cp.d_cm(m)
        ex = [float(cp.d_binary_channel_ratio(m, Decimal(float(e)))[2] - cmd)
              for e in eps]
        bx.loglog(eps, ex, ls, color=col, lw=2.0, label=f'$m={m}$')
    bx.loglog(eps, 3 * eps / np.log(2), ':', color=GRAY, lw=1.3,
              label=r'Upper bound $\frac{3}{\ln 2}\varepsilon$')
    bx.set_xlabel(r'Channel parameter $\varepsilon$')
    bx.set_ylabel(r'Excess ratio $R_m(P^{(\varepsilon)})-c_m$')
    bx.set_title(r'(b) Binary channel: excess over $c_m$', fontsize=10)
    bx.set_ylim(1e-8, 5)
    leg = bx.legend(loc='lower right', fontsize=7, framealpha=1.0, ncol=2)
    leg.get_frame().set_facecolor('white')
    fig.tight_layout(w_pad=1.2)
    fig.savefig(outfile, dpi=DPI)
    plt.close(fig)


def main():
    vals = load_values()
    hero(vals, FIGDIR / 'hero_jsd_lower_bound.png')
    fig_loo(vals, FIGDIR / 'fig_loo_concave_convex.png')
    fig_sharpness(vals, FIGDIR / 'fig_sharpness_landscape.png')
    for name in ('hero_jsd_lower_bound', 'fig_loo_concave_convex',
                 'fig_sharpness_landscape'):
        print(FIGDIR / f'{name}.png')


if __name__ == '__main__':
    main()
