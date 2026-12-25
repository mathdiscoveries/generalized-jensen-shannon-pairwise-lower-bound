"""Hermetic exact computation and numerical verification script for the
sharp generalized vs. average pairwise Jensen-Shannon lower bound.
"""

# Standard Library
from decimal import Decimal, getcontext
from fractions import Fraction
import math
import random

# First Party
from ouropen_emit import Emitter

getcontext().prec = 60

LN2 = Decimal(2).ln()


def d_xlogx(u: Decimal) -> Decimal:
    """Return u * ln(u) with convention 0 * ln(0) = 0."""
    if u == 0:
        return Decimal(0)
    return u * u.ln()


def d_gjs_coord(xs: list[Decimal]) -> Decimal:
    """Coordinate contribution F_m(x) to generalized JSD (in nats)."""
    m = Decimal(len(xs))
    mean = sum(xs, Decimal(0)) / m
    return sum((d_xlogx(v) for v in xs), Decimal(0)) / m - d_xlogx(mean)


def d_avg_pair_coord(xs: list[Decimal]) -> Decimal:
    """Coordinate contribution G_m(x) to average pairwise JSD (in nats)."""
    m = len(xs)
    total = Decimal(0)
    half = Decimal('0.5')
    for i in range(m):
        for j in range(i + 1, m):
            a, b = xs[i], xs[j]
            total += half * (d_xlogx(a) + d_xlogx(b)) - d_xlogx(half * (a + b))
    return total / Decimal(m * (m - 1) // 2)


def d_cm(m: int) -> Decimal:
    """Sharp constant c_m = (m - 1) * log_2(m / (m - 1))."""
    dm = Decimal(m)
    return (dm - 1) * (dm / (dm - 1)).ln() / LN2


def d_hilbert_edge_ceiling(m: int) -> Decimal:
    """Upper ceiling r_m^edge on any constant obtainable via Hilbert embedding
    of sqrt(JS) through the mixture mean P_bar, evaluated at e = (0, 1, ..., 1).
    """
    xs = [Decimal(0)] + [Decimal(1)] * (m - 1)
    dm = Decimal(m)
    mean = (dm - 1) / dm
    half = Decimal('0.5')
    js_to_mean = Decimal(0)
    for v in xs:
        js_to_mean += half * (d_xlogx(v) + d_xlogx(mean)) - d_xlogx(half * (v + mean))
    return (dm - 1) * d_gjs_coord(xs) / (Decimal(2) * js_to_mean)


def d_binary_channel_ratio(m: int, eps: Decimal) -> tuple[Decimal, Decimal, Decimal]:
    """Compute (gjsDist, avgPairJSDist, ratio) on binary channel
    P_0 = (1, 0), P_i = (1 - eps, eps) for 1 <= i <= m - 1.
    """
    col0 = [Decimal(1)] + [Decimal(1) - eps] * (m - 1)
    col1 = [Decimal(0)] + [eps] * (m - 1)
    gjs = d_gjs_coord(col0) + d_gjs_coord(col1)
    avg = d_avg_pair_coord(col0) + d_avg_pair_coord(col1)
    return gjs, avg, gjs / avg


def d_loo_f(n: int, c_n: Decimal, c_np1: Decimal, u: Decimal) -> Decimal:
    """Univariate leave-one-out function f_n(u) on [0, n + 1]."""
    dn = Decimal(n)
    return (c_n - c_np1) * d_xlogx(u) + c_np1 * d_xlogx((dn + 1 - u) / dn)


def d_loo_g(n: int, c_n: Decimal, c_np1: Decimal, a: Decimal) -> Decimal:
    """One-parameter boundary slice g_n(a) = f_n(a) + n * f_n((n + 1 - a) / n)."""
    dn = Decimal(n)
    return d_loo_f(n, c_n, c_np1, a) + dn * d_loo_f(n, c_n, c_np1, (dn + 1 - a) / dn)


def f_xlogx(u: float) -> float:
    return 0.0 if u <= 0.0 else u * math.log(u)


def f_ratio(xs: list[float]) -> float:
    m = len(xs)
    mean = sum(xs) / m
    gjs = sum(f_xlogx(v) for v in xs) / m - f_xlogx(mean)
    pair = 0.0
    for i in range(m):
        xi = xs[i]
        fxi = f_xlogx(xi)
        for j in range(i + 1, m):
            xj = xs[j]
            pair += 0.5 * (fxi + f_xlogx(xj)) - f_xlogx(0.5 * (xi + xj))
    avg = pair / (m * (m - 1) / 2.0)
    return gjs / avg


def fmt6(x: Decimal) -> str:
    return f'{x:.6f}'


def fmt4(x: Decimal) -> str:
    return f'{x:.4f}'


def box1_verification() -> None:
    """Verbatim independent standard-library verification snippet (Box 1)."""
    phi = lambda u: 0 if u == 0 else u * math.log(u)
    F = lambda x: sum(map(phi, x))/len(x) - phi(sum(x)/len(x))
    G = lambda x: sum(0.5*(phi(a)+phi(b)) - phi(0.5*(a+b))
                      for a in x for b in x) / (len(x)*(len(x)-1))
    c3 = 2 * math.log(3 / 2) / math.log(2)
    e = [0, 1, 1]
    assert abs(F(e) - c3 * G(e)) < 1e-12
    assert abs(G(e) - math.log(2) / 3) < 1e-12
    assert F(e) < (4 / 3) * G(e)          # local quadratic fails
    C = c3 + 0.01
    eps = min(0.5, (C - c3) * math.log(2) / (2 * 3))
    assert F([1, 1-eps, 1-eps]) + F([0, eps, eps]) < C * (
           G([1, 1-eps, 1-eps]) + G([0, eps, eps]))


def main() -> None:
    box1_verification()
    e = Emitter()

    # 1. Exact constant table and benchmark comparisons.
    c_inf = Decimal(1) / LN2
    e.emit('c_inf', fmt6(c_inf), note='Asymptotic limit 1 / ln 2 of c_m as m -> infinity')

    table_ms = {2, 3, 4, 5, 8, 16, 40, 100}
    bench_ms = [2, 3, 4, 5, 8, 10, 16, 40, 100]
    for m in bench_ms:
        cm = d_cm(m)
        qm = Fraction(2 * (m - 1), m)
        qm_dec = Decimal(qm.numerator) / Decimal(qm.denominator)
        spike_ratio = Decimal(m).ln() / LN2
        if m == 2:
            e.check('c2_exact_one', abs(cm - Decimal(1)) < Decimal('1e-50'))
            e.emit('c_m2', '1', note='Exact constant c_2 = 1')
        else:
            rm_edge = d_hilbert_edge_ceiling(m)
            e.check(f'ordering_m{m}', Decimal(1) < rm_edge < cm < qm_dec and cm < c_inf)
            if m in table_ms:
                e.emit(f'c_m{m}', fmt6(cm), note=f'Sharp lower bound constant c_{m}')
                e.emit(f'q_m{m}', fmt6(qm_dec), note=f'Local quadratic / chi-squared ratio 2({m}-1)/{m}')
                e.emit(f'r_edge_m{m}', fmt6(rm_edge), note=f'Hilbert-embedding edge ceiling at m = {m}')
                e.emit(f'spike_m{m}', fmt6(spike_ratio), note=f'Spike ratio log_2({m}) at (1, 0, ..., 0)')

    # 2. Exact coordinate sharpness at e = (0, 1, ..., 1) for m in bench_ms (m >= 3).
    max_coord_err = Decimal(0)
    for m in [3, 4, 5, 8, 16, 40, 100]:
        edge = [Decimal(0)] + [Decimal(1)] * (m - 1)
        gjs_e = d_gjs_coord(edge)
        avg_e = d_avg_pair_coord(edge)
        target_avg = LN2 / Decimal(m)
        cm = d_cm(m)
        err1 = abs(gjs_e - cm * avg_e)
        err2 = abs(avg_e - target_avg)
        max_coord_err = max(max_coord_err, err1, err2)
        if m == 3:
            e.emit('edge_m3_gjs', fmt6(gjs_e), note='gjsCoord(3, (0, 1, 1)) = (2/3) ln(3/2)')
            e.emit('edge_m3_avg', fmt6(avg_e), note='avgPairJSCoord(3, (0, 1, 1)) = (ln 2)/3')
    e.check('coord_sharpness_exact', max_coord_err < Decimal('1e-50'))

    # 3. Binary channel sharpness witness P^(eps) at m = 3 and m = 5.
    for tag, eps_str in [('e1', '0.1'), ('e2', '0.01'), ('e3', '0.001'), ('e4', '0.0001')]:
        eps = Decimal(eps_str)
        gjs_p, avg_p, ratio_p = d_binary_channel_ratio(3, eps)
        e.emit(f'bin_m3_gap_{tag}', fmt6(ratio_p - d_cm(3)), note=f'Excess ratio - c_3 at m = 3, eps = {eps_str}')
        e.check(f'bin_m3_above_cm_{tag}', ratio_p > d_cm(3))
        # Verify Lean quadratic upper bound gjsCoord(1, 1-eps, ..., 1-eps) <= eps^2.
        col0_gjs = d_gjs_coord([Decimal(1), Decimal(1) - eps, Decimal(1) - eps])
        e.check(f'near_one_quad_ub_{tag}', col0_gjs <= eps * eps)

    # Leading-order slope of the binary-channel excess: ratio - c_m equals
    # ((m - 1)/(2m) - c_m/4) eps / ln 2 + O(eps^2); positive since c_m < q_m.
    slope3 = (Decimal(2) / 6 - d_cm(3) / 4) / LN2
    e.emit('bin_m3_slope', fmt6(slope3),
           note='((m - 1)/(2m) - c_m/4)/ln 2 at m = 3')
    eps = Decimal('1e-6')
    gap = d_binary_channel_ratio(3, eps)[2] - d_cm(3)
    e.check('bin_m3_slope_matches', abs(gap / eps - slope3) < Decimal('1e-6'))
    for m in range(3, 41):
        e.check(f'bin_slope_pos_m{m}',
                Decimal(m - 1) / (2 * m) - d_cm(m) / 4 > 0)

    # Off-diagonal uniform channel P_i(y) = 1_{i != y}/(m - 1) at k = m:
    # every column is a permutation of (0, 1, ..., 1)/(m - 1), so the ratio
    # equals c_m exactly, with avg pairwise JS = (ln 2)/(m - 1).
    for m in range(3, 9):
        cols = [[Decimal(0) if i == y else Decimal(1) / (m - 1)
                 for i in range(m)] for y in range(m)]
        gjs = sum(d_gjs_coord(c) for c in cols)
        avg = sum(d_avg_pair_coord(c) for c in cols)
        e.check(f'offdiag_avg_m{m}', abs(avg - LN2 / (m - 1)) < Decimal('1e-50'))
        e.check(f'offdiag_equality_m{m}', abs(gjs / avg - d_cm(m)) < Decimal('1e-50'))

    # Verify explicit Lean witness eps* = min(1/2, (C - c_m) * ln(2) / (2m)) for C = c_m + 0.01.
    delta_c = Decimal('0.01')
    for m in [3, 5]:
        cm = d_cm(m)
        c_hi = cm + delta_c
        eps_star = min(Decimal('0.5'), delta_c * LN2 / Decimal(2 * m))
        gjs_w, avg_w, ratio_w = d_binary_channel_ratio(m, eps_star)
        e.check(f'lean_witness_beats_C_m{m}', gjs_w < c_hi * avg_w and cm * avg_w <= gjs_w)
        if m == 3:
            e.emit('witness_m3_c_hi', fmt6(c_hi), note='Target C = c_3 + 0.01 in distribution sharpness check')
            e.emit('witness_m3_eps', fmt6(eps_star), note='Explicit Lean witness eps* at m = 3, C = c_3 + 0.01')
            e.emit('witness_m3_ratio', fmt6(ratio_w), note='Achieved binary-channel ratio at eps*, m = 3')

    # Negative-mutation controls: quadratic constant q_m fails at edge e, and c_3 + 1e-3 fails on binary channel.
    for m in [3, 4, 5, 8]:
        edge = [Decimal(0)] + [Decimal(1)] * (m - 1)
        qm_dec = Decimal(2 * (m - 1)) / Decimal(m)
        e.check(f'neg_control_quad_fails_m{m}', d_gjs_coord(edge) < qm_dec * d_avg_pair_coord(edge))
    eps_small = Decimal('0.0001')
    gjs_s, avg_s, _ = d_binary_channel_ratio(3, eps_small)
    e.check('neg_control_c3_plus_1e3_fails', gjs_s < (d_cm(3) + Decimal('0.001')) * avg_s)

    # 4. Leave-one-out proof invariants: inflection t_n*, curvature ratio kappa_n, and slice g_n(a).
    for n in [2, 3, 4, 5, 10, 50]:
        c_n = d_cm(n)
        c_np1 = d_cm(n + 1)
        dn = Decimal(n)
        t_star = (c_np1 - c_n) * (dn * dn - 1) / c_n
        kappa = (c_np1 * (dn + 1) * (dn - 1)) / (c_n * dn * dn)
        e.check(f'loo_mono_n{n}', Decimal(0) < c_n < c_np1)
        e.check(f'loo_curv_n{n}', kappa < Decimal(1))
        e.check(f'loo_tstar_in_unit_n{n}', Decimal(0) < t_star < Decimal(1))
        g0 = d_loo_g(n, c_n, c_np1, Decimal(0))
        g1 = d_loo_g(n, c_n, c_np1, Decimal(1))
        gt = d_loo_g(n, c_n, c_np1, t_star)
        e.check(f'loo_g_endpoints_n{n}', abs(g0) < Decimal('1e-50') and abs(g1) < Decimal('1e-50') and gt > 0)
        # Fine grid nonnegativity check of g_n on [0, 1].
        min_g = min(d_loo_g(n, c_n, c_np1, Decimal(k) / Decimal(200)) for k in range(201))
        e.check(f'loo_g_grid_nonneg_n{n}', min_g >= Decimal('-1e-50'))
        if n in (2, 3, 4, 10):
            e.emit(f'tstar_n{n}', fmt6(t_star), note=f'Exact inflection root t_{n}* in (0, 1)')
        if n == 2:
            e.emit('kappa_n2', fmt6(kappa), note='Curvature ratio c_3 * 3 / (c_2 * 4) < 1 at n = 2')

    # 5. Deterministic seeded stress test over random nonnegative vectors (including boundary zeros).
    rng = random.Random(20261213)
    stress_ms = [3, 4, 5, 8, 16]
    per_m = 2000
    evaluated_total = 0
    for m in stress_ms:
        cm_f = float(d_cm(m))
        min_r = float('inf')
        max_r = 0.0
        for trial in range(per_m):
            if trial % 4 == 0:
                xs = [rng.random() ** rng.choice((1, 2, 4, 8)) for _ in range(m)]
                xs[0] = 0.0
            elif trial % 4 == 1:
                # Near-boundary perturbation around (0, 1, ..., 1).
                xs = [rng.random() * 0.05] + [1.0 + (rng.random() - 0.5) * 0.1 for _ in range(m - 1)]
            elif trial % 4 == 2:
                # Sparse multi-zero vectors.
                zeros = rng.randint(1, m - 1)
                xs = [0.0] * zeros + [rng.random() ** 2 + 1e-4 for _ in range(m - zeros)]
            else:
                xs = [rng.random() ** rng.choice((1, 3, 6)) for _ in range(m)]
            if max(xs) - min(xs) < 1e-12:
                continue
            r = f_ratio(xs)
            evaluated_total += 1
            if r < min_r:
                min_r = r
            if r > max_r:
                max_r = r
        e.check(f'stress_min_ge_cm_m{m}', min_r >= cm_f - 1e-12)
        e.check(f'stress_max_le_log2m_m{m}', max_r <= math.log2(m) + 1e-12)
        e.emit(f'stress_min_m{m}', f'{min_r:.6f}', note=f'Minimum sampled ratio over {per_m} random vectors at m = {m}')

    e.emit('stress_total_samples', evaluated_total, note='Total evaluated seeded random vectors across m in {3, 4, 5, 8, 16}')
    e.emit('stress_per_m', per_m, note='input_param: seeded random coordinate vectors checked per dimension m')

    e.save()


if __name__ == '__main__':
    main()
