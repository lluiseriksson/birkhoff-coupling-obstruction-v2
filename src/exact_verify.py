"""Zero-floating-point exact rational & symbolic verification suite for
ARR-2026-6M8PMVHTMH8YZ9ND v2:
  Blind to the Coupling: Algebraic Birkhoff Contraction, Cross-Ratio Gauge
  Classification, Strong-Coupling Saturation, and Multi-Step Projective Obstructions
  for Coupled Z_2 Transfer Kernels.

Strictly uses Python int, fractions.Fraction, and sympy exact algebra/Sturm
isolation — zero floats anywhere (audited by src/ast_zero_float_audit.py).
"""
from __future__ import annotations

import itertools
import json
import pathlib
from fractions import Fraction
import sympy as sp


def frac_to_dec_str(x: Fraction, digits: int = 6) -> str:
    """Exact decimal rounding of a Fraction using pure integer arithmetic."""
    neg = x < 0
    ax = -x if neg else x
    scale = 10 ** digits
    # Round half to even on exact integer quotient
    num = ax.numerator * scale
    den = ax.denominator
    q, r = divmod(num, den)
    twice_r = 2 * r
    if twice_r > den or (twice_r == den and (q % 2 == 1)):
        q += 1
    whole, frac_part = divmod(q, scale)
    sign = "-" if neg and q != 0 else ""
    return f"{sign}{whole}.{frac_part:0{digits}d}"


def spin_configs(L: int) -> list[tuple[int, ...]]:
    """All 2^L configurations in {+1, -1}^L ordered with (+1,...,+1) first, (-1,...,-1) last."""
    return list(itertools.product((1, -1), repeat=L))


def decoupled_kernel_matrix(L: int, a: Fraction, b: Fraction) -> list[list[Fraction]]:
    cfgs = spin_configs(L)
    mat: list[list[Fraction]] = []
    for s in cfgs:
        row: list[Fraction] = []
        for t in cfgs:
            val = Fraction(1)
            for si, ti in zip(s, t):
                val *= a if si == ti else b
            row.append(val)
        mat.append(row)
    return mat


def open_ising_weights(L: int, v: Fraction) -> list[Fraction]:
    """Exact rational weights w_gamma^{open}(sigma) = prod_{j=0}^{L-2} v^{sigma_j sigma_{j+1}}, v = exp(gamma)."""
    inv_v = Fraction(1) / v
    res: list[Fraction] = []
    for s in spin_configs(L):
        w = Fraction(1)
        for j in range(L - 1):
            w *= v if s[j] == s[j + 1] else inv_v
        res.append(w)
    return res


def periodic_ising_weights(L: int, v: Fraction) -> list[Fraction]:
    """Exact rational weights w_gamma^{per}(sigma) = prod_{j=0}^{L-1} v^{sigma_j sigma_{(j+1) mod L}}.
    Note: at L=2, periodic ring has 2 bonds (w = v^{2 s0 s1}), whereas open chain has 1 bond (w = v^{s0 s1}).
    """
    inv_v = Fraction(1) / v
    res: list[Fraction] = []
    for s in spin_configs(L):
        w = Fraction(1)
        for j in range(L):
            w *= v if s[j] == s[(j + 1) % L] else inv_v
        res.append(w)
    return res


def mat_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    return [
        [sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]


def diag_left_mul(w: list[Fraction], K: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[w[i] * K[i][j] for j in range(len(K))] for i in range(len(K))]


def max_cross_ratio(A: list[list[Fraction]]) -> Fraction:
    """Exact maximum projective cross-ratio Phi(A) = max_{i,j,k,l} (A_ik A_jl)/(A_il A_jk).
    Uses row-ratio simplification: Phi(A) = max_{i,j} (max_k A_ik/A_jk) / (min_l A_il/A_jl).
    """
    n = len(A)
    best = Fraction(1)
    for i in range(n):
        for j in range(n):
            ratios = [A[i][k] / A[j][k] for k in range(n)]
            span = max(ratios) / min(ratios)
            if span > best:
                best = span
    return best


def exact_real_eigenvalues_intervals(
    M_frac: list[list[Fraction]], prec_bits: int = 44
) -> list[tuple[Fraction, Fraction]]:
    """Compute exact rational isolating intervals [lo, hi] of width <= 2^(-prec_bits)
    for all real roots (with multiplicity) of the characteristic polynomial of M_frac,
    sorted in descending order, using exact SymPy Sturm real-root isolation.
    """
    n = len(M_frac)
    x = sp.Symbol("x")
    M_sp = sp.Matrix([[sp.Rational(val.numerator, val.denominator) for val in row] for row in M_frac])
    char_poly = sp.Poly(M_sp.charpoly(x).as_expr(), x, domain="QQ")
    eps = sp.Rational(1, 1 << prec_bits)
    raw = sp.intervals(char_poly, eps=eps)
    out: list[tuple[Fraction, Fraction]] = []
    for (lo_sp, hi_sp), mult in raw:
        lo_r = sp.Rational(lo_sp)
        hi_r = sp.Rational(hi_sp)
        lo_f = Fraction(int(lo_r.p), int(lo_r.q))
        hi_f = Fraction(int(hi_r.p), int(hi_r.q))
        for _ in range(mult):
            out.append((lo_f, hi_f))
    out.sort(key=lambda iv: iv[0], reverse=True)
    return out


def sqrt_rat_interval(x: Fraction, prec_bits: int = 44) -> tuple[Fraction, Fraction]:
    """Exact rational interval [lo, hi] containing sqrt(x) with hi - lo <= 2^(-prec_bits),
    using pure integer Newton/bisection with zero floats."""
    assert x > 0
    if x == 1:
        return (Fraction(1), Fraction(1))
    lo = Fraction(0) if x < 1 else Fraction(1)
    hi = Fraction(1) if x < 1 else x
    tol = Fraction(1, 1 << prec_bits)
    while hi - lo > tol:
        mid = (lo + hi) / 2
        if mid * mid <= x:
            lo = mid
        else:
            hi = mid
    assert lo * lo <= x <= hi * hi
    return (lo, hi)


def birkhoff_kappa_interval(phi: Fraction, prec_bits: int = 44) -> tuple[Fraction, Fraction]:
    """Exact rational enclosure for kappa = (sqrt(phi) - 1) / (sqrt(phi) + 1)."""
    s_lo, s_hi = sqrt_rat_interval(phi, prec_bits)
    k_lo = (s_lo - 1) / (s_lo + 1)
    k_hi = (s_hi - 1) / (s_hi + 1)
    return (k_lo, k_hi)


# =========================================================================
# SUITE 1: Gauge classification & Algebraic Birkhoff-Bushell Contraction
# =========================================================================
def suite1_gauge_and_birkhoff() -> dict:
    q, s, t = sp.symbols("q s t")
    lhs = (q * s + 1) ** 2 * (1 + s**2 * t) * (1 + q**2 * t) - (q + s) ** 2 * (1 + q**2 * s**2 * t) * (1 + t)
    rhs = (q**2 - 1) * (s**2 - 1) * (q * s * t - 1) ** 2
    assert sp.expand(lhs - rhs) == 0, "Master SOS identity failed!"

    # Exact hyperbolic-tangent contraction identity
    r_prime = (q * s + 1) / (q + s)
    tau_diff = sp.simplify((r_prime - 1) / (r_prime + 1) - ((s - 1) / (s + 1)) * ((q - 1) / (q + 1)))
    assert tau_diff == 0, "Hyperbolic-tangent contraction identity failed!"

    # Converse gauge reconstruction test on a 4x4 positive rational kernel
    A = [
        [Fraction(3), Fraction(2), Fraction(5), Fraction(1)],
        [Fraction(7), Fraction(4), Fraction(3), Fraction(2)],
        [Fraction(2), Fraction(9), Fraction(4), Fraction(5)],
        [Fraction(6), Fraction(1), Fraction(7), Fraction(3)],
    ]
    u = [Fraction(2, 3), Fraction(5, 2), Fraction(7, 4), Fraction(11, 5)]
    v = [Fraction(3, 5), Fraction(1, 2), Fraction(9, 7), Fraction(4, 3)]
    B = [[u[i] * A[i][j] * v[j] for j in range(4)] for i in range(4)]

    # Verify cross-ratios match everywhere
    for i in range(4):
        for j in range(4):
            for k in range(4):
                for l in range(4):
                    crA = (A[i][k] * A[j][l]) / (A[i][l] * A[j][k])
                    crB = (B[i][k] * B[j][l]) / (B[i][l] * B[j][k])
                    assert crA == crB

    # Reconstruct u_hat, v_hat solely from A, B with basepoint x0 = 0
    u_hat = [B[i][0] / A[i][0] for i in range(4)]
    v_hat = [(B[0][j] * A[0][0]) / (A[0][j] * B[0][0]) for j in range(4)]
    for i in range(4):
        for j in range(4):
            assert B[i][j] == u_hat[i] * A[i][j] * v_hat[j]

    # Test algebraic Birkhoff contraction & sharpness on exact rational kernel
    K2 = decoupled_kernel_matrix(2, Fraction(2), Fraction(1, 2))
    phi_K2 = max_cross_ratio(K2)
    assert phi_K2 == Fraction(256)  # (4)^4 = 256, s = 16
    s_val = Fraction(16)
    x_vec = [Fraction(9), Fraction(4), Fraction(2), Fraction(1)]  # Omega(x, y) = 9, q = 3
    y_vec = [Fraction(1), Fraction(1), Fraction(1), Fraction(1)]
    q_val = Fraction(3)
    Ax = [sum(K2[i][j] * x_vec[j] for j in range(4)) for i in range(4)]
    Ay = [sum(K2[i][j] * y_vec[j] for j in range(4)) for i in range(4)]
    ratios = [Ax[i] / Ay[i] for i in range(4)]
    omega_img = max(ratios) / min(ratios)
    bound_img = ((q_val * s_val + 1) / (q_val + s_val)) ** 2
    assert omega_img <= bound_img

    # Sharpness witness approaching Phi(K2) = 256 as eps -> 0
    eps = Fraction(1, 100000)
    xe = [Fraction(1) + eps if r == 0 else eps for r in range(4)]
    ye = [Fraction(1) + eps if r == 3 else eps for r in range(4)]
    Axe = [sum(K2[i][j] * xe[j] for j in range(4)) for i in range(4)]
    Aye = [sum(K2[i][j] * ye[j] for j in range(4)) for i in range(4)]
    img_sharp = (Axe[0] * Aye[3]) / (Axe[3] * Aye[0])
    assert img_sharp > Fraction(255) and img_sharp < Fraction(256)

    return {
        "sos_identity_verified": True,
        "tanh_identity_verified": True,
        "gauge_converse_verified": True,
        "K2_phi": str(phi_K2),
        "birkhoff_image_omega": str(omega_img),
        "birkhoff_bound": str(bound_img),
        "sharpness_eps_1e5": frac_to_dec_str(img_sharp, 6),
    }


# =========================================================================
# SUITE 2: Single-step blindness, degeneration & Strong-Coupling Saturation
# =========================================================================
def suite2_single_step_and_saturation() -> dict:
    u = Fraction(2)  # exp(beta) = 2 -> beta = ln 2, r = tanh(beta) = 3/5
    a, b = u, Fraction(1) / u
    r = (a - b) / (a + b)
    assert r == Fraction(3, 5)
    rows = []
    for L in (1, 2, 3, 4):
        K = decoupled_kernel_matrix(L, a, b)
        w_open = open_ising_weights(L, Fraction(3))
        T = diag_left_mul(w_open, K)
        phi_K = max_cross_ratio(K)
        phi_T = max_cross_ratio(T)
        assert phi_K == phi_T == (a / b) ** (2 * L)
        kappa = (a**L - b**L) / (a**L + b**L)
        assert 1 - kappa == (2 * b**L) / (a**L + b**L)
        assert 1 - kappa <= 2 * (b / a) ** L
        if L >= 2:
            assert r < kappa

        # Strong-coupling saturation test with w_eps: 1 on {+, -}, eps = 1/1000 elsewhere
        eps = Fraction(1, 1000)
        cfgs = spin_configs(L)
        w_eps = [Fraction(1) if (s == (1,) * L or s == (-1,) * L) else eps for s in cfgs]
        T_eps = diag_left_mul(w_eps, K)
        ivs = exact_real_eigenvalues_intervals(T_eps, prec_bits=40)
        lam1_lo, lam1_hi = ivs[0]
        lam2_lo, lam2_hi = ivs[1]
        rho_lo = lam2_lo / lam1_hi
        rho_hi = lam2_hi / lam1_lo
        sat_lower = (a**L - b**L) / (a**L + b**L + eps * (a + b) ** L)
        assert sat_lower <= rho_lo <= rho_hi <= kappa
        rows.append({
            "L": L,
            "phi_exact": str(phi_K),
            "kappa_exact": str(kappa),
            "kappa_dec": frac_to_dec_str(kappa, 6),
            "sat_lower_dec": frac_to_dec_str(sat_lower, 6),
            "rho_weps_dec": frac_to_dec_str((rho_lo + rho_hi) / 2, 6),
            "exp_gap_upper_dec": frac_to_dec_str(2 * (b / a) ** L, 6),
        })
    return {"u": str(u), "r_decoupled": str(r), "rows": rows}


# =========================================================================
# SUITE 3: Multi-Step Decoupled Blocking Wall
# =========================================================================
def suite3_multistep_blocking_wall() -> dict:
    a, b = Fraction(2), Fraction(1, 2)
    r = (a - b) / (a + b)  # 3/5
    # Verify exact m-th power of k_{a,b} for m = 1..6
    k1 = decoupled_kernel_matrix(1, a, b)
    km_mat = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    for m in range(1, 7):
        km_mat = mat_mul(km_mat, k1)
        am = ((a + b) ** m + (a - b) ** m) / 2
        bm = ((a + b) ** m - (a - b) ** m) / 2
        assert km_mat == [[am, bm], [bm, am]]
        assert am / bm == (1 + r**m) / (1 - r**m)

    # Table of kappa(K_L^m) vs exact r^m and minimum m for kappa <= 1/2 (c = 3)
    blocking_rows = []
    for L in (1, 2, 4, 8, 16, 32, 64):
        m_min = 1
        while True:
            rm = r**m_min
            km_val = ((1 + rm) ** L - (1 - rm) ** L) / ((1 + rm) ** L + (1 - rm) ** L)
            assert km_val >= (L * rm) / (1 + L * rm)
            assert 1 - km_val <= 2 * ((1 - rm) / (1 + rm)) ** L
            if km_val <= Fraction(1, 2):
                # Necessary condition from Theorem 21: 2 L r^m <= c - 1 = 2  => L r^m <= 1
                assert L * rm <= 1
                break
            m_min += 1
        # Record m=1, m=2, m=4 kappa values
        k_m = {}
        for m in (1, 2, 4):
            rm = r**m
            kv = ((1 + rm) ** L - (1 - rm) ** L) / ((1 + rm) ** L + (1 - rm) ** L)
            k_m[f"m{m}_dec"] = frac_to_dec_str(kv, 6)
        blocking_rows.append({
            "L": L,
            "m_min_for_half": m_min,
            **k_m,
        })
    return {"r": str(r), "r2": str(r**2), "r4": str(r**4), "blocking_rows": blocking_rows}


# =========================================================================
# SUITE 4: Step-2 Coupling Awakening & General-L Ferromagnetic Worsening
# =========================================================================
def suite4_step2_awakening() -> dict:
    a, b = Fraction(2), Fraction(1, 2)  # cosh(2 beta) = (4 + 1/4)/2 = 17/8, sinh(2 beta) = 15/8
    c2b = (a**2 + b**2) / (2 * a * b)
    s2b = (a**2 - b**2) / (2 * a * b)
    assert c2b == Fraction(17, 8) and s2b == Fraction(15, 8)

    # Check L=2 separation across antiferro (v=1/2), decoupled (v=1), ferro (v=2, v=3)
    l2_sep = []
    K2 = decoupled_kernel_matrix(2, a, b)
    phi_K2_sq = max_cross_ratio(mat_mul(K2, K2))
    assert phi_K2_sq == c2b**4
    for v in (Fraction(1, 3), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(3)):
        c_g = (v + Fraction(1) / v) / 2
        s_g = (v - Fraction(1) / v) / 2
        w = open_ising_weights(2, v)
        T = diag_left_mul(w, K2)
        T2 = mat_mul(T, T)
        antipodal = (T2[0][0] * T2[3][3]) / (T2[0][3] * T2[3][0])
        formula = (c2b**2 + (s_g / c_g) * s2b**2) ** 2
        assert antipodal == formula
        phi_T2 = max_cross_ratio(T2)
        if v < 1:
            assert antipodal < phi_K2_sq
        elif v == 1:
            assert antipodal == phi_K2_sq == phi_T2
        else:
            assert antipodal > phi_K2_sq
            assert phi_T2 >= antipodal > phi_K2_sq
        l2_sep.append({
            "v": str(v),
            "tanh_gamma": str(s_g / c_g),
            "R_T2_antipodal_dec": frac_to_dec_str(antipodal, 4),
            "Phi_T2_exact_dec": frac_to_dec_str(phi_T2, 4),
            "Phi_K2_sq_dec": frac_to_dec_str(phi_K2_sq, 4),
            "kappa_T2_dec": frac_to_dec_str(birkhoff_kappa_interval(phi_T2, 36)[0], 6),
        })

    # Check L = 2, 3, 4 ferromagnetic worsening (open AND periodic!) for v = 2
    v_ferro = Fraction(2)
    genL_rows = []
    for L in (2, 3, 4):
        KL = decoupled_kernel_matrix(L, a, b)
        phi_dec2 = c2b ** (2 * L)
        assert max_cross_ratio(mat_mul(KL, KL)) == phi_dec2

        for bc_name, w_fn in (("open", open_ising_weights), ("periodic", periodic_ising_weights)):
            w = w_fn(L, v_ferro)
            T = diag_left_mul(w, KL)
            T2 = mat_mul(T, T)
            last = (1 << L) - 1
            anti = (T2[0][0] * T2[last][last]) / (T2[0][last] * T2[last][0])
            # Cross-check antipodal expectation identity
            num_e = sum(w[i] * (KL[0][i] ** 2) for i in range(1 << L))
            den_e = ((a * b) ** L) * sum(w)
            assert anti == (num_e / den_e) ** 2
            assert anti > phi_dec2, f"Ferro worsening failed for L={L} {bc_name}"
            phi_T2 = max_cross_ratio(T2)
            assert phi_T2 >= anti
            k2_lo, k2_hi = birkhoff_kappa_interval(phi_T2, 36)
            k2_amort_lo, k2_amort_hi = sqrt_rat_interval(k2_lo, 36)
            genL_rows.append({
                "L": L,
                "bc": bc_name,
                "Phi_K_sq_dec": frac_to_dec_str(phi_dec2, 3),
                "R_T2_anti_dec": frac_to_dec_str(anti, 3),
                "Phi_T2_dec": frac_to_dec_str(phi_T2, 3),
                "kappa_T2_dec": frac_to_dec_str((k2_lo + k2_hi) / 2, 6),
                "sqrt_kappa_T2_dec": frac_to_dec_str((k2_amort_lo + k2_amort_hi) / 2, 6),
            })
    return {"c2b": str(c2b), "l2_separation": l2_sep, "genL_ferro_worsening": genL_rows}


# =========================================================================
# SUITE 5: Complete L = 2 Exact Spectral Resolution & Rational-Root Witness
# =========================================================================
def suite5_L2_complete_spectrum() -> dict:
    a, b, c, s = sp.symbols("a b c s", positive=True)
    A = (a + b) ** 2
    B = (a - b) ** 2
    C = a**2 - b**2
    # Construct 4x4 T2 in {++, +-, -+, --} ordering
    cfgs = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
    T2 = sp.Matrix(4, 4, lambda i, j: (c + s * cfgs[i][0] * cfgs[i][1]) *
                   (a if cfgs[i][0] == cfgs[j][0] else b) *
                   (a if cfgs[i][1] == cfgs[j][1] else b))
    x = sp.Symbol("x")
    cp = sp.factor(sp.expand(T2.charpoly(x).as_expr()).subs(s**2, c**2 - 1))
    even_factor = x**2 - (A + B) * c * x + A * B
    odd_factor = (x - C * (c + s)) * (x - C * (c - s))
    assert sp.expand(cp - sp.expand(even_factor * odd_factor).subs(s**2, c**2 - 1)) == 0

    # Exact rational witness: a = 2, b = 1 -> A = 9, B = 1, C = 3, A + B = 10, 4 A B = 36
    # Seek exact rational (c, s, D) with c^2 - s^2 = 1 and D^2 = 100 c^2 - 36!
    # Also verify general rational witness at u = 2 (a=2, b=1/2), v = 2 (c=5/4, s=3/4)
    # Wait: let's find an exact ALL-RATIONAL witness where BOTH c^2 - s^2 = 1 AND D in Q!
    # Check a = 3, b = 1: A = 16, B = 4, C = 8, A+B = 20, 4AB = 256 => D^2 = 400 c^2 - 256 = 16(25 c^2 - 16).
    # For c = 5/4, s = 3/4: 25*(25/16) - 16 = (625 - 256)/16 = 369/16.
    # For a = 2, b = 1: D^2 = 100 c^2 - 36 = 4(25 c^2 - 9). Let c = 5/3, s = 4/3 -> c^2 - s^2 = 1,
    # Wait: 25*(25/9) - 9 = (625 - 81)/9 = 544/9.
    # Take c = 13/12, s = 5/12 -> 25*(169/144) - 9 = (4225 - 1296)/144 = 2929/144.
    # What if we pick c = 5/3, s = 4/3 and solve (A+B)^2 * 25/9 - 4 A B = D^2?
    # Let a = 3, b = 1 (A=16, B=4) -> 400 * 25/9 - 256 = (10000 - 2304)/9 = 7696/9.
    # Actually let's search small integers a > b > 0 and Pythagorean c = (p^2+q^2)/(p^2-q^2), s = 2pq/(p^2-q^2)!
    rat_witness = None
    for a_i in range(2, 10):
        for b_i in range(1, a_i):
            A_i = (a_i + b_i) ** 2
            B_i = (a_i - b_i) ** 2
            for p_i in range(2, 10):
                for q_i in range(1, p_i):
                    c_q = Fraction(p_i * p_i + q_i * q_i, p_i * p_i - q_i * q_i)
                    s_q = Fraction(2 * p_i * q_i, p_i * p_i - q_i * q_i)
                    disc = (A_i + B_i) ** 2 * c_q * c_q - 4 * A_i * B_i
                    num_sq = sp.integer_nthroot(disc.numerator, 2)
                    den_sq = sp.integer_nthroot(disc.denominator, 2)
                    if num_sq[1] and den_sq[1]:
                        D_q = Fraction(num_sq[0], den_sq[0])
                        rat_witness = (Fraction(a_i), Fraction(b_i), c_q, s_q, D_q)
                        break
                if rat_witness:
                    break
            if rat_witness:
                break
        if rat_witness:
            break

    assert rat_witness is not None, "Expected an all-rational L=2 eigenpair witness!"
    aw, bw, cw, sw, Dw = rat_witness
    Aw, Bw, Cw = (aw + bw) ** 2, (aw - bw) ** 2, aw**2 - bw**2
    assert cw**2 - sw**2 == 1
    assert Dw**2 == (Aw + Bw) ** 2 * cw**2 - 4 * Aw * Bw
    lamP = ((Aw + Bw) * cw + Dw) / 2
    lamM = ((Aw + Bw) * cw - Dw) / 2
    muP = Cw * (cw + sw)
    muM = Cw * (cw - sw)
    assert 0 < lamM < muM < muP < lamP
    assert lamP * lamM == Cw**2 == muP * muM
    assert (aw - bw) / (aw + bw) < muP / lamP < (aw**2 - bw**2) / (aw**2 + bw**2)
    # Verify positivity of vP = (Bw*sw)*1 + (lamP - Aw*cw)*(s0*s1)
    vP_same = Bw * sw + (lamP - Aw * cw)
    vP_opp = Bw * sw - (lamP - Aw * cw)
    assert vP_same > 0 and vP_opp > 0

    return {
        "charpoly_factored_verified": True,
        "rational_witness": {
            "a": str(aw), "b": str(bw), "c": str(cw), "s": str(sw), "D": str(Dw),
            "lamP": str(lamP), "lamM": str(lamM), "muP": str(muP), "muM": str(muM),
            "vP_same": str(vP_same), "vP_opp": str(vP_opp),
            "rho2_exact": str(muP / lamP),
            "rho2_dec": frac_to_dec_str(muP / lamP, 6),
            "r_decoupled": str((aw - bw) / (aw + bw)),
            "kappa_T2": str((aw**2 - bw**2) / (aw**2 + bw**2)),
            "kappa_T2_dec": frac_to_dec_str((aw**2 - bw**2) / (aw**2 + bw**2), 6),
        },
    }


# =========================================================================
# SUITE 6: Exact Rational Benchmarks for L in {2, 3, 4} (Open vs. Periodic)
# =========================================================================
def suite6_L234_exact_benchmarks() -> dict:
    """Exact rational parameter grid spanning sub-KW (sinh 2b sinh 2g < 1),
    exact KW line (sinh 2b sinh 2g = 1), and super-KW (sinh 2b sinh 2g > 1),
    plus exact rational proxy of v1's benchmark (beta=0.8, gamma=1.2 -> u=22255/10000, v=33201/10000).
    """
    # Exact rational Boltzmann points (label, u=exp(beta), v=exp(gamma)):
    # Note: sinh(2 beta) = (u^2 - u^-2)/2, sinh(2 gamma) = (v^2 - v^-2)/2.
    # For u = 3/2: sinh(2b) = (9/4 - 4/9)/2 = 65/72.
    # For v = 3/2: sinh(2g) = 65/72 => product = 4225/5184 < 1 (disordered).
    # Exact KW self-dual point: u = 5/3 -> sinh(2b) = (25/9 - 9/25)/2 = 272/225;
    #   actually simpler: sinh(2b) = 1 iff u^2 = 1 + sqrt(2) (irrational),
    #   OR sinh(2b) = 3/4 (u^2 = 2, wait u^2 - u^-2 = 3/2 -> u^2 = 2? Check: (2 - 1/2)/2 = 3/4, u = sqrt(2))
    #   OR rational u = 3/2 -> sinh(2b) = 65/72; pick v = 2 -> sinh(2g) = 15/8 => prod = 975/576 = 325/192 > 1!
    #   AND exact rational KW=1 point? sinh(2b) = (u^4 - 1)/(2 u^2). Need (u^4 - 1)(v^4 - 1) = 4 u^2 v^2!
    #   Take u = 3/2 -> sinh(2b) = 65/72; u = 4/3 -> (256/81 - 81/256)/2 = 58975/41472;
    #   Grid with clean exact rationals:
    #     1) Disordered: u = 5/4, v = 5/4  (sinh 2b = 369/800, prod = 0.2127 < 1)
    #     2) Disordered-near-KW: u = 3/2, v = 3/2  (sinh 2b = 65/72, prod = 4225/5184 = 0.8150 < 1)
    #     3) Ordered: u = 3/2, v = 2  (sinh 2b = 65/72, sinh 2g = 15/8, prod = 325/192 = 1.6927 > 1)
    #     4) Strongly ordered (v1-matched point): u = 9/4 (beta ≈ 0.811), v = 10/3 (gamma ≈ 1.204)
    #        Wait: e^0.8 = 2.22554..., e^1.2 = 3.32011... Let's use u = 22255/10000 = 4451/2000?
    #        Even cleaner: use u = 9/4 (= 2.25, ln(9/4) = 0.8109) and v = 10/3 (= 3.3333, ln(10/3) = 1.2040)
    #        so ALL numbers are tiny clean exact fractions!
    grid = [
        ("disordered_weak", Fraction(5, 4), Fraction(5, 4)),
        ("disordered_mid", Fraction(3, 2), Fraction(3, 2)),
        ("ordered_mod", Fraction(3, 2), Fraction(2, 1)),
        ("ordered_strong", Fraction(9, 4), Fraction(10, 3)),
    ]
    benchmarks = []
    for label, u, v in grid:
        a, b = u, Fraction(1) / u
        s2b = (u**2 - Fraction(1) / (u**2)) / 2
        s2g = (v**2 - Fraction(1) / (v**2)) / 2
        kw_prod = s2b * s2g
        entry = {
            "label": label,
            "u": str(u),
            "v": str(v),
            "kw_prod_exact": str(kw_prod),
            "kw_prod_dec": frac_to_dec_str(kw_prod, 4),
            "r_decoupled_dec": frac_to_dec_str((a - b) / (a + b), 6),
            "cases": [],
        }
        for L in (2, 3, 4):
            KL = decoupled_kernel_matrix(L, a, b)
            kappa1 = (a**L - b**L) / (a**L + b**L)
            for bc_name, w_fn, eps_exp in (
                ("open", open_ising_weights, 2),
                ("periodic", periodic_ising_weights, 4 if L >= 2 else 2),
            ):
                w = w_fn(L, v)
                T = diag_left_mul(w, KL)
                ivs = exact_real_eigenvalues_intervals(T, prec_bits=40)
                lam1_lo, lam1_hi = ivs[0]
                lam2_lo, lam2_hi = ivs[1]
                rho_lo = lam2_lo / lam1_hi
                rho_hi = lam2_hi / lam1_lo
                assert rho_hi <= kappa1 + Fraction(1, 10**10)
                # Compute step-2 Birkhoff bound kappa(T^2) and amortized sqrt(kappa(T^2))
                T2 = mat_mul(T, T)
                phi_T2 = max_cross_ratio(T2)
                k2_lo, k2_hi = birkhoff_kappa_interval(phi_T2, 36)
                k2_am_lo, k2_am_hi = sqrt_rat_interval(k2_lo, 36)
                # Strong-coupling saturation lower bound from Theorem 18:
                # Rescaled weight has max 1 on {+, -} and <= v^(-2) (open) or v^(-4) (periodic, L>=2) elsewhere!
                # Check: at L=2 periodic, flip 1 spin breaks BOTH bonds (2 bonds of weight v -> v^-1, ratio v^-4!).
                eps_phys = Fraction(1) / (v**eps_exp)
                sat_lb = (a**L - b**L) / (a**L + b**L + eps_phys * (a + b) ** L)
                assert sat_lb <= rho_hi
                entry["cases"].append({
                    "L": L,
                    "bc": bc_name,
                    "rho_lo_dec": frac_to_dec_str(rho_lo, 6),
                    "rho_hi_dec": frac_to_dec_str(rho_hi, 6),
                    "rho_mid_dec": frac_to_dec_str((rho_lo + rho_hi) / 2, 6),
                    "kappa1_dec": frac_to_dec_str(kappa1, 6),
                    "sqrt_kappa2_dec": frac_to_dec_str((k2_am_lo + k2_am_hi) / 2, 6),
                    "sat_lb_dec": frac_to_dec_str(sat_lb, 6),
                })
        benchmarks.append(entry)
    return {"benchmarks": benchmarks}


def run_all() -> dict:
    results = {
        "suite1_gauge_and_birkhoff": suite1_gauge_and_birkhoff(),
        "suite2_single_step_and_saturation": suite2_single_step_and_saturation(),
        "suite3_multistep_blocking_wall": suite3_multistep_blocking_wall(),
        "suite4_step2_awakening": suite4_step2_awakening(),
        "suite5_L2_complete_spectrum": suite5_L2_complete_spectrum(),
        "suite6_L234_exact_benchmarks": suite6_L234_exact_benchmarks(),
    }
    out_path = pathlib.Path(__file__).resolve().parent.parent / "data" / "exact_tables.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    return results


if __name__ == "__main__":
    res = run_all()
    print("ALL 6 EXACT ZERO-FLOAT SUITES PASSED.")
    print("Rational L=2 witness:", json.dumps(res["suite5_L2_complete_spectrum"]["rational_witness"], indent=2))
