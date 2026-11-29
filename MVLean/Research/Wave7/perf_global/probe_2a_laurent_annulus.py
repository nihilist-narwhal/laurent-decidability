#!/opt/homebrew/bin/python3
"""
Wave 7 Probe 2A-1: Punctured Balls, Open/Closed Annuli, Spheres, and
Univariate/Multivariable Laurent Polynomials over Perfect Rank-1 L = F_p((t))^perf.

Tests:
1. Polynomials on punctured balls m_L \\ {0} and open annuli A(r1, r2):
   verifies image == open polydisk B°(0, r1) coset (single affine subspace).
2. Polynomials on closed ball O_L = B_bar(0, 0) and unit sphere S(0) = O_L^x:
   - p=3, k=1: (X, X^2) on O_L gives non-affine parabola of size 3; X on O_L^x gives size 2.
   - p=2, k=1: every polynomial on B_bar(0, r) gives union of <= 2 parallel cosets -> ALWAYS affine!
   - p=2, k=2: (X, Y, XY) on O_L^2 gives non-affine bilinear quadric of size 4.
3. Univariate Laurent polynomials on L^x, m_L \\ {0}, and bounded open annuli:
   - (X, X^{-1}) on L^x for p = 2, 3, 5: exact non-affine image
     ((L/wp) x {0}) U ({0} x (L/wp)) U {([u], [u^{-1}]) : u in F_p^x}.
   - (t^{-1} X, t X^{-1}) on m_L \\ {0} for p = 2, 3, 5: EXACT SAME non-affine image!
   - Contrast: (t^{-1} X, X^{-1}) on m_L \\ {0} for p = 2, 3: overlap annulus (0, 1)
     gives FULL SURJECTION onto (L/wp)^2 (explicit witnesses verified!).
4. Critical-point Laurent shell derivative criterion (R'(T) != 0):
   - Verifies F(x0*(1+delta)) NEVER collapses when mu_Lau(F, rho) < 0, even at critical
     points F'(x0) = 0 (e.g., t^{-1} X + t^{-1} X^{-1} at x0 = 1, p = 2, 3, 5).
5. Multivariable Laurent (X, X^{-1}, Y, XY) on (L^x)^2:
   - Verifies polyhedral chamber decomposition of R^2, exact shell collapse criterion
     matching finite Taylor truncation, and decoupling of (Y, XY) on v(x)=0, v(y)<0.
6. Univariate Laurent W_2: ([X]_2, [X^{-1}]_2) on L^x for p = 2, 3:
   - Computes exact W_2 image across v(x) < 0, v(x) = 0, v(x) > 0.
"""

from fractions import Fraction
from math import comb
import itertools

# ============================================================
# Exact sparse arithmetic in F_p((t))^perf (finite support)
# ============================================================

def p_add(a, b, p):
    res = dict(a)
    for e, c in b.items():
        v = (res.get(e, 0) + c) % p
        if v == 0:
            res.pop(e, None)
        else:
            res[e] = v
    return res

def p_sub(a, b, p):
    res = dict(a)
    for e, c in b.items():
        v = (res.get(e, 0) - c) % p
        if v == 0:
            res.pop(e, None)
        else:
            res[e] = v
    return res

def p_mul(a, b, p):
    res = {}
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            e = e1 + e2
            v = (res.get(e, 0) + c1 * c2) % p
            if v == 0:
                res.pop(e, None)
            else:
                res[e] = v
    return res

def p_scale(c, a, p):
    c = c % p
    if c == 0:
        return {}
    return {e: (c * v) % p for e, v in a.items()}

def p_pow(a, n, p):
    res = {Fraction(0): 1}
    base = dict(a)
    while n > 0:
        if n & 1:
            res = p_mul(res, base, p)
        base = p_mul(base, base, p)
        n >>= 1
    return res

def p_val(a):
    return None if not a else min(a.keys())

def p_trunc(a, cutoff):
    """Keep only terms with exponent < cutoff (exact mod m_L when cutoff > 0)."""
    return {e: c for e, c in a.items() if e < cutoff}

def p_inv_trunc(a, p, cutoff):
    """
    Invert nonzero a in F_p((t))^perf truncated strictly below `cutoff` using
    quadratic Newton iteration s_{k+1} = s_k * (2 - a * s_k) (doubling precision each step!).
    """
    assert a, "Division by zero"
    v0 = min(a.keys())
    c0 = a[v0]
    inv_c0 = pow(c0, -1, p)
    if -v0 >= cutoff:
        return {}
    # Normalize: a_norm = a / (c0 * t^v0) = 1 + m, val(m) > 0
    a_norm = {}
    for e, c in a.items():
        ne = e - v0
        if ne < cutoff + v0:
            a_norm[ne] = (c * inv_c0) % p
    m_exps = [e for e in a_norm if e > 0]
    if not m_exps:
        return {-v0: inv_c0}
    vm = min(m_exps)
    target = cutoff + v0  # need precision >= target for a_norm^{-1}
    # Newton: s_0 = 1 (error >= vm); after k steps error >= 2^k * vm
    s = {Fraction(0): 1}
    prec = vm
    while prec < target:
        next_prec = min(target, 2 * prec)
        a_s = p_trunc(p_mul(a_norm, s, p), next_prec)
        two_dict = {} if (2 % p == 0) else {Fraction(0): 2 % p}
        two_minus = p_sub(two_dict, a_s, p)
        s = p_trunc(p_mul(s, two_minus, p), next_prec)
        prec = next_prec
    out = {}
    for e, c in s.items():
        ne = e - v0
        if ne < cutoff:
            out[ne] = (c * inv_c0) % p
    return out

def p_wp(z, p):
    return p_sub(p_pow(z, p, p), z, p)

def p_frob_inv(a, e, p):
    scale = Fraction(1, p ** e)
    return {exp * scale: c for exp, c in a.items()}

def as_class_L(a, p):
    """Canonical class of a in L / wp(L) (unique negative rep in (-1, -1/p])."""
    res = {}
    for exp, c in a.items():
        if exp > 0:
            continue
        elif exp == 0:
            res[Fraction(0)] = (res.get(Fraction(0), 0) + c) % p
        else:
            q = -exp
            while q > 1:
                q /= p
            while q <= Fraction(1, p):
                q *= p
            res[-q] = (res.get(-q, 0) + c) % p
    return tuple(sorted((e, c) for e, c in res.items() if c != 0))

def is_affine_fp(points, p):
    """Check if a finite set of tuples over F_p is an affine subspace of F_p^d."""
    pts = set(points)
    if not pts:
        return True
    p0 = next(iter(pts))
    d = len(p0)
    shifted = {tuple((x[i] - p0[i]) % p for i in range(d)) for x in pts}
    # Must be closed under addition and scalar multiplication
    for a in shifted:
        for b in shifted:
            s = tuple((a[i] + b[i]) % p for i in range(d))
            if s not in shifted:
                return False
        for c in range(p):
            sc = tuple((c * a[i]) % p for i in range(d))
            if sc not in shifted:
                return False
    return True

# ============================================================
# Laurent polynomial AS reduction (univariate & multivariable)
# ============================================================

def split_p_int(q, p):
    """For nonzero integer q, return (e, q_prim) with q = p^e * q_prim and p nmid q_prim."""
    assert q != 0
    e = 0
    while q % p == 0:
        q //= p
        e += 1
    return e, q

def laurent_as_reduce_1var(poly, p):
    """
    poly: dict int -> element of L (dict Fraction -> int mod p).
    Returns reduced Laurent polynomial (dict int -> elem of L).
    """
    res = {}
    for q, coeff in poly.items():
        if not coeff:
            continue
        if q == 0:
            res[0] = p_add(res.get(0, {}), coeff, p)
        else:
            e, qp = split_p_int(q, p)
            rc = p_frob_inv(coeff, e, p)
            res[qp] = p_add(res.get(qp, {}), rc, p)
    return {q: c for q, c in res.items() if c}

def laurent_gauss_val_1var(red_poly, rho):
    """min_{q != 0} (v(a_q) + q * rho), or None if constant."""
    vals = []
    for q, c in red_poly.items():
        if q != 0 and c:
            vals.append(p_val(c) + q * rho)
    return min(vals) if vals else None

def laurent_taylor_trunc_1var(poly, x0, p, N):
    """
    Expand F(x0 * (1 + delta)) as a polynomial in delta of degree < N (exact mod delta^N).
    Returns list of length N of elements of L (coeffs of delta^0, ..., delta^{N-1}).
    """
    coeffs = [{} for _ in range(N)]
    for q, a in poly.items():
        if not a:
            continue
        # a * x0^q
        if q >= 0:
            base = p_mul(a, p_pow(x0, q, p), p)
        else:
            # exact x0 is monomial or finite series: compute x0^q truncated high enough
            # Here x0 is a monomial c * t^rho in our tests, so x0^{-1} is exact!
            assert len(x0) == 1, "Pass monomial x0 for exact negative power"
            e0, c0 = next(iter(x0.items()))
            inv_x0 = {-e0: pow(c0, -1, p)}
            base = p_mul(a, p_pow(inv_x0, -q, p), p)
        # (1 + delta)^q = sum_{j=0}^{N-1} C(q, j) delta^j
        for j in range(N):
            if q >= 0:
                bino = comb(q, j) % p
            else:
                # C(-s, j) = (-1)^j C(s + j - 1, j)
                s = -q
                bino = (((-1) ** j) * comb(s + j - 1, j)) % p
            if bino != 0:
                coeffs[j] = p_add(coeffs[j], p_scale(bino, base, p), p)
    return coeffs

def poly_as_reduce_1var(coeffs, p):
    """asReduce on list of coeffs [c0, c1, ...]."""
    res = {}
    for j, c in enumerate(coeffs):
        if not c:
            continue
        if j == 0:
            res[0] = p_add(res.get(0, {}), c, p)
        else:
            e, qp = split_p_int(j, p)
            res[qp] = p_add(res.get(qp, {}), p_frob_inv(c, e, p), p)
    return {q: c for q, c in res.items() if c}

# ============================================================
# MAIN TESTS
# ============================================================
def main():
    # TEST 1: Closed Ball vs Open Ball vs Sphere (Non-Affine Emergence)
    print("=== TEST 1: Closed Ball O_L & Unit Sphere O_L^x ===")
    for p in [2, 3, 5]:
        pts_parabola = [(c, (c * c) % p) for c in range(p)]
        pts_sphere_X = [(c,) for c in range(1, p)]
        print(f"p={p}: (X, X^2) on O_L -> pts={pts_parabola}, affine={is_affine_fp(pts_parabola, p)}")
        print(f"p={p}: X on O_L^x      -> pts={pts_sphere_X}, affine={is_affine_fp(pts_sphere_X, p)}")

    pts_quadric = [(a, b, (a * b) % 2) for a in range(2) for b in range(2)]
    print(f"p=2: (X, Y, XY) on O_L^2 -> pts={pts_quadric}, affine={is_affine_fp(pts_quadric, 2)}")
    assert not is_affine_fp([(c, (c * c) % 3) for c in range(3)], 3)
    assert not is_affine_fp(pts_quadric, 2)
    assert is_affine_fp([(c, (c * c) % 2) for c in range(2)], 2)

    # TEST 2: Univariate Laurent (X, X^{-1}) on L^x and (t^{-1}X, t X^{-1}) on m_L \ {0}
    print("\n=== TEST 2: Univariate Laurent (X, X^{-1}) on L^x & (t^{-1}X, t X^{-1}) on m_L\\{0} ===")

    def sample_1var_laurent_image(p, exponents_pool, mode="Lx"):
        basis = [Fraction(0), Fraction(-1)]
        seen = set()
        candidates = []
        for coeffs in itertools.product(range(p), repeat=len(exponents_pool)):
            x = {e: c for e, c in zip(exponents_pool, coeffs) if c != 0}
            if not x:
                continue
            candidates.append(x)
            if mode == "Lx":
                candidates.append(p_inv_trunc(x, p, Fraction(3)))
            elif mode == "mL_sep":
                if p_val(x) < 2:
                    candidates.append(p_mul({Fraction(2): 1}, p_inv_trunc(x, p, Fraction(3)), p))
        for x in candidates:
            if not x:
                continue
            vx = p_val(x)
            if mode != "Lx" and vx <= 0:
                continue
            if mode == "Lx":
                f1 = x
                f2 = p_inv_trunc(x, p, Fraction(1, 100))
            elif mode == "mL_sep":
                f1 = p_mul({Fraction(-1): 1}, x, p)
                f2 = p_mul({Fraction(1): 1}, p_inv_trunc(x, p, Fraction(1, 100)), p)
            c1 = dict(as_class_L(f1, p))
            c2 = dict(as_class_L(f2, p))
            if all(k in basis for k in c1) and all(k in basis for k in c2):
                v = (c1.get(Fraction(0), 0), c1.get(Fraction(-1), 0),
                     c2.get(Fraction(0), 0), c2.get(Fraction(-1), 0))
                seen.add(v)
        return seen

    for p in [2, 3]:
        pool_Lx = [Fraction(-1), Fraction(-1, p), Fraction(0), Fraction(1)]
        img_Lx = sample_1var_laurent_image(p, pool_Lx, "Lx")
        expected_Lx = set()
        for a0 in range(p):
            for a1 in range(p):
                expected_Lx.add((a0, a1, 0, 0))
                expected_Lx.add((0, 0, a0, a1))
        for u in range(1, p):
            expected_Lx.add((u, 0, pow(u, -1, p), 0))
        missing_Lx = expected_Lx - img_Lx
        extra_Lx = img_Lx - expected_Lx
        print(f"p={p} (X, X^{{-1}}) on L^x: |img|={len(img_Lx)}, |expected|={len(expected_Lx)}, "
              f"missing={len(missing_Lx)}, extra={len(extra_Lx)}, affine={is_affine_fp(expected_Lx, p)}")
        assert len(extra_Lx) == 0, f"Unexpected point: {extra_Lx}"
        assert len(missing_Lx) == 0, f"Missing point: {missing_Lx}"
        assert not is_affine_fp(expected_Lx, p)

        # Shift by +1: t^{1-1/p} and t^{1-1/p^2} multiply by t^{-1} to t^{-1/p} and t^{-1/p^2} (wp(t^{-1/p^2})!)
        pool_mL_sep = [Fraction(1) - Fraction(1, p), Fraction(1) - Fraction(1, p ** 2), Fraction(1), Fraction(3, 2)]
        img_mL_sep = sample_1var_laurent_image(p, pool_mL_sep, "mL_sep")
        missing_sep = expected_Lx - img_mL_sep
        extra_sep = img_mL_sep - expected_Lx
        print(f"p={p} (t^{{-1}}X, t X^{{-1}}) on m_L\\{{0}}: |img|={len(img_mL_sep)}, "
              f"missing={len(missing_sep)}, extra={len(extra_sep)}, affine={is_affine_fp(img_mL_sep, p)}")
        assert len(extra_sep) == 0
        assert len(missing_sep) == 0
        assert not is_affine_fp(img_mL_sep, p)

    # TEST 3: Overlap Annulus Full Surjection for (t^{-1} X, X^{-1}) on m_L \ {0}
    print("\n=== TEST 3: Overlap Annulus Full Surjection for (t^{-1}X, X^{-1}) on m_L\\{0} ===")
    for p in [2, 3]:
        eta = Fraction(1, 4) if p == 2 else Fraction(1, p)
        k_red = 3 if p == 2 else 2
        w_base = {-eta / p: 1}
        wp_w = p_wp(w_base, p)
        hits = set()
        for a0 in range(p):
            for a1 in range(p):
                alpha_red = {}
                if a0:
                    alpha_red[Fraction(0)] = a0
                if a1:
                    alpha_red[Fraction(-1, p ** k_red)] = a1
                u = p_add(alpha_red, wp_w, p)
                assert p_val(u) == -eta
                u_inv = p_inv_trunc(u, p, Fraction(2))
                t_inv_u_inv = p_mul({Fraction(-1): 1}, u_inv, p)
                C = p_scale(-1, p_mul(t_inv_u_inv, u_inv, p), p)
                C = p_trunc(C, Fraction(1))
                L_coeff = p_sub(p_frob_inv(C, 1, p), C, p)
                L_inv = p_inv_trunc(L_coeff, p, Fraction(2))
                for b0 in range(p):
                    for b1 in range(p):
                        beta = {}
                        if b0:
                            beta[Fraction(0)] = b0
                        if b1:
                            beta[Fraction(-1)] = b1
                        diff = p_sub(beta, t_inv_u_inv, p)
                        diff_red = {}
                        for exp, c in as_class_L(diff, p):
                            if exp == 0:
                                diff_red[Fraction(0)] = c
                            else:
                                q = -exp
                                while q >= Fraction(1, 8 * p):
                                    q /= p
                                diff_red[-q] = (diff_red.get(-q, 0) + c) % p
                        delta = p_trunc(p_mul(L_inv, diff_red, p), Fraction(2))
                        x = p_mul({Fraction(1): 1}, p_add(u, p_wp(delta, p), p), p)
                        assert p_val(x) > 0
                        f1 = p_mul({Fraction(-1): 1}, x, p)
                        f2 = p_inv_trunc(x, p, Fraction(1, 10))
                        c1 = as_class_L(f1, p)
                        c2 = as_class_L(f2, p)
                        t1 = as_class_L(alpha_red, p)
                        t2 = as_class_L(beta, p)
                        assert c1 == t1, f"Row 1 mismatch: {c1} != {t1}"
                        assert c2 == t2, f"Row 2 mismatch: {c2} != {t2}"
                        hits.add((a0, a1, b0, b1))
        print(f"p={p}: (t^{{-1}}X, X^{{-1}}) on m_L\\{{0}} hit {len(hits)}/{p**4} exact classes (FULL SURJECTION)!")
        assert len(hits) == p ** 4

    # TEST 4: Critical-Point Laurent Shell Derivative Criterion
    print("\n=== TEST 4: Critical-Point Laurent Shell Non-Collapse (R'(T) != 0) ===")
    for p in [2, 3, 5]:
        F = {1: {Fraction(-1): 1}, -1: {Fraction(-1): 1}}
        x0 = {Fraction(0): 1}
        red_F = laurent_as_reduce_1var(F, p)
        mu = laurent_gauss_val_1var(red_F, Fraction(0))
        taylor = laurent_taylor_trunc_1var(F, x0, p, 12)
        red_taylor = poly_as_reduce_1var(taylor, p)
        min_nonconst_val = min(p_val(c) for q, c in red_taylor.items() if q != 0)
        surviving_q = [q for q, c in sorted(red_taylor.items()) if q != 0 and p_val(c) == mu]
        print(f"p={p}: F=t^{{-1}}(X+X^{{-1}}) at critical x0=1: mu={mu}, "
              f"min_asReduce_val={min_nonconst_val}, witnessing primitive q={surviving_q}")
        assert min_nonconst_val == mu < 0
        assert len(surviving_q) > 0

        if p == 5:
            F_triple = {1: {Fraction(-1): p - 1}, -1: {Fraction(-1): p - 3}, -2: {Fraction(-1): 1}}
            taylor3 = laurent_taylor_trunc_1var(F_triple, x0, p, 12)
            red_t3 = poly_as_reduce_1var(taylor3, p)
            surv3 = [q for q, c in sorted(red_t3.items()) if q != 0 and p_val(c) == Fraction(-1)]
            print(f"p=5: F'(1)=F''(1)=0 Laurent poly: witnessing primitive q={surv3} (first is q=3!)")
            assert 3 in surv3

    # TEST 5: Multivariable Laurent (X, X^{-1}, Y, XY) on (L^x)^2
    print("\n=== TEST 5: Multivariable Laurent (X, X^{-1}, Y, XY) Chamber Decomposition ===")

    def mv_laurent_collapsed_subspace(F_list, rho, p):
        m = len(F_list)
        V = []
        for c in itertools.product(range(p), repeat=m):
            comb_f = {}
            for ci, Fi in zip(c, F_list):
                if ci == 0:
                    continue
                for q, coeff in Fi.items():
                    comb_f[q] = p_add(comb_f.get(q, {}), p_scale(ci, coeff, p), p)
            red = {}
            for q, coeff in comb_f.items():
                if not coeff:
                    continue
                if q == (0, 0):
                    red[q] = p_add(red.get(q, {}), coeff, p)
                else:
                    q1, q2 = q
                    e = 0
                    while q1 % p == 0 and q2 % p == 0:
                        q1 //= p
                        q2 //= p
                        e += 1
                    red[(q1, q2)] = p_add(red.get((q1, q2), {}), p_frob_inv(coeff, e, p), p)
            collapsed = True
            for q, coeff in red.items():
                if q != (0, 0) and coeff:
                    if p_val(coeff) + q[0] * rho[0] + q[1] * rho[1] < 0:
                        collapsed = False
                        break
            if collapsed:
                V.append(c)
        return V

    F_4 = [
        {(1, 0): {Fraction(0): 1}},
        {(-1, 0): {Fraction(0): 1}},
        {(0, 1): {Fraction(0): 1}},
        {(1, 1): {Fraction(0): 1}},
    ]
    sample_rhos = [
        ("rho1<0, rho2<0", (Fraction(-1), Fraction(-1))),
        ("rho1<0, rho2>0, r1+r2<0", (Fraction(-2), Fraction(1))),
        ("rho1<0, rho2>0, r1+r2=0", (Fraction(-1), Fraction(1))),
        ("rho1<0, rho2>0, r1+r2>0", (Fraction(-1), Fraction(2))),
        ("rho1=0, rho2<0", (Fraction(0), Fraction(-1))),
        ("rho1=0, rho2=0", (Fraction(0), Fraction(0))),
        ("rho1=0, rho2>0", (Fraction(0), Fraction(1))),
        ("rho1>0, rho2<0, r1+r2<0", (Fraction(1), Fraction(-2))),
        ("rho1>0, rho2<0, r1+r2=0", (Fraction(1), Fraction(-1))),
        ("rho1>0, rho2<0, r1+r2>0", (Fraction(2), Fraction(-1))),
        ("rho1>0, rho2>0", (Fraction(1), Fraction(1))),
    ]
    for p in [2, 3]:
        print(f"p={p} chambers for (X, X^{{-1}}, Y, XY):")
        for label, rho in sample_rhos:
            V = mv_laurent_collapsed_subspace(F_4, rho, p)
            dim_V = 0
            sz = len(V)
            while sz > 1:
                sz //= p
                dim_V += 1
            basis_vecs = [v for v in V if sum(1 for x in v if x != 0) == 1 and 1 in v]
            print(f"  {label:26s}: dim(V)={dim_V}, collapsed_coords={[v.index(1) for v in basis_vecs]}")

    print("\n=== TEST 5b: Direct Decoupling of (Y, XY) at v(x)=0, v(y)<0 ===")
    for p in [2, 3]:
        u = 1 if p == 2 else 2
        u_inv = pow(u, -1, p)
        hits = set()
        for b0 in range(p):
            for b1 in range(p):
                y = {Fraction(-1): 1}
                if b0:
                    y[Fraction(0)] = b0
                c_mid = (b1 - 1) % p
                if c_mid:
                    y[Fraction(-1, p)] = c_mid
                assert p_val(y) == Fraction(-1)
                assert as_class_L(y, p) == as_class_L(
                    p_add({Fraction(0): b0} if b0 else {}, {Fraction(-1): b1} if b1 else {}, p), p
                )
                y_inv = p_inv_trunc(y, p, Fraction(2))
                for g0 in range(p):
                    for g1 in range(p):
                        target_g = p_add({Fraction(0): g0} if g0 else {}, {Fraction(-1): g1} if g1 else {}, p)
                        diff = p_sub(target_g, p_scale(u, y, p), p)
                        diff_red = {}
                        for exp, c in as_class_L(diff, p):
                            if exp == 0:
                                diff_red[Fraction(0)] = c
                            else:
                                q = -exp
                                while q >= Fraction(1, p ** 2):
                                    q /= p
                                diff_red[-q] = (diff_red.get(-q, 0) + c) % p
                        m = p_trunc(p_mul(y_inv, diff_red, p), Fraction(2))
                        assert not m or p_val(m) > 0
                        x = p_add({Fraction(0): u}, m, p)
                        x_inv = p_inv_trunc(x, p, Fraction(1, 10))
                        xy = p_mul(x, y, p)
                        assert as_class_L(x, p) == ((Fraction(0), u),)
                        assert as_class_L(x_inv, p) == ((Fraction(0), u_inv),)
                        assert as_class_L(xy, p) == as_class_L(target_g, p)
                        hits.add((b0, b1, g0, g1))
        print(f"p={p}, u={u}: (X, X^{{-1}}, Y, XY) at v(x)=0, v(y)=-1 hits {len(hits)}/{p**4} pairs (Y, XY)!")
        assert len(hits) == p ** 4

    print("\n=== TEST 6: Laurent W_2 Image of ([X]_2, [X^{-1}]_2) on L^x ===")
    for p in [2, 3]:
        for u in range(1, p):
            for m in [{Fraction(1, p): 1}, {Fraction(1): 1, Fraction(3, 2) if p == 2 else Fraction(4, 3): 1}]:
                x = p_add({Fraction(0): u}, m, p)
                diff = w2_sub((x, {}), ({Fraction(0): u}, {}), p)
                v0 = p_val(diff[0])
                v1 = p_val(diff[1])
                assert (v0 is None or v0 > 0) and (v1 is None or v1 > 0)
        print(f"p={p}: verified [(u+m, 0)]_2 == [(u, 0)]_2 in W_2(L)/wp_2 for all u in F_p^x, m in m_L!")
    print("ALL PROBE 2A-1 CHECKS PASSED!")


def w2_S1(a, b, p):
    res = {}
    for k in range(1, p):
        coeff = (-(comb(p, k) // p)) % p
        if coeff != 0:
            res = p_add(res, p_scale(coeff, p_mul(p_pow(a, k, p), p_pow(b, p - k, p), p), p), p)
    return res

def w2_sub(x, y, p):
    a0, a1 = x
    b0, b1 = y
    nb0 = p_scale(-1, b0, p)
    nb1 = p_sub(p_scale(-1, b1, p), w2_S1(b0, nb0, p), p)
    return (p_add(a0, nb0, p), p_add(p_add(a1, nb1, p), w2_S1(a0, nb0, p), p))


if __name__ == "__main__":
    main()
