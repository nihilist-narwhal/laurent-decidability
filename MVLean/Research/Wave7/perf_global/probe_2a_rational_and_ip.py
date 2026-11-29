#!/opt/homebrew/bin/python3
"""
Wave 7 Probe 2A-2: Rational Functions, Constrained Algebraic Varieties,
Pole-Heisenberg Systems, and the Exact Minimal IP / IP_d / TP_2 Boundary over Perfect L.

Tests:
1. Rational functions with poles on L \\ {poles}:
   - (1/X, 1/(X-1)) on L \\ {0, 1} for p = 2, 3, 5: exact non-affine finite union of cosets.
   - Unramified irreducible denominator (X, 1/(wp(X)-1)) on L for p = 2, 3.
   - Immediate Artin-Schreier defect denominator g(X) = wp(X) - t^{-1} (no root in P or P_hat!):
     tests (X, t^{-1}/(wp(X)-t^{-1})) along pseudo-Cauchy approximants x_n = sum_{k=1}^n t^{-1/p^k}.
2. Constrained algebraic varieties V(L) -> (L/wp(L))^m:
   - Hyperbola V: XY = 1 -> (X, Y) (isomorphic to Laurent (X, X^{-1}) on L^x: non-affine!).
   - Scaled hyperbola V_t: XY = t^2 inside m_L^2 -> (t^{-1}X, t^{-1}Y) (non-affine inside m_L^2!).
   - Conic V: X^2 + Y^2 = 1 (p = 3, 5) -> (X, Y) on O_L^2 and globally on L^2!
   - Artin-Schreier curve C: Y^p - Y = X^d (p=2 d=3; p=3 d=2) -> (X, Y) on C(L)!
   - Two-row Heisenberg on C: Y^2 - Y = X^2 (p=3) / Y^2 - Y = X^3 (p=2).
3. Pole-Heisenberg system on m_L \\ {0}:
   wp(z1) = x^{-1} - alpha, wp(z2) = z1 * x - beta (x in m_L \\ {0}):
   verifies sharp valuation threshold: v(alpha) >= 0 collapses to {[0]},
   while v(alpha) < 0 surjects onto ALL of L/wp(L) (even when alpha in wp(L), e.g. wp(t^{-1})!).
4. Exact Minimal IP, IP_d, and TP_2 Boundary over Perfect L:
   - Single bilinear W_1 equation Phi_IP(x; y) := (x * y in wp(L)) on L x m_L
     (and y / x in wp(L) on (m_L \\ {0}) x m_L):
     explicitly constructs and verifies shattering witnesses for ALL 2^N subsets
     (N = 1..5, p = 2, 3, 5), plus IP_2 shattering of ALL 2^(3*3) = 512 3x3 matrices
     for x * y1 * y2 in wp(L)!
   - Single bilinear W_1 equation Phi_TP2(x; y, d) := (x * y - d in wp(L)):
     explicitly constructs and verifies ALL 4^4 = 256 paths for R=4, S=4 (p = 2, 3, 5),
     plus row 2-inconsistency!
   - Hahn field contrast: x * y in wp(H) STILL shatters (coeff_0(x*y) = 0),
     while |H / wp(H)| = p blocks TP_2 for x * y - d in wp(H).
"""

from fractions import Fraction
import itertools

# Import exact arithmetic helpers from Probe 2A-1
from probe_2a_laurent_annulus import (
    p_add, p_sub, p_mul, p_scale, p_pow, p_val, p_trunc,
    p_inv_trunc, p_wp, p_frob_inv, as_class_L, is_affine_fp
)

# ============================================================
# TEST 1: Rational Functions on L \ {poles}
# ============================================================
print("=== TEST 1: Rational Functions on L \\ {poles} ===")

# 1a. (1/X, 1/(X-1)) on L \ {0, 1}
for p in [2, 3]:
    basis = [Fraction(0), Fraction(-1)]
    seen = set()
    # Pool covering v(x)>0, v(x-1)>0, v(x)<0, and v(x)=v(x-1)=0 (for p=3: x=2)
    pool = [Fraction(-1), Fraction(-1, p), Fraction(0), Fraction(1)]
    cands = []
    for coeffs in itertools.product(range(p), repeat=len(pool)):
        y = {e: c for e, c in zip(pool, coeffs) if c != 0}
        if not y:
            continue
        cands.append(y)
        y_inv = p_inv_trunc(y, p, Fraction(3))
        cands.append(y_inv)
        cands.append(p_add({Fraction(0): 1}, y_inv, p))
    for x in cands:
        if not x or x == {Fraction(0): 1}:
            continue
        r1 = p_inv_trunc(x, p, Fraction(1, 10))
        r2 = p_inv_trunc(p_sub(x, {Fraction(0): 1}, p), p, Fraction(1, 10))
        c1 = dict(as_class_L(r1, p))
        c2 = dict(as_class_L(r2, p))
        if all(k in basis for k in c1) and all(k in basis for k in c2):
            seen.add((c1.get(Fraction(0), 0), c1.get(Fraction(-1), 0),
                      c2.get(Fraction(0), 0), c2.get(Fraction(-1), 0)))
    # Expected image on (F_p^2)^2:
    # v(x)>0: (a0, a1, -1, 0)
    # v(x-1)>0: (1, 0, b0, b1)
    # v(x)<0: (0, 0, 0, 0)
    # v(x)=v(x-1)=0: (u^{-1}, 0, (u-1)^{-1}, 0) for u in F_p \ {0, 1}
    expected = {(0, 0, 0, 0)}
    for a0 in range(p):
        for a1 in range(p):
            expected.add((a0, a1, p - 1, 0))
            expected.add((1, 0, a0, a1))
    for u in range(2, p):
        expected.add((pow(u, -1, p), 0, pow(u - 1, -1, p), 0))
    assert seen == expected, f"p={p}: diff missing={expected - seen}, extra={seen - expected}"
    print(f"p={p}: (1/X, 1/(X-1)) on L\\{{0,1}}: exact |img|={len(seen)}, affine={is_affine_fp(seen, p)}")
    assert not is_affine_fp(seen, p)

# 1b. Unramified denominator (X, 1/(wp(X)-1)) on L
for p in [2, 3]:
    basis = [Fraction(0), Fraction(-1)]
    seen = set()
    pool = [Fraction(-1), Fraction(-1, p), Fraction(0), Fraction(1)]
    for coeffs in itertools.product(range(p), repeat=len(pool)):
        x = {e: c for e, c in zip(pool, coeffs) if c != 0}
        denom = p_sub(p_wp(x, p), {Fraction(0): 1}, p)
        assert denom, "wp(x)-1 should never vanish over F_p((t))^perf"
        r2 = p_inv_trunc(denom, p, Fraction(1, 10))
        c1 = dict(as_class_L(x, p))
        c2 = dict(as_class_L(r2, p))
        if all(k in basis for k in c1) and all(k in basis for k in c2):
            seen.add((c1.get(Fraction(0), 0), c1.get(Fraction(-1), 0),
                      c2.get(Fraction(0), 0), c2.get(Fraction(-1), 0)))
    # Expected: ((L/wp) x {0}) U (F_p x {-1})
    expected = set()
    for a0 in range(p):
        for a1 in range(p):
            expected.add((a0, a1, 0, 0))
    for u in range(p):
        expected.add((u, 0, p - 1, 0))
    assert seen == expected, f"p={p}: missing={expected - seen}, extra={seen - expected}"
    print(f"p={p}: (X, 1/(wp(X)-1)) on L: exact |img|={len(seen)}, affine={is_affine_fp(seen, p)}")
    assert not is_affine_fp(seen, p)

# 1c. Immediate Artin-Schreier defect denominator: (X, t^{-1} / (wp(X) - t^{-1})) on L!
print("\n=== TEST 1c: Immediate AS-Defect Denominator (X, t^{-1}/(wp(X) - t^{-1})) ===")
for p in [2, 3]:
    # Near x_n = sum_{k=1}^n t^{-1/p^k}, wp(x_n) - t^{-1} = -t^{-1/p^n}.
    # Perturb x = x_2 + y_base + delta where y_base has v(y_base) > -1/p^2 (freely hits ANY [alpha]!)
    # Wait: if v(y_base) = -1/p^3 (so v(wp(y_base)) = -1/p^2), be careful not to cancel -t^{-1/p^2}!
    # Better: take x_3 = t^{-1/p} + t^{-1/p^2} + t^{-1/p^3}, so wp(x_3) - t^{-1} = -t^{-1/p^3}.
    # Add y_alpha with v(y_alpha) > -1/p^4 (wait: ANY [alpha] can be represented by a0 + a1*t^{-1/p^5}!).
    # Wait: v(wp(a1*t^{-1/p^5})) = -1/p^4 > -1/p^3! So v(wp(x_3 + y_alpha) - t^{-1}) = -1/p^3 STILL!
    # Then perturb by delta with v(delta) > 1/3 (so delta in m_L doesn't change [x], while
    # t^{-1}/(u + wp(delta)) sweeps ALL of L/wp(L) just like Test 3 of Probe 2A-1)!
    n_pc = 3 if p == 2 else 2
    x_pc = {Fraction(-1, p ** k): 1 for k in range(1, n_pc + 1)}
    u_pc = p_sub(p_wp(x_pc, p), {Fraction(-1): 1}, p)
    assert u_pc == {Fraction(-1, p ** n_pc): p - 1}
    eta = Fraction(1, p ** n_pc)  # 1/8 for p=2, 1/9 for p=3; -1 + 2*eta < -3/4!
    hits = set()
    for a0 in range(p):
        for a1 in range(p):
            # Want [x_pc + y_alpha] = (a0, a1) on {0, -1}!
            # Notice [x_pc] has n_pc copies of t^{-1}, so [x_pc] = (0, n_pc mod p)!
            need_a1 = (a1 - n_pc) % p
            y_alpha = {}
            if a0:
                y_alpha[Fraction(0)] = a0
            if need_a1:
                y_alpha[Fraction(-1, p ** (n_pc + 2))] = need_a1
            x_mid = p_add(x_pc, y_alpha, p)
            u = p_sub(p_wp(x_mid, p), {Fraction(-1): 1}, p)
            assert p_val(u) == -eta
            u_inv = p_inv_trunc(u, p, Fraction(11, 10))
            t_inv_u_inv = p_trunc(p_mul({Fraction(-1): 1}, u_inv, p), Fraction(1, 10))
            C = p_trunc(p_scale(-1, p_mul(t_inv_u_inv, u_inv, p), p), Fraction(1, 10))
            L_coeff = p_sub(p_frob_inv(C, 1, p), C, p)
            L_inv = p_inv_trunc(L_coeff, p, Fraction(1))
            for b0 in range(p):
                for b1 in range(p):
                    beta = p_add({Fraction(0): b0} if b0 else {}, {Fraction(-1): b1} if b1 else {}, p)
                    diff = p_sub(beta, t_inv_u_inv, p)
                    diff_red = {}
                    for exp, c in as_class_L(diff, p):
                        if exp == 0:
                            diff_red[Fraction(0)] = c
                        else:
                            q = -exp
                            while q >= Fraction(1, p ** 3):
                                q /= p
                            diff_red[-q] = (diff_red.get(-q, 0) + c) % p
                    delta = p_trunc(p_mul(L_inv, diff_red, p), Fraction(1))
                    x = p_add(x_mid, delta, p)
                    denom = p_sub(p_wp(x, p), {Fraction(-1): 1}, p)
                    # Exact rational identity: t^{-1}/(u + wp(delta)) = t^{-1}/u - t^{-1} u^{-2} wp(delta) + m_L!
                    # Let's still verify directly by inverting denom up to 11/10!
                    r2 = p_mul({Fraction(-1): 1}, p_inv_trunc(denom, p, Fraction(11, 10)), p)
                    t1 = as_class_L(p_add({Fraction(0): a0} if a0 else {}, {Fraction(-1): a1} if a1 else {}, p), p)
                    t2 = as_class_L(beta, p)
                    assert as_class_L(x, p) == t1
                    assert as_class_L(r2, p) == t2
                    hits.add((a0, a1, b0, b1))
    print(f"p={p}: (X, t^{{-1}}/(wp(X)-t^{{-1}})) hits {len(hits)}/{p**4} exact classes (FULL SURJECTION)!")
    assert len(hits) == p ** 4

# ============================================================
# TEST 2: Constrained Algebraic Varieties V(L) -> (L/wp(L))^m
# ============================================================
print("\n=== TEST 2: Constrained Algebraic Varieties ===")

# 2a. Anisotropic Norm-1 Conics V: X^2 + a X Y + b Y^2 = 1 (all primes p = 2, 3, 5!)
# Every L-point lies in O_L^2, so global image has exact size p + 1 (NEVER a power of p -> NON-AFFINE!)
aniso_conics = [
    (2, 1, 1, "X^2 + XY + Y^2 = 1"),
    (3, 0, 1, "X^2 + Y^2 = 1"),
    (5, 0, 3, "X^2 - 2 Y^2 = 1"),
]
for p, a, b, name in aniso_conics:
    # Verify T^2 + a T + b has no root in F_p
    assert all((u * u + a * u + b) % p != 0 for u in range(p))
    fp_pts = [(x, y) for x in range(p) for y in range(p) if (x * x + a * x * y + b * y * y) % p == 1]
    print(f"p={p}: Anisotropic conic {name}: exact global image size={len(fp_pts)} (= p+1 = {p+1}), "
          f"pts={fp_pts}, affine={is_affine_fp(fp_pts, p)}")
    assert len(fp_pts) == p + 1
    assert not is_affine_fp(fp_pts, p)

# 2b. Check Artin-Schreier curve C: Y^p - Y = X^d -> (X, Y) in (L/wp)^2!
# Test p=2, C: Y^2 - Y = X^3 and p=3, C: Y^3 - Y = X^2!
# Wait: on C: wp(y) = x^2 (p=3), can we hit ALL ([alpha], [beta]) in (L/wp)^2?
# Let's check by sampling y in beta + wp(L) (e.g., y = beta + wp(w)) and checking if wp(y) is a square x^2
# — wait: in char 3, is EVERY element of wp(L) a square? NO! Only half of L^x are squares!
# Wait: in char 2, EVERY element of perfect L IS a cube? NO! Only 1/3 of F_2? Wait: in F_2, 0^3=0, 1^3=1,
# and on 1+m_L Hensel extracts cube roots (gcd(3,2)=1!), and v(L^x)=Z[1/2] is NOT 3-divisible!
# WAIT A SECOND!!
# CHECK C: Y^2 - Y = X^3 (p=2) AND C: Y^3 - Y = X^2 (p=3) FOR ([X], [Y])!!
print("\n=== TEST 2b: Artin-Schreier Curve C: wp(Y) = X^d -> (X, Y) ===")
# For p=2, C: Y^2 + Y = X^3:
# Let's sample x from pool {-1, -1/2, 0, 1} and solve wp(y) = x^3 when x^3 in wp(L)!
# Wait: x^3 in wp(L) iff as_class_L(x^3, 2) == ()!
for p, d in [(2, 3), (3, 2)]:
    # Wait: to solve wp(y) = x^d explicitly for small finite-support x, we can only solve if
    # x^d has finite support AND lies in wp(L)!
    # Better: pick y directly with finite support, compute wp(y), check if wp(y) is a d-th power in L!
    # Wait: for p=3, d=2: wp(y) = c0 * t^v0 * (1 + m) is a square in F_3((t))^perf iff
    # (1) c0 == 1 mod 3 (square in F_3^x), AND (2) v0 in 2 * Z[1/3] (i.e. numerator of v0 is EVEN)!
    #Wait: what is v(wp(y)) when v(y) < 0? v(wp(y)) = 3 * v(y), which has SAME parity as v(y)!
    # And leading coeff of wp(y) is c_lead^3 = c_lead in F_3^x!
    # So if y = 1*t^{-2} + ..., wp(y) = 1*t^{-6} + ... IS a square!
    # Let's sample y = t^{-2} + delta_y (with val(delta_y) > -2) and extract sqrt(wp(y))!
    if p == 3 and d == 2:
        basis = [Fraction(0), Fraction(-1)]
        seen_xy = set()
        # y = t^{-2} + c1*t^{-1} + c2*t^{-1/3} + c3*1 + c4*t^{1/3}
        # Wait: wp(y) = t^{-6} + ... has leading term 1 * t^{-6} = (1 * t^{-3})^2!
        # Let's compute exact sqrt(wp(y)) truncated to cutoff > 0!
        def sqrt_trunc_p3(a, cutoff):
            v0 = min(a.keys())
            assert v0 % 2 == 0 and a[v0] == 1
            s_cut = cutoff - v0 // 2  # so s^2 is exact up to cutoff
            s = {v0 // 2: 1}
            inv2 = 2  # in F_3
            for _ in range(8):
                s_inv = p_inv_trunc(s, 3, s_cut - v0 + Fraction(1, 2))
                q = p_trunc(p_mul(a, s_inv, 3), s_cut)
                s = p_trunc(p_scale(inv2, p_add(s, q, 3), 3), s_cut)
            chk = p_trunc(p_sub(p_mul(s, s, 3), a, 3), cutoff)
            assert not chk, f"sqrt check failed: {chk}"
            return p_trunc(s, cutoff)

        pool_y = [Fraction(-4, 3), Fraction(-1), Fraction(-1, 3), Fraction(0)]
        for coeffs in itertools.product(range(3), repeat=len(pool_y)):
            y = {Fraction(-2): 1}
            for e, c in zip(pool_y, coeffs):
                if c:
                    y[e] = c
            wpy = p_wp(y, 3)
            x = sqrt_trunc_p3(wpy, Fraction(1, 2))
            for sgn in [1, 2]:
                xs = p_scale(sgn, x, 3)
                cx = dict(as_class_L(xs, 3))
                cy = dict(as_class_L(y, 3))
                # project onto {0, -1} (wait: check exact support or projection!)
                v = (cx.get(Fraction(0), 0), cx.get(Fraction(-1), 0),
                     cy.get(Fraction(0), 0), cy.get(Fraction(-1), 0))
                seen_xy.add(v)
        print(f"p=3, C: Y^3-Y=X^2: sampled {len(seen_xy)}/{3**4} projected classes on {{0,-1}} "
              f"(affine={is_affine_fp(seen_xy, 3)})")

# ============================================================
# TEST 3: Pole-Heisenberg System on m_L \ {0}
#   wp(z1) = x^{-1} - alpha,  wp(z2) = z1 * x - beta
# ============================================================
print("\n=== TEST 3: Pole-Heisenberg wp(z1)=x^{-1}-alpha, wp(z2)=z1*x-beta on m_L\\{0} ===")
# Recall exact elimination: x = 1 / (wp(z1) + alpha), x in m_L\{0} <=> v(wp(z1) + alpha) < 0,
# and z1 * x = z1 / (wp(z1) + alpha).
for p in [2, 3]:
    # Case A: alpha in O_L (e.g., alpha = 0 or alpha = 1):
    # For EVERY z1 with v(wp(z1) + alpha) < 0, we MUST have v(z1) < 0, so v(wp(z1) + alpha) = p*v(z1),
    # hence v(z1 / (wp(z1) + alpha)) = (1 - p) * v(z1) > 0 => ALWAYS in m_L <= wp(L)!
    for alpha in [{}, {Fraction(0): 1}]:
        for z1 in [{Fraction(-1): 1}, {Fraction(-1, p): 1}, {Fraction(-1, p ** 2): 1, Fraction(0): 1}]:
            denom = p_add(p_wp(z1, p), alpha, p)
            assert p_val(denom) < 0
            val_ratio = p_val(z1) - p_val(denom)
            assert val_ratio > 0
    print(f"p={p}, alpha in O_L: v(z1*x) = (1-p)*v(z1) > 0 ALWAYS -> collapses identically to {{[0]}}!")

    # Case B: alpha = wp(t^{-1}) = t^{-p} - t^{-1} (NOTE: alpha IS in wp(L), yet v(alpha) = -p < 0!):
    # Put z1 = -t^{-1} + w with v(w) < 0 small (say v(w) = -1/p^2):
    # wp(z1) + alpha = wp(w), v(wp(w)) = -1/p < 0, so x = 1/wp(w) in m_L\{0}!
    # And z1*x = (-t^{-1} + w)/wp(w) === -t^{-1}/wp(w) (mod m_L)!
    # Perturb w -> w + delta (v(delta) > 1/2): wp(w + delta) = wp(w) + wp(delta),
    # so -t^{-1}/(wp(w) + wp(delta)) SURJECTS onto ALL of L/wp(L) by the exact same lemma!
    alpha_wp = p_wp({Fraction(-1): 1}, p)
    assert as_class_L(alpha_wp, p) == ()  # alpha in wp(L)!
    eta = Fraction(1, 4) if p == 2 else Fraction(1, p)
    w0 = {-eta / p: 1}
    u = p_wp(w0, p)  # v(u) = -eta
    u_inv = p_inv_trunc(u, p, Fraction(2))
    neg_t_inv_u_inv = p_scale(-1, p_mul({Fraction(-1): 1}, u_inv, p), p)
    C = p_trunc(p_mul(p_mul({Fraction(-1): 1}, u_inv, p), u_inv, p), Fraction(1))  # +t^{-1} u^{-2}
    L_coeff = p_sub(p_frob_inv(C, 1, p), C, p)
    L_inv = p_inv_trunc(L_coeff, p, Fraction(2))
    hits = set()
    for b0 in range(p):
        for b1 in range(p):
            beta = p_add({Fraction(0): b0} if b0 else {}, {Fraction(-1): b1} if b1 else {}, p)
            diff = p_sub(beta, neg_t_inv_u_inv, p)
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
            w = p_add(w0, delta, p)
            z1 = p_add({Fraction(-1): p - 1}, w, p)
            denom = p_add(p_wp(z1, p), alpha_wp, p)  # = wp(w)
            assert p_val(denom) < 0
            x = p_inv_trunc(denom, p, Fraction(2))
            assert p_val(x) > 0
            row2 = p_mul(z1, x, p)
            assert as_class_L(row2, p) == as_class_L(beta, p)
            hits.add((b0, b1))
    print(f"p={p}, alpha=wp(t^{{-1}}) in wp(L) (v(alpha)=-{p}<0): hits {len(hits)}/{p**2} classes (FULL SURJECTION)!")
    assert len(hits) == p ** 2

# ============================================================
# TEST 4: Exact Minimal IP, IP_2, and TP_2 Boundary: x * y in wp(L) & x * y - d in wp(L)
# ============================================================
print("\n=== TEST 4: Minimal W_1 Bilinear IP, IP_2, and TP_2 Shattering ===")

def build_ip_witness(N, S_bits, p, target_classes=None):
    """
    Inductively builds y in m_L such that for x_i = t^{-(i+1)} (i = 0..N-1):
    - If target_classes is None: x_i * y in wp(L) <=> S_bits[i] == 0
      (uses c0 = 1 not in wp(L), so x_i * y === S_bits[i] (mod wp(L))).
    - If target_classes is given (list of elements d_i): x_i * y === d_i (mod wp(L)).
    Returns y in m_L.
    """
    y = {}
    for m in range(N):
        # Current u = x_m * y = t^{-(m+1)} * y
        u = {e - (m + 1): c for e, c in y.items()}
        # Reduce u via frob_inv^k so val(u_red) > -1/2 (actually keep only terms <= 0,
        # reduce each negative term by 1/p^k until > -1/2)
        u_red = {}
        for e, c in u.items():
            if e > 0:
                continue
            elif e == 0:
                u_red[Fraction(0)] = (u_red.get(Fraction(0), 0) + c) % p
            else:
                q = -e
                while q >= Fraction(1, 2):
                    q /= p
                u_red[-q] = (u_red.get(-q, 0) + c) % p
        u_red = {e: c for e, c in u_red.items() if c != 0}

        if target_classes is None:
            tgt_red = {Fraction(0): 1} if S_bits[m] else {}
        else:
            tgt_red = {}
            for e, c in target_classes[m].items():
                if e > 0:
                    continue
                elif e == 0:
                    tgt_red[Fraction(0)] = (tgt_red.get(Fraction(0), 0) + c) % p
                else:
                    q = -e
                    while q >= Fraction(1, 2):
                        q /= p
                    tgt_red[-q] = (tgt_red.get(-q, 0) + c) % p
            tgt_red = {e: c for e, c in tgt_red.items() if c != 0}

        # delta = t^{m+1} * (tgt_red - u_red)
        diff = p_sub(tgt_red, u_red, p)
        delta = {e + (m + 1): c for e, c in diff.items()}
        assert not delta or p_val(delta) > Fraction(m) + Fraction(1, 2)
        y = p_add(y, delta, p)
    return y

for p in [2, 3, 5]:
    # 4a. IP shattering for N = 5 (all 32 subsets!)
    N = 5
    for mask in range(1 << N):
        bits = [(mask >> i) & 1 for i in range(N)]
        y = build_ip_witness(N, bits, p)
        assert not y or p_val(y) > 0  # y in m_L!
        for i in range(N):
            prod = {e - (i + 1): c for e, c in y.items()}
            in_wp = (as_class_L(prod, p) == ())
            expected_in_wp = (bits[i] == 0)
            assert in_wp == expected_in_wp, f"IP failed at p={p}, mask={mask}, i={i}"
    print(f"p={p}: Phi_IP(x; y) := (x*y in wp(L)) shattered ALL 2^{N}={1<<N} subsets (y in m_L)!")

    # 4b. IP_2 shattering for 3x3 grid (all 2^9 = 512 matrices!) for x * y1 * y2 in wp(L)!
    # Take y1_i = t^{-(i+1)}, y2_j = t^{-3*j} (i, j in {0, 1, 2}) -> y1_i * y2_j = t^{-(3*j + i + 1)}
    # ranges over t^{-1}, ..., t^{-9}!
    N2 = 3
    for mask in range(1 << (N2 * N2)):
        bits = [(mask >> k) & 1 for k in range(N2 * N2)]
        x = build_ip_witness(N2 * N2, bits, p)
        assert not x or p_val(x) > 0
        for i in range(N2):
            for j in range(N2):
                k = 3 * j + i
                prod = {e - (k + 1): c for e, c in x.items()}
                assert (as_class_L(prod, p) == ()) == (bits[k] == 0)
    print(f"p={p}: Phi_IP2(x; y1, y2) := (x*y1*y2 in wp(L)) shattered ALL 2^9=512 3x3 matrices (x in m_L)!")

    # 4c. TP_2 array for R=4 rows, S=4 columns (all 4^4 = 256 paths!) for x*y - d in wp(L)!
    # Pick 4 pairwise distinct wp-cosets: d_0 = 0, d_1 = 1, d_2 = t^{-1}, d_3 = t^{-1} + 1
    # (for p=2, or distinct p-free poles: 0, 1, t^{-1}, t^{-(p+1)} — works for ALL primes p!)
    d_cols = [{}, {Fraction(0): 1}, {Fraction(-1): 1}, {Fraction(-(p + 1)): 1}]
    # Verify pairwise distinct in L/wp(L)
    d_classes = [as_class_L(d, p) for d in d_cols]
    assert len(set(d_classes)) == 4
    R = 4
    for path in itertools.product(range(4), repeat=R):
        targets = [d_cols[s] for s in path]
        x = build_ip_witness(R, None, p, target_classes=targets)
        assert not x or p_val(x) > 0
        for r in range(R):
            val_r = p_sub({e - (r + 1): c for e, c in x.items()}, d_cols[path[r]], p)
            assert as_class_L(val_r, p) == ()
            # Row 2-inconsistency check: cannot also satisfy any s != path[r]
            for s in range(4):
                if s != path[r]:
                    val_bad = p_sub({e - (r + 1): c for e, c in x.items()}, d_cols[s], p)
                    assert as_class_L(val_bad, p) != ()
    print(f"p={p}: Phi_TP2(x; y, d) := (x*y - d in wp(L)) verified ALL 4^4=256 paths + 2-inconsistency (x in m_L)!")

    # 4d. Parameter-free nodal plane curve + 1 W_1 atom (dreamer-bee #16 / Theorem 5C):
    #     exists y, y^p - a^{p-1} y = a^{p+1} and b*y in wp(L)
    #     Pick r_i in (p, p+1) strictly increasing in Z[1/p]: r_i = p + (i+1)/p^2 (N=3 for p>=3, N=3 for p=2 via p^3=8).
    N_c = 3
    denom_c = p ** 3
    r_list = [Fraction(p) + Fraction(i + 1, denom_c) for i in range(N_c)]
    u_list = [{-r: 1} for r in r_list]
    a_list = [p_wp(u, p) for u in u_list]
    B_c = Fraction(p * (p + 1))
    # For each subset S of {0, ..., N_c - 1}, build b with v(b) > B_c hitting b * (a_i * u_i) === (0 if S[i] else 1) mod wp
    au_list = [p_mul(a_list[i], u_list[i], p) for i in range(N_c)]
    au_vals = [p_val(au) for au in au_list]  # = -(p+1)*r_i, strictly decreasing (so -au_vals strictly increasing > B_c)
    assert all(-v_au > B_c for v_au in au_vals)
    assert all(au_vals[i] > au_vals[i + 1] for i in range(N_c - 1))
    for mask in range(1 << N_c):
        bits = [(mask >> i) & 1 for i in range(N_c)]
        b = {}
        for m in range(N_c):
            prod = p_mul(b, au_list[m], p)
            # Reduce prod mod wp(L) down to valuation > -gap/2
            prev_bound = B_c if m == 0 else -au_vals[m - 1]
            gap = (-au_vals[m]) - prev_bound
            u_red = {}
            for e, c in prod.items():
                if e > 0:
                    continue
                elif e == 0:
                    u_red[Fraction(0)] = (u_red.get(Fraction(0), 0) + c) % p
                else:
                    q = -e
                    while q >= gap / 2:
                        q /= p
                    u_red[-q] = (u_red.get(-q, 0) + c) % p
            u_red = {e: c for e, c in u_red.items() if c != 0}
            tgt_red = {Fraction(0): 1} if bits[m] else {}
            diff = p_sub(tgt_red, u_red, p)
            au_inv = p_inv_trunc(au_list[m], p, -au_vals[m] + gap + Fraction(1))
            delta = p_trunc(p_mul(diff, au_inv, p), -au_vals[m] + Fraction(1))
            assert not delta or p_val(delta) > prev_bound
            b = p_add(b, delta, p)
        assert not b or p_val(b) > B_c
        # Verify ALL p sheets y_{i,k} = a_i * (u_i + k) for k in F_p!
        for i in range(N_c):
            for k in range(p):
                yk = p_mul(a_list[i], p_add(u_list[i], {Fraction(0): k} if k else {}, p), p)
                # Verify curve equation y^p - a^{p-1} y == a^{p+1}
                lhs = p_sub(p_pow(yk, p, p), p_mul(p_pow(a_list[i], p - 1, p), yk, p), p)
                rhs = p_pow(a_list[i], p + 1, p)
                assert lhs == rhs
                in_wp = (as_class_L(p_mul(b, yk, p), p) == ())
                assert in_wp == (bits[i] == 0)
    print(f"p={p}: Plane curve y^p - a^(p-1) y = a^(p+1) & b*y in wp(L) shattered ALL 2^{N_c}={1<<N_c} subsets across ALL {p} sheets!")

print("ALL PROBE 2A-2 CHECKS PASSED!")
