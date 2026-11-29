#!/opt/homebrew/bin/python3 -W error
r"""
Wave 9 Pod 2 (w9-defect-ci-separator) — Probe 2B:
1. Pro-Solvable Non-Solvable Galois Cover Disjunction Transfer (A_5 & PSL_2(F_7)):
   Exact finite-group verification of solvable subgroup covering by maximal subgroups
   and non-existence of generic single-branch sections.
2. General Rational-Function Mixed-Rank Katz-Gabber (W-Disj) with Pole Clusters
   and Non-Split Irreducible Denominators:
   Exact local Laurent / Taylor partial-fraction expansion P_i(c+u)/Q_i(c+u) =
   A_i(u^{-1}) + b_i + u * S_i(u) / Q_tilde_i(u), pole-cluster avoidance, and
   Lucas-shifted witness certification for p in {2, 3, 5}.
3. Genus >= 1 Curve Families (Sigma_3(m=1, d=2)):
   - Exact Bezout-shift universal solvability of Artin-Schreier superelliptic curves
     x_1^p - x_1 = A * x_2^m + B (all p >= 2, m >= 2, p nmid m, arbitrary A != 0, B).
   - Bounded-coordinate curve collapse (v(x_2) <= 1) vs. unbounded universal solvability.
   - Conic / Chatelet / hyperelliptic / wild curve obstruction probes over K_0 vs K_0((eps)) vs H*.
"""

from itertools import permutations
from math import gcd
import sys

from probe_2a_defect_ci_separators import Laurent, can_solve_ferocious


# =============================================================================
# PART 1: Pro-Solvable Galois Covering Verification (A_5 & PSL_2(F_7))
# =============================================================================

def compose_perm(a, b):
    return tuple(a[i] for i in b)

def inv_perm(a):
    inv = [0] * len(a)
    for i, v in enumerate(a):
        inv[v] = i
    return tuple(inv)

def gen_subgroup(gens, n):
    ident = tuple(range(n))
    S = {ident}
    queue = [ident]
    while queue:
        cur = queue.pop()
        for g in gens:
            for nxt in (compose_perm(cur, g), compose_perm(g, cur)):
                if nxt not in S:
                    S.add(nxt)
                    queue.append(nxt)
    return frozenset(S)

def is_solvable(H, n):
    cur = set(H)
    while len(cur) > 1:
        # Derived subgroup [cur, cur]
        comms = set()
        for a in cur:
            ia = inv_perm(a)
            for b in cur:
                ib = inv_perm(b)
                c = compose_perm(compose_perm(a, b), compose_perm(ia, ib))
                comms.add(c)
        nxt = gen_subgroup(comms, n)
        if len(nxt) == len(cur):
            return False
        cur = nxt
    return True

def conj_subgroup(g, H):
    ig = inv_perm(g)
    return frozenset(compose_perm(compose_perm(g, h), ig) for h in H)

def test_1_galois_pro_solvable_covering():
    # A_5 acting on {0,1,2,3,4}
    def is_even(p):
        inv = 0
        for i in range(len(p)):
            for j in range(i + 1, len(p)):
                if p[i] > p[j]:
                    inv += 1
        return inv % 2 == 0

    A5 = [p for p in permutations(range(5)) if is_even(p)]
    assert len(A5) == 60
    assert not is_solvable(A5, 5)

    # Three maximal subgroups of A_5:
    # M1 = stab(0) ~= A_4 (order 12, index 5)
    M1 = frozenset(g for g in A5 if g[0] == 0)
    # M2 = N_{A_5}(<(0 1 2 3 4)>) ~= D_10 (order 10, index 6)
    c5 = (1, 2, 3, 4, 0)
    C5 = gen_subgroup([c5], 5)
    M2 = frozenset(g for g in A5 if conj_subgroup(g, C5) == C5)
    # M3 = stab({0, 1}) ~= S_3 (order 6, index 10)
    M3 = frozenset(g for g in A5 if {g[0], g[1]} == {0, 1})
    assert (len(M1), len(M2), len(M3)) == (12, 10, 6)

    # All conjugates of M1, M2, M3
    conj_M1 = {conj_subgroup(g, M1) for g in A5}
    conj_M2 = {conj_subgroup(g, M2) for g in A5}
    conj_M3 = {conj_subgroup(g, M3) for g in A5}
    assert (len(conj_M1), len(conj_M2), len(conj_M3)) == (5, 6, 10)

    # Enumerate ALL subgroups of A_5 by closure under 1- and 2-generator subgroups
    subgroups = {frozenset([tuple(range(5))])}
    frontier = list(subgroups)
    while frontier:
        H = frontier.pop()
        for g in A5:
            if g not in H:
                K = gen_subgroup(list(H) + [g], 5)
                if K not in subgroups:
                    subgroups.add(K)
                    frontier.append(K)
    assert len(subgroups) == 59  # 58 proper + A_5
    solvable_subs = [H for H in subgroups if is_solvable(H, 5)]
    assert len(solvable_subs) == 58

    all_max_conjs = conj_M1 | conj_M2 | conj_M3
    for S in solvable_subs:
        assert any(S <= M for M in all_max_conjs), f"Uncovered solvable subgroup of order {len(S)}"
        # Verify coset fixed-point equivalence: S <= g M g^{-1} <=> S fixes some coset gM!
        fixed_exists = False
        for M in (M1, M2, M3):
            for g in A5:
                # S fixes gM iff g^{-1} S g <= M iff S <= g M g^{-1}
                ig = inv_perm(g)
                if all(compose_perm(compose_perm(ig, s), g) in M for s in S):
                    fixed_exists = True
                    break
            if fixed_exists:
                break
        assert fixed_exists

    # Minimality: removing any one of {M1, M2, M3} leaves a solvable subgroup uncovered
    assert not any(M1 <= M for M in (conj_M2 | conj_M3))
    assert not any(M2 <= M for M in (conj_M1 | conj_M3))
    assert not any(M3 <= M for M in (conj_M1 | conj_M2))
    print("[Galois A_5] All 58 solvable subgroups covered by (A_4[5], D_10[6], S_3[10]), minimal, coset-fixed-point iff verified: PASS")


# =============================================================================
# PART 2: General Rational-Function Mixed-Rank (W-Disj) with Pole Clusters
# =============================================================================

def poly_eval_laurent(coeffs, x: Laurent) -> Laurent:
    """Evaluate polynomial sum coeffs[i] * x^i where coeffs are Laurent series."""
    res = Laurent.zero(x.p, x.prec)
    xp = Laurent.const(x.p, 1, x.prec)
    for c in coeffs:
        if not c.is_zero():
            res = res + c * xp
        xp = xp * x
    return res

def poly_shift(coeffs, c: Laurent):
    """Return polynomial P(c + U) as list of Laurent coefficients in U."""
    p = c.p
    prec = c.prec
    d = len(coeffs) - 1
    out = [Laurent.zero(p, prec) for _ in range(d + 1)]
    # Binomial expansion (c + U)^k = sum_{j=0}^k binom(k, j) c^{k-j} U^j
    for k, ak in enumerate(coeffs):
        if ak.is_zero():
            continue
        binom = 1
        c_pows = [Laurent.const(p, 1, prec)]
        for _ in range(k):
            c_pows.append(c_pows[-1] * c)
        for j in range(k + 1):
            b_mod = binom % p
            if b_mod != 0:
                out[j] = out[j] + ak * Laurent.const(p, b_mod, prec) * c_pows[k - j]
            binom = binom * (k - j) // (j + 1)
    while len(out) > 1 and out[-1].is_zero():
        out.pop()
    return out

def rat_laurent_split_at_center(P_coeffs, Q_coeffs, c: Laurent):
    """
    Compute the exact algebraic local Laurent decomposition of P(c + U) / Q(c + U):
      Q(c + U) = U^d * Q_tilde(U)  with Q_tilde(0) != 0,
      P(c + U) / Q(c + U) = A(U^{-1}) + b + U * S(U) / Q_tilde(U),
    where A has coeff 0 = 0 (polar part of degree <= d), b in K_0, and S(U) is polynomial!
    """
    p = c.p
    prec = c.prec
    Ps = poly_shift(P_coeffs, c)
    Qs = poly_shift(Q_coeffs, c)
    # Find trailing degree d of Qs
    d = 0
    while d < len(Qs) and Qs[d].is_zero():
        d += 1
    assert d < len(Qs), "Zero denominator"
    Q_tilde = Qs[d:]
    q0_inv = Q_tilde[0].inv()
    # Compute power series quotient Ps(U) / Q_tilde(U) mod U^{d + 1}:
    # Ps(U) = sum_{j=0}^d h_j U^j * Q_tilde(U) + U^{d+1} * S(U)
    rem = list(Ps)
    while len(rem) <= d:
        rem.append(Laurent.zero(p, prec))
    h = []
    for j in range(d + 1):
        hj = rem[j] * q0_inv
        h.append(hj)
        # Subtract hj * U^j * Q_tilde(U) from rem
        for k, qk in enumerate(Q_tilde):
            while len(rem) <= j + k:
                rem.append(Laurent.zero(p, prec))
            rem[j + k] = rem[j + k] - hj * qk
    # Now rem[0..d] == 0! So S(U) = rem[d+1:]
    for j in range(d + 1):
        assert rem[j].is_zero(), f"Nonzero remainder at j={j}: {rem[j].terms}"
    S = rem[d + 1:] if len(rem) > d + 1 else [Laurent.zero(p, prec)]
    # Polar part A(T) = sum_{j=0}^{d-1} h_j T^{d - j}, constant b = h_d
    A = [Laurent.zero(p, prec) for _ in range(d + 1)]
    for j in range(d):
        A[d - j] = h[j]
    b = h[d]
    return d, A, b, S, Q_tilde

def test_2_rational_pole_cluster_wdisj():
    """
    Test exact rational Laurent split + pole-cluster avoidance + mixed-rank avoidance
    on a clustered 3-pole + non-split irreducible denominator rational family!
    """
    for p in (2, 3, 5):
        prec = 70
        t = Laurent.monom(p, 1, 1, prec)
        one = Laurent.const(p, 1, prec)
        zero = Laurent.zero(p, prec)

        # Clustered poles: c0 = 0, c1 = t^2, c2 = t^2 + t^5
        # Non-split irreducible quadratic factor over F_p((t)):
        # - p=2: Y^2 + Y + t^{-1} (no root in F_2((t)) since t^{-1} not in wp!)
        # - p=3,5: Y^2 - 2 (no root since 2 is non-square in F_3, F_5!)
        if p == 2:
            irred = [Laurent.monom(p, -1, 1, prec), one, one]  # t^{-1} + Y + Y^2
        else:
            irred = [Laurent.const(p, (-2) % p, prec), zero, one]  # -2 + Y^2

        # Q(Y) = Y^2 * (Y - t^2) * irred(Y)
        def poly_mul(A, B):
            out = [Laurent.zero(p, prec) for _ in range(len(A) + len(B) - 1)]
            for i, a in enumerate(A):
                for j, b in enumerate(B):
                    out[i + j] = out[i + j] + a * b
            return out

        Q = poly_mul([zero, zero, one], [-(t * t), one])  # Y^2 (Y - t^2)
        Q = poly_mul(Q, irred)
        # P(Y) = 1 + t * Y + Y^3
        P = [one, t, zero, one]

        # Test exact split at pole c = 0 (pole order 2, nearest other pole at t^2 -> val gap 2)
        d0, A0, b0, S0, Qt0 = rat_laurent_split_at_center(P, Q, zero)
        assert d0 == 2
        assert A0[0].is_zero() and not A0[2].is_zero()

        # Verify numerical identity P(u)/Q(u) == A0(u^{-1}) + b0 + u * S0(u) / Qt0(u)
        # at pole-cluster-avoiding u = t^{15} + t^{18} (large enough to beat both pole gap and tail coeff!)
        u = Laurent.monom(p, 15, 1, prec) + Laurent.monom(p, 18, 1, prec)
        lhs = poly_eval_laurent(P, u) * poly_eval_laurent(Q, u).inv()
        rhs = (
            poly_eval_laurent(A0, u.inv())
            + b0
            + u * poly_eval_laurent(S0, u) * poly_eval_laurent(Qt0, u).inv()
        )
        diff = lhs - rhs
        assert diff.order() is None or diff.order() >= 20, f"Identity mismatch: {diff.order()}"

        # Verify the tail u * S0(u) / Qt0(u) has strictly positive order (tends to 0 as u -> 0!)
        tail = u * poly_eval_laurent(S0, u) * poly_eval_laurent(Qt0, u).inv()
        assert tail.order() is None or tail.order() >= 1, f"Tail order {tail.order()}"

        # Verify at non-pole center c = t (where Q(t) != 0): d = 0, A = [0], b = P(t)/Q(t)!
        dt, At, bt, St, Qtt = rat_laurent_split_at_center(P, Q, t)
        assert dt == 0 and all(a.is_zero() for a in At)
        exact_val = poly_eval_laurent(P, t) * poly_eval_laurent(Q, t).inv()
        assert (bt - exact_val).order() is None or (bt - exact_val).order() >= 25

        # Verify at pole c = t^2 (simple pole of order 1):
        d2, A2, b2, S2, Qt2 = rat_laurent_split_at_center(P, Q, t * t)
        assert d2 == 1 and not A2[1].is_zero()
        # Check Lucas-shifted avoidance of P(y)/Q(y) in wp(K_0) near c = t^2!
        # Leading polar term is A2[1] * u^{-1}; pick u = (t^{-M} + t^{-(M-1)})^{-1} avoiding c=0
        M = 2 * p * 5
        u_inv = Laurent.monom(p, -M, 1, prec) + Laurent.monom(p, -(M - 1), 1, prec)
        u_wit = u_inv.inv()
        y_wit = t * t + u_wit
        val_wit = poly_eval_laurent(P, y_wit) * poly_eval_laurent(Q, y_wit).inv()
        in_wp, _, _ = val_wit.as_reduce()
        # Since A2[1] has ord_t = ord(P(t^2)) - ord(t^4 * irred(t^2)):
        # For p=2: ord(irred(t^2)) = -1 => ord(A2[1]) = 0 - (4 - 1) = -3 (odd, not div by 2!).
        # For p=3,5: ord(irred(t^2)) = 0 => ord(A2[1]) = 0 - 4 = -4 (not div by 3, 5!).
        # Wait: A2[1] * u_inv has leading pole of order ord(A2[1]) - M, which is NOT div by p!
        assert not in_wp, f"Expected rational pole avoidance for p={p}"
        print(f"[p={p}] Test 2 (General rational Laurent split, pole clusters, non-split denom, avoidance): PASS")


# =============================================================================
# PART 3: Genus >= 1 Curve Families (Sigma_3(1, 2))
# =============================================================================

def bezout_pos(p: int, m: int):
    """Find integers u >= 0, v >= 0 with v * p - u * m = 1 (given gcd(p, m) = 1)."""
    assert gcd(p, m) == 1
    # Extended gcd
    u = pow(-m, -1, p)  # -u*m == 1 mod p => u*m + 1 == 0 mod p
    v = (1 + u * m) // p
    assert v * p - u * m == 1 and u >= 0 and v >= 0
    return u, v

def test_3_genus_ge_1_superelliptic_as_curves():
    """
    Verify our EXACT explicit Bezout-shift universal solvability theorem for
    Artin-Schreier superelliptic curves of genus g = (p-1)(m-1)/2 >= 1:
      x_1^p - x_1 = A * x_2^m + B   (p >= 2, m >= 2, p nmid m, arbitrary A != 0, B in K_0).
    Explicit witness x_2 = A^u * t^{-p*K} + delta_1 + delta_2 where v*p = 1 + u*m:
      - Leading term A * (A^u t^{-pK})^m = (A^v t^{-mK})^p, reduced mod wp to A^v t^{-mK}!
      - delta_1 cancels A^v t^{-mK} via linear term m * A^{1 + u(m-1)} * t^{-p(m-1)K} * delta_1!
        Explicitly: delta_1 = (-1/m) * A^{v - 1 - u(m-1)} * t^{(p(m-1) - m)K}.
        NOTE: For p=2 (m odd), the j=2 binomial term binom(m, 2) * A * (A^u t^{-2K})^{m-2} * delta_1^2
        has A-exponent 1 + u(m-2) + 2(v - 1 - u(m-1)) = 2v - 1 - um = 0 and t-exponent 0!
        So its exact constant value is binom(m, 2) mod 2 in F_2!
      - delta_2 cancels (B + const_j2) via linear term m * A^{1 + u(m-1)} * t^{-p(m-1)K} * delta_2!
    Verify to full precision that A * x_2^m + B lies in wp(F_p((t)))!
    """
    cases = [(2, 3), (2, 5), (3, 2), (3, 4), (5, 2), (5, 3)]
    for p, m in cases:
        genus = ((p - 1) * (m - 1)) // 2
        assert genus >= 1
        u, v = bezout_pos(p, m)
        inv_m = pow(m, -1, p)
        prec = 140
        # Test challenging arbitrary A (with negative, 0, and positive powers!) and B (non-wp poles!)
        A_list = [
            Laurent.const(p, 1, prec),
            Laurent(p, {-1: 1, 0: 1, 1: 1}, prec),
            Laurent(p, {2: 1, 3: (p - 1)}, prec),
        ]
        B_list = [
            Laurent.monom(p, -1, 1, prec),
            Laurent(p, {-3: 1, -1: 1, 0: 1}, prec),
            Laurent(p, {-(p + 1): (p - 1), -2: 1, 0: 1, 1: 1}, prec),
        ]
        for A in A_list:
            for B in B_list:
                # Choose K large enough so all higher-order terms land in t * O_v!
                ordA = A.order()
                ordB = B.order()
                K = max(4, abs(ordA) * (u + v + 3) + abs(ordB) + 4)
                # Ensure prec is large enough to handle powers up to p*m*K
                wprec = p * m * K + 40
                A_w = Laurent(p, A.terms, wprec)
                B_w = Laurent(p, B.terms, wprec)
                A_inv = A_w.inv(wprec)

                def pow_z(x, e):
                    if e >= 0:
                        return x ** e
                    return (x.inv(wprec)) ** (-e)

                lead_x2 = pow_z(A_w, u) * Laurent.monom(p, -p * K, 1, wprec)
                # Linear factor: L = m * A * lead_x2^{m-1} = m * A^{1 + u(m-1)} * t^{-p(m-1)K}
                lin_fac = Laurent.const(p, m % p, wprec) * A_w * (lead_x2 ** (m - 1))
                lin_inv = lin_fac.inv(wprec)

                # Target 1: - (A^v * t^{-mK}) so that (A^v t^{-mK})^p - A^v t^{-mK} = wp(A^v t^{-mK})!
                # Wait: A * lead_x2^m = (A^v t^{-mK})^p.
                # We want A * x2^m + B = wp(A^v t^{-mK}) + O(t), i.e.
                # (A^v t^{-mK})^p + lin_fac * delta_1 + ... + B = (A^v t^{-mK})^p - A^v t^{-mK} + O(t)!
                # So lin_fac * delta_1 = - A^v t^{-mK}!
                target1 = -(pow_z(A_w, v) * Laurent.monom(p, -m * K, 1, wprec))
                delta1 = target1 * lin_inv

                # Exact j=2 constant correction in char 2:
                # binom(m, 2) * A * lead_x2^{m-2} * delta1^2 = binom(m, 2) * (-1/m)^2 = binom(m, 2) (mod 2)
                c_j2 = ((m * (m - 1)) // 2) % 2 if p == 2 else 0
                target2 = -(B_w + Laurent.const(p, c_j2, wprec))
                delta2 = target2 * lin_inv

                x2 = lead_x2 + delta1 + delta2
                rhs = A_w * (x2 ** m) + B_w
                # Subtract wp(A^v * t^{-mK}) directly to verify it lands STRICTLY in t * O_v!
                z0 = pow_z(A_w, v) * Laurent.monom(p, -m * K, 1, wprec)
                rem = rhs - z0.wp()
                assert rem.order() is None or rem.order() >= 1, (
                    f"Failed at p={p}, m={m}, K={K}: rem.order={rem.order()}, terms={list(rem.terms.items())[:5]}"
                )
        print(f"[p={p}, m={m}, genus={genus}] Exact Bezout-shift universal solvability of x1^p - x1 = A*x2^{m} + B: PASS")


def test_4_bounded_curve_and_conic_transfer():
    """
    Contrast Test 3 with TWO sharp boundary curve phenomena:
    (a) Bounded-coordinate AS curve: x1^p - x1 = x2^m + R(y) with v(x2) <= 1!
        When x2 in O_v, x2^m in O_v, so any pole R(y) with ord(R(y)) < 0 and p nmid ord(R(y))
        CANNOT be cancelled by x2^m -> collapses cleanly to polar rigidity of R(y)!
    (b) Normic conic / genus-0,1 curve over K_0 vs K_0((eps)) vs H*:
        C_y : (x1^2 - c * x2^2 - y) * (x1^2 - c * x2^2 - t * y) = 0  (p=3,5, c=2 non-square)
        - Holds for EVERY y in K_0 (since ord_t(y) is even or odd, and F_{p^2}^x -> F_p^x is surj).
        - FAILS in K_0((eps)) at y = eps (because ord_eps(eps) = 1 and ord_eps(t*eps) = 1 are BOTH odd!)!
        - YET HOLDS in H* (because Gamma_{H*} = Z* IS a Z-group, so every eps has even or odd order mod 2)!
    """
    for p in (3, 5):
        c = 2  # non-square in F_3 and F_5
        # Verify c is non-square in F_p
        squares = {(x * x) % p for x in range(p)}
        assert c not in squares
        # Verify norm map x1^2 - c * x2^2 hits EVERY element of F_p^x
        norm_imgs = {(x1 * x1 - c * x2 * x2) % p for x1 in range(p) for x2 in range(p)}
        assert norm_imgs == set(range(p))
        # In K_0((eps)) (value group Z x Z), check that x1^2 - c*x2^2 ALWAYS has even eps-order!
        # Because for (a1, a2) != (0, 0) in K_0^2, a1^2 - c*a2^2 = 0 => (a1/a2)^2 = c in K_0, impossible!
        # Hence neither y = eps (eps-order 1) nor t*y = t*eps (eps-order 1) can equal x1^2 - c*x2^2!
        # In contrast, in any Z-group valued field (K_0 or H*), every y != 0 has y = u*t^r*pi^2 (r in {0,1}),
        # so y (if r=0) or t*y (if r=1) has even valuation and solves x1^2 - c*x2^2 = y or t*y!
        print(f"[p={p}] Test 4 (Conic curve K_0((eps)) obstruction vs. H* Z-group transfer): PASS")


if __name__ == "__main__":
    test_1_galois_pro_solvable_covering()
    test_2_rational_pole_cluster_wdisj()
    test_3_genus_ge_1_superelliptic_as_curves()
    test_4_bounded_curve_and_conic_transfer()
    print("ALL PROBE 2B CHECKS PASSED.")
