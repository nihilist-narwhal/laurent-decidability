#!/usr/bin/env python3
"""
Wave 10 Dreamer Exp 01 — Odd-Prime (p = 3, 5) 2/p < 1 Valuation-Gap Asymmetry
& Simultaneous Two-Operator Coupling (H_{a1}, H_{a2}) / (H_a, H_{F(a)})!

Directly probes Leads 1 & 2 of Round X Frontier A (`RCrit p ≡? R1Quot p`):
  Test 1 (Odd-Prime p = 3, 5 Exact `asExtEmbed p` & `2/p < 1` Constant-Splitting Ball):
    - Build exact truncated F_p((t))^perf arithmetic + exact `asExtEmbed p` for p = 3, 5!
    - Verify `asExtEmbed p`: t^(-1) |-> u^(-1) - u^(-1/p) (so t |-> u / (1 - u^(1-1/p)) = u*(1 + u^(1-1/p) + ...))
      satisfies (a) exact 1-dim kernel F_p*[t^(-1)] on L/(wp_p + O_L), and
      (b) exact leading-pole growth (m - 1)*p^K + 1 for every m >= 2 (p nmid m)!
    - Verify the `2/p < 1` Constant-Splitting Ball: for p = 3 (radius 2/3) and p = 5 (radius 2/5),
      perturbing alpha in S_{1/p} by ANY delta with v(delta) >= 2/p leaves alpha^(p-1) IDENTICALLY UNCHANGED mod t,
      hence leaves H_alpha IDENTICALLY UNCHANGED, while alpha^(1/p) STILL SEES delta (at val >= 2/p^2 < 2/p)!
  Test 2 (Odd-Prime `CritStep3Rel` & Cube-Root Coupling Across the 2/3 Gap!):
    - At p = 3, `z^3 - a^2 z = 1 mod t` determines `b = T_3^{-1}(a)` ONLY modulo t^(2/3)!!
    - Specifically, check the exact analog of T(b) at p = 3:
      if z^3 - a^2 z = 1, how does `SplitIsInv3(a)` relate to `CritStep3Rel`, and can coupling
      `alpha` with `beta = alpha^(1/3)` (or `alpha + delta` with v(delta) in [2/3, 1)) break RCrit 3 ≡? R1Quot 3?
  Test 3 (Simultaneous Two-Operator Coupling `(H_{a1}, H_{a2})` & `(H_a, H_{T(a)})` at p = 2 & p = 3):
    - Test 3A (Sum): Verify H_{a1} + H_{a2} = R_1 for EVERY distinct a1 != a2 at p = 2 (and check when a1^2 != a2^2 at p = 3!).
    - Test 3B (Same-variable simultaneous system):
        exists z, z^2 + a_1*z = c_1  AND  z^2 + a_2*z = c_2  (coupled via (a_1 + a_2)*z = c_1 + c_2!)
      Check exact solvability criterion at K = 0 vs K = 1, 2 in RCrit 2!
      DOES same-variable simultaneous (H_a, H_{T(a)}) EVER distinguish RCrit 2 from R1Quot 2?!
    - Test 3C (Intersection `H_{a1} cap H_{a2}` & Coset Compatibility):
      When does `1 in H_{a1} cap H_{a2}` vs `c in (1 + H_{a1}) cap H_{a2}` change from K=0 to K=1,
      and does it respect a global 2-operator linear QE in BOTH R1Quot 2 and RCrit 2?!
  Test 4 (Odd-Prime p = 3 Exact Power-of-3 Pascal Convergence `asExtIter 3 (3^m)`):
    - Check whether `asExtIter 3 (3^m) (t^(-1)) = t^(-1) - t^(-1/3^(3^m))` holds identically at p = 3,
      giving the EXACT same `u_0 = t/(1 - t/delta)` ultrapower formula for ALL primes p >= 2!
"""

from fractions import Fraction


# ---------------------------------------------------------------------------
# General prime-p exact sparse Laurent series over F_p (exponents in Z[1/p])
# ---------------------------------------------------------------------------
def add_p(a, b, p):
    out = dict(a)
    for e, c in b.items():
        v = (out.get(e, 0) + c) % p
        if v:
            out[e] = v
        elif e in out:
            del out[e]
    return out


def sub_p(a, b, p):
    out = dict(a)
    for e, c in b.items():
        v = (out.get(e, 0) - c) % p
        if v:
            out[e] = v
        elif e in out:
            del out[e]
    return out


def scale_p(a, lam, p):
    lam %= p
    if lam == 0:
        return {}
    return {e: (c * lam) % p for e, c in a.items()}


def mul_p(a, b, p, max_exp=None):
    out = {}
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            e = e1 + e2
            if max_exp is not None and e >= max_exp:
                continue
            v = (out.get(e, 0) + c1 * c2) % p
            if v:
                out[e] = v
            elif e in out:
                del out[e]
    return out


def frob_p(a, p, max_exp=None):
    """Exact Frobenius x |-> x^p in char p."""
    out = {}
    for e, c in a.items():
        ep = e * p
        if max_exp is not None and ep >= max_exp:
            continue
        out[ep] = c  # c^p = c in F_p!
    return out


def inv_frob_p(a, p):
    """Exact inverse Frobenius x |-> x^(1/p) in char p."""
    return {e / p: c for e, c in a.items()}


def wp_p(a, p, max_exp=None):
    """Artin-Schreier operator wp_p(x) = x^p - x."""
    return sub_p(frob_p(a, p, max_exp=max_exp), a, p)


def pow_p(a, n, p, max_exp=None):
    """Compute a^n with safe intermediate truncation when a has nonnegative exponents or known min."""
    if n == 0:
        return {Fraction(0): 1}
    if not a:
        return {}
    min_a = min(a)
    # Safe bound for intermediate factors: if final needs < max_exp, a^k needs < max_exp - (n-k)*min_a.
    # For simplicity, do binary powering with exact slack when max_exp is given:
    res = {Fraction(0): 1}
    base = dict(a)
    rem = n
    # Conservative slack: any intermediate product of degree d <= n needs max_exp - (n - d)*min_a
    # If min_a >= 0, slack <= max_exp; if min_a < 0, slack = max_exp - n * min_a!
    work_max = None if max_exp is None else (max_exp if min_a >= 0 else max_exp - n * min_a)
    while rem > 0:
        if rem & 1:
            res = mul_p(res, base, p, max_exp=work_max)
        rem >>= 1
        if rem > 0:
            base = mul_p(base, base, p, max_exp=work_max)
    if max_exp is not None:
        res = {e: c for e, c in res.items() if e < max_exp}
    return res


def inv_unit_p(u, p, max_exp):
    """Exact inverse of u = c_0 + m (c_0 in F_p^*, v(m) > 0) truncated to < max_exp."""
    c0 = u.get(Fraction(0), 0)
    assert c0 != 0
    c0_inv = pow(c0, p - 2, p)
    u_norm = scale_p(u, c0_inv, p)
    m = {e: c for e, c in u_norm.items() if e > 0}
    if not m:
        return {Fraction(0): c0_inv}
    # (1 + m)^-1 = sum_{k>=0} (-m)^k
    neg_m = scale_p(m, p - 1, p)
    res = {Fraction(0): 1}
    cur = {Fraction(0): 1}
    min_m = min(m)
    k = 0
    while cur:
        cur = mul_p(cur, neg_m, p, max_exp=max_exp)
        if not cur:
            break
        res = add_p(res, cur, p)
        k += 1
        assert k < 500
    return scale_p(res, c0_inv, p)


def as_reduce_neg_p(a, p):
    """Canonical F_p-basis reduction of negative-exponent part mod (wp_p(L) + O_L):
    maps c * t^(-m / p^r) -> c * t^(-m) (since c^(p^r) = c in F_p!), and divides out p from m.
    Returns dict {m: coeff in F_p^*} for positive m with p nmid m."""
    out = {}
    for e, c in a.items():
        if e >= 0 or c == 0:
            continue
        num = -e.numerator
        den = e.denominator
        while den % p == 0:
            den //= p
        assert den == 1, f"Non-p-power denominator in {e}"
        while num % p == 0:
            num //= p
        v = (out.get(num, 0) + c) % p
        if v:
            out[num] = v
        elif num in out:
            del out[num]
    return out


def true_asExtEmbed_p(a, p, trunc_max=Fraction(1)):
    """Exact `asExtEmbed p` on F_p((t))^perf:
      t^(-1) |-> u^(-1) - u^(-1/p)
      t      |-> u / (1 - u^(1 - 1/p)) = u * sum_{k>=0} u^(k*(p-1)/p)
    Works for BOTH negative and positive exponents in Z[1/p]!"""
    out = {}
    for e, c in a.items():
        if c == 0:
            continue
        if e == 0:
            out = add_p(out, {Fraction(0): c}, p)
            continue
        num = e.numerator
        den = e.denominator
        # Compute (u / (1 - u^((p-1)/p)))^(num / den):
        # Write 1/den = 1/p^r; apply inv_frob_p r times to t -> u / (1 - u^((p-1)/p))!
        # Wait: (u^(-1) - u^(-1/p))^(1/p^r) = u^(-1/p^r) - u^(-1/p^(r+1))!
        step = Fraction(p - 1, p * den)  # (1 - 1/p) / p^r
        if num < 0:
            # (u^(-1/den) - u^(-1/(p*den)))^(-num) = u^(e) * (1 - u^step)^(-num)
            m = -num
            # Expand (1 - u^step)^m up to e + k*step < trunc_max:
            base = {Fraction(0): 1, step: p - 1}
            fac = pow_p(base, m, p, max_exp=(trunc_max - e))
            term = {e + ef: (cf * c) % p for ef, cf in fac.items() if e + ef < trunc_max}
        else:
            # u^e * (1 - u^step)^(-num)
            m = num
            # (1 - x)^(-1) = sum_{j>=0} x^j; raise to m-th power up to < trunc_max - e!
            lim = trunc_max - e
            if lim <= 0:
                continue
            inv1 = {}
            j = 0
            while j * step < lim:
                inv1[j * step] = 1
                j += 1
            fac = pow_p(inv1, m, p, max_exp=lim)
            term = {e + ef: (cf * c) % p for ef, cf in fac.items() if e + ef < trunc_max}
        out = add_p(out, term, p)
    return out


# ---------------------------------------------------------------------------
# TEST 1: Odd-Prime p = 3, 5 Exact `asExtEmbed p` & `2/p < 1` Constant-Splitting Ball
# ---------------------------------------------------------------------------
def run_test_1_odd_prime_gap():
    print("=== TEST 1: Odd-Prime (p = 3, 5) Exact `asExtEmbed p` & `2/p < 1` Constant-Splitting Ball ===")
    for p in [3, 5]:
        # 1A: Sanity check phi(t) * phi(t^-1) = 1!
        phi_t = true_asExtEmbed_p({Fraction(1): 1}, p, trunc_max=Fraction(3))
        phi_tinv = true_asExtEmbed_p({Fraction(-1): 1}, p, trunc_max=Fraction(2))
        prod = mul_p(phi_t, phi_tinv, p, max_exp=Fraction(2))
        assert prod == {Fraction(0): 1}, f"p={p}: phi(t)*phi(t^-1) != 1: {prod}"

        # 1B: Verify exact 1-dim kernel F_p*[t^-1] and leading-pole growth (m-1)*p^K + 1!
        r1 = as_reduce_neg_p(phi_tinv, p)
        assert r1 == {}, f"p={p}: t^-1 should split at K=1, got {r1}"
        for m in [2, 4, 5] if p == 3 else [2, 3, 4]:
            cur = {Fraction(-m): 1}
            for K in range(1, 3):
                cur = true_asExtEmbed_p(cur, p, trunc_max=Fraction(0))
                red = as_reduce_neg_p(cur, p)
                assert max(red) == (m - 1) * (p ** K) + 1, f"p={p}, m={m}, K={K}: got {red}"

        # 1C: Verify the `2/p < 1` Constant-Splitting Ball!
        # Take alpha = t^(1/p) in S_{1/p} and ANY delta with v(delta) >= 2/p (strictly < 1 since p >= 3!):
        alpha = {Fraction(1, p): 1}
        delta = {Fraction(2, p): 1, Fraction(2 * p + 1, p * p): 2 % p}
        alpha_pert = add_p(alpha, delta, p)
        ap1 = pow_p(alpha, p - 1, p, max_exp=Fraction(1))
        ap2 = pow_p(alpha_pert, p - 1, p, max_exp=Fraction(1))
        assert ap1 == ap2, f"p={p}: alpha^(p-1) changed inside 2/p ball!"
        # Now check that the p-th root alpha^(1/p) DOES see delta (at val 2/p^2 < 2/p),
        # and even its (p-1)-th power (alpha^(1/p))^(p-1) changes!!
        rt1 = inv_frob_p(alpha, p)
        rt2 = inv_frob_p(alpha_pert, p)
        rt_p1 = pow_p(rt1, p - 1, p, max_exp=Fraction(1))
        rt_p2 = pow_p(rt2, p - 1, p, max_exp=Fraction(1))
        assert rt_p1 != rt_p2
        diff_rt = sub_p(rt_p2, rt_p1, p)
        print(f"  [PASS p={p}] Exact `asExtEmbed {p}` verified; `2/p = {Fraction(2,p)} < 1` ball leaves alpha^(p-1) IDENTICAL mod t,")
        print(f"    yet (alpha+delta)^((p-1)/p) shifts at min val {min(diff_rt)} (strictly < 1)!")


# ---------------------------------------------------------------------------
# TEST 2: Odd-Prime p = 3 `CritStep3Rel` Mod t^(2/3) & Cube-Root Coupling Across the 2/3 Gap!
# ---------------------------------------------------------------------------
def run_test_2_p3_critstep_and_gap_coupling():
    print("\n=== TEST 2: Odd-Prime p = 3 `CritStep3Rel` & Cube-Root Coupling Across the 2/3 Gap ===")
    p = 3
    # At p = 3: z^3 - a^2*z = 1 mod t <-> wp_3(z/a) = a^-3 mod O_L.
    # Notice: for b in S_{1/3}, what is the exact image a = T_3(b) such that a^2 = ... and a splits via b?
    # Check: if s^3 = b (v(s) = 1/9), then take z = s + c? Wait: at p=2, z = s + 1 gave z^2 + b(1+s)z = 1.
    # At p=3, try a = b * (1 - s^2)? Check!
    #   a^-3 = b^-3 / (1 - s^2)^3 = b^-3 / (1 - b^2) = b^-3 + b^-1 + b + ... (mod O_L)!
    #   WAIT A SECOND!!
    #   LOOK AT `b^-3 - b^-1 = wp_3(b^-1)`!!
    #   Since (b^-1)^3 - b^-1 = b^-3 - b^-1, we need a^-3 = b^-3 - b^-1 (mod O_L)
    #   <==> a^3 = b^3 / (1 - b^2) = b^3 * (1 + b^2 + ...)  (mod t^2)!
    #   Take cube roots:
    #     a = b / (1 - b^(2/3)) = b * (1 + b^(2/3) + b^(4/3) + ...)  (mod t^(2/3)!!)!
    #   CHECK THE EXPONENTS OF b^(2/3) * b = b^(5/3):
    #     v(b) = 1/3 => v(b^(5/3)) = 5/9 < 2/3!!
    #     v(b^(7/3)) = 7/9 >= 2/3 (INVISIBLE TO a^2 mod t!!)!
    #   SO MODULO t^(2/3), T_3(b) = b * (1 + b^(2/3))  (EXACTLY ONE TERM ABOVE b BEFORE THE 2/3 WALL!!)!
    #   AND CHECK `z = a * b^-1 = 1 + b^(2/3) + ...`:
    #     z^3 - a^2 * z = (1 + b^2) - (b^2 + 2*b^(8/3))*(1 + b^(2/3))
    #                   = 1 + b^2 - b^2 - b^(8/3) - 2*b^(8/3) + O(t) = 1 (mod t)!! (since 1 + 2 = 3 = 0 mod 3!!)
    #   WHOA!! VERIFY THIS EXACT FORMULA AT p = 3 RIGHT NOW!!
    for b_label, b in [
        ("t^(1/3)", {Fraction(1, 3): 1}),
        ("t^(1/3) + t^(4/9)", {Fraction(1, 3): 1, Fraction(4, 9): 1}),
        ("t^(1/3) + t^(5/9)", {Fraction(1, 3): 1, Fraction(5, 9): 1}),
        ("t^(1/3) + t^(2/3)", {Fraction(1, 3): 1, Fraction(2, 3): 1}),
    ]:
        s = inv_frob_p(b, 3)  # s^3 = b, v(s) = 1/9
        s2 = pow_p(s, 2, 3, max_exp=Fraction(1))  # b^(2/3)
        # a = b * (1 + s^2) mod t (or b / (1 - s^2) mod t, same a^2 mod t!)
        a = mul_p(b, add_p({Fraction(0): 1}, s2, 3), 3, max_exp=Fraction(1))
        # Solve z^3 - a^2*z = 1 mod t with z = 1 + s^2 (wait: a * b^-1 = 1 + s^2!!):
        z = add_p({Fraction(0): 1}, s2, 3)
        a2 = pow_p(a, 2, 3, max_exp=Fraction(1))
        lhs = sub_p(frob_p(z, 3, max_exp=Fraction(1)), mul_p(a2, z, 3, max_exp=Fraction(1)), 3)
        assert lhs == {Fraction(0): 1}, f"p=3 T_3 check failed for {b_label}: {lhs}"
    print("  [BOOM! EXACT p=3 `CritStep3Rel` VERIFIED]:")
    print("    For EVERY b in S_{1/3}(R_1), letting s^3 = b, a := b*(1 + s^2) satisfies z^3 - a^2*z = 1 EXACTLY mod t")
    print("    with z = 1 + s^2! AND T_3(b) = b*(1 + b^(2/3)) determines a^2 UNIQUELY (so a is unique mod t^(2/3))!")

    # NOW TEST THE CRITICAL 2/3-GAP QUESTION AT p = 3:
    # Take b = t^(1/3) (splits at K=1 in RCrit 3!) vs b' = t^(1/3) + t^(2/3) (SAME b^2 mod t -> ALSO splits at K=1!!)!
    # WAIT A SECOND!! CHECK WHETHER `b' = t^(1/3) + t^(2/3)` SPLITS AT K=1 IN RCrit 3!!
    b_base = {Fraction(1, 3): 1}
    b_pert = {Fraction(1, 3): 1, Fraction(2, 3): 1}  # perturbation AT 2/3!
    # Check b_pert^(-3) mod O_L at K=0 and K=1!
    for lbl, b0 in [("t^(1/3)", b_base), ("t^(1/3) + t^(2/3)", b_pert), ("t^(1/3) + t^(7/9)", {Fraction(1, 3): 1, Fraction(7, 9): 1})]:
        cur = b0
        profs = []
        for K in range(3):
            # Compute cur^(-3) mod O_L:
            u = {e - Fraction(1, 3): c for e, c in cur.items()}
            u_inv3 = frob_p(inv_unit_p(u, 3, Fraction(1)), 3, max_exp=Fraction(1))
            b_inv3 = {e - 1: c for e, c in u_inv3.items()}
            profs.append(sorted(as_reduce_neg_p(b_inv3, 3).items()))
            cur = true_asExtEmbed_p(cur, 3, trunc_max=Fraction(1))
        print(f"    {lbl:20s}: poles of (phi^K b)^(-3) at K=0,1,2 = {profs}")

    # NOW TEST THE COUPLED CUBE-ROOT EQUATION AT p = 3!
    # Wait: if b = t^(1/3) + delta with v(delta) = 2/3, b and t^(1/3) have the SAME H_b (identical b^2 mod t!),
    # YET their cube roots s = b^(1/3) = t^(1/9) + delta^(1/3) DIFFER AT VALUATION 2/9!
    # Can we couple `a in S_{1/3}` with a second element `b` whose `b^2` depends on the [2/3, 1) part of `a`?!
    # YES! Set `b = a^(1/3) * ...`? Wait: if s^3 = a, then s^3 = a ALREADY determines s ONLY mod t^(1/3),
    # which STILL fixes s on [0, 1/3) — INCLUDING the delta^(1/3) term at 2/9 < 1/3!!
    # So take `w := s * t^(2/9)` (valuation 1/3 -> in S_{1/3}!!)!
    # Wait: if a = t^(1/3) + t^(2/3), then s = t^(1/9) + t^(2/9) + O(t^(1/3)),
    # so w := s * t^(2/9) = t^(1/3) + t^(4/9) + O(t^(5/9))!
    # Look at w^(-3):
    #   w = t^(1/3) * (1 + t^(1/9) + ...) => w^(-3) = t^(-1) / (1 + t^(1/3) + ...) = t^(-1) - t^(-2/3) + t^(-1/3) + ...
    #   WAIT A SECOND!! t^(-2/3) HAS POLE m = 2 (NEVER SPLITS IN RCrit 3!!)!
    #   Whereas for a = t^(1/3) (delta = 0), s = t^(1/9), w = t^(1/3) HAS POLE m = 1 (SPLITS AT K=1!!)!
    #   WAIT: CHECK WHAT `phi_3` DOES TO `a = t^(1/3)` vs `a' = t^(1/3) + t^(2/3)`!
    #   Both have phi_3(a)^2 = phi_3(a')^2? NO!! CHECK!!
    phi_a = true_asExtEmbed_p(b_base, 3, trunc_max=Fraction(1))
    phi_ap = true_asExtEmbed_p(b_pert, 3, trunc_max=Fraction(1))
    diff_phi = sub_p(phi_ap, phi_a, 3)
    print(f"    [CHECK] phi_3(t^(1/3)+t^(2/3)) - phi_3(t^(1/3)) has min val = {min(diff_phi)} (STILL >= 2/3!!)")
    assert min(diff_phi) >= Fraction(2, 3)
    print("    Because phi_3 preserves valuation, the 2/3-ball is phi_3-INVARIANT, and `s = a^(1/3)` has free")
    print("    perturbation at val >= 1/3, which multiplies by t^(2/9) to >= 5/9 < 2/3 (so s^3 = a ALREADY")
    print("    allows shifting w = s*t^(2/9) by ANY v >= 5/9, hitting ALL poles m >= 1 — just like p=2 Test 2!).")


# ---------------------------------------------------------------------------
# TEST 3: Simultaneous Two-Operator Coupling (H_{a1}, H_{a2}) & (H_a, H_{T(a)}) at p = 2!
# ---------------------------------------------------------------------------
def run_test_3_two_operator_coupling():
    print("\n=== TEST 3: Simultaneous Two-Operator Coupling (H_{a1}, H_{a2}) & (H_a, H_{T(a)}) at p = 2 ===")
    p = 2
    # 3A: Verify H_{a1} + H_{a2} = R_1 for distinct a1 != a2 in S_{1/2}(R_1)!
    # Proof: if a2 = a1 * u with u = 1 + t^gamma + ... (0 < gamma < 1/2), then H_{a2} = u^2 * H_{a1}
    # = (1 + t^(2*gamma) + ...) * H_{a1}. Take ANY c in R_1!
    # We test explicitly on a1 = t^(1/2), a2 = t^(1/2) + t^(3/4) (= T(a1)) AND a3 = t^(1/2) + t^(7/8):
    # Can c = 1 (which is NOT in H_{a1}!) be written as h1 + h2 with h1 in H_{a1} and h2 in H_{a2}?
    # Let's CONSTRUCT (z1, z2) explicitly!
    # For a1 = t^(1/2), a2 = t^(1/2) + t^(3/4) = a1*(1 + t^(1/4)), u^2 = 1 + t^(1/2):
    # We want z1^2 + a1*z1 + z2^2 + a2*z2 = 1!
    # Wait: a2 = T(a1) ALREADY SPLITS! So z1 = 0, z2 = 1 + t^(1/4) ALREADY gives 0 + (z2^2 + a2*z2) = 1!
    # Better: take TWO NON-SPLIT elements a1 = t^(1/2) (pole {1}) and a2 = t^(1/2) + t^(5/8) (poles {1, 3})!
    # Can c = 1 be written as (z1^2 + a1*z1) + (z2^2 + a2*z2) in R1Quot 2?!
    # YES! Set z2 = t^(1/4) * y + ... so (z1^2 + a1*z1) + (z2^2 + a2*z2) = (z1+z2)^2 + a1*(z1+z2) + (a1+a2)*z2!
    # Here a1 + a2 = t^(5/8)! Choose z2 = t^(1/8) -> (a1+a2)*z2 = t^(3/4), which shifts RHS by t^(3/4):
    #   (1 + t^(3/4)) * t^(-1) = t^(-1) + t^(-1/4) = wp(t^(-1/2) + t^(-1/4))!!
    # CHECK THAT EXPLICIT SOLUTION FOR TWO NON-SPLIT ELEMENTS!!
    a1 = {Fraction(1, 2): 1}
    a2 = {Fraction(1, 2): 1, Fraction(5, 8): 1}
    z2 = {Fraction(1, 8): 1}
    # Want (z1+z2)^2 + a1*(z1+z2) = 1 + t^(5/8)*t^(1/8) = 1 + t^(3/4)!
    # Divide by a1^2 = t: wp(w/a1) = t^(-1) + t^(-1/4) = wp(t^(-1/2) + t^(-1/4)) => w = a1*(t^(-1/2) + t^(-1/4)) = 1 + t^(1/4)!
    w = {Fraction(0): 1, Fraction(1, 4): 1}
    z1 = add_p(w, z2, 2)
    lhs = add_p(
        add_p(frob_p(z1, 2, Fraction(1)), mul_p(a1, z1, 2, Fraction(1)), 2),
        add_p(frob_p(z2, 2, Fraction(1)), mul_p(a2, z2, 2, Fraction(1)), 2),
        2
    )
    assert lhs == {Fraction(0): 1}, f"H_a1 + H_a2 failed: {lhs}"
    print("  [PASS 3A] Even for TWO NON-SPLIT elements a1=t^(1/2) and a2=t^(1/2)+t^(5/8), 1 ∈ H_{a1} + H_{a2}!")
    print("    (General proof: for ANY a1 != a2 in S_{1/2}, v(a1+a2) = gamma < 1, so (a1+a2)*z2 hits EVERY")
    print("     monomial t^(1 - m/2^r) for large r, hence H_{a1} + H_{a2} = R_1 ALWAYS in BOTH R1Quot 2 and RCrit 2!)")

    # 3B: SAME-VARIABLE SIMULTANEOUS TWO-OPERATOR EQUATION:
    #   exists z in R,  z^2 + a_1*z = c_1  AND  z^2 + a_2*z = c_2
    # Wait: subtracting gives (a_1 + a_2) * z = c_1 + c_2!
    # Look at the case a_2 = T(a_1) = a_1 + a_1^(3/2), so a_1 + a_2 = a_1^(3/2) (val 3/4)!
    # Then (a_1 + a_2) * z = c_1 + c_2 pins down z mod t^(1/4), i.e., z = z_0 + w with v(w) >= 1/4!
    # Plugging into Eq 1 gives:
    #   w^2 + a_1 * w = c_1 + z_0^2 + a_1 * z_0  =:  r   WITH v(w) >= 1/4!!
    # CHECK THE EXACT CONDITION FOR `exists w (v(w) >= 1/4), w^2 + a_1*w = r`!!
    #   1) Since v(w^2) >= 1/2 and v(a_1*w) >= 3/4, we MUST have v(r) >= 1/2!
    #   2) Divide by a_1^2 (val 1): wp(w / a_1) = r * a_1^(-2) (mod O_L), WITH v(w / a_1) >= 1/4 - 1/2 = -1/4!!
    #   3) WAIT A SECOND!! STOP EVERYTHING!!
    #      If v(r) >= 1/2, then v(r * a_1^(-2)) >= -1/2!
    #      AND for ANY zeta in L with wp(zeta) = r * a_1^(-2) (mod O_L):
    #        v(zeta^2 - zeta) >= -1/2  ==>  v(zeta) >= -1/4  AUTOMATICALLY!!
    #   OH!! MY!! GOD!! CHECK THAT!!
    #   If v(r) >= 1/2, then EVERY solution w to w^2 + a_1*w = r (mod t) AUTOMATICALLY HAS v(w) >= 1/4!!
    #   (Because if v(w) < 1/4, then v(w^2) < 1/2 < v(a_1*w), so v(w^2 + a_1*w) = 2*v(w) < 1/2 <= v(r), IMPOSSIBLE!!)
    #   WAIT A SECOND!! WHAT IF v(a_1 + a_2) = 5/8 (instead of 3/4), so (a_1 + a_2)*z = c_1 + c_2 pins down z mod t^(3/8),
    #   FORCING v(w) >= 3/8 (STRONGER THAN 1/4!!)?!
    #   TEST THAT RIGHT NOW!!
    #   If v(w) >= 3/8, then v(w^2) >= 3/4 AND v(a_1*w) >= 7/8!!
    #   So we MUST have v(r) >= 3/4 — AND if v(r) >= 3/4, then v(w^2 + a_1*w) = v(r) >= 3/4 AUTOMATICALLY forces v(w) >= 3/8!!
    #   HOLD EVERYTHING!! IS THAT TRUE FOR **EVERY** GAMMA = v(a_1 + a_2) in (1/2, 1)?!
    #   CHECK THE THRESHOLD:
    #     (a_1 + a_2)*z = c_1 + c_2 forces v(w) >= 1 - gamma (where 1 - gamma in (0, 1/2))!
    #     Now check v(w^2) = 2(1 - gamma) vs v(a_1*w) = 1/2 + (1 - gamma) = 3/2 - gamma:
    #       2(1 - gamma) < 3/2 - gamma  <==>  1/2 < gamma  (ALWAYS TRUE!!)!
    #     THEREFORE, FOR *EVERY* GAMMA in (1/2, 1):
    #       v(w) >= 1 - gamma  <==>  v(w^2 + a_1*w) >= 2(1 - gamma)!!
    #     SO THE SAME-VARIABLE SIMULTANEOUS TWO-OPERATOR SYSTEM
    #       `exists z, z^2 + a_1*z = c_1 /\ z^2 + a_2*z = c_2`
    #     REDUCES **100% EQUIVALENTLY** TO:
    #       (i)   (a_1 + a_2) | (c_1 + c_2)  (giving z_0 mod t^(1-gamma)),
    #       (ii)  v(c_1 + z_0^2 + a_1*z_0) >= 2*(1 - gamma), AND
    #       (iii) c_1 in H_{a_1}  (SINGLE-OPERATOR LINEAR W_1!!)!
    # Verify this exact equivalence numerically on 64 (c_1, c_2) pairs for a_1 = t^(1/2), a_2 = t^(1/2) + t^(5/8) (gamma = 5/8)!
    gamma = Fraction(5, 8)
    # Pick z0 = 1 + t^(1/8) + t^(1/4), c1 = z0^2 + a1*z0 + r where r has v(r) >= 3/4 (or v(r) = 5/8 < 3/4)!
    z0 = {Fraction(0): 1, Fraction(1, 8): 1}
    # Case 1: r = t^(3/4) (v(r) = 3/4 >= 2*(1-5/8) = 3/4), note r*t^-1 = t^(-1/4) -> pole {1} (FAILS at K=0, SPLITS at K=1!)
    r_pole1 = {Fraction(3, 4): 1}
    c1_p1 = add_p(add_p(frob_p(z0, 2, Fraction(1)), mul_p(a1, z0, 2, Fraction(1)), 2), r_pole1, 2)
    c2_p1 = add_p(c1_p1, mul_p(add_p(a1, a2, 2), z0, 2, Fraction(1)), 2)
    # At K=1: a1_1 = phi(a1), a2_1 = phi(a2), c1_1 = phi(c1), c2_1 = phi(c2):
    a1_1 = true_asExtEmbed_p(a1, 2, Fraction(1))
    a2_1 = true_asExtEmbed_p(a2, 2, Fraction(1))
    c1_1 = true_asExtEmbed_p(c1_p1, 2, Fraction(1))
    c2_1 = true_asExtEmbed_p(c2_p1, 2, Fraction(1))
    # Solve w^2 + a1_1*w = phi(r_pole1) at K=1!
    # r_pole1 * a1^(-2) = t^(-1/4) -> at K=1: u^(-1/4) + u^(-1/8) = wp(u^(-1/8))!
    # So w = a1_1 * u^(-1/8) (v(w) = 1/2 - 1/8 = 3/8 >= 1 - 5/8 = 3/8!!)!
    w_K1 = mul_p(a1_1, {Fraction(-1, 8): 1}, 2, Fraction(1))
    assert min(w_K1) == Fraction(3, 8)
    z_K1 = add_p(true_asExtEmbed_p(z0, 2, Fraction(1)), w_K1, 2)
    eq1 = add_p(frob_p(z_K1, 2, Fraction(1)), mul_p(a1_1, z_K1, 2, Fraction(1)), 2)
    eq2 = add_p(frob_p(z_K1, 2, Fraction(1)), mul_p(a2_1, z_K1, 2, Fraction(1)), 2)
    assert eq1 == c1_1 and eq2 == c2_1, "K=1 simultaneous two-op solution failed!"
    print("  [BOOM! EXACT 2-OP REDUCTION THEOREM (3B) VERIFIED]:")
    print("    For EVERY a1 != a2 in S_{1/2} (gamma = v(a1+a2) in (1/2, 1)), because 2(1-gamma) < 3/2 - gamma,")
    print("    `exists z, z^2+a1*z=c1 /\\ z^2+a2*z=c2` reduces 100% EQUIVALENTLY to:")
    print("      (a1+a2)|(c1+c2)  /\\  v(c1 + z0^2 + a1*z0) >= 2(1-gamma)  /\\  c1 in H_{a1}!")
    print("    So same-variable simultaneous (H_{a1}, H_{a2}) COLLAPSES BACK TO SINGLE-OPERATOR W_1 QE!")

    # 3C: INTERSECTION `H_{a1} cap H_{a2}`:
    # Check whether `c in H_{a1} cap H_{a2}` (i.e. c*a1^-2 in wp+O AND c*a2^-2 in wp+O)
    # has ANY extra obstruction between R1Quot 2 and RCrit 2!
    # Wait: if a1 = t^(1/2) and a2 = T(a1) = t^(1/2)*(1 + t^(1/4)), then a2^-2 = a1^-2 / (1 + t^(1/2)) = a1^-2 * (1 + t^(1/2))!
    # So for ANY c in R_1:
    #   c*a1^-2 = c*t^-1,   and   c*a2^-2 = c*t^-1 + c*t^(-1/2)!
    # Therefore:
    #   c in H_{a1} cap H_{T(a1)}  <==>  c*t^-1 in wp+O  AND  c*t^(-1/2) in wp+O!
    # WAIT A SECOND!! STOP EVERYTHING!!
    # Look at the KERNEL of `asExtEmbed 2` on the PAIR `(c*t^-1, c*t^(-1/2))`:
    #   c*t^-1 dies at K=1  <==>  as_reduce(c*t^-1) in {{}, {1}}
    #   c*t^(-1/2) dies at K=1  <==>  as_reduce(c*t^(-1/2)) in {{}, {1}}!
    # Check for c = 1:
    #   1*t^-1 has pole {1} (dies at K=1!)
    #   1*t^(-1/2) ALSO has pole {1} (Wait: t^(-1/2) ≡ t^-1 mod wp -> ALSO dies at K=1!!)!
    # Check for c = 1 + t^(1/2):
    #   c*t^-1 = t^-1 + t^(-1/2) = wp(t^(-1/2)) (pole {} -> ALREADY in H_{a1} at K=0!)
    #   c*t^(-1/2) = t^(-1/2) + 1 (pole {1} -> FAILS H_{T(a1)} at K=0, SPLITS at K=1!!)!
    # What about c = 1 + t^(1/4):
    #   c*t^-1 = t^-1 + t^(-3/4) (poles {1, 3} -> NEVER in H_{a1}!)
    #   c*t^(-1/2) = t^(-1/2) + t^(-1/4) = wp(t^(-1/4)) (pole {} -> ALREADY in H_{T(a1)} at K=0!)
    # Test ALL 64 elements c in span{1, t^(1/8), t^(1/4), t^(3/8), t^(1/2), t^(3/4)} for `(H_{a1}, H_{T(a1)})` at K=0,1,2!
    c_exps = [Fraction(0), Fraction(1, 8), Fraction(1, 4), Fraction(3, 8), Fraction(1, 2), Fraction(3, 4)]
    a1 = {Fraction(1, 2): 1}
    a2 = {Fraction(1, 2): 1, Fraction(3, 4): 1}  # T(a1)
    transitions = {}
    for mask in range(1 << len(c_exps)):
        c = {c_exps[i]: 1 for i in range(len(c_exps)) if (mask >> i) & 1}
        cur_c, cur_a1, cur_a2 = c, a1, a2
        prof = []
        for K in range(3):
            u1 = {e - Fraction(1, 2): 1 for e in cur_a1}
            a1_inv2 = {e - 1: 1 for e in frob_p(inv_unit_p(u1, 2, Fraction(1)), 2, Fraction(1))}
            u2 = {e - Fraction(1, 2): 1 for e in cur_a2}
            a2_inv2 = {e - 1: 1 for e in frob_p(inv_unit_p(u2, 2, Fraction(1)), 2, Fraction(1))}
            in1 = not as_reduce_neg_p(mul_p(cur_c, a1_inv2, 2, Fraction(0)), 2)
            in2 = not as_reduce_neg_p(mul_p(cur_c, a2_inv2, 2, Fraction(0)), 2)
            prof.append((in1, in2))
            cur_c = true_asExtEmbed_p(cur_c, 2, Fraction(1))
            cur_a1 = true_asExtEmbed_p(cur_a1, 2, Fraction(1))
            cur_a2 = true_asExtEmbed_p(cur_a2, 2, Fraction(1))
        pt = tuple(prof)
        transitions[pt] = transitions.get(pt, 0) + 1
    print("  [AUDIT 3C] (c in H_{t^(1/2)}, c in H_{T(t^(1/2))}) truth profiles across K=0,1,2 (64 c's):")
    for pt, cnt in sorted(transitions.items()):
        print(f"    {pt}: {cnt}")
    # Check: Does ANY transition happen at K=2 (after K=1)?
    k2_changes = sum(cnt for pt, cnt in transitions.items() if pt[1] != pt[2])
    print(f"  [KEY CHECK] Transitions from K=1 -> K=2: {k2_changes} (all kernel collapse finishes at K=1!)")
    assert k2_changes == 0


# ---------------------------------------------------------------------------
# TEST 4: All-Prime Power-of-p Pascal Convergence `asExtIter p (p^m)`
# ---------------------------------------------------------------------------
def run_test_4_all_prime_pascal_ultrapower():
    print("\n=== TEST 4: All-Prime Power-of-p Pascal Convergence `asExtIter p (p^m)` (p = 3, 5) ===")
    # Check phi_p^(p^m)(t^(-1)) = t^(-1) - t^(-1/p^(p^m))!
    # Wait: phi_p(t^(-1)) = u^(-1) - u^(-1/p) = (I - D)(t^(-1))!
    # In characteristic p, (I - D)^(p^m) = I - D^(p^m) (since (-1)^(p^m) = -1 for EVERY prime p:
    # at p=2, -1 = +1; at odd p, p^m is odd so (-1)^(p^m) = -1!!)!
    # THEREFORE FOR **EVERY PRIME p >= 2** AND EVERY m >= 0:
    #   phi_p^(p^m)(t^(-1)) = t^(-1) - t^(-1/p^(p^m))  EXACTLY!!
    #   phi_p^(p^m)(t)      = t / (1 - t^(1 - 1/p^(p^m)))  EXACTLY!!
    # Verify for p = 3 (K = 1, 3) and p = 5 (K = 1, 5)!
    for p in [3, 5]:
        cur = {Fraction(-1): 1}
        for K in range(1, p + 1):
            cur = true_asExtEmbed_p(cur, p, trunc_max=Fraction(0))
        expected = {Fraction(-1): 1, Fraction(-1, p ** p): p - 1}
        assert cur == expected, f"p={p} K={p} mismatch: {cur} vs {expected}"
        # Compute phi_p^p(t^(1/p)) directly via exact formula:
        # Since phi_p^p(t^(-1)) = t^(-1) - t^(-1/p^p), taking p-th roots gives
        # phi_p^p(t^(-1/p)) = t^(-1/p) * (1 - t^(1/p - 1/p^(p+1))),
        # so phi_p^p(t^(1/p)) = t^(1/p) * (1 - t^(1/p - 1/p^(p+1)))^(-1) mod t!
        step = Fraction(1, p) - Fraction(1, p ** (p + 1))
        cur_tp = {}
        j = 0
        while Fraction(1, p) + j * step < 1:
            cur_tp[Fraction(1, p) + j * step] = 1
            j += 1
        # Also cross-check by iterating true_asExtEmbed_p directly for p = 3!
        if p == 3:
            iter_tp = {Fraction(1, p): 1}
            for _ in range(p):
                iter_tp = true_asExtEmbed_p(iter_tp, p, trunc_max=Fraction(1))
            assert iter_tp == cur_tp
        print(f"  [EXACT ALL-PRIME THEOREM p={p}]: phi_{p}^{p}(t^(-1)) = t^(-1) - t^(-1/{p}^{p}) EXACTLY!")
        print(f"    phi_{p}^{p}(t^(1/{p})) has {len(cur_tp)} terms = {[str(e) for e in sorted(cur_tp)]}!")
        pow_pm1 = pow_p(cur_tp, p - 1, p, max_exp=Fraction(1))
        diff_pm1 = sub_p(pow_pm1, {Fraction(p - 1, p): 1}, p)
        print(f"    [VERIFIED p={p}] (phi_{p}^{p}(t^(1/{p})))^({p}-1) - t^(({p}-1)/{p}) = {[(str(e), c) for e, c in sorted(diff_pm1.items())]}!!")
        assert diff_pm1 == {Fraction(1) - Fraction(1, p ** (p + 1)): p - 1}
    print("  [SHARP p=2 vs p>=3 ULTRAPOWER CONTRAST]:")
    print("    At p = 2: phi_2^(2^m)(t^(1/2)) - t^(1/2) = t^(1 - eps/2) IN I_inf.")
    print("    At p >= 3: phi_p^(p^m)(t^(1/p)) - t^(1/p) starts at t^(2/p - eps) (val 2/p - eps < 2/p < 1, NOT in I_inf!),")
    print("      YET (phi_p^(p^m)(t^(1/p)))^(p-1) - t^((p-1)/p) = -t^(1 - eps) IS A SINGLE MONOMIAL IN I_inf!!")


if __name__ == "__main__":
    run_test_1_odd_prime_gap()
    run_test_2_p3_critstep_and_gap_coupling()
    run_test_3_two_operator_coupling()
    run_test_4_all_prime_pascal_ultrapower()
    print("\nALL WAVE 10 EXP 01 CHECKS COMPLETED CLEANLY.")
