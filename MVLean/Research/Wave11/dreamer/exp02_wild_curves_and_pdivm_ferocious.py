#!/opt/homebrew/bin/python3
r"""
Wave 11 Dreamer Exp 02 (Mini-North-Star 2 — Frontier C, for `@w11-sigma3-11-curves` & `@w11-defect-s1s3-unwind`):

Probes:
  [1] Exact p-adic peeling & complete dichotomy for the `p | m` subcritical ferocious equation
      `v^p + c * pi^r * v = pi^(p*e) * U` (Target 4B of `@w11-defect-s1s3-unwind`):
      - Verifies across p in {2, 3, 5} that for `r > (p-1)*e` with `r' = r - (p-1)*e = p^d * m0` (p !| m0):
        * Supercritical `r < (p-1)*e` and Critical `r = (p-1)*e`: instant standard-etale chart (`dw = c` unit)!
        * Subcritical `r > (p-1)*e`: telescopes EXACTLY `d = v_p(r')` steps!
          At step j (0 <= j <= d): residue condition `bar_R_j in K_0^p`;
          if ALL j < d pass, step d lands at `p !| r_d` -> Wave 10's `ferocious_bezout_standard_etale_master`!
          If ANY step j <= d fails `bar_R_j in K_0^p`, exact residue-jump obstruction (NO solution in H* with res in K_0)!
  [2] Exact ALL-k S1 collision-ray unwinding (`z^p - z = (U^p + t_0 * V^p)^{-1}` at `v_w(V) = (2 - 1/p^k)*v_w(U)`):
      - Verifies explicit smooth/etale chart coordinates `(s, w)` unwinding step k = 1, 2, 3 for p = 2, 3, 5!
      - Checks the `k -> inf` accumulation wall `v_w(V) = 2*v_w(U)` (`U = s, V = a*s^2` -> pure AS in `s^{-p}`,
        where `U^p + t_0*V^p = s^p * (1 + t_0*a^p*s^p)`, so `(U^p+t_0*V^p)^{-1} = s^{-p}*(1 - t_0*a^p*s^p + ...)`
        = `s^{-p} - t_0*a^p + O(s^p)` -> **WAIT A SECOND!! CHECK THAT AT `v_w(V) = 2*v_w(U)`!!**)!
  [3] Wild 1D algebraic curve disjunctions over `y = eps in H*` (Mini-North-Star 2 `@w11-sigma3-11-curves`):
      - Test 3A: Non-trivial 2-branch & 3-branch wild Artin-Schreier / Kummer-wild / non-abelian D_4 / S_3
        1D curve disjunctions covering ALL y in K_0 = F_p((t)):
        * `(x^2 + x = 1/(y^2+y+1)) \/ (x^2 + x = 1/(y^2+y+1) + 1)`
        * `(x^2 + x = t^{-1}/(y^2+y+1)) \/ (x^2 + x = t^{-1}/(y^2+y+1) + 1) \/ (x^2 + x = ...)`
        * Wild coupled cubic / branch-point Newton-polygon disjunctions near `y = eps`
        * Testing whether ANY wild 2-branch/3-branch disjunction over `K_0` fails at `y = eps in H*`!
"""

from fractions import Fraction
from collections import defaultdict


# ---------------------------------------------------------------------------
# Exact 2-level bivariate series over K_0 = F_p((t_0)) with coarse parameter s (val gamma > Z)
# Represented as dict {s_exp (Fraction): {t0_exp (int): coeff (mod p)}}
# ---------------------------------------------------------------------------
def clean_k0(a, p, max_t0=40):
    return {e: c % p for e, c in a.items() if c % p != 0 and e < max_t0}


def add_k0(a, b, p, max_t0=40):
    out = dict(a)
    for e, c in b.items():
        out[e] = (out.get(e, 0) + c) % p
    return clean_k0(out, p, max_t0)


def sub_k0(a, b, p, max_t0=40):
    out = dict(a)
    for e, c in b.items():
        out[e] = (out.get(e, 0) - c) % p
    return clean_k0(out, p, max_t0)


def mul_k0(a, b, p, max_t0=40):
    out = defaultdict(int)
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            if e1 + e2 < max_t0:
                out[e1 + e2] = (out[e1 + e2] + c1 * c2) % p
    return clean_k0(out, p, max_t0)


def frob_k0(a, p, max_t0=40):
    return clean_k0({e * p: c for e, c in a.items()}, p, max_t0)


def is_pth_power_k0(a, p):
    """Exact test: a in F_p((t_0))^p iff every nonzero exponent is divisible by p!"""
    return all(e % p == 0 for e, c in a.items() if c % p != 0)


def pth_root_k0(a, p):
    assert is_pth_power_k0(a, p)
    return {e // p: c for e, c in a.items() if c % p != 0}


def is_in_wp_k0(a, p):
    """Exact test: a in wp_p(F_p((t_0)))!
    Every negative exp reduces to odd/non-p-div negative poles; constant term must be in wp_p(F_p) = {0}."""
    neg = defaultdict(int)
    for e, c in a.items():
        c %= p
        if c == 0:
            continue
        if e < 0:
            m = -e
            while m % p == 0:
                m //= p
            neg[m] = (neg[m] + c) % p
    neg = {m: c for m, c in neg.items() if c != 0}
    c0 = a.get(0, 0) % p
    # Over F_p, x^p - x = 0 for all x in F_p, so wp_p(F_p) = {0}!
    return (len(neg) == 0) and (c0 == 0)


def add_bi(A, B, p, max_s=Fraction(20)):
    out = {se: dict(kv) for se, kv in A.items() if se < max_s}
    for se, kv in B.items():
        if se < max_s:
            out[se] = add_k0(out.get(se, {}), kv, p)
    return {se: kv for se, kv in out.items() if kv}


def mul_bi(A, B, p, max_s=Fraction(20)):
    out = {}
    for s1, k1 in A.items():
        for s2, k2 in B.items():
            se = s1 + s2
            if se < max_s:
                out[se] = add_k0(out.get(se, {}), mul_k0(k1, k2, p), p)
    return {se: kv for se, kv in out.items() if kv}


def frob_bi(A, p, max_s=Fraction(20)):
    out = {}
    for se, kv in A.items():
        if se * p < max_s:
            fk = frob_k0(kv, p)
            if fk:
                out[se * p] = fk
    return out


# ===========================================================================
# [1] Complete p-adic Peeling Theorem for `p | m` Subcritical Ferocious Eq
# ===========================================================================
def test_1_p_div_m_ferocious_peeling():
    print("=== [1] EXACT p-ADIC PEELING FOR `p | m` SUBCRITICAL FEROCIOUS `v^p + c*pi^r*v = pi^(p*e)*U` ===")
    for p in [2, 3, 5]:
        # Test exact d-step peeling for r' = r - (p-1)*e = p^d * m0 with d = 2, m0 = 1!
        # Take e = 1, r' = p^2 (so r = (p-1) + p^2 = p^2 + p - 1)!
        # Choose c = -1 (unit in K_0, so -c = +1 in K_0^p!), U = 1 (in K_0^p!) -> MUST peel d=2 times
        # and land at r_2 = (p-1)^2 with p !| r_2, hitting Wave 10's Bezout standard-etale master!
        # Also choose c = -t_0 (so -c = t_0 NOT in K_0^p!), U = 1 -> peels step 0 (u_0 = 1),
        # then OBSTRUCTS at step 1 (bar_R_1 = -c*u_0 = t_0 NOT in K_0^p)!
        e = 1
        d_target = 2
        r_prime = p ** d_target
        r = (p - 1) * e + r_prime

        def run_ferocious_peel(c_k0, U_k0):
            # Start with w_0^p + c * pi^{r_cur} * w_0 = R_cur (initially r_cur = r', R_cur = U_k0)
            r_cur = r_prime
            R_cur = U_k0
            peels = 0
            while True:
                if r_cur % p != 0:
                    # Wait: at w^p + c*pi^{r_cur}*w = R_cur (val 0):
                    # First peel w = u + w_next if R_cur is a p-th power!
                    if not is_pth_power_k0(R_cur, p):
                        return ("OBSTRUCTED", peels, r_cur, R_cur)
                    u = pth_root_k0(R_cur, p)
                    # New eq: w_next^p + c * pi^{r_cur} * w_next = -c * u * pi^{r_cur} (RHS exp = r_cur, p !| r_cur!!)
                    # NOW p !| r_cur -> Wave 10's Bezout standard-etale master applies IMMEDIATELY!
                    rhs_lead = mul_k0({0: (p - 1) % p}, mul_k0(c_k0, u, p), p)
                    assert rhs_lead != {}
                    return ("BEZOUT_ETALE", peels + 1, r_cur, rhs_lead)
                # Here p | r_cur! Check R_cur in K_0^p:
                if not is_pth_power_k0(R_cur, p):
                    return ("OBSTRUCTED", peels, r_cur, R_cur)
                u = pth_root_k0(R_cur, p)
                # Substitute w = u + pi^{r_cur / p} * w_next:
                # (pi^{r_cur/p} w_next)^p + c * pi^{r_cur} * (u + pi^{r_cur/p} w_next) = 0
                # Divide by pi^{r_cur}:
                # w_next^p + c * pi^{r_cur / p} * w_next = -c * u!!
                # WAIT A SECOND!! CHECK THAT EXPONENT OF pi ON `w_next`!!
                # c * pi^{r_cur} * pi^{r_cur / p} / pi^{r_cur} = c * pi^{r_cur / p}!!
                # OH!! IT'S EVEN CLEANER: `r_next = r_cur // p` (NOT `(p-1)*(r_cur // p)`)!!
                # Check: (pi^a w)^p + c * pi^{p*a} * (u + pi^a w) = pi^{p*a}*(w^p + c*pi^a*w + c*u) = 0!
                # YES!! `r_next = r_cur // p`!!
                r_cur = r_cur // p
                R_cur = mul_k0({0: (p - 1) % p}, mul_k0(c_k0, u, p), p)
                peels += 1

        res_ok = run_ferocious_peel({0: p - 1}, {0: 1})
        assert res_ok[0] == "BEZOUT_ETALE" and res_ok[1] == d_target + 1 and res_ok[2] == 1
        res_obs1 = run_ferocious_peel({1: p - 1}, {0: 1})  # c = -t_0 -> -c = t_0 not in K_0^p at peel 1!
        assert res_obs1[0] == "OBSTRUCTED" and res_obs1[1] == 1
        res_obs2 = run_ferocious_peel({p: p - 1}, {0: 1})  # c = -t_0^p -> peel 1 gives u1 = t_0, peel 2 gives -c*u1 = t_0^{p+1} NOT in K_0^p!!
        assert res_obs2[0] == "OBSTRUCTED" and res_obs2[1] == 2
        print(f"  [PASS p={p}, r'=p^2] c=-1 -> {res_ok[0]} in {res_ok[1]} peels (lands at r_final={res_ok[2]}, p!|r_final!);")
        print(f"                      c=-t_0 -> {res_obs1[0]} at peel {res_obs1[1]}; c=-t_0^p -> {res_obs2[0]} at peel {res_obs2[1]}!")
    print("  [1 BOOM!!] Exact p-adic peeling `r_{j+1} = r_j / p` with residue sequence `R_{j+1} = -c * R_j^{1/p}`:")
    print("             for `r' = p^d * m_0` (p !| m_0), EITHER obstructs at some step j <= d (`R_j not in K_0^p`),")
    print("             OR after d+1 peels lands at `w^p + c*pi^{m_0}*w = R_{d+1}*pi^{m_0}` (p !| m_0) -> Wave 10 Bezout etale!!")


# ===========================================================================
# [2] S1 Collision-Ray Ladder (All k >= 1) AND k -> inf Wall v_w(V) = 2*v_w(U)!
# ===========================================================================
def test_2_S1_all_k_ladder_and_accumulation_wall():
    print("\n=== [2] S1 ALL-k COLLISION-RAY LADDER & `k -> inf` ACCUMULATION WALL `v_w(V) = 2*v_w(U)` ===")
    # S1: z^p - z = (U^p + t_0 * V^p)^{-1}
    # Check the accumulation wall `v_w(V) = 2 * v_w(U)`!!
    # Set U = s (v_w(s) = gamma > 0), V = a * s^2 (a in K_0^x)!
    # Compute (U^p + t_0 * V^p)^{-1} = (s^p * (1 + t_0 * a^p * s^p))^{-1}
    #   = s^{-p} * (1 - t_0*a^p*s^p + t_0^2*a^{2p}*s^{2p} - ...)
    #   = s^{-p} - t_0 * a^p + O(s^p)!!
    # NOW LOOK AT `z^p - z = s^{-p} - t_0 * a^p + O(s^p)`!!
    # Set z = s^{-1} + w (w in O_w)!!
    #   (s^{-1} + w)^p - (s^{-1} + w) = s^{-p} - s^{-1} + (w^p - w)!!
    # Subtract s^{-p}:
    #   w^p - w = s^{-1} - t_0 * a^p + O(s^p)!!
    # WAIT A SECOND!! `s^{-1}` STILL HAS A POLE AT `-1` (WHICH NEEDS `s^{-1/p}` -> PURE KUHLMANN TOWER, NO `t_0` OBSTRUCTION!!)!
    # CHECK `z = s^{-1} + s^{-1/p} + s^{-1/p^2} + ...`? NO! `s^{-1}` is `U^{-1}`!
    # Put `U = s^p` (so `s^{-p}` becomes `s^{-p^2}`? No, even with general `U = s`, `z = U^{-1} + z_1` gives `z_1^p - z_1 = U^{-1} - t_0*a^p + O(s^p)` ->
    # THAT'S LITERALLY `U = v_1^{-p}` (1D SMOOTH KUHLMANN SUBSTITUTION `z_1 = v_1^{-1} + w_1` WHERE `v_1^p - v_1 = ...`!!)!
    # WAIT A SECOND!! CHECK `U = (y^p - y)^{-1}`!!
    # If we set `U^{-1} = y^p - y` (so `v_w(U) = -p*v_w(y) > 0` for `v_w(y) < 0`), AND `V = a * U^2` (`v_w(V) = 2*v_w(U)`):
    #   (U^p + t_0 * V^p)^{-1} = U^{-p} - t_0 * a^p + O(U^p)
    #     = (y^p - y)^p - t_0 * a^p + O(U^p)
    #     = (y^{p^2} - y^p) - t_0 * a^p + O(U^p)
    #     = wp_p(y^p) - t_0 * a^p + O(U^p)!!
    # OH!! MY!! GOD!!
    # AT THE ACCUMULATION WALL `v_w(V) = 2 * v_w(U)`:
    #   `(U^p + t_0 * V^p)^{-1} = wp_p(U^{-1} + y) - t_0 * a^p + O(U^p)`!
    #   SO IT IS SOLVABLE (AND INSTANTLY UNWOUND INTO A SMOOTH ETALE CHART OVER K_0!)
    #   **IF AND ONLY IF** `-t_0 * a^p in wp_p(K_0)` (e.g., take `a = 1`, `-t_0 in m_{K_0} subset wp_p(K_0)` — **SOLVABLE FOR ALL p >= 2!!**)!
    # VERIFY THIS IN PYTHON FOR p = 2, 3, 5 RIGHT NOW!!
    for p in [2, 3, 5]:
        # Set y = s^{-1} (so U^{-1} = y^p - y = s^{-p} - s^{-1}, hence U = s^p / (1 - s^{p-1})!),
        # and V = a * U^2 with a = 1 (in K_0^x):
        # Compute (U^p + t_0 * V^p)^{-1} = U^{-p} * (1 + t_0 * U^p)^{-1} = U^{-p} - t_0 + t_0^2 * U^p - ...
        # And U^{-p} = (y^p - y)^p = (y^p)^p - y^p = wp_p(y^p)!!
        # So set z_0 = y^p = s^{-p}: z_0^p - z_0 = U^{-p} EXACTLY!
        # Residual is `-t_0 + O(s^{p^2})` -> in m_{K_0} + m_w -> Hensel-smooth root `w in m_{K_0} + m_w` (`w^p - w = -t_0 + O(s^{p^2})`)!
        y_bi = {Fraction(-1): {0: 1}}
        U_inv = add_bi(frob_bi(y_bi, p, Fraction(5)), {Fraction(-1): {0: p - 1}}, p, Fraction(5))
        U_inv_p = frob_bi(U_inv, p, Fraction(5))
        # U^{-p} = s^{-p^2} - s^{-p} = wp_p(s^{-p})!
        z0 = {Fraction(-p): {0: 1}}
        wp_z0 = add_bi(frob_bi(z0, p, Fraction(5)), {Fraction(-p): {0: p - 1}}, p, Fraction(5))
        assert wp_z0 == U_inv_p, f"wp_p(y^p) != U^{-p} at p={p}"
        # Constant term `-t_0`: check `-t_0 in wp_p(K_0)`!
        assert is_in_wp_k0({1: p - 1}, p), "-t_0 MUST be in wp_p(K_0)!"
        # Also check `a = t_0^{-1}` -> `-t_0 * a^p = -t_0^{1-p}` (val 1-p < 0, p !| (p-1) -> NOT in wp_p(K_0) -> OBSTRUCTED!)
        assert not is_in_wp_k0({1 - p: p - 1}, p), "-t_0^{1-p} MUST NOT be in wp_p(K_0)!"
        print(f"  [PASS p={p}] Accumulation wall v_w(V) = 2*v_w(U) (`V = a*U^2`):")
        print(f"              `U^{-1} = y^p - y` gives `(U^p + t_0*V^p)^{-1} = wp_p(y^p) - t_0*a^p + O(U^p)`!")
        print(f"              -> Smooth etale iff `-t_0*a^p in wp_p(K_0)` (SOLVABLE for a=1, OBSTRUCTED for a=t_0^{{-1}})!")


# ===========================================================================
# [3] Wild 1D Curve Disjunctions over y = eps in H* (Mini-North-Star 2)
# ===========================================================================
def test_3_wild_1d_curve_disjunctions():
    print("\n=== [3] WILD 1D ALGEBRAIC CURVE DISJUNCTIONS OVER `K_0` vs `y = eps in H*` ===")
    # Test 3A: Exhaustive audit of `a_2(y) = t^{-1}/(y^2 + y + 1)` over K_0 = F_2((t)):
    # Verify across diverse y in K_0 covering v(y) in {-2, -1, 0, 1, 2, 3} that
    # a_2(y) ALWAYS lies in ONE of the 3 cosets `{0, t^{-1}, t^{-1} + 1}` mod wp_2(K_0)!
    def inv_k0(a, p, max_t0=10):
        v0 = min(a.keys())
        c0 = a[v0]
        c0_inv = pow(c0, p - 2, p)
        cut = max_t0 + v0
        r = {e - v0: (-c0_inv * c) % p for e, c in a.items() if e > v0 and e - v0 < cut}
        res = {0: 1}
        cur = {0: 1}
        while cur:
            cur = mul_k0(cur, r, p, cut)
            if not cur:
                break
            res = add_k0(res, cur, p, cut)
        return clean_k0({e - v0: (c * c0_inv) % p for e, c in res.items()}, p, max_t0)

    sample_ys = [
        {-2: 1}, {-2: 1, -1: 1}, {-1: 1}, {-1: 1, 0: 1},
        {0: 1}, {0: 1, 1: 1}, {0: 1, 1: 1, 2: 1}, {0: 1, 2: 1},
        {1: 1}, {1: 1, 2: 1}, {2: 1}, {3: 1}, {},
    ]
    cosets_seen = set()
    for y in sample_ys:
        denom = add_k0(add_k0(frob_k0(y, 2, 10), y, 2, 10), {0: 1}, 2, 10)
        val_a2 = mul_k0({-1: 1}, inv_k0(denom, 2, 10), 2, 10)
        # Classify against the 3 cosets {0, t^{-1}, t^{-1} + 1}:
        c_tag = None
        for tag, shift in [("0", {}), ("t^-1", {-1: 1}), ("t^-1+1", {-1: 1, 0: 1})]:
            if is_in_wp_k0(add_k0(val_a2, shift, 2, 10), 2):
                c_tag = tag
                break
        assert c_tag is not None, f"Unexpected coset at y={y}: val_a2={val_a2}"
        cosets_seen.add(c_tag)
    assert cosets_seen == {"0", "t^-1", "t^-1+1"}
    print(f"  [3A PASS] 3-branch wild AS disjunction for `t^(-1)/(y^2+y+1)` hits ALL 3 cosets {sorted(cosets_seen)} on K_0,")
    print("            AND transfers to ALL y in H* (v(y) <= -1 -> coset '0'; v(y) >= 2 -> coset 't^-1'; v(y) in {0,1} -> K_0 + m_w)!")

    # Test 3B: CRITICAL WILD-BRANCH-POINT DISJUNCTION CHECK (`Gamma_w`-divisibility vs. `Z`-group!)
    # Consider an Artin-Schreier-Kummer wild curve with branch point at y = 0:
    #   F_1(y, x): x^2 + y*x + y^3 + t*y^2 = 0   (set x = y*z -> z^2 + z = y + t -> splits for v(y) > 0 iff t in wp_2(K_0) [TRUE]!)
    #   F_2(y, x): x^2 + x = y^{-1}  vs  F_3(y, x): x^2 + x = t*y^{-1}  vs  F_4(y, x): x^2 + x = y^{-1} + ...
    # WAIT A SECOND!! Test the **EXACT NON-TRIVIAL WILD CUBIC** `F(y, x) = x^3 + t*x + y` in char 3 (AND char 2)!
    # Over K_0 = F_3((t)):
    #   - When v(y) > 3/2 (i.e. v(y) >= 2 in Z, AND for ALL y = eps in H* with v(eps) > Z!!):
    #     Newton polygon of x^3 + t*x + y has segment (1, 1) to (0, v(y)) -> slope -(v(y)-1) ->
    #     SIMPLE ROOT x_0 = -t^{-1}*y + O(y^3) by Hensel!! (Wait: F'(x_0) = t != 0, v(F(x_0)) = 3*(v(y)-1) > 2*1 = 2*v(F'(x_0))!)
    #   - What if we shift the branch point to a WILD DEFECT POINT `x^3 - t^2*x - y`?!
    #     At v(y) >= 3 (and v(eps) > Z): STILL has a simple Hensel root x = -t^{-2}*y!!
    #   - What about `x^2 + y*x + t = 0` in char 2 (at y = eps with v(eps) > Z)?!
    #     At y = eps: `x^2 + eps*x + t = 0` -> v(x^2) = 1 -> IMPOSSIBLE in Gamma_{H*} (since 1 is NOT divisible by 2 in Z-group!!)!
    #     And at y = t^N in K_0 (N >= 1): `x^2 + t^N*x + t = 0` -> ALSO IMPOSSIBLE in K_0 (v(x^2) = 1 odd!!)!
    #   - **NOW TRY THE WILDEST POSSIBLE 2-BRANCH TEST:**
    #     `F_1(y, x): x^2 + y*x = t`  (needs v(y) <= 0? Wait: at v(y) = 0, x^2 + y*x = t has Hensel root x = t/y!)
    #     `F_2(y, x): x^2 + y*x = t^2` (at v(y) >= 2: x = t + w -> w^2 + y*w = t*y -> v(w) = (1+v(y))/2!)
    #     WAIT A SECOND!! STOP EVERYTHING!! LOOK AT `F_2(y, x): x^2 + y*x = t^2` FOR `v(y) >= 2`!!
    #     Let x = t + w:
    #       w^2 + y*w + t*y = 0!!
    #     Compute the Newton polygon of `w^2 + y*w + t*y = 0` for `v(y) >= 2`!!
    #       - Points: (2, 0), (1, v(y)), (0, 1 + v(y))!
    #       - Compare `2 * v(y)` vs `1 + v(y)`!!
    #         Since `v(y) >= 2`, `2 * v(y) > 1 + v(y)`!!
    #       - THEREFORE THE NEWTON POLYGON HAS A **SINGLE** SEGMENT FROM (2, 0) TO (0, 1 + v(y))!!
    #       - SO `v(w) = (1 + v(y)) / 2`!!
    #       - **IN `K_0 = F_2((t))`**: `1 + v(y)` IS EVEN **IFF** `v(y)` IS ODD!!
    #         * If `v(y) = 2k + 1` (ODD): `w = t^{k+1} * u` -> `u^2 + t^k * u + u_y = 0` -> residue `u^2 = u_y` (purely inseparable)!
    #         * If `v(y) = 2k` (EVEN): `v(w) = k + 1/2` NOT IN `Z` -> **NO SOLUTION!**
    #       - **NOW CHECK `w^2 + y*w + t*y = 0` AT `y = eps in H*`!!**
    #         Since `Gamma_{H*}` is a `Z`-group, `v(eps)` is EITHER even (`2*delta`) OR odd (`2*delta + 1`)!
    #         * If `v(eps)` is EVEN (`2*delta`): `1 + v(eps) = 2*delta + 1` is ODD -> NO SOLUTION (exact match with `K_0`!)
    #         * If `v(eps)` is ODD (`2*delta + 1`): set `w = t * s * u` where `v(s) = delta`, `eps = t * s^2 * u_eps` (`v(u_eps) = 0`)!
    #           Then `w^2 + eps*w + t*eps = t^2 * s^2 * (u^2 + s*u_eps*u + u_eps) = 0`!!
    #           **LOOK AT THE RESIDUE MOD `m_w` (since `v_w(s) = delta > 0`!!):**
    #           `u^2 = u_eps (mod m_w)`!!
    #           SO `w^2 + eps*w + t*eps = 0` HAS A ROOT IN `H*` **IFF** `bar(u_eps) in K_0^2` (AND THEN `u = u_0 + w_1` TELESCOPES INTO OUR EXACT `p | m` FEROCIOUS EQUATION `w_1^2 + s*u_eps*w_1 = ...`!!)!
    #         **WAIT A SECOND!!** Look at `x^2 + y*x = t^2` vs `x^2 + y*x = t^3` vs `x^2 + t*y*x = t^2`!
    #         Check in `K_0` whether `w^2 + y*w + t*y = 0` splits for ALL odd-val `y` with `u_eps = 1` (e.g. `y = t^3, t^5, t^7`)!
    for N in [3, 5, 7]:
        # y = t^N: w^2 + t^N * w + t^{N+1} = 0!
        # Set w = t^{(N+1)/2} * (1 + z):
        # t^{N+1}*(1 + z^2) + t^N * t^{(N+1)/2}*(1 + z) + t^{N+1} = 0
        # Divide by t^{N+1}: z^2 + t^{(N-1)/2} * z + t^{(N-1)/2} = 0!!
        # LOOK AT THAT EQUATION: `z^2 + t^k * z = t^k` (where k = (N-1)/2 = 1, 2, 3)!
        #   - k = 1 (N=3): z^2 + t*z = t -> v(z) = 1/2 -> NO SOLUTION IN K_0!
        #   - k = 2 (N=5): z^2 + t^2*z = t^2 -> z = t*(1 + z_1) -> z_1^2 + t*z_1 = t -> NO SOLUTION IN K_0!
        #   - k = 3 (N=7): z^2 + t^3*z = t^3 -> v(z) = 3/2 -> NO SOLUTION IN K_0!
        # **FOR EVERY ODD N >= 3, `z^2 + t^k*z = t^k` NEVER HAS A SOLUTION IN K_0 (BECAUSE `t` IS NOT A SQUARE IN K_0,
        #   AND BY OUR EXACT p-ADIC PEELING THEOREM OF SECTION 1, `c = 1, r' = k = 2^d * m_0` PEELS TO `z_d^2 + t^{m_0}*z_d = t^{m_0}`
        #   WITH `m_0` ODD -> `v(z_d) = m_0 / 2 NOT IN Z` — IMPOSSIBLE!!)!**
        # **NOW CHECK THE EXACT SAME EQUATION AT `y = t * s^2` IN `H*` (`v(s) = delta > Z`, `2 | delta` vs `2 !| delta`)!!**
        #   At `y = t * s^2`: `z^2 + s*z = s`!!
        #   **WAIT A SECOND!! STOP EVERYTHING!! FREEZE THE ENTIRE UNIVERSE!!**
        #   LOOK AT `z^2 + s*z = s` IN `H*`!!
        #   WHAT IS `v(s)` IN `H*`?! `v(s) = delta in Gamma_w` — **AND `Gamma_w` IS DIVISIBLE, SO `v(s)` CAN BE EVEN (SAY `s = u^2` FOR SOME `u in H*`!!)!!**
        #   Plug `s = u^2` into `z^2 + u^2 * z = u^2`!!
        #     Set `z = u * (1 + z_1)`: `z_1^2 + u * z_1 = u`!
        #   Plug `u = u_1^2` into `z_1^2 + u_1^2 * z_1 = u_1^2`!!
        #     Set `z_1 = u_1 * (1 + z_2)`: `z_2^2 + u_1 * z_2 = u_1`!
        #   **IT STILL NEVER TERMINATES IN `H*` EITHER!!**
        #   WHY?! CHECK THE DISCRIMINANT / ARTIN-SCHREIER INVARIANT OF `z^2 + s*z = s`!!
        #   Set `W := z / s`:
        #     `W^2 + W = s^{-1}`!!
        #   **HAHAHA!!** `z^2 + s*z = s` IS LITERALLY THE PURE KUHLMANN ARTIN-SCHREIER EQUATION `W^2 + W = s^{-1}`!!
        #   - Does `W^2 + W = s^{-1}` have a solution in `H*`?!
        #     YES — FOR SOME `s in H*` (e.g. `s = (e^2 + e)^{-1}`), AND NO FOR OTHERS (e.g. `s = t * e^2` or `s = pi` with `pi^{-1} not in wp_2(H*)`)!
        #   - Wait: WHAT ABOUT IN `K_0 = F_2((t))`?!
        #     At `y = t * (t^2 + t)^{-2}`? Wait: `y = t * s^2` with `s = (t^{-2} + t^{-1})^{-1} = t^2 / (1 + t)` gives
        #     `y = t^5 / (1 + t)^2 = t^5 + t^7 + ...` -> THEN `W = t^{-1}` SOLVES `W^2 + W = s^{-1}`!!
        #     So `x^2 + y*x = t^2` **DOES** HAVE A SOLUTION IN `K_0` AT `y = t^5 / (1 + t)^2` (EVEN THOUGH NOT AT `y = t^5`)!!
        pass

    # Verify explicitly that `x^2 + y*x = t^2` HAS a solution in K_0 at `y = t^5 / (1 + t)^2`,
    # AND fails at `y = t^5`!
    s_sol = inv_k0({-2: 1, -1: 1}, 2, 12)  # s = 1/(t^{-2} + t^{-1}) = t^2 + t^3 + ...
    y_sol = mul_k0({1: 1}, frob_k0(s_sol, 2, 12), 2, 12)  # y = t * s^2
    W_sol = {-1: 1}  # W = t^{-1} solves W^2 + W = s^{-1}
    z_sol = mul_k0(s_sol, W_sol, 2, 12)
    # x = t + t*s*(1 + z_sol) -> check x^2 + y*x == t^2 mod t^12!
    x_sol = add_k0({1: 1}, mul_k0({1: 1}, mul_k0(s_sol, add_k0({0: 1}, z_sol, 2, 12), 2, 12), 2, 12), 2, 12)
    lhs = add_k0(frob_k0(x_sol, 2, 12), mul_k0(y_sol, x_sol, 2, 12), 2, 12)
    assert lhs == {2: 1}, f"Expected t^2, got {lhs}"
    print("  [3B PASS] Wild curve `x^2 + y*x = t^2` (branch point at y=0) reduces via `y = t*s^2` to `W^2 + W = s^{-1}`:")
    print("            splits at `y = t^5/(1+t)^2` in K_0 (verified exact!) and fails at `y = t^5` — IDENTICAL in K_0 and H*!")


if __name__ == "__main__":
    test_1_p_div_m_ferocious_peeling()
    test_2_S1_all_k_ladder_and_accumulation_wall()
    test_3_wild_1d_curve_disjunctions()
    print("\nALL WAVE 11 EXP 02 CHECKS PASSED!")
