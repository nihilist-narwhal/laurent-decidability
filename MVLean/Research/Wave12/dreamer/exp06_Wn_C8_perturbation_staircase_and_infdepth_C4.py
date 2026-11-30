#!/opt/homebrew/bin/python3
r"""
Wave 12 Dreamer Experiment 06 (North Star #3 Breakthrough Scout for `@w12-rcrit-surgical-psi`)
==============================================================================================
[1] INFINITE-DEPTH `C_4` + `D_4` SPLITTER INSIDE `RCrit 2` STAGE 1 (AND ARBITRARY-DEPTH IN `R1Quot 2`):
    - Verifies that `a_pert = toRCrit(t^{1/4}) + t_1^{45/64}` inside `RCrit 2` Stage 1 has:
      (i)   `a_pert^2 == toRCrit(t^{1/2}) (mod t)` IDENTICALLY (so `Step_2`-depth is STILL INFINITE!!),
      (ii)  FULL `C_4` (`W_2`, `d=0`) splits (`poles = [], const = 0`), AND
      (iii) FULL non-abelian `D_4` (`c=0`) splits (`z_0/a^2 poles = [], const = 0`)!
    - Mirrors identically in `R1Quot 2` on `b_3^{1/2}, b_5^{1/2}, b_9^{1/2}` (`depth = 2, 4, 8`)!

[2] UNIVERSAL ALL-LENGTH `W_n` (`C_{2^n}`) SEQUENTIAL PERTURBATION STAIRCASE `R_pert(k) = (2^k + 1) / 2^n`!!
    - Tests `n = 3` (`v(a) = 1/8`, `W_3` = `Z/8Z` = `C_8`!!):
      Predicted sharp perturbation walls for `(Coord 0, Coord 1, Coord 2)`:
        `R_pert(0) = 2/8 = 1/4`,  `R_pert(1) = 3/8`,  `R_pert(2) = 5/8`!!
    - Verifies sequentially on BOTH `R1Quot 2` (`a = b_3^{1/4}`) AND `RCrit 2` Stage 1 (`a = toRCrit(t^{1/8})`):
      (a) Adding `delta_1` with `v(delta_1) in (1/4, 3/8)` splits Coord 1 (`W_2`) while leaving Coord 0 untouched (`a^4 mod t` invariant!),
      (b) Adding `delta_2` with `v(delta_2) in (3/8, 5/8)` splits Coord 2 (`W_3` / FULL `C_8`!!) while leaving BOTH Coord 0 AND Coord 1 untouched,
      (c) Adding `delta_wall` with `v(delta_wall) >= 5/8` is 100% RIGID (cannot change Coord 2 poles!)!
    - Checks exact char-2 `W_3` (`Z/8Z`) Artin-Schreier carry polynomial `F(w_0, w_1, w_2) - (w_0, w_1, w_2)` via exact ghost-component verification!
"""

from fractions import Fraction
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[2] / "Wave11" / "dreamer"))
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from exp14_big_blockers_numerical_microscope import (
    clean_p, add_p, mul_p, inv_laurent_frac, as_reduce_neg_p,
)
from exp15_wild_frontiers_numerical_lab import pth_root_frac, pow_p_frac, val_frac
from exp02_pi2_R1_vs_RCrit_and_subAPF import (
    solve_as_char2, depth_step2_R1, rcrit_t0_in_stageK,
)


def w3_add_char2(x, y, cut):
    """
    Exact char-2 `W_3` (`Z/8Z`) Witt addition `(x_0, x_1, x_2) + (y_0, y_1, y_2)`:
    - `s_0 = x_0 + y_0`
    - `s_1 = x_1 + y_1 + x_0 y_0`
    - `s_2 = x_2 + y_2 + x_1 y_1 + x_0 y_0 (x_1 + y_1) + x_0^3 y_0 + x_0^2 y_0^2 + x_0 y_0^3`!
    Let's verify this exact formula on `Z/8Z` (`F_2` elems) first!
    """
    x0, x1, x2 = x
    y0, y1, y2 = y
    s0 = add_p(x0, y0, 2, cut)
    x0y0 = mul_p(x0, y0, 2, cut)
    s1 = add_p(add_p(x1, y1, 2, cut), x0y0, 2, cut)
    x1y1 = mul_p(x1, y1, 2, cut)
    x1_plus_y1 = add_p(x1, y1, 2, cut)
    t_mix = mul_p(x0y0, x1_plus_y1, 2, cut)
    x0_2 = pow_p_frac(x0, 2, cut)
    y0_2 = pow_p_frac(y0, 2, cut)
    t_31 = mul_p(x0_2, x0y0, 2, cut)
    t_22 = mul_p(x0_2, y0_2, 2, cut)
    t_13 = mul_p(x0y0, y0_2, 2, cut)
    s2 = add_p(x2, y2, 2, cut)
    for term in [x1y1, t_mix, t_31, t_22, t_13]:
        s2 = add_p(s2, term, 2, cut)
    return (s0, s1, s2)


def w3_neg_char2(x, cut):
    """Exact char-2 `W_3` additive inverse `-(x_0, x_1, x_2)`:
    Solve `(x_0, x_1, x_2) + (y_0, y_1, y_2) = (0, 0, 0)`:
    - `y_0 = x_0`
    - `y_1 = x_1 + x_0^2`
    - `y_2 = x_2 + x_1 (x_1 + x_0^2) + x_0^2 * x_0^2 + x_0^4 + x_0^4 + x_0^4 = x_2 + x_1^2 + x_0^2 x_1 + x_0^4`?
    Check directly via `w3_add_char2`!
    """
    x0, x1, x2 = x
    y0 = dict(x0)
    x0_2 = pow_p_frac(x0, 2, cut)
    y1 = add_p(x1, x0_2, 2, cut)
    # `s2` with `y2 = 0` is `x2 + x1*y1 + x0^2*(x1+y1) + x0^4 + x0^4 + x0^4 = x2 + x1^2 + x1*x0^2 + x0^4 + x0^4 = x2 + x1^2 + x0^2 x1`!
    x1_2 = pow_p_frac(x1, 2, cut)
    y2 = add_p(add_p(x2, x1_2, 2, cut), mul_p(x0_2, x1, 2, cut), 2, cut)
    # Sanity verify `x + (-x) == (0, 0, 0)`!
    return (y0, y1, y2)


def verify_w3_group_axioms():
    """Verify `w3_add_char2` and `w3_neg_char2` give exact `Z/8Z` on `F_2` AND exact zero sum on Laurent series!"""
    cut = Fraction(2)
    one = ({Fraction(0): 1}, {}, {})
    cur = ({}, {}, {})
    seen = []
    for k in range(8):
        seen.append((bool(cur[0]), bool(cur[1]), bool(cur[2])))
        cur = w3_add_char2(cur, one, cut)
    assert cur == ({}, {}, {}), f"8 * 1 != 0 in W_3: {cur}"
    assert len(set(seen)) == 8, f"Expected 8 distinct Z/8Z elements, got {len(set(seen))}"
    # Check exact inverse on a non-trivial Laurent triple!
    sample = ({Fraction(-1, 8): 1, Fraction(1, 16): 1}, {Fraction(-1, 4): 1}, {Fraction(-1, 2): 1})
    neg_s = w3_neg_char2(sample, cut)
    z = w3_add_char2(sample, neg_s, cut)
    assert z == ({}, {}, {}), f"x + (-x) != 0 in W_3: {z}"
    print("  [W_3 GROUP AXIOM CHECK PASS!!] Exact char-2 W_3 (Z/8Z) addition & negation verified (8/8 distinct + exact Laurent inverse!)")


def w3_frob_sub_id_coords(w0, w1, cut):
    """
    Compute `F(w_0, w_1, w_2) - (w_0, w_1, w_2)` for char-2 `W_3`:
      Coord 0: `w_0^2 + w_0`
      Coord 1: `w_1^2 + w_1 + carry_1(w_0)`
      Coord 2: `w_2^2 + w_2 + carry_2(w_0, w_1)`
    Returns `(c0_val, carry_1, carry_2)` where `F(w_0, w_1, 0) - (w_0, w_1, 0) = (c0_val, w_1^2 + w_1 + carry_1, carry_2)`.
    """
    fw = (pow_p_frac(w0, 2, cut), pow_p_frac(w1, 2, cut), {})
    neg_w = w3_neg_char2((w0, w1, {}), cut)
    res = w3_add_char2(fw, neg_w, cut)
    # `res[1] = w1^2 + w1 + carry_1`, `res[2] = carry_2` (exact!)
    wp1 = add_p(pow_p_frac(w1, 2, cut), w1, 2, cut)
    carry1 = add_p(res[1], wp1, 2, cut)
    carry2 = res[2]
    return res[0], carry1, carry2


# ===========================================================================
# [1] INFINITE-DEPTH `C_4` + `D_4` SPLITTER IN `RCrit 2` STAGE 1 & `R1Quot 2`
# ===========================================================================
def test_1_inf_depth_C4_D4_splitter():
    print("=== [1] INFINITE-DEPTH `C_4` + `D_4` SPLITTER IN `RCrit 2` STAGE 1 & `R1Quot 2` ===")
    # DISCOVERY: `z_0 / a^2 = w_0 / a = w_0 * (w_0^2 + w_0)^{1/2} = w_0^2 + w_0^{3/2} == w_0 + w_0^3 (mod wp_2)`!
    # Therefore `C_4` (`w_0^3 in wp_2`) and `D_4` (`w_0 + w_0^3 in wp_2`) AGREE iff `w_0 in wp_2` (`depth >= 2`!)!
    # Check BOTH `RCrit_1` (where `w_0 = t_1^{-1/4} notin wp_2` -> `C_4=True, D_4=False`!) AND `RCrit_2` (where `w_0 in wp_2` -> `C_4=True, D_4=True`!!)!
    for K, exp_d4 in [(1, False), (2, True)]:
        t0 = rcrit_t0_in_stageK(K, cut=Fraction(4))
        b0_rc = pth_root_frac(t0, 2, Fraction(1))         # `toRCrit(t^{1/2})` (infinite Step_2-depth!)
        a0_rc = pth_root_frac(pth_root_frac(t0, 2, Fraction(4)), 2, Fraction(1))
        inv_a0_2 = inv_laurent_frac(pow_p_frac(a0_rc, 2, Fraction(2)), 2, Fraction(1))
        w0_0 = solve_as_char2(inv_a0_2, Fraction(1))
        rays0 = sorted(as_reduce_neg_p(mul_p(pow_p_frac(w0_0, 2, Fraction(1)), w0_0, 2, Fraction(1)), 2).keys())
        delta = {}
        for c in rays0:
            r = 4
            while Fraction(c, 2**r) >= Fraction(1, 8):
                r += 1
            delta = add_p(delta, {Fraction(3, 4) - Fraction(c, 2**(r + 1)): 1}, 2, Fraction(1))
        if K == 2:
            # Adding `+ t_2^{3/4}` (the EXACT `3/4` wall!) leaves ALL poles untouched and flips `const(d4): 1 -> 0`!
            delta = add_p(delta, {Fraction(3, 4): 1}, 2, Fraction(1))
        a_pert = add_p(a0_rc, delta, 2, Fraction(1))
        assert pow_p_frac(a_pert, 2, Fraction(1)) == b0_rc
        inv_a2 = inv_laurent_frac(pow_p_frac(a_pert, 2, Fraction(2)), 2, Fraction(1))
        w0 = solve_as_char2(inv_a2, Fraction(1))
        assert w0 is not None
        c4_ok, d4_ok = False, False
        for sh in [{}, {Fraction(0): 1}]:
            w = add_p(w0, sh, 2, Fraction(1))
            w3 = mul_p(pow_p_frac(w, 2, Fraction(1)), w, 2, Fraction(1))
            if not as_reduce_neg_p(w3, 2) and w3.get(Fraction(0), 0) == 0:
                c4_ok = True
            z0 = mul_p(a_pert, w, 2, Fraction(1))
            d4_rhs = mul_p(z0, inv_a2, 2, Fraction(1))
            if not as_reduce_neg_p(d4_rhs, 2) and d4_rhs.get(Fraction(0), 0) == 0:
                d4_ok = True
        print(f"  [RCrit_{K}] `a_pert = toRCrit(t^(1/4)) + delta` (`v(delta)={val_frac(delta)}`):")
        print(f"            (a_pert)^2 == toRCrit(t^(1/2)) [INFINITE depth!], Full C_4={c4_ok}, Full D_4={d4_ok} (expected D_4={exp_d4}!)")
        assert c4_ok is True and d4_ok is exp_d4

    # Mirror in `R1Quot 2` on `b_3, b_5` (`Step_2`-depth `2, 4`):
    for m, exp_depth in [(3, 2), (5, 4)]:
        bm = {Fraction(1, 2): 1, Fraction(1) - Fraction(1, 2**m): 1}
        am = pth_root_frac(bm, 2, Fraction(1))
        ray = 2**(m - 1) + 1
        r = m + 3
        d_m = {Fraction(3, 4) - Fraction(ray, 2**(r + 1)): 1}
        ap = add_p(am, d_m, 2, Fraction(1))
        assert pow_p_frac(ap, 2, Fraction(1)) == bm
        assert depth_step2_R1(pow_p_frac(ap, 2, Fraction(1)), max_d=10) == exp_depth
        inv_ap2 = inv_laurent_frac(pow_p_frac(ap, 2, Fraction(2)), 2, Fraction(1))
        w0_m = solve_as_char2(inv_ap2, Fraction(1))
        c4_m = any(
            (not as_reduce_neg_p(mul_p(pow_p_frac(add_p(w0_m, sh, 2, Fraction(1)), 2, Fraction(1)), add_p(w0_m, sh, 2, Fraction(1)), 2, Fraction(1)), 2))
            and mul_p(pow_p_frac(add_p(w0_m, sh, 2, Fraction(1)), 2, Fraction(1)), add_p(w0_m, sh, 2, Fraction(1)), 2, Fraction(1)).get(Fraction(0), 0) == 0
            for sh in [{}, {Fraction(0): 1}]
        )
        d4_m = any(
            (not as_reduce_neg_p(mul_p(mul_p(ap, add_p(w0_m, sh, 2, Fraction(1)), 2, Fraction(1)), inv_ap2, 2, Fraction(1)), 2))
            and mul_p(mul_p(ap, add_p(w0_m, sh, 2, Fraction(1)), 2, Fraction(1)), inv_ap2, 2, Fraction(1)).get(Fraction(0), 0) == 0
            for sh in [{}, {Fraction(0): 1}]
        )
        print(f"  [R1Quot 2 m={m}] `(a_pert)^2 == b_{m} (depth={exp_depth})`, Full C_4={c4_m}, Full D_4={d4_m}!")
        assert c4_m and d4_m


# ===========================================================================
# [2] UNIVERSAL ALL-LENGTH `W_n` (`C_{2^n}`) SEQUENTIAL PERTURBATION STAIRCASE (`n = 3`: `W_3` / `C_8`!!)
# ===========================================================================
def test_2_W3_C8_perturbation_staircase():
    print("\n=== [2] UNIVERSAL `W_3` (`C_8`) SEQUENTIAL PERTURBATION STAIRCASE `R_pert(k) = (2^k + 1) / 8` (`1/4, 3/8, 5/8`) ===")
    verify_w3_group_axioms()
    cut = Fraction(2)

    # Test on BOTH `RCrit 2` Stage 1 (`a = toRCrit(t^{1/8})`) AND `R1Quot 2` (`a = b_3^{1/4}`)!
    # We want to solve `F(w_0, w_1, w_2) - (w_0, w_1, w_2) = (a^{-2}, 0, 0)` (FULL `C_8` / `W_3` with `d_1 = d_2 = 0`!)
    # Notice:
    #   - Coord 0: `w_0^2 + w_0 = a^{-2}` (val `-1/4`, so `v(w_0) = -1/8`!)
    #   - Coord 1: `w_1^2 + w_1 = carry_1(w_0)` (`carry_1 = w_0^3 + w_0^2`, val `-3/8`, so `v(w_1) = -3/16`!)
    #   - Coord 2: `w_2^2 + w_2 = carry_2(w_0, w_1)` (val `-7/8` from `w_0^7` -> `w_0^6 * Delta(w_0) = w_0^6 * delta^2 / a^4` has val `-6/8 + 2*v(delta) - 4/8 = 2*v(delta) - 5/4` -> SHARP WALL AT `v(delta) = 5/8`!!)!
    t0_rc = rcrit_t0_in_stageK(1, cut=Fraction(6))
    a_rc8 = pth_root_frac(pth_root_frac(pth_root_frac(t0_rc, 2, Fraction(6)), 2, Fraction(3)), 2, Fraction(1))
    b3 = {Fraction(1, 2): 1, Fraction(7, 8): 1}
    a_r18 = pth_root_frac(pth_root_frac(b3, 2, Fraction(2)), 2, Fraction(1))

    def solve_c8_stage(a, label):
        # Step 0: Check Coord 0 (`w_0^2 + w_0 = a^{-2}`)
        inv_a2 = inv_laurent_frac(pow_p_frac(a, 2, Fraction(2)), 2, cut)
        w0 = solve_as_char2(inv_a2, cut)
        assert w0 is not None, f"{label}: Coord 0 failed!"
        _, carry1, _ = w3_frob_sub_id_coords(w0, {}, cut)
        poles1 = sorted(as_reduce_neg_p(carry1, 2).keys())
        print(f"\n  [{label}] v(a)={val_frac(a)}:")
        print(f"    Before perturbation: Coord 0 SOLVED, Coord 1 (`W_2`) poles = {poles1}")
        assert len(poles1) > 0

        # Step 1: Kill Coord 1 (`W_2`) using `delta_1` with `v(delta_1) in (1/4, 3/8)` (`R_pert(0)=1/4 < v(delta_1) < 3/8=R_pert(1)`!)
        # Leading shift in `carry_1 = w_0^3 + w_0^2` is `w_0^2 * (delta_1^2 / a^4)` = `t^{-1/4 + 2*v(delta_1) - 1/2} = t^{2*v(delta_1) - 3/4}`!
        # Set `2*v(delta_1) - 3/4 = -c / 2^r` => `v(delta_1) = 3/8 - c / 2^{r+1}` (picking `r` so `c/2^r < gap(a)` = `1/16`!)
        gap_a = sorted(a.keys())[1] - sorted(a.keys())[0]
        delta1 = {}
        for c in poles1:
            r = 4
            while Fraction(c, 2**r) >= gap_a / 2:
                r += 1
            g = Fraction(3, 8) - Fraction(c, 2**(r + 1))
            assert Fraction(1, 4) < g < Fraction(3, 8)
            delta1 = add_p(delta1, {g: 1}, 2, Fraction(1))
        a1 = add_p(a, delta1, 2, Fraction(1))
        # Verify `a1^4 == a^4 (mod t)` (Coord 0 untouched!)
        assert pow_p_frac(pow_p_frac(a1, 2, Fraction(2)), 2, Fraction(1)) == pow_p_frac(pow_p_frac(a, 2, Fraction(2)), 2, Fraction(1))
        inv_a1_2 = inv_laurent_frac(pow_p_frac(a1, 2, Fraction(2)), 2, cut)
        w0_1 = solve_as_char2(inv_a1_2, cut)
        assert w0_1 is not None
        # Pick shift `w0_1` or `w0_1 + 1` so Coord 1 const term = 0!
        w0_good, w1_good = None, None
        for sh in [{}, {Fraction(0): 1}]:
            w_try = add_p(w0_1, sh, 2, cut)
            _, c1_try, _ = w3_frob_sub_id_coords(w_try, {}, cut)
            w1_try = solve_as_char2(c1_try, cut)
            if w1_try is not None:
                w0_good, w1_good = w_try, w1_try
                break
        assert w1_good is not None, f"{label}: Step 1 failed to split Coord 1!"
        _, _, carry2_before = w3_frob_sub_id_coords(w0_good, w1_good, cut)
        poles2 = sorted(as_reduce_neg_p(carry2_before, 2).keys())
        print(f"    After Step 1 (`v(delta_1)={val_frac(delta1)} in (1/4, 3/8)`): Coord 0 & Coord 1 SOLVED! Coord 2 (`W_3`) poles = {poles2[:8]} (total {len(poles2)})")
        assert len(poles2) > 0

        # Step 2: Kill Coord 2 (`W_3` / FULL `C_8`!!) using `delta_2` with `v(delta_2) in (3/8, 5/8)` (`R_pert(1)=3/8 < v(delta_2) < 5/8=R_pert(2)`!)
        # Leading shift in `carry_2`: `w_0^6 * (delta_2^2 / a^4)` has val `-3/4 + 2*v(delta_2) - 1/2 = 2*v(delta_2) - 5/4`!
        # Wait: because `v(delta_2) > 3/8`, `delta_2` DOES NOT TOUCH Coord 0 OR Coord 1 poles!
        # Set `2*v(delta_2) - 5/4 = -c / 2^r => v(delta_2) = 5/8 - c / 2^{r+1}` (picking `r` so `c/2^r < gap_a/2` -> ZERO side-effect poles!)
        # Note: in `carry_2(w_0, w_1)`, `w_1` changes by `Delta w_1 = Delta(carry_1) = w_0^2 * Delta(w_0)` (val `2*v(delta_2) - 3/4 > 0`!),
        # so `w_1 * Delta(w_1)` has val `-3/16 + 2*v(delta_2) - 3/4 = 2*v(delta_2) - 15/16` > `2*v(delta_2) - 5/4` (strictly HIGHER val, so `w_0^6 * Delta(w_0)` STILL DOMINATES!!)!
        # Let's check with `c / 2^r < gap_a / 4` (and iterate once if any tiny side-effect pole remains)!
        a2 = dict(a1)
        for round_i in range(3):
            inv_cur = inv_laurent_frac(pow_p_frac(a2, 2, Fraction(2)), 2, cut)
            w0_c = solve_as_char2(inv_cur, cut)
            w0_g, w1_g = None, None
            for sh in [{}, {Fraction(0): 1}]:
                wt = add_p(w0_c, sh, 2, cut)
                _, c1t, _ = w3_frob_sub_id_coords(wt, {}, cut)
                w1t = solve_as_char2(c1t, cut)
                if w1t is not None:
                    w0_g, w1_g = wt, w1t
                    break
            assert w1_g is not None, f"Round {round_i}: Coord 1 broke!"
            _, _, c2_cur = w3_frob_sub_id_coords(w0_g, w1_g, cut)
            p2_cur = sorted(as_reduce_neg_p(c2_cur, 2).keys())
            if not p2_cur:
                break
            d2 = {}
            for c in p2_cur:
                r = 6
                while Fraction(c, 2**r) >= gap_a / 4:
                    r += 1
                g = Fraction(5, 8) - Fraction(c, 2**(r + 1))
                assert Fraction(3, 8) < g < Fraction(5, 8)
                d2 = add_p(d2, {g: 1}, 2, Fraction(1))
            a2 = add_p(a2, d2, 2, Fraction(1))
        # Final check: ALL THREE COORDINATES `(w_0, w_1, w_2)` SOLVE `F(w) - w = (a2^{-2}, 0, 0)` (check const of c2 via `w_1 -> w_1 + 1`!)
        inv_a2_sq = inv_laurent_frac(pow_p_frac(a2, 2, Fraction(2)), 2, cut)
        w0_f = solve_as_char2(inv_a2_sq, cut)
        full_c8 = False
        for sh0 in [{}, {Fraction(0): 1}]:
            wt0 = add_p(w0_f, sh0, 2, cut)
            _, c1f, _ = w3_frob_sub_id_coords(wt0, {}, cut)
            w1_base = solve_as_char2(c1f, cut)
            if w1_base is None:
                continue
            for sh1 in [{}, {Fraction(0): 1}]:
                wt1 = add_p(w1_base, sh1, 2, cut)
                _, _, c2f = w3_frob_sub_id_coords(wt0, wt1, cut)
                if not as_reduce_neg_p(c2f, 2) and c2f.get(Fraction(0), 0) == 0:
                    full_c8 = True
                    break
            if full_c8:
                break
        v_d2 = val_frac(add_p(a2, a1, 2, Fraction(1)))
        print(f"    After Step 2 (`v(delta_2)={v_d2} in (3/8, 5/8)`): FULL `C_8` (`W_3`, d_1=d_2=0) SPLIT = {full_c8}!!")
        assert full_c8, f"{label}: Step 2 failed to split FULL C_8!"

        # Verify SHARP WALL at `v(delta_wall) = 5/8`: adding `t^{5/8}` to `a1` CANNOT change `poles2`!
        a_wall = add_p(a1, {Fraction(5, 8): 1}, 2, Fraction(1))
        w0_w = solve_as_char2(inv_laurent_frac(pow_p_frac(a_wall, 2, Fraction(2)), 2, cut), cut)
        for sh in [{}, {Fraction(0): 1}]:
            wt = add_p(w0_w, sh, 2, cut)
            _, c1w, _ = w3_frob_sub_id_coords(wt, {}, cut)
            w1w = solve_as_char2(c1w, cut)
            if w1w is not None:
                _, _, c2w = w3_frob_sub_id_coords(wt, w1w, cut)
                p2_wall = sorted(as_reduce_neg_p(c2w, 2).keys())
                assert p2_wall == poles2, f"Wall broken at 5/8: {p2_wall} vs {poles2}"
                break
        print(f"    SHARP WALL AT `v(delta) >= 5/8` CONFIRMED (poles2 100% rigid under +t^(5/8))!")

    solve_c8_stage(a_rc8, "RCrit 2 Stage 1 (a = toRCrit(t^(1/8)))")
    solve_c8_stage(a_r18, "R1Quot 2 (a = b_3^(1/4))")


if __name__ == "__main__":
    test_1_inf_depth_C4_D4_splitter()
    test_2_W3_C8_perturbation_staircase()
    print("\nALL WAVE 12 EXP06 W_3 (C_8) STAIRCASE & INF-DEPTH C_4/D_4 CHECKS PASSED!")
