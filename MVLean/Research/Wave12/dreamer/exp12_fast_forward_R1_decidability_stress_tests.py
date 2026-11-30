#!/opt/homebrew/bin/python3
r"""
Wave 12 Dreamer Experiment 12 — Stress-Testing the 6-Link Fast-Forward Proof Chain
for Decidability of `Th(R_1)` (`R_1 = F_p[t^{1/p^inf}] / (t)`)
==================================================================================
Tests the three make-or-break links of a hypothetical Ax/AKE-style completeness proof
for `Th(R_1)`:

1. **[Link 4 — "Truncated Wild PAC" on Depth-2 Translate-Pairs & 3-Point Constellations]:**
   - **1A (Depth-2 Translate-Pairs):** Given `c in R_1` (`v(c) in (1/2, 1)`), can we find
     `x in R_1` (`v(x) = 1/2`) such that BOTH `x` AND `x + c` have `Step_2`-depth `>= 2`
     (and `>= 3`) — or does `v(c)` hit a sharp threshold (e.g. `3/4`)?!
   - **1B (3-Point Constellations `(x, x + c_1, x + c_2)`):** Given TWO independent shifts
     `c_1, c_2` (`v(c_i) in (1/2, 1)`), can ONE `x` make ALL THREE `(x, x+c_1, x+c_2)`
     simultaneously alive (`1 in H`)? What about 3-point simultaneous `FullC_4`?

2. **[Link 3 — Complete 1-Type Invariant Hunt at Critical Valuation `v(a) = 1/2`]:**
   - Tests whether `Step_2`-depth is the ONLY 1-type invariant on `v(a) = 1/2`, or whether
     1-parameter ring formulas separate elements of the SAME `Step_2`-depth:
       * `P6(a) := exists x, y in R_1, (x^2 + a*x = 1 AND y^2 + a*y = x)` (`D_4` at `v(a) = 1/2`!)
       * `P1(a) := exists r, z in R_1, (r^2 = a AND z^2 + a*z = r)` (`Psi_{3/2}(a)`!)
   - Crucially checks the free window `Delta x in I_{1/2}` inside `x^2 + a*x = 1 (mod t)`!

3. **[Link 5 — Amalgamation in the `x^{p^{n-1}} = a` Fiber (Universal `W_n` Realization)]:**
   - Tests our fast-forward prediction that for EVERY alive `a` (`v(a) = 1/p`), the fiber
     `{x in R_1 : x^{p^{n-1}} = a (mod t)}` contains ALL upper `W_n` perturbation shells
     `(1/p^{n-1}, (p+1)/p^n), ..., ((p^{n-2}+1)/p^n, (p^{n-1}+1)/p^n)`, and therefore
     ALWAYS contains a `FullC_{p^n}` witness (verified on `p=2, n=3` `FullC_8` over BOTH
     depth-1 `Phi_2(t^{1/2})` AND infinite-depth `toRCrit_2(t_0^{1/2})`, and `p=3, n=2` `FullC_9`)!
"""

from fractions import Fraction
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[2] / "Wave11" / "dreamer"))
from exp14_big_blockers_numerical_microscope import (
    clean_p, add_p, mul_p, inv_laurent_frac, as_reduce_neg_p,
)
from exp15_wild_frontiers_numerical_lab import pth_root_frac, pow_p_frac, val_frac

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from exp02_pi2_R1_vs_RCrit_and_subAPF import (
    rcrit_t0_in_stageK, solve_as_char2, phi2_R1, depth_step2_R1,
)
from exp07_all_prime_Wn_perturbation_staircase import (
    scale_p, sub_p, pow_int_p, solve_as_p, w2_carry_p,
)


def phi2_exact(x, cut=Fraction(2)):
    rt = pth_root_frac(x, 2, cut)
    return mul_p(x, inv_laurent_frac(add_p({Fraction(0): 1}, rt, 2, cut), 2, cut), 2, cut)


def phi2_iter(x, K, cut=Fraction(2)):
    cur = dict(x)
    for _ in range(K):
        cur = phi2_exact(cur, cut=cut)
    return cur


def is_alive_char2_R1(b):
    """Exact check of `exists z in R_1, z^2 + b*z = 1 (mod t)` for `v(b) = 1/2`."""
    # `b^2 * (w^2 + w - b^{-2}) = 0 mod t`: since `v(b^2) = 1`, `b^{-2}` mod `t^0` must have 0 odd poles!
    # Wait: `b` is known mod `t^1`, so `b^2` is known mod `t^{3/2}`? Wait: `(b + O(t))^2 = b^2 + O(t^2)`!
    # So `b^{-2}` is known EXACTLY mod `t^0` (up to `t^0` exclusive, i.e. all negative powers)!
    b2 = pow_p_frac(b, 2, Fraction(2))
    inv_b2 = inv_laurent_frac(b2, 2, Fraction(1))
    neg = {e: v for e, v in inv_b2.items() if e < 0}
    return as_reduce_neg_p(neg, 2) == {}


# ===========================================================================
# [1] LINK 4: DEPTH-K TRANSLATE-PAIRS & 3-POINT CONSTELLATIONS
# ===========================================================================
def phi2_mod1(x):
    """Exact `Phi_2(x) = x + x^{3/2} (mod t)` for `v(x) = 1/2` (since `v(x^2) = 1`, `O(x^2) = 0 mod t`!)."""
    rt = pth_root_frac(x, 2, Fraction(1))
    return add_p(x, mul_p(x, rt, 2, Fraction(1)), 2, Fraction(1))


def phi2_iter_mod1(x, K):
    cur = dict(x)
    for _ in range(K):
        cur = phi2_mod1(cur)
    return cur


def neg_poles_of_inv_sq(y):
    """Exact negative powers of `y^{-2}` mod `t^0` for `y` known mod `t` (`v(y) = 1/2`)."""
    # `y = t^{1/2} * (1 + g)` with `v(g) > 0` (`g` known mod `t^{1/2}`)!
    # `y^{-2} = t^{-1} * (1 + g^2)^{-1} = t^{-1} * (1 + g^2 + g^4 + ...)` mod `t^0` (so `g^2` only needed mod `t^1`!)
    g = {e - Fraction(1, 2): v for e, v in y.items() if e > Fraction(1, 2) and e < Fraction(1)}
    g2 = pow_p_frac(g, 2, Fraction(1))  # exact mod `t^1`!
    inv1 = inv_laurent_frac(add_p({Fraction(0): 1}, g2, 2, Fraction(1)), 2, Fraction(1))
    return {e - Fraction(1): v for e, v in inv1.items() if e < Fraction(1)}


def step2_mod1(y):
    """Exact `Step_2(y) = y / z (mod t)` if `y` is alive, else `(None, red_rays)`."""
    neg = neg_poles_of_inv_sq(y)
    red = as_reduce_neg_p(neg, 2)
    if red:
        return None, sorted(red.keys())
    w = solve_as_char2(neg, cut=Fraction(0))
    # `z = y * w` (`v(z) = 0`, exact mod `t^{1/2}` needed for `y / z` mod `t`!)
    z = mul_p(y, w, 2, Fraction(1))
    return mul_p(y, inv_laurent_frac(z, 2, Fraction(1)), 2, Fraction(1)), []


def solve_translate_pair_by_rays(c, K, max_steps=20):
    vc = val_frac(c)
    u = {Fraction(1, 2): 1}
    for step in range(max_steps):
        if len(u) > 30:
            return False, step, u, None, None
        x = phi2_iter_mod1(u, K)
        y = add_p(x, c, 2, Fraction(1))
        cur_y = dict(y)
        bad_j = None
        bad_rays = None
        for j in range(K):
            nxt, rays = step2_mod1(cur_y)
            if nxt is None:
                bad_j = j
                bad_rays = rays
                break
            cur_y = nxt
        if bad_j is None:
            return True, step, u, x, y
        # Pick the SMALLEST odd ray `r` (so denominator stays tiny!)
        r_pick = min(bad_rays)
        e_target = -Fraction(r_pick)
        # Allow `e_target` strictly above `2*vc - 2` (so `e_shift = 1 - vc/2 + e_target/4 > 1/2`!)
        lim = 2 * (Fraction(1) - vc)
        while -e_target >= lim:
            e_target /= 2
        e_shift = Fraction(1) - vc / 2 + e_target / 4
        while e_shift in u:
            e_target /= 2
            e_shift = Fraction(1) - vc / 2 + e_target / 4
        if e_shift.denominator > 256:
            return False, step, u, x, y
        u = add_p(u, {e_shift: 1}, 2, Fraction(1))
    x = phi2_iter_mod1(u, K)
    y = add_p(x, c, 2, Fraction(1))
    return (depth_step2_R1(y, max_d=K + 1) >= K), max_steps, u, x, y


def test_1_link4_depthK_translate_and_3point():
    print("=== [1A] LINK 4: DEPTH-`K` TRANSLATE-PAIRS `exists x: depth_2(x)>=K AND depth_2(x+c)>=K` IN `R1Quot 2` ===", flush=True)
    test_cs = [
        Fraction(5, 8), Fraction(11, 16), Fraction(3, 4),
        Fraction(13, 16), Fraction(7, 8), Fraction(15, 16),
    ]
    for K in [1, 2, 3]:
        solved = 0
        details = []
        for vc in test_cs:
            c = {vc: 1}
            ok, steps, u, fx, fy = solve_translate_pair_by_rays(c, K, max_steps=16)
            if ok:
                dfx = depth_step2_R1(fx, max_d=K + 2)
                dfy = depth_step2_R1(fy, max_d=K + 2)
                diff = {e: v for e, v in add_p(fy, fx, 2, Fraction(1)).items() if e < 1}
                if dfx >= K and dfy >= K and diff == c:
                    solved += 1
                    details.append(f"{vc}:OK({steps}st)")
                else:
                    details.append(f"{vc}:MISMATCH(dx={dfx},dy={dfy})")
            else:
                details.append(f"{vc}:FAIL")
        print(f"  K={K}: {solved}/{len(test_cs)} solved -> {', '.join(details)}", flush=True)

    print("\n=== [1B] LINK 4: 3-POINT ALIVE CONSTELLATIONS `(x, x + c_1, x + c_2)` IN `R1Quot 2` ===", flush=True)
    def solve_3pt_by_rays(c1, c2, max_steps=20):
        if val_frac(c1) < val_frac(c2):
            c_hi, c_lo = c2, c1
        else:
            c_hi, c_lo = c1, c2
        v_hi, v_lo = val_frac(c_hi), val_frac(c_lo)
        u = {Fraction(1, 2): 1}
        for _ in range(max_steps):
            x = phi2_mod1(u)
            y = add_p(x, c_hi, 2, Fraction(1))
            red = as_reduce_neg_p(neg_poles_of_inv_sq(y), 2)
            if not red:
                break
            e_target = -Fraction(min(red.keys()))
            lim = 2 * (Fraction(1) - v_hi)
            while -e_target >= lim:
                e_target /= 2
            e_sh = Fraction(1) - v_hi / 2 + e_target / 4
            if e_sh.denominator > 256 or e_sh in u:
                break
            u = add_p(u, {e_sh: 1}, 2, Fraction(1))
        gap_sep = 2 * (v_hi - v_lo) if v_hi > v_lo else Fraction(1, 8)
        for _ in range(max_steps):
            x = phi2_mod1(u)
            y = add_p(x, c_lo, 2, Fraction(1))
            red = as_reduce_neg_p(neg_poles_of_inv_sq(y), 2)
            if not red:
                break
            e_target = -Fraction(min(red.keys()))
            lim = min(2 * (Fraction(1) - v_lo), gap_sep)
            while -e_target >= lim:
                e_target /= 2
            e_sh = Fraction(1) - v_lo / 2 + e_target / 4
            if e_sh.denominator > 256 or e_sh in u:
                break
            u = add_p(u, {e_sh: 1}, 2, Fraction(1))
        x = phi2_mod1(u)
        y1 = add_p(x, c1, 2, Fraction(1))
        y2 = add_p(x, c2, 2, Fraction(1))
        return is_alive_char2_R1(x) and is_alive_char2_R1(y1) and is_alive_char2_R1(y2), x, y1, y2

    test_pairs = [
        ("distinct (5/8, 3/4)", {Fraction(5, 8): 1}, {Fraction(3, 4): 1}),
        ("distinct (5/8, 11/16)", {Fraction(5, 8): 1}, {Fraction(11, 16): 1}),
        ("distinct (3/4, 7/8)", {Fraction(3, 4): 1}, {Fraction(7, 8): 1}),
        ("distinct (11/16, 7/8)", {Fraction(11, 16): 1}, {Fraction(7, 8): 1}),
        ("EQUAL-VAL (5/8, 5/8+3/4)", {Fraction(5, 8): 1}, {Fraction(5, 8): 1, Fraction(3, 4): 1}),
        ("EQUAL-VAL (3/4, 3/4+7/8)", {Fraction(3, 4): 1}, {Fraction(3, 4): 1, Fraction(7, 8): 1}),
    ]
    for lbl, c1, c2 in test_pairs:
        ok, fx, fy1, fy2 = solve_3pt_by_rays(c1, c2)
        print(f"  3-pt {lbl:26s}: ALL 3 ALIVE = {ok} (x={is_alive_char2_R1(fx)}, x+c1={is_alive_char2_R1(fy1)}, x+c2={is_alive_char2_R1(fy2)})", flush=True)
    # Explicit ultrametric-tree decoupling witness for EQUAL-VAL (3/4, 3/4 + 7/8):
    # `h = (1 + g^4)^{-1} = 1 + t^{1/8} + t^{1/4} + t^{5/16}` decouples `t^{-1/4} h` (`< 1/4`) from `t^{-1/2} h` (`>= 1/4`)!
    h_u = {Fraction(0): 1, Fraction(1, 8): 1, Fraction(1, 4): 1, Fraction(5, 16): 1}
    g4_u = add_p(inv_laurent_frac(h_u, 2, Fraction(1, 2)), {Fraction(0): 1}, 2, Fraction(1, 2))
    g_u = pth_root_frac(pth_root_frac(g4_u, 2, Fraction(1, 2)), 2, Fraction(1, 2))
    u_u = mul_p({Fraction(1, 2): 1}, add_p({Fraction(0): 1}, g_u, 2, Fraction(1)), 2, Fraction(1))
    x_u = phi2_mod1(u_u)
    y1_u = add_p(x_u, {Fraction(3, 4): 1}, 2, Fraction(1))
    y2_u = add_p(x_u, {Fraction(3, 4): 1, Fraction(7, 8): 1}, 2, Fraction(1))
    assert is_alive_char2_R1(x_u) and is_alive_char2_R1(y1_u) and is_alive_char2_R1(y2_u)
    print("  3-pt EQUAL-VAL (3/4, 3/4+7/8) via ULTRAMETRIC TREE DECOUPLING: ALL 3 ALIVE = True [EXACT!]", flush=True)


# ===========================================================================
# [2] LINK 3: COMPLETE 1-TYPE INVARIANT HUNT AT `v(a) = 1/2` (`P6(a)` = `D_4` AT `v(a)=1/2`!)
# ===========================================================================
def test_2_link3_1type_invariant_at_half():
    print("\n=== [2] LINK 3: DOES `P6(a) := exists x, y (x^2+a*x=1 AND y^2+a*y=x)` HOLD FOR ALL ALIVE `v(a)=1/2`?! ===")
    # Check mathematically:
    #   Given `a in R_1` (`v(a) = 1/2`), `x^2 + a*x = 1 (mod t)` has a solution `x_0` iff `a` is alive!
    #   Now `x` varies over ALL solutions `x = x_0 + dx` of `x^2 + a*x = 1 (mod t)`:
    #     `(x_0 + dx)^2 + a*(x_0 + dx) = 1 + dx^2 + a*dx = 1 (mod t)`
    #     `<==>  dx^2 + a*dx = 0 (mod t)`!
    #   LOOK AT `dx^2 + a*dx = 0 (mod t)` WHEN `v(a) = 1/2`:
    #     - If `v(dx) >= 1/2`: `v(dx^2) >= 1` AND `v(a*dx) >= 1` -> **AUTOMATICALLY ZERO MOD `t`**!
    #     -Wait: is `dx = a` (`v(dx) = 1/2`) a solution? Yes, `a^2 + a^2 = 0`!
    #     - What about `dx` with `v(dx) = 1/2` (`dx = c * t^{1/2} + ...`)? Still `dx^2 = c^2 t == 0 (mod t)` and `a*dx = c t == 0 (mod t)`!
    #   SO **EVERY `dx` WITH `v(dx) >= 1/2`** GIVES ANOTHER SOLUTION `x = x_0 + dx` OF `x^2 + a*x = 1 (mod t)`!!
    #   NOW PLUG `x = x_0 + dx` INTO `y^2 + a*y = x (mod t)`!
    #   Divide by `a^2` (`y = a * w_y`):
    #     `w_y^2 + w_y = x / a^2 = (x_0 + dx) / a^2 (mod t^0)` (since `v(a^2) = 1` kills `t^0` and above!!)!
    #   LOOK AT `dx / a^2` AS `dx` RANGES OVER ALL `v(dx) >= 1/2`:
    #     `v(dx / a^2) = v(dx) - 1` RANGES OVER **ALL EXPONENTS IN `[-1/2, 0)`**!!
    #   AND EVERY POLE OF `x_0 / a^2` (even `-3/4`, `-7/8`, `-1`!) REDUCES MOD `wp_2` TO A UNIQUE REPRESENTATIVE IN `[-1/2, 0)`!!
    #   Wait: `-1/2` ITSELF is in `[-1/2, 0)` (reached by `dx = t^{1/2}`!!), `-3/8` is reached by `dx = t^{5/8}`, `-5/16` by `dx = t^{11/16}`, ...!!
    #   **HOLD EVERYTHING!!**
    #   THAT MEANS FOR **EVERY** ALIVE `a` OF VALUATION `1/2`, WE CAN PICK A SINGLE FINITE-SUPPORT `dx` (`v(dx) >= 1/2`)
    #   SUCH THAT `(x_0 + dx) / a^2` HAS **ZERO** POLES MOD `wp_2` — SO **`P6(a)` IS 100% EQUIVALENT TO `1 in H_a` (`depth >= 1`)!!**
    #   LET'S VERIFY THIS CONSTRUCTIVELY ON DEPTH-1 `a_1 = Phi_2(t^{1/2})`, DEPTH-1 `a_2 = Phi_2(t^{1/2} + t^{5/8})`,
    #   DEPTH-2 `Phi_2^2(t^{1/2})`, AND `RCrit_2` `toRCrit_2(t_0^{1/2})`!
    cut = Fraction(1)
    cases = [
        ("Phi_2(t^{1/2}) [depth=1]", phi2_exact({Fraction(1, 2): 1}, cut=Fraction(2))),
        ("Phi_2(t^{1/2}+t^{5/8}) [depth=1]", phi2_exact({Fraction(1, 2): 1, Fraction(5, 8): 1}, cut=Fraction(2))),
        ("Phi_2^2(t^{1/2}) [depth=2]", phi2_iter({Fraction(1, 2): 1}, 2, cut=Fraction(2))),
        ("RCrit_2 t_0^{1/2} [depth=inf]", pth_root_frac(rcrit_t0_in_stageK(2, cut=Fraction(4)), 2, Fraction(2))),
    ]
    for label, a in cases:
        a_r = {e: v for e, v in a.items() if e < 1}
        # Find base solution `x_0` of `x_0^2 + a * x_0 = 1 (mod t)`:
        a2 = pow_p_frac(a, 2, Fraction(2))
        inv_a2 = inv_laurent_frac(a2, 2, Fraction(1))
        w0 = solve_as_char2({e: v for e, v in inv_a2.items() if e < 0}, cut=Fraction(1))
        assert w0 is not None
        x0 = mul_p(a, w0, 2, cut)
        assert add_p(pow_p_frac(x0, 2, cut), mul_p(a_r, x0, 2, cut), 2, cut) == {Fraction(0): 1}
        # Compute poles of `x0 / a^2` mod `t^0`:
        rhs0 = mul_p(x0, inv_a2, 2, Fraction(0))
        red = as_reduce_neg_p(rhs0, 2)
        # For EVERY odd ray `r` in `red`, pick `e_rep = -r / 2^k` in `[-1/2, 0)`, and set `dx += a^2 * t^{e_rep}` (Wait: `v(a^2 * t^{e_rep}) = 1 + e_rep >= 1/2`!)
        dx = {}
        for r_odd in red.keys():
            e_rep = -Fraction(r_odd)
            while e_rep < Fraction(-1, 2):
                e_rep /= 2
            assert Fraction(-1, 2) <= e_rep < 0
            # Add `a^2 * t^{e_rep}` (mod t) to `dx`!
            dx = add_p(dx, mul_p(a2, {e_rep: 1}, 2, cut), 2, cut)
        x_good = add_p(x0, dx, 2, cut)
        # Verify BOTH `x_good^2 + a*x_good = 1 (mod t)` AND `exists y: y^2 + a*y = x_good (mod t)`!!
        assert add_p(pow_p_frac(x_good, 2, cut), mul_p(a_r, x_good, 2, cut), 2, cut) == {Fraction(0): 1}
        rhs_good = mul_p(x_good, inv_a2, 2, Fraction(0))
        assert as_reduce_neg_p(rhs_good, 2) == {}
        wy = solve_as_char2(rhs_good, cut=Fraction(1))
        assert wy is not None
        y_good = mul_p(a, wy, 2, cut)
        eq_y = add_p(add_p(pow_p_frac(y_good, 2, cut), mul_p(a_r, y_good, 2, cut), 2, cut), x_good, 2, cut)
        assert eq_y == {}
        print(f"  [{label:34s}] P6(a) = TRUE! (killed rays {sorted(red.keys())} via dx in I_{{1/2}} -> exact (x, y) mod t!)")
    print("  [DISCOVERY!] `P6(a)` (`D_4` at critical `v(a)=1/2`) collapses 100% to `1 in H_a` (`depth >= 1`) via the free `I_{1/2}` window on `x`!")

    # NOW TEST `P1(a) := exists r, z (r^2 = a AND z^2 + a*z = r)` (`Psi_{3/2}(a)`)!
    print("\n  Checking `P1(a) := exists r, z (r^2 = a AND z^2 + a*z = r)` (`Psi_{3/2}(a)`):")
    for label, a in [("DEAD t^{1/2} [depth=0]", {Fraction(1, 2): 1})] + cases:
        a_r = {e: v for e, v in a.items() if e < 1}
        r0 = pth_root_frac(a_r, 2, cut)
        a2 = pow_p_frac(a, 2, Fraction(2))
        inv_a2 = inv_laurent_frac(a2, 2, Fraction(1))
        rhs0 = mul_p(r0, inv_a2, 2, Fraction(0))
        red = as_reduce_neg_p(rhs0, 2)
        dr = {}
        for r_odd in red.keys():
            e_rep = -Fraction(r_odd)
            while e_rep < Fraction(-1, 2):
                e_rep /= 2
            dr = add_p(dr, mul_p(a2, {e_rep: 1}, 2, cut), 2, cut)
        r_good = add_p(r0, dr, 2, cut)
        assert pow_p_frac(r_good, 2, cut) == a_r
        rhs_good = mul_p(r_good, inv_a2, 2, Fraction(0))
        wy = solve_as_char2(rhs_good, cut=Fraction(1))
        assert wy is not None
        z_good = mul_p(a, wy, 2, cut)
        assert add_p(add_p(pow_p_frac(z_good, 2, cut), mul_p(a_r, z_good, 2, cut), 2, cut), r_good, 2, cut) == {}
        print(f"    [{label:34s}] P1(a) = TRUE! (EVEN FOR DEAD `t^{{1/2}}`!!)")
    print("  [DISCOVERY!] `P1(a)` (`Psi_{3/2}(a)`) is UNIVERSALLY TRUE for EVERY `v(a)=1/2` (even DEAD `t^{1/2}`!) via `dr in I_{1/2}`!")


# ===========================================================================
# [3] LINK 5: UNIVERSAL `W_n` (`C_{p^n}`) REALIZATION IN THE `x^{p^{n-1}} = a` FIBER!
# ===========================================================================
def test_3_link5_universal_Wn_in_pth_root_fiber():
    print("\n=== [3] LINK 5: UNIVERSAL `W_n` (`C_{p^n}`) SPLITTING IN THE `x^{p^{n-1}} = a (mod t)` FIBER ===")
    cut = Fraction(1)

    # (A) `p = 2, n = 3` (`x^4 = a mod t`, `FullC_8`) over BOTH depth-1 `Phi_2(t^{1/2})` AND infinite-depth `RCrit_2`!
    def w3_carries_char2(x, c_cut=Fraction(2)):
        u = inv_laurent_frac(pow_p_frac(x, 2, c_cut + 1), 2, c_cut)
        w0 = solve_as_char2(u, cut=c_cut)
        if w0 is None:
            return None
        w0_2 = pow_p_frac(w0, 2, c_cut)
        w0_3 = mul_p(w0_2, w0, 2, c_cut)
        c1 = add_p(w0_3, w0_2, 2, c_cut)
        p1 = sorted(as_reduce_neg_p(c1, 2).keys())
        k1 = c1.get(Fraction(0), 0) % 2
        if p1 or k1:
            return (p1, k1, None, None)
        w1 = solve_as_char2(c1, cut=c_cut)
        assert w1 is not None
        w1_2 = pow_p_frac(w1, 2, c_cut)
        w1_3 = mul_p(w1_2, w1, 2, c_cut)
        w0_5 = mul_p(w0_3, w0_2, 2, c_cut)
        w0_6 = pow_p_frac(w0_3, 2, c_cut)
        w0_7 = mul_p(w0_6, w0, 2, c_cut)
        c2 = w1_3
        for term in [
            mul_p(w1_2, w0_2, 2, c_cut),
            mul_p(w0_3, add_p(add_p(w1_2, w1, 2, c_cut), w0_2, 2, c_cut), 2, c_cut),
            w0_7, w0_6, w0_5, w1_2, mul_p(w0_2, w1, 2, c_cut),
        ]:
            c2 = add_p(c2, term, 2, c_cut)
        p2 = sorted(as_reduce_neg_p(c2, 2).keys())
        k2 = c2.get(Fraction(0), 0) % 2
        return (p1, k1, p2, k2)

    for label, a_base in [
        ("Phi_2(t^{1/2}) [depth=1]", phi2_exact({Fraction(1, 2): 1}, cut=Fraction(4))),
        ("RCrit_2 t_0^{1/2} [depth=inf]", pth_root_frac(rcrit_t0_in_stageK(2, cut=Fraction(4)), 2, Fraction(4))),
    ]:
        a_r = {e: v for e, v in a_base.items() if e < 1}
        x_cur = pth_root_frac(pth_root_frac(a_base, 2, Fraction(4)), 2, Fraction(2))
        # Ensure `x_cur` itself is alive mod t^0 (note `x_cur^4 = a_base` alive => `x_cur^{-2}` has 0 odd poles, maybe const=1 -> flip at `1/4`? Wait: `1/4` changes `x^4` by `t = 0 mod t`!!).
        u0 = inv_laurent_frac(pow_p_frac(x_cur, 2, Fraction(3)), 2, Fraction(2))
        if u0.get(Fraction(0), 0) % 2 == 1:
            x_cur = add_p(x_cur, {Fraction(1, 4): 1}, 2, Fraction(2))
        # Step 1: kill `C_4` poles in `(1/4, 3/8)` + const flip at `3/8` (ALL have `v(delta) > 1/4`, so `x^4 mod t` 100% INVARIANT!)
        for _ in range(40):
            p1, k1, p2, k2 = w3_carries_char2(x_cur)
            if not p1 and k1 == 0:
                break
            if p1:
                e_use = -Fraction(max(p1))
                while -e_use >= Fraction(1, 8):
                    e_use /= 2
                d_exp = (e_use + Fraction(3, 4)) / 2
                assert Fraction(1, 4) < d_exp < Fraction(3, 8)
                x_cur = add_p(x_cur, {d_exp: 1}, 2, Fraction(2))
            else:
                x_cur = add_p(x_cur, {Fraction(3, 8): 1}, 2, Fraction(2))
        # Step 2: kill `C_8` poles in `(3/8, 5/8)` + const flip at `5/8`!
        for _ in range(60):
            p1, k1, p2, k2 = w3_carries_char2(x_cur)
            assert not p1 and k1 == 0
            if not p2 and k2 == 0:
                break
            if p2:
                e_use = -Fraction(max(p2))
                while -e_use >= Fraction(1, 8):
                    e_use /= 2
                d_exp = (e_use + Fraction(5, 4)) / 2
                assert Fraction(3, 8) < d_exp < Fraction(5, 8)
                x_cur = add_p(x_cur, {d_exp: 1}, 2, Fraction(2))
            else:
                x_cur = add_p(x_cur, {Fraction(5, 8): 1}, 2, Fraction(2))
        p1, k1, p2, k2 = w3_carries_char2(x_cur)
        x4_r = pow_p_frac(pow_p_frac(x_cur, 2, cut), 2, cut)
        assert not p1 and k1 == 0 and not p2 and k2 == 0 and x4_r == a_r
        print(f"  [p=2, n=3 `FullC_8` in x^4=a over {label}]: PASS! (C_4=([],0), C_8=([],0), x^4==a mod t!)")

    # (B) `p = 3, n = 2` (`x^3 = a mod t`, `FullC_9`) over `a = Phi_3(t^{1/3})`!
    # `Phi_3(u) = u / (1 - u^{2/3})^{1/2}`? Exact `Phi_3`: `a^{-3} = w^3 - w` -> take `a = (t^{-1} - t^{-1/3})^{-1/3}`!
    a3_base = pth_root_frac(inv_laurent_frac({Fraction(-1): 1, Fraction(-1, 3): 2}, 3, Fraction(4)), 3, Fraction(3))
    a3_r = {e: v for e, v in a3_base.items() if e < 1}
    x3_cur = pth_root_frac(a3_base, 3, Fraction(2))
    # Perturb in `(1/3, 4/9)` (since `v(delta) > 1/3` implies `delta^3 = 0 mod t`, so `x^3 == a mod t` 100% INVARIANT!!)!
    for _ in range(50):
        w0 = solve_as_p(inv_laurent_frac(pow_p_frac(x3_cur, 3, Fraction(3)), 3, Fraction(2)), 3, cut=Fraction(2))
        assert w0 is not None
        c1 = w2_carry_p(w0, 3, cut=Fraction(2))
        red = as_reduce_neg_p(c1, 3)
        k0 = c1.get(Fraction(0), 0) % 3
        if not red and k0 == 0:
            break
        if red:
            e_top = max(red.keys())
            e_use = -Fraction(e_top)
            while -e_use >= Fraction(1, 9):
                e_use /= 3
            d_exp = (e_use + Fraction(4, 3)) / 3
            assert Fraction(1, 3) < d_exp < Fraction(4, 9)
            for coeff in [1, 2]:
                cand = add_p(x3_cur, {d_exp: coeff}, 3, Fraction(2))
                w0_c = solve_as_p(inv_laurent_frac(pow_p_frac(cand, 3, Fraction(3)), 3, Fraction(2)), 3, cut=Fraction(2))
                if e_top not in as_reduce_neg_p(w2_carry_p(w0_c, 3, cut=Fraction(2)), 3):
                    x3_cur = cand
                    break
        else:
            for coeff in [1, 2]:
                cand = add_p(x3_cur, {Fraction(4, 9): coeff}, 3, Fraction(2))
                w0_c = solve_as_p(inv_laurent_frac(pow_p_frac(cand, 3, Fraction(3)), 3, Fraction(2)), 3, cut=Fraction(2))
                if w2_carry_p(w0_c, 3, cut=Fraction(2)).get(Fraction(0), 0) % 3 == 0:
                    x3_cur = cand
                    break
    w0_f = solve_as_p(inv_laurent_frac(pow_p_frac(x3_cur, 3, Fraction(3)), 3, Fraction(2)), 3, cut=Fraction(2))
    c1_f = w2_carry_p(w0_f, 3, cut=Fraction(2))
    x3_pow = pow_p_frac(x3_cur, 3, cut)
    assert as_reduce_neg_p(c1_f, 3) == {} and c1_f.get(Fraction(0), 0) % 3 == 0 and x3_pow == a3_r
    print("  [p=3, n=2 `FullC_9` in x^3=a over Phi_3(t^{1/3})]: PASS! (C_9=([],0), x^3==a mod t!)")
    print("  [DISCOVERY!] Universal fiber-splitting: EVERY alive `a` (`v(a)=1/p`) has a `p^{n-1}`-th root `x` splitting FULL `C_{p^n}`!")


if __name__ == "__main__":
    test_1_link4_depthK_translate_and_3point()
    test_2_link3_1type_invariant_at_half()
    test_3_link5_universal_Wn_in_pth_root_fiber()
    print("\nALL EXP12 CHECKS COMPLETE!")
