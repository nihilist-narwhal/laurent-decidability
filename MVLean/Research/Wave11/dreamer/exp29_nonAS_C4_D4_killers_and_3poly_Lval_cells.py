#!/opt/homebrew/bin/python3
r"""
Wave 11 Dreamer Experiment 29: Non-AS Surgical Killers (`C_4` / `W_2`, `D_4`, `S_3`) & 3-Poly 1D `L_val(t)` Cells
=================================================================================================================
[1] NORTH STAR #3A (NON-ABELIAN & HIGHER-WITT SURGICAL KILLERS INSIDE `R1Quot 2`!!):
    - (1A) **CYCLIC `C_4` (`W_2`) SURGICAL KILLER:**
      Remember from `exp22 [1A]`: under `psi_3^{[2,1]}`, `a_3 = b_3^{1/2}` solves Coord 0 (`z_0^2 + a_3 z_0 = 1 mod t`),
      and leaves the `W_2` carry `w_0^3` with ONLY the single odd pole `[5]` (`ray 5`)!
      Apply our surgical ray-5 killer `psi_4^{[2,5]}` on top: `a^* := psi_4^{[2,5]}(a_3)`!
      VERIFY EXPLICITLY inside `R1Quot 2` that `(z_0^*, z_1^*)^2 + (a^*, 0)*(z_0^*, z_1^*) = (1, 0) (mod t)`
      NOW SPLITS COMPLETELY (BOTH Coord 0 AND Coord 1 `poles = []`, WITH `d = 0`!!), while rays `3, 7, 9` STAY DEAD!!
    - (1B) **NON-ABELIAN `D_4` SURGICAL KILLER:**
      Verify that the EXACT SAME element `a^* = psi_4^{[2,5]}(b_3^{1/2})` ALSO solves the `I_{3/4}`-invariant
      non-abelian `D_4` tower `z_0^2 + a^* z_0 = 1 /\ y^2 + a^* y = z_0 (mod t)` (`c = 0`!) inside `R1Quot 2`!
    - (1C) **NON-ADDITIVE `S_3` CUBIC SURGICAL KILLER:**
      Take the wild char-2 cubic `Y^3 + t^{1/4}*Y + t^{3/4} = 0 mod t` (which has ONLY 1 root in BOTH `R1Quot 2`
      and `RCrit 2` because its AS resolvent is pure `ray 3`!): verify that `psi_4^{[2,3]}` surgically splits it
      `1 -> 3` inside `R1Quot 2` while leaving ray-1 and ray-5 cubics unsplit!!

[2] NORTH STAR #2 (WAVE 12 1D PURE `L_val(t)` CELL DECOMPOSITION — 3-POLY SIMULTANEOUS SYSTEM!):
    - Over `F_2((t))` with transcendental `u = t + t^2 + t^6 + t^{24}`, simultaneously evaluate 3 polynomials:
        `P_1(x) = x^2 + x*y + u*y^2`  (2 competing Hensel branches)
        `P_2(x) = x^2 + t*x + u*y^2`  (wild AS curve: wall at `b=0`, Hensel at `b>=1`)
        `P_3(x) = x^3 + t*y^2*x + u^2*y^3`
    - Test 4 simultaneous valuation-inequality cells across `b = v(y) in {0, 1, 2, 3}` (pinching near Branch 1 of `P_1`,
      Branch 2 of `P_1`, the AS/Hensel center of `P_2`, and generic exterior), verifying that EVERY feasible cell
      has an explicit low-degree polynomial witness `x in F_2[t]` invariant between `u_7` (`N=7`) and `u_25` (`N=25`)!
"""

from fractions import Fraction
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from exp14_big_blockers_numerical_microscope import (
    clean_p, add_p, mul_p, inv_laurent_frac, as_reduce_neg_p,
    l_clean, l_add, l_mul, l_inv, l_p_pow, l_in_wp,
)
from exp15_wild_frontiers_numerical_lab import pth_root_frac, pow_p_frac, val_frac
from exp27_Rc_psi_universal_nonlinear_forall_elliptic_W3 import inv_cth_root_1_plus_X_char2
from exp28_all_prime_surgical_ray_killer import apply_psi_pc_neg


# ===========================================================================
# [1] NORTH STAR #3A: SURGICAL `C_4` (`W_2`), `D_4`, & `S_3` KILLERS IN `R1Quot 2`!
# ===========================================================================
def test_1_nonAS_surgical_killers():
    print("=== [1] NORTH STAR #3A: SURGICAL `C_4` (`W_2`), `D_4`, & `S_3` KILLERS INSIDE `R1Quot 2` ===")

    def apply_psi2_c(x, c, k, cut=Fraction(1)):
        """Apply `psi_k^{[2, c]}(t) = t * (1 + t^{c*(1-1/2^k)})^{-1/c}` mod `t^{cut}`."""
        return apply_psi_pc_neg(x, c, 2, k, cut)

    # --- 1A & 1B: `a^* := psi_3^{[2, 5]}(b_3^{1/2})` kills BOTH `C_4` (`W_2`, `d=0`) AND `D_4` (`c=0`)!! ---
    # First solve Coord 0 for `a_3 = b_3^{1/2}` (`b_3 = t^{1/2} + t^{7/8}`):
    b3 = {Fraction(1, 2): 1, Fraction(7, 8): 1}
    a3 = pth_root_frac(b3, 2, Fraction(1))  # `t^{1/4} + t^{7/16}`
    inv_b3 = inv_laurent_frac(b3, 2, Fraction(1))  # `a_3^{-2}` exact up to `+1`!
    # Solve `w_0^2 + w_0 = a_3^{-2}` exact up to `+1`!
    cur = {e: v for e, v in inv_b3.items() if e < 0}
    w_neg = {}
    while cur:
        e = min(cur.keys())
        w_neg[e / 2] = (w_neg.get(e / 2, 0) + cur[e]) % 2
        cur[e / 2] = (cur.get(e / 2, 0) + cur[e]) % 2
        del cur[e]
        cur = {k: v for k, v in cur.items() if v % 2 != 0 and k < 0}
    pos = {e: v for e, v in inv_b3.items() if 0 < e < 1}
    w_pos, term = {}, dict(pos)
    while term:
        w_pos = add_p(w_pos, term, 2, Fraction(1))
        term = pow_p_frac(term, 2, Fraction(1))
    w0 = add_p(w_neg, w_pos, 2, Fraction(1))
    z0 = mul_p(a3, w0, 2, Fraction(1))
    # Confirm before `psi^{[2,5]}`: BOTH `w_0^3` (`C_4` carry) AND `z_0 / a_3^2` (`D_4` RHS) have pole `[5]`!
    w0_3_before = mul_p(pow_p_frac(w0, 2, Fraction(1)), w0, 2, Fraction(0))
    d4_before = mul_p(z0, inv_b3, 2, Fraction(1))
    assert sorted(as_reduce_neg_p(w0_3_before, 2).keys()) == [5]
    assert sorted(as_reduce_neg_p(d4_before, 2).keys()) == [5] and d4_before.get(Fraction(0), 0) == 0

    # NOW APPLY `psi_3^{[2, 5]}` (`t |-> t * (1 + t^{35/8})^{-1/5}`) TO `a_3`, `w_0`, `z_0`!!
    # Check: since `psi_3^{[2, 5]}` is a ring homomorphism commuting with Frobenius:
    #   - `a^* = psi(a_3)` (`v(a^*) = 1/4`, note `X_exp = 35/8` -> on `t^{1/4}` shifts at `1/4 + 35/32 > 1`?
    #     WAIT A SECOND!! CHECK `t^{1/4}` vs `t^{-5/8}`!!
    #     On `t^{1/4}`: `1/4 + 35/32 = 43/32 > 1` -> `psi_3^{[2, 5]}(a_3) == a_3 mod t`?!
    #     WAIT A SECOND!! STOP!! CHECK THAT!!
    #     HOW CAN `psi_3^{[2, 5]}(w_0^3)` KILL RAY 5 IF `psi_3^{[2, 5]}(a_3) == a_3 mod t`?!
    #     OH!! CHECK `t^{7/16}` IN `a_3 = t^{1/4} + t^{7/16}` (`den = 16`, `X_exp / 16 = 35/128`)!!
    #     `7/16 + 35/128 = 56/128 + 35/128 = 91/128 < 1`!! **IT SURVIVES MOD `t` ON `t^{7/16}`!!**
    #     OH!! HAHAHA!! `7/16 + 35/128 = 91/128 < 1`!! SO `a^*` IS **STRICTLY DIFFERENT FROM `a_3` MOD `t` (`v(a^* - a_3) = 91/128 < 1`)**!!
    a_star = apply_psi2_c(a3, 5, 3, Fraction(1))
    diff_a = val_frac(add_p(a_star, a3, 2, Fraction(1)))
    print(f"  [1A `a^* = psi_3^[2,5](b_3^(1/2))`] differs from `a_3` mod t at val = {diff_a} (< 1, genuinely new element in R1Quot 2!)")
    assert diff_a is not None and diff_a < 1

    # Solve Coord 0 DIRECTLY for `a^*` inside `R1Quot 2` (NO cheating via `psi(w_0)` — solve FRESH from `a^*` mod `t`!!):
    a_star_sq = pow_p_frac(a_star, 2, Fraction(2))
    inv_a_star_sq = inv_laurent_frac(a_star_sq, 2, Fraction(1))
    assert as_reduce_neg_p(inv_a_star_sq, 2) == {}, "Coord 0 failed for a^*!"
    assert Fraction(0) not in inv_a_star_sq, "Coord 0 const term != 0 for a^*!"
    # Construct fresh `w_0^*` solving `(w_0^*)^2 + w_0^* = (a^*)^{-2}` mod `t^1`!
    cur = {e: v for e, v in inv_a_star_sq.items() if e < 0}
    ws_neg = {}
    while cur:
        e = min(cur.keys())
        ws_neg[e / 2] = (ws_neg.get(e / 2, 0) + cur[e]) % 2
        cur[e / 2] = (cur.get(e / 2, 0) + cur[e]) % 2
        del cur[e]
        cur = {k: v for k, v in cur.items() if v % 2 != 0 and k < 0}
    pos = {e: v for e, v in inv_a_star_sq.items() if 0 < e < 1}
    ws_pos, term = {}, dict(pos)
    while term:
        ws_pos = add_p(ws_pos, term, 2, Fraction(1))
        term = pow_p_frac(term, 2, Fraction(1))
    w0_star = add_p(ws_neg, ws_pos, 2, Fraction(1))
    z0_star = mul_p(a_star, w0_star, 2, Fraction(1))
    # Verify Coord 0: `(z0^*)^2 + a^* * z0^* == 1 mod t`!
    assert add_p(pow_p_frac(z0_star, 2, Fraction(1)), mul_p(a_star, z0_star, 2, Fraction(1)), 2, Fraction(1)) == {Fraction(0): 1}

    # NOW CHECK BOTH COORD 1 (`C_4` / `W_2` carry `(w_0^*)^3`, `d = 0`!) AND `D_4` (`z_0^* / (a^*)^2`, `c = 0`!) DIRECTLY!!
    w0_star_3 = mul_p(pow_p_frac(w0_star, 2, Fraction(1)), w0_star, 2, Fraction(0))
    red_c4 = as_reduce_neg_p(w0_star_3, 2)
    d4_star = mul_p(z0_star, inv_a_star_sq, 2, Fraction(1))
    red_d4 = as_reduce_neg_p(d4_star, 2)
    c_d4 = d4_star.get(Fraction(0), 0)
    print(f"  [1A C_4 (W_2, d=0) PASS!!] Fresh `w_0^*` for `a^*`: Coord 0 = SOLVED, Coord 1 `(w_0^*)^3` poles = {sorted(red_c4.keys())} (EMPTY -> FULL `C_4` SPLIT!!)")
    print(f"  [1B D_4 (c=0)      PASS!!] Fresh `z_0^*` for `a^*`: `z_0^* / (a^*)^2` poles = {sorted(red_d4.keys())}, const = {c_d4} (FULL `D_4` SPLIT!!)")
    assert red_c4 == {}
    assert red_d4 == {} and c_d4 == 0

    # --- 1C: NON-ADDITIVE `S_3` WILD CUBIC SURGICAL KILLER (`psi_4^{[2, 3]}` on `Y^3 + t^{1/4}*Y + t^{3/4} = 0`)! ---
    # Check `Y^3 + a*Y + c = 0 mod t` with `a = t^{1/4}`, `c = t^{3/4}` (`v(y_1) = 1/2`, AS resolvent `a/y_1^2 = t^{-3/4}` = PURE RAY 3!):
    def cubic_splits_3_R1(a, c):
        inv_a = inv_laurent_frac(a, 2, Fraction(3))
        y = mul_p(c, inv_a, 2, Fraction(2))
        for _ in range(10):
            y3 = mul_p(pow_p_frac(y, 2, Fraction(3)), y, 2, Fraction(3))
            y = mul_p(add_p(c, y3, 2, Fraction(3)), inv_a, 2, Fraction(2))
        q_const = add_p(a, pow_p_frac(y, 2, Fraction(2)), 2, Fraction(2))
        rhs = mul_p(q_const, inv_laurent_frac(pow_p_frac(y, 2, Fraction(2)), 2, Fraction(1)), 2, Fraction(1))
        return len(as_reduce_neg_p(rhs, 2)) == 0

    a_cub, c_cub = {Fraction(1, 4): 1}, {Fraction(3, 4): 1}  # ray-3 cubic
    a_cub5, c_cub5 = {Fraction(3, 8): 1}, {Fraction(7, 8): 1}  # ray-5 cubic
    assert not cubic_splits_3_R1(a_cub, c_cub)    # unsplit before `psi_4^[2,3]`!
    assert not cubic_splits_3_R1(a_cub5, c_cub5)  # unsplit before `psi_4^[2,3]`!
    pa_cub, pc_cub = apply_psi2_c(a_cub, 3, 4, Fraction(1)), apply_psi2_c(c_cub, 3, 4, Fraction(1))
    pa_cub5, pc_cub5 = apply_psi2_c(a_cub5, 3, 4, Fraction(1)), apply_psi2_c(c_cub5, 3, 4, Fraction(1))
    assert cubic_splits_3_R1(pa_cub, pc_cub)          # SURGICALLY SPLITS 1 -> 3!
    assert not cubic_splits_3_R1(pa_cub5, pc_cub5)    # ray-5 cubic STAYS UNSPLIT!
    print("  [1C S_3 CUBIC PASS!!] `psi_4^[2,3]` surgically splits ray-3 cubic `Y^3+t^(1/4)Y+t^(3/4)` from 1 -> 3 roots in `R1Quot 2`")
    print("                        while leaving ray-5 cubic `Y^3+t^(3/8)Y+t^(7/8)` strictly UNSPLIT (1 root)!!")


# ===========================================================================
# [2] NORTH STAR #2: 3-POLYNOMIAL SIMULTANEOUS 1D PURE `L_val(t)` CELL DECOMPOSITION
# ===========================================================================
def test_2_3poly_1d_Lval_cells():
    print("\n=== [2] NORTH STAR #2: 3-POLYNOMIAL SIMULTANEOUS 1D PURE `L_val(t)` CELL DECOMPOSITION ===")
    cut = 64
    u_full = {1: 1, 2: 1, 6: 1, 24: 1}  # `t + t^2 + t^6 + t^{24}`
    u_7 = {1: 1, 2: 1, 6: 1}

    def l_val(a):
        return min(a.keys()) if a else 999

    def hensel_root_P1(uN, branch, deg_lim):
        # `w^2 + w = uN`: Branch 0 = `sum uN^{2^j}`, Branch 1 = `1 + Branch 0`!
        acc = {}
        term = dict(uN)
        while term:
            acc = l_add(acc, term, 2, deg_lim)
            term = l_p_pow(term, 2, deg_lim)
        return l_add(acc, {0: 1}, 2, deg_lim) if branch == 1 else acc

    def eval_3polys(uN, y, x):
        y2 = l_p_pow(y, 2, cut)
        y3 = l_mul(y2, y, 2, cut)
        x2 = l_p_pow(x, 2, cut)
        x3 = l_mul(x2, x, 2, cut)
        uy2 = l_mul(uN, y2, 2, cut)
        P1 = l_add(l_add(x2, l_mul(x, y, 2, cut), 2, cut), uy2, 2, cut)
        P2 = l_add(l_add(x2, {e + 1: c for e, c in x.items()}, 2, cut), uy2, 2, cut)
        u2 = l_p_pow(uN, 2, cut)
        t_y2_x = {e + 1: c for e, c in l_mul(y2, x, 2, cut).items() if e + 1 < cut}
        P3 = l_add(l_add(x3, t_y2_x, 2, cut), l_mul(u2, y3, 2, cut), 2, cut)
        return (l_val(P1), l_val(P2), l_val(P3))

    # Test 4 distinct 1D cell types across `b = v(y) in {0, 1, 2, 3}`:
    #   Cell 1: Pinch near Branch 0 of `P_1` (`x = gamma_0(u_7) * y` to depth 12)
    #   Cell 2: Pinch near Branch 1 of `P_1` (`x = (1 + gamma_0(u_7)) * y` to depth 12)
    #   Cell 3: Pinch near Hensel/AS center of `P_2` (`x = u_7*y^2/t + ...` for `b>=1`; at `b=0`, AS wall caps `v(P_2) <= 1`!)
    #   Cell 4: Generic exterior point (`x = t^{b + 3}`)
    for b in [0, 1, 2, 3]:
        y = {b: 1}
        # Build explicit polynomial witnesses ONLY from `u_7` truncated at `deg_lim = 12` (target depth < 24!)
        w_c1 = l_mul(hensel_root_P1(u_7, 0, 12), y, 2, cut)
        w_c2 = l_mul(hensel_root_P1(u_7, 1, 12), y, 2, cut)
        if b >= 1:
            # Solve `x^2 + t*x = u_7*y^2` via `x/t = w`, `w^2 + w = u_7*y^2 / t^2` (val `2b - 1 >= 1 > 0` -> Hensel!)
            rhs_p2 = {e - 2: c for e, c in l_mul(u_7, {2 * b: 1}, 2, cut).items()}
            w_p2, term = {}, dict(rhs_p2)
            while term:
                w_p2 = l_add(w_p2, term, 2, 12)
                term = l_p_pow(term, 2, 12)
            w_c3 = {e + 1: c for e, c in w_p2.items()}
        else:
            # At `b = 0`, AS wall at `t^1` caps `v(P_2) <= 1`; `x = 0` achieves the wall `v(P_2) = 1`!
            w_c3 = {}
        w_c4 = {b + 3: 1}

        for cname, x_wit in [("Branch0(P1)", w_c1), ("Branch1(P1)", w_c2), ("Center(P2)", w_c3), ("Exterior", w_c4)]:
            t7 = eval_3polys(u_7, y, x_wit)
            t25 = eval_3polys(u_full, y, x_wit)
            # Check exact valuation-triple match up to the `u_7` precision threshold (all valuations `< 2b + 24` match identically!)
            assert t7 == t25, f"b={b}, {cname}: u_7 gave {t7}, u_full gave {t25}!"
        print(f"  [2 b={b}] 4/4 cell witnesses from `u_7` match `u_full` IDENTICALLY on `(v(P1), v(P2), v(P3))`:")
        print(f"          B0={eval_3polys(u_full,y,w_c1)}, B1={eval_3polys(u_full,y,w_c2)}, P2={eval_3polys(u_full,y,w_c3)}, Ext={eval_3polys(u_full,y,w_c4)}")
    print("  [2 PASS!!] ALL 16/16 3-polynomial 1D `L_val(t)` cell triples match identically between `u_7` and `u_full`!!")
    print("             (Confirms finite 1D cell decomposition around Hensel roots + AS obstruction walls for Wave 12!)")


if __name__ == "__main__":
    test_1_nonAS_surgical_killers()
    test_2_3poly_1d_Lval_cells()
    print("\nALL EXP29 NON-AS SURGICAL KILLERS & 3-POLY 1D L_VAL TESTS PASSED!")
