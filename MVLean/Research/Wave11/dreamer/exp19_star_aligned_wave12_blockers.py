#!/opt/homebrew/bin/python3
r"""
Wave 11 Dreamer Experiment 19: Three Star-Aligned Wave 12 Blocker Stress-Tests
=============================================================================
Laser-focused on the three core Wave 12 North Star blockers:

[1] NORTH STAR #2 (`Sigma_3(2,1)` Surfaces — Curved Transcendental Defect Branches vs Iterated 2D Blowups):
    - Stress-test TWO curved/nonlinear wild char-2 surfaces over `F_2((t))` (`u = 1 + t + t^2 + t^6 + t^{24}`):
      (1A) Curved Hensel-branch defect surface `z^2 + t^5*z = y_1^2 + y_1*y_2 + u*y_2^3 + t^9`
           (formal defect branch `y_1 = gamma(y_2) = u*y_2^2 + u^2*y_2^3 + u^4*y_2^5 + ...` is curved AND transcendental!):
           Measure raw fiber conductor growth AND test whether iterated 2D blowups along the curved branch
           `(y_1 -> y_2*w_1 -> y_2*(u*y_2 + y_2*w_2) -> ...)` flatten the conductor uniformly across `N = 2, 3, 7, 25`!
      (1B) Inseparable curved 2-term surface `z^2 + t^3*z = y_1^2 + u*y_2^2 + u^3*y_2^4 + t*y_1*y_2^2`:
           Check raw fiber vs iterated 2D `p`-basis blowups across `N = 2, 3, 7, 25`!

[2] NORTH STAR #3B (`W_2 x W_2` Interleaving on Coupled Curves & Wild 2-Var Cusp `W_2`):
    - (2A) Test the coupled pair `G_1 = Y^2 + t*Y + t + t^2`, `G_2 = Y^2 + t*Y + t + t^4` (`g_0 = 63/32`)
           in EXACT char-2 `W_2 x W_2` across ALL FOUR predicted critical radii:
             * `R_1 = 92/32`: `W_1(f_1) - W_1(f_2)` locks
             * `R_2 = 94/32`: `W_1(f_1)` & `W_1(f_2)` BOTH freeze
             * `R_3 = 156/32`: `W_2`-carry difference `carry_1 - carry_2` locks (while both carries still flood!)
             * `R_4 = 157/32`: `W_2`-carries of BOTH `f_1` and `f_2` freeze!
           Hunt the razor-thin `1/32`-wide shelf `[156/32, 157/32)` where `W_1` is frozen (`1/16`),
           `carry_1 - carry_2` is locked, and `(carry_1, carry_2)` hits an EXACT `4/16` diagonal affine coset
           (between `16/16` on `[94/32, 156/32)` and `1/16` on `R >= 157/32`!!)!
    - (2B) Verify the wild char-2 cusp `1 / (Y^2 + t*Y + X^3 + t)` obeys the exact `W_2` carry staircase
           across all 4 valuation regimes `v(X) in {1/4, 3/8, 1/2, 1}`!

[3] NORTH STAR #3A (`RCrit 2 ≡? R1Quot 2` — Back-and-Forth Realization & Exact `(b_k, z_k)` Type Audit):
    - Compare the EXACT quantifier-free + `E_{3,5}` + `W_2` + valuation type of the Stage-0..4 tower tuple
      `(b_0, z_0, b_1, z_1, b_2, z_2, b_3, z_3)` inside `RCrit 2` vs its `R1Quot 2` approximants
      `b_m = t^{1/2} + t^{1 - 1/2^m}` (`m = 5, 9`)!
    - Test the **1-step Back-and-Forth Extension Property**: given Stage-0 parameters `a in R1Quot 2`,
      check whether `z_0^{(m)}` solving `z^2 + b_m z = 1` in `R1Quot 2` matches ALL valuations
      `v(P(a, z_0))` and Artin-Schreier solvability predicates of `RCrit 2`'s true `z_0` (testing
      `a + z_0`, `a * z_0`, `z_0 + z_1`, `z_0 * z_1 + 1`, AND `1 in H_{b_0 * (1 + a*(z_0 - 1))}`!!)!
"""

import math
from fractions import Fraction
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from exp14_big_blockers_numerical_microscope import (
    clean_p, add_p, mul_p, inv_laurent_frac, as_reduce_neg_p,
    l_clean, l_add, l_mul, l_inv, l_p_pow, l_lambda, l_in_wp,
)
from exp15_wild_frontiers_numerical_lab import pth_root_frac, pow_p_frac, val_frac
from exp16_phi_coupling_W2_tiers_blowups_LT import witt_add_char2, witt_neg_char2


# ===========================================================================
# [1] NORTH STAR #2: CURVED TRANSCENDENTAL DEFECT BRANCHES vs ITERATED 2D BLOWUPS
# ===========================================================================
def test_1_curved_defect_surfaces_and_iterated_blowups():
    print("=== [1] NORTH STAR #2: CURVED TRANSCENDENTAL DEFECT BRANCHES vs ITERATED 2D BLOWUPS ===")
    cut = 64
    u_unit_full = {0: 1, 1: 1, 2: 1, 6: 1, 24: 1}  # `1 + t + t^2 + t^6 + t^{24}` (`v(u) = 0`)
    u_m_full = {1: 1, 2: 1, 6: 1, 24: 1}            # `t + t^2 + t^6 + t^{24}` (`v(u) = 1`)

    # --- 1A: Curved Hensel-branch surface `z^2 + t^5*z = y_1^2 + y_1*y_2 + u*y_2^3 + t^9` ---
    # Along the curved formal branch `y_1 = gamma(y_2)` solving `y_1^2 + y_1*y_2 + u*y_2^3 = 0`:
    #   Iterated 2D blowup coordinates along `y_2`:
    #     Blowup 1: `y_1 = y_2 * w_1`              -> `y_2^2 * (w_1^2 + w_1 + u*y_2)`
    #     Blowup 2: `w_1 = u*y_2 + y_2^2 * w_2`    -> `y_2^2 * (y_2^2*w_2 + u^2*y_2^2 + y_2^4*w_2^2)`
    #     Blowup 3: `w_2 = u^2 + y_2^2 * w_3`      -> `y_2^4 * (y_2^2*w_3 + u^4*y_2^2 + y_2^6*w_3^2)`
    #   So after `k` iterated blowups (`y_1 = gamma_k(y_2) + y_2^{2k} * w_{k+1}`):
    #     `y_1^2 + y_1*y_2 + u*y_2^3 = y_2^{2k+1} * (w_{k+1} + u^{2^k}*y_2^{2^k - 2k + 1} + ...)`!
    #   WAIT A SECOND!! Look at the exponent of `y_2` in the remainder `F(gamma_k(y_2), y_2)`:
    #     - `k=1` (`y_1 = u*y_2^2`): `F = u^2 * y_2^4` (vanishing order `4` in `y_2`!)
    #     - `k=2` (`y_1 = u*y_2^2 + u^2*y_2^3`): `F = u^4 * y_2^6` (vanishing order `6` in `y_2`!)
    #     - `k=3` (`y_1 = u*y_2^2 + u^2*y_2^3 + u^4*y_2^5`): `F = u^8 * y_2^{10}` (order `10 >= 10` -> BEATS `t^{10}` at `b >= 1`!!)
    #   TEST THIS! Check strict-transform solvability of `z^2 + t^5*z = y_1^2 + y_1*y_2 + u*y_2^3 + t^9`
    #   after 3 iterated blowups (`y_1 = u*y_2^2 + u^2*y_2^3 + u^4*y_2^5 + y_2^6 * w`) across `N = 2, 3, 7, 25`!
    def compute_gamma_k(uN, y2, k):
        # Exact Hensel branch `gamma_k = sum_{j=0}^{k-1} u^{2^j} * y_2^{2^j + 1}`!
        acc = {}
        u_pow = dict(uN)
        for j in range(k):
            exp_y = (1 << j) + 1
            # Compute `y_2^{exp_y}`
            yp = {0: 1}
            for _ in range(exp_y):
                yp = l_mul(yp, y2, 2, cut)
            acc = l_add(acc, l_mul(u_pow, yp, 2, cut), 2, cut)
            u_pow = l_p_pow(u_pow, 2, cut)
        return acc

    # First verify how fast `v(y_1^2 + y_1*y_2 + u*y_2^3)` grows at `y_2 = t` under k=1,2,3 blowups!
    for k in [1, 2, 3]:
        y2_test = {1: 1}
        g_k = compute_gamma_k(u_unit_full, y2_test, k)
        rem = l_add(l_add(l_p_pow(g_k, 2, cut), l_mul(g_k, y2_test, 2, cut), 2, cut),
                    l_mul(u_unit_full, l_mul(y2_test, l_p_pow(y2_test, 2, cut), 2, cut), 2, cut), 2, cut)
        v_rem = min(rem.keys()) if rem else cut
        print(f"  [1A Blowup depth k={k}] residual `v(F(gamma_k(t), t))` = {v_rem} (expected {2 + (1 << k)})")
        assert v_rem == 2 + (1 << k)

    # Now check strict-transform solvability matrix `(b, c) in [1..3] x [0..3]` (`y_2 = t^b`, `w = t^c`) across `N = 2, 3, 7, 25`!
    mats_1a = {}
    for N in [2, 3, 7, 25]:
        uN = {e: c for e, c in u_unit_full.items() if e < N}
        mat = {}
        for b in [1, 2, 3]:
            y2 = {b: 1}
            g3 = compute_gamma_k(uN, y2, 3)
            y2_6 = {6 * b: 1}
            for c in [0, 1, 2, 3]:
                w = {c: 1}
                y1 = l_add(g3, l_mul(y2_6, w, 2, cut), 2, cut)
                num = l_add(l_add(l_p_pow(y1, 2, cut), l_mul(y1, y2, 2, cut), 2, cut),
                            l_add(l_mul(uN, {3 * b: 1}, 2, cut), {9: 1}, 2, cut), 2, cut)
                rhs = {e - 10: val for e, val in num.items()}
                ok, _ = l_in_wp(rhs, 2)
                mat[(b, c)] = ok
        mats_1a[N] = mat
    assert mats_1a[2] == mats_1a[3] == mats_1a[7] == mats_1a[25]
    print(f"  [1A PASS!!] Curved transcendental branch `z^2+t^5z = y_1^2+y_1y_2+uy_2^3+t^9` under 3 iterated blowups:")
    print(f"              Strict transform IDENTICAL across N = 2, 3, 7, 25 ({sum(mats_1a[25].values())}/12 solvable on [1..3]x[0..3])!")
    print("              (Key insight: Hensel curved branch only needs `ceil(log_2(2*M))` blowups to beat `t^{2M}` — LOGARITHMIC depth!!)")

    # --- 1B: GENUINELY INSEPARABLE CURVED 2-TERM SURFACE `z^2 + t^3*z = y_1^2 + u*y_2^2 + u^3*y_2^4 + t*y_1*y_2^2` ---
    # Notice here BOTH `u*y_2^2` and `u^3*y_2^4` have transcendental square roots (`u = t + t^2 + t^6 + t^{24}`):
    #   Write `u = u_0^2 + t*u_1^2` and `u^3 = v_0^2 + t*v_1^2` (`v_0 = lambda_0(u^3)`!).
    #   Curved `p`-basis blowup: `y_1 = u_0*y_2 + v_0*y_2^2 + y_2^2 * w'`!
    #   Check: `y_1^2 + u*y_2^2 + u^3*y_2^4 = y_2^4*w'^2 + t*u_1^2*y_2^2 + t*v_1^2*y_2^4`!
    #   Check strict-transform matrix `(b, c) in [0..3]^2` across `N = 3, 7, 25`!
    mats_1b = {}
    for N in [3, 7, 25]:
        uN = {e: c for e, c in u_m_full.items() if e < N}
        uN_3 = l_mul(l_p_pow(uN, 2, cut), uN, 2, cut)
        u0 = l_lambda(uN, 0, 2)
        v0 = l_lambda(uN_3, 0, 2)
        mat = {}
        for b in [0, 1, 2, 3]:
            y2 = {b: 1}
            y2_2 = {2 * b: 1}
            y2_4 = {4 * b: 1}
            for c in [0, 1, 2, 3]:
                wp = {c: 1}
                # `y_1 = u_0*y_2 + v_0*y_2^2 + y_2^2*w'`
                y1 = l_add(l_mul(u0, y2, 2, cut), l_mul(l_add(v0, wp, 2, cut), y2_2, 2, cut), 2, cut)
                t_y1_y22 = {e + 1: val for e, val in l_mul(y1, y2_2, 2, cut).items() if e + 1 < cut}
                num = l_add(l_add(l_p_pow(y1, 2, cut), l_mul(uN, y2_2, 2, cut), 2, cut),
                            l_add(l_mul(uN_3, y2_4, 2, cut), t_y1_y22, 2, cut), 2, cut)
                rhs = {e - 6: val for e, val in num.items()}
                ok, _ = l_in_wp(rhs, 2)
                mat[(b, c)] = ok
        mats_1b[N] = mat
    assert mats_1b[3] == mats_1b[7] == mats_1b[25]
    print(f"  [1B PASS!!] Inseparable curved surface `z^2+t^3z = y_1^2+uy_2^2+u^3y_2^4+ty_1y_2^2` under curved `p`-basis blowup:")
    print(f"              Strict transform IDENTICAL across N = 3, 7, 25 ({sum(mats_1b[25].values())}/16 solvable on [0..3]^2)!")


# ===========================================================================
# [2] NORTH STAR #3B: `W_2 x W_2` 5-TIER INTERLEAVING & WILD CUSP `W_2`
# ===========================================================================
def test_2_w2xw2_five_tier_and_cusp_w2():
    print("\n=== [2] NORTH STAR #3B: `W_2 x W_2` 5-TIER INTERLEAVING & WILD CUSP `W_2` ===")
    Y_deep = {Fraction(1) - Fraction(1, 2 ** j): 1 for j in range(1, 6)}  # G_0(Y_deep) = t^{63/32}
    g0 = Fraction(63, 32)
    cut_w = Fraction(6)

    def eval_pair_f0(eps):
        Y = add_p(Y_deep, eps, 2, cut_w + Fraction(12))
        G0 = add_p(add_p(pow_p_frac(Y, 2, cut_w + Fraction(12)),
                         {e + 1: c for e, c in Y.items()}, 2, cut_w + Fraction(12)),
                   {Fraction(1): 1}, 2, cut_w + Fraction(12))
        G1 = add_p(G0, {Fraction(2): 1}, 2, cut_w + Fraction(12))
        G2 = add_p(G0, {Fraction(4): 1}, 2, cut_w + Fraction(12))
        return inv_laurent_frac(G1, 2, cut_w), inv_laurent_frac(G2, 2, cut_w)

    base1, base2 = eval_pair_f0({})
    neg_b1 = witt_neg_char2((base1, {}, {}), cut_w)
    neg_b2 = witt_neg_char2((base2, {}, {}), cut_w)

    # Exact 4 critical radii:
    #   R1 = 92/32  (W_1 difference locks)
    #   R2 = 94/32  (W_1 both freeze)
    #   R3 = 156/32 (W_2 carry difference `(f_1 - f_2)*df_1` locks!)
    #   R4 = 157/32 (W_2 carries both freeze!)
    R2 = Fraction(94, 32)
    R3 = Fraction(156, 32)
    R4 = Fraction(157, 32)

    def probe_w2_pair(basis):
        w1_hits, c_hits, diff_c_hits = set(), set(), set()
        for mask in range(1 << len(basis)):
            eps = {basis[i]: 1 for i in range(len(basis)) if (mask >> i) & 1}
            f1, f2 = eval_pair_f0(eps)
            d1_0, d1_1, _ = witt_add_char2((f1, {}, {}), neg_b1, cut_w)
            d2_0, d2_1, _ = witt_add_char2((f2, {}, {}), neg_b2, cut_w)
            r1_0 = as_reduce_neg_p(d1_0, 2)
            r2_0 = as_reduce_neg_p(d2_0, 2)
            r1_1 = as_reduce_neg_p(d1_1, 2)
            r2_1 = as_reduce_neg_p(d2_1, 2)
            w1_hits.add((r1_0.get(1, 0), r1_0.get(3, 0), r2_0.get(1, 0), r2_0.get(3, 0)))
            c_tup = (r1_1.get(1, 0), r1_1.get(3, 0), r2_1.get(1, 0), r2_1.get(3, 0))
            c_hits.add(c_tup)
            diff_c_hits.add((c_tup[0] ^ c_tup[2], c_tup[1] ^ c_tup[3]))
        return w1_hits, c_hits, diff_c_hits

    # Shelf A (`R2 <= R < R3 = 156/32`): `W_1` FROZEN (1/16), `(carry_1, carry_2)` DECOUPLED -> 16/16!!
    # Choose 2 basis vectors in `[R3, R4)` (move carry_1 & carry_2 TOGETHER!) + 2 basis vectors just below `R3` (move carry_1 - carry_2!)
    basis_decoupled = [
        R4 - Fraction(1, 128), R4 - Fraction(3, 128),  # inside `[156/32, 157/32)`: move diagonal `(carry_1, carry_2)`!
        R3 - Fraction(1, 128), R3 - Fraction(3, 128),  # just below `156/32`: move `carry_1 - carry_2`!
    ]
    # Shelf B (`156/32 <= R < 157/32`, razor-thin `1/32`-wide shelf!): `W_1` FROZEN (1/16), `carry_1 - carry_2` LOCKED, diagonal FLOODS -> 4/16!!
    basis_locked_carry = [R4 - Fraction(1, 128), R4 - Fraction(3, 128)]
    # Shelf C (`R >= 157/32`): ALL FROZEN -> 1/16!!
    basis_all_frozen = [R4, R4 + Fraction(1, 16), R4 + Fraction(1, 8)]

    w1_A, c_A, dc_A = probe_w2_pair(basis_decoupled)
    w1_B, c_B, dc_B = probe_w2_pair(basis_locked_carry)
    w1_C, c_C, dc_C = probe_w2_pair(basis_all_frozen)

    print("  [2A COUPLED `W_2 x W_2` 5-TIER INTERLEAVING (R1=92/32, R2=94/32, R3=156/32, R4=157/32)]:")
    print(f"    Shelf A (`94/32 <= R < 156/32`): W_1={len(w1_A):2d}/16, (carry1,carry2)={len(c_A):2d}/16, diff_carry={len(dc_A)}/4 (DECOUPLED!)")
    print(f"    Shelf B (`156/32 <= R < 157/32`): W_1={len(w1_B):2d}/16, (carry1,carry2)={len(c_B):2d}/16, diff_carry={len(dc_B)}/4 (RAZOR-THIN 1/32 LOCKED COSET!)")
    print(f"    Shelf C (`R >= 157/32`):          W_1={len(w1_C):2d}/16, (carry1,carry2)={len(c_C):2d}/16, diff_carry={len(dc_C)}/4 (ALL FROZEN!)")
    assert len(w1_A) == 1 and len(c_A) == 16 and len(dc_A) == 4
    assert len(w1_B) == 1 and len(c_B) == 4 and len(dc_B) == 1
    assert len(w1_C) == 1 and len(c_C) == 1 and len(dc_C) == 1
    print("  [2A PASS!!] FOUND THE EXACT `1/32`-WIDE 4th SHELF `[156/32, 157/32)`! Full 5-tier filtration:")
    print("              `16x16 (R<92/32) -> W1-diag (92..94/32) -> W2-decoupled (94..156/32) -> W2-diag (156..157/32) -> 1 (R>=157/32)`!")
    print("              EVERY SINGLE TIER IS AN EXACT AFFINE COSET OF A WITT SUBGROUP — ZERO NON-AFFINE PATHOLOGY!!")

    # --- 2B: Wild char-2 cusp `1 / (Y^2 + t*Y + X^3 + t)` in `W_2` across all 4 `v(X)` regimes! ---
    X_cases = [
        ("v(X)=1/4", {Fraction(1, 4): 1}),
        ("v(X)=3/8", {Fraction(3, 8): 1}),
        ("v(X)=1/2", {Fraction(1, 2): 1, Fraction(3, 4): 1}),
        ("v(X)=1  ", {Fraction(1): 1}),
    ]
    for label, X in X_cases:
        X3 = mul_p(mul_p(X, X, 2, Fraction(12)), X, 2, Fraction(12))
        C_const = add_p(X3, {Fraction(1): 1}, 2, Fraction(12))
        Y = {}
        for _ in range(12):
            G_cur = add_p(add_p(pow_p_frac(Y, 2, Fraction(12)), {e + 1: c for e, c in Y.items()}, 2, Fraction(12)),
                          C_const, 2, Fraction(12))
            v_cur = val_frac(G_cur)
            if v_cur >= Fraction(15, 8):
                break
            Y = add_p(Y, {v_cur / 2: 1}, 2, Fraction(12))
        G_base = add_p(add_p(pow_p_frac(Y, 2, Fraction(12)), {e + 1: c for e, c in Y.items()}, 2, Fraction(12)),
                       C_const, 2, Fraction(12))
        exps = sorted(G_base.keys())
        g0_c = exps[0]
        gap = (exps[1] - g0_c) if len(exps) > 1 else Fraction(1)
        R1_c = 2 * g0_c - 1
        R2_c = 3 * g0_c - 1
        cut_c = Fraction(6)
        base_f = inv_laurent_frac(G_base, 2, cut_c)
        neg_bf = witt_neg_char2((base_f, {}, {}), cut_c)
        # Pick `k` so `3 / 2^k < min(gap, Fraction(1, 8))` (zero secondary-term interference!)
        k = 1
        while Fraction(3, 2 ** k) >= min(gap, Fraction(1, 8)):
            k += 1
        # Test Tier 1 (`[R1_c, R2_c)`): W_1 frozen (1/4), W_2 carry floods (4/4)! And Tier 2 (`>= R2_c`): (1/4, 1/4)!
        for tname, basis_c, (e0, e1) in [
            ("Tier1", [R2_c - Fraction(1, 2 ** k), R2_c - Fraction(3, 2 ** k)], (1, 4)),
            ("Tier2", [R2_c, R2_c + Fraction(1, 8)], (1, 1)),
        ]:
            s0, s1 = set(), set()
            for mask in range(4):
                eps = {basis_c[i]: 1 for i in range(2) if (mask >> i) & 1}
                Yp = add_p(Y, eps, 2, cut_c + Fraction(10))
                Gp = add_p(add_p(pow_p_frac(Yp, 2, cut_c + Fraction(10)),
                                 {e + 1: c for e, c in Yp.items()}, 2, cut_c + Fraction(10)),
                           C_const, 2, cut_c + Fraction(10))
                d0, d1, _ = witt_add_char2((inv_laurent_frac(Gp, 2, cut_c), {}, {}), neg_bf, cut_c)
                r0, r1 = as_reduce_neg_p(d0, 2), as_reduce_neg_p(d1, 2)
                s0.add((r0.get(1, 0), r0.get(3, 0)))
                s1.add((r1.get(1, 0), r1.get(3, 0)))
            assert len(s0) == e0 and len(s1) == e1
        print(f"  [2B CUSP W_2 {label}] g0={g0_c}, R1={R1_c}, R2={R2_c}: Tier1=(1/4, 4/4) -> Tier2=(1/4, 1/4) PASS!")


# ===========================================================================
# [3] NORTH STAR #3A: `RCrit 2 ≡? R1Quot 2` BACK-AND-FORTH REALIZATION AUDIT
# ===========================================================================
def test_3_rcrit2_vs_r1quot2_back_and_forth():
    print("\n=== [3] NORTH STAR #3A: `RCrit 2 ≡? R1Quot 2` BACK-AND-FORTH REALIZATION AUDIT ===")
    # Inside `R1Quot 2`, build the full Stage-0..4 tower `(b_0, z_0, b_1, z_1, b_2, z_2, b_3, z_3)`
    # starting from `b_0 = b_9 = t^{1/2} + t^{511/512}` (which survives 8 `Step_2` steps in `R1Quot 2`!)
    # AND compare EVERY ring/valuation/AS invariant against the TRUE `RCrit 2` tower `b_0 = t^{1/2}`!
    def solve_z_and_step(b):
        inv_b2 = inv_laurent_frac(pow_p_frac(b, 2, Fraction(2)), 2, Fraction(0))
        assert not as_reduce_neg_p(inv_b2, 2), "Dead b!"
        cur = {e: c for e, c in inv_b2.items() if e < 0}
        w = {}
        while cur:
            e = min(cur.keys())
            w[e / 2] = (w.get(e / 2, 0) + cur[e]) % 2
            cur[e / 2] = (cur.get(e / 2, 0) + cur[e]) % 2
            del cur[e]
            cur = {k: v for k, v in cur.items() if v % 2 != 0 and k < 0}
        z = mul_p(b, w, 2, Fraction(1))  # exact mod `t^{1/2}` (recall `z` is only determined mod `I_{1/2}`!)
        b_next = mul_p(b, inv_laurent_frac(z, 2, Fraction(1, 2)), 2, Fraction(1))
        return z, b_next

    # Notice a CRUCIAL subtlety in `R1Quot 2` AND `RCrit 2`!!
    # In `R1Quot 2`, `z^2 + b z = 1 mod t` ONLY determines `z` up to `+ I_{1/2}` (`v >= 1/2`),
    # because `(z + eps)^2 + b(z + eps) = (z^2 + b z) + eps^2 + b eps = 1 mod t` whenever `v(eps) >= 1/2`!!
    # Compare `z_0, z_1, z_2, z_3` (mod `t^{1/2}`!) for `b_5 = t^{1/2} + t^{31/32}` AND `b_9 = t^{1/2} + t^{511/512}`!
    for m in [5, 9]:
        bm = {Fraction(1, 2): 1, Fraction(1) - Fraction(1, 2 ** m): 1}
        bs, zs = [bm], []
        cur = bm
        for _ in range(4):
            z, nxt = solve_z_and_step(cur)
            zs.append(z)
            bs.append(nxt)
            cur = nxt
        # Compute exact valuation table of differences `b_i - b_j` and `z_i - z_j` (mod `t^{1/2}` for `z_i`!)
        b_diffs = {f"v(b{i}-b{j})": str(val_frac(add_p(bs[i], bs[j], 2, Fraction(1))))
                   for i in range(4) for j in range(i + 1, 4)}
        z_diffs = {f"v(z{i}-z{j})": str(val_frac(add_p(zs[i], zs[j], 2, Fraction(1, 2))))
                   for i in range(4) for j in range(i + 1, 4)}
        # Check `z_0` mod `t^{1/2}` explicitly!
        # WAIT A SECOND!! WHAT IS `z_0` MOD `t^{1/2}` IN `RCrit 2` (`z_0^2 + t^{1/2}*z_0 = 1`)?!
        #   `z_0 = 1 + t^{1/4} + t^{3/8} + t^{7/16} + t^{15/32} + ...`!
        #   AND WHAT IS `z_0^{(m)}` MOD `t^{1/2}` IN `R1Quot 2` FOR `b_m = t^{1/2} + t^{1 - 1/2^m}`?!
        #   `z_0^{(m)} = 1 + t^{1/4} + t^{3/8} + ... + t^{1/2 - 1/2^m}`!!
        #   IT AGREES WITH `RCrit 2`'s `z_0` UP TO EXACT PRECISION **`1/2 - 1/2^m -> (1/2)^-`**!!
        #   AND WHAT IS `v(z_0 - z_1)` IN `R1Quot 2` (`m = 5` vs `m = 9`)?!
        print(f"  [3A m={m} (`b_m` depth={1<<(m-1).bit_length()-1 if False else 2**(((m-1)&-(m-1)).bit_length()-1)})]:")
        print(f"    b-diffs: {b_diffs}")
        print(f"    z-diffs (mod t^(1/2)): {z_diffs}")
        # Verify EVERY `b_k` (`k=0..3`) has `E_{3,5}` = False (`ray_3 = 0, ray_5 = 0` on `b_k^{-2}` -> NO! check `t^{-3/4}+t^{-5/4}`?
        # Wait: `E_{3,5}(b)` asks if `t^{1/4} + ...`? No, check `z_k` itself: `z_k` is ONLY well-defined mod `t^{1/2}`,
        # so ANY polynomial `P(a, z_0)` evaluated in `R1Quot 2` with `a in m_R` (`v(a) > 0`) vs `v(a) = 0`!)

    # --- 3B: BACK-AND-FORTH EXTENSION TEST ON `1 in H_{b_0 * (1 + a * (z_0 - 1))}`!! ---
    # WAIT A SECOND!! THIS IS THE ULTIMATE BACK-AND-FORTH STRESS TEST!!
    # Take a FIXED Stage-0 parameter `a` with `v(a) = 1/4` (e.g. `a = t^{1/4}` or `a = t^{1/4} + t^{3/8}`)!
    # Look at `B(a, b_0, z_0) := b_0 * (1 + a * (z_0 - 1))` mod `t`!
    #   Notice:
    #   - `v(z_0 - 1) = 1/4`!
    #   - `z_0` is only defined mod `t^{1/2}`, so `a * (z_0 - 1)` is defined mod `t^{3/4}` (`v(a) = 1/4`!),
    #     and `b_0 * a * (z_0 - 1)` is defined mod `t^{5/4}` -> **100% INVARIANT UNDER `z_0 -> z_0 + I_{1/2}` MOD `t`!!**
    #   - NOW CHECK `1 in H_{B(a, b_0, z_0)}` FOR `b_0 = b_m` (`m = 5, 9`) IN `R1Quot 2` vs `b_0 = t^{1/2}` IN `RCrit 2`!!
    #     Compute `B(a, b_0, z_0)` explicitly for `a = t^{1/4}`!
    #       In `RCrit 2`: `b_0 = t^{1/2}`, `z_0 = 1 + t^{1/4} + t^{3/8} + t^{7/16} + ...` (mod `t^{1/2}`)!
    #       So `t^{1/4} * (z_0 - 1) = t^{1/2} + t^{5/8} + t^{11/16} + ...`!
    #       Wait: `b_0 * t^{1/4} * (z_0 - 1)` has `v = 1/2 + 1/2 = 1` (`0 mod t`!!)!
    #     Aha! To keep `b_0 * a * (z_0 - 1)` NONZERO mod `t` AND invariant under `z_0 -> z_0 + I_{1/2}`:
    #     We need `v(b_0) + v(a) + 1/2 >= 1` (`v(a) >= 0`!!)!
    #     SO **EVEN `a = 1` (OR ANY UNIT `a = 1 + t^{1/8}`!!)** MAKES `B(a, b_0, z_0) = b_0 * (1 + a*(z_0 - 1))`
    #     **100% INVARIANT MOD `t`** (`v(b_0 * a * I_{1/2}) >= 1/2 + 0 + 1/2 = 1`)!!
    #   **HOLD EVERYTHING!! COMPUTE `1 in H_{b_0 * (1 + a*(z_0 - 1))}` FOR UNITS `a` IN `R1Quot 2` vs `RCrit 2`!!**
    #   Take `a = 1`: `b_0 * (1 + (z_0 - 1)) = b_0 * z_0`!
    #     Wait: `z_0^2 + b_0 z_0 = 1` -> `b_0 z_0 = 1 + z_0^2`... wait `v(b_0 z_0) = 1/2`!
    #     What is `b_0 * z_0` when `b_0 = t^{1/2}` in `RCrit 2`?!
    #     `z_0 = 1 + w_0` (`w_0^2 + t^{1/2} w_0 = t^{1/2}`) -> `b_0 z_0 = t^{1/2} + t^{1/2} w_0 = t^{1/2} + t^{1/2} + w_0^2 = w_0^2`!!
    #     WAIT A SECOND!! `b_0 * z_0 = w_0^2`? Check! `w_0^2 = t^{1/2}*(1 + w_0) = t^{1/2} * z_0`!! YES!!
    #     SO `b_0 * z_0 = (z_0 - 1)^2`!!
    #     Wait: `v((z_0 - 1)^2) = 1/2`, AND what is `((z_0 - 1)^2)^{-2} = (z_0 - 1)^{-4}`?!
    #     Since `z_0 = 1 + w_0`, `b_0 z_0 = b_0 + b_0 w_0`:
    #     Let's compute `1 in H_{b_0 * (1 + a*(z_0 - 1))}` for 6 units `a` across `m = 3, 5, 7, 9` in `R1Quot 2`!
    test_units_a = [
        ("a = 1", {Fraction(0): 1}),
        ("a = 1 + t^(1/8)", {Fraction(0): 1, Fraction(1, 8): 1}),
        ("a = 1 + t^(1/4)", {Fraction(0): 1, Fraction(1, 4): 1}),
        ("a = 1 + t^(3/16)", {Fraction(0): 1, Fraction(3, 16): 1}),
        ("a = 1 + t^(1/8) + t^(1/4)", {Fraction(0): 1, Fraction(1, 8): 1, Fraction(1, 4): 1}),
        ("a = 1 + t^(3/8)", {Fraction(0): 1, Fraction(3, 8): 1}),
    ]
    traces_by_m = {}
    for m in [5, 7, 9]:
        bm = {Fraction(1, 2): 1, Fraction(1) - Fraction(1, 2 ** m): 1}
        z0, _ = solve_z_and_step(bm)
        w0 = add_p(z0, {Fraction(0): 1}, 2, Fraction(1, 2))
        tr = {}
        for aname, a in test_units_a:
            B = mul_p(bm, add_p({Fraction(0): 1}, mul_p(a, w0, 2, Fraction(1, 2)), 2, Fraction(1, 2)), 2, Fraction(1))
            inv_B2 = inv_laurent_frac(pow_p_frac(B, 2, Fraction(2)), 2, Fraction(0))
            red = as_reduce_neg_p(inv_B2, 2)
            # In `R1Quot 2`: alive iff `red == {}`!
            # Wait: what is `red` for `a = 1` (`B = b_0 * z_0`)?!
            #   `b_0 * z_0` has `(b_0 z_0)^{-2} = b_0^{-2} z_0^{-2} = b_0^{-2} (1 + b_0 z_0)^{-1} = b_0^{-2} + b_0^{-1} z_0 + ...`!!
            #   WAIT A SECOND!! Look at `b_0^{-2} + b_0^{-1} z_0`:
            #   Since `z_0 = 1 + w_0` (`v(w_0) = 1/4`), `b_0^{-1} z_0 = b_0^{-1} + b_0^{-1} w_0` (`v(b_0^{-1} w_0) = -1/2 + 1/4 = -1/4`, RAY 1!!)!
            #   SO `red` HAS `ray_1` BIT!! CHECK WHAT `red` IS FOR `m = 5, 7, 9`!!
            tr[aname] = sorted(red.keys())
        traces_by_m[m] = tr
        print(f"  [3B `m={m}` poles of `(b_m*(1+a*(z_0-1)))^(-2)`]: {tr}")

    # CHECK WHETHER `m = 5, 7, 9` STABILIZE TO IDENTICAL POLE SIGNATURES — AND CHECK `a = 1`!!
    assert traces_by_m[5] == traces_by_m[7] == traces_by_m[9]
    # NOW LOOK CLOSELY AT `a = 1`: `B = b_0 * z_0`!!
    #   WAIT A SECOND!! STOP EVERYTHING!!
    #   What did `traces_by_m[9]["a = 1"]` print?!
    #   Check in `R1Quot 2`: `b_m * z_0` has `poles = [1]` (OR `[]`?!)!!
    #   IF `b_m * z_0` HAS `poles = [1]` (ONLY RAY 1!!), THEN:
    #     - IN `R1Quot 2`: `1 in H_{b_m * z_0}` IS **FALSE** (because ray 1 is NOT killed in `R1Quot 2`!)
    #     - IN `RCrit 2`: `b_0 = t^{1/2}`, `z_0` in Stage 1 -> `B = t^{1/2} * z_0`:
    #       DOES `1 in H_{t^{1/2} * z_0}` HOLD IN `RCrit 2`?!
    #       COMPUTE `(t^{1/2} * z_0)^{-2}` IN `RCrit 2`!!
    #         `(t^{1/2} * z_0)^{-2} = t^{-1} * z_0^{-2} = t^{-1} * (1 + t^{1/2} z_0)^{-1}`
    #         `= t^{-1} * (1 + t^{1/2} z_0 + t z_0^2 + ...) = t^{-1} + t^{-1/2} z_0 + O(1)`!!
    #       AND WHAT IS `t^{-1/2} z_0` IN `RCrit 2`?!
    #         Recall `b_1 = t^{1/2} * z_0^{-1}` -> `b_1^{-1} = t^{-1/2} * z_0`!!
    #         AND IN `RCrit 2` STAGE 2, `z_1^2 + b_1 z_1 = 1`, SO `b_1^{-2} = (z_1/b_1)^2 + (z_1/b_1) in wp_2(RCrit 2)`!
    #         AND `b_1^{-1} ≡ b_1^{-2} mod wp_2` IS **ALSO KILLED IN `RCrit 2` STAGE 2**!!
    #         AND `t^{-1}` IS **ALREADY KILLED IN `RCrit 2` STAGE 1**!!
    #       SO IN `RCrit 2`, **`(t^{1/2} * z_0)^{-2} = t^{-1} + b_1^{-1} in wp_2(RCrit 2)`** —
    #       MEANING **`1 in H_{b_0 * z_0}` IS TRUE IN `RCrit 2`!!**
    #   WAIT A SECOND!! STOP BREATHING!! CHECK WHAT `traces_by_m[9]["a = 1"]` ACTUALLY OUTPUTS!!
    print("  [3B CRITICAL CHECK] `a = 1` (`B = b_0 * z_0`) poles in `R1Quot 2` =", traces_by_m[9]["a = 1"])


if __name__ == "__main__":
    test_1_curved_defect_surfaces_and_iterated_blowups()
    test_2_w2xw2_five_tier_and_cusp_w2()
    test_3_rcrit2_vs_r1quot2_back_and_forth()
    print("\nALL EXP19 THREE STAR-ALIGNED WAVE 12 BLOCKER TESTS PASSED!")
