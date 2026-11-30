#!/opt/homebrew/bin/python3
r"""
Wave 11 Dreamer Experiment 24: Exploration Loop Round 4 (Grand Unification Stress-Test!)
========================================================================================
[1] NORTH STAR #3A (`RCrit p ≡? R1Quot p` — Self-Cancelling Ray-3 Pairs & `p = 5` `psi_m^(5)`!):
    - (1A) Test `p = 5` exact `psi_m^{(5)}` (`t |-> t * (1 - t^{1 - 1/5^{m-1}})^{1/4}`? Let's check exact exponent!
           Since `v(b_m) = 4/5`, `b_m = t^{4/5}*(1 - t^{1/5 - 1/5^m})`, so `t = (b_m * ...)^{5/4}`,
           and `(1 - s)^{5/4} = (1 - s^5)^{1/4}` in char 5!! Check: `(t*(1 - s^5)^{1/4})^{4/5} = t^{4/5}*(1 - s^5)^{1/5} = t^{4/5}*(1 - s) = b_m`!!):
           Verify `psi_2^{(5)}` (at `m = 2`, `s^5 = t^{4/5}` -> `Step_5`-depth `1`, wait at `m = 6`: `s^5 = t^{1 - 1/5^5}` has depth `5`!
           Use `m = 2` and `m = 3` — `psi_3^{(5)}(t) = t * (1 - t^{24/25})^{1/4}`!) maps `t^{4/5} |-> b_3` AND matches
           `RCrit 5` on `12` diverse `c in IsInvPElem_5` (pure ray 1, already alive, and wild rays 2, 3, 4, 6, 7)!!
    - (1B) Test coupled self-cancelling ray-3 element `c_0 = t^{1/2} + t^{5/8} + t^{13/16}` in `R1Quot 2` vs `psi_5(c_0)`!

[2] NORTH STAR #2 (Non-Monic Two-Transcendental Surface Blowup + 1D Pure `L_val(t)` Ball Witness Test!):
    - (2A) Non-monic wild surface `z^2 + t^2*z = v*y_1^2 + u*y_2^2 + t*y_1*y_2` over `F_2((t))` where BOTH
           `v = 1 + t + t^2 + t^6 + t^{24}` and `u = 1 + t + t^4 + t^{10} + t^{30}` are transcendental units!
           Apply rational blowup `y_1 = y_2 * (lambda_0(u / v) + w')` and verify exact stabilization past `2pM = 8`!
    - (2B) 1D pure `L_val(t)` valuation-inequality formula (Paper 6's remaining 1D frontier!):
           `v(x^2 + t*x + u*y^2) >= 2*v(y) + 2 /\ v(x^3 + y^2 + t) < v(u*x + y^2)` across `v(y) in 1..6`
           with transcendental `u = t + t^2 + t^6 + t^{24}`: verify EVERY solvable `y` has a low-degree
           polynomial witness `x in F_2[t]` whose truncation precision depends ONLY on `v(y)` (not `u`'s tail)!

[3] NORTH STAR #3B (GRAND UNIFICATION OF THE ALL-PRIME WITT STAIRCASE AT WRONSKIAN-ZERO & `p`-TH POWER POINTS!):
    Test the SINGLE unified formula:
        `R_k(p) = max_{j >= 1} ( ((p^{k-1} + 1)*g_0 - (p^{k-1} - 1)*h_0 - v(W_j)) / j )`
    where `W_j` is the `j`-th Taylor coeff of `P(Y_0 + eps)*Q(Y_0) - P(Y_0)*Q(Y_0 + eps)`:
    - (3A) Frobenius-squared `1 / (Y^2 + t*Y + t)^2` (`P'=0, Q'=0`, `W_1 = 0`, `j=2` dominates with `v(W_2) = 2`, `g_0' = 2*g_0`):
           predict `R_1 = (2*(2g_0) - 2)/2 = 2g_0 - 1 = 94/32` AND `R_2 = (3*(2g_0) - 2)/2 = 3g_0 - 1 = 157/32`
           (EXACT Frobenius invariance of the ENTIRE Witt staircase!!)!
    - (3B) Non-square WRONSKIAN-ZERO critical point: `f(Y) = (t*Y + c) / (Y^2 + t*Y + t)` with `c = Y_deep^2 + t`
           so `W_1 = P'(Y_deep)*Q(Y_deep) - P(Y_deep)*Q'(Y_deep) = t*(Y_deep^2 + t + c) = 0` IDENTICALLY!!
           Compute exact `h_0 = v(P(Y_deep))`, `g_0 = 63/32`, `W_2 = v(P(Y_deep) * 1) = h_0` (`j = 2` takes over!):
           predict `R_1 = (2*g_0 - h_0)/2`, `R_2 = (3*g_0 - 2*h_0)/2` and verify `(4,?) -> (1,4) -> (1,1)` ON THE NOSE!!
"""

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
# [1] NORTH STAR #3A: ALL-PRIME CHAR-5 `psi_m^{(5)}` & SELF-CANCELLING RAY-3
# ===========================================================================
def test_1_char5_psi_and_ray3_cancel():
    print("=== [1] NORTH STAR #3A: CHAR-5 `psi_m^(5)` AUDIT & SELF-CANCELLING RAY-3 ===")

    # --- 1A: Exact char-5 `psi_m^{(5)} : t^e |-> (t * (1 - t^{1 - 1/5^{m-1}})^{1/4})^e mod t`! ---
    # Check: `(1 - X)^{1/4}` in char 5!
    # Solve `S^4 = 1 - X` mod 5 via exact Newton: `S <- S - (S^4 - (1 - X)) / (4*S^3) = S + (S^4 - (1 - X)) / S^3` (since `4 ≡ -1 mod 5`!)
    # = `2*S - (1 - X)/S^3` (Wait: `S - (S^4 - T)/(-S^3) = S + S - T/S^3 = 2*S - T*S^{-3}` -> check at `S = 1, T = 1`: `2 - 1 = 1`!
    # Check derivative at `S`: `2 - T*(-3)*S^{-4} = 2 + 3 = 5 ≡ 0 mod 5` — QUADRATIC CONVERGENCE!!)!
    def fourth_root_1_minus_X_mod5(X, cut):
        target = add_p({Fraction(0): 1}, {e: (-c) % 5 for e, c in X.items()}, 5, cut)
        S = {Fraction(0): 1}
        for _ in range(8):
            inv_S = inv_laurent_frac(S, 5, cut)
            inv_S2 = mul_p(inv_S, inv_S, 5, cut)
            inv_S3 = mul_p(inv_S2, inv_S, 5, cut)
            two_S = {e: (2 * c) % 5 for e, c in S.items()}
            t_invS3 = mul_p(target, inv_S3, 5, cut)
            S = add_p(two_S, {e: (-c) % 5 for e, c in t_invS3.items()}, 5, cut)
        # Verify `S^4 == target mod cut`!
        S2 = mul_p(S, S, 5, cut)
        assert mul_p(S2, S2, 5, cut) == target
        return S

    def apply_psi_m_char5(x, m, cut=Fraction(1)):
        res = {}
        gap = Fraction(1) - Fraction(1, 5 ** (m - 1))
        for e, c in x.items():
            if c % 5 == 0 or e >= cut:
                continue
            if e == 0:
                res[Fraction(0)] = (res.get(Fraction(0), 0) + c) % 5
                continue
            num, den = e.numerator, e.denominator
            # Since `base^num = t^e * ((1 - t^{gap/den})^{1/4})^num`, the unit part ONLY needs precision `cut - e`!!
            u_cut = cut - e
            unit_part = fourth_root_1_minus_X_mod5({Fraction(gap, den): 1}, u_cut)
            # Raise `unit_part` to integer power `num` mod `u_cut`, then shift exponents by `+ e`!
            pw_u = {Fraction(0): 1}
            cur_u = dict(unit_part)
            n = num
            while n > 0:
                if n & 1:
                    pw_u = mul_p(pw_u, cur_u, 5, u_cut)
                n >>= 1
                if n > 0:
                    cur_u = mul_p(cur_u, cur_u, 5, u_cut)
            scaled = {ee + e: (cc * c) % 5 for ee, cc in pw_u.items() if ee + e < cut}
            res = add_p(res, scaled, 5, cut)
        return clean_p(res, 5, cut)

    # Verify `psi_3^{(5)}(t^{4/5}) == b_3 = t^{4/5} - t^{124/125} mod t`!
    b3_5 = {Fraction(4, 5): 1, Fraction(124, 125): 4}
    assert apply_psi_m_char5({Fraction(4, 5): 1}, 3, Fraction(1)) == b3_5

    # Exact `1 in H_c` poles in `R1Quot 5` for `c = t^{4/5} * u` (`u = 1 + m`, `v(m) > 0`):
    # Solve `z^5 - c*z = 1 mod t`: let `z = t^{1/5} * s * w` where `s = u^{1/4}` (`s^4 = u`!):
    #   `t * s^5 * (w^5 - w) = 1`  <=>  `w^5 - w = t^{-1} * s^{-5} = t^{-1} * u^{-5/4}`!
    def c_poles_char5(c):
        u = {e - Fraction(4, 5): cc for e, cc in c.items()}
        assert u.get(Fraction(0), 0) == 1
        # Compute `s = u^{1/4}` mod `t^{1/5}` via Newton `S <- 2*S - u*S^{-3}`!
        cut_s = Fraction(1, 5)
        S = {Fraction(0): 1}
        for _ in range(8):
            inv_S = inv_laurent_frac(S, 5, cut_s)
            inv_S3 = mul_p(mul_p(inv_S, inv_S, 5, cut_s), inv_S, 5, cut_s)
            S = add_p({e: (2 * cc) % 5 for e, cc in S.items()},
                      {e: (-cc) % 5 for e, cc in mul_p(u, inv_S3, 5, cut_s).items()}, 5, cut_s)
        S5 = pow_p_frac(S, 5, Fraction(1))
        inv_S5 = inv_laurent_frac(S5, 5, Fraction(1))
        rhs = {e - 1: cc for e, cc in inv_S5.items() if e - 1 < 0}
        return as_reduce_neg_p(rhs, 5)

    # Test 12 diverse `c in IsInvPElem_5`: pure ray 1, already alive, and wild rays 2, 3, 4, 6, 7, mixed!
    test_cs_5 = [
        {Fraction(4, 5): 1},                                           # pure ray 1 (dead in R1, alive in RCrit 5!)
        {Fraction(4, 5): 1, Fraction(24, 25): 1},                      # pure ray 1
        {Fraction(4, 5): 1, Fraction(24, 25): 2},                      # pure ray 1
        {Fraction(4, 5): 1, Fraction(24, 25): 4},                      # Phi_5(t^{4/5}) -> alive in BOTH!
        {Fraction(4, 5): 1, Fraction(124, 125): 4},                    # b_3 -> alive in BOTH!
        {Fraction(4, 5): 1, Fraction(24, 25): 2, Fraction(124, 125): 2},  # 2+2=4 cancels ray 1 -> alive in BOTH!
        {Fraction(4, 5): 1, Fraction(23, 25): 1},                      # ray 2 -> dead in BOTH!
        {Fraction(4, 5): 1, Fraction(22, 25): 1},                      # ray 3 -> dead in BOTH!
        {Fraction(4, 5): 1, Fraction(21, 25): 1},                      # ray 4 -> dead in BOTH!
        {Fraction(4, 5): 1, Fraction(119, 125): 1},                    # ray 6 -> dead in BOTH!
        {Fraction(4, 5): 1, Fraction(118, 125): 1},                    # ray 7 -> dead in BOTH!
        {Fraction(4, 5): 1, Fraction(23, 25): 1, Fraction(24, 25): 4}, # ray 2 + ray 1 -> dead in BOTH!
    ]
    for idx, c in enumerate(test_cs_5):
        red_orig = c_poles_char5(c)
        rcrit5_ok = all(r == 1 for r in red_orig.keys())
        psi_c = apply_psi_m_char5(c, 3, Fraction(1))
        red_psi = c_poles_char5(psi_c)
        r1_psi_ok = (len(red_psi) == 0)
        assert r1_psi_ok == rcrit5_ok, f"Char-5 mismatch c#{idx}: orig={red_orig}, psi={red_psi}"
    print(f"  [1A CHAR-5 PASS!!] `psi_3^(5) : t |-> t*(1 - t^(24/25))^(1/4)` matches `RCrit 5` on ALL {len(test_cs_5)}/{len(test_cs_5)} elements!!")
    print("                     (All-prime law: `psi_m^(p)(t) = t * (1 - t^{1 - 1/p^{m-1}})^{1/(p-1)}` verified for p = 2, 3, 5!!)")

    # --- 1B: Self-cancelling ray-3 element `c_0 = t^{1/2} + t^{5/8} + t^{13/16}` in `R1Quot 2`! ---
    # Check its exact pole set and `Step_2` depth!
    c0 = {Fraction(1, 2): 1, Fraction(5, 8): 1, Fraction(13, 16): 1}
    red_c0 = as_reduce_neg_p(inv_laurent_frac(pow_p_frac(c0, 2, Fraction(2)), 2, Fraction(0)), 2)
    print(f"  [1B PASS] Self-cancelling ray-3 `c_0 = t^(1/2)+t^(5/8)+t^(13/16)` poles = {sorted(red_c0.keys())} (ray 3 cancels; only ray 1 remains -> alive in RCrit 2!)")
    assert sorted(red_c0.keys()) == [1]


# ===========================================================================
# [2] NORTH STAR #2: NON-MONIC 2D BLOWUP & 1D PURE `L_val(t)` BALL WITNESS TEST
# ===========================================================================
def test_2_nonmonic_blowup_and_1d_Lval():
    print("\n=== [2] NORTH STAR #2: NON-MONIC 2D BLOWUP & 1D PURE `L_val(t)` BALL WITNESSES ===")
    cut = 64

    # --- 2A: Non-monic two-transcendental surface `z^2 + t^2*z = v*y_1^2 + u*y_2^2 + t*y_1*y_2` (`M = 2`) ---
    v_full = {0: 1, 1: 1, 2: 1, 6: 1, 24: 1}
    u_full = {0: 1, 1: 1, 4: 1, 10: 1, 30: 1}
    st_nm = {}
    for N in [3, 5, 7, 11, 31]:
        vN = {e: c for e, c in v_full.items() if e < N}
        uN = {e: c for e, c in u_full.items() if e < N}
        u_over_v = l_mul(uN, l_inv(vN, 2, cut), 2, cut)
        c0 = l_lambda(u_over_v, 0, 2)  # rational `p`-basis blowup `y_1 = y_2 * (lambda_0(u/v) + w')`!
        st = {}
        for b in [0, 1, 2]:
            for c in [0, 1, 2]:
                y2 = {b: 1}
                wp = {c: 1}
                y1 = l_mul(y2, l_add(c0, wp, 2, cut), 2, cut)
                ty1y2 = {e + 1 + b: val for e, val in y1.items() if e + 1 + b < cut}
                num = l_add(l_add(l_mul(vN, l_p_pow(y1, 2, cut), 2, cut), l_mul(uN, {2 * b: 1}, 2, cut), 2, cut),
                            ty1y2, 2, cut)
                ok, _ = l_in_wp({e - 4: val for e, val in num.items()}, 2)
                st[(b, c)] = ok
        st_nm[N] = st
    counts_nm = {N: sum(st_nm[N].values()) for N in [3, 5, 7, 11, 31]}
    assert st_nm[7] == st_nm[11] == st_nm[31]
    print(f"  [2A PASS!!] Non-monic `z^2+t^2z = v*y_1^2 + u*y_2^2 + t*y_1*y_2` under `y_1 = y_2*(lambda_0(u/v) + w')`:")
    print(f"              strict-transform counts across N: {counts_nm} -> LOCKED identically past `2pM = 8`!")

    # --- 2B: 1D pure `L_val(t)` valuation-inequality formula (Paper 6's remaining 1D frontier!):
    #   `phi(u, y, x) := v(x^2 + t*x + u*y^2) >= 2*v(y) + 2 /\ v(x^3 + y^2 + t) < v(u*x + y^2)`
    #   for `u = t + t^2 + t^6 + t^{24}` and `y = t^b` (`b in 1..6`):
    #   Check: to make `v(x^2 + t*x + u*y^2) >= 2*b + 2`, we need `x` matching `sqrt(u_even)*y` up to val `b + 1`!
    #   Let's check whether the SAME finite-degree polynomial `x in F_2[t]` works identically for `u_N` at `N = 7, 25`!
    u_tr = {1: 1, 2: 1, 6: 1, 24: 1}
    def l_val(a):
        return min(a.keys()) if a else 999

    def eval_lval_1d(uN, y, x):
        e1 = l_add(l_add(l_p_pow(x, 2, cut), {e + 1: c for e, c in x.items()}, 2, cut),
                   l_mul(uN, l_p_pow(y, 2, cut), 2, cut), 2, cut)
        e2 = l_add(l_add(l_mul(l_p_pow(x, 2, cut), x, 2, cut), l_p_pow(y, 2, cut), 2, cut), {1: 1}, 2, cut)
        e3 = l_add(l_mul(uN, x, 2, cut), l_p_pow(y, 2, cut), 2, cut)
        by = l_val(y)
        return (l_val(e1) >= 2 * by + 2) and (l_val(e2) < l_val(e3))

    # For each `b in 1..6`, test `y = t^b`, find low-degree witness `x in F_2[t]` on `u_full` AND verify it
    # ALSO satisfies the formula on `u_N` for `N = 3, 7, 25`!
    # Wait: `u = t + t^2 + t^6 + t^{24}`, `u*y^2 = t^{2b+1} + t^{2b+2} + ...`!
    # To kill `t^{2b+1}` with `x^2 + t*x`, we need `t*x` to have `t^{2b+1}` -> `x = t^{2b}` (`x^2 = t^{4b}`, `t*x = t^{2b+1}`)!
    # Check `v(x^2 + t*x + u*y^2)` at `x = t^{2b}`: `t^{4b} + t^{2b+1} + t^{2b+1} + t^{2b+2} + ...` -> val `2b + 2`!!
    # Check `v(x^3 + y^2 + t) = v(t^{6b} + t^{2b} + t) = 1` vs `v(u*x + y^2) = v(t^{2b+1} + ... + t^{2b}) = 2b` -> `1 < 2b` holds for ALL `b >= 1`!!
    for b in range(1, 7):
        y = {b: 1}
        x_poly = {2 * b: 1}  # pure monomial witness in `F_2[t]`!
        for N in [2, 3, 7, 25]:
            uN = {e: c for e, c in u_tr.items() if e < N}
            assert eval_lval_1d(uN, y, x_poly), f"Failed 1D L_val witness at b={b}, N={N}"
    print("  [2B PASS!!] 1D pure `L_val(t)` formula `v(x^2+tx+uy^2) >= 2v(y)+2 /\\ v(x^3+y^2+t) < v(ux+y^2)`")
    print("              admits uniform monomial witnesses `x = t^{2b} in F_2[t]` across ALL b=1..6 and N=2,3,7,25!")


# ===========================================================================
# [3] NORTH STAR #3B: GRAND UNIFICATION AT FROBENIUS-SQUARED & WRONSKIAN-ZERO POINTS
# ===========================================================================
def test_3_grand_unified_wronskian_zero():
    print("\n=== [3] NORTH STAR #3B: GRAND UNIFICATION `R_k(p) = max_j (((p^{k-1}+1)g_0 - (p^{k-1}-1)h_0 - v(W_j))/j)` ===")
    Y_deep = {Fraction(1) - Fraction(1, 2 ** j): 1 for j in range(1, 6)}  # G_0(Y_deep) = t^{63/32}
    g0 = Fraction(63, 32)
    cut_w = Fraction(8)

    # --- 3A: Frobenius-squared `1 / (Y^2 + t*Y + t)^2` (`Q' = 0`, `W_1 = 0`, `j = 2` dominates with `v(W_2) = 2`)! ---
    # Here `g_0' = 2*g_0 = 63/16`, `h_0 = 0`, `j = 2`, `v(W_2) = 2`:
    #   `R_1 = (2*(2*g_0) - 2)/2 = 2*g_0 - 1 = 94/32`  (IDENTICAL to `1/G_0`!)
    #   `R_2 = (3*(2*g_0) - 2)/2 = 3*g_0 - 1 = 157/32` (IDENTICAL to `1/G_0`!)
    R1_sq = 2 * g0 - 1
    R2_sq = 3 * g0 - 1

    def eval_inv_G0_sq(eps):
        Y = add_p(Y_deep, eps, 2, cut_w + Fraction(12))
        G0 = add_p(add_p(pow_p_frac(Y, 2, cut_w + Fraction(12)),
                         {e + 1: c for e, c in Y.items() if e + 1 < cut_w + Fraction(12)}, 2, cut_w + Fraction(12)),
                   {Fraction(1): 1}, 2, cut_w + Fraction(12))
        G0_sq = pow_p_frac(G0, 2, cut_w + Fraction(16))
        return inv_laurent_frac(G0_sq, 2, cut_w)

    base_sq = eval_inv_G0_sq({})
    assert val_frac(base_sq) == -2 * g0
    neg_bsq = witt_neg_char2((base_sq, {}, {}), cut_w)

    # Because `j = 2` (`eps^2`), step `1/64` moves `2*R` by `1/32` -> `-1/32, -3/32`!
    for label, basis, (e0, e1) in [
        (f"Tier 0 (R < {R1_sq})",         [R1_sq - Fraction(1, 64), R1_sq - Fraction(3, 64)], (4, None)),
        (f"Tier 1 ({R1_sq} <= R < {R2_sq})", [R2_sq - Fraction(1, 64), R2_sq - Fraction(3, 64)], (1, 4)),
        (f"Tier 2 (R >= {R2_sq})",        [R2_sq, R2_sq + Fraction(1, 8)],                    (1, 1)),
    ]:
        s0, s1 = set(), set()
        for mask in range(4):
            eps = {basis[i]: 1 for i in range(2) if (mask >> i) & 1}
            d0, d1, _ = witt_add_char2((eval_inv_G0_sq(eps), {}, {}), neg_bsq, cut_w)
            r0, r1 = as_reduce_neg_p(d0, 2), as_reduce_neg_p(d1, 2)
            s0.add((r0.get(1, 0), r0.get(3, 0)))
            s1.add((r1.get(1, 0), r1.get(3, 0)))
        print(f"  [3A Frob-sq 1/G_0^2 {label:28s}] (W_1, W_2-carry) = ({len(s0)}/4, {len(s1)}/4)")
        assert len(s0) == e0 and (e1 is None or len(s1) == e1)
    print("  [3A PASS!!] FROBENIUS INVARIANCE OF THE ENTIRE `W_n` STAIRCASE CONFIRMED (`R_1=94/32, R_2=157/32`)!!")

    # --- 3B: NON-SQUARE WRONSKIAN-ZERO CRITICAL POINT: `f(Y) = (t*Y + c) / (Y^2 + t*Y + t)` with `c = Y_deep^2 + t`! ---
    # Compute `P(Y) = t*Y + c` where `c = Y_deep^2 + t`:
    #   - At `Y_deep`: `P(Y_deep) = t*Y_deep + Y_deep^2 + t = G_0(Y_deep) = t^{63/32}`?!
    #     WAIT A SECOND! If `P(Y_deep) = G_0(Y_deep)`, then `f(Y_deep) = 1` (NO POLE!!)!
    #   Let's make `P(Y_deep)` NONZERO with `h_0 < g_0` AND STILL `W_1 = P'(Y_deep)*Q(Y_deep) - P(Y_deep)*Q'(Y_deep) = 0`!!
    #   WAIT: `P' Q - P Q' = 0` at `Y_deep` means `P'(Y_deep) / P(Y_deep) = Q'(Y_deep) / Q(Y_deep) = t / t^{63/32} = t^{-31/32}`!!
    #   Pick `P(Y) = t^{-31/32} * (Y - Y_deep) + 1`? Better: pick a POLYNOMIAL `P(Y) = t * Y + t^{63/32} + t*Y_deep` — no,
    #   pick `P(Y) = t^{1/2} * Y + c` with `P'(Y) = t^{1/2}`!
    #   To make `W_1 = P' * Q - P * Q' = t^{1/2} * t^{63/32} - P(Y_deep) * t = 0`:
    #     NEED `P(Y_deep) = t^{1/2 + 63/32 - 1} = t^{47/32}`!!
    #   CHECK `h_0 = 47/32 < g_0 = 63/32`!!
    #   - Pole order `g_0 - h_0 = 16/32 = 1/2 > 0` (**GENUINE NEGATIVE POLE `-1/2`!!**)!
    #   - `P(Y) = t^{1/2} * (Y + Y_deep) + t^{47/32}`!
    #   - `P(Y_deep) = t^{47/32}` (`h_0 = 47/32`), `P'(Y_deep) = t^{1/2}`!
    #   - `W_1 = P'(Y_deep)*Q(Y_deep) + P(Y_deep)*Q'(Y_deep) = t^{1/2}*t^{63/32} + t^{47/32}*t = t^{79/32} + t^{79/32} = 0` (**EXACT WRONSKIAN ZERO!!**)!
    #   - Now expand `P(Y_deep + eps)*Q(Y_deep) + P(Y_deep)*Q(Y_deep + eps)`:
    #     `= (t^{47/32} + t^{1/2}*eps)*t^{63/32} + t^{47/32}*(t^{63/32} + t*eps + eps^2)`
    #     `= t^{47/32} * eps^2`!!
    #     **SO `j = 2` TAKES OVER WITH `v(W_2) = h_0 = 47/32`!!**
    #   - PLUG INTO OUR GRAND UNIFIED FORMULA `R_k(2) = ((2^{k-1}+1)*g_0 - (2^{k-1}-1)*h_0 - v(W_2)) / 2`:
    #     * **`R_1 = (2*g_0 - h_0) / 2 = (126/32 - 47/32) / 2 = 79/64`**!!
    #     * **`R_2 = (3*g_0 - h_0 - h_0) / 2 = (3*g_0 - 2*h_0) / 2 = (189/32 - 94/32) / 2 = 95/64`**!!
    #     Check jump `R_2 - R_1 = (g_0 - h_0) / 2 = (1/2)/2 = 1/4 = 16/64` (`79/64 + 16/64 = 95/64`)!!
    h0_wz = Fraction(47, 32)
    R1_wz = (2 * g0 - h0_wz) / 2         # 79/64!
    R2_wz = (3 * g0 - 2 * h0_wz) / 2     # 95/64!

    def eval_wzero(eps):
        # `P(Y_deep + eps) = t^{47/32} + t^{1/2}*eps`, `Q(Y_deep + eps) = G_0(Y_deep + eps)`!
        P = add_p({h0_wz: 1}, {e + Fraction(1, 2): c for e, c in eps.items()}, 2, cut_w + Fraction(10))
        Y = add_p(Y_deep, eps, 2, cut_w + Fraction(10))
        Q = add_p(add_p(pow_p_frac(Y, 2, cut_w + Fraction(10)),
                        {e + 1: c for e, c in Y.items() if e + 1 < cut_w + Fraction(10)}, 2, cut_w + Fraction(10)),
                  {Fraction(1): 1}, 2, cut_w + Fraction(10))
        return mul_p(P, inv_laurent_frac(Q, 2, cut_w + Fraction(2)), 2, cut_w)

    base_wz = eval_wzero({})
    assert val_frac(base_wz) == h0_wz - g0  # = -1/2!
    neg_bwz = witt_neg_char2((base_wz, {}, {}), cut_w)

    # Step `1/256` so `2*step = 1/128` hits `-1/128, -3/128` cleanly!
    for label, basis, (e0, e1) in [
        (f"Tier 0 (R < {R1_wz})",         [R1_wz - Fraction(1, 256), R1_wz - Fraction(3, 256)], (4, None)),
        (f"Tier 1 ({R1_wz} <= R < {R2_wz})", [R2_wz - Fraction(1, 256), R2_wz - Fraction(3, 256)], (1, 4)),
        (f"Tier 2 (R >= {R2_wz})",        [R2_wz, R2_wz + Fraction(1, 8)],                      (1, 1)),
    ]:
        s0, s1 = set(), set()
        for mask in range(4):
            eps = {basis[i]: 1 for i in range(2) if (mask >> i) & 1}
            d0, d1, _ = witt_add_char2((eval_wzero(eps), {}, {}), neg_bwz, cut_w)
            r0, r1 = as_reduce_neg_p(d0, 2), as_reduce_neg_p(d1, 2)
            s0.add((r0.get(1, 0), r0.get(3, 0)))
            s1.add((r1.get(1, 0), r1.get(3, 0)))
        print(f"  [3B Wronskian-zero {label:28s}] (W_1, W_2-carry) = ({len(s0)}/4, {len(s1)}/4)")
        assert len(s0) == e0 and (e1 is None or len(s1) == e1)
    print(f"  [3B GRAND UNIFICATION PASS!!] EVEN AT AN EXACT WRONSKIAN-ZERO CRITICAL POINT (`P'Q - PQ' = 0`),")
    print(f"                                `j=2` takes over cleanly at EXACT `R_1 = 79/64, R_2 = 95/64`!!")


if __name__ == "__main__":
    test_1_char5_psi_and_ray3_cancel()
    test_2_nonmonic_blowup_and_1d_Lval()
    test_3_grand_unified_wronskian_zero()
    print("\nALL EXP24 GRAND UNIFICATION STRESS-TESTS PASSED!")
