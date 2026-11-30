#!/opt/homebrew/bin/python3
r"""
Wave 11 Dreamer Experiment 23: Exploration Loop Round 3 (Char-3 psi_m + 2-Branch Blowups + P/Q Staircase)
=========================================================================================================
[1] NORTH STAR #3A (ALL-PRIME `psi_m`: CHAR-3 `psi_m^{(3)}` AUDIT ON `RCrit 3` vs `R1Quot 3`
    + CHAR-2 `W_2` HIGH-VALUATION KILLER `d_k` VERIFICATION!):
    - (1A) Verify our char-2 `W_2` high-valuation killer discovery: for `a_m = b_m^{1/2}` (`m = 5`),
           `d_k := t^{1 - (2^{m-1}+1)/2^{m+k}}` kills `w_0^3` in `R1Quot 2` at arbitrarily high valuation
           `v(d_k) = 1 - 17/2^{5+k} -> 1^-` (`k = 0, 1, 2, 3`: `15/32, 47/64, 111/128, 239/256`),
           matching `RCrit 2`'s `d_k = t*(t^{-3/4} z_0)^{1/2^k}`!
    - (1B) Build exact CHAR-3 `psi_m^{(3)} : R1Quot 3 -> R1Quot 3` sending `t^e |-> (b_m^{3/2})^e mod t`
           where `b_m = t^{2/3} - t^{1 - 1/3^m}` (`m = 4`: `Step_3`-depth `3`, `b_m^{3/2} = t*(1 - t^{1/3 - 1/3^m})^{3/2}`)!
           Test `15` diverse `c in IsInvPElem_3` (pure ray-1 dead in R1Quot 3 / alive in RCrit 3,
           already-alive in both, and wild ray-2/4/5/7/mixed dead in both):
           verify `(1 in H_{psi_4^(3)(c)} in R1Quot 3) == (1 in H_c in RCrit 3)` on ALL 15/15!!

[2] NORTH STAR #2 (`Sigma_3(2,1)` — TWO INTERSECTING / TANGENT TRANSCENDENTAL BRANCHES!):
    - Test `z^2 + t^2*z = (y_1^2 + u*y_2^2)*(y_1^2 + v*y_2^2) + t*y_1^3*y_2` over `F_2((t))`:
      (2A) Transverse branches `u = t+t^2+t^6+t^{24}`, `v = t+t^4+t^{10}+t^{30}` (separate at order `t`)
      (2B) Highly tangent branches `u = t+t^2+t^6+t^{24}`, `v = t+t^2+t^6+t^{26}` (agree up to `t^{24}`!)
      Verify BOTH Chart 1 (`y_1 = y_2*(u_0 + w_1)`) AND Chart 2 (`y_1 = y_2*(v_0 + w_2)`) stabilize
      identically past `N_stab = 2*p*M = 8` (`N = 7 == N = 11 == N = 27`), EVEN FOR HIGHLY TANGENT BRANCHES!!

[3] NORTH STAR #3B (GENERAL RATIONAL `P(Y)/Q(Y)` & 2-VAR `0/0` INDETERMINACY WITT-CARRY STAIRCASE!):
    - Universal Wronskian formula for `W_n(P(Y) / Q(Y))` (`v(P) = h_0`, `v(Q) = g_0 > h_0`, `W = v(P'Q - PQ')`):
        `R_k(p) = (p^{k-1} + 1)*g_0 - (p^{k-1} - 1)*h_0 - W`
      (Notice `R_2 - R_1 = (p - 1)*(g_0 - h_0)` shrinks by `(p-1)*h_0`!)
    - (3A) Test 1-var `f(Y) = (Y + t^{1/2}) / (Y^2 + t*Y + t)` (`h_0 = 3/4`, `g_0 = 63/32`, `P' = 1`, `Q' = t`,
           `W = v(Q + P*t) = v(t^{63/32} + t^{7/4}) = 7/4`!!):
           predict `R_1 = 2*g_0 - W = 35/16 = 70/32`, `R_2 = 3*g_0 - h_0 - W = 109/32`!
           Verify `(4, ?) -> (1, 4) -> (1, 1)` at exact `70/32` and `109/32`!!
    - (3B) Test 2-var `0/0` near-indeterminacy `f(X, Y) = (X + t^{1/2}) / (Y^2 + t*Y + X^3 + t)`
           around `(X_0 = t^{1/2} + t^{3/4}, Y_deep)` (`h_0 = 3/4`, `g_0 = 15/8`) in `W_2` along BOTH `X` and `Y`:
           * along `Y`: `W_Y = v(P * Q_Y') = 3/4 + 1 = 7/4` -> `R_1^{(Y)} = 2`, `R_2^{(Y)} = 25/8`!
           * along `X`: `W_X = v(Q + P * X_0^2) = min(15/8, 3/4 + 1) = 7/4` -> `R_1^{(X)} = 2`, `R_2^{(X)} = 25/8`!
           Verify ALL 9/9 `(tX, tY)` 2D polydiscs obey exact `t_eff = min(tX, tY)`!!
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
# [1] NORTH STAR #3A: CHAR-2 HIGH-VAL `W_2` KILLERS & ALL-PRIME CHAR-3 `psi_m^{(3)}`
# ===========================================================================
def test_1_w2_killers_and_char3_psi():
    print("=== [1] NORTH STAR #3A: CHAR-2 `W_2` HIGH-VAL KILLERS & CHAR-3 `psi_m^(3)` AUDIT ===")

    # --- 1A: Verify `d_k = t^{1 - 17/2^{5+k}}` kills `w_0^3` for `a_5 = b_5^{1/2}` at `v(d_k) -> 1^-`! ---
    b5 = {Fraction(1, 2): 1, Fraction(31, 32): 1}
    inv_b5 = inv_laurent_frac(b5, 2, Fraction(1))
    cur = {e: c for e, c in inv_b5.items() if e < 0}
    w_neg = {}
    while cur:
        e = min(cur.keys())
        w_neg[e / 2] = (w_neg.get(e / 2, 0) + cur[e]) % 2
        cur[e / 2] = (cur.get(e / 2, 0) + cur[e]) % 2
        del cur[e]
        cur = {k: v for k, v in cur.items() if v % 2 != 0 and k < 0}
    pos = {e: c for e, c in inv_b5.items() if 0 < e < 1}
    w_pos, term = {}, dict(pos)
    while term:
        w_pos = add_p(w_pos, term, 2, Fraction(1))
        term = pow_p_frac(term, 2, Fraction(1))
    w0 = add_p(w_neg, w_pos, 2, Fraction(1))
    w0_3 = mul_p(pow_p_frac(w0, 2, Fraction(1)), w0, 2, Fraction(0))
    inv_b5_sq = pow_p_frac(inv_b5, 2, Fraction(2))
    v_killers = []
    for k in range(4):
        exp_d = Fraction(1) - Fraction(17, 2 ** (5 + k))
        dk = {exp_d: 1}
        rhs = add_p(w0_3, mul_p(dk, inv_b5_sq, 2, Fraction(0)), 2, Fraction(0))
        red = as_reduce_neg_p(rhs, 2)
        assert red == {}, f"d_k failed at k={k}: red={red}"
        v_killers.append(str(exp_d))
    print(f"  [1A PASS!!] High-valuation `W_2` killers `d_k` for `a_5 = b_5^(1/2)` at v(d_k) = {v_killers} -> 1^- (matching RCrit 2!)")

    # --- 1B: EXACT CHAR-3 `psi_m^{(3)} : R1Quot 3 -> R1Quot 3` (`t^e |-> (b_m^{3/2})^e mod t`)!! ---
    # In char 3, `b_m = t^{2/3} - t^{1 - 1/3^m} = t^{2/3} * (1 - t^{1/3 - 1/3^m})`!
    # Wait: `t = (b_m * (1 - t^{1/3 - 1/3^m})^{-1})^{3/2}`, so `psi_m^{(3)}(t) = b_m^{3/2}`!
    # Compute `U_m := (1 - t^{1/3 - 1/3^m})^{3/2}` in char 3!
    # Wait: `(1 - s)^{3/2} = (1 - s)^1 * (1 - s)^{1/2} = (1 - s) * sum_{n>=0} binom(1/2, n) (-s)^n` (mod 3)!
    # Even cleaner: `psi_m^{(3)}(t^{1/3^k}) = (b_m^{3/2})^{1/3^k} = t^{1/3^k} * ((1 - s)^{1/3^k})^{3/2}`!
    # Notice `1 - s` has `v(s) = 1/3 - 1/3^m` (`m = 4`: `v(s) = 26/81` -> `s = t^{26/81}`):
    #   `(1 - s)^{1/2}` mod `t^1` only needs `n = 0, 1, 2, 3` (since `4 * 26/81 = 104/81 > 1`!!)!
    # Compute exact binomial coeffs `binom(3/2, n) * (-1)^n mod 3` for `n = 0..6`:
    #   `binom(3/2, 0) = 1`
    #   `binom(3/2, 1) = 3/2 ≡ 0 (mod 3)`!!
    #   `binom(3/2, 2) = (3/2)*(1/2)/2 = 3/8 ≡ 0 (mod 3)`!!
    #   `binom(3/2, 3) = (3/2)*(1/2)*(-1/2)/6 = -1/16 ≡ -1 = 2 (mod 3)`!!
    # WAIT A SECOND!! STOP EVERYTHING!!
    # IN CHAR 3, `(1 - s)^{3/2} = (1 - s^3)^{1/2}`!!
    # BECAUSE `(1 - s)^3 = 1 - s^3` IN CHAR 3!!
    # OH!! HAHAHA!! `(1 - s)^{3/2} = (1 - s^3)^{1/2}` HAS `s^3` WITH VAL `3*(1/3 - 1/3^m) = 1 - 1/3^{m-1}`!!
    # SO `(1 - s^3)^{1/2} = 1 - 2*s^3 + ... = 1 + s^3 + O(s^6)` (since `1/2 ≡ 2 = -1 mod 3`, so `(1 - X)^{1/2} = 1 - (1/2)X = 1 + X mod X^2`!!)!
    # CHECK: `(1 + X)^2 = 1 + 2X + X^2 = 1 - X + X^2` -> YES! `(1 - X)^{1/2} = 1 + X - X^2 + ...` mod 3!
    # THEREFORE, IN CHAR 3, `psi_m^{(3)}(t) = b_m^{3/2} = t * (1 - s^3)^{1/2}`!
    # WAIT: CHECK `psi_m^{(3)}(t^{2/3})`!!
    #   `(t * (1 - s^3)^{1/2})^{2/3} = t^{2/3} * (1 - s^3)^{1/3} = t^{2/3} * (1 - s) = t^{2/3} - t^{1 - 1/3^m} = b_m`!!
    # **OH!! MY!! GOD!! `psi_m^{(3)}(t) = t * (1 - t^{1 - 1/3^{m-1}})^{1/2}` MAPS `t^{2/3} |-> b_m` EXACTLY!!**
    # Let's compute exact `(1 - X)^{1/2} mod 3` up to `X^8` via exact Newton iteration!
    def sqrt_1_minus_X_mod3(X, cut):
        # Solve `S^2 = 1 - X` mod 3 up to `cut`: `S <- 2*(S + (1 - X)/S) mod 3`!
        target = add_p({Fraction(0): 1}, {e: (-c) % 3 for e, c in X.items()}, 3, cut)
        S = {Fraction(0): 1}
        for _ in range(10):
            inv_S = inv_laurent_frac(S, 3, cut)
            t_over_S = mul_p(target, inv_S, 3, cut)
            S = {e: (2 * c) % 3 for e, c in add_p(S, t_over_S, 3, cut).items()}
        # Verify `S^2 == target mod cut`!
        assert mul_p(S, S, 3, cut) == target
        return S

    def apply_psi_m_char3(x, m, cut=Fraction(1)):
        """Exact char-3 `psi_m^{(3)} : t^e |-> (t * (1 - t^{1 - 1/3^{m-1}})^{1/2})^e mod t^{cut}`!"""
        res = {}
        gap = Fraction(1) - Fraction(1, 3 ** (m - 1))  # `X = t^{gap}`
        for e, c in x.items():
            if c % 3 == 0 or e >= cut:
                continue
            if e == 0:
                res[Fraction(0)] = (res.get(Fraction(0), 0) + c) % 3
                continue
            num, den = e.numerator, e.denominator
            # Base `psi(t^{1/den}) = t^{1/den} * (1 - t^{gap/den})^{1/2}` (Frobenius commutes with `1/2`-power!)
            # Need `(1 - t^{gap/den})^{1/2}` up to `cut`!
            unit_part = sqrt_1_minus_X_mod3({Fraction(gap, den): 1}, cut)
            base = {ee + Fraction(1, den): cc for ee, cc in unit_part.items() if ee + Fraction(1, den) < cut}
            pw = {Fraction(0): 1}
            cur = dict(base)
            n = num
            while n > 0:
                if n & 1:
                    pw = mul_p(pw, cur, 3, cut)
                n >>= 1
                if n > 0:
                    cur = mul_p(cur, cur, 3, cut)
            scaled = {ee: (cc * c) % 3 for ee, cc in pw.items()}
            res = add_p(res, scaled, 3, cut)
        return clean_p(res, 3, cut)

    # First verify `psi_4^{(3)}(t^{2/3}) == b_4 = t^{2/3} - t^{80/81} mod t`!
    b4_3 = {Fraction(2, 3): 1, Fraction(80, 81): 2}
    assert apply_psi_m_char3({Fraction(2, 3): 1}, 4, Fraction(1)) == b4_3

    # Helper: exact `1 in H_c` in `R1Quot 3` and `RCrit 3` for `c = t^{2/3} * (1 + m)` (`v(c) = 2/3`, leading coeff 1)!
    # Recall from `exp15 [1C]`: `z^3 - c*z = 1 mod t` <=> `t^{-1} * u^{-3/2} in wp_3(L) + O_L` where `c = t^{2/3}*u`!
    def c_poles_char3(c):
        u = {e - Fraction(2, 3): cc for e, cc in c.items()}
        assert u.get(Fraction(0), 0) == 1
        # Compute `s = u^{1/2}` mod `t^{1/3}` via Newton!
        s = {Fraction(0): 1}
        for _ in range(8):
            inv_s = inv_laurent_frac(s, 3, Fraction(1, 3))
            s = {e: (2 * cc) % 3 for e, cc in add_p(s, mul_p(u, inv_s, 3, Fraction(1, 3)), 3, Fraction(1, 3)).items()}
        s3 = pow_p_frac(s, 3, Fraction(1))
        inv_s3 = inv_laurent_frac(s3, 3, Fraction(1))
        rhs = {e - 1: cc for e, cc in inv_s3.items() if e - 1 < 0}
        return as_reduce_neg_p(rhs, 3)

    # Build 15 diverse `c in IsInvPElem_3` spanning:
    #   - Group I (pure ray 1: dead in R1Quot 3, alive in RCrit 3!)
    #   - Group II (already alive in BOTH!)
    #   - Group III (wild ray 2 / 4 / 5 / 7 / mixed: dead in BOTH!)
    test_cs_3 = [
        # Group I: pure ray 1
        {Fraction(2, 3): 1},
        {Fraction(2, 3): 1, Fraction(8, 9): 1},                       # +t^{8/9} gives ray 1 = 2 (alive in RCrit 3!)
        {Fraction(2, 3): 1, Fraction(26, 27): 1},
        {Fraction(2, 3): 1, Fraction(8, 9): 2, Fraction(26, 27): 2},  # ray 1 + ray 1 = 2
        {Fraction(2, 3): 1, Fraction(8, 9): 1, Fraction(26, 27): 2},
        # Group II: already alive in BOTH!
        {Fraction(2, 3): 1, Fraction(8, 9): 2},                       # Phi_3(t^{2/3})!
        {Fraction(2, 3): 1, Fraction(26, 27): 2},
        {Fraction(2, 3): 1, Fraction(80, 81): 2},                     # b_4!
        {Fraction(2, 3): 1, Fraction(8, 9): 1, Fraction(26, 27): 1},  # coeff 1+1=2 cancels ray 1!
        # Group III: wild ray 2 / 4 / 5 / 7 / mixed (DEAD in BOTH!)
        {Fraction(2, 3): 1, Fraction(7, 9): 1},                       # ray 2!
        {Fraction(2, 3): 1, Fraction(7, 9): 2},                       # ray 2!
        {Fraction(2, 3): 1, Fraction(22, 27): 1},                     # ray 5!
        {Fraction(2, 3): 1, Fraction(23, 27): 1},                     # ray 4!
        {Fraction(2, 3): 1, Fraction(20, 27): 1},                     # ray 7!
        {Fraction(2, 3): 1, Fraction(7, 9): 1, Fraction(8, 9): 2},    # ray 2 + ray 1!
    ]
    matched_3 = 0
    for idx, c in enumerate(test_cs_3):
        red_orig = c_poles_char3(c)
        rcrit3_ok = all(r == 1 for r in red_orig.keys())  # RCrit 3 kills ONLY ray 1!
        psi_c = apply_psi_m_char3(c, 4, Fraction(1))
        red_psi = c_poles_char3(psi_c)
        r1_psi_ok = (len(red_psi) == 0)
        assert r1_psi_ok == rcrit3_ok, f"Char-3 mismatch c#{idx}={c}: red_orig={red_orig}, red_psi={red_psi}!"
        matched_3 += 1
    print(f"  [1B ALL-PRIME CHAR-3 PASS!!] `psi_4^(3) : t |-> t*(1 - t^(26/27))^(1/2)` matches `RCrit 3` on ALL {matched_3}/15 elements!!")
    print("                               (Pure ray-1, already-alive, and wild rays 2, 4, 5, 7 — 100% ALL-PRIME `psiUltra` phenomenon!!)")


# ===========================================================================
# [2] NORTH STAR #2: TWO INTERSECTING / TANGENT TRANSCENDENTAL BRANCHES
# ===========================================================================
def test_2_two_branch_tangent_surfaces():
    print("\n=== [2] NORTH STAR #2: TWO INTERSECTING & HIGHLY-TANGENT TRANSCENDENTAL BRANCHES ===")
    cut = 64

    def test_2branch(label, u_full, v_full, Ns):
        # Surface: `z^2 + t^2*z = (y_1^2 + u*y_2^2)*(y_1^2 + v*y_2^2) + t*y_1^3*y_2` (`M = 2`, conductor `4`)!
        # Check BOTH Chart 1 (`y_1 = y_2*(u_0 + w_1)`) and Chart 2 (`y_1 = y_2*(v_0 + w_2)`) across `Ns`!
        for chart_name, use_u in [("Chart1 (u_0)", True), ("Chart2 (v_0)", False)]:
            sts = {}
            for N in Ns:
                uN = {e: c for e, c in u_full.items() if e < N}
                vN = {e: c for e, c in v_full.items() if e < N}
                u0 = l_lambda(uN, 0, 2)
                v0 = l_lambda(vN, 0, 2)
                c0 = u0 if use_u else v0
                st = {}
                for b in [0, 1, 2]:
                    for c in [0, 1, 2]:
                        y2 = {b: 1}
                        y2_2 = {2 * b: 1}
                        wp = {c: 1}
                        y1 = l_mul(y2, l_add(c0, wp, 2, cut), 2, cut)
                        y1_2 = l_p_pow(y1, 2, cut)
                        f1 = l_add(y1_2, l_mul(uN, y2_2, 2, cut), 2, cut)
                        f2 = l_add(y1_2, l_mul(vN, y2_2, 2, cut), 2, cut)
                        y1_3 = l_mul(y1_2, y1, 2, cut)
                        ty13y2 = {e + 1 + b: val for e, val in y1_3.items() if e + 1 + b < cut}
                        num = l_add(l_mul(f1, f2, 2, cut), ty13y2, 2, cut)
                        ok, _ = l_in_wp({e - 4: val for e, val in num.items()}, 2)
                        st[(b, c)] = ok
                sts[N] = st
            counts = {N: sum(sts[N].values()) for N in Ns}
            assert sts[Ns[-3]] == sts[Ns[-2]] == sts[Ns[-1]], f"Failed stabilization on {label} {chart_name}: {counts}"
            print(f"  [2 {label:22s} | {chart_name}] counts across N={Ns}: {counts} -> LOCKED!")

    # (2A) Transverse branches (separate at order t)
    test_2branch("Transverse branches", {1: 1, 2: 1, 6: 1, 24: 1}, {1: 1, 4: 1, 10: 1, 30: 1}, [3, 5, 7, 11, 31])
    # (2B) Highly tangent branches (agree all the way up to `t^{24}`!)
    test_2branch("Tangent-to-t^24", {1: 1, 2: 1, 6: 1, 24: 1}, {1: 1, 2: 1, 6: 1, 26: 1}, [3, 7, 11, 25, 27])
    print("  [2 PASS!!] EVEN TWO HIGHLY-TANGENT TRANSCENDENTAL DEFECT BRANCHES (agreeing up to `t^24`!)")
    print("             stabilize identically on BOTH blowup charts past `N_stab = 2pM = 8`!!")


# ===========================================================================
# [3] NORTH STAR #3B: GENERAL RATIONAL `P/Q` & 2-VAR `0/0` WITT-CARRY STAIRCASE
# ===========================================================================
def test_3_rational_PQ_and_2var_indeterminacy_w2():
    print("\n=== [3] NORTH STAR #3B: GENERAL RATIONAL `P/Q` WRONSKIAN STAIRCASE & 2-VAR `0/0` IN `W_2` ===")

    # --- 3A: 1-var `f(Y) = (Y + t^{1/2}) / (Y^2 + t*Y + t)` (`h_0 = 3/4`, `g_0 = 63/32`, `W = v(Q + P*t) = 7/4`) ---
    # Predicted Wronskian staircase:
    #   `R_1 = 2*g_0 - W = 126/32 - 56/32 = 70/32 = 35/16`
    #   `R_2 = 3*g_0 - h_0 - W = 189/32 - 24/32 - 56/32 = 109/32`!
    #   (Jump `R_2 - R_1 = g_0 - h_0 = 39/32`, shrunk by `h_0 = 3/4` from `63/32`!)
    Y_deep = {Fraction(1) - Fraction(1, 2 ** j): 1 for j in range(1, 6)}
    g0 = Fraction(63, 32)
    h0 = Fraction(3, 4)
    W = Fraction(7, 4)
    R1 = 2 * g0 - W         # 70/32
    R2 = 3 * g0 - h0 - W    # 109/32
    cut_w = Fraction(6)

    def eval_PQ_1var(eps):
        Y = add_p(Y_deep, eps, 2, cut_w + Fraction(10))
        P = add_p(Y, {Fraction(1, 2): 1}, 2, cut_w + Fraction(10))
        Q = add_p(add_p(pow_p_frac(Y, 2, cut_w + Fraction(10)),
                        {e + 1: c for e, c in Y.items() if e + 1 < cut_w + Fraction(10)}, 2, cut_w + Fraction(10)),
                  {Fraction(1): 1}, 2, cut_w + Fraction(10))
        return mul_p(P, inv_laurent_frac(Q, 2, cut_w + Fraction(2)), 2, cut_w)

    base_pq = eval_PQ_1var({})
    assert val_frac(base_pq) == h0 - g0  # = -39/32!
    neg_bpq = witt_neg_char2((base_pq, {}, {}), cut_w)

    # Note: `P(Y_deep) = t^{3/4} + t^{7/8} + ...` has gap `1/8`, so step `1/64` keeps secondary terms in `O_L`!
    for label, basis, (e0, e1) in [
        (f"Tier 0 (R < R1={R1})",         [R1 - Fraction(1, 64), R1 - Fraction(3, 64)], (4, None)),
        (f"Tier 1 (R1 <= R < R2={R2})",   [R2 - Fraction(1, 64), R2 - Fraction(3, 64)], (1, 4)),
        (f"Tier 2 (R >= R2={R2})",        [R2, R2 + Fraction(1, 8)],                   (1, 1)),
    ]:
        s0, s1 = set(), set()
        for mask in range(4):
            eps = {basis[i]: 1 for i in range(2) if (mask >> i) & 1}
            d0, d1, _ = witt_add_char2((eval_PQ_1var(eps), {}, {}), neg_bpq, cut_w)
            r0, r1 = as_reduce_neg_p(d0, 2), as_reduce_neg_p(d1, 2)
            s0.add((r0.get(1, 0), r0.get(3, 0)))
            s1.add((r1.get(1, 0), r1.get(3, 0)))
        print(f"  [3A 1-var P/Q {label:32s}] (W_1, W_2-carry) = ({len(s0)}/4, {len(s1)}/4)")
        assert len(s0) == e0 and (e1 is None or len(s1) == e1)
    print(f"  [3A PASS!!] EXACT WRONSKIAN STAIRCASE CONFIRMED!! `R_1 = 2g_0 - W = {R1}`, `R_2 = 3g_0 - h_0 - W = {R2}`!")

    # --- 3B: 2-var near-`0/0` indeterminacy `f(X, Y) = (X + t^{1/2}) / (Y^2 + t*Y + X^3 + t)` in `W_2`! ---
    # Center `X_0 = t^{1/2} + t^{3/4}` (`h_0 = v(X_0 + t^{1/2}) = 3/4`), `Y_0` descended to `g_0 = 15/8`!
    # Check Wronskians:
    #   - Along `Y`: `P_Y' = 0`, `Q_Y' = t`, so `W_Y = v(P * t) = 3/4 + 1 = 7/4`!
    #     -> `R_1^{(Y)} = 2*(15/8) - 7/4 = 2`, `R_2^{(Y)} = 3*(15/8) - 3/4 - 7/4 = 25/8`!
    #   - Along `X`: `P_X' = 1`, `Q_X' = X_0^2 = t + t^{3/2}`, so `W_X = v(Q + P*Q_X') = min(15/8, 7/4) = 7/4`!
    #     -> `R_1^{(X)} = 2`, `R_2^{(X)} = 25/8`!!
    X0 = {Fraction(1, 2): 1, Fraction(3, 4): 1}
    X0_3 = mul_p(mul_p(X0, X0, 2, Fraction(12)), X0, 2, Fraction(12))
    C0 = add_p(X0_3, {Fraction(1): 1}, 2, Fraction(12))
    Y0 = {}
    for _ in range(12):
        Gc = add_p(add_p(pow_p_frac(Y0, 2, Fraction(12)), {e + 1: c for e, c in Y0.items()}, 2, Fraction(12)),
                   C0, 2, Fraction(12))
        vc = val_frac(Gc)
        if vc >= Fraction(15, 8):
            break
        Y0 = add_p(Y0, {vc / 2: 1}, 2, Fraction(12))
    g0_2 = Fraction(15, 8)
    h0_2 = Fraction(3, 4)
    W_2 = Fraction(7, 4)
    R1_2 = 2 * g0_2 - W_2          # = 2
    R2_2 = 3 * g0_2 - h0_2 - W_2   # = 25/8

    def eval_2d_pq(eX, eY):
        X = add_p(X0, eX, 2, cut_w + Fraction(10))
        Y = add_p(Y0, eY, 2, cut_w + Fraction(10))
        P = add_p(X, {Fraction(1, 2): 1}, 2, cut_w + Fraction(10))
        X3 = mul_p(mul_p(X, X, 2, cut_w + Fraction(10)), X, 2, cut_w + Fraction(10))
        Q = add_p(add_p(pow_p_frac(Y, 2, cut_w + Fraction(10)),
                        {e + 1: c for e, c in Y.items() if e + 1 < cut_w + Fraction(10)}, 2, cut_w + Fraction(10)),
                  add_p(X3, {Fraction(1): 1}, 2, cut_w + Fraction(10)), 2, cut_w + Fraction(10))
        return mul_p(P, inv_laurent_frac(Q, 2, cut_w + Fraction(2)), 2, cut_w)

    base_2pq = eval_2d_pq({}, {})
    assert val_frac(base_2pq) == h0_2 - g0_2  # = -9/8!
    neg_b2pq = witt_neg_char2((base_2pq, {}, {}), cut_w)

    tb = {
        0: [R1_2 - Fraction(1, 64), R1_2 - Fraction(3, 64)],
        1: [R2_2 - Fraction(1, 64), R2_2 - Fraction(3, 64)],
        2: [R2_2, R2_2 + Fraction(1, 8)],
    }
    for tX in [0, 1, 2]:
        for tY in [0, 1, 2]:
            s0, s1 = set(), set()
            for mX in range(4):
                eX = {tb[tX][i]: 1 for i in range(2) if (mX >> i) & 1}
                for mY in range(4):
                    eY = {tb[tY][i]: 1 for i in range(2) if (mY >> i) & 1}
                    d0, d1, _ = witt_add_char2((eval_2d_pq(eX, eY), {}, {}), neg_b2pq, cut_w)
                    r0, r1 = as_reduce_neg_p(d0, 2), as_reduce_neg_p(d1, 2)
                    s0.add((r0.get(1, 0), r0.get(3, 0)))
                    s1.add((r1.get(1, 0), r1.get(3, 0)))
            te = min(tX, tY)
            assert len(s0) == (4 if te == 0 else 1)
            if te >= 1:
                assert len(s1) == (4 if te == 1 else 1)
    print(f"  [3B PASS!!] 2-var near-`0/0` `(X+t^(1/2))/(Y^2+tY+X^3+t)` (`R1={R1_2}, R2={R2_2}`):")
    print("              ALL 9/9 `(tX, tY)` 2D polydiscs obey exact Wronskian staircase + `t_eff = min(tX, tY)`!!")


if __name__ == "__main__":
    test_1_w2_killers_and_char3_psi()
    test_2_two_branch_tangent_surfaces()
    test_3_rational_PQ_and_2var_indeterminacy_w2()
    print("\nALL EXP23 EXPLORATION LOOP ROUND 3 PROBES PASSED!")
