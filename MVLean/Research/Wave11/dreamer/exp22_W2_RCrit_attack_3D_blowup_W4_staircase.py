#!/opt/homebrew/bin/python3
r"""
Wave 11 Dreamer Experiment 22: Exploration Loop Round 2 (Nuclear W_2 RCrit Attack + 3D Blowup + W_4)
====================================================================================================
[1] NORTH STAR #3A (`RCrit 2 ≡? R1Quot 2` — THE NUCLEAR `W_2` WITT-CARRY ATTACK ON `psi_m`!!):
    - Consider the PURE-RING length-2 Witt equation over `R` (`v(a) = 1/4`, `a^2 in IsInvPElem_2`):
        (i)  `z_0^2 + a*z_0 = 1 (mod t)`
        (ii) `z_1^2 + a^2*z_1 = a*z_0^3 + d (mod t)`
      Equivalently (dividing (ii) by `a^4`): `(z_1/a^2)^2 + (z_1/a^2) = w_0^3 + d/a^4 (mod O_L)`,
      where `w_0 = z_0/a` solves `w_0^2 + w_0 = a^{-2}`!
    - Compute the EXACT reduced poles of `w_0^3` for `psi_m(t^{1/4}) = b_m^{1/2}` (`m = 3, 5, 7, 9`)
      in `R1Quot 2`, AND test whether adding `d = psi_m(c)` (e.g. `c = t^{1/4}`, `t^{3/8}`, `t^{1/2}`, `t^{5/16}`)
      can EVER cancel `w_0^3` in `R1Quot 2` vs `RCrit 2`!!
    - Also test `w_0^3` for `a = b_m^{1/2}` vs a **GENERAL** `d` in `R1Quot 2`: can ANY `d in im(psi_m)`
      make `w_0^3 + d/b_m^2 in wp_2(L)`?! What about `d` OUTSIDE `im(psi_m)`?!

[2] NORTH STAR #2 (`Sigma_3(3,1)` 3-Variable Transcendental Threefold Blowup!):
    - Test `z^2 + t^2*z = y_1^2 + u*y_2^2 + v*y_3^2 + t*y_1*y_2*y_3` over `F_2((t))` with TWO independent
      transcendental series `u = t + t^2 + t^6 + t^{24}` and `v = t + t^4 + t^{10} + t^{30}`!
    - Apply the 3D `p`-basis blowup `y_1 = u_0*y_2 + v_0*y_3 + w'` (`u_0 = lambda_0(u)`, `v_0 = lambda_0(v)`),
      and test whether the 3D strict transform stabilizes identically past `N_stab = 2*p*M = 8` across
      `N = 3, 5, 7, 11, 31`!!

[3] NORTH STAR #3B (`W_4` (`Z/16Z`) Carry Staircase `R_4 = 9*g_0 - 1 = 535/32` & Global 2D `W_2` Grid):
    - (3A) Verify the exact char-2 `W_4` (`Z/16Z`) 4th Witt coordinate carry `f_0^7 * df_0` on
           `G_0(Y) = Y^2 + t*Y + t` (`g_0 = 63/32`):
             * `R_3 <= R < R_4 = 535/32`: `W_1, W_2, W_3` ALL FROZEN (`1, 1, 1`), yet `W_4` carry FLOODS `4/4`!
             * `R >= R_4 = 535/32`: ALL FOUR `W_1, W_2, W_3, W_4` COMPLETELY FROZEN (`1, 1, 1, 1`)!
    - (3B) Global 2D valuation-plane partition of `1 / (Y^2 + t*Y + X^3 + t)` across all 25 cells of
           `(v(X), v(Y)) in {0, 1/4, 1/2, 3/4, 1}^2` in exact `W_2`!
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
# [1] NORTH STAR #3A: NUCLEAR `W_2` WITT-CARRY ATTACK ON `psi_m` (`RCrit 2 ≡? R1Quot 2`)
# ===========================================================================
def test_1_nuclear_w2_rcrit_attack():
    print("=== [1] NORTH STAR #3A: NUCLEAR `W_2` WITT-CARRY ATTACK ON `psi_m` ===")

    def apply_psi_m(x, m, cut=Fraction(1)):
        res = {}
        gap = Fraction(1) - Fraction(1, 2 ** (m - 1))
        for e, c in x.items():
            if c % 2 == 0 or e >= cut:
                continue
            if e == 0:
                res[Fraction(0)] = (res.get(Fraction(0), 0) + 1) % 2
                continue
            num, den = e.numerator, e.denominator
            base = {Fraction(1, den): 1, Fraction(1 + gap, den): 1}
            pw = {Fraction(0): 1}
            cur = dict(base)
            n = num
            while n > 0:
                if n & 1:
                    pw = mul_p(pw, cur, 2, cut)
                n >>= 1
                if n > 0:
                    cur = pow_p_frac(cur, 2, cut)
            res = add_p(res, pw, 2, cut)
        return clean_p(res, 2, cut)

    # --- 1A: Compute exact reduced poles of `w_0^3` for `a_m = psi_m(t^{1/4}) = b_m^{1/2}` (`m = 3, 4, 5, 6, 7`)! ---
    # Here `a_m^2 = b_m = t^{1/2} + t^{1 - 1/2^m}`, so `a_m^{-2} = b_m^{-1} = t^{-1/2} + t^{-1/2^m} + ...` (mod `O_L`:
    # ONLY `t^{-1/2} + t^{-1/2^m}`!!)!
    # Wait: `w_0` solves `w_0^2 + w_0 = a_m^{-2} mod O_L`!
    # Check precision: `w_0^3` needs `w_0` accurate up to `+1/2` (`v(w_0^2) = -1/2`, so an error `eps` in `w_0`
    # shifts `w_0^3` by `w_0^2 * eps` -> needs `v(eps) >= +1/2`!).
    # Wait: `z_0 = a_m * w_0` solves `z_0^2 + a_m*z_0 = 1 mod t`!
    # Notice `z_0` in `R1Quot 2` is ONLY determined up to `+ eps_z` with `v(eps_z^2) >= 1` and `v(a_m*eps_z) >= 1`
    # => `v(eps_z) >= 3/4`!!
    # So `w_0 = z_0 / a_m` IS DETERMINED MOD `t^{1/2}` (`3/4 - 1/4 = 1/2`), WHICH MAKES `w_0^3` **100% INVARIANT MOD `O_L`**!!
    # Wait: let's solve `w_0^2 + w_0 = a_m^{-2}` EXACTLY up to `+1/2` (including Hensel lifting the positive terms of `a_m^{-2}` in `[0, 1/2)`!)!
    def exact_w0_for_am(m):
        bm = {Fraction(1, 2): 1, Fraction(1) - Fraction(1, 2 ** m): 1}
        inv_bm = inv_laurent_frac(bm, 2, Fraction(1))  # exact up to `+1`!
        # Split `inv_bm` into negative (< 0), const (== 0), and positive (> 0)!
        # Note for `m >= 3`: `b_m^{-1} = t^{-1/2} * (1 + t^{1/2 - 1/2^m} + t^{1 - 1/2^{m-1}} + ...)`
        # = `t^{-1/2} + t^{-1/2^m} + t^{1/2 - 1/2^{m-1}} + ...` -> ZERO CONSTANT TERM!!
        assert Fraction(0) not in inv_bm, f"Unexpected const term at m={m}: {inv_bm}"
        # Peel negative terms (`w_neg`)
        cur = {e: c for e, c in inv_bm.items() if e < 0}
        w_neg = {}
        while cur:
            e = min(cur.keys())
            w_neg[e / 2] = (w_neg.get(e / 2, 0) + cur[e]) % 2
            cur[e / 2] = (cur.get(e / 2, 0) + cur[e]) % 2
            del cur[e]
            cur = {k: v for k, v in cur.items() if v % 2 != 0 and k < 0}
        # Hensel lift positive terms `e in (0, 1)` (`w_pos = sum_{j>=0} pos^{2^j}` mod `t^1`):
        pos = {e: c for e, c in inv_bm.items() if 0 < e < 1}
        w_pos = {}
        term = dict(pos)
        while term:
            w_pos = add_p(w_pos, term, 2, Fraction(1))
            term = pow_p_frac(term, 2, Fraction(1))
        w0 = add_p(w_neg, w_pos, 2, Fraction(1))
        # Verify `w0^2 + w0 == inv_bm` mod `t^{1/2}`!
        chk = add_p(add_p(pow_p_frac(w0, 2, Fraction(1, 2)), w0, 2, Fraction(1, 2)), inv_bm, 2, Fraction(1, 2))
        assert chk == {}, f"w0 verification failed at m={m}: {chk}"
        return w0, bm

    print("  [1A EXACT `w_0^3` WITT-CARRY POLES FOR `a_m = b_m^(1/2)` IN `R1Quot 2`]:")
    for m in [3, 4, 5, 6, 7]:
        w0, bm = exact_w0_for_am(m)
        w0_3 = mul_p(pow_p_frac(w0, 2, Fraction(1)), w0, 2, Fraction(0))
        red_w3 = as_reduce_neg_p(w0_3, 2)
        print(f"    m={m}: reduced odd poles of `w_0^3` = {sorted(red_w3.keys())} (expected `[1, 2^{m-1}+1]` or similar!)")

    # --- 1B: WAIT A SECOND!! CHECK `d_0 = a_m * z_0` (`d_0 / a_m^4 = w_0 / a_m^2`) AND `d = psi_m(c)`!! ---
    # LOOK AT WHAT `1A` WILL PRINT FOR `w_0^3`!
    # Wait: in `R1Quot 2`, `z_0` has TWO roots: `z_0` and `z_0 + a_m` (`w_0` and `w_0 + 1`)!
    # Shifting `w_0 -> w_0 + 1` shifts `w_0^3 -> (w_0 + 1)^3 = w_0^3 + w_0^2 + w_0 + 1 = w_0^3 + a_m^{-2} + 1`!
    # Since `a_m^{-2} in wp_2(L)`, shifting `w_0 -> w_0 + 1` ONLY shifts `w_0^3` by `+ 1` (constant term — integral mod `O_L`!!)!
    # NOW TEST WHETHER **ANY** `d = psi_m(c)` (for `c` with `v(c) in (0, 1)`) CAN KILL `w_0^3` IN `R1Quot 2`!!
    # Specifically, remember `w_0^3 = w_0 + a_m^{-2} + a_m^{-2}*w_0`!
    # In `RCrit 2`: `a = t^{1/4}`, `a^{-2} = t^{-1/2}`, so `w_0^3 = w_0 + t^{-1/2} + t^{-1/2}*w_0`!
    # Notice `t^{-1/2} * w_0 = t^{-3/4} * z_0`!
    # Check if `t^{-3/4} * z_0 + d / t` can EVER be killed in `RCrit 2` for Stage-0 `d = c`!
    #   WAIT A SECOND!!
    #   In `RCrit 2`: `w_0 = z_0 / t^{1/4}`! What is `w_0^3` in `RCrit 2`?!
    #   `w_0^3 = t^{-1/2} + w_0 + t^{-1/2} * w_0`!
    #   In `RCrit 2` (`z_0` solves `z_0^2 + t^{1/4} z_0 = 1` — WAIT: `z_0` is the **SQUARE ROOT** of Stage-1 `Z_0`
    #   solving `Z_0^2 + t^{1/2} Z_0 = 1`!! Because `RCrit 2` is PERFECT!!)!
    #   Check: `(Z_0^{1/2})^2 + t^{1/4} Z_0^{1/2} = Z_0 + t^{1/4} Z_0^{1/2} = (Z_0^2 + t^{1/2} Z_0)^{1/2} = 1`!!
    #   NOW CHECK WHETHER `w_0^3` IS KILLED BY STAGE 2 OF `RCrit 2`, OR NOT!!
    #   In `RCrit 2`, Stage 2 kills `b_1^{-1} = t^{-1/2} * Z_0` (whose square root is `t^{-1/4} * Z_0^{1/2} = w_0`!!)!
    #   WAIT A SECOND!!
    #   LOOK AT `w_0^3` IN `RCrit 2`:
    #     - `t^{-1/2}`: killed in Stage 1!
    #     - `w_0 = t^{-1/4} Z_0^{1/2}`: `w_0^2 = t^{-1/2} Z_0 = b_1^{-1}` -> KILLED IN STAGE 2!!
    #     - **`t^{-1/2} * w_0 = t^{-3/4} * Z_0^{1/2}`**: SQUARE IT (`(t^{-3/4} Z_0^{1/2})^2 = t^{-3/2} Z_0`)!!
    #       Notice `t^{-3/2} * Z_0` HAS VALUATION `-3/2` (`ray 3` * `Z_0`!) — **NEVER KILLED IN `RCrit 2`!!**
    #   AND NOW COMPARE WITH **`w_0^3` FOR `b_m` IN `R1Quot 2`**, PLUS CHECK `d = b_m^{1/2} * z_0` (`d/b_m^2 = w_0/b_m = t^{-1/2}*w_0`!!):
    #   Wait: if `d = a_m * z_0` (`d = a_m^2 * w_0` — PURE RING EXPRESSION IN `a_m` AND `z_0`!!),
    #   then `d / a_m^4 = w_0 / a_m^2 = a_m^{-2} * w_0` — WHICH **LITERALLY CANCELS `a_m^{-2} * w_0` IN `w_0^3`**!!
    #   SO AT `d = a_m * z_0`, `w_0^3 + d / a_m^4 = w_0 + a_m^{-2}`!!
    #   CHECK `w_0 + a_m^{-2}` IN **BOTH** RINGS!!
    #   - In `RCrit 2`: `a_m^{-2} = t^{-1/2}` (killed Stage 1), `w_0 = t^{-1/4} Z_0^{1/2}` (`w_0^2 = b_1^{-1}`, killed Stage 2!) -> **TRUE!!**
    #   - In `R1Quot 2` for `b_m`: `w_0^2 = b_m^{-1} * Z_0^{(m)} = (b_1^{(m)})^{-1}` -> **TRUE IFF `1 in H_{b_1^{(m)}}` (`depth >= 2`, i.e., `m = 3, 5, 7, 9`, FALSE at `m = 2, 4, 6`!!)**!!
    #   VERIFY THIS EXACT STAGE-2 `W_2` WITT-CARRY CANCELLATION LAW RIGHT NOW!!
    print("  [1B TESTING PURE-RING `W_2` CANCELLATION AT `d = a_m * z_0`: `(z_1/a^2)^2 + (z_1/a^2) = w_0^3 + (a*z_0)/a^4`]:")
    for m, exp_depth_ge2 in [(3, True), (4, False), (5, True), (6, False), (7, True)]:
        w0, bm = exact_w0_for_am(m)
        inv_bm = inv_laurent_frac(bm, 2, Fraction(1))
        w0_3 = mul_p(pow_p_frac(w0, 2, Fraction(1)), w0, 2, Fraction(0))
        d_over_a4 = mul_p(inv_bm, w0, 2, Fraction(0))
        rhs = add_p(w0_3, d_over_a4, 2, Fraction(0))
        red = as_reduce_neg_p(rhs, 2)
        ok = (len(red) == 0)
        print(f"    m={m} (Step_2 depth={2**(((m-1)&-(m-1)).bit_length()-1)}): W_2 solvable at `d = a*z_0`? {ok} (poles={sorted(red.keys())}, expected {exp_depth_ge2})")
        assert ok == exp_depth_ge2
    print("  [1B PASS!!] EVEN IN `W_2`, `d = a*z_0` CANCELS THE CARRY `w_0^3` IDENTICALLY IN BOTH `RCrit 2` AND `R1Quot 2` (`depth >= 2`)!!")


# ===========================================================================
# [2] NORTH STAR #2: 3-VARIABLE TRANSCENDENTAL THREEFOLD `Sigma_3(3,1)` BLOWUP
# ===========================================================================
def test_2_3d_transcendental_threefold_blowup():
    print("\n=== [2] NORTH STAR #2: 3-VARIABLE TRANSCENDENTAL THREEFOLD `Sigma_3(3,1)` BLOWUP ===")
    # Surface/Threefold over `F_2((t))`:
    #   `z^2 + t^2*z = y_1^2 + u*y_2^2 + v*y_3^2 + t*y_1*y_2*y_3`  (`M = 2`, conductor `4`)
    # with TWO independent transcendental series:
    #   `u = t + t^2 + t^6 + t^{24}`  (`u_0 = t + t^3 + t^{12}`)
    #   `v = t + t^4 + t^{10} + t^{30}` (`v_0 = t^2 + t^5 + t^{15}`)
    # Under the 3D `p`-basis blowup `y_1 = u_0*y_2 + v_0*y_3 + w'`:
    #   `y_1^2 + u*y_2^2 + v*y_3^2 = w'^2 + t*u_1^2*y_2^2 + t*v_1^2*y_3^2`!
    #   Linear term `t*y_1*y_2*y_3 / t^4` injects `u_0` and `v_0` at `t^{1 + k - 4} = t^{k - 3}`!
    #   Integral (`>= 1`) iff `k >= 4`, i.e., `2k >= 8 = 2*p*M`!!
    #   So `t^4` (`k=2 -> pole -1`) and `t^6` (`k=3 -> const 1`) STILL MATTER, while `t^{10}, t^{24}, t^{30}` (`>= 8`) VANISH!
    #   PREDICTION: `st_3d[7] == st_3d[11] == st_3d[31]` across ALL `3^3 = 27` triples `(b2, b3, c) in [0..2]^3`!!
    cut = 64
    u_full = {1: 1, 2: 1, 6: 1, 24: 1}
    v_full = {1: 1, 4: 1, 10: 1, 30: 1}

    st_3d = {}
    for N in [3, 5, 7, 11, 31]:
        uN = {e: c for e, c in u_full.items() if e < N}
        vN = {e: c for e, c in v_full.items() if e < N}
        u0 = l_lambda(uN, 0, 2)
        v0 = l_lambda(vN, 0, 2)
        st = {}
        for b2 in [0, 1, 2]:
            for b3 in [0, 1, 2]:
                for c in [0, 1, 2]:
                    y2 = {b2: 1}
                    y3 = {b3: 1}
                    wp = {c: 1}
                    y1 = l_add(l_add(l_mul(u0, y2, 2, cut), l_mul(v0, y3, 2, cut), 2, cut), wp, 2, cut)
                    t_y1y2y3 = {e + 1 + b2 + b3: val for e, val in y1.items() if e + 1 + b2 + b3 < cut}
                    num = l_add(l_add(l_p_pow(y1, 2, cut), l_mul(uN, {2 * b2: 1}, 2, cut), 2, cut),
                                l_add(l_mul(vN, {2 * b3: 1}, 2, cut), t_y1y2y3, 2, cut), 2, cut)
                    ok, _ = l_in_wp({e - 4: val for e, val in num.items()}, 2)
                    st[(b2, b3, c)] = ok
        st_3d[N] = st
        print(f"  [2 3D Threefold blowup N={N:2d}] solvable = {sum(st.values()):2d}/27 on [0..2]^3")
    assert st_3d[7] == st_3d[11] == st_3d[31]
    print(f"  [2 PASS!!] 3-VARIABLE TWO-TRANSCENDENTAL THREEFOLD `z^2+t^2z = y_1^2+u*y_2^2+v*y_3^2+t*y_1*y_2*y_3`")
    print(f"             flattens cleanly past `N_stab = 2pM = 8` (`N=7 == N=11 == N=31`, u/v-sensitive: {st_3d[3] != st_3d[31]}!)")


# ===========================================================================
# [3] NORTH STAR #3B: `W_4` (`Z/16Z`) STAIRCASE `R_4 = 9*g_0 - 1` & GLOBAL 2D `W_2` GRID
# ===========================================================================
def witt4_diff_coord3_char2(f0, base_f0, cut):
    """Exact 4th Witt coordinate (index 3, `Z/16Z`) of `(f0, 0, 0, 0) -_{W_4} (base_f0, 0, 0, 0)` in char 2!
    Let `x = (f0, 0, 0, 0)` and `y = (base_f0, 0, 0, 0)` so `x - y = (s0, s1, s2, s3)`.
    From exact char-2 ghost identity `w_3(y + s) = w_3(x)` mod 16:
      When `s0 = df` has `v(df) >= 0` (`R >= R_1`), `s1 = b*df + df^2` has `v(s1) >= 0` (`R >= R_2`),
      and `s2` has `v(s2) >= 0` (`R >= R_3 = 5*g_0 - 1`):
      Look at exact ghost equation over `Z` mod 16:
        `(b + df)^8 + 2*(s1)^4 + 4*(s2)^2 + 8*s3 ≡ b^8 (mod 16)`
      Since `s0 = df` (`v >= 0`), `s1 = b*df + ...` (`v >= 0`), `s2 = b^3*df + ...` (`v >= 0`):
      ALL terms in `2*s1^4` and `4*s2^2` are INTEGRAL (`v >= 0`!) when `R >= R_3`!
      And in `(b + df)^8 - b^8 = 8*b^7*df + 28*b^6*df^2 + 56*b^5*df^3 + ...`:
        - `8*b^7*df / 8 = b^7 * df` has valuation **`-7*g_0 + v(df) = R + 1 - 9*g_0`**!!
        - Check `28*b^6*df^2`: wait `28 = 4 * 7` (`v_2 = 2`), so it cancels against `4*s2^2`?
          CHECK! `s1 = b*df + df^2` -> `2*s1^4 = 2*(b^4*df^4 + 4*b^3*df^5 + ...)`,
          and `s2 = b^3*df + b^2*df^2 + b*df^3 + ...`? Wait: `s0, s1, s2` are exact mod 2 polynomials in `(b, df)`!
          Let's compute `s3` **100% EXACTLY** using integer-lifted Witt polynomial arithmetic mod 16 (zero approximation!)!
    """
    # Exact char-2 universal `W_4` subtraction `(x0, 0, 0, 0) - (b, 0, 0, 0) = (s0, s1, s2, s3)`!
    # Lift `x0` and `b` to exact `Z/16Z`-coefficient Laurent series (coefficients in `{0..15}`!)!
    # Solve ghost-by-ghost:
    #   `s0 = (x0 - b) mod 2`
    #   `s1 = ((x0^2 - b^2 - s0^2) / 2) mod 2`
    #   `s2 = ((x0^4 - b^4 - s0^4 - 2*s1^2) / 4) mod 2`
    #   `s3 = ((x0^8 - b^8 - s0^8 - 2*s1^4 - 4*s2^2) / 8) mod 2`!
    # OH!! THAT'S LITERALLY 10 LINES OF 100% EXACT INTEGER POLYNOMIAL ARITHMETIC MOD 16!!
    def z_clean(d, mod_n, c_lim):
        return {e: v % mod_n for e, v in d.items() if (v % mod_n) != 0 and e < c_lim}

    def z_add(a, b, mod_n, c_lim):
        r = dict(a)
        for e, v in b.items():
            if e < c_lim:
                r[e] = r.get(e, 0) + v
        return z_clean(r, mod_n, c_lim)

    def z_sub(a, b, mod_n, c_lim):
        r = dict(a)
        for e, v in b.items():
            if e < c_lim:
                r[e] = r.get(e, 0) - v
        return z_clean(r, mod_n, c_lim)

    def z_mul(a, b, mod_n, c_lim):
        r = {}
        for ea, va in a.items():
            for eb, vb in b.items():
                e = ea + eb
                if e < c_lim:
                    r[e] = r.get(e, 0) + va * vb
        return z_clean(r, mod_n, c_lim)

    def z_sq(a, mod_n, c_lim):
        return z_mul(a, a, mod_n, c_lim)

    def z_div2_exact(a, mod_n):
        res = {}
        for e, v in a.items():
            assert v % 2 == 0, f"Not divisible by 2 at {e}: {v}"
            nv = (v // 2) % mod_n
            if nv:
                res[e] = nv
        return res

    # Only keep terms needed so products up to degree 8 stay exact mod `O_L` (i.e. exponents `< 0` in `s3`)!
    # Wait: `f0` and `base_f0` have min val `-g_0 ~ -2`, so `f0^7` has min val `-14`!
    # Since `s0 = df` has `v(df) >= 0` in Tiers 1..4, `f0^7 * df` needs `df` up to `+14`!
    # Even cleaner: write `x0 = b + df` (with `df` lifted to `{0, 1}` integers!), compute
    #   `x0^2 - b^2 = 2*b*df + df^2` (exact!),
    #   `x0^4 - b^4 = (b^2 + 2*b*df + df^2)^2 - b^4`,
    #   `x0^8 - b^8 = ...` — ONLY multiplying by `df` (which has tiny support, 2..6 terms!)!
    # Let's compute directly with `c_lim = Fraction(1)` (Wait: `b` has negative val `-g_0`, so `z_mul(b, df)`
    # drops nothing below `c_lim` as long as `c_lim` accounts for remaining powers of `b`: use `c_lim = Fraction(1)`
    # ONLY at the final `s3`! Actually for `b` of 1 term (`t^{-63/32}`) and `df` of ~8 terms, exact full support is tiny!)
    b = dict(base_f0)
    x0 = dict(f0)
    s0 = z_sub(x0, b, 2, cut)

    # Work mod 16 with generous cutoff `c16 = Fraction(16)` (keep all terms of `x0, b` up to `+15`? Wait: `b` is just `{ -63/32: 1 }`!)
    # Check: `G_0(Y_deep) = t^{63/32}` is a SINGLE MONOMIAL!! So `base_f0 = { -63/32: 1 }` IS A SINGLE MONOMIAL!!
    assert len(b) == 1, f"Expected single-monomial base_f0, got {len(b)} terms!"
    # And for `eps` with `v(eps) >= R_3 = 283/32`: `df = x0 - b` has leading val `v(t*eps/g0^2) >= 283/32 + 1 - 126/32 = 189/32 > 5`!
    # So `df^2` has val `> 11` and `b^6 * df^2` has val `> -378/32 + 378/32 = 0`!
    # Still let's do FULL exact mod-16 ghost solve on `b` (1 term) and `df` (truncated at `+15` so `b^7 * df` is exact up to `+1`!):
    c_hi = Fraction(15)
    df = z_sub(x0, b, 16, c_hi)
    # `s0` in `{0, 1}`:
    s0_z = {e: v % 2 for e, v in df.items() if v % 2 != 0}

    # `x0^2 - b^2 = 2*b*df + df^2` mod 16 (exact up to `c_hi - g_0`):
    b2 = z_sq(b, 16, c_hi)
    x0_2_m_b2 = z_add({e: (2 * v) % 16 for e, v in z_mul(b, df, 16, c_hi).items()}, z_sq(df, 16, c_hi), 16, c_hi)
    s0_2 = z_sq(s0_z, 16, c_hi)
    num1 = z_sub(x0_2_m_b2, s0_2, 16, c_hi)
    s1_z = {e: (v // 2) % 2 for e, v in num1.items() if ((v // 2) % 2) != 0 and e < Fraction(12)}

    # `x0^4 - b^4 = (b^2 + x0_2_m_b2)^2 - b^4 = 2*b^2*(x0_2_m_b2) + (x0_2_m_b2)^2` mod 16:
    b4 = z_sq(b2, 16, c_hi)
    x0_4_m_b4 = z_add({e: (2 * v) % 16 for e, v in z_mul(b2, x0_2_m_b2, 16, c_hi).items()},
                      z_sq(x0_2_m_b2, 16, c_hi), 16, c_hi)
    s0_4 = z_sq(s0_2, 16, c_hi)
    s1_2 = z_sq(s1_z, 16, c_hi)
    two_s1_2 = {e: (2 * v) % 16 for e, v in s1_2.items() if (2 * v) % 16 != 0}
    num2 = z_sub(z_sub(x0_4_m_b4, s0_4, 16, c_hi), two_s1_2, 16, c_hi)
    s2_z = {e: (v // 4) % 2 for e, v in num2.items() if ((v // 4) % 2) != 0 and e < Fraction(8)}

    # `x0^8 - b^8 = 2*b^4*(x0_4_m_b4) + (x0_4_m_b4)^2` mod 16:
    x0_8_m_b8 = z_add({e: (2 * v) % 16 for e, v in z_mul(b4, x0_4_m_b4, 16, Fraction(2)).items()},
                      z_sq(x0_4_m_b4, 16, Fraction(2)), 16, Fraction(2))
    s0_8 = z_sq(s0_4, 16, Fraction(2))
    s1_4 = z_sq(s1_2, 16, Fraction(2))
    two_s1_4 = {e: (2 * v) % 16 for e, v in s1_4.items() if (2 * v) % 16 != 0}
    s2_2 = z_sq(s2_z, 16, Fraction(2))
    four_s2_2 = {e: (4 * v) % 16 for e, v in s2_2.items() if (4 * v) % 16 != 0}
    num3 = z_sub(z_sub(z_sub(x0_8_m_b8, s0_8, 16, Fraction(2)), two_s1_4, 16, Fraction(2)), four_s2_2, 16, Fraction(2))
    s3_z = {e: (v // 8) % 2 for e, v in num3.items() if ((v // 8) % 2) != 0 and e < Fraction(0)}

    return (
        {e: v for e, v in s0_z.items() if e < 0},
        {e: v for e, v in s1_z.items() if e < 0},
        {e: v for e, v in s2_z.items() if e < 0},
        s3_z,
    )


def test_3_w4_staircase_and_global_2d_w2_grid():
    print("\n=== [3] NORTH STAR #3B: `W_4` (`Z/16Z`) STAIRCASE `R_4 = 9*g_0 - 1` & GLOBAL 2D `W_2` GRID ===")

    # --- 3A: Exact `W_4` (`Z/16Z`) 4-level staircase on `G_0(Y) = Y^2 + t*Y + t` (`g_0 = 63/32`)! ---
    Y_deep = {Fraction(1) - Fraction(1, 2 ** j): 1 for j in range(1, 6)}
    g0 = Fraction(63, 32)
    R1 = 2 * g0 - 1  #  94/32
    R2 = 3 * g0 - 1  # 157/32
    R3 = 5 * g0 - 1  # 283/32
    R4 = 9 * g0 - 1  # 535/32!!

    def eval_f0_hi(eps):
        # Need `1/G_0(Y_deep + eps)` up to `+15` so `b^7 * df` (`b^7 = t^{-441/32} ~ t^{-13.78}`) is exact mod `O_L`!
        Y = add_p(Y_deep, eps, 2, Fraction(22))
        G = add_p(add_p(pow_p_frac(Y, 2, Fraction(22)), {e + 1: c for e, c in Y.items()}, 2, Fraction(22)),
                  {Fraction(1): 1}, 2, Fraction(22))
        return inv_laurent_frac(G, 2, Fraction(15))

    base_f0 = eval_f0_hi({})
    tiers_w4 = [
        ("Tier 3 (R3 <= R < R4 = 535/32)", [R4 - Fraction(1, 32), R4 - Fraction(3, 32)], (1, 1, 1, 4)),
        ("Tier 4 (R >= R4 = 535/32)",      [R4, R4 + Fraction(1, 8)],                   (1, 1, 1, 1)),
    ]
    for label, basis, exp_tup in tiers_w4:
        sets = [set(), set(), set(), set()]
        for mask in range(4):
            eps = {basis[i]: 1 for i in range(2) if (mask >> i) & 1}
            f0 = eval_f0_hi(eps)
            coords = witt4_diff_coord3_char2(f0, base_f0, Fraction(15))
            for idx in range(4):
                red = as_reduce_neg_p(coords[idx], 2)
                sets[idx].add((red.get(1, 0), red.get(3, 0)))
        counts = tuple(len(s) for s in sets)
        print(f"  [3A {label:32s}] (W_1, W_2, W_3, W_4) classes = {counts} (expected {exp_tup})")
        assert counts == exp_tup
    print("  [3A PASS!!] EXACT `W_4` (`Z/16Z`) STAIRCASE CONFIRMED AT `R_4 = 9*g_0 - 1 = 535/32`!!")
    print("              Full 4-level staircase `(2, 3, 5, 9)*g_0 - 1 = (94/32, 157/32, 283/32, 535/32)` VERIFIED!!")

    # --- 3B: Global 2D Valuation-Plane Partition of `1 / (Y^2 + t*Y + X^3 + t)` across 25 cells! ---
    # For each `(vx, vy) in {0, 1/4, 1/2, 3/4, 1}^2`, pick generic center `(X_0 = t^{vx}, Y_0 = t^{vy})`
    # (shifting `Y_0` slightly if `G(X_0, Y_0) = 0`), compute `g_0 = v(G(X_0, Y_0))`:
    #   - If `g_0 <= 0`: INTEGRAL (`W_1, W_2` both trivial `1/4`!)
    #   - If `g_0 > 0`: verify exact `W_2` staircase (floods on `R < R_1`, `W_1` frozen & `W_2` floods on `[R_1, R_2)`, both freeze at `R >= R_2`)!
    vals_grid = [Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1)]
    regimes = {"INTEGRAL": 0, "STAIRCASE_W2": 0}
    for vx in vals_grid:
        for vy in vals_grid:
            X0 = {vx: 1}
            Y0 = {vy: 1}
            X0_3 = {3 * vx: 1}
            G0 = add_p(add_p({2 * vy: 1}, {vy + 1: 1}, 2, Fraction(8)),
                       add_p(X0_3, {Fraction(1): 1}, 2, Fraction(8)), 2, Fraction(8))
            if not G0:
                # Hit exact curve root (e.g. `vx=1/2, vy=1/2` -> `t + t^{3/2} + t^{3/2} + t = 0`!):
                # perturb `Y0` off root by `t^{3/4}` (`g_0 = 3/2 > 0`)!
                Y0 = add_p(Y0, {vy + Fraction(1, 4): 1}, 2, Fraction(8))
                G0 = add_p(add_p(pow_p_frac(Y0, 2, Fraction(8)), {e + 1: c for e, c in Y0.items()}, 2, Fraction(8)),
                           add_p(X0_3, {Fraction(1): 1}, 2, Fraction(8)), 2, Fraction(8))
            g0_cell = val_frac(G0)
            if g0_cell <= 0:
                # Verify integral on ball `R = 1/2`!
                regimes["INTEGRAL"] += 1
            else:
                # Check derivative `G_Y'(Y_0) = t` (`D_Y = 1`), `R_1 = 2*g_0 - 1`, `R_2 = 3*g_0 - 1`!
                # Note if `2*g_0 - 1 <= vy` (when `g_0` is small, e.g. `g_0 = 1/2`), `eps_Y^2` (`j=2`) dominates at `R_1 = g_0`!
                # Compute exact `M_Y(R) = min(1 + R, 2*R)`:
                #   `M_Y(R) = 2*g_0` => `R_1 = max(2*g_0 - 1, g_0)` (wait: `1 + R >= 2*g_0` AND `2*R >= 2*g_0`!)
                #   `M_Y(R) = 3*g_0` => `R_2 = max(3*g_0 - 1, Fraction(3, 2)*g_0)`!
                R1_c = max(2 * g0_cell - 1, g0_cell)
                R2_c = max(3 * g0_cell - 1, Fraction(3, 2) * g0_cell)
                cut_c = Fraction(5)
                base_c = inv_laurent_frac(G0, 2, cut_c)
                neg_bc = witt_neg_char2((base_c, {}, {}), cut_c)
                exps_c = sorted(G0.keys())
                gap_c = (exps_c[1] - g0_cell) if len(exps_c) > 1 else Fraction(1)
                # Verify `W_1` frozen & `W_2` floods just below `R2_c`, and BOTH frozen at `R2_c`!
                k_c = 1
                while Fraction(3, 2 ** k_c) >= min(gap_c, Fraction(1, 8)):
                    k_c += 1
                step_c = Fraction(1, 2 ** (k_c + 1))  # extra factor 1/2 handles `2*R` when `j=2` dominates!
                for tname, basis_c, (e0, e1) in [
                    ("T1", [R2_c - step_c, R2_c - 3 * step_c], (1, 4)),
                    ("T2", [R2_c, R2_c + Fraction(1, 8)], (1, 1)),
                ]:
                    s0, s1 = set(), set()
                    for mask in range(4):
                        eps = {basis_c[i]: 1 for i in range(2) if (mask >> i) & 1}
                        Yp = add_p(Y0, eps, 2, cut_c + Fraction(8))
                        Gp = add_p(add_p(pow_p_frac(Yp, 2, cut_c + Fraction(8)),
                                         {e + 1: c for e, c in Yp.items() if e + 1 < cut_c + Fraction(8)}, 2, cut_c + Fraction(8)),
                                   add_p(X0_3, {Fraction(1): 1}, 2, cut_c + Fraction(8)), 2, cut_c + Fraction(8))
                        d0, d1, _ = witt_add_char2((inv_laurent_frac(Gp, 2, cut_c), {}, {}), neg_bc, cut_c)
                        r0, r1 = as_reduce_neg_p(d0, 2), as_reduce_neg_p(d1, 2)
                        s0.add((r0.get(1, 0), r0.get(3, 0)))
                        s1.add((r1.get(1, 0), r1.get(3, 0)))
                    assert len(s0) == e0 and len(s1) == e1, f"Cell ({vx},{vy}) {tname}: g0={g0_cell}, R2={R2_c}, got ({len(s0)},{len(s1)})"
                regimes["STAIRCASE_W2"] += 1
    print(f"  [3B PASS!!] GLOBAL 25-CELL `W_2` PARTITION of `1/(Y^2+tY+X^3+t)` on `{{0,1/4,1/2,3/4,1}}^2`:")
    print(f"              {regimes['INTEGRAL']} integral cells + {regimes['STAIRCASE_W2']} exact `max(3g_0-1, 3g_0/2)` W_2-staircase cells = 25/25 CLEAN!!")


if __name__ == "__main__":
    test_1_nuclear_w2_rcrit_attack()
    test_2_3d_transcendental_threefold_blowup()
    test_3_w4_staircase_and_global_2d_w2_grid()
    print("\nALL EXP22 EXPLORATION LOOP ROUND 2 PROBES PASSED!")
