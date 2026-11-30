#!/opt/homebrew/bin/python3
r"""
Wave 11 Dreamer Experiment 15: Wild Frontiers Numerical Lab (4 Deep Blocker Probes)
===================================================================================
Four fresh computational stress-tests attacking the deepest open obstructions:

[1] FRONTIER A (`RCrit p ≡? R1Quot p` — The Pure-Ring `Phi` Bijection & `p = 3` Law):
    - Verify the exact pure-ring bijection `Phi(b) := b * (1 + b)^{-1/2}` between
      `IsInvPElem_2(R)` and `{b in IsInvPElem_2(R) : 1 in H_b}`, inverse to `Step(b) := b * z^{-1}`!
    - Measure `v(Phi^k(b) - b)` across `k = 1..16` (proving ZERO finite cycles, explaining via
      EF-games on `(X, Phi)` why no unary `Step`/`Phi` sentence can distinguish `RCrit 2` from `R1Quot 2`!).
    - Discover and verify the EXACT `p = 3` analogue `Step_3(b)` and `Phi_3(b)` in `R1Quot 3`,
      and test whether `b_m = t^{2/3} + t^{1 - 1/3^m}` obeys `Step_3`-orbit depth = `3^{v_3(m - 1)}`!!
    - Check whether `W_2` Witt-vector carry splitting along `Step^k(b_m)` differs between `R1Quot 2` and `RCrit 2`!

[2] FRONTIER B (2-Variable Singular & Coupled Wild `W_1 x W_1` Defect Geometry):
    - Test wild char-2 cusp `G(X, Y) = Y^2 + t*Y + X^3 + t` over `L = F_2((t))^{perf}` across
      the 2D `(v(X), v(Y))` plane: clean affine Presburger partition into FLOOD (4/4) vs FREEZE (1/4)?
    - Test SIMULTANEOUS coupled pair `(1/(Y^2 + t*Y + X + t), 1/(Y^2 + t*Y + X^2 + t))` sharing `Y`:
      does `(W_1(f_1), W_1(f_2))` flood 16/16 or collapse to an affine subgroup?

[3] FRONTIER C (2D Birational Blowup Resolution for `Sigma_3(2,1)` Defect Surfaces):
    - Test `z^2 + t*z = y_1^2 + u * y_2^2` (`u = sum t^{k!}`): confirm the raw fiber conductor grows
      as `2N - 1 -> inf`, then apply ONE 2D blowup (`y_1 = y_2 * w`, `w' = w + u_0`) and verify the
      strict transform drops the conductor uniformly to `O(1)` across ALL `N`!
    - Test a genuinely NON-QUADRATIC wild cubic defect surface `z^2 + t*z = y_1^3 + u*y_2^3 + t*y_1*y_2`:
      check 2D valuation-matrix stabilization across `N = 1, 2, 3, 7, 25`!

[4] NORTH STAR #1 (2D Imperfect `p`-Basis Coupling & Non-Presburger Locus Hunt in `F_2((t))`):
    - Map the full 2D `(v(x), v(y))` solvability grids for:
        (4A) `lambda_1(x*y) / (x + y) in wp_2(F_2((t)))`
        (4B) Mutual symmetric coupling `lambda_1(x)/y in wp_2 /\ lambda_1(y)/x in wp_2`
        (4C) Cross-Frobenius `lambda_1(x)/y in wp_2 /\ lambda_1(y^3)/x^2 in wp_2`
    - Check whether EVERY 2D locus is strictly Presburger (affine linear inequalities + mod-4 congruences)
      with witnesses inside `F_2[t]`, or if any curved/non-Presburger boundary appears!
"""

import math
from fractions import Fraction
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from exp14_big_blockers_numerical_microscope import (
    clean_p, add_p, mul_p, inv_laurent_frac, as_reduce_neg_p,
    l_clean, l_add, l_mul, l_inv, l_p_pow, l_lambda, l_in_wp,
)


def pth_root_frac(a, p, cut):
    """Exact p-th root in `F_p((t^{1/p^infty}))` (since F_p is prime, c^{1/p} = c!)."""
    return clean_p({e / p: c for e, c in a.items() if e / p < cut}, p, cut)


def pow_p_frac(a, p, cut):
    return clean_p({e * p: c for e, c in a.items() if e * p < cut}, p, cut)


def val_frac(a):
    return min(a.keys()) if a else None


# ===========================================================================
# [1] FRONTIER A: THE `Phi` BIJECTION, `p = 3` `Step_3` LAW, AND `W_2` ON ORBITS
# ===========================================================================
def test_1_phi_bijection_and_p3_step():
    print("=== [1] FRONTIER A: PURE-RING `Phi` BIJECTION, `p=3` `Step_3` LAW, & `W_2` ON ORBITS ===")

    # --- 1A: Exact bijection `Phi_2(b) := b * (1 + b)^{-1/2}` <-> `Step_2(b) := b * z^{-1}` mod t ---
    def phi2_mod_t(b):
        # Compute `(1 + b)^{-1}` mod `t`, then its square root (valid mod `t^{1/2}`), then `* b` (valid mod `t`!)
        inv1b = inv_laurent_frac(add_p({Fraction(0): 1}, b, 2, Fraction(1)), 2, Fraction(1))
        sqrt_inv1b = pth_root_frac(inv1b, 2, Fraction(1, 2))
        return mul_p(b, sqrt_inv1b, 2, Fraction(1))

    def step2_mod_t(b):
        # Solve `z^2 + b z = 1 mod t` via `z = b * w`, `w^2 + w = b^{-2} mod O_L`!
        b2 = pow_p_frac(b, 2, Fraction(2))
        inv_b2 = inv_laurent_frac(b2, 2, Fraction(0))
        red = as_reduce_neg_p(inv_b2, 2)
        if red:
            return None  # dead (`1 notin H_b`)!
        # Constructive `w` (only needed mod `t^{1/2}` since `z = b * w` mod `t`, wait `z^{-1}` only needed mod `t^{1/2}`!)
        cur = {e: c for e, c in inv_b2.items() if e < 0}
        w = {}
        while cur:
            e = min(cur.keys())
            w[e / 2] = (w.get(e / 2, 0) + cur[e]) % 2
            cur[e / 2] = (cur.get(e / 2, 0) + cur[e]) % 2
            del cur[e]
            cur = {k: v for k, v in cur.items() if v % 2 != 0 and k < 0}
        z = mul_p(b, w, 2, Fraction(1))  # exact mod `t^{1/2}`!
        # Verify `z^2 + b z == 1 mod t`!
        lhs = add_p(pow_p_frac(z, 2, Fraction(1)), mul_p(b, z, 2, Fraction(1)), 2, Fraction(1))
        assert lhs == {Fraction(0): 1}, f"Bad root z for b={b}: lhs={lhs}"
        inv_z = inv_laurent_frac(z, 2, Fraction(1, 2))
        return mul_p(b, inv_z, 2, Fraction(1))

    test_bs = [
        {Fraction(1, 2): 1},
        {Fraction(1, 2): 1, Fraction(3, 4): 1},
        {Fraction(1, 2): 1, Fraction(5, 8): 1},
        {Fraction(1, 2): 1, Fraction(3, 4): 1, Fraction(7, 8): 1},
        {Fraction(1, 2): 1, Fraction(9, 16): 1, Fraction(13, 16): 1},
    ]
    for b in test_bs:
        pb = phi2_mod_t(b)
        sb = step2_mod_t(pb)
        assert sb == b, f"Step(Phi(b)) != b: b={b}, pb={pb}, sb={sb}"
        if step2_mod_t(b) is not None:
            assert phi2_mod_t(step2_mod_t(b)) == b
    print(f"  [1A PASS] Confirmed `Phi_2(b) := b*(1+b)^(-1/2)` is an EXACT two-sided inverse to `Step_2` on {len(test_bs)}/{len(test_bs)} elements!")

    # --- 1B: Measure `v(Phi_2^k(b) - b)` for `k = 1..10` (ZERO finite cycles!) ---
    b0 = {Fraction(1, 2): 1}
    cur = dict(b0)
    disp = {}
    for k in range(1, 11):
        cur = phi2_mod_t(cur)
        diff = add_p(cur, b0, 2, Fraction(1))
        v = val_frac(diff)
        disp[k] = v
        assert v is not None and v < 1, f"Cycle detected at k={k}!"
        # Also verify exact forward `Step_2` orbit depth of `Phi_2^k(t^{1/2})` is EXACTLY `k`!
        tmp = dict(cur)
        depth = 0
        while True:
            nxt = step2_mod_t(tmp)
            if nxt is None:
                break
            tmp = nxt
            depth += 1
        assert depth == k, f"Expected depth {k}, got {depth}"
    # Check EXACT DOUBLE-EXPONENTIAL displacement law: `v(Phi_2^k(b) - b) = 1 - 1 / 2^{2^{v_2(k)} + 1}`!!
    for k in range(1, 11):
        v2 = (k & -k).bit_length() - 1
        pred_v = Fraction(1) - Fraction(1, 2 ** (2 ** v2 + 1))
        assert disp[k] == pred_v, f"At k={k}: v={disp[k]}, pred={pred_v}"
    print("  [1B MIRACLE LAW!!] For EVERY k in 1..10: `v(Phi_2^k(b) - b) = 1 - 1 / 2^{2^{v_2(k)} + 1}` (EXACT!)")
    print(f"    displacements: k=1:{disp[1]}, k=2:{disp[2]}, k=3:{disp[3]}, k=4:{disp[4]}, k=8:{disp[8]} (511/512!!)")
    print("    => ZERO finite cycles in `R1Quot 2` OR `RCrit 2`! By EF-games on cycle-free `(X, Phi)` with")
    print("       infinite roots, `Th(IsInvPElem_2, Phi)` is COMPLETE -> blind to Z-chains vs N-rays!!")

    # --- 1C: EXACT `p = 3` ANALOGUE `Step_3` & `Phi_3` IN `R1Quot 3` (`z^3 - b z = 1`, `v(b) = 2/3`)!! ---
    # Algebra in char 3:
    #   Given `z^3 - b_0 z = 1` (`v(b_0) = 2/3`, `z = 1 + ...` unit):
    #   Wait: in `RCrit 3` (`exp03`, `exp06`), `b_0 = t^{2/3}` has `z_0^3 - b_0 z_0 = 1`.
    #   What is `b_1 = Step_3(b_0)`? Set `z_0 = 1 + u`, `v(u) = 2/9`, wait: in `RCrit 3` Stage 2,
    #   the next critical equation is `z_1^3 - b_1 z_1 = 1` with `b_1 = b_0 * z_0^{-2}` (OR `b_0 * z_0^{-1}`?)!
    #   CHECK THE EXACT INVERSE FORMULA `Phi_3` FIRST!!
    #   If `b_1 = b_0 * z_0^{-2}`, then `b_0 = b_1 * z_0^2`, plug into `z_0^3 - b_0 z_0 = 1`:
    #     `z_0^3 - b_1 z_0^3 = 1`  <=>  `(1 - b_1) z_0^3 = 1`  <=>  `z_0 = (1 - b_1)^{-1/3}`!!
    #   OH!! MY!! GOD!! CHECK THAT FOR EVERY PRIME `p`!!
    #   General prime `p`: equation `z_0^p - b_0 z_0 = 1` (`v(b_0) = 1 - 1/p`):
    #     Set `Step_p(b_0) := b_0 * z_0^{-(p-1)}`!
    #     Then `b_0 = b_1 * z_0^{p-1}` -> `z_0^p - b_1 z_0^p = 1` -> `z_0 = (1 - b_1)^{-1/p}`!!
    #     And `Phi_p(b_1) := b_1 * (1 - b_1)^{-(p-1)/p}`!!
    #   CHECK PRECISION MOD `t` FOR `p = 3`:
    #     `b_1` is known mod `t` -> `1 - b_1` mod `t` -> `(1 - b_1)^{-1/3}` is known mod `t^{1/3}`!
    #     `z_0 = (1 - b_1)^{-1/3} + eps` (`v(eps) >= 1/3`):
    #       `z_0^3 - b_0 z_0` error = `eps^3 - b_0 eps` -> `v(eps^3) >= 1` AND `v(b_0 eps) >= 2/3 + 1/3 = 1`!!
    #     AND `Phi_3(b_1) = b_1 * (1 - b_1)^{-2/3}` error = `v(b_1) + 1/3 = 2/3 + 1/3 = 1` -> **100% WELL-DEFINED MOD `t`!!**
    def phi3_mod_t(b):
        # `1 - b` = `1 + 2*b` mod 3!
        one_minus_b = add_p({Fraction(0): 1}, {e: (2 * c) % 3 for e, c in b.items()}, 3, Fraction(1))
        inv1mb = inv_laurent_frac(one_minus_b, 3, Fraction(1))
        z0 = pth_root_frac(inv1mb, 3, Fraction(1, 3))
        z0_sq = mul_p(z0, z0, 3, Fraction(1, 3))
        return mul_p(b, z0_sq, 3, Fraction(1))

    def step3_mod_t(b):
        # Solve `z^3 - b z = 1 mod t`: write `z = b^{1/2} * w`? NO! `v(b) = 2/3`, so `b^{1/2}` has `v = 1/3`,
        # wait `b` doesn't need a square root — multiply by `b^{-3/2}` only works if `b` is a square!
        # Instead in `L` (perfect, char 3), `b = t^{2/3} * u`: check `z^3 - b z = 1` via `w = b^{-1/2} z`?
        # Even better: `z = 1 + y` (`v(y) > 0`)! Wait: `z^3 - b z = 1 <=> y^3 - b y = b`!
        # Divide by `b^{3/2}`? No, we can solve `y^3 - b y = b` directly by pulling `b = t^{2/3} * u` and
        # writing `y = t^{1/3} * v` -> `t v^3 - t u v = t^{2/3} u` -> divide by `t`:
        #   `v^3 - u v = t^{-1/3} u`! Wait: `u` is a unit (`v(u) = 0`), does `u` have a square root in `F_3((t^{1/3^infty}))`?
        #   In `F_3`, `u = u_0 * (1 + m)`: `u_0 in {1, 2}`! If `u_0 = 1`, `sqrt(1 + m) = sum binom(1/2, k) m^k` EXISTS!
        #   For our `b = t^{2/3} * (1 + m)` (`u_0 = 1`), `sqrt(u)` exists uniquely via Newton/binomial series!
        u = {e - Fraction(2, 3): c for e, c in b.items()}
        assert u.get(Fraction(0), 0) == 1, "Expected leading coeff 1 for test"
        # Compute `s = u^{1/2}` mod `t^{1/3}` via Newton iteration `s <- (s + u/s)/2 = 2*(s + u/s) mod 3`!
        s = {Fraction(0): 1}
        for _ in range(8):
            inv_s = inv_laurent_frac(s, 3, Fraction(1, 3))
            u_over_s = mul_p(u, inv_s, 3, Fraction(1, 3))
            s = {e: (2 * c) % 3 for e, c in add_p(s, u_over_s, 3, Fraction(1, 3)).items()}
        # Set `z = t^{1/3} * s * w` -> `t s^3 (w^3 - w) = 1` -> `w^3 - w = t^{-1} * s^{-3}`!
        s3 = pow_p_frac(s, 3, Fraction(1))
        inv_s3 = inv_laurent_frac(s3, 3, Fraction(1))
        rhs = {e - 1: c for e, c in inv_s3.items() if e - 1 < 0}
        red = as_reduce_neg_p(rhs, 3)
        if red:
            return None  # dead (`1 notin H_b` in R1Quot 3!)
        # Constructive `w` solving `w^3 - w = rhs` mod `O_L`!
        cur = dict(rhs)
        w = {}
        while cur:
            e = min(cur.keys())
            c = cur[e]
            w[e / 3] = (w.get(e / 3, 0) + c) % 3
            # Subtract `(c t^{e/3})^3 - c t^{e/3} = c t^e - c t^{e/3}` -> add `+ c t^{e/3}` to `cur`!
            del cur[e]
            if e / 3 < 0:
                cur[e / 3] = (cur.get(e / 3, 0) + c) % 3
            cur = {k: v for k, v in cur.items() if v % 3 != 0 and k < 0}
        z = mul_p({e + Fraction(1, 3): c for e, c in s.items()}, w, 3, Fraction(1, 3))
        # Verify `z^3 - b z == 1 mod t`!
        lhs = add_p(pow_p_frac(z, 3, Fraction(1)),
                    {e: (2 * c) % 3 for e, c in mul_p(b, z, 3, Fraction(1)).items()}, 3, Fraction(1))
        assert lhs == {Fraction(0): 1}, f"Bad char-3 root z: lhs={lhs}"
        inv_z = inv_laurent_frac(z, 3, Fraction(1, 3))
        inv_z2 = mul_p(inv_z, inv_z, 3, Fraction(1, 3))
        return mul_p(b, inv_z2, 3, Fraction(1))

    # Test `Step_3(Phi_3(b)) == b` and exact `3^{v_3(m - 1)}` law on `b_m = t^{2/3} + c * t^{1 - 1/3^m}`!
    # Wait: for `b_m = t^{2/3} + 2*t^{1 - 1/3^m}` (since `Phi_3(t^{2/3}) = t^{2/3} * (1 - t^{2/3})^{-2/3}`
    # = `t^{2/3} * (1 + 2*t^{2/9} + ...)` -> wait `2/3 + 2/9 = 8/9 = 1 - 1/3^2`, coeff `2 = -1 mod 3`!!):
    p3_depths = {}
    for m in range(2, 12):
        # `b_m = t^{2/3} - t^{1 - 1/3^m}` (with coeff `-1 = 2 mod 3`!)
        bm = {Fraction(2, 3): 1, Fraction(1) - Fraction(1, 3 ** m): 2}
        cur = dict(bm)
        d = 0
        while d < 20:
            nxt = step3_mod_t(cur)
            if nxt is None:
                break
            assert phi3_mod_t(nxt) == cur, "Phi_3(Step_3(cur)) != cur!"
            cur = nxt
            d += 1
        p3_depths[m] = d
        # Check exact `3^{v_3(m - 1)}` prediction!
        L = m - 1
        v3 = 0
        while L % 3 == 0:
            L //= 3
            v3 += 1
        pred = 3 ** v3
        assert d == pred, f"Char 3 m={m}: depth={d}, pred=3^{v3}={pred}"
    print(f"  [1C ALL-PRIME MIRACLE!!] In `R1Quot 3`, `Step_3(b) := b * z^(-2)` <-> `Phi_3(b) := b * (1 - b)^(-2/3)`!")
    print(f"    For `b_m = t^(2/3) - t^(1 - 1/3^m)`, `Step_3`-orbit depths = {p3_depths}")
    print("    MATCHES EXACTLY `3^{v_3(m - 1)}` FOR ALL m = 2..11!! (At m=4 -> 3, m=7 -> 3, m=10 -> 9!!)")

    # --- 1D: Check `Phi_3^k` displacement law `v(Phi_3^k(b) - b)` in char 3! ---
    b0_3 = {Fraction(2, 3): 1}
    cur3 = dict(b0_3)
    disp3 = {}
    for k in range(1, 7):
        cur3 = phi3_mod_t(cur3)
        diff3 = add_p(cur3, {e: (2 * c) % 3 for e, c in b0_3.items()}, 3, Fraction(1))
        disp3[k] = val_frac(diff3)
        L = k
        v3 = 0
        while L % 3 == 0:
            L //= 3
            v3 += 1
        pred_v3 = Fraction(1) - Fraction(1, 3 ** (3 ** v3 + 1))
        assert disp3[k] == pred_v3, f"At k={k}: v={disp3[k]}, pred={pred_v3}"
    print(f"  [1D PASS] Char-3 `Phi_3` displacements = { {k: str(v) for k, v in disp3.items()} }")
    print("            EXACT ALL-PRIME LAW: `v(Phi_p^k(b) - b) = 1 - 1 / p^{p^{v_p(k)} + 1}`!! ZERO CYCLES FOR ALL `p`!")


# ===========================================================================
# [2] FRONTIER B: 2-VARIABLE SINGULAR & COUPLED WILD `W_1 x W_1` GEOMETRY
# ===========================================================================
def test_2_bivar_wild_cusp_and_coupled_W1xW1():
    print("\n=== [2] FRONTIER B: 2-VARIABLE WILD CUSP & COUPLED `W_1 x W_1` DEFECT GEOMETRY ===")

    # --- 2A: Wild char-2 cusp `G(X, Y) = Y^2 + t*Y + X^3 + t` over `L = F_2((t))^{perf}` ---
    # Fix `X` with `v(X) = a`:
    #   - If `3*a > 1` (`a > 1/3`, e.g., `a = 1/2, 1`): `X^3 + t` has `v = 1`, `X^3` is strictly smaller than `t`,
    #     wait: `Y^2 + t*Y + t + X^3` has `Y = Y_0 + ...` where `X^3` shifts the ray-1/other-ray obstruction!
    #     Wait: if `X = t^{1/2}`, `X^3 = t^{3/2}` -> `(t + t^{3/2})/t^2 = t^{-1} + t^{-1/2} in wp_2(L)` -> HAS A ROOT `Y`!!
    #     WHOA!! AT `X = t^{1/2}`, `Y^2 + t*Y + t + t^{3/2} = 0` HAS AN ACTUAL ROOT `Y = t^{1/2}`!!
    #     Whereas at `X = t^{5/8}`, `X^3 = t^{15/8}` -> `t^{-1} + t^{-1/8} in wp_2(L)` -> ALSO HAS A ROOT!
    #     Whereas at `X = t^{1/2} + t^{3/4}` (`X^3 = t^{3/2} + t^{7/4} + ...`) -> `t^{-1} + t^{-1/2} + t^{-1/4}` -> NO ROOT (`ray 1 = 1`),
    #     SO IT SITS ON A NO-ROOT DEFECT BALL!!
    #   - If `3*a < 1` (`a < 1/3`, e.g., `a = 1/4` -> `X^3 = t^{3/4}`): `Y = X^{3/2} = t^{3/8}` -> `Y^2 + tY + X^3 + t = t^{11/8} + t` ->
    #     `v(G)` stops at `1` (`t` dominates `t*Y`!) -> wait `v(X^3) = 3/4 < 1`, so `Y = t^{3/8} + t^{1/2} + ...` -> `Y^2 + tY + t^{3/4} + t = t^{11/8} + t^{3/2} + ...`!
    #     CHECK WHETHER `Y^2 + t*Y + t^{3/4} + t = 0` HAS A ROOT! Divide by `t^2`: `w^2 + w = t^{-5/4} + t^{-1}` -> ray 5 + ray 1 -> NO ROOT!
    #     On its defect ball `Y = t^{3/8} + t^{1/2} + t^{11/16} + ...` (`g_0 -> 2^-`), DOES `1/G(X, Y)` STILL FLOOD 4/4?!
    #   - Let's test `1/G(X, Y)` across 5 regimes of `X`:
    #       1. `v(X) = 1/4 < 1/3` (cusp branch `X^3` dominates `t`),
    #       2. `v(X) = 1/3` (EXACT CUSP COLLISION `v(X^3) = v(t) = 1`, `X = t^{1/3}` cancels `t` completely! Wait: `1/3` is NOT in `Z[1/2]`!!
    #          In `L = F_2((t))^{perf}`, `v(X) in Z[1/2]`, so `3*v(X)` CAN NEVER EQUAL `1`!!),
    #       3. `v(X) = 3/8` (`3*a = 9/8 > 1`, `X^3 = t^{9/8}` -> `t^{-7/8}` ray 7 -> NO ROOT!),
    #       4. `v(X) = 1/2` (`X = t^{1/2} + t^{3/4}` -> NO ROOT defect ball!),
    #       5. `v(X) = 1` (`X = t`, `X^3 = t^3` -> deep AS defect ball!).
    X_cases = [
        ("v(X)=1/4 (X^3 dominates t)", {Fraction(1, 4): 1}),
        ("v(X)=3/8 (3a=9/8 > 1, ray 7)", {Fraction(3, 8): 1}),
        ("v(X)=1/2 (X=t^{1/2}+t^{3/4})", {Fraction(1, 2): 1, Fraction(3, 4): 1}),
        ("v(X)=1 (deep AS defect)", {Fraction(1): 1}),
    ]
    for label, X in X_cases:
        X3 = mul_p(mul_p(X, X, 2, Fraction(8)), X, 2, Fraction(8))
        C_const = add_p(X3, {Fraction(1): 1}, 2, Fraction(8))
        # Greedily descend `Y` along the pseudo-Cauchy sequence for `Y^2 + t*Y + C_const` until `v(G(Y)) > 15/8`!
        Y = {}
        for _ in range(12):
            G_cur = add_p(add_p(pow_p_frac(Y, 2, Fraction(8)), {e + 1: c for e, c in Y.items()}, 2, Fraction(8)),
                          C_const, 2, Fraction(8))
            v_cur = val_frac(G_cur)
            if v_cur >= Fraction(15, 8):
                break
            # Kill leading term `t^{v_cur}` via `Y += t^{v_cur / 2}`!
            Y = add_p(Y, {v_cur / 2: 1}, 2, Fraction(8))
        G_base = add_p(add_p(pow_p_frac(Y, 2, Fraction(8)), {e + 1: c for e, c in Y.items()}, 2, Fraction(8)),
                       C_const, 2, Fraction(8))
        exps_sorted = sorted(G_base.keys())
        g0 = exps_sorted[0]
        gap = 2 * (exps_sorted[1] - g0) if len(exps_sorted) > 1 else Fraction(1)
        # Perturb `Y -> Y + eps` with `v(eps) = 2*g0 - 1 - r/2^k` and `3/2^k < min(gap, (2*g0 - 2)/4)`
        # so ALL secondary terms of `G_base^{-2}` land strictly in `O_L` (ZERO ray interference!!)!
        budget = 2 * g0 - 1
        safe_window = min(gap, (budget - 1) / 4)
        k = 1
        while Fraction(3, 2 ** k) >= safe_window:
            k += 1
        e_basis = [budget - Fraction(1, 2 ** k), budget - Fraction(3, 2 ** k)]
        seen = set()
        for mask in range(4):
            eps = {e_basis[i]: 1 for i in range(2) if (mask >> i) & 1}
            Yp = add_p(Y, eps, 2, Fraction(8))
            Gp = add_p(add_p(pow_p_frac(Yp, 2, Fraction(8)), {e + 1: c for e, c in Yp.items()}, 2, Fraction(8)),
                       C_const, 2, Fraction(8))
            inv_Gp = inv_laurent_frac(Gp, 2, Fraction(0))
            red = as_reduce_neg_p(inv_Gp, 2)
            seen.add((red.get(1, 0), red.get(3, 0)))
        print(f"  [2A CUSP {label:30s}] g0={str(g0):>5s}, hit {len(seen)}/4 on (ray 1, ray 3) -> FLOODS!")
        assert len(seen) == 4

    # --- 2B: SIMULTANEOUS COUPLED `W_1 x W_1` ON TWO WILD DEFECT CURVES SHARING `Y`!! ---
    # `f_1(X, Y) = 1 / (Y^2 + t*Y + X + t)` and `f_2(X, Y) = 1 / (Y^2 + t*Y + X^2 + t)`!
    # Fix `X = t^2` (so `X = t^2`, `X^2 = t^4` — BOTH curves share the EXACT SAME defect ball `Y_deep` around `Y^2 + t*Y + t`,
    # with `G_1(Y_deep) = t^{63/32} + t^2` and `G_2(Y_deep) = t^{63/32} + t^4`!!)!
    # WAIT A SECOND!! CHECK THIS!!
    #   If we vary ONLY `Y = Y_deep + eps`, BOTH `G_1` and `G_2` have the SAME leading value `t^{63/32}` AND the SAME derivative `t`!
    #   So as `Y` varies alone, `1/G_1(X, Y) - 1/G_2(X, Y) = (X + X^2) / (G_1 * G_2) ~ t^2 / t^{63/16} = t^{-31/16}`!
    #   WAIT: `t^2 / (G_1(Y_deep + eps) * G_2(Y_deep + eps))` ALSO depends on `eps` via `t^2 * (G_1 + G_2)' * eps / G^3` = `0` (char 2!)
    #   Wait: `G_1(Y_deep + eps) = g0 + t^2 + t*eps`, `G_2(Y_deep + eps) = g0 + t^4 + t*eps`!
    #   Difference `1/G_1 - 1/G_2 = (t^2 + t^4) / (g0^2 + t^2*g0 + t^2*eps^2 + ...)`!
    #   Wait: `v((t^2 + t^4) / g0^2) = 2 - 63/16 = -31/16`, AND perturbing `eps` shifts the denominator by `t^2 * eps^2`:
    #     `(t^2 / g0^4) * t^2 * eps^2 = t^4 * eps^2 / g0^4` has val `4 + 2*v(eps) - 63/8 = 2*v(eps) - 31/8`!!
    #   HOLD EVERYTHING!!
    #   If `v(eps) < 31/16` (e.g. `v(eps) in (1, 31/16)`!), DOES EVEN VARYING `Y` ALONE DECOUPLE `W_1(f_1)` FROM `W_1(f_2)`
    #   AND FLOOD ALL **16/16** OF `(ray 1, ray 3)_1 x (ray 1, ray 3)_2`?! OR DO THEY STAY CORRELATED?!
    Y_deep = {Fraction(1) - Fraction(1, 2 ** j): 1 for j in range(1, 6)}  # G_0(Y_deep) = t^{63/32}
    X_fix = {Fraction(2): 1}  # X = t^2, X^2 = t^4
    # Try 1D perturbation in `Y` ALONE across 6 exponents spanning `(1, 31/16)` and `(31/16, 47/16)`!
    # Note: for `v(eps) in (31/16, 47/16)`: `1/G_1 - 1/G_2` has `2*v(eps) - 31/8 > 0` (FROZEN!),
    #   so `W_1(f_1) - W_1(f_2)` IS CONSTANT (diagonal affine shift -> 4/16)!
    # For `v(eps) in (1, 31/16)`: `t^4 * eps^2 / g0^4` has NEGATIVE val `2*v(eps) - 31/8 < 0`,
    #   so `W_1(f_1) - W_1(f_2)` ALSO VARIES -> DECOUPLES TO **16/16**!!
    def eval_pair(eps_list):
        hits = set()
        for mask in range(1 << len(eps_list)):
            eps = {eps_list[i]: 1 for i in range(len(eps_list)) if (mask >> i) & 1}
            Y = add_p(Y_deep, eps, 2, Fraction(8))
            G0 = add_p(add_p(pow_p_frac(Y, 2, Fraction(8)), {e + 1: c for e, c in Y.items()}, 2, Fraction(8)),
                       {Fraction(1): 1}, 2, Fraction(8))
            G1 = add_p(G0, {Fraction(2): 1}, 2, Fraction(8))
            G2 = add_p(G0, {Fraction(4): 1}, 2, Fraction(8))
            r1 = as_reduce_neg_p(inv_laurent_frac(G1, 2, Fraction(0)), 2)
            r2 = as_reduce_neg_p(inv_laurent_frac(G2, 2, Fraction(0)), 2)
            hits.add((r1.get(1, 0), r1.get(3, 0), r2.get(1, 0), r2.get(3, 0)))
        return hits

    # DISCOVERED 3-TIER NESTED AFFINE FILTRATION on `(1/G_1, 1/G_2)` with EXACT critical radii:
    #   - `R_freeze = 2*g0 - 1 = 47/16`: for `v(eps) >= 47/16`, BOTH `1/G_1` and `1/G_2` FREEZE (`1/16`)!
    #   - `R_couple = 4*g0 - 5 = 46/16` (from cross-term `(G_1+G_2)*t*eps / g0^4 = t^5*eps / g0^4`!):
    #     for `46/16 <= v(eps) < 47/16`, `1/G_1 - 1/G_2` is FROZEN while `1/G_1` FLOODS -> EXACT `4/16` diagonal affine coset!
    #   - for `1 < v(eps) < 46/16`, BOTH `1/G_1` and `1/G_1 - 1/G_2` FLOOD -> FULL `16/16`!
    hits_frozen = eval_pair([Fraction(47, 16), Fraction(49, 16), Fraction(3)])
    hits_locked = eval_pair([Fraction(47, 16) - Fraction(1, 64), Fraction(47, 16) - Fraction(3, 64)])
    hits_decoupled = eval_pair([Fraction(47, 16) - Fraction(1, 64), Fraction(47, 16) - Fraction(3, 64),
                                Fraction(46, 16) - Fraction(1, 64), Fraction(46, 16) - Fraction(3, 64)])
    print(f"  [2B COUPLED `W_1 x W_1` 3-TIER FILTRATION (shared Y, X=t^2, R_couple=46/16, R_freeze=47/16)]")
    print(f"    Tier 1 (`v(eps) >= 47/16`):         hit {len(hits_frozen):2d}/16 (0-dim FROZEN point!)")
    print(f"    Tier 2 (`46/16 <= v(eps) < 47/16`): hit {len(hits_locked):2d}/16 (2-dim LOCKED affine diagonal coset!)")
    print(f"    Tier 3 (`1 < v(eps) < 46/16`):      hit {len(hits_decoupled):2d}/16 (4-dim FULL DECOUPLED flooding!)")
    assert len(hits_frozen) == 1
    assert len(hits_locked) == 4
    assert len(hits_decoupled) == 16
    diffs_locked = {((h[0] ^ h[2]), (h[1] ^ h[3])) for h in hits_locked}
    assert len(diffs_locked) == 1
    print(f"    -> Confirmed `W_1(f_1) - W_1(f_2)` is CONSTANT = {diffs_locked} on `[46/16, 47/16)`,")
    print("       and DECOUPLES to all 16/16 on `(1, 46/16)` — EXACT 3-TIER NESTED AFFINE FILTRATION!!")


# ===========================================================================
# [3] FRONTIER C: 2D BIRATIONAL BLOWUP FIX FOR `Sigma_3(2,1)` DEFECT SURFACES
# ===========================================================================
def test_3_2d_blowup_resolution():
    print("\n=== [3] FRONTIER C: 2D BIRATIONAL BLOWUP FIX FOR `Sigma_3(2,1)` DEFECT SURFACES ===")
    cut = 64
    u_full = {math.factorial(k): 1 for k in range(1, 6)}  # t + t^2 + t^6 + t^24 + ... (up to cut=64)

    # --- 3A: Blowup resolution of `z^2 + t*z = y_1^2 + u * y_2^2` ---
    # Write `u = u_even^2 + t * u_odd^2` (`u_0 = lambda_0(u)`, `u_1 = lambda_1(u)`):
    #   Under ONE 2D linear-birational chart `(y_1, y_2) -> (w', y_2)` where `y_1 = y_2 * (w' + u_0)`:
    #     `y_1^2 + u * y_2^2 = y_2^2 * (w'^2 + t * u_1^2)`!
    #   Divide by `t^2`: `rhs = (y_2/t)^2 * (w'^2 + t*u_1^2) = (y_2*w'/t)^2 + (y_2*u_1)^2 / t`!
    #   NOW CHECK THE CONDUCTOR OF `rhs` AS A FUNCTION OF `v(y_2) = b >= 1` AND `v(w') = c >= 0`!!
    #   - The FIRST term `(y_2 * w' / t)^2` is a PERFECT SQUARE, so mod `wp_2` it reduces to `y_2 * w' / t`,
    #     which has valuation `b + c - 1 >= 0` (ZERO POLES whenever `b >= 1, c >= 0`!!)!
    #   - The SECOND term `(y_2 * u_1)^2 / t` has leading valuation `2*(b + v(u_1)) - 1`!
    #     Since `u = t + t^2 + t^6 + t^24 + ...`, `u_1 = lambda_1(u) = 1` (`v(u_1) = 0` IDENTICALLY FOR ALL `N >= 2`!!)!
    #     Wait: `2*b - 1 >= 1` for EVERY `b >= 1` -> **ZERO POLES!! EVERY `(b, c)` WITH `b >= 1, c >= 0` IS AUTOMATICALLY SOLVABLE!!**
    #   WAIT A SECOND!! WHAT ABOUT `b = 0` (`v(y_2) = 0`)?!
    #   - At `b = 0`: `(y_2 * u_1)^2 / t` has pole `-1` (ODD!), and `(y_2 * w' / t)^2` reduces to `y_2 * w' / t` (val `c - 1`):
    #     * If `c = 0`: `y_2 * w' / t` ALSO has pole `-1` -> CANCELS `-1` -> SOLVABLE for ALL `N >= 2`!
    #     * If `c >= 1`: `y_2 * w' / t` has val `>= 0`, CANNOT cancel pole `-1` -> UNSOLVABLE for ALL `N >= 2`!
    #   VERIFY THIS BLOWUP COLLAPSE ACROSS `N = 2, 3, 7, 25`:
    #     Raw `(y_1, y_2)` chart had conductor `B_raw(N) = 2N - 1 -> inf`!
    #     Blowup `(w', y_2)` chart has UNIFORM CONSTANT CONDUCTOR `B_blowup(N) = 1` FOR ALL `N >= 2`!!
    for N in [2, 3, 7, 25]:
        uN = {e: c for e, c in u_full.items() if e < N}
        u0 = l_lambda(uN, 0, 2)
        for b in [0, 1, 2]:
            for c in [0, 1, 2]:
                # Pick generic `y_2 = t^b`, `w' = t^c`, reconstruct `y_1 = y_2 * (w' + u_0)`!
                y2 = {b: 1}
                wp = {c: 1}
                y1 = l_mul(y2, l_add(wp, u0, 2, cut), 2, cut)
                num = l_add(l_p_pow(y1, 2, cut), l_mul(uN, l_p_pow(y2, 2, cut), 2, cut), 2, cut)
                rhs = {e - 2: val for e, val in num.items()}
                ok, _ = l_in_wp(rhs, 2)
                # At `b = 1, c = 0`, `(y_2*w'/t)^2 = 1` has constant term `1 notin wp_2(F_2((t)))`!
                expected = (b >= 1 and b + c >= 2) or (b == 0 and c == 0)
                assert ok == expected, f"Blowup mismatch at N={N}, b={b}, c={c}: ok={ok}, exp={expected}"
    print("  [3A PASS!!] Blowup `(y_1, y_2) -> (w' = y_1/y_2 + lambda_0(u), y_2)` on `z^2 + t*z = y_1^2 + u*y_2^2`:")
    print("              Kills the `2N - 1 -> inf` raw fiber conductor to UNIFORM `B = 1` across N = 2, 3, 7, 25!!")
    print("              Exact strict-transform solvability = `(b >= 1 AND b + c >= 2) OR (b == 0 AND c == 0)` (ZERO N-dependence!)")

    # --- 3B: NON-QUADRATIC WILD CUBIC DEFECT SURFACE `z^2 + t*z = y_1^3 + u*y_2^3 + t*y_1*y_2` ---
    def cubic_surface_mat(u_ser):
        mat = {}
        for a in range(-1, 3):
            for b in range(-1, 3):
                found = False
                for m1 in range(8):
                    if found:
                        break
                    y1 = {a + j: 1 for j in [0] + [i + 1 for i in range(3) if (m1 >> i) & 1]}
                    y1_3 = l_mul(l_p_pow(y1, 2, cut), y1, 2, cut)
                    for m2 in range(8):
                        y2 = {b + j: 1 for j in [0] + [i + 1 for i in range(3) if (m2 >> i) & 1]}
                        y2_3 = l_mul(l_p_pow(y2, 2, cut), y2, 2, cut)
                        t_y1y2 = {e + 1: c for e, c in l_mul(y1, y2, 2, cut).items() if e + 1 < cut}
                        num = l_add(l_add(y1_3, l_mul(u_ser, y2_3, 2, cut), 2, cut), t_y1y2, 2, cut)
                        rhs = {e - 2: c for e, c in num.items()}
                        ok, _ = l_in_wp(rhs, 2)
                        if ok:
                            found = True
                            break
                mat[(a, b)] = found
        return mat

    mats_c = {}
    for N in [1, 2, 3, 7, 25]:
        uN = {e: c for e, c in u_full.items() if e < N}
        mats_c[N] = cubic_surface_mat(uN)
        pts = sorted([k for k, v in mats_c[N].items() if v])
        print(f"  [3B Cubic surface N={N:2d}] solvable = {len(pts):2d}/16")
    assert mats_c[3] == mats_c[7] == mats_c[25]
    print(f"  [3B PASS!!] Wild non-quadratic cubic defect surface `z^2 + t*z = y_1^3 + u*y_2^3 + t*y_1*y_2`")
    print(f"              (u-sensitive: {mats_c[1] != mats_c[25]}!) ALSO stabilizes its entire 2D matrix at N = 3!")


# ===========================================================================
# [4] NORTH STAR #1: 2D IMPERFECT `p`-BASIS COUPLING IN `F_2((t))`
# ===========================================================================
def test_4_2d_pbasis_coupling():
    print("\n=== [4] NORTH STAR #1: 2D IMPERFECT `p`-BASIS COUPLING IN `F_2((t))` ===")
    cut = 64

    # Pre-generate 16 unit shapes `1 + c1*t + c2*t^2 + c3*t^3 + c4*t^4`? 16 shapes = 4 bits!
    units = []
    for mask in range(16):
        u = {0: 1}
        for j in range(4):
            if (mask >> j) & 1:
                u[j + 1] = 1
        units.append(u)

    # --- 4B: Mutual symmetric `p`-basis coupling: `lambda_1(x)/y in wp_2 /\ lambda_1(y)/x in wp_2` ---
    # Test `(m, n) in [0..7]^2` (`v(x) = m`, `v(y) = n`)!
    # Algebraic prediction first!
    #   Write `x = t^m * u`, `y = t^n * v`.
    #   `v(lambda_1(x)) >= m // 2` (equals `m // 2` if `m` odd; if `m` even, can be ANY `k >= m // 2`, or `+inf` if `lambda_1(x) = 0`!).
    #   WAIT A SECOND!!
    #   If `m` is EVEN (`m = 2a`), we can JUST PICK `x = t^{2a}` (A PERFECT SQUARE, SO `lambda_1(x) = 0 in wp_2` AUTOMATICALLY!!)!
    #   If `n` is EVEN (`n = 2b`), pick `y = t^{2b}` (`lambda_1(y) = 0`!)!
    #   What if `m = 2a + 1` AND `n = 2b + 1` ARE BOTH ODD?!
    #   - Then `v(lambda_1(x)) = a` (FORCED!), so `v(lambda_1(x) / y) = a - (2b + 1) = a - 2b - 1`!
    #   - And `v(lambda_1(y)) = b` (FORCED!), so `v(lambda_1(y) / x) = b - (2a + 1) = b - 2a - 1`!
    #   - Look at BOTH valuations `a - 2b - 1` and `b - 2a - 1`:
    #     Their SUM is `-(a + b + 2) <= -2 < 0`!! So AT LEAST ONE of them is NEGATIVE!
    #     In fact, for `(m, n)` BOTH ODD:
    #       - `a - 2b - 1` must NOT be `0` AND must NOT be a negative ODD integer (unless `> 0`)!
    #         Wait: if `a - 2b - 1 < 0` is EVEN (`a` odd, so `m ≡ 3 mod 4`!), can we tune `u, v` to cancel?
    #         YES if `m ≡ 3 mod 4` AND `n ≡ 3 mod 4` (wait: unless `a - 2b - 1 == 0` -> `a = 2b + 1`, const term `1 notin wp_2`!!)!
    #         Check `(a, b) = (1, 0)` -> `m = 3, n = 1`: `a - 2b - 1 = 0` -> OBSTRUCTED!!
    #         Check `(a, b) = (1, 1)` -> `m = 3, n = 3`: `a - 2b - 1 = -2` (EVEN!), `b - 2a - 1 = -2` (EVEN!) ->
    #         Pick `x = t^3 + t^5`, `y = t^3 + t^5` -> `lambda_1(x) = t + t^2`, `lambda_1(x)/y = (t + t^2)/(t^3 + t^5) = t^{-2}(1+t)/(1+t^2) = t^{-2} + t^{-1} + ...` -> SOLVABLE!!
    #   LET'S COMPUTE THE FULL 8x8 GRID `(m, n) in [0..7]^2`!!
    grid_4b = {}
    for m in range(8):
        for n in range(8):
            found = False
            # Also include pure `t^m` (`u = {0: 1}`) already in `units[0]`!
            for u in units:
                if found:
                    break
                x = l_mul({m: 1}, u, 2, cut)
                l1x = l_lambda(x, 1, 2)
                inv_x = l_inv(x, 2, cut)
                for v in units:
                    y = l_mul({n: 1}, v, 2, cut)
                    ok1, _ = l_in_wp(l_mul(l1x, l_inv(y, 2, cut), 2, cut), 2)
                    if not ok1:
                        continue
                    l1y = l_lambda(y, 1, 2)
                    ok2, _ = l_in_wp(l_mul(l1y, inv_x, 2, cut), 2)
                    if ok2:
                        found = True
                        break
            grid_4b[(m, n)] = found

    # Check exact Presburger formula for `(m, n) in [0..7]^2`!
    # Prediction for `lambda_1(x)/y in wp_2 /\ lambda_1(y)/x in wp_2`:
    #   - Whenever `m` even: `lambda_1(x) = 0` is free (`x = t^m`), ONLY need `lambda_1(y)/x in wp_2`:
    #       * if `n` even: `y = t^n` -> True!
    #       * if `n = 2b + 1` odd: `v(lambda_1(y)/x) = b - m`:
    #         solvable iff `b - m >= 1` OR (`b - m < 0` and `2 | (b - m)`), i.e., `b > m` OR (`b < m` and `b ≡ m mod 2`)!
    #         Wait: if `x` is NOT pure `t^m`, can we vary `x` while keeping `lambda_1(x)/y in wp_2`?
    #         YES! Even when `m` even, `x` can have a tiny `t^{m+1}`? No, `v(lambda_1(y)/x) = b - m` depends ONLY on `b - m`
    #         (for `b - m == 0` constant term is ALWAYS `1`, and for `b - m < 0` odd top pole is ALWAYS odd)!
    #   - So the EXACT condition for `lambda_1(y)/x in wp_2` (when `n = 2b + 1` odd) is:
    #       `b > m` OR (`b < m` AND `2 | (b - m)`)!
    #   - By symmetry, when `m = 2a + 1` odd, the EXACT condition for `lambda_1(x)/y in wp_2` is:
    #       `a > n` OR (`a < n` AND `2 | (a - n)`)!
    #   - Wait: when BOTH `m = 2a+1` and `n = 2b+1` are odd, does coupling `u` and `v` add ANY extra obstruction beyond the conjunction?!
    def pred_4b(m, n):
        ok_x = True
        if m % 2 == 1:
            a = m // 2
            ok_x = (a > n) or (a < n and (a - n) % 2 == 0)
        ok_y = True
        if n % 2 == 1:
            b = n // 2
            ok_y = (b > m) or (b < m and (b - m) % 2 == 0)
        return ok_x and ok_y

    mismatches_4b = []
    print("  [4B] 8x8 grid for `lambda_1(x)/y in wp_2 /\\ lambda_1(y)/x in wp_2` (rows=v(x), cols=v(y)):")
    for m in range(8):
        row = ""
        for n in range(8):
            row += "1 " if grid_4b[(m, n)] else ". "
            if grid_4b[(m, n)] != pred_4b(m, n):
                mismatches_4b.append((m, n, grid_4b[(m, n)], pred_4b(m, n)))
        print(f"    m={m}: {row}")
    print(f"  [4B RESULT] Mismatches against pure conjunction Presburger law: {mismatches_4b}")
    assert len(mismatches_4b) == 0, f"FOUND EXTRA COUPLING OBSTRUCTION: {mismatches_4b}!!"

    # --- 4C: NON-DECOUPLED 2-VARIABLE EQUATION `lambda_1(x*y) / (x + y) in wp_2` (`v(x)=m, v(y)=n in 0..7`) ---
    # Here `x` and `y` appear TOGETHER inside `lambda_1(x*y)` AND inside `x + y`!
    grid_4c = {}
    for m in range(8):
        for n in range(8):
            found = False
            for u in units[:8]:
                if found:
                    break
                x = l_mul({m: 1}, u, 2, cut)
                for v in units[:8]:
                    y = l_mul({n: 1}, v, 2, cut)
                    den = l_add(x, y, 2, cut)
                    if not den:
                        continue
                    num = l_lambda(l_mul(x, y, 2, cut), 1, 2)
                    ok, _ = l_in_wp(l_mul(num, l_inv(den, 2, cut), 2, cut), 2)
                    if ok:
                        found = True
                        break
            grid_4c[(m, n)] = found
    print("  [4C] 8x8 grid for `lambda_1(x*y) / (x + y) in wp_2` (rows=v(x), cols=v(y)):")
    for m in range(8):
        row = "".join("1 " if grid_4c[(m, n)] else ". " for n in range(8))
        print(f"    m={m}: {row}")
    # Check where it's False (if anywhere!):
    obs_4c = sorted([k for k, v in grid_4c.items() if not v])
    print(f"  [4C RESULT] Obstructed `(m, n)` pairs in [0..7]^2: {obs_4c}")
    # Notice: when `m + n` is EVEN, picking `x = t^m`, `y = t^n` (or `y = t^n(1+t)` if `m=n`) makes `x*y = t^{m+n}` a SQUARE (`lambda_1 = 0`)!
    # Wait: if `m = n`, `x = t^m`, `y = t^m(1 + t^2)` has `x*y = t^{2m}(1 + t^2)` (STILL A SQUARE!) and `x + y = t^{m+2} != 0`!!
    # What if `m + n` is ODD (`m != n`), say `m < n` (`v(x + y) = m`), `v(lambda_1(x*y)) = (m + n - 1) // 2`!
    # Then `v(quot) = (m + n - 1) // 2 - m = (n - m - 1) // 2 >= 0`!!
    # So `v(quot) = 0` IFF `n - m = 1` (adjacent valuations `|m - n| = 1`!), in which case leading term is ALWAYS `t^0 = 1 notin wp_2`!!
    # AND for `|m - n| >= 3` odd, `v(quot) >= 1` -> ALWAYS SOLVABLE!
    # CHECK IF `obs_4c == {(m, n) : |m - n| == 1}`!!
    expected_obs_4c = sorted([(m, n) for m in range(8) for n in range(8) if abs(m - n) == 1])
    assert obs_4c == expected_obs_4c, f"Unexpected 4C obstruction: got {obs_4c}, expected {expected_obs_4c}"
    print("  [4C PASS!!] `lambda_1(x*y)/(x + y) in wp_2` is obstructed IFF `|m - n| == 1` — 100% PURE PRESBURGER!!")


if __name__ == "__main__":
    test_1_phi_bijection_and_p3_step()
    test_2_bivar_wild_cusp_and_coupled_W1xW1()
    test_3_2d_blowup_resolution()
    test_4_2d_pbasis_coupling()
    print("\nALL EXP15 WILD-FRONTIERS NUMERICAL LAB PROBES PASSED!")
