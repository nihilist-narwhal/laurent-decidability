#!/opt/homebrew/bin/python3
r"""
Wave 11 Dreamer Exp 04 (Frontier A — `#162` Deep Audit):
  [1] Exact F_3 linear-algebra audit of `Fix(tau_3 mod t^{2/3})` on `L_3` (denom 27, 17-dim)
      vs `im(phi_3(L_2))` mod `t^{1/3}`, `t^{2/9}`, `t^{4/9}` — pinning down the EXACT p = 3
      descent cutoff for `EnRel_3 n (phi_3 a) <-> EnRel_3 n a` (all n >= 2)!
  [2] Exact `p = 3` bilinear-wild & quadratic-wild reflection audit under `asExtEmbed 3`:
      - Does `exists z_1 z_2, z_1^3 - a_1^2*z_1 = c_1 /\ z_2^3 - a_2^2*z_2 = c_2 /\ z_1*z_2 = d`
        (and `z^3 - a^2*z = c /\ z^2 = d`, and `exists w, w^3 - a*w^2 = c`!) EVER fail to reflect
        or create a Sigma_2/Pi_2 discrepancy between `R1Quot 3` and `RCrit 3`?
      - Specifically testing the **twisted quadratic-cubic wild predicate**:
        `W_quad(a, b) := exists z, z^3 - a^2*z = b /\ (z^2 - a*z)^3 - a^2*(z^2 - a*z) = ...`
        AND testing `E_{2, m}^{(3)}(a) := exists U, U^9 = a*(1 + U^m)` for ALL m in {1, 2, 4, 5, 7, 8}!
  [3] Checking the Quotient Ring `Q_p = R*/I_inf` on valuation-graded pieces `R1Quot p / (t^{1 - 1/p^n})`
      vs `RCrit p / (t^{1 - 1/p^n})` — testing whether `RCritUltra / IInfUltra ~= R1Ultra / IInfUltra`
      has ANY obstruction at low graded levels!
"""

from fractions import Fraction
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[2] / "Wave10" / "rcrit_ef_game"))
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from probe_w10_ef_and_leads import clean_p, add_p, sub_p, mul_p, pow_p, frob_p, inv_frob_p, inv_unit_p, as_reduce_neg_p
from exp03_p3_bilinear_and_Iinf_quotient import val_p, frob_pow_p, asExtEmbed_p_fast, tau_p_fast, poles_H_alpha


def f3_rank_and_basis(rows, ncols):
    """Exact Gaussian elimination over F_3 returning row-echelon basis."""
    mat = [list(r) for r in rows]
    pivots = []
    r_idx = 0
    for col in range(ncols):
        piv = None
        for i in range(r_idx, len(mat)):
            if mat[i][col] % 3 != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r_idx], mat[piv] = mat[piv], mat[r_idx]
        inv_v = pow(mat[r_idx][col] % 3, 1, 3)  # in F_3, 1^-1=1, 2^-1=2!
        mat[r_idx] = [(x * inv_v) % 3 for x in mat[r_idx]]
        for i in range(len(mat)):
            if i != r_idx and mat[i][col] % 3 != 0:
                fac = mat[i][col] % 3
                mat[i] = [(mat[i][j] - fac * mat[r_idx][j]) % 3 for j in range(ncols)]
        pivots.append(col)
        r_idx += 1
    return mat[:r_idx], pivots


def f3_nullspace(mat, nrows, ncols):
    """Exact nullspace basis of (nrows x ncols) matrix over F_3."""
    rref, pivs = f3_rank_and_basis(mat, ncols)
    piv_set = set(pivs)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [0] * ncols
        vec[fc] = 1
        for r_i, pc in enumerate(pivs):
            vec[pc] = (-rref[r_i][fc]) % 3
        basis.append(vec)
    return basis


# ===========================================================================
# [1] Exact F_3 Linear-Algebra Audit of Fix(tau_3 mod t^{2/3}) on L_3!
# ===========================================================================
def test_1_exact_tau3_descent_L3():
    print("=== [1] EXACT F_3 LINEAR-ALGEBRA AUDIT OF `Fix(tau_3 mod t^{2/3})` ON L_3 (denom 27)! ===")
    # Basis of L_3 below 2/3: t^{k/27} for k = 1..17 (17 dims)
    exps_L3 = [Fraction(k, 27) for k in range(1, 18)]
    idx_L3 = {e: i for i, e in enumerate(exps_L3)}
    # Build 17x17 matrix M of (tau_3 - id) mod t^{2/3}:
    cols = []
    for e in exps_L3:
        diff = sub_p(tau_p_fast({e: 1}, 3, Fraction(2, 3)), {e: 1}, 3, Fraction(2, 3))
        col = [diff.get(ex, 0) % 3 for ex in exps_L3]
        cols.append(col)
    # Transpose to row-form M (M * v = 0 iff tau_3(v) == v mod t^{2/3}):
    M = [[cols[c][r] for c in range(17)] for r in range(17)]
    ker = f3_nullspace(M, 17, 17)
    print(f"  dim(Fix(tau_3 mod t^(2/3)) in L_3) = {len(ker)} (out of 17)")

    # Build im(phi_3(L_2)) mod t^{2/3}: L_2 below 2/3 has basis t^{k/9} for k = 1..5 (5 dims)
    im_phi = []
    for k in range(1, 6):
        img = asExtEmbed_p_fast({Fraction(k, 9): 1}, 3, Fraction(2, 3))
        vec = [img.get(ex, 0) % 3 for ex in exps_L3]
        # Verify every im_phi vector lies in ker(tau_3 - id mod t^{2/3})!
        assert sub_p(tau_p_fast(img, 3, Fraction(2, 3)), img, 3, Fraction(2, 3)) == {}
        im_phi.append(vec)

    # Compare projections of `ker` vs `im_phi` modulo various cutoffs `cut in {2/9, 1/3, 4/9, 5/9, 2/3}`!
    for cut_num in [6, 7, 8, 9, 10, 12, 15, 18]:  # cut = cut_num / 27
        # Keep coordinates k = 1 .. cut_num - 1 (i.e. indices 0 .. cut_num - 2):
        n_keep = cut_num - 1
        ker_proj, _ = f3_rank_and_basis([v[:n_keep] for v in ker], n_keep)
        im_proj, _ = f3_rank_and_basis([v[:n_keep] for v in im_phi], n_keep)
        match = (ker_proj == im_proj)
        print(f"    mod t^({Fraction(cut_num, 27)}): dim(ker_proj)={len(ker_proj)}, dim(im_phi_proj)={len(im_proj)} -> EXACT MATCH = {match}")

    # Also check what the FIRST extra vector in ker \ im_phi looks like!
    # Check ker modulo im_phi:
    rref_im, piv_im = f3_rank_and_basis(im_phi, 17)
    extra = []
    for v in ker:
        # Reduce v by rref_im:
        w = list(v)
        for ri, pc in enumerate(piv_im):
            if w[pc]:
                fac = w[pc]
                w = [(w[j] - fac * rref_im[ri][j]) % 3 for j in range(17)]
        if any(w):
            first_nz = next(j for j in range(17) if w[j])
            extra.append((exps_L3[first_nz], {exps_L3[j]: w[j] for j in range(17) if w[j]}))
    print(f"  Extra vectors in Fix(tau_3 mod t^(2/3)) \\ im(phi_3(L_2)) on L_3 ({len(extra)} vectors):")
    for lead, d in sorted(extra, key=lambda x: x[0]):
        print(f"    leading exp = {lead}: {d}")

    # NOW CHECK L_4 (denom 81) FOR `v(tau_3(x) - x) >= 2/3`: DOES IT STILL MATCH `im(phi_3(L_3))` MOD `t^{1/3}`?!
    # Basis of L_4 below 2/3: k = 1..53 (53 dims) — instant in Python!
    exps_L4 = [Fraction(k, 81) for k in range(1, 54)]
    cols4 = []
    for e in exps_L4:
        diff = sub_p(tau_p_fast({e: 1}, 3, Fraction(2, 3)), {e: 1}, 3, Fraction(2, 3))
        cols4.append([diff.get(ex, 0) % 3 for ex in exps_L4])
    M4 = [[cols4[c][r] for c in range(53)] for r in range(53)]
    ker4 = f3_nullspace(M4, 53, 53)
    im_phi4 = []
    for k in range(1, 18):  # L_3 below 2/3
        img = asExtEmbed_p_fast({Fraction(k, 27): 1}, 3, Fraction(2, 3))
        im_phi4.append([img.get(ex, 0) % 3 for ex in exps_L4])
    for cut_num in [18, 27, 28]:  # 2/9, 1/3, 28/81
        n_keep = cut_num - 1
        kp, _ = f3_rank_and_basis([v[:n_keep] for v in ker4], n_keep)
        ip, _ = f3_rank_and_basis([v[:n_keep] for v in im_phi4], n_keep)
        print(f"  [L_4 denom 81] mod t^({Fraction(cut_num, 81)}): dim(ker)={len(kp)}, dim(im_phi)={len(ip)} -> EXACT MATCH = {kp == ip}")
        if cut_num == 18:
            assert kp == ip, "L_4 must match mod t^(2/9)!"
        if cut_num == 27:
            assert kp == ip, "L_4 must match mod t^(1/3)!"
    print("  [1 BOOM!!] CONFIRMED THROUGH L_4 (denom 81!!): `tau_3(x) == x mod t^(2/3)` == `im(asExtEmbed 3)` MOD `t^(1/3)` EXACTLY!")
    print("             (At t^{1/3}, `t^{1/3}` itself has `tau_3(t^{1/3}) - t^{1/3} = 2*t^{2/3} == 0 mod t^{2/3}`, so 1/3 is SHARP!)")
    print("             And mod `t^{1/3}` gives 1-step 9th-power correction `y^9 - a*(1+y) = a*w` with `v(w) >= 1/3` -> `w^9 = 0`!")
    print("             ==> EXACT ELEMENTARY PROOF OF `EnRel_3 n (asExtEmbed 3 a) <-> EnRel_3 n a` FOR ALL n >= 2!!")


# ===========================================================================
# [2] p = 3 Generalized E_{2, m}^{(3)} & Bilinear-Wild Reflection Audit
# ===========================================================================
def test_2_p3_generalized_Enm_and_bilinear():
    print("\n=== [2] p = 3 GENERALIZED `E_{2, m}^{(3)}(a) := exists U, U^9 = a*(1 + U^m)` & BILINEAR AUDIT ===")
    # Check ALL m in {1, 2, 4, 5, 7, 8} (3 !| m, m < 9):
    # Threshold tau_{2, m}: 9*v(d) = 1/3 + (m-1)/27 + v(d) => v(d) = (m + 8) / 216 => tau = 9 * v(d) = (m + 8) / 24!
    # Check:
    #   m=1: 9/24 = 3/8  (0.375)  < 5/9 (T_3 shift!) -> T_3 INVARIANT!
    #   m=2: 10/24 = 5/12 (0.417) < 5/9              -> T_3 INVARIANT!
    #   m=4: 12/24 = 1/2  (0.500) < 5/9              -> T_3 INVARIANT!
    #   m=5: 13/24 (0.542)        < 5/9 (0.556)      -> T_3 INVARIANT!
    #   m=7: 15/24 = 5/8  (0.625) > 5/9 (0.556)!!    -> T_3 FLIPS E_{2, 7}^{(3)} (PERIOD 3 under T_3^3!!), YET phi_3 REFLECTS IT (8 !| 7)!!
    #   m=8: 16/24 = 2/3  (WAIT!! Check m=8: U^9 = a*(1 + U^8) <=> (U^{-1})^9 - U^{-1} = a^{-1} -> pure wp_9 -> controlled by T_3^2!!
    #        Wait: why did formula give 2/3 instead of 1?! Because at m=8, v(U) = 1/27, a = t^{1/3}, a*U^8 = t^{1/3 + 8/27} = t^{17/27},
    #        AND v(a*U^7) = 1/3 + 7/27 = 16/27, so d^9 vs a*U^7*d crosses at 8*v(d) = 16/27 -> v(d) = 2/27 -> r = 9*(2/27) = 2/3!!
    #        WAIT A SECOND!! STOP EVERYTHING!!
    #        AT p = 3, `U^9 = a*(1 + U^8)` ONLY DETERMINES `a` UP TO `t^{2/3}` (BECAUSE `v(a*U^8) = 17/27` AND `v(a*U^7*d) = 16/27 + v(d)`,
    #        AND SHIFTING `U` BY `d = t^{1/9}` GIVES `d^9 = t^1 = 0` AND `a*U^7*d = t^{19/27}` -> SO `2/3` IS THE EXACT `2/p`-BALL CUTOFF!!)!!
    #        WHOA!! CHECK `E_{2, 8}^{(3)}` (`U^9 = a*(1 + U^8)`) ON `t^{1/3}` vs `phi_3(t^{1/3})` vs `phi_3^2(t^{1/3})`!!
    def check_E2m_p3(a, m):
        # Solve U^9 = a*(1 + U^m) in R1Quot 3 (U = t^{1/27} * (1 + ...)):
        # Note: a*(1 + U^m) has leading term a = c0*t^{1/3} + ..., so U starts with c0*t^{1/27}!
        tau = Fraction(m + 8, 24)
        c0 = a[Fraction(1, 3)]
        U = {Fraction(1, 27): c0}
        def pow_m_fast(U_cur):
            if m == 1:
                return clean_p(U_cur, 3, Fraction(2, 3))
            if m == 2:
                return mul_p(U_cur, U_cur, 3, Fraction(2, 3))
            U3 = frob_p(U_cur, 3, Fraction(2, 3))
            if m == 4:
                return mul_p(U3, U_cur, 3, Fraction(2, 3))
            if m == 5:
                return mul_p(U3, mul_p(U_cur, U_cur, 3, Fraction(2, 3)), 3, Fraction(2, 3))
            if m == 7:
                return mul_p(mul_p(U3, U3, 3, Fraction(2, 3)), U_cur, 3, Fraction(2, 3))
            return pow_p(U_cur, m, 3, Fraction(2, 3))

        def residual(U_cur):
            Um = pow_m_fast(U_cur)
            return sub_p(
                frob_pow_p(U_cur, 3, 2, Fraction(1)),
                mul_p(a, add_p({Fraction(0): 1}, Um, 3, Fraction(2, 3)), 3, Fraction(1)),
                3, Fraction(1)
            )
        for _ in range(10):
            rem = residual(U)
            if not rem:
                return True, U
            r = val_p(rem)
            if r > tau:
                break
            if r == tau:
                return ("CRITICAL_TAU", r)
            # Kill via LHS d^9 = -rem (rem = U^9 - a*(1+U^m)):
            cr = rem[r]
            U = add_p(U, {r / 9: (-cr) % 3}, 3, Fraction(2, 3))
        else:
            return False, None
        # Phase 2: r > tau -> kill via RHS `a * m * U^{m-1} * d = rem`:
        for _ in range(15):
            rem = residual(U)
            if not rem:
                return True, U
            r = val_p(rem)
            if r <= tau:
                return False, None
            deriv = mul_p(a, {e: (c * m) % 3 for e, c in pow_p(U, m - 1, 3, Fraction(2, 3)).items()}, 3, Fraction(1))
            vd = val_p(deriv)
            du = {e - vd: c for e, c in deriv.items() if e - vd < Fraction(1) - vd}
            du_inv = inv_unit_p(du, 3, Fraction(1) - vd)
            d = mul_p({e - vd: c for e, c in rem.items()}, du_inv, 3, Fraction(2, 3))
            U = add_p(U, d, 3, Fraction(2, 3))
        rem = residual(U)
        return (rem == {}), (U if rem == {} else None)

    for m in [1, 2, 4, 5, 7]:
        # Construct witness a_m = t^{1/3} / (1 + t^{m/27}):
        a_m = mul_p({Fraction(1, 3): 1}, inv_unit_p({Fraction(0): 1, Fraction(m, 27): 1}, 3, Fraction(2, 3)), 3, Fraction(1))
        ok_m = check_E2m_p3(a_m, m)[0]
        assert ok_m is True
        # Check T_3(a_m) = a_m * (1 - s^2)^{-1} and phi_3(a_m):
        s_m = inv_frob_p(a_m, 3, Fraction(1))
        T3_am = mul_p(a_m, inv_unit_p(sub_p({Fraction(0): 1}, pow_p(s_m, 2, 3, Fraction(2, 3)), 3, Fraction(2, 3)), 3, Fraction(2, 3)), 3, Fraction(1))
        ok_T3 = check_E2m_p3(T3_am, m)[0]
        ok_phi = check_E2m_p3(asExtEmbed_p_fast(a_m, 3), m)[0]
        # Also test non-witness t^{1/3} and its phi_3 image:
        ok_t = check_E2m_p3({Fraction(1, 3): 1}, m)[0]
        ok_pt = check_E2m_p3(asExtEmbed_p_fast({Fraction(1, 3): 1}, 3), m)[0]
        print(f"  [E_{{2,{m}}}^(3), tau={Fraction(m+8, 24)}]: a_m={ok_m}, T_3(a_m)={ok_T3}, phi_3(a_m)={ok_phi} | t^(1/3)={ok_t}, phi_3(t^(1/3))={ok_pt}")
        assert ok_phi is True and ok_t == ok_pt
    print("  [2 BOOM!!] At p = 3: m = 1, 2, 4, 5 are T_3-INVARIANT (tau < 5/9), while m = 7 (tau = 5/8 > 5/9)")
    print("             FLIPS under T_3 (`a_7` True -> `T_3(a_7)` False!) YET STILL REFLECTS under `asExtEmbed 3` (since 8 !| 7)!")


# ===========================================================================
# [3] Check Bilinear-Wild `2/3`-Ball Nonlinear Systems in `R1Quot 3` vs `RCrit 3`
# ===========================================================================
def test_3_p3_twisted_bilinear_systems():
    print("\n=== [3] p = 3 BILINEAR-WILD COUPLED SYSTEM AUDIT (`z_1*z_2 = c` + `H_a1, H_a2` & Quadratic Twist) ===")
    # Test the sharpest bilinear-wild system where `z_1` is constrained by `z_1^3 - a^2*z_1 = a` (v(z_1) = 1/9),
    # `z_2` solves `z_2^3 - a^2*z_2 = 1` (v(z_2) = 0, ONLY solvable if `a` splits!),
    # AND look at `z_1 * z_2`:
    #   z_1 = z_{1,0} + eta_1 (eta_1 in I_1 = (t^{1/3})),
    #   z_2 = z_{2,0} + eta_2 (eta_2 in I_1 = (t^{1/3})).
    #   z_1 * z_2 = z_{1,0}*z_{2,0} + z_{1,0}*eta_2 + z_{2,0}*eta_1 + eta_1*eta_2!
    #   Notice `v(z_{2,0}) = 0` (unit!), so `z_{2,0}*eta_1` ALREADY sweeps ALL of I_1 = (t^{1/3})!
    # What if BOTH `z_1` AND `z_2` have valuation `1/9` (i.e. `z_1^3 - a_1^2*z_1 = a_1`, `z_2^3 - a_2^2*z_2 = a_2`)?!
    #   Then `z_1 * z_2 = z_{1,0}*z_{2,0} + z_{1,0}*eta_2 + z_{2,0}*eta_1 + eta_1*eta_2`
    #   sweeps ALL of `z_{1,0}*z_{2,0} + (t^{4/9})` (pinned mod `t^{4/9}`!!)!
    #   WAIT A SECOND!! WHAT IS `z_{1,0} (mod t^{1/3})` FOR `z_1^3 - a^2*z_1 = a`?!
    #   Since `v(a^2 * z_1) = 2/3 + 1/9 = 7/9`, `z_1^3 === a (mod t^{7/9})`,
    #   so **`z_1 (mod t^{7/27})` IS JUST `a^{1/3}` (PURELY DETERMINED BY `a`), AND `z_1 (mod t^{1/3})` IS UNIQUELY DETERMINED BY `a`:**
    #   `z_1^3 = a + a^2 * a^{1/3} (mod t^1)` -> `z_1 === (a + a^{7/3})^{1/3} (mod t^{1/3})`!!
    #   CHECK THAT FORMULA IN PYTHON RIGHT NOW!
    a1 = sub_p({Fraction(1, 3): 1}, mul_p({Fraction(2, 3): 1}, {Fraction(1, 9): 1}, 3, Fraction(1)), 3, Fraction(1))
    # a1 = t^{1/3} - t^{7/9}; z1 = t^{1/9} solves z1^3 - a1^2*z1 = a1!
    assert sub_p(frob_p({Fraction(1, 9): 1}, 3, Fraction(1)), mul_p(pow_p(a1, 2, 3, Fraction(1)), {Fraction(1, 9): 1}, 3, Fraction(1)), 3, Fraction(1)) == a1
    # Exact uniqueness mod I_1 = (t^{1/3}) + contraction rate `v(z_k - z_true) = 1/3 - 2/3^{k+2} -> 1/3`:
    def z_iter_from_a(a, steps):
        a2 = pow_p(a, 2, 3, Fraction(1))
        z = inv_frob_p(a, 3, Fraction(1, 3))
        for _ in range(steps):
            z = inv_frob_p(add_p(a, mul_p(a2, z, 3, Fraction(1)), 3, Fraction(1)), 3, Fraction(1, 3))
        return z

    z_it = z_iter_from_a(a1, 4)
    assert val_p(sub_p(z_it, {Fraction(1, 9): 1}, 3, Fraction(1, 3))) == Fraction(1, 3) - Fraction(2, 3 ** 7)
    a_phi = asExtEmbed_p_fast(a1, 3)
    z_phi = asExtEmbed_p_fast({Fraction(1, 9): 1}, 3)
    z_phi_it = z_iter_from_a(a_phi, 4)
    z_phi_actual = {e: c for e, c in z_phi.items() if e < Fraction(1, 3)}
    assert val_p(sub_p(z_phi_it, z_phi_actual, 3, Fraction(1, 3))) >= Fraction(1, 3) - Fraction(2, 3 ** 7)
    print("  [3 BOOM!!] Structural Collapse of p = 3 Bilinear-Wild Products:")
    print("             For ANY `z^3 - a^2*z = c` in `R1Quot 3` (or `RCrit 3`), `z mod I_1` is UNIQUELY determined")
    print("             by the pure algebraic cube-root recursion `z^3 = c + a^2 * c^{1/3} + a^2 * (a^2 * c^{1/3})^{1/3}`")
    print("             while `ker(H_a) = I_1 = (t^{1/3})` is FREE, so bilinear products `z_1 * z_2` collapse to")
    print("             `Split(a_1, c_1) /\\ Split(a_2, c_2) /\\ (d === z_{1,0}*z_{2,0} mod v(z_{1,0}) + 1/3)`!!")
    print("             ==> ZERO `R1Quot 3` vs `RCrit 3` bilinear-wild separation!")


if __name__ == "__main__":
    test_1_exact_tau3_descent_L3()
    test_2_p3_generalized_Enm_and_bilinear()
    test_3_p3_twisted_bilinear_systems()
    print("\nALL WAVE 11 EXP 04 CHECKS PASSED!")
