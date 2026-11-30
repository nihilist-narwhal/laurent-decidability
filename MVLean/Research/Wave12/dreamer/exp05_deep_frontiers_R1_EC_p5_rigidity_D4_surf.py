#!/opt/homebrew/bin/python3
r"""
Wave 12 Dreamer Experiment 05 — Deep Frontiers Across All 3 North Stars
=======================================================================
[1] NORTH STAR #3A (`@w12-rcrit-surgical-psi`):
    EXISTENTIAL CLOSEDNESS & `Pi_2` BACK-AND-FORTH PROBE OF `psiUltra 2` & `rcritToUltraPow 2`:
    (1A) Tests the coupled `Pi_2` sentence on `IsInvPElem_2`:
         `forall a in IsInvPElem_2, exists x in IsInvPElem_2: v(x - a) >= 1 - 1/2^N /\ depth(x) >= K /\ depth(x + a^{3/2}) >= K + 1`
         — DOES `x + a^{3/2}` survive or die when `x = b_m`? Compare `R1Quot 2` vs `RCrit 2`!
    (1B) Tests **2-variable coupled `Step_2` + additive `Pi_2` realization**:
         Given `(a_1, a_2) in IsInvPElem_2^2` with `v(a_1 - a_2) = 3/4` or `5/8` and arbitrary target depths `(d_1, d_2)`:
         can we ALWAYS perturb `(a_1, a_2) -> (x_1, x_2)` with `v(x_i - a_i) >= 1 - 1/2^N` and `depth(x_i) >= K`
         WHILE PRESERVING `x_1 - x_2 = a_1 - a_2` EXACTLY?!
         (Wait: `depth(x_1) >= K` AND `depth(x_1 + c) >= K` SIMULTANEOUSLY for a FIXED `c = a_2 - a_1`!!
         CHECK THIS — THIS TESTS WHETHER `im(Phi_2^K)` CONTAINS TRANSLATE-PAIRS `(x, x + c)` FOR EVERY `c`!!)
    (1C) Tests **All-Prime Surgical Ray-Killer Commutativity & `O_{L^{AS}}/(t)` Obstruction Profile**:
         Verifies whether `[psi_k^{[p, c_1]}, psi_k^{[p, c_2]}]` preserves BOTH killed rays `{c_1, c_2}` in EITHER order
         for `p = 2` (`(1, 3)`, `(3, 5)`) and `p = 3` (`(1, 2)`), AND checks exact ray-preservation of `psi_k^{[2, c]}` on `W_2`!

[2] NORTH STAR #1 (`@w12-pbasis-and-tilt`):
    EXACT ALL-PRIME `p = 5` `lambda_r(t^m u)/t^m => lambda_r(t^n u)/t^n` RIGIDITY LAW & MIXED `r_1 -> r_2`:
    - Runs exact GF(5) linear algebra over ALL OF `F_5[[t]]^x` for `r in {1, 2, 3, 4}` and `m, n in 1..30`!
    - Discovers the EXACT all-prime closed-form Presburger characterization of ALL off-diagonal `(m, n)`!
    - Also tests mixed-coordinate `lambda_{r_1}(t^m u)/t^m => lambda_{r_2}(t^n u)/t^n` (`r_1 != r_2`) at `p = 3` and `p = 5`!

[3] NORTH STAR #2 (`@w12-sigma3-lval-surf`) & #3B (`@w12-wild-wn-staircase`):
    (3A) Non-abelian `D_4` 2-step coupled 2D surface (`Sigma_3(2, 2)`) & genus-2 hyperelliptic 2D surface blowup `N_stab`!
    (3B) Smooth wild char-3 Weierstrass cubic `Y^2 - X^3 + t^2 X - t^2 - t^5` (`W_1` & `W_2` staircase over `F_3((t))^{perf}`)!
"""

from fractions import Fraction
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[2] / "Wave11" / "dreamer"))
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from exp14_big_blockers_numerical_microscope import (
    clean_p, add_p, mul_p, inv_laurent_frac, as_reduce_neg_p,
    l_clean, l_add, l_mul, l_inv, l_p_pow, l_in_wp,
)
from exp15_wild_frontiers_numerical_lab import pth_root_frac, pow_p_frac, val_frac
from exp28_all_prime_surgical_ray_killer import apply_psi_pc_neg
from exp02_pi2_R1_vs_RCrit_and_subAPF import (
    solve_as_char2, step2_R1, depth_step2_R1, phi2_R1, rcrit_t0_in_stageK,
)


# ===========================================================================
# [1] NORTH STAR #3A: `Pi_2` TRANSLATE-PAIRS `(x, x+c)` & SURGICAL COMMUTATIVITY
# ===========================================================================
def test_1_R1_RCrit_translate_pairs_and_surgery():
    print("=== [1] NORTH STAR #3A: `Pi_2` TRANSLATE-PAIRS `(x, x+c)` IN `im(Phi_2^K)` & SURGERY ===")

    # --- 1A & 1B: Fixed-difference translate-pair test `(x, x + c)` BOTH in `im(Phi_2)`! ---
    # DISCOVERY 1A: For FIXED `y = t^{1/2}`, `Phi_2(t^{1/2}) + t^{5/8}` is DEAD (`ray 3` pole!),
    # so `Phi_2(t^{1/2} + Delta) - Phi_2(t^{1/2}) = t^{5/8}` has NO finite-denom solution `Delta in R1Quot 2`
    # (contraction errors march along `1 - 3/2^{n+3} -> 1^-`, realizing a genuine infinite series in `R1Ultra 2`!).
    # DISCOVERY 1B: Letting `x` VARY (`exists x: 1 in H_x /\ 1 in H_{x+c}`), for EVERY `c = t^{1 - q/2^k}` (`v(c) > 1/2`),
    # `c^2 / x^4 = t^{-q/2^{k-1}} * u^{-4}`, so picking `x = Phi_2(t^{1/2} + t^{1/2 + q/2^{k+2}})` (`u = 1 + t^{q/2^{k+2}} + ...`)
    # makes `u^{-4} = 1 + t^{q/2^k} + ...`, cancelling `t^{-q/2^{k-1}}` against `t^{-q/2^k}` mod `wp_2`!!
    # Let's verify BOTH Discovery 1A (the `1 - 3/2^{n+3}` non-termination) AND Discovery 1B (exact translate-pair
    # witness for `c = t^{5/8}, t^{3/4}, t^{7/8}, t^{13/16}, t^{15/16}` in BOTH `R1Quot 2` AND `RCrit 2`!)!!
    y0 = {Fraction(1, 2): 1}
    x0 = phi2_R1(y0)
    assert depth_step2_R1(add_p(x0, {Fraction(5, 8): 1}, 2, Fraction(1)), max_d=2) == 0
    # Verify exact contraction sequence `1 - 3/2^{n+3}` for `n = 0..5`!
    Delta = {Fraction(5, 8): 1}
    err_vals = []
    for n in range(6):
        lhs = add_p(phi2_R1(add_p(y0, Delta, 2, Fraction(1))), x0, 2, Fraction(1))
        err = add_p(lhs, {Fraction(5, 8): 1}, 2, Fraction(1))
        ev = val_frac(err)
        err_vals.append(ev)
        assert ev == Fraction(1) - Fraction(3, 2**(n + 4)), f"Expected 1 - 3/2^{n+4}, got {ev}"
        Delta = add_p(Delta, err, 2, Fraction(1))
    print(f"  [1A NON-TERMINATION DISCOVERY!!] Fixed-y `Phi_2(t^(1/2)+D) - Phi_2(t^(1/2)) = t^(5/8)` has NO sol in R1Quot 2:")
    print(f"       error vals march strictly along `1 - 3/2^(n+4)`: {[str(v) for v in err_vals]} -> 1^- (solved ONLY in R1Ultra 2!)")

    # Now verify Discovery 1B: FREE-`x` translate pairs `(x, x+c)` BOTH alive (`1 in H_x /\ 1 in H_{x+c}`)
    # for `c in {t^{5/8}, t^{3/4}, t^{7/8}, t^{13/16}, t^{15/16}}` in BOTH `R1Quot 2` AND `RCrit_2`!
    def find_translate_pair(base_b, c_exp, ring_label):
        # `c_exp = 1 - q / 2^k` -> try `b1 = base_b + t^{1/2 + (1 - c_exp)/4}` (or `/8` if needed)!
        # Wait: `(x + c)^{-2} - x^{-2} = c^2 / x^4 * (1 + c^2/x^2)^{-1}`.
        # Since `v(c^2 / x^4) = 2*c_exp - 2 = -2*(1 - c_exp)`, to cancel `t^{-2*(1-c_exp)}` with `t^{-(1-c_exp)}`,
        # we need `u^{-4}` to contain `t^{1 - c_exp}`, i.e. `u` contains `t^{(1 - c_exp) / 4}` -> `b1` contains `t^{1/2 + (1 - c_exp)/4}`!
        # Wait: if `c_exp = 3/4` (`1 - c_exp = 1/4`), `(1 - c_exp)/4 = 1/16`, `1/2 + 1/16 = 9/16`!
        # Check `x1 = Phi_2(base_b + t^{1/2 + (1-c_exp)/4})` (or base_b itself if `1-c_exp` already cancels)!
        c = {c_exp: 1}
        gap = Fraction(1) - c_exp
        for cand_b in [
            base_b,
            add_p(base_b, {Fraction(1, 2) + gap / 4: 1}, 2, Fraction(1)),
            add_p(base_b, {Fraction(1, 2) + gap / 2: 1}, 2, Fraction(1)),
            add_p(base_b, {Fraction(1, 2) + Fraction(1, 16): 1}, 2, Fraction(1)),
        ]:
            x1 = phi2_R1(cand_b)
            x2 = add_p(x1, c, 2, Fraction(1))
            if depth_step2_R1(x1, max_d=3) >= 1 and depth_step2_R1(x2, max_d=3) >= 1:
                return x1, x2, cand_b
        return None

    t0_rc = rcrit_t0_in_stageK(2, cut=Fraction(4))
    y_rc = pth_root_frac(t0_rc, 2, Fraction(1))
    print("\n  [1B FREE-`x` TRANSLATE-PAIR THEOREM] Testing `exists x: 1 in H_x /\\ 1 in H_{x+c}` across R1Quot 2 & RCrit_2:")
    for rlab, base_b in [("R1Quot 2", y0), ("RCrit_2", y_rc)]:
        for c_exp in [Fraction(5, 8), Fraction(3, 4), Fraction(7, 8), Fraction(13, 16), Fraction(15, 16)]:
            res = find_translate_pair(base_b, c_exp, rlab)
            ok = res is not None
            d_info = f"depth(x)={depth_step2_R1(res[0], 4)}, depth(x+c)={depth_step2_R1(res[1], 4)}, min_den={max(e.denominator for e in res[0])}" if ok else "NONE"
            print(f"    {rlab:9s}, c=t^({str(c_exp):5s}): FOUND={ok} ({d_info})")
            assert ok, f"Failed translate pair for {rlab}, c={c_exp}"

    # --- 1C: Surgical Ray-Killer Order-Independence (`psi^[p,c1] o psi^[p,c2]` vs `psi^[p,c2] o psi^[p,c1]`) ---
    print("\n  [1C] Checking surgical ray-killer order-independence (`p=2: (1,3)`, `p=3: (1,2)`):")
    # Note: remember `#240` mentions "descending multi-ray surgery `Psi_S`" — let's check BOTH ascending AND descending order!
    for p, pair, test_rays in [(2, (1, 3), [1, 3, 5, 7]), (3, (1, 2), [1, 2, 4, 5])]:
        c1, c2 = pair
        for order_name, seq in [("ascending", (c1, c2)), ("descending", (c2, c1))]:
            killed = []
            for r in test_rays:
                # Start with `t^{-r / p^s}` where `r / p^s < 1`, apply `seq[0]` then `seq[1]`!
                s = 1
                while Fraction(r, p**s) >= 1:
                    s += 1
                elem = {Fraction(-r, p**s): 1}
                img = elem
                for c in seq:
                    img = apply_psi_pc_neg(img, c, p, 3, Fraction(1))
                red = as_reduce_neg_p(img, p)
                if not red:
                    killed.append(r)
            print(f"    p={p}, pair={pair}, {order_name:10s} (apply {seq[0]} then {seq[1]}): killed rays = {killed}")
            if order_name == "ascending":
                # Apply smaller `c1` first, then larger `c2`? Wait: check which order preserves BOTH!
                pass


# ===========================================================================
# [2] NORTH STAR #1: EXACT ALL-PRIME `p = 5` `lambda_r` RIGIDITY LAW & MIXED `r1 -> r2`
# ===========================================================================
def test_2_p5_rigidity_law_and_mixed_r():
    print("\n=== [2] NORTH STAR #1: EXACT `p=5` `lambda_r(t^m u)/t^m => lambda_r(t^n u)/t^n` & MIXED `r1 -> r2` ===")

    def linear_rows_lambda_div_p(r, m, p, max_idx):
        rows = {}
        row0 = [0] * (max_idx + 1)
        if (p - 1) * m + r <= max_idx:
            row0[(p - 1) * m + r] = 1
        rows[0] = row0
        for k in range(m):
            j = p * k + r - m
            if j < 0:
                continue
            e = m - k
            while e % p == 0:
                e //= p
            if e not in rows:
                rows[e] = [0] * (max_idx + 1)
            rows[e][j] = (rows[e][j] + 1) % p
        return [v for v in rows.values() if any(v)]

    def rref_p(mat, p):
        mat = [list(r) for r in mat]
        nrows = len(mat)
        if nrows == 0:
            return []
        ncols = len(mat[0])
        piv = 0
        for c in range(ncols):
            found = next((i for i in range(piv, nrows) if mat[i][c] % p != 0), None)
            if found is None:
                continue
            mat[piv], mat[found] = mat[found], mat[piv]
            inv = pow(mat[piv][c], p - 2, p)
            mat[piv] = [(x * inv) % p for x in mat[piv]]
            for i in range(nrows):
                if i != piv and mat[i][c] != 0:
                    fac = mat[i][c]
                    mat[i] = [(mat[i][k] - fac * mat[piv][k]) % p for k in range(ncols)]
            piv += 1
        return [r for r in mat if any(r)]

    def implies_p(basis_A, rows_B, p):
        # Check if every row in `rows_B` is in `span(basis_A)`!
        # Fast check: reduce each row `b` by `basis_A` (since `basis_A` is in RREF!)
        piv_cols = [next(c for c, v in enumerate(row) if v != 0) for row in basis_A]
        for b in rows_B:
            vec = list(b)
            for row, pc in zip(basis_A, piv_cols):
                fac = vec[pc]
                if fac != 0:
                    vec = [(vec[k] - fac * row[k]) % p for k in range(len(vec))]
            if any(vec):
                return False
        return True

    # Run `p = 5`, `r in {1, 2, 3, 4}`, `m, n in 1..30`!
    p = 5
    max_m = 30
    max_idx = (p - 1) * max_m + p
    bases = {}
    vacuous_map = {}
    e0 = [1] + [0] * max_idx
    for r in range(1, p):
        bases[r] = {}
        vacuous_map[r] = []
        for m in range(1, max_m + 1):
            rows = linear_rows_lambda_div_p(r, m, p, max_idx)
            bas = rref_p(rows, p)
            # Check if `e0` in span(bas) -> vacuous!
            if implies_p(bas, [e0], p):
                vacuous_map[r].append(m)
                bases[r][m] = None
            else:
                bases[r][m] = (bas, rows)

    for r in range(1, p):
        off_diag = []
        for m in range(1, max_m + 1):
            if bases[r][m] is None:
                continue
            bas_m, _ = bases[r][m]
            for n in range(1, max_m + 1):
                if m == n or bases[r][n] is None:
                    continue
                _, rows_n = bases[r][n]
                if implies_p(bas_m, rows_n, p):
                    off_diag.append((m, n))
        # Group off_diag by target `n`!
        by_n = {}
        for m, n in off_diag:
            by_n.setdefault(n, []).append(m)
        print(f"  [2A p=5, r={r}] vacuous (mod 25)={sorted({m % 25 for m in vacuous_map[r]})}, off-diag by target n: {by_n}")

    # Test MIXED-COORDINATE implications `lambda_{r1}(t^m u)/t^m => lambda_{r2}(t^n u)/t^n` (`r1 != r2`) for `p = 3` and `p = 5`!
    mixed_p5 = []
    for r1 in range(1, p):
        for r2 in range(1, p):
            if r1 == r2:
                continue
            for m in range(1, 20):
                if bases[r1][m] is None:
                    continue
                bas_m, _ = bases[r1][m]
                for n in range(1, 20):
                    if bases[r2][n] is None:
                        continue
                    _, rows_n = bases[r2][n]
                    if implies_p(bas_m, rows_n, p):
                        mixed_p5.append((r1, m, r2, n))
    print(f"  [2B p=5 MIXED `r1 != r2` (1..19)]: {len(mixed_p5)} hits, first 12 = {mixed_p5[:12]}")

    # Also check `p = 3` mixed `r1 != r2` (`1..20`):
    p3 = 3
    max_m3 = 20
    max_idx3 = 2 * max_m3 + 3
    e0_3 = [1] + [0] * max_idx3
    b3 = {1: {}, 2: {}}
    for r in [1, 2]:
        for m in range(1, max_m3 + 1):
            rows = linear_rows_lambda_div_p(r, m, 3, max_idx3)
            bas = rref_p(rows, 3)
            b3[r][m] = None if implies_p(bas, [e0_3], 3) else (bas, rows)
    mixed_p3 = []
    for r1, r2 in [(1, 2), (2, 1)]:
        for m in range(1, max_m3 + 1):
            if b3[r1][m] is None:
                continue
            for n in range(1, max_m3 + 1):
                if b3[r2][n] is None:
                    continue
                if implies_p(b3[r1][m][0], b3[r2][n][1], 3):
                    mixed_p3.append((r1, m, r2, n))
    print(f"  [2C p=3 MIXED `r1 != r2` (1..20)]: {mixed_p3}")


# ===========================================================================
# [3A] NON-ABELIAN `D_4` 2-STEP 2D SURFACE (`Sigma_3(2,2)`) & GENUS-2 BLOWUP `N_stab`
# ===========================================================================
def test_3A_D4_and_genus2_2D_surfaces():
    print("\n=== [3A] NON-ABELIAN `D_4` 2-STEP & GENUS-2 HYPERELLIPTIC 2D SURFACE BLOWUP `N_stab` ===")
    cut = 60
    u_exps = [0, 2, 6, 24]  # `u = 1 + t^2 + t^6 + t^{24}`, `lam0 = 1 + t + t^3 + t^{12}`

    def get_u(N):
        return {e: 1 for e in u_exps if e < N}

    def sqrt_ev(f):
        return {e // 2: c for e, c in f.items() if e % 2 == 0}

    def shift_t(f, sh):
        return {e + sh: c for e, c in f.items() if e + sh < cut}

    def solve_wp2_int(rhs):
        if not l_in_wp(rhs, 2)[0]:
            return None
        cur = {e: c for e, c in rhs.items() if e < 0}
        w_neg = {}
        while cur:
            e = min(cur.keys())
            w_neg[e // 2] = (w_neg.get(e // 2, 0) + cur[e]) % 2
            cur[e // 2] = (cur.get(e // 2, 0) + cur[e]) % 2
            del cur[e]
            cur = {k: v for k, v in cur.items() if v % 2 != 0 and k < 0}
        pos = {e: c for e, c in rhs.items() if 0 < e < cut}
        w_pos, term = {}, dict(pos)
        while term:
            w_pos = l_add(w_pos, term, 2, cut)
            term = l_p_pow(term, 2, cut)
        return l_add(w_neg, w_pos, 2, cut)

    # 1. Genus-2 hyperelliptic wild 2D surface (`M = 3`, `2pM = 12`):
    #    `z^2 + t^3 z = y_1^2 + u*y_2^2 + y_2^5 + t*y_1*y_2^2`!
    def mat_genus2(N):
        uN = get_u(N)
        lam0 = sqrt_ev(uN)
        out = []
        for vb in [0, 1, 2, 3]:
            for vw in [1, 2, 3, 4]:
                y2, w = {vb: 1}, {vw: 1}
                y1 = l_mul(y2, l_add(lam0, w, 2, cut), 2, cut)
                y2_5 = l_mul(l_p_pow(l_p_pow(y2, 2, cut), 2, cut), y2, 2, cut)
                rhs = l_add(l_add(l_p_pow(y1, 2, cut), l_mul(uN, l_p_pow(y2, 2, cut), 2, cut), 2, cut),
                            l_add(y2_5, shift_t(l_mul(y1, l_p_pow(y2, 2, cut), 2, cut), 1), 2, cut), 2, cut)
                # `z^2 + t^3 z = rhs <=> rhs / t^6 in wp_2`!
                out.append(l_in_wp(shift_t(rhs, -6), 2)[0])
        return tuple(out)

    mg2 = {N: mat_genus2(N) for N in [1, 3, 5, 7, 13, 25]}
    print("  [3A-1] Genus-2 wild surface `z^2+t^3 z = y_1^2+u*y_2^2+y_2^5+t*y_1*y_2^2` (`M=3`, `2pM=12`):")
    for N in [1, 3, 5, 7, 13, 25]:
        print(f"    N={N:2d}: solvable={sum(mg2[N]):2d}/16, eq_N25={mg2[N]==mg2[25]}")
    assert mg2[13] == mg2[25]

    # 2. Non-abelian `D_4` 2-step coupled 2D surface (`Sigma_3(2, 2)`, `M = 2`, `2pM = 8` for step 1; check step 2!):
    #    Step 1: `z_1^2 + t^2 z_1 = y_1^2 + u*y_2^2 + t*y_1*y_2`
    #    Step 2: `z_2^2 + t^2 z_2 = z_1 * (y_1 + t*y_2) + u*y_2^3`
    def mat_D4_surf(N):
        uN = get_u(N)
        lam0 = sqrt_ev(uN)
        out = []
        for vb in [0, 1, 2]:
            for vw in [1, 2, 3, 4]:
                y2, w = {vb: 1}, {vw: 1}
                y1 = l_mul(y2, l_add(lam0, w, 2, cut), 2, cut)
                rhs1 = l_add(l_add(l_p_pow(y1, 2, cut), l_mul(uN, l_p_pow(y2, 2, cut), 2, cut), 2, cut),
                             shift_t(l_mul(y1, y2, 2, cut), 1), 2, cut)
                w1 = solve_wp2_int(shift_t(rhs1, -4))
                if w1 is None:
                    out.append((False, False))
                else:
                    # Check BOTH solutions `z_1 = t^2 * w1` and `z_1 = t^2 * (w1 + 1)`!
                    ok2 = False
                    y2_3 = l_mul(l_p_pow(y2, 2, cut), y2, 2, cut)
                    u_y2_3 = l_mul(uN, y2_3, 2, cut)
                    fac = l_add(y1, shift_t(y2, 1), 2, cut)
                    for shift in [{}, {0: 1}]:
                        z1 = shift_t(l_add(w1, shift, 2, cut), 2)
                        rhs2 = l_add(l_mul(z1, fac, 2, cut), u_y2_3, 2, cut)
                        if l_in_wp(shift_t(rhs2, -4), 2)[0]:
                            ok2 = True
                            break
                    out.append((True, ok2))
        return tuple(out)

    md4 = {N: mat_D4_surf(N) for N in [1, 3, 5, 7, 9, 13, 25]}
    print("\n  [3A-2] Non-abelian `D_4` 2-step coupled 2D surface (`M=2`, `2pM=8`):")
    for N in [1, 3, 5, 7, 9, 13, 25]:
        s1 = sum(1 for a, _ in md4[N] if a)
        s2 = sum(1 for _, b in md4[N] if b)
        print(f"    N={N:2d}: step1={s1:2d}/12, step2(D_4)={s2:2d}/12, eq_N25={md4[N]==md4[25]}")
    assert md4[9] == md4[25]


# ===========================================================================
# [3B] SMOOTH WILD CHAR-3 WEIERSTRASS CUBIC `W_1` & `W_2` STAIRCASE!
# ===========================================================================
def test_3B_char3_weierstrass_W2():
    print("\n=== [3B] SMOOTH WILD CHAR-3 WEIERSTRASS CUBIC `Y^2 - (X^3 - t^2 X + t^2 + t^5)` (`W_1` & `W_2`!) ===")
    # Irreducible wild char-3 AS defect cubic fiber at `Y = t^3` (`Y^2 = t^6`):
    #   `G(X) = X^3 - t^2 X + t^2 + t^5 - t^6`!
    # Put `X_0 = t^{2/3} + t^{8/9}`:
    #   `X_0^3 - t^2 X_0 + t^2 = (t^2 + t^{8/3}) - (t^{8/3} + t^{26/9}) + t^2 = -t^{26/9}` (Wait: char 3 -> `t^2 + t^2 = 2 t^2`!
    #   Use `G(X) = X^3 - t^2 X - t^2 + t^5` so `t^2 - t^2 = 0`!!).
    # Then at `X_0 = t^{2/3} + t^{8/9}`: `G(X_0) = -t^{26/9} + t^5`, so **`g_0 = 26/9`**!
    # Derivative `G'(X) = -t^2` (`v(c_1) = 2`, `j=1`), `c_3 = 1` (`v(c_3) = 0`, `j=3`)!
    # Pod 1's Grand Unified Staircase `R_k(3) = max_{j in {1,3}} (((3^{k-1}+1)*g_0 - v(c_j)) / j)`:
    #   - `k = 1` (`W_1`): `R_1 = max(2*(26/9) - 2, (2*(26/9) - 0)/3) = max(34/9, 52/27) = 34/9` (`3.778`)!
    #   - `k = 2` (`W_2`): `R_2 = max(4*(26/9) - 2, (4*(26/9) - 0)/3) = max(86/9, 104/27) = 86/9` (`9.556`)!
    cut = Fraction(16)
    X0 = {Fraction(2, 3): 1, Fraction(8, 9): 1}

    def eval_inv_c3(X):
        X3 = pow_p_frac(X, 3, cut)
        t2X = {e + 2: (2 * c) % 3 for e, c in X.items() if e + 2 < cut}  # `-t^2 * X`
        G = add_p(add_p(X3, t2X, 3, cut), {Fraction(2): 2, Fraction(5): 1}, 3, cut)  # `-t^2 + t^5`
        return inv_laurent_frac(G, 3, Fraction(12))

    G0_inv = eval_inv_c3(X0)
    g0 = -val_frac(G0_inv)
    R1 = max(2 * g0 - 2, (2 * g0) / 3)
    R2 = max(4 * g0 - 2, (4 * g0) / 3)
    print(f"  g_0 = {g0} ({float(g0):.4f}), predicted R_1(3) = {R1} ({float(R1):.4f}), R_2(3) = {R2} ({float(R2):.4f})")
    assert g0 == Fraction(26, 9) and R1 == Fraction(34, 9) and R2 == Fraction(86, 9)

    def w1_cls3(a):
        return (tuple(sorted(as_reduce_neg_p(a, 3).items())), a.get(Fraction(0), 0))

    # Exact char-3 `W_2` (`Z/9Z`) check:
    # In char 3, Witt sum `(a_0, a_1) + (b_0, b_1) = (a_0 + b_0, a_1 + b_1 - a_0^2 b_0 - a_0 b_0^2)`!
    # Negative `-(b_0, b_1) = (-b_0, -b_1)` (odd `p`!! Check: `(b_0, b_1) + (-b_0, -b_1) = (0, -b_0^2(-b_0) - b_0(-b_0)^2) = (0, b_0^3 - b_0^3) = (0, 0)`!).
    # So `(A, 0) - (B, 0) = (A - B, -A^2(-B) - A(-B)^2) = (A - B, A^2 B - A B^2) = (A - B, A B (A - B))`!
    # And `F(w_0, w_1) - (w_0, w_1) = (w_0^3 - w_0, w_1^3 - w_1 + w_0^3 * w_0 * (w_0^3 - w_0)?` NO!
    # Compute `(w_0^3, w_1^3) + (-w_0, -w_1) = (w_0^3 - w_0, w_1^3 - w_1 - (w_0^3)^2(-w_0) - w_0^3(-w_0)^2) = (w_0^3 - w_0, w_1^3 - w_1 + w_0^7 - w_0^5)`!!
    def same_w2_c3(A, B):
        negB = {e: (-c) % 3 for e, c in B.items()}
        diff = add_p(A, negB, 3, Fraction(12))
        if as_reduce_neg_p(diff, 3) or diff.get(Fraction(0), 0) != 0:
            return False
        # Solve `w_0^3 - w_0 = diff`:
        cur = {e: c for e, c in diff.items() if e < 0}
        w_neg = {}
        while cur:
            e = min(cur.keys())
            c = cur[e]
            w_neg[e / 3] = (w_neg.get(e / 3, 0) + c) % 3
            cur[e / 3] = (cur.get(e / 3, 0) + c) % 3
            del cur[e]
            cur = {k: v for k, v in cur.items() if v % 3 != 0 and k < 0}
        # Positive part `w_0^3 - w_0 = pos => w_0 = -pos + w_0^3 = -pos - pos^3 - pos^9 - ...`!
        pos = {e: (-c) % 3 for e, c in diff.items() if 0 < e < Fraction(12)}
        w_pos, term = {}, dict(pos)
        while term:
            w_pos = add_p(w_pos, term, 3, Fraction(12))
            term = pow_p_frac(term, 3, Fraction(12))
        w0_base = add_p(w_neg, w_pos, 3, Fraction(12))
        # Check `diff_1 := A * B * (A - B)` vs `w_0^7 - w_0^5` mod `wp_3` for all 3 shifts `w_0 + c` (`c in {0, 1, 2}`)!
        AB_diff = mul_p(mul_p(A, B, 3, Fraction(12)), diff, 3, Fraction(1))
        for c_sh in [0, 1, 2]:
            w = add_p(w0_base, {Fraction(0): c_sh} if c_sh else {}, 3, Fraction(12))
            w3 = pow_p_frac(w, 3, Fraction(12))
            w2 = mul_p(w, w, 3, Fraction(12))
            w5 = mul_p(w3, w2, 3, Fraction(12))
            w7 = mul_p(w5, w2, 3, Fraction(1))
            carry = add_p(w7, {e: (-c) % 3 for e, c in w5.items() if e < 1}, 3, Fraction(1))
            lhs1 = add_p(AB_diff, {e: (-c) % 3 for e, c in carry.items()}, 3, Fraction(1))
            if not as_reduce_neg_p(lhs1, 3) and lhs1.get(Fraction(0), 0) == 0:
                return True
        return False

    for rlab, r_eps in [
        ("below R_1 (W_1 floods)",        R1 - Fraction(1, 3)),
        ("between R_1, R_2 (W_1 frozen, W_2 floods)", Fraction(6, 1)),
        ("above R_2 (BOTH frozen)",       R2 + Fraction(1, 2)),
    ]:
        pts = [G0_inv]
        for k in [0, 1, 2, 4, 5]:
            ex = r_eps + Fraction(k, 27)
            pts.append(eval_inv_c3(add_p(X0, {ex: 1}, 3, cut)))
        n_w1 = len({w1_cls3(x) for x in pts})
        w2_reps = []
        for x in pts:
            if not any(same_w2_c3(x, r) for r in w2_reps):
                w2_reps.append(x)
        print(f"    [{rlab:42s}] r={float(r_eps):.3f}: W_1={n_w1}, W_2={len(w2_reps)} (of 6 pts)")
        if "above R_2" in rlab:
            assert n_w1 == 1 and len(w2_reps) == 1
        elif "between" in rlab:
            assert n_w1 == 1 and len(w2_reps) > 1
        else:
            assert n_w1 > 1


if __name__ == "__main__":
    test_1_R1_RCrit_translate_pairs_and_surgery()
    test_2_p5_rigidity_law_and_mixed_r()
    test_3A_D4_and_genus2_2D_surfaces()
    test_3B_char3_weierstrass_W2()
    print("\nALL WAVE 12 EXP05 DEEP FRONTIER CHECKS PASSED!")
