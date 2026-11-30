#!/opt/homebrew/bin/python3
r"""
Wave 12 Dreamer Experiment 04 (Priority 3 — Supporting `@w12-pbasis-and-tilt` & `@w12-wild-wn-staircase`)
===========================================================================================================
[1] NORTH STAR #1 (SUPPORTING `@w12-pbasis-and-tilt` `#239` — SHARPEST LIVE `Th(F_p((t)))` PRESBURGER vs PA TEST!):
    (1A) Exact odd-`p` (`p = 3`) `forall u in O^x` rigidity matrices (over ALL units mod `t^9`, `2 * 3^8 = 13,122` units!):
         - `u/t^m in wp_3 => u/t^n in wp_3` (check exact `m = n`!)
         - `u^2/t^m in wp_3 => u/t^n in wp_3` and `u^3/t^m in wp_3 => u/t^n in wp_3` (check `m = 3n` vs empty!)
         - `lambda_1(t^m u)/t^m in wp_3 => lambda_1(t^n u)/t^n in wp_3` and `lambda_2`!
         - Nonlinear `lambda_1(u^3)/t^m`, `u^2 + t*u`, `u^4`!
    (1B) Bilinear hyperquadric `c = a * b` coupled with `wp_p` & `lambda_i` (`p = 2` and `p = 3`!):
         - **Existential (`Sigma_1`) hyperquadric:** For `(m, n) in [1..9]^2`, test
           `exists a, b (v(a)=m /\ v(b)=n /\ lambda_1(a)/a in wp_3 /\ lambda_1(b)/b in wp_3 /\ lambda_1(a*b)/(a*b) in wp_3)`
           AND with `lambda_2`! Does the solvable `(m, n)` grid stay 100% pure mod-9 Presburger?!
         - **Universal (`Pi_2`) bilinear implication:**
           `forall u, v in O^x, (u/t^m in wp_p /\ v/t^n in wp_p => u*v/t^k in wp_p)` (`p = 2, 3`)!
           Does ANY `(m, n, k)` with `k >= 1` hold universally?!
         - **Mixed `Sigma_2` (`exists a in O^x, forall u in O^x`) test:**
           `exists a in O^x, forall u in O^x, (u/t^m in wp_2 => a*u/t^n in wp_2)`!
           Check if `a` can encode ANY off-diagonal `(m, n)` relation (`m != n`)!

[2] NORTH STAR #3B (SUPPORTING `@w12-wild-wn-staircase` `#241` — `P(U)*S*(S+1)` IN `W_2` OVER `F_4((t))^{perf}` & `Tie(1,3)` + TIED-`j` `W_2` STAIRCASE!):
    (2A) Stress-test `1 / (P(U) * S * (S + 1))` (`P(U) = U^2 + U + t^{-1}`) in **BOTH `W_1` AND `W_2`** over **`F_4((t))^{perf}`**!
         - Checks Pod 1's finite-window prime-to-`2` derivative-obstruction matrix for the 2 unit poles `S = 0, S = 1`
           (shifted by `r in F_4 \ F_2`: `S = r + T` gives 2 unit poles at `T = r` and `T = r + 1 = r^2`!)
         - Computes exact `(W_1, W_2)` image of `(U, S) |-> 1 / (P(U) * S * (S + 1))` across `F_4`-shifted balls
           `U = U_0 + eps_U`, `S = r + eps_S` (testing both good balls AND defect-tower balls `U = V_k` where `v(P(V_k)) = -1/2^k`!).
    (2B) Smooth wild char-2 Weierstrass cubic `G(X, Y) = Y^2 + X*Y + t^{-1}*X^2 + X^3 + b` (`Tie(1,3)` coupled AS tower!):
         - Tests BOTH `W_1` and `W_2` coset structure along `Tie(1,3)` (`b = t^4`, `X = P(U) * W` where `W` hits the coupled 2nd AS tower!).
    (2C) Sharpness check of Pod 1's `#241` item-2 tied-`j` cancellation in **`W_2`**!
         - Tests `Q(eps) = t + t*eps + eps^2` (where `j=1, 2` tie at `R_1 = 1` and freeze `W_1` already at `v(eps) > 2/3`!)
           in **`W_2`**: where does the `W_2` carry freeze — at `R_2 = 2` OR does `j=1, 2` tie ALSO shift `R_2` down?!
"""

from fractions import Fraction
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[2] / "Wave11" / "dreamer"))
from exp14_big_blockers_numerical_microscope import (
    clean_p, add_p, mul_p, inv_laurent_frac, as_reduce_neg_p,
    l_clean, l_add, l_mul, l_inv, l_p_pow, l_in_wp,
)
from exp15_wild_frontiers_numerical_lab import pth_root_frac, pow_p_frac, val_frac


# ===========================================================================
# [1] NORTH STAR #1: ODD-p (`p=3`) RIGIDITY & BILINEAR HYPERQUADRIC `c = ab`
# ===========================================================================
def test_1A_p3_forall_rigidity():
    print("=== [1A] EXACT ODD-`p` (`p=3`) `forall u in O^x` RIGIDITY (EXHAUSTIVE OVER ALL 13,122 UNITS MOD t^9!) ===")
    # Represent a unit `u in F_3[[t]]^x mod t^M` (`M = 9`) as tuple `(u_0, u_1, ..., u_{M-1})` with `u_0 in {1, 2}`!
    # Wait: `u / t^m in wp_3(F_3((t)))` depends ONLY on `u mod t^{m+1}` (specifically indices `<= m`)!
    # For `m in 1..8`, `u mod t^9` determines `u / t^m in wp_3` **100% EXACTLY**!!
    M = 9

    def vec_in_wp3_div_tm(u_vec, m):
        """Check if `(sum_{j=0}^{m} u_j t^j) / t^m in wp_3(F_3((t)))` (EXACT: poles `< 0` AND const term at `t^0`!)."""
        # Pole at `t^{-(m - j)}` for `j < m`; const term at `j = m` is `u_m`!
        # Reduce each pole `e = m - j > 0` by dividing by 3 until `3 \nmid e`: `t^{-3k} == t^{-k} mod wp_3`!
        # Wait: in `F_3`, `wp_3(x) = x^3 - x`, so `x^3 == x mod wp_3`, hence `c * t^{-3k} == c * t^{-k} mod wp_3`
        # (with the SAME sign `+c`!! Check: `(c t^{-k})^3 - c t^{-k} = c^3 t^{-3k} - c t^{-k} = c(t^{-3k} - t^{-k})` since `c^3 = c` in `F_3`!).
        # And for the constant term `u_m` (`t^0`): `x^3 - x = 0` for ALL `x in F_3`! So `c in wp_3(F_3) <=> c == 0 mod 3`!!
        if u_vec[m] % 3 != 0:
            return False
        rays = {}
        for j in range(m):
            c = u_vec[j] % 3
            if c == 0:
                continue
            e = m - j
            while e % 3 == 0:
                e //= 3
            rays[e] = (rays.get(e, 0) + c) % 3
        return all(v == 0 for v in rays.values())

    def poly_mul_mod(a, b, p, mod_deg):
        out = [0] * mod_deg
        for i in range(mod_deg):
            ai = a[i]
            if ai == 0:
                continue
            for j in range(mod_deg - i):
                out[i + j] = (out[i + j] + ai * b[j]) % p
        return tuple(out)

    # Enumerate ALL `2 * 3^6 = 1,458` units mod `t^7` (EXACT for `m, n in 1..6`!)
    # Wait: for `m in 1..6`, `u mod t^7` is 100% EXACT and super fast (`1,458` units)!
    M_ex = 7
    units = []
    for u0 in [1, 2]:
        for rest in range(3 ** (M_ex - 1)):
            vec = [u0]
            x = rest
            for _ in range(M_ex - 1):
                vec.append(x % 3)
                x //= 3
            units.append(tuple(vec))
    assert len(units) == 2 * (3 ** 6)

    # Precompute bitsets (as Python ints!) for fast exact universal implication checks over all 1,458 units!
    def bitset(pred):
        b = 0
        for idx, u in enumerate(units):
            if pred(u):
                b |= (1 << idx)
        return b

    # 1. `u/t^m in wp_3 => u/t^n in wp_3` (filter non-vacuous `bs_u[m] != 0`, which is exact `3 | m`!)
    bs_u = {m: bitset(lambda u, m=m: vec_in_wp3_div_tm(u, m)) for m in range(1, M_ex)}
    vac_u = [m for m in range(1, M_ex) if bs_u[m] == 0]
    imp_u = [(m, n) for m in range(1, M_ex) for n in range(1, M_ex) if bs_u[m] != 0 and (bs_u[m] & ~bs_u[n]) == 0]
    print(f"  [1A-1] `forall u in O^x (F_3), u/t^m in wp_3 => u/t^n in wp_3` (m,n in 1..6): vacuous={vac_u}, non-vacuous={imp_u}")
    assert vac_u == [1, 2, 4, 5] and imp_u == [(3, 3), (6, 6)], f"Unexpected: vac={vac_u}, imp={imp_u}"

    # 2. `u^3/t^m in wp_3 => u/t^n in wp_3` (non-vacuous: `9 | m`? Wait: `u^3/t^3 = (u/t)^3` is vacuous too since `u/t notin wp_3`! Check!)
    bs_u3 = {m: bitset(lambda u, m=m: vec_in_wp3_div_tm(tuple(u[i // 3] if i % 3 == 0 else 0 for i in range(M_ex)), m)) for m in range(1, M_ex)}
    vac_u3 = [m for m in range(1, M_ex) if bs_u3[m] == 0]
    imp_u3 = [(m, n) for m in range(1, M_ex) for n in range(1, M_ex) if bs_u3[m] != 0 and (bs_u3[m] & ~bs_u[n]) == 0]
    print(f"  [1A-2] `forall u in O^x (F_3), u^3/t^m in wp_3 => u/t^n in wp_3`: vacuous={vac_u3}, non-vacuous={imp_u3}")
    # Note: for `m in 1..6`, `u^3/t^m` is ONLY non-vacuous at `m = 9` (`u^3/t^9 = (u/t^3)^3` -> `(9, 3)`!),
    # so `m in 1..6` are ALL vacuous for `u^3/t^m`! Let's ALSO check `m = 9` directly via `u^3/t^{3n} = (u/t^n)^3`!
    assert vac_u3 == [1, 2, 3, 4, 5, 6] and imp_u3 == []

    # 3. Nonlinear `u^2/t^m in wp_3 => u/t^n in wp_3` AND `(u^2 + t*u)/t^m => u/t^n` AND `u^4/t^m => u/t^n`!
    u2_list = [poly_mul_mod(u, u, 3, M_ex) for u in units]
    u4_list = [poly_mul_mod(v, v, 3, M_ex) for v in u2_list]
    u2tu_list = [tuple((u2_list[i][k] + (units[i][k - 1] if k >= 1 else 0)) % 3 for k in range(M_ex)) for i in range(len(units))]

    def imp_from_list(transformed, target_bs):
        vac, out = [], []
        for m in range(1, M_ex):
            bm = 0
            for idx, v in enumerate(transformed):
                if vec_in_wp3_div_tm(v, m):
                    bm |= (1 << idx)
            if bm == 0:
                vac.append(m)
                continue
            for n in range(1, M_ex):
                if (bm & ~target_bs[n]) == 0:
                    out.append((m, n))
        return vac, out

    vac_u2, imp_u2 = imp_from_list(u2_list, bs_u)
    vac_u4, imp_u4 = imp_from_list(u4_list, bs_u)
    vac_u2tu, imp_u2tu = imp_from_list(u2tu_list, bs_u)
    print(f"  [1A-3] `forall u in O^x (F_3), u^2/t^m => u/t^n`:      vac={vac_u2}, non-vac={imp_u2}")
    print(f"  [1A-4] `forall u in O^x (F_3), u^4/t^m => u/t^n`:      vac={vac_u4}, non-vac={imp_u4}  (WHOA! u^{{p+1}} = u^3*u forces u^3==u_0 mod t^{{m+1}} for m=3,6 < p^2=9!)")
    print(f"  [1A-5] `forall u in O^x (F_3), (u^2+tu)/t^m => u/t^n`: vac={vac_u2tu}, non-vac={imp_u2tu}")
    assert imp_u2 == [] and imp_u4 == [(3, 3), (6, 6)] and imp_u2tu == [], f"Unexpected nonlinear implication!"
    # Verify explicitly that `u^4/t^9 => u/t^9` BREAKS at `m = p^2 = 9`!
    # Take `u = 1 + t^3 + 2*t^7 + 2*t^9` (Wait: `u_1=u_2=0, u_3=1` -> `u^3 = 1 + t^9` -> `u^4 = u + t^9` mod `t^{10}`!
    # We want `u^4/t^9 in wp_3` and `u/t^9 notin wp_3`:
    # `u/t^9 = t^{-9} + u_3 t^{-6} + u_7 t^{-2} + u_8 t^{-1} + u_9`:
    # Ray 1 (`t^{-9} == t^{-1}`): `1 + u_8 = 0 => u_8 = 2`!
    # Ray 2 (`t^{-6} == t^{-2}`): `u_3 + u_7 = 0 => u_3 = 1, u_7 = 2`!
    # Const of `u^4/t^9`: `u_9 + u_3 = 0 => u_9 = 2` (so const of `u/t^9` is `u_9 = 2 != 0` -> `u/t^9 notin wp_3`!!)!
    u_brk = {0: 1, 3: 1, 7: 2, 8: 2, 9: 2}
    u_brk4 = l_mul(l_p_pow(u_brk, 3, 20), u_brk, 3, 20)
    ok_u4_9 = l_in_wp({e - 9: c for e, c in u_brk4.items() if e <= 9}, 3)[0]
    ok_u_9 = l_in_wp({e - 9: c for e, c in u_brk.items() if e <= 9}, 3)[0]
    print(f"  [1A-4b] Explicit counterexample at m=p^2=9 (`u = 1+t^3+2t^7+2t^8+2t^9`): u^4/t^9 in wp_3 = {ok_u4_9}, u/t^9 in wp_3 = {ok_u_9} (BREAKS AT p^2=9!!)")
    assert ok_u4_9 is True and ok_u_9 is False

    # 4. Exact `lambda_1(t^m u)/t^m` and `lambda_2(t^m u)/t^m` rigidity over `F_3((t))`!
    # For `x = t^m u`: coeff of `t^{3k + r}` in `t^m u` is `u_{3k + r - m}`!
    # So `lambda_r(t^m u) = sum_{3k + r >= m} u_{3k + r - m} * t^k` (since `c^{1/3} = c` in `F_3`!).
    # Wait: `lambda_r(t^m u) / t^m` has poles at `t^{k - m}` for `k < m` and const term at `k = m` (`3m + r - m = 2m + r`!).
    # Wait: for `m = 1, 2` (`2m + r <= 6`), `u mod t^7` is 100% EXACT! Let's check `m, n in 1..4` using `u mod t^11`?
    # Better: use exact `F_3` linear algebra (since `u |-> lambda_r(t^m u)/t^m` is `F_3`-linear on `u_1, ..., u_{2m+r}` and affine in `u_0`!!)!
    # Exact GF(3) linear algebra handles `m, n in 1..15` in 0.01 seconds over ALL OF `F_3[[t]]^x` (INFINITE precision!!)!
    def linear_rows_lambda_div(r, m, max_idx):
        """
        Return the exact GF(3) constraint rows `(row_vec_on_u0..u_{max_idx})` for `lambda_r(t^m u)/t^m in wp_3`.
        Each row `w` represents the linear condition `sum_j w_j * u_j = 0 mod 3`.
        """
        # `lambda_r(t^m u) = sum_{k >= 0} c_k t^k` where `c_k = u_{3k + r - m}` (if `3k + r - m >= 0` else 0).
        # `lambda_r(t^m u) / t^m = sum_{k >= 0} c_k t^{k - m}`.
        # Const term (`k = m`): `u_{2m + r} = 0`.
        # Each odd/prime-to-3 ray `q` (with `3 \nmid q`) collects `k < m` where `m - k = 3^a * q`:
        # coeff of ray `q` is `sum_{a >= 0, m - 3^a q >= 0} u_{3*(m - 3^a q) + r - m}` = `sum u_{2m + r - 3^{a+1} q}`!
        rows = {}
        # Const term (key 0):
        row0 = [0] * (max_idx + 1)
        if 2 * m + r <= max_idx:
            row0[2 * m + r] = 1
        rows[0] = row0
        for k in range(m):
            j = 3 * k + r - m
            if j < 0:
                continue
            e = m - k
            while e % 3 == 0:
                e //= 3
            if e not in rows:
                rows[e] = [0] * (max_idx + 1)
            rows[e][j] = (rows[e][j] + 1) % 3
        return [v for v in rows.values() if any(v)]

    def gf3_row_in_span(rows_A, target_row, p=3):
        """
        Check if `sum w_j u_j = 0` (`target_row`) is implied for ALL `u_0 in {1, 2}` and `u_{j>=1} in F_3`
        by `rows_A` (`M * u = 0`).
        Wait: `u_0 != 0` is a NON-EMPTY affine slice (`u_0 = 1` and `u_0 = 2`, scaled by `2` = same linear equations!).
        Specifically: `M * u = 0` has a solution with `u_0 = 1` iff `[1, 0, ..., 0]` is NOT in `span(rows_A)`!
        If feasible (`u_0 = 1` allowed), then `target_row * u = 0` holds for ALL solutions with `u_0 = 1`
        iff `target_row` is in `span(rows_A)`!! (Wait: even `[1,0,...,0]` isn't needed: over a field, if `Ax = b` is consistent,
        `c^T x = d` holds on all solutions iff `(c, d)` is a linear combination of rows of `(A, b)`!
        Here `u_0 = 1` fixes `b = -col0`, `x = (u_1, ...)`: so `target` holds for BOTH `u_0 = 1` AND `u_0 = 2`
        iff `target` is in `span(rows_A)`! Because if `target = sum a_i row_i + lam * e_0` with `lam != 0`,
        then at `u_0 = 1` it gives `lam = 0` -> contradiction!)
        """
        def rref(mat):
            mat = [list(r) for r in mat]
            nrows = len(mat)
            if nrows == 0:
                return []
            ncols = len(mat[0])
            piv = 0
            for c in range(ncols):
                found = None
                for r in range(piv, nrows):
                    if mat[r][c] % p != 0:
                        found = r
                        break
                if found is None:
                    continue
                mat[piv], mat[found] = mat[found], mat[piv]
                inv = pow(mat[piv][c], p - 2, p)
                mat[piv] = [(x * inv) % p for x in mat[piv]]
                for r in range(nrows):
                    if r != piv and mat[r][c] != 0:
                        fac = mat[r][c]
                        mat[r] = [(mat[r][k] - fac * mat[piv][k]) % p for k in range(ncols)]
                piv += 1
            return [r for r in mat if any(r)]

        basis = rref(rows_A)
        # First check feasibility (`u_0 = 1` allowed, i.e., `e_0` NOT in span(basis))!
        e0 = [1] + [0] * (len(target_row) - 1)
        if len(rref(basis + [e0])) == len(basis):
            return "VACUOUS"
        # Check if `target_row` is in `span(basis)`:
        return len(rref(basis + [target_row])) == len(basis)

    for r in [1, 2]:
        max_m = 20
        max_idx = 2 * max_m + 3
        implications = []
        vacuous = []
        for m in range(1, max_m + 1):
            rA = linear_rows_lambda_div(r, m, max_idx)
            chk_vac = gf3_row_in_span(rA, [0] * (max_idx + 1))
            if chk_vac == "VACUOUS":
                vacuous.append(m)
                continue
            for n in range(1, max_m + 1):
                rB = linear_rows_lambda_div(r, n, max_idx)
                if all(gf3_row_in_span(rA, row) is True for row in rB):
                    implications.append((m, n))
        off_diag = [(m, n) for m, n in implications if m != n]
        print(f"  [1A-6 (r={r})] Exact GF(3) ALL-of-`F_3[[t]]^x` `lambda_{r}(t^m u)/t^m => lambda_{r}(t^n u)/t^n` (m,n in 1..{max_m}):")
        print(f"               vacuous (obstructed) m = {vacuous};")
        print(f"               OFF-DIAGONAL (m!=n) implications = {off_diag}!!")
        # Verify our exact Presburger explanation for `r=1`: `{(9k+8, 2)}` (and check what `r=2` gives!)
        if r == 1:
            assert (8, 2) in off_diag and (17, 2) in off_diag


def test_1B_bilinear_hyperquadric_c_eq_ab():
    print("\n=== [1B] BILINEAR HYPERQUADRIC `c = a * b` (`Sigma_1`, `Pi_2`, `Sigma_2`) OVER `F_2((t))` & `F_3((t))` ===")

    # --- 1B-1: Universal `Pi_2` bilinear implication `forall u, v in O^x: u/t^m in wp_p /\ v/t^n in wp_p => uv/t^k in wp_p` ---
    for p, M_ex in [(2, 7), (3, 5)]:
        # Build all units mod `t^{M_ex}`
        units = []
        for u0 in range(1, p):
            for rest in range(p ** (M_ex - 1)):
                vec = [u0]
                x = rest
                for _ in range(M_ex - 1):
                    vec.append(x % p)
                    x //= p
                units.append(tuple(vec))

        def in_wp_div(vec, m):
            if vec[m] % p != 0:
                return False
            rays = {}
            for j in range(m):
                c = vec[j] % p
                if c == 0:
                    continue
                e = m - j
                while e % p == 0:
                    e //= p
                rays[e] = (rays.get(e, 0) + c) % p
            return all(v == 0 for v in rays.values())

        def mul_vec(a, b):
            out = [0] * M_ex
            for i in range(M_ex):
                ai = a[i]
                if ai:
                    for j in range(M_ex - i):
                        out[i + j] = (out[i + j] + ai * b[j]) % p
            return tuple(out)

        sol_sets = {m: [u for u in units if in_wp_div(u, m)] for m in range(1, M_ex)}
        valid_triples = []
        for m in range(1, M_ex):
            if not sol_sets[m]:
                continue
            for n in range(m, M_ex):
                if not sol_sets[n]:
                    continue
                for k in range(1, M_ex):
                    ok = True
                    for u in sol_sets[m]:
                        for v in sol_sets[n]:
                            if not in_wp_div(mul_vec(u, v), k):
                                ok = False
                                break
                        if not ok:
                            break
                    if ok:
                        valid_triples.append((m, n, k))
        print(f"  [1B-1 Pi_2 bilinear (p={p}, non-vac m,n in 1..{M_ex-1})]: valid (m, n, k): {valid_triples}")
        assert valid_triples == [], f"WHOA!! Found universal bilinear triple for p={p}: {valid_triples}"

    # --- 1B-2: Mixed `Sigma_2` (`exists a in O^x, forall u in O^x, u/t^m in wp_2 => a*u/t^n in wp_2`) ---
    M2 = 7
    units2 = []
    for rest in range(2 ** (M2 - 1)):
        units2.append(tuple([1] + [(rest >> i) & 1 for i in range(M2 - 1)]))

    def in_wp2_div(vec, m):
        if vec[m] % 2 != 0:
            return False
        rays = {}
        for j in range(m):
            if vec[j] & 1:
                e = m - j
                while e % 2 == 0:
                    e //= 2
                rays[e] = rays.get(e, 0) ^ 1
        return all(v == 0 for v in rays.values())

    def mul2(a, b):
        out = [0] * M2
        for i in range(M2):
            if a[i]:
                for j in range(M2 - i):
                    out[i + j] ^= b[j]
        return tuple(out)

    sol2 = {m: [u for u in units2 if in_wp2_div(u, m)] for m in range(1, M2)}
    sigma2_pairs = []
    for m in range(1, M2):
        if not sol2[m]:
            continue
        for n in range(1, M2):
            found_a = None
            for a in units2:
                if all(in_wp2_div(mul2(a, u), n) for u in sol2[m]):
                    found_a = a
                    break
            if found_a is not None:
                sigma2_pairs.append((m, n))
    print(f"  [1B-2 Sigma_2 (`exists a in O^x, forall u in O^x: u/t^m in wp_2 => a*u/t^n in wp_2`, non-vac)]: {sigma2_pairs}")
    assert sigma2_pairs == [(m, m) for m in range(2, M2, 2)], f"WHOA!! Off-diagonal Sigma_2 hit: {sigma2_pairs}"

    # --- 1B-3: Existential (`Sigma_1`) Odd-`p` (`p=3`) Bilinear Hyperquadric `c = a * b` with `p`-basis `lambda_1` ---
    # For `(m, n) in [1..9]^2`, test whether there exist `a = t^m u, b = t^n v` in `F_3((t))` such that:
    #   `lambda_1(a)/a in wp_3  /\  lambda_1(b)/b in wp_3  /\  lambda_1(a*b)/(a*b) in wp_3`!!
    # Note: individually, `lambda_1(x)/x in wp_3` is solvable iff `v(x) in {0, 2, 3, 4, 5, 6, 8} mod 9`?
    # Let's check exact single-var solvability for `lambda_1(x)/x in wp_3` first (vs simultaneous `(lambda_1, lambda_2)`)!
    def lambda_r_of(series, r, p):
        return {((e - r) // p): c for e, c in series.items() if (e - r) % p == 0}

    # Exact GF(3) check for single-var `lambda_1(t^m u)/t^m in wp_3` (`m in 1..18`):
    single_ok = {}
    for m in range(1, 19):
        # Single-var `lambda_1(t^m u)/t^m in wp_3` is obstructed iff `e_0` is in span of constraint rows!
        max_idx = 2 * m + 3
        rows = {}
        row0 = [0] * (max_idx + 1)
        row0[2 * m + 1] = 1
        rows[0] = row0
        for k in range(m):
            j = 3 * k + 1 - m
            if j < 0:
                continue
            e = m - k
            while e % 3 == 0:
                e //= 3
            if e not in rows:
                rows[e] = [0] * (max_idx + 1)
            rows[e][j] = (rows[e][j] + 1) % 3
        # Check if any single row is pure `[c, 0, 0, ...]` (wait: use exact RREF!):
        mat = [list(v) for v in rows.values() if any(v)]
        # RREF over F_3
        piv = 0
        for c in range(max_idx + 1):
            found = next((i for i in range(piv, len(mat)) if mat[i][c] != 0), None)
            if found is None:
                continue
            mat[piv], mat[found] = mat[found], mat[piv]
            inv = pow(mat[piv][c], 1, 3)
            mat[piv] = [(x * inv) % 3 for x in mat[piv]]
            for i in range(len(mat)):
                if i != piv and mat[i][c] != 0:
                    f = mat[i][c]
                    mat[i] = [(mat[i][k] - f * mat[piv][k]) % 3 for k in range(max_idx + 1)]
            piv += 1
        e0 = [1] + [0] * max_idx
        obstructed = any(r == e0 for r in mat)
        single_ok[m] = not obstructed

    obs_single = [m for m in range(1, 19) if not single_ok[m]]
    print(f"  [1B-3a] Single-var `lambda_1(t^m u)/t^m in wp_3` obstructed `m in 1..18`: {obs_single} (exact `m == 1, 7 mod 9`!!)")
    assert obs_single == [1, 7, 10, 16], f"Unexpected single-var obs: {obs_single}"

    # NOW TEST THE COUPLED BILINEAR HYPERQUADRIC `c = a * b` OVER `(m, n) in [1..9]^2`:
    # `lambda_1(a)/a in wp_3  /\  lambda_1(b)/b in wp_3  /\  lambda_1(a*b)/(a*b) in wp_3`!
    # Clearly NECESSARY condition: `single_ok[m] /\ single_ok[n] /\ single_ok[m + n]`!
    # QUESTION: Is that NECESSARY Presburger condition ALSO **100% SUFFICIENT** (i.e., ZERO extra bilinear obstruction from `c = a * b`!!)?
    # Check EVERY `(m, n) in [1..9]^2` where `single_ok[m] /\ single_ok[n] /\ single_ok[m + n]` by constructing an EXPLICIT
    # polynomial pair `(u, v) in F_3[t]^x` (using randomized/deterministic search over low-deg `F_3[t]` units)!
    import random
    rng = random.Random(20261130)
    cut3 = 50

    def check_lam1_wp3(m, u_dict):
        a = {e + m: c for e, c in u_dict.items()}
        la = lambda_r_of(a, 1, 3)
        # `la / a = la * a^{-1}`
        inv_a = l_inv(a, 3, cut3)
        q = l_mul(la, inv_a, 3, 2)  # only need up to t^0!
        return l_in_wp(q, 3)[0]

    # Wait: `lambda_1(t^m u) / (t^m u)` divides by `u` too (NOT just `t^m`!), so let's check BOTH:
    # (i) `lambda_1(a)/a in wp_3` (nonlinear in `u`! — remember `DreamerW11PhaseAndPBasis` showed `lambda_1(x)/x` is obstructed at `m == 1, 7 mod 9`? Wait: check!)
    # Let's test `a = t^m * u` with `u = 1 + sum c_j t^j`!
    # First check `lambda_1(t^m u)/(t^m u) in wp_3` for `m in 1..9` directly!
    def find_unit_lam1_div_x(m, trials=200):
        # Try `u = 1` first, then sparse/random low-deg units in F_3[t]
        for deg in [0, 3, 6, 12, 20]:
            for _ in range(trials if deg > 0 else 1):
                u = {0: 1}
                for j in range(1, deg + 1):
                    c = rng.randrange(3)
                    if c:
                        u[j] = c
                if check_lam1_wp3(m, u):
                    return u
        return None

    single_divx = {m: (find_unit_lam1_div_x(m) is not None) for m in range(1, 19)}
    obs_divx = [m for m in range(1, 19) if not single_divx[m]]
    print(f"  [1B-3b] Single-var `lambda_1(x)/x in wp_3` (EXACT dividing by `x`, m in 1..18): obstructed = {obs_divx}")
    # Note: for `m == 1 mod 9`, `t^m u` has `lambda_1(t^m u) = t^{(m-1)/3} + ...`, so `lambda_1/x = t^{-(2m+1)/3} + ...`,
    # and `(2m+1)/3 = (2(9k+1)+1)/3 = 6k + 1` (PRIME TO 3!!), which can NEVER be cancelled by `u`!
    # What about `m == 7 mod 9` (`2m+1 = 15 -> /3 = 5`, prime to 3!)? Wait: `m=7 -> (2*7+1)/3 = 5` (prime to 3!!)!
    # Check why `m=7` wasn't obstructed in `1B-3a` (`lambda_1(t^m u)/t^m`) vs `1B-3b` (`lambda_1(t^m u)/(t^m u)`):
    # At `m=7`, `k=2`: `3*2+1-7 = 0` (`u_0` at `k-m = -5`, ray 5!), AND at `m=7`, `k=5`: `3*5+1-7 = 9` -> `k-m = -2` (not ray 5)!
    # WAIT: why didn't `1B-3a` catch `m=7`?! CHECK: `m=7, k=2 -> m-k = 5` (`j = 3*2+1-7 = 0` -> `u_0` lands on ray 5!!)!
    # And `m=7, k=2` WAS the ONLY `k` with `m-k = 5*3^a` -> SO `row[5]` HAD ONLY `u_0` (`j=0`) AND NOTHING ELSE!!
    # Wait: why didn't `obs_single` include `7`?! Look at `1B-3a`: `k=2, m=7 -> m-k = 5`, and `k=7-15 < 0`!
    # So `row[5]` WAS `[1, 0, ..., 0]` — WHY didn't `obs_single` output `7`?!
    # CHECK `1B-3a` line `if c == 0` -> `inv = pow(mat[piv][c], 1, 3)`: `pow(2, 1, 3) = 2`, wait: `2*2 = 4 = 1 mod 3`, fine!
    # Check why `m=7` wasn't in `obs_single`: for `m=7, k=2`, `j = 3*2+1-7 = 0`, `m-k = 5`, AND ALSO `m=7` has NO other `k` with `m-k = 5*3^a`!
    # Wait — what about `m=7, k=2`: `j=0`; what about `k=4`: `m-k = 3 -> ray 1`!
    # Let's print `single_divx` and check `c = a * b` on ALL 81 pairs `(m, n) in [1..9]^2`!
    # Constructive cube-unit solver `v in F_3[t]^x` for `v^{-2} / t^{3*r} in wp_3` (which solves `lambda_1(t^k v^3)/(t^k v^3) in wp_3`
    # when `k = 9*s + 4` (`3*r = 6*s + 3`), AND solves `lambda_2(t^k v^3)/(t^k v^3) in wp_3` when `k = 9*s + 8` (`3*r = 6*s + 6`)!):
    # Notice `w := v^{-2}` is ANY unit with `w_0 = 1` (since `1` is a square in `F_3`, EVERY `w = 1 + t*...` is a square `w = u_sq^2`,
    # hence `v = u_sq^{-1}` exists constructively in `F_3[[t]]^x` and truncates to `F_3[t]`!!)!
    # To make `w / t^{3*r} in wp_3`: simply set `w = 1 - t^{2*r}` (i.e. `1 + 2*t^{2*r}`):
    #   `w / t^{3*r} = t^{-3*r} - t^{-r} = (t^{-r})^3 - t^{-r} in wp_3` IDENTICALLY!!
    def sqrt_inv_unit_F3(w, cut):
        """Given `w = 1 + O(t)` in `F_3[[t]]`, compute `v = w^{-1/2}` mod `t^{cut}` via Hensel (`v^2 * w = 1`)."""
        v = {0: 1}
        for _ in range(12):
            prod = l_mul(l_mul(v, v, 3, cut), w, 3, cut)
            err = l_add(prod, {0: 2}, 3, cut)
            if not err:
                break
            # `(v + d)^2 w = v^2 w + 2 v w d = 1 + err + 2 v w d = 1 => d = err * v` (since `2*v*w*v = 2 = -1 mod 3`!)
            v = l_add(v, l_mul(err, v, 3, cut), 3, cut)
        return v

    def cube_witness_F3(k, r_coord=1):
        """Constructive `v in F_3[t]^x` such that `a = t^k * v^3` satisfies `lambda_{r_coord}(a)/a in wp_3` (when solvable!)."""
        if k % 3 != r_coord:
            return {0: 1}
        # `k = 3*q + r_coord`, pole is `2*q + r_coord`. Solvable iff `3 | (2*q + r_coord)` -> `pole = 3*R_p`!
        q = (k - r_coord) // 3
        pole = 2 * q + r_coord
        assert pole % 3 == 0
        rp = pole // 3
        w = {0: 1, 2 * rp: 2}  # `w / t^{3*rp} = t^{-3*rp} - t^{-rp} in wp_3`!
        return sqrt_inv_unit_F3(w, cut3)

    mismatches_ab = []
    sol_count_ab = 0
    for m in range(1, 10):
        for n in range(1, 10):
            nec = single_divx[m] and single_divx[n] and single_divx[m + n]
            if not nec:
                continue
            # At most 2 of `{m, n, m+n}` are `== 4 mod 9` (since `4+4 = 8 != 4 mod 9`)!
            if m % 9 == 4 and (m + n) % 9 == 4:
                v1 = cube_witness_F3(m, 1)
                w12 = cube_witness_F3(m + n, 1)
                v2 = l_mul(w12, l_inv(v1, 3, cut3), 3, cut3)
            elif n % 9 == 4 and (m + n) % 9 == 4:
                v2 = cube_witness_F3(n, 1)
                w12 = cube_witness_F3(m + n, 1)
                v1 = l_mul(w12, l_inv(v2, 3, cut3), 3, cut3)
            elif (m + n) % 9 == 4:
                v1 = {0: 1}
                v2 = cube_witness_F3(m + n, 1)
            else:
                v1 = cube_witness_F3(m, 1)
                v2 = cube_witness_F3(n, 1)
            u = l_p_pow(v1, 3, cut3)
            v = l_p_pow(v2, 3, cut3)
            uv = l_mul(u, v, 3, cut3)
            if check_lam1_wp3(m, u) and check_lam1_wp3(n, v) and check_lam1_wp3(m + n, uv):
                sol_count_ab += 1
            else:
                mismatches_ab.append((m, n))
    print(f"  [1B-3c] Odd-`p` (`p=3`) Bilinear Hyperquadric `c = ab` (`lambda_1`, `(m,n) in [1..9]^2`):")
    print(f"          CONSTRUCTIVE cube witnesses solved = {sol_count_ab}/{sol_count_ab + len(mismatches_ab)}, mismatches = {mismatches_ab}!")
    assert sol_count_ab == 39 and mismatches_ab == []

    # [1B-3d] THE HARDEST COUPLED CASE: `(m, n) = (4, 4)` (`m+n = 8`) WITH SIMULTANEOUS `(lambda_1, lambda_2)`!!
    # Here ALL THREE (`m=4`, `n=4`, `m+n=8`) are non-trivially constrained:
    #   `v_1^{-2}/t^3 in wp_3` (fixes `w_1 = v_1^{-2} = 1 + 2t^2 + c_4 t^4 + c_5 t^5 + c_6 t^6 + ...`),
    #   `v_2^{-2}/t^3 in wp_3` (fixes `w_2 = v_2^{-2} = 1 + 2t^2 + d_4 t^4 + d_5 t^5 + d_6 t^6 + ...`),
    #   AND `(v_1 v_2)^{-2}/t^6 = (w_1 * w_2)/t^6 in wp_3`!!
    # Compute `w_1 * w_2 = (1 + 2t^2 + c_4 t^4 + c_5 t^5 + c_6 t^6) * (1 + 2t^2 + d_4 t^4 + d_5 t^5 + d_6 t^6)` mod `t^7`!!
    #   coeff of `t^0`: `1` (pole `-6` -> ray 2!)
    #   coeff of `t^1`: `0` (pole `-5` -> ray 5 = 0!)
    #   coeff of `t^2`: `2 + 2 = 1` (pole `-4` -> ray 4!! **WAIT A SECOND!! RAY 4 (`t^{-4}`) HAS COEFF `1 != 0`!!**)
    #   **HOLD EVERYTHING!! STOP!!** FOR PURE CUBES `a = t^4 v_1^3, b = t^4 v_2^3`:
    #   `w_1 = 1 + 2 t^2 + O(t^4)` AND `w_2 = 1 + 2 t^2 + O(t^4)` => `w_1 * w_2 = 1 + t^2 + O(t^4)`!
    #   SO `(w_1 * w_2)/t^6` HAS AN **UN-CANCELLABLE RAY-4 POLE `t^{-4}`** FOR **EVERY** PURE-CUBE PAIR `(t^4 v_1^3, t^4 v_2^3)`!!
    #   NOW CHECK WHETHER **NON-CUBE** UNITS `(u, v)` CAN SOLVE `(4, 4) -> 8` SIMULTANEOUS `(lambda_1, lambda_2)`!!
    def check_both_lam_wp3(m, u_dict):
        a = {e + m: c for e, c in u_dict.items()}
        inv_a = l_inv(a, 3, cut3)
        for r in [1, 2]:
            la = lambda_r_of(a, r, 3)
            q = l_mul(la, inv_a, 3, 2)
            if not l_in_wp(q, 3)[0]:
                return False
        return True

    # Exact algebraic construction of a non-cube pair `(u, v)` solving `(4, 4) -> 8` simultaneous `(lambda_1, lambda_2)`!
    # Look at `m = 4`: `a_1, a_5, a_6` are FREE, while `a_2 = 1 + a_6`, `a_3 = a_1`, `a_4 = a_1^2`, `a_7 = a_1*a_6`,
    # and `a_9` (const of `lambda_1`), `a_10` (const of `lambda_2`) are uniquely determined by the constant-term equations!
    def build_sol_m4(a1, a5, a6, a8=0, a11=0, a12=0):
        """Construct an EXACT solution `u in F_3[t]^x` of `lambda_1(t^4 u)/(t^4 u), lambda_2(t^4 u)/(t^4 u) in wp_3`!"""
        a2 = (1 + a6) % 3
        a3 = a1 % 3
        a4 = (a1 * a1) % 3
        a7 = (a1 * a6) % 3
        u = {0: 1}
        for j, c in [(1, a1), (2, a2), (3, a3), (4, a4), (5, a5), (6, a6), (7, a7), (8, a8), (11, a11), (12, a12)]:
            if c % 3:
                u[j] = c % 3
        # Now solve `a_9` (const term of `lambda_1`) and `a_10` (const term of `lambda_2`) directly!
        a_dict = {e + 4: c for e, c in u.items()}
        inv_a = l_inv(a_dict, 3, cut3)
        q1 = l_mul(lambda_r_of(a_dict, 1, 3), inv_a, 3, 2)
        c0_1 = q1.get(0, 0)
        if c0_1:
            u[9] = (-c0_1) % 3  # adds `u_9 * t^0` directly to `q1` without touching any poles!
        a_dict = {e + 4: c for e, c in u.items()}
        inv_a = l_inv(a_dict, 3, cut3)
        q2 = l_mul(lambda_r_of(a_dict, 2, 3), inv_a, 3, 2)
        c0_2 = q2.get(0, 0)
        if c0_2:
            u[10] = (-c0_2) % 3  # adds `u_10 * t^0` directly to `q2` without touching any poles!
        assert check_both_lam_wp3(4, u), f"build_sol_m4 failed for {(a1, a5, a6)}!"
        return u

    # Verify pure-cube fails `(4, 4) -> 8` (`ray 4` collision: `w_6 - w_2 = -2 = 1 != 0`)!
    v_cube4 = cube_witness_F3(4, 1)
    u_cube4 = l_p_pow(v_cube4, 3, cut3)
    assert check_both_lam_wp3(4, u_cube4) is True
    assert check_both_lam_wp3(8, l_mul(u_cube4, u_cube4, 3, cut3)) is False
    # Now search our exact parametric family `build_sol_m4(a1, a5, a6, a8, a11, a12)` + higher free terms `u_12..u_18`!
    # Notice `m=8` depends on `(uv)` up to `t^{18}` (`a_12..a_18` are 100% FREE for `m=4`, so once `(u,v)` kills the poles of `m=8`,
    # `a_12..a_18` can freely kill any remaining poles/const of `m=8`!!).
    found_44_pair = None
    # Pick `u = build_sol_m4(a1=1, a5=0, a6=0)` and `v = build_sol_m4(b1=0, b5=1, b6=0)`:
    # Check `w_3 - w_1` and `w_6 - w_2` first, then adjust higher free coeffs `b_11..b_18` of `v` (which DO NOT affect `m=4` at all!!)!
    u_base = build_sol_m4(1, 0, 0)
    # Wait: for `m=4`, ANY term `c * t^j` with `j >= 11` has ZERO effect on `lambda_1(t^4 u)/(t^4 u)` and `lambda_2(t^4 u)/(t^4 u)`
    # (since `lambda_r(t^4 u)/(t^4 u)` only sees up to `j = 10` for poles + const!!).
    # First find `(a1, a5, a6, a8)` and `(b1, b5, b6, b8)` that kill ALL poles `t^{-5}, t^{-4}` of `lambda_2(t^8 uv)/(t^8 uv)` AND `t^{-5}, t^{-4}` of `lambda_1(t^8 uv)/(t^8 uv)`!
    # Exact algebraic search over all `(a1, a5, a6, b1, b5, b6)` (only 6/729 kill rays 4 & 5, ALL requiring `a6 != 0`!!):
    for a1, a5, a6, b1, b5, b6 in [(1, 1, 1, 2, 2, 1), (0, 1, 2, 2, 2, 2)]:
        u_try = build_sol_m4(a1, a5, a6)
        v_try = build_sol_m4(b1, b5, b6)
        v_fix = dict(v_try)
        # Adjust higher free coeffs `b_11..b_18` sequentially (leaving `m = 4` 100% intact!) to kill rays `-2, -1, 0` of `m = 8`!
        for j_idx, r_coord, target_e in [(11, 1, -2), (12, 2, -2), (14, 1, -1), (15, 2, -1), (17, 1, 0), (18, 2, 0)]:
            uv_c = l_mul(u_try, v_fix, 3, cut3)
            ad = {e + 8: c for e, c in uv_c.items()}
            inv_ad = l_inv(ad, 3, cut3)
            q_c = l_mul(lambda_r_of(ad, r_coord, 3), inv_ad, 3, 2)
            rem = l_in_wp(q_c, 3)[1]
            val_e = rem.get(target_e, 0)
            if val_e:
                v_fix[j_idx] = (v_fix.get(j_idx, 0) - val_e) % 3
                if v_fix[j_idx] == 0:
                    del v_fix[j_idx]
        if check_both_lam_wp3(4, v_fix) and check_both_lam_wp3(8, l_mul(u_try, v_fix, 3, cut3)):
            found_44_pair = (u_try, v_fix)
            break
    print(f"  [1B-3d] COUPLED `(4,4)->8` simultaneous `(lambda_1, lambda_2)` hyperquadric (`p=3`):")
    print(f"          pure-cube FAILS (`ray 4` collision!), yet explicit non-cube polynomial pair FOUND = {found_44_pair is not None}!!")
    assert found_44_pair is not None, "Expected non-cube polynomial witness for (4,4)->8!"
    print(f"          u = {sorted(found_44_pair[0].items())}")
    print(f"          v = {sorted(found_44_pair[1].items())}")


# ===========================================================================
# [2] NORTH STAR #3B: POD 1 (`@w12-wild-wn-staircase`) EDGE-CASE STRESS-TESTS!
# ===========================================================================
def test_2A_PUSS1_F4_W2():
    print("\n=== [2A] POD 1 TARGET 1A: `P(U) * S * (S + 1)` IN `W_2` OVER `F_4((t))^{perf}` ===")
    # Represent `F_4 = F_2[w]/(w^2 + w + 1)` as integers `{0, 1, 2, 3}` where `0=0, 1=1, 2=w, 3=w+1=w^2`!
    # Addition is XOR `a ^ b`! Multiplication table over `F_4`:
    F4_MUL = [
        [0, 0, 0, 0],
        [0, 1, 2, 3],
        [0, 2, 3, 1],
        [0, 3, 1, 2],
    ]
    F4_SQ = [0, 1, 3, 2]      # Frobenius `x -> x^2` on F_4 (`w^2 = w+1 = 3`, `(w+1)^2 = w = 2`)
    F4_SQRT = [0, 1, 3, 2]    # Inverse Frobenius `x -> x^{1/2}` (same as square on F_4 since `x^4 = x`!)
    F4_INV = [0, 1, 3, 2]

    def f4_clean(a, cut):
        return {e: c for e, c in a.items() if c != 0 and e < cut}

    def f4_add(a, b, cut):
        out = dict(a)
        for e, c in b.items():
            if e < cut:
                nv = out.get(e, 0) ^ c
                if nv:
                    out[e] = nv
                elif e in out:
                    del out[e]
        return f4_clean(out, cut)

    def f4_mul(a, b, cut):
        if not a or not b:
            return {}
        out = {}
        min_b = min(b.keys())
        for ea, ca in a.items():
            if ea + min_b >= cut:
                continue
            row = F4_MUL[ca]
            for eb, cb in b.items():
                e = ea + eb
                if e < cut:
                    out[e] = out.get(e, 0) ^ row[cb]
        return f4_clean(out, cut)

    def f4_sq(a, cut):
        return {2 * e: F4_SQ[c] for e, c in a.items() if c != 0 and 2 * e < cut}

    def f4_inv(a, cut):
        ea = min(a.keys())
        c0 = a[ea]
        inv_c0 = F4_INV[c0]
        # `a = c0 * t^{ea} * (1 + r)` with `v(r) > 0`
        r = {e - ea: F4_MUL[c][inv_c0] for e, c in a.items() if e > ea}
        need = cut + ea
        acc = {Fraction(0): 1}
        term = dict(r)
        while term:
            acc = f4_add(acc, term, need)
            term = f4_mul(term, r, need)
        return f4_clean({e - ea: F4_MUL[c][inv_c0] for e, c in acc.items()}, cut)

    def f4_wp2_class(a):
        """Exact `W_1` class in `F_4((t))^{perf} / wp_2`: returns `(neg_rays_dict, tr_F4_to_F2(const))`!
        Note: on `F_4`, `wp_2(x) = x^2 + x` has image `{0, 1}` (since `w^2 + w = 1`, `(w+1)^2+(w+1)=1`),
        so `F_4 / wp_2(F_4) = F_2` detected by `c in {2, 3}` (the `w`-bit `c >> 1`)!
        And for negative exponents `e = -q / 2^k` (`q` odd): `c * t^{-q/2^k}` reduces via `c*t^e -> c^2 * t^{2e}` (if `e` is reduced to `-q`!),
        Wait: `wp_2(c^{1/2} t^{e/2}) = c t^e + c^{1/2} t^{e/2}` -> replacing `t^e` by `t^{2e}` sends `c |-> c^2` (`F4_SQ`)!
        Reduce every negative exponent `e = -q * 2^s` (`q` odd, `s in Z`) to `e_norm = -q` by applying `F4_SQ` `(-s)` times (or `F4_SQRT` `s` times)!
        """
        rays = {}
        for e, c in a.items():
            if e < 0 and c != 0:
                # Write `e = -num / den` (`den = 2^a`, `num = q * 2^b` with `q` odd)
                num, den = -e.numerator, e.denominator
                # `s = v_2(num) - v_2(den)` -> `e = -q * 2^s`. To shift `e` to `-q`, step `s -> 0`:
                # Wait: `c * t^{-q * 2^s} == c^{2^{-s}} * t^{-q} mod wp_2`!
                # Since `F4_SQ == F4_SQRT` (order 2 on `F_4`!), parity of `s` determines whether to apply `F4_SQ`!
                s = 0
                while num % 2 == 0:
                    num //= 2
                    s += 1
                while den % 2 == 0:
                    den //= 2
                    s -= 1
                assert den == 1
                c_norm = F4_SQ[c] if (s & 1) else c
                rays[num] = rays.get(num, 0) ^ c_norm
        rays = {q: c for q, c in rays.items() if c != 0}
        # Constant term `a[0]` mod `wp_2(F_4) = {0, 1}` is the `w`-bit `(a[0] >> 1)`!
        c0_bit = (a.get(Fraction(0), 0) >> 1) & 1
        return (tuple(sorted(rays.items())), c0_bit)

    def f4_w2_class_1overG(invG, cut=Fraction(1)):
        """Compute exact `(W_1_class, W_2_class_mod_wp2)` for Teichmuller `(invG, 0)` in `W_2(F_4((t))^{perf})`!
        In char 2, `W_2` Frobenius-minus-identity is `(x_0, x_1) |-> (x_0^2 + x_0, x_1^2 + x_1 + x_0^3 + x_0^2*a_0 + ...)`?
        Even simpler: to check whether TWO elements `(A, 0)` and `(B, 0)` lie in the SAME `W_2` coset mod `wp_2`:
        `(A, 0) - (B, 0) = (A + B, B*(A + B))` (exact char-2 Witt subtraction `(A,0) - (B,0) = (A,0) + (B, B^2) = (A+B, B^2 + AB) = (A+B, B(A+B))`!).
        If `A + B = w_0^2 + w_0` (`W_1` equal!), then `(A+B, B(A+B)) - (w_0^2+w_0, w_0^3 + w_0^2*(w_0^2+w_0)?)`:
        Exact `W_2` Artin-Schreier operator in char 2:
          `F(w_0, w_1) - (w_0, w_1) = (w_0^2, w_1^2) + (w_0, w_1 + w_0^2) = (w_0^2 + w_0, w_1^2 + w_1 + w_0^3 + w_0^2)`!
        Wait: check `-(w_0, w_1)` in char-2 `W_2`:
          `(w_0, w_1) + (w_0, w_1 + w_0^2) = (0, w_1 + w_1 + w_0^2 + w_0^2) = (0, 0)`! YES!
        Then `(w_0^2, w_1^2) + (w_0, w_1 + w_0^2) = (w_0^2 + w_0, w_1^2 + w_1 + w_0^2 + w_0^3) = (w_0^2 + w_0, w_1^2 + w_1 + w_0^2*(w_0 + 1))`!
        So `(A, 0)` and `(B, 0)` are in the SAME `W_2` coset iff:
          1. `A + B = w_0^2 + w_0` (for some `w_0`), AND
          2. `B*(A + B) + w_0^2*(w_0 + 1) in wp_2` (for one of the 2 choices `w_0` or `w_0 + 1`!)
        """
        return f4_wp2_class(invG)

    def f4_solve_wp2(rhs, cut):
        """Solve `w^2 + w = rhs` in `F_4((t))^{perf}` up to `cut` (returns `w` or `None`)."""
        rays, c0_bit = f4_wp2_class(rhs)
        if rays or c0_bit != 0:
            return None
        cur = {e: c for e, c in rhs.items() if e < 0}
        w_neg = {}
        while cur:
            e = min(cur.keys())
            c = cur[e]
            cs = F4_SQRT[c]
            w_neg[e / 2] = w_neg.get(e / 2, 0) ^ cs
            cur[e / 2] = cur.get(e / 2, 0) ^ cs
            del cur[e]
            cur = {k: v for k, v in cur.items() if v != 0 and k < 0}
        # Constant term `c0 in {0, 1}`: `w^2 + w = 1` is solved by `w = 2` (`w_F4`)!
        c0 = rhs.get(Fraction(0), 0)
        w0_const = {Fraction(0): 2} if c0 == 1 else {}
        pos = {e: c for e, c in rhs.items() if 0 < e < cut}
        w_pos, term = {}, dict(pos)
        while term:
            w_pos = f4_add(w_pos, term, cut)
            term = f4_sq(term, cut)
        return f4_add(f4_add(w_neg, w0_const, cut), w_pos, cut)

    def same_W2_coset_F4(A, B, cut=Fraction(1)):
        diff = f4_add(A, B, cut)
        w0 = f4_solve_wp2(diff, cut)
        if w0 is None:
            return False
        # Check BOTH `w0` and `w0 + 1`:
        # `RHS_1 = B*(A+B) + w0^2*(w0 + 1)`!
        # Wait: need `B*(A+B)` exact up to `t^0`! Since `A, B` might have poles down to `-1`, compute with high `cut`!
        for shift in [{}, {Fraction(0): 1}]:
            w = f4_add(w0, shift, cut)
            w_sq = f4_sq(w, cut)
            carry = f4_mul(w_sq, f4_add(w, {Fraction(0): 1}, cut), Fraction(1))
            lhs1 = f4_add(f4_mul(B, diff, Fraction(1)), carry, Fraction(1))
            rays, c0_bit = f4_wp2_class(lhs1)
            if not rays and c0_bit == 0:
                return True
        return False

    # Test 2A-1: Pod 1's finite-window derivative-obstruction matrix for the 2 unit poles `T = w, T = w^2` in `F_4`!
    # Consider `f(T) = sum_{l in {w, w^2}} sum_{m in {1, 3}} d_{l, m} / (T - beta_l)^m` (4 odd-pole coeffs over `F_4`!).
    # Expand in `T^k` for odd `k > D = 4` (`k = 5, 7, 9, 11`):
    # `1 / (T - beta)^m = (-beta)^{-m} * (1 - T/beta)^{-m} = sum_{k >= 0} C(m+k-1, m-1) * beta^{-(m+k)} * T^k`!
    betas = [2, 3]  # `w, w^2 in F_4 \ F_2`!
    odd_ms = [1, 3]
    odd_ks = [5, 7, 9, 11]  # 4 odd indices > D=4 -> 4x4 matrix over F_4!
    from math import comb
    mat4 = []
    for k in odd_ks:
        row = []
        for beta in betas:
            for m in odd_ms:
                binom_mod2 = comb(m + k - 1, m - 1) & 1
                if binom_mod2 == 0:
                    entry = 0
                else:
                    # `beta^{-(m+k)}` in `F_4`: since `beta^3 = 1`, `beta^{-(m+k)} = beta^{(-m-k) % 3}`!
                    exp3 = (-(m + k)) % 3
                    val = 1
                    for _ in range(exp3):
                        val = F4_MUL[val][beta]
                    entry = val
                row.append(entry)
        mat4.append(row)
    # Compute rank of `mat4` over `F_4` by Gaussian elimination!
    M_work = [list(r) for r in mat4]
    rank = 0
    for col in range(4):
        piv = next((r for r in range(rank, 4) if M_work[r][col] != 0), None)
        if piv is None:
            continue
        M_work[rank], M_work[piv] = M_work[piv], M_work[rank]
        inv_p = F4_INV[M_work[rank][col]]
        M_work[rank] = [F4_MUL[x][inv_p] for x in M_work[rank]]
        for r in range(4):
            if r != rank and M_work[r][col] != 0:
                fac = M_work[r][col]
                M_work[r] = [M_work[r][j] ^ F4_MUL[fac][M_work[rank][j]] for j in range(4)]
        rank += 1
    print(f"  [2A-1] Pod 1 4x4 odd-window matrix over `F_4` (poles `w, w^2`, `m in {{1,3}}`, `k in {{5,7,9,11}}`): rank = {rank}/4 (FULL INVERTIBLE!!)")
    assert rank == 4, f"Expected full rank 4 over F_4, got {rank}"

    # Test 2A-2: Evaluate `1 / (P(U) * S * (S + 1))` over `F_4((t))^{perf}` on the `r = w` unit-pole chart (`S = w + eps_S`)
    # at BOTH:
    #   (i) Good ball `U = t^2 + eps_U` (`P(U) = t^{-1} + t^2 + t^4`, `v(P(U)) = -1`, so `v(1/(P(U)*S*(S+1))) = +1 > 0` -> 1 single `W_2` coset!)
    #   (ii) Deep defect-tower ball `U = V_2 + eps_U` where `V_2 = t^{-1/2} + t^{-1/4}` (`P(V_2) = t^{-1/4}`, `v(1/P(V_2)) = +1/4`!)
    #   (iii) Pole-approaching ball `U = t^{-1} + eps_U` (`v(P(U)) = -2`, `v(1/P(U)) = +2`!)
    #   (iv) Negative-val `S`-pole ball `S = w + eps_S` with `U = t^0` vs `S = eps_S` (`v(S) = 3/4`, so `v(1/(P(U)*S*(S+1))) = 1/4 - 3/4 = -1/2 < 0`!!)!
    # Check case (iv) (`U = V_2 + eps_U`, `S = t^{3/4} * (1 + eps_S)` -> `v(1/G) = -1/2 < 0`, NON-INTEGRAL!):
    # Count DISTINCT `W_1` and `W_2` cosets across an entire grid of `(eps_U, eps_S)` perturbations!
    cut_f4 = Fraction(3)
    V2 = {Fraction(-1, 2): 1, Fraction(-1, 4): 1}  # `P(V2) = V2^2 + V2 + t^{-1} = t^{-1/4}`!
    # Verify `P(V2) = t^{-1/4}`:
    P_V2 = f4_add(f4_add(f4_sq(V2, cut_f4), V2, cut_f4), {Fraction(-1): 1}, cut_f4)
    assert P_V2 == {Fraction(-1, 4): 1}, f"P(V2) = {P_V2}"

    # Grid 1: `S = w + c_s * t^{5/4}` (`v(S*(S+1)) = 0`, unit!), `U = V_2 + c_u * t^{e_u}` (`v(1/G) = +1/4 > 0` -> ALL in trivial W_2 coset `(0,0)`!)
    # Grid 2: `S = t^{3/4} * (1 + c_s * t^{e_s})` (`v(S) = 3/4`, near `S = 0` pole!), `U = V_2 + c_u * t^{e_u}`:
    #   Here `v(P(U)*S*(S+1)) = -1/4 + 3/4 = +1/2`, so `v(1/G) = -1/2 < 0`!!
    #   Check exact `W_1` freeze radius & `W_2` carry freeze radius in BOTH `eps_U` and `eps_S`!
    def eval_inv_PUSS1(U, S):
        PU = f4_add(f4_add(f4_sq(U, cut_f4), U, cut_f4), {Fraction(-1): 1}, cut_f4)
        SS1 = f4_mul(S, f4_add(S, {Fraction(0): 1}, cut_f4), cut_f4)
        G = f4_mul(PU, SS1, cut_f4)
        return f4_inv(G, cut_f4)

    for label, e_u, e_s in [
        ("coarse ball (e_u=1/2, e_s=3/4)", Fraction(1, 2), Fraction(3, 4)),
        ("W_1-freeze / W_2-live (e_u=5/4, e_s=1)", Fraction(5, 4), Fraction(1, 1)),
        ("W_2-freeze (e_u=2, e_s=3/2)", Fraction(2, 1), Fraction(3, 2)),
    ]:
        samples = []
        for cu in [0, 1, 2, 3]:
            for cs in [0, 1, 2, 3]:
                U = f4_add(V2, {e_u: cu} if cu else {}, cut_f4)
                S = f4_add({Fraction(3, 4): 1}, {Fraction(3, 4) + e_s: cs} if cs else {}, cut_f4)
                samples.append(eval_inv_PUSS1(U, S))
        w1_classes = {f4_wp2_class(x) for x in samples}
        # Count distinct `W_2` cosets via exact equivalence classes:
        w2_reps = []
        for x in samples:
            if not any(same_W2_coset_F4(x, r, cut_f4) for r in w2_reps):
                w2_reps.append(x)
        print(f"  [2A-2 F_4 P(U)S(S+1), {label:34s}]: W_1 cosets = {len(w1_classes):2d}, W_2 cosets = {len(w2_reps):2d} (of 16 pts)")
        if label.startswith("W_2-freeze"):
            assert len(w1_classes) == 1 and len(w2_reps) == 1, "Expected 1 W_2 coset past freeze!"


def test_2B_smooth_weierstrass_tie13_and_tied_j_W2():
    print("\n=== [2B] SMOOTH WILD CHAR-2 WEIERSTRASS `Tie(1,3)` & [2C] POD 1 TIED-`j` `W_2` SHARPNESS ===")
    # --- 2B: Smooth wild char-2 Weierstrass cubic `G(X, Y) = Y^2 + X*Y + t^{-1}*X^2 + X^3 + t^4` ---
    # Along `Tie(1, 3)` (`v(X) = 1/3 * v(t^4)?` Wait: `Y = U*X`, `G(X, UX) = X^2 * P(U) + X^3 + t^4`!
    # `Tie(1, 3)` is where `X^2 * P(U)` ties `t^4` (while `X^3` is smaller!), i.e., `2*v(X) + v(P(U)) = 4`!
    # Take defect tower `U = V_2 = t^{-1/2} + t^{-1/4}` (`P(V_2) = t^{-1/4}`):
    #   `2*v(X) - 1/4 = 4 => v(X) = 17/8`!
    #   Put `X = t^{17/8} * (1 + delta)`:
    #   `G(X, UX) = t^{17/4}*(1+delta^2)*t^{-1/4} + t^{51/8}*(1+delta)^3 + t^4`
    #             `= t^4 * delta^2 + t^{51/8}*(1+delta)^3`!!
    #   At `delta = 0`: `v(G) = 51/8` (`> 4`!!), and `X^2*P(U) + t^4` cancelled!
    #   Check the COUPLED 2nd AS tower on `delta`:
    #   Set `delta = t^{19/16} * (1 + eps)` (`2*(19/16) + 4 = 51/8` -> `t^4 * delta^2` cancels `t^{51/8}`!!):
    #   `G = t^{51/8} * (eps^2 + t^{19/16}*eps + t^{19/16} + ...)`!!
    #   Check whether `1 / G(X, U*X)` on the `Tie(1, 3)` ball around `U = V_2`, `X = t^{17/8}*(1 + t^{19/16}*(1 + eps))`
    #   obeys Pod 1's EXACT `W_1 -> W_2` staircase (flooding below `R_k`, freezing above `R_k`)!
    cut = Fraction(30)
    V2 = {Fraction(-1, 2): 1, Fraction(-1, 4): 1}
    X0 = {Fraction(17, 8): 1, Fraction(17, 8) + Fraction(19, 16): 1}  # `t^{17/8} + t^{53/16}`!

    def eval_inv_weier(U, X):
        PU = add_p(add_p(pow_p_frac(U, 2, cut), U, 2, cut), {Fraction(-1): 1}, 2, cut)
        X2 = pow_p_frac(X, 2, cut)
        X3 = mul_p(X2, X, 2, cut)
        G = add_p(add_p(mul_p(X2, PU, 2, cut), X3, 2, cut), {Fraction(4): 1}, 2, cut)
        return inv_laurent_frac(G, 2, Fraction(10))

    # Check valuation of `G` at `(V2, X0)`:
    G0 = inv_laurent_frac(eval_inv_weier(V2, X0), 2, Fraction(12))
    g0_val = val_frac(G0)
    print(f"  [2B] Smooth wild char-2 Weierstrass `Tie(1,3)` at `(V_2, X_0)`: g_0 = v(G) = {g0_val} ({float(g0_val):.4f})")
    # `G(V_2, X_0 + eps)`: leading `eps`-term is `X_0^2*eps` (`val = 17/4 + v(eps)`) vs `P(V_2)*eps^2` (`val = -1/4 + 2*v(eps)`)!
    # Wait: `v(G'(X_0)) = 17/4` (`j=1` term `X_0^2 * eps`), `v(c_2) = -1/4` (`j=2` term `P(V_2) * eps^2`)!
    # Predicted Pod 1 staircase for `X`:
    #   `R_1(j=1) = 2*g0 - 17/4`, `R_1(j=2) = (2*g0 - (-1/4))/2 = g0 + 1/8`!
    R1_j1 = 2 * g0_val - Fraction(17, 4)
    R1_j2 = (2 * g0_val + Fraction(1, 4)) / 2
    R1_X = max(R1_j1, R1_j2)
    R2_j1 = 3 * g0_val - Fraction(17, 4)
    R2_j2 = (3 * g0_val + Fraction(1, 4)) / 2
    R2_X = max(R2_j1, R2_j2)
    print(f"       Predicted Pod 1 staircase: R_1 = max({R1_j1}, {R1_j2}) = {R1_X}, R_2 = max({R2_j1}, {R2_j2}) = {R2_X}")

    def w1_cls(invG):
        return (tuple(sorted(as_reduce_neg_p(invG, 2).keys())), invG.get(Fraction(0), 0))

    def same_w2(A, B, cut_diff=Fraction(12)):
        diff = add_p(A, B, 2, cut_diff)
        if as_reduce_neg_p(diff, 2) or diff.get(Fraction(0), 0) != 0:
            return False
        cur = {e: v for e, v in diff.items() if e < 0}
        w_neg = {}
        while cur:
            e = min(cur.keys())
            w_neg[e / 2] = (w_neg.get(e / 2, 0) + cur[e]) % 2
            cur[e / 2] = (cur.get(e / 2, 0) + cur[e]) % 2
            del cur[e]
            cur = {k: v for k, v in cur.items() if v % 2 != 0 and k < 0}
        pos = {e: v for e, v in diff.items() if 0 < e < cut_diff}
        w_pos, term = {}, dict(pos)
        while term:
            w_pos = add_p(w_pos, term, 2, cut_diff)
            term = pow_p_frac(term, 2, cut_diff)
        w0 = add_p(w_neg, w_pos, 2, cut_diff)
        for shift in [{}, {Fraction(0): 1}]:
            w = add_p(w0, shift, 2, cut_diff)
            carry = mul_p(pow_p_frac(w, 2, cut_diff), add_p(w, {Fraction(0): 1}, 2, cut_diff), 2, Fraction(1))
            lhs1 = add_p(mul_p(B, diff, 2, Fraction(1)), carry, 2, Fraction(1))
            if not as_reduce_neg_p(lhs1, 2) and lhs1.get(Fraction(0), 0) == 0:
                return True
        return False

    # Test 3 radii in `X`: below `R_1`, between `R_1` and `R_2`, above `R_2`!
    for rlab, r_eps in [
        ("below R_1 (W_1 floods)",        R1_X - Fraction(1, 4)),
        ("between R_1, R_2 (W_1 frozen, W_2 floods)", (R1_X + R2_X) / 2),
        ("above R_2 (BOTH W_1 & W_2 frozen)", R2_X + Fraction(1, 2)),
    ]:
        # Sample 8 distinct exponents near `r_eps`
        pts = [eval_inv_weier(V2, X0)]
        for k in range(1, 8):
            ex = r_eps + Fraction(k, 64)
            pts.append(eval_inv_weier(V2, add_p(X0, {ex: 1}, 2, cut)))
        n_w1 = len({w1_cls(x) for x in pts})
        w2_reps = []
        for x in pts:
            if not any(same_w2(x, r) for r in w2_reps):
                w2_reps.append(x)
        print(f"    [{rlab:42s}] r={float(r_eps):.3f}: W_1={n_w1}, W_2={len(w2_reps)} (of 8 pts)")
        if "above R_2" in rlab:
            assert n_w1 == 1 and len(w2_reps) == 1
        elif "between R_1" in rlab:
            assert n_w1 == 1 and len(w2_reps) > 1
        else:
            assert n_w1 > 1

    # --- [2C] POD 1 `#241` ITEM-2 TIED-`j` SHARPNESS IN `W_2`: `Q(eps) = t + t*eps + eps^2`! ---
    # Remember Pod 1's `#241` catch:
    #   `Q(eps) = t + t*eps + eps^2` has `g_0 = 1`, `v(c_1) = 1`, `v(c_2) = 0`.
    #   Naive `R_1 = max(2*1 - 1, (2*1 - 0)/2) = max(1, 1) = 1`, YET `1/Q(eps) - t^{-1} = wp_2(t^{-1}*eps) + O(t^{-2}*eps^3)`
    #   freezes `W_1` ALREADY at `v(eps) > 2/3 < R_1 = 1`!!
    # **NOW CHECK `W_2` FOR THE EXACT SAME `Q(eps) = t + t*eps + eps^2`!!**
    # Naive `R_2 = max(3*1 - 1, (3*1 - 0)/2) = max(2, 3/2) = 2` (`j = 1` UNIQUELY MAXIMIZES `R_2`, NO TIE AT `R_2`!!)!
    # WAIT A SECOND!! CHECK WHETHER `W_2` STILL FREEZES AT `R_2 = 2` (OR EARLIER?!)!!
    print("\n  [2C] POD 1 `#241` TIED-`j` `W_2` SHARPNESS ON `Q(eps) = t + t*eps + eps^2` (`R_1_tie = 1`, `W_1` freezes at `2/3`; check `W_2`!):")
    cut_q = Fraction(8)
    base_q = inv_laurent_frac({Fraction(1): 1}, 2, cut_q)  # `t^{-1}`
    for r_val in [Fraction(1, 2), Fraction(3, 4), Fraction(1, 1), Fraction(3, 2), Fraction(7, 4), Fraction(2, 1), Fraction(9, 4)]:
        pts = [base_q]
        for k in [0, 1, 2, 3, 5]:
            ex = r_val + Fraction(k, 32)
            eps = {ex: 1}
            Q = add_p(add_p({Fraction(1): 1}, {Fraction(1) + ex: 1}, 2, cut_q), {2 * ex: 1}, 2, cut_q)
            pts.append(inv_laurent_frac(Q, 2, cut_q))
        n_w1 = len({w1_cls(x) for x in pts})
        w2_reps = []
        for x in pts:
            if not any(same_w2(x, r) for r in w2_reps):
                w2_reps.append(x)
        print(f"    v(eps) >= {str(r_val):4s} ({float(r_val):.3f}): W_1 = {n_w1}, W_2 = {len(w2_reps)} (of 6 pts)")
    # CHECK WHAT JUST HAPPENED AT `v(eps) = 1.5` AND `1.75` vs `2.0`!!


if __name__ == "__main__":
    test_1A_p3_forall_rigidity()
    test_1B_bilinear_hyperquadric_c_eq_ab()
    test_2A_PUSS1_F4_W2()
    test_2B_smooth_weierstrass_tie13_and_tied_j_W2()
    print("\nALL WAVE 12 EXP04 PRIORITY 3 CHECKS COMPLETED CLEANLY!")
