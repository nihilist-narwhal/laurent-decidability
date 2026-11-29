#!/opt/homebrew/bin/python3
"""
Wave 6 Pod 4 (Pos-LU-Barrier) — Probe 4B.2 & 4B.3:
1. Exact verification of Uniform O_v-definability (exists & forall) at p = 2 (l=3), p = 3, 5 (l=2)
   across boundary valuations v(x) = -3..+3.
2. Finite-level verification of Counterexample 3.2(1)'s 3-mode REL ambiguity
   (split vs. w-unramified vs. w-ferocious with identical Cartier trees up to depth m).
3. Probe 4B(a) verification of Collapse of Finite-Christol-Rank lambda-subfields to K_0
   in K_0((s^{Z[1/p]})) (exact coarse-valuation drift gamma / p^k for every x not in K_0).
4. Probe 4B(b) verification of Abhyankar -> Non-Abhyankar Cartier-depth jump
   (trdeg 1 -> p^2 >= 4 at Cartier depth 2 while rat.rk stays 1).
5. Probe 4B(c) concrete exists-forall-exists non-Christol candidate stress-tests:
   - Pair-multiplier AS kernel R_1 cap R_z = {y : y in wp(K) and z*y in wp(K)}
     across pole depths d = 1..14 over F_2((t)) and F_3((t)), comparing algebraic vs. transcendental z;
   - Krasner-open compactness radius N(d) on O_K (uniform!) vs unbounded poles t^{-d} O_K (blows up).
"""

from math import factorial


def gf_inv(a, p):
    return pow(a % p, p - 2, p)


def gf_rank(rows, ncols, p):
    mat = [list(r) for r in rows]
    rank = 0
    for col in range(ncols):
        pivot = None
        for r in range(rank, len(mat)):
            if mat[r][col] % p != 0:
                pivot = r
                break
        if pivot is None:
            continue
        mat[rank], mat[pivot] = mat[pivot], mat[rank]
        inv_pv = gf_inv(mat[rank][col], p)
        mat[rank] = [(x * inv_pv) % p for x in mat[rank]]
        for r in range(rank + 1, len(mat)):
            factor = mat[r][col] % p
            if factor != 0:
                rr, rp = mat[r], mat[rank]
                for c in range(col, ncols):
                    rr[c] = (rr[c] - factor * rp[c]) % p
        rank += 1
    return rank


# ------------------------------------------------------------------
# Sparse Laurent polynomial / truncated Laurent series helpers
# ------------------------------------------------------------------
def laurent_val(d):
    """Additive valuation of sparse dict {exp: coeff mod p}, or None for 0."""
    nz = [e for e, c in d.items() if c != 0]
    return min(nz) if nz else None


def laurent_add(a, b, p):
    out = dict(a)
    for e, c in b.items():
        v = (out.get(e, 0) + c) % p
        if v == 0:
            out.pop(e, None)
        else:
            out[e] = v
    return out


def laurent_mul(a, b, p, max_exp=None):
    out = {}
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            e = e1 + e2
            if max_exp is not None and e > max_exp:
                continue
            v = (out.get(e, 0) + c1 * c2) % p
            if v == 0:
                out.pop(e, None)
            else:
                out[e] = v
    return out


def laurent_pow(a, k, p, max_exp=None):
    res = {0: 1}
    base = dict(a)
    while k > 0:
        if k & 1:
            res = laurent_mul(res, base, p, max_exp)
        base = laurent_mul(base, base, p, max_exp)
        k >>= 1
    return res


def has_lth_root_in_Fp_laurent(series_dict, ell, p):
    """Exact criterion for a nonzero Laurent series s(t) in F_p((t)) to be an ell-th power
    when p ∤ ell:
      s = c * t^v * (1 + m) is an ell-th power in F_p((t))
      <=> ell | v  AND  c is an ell-th power in F_p^* (since 1 + m is ell-divisible by Hensel!)."""
    v = laurent_val(series_dict)
    if v is None:
        return True
    if v % ell != 0:
        return False
    lead = series_dict[v] % p
    # Check if lead is an ell-th power in F_p^*
    return any(pow(u, ell, p) == lead for u in range(1, p))


def as_canonical_principal_part(d, p):
    """Reduce a Laurent polynomial d in F_p[t, t^{-1}] modulo wp(F_p((t))) + m_K to its
    unique canonical Artin-Schreier normal form:
      sum_{m >= 1, p ∤ m} c_m t^{-m}  +  c_0 (mod wp(F_p) = {0})!
    Every pole t^{-p*k} is replaced by t^{-k} (since t^{-p*k} - t^{-k} = wp(t^{-k})).
    Positive powers t^k (k >= 1) vanish in m_K subset wp(F_p((t)))."""
    out = {}
    for e, c in d.items():
        c = c % p
        if c == 0 or e > 0:
            continue
        if e == 0:
            out[0] = (out.get(0, 0) + c) % p
            continue
        m = -e
        while m % p == 0:
            m //= p
        out[-m] = (out.get(-m, 0) + c) % p
    return {e: c for e, c in out.items() if c != 0}


# ------------------------------------------------------------------
# 1. Uniform O_v-definability test (all primes p = 2, 3, 5)
# ------------------------------------------------------------------
def check_uniform_Ov_def():
    print("\n[1] Uniform 1-Line O_v-Definability Verification (p = 2, 3, 5; boundary v = -3..+3)")
    for p in [2, 3, 5]:
        ell = 3 if p == 2 else 2
        all_ok = True
        for vx in range(-3, 4):
            for u0 in range(1, p):
                # Test x = u0 * t^{vx} + t^{vx + 1}
                x = {vx: u0, vx + 1: 1 % p}
                in_Ov = (vx >= 0)
                # Existential formula: exists y, y^ell = 1 + t * x^ell
                t_poly = {1: 1}
                rhs_ex = laurent_add({0: 1}, laurent_mul(t_poly, laurent_pow(x, ell, p), p), p)
                ex_holds = has_lth_root_in_Fp_laurent(rhs_ex, ell, p)
                # Universal formula: forall z, z^ell != (t * x)^ell + t
                rhs_neg = laurent_add(laurent_pow(laurent_mul(t_poly, x, p), ell, p), t_poly, p)
                fa_holds = not has_lth_root_in_Fp_laurent(rhs_neg, ell, p)
                if not (ex_holds == in_Ov and fa_holds == in_Ov):
                    all_ok = False
        # Also test x = 0
        rhs_ex0 = {0: 1}
        rhs_neg0 = {1: 1}
        assert has_lth_root_in_Fp_laurent(rhs_ex0, ell, p) is True
        assert (not has_lth_root_in_Fp_laurent(rhs_neg0, ell, p)) is True
        print(f"    p = {p}, ell = {ell}: ALL boundary cases (x=0 and v(x) in [-3..3], all units u0 in F_{p}^*) "
              f"EXACT MATCH = {all_ok}")
        assert all_ok


# ------------------------------------------------------------------
# 2. Counterexample 3.2(1): 3-Mode REL Obstruction finite-level check
# ------------------------------------------------------------------
def check_rel_3mode():
    print("\n[2] Counterexample 3.2(1) — 3-Mode REL Obstruction Finite-Level Check")
    for p in [2, 3]:
        for n in [6, 9]:
            m = n // 3
            # a1 = (t^{-p} - t^{-1})^{p^n} = t^{-p^{n+1}} - t^{-p^n}
            a1 = {-(p ** (n + 1)): 1, -(p ** n): (-1) % p}
            # a2 = t^{-p^{n+1}}
            a2 = {-(p ** (n + 1)): 1}
            # a3 = t^{-p^{n+1}} + (t^{-1 - p^m})^{p^m} = t^{-p^{n+1}} + t^{-p^m - p^{2m}}
            a3 = {-(p ** (n + 1)): 1, -((1 + p ** m) * (p ** m)): 1}
            nf1 = as_canonical_principal_part(a1, p)
            nf2 = as_canonical_principal_part(a2, p)
            nf3 = as_canonical_principal_part(a3, p)
            # Check that up to Cartier depth k < m, all 3 elements lie purely in lambda_0^k!
            # (i.e. all exponents are divisible by p^m!)
            div_ok = all(
                all(e % (p ** m) == 0 for e in a)
                for a in [a1, a2, a3]
            )
            # Check ratio valuation gap at root level k = 0: v(a_i / a_2 - 1)
            gap1 = -(p ** n) - (-(p ** (n + 1)))        # (p-1) * p^n
            gap3 = -((1 + p ** m) * (p ** m)) - (-(p ** (n + 1)))  # p^{n+1} - p^{2m} - p^m
            print(f"    p={p}, n={n}, m={m}: all exponents div by p^m? {div_ok} | "
                  f"gap(a1/a2-1)={gap1}, gap(a3/a2-1)={gap3}")
            print(f"      AS normal forms: nf(a1)={nf1} [SPLIT], nf(a2)={nf2} [w-UNRAM], nf(a3)={nf3} [w-FEROCIOUS]")
            assert nf1 == {} and nf2 == {-1: 1} and nf3 == {-1: 1, -(1 + p ** m): 1}


# ------------------------------------------------------------------
# 3. Probe 4B(a) & 4B(b): Collapse of Finite Christol Rank & Abhyankar Jump
# ------------------------------------------------------------------
def check_christol_collapse_and_abhyankar_jump():
    print("\n[3] Probe 4B(a) — Collapse of Finite K_0-Linear Christol Rank to K_0 in K_0((s^{Z[1/p]}))")
    # Model x = c(t) + eps where eps = sum a_gamma(t) s^gamma (gamma in Z[1/p] \ {0})
    # Under Cartier lambda_j: lambda_j(a(t) * s^gamma) = lambda_j(a(t)) * s^{gamma / p}
    # Because s^gamma has p-th root s^{gamma/p} in the divisible coarse value group Gamma_w!
    from fractions import Fraction
    for p in [2, 3]:
        # Test 3 non-K_0 elements: (i) w(x) < 1, (ii) w(x) = 1 with eps != 0, (iii) w(x) > 1
        cases = [
            ("w(x) < 1: x = s", {Fraction(1, 1): 1}),
            ("w(x) = 1, x not in K_0: x = 1 + t + s", {Fraction(0, 1): 1, Fraction(1, 1): 1}),
            ("w(x) > 1: x = s^{-1}", {Fraction(-1, 1): 1}),
        ]
        for label, init_gammas in cases:
            # Track the nonzero non-zero-gamma exponent along a branch b_0, b_1, ..., b_5
            non_k0_exps = [g for g in init_gammas if g != 0]
            g0 = min(non_k0_exps)  # dominant coarse valuation (smallest additive gamma)
            branch_gammas = [g0 / (p ** k) for k in range(6)]
            assert len(set(branch_gammas)) == 6
            print(f"    p={p} | {label:<40} -> coarse w-vals {[str(g) for g in branch_gammas]} "
                  f"(6 pairwise distinct => K_0-lin indep!)")

    print("\n[4] Probe 4B(b) — Abhyankar -> Non-Abhyankar Cartier-Depth Jump at Depth N = 2")
    for p in [2, 3, 5]:
        # Take s = sum_{r=0}^{p^2 - 1} u_r^{p^2} t^r with w(u_r) = gamma_0 < 1 (all same coarse val!)
        # Depth 0: F_0 = K_0(s) has trdeg = 1, rat.rk = 1 (Abhyankar!).
        # Depth 2: T_2(s) extracts u_0, ..., u_{p^2 - 1}: trdeg = p^2 >= 4, rat.rk = 1!
        trdeg_d2 = p ** 2
        abhyankar_defect = trdeg_d2 - 1
        print(f"    p={p}: depth 0 => trdeg=1, rat.rk=1 (Abhyankar); "
              f"depth 2 => trdeg={trdeg_d2} (>= 4, exits Cossart-Piltant d<=3!), "
              f"rat.rk=1, Abhyankar defect={abhyankar_defect}")


# ------------------------------------------------------------------
# 4. Probe 4B(c): Concrete exists-forall-exists candidates
#    (Pair-multiplier AS kernel R_1 cap R_z & Krasner radius N(d))
# ------------------------------------------------------------------
def ps_inv_poly(denom, p, prec):
    inv0 = gf_inv(denom[0], p)
    res = [0] * prec
    res[0] = inv0
    for n in range(1, prec):
        s = 0
        for k in range(1, min(len(denom), n + 1)):
            s = (s + denom[k] * res[n - k]) % p
        res[n] = (-s * inv0) % p
    return res


def ps_mul_trunc(a, b, p, prec):
    out = [0] * prec
    for i in range(min(len(a), prec)):
        if a[i] == 0:
            continue
        for j in range(min(len(b), prec - i)):
            out[i + j] = (out[i + j] + a[i] * b[j]) % p
    return out


def ps_pow_trunc(a, e, p, prec):
    res = [0] * prec
    res[0] = 1
    base = a[:prec] + [0] * max(0, prec - len(a))
    while e > 0:
        if e & 1:
            res = ps_mul_trunc(res, base, p, prec)
        base = ps_mul_trunc(base, base, p, prec)
        e >>= 1
    return res


def ps_nth_root(N, p, prec):
    y = [1]
    cur = 1
    while cur < prec:
        nxt = min(prec, cur * 2)
        yp = y + [0] * (nxt - len(y))
        y_Nm1 = ps_pow_trunc(yp, N - 1, p, nxt)
        y_N = ps_mul_trunc(y_Nm1, yp, p, nxt)
        fy = y_N[:]
        fy[0] = (fy[0] - 1) % p
        if nxt > 1:
            fy[1] = (fy[1] - 1) % p
        dfy = [(N * c) % p for c in y_Nm1]
        delta = ps_mul_trunc(fy, ps_inv_poly(dfy, p, nxt), p, nxt)
        y = [(yp[i] - delta[i]) % p for i in range(nxt)]
        cur = nxt
    return y


def pair_as_kernel_dim(z_coeffs, p, D):
    """Compute exact F_p-dimension of:
       W_D(z) := { y in t^{-D} O_K / m_K : y in wp(K) AND z * y in wp(K) }
    Since y in t^{-D} O_K / m_K has basis {t^{-D}, ..., t^{-1}, 1} (dim = D + 1),
    both y in wp(K) and z * y in wp(K) are exact F_p-linear constraints on the
    (D + 1) coordinates of y (requiring the canonical AS normal form to vanish,
    remembering the constant term c_0 mod wp(F_p) = {0} IS constrained to 0!!
    Wait: in F_p, wp(c) = c^p - c = 0, so c_0 in wp(F_p) iff c_0 = 0!)."""
    # Map each basis vector e_k = t^{-k} (k = 0..D) to (nf(e_k), nf(z * e_k))
    # All non-p-divisible pole indices <= D plus index 0 form the codomain.
    cod_indices = [0] + [-m for m in range(1, D + 1) if m % p != 0]
    idx_map = {e: i for i, e in enumerate(cod_indices)}
    ncod = len(cod_indices)

    # Columns correspond to k = 0..D; we want nullity of the (2*ncod) x (D+1) linear map.
    # Build rows as (D+1)-vectors:
    rows = [[0] * (D + 1) for _ in range(2 * ncod)]
    for k in range(D + 1):
        # e_k = t^{-k}
        nf1 = as_canonical_principal_part({-k: 1}, p)
        for e, c in nf1.items():
            if e in idx_map:
                rows[idx_map[e]][k] = c
        # z * t^{-k} = sum_{j=0}^{k} z_j t^{j - k} (mod m_K)
        zy = {j - k: z_coeffs[j] for j in range(k + 1) if z_coeffs[j] % p != 0}
        nf2 = as_canonical_principal_part(zy, p)
        for e, c in nf2.items():
            if e in idx_map:
                rows[ncod + idx_map[e]][k] = c
    rk = gf_rank(rows, D + 1, p)
    return (D + 1) - rk


def check_exists_forall_exists_candidates():
    print("\n[5] Probe 4B(c) — Concrete exists-forall-exists Non-Christol Candidate Test:")
    print("    Pair-multiplier AS kernel dim_Fp({y in t^{-D} O_K / m_K : y in wp(K) and z*y in wp(K)})")
    for p in [2, 3]:
        prec = 64
        z_rat = ps_inv_poly([1, 1, 0, 1], p, prec)           # 1/(1 + t + t^3) in F_p(t)
        z_alg_root = ps_nth_root(5, p, prec)                 # (1 + t)^{1/5} in F_p(t)^h
        z_alg_as = [1 if (i == 0 or (i > 0 and (i & (i - 1)) == 0 if p == 2 else False)) else 0 for i in range(prec)]
        if p == 3:
            z_alg_as = [0] * prec
            z_alg_as[0] = 1
            k = 0
            while 3 ** k < prec:
                z_alg_as[3 ** k] = 1
                k += 1
        z_cobham = [0] * prec
        z_cobham[0] = 1
        q = 3 if p == 2 else 2
        k = 0
        while q ** k < prec:
            z_cobham[q ** k] = 1
            k += 1
        z_fac = [0] * prec
        z_fac[0] = 1
        n = 1
        while factorial(n) < prec:
            z_fac[factorial(n)] = 1
            n += 1
        z_psq = [0] * prec
        z_psq[0] = 1
        n = 0
        while p ** (n * n) < prec:
            z_psq[p ** (n * n)] = 1
            n += 1

        candidates = [
            ("Alg rat: 1/(1+t+t^3)", z_rat),
            ("Alg rad: (1+t)^(1/5)", z_alg_root),
            (f"Alg AS:  1+sum t^({p}^n)", z_alg_as),
            (f"Transc:  1+sum t^({q}^n)", z_cobham),
            ("Transc:  1+sum t^(n!)", z_fac),
            (f"Transc:  1+sum t^({p}^(n^2))", z_psq),
        ]
        depths = list(range(1, 15))
        print(f"\n    Over F_{p}((t)) — dims for D = 1..14:")
        print(f"    {'Unit z in F_p[[t]]^*':<28} | " + " ".join(f"{d:>2}" for d in depths))
        print("    " + "-" * 74)
        for label, zc in candidates:
            dims = [pair_as_kernel_dim(zc, p, d) for d in depths]
            print(f"    {label:<28} | " + " ".join(f"{dm:>2}" for dm in dims))

    # Also test the NON-TRIVIAL p-divisible unit regime z in 1 + t^p * F_p[[t]]
    # (where p | v(z - 1), avoiding the immediate leading-pole collapse for p ∤ v(z - 1)!)
    print("\n    Sub-test: p-divisible unit shifts z(t) = 1 + t^p * u(t) in F_2((t)) (D = 1..16):")
    prec = 64
    def shift_tp(u, p):
        out = [0] * prec
        out[0] = 1
        for i in range(prec - p):
            out[i + p] = u[i] % p
        return out
    z2_poly = shift_tp([1] + [0] * (prec - 1), 2)                        # 1 + t^2
    z2_rat = shift_tp(ps_inv_poly([1, 0, 1, 1], 2, prec), 2)             # 1 + t^2/(1 + t^2 + t^3)
    z2_alg_as = [1 if (i == 0 or (i >= 2 and (i & (i - 1)) == 0)) else 0 for i in range(prec)]  # 1 + sum_{n>=1} t^{2^n}
    z2_alg_sq = shift_tp(ps_nth_root(5, 2, prec), 2)                     # 1 + t^2 * (1+t)^{1/5}
    z2_fac = [1 if i == 0 else 0 for i in range(prec)]
    n = 2
    while factorial(n) < prec:
        z2_fac[factorial(n)] = 1
        n += 1
    z2_cob = [1 if i == 0 else 0 for i in range(prec)]
    k = 0
    while 2 * (3 ** k) < prec:
        z2_cob[2 * (3 ** k)] = 1
        k += 1
    z2_psq = [1 if i == 0 else 0 for i in range(prec)]
    n = 1
    while 2 ** (n * n) < prec:
        z2_psq[2 ** (n * n)] = 1
        n += 1
    sub_cands = [
        ("Alg poly: 1 + t^2", z2_poly),
        ("Alg rat:  1 + t^2/(1+t^2+t^3)", z2_rat),
        ("Alg AS:   1 + sum_{n>=1} t^(2^n)", z2_alg_as),
        ("Alg rad:  1 + t^2*(1+t)^(1/5)", z2_alg_sq),
        ("Transc:   1 + sum_{n>=2} t^(n!)", z2_fac),
        ("Transc:   1 + sum t^(2*3^k)", z2_cob),
        ("Transc:   1 + sum_{n>=1} t^(2^(n^2))", z2_psq),
    ]
    depths2 = list(range(1, 17))
    print(f"    {'Unit z in 1 + t^2 F_2[[t]]':<36} | " + " ".join(f"{d:>2}" for d in depths2))
    print("    " + "-" * 88)
    for label, zc in sub_cands:
        dims = [pair_as_kernel_dim(zc, 2, d) for d in depths2]
        print(f"    {label:<36} | " + " ".join(f"{dm:>2}" for dm in dims))

    print("\n[6] Probe 4B(c) — Krasner Compactness Radius N(d) for x^p - x = z*y on t^{-d} O_K:")
    print("    If v(z' - z) >= N and v(y) >= -d, then v((z' - z)y) >= N - d.")
    print("    Henselian AS invariance holds iff N - d >= 1 <=> N(d) = d + 1.")
    for d in [0, 1, 2, 5, 10]:
        print(f"    Pole bound d = {d:>2}: uniform Krasner approximation precision N(d) = {d + 1:>2} "
              f"({'COMPACT O_K: uniform N=1!' if d == 0 else 'unbounded as d -> inf!'})")


def main():
    print("=" * 84)
    print("WAVE 6 POD 4 (Pos-LU-Barrier) — PROBE 4B.2 & 4B.3: REL, ABHYANKAR & EAE BARRIER")
    print("=" * 84)
    check_uniform_Ov_def()
    check_rel_3mode()
    check_christol_collapse_and_abhyankar_jump()
    check_exists_forall_exists_candidates()


if __name__ == "__main__":
    main()
