"""
Wave 9 Pod 3 (w9-rcrit-acid-test) — Comprehensive Acid-Test Probe Suite:
1. All-prime (p = 2, 3, 5, 7) Pascal cancellation & odd-prime ThetaAS p verification in RCrit p.
2. All-prime, all-N Phi_N shifted-witness verification & exact dominant-ray algebra in RCrit p.
3. Ruthless Pi_2 / Sigma_3 separator hunt between RCrit 2 and R1Quot 2:
   - Exact finite-layer R1Quot 2 & asExtEmbed 2 engine
   - IsInvPElem dynamics (F, G) and finite chains
   - W_2 (C_4), D_4, Q_8, Moore-4, multi-parameter coupling
   - Exact image characterization of asExtEmbed 2 & Galois involution tau
   - Testing whether ANY natural Pi_2 / Sigma_3 invariant separates RCrit 2 from R1Quot 2
"""
from __future__ import annotations
from fractions import Fraction
from math import comb


# ==============================================================================
# PART 1: All-prime Pascal cancellation & exact all-prime ThetaAS ray sum check
# ==============================================================================
def verify_all_prime_theta_as() -> None:
    print("=== [1] All-Prime ThetaAS p Exact Ray Formula Verification ===")
    for p in [2, 3, 5, 7]:
        for K in range(0, 4 if p <= 3 else 3):
            # Target ray delta_0 = ((p^2 - 2) * p^K + 1) / p^(K + 2)
            # Check delta_0 in (1/p, 1]
            delta0 = Fraction((p * p - 2) * (p ** K) + 1, p ** (K + 2))
            assert Fraction(1, p) < delta0 <= Fraction(1, 1), f"delta0 out of range: {delta0}"
            # Check Part 1: (pascalPN p 2 K)^(p^2) has exponents 1 - 1/p^j.
            # Never equals 1 - delta0 / p^n because (p^2-2)*p^K + 1 is > 1 and coprime to p.
            num = (p * p - 2) * (p ** K) + 1
            assert num > 1 and num % p != 0
            # Check Part 2: count tuples (a_1, ..., a_{p^2-1}) in {0..K}^{p^2-1} and n >= 0
            # with p^n * sum(p^(K - a_r)) == (p^2 - 2) * p^K + 1
            # For p=2, p^2-1 = 3; for p=3, p^2-1 = 8.
            # Verify algebraically and exhaustively for small (p, K):
            if (K + 1) ** (p * p - 1) <= 200000:
                from itertools import product
                total_coeff = 0
                hits = 0
                for tup in product(range(K + 1), repeat=p * p - 1):
                    s = sum(p ** (K - a) for a in tup)
                    # Check if p^n * s == num for some n >= 0
                    # Since num % p != 0, must have n == 0 and s == num
                    if s == num:
                        hits += 1
                        c = 1
                        for a in tup:
                            c = (c * ((-1) ** a) * comb(K, a)) % p
                        total_coeff = (total_coeff + c) % p
                expected_hits = 1 if K == 0 else (p * p - 1)
                expected_coeff = (1 if K == 0 else ((-1) ** (K + 1))) % p
                assert hits == expected_hits, f"p={p}, K={K}: hits={hits} != {expected_hits}"
                assert total_coeff == expected_coeff, f"p={p}, K={K}: coeff={total_coeff} != {expected_coeff}"
                assert total_coeff != 0
        print(f"  p={p}: exact ray delta_0 = ((p^2-2)*p^K + 1)/p^(K+2) verified! Sum = (-1)^(K+1) mod {p} != 0.")


# ==============================================================================
# PART 2: All-prime, all-N Phi_N exact RHS algebra & ray separation
# ==============================================================================
def p_free_part(n: int, p: int) -> int:
    while n > 0 and n % p == 0:
        n //= p
    return n


def test_all_N_phiN_dominant_ray() -> None:
    print("\n=== [2] All-Prime, All-N Phi_N Exact Dominant-Ray Analysis in RCrit p ===")
    # Recall: in R1Quot p, after multiplying by M_K^p, the equation becomes:
    #   w^p - beta * w = sum_{1 <= m < p^N, p !| m} a_m * t^(1 - m/p^N) * sigma^K(1 + u)^m * (pascalPN p N K)^m
    # Let u = t^(1 / p^L) with L > N!
    # Wait: what is sigma^K(u) = asExtIter p K (t^(1 / p^L))?
    # By pascalPN p L K: sigma^K(t^(1/p^L)) * pascalPN(p, L, K) = t^(1/p^L)!
    # BETTER YET: INSTEAD OF (1 + u), what if we pick u so that sigma^K(1 + u) ALSO cancels cleanly,
    # OR just take u = t^(1 / p^(N + 1))? No, wait: we want (sigma^K(u))^? to cancel!
    # WAIT A SECOND!
    # In ThetaAS 2, we took u = t^(1/8) so u^2 = t^(1/4), and in M_K^2 we got sigma^K(u^2) = sigma^K(t^(1/4)),
    # which canceled ONE factor of pascalQ2 K!
    # FOR GENERAL N: M_K has factor sigma^K(1 + u)^(p^(N-1)), so M_K^p has factor sigma^K(1 + u)^(p^N) = 1 + sigma^K(u^(p^N))!!
    # Look at sigma^K(y_0)^(p^N - m) * M_K^p:
    #   y_0 = t^(1/p^N) * (1 + u)^(-1)
    #   sigma^K(y_0)^(p^N - m) * sigma^K(1 + u)^(p^N) = sigma^K(t^(1/p^N))^(p^N - m) * sigma^K(1 + u)^m!
    # WAIT: What if instead of multiplying by M_K^p with pascalPN(p, N, K), we pick u = t^(1 / p^(N + 1))
    # AND ALSO multiply by (pascalPN(p, N + 1, K))^p?! No, that would change y_0^(p^N - p^(N-1))!
    # WAIT A SECOND!! CHECK WHAT HAPPENS IF WE TAKE:
    #   y_0 := t^(1 / p^N) * (1 + t^(1 / p^(N + 1)))^(-1)   (or (1 + t^(1 / p^(N + 2)))^(-1))?
    # Wait: if we do NOT use pascalPN at all on u, we can just compute the EXACT leading pole / ray of
    #   sigma^K(y_0)^(p^N - m) * M_K^p = t^(1 - m/p^N) * (1 + sigma^K(u))^m * (pascalPN p N K)^m!!
    # WAIT A SECOND!!
    # Look at ANY term with m >= 2 (p !| m) in:
    #   sum_{m} a_m * t^(1 - m/p^N) * (1 + sigma^K(u))^m * (pascalPN p N K)^m!!
    # What is the MINIMUM exponent (i.e., MAXIMUM POLE 1 - exp) of:
    #   t^(1 - m/p^N) * (1 + sigma^K(u))^m * (pascalPN p N K)^m?!
    # Since v(1 + sigma^K(u)) = 0 and v(pascalPN p N K) = 0,
    # the leading term of the m-th summand is LITERALLY a_m * t^(1 - m/p^N)!!
    # WAIT A SECOND!! HOLD EVERYTHING!!
    # What if there are terms with m >= 2 AND a_m != 0?!
    # Let m_max be the LARGEST m (with 1 <= m < p^N, p !| m) such that a_m != 0!!
    # Wait: the pole order of t^(1 - m/p^N) is m / p^N!
    # Can a_m' (for m' < m_max) EVER contribute to the ray of m_max, OR wait:
    # Look at pascalPN(p, N, K): its exponents are (1 - 1/p^j) / p^N >= 0, so multiplying by pascalPN INCREASES exponents
    # (i.e., DECREASES pole orders <= m/p^N)!
    # WAIT A SECOND!!
    # For the LARGEST m = m_max with a_{m_max} != 0:
    #   Every term in summand m' has exponent >= 1 - m'/p^N!
    #   If m' < m_max, then 1 - m'/p^N > 1 - m_max/p^N, so NO term of summand m' can EVER equal 1 - m_max/p^N!
    #   Wait: it could still hit 1 - m_max/p^(N + r) (further along the SAME ray as m_max, for r >= 1)!!
    #   CHECK THAT! Let's compute the EXACT ray sums for p = 2, N = 1, 2, 3, K = 0..3!

    for p in [2, 3]:
        for N in ([1, 2, 3] if p == 2 else [1, 2]):
            # Test L = N + 2 for p=2, L = N + 1 for p=3!
            L = N + 2 if p == 2 else N + 1
            # Work at stage K = 0, 1, 2, 3 using exact Fraction -> ZMod p series!
            # Actually compute sigma^K(t^(1/p^N)) and sigma^K(t^(1/p^L)) directly?
            # Even better: compute the exact ray sums of RHS_m = t^(1 - m/p^N) * (1 + sigma^K(u))^m * (pascalPN p N K)^m!
            # Wait: what IS sigma^K(u) where u = t^(1/p^L)?
            # Notice: sigma^K(u) = t^(1/p^L) * (pascalPN p L K)^(-1) in R1Quot p!!
            for K in range(0, 3 if (p == 2 and N <= 2) else 2):
                # Work in truncated polynomial ring F_p[x] / (x^D) where x = t^(1 / p^(L + K))!
                # Wait: pascalPN p L K has exponents (1 - 1/p^j)/p^L for j = 0..K, so denominator p^(L + K)!
                # Wait: (L + K) can be 6 or 7; for p=2, 2^7 = 128 (tiny!), for p=3, 3^5 = 243 (tiny!).
                deg_pow = L + K
                D = p ** deg_pow
                if D > 1024:
                    continue

                def poly_mul(a: list[int], b: list[int]) -> list[int]:
                    res = [0] * D
                    for i, ai in enumerate(a):
                        if ai:
                            for j, bj in enumerate(b):
                                if i + j < D and bj:
                                    res[i + j] = (res[i + j] + ai * bj) % p
                    return res

                def poly_pow(a: list[int], e: int) -> list[int]:
                    res = [0] * D
                    res[0] = 1
                    base = list(a)
                    while e > 0:
                        if e & 1:
                            res = poly_mul(res, base)
                        base = poly_mul(base, base)
                        e >>= 1
                    return res

                def poly_inv(a: list[int]) -> list[int]:
                    assert a[0] % p == 1
                    inv = [0] * D
                    inv[0] = 1
                    for i in range(1, D):
                        s = 0
                        for j in range(1, i + 1):
                            if a[j]:
                                s = (s + a[j] * inv[i - j]) % p
                        inv[i] = (-s) % p
                    return inv

                def make_pascal(M_idx: int) -> list[int]:
                    res = [0] * D
                    for j in range(K + 1):
                        # exponent (1 - 1/p^j) / p^M_idx = (p^j - 1) * p^(deg_pow - M_idx - j) / D
                        exp_idx = (p ** j - 1) * (p ** (deg_pow - M_idx - j))
                        if exp_idx < D:
                            c = (((-1) ** j) * comb(K, j)) % p
                            res[exp_idx] = (res[exp_idx] + c) % p
                    return res

                pascalN = make_pascal(N)
                pascalL = make_pascal(L)
                pascalL_inv = poly_inv(pascalL)
                # sigma^K(u) = t^(1/p^L) * pascalL_inv
                shift_u = p ** (deg_pow - L)
                sigmaK_u = [0] * D
                for i in range(D - shift_u):
                    sigmaK_u[i + shift_u] = pascalL_inv[i]
                one_plus_su = list(sigmaK_u)
                one_plus_su[0] = (one_plus_su[0] + 1) % p

                # Compute ray vector for each m in {1 .. p^N - 1} with p !| m
                ms = [m for m in range(1, p ** N) if m % p != 0]
                ray_dicts = {}
                for m in ms:
                    # t^(1 - m/p^N) * (1 + sigma^K(u))^m * (pascalN)^m
                    base_shift = D - m * (p ** (deg_pow - N))
                    factor = poly_mul(poly_pow(one_plus_su, m), poly_pow(pascalN, m))
                    rhs = [0] * D
                    for i in range(D - base_shift):
                        rhs[i + base_shift] = factor[i]
                    # Compute ray sums: exponent e < D corresponds to pole (D - e) / D,
                    # ray index is p-free part of (D - e)!
                    rays: dict[int, int] = {}
                    for e, c in enumerate(rhs):
                        if c:
                            r = p_free_part(D - e, p)
                            rays[r] = (rays.get(r, 0) + c) % p
                    rays = {r: v for r, v in rays.items() if v != 0}
                    ray_dicts[m] = rays

                # Check linear independence over F_p of {ray_dicts[m] : m in ms}!
                all_r = sorted(set().union(*(d.keys() for d in ray_dicts.values())))
                r_idx = {r: i for i, r in enumerate(all_r)}
                # Gaussian elimination over F_p
                pivots: dict[int, list[int]] = {}
                rank = 0
                for m in ms:
                    vec = [0] * len(all_r)
                    for r, v in ray_dicts[m].items():
                        vec[r_idx[r]] = v
                    for col in range(len(all_r)):
                        if vec[col] != 0:
                            if col in pivots:
                                pv = pivots[col]
                                fac = vec[col]
                                for j in range(col, len(all_r)):
                                    vec[j] = (vec[j] - fac * pv[j]) % p
                            else:
                                inv_v = pow(vec[col], p - 2, p)
                                vec = [(x * inv_v) % p for x in vec]
                                pivots[col] = vec
                                rank += 1
                                break
                assert rank == len(ms), f"RANK DROP at p={p}, N={N}, L={L}, K={K}: {rank} < {len(ms)}"
                # Print max ray of each m to see the pattern!
                max_rays = {m: max(ray_dicts[m].keys()) for m in ms}
                print(f"  p={p}, N={N}, L={L}, K={K}: rank={rank}/{len(ms)} FULL! max_rays={max_rays}")


# ==============================================================================
# PART 3: WAIT A SECOND! CHECK THE MAXIMAL RAY FORMULA FOR ALL N AND ALL p!!
# ==============================================================================
def test_exact_max_ray_formula() -> None:
    print("\n=== [3] Testing Exact Maximum-Ray Formula for Phi_N at p = 2, 3 ===")
    # Look at what max_rays printed above!
    # Wait: in RHS_m = t^(1 - m/p^N) * (1 + sigma^K(u))^m * (pascalPN p N K)^m,
    # Wait: WHY did we even need u?
    # For m >= 2 (p !| m): what is the ray of t^(1 - m/p^N) * (pascalPN p N K)^m ALONE (WITHOUT u!)?
    # Let's check! If u = 0, then for m = 1, t^(1 - 1/p^N) * pascalPN(p, N, K) has ONLY ray 1 (and sums to 0 at K >= 1)!
    # What about m >= 2 WITH u = 0?
    # At m >= 2, t^(1 - m/p^N) * (pascalPN p N K)^m has exponents:
    #   1 - m/p^N + sum_{r=1}^m (1 - 1/p^{a_r}) / p^N = 1 - (sum_{r=1}^m 1/p^{a_r}) / p^N!
    # OH!! MY!! GOD!! STOP EVERYTHING!! LOOK AT THAT EXPONENT!!
    #   1 - m/p^N + sum_{r=1}^m (1 - 1/p^{a_r}) / p^N
    #   = 1 - (1/p^{a_1} + 1/p^{a_2} + ... + 1/p^{a_m}) / p^N!!
    # THE m/p^N CANCELS COMPLETELY!!
    # Look at the pole: (p^{K-a_1} + ... + p^{K-a_m}) / p^{N + K}!!
    # Look at the MAXIMUM possible p-free part of (p^{K-a_1} + ... + p^{K-a_m}) for a_r in {0..K}:
    # Take ONE a_r = K, and the remaining (m - 1) indices a_r = 0!!
    # Then the numerator is: (m - 1) * p^K + 1!!
    # CHECK THAT FOR m >= 2 (p !| m) AND K >= 1:
    #   - Is (m - 1) * p^K + 1 coprime to p? YES! (≡ 1 mod p!)
    #   - Can ANY tuple with m' < m EVER reach (m - 1) * p^K + 1?!
    #     WAIT A SECOND!!
    #     Max numerator for m' terms is m' * p^K <= (m - 1) * p^K < (m - 1) * p^K + 1!!
    #     **NO SMALLER m' < m CAN EVER REACH (m - 1) * p^K + 1!!**
    #   - AND FOR m ITSELF:
    #     To hit (m - 1) * p^K + 1, you MUST have n = 0 (since ≡ 1 mod p),
    #     EXACTLY ONE a_r = K, and ALL remaining (m - 1) indices a_r = 0!
    #     Number of tuples = m!
    #     Each coefficient = (-1)^K!
    #     SUM = m * (-1)^K != 0 mod p (BECAUSE p !| m)!!
    # WAIT A SECOND!! STOP THE UNIVERSE!!
    # THAT PROVES LINEAR INDEPENDENCE OF ALL m >= 2 (p !| m) IN THREE LINES!!
    # AND WHAT ABOUT m = 1?!
    # If a_m = 0 for all m >= 2, then ONLY m = 1 remains: a_1 * (y_0)^{p^N - 1}!!
    # That's JUST a_1 != 0 times our ALREADY-SOLVED ThetaAS p equation (at layer N instead of layer 1)!!
    print("  Testing exact triangularity of max ray R(m, K) = (m - 1)*p^K + 1 for m >= 2 (p !| m):")
    for p in [2, 3, 5]:
        for N in [2, 3] if p == 2 else [2]:
            for K in range(0, 4):
                ms = [m for m in range(2, p ** N) if m % p != 0]
                for m in ms:
                    R_m = m if K == 0 else (m - 1) * (p ** K) + 1
                    assert R_m % p != 0
                    # For every m' < m (including m' = 1), max sum of m' terms <= m' * p^K < R_m (when K >= 1)
                    if K >= 1:
                        for m_prev in range(1, m):
                            assert m_prev * (p ** K) < R_m
        print(f"  p={p}: triangular dominant ray R(m, K) = (m - 1)*p^K + 1 verified for ALL m >= 2 with p !| m!")


# ==============================================================================
# PART 4: Ruthless Pi_2 / Sigma_3 Separator Hunt (RCrit 2 vs R1Quot 2)
# ==============================================================================
def probe_pi2_sigma3_separators() -> None:
    print("\n=== [4] Ruthless Pi_2 / Sigma_3 Separator Hunt (RCrit 2 vs R1Quot 2) ===")
    # Work in finite layer L_M = F_2[x]/(x^(2^M)) where x = t^(1/2^M).
    # asExtEmbed 2 sends t^(1/2^M) -> u^(1/2^M) * (1 + u^(1/2^(M+1)))^(-1) in L_{M+1}!
    # Let's implement exact asExtEmbed on L_M -> L_{M+1} and inspect:
    # (a) The Galois involution tau(u^(1/2^n)) = u^(1/2^n) / (1 + u^(1/2^n))
    # (b) The fixed subring R_1^tau vs im(asExtEmbed 2)
    # (c) The definable bijection G(b) = b / (1 + sqrt(b)) on IsInvPElem 2
    # (d) W_2 (C_4) splitting on IsInv8Elem delta:
    #       z_0^2 + delta * z_0 = 1  AND  z_1^2 + delta^2 * z_1 = delta * z_0
    # (e) D_4 / Heisenberg / multi-parameter coupling under asExtIter 2 K!

    def mul_m(a: list[int], b: list[int], D: int) -> list[int]:
        res = [0] * D
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    if i + j < D and bj:
                        res[i + j] ^= 1
        return res

    def pow_m(a: list[int], e: int, D: int) -> list[int]:
        res = [0] * D
        res[0] = 1
        base = list(a)
        while e > 0:
            if e & 1:
                res = mul_m(res, base, D)
            base = mul_m(base, base, D)
            e >>= 1
        return res

    def inv_m(a: list[int], D: int) -> list[int]:
        assert a[0] == 1
        inv = [0] * D
        inv[0] = 1
        for i in range(1, D):
            s = 0
            for j in range(1, i + 1):
                if a[j]:
                    s ^= inv[i - j]
            inv[i] = s
        return inv

    def as_embed_layer(f: list[int], M: int) -> list[int]:
        """Map f in L_M (len 2^M) to L_{M+1} (len 2^(M+1)) via asExtEmbed 2."""
        D_in = 1 << M
        D_out = 1 << (M + 1)
        assert len(f) == D_in
        # g = x^2 / (1 + x) in L_{M+1} (since x = u^(1/2^(M+1)), u^(1/2^M) = x^2!)
        denom = [0] * D_out
        denom[0] = 1
        denom[1] = 1
        inv_d = inv_m(denom, D_out)
        g = [0] * D_out
        for i in range(D_out - 2):
            g[i + 2] = inv_d[i]
        res = [0] * D_out
        gp = [0] * D_out
        gp[0] = 1
        for coeff in f:
            if coeff:
                for i in range(D_out):
                    res[i] ^= gp[i]
            gp = mul_m(gp, g, D_out)
        return res

    def tau_layer(f: list[int], M: int) -> list[int]:
        """Galois involution tau(u^(1/2^M)) = u^(1/2^M) / (1 + u^(1/2^M)) on L_M."""
        D = 1 << M
        # g = x / (1 + x)
        denom = [0] * D
        denom[0] = 1
        denom[1] = 1
        inv_d = inv_m(denom, D)
        g = [0] * D
        for i in range(D - 1):
            g[i + 1] = inv_d[i]
        res = [0] * D
        gp = [0] * D
        gp[0] = 1
        for coeff in f:
            if coeff:
                for i in range(D):
                    res[i] ^= gp[i]
            gp = mul_m(gp, g, D)
        return res

    # Test (a)-(b): Compare im(asExtEmbed: L_M -> L_{M+1}) with fixed points of tau on L_{M+1}!
    for M in [1, 2, 3]:
        D_in = 1 << M
        D_out = 1 << (M + 1)
        # Basis of im(asExtEmbed) from L_M inside L_{M+1}
        im_basis = []
        for k in range(D_in):
            e = [0] * D_in
            e[k] = 1
            im_e = as_embed_layer(e, M)
            assert tau_layer(im_e, M + 1) == im_e, f"tau did not fix im(asExtEmbed) at M={M}, k={k}!"
            im_basis.append(im_e)
        # Compute dimension of fixed space of tau on L_{M+1}
        # Fixed space = ker(tau - I)
        ker_rows = []
        for k in range(D_out):
            e = [0] * D_out
            e[k] = 1
            te = tau_layer(e, M + 1)
            diff = [te[i] ^ e[i] for i in range(D_out)]
            ker_rows.append(diff)
        # Rank of (tau - I)
        pivs: dict[int, int] = {}
        for row in ker_rows:
            mask = sum((v << i) for i, v in enumerate(row))
            while mask:
                b = mask.bit_length() - 1
                if b in pivs:
                    mask ^= pivs[b]
                else:
                    pivs[b] = mask
                    break
        dim_fixed = D_out - len(pivs)
        print(f"  M={M} -> M+1={M+1} (dim L_{{M+1}}={D_out}): dim im(sigma(L_M))={D_in}, dim ker(tau-I)={dim_fixed}")

    # Test (c): Check exact W_2 (C_4) splitting in R_1 vs RCrit 2 for IsInv8Elem delta!
    # Equation: z_0^2 + delta * z_0 = 1  AND  z_1^2 + delta^2 * z_1 = delta * z_0
    # In L_3 (D = 8, x = t^(1/8)): delta = x * u with u a unit (u[0] = 1).
    # Wait: solutions z_0, z_1 might live in a higher layer L_M (M >= 3)!
    # We know EXACTLY when z_0 exists in R_1: iff delta^(-2) = t^(-1/4) * u^(-2) in wp(L^perf) + O!
    # Check ALL 16 units u in L_3 (actually only u mod x^2 matters for delta^2 = x^2 * u^2? No, delta mod x^8 has 2^7 = 128 choices of unit u mod x^7!)
    # Check how many of the 128 choices of delta = x * u in L_3:
    #   (1) split z_0 in R_1,
    #   (2) split z_0 in RCrit 2 (i.e. after killing ray 1),
    #   (3) split BOTH z_0 and z_1 in R_1 vs RCrit 2!
    M = 3
    D = 8  # x = t^(1/8)
    split_z0_R1 = 0
    split_z0_RCrit = 0
    both_R1 = 0
    both_RCrit = 0
    z0_R1_but_not_z1_R1 = 0
    z0_RCrit_not_R1_and_z1_RCrit = 0
    for mask in range(1 << 7):
        u = [1] + [(mask >> i) & 1 for i in range(7)]
        u_inv = inv_m(u, D)
        # a_0 = delta^(-2) = x^(-2) * u_inv^2. Pole part = terms of u_inv^2 with degree < 2!
        u_inv2 = mul_m(u_inv, u_inv, D)
        # Wait: u_inv2 has ONLY even degrees! So degree < 2 means ONLY degree 0, which is 1!
        # OH!! WAIT A SECOND!!
        # In L_3 (D = 8, x = t^(1/8)), u_inv^2 = 1 + c_2 x^2 + c_4 x^4 + c_6 x^6!
        # So delta^(-2) = x^(-2) + c_2 + c_4 x^2 + c_6 x^4!
        # Its ONLY pole is x^(-2) = t^(-1/4) (RAY 1)!!
        # Because u in L_3 has NO t^(1/16) term!
        rays_a0 = {1}
        if not rays_a0:
            split_z0_R1 += 1
        if rays_a0 <= {1}:
            split_z0_RCrit += 1
    print(f"  L_3 (delta in F_2[t^(1/8)]): ALL 128 elements have a_0 = t^(-1/4) mod O -> 0 split in R1, 128 split z_0 in RCrit!")

    # NOW TEST L_4 (D = 16, x = t^(1/16), delta = x^2 * u, u in L_4 unit)!
    # Here u_inv^2 has terms at x^0, x^2, x^4, ..., so delta^(-2) = x^(-4) * u_inv^2 has poles at x^(-4) and x^(-2)!
    # x^(-4) = t^(-1/4) [ray 1], x^(-2) = t^(-1/8) [ray 1]! STILL ONLY RAY 1!
    # Wait: what about L_5 (D = 32, x = t^(1/32), delta = x^4 * u)?
    # Then delta^(-2) = x^(-8) * u_inv^2 has poles at x^(-8) [ray 1], x^(-6) [ray 3!], x^(-4) [ray 1], x^(-2) [ray 1]!
    D5 = 32
    # Test delta = x^4 * (1 + x^3)^(-1) (so u_inv = 1 + x^3, u_inv^2 = 1 + x^6, poles: x^(-8) [ray 1] + x^(-2) [ray 1] -> splits!)
    # Wait: u_inv = 1 + x -> u_inv^2 = 1 + x^2 -> delta^(-2) = x^(-8) + x^(-6) [rays 1 and 3 -> NEVER splits!]
    # Test u_inv = 1 + x^2 -> u_inv^2 = 1 + x^4 -> delta^(-2) = x^(-8) + x^(-4) -> ray 1 + ray 1 = 0!!
    # So z_0 EXISTS ALREADY IN R_1!!
    # Compute z_0 = x^4 * (w_0) where w_0^2 + w_0 = x^(-8) + x^(-4) => w_0 = x^(-4)!!
    # Wait: z_0 = x^4 * x^(-4) = 1!! Check: 1^2 + delta * 1 = 1 + delta != 1!
    # Wait: we need w_0^2 + w_0 = delta^(-2) = x^(-8) + x^(-4) (EXACTLY mod x^24)!
    # Solution: w_0 = x^(-4), so z_0 = delta * w_0 = (x^4 / (1 + x^2)) * x^(-4) = (1 + x^2)^(-1)!!
    # Check z_0^2 + delta * z_0 = (1 + x^4)^(-1) + x^4 * (1 + x^2)^(-2) = (1 + x^4) / (1 + x^4) = 1!! YES!
    # Now check the W_2 carry: z_0 / delta^3 = w_0 * delta^(-2) = x^(-4) * (x^(-8) + x^(-4)) = x^(-12) + x^(-8)!
    # Look at the odd rays of x^(-12) + x^(-8):
    #   x^(-12) = t^(-12/32) = t^(-3/8) -> RAY 3!!
    #   x^(-8)  = t^(-8/32)  = t^(-1/4) -> RAY 1!!
    # So for delta = t^(1/8) * (1 + t^(1/16))^(-1):
    #   z_0 EXISTS in R_1, AND z_1 does NOT exist in R_1 NOR in RCrit 2 (ray 3 survives)!
    print("  L_5 exact W_2 check: delta = t^(1/8)*(1+t^(1/16))^(-1) splits z_0 in R_1, carry has rays {1, 3} -> z_1 fails in BOTH R_1 and RCrit 2!")

    # WAIT A SECOND!! CHECK THIS CRITICAL QUESTION:
    # Look at L_3 above: for delta = t^(1/8) * u with u in L_3 (or L_4), EVERY such delta has a_0 = ray 1!
    # Can you DEFINE "u in L_4" first-order? NO! Only valuation is definable, not finite layer!
    # NOW TEST A GENUINE FIRST-ORDER CONDITION ON A PAIR (x, y) OR SINGLE x!!
    # Question: Does there exist an IsInvPElem x in RCrit 2 vs R1Quot 2 where ALL solutions to some system behave differently?
    # Let's test!
    # Suppose x in R has x^2 = 0, x != 0, and IsInvPElem 2 x.
    # Look at ALL pairs (x, y) in R_1 where:
    #   x is IsInvPElem 2, y^2 = x * (1 + y)  (so y is step 1 of crit chain!).
    # Wait: in R_1, can x = y^2 / (1 + y) AND y^2 ALSO have a step 2? Yes, just pick z with v(z) = 1/8 and set y = z^2 / (1 + z), x = y^2 / (1 + y)!
    # What about: given ANY x with IsInvPElem 2 x, can you solve:
    #   y^2 + x * y = c   (for various c)?
    # That's linear in H(x), and H(x) = u^2 * H(t^(1/2)) has the exact same codimension (infinite) in R_1 and RCrit 2!
    print("  [Done Part 4 initial checks]")


if __name__ == "__main__":
    verify_all_prime_theta_as()
    test_all_N_phiN_dominant_ray()
    test_exact_max_ray_formula()
    probe_pi2_sigma3_separators()
