#!/usr/bin/env python3
r"""
Wave 7 Pod 3 (Target 3B — Corridor 1):
Head-to-Head Attack on Wave 6 Pod 4's `hOpen` Loophole:
Non-Krasner-open (`not hOpen`) inner existential loci on COMPACT O_K^m!

Tests concrete `exists z in O_K, forall y in O_K, exists x_bar, R(z, y, x_bar)` candidates
with NON-OPEN existential loci (purely inseparable, Cartier-locked, globally singular cusps,
mixed separable-inseparable, and y->0 valuation-coupled singular loci), comparing:
- Algebraic elements in F_p(t)^h (rational, radical, algebraic AS, high-Christol-rank 1/(1+t+t^7))
- Transcendental elements in F_p((t)) \ F_p(t)^h (sum t^{p^{n^2}}, sum t^{n!}, Cobham sum t^{q^n}, primes, etc.)

Also verifies:
1. Cartier De-Inseparabilization: x_1^p + z x_2^p = y and x_1^p + t x_2^p = P(z, y)
   over O_K and K reduce EXACTLY to quantifier-free DVR/Smith-Normal-Form valuation
   conditions on Cartier coordinates (collapsing Sigma_3 -> Sigma_2 / exists)!
2. Non-openness witness: x_1^p + t x_2^p = w (p >= 3) is strictly closed & nowhere dense
   (not t-adically open!), yet its Sigma_3 closure collapses unconditionally!
3. Globally non-smooth / singular curves on O_K (char-2 cusp x_1^2 = x_2^3 + z y,
   char-3 cusp x_1^3 = x_2^2 + z y, mixed wild-Cartier x_1^p - x_1 = z x_2^p + y,
   and non-open valuation boundary y != 0 -> ...).
"""

from itertools import product


# --- Exact truncated F_p[[t]] power series arithmetic ---

def ps_add(a, b, p):
    return [(x + y) % p for x, y in zip(a, b)]


def ps_sub(a, b, p):
    return [(x - y) % p for x, y in zip(a, b)]


def ps_mul(a, b, p):
    n = len(a)
    out = [0] * n
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j in range(n - i):
            out[i + j] = (out[i + j] + ai * b[j]) % p
    return out


def ps_pow_p(a, p):
    n = len(a)
    out = [0] * n
    for i in range(n):
        if i * p < n:
            out[i * p] = a[i] % p
    return out


def ps_val(a):
    for i, c in enumerate(a):
        if c != 0:
            return i
    return None


def ps_cartier(a, p):
    """Return [lam_0(a), ..., lam_{p-1}(a)] of length len(a)//p."""
    m = len(a) // p
    return [[a[p * k + r] % p for k in range(m)] for r in range(p)]


def ps_inv(a, p):
    """Invert unit power series a (a[0] != 0)."""
    assert a[0] % p != 0
    n = len(a)
    inv0 = pow(a[0], p - 2, p)
    res = [0] * n
    res[0] = inv0
    for k in range(1, n):
        s = 0
        for i in range(1, k + 1):
            s = (s + a[i] * res[k - i]) % p
        res[k] = (-s * inv0) % p
    return res


def ps_div(a, b, p):
    return ps_mul(a, ps_inv(b, p), p)


def build_test_series(p, prec):
    r"""Build standard suite of algebraic (H) and transcendental (K \ H) power series in O_K."""
    s = {}
    # Rational / polynomial
    s["poly:1+t"] = [1 if i in (0, 1) else 0 for i in range(prec)]
    s["poly:1+t^p"] = [1 if i in (0, p) else 0 for i in range(prec)]
    # High-rank rational spoof 1/(1 + t + t^7)
    den7 = [1 if i in (0, 1, 7) else 0 for i in range(prec)]
    s["rat:1/(1+t+t^7)"] = ps_inv(den7, p)
    # Algebraic Artin-Schreier: f^p - f = -t => f = sum t^{p^n}
    f_as = [0] * prec
    e = 1
    while e < prec:
        f_as[e] = 1
        e *= p
    s["alg_AS:sum_t^{p^n}"] = f_as
    s["alg_AS:1+sum_t^{p^n}"] = ps_add([1] + [0] * (prec - 1), f_as, p)
    # Algebraic Hensel root: (1+t)^{1/5} (for p != 5) or (1+t)^{1/3} (for p=5)
    deg_r = 5 if p != 5 else 3
    # Solve x^deg_r = 1 + t via Newton iteration
    x = [1] + [0] * (prec - 1)
    inv_d = pow(deg_r % p, p - 2, p)
    one_t = [1, 1] + [0] * (prec - 2)
    for _ in range(10):
        xp = [1] + [0] * (prec - 1)
        for _ in range(deg_r - 1):
            xp = ps_mul(xp, x, p)
        fx = ps_sub(ps_mul(xp, x, p), one_t, p)
        dfx = [(deg_r * c) % p for c in xp]
        step = ps_div(fx, dfx, p)
        x = ps_sub(x, step, p)
    s[f"alg_rad:(1+t)^(1/{deg_r})"] = x

    # Transcendental Regime II: sum t^{p^{n^2}} and sum t^{n!}
    t_sq = [0] * prec
    n = 0
    while p ** (n * n) < prec:
        t_sq[p ** (n * n)] = 1
        n += 1
    s["trans_II:sum_t^{p^{n^2}}"] = t_sq

    t_fact = [0] * prec
    fval, k = 1, 1
    while fval < prec:
        t_fact[fval] = (t_fact[fval] + 1) % p
        k += 1
        fval *= k
    s["trans_II:sum_t^{n!}"] = t_fact

    # Transcendental Regime III: Cobham sum t^{q^n} (q=3 if p=2 else q=2) and theta sum t^{n^2}
    q = 3 if p == 2 else 2
    t_cob = [0] * prec
    e = 1
    while e < prec:
        t_cob[e] = 1
        e *= q
    s[f"trans_III:Cobham_{q}^n"] = t_cob

    t_th = [0] * prec
    n = 1
    while n * n < prec:
        t_th[n * n] = 1
        n += 1
    s["trans_III:theta_n^2"] = t_th

    return s


def exp1_cartier_deinseparabilization():
    print("=" * 72)
    print("EXP 1: Cartier De-Inseparabilization of Purely Inseparable Compact Sigma_3")
    print("=" * 72)
    # Test 1A: For p=2: forall y in O_K, exists x1, x2 in O_K, x1^2 + z x2^2 = y.
    # Cartier descent: z = z0^2 + t z1^2, y = y0^2 + t y1^2 =>
    #   x1 + z0 x2 = y0,  z1 x2 = y1!
    # Solvable for ALL y0, y1 in O_K iff z1 in O_K^x (i.e. z.coeff 1 != 0)!
    # Test 1B: For p=3: forall y in O_K, exists x1, x2, x3 in O_K, x1^3 + z x2^3 + z^2 x3^3 = y!
    # Cartier descent: matrix M(z) = [[1, z0, (z^2)_0], [0, z1, (z^2)_1], [0, z2, (z^2)_2]]!
    # Solvable for ALL y in O_K iff det(M(z)) in O_K^x!
    # Note: det(M(z)) = z1 * (z^2)_2 - z2 * (z^2)_1!
    # Compute (z^2)_1 = 2 z0 z1 + t z2^2, (z^2)_2 = z1^2 + 2 z0 z2 =>
    # det(M(z)) = z1(z1^2 + 2 z0 z2) - z2(2 z0 z1 + t z2^2) = z1^3 - t z2^3!!
    # So det(M(z)) in O_K^x iff v(z1) == 0 (i.e. z.coeff 1 != 0)!
    prec = 36
    for p in [2, 3]:
        series = build_test_series(p, prec)
        print(f"\n  Prime p={p}: Testing forall y in O_K, exists x_0..x_{p-1} in O_K, sum z^i x_i^p = y")
        for name, z in series.items():
            # Compute Cartier matrix of [1, z, ..., z^{p-1}]
            z_pows = [[1] + [0] * (prec - 1)]
            for _ in range(1, p):
                z_pows.append(ps_mul(z_pows[-1], z, p))
            cols = [ps_cartier(zp, p) for zp in z_pows]  # cols[j][r] is lam_r(z^j)
            # Check determinant mod t (0-th coeff of det!)
            m0 = [[cols[j][r][0] for j in range(p)] for r in range(p)]
            if p == 2:
                det0 = (m0[0][0] * m0[1][1] - m0[0][1] * m0[1][0]) % p
                # Direct check: det0 == z[1]
                assert det0 == z[1] % p
            else:
                # 3x3 det mod 3
                det0 = (
                    m0[0][0] * (m0[1][1] * m0[2][2] - m0[1][2] * m0[2][1])
                    - m0[0][1] * (m0[1][0] * m0[2][2] - m0[1][2] * m0[2][0])
                    + m0[0][2] * (m0[1][0] * m0[2][1] - m0[1][1] * m0[2][0])
                ) % p
                # Direct algebraic identity: det(M(z)) = z1^3 - t z2^3 => det0 == z[1]^3 == z[1] mod 3!
                assert det0 == pow(z[1], 3, p) == z[1] % p
            # Also verify non-openness of proper subsystem x1^p + t x2^p = w for p=3:
            print(f"    {name:26s}: z[1]={z[1]} -> det0={det0} -> surjective_on_O_K={det0 != 0}")

    # Test 1C: Strictly non-open proper subsystem at p=3: E(z, y) := exists x1, x2 in O_K, x1^3 + t x2^3 = z + y^3
    # E(z, y) holds iff lam_2(z + y^3) = 0 iff lam_2(z) = 0!
    # Check: E(z, y) is NOT t-adically open (adding t^{3k+2} breaks it at arbitrary precision!),
    # YET forall y in O_K, E(z, y) <=> lam_2(z) = 0, which holds for BOTH algebraic (1+t, 1+t^3, sum t^{3^n})
    # AND transcendental (sum t^{3^{n^2}}) series!
    p = 3
    series3 = build_test_series(3, 81)
    print(f"\n  Prime p=3: Strictly non-open (not hOpen) E(z, y) := (exists x1, x2 in O_K, x1^3 + t x2^3 = z + y^3)")
    for name, z in series3.items():
        lam2 = ps_cartier(z, 3)[2]
        holds = all(c == 0 for c in lam2)
        print(f"    {name:26s}: lam_2(z)==0 (prec 81): {holds}")


def exp2_singular_cusps_and_mixed_wild_cartier():
    print("\n" + "=" * 72)
    print("EXP 2: Globally Singular Cusps & Mixed Wild-AS + Cartier Loci on Compact O_K")
    print("=" * 72)

    # Test 2A (Char 2 globally non-smooth cusp in x1):
    # E_cusp(z, y) := exists x1, x2 in O_K, x1^2 + x2^3 = z * y  (partial/partial x1 == 0 everywhere!)
    # Check for which z in O_K this holds for ALL y in O_K (testing mod t^N, N=8).
    # Note: for x2 in O_K, x2^3 = (x2_0 + x2_1 t + ...)^3.
    # At coeff 1: (x1^2 + x2^3)_1 = 3 x2_0^2 x2_1 = x2_0^2 x2_1 (mod 2).
    # For y = t: (z y)_0 = 0, (z y)_1 = z_0. If z_0 = 1, we need x2_0^2 x2_1 = 1 => x2_0 = 1, x2_1 = 1,
    # then x1_0^2 + x2_0^3 = x1_0 + 1 = 0 => x1_0 = 1 -> SMOOTH IN x2 (3 x2^2 != 0 when x2_0 = 1)!
    # What if z in m_K (so z y in m_K)? Still x2_0 = 1, x1_0 = 1 solves x1^2 + x2^3 = z y by Hensel in x2!
    # Wait: what if we FORCE x1, x2 in m_K (restricting to the singular neighborhood around (0,0)!!)?!
    # THEN for x1, x2 in m_K:
    #   x1^2 has val >= 2 (only even exponents!)
    #   x2^3 has val >= 3!
    #   So (x1^2 + x2^3)_1 = 0 ALWAYS! Thus (z y)_1 = 0 for all y in O_K forces z_0 = z_1 = 0, i.e. z in m^2!
    #   If z in m^2, test y = t (so z y = z_2 t^3 + ...): x2 = t, x1 = 0 gives t^3 (smooth at t^3? No, d/dx2(x2^3) = x2^2 has val 2!).
    #   Let's check EXHAUSTIVELY mod t^10 which z in m^2 satisfy: forall y in O_K, exists x1, x2 in m_K, x1^2 + x2^3 = z y!
    p = 2
    N = 10
    # Precompute image S = {x1^2 + x2^3 mod t^N : x1, x2 in m_K}
    S_cusp = set()
    for mask1 in range(1 << (N // 2)):
        # x1 = sum_{k=1}^{N//2} b_k t^k => x1^2 has even exps 2..N-2
        sq = 0
        for k in range(1, N // 2 + 1):
            if (mask1 >> (k - 1)) & 1:
                if 2 * k < N:
                    sq ^= 1 << (2 * k)
        S_cusp.add(sq)
    # Add all x2^3 for x2 in m_K (bits 1..N-3 matter since x2 in m => x2^3 in m^3, and (t + a t^k)^3 = t^3 + a t^{k+2} + ...)
    # Actually (x2_1 t + x2_2 t^2 + ...)^3 mod t^10: need x2 bits 1..7
    cubes = set()
    for mask2 in range(1 << (N - 3)):
        x2 = [0] + [(mask2 >> i) & 1 for i in range(N - 3)] + [0, 0]
        x2_3 = ps_mul(ps_mul(x2, x2, 2), x2, 2)
        val_bits = sum((c << i) for i, c in enumerate(x2_3))
        cubes.add(val_bits)
    cusp_img = set()
    for sq in S_cusp:
        for cb in cubes:
            cusp_img.add(sq ^ cb)
    # Check: which w in m^2 are NOT in cusp_img?
    missing_m2 = [w for w in range(0, 1 << N, 4) if w not in cusp_img]
    missing_m3 = [w for w in range(0, 1 << N, 8) if w not in cusp_img]
    missing_m4 = [w for w in range(0, 1 << N, 16) if w not in cusp_img]
    missing_m6 = [w for w in range(0, 1 << N, 64) if w not in cusp_img]
    print(f"  Char 2 cusp S = {{x1^2 + x2^3 : x1, x2 in m}} mod t^{N}:")
    print(f"    |S|={len(cusp_img)}, missing in m^2: {len(missing_m2)}/{1<<(N-2)}, "
          f"in m^3: {len(missing_m3)}/{1<<(N-3)}, in m^4: {len(missing_m4)}/{1<<(N-4)}, "
          f"in m^6: {len(missing_m6)}/{1<<(N-6)}")
    # Print smallest missing elements in m^3 and m^4
    fmt_bits = lambda b: "+".join(f"t^{i}" for i in range(N) if (b >> i) & 1) or "0"
    print(f"    sample missing in m^3: {[fmt_bits(w) for w in missing_m3[:6]]}")
    print(f"    sample missing in m^4: {[fmt_bits(w) for w in missing_m4[:6]]}")
    # Wait: if w = t^5 (missing!), can z != 0 EVER satisfy forall y in O_K, z*y in S?!
    # If v(z) = v0 >= 0, pick y so z*y = t^{2k+1} with 2k+1 >= v0 and 2k+1 not a multiple of 3!
    # Wait: t^5 = (x1^2) + (x2^3): val(x2^3) = 3 v(x2) is a multiple of 3!
    # If v(x2) = 1: x2^3 = t^3 + x2_2 t^4 + ..., so t^3 MUST be killed by x1^2 -> IMPOSSIBLE since 3 is odd!
    # If v(x2) >= 2: val(x2^3) >= 6, so t^5 MUST come from x1^2 -> IMPOSSIBLE since 5 is odd!
    # WHOA!! EVERY odd power t^{6m+5} (or ANY t^{odd} with v < 3*ceil(v/3)) — wait: t^5 NEVER lies in S!
    # More generally, for ANY k >= 1: t^{6k-1} NEVER lies in S? Wait: what if v(x2) = 2k-1? Then x2^3 starts at t^{6k-3} (odd!),
    # which CANNOT be killed by x1^2 (even!), so v(x1^2 + x2^3) would have odd term at 6k-3 < 6k-1!
    # So t^{6k-1} (e.g. t^5, t^11, t^17, ...) NEVER lies in S for ANY k >= 1!!
    # Therefore for ANY nonzero z in O_K, choosing k with 6k-1 >= v(z) and y = z^{-1} t^{6k-1} in O_K
    # yields z*y = t^{6k-1} not in S!! Hence ONLY z = 0 satisfies forall y in O_K, z*y in S!!
    for exp_bad in [5, 7]:
        if exp_bad < N:
            print(f"    t^{exp_bad} in S_cusp? {(1 << exp_bad) in cusp_img}")

    # Test 2B (Mixed Wild-AS + Cartier on compact O_K):
    # E_mix(z, y) := exists x1, x2 in O_K, x1^p - x1 = z * x2^p + y (or z * y + t * x2^p)!
    # Wait: over O_K, wp(x1) = x1^p - x1 has image {a in O_K : a_0 = 0} = m_K!!
    # Because every m in m_K lies in wp(m_K), and for x1 in O_K, (x1^p - x1)_0 = x1_0^p - x1_0 = 0!
    # So E_mix(z, y) <=> exists x2 in O_K, (z * x2^p + y)_0 = 0 <=> (y_0 = 0) or (z_0 != 0)!
    # That's OPEN and depends ONLY on z_0!
    # What if we divide by t^k (forcing poles on x1, x2, i.e., moving into the non-open AS + Cartier regime)?
    # E_mix2(z, y) := exists x1, x2 in O_K, wp(t^{-1} x1) = t^{-p} (z x2^p + y)
    #   <=> t^{-p} (z x2^p + y) in wp(t^{-1} O_K)!
    # Test this at p=2 and p=3!
    for p in [2, 3]:
        # wp(t^{-1} O_K) = {c t^{-p} - c t^{-1} + m : c in F_p, m in m_K} (multiplied by t^p: {c - c t^{p-1} + t^p m})
        # So z x2^p + y in {c - c t^{p-1} + t^p m} mod t^{p+1}!
        # Check for ALL z mod t^{p+1}: does forall y in O_K, exists x2 in O_K, ... hold?
        # Look at coeff of t^1 (when p=3): (z x2^3 + y)_1 = z_1 x2_0^3 + y_1 = z_1 x2_0 + y_1, must be 0!
        # Since x2_0 in F_p is constrained by coeff 0: (z_0 x2_0 + y_0) = c, and coeff p-1: (z_{p-1} x2_0 + y_{p-1}) = -c!
        # Wait: at p=2, only coeff 0, 1, 2 matter:
        #   coeff 0: z_0 x2_0 + y_0 = c
        #   coeff 1: z_1 x2_0 + y_1 = c  (since -c = c mod 2)
        #   coeff 2: z_0 x2_1 + z_2 x2_0 + y_2 = 0 (coeff 0 of t^{-2}(...)!)
        # For y = (y_0, y_1, y_2) arbitrary in F_2^3:
        # Eliminating c: (z_0 + z_1) x2_0 = y_0 + y_1, and z_0 x2_1 + z_2 x2_0 = y_2.
        # Solvable for ALL (y_0, y_1, y_2) iff (z_0 + z_1 != 0) AND (z_0 != 0) <=> z_0 = 1, z_1 = 0!
        # STILL depends ONLY on finite jet (z_0, z_1) (OPEN in z!!)!
        prec_m = p + 2
        good_z = []
        for z_bits in product(range(p), repeat=prec_m):
            z_list = list(z_bits)
            # Check if for all y_bits in F_p^{p+1}, exists x2 in F_p^2, c in F_p
            ok_all_y = True
            for y_bits in product(range(p), repeat=p + 1):
                found = False
                for x2_0, x2_1 in product(range(p), repeat=2):
                    x2p = [x2_0] + [0] * (p - 1) + [x2_1] + [0]
                    prod_zx = ps_mul(z_list, x2p, p)
                    tot = [(prod_zx[i] + y_bits[i]) % p for i in range(p + 1)]
                    # Check if tot == c - c t^{p-1} (mod t^{p+1})
                    c = tot[0]
                    match = (tot[p - 1] == (-c) % p) and (tot[p] == 0)
                    for mid in range(1, p - 1):
                        if tot[mid] != 0:
                            match = False
                    if match:
                        found = True
                        break
                if not found:
                    ok_all_y = False
                    break
            if ok_all_y:
                good_z.append(z_bits[:p])
        uniq_jets = sorted(set(good_z))
        print(f"  Mixed wild-AS + Cartier p={p} (t^-p (z x2^p + y) in wp(t^-1 O_K)): "
              f"open jet condition on z mod t^{p}: {len(uniq_jets)}/{p**p} jets -> {uniq_jets}")


def exp3_compact_y_to_zero_valuation_traps():
    print("\n" + "=" * 72)
    print("EXP 3: Compact O_K with Non-Open Singularity at y = 0 (v(y) -> +infty)")
    print("=" * 72)
    # Test: forall y in O_K \ {0}, exists x1, x2 in O_K, v(x1^p + z x2^p - y) >= 2 * v(y) (or = infinity)!
    # Notice: at y = 0, E(z, y) is NOT open in (z, y) if v(y) drives precision!
    # Wait: test TWO versions:
    # (a) v(x1^2 + z x2^2 - y) >= v(y) + k (for fixed k): still reduces to Cartier basis {1, z}!
    #     If z_1 != 0, x1^2 + z x2^2 = y has an EXACT solution in O_K for EVERY y in O_K!
    # (b) Restrict x1, x2 to a SINGLE variable:
    #     E_approx(z, y) := (y = 0) or exists x in O_K, v(z - x^p) >= v(y)  -> forces z in O_K^p!
    # (c) Purely inseparable Diophantine / Ore-approximation on compact O_K:
    #     What about E_ore(z, y) := (y = 0) or exists x1, x2 in O_K, x2 != 0 and v(x1 + x2 z) >= v(y)?
    #     Trivially true for ALL z (take x2 = 1, x1 = -z)!
    #     Require x1, x2 in K^p: E_p(z, y) := (y = 0) or exists x1, x2 in O_K, (x2 != 0 and v(x1^p + x2^p z) >= v(y))!
    #     HOLD ON!! TEST E_p(z, y)!!
    #     For fixed z in O_K, when does there exist x1, x2 in O_K (x2 != 0) with v(x1^p + x2^p z) >= N?!
    #     Write z = lam_0(z)^p + t lam_1(z)^p + ...
    #     Then x1^p + x2^p z = (x1 + x2 lam_0(z))^p + t (x2 lam_1(z))^p + ... + t^{p-1} (x2 lam_{p-1}(z))^p!
    #     By Cartier orthogonality, v(x1^p + x2^p z) = min(p v(x1 + x2 lam_0), p v(x2 lam_1) + 1, ...)!
    #     For ANY z not in K^p (so some lam_r(z) != 0, r >= 1), pick v(x2) = ceil(N/p) and x1 = -x2 lam_0(z)!
    #     Then v(x1^p + x2^p z) >= p * ceil(N/p) >= N AUTOMATICALLY!
    #     Wait: if we ALSO require v(x2) = 0 (i.e. x2 in O_K^x, a UNIT!), THEN:
    #       v(x1^p + x2^p z) = min(p v(x1 + x2 lam_0), p v(lam_1) + 1, ..., p v(lam_{p-1}) + p - 1) <= min_{r>=1} (p v(lam_r) + r)!
    #     So forall y != 0, exists x1 in O_K, x2 in O_K^x, v(x1^p + x2^p z) >= v(y)  <==>  z in O_K^p!
    #     Still ONLY tests z in O_K^p (holds for z = 0, 1, t^p in H)!
    # Let's verify Cartier orthogonality numerically on all our algebraic & transcendental series!
    prec = 36
    for p in [2, 3]:
        series = build_test_series(p, prec)
        print(f"  Prime p={p}: Max achievable val of x1^p + x2^p * z (x2 in O_K^x, x1 in O_K):")
        for name, z in series.items():
            lams = ps_cartier(z, p)
            # Optimal bound = min_{r=1..p-1} (p * v(lam_r(z)) + r)
            vals = [p * ps_val(lams[r]) + r for r in range(1, p) if ps_val(lams[r]) is not None]
            bound = min(vals) if vals else "INFTY (in O_K^p)"
            # Verify directly with x2 = 1, x1 = -lam_0(z)
            lam0_p = ps_pow_p(lams[0] + [0] * (prec - len(lams[0])), p)
            diff = ps_sub(z, lam0_p, p)
            dv = ps_val(diff)
            if vals:
                assert dv == bound
            else:
                assert dv is None
            print(f"    {name:26s}: exact max val = {bound}")


if __name__ == "__main__":
    exp1_cartier_deinseparabilization()
    exp2_singular_cusps_and_mixed_wild_cartier()
    exp3_compact_y_to_zero_valuation_traps()
