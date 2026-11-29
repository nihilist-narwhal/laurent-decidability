#!/usr/bin/env python3
"""
Wave 8 Dreamer Exp 06 (XHigh Round 2 — Frontier A):
General Bounded-Different Kähler-Differential Non-Perfection Theorem (All Primes p >= 2)
& Deep Structural Probe of Perfected RCrit vs R_1.

Part A: Verify the General Bounded-Different Non-Perfection Theorem computationally:
  For ANY wild AS tower K_0 = F_p((t)) subset K_1 subset ... with conductors c_K (p \nmid c_K):
    v_t(D_{K_{k+1}/K_k}) = (p - 1) * (c_k + 1) / p^{k+1}.
  If total different D = sum_{k>=0} v_t(D_{K_{k+1}/K_k}) < inf:
    Pick K_0 such that tail different D_{>= K_0} < 1 (and v_t(D_{K_{K_0}/K_0}) >= 1,
    which is AUTOMATIC for K_0 >= 1 since (p-1)(c_0+1)/p >= 2(p-1)/p >= 1 for all p >= 2!).
    Then for EVERY K >= K_0, in O_{K_K} / (t) = F_p[pi_K] / (pi_K^{p^K}),
      v_t(d(pi_{K_0}) / d(pi_K)) = v_t(D_{K_K / K_{K_0}}) <= D_{>= K_0} < 1,
    so pi_{K_0} has a NONZERO non-p-th-power-degree term of valuation < 1,
    hence pi_{K_0} is NEVER a p-th power in O_{K_K}/(t) for ANY K >= K_0!
    Thus R(M) |= not (forall x, exists y, y^p = x), proving R(M) !=_el R_1!
  Tested explicitly on:
    1. p = 2, c_k = 1 (M_crit: K_0 = 1, D = 2, D_{>=1} = 1, finite stages < 1)
    2. p = 2, c_k = 3 (D = 4, v(D_1) = 2, v(D_2) = 3, D_{>=2} = 1, D_{>=3} = 1/2 < 1 -> pi_2 AND pi_3!)
       Wait: does pi_1 BECOME a square in K_2 when c_k = 3?! Let's check!!
    3. p = 3, c_k = 1 (D = 2, v(D_1) = 4/3, D_{>=1} = 2/3 < 1 -> pi_1 is NEVER a cube!)
    4. p = 3, c_k = 2 (D = 3, v(D_1) = 2, D_{>=1} = 1 -> pi_1 is NEVER a cube!)
    5. p = 2, deeply ramified non-APF tower c_k = 2^k - 1 (D = inf -> check pi_1 becoming a square!)

Part B: Probe Perfected RCrit 2 = dirlim (R_1 --sigma--> R_1) vs R_1:
  Compute the exact action of sigma = asExtEmbed 2 on:
    - Split vs unsplit IsHalfElem sets S_1 and U_1
    - Pairs (beta_1, beta_2) and Moore-4 / W_2 invariants
    - Test whether sigma^n eventually kills any universal obstruction on R_1!
"""
from fractions import Fraction


def poly_mul_mod(a, b, N, p):
    """Multiply polynomials mod X^N over F_p (lists of length N)."""
    res = [0] * N
    for i, ai in enumerate(a):
        if ai:
            for j in range(N - i):
                bj = b[j]
                if bj:
                    res[i + j] = (res[i + j] + ai * bj) % p
    return res


def poly_add_mod(a, b, N, p):
    return [(a[i] + b[i]) % p for i in range(N)]


def poly_sub_mod(a, b, N, p):
    return [(a[i] - b[i]) % p for i in range(N)]


def poly_inv_mod(a, N, p):
    """Invert a polynomial with a[0] != 0 mod X^N over F_p."""
    assert a[0] % p != 0
    inv0 = pow(a[0], p - 2, p)
    res = [0] * N
    res[0] = inv0
    for i in range(1, N):
        s = 0
        for j in range(1, i + 1):
            s = (s + a[j] * res[i - j]) % p
        res[i] = (-s * inv0) % p
    return res


def poly_pow_mod(a, e, N, p):
    res = [0] * N
    res[0] = 1
    base = list(a)
    while e > 0:
        if e & 1:
            res = poly_mul_mod(res, base, N, p)
        base = poly_mul_mod(base, base, N, p)
        e >>= 1
    return res


def poly_deriv_mod(a, N, p):
    """Formal derivative da/dX mod X^{N-1}."""
    res = [0] * N
    for i in range(1, N):
        res[i - 1] = (i * a[i]) % p
    return res


def poly_val(a):
    for i, c in enumerate(a):
        if c != 0:
            return i
    return None


def poly_min_non_p_deg(a, p):
    """Smallest exponent i with p \nmid i and a[i] != 0 (None if a is a p-th power mod X^N)."""
    for i, c in enumerate(a):
        if c != 0 and i % p != 0:
            return i
    return None


def solve_as_uniformizer_relation(p, c, N):
    """
    For a single wild AS step K_{k+1} = K_k(w) with w^p - w = pi_k^{-c} (p \nmid c),
    find the exact power series expression of pi_k in terms of a uniformizer pi_{k+1}
    of K_{k+1}, mod pi_{k+1}^N!

    Case c = 1:
      w = pi_{k+1}^{-1}, so pi_{k+1}^{-p} - pi_{k+1}^{-1} = pi_k^{-1}
      => pi_k = pi_{k+1}^p / (1 - pi_{k+1}^{p-1}).
    General c (p \nmid c):
      Let a, b > 0 satisfy p*a - c*b = 1 (or c*b - p*a = 1).
      Specifically, choose uniformizer u := pi_k^a * w^b with v_{K_{k+1}}(u) = p*a - c*b = 1!
      Wait: simpler! Let v_{K_{k+1}}(pi_k) = p and v_{K_{k+1}}(w) = -c.
      Find smallest integers a >= 0, b >= 1 with p*a - c*b = 1.
      Then u = pi_k^a * w^b has v(u) = 1.
      From w^p - w = pi_k^{-c}, multiply by pi_k^c:
        (pi_k^a w^b) satisfies an exact relation!
      Actually, even simpler: solve pi_k = sum_{i>=p} coeff_i * u^i directly via Hensel
      on the Eisenstein polynomial!
      Let's derive the exact algebraic relation for u = pi_k^a * w^b (p*a - c*b = 1):
        w = u^{1/b}? No: w^p - w = pi_k^{-c}.
        Since p*a - c*b = 1, we have:
          pi_k = u^p / (pi_k^{p*a - 1} w^{p*b}) = u^p / (pi_k^{c*b} w^{p*b})
               = u^p / (pi_k^c w^p)^b = u^p / (1 + pi_k^c w)^b!
      HOLD ON! CHECK THAT IDENTITY!!
        u = pi_k^a w^b  =>  u^p = pi_k^{p*a} w^{p*b} = pi_k^{c*b + 1} (w^p)^b
                                = pi_k * (pi_k^c w^p)^b
                                = pi_k * (1 + pi_k^c w)^b!
      AND what is pi_k^c * w in terms of (pi_k, u)?!
        Notice v(pi_k^c * w) = p*c - c = (p - 1)*c!
        And (pi_k^c * w)^b = pi_k^{c*b} * w^b = pi_k^{p*a - 1} * (u / pi_k^a) = pi_k^{(p-1)a - 1} * u!
      Wait: for p = 2, c = 3: a = 2, b = 1 (2*2 - 3*1 = 1)!
        Then b = 1!! So pi_k^3 * w = pi_k^{2-1} * u = pi_k * u!
        => u^2 = pi_k * (1 + pi_k * u)  =>  pi_k = u^2 / (1 + pi_k * u)!!
      For p = 3, c = 2: a = 1, b = 1 (3*1 - 2*1 = 1)!
        Then b = 1!! So pi_k^2 * w = pi_k^{2*1 - 1} * u = pi_k * u!
        => u^3 = pi_k * (1 + pi_k * u)  =>  pi_k = u^3 / (1 + pi_k * u)!!
      For p = 2, c = 2*m - 1 (ANY odd c!): a = m, b = 1 (2*m - (2m-1)*1 = 1)!
        Then b = 1 ALWAYS for p = 2!!
        pi_k^c * w = pi_k^{m - 1} * u!
        => u^2 = pi_k * (1 + pi_k^{m - 1} * u)  =>  pi_k = u^2 / (1 + pi_k^{m - 1} * u)!!
      WHAT A GORGEOUS EXACT FORMULA!!
      Check valuation of pi_k^{m-1} * u: 2*(m-1) + 1 = 2m - 1 = c!
      Check: d(u^2) = 0 = (1 + pi_k^{m-1} u) d(pi_k) + pi_k ( (m-1) pi_k^{m-2} u d(pi_k) + pi_k^{m-1} du )
             => d(pi_k)/du = pi_k^m / unit, val = 2*m = c + 1! EXACTLY THE DIFFERENT c + 1!!
    """
    assert c % p != 0
    # Find b = (-1) * c^{-1} mod p in {1..p-1}, then a = (1 + c*b) // p
    b = (-pow(c, p - 2, p)) % p
    assert b >= 1 and (1 + c * b) % p == 0
    a = (1 + c * b) // p
    assert p * a - c * b == 1
    assert b == 1, f"Helper currently specialized to b=1 (got b={b} for p={p}, c={c})"
    # Equation: pi_k + pi_k^{(p-1)*a} * u = u^p  (since b=1: u^p = pi_k * (1 + pi_k^{(p-1)*a - 1} * u))
    # WAIT CHECK SIGN: w^p - w = pi_k^{-c} => pi_k^c w^p = 1 + pi_k^c w
    # => u^p = pi_k * (1 + pi_k^{(p-1)*a - 1} * u) = pi_k + pi_k^{(p-1)*a} * u!
    # Check p=2, c=1: a=1, (p-1)*a = 1 => u^2 = pi_k + pi_k * u => pi_k = u^2 / (1 + u). MATCHES!
    # Check p=3, c=1: b = -1 mod 3 = 2 (NOT 1)! Wait: for c=1 at ANY p, w = u^{-1} directly gives
    #   pi_k = u^p / (1 - u^{p-1})! Let's handle c=1 directly for ALL p!
    exp_pi = (p - 1) * a
    u = [0] * N
    if N > 1:
        u[1] = 1
    u_p = poly_pow_mod(u, p, N, p)
    # Fixed point iteration: pi_k = u^p - pi_k^{exp_pi} * u
    pi = list(u_p)
    for _ in range(N):
        pi_pow = poly_pow_mod(pi, exp_pi, N, p)
        nxt = poly_sub_mod(u_p, poly_mul_mod(pi_pow, u, N, p), N, p)
        if nxt == pi:
            break
        pi = nxt
    # Verify equation: pi + pi^{exp_pi} * u == u^p mod u^N
    lhs = poly_add_mod(pi, poly_mul_mod(poly_pow_mod(pi, exp_pi, N, p), u, N, p), N, p)
    assert lhs == u_p, "Fixed-point relation failed!"
    return pi


def step_poly(p, c, N):
    """Return pi_k as power series in pi_{k+1} mod pi_{k+1}^N."""
    if c == 1:
        # pi_k = u^p / (1 - u^{p-1})
        u = [0] * N
        if N > 1:
            u[1] = 1
        u_p = poly_pow_mod(u, p, N, p)
        den = [0] * N
        den[0] = 1
        if p - 1 < N:
            den[p - 1] = (-1) % p
        return poly_mul_mod(u_p, poly_inv_mod(den, N, p), N, p)
    return solve_as_uniformizer_relation(p, c, N)


def poly_compose_mod(f, g, N, p):
    """Compute f(g(X)) mod X^N assuming g[0] == 0 (Horner's method)."""
    assert g[0] == 0
    res = [0] * N
    # Truncate f to nonzero degree
    max_d = N - 1
    while max_d > 0 and f[max_d] == 0:
        max_d -= 1
    res[0] = f[max_d]
    for d in range(max_d - 1, -1, -1):
        res = poly_mul_mod(res, g, N, p)
        res[0] = (res[0] + f[d]) % p
    return res


def probe_A_general_nonperfection():
    print("=== PART A: General Bounded-Different Kähler-Differential Non-Perfection Theorem ===")
    tests = [
        ("p=2, c_k=1 (M_crit)", 2, lambda k: 1, [1, 2, 3, 4, 5]),
        ("p=2, c_k=3 (const c=3)", 2, lambda k: 3, [1, 2, 3, 4, 5]),
        ("p=3, c_k=1 (M_crit p=3)", 3, lambda k: 1, [1, 2, 3]),
        ("p=3, c_k=2 (const c=2)", 3, lambda k: 2, [1, 2, 3]),
        ("p=2, c_k=2^k-1? (c=1,1,3,7,15 deep!)", 2, lambda k: max(1, (1 << k) - 1), [1, 2, 3, 4, 5]),
    ]
    for label, p, c_fn, Ks in tests:
        print(f"\n--- {label} ---")
        for K in Ks:
            N = p ** K  # O_{K_K} / (t) = F_p[pi_K] / (pi_K^{p^K})
            # Build pi[j] in terms of pi_K mod pi_K^N
            pi = [None] * (K + 1)
            u = [0] * N
            if N > 1:
                u[1] = 1
            pi[K] = u
            for j in range(K - 1, -1, -1):
                cj = c_fn(j)
                step_j = step_poly(p, cj, N)
                pi[j] = poly_compose_mod(step_j, pi[j + 1], N, p)
            assert pi[0] == [0] * N, f"pi_0 != 0 mod pi_K^{N}"
            # Check for each j = 1..min(K, 3) whether pi_j is a p-th power mod pi_K^N,
            # and verify v_t(d(pi_j)/d(pi_K)) == exact tail different!
            info = []
            for j in range(1, min(K, 3) + 1):
                md = poly_min_non_p_deg(pi[j], p)
                # Derivative valuation
                dp = poly_deriv_mod(pi[j], N, p)
                dv = poly_val(dp)
                # Theoretical tail different D_{K / j} = sum_{r=j}^{K-1} (p-1)*(c_r+1) / p^{r+1}
                tail_diff = sum(Fraction((p - 1) * (c_fn(r) + 1), p ** (r + 1)) for r in range(j, K))
                if md is None:
                    info.append(f"pi_{j}: p-th-pow! (tailD={tail_diff})")
                else:
                    assert dv == md - 1
                    actual_diff = Fraction(md, N)  # Wait: v_{pi_K}(d pi_j / d pi_K) = md - 1, wait:
                    # d(pi_j)/d(pi_K) has leading term md * pi_K^{md-1}, so v_t = (md-1)/N?
                    # WAIT CHECK! In F_p[[pi_K]], v_t(d pi_j / d pi_K) = (md - 1) / p^K!
                    # Let's compare (md - 1)/N vs tail_diff!
                    #Wait: v_t(D_{K/j}) in standard normalization is sum_{r=j}^{K-1} (p-1)*(c_r+1)/p^{r+1} - ...?
                    # Let's print BOTH (md - 1)/N and tail_diff!
                    info.append(f"pi_{j}: NOT-p-pow (min_nonp={md}/{N}, dv={dv}/{N}, tailD={tail_diff})")
            print(f"  K={K} (N={N:3d}): " + " | ".join(info))


def probe_B_rcrit_sigma_action():
    """
    Probe the exact action of sigma = asExtEmbed 2 on R_1 = O_L / (t) at p = 2!
    In R_1, sigma(t^q) = (t / (1 + t^{1/2}))^q mod t.
    Test:
      1. Does sigma preserve S_1 (split IsHalfElem) and map beta_0 = t^{1/2} in U_1 into S_1?
      2. How many elements of U_1 (at grid K=3: beta = t^{1/2} * u with u in 1 + m^{<1/2})
         become split after 1, 2, 3 iterations of sigma?
      3. Check exact Artin-Schreier ray formula for sigma^n(beta)!
    """
    print("\n=== PART B: Action of sigma = asExtEmbed 2 on R_1 (K=3,4) ===")
    # Represent elements of R_1 at denominator D = 2^K as bitmasks of length D (bit i = t^{i/D}).
    # Wait: in R_1, t^{1/D} is X, and t = X^D = 0!
    # sigma(X) = X / (1 + X^{D/2})^{1/D}? Wait:
    # Let's check! sigma(t) = t / (1 + t^{1/2}), so sigma(t^{1/D}) = t^{1/D} / (1 + t^{1/(2D)})!
    # Notice sigma doubles the denominator D -> 2D!
    # So to apply sigma n times starting at layer K0, work in layer K = K0 + n (N = 2^K)!
    p = 2
    K0 = 2  # initial elements beta = t^{1/2} * u with u supported on {0, 1/4} -> 2 units!
    # Better: K0 = 3 -> u supported on {0, 1/8, 2/8, 3/8} -> 8 units!
    # For each beta = t^{1/2} * u (8 units), check whether beta^{-1} = t^{-1/2} * u^{-1} in wp(L),
    # and apply sigma 1, 2, 3 times (working in N = 2^{3+3} = 64)!
    steps = 3
    K_work = K0 + steps + 1  # K_work = 6 (N = 64)
    N = 1 << K_work

    def is_beta_split(beta_poly, N_cur):
        """
        beta = t^{1/2} * u (v(beta) = N_cur/2).
        z^2 + beta * z = 1 mod t  <=>  beta^{-1} in wp(L) (where beta^{-1} = u^{-1} * t^{-1/2},
        pole terms have exponent in [-1/2, 0]!).
        Specifically, let u = beta / t^{1/2} mod t^{1/2} (a polynomial of length N_cur/2 with u[0] = 1).
        Compute v = u^{-1} mod X^{N_cur/2}.
        Then beta^{-1} = sum_{j=0}^{N_cur/2 - 1} v[j] * t^{-(N_cur/2 - j)/N_cur} + O(1) (wait: j=N_cur/2 is constant term!).
        WAIT: we ALSO need the constant term j = N_cur/2 of u^{-1}!!
        Because z^2 + beta z = 1 has RHS 1, wait: (z = 1 + beta w) =>
          (1 + beta w)^2 + beta (1 + beta w) = 1 + beta^2 w^2 + beta + beta^2 w = 1
          => beta^2 (w^2 + w) = beta => w^2 + w = beta^{-1} mod (t / beta^2 = 1)!!
        Wait: t / beta^2 = unit, so mod (t / beta^2) kills ALL positive valuations AND keeps constant term?
        NO! v_t(t / beta^2) = 1 - 1 = 0, so w^2 + w === beta^{-1} (mod O_L) — WAIT A SECOND!!
        Check carefully!!
        In R_1 = O_L / (t), z^2 + beta z = 1 (mod t):
        Write z = 1 + y (y in O_L). Then y^2 + beta y = beta (mod t).
        Write y = beta * w (Wait: v(y) = 1/2? If v(w) < 0, v(y) < 1/2, so y = beta w is STILL in O_L
        as long as v(w) >= -1/2!).
        Then beta^2 (w^2 + w) === beta (mod t), i.e.:
          w^2 + w === beta^{-1} (mod t * beta^{-2} = O_L)!!
        WAIT A MINUTE!! v_t(t * beta^{-2}) = 0, so ANY element of O_L (INCLUDING constant term 1!!)
        is divisible by t * beta^{-2}!!
        CHECK THAT WITH beta = t^{1/2}!!
          If beta = t^{1/2}, z^2 + t^{1/2} z = 1 (mod t):
          Let z = 1 + t^{1/4} * c + ... -> (1 + y)^2 + t^{1/2} (1 + y) = 1 + y^2 + t^{1/2} + t^{1/2} y = 1 (mod t)
          => y^2 + t^{1/2} y = t^{1/2} (mod t).
          Compare with w^2 + w = t^{-1/2} (mod O_L): if w = t^{-1/4}, w^2 + w = t^{-1/2} + t^{-1/4},
          which STILL has a t^{-1/4} pole!
          What if beta^{-1} = t^{-1/2} + t^{-1/4} + 1?
          Then y = t^{1/2} * t^{-1/4} = t^{1/4} gives:
            y^2 + beta y = t^{1/2} + beta * t^{1/4} = t^{1/2} + t^{1/2} (1 + t^{1/4} + ...) t^{1/4}
          Wait: if beta = t^{1/2} / (1 + t^{1/4} + t^{1/2}) = t^{1/2} (1 + t^{1/4} + t^{3/4} + ...):
          Then for y = t^{1/4} + c * t^{1/2}:
            y^2 + beta y = t^{1/2} + c^2 t + t^{1/2} (1 + t^{1/4} + ...) (t^{1/4} + c t^{1/2})
                         = t^{1/2} + t^{3/4} + (c + 1) t (mod t) = t^{1/2} + t^{3/4} != beta = t^{1/2} + t^{3/4} (MOD t)!!
          IT EQUALS beta MOD t!!
          BECAUSE t * (constant) === 0 (MOD t)!!
        SO THE CONSTANT TERM OF beta^{-1} DOES **NOT** MATTER FOR z^2 + beta z = 1 (mod t)!!
        ONLY THE STRICTLY NEGATIVE POLES OF beta^{-1} (i.e., j < N_cur/2 of u^{-1}) MATTER!!
        """
        half = N_cur // 2
        assert poly_val(beta_poly) == half
        u = beta_poly[half:] + [0] * half
        u_inv = poly_inv_mod(u, half, 2)
        # beta^{-1} has poles at exponent -(half - j) / N_cur for 0 <= j < half where u_inv[j] == 1
        # Reduce each pole -(half - j) / N_cur to its canonical odd ray m!
        rays = {}
        for j in range(half):
            if u_inv[j]:
                num = half - j
                while num % 2 == 0:
                    num //= 2
                rays[num] = (rays.get(num, 0) + 1) % 2
        nonzero_rays = tuple(sorted(m for m, v in rays.items() if v))
        return (len(nonzero_rays) == 0, nonzero_rays)

    # Build sigma map in layer N: sigma(t^{1/N}) = t^{1/N} / (1 + t^{1/(2N)})?
    # Wait: if an element is supported on even powers of X = t^{1/N} (i.e. lives in layer N/2),
    # then X^2 = t^{1/(N/2)} maps to X^2 / (1 + X)!
    # Let's define apply_sigma(poly_at_N) which assumes poly is supported on even powers of X = t^{1/N},
    # Wait: better to start at layer K0 = 3 (N0 = 8) and at each step lift N -> 2N!
    def lift_and_apply_sigma(f, N_cur):
        """Given f in F_2[X]/(X^{N_cur}), return sigma(f) in F_2[Y]/(Y^{2*N_cur}) where Y = X^{1/2}."""
        N2 = 2 * N_cur
        # sigma(X) = Y^2 / (1 + Y) mod Y^{N2}
        # First lift f(X) -> f(Y^2), wait: we just compose f with g(Y) = Y^2 / (1 + Y)!
        g = [0] * N2
        # Y^2 / (1 + Y) = Y^2 + Y^3 + Y^4 + ...
        for i in range(2, N2):
            g[i] = 1
        # Pad f to length N2
        f_pad = f + [0] * N_cur
        return poly_compose_mod(f_pad, g, N2, 2)

    N0 = 8  # K0 = 3, half = 4 -> u has 3 free bits (j=1,2,3) -> 8 units!
    print(f"Testing all 8 IsHalfElems beta = t^(1/2) * u at K0=3 (N0={N0}) under sigma^0, sigma^1, sigma^2, sigma^3:")
    for mask in range(8):
        beta = [0] * N0
        beta[4] = 1
        for bit in range(3):
            if (mask >> bit) & 1:
                beta[4 + 1 + bit] = 1
        cur = beta
        N_cur = N0
        traj = []
        for s in range(4):
            sp, rays = is_beta_split(cur, N_cur)
            traj.append(f"s{s}:{'SPLIT' if sp else rays}")
            if s < 3:
                cur = lift_and_apply_sigma(cur, N_cur)
                N_cur *= 2
        u_str = "1" + "".join(f"+t^{b+1}/8" for b in range(3) if (mask >> b) & 1)
        print(f"  u={u_str:20s}: " + " -> ".join(traj))


if __name__ == "__main__":
    probe_A_general_nonperfection()
    probe_B_rcrit_sigma_action()
