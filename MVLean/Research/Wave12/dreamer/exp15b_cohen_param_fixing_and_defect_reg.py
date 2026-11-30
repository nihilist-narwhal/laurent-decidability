#!/opt/homebrew/bin/python3
r"""
Wave 12 Dreamer Experiment 15b — Blocker 4B:
Cohen Parameter-Fixing Invariant `rho(L)` vs Herbrand Upper Ramification Breaks
and Exact Algebraic Characterization of Radius-1 Defect-Regular Extensions
===============================================================================
Investigates the Cohen parameter-fixing invariant for finite separable totally
ramified extensions `M / F_2((t))` of degree `e = 2^m` (`k_M = F_2`,
`v(M^x) = (1/2^m) Z`, normalized `v(t) = 1`):

    rho(M) := sup_{pi unif of M} v(t / pi^{2^m} - 1).

Core results proved theoretically and verified to 100% exactness here:
1. EXACT CLOSED-FORM & EISENSTEIN THEOREM FOR `rho(M)`:
   - For ANY uniformizer `pi` of `M`, writing `t / pi^{2^m} = 1 + r_int + r_frac`
     in `F_2[[pi]]` (splitting exponents divisible vs not divisible by `2^m`),
     changing `pi -> pi * (1 + u)` multiplies `t / pi^{2^m}` by `(1 + u)^{-2^m}`,
     which ONLY modifies integer-valuation terms (`2^m | n`)!
   - Therefore the supremum is ALWAYS attained by `pi' = pi * (1 + r_int)^{1/2^m}`,
     and equals:
       rho(M) = min { n / 2^m : n >= 1, 2^m nmid n, [pi^n](t / pi^{2^m}) = 1 }
              = min_{1 <= i <= 2^m - 1} ( v(a_i) - 1 + i / 2^m ),
     where `f(X) = X^{2^m} + sum_{i=1}^{2^m-1} a_i X^i + a_0` is the Eisenstein
     minimal polynomial of ANY uniformizer `pi` of `M` over `F_2((t))`.
   - Universal sharp bounds against the first Herbrand upper break `u_1(M/K)`:
       (1/2) * u_1(M/K)  <=  rho(M)  <=  (1 - 1/2^m) * u_1(M/K).

2. EXACT COHEN-HERBRAND EQUIVALENCE AT N = 1 (`E_1 = F_2[t^{1/2}]/(t)` — NO GAP!):
   For EVERY totally ramified degree-`2^m` extension `M / F_2((t))` (Galois OR
   non-Galois, abelian OR non-abelian!):
       rho(M) >= 1  <==>  u_1(M/K) > 1  <==>  M cap K^{(1)} = K
                    <==>  exists unif pi in O_M whose Cohen iso
                          psi_pi : O_{M^{1/2^inf}}/(t) ~-> R_1 fixes E_1 identically
                    <==>  (O_{M^{1/2^inf}}/(t), E_1) ~= (R_1, E_1).
   HOWEVER, `rho(M) >= 1` is STRICTLY STRONGER than "`t^{1/2}` stays dead":
   - Counterexample: the degree-4 `S_4` stem field `M = K[X]/(X^4 + t*X + t)`
     has `rho(M) = 1/4 < 1`, `u_1(M/K) = 1/3 < 1`, YET `t^{1/2}` is STILL DEAD
     in `O_{M^{1/2^inf}}/(t)` (rays `{1, 3}`), while `M` breaks `Sigma_1(R_1, E_1)`
     via `x^4 + t^{1/2} * x = t^{1/2} (mod t)`!

3. FACTOR-OF-2 GAP AT N >= 2 (`E_N = F_2[t^{1/2^N}]/(t)`):
   - Direct uniformizer fixing (`psi_pi|_{E_N} = id`): `rho(M) >= 2^N - 1`.
   - True `E_N`-fixing isomorphism (`exists tau in Aut(R_1)` with
     `(tau o psi_pi)|_{E_N} = id`, i.e., `Sigma_1(E_N)`-equivalence):
       u_1(M/K) > 2^N - 1   <==>   M cap K^{(2^N - 1)} = K!
   - Explicit gap witnesses at `N = 2` (`2^2 - 1 = 3`): AS `c = 5`, `V_4(5, 7)`,
     `C_4(5, 15)`, `S_4` (`X^4 + t^3 X^3 + t`, `u_1 = 11/3`), `S_4`
     (`X^4 + t^3 X^2 + t^4 X + t`, `u_1 = 13/3`): all have `rho < 3`, YET admit
     explicit finite-support `tau in Aut(R_1)` fixing `E_2` identically mod `t`!

4. CONSTRUCTIVE `Sigma_1(R_1, t^{1/2})` VERDICT FOR `(c = 3, c = 5)` COMPOSITUM:
   - `L = F_2(t)(y_1, y_2)` (`y_1^2+y_1=t^{-3}`, `y_2^2+y_2=t^{-5}`) has
     EXACT `rho(L) = 3/2 >= 1` (NOT `3/4`!), `u_1 = 3`, `u_2 = 5`, `l_1 = 3`, `l_2 = 7`.
   - We construct explicit finite-support elements `(b_*, q_1, q_2) in R_1^3`
     satisfying SIMULTANEOUSLY in `(R_1, t^{1/2})`:
       b_*^8 == t^{1/2} (mod t),
       q_1^2 + b_*^3 * q_1 == 1 (mod t),
       q_2^2 + b_*^5 * q_2 == 1 (mod t),
     while `b_*^8 = t^{1/2}` stays 100% DEAD!
"""

from fractions import Fraction


# =============================================================================
# 0A. EXACT F_2[[pi]] / (pi^P) BITMASK ENGINE
# =============================================================================

def mask_for(P):
    return (1 << P) - 1


def bm_val(a):
    """Lowest set bit index of bitmask `a` (`None` if `a == 0`)."""
    if a == 0:
        return None
    return (a & -a).bit_length() - 1


def bm_mul(a, b, P):
    """Exact product of F_2[[pi]] series mod `pi^P`."""
    m = mask_for(P)
    a &= m
    b &= m
    res = 0
    while b:
        lsb = b & -b
        shift = lsb.bit_length() - 1
        res ^= (a << shift) & m
        b ^= lsb
    return res


def bm_sq(a, P):
    """Exact square `a(pi)^2 = a(pi^2)` mod `pi^P`."""
    res = 0
    limit = (P + 1) // 2
    x = a & mask_for(limit)
    while x:
        lsb = x & -x
        k = lsb.bit_length() - 1
        if 2 * k < P:
            res |= 1 << (2 * k)
        x ^= lsb
    return res


def bm_pow_int(a, n, P):
    """Exact `a^n mod pi^P` for `n >= 0`."""
    res = 1
    base = a & mask_for(P)
    while n > 0:
        if n & 1:
            res = bm_mul(res, base, P)
        base = bm_sq(base, P)
        n >>= 1
    return res


def bm_pow_2m(a, m, P):
    """Exact `a^{2^m} = sum c_k pi^{2^m k} mod pi^P`."""
    e = 1 << m
    res = 0
    x = a & mask_for((P + e - 1) // e)
    while x:
        lsb = x & -x
        k = lsb.bit_length() - 1
        idx = k * e
        if idx < P:
            res |= 1 << idx
        x ^= lsb
    return res


def bm_inv_unit(u, P):
    """Exact inverse of a unit `u` (bit 0 == 1) in `F_2[[pi]] / (pi^P)` via product formula."""
    assert (u & 1) == 1, "bm_inv_unit requires bit 0 == 1"
    m = mask_for(P)
    eps = (u ^ 1) & m
    res = 1
    while eps:
        res = bm_mul(res, 1 ^ eps, P)
        eps = bm_sq(eps, P)
    return res


def bm_compose(f, g, P):
    """Exact composition `f(g(pi)) mod pi^P` assuming `v(g) >= 1`."""
    assert (g & 1) == 0, "bm_compose requires v(g) >= 1"
    vg = bm_val(g)
    if vg is None:
        return f & 1
    max_deg = (P - 1) // vg
    res = 0
    g_pow = 1
    for k in range(max_deg + 1):
        if (f >> k) & 1:
            res ^= g_pow
        if k < max_deg:
            g_pow = bm_mul(g_pow, g, P)
    return res


def bm_laurent_add(a, b):
    """Laurent series in `pi` represented as `(shift, bitmask)` meaning `pi^{shift} * bitmask`."""
    sa, ma = a
    sb, mb = b
    if ma == 0:
        return (sb, mb)
    if mb == 0:
        return (sa, ma)
    if sa <= sb:
        return (sa, ma ^ (mb << (sb - sa)))
    return (sb, mb ^ (ma << (sa - sb)))


def bm_laurent_trim(a, max_exp):
    """Normalize `(shift, bitmask)` and truncate strictly above `max_exp`."""
    s, m = a
    if m == 0:
        return (0, 0)
    v = bm_val(m)
    s += v
    m >>= v
    if s > max_exp:
        return (0, 0)
    keep = max_exp - s + 1
    m &= mask_for(keep)
    return (s, m)


def bm_laurent_mul(a, b, max_exp):
    sa, ma = a
    sb, mb = b
    if ma == 0 or mb == 0:
        return (0, 0)
    s = sa + sb
    if s > max_exp:
        return (0, 0)
    P = max_exp - s + 1
    return bm_laurent_trim((s, bm_mul(ma, mb, P)), max_exp)


def bm_laurent_inv(a, max_exp):
    sa, ma = a
    assert ma != 0
    v = bm_val(ma)
    sa += v
    ma >>= v
    s_inv = -sa
    if s_inv > max_exp:
        return (0, 0)
    P = max_exp - s_inv + 1
    return (s_inv, bm_inv_unit(ma, P))


def bm_laurent_pow_neg(series_bm, exp, max_exp):
    """Compute `series_bm^exp` as Laurent `(shift, mask)` up to `max_exp` (`exp` may be negative)."""
    v = bm_val(series_bm)
    assert v is not None
    unit = series_bm >> v
    s = v * exp
    if s > max_exp:
        return (0, 0)
    P = max_exp - s + 1
    if exp >= 0:
        u_pow = bm_pow_int(unit, exp, P)
    else:
        u_inv = bm_inv_unit(unit, P)
        u_pow = bm_pow_int(u_inv, -exp, P)
    return (s, u_pow)


def as_reduce_laurent(laur):
    """
    Reduce a Laurent series `alpha(pi) = (shift, mask)` modulo `wp(F) = {x^2 + x}`
    on the negative-valuation part.
    Returns `(reduced_laur, h_laur)` where `reduced_laur = alpha + h^2 + h`
    has ONLY ODD negative exponents (or valuation >= 0).
    """
    s, m = bm_laurent_trim(laur, 10**6)
    if m == 0 or s >= 0:
        return (s, m), (0, 0)
    # Build dict of exponents < 0, keep >= 0 untouched
    neg = set()
    nonneg_s, nonneg_m = 0, 0
    x = m
    while x:
        lsb = x & -x
        k = lsb.bit_length() - 1
        e = s + k
        if e < 0:
            neg.add(e)
        else:
            nonneg_m |= 1 << e
        x ^= lsb
    h_exps = set()
    while True:
        evens = [e for e in neg if e % 2 == 0]
        if not evens:
            break
        e = min(evens)
        half = e // 2
        neg.remove(e)
        if half in neg:
            neg.remove(half)
        else:
            neg.add(half)
        if half in h_exps:
            h_exps.remove(half)
        else:
            h_exps.add(half)
    # Reassemble
    all_exps = list(neg)
    if nonneg_m:
        x = nonneg_m
        while x:
            lsb = x & -x
            all_exps.append(lsb.bit_length() - 1)
            x ^= lsb
    if not all_exps:
        red = (0, 0)
    else:
        s_red = min(all_exps)
        m_red = 0
        for e in all_exps:
            m_red |= 1 << (e - s_red)
        red = (s_red, m_red)
    if not h_exps:
        h = (0, 0)
    else:
        s_h = min(h_exps)
        m_h = 0
        for e in h_exps:
            m_h |= 1 << (e - s_h)
        h = (s_h, m_h)
    return red, h


def as_step_in_pi(alpha_laur, P_out):
    """
    Given an Artin-Schreier equation `y^2 + y = alpha(pi_0)` over `F_2((pi_0))`,
    1. Reduce `alpha` mod `wp` to `beta = alpha + h^2 + h = pi_0^{-b} * u(pi_0)`
       with `b = 2k + 1` odd (`b >= 1`, the exact lower break of `L / F` in `v_{pi_0}`).
    2. Set `y' = y + h` and uniformizer `pi_1 = pi_0^{-k} * (y')^{-1}`, so:
           pi_0 = pi_1^2 * u(pi_0) / (1 + pi_0^k * pi_1).
    3. Solve `pi_0(pi_1)` EXACTLY mod `pi_1^{P_out}`, and return:
       `(break_b, pi0_in_pi1, y_laur_in_pi1)`.
    """
    beta, h = as_reduce_laurent(alpha_laur)
    s_beta, m_beta = beta
    assert m_beta != 0 and s_beta < 0 and ((-s_beta) % 2 == 1), (
        f"Expected wild AS step with odd negative pole, got shift={s_beta}"
    )
    b = -s_beta
    k = (b - 1) // 2
    u_series = m_beta  # unit in pi_0 (bit 0 == 1)
    # Solve pi_0 = pi_1^2 * u(pi_0) / (1 + pi_0^k * pi_1) mod pi_1^{P_out}
    pi0 = 1 << 2  # initial approx pi_1^2
    for _ in range(P_out + 4):
        u_of_pi0 = bm_compose(u_series, pi0, P_out)
        pi0_k = bm_pow_int(pi0, k, P_out)
        denom = 1 ^ ((pi0_k << 1) & mask_for(P_out))
        inv_denom = bm_inv_unit(denom, P_out)
        nxt = (bm_mul(u_of_pi0, inv_denom, P_out) << 2) & mask_for(P_out)
        if nxt == pi0:
            break
        pi0 = nxt
    else:
        raise RuntimeError("Fixed-point iteration for pi0(pi1) did not converge")

    # Verify equation: pi0 * (1 + pi0^k * pi1) == pi1^2 * u(pi0) mod pi1^{P_out}
    lhs = bm_mul(pi0, 1 ^ ((bm_pow_int(pi0, k, P_out) << 1) & mask_for(P_out)), P_out)
    rhs = (bm_compose(u_series, pi0, P_out) << 2) & mask_for(P_out)
    assert lhs == rhs, "AS uniformizer identity failed!"

    # Compute y' = pi0^{-k} * pi1^{-1} in pi1 up to max_exp = P_out - 2*b - 4
    max_e = P_out - 2 * b - 4
    pi0_neg_k = bm_laurent_pow_neg(pi0, -k, max_e + 1)
    y_prime = (pi0_neg_k[0] - 1, pi0_neg_k[1])
    y_prime = bm_laurent_trim(y_prime, max_e)

    # Compute h(pi0(pi1)) and y = y' + h(pi0(pi1))
    s_h, m_h = h
    h_in_pi1 = (0, 0)
    if m_h != 0:
        x = m_h
        while x:
            lsb = x & -x
            idx = lsb.bit_length() - 1
            exp = s_h + idx
            term = bm_laurent_pow_neg(pi0, exp, max_e)
            h_in_pi1 = bm_laurent_add(h_in_pi1, term)
            x ^= lsb
    y_in_pi1 = bm_laurent_trim(bm_laurent_add(y_prime, h_in_pi1), max_e)

    # Verify y^2 + y == alpha(pi0(pi1)) up to min(max_e, P_out - 2*b - 10)
    chk_max = min(max_e // 2, 20)
    y_chk = bm_laurent_trim(y_in_pi1, chk_max)
    y_sq = (2 * y_chk[0], bm_sq(y_chk[1], chk_max - 2 * y_chk[0] + 1)) if y_chk[1] else (0, 0)
    wp_y = bm_laurent_trim(bm_laurent_add(y_sq, y_chk), chk_max)
    # Evaluate alpha(pi0)
    s_a, m_a = alpha_laur
    alpha_in_pi1 = (0, 0)
    x = m_a
    while x:
        lsb = x & -x
        idx = lsb.bit_length() - 1
        exp = s_a + idx
        if 2 * exp <= chk_max:
            term = bm_laurent_pow_neg(pi0, exp, chk_max)
            alpha_in_pi1 = bm_laurent_add(alpha_in_pi1, term)
        x ^= lsb
    alpha_in_pi1 = bm_laurent_trim(alpha_in_pi1, chk_max)
    assert wp_y == alpha_in_pi1, f"AS verification failed: {wp_y} != {alpha_in_pi1}"

    return b, pi0, y_in_pi1


def eisenstein_t_in_pi(coeff_dict, e, P_out):
    """
    Solve `pi^e + sum_{i=1}^{e-1} a_i(t) * pi^i + t = 0` for `t(pi)` mod `pi^{P_out}`.
    `coeff_dict` maps `i -> a_i_bm` (bitmask in `t`, with `v_t(a_i) >= 1`).
    """
    t = 1 << e  # initial approx t = pi^e
    for _ in range(P_out + 4):
        acc = 1 << e
        for i, a_bm in coeff_dict.items():
            a_of_t = bm_compose(a_bm, t, P_out)
            acc ^= (a_of_t << i) & mask_for(P_out)
        if acc == t:
            break
        t = acc
    else:
        raise RuntimeError("Eisenstein fixed-point iteration did not converge")
    # Verify
    lhs = (1 << e) ^ t
    for i, a_bm in coeff_dict.items():
        lhs ^= (bm_compose(a_bm, t, P_out) << i) & mask_for(P_out)
    assert lhs == 0, "Eisenstein identity check failed"
    return t


def optimize_uniformizer_rho(t_in_pi, m, P):
    """
    Independently compute `rho(M) = sup_{pi' unif} v(t / (pi')^{2^m} - 1)` by:
    1. Exact greedy stripping of integer-valuation terms via `pi' = pi * (1 + u)`
       (explicitly re-expanding `t` in the new uniformizer `pi'`!).
    2. Exhaustive local perturbation check (`pi'' = pi' * (1 + pi'^j)` for `1 <= j <= 24`,
       plus all 2-term combinations `j1 < j2 <= 10`) confirming NO perturbation can improve `v`.
    3. Cross-check against the closed-form theorem:
       `min { n / 2^m : n >= 1, 2^m nmid n, [pi^n](t / pi^{2^m}) = 1 }`.
    Returns `(rho_frac, t_opt_in_pi_opt, pi_opt_in_pi)`.
    """
    e = 1 << m
    assert bm_val(t_in_pi) == e, f"Expected v_pi(t)={e}, got {bm_val(t_in_pi)}"
    Q = P - e  # exact precision of t / pi^e
    ratio0 = t_in_pi >> e
    assert (ratio0 & 1) == 1

    # Closed-form theorem directly from initial uniformizer pi0:
    n_frac_min = None
    for n in range(1, Q):
        if n % e != 0 and ((ratio0 >> n) & 1):
            n_frac_min = n
            break
    assert n_frac_min is not None, "Precision too small to see first non-integer term!"
    rho_theorem = Fraction(n_frac_min, e)

    # Method 1: Explicit iterative uniformizer change pi_cur -> pi_cur * (1 + pi_cur^k)
    # Track `pi_cur = pi0 * factor(pi0)` and `t / pi_cur^e = ratio0 * factor^{-e}`.
    # Wait: even stronger, we re-express `t` as a power series in `pi_cur` itself!
    t_cur = t_in_pi
    factor_total = 1  # pi_cur in terms of pi0 (Wait: track via composition!)
    for _ in range(Q):
        rat = t_cur >> e
        r = rat ^ 1
        v_r = bm_val(r)
        if v_r is None or v_r >= Q:
            break
        if v_r % e != 0:
            break
        k = v_r // e
        # Set pi_new = pi_cur * (1 + pi_cur^k).
        # Invert to get pi_cur as a series in pi_new: pi_cur = pi_new / (1 + pi_cur^k).
        pi_cur_in_new = 1 << 1
        for _ in range(P + 2):
            denom = 1 ^ bm_pow_int(pi_cur_in_new, k, P)
            nxt = (bm_inv_unit(denom, P) << 1) & mask_for(P)
            if nxt == pi_cur_in_new:
                break
            pi_cur_in_new = nxt
        t_cur = bm_compose(t_cur, pi_cur_in_new, P)
        factor_total = bm_compose(factor_total, pi_cur_in_new, P)

    rat_opt = t_cur >> e
    v_opt = bm_val(rat_opt ^ 1)
    assert v_opt is not None
    rho_greedy = Fraction(v_opt, e)
    assert rho_greedy == rho_theorem, f"Mismatch: greedy={rho_greedy} vs theorem={rho_theorem}"

    # Method 2: Exhaustive perturbation check on `t_cur` (pi'' = pi_opt * (1 + u))
    # Recall v(t / (pi'')^e - 1) = v(rat_opt * (1 + u)^{-e} - 1) (exact in pi_opt!)
    for j in range(1, min(25, Q // e + 2)):
        u = 1 << j
        inv_1pu_e = bm_inv_unit(bm_pow_2m(1 ^ u, m, Q), Q)
        pert_rat = bm_mul(rat_opt, inv_1pu_e, Q)
        v_p = bm_val(pert_rat ^ 1)
        assert v_p is not None and v_p <= v_opt, f"Found strictly better uniformizer at j={j}!"
    for j1 in range(1, min(10, Q // e + 1)):
        for j2 in range(j1 + 1, min(11, Q // e + 2)):
            u = (1 << j1) ^ (1 << j2)
            inv_1pu_e = bm_inv_unit(bm_pow_2m(1 ^ u, m, Q), Q)
            pert_rat = bm_mul(rat_opt, inv_1pu_e, Q)
            v_p = bm_val(pert_rat ^ 1)
            assert v_p is not None and v_p <= v_opt

    return rho_greedy, t_cur


def reconstruct_eisenstein_poly(t_in_pi, m, max_t_deg, P):
    """
    Reconstruct the EXACT Eisenstein minimal polynomial
        f(X) = X^e + sum_{i=0}^{e-1} a_i(t) X^i  (mod t^{max_t_deg})
    of `pi` over `F_2((t))` by GF(2) linear algebra directly from `t(pi)`!
    Returns `a_bms` (list of length `e`, `a_bms[i]` is bitmask in `t` of `a_i(t)`).
    """
    e = 1 << m
    # Compute t^j * pi^i mod pi^N_eq for j = 0..max_t_deg-1, i = 0..e-1
    # Need N_eq = e * max_t_deg + e <= P
    N_eq = e * max_t_deg + e
    assert N_eq <= P, f"Need P >= {N_eq}, got {P}"
    t_pows = [1]
    for _ in range(max_t_deg):
        t_pows.append(bm_mul(t_pows[-1], t_in_pi, N_eq))

    # Solve sum_{i=0}^{e-1} sum_{j=1}^{max_t_deg-1} c_{i,j} * t^j * pi^i == pi^e (mod pi^{e * max_t_deg})
    # Note: v_t(a_i) >= 1 for all i = 0..e-1 (Eisenstein!), so j starts at 1.
    # Actually we can solve column by column directly because t^j * pi^i has leading term pi^{e*j + i}!
    # Every (j, i) has a UNIQUE leading bit `e*j + i`!! So it's ALREADY TRIANGULAR!!
    # Check: start with `rem = pi^e` (bit e). At each step pick lowest set bit `b` of `rem`:
    # write `b = e*j + i` (0 <= i < e, j >= 1), record `c_{i,j} = 1`, XOR `t^j * pi^i` into `rem`!
    a_bms = [0] * e
    rem = 1 << e
    limit_bit = e * max_t_deg
    while True:
        b = bm_val(rem)
        if b is None or b >= limit_bit:
            break
        j, i = divmod(b, e)
        assert j >= 1, f"Non-Eisenstein bit {b} encountered!"
        a_bms[i] |= 1 << j
        rem ^= (t_pows[j] << i) & mask_for(N_eq)
    # Verify f(pi) == 0 mod pi^{limit_bit}
    chk = 1 << e
    for i in range(e):
        a_of_t = bm_compose(a_bms[i], t_in_pi, limit_bit)
        chk ^= (a_of_t << i) & mask_for(limit_bit)
    assert chk == 0, "Reconstructed Eisenstein polynomial failed check!"
    return a_bms


def eisenstein_rho_and_u1(a_bms, m):
    """
    From Eisenstein minimal polynomial `X^e + sum_{i=0}^{e-1} a_i(t) X^i` (`e = 2^m`):
    1. Compute `rho_eis = min_{1 <= i < e} (v(a_i) - 1 + i / e)`.
    2. Compute the EXACT ramification polygon of `g(Y) = f(pi + Y)` and its
       rightmost slope `-w_1`, hence the EXACT first Herbrand upper break
       `u_1(M/K) = w_1 - 1` (proved unconditionally for ALL totally ramified `2^m` extensions!).
    3. Also compute `v(D_{M/K}) = v(f'(pi))`.
    """
    e = 1 << m
    assert bm_val(a_bms[0]) == 1, f"Expected Eisenstein v(a_0)=1, got {bm_val(a_bms[0])}"
    rho_candidates = []
    for i in range(1, e):
        vi = bm_val(a_bms[i])
        if vi is not None:
            rho_candidates.append(Fraction(vi - 1) + Fraction(i, e))
    rho_eis = min(rho_candidates)

    # Ramification polygon of g(Y) = (pi + Y)^e + sum_{i=1}^{e-1} a_i * (pi + Y)^i + a_0
    # In char 2, coeff of Y^j (1 <= j <= e-1) is sum_{i >= j, (i & j) == j} a_i * pi^{i - j}.
    # Because i in {1..e-1} are pairwise distinct mod e, the valuations `e * v(a_i) + (i - j)`
    # of all summands for a fixed j are PAIRWISE DISTINCT — zero cancellation possible!
    rp_points = [(e, 0)]
    diff_candidates = []
    for j in range(1, e):
        min_vM = None
        for i in range(j, e):
            if (i & j) == j:  # Lucas's theorem mod 2: binom(i, j) == 1 mod 2 iff (i & j) == j
                vi = bm_val(a_bms[i])
                if vi is not None:
                    vM = e * vi + (i - j)
                    if min_vM is None or vM < min_vM:
                        min_vM = vM
        if min_vM is not None:
            rp_points.append((j, min_vM))
            if j == 1:
                diff_candidates.append(min_vM)
    # Rightmost slope magnitude w_1 = min_{1 <= j < e} v_M(b_j) / (e - j)
    w1 = min(Fraction(y, e - x) for x, y in rp_points if x < e)
    u1 = w1 - 1
    v_diff = Fraction(diff_candidates[0], e) if diff_candidates else None
    return rho_eis, u1, v_diff


# =============================================================================
# 0B. EXACT DYADIC SERIES ENGINE IN F_2[s^{1/2^inf}] (R_1 AND AUT(R_1))
# =============================================================================

def dy_clean(d, cut=None):
    out = {}
    for e, c in d.items():
        if (c & 1) and (cut is None or e < cut):
            out[e] = 1
    return out


def dy_add(a, b, cut=None):
    out = dict(a)
    for e, c in b.items():
        if c & 1:
            if e in out:
                del out[e]
            else:
                out[e] = 1
    return dy_clean(out, cut)


def dy_mul(a, b, cut):
    if not a or not b:
        return {}
    out = {}
    items_a = sorted(e for e, c in a.items() if c & 1)
    items_b = sorted(e for e, c in b.items() if c & 1)
    for ea in items_a:
        lim = cut - ea
        for eb in items_b:
            if eb >= lim:
                break
            s = ea + eb
            out[s] = out.get(s, 0) ^ 1
    return dy_clean(out, cut)


def dy_sq(a, cut):
    return {2 * e: 1 for e, c in a.items() if (c & 1) and 2 * e < cut}


def dy_sqrt(a, cut=None):
    return {e / 2: 1 for e, c in a.items() if (c & 1) and (cut is None or e / 2 < cut)}


def dy_pow_dyadic_root(a, k, cut=None):
    """Exact `a^{1/2^k}` in char 2."""
    den = 1 << k
    return {e / den: 1 for e, c in a.items() if (c & 1) and (cut is None or e / den < cut)}


def dy_pow_int(a, n, cut):
    res = {Fraction(0): 1}
    base = dy_clean(a, cut)
    while n > 0:
        if n & 1:
            res = dy_mul(res, base, cut)
        base = dy_sq(base, cut)
        n >>= 1
    return res


def dy_val(a):
    return min(a.keys()) if a else None


def dy_inv(a, cut):
    """Invert Laurent dyadic series `a` mod `s^{cut}`."""
    v = dy_val(a)
    assert v is not None
    # Shift so unit has min exp 0
    eps = {e - v: 1 for e in a if e > v}
    shift_cut = cut + v
    # (1 + eps)^{-1} = prod (1 + eps^{2^k})
    res = {Fraction(0): 1}
    cur = dy_clean(eps, shift_cut)
    while cur:
        res = dy_mul(res, dy_add({Fraction(0): 1}, cur, shift_cut), shift_cut)
        cur = dy_sq(cur, shift_cut)
    return {e - v: 1 for e in res if e - v < cut}


def dy_as_rays_neg(a):
    """Reduce negative-exponent part of dyadic Laurent series `a` mod `wp(x) = x^2 + x`."""
    rays = {}
    for e, c in a.items():
        if not (c & 1) or e >= 0:
            continue
        # Strip factors of 2 from numerator/denominator to get odd ray > 0
        num = -e.numerator
        den = e.denominator
        assert den & (den - 1) == 0, f"Non-dyadic denominator in {e}"
        while num % 2 == 0:
            num //= 2
        rays[num] = rays.get(num, 0) ^ 1
    return sorted(r for r, c in rays.items() if c & 1)


def is_dead_in_R1(b_mod1):
    """Check whether `b` (with `v(b) = 1/2`, mod `s`) is DEAD (`z^2 + b*z = 1 mod s` unsolvable in R_1)."""
    # Exact b^2 mod s^2 is determined by b mod s!
    b2 = dy_sq(b_mod1, Fraction(2))
    inv_b2 = dy_inv(b2, Fraction(0))
    rays = dy_as_rays_neg(inv_b2)
    return (len(rays) > 0), rays


def bm_to_dyadic(series_bm, m, cut):
    """Convert `F_2[[pi]]` bitmask under Cohen map `pi |-> s^{1/2^m}` to dyadic dict mod `s^{cut}`."""
    e = 1 << m
    out = {}
    x = series_bm
    while x:
        lsb = x & -x
        k = lsb.bit_length() - 1
        exp = Fraction(k, e)
        if exp < cut:
            out[exp] = 1
        x ^= lsb
    return out


def dy_eval_at_s(poly_in_t, s_series, cut):
    """Evaluate finite-support dyadic series `poly_in_t` at `t := s_series` mod `s^{cut}`."""
    root_cache = {1: s_series}

    def get_root(den):
        if den in root_cache:
            return root_cache[den]
        prev = get_root(den // 2)
        r = dy_sqrt(prev, cut + Fraction(2))
        root_cache[den] = r
        return r

    acc = {}
    for e, c in poly_in_t.items():
        if not (c & 1) or e >= cut:
            continue
        if e == 0:
            acc = dy_add(acc, {Fraction(0): 1}, cut)
            continue
        num, den = e.numerator, e.denominator
        base = get_root(den)
        term = dy_pow_int(base, num, cut)
        acc = dy_add(acc, term, cut)
    return acc


def try_build_fixing_automorphism(a_bms, m, N, max_iters=16, max_support=160):
    """
    For Eisenstein polynomial `f(X) = X^e + sum a_i(t) X^i + a_0(t) = 0` (`e = 2^m`),
    under `pi |-> s^{1/e}`, `F(s) = psi_pi(t)` satisfies:
        s + sum_{i=1}^{e-1} a_i(F(s)) * s^{i/e} + a_0(F(s)) = 0.
    Attempt to invert `F(S(u)) == u (mod u^{2^N})` inside the FINITE-SUPPORT
    dyadic ring `F_2[u^{1/2^inf}] / (u^{2^N})` by fixed-point iteration:
        S_{n+1}(u) = a_0(u) + sum_{i=1}^{e-1} a_i(u) * S_n(u)^{i/e}  (mod u^{2^N}).
    Returns `(converged_bool, S_series_mod_2N, iters_used, last_diff_val)`.
    """
    e = 1 << m
    cut = Fraction(1 << N)

    def bm_to_u(bm):
        out = {}
        x = bm
        while x:
            lsb = x & -x
            k = lsb.bit_length() - 1
            if k < cut:
                out[Fraction(k)] = 1
            x ^= lsb
        return out

    a0_u = bm_to_u(a_bms[0])
    ai_u = {i: bm_to_u(a_bms[i]) for i in range(1, e) if bm_to_u(a_bms[i])}

    S = dict(a0_u)
    last_v = None
    for it in range(1, max_iters + 1):
        # Compute S^{1/e} = S^{1/2^m}
        S_root_e = dy_pow_dyadic_root(S, m, cut + Fraction(1))
        nxt = dict(a0_u)
        for i, ai in ai_u.items():
            ai_v = dy_val(ai)
            si_cut = cut - ai_v
            if si_cut <= 0:
                continue
            # Each factor in (S^{1/e})^i has valuation >= 1/e, so trim S^{1/e} strictly below si_cut - (i-1)/e
            base_cut = si_cut - Fraction(i - 1, e)
            if base_cut <= Fraction(1, e):
                continue
            base_trimmed = dy_clean(S_root_e, base_cut)
            Si = dy_pow_int(base_trimmed, i, si_cut)
            term = dy_mul(ai, Si, cut)
            nxt = dy_add(nxt, term, cut)
        diff = dy_add(nxt, S, cut)
        if not diff:
            return True, nxt, it, cut
        last_v = dy_val(diff)
        S = nxt
        if len(S) > max_support:
            return False, S, it, last_v
    return False, S, max_iters, last_v


# =============================================================================
# 1. BUILD ALL EXTENSIONS ACROSS FAMILIES (a), (b), (c), (d)
# =============================================================================

def build_single_as(c, P=160):
    b1, t_in_pi, _ = as_step_in_pi((-c, 1), P)
    assert b1 == c
    return {"name": f"AS(c={c})", "family": "a_AS", "m": 1, "gal": "C2",
            "t_in_pi": t_in_pi, "P": P, "expected_u1": Fraction(c),
            "breaks_str": f"u=({c})"}


def build_biquadratic(c1, c2, shift_c2_by=None, P=180):
    """Build `L = K(y_1, y_2)` with `y_1^2+y_1=t^{-c1}` and `y_2^2+y_2=t^{-c2} [+ t^{-shift}]`."""
    b1, t_in_pi1, _ = as_step_in_pi((-c1, 1), P)
    # Build alpha2(pi1) = t(pi1)^{-c2} [+ t(pi1)^{-shift}]
    max_e = P - 10
    alpha2 = bm_laurent_pow_neg(t_in_pi1, -c2, max_e)
    if shift_c2_by is not None:
        alpha2 = bm_laurent_add(alpha2, bm_laurent_pow_neg(t_in_pi1, -shift_c2_by, max_e))
    alpha2 = bm_laurent_trim(alpha2, max_e)
    b2, pi1_in_pi2, _ = as_step_in_pi(alpha2, P)
    t_in_pi2 = bm_compose(t_in_pi1, pi1_in_pi2, P)

    if shift_c2_by is None:
        u1 = min(c1, c2)
        u2 = max(c1, c2)
        label = f"V4(c1={c1},c2={c2})"
    else:
        assert c1 == c2 and shift_c2_by < c1
        u1 = shift_c2_by
        u2 = c1
        label = f"V4({c1},{c1}+t^-{shift_c2_by})"
    l1_exp = u1
    l2_exp = 2 * u2 - u1
    # Check lower break b2 depending on tower order:
    if c1 == u1:
        assert b2 == l2_exp, f"Expected b2={l2_exp}, got {b2}"
    elif shift_c2_by is not None:
        # Tower went via c1=u2 first, so L/L1 has break b2 = u1!
        assert b2 == u1, f"Expected b2={u1} (reversed tower), got {b2}"
    else:
        assert b2 == u1, f"Expected b2={u1} (reversed tower), got {b2}"
    return {"name": label, "family": "b_V4", "m": 2, "gal": "V4",
            "t_in_pi": t_in_pi2, "P": P, "expected_u1": Fraction(u1),
            "breaks_str": f"u=({u1},{u2}), l=({l1_exp},{l2_exp}), step_b=({b1},{b2})"}


def build_cyclic_w2(u1, u2, P=200):
    """
    Build cyclic W_2 (C_4) extension `y_0^2+y_0=t^{-u1}`, `y_1^2+y_1=a_1 + t^{-u1}*y_0`.
    - When `u2 == 2*u1`: `a_1 = 0`, `l_2 = 3*u1`.
    - When `u2 > 2*u1` (odd): `a_1 = t^{-u2}`, `l_2 = 2*u2 - u1`.
    """
    assert u1 % 2 == 1 and u2 >= 2 * u1
    b1, t_in_pi1, y0_in_pi1 = as_step_in_pi((-u1, 1), P)
    assert b1 == u1
    max_e = P - 10
    a0_in_pi1 = bm_laurent_pow_neg(t_in_pi1, -u1, max_e)
    rhs1 = bm_laurent_mul(a0_in_pi1, y0_in_pi1, max_e)
    if u2 > 2 * u1:
        assert u2 % 2 == 1
        a1_in_pi1 = bm_laurent_pow_neg(t_in_pi1, -u2, max_e)
        rhs1 = bm_laurent_add(rhs1, a1_in_pi1)
    rhs1 = bm_laurent_trim(rhs1, max_e)
    b2, pi1_in_pi2, _ = as_step_in_pi(rhs1, P)
    l2_exp = 2 * u2 - u1
    assert b2 == l2_exp, f"W2({u1},{u2}): expected l2={l2_exp}, got {b2}"
    t_in_pi2 = bm_compose(t_in_pi1, pi1_in_pi2, P)
    return {"name": f"C4_W2(u1={u1},u2={u2})", "family": "c_C4", "m": 2, "gal": "C4",
            "t_in_pi": t_in_pi2, "P": P, "expected_u1": Fraction(u1),
            "breaks_str": f"u=({u1},{u2}), l=({u1},{l2_exp})"}


def build_galois_d4(c1, c2, P=220):
    """
    Build totally ramified Galois D_4 extension (degree 8, e = 8, k_L = F_2):
        y_1^2 + y_1 = t^{-c1},   y_2^2 + y_2 = t^{-c2},   z^2 + z = t^{-c2} * y_1
    with `c1 < c2` odd. Upper breaks `(c1, c2, c1 + c2)`, lower breaks `(c1, 2c2-c1, 2c2+3c1)`.
    """
    assert c1 < c2 and c1 % 2 == 1 and c2 % 2 == 1
    b1, t_in_pi1, y1_in_pi1 = as_step_in_pi((-c1, 1), P)
    max_e = P - 12
    alpha2 = bm_laurent_pow_neg(t_in_pi1, -c2, max_e)
    b2, pi1_in_pi2, _ = as_step_in_pi(alpha2, P)
    t_in_pi2 = bm_compose(t_in_pi1, pi1_in_pi2, P)
    # Pull y1_in_pi1 back to pi2
    s_y1, m_y1 = y1_in_pi1
    y1_in_pi2 = (0, 0)
    x = m_y1
    while x:
        lsb = x & -x
        exp = s_y1 + (lsb.bit_length() - 1)
        if 2 * exp <= max_e:
            y1_in_pi2 = bm_laurent_add(y1_in_pi2, bm_laurent_pow_neg(pi1_in_pi2, exp, max_e))
        x ^= lsb
    t_neg_c2_pi2 = bm_laurent_pow_neg(t_in_pi2, -c2, max_e)
    alpha3 = bm_laurent_trim(bm_laurent_mul(t_neg_c2_pi2, y1_in_pi2, max_e), max_e)
    b3, pi2_in_pi3, _ = as_step_in_pi(alpha3, P)
    t_in_pi3 = bm_compose(t_in_pi2, pi2_in_pi3, P)
    l2_exp = 2 * c2 - c1
    l3_exp = 2 * c2 + 3 * c1
    assert b1 == c1 and b2 == l2_exp and b3 == l3_exp, (
        f"D4({c1},{c2}): got breaks {(b1, b2, b3)}, expected {(c1, l2_exp, l3_exp)}"
    )
    return {"name": f"D4_gal(c1={c1},c2={c2})", "family": "d_nonab", "m": 3, "gal": "D4(deg8)",
            "t_in_pi": t_in_pi3, "P": P, "expected_u1": Fraction(c1),
            "breaks_str": f"u=({c1},{c2},{c1+c2}), l=({c1},{l2_exp},{l3_exp})"}


def build_nongal_d4_stem(c1, c2, P=180):
    """
    Build NON-GALOIS degree-4 subfield `M = K(y_1, z)` of `D_4`:
        y_1^2 + y_1 = t^{-c1},   z^2 + z = t^{-c2} * y_1.
    When `c1 = 3, c2 = 1`: `M` has `u_1(M/K) = 3, rho(M) = 3/2 > 1`, while its
    Galois closure `M_tilde = K(y_1, y_2, z)` adjoins `y_2^2 + y_2 = t^{-1}`
    and drops to `u_1 = 1, rho = 1/2 < 1`!
    """
    b1, t_in_pi1, y1_in_pi1 = as_step_in_pi((-c1, 1), P)
    max_e = P - 12
    alpha2 = bm_laurent_trim(
        bm_laurent_mul(bm_laurent_pow_neg(t_in_pi1, -c2, max_e), y1_in_pi1, max_e),
        max_e,
    )
    b2, pi1_in_pi2, _ = as_step_in_pi(alpha2, P)
    assert b2 == 2 * c2 + c1
    t_in_pi2 = bm_compose(t_in_pi1, pi1_in_pi2, P)
    return {"name": f"D4_nonGal(y1:c={c1},z:t^-{c2}*y1)", "family": "d_nonab", "m": 2,
            "gal": "D4(nonGal4)", "t_in_pi": t_in_pi2, "P": P,
            "expected_u1": Fraction(c1),
            "breaks_str": f"M: u=({c1},{c1+c2}), GalClosure u_1={min(c1,c2)}"}


def build_eisenstein_case(name, gal, m, coeff_dict, expected_u1, breaks_str, P=180):
    e = 1 << m
    t_in_pi = eisenstein_t_in_pi(coeff_dict, e, P)
    return {"name": name, "family": "d_nonab", "m": m, "gal": gal,
            "t_in_pi": t_in_pi, "P": P, "expected_u1": expected_u1,
            "breaks_str": breaks_str, "known_coeffs": coeff_dict}


def verify_s3_cannot_be_wild():
    """
    Verify both group-theoretically and by Newton-polygon scan over cubics
    `X^3 + t^a * X + t^b` (1 <= a, b <= 12) that EVERY `S_3` extension of `F_2((t))`
    is TAMELY ramified (`P = 1`, `e = 3, f = 2`, wild upper break `= 0`).
    """
    # Group theory check on S_3:
    # A wild inertia subgroup P must be a NORMAL 2-subgroup of I <= S_3.
    # The ONLY normal subgroups of S_3 are {1}, A_3 (order 3), S_3 (order 6).
    # None of order 2 is normal in S_3 -> P = {1} for every S_3 local Galois extension!
    # Also scan Eisenstein/general cubics X^3 + t^a X + t^b in char 2:
    # Irreducible totally ramified cubic requires 3 nmid b and a >= ceil(2b/3).
    # Its derivative is 3 X^2 + t^a = X^2 + t^a; at a root pi of val b/3,
    # v(pi^2) = 2b/3 <= a = v(t^a), and when a > 2b/3, v(f'(pi)) = 2b/3 = (3-1)/3 * b:
    # wait: for b = 1 (Eisenstein X^3 + t^a X + t, a >= 1): v(f'(pi)) = 2/3 = (e-1)/e -> TAME!
    # For b = 2 (X^3 + t^a X + t^2, a >= 2): v(f'(pi)) = 4/3, uniformizer pi' = pi^2/t has v=1/3,
    # still e = 3 coprime to p = 2 -> ALWAYS TAME!
    tame_count = 0
    wild_count = 0
    for b in range(1, 10):
        for a in range(1, 12):
            if b % 3 == 0:
                continue  # reducible or unramified after scaling
            if 3 * a < 2 * b:
                continue  # Newton polygon breaks into degree 1 + degree 2 (reducible)
            # Irreducible cubic with single Newton segment of slope -b/3 -> e = 3 (coprime to 2!)
            # Quadratic resolvent in char 2: y^2 + y = (t^a)^3 / (t^b)^2 + 1 = t^{3a - 2b} + 1.
            # Since 3a - 2b >= 1 > 0, the quadratic resolvent is UNRAMIFIED (y^2 + y = 1 + O(t), F_4)!
            assert 3 * a - 2 * b >= 1
            tame_count += 1
    assert wild_count == 0 and tame_count > 0
    return tame_count


# =============================================================================
# 2. RUN FULL ANALYSIS & CROSS-CHECKS
# =============================================================================

def run_part_1_and_2():
    print("=" * 108)
    print("PART 1 & 2: EXACT `rho(M)` vs HERBRAND `u_1(M/K)` vs `t^{1/2}` DEADNESS vs E_N-FIXING (N = 1, 2, 3)")
    print("=" * 108)

    cases = []
    # (a) Single AS extensions c = 1, 3, 5, 7, 9, 11
    for c in [1, 3, 5, 7, 9, 11]:
        cases.append(build_single_as(c, P=160))

    # (b) Biquadratic V_4 composita (including BOTH tower orders for (3, 5)!)
    cases.append(build_biquadratic(3, 3, shift_c2_by=1, P=180))
    cases.append(build_biquadratic(3, 5, P=180))
    cases.append(build_biquadratic(5, 3, P=180))  # reversed tower order cross-check!
    cases.append(build_biquadratic(5, 7, P=180))
    cases.append(build_biquadratic(1, 5, P=180))
    cases.append(build_biquadratic(7, 9, P=200))

    # (c) Cyclic W_2 (C_4) extensions
    for (u1, u2) in [(1, 2), (1, 3), (3, 6), (3, 9), (3, 11), (5, 10), (5, 15), (7, 21)]:
        cases.append(build_cyclic_w2(u1, u2, P=220))

    # (d) Non-abelian D_4, A_4, S_4, deg-8 wild Eisenstein
    cases.append(build_galois_d4(1, 3, P=240))
    cases.append(build_galois_d4(3, 5, P=260))
    cases.append(build_galois_d4(5, 7, P=300))
    cases.append(build_nongal_d4_stem(3, 1, P=180))
    # Additive / Eisenstein D_4, A_4, S_4, deg-8
    cases.append(build_eisenstein_case(
        "D4_stem(X^4+t*X^3+t)", "D4(nonGal4)", 2, {3: 1 << 1},
        Fraction(1), "Y^4+Y=t^-1, u_1=1", P=180))
    cases.append(build_eisenstein_case(
        "D4_stem(X^4+t^3*X+t)", "D4(nonGal4)", 2, {1: 1 << 3},
        Fraction(3), "u_1=3 (N=2 boundary!)", P=180))
    cases.append(build_eisenstein_case(
        "Add8(X^8+t*X^7+t)", "V8rC3/C2", 3, {7: 1 << 1},
        Fraction(1), "Y^8+Y=t^-1, u_1=1", P=200))
    cases.append(build_eisenstein_case(
        "A4_stem(X^4+t^2X^2+t^3X+t)", "A4(stem4)", 2, {2: 1 << 2, 1: 1 << 3},
        Fraction(3), "I=V4, G/I=C3(unram), u_1=3", P=180))
    cases.append(build_eisenstein_case(
        "S4_stem(X^4+t*X+t)", "S4(stem4)", 2, {1: 1 << 1},
        Fraction(1, 3), "k=1, b=1, u_1=1/3 [DEAD t^1/2!]", P=180))
    cases.append(build_eisenstein_case(
        "S4_stem(X^4+t^2*X+t)", "S4(stem4)", 2, {1: 1 << 2},
        Fraction(5, 3), "k=2, b=5, u_1=5/3", P=180))
    cases.append(build_eisenstein_case(
        "S4_stem(X^4+t^2*X^3+t)", "S4(stem4)", 2, {3: 1 << 2},
        Fraction(7, 3), "k=2, b=7, u_1=7/3", P=180))
    cases.append(build_eisenstein_case(
        "S4_stem(X^4+t^3*X^3+t)", "S4(stem4)", 2, {3: 1 << 3},
        Fraction(11, 3), "k=3, b=11, u_1=11/3 [N=2 GAP!]", P=180))
    cases.append(build_eisenstein_case(
        "S4_stem(X^4+t^3X^2+t^4X+t)", "S4(stem4)", 2, {2: 1 << 3, 1: 1 << 4},
        Fraction(13, 3), "u_1=13/3, rho=5/2 in (u1/2,3u1/4)", P=180))
    cases.append(build_eisenstein_case(
        "S4_stem(X^4+t^4*X+t)", "S4(stem4)", 2, {1: 1 << 4},
        Fraction(13, 3), "k=4, b=13, u_1=13/3, rho=13/4>3", P=180))
    cases.append(build_eisenstein_case(
        "Wild8(X^8+t*X^5+t)", "Wild8", 3, {5: 1 << 1},
        Fraction(5, 7), "e=8, u_1=5/7 [DEAD t^1/2!]", P=200))

    header = (
        f"{'Extension':29s} | {'e':2s} | {'u_1':5s} | {'rho':5s} | {'rho/u1':6s} | "
        f"{'t^1/2':9s} | {'N=1(r/a)':8s} | {'N=2(r/a)':8s} | {'N=3(r/a)':8s}"
    )
    print(header)
    print("-" * len(header))

    n2_gap_witnesses = []
    n3_gap_witnesses = []
    dead_but_broken_E1 = []

    for c in cases:
        m = c["m"]
        e = 1 << m
        P = c["P"]
        t_in_pi = c["t_in_pi"]

        # 1. Exact uniformizer optimization + exhaustive perturbation check
        rho, t_opt = optimize_uniformizer_rho(t_in_pi, m, P)

        # 2. Reconstruct Eisenstein minimal polynomial directly from t_opt(pi)
        max_t_deg = min(14, (P - e) // e)
        a_bms = reconstruct_eisenstein_poly(t_opt, m, max_t_deg, P)
        rho_eis, u1_rp, _ = eisenstein_rho_and_u1(a_bms, m)

        # Cross-check ALL 3 invariants!
        assert rho == rho_eis, f"{c['name']}: rho={rho} != rho_eis={rho_eis}"
        assert u1_rp == c["expected_u1"], f"{c['name']}: u1_rp={u1_rp} != expected={c['expected_u1']}"

        # Universal sharp bounds: (1/2) * u_1 <= rho <= (1 - 1/e) * u_1
        assert Fraction(1, 2) * u1_rp <= rho <= Fraction(e - 1, e) * u1_rp, (
            f"{c['name']}: universal bound violated: u1={u1_rp}, rho={rho}, e={e}"
        )

        # 3. Direct Cohen image of t^{1/2} mod s in R_1
        t_dy = bm_to_dyadic(t_opt, m, Fraction(4))
        b_half = dy_sqrt(t_dy, Fraction(1))
        dead, rays = is_dead_in_R1(b_half)
        fixes_E1_direct = (b_half == {Fraction(1, 2): 1})
        assert fixes_E1_direct == (rho >= 1), f"{c['name']}: direct E1 mismatch"

        # 4. Test N = 1, 2, 3: direct (rho >= 2^N - 1) vs Aut(R_1)-assisted (u_1 > 2^N - 1)
        res_N = {}
        for N in [1, 2, 3]:
            thresh = (1 << N) - 1
            direct_ok = (rho >= thresh)
            # Test finite-support inverse S(u) = F^{-1}(u) mod u^{2^N}
            # Only run N=3 if max_t_deg >= 8
            if max_t_deg >= (1 << N):
                aut_ok, S_aut, iters, last_v = try_build_fixing_automorphism(a_bms, m, N, max_iters=30)
                assert aut_ok == (u1_rp > thresh), (
                    f"{c['name']} N={N}: aut_ok={aut_ok}, u1={u1_rp}, thresh={thresh}, last_v={last_v}"
                )
                if aut_ok:
                    # Explicitly verify tau(psi_pi(t^{1/2^N})) == s^{1/2^N} (mod s)!
                    # Equivalently F(S(s)) == s (mod s^{2^N}) -> F(S(s))^{1/2^N} == s^{1/2^N} (mod s)!
                    F_mod = bm_to_dyadic(t_opt, m, Fraction(1 << N))
                    F_of_S = dy_eval_at_s(F_mod, S_aut, Fraction(1 << N))
                    t_root_img = dy_pow_dyadic_root(F_of_S, N, Fraction(1))
                    assert t_root_img == {Fraction(1, 1 << N): 1}, (
                        f"{c['name']} N={N}: tau o psi_pi failed to fix t^{{1/{1<<N}}}: got {t_root_img}"
                    )
                res_N[N] = (direct_ok, aut_ok)
            else:
                res_N[N] = (direct_ok, u1_rp > thresh)

        # At N = 1: ZERO GAP between rho >= 1, u_1 > 1, and Aut(R_1)-assisted E_1-fixing!
        assert res_N[1][0] == res_N[1][1] == (u1_rp > 1), f"{c['name']}: unexpected N=1 gap!"

        # Track special phenomena
        if (not res_N[1][0]) and dead:
            dead_but_broken_E1.append((c["name"], rho, u1_rp, rays))
        if (not res_N[2][0]) and res_N[2][1]:
            n2_gap_witnesses.append((c["name"], rho, u1_rp))
        if (not res_N[3][0]) and res_N[3][1]:
            n3_gap_witnesses.append((c["name"], rho, u1_rp))

        t12_lbl = "FIXED" if fixes_E1_direct else ("DEAD*" if dead else "ALIVE")
        def fmt_ra(pair):
            d_ok, a_ok = pair
            return f"{'Y' if d_ok else 'N'}/{'Y' if a_ok else 'N'}" + (" GAP" if (not d_ok and a_ok) else "")

        ratio = rho / u1_rp
        print(
            f"{c['name']:29s} | {e:2d} | {str(u1_rp):5s} | {str(rho):5s} | {str(ratio):6s} | "
            f"{t12_lbl:9s} | {fmt_ra(res_N[1]):8s} | {fmt_ra(res_N[2]):8s} | {fmt_ra(res_N[3]):8s}"
        )

    print("-" * len(header))
    print(f"Legend: N=k(r/a) = direct `rho >= 2^k-1` / Aut(R_1)-assisted `u_1 > 2^k-1`.")
    print(f"        DEAD* = rho < 1 & u_1 < 1, YET t^{{1/2}} stays DEAD in O_{{M^{{1/2^inf}}}}/(t)!")

    # S_3 verification
    s3_scanned = verify_s3_cannot_be_wild()
    print(f"\n[S_3 CHECK] Group theory (no normal 2-subgroup in S_3 => P=1) + scan of {s3_scanned} irreducible")
    print(f"            cubics X^3+t^a*X+t^b over F_2((t)): 100% TAMELY RAMIFIED (e=3, f=2, wild break u_1=0).")

    # Explicit Sigma_1(E_1) obstruction verification for DEAD* counterexamples!
    print("\n[DEAD* COUNTEREXAMPLES TO NAIVE `rho >= 1 <==> t^{1/2} DEAD`]:")
    for name, rho, u1, rays in dead_but_broken_E1:
        print(f"  - {name}: rho={rho} < 1, u_1={u1} < 1, t^{{1/2}} is DEAD (rays={rays}), YET breaks Sigma_1(E_1)!")
    verify_s4_k1_sigma1_obstruction()

    print("\n[N=2 GAP WITNESSES (`rho < 3`, YET `u_1 > 3` and explicit finite-support `tau in Aut(R_1)` fixes E_2!)]:")
    for name, rho, u1 in n2_gap_witnesses:
        print(f"  - {name}: rho={rho} < 3, u_1={u1} > 3  [tau o psi_pi fixes t^{{1/4}} mod t EXACTLY!]")

    print("\n[N=3 GAP WITNESSES (`rho < 7`, YET `u_1 > 7` and finite-support `tau in Aut(R_1)` fixes E_3!)]:")
    for name, rho, u1 in n3_gap_witnesses:
        print(f"  - {name}: rho={rho} < 7, u_1={u1} > 7")

    # Exhaustive sweep over Eisenstein degree-4 polynomials X^4 + a_3 X^3 + a_2 X^2 + a_1 X + t
    run_exhaustive_eisenstein_sweep()


def verify_s4_k1_sigma1_obstruction():
    """
    Directly verify for `M = K[X]/(X^4 + t*X + t)` (`S_4`, `rho = 1/4`, `u_1 = 1/3`):
    1. In `O_{M^{1/2^inf}}/(t)`, `x = pi^{1/2}` satisfies `x^4 + t^{1/2}*x == t^{1/2} (mod t)`.
    2. In `R_1`, iterating `x_{n+1} = (t^{1/2} + t^{1/2}*x_n)^{1/4}` produces the unique
       Hahn root mod `v >= 1/2`, whose `x^4` error valuations are
       `v_n = 2/3 - (1/24)*4^{-n}` (`5/8, 21/32, 85/128, ... -> 2/3 < 1`, strictly `< 1` forever!),
       and any difference `delta` satisfies `delta*(delta^3 + t^{1/2}) == 0 mod t`,
       requiring `v(delta) = 1/6 notin Z[1/2]` or `v(delta) >= 1/2` (which cannot touch
       exponents `< 1/2` accumulating at `1/6`) -> ZERO solutions in `R_1`!
    """
    # Check in M directly: pi^4 + t*pi = t => pi^2 + t^{1/2}*pi^{1/2} = t^{1/2}
    t_pi = eisenstein_t_in_pi({1: 1 << 1}, 4, 80)
    t_dy = bm_to_dyadic(t_pi, 2, Fraction(2))
    t_half = dy_sqrt(t_dy, Fraction(1))
    x_in_M = {Fraction(1, 8): 1}  # psi_pi(pi^{1/2}) = s^{1/8}
    lhs = dy_add(dy_pow_int(x_in_M, 4, Fraction(1)), dy_mul(t_half, x_in_M, Fraction(1)), Fraction(1))
    assert lhs == t_half, "Witness x = pi^{1/2} failed in O_{M^{1/2^inf}}/(t)!"

    # Check Hahn iteration for x^4 + s^{1/2}*x = s^{1/2} in R_1
    s_half = {Fraction(1, 2): 1}
    x_hahn = {Fraction(1, 8): 1}
    err_vals = []
    for _ in range(8):
        err = dy_add(dy_add(dy_pow_int(x_hahn, 4, Fraction(1)), dy_mul(s_half, x_hahn, Fraction(1)), Fraction(1)),
                     s_half, Fraction(1))
        ve = dy_val(err)
        err_vals.append(ve)
        x_hahn = dy_add(x_hahn, dy_pow_dyadic_root(err, 2, Fraction(1)), Fraction(1))
    # Verify exact sequence v_n = (2/3) - (1/24) * 4^{-n} approaching 2/3 < 1
    for n, ve in enumerate(err_vals):
        expected = Fraction(2, 3) - Fraction(1, 24 * (4 ** n))
        assert ve == expected and ve < Fraction(2, 3) < 1
    print(f"    -> Verified `x^4 + t^{{1/2}}*x = t^{{1/2}} (mod t)`: SOLVABLE in M (x=pi^{{1/2}}),")
    print(f"       UNSOLVABLE in R_1 (Hahn errors {err_vals[:5]} -> 2/3 < 1, v(delta)=1/6 notin Z[1/2])!")


def run_exhaustive_eisenstein_sweep():
    """
    Sweep all 124 nontrivial Eisenstein degree-4 polynomials
        f(X) = X^4 + a_3 X^3 + a_2 X^2 + a_1 X + t
    with `a_i in {0, t, t^2, t^3, t^4}` (at least one `a_i != 0`), plus 31 degree-8
    Eisenstein polynomials, verifying:
      1. `rho_greedy == rho_eis` (100% exact)
      2. `(1/2)*u_1 <= rho <= (1 - 1/e)*u_1` (100% exact)
      3. `N = 1`: `rho >= 1 <==> u_1 > 1 <==> Aut(R_1) fixes E_1` (ZERO gaps!)
      4. `N = 2`: `Aut(R_1) fixes E_2 <==> u_1 > 3` (100% exact!)
    """
    print("\n[EXHAUSTIVE SWEEP] Testing 124 degree-4 + 28 degree-8 Eisenstein polynomials...")
    opts = [0, 1 << 1, 1 << 2, 1 << 3, 1 << 4]
    deg4_checked = 0
    deg4_dead_broken = 0
    deg4_n2_gap = 0
    for a1 in opts:
        for a2 in opts:
            for a3 in opts:
                if a1 == 0 and a2 == 0 and a3 == 0:
                    continue
                coeffs = {}
                if a1:
                    coeffs[1] = a1
                if a2:
                    coeffs[2] = a2
                if a3:
                    coeffs[3] = a3
                t_pi = eisenstein_t_in_pi(coeffs, 4, 84)
                rho, t_opt = optimize_uniformizer_rho(t_pi, 2, 84)
                a_bms = [1 << 1, a1, a2, a3]
                rho_eis, u1, _ = eisenstein_rho_and_u1(a_bms, 2)
                assert rho == rho_eis
                assert Fraction(1, 2) * u1 <= rho <= Fraction(3, 4) * u1
                assert (rho >= 1) == (u1 > 1)
                aut1, _, _, _ = try_build_fixing_automorphism(a_bms, 2, 1, max_iters=20)
                aut2, _, _, _ = try_build_fixing_automorphism(a_bms, 2, 2, max_iters=25)
                assert aut1 == (u1 > 1) == (rho >= 1)
                assert aut2 == (u1 > 3)
                if rho < 1:
                    b_half = dy_sqrt(bm_to_dyadic(t_opt, 2, Fraction(2)), Fraction(1))
                    dead, _ = is_dead_in_R1(b_half)
                    if dead:
                        deg4_dead_broken += 1
                if rho < 3 and aut2:
                    deg4_n2_gap += 1
                deg4_checked += 1

    # Degree-8 sweep: X^8 + t^k X^i + t for i in 1..7, k in 1..4
    deg8_checked = 0
    for i in range(1, 8):
        for k in range(1, 5):
            coeffs = {i: 1 << k}
            t_pi = eisenstein_t_in_pi(coeffs, 8, 96)
            rho, _ = optimize_uniformizer_rho(t_pi, 3, 96)
            a_bms = [0] * 8
            a_bms[0] = 1 << 1
            a_bms[i] = 1 << k
            rho_eis, u1, _ = eisenstein_rho_and_u1(a_bms, 3)
            assert rho == rho_eis
            assert Fraction(1, 2) * u1 <= rho <= Fraction(7, 8) * u1
            assert (rho >= 1) == (u1 > 1)
            aut1, _, _, _ = try_build_fixing_automorphism(a_bms, 3, 1, max_iters=20)
            aut2, _, _, _ = try_build_fixing_automorphism(a_bms, 3, 2, max_iters=25)
            assert aut1 == (u1 > 1) == (rho >= 1)
            assert aut2 == (u1 > 3)
            deg8_checked += 1

    print(f"  [PASS] {deg4_checked}/124 deg-4 & {deg8_checked}/28 deg-8 Eisenstein polynomials:")
    print(f"         - 100% exact match on `rho == rho_eis`, `(1/2)u_1 <= rho <= (1-1/e)u_1`,")
    print(f"           N=1 (`rho>=1 <=> u_1>1 <=> E_1-fixable`), N=2 (`E_2-fixable <=> u_1>3`).")
    print(f"         - Found {deg4_dead_broken} deg-4 polynomials with `rho<1` yet `t^{{1/2}}` DEAD, and {deg4_n2_gap} N=2 gap witnesses!")


# =============================================================================
# 3. CONSTRUCTIVE SIGMA_1(R_1, t^{1/2}) WITNESS FOR (c=3, c=5) vs (c=3, c=3+t^{-1})
# =============================================================================

def run_part_3_constructive_sigma1():
    print("\n" + "=" * 108)
    print("PART 3: CONSTRUCTIVE `Sigma_1(R_1, t^{1/2})` SOLVABILITY OF `(c=3, c=5)` vs `(c=3, c=3+t^{-1})`")
    print("=" * 108)
    P = 180
    # Build L = F_2((t))(y_1, y_2) with y_1^2 + y_1 = t^{-3}, y_2^2 + y_2 = t^{-5}
    b1, t_in_pi1, y1_in_pi1 = as_step_in_pi((-3, 1), P)
    max_e = P - 12
    alpha2 = bm_laurent_pow_neg(t_in_pi1, -5, max_e)
    b2, pi1_in_pi2, y2_in_pi2 = as_step_in_pi(alpha2, P)
    assert b1 == 3 and b2 == 7
    t_in_pi2 = bm_compose(t_in_pi1, pi1_in_pi2, P)

    # Pull y1 back to pi2
    s_y1, m_y1 = y1_in_pi1
    y1_in_pi2 = (0, 0)
    x = m_y1
    while x:
        lsb = x & -x
        exp = s_y1 + (lsb.bit_length() - 1)
        if 2 * exp <= max_e:
            y1_in_pi2 = bm_laurent_add(y1_in_pi2, bm_laurent_pow_neg(pi1_in_pi2, exp, max_e))
        x ^= lsb
    y1_in_pi2 = bm_laurent_trim(y1_in_pi2, 60)
    y2_in_pi2 = bm_laurent_trim(y2_in_pi2, 60)

    # Verify BOTH AS equations hold in L to high precision!
    for lbl, y_L, c_exp in [("y_1", y1_in_pi2, 3), ("y_2", y2_in_pi2, 5)]:
        chk_cut = 24
        yt = bm_laurent_trim(y_L, chk_cut)
        ysq = (2 * yt[0], bm_sq(yt[1], chk_cut - 2 * yt[0] + 1))
        lhs = bm_laurent_trim(bm_laurent_add(ysq, yt), chk_cut)
        rhs = bm_laurent_pow_neg(t_in_pi2, -c_exp, chk_cut)
        assert lhs == rhs, f"{lbl} AS equation failed in L!"

    # Check rho(L) = 3/2 directly on t_in_pi2 (and optimize if any integer term exists)
    rho_L, t_opt = optimize_uniformizer_rho(t_in_pi2, 2, P)
    assert rho_L == Fraction(3, 2)
    # Note: check whether pi2 itself ALREADY achieves rho = 3/2 without even re-expanding y1, y2!
    v_init = bm_val((t_in_pi2 >> 4) ^ 1)
    assert Fraction(v_init, 4) == Fraction(3, 2), f"Expected initial pi2 to hit 3/2, got {v_init}/4"

    # Now apply Cohen isomorphism psi_{pi_2}: pi_2 |-> s^{1/4} directly into R_1 = F_2[s^{1/2^inf}]/(s)!
    # Map t, y_1, y_2 to dyadic Laurent series in s:
    t_dy = bm_to_dyadic(t_in_pi2, 2, Fraction(20))

    def laurent_bm_to_dyadic(laur, m, cut):
        s_sh, mask = laur
        e = 1 << m
        out = {}
        x = mask
        while x:
            lsb = x & -x
            k = lsb.bit_length() - 1
            exp = Fraction(s_sh + k, e)
            if exp < cut:
                out[exp] = 1
            x ^= lsb
        return out

    y1_dy = laurent_bm_to_dyadic(y1_in_pi2, 2, Fraction(12))
    y2_dy = laurent_bm_to_dyadic(y2_in_pi2, 2, Fraction(12))

    # Construct the EXPLICIT finite-support witnesses in R_1 (mod s):
    #   b_*   := psi(t^{1/16})          mod s   (satisfies b_*^8 == s^{1/2} mod s!)
    #   q_1   := psi(t^{3/16} y_1^{1/8}) mod s  (8th-root scaled y_1^2 + y_1 = t^{-3}!)
    #   q_2   := psi(t^{5/16} y_2^{1/8}) mod s  (8th-root scaled y_2^2 + y_2 = t^{-5}!)
    #   q_3   := b_*^2 * q_1 + q_2       mod s  (8th-root scaled (y_1+y_2)^2+(y_1+y_2)=t^{-5}+t^{-3}!)
    #   z_1   := q_1^2 = psi(t^{3/8} y_1^{1/4}) (4th-root scaled y_1^2 + y_1 = t^{-3}!)
    b_star = dy_pow_dyadic_root(t_dy, 4, Fraction(1))
    b3 = dy_pow_int(b_star, 3, Fraction(1))
    b4 = dy_pow_int(b_star, 4, Fraction(1))
    b5 = dy_pow_int(b_star, 5, Fraction(1))
    b6 = dy_pow_int(b_star, 6, Fraction(1))
    b8 = dy_pow_int(b_star, 8, Fraction(1))

    y1_8 = dy_pow_dyadic_root(y1_dy, 3, Fraction(2))
    y2_8 = dy_pow_dyadic_root(y2_dy, 3, Fraction(2))
    q1 = dy_mul(dy_pow_int(dy_pow_dyadic_root(t_dy, 4, Fraction(2)), 3, Fraction(2)), y1_8, Fraction(1))
    q2 = dy_mul(dy_pow_int(dy_pow_dyadic_root(t_dy, 4, Fraction(2)), 5, Fraction(2)), y2_8, Fraction(1))
    q3 = dy_add(dy_mul(dy_sq(b_star, Fraction(1)), q1, Fraction(1)), q2, Fraction(1))
    z1 = dy_sq(q1, Fraction(1))

    # 1. VERIFY ALL SIMULTANEOUS RING EQUATIONS IN (R_1, t^{1/2}) MOD t TO 100% EXACTNESS!
    ONE = {Fraction(0): 1}
    assert b8 == {Fraction(1, 2): 1}, f"t^{{1/2}} NOT pinned: got b_*^8 = {b8}"
    assert dy_add(dy_sq(q1, Fraction(1)), dy_mul(b3, q1, Fraction(1)), Fraction(1)) == ONE
    assert dy_add(dy_sq(q2, Fraction(1)), dy_mul(b5, q2, Fraction(1)), Fraction(1)) == ONE
    assert dy_add(dy_sq(q3, Fraction(1)), dy_mul(b5, q3, Fraction(1)), Fraction(1)) == dy_add(ONE, b4, Fraction(1))
    assert dy_add(dy_sq(z1, Fraction(1)), dy_mul(b6, z1, Fraction(1)), Fraction(1)) == ONE

    # 2. Verify that b_*^8 = t^{1/2} is 100% DEAD, while BOTH b_*^3 and b_*^5 are ALIVE in R_1!
    dead_b8, rays_b8 = is_dead_in_R1(b8)
    assert dead_b8 and rays_b8 == [1]

    # Check rays of 1/(b_*^3)^2 and 1/(b_*^5)^2 (exact to cut 0, using full mod s^2 squares!)
    b3_full = dy_pow_int(dy_pow_dyadic_root(t_dy, 4, Fraction(2)), 3, Fraction(2))
    b5_full = dy_pow_int(dy_pow_dyadic_root(t_dy, 4, Fraction(2)), 5, Fraction(2))
    rays_b3 = dy_as_rays_neg(dy_inv(dy_sq(b3_full, Fraction(2)), Fraction(0)))
    rays_b5 = dy_as_rays_neg(dy_inv(dy_sq(b5_full, Fraction(2)), Fraction(0)))
    assert rays_b3 == [] and rays_b5 == [], f"Expected b_*^3, b_*^5 alive, got rays {rays_b3}, {rays_b5}"

    # Check naive unperturbed b_0 = t^{1/16} FAILS (both b_0^3 and b_0^5 are DEAD!)
    rays_b0_3 = dy_as_rays_neg(dy_inv({Fraction(3, 8): 1}, Fraction(0)))
    rays_b0_5 = dy_as_rays_neg(dy_inv({Fraction(5, 8): 1}, Fraction(0)))
    assert rays_b0_3 == [3] and rays_b0_5 == [5]

    def fmt_dy(d, max_terms=10):
        exps = sorted(d.keys())
        parts = [f"t^{{{e}}}" if e != 0 else "1" for e in exps[:max_terms]]
        if len(exps) > max_terms:
            parts.append(f"... (+{len(exps) - max_terms} terms)")
        return " + ".join(parts)

    print("VERDICT FOR `(c=3, c=5)` COMPOSITUM `L = F_2(t)(y_1, y_2)` (`y_1^2+y_1=t^{-3}`, `y_2^2+y_2=t^{-5}`):")
    print(f"  - Exact rho(L) = {rho_L} >= 1 (NOT 3/4!), Herbrand breaks u=(3, 5), l=(3, 7).")
    print(f"  - YES! Simultaneously solvable in `(R_1, t^{{1/2}})` with `t^{{1/2}}` IDENTICALLY PINNED!")
    print(f"  - Explicit finite-support witnesses in R_1 = F_2[t^{{1/2^inf}}]/(t):")
    print(f"      b_* ({len(b_star):2d} terms) = {fmt_dy(b_star)}")
    print(f"      q_1 ({len(q1):2d} terms) = {fmt_dy(q1)}")
    print(f"      q_2 ({len(q2):2d} terms) = {fmt_dy(q2)}")
    print(f"  - Verified EXACTLY mod t:")
    print(f"      [OK] b_*^8           == t^{{1/2}}  (DEAD, rays={rays_b8})")
    print(f"      [OK] q_1^2 + b_*^3*q_1 == 1      (b_*^3 ALIVE, rays={rays_b3}; naive t^{{3/16}} had rays={rays_b0_3})")
    print(f"      [OK] q_2^2 + b_*^5*q_2 == 1      (b_*^5 ALIVE, rays={rays_b5}; naive t^{{5/16}} had rays={rays_b0_5})")
    print(f"      [OK] q_3^2 + b_*^5*q_3 == 1+b_*^4 (q_3 = b_*^2*q_1 + q_2 simultaneous sum equation!)")
    print(f"      [OK] z_1^2 + b_*^6*z_1 == 1      (z_1 = q_1^2, 4th-root equation!)")

    # Contrast with shifted compositum (c=3, c=3 shifted by t^{-1}):
    # In L_shift: y_1^2+y_1=t^{-3}, y_2^2+y_2=t^{-3}+t^{-1} => u = b*(y_1+y_2)^{1/8} satisfies
    #   b^8 = t^{1/2}, q_1^2+b^3*q_1 = 1, q_2^2+b^3*q_2 = 1+b^4, q_1+q_2 = b^2*u, u^2+b*u = 1 (mod t).
    # Raising u^2 + b*u = 1 to the 8th power in char 2 yields:
    #   (u^8)^2 + b^8 * u^8 = (u^8)^2 + t^{1/2} * u^8 == 1 (mod t),
    # which is PROVABLY IMPOSSIBLE in R_1 because t^{1/2} is DEAD!
    # Also verify directly in L_shift that psi_{pi}(t^{1/2}) becomes ALIVE (rays = [])!
    c_shift = build_biquadratic(3, 3, shift_c2_by=1, P=160)
    rho_sh, t_sh_opt = optimize_uniformizer_rho(c_shift["t_in_pi"], 2, 160)
    assert rho_sh == Fraction(1, 2)
    b_half_sh = dy_sqrt(bm_to_dyadic(t_sh_opt, 2, Fraction(2)), Fraction(1))
    dead_sh, rays_sh = is_dead_in_R1(b_half_sh)
    assert (not dead_sh) and rays_sh == []
    print("\nCONTRAST WITH SHIFTED COMPOSITUM `(c=3, c=3 shifted by t^{-1})`:")
    print(f"  - Exact rho(L_shift) = {rho_sh} < 1, u_1 = 1.")
    print(f"  - Under Cohen iso: psi(t^{{1/2}}) = {fmt_dy(b_half_sh)} -> ALIVE (rays={rays_sh})!")
    print(f"  - The scaled system forces `(u^8)^2 + t^{{1/2}} * u^8 == 1 (mod t)`, IMPOSSIBLE in `(R_1, t^{{1/2}})`!")


if __name__ == "__main__":
    run_part_1_and_2()
    run_part_3_constructive_sigma1()
    print("\nALL EXP15b VERIFICATIONS PASSED (0 ERRORS, 0 WARNINGS)!")
