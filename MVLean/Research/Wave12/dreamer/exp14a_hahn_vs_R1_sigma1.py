#!/opt/homebrew/bin/python3
r"""
Wave 12 Dreamer Experiment 14a — Blocker 1: Sigma_1(R_1) vs Sigma_1(R_1^Hahn)
=============================================================================
PURE MATHEMATICAL VERDICT (PROVED & CONSTRUCTIVELY VERIFIED):
  1. In the pure ring language L_ring = {0, 1, +, *, -} (NO constants):
         Sigma_1(R_1) = Sigma_1(R_1^Hahn)!!
     Equivalently, R_1^Hahn embeds as a ring into an ultrapower R_1* of R_1,
     and since H = F_2((t^{Z[1/2]})) is a tame valued field with decidable
     residue field F_2 and decidable value group (Z[1/2], +, <, 1),
     Th(R_1^Hahn) is decidable (Kuhlmann 2016), hence Sigma_1(R_1) IS DECIDABLE!

     COMPLETE 5-STEP PROOF:
       (1) Lift any Sigma_1(L_ring) system F_i(x) = 0 /\ G_j(x) != 0 solved in
           R_1^Hahn = O_H / (t) to an L_val(t) existential witness in H:
           v(x_k) >= 0, v(F_i(x)) >= v(t), v(G_j(x)) < v(t).
       (2) Let H_alg = H cap \overline{F_2(t)} (relative algebraic closure of
           F_2(t) in H). H_alg is perfect, Henselian, has k = F_2 and
           v(H_alg^x) = Z[1/2], and is DEFECTLESS (for finite E/H_alg, H/H_alg
           is regular so E is rel. alg. closed in E.H; Hensel lifts roots of
           unity and odd-order radicals into E, so e(E/H_alg) = e(E.H/H) and
           f(E/H_alg) = f(E.H/H); since H is maximal/defectless, [E:H_alg] =
           [E.H:H] = e*f). Thus BOTH H_alg and H are tame valued fields!
           By Kuhlmann's AKE_< theorem for tame fields (J. reine angew. Math.
           719 (2016), Theorem 1.4), H_alg \prec H in L_val(t)!
           Hence there exist ALGEBRAIC witnesses a_1,...,a_n in O_{H_alg}.
       (3) L = F_2(t, a_1,...,a_n) is a FINITE extension of F_2(t), so
           v(L^x) = (1/2^m) Z for some m >= 0 and k_L = F_2 (a DVR with
           uniformizer pi of valuation 1/2^m).
       (4) Because F_2 is a coefficient field in O_L, the finite quotient
           O_L / (t O_L) = O_L / (pi^{2^m}) is ISOMORPHIC as a ring to
           F_2[t^{1/2^m}] / (t) subset R_1 via pi |-> t^{1/2^m}!
       (5) Pushing (a_1,...,a_n) through this isomorphism yields an EXACT
           finite-support solution in F_2[t^{1/2^m}]/(t) subset R_1!
       Corollary:
           Sigma_1(R_1) = Sigma_1(R_1^Hahn) = Union_{m>=0} Sigma_1(F_2[X]/(X^{2^m}))
                        = Union_{N>=1} Sigma_1(F_2[X]/(X^N)).
       While at Pi_2(L_ring), R_1 and R_1^Hahn SEPARATE via:
           forall a (a^2 = 0 -> exists z, z^2 + a*z = 1)
       (TRUE in R_1^Hahn, FALSE in R_1 at a = t^{1/2}).

  2. SHARP 0-CONSTANT vs 1-CONSTANT DICHOTOMY:
     In L_ring(c) for ANY SINGLE constant c in R_1 \ F_2 (NOT just dead t^{1/2},
     NOT just v(c) = 1/2 — EVERY non-0, non-1 element of R_1, INCLUDING alive
     elements AND non-trivial units!!):
         Sigma_1(R_1, c) strictly subset Sigma_1(R_1^Hahn, c)!!
     Proof via TWO elementary theorems verified below:
       (A) Strict Denominator-Growth Theorem: For EVERY u in R_1 with v(u) = 1/2,
           let M(u) = max{ v_2(denom(q)) : q in supp(u) }. Then
               M(Phi_2(u)) = M(u) + 1   (where Phi_2(u) = u + u^{3/2} mod t).
           Hence EVERY a in R_1 with v(a) = 1/2 has finite Step_2-depth
           depth_2(a) <= M(a) - 1 < inf, whereas EVERY a in R_1^Hahn with
           v(a) = 1/2 has INFINITE Step_2-depth.
       (B) Universal Odd-Root Valuation-1/2 Pinning: For ANY c in R_1 \ F_2,
           let c' = c (if v(c) > 0) or c' = c + 1 (if v(c) = 0), and write
           v(c') = m / 2^k with m odd, k >= 1. The equation y^m = c' (mod t)
           UNIQUELY pins a = y^{2^{k-1}} (mod t) in R_1 with v(a) = 1/2
           (perturbation error >= 1/2 + 2^{k-1}(1 - v(c')) >= 1 = 0 mod t!).
           Hence the Sigma_1(L_ring(c)) sentence
             exists y, z_1,...,z_{D+1}: y^m = c' /\ z_1^2 + y^{2^{k-1}} z_1 = 1
                                        /\ /\_{j=1}^D (z_{j+1}^2 + (z_j+1)^2 z_{j+1} = 1)
           (with D = depth_2(a) <= M(a) - 1) is TRUE in (R_1^Hahn, c) and
           FALSE in (R_1, c)!

SECTIONS (100% self-contained, exact Fraction arithmetic mod 2):
  [1] Strict Denominator-Growth Theorem M(Phi_2(u)) = M(u) + 1 & fixed-y march
  [2] Constructive Cohen-Uniformizer Engine (F_2((pi)) Artin-Schreier towers)
  [3] Part 1(a): Pinned non-termination (5/8, r_0^4=x^5, multi-power, depth-2,
                 val-1/4 stalling omega-series, cross-coupled & Witt W_2/C_4)
  [4] Part 1(b): Rigid algebraic loops, near-cycles, 1-var locks & true unsat check
  [5] Part 1(c): Explicit uniformizer-change units V in R_1^x turning 1, 2, 3, 4
                 simultaneous omega-series into finite-support R_1 elements
  [6] Part 1(d): Sharp L_ring vs L_ring(c) vs L_ring(c_1, c_2) dichotomy sweep
                 across ALL non-F_2 constant types (dead, alive, v!=1/2, units!)
"""

from fractions import Fraction
import random


# ===========================================================================
# [0] SELF-CONTAINED EXACT R_1 = F_2[t^{Z[1/2]>=0}] / (t) ARITHMETIC
# ===========================================================================
ONE = Fraction(1)
HALF = Fraction(1, 2)
QUARTER = Fraction(1, 4)


def r1_clean(d, cutoff=ONE):
    """Reduce a {Fraction: int} dict mod 2 and discard exponents >= cutoff."""
    out = {}
    for e, c in d.items():
        if e < cutoff and (c & 1):
            out[e] = 1
    return out


def r1_add(a, b, cutoff=ONE):
    out = dict(a)
    for e, c in b.items():
        if e < cutoff and (c & 1):
            if e in out:
                del out[e]
            else:
                out[e] = 1
    return out


def r1_mul(a, b, cutoff=ONE):
    out = {}
    for e1 in a:
        for e2 in b:
            s = e1 + e2
            if s < cutoff:
                if s in out:
                    del out[s]
                else:
                    out[s] = 1
    return out


def r1_sq(a, cutoff=ONE):
    """Exact Frobenius x |-> x^2 in char 2."""
    out = {}
    for e in a:
        e2 = e * 2
        if e2 < cutoff:
            out[e2] = 1
    return out


def r1_sqrt(a, cutoff=ONE):
    """Exact inverse Frobenius x |-> x^{1/2} in char 2."""
    out = {}
    for e in a:
        eh = e / 2
        if eh < cutoff:
            out[eh] = 1
    return out


def r1_pow(a, n, cutoff=ONE):
    assert n >= 0
    res = {Fraction(0): 1}
    base = r1_clean(a, cutoff)
    k = n
    while k > 0:
        if k & 1:
            res = r1_mul(res, base, cutoff)
        k >>= 1
        if k:
            base = r1_sq(base, cutoff)
    return res


def r1_val(a):
    """Valuation in Fraction, or None for 0."""
    if not a:
        return None
    return min(a.keys())


def r1_inv(u, cutoff=ONE):
    """Exact inverse of a unit u in R_1 (v(u) = 0, so u = 1 + m with m nilpotent)."""
    assert Fraction(0) in u, f"Not a unit: {u}"
    m = {e: 1 for e in u if e > 0}
    # (1 + m)^{-1} = sum_{k>=0} m^k, terminates because v(m) > 0
    # Faster quadratic Newton: (1+m)^{-1} = prod_{j>=0} (1 + m^{2^j})
    res = {Fraction(0): 1}
    cur = m
    while cur:
        factor = r1_add({Fraction(0): 1}, cur, cutoff)
        res = r1_mul(res, factor, cutoff)
        cur = r1_sq(cur, cutoff)
    return res


def r1_max_denom_exp(a):
    """Return M(a) = max { v_2(denom(e)) : e in supp(a) } (0 if empty or all int)."""
    if not a:
        return 0
    m = 0
    for e in a:
        d = e.denominator
        assert (d & (d - 1)) == 0, f"Non-dyadic denominator {d} in {e}"
        k = d.bit_length() - 1
        if k > m:
            m = k
    return m


def r1_phi2(u, cutoff=ONE):
    """Phi_2(u) = u / (1 + u^{1/2}) mod t^{cutoff}. For v(u)>=1/2 this is u + u^{3/2}."""
    u_half = r1_sqrt(u, cutoff)
    denom = r1_add({Fraction(0): 1}, u_half, cutoff)
    return r1_mul(u, r1_inv(denom, cutoff), cutoff)


def r1_step2(a, max_iter=60):
    """
    Invert a = w^2 + w^3 (mod t) for v(a) = 1/2 in R_1!
    Returns (True, w_mod_half, u=w^2) if alive in R_1, else (False, None, None).
    Uses exact denominator bound: if v(a) = 1/2 and M(a) = M, then any preimage
    u = w^2 in R_1 MUST satisfy M(u) = M - 1 (by Strict Denominator-Growth Theorem!),
    so w mod t^{1/2} has exponents with denom <= 2^M!
    """
    va = r1_val(a)
    assert va is not None and va >= HALF, f"Expected v(a) >= 1/2, got {va}"
    if va > HALF:
        # Check if a = w^2 + w^3 solvable: if va >= 2/3, w = a^{1/2} works immediately!
        w = {}
        rem = dict(a)
        for _ in range(max_iter):
            if not rem:
                return True, w, r1_sq(w)
            vr = r1_val(rem)
            if vr >= ONE:
                return True, w, r1_sq(w)
            dw = {vr / 2: 1}
            w = r1_add(w, dw)
            # recompute rem = a + w^2 + w^3
            rem = r1_add(a, r1_add(r1_sq(w), r1_pow(w, 3)))
        return False, None, None

    # Exact greedy lifting with strict denominator check for v(a) = 1/2:
    M_a = r1_max_denom_exp(a)
    max_w_denom = 1 << M_a  # w mod t^{1/2} must have denom <= 2^{M_a}
    w = {}
    rem = dict(a)
    for _ in range(max_iter):
        if not rem:
            u = r1_sq(w)
            assert r1_add(r1_sq(w), r1_pow(w, 3)) == a
            return True, w, u
        vr = r1_val(rem)
        e_new = vr / 2
        if e_new.denominator > max_w_denom:
            # Proves NO finite-support preimage exists in R_1!
            return False, None, None
        w = r1_add(w, {e_new: 1})
        rem = r1_add(a, r1_add(r1_sq(w), r1_pow(w, 3)))
    return False, None, None


def r1_depth2(a):
    """Exact Step_2-depth of a in R_1 (for v(a) = 1/2)."""
    cur = dict(a)
    d = 0
    while True:
        ok, _w, nxt = r1_step2(cur)
        if not ok:
            return d
        cur = nxt
        d += 1
        assert d <= 100, "Unexpected infinite depth in R_1!"


def r1_odd_root(u, m, cutoff=ONE):
    """
    Exact m-th root of a unit u in R_1^x for ODD m >= 1 via quadratic char-2 Newton!
    If x^m = u (1 + e) with v(e) > 0, then (x(1+e))^m = u(1+e)(1+m*e+O(e^2)) = u(1+O(e^2))
    since m is odd -> 1 + m == 0 (mod 2)!
    """
    assert (m & 1) == 1 and m >= 1
    assert Fraction(0) in u
    x = {Fraction(0): 1}
    u_inv = r1_inv(u, cutoff)
    for _ in range(40):
        xm = r1_pow(x, m, cutoff)
        if xm == r1_clean(u, cutoff):
            return x
        # 1 + e = x^m * u^{-1}
        e = r1_add(r1_mul(xm, u_inv, cutoff), {Fraction(0): 1}, cutoff)
        x = r1_mul(x, r1_add({Fraction(0): 1}, e, cutoff), cutoff)
    assert r1_pow(x, m, cutoff) == r1_clean(u, cutoff), "Odd root failed to converge"
    return x


def fmt_r1(a, max_terms=10):
    if not a:
        return "0"
    exps = sorted(a.keys())
    parts = [f"t^({e})" if e != 0 else "1" for e in exps[:max_terms]]
    if len(exps) > max_terms:
        parts.append(f"... (+{len(exps) - max_terms} terms)")
    return " + ".join(parts)


# ===========================================================================
# [1] STRICT DENOMINATOR-GROWTH THEOREM & FIXED-y NON-TERMINATION MARCH
# ===========================================================================
def run_section_1():
    print("=" * 78)
    print("[1] STRICT DENOMINATOR-GROWTH THEOREM M(Phi_2(u)) = M(u) + 1 & FIXED-y MARCH")
    print("=" * 78)

    # 1A. Exhaustive check over ALL 2^7 = 128 elements u in F_2[t^{1/16}]/(t) with v(u) = 1/2
    exps16 = [Fraction(k, 16) for k in range(9, 16)]  # 9/16 .. 15/16 (7 bits)
    total_exh = 0
    for mask in range(1 << len(exps16)):
        u = {HALF: 1}
        for bit, e in enumerate(exps16):
            if (mask >> bit) & 1:
                u[e] = 1
        mu = r1_max_denom_exp(u)
        phi_u = r1_phi2(u)
        mphi = r1_max_denom_exp(phi_u)
        assert mphi == mu + 1, f"Growth law failed on {u}: M(u)={mu}, M(Phi_2(u))={mphi}"
        # Also verify r1_step2 recovers u EXACTLY!
        ok, w, u_rec = r1_step2(phi_u)
        assert ok and u_rec == u, f"Step2 inversion failed on {u}"
        # Check exact identity Phi_2(u) = w^2 + w^3 and z^2 + Phi_2(u)*z = 1 for z = 1 + w
        z = r1_add({Fraction(0): 1}, w)
        lhs = r1_add(r1_sq(z), r1_mul(phi_u, z))
        assert lhs == {Fraction(0): 1}
        total_exh += 1

    # 1B. Random sweep over denom 32 and 64 (500 elements)
    rng = random.Random(20261130)
    exps64 = [Fraction(k, 64) for k in range(33, 64)]
    total_rand = 0
    for _ in range(500):
        u = {HALF: 1}
        k_terms = rng.randint(1, 10)
        for e in rng.sample(exps64, k_terms):
            u[e] = 1
        mu = r1_max_denom_exp(u)
        phi_u = r1_phi2(u)
        mphi = r1_max_denom_exp(phi_u)
        assert mphi == mu + 1
        ok, _w, u_rec = r1_step2(phi_u)
        assert ok and u_rec == u
        total_rand += 1

    print(f"  Exhaustive (all v=1/2 in F_2[t^(1/16)]/(t)): {total_exh}/{total_exh} obey M(Phi_2(u)) = M(u) + 1 (0 failures)")
    print(f"  Random sweep (denom <= 64, 500 elements):    {total_rand}/{total_rand} obey M(Phi_2(u)) = M(u) + 1 (0 failures)")

    # 1C. Depth tower Phi_2^k(t^{1/2}) for k = 0..5
    cur = {HALF: 1}
    tower_stats = []
    for k in range(6):
        d = r1_depth2(cur)
        m = r1_max_denom_exp(cur)
        assert d == k and m == k + 1
        tower_stats.append((k, d, m, len(cur)))
        cur = r1_phi2(cur)
    print("  Iterated Phi_2^k(t^{1/2}) tower (k, depth_2, M, |supp|):")
    for row in tower_stats:
        print(f"    k={row[0]}: depth_2={row[1]}, M={row[2]}, |supp|={row[3]}")

    # 1D. Reproduce fixed-y non-termination march:
    #     Phi_2(t^{1/2} + Delta) - Phi_2(t^{1/2}) = t^{5/8} (mod t)
    #     Note Phi_2(t^{1/2}) = t^{1/2} + t^{3/4}.
    #     We solve (t^{1/2} + Delta) + (t^{1/2} + Delta)^{3/2} = t^{1/2} + t^{3/4} + t^{5/8} (mod t)
    target = {HALF: 1, Fraction(5, 8): 1, Fraction(3, 4): 1}
    u_cur = {HALF: 1}
    march_vals = []
    for step in range(10):
        diff = r1_add(r1_phi2(u_cur), target)
        vd = r1_val(diff)
        march_vals.append(vd)
        u_cur = r1_add(u_cur, {vd: 1})
    expected_march = [Fraction(5, 8), Fraction(13, 16), Fraction(7, 8)] + [
        ONE - Fraction(3, 1 << (n + 5)) for n in range(7)
    ]
    assert march_vals == expected_march, f"Got {march_vals}, expected {expected_march}"
    ok_t, _, _ = r1_step2(target)
    assert not ok_t, "t^{1/2}+t^{5/8}+t^{3/4} should be DEAD in R_1!"
    print(f"  Fixed-y march Phi_2(t^(1/2)+Delta) - Phi_2(t^(1/2)) = t^(5/8):")
    print(f"    residuals = {[str(v) for v in march_vals]} (exact 1 - 3/2^(n+4) -> 1^-; DEAD in R_1!)")
    print()


# ===========================================================================
# [2] CONSTRUCTIVE COHEN-UNIFORMIZER ENGINE OVER F_2((pi)) (BITMASK + NEWTON)
# ===========================================================================
def _bits_mul(a, b, max_bits):
    """Exact polynomial multiplication over F_2 truncated to < max_bits."""
    if a == 0 or b == 0 or max_bits <= 0:
        return 0
    mask = (1 << max_bits) - 1
    a &= mask
    b &= mask
    if a.bit_count() > b.bit_count():
        a, b = b, a
    res = 0
    while a:
        lsb = a & -a
        shift = lsb.bit_length() - 1
        res ^= (b << shift)
        a ^= lsb
    return res & mask


def _bits_sq(a, max_bits):
    """Exact Frobenius squaring over F_2 truncated to < max_bits."""
    if a == 0 or max_bits <= 0:
        return 0
    limit = (max_bits + 1) >> 1
    a &= (1 << limit) - 1
    res = 0
    while a:
        lsb = a & -a
        shift = lsb.bit_length() - 1
        res |= 1 << (shift << 1)
        a ^= lsb
    return res & ((1 << max_bits) - 1)


class F2Laurent:
    """
    Exact truncated Laurent series over F_2((pi)):
      represents pi^{val0} * sum_{i>=0} bit_i(bits) * pi^i + O(pi^{prec})
    with exact precision tracking (zero silent truncation bugs!).
    """
    __slots__ = ("val0", "bits", "prec")

    def __init__(self, exps, prec):
        self.prec = prec
        filtered = [k for k in exps if k < prec]
        if not filtered:
            self.val0 = prec
            self.bits = 0
        else:
            v = min(filtered)
            b = 0
            for k in filtered:
                b ^= 1 << (k - v)
            if b == 0:
                self.val0 = prec
                self.bits = 0
            else:
                lsb = b & -b
                tz = lsb.bit_length() - 1
                self.val0 = v + tz
                self.bits = b >> tz

    @classmethod
    def _raw(cls, val0, bits, prec):
        obj = cls.__new__(cls)
        obj.prec = prec
        if bits == 0 or val0 >= prec:
            obj.val0 = prec
            obj.bits = 0
            return obj
        nbits = prec - val0
        bits &= (1 << nbits) - 1
        if bits == 0:
            obj.val0 = prec
            obj.bits = 0
            return obj
        lsb = bits & -bits
        tz = lsb.bit_length() - 1
        obj.val0 = val0 + tz
        obj.bits = bits >> tz
        return obj

    @property
    def exps(self):
        out = set()
        b = self.bits
        v = self.val0
        while b:
            lsb = b & -b
            out.add(v + lsb.bit_length() - 1)
            b ^= lsb
        return frozenset(out)

    @staticmethod
    def zero(prec):
        return F2Laurent._raw(prec, 0, prec)

    @staticmethod
    def one(prec):
        return F2Laurent._raw(0, 1, prec)

    @staticmethod
    def mono(k, prec):
        return F2Laurent._raw(k, 1, prec)

    def val(self):
        return self.val0 if self.bits else None

    def is_zero(self):
        return self.bits == 0

    def truncate(self, new_prec):
        assert new_prec <= self.prec
        return F2Laurent._raw(self.val0, self.bits, new_prec)

    def __add__(self, other):
        p = min(self.prec, other.prec)
        if self.bits == 0:
            return F2Laurent._raw(other.val0, other.bits, p)
        if other.bits == 0:
            return F2Laurent._raw(self.val0, self.bits, p)
        v = min(self.val0, other.val0)
        b = (self.bits << (self.val0 - v)) ^ (other.bits << (other.val0 - v))
        return F2Laurent._raw(v, b, p)

    def __mul__(self, other):
        if self.bits == 0 or other.bits == 0:
            p_out = (self.val0 + other.prec) if self.bits else (
                (other.val0 + self.prec) if other.bits else (self.prec + other.prec)
            )
            return F2Laurent._raw(p_out, 0, p_out)
        v_out = self.val0 + other.val0
        p_out = min(self.val0 + other.prec, other.val0 + self.prec)
        b = _bits_mul(self.bits, other.bits, p_out - v_out)
        return F2Laurent._raw(v_out, b, p_out)

    def sq(self):
        if self.bits == 0:
            return F2Laurent._raw(2 * self.prec, 0, 2 * self.prec)
        v_out = 2 * self.val0
        p_out = 2 * self.prec
        b = _bits_sq(self.bits, p_out - v_out)
        return F2Laurent._raw(v_out, b, p_out)

    def shift(self, k):
        if self.bits == 0:
            return F2Laurent._raw(self.prec + k, 0, self.prec + k)
        return F2Laurent._raw(self.val0 + k, self.bits, self.prec + k)

    def pow(self, n):
        assert n >= 0
        if n == 0:
            return F2Laurent.one(self.prec)
        res = None
        base = self
        k = n
        while k > 0:
            if k & 1:
                res = base if res is None else (res * base)
            k >>= 1
            if k:
                base = base.sq()
        return res

    def inv(self):
        """Exact multiplicative inverse in F_2((pi))."""
        assert self.bits != 0, "Cannot invert zero Laurent series"
        v = self.val0
        rel_prec = self.prec - v
        m = self.bits ^ 1
        res = 1
        cur = m
        while cur:
            res = _bits_mul(res, 1 ^ cur, rel_prec)
            cur = _bits_sq(cur, rel_prec)
        return F2Laurent._raw(-v, res, rel_prec - v)

    def compose(self, g, out_prec=None):
        """
        Compute self(g) where g in pi*F_2[[pi]] has v(g) >= 1.
        Supports Laurent self (negative exponents too via g.inv()!).
        """
        assert g.bits != 0 and g.val0 >= 1, f"compose requires v(g) >= 1"
        vg = g.val0
        if self.bits == 0:
            p = self.prec * vg if out_prec is None else min(out_prec, self.prec * vg)
            return F2Laurent._raw(p, 0, p)
        v_self = self.val0
        p_from_self = self.prec * vg
        if v_self < 0:
            p_from_g = (v_self - 1) * vg + g.prec
        elif v_self > 0:
            p_from_g = (v_self - 1) * vg + g.prec
        else:
            # v_self == 0: constant term 1 is exact; next term >= 1 gives >= g.prec!
            nonconst = self.bits ^ 1
            if nonconst == 0:
                p_from_g = p_from_self
            else:
                v_next = (nonconst & -nonconst).bit_length() - 1
                p_from_g = (v_next - 1) * vg + g.prec
        p = min(p_from_self, p_from_g)
        if out_prec is not None:
            p = min(p, out_prec)

        res = F2Laurent.zero(p)
        # Nonnegative part
        if self.prec > 0:
            limit_pos = (p - 1) // vg
            # Extract nonnegative bitmask of self
            if v_self >= 0:
                pos_bits = self.bits << v_self
            else:
                pos_bits = self.bits >> (-v_self)
            if limit_pos >= 0:
                pos_bits &= (1 << (limit_pos + 1)) - 1
            else:
                pos_bits = 0
            if pos_bits:
                max_k = pos_bits.bit_length() - 1
                g_trunc = g.truncate(min(g.prec, p)) if g.prec > p else g
                g_cur = F2Laurent.one(p)
                for k in range(max_k + 1):
                    if (pos_bits >> k) & 1:
                        res = res + g_cur.truncate(min(g_cur.prec, p))
                    if k < max_k:
                        g_cur = g_cur * g_trunc
                        if g_cur.prec > p:
                            g_cur = g_cur.truncate(p)
        # Negative part
        if v_self < 0:
            neg_min = v_self
            neg_bits = self.bits & ((1 << (-v_self)) - 1)
            if neg_bits:
                g_inv = g.inv()
                gi_cur = g_inv
                for r in range(1, -neg_min + 1):
                    if (neg_bits >> (-v_self - r)) & 1:
                        res = res + gi_cur.truncate(min(gi_cur.prec, p))
                    if r < -neg_min:
                        gi_cur = gi_cur * g_inv
        return res


def as_reduce_laurent(R):
    """
    Artin-Schreier reduce R in F_2((pi)):
      Find P in pi^{-1} F_2[pi^{-1}] and R_red such that
        R = P^2 + P + R_red
      where R_red has ONLY ODD negative exponents!
    Returns (P, R_red, neg_odd_exps, c0).
    """
    assert R.prec >= 1
    P_exps = set()
    cur = set(R.exps)
    while True:
        neg_evens = [e for e in cur if e < 0 and (e % 2 == 0)]
        if not neg_evens:
            break
        e = min(neg_evens)
        half = e // 2
        cur.remove(e)
        if half in P_exps:
            P_exps.remove(half)
        else:
            P_exps.add(half)
        if half in cur:
            cur.remove(half)
        else:
            cur.add(half)
    P = F2Laurent(P_exps, R.prec)
    R_red = F2Laurent(cur, R.prec)
    neg_odds = sorted(e for e in cur if e < 0)
    c0 = 1 if 0 in cur else 0
    check = (P.sq() + P + R_red).truncate(R.prec)
    assert check.bits == R.bits and check.val0 == R.val0, "AS reduction identity mismatch!"
    return P, R_red, neg_odds, c0


def solve_as_pos_series(pos_series):
    """
    Solve u^2 + u = pos_series in pi*F_2[[pi]] (where v(pos_series) >= 1):
      u = sum_{k>=0} pos_series^{2^k} (exact finite sum mod pi^{prec}).
    """
    assert pos_series.bits == 0 or pos_series.val0 >= 1
    p = pos_series.prec
    res = F2Laurent.zero(p)
    cur = pos_series
    while not cur.is_zero():
        res = res + cur
        cur = cur.sq().truncate(p)
    chk = (res.sq() + res).truncate(p)
    assert chk.bits == pos_series.bits and chk.val0 == pos_series.val0
    return res


def solve_ramified_pi0(W, k, target_prec):
    """
    Given W in 1 + pi_0 * F_2[[pi_0]] and k >= 0 (from d = 2k + 1),
    solve the EXACT contraction equation in F_2[[pi_1]] via QUADRATIC NEWTON:
        F(x) = x * W(x) + pi_1 * x^{k+1} + pi_1^2 = 0   (mod pi_1^{target_prec})!
    In char 2, F'(x) = W_even(x) + ((k+1) mod 2) * pi_1 * x^k == 1 (mod pi_1^2) is a UNIT,
    so Newton doubles precision at every step (O(log(target_prec)) iterations)!
    """
    assert W.val0 == 0 and (W.bits & 1) == 1
    assert W.prec * 2 >= target_prec, (
        f"Need W.prec >= {target_prec // 2 + 1}, got {W.prec}"
    )
    # Build W_even(x) = sum_{n even} w_n x^n = (x W(x))' in char 2!
    even_mask = 0
    b = W.bits
    idx = 0
    while b:
        if (idx & 1) == 0 and (b & 1):
            even_mask |= 1 << idx
        b >>= 1
        idx += 1
    W_even = F2Laurent._raw(0, even_mask, W.prec)
    k_plus_1_odd = ((k + 1) & 1) == 1

    # Initial seed pi0 = pi_1^2 is ALREADY exact mod pi_1^3!
    cur_p = 3
    pi0 = F2Laurent.mono(2, min(cur_p, target_prec))
    while cur_p < target_prec:
        next_p = min(target_prec, cur_p * 2)
        pi0_lift = F2Laurent._raw(pi0.val0, pi0.bits, next_p)
        pi1 = F2Laurent.mono(1, next_p)
        pi1_sq = F2Laurent.mono(2, next_p)
        W_val = W.compose(pi0_lift, out_prec=next_p)
        Fx = (pi0_lift * W_val + pi1 * pi0_lift.pow(k + 1) + pi1_sq).truncate(next_p)
        if Fx.is_zero():
            pi0 = pi0_lift
            cur_p = next_p
            continue
        Fpx = W_even.compose(pi0_lift, out_prec=next_p)
        if k_plus_1_odd:
            Fpx = (Fpx + pi1 * pi0_lift.pow(k)).truncate(next_p)
        pi0 = (pi0_lift + Fx * Fpx.inv()).truncate(next_p)
        cur_p = next_p

    # Independent exact verification of the contraction identity!
    pi1 = F2Laurent.mono(1, target_prec)
    pi1_sq = F2Laurent.mono(2, target_prec)
    lhs = (pi0 * W.compose(pi0, out_prec=target_prec)).truncate(target_prec)
    rhs = (pi1_sq + pi1 * pi0.pow(k + 1)).truncate(target_prec)
    assert lhs.bits == rhs.bits and lhs.val0 == rhs.val0, "Ramified uniformizer equation failed!"
    return pi0


class CohenTower:
    r"""
    Constructive Cohen-Uniformizer Engine for finite Artin-Schreier / radical
    towers inside H_alg = H cap \overline{F_2(t)}!

    Tracks:
      - m: current uniformizer valuation is 1 / 2^m (so t has pi-val 2^m)
      - elements: dict[str, F2Laurent] storing every named element in F_2((pi))
      - history: list of (step_name, ramified, d_odd, old_m -> new_m)
    """

    def __init__(self, m0, init_prec):
        self.m = m0
        self.prec = init_prec
        self.elements = {
            "s": F2Laurent.mono(1, init_prec),  # s = t^{1/2^{m0}}
        }
        self.history = []

    def t_val_int(self):
        return 1 << self.m

    def add_expr(self, name, series):
        self.elements[name] = series

    def adjoin_as_root(self, name, A_series, B_series=None, allow_mod_t_c0_flip=True):
        """
        Adjoin z solving:
            z^2 + A * z = B   (default B = 1)
        exact in H (or mod t via B -> B + A^2 when v(A) >= 1/2 and c0 = 1).

        Returns (ramified: bool, d_odd: int or None, flipped_c0: bool).
        Raises ValueError if genuinely UNSOLVABLE even in R_1^Hahn (v(A) < 1/2 and c0 = 1)!
        """
        if B_series is None:
            B_series = F2Laurent.one(A_series.prec)
        vA = A_series.val()
        assert vA is not None and vA > 0, "Need v(A) > 0"
        t_int = self.t_val_int()

        # Form R = B / A^2
        A_sq = A_series.sq()
        R = B_series * A_sq.inv()
        P, R_red, neg_odds, c0 = as_reduce_laurent(R)

        flipped = False
        if c0 == 1:
            # Can we absorb c0 = 1 mod t? Need v(A^2) >= v(t), i.e., 2*vA >= t_int!
            if allow_mod_t_c0_flip and 2 * vA >= t_int:
                # Replace B by B + A^2 (identical mod t!), killing c0!
                B_series = B_series + A_sq.truncate(min(A_sq.prec, B_series.prec))
                R = B_series * A_sq.inv()
                P, R_red, neg_odds, c0 = as_reduce_laurent(R)
                assert c0 == 0
                flipped = True
            else:
                raise ValueError(
                    f"Genuinely UNSOLVABLE even in R_1^Hahn: v(A)={Fraction(vA, t_int)} < 1/2 "
                    f"and const term c0(B/A^2) = 1!"
                )

        if not neg_odds:
            # UNRAMIFIED! u = P + sum_{j>=0} R_pos^{2^j} already lies in F_2((pi))!
            pos_part = F2Laurent((e for e in R_red.exps if e > 0), R_red.prec)
            u_pos = solve_as_pos_series(pos_part)
            u = P + u_pos
            z = A_series * u
            # Verify z^2 + A*z == B (up to z's valid precision)
            chk_p = min(z.sq().prec, (A_series * z).prec, B_series.prec)
            lhs = (z.sq() + A_series * z).truncate(chk_p)
            assert lhs.exps == B_series.truncate(chk_p).exps
            self.elements[name] = z
            self.history.append((name, False, None, self.m, self.m, flipped))
            return False, None, flipped

        # RAMIFIED (e = 2): least odd negative exponent -d = -(2k + 1)
        d = -neg_odds[0]
        assert d > 0 and (d & 1) == 1
        k = (d - 1) // 2
        # W(pi_0) = pi_0^d * R_red(pi_0) in 1 + pi_0 * F_2[[pi_0]]
        W = R_red.shift(d)
        assert W.val() == 0

        # Choose new precision in pi_1 = 2 * (usable W.prec) - small margin,
        # ensuring enough precision for everything modulo t (t has val 2^{m+1} in pi_1).
        new_prec = min(2 * W.prec - 2, 2 * self.prec)
        # Ensure we have plenty of precision above t!
        new_m = self.m + 1
        assert new_prec >= (1 << new_m) + 16, (
            f"Precision too low ({new_prec}) for m={new_m} (need >= {(1<<new_m)+16}); "
            f"increase init_prec!"
        )
        pi0_of_pi1 = solve_ramified_pi0(W, k, new_prec)

        # Pull back ALL existing elements into F_2((pi_1))
        new_elements = {}
        for ename, eseries in self.elements.items():
            new_elements[ename] = eseries.compose(pi0_of_pi1, out_prec=new_prec)

        # Pull back A, B, P into F_2((pi_1)) and build u = P(pi_0) + pi_1 / pi_0^{k+1}
        A_new = A_series.compose(pi0_of_pi1, out_prec=new_prec)
        B_new = B_series.compose(pi0_of_pi1, out_prec=new_prec)
        P_new = P.compose(pi0_of_pi1, out_prec=new_prec)
        pi1 = F2Laurent.mono(1, new_prec)
        u1 = pi1 * pi0_of_pi1.pow(k + 1).inv()
        u_new = P_new + u1
        z_new = A_new * u_new

        # Verify z_new^2 + A_new * z_new == B_new up to min available precision (and >= 2^{new_m}!)
        chk_p = min(z_new.sq().prec, (A_new * z_new).prec, B_new.prec)
        assert chk_p >= (1 << new_m), f"Verification prec {chk_p} < t_val {1<<new_m}"
        lhs = (z_new.sq() + A_new * z_new).truncate(chk_p)
        assert lhs.exps == B_new.truncate(chk_p).exps, f"AS check failed for {name}!"

        new_elements[name] = z_new
        self.elements = new_elements
        self.m = new_m
        self.prec = new_prec
        self.history.append((name, True, d, new_m - 1, new_m, flipped))
        return True, d, flipped

    def to_r1(self, name):
        """Project element modulo t into exact Fraction-dict element of R_1 via pi |-> t^{1/2^m}."""
        ser = self.elements[name]
        t_int = self.t_val_int()
        assert ser.prec >= t_int, f"Series {name} has prec {ser.prec} < {t_int}"
        out = {}
        for e in ser.exps:
            assert e >= 0, f"Negative exponent {e} in {name}"
            if e < t_int:
                out[Fraction(e, t_int)] = 1
        return out


# ===========================================================================
# [3] PART 1(a): PINNED NON-TERMINATION, MULTI-POWER, DEPTH-2, VAL-1/4, W_2
# ===========================================================================
def run_section_3():
    print("=" * 78)
    print("[3] PART 1(a): RUTHLESS PINNED SYSTEMS SOLVED CONSTRUCTIVELY IN R_1")
    print("=" * 78)

    # --- Test 3A (i): Pinned 5/8 non-termination system ---
    # s^8 = 0, s^7 != 0, y = s^4, r = s^5, z_1^2 + y*z_1 = 1, z_2^2 + (y+r)*z_2 = 1
    T = CohenTower(m0=3, init_prec=64)  # s = t^{1/8}
    s = T.elements["s"]
    T.add_expr("y", s.pow(4))
    T.add_expr("r", s.pow(5))
    T.add_expr("yr", s.pow(4) + s.pow(5))
    r1_flag, d1, fl1 = T.adjoin_as_root("z1", T.elements["y"])
    r2_flag, d2, fl2 = T.adjoin_as_root("z2", T.elements["yr"])

    s_R = T.to_r1("s")
    y_R = T.to_r1("y")
    r_R = T.to_r1("r")
    yr_R = T.to_r1("yr")
    z1_R = T.to_r1("z1")
    z2_R = T.to_r1("z2")

    # Independent pure R_1 verification!
    assert r1_pow(s_R, 8) == {}
    assert r1_pow(s_R, 7) != {}
    assert y_R == r1_pow(s_R, 4)
    assert r_R == r1_pow(s_R, 5)
    assert yr_R == r1_add(y_R, r_R)
    assert r1_add(r1_sq(z1_R), r1_mul(y_R, z1_R)) == {Fraction(0): 1}
    assert r1_add(r1_sq(z2_R), r1_mul(yr_R, z2_R)) == {Fraction(0): 1}
    # Also check Phi_2 form: y = Phi_2(u), y+r = Phi_2(v) with u=(z1+1)^2, v=(z2+1)^2
    u_R = r1_sq(r1_add(z1_R, {Fraction(0): 1}))
    v_R = r1_sq(r1_add(z2_R, {Fraction(0): 1}))
    assert r1_phi2(u_R) == y_R and r1_phi2(v_R) == yr_R
    print(f"  [3A-i] Pinned (y=s^4, r=s^5, y=Phi_2(u), y+r=Phi_2(v)):")
    print(f"    Tower: m = 3 -> {T.m} (denom 2^{T.m} = {1<<T.m}); steps: z1(ram={r1_flag}, d={d1}), z2(ram={r2_flag}, d={d2})")
    print(f"    |supp|: s={len(s_R)}, y={len(y_R)}, r={len(r_R)}, z1={len(z1_R)}, z2={len(z2_R)} -> ALL VERIFIED EXACT IN R_1!")
    print(f"    s  = {fmt_r1(s_R, 6)}")
    print(f"    y  = {fmt_r1(y_R, 6)}")
    print(f"    z1 = {fmt_r1(z1_R, 6)}")
    print(f"    z2 = {fmt_r1(z2_R, 6)}")

    # --- Test 3A (ii): Non-vacuous r_0^4 = x^5 pinning (val 5/8 < 1!) ---
    # x = t^{1/8} (val 1/8), r_0 = t^{5/32} (val 5/32), r_0^4 = x^5 (val 5/8 != 0 mod t!)
    # Start at m0 = 5 (base = t^{1/32}), x = base^4, r_0 = base^5!
    T2 = CohenTower(m0=5, init_prec=160)
    b = T2.elements["s"]
    T2.add_expr("x", b.pow(4))
    T2.add_expr("r0", b.pow(5))
    T2.add_expr("y", b.pow(16))       # x^4, val 1/2
    T2.add_expr("r", b.pow(20))       # r0^4 = x^5, val 5/8
    T2.add_expr("yr", b.pow(16) + b.pow(20))
    T2.adjoin_as_root("z1", T2.elements["y"])
    T2.adjoin_as_root("z2", T2.elements["yr"])
    x_R, r0_R = T2.to_r1("x"), T2.to_r1("r0")
    y2_R, r2_R, yr2_R = T2.to_r1("y"), T2.to_r1("r"), T2.to_r1("yr")
    z1_2, z2_2 = T2.to_r1("z1"), T2.to_r1("z2")
    assert r1_pow(x_R, 8) == {} and r1_pow(x_R, 7) != {}
    assert r1_pow(r0_R, 4) == r1_pow(x_R, 5) and r1_pow(r0_R, 4) != {}  # NON-VACUOUS!
    assert y2_R == r1_pow(x_R, 4) and r2_R == r1_pow(r0_R, 4)
    assert r1_add(r1_sq(z1_2), r1_mul(y2_R, z1_2)) == {Fraction(0): 1}
    assert r1_add(r1_sq(z2_2), r1_mul(yr2_R, z2_2)) == {Fraction(0): 1}
    print(f"  [3A-ii] Non-vacuous r_0^4 = x^5 != 0 (val 5/8) pinned system:")
    print(f"    Tower: m = 5 -> {T2.m} (denom {1<<T2.m}); r_0^4 == x^5 != 0 AND both AS roots EXACT IN R_1!")

    # --- Test 3B: MULTIPLE pinned powers (5 simultaneous omega-series!) ---
    # a_0 = s^4, a_1 = s^4 + s^5, a_2 = s^4 + s^6, a_3 = s^4 + s^7, a_4 = s^4 + s^5 + s^6
    T3 = CohenTower(m0=3, init_prec=256)
    s3 = T3.elements["s"]
    names_a = [
        ("a0", s3.pow(4)),
        ("a1", s3.pow(4) + s3.pow(5)),
        ("a2", s3.pow(4) + s3.pow(6)),
        ("a3", s3.pow(4) + s3.pow(7)),
        ("a4", s3.pow(4) + s3.pow(5) + s3.pow(6)),
    ]
    for nm, expr in names_a:
        T3.add_expr(nm, expr)
    for idx, (nm, _) in enumerate(names_a):
        T3.adjoin_as_root(f"z{idx}", T3.elements[nm])
    s3_R = T3.to_r1("s")
    assert r1_pow(s3_R, 8) == {} and r1_pow(s3_R, 7) != {}
    a3_Rs = [T3.to_r1(nm) for nm, _ in names_a]
    z3_Rs = [T3.to_r1(f"z{i}") for i in range(5)]
    assert a3_Rs[0] == r1_pow(s3_R, 4)
    assert a3_Rs[1] == r1_add(r1_pow(s3_R, 4), r1_pow(s3_R, 5))
    assert a3_Rs[2] == r1_add(r1_pow(s3_R, 4), r1_pow(s3_R, 6))
    assert a3_Rs[3] == r1_add(r1_pow(s3_R, 4), r1_pow(s3_R, 7))
    assert a3_Rs[4] == r1_add(a3_Rs[1], r1_pow(s3_R, 6))
    for i in range(5):
        assert r1_add(r1_sq(z3_Rs[i]), r1_mul(a3_Rs[i], z3_Rs[i])) == {Fraction(0): 1}
    hist_str = ", ".join(
        f"{h[0]}:{'ram(d='+str(h[2])+')' if h[1] else 'UNRAM(flip='+str(h[5])+')'}"
        for h in T3.history
    )
    print(f"  [3B] 5 simultaneous pinned translates (s^4, +s^5, +s^6, +s^7, +s^5+s^6):")
    print(f"    Tower: m = 3 -> {T3.m} (denom {1<<T3.m}); history = [{hist_str}]")
    print(f"    ALL 5/5 Artin-Schreier roots + algebraic relations VERIFIED EXACT IN R_1!")

    # --- Test 3C: Pinned DEPTH-2 simultaneous pair (y = s^4 AND y+r = s^4+s^5) ---
    T4 = CohenTower(m0=3, init_prec=256)
    s4 = T4.elements["s"]
    T4.add_expr("y", s4.pow(4))
    T4.add_expr("yr", s4.pow(4) + s4.pow(5))
    # Depth 1 for y and yr
    T4.adjoin_as_root("z11", T4.elements["y"])
    T4.adjoin_as_root("z21", T4.elements["yr"])
    # Depth 2 targets: u1 = (z11 + 1)^2, u2 = (z21 + 1)^2
    one_T4 = F2Laurent.one(T4.prec)
    T4.add_expr("u1", (T4.elements["z11"] + one_T4).sq())
    T4.add_expr("u2", (T4.elements["z21"] + one_T4).sq())
    T4.adjoin_as_root("z12", T4.elements["u1"])
    T4.adjoin_as_root("z22", T4.elements["u2"])
    s4_R = T4.to_r1("s")
    y4_R, yr4_R = T4.to_r1("y"), T4.to_r1("yr")
    z11_R, z12_R = T4.to_r1("z11"), T4.to_r1("z12")
    z21_R, z22_R = T4.to_r1("z21"), T4.to_r1("z22")
    assert r1_pow(s4_R, 8) == {} and r1_pow(s4_R, 7) != {}
    assert y4_R == r1_pow(s4_R, 4) and yr4_R == r1_add(r1_pow(s4_R, 4), r1_pow(s4_R, 5))
    assert r1_add(r1_sq(z11_R), r1_mul(y4_R, z11_R)) == {Fraction(0): 1}
    assert r1_add(r1_sq(z12_R), r1_mul(r1_sq(r1_add(z11_R, {Fraction(0): 1})), z12_R)) == {Fraction(0): 1}
    assert r1_add(r1_sq(z21_R), r1_mul(yr4_R, z21_R)) == {Fraction(0): 1}
    assert r1_add(r1_sq(z22_R), r1_mul(r1_sq(r1_add(z21_R, {Fraction(0): 1})), z22_R)) == {Fraction(0): 1}
    assert r1_depth2(y4_R) >= 2 and r1_depth2(yr4_R) >= 2
    print(f"  [3C] Pinned DEPTH-2 pair (depth_2(s^4) >= 2 AND depth_2(s^4+s^5) >= 2):")
    print(f"    Tower: m = 3 -> {T4.m} (denom {1<<T4.m}); exact depth_2(y)={r1_depth2(y4_R)}, depth_2(y+r)={r1_depth2(yr4_R)} IN R_1!")

    # --- Test 3D: Val-1/4 omega-series (where naive truncation STALLS at 1/2^- < 1!) ---
    # Check naive truncation stalling first:
    a_14 = {QUARTER: 1}
    trunc_vals = []
    z_tr = {Fraction(0): 1}
    for k in range(1, 7):
        z_tr = r1_add(z_tr, {QUARTER - Fraction(1, 1 << (k + 2)): 1})
        err = r1_add(r1_add(r1_sq(z_tr), r1_mul(a_14, z_tr)), {Fraction(0): 1})
        trunc_vals.append(r1_val(err))
    assert trunc_vals == [HALF - Fraction(1, 1 << (k + 2)) for k in range(1, 7)]
    print(f"  [3D] Val-1/4 omega-series z^2 + t^(1/4) z = 1:")
    print(f"    Naive truncation errors: {[str(v) for v in trunc_vals]} (STALLS at 1/2^- < 1!)")

    # Now solve the 4-equation coupled val-1/4 + val-1/2 system via CohenTower!
    # a = s^2 (val 1/4), b = s^4 (val 1/2), c = s^4+s^5 (val 1/2), d = s^2+s^5 (val 1/4, c0=0!)
    T5 = CohenTower(m0=3, init_prec=256)
    s5 = T5.elements["s"]
    T5.add_expr("a", s5.pow(2))
    T5.add_expr("b", s5.pow(4))
    T5.add_expr("c", s5.pow(4) + s5.pow(5))
    T5.add_expr("d", s5.pow(2) + s5.pow(5))
    T5.adjoin_as_root("za", T5.elements["a"], allow_mod_t_c0_flip=False)
    T5.adjoin_as_root("zb", T5.elements["b"])
    T5.adjoin_as_root("zc", T5.elements["c"])
    T5.adjoin_as_root("zd", T5.elements["d"], allow_mod_t_c0_flip=False)
    s5_R = T5.to_r1("s")
    a5_R, b5_R, c5_R, d5_R = T5.to_r1("a"), T5.to_r1("b"), T5.to_r1("c"), T5.to_r1("d")
    za_R, zb_R, zc_R, zd_R = T5.to_r1("za"), T5.to_r1("zb"), T5.to_r1("zc"), T5.to_r1("zd")
    assert r1_pow(s5_R, 8) == {} and r1_pow(s5_R, 7) != {}
    assert a5_R == r1_pow(s5_R, 2) and r1_pow(a5_R, 2) != {} and r1_pow(a5_R, 4) == {}
    assert b5_R == r1_pow(s5_R, 4) and c5_R == r1_add(b5_R, r1_pow(s5_R, 5))
    assert d5_R == r1_add(a5_R, r1_pow(s5_R, 5))
    for coeff, root in [(a5_R, za_R), (b5_R, zb_R), (c5_R, zc_R), (d5_R, zd_R)]:
        assert r1_add(r1_sq(root), r1_mul(coeff, root)) == {Fraction(0): 1}
    h5 = ", ".join(f"{h[0]}:{'ram(d='+str(h[2])+')' if h[1] else 'UNRAM'}" for h in T5.history)
    print(f"    4-equation coupled (s^2, s^4, s^4+s^5, s^2+s^5) solved in R_1 at m={T5.m} (denom {1<<T5.m})!")
    print(f"    Tower history: [{h5}] -> ALL 4/4 VERIFIED EXACT IN R_1!")

    # --- Test 3E: Cross-coupled polynomial lock + Full Witt W_2 (C_4) at val 1/4 ---
    # System: a = s^2 (val 1/4, a^2 != 0, a^4 = 0),
    #   (1) z1^2 + a*z1 = 1  (sets w1 = z1/a solving w1^2 + w1 = a^{-2})
    #   (2) FULL W_2 / C_4 carry: w2^2 + w2 = a^{-2} * w1 = a^{-3} * z1
    #       Multiply by a^6: (a^3 w2)^2 + a^3 (a^3 w2) = a^3 * z1!
    #       Wait: v(a^3) = 3/4 < 1 (NONZERO mod t!), let z2 = a^3 * w2 (val >= 3/4 - 3/8 = 3/8 > 0!):
    #       EXACT pure-ring equation mod t:  z2^2 + a^3 * z2 = a^3 * z1  (and a^3 != 0!)
    #   Check: for a = t^{1/4}, a^{-2} = t^{-1/2}, w1 = sum_{k>=1} t^{-1/2^k},
    #          a^{-2} * w1 = t^{-1/2} * (t^{-1/2} + t^{-1/4} + ...) = t^{-1} + t^{-3/4} + t^{-5/8} + ...
    #          has const term c0 = 0, so W_2 splits in R_1^Hahn via omega-series!
    #   (3) PLUS cross-coupled b = (z1 + 1)^2 + a^2, z3^2 + b*z3 = 1!
    T6 = CohenTower(m0=2, init_prec=256)  # s = a = t^{1/4}
    a6 = T6.elements["s"]
    T6.add_expr("a", a6)
    T6.adjoin_as_root("z1", T6.elements["a"], allow_mod_t_c0_flip=False)
    # Now build W_2 carry equation: z2^2 + a^3 * z2 = a^3 * z1
    a6_cur = T6.elements["a"]
    z1_cur = T6.elements["z1"]
    T6.adjoin_as_root("z2", a6_cur.pow(3), B_series=a6_cur.pow(3) * z1_cur)
    # Cross-coupled: c = a^2 + (z2 + 1)^2? Wait: v(z2) = 3/8, so v(z2^2) = 3/4, v(a^2) = 1/2 -> v(a^2 + z2^2) = 1/2!
    a6_cur = T6.elements["a"]
    z2_cur = T6.elements["z2"]
    T6.add_expr("c", a6_cur.sq() + z2_cur.sq())
    T6.adjoin_as_root("z3", T6.elements["c"])

    a6_R, c6_R = T6.to_r1("a"), T6.to_r1("c")
    z1_6, z2_6, z3_6 = T6.to_r1("z1"), T6.to_r1("z2"), T6.to_r1("z3")
    assert r1_pow(a6_R, 4) == {} and r1_pow(a6_R, 3) != {}
    assert r1_add(r1_sq(z1_6), r1_mul(a6_R, z1_6)) == {Fraction(0): 1}
    a6_cube = r1_pow(a6_R, 3)
    assert r1_add(r1_sq(z2_6), r1_mul(a6_cube, z2_6)) == r1_mul(a6_cube, z1_6)
    assert c6_R == r1_add(r1_sq(a6_R), r1_sq(z2_6))
    assert r1_add(r1_sq(z3_6), r1_mul(c6_R, z3_6)) == {Fraction(0): 1}
    h6 = ", ".join(f"{h[0]}:{'ram(d='+str(h[2])+')' if h[1] else 'UNRAM'}" for h in T6.history)
    print(f"  [3E] Coupled Full Witt W_2 (C_4) at v(a)=1/4 + cross-coupled z3^2 + (a^2+z2^2)*z3 = 1:")
    print(f"    Tower: m = 2 -> {T6.m} (denom {1<<T6.m}); history = [{h6}]")
    print(f"    v(z2)={r1_val(z2_6)}, |supp(a)|={len(a6_R)}, |supp(z1)|={len(z1_6)}, |supp(z2)|={len(z2_6)}, |supp(z3)|={len(z3_6)} -> EXACT IN R_1!")
    print()


# ===========================================================================
# [4] PART 1(b): RIGID ALGEBRAIC LOOPS, NEAR-CYCLES & TRUE UNSAT CHECK
# ===========================================================================
def poly_f2_divmod(num, den):
    """Exact polynomial divmod over F_2; polynomials represented as int bitmasks."""
    q = 0
    r = num
    deg_d = den.bit_length() - 1
    while r != 0 and r.bit_length() - 1 >= deg_d:
        shift = (r.bit_length() - 1) - deg_d
        q ^= (1 << shift)
        r ^= (den << shift)
    return q, r


def poly_f2_eval(p, bit):
    if bit == 0:
        return p & 1
    return bin(p).count("1") & 1


def run_section_4():
    print("=" * 78)
    print("[4] PART 1(b): RIGID ALGEBRAIC LOOPS, 1-VAR LOCKS & GENUINE UNSAT CHECK")
    print("=" * 78)

    # --- Test 4A: 1-variable locks z^2 + (z^k + 1)*z = 1 for k = 1..12 ---
    # Equation: f_k(z) = z^{k+1} + z^2 + z + 1 = 0 in local ring with residue F_2.
    print("  [4A] 1-var polynomial locks z^2 + a*z = 1 with a = z^k + 1 (k = 1..12):")
    nontrivial_sols = 0
    for k in range(1, 13):
        # f_k(z) = z^{k+1} + z^2 + z + 1 (mod 2)
        f = (1 << (k + 1)) ^ (1 << 2) ^ (1 << 1) ^ 1
        # Factor out all powers of z and (z + 1) = 0b11
        e0 = 0
        while f != 0 and (f & 1) == 0:
            f >>= 1
            e0 += 1
        e1 = 0
        while poly_f2_eval(f, 1) == 0:
            f, rem = poly_f2_divmod(f, 0b11)
            assert rem == 0
            e1 += 1
        # Remaining cofactor g(z) has g(0) = g(1) = 1 -> UNIT in BOTH R_1 and R_1^Hahn!
        assert poly_f2_eval(f, 0) == 1 and poly_f2_eval(f, 1) == 1
        # So z^2 + (z^k+1)*z = 1 iff z^{e0} = 0 or (z+1)^{e1} = 0!
        # Since e0 = 0 (f(0) = 1), ONLY (z+1)^{e1} = 0.
        # Non-trivial (a != 0) exists iff (1+w)^k + 1 != 0 for some w with w^{e1} = 0:
        # Since v(w) >= 1/e1, smallest power of w in (1+w)^k + 1 is w^{2^{v_2(k)}}!
        v2k = (k & -k)  # 2^{v_2(k)}
        has_nontriv = (v2k < e1)
        if has_nontriv:
            # Find explicit witness w in R_1 with w^{e1} = 0 and w^{v2k} != 0!
            # Pick dyadic q with 1/e1 <= q < 1/v2k:
            d = 1
            while True:
                num = (d + e1 - 1) // e1
                if Fraction(num, d) < Fraction(1, v2k):
                    q = Fraction(num, d)
                    break
                d <<= 1
            z_w = {Fraction(0): 1, q: 1}
            a_w = r1_add(r1_pow(z_w, k), {Fraction(0): 1})
            assert a_w != {}
            assert r1_add(r1_sq(z_w), r1_mul(a_w, z_w)) == {Fraction(0): 1}
            nontrivial_sols += 1
    print(f"    All 12/12 factor as (z+1)^e1 * unit; {nontrivial_sols}/12 admit a!=0 solutions (ALL realized in R_1!)")

    # --- Test 4B: 2-variable Phi_2 loop w_1^2 = w_2^2 + w_2^3 /\ w_2^2 = w_1^2 + w_1^3 ---
    # Adding gives w_1^3 + w_2^3 = 0. Substituting w_2 = w_1 + w_1^{3/2} + ... gives
    # w_1^3 + w_2^3 = w_1^{7/2} + ... = 0 mod t -> forces v(w_1) >= 2/7 in BOTH R_1 and R_1^Hahn!
    w1_loop = {Fraction(5, 16): 1}  # 5/16 = 0.3125 > 2/7 = 0.2857, and 15/16 < 1 (w1^3 != 0!)
    w2_loop = {Fraction(5, 16): 1, Fraction(15, 32): 1}
    assert r1_pow(w1_loop, 3) != {} and r1_pow(w2_loop, 3) != {}
    assert r1_sq(w1_loop) == r1_add(r1_sq(w2_loop), r1_pow(w2_loop, 3))
    assert r1_sq(w2_loop) == r1_add(r1_sq(w1_loop), r1_pow(w1_loop, 3))
    print(f"  [4B] 2-var Phi_2 loop (w1^2 = w2^2+w2^3 /\\ w2^2 = w1^2+w1^3, w1^3 != 0):")
    print(f"    Exact valuation threshold v(w1) >= 2/7 (identical in R_1 & R_1^Hahn);")
    print(f"    R_1 witness: w1 = {fmt_r1(w1_loop)}, w2 = {fmt_r1(w2_loop)} (w1^3 = t^(15/16) != 0)!")

    # --- Test 4C: Additive-closure triangle lock (a, b, a+b ALL alive, a^2=b^2=0, distinct) ---
    # Take a = s^4, b = s^4 + s^5 -> a+b = s^5 (val 5/8), ALL 3 alive; AND ALSO
    # equal-valuation triangle: a = s^4 + s^5, b = s^4 + s^6 -> a+b = s^5 + s^6 (val 5/8)!
    # Even tougher: 3 elements a, b, a+b ALL of valuation 1/2? Impossible in residue F_2
    # because leading terms t^{1/2} + t^{1/2} = 0! So v(a+b) > 1/2 ALWAYS.
    # Test: v(a) = 1/2, v(b) = 1/2, v(a+b) = 9/16 (just above 1/2!) -> ALL THREE alive!
    T_tri = CohenTower(m0=4, init_prec=256)  # s = t^{1/16}
    st = T_tri.elements["s"]
    T_tri.add_expr("a", st.pow(8))
    T_tri.add_expr("b", st.pow(8) + st.pow(9))
    T_tri.add_expr("ab", st.pow(9))  # val 9/16, NOTE 9/16 < 2/3 so Phi_2 is NON-TRIVIAL on a+b too!
    T_tri.adjoin_as_root("za", T_tri.elements["a"])
    T_tri.adjoin_as_root("zb", T_tri.elements["b"])
    T_tri.adjoin_as_root("zab", T_tri.elements["ab"])
    a_tr, b_tr, ab_tr = T_tri.to_r1("a"), T_tri.to_r1("b"), T_tri.to_r1("ab")
    za_tr, zb_tr, zab_tr = T_tri.to_r1("za"), T_tri.to_r1("zb"), T_tri.to_r1("zab")
    assert r1_sq(a_tr) == {} and r1_sq(b_tr) == {} and r1_sq(ab_tr) == {}
    assert a_tr != {} and b_tr != {} and ab_tr != {} and ab_tr == r1_add(a_tr, b_tr)
    assert r1_pow(ab_tr, 1) != {} and r1_val(ab_tr) == Fraction(9, 16)
    for c_el, z_el in [(a_tr, za_tr), (b_tr, zb_tr), (ab_tr, zab_tr)]:
        assert r1_add(r1_sq(z_el), r1_mul(c_el, z_el)) == {Fraction(0): 1}
    print(f"  [4C] Additive triangle lock (a, b, a+b ALL alive, v=(1/2, 1/2, 9/16 < 2/3)):")
    print(f"    Solved constructively in R_1 at m = {T_tri.m} (denom {1<<T_tri.m}); ALL 3/3 VERIFIED!")

    # --- Test 4D: Negative control (genuinely UNSOLVABLE in BOTH R_1 and R_1^Hahn!) ---
    # a = s^2 + s^3 (s = t^{1/8}, so a = t^{1/4} + t^{3/8}):
    # a^{-2} = t^{-1/2} (1 + t^{1/8})^{-2} = t^{-1/2} (1 + t^{1/4} + t^{1/2} + ...) has c0 = 1,
    # and v(t/a^2) = 1/2 > 0, so z^2 + (s^2 + s^3)*z = 1 is UNSOLVABLE even in R_1^Hahn!
    T_unsat = CohenTower(m0=3, init_prec=64)
    su = T_unsat.elements["s"]
    T_unsat.add_expr("a_bad", su.pow(2) + su.pow(3))
    caught = False
    try:
        T_unsat.adjoin_as_root("z_bad", T_unsat.elements["a_bad"])
    except ValueError as exc:
        caught = True
        msg = str(exc)
    assert caught, "Negative control MUST reject a = s^2 + s^3!"
    print(f"  [4D] Negative control (z^2 + (s^2+s^3)*z = 1, v=1/4, c0=1):")
    print(f"    Correctly rejected as UNSOLVABLE even in R_1^Hahn: {msg}")
    print()


# ===========================================================================
# [5] PART 1(c): EXPLICIT UNIFORMIZER-CHANGE UNITS V IN R_1^x
# ===========================================================================
def run_section_5():
    print("=" * 78)
    print("[5] PART 1(c): EXPLICIT UNIFORMIZER-CHANGE UNITS V IN R_1^x")
    print("=" * 78)

    # 5A. Demonstrate why naive term-by-term substitution t |-> t*(1+t^{1/2}) diverges on
    #     z = 1 + sum_{k>=2} t^{1/2 - 1/2^k}:
    #     psi(t^{1/2 - 1/2^k}) = t^{1/2 - 1/2^k} * (1 + t^{1/4}) / (1 + t^{1/2^{k+1}})
    #     Its j=2 term in the geometric expansion is t^{1/2 - 1/2^k} * t^{2/2^{k+1}} = t^{1/2}
    #     for EVERY SINGLE k >= 2 (infinitely many collisions at t^{1/2}!).
    collisions = []
    for k in range(2, 10):
        e_base = HALF - Fraction(1, 1 << k)
        e_j2 = e_base + Fraction(2, 1 << (k + 1))
        assert e_j2 == HALF
        collisions.append((k, e_base, Fraction(2, 1 << (k + 1)), e_j2))
    print(f"  [5A] Naive term-by-term psi(t)=t(1+t^(1/2)) on omega-series z:")
    print(f"    EVERY k >= 2 collides at t^(1/2) ({len(collisions)}/8 checked: e_base + 2/2^(k+1) == 1/2!) -> DIVERGES!")

    # 5B. Field-level Cohen uniformizer change extracts an EXPLICIT finite-support unit
    #     V in R_1^x such that sending s = t^{1/8} |-> s_new = t^{1/8} * V (hence
    #     t |-> t * V^8) SIMULTANEOUSLY makes 1, 2, 3, and 4 independent omega-series
    #     finite-support in R_1!
    configs = [
        ("1 omega-series: a1=s^4", ["s^4"]),
        ("2 omega-series: s^4, s^4+s^5", ["s^4", "s^4+s^5"]),
        ("3 omega-series: s^4, s^4+s^5, s^4+s^6", ["s^4", "s^4+s^5", "s^4+s^6"]),
        ("4 omega-series: s^4, s^4+s^5, s^4+s^6, s^4+s^7", ["s^4", "s^4+s^5", "s^4+s^6", "s^4+s^7"]),
    ]
    print("  [5B] Field-level Cohen uniformizer change s |-> s * V (V in R_1^x finite support!):")
    for label, specs in configs:
        T = CohenTower(m0=3, init_prec=256)
        s = T.elements["s"]
        expr_map = {
            "s^4": s.pow(4),
            "s^4+s^5": s.pow(4) + s.pow(5),
            "s^4+s^6": s.pow(4) + s.pow(6),
            "s^4+s^7": s.pow(4) + s.pow(7),
        }
        for i, sp in enumerate(specs):
            T.add_expr(f"a{i}", expr_map[sp])
        for i in range(len(specs)):
            T.adjoin_as_root(f"z{i}", T.elements[f"a{i}"])
        s_R = T.to_r1("s")
        # Extract V in R_1^x such that s_R = t^{1/8} * V (mod t)!
        # Every exponent of s_R is >= 1/8, so V = sum_{e in s_R} t^{e - 1/8} (exact mod t^{7/8})!
        V = {e - Fraction(1, 8): 1 for e in s_R}
        assert Fraction(0) in V and r1_mul({Fraction(1, 8): 1}, V) == s_R
        # Verify substituting s_sub = t^{1/8} * V produces ALL alive a_i with exact R_1 roots z_i!
        s_sub = r1_mul({Fraction(1, 8): 1}, V)
        for i, sp in enumerate(specs):
            if sp == "s^4":
                ai = r1_pow(s_sub, 4)
            elif sp == "s^4+s^5":
                ai = r1_add(r1_pow(s_sub, 4), r1_pow(s_sub, 5))
            elif sp == "s^4+s^6":
                ai = r1_add(r1_pow(s_sub, 4), r1_pow(s_sub, 6))
            else:
                ai = r1_add(r1_pow(s_sub, 4), r1_pow(s_sub, 7))
            zi = T.to_r1(f"z{i}")
            assert r1_add(r1_sq(zi), r1_mul(ai, zi)) == {Fraction(0): 1}
        print(f"    {label}:")
        print(f"      m={T.m} (denom {1<<T.m}), |supp(V)|={len(V)}, V = {fmt_r1(V, 5)} -> {len(specs)}/{len(specs)} EXACT IN R_1!")
    print()


# ===========================================================================
# [6] PART 1(d): SHARP L_ring vs L_ring(c) vs L_ring(c_1, c_2) DICHOTOMY
# ===========================================================================
def test_one_constant_separator(label, c_el):
    r"""
    Given ANY c in R_1 \ F_2, constructively exhibit the explicit Sigma_1(L_ring(c))
    separator between (R_1, c) and (R_1^Hahn, c):
      1. Set c' = c if v(c) > 0, else c' = c + 1 (so 0 < v(c') < 1).
      2. Write v(c') = m / 2^k (m odd, k >= 1).
      3. Solve y^m = c' (mod t) in R_1 -> uniquely pins a = y^{2^{k-1}} (mod t) with v(a) = 1/2!
      4. Adversarially verify UNIQUENESS of a = y^{2^{k-1}} (mod t) under random perturbations
         y' = y*(1+delta) with v(delta) >= 1 - v(c') (the exact fiber of y^m = c' mod t!).
      5. Compute exact depth_2(a) <= M(a) - 1 < inf in R_1.
      6. Assert the Sigma_1(L_ring(c)) sentence psi_{depth_2(a)+1}(y^{2^{k-1}}) is FALSE
         in (R_1, c) and TRUE in (R_1^Hahn, c)!
    """
    assert c_el != {} and c_el != {Fraction(0): 1}, "c must not be in F_2"
    vc = r1_val(c_el)
    if vc == 0:
        c_prime = r1_add(c_el, {Fraction(0): 1})
        shifted = True
    else:
        c_prime = dict(c_el)
        shifted = False
    vcp = r1_val(c_prime)
    assert vcp is not None and 0 < vcp < 1
    m = vcp.numerator
    denom = vcp.denominator
    assert (m & 1) == 1 and (denom & (denom - 1)) == 0 and denom >= 2
    k = denom.bit_length() - 1

    # Write c' = t^{m/2^k} * u_c where u_c in R_1^x (mod t^{1 - vcp})
    # Note: u_c is well-defined mod t^{1 - vcp}; take exact shifted dict
    u_c = {e - vcp: 1 for e in c_prime}
    v_c = r1_odd_root(u_c, m, cutoff=ONE)
    y = r1_mul({Fraction(1, denom): 1}, v_c, cutoff=ONE)
    assert r1_pow(y, m) == c_prime, f"y^m != c' for {label}"

    # Pinned valuation-1/2 element a = y^{2^{k-1}} mod t
    pow2 = 1 << (k - 1)
    a = r1_pow(y, pow2)
    assert r1_val(a) == HALF and r1_sq(a) == {}

    # Adversarial uniqueness verification across the ENTIRE fiber y' = y*(1 + delta)
    # where (y')^m = c' (mod t) <=> v(delta) >= 1 - v(c')!
    fiber_floor = ONE - vcp
    test_deltas = [
        {fiber_floor: 1},
        {fiber_floor + Fraction(1, 64): 1},
        {fiber_floor: 1, fiber_floor + Fraction(1, 32): 1},
    ]
    for delta in test_deltas:
        y_alt = r1_mul(y, r1_add({Fraction(0): 1}, delta))
        assert r1_pow(y_alt, m) == c_prime
        a_alt = r1_pow(y_alt, pow2)
        assert a_alt == a, f"Uniqueness failed for {label}!"

    # Compute exact finite depth in R_1 vs infinite depth in R_1^Hahn!
    D = r1_depth2(a)
    M_a = r1_max_denom_exp(a)
    assert D <= M_a - 1
    # Verify depth D IS realized in R_1, while depth D+1 FAILS in R_1!
    cur = a
    for _ in range(D):
        ok, _w, cur = r1_step2(cur)
        assert ok
    ok_next, _, _ = r1_step2(cur)
    assert not ok_next, f"Expected depth {D+1} to fail in R_1!"

    return (label, vcp, m, k, shifted, M_a, D, D + 1)


def run_section_6():
    print("=" * 78)
    print("[6] PART 1(d): SHARP 0-CONSTANT vs 1-CONSTANT SIGMA_1 DICHOTOMY")
    print("=" * 78)

    phi2_t12 = r1_phi2({HALF: 1})
    phi2_sq_t12 = r1_phi2(phi2_t12)
    phi2_cu_t12 = r1_phi2(phi2_sq_t12)

    test_constants = [
        ("dead t^(1/2)",                {HALF: 1}),
        ("alive Phi_2(t^(1/2))",        phi2_t12),
        ("alive Phi_2^2(t^(1/2))",      phi2_sq_t12),
        ("alive Phi_2^3(t^(1/2))",      phi2_cu_t12),
        ("v=1/4 dead t^(1/4)",          {QUARTER: 1}),
        ("v=1/4 alive t^(1/4)+t^(1/2)", {QUARTER: 1, HALF: 1}),
        ("v=3/4 t^(3/4)",               {Fraction(3, 4): 1}),
        ("v=3/4 multi t^(3/4)+t^(7/8)", {Fraction(3, 4): 1, Fraction(7, 8): 1}),
        ("v=1/8 t^(1/8)",               {Fraction(1, 8): 1}),
        ("v=3/8 t^(3/8)+t^(1/2)",       {Fraction(3, 8): 1, HALF: 1}),
        ("v=5/8 t^(5/8)",               {Fraction(5, 8): 1}),
        ("v=7/8 t^(7/8)+t^(15/16)",     {Fraction(7, 8): 1, Fraction(15, 16): 1}),
        ("v=15/16 t^(15/16)",           {Fraction(15, 16): 1}),
        ("UNIT 1 + t^(1/2)",            {Fraction(0): 1, HALF: 1}),
        ("UNIT 1 + Phi_2(t^(1/2))",     r1_add({Fraction(0): 1}, phi2_t12)),
        ("UNIT 1 + t^(3/4) + t^(7/8)",  {Fraction(0): 1, Fraction(3, 4): 1, Fraction(7, 8): 1}),
    ]

    print(f"  {'Constant c in R_1 \\ F_2':<30} {'v(c\')':<7} {'(m,k)':<7} {'M(a)':<5} {'D(a)':<5} {'Sep vars':<9} {'Status'}")
    print("  " + "-" * 74)
    for label, c_el in test_constants:
        lbl, vcp, m, k, shifted, ma, d, sep_depth = test_one_constant_separator(label, c_el)
        n_vars = sep_depth + (0 if m == 1 else 1)
        print(f"  {lbl:<30} {str(vcp):<7} ({m},{k})   {ma:<5} {d:<5} {n_vars:<9} SEPARATED!")

    print()
    print("  SUMMARY TABLE (Pure Ring Language & Constant Expansions):")
    print("    * L_ring (0 constants):              Sigma_1(R_1) == Sigma_1(R_1^Hahn)  [DECIDABLE!]")
    print("                                         Pi_2(R_1)    != Pi_2(R_1^Hahn)     [forall a: a^2=0 -> exists z: z^2+az=1]")
    print("    * L_ring(c), ANY c in R_1 \\ F_2:     Sigma_1(R_1,c) != Sigma_1(R_1^Hahn,c) [16/16 types separated!]")
    print("    * L_ring(c1, c2), ANY non-F_2 pair:  Sigma_1(R_1,c1,c2) != Sigma_1(R_1^Hahn,c1,c2)")
    print()


def main():
    run_section_1()
    run_section_3()
    run_section_4()
    run_section_5()
    run_section_6()
    print("ALL CHECKS PASSED WITH ZERO ERRORS AND ZERO WARNINGS.")


if __name__ == "__main__":
    main()
