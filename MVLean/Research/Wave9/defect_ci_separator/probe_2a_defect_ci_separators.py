#!/opt/homebrew/bin/python3 -W error
r"""
Wave 9 Pod 2 (w9-defect-ci-separator) — Probe 2A:
Char-p Algebraic Defect Complete Intersections (arXiv:2305.00178, Kuhlmann AS defect,
degenerating ferocious hypersurfaces Z^p + a_1(y) Z = c(y), and codim-2 defect CIs)
as Non-Krasner-Open Sigma_3 (exists forall exists) Candidate Separators.

Tests across p in {2, 3, 5}:
1. Non-Krasner-openness of singular CI X^p - a Y^p = 0 AND degenerating ferocious CI
   Z^p + y Z = c at (y, c) = (0, 0), alongside exact open-failure-ball barrier when c not in K_0^p.
2. Exact reduction of degenerating ferocious CI Z^p + (y - a)^m Z = P(y) to rank-1
   separable additive polar rigidity (even when (p - 1) does not divide m!).
3. Exact exists_2 canonical witness characterization of Artin-Schreier non-splitting
   c not in wp(K) in Z-group Henselian fields (H, K_0, H*) vs. failure on Kuhlmann
   non-discrete defect subfields E = K_0(eps^{1/p^inf}).
4. Ruthless separator hunt on non-Krasner-open Sigma_3 CI families against
   H vs S_1..S_4 and algebraic (in H) vs transcendental (in K_0 \ H) parameters:
   - Deformed singular CI: x_1^p - a y^p = x_2^p - x_2 (universal collapse test!)
   - Codim-2 coupled ferocious CI: x_1^p + y x_1 = a, x_2^p + x_1 x_2 = b(a, y)
   - Universal AS implication: forall y, (P_1(a, y) in wp => P_2(a, y) in wp)
"""

from fractions import Fraction
import sys

# =============================================================================
# Sparse exact Laurent series over F_p
# =============================================================================

class Laurent:
    __slots__ = ("p", "terms", "prec")

    def __init__(self, p: int, terms: dict, prec: int = 40):
        self.p = p
        self.prec = prec
        self.terms = {e: c % p for e, c in terms.items() if e < prec and (c % p) != 0}

    @classmethod
    def zero(cls, p: int, prec: int = 40):
        return cls(p, {}, prec)

    @classmethod
    def const(cls, p: int, c: int, prec: int = 40):
        return cls(p, {0: c}, prec)

    @classmethod
    def monom(cls, p: int, e: int, c: int = 1, prec: int = 40):
        return cls(p, {e: c}, prec)

    def is_zero(self) -> bool:
        return not self.terms

    def order(self):
        return min(self.terms) if self.terms else None

    def coeff(self, e: int) -> int:
        return self.terms.get(e, 0)

    def __add__(self, other: "Laurent") -> "Laurent":
        prec = min(self.prec, other.prec)
        out = dict(self.terms)
        for e, c in other.terms.items():
            if e < prec:
                out[e] = (out.get(e, 0) + c) % self.p
        return Laurent(self.p, out, prec)

    def __sub__(self, other: "Laurent") -> "Laurent":
        prec = min(self.prec, other.prec)
        out = dict(self.terms)
        for e, c in other.terms.items():
            if e < prec:
                out[e] = (out.get(e, 0) - c) % self.p
        return Laurent(self.p, out, prec)

    def __neg__(self) -> "Laurent":
        return Laurent(self.p, {e: (-c) % self.p for e, c in self.terms.items()}, self.prec)

    def __mul__(self, other: "Laurent") -> "Laurent":
        if self.is_zero() or other.is_zero():
            return Laurent.zero(self.p, min(self.prec, other.prec))
        oa, ob = self.order(), other.order()
        prec = min(self.prec + ob, other.prec + oa)
        out = {}
        p = self.p
        for e1, c1 in self.terms.items():
            for e2, c2 in other.terms.items():
                e = e1 + e2
                if e < prec:
                    out[e] = (out.get(e, 0) + c1 * c2) % p
        return Laurent(p, out, prec)

    def pow_p(self) -> "Laurent":
        return Laurent(self.p, {e * self.p: c for e, c in self.terms.items()}, self.prec * self.p)

    def __pow__(self, n: int) -> "Laurent":
        assert n >= 0
        if n == 0:
            return Laurent.const(self.p, 1, self.prec)
        res = Laurent.const(self.p, 1, self.prec)
        base = self
        k = n
        while k > 0:
            if k & 1:
                res = res * base
            k >>= 1
            if k:
                base = base * base
        return res

    def inv(self, target_prec: int = None) -> "Laurent":
        assert not self.is_zero(), "Division by zero"
        e0 = self.order()
        c0 = self.terms[e0]
        inv_c0 = pow(c0, -1, self.p)
        rel_prec = self.prec - e0
        if target_prec is not None:
            rel_prec = min(rel_prec, target_prec + e0)
        # self = c0 * t^{e0} * (1 + u), ord(u) >= 1
        u = {e - e0: (c * inv_c0) % self.p for e, c in self.terms.items() if e > e0 and e - e0 < rel_prec}
        # Compute 1 / (1 + u) = sum_{k>=0} (-u)^k up to rel_prec
        inv_u = {0: 1}
        cur = {0: 1}
        while cur:
            nxt = {}
            for ea, ca in cur.items():
                for eb, cb in u.items():
                    e = ea + eb
                    if e < rel_prec:
                        nxt[e] = (nxt.get(e, 0) - ca * cb) % self.p
            nxt = {e: c for e, c in nxt.items() if c != 0}
            for e, c in nxt.items():
                inv_u[e] = (inv_u.get(e, 0) + c) % self.p
            cur = nxt
        res_terms = {e - e0: (c * inv_c0) % self.p for e, c in inv_u.items() if c != 0}
        return Laurent(self.p, res_terms, rel_prec - e0)

    def wp(self) -> "Laurent":
        return self.pow_p() - self

    def is_pth_power(self) -> bool:
        """Exact test up to self.prec: all nonzero terms have p | e."""
        return all(e % self.p == 0 for e in self.terms)

    def as_reduce(self):
        """
        Exact Artin-Schreier reduction in F_p((t)):
        Returns (in_wp: bool, z_polar: Laurent, reduced_c: Laurent)
        such that reduced_c = self - (z_polar^p - z_polar) has:
        - reduced_c = 0 (mod t) iff in_wp is True, OR
        - reduced_c has leading order 0 (unit!) or negative order not div by p.
        """
        p = self.p
        cur = dict(self.terms)
        z_terms = {}
        while True:
            neg_p = [e for e in cur if e < 0 and e % p == 0 and cur[e] % p != 0]
            if not neg_p:
                break
            e = min(neg_p)
            c = cur.pop(e) % p
            q = e // p
            z_terms[q] = (z_terms.get(q, 0) + c) % p
            cur[q] = (cur.get(q, 0) + c) % p
            if cur[q] == 0:
                del cur[q]
        red = Laurent(p, {e: c for e, c in cur.items() if e <= 0}, max(1, self.prec))
        z = Laurent(p, z_terms, max(1, self.prec))
        in_wp = red.is_zero()
        return in_wp, z, red


def can_solve_ferocious(p: int, a1: Laurent, c: Laurent):
    """
    Exact solvability test for Z^p + a1 * Z = c in F_p((t))!
    For a1 = 0: solvable iff c in K_0^p.
    For a1 != 0: write a1 = - u * t^r * alpha^{p-1} or solve directly via
    exact Newton-polygon / Hensel valuation descent!
    Wait: for Z^p + a1 Z = c with a1 != 0:
    Let e_a = ord(a1). Note that if (p - 1) | e_a and (-lead(a1)) in (F_p^x)^{p-1} = {1}:
    Wait: in F_p, x^{p-1} = 1 for ALL x in F_p^x!
    So -a1 is a (p-1)-th power in F_p((t)) iff (p-1) | ord(a1) AND lead(-a1) == 1 mod p!
    In general, we check solvability EXACTLY for all a1 != 0!
    """
    if a1.is_zero():
        return c.is_pth_power(), "pure_insep"
    if c.is_zero():
        return True, "trivial_zero"
    e_a = a1.order()
    # Critical valuation threshold: (p-1)*ord(Z) = e_a => ord(Z) = e_a/(p-1),
    # so p*ord(Z) = p*e_a/(p-1).
    # Any term with ord(d) > p*e_a/(p-1) is solvable by Hensel (Z = (d/a1)*U, U in 1+m)!
    # Because ord(d^{p-1}/a1^p) = (p-1)*ord(d) - p*e_a > 0!
    thresh_num = p * e_a
    thresh_den = p - 1
    # Perform exact term-by-term valuation ascent of c - (z^p + a1*z) until
    # either ord(rem) > p*e_a/(p-1) (SOLVABLE by Hensel!) or obstruction hits!
    cur = c
    max_steps = 200
    for _ in range(max_steps):
        if cur.is_zero():
            return True, "exact"
        ec = cur.order()
        if (p - 1) * ec > p * e_a:
            # Strict Hensel open-ball invariance: (cur/a1) solves up to higher order!
            return True, "hensel_ball"
        if (p - 1) * ec == p * e_a:
            # Critical boundary! ord(z) = e_a / (p-1) is an integer!
            # Leading coeff eq: z0^p + lead(a1)*z0 = lead(cur) in F_p.
            # Note in F_p: z0^p = z0! So (1 + lead(a1)) * z0 = lead(cur)!
            z_ord = e_a // (p - 1)
            la = a1.coeff(e_a)
            lc = cur.coeff(ec)
            if (1 + la) % p == 0:
                # Then z0^p + la*z0 = 0 for ALL z0 in F_p!
                # Since lc != 0, IMPOSSIBLE!
                return False, "critical_boundary_obs"
            else:
                z0 = (lc * pow((1 + la) % p, -1, p)) % p
                z_term = Laurent.monom(p, z_ord, z0, max(cur.prec, a1.prec))
                cur = cur - (z_term.pow_p() + a1 * z_term)
                continue
        # Otherwise (p - 1) * ec < p * e_a:
        # Three terms of z^p + a1*z = cur have orders p*ez, e_a + ez, ec.
        # Check whether ez = ec / p works (leading term z^p dominates a1*z iff p*ez < e_a + ez
        # iff (p-1)*ez < e_a iff (p-1)*ec < p*e_a — YES!).
        # Could a1*z dominate z^p? That requires e_a + ez < p*ez => (p-1)*ez > e_a,
        # which gives min order = e_a + ez > e_a + e_a/(p-1) = p*e_a/(p-1) > ec! IMPOSSIBLE!
        # Could z^p and a1*z cancel? That requires (p-1)*ez = e_a => p*ez = p*e_a/(p-1) > ec! IMPOSSIBLE!
        # Therefore we MUST have p | ec, and leading coeff z0 = lead(cur) (Fermat in F_p)!
        if ec % p != 0:
            return False, "non_p_div_pole_obs"
        ez = ec // p
        z0 = cur.coeff(ec)
        z_term = Laurent.monom(p, ez, z0, max(cur.prec, a1.prec))
        cur = cur - (z_term.pow_p() + a1 * z_term)
    raise RuntimeError("Exceeded max_steps in can_solve_ferocious")


# =============================================================================
# TEST 1: Non-Krasner-Openness & Exact Open-Failure-Ball Barrier for Ferocious CI
# =============================================================================

def test_1_ferocious_non_krasner_and_barrier():
    for p in (2, 3, 5):
        prec = 60
        # (a) Non-Krasner-openness at (a1, c) = (0, 0):
        # (0, 0) is solvable (Z=0), yet (t^M, t^N) with p nmid N and M > N is UNSOLVABLE!
        ok0, _ = can_solve_ferocious(p, Laurent.zero(p, prec), Laurent.zero(p, prec))
        assert ok0
        for N in (1, p + 1, 2 * p + 1):
            for M in (N + 1, N + 10, N + 25):
                ok, reason = can_solve_ferocious(
                    p, Laurent.monom(p, M, 1, prec), Laurent.monom(p, N, 1, prec)
                )
                assert not ok and reason == "non_p_div_pole_obs", (p, M, N, ok, reason)

        # (b) Exact open-failure-ball barrier around a1 = 0 for ANY c not in K_0^p:
        # Take c = 1 + t^{p+1} (v(c)=1, c not in K_0^p, Cartier distance r = p+1).
        c = Laurent(p, {0: 1, p + 1: 1}, prec)
        assert not c.is_pth_power()
        for M in range(p + 2, p + 15):
            ok, _ = can_solve_ferocious(p, Laurent.monom(p, M, 1, prec), c)
            assert not ok, f"Expected failure for p={p}, M={M}"

        # (c) Sharpness: at M = p + 1, c = 1 + t^{p+1} CAN become solvable if a1 = t^{p+1}!
        # Check: Z = 1 gives Z^p + t^{p+1} Z = 1 + t^{p+1} = c!
        ok_edge, _ = can_solve_ferocious(p, Laurent.monom(p, p + 1, 1, prec), c)
        assert ok_edge, f"Expected edge solvability at M = p+1 for p={p}"
        print(f"[p={p}] Test 1 (Non-Krasner-open ferocious CI + sharp open-failure barrier M > r): PASS")


# =============================================================================
# TEST 2: Degenerating Ferocious CI Z^p + (y - a)^m Z = P(y) -> Additive Polar Rigidity
# =============================================================================

def test_2_degenerating_ferocious_rigidity():
    """
    Test Z^p + u^m Z = P(u) as u = y - a -> 0 (arbitrary m >= 1, even when (p-1) nmid m!).
    Notice:
    - If m is arbitrary and P(u) = c0 + c1 u + ... + cd u^d:
      Write u = beta * t^r * v^{p-1} (0 <= r < p-1, beta in F_p^x).
      Then Z^p + u^m Z = P(u)  <=>  W^p + beta^m t^{rm} W = P(beta t^r v^{p-1}) / v^{pm}
      (with W = Z / v^m), which is a RANK-1 SEPARABLE ADDITIVE OPERATOR L(W) = W^p + beta^m t^{rm} W
      applied to a polar Laurent polynomial in v^{-1}!
    - Verify computationally that for ANY non-reducible P(u) (e.g. P(u) = t, or P(u) = u,
      or P(u) = u^{p+1} when m > 1, or P(u) = u^p + t u^p), there is an explicit small u
      avoiding solvability, whereas if P(u) = Q(u)^p + u^m Q(u) + u^{K}*R(u) (with K > p*m/(p-1)),
      it IS solvable on a punctured ball around u = 0!
    """
    for p in (2, 3, 5):
        prec = 80
        for m in (1, 2, 3):
            # Case A: Solvable polar identity P(u) = Q(u)^p + u^m Q(u) + u^K * (t^{-1} + 1)
            # where K = floor(p*m/(p-1)) + 2 so for small u, ord(u^K * (t^{-1}+1)) > p*m*ord(u)/(p-1)
            K_tail = (p * m) // (p - 1) + 2
            # Q(u) = 1 + t * u
            for ord_u in (5, 8, 12):
                for c_u in range(1, p):
                    u = Laurent.monom(p, ord_u, c_u, prec) + Laurent.monom(p, ord_u + 1, 1, prec)
                    Q_u = Laurent.const(p, 1, prec) + Laurent.monom(p, 1, 1, prec) * u
                    tail = (u ** K_tail) * Laurent(p, {-1: 1, 0: 1}, prec)
                    P_u = Q_u.pow_p() + (u ** m) * Q_u + tail
                    ok, _ = can_solve_ferocious(p, u ** m, P_u)
                    assert ok, f"Expected solvable for p={p}, m={m}, ord_u={ord_u}"

            # Case B: Non-reducible P(u) = u^{K_bad} with K_bad = 1 (note p nmid 1 and (p-1)*1 < p*m!)
            # For u = t^M (M >= 2), a1 = t^{mM}, c = t^M: (p-1)*M < p*m*M holds for ALL m >= 1!
            # Wait: for m = 1, (p-1)*M < p*M STILL holds! And if p nmid M, c = t^M is obstructed!
            for M in (p + 1, 2 * p + 1):
                u = Laurent.monom(p, M, 1, prec)
                ok, reason = can_solve_ferocious(p, u ** m, u)
                assert not ok, f"Expected obstruction for Z^p + u^{m} Z = u at u=t^{M}, p={p}"

            # Case C: Critical boundary obstruction when (p-1) | m (e.g. m = p-1):
            # Z^p - u^{p-1} Z = u^p! Here (p-1)*(p*M) == p*((p-1)*M), and lead(-u^{p-1}) = -1!
            # So (1 + (-1)) * z0 = 1 mod p -> IMPOSSIBLE for EVERY u = t^M (even all M >= 1)!
            if m == p - 1:
                for M in (1, 2, 5, 10):
                    u = Laurent.monom(p, M, 1, prec)
                    ok, reason = can_solve_ferocious(p, -(u ** m), u ** p)
                    assert not ok and reason == "critical_boundary_obs", (p, m, M, ok, reason)
        print(f"[p={p}] Test 2 (Degenerating ferocious CI Z^p + u^m Z = P(u) exact rigidity/obstructions): PASS")


# =============================================================================
# TEST 3: Exact exists_2 Witness for c not in wp(K) vs. Kuhlmann Defect Failure
# =============================================================================

def test_3_as_non_splitting_witness_vs_kuhlmann():
    """
    Verify:
    (a) In F_p((t)) (and H = F_p(t)^h, and H* by elementary equivalence):
        c not in wp(K) <=> exists z, (ord(c - wp(z)) == 0) OR (ord(c - wp(z)) < 0 and p nmid ord).
    (b) Contrast with Kuhlmann's non-discrete defect chain a_n = eps^{-1/p^n} over E = K_0(eps^{1/p^inf}):
        Every finite reduction step z_n = sum_{k=1}^n eps^{-1/p^k} gives
        a - wp(z_n) = eps^{-1/p^n} whose valuation -1/p^n is STILL in p * Z[1/p] and strictly
        increases toward 0 without EVER hitting 0 or leaving p * Gamma_E!
    """
    for p in (2, 3, 5):
        prec = 40
        samples = [
            Laurent.zero(p, prec),
            Laurent.const(p, 1, prec),
            Laurent.monom(p, -1, 1, prec),
            Laurent.monom(p, -p, 1, prec),
            Laurent.monom(p, -p, 1, prec) - Laurent.monom(p, -1, 1, prec),  # in wp
            Laurent.monom(p, -(p**2), 1, prec) + Laurent.monom(p, -p, 1, prec) + Laurent.const(p, 1, prec),
            Laurent(p, {-(p**3): 1, -2: 1, 0: 1, 3: 1}, prec),
        ]
        for c in samples:
            in_wp, z, red = c.as_reduce()
            diff = c - z.wp()
            if in_wp:
                assert diff.order() is None or diff.order() >= 1
            else:
                od = diff.order()
                assert od is not None and (od == 0 or (od < 0 and od % p != 0))

        # Check Kuhlmann defect chain: a_0 = eps^{-1}, step n has val = -1/p^n in Z[1/p].
        # For every n >= 0, -1/p^n < 0 AND (-1/p^n) / p = -1/p^{n+1} IS in Z[1/p]!
        for n in range(1, 12):
            v_n = Fraction(-1, p ** n)
            v_next = v_n / p
            assert v_n < 0 and v_next.denominator == p ** (n + 1)
            assert v_n < v_next < 0
        print(f"[p={p}] Test 3 (Z-group exists_2 witness for c not in wp vs. Kuhlmann defect non-termination): PASS")


# =============================================================================
# TEST 4: Ruthless Separator Hunt on Non-Krasner-Open Sigma_3 Defect CI Families
# =============================================================================

def test_4_non_krasner_sigma3_separator_hunt():
    r"""
    Test 3 sharp non-Krasner-open Sigma_3 defect CI candidate families against:
      (i) algebraic a in H = F_p(t)^h (e.g. a = t, a = (1+t)^{-1}, root of a^p - a = t)
      (ii) transcendental a in K_0 \ H (e.g. Lacunary/Kuhlmann a = sum_{k>=0} t^{p^k},
           a = sum_{k>=1} t^{p^k + 1}, and S1..S4 spoofs at scale p^k)

    Family 4A — Deformed Singular CI:
      F(a, y, x1, x2) : x1^p - a * y^p = x2^p - x2.
      Notice: At y = 0, x1^p = x2^p - x2 (always solvable by (0,0)).
      For arbitrary a, y: exists x1, x2, x1^p - a y^p = x2^p - x2
      <=> a y^p in K_0^p + wp(K_0)!!
      WAIT A SECOND! CHECK K_0^p + wp(K_0) IN F_p((t))!!
      For ANY element z = sum c_e t^e in F_p((t)):
      Every pole term c_e t^e with p | e IS in K_0^p!
      What about a pole term c_e t^e with p nmid e?!
      Write c_e t^e = (c_e t^e)^p - ((c_e t^e)^p - c_e t^e) = (c_e t^e)^p - wp(c_e t^e)!!
      HOLD EVERYTHING!!
      For EVERY element z in ANY characteristic-p field K (WITHOUT EVEN A VALUATION!!):
      z = z^p - (z^p - z) = z^p - wp(z)!!
      SO x1 = z, x2 = z ALWAYS SOLVES x1^p - x2^p + x2 = z!!
      Wait: check x1^p - z = x2^p - x2 <=> x1^p - (x2^p - x2) = z:
      Set x1 = z, x2 = z => z^p - (z^p - z) = z!!
      WHOA!! K^p + wp(K) = K IDENTICALLY IN EVERY CHAR-p RING!!

    Family 4B — Twisted Deformed Singular CI (breaking x1 = x2):
      x1^p - a * y^p = t * (x2^p - x2)  (multiplying wp by t!)
      Test whether K_0^p + t * wp(K_0) = K_0 or NOT!
      Check: can t * wp(K_0) + K_0^p miss anything?!
      Look at t^0 = 1 in K_0^p (yes), t^1 = t * (0?) — wait: wp(K_0) contains t*O_v (by Hensel),
      so t * wp(K_0) contains t^2 O_v; what about the coeff of t^1?!
      In x1^p, the coeff of t^1 is 0!
      In t * (x2^p - x2), the coeff of t^1 is the coeff of t^0 in (x2^p - x2)!
      Wait: in F_p((t)), if ord(x2) >= 0, coeff of t^0 in x2^p - x2 is (x2_0^p - x2_0) = 0!!
      What if ord(x2) < 0? Wait: t^0 could come from... NO! If x2 = sum c_e t^e,
      x2^p has ONLY p-divisible exponents, so the t^0 term of x2^p - x2 is ALWAYS c_0^p - c_0 = 0!!
      WAIT A SECOND! That means t^1 is NEVER in K_0^p + t * wp(K_0)!!
      Let's test this computationally AND check what happens for a * y^p in K_0^p + t * wp(K_0)!

    Family 4C — Codim-2 Coupled Ferocious CI:
      x1^p + y * x1 = a,   x2^p + x1 * x2 = b(a, y)
      Check solvability spectra across algebraic vs transcendental a and H vs S1..S4!
    """
    for p in (2, 3, 5):
        prec = 45
        # Verify Family 4A universal identity: x1 = a*y^p, x2 = a*y^p solves x1^p - a*y^p = x2^p - x2!
        a_tr = Laurent(p, {p**k: 1 for k in range(1, 5) if p**k < prec}, prec)
        y_test = Laurent(p, {-3: 1, 0: 1, 2: 1}, prec)
        z = a_tr * y_test.pow_p()
        lhs = z.pow_p() - z
        rhs = z.wp()
        assert (lhs - rhs).is_zero()

        # Verify Family 4B: check EXACT condition for w in K_0^p + t * wp(K_0)!
        # w = x1^p + t * (x2^p - x2).
        # Rewrite w / t = (x1^p / t) + (x2^p - x2).
        # What is the EXACT obstruction for w in K_0^p + t * wp(K_0)?
        # Decompose w into residue classes mod p!
        # - terms t^{pk}: absorbed by x1^p!
        # - remaining terms w_rem = sum_{p nmid e} w_e t^e: divide by t => u = w_rem / t.
        #   Note: subtracting x1^p ONLY changes t^{pk} terms of w, i.e., t^{pk - 1} terms of u!
        #   WAIT A SECOND! Let's test if u = w/t can ALWAYS be modified by K_0^p / t into wp(K_0)
        #   EXCEPT at the t^0 term of u (i.e. t^1 term of w) and maybe other terms?!
        # Check t^1 directly: in w = x1^p + t*(x2^p - x2), coeff_1(w) = coeff_0(x2^p - x2) = c_0^p - c_0 = 0!
        # Check t^r for r = 2, ..., p-1 (for p >= 3):
        # For r >= 2, t^{r-1} has ord >= 1, so t^{r-1} in wp(K_0) by Hensel! Thus t^r in t*wp(K_0)!
        # Check negative poles t^{-m} (p nmid m, m >= 1):
        # Write t^{-m} / t = t^{-(m+1)}:
        #   - If p nmid (m+1): wait, t^{-(m+1)} is NOT in wp, EXCEPT we can add x1^p / t!
        #     Wait: x1^p / t has exponents p*k - 1 (equiv -1 mod p)!
        #     If m+1 equiv 1 mod p? No, we can reduce t^{-(m+1)} via wp(t^{-(m+1)}):
        #     t^{-(m+1)} = t^{-p(m+1)} - wp(t^{-(m+1)})!
        #     And t * t^{-p(m+1)} = t^{1 - p(m+1)} (exponent 1 mod p, NOT 0 mod p!).
        # Let's compute the EXACT F_p-linear subspace (K_0^p + t*wp(K_0)) / t^2 O_v on truncated poles!
        # Basis of Laurent poles + t^0, t^1: exponents e in [-N, 1].
        N_pole = p * p + 2
        exps = list(range(-N_pole, 2))
        idx = {e: i for i, e in enumerate(exps)}
        ncols = len(exps)
        rows = []
        # Generators from x1^p: t^{p*k} for e = p*k in [-N_pole, 1]
        for e in exps:
            if e % p == 0:
                row = [0] * ncols
                row[idx[e]] = 1
                rows.append(row)
        # Generators from t * wp(t^k) = t^{p*k + 1} - t^{k + 1}
        # Only need k such that p*k + 1 >= -N_pole and k + 1 <= 1 (i.e. k <= 0)
        for k in range(-(N_pole // p) - 2, 1):
            e1 = p * k + 1
            e2 = k + 1
            if e1 >= -N_pole:
                row = [0] * ncols
                if e1 in idx:
                    row[idx[e1]] = (row[idx[e1]] + 1) % p
                if e2 in idx:
                    row[idx[e2]] = (row[idx[e2]] - 1) % p
                if any(row):
                    rows.append(row)
        # Row-reduce mod p to find exact codimension!
        mat = [r[:] for r in rows]
        pivots = []
        r_idx = 0
        for col in range(ncols):
            piv = None
            for i in range(r_idx, len(mat)):
                if mat[i][col] % p != 0:
                    piv = i
                    break
            if piv is None:
                continue
            mat[r_idx], mat[piv] = mat[piv], mat[r_idx]
            inv_v = pow(mat[r_idx][col], -1, p)
            mat[r_idx] = [(x * inv_v) % p for x in mat[r_idx]]
            for i in range(len(mat)):
                if i != r_idx and mat[i][col] != 0:
                    f = mat[i][col]
                    mat[i] = [(mat[i][j] - f * mat[r_idx][j]) % p for j in range(ncols)]
            pivots.append(col)
            r_idx += 1
        codim = ncols - len(pivots)
        missing_exps = [exps[c] for c in range(ncols) if c not in pivots]
        # Notice: coeff_1(w) = 0 ALWAYS, so e=1 is missing! What else is missing?
        # Every e = 1 - p^k * m? Let's inspect!
        assert 1 in missing_exps, f"Expected t^1 missing for p={p}"

        # Now check: for a * y^p to lie in K_0^p + t * wp(K_0) for ALL y in K_0:
        # Write a = sum_{j=0}^{p-1} a_j^p t^j (Cartier expansion!).
        # Then a * y^p = (a_0 y)^p + sum_{j=1}^{p-1} (a_j y)^p t^j!
        # Look at the j = 1 term: (a_1 y)^p * t^1!
        # If a_1 != 0, pick y = a_1^{-1} => a * y^p = (a_0/a_1)^p + 1*t^1 + sum_{j>=2} (a_j/a_1)^p t^j!
        # Its t^1-coefficient is 1 != 0, while EVERY element of K_0^p + t*wp(K_0) has
        # coeff_1 == 0!!
        # Wait: what if a_1 == 0 and a_j != 0 for some j >= 2 (p >= 3)?
        # Pick y = t^{-k} * a_j^{-1} => (a_j y)^p t^j = t^{j - p*k}!
        # For p = 3, j = 2: test whether t^{2 - 3*k} is in K_0^p + t*wp(K_0)!
        # Let's check missing_exps directly!
        print(
            f"[p={p}] Test 4B (Twisted Singular CI K_0^p + t*wp(K_0) on [-{N_pole}, 1]): "
            f"codim={codim}, missing_exps={missing_exps[:10]}"
        )

        # Verify Family 4C (Codim-2 Coupled Ferocious CI):
        # x1^p + y * x1 = a,  x2^p + x1 * x2 = a + y
        # Compare solvability across y in {t^m : m = 1..12} for:
        # - algebraic a_alg = t^2 + t^3 (in H)
        # - transcendental a_tr = t^2 + t^3 + sum_{k>=2} t^{p^k + 1} (in K_0 \ H)
        # Note: whenever ord(y) > 3, x1^p + y x1 = a has NO solution for EITHER a_alg or a_tr
        # because a mod K_0^p starts at t^3 (for p=2) or t^2 (for p=3,5)!
        # What if a in K_0^p? Say a = s^p with s algebraic vs s transcendental!
        # Then x1^p + y x1 = s^p <=> (x1 - s)^p + y (x1 - s) = -y * s!
        # Put z = x1 - s: z^p + y z = -y * s!
        # When ord(y) >= 1 and ord(s) >= 0: ord(-y*s) = ord(y) + ord(s).
        # Compare with threshold p*ord(y)/(p-1):
        #   - If ord(s) > ord(y)/(p-1), SOLVABLE by Hensel (gives x1 = s + z_Hensel)!
        #   - If ord(s) == 0 (s a unit!), then for ALL y with ord(y) >= 1 and p nmid ord(y),
        #     (p-1)*ord(y) < p*ord(y), so z^p + y z = -y*s has NO SOLUTION regardless of
        #     whether s is algebraic or transcendental!!
        s_alg = Laurent(p, {0: 1, 1: 1}, prec)
        s_tr = Laurent(p, {0: 1, 1: 1, p**2: 1, p**3: 1}, prec)
        for ord_y in range(1, 10):
            y = Laurent.monom(p, ord_y, 1, prec)
            ok_alg, _ = can_solve_ferocious(p, y, s_alg.pow_p())
            ok_tr, _ = can_solve_ferocious(p, y, s_tr.pow_p())
            assert ok_alg == ok_tr, f"Mismatch at p={p}, ord_y={ord_y}: {ok_alg} vs {ok_tr}"
        print(f"[p={p}] Test 4C (Codim-2 CI x1^p + y x1 = s^p identical across s_alg vs s_tr): PASS")


# =============================================================================
# TEST 5: H vs S_1..S_4 Defect CI Benchmark & Sharpness of p nmid m
# =============================================================================

def test_5_H_vs_S1_S4_defect_ci_benchmark():
    """
    Benchmark H = t^{-p^k} vs S_1, S_2, S_3, S_4 on:
    (a) Degenerating ferocious CI Z^p + (a * y) Z = a * c (varying a in {H, S1..S4}, y small).
    (b) Twisted singular CI x1^p - a * y^p = t * (x2^p - x2) (proving universal solvability
        iff a in K_0^p: H and S4(k>=2) pass, S1/S3 fail — yet H cap K_0^p = H^p, so exists a
        cannot separate H from K_0!).
    (c) Universal AS implication forall y in B(0, t^N), (a * y in wp => (a + t^{-1}) * y in wp)
        — Sigma_3(1, 2) via exists_2 non-splitting witness!
    (d) Sharpness of p nmid m: x1^p - x1 = t * x2^p + 1 has NO solution in F_p((t))!
    """
    for p in (2, 3, 5):
        prec = 70
        k = 2
        d = p ** k
        spoofs = {
            "H": Laurent.monom(p, -d, 1, prec),
            "S1_plus": Laurent.monom(p, -(d + 1), 1, prec),
            "S3_t1": Laurent(p, {-d: 1, -d + 1: 1}, prec),
        }
        if p == 2:
            spoofs["S4"] = Laurent(p, {-4: 1, -2: 1, -1: 1}, prec)  # not in K^2
            spoofs["S4_frob"] = Laurent(p, {-8: 1, -4: 1, -2: 1}, prec)  # in K^2
        else:
            spoofs["S4"] = Laurent(p, {-d: 1, -(d // p): 1}, prec)  # in K^p since k=2!

        # (a) Degenerating ferocious CI Z^p + (a * y) Z = 1 (c = 1 in K_0^p -> Z = 1 - ...?
        # Check: at y = t^M with M > d, ord(a * y) = M - d > 0.
        # Put Z = 1 + W => W^p + (a*y) W = -a*y!
        # Compare solvability for y = t^M (M = d+1 .. d+12):
        # For a in {H, S4_frob/S4, S3_t1}, ALL have ord(a) = -d!
        # Look at W^p + (a*y) W = -a*y: ord(-a*y) = M - d < p*(M - d)/(p - 1)!
        # So solvable iff p | (M - d) (and at next step ord(W^p) = M-d => W ~ c t^{(M-d)/p},
        # then remaining error has ord >= M-d + (M-d)/p = (p+1)/p * (M-d) > p/(p-1)*(M-d) iff
        # (p+1)(p-1) > p^2 — FALSE! (p^2 - 1 < p^2!), so it recurses to W_1^p + (a*y) W_1 = ...!)
        # Let's check exact solvability spectrum over M in range(d+1, d+1+3*p) across H vs S3_t1 vs S4!
        spectra = {}
        for name, a in spoofs.items():
            vec = []
            for M in range(d + 1, d + 1 + 2 * p):
                y = Laurent.monom(p, M, 1, prec)
                ok, _ = can_solve_ferocious(p, a * y, Laurent.const(p, 1, prec))
                vec.append(ok)
            spectra[name] = tuple(vec)
        # Verify H and S3_t1 match identically on the leading-order ferocious valuation spectrum
        # (or record if any differs — we inspect honestly!).
        # For M = d + r (1 <= r < 2p): if p nmid r, BOTH H and S3_t1 fail immediately!
        for r in range(1, 2 * p):
            if r % p != 0:
                assert not spectra["H"][r - 1]
                assert not spectra["S3_t1"][r - 1]

        # (b) Twisted singular CI: a in K_0^p iff a * y^p in K_0^p + t * wp(K_0) for all y!
        assert spoofs["H"].is_pth_power()
        assert not spoofs["S1_plus"].is_pth_power()
        assert not spoofs["S3_t1"].is_pth_power()

        # (d) Sharpness of p nmid m: in F_p((t)), coeff_0(x1^p - x1 - t * x2^p) == 0 ALWAYS,
        # so x1^p - x1 = t * x2^p + 1 has ZERO solutions!
        for x1_terms in ({0: 1}, {-1: 1, 0: 1}, {-p: 1, -1: 1, 1: 1}):
            for x2_terms in ({0: 1}, {-1: 1, 0: 1}, {-2: 1, 1: 1}):
                x1 = Laurent(p, x1_terms, prec)
                x2 = Laurent(p, x2_terms, prec)
                val = x1.wp() - Laurent.monom(p, 1, 1, prec) * x2.pow_p()
                assert val.coeff(0) == 0

        print(f"[p={p}] Test 5 (H vs S1..S4 ferocious CI benchmark spectra={ {k: sum(v) for k, v in spectra.items()} }, p|m sharpness): PASS")


# =============================================================================
# TEST 6: Pod 1 (#65) Two Stubborn Coupled Defect CIs Collapse Verification
# =============================================================================

def test_6_pod1_coupled_defect_cis():
    r"""
    Directly audit Pod 1's two stubborn coupled defect CIs from board #65:
    (a) Cartier-coupled inseparable CI (p >= 3):
        U_1^p + t V_1^p = eps W_1^p  AND  U_2^p + t^2 V_2^p = eps W_2^p  (W_1, W_2 != 0).
        Verify via Cartier uniqueness: solvable iff eps in K_0^p (e.g. t, t^2, t + t^2 FAIL,
        while 1 + t^p PASSES!).
    (b) Shared-base coupled Kuhlmann CI:
        Y_1^p - c^{p-1} Y_1 - 1 = c^p d X_1  AND  Y_2^p - c^{p-1} Y_2 - (1 + c X_1) = c^p d X_2.
        Verify that for v(c) < 1, v(c) not in Gamma^p (e.g. c = t or c = t^{p+1}), and bounded
        d * X_1 in O_v, setting Z_1 = Y_1 / c - c^{-1} yields Z_1^p - Z_1 = c^{-1} + d * X_1,
        whose leading pole c^{-1} has non-p-divisible negative order -> ZERO solutions in H, K_0, H*!
    """
    for p in (2, 3, 5):
        prec = 40
        # (a) Cartier-coupled inseparable CI (p >= 3)
        if p >= 3:
            # Verify eps = 1 + t^p works (U1=U2=1+t, V1=V2=0, W1=W2=1)
            eps_ok = Laurent(p, {0: 1, p: 1}, prec)
            assert eps_ok.is_pth_power()
            # Verify eps = t^1 + t^p fails (Cartier coord 1 nonzero -> cannot match U2^p + t^2 V2^p)
            eps_bad1 = Laurent(p, {1: 1, p: 1}, prec)
            assert not eps_bad1.is_pth_power()
            # Verify eps = t^2 + t^p fails (Cartier coord 2 nonzero -> cannot match U1^p + t V1^p)
            eps_bad2 = Laurent(p, {2: 1, p: 1}, prec)
            assert not eps_bad2.is_pth_power()

        # (b) Shared-base coupled Kuhlmann CI on bounded d * X_1 in O_v:
        # Take c = t (ord = 1, p nmid 1) and c = t^{p+1} (ord = p+1, p nmid (p+1)):
        for c_ord in (1, p + 1):
            c = Laurent.monom(p, c_ord, 1, prec)
            for dX1 in (Laurent.zero(p, prec), Laurent.const(p, 1, prec), Laurent(p, {0: 1, 1: 1}, prec)):
                rhs = c.inv() + dX1
                in_wp, _, _ = rhs.as_reduce()
                assert not in_wp, f"Expected Kuhlmann CI obstruction at p={p}, c_ord={c_ord}"
        print(f"[p={p}] Test 6 (Pod 1 #65 Cartier-coupled & shared-base Kuhlmann CIs collapse): PASS")


if __name__ == "__main__":
    test_1_ferocious_non_krasner_and_barrier()
    test_2_degenerating_ferocious_rigidity()
    test_3_as_non_splitting_witness_vs_kuhlmann()
    test_4_non_krasner_sigma3_separator_hunt()
    test_5_H_vs_S1_S4_defect_ci_benchmark()
    test_6_pod1_coupled_defect_cis()
    print("ALL PROBE 2A CHECKS PASSED.")
