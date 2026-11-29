#!/usr/bin/env python3
"""
Wave 8 Dreamer Exp 01 (Seed 5 — Frontier B):
2-Variable Rational W_1 / W_2 Over Perfect L = F_p((t))^perf.

Probes:
  A. Image of 2-variable rational maps with non-isolated pole curves on grids in L^2:
     - (X, Y, 1/(X - Y))
     - (X, X / (Y^p - Y - X))
     - (1/X, 1/Y, 1/(X - Y))
     - (X / (X - Y), Y / (X - Y))
  B. 1-variable rational W_1 on L minus poles with multiple poles (e.g. 1/X, 1/(X-1), 1/(X-a))
     checking finite-union-of-cosets structure.
  C. Hunt for whether a 2-variable rational formula WITHOUT an existential curve
     quantifier can shatter subsets (IP) over perfect L.
"""
import sys
from fractions import Fraction

# Exact arithmetic in F_p((t))^perf using sparse dict {Fraction: int}
class PerfL:
    def __init__(self, p, coeffs=None):
        self.p = p
        self.c = {}
        if coeffs:
            for e, v in coeffs.items():
                v %= p
                if v:
                    self.c[Fraction(e)] = v

    @staticmethod
    def zero(p):
        return PerfL(p)

    @staticmethod
    def mono(p, exp, coeff=1):
        return PerfL(p, {Fraction(exp): coeff % p})

    def is_zero(self):
        return len(self.c) == 0

    def val(self):
        if not self.c:
            return None
        return min(self.c.keys())

    def __add__(self, other):
        res = dict(self.c)
        for e, v in other.c.items():
            nv = (res.get(e, 0) + v) % self.p
            if nv:
                res[e] = nv
            elif e in res:
                del res[e]
        return PerfL(self.p, res)

    def __sub__(self, other):
        res = dict(self.c)
        for e, v in other.c.items():
            nv = (res.get(e, 0) - v) % self.p
            if nv:
                res[e] = nv
            elif e in res:
                del res[e]
        return PerfL(self.p, res)

    def __mul__(self, other):
        res = {}
        p = self.p
        for e1, v1 in self.c.items():
            for e2, v2 in other.c.items():
                e = e1 + e2
                res[e] = (res.get(e, 0) + v1 * v2) % p
        return PerfL(p, res)

    def pow_p(self):
        return PerfL(self.p, {e * self.p: v for e, v in self.c.items()})

    def wp(self):
        return self.pow_p() - self

    def trunc(self, max_exp):
        return PerfL(self.p, {e: v for e, v in self.c.items() if e < max_exp})

    def inv(self, prec_above_neg_val=Fraction(2, 1)):
        """Invert self up to valuation -v(self) + prec_above_neg_val."""
        assert not self.is_zero()
        v0 = self.val()
        c0 = self.c[v0]
        c0_inv = pow(c0, self.p - 2, self.p)
        # self = c0 * t^{v0} * (1 + u), v(u) > 0
        # 1/self = c0_inv * t^{-v0} * (1 - u + u^2 - ...)
        u = PerfL(self.p, {e - v0: (v * c0_inv) % self.p for e, v in self.c.items() if e > v0})
        if u.is_zero():
            return PerfL.mono(self.p, -v0, c0_inv)
        # Iterate Newton/geometric series up to prec_above_neg_val
        # 1/(1+u) = 1 - u + u^2 - ...
        acc = PerfL.mono(self.p, 0, 1)
        term = PerfL.mono(self.p, 0, 1)
        neg_u = PerfL.zero(self.p) - u
        while not term.is_zero() and term.val() < prec_above_neg_val:
            term = (term * neg_u).trunc(prec_above_neg_val)
            acc = acc + term
        scale = PerfL.mono(self.p, -v0, c0_inv)
        return (scale * acc).trunc(-v0 + prec_above_neg_val)

    def wp_class(self):
        """
        Canonical representative in L / wp(L) for an element of F_p((t))^perf.
        Since L is perfect:
          - Every positive-valuation term is in wp(L).
          - Every negative-valuation term c * t^{-r} (r > 0) reduces via
            c * t^{-r} == c * t^{-r/p^k} (mod wp(L)) until we normalize r to
            its unique canonical ray representative in (0, 1]? Wait: in F_p((t))^perf,
            r can be multiplied or divided by p arbitrarily!
            So the canonical ray representative of r = m / p^k (with p \nmid m) is m!
            Wait: c * t^{-m/p^k} == c^{p^k} * t^{-m} = c * t^{-m} (since c in F_p)!
          - Constant term c_0 mod wp(F_p) = F_p (for p=2, c_0 in F_2; in general c_0 in F_p,
            Wait: in F_p, wp(F_p) = {0}!! So c_0 itself is invariant mod wp(L)!).
        Let's verify: (c t^{-r/p})^p - c t^{-r/p} = c t^{-r} - c t^{-r/p}, so
        c t^{-r} === c t^{-r/p} (mod wp(L)) for ALL c in F_p, r > 0!
        Thus every r = m / p^k (m > 0, p \nmid m) maps to the unique integer m > 0!
        """
        p = self.p
        ray_sums = {}
        c0 = 0
        for e, v in self.c.items():
            if e > 0:
                continue
            if e == 0:
                c0 = (c0 + v) % p
            else:
                # e = -num / den < 0
                num = -e.numerator
                den = e.denominator
                # strip factors of p from num and den
                while num % p == 0:
                    num //= p
                while den % p == 0:
                    den //= p
                assert den == 1, f"Non-p-power denominator in PerfL: {e}"
                ray_sums[num] = (ray_sums.get(num, 0) + v) % p
        items = []
        if c0:
            items.append((0, c0))
        for m in sorted(ray_sums.keys()):
            if ray_sums[m]:
                items.append((m, ray_sums[m]))
        return tuple(items)


def is_affine_subset(pts, p):
    """Check if a set of tuples of wp_classes is an affine F_p-subspace."""
    if not pts:
        return True
    pts_list = list(pts)
    n = len(pts_list)
    # Size must be a power of p
    k = 1
    while k < n:
        k *= p
    if k != n:
        return False
    # Check closure under (1 - c) a + c b? For p=2: a + b + c in S.
    # For general p: S - a0 is a subspace (closed under + and scalar mult).
    def add_cls(u, v, sign=1):
        d = dict(u)
        for m, c in v:
            nc = (d.get(m, 0) + sign * c) % p
            if nc:
                d[m] = nc
            elif m in d:
                del d[m]
        return tuple(sorted(d.items()))

    def add_vec(A, B, sign=1):
        return tuple(add_cls(a, b, sign) for a, b in zip(A, B))

    a0 = pts_list[0]
    shifted = {add_vec(x, a0, -1) for x in pts_list}
    for x in shifted:
        for y in shifted:
            if add_vec(x, y, 1) not in shifted:
                return False
    return True


def probe_A_bivar_rational():
    print("=== PROBE A: 2-Variable Rational W_1 with Non-Isolated Pole Curves (p=2) ===")
    p = 2
    # Grid of elements in F_2((t))^perf with exponents in {-1, -1/2, 0, 1/2}
    exps = [Fraction(-1, 1), Fraction(-1, 2), Fraction(0, 1), Fraction(1, 2)]
    elems = []
    for mask in range(1 << len(exps)):
        c = {exps[i]: 1 for i in range(len(exps)) if (mask >> i) & 1}
        elems.append(PerfL(p, c))

    # 1. (X, X / (Y^2 - Y - X)) on grid where Y^2 - Y - X != 0
    im1 = set()
    fibers1 = {}
    for x in elems:
        xc = x.wp_class()
        for y in elems:
            denom = y.wp() - x
            if denom.is_zero():
                continue
            # prec_above_neg_val = 1 - x.val() if x != 0 else 1
            prec = Fraction(1, 1) - (x.val() if not x.is_zero() else Fraction(0, 1)) + Fraction(1, 2)
            if prec < Fraction(1, 1):
                prec = Fraction(1, 1)
            q = (x * denom.inv(prec)).trunc(Fraction(1, 2))
            qc = q.wp_class()
            im1.add((xc, qc))
            fibers1.setdefault(xc, set()).add(qc)
    fiber_sizes1 = sorted({len(s) for s in fibers1.values()})
    print(f"1. (X, X / (Y^2 - Y - X)) on 4-exp grid (16x16):")
    print(f"   |im| = {len(im1)}, affine = {is_affine_subset(im1, p)}, |X-proj| = {len(fibers1)}, fiber sizes = {fiber_sizes1}")
    for xc, s in sorted(fibers1.items()):
        print(f"     X_cls={xc}: |fiber|={len(s)}")

    # 2. (1/X, 1/Y, 1/(X - Y)) on grid where X, Y, X-Y != 0
    im2 = set()
    for x in elems:
        if x.is_zero():
            continue
        ix = x.inv(Fraction(2, 1)).wp_class()
        for y in elems:
            if y.is_zero():
                continue
            d = x - y
            if d.is_zero():
                continue
            iy = y.inv(Fraction(2, 1)).wp_class()
            id_ = d.inv(Fraction(2, 1)).wp_class()
            im2.add((ix, iy, id_))
    print(f"2. (1/X, 1/Y, 1/(X-Y)) on 4-exp grid:")
    print(f"   |im| = {len(im2)}, affine = {is_affine_subset(im2, p)}")

    # 3. (X / (X - Y), Y / (X - Y)): note X/(X-Y) - Y/(X-Y) = 1!
    # So the image lies in the affine hyperplane u - v = [1]!
    im3 = set()
    for x in elems:
        for y in elems:
            d = x - y
            if d.is_zero():
                continue
            prec = Fraction(2, 1)
            inv_d = d.inv(prec)
            u = (x * inv_d).wp_class()
            v = (y * inv_d).wp_class()
            im3.add((u, v))
    print(f"3. (X/(X-Y), Y/(X-Y)) on 4-exp grid:")
    print(f"   |im| = {len(im3)}, affine = {is_affine_subset(im3, p)}")


def probe_B_rational_formula_IP_test():
    r"""
    Test whether a 2-variable rational formula WITHOUT an existential curve quantifier
    can have IP over perfect L!
    Consider:
      phi(a; b) := exists x in L, (a / (x - b) in wp(L))?
      Wait: as x -> b, x - b hits ALL of L^x, so a/(x-b) hits ALL of L^x, hence always True!
    What about TWO W_1 atoms with ONE existential variable x, purely rational (no curve!):
      phi(a1, a2; b) := exists x in L,  a1 / (x - b) in wp(L)  AND  a2 * x in wp(L)  ??
    Let u = x - b, so x = u + b. Then:
      a1 / u in wp(L)  AND  a2 * u + a2 * b in wp(L).
    Wait: for FIXED a1, a2 != 0, does this depend on b?
    Let w = a1 / u, so u = a1 / w. Then:
      w in wp(L)  AND  (a1 * a2) / w + a2 * b in wp(L)!!
    WHOA!! HOLD EVERYTHING!!
    Look at that:
      phi_rat(c; d) := exists w in wp(L) \ {0},  c / w + d in wp(L) !
    Wait: if w = wp(z) != 0, can c / wp(z) hit ALL of L/wp(L), or does it MISS some cosets?
    Let's test! If w = wp(z) with v(z) = -r < 0, then wp(z) = z^p - z = z^p (1 - z^{1-p}).
    Wait: if z is in m_L (v(z) > 0), then wp(z) = z^p - z hits EVERY element of m_L!
    So for ANY c != 0 and ANY d in L, can we just pick w in m_L \ {0} (which is ALWAYS in wp(L)!)
    so that c / w = -d (mod wp(L))?
    Wait: if d = 0, pick w = t^N with N huge? No, c / w has huge negative valuation, not necessarily in wp(L).
    Pick w = c / (wp(z0) - d) where v(wp(z0) - d) < v(c) so v(w) > 0!
    Since v(w) > 0, w is AUTOMATICALLY in m_L subset wp(L)!!
    OH! What a 1-line kill! Let's verify that algebraically AND check if bounding x to m_L changes it!
    """
    print("\n=== PROBE B: 1-Var Pure-Rational 2-Atom Formula IP Test ===")
    print("Unbounded x in L: phi(c; d) := exists w in wp(L)\\{0}, c/w + d in wp(L)")
    print("  1-line universal truth proof: for any c != 0, d in L, choose z0 with v(wp(z0) - d) < v(c);")
    print("  then w := c / (wp(z0) - d) has v(w) > 0, so w in m_L subset wp(L), and c/w + d = wp(z0) in wp(L)!")

    # What if we bound x to O_L (or m_L) with a rational function?
    # phi_bd(a; b) := exists x in m_L,  1/(x - a) in wp(L)  AND  b * x in wp(L)?
    # Wait: if a in m_L, x - a hits all of m_L \ {0}, so 1/(x - a) hits all of L \ O_L.
    # If x = a + u with u in m_L \ {0}, then 1/u in wp(L) and b*u + b*a in wp(L).
    # If v(b) > 0, b*u in m_L subset wp(L), so it's just b*a in wp(L) — which IS bilinear IP!
    # Wait: b * a in wp(L) is ALREADY bilinear IP in (a, b) with NO quantifier at all!
    # We want a formula where (a, b) are SEPARATED (no a*b term!), i.e.
    #   exists x in L, R_1(x, a) in wp(L) AND R_2(x, b) in wp(L)
    # where a only appears in R_1 and b only appears in R_2!
    # Wait: if R_1(x, a) = x - a and R_2(x, b) = b / x, then x = a + wp(z),
    # so b / (a + wp(z)) in wp(L)!
    # Let's test psi(a; b) := exists z in L, b / (a + wp(z)) in wp(L)!!
    # Wait: if a in wp(L), then a + wp(z) = wp(z') can be ANY element of m_L \ {0}, so b/(a+wp(z))
    # hits ALL of L/wp(L) -> always True!
    # What if a NOT in wp(L), e.g., a = t^{-r} (reduced, r > 0)?
    # Then for EVERY z in L, a + wp(z) != 0, AND what are the possible valuations of a + wp(z)?
    # Since L is perfect, t^{-r} = wp(t^{-r/p}) + t^{-r/p} = ... = wp(...) + t^{-r/p^k} for ANY k!
    # So a + wp(z) can have valuation -r/p^k arbitrarily close to 0 from below!
    # Even better: we can ALSO add any m_L element! Wait: if v(a + wp(z)) = -r/p^k,
    # then v(b / (a + wp(z))) = v(b) + r/p^k!
    # If v(b) > 0, then for large k, v(b) + r/p^k > 0 -> b/(a+wp(z)) in m_L subset wp(L) -> ALWAYS TRUE!
    # If v(b) < 0, we can pick v(wp(z)) < v(b) -> v(b/(a+wp(z))) = v(b) - v(wp(z)) > 0 -> ALWAYS TRUE!
    # WHOA!! psi(a; b) is ALWAYS TRUE for ALL a, b in L!
    print("Separated rational psi(a; b) := exists z in L, b / (a + wp(z)) in wp(L):")
    print("  1-line universal truth proof: pick z with v(wp(z)) < min(v(a), v(b));")
    print("  then v(b / (a + wp(z))) = v(b) - v(wp(z)) > 0, so it lies in m_L subset wp(L)!")


def probe_C_rational_with_pole_cancellation():
    r"""
    What about a SINGLE 2-variable rational function on a bounded domain like O_L^2 \ {poles}
    or (m_L)^2 \ {poles}?
    Test (X, Y, 1/(X - Y)) on m_L^2? No, X, Y in m_L => [X]=[Y]=0.
    Test (t^{-1} X, t^{-1} Y, t^{-1} / (X - Y)) on (1 + m_L)^2 (unit sphere)!
    Wait: on (1 + m_L)^2, X = 1 + u, Y = 1 + v (u, v in m_L).
    Then t^{-1} X = t^{-1} + t^{-1} u, t^{-1} Y = t^{-1} + t^{-1} v,
    and t^{-1} / (X - Y) = t^{-1} / (u - v).
    As u, v vary over m_L, does (t^{-1} u, t^{-1} v, t^{-1}/(u - v)) mod wp(L)
    stay a finite union of cosets, or does it break?
    Let's test on a grid in m_L!
    """
    print("\n=== PROBE C: (t^{-1} u, t^{-1} v, t^{-1}/(u - v)) on m_L^2 (p=2) ===")
    p = 2
    # u, v in m_L with exponents {1/4, 1/2, 3/4, 1}
    exps = [Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1, 1)]
    elems = []
    for mask in range(1 << len(exps)):
        c = {exps[i]: 1 for i in range(len(exps)) if (mask >> i) & 1}
        elems.append(PerfL(p, c))
    t_inv = PerfL.mono(p, -1, 1)
    im = set()
    fibers = {}
    for u in elems:
        uc = (t_inv * u).wp_class()
        for v in elems:
            d = u - v
            if d.is_zero():
                continue
            vc = (t_inv * v).wp_class()
            wc = (t_inv * d.inv(Fraction(2, 1))).wp_class()
            im.add((uc, vc, wc))
            fibers.setdefault((uc, vc), set()).add(wc)
    fiber_sizes = sorted({len(s) for s in fibers.values()})
    print(f"  |im| = {len(im)}, |base (uc,vc)| = {len(fibers)}, fiber sizes = {fiber_sizes}")
    print(f"  affine = {is_affine_subset(im, p)}")
    # Check diagonal (uc == vc) vs off-diagonal (uc != vc)
    diag_sizes = sorted({len(s) for (u, v), s in fibers.items() if u == v})
    off_sizes = sorted({len(s) for (u, v), s in fibers.items() if u != v})
    print(f"  diag (uc==vc) fiber sizes = {diag_sizes}, off-diag fiber sizes = {off_sizes}")


if __name__ == "__main__":
    probe_A_bivar_rational()
    probe_B_rational_formula_IP_test()
    probe_C_rational_with_pole_cancellation()
