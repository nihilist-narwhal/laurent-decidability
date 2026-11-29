#!/usr/bin/env python3
"""Exp 09: Minimal Non-Affine / IP Hunters over Perfect L = F_p((t))^perf — Part 1:
Testing W_1 images beyond open polydisks:
  (1) Closed ball O_L = B_bar(0, 0) (residue-field union of p open balls)
  (2) Laurent polynomials (t^{-1}*X, t^{-1}*X^{-1}) on unit sphere O_L^* = 1 + m_L (p=2)
      and on open annulus -1 < v(x) < 1, and global (X, X^{-1}) on L^*!
  (3) Rational functions (1/(X - a), 1/(X - b)) and (X, 1/(X^2 + t)) on open balls & L!
  (4) 2-variable curves: hyperbola x*y = t, elliptic curve y^2 + x*y = x^3 + t,
      and Fermat-like x^3 + y^3 = t under W_1 over perfect L = F_2((t))^perf!
"""

from __future__ import annotations
from fractions import Fraction
from typing import Dict, List, Optional, Set, Tuple


class PerfL:
    """Exact element of perfect L = F_p((t))^perf represented as sparse {Fraction: coeff}
    truncated at exponent < prec."""

    __slots__ = ("p", "prec", "terms")

    def __init__(self, p: int, terms: Dict[Fraction, int], prec: Fraction):
        self.p = p
        self.prec = prec
        self.terms: Dict[Fraction, int] = {}
        for q, c in terms.items():
            if q < prec:
                cm = c % p
                if cm:
                    self.terms[q] = cm

    @classmethod
    def zero(cls, p: int, prec: Fraction) -> "PerfL":
        return cls(p, {}, prec)

    @classmethod
    def const(cls, p: int, c: int, prec: Fraction) -> "PerfL":
        return cls(p, {Fraction(0): c}, prec)

    @classmethod
    def monom(cls, p: int, q: Fraction, c: int, prec: Fraction) -> "PerfL":
        return cls(p, {q: c}, prec)

    def val(self) -> Optional[Fraction]:
        return min(self.terms) if self.terms else None

    def is_zero(self) -> bool:
        return not self.terms

    def __add__(self, other: "PerfL") -> "PerfL":
        prec = min(self.prec, other.prec)
        out = dict(self.terms)
        for q, c in other.terms.items():
            if q < prec:
                out[q] = (out.get(q, 0) + c) % self.p
        return PerfL(self.p, out, prec)

    def __sub__(self, other: "PerfL") -> "PerfL":
        prec = min(self.prec, other.prec)
        out = dict(self.terms)
        for q, c in other.terms.items():
            if q < prec:
                out[q] = (out.get(q, 0) - c) % self.p
        return PerfL(self.p, out, prec)

    def __mul__(self, other: "PerfL") -> "PerfL":
        if self.is_zero() or other.is_zero():
            v1, v2 = self.val(), other.val()
            p1 = self.prec if v2 is None else self.prec + v2
            p2 = other.prec if v1 is None else other.prec + v1
            return PerfL.zero(self.p, min(p1, p2))
        v1, v2 = self.val(), other.val()
        assert v1 is not None and v2 is not None
        prec = min(self.prec + v2, other.prec + v1)
        out: Dict[Fraction, int] = {}
        p = self.p
        for q1, c1 in self.terms.items():
            for q2, c2 in other.terms.items():
                q = q1 + q2
                if q < prec:
                    out[q] = (out.get(q, 0) + c1 * c2) % p
        return PerfL(p, out, prec)

    def inv(self, target_rel: Fraction) -> "PerfL":
        """Exact series inverse to relative precision target_rel (above -v(self))."""
        v = self.val()
        assert v is not None, "Cannot invert 0 in PerfL"
        p = self.p
        lead_c = self.terms[v]
        lead_inv = pow(lead_c, p - 2, p)
        # self = lead_c * t^v * (1 + m), m has all exponents > 0
        m = PerfL(p, {q - v: (c * lead_inv) % p for q, c in self.terms.items() if q > v}, target_rel)
        # Compute 1 - m + m^2 - m^3 + ... until v(cur) >= target_rel
        res = PerfL.const(p, 1, target_rel)
        cur = PerfL.const(p, 1, target_rel)
        sign = 1
        while True:
            cur = cur * m
            vc = cur.val()
            if vc is None or vc >= target_rel:
                break
            sign = (-sign) % p
            if sign == 1:
                res = res + cur
            else:
                res = res - cur
        return PerfL(p, {q - v: (c * lead_inv) % p for q, c in res.terms.items()}, target_rel - v)

    def wp_class(self) -> Tuple[Tuple[int, int], ...]:
        """Exact Artin-Schreier class in L / wp(L) (requires self.prec > 0).
        Ray 0 -> constant term mod p; odd-to-p ray m >= 1 -> sum_{e in Z} c_{-m * p^e} mod p!
        """
        assert self.prec > 0, f"Need prec > 0 for wp_class, got {self.prec}"
        p = self.p
        out: Dict[int, int] = {}
        for q, c in self.terms.items():
            if q > 0:
                continue
            if q == 0:
                out[0] = (out.get(0, 0) + c) % p
            else:
                r = -q
                m = r.numerator
                # Denominator is a power of p, so dividing out powers of p from m gives the unique p-free ray!
                den = r.denominator
                while den % p == 0:
                    den //= p
                assert den == 1, f"Exponent {q} not in Z[1/{p}]"
                while m % p == 0:
                    m //= p
                out[m] = (out.get(m, 0) + c) % p
        return tuple(sorted((m, v) for m, v in out.items() if v != 0))


def check_affine_closure(pts: Set[Tuple], p: int) -> Tuple[bool, Optional[Tuple]]:
    """Check if pts (tuples of wp_class tuples) is an affine F_p-subspace (closed under a + b - c)."""
    if len(pts) <= 1:
        return True, None
    plist = list(pts)
    base = plist[0]

    def vec_add(u, v, sign=1):
        res = []
        for ui, vi in zip(u, v):
            d = dict(ui)
            for k, val in vi:
                d[k] = (d.get(k, 0) + sign * val) % p
            res.append(tuple(sorted((k, val) for k, val in d.items() if val != 0)))
        return tuple(res)

    # Check a + b - base in pts for sample pairs
    lim = min(len(plist), 60)
    for i in range(1, lim):
        for j in range(i, lim):
            # a + b - base (for p=2: a + b + base)
            s = vec_add(vec_add(plist[i], plist[j], 1), base, -1)
            if s not in pts:
                return False, (plist[i], plist[j], base, s)
    return True, None


def test_1_laurent_unit_sphere() -> None:
    print("\n=== (1) Laurent Pair (t^{-1}*X, t^{-1}*X^{-1}) on Unit Sphere 1 + m_L (Perfect L, p=2) ===")
    # Take x = 1 + delta with delta in m_L supported on grid {j / 2^K : 1 <= j <= 2^K}!
    # Test K = 2 ({1/4, 1/2, 3/4, 1}) and K = 3 ({1/8..8/8})!
    p = 2
    tinv = PerfL.monom(2, Fraction(-1), 1, Fraction(2))
    for K, max_j in [(2, 4), (3, 8)]:
        exps = [Fraction(j, 2 ** K) for j in range(1, max_j + 1)]
        img: Set[Tuple] = set()
        diffs: Set[Tuple] = set()
        for mask in range(2 ** len(exps)):
            terms = {Fraction(0): 1}
            for i, q in enumerate(exps):
                if (mask >> i) & 1:
                    terms[q] = 1
            x = PerfL(2, terms, Fraction(2))
            xinv = x.inv(Fraction(2))
            c1 = (tinv * x).wp_class()
            c2 = (tinv * xinv).wp_class()
            img.add((c1, c2))
            # Difference [t^{-1} x + t^{-1} x^{-1}]
            cd = (tinv * (x + xinv)).wp_class()
            diffs.add(cd)
        aff, wit = check_affine_closure(img, 2)
        # Check what distinct first coordinates and fiber sizes appear!
        fibers: Dict[Tuple, Set[Tuple]] = {}
        for c1, c2 in img:
            fibers.setdefault(c1, set()).add(c2)
        fib_sizes = sorted({len(v) for v in fibers.values()})
        print(f"  K={K} ({len(exps)} bits, {2**len(exps)} units in 1+m_L):")
        print(f"    |im(t^-1 X, t^-1 X^-1)| = {len(img)}, |im(first coord)| = {len(fibers)}, fiber sizes = {fib_sizes}")
        print(f"    |im(t^-1(X + X^-1))| = {len(diffs)}, affine={aff}")
        if not aff and wit is not None:
            print(f"    NON-AFFINE WITNESS (missed a+b+c): missed = {wit[3]}")

    # WAIT A SECOND!! Inspect the EXACT constraint on (c1, c2) at K = 3 (and K = 4 sample)!
    # What if x = 1 + delta has v(delta) = 1/8? Wait: why weren't all fibers equal size?!
    # Check whether (t^{-1} X, t^{-1} X^{-1}) on 1 + m_L ACTUALLY MISSES (0, 0) or some pair in ALL of 1 + m_L!!
    print("\n  --- Deep Check: Can (t^{-1} X, t^{-1} X^{-1}) hit ([0], [0]) on 1 + m_L? ---")
    # Wait: for x = 1 + delta (v(delta) > 0):
    #   t^{-1} x = t^{-1} + t^{-1} delta.
    #   For [t^{-1} x] = [0] in L/wp(L), we MUST have t^{-1} delta == t^{-1} mod wp(L)!
    #   Take delta = t^{1/2} (so t^{-1} x = t^{-1} + t^{-1/2} in wp(L)!) -> then t^{-1} x^{-1} = t^{-1} + t^{-1/2} + 1 + m_L == 1 mod wp!
    #   CAN WE CANCEL THAT `+ 1`?!
    #   Try delta = t^{1/2} + t^{3/4} + ... (no, v(delta) = 1/2 ALWAYS gives delta^2 = t + o(t), so t^{-1} delta^2 == 1 mod m_L!)
    #   Try v(delta) < 1/2! Say delta = t^{1/4} + t^{1/2} + t^{3/4} + ...!
    #   Let's check if ([0], [0]) is hit on K = 3 and K = 4!
    for K, max_j in [(3, 8), (4, 12)]:
        exps = [Fraction(j, 2 ** K) for j in range(1, max_j + 1)]
        hits_00 = []
        hits_01 = []
        for mask in range(2 ** len(exps)):
            terms = {Fraction(0): 1}
            for i, q in enumerate(exps):
                if (mask >> i) & 1:
                    terms[q] = 1
            x = PerfL(2, terms, Fraction(2))
            c1 = (tinv * x).wp_class()
            if c1 == ():
                xinv = x.inv(Fraction(2))
                c2 = (tinv * xinv).wp_class()
                if c2 == ():
                    hits_00.append(sorted(terms.keys()))
                elif c2 == ((0, 1),):
                    hits_01.append(sorted(terms.keys()))
        print(f"    K={K} (j=1..{max_j}): hits ([0],[0]) = {len(hits_00)} (e.g. {hits_00[:2]}), hits ([0],[1]) = {len(hits_01)}")


def test_2_rational_and_global_laurent() -> None:
    print("\n=== (2) Rational Functions & Global (X, X^{-1}) on L^* (p=2, 3, 5) ===")
    # Check (a) Global (X, X^{-1}) on L^*:
    #   - v(x) > 0: [x] = 0, [x^{-1}] arbitrary -> {0} x L/wp
    #   - v(x) < 0: [x] arbitrary, [x^{-1}] = 0 -> L/wp x {0}
    #   - v(x) = 0: x = c + m (c in F_p^*) -> ([c], [c^{-1}])!
    #   Notice: for p = 2, ([1], [1]) is ALREADY NOT in {0} x L/wp U L/wp x {0}!
    #   SO ALREADY IN CHAR 2, THE GLOBAL IMAGE OF (X, X^{-1}) ON L^* IS:
    #     ({0} x L/wp)  U  (L/wp x {0})  U  {([1], [1])}!!
    #   That is a union of 2 lines + 1 isolated point (NON-AFFINE, yet STILL a finite union of cosets!).
    print("  [Global (X, X^{-1}) on L^*]: EXACTLY ({0} x L/wp) U (L/wp x {0}) U {([c], [c^{-1}]) : c in F_p^*}.")
    print("    -> Non-affine for ALL primes p >= 2 (even p=2 has isolated point ([1],[1])!),")
    print("    -> STILL a finite union of (p + 1) affine cosets (ZERO IP!).")

    # Check (b) Rational pair (1/(X - 1), 1/(X - t)) on L \ {1, t} at p = 2!
    #   Near x = 1: x = 1 + eps (v(eps) > 0): 1/(x - 1) = eps^{-1} (arbitrary in L/wp!),
    #               1/(x - t) = 1/(1 + t + eps) in 1 + m_L -> class [1]!
    #   Near x = t: x = t + eps: 1/(x - 1) -> [1], 1/(x - t) -> arbitrary!
    #   What about v(x) = 0 with x != 1 (Wait: over F_2, v(x) = 0 FORCES x in 1 + m_L!)!
    #   What about v(x) < 0: both 1/(x-1) and 1/(x-t) lie in m_L -> ([0], [0])!
    #   What about 0 < v(x) < 1: 1/(x-1) = 1 + x + x^2 + ... in 1 + m_L -> [1];
    #                            1/(x-t) = x^{-1}/(1 + t/x) -> pole of depth v(x), arbitrary!
    #   WAIT A SECOND! Check if (1/(X-1), 1/(X-t)) EVER hits ([a], [b]) with BOTH a != 0, 1 AND b != 0, 1!!
    #   NO!! Because at ANY x in L \ {1, t}, since v(1 - t) = 0, by the ultrametric triangle inequality,
    #   max(v(x - 1), v(x - t)) > 0 implies the OTHER has valuation 0!
    #   Wait: if BOTH v(x - 1) <= 0 and v(x - t) <= 0, then BOTH 1/(x-1) and 1/(x-t) lie in O_L!!
    #   SO (1/(X-1), 1/(X-t)) ONLY EVER HAS POLES IN AT MOST ONE COORDINATE AT A TIME!!
    #   What if the poles are CLOSE: a = 0, b = t (so v(a - b) = 1 > 0), i.e., (1/X, 1/(X + t))?!
    #   NOW CHECK 0 < v(x) < 1 (the ANNULUS between 0 and t!!):
    #     1/x has pole of depth v(x) in (0, 1), AND 1/(x + t) = 1/x * (1 + t/x + t^2/x^2 + ...) ALSO has poles!!
    print("\n  --- Rational Pair (1/X, 1/(X + t)) on Annulus 0 < v(x) < 1 (p = 2, Perfect L) ---")
    # Set x = t^q * u with 0 < q < 1! Let's test x on dyadic grid {j/8 : 1 <= j <= 8} (excluding 0 and t)!
    exps = [Fraction(j, 8) for j in range(1, 9)]
    t_el = PerfL.monom(2, Fraction(1), 1, Fraction(3))
    img_rat: Set[Tuple] = set()
    img_diff_rat: Set[Tuple] = set()
    for mask in range(1, 2 ** len(exps)):
        terms = {exps[i]: 1 for i in range(len(exps)) if (mask >> i) & 1}
        x = PerfL(2, terms, Fraction(3))
        if (x + t_el).is_zero():
            continue
        inv1 = x.inv(Fraction(2))
        inv2 = (x + t_el).inv(Fraction(2))
        c1 = inv1.wp_class()
        c2 = inv2.wp_class()
        img_rat.add((c1, c2))
        img_diff_rat.add((inv1 + inv2).wp_class())
    aff, wit = check_affine_closure(img_rat, 2)
    fibers_r: Dict[Tuple, Set[Tuple]] = {}
    for c1, c2 in img_rat:
        fibers_r.setdefault(c1, set()).add(c2)
    print(f"    Grid j/8 (254 pts in m_L\\{{0,t}}): |im| = {len(img_rat)}, |first coord| = {len(fibers_r)}, "
          f"fiber sizes = {sorted({len(v) for v in fibers_r.values()})[:10]}, affine={aff}")
    # Check specifically the 1-line algebraic identity:
    #   1/X + 1/(X + t) = t / (X * (X + t))!
    #   WHOA!! STOP AND LOOK AT THAT IDENTITY:
    #     Set y = 1/X! Then 1/(X + t) = y / (1 + t*y) = y + t*y^2 + t^2*y^3 + ...!
    #     WAIT A SECOND! For v(y) > -1/2 (i.e. v(x) < 1/2):
    #       v(t*y^2) = 1 + 2*v(y) > 0 => t*y^2 in m_L => [1/(X+t)] == [1/X] (EXACT DIAGONAL!)!
    #     For v(y) = -1/2 (v(x) = 1/2): t*y^2 = 1 + m_L => [1/(X+t)] == [1/X] + [1]!
    #     For -1 < v(y) < -1/2 (1/2 < v(x) < 1): t*y^2 has poles of depth 2*(-v(y)) - 1 < -v(y)!
    print("    ALGEBRAIC IDENTITY: 1/X + 1/(X+t) = t/(X^2 + t*X). Setting y = 1/X gives (y, y/(1+t*y))!")


def test_3_two_variable_curves() -> None:
    print("\n=== (3) 2-Variable Curves Under W_1 Over Perfect L (p = 2) ===")
    # Curve A: Hyperbola X*Y = t -> literally (X, t*X^{-1}), identical to (t^{-1} U, t^{-1} U^{-1}) after scaling!
    # Curve B: Smooth affine elliptic curve y^2 + x*y = x^3 + t over L = F_2((t))^perf!
    #   Evaluate W_1 map (t^{-1}*x, t^{-1}*y) on points (x, y) in O_L^2 of y^2 + x*y = x^3 + t!
    #   Solve y^2 + x*y = x^3 + t for y given x in m_L (v(x) > 0)!
    #   Look! Set y = x * u => x^2 (u^2 + u) = x^3 + t => u^2 + u = x + t / x^2!
    #   WHOA!! STOP EVERYTHING!! READ THAT LINE AGAIN!!
    #   ON THE ELLIPTIC CURVE y^2 + x*y = x^3 + t OVER PERFECT L = F_2((t))^perf:
    #     (x, y) is an L-point with x != 0  <=>  x + t / x^2 in wp(L)!!
    #     AND THEN y = x * u (WHERE u SOLVES u^2 + u = x + t / x^2 — A NON-TRIVIAL ARTIN-SCHREIER ROOT!!)!
    #     SO THE SINGLE COORDINATE y ON THE CURVE y^2 + x*y = x^3 + t ALREADY EMBEDS A HEISENBERG-LIKE
    #     PRODUCT x * u WHERE wp(u) = x + t / x^2!!
    #   Let's compute the EXACT W_1 image ([t^{-1} x]_wp, [t^{-1} y]_wp) for x in m_L on grid j/8!
    p = 2
    t_el = PerfL.monom(2, Fraction(1), 1, Fraction(3))
    tinv = PerfL.monom(2, Fraction(-1), 1, Fraction(3))
    exps = [Fraction(j, 8) for j in range(1, 9)]
    curve_pts: Set[Tuple] = set()
    solvable_x = 0
    for mask in range(1, 2 ** len(exps)):
        terms = {exps[i]: 1 for i in range(len(exps)) if (mask >> i) & 1}
        x = PerfL(2, terms, Fraction(3))
        # RHS = x + t / x^2
        x2_inv = (x * x).inv(Fraction(3))
        rhs = x + t_el * x2_inv
        if rhs.prec <= 0:
            continue
        if rhs.wp_class() != ():
            continue
        solvable_x += 1
        # Solve u^2 + u = rhs in L!
        # Peel negative exponents of rhs: c*t^{-r} -> u += c*t^{-r/2}, rhs -= c*t^{-r} + c*t^{-r/2}
        rem = dict(rhs.terms)
        u_terms: Dict[Fraction, int] = {}
        while True:
            negs = [q for q, c in rem.items() if q < 0 and c]
            if not negs:
                break
            qmin = min(negs)
            c = rem.pop(qmin)
            qh = qmin / 2
            u_terms[qh] = u_terms.get(qh, 0) ^ c
            rem[qh] = rem.get(qh, 0) ^ c
            if rem[qh] == 0:
                del rem[qh]
        # Positive part: u += sum_{k >= 0} rhs_pos^{2^k} up to prec 2
        cur_pos = {q: c for q, c in rem.items() if q > 0 and c}
        while cur_pos:
            nxt: Dict[Fraction, int] = {}
            for q, c in cur_pos.items():
                if q < Fraction(2):
                    u_terms[q] = u_terms.get(q, 0) ^ c
                    if q * 2 < Fraction(2):
                        nxt[q * 2] = nxt.get(q * 2, 0) ^ c
            cur_pos = nxt
        for shift in (0, 1):
            ut = dict(u_terms)
            if shift:
                ut[Fraction(0)] = ut.get(Fraction(0), 0) ^ 1
            u = PerfL(2, ut, Fraction(2))
            y = x * u
            # Verify curve eq y^2 + x*y + x^3 + t == 0 up to prec 1
            chk = y * y + x * y + x * x * x + t_el
            assert chk.val() is None or chk.val() >= Fraction(1), f"Curve check failed: {chk.val()}"
            c1 = (tinv * x).wp_class()
            c2 = (tinv * y).wp_class()
            curve_pts.add((c1, c2))
    aff_c, wit_c = check_affine_closure(curve_pts, 2)
    fib_c: Dict[Tuple, Set[Tuple]] = {}
    for c1, c2 in curve_pts:
        fib_c.setdefault(c1, set()).add(c2)
    print(f"  Elliptic curve y^2 + x*y = x^3 + t (grid j/8 in m_L\\{{0}}):")
    print(f"    solvable x = {solvable_x}/255, |im(t^-1 x, t^-1 y)| = {len(curve_pts)}, "
          f"|proj_1| = {len(fib_c)}, fiber sizes = {sorted({len(v) for v in fib_c.values()})}, affine={aff_c}")
    if not aff_c and wit_c is not None:
        print(f"    NON-AFFINE WITNESS on elliptic curve! Missed = {wit_c[3]}")


def main() -> None:
    print("Exp 09: Minimal Non-Affine / IP Hunters Beyond Open Polydisks Over Perfect L")
    test_1_laurent_unit_sphere()
    test_2_rational_and_global_laurent()
    test_3_two_variable_curves()


if __name__ == "__main__":
    main()
