#!/usr/bin/env python3
"""Exact finite-field linear algebra, Laurent series F_p((t)), Artin-Schreier
reduction, and truncated chain ring R_1 / R_half utilities for Wave 7 Weird Ideas Lab.
"""

from __future__ import annotations
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Tuple


def inv_mod(a: int, p: int) -> int:
    a %= p
    if a == 0:
        raise ZeroDivisionError("0 has no inverse mod p")
    return pow(a, p - 2, p)


def rref_mod(rows: Sequence[Sequence[int]], ncols: int, p: int) -> Tuple[List[List[int]], List[int]]:
    """Return (rref_matrix, pivot_cols) over F_p."""
    mat = [[x % p for x in row] for row in rows]
    nrows = len(mat)
    pivots: List[int] = []
    r = 0
    for c in range(ncols):
        if r >= nrows:
            break
        piv = None
        for i in range(r, nrows):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv_v = inv_mod(mat[r][c], p)
        mat[r] = [(x * inv_v) % p for x in mat[r]]
        for i in range(nrows):
            if i != r and mat[i][c] != 0:
                f = mat[i][c]
                row_r = mat[r]
                row_i = mat[i]
                for j in range(c, ncols):
                    row_i[j] = (row_i[j] - f * row_r[j]) % p
        pivots.append(c)
        r += 1
    return mat[:len(pivots)], pivots


def rank_mod(rows: Sequence[Sequence[int]], ncols: int, p: int) -> int:
    _, pivs = rref_mod(rows, ncols, p)
    return len(pivs)


def nullspace_mod(rows: Sequence[Sequence[int]], ncols: int, p: int) -> List[List[int]]:
    """Return a basis for the right nullspace {v in F_p^ncols : M v = 0}."""
    rref, pivs = rref_mod(rows, ncols, p)
    piv_set = set(pivs)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis: List[List[int]] = []
    for fc in free_cols:
        vec = [0] * ncols
        vec[fc] = 1
        for r_idx, pc in enumerate(pivs):
            vec[pc] = (-rref[r_idx][fc]) % p
        basis.append(vec)
    return basis


def solve_linear_mod(rows: Sequence[Sequence[int]], rhs: Sequence[int], ncols: int, p: int) -> Optional[List[int]]:
    """Solve M x = rhs over F_p; return one solution or None."""
    aug = [list(rows[i]) + [rhs[i] % p] for i in range(len(rows))]
    rref, pivs = rref_mod(aug, ncols + 1, p)
    if pivs and pivs[-1] == ncols:
        return None
    sol = [0] * ncols
    for r_idx, pc in enumerate(pivs):
        sol[pc] = rref[r_idx][ncols]
    return sol


# ---------------- Exact truncated Laurent series over F_p ----------------

class Laurent:
    """Truncated Laurent series sum_{k >= v} c_k t^k mod t^prec over F_p."""

    __slots__ = ("p", "prec", "coeffs")

    def __init__(self, p: int, coeffs: Dict[int, int], prec: int):
        self.p = p
        self.prec = prec
        self.coeffs: Dict[int, int] = {}
        for k, v in coeffs.items():
            if k < prec:
                vm = v % p
                if vm:
                    self.coeffs[k] = vm

    @classmethod
    def zero(cls, p: int, prec: int) -> "Laurent":
        return cls(p, {}, prec)

    @classmethod
    def const(cls, p: int, c: int, prec: int) -> "Laurent":
        return cls(p, {0: c}, prec)

    @classmethod
    def monom(cls, p: int, exp: int, coeff: int, prec: int) -> "Laurent":
        return cls(p, {exp: coeff}, prec)

    def val(self) -> Optional[int]:
        if not self.coeffs:
            return None
        return min(self.coeffs)

    def is_zero(self) -> bool:
        return not self.coeffs

    def coeff(self, k: int) -> int:
        if k >= self.prec:
            raise ValueError(f"Requested coeff {k} >= prec {self.prec}")
        return self.coeffs.get(k, 0)

    def truncate(self, new_prec: int) -> "Laurent":
        return Laurent(self.p, self.coeffs, min(self.prec, new_prec))

    def __add__(self, other: "Laurent") -> "Laurent":
        assert self.p == other.p
        prec = min(self.prec, other.prec)
        out = dict(self.coeffs)
        for k, v in other.coeffs.items():
            if k < prec:
                out[k] = (out.get(k, 0) + v) % self.p
        return Laurent(self.p, out, prec)

    def __sub__(self, other: "Laurent") -> "Laurent":
        assert self.p == other.p
        prec = min(self.prec, other.prec)
        out = dict(self.coeffs)
        for k, v in other.coeffs.items():
            if k < prec:
                out[k] = (out.get(k, 0) - v) % self.p
        return Laurent(self.p, out, prec)

    def __neg__(self) -> "Laurent":
        return Laurent(self.p, {k: (-v) % self.p for k, v in self.coeffs.items()}, self.prec)

    def scale(self, c: int) -> "Laurent":
        c %= self.p
        if c == 0:
            return Laurent.zero(self.p, self.prec)
        return Laurent(self.p, {k: (v * c) % self.p for k, v in self.coeffs.items()}, self.prec)

    def shift(self, s: int) -> "Laurent":
        """Multiply by t^s."""
        return Laurent(self.p, {k + s: v for k, v in self.coeffs.items()}, self.prec + s)

    def __mul__(self, other: "Laurent") -> "Laurent":
        assert self.p == other.p
        if self.is_zero() or other.is_zero():
            v1 = self.val()
            v2 = other.val()
            p1 = self.prec if v2 is None else self.prec + v2
            p2 = other.prec if v1 is None else other.prec + v1
            return Laurent.zero(self.p, min(p1, p2))
        v1 = self.val()
        v2 = other.val()
        assert v1 is not None and v2 is not None
        prec = min(self.prec + v2, other.prec + v1)
        out: Dict[int, int] = {}
        p = self.p
        for k1, c1 in self.coeffs.items():
            for k2, c2 in other.coeffs.items():
                k = k1 + k2
                if k < prec:
                    out[k] = (out.get(k, 0) + c1 * c2) % p
        return Laurent(p, out, prec)

    def frob(self, k: int = 1) -> "Laurent":
        """Raise to p^k-th power."""
        q = self.p ** k
        return Laurent(self.p, {e * q: c for e, c in self.coeffs.items()}, self.prec * q)

    def pow_int(self, n: int) -> "Laurent":
        if n < 0:
            return self.inv().pow_int(-n)
        if n == 0:
            return Laurent.const(self.p, 1, self.prec)
        res = Laurent.const(self.p, 1, max(self.prec, 1) * (n + 1))
        base = self
        e = n
        while e > 0:
            if e & 1:
                res = res * base
            e >>= 1
            if e:
                base = base * base
        return res

    def inv(self) -> "Laurent":
        """Exact series inverse to relative precision (prec - v)."""
        v = self.val()
        if v is None:
            raise ZeroDivisionError("Cannot invert 0 Laurent series")
        rel = self.prec - v
        p = self.p
        lead_inv = inv_mod(self.coeffs[v], p)
        # Normalize f = c_v * t^v * (1 + g) with v(g) >= 1
        g = {k - v: (c * lead_inv) % p for k, c in self.coeffs.items() if k > v}
        # Compute (1 + g)^{-1} mod t^rel iteratively
        inv_u: Dict[int, int] = {0: 1}
        for n in range(1, rel):
            s = 0
            for j, gj in g.items():
                if j <= n and (n - j) in inv_u:
                    s = (s + gj * inv_u[n - j]) % p
            if s:
                inv_u[n] = (-s) % p
        out = {k - v: (c * lead_inv) % p for k, c in inv_u.items()}
        return Laurent(p, out, rel - v)

    def wp(self) -> "Laurent":
        """Artin-Schreier operator x^p - x."""
        xp = self.frob(1)
        return xp - self

    def cartier(self, j: int) -> "Laurent":
        """Return lambda_j(self) where self = sum_{j=0}^{p-1} lambda_j(self)^p t^j."""
        p = self.p
        assert 0 <= j < p
        out: Dict[int, int] = {}
        for k, c in self.coeffs.items():
            if (k - j) % p == 0:
                out[(k - j) // p] = c
        # Precision: k < prec and k = p*m + j => m < ceil((prec - j)/p)
        new_prec = (self.prec - j + p - 1) // p
        return Laurent(p, out, new_prec)

    def __repr__(self) -> str:
        if not self.coeffs:
            return f"0 + O(t^{self.prec})"
        terms = []
        for k in sorted(self.coeffs):
            c = self.coeffs[k]
            if k == 0:
                terms.append(f"{c}")
            elif c == 1:
                terms.append(f"t^{k}")
            else:
                terms.append(f"{c}*t^{k}")
        return " + ".join(terms) + f" + O(t^{self.prec})"


# ---------------- Artin-Schreier invariants in F_p((t)) ----------------

def as_pole_class(f: Laurent) -> Dict[int, int]:
    """Canonical pole representative of f mod (wp(K) + m_K).
    Requires f.prec >= 1 (to read constant term mod wp(F_p) = {0}) or f.prec >= 0 for poles only.
    Here we reduce ALL negative exponents -m by writing m = p^a * m0 (p nmid m0):
      c * t^{-p^a m0} == c * t^{-m0} mod wp(K).
    And we also keep exponent 0 (the constant term c_0 in F_p = F_p / wp(F_p))!
    Wait: in F_p, x^p - x = 0 for all x in F_p, so wp(O_K) = m_K!
    Hence f in wp(K) iff ALL reduced pole classes (-m0, p nmid m0) vanish AND c_0 = 0!
    """
    assert f.prec >= 1, f"Need prec >= 1 to check f in wp(K), got prec={f.prec}"
    p = f.p
    out: Dict[int, int] = {}
    for k, c in f.coeffs.items():
        if k > 0:
            continue
        if k == 0:
            out[0] = (out.get(0, 0) + c) % p
        else:
            m = -k
            while m % p == 0:
                m //= p
            out[-m] = (out.get(-m, 0) + c) % p
    return {k: v for k, v in out.items() if v != 0}


def is_in_wp(f: Laurent) -> bool:
    return len(as_pole_class(f)) == 0


def solve_wp(a: Laurent) -> Optional[Laurent]:
    """Solve z^p - z = a in F_p((t)) (returning canonical root with z_0 = 0).
    Requires a.prec >= 1. If a in wp(K), returns z with prec = a.prec.
    """
    if not is_in_wp(a):
        return None
    p = a.p
    prec = a.prec
    # Decompose a = a_neg + a_pos (with a_0 = 0 since a in wp(K))
    # Pole part: iteratively peel largest pole -m*p by z += c * t^{-m}, a -= (c t^{-m})^p - c t^{-m}
    rem = dict(a.coeffs)
    z: Dict[int, int] = {}
    while True:
        neg_keys = [k for k, v in rem.items() if k < 0 and v != 0]
        if not neg_keys:
            break
        kmin = min(neg_keys)
        c = rem.pop(kmin) % p
        assert (-kmin) % p == 0, f"Unexpected non-p-divisible pole {kmin} despite is_in_wp"
        m = kmin // p  # negative
        z[m] = (z.get(m, 0) + c) % p
        rem[m] = (rem.get(m, 0) + c) % p
        if rem[m] == 0:
            rem.pop(m, None)
    assert rem.get(0, 0) == 0
    # Positive part: z^p - z = a_pos => z = -a_pos + z^p = -sum_{j >= 0} a_pos^{p^j}
    cur = {k: (-v) % p for k, v in rem.items() if k > 0 and v != 0}
    while cur:
        nxt: Dict[int, int] = {}
        for k, v in cur.items():
            if k < prec:
                z[k] = (z.get(k, 0) + v) % p
                if k * p < prec:
                    nxt[k * p] = (nxt.get(k * p, 0) + v) % p
        cur = nxt
    return Laurent(p, z, prec)


# ---------------- Benchmark spoof families in F_p((t)) ----------------

def benchmarks(p: int, k: int, prec: int) -> Dict[str, Laurent]:
    """Return H_k and standard spoofs S1, S2, S3, S4 at scale d = p^k."""
    d = p ** k
    out: Dict[str, Laurent] = {}
    # H_k = t^{-p^k}
    out["H"] = Laurent.monom(p, -d, 1, prec)
    # S1: t^{-(p^k + 1)} (non-p-divisible pole depth nearby) and t^{-(p^k - 1)}
    out["S1_plus"] = Laurent.monom(p, -(d + 1), 1, prec)
    if d >= 2:
        out["S1_minus"] = Laurent.monom(p, -(d - 1), 1, prec)
    # S2: (t^{-1} + wp(t^{-1}))^{p^{k-1}} -> pole depth p^k, same AS class as H if p=2? Wait:
    # Wait: (t^{-1} + t^{-p} - t^{-1}) = t^{-p}! Better: (t^{-1} + wp(t^{-2}))^{p^{k-1}} = (t^{-2p} - t^{-2} + t^{-1})^{p^{k-1}}
    # Standard S2 from v4 report: (t^{-1} + wp(t^{-d0}))^{p^{k0}} with pole depth p^k.
    # For k >= 2: d0 = 1 gives t^{-p}, so use (t^{-1} + wp(t^{-1})) = t^{-p}; instead use d0 = 1 with c != 1 or d0 = 2 at p=2?
    # Take (t^{-1} + (t^{-p} - t^{-1})) = t^{-p}, so to avoid cancellation take c*wp(t^{-1}) with c=2 (odd p) or wp(t^{-2}) (all p)
    if k >= 2 and d >= 2 * p:
        # (t^{-1} + t^{-2p} - t^{-2})^{p^{k-2}} if p=2 (depth 4 * 2^{k-2} = 2^k!)
        if p == 2:
            # (t^{-4} + t^{-2} + t^{-1})^{2^{k-2}} IS S4^(2)! Wait: t^{-4} + t^{-2} = wp(t^{-2})!
            # So S4^(2) = (t^{-1} + wp(t^{-2}))^{2^{k-2}} is BOTH S2 AND proper S4 in char 2!
            base_s4 = Laurent(p, {-4: 1, -2: 1, -1: 1}, prec)
            out["S4_char2"] = base_s4.frob(k - 2).truncate(prec)
            # Also a non-AS-equivalent S2-like spoof with depth 2^k: (t^{-4} + t^{-3} + t^{-1})^{2^{k-2}}
            base_s2 = Laurent(p, {-4: 1, -3: 1, -1: 1}, prec)
            out["S2_mix"] = base_s2.frob(k - 2).truncate(prec)
        else:
            # Odd p: S4 = (t^{-p} + t^{-1})^{p^{k-1}} = t^{-p^k} + t^{-p^{k-1}}
            out["S4"] = Laurent(p, {-d: 1, -(d // p): 1}, prec)
            # S2: (t^{-1} + wp(t^{-1}))^... wait t^{-p} - t^{-1} + 2 t^{-1} = t^{-p} + t^{-1} = S4!
            # Use (t^{-p} + 2*t^{-1})^{p^{k-1}} (in wp iff 1+2=0 mod p -> for p=3 use t^{-p} + t^{-2} + ...;
            # better: (t^{-p} - t^{-1} + t^{-2})^{p^{k-1}} = t^{-p^k} - t^{-p^{k-1}} + t^{-2 p^{k-1}} has AS class t^{-2} != 0!)
            out["S2"] = Laurent(p, {-d: 1, -(d // p): p - 1, -2 * (d // p): 1}, prec)
    elif k == 1 and p >= 3:
        out["S4"] = Laurent(p, {-p: 1, -1: 1}, prec)
    # S3: (1 + t) * t^{-p^k} and (1 + t^p) * t^{-p^k}
    out["S3_t1"] = Laurent(p, {-d: 1, -d + 1: 1}, prec)
    if d >= p:
        out["S3_tp"] = Laurent(p, {-d: 1, -d + p: 1}, prec)
    return out


# ---------------- Truncated ring R_1 = F_p[t^{1/p^oo}]/(t) ----------------

def as_ray_decompose(q: Fraction, p: int) -> Tuple[int, int]:
    """For q in [0, 1) cap Z[1/p], write 1 - q = m / p^n with p nmid m (or m=0 if q=1).
    Return (m, n) where n >= 0. Note: for q = 0, 1 - 0 = 1 / p^0 => (1, 0)."""
    assert Fraction(0) <= q < Fraction(1)
    r = Fraction(1) - q
    num = r.numerator
    den = r.denominator
    n = 0
    while den > 1:
        assert den % p == 0, f"Exponent {q} not in Z[1/{p}]"
        den //= p
        n += 1
    while num % p == 0:
        num //= p
        n -= 1
    return num, n


class R1Elem:
    """Element of R_1 = F_p[t^{1/p^oo}]/(t), represented as sparse {Fraction: coeff}."""

    __slots__ = ("p", "terms")

    def __init__(self, p: int, terms: Dict[Fraction, int]):
        self.p = p
        self.terms: Dict[Fraction, int] = {}
        for q, c in terms.items():
            if q < Fraction(1):
                cm = c % p
                if cm:
                    self.terms[q] = cm

    @classmethod
    def zero(cls, p: int) -> "R1Elem":
        return cls(p, {})

    @classmethod
    def monom(cls, p: int, q: Fraction, c: int = 1) -> "R1Elem":
        return cls(p, {q: c})

    def val(self) -> Optional[Fraction]:
        return min(self.terms) if self.terms else None

    def __add__(self, other: "R1Elem") -> "R1Elem":
        out = dict(self.terms)
        for q, c in other.terms.items():
            out[q] = (out.get(q, 0) + c) % self.p
        return R1Elem(self.p, out)

    def __sub__(self, other: "R1Elem") -> "R1Elem":
        out = dict(self.terms)
        for q, c in other.terms.items():
            out[q] = (out.get(q, 0) - c) % self.p
        return R1Elem(self.p, out)

    def __mul__(self, other: "R1Elem") -> "R1Elem":
        out: Dict[Fraction, int] = {}
        p = self.p
        for q1, c1 in self.terms.items():
            for q2, c2 in other.terms.items():
                q = q1 + q2
                if q < Fraction(1):
                    out[q] = (out.get(q, 0) + c1 * c2) % p
        return R1Elem(p, out)

    def frob(self, k: int = 1) -> "R1Elem":
        scale = self.p ** k
        return R1Elem(self.p, {q * scale: c for q, c in self.terms.items()})

    def ray_invariant(self, split_rays: Optional[set] = None) -> Dict[int, int]:
        """Compute the critical beta = t^{1 - 1/p} Artin-Schreier ray invariants
        Psi_m(c) = sum_{n >= 0} c_{1 - m/p^n} mod p (ignoring m in split_rays, e.g. {m == 1 mod 6} for R_half).
        Element c lies in im(A_beta) iff all non-split Psi_m(c) == 0!
        """
        out: Dict[int, int] = {}
        p = self.p
        for q, c in self.terms.items():
            m, _ = as_ray_decompose(q, p)
            if split_rays is not None and m in split_rays:
                continue
            out[m] = (out.get(m, 0) + c) % p
        return {m: v for m, v in out.items() if v != 0}

    def in_H(self, split_rays: Optional[set] = None) -> bool:
        return len(self.ray_invariant(split_rays)) == 0


# ---------------- Exact polynomial root finder in F_p((t)) ----------------

def poly_eval_laurent(poly: Sequence[Laurent], x: Laurent) -> Laurent:
    """Evaluate sum_i poly[i] * x^i using Horner's rule."""
    p = x.p
    res = Laurent.zero(p, max(c.prec for c in poly) + 100)
    for c in reversed(poly):
        res = res * x + c
    return res


def poly_deriv_laurent(poly: Sequence[Laurent]) -> List[Laurent]:
    if len(poly) <= 1:
        return []
    p = poly[0].p
    return [poly[i].scale(i % p) for i in range(1, len(poly))]


def poly_shift_laurent(poly: Sequence[Laurent], a: Laurent) -> List[Laurent]:
    """Compute Q(Y) = P(a + Y) via Taylor/Pascal expansion."""
    d = len(poly) - 1
    p = poly[0].p
    # Compute binomial coeffs mod p
    binom = [[0] * (d + 1) for _ in range(d + 1)]
    for i in range(d + 1):
        binom[i][0] = 1
        for j in range(1, i + 1):
            binom[i][j] = (binom[i - 1][j - 1] + binom[i - 1][j]) % p
    # Precompute powers of a
    a_pows: List[Laurent] = [Laurent.const(p, 1, max(a.prec, 1) + 200)]
    for k in range(1, d + 1):
        a_pows.append(a_pows[-1] * a)
    out: List[Laurent] = []
    for j in range(d + 1):
        acc: Optional[Laurent] = None
        for i in range(j, d + 1):
            c = binom[i][j]
            if c == 0 or poly[i].is_zero():
                continue
            term = poly[i].scale(c) * a_pows[i - j]
            acc = term if acc is None else acc + term
        out.append(acc if acc is not None else Laurent.zero(p, poly[0].prec))
    return out


def newton_lift_root(poly: Sequence[Laurent], x0: Laurent, target_prec: int) -> Laurent:
    """Lift a simple root x0 (satisfying v(P(x0)) > 2*v(P'(x0))) to target_prec."""
    dp = poly_deriv_laurent(poly)
    d = len(poly) - 1
    vx0 = x0.val()
    # Need extra precision on x if v(x) < 0 because x^d loses (d-1)*(-v(x)) precision
    pad = (d + 1) * max(0, -(vx0 if vx0 is not None else 0)) + 20
    work_prec = max(target_prec + pad, x0.prec)
    x = Laurent(x0.p, x0.coeffs, work_prec)
    for _ in range(30):
        fx = poly_eval_laurent(poly, x)
        dfx = poly_eval_laurent(dp, x)
        vdf = dfx.val()
        assert vdf is not None, f"Zero derivative during Hensel lift (x={x}, dfx={dfx})"
        vf = fx.val()
        if vf is None or vf - vdf >= target_prec:
            break
        step = fx * dfx.inv()
        x = (x - step).truncate(min(work_prec, step.prec))
    return x.truncate(target_prec)


def _find_roots_rec(
    poly: Sequence[Laurent],
    min_val: Optional[int],
    target_prec: int,
    max_depth: int,
) -> List[Laurent]:
    """Find all roots x in F_p((t)) of poly with v(x) >= min_val (or any v(x) if None),
    returning exact truncated series (lifted to >= target_prec).
    Assumes poly has enough precision for all branches.
    """
    p = poly[0].p
    # Trim leading zeros
    while len(poly) > 1 and poly[-1].is_zero():
        poly = poly[:-1]
    d = len(poly) - 1
    if d <= 0:
        return []
    roots: List[Laurent] = []
    # Check x = 0 root
    if poly[0].is_zero():
        roots.append(Laurent.zero(p, target_prec))
        # Factor out X
        k = 1
        while k <= d and poly[k].is_zero():
            k += 1
        if k <= d:
            roots.extend(_find_roots_rec(poly[k:], min_val, target_prec, max_depth))
        return roots

    # Collect (i, v(c_i))
    pts = []
    for i, c in enumerate(poly):
        vi = c.val()
        if vi is not None:
            pts.append((i, vi))
    if len(pts) < 2:
        return roots

    # Candidate integer valuations m where min_i (v_i + i*m) is attained >= twice
    # Slopes between pairs (i, vi) and (j, vj): m = (vi - vj) / (j - i)
    cand_m = set()
    for a_idx in range(len(pts)):
        i, vi = pts[a_idx]
        for b_idx in range(a_idx + 1, len(pts)):
            j, vj = pts[b_idx]
            if (vi - vj) % (j - i) == 0:
                m = (vi - vj) // (j - i)
                if min_val is not None and m < min_val:
                    continue
                # Verify m attains the global minimum at i and j
                mu = vi + i * m
                if all(vk + k * m >= mu for k, vk in pts):
                    cand_m.add(m)

    for m in sorted(cand_m):
        mu = min(vi + i * m for i, vi in pts)
        # Residual polynomial over F_p: sum_{vi + i*m == mu} lc(c_i) * C^i
        res_coeffs: Dict[int, int] = {}
        for i, vi in pts:
            if vi + i * m == mu:
                res_coeffs[i] = poly[i].coeff(vi)
        # Find nonzero roots c in F_p^*
        for c in range(1, p):
            val_c = 0
            dval_c = 0
            for i, ci in res_coeffs.items():
                val_c = (val_c + ci * pow(c, i, p)) % p
                if i >= 1:
                    dval_c = (dval_c + ci * (i % p) * pow(c, i - 1, p)) % p
            if val_c != 0:
                continue
            poly_max_prec = max(cp.prec for cp in poly)
            lead_prec = max(target_prec + (d + 1) * max(0, -m) + 30, poly_max_prec)
            lead = Laurent.monom(p, m, c, lead_prec)
            if dval_c != 0:
                # Simple residual root -> unique Hensel lift!
                lifted = newton_lift_root(poly, lead, target_prec)
                roots.append(lifted)
            else:
                if max_depth <= 0:
                    raise RuntimeError(
                        f"Exceeded max_depth in multiple-root branch at m={m}, c={c} (possible inseparable/high-discriminant factor)"
                    )
                # Shift poly(c*t^m + Y) and search v(Y) >= m + 1
                shifted = poly_shift_laurent(poly, lead)
                # Check if shifted[0] == 0 (exact root!)
                # Verify shifted[0] precision is strictly > mu
                sub_roots = _find_roots_rec(shifted, m + 1, target_prec, max_depth - 1)
                for sr in sub_roots:
                    roots.append((lead + sr).truncate(target_prec))
    return roots


def find_roots_laurent(poly: Sequence[Laurent], target_prec: int = 20, max_depth: int = 60) -> List[Laurent]:
    """Find all roots of poly in F_p((t)) with exact Hensel/blowup certification."""
    return _find_roots_rec(poly, None, target_prec, max_depth)


def is_coprime_power(x: Laurent, ell: int) -> bool:
    """For p nmid ell, test whether nonzero x in F_p((t)) is an ell-th power!
    By Hensel's lemma (since ell != 0 mod p), x = c * t^v * (1 + m) is an ell-th power
    iff ell | v AND c is an ell-th power in F_p^*.
    """
    p = x.p
    assert ell % p != 0
    v = x.val()
    if v is None:
        return True
    if v % ell != 0:
        return False
    c = x.coeff(v)
    return any(pow(a, ell, p) == c for a in range(1, p))


def coprime_root(x: Laurent, ell: int) -> Optional[Laurent]:
    """Compute one ell-th root of x in F_p((t)) (p nmid ell) if it exists."""
    if not is_coprime_power(x, ell):
        return None
    p = x.p
    v = x.val()
    if v is None:
        return Laurent.zero(p, x.prec // ell)
    c = x.coeff(v)
    a0 = next(a for a in range(1, p) if pow(a, ell, p) == c)
    rel = x.prec - v
    # Solve Y^ell = x / (c * t^v) = 1 + g, starting at Y = 1
    lead_inv = inv_mod(c, p)
    u = Laurent(p, {k - v: (val * lead_inv) % p for k, val in x.coeffs.items()}, rel)
    y = Laurent.const(p, 1, rel)
    ell_inv = inv_mod(ell, p)
    for _ in range(12):
        # y <- y - (y^ell - u) / (ell * y^{ell-1})
        ym1 = y.pow_int(ell - 1).truncate(rel)
        yl = (ym1 * y).truncate(rel)
        diff = (yl - u).truncate(rel)
        if diff.is_zero():
            break
        y = (y - diff * ym1.inv().scale(ell_inv)).truncate(rel)
    return y.scale(a0).shift(v // ell)


if __name__ == "__main__":
    # Quick self-test
    p = 2
    f = Laurent(p, {-4: 1, -2: 1, -1: 1, 1: 1}, 10)
    assert not is_in_wp(f)
    g = Laurent(p, {-4: 1, -2: 1, 1: 1}, 10)
    assert is_in_wp(g)
    z = solve_wp(g)
    assert z is not None and (z.wp() - g).truncate(10).is_zero()
    # Inverse check
    u = Laurent(3, {-2: 2, -1: 1, 0: 2, 1: 1}, 10)
    ui = u.inv()
    prod = u * ui
    assert (prod - Laurent.const(3, 1, prod.prec)).is_zero()
    # Cartier check
    x = Laurent(3, {-3: 1, -2: 2, -1: 1, 0: 2, 1: 1, 2: 2, 3: 1}, 8)
    recon = sum(
        (x.cartier(j).frob(1).shift(j) for j in range(3)),
        Laurent.zero(3, 100),
    )
    assert (recon - x).truncate(x.prec).is_zero()
    # Root finder check: (X - (t^{-1} + t))(X^2 + X + t^{-1}) in F_2((t)) -> exactly 1 root!
    prec = 40
    r0 = Laurent(2, {-1: 1, 1: 1}, prec)
    # X^3 + (1 + r0) X^2 + (t^{-1} + r0) X + r0 * t^{-1}
    tinv = Laurent.monom(2, -1, 1, prec)
    one = Laurent.const(2, 1, prec)
    poly = [r0 * tinv, tinv + r0, one + r0, one]
    rts = find_roots_laurent(poly, target_prec=15)
    assert len(rts) == 1 and (rts[0] - r0).truncate(15).is_zero(), f"Got {rts}"
    # Root finder check: Artin-Schreier z^3 - z - (t^{-3} - t^{-1}) in F_3((t)) -> 3 roots!
    prec3 = 40
    a3 = Laurent(3, {-3: 1, -1: 2}, prec3)
    poly3 = [-a3, Laurent.const(3, 2, prec3), Laurent.zero(3, prec3), Laurent.const(3, 1, prec3)]
    rts3 = find_roots_laurent(poly3, target_prec=15)
    assert len(rts3) == 3, f"Expected 3 roots, got {len(rts3)}"
    # Coprime root test
    sq = Laurent(3, {-4: 1, -3: 2, -1: 1, 0: 1}, 20)
    rt = coprime_root(sq, 2)
    assert rt is not None and (rt * rt - sq).truncate(10).is_zero()
    print("laurent_lib self-test PASSED!")
