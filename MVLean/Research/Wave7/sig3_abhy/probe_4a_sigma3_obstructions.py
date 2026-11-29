#!/usr/bin/env python3
"""
Wave 7 Pod 4 (w7-sig3-abhy) — Computational Probe 4A:
Two-Sided Sigma_3(m=1, d=1) Transfer Boundaries, Disjoint-Ball Coding,
Artin-Schreier / Purely Inseparable Rigidity, and Surviving Wild Obstructions.

Runs cleanly under: /opt/homebrew/bin/python3 -W error probe_4a_sigma3_obstructions.py
"""

from typing import Dict, List, Optional, Tuple


# ============================================================================
# Exact Truncated Laurent Series Arithmetic over F_p((t))
# Represented as (val, coeffs_list, prec) meaning:
#   sum_{i=0}^{len-1} coeffs[i] * t^(val + i)  (mod t^prec)
# Zero is represented as (prec, [], prec).
# ============================================================================

class FpLaurent:
    __slots__ = ("p", "val", "coeffs", "prec")

    def __init__(self, p: int, val: int, coeffs: List[int], prec: int):
        self.p = p
        self.prec = prec
        # Normalize mod p and strip leading zeros
        c = [x % p for x in coeffs]
        i = 0
        while i < len(c) and c[i] == 0:
            i += 1
        if i == len(c) or val + i >= prec:
            self.val = prec
            self.coeffs = []
        else:
            self.val = val + i
            max_len = prec - self.val
            self.coeffs = c[i : i + max_len]

    @staticmethod
    def zero(p: int, prec: int) -> "FpLaurent":
        return FpLaurent(p, prec, [], prec)

    @staticmethod
    def one(p: int, prec: int) -> "FpLaurent":
        return FpLaurent(p, 0, [1], prec)

    @staticmethod
    def monomial(p: int, c: int, e: int, prec: int) -> "FpLaurent":
        c %= p
        if c == 0 or e >= prec:
            return FpLaurent.zero(p, prec)
        return FpLaurent(p, e, [c], prec)

    @staticmethod
    def from_dict(p: int, d: Dict[int, int], prec: int) -> "FpLaurent":
        terms = {k: v % p for k, v in d.items() if k < prec and (v % p) != 0}
        if not terms:
            return FpLaurent.zero(p, prec)
        v0 = min(terms.keys())
        arr = [terms.get(v0 + i, 0) for i in range(prec - v0)]
        return FpLaurent(p, v0, arr, prec)

    def is_zero(self) -> bool:
        return len(self.coeffs) == 0

    def coeff(self, k: int) -> int:
        if k >= self.prec:
            raise ValueError(f"Requested coeff {k} >= prec {self.prec}")
        if self.is_zero() or k < self.val:
            return 0
        idx = k - self.val
        return self.coeffs[idx] if idx < len(self.coeffs) else 0

    def __neg__(self) -> "FpLaurent":
        return FpLaurent(self.p, self.val, [(-x) % self.p for x in self.coeffs], self.prec)

    def __add__(self, other: "FpLaurent") -> "FpLaurent":
        assert self.p == other.p
        prec = min(self.prec, other.prec)
        if self.is_zero():
            return FpLaurent(self.p, other.val, other.coeffs, prec)
        if other.is_zero():
            return FpLaurent(self.p, self.val, self.coeffs, prec)
        v0 = min(self.val, other.val)
        if v0 >= prec:
            return FpLaurent.zero(self.p, prec)
        length = prec - v0
        res = [0] * length
        off1 = self.val - v0
        for i, c in enumerate(self.coeffs):
            if off1 + i < length:
                res[off1 + i] = (res[off1 + i] + c) % self.p
        off2 = other.val - v0
        for i, c in enumerate(other.coeffs):
            if off2 + i < length:
                res[off2 + i] = (res[off2 + i] + c) % self.p
        return FpLaurent(self.p, v0, res, prec)

    def __sub__(self, other: "FpLaurent") -> "FpLaurent":
        return self + (-other)

    def __mul__(self, other: "FpLaurent") -> "FpLaurent":
        assert self.p == other.p
        if self.is_zero() or other.is_zero():
            return FpLaurent.zero(self.p, min(self.prec, other.prec))
        new_val = self.val + other.val
        # Resulting precision: min(self.prec + other.val, other.prec + self.val)
        prec = min(self.prec + other.val, other.prec + self.val)
        if new_val >= prec:
            return FpLaurent.zero(self.p, prec)
        length = prec - new_val
        res = [0] * length
        a = self.coeffs
        b = other.coeffs
        p = self.p
        la = min(len(a), length)
        lb = min(len(b), length)
        for i in range(la):
            ai = a[i]
            if ai == 0:
                continue
            lim = min(lb, length - i)
            for j in range(lim):
                res[i + j] = (res[i + j] + ai * b[j]) % p
        return FpLaurent(p, new_val, res, prec)

    def pow_int(self, n: int) -> "FpLaurent":
        if n == 0:
            return FpLaurent.one(self.p, self.prec)
        if n < 0:
            return self.inv().pow_int(-n)
        res = FpLaurent.one(self.p, self.prec)
        base = self
        k = n
        while k > 0:
            if k & 1:
                res = res * base
            k >>= 1
            if k:
                base = base * base
        return res

    def inv(self) -> "FpLaurent":
        if self.is_zero():
            raise ZeroDivisionError("Inverse of zero Laurent series")
        p = self.p
        v0 = self.val
        length = self.prec - v0
        a0_inv = pow(self.coeffs[0], p - 2, p)
        b = [0] * length
        b[0] = a0_inv
        a = self.coeffs
        la = len(a)
        for k in range(1, length):
            s = 0
            lim = min(la, k + 1)
            for i in range(1, lim):
                s = (s + a[i] * b[k - i]) % p
            b[k] = (-s * a0_inv) % p
        return FpLaurent(p, -v0, b, -v0 + length)

    def __truediv__(self, other: "FpLaurent") -> "FpLaurent":
        return self * other.inv()

    def is_pth_power_exact(self, check_up_to: int) -> bool:
        """Exact check whether all terms with exponent < check_up_to have p | exp."""
        assert check_up_to <= self.prec
        if self.is_zero():
            return True
        for i, c in enumerate(self.coeffs):
            e = self.val + i
            if e >= check_up_to:
                break
            if c != 0 and (e % self.p) != 0:
                return False
        return True

    def as_normal_form(self) -> Dict[int, int]:
        """
        Compute the exact Artin-Schreier normal form of self in F_p((t)) / wp(F_p((t))).
        Since every element of m = t F_p[[t]] lies in wp(F_p((t))), the normal form
        depends ONLY on terms with exponent <= 0 (requires self.prec >= 1).
        Returns dict {exp: coeff} with exp == 0 or (exp < 0 and p nmid exp).
        (Note: exp == 0 is reduced mod wp(F_p) = {0}; in F_p, x^p - x = 0 for all x in F_p!)
        """
        assert self.prec >= 1, f"Need prec >= 1 for AS normal form, got {self.prec}"
        p = self.p
        terms: Dict[int, int] = {}
        if not self.is_zero():
            for i, c in enumerate(self.coeffs):
                e = self.val + i
                if e > 0:
                    break
                if c != 0:
                    terms[e] = c
        # Repeatedly reduce negative p-divisible exponents: c t^(p*k) == c t^k mod wp
        # (since c^p = c in F_p, (c t^k)^p - c t^k = c t^(pk) - c t^k)
        while True:
            neg_p = [e for e in terms if e < 0 and (e % p) == 0]
            if not neg_p:
                break
            e = min(neg_p)
            c = terms.pop(e)
            k = e // p
            terms[k] = (terms.get(k, 0) + c) % p
            if terms[k] == 0:
                del terms[k]
        return terms

    def in_wp(self) -> bool:
        """Exact test: self in wp(F_p((t))) iff its AS normal form is empty."""
        return len(self.as_normal_form()) == 0

    def is_cube_in_F2(self, check_up_to: int) -> bool:
        """In F_2((t)), every principal unit is a cube, so x != 0 is a cube iff 3 | v(x)."""
        assert self.p == 2
        if self.is_zero():
            return True
        assert self.val < check_up_to
        return (self.val % 3) == 0


def test_section1_disjoint_ball_coding():
    print("=== [1] Disjoint-Ball Quantifier Compression Verification ===")
    for p in (2, 3, 5):
        prec = 40
        k = 4
        t = FpLaurent.monomial(p, 1, 1, prec)
        # Verify disjointness of D_j = {y : v_add(y - t^j) >= j + 1} for j = 1..2k
        # and exact bijections alpha_i : D_{2i-1} -> O_K, beta_i : D_{2i}\{t^{2i}} -> {v_add <= 0}
        test_u_O = [
            FpLaurent.zero(p, prec),
            FpLaurent.one(p, prec),
            FpLaurent.from_dict(p, {0: 1, 1: 1, 3: p - 1}, prec),
            FpLaurent.monomial(p, p - 1, 5, prec),
        ]
        test_u_pole = [
            FpLaurent.one(p, prec),
            FpLaurent.monomial(p, 1, -1, prec),
            FpLaurent.from_dict(p, {-3: 1, -1: p - 1, 2: 1}, prec),
            FpLaurent.monomial(p, p - 1, -7, prec),
        ]
        all_ok = True
        for i in range(1, k + 1):
            t_odd = t.pow_int(2 * i - 1)
            t_even = t.pow_int(2 * i)
            t_even1 = t.pow_int(2 * i + 1)
            for u in test_u_O:
                y = t_odd + t_even * u
                # Check y in D_{2i-1} and NOT in any other D_j
                for j in range(1, 2 * k + 1):
                    in_Dj = (y - t.pow_int(j)).val >= j + 1
                    if (j == 2 * i - 1) != in_Dj:
                        all_ok = False
                u_rec = (y - t_odd) / t_even
                # Compare up to prec - 2*i
                if (u_rec - u).val < prec - 2 * i - 2:
                    all_ok = False
            for u in test_u_pole:
                y = t_even + t_even1 / u
                if (y - t_even).is_zero():
                    all_ok = False
                for j in range(1, 2 * k + 1):
                    in_Dj = (y - t.pow_int(j)).val >= j + 1
                    if (j == 2 * i) != in_Dj:
                        all_ok = False
                u_rec = t_even1 / (y - t_even)
                if (u_rec - u).val < 15:
                    all_ok = False
        assert all_ok, f"Disjoint-ball coding failed for p={p}"
        print(f"  p={p}, k={k} ({2*k} disjoint balls D_1..D_{2*k}): ALL bijections & disjointness EXACT MATCH = True")


def test_section2_artin_schreier_polar_rigidity():
    print("\n=== [2] Non-Compact Artin-Schreier Polar Rigidity (x^p - x = f(eta)) ===")
    for p in (2, 3, 5):
        prec = 80
        # Transcendental series a = 1 + sum_{n>=1} t^(p^(n^2))
        a_dict = {0: 1}
        n = 1
        while p ** (n * n) < prec:
            a_dict[p ** (n * n)] = 1
            n += 1
        a_trans = FpLaurent.from_dict(p, a_dict, prec)
        t = FpLaurent.monomial(p, 1, 1, prec)
        one = FpLaurent.one(p, prec)

        # Test cases of rational/Laurent polar parts R(eta^{-1}) + b0:
        # 1) f(eta) = 1/eta (p nmid D=1)
        # 2) f(eta) = t / eta^p (p | D=p, coeff t not in K^p -> Cartier-reduced!)
        # 3) f(eta) = (1 + t) / eta^p (peels 1/eta^p -> 1/eta, leaving t/eta^p dominant!)
        # 4) f(eta) = a_trans / eta^p (a_trans = 1 + t^p + ... -> wait, a_trans in K^p!
        #    Test a_trans * t / eta^p -> NOT in K^p!)
        # 5) f(eta) = a_trans * (eta^{-p} - eta^{-1})  (a_trans = 1 + t^p + t^(p^4) + ...:
        #    a_trans = (1 + t + t^(p^3) + ...)^p, so a_trans / eta^p == (1+t+...)/eta mod wp,
        #    leaving (t + t^(p^3) + ...)/eta != 0!)
        # 6) Positive control: f(eta) = eta^{-p} - eta^{-1} + t (in wp(K((eta)))!)
        cases = [
            ("1/eta", lambda eta: eta.inv(), False),
            ("t/eta^p", lambda eta: t * eta.pow_int(-p), False),
            ("(1+t)/eta^p", lambda eta: (one + t) * eta.pow_int(-p), False),
            ("t*a_trans/eta^p", lambda eta: t * a_trans * eta.pow_int(-p), False),
            ("a_trans*(eta^-p - eta^-1)", lambda eta: a_trans * (eta.pow_int(-p) - eta.inv()), False),
            ("eta^-p - eta^-1 + t [IN wp]", lambda eta: eta.pow_int(-p) - eta.inv() + t, True),
        ]
        for name, fn, expect_all_in_wp in cases:
            # Test eta = t^M for M = 4..10
            witnesses_out = []
            for M in range(4, 11):
                eta = FpLaurent.monomial(p, 1, M, prec)
                val = fn(eta)
                if not val.in_wp():
                    witnesses_out.append((M, min(val.as_normal_form().keys())))
            if expect_all_in_wp:
                assert len(witnesses_out) == 0, f"Unexpected failure for {name} at p={p}"
                print(f"  p={p} | {name:28s} | ALL eta=t^M in wp (M=4..10): True")
            else:
                assert len(witnesses_out) > 0, f"Expected counterexample for {name} at p={p}"
                M0, lead_pole = witnesses_out[0]
                print(
                    f"  p={p} | {name:28s} | REFUTED at eta=t^{M0} (AS normal-form pole t^{lead_pole}, "
                    f"{len(witnesses_out)}/7 M's out of wp)"
                )


def test_section3_inseparable_rigidity_and_disjunctions():
    print("\n=== [3] Purely Inseparable Rigidity & Finite Disjunction Refutations (x^p = f_i(eta)) ===")
    for p in (2, 3, 5):
        prec = 60
        t = FpLaurent.monomial(p, 1, 1, prec)
        one = FpLaurent.one(p, prec)
        # Finite disjunction of non-p-th-power rational functions:
        # f_1(eta) = eta, f_2(eta) = t * eta, ..., f_p(eta) = t^(p-1) * eta, plus f_{p+1}(eta) = eta^p + t
        funcs = [(f"t^{j}*eta", (lambda j_: lambda eta: t.pow_int(j_) * eta)(j)) for j in range(p)]
        funcs.append(("eta^p + t", lambda eta: eta.pow_int(p) + t))
        # Candidate small eta = t^(p*M) * (1 + t) -> neither in t^j K^p for any j!
        M = 3
        eta_wit = FpLaurent.from_dict(p, {p * M: 1, p * M + 1: 1}, prec)
        hits = [name for name, fn in funcs if fn(eta_wit).is_pth_power_exact(prec - 5)]
        assert len(hits) == 0, f"Unexpected hit in inseparable disjunction for p={p}: {hits}"
        print(
            f"  p={p} | {len(funcs)}-way disjunction {{t^j*eta (j<p), eta^p+t}}: "
            f"ALL {len(funcs)} REFUTED simultaneously at eta = t^{p*M}*(1+t)"
        )


def test_section4_singular_nonopen_cusps_and_insep():
    print("\n=== [4] Singular / Non-Open Compact Traps: Cusps y^2 = x^3 + t*z & x^p + t*y^p = z ===")
    # 4a) Cusp y^2 = x^3 + t*z at p = 2, 3, 5
    # At p = 2: x^3 = y^2 + t*z. Solvable in F_2((t)) iff y^2 + t*z = 0 OR 3 | v(y^2 + t*z)!
    # Notice: for ANY z in O_K, pick y = 0: need 3 | (1 + v(z)). Pick y = 1: v(1 + t*z) = 0 (3|0 -> solvable!).
    # Pick y = t: v(t^2 + t*z): if z is a unit (v(z)=0), v(t^2 + t*z) = 1 (NOT divisible by 3 -> NO root!).
    # So for EVERY unit z (algebraic or transcendental!), y = t refutes exists x, y^2 = x^3 + t*z!
    prec = 50
    for p in (2, 3, 5):
        t = FpLaurent.monomial(p, 1, 1, prec)
        a_dict = {0: 1}
        n = 1
        while p ** (n * n) < prec:
            a_dict[p ** (n * n)] = 1
            n += 1
        z_alg = FpLaurent.one(p, prec)
        z_trans = FpLaurent.from_dict(p, a_dict, prec)
        # Check y = t: rhs = y^2 - t*z has valuation 1 (for unit z), which is not divisible by 3!
        for label, z in [("z=1 (alg)", z_alg), ("z=1+sum t^(p^(n^2)) (trans)", z_trans)]:
            y = t
            rhs = y * y - t * z
            assert rhs.val == 1 and (rhs.val % 3) != 0
            # Check also x^p + t*y^p = z (purely inseparable):
            # In F_p((t)), z = z_0^p + t*z_1^p + ... + t^(p-1)*z_{p-1}^p.
            # So exists x (x^p = z - t*y^p) holds ONLY when y = z_1 AND z_2=...=z_{p-1}=0.
            # At y = t, z - t*t^p = 1 - t^(p+1) + ... has term -t^(p+1) (not p-divisible!), so NO root!
            rhs_insep = z - t * y.pow_int(p)
            assert not rhs_insep.is_pth_power_exact(prec - 5)
        print(
            f"  p={p} | Cusp y^2=x^3+t*z: REFUTED at y=t (v(y^2-tz)=1, 3 nmid 1) for both alg & trans unit z; "
            f"x^p+t*y^p=z REFUTED at y=t"
        )

    # 4b) Check exact valuation-relaxed purely inseparable trap:
    #     forall y in O_K, exists x in O_K, v(x^p + t*y^p - z) >= N?
    #     For N=1: trivial (x = z_0). For N=2: requires z_1 = y_0 -> fails for y = 0 vs y = 1!
    #     Check whether ANY z in O_K satisfies forall y in O_K, exists x in O_K, v(x^p + t*y^p - z) >= 2:
    for p in (2, 3):
        found_z = False
        for z0 in range(p):
            for z1 in range(p):
                # Check all y0 in F_p: need exists x0 with (x0^p - z0) == 0 and (y0^p - z1) == 0 mod p
                ok_all_y = True
                for y0 in range(p):
                    if (y0 - z1) % p != 0:
                        ok_all_y = False
                        break
                if ok_all_y:
                    found_z = True
        assert not found_z
    print("  Valuation-relaxed x^p + t*y^p = z (mod t^2): NO z in O_K works for all y in O_K (p=2, 3)")


def test_section5_wild_artin_schreier_disjunctions():
    print("\n=== [5] Corridor W-Disj: Finite Disjunctions of Wild Artin-Schreier Covers ===")
    # Test finite disjunctions V_{i=1}^s (x^p - x = f_i(eta)) near eta = 0.
    # For each family of rational functions with nontrivial Cartier-reduced poles,
    # search small eta = c * t^M * (1 + d * t^r) that simultaneously misses ALL f_i^{-1}(wp)!
    for p in (2, 3):
        prec = 70
        t = FpLaurent.monomial(p, 1, 1, prec)
        one = FpLaurent.one(p, prec)
        a_dict = {0: 1}
        n = 1
        while p ** (n * n) < prec:
            a_dict[p ** (n * n)] = 1
            n += 1
        a_trans = FpLaurent.from_dict(p, a_dict, prec)

        families = [
            (
                "4-way {1/eta, t/eta, (1+t)/eta, 1/eta+1/t}",
                [
                    lambda e: e.inv(),
                    lambda e: t * e.inv(),
                    lambda e: (one + t) * e.inv(),
                    lambda e: e.inv() + t.inv(),
                ],
            ),
            (
                "3-way {1/eta, t/eta^p, a_trans/eta}",
                [
                    lambda e: e.inv(),
                    lambda e: t * e.pow_int(-p),
                    lambda e: a_trans * e.inv(),
                ],
            ),
            (
                "4-way {1/eta, 1/eta^2, t/eta^2, (1+t)/eta^3}",
                [
                    lambda e: e.inv(),
                    lambda e: e.pow_int(-2),
                    lambda e: t * e.pow_int(-2),
                    lambda e: (one + t) * e.pow_int(-3),
                ],
            ),
        ]

        for fam_name, fns in families:
            found_witness: Optional[Tuple[int, int, int, List[int]]] = None
            for M in range(5, 11):
                for r in range(1, 5):
                    for c in range(1, p):
                        eta = FpLaurent.from_dict(p, {M: 1, M + r: c}, prec)
                        vals = [fn(eta) for fn in fns]
                        if all(not v.in_wp() for v in vals):
                            poles = [min(v.as_normal_form().keys()) for v in vals]
                            found_witness = (M, r, c, poles)
                            break
                    if found_witness:
                        break
                if found_witness:
                    break
            assert found_witness is not None, f"No simultaneous refutation for {fam_name} at p={p}"
            M, r, c, poles = found_witness
            print(
                f"  p={p} | {fam_name:44s} | ALL REFUTED at eta=t^{M}(1+{c}*t^{r}), AS poles={poles}"
            )


def test_section6_algebraic_truncation_indistinguishability():
    print("\n=== [6] Algebraic Truncation a_N vs Transcendental a = sum t^(p^(n^2)) on Unbounded-Pole Probes ===")
    # Compare transcendental a = sum_{n>=0} t^(p^(n^2)) against polynomial truncations a_N in F_p[t]
    # on Artin-Schreier pair-multiplier & power-twisted probes x^p - x = a * (u^p - u) + ...
    for p in (2, 3):
        prec = 100
        a_full_dict = {}
        n = 0
        while p ** (n * n) < prec:
            a_full_dict[p ** (n * n)] = 1
            n += 1
        a_full = FpLaurent.from_dict(p, a_full_dict, prec)
        a_trunc2 = FpLaurent.from_dict(p, {k: v for k, v in a_full_dict.items() if k <= p ** 4}, prec)

        # Probe: count how many basis poles u = t^(-m) (m = 1..12) satisfy a*(u^p - u) in wp(K)
        # Note: a = t + t^p + t^(p^4) + ... = t + (a_0)^p, so a*(u^p - u) has leading pole t^(1 - pm)
        # for ALL m >= 2 (since 1 - pm is NEVER divisible by p!) -> 0 solutions for BOTH a_full and a_trunc2!
        hits_full = []
        hits_trunc = []
        for m in range(1, 13):
            u = FpLaurent.monomial(p, 1, -m, prec)
            wp_u = u.pow_int(p) - u
            if (a_full * wp_u).in_wp():
                hits_full.append(m)
            if (a_trunc2 * wp_u).in_wp():
                hits_trunc.append(m)
        assert hits_full == hits_trunc == [], f"Mismatch at p={p}: {hits_full} vs {hits_trunc}"

        # Also test shifted square/p-th-power variant a' = a - t = t^p + t^(p^4) + ... in K^p:
        # a' = w^p with w = t + t^(p^3) + ..., so w - w^p = t - t^p + t^(p^3) - ...
        # Check exact dimension of {u in span(t^-1..t^-12) : a' * (u^p - u) in wp(K)}
        a_p_full = a_full - FpLaurent.monomial(p, 1, 1, prec)
        a_p_trunc = a_trunc2 - FpLaurent.monomial(p, 1, 1, prec)

        def kernel_dim(mult: FpLaurent, D: int) -> int:
            # Linear map u -> AS_normal_form(mult * (u^p - u)) on F_p-span{t^-1, ..., t^-D}
            cols: List[Dict[int, int]] = []
            row_keys = set()
            for m in range(1, D + 1):
                u = FpLaurent.monomial(p, 1, -m, prec)
                nf = (mult * (u.pow_int(p) - u)).as_normal_form()
                cols.append(nf)
                row_keys.update(nf.keys())
            rows_sorted = sorted(row_keys)
            # Gaussian elimination mod p on matrix (len(rows_sorted) x D)
            mat = [[cols[j].get(r, 0) for j in range(D)] for r in rows_sorted]
            rk = 0
            nrows = len(mat)
            for col in range(D):
                piv = None
                for row in range(rk, nrows):
                    if mat[row][col] != 0:
                        piv = row
                        break
                if piv is None:
                    continue
                mat[rk], mat[piv] = mat[piv], mat[rk]
                inv_p = pow(mat[rk][col], p - 2, p)
                mat[rk] = [(x * inv_p) % p for x in mat[rk]]
                for row in range(nrows):
                    if row != rk and mat[row][col] != 0:
                        fac = mat[row][col]
                        mat[row] = [(mat[row][c] - fac * mat[rk][c]) % p for c in range(D)]
                rk += 1
            return D - rk

        dims_full = [kernel_dim(a_p_full, D) for D in range(1, 13)]
        dims_trunc = [kernel_dim(a_p_trunc, D) for D in range(1, 13)]
        assert dims_full == dims_trunc, f"Kernel dim mismatch at p={p}: {dims_full} vs {dims_trunc}"
        print(
            f"  p={p} | a*(u^p-u) in wp hits (m=1..12): full={hits_full}, trunc={hits_trunc}; "
            f"(a-t)*(u^p-u) kernel dims (D=1..12): {dims_full} (IDENTICAL)"
        )


def main():
    test_section1_disjoint_ball_coding()
    test_section2_artin_schreier_polar_rigidity()
    test_section3_inseparable_rigidity_and_disjunctions()
    test_section4_singular_nonopen_cusps_and_insep()
    test_section5_wild_artin_schreier_disjunctions()
    test_section6_algebraic_truncation_indistinguishability()
    print("\nALL PROBE 4A CHECKS PASSED (exit 0).")


if __name__ == "__main__":
    main()
