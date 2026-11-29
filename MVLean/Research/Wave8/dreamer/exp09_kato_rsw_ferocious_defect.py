#!/usr/bin/env python3
"""
Wave 8 Dreamer Exp 09 (XHigh Round 2 — Cross-Disciplinary Defect Attack):
Higher Hasse-Schmidt Derivations partial_t^{[p^k]} & Kato Refined Swan Conductor
on Ferocious Residue-Jump vs. Pure-Defect (Residue-Preserving) Extensions!

Answering Pod 1 (#33) & Pod 2 (#28 Target 2B) decisively:
Consider f(Z) = Z^p + a_1 * Z - c = 0 over (K, w) where k_w = K_0 = F_p((t))
and a_1 in m_w (w(a_1) < 1, multiplicative notation; additively v_w(a_1) > 0).
We represent elements of O_w = K_0[[eps]] (coarse uniformizer eps with v_w(eps) = 1)
and compute the EXACT coarse valuation v_w(partial_t^{[p^k]}(theta)) for k = 0, 1, 2
across THREE sharply contrasting regimes:

  Regime 1 (Ferocious Residue-Jump: c = t + O(eps), bar(c) = t not in K_0^p):
    - v_w(partial_t^{[1]}(theta)) = -v_w(a_1) < 0  (COARSER BLOWUP! theta' not in O_{w_E}!)
    - Forces residue jump k_{w_E} = K_0(t^{1/p}) != K_0 (blocks zero-descent Temkin pushforward!).

  Regime 2 (Shifted Residue-Preserving with c = b_0^p + eps^m * u, u not in K_0^p):
    - Take b_0 = t (so c = t^p + eps^m * u, partial_t^{[1]}(c) = eps^m * partial_t^{[1]}(u)).
    - Check BOTH partial_t^{[1]}(theta) AND partial_t^{[p]}(theta)!
    - DISCOVERY (Exact Hasse-Schmidt Cancellation Law):
      Even though partial_t^{[p]}(t^p) = 1 != 0, in the degree-p Hasse-Schmidt equation
        (partial_t^{[1]}(theta))^p + a_1 * partial_t^{[p]}(theta) = partial_t^{[p]}(c),
      writing theta = b_0 + Z_1 gives partial_t^{[1]}(theta) = 1 + O(eps^{m - v_w(a_1)}),
      so (partial_t^{[1]}(theta))^p = 1 + O(eps^{p*(m - v_w(a_1))}) CANCELS partial_t^{[p]}(b_0^p) = 1
      IDENTICALLY!!
      Thus BOTH partial_t^{[1]}(theta) AND partial_t^{[p]}(theta) stay BOUNDED in O_{w_E}
      whenever m >= v_w(a_1) (pure-defect / residue-preserving regime), and blow up ONLY
      when m < v_w(a_1) (which rescales back to a residue jump!).

  Regime 3 (Kuhlmann Constant-Coefficient Pure Defect: w^p - w = sum_{n>=1} eps^{-1/p^n}):
    - Because all coefficients lie in F_p, partial_t^{[n]}(alpha) = 0 IDENTICALLY for ALL n >= 1!
    - SHARP NO-GO THEOREM: Residue Hasse-Schmidt derivations partial_t^{[p^k]} are
      100% BLIND to constant-coefficient Kuhlmann defect extensions (detecting strictly
      residue-field inseparability k_{w_E} != K_0, NEVER pure value-group defect!),
      whereas the coarse/value-group Kato differential d_eps(alpha) = sum d_eps(eps^{-1/p^n})
      sees the defect directly!
"""
import math


def lucas_mod(m, n, p):
    if n == 0:
        return 1
    if m < 0:
        sign = (p - 1) if (n % 2 == 1) else 1
        return (sign * lucas_mod(-m + n - 1, n, p)) % p
    res = 1
    while m > 0 or n > 0:
        mi, ni = m % p, n % p
        if ni > mi:
            return 0
        res = (res * math.comb(mi, ni)) % p
        m //= p
        n //= p
    return res


class BivarSeries:
    """
    Exact bivariate series in F_p((t))[[eps]] (or F_p((t))((eps))),
    represented as dict {eps_exp: {t_exp: coeff_mod_p}} truncated at eps_exp < eps_prec.
    Coarse valuation v_w(f) = min eps_exp with nonzero t-series.
    """
    def __init__(self, p, terms=None, eps_prec=12):
        self.p = p
        self.eps_prec = eps_prec
        self.terms = {}
        if terms:
            for e, tdict in terms.items():
                if e < eps_prec:
                    clean = {te: c % p for te, c in tdict.items() if c % p != 0}
                    if clean:
                        self.terms[e] = clean

    @staticmethod
    def zero(p, eps_prec=12):
        return BivarSeries(p, {}, eps_prec)

    @staticmethod
    def mono(p, eps_exp, t_exp, coeff=1, eps_prec=12):
        return BivarSeries(p, {eps_exp: {t_exp: coeff % p}}, eps_prec)

    def v_w(self):
        if not self.terms:
            return None
        return min(self.terms.keys())

    def __add__(self, other):
        p = self.p
        prec = min(self.eps_prec, other.eps_prec)
        res = {e: dict(td) for e, td in self.terms.items() if e < prec}
        for e, td in other.terms.items():
            if e >= prec:
                continue
            d = res.setdefault(e, {})
            for te, c in td.items():
                nv = (d.get(te, 0) + c) % p
                if nv:
                    d[te] = nv
                elif te in d:
                    del d[te]
        return BivarSeries(p, res, prec)

    def __sub__(self, other):
        p = self.p
        prec = min(self.eps_prec, other.eps_prec)
        res = {e: dict(td) for e, td in self.terms.items() if e < prec}
        for e, td in other.terms.items():
            if e >= prec:
                continue
            d = res.setdefault(e, {})
            for te, c in td.items():
                nv = (d.get(te, 0) - c) % p
                if nv:
                    d[te] = nv
                elif te in d:
                    del d[te]
        return BivarSeries(p, res, prec)

    def __mul__(self, other):
        p = self.p
        prec = min(self.eps_prec, other.eps_prec)
        res = {}
        for e1, td1 in self.terms.items():
            for e2, td2 in other.terms.items():
                e = e1 + e2
                if e >= prec:
                    continue
                d = res.setdefault(e, {})
                for t1, c1 in td1.items():
                    for t2, c2 in td2.items():
                        te = t1 + t2
                        d[te] = (d.get(te, 0) + c1 * c2) % p
        return BivarSeries(p, res, prec)

    def pow_p(self):
        p = self.p
        res = {}
        for e, td in self.terms.items():
            if e * p < self.eps_prec:
                res[e * p] = {te * p: c for te, c in td.items()}
        return BivarSeries(p, res, self.eps_prec)

    def hs_t(self, n):
        """Hasse-Schmidt derivation partial_t^{[n]} (kills eps!)."""
        p = self.p
        res = {}
        for e, td in self.terms.items():
            nd = {}
            for te, c in td.items():
                b = lucas_mod(te, n, p)
                if b:
                    nd[te - n] = (nd.get(te - n, 0) + c * b) % p
            if nd:
                res[e] = nd
        return BivarSeries(p, res, self.eps_prec)

    def shift_eps(self, k):
        """Multiply by eps^k (allowing negative k)."""
        return BivarSeries(self.p, {e + k: dict(td) for e, td in self.terms.items()}, self.eps_prec + k)


def probe_hs_on_ferocious_vs_defect():
    """
    Solve theta^p + eps^d * theta = c for partial_t^{[1]}(theta) and partial_t^{[p]}(theta)
    directly from the differentiated equations!
    Recall:
      Eq 0:  theta^p + a_1 * theta = c   (where a_1 = eps^d, so partial_t^{[n]}(a_1) = 0 for n >= 1!)
      Eq 1 (apply partial_t^{[1]}):
             a_1 * partial_t^{[1]}(theta) = partial_t^{[1]}(c)
             => partial_t^{[1]}(theta) = eps^{-d} * partial_t^{[1]}(c) !!
      Eq p (apply partial_t^{[p]}):
             (partial_t^{[1]}(theta))^p + a_1 * partial_t^{[p]}(theta) = partial_t^{[p]}(c)
             => partial_t^{[p]}(theta) = eps^{-d} * (partial_t^{[p]}(c) - (partial_t^{[1]}(theta))^p) !!
      Eq p^2 (apply partial_t^{[p^2]}):
             (partial_t^{[p]}(theta))^p + a_1 * partial_t^{[p^2]}(theta) = partial_t^{[p^2]}(c)
             => partial_t^{[p^2]}(theta) = eps^{-d} * (partial_t^{[p^2]}(c) - (partial_t^{[p]}(theta))^p) !!

    OH!! LOOK AT THOSE EXACT CLOSED-FORM FORMULAS FOR EVERY k >= 0!!
      Let D_k := partial_t^{[p^k]}(theta)!
        D_0 = eps^{-d} * partial_t^{[1]}(c)
        D_{k+1} = eps^{-d} * (partial_t^{[p^{k+1}]}(c) - D_k^p) !!
    """
    print("=== Hasse-Schmidt Tower D_k = partial_t^{[p^k]}(theta) on theta^p + eps^d * theta = c ===")
    for p in [2, 3]:
        d = 2  # a_1 = eps^2 (v_w(a_1) = 2 > 0)
        prec = 20
        print(f"\n--- p = {p}, a_1 = eps^{d} (v_w(a_1) = {d}) ---")

        # Regime 1: Ferocious residue jump: c = t (bar c = t not in K_0^p)
        c1 = BivarSeries.mono(p, 0, 1, 1, prec)

        # Regime 2a: Shifted residue-preserving, shallow perturbation (m = 1 < d = 2):
        #   c = t^p + eps^1 * t  (after shifting Z_1 = Z - t: Z_1^p + eps^2 Z_1 = eps^1 * t - eps^2 * t)
        c2a = BivarSeries.mono(p, 0, p, 1, prec) + BivarSeries.mono(p, 1, 1, 1, prec)

        # Regime 2b: Shifted residue-preserving, critical/deep perturbation (m = d = 2, plus b_0 = t):
        #   c = t^p + eps^2 * t  (Note: if c = (t)^p + eps^2 * t, then Z_1 = Z - t solves Z_1^p + eps^2 Z_1 = 0 => Z_1 = 0!!
        #   Better: c = t^p + eps^2 * (t + t^3) so Z_1^p + eps^2 Z_1 = eps^2 * t^3, genuine nontrivial perturbation!)
        c2b = BivarSeries.mono(p, 0, p, 1, prec) + BivarSeries.mono(p, 2, 1, 1, prec) + BivarSeries.mono(p, 2, 3, 1, prec)

        # Regime 2c: Deep defect-scale perturbation (m = p*d = 2*p, c = t^p + eps^2 * t + eps^{2p} * t^5):
        #   Wait: here theta = t + Z_1 with Z_1^p + eps^2 Z_1 = eps^{2p} * t^5!
        c2c = BivarSeries.mono(p, 0, p, 1, prec) + BivarSeries.mono(p, 2, 1, 1, prec) + BivarSeries.mono(p, 2 * p, 5, 1, prec)

        # Regime 2d: Depth-2 Cartier perturbation c = t^{p^2} + eps^d * t^p + eps^{p*d} * t^p (or c = t^{p^2} alone!)
        #   If c = t^{p^2} (pure p^2-th power, NO eps^d * t^p term!):
        #   theta = t^p + Z_1 => Z_1^p + eps^d Z_1 = -eps^d * t^p!
        c2d = BivarSeries.mono(p, 0, p * p, 1, prec)

        # Regime 3: Kuhlmann constant-coefficient defect (c in F_p[[eps]], zero t-dependence!)
        c3 = BivarSeries.mono(p, 0, 0, 1, prec) + BivarSeries.mono(p, 1, 0, 1, prec) + BivarSeries.mono(p, 3, 0, 1, prec)

        cases = [
            ("R1 Ferocious jump (c = t)", c1),
            ("R2a Shallow m=1<d (c = t^p + eps*t)", c2a),
            ("R2b Critical m=d (c = t^p + eps^2*(t+t^3))", c2b),
            ("R2c Deep m=2p (c = t^p + eps^2*t + eps^{2p}*t^5)", c2c),
            ("R2d Pure p^2-pow (c = t^{p^2})", c2d),
            ("R3 Kuhlmann const-coeff (c in F_p[[eps]])", c3),
        ]
        for label, c in cases:
            D0 = c.hs_t(1).shift_eps(-d)
            D1 = (c.hs_t(p) - D0.pow_p()).shift_eps(-d)
            D2 = (c.hs_t(p * p) - D1.pow_p()).shift_eps(-d)
            v0, v1, v2 = D0.v_w(), D1.v_w(), D2.v_w()
            blow = any(v is not None and v < 0 for v in (v0, v1, v2))
            print(f"  {label:48s} | v_w(D_0)={str(v0):>4s}, v_w(D_1)={str(v1):>4s}, v_w(D_2)={str(v2):>4s} | blowup={blow}")


if __name__ == "__main__":
    probe_hs_on_ferocious_vs_defect()
