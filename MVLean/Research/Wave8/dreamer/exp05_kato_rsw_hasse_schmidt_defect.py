#!/usr/bin/env python3
"""
Wave 8 Dreamer Exp 05 (Seed 3 — Cross-Disciplinary Defect Invariants):
Hasse-Schmidt Iterative Derivations partial^{[n]} & Kato's Refined Swan Conductor (rsw)
on Algebraic vs. Transcendental & Defect-Bearing Extensions of F_p((t)).

In char p > 0, ordinary derivation d/dt kills F_p((t^p)), so it cannot see
p-th powers. The Hasse-Schmidt iterative derivations partial^{[n]} satisfy:
  partial^{[n]}(t^m) = binom(m, n) * t^{m - n}  (mod p),
  partial^{[n]}(f * g) = sum_{i+j=n} partial^{[i]}(f) * partial^{[j]}(g),
  partial^{[p^k]}(f^{p^k}) = (partial^{[1]}(f))^{p^k}.
By Lucas's theorem, binom(m, p^k) mod p is the k-th base-p digit of m!

We compute the Hasse-Schmidt derivation profile:
  v_HS(f, k) := v_t(partial^{[p^k]}(f))
and the Hasse-Schmidt Wronskian / differential-module rank across:
  1. Rational functions in F_p(t)
  2. Wild Artin-Schreier algebraic series (u^p - u = t^{-1} or t)
  3. Iterated critical / Kuhlmann defect-like series
  4. Lacunary transcendentals (sum t^{n!}, sum t^{n^2}, sum t^{p^n})
and compare with Kato's refined Swan conductor rsw(chi) = d(a) in Omega^1_{K_0}(log) / ...
for characters chi in H^1(K_0, Z/pZ) = K_0 / wp(K_0)!
"""
import math
import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[2] / "Wave7" / "dreamer"))
from laurent_lib import Laurent, as_pole_class


def lucas_binom_mod_p(m, n, p):
    """Compute binom(m, n) mod p for integer m (possibly negative) and n >= 0."""
    if n == 0:
        return 1
    if m < 0:
        # binom(-a, n) = (-1)^n * binom(a + n - 1, n)
        sign = (p - 1) if (n % 2 == 1) else 1
        return (sign * lucas_binom_mod_p(-m + n - 1, n, p)) % p
    res = 1
    while m > 0 or n > 0:
        mi = m % p
        ni = n % p
        if ni > mi:
            return 0
        # small binom(mi, ni) mod p
        res = (res * math.comb(mi, ni)) % p
        m //= p
        n //= p
    return res


def hasse_schmidt(f, n):
    """Compute partial^{[n]}(f) for f in F_p((t))."""
    p = f.p
    res = {}
    for m, c in f.coeffs.items():
        b = lucas_binom_mod_p(m, n, p)
        if b:
            res[m - n] = (res.get(m - n, 0) + c * b) % p
    return Laurent(p, res, prec=f.prec - n)


def probe_A_hasse_schmidt_profiles():
    print("=== PROBE A: Hasse-Schmidt Derivation Profile partial^{[p^k]}(f) (p=2) ===")
    p = 2
    prec = 80
    # 1. Rational: 1 / (1 + t + t^3)
    # Solve (1 + t + t^3) * r = 1 mod t^prec
    r_c = {0: 1}
    for e in range(1, prec):
        v = (r_c.get(e - 1, 0) + r_c.get(e - 3, 0)) % p
        if v:
            r_c[e] = v
    rat = Laurent(p, r_c, prec)

    # 2. Algebraic AS: u^2 + u = t => u = sum_{k>=0} t^{2^k}
    as_alg = Laurent(p, {2 ** k: 1 for k in range(7) if 2 ** k < prec}, prec)

    # 3. Algebraic cubic: z^3 + t z + 1 = 0 => z = 1 + t + t^2 + ...
    # Compute iteratively: z_0 = 1, z' = (z^3 + t z + 1) / (z^2 + t)
    z = Laurent.monom(p, 0, 1, prec)
    for _ in range(7):
        # Newton step for z^3 + t z + 1 = 0: f'(z) = z^2 + t (since 3=1 mod 2)
        num = z * z * z + Laurent.monom(p, 1, 1, prec) * z + Laurent.monom(p, 0, 1, prec)
        den = z * z + Laurent.monom(p, 1, 1, prec)
        # invert den
        inv_c = {0: 1}
        for e in range(1, prec):
            s = 0
            for de, dv in den.coeffs.items():
                if de > 0 and e - de in inv_c:
                    s = (s + dv * inv_c[e - de]) % p
            if s:
                inv_c[e] = s
        inv_den = Laurent(p, inv_c, prec)
        z = z + num * inv_den
    cubic = z

    # 4. Transcendental: sum t^{k!}
    trans_fact = Laurent(p, {math.factorial(k): 1 for k in range(1, 6) if math.factorial(k) < prec}, prec)

    # 5. Transcendental: sum t^{n^2}
    trans_sq = Laurent(p, {n * n: 1 for n in range(1, 9) if n * n < prec}, prec)

    suite = [
        ("rat 1/(1+t+t^3)", rat),
        ("alg AS sum t^{2^k}", as_alg),
        ("alg cubic z^3+tz+1", cubic),
        ("trans sum t^{k!}", trans_fact),
        ("trans sum t^{n^2}", trans_sq),
    ]
    ks = [0, 1, 2, 3, 4]
    print(f"  {'Series':20s} | " + " | ".join(f"v(d^[{2**k}])" for k in ks))
    print("  " + "-" * 72)
    for name, f in suite:
        vals = []
        for k in ks:
            df = hasse_schmidt(f, 2 ** k)
            v = df.val() if not df.is_zero() else None
            vals.append(f"{str(v):>8s}")
        print(f"  {name:20s} | " + " | ".join(vals))


def probe_B_kato_rsw_artin_schreier():
    """
    Kato's refined Swan conductor (rsw) for Artin-Schreier characters chi = [a] in K / wp(K):
    In K_0 = F_p((t)), if a in K_0 is Cartier-reduced (no negative exponents divisible by p),
    with v_t(a) = -m < 0 (p \nmid m), then:
      - The Swan conductor is sw(chi) = m.
      - Kato's refined Swan conductor is:
          rsw(chi) = d(a) = -m * c_{-m} * t^{-m} (dt / t)  in  m^{-m} Omega^1_{K_0}(log) / m^{-m+1}
        which is NONZERO precisely because p \nmid m!
    Now consider a rank-1 valuation w_F on a 2-fold or 4-fold F / K_0:
      If a = a_0 + a_1 t + ... has a pole of order p^k * m (p \nmid m), then:
        - Ordinary d(a) = 0 on the p^k-th power part!
        - Hasse-Schmidt partial^{[p^k]}(a) sees the p^k-th power pole:
            partial^{[p^k]}(t^{-p^k m}) = binom(-p^k m, p^k) t^{-p^k m - p^k}
                                        = (-m) * t^{-p^k(m+1)}  (NONZERO mod p since p \nmid m!).
    Let's verify this exact Hasse-Schmidt Swan conductor formula at p = 2, 3!
    """
    print("\n=== PROBE B: Hasse-Schmidt Swan Conductor on p^k-Power Poles (p=2, 3) ===")
    for p in [2, 3]:
        print(f"  --- p = {p} ---")
        for k in [0, 1, 2]:
            for m in [1, 2, 3, 5]:
                if m % p == 0:
                    continue
                exp = -(p ** k) * m
                f = Laurent.monom(p, exp, 1, prec=20)
                df = hasse_schmidt(f, p ** k)
                expected_coeff = (-m) % p
                actual_coeff = df.coeff(exp - p ** k)
                assert actual_coeff == expected_coeff, f"Mismatch: {actual_coeff} != {expected_coeff}"
                print(f"    p={p}, k={k}, m={m}: partial^[{p**k}](t^{exp}) = {actual_coeff} * t^{exp - p**k} (matches -m mod p)")


if __name__ == "__main__":
    probe_A_hasse_schmidt_profiles()
    probe_B_kato_rsw_artin_schreier()
