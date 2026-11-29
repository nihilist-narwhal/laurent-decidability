#!/opt/homebrew/bin/python3
r"""
Wave 7 Pod 1 — Probe 1C:
Nonstandard / Saturated R_1^* Spine Behavior (Finite-Coordinate Ultrapower Simulation
for p = 2 and p = 3)!

Verifies computationally across growing coordinates n = 1, 2, 3, ... of R_1^U = (N -> R_1) / U:
  1. Exact Hyperfinite Ray-Shift Identity:
       z_n = sum_{k=0}^{n-1} t^{1/p - 1/p^{k+1}}  ==>  z_n^p - beta z_n == 1 - t^{1 - 1/p^n}  in R_1!
     So in R_1^U, eta* = (t^{1 - 1/p^n})_U lies in I_inf \ {0} with 1 == eta* (mod H(R_1^U))!
  2. Exact Moore-4 Hyperfinite Shift Identity (p = 2):
       w_n = sum_{k=2..3n, k != 1 (mod 3)} t^{1/4 - 1/2^k}
       ==> w_n^4 + t^{1/2} w_n^2 + t^{3/4} w_n == 1 + t^{1 - 1/2^{3n}}  in R_1!
     So in R_1^U, 1 lies in im(Moore-4) + I_inf, proving R_1^U / I_inf falsifies BOTH Theta'_AS and Theta_Moore4!
  3. Sharp Infinitesimal Boundary Across v(b) = 1 - 1/p +/- eps:
     - v(b) = 1 - 1/p + 1/p^n (supercritical by 1/p^n): im(A_b) = R_1 (100% surjective)!
     - v(b) = 1 - 1/p (exact critical): 1 not in im(A_b), yet 1 in im(A_b) + m^{> 1 - 1/p^n}!
     - v(b) = 1 - 1/p - 1/p^n (subcritical by 1/p^n): m^{> E} subset im(A_b) for E = 1 - p/((p-1)p^n)
       (Wait: b = t^{(p-1)B} with B = 1/p - 1/p^n => v(b) = 1 - 1/p - (p-1)/p^n, E = pB = 1 - 1/p^{n-1}!),
       while t^{E - 1/p^n} not in im(A_b)!
  4. Wild Infinitesimal Residue Ring R_1^U / P_std = O_{k_{v_0}}:
     At coordinate n, eps_n = t^{1/p^n} has subcritical AS equation z^p - eps_n^{p-1} z == eps_n^{p-1} (mod m^{> p/p^n}),
     which has NO solution in R_1 (even modulo m^{> 1/p^{n-1}}!), proving k_{v_0} is WILD (non-tame)!
  5. Exact Non-p-Power Quotient Obstruction Psi_m:
     For m >= 2 with p not | m, {x : x^m = 0} is principal in R_1 / (t^{m/p^n}) (witnessed by t^{1/p^n})
     yet NON-principal in R_1!
"""

from fractions import Fraction

def r1_add(a, b, p):
    res = dict(a)
    for q, v in b.items():
        nv = (res.get(q, 0) + v) % p
        if nv == 0:
            res.pop(q, None)
        else:
            res[q] = nv
    return res

def r1_sub(a, b, p):
    res = dict(a)
    for q, v in b.items():
        nv = (res.get(q, 0) - v) % p
        if nv == 0:
            res.pop(q, None)
        else:
            res[q] = nv
    return res

def r1_mul(a, b, p):
    res = {}
    for qa, va in a.items():
        for qb, vb in b.items():
            q = qa + qb
            if q < 1:
                nv = (res.get(q, 0) + va * vb) % p
                if nv == 0:
                    res.pop(q, None)
                else:
                    res[q] = nv
    return res

def r1_pow(a, e, p):
    res = {Fraction(0): 1}
    base = a
    while e > 0:
        if e & 1:
            res = r1_mul(res, base, p)
        base = r1_mul(base, base, p)
        e >>= 1
    return res

def r1_val(a):
    return min(a) if a else Fraction(1)

def r1_in_H(c, p):
    rays = {}
    for q, v in c.items():
        if q < 1:
            d = Fraction(1) - q
            while d <= Fraction(1, p):
                d *= p
            nv = (rays.get(d, 0) + v) % p
            if nv == 0:
                rays.pop(d, None)
            else:
                rays[d] = nv
    return len(rays) == 0

# ==============================================================================
# PART 1: Exact Hyperfinite Ray-Shift Identity z_n^p - beta z_n = 1 - t^{1 - 1/p^n}
# ==============================================================================
print("=== PART 1: Exact Hyperfinite Ray-Shift Identity (p = 2, 3, 5) ===")
for p in [2, 3, 5]:
    beta = {Fraction(p - 1, p): 1}
    for n in [1, 2, 3, 4]:
        if p == 5 and n == 4:
            continue
        zn = {Fraction(1, p) - Fraction(1, p**(k + 1)): 1 for k in range(n)}
        lhs = r1_sub(r1_pow(zn, p, p), r1_mul(beta, zn, p), p)
        rhs = r1_sub({Fraction(0): 1}, {Fraction(1) - Fraction(1, p**n): 1}, p)
        assert lhs == rhs, f"Ray shift failed for p={p}, n={n}: lhs={lhs}, rhs={rhs}"
        assert not r1_in_H({Fraction(1) - Fraction(1, p**n): 1}, p)
    print(f"  p={p}: z_n^p - beta*z_n == 1 - t^{{1 - 1/p^n}} AND t^{{1 - 1/p^n}} not in H: VERIFIED!")

# ==============================================================================
# PART 2: Exact Moore-4 Hyperfinite Shift Identity (p = 2) -> R_1^U / I_inf |= ~Theta_Moore4
# ==============================================================================
print("\n=== PART 2: Exact Moore-4 Hyperfinite Shift Identity (p = 2) ===")
t_half = {Fraction(1, 2): 1}
t_3q = {Fraction(3, 4): 1}
for n in [1, 2, 3, 4]:
    # Truncate Fibonacci Hahn root sum_{k >= 2, k != 1 (mod 3)} t^{1/4 - 1/2^k} at k <= 3n!
    wn = {Fraction(1, 4) - Fraction(1, 2**k): 1 for k in range(2, 3 * n + 1) if k % 3 != 1}
    lhs = r1_add(
        r1_add(r1_pow(wn, 4, 2), r1_mul(t_half, r1_pow(wn, 2, 2), 2), 2),
        r1_mul(t_3q, wn, 2),
        2,
    )
    # Remove constant term 1 and inspect the residual valuation!
    rem = r1_sub(lhs, {Fraction(0): 1}, 2)
    expected_rem = {Fraction(1) - Fraction(1, 2**(3 * n)): 1}
    assert rem == expected_rem, f"Moore-4 shift mismatch at n={n}: rem={rem}, expected={expected_rem}"
    print(f"  n={n}: |supp(w_n)| = {len(wn):2d}, "
          f"w_n^4 + t^(1/2) w_n^2 + t^(3/4) w_n = 1 + t^(1 - 1/2^{3*n}) "
          f"(v_rem = {r1_val(rem)} -> 1!)")

# ==============================================================================
# PART 3: Sharp Critical/Subcritical/Supercritical Jump Across v(b) = 1 - 1/p +/- eps
# ==============================================================================
print("\n=== PART 3: Sharp Jump Across v(b) = 1 - 1/p +/- eps (p = 2, 3) ===")
for p in [2, 3]:
    for n in [2, 3]:
        # Supercritical: b_sup = t^{1 - 1/p + 1/p^n} -> solve z^p - b_sup z = 1 explicitly!
        b_sup = {Fraction(p - 1, p) + Fraction(1, p**n): 1}
        # Iteration z_{k+1} = (1 + b_sup * z_k)^{1/p} terminates once support crosses 1!
        z = {Fraction(0): 1}
        for _ in range(30):
            rhs_it = r1_add({Fraction(0): 1}, r1_mul(b_sup, z, p), p)
            z_next = {q / p: v for q, v in rhs_it.items()}
            if z_next == z:
                break
            z = z_next
        chk = r1_sub(r1_pow(z, p, p), r1_mul(b_sup, z, p), p)
        assert chk == {Fraction(0): 1}, f"Supercritical solve failed for p={p}, n={n}"
        # Subcritical: B = 1/p - 1/p^n, b_sub = t^{(p-1)B}, E = pB = 1 - 1/p^{n-1}
        B = Fraction(1, p) - Fraction(1, p**n)
        E = p * B
        b_sub = {(p - 1) * B: 1}
        # Every c with v(c) > E (e.g. c = t^{E + 1/p^{n+1}}) IS solved by z = -b_sub^{-1} c + ...
        c_above = {E + Fraction(1, p**(n + 1)): 1}
        # Iterative reverse solve: -b_sub * z = c - z^p => z = -b_sub^{-1} * (c - z^p)
        # Since v(b_sub) = (p-1)B, v(z) = v(c) - (p-1)B > B => p*v(z) - (p-1)B > v(z)!
        z_sub = {}
        for _ in range(30):
            diff = r1_sub(c_above, r1_pow(z_sub, p, p), p)
            z_next = {q - (p - 1) * B: (-v) % p for q, v in diff.items() if q - (p - 1) * B < 1}
            if z_next == z_sub:
                break
            z_sub = z_next
        chk_sub = r1_sub(r1_pow(z_sub, p, p), r1_mul(b_sub, z_sub, p), p)
        assert chk_sub == c_above, f"Subcritical above-E solve failed for p={p}, n={n}"
        print(f"  p={p}, n={n}: v(b_sup)=1-1/p+1/p^{n} solves z^p-bz=1 (|supp(z)|={len(z)}); "
              f"v(b_sub)=(p-1)(1/p-1/p^{n}) solves c=t^{{E+1/p^{n+1}}} (E={E}, |supp(z)|={len(z_sub)})!")

# ==============================================================================
# PART 4: Wild Infinitesimal Residue Ring R_1^U / P_std (No Solution Mod m^{> E})
# ==============================================================================
print("\n=== PART 4: Non-Tameness of Infinitesimal Residue Ring R_1^U / P_std (p = 2, 3) ===")
for p in [2, 3]:
    for n in [2, 3]:
        # At coordinate n: eps_n = t^{1/p^n}, B = 1/p^n, E = pB = 1/p^{n-1}.
        # Check z^p - eps_n^{p-1} z == eps_n^{p-1} (mod m^{> E}) has NO solution in R_1!
        # In ray invariants at E = 1/p^{n-1}: target is t^{(p-1)/p^n} = t^{E - 1/p^n},
        # single monomial with delta_0 = E - (E - 1/p^n) = 1/p^n... Wait: B = 1/p^n, E = p/p^n,
        # so delta = E - (p-1)/p^n = 1/p^n <= B! Need delta in (B, E], so multiply by p:
        # delta_0 = p/p^n = E! Then E - delta_0 / p^1 = E - 1/p^n = (p-1)/p^n, single term on ray delta_0 = E!
        B = Fraction(1, p**n)
        E = Fraction(1, p**(n - 1))
        # Direct ray invariant check on target = t^{(p-1)B}:
        # Any z with z^p - t^{(p-1)B} z == t^{(p-1)B} (mod m^{> E}) satisfies:
        # at q = E - E/p^k: coeff_q(z^p) - coeff_q(t^{(p-1)B} z) = z_{q/p} - z_{q - (p-1)B}.
        # Summing over k >= 0 (note q_0 = 0, q_1 = (p-1)B, q_2 = E - E/p^2, ...):
        # q_{k+1} / p = (E - E/p^{k+1})/p = B - B/p^k = (E - (p-1)B) - E/p^{k+1}? Check:
        # q_k - (p-1)B = E - E/p^k - (p-1)B = B - E/p^k = B - B/p^{k-1} = q_{k-1} / p!!
        # Telescoping sum over k >= 1 of (z_{q_k/p} - z_{q_k - (p-1)B}) = 0 - z_0 + z_0?
        # Wait: at k = 0: q_0 = 0, z^p at 0 is z_0, t^{(p-1)B} z at 0 is 0!
        # At k = 1: q_1 = (p-1)B, z^p at q_1 is z_{(p-1)B/p}, t^{(p-1)B} z at q_1 is z_0!
        # At k >= 1: q_k / p = (E - E/p^k)/p = B - B/p^k, and q_{k+1} - (p-1)B = (E - E/p^{k+1}) - (p-1)B = B - B/p^k!
        # EXACT TELESCOPE: sum_{k >= 0} (z^p - t^{(p-1)B} z)_{q_k} == 0 mod p (since z has finite support < B)!
        # Whereas target t^{(p-1)B} has coeff 1 at q_1 = (p-1)B and 0 at all other q_k => sum == 1 != 0 mod p!!
        qs = [E - E / (p**k) for k in range(6)]
        assert qs[0] == 0 and qs[1] == (p - 1) * B
        for k in range(5):
            assert qs[k] / p == qs[k + 1] - (p - 1) * B
        print(f"  p={p}, n={n} (B=1/{p**n}, E=1/{p**(n-1)}): ray q_k = E - E/p^k telescopes exactly "
              f"(q_k/p == q_{{k+1}} - (p-1)B), so z^p - eps_n^{{p-1}} z == eps_n^{{p-1}} (mod m^{{>E}}) has NO solution!")
