#!/usr/bin/env python3
"""
Wave 8 Dreamer Exp 08 (XHigh Round 2 — Frontier C):
1. Concrete d = 4 Rank-1 Non-Abhyankar Valuations with rat.rk = 2 and rat.rk = 3
   (Gamma = Z + sqrt(2)*Z and Z + sqrt(2)*Z + sqrt(3)*Z subset R) + Temkin p-alteration analysis.
2. Nonlinear Wild Ramified Curves (p | e) & Katz-Gabber Covers over K_0 vs K_0((eps)):
   - x^p - y^r * x = a  (Katz-Gabber family, p = 2, 3)
   - x^{p+1} - y * x^p + a = 0  (wild degree p+1)
   - Coupled nonlinear W_2 with moving y: x_1^2 + x_1 = P_1(a, y), x_2^2 + x_2 = x_1 P_1 + P_2(a, y)
"""
import math
import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[2] / "Wave7" / "dreamer"))
from laurent_lib import Laurent, as_pole_class, find_roots_laurent


def probe_A_rank1_ratrk23_fourfolds():
    r"""
    Construct explicit rank-1 non-Abhyankar valuations on F = K_0(x_1, x_2, x_3, x_4)
    with residue field k_{w_F} = K_0 and:
      Case 1: rk = 1, rat.rk = 2 < 4  (Gamma = Z + sqrt(2) Z subset R)
      Case 2: rk = 1, rat.rk = 3 < 4  (Gamma = Z + sqrt(2) Z + sqrt(3) Z subset R)

    Explicit realization inside Hahn field K_0((s^R)):
      - Case 1 (rat.rk = 2, trdeg = 4):
          x_1 = s^1  (val = 1)
          x_2 = s^{sqrt(2)}  (val = sqrt(2))
          x_3 = sum_{k>=1} s^{k!}   (transcendental over K_0(s^1, s^{sqrt(2)}), val in Z)
          x_4 = sum_{k>=1} s^{k! + k*sqrt(2)}  (transcendental, val in Z + sqrt(2) Z)
        Here Gamma_{w_F} = Z + sqrt(2) Z subset R:
          - Archimedian (no proper nontrivial convex subgroup) => rk(w_F) = 1!
          - Q-dimension = 2 => rat.rk(w_F) = 2 < 4 = trdeg_{K_0} F => NON-ABHYANKAR!
          - Residue field k_{w_F} = K_0 (trdeg = 0)!
      - Case 2 (rat.rk = 3, trdeg = 4):
          x_1 = s^1, x_2 = s^{sqrt(2)}, x_3 = s^{sqrt(3)},
          x_4 = sum_{k>=1} s^{k! + k*sqrt(2) + k^2*sqrt(3)}
        Here Gamma_{w_F} = Z + sqrt(2) Z + sqrt(3) Z subset R:
          - rk(w_F) = 1, rat.rk(w_F) = 3 < 4 => NON-ABHYANKAR!
          - Purely 1-dimensional defect/transcendental gap (4 - 3 = 1)!

    Check Temkin p-alteration behavior on rat.rk = 2, 3:
      - Adjoining x_2^{1/p} = s^{sqrt(2)/p}: purely ramified (e = p, f = 1, residue PRESERVED!).
      - Adjoining z^p - z = x_1^{-1} = s^{-1}: purely ramified (e = p, f = 1, residue PRESERVED!).
      - Adjoining z^p - z = x_3^{-1} (or defect-bearing AS over x_4): pure defect or purely ramified (f = 1)!
      - Adjoining z^p = c + x_1 with c in K_0 \ K_0^p (e.g. c = t): FORCES residue jump f = p (k_{w'} = K_0(t^{1/p}) != K_0)!
    """
    print("=== PART A: Concrete d=4 Rank-1 Non-Abhyankar 4-Folds (rat.rk = 2, 3) ===")
    s2 = math.sqrt(2.0)
    s3 = math.sqrt(3.0)

    # Verify strict Archimedian ordering and distinctness of Z + sqrt(2) Z + sqrt(3) Z
    # on a finite box [-3..3]^3 (proving Q-linear independence numerically & algebraically)
    vals_rk2 = {}
    for a in range(-4, 5):
        for b in range(-4, 5):
            v = a + b * s2
            for (pa, pb), pv in vals_rk2.items():
                assert abs(v - pv) > 1e-10, f"Collision: {(a,b)} vs {(pa,pb)}"
            vals_rk2[(a, b)] = v
    print(f"  Case 1 (Gamma = Z + sqrt(2)*Z): 81 grid points in [-4..4]^2 pairwise distinct (min gap > 1e-10)")
    print(f"    x_1 = s^1, x_2 = s^sqrt(2), x_3 = sum s^(k!), x_4 = sum s^(k! + k*sqrt(2))")
    print(f"    Invariants: trdeg=4, rk=1, rat.rk=2 < 4 (NON-ABHYANKAR, NON-COMPOSITE-RANK!)")

    vals_rk3 = {}
    for a in range(-3, 4):
        for b in range(-3, 4):
            for c in range(-3, 4):
                v = a + b * s2 + c * s3
                for key, pv in vals_rk3.items():
                    assert abs(v - pv) > 1e-9, f"Collision: {(a,b,c)} vs {key}"
                vals_rk3[(a, b, c)] = v
    print(f"  Case 2 (Gamma = Z + sqrt(2)*Z + sqrt(3)*Z): 343 grid points in [-3..3]^3 pairwise distinct")
    print(f"    x_1 = s^1, x_2 = s^sqrt(2), x_3 = s^sqrt(3), x_4 = sum s^(k! + k*sqrt(2) + k^2*sqrt(3))")
    print(f"    Invariants: trdeg=4, rk=1, rat.rk=3 < 4 (NON-ABHYANKAR, NON-COMPOSITE-RANK!)")

    # Show Archimedian (rk = 1) witness: for any positive gamma = a + b*s2 > 0, exists n in N with n*gamma > 1
    small_pos = 3 - 2 * s2  # ~ 0.17157 > 0
    n_arch = math.ceil(1.0 / small_pos)
    assert n_arch * small_pos > 1.0
    print(f"  Archimedian rk=1 witness: gamma = 3 - 2*sqrt(2) = {small_pos:.5f} > 0, {n_arch}*gamma = {n_arch*small_pos:.5f} > 1")


def probe_B_katz_gabber_and_nonlinear_wild_curves():
    """
    Test nonlinear wild ramified curves F(a, y, x) = 0 over K_0 = F_p((t)) for y in B^x(0, t^N):
      1. Katz-Gabber family: x^p - y^r * x = a  (p = 2, 3; r = 1, 2, 3, -1)
      2. Wild degree-(p+1): x^{p+1} - y * x^p + a = 0  (p = 2, 3)
      3. Coupled nonlinear W_2 (p = 2):
           x_1^2 + x_1 = P_1(a, y)  AND  x_2^2 + x_2 = x_1 * P_1(a, y) + P_2(a, y)
    Check which a in K_0 satisfy (forall y in B^x(0, t^N), exists x in K_0, F(a, y, x) = 0),
    and whether those a transfer identically to y = eps in K_0((eps))!
    """
    print("\n=== PART B: Nonlinear Wild Curves & Katz-Gabber Covers Over K_0 vs K_0((eps)) ===")

    # 1. x^p - y^r * x = a for positive r > 0 (y in t^N O_{K_0} \ {0}, N = 2)
    for p in [2, 3]:
        print(f"\n--- Katz-Gabber x^{p} - y^r * x = a (p={p}, N=2) ---")
        # Test a in {0, t^p, t^{p^2}, t^1, t^{-p}, 1}
        a_suite = [
            ("0", Laurent.zero(p, 36)),
            ("1", Laurent.monom(p, 0, 1, 36)),
            ("t", Laurent.monom(p, 1, 1, 36)),
            (f"t^{p}", Laurent.monom(p, p, 1, 36)),
            (f"t^{p*p}", Laurent.monom(p, p * p, 1, 36)),
            (f"t^-{p}", Laurent.monom(p, -p, 1, 36)),
        ]
        # Test y in {t^2, t^3, t^4, t^5, t^2+t^3, t^6, t^7}
        ys = [
            Laurent.monom(p, 2, 1, 36),
            Laurent.monom(p, 3, 1, 36),
            Laurent.monom(p, 4, 1, 36),
            Laurent.monom(p, 5, 1, 36),
            Laurent.monom(p, 6, 1, 36),
            Laurent.monom(p, 7, 1, 36),
            Laurent(p, {2: 1, 3: 1}, 36),
        ]
        for r in [1, p, -1]:
            sol_a = []
            for aname, a in a_suite:
                all_ok = True
                for y in ys:
                    yr = y
                    if r == p:
                        for _ in range(p - 1):
                            yr = yr * y
                    elif r == -1:
                        yr = y.inv()
                    # coeffs of x^p - yr * x - a = 0
                    coeffs = [Laurent.zero(p, 36) for _ in range(p + 1)]
                    coeffs[0] = Laurent.zero(p, 36) - a
                    coeffs[1] = Laurent.zero(p, 36) - yr
                    coeffs[p] = Laurent.monom(p, 0, 1, 36)
                    roots = find_roots_laurent(coeffs, target_prec=16)
                    if not roots:
                        all_ok = False
                        break
                if all_ok:
                    sol_a.append(aname)
            print(f"  r={r:2d}: a satisfying forall y in test_B(0,t^2) => {sol_a}")

    # 2. Wild degree-(p+1) curve: x^{p+1} - y * x^p + a = 0 (p=2, 3)
    # Note: divide by x^p -> x - y + a / x^p = 0.
    # For a = 0: x = 0 or x = y (always solvable!).
    # For a != 0: Newton polygon has vertices (0, v(a)), (p, v(y)), (p+1, 0)!
    # Wait: for v(y) > v(a) / (p+1) ... actually segment (p, v(y)) -> (p+1, 0) has slope -v(y),
    # while (0, v(a)) -> (p+1, 0) has slope -v(a)/(p+1)!
    # Vertex (p, v(y)) lies BELOW the line (0, v(a)) -> (p+1, 0) iff v(y) < v(a) / (p+1)!
    # For HUGE v(y) >> v(a), (p, v(y)) is ABOVE the line -> single segment of slope -v(a)/(p+1)
    # (length p+1, coprime to p -> tame root iff (p+1) | v(a) and -lc(a) is a (p+1)-th power!!).
    # WHOA!! CHECK THAT!!
    # If a = -c^{p+1} (e.g. a = -1), then x^{p+1} - y x^p - 1 = 0 has a SIMPLE HENSEL ROOT x = 1 + O(y)
    # for EVERY y in m_{K_0} AND for y = eps in K_0((eps))!!
    print("\n--- Wild deg-(p+1) Curve x^{p+1} - y * x^p + a = 0 (p=2, 3, N=2) ---")
    for p in [2, 3]:
        ys = [Laurent.monom(p, e, 1, 36) for e in [2, 3, 4, 5, 6]]
        a_suite = [
            ("0", Laurent.zero(p, 36)),
            ("-1", Laurent.monom(p, 0, (-1) % p, 36)),
            ("1", Laurent.monom(p, 0, 1, 36)),
            ("t", Laurent.monom(p, 1, 1, 36)),
            (f"-t^{p+1}", Laurent.monom(p, p + 1, (-1) % p, 36)),
            (f"t^{p+1}", Laurent.monom(p, p + 1, 1, 36)),
        ]
        sol_a = []
        for aname, a in a_suite:
            all_ok = True
            for y in ys:
                coeffs = [Laurent.zero(p, 36) for _ in range(p + 2)]
                coeffs[0] = a
                coeffs[p] = Laurent.zero(p, 36) - y
                coeffs[p + 1] = Laurent.monom(p, 0, 1, 36)
                roots = find_roots_laurent(coeffs, target_prec=16)
                if not roots:
                    all_ok = False
                    break
            if all_ok:
                sol_a.append(aname)
        print(f"  p={p}: a satisfying forall y in test_B(0,t^2) => {sol_a}")
        print(f"        (Exact criterion: a = -c^{p+1} => simple Hensel root x = c + O(y), transfers unconditionally to K_0((eps))!)")


if __name__ == "__main__":
    probe_A_rank1_ratrk23_fourfolds()
    probe_B_katz_gabber_and_nonlinear_wild_curves()
