#!/usr/bin/env python3
"""
Wave 8 Dreamer Exp 02 (Seed 1 — Frontier C Neg):
Mixed Anderson t-Motives & Twisted tau-Modules Over F_p((t)).

Wave 7 proved that pure algebraic-group Lang maps L(g) = g^(p) g^{-1} over F_p
are Frobenius-invariant (L(g^(p)) = L(g)^(p)), killing SL_2 and UT_{D+1}.
Here we break entrywise Frobenius invariance using:
  A. Rank-2 Drinfeld / Anderson operators:
       D_{a,b}(x) = t * x + a * x^p + b * x^{p^2}
     where t is NOT fixed by Frobenius!
  B. Twisted 2x2 tau-modules:
       v^(p) = A(t, y) * v,  e.g. A = [[1, t*y], [y, 1]] or [[t, y], [1, 1]]
     Eliminating v_2 gives a rank-2 Frobenius-linear equation with t-mixing!
  C. Compare H = t^{-p^k} vs S_1, S_2, S_3, S_4 at p=2 (k=2,3) and p=3 (k=1,2).
"""
import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[2] / "Wave7" / "dreamer"))
from laurent_lib import (
    Laurent, rref_mod, nullspace_mod, rank_mod,
    find_roots_laurent, as_pole_class
)


def make_test_series(p, k, prec=40):
    """Standard Wave 5-7 test suite: H, S1, S2, S3_t1, S3_tp, S4."""
    d = p ** k
    H = Laurent.monom(p, -d, 1, prec)
    S1 = Laurent.monom(p, -d + 1, 1, prec)
    S2 = Laurent(p, {-d: 1, -d + 1: 1}, prec)
    S3_t1 = Laurent(p, {-d: 1, -1: 1}, prec)
    S3_tp = Laurent(p, {-d: 1, -p: 1}, prec)
    if p == 2 and k >= 2:
        # S4^(2) = t^{-d} + t^{-d/2} + t^{-d/4}
        S4 = Laurent(p, {-d: 1, -(d // 2): 1, -(d // 4): 1}, prec)
    elif p == 3 and k >= 2:
        S4 = Laurent(p, {-d: 1, -(d // 3): 1}, prec)
    else:
        S4 = Laurent(p, {-d: 1, -1: 1}, prec)
    return {
        "H": H,
        "S1": S1,
        "S2": S2,
        "S3_t1": S3_t1,
        "S3_tp": S3_tp,
        "S4": S4,
    }


def probe_A_anderson_operator_kernel():
    """
    Rank-2 Anderson / Drinfeld operator:
      phi_y(x) = x^{p^2} + y * x^p + t * x = 0  (in K = F_p((t)))
    This is F_p-linear in x, NOT Frobenius-invariant because of the `t * x` term!
    Equivalently, nonzero roots satisfy:
      x^{p^2 - 1} + y * x^{p - 1} + t = 0.
    Also test the inhomogeneous Anderson image:
      dim_Fp ker(phi_y : m^A / m^B -> K / m^C)
    and whether the Newton polygon / root count of x^{p^2 - 1} + y * x^{p - 1} + t = 0
    separates H from S_1..S_4!
    """
    print("=== PROBE A: Rank-2 Anderson Operator x^{p^2} + y*x^p + t*x = 0 ===")
    for p, k in [(2, 2), (2, 3), (3, 1), (3, 2)]:
        d = p ** k
        suite = make_test_series(p, k, prec=48)
        print(f"\n--- p={p}, k={k} (d={d}) ---")
        # Poly P(x) = x^{p^2 - 1} + y * x^{p - 1} + t
        # Substitute u = x^{p - 1}: u^{p + 1} + y * u + t = 0!
        # Let's find all roots u in K of u^{p+1} + y*u + t = 0, then check how many
        # are (p-1)-th powers in K!
        for name, y in suite.items():
            # coeffs[i] is coeff of u^i
            coeffs = [Laurent.zero(p, 48) for _ in range(p + 2)]
            coeffs[0] = Laurent.monom(p, 1, 1, 48)   # t
            coeffs[1] = y                          # y * u
            coeffs[p + 1] = Laurent.monom(p, 0, 1, 48)     # u^{p+1}
            roots_u = find_roots_laurent(coeffs, target_prec=20)
            # Check which nonzero roots u are (p-1)-th powers
            # For p=2: p-1=1, every u is a 1st power!
            # For p=3: p-1=2, u is a square iff 2 | v(u) and leading coeff == 1 (mod 3)
            x_count = 1  # x = 0
            for u in roots_u:
                if u.is_zero():
                    continue
                if p == 2:
                    x_count += 1
                else:
                    vu = u.val()
                    lc = u.coeff(vu)
                    if vu % (p - 1) == 0 and pow(lc, (p - 1) // (p - 1), p) == 1:
                        # Check if lc is a (p-1)-th power in F_p: for p=3, lc == 1
                        if lc == 1:
                            x_count += (p - 1)
            vals = sorted([u.val() for u in roots_u if not u.is_zero()])
            print(f"  {name:6s}: #roots(u)={len(roots_u)}, #ker(phi_y)={x_count}, u_vals={vals}")


def probe_B_twisted_tau_module_inhom():
    """
    Inhomogeneous Anderson / twisted tau-module:
      L_y(x) = x^{p^2} + y * x^p + t^r * x
    Test the F_p-linear map L_y on x in t^{-M} O_K / m^N -> K / O_K (or mod wp(K))!
    Wait: for fixed r, what is the image of L_y(x) mod wp(K)?
    More sharply: consider the coupled 2-variable Anderson-AS system:
      x^p - x = y * u,   u^p - t * u = c
    or the rank-2 twisted tau-module:
      v1^p = v1 + y * v2
      v2^p = t * v1 + v2
    Eliminating v1: from eq1, v2 = (v1^p - v1)/y.
    Actually, simpler: test the finite-dimensional F_p-rank of
      M_y(x) = (y * x^p + t * x) mod wp(K)
    for x in m_K / m_K^{D} across H, S1, S2, S3, S4!
    """
    print("\n=== PROBE B: Twisted tau-Map M_y(x) = (y*x^p + t*x) mod wp(K) on m_K ===")
    for p, k in [(2, 2), (2, 3), (3, 1), (3, 2)]:
        d = p ** k
        suite = make_test_series(p, k, prec=40)
        D = d + 4  # domain x in m_K / m_K^D
        print(f"\n--- p={p}, k={k} (d={d}, D={D}) ---")
        for name, y in suite.items():
            # Basis for x: t^1, t^2, ..., t^{D-1}
            # Compute wp_reduce(y * (t^j)^p + t * t^j)
            # Collect all pole indices appearing
            images = []
            all_keys = set()
            for j in range(1, D):
                xj = Laurent.monom(p, j, 1, 40)
                val_img = y * Laurent.monom(p, j * p, 1, 40) + Laurent.monom(p, j + 1, 1, 40)
                red = dict(as_pole_class(val_img))
                images.append(red)
                all_keys.update(red.keys())
            keys = sorted(all_keys)
            if not keys:
                rk = 0
                null_dim = D - 1
            else:
                mat = [[img.get(kk, 0) for img in images] for kk in keys]
                rk = rank_mod(mat, D - 1, p)
                null_dim = (D - 1) - rk
            print(f"  {name:6s}: rk(M_y mod wp)={rk:2d}, null_dim={null_dim:2d}")


def probe_C_mixed_anderson_kernel_on_Oy():
    """
    What about a MIXED Anderson t-motive with (t - theta)^k?
    Over K = F_p((t)), pick a constant-field or parameter shift:
    e.g., L_{y, r}(x) = x^{p^2} + (y + t^r) * x^p + t * y * x = 0,
    or the Frobenius-twisted Riccati with t-factor:
      v1^p = v1 + y * v2
      v2^p = t^r * y * v1 + v2
    Wait: eliminating v2 = (v1^p - v1)/y gives:
      (v1^{p^2} - v1^p) / y^p - (v1^p - v1) / y = t^r * y * v1
      => v1^{p^2} - (1 + y^{p-1}) v1^p + (y^{p-1} - t^r y^{p+1}) v1 = 0.
    Let's test the F_p-kernel dimension of this exact rank-2 twisted tau-module
    across H, S1, S2, S3, S4 for r = 1, 2, 3!
    """
    print("\n=== PROBE C: Rank-2 Twisted tau-Module v1^p = v1 + y*v2, v2^p = t^r*y*v1 + v2 ===")
    for p, k in [(2, 2), (2, 3), (3, 1)]:
        d = p ** k
        suite = make_test_series(p, k, prec=48)
        for r in [1, 2, 3]:
            print(f"\n--- p={p}, k={k} (d={d}), r={r} ---")
            for name, y in suite.items():
                # Equation for u = v1^{p-1}:
                # u^{p+1} - (1 + y^{p-1}) * u + (y^{p-1} - t^r * y^{p+1}) = 0?
                # Wait: v1^{p^2} / v1 = v1^{p^2 - 1} = u^{p+1},
                # v1^p / v1 = v1^{p-1} = u!
                # YES! It's STILL a degree-(p+1) polynomial in u = v1^{p-1}!
                ypm1 = y
                for _ in range(p - 2):
                    ypm1 = ypm1 * y
                ypp1 = ypm1 * y * y
                tr = Laurent.monom(p, r, 1, 48)
                coeffs = [Laurent.zero(p, 48) for _ in range(p + 2)]
                coeffs[0] = ypm1 - tr * ypp1
                coeffs[1] = Laurent.zero(p, 48) - (Laurent.monom(p, 0, 1, 48) + ypm1)
                coeffs[p + 1] = Laurent.monom(p, 0, 1, 48)
                roots_u = find_roots_laurent(coeffs, target_prec=16)
                vals = sorted([u.val() for u in roots_u if not u.is_zero()])
                print(f"  {name:6s}: #roots(u)={len(roots_u)}, u_vals={vals}")


if __name__ == "__main__":
    probe_A_anderson_operator_kernel()
    probe_B_twisted_tau_module_inhom()
    probe_C_mixed_anderson_kernel_on_Oy()
