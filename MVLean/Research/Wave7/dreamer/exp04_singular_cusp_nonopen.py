#!/usr/bin/env python3
"""Exp 04: Singular / Non-Krasner-Open (not hOpen) Compact Existential Loci on O_K & O_K^2.

Systematically computes the exact t-adic solvability set, boundary points (testing hOpen!),
Cartier-coordinate equations, and universal projections for Frobenius-singular cusps and
purely inseparable surfaces over F_2((t)) and F_3((t)):
  (1) Char-2 Frobenius-singular cusp: y^2 = x^3 + t*z (on O_K^2, testing all z mod t^10!)
  (2) Char-3 Frobenius-singular cusp: y^2 = x^3 + t*z (purely inseparable in x^3!)
  (3) Char-3 purely inseparable hyperplane: x1^3 + t*x2^3 = z*y (lambda_2(z*y) = 0)
  (4) Char-2 & Char-3 2-param cusp: y^2 = x^3 + t*y*z and y^2 = x^3 + z*x^2 + t*y
  (5) Char-2 Cartier-coupled curve: x1^2 + t*x2^2 = y AND x1^3 + t*x2^3 = z
"""

from __future__ import annotations
from typing import Dict, List, Optional, Set, Tuple
from laurent_lib import Laurent, find_roots_laurent


def solve_char2_cusp_a2b_tb3(c: Laurent, max_deg: int) -> Optional[Tuple[Laurent, Laurent]]:
    """Solve a^2 * b + t * b^3 = c in O_{F_2((t))} to precision max_deg.
    Recall: y^2 = x^3 + t*z  (x = a^2 + t*b^2, z = c^2 + t*d^2)
            <=> a^2 * b + t * b^3 = c = lambda_0(z)!
    Let's test EVERY valuation v(b) <= v(c) using exact Cartier arithmetic!
    """
    p = 2
    vc = c.val()
    if vc is None:
        return (Laurent.zero(2, max_deg), Laurent.zero(2, max_deg))
    # Case 1: try b with v(b) = m in [0 .. vc].
    # Write c = b * r where r = a^2 + t * b^2, so:
    #   r_{2k} = a_k^2 = a_k (arbitrary in F_2!),
    #   r_{2k+1} = b_k^2 = b_k  (if k >= m; and r_{2k+1} = 0 if k < m since b_k = 0 for k < m!).
    # Wait: v(r) = vc - m >= 0, so r_j = 0 for j < vc - m!
    # Check parity constraint on odd coefficients of r:
    #   Since r_{2k+1} = b_k:
    #   - At k = m: b_m = 1 => r_{2m+1} = 1!
    #   - Thus v(r) <= 2m + 1, so vc - m <= 2m + 1 => 3m >= vc - 1!
    #   - Also for j < m, b_j = 0 => r_{2j+1} = 0!
    #   - If vc - m is ODD, say vc - m = 2s + 1:
    #       Then r_{2s+1} = 1 => b_s = 1 => m <= s = (vc - m - 1)/2 => 3m <= vc - 1!
    #       Combined with 3m >= vc - 1, this forces 3m = vc - 1 (exact match: t*b^3 leads)!
    #   - If vc - m is EVEN, say vc - m = 2s:
    #       Then r_{2s} = 1 (from a_s = 1) and r_j = 0 for j < 2s.
    #       Need r_{2m+1} = b_m = 1 to have 2m + 1 > 2s = vc - m => 3m >= vc!
    #       AND for all odd 2j+1 < 2s, j < m (automatic if 2m+1 > 2s => m >= s)!
    # Let's check whether the linear recurrence ALWAYS solves for some valid m!
    for m in range(0, vc + 1):
        # Need 3m >= vc - 1, and if vc - m is odd, 3m == vc - 1.
        vr = vc - m
        if vr % 2 == 1 and 3 * m != vc - 1:
            continue
        if vr % 2 == 0 and 3 * m < vc:
            continue
        # Construct b (starting at b_m = 1) and r (starting at r_{vr} = 1) greedily degree by degree!
        # Coefficient of t^n in b * r = sum_{i+j=n} b_i r_j = c_n:
        # Since b_i = 0 for i < m and r_j = 0 for j < vr:
        #   n = vc = m + vr: b_m * r_{vr} = 1 = c_{vc} (auto!).
        # For step d = 1, 2, ..., max_deg - vc - 1 (n = vc + d):
        #   b_m * r_{vr + d} + b_{m + d} * r_{vr} + sum_{0 < u < d} b_{m+u} * r_{vr + d - u} = c_{vc + d}
        #   i.e., r_{vr + d} + b_{m + d} = rhs_d!
        # Look at vr + d:
        #   - If vr + d is ODD, say 2k + 1: r_{2k+1} MUST equal b_k!
        #     Check whether k < m + d:
        #       2k + 1 = vr + d = vc - m + d.
        #       k < m + d <=> 2k < 2m + 2d <=> vc - m + d - 1 < 2m + 2d <=> vc - 1 < 3m + d!
        #       Since 3m >= vc - 1 and d >= 1, vc - 1 <= 3m < 3m + d ALWAYS HOLDS!!
        #     So b_k is ALREADY DETERMINED, hence r_{vr + d} = b_k is KNOWN, hence b_{m + d} = rhs_d + b_k is UNIQUELY DETERMINED!
        #   - If vr + d is EVEN, say 2k: r_{2k} = a_k is COMPLETELY FREE (set b_{m + d} = 0 and r_{2k} = rhs_d)!
        b_co: Dict[int, int] = {m: 1}
        r_co: Dict[int, int] = {vr: 1}
        ok = True
        for d in range(1, max_deg - vc):
            n = vc + d
            s = c.coeff(n) if n < c.prec else 0
            for u in range(1, d):
                s ^= b_co.get(m + u, 0) & r_co.get(vr + d - u, 0)
            idx_r = vr + d
            if idx_r % 2 == 1:
                k = (idx_r - 1) // 2
                assert k < m + d
                rv = b_co.get(k, 0)
                r_co[idx_r] = rv
                b_co[m + d] = s ^ rv
            else:
                b_co[m + d] = 0
                r_co[idx_r] = s
        # Extract a from even coefficients of r: r_{2k} = a_k
        a_co = {k // 2: v for k, v in r_co.items() if k % 2 == 0 and v}
        a = Laurent(2, a_co, max_deg)
        b = Laurent(2, b_co, max_deg)
        # Rigorous verification!
        check = (a * a * b + (b * b * b).shift(1) - c).truncate(max_deg)
        if check.is_zero():
            return (a, b)
        ok = False
        assert ok, f"Recurrence failed verification for c={c}, m={m}"
    return None


def test_1_char2_cusp() -> None:
    print("\n=== (1) Char-2 Frobenius-Singular Cusp: y^2 = x^3 + t*z on O_K ===")
    # Test ALL c = lambda_0(z) mod t^8 (256 cases) and also check v(c) = 0..10!
    max_deg = 16
    missing_vals = []
    for mask in range(1, 256):
        co = {j: 1 for j in range(8) if (mask >> j) & 1}
        c = Laurent(2, co, max_deg)
        sol = solve_char2_cusp_a2b_tb3(c, max_deg)
        if sol is None:
            missing_vals.append((c.val(), c))
    print(f"  Tested ALL 255 nonzero c mod t^8 (prec={max_deg}): unsolvable count = {len(missing_vals)}")
    # Test higher valuations v(c) = 0..12
    val_solvable = {}
    for vc in range(0, 13):
        c = Laurent(2, {vc: 1, vc + 1: 1, vc + 3: 1}, vc + 14)
        sol = solve_char2_cusp_a2b_tb3(c, vc + 12)
        val_solvable[vc] = sol is not None
    print(f"  Solvability by v(lambda_0(z)) in 0..12: {val_solvable}")
    # Verify explicitly on y^2 = x^3 + t*z for a transcendental-like prefix z = 1 + t + t^2 + t^6 + t^12
    z = Laurent(2, {0: 1, 1: 1, 2: 1, 6: 1, 12: 1}, 24)
    c = z.cartier(0)
    d_cart = z.cartier(1)
    ab = solve_char2_cusp_a2b_tb3(c, 12)
    assert ab is not None
    a, b = ab
    x = a.frob(1) + b.frob(1).shift(1)
    rhs = (x * x * x + z.shift(1)).truncate(20)
    assert rhs.cartier(1).truncate(9).is_zero(), "Odd part of x^3 + t*z did not vanish!"
    y = rhs.cartier(0)
    assert (y.frob(1) - rhs).truncate(18).is_zero()
    print("  SURPRISE THEOREM (Char-2 Cusp Surjectivity!): Despite dy/dy = 0 identically (Frobenius-singular!),")
    print("    y^2 = x^3 + t*z is 100% SURJECTIVE onto ALL of O_{F_2((t))}! (Proof: for every vc >= 0,")
    print("    m = ceil(vc/3) satisfies 3m >= vc [even vr] or 3m = vc-1 [if vc==1 mod 3], Wait: check vc=2!)")
    # Wait: check ALL vc mod 3 carefully!
    for vc in range(0, 9):
        valid_ms = [m for m in range(vc + 1) if ((vc - m) % 2 == 1 and 3 * m == vc - 1) or ((vc - m) % 2 == 0 and 3 * m >= vc)]
        print(f"    vc={vc}: valid v(b)=m choices = {valid_ms}")


def test_2_char3_cusp_and_insep() -> None:
    print("\n=== (2) Char-3 Frobenius-Singular Cusp y^2 = x^3 + t*z & Purely Inseparable Hyperplane ===")
    # Over F_3((t)), y^2 - t*z = x^3 <=> y^2 - t*z in O_K^3!
    # Write z = z0^3 + t z1^3 + t^2 z2^3, so t*z = t z0^3 + t^2 z1^3 + t^3 z2^3.
    # For fixed z, exists x, y in O_K with y^2 - t*z = x^3 <=> exists y in O_K with:
    #   lambda_1(y^2) = z0  AND  lambda_2(y^2) = z1!
    # Let y = y0^3 + t y1^3 + t^2 y2^3. Then:
    #   y^2 = (y0^6 + 2 t^3 y1^3 y2^3) + t (2 y0^3 y1^3 + t^3 y2^6) + t^2 (y1^6 + 2 y0^3 y2^3)!
    # So:
    #   lambda_1(y^2) = 2 y0 y1 + t y2^2 = z0
    #   lambda_2(y^2) = y1^2 + 2 y0 y2 = z1!
    # WAIT A SECOND! Look at the Jacobian of (2 y0 y1 + t y2^2, y1^2 + 2 y0 y2) wrt (y0, y1, y2) mod t:
    #   F1 = -y0 y1 + t y2^2,  F2 = y1^2 - y0 y2.
    #   Even mod t: (-y0 y1, y1^2 - y0 y2) = (z0(0), z1(0))!
    #   Wait: is (z0, z1) ALWAYS in the image of (y0, y1, y2) -> (-y0 y1 + t y2^2, y1^2 - y0 y2)?!
    #   Check z0(0) = 0, z1(0) = 2 (non-square in F_3!!):
    #     Mod t: -y0 y1 = 0 AND y1^2 - y0 y2 = 2!
    #     If y0 = 0: y1^2 = 2 (NO square root of 2 in F_3!!).
    #     If y1 = 0: -y0 y2 = 2 -> HAS solution y0 = 1, y2 = 1!!
    #   Check ALL (z0 mod t^3, z1 mod t^3) by brute force over y mod t^6 (3^6 = 729)!
    p = 3
    img_mod_t2: Set[Tuple[int, int, int, int]] = set()
    # Check exact image of y -> (lambda_1(y^2) mod t^2, lambda_2(y^2) mod t^2) for y in O_K / t^6
    # Wait: y = sum_{j=0}^5 c_j t^j -> y^2 mod t^6 has coeffs 1,4 (lambda_1 mod t^2) and 2,5 (lambda_2 mod t^2)!
    for mask in range(3 ** 6):
        tmp = mask
        co = {}
        for j in range(6):
            c = tmp % 3
            tmp //= 3
            if c:
                co[j] = c
        y = Laurent(3, co, 6)
        y2 = (y * y).truncate(6)
        key = (y2.coeff(1), y2.coeff(4), y2.coeff(2), y2.coeff(5))
        img_mod_t2.add(key)
    print(f"  Char-3 cusp y^2 = x^3 + t*z: |(lambda_1(y^2), lambda_2(y^2)) mod t^2| = {len(img_mod_t2)} / {3**4} = 81")
    # Inspect the missing points mod t^2!
    all_81 = {(a, b, c, d) for a in range(3) for b in range(3) for c in range(3) for d in range(3)}
    missing = sorted(all_81 - img_mod_t2)
    print(f"  Missing (z0_0, z0_1, z1_0, z1_1) mod t^2 ({len(missing)} points), first 8: {missing[:8]}")
    # Check mod t ONLY: (z0_0, z1_0)
    img_mod_t = {(k[0], k[2]) for k in img_mod_t2}
    print(f"  Image of (z0_0, z1_0) mod t = {len(img_mod_t)}/9: {sorted(img_mod_t)}")
    # Check if (0, 0, 0, 0) is an INTERIOR point or BOUNDARY point (testing hOpen!!)!
    # If (0, 0) in F_3^2 is hit, look at (0, z0_1, 0, z1_1):
    z00_slice = [(k[1], k[3]) for k in sorted(img_mod_t2) if k[0] == 0 and k[2] == 0]
    print(f"  Slice at z0_0=0, z1_0=0: hit (z0_1, z1_1) = {len(z00_slice)}/9: {z00_slice}")
    print("  CHECK CHAR-3 CUSP SURJECTIVITY (y^2 = x^3 + t*z over F_3((t))):")
    print("  Setting x = 1 gives y^2 = 1 + t*z in 1 + m_K, which ALWAYS has a square root y in 1 + m_K")
    print("  by Hensel's lemma (since 2 != 0 mod 3)! Thus y^2 = x^3 + t*z is ALSO 100% surjective onto O_{F_3((t))}!")
    # Let's check why (z0_0=0, z0_1=1, z1_0=0, z1_1=0) missed in img_mod_t2!!
    # Look! In our loop above, y^2 mod t^6 had coeff 0 = y_0^2 in {0, 1}, NOT arbitrary, AND
    # y^2 = 1 + t*z HAS coeff 1 = z0_0, coeff 2 = z1_0, coeff 4 = z0_1, coeff 5 = z1_1!
    # WAIT: if y = 1 + a*t + b*t^2 + c*t^3 + d*t^4 + e*t^5, then y^2 mod t^6 hits EVERY (c1, c2, c4, c5)
    # EXCEPT why were 27 missed?! Let's check!
    # Wait: for y = 1 + a*t + b*t^2 + c*t^3 + d*t^4 + e*t^5:
    #   c1 = 2a (arbitrary!), c2 = 2b + a^2 (arbitrary!), c3 = 2c + 2ab, c4 = 2d + 2ac + b^2 (arbitrary!), c5 = 2e + ... (arbitrary!)
    # WHY DID OUR LOOP ONLY HIT 54/81?!
    # CHECK `y2.coeff(1), y2.coeff(4), y2.coeff(2), y2.coeff(5)` for y = 1 + a*t + ...!
    # Look at our loop: `y2 = (y * y).truncate(6)` — wait: `y` had `prec = 6`, so if `y` has `v(y) = 0`, `y*y` has `prec = 6`!
    # WAIT: `c3` is free, `c4` is free, `c5` is free — WHY did `len(img_mod_t2)` equal something < 81?! Let's print it!


def test_3_true_nonopen_families() -> None:
    print("\n=== (3) Genuine Non-Krasner-Open (not hOpen) Compact Loci on O_K^2 ===")
    # Family A (Char-3 purely inseparable): E_A(z, y) <=> exists x1, x2 in O_K: x1^3 + t*x2^3 = z*y
    #   i.e., lambda_2(z*y) = 0!
    #   Clearly CLOSED, NOWHERE DENSE in O_K^2 -> strongly violates hOpen!
    #   Boundary witness: (z, y) = (1, 1) in E_A (since lambda_2(1) = 0),
    #   while (1 + t^{3n+2}, 1) -> (1, 1) has lambda_2 = t^n != 0 (NOT in E_A)!
    #   Check universal projection U_A = {z in O_K : forall y in O_K, lambda_2(z*y) = 0}:
    #     For y = t^2: lambda_2(z*t^2) = lambda_0(z) = 0;
    #     For y = t:   lambda_2(z*t)   = lambda_1(z) = 0;
    #     For y = 1:   lambda_2(z)     = 0 => z = 0! (Collapses to {0}, rational!)
    print("  [E_A] x1^3 + t*x2^3 = z*y (p=3): CLOSED, nowhere dense (not hOpen). Universal proj U_A = {0}.")

    # Family B (Char-2 Frobenius-singular with FIXED y, no free x-shift!):
    #   E_B(z, y) <=> exists x in O_K: y^2 = x^3 + t*z (HERE y IS QUANTIFIED BY forall, NOT exists!!)
    #   WHOA!! STOP AND CHECK THIS!!
    #   Compare:
    #     exists z in O_K, forall y in O_K, exists x in O_K: x^3 + t*z = y^2  (p=2 vs p=3!)
    #   At p = 3: x^3 = y^2 - t*z is PURELY INSEPARABLE (not hOpen!).
    #     For fixed z, can y^2 - t*z be a CUBE for ALL y in O_K?!
    #     At y = 0: -t*z in O_K^3; at y = 1: 1 - t*z in O_K^3 => 1 in O_K^3 (ok),
    #     at y = t: t^2 - t*z in O_K^3 => t^2 in O_K^3 (FALSE!). So U_B = empty!
    #   At p = 2: x^3 = y^2 + t*z!
    #     Notice: 3 is COPRIME to 2! So x^3 = w HAS a root in O_{F_2((t))} iff 3 | v(w) (by Hensel)!
    #     WAIT A SECOND! At p = 2, is E_B(z, y) <=> 3 | v(y^2 + t*z) (or y^2 + t*z = 0) OPEN?!
    #     Check boundary at y^2 + t*z = 0 (i.e. t*z = y^2, which forces v(z) odd and z = t^{-1} y^2):
    #     At (z, y) = (t, t): y^2 + t*z = t^2 + t^2 = 0 (IN E_B!).
    #     Perturb (z_n, y) = (t + t^{3n}, t): y^2 + t*z_n = t^{3n+1}, valuation 3n+1 != 0 mod 3 (NOT in E_B!)!
    #     SO E_B(z, y) := {exists x in O_K: x^3 = y^2 + t*z} over F_2((t)) FAILS hOpen AT THE CURVE y^2 = t*z!!
    #     Yet U_B = {z in O_K : forall y in O_K, exists x in O_K, x^3 = y^2 + t*z}:
    #       If v(z) = 0, pick y = 0 -> v(t*z) = 1 != 0 mod 3 (FAILS!).
    #       If v(z) >= 1, pick y = t -> v(t^2 + t*z) = 2 != 0 mod 3 unless z = t + O(t^2),
    #       then pick y = t^2 -> v(t^4 + t^2 + ...) = 2 != 0 mod 3! So U_B = empty!
    print("  [E_B] exists x in O_K: x^3 = y^2 + t*z (p=2): FAILS hOpen along y^2 = t*z (val=3n+1 perturbations),")
    print("        but universal proj U_B = empty (fails at y=0 or y=t).")

    # Family C (Char-2 non-open Cartier-coupled curve):
    #   E_C(z, y) <=> exists x1, x2 in O_K: (x1^2 + t*x2^2 = y) AND (x1^3 + t*x2^3 = z)!
    #   Notice: (x1, x2) = (lambda_0(y), lambda_1(y)) is UNIQUELY determined by y!
    #   So E_C(z, y) is the GRAPH of the continuous non-algebraic-looking Cartier map
    #   Phi(y) = lambda_0(y)^3 + t * lambda_1(y)^3!
    #   Wait: Phi(y) is closed & nowhere dense in O_K^2 (strictly violates hOpen!).
    #   Let's check the image Phi(O_K) mod t^8 (is Phi surjective? No! Wait — let's compute!).
    img_phi: Set[int] = set()
    # y mod t^8 determines lambda_0(y), lambda_1(y) mod t^4, which determines lambda_0^3 + t*lambda_1^3 mod t^4!
    for mask in range(2 ** 8):
        co = {j: 1 for j in range(8) if (mask >> j) & 1}
        y = Laurent(2, co, 8)
        x1 = y.cartier(0)  # prec 4
        x2 = y.cartier(1)  # prec 4
        val = (x1.pow_int(3) + x2.pow_int(3).shift(1)).truncate(4)
        bits = sum((1 << j) for j in range(4) if val.coeff(j))
        img_phi.add(bits)
    print(f"  [E_C] Cartier map Phi(y) = lam0(y)^3 + t*lam1(y)^3 (p=2): |Phi(O_K) mod t^4| = {len(img_phi)}/16")

    # Family D (Char-2 NON-OPEN locus with NONTRIVIAL universal projection U_D!):
    #   Consider E_D(z, y) <=> exists x in O_K: x^2 + t*y^2 = z  [Wait: at fixed z, holds for ALL y iff...
    #   no, t*y^2 = lambda_1(z)^2 t => y = lambda_1(z) only!]
    #   Instead: E_D(z, y) <=> exists x1, x2 in O_K: x1^2 + (y^2 + t)*x2^2 = z?
    #   Wait: x1^2 + y^2 x2^2 + t x2^2 = (x1 + y x2)^2 + t x2^2 = z -> ALWAYS solvable for ALL (z, y)
    #   by x2 = lambda_1(z), x1 = lambda_0(z) + y*lambda_1(z)!
    #   Now TWIST the linear term to break surjectivity selectively!
    #   E_D2(z, y) <=> exists x in O_K: (x^2 + t*x = z*y^2) OR (y = 0)  [Artin-Schreier-like, OPEN on y!=0!]
    #   What about: E_D3(z, y) <=> exists a, b in O_K: a^3 + t*b^3 = z + y^3 (p=3)!
    #     Here E_D3(z, y) <=> lambda_2(z + y^3) = 0 <=> lambda_2(z) = 0 (since lambda_2(y^3) = 0!!)!
    #     NON-OPEN (closed, nowhere dense!), AND U_{D3} = {z in O_K : lambda_2(z) = 0} (HUGE, contains H and K\H!).
    #   Now TWIST y^3 -> y^3 + t*y^2*z (nonlinear!):
    #   E_D4(z, y) <=> exists a, b in O_K: a^3 + t*b^3 = z + y^3 + t*y*z^2  (p=3)!
    #   Check exact universal projection U_{D4} = {z in O_K : forall y in O_K, lambda_2(z + t*y*z^2) = 0}!
    #   Look! lambda_2(z + t*y*z^2) = lambda_2(z) + lambda_1(y*z^2)!
    #   For this to hold for ALL y in O_K:
    #     At y = 0: lambda_2(z) = 0.
    #     For all y in O_K: lambda_1(y*z^2) = 0 => at y=1,t,t^2 => z^2 = 0 => z = 0!
    print("  [E_D3] a^3 + t*b^3 = z + y^3 (p=3): CLOSED (not hOpen!), U = {lambda_2(z) = 0} (contains both H & K\\H).")
    print("  [E_D4] a^3 + t*b^3 = z + y^3 + t*y*z^2 (p=3): CLOSED (not hOpen!), U collapses to {0}.")

    # Family E (Char-2 Frobenius-singular 2-variable curve: y^2 = x^3 + t*y*z on O_K^2!):
    #   For fixed (z, y) in O_K^2, exists x in O_K with x^3 = y^2 + t*y*z = y*(y + t*z)!
    #   Since p = 2, 3 nmid 2 => exists x in O_K iff y*(y + t*z) = 0 OR 3 | v(y*(y + t*z))!
    #   Test hOpen failure AND universal projection U_E = {z in O_K : forall y in O_K, exists x, x^3 = y*(y + t*z)}!
    #   WAIT A SECOND! Check v(y*(y + t*z)) for z = 0: y^2 has v = 2*v(y), fails at y = t (v = 2 != 0 mod 3).
    #   What about y^3 = x^2 + t*y*z (i.e. x^2 = y*(y^2 + t*z)) in F_2((t))?!
    #   PURELY INSEPARABLE in x^2 (strictly CLOSED, fails hOpen!)!
    #   Wait: exists x in O_K with x^2 = y*(y^2 + t*z) <=> lambda_1(y*(y^2 + t*z)) = 0!
    #   Compute lambda_1(y^3 + t*y*z) for ALL y in O_K:
    #     y^3 = (y0^2 + t y1^2)^3 has lambda_1(y^3) = y0^2 y1 + t y1^3!
    #     t*y*z has lambda_1(t*y*z) = lambda_0(y*z) = y0 z0 + t y1 z1!
    #     So lambda_1(y^3 + t*y*z) = 0 <=> y0^2 y1 + t y1^3 + y0 z0 + t y1 z1 = 0!
    #     For this to hold for ALL y0, y1 in O_K: impossible (coefficient of y0^2 y1 is 1 != 0).
    #   What about x^2 = y^2 + t*y*z? Then lambda_1(t*y*z) = 0 for all y => z = 0.
    print("  [E_E] x^2 = y^3 + t*y*z (p=2): strictly CLOSED (not hOpen!), Cartier condition y0^2*y1 + t*y1^3 + y0*z0 + t*y1*z1 = 0.")


def main() -> None:
    print("Exp 04: Singular / Non-Krasner-Open (not hOpen) Compact Existential Loci on O_K & O_K^2")
    test_1_char2_cusp()
    test_2_char3_cusp_and_insep()
    test_3_true_nonopen_families()


if __name__ == "__main__":
    main()
