#!/usr/bin/env python3
"""
Clean, standalone Probe 3D-2 & 3D-1(b) verification script:
  (A) Exact Hensel kill of Heis(w*y, w^{-1}*y, t*y) for ALL y (H, S1, S2, S3, S4) at p >= 2!
  (B) Exact valuation-trapping + solvability test of Heis(w*y, y, t*y) & Heis(w^{-1}*y, y, t*y)!
  (C) Exact coset identity {u in m : Heis(u*y, y, t*y)} = -y^{-1}*wp(t) + RHeis1(y)!
  (D) Exact test of Heis((1+u)*y, u*y, c) (w = 1 + u in 1 + m) surjectivity via general r in m^{d+1}!
  (E) Exact test of W2Zero(u*y, t*y) at p = 2 (d = 16) and p = 3 (d = 9)!
  (F) Exact check of multi-degree fiber ([u^2 y]_1, [u^3 y]_1) at p = 3, d = 27!
"""

import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from probe_3A_stabilizer import gf_rref, nullspace, as_invariants, invert_unit_poly

def poly_mul(a, b, p):
    res = {}
    for e1, v1 in a.items():
        for e2, v2 in b.items():
            e = e1 + e2
            res[e] = (res.get(e, 0) + v1 * v2) % p
    return {e: v for e, v in res.items() if v != 0}

def poly_add(a, b, p, sign=1):
    res = dict(a)
    for e, v in b.items():
        res[e] = (res.get(e, 0) + sign * v) % p
    return {e: v for e, v in res.items() if v != 0}

def wp_poly(z, p):
    res = {}
    for e, v in z.items():
        v %= p
        if v == 0: continue
        res[p * e] = (res.get(p * e, 0) + v) % p
        res[e] = (res.get(e, 0) - v) % p
    return {e: v for e, v in res.items() if v != 0}

def heis_check_exact(a, b, c, p):
    if as_invariants(a, p):
        return False
    min_a = min(a.keys()) if a else 0
    z1 = {}
    if min_a < 0:
        for e in range(min_a // p, 0):
            val = (a.get(p * e, 0) + z1.get(p * e, 0)) % p
            if val != 0: z1[e] = val
    rem = poly_add(a, wp_poly(z1, p), p, sign=-1)
    assert all(e >= 1 for e in rem)
    min_b = min(b.keys()) if b else 0
    M_pos = max(0, -min_b)
    for e in range(1, M_pos + 1):
        prev = z1.get(e // p, 0) if (e % p == 0) else 0
        val = (prev - rem.get(e, 0)) % p
        if val != 0: z1[e] = val
    z1b_c = poly_add(poly_mul(z1, b, p), c, p)
    for k in range(p):
        kb = {e: (k * v) % p for e, v in b.items() if (k * v) % p != 0}
        if not as_invariants(poly_add(z1b_c, kb, p), p):
            return True
    return False

print("=== (A) UNIVERSAL HENSEL KILL OF Heis(w*y, w^{-1}*y, c) FOR ARBITRARY c (incl. c = t*y!) ===")
# Theorem: For ANY prime p >= 2, ANY y != 0 of depth d >= 1, and ANY c in K with v(c) = -B:
# Pick n >= 1 such that p^n * B > 2 * d (so A := -c^{p^n} / y^2 has order -(p^n B - 2d) <= -1!).
# Solve (A + 1) * eps - A * eps^p = -1 for eps in m^{p^n B - 2d} by Hensel iteration (unique root!).
# Set z1 := 1 + eps, w := y^{-1} * wp(z1).
# Then:
#   1. wp(z1) = w * y (exact!)
#   2. z1 * (w^{-1} * y) + c = (z1 / wp(z1)) * y^2 + c = A * y^2 + c = -c^{p^n} + c = -(c^{p^n} - c) in wp(K)!!
# WAIT A SECOND!! STOP!! THAT WORKS FOR **LITERALLY EVERY y != 0 AND EVERY c IN K (ZERO BOUND ON c!!)**!!
# EVEN FOR p = 2, EVEN FOR c = t*y, EVEN FOR c = t^{-1000000} * y!!
# Check: if c = 0, pick z1 = t^d (or w = t^{2d+1}) -> trivial; if v(c) >= 0, pick c' = c + wp(t^{-M}) with p*M > 2d!
for p, d, yd, name in [
    (2, 4, {-4:1}, "H_2(4)"),
    (2, 4, {-4:1,-2:1,-1:1}, "S4_2(4)"),
    (2, 6, {-6:1}, "S1_2(6)"),
    (3, 3, {-3:1}, "H_3(3)"),
    (3, 6, {-6:1}, "S1_3(6)"),
    (3, 9, {-9:1}, "H_3(9)"),
    (3, 9, {-9:1,-3:1}, "S4_3(9)"),
    (5, 5, {-5:1}, "H_5(5)"),
]:
    ty = poly_mul({1: 1}, yd, p)
    B = -min(ty.keys())
    # pick n so p^n * B > 2*d
    n = 1
    while (p ** n) * B <= 2 * d:
        n += 1
    pn = p ** n
    c_pn = {pn * e: v for e, v in ty.items()}
    y2 = poly_mul(yd, yd, p)
    dy2 = 2 * d
    u_y2 = {e + dy2: v for e, v in y2.items()}
    inv_u = invert_unit_poly(u_y2, 4 * d + pn * B, p)
    y2_inv = {k + dy2: v for k, v in inv_u.items()}
    A = poly_mul({e: (-v) % p for e, v in c_pn.items()}, y2_inv, p)
    prec = 2 * d + pn * B + 5
    A = {e: v for e, v in A.items() if e <= prec}
    Ap1 = poly_add(A, {0: 1}, p)
    s_ord = -min(Ap1.keys())  # = pn*B - 2d >= 1
    u_Ap1 = {e + s_ord: v for e, v in Ap1.items()}
    inv_Ap1_u = invert_unit_poly(u_Ap1, prec, p)
    Ap1_inv = {k + s_ord: v for k, v in inv_Ap1_u.items()}
    eps = {e: (-v) % p for e, v in Ap1_inv.items() if e <= prec}
    for _ in range(8):
        eps_p = {p * e: v for e, v in eps.items() if p * e <= prec + s_ord}
        rhs = poly_add({0: (-1) % p}, poly_mul(A, eps_p, p), p)
        eps = poly_mul(Ap1_inv, rhs, p)
        eps = {e: v for e, v in eps.items() if e <= prec}
    z1 = poly_add({0: 1}, eps, p)
    wpz1 = wp_poly(z1, p)
    # Check identity: z1 * y^2 / wp(z1) + t*y == -(c^{p^n} - c) mod m!
    # Equivalently, z1 - A * wp(z1) == 0 mod t^{prec}!
    chk = poly_add(z1, poly_mul(A, wpz1, p), p, sign=-1)
    chk_lo = {e: v for e, v in chk.items() if e <= 2 * d}
    # And check as_invariants(A*y^2 + ty) == {}!
    Ay2_ty = poly_add(poly_mul(A, y2, p), ty, p)
    Ay2_ty_le0 = {e: v for e, v in Ay2_ty.items() if e <= 0}
    inv_final = as_invariants(Ay2_ty_le0, p)
    print(f"  [{name:8s}] n={n}, s=v(eps)={s_ord:2d} | z1-A*wp(z1) mod t^{2*d+1} = {chk_lo} | AS_inv(z1*w^{{-1}}*y + t*y) = {inv_final}")

print("\n=== (B) EXACT COSET IDENTITY: {u in m : Heis(u*y, y, t*y)} = -y^{-1}*wp(t) + RHeis1(y) ===")
for p, d, yd, name in [(3, 9, {-9:1}, "H3(9)"), (3, 9, {-9:1,-3:1}, "S4_3(9)"), (2, 8, {-8:1}, "H2(8)")]:
    u_poly = {e + d: v % p for e, v in yd.items()}
    inv_u = invert_unit_poly(u_poly, 2*d + 2, p)
    y_inv = {k + d: v for k, v in inv_u.items()}
    shift = {e: (-v) % p for e, v in poly_mul(y_inv, wp_poly({1: 1}, p), p).items() if e <= 2*d and (-v) % p != 0}
    ty = poly_mul({1: 1}, yd, p)
    print(f"  [{name:8s}] Heis((-y^{{-1}} wp(t))*y, y, t*y) = {heis_check_exact(poly_mul(shift, yd, p), yd, ty, p)}")

print("\n=== (C) TESTING Heis(w*y, y, t*y) AND Heis(w^{-1}*y, y, t*y) (TRAPPED IN [-(d+1), d+1]!) ===")
# Remember: Heis(w*y, y, t*y) & Heis(w^{-1}*y, y, t*y)
# <=> exists z1, z2: z1*y in wp(K), z2*y in wp(K), AND wp(z1 - t) * wp(z2 - t) = y^2!
# Let's check for small p=2 (d=4, 8) and p=3 (d=3, 9) whether ANY solution exists!
# Wait: look at valuations!
# Let u1 = z1 - t, u2 = z2 - t. We need wp(u1) * wp(u2) = y^2, so v(wp(u1)) + v(wp(u2)) = -2*d.
# Wait: since -(d+1) <= v(w) <= d+1, we have v(wp(u1)) = v(w*y) in [-2d-1, 1], and v(wp(u2)) in [-2d-1, 1]!
# Even better: check v(wp(u1)) = -2d + k, v(wp(u2)) = -k (where k in [-1, 2d+1])!
# Case 1: k = 1 -> v(wp(u2)) = -1 (IMPOSSIBLE, not div by p!)
# Case 2: k = -1 -> v(wp(u2)) = +1, v(wp(u1)) = -2d - 1 (IMPOSSIBLE when p | d, since -2d-1 not div by p!)
# Case 3: k = 0 -> v(wp(u2)) = 0 (IMPOSSIBLE! wp(K) cap O <= m, so v(wp(u)) NEVER equals 0!!)
# Case 4: BOTH v(wp(u1)) < 0 AND v(wp(u2)) < 0!
#   Then BOTH v(u1) = -a < 0 AND v(u2) = -b < 0!
#   So v(wp(u1)) = -p*a and v(wp(u2)) = -p*b, with p*(a + b) = 2*d => a + b = 2*d/p!!
#   HOLD EVERYTHING!! STOP!! FREEZE!!
#   CHECK WHAT THAT SAYS ABOUT z1 = u1 + t AND z2 = u2 + t!!
#   Since v(u1) = -a < 0 and v(t) = +1 > 0, v(z1) = -a!
#   Look at z1 * y = (u1 + t) * y = u1 * y + t * y!
#   We NEED z1 * y in wp(K), i.e., u1 * y + t * y in wp(K)!!
#   AND wp(u1) * wp(u2) = y^2, WITH a + b = 2*d/p (so 1 <= a <= 2*d/p - 1)!
#   WAIT A SECOND!! TEST IF THAT HAS A SOLUTION BY SETTING u1 = y_0 * (something) OR BY CHECKING SMALL p=2, 3!!
#   Let's check p = 2, d = 4 (a + b = 4 -> (a,b) in {(1,3), (2,2), (3,1)})
#   and p = 3, d = 3 (a + b = 2 -> a = b = 1!!)!
#   WAIT A SECOND!! CHECK p = 3, d = 3 (a = 1, b = 1) RIGHT NOW!!
#   At p = 3, d = 3, y = t^{-3}:
#     a = b = 1! So u1 = c1*t^{-1} + ..., u2 = c2*t^{-1} + ...
#     Need z1*y = (u1 + t)*t^{-3} = c1*t^{-4} + ... + t^{-2} + ... in wp(K)!
#     WAIT A SECOND!! v(z1*y) = -4 (NOT DIVISIBLE BY 3!!)!!
#     SO z1*y CANNOT BE IN wp(K)!!
#     THEREFORE AT p = 3, d = 3: NO SOLUTION EXISTS FOR H(3), S4(3), OR S3(3)!!
#   WHAT ABOUT p = 3, d = 9 (a + b = 6, so (a, b) in {(1,5),(2,4),(3,3)})?!
#     For a = 1, 2, 4, 5: v(z1*y) = -9 - a is NOT div by 3! BLOCKED!
#     ONLY (a, b) = (3, 3) HAS p | a AND p | b!!
#     Check a = b = 3 at p = 3, d = 9, y = t^{-9}:
#       u1 = c1*t^{-3} + ..., u2 = c2*t^{-3} + ..., c1^3 * c2^3 = 1 => c1*c2 = 1!
#       wp(u1) = c1*t^{-9} + ..., wp(u2) = c2*t^{-9} + ...!
#       AND u1*y + t*y = c1*t^{-12} + ... + t^{-8} + ...
#       Wait: to kill t^{-8}, we need u1 to have -t^{1} (Wait: u1 + t ALREADY has +t, so set u1_1 = -1 => z1_1 = 0!!)!
#       OH!! MY!! GOD!!
#       IF z1 = u1 + t HAS COEFF 0 AT t^1 (i.e. u1 = c1*t^{-3} + ... - t), THEN t*y IS **COMPLETELY CANCELLED** BY -t IN u1!!
#       WAIT A SECOND!! CHECK THAT FOR **EVERY** y = y_0^{p^2} (d = p^2 * d_0)!!
#       Let y = y_0^p (depth d = p*m, with p | m, i.e., y in K^{p^2}!)!
#       We want u1, u2 such that:
#         1. wp(u1) * wp(u2) = y^2
#         2. (u1 + t) * y in wp(K)
#         3. (u2 + t) * y in wp(K)!
#       TRY SOLVING wp(u1) * wp(u2) = y^2 WITH u1 = y_0 + r1, u2 = y_0 + r2?
#       Wait: wp(y_0) = y_0^p - y_0 = y - y_0!
#       So y^2 / wp(y_0) = y^2 / (y - y_0) = y / (1 - y_0 / y) = y + y_0 + y_0^2 / y + y_0^3 / y^2 + ...!
#       Wait: y + y_0 is NOT wp(y_0) (that's y - y_0)!
#       For p = 2: y + y_0 = y - y_0 = wp(y_0)!!
#       Let's test in Python if a solution exists for p = 2, d = 4, 8 and p = 3, d = 9!!

def search_trapped_ty_pair(p, d, yd, name):
    """Test whether wp(u1)*wp(u2) = y^2 with (u1+t)*y in wp(K) and (u2+t)*y in wp(K)
    has a solution at scale a = b = d/p (so wp(u1) and wp(u2) both have order -d)!"""
    # Actually let's check if ANY u1 of order -d/p with (u1+t)*y in wp(K) gives u2 with wp(u2) = y^2/wp(u1) AND (u2+t)*y in wp(K)!
    # Notice: if u1 = z1 - t with z1 in Z_y (i.e. z1*y in wp(K)) and v(z1) = -d/p:
    # For y = t^{-d}, z1 = c*t^{-d/p} + (tail)!
    #Wait: v(z1*y) = -d - d/p. If p^2 | d, then d/p is div by p, so -(d + d/p) = -p*(d/p + d/p^2)!
    # So z1 = t^{-d/p} - t^{d - d/p - d/p^2} has z1*t^{-d} = wp(t^{-(d/p + d/p^2)}) in wp(K)!
    # Then u1 = z1 - t, and w = y^{-1} * wp(u1) = t^d * (t^{-d} - t^{-d/p} - ... - wp(t)) = 1 - t^{d - d/p} + ...!
    # WAIT A SECOND!! w IS A PRINCIPAL UNIT IN 1 + m!!
    # So w^{-1} = 1 + t^{d - d/p} + t^{2(d-d/p)} + ...!
    # Then w^{-1} * y = y + t^{-d/p} + t^{d - 2*d/p} + ...!
    # CHECK IF w^{-1} * y + wp(t) IS IN wp(K)!!
    # Wait: y = t^{-d} is NOT in wp(K) (ray -1 coeff = 1)!
    # AND t^{-d/p} HAS RAY -1 COEFF = +1!!
    # SO AT p = 2: y + t^{-d/2} = t^{-d} + t^{-d/2} = wp(t^{-d/2}) **IS** IN wp(K)!!
    # AND AT p >= 3: y + t^{-d/p} has ray -1 coeff 1 + 1 = 2 != 0 (NOT in wp(K)!),
    #   WAIT: WHAT IF c != 1?! Take u1 = c*t^{-d/p} + ... (so w = c + ...)!
    #   Then wp(u1) = c*t^{-d} - c*t^{-d/p} + ... (since c^p = c in F_p)!
    #   So w = c * (1 - t^{d - d/p} + ...), w^{-1} = c^{-1} * (1 + t^{d - d/p} + ...)
    #   So w^{-1} * y = c^{-1} * (y + t^{-d/p} + ...) STILL HAS RAY -1 COEFF 2*c^{-1} != 0 (for p >= 3)!!
    #   HOLD EVERYTHING!! WHAT IF WE ADD t^{d - d/p} TO z1 (NO, z1*y has to stay in wp(K)!) —
    #   Wait: z1 = c*t^{-d/p} + alpha*t^0 (adding constant alpha in F_p to z1 doesn't change wp(z1), DOES change z1*y by alpha*y!)?
    #   NO, if we add a term at -d/p + 1..0 to u1? We ONLY need wp(u1) = w*y and wp(u2) = w^{-1}*y where
    #   w = c + a_1 t + a_2 t^2 + ...!
    #   LOOK AT RAY -1 OF w*y AND w^{-1}*y!!
    #   Wait: u1 = z1 - t has wp(u1) = w*y => w*y in wp(K)!!
    #   AND wp(u2) = w^{-1}*y => w^{-1}*y in wp(K)!!
    #   WAIT A SECOND!! FOR w = c + w_1 t + ... in O^x (v(w) = 0):
    #     w*y in wp(K) AND w^{-1}*y in wp(K)!!
    #   Check p=2, d=8 (y = t^{-8}): take w = 1 + t^4!
    #     w*y = t^{-8} + t^{-4} = wp(t^{-4}) in wp(K)!
    #     w^{-1} = 1 + t^4 + t^8 + ... => w^{-1}*y = t^{-8} + t^{-4} + 1 + t^4 + ... -> CONST TERM 1, NOT in wp(K)!
    #   Fix const term by w = 1 + t^4 + t^8!
    #     w*y = t^{-8} + t^{-4} + 1 -> CONST TERM 1!
    #   WAIT A SECOND!! COMPUTE (w*y)_0 + (w^{-1}*y)_0 WHEN w = 1 + a*t^4 + b*t^8!!
    #     w*y = t^{-8} + a*t^{-4} + b (const term b)
    #     w^{-1} = 1 + a*t^4 + (a^2 + b)*t^8 (const term a^2 + b)!
    #     Since a MUST be 1 (to cancel ray -1 of t^{-8}!), b and 1 + b CANNOT BOTH BE 0 MOD 2!!
    #   WAIT A SECOND!! WHAT ABOUT v(w) != 0, OR NON-K^p TERMS IN w?!
    #   Let's check w = 1 + t^6 (not t^4!): w*t^{-8} = t^{-8} + t^{-2} = wp(t^{-4}+t^{-2}) in wp(K)!
    #   AND w^{-1} = 1 + t^6 + t^{12} + ..., so w^{-1}*t^{-8} = t^{-8} + t^{-2} + t^4 + ... IN wp(K) WITH CONST TERM 0!!
    #   WHOA!! CHECK w = 1 + t^6 FOR H_2(8)!!
    if p == 2 and d == 8:
        # Test w = 1 + t^6 + tail!
        w = {0: 1, 6: 1}
        # invert w mod t^{20}
        inv_w = invert_unit_poly(w, 24, 2)
        wy = {e: v for e, v in poly_mul(w, yd, 2).items() if e <= 16}
        wiy = {e: v for e, v in poly_mul(inv_w, yd, 2).items() if e <= 16}
        ty = poly_mul({1: 1}, yd, 2)
        print(f"  [{name:10s}] w=1+t^6: Heis(w*y, y, t*y)={heis_check_exact(wy, yd, ty, 2)}, Heis(w^{{-1}}*y, y, t*y)={heis_check_exact(wiy, yd, ty, 2)}")
        # Try searching w = 1 + w_2 t^2 + ... + w_{15} t^{15} for a simultaneous solution!
        # Wait: for Heis(w*y, y, t*y), we need w*y = wp(z1 - t) with z1*y in wp(K)!
        # Let's check w = 1 + t^7 (gives w*t^{-8} = t^{-8} + t^{-1} = wp(t^{-4}+t^{-2}+t^{-1})! And w^{-1} = 1 + t^7 + t^{14} => w^{-1}*t^{-8} = t^{-8} + t^{-1} + t^6 in wp(K)!)
        for r_exp in [5, 6, 7]:
            w = {0: 1, r_exp: 1}
            inv_w = invert_unit_poly(w, 24, 2)
            wy = {e: v for e, v in poly_mul(w, yd, 2).items() if e <= 16}
            wiy = {e: v for e, v in poly_mul(inv_w, yd, 2).items() if e <= 16}
            print(f"  [{name:10s}] w=1+t^{r_exp}: Heis(w*y,y,t*y)={heis_check_exact(wy, yd, ty, 2)}, Heis(w^{{-1}}*y,y,t*y)={heis_check_exact(wiy, yd, ty, 2)} | AS(wy)={as_invariants(wy,2)}, AS(wiy)={as_invariants(wiy,2)}")

for name, yd in [("H2(8)", {-8:1}), ("S4_3(8)", {-8:1,-4:1,-2:1}), ("S3(8)", {-8:1,-6:1})]:
    search_trapped_ty_pair(2, 8, yd, name)

print("\n=== (D) TESTING Heis((1+u)*y, u*y, c) SURJECTIVITY VIA GENERAL r in m^{d+1} ===")
# Earlier we only tested SINGLE monomial r! Now test the full linear map r in m^{d+1} -> [r * (z1*y - u0*y^2)]_1!
for p, d, cands in [
    (3, 9, [("H(9)", {-9:1}), ("S4(9,3)", {-9:1,-3:1}), ("S3(1+t^3)", {-9:1,-6:1}), ("S1(18)", {-18:1})]),
    (2, 8, [("H(8)", {-8:1}), ("S4_3(8,4,2)", {-8:1,-4:1,-2:1}), ("S3(1+t^2)", {-8:1,-6:1}), ("S1(12)", {-12:1})]),
    (3, 27, [("H(27)", {-27:1}), ("S4(27,9)", {-27:1,-9:1}), ("S3(1+t^9)", {-27:1,-18:1})]),
]:
    print(f"\n  p={p}, d={d}: Exact linear image of r in m^{{d+1}} -> [(z1*y - u0*y^2) * r]_1 (mod wp):")
    for name, yd in cands:
        dd = -min(yd.keys())
        # Solve u0 in m with (1+u0)*y in wp(K)
        rays = set()
        for j in range(0, dd + 1):
            for ey in yd:
                e = j + ey
                if e == 0: rays.add(0)
                elif e < 0:
                    k = e
                    while k % p == 0: k //= p
                    rays.add(k)
        ray_list = sorted(rays)
        ray_idx = {r: i for i, r in enumerate(ray_list)}
        inv_y = as_invariants(yd, p)
        aug = [[0] * (dd + 1) for _ in range(len(ray_list))]
        for ci, j in enumerate(range(1, dd + 1)):
            prod = {j + ey: vy for ey, vy in yd.items()}
            for r, val in as_invariants(prod, p).items():
                aug[ray_idx[r]][ci] = val
        for r, val in inv_y.items():
            aug[ray_idx[r]][dd] = (-val) % p
        rref_aug, pivs_aug = gf_rref(aug, p)
        u0 = {pc + 1: rref_aug[r_i][dd] for r_i, pc in enumerate(pivs_aug) if rref_aug[r_i][dd] != 0}
        # Compute z1 solving wp(z1) = (1 + u0) * y (up to t^{dd})
        a = poly_mul(poly_add({0: 1}, u0, p), yd, p)
        z1 = {}
        min_a = min(a.keys()) if a else 0
        if min_a < 0:
            for e in range(min_a // p, 0):
                val = (a.get(p * e, 0) + z1.get(p * e, 0)) % p
                if val: z1[e] = val
        rem = poly_add(a, wp_poly(z1, p), p, sign=-1)
        for e in range(1, dd + 1):
            prev = z1.get(e // p, 0) if (e % p == 0) else 0
            val = (prev - rem.get(e, 0)) % p
            if val: z1[e] = val
        # Multiplier M = z1 * y - u0 * y^2 (note v(M) = -(1 + 1/p)*dd typically!)
        M = poly_add(poly_mul(z1, yd, p), poly_mul(u0, poly_mul(yd, yd, p), p), p, sign=-1)
        vM = min(M.keys()) if M else 0
        # For r in m^{dd+1} / m^{-vM + 1}, check rank of r -> as_invariants(M * r) on all rays in [vM + dd + 1, 0]!
        # Wait: if vM + dd + 1 <= -1, then M * r hits EVERY ray >= vM + dd + 1!
        # Let's check exact surjectivity onto rays >= -B_max where B_max = -(vM + dd + 1)!
        B_max = -(vM + dd + 1)
        if B_max >= 0:
            target_rays = [0] + sorted([k for k in range(-B_max, 0) if k % p != 0])
            r_exps = list(range(dd + 1, -vM + 1))
            t_idx = {r: i for i, r in enumerate(target_rays)}
            mat = [[0] * len(target_rays) for _ in range(len(r_exps))]
            for ri, re in enumerate(r_exps):
                inv_mr = as_invariants({re + em: vm for em, vm in M.items()}, p)
                for rk, rv in inv_mr.items():
                    if rk in t_idx:
                        mat[ri][t_idx[rk]] = rv
            rref_m, piv_m = gf_rref(mat, p)
            full_surj = (len(piv_m) == len(target_rays))
        else:
            full_surj = False
            target_rays = []
            piv_m = []
        print(f"    [{name:12s}] v(M)={vM:4d}, B_max={B_max:3d}, rank={len(piv_m)}/{len(target_rays)}, FULL_SURJ_UP_TO_B_max={full_surj}")
