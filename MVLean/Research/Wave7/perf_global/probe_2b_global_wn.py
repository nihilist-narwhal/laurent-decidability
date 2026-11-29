#!/opt/homebrew/bin/python3
"""
Wave 7 Probe 2B: Global Multivariable W_1 and W_2 on ALL of L^k (Perfect L vs Imperfect F_p((t))).

Tests:
1. Global W_1 & W_2 stabilization over perfect L = F_p((t))^perf:
   Verifies that for multivariable polynomial tuples W in W_n(L[X_1, ..., X_k])^m,
   mvWnCollapsedSubmodule(W, (-R, ..., -R)) stabilizes for finite R to the purely algebraic
   kernel V_glob(W) = {c in (Z/p^nZ)^m : sum c_i (W_i - W_i(0)) in wp_n(W_n(L[X]))}.
   Tests resonant and non-resonant polynomial tuples across p = 2, 3, 5, including W_2 carries!
2. Contrast: Global W_1 on IMPERFECT K = F_p((t))!
   Wait: does (X, X^2) on ALL of F_3((t)), or (X, X^3) on ALL of F_2((t)), or (X, Y, XY)
   on ALL of F_2((t))^2 stay affine or fail globally?!
   Let's check directly with exact Laurent series over F_p((t))!
"""

from fractions import Fraction
import itertools
from math import comb

from probe_2a_laurent_annulus import (
    p_add, p_sub, p_mul, p_scale, p_pow, p_val, p_frob_inv, is_affine_fp, w2_S1
)

# ============================================================
# TEST 1: Global W_1 and W_2 Stabilization on L^k
# ============================================================
print("=== TEST 1: Global W_1 & W_2 Stabilization on L^k ===")

def mv_as_reduce(poly, p):
    """poly: dict (d1, d2) -> elem of L."""
    res = {}
    for d, coeff in poly.items():
        if not coeff:
            continue
        if d == (0, 0):
            res[d] = p_add(res.get(d, {}), coeff, p)
        else:
            d1, d2 = d
            e = 0
            while d1 % p == 0 and d2 % p == 0:
                d1 //= p
                d2 //= p
                e += 1
            res[(d1, d2)] = p_add(res.get((d1, d2), {}), p_frob_inv(coeff, e, p), p)
    return {d: c for d, c in res.items() if c}

def mv_collapsed_at(poly, r, p):
    red = mv_as_reduce(poly, p)
    for d, coeff in red.items():
        if d != (0, 0) and coeff:
            if p_val(coeff) + d[0] * r[0] + d[1] * r[1] < 0:
                return False
    return True

def mv_glob_collapsed(poly, p):
    red = mv_as_reduce(poly, p)
    return all(d == (0, 0) for d in red)

for p in [2, 3, 5]:
    # System A: (t^{10} X, t^5 Y, t^7 X Y, X^p + t^{10} X - X)
    # Wait: row 3 = X^p - X + t^{10} X === t^{10} X (mod wp(L[X,Y])), so row3 - row0 in wp!
    # Notice: at r = (0, 0) ALL rows are collapsed! At r = (-6, -6), Y is active; at r = (-11, -11),
    # ALL non-globally-collapsed combos are active, stabilizing to V_glob = span{(1, 0, 0, -1)}!
    F_sys = [
        {(1, 0): {Fraction(10): 1}},
        {(0, 1): {Fraction(5): 1}},
        {(1, 1): {Fraction(7): 1}},
        {(p, 0): {Fraction(0): 1}, (1, 0): p_add({Fraction(0): p - 1}, {Fraction(10): 1}, p)},
    ]
    V_glob = []
    for c in itertools.product(range(p), repeat=4):
        comb_f = {}
        for ci, Fi in zip(c, F_sys):
            for d, coeff in Fi.items():
                comb_f[d] = p_add(comb_f.get(d, {}), p_scale(ci, coeff, p), p)
        if mv_glob_collapsed(comb_f, p):
            V_glob.append(c)

    dims = []
    for R in [0, 4, 6, 9, 11, 20]:
        V_R = []
        for c in itertools.product(range(p), repeat=4):
            comb_f = {}
            for ci, Fi in zip(c, F_sys):
                for d, coeff in Fi.items():
                    comb_f[d] = p_add(comb_f.get(d, {}), p_scale(ci, coeff, p), p)
            if mv_collapsed_at(comb_f, (Fraction(-R), Fraction(-R)), p):
                V_R.append(c)
        dims.append((R, len(V_R)))
        if R >= 11:
            assert V_R == V_glob
    print(f"p={p}: |V(-R,-R)| trajectory={dims}, |V_glob|={len(V_glob)} (expected {p})")
    assert len(V_glob) == p

# Check W_2 global stabilization with carry:
# W = (t^3 X, t^6 X^2) in W_2(L[X]), plus W' = p * W = (0, t^{3p} X^p) === (0, t^3 X)!
#Wait: in W_2(L[X]), p*(a, b) = V(F(a)) = (0, a^p) === (0, a) (mod wp_2)!
# Test W_0 = (t^3 X, 0) and W_1 = (0, t^3 X): p * W_0 - W_1 = (0, (t^3 X)^p - t^3 X) = wp_2((0, t^3 X))!
# So c = (p, -1) in (Z/p^2Z)^2 lies in V_glob^{(2)}!
print("\n=== TEST 1b: Global W_2 Algebraic Kernel Verification ===")
for p in [2, 3]:
    # Polynomial W_2 addition & reduction on 1 variable
    def poly_add(a, b):
        res = dict(a)
        for d, c in b.items():
            res[d] = p_add(res.get(d, {}), c, p)
            if not res[d]:
                del res[d]
        return res

    def poly_sub(a, b):
        res = dict(a)
        for d, c in b.items():
            res[d] = p_sub(res.get(d, {}), c, p)
            if not res[d]:
                del res[d]
        return res

    def poly_mul(a, b):
        res = {}
        for d1, c1 in a.items():
            for d2, c2 in b.items():
                res[d1 + d2] = p_add(res.get(d1 + d2, {}), p_mul(c1, c2, p), p)
                if not res[d1 + d2]:
                    del res[d1 + d2]
        return res

    def poly_pow(a, n):
        res = {0: {Fraction(0): 1}}
        base = dict(a)
        while n > 0:
            if n & 1:
                res = poly_mul(res, base)
            base = poly_mul(base, base)
            n >>= 1
        return res

    def poly_scale_int(k, a):
        k = k % p
        if k == 0:
            return {}
        return {d: p_scale(k, c, p) for d, c in a.items()}

    def poly_w2_S1(a, b):
        res = {}
        for k in range(1, p):
            coeff = (-(comb(p, k) // p)) % p
            if coeff:
                res = poly_add(res, poly_scale_int(coeff, poly_mul(poly_pow(a, k), poly_pow(b, p - k))))
        return res

    def poly_w2_add(x, y):
        return (poly_add(x[0], y[0]), poly_add(poly_add(x[1], y[1]), poly_w2_S1(x[0], y[0])))

    def poly_w2_nsmul(k, x):
        res = ({}, {})
        base = x
        while k > 0:
            if k & 1:
                res = poly_w2_add(res, base)
            base = poly_w2_add(base, base)
            k >>= 1
        return res

    def poly_as_reduce_u(f):
        """Return (r, u) with f - f(0) = r + wp(u), u(0)=0, r reduced with r(0)=0."""
        cur = {d: c for d, c in f.items() if d != 0}
        u = {}
        r = {}
        while cur:
            d = max(cur.keys())
            c = cur.pop(d)
            if not c:
                continue
            if d % p == 0:
                dp = d // p
                cp = p_frob_inv(c, 1, p)
                # c X^d = (cp X^dp)^p = wp(cp X^dp) + cp X^dp
                u[dp] = p_add(u.get(dp, {}), cp, p)
                if not u[dp]:
                    del u[dp]
                cur[dp] = p_add(cur.get(dp, {}), cp, p)
                if not cur[dp]:
                    del cur[dp]
            else:
                r[d] = p_add(r.get(d, {}), c, p)
                if not r[d]:
                    del r[d]
        return r, u

    def poly_w2_neg(x):
        na0 = poly_scale_int(-1, x[0])
        na1 = poly_sub(poly_scale_int(-1, x[1]), poly_w2_S1(x[0], na0))
        return (na0, na1)

    def poly_w2_wp(u):
        fu = (poly_pow(u[0], p), poly_pow(u[1], p))
        return poly_w2_add(fu, poly_w2_neg(u))

    def poly_w2_reduce(W):
        # Reduce coord 0 via Teichmuller u0, then coord 1 via V(u1)
        r0, u0 = poly_as_reduce_u(W[0])
        W1 = poly_w2_add(W, poly_w2_neg(poly_w2_wp((u0, {}))))
        # W1[0] - W1[0](0) == r0
        r1, u1 = poly_as_reduce_u(W1[1])
        return (r0, r1)

    W0 = ({1: {Fraction(3): 1}}, {})        # (t^3 X, 0)
    W1 = ({}, {1: {Fraction(3): 1}})        # (0, t^3 X)
    # Count c in (Z/p^2Z)^2 with poly_w2_reduce(c0 W0 + c1 W1) == ({}, {})
    glob_ker = []
    for c0 in range(p * p):
        for c1 in range(p * p):
            comb_w = poly_w2_add(poly_w2_nsmul(c0, W0), poly_w2_nsmul(c1, W1))
            r0, r1 = poly_w2_reduce(comb_w)
            if not r0 and not r1:
                glob_ker.append((c0, c1))
    # Expected kernel: generated by (p, p^2 - 1) and (0, p) -> wait: p*W1 = (0, 0) since V(a)*p = 0!
    # Check: p*(0, a) = (0, 0) in W_2! So (0, p) is ALSO in kernel!
    # And (p, -1): p*W0 = (0, t^{3p} X^p) === (0, t^3 X) = W1, so (p, -1) in kernel!
    # Kernel order: c0 must be divisible by p (p choices: 0, p, ..., (p-1)p),
    # and c1 === c0/p (mod p) (p choices for c1 mod p^2)! Total size = p^2!
    print(f"p={p}: W_2 global kernel for ((t^3 X, 0), (0, t^3 X)): size={len(glob_ker)} (expected {p*p})")
    assert len(glob_ker) == p * p
    assert (p, (p * p - 1) % (p * p)) in glob_ker
    assert (0, p) in glob_ker

# ============================================================
# TEST 2: Global W_1 on IMPERFECT K = F_p((t))!
# ============================================================
print("\n=== TEST 2: Global W_1 Probe on IMPERFECT K = F_p((t)) ===")
# In K = F_p((t)), canonical representative of [a] in K / wp(K):
# For a = sum_{k >= k_min} c_k t^k:
# Every k > 0 -> 0. k = 0 -> c_0.
# Every k < 0: write k = -p^e * q with p nmid q; reduces to c_k * t^{-q} ONLY?
# WAIT: in F_p((t)), Frob is NOT surjective on t^{-q}: t^{-p*q} = (t^{-q})^p === t^{-q} (mod wp(K))!
# YES! Because coefficients are in F_p (fixed by Frob) and exponents are INTEGERS:
# (c * t^{-q})^p = c * t^{-p*q} => c * t^{-p*q} === c * t^{-q} (mod wp(K))!
# So K / wp(K) STILL has exact ray invariants psi_q(a) = sum_{e >= 0} a_{-p^e * q} (for q > 0, p nmid q)
# plus psi_0(a) = a_0!
def as_class_imperfect(a, p):
    """a: dict int -> int mod p in F_p((t)). Returns tuple of (q, val) on rays q=0 and q>0, p nmid q."""
    res = {}
    for exp, c in a.items():
        if exp > 0:
            continue
        elif exp == 0:
            res[0] = (res.get(0, 0) + c) % p
        else:
            q = -exp
            while q % p == 0:
                q //= p
            res[q] = (res.get(q, 0) + c) % p
    return {q: c for q, c in res.items() if c != 0}

def ip_mul(a, b, p):
    res = {}
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            e = e1 + e2
            res[e] = (res.get(e, 0) + c1 * c2) % p
            if res[e] == 0:
                del res[e]
    return res

# Test 2a: (X, X^2) globally on F_3((t))!
# Sample x supported on {-3, -2, -1, 0, 1} in F_3((t)) and project ([x], [x^2]) onto rays {0, 1, 2}!
p = 3
pool = [-3, -2, -1, 0, 1]
seen_p3 = set()
for coeffs in itertools.product(range(p), repeat=len(pool)):
    x = {e: c for e, c in zip(pool, coeffs) if c != 0}
    x2 = ip_mul(x, x, p)
    c1 = as_class_imperfect(x, p)
    c2 = as_class_imperfect(x2, p)
    v = (c1.get(0, 0), c1.get(1, 0), c1.get(2, 0),
         c2.get(0, 0), c2.get(1, 0), c2.get(2, 0))
    seen_p3.add(v)
print(f"Imperfect F_3((t)), (X, X^2) on pool {pool}: hit {len(seen_p3)}/{3**6} projected classes "
      f"(affine={is_affine_fp(seen_p3, 3)})")

# Test 2b: Wait - check (X, X^2) globally on F_3((t)) with larger pool {-5,-4,-3,-2,-1,0,1,2} (random/structured)?
# Even simpler: check if (X, X^2) is ACTUALLY globally surjective on F_3((t))!
# Take x = u + v where u = a_{-1} t^{-1} + a_0 and v = c*(t^{-3} - t^{-1}) in wp(K)!
# Notice x === u (mod wp(K)), while x^2 = u^2 + 2 u v + v^2!
# Here v = c*(t^{-3} - t^{-1}), so v^2 = c^2*(t^{-6} - 2 t^{-4} + t^{-2}) === c^2*(t^{-2} - 2 t^{-4} + t^{-2})
# = c^2*(2 t^{-2} + t^{-4})! Wait: 4 is 3-free!
# What if we pick v = c*(t^{-3k} - t^{-k})? That hits arbitrary rays!
# Wait: what about the CONSTANT term psi_0(x^2) when x has ONLY integer powers?!
# Let's check: can we hit (0, 0, 0, 1, 0, 0) in F_3((t))? i.e., x in wp(K) and x^2 === 1 (mod wp(K))!
# Take x = t^{-1} - t^{-3} + a*t + b*t^3!
# Then x in wp(K) (since t, t^3 in m_K, and t^{-1} - t^{-3} = -wp(t^{-1}))!
# Compute coeff_0(x^2) = 2*a*1 + 2*b*(-1) = 2a - 2b!
# And negative terms of x^2: (t^{-1} - t^{-3})^2 + 2(t^{-1} - t^{-3})(a t + b t^3)
# = t^{-2} - 2 t^{-4} + t^{-6} + 2 a - 2 a t^{-2} + 2 b t^2 - 2 b!
# WAIT A SECOND! With a = 1, b = 0, x = t^{-1} - t^{-3} + t has [x] = 0,
# and x^2 = t^{-2} - 2 t^{-4} + t^{-6} + 2 - 2 t^{-2} = 2 - t^{-2} - 2 t^{-4} + t^{-6}!
# Wait: t^{-6} === t^{-2}, so -t^{-2} + t^{-6} === 0! Leaving 2 - 2 t^{-4} (ray 4 nonzero)!
# Can we kill ALL negative rays of x^2 while keeping [x] = 0 and psi_0(x^2) = 1?!
# Let's check for F_2((t)): (X, Y, XY) globally on F_2((t))^2!
# In F_2((t)), take x = a + t^{-1} + t^{-2} + c*t (so [x] = [a]!), y = b + d*t (so [y] = [b]!).
# Then x*y = a*b + d*1 + d*t^{-1} + ...! So globally (X, Y, XY) on F_2((t))^2 can hit (0, 0, 1) via
# x = t^{-1} + t^{-2} (in wp(K)!), y = t + t^2 (in m_K <= wp(K)!) -> x*y = (t^{-1} + t^{-2})(t + t^2) = 1 + t + t^{-1} + 1 = t + t^{-1}!
# Wait: even better, x = t^{-1} + t^{-2}, y = t^2 -> x*y = t + 1 === 1 (mod wp(K))!!
# SO (t^{-1} + t^{-2}, t^2) in F_2((t))^2 hits ([0], [0], [1])!
x_ex = {-1: 1, -2: 1}
y_ex = {2: 1}
xy_ex = ip_mul(x_ex, y_ex, 2)
print(f"Imperfect F_2((t)), (X, Y, XY) globally at x=t^{{-1}}+t^{{-2}}, y=t^2: "
      f"[x]={as_class_imperfect(x_ex, 2)}, [y]={as_class_imperfect(y_ex, 2)}, [xy]={as_class_imperfect(xy_ex, 2)}!")
assert as_class_imperfect(x_ex, 2) == {}
assert as_class_imperfect(y_ex, 2) == {}
assert as_class_imperfect(xy_ex, 2) == {0: 1}

# What about x = t^{-1} + t^{-2}, y = t^{-1} + t^{-2} -> wait, to hit (t^{-1}, t^{-1}, 0) globally on F_2((t))^2:
# Take x = t^{-1}, y = t^{-1} -> xy = t^{-2} === t^{-1}, not 0.
# Take x = t^{-1} + t^{-2} + t^{-4} (wait: [x] = t^{-1}), y = t^{-1} -> xy = t^{-2} + t^{-3} + t^{-5} (rays 1, 3, 5).
# Take x = t^{-2} (so [x] = t^{-1}!), y = t (no, [y]=0).
# Take x = t^{-1} + t^{-2} + t^{-1} = t^{-2}, y = t^{-2} + t -> [x] = t^{-1}, [y] = t^{-1},
# xy = t^{-4} + t^{-1} = wp(t^{-2} + t^{-1}) === 0 (mod wp(K))!!
# CHECK THAT!!
x_ex2 = {-2: 1}
y_ex2 = {-2: 1, 1: 1}
xy_ex2 = ip_mul(x_ex2, y_ex2, 2)
print(f"Imperfect F_2((t)), (X, Y, XY) globally at x=t^{{-2}}, y=t^{{-2}}+t: "
      f"[x]={as_class_imperfect(x_ex2, 2)}, [y]={as_class_imperfect(y_ex2, 2)}, [xy]={as_class_imperfect(xy_ex2, 2)}!")
assert as_class_imperfect(x_ex2, 2) == {1: 1}
assert as_class_imperfect(y_ex2, 2) == {1: 1}
assert as_class_imperfect(xy_ex2, 2) == {}
print("ALL PROBE 2B CHECKS PASSED!")
