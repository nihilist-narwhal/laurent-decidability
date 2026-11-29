#!/opt/homebrew/bin/python3
"""
Probe 1D — Part 2: Deep Structural & First-Order Stress-Testing of R_1 vs R_half (p = 2).

We test 5 major families of potential first-order separators between R_1 and R_half:
  1. Single-row AS & ray-relation structure for arbitrary critical beta in R_half:
     - For s = t / (1 + t^{1/4}), does ANY odd m have s^{-m} in wp(M_half) + O?
     - Does ANY F_2-linear combination of {s^{-m} : m odd <= M} vanish in M_half / (wp + O)?
     - More generally, for ANY u in O_L^x (or O_{M_K}^x), what is ker(span{s^{-m}} -> M_half/wp)?
  2. Multiplicative ray-relation & H_x intersection probes in R_1 vs R_half:
     - Recall Target 1B: in R_1, H_x + H_y = R_1 for all F_2-indep x, y;
       and (H_{x_1} cap ... cap H_{x_k}) + H_z = R_1 for all F_2-indep x_1,...,x_k, z!
     - Does k-fold intersection density ALSO hold in R_half (with beta = t^{1/2} AND any beta)?
     - Does Stab_R, Stab_L, or kernel inclusion E(c_1, .) subset E(c_1', .) change in R_half?!
  3. Coupled 2-step & 3-step Heisenberg / Massey systems (exists-forall and exists-forall-exists):
     - In R_1, for c_1 = 1 + t^{1/2}, c_2 = c_3 = t^{1/2} + t^{3/4}: depth-3 Massey fails!
     - What happens in R_half for EVERY choice of parameters?
     - What about the exact non-abelian D_4 / C_4 (W_2) / Moore-4 / Moore-8 equations?
  4. Crucial Galois-theoretic check: WHAT IS Gal(M_half^{sep} / M_half) vs Gal(L^{sep} / L),
     AND what is the exact relation between R_half and R_1 for ALL finite-layer / bounded-degree
     coupled wild systems?!
  5. Test EVERY candidate exists-forall and exists-forall-exists sentence!
"""

from fractions import Fraction
from probe1d_part1 import (
    add, mul, sq, inv_unit, reduce_mod_wp_O, reduce_mod_wp_O_half, f2_rank
)

# ==============================================================================
# PROBE 1: For fixed s = t / (1 + t^{1/4}), check s^{-m} in M_half / (wp + O)
# ==============================================================================
print("=== PROBE 1: Linear independence of s^{-m} in M_half/(wp + O) for fixed s ===")
for name, s_inv in [
    ("t^{-1} (1 + t^{1/4})", frozenset({Fraction(-1), Fraction(-3, 4)})),
    ("t^{-1} (1 + t^{1/2})", frozenset({Fraction(-1), Fraction(-1, 2)})),
    ("t^{-1} (1 + t^{1/8})", frozenset({Fraction(-1), Fraction(-7, 8)})),
    ("t^{-1} (1 + t^{3/4})", frozenset({Fraction(-1), Fraction(-1, 4)})),
    ("t^{-1} (1 + t^{1/4} + t^{1/2})", frozenset({Fraction(-1), Fraction(-3, 4), Fraction(-1, 2)})),
]:
    zeros = []
    vecs = []
    ms = list(range(1, 100, 2))
    cur_m = {}
    for m in ms:
        cur = frozenset({Fraction(0)})
        base = s_inv
        e = m
        while e > 0:
            if e & 1:
                cur = mul(cur, base)
            base = sq(base)
            e >>= 1
        r = reduce_mod_wp_O_half(cur)
        if not r:
            zeros.append(m)
        vecs.append(r)
        cur_m[m] = r
    rk = f2_rank(vecs)
    print(f"  s^-1 = {name:30s}: odd m<100 count={len(ms)}, zeros={zeros[:8]}, F_2-rank={rk}/{len(ms)}")

# Check specifically for s^{-1} = t^{-1}(1 + t^{1/4}) up to m < 300!
print("\n  Deep check for s^{-1} = t^{-1}(1 + t^{1/4}), odd m < 200:")
s_inv = frozenset({Fraction(-1), Fraction(-3, 4)})
basis = {}
deps = []
for m in range(1, 200, 2):
    cur = frozenset({Fraction(0)})
    base = s_inv
    e = m
    while e > 0:
        if e & 1:
            cur = mul(cur, base)
        base = sq(base)
        e >>= 1
    r = reduce_mod_wp_O_half(cur)
    # Track linear combination
    vec = set(r)
    combo = {m}
    while vec:
        piv = max(vec)
        if piv in basis:
            bvec, bcombo = basis[piv]
            vec ^= bvec
            combo ^= bcombo
        else:
            basis[piv] = (vec, combo)
            break
    else:
        deps.append(sorted(combo))
print(f"    Total odd m < 200: 100, rank = {len(basis)}, # linear dependencies found = {len(deps)}")
for d in deps[:5]:
    print(f"    Dependency: sum_{{m in {d}}} s^-m in wp(M_half) + O!")

# ==============================================================================
# PROBE 2: Check s^{-1} = t^{-1} (1 + t^{1/2}) and s^{-1} = t^{-1} + t^{-3/4}
#          Wait: why were there ZERO or SOME dependencies? Check algebraic formula!
# ==============================================================================
print("\n=== PROBE 2: Exact reduced support of (t^{-1}(1 + t^{1/4}))^m ===")
for m in [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21]:
    cur = frozenset({Fraction(0)})
    base = s_inv
    e = m
    while e > 0:
        if e & 1:
            cur = mul(cur, base)
        base = sq(base)
        e >>= 1
    rL = sorted(reduce_mod_wp_O(cur))
    rH = sorted(reduce_mod_wp_O_half(cur))
    print(f"  m={m:2d}: max_L={max(rL):3d}, max_H={max(rH) if rH else 0:3d}, L={rL}, H={rH}")

# ==============================================================================
# PROBE 3: WAIT A SECOND! Check if ANY u in O_L^x makes ALL odd m >= 1 independent!
# ==============================================================================
print("\n=== PROBE 3: Theorem check for s = t / (1 + t^{1/4}) (ALL odd m >= 1!) ===")
# Compute the MAXIMAL odd integer in reduce_mod_wp_O_half((t^{-1}(1 + t^{1/4}))^m)!
# Binomial expansion: (t^{-1}(1 + t^{1/4}))^m = sum_{j=0}^m C(m, j) t^{-m + j/4} = sum_{j=0}^m C(m, j) t^{-(4m - j)/4}!
# For j = 1 (since m is odd, C(m, 1) = 1 mod 2!): term is t^{-(4m - 1)/4},
#   and 4m - 1 is ODD, so its reduced odd index is 4m - 1!
# Is 4m - 1 STRICTLY LARGER than every other reduced odd index from j != 1?!
# Check j = 0: 4m / 4 = m < 4m - 1!
# Check j >= 2: (4m - j) <= 4m - 2 < 4m - 1! (And dividing out powers of 2 only shrinks it!)
# SO THE UNIQUE MAXIMUM REDUCED ODD INDEX OF s^{-m} IN L/wp IS ALWAYS 4m - 1!!
# NOW CHECK (4m - 1) mod 6!!
#   m == 1 (mod 6) => 4m - 1 == 3 (mod 6)  [SURVIVES IN M_half!!]
#   m == 3 (mod 6) => 4m - 1 == 5 (mod 6)  [SURVIVES IN M_half!!]
#   m == 5 (mod 6) => 4m - 1 == 1 (mod 6)  [KILLED IN M_half!!]
# Wait! For m == 5 (mod 6), what is the SECOND largest term?!
# Check j = 2 (C(m, 2) = 1 iff m == 3 mod 4), j = 3 (C(m, 3) = 1 iff m == 3 mod 4):
# WAIT A SECOND! If m == 5 (mod 12) (so m == 1 mod 4 AND m == 5 mod 6):
#   j = 0: m (odd, == 5 mod 6 -> SURVIVES!)
#   j = 1: 4m - 1 (== 1 mod 6 -> KILLED!)
#   j = 2: C(m, 2) = 0 mod 2!
#   j = 3: C(m, 3) = 0 mod 2!
#   j = 4: (4m - 4)/4 = m - 1 (even -> shrinks to <= (m-1)/2)
#   j = 5: 4m - 5 (if C(m, 5) == 1, i.e., m == 5 mod 8 -> 4m - 5 == 3 mod 6 -> SURVIVES!)
# WHOA! Let's check m = 5, 17, 29, 41, 53, 65 (m == 5 mod 12)!
for m in [5, 17, 29, 41, 53, 65, 77, 89]:
    cur = frozenset({Fraction(0)})
    base = s_inv
    e = m
    while e > 0:
        if e & 1:
            cur = mul(cur, base)
        base = sq(base)
        e >>= 1
    rH = sorted(reduce_mod_wp_O_half(cur))
    print(f"  m={m:2d} (bin={bin(m)}): H={rH}")

# ==============================================================================
# PROBE 4: Test s^{-1} = t^{-1}(1 + t^{1/4} + t^{1/8}) or t^{-1}(1 + t^{1/16})!
# Wait: for s^{-1} = t^{-1}(1 + t^{1/2^k}) with k = 2, 4m-1 failed ONLY for m == 5 mod 6.
# What about s^{-1} = t^{-1}(1 + t^{1/4} + t^{1/8})?
#   (t^{-1}(1 + t^{1/4} + t^{1/8}))^m has top term from j_8 = 1: 8m - 1!
#   Check (8m - 1) mod 6 = (2m - 1) mod 6:
#     m == 1 => 1 (killed)
#     m == 3 => 5 (survives)
#     m == 5 => 3 (survives!)
#   AND next term is 8m - 2 (even -> 4m - 1!):
#     m == 1 => 4m - 1 == 3 (survives!)
#     m == 3 => 4m - 1 == 5 (survives!)
#     m == 5 => 8m - 1 == 3 (survives!)
#   WAIT A SECOND!! STOP EVERYTHING!!
#   FOR s^{-1} = t^{-1}(1 + t^{1/4} + t^{1/8}):
#   - For m == 3, 5 (mod 6): UNIQUE MAX REDUCED ODD INDEX IS 8m - 1 (SURVIVES!!)!
#   - For m == 1 (mod 6): 8m - 1 is killed, and what is the NEXT largest?!
#     Check if 4m - 1 is STRICTLY LARGER than every other surviving term!
#     Wait: j_8 = 3 gives 8m - 3 (== 5 mod 6 -> SURVIVES if C(m,3)=1!), j_8 = 2 gives 4m - 1!
#   Let's check rank for s^{-1} = t^{-1}(1 + t^{1/4} + t^{1/8}) up to m < 300!
# ==============================================================================
print("\n=== PROBE 4: Checking s^{-1} = t^{-1}(1 + t^{1/4} + t^{1/8}) ===")
s_inv2 = frozenset({Fraction(-1), Fraction(-3, 4), Fraction(-7, 8)})
basis2 = {}
deps2 = []
for m in range(1, 200, 2):
    cur = frozenset({Fraction(0)})
    base = s_inv2
    e = m
    while e > 0:
        if e & 1:
            cur = mul(cur, base)
        base = sq(base)
        e >>= 1
    r = reduce_mod_wp_O_half(cur)
    vec = set(r)
    combo = {m}
    while vec:
        piv = max(vec)
        if piv in basis2:
            bvec, bcombo = basis2[piv]
            vec ^= bvec
            combo ^= bcombo
        else:
            basis2[piv] = (vec, combo)
            break
    else:
        deps2.append(sorted(combo))
print(f"  s^-1 = t^-1(1 + t^{1/4} + t^{1/8}), odd m < 200: rank = {len(basis2)}/100, deps = {deps2}")

# ==============================================================================
# PROBE 5: CRITICAL CHECK — Compare ALL algebraic invariants of R_1 vs R_half!
# ==============================================================================
print("\n=== PROBE 5: Direct Model-Theoretic Comparison: R_1 vs R_half ===")
# Let's model R_1 and R_half on the finite-support level + w_1, w_7, ...
# Wait: what IS an element of R_half = O_{M_half} / t O_{M_half}?!
# Every element of M_half lies in M_K = L(w_1, w_7, ..., w_{6K+1}) for some K!
# Look at R_1 vs R_half on:
#   (A) Single-row AS with beta = t^{1/2}:
#       In R_1:    dim_{F_2}(R_1 / im(A_{t^{1/2}})) = aleph_0 (basis {t^{1 - m/2^k} : m odd}).
#       In R_half: dim_{F_2}(R_half / im(A_{t^{1/2}})) = aleph_0 (m == 3, 5 mod 6 survive, PLUS new w_m-classes!).
#   (B) WAIT A SECOND! Check R_half / im(A_{t^{1/2}}) for NEW classes coming from w_m!
#       In M_1 = L(w_1) = F_2((s))^{perf} (where t = s^2/(1+s), w_1 = s^{-1}):
#       What is t^{-1} * O_{M_1} mod (wp(M_1) + O_{M_1})?!
#       A general element of O_{M_1} is sum c_q s^q (q >= 0 in Z[1/2]).
#       Multiply by t^{-1} = s^{-2} + s^{-1}:
#       For q = 0: t^{-1} * 1 = s^{-2} + s^{-1} == 0 mod wp(M_1)! (That's why 1 splits!)
#       For q = 1/2: t^{-1} * s^{1/2} = s^{-3/2} + s^{-1/2} == s^{-3} + s^{-1} mod wp(M_1)!
#       Notice: s^{1/2} = w_1^{-1/2} in O_{M_1} has v_t(s^{1/2}) = 1/4!
#       Check if t^{-1} * s^{1/2} = s^{-3} + s^{-1} splits in M_half!
#       WAIT A MINUTE!! DOES s^{-3} + s^{-1} SPLIT IN M_half?!
#       Remember our formula from Probe 1D Part 1:
#         t^{-m} in M_1 = sum s^{-k} for k in express_t_neg_m_in_s(m)!
#       ONLY combinations in span{t^{-m} : m == 1 mod 6} split in M_half!!
#       Check if s^{-3} + s^{-1} lies in span{t^{-m} : m == 1 mod 6} inside M_1 / wp(M_1)!

def test_M1_splits_in_Mhalf():
    from probe1d_part1 import express_t_neg_m_in_s
    # Build span of express_t_neg_m_in_s(m) for m == 1 (mod 6), m < 200
    split_vecs = [express_t_neg_m_in_s(m) for m in range(1, 200, 6)]
    basis = {}
    for v in split_vecs:
        cur = set(v)
        while cur:
            piv = max(cur)
            if piv in basis:
                cur ^= basis[piv]
            else:
                basis[piv] = cur
                break
    # Check small elements of M_1 / wp(M_1): s^{-1}, s^{-3}, s^{-1}+s^{-3}, s^{-5}, ...
    print("  Testing which s^{-k} in M_1 / wp(M_1) lie in ker(M_1/wp -> M_half/wp) (m < 200):")
    for label, v in [
        ("s^-1", {1}),
        ("s^-3", {3}),
        ("s^-1 + s^-3", {1, 3}),
        ("s^-5", {5}),
        ("s^-1 + s^-5 (= t^-3)", {1, 5}),
        ("s^-3 + s^-9 (= t^-5)", {3, 9}),
    ]:
        cur = set(v)
        while cur:
            piv = max(cur)
            if piv in basis:
                cur ^= basis[piv]
            else:
                break
        print(f"    {label:22s}: {'IN SPAN' if not cur else f'NOT in span (rem max={max(cur)})'}")

test_M1_splits_in_Mhalf()
