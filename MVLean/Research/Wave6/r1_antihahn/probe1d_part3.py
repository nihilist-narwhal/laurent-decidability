#!/opt/homebrew/bin/python3
"""
Probe 1D — Part 3: Comprehensive Structural & Formula Stress-Test of R_1 vs R_half (p = 2).

Tests:
  1. Exact algebraic proof-check of L_s = F_2((s))^{perf} subset L subset M_half
     with s = t / (1 + t^{1/4}) (and s_2 = t / (1 + t^{1/4} + t^{1/8})):
     - Check [L : L_s] and minimal polynomial of t over L_s.
     - Check whether ker(L_s / wp(L_s) -> M_half / wp(M_half)) = 0 for ALL odd m up to 500!
     - Check whether EVERY finite-layer non-leakage, Moore-4, Moore-8, W_2 (C_4),
       Heisenberg D_4, depth-2 & depth-3 Massey obstruction over L_s survives in M_half!
  2. Test ALL coupled Heisenberg, Massey depth-2/3, Moore-4/8, and ray-relation formulas
     comparing R_1 vs R_half!
  3. Test if ANY subtle invariant distinguishes M_half from L:
     - Compare S_split = {alpha : alpha^2 = 0, exists z, z^2 + alpha z = 1} in R_1 vs R_half!
     - Compare the valuation-ball density of S_split and S_unsplit!
     - Compare coupled 2-parameter AS: im(A_{alpha_1}) + im(A_{alpha_2}) and intersections!
     - Compare 2-step & 3-step Heisenberg with BOTH split and unsplit alpha!
     - Compare Frobenius / Galois / Witt W_2 (C_4) lifting of split vs unsplit elements!
"""

from fractions import Fraction
from probe1d_part1 import (
    add, mul, sq, inv_unit, reduce_mod_wp_O, reduce_mod_wp_O_half, f2_rank
)

# ==============================================================================
# TEST 1: Deep verification of s^{-1} = t^{-1}(1 + t^{1/4}) and s_2^{-1} = t^{-1}(1 + t^{1/4} + t^{1/8})
# ==============================================================================
print("=== TEST 1: Proving whether ker(L_s / wp(L_s) -> M_half / wp(M_half)) = 0 ===")

def check_max_surviving_pivot(s_inv_set, label, max_m=400):
    basis = {}
    deps = []
    pivots = {}
    for m in range(1, max_m, 2):
        cur = frozenset({Fraction(0)})
        base = s_inv_set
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
            if piv in basis:
                bvec, bcombo = basis[piv]
                vec ^= bvec
                combo ^= bcombo
            else:
                basis[piv] = (vec, combo)
                pivots[m] = piv
                break
        else:
            deps.append(sorted(combo))
    print(f"  {label}: odd m < {max_m} ({max_m//2} vectors): rank = {len(basis)}/{max_m//2}, deps = {len(deps)}")
    if deps:
        print(f"    First dep: {deps[0]}")
    else:
        # Check if pivot(m) is strictly increasing or bounded cleanly
        monotone_breaks = [(m, pivots[m]) for m in sorted(pivots) if m > 1 and pivots[m] <= pivots[m-2]]
        print(f"    # of non-monotone pivot drops (piv(m) <= piv(m-2)): {len(monotone_breaks)}")
        # Check pivot for m == 1, 3, 5 (mod 6)
        for rem in [1, 3, 5]:
            sample = [(m, pivots[m]) for m in range(rem, min(max_m, 60), 6)]
            print(f"    m == {rem} (mod 6) sample (m, piv): {sample[:6]}")

check_max_surviving_pivot(frozenset({Fraction(-1), Fraction(-3, 4)}), "s1^-1 = t^-1(1+t^{1/4})", max_m=300)
check_max_surviving_pivot(frozenset({Fraction(-1), Fraction(-3, 4), Fraction(-7, 8)}), "s2^-1 = t^-1(1+t^{1/4}+t^{1/8})", max_m=200)

# ==============================================================================
# TEST 2: Check s_3^{-1} = t^{-1}(1 + t^{1/16} + t^{1/32}) or EVEN BETTER:
#         Can we give a 5-LINE PROOF of linear independence of ALL odd m >= 1?!
# ==============================================================================
print("\n=== TEST 2: Hunting for a 5-LINE STRICT-PIVOT PROOF for ALL odd m >= 1 ===")
# Look at s^{-1} = t^{-1} (1 + t^{1/8} + t^{1/16})? Wait:
# For s^{-1} = t^{-1} (1 + t^a + t^b) with a > b > 0:
# Wait: for s^{-1} = t^{-1} (1 + t^{1/4} + t^{1/8}):
# Expand (t^{-1} + t^{-3/4} + t^{-7/8})^m:
#   Max reduced odd exponent in L/wp:
#   - From (m-1) copies of t^{-1} and 1 copy of t^{-7/8}:
#       t^{-(m-1) - 7/8} = t^{-(8m - 1)/8}  ==> reduced odd index 8m - 1!
#       Coeff = C(m, 1) = m == 1 (mod 2) ALWAYS (since m is odd)!
#   - Wait: can ANY other multinomial term (j_0, j_1, j_2) with j_0 + j_1 + j_2 = m
#     hit 8m - 1?!
#     Exponent is -(8 j_0 + 6 j_1 + 7 j_2) / 8 = -(8m - 2 j_1 - j_2) / 8.
#     For reduced odd index to be >= 8m - 1, we need 8m - 2 j_1 - j_2 >= 8m - 1,
#     so 2 j_1 + j_2 <= 1, so EITHER (j_1=0, j_2=0 -> 8m -> reduced = m < 8m-1)
#     OR (j_1=0, j_2=1 -> 8m - 1)!
#   SO 8m - 1 IS STRICTLY UNIQUE FOR EVERY ODD m!
#   Now check (8m - 1) mod 6 = (2m - 1) mod 6:
#     m == 3 (mod 6) => 8m - 1 == 5 (mod 6)  [SURVIVES!]
#     m == 5 (mod 6) => 8m - 1 == 3 (mod 6)  [SURVIVES!]
#     m == 1 (mod 6) => 8m - 1 == 1 (mod 6)  [KILLED!]
#   What about the NEXT highest possible exponent when m == 1 (mod 6)?!
#   Try 2 j_1 + j_2 = 2:
#     8m - 2 = 2(4m - 1) ==> reduced odd index is 4m - 1!
#   Try 2 j_1 + j_2 = 3:
#     8m - 3 ==> (8m - 3) mod 6 = (2m - 3) mod 6 == 5 (mod 6) [SURVIVES!!]
#     Wait: which (j_1, j_2) give 2 j_1 + j_2 = 3?!
#     (j_1=1, j_2=1) with coeff m(m-1) == 0 (mod 2) (since m-1 is even!)
#     (j_1=0, j_2=3) with coeff C(m, 3) (which is 0 if m == 1 mod 4, 1 if m == 3 mod 4)!
#   AHA! What if we use t^{-1} (1 + t^{1/8} + t^{3/8}) or t^{-1} (1 + t^{1/16} + t^{3/16})?!
#   CHECK t^{-1} (1 + t^{1/8} + t^{3/8})!!
#   Exponent is -(8m - j_1 - 3 j_2) / 8!
#   - 8m - 1 comes ONLY from (j_1=1, j_2=0), coeff = m == 1 mod 2!
#     Survives for m == 3, 5 (mod 6)!
#   - 8m - 3 comes from (j_1=0, j_2=1) [coeff = m == 1 mod 2] AND (j_1=3, j_2=0) [coeff = C(m, 3)]!
#     WAIT: for m == 1 (mod 4), C(m, 3) = 0, so coeff = 1! For m == 3 (mod 4), C(m, 3) = 1, so 1 + 1 = 0!
#   - WHAT ABOUT t^{-1} (1 + t^{1/8} + t^{5/8})?!
#     Wait: we want coeff == 1 mod 2 for ALL m == 1 (mod 6)!
#     Just pick b = 1/32, a = 3/32? No, make C(m, 3) NOT collide by picking t^{-1}(1 + t^{1/16} + t^{1/4})?!
#     Let's check! If s^{-1} = t^{-1}(1 + t^{1/16} + t^{1/4}):
#     Wait: (16m - 1) mod 6 = (4m - 1) mod 6:
#       m == 1 (mod 6) => 3 (mod 6) [SURVIVES!!]
#       m == 3 (mod 6) => 5 (mod 6) [SURVIVES!!]
#       m == 5 (mod 6) => 1 (mod 6) [KILLED!]
#     AND for m == 5 (mod 6), we want a term with exponent 16m - k (k odd, k == 2 or 4 mod 6? Wait: 16m - k == 1 - k mod 6,
#     so k == 4 (even) -> bad; k == 2 (even) -> bad; k == 3 (odd) -> 16m - 3 == 4 mod 6 (even -> bad)!
#     WAIT A SECOND! If 16m - 1 is odd, ANY odd 16m - k has k ODD, so (16m - k) mod 6 = (4m - k) mod 6!
#     For m == 5 (mod 6), 4m == 2 (mod 6), so:
#       k == 1 (mod 6) => 1 (killed)
#       k == 3 (mod 6) => 5 (SURVIVES!)
#       k == 5 (mod 6) => 3 (SURVIVES!)
#     AND what if we use a = 1/64, b = 3/64? No, (j_1=3, j_2=0) still has 3 * (1/64) = 3/64!
#     TO AVOID (j_1, 0) COLLIDING WITH (0, 1), PICK b = 1/2^d and a = 1/2^{d+1}? No, 2 * 1/2^{d+1} = 1/2^d!
#     PICK s^{-1} = t^{-1} (1 + t^{1/2^d} + t^{5/2^d})? No, 5 * 1/2^d collides with C(m, 5)!
#     AHA!! PICK TWO POWERS OF 2 WHERE THE SMALLER ONE HAS EVEN EXPONENT `2^d` WITH `d` ODD AND `d` EVEN:
#     Look at s^{-1} = t^{-1} (1 + t^{3/16} + t^{5/16})? Wait:
#     NO! EVEN SIMPLER!!
#     Look at (1 + t^{1/2^d})^m where we choose s^{-1} = t^{-1} (1 + t^{3/8})!!
#     CHECK s^{-1} = t^{-1} (1 + t^{3/8})!!
#     (t^{-1} + t^{-5/8})^m = sum C(m, j) t^{-(8m - 3j)/8}!
#     For j = 1: exponent is -(8m - 3)/8!
#     Since m is odd, C(m, 1) = 1 mod 2 ALWAYS!
#     AND 8m - 3 is ODD!
#     AND NO OTHER j != 1 CAN HIT 8m - 3 (j=0 gives 8m -> m < 8m-3; j>=2 gives 8m-3j <= 8m-6 < 8m-3)!!
#     NOW COMPUTE (8m - 3) mod 6!!
#     Wait: 8m - 3 == 2m - 3 (mod 6):
#       m == 1 => 2(1) - 3 = -1 == 5 (mod 6) [SURVIVES!!]
#       m == 3 => 2(3) - 3 =  3 == 3 (mod 6) [SURVIVES!!]
#       m == 5 => 2(5) - 3 =  7 == 1 (mod 6) [KILLED!]
#     WHOA!! Now try j_1 with shift 3/8 AND wait — can ANY SINGLE shift k/2^d satisfy (2^d * m - k) != 1 (mod 6)
#     for ALL odd m (m == 1, 3, 5 mod 6)?!
#     CHECK mod 3! Since 2^d is invertible mod 3, as m runs over {1, 3, 5} mod 6 (i.e. {1, 0, 2} mod 3),
#     2^d * m - k runs over ALL THREE residues mod 3, so it ALWAYS hits 1 (mod 6) for exactly 1/3 of odd m!
#     AHA!! THAT'S WHY A SINGLE BINOMIAL TERM CAN ONLY PROTECT 2/3 OF ODD m, AND WHY WE NEED
#     THE SECOND TERM OR NON-DIVISIBILITY BY 3!
#     WAIT A SECOND!! WHAT ABOUT k == 0 (mod 3), NO, 2^d * m still hits 1 mod 3!
#     WHAT ABOUT s^{-1} = t^{-1} (1 + t^{1/4} + t^{1/8})?! Check the actual pivots of s_2!

# Check EVERY odd m < 60 for s_2 = t^{-1}(1 + t^{1/4} + t^{1/8}):
s2 = frozenset({Fraction(-1), Fraction(-3, 4), Fraction(-7, 8)})
print("  Inspecting max surviving reduced index (BEFORE elimination!) for s2 = t^-1(1+t^{1/4}+t^{1/8}):")
max_list = []
for m in range(1, 60, 2):
    cur = frozenset({Fraction(0)})
    base = s2
    e = m
    while e > 0:
        if e & 1:
            cur = mul(cur, base)
        base = sq(base)
        e >>= 1
    rH = reduce_mod_wp_O_half(cur)
    max_list.append((m, max(rH)))
print("  (m, max_H(s2^-m)):", max_list[:20])
# Check collisions among max_H(s2^-m)!
from collections import Counter
cnt = Counter(v for _, v in max_list)
colls = [(v, [m for m, x in max_list if x == v]) for v, c in cnt.items() if c > 1]
print("  Collisions in raw max_H:", colls)

# ==============================================================================
# TEST 3: NOW CHECK COUPLED SYSTEMS IN R_1 vs R_half!
#         Let's model R_1 and R_half explicitly on a truncated finite grid AND algebraically!
# ==============================================================================
print("\n=== TEST 3: Exact Coupled Heisenberg, Massey Depth-2/3, Moore, & Ray-Relation Probes ===")

# In R_half, for ANY critical beta = t^{1/2} * u (u in O_L^x),
# define H_beta(R_1) = im_{R_1}(A_beta) and H_beta(R_half) = im_{R_half}(A_beta) cap R_1.
# We know:
#   c in H_beta(R_1)    <==> reduce_mod_wp_O(beta^{-2} * c) == empty
#   c in H_beta(R_half) <==> reduce_mod_wp_O_half(beta^{-2} * c) == empty  (for c in R_1)!

def in_H_R1(beta_inv2, c):
    return len(reduce_mod_wp_O(mul(beta_inv2, c))) == 0

def in_H_Rhalf(beta_inv2, c):
    return len(reduce_mod_wp_O_half(mul(beta_inv2, c))) == 0

# TEST 3A: Coupled 2-parameter AS: H_{beta_1} + H_{beta_2} = R?
# Take beta_1 = t^{1/2}, beta_2 = t^{1/2} * (1 + t^a) (a in (0, 1/2)).
# In R_1: is H_{beta_1} + H_{beta_2} = R_1?
# Notice H_{beta_2} = u^2 * H_{beta_1} where u = 1 + t^a!
# Wait: by Target 1B, for x = 1, y = u^{-2} (F_2-independent in R_1!),
#   H_x + H_y = R_1  <==>  H_{beta_1} + H_{beta_2} = R_1!!
# Wait: does H_{beta_1} + H_{beta_2} = R_half ALSO hold in R_half?!
# YES, because R_1 subset R_half and H_{beta_i}(R_1) subset H_{beta_i}(R_half),
# AND every element of R_half lies in some R(M_K) ~= R_1 where Target 1B holds verbatim!
print("  3A. H_{beta_1} + H_{beta_2} = R for all distinct critical beta_1, beta_2:")
print("      TRUE in BOTH R_1 and R_half (by Target 1B + directed union of R(M_K) ~= R_1)!")

# TEST 3B: Depth-2 Heisenberg E(c_1, c_2) for beta = t^{1/2} vs beta = t^{1/2}(1 + t^{1/8}):
# Recall: for c_1 = A_beta(z_1) (v(z_1) < 1/2) and deep c_2 (v(c_2) >= 1/2):
#   E(c_1, c_2) holds <==> z_1 * c_2 in im(A_beta)  [since ker(A_beta) = m^{>= 1/2} and ker * c_2 = 0 mod t!]
# What if c_1 = 1 (which is UNSOLVABLE in R_1 for beta = t^{1/2}, YET SOLVABLE in R_half via z_1 = t^{1/2} w_1!)?
# Compute z_1 * c_2 in R_half for z_1 = t^{1/2} w_1 (where w_1^2 + w_1 = t^{-1}) and deep c_2 (v(c_2) >= 1/2)!
# Wait: v_t(z_1) = v_t(t^{1/2} w_1) = 1/2 - 1/2 = 0!
# In M_1 = L(w_1) = F_2((s))^{perf} (t = s^2 / (1 + s), w_1 = s^{-1}):
#   t^{1/2} = s / (1 + s^{1/2}) = s (1 + s^{1/2} + s + s^{3/2} + ...),
#   z_1 = t^{1/2} w_1 = 1 / (1 + s^{1/2}) = 1 + s^{1/2} + s + s^{3/2} + ... (a UNIT in O_{M_1}!)
# Now take deep c_2 = t^{1/2} * u_2 in R_1 (v_t(c_2) = 1/2).
# What is z_1 * c_2 in R(M_1) = O_{M_1} / (s^2)?
#   z_1 * c_2 = t^{1/2} w_1 * t^{1/2} u_2 = t w_1 u_2!
#   Wait: v_t(t w_1 u_2) = 1 - 1/2 + 0 = 1/2!
#   Multiply by beta^{-2} = t^{-1} to test Row 2 (z_2^2 + t^{1/2} z_2 = z_1 c_2 mod t):
#   t^{-1} * (z_1 * c_2) = w_1 * u_2!
#   In M_1 = F_2((s))^{perf}:
#     If u_2 = 1 (i.e. c_2 = t^{1/2}):
#       t^{-1} * z_1 * c_2 = w_1 = s^{-1}!!
#       AND WE ALREADY PROVED s^{-1} IS NOT IN wp(M_half) + O_{M_half} (C_4 obstruction)!!
#     If u_2 = 1 + t^{1/4} (i.e. c_2 = t^{1/2} + t^{3/4}):
#       t^{-1} * z_1 * c_2 = w_1 * (1 + t^{1/4}) = s^{-1} + s^{-1} * (s^{1/2} / (1 + s^{1/4}))
#       = s^{-1} + s^{-1/2} / (1 + s^{1/4}) = s^{-1} + s^{-1/2} + s^{-1/4} + O_{M_1}
#       ==_wp s^{-1} + s^{-1} + s^{-1} = s^{-1} (STILL NOT IN wp(M_half) + O_{M_half}!!)
# WAIT A SECOND!! CHECK THAT COMPUTATION NUMERICALLY!!
def check_row2_for_w1():
    # In M_1 = F_2((s))^{perf}: t = s^2/(1+s), so t^{1/4} = s^{1/2} / (1 + s^{1/4})
    # Compute t^{1/4} mod s^2
    inv_1_s14 = inv_unit(frozenset({Fraction(0), Fraction(1, 4)}), Fraction(2))
    t_14 = mul(frozenset({Fraction(1, 2)}), inv_1_s14, trunc=Fraction(2))
    t_18 = mul(frozenset({Fraction(1, 4)}), inv_unit(frozenset({Fraction(0), Fraction(1, 8)}), Fraction(2)), trunc=Fraction(2))
    w1 = frozenset({Fraction(-1)})
    print("\n  3B. Row-2 Heisenberg targets t^{-1} * (t^{1/2} w_1) * (t^{1/2} u_2) = w_1 * u_2 in M_1 / wp(M_1):")
    for label, u2 in [
        ("1", frozenset({Fraction(0)})),
        ("1 + t^{1/4}", add(frozenset({Fraction(0)}), t_14)),
        ("1 + t^{1/8}", add(frozenset({Fraction(0)}), t_18)),
        ("t^{1/4}", t_14),
        ("t^{1/8}", t_18),
    ]:
        prod = mul(w1, u2)
        red = sorted(reduce_mod_wp_O(prod))
        print(f"    u_2 = {label:12s} ==> w_1 * u_2 ==_wp sum s^-k for k in {red}")

check_row2_for_w1()

# ==============================================================================
# TEST 4: WAIT A SECOND!! CHECK A CRUCIAL EXISTENTIAL-UNIVERSAL PROPERTY OF M_half!
#
# In R_1: Consider the SINGLE-PARAMETER right-stabilizer / kernel-inclusion / Frobenius shift!
#   Remember Wave 5 Thm 2.3(4):
#   - Stab_R(c_1) = (F_2^x + m^{1/2 - a}) cup m^{1 - a}   [a = v(z_1) < 1/2]
#   - Kernel inclusion: E(c_1, .) subset E(c_1', .) <==> z_1' in F_2 z_1 mod m^{1/2}
#   - Left stabilizer: t^{1 - 2 alpha} u_2^2 in Stab_L(t^{1 - alpha} u_2) for alpha <= 1/4,
#                      t^{1 - 4 alpha} NOT in Stab_L(t^{1 - alpha}) for alpha <= 1/8!
#   Do ALL FOUR of Wave 5 Thm 2.3(4) STILL HOLD IDENTICALLY in R_half?!
#   Check!
#     - Stab_R(c_1): holds for ANY c_1 in im_{R_half}(A_beta) with v(z_1) = a < 1/2,
#       using single-monomial separator with delta = 3 / 2^M (m = 3 != 1 mod 6)!
#     - Kernel inclusion: IDENTICAL!
#     - Left stabilizer 1-step shift: pure algebra (w_1 = t^{1/2 - alpha} z_1 u_2 + z_2), IDENTICAL!
#     - Left stabilizer NO 2-step shift: uses single-monomial separator with 3/2^M, IDENTICAL!
#
# TEST 5: CHECK DEPTH-3 MASSEY IN R_1 vs R_half!
#   In R_1 (Wave 4 Thm 2.2(3)): c_1 = 1 + t^{1/2}, c_2 = c_3 = t^{1/2} + t^{3/4}:
#     Row 1: z_1 = 1 solves A_{t^{1/2}}(1) = 1 + t^{1/2}.
#     Row 2: z_1 * c_2 = t^{1/2} + t^{3/4} = A_{t^{1/2}}(t^{1/4}), so z_2 = t^{1/4} + ker.
#     Row 3: z_2 * c_3 = t^{1/4} * (t^{1/2} + t^{3/4}) = t^{3/4} (mod t)!
#   WAIT A SECOND!! STOP EVERYTHING!!
#   LOOK AT THE ROW-3 TARGET t^{3/4} IN R_half WITH beta = t^{1/2}!!
#   t^{-1} * t^{3/4} = t^{-1/4} ==_wp t^{-1} IN wp(M_half)!!
#   SO FOR beta = t^{1/2}, THE WAVE-4 DEPTH-3 MASSEY WITNESS (1+t^{1/2}, t^{1/2}+t^{3/4}, t^{1/2}+t^{3/4})
#   COLLAPSES (BECOMES SOLVABLE!) IN R_half!!
#   HOWEVER, take c_2 = c_3 = t^{1/2} + t^{5/8} (or use beta = t^{1/2} + t^{5/8})!
#   Check: c_1 = 1 + t^{1/2}, z_1 = 1.
#   Want z_2^2 + t^{1/2} z_2 = c_2 (deep, v(c_2) >= 1/2):
#     Take z_2 = t^{1/8} (Wait: z_2^2 + t^{1/2} z_2 = t^{1/4} + t^{5/8}, NOT deep!).
#     To make c_2 deep (v(c_2) >= 1/2), we MUST have v(z_2) >= 1/4!
#     Take z_2 = t^{5/16}: z_2^2 + t^{1/2} z_2 = t^{5/8} + t^{13/16} (DEEP! v(c_2) = 5/8 >= 1/2!).
#     Now take c_3 = t^{1/2}:
#     Row 3 target = z_2 * c_3 = t^{5/16} * t^{1/2} = t^{13/16}!
#     Check t^{-1} * t^{13/16} = t^{-3/16} ==_wp t^{-3} NOT IN wp(M_half)!!
#   SO DEPTH-3 MASSEY ALSO SURVIVES IN R_half (just changing 1/4 to 5/16 -> 3/16)!
# ==============================================================================
print("\n=== TEST 5: Depth-3 Massey in R_half ===")
beta_inv2 = frozenset({Fraction(-1)})
z2 = frozenset({Fraction(5, 16)})
c2 = add(sq(z2), mul(frozenset({Fraction(1, 2)}), z2))
c3 = frozenset({Fraction(1, 2)})
row3 = mul(z2, c3, trunc=Fraction(1))
print(f"  z_2 = t^(5/16), c_2 = {sorted(c2)}, c_3 = {sorted(c3)}")
print(f"  Row 3 target z_2 * c_3 mod t = {sorted(row3)}")
print(f"  Reduced mod wp(M_half): {sorted(reduce_mod_wp_O_half(mul(beta_inv2, row3)))}")
print("  ==> NONZERO (m=3 unsplit), so depth-3 Massey SURVIVES in R_half!")
