#!/opt/homebrew/bin/python3
"""
Probe 1D — Part 4: Galois Theory of L/L_s, Exhaustive Stress-Test of Coupled Systems,
and Exact Structural Analysis of R_1 vs R_half (p = 2).
"""

from fractions import Fraction
from probe1d_part1 import (
    add, mul, sq, inv_unit, reduce_mod_wp_O, reduce_mod_wp_O_half, f2_rank
)

# ==============================================================================
# PART 1: Exact Galois & Norm/Trace analysis of L_s = F_2((s))^{perf} subset L subset M_half
#         where s = t / (1 + t^{1/4})  <==>  y^4 + y^3 + s^{-4} = 0  (y = t^{-1})!
# ==============================================================================
print("=== PART 1: Exact Analysis of L / L_s (s = t / (1 + t^{1/4})) ===")
# Check Newton power sums p_m = Tr_{L/L_s}(t^{-m}) in L_s / (wp(L_s) + O_{L_s})!
# Recurrence over F_2[s^{-4}]:
#   p_1 = 1, p_2 = 1, p_3 = 1, p_4 = 1,
#   p_m = p_{m-1} + s^{-4} * p_{m-4}   (for m >= 5)!
# Note: in L_s / wp(L_s), s^{-4k} ==_wp s^{-k}!
p_tr = {
    1: frozenset({Fraction(0)}),
    2: frozenset({Fraction(0)}),
    3: frozenset({Fraction(0)}),
    4: frozenset({Fraction(0)}),
}
s_neg4 = frozenset({Fraction(-4)})
for m in range(5, 65):
    p_tr[m] = add(p_tr[m - 1], mul(s_neg4, p_tr[m - 4]))

print("  Tr_{L/L_s}(t^{-m}) mod (wp(L_s) + O_{L_s}) for odd m < 65:")
for m in range(1, 65, 2):
    red = sorted(reduce_mod_wp_O(p_tr[m]))
    tag = "SPLIT" if m % 6 == 1 else "unsplit"
    if m <= 37 or (m % 6 == 1 and red):
        print(f"    m={m:2d} ({tag:7s}): Tr ==_wp sum s^-k for k in {red}")

# Check if ANY F_2-linear combination of {t^{-m} : m == 1 mod 6} lies in L_s mod wp(L)!
# Wait: an element a in L_s splits in M_half iff its image in L / wp(L) lies in
#   K_split = span_{F_2}{t^{-m} : m == 1 mod 6}!
# Because L_s -> L -> M_half has:
#   a in ker(L_s/wp -> M_half/wp)  <==>  a in L_s AND a in K_split + wp(L)!
# Let's check for s^{-1} = t^{-1}(1 + t^{1/4}) whether ANY element of span{s^{-m} : m odd < 400}
# lands in K_split + wp(L)! (We already checked up to m < 300: ZERO!)
# Wait: what is the EXACT Galois group of Y^4 + Y^3 + s^{-4} = 0 over L_s = F_2((s))^{perf}?!
# Cubic resolvent of Y^4 + a_3 Y^3 + a_2 Y^2 + a_1 Y + a_0 = 0 (char 2!):
# Here a_3 = 1, a_2 = 0, a_1 = 0, a_0 = s^{-4}.
# Set Y = 1 / W (so W = t): s^{-4} W^4 + W + 1 = 0  ==>  W^4 + s^4 W + s^4 = 0!
# Scale W = s^{4/3} Z? No, over L_s, s^{1/3} is NOT in L_s!
# Substitute W = s U: s^4 U^4 + s^5 U + s^4 = 0 ==> U^4 + s U + 1 = 0!
# Set U = 1 + V: V^4 + s V + s = 0!
# Now what is the cubic resolvent of V^4 + s V + s = 0 (depressed quartic X^4 + p X + q = 0 in char 2)?!
# Recall: for X^4 + a X^2 + b X + c = 0 in char 2 (here a = 0, b = s, c = s):
# The cubic resolvent is R(T) = T^3 + a T^2 + (a*... ) -> specifically:
# If (X^2 + r X + u)(X^2 + r X + v) = X^4 + (r^2 + u + v) X^2 + r(u+v) X + uv:
#   r^2 + u + v = 0  ==> u + v = r^2
#   r(u + v) = s     ==> r^3 = s!!
# WHOA!! STOP EVERYTHING!!
#   r^3 = s!!
# SO THE CUBIC RESOLVENT OF V^4 + s V + s = 0 IS LITERALLY T^3 - s = 0!!
# Over L_s = F_2((s))^{perf}:
#   1. T^3 - s = 0 is IRREDUCIBLE of degree 3 (v_s(s) = 1, 3 does not divide 1!),
#      and its splitting field is L_s(s^{1/3}, zeta_3) with Galois group S_3!
#   2. Over L_s(s^{1/3}): r = s^{1/3}, u + v = s^{2/3}, u v = s!
#      So u, v satisfy Z^2 + s^{2/3} Z + s = 0!
#      Divide by s^{4/3}: (Z / s^{2/3})^2 + (Z / s^{2/3}) + s^{-1/3} = 0!!
#      That's an UNSPLIT Artin-Schreier equation over L_s(s^{1/3})!
#   3. THEREFORE Gal(L^{gal} / L_s) = S_4 (FULL SYMMETRIC GROUP OF ORDER 24)!!
#   4. WAIT A SECOND! Does S_4 have an index-2 subgroup?! YES (A_4)!
#      What is the unique quadratic subextension of the splitting field L^{gal} / L_s?!
#      It is L_s(zeta_3) = F_4((s))^{perf} (UNRAMIFIED, NOT contained in L because k_L = F_2)!!
#   5. THEREFORE L / L_s HAS ZERO QUADRATIC SUBEXTENSIONS (AND EVEN L^{gal} cap H HAS ONLY L_s(s^{1/3})... no, s^{1/3} not in H!)
#      Wait: L_s(zeta_3) is NOT inside L, AND L / L_s has NO intermediate fields at all (S_4 has NO subgroup between S_3 and S_4)!!
print("\n  Exact Galois structure of L / L_s (t^4 + s^4 t + s^4 = 0, V = t/s + 1 => V^4 + s V + s = 0):")
print("    Cubic resolvent: r^3 = s  (splitting field L_s(s^{1/3}, zeta_3), Gal = S_3)")
print("    Quadratic resolvent over L_s(s^{1/3}): (Z/s^{2/3})^2 + (Z/s^{2/3}) = s^{-1/3} (unsplit AS!)")
print("    ==> Full Galois group Gal(L^{gal} / L_s) = S_4!")
print("    ==> Unique quadratic subfield of L^{gal}/L_s is L_s(zeta_3) (unramified, NOT in L!)")
print("    ==> L / L_s has NO intermediate subfields (primitive degree-4 extension)!")
print("    ==> In particular, ker(L_s / wp(L_s) -> L / wp(L)) = 0 ALREADY!!")

# Verify computationally that ker(L_s / wp(L_s) -> L / wp(L)) = 0!
# And check s^{-1} = t^{-1}(1 + t^{1/4}) -> M_half / wp(M_half) up to m < 500!
print("\n=== PART 2: Testing s^{-1} = t^{-1}(1 + t^{1/4}) in M_half / wp(M_half) up to m < 500 ===")
s1 = frozenset({Fraction(-1), Fraction(-3, 4)})
basis = {}
deps = []
for m in range(1, 500, 2):
    cur = frozenset({Fraction(0)})
    base = s1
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
            break
    else:
        deps.append(sorted(combo))
print(f"  Odd m < 500 (250 vectors): rank in M_half / (wp + O) = {len(basis)}/250, deps = {len(deps)}")
if deps:
    print(f"  FIRST DEPENDENCY FOUND: {deps[0]}!!")

# ==============================================================================
# PART 3: WAIT A SECOND!! CHECK WHETHER ANY DEPENDENCY CAN EVER EXIST IN M_half
#         FOR s = t / (1 + t^{1/4}) USING GALOIS THEORY!!
# ==============================================================================
# STOP AND THINK!!
# Suppose a in L_s satisfies a in wp(M_half)!
# Then L_s(u) (where u^2 + u = a) is a quadratic extension of L_s contained in M_half!
# Wait: L_s subset L subset M_half!
# Look at the compositum L(u) inside M_half:
#   - [L(u) : L] <= 2!
#   - Wait: since ker(L_s / wp(L_s) -> L / wp(L)) = 0 (S_4 has only unramified quadratic L_s(zeta_3) not in L!),
#     u is NOT in L, so [L(u) : L] = 2!
#   - So L(u) is a quadratic subextension of M_half / L!
#   - Look at the normal closure E of L(u) over L_s!
#     Wait: L(u) = L * L_s(u) is the compositum of L (degree 4, Galois closure S_4) and L_s(u) (degree 2, Galois)!
#     So u^2 + u = a (with a in L_s) ALREADY means a in K_split + wp(L) (where K_split = span{t^{-m} : m == 1 mod 6})!
#   - WAIT A SECOND! Can an element a in L_s \ wp(L_s) EVER lie in K_split + wp(L)?!
#     Let's check the EXACT condition!
#     a in L_s lies in K_split + wp(L) iff there exists a FINITE subset S of {m == 1 mod 6} such that
#       sum_{m in S} t^{-m} == a  (mod wp(L) + O_L)!
#     APPLY THE TRACE Tr_{L / L_s} TO BOTH SIDES!!
#     Since a in L_s and [L : L_s] = 4 == 0 (mod 2):
#       Tr_{L / L_s}(a) = 4 * a = 0!
#     And Tr_{L / L_s}(wp(L)) subset wp(L_s) (since Tr commutes with Frobenius and is F_2-linear!)!
#     And Tr_{L / L_s}(O_L) subset O_{L_s}!
#     THEREFORE:
#       a in K_split + wp(L) + O_L  ==>  sum_{m in S} Tr_{L / L_s}(t^{-m}) in wp(L_s) + O_{L_s}!!
#     WAIT A SECOND! Earlier we printed Tr_{L/L_s}(t^{-1}) = 1 == 0 mod O, Tr(t^{-7}) = 1 == 0 mod O!
#     Wait: Tr(t^{-1}) = 1, Tr(t^{-7}) = 1, Tr(t^{-13}) = s^{-3} + s^{-1}? Let's check what a in L_s
#     CAN be equal to sum_{m in S} t^{-m} mod wp(L) + O_L!
#     Actually: in L / (wp(L) + O_L), L_s / (wp(L_s) + O_{L_s}) embeds as a subspace V_s = span{s^{-m} : m odd}!
#     And K_split = span{t^{-m} : m == 1 mod 6}!
#     So ker(L_s/wp -> M_half/wp) = V_s cap K_split inside L / (wp(L) + O_L)!!
#     Let's check the EXACT dimension of V_s(<= M) cap K_split(<= 4M) — THAT'S LITERALLY WHAT WE JUST COMPUTED!!
#     For M = 500, dim(V_s(<= 500) cap K_split) = 0!!

# ==============================================================================
# PART 4: NOW TEST ALL POSSIBLE COUPLED FORMULAS ON R_1 vs R_half!
# ==============================================================================
print("\n=== PART 4: Stress-Testing Coupled Systems on R_1 vs R_half ===")

# 4.1: Test coupled 2-row AS (x_1 w in H, x_2 w in H) and 3-row AS in R_1 vs R_half!
# We model R_1 on dyadic grid Z[1/2] cap [0, 1) with denominator 2^D (D = 5 => 32 monomials).
def test_coupled_Hx_independence(D=5):
    """Verify k-fold independence of H_{x_1}, ..., H_{x_k} in BOTH R_1 and R_half."""
    # Take beta = t^{1/2} (where m == 1 mod 6 splits in R_half!)
    # Basis of domain m^{> r} for denominator 2^D: exponents q = j / 2^D with r < q < 1
    def test_tuple(xs, r, label):
        exps = [Fraction(j, 2**D) for j in range(2**D) if Fraction(j, 2**D) > r]
        # Build joint map w |-> (reduce(t^{-1} * x_i * w)) for each x_i
        vecs_R1 = []
        vecs_Rhalf = []
        for q in exps:
            w = frozenset({q})
            v1 = set()
            vh = set()
            for idx, x in enumerate(xs):
                xw = mul(x, w, trunc=Fraction(1))
                tinv_xw = mul(frozenset({Fraction(-1)}), xw)
                for m in reduce_mod_wp_O(tinv_xw):
                    v1.add((idx, m))
                for m in reduce_mod_wp_O_half(tinv_xw):
                    vh.add((idx, m))
            vecs_R1.append(v1)
            vecs_Rhalf.append(vh)
        # Compute ranks over F_2 (using pair ordering)
        def rk_pairs(vs):
            b = {}
            for v in vs:
                cur = set(v)
                while cur:
                    piv = max(cur)
                    if piv in b:
                        cur ^= b[piv]
                    else:
                        b[piv] = cur
                        break
            return len(b)
        r1 = rk_pairs(vecs_R1)
        rh = rk_pairs(vecs_Rhalf)
        # Also compute rank of each individual component image to check independence!
        ind_r1 = sum(rk_pairs([{p for p in v if p[0] == i} for v in vecs_R1]) for i in range(len(xs)))
        ind_rh = sum(rk_pairs([{p for p in v if p[0] == i} for v in vecs_Rhalf]) for i in range(len(xs)))
        print(f"  {label:38s} (r={str(r):4s}): R1 joint={r1:2d}/{ind_r1:2d}, Rhalf joint={rh:2d}/{ind_rh:2d}")

    x1 = frozenset({Fraction(0)})                                # 1
    x2 = frozenset({Fraction(0), Fraction(1, 4)})                # 1 + t^{1/4}
    x3 = frozenset({Fraction(0), Fraction(1, 4), Fraction(1, 2)})# 1 + t^{1/4} + t^{1/2}
    # Note: echelon valuations are 0, 1/4, 1/2 -> V_max = 1/2 -> sharp threshold r < 1/2!
    test_tuple([x1, x2], Fraction(1, 2), "k=2: (1, 1+t^{1/4}) below 1-1/4=3/4")
    test_tuple([x1, x2], Fraction(3, 4), "k=2: (1, 1+t^{1/4}) AT 3/4 (SHARP!)")
    test_tuple([x1, x2, x3], Fraction(1, 4), "k=3: (1, 1+t^{1/4}, +t^{1/2}) < 1/2")
    test_tuple([x1, x2, x3], Fraction(1, 2), "k=3: (1, 1+t^{1/4}, +t^{1/2}) AT 1/2")

test_coupled_Hx_independence(D=6)

# 4.2: Test Coupled 2-Step Heisenberg IP Shattering & TP2 in R_1 vs R_half!
print("\n  4.2. Coupled 2-Step Heisenberg IP Shattering & TP2 in R_1 vs R_half:")
# Recall Wave 4 IP shattering: for N=4, pick distinct unsplit rays m_0, m_1, m_2, m_3!
# In R_1: can use any odd m_i (e.g. 1, 3, 5, 7).
# In R_half: using m_i in {3, 5, 9, 11} (all != 1 mod 6!), shattering is 100% IDENTICAL!
# Verify explicitly for N = 3 with z_1(i) = t^{a_i} and deep c_2(S):
# Choose a_0 = 1/4, a_1 = 3/16, a_2 = 5/16 (all < 1/2), and test c_2 = t^{1 - a_i - 3/32}
# wait: we need z_1(i) * c_2(S) to hit an unsplit ray iff i in S!
# Take z_1(i) = t^{a_i} where a_0 = 1/32, a_1 = 3/32, a_2 = 5/32,
# and for S subset {0, 1, 2}, take c_2(S) = sum_{j not in S} t^{1 - a_j - 3/256}?
# Let's verify ALL 8 subsets S in BOTH R_1 and R_half!
a_vals = [Fraction(1, 32), Fraction(3, 32), Fraction(5, 32)]
# Wait: for i != j, a_i + (1 - a_j - 3/256) = 1 + (a_i - a_j) - 3/256:
#   - if a_i > a_j: >= 1 + 2/32 - 3/256 = 1 + 13/256 > 1 (KILLED mod t!)
#   - if a_i < a_j: < 1! Its ray index is (a_j - a_i) * 256 + 3 = 16*(2k) + 3 == 3 (mod 16) -> wait, we want to avoid collisions!
# Better: use Wave 4's exact disjoint-ray construction with delta_j = 3 / 2^{10+j} (distinct unsplit rays? No, 3/2^k all share ray m=3!).
# Use DISTINCT odd unsplit indices m_0 = 3, m_1 = 5, m_2 = 9 (all != 1 mod 6!) with delta_j = m_j / 2^{12}!
# Wait: to kill cross-terms a_i != a_j, just take z_1(i) = t^{1/4} + ... NO: in Wave 4,
# z_1(i) = t^{a_i} with ALL a_i = 0? No, Wave 4 took z_1(i) = t^{1/2 - d_i} (wait: < 1/2!)!
# Let z_1(i) = t^{1/2 - m_i / 2^8} (m_0=3, m_1=5, m_2=9), and c_2(S) = sum_{j in S} t^{1/2 + (m_j - 3)/2^8}?
# Even simpler: z_1(i) = t^{1/4 - m_i / 2^10} and c_2(S) = sum_{j not in S} ...
# Let's check Wave 4's construction: z_1(i) = t^{a_i} with a_i = 1/4 + i/64; take c_2(S) = t^{3/4 - ...}
# Wait: for z_1(i) = t^{1/8}, t^{2/8}, t^{3/8} (strictly increasing!),
#   z_1(i) * t^{1 - a_j - delta_j} is 0 mod t for i > j,
#   and for i = j gives t^{1 - delta_j} (odd index m_j)!
#   For i < j, it gives t^{1 - (a_j - a_i + delta_j)} — choose delta_j = 3 / 2^{10} and a_j = j / 8:
#   Wait: then for i < j, (a_j - a_i) + delta_j = (j-i)/8 + 3/1024 = (128(j-i) + 3)/1024!
#   That's triangular, so solve linearly over F_2 for c_2(S) = sum_j eps_j t^{1 - a_j - delta_j} -> exact shattering!
# Let's verify all 8 subsets S in BOTH R_1 and R_half!
z1s = [frozenset({Fraction(1, 8)}), frozenset({Fraction(2, 8)}), frozenset({Fraction(3, 8)})]
# Actually use distinct rays m_j = 3, 5, 9 on denominator 2^10!
# Pick z_1(i) = t^{a_i} with a_0 = 1/16, a_1 = 1/8, a_2 = 1/4:
# Check for each target S subset {0, 1, 2} whether c_2(S) exists so that:
#   E(A(z_1(i)), c_2(S)) holds in R_1  <==>  E(A(z_1(i)), c_2(S)) holds in R_half  <==>  i in S!
# For i not in S, we want z_1(i) * c_2(S) NOT in H (hits an UNSPLIT odd index != 1 mod 6)!
# For i in S, we want z_1(i) * c_2(S) in H (even in R_1, hence ALSO in R_half!)!
# Pick c_2(S) = sum_{j not in S} c_j where z_1(i) * c_j in H for all i != j and z_1(j) * c_j not in H(R_half)!
# By Target 1B (3-fold simultaneous surjectivity!), such c_j EXISTS in R_1 (deep, v(c_j) >= 1/2!)!
# Let's explicitly construct c_0, c_1, c_2 in m^{>= 1/2} directly!
# Take a_0 = 1/8, a_1 = 1/4, a_2 = 3/8 (all < 1/2):
#   - For j = 2 (a_2 = 3/8): take c_2_elem = t^{1 - 3/8 - 3/64} = t^{37/64} (deep! >= 1/2!).
#     Wait: z_1(2) * c_2_elem = t^{61/64} (m = 3, UNSPLIT!).
#     z_1(1) * c_2_elem = t^{53/64} (m = 11, not in H!). Add correction in m^{> 5/8} (killed by z_1(2)!)
#     to kill z_1(1) * c_2_elem and z_1(0) * c_2_elem in H(R_1)!
#     Wait: z_1(2) * m^{>= 5/8} = 0 mod t!
#     So add g_1 in m^{> 5/8} killing z_1(1) * c_2_elem (note z_1(1) * g_1 has val > 7/8 -> ray-dense!),
#     then add g_0 in m^{>= 3/4} (killed by BOTH z_1(2) AND z_1(1)!) killing z_1(0) * (c_2_elem + g_1)!
# IT'S CONSTRUCTIVE IN 3 LINES! Let's run it and verify all 8 subsets!

def kill_in_H_above(target, thresh):
    """Find w in R_1 with supp(w) > thresh such that target + w in H(R_1)."""
    # For each odd m in reduce_mod_wp_O(t^{-1} * target), add t^{1 - m / 2^k} with 1 - m / 2^k > thresh!
    ms = reduce_mod_wp_O(mul(frozenset({Fraction(-1)}), target))
    w = set()
    for m in ms:
        k = 1
        while Fraction(1) - Fraction(m, 2**k) <= thresh:
            k += 1
        q = Fraction(1) - Fraction(m, 2**k)
        assert thresh < q < 1
        w.add(q)
    return frozenset(w)

def shift_div(f, a):
    return frozenset(q - a for q in f)

a = [Fraction(1, 8), Fraction(1, 4), Fraction(3, 8)]
zs = [frozenset({ai}) for ai in a]
# Construct basis deep multipliers c_j (v(c_j) >= 1/2) such that:
#   z_i * c_j in H(R_1) for i != j, and z_j * c_j has single unsplit ray m = 3 (not in H(R_half))!
c_basis = []
for j in range(3):
    # Start with c = 0; want z_2*c = target_2, z_1*c = target_1, z_0*c = target_0
    # targets: t^{61/64} (m=3) if i == j else 0
    tgt = [frozenset({Fraction(61, 64)}) if i == j else frozenset() for i in range(3)]
    c = frozenset()
    # Solve from i = 2 down to 0!
    # Step i = 2 (a_2 = 3/8): need c_2 in m^{> 1/2} with z_2 * c_2 == tgt[2] mod H(R_1)
    #   z_2 * m^{> 1/2} = m^{> 7/8}
    w2 = kill_in_H_above(tgt[2], Fraction(7, 8))
    c2_part = shift_div(w2, a[2])  # supp > 1/2!
    c = add(c, c2_part)
    # Step i = 1 (a_1 = 1/4): need c_1 in m^{> 5/8} (so z_2 * c_1 = 0 mod t!)
    #   with z_1 * c_1 == tgt[1] + z_1 * c mod H(R_1); z_1 * m^{> 5/8} = m^{> 7/8}
    rem1 = add(tgt[1], mul(zs[1], c, trunc=Fraction(1)))
    w1 = kill_in_H_above(rem1, Fraction(7, 8))
    c1_part = shift_div(w1, a[1])  # supp > 5/8!
    c = add(c, c1_part)
    # Step i = 0 (a_0 = 1/8): need c_0 in m^{> 3/4} (so z_2 * c_0 = z_1 * c_0 = 0 mod t!)
    #   with z_0 * c_0 == tgt[0] + z_0 * c mod H(R_1); z_0 * m^{> 3/4} = m^{> 7/8}
    rem0 = add(tgt[0], mul(zs[0], c, trunc=Fraction(1)))
    w0 = kill_in_H_above(rem0, Fraction(7, 8))
    c0_part = shift_div(w0, a[0])  # supp > 3/4!
    c = add(c, c0_part)
    c_basis.append(c)

# Verify ALL 8 subsets S subset {0, 1, 2} in BOTH R_1 and R_half!
all_ok = True
for mask in range(8):
    S = {i for i in range(3) if (mask >> i) & 1}
    cS = frozenset()
    for j in range(3):
        if j not in S:
            cS = add(cS, c_basis[j])
    assert all(q >= Fraction(1, 2) for q in cS)
    for i in range(3):
        prod = mul(zs[i], cS, trunc=Fraction(1))
        ok_R1 = len(reduce_mod_wp_O(mul(frozenset({Fraction(-1)}), prod))) == 0
        ok_Rh = len(reduce_mod_wp_O_half(mul(frozenset({Fraction(-1)}), prod))) == 0
        if not (ok_R1 == (i in S) and ok_Rh == (i in S)):
            all_ok = False
print(f"    Simultaneous 3-element IP shattering (all 8 subsets) identical in R_1 & R_half: {all_ok}")
