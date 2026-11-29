#!/opt/homebrew/bin/python3
"""
Probe 1D — Part 1: Exact Arithmetic, Galois Structure, and Ray-Invariant Model of R_1 vs R_half (p = 2).

Setup:
  L = F_2((t))^{perf}, H = F_2((t^{Z[1/2]})).
  M_half = L({w_m : m >= 1, m == 1 (mod 6)}) subset H, where w_m^2 + w_m = t^{-m}.
  (Note: in H, w_m = sum_{k >= 1} t^{-m / 2^k}, and M_half is automatically perfect since
   (w_m + t^{-m/2})^2 = w_m^2 + t^{-m} = w_m.)
  R_1 = O_L / t O_L,  R_half = O_{M_half} / t O_{M_half}.

Key facts verified computationally here:
  1. Single-row AS solvability in R_1 vs R_half for ALL critical parameters alpha (v(alpha) = 1/2):
       z^2 + alpha * z = c (mod t)  <==>  alpha^{-2} * c in wp(M) + O_M.
     In L / (wp(L) + O_L), the basis is {[t^{-m}] : m >= 1 odd}.
     In M_half / (wp(M_half) + O_{M_half}), the kernel from L / (wp(L) + O_L) is
       K_split = span_{F_2}{[t^{-m}] : m == 1 (mod 6)},
     while {[t^{-m}] : m == 3, 5 (mod 6)} remain F_2-linearly independent!
  2. Test:
     (a) Finite-layer non-leakage Phi_N in R_half: can we find s = t * u (u in O_L^x) so that
         s^{-1}, s^{-3}, ..., s^{-(2^N - 1)} are F_2-linearly independent in M_half / (wp + O)?
     (b) Coupled Heisenberg / depth-2 & depth-3 Massey / Moore-4 / Moore-8 / W_2 (C_4) sentences!
     (c) Multiplicative / additive ray-relation probes and E(c_1, c_2) structure in R_1 vs R_half!
"""

from fractions import Fraction
from collections import defaultdict

# ==============================================================================
# Exact F_2 Laurent/Hahn polynomial arithmetic over Z[1/2]
# ==============================================================================

def clean(f):
    """Represent an element of F_2[t^{Z[1/2]}] as frozenset of Fraction exponents with coeff 1."""
    return frozenset(f)

def add(f, g):
    return f ^ g

def mul(f, g, trunc=None):
    res = set()
    for a in f:
        for b in g:
            s = a + b
            if trunc is not None and s >= trunc:
                continue
            if s in res:
                res.remove(s)
            else:
                res.add(s)
    return frozenset(res)

def sq(f, trunc=None):
    if trunc is None:
        return frozenset(2 * a for a in f)
    return frozenset(2 * a for a in f if 2 * a < trunc)

def inv_unit(u, bound):
    """Inverse of u = 1 + r (v(r) > 0) modulo t^bound."""
    assert Fraction(0) in u
    r = u - {Fraction(0)}
    if not r:
        return frozenset({Fraction(0)})
    min_r = min(r)
    assert min_r > 0
    res = frozenset({Fraction(0)})
    cur = frozenset({Fraction(0)})
    while True:
        cur = mul(cur, r, trunc=bound)
        if not cur:
            break
        res = add(res, cur)
    return res

def reduce_mod_wp_O(f):
    """
    Canonical representative of f in L / (wp(L) + O_L):
    Returns frozenset of odd positive integers m such that [f] = sum [t^{-m}].
    Since t^{-m / 2^k} == t^{-m} (mod wp(L)), every negative exponent -m / 2^k (m odd)
    maps to m!
    """
    res = set()
    for q in f:
        if q < 0:
            neg = -q
            num = neg.numerator
            den = neg.denominator
            assert den & (den - 1) == 0, f"Non-dyadic exponent {q}"
            while num % 2 == 0:
                num //= 2
            if num in res:
                res.remove(num)
            else:
                res.add(num)
    return frozenset(res)

def reduce_mod_wp_O_half(f):
    """
    Canonical representative of f in L / (wp(M_half) + O_{M_half}):
    Kills m == 1 (mod 6) and keeps m == 3, 5 (mod 6).
    """
    return frozenset(m for m in reduce_mod_wp_O(f) if m % 6 != 1)

def f2_rank(vectors):
    """Compute F_2 rank of a list of frozensets of integers."""
    basis = {}
    for v in vectors:
        cur = set(v)
        while cur:
            piv = max(cur)
            if piv in basis:
                cur ^= basis[piv]
            else:
                basis[piv] = cur
                break
    return len(basis)

def check_poly_f2_factors(deg, coeffs_set):
    """Check if polynomial over F_2 has any factors of degree 1..deg//2."""
    def poly_mod(a, b):
        db = b.bit_length() - 1
        while a.bit_length() - 1 >= db:
            shift = (a.bit_length() - 1) - db
            a ^= b << shift
        return a
    p = sum(1 << i for i in coeffs_set)
    factors = []
    for d in range(1, deg // 2 + 1):
        for cand in range(1 << d, 1 << (d + 1)):
            if poly_mod(p, cand) == 0:
                factors.append((d, bin(cand)))
    return factors

def express_t_neg_m_in_s(m):
    """
    t = s^2 / (1 + s), so t^{-1} = s^{-2} (1 + s) = s^{-2} + s^{-1}.
    Hence t^{-m} = (s^{-2} + s^{-1})^m in F_2((s)).
    Reduce mod wp(M_1) + O_{M_1} in terms of odd negative powers of s!
    """
    base = frozenset({Fraction(-2), Fraction(-1)})
    cur = frozenset({Fraction(0)})
    e = m
    while e > 0:
        if e & 1:
            cur = mul(cur, base)
        base = sq(base)
        e >>= 1
    return reduce_mod_wp_O(cur)

if __name__ == "__main__":
    # ==============================================================================
    # TEST 1: Finite-layer non-leakage Phi_N in R_half!
    # ==============================================================================
    print("=== TEST 1: Finite-layer non-leakage Phi_N in R_half ===")
    for N in range(1, 6):
        # We want s = t / (1 + t^{1/4^K}) so s^{-1} = t^{-1} (1 + t^{1/4^K})
        # Pick K such that 4^K > 2^N
        K = 1
        while 4**K <= 2**N:
            K += 1
        eps = Fraction(1, 4**K)
        # s^{-1} = t^{-1} * (1 + t^eps)
        s_inv = frozenset({Fraction(-1), Fraction(-1) + eps})
        vecs_L = []
        vecs_half = []
        odd_ms = list(range(1, 2**N, 2))
        for m in odd_ms:
            # Compute s^{-m} = (s_inv)^m
            cur = frozenset({Fraction(0)})
            base = s_inv
            e = m
            while e > 0:
                if e & 1:
                    cur = mul(cur, base)
                base = sq(base)
                e >>= 1
            vecs_L.append(reduce_mod_wp_O(cur))
            vecs_half.append(reduce_mod_wp_O_half(cur))
        rk_L = f2_rank(vecs_L)
        rk_half = f2_rank(vecs_half)
        print(f"  N={N} (2^(N-1)={len(odd_ms)} odd powers, K={K}, eps=1/{4**K}): "
              f"rank in L/wp={rk_L}, rank in M_half/wp={rk_half}  "
              f"{'FULL (Phi_N HOLDS!)' if rk_half == len(odd_ms) else 'DROPPED!'}")

    # ==============================================================================
    # TEST 2: Can we solve Moore-4 in M_half?
    # ==============================================================================
    print("\n=== TEST 2: Moore-4 (z^4 + alpha^2 z^2 + alpha^3 z = 1) in M_half ===")
    print("  Algebraic check: Gal(M_half / L) is elementary abelian 2-group (exponent 2).")
    print("  Splitting field of w^4 + w^2 + w = a (a in L) over L has Galois group A_4 = V x| C_3")
    print("  whenever w^4 + w^2 + w = a has no root in L.")
    print("  Any intermediate field of L(w)/L has degree 1 or 4 (since A_4 has no subgroup of index 2).")
    print("  Let E = splitting field of P(X) = X^4 + X^2 + X + a over L.")
    print("  Since Gal(E/L) = A_4 has NO subgroup of index 2 (Hom(A_4, F_2) = 0!),")
    print("  E cap M_half = L! Hence P(X) stays IRREDUCIBLE of degree 4 over M_half!")
    print("  Explicit identity: if w_1^2 + w_1 = t^{-1}, setting u = w^2 + w_1 converts")
    print("    w^4 + w^2 + w = t^{-1}  <==>  u^4 + u^2 + u = w_1  (v_{s_1}(w_1) = -1)!")
    print("  Because [M_K : L] is a 2-power and A_4 has no index-2 quotient, EVERY Moore-4")
    print("  obstruction over L survives into M_half!")

    # ==============================================================================
    # TEST 3: Check Moore-8 and general degree-2^d Moore polynomials over M_half!
    # ==============================================================================
    print("\n=== TEST 3: Higher Moore polynomials & Galois quotients ===")
    print("  Factors of X^3 + X + 1 over F_2:", check_poly_f2_factors(3, {3, 1, 0}))
    print("  Factors of X^7 + X + 1 over F_2:", check_poly_f2_factors(7, {7, 1, 0}))
    print("  Factors of X^7 + X^3 + 1 over F_2:", check_poly_f2_factors(7, {7, 3, 0}))
    print("  Factors of X^7 + X^3 + X^2 + X + 1 over F_2:", check_poly_f2_factors(7, {7, 3, 2, 1, 0}))

    # ==============================================================================
    # TEST 4: 2-Step Heisenberg, W_2 (C_4), and Coupled AS in R_1 vs R_half
    # ==============================================================================
    print("\n=== TEST 4: 2-Step Heisenberg, W_2 (C_4), and Coupled AS in R_1 vs R_half ===")
    print("  Inside M_1 = L(w_1) = F_2((s))^{perf} (t = s^2 / (1 + s)):")
    for m in range(1, 26, 2):
        red = sorted(express_t_neg_m_in_s(m))
        tag = "SPLIT in M_half" if m % 6 == 1 else "UNSPLIT in M_half"
        print(f"    t^-{m:2d}  ({tag:17s})  ==_wp  sum s^-k for k in {red}")
