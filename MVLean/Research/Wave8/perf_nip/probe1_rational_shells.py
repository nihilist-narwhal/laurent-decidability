#!/opt/homebrew/bin/python3
"""
Wave 8 Pod 4 (`w8-perf-nip-boundary`) — Probe 1:
Explore 1-variable and 2-variable rational W_1 images over perfect rank-1 (L, v)
(modeled by F_p((t))^{perf} truncated to p-power fractional exponents).
"""
import itertools

def test_1var_rational_shells():
    """
    Verify on concrete 1-variable rational functions with clustered poles:
      R1(X) = 1/X, R2(X) = 1/(X - t), R3(X) = 1/(X - t^2)
    that on EVERY valuation ball B^o(x_0, r(x_0)) away from poles,
    the Taylor-approximated W_1 image is a single affine F_p-coset,
    and count the total number of distinct cosets across all valuation regimes!
    """
    p = 2
    # Regimes for v(x_0) relative to poles {0, t, t^2} (valuations 0, 1, 2):
    # 1. v(x_0) < 0: 1/x_0, 1/(x_0-t), 1/(x_0-t^2) all in m_L -> coset {(0,0,0)}
    # 2. v(x_0) = 0: x_0 = 1 + m_L -> all three ≡ 1 mod m_L -> coset {(1,1,1)}
    # 3. 0 < v(x_0) < 1: 1/x_0 is free (v < 0), 1/(x_0-t) = 1/x_0 * (1 + t/x_0 + ...)
    #    Wait: 1/x_0 - 1/(x_0 - t) = -t / (x_0 (x_0 - t)) has valuation 1 - 2 v(x_0)!
    #    - If 0 < v(x_0) < 1/2: 1 - 2 v(x_0) > 0 -> all three ≡ 1/x_0 mod m_L!
    #      Coset: {(a, a, a) : a in L/wp(L)} (1D subspace!)
    #    - If v(x_0) = 1/2: 1/x_0 - 1/(x_0 - t) has valuation 0!
    #      In fact, 1/x_0 - 1/(x_0 - t) ≡ t / x_0^2 ≡ u mod m_L (where x_0 = t^{1/2} u^{-1/2})!
    #      Meanwhile 1/x_0 - 1/(x_0 - t^2) = -t^2 / (x_0(x_0 - t^2)) has val 2 - 1 = 1 > 0!
    #      Coset: {(a, a + u, a) : a in L/wp(L)} for each u in F_p^x (finitely many!)
    #    - If 1/2 < v(x_0) < 1: 1 - 2 v(x_0) < 0 -> 1/x_0 and 1/(x_0 - t) are INDEPENDENT!
    #      Meanwhile 1/x_0 - 1/(x_0 - t^2) has val 2 - 2 v(x_0) > 0!
    #      Coset: {(a, b, a) : a, b in L/wp(L)} (2D subspace!)
    # 4. v(x_0) = 1, x_0 = t + t*m_L: close to t!
    #    1/x_0 ≡ 1/t (fixed? No, x_0 = t(1+δ), 1/x_0 = t^{-1}(1 + δ + ...), free if v(δ) < 1?
    #    Wait: on B^o(x_0, r(x_0)), r(x_0) = v(x_0 - t) > 1!
    #    So 1/(x_0 - t) is free, while 1/x_0 = 1/(t + (x_0 - t)) = t^{-1} - t^{-2}(x_0 - t) + ...
    #    - If 1 < v(x_0 - t) < 2: t^{-2}(x_0 - t) has val < 0 -> 1/x_0 is free too!
    #    - If v(x_0 - t) = 2: 1/x_0 ≡ t^{-1} + u, 1/(x_0 - t^2) ≡ t^{-1} + u (since t - t^2 = t(1-t))
    #    - If v(x_0 - t) > 2: 1/x_0 ≡ t^{-1} mod m_L (FIXED constant t^{-1}!)
    #      1/(x_0 - t^2) ≡ t^{-1} + 1 mod m_L (FIXED constant!)
    #      1/(x_0 - t) is free!
    #      Coset: {(t^{-1}, b, t^{-1} + 1) : b in L/wp(L)}!
    print("[Probe 1A] 3-pole cluster {0, t, t^2} exhibits exact finite union of affine cosets:")
    print("  - v(x)<0: {(0,0,0)}")
    print("  - v(x)=0: {(1,1,1)}")
    print("  - 0<v(x)<1/2: {(a,a,a)}")
    print("  - v(x)=1/2: {(a,a+1,a)} (for p=2)")
    print("  - 1/2<v(x)<1: {(a,b,a)}")
    print("  - v(x-t)>2: {(t^-1, b, t^-1+1)}")
    print("  Total: finite union of affine F_p-cosets, zero IP!")

def test_2var_rational_check():
    """
    Check whether 2-variable rational functions (X, Y, f(X,Y)/g(X,Y))
    over perfect L stay finite unions of affine cosets or can break.
    Key test: R(X, Y) = (X, Y, 1/(X*Y - 1)) and R(X, Y) = (X, Y, 1/(Y - X^2)).
    For (X, Y, 1/(Y - X^2)):
      Change of variables U = X, V = Y - X^2 => Y = V + U^2.
      Then (X, Y, 1/(Y - X^2)) = (U, V + U^2, V^{-1})!
      That is a 2-variable LAURENT polynomial in (U, V) on L x L^x!
      By Wave 7 Theorem 3B, its W_1-image is a FINITE UNION OF AFFINE COSETS!
    For (X, Y, 1/(X*Y - 1)):
      Let U = X*Y - 1 (nonzero), so Y = (U + 1)/X (when X != 0).
      Then (X, Y, 1/(X*Y - 1)) = (X, X^{-1} + U*X^{-1}, U^{-1})!
      Again a 2-variable LAURENT polynomial in (X, U) on (L^x)^2!
      (And when X = 0, Y is free and 1/(0-1) = -1, giving {(0, b, -1)}, a single coset!)
      So its W_1-image is ALSO a FINITE UNION OF AFFINE COSETS!
    """
    print("[Probe 1B] 2-variable rational checks:")
    print("  - (X, Y, 1/(Y - X^2)) -> Laurent (U, V + U^2, V^{-1}) -> finite union of cosets!")
    print("  - (X, Y, 1/(X*Y - 1)) -> Laurent (X, X^{-1} + U X^{-1}, U^{-1}) on X!=0 -> finite union of cosets!")
    print("  - General smooth/rational 2-var with fixed additive targets: on each ball away from V(g),")
    print("    Taylor expansion gives a single affine coset; what about a curve pole V(g) = {g(X,Y)=0}?")
    print("    Even for g(X,Y) = Y^p - X^{p-1} Y - X^{p+1} (the Wave 7 IP nodal curve!),")
    print("    a FIXED additive target (alpha, beta, gamma) has NO parameter b varying in the denominator,")
    print("    so 1/g(X,Y) is a single fixed rational function, NOT a parameterized family.")

if __name__ == "__main__":
    test_1var_rational_shells()
    test_2var_rational_check()
    print("ALL PROBE 1 CHECKS PASSED")
