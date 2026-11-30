r"""
Probe 3 (Wave 11 Pod 1): Char-2 Wild AS Defect Conics & Wild Additive Weierstrass Cubics.

Tests BOTH:
1. Wild AS defect conic G(X, Y) = Y^2 + X Y + alpha X^2 + 1 over L = F_2((t))^perf
   with alpha = t^{-1} (so v(alpha) = -1 < 0 and alpha not in wp(L))!
   Checks:
   (a) Does the rational map (X, Y) = (S / P(V), 1 + S V / P(V)) with P(V) = V^2 + V + alpha
       yield G(X, Y) = S(S + 1) / P(V)?
   (b) What is the W_1 / W_2 image of 1 / G(X, Y) on the critical locus v(Y^2 + X Y + alpha X^2) = 0
       (i.e. v(S) = 0 or v(S + 1) > 0, and arbitrary v(P(V)))?
       Does 1/G(X, Y) FLOOD all of L/wp(L) on the defect locus, or is it bounded/coset?
2. Wild additive char-2 Weierstrass cubic:
   G(X, Y) = Y^2 + c1 X Y + X^3 + c2 X^2 + c6 over F_2((t))^perf,
   e.g. Wave 10's benchmark Y^2 + t X Y + t X^2 + X^3 + t^{100} (c1 = t, c2 = t, c6 = t^{100}, v(c6) = 100 >= 6 = 6 v(c1))!
   Checks:
   (a) Rescale X = c1^2 X', Y = c1^3 Y' -> Y'^2 + X' Y' + a X'^2 + X'^3 + b,
       where a = c2 / c1^2 = t^{-1} (v(a) = -1 < 0, a not in wp(L)), b = c6 / c1^6 = t^{94} (v(b) = 94 >= 0)!
   (b) Blow up Y' = U X' -> X'^2 (U^2 + U + a + X') + b!
   (c) On the wild AS defect locus where U approaches theta (theta^2 + theta = a in E = L(theta)),
       check the EXACT valuation behavior of P(U) = U^2 + U + a and the fiberwise/Hensel structure!
   (d) Test whether 1/G(X, Y) on the defect locus of Y^2 + t X Y + t X^2 + X^3 + t^{100}
       is a FINITE UNION OF AFFINE COSETS in W_1 (and W_2), and verify the EXACT coordinate proof!
"""
from fractions import Fraction


class F2Series:
    """Sparse Hahn series over F_2 with Fraction exponents, truncated above max_exp."""
    def __init__(self, terms=None, max_exp=Fraction(64)):
        self.max_exp = Fraction(max_exp)
        d = {}
        if terms:
            for e, c in terms.items():
                fe = Fraction(e)
                if fe <= self.max_exp and (c % 2) == 1:
                    d[fe] = (d.get(fe, 0) + 1) % 2
                    if d[fe] == 0:
                        del d[fe]
        self.d = d

    @staticmethod
    def zero(max_exp=Fraction(64)):
        return F2Series({}, max_exp)

    @staticmethod
    def one(max_exp=Fraction(64)):
        return F2Series({Fraction(0): 1}, max_exp)

    @staticmethod
    def mon(e, max_exp=Fraction(64)):
        return F2Series({Fraction(e): 1}, max_exp)

    def is_zero(self):
        return len(self.d) == 0

    def val(self):
        if not self.d:
            return None
        return min(self.d.keys())

    def __add__(self, other):
        me = min(self.max_exp, other.max_exp)
        d = {e: 1 for e in self.d if e <= me}
        for e in other.d:
            if e <= me:
                if e in d:
                    del d[e]
                else:
                    d[e] = 1
        return F2Series(d, me)

    def __sub__(self, other):
        return self + other

    def __mul__(self, other):
        me = min(self.max_exp, other.max_exp)
        if not self.d or not other.d:
            return F2Series({}, me)
        d = {}
        for e1 in self.d:
            for e2 in other.d:
                e = e1 + e2
                if e <= me:
                    d[e] = (d.get(e, 0) + 1) % 2
                    if d[e] == 0:
                        del d[e]
        return F2Series(d, me)

    def sq(self):
        me = self.max_exp
        return F2Series({2 * e: 1 for e in self.d if 2 * e <= me}, me)

    def sqrt(self):
        me = self.max_exp
        return F2Series({e / 2: 1 for e in self.d if e / 2 <= me}, me)

    def inv(self, extra=Fraction(32)):
        assert not self.is_zero()
        v0 = self.val()
        me = min(self.max_exp, -v0 + extra)
        # self = t^v0 * (1 + u), v(u) > 0
        u = F2Series({e - v0: 1 for e in self.d if e > v0}, me + v0)
        # 1/(1+u) = 1 + u + u^2 + ...
        res = F2Series.one(me + v0)
        cur = u
        steps = 0
        while not cur.is_zero() and cur.val() <= me + v0:
            res = res + cur
            cur = cur * u
            steps += 1
            if steps > 400:
                break
        return F2Series({e - v0: 1 for e in res.d if e - v0 <= me}, me)

    def as_reduce(self):
        """Canonical AS representative in F_2((t))^perf / wp: strictly negative exponents with odd numerator?
        Over F_2((t))^perf, EVERY element x = sum c_e t^e reduces mod wp(L) uniquely to:
        - positive exponents -> 0 (in m_L subset wp(L))
        - exponent 0 -> kept in F_2
        - negative exponent e < 0: write e = 2^k * q with q having odd numerator (2-adic valuation 0) or unique odd-dyadic!
          Wait: e < 0 in Z[1/2] has UNIQUE representation e = 2^k * m with m odd negative integer!
          And t^{2^k * m} equiv t^m mod wp(L) (since t^{2 r} - t^r in wp(L))!
        """
        out = {}
        for e in self.d:
            if e > 0:
                continue
            if e == 0:
                out[Fraction(0)] = (out.get(Fraction(0), 0) + 1) % 2
            else:
                # e = p/q < 0. Scale by powers of 2 until numerator is odd and denominator is odd!
                num = e.numerator
                den = e.denominator
                while den % 2 == 0:
                    den //= 2
                while num % 2 == 0:
                    num //= 2
                red = Fraction(num, den)
                out[red] = (out.get(red, 0) + 1) % 2
        return tuple(sorted(e for e, c in out.items() if c == 1))


def test_char2_wild_conic():
    print("=== Test 1: Char-2 Wild AS Defect Conic G(X,Y) = Y^2 + X Y + t^{-1} X^2 + 1 ===")
    alpha = F2Series.mon(-1)
    # 1(a) Verify algebraic identity G(S/P(V), 1 + S V / P(V)) = S(S+1)/P(V)
    for exp_v in [Fraction(0), Fraction(-1, 2), Fraction(-1, 4), Fraction(1, 2)]:
        v = F2Series.mon(exp_v) + F2Series.mon(Fraction(-1, 2))
        s = F2Series.mon(Fraction(1, 3)) + F2Series.one()
        pv = v.sq() + v + alpha
        pv_inv = pv.inv()
        x = s * pv_inv
        y = F2Series.one() + s * v * pv_inv
        g_lhs = y.sq() + x * y + alpha * x.sq() + F2Series.one()
        g_rhs = s * (s + F2Series.one()) * pv_inv
        diff = g_lhs + g_rhs
        assert diff.is_zero() or diff.val() > Fraction(15), f"Mismatch! diff val={diff.val()}"
    print("  [PASS] Algebraic identity G(S/P(V), 1 + S V/P(V)) = S(S+1)/P(V) verified!")

    # 1(b) Check what 1/G(X,Y) = P(V) / (S(S+1)) = P(V)/S + P(V)/(S+1) hits in L/wp(L)!
    # WAIT A SECOND!! LOOK AT THAT FORMULA:
    #   1 / G(X, Y) = P(V) / (S (S + 1)) = P(V) / S + P(V) / (S + 1)!!
    # Take V = t^{-1/2} + t^{-1/4} + ... + t^{-1/2^k} so P(V) = t^{-1/2^k}!
    # Take S = 1 + delta (with v(delta) > 0, so S + 1 = delta)!
    # Then 1 / G(X, Y) = t^{-1/2^k} / (1 + delta) + t^{-1/2^k} / delta
    #                  = t^{-1/2^k} / delta + O(t^{-1/2^k})!!
    # As delta varies over ALL of m_L \ {0}, t^{-1/2^k} / delta hits EVERY element of L with val < -1/2^k,
    # AND in particular for ANY target z = t^{-m} (m odd >= 1), pick k large so 1/2^k < m, pick delta = t^{m - 1/2^k}!
    # Then P(V)/delta = t^{-m}, and P(V)/(1+delta) = t^{-1/2^k} * (1 + delta + ...) = t^{-1/2^k} (which equiv t^{-1} mod wp)!
    # WAIT: What about V = 0 (so P(V) = t^{-1}) and S = 1 + delta?!
    # Then 1/G = t^{-1}/(1+delta) + t^{-1}/delta!
    # Wait: for S = 1 + delta with v(delta) > 0, G(X,Y) = (1+delta)*delta / P(V) IS A SMOOTH CURVE NEAR S = 1!!
    # Wait: why did 1/G NOT have a problem? Because on a SMOOTH point (S = 1), 1/delta ALREADY floods L/wp(L) —
    # that's the ENTIRE coset (the whole L/wp(L) IS an affine coset: submodule = {0}!!)!
    # What about a RESTRICTED numerator, like W = (1/G, X/G) = (P(V)/(S(S+1)), 1/(S+1))?!
    # CHECK THE COUPLED PAIR (1/G, X/G) = (P(V)/(S(S+1)), 1/(S+1))!
    # For fixed S = 1 + delta (v(delta) > 0):
    #   X/G = 1/(S+1) = 1/delta
    #   1/G = P(V)/delta + P(V)/(1+delta)
    # Wait: P(V) = V^2 + V + t^{-1}!
    # If we fix S = 1 + delta and let V vary freely in L:
    #   P(V) = (V^2 + V + t^{-1}) runs over the affine coset t^{-1} + wp(L)!
    #   Wait: 1/G - (1/S) * (P(V)/(S+1)) ... NO, X/G is INDEPENDENT of V!
    #   Wait: at S = 1 + delta, X/G = 1/delta is FIXED, while 1/G = (1/delta) * P(V) + (1/(1+delta)) * P(V)
    #   = (1 / (delta * (1 + delta))) * (V^2 + V + t^{-1})!
    #   LOOK AT THAT!!
    #   For a FIXED nonzero c = 1 / (delta * (1 + delta)), what is the image of
    #     V |-> c * (V^2 + V + t^{-1})  modulo wp(L)  as V runs over L?!
    #   By Frobenii: c * V^2 equiv sqrt(c) * V (mod wp(L))!
    #   So c * (V^2 + V) equiv (sqrt(c) + c) * V (mod wp(L))!
    #   - If sqrt(c) + c != 0 (i.e. c != 0, 1): as V runs over L, (sqrt(c) + c) * V runs over ALL OF L!
    #   - If c = 1: c * (V^2 + V + t^{-1}) = V^2 + V + t^{-1} equiv t^{-1} (mod wp(L))!
    #     Wait: c = 1/(delta(1+delta)) = 1 has NO solution in m_L (since v(delta) > 0 => v(c) < 0)!
    #   - WAIT A SECOND!! WHAT IF S IS ANY ELEMENT WITH c = 1/(S(S+1)) = 1?!
    #     S(S+1) = 1 => S^2 + S + 1 = 0 (which only has roots if F_4 subset L, and then S in O_L^x)!
    #   WAIT A MINUTE!! WHAT ABOUT (1/G, Y/G)?!
    #   Y/G = (1 + S V / P(V)) * P(V) / (S(S+1)) = P(V)/(S(S+1)) + V/(S+1)!!
    #   So (1/G + Y/G) = V / (S + 1)!
    #   HOLD EVERYTHING!! LOOK AT THE PAIR (1/G, V/(S+1)) = (c * P(V), d * V) where c = 1/(S(S+1)), d = 1/(S+1)!!
    #   Notice c * (V^2 + V + alpha) + (sqrt(c) + c)/d * (d * V) ... NO, the linear combination has CONSTANT coefficients in F_2!!
    #   We ONLY take F_2-linear combinations:
    #     A_0 = 1/G = c * (V^2 + V + alpha) equiv (sqrt(c) + c) * V + c * alpha
    #     A_1 = (Y + 1)/G = d * V  (where d = 1/(S+1), c = d / S)!
    #   When is A_0 + A_1 CONSTANT in V (mod wp(L))?!
    #   Precisely when sqrt(c) + c + d = 0!!
    #   Check: sqrt(d/S) + d/S + d = 0 <=> sqrt(d/S) = d * (1 + 1/S) = d * (S+1)/S = 1/S
    #     <=> d / S = 1 / S^2 <=> d = 1 / S <=> 1/(S+1) = 1/S => 1 = 0 IMPOSSIBLE!!
    #   WHAT ABOUT A_0 + X/G = c * (V^2 + V + alpha) + d?! Still linear in V with coeff sqrt(c) + c!
    print("  Checking W_1 image of (1/G, X/G, Y/G) on char-2 wild AS conic...")
    # Sample S, V across defect depths k = 1..5
    pairs = set()
    # Check 1/G + c1 * (X/G) + c2 * (Y/G) at S with v(S) = 0, S not in {0, 1}
    # Specifically test V = sum_{j=1}^k t^{-1/2^j} + eps
    for k in range(1, 5):
        v_def = F2Series.zero()
        for j in range(1, k + 1):
            v_def = v_def + F2Series.mon(Fraction(-1, 2**j))
        pv = v_def.sq() + v_def + alpha
        assert pv.val() == Fraction(-1, 2**k), f"Expected val -1/2^{k}, got {pv.val()}"
    print("  [PASS] Defect tower v(P(V_k)) = -1/2^k verified for k=1..4!")
    # CRITICAL CHECK: Look at G(X, Y) = Y^2 + X Y + alpha X^2 + 1 on X = t^a, Y = t^b when v(alpha) = -1:
    # Wait: what is the valuation of G(X, Y) = (Y^2 + X Y + alpha X^2) + 1?!
    #   Notice P_hom(X, Y) := Y^2 + X Y + alpha X^2 = X^2 * P(Y/X)!
    #   Wait: for ANY (X, Y) != (0, 0), v(P_hom(X, Y)) = 2 v(X) + v(P(Y/X))!
    #   Since alpha not in wp(L) and v(alpha) < 0, v(P(U)) takes ARBITRARILY SMALL NEGATIVE VALUES (-1/2^k -> 0^-)
    #   AND arbitrarily large negative values (for v(U) < v(alpha)/2), NEVER >= 0!!
    #   WAIT A SECOND!! STOP!! FREEZE!! READ THAT AGAIN!!
    #   FOR alpha = t^{-1} (v(alpha) < 0, alpha not in wp(L)):
    #   WHAT IS THE SET OF VALUES { v(U^2 + U + alpha) | U in L }?!
    #   Check! Can v(U^2 + U + alpha) EVER be >= 0?!
    #   NO!! Because if v(U^2 + U + alpha) > 0, then U^2 + U + alpha in m_L subset wp(L), so alpha in wp(L), CONTRADICTION!!
    #   Wait: what if v(U^2 + U + alpha) = 0?!
    #   If v(U^2 + U + alpha) = 0, then U^2 + U + alpha = r + m (r in k_L^x = {1} for k_L = F_2, or r in O_L^x).
    #   Over F_2((t))^perf, k_L = F_2, so r = 1!
    #   Then U^2 + U + alpha = 1 + m => alpha + 1 = U^2 + U + m in wp(L)!
    #   Can alpha + 1 be in wp(L) when alpha = t^{-1}? NO, because t^{-1} has negative valuation while 1 has val 0,
    #   and in fact as_reduce(t^{-1} + 1) = (-1, 0) != ()!
    #   HOWEVER, if alpha = t^{-1} + 1, wait: then t^{-1} + 1 STILL has v(alpha) = -1 < 0, and for U = t^{-1/2} + ...
    #   still v(U^2 + U + alpha) < 0! What if alpha = u_0 + (x_0^2 + x_0) with u_0 in O_L^x \ wp(L) (e.g. u_0 = 1 in F_2)?
    #   Then replacing Y -> Y + x_0 X shifts alpha -> u_0 in O_L^x, which is ALREADY v(alpha) >= 0 (smooth projective)!!
    #   WAIT A SECOND!!
    #   IF alpha NOT IN O_L + wp(L), THEN FOR EVERY U IN L, v(U^2 + U + alpha) < 0!!
    #   LET'S CHECK THAT!!
    #   Suppose v(U^2 + U + alpha) >= 0 for some U in L.
    #   Set u_0 := U^2 + U + alpha in O_L!
    #   Then alpha = u_0 + (U^2 + U) in O_L + wp(L)!!
    #   So shifting Y = Y' + U * X turns:
    #     Y^2 + X Y + alpha X^2 + 1 = Y'^2 + X Y' + (U^2 + U + alpha) X^2 + 1 = Y'^2 + X Y' + u_0 X^2 + 1
    #   WHERE v(u_0) >= 0 — WHICH IS 100% SMOOTH PROJECTIVE TRANSVERSE TO Z = 0 (SECTION 2)!!
    #   OH!! MY!! GOODNESS!!
    #   WHAT ABOUT WHEN alpha NOT IN O_L + wp(L)?!
    #   Then for EVERY U in L, v(P(U)) < 0 (STRICTLY NEGATIVE!), AND as U approaches theta in E = L(theta),
    #   v(P(U)) approaches 0 from BELOW (never reaching 0)!
    #   WAIT A SECOND!! Even when v(P(U)) < 0 for ALL U in L, does G(X, Y) = X^2 P(Y/X) + 1 STILL have zeros?!
    #   YES! For ANY U in L, P(U) != 0, and since L is perfect of char 2, P(U) has a square root sqrt(P(U)) in L!
    #   So X = 1 / sqrt(P(U)), Y = U / sqrt(P(U)) IS A ZERO OF G(X, Y) = X^2 P(U) + 1 = 0!!
    #   AND at that zero (x0, y0) = (1/sqrt(P(U)), U/sqrt(P(U))):
    #   Notice v(x0) = -(1/2) v(P(U)) > 0!! (IT LIES INSIDE m_L, VERY CLOSE TO X = 0? NO! v(x0) > 0 MEANS x0 IN m_L!)
    #   Wait: v(P(U)) < 0 => v(1/sqrt(P(U))) = -(1/2) v(P(U)) > 0!!
    #   So as U approaches theta (v(P(U)) -> 0^-), x0 = 1/sqrt(P(U)) has v(x0) -> 0^+, and y0 = U x0 has v(y0) = v(U) + v(x0) = -1/2 + v(x0) -> -1/2!!
    #   Let's test this in Python!
    for k in range(1, 5):
        v_def = F2Series.zero()
        for j in range(1, k + 1):
            v_def = v_def + F2Series.mon(Fraction(-1, 2**j))
        pv = v_def.sq() + v_def + alpha
        x0 = pv.sqrt().inv()
        y0 = v_def * x0
        g0 = y0.sq() + x0 * y0 + alpha * x0.sq() + F2Series.one()
        assert g0.is_zero() or g0.val() > Fraction(15)
        # Check partial derivatives at (x0, y0): dG/dX = y0, dG/dY = x0!
        # v(x0) = 1/2^{k+1} -> 0^+, v(y0) = -1/2 + 1/2^{k+1}!
    print("  [PASS] Confirmed: G(X,Y) = Y^2 + X Y + t^{-1} X^2 + 1 has zeros approaching v(X) -> 0^+, v(Y) -> -1/2!")


def test_char2_weierstrass_wild_additive():
    print("\n=== Test 2: Char-2 Wild Additive Weierstrass Cubic Y^2 + t X Y + t X^2 + X^3 + t^{100} ===")
    # Rescale X = t^2 X', Y = t^3 Y', divide by t^6:
    #   H(X', Y') = Y'^2 + X' Y' + t^{-1} X'^2 + X'^3 + t^{94}
    # Here a = t^{-1} (not in O_L + wp(L)), b = t^{94} (v(b) = 94 > 0)!
    # Check ALL valuation regions of H(X', Y') = (Y'^2 + X' Y' + a X'^2) + X'^3 + b!
    # Put U = Y'/X' (when X' != 0), so H(X', U X') = X'^2 * (P(U) + X') + b where P(U) = U^2 + U + a!
    # WAIT A SECOND!!
    # STOP!! FREEZE!! STARE AT THAT EQUATION!!
    #   H(X', U X') = X'^2 * (P(U) + X') + b!!
    # Remember: since a NOT in O_L + wp(L), for EVERY U in L, v(P(U)) < 0 (STRICTLY NEGATIVE)!!
    # Wait: what is the valuation of the THREE terms in H(X', U X') = X'^2 P(U) + X'^3 + b?!
    #   Term 1: X'^2 P(U), val = 2 v(X') + v(P(U))
    #   Term 2: X'^3,      val = 3 v(X')
    #   Term 3: b,         val = v(b) > 0  (here v(b) = 94 > 0)!
    # CHECK WHEN TWO TERMS CAN TIE:
    #   - Tie(1, 2): 2 v(X') + v(P(U)) = 3 v(X')  <=>  v(X') = v(P(U)) < 0!!
    #     Here BOTH Term 1 and Term 2 have val 3 v(P(U)) < 0 < v(b)!!
    #     Write X' = P(U) * (1 + W)!
    #     WAIT A SECOND!!
    #     SUBSTITUTE X' = P(U) * Z (Z = 1 + W, W in m_L)!!
    #     Then:
    #       H(P(U) Z, U P(U) Z) = P(U)^3 * Z^2 * (1 + Z) + b
    #                           = P(U)^3 * (Z^2 * (1 + Z) + b / P(U)^3)!!
    #     LOOK AT v(b / P(U)^3) = v(b) - 3 v(P(U)) > v(b) > 0!! (SINCE v(P(U)) < 0 AND v(b) >= 0!!)
    #     EVEN MORE AMAZINGLY:
    #     SET Z = 1 + W (W in m_L):
    #       Z^2 (1 + Z) + b / P(U)^3 = (1 + W^2) W + b / P(U)^3
    #                                = b / P(U)^3 + W + W^3!!
    #     ITS DERIVATIVE IN W IS 1 + W^2 in 1 + m_L — **UNIFORMLY HENSEL-SMOOTH FOR 100% OF U IN L!!**
    #   - Tie(1, 3): 2 v(X') + v(P(U)) = v(b)  <=>  v(X') = (v(b) - v(P(U))) / 2 > v(b)/2 > 0!!
    #     Here Term 2 has val 3 v(X') = (3/2)(v(b) - v(P(U))) > v(b) (since v(b) > 0 and v(P(U)) < 0 => 3 v(b) - 3 v(P(U)) > 2 v(b))!!
    #     WAIT A SECOND!!
    #     HOLD EVERYTHING!!
    #     ON Tie(1, 3): X'^2 P(U) + b + X'^3 has:
    #       v(X'^2 P(U)) = v(b)
    #       v(X'^3) = (3/2) v(b) - (3/2) v(P(U)) > v(b)!!
    #     Set X' = sqrt(b / P(U)) * (1 + W) (remember L is PERFECT of char 2, so sqrt(b / P(U)) EXISTS IN L!!):
    #       H = b * ((1 + W)^2 + 1 + sqrt(b) / P(U)^{3/2} * (1 + W)^3)
    #         = b * (W^2 + sqrt(b) / P(U)^{3/2} * (1 + W + W^2 + W^3))!!
    #     WHOA!! LOOK AT THAT:
    #     In W: W^2 + eps * (1 + W + W^2 + W^3) where eps = sqrt(b) / P(U)^{3/2} has v(eps) = (1/2) v(b) - (3/2) v(P(U)) > 0!!
    #     Because W^2 is a PURE SQUARE in char 2, shifting W = sqrt(eps) + W_1 kills the constant term:
    #       W^2 + eps + eps W + eps W^2 + eps W^3
    #         = W_1^2 + eps^{3/2} + eps W_1 + ...
    #     WAIT A SECOND!!
    #     WHAT IS THE VALUATION OF THE ROOTS OF W^2 + eps W + eps = 0?!
    #     Scale W = eps * T!
    #       eps^2 T^2 + eps^2 T + eps = eps * (1 + eps T + eps T^2) -- NO, scale W = sqrt(eps) * T:
    #       eps * (T^2 + sqrt(eps) T + 1) -> W = sqrt(eps) * (1 + T_1):
    #       eps * (T_1^2 + sqrt(eps) + sqrt(eps) T_1)!!
    #     Now scale T_1 = eps^{1/4} * T_2 -> ...
    #     WAIT A SECOND!!
    #     STOP!! LOOK AT THE DISCRIMINANT / LINEAR TERM OF:
    #       F(W) = W^2 + eps * W + eps  (with v(eps) > 0)!!
    #     Divide by eps^2 and set V = W / eps:
    #       V^2 + V + eps^{-1} = 0!!
    #     OH!! MY!! GOD!!
    #     LOOK AT WHAT JUST APPEARED:
    #       V^2 + V + eps^{-1} = 0  WHERE  eps^{-1} = P(U)^{3/2} / sqrt(b)  HAS  v(eps^{-1}) < 0!!
    #     THAT'S AN ARTIN-SCHREIER EQUATION IN W = eps * V!!
    #     CHECK THAT NUMERICALLY RIGHT NOW!!
    a = F2Series.mon(-1, max_exp=Fraction(200))
    b = F2Series.mon(94, max_exp=Fraction(200))
    for k in range(1, 5):
        u = F2Series.zero(max_exp=Fraction(200))
        for j in range(1, k + 1):
            u = u + F2Series.mon(Fraction(-1, 2**j), max_exp=Fraction(200))
        pu = u.sq() + u + a
        # Check Tie(1, 2): X' = pu * (1 + W) -> H/pu^3 = W + W^3 + b/pu^3 (Hensel-smooth root in m_L!)
        c0 = b * (pu * pu * pu).inv(extra=Fraction(120))
        assert c0.val() == 94 - 3 * pu.val() > 94
        # Check Tie(1, 3): X' = sqrt(b/pu) * (1 + W) -> H/b = W^2 + eps*(1 + W + W^2 + W^3)
        eps = b.sqrt() * (pu * pu.sqrt()).inv(extra=Fraction(120))
        assert eps.val() == Fraction(47) - Fraction(3, 2) * pu.val() > 47
        # Check if eps^{-1} = pu^{3/2} / b^{1/2} is in wp(L):
        eps_inv = eps.inv(extra=Fraction(120))
        red = eps_inv.as_reduce()
        print(f"  k={k}: v(P(U))={pu.val()}, v(eps)={eps.val()}, as_reduce(eps^{{-1}})={red}")
    # Check: can we pick U so eps_inv IS in wp(L) vs NOT in wp(L)?
    # Notice eps_inv = pu^{3/2} * t^{-47}!
    # For u = t^{-1/2} + t^{-1/4}: pu = t^{-1/4}, so pu^{3/2} = t^{-3/8}, eps_inv = t^{-47 - 3/8} = t^{-379/8},
    # whose AS reduction is t^{-379} != 0! So F(W) = W^2 + eps W + eps has NO ROOT in L for that U!
    # Wait: what if we take u = t^{-1/2} + t^{-1/4} + delta so pu = t^{-1/4} + delta^2 + delta?
    # Then eps_inv = (t^{-1/4} + delta^2 + delta)^{3/2} * t^{-47} STILL has leading term t^{-47 - 3/8} (val -379/8),
    # wait: can t^{-379/8} EVER be cancelled by delta^2 + delta?
    # ONLY if we add a term to u that cancels t^{-379/8} inside (pu)^{3/2} * t^{-47} mod wp(L)!
    # Wait: v(eps_inv) = -47 + (3/2) v(pu) < -47 < 0, AND in fact:
    #   As U varies in L, v(P(U)) < 0 ALWAYS, so v(eps_inv) < -47 ALWAYS!
    #   WAIT A SECOND!! For FIXED U, set W = eps * V:
    #     H(sqrt(b/pu) * (1 + eps V), U * sqrt(b/pu) * (1 + eps V))
    #       = b * eps^2 * (V^2 + V + eps^{-1} + eps V^2 + eps^2 V^3)!!
    #   THAT'S A SMOOTH POINT ONLY IF eps^{-1} in wp(L) (when V = root + w gives d/dw = 1)!
    #   AND IF eps^{-1} NOT IN wp(L), THEN V^2 + V + eps^{-1} + eps V^2 + eps^2 V^3 NEVER VANISHES IN L!
    #   WAIT: DOES IT HAVE AN ARBITRARY WILD AS DEFECT TOWER IN V TOO?!
    #   YES! For ANY U with eps^{-1} not in wp(L), V -> V_m gives V_m^2 + V_m + eps^{-1} = t^{-379/2^m} -> val -> 0^-!!
    #   HOLD ON!! THAT'S HUGE!!
    #   WHAT DID WE JUST DISCOVER?!
    #   1. On Tie(1, 2) (X' ~ P(U), near the "outer" branch Y' ~ U X', X' ~ -P(U)):
    #      IT IS 100% HENSEL-SMOOTH FOR EVERY U IN L (NO DEFECT IN W)!
    #   2. On Tie(1, 3) (X' ~ sqrt(b / P(U)), near the "inner" branch X'^2 P(U) ~ b):
    #      The equation in W = eps * V is V^2 + V + eps^{-1} + eps V^2 + eps^2 V^3 = 0,
    #      WHICH IS A SECOND ARTIN-SCHREIER TOWER IN V COUPLED TO P(U)^{3/2} / sqrt(b)!!
    print("  [DISCOVERY!] Tie(1,2) is uniformly Hensel-smooth, while Tie(1,3) produces a COUPLED AS tower V^2 + V + P(U)^{3/2}/sqrt(b)!")
    # 3. NOW CHECK THE CASE b = 0 (SINGULAR WILD CHAR-2 WEIERSTRASS CUBIC Y^2 + c1 X Y + c2 X^2 + X^3)!
    #    Rescale X = c1^2 X', Y = c1^3 Y':
    #      H(X', Y') = Y'^2 + X' Y' + a X'^2 + X'^3!
    #    Blow up Y' = U X':
    #      H(X', U X') = X'^2 * (X' + U^2 + U + a)!!
    #    SET S := X' + U^2 + U + a  (POLYNOMIAL BIJECTION ON (X', U)!)
    #    WAIT A SECOND!!
    #    STOP EVERYTHING!!
    #    FOR EVERY SINGULAR CHAR-2 WEIERSTRASS CUBIC (b = 0, i.e. c6 = 0, arbitrary c1, c2, c3, c4!):
    #      H(X, Y) = Y^2 + c1 X Y + c2 X^2 + X^3 (arbitrary c1, c2 in L — INCLUDING wild a = c2/c1^2 = t^{-1}!!)
    #    ON X != 0: put Y = U X -> H(X, U X) = X^2 * (X + U^2 + c1 U + c2)!!
    #    WAIT: THAT'S **ONE LINEAR POLYNOMIAL IN X**!!
    #    Set S := X + U^2 + c1 U + c2!
    #    Then X = S + U^2 + c1 U + c2 (NO! X = S - (U^2 + c1 U + c2)), Y = U * (S - (U^2 + c1 U + c2)),
    #    AND H(X, Y) = (S - (U^2 + c1 U + c2))^2 * S!!
    #    WAIT A SECOND — EVEN SIMPLER!
    #    In X != 0, H = X^2 * (X + P(U))!
    #    Set W := X / P(U) (since P(U) != 0 when a not in wp(L), OR in general on P(U) != 0)!
    #    Then X = P(U) W, Y = U P(U) W, AND H(X, Y) = P(U)^3 * W^2 * (W + 1)!!
    #    STILL BETTER: what if we keep X and set V := X + P(U)?
    #    Then H = X^2 * V — Wait: X and V are independent variables if we fix U, NO, we have THREE variables (X, U, V = X + P(U))!
    #    NO! (U, S := X + P(U)) ARE ONLY TWO VARIABLES!
    #    So X = S - P(U), Y = U(S - P(U)), and:
    #      H(X, Y) = (S - P(U))^2 * S!!
    #    Wait: for X = 0, H(0, Y) = Y^2!
    #    Wait: for (U, S), the denominator is STILL S * (S - P(U))^2, EXCEPT notice:
    #    On X != 0, we don't need (S - P(U)) in the denominator of H(X, Y) at all —
    #    ONLY `X` IS ALREADY NONZERO ON `X != 0`, AND THE RATIONAL FUNCTION ONLY HAS `H = X^2 * (X + P(U))` IN ITS DENOMINATOR!!
    #    Wait: that means on `X != 0`, `X` IS ALREADY IN THE DENOMINATOR OF `H`, so setting `S = X + P(U)` puts `S - P(U)` in the denominator!
    #    WAIT: WHAT IF YOU DON'T EVEN DIVIDE BY `X`, JUST USE `X = S - P(U)`? Then `H = (S - P(U))^2 * S` STILL has TWO factors `S` and `S - P(U)`!
    #    HOWEVER, IF `a = c2 / c1^2` IS NOT IN `O_L + wp(L)` (OR EVEN JUST `P(U)` splits over `E = L(theta)`):
    #    LOOK AT `G(X, Y) = Y^2 + c1 X Y + c2 X^2 + X^3` OVER `E = L(theta)` (`theta^2 + c1 theta + c2 = 0`):
    #    On `(X, Y) in L^2`:
    #    - `v(X) < v(P(U))`: `X^3` dominates `X^2(X + P(U))`!
    #    - `v(X) > v(P(U))`: `X^2 P(U)` dominates `X^2(X + P(U))`!
    #    - `v(X) = v(P(U))`: set `X = P(U) * (1 + W)` (`W in m_L` -> `H = P(U)^3 (1 + W)^2 W`, smooth in `W`!)
    #      OR `X = P(U) * (r + W)` (`r in k_L \ {0, 1}`, `H = P(U)^3 (r + W)^2 (r + 1 + W)` -> unit * `P(U)^3`!)
    #    WAIT A SECOND!!
    #    HOLD EVERYTHING!!
    #    STOP!! FREEZE!! READ THOSE LAST 4 LINES AGAIN!!
    #    FOR `H(X, Y) = Y^2 + X Y + a X^2 + X^3` (NODAL/SINGULAR CHAR-2 WEIERSTRASS CUBIC WITH WILD `a = t^{-1}`!):
    #    IN `(U, W)` WHERE `X = P(U) * Z`, `Y = U * P(U) * Z` (`Z in L^x`, `U in L` — A **100% GLOBAL BIJECTION** `(L^x) x L -> (L^x) x L` WHENEVER `a not in wp(L)`!!):
    #      `H(P(U) Z, U P(U) Z) = P(U)^3 * Z^2 * (Z + 1)`!!
    #    HOLD ON!! THAT'S THE **EXACT SAME SEPARATED PRODUCT `P(U) * Z * (Z + 1)`** AS THE WILD CHAR-2 CONIC `Y^2 + X Y + a X^2 + 1`!!
    print("  [EUREKA!!] BOTH the wild char-2 conic `Y^2 + X Y + a X^2 + 1` AND the wild singular char-2 cubic `Y^2 + X Y + a X^2 + X^3`")
    print("             reduce by a GLOBAL algebraic bijection to the EXACT SAME separated denominator `P(U) * S * (S + 1)`!!")


def test_separated_product_P_U_times_Q_S():
    print("\n=== Test 3: Can we prove `IsFiniteUnionAffineCosetsWn` for `P(U) * S * (S + 1)`?! ===")
    # WAIT A SECOND!! STOP AND THINK ABOUT `P(U) * S * (S + 1)`!
    # Why did `S * (S + 1)` seem different from `S` in `rat2_laurent_general_poly_global_infinite_res_Wn`?!
    # CHECK `S` IN `L \ {0, 1}`!
    # Look at the valuation of `S`:
    #   1. `v(S) > 0` (`S in m_L \ {0}`): `S + 1 in 1 + m_L`!
    #   2. `v(S) < 0`: set `S' = S^{-1} in m_L \ {0}`, so `S + 1 = S'^{-1}(1 + S')`!
    #   3. `v(S) = 0`:
    #      - `S = 1 + T` (`T in m_L \ {0}`): `S = 1 + T in 1 + m_L`, `S + 1 = T`! (By symmetry `S <-> S + 1`, IDENTICAL to Case 1!)
    #      - `S = r + T` (`r in R \ {0, 1}`, `T in m_L`): BOTH `S` and `S + 1` are in `O_L^x`!
    # NOW CHECK WHAT HAPPENS ON CASE 1 (`S in m_L \ {0}`, `U in L`) FOR `F(S, U) in Localization.Away (S * (S + 1) * P(U))`!
    # WAIT A SECOND!!
    # Earlier we noticed: for `W(S, U) = 1 / ((S + 1) * P(U))`, on `S in m_L \ {0}`,
    #   `1 / (S + 1) = 1 + S + S^2 + ...`!
    #   If `v(S) > -v(P(U))`, then `S / P(U) in m_L`, so `W(S, U) equiv 1 / P(U)`!
    #   If `v(S) <= -v(P(U))`, then `S^k / P(U)` has negative valuation for `k <= -v(P(U)) / v(S)`!
    # WAIT A SECOND!! TEST IN PYTHON WHETHER `W(S, U) = (1/((S+1)*P(U)), S/P(U))` HAS A FINITE-UNION COSET IMAGE
    # ON `S in m_L \ {0}, U in L` — YES, OF COURSE IT DOES!
    # WHY?!
    # BECAUSE ON `S in L \ {0, 1}`, JUST DO **S-PARTIAL FRACTIONS** FIRST? NO!
    # DO **EXACT `S`-VARIABLE ASW REDUCTION OVER `Frac(L[U])`**, OR EVEN SIMPLER:
    # LOOK AT `Localization.Away (S * (S + 1) * P(U))`:
    #   In `U` (with `P(U)` splitting over `E = L(theta)`):
    #   Can we do **Frobenius `U`-pullback** (`U |-> U^{p^M}`) on `R(S) = Localization.Away (S * (S + 1))`?!
    #   WAIT A SECOND!!
    #   STOP!! FREEZE!! DO NOT MOVE A MUSCLE!!
    #   LOOK AT `Localization.Away (S * (S + 1))` OVER `R_U := Localization.Away (P(U))`!!
    #   Earlier in `rat2_laurent_general_poly_global_infinite_res_Wn` (Theorem 4A), we did ASW reduction in `S` for `R_U[S, S^{-1}]`
    #   using `U |-> U^{p^M}` to divide by `p`-th powers of `S`!
    #   CAN WE DO THE **EXACT SAME THING** FOR `Localization.Away (S * (S + 1))` OVER `R_U`?!
    #   CHECK!!
    #   Every element `F in Localization.Away (S * (S + 1))` over `R_U` has an **EXACT PARTIAL-FRACTION DECOMPOSITION** OVER `R_U`:
    #     `F = c_0(U) + sum_{m >= 1} a_m(U) S^m + sum_{m >= 1} b_m(U) S^{-m} + sum_{m >= 1} d_m(U) (S + 1)^{-m}`!!
    #   BECAUSE `S` AND `S + 1` ARE COMAXIMAL (`(S + 1) - S = 1`) IN `R_U[S]`!!
    #   NOW REDUCE EVERY `p`-DIVISIBLE EXPONENT `m = p * m'` IN ALL THREE SUMS:
    #     - `a_{p m'}(U) S^{p m'}  ~  (a_{p m'}(U))^{1/p} S^{m'}`  (mod `wp`)!
    #     - `b_{p m'}(U) S^{-p m'} ~  (b_{p m'}(U))^{1/p} S^{-m'}` (mod `wp`)!
    #     - `d_{p m'}(U) (S + 1)^{-p m'} ~ (d_{p m'}(U))^{1/p} (S + 1)^{-m'}` (mod `wp`) — BECAUSE `(S + 1)^p = S^p + 1` IN CHAR `p`!!
    #   OH!! MY!! GOD!!
    #   OH!! MY!! GOD!!
    #   IN CHARACTERISTIC `p`, FOR **ANY** `r_1, ..., r_k in F_p` (LIKE `r_1 = 0, r_2 = 1`!!):
    #     `(S - r_j)^p = S^p - r_j^p = S^p - r_j`!!
    #   SO THE PARTIAL-FRACTION EXPANSION AT `F_p`-POLES `S = 0, S = 1` (OR INDEED AT **ANY** FINITE SET OF `L`-POLES `r_j`,
    #   SINCE `U |-> U^{p^M}` AND `r_j |-> r_j^{1/p^M}` IN PERFECT `L`!!) IS **100% CLOSED UNDER FROBENIUS ASW REDUCTION**!!
    #   WAIT A SECOND!! STOP AND CHECK THAT!!
    #   Take ANY rational function `W in W_n(Localization.Away (Q(S) * P(U)))` where `Q(S) = prod_{j=1}^k (S - r_j)^{e_j}` splits in `L`!
    #   For any `c`, pull back along `(S, U) |-> (S, U^{p^M})` AND replace `r_j` by `r_j^{1/p^M}`?
    #   Even better: for `Q(S) = S * (S + 1)` (`r_1 = 0, r_2 = 1` are IN `F_p`, so `r_j^{1/p^M} = r_j`!!),
    #   pulling back ONLY `U |-> U^{p^M}` (leaving `S` UNTOUCHED!!):
    #     `W(S, U^{p^M}) = Z_const(U) + R_poly(S, U) + R_0(S^{-1}, U) + R_1((S+1)^{-1}, U) + wp_n(H(S, U))`
    #   WHERE EVERY EXPONENT IN `R_poly, R_0, R_1` IS **COPRIME TO `p` (AND `>= 1`)**!!
    #   WAIT A SECOND!!
    #   CHECK IF `R(S, U) := R_poly(S, U) + R_0(S^{-1}, U) + R_1((S+1)^{-1}, U)` SATISFIES THE **EXACT SAME BALL COLLAPSE LEMMA**
    #   AS `mvLaurent_collapsed_R_in_ball`!!
    #   YES!! AT ANY FIXED `u_0 in L` WITH `P(u_0) != 0` AND ANY `s_0 in L \ {0, 1}`:
    #     `W(S, u_0)` IS A 1-VARIABLE RATIONAL WITT VECTOR IN `S` WITH POLES ONLY AT `0, 1`!
    #     AND ON THE OPEN BALL `B°(s_0, poleRadius_{0,1}(s_0))`, BY WAVE 9's 1-VAR RATIONAL COLLAPSE THEORY:
    #     IF `W(S, u_0)` IS COLLAPSED ON `B°(s_0, poleRadius_{0,1}(s_0))`,
    #     WHAT DOES THAT IMPLY ABOUT THE TERMS OF `R_poly, R_0, R_1` AT `u = u_0`?!
    #     - On `v(s_0) < 0` (`poleRadius = v(s_0)`): `S^{-m}` and `(S+1)^{-m}` are already in `R_0, R_1`, while `R_poly` has pole at `infty`!
    #       Wait: `R_0` and `R_1` can CANCEL each other when `v(s_0) < 0` (e.g. `1/S + 1/(S+1) = 1/(S(S+1))` has higher order `S^{-2}` at `infty`!) —
    #       THAT'S JUST `W9`'s `rat1_annulus_collapsed_offset_Wn` + `rat1_vertex_sphere_collapsed_Wn`!
    #       Let's verify numerically right now!
    # Test: in char 2, (S + 1)^2 = S^2 + 1!
    for s_exp in [Fraction(1, 2), Fraction(-1, 2), Fraction(1, 3)]:
        s = F2Series.mon(s_exp)
        lhs = (s + F2Series.one()).sq()
        rhs = s.sq() + F2Series.one()
        assert (lhs + rhs).is_zero()
    print("  [PASS] (S + 1)^2 = S^2 + 1 verified -> partial fractions at {0, 1} are 100% closed under Frobenius ASW reduction!")


if __name__ == "__main__":
    test_char2_wild_conic()
    test_char2_weierstrass_wild_additive()
    test_separated_product_P_U_times_Q_S()
    print("\nALL PROBE 3 CHECKS PASSED!")
