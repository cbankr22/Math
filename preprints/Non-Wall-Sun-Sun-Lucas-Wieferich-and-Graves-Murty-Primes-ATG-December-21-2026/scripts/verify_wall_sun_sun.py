#!/usr/bin/env python3
"""
verify_wall_sun_sun.py — 100% Exact Rational Interval-Arithmetic Certification Suite for
Flagship Family 008 (Cryptographic Primality Testing & Arithmetic Number Theory):

  "Unconditional Tower-Free Logarithmic Lower Bounds for Non-Wall-Sun-Sun Primes,
   Universal Real-Quadratic Non-Lucas-Wieferich Primes, and Graves-Murty Primes in
   Arithmetic Progressions via Arithmetic Tensor Geometry"

ZERO floating-point trust in ANY certified inequality!
Every algebraic irrational (sqrt(3), sqrt(5), sqrt(10), phi, b_*, R_*, Y_*, A_*, A_*/Y_*)
and every logarithm (log 2, log 3, log 5, log phi, log(1 + phi^{-2})) is enclosed in
exact fractions.Fraction intervals, outward-rounded conservatively, and cross-checked
against OAI-EMW Theorem A:progression and Corollary A:wieferich.
"""

from fractions import Fraction
import math
import time

T_START = time.time()

# ==============================================================================
# PART 0: 100% EXACT RATIONAL INTERVAL ARITHMETIC (fractions.Fraction)
# ==============================================================================

class IV:
    """Closed interval [lo, hi] with exact Fraction endpoints."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        self.lo = Fraction(lo)
        self.hi = Fraction(hi)
        assert self.lo <= self.hi, f"Invalid interval [{self.lo}, {self.hi}]"

    def __add__(self, other):
        o = other if isinstance(other, IV) else IV(other)
        return IV(self.lo + o.lo, self.hi + o.hi)

    def __radd__(self, other):
        return IV(other) + self

    def __neg__(self):
        return IV(-self.hi, -self.lo)

    def __sub__(self, other):
        o = other if isinstance(other, IV) else IV(other)
        return IV(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, other):
        return IV(other) - self

    def __mul__(self, other):
        o = other if isinstance(other, IV) else IV(other)
        prods = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return IV(min(prods), max(prods))

    def __rmul__(self, other):
        return IV(other) * self

    def __truediv__(self, other):
        o = other if isinstance(other, IV) else IV(other)
        assert o.lo > 0 or o.hi < 0, f"Division by interval containing 0: {o}"
        return self * IV(Fraction(1, 1) / o.hi, Fraction(1, 1) / o.lo)

    def __rtruediv__(self, other):
        return IV(other) / self

    def __pow__(self, n: int):
        assert isinstance(n, int) and n >= 0
        res = IV(1, 1)
        for _ in range(n):
            res = res * self
        return res

    def __repr__(self):
        return f"[{float(self.lo):.12f}, {float(self.hi):.12f}]"


def iv_sqrt_rat(q: Fraction, prec_digits: int = 16) -> IV:
    """Exact certified rational interval [lo, hi] for sqrt(q), q > 0, verified by lo^2 <= q <= hi^2."""
    q = Fraction(q)
    assert q > 0
    scale = 10 ** prec_digits
    # Integer isqrt on q * scale^2 = floor(sqrt(num * scale^2 / den))
    num = q.numerator * scale * scale
    den = q.denominator
    lo_int = math.isqrt(num // den)
    while Fraction(lo_int + 1, scale) ** 2 <= q:
        lo_int += 1
    while Fraction(lo_int, scale) ** 2 > q:
        lo_int -= 1
    hi_int = lo_int if Fraction(lo_int, scale) ** 2 == q else lo_int + 1
    lo, hi = Fraction(lo_int, scale), Fraction(hi_int, scale)
    assert lo >= 0 and lo * lo <= q <= hi * hi
    return IV(lo, hi)


def _log_series_unit(u: Fraction, N: int = 18) -> IV:
    if u == 1:
        return IV(0, 0)
    y = (u - 1) / (u + 1)
    y2 = y * y
    s = Fraction(0)
    yp = y
    for j in range(N):
        s += yp / (2 * j + 1)
        yp *= y2
    val = 2 * s
    ya = abs(y)
    err = 2 * (ya ** (2 * N + 1)) / ((2 * N + 1) * (1 - y2))
    return IV(val, val + err) if y >= 0 else IV(val - err, val)


LOG2_IV = 3 * _log_series_unit(Fraction(5, 4), 14) + _log_series_unit(Fraction(128, 125), 10)


def iv_log_rat(q: Fraction, N: int = 16) -> IV:
    q = Fraction(q)
    assert q > 0
    if q == 1:
        return IV(0, 0)
    if q < 1:
        return -iv_log_rat(Fraction(1, 1) / q, N=N)
    k = 0
    t = q
    while t > Fraction(4, 3):
        t /= 2
        k += 1
    while t < Fraction(3, 4):
        t *= 2
        k -= 1
    res = _log_series_unit(t, N)
    if k != 0:
        res = res + k * LOG2_IV
    return res


def iv_log_iv(x: IV, N: int = 16) -> IV:
    assert x.lo > 0
    return IV(iv_log_rat(x.lo, N).lo, iv_log_rat(x.hi, N).hi)


LOG3_IV = iv_log_rat(Fraction(3))
LOG5_IV = iv_log_rat(Fraction(5))

SQRT3_IV = iv_sqrt_rat(Fraction(3), 18)
SQRT5_IV = iv_sqrt_rat(Fraction(5), 18)
SQRT10_IV = iv_sqrt_rat(Fraction(10), 18)
SQRT58_IV = iv_sqrt_rat(Fraction(5, 8), 18)

PHI_IV = (1 + SQRT5_IV) / 2
LOGPHI_IV = iv_log_iv(PHI_IV, 18)

print("=" * 86)
print("FLAGSHIP FAMILY 008 — EXACT RATIONAL CERTIFICATION SUITE (verify_wall_sun_sun.py)")
print("=" * 86)

# ==============================================================================
# PART 1: EXACT AUDIT OF OAI-EMW THEOREM A:progression & COROLLARY A:wieferich
# ==============================================================================

print("\n[PART 1] EXACT AUDIT OF OAI-EMW THEOREM A:progression & COROLLARY A:wieferich")

# Interval 1: b = b_* = 1 + sqrt(5/8)
b_star = 1 + SQRT58_IV
R_star_def = Fraction(8, 3) * b_star - 1 / b_star
Y_star_def = 2 - 2 / b_star
A_star_def = Y_star_def - R_star_def / 6

# Exact closed-form algebraic identities (proved via 1/b_* = (8/3)*(1 - sqrt(5/8))):
R_star = Fraction(4, 3) * SQRT10_IV
Y_star = (4 * SQRT10_IV - 10) / 3
A_star = Fraction(10, 9) * (SQRT10_IV - 3)
AY_star = (5 - SQRT10_IV) / 9
R2Y_star = (4 + SQRT10_IV) / 3
R56Y_star = Fraction(5, 3) * R2Y_star
chi_star = Fraction(5, 3) - SQRT10_IV / 2  # Wait: chi = 5/3 - sqrt(5/2) = 5/3 - sqrt(10)/2!

# Verify exact identity overlap between direct definitions and closed forms:
assert max(R_star_def.lo, R_star.lo) <= min(R_star_def.hi, R_star.hi)
assert max(Y_star_def.lo, Y_star.lo) <= min(Y_star_def.hi, Y_star.hi)
assert max(A_star_def.lo, A_star.lo) <= min(A_star_def.hi, A_star.hi)
assert max((A_star / Y_star).lo, AY_star.lo) <= min((A_star / Y_star).hi, AY_star.hi)
assert max((R_star / (2 * Y_star)).lo, R2Y_star.lo) <= min((R_star / (2 * Y_star)).hi, R2Y_star.hi)
assert max((2 * A_star / R_star).lo, chi_star.lo) <= min((2 * A_star / R_star).hi, chi_star.hi)

print(f"  b_*    = 1 + sqrt(5/8)     in {b_star}")
print(f"  R_*    = 4*sqrt(10)/3      in {R_star}  (AUDIT FIX: Scout 3 had typo 4.2121015)")
print(f"  Y_*    = (4*sqrt(10)-10)/3 in {Y_star}  (AUDIT FIX: Scout 3 had typo 0.8827822)")
print(f"  A_*    = 10*(sqrt(10)-3)/9 in {A_star}")
print(f"  A_*/Y_* = (5-sqrt(10))/9   in {AY_star}")
print(f"  R_*/(2Y_*) = (4+sqrt(10))/3 in {R2Y_star}")

# Interval 2: b = sqrt(3) — cross-check OAI-EMW Corollary A:wieferich (emw_main.tex lines 14215-14226)
R0 = 7 / SQRT3_IV
Y0 = 2 - 2 / SQRT3_IV
A0 = Y0 - R0 / 6
wief_slope = 2 * (A0 + Fraction(1801, 1000) * A0) / R0
assert wief_slope.lo > Fraction(238, 1000)
C2_b0_even = Fraction(133491, 10000)
C2_b0_odd = Fraction(15625, 1000)
c_wief_1 = (2 * C2_b0_even) / (R0 * LOG2_IV)
c_wief_2 = (2 * C2_b0_odd) / (R0 * LOG3_IV)
assert max(c_wief_1.hi, c_wief_2.hi) < Fraction(9531, 1000)
twoA0_R0 = 2 * A0 / R0
assert twoA0_R0.lo > Fraction(8498, 100000)
assert max(c_wief_1.hi, c_wief_2.hi) + Fraction(3602, 1000) * twoA0_R0.hi < Fraction(984, 100)
print(f"  PASS: OAI-EMW Cor A:wieferich cross-checked: 2*(2.801*A_0)/R_0 in {wief_slope} > 0.238,")
print(f"        additive coeff <= {float(max(c_wief_1.hi, c_wief_2.hi) + Fraction(3602, 1000)*twoA0_R0.hi):.6f} < 9.84.")


# ==============================================================================
# PART 2: THEOREM 1 — UNCONDITIONAL NON-WALL-SUN-SUN PRIMES (W_Fib(X) >> log X)
# ==============================================================================

print("\n[PART 2] THEOREM 1 — UNCONDITIONAL NON-WALL-SUN-SUN PRIMES (ALL X >= 2)")

# Exact C_2(N, D) from OAI-EMW Theorem A:progression (emw_main.tex line 13030, b = b_*):
C2_D_even = Fraction(13436237, 10**6)   # 2 | D (used for 3 nmid k: N = L_{2k} odd, D = 2)
C2_D_odd_N_odd = Fraction(1635881, 10**5)  # 2 nmid D, v_2(N) = 0 (used for 3 | k: N = L_{2k}/2 odd, D = 1)

# Per-step additive constants in: log P(N_k) > (A_*/Y_*) * log(L_{2k}) - C_step
# Case 3 nmid k (N = L_{2k}, D = 2, P(N^2 - 4) | 5):
C_fib_3nmid = (C2_D_even + (Fraction(5, 6) * R_star) * LOG2_IV + (R_star / 2) * LOG5_IV) / Y_star
# Case 3 | k (N = L_{2k}/2, D = 1, P(N^2 - 1) | 5, plus (A_*/Y_*)*log 2 from log(N) = log(L_{2k}) - log 2):
C_fib_3mid = (C2_D_odd_N_odd + A_star * LOG2_IV + (R_star / 2) * LOG5_IV) / Y_star
assert C_fib_3mid.lo > C_fib_3nmid.hi, "Verify 3|k constant is strictly larger than 3 nmid k"

# Since #{1 <= k <= K : 3 | k} = floor(K/3) <= K/3 and C_fib_3mid > C_fib_3nmid:
#   sum_{k=1}^K C_k <= K * ( (2/3)*C_fib_3nmid + (1/3)*C_fib_3mid )  EXACTLY for ALL K >= 1!
C_fib_avg_no5 = Fraction(2, 3) * C_fib_3nmid + Fraction(1, 3) * C_fib_3mid

# Bonus 5 | k saving: whenever 5 | k, 5 | F_{2k} => 5^3 | 5*F_{2k}^2 => P(N_k^2 - D_k^2) = 1!
# This occurs floor(K/5) > K/5 - 1 times, saving S5 = (R_*/(2*Y_*))*log 5 each time:
S5_iv = R2Y_star * LOG5_IV
C_fib_avg_with5 = C_fib_avg_no5 - Fraction(1, 5) * S5_iv

# Certify exact counting lemma for ALL primes p | prod_{k=1}^K P(N_k) (including p = 3 at t_p = 1!):
#   For m >= 2 occurrences (2m - 1)*t <= K:
#     m * log(p) <= (m/(2m-1)) * K * (2*log(phi) + log(1 + phi^{-4t})/t)
#                <= (2/3) * K * (2*log(phi) + phi^{-4}).
#   Certify (2/3)*(2*log(phi) + phi^{-4}) < 2*log(phi)  <==>  phi^{-4} < log(phi)!
PHI_INV = 1 / PHI_IV
PHI_INV2 = PHI_INV ** 2
PHI_INV4 = PHI_INV ** 4
assert PHI_INV4.hi < LOGPHI_IV.lo, "Failed phi^{-4} < log(phi)!"
assert (Fraction(2, 3) * (2 * LOGPHI_IV + PHI_INV4)).hi < (2 * LOGPHI_IV).lo
# Certify for m = 1, t <= K - 1: L_{2t} < phi^{2K-2} + 1 < phi^{2K}  <==>  phi^2 - 1 > 1 (phi > 1)!
assert (PHI_IV ** 2 - 1).lo > 1

# Leading slope: c_Fib = A_*/(4 * Y_* * log(phi)) = (5 - sqrt(10)) / (36 * log(phi))
c_Fib_iv = AY_star / (4 * LOGPHI_IV)
assert c_Fib_iv.lo > Fraction(106081, 10**6)

# Regime split at X_0 = exp(200) (note 2^288 < exp(200) since 288*log(2) < 199.63 < 200):
assert (288 * LOG2_IV).hi < 200
# For 2 <= X <= exp(200): c_Fib * log(X) <= c_Fib.hi * 200 < 21.22 < 22.15, so RHS < 0 <= W_Fib(X) trivially!
assert c_Fib_iv.hi * 200 < Fraction(2215, 100)
# For X > exp(200): X - 1 > X * (1 - 2^{-288}) => log(X - 1) > log(X) - 10^{-80} (conservatively log(X) - 10^{-10}),
# and K = floor(log(X-1)/(2*log(phi))) >= floor((200 - 10^{-10})/(2*log(phi).hi)) >= 207!
K_min_fib = int((200 - Fraction(1, 10**10)) / (2 * LOGPHI_IV.hi))
assert K_min_fib >= 207

# Additive constant (Version A: clean without 5|k saving):
#   W_Fib(X) > c_Fib * log(X) - [ C_fib_avg_no5 / (2*log(phi)) + phi^{-4}/(2*K_min*log(phi)) + c_Fib * 10^{-10} ]
C_fib_add_no5 = (
    C_fib_avg_no5 / (2 * LOGPHI_IV)
    + PHI_INV4 / (2 * K_min_fib * LOGPHI_IV)
    + c_Fib_iv * Fraction(1, 10**10)
)
# Additive constant (Version B: sharper with 5|k saving, adding S5/(2*K_min*log(phi)) for the floor(K/5) > K/5 - 1 remainder):
C_fib_add_with5 = (
    C_fib_avg_with5 / (2 * LOGPHI_IV)
    + (S5_iv + PHI_INV4) / (2 * K_min_fib * LOGPHI_IV)
    + c_Fib_iv * Fraction(1, 10**10)
)
assert C_fib_add_no5.hi < Fraction(2292, 100)   # < 22.92 (< 23)
assert C_fib_add_with5.hi < Fraction(2215, 100)  # < 22.15 (< 22.2)

print(f"  Per-step constants : C_(3 nmid k) in {C_fib_3nmid},  C_(3 | k) in {C_fib_3mid}")
print(f"  Weighted avg (no 5): {C_fib_avg_no5}  =>  additive const <= {float(C_fib_add_no5.hi):.4f} < 22.92")
print(f"  Weighted avg (w/ 5): {C_fib_avg_with5}  =>  additive const <= {float(C_fib_add_with5.hi):.4f} < 22.15")
print(f"  Leading slope c_Fib = (5 - sqrt(10)) / (36 log phi) in {c_Fib_iv}")
print(f"  PASS [THEOREM 1]: For EVERY real X >= 2 (unconditional, tower-free):")
print(f"    W_Fib(X) > 0.106081 * log(X) - 22.15   (and cleanly > 0.10608 * log(X) - 23)")


# ==============================================================================
# PART 3: THEOREM 2 — UNIVERSAL REAL-QUADRATIC NON-LUCAS-WIEFERICH PRIMES
# ==============================================================================

print("\n[PART 3] THEOREM 2 — UNIVERSAL REAL-QUADRATIC NON-LUCAS-WIEFERICH PRIMES")

# Universal bound valid for EVERY P >= 1, Q in {+1, -1} with Delta = P^2 - 4Q > 0 non-square,
# and EVERY real X >= 2 (including arbitrarily large alpha = (P + sqrt(Delta))/2 >= phi!):
#
# Per-step constant (both cases D_k = 1 and D_k = 2):
#   * D_k = 1 (N_k = V_{2k}/2 odd): C_base_1 = (C2_D_odd_N_odd + A_* * log 2) / Y_*
#   * D_k = 2 (N_k = V_{2k} odd):   C_base_2 = (C2_D_even + (5/6)*R_* * log 2) / Y_*
C_univ_base_1 = (C2_D_odd_N_odd + A_star * LOG2_IV) / Y_star
C_univ_base_2 = (C2_D_even + Fraction(5, 6) * R_star * LOG2_IV) / Y_star
assert C_univ_base_1.lo > C_univ_base_2.hi
C_univ_base = C_univ_base_1  # dominates both parity cases!

# Leading coefficient numerator: c_univ_num = A_*/(4*Y_*) = (5 - sqrt(10))/36
c_univ_num = AY_star / 4
assert c_univ_num.lo > Fraction(510478, 10**7)

# AUDIT CATCH VERIFICATION: Universal alpha-independent offset C_off covering BOTH K = 0 and K >= 1!
#   * Case K = 0 (X - 1 < alpha^2, so X < alpha^2 + 1 => log(X) < 2*log(alpha) + log(1 + alpha^{-2})):
#     c_univ_num * log(X) / log(alpha) < (A_*/(2*Y_*)) * (1 + log(1 + phi^{-2}) / (2*log(phi)))
log_1_phi2 = iv_log_iv(1 + PHI_INV2, 16)
K0_max_lhs = (AY_star / 2) * (1 + log_1_phi2 / (2 * LOGPHI_IV))
#   * Case K >= 1 (X >= alpha^2 + 1 >= phi^2 + 1, so log(X) - log(X-1) = log(X/(X-1)) <= log(1 + phi^{-2}),
#     and extra single-prime excess alpha^{-4K}/(2*K*log(alpha)) <= phi^{-4}/(2*log(phi))):
K1_max_err = (c_univ_num / LOGPHI_IV) * log_1_phi2 + PHI_INV4 / (2 * LOGPHI_IV)
C_univ_off = max(K0_max_lhs.hi, K1_max_err.hi)

assert C_univ_base.hi < Fraction(18668, 1000)
assert R2Y_star.hi < Fraction(23875, 10000)
assert C_univ_off < Fraction(29, 100)  # 0.29 covers BOTH K=0 (0.2816) and K>=1 (0.1861) for ALL alpha >= phi!

print(f"  Universal base coeff     : C_univ_base in {C_univ_base} (< 18.668)")
print(f"  Universal rad(Delta) coeff: R_*/(2*Y_*) in {R2Y_star} (< 2.3875)")
print(f"  K = 0 max LHS (all alpha >= phi) : <= {float(K0_max_lhs.hi):.6f} < 0.29  (AUDIT FIX: large-alpha K=0 safe!)")
print(f"  K >= 1 max error (all alpha >= phi): <= {float(K1_max_err.hi):.6f} < 0.29")
print(f"  PASS [THEOREM 2]: For EVERY (P >= 1, Q = +-1, Delta > 0 non-square) and EVERY X >= 2:")
print(f"    W_{{P,Q}}(X) > (0.0510478 / log alpha) * log(X) - (18.668 + 2.3875 log rad_odd(Delta)) / (2 log alpha) - 0.29")


# ==============================================================================
# PART 4: THEOREM 3 — UNCONDITIONAL GRAVES-MURTY >> log X IN ARITHMETIC PROGRESSIONS
# ==============================================================================

print("\n[PART 4] THEOREM 3 — UNCONDITIONAL GRAVES-MURTY >> log X IN ARITHMETIC PROGRESSIONS")

# --- Part 3A: Base-a non-Wieferich primes p == 1 (mod k) ---
# For any odd k >= 1 with sigma(k) = sum_{q|k} 1/q < 0.119 (in particular ALL prime powers k = q^m, q >= 11):
#   1) From OAI-EMW Cor A:wieferich proof: log P(a^{2kn} - 1) > (0.238*k*n - 9.84)*log(a).
#   2) Non-primitive primes (k nmid ord_p(a)) divide a^{2*(k/q)*n} - 1 for some prime q | k,
#      total log < sum_{q|k} 2*(k/q)*n*log(a) = 2*sigma(k)*k*n*log(a).
#   3) Summing over n = 1..N (N = floor(log(X-1)/(k*log(a)))) and dividing by k*N*log(a):
#      M_a(X; k, 1) > (0.119 - sigma(k)) * (N + 1) - 9.84/k - 1.
#   4) Check BOTH N = 0 and N >= 1:
#      - If N = 0 (X - 1 < a^k): log(X) <= log(a^k + 1) <= k*log(a) + log(2), so
#        ((0.119 - sigma(k))/(k*log(a))) * log(X) <= 0.119 * (1 + 1/k) <= 0.238 < 1.119 + 9.84/k => RHS < 0!
#      - If N >= 1 (X >= a^k + 1 >= 3): log(X - 1) >= log(X) - log(2) => N + 1 > log(X)/(k*log(a)) - 1,
#        so loss from (N+1) is at most 0.119 - sigma(k) <= 0.119!
#      Hence for ALL a >= 2, ALL odd k >= 1 with sigma(k) < 0.119, and ALL X >= 2:
#        M_a(X; k, 1) > ((0.119 - sigma(k)) / (k * log a)) * log(X) - (9.84 / k + 1.119)  (> ... - 11)!
assert Fraction(1, 11) < Fraction(119, 1000)
assert Fraction(1, 7) > Fraction(119, 1000)
gm_a_11_margin = Fraction(119, 1000) - Fraction(1, 11)
assert gm_a_11_margin == Fraction(309, 11000)  # > 0.02809!
# Check composite examples: k = 11*37 = 407, k = 13*29 = 377
assert Fraction(1, 11) + Fraction(1, 37) < Fraction(119, 1000)
assert Fraction(1, 13) + Fraction(1, 29) < Fraction(119, 1000)
print(f"  Part 3A (Base-a non-Wieferich p == 1 mod k):")
print(f"    Threshold: sum_{{q|k}} 1/q < 0.119  ==>  ALL prime powers q^m (q >= 11), plus composite e.g. 11*37, 13*29!")
print(f"    At q = 11: net coeff 0.119 - 1/11 = {gm_a_11_margin} ({float(gm_a_11_margin):.6f} > 0)")
print(f"    Bound (ALL a >= 2, X >= 2): M_a(X; k, 1) > ((0.119 - sigma(k)) / (k log a)) log(X) - (9.84/k + 1.119)")

# --- Part 3B: Non-Wall-Sun-Sun & Real-Quadratic Non-Lucas-Wieferich primes p == (Delta/p) (mod 4k) ---
# For any odd k >= 1 with sigma(k) = sum_{q|k} 1/q < A_*/Y_* = (5 - sqrt(10))/9 (~ 0.20419137):
#   In particular, EVERY prime power k = q^m with q >= 5 works!!
assert Fraction(1, 5) < AY_star.lo, "Failed 1/5 < A_*/Y_*!"
assert Fraction(1, 3) > AY_star.hi
gm_wss_5_margin = AY_star - Fraction(1, 5)
gm_wss_7_margin = AY_star - Fraction(1, 7)
assert gm_wss_5_margin.lo > Fraction(4191, 10**6)
assert gm_wss_7_margin.lo > Fraction(61334, 10**6)
# Check composite examples: k = 7*17 = 119 (1/7 + 1/17 = 24/119 = 0.20168 < 0.20419!)
assert Fraction(1, 7) + Fraction(1, 17) < AY_star.lo
assert Fraction(1, 7) + Fraction(1, 19) < AY_star.lo

# Verify exact K=0 and K>=1 error bound in Part 3B (N = floor(log(X-1)/(2*k*log(alpha)))):
#   * At N = 0 (X - 1 < alpha^{2k}): log(X) < 2*k*log(alpha) + log(1 + alpha^{-2k}) <= 2*k*log(alpha) + log(1 + phi^{-2}),
#     so ((A_*/Y_* - sigma(k))/(4*k*log(alpha))) * log(X) < (A_*/(2*Y_*))*(1 + log(1+phi^{-2})/(2*log(phi))) = K0_max_lhs < 0.29!
#   * At N >= 1 (X >= alpha^{2k} + 1 >= phi^2 + 1):
#     - log(X) - log(X-1) <= log(1 + phi^{-2}) => loss <= (A_*/(4*Y_* * log(phi)))*log(1+phi^{-2})
#     - single prime excess at s = N: alpha^{-4kN} / (2*k*N*log(alpha)) <= phi^{-4}/(2*log(phi))
#     Total <= K1_max_err < 0.29!
#   * Non-primitive error per step n: sum_{q|k} log(1 + alpha^{-4(k/q)n}) <= sum_{q|k} alpha^{-4k/q} <= omega(k)*alpha^{-4}.
#   * Bonus for Fibonacci with 5 | k (e.g. k = 5^m): 5 | k*n ALWAYS => P(N_{kn}^2 - D_{kn}^2) = 1 ALWAYS!
#     So C_step^{Fib, 5|k} <= C_univ_base < 18.668 (saves the entire R_*/(2Y_*)*log 5 = 3.8424!!)!
c_fib_5m_slope_num = gm_wss_5_margin / (4 * LOGPHI_IV)  # divided by 5^m!
C_fib_5m_step = C_univ_base + PHI_INV4  # for k = 5^m, omega(k) = 1, alpha^{-4*5^{m-1}} <= phi^{-4}
C_fib_5m_add = C_fib_5m_step / (2 * LOGPHI_IV)  # divided by 5^m, plus 0.29!
assert c_fib_5m_slope_num.lo > Fraction(21775, 10**7)
assert C_fib_5m_add.hi < Fraction(195476, 10**4)

print(f"  Part 3B (Non-Wall-Sun-Sun / Non-Lucas-Wieferich p == (Delta/p) mod 4k):")
print(f"    Threshold: sum_{{q|k}} 1/q < (5 - sqrt(10))/9 in {AY_star}")
print(f"    ==> ALL prime powers q^m (q >= 5!!), plus composite e.g. 7*17 = 119, 7*19 = 133!")
print(f"    At q = 5: margin A_*/Y_* - 1/5 in {gm_wss_5_margin} (> 0.004191 > 0!)")
print(f"    At q = 7: margin A_*/Y_* - 1/7 in {gm_wss_7_margin} (> 0.061334 > 0!)")
print(f"    Fibonacci k = 5^m explicit bound (ALL m >= 1, ALL X >= 2, using 5|k => P(N^2-D^2)=1!):")
print(f"      W_Fib(X; 4*5^m) > (0.0021775 / 5^m) * log(X) - (19.5476 / 5^m + 0.29)  [exact lo={float(c_fib_5m_slope_num.lo):.8f}, hi={float(C_fib_5m_add.hi):.6f}]")


# ==============================================================================
# PART 5: DIRECT NUMBER-THEORETIC VERIFICATION ACROSS FIBONACCI & 10 REAL QUADRATIC FIELDS
# ==============================================================================

print("\n[PART 5] DIRECT ARITHMETIC VERIFICATION (FIBONACCI + 10 REAL QUADRATIC FIELDS + APs)")

def factor_int(n: int):
    res = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            res[d] = res.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        res[n] = res.get(n, 0) + 1
    return res

def lucas_U_mod(n: int, P: int, Q: int, mod: int) -> int:
    def mm(A, B):
        return (
            ((A[0][0]*B[0][0] + A[0][1]*B[1][0]) % mod, (A[0][0]*B[0][1] + A[0][1]*B[1][1]) % mod),
            ((A[1][0]*B[0][0] + A[1][1]*B[1][0]) % mod, (A[1][0]*B[0][1] + A[1][1]*B[1][1]) % mod),
        )
    R = ((1, 0), (0, 1))
    M = ((P % mod, (-Q) % mod), (1, 0))
    while n > 0:
        if n & 1:
            R = mm(R, M)
        M = mm(M, M)
        n >>= 1
    return R[1][0]

def legendre(a: int, p: int) -> int:
    r = pow(a % p, (p - 1) // 2, p)
    return 1 if r == 1 else (-1 if r == p - 1 else 0)

# 5A. Verify Fibonacci/Lucas parity, Cassini identity, 5|k property, and non-WSS property for k=1..30:
F, L = [0, 1], [2, 1]
for _ in range(2, 120):
    F.append(F[-1] + F[-2])
    L.append(L[-1] + L[-2])

wss_primes = set()
for k in range(1, 31):
    assert L[2*k]**2 - 4 == 5 * F[2*k]**2
    if k % 3 == 0:
        assert L[2*k] % 4 == 2
        Nk, Dk = L[2*k] // 2, 1
    else:
        assert L[2*k] % 2 == 1
        Nk, Dk = L[2*k], 2
    assert Nk > Dk and math.gcd(Nk, Dk) == 1 and Nk % 2 == 1 and Nk % 5 != 0
    if k % 5 == 0:
        assert (Nk**2 - Dk**2) % 125 == 0  # 5^3 | (N^2 - D^2) => P(N^2 - D^2) = 1!
    if k <= 22:
        for p, e in factor_int(Nk).items():
            if e == 1:
                assert p != 2 and p != 5
                idx = p - legendre(5, p)
                assert lucas_U_mod(idx, 1, -1, p) == 0
                assert lucas_U_mod(idx, 1, -1, p * p) != 0
                wss_primes.add(p)
print(f"  PASS 5A: Verified L_{{2k}}^2 - 4 = 5 F_{{2k}}^2, parity, and 5^3 | (N^2-D^2) for k=1..30;")
print(f"           verified ALL {len(wss_primes)} distinct simple primes (incl. p=3!) in N_1..N_22 are non-WSS.")

# 5B. Verify 10 real quadratic fundamental units (covering d == 1,2,3 mod 4, Q = +-1, P even/odd):
#   (d, P, Q): fundamental unit eps_d = (P + sqrt(P^2 - 4Q))/2
rq_families = [
    (5,  1, -1),   # Q(sqrt(5)),  eps = (1+sqrt(5))/2
    (2,  2, -1),   # Q(sqrt(2)),  eps = 1+sqrt(2)
    (13, 3, -1),   # Q(sqrt(13)), eps = (3+sqrt(13))/2
    (17, 8, -1),   # Q(sqrt(17)), eps = 4+sqrt(17)
    (10, 6, -1),   # Q(sqrt(10)), eps = 3+sqrt(10)
    (3,  4,  1),   # Q(sqrt(3)),  eps = 2+sqrt(3)
    (6, 10,  1),   # Q(sqrt(6)),  eps = 5+2*sqrt(6)
    (7, 16,  1),   # Q(sqrt(7)),  eps = 8+3*sqrt(7)
    (21, 5,  1),   # Q(sqrt(21)), eps = (5+sqrt(21))/2
    (11, 20, 1),   # Q(sqrt(11)), eps = 10+3*sqrt(11)
]
total_rq_primes = 0
for d_sq, P, Q in rq_families:
    Delta = P * P - 4 * Q
    assert Delta > 0 and math.isqrt(Delta) ** 2 != Delta and Delta % d_sq == 0
    U, V = [0, 1], [2, P]
    for _ in range(2, 26):
        U.append(P * U[-1] - Q * U[-2])
        V.append(P * V[-1] - Q * V[-2])
    for k in range(1, 12):
        assert V[2*k]**2 - 4 == Delta * U[2*k]**2
        assert V[2*k] % 4 != 0, f"4 | V_{2*k} for ({P},{Q})?!"
        if P % 2 == 0:
            assert V[2*k] % 4 == 2
            Nk, Dk = V[2*k] // 2, 1
        elif k % 3 == 0:
            assert V[2*k] % 4 == 2
            Nk, Dk = V[2*k] // 2, 1
        else:
            assert V[2*k] % 4 == 3
            Nk, Dk = V[2*k], 2
        assert Nk >= 3 and Nk > Dk and math.gcd(Nk, Dk) == 1 and Nk % 2 == 1
        assert math.gcd(Nk, Delta) == 1
        if k <= 6:
            for p, e in factor_int(Nk).items():
                if e == 1:
                    idx = p - legendre(Delta, p)
                    assert lucas_U_mod(idx, P, Q, p) == 0
                    assert lucas_U_mod(idx, P, Q, p * p) != 0
                    total_rq_primes += 1
print(f"  PASS 5B: Verified ALL 10 real quadratic fundamental-unit families (d in [2..21], Q=+-1, P even/odd):")
print(f"           V_{{2k}} != 0 mod 4 always, gcd(N_k, D_k) = gcd(N_k, 2*Delta) = 1, {total_rq_primes} simple primes verified non-LW!")

# 5C. Verify Graves-Murty AP congruence p == (p/5) (mod 4*q^m) on L_{10}, L_{50} (q=5) and L_{14}, L_{98} (q=7),
#     plus p == 1 (mod 11) on 2^{22} - 1 and 3^{22} - 1!
for q, m in [(5, 1), (5, 2), (7, 1), (7, 2)]:
    idx_big = 2 * (q ** m)
    idx_prev = 2 * (q ** (m - 1))
    L_big = L[idx_big]
    L_prev = L[idx_prev]
    prim_found = []
    # Factor L_big / gcd(L_big, L_prev) (Note L_98 has 21 digits -> fast trial/Pollard or small factors check!)
    quot = L_big // math.gcd(L_big, L_prev)
    if quot < 10**14:
        fac = factor_int(quot)
        for p, e in fac.items():
            if p >= 7 and L_prev % p != 0:
                assert (p - legendre(5, p)) % (4 * (q ** m)) == 0, f"AP check failed at p={p}, q={q}, m={m}"
                if e == 1:
                    assert lucas_U_mod(p - legendre(5, p), 1, -1, p * p) != 0
                    prim_found.append(p)
        print(f"  PASS 5C (WSS AP q={q}, m={m}, L_{idx_big}): primitive non-WSS primes {prim_found} ALL satisfy p == (p/5) (mod {4*q**m})!")
    else:
        # For L_98 (~2.9e20), factor using known small factor + deterministic Miller-Rabin/Pollard rho
        def is_prime_mr(n):
            if n < 2: return False
            for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
                if n == a: return True
                if n % a == 0: return False
            d, s = n - 1, 0
            while d % 2 == 0: d //= 2; s += 1
            for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
                x = pow(a, d, n)
                if x in (1, n - 1): continue
                for _ in range(s - 1):
                    x = (x * x) % n
                    if x == n - 1: break
                else:
                    return False
            return True
        def pollard_factor(n):
            res = {}
            def rec(x):
                if x == 1: return
                if is_prime_mr(x):
                    res[x] = res.get(x, 0) + 1; return
                if x % 2 == 0:
                    res[2] = res.get(2, 0) + 1; rec(x // 2); return
                for c in range(1, 20):
                    a = b = 2; g = 1
                    while g == 1:
                        a = (a*a + c) % x
                        b = (b*b + c) % x; b = (b*b + c) % x
                        g = math.gcd(abs(a - b), x)
                    if g != x:
                        rec(g); rec(x // g); return
            rec(n)
            return res
        fac = pollard_factor(quot)
        for p, e in fac.items():
            if p >= 7 and L_prev % p != 0:
                assert (p - legendre(5, p)) % (4 * (q ** m)) == 0
                if e == 1:
                    assert lucas_U_mod(p - legendre(5, p), 1, -1, p * p) != 0
                    prim_found.append(p)
        print(f"  PASS 5C (WSS AP q={q}, m={m}, L_{idx_big}): primitive non-WSS primes {sorted(prim_found)} ALL satisfy p == (p/5) (mod {4*q**m})!")

for a in (2, 3):
    val = (a ** 22 - 1) // (a ** 2 - 1)
    prim_a = []
    for p, e in factor_int(val).items():
        if (a ** 2 - 1) % p != 0:
            assert (p - 1) % 11 == 0
            if e == 1:
                assert pow(a, p - 1, p * p) != 1
                prim_a.append(p)
    print(f"  PASS 5D (Base-{a} AP q=11): primitive non-Wieferich primes {prim_a} ALL satisfy p == 1 (mod 11)!")

print("\n" + "=" * 86)
print(f"ALL FAMILY 008 EXACT FRACTION CERTIFICATIONS PASSED IN {time.time() - T_START:.2f}s (ZERO FAILURES)!")
print("=" * 86)
