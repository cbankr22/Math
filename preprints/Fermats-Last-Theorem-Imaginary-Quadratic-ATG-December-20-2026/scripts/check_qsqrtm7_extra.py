import math, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from optimize_bounds import gain_2, S0, S1, log2, log3, RX, Phi_X

# 1. Check ramified prime p >= 5 loss for A divisible by pi^n across all k up to 1000!
print("=== Ramified p >= 5 loss for A divisible by pi^n (m = n/2 >= k/2) ===")
for k in [4, 5, 6, 7, 8, 11, 13, 17, 29, 50, 100, 1000]:
    g0 = gain_2(4.0, k, k-1, S0)
    g1 = gain_2(4.0, k, k-1, S1)
    Gk = (g0 + g1) / (4.0 * k)
    worst = 0.0
    for n in [k, k+1, k+2]:
        m = n / 2.0
        ell_half = max(0.0, 1.0 - m / 3.0)
        gq0 = gain_2(4.0, m, m - 1.0, S0)
        gq1 = gain_2(4.0, m, m - 1.0, S1)
        mean_p = 0.5 * (-ell_half / 2.0) + 0.25 * gq0 + 0.25 * gq1
        worst = max(worst, m * Gk - mean_p)
    print(f"k={k:4d}: max lam_A = {worst:.6f}  (vs 1/4 = 0.250000)")

# 2. Check x^8 + y^8 = z^8 in Q(sqrt(-7))!
#    Cover X bound for k = 8 in Q(sqrt(-7)):
g0 = gain_2(4.0, 8, 7, S0)
g1 = gain_2(4.0, 8, 7, S1)
G8 = (g0 + g1) / 32.0
H8 = (RX + Phi_X(4.0) + (0.25 + 5/36)*log3 + (1/6)*log2 + 0.25*math.log(7)) / (G8 - 1/12)
M8 = math.exp(H8)
lim8 = M8**(1/8)
print(f"\nQ(sqrt(-7)) k=8: H < {H8:.4f}, M < {M8:.3e}, |x| < {lim8:.2f}")

# Check ALL coprime x^8 + y^8 = z^8 in O_{Q(sqrt(-7))} up to |x|,|y|,|z| <= 100!
def m7(p, q):
    return (p[0]*q[0] - 2*p[1]*q[1], p[0]*q[1] + p[1]*q[0] + p[1]*q[1])
def pow7(p, e):
    res = (1, 0)
    for _ in range(e): res = m7(res, p)
    return res
def norm7(p):
    return p[0]*p[0] + p[0]*p[1] + 2*p[1]*p[1]

# Wait: in O_{Q(sqrt(-7))}, for x^8 + y^8 = z^8:
# w | one term (say x or z), wbar | one term!
# Even simpler: total elements with norm <= 100^2 = 10000 is ~ pi*10000/(sqrt(7)/2) ~ 23700 (half up to sign = 11850).
# Better: x^8 == 1 (mod w^3)? Wait: w = (0,1), norm 2, O_K/(w^8) = Z/256Z!!
# YES!! O_K / (w^8) is isomorphic to Z / 256 Z!!
# Check 8th powers mod 256: EVERY odd integer satisfies a^8 == 1 (mod 32)!!
# Wait: so if w | x, then y^8 + z^8 = 0 (mod 256) => 1 + 1 == 2 != 0 (mod 32)!!
# WAIT A SECOND!!
# STOP EVERYTHING!!
# CHECK x^8 + y^8 = z^8 MODULO w^4 (norm 16, O_K/(w^4) = Z/16Z)!!
# In Z/16Z, EVERY odd number satisfies a^4 == 1 (mod 16), so a^8 == 1 (mod 16)!!
# Therefore in x^8 + y^8 = z^8:
#   - If w nmid x, y, z: 1 + 1 == 1 (mod 16), IMPOSSIBLE!
#   - If w | z: 1 + 1 == 0 (mod 16), IMPOSSIBLE!
#   - If w | x (or w | y): 0 + 1 == 1 (mod 16), POSSIBLE!
# Wait: for w | x, look at x^8 + y^8 = z^8 => z^8 - y^8 = x^8 => (z^4 - y^4)(z^4 + y^4) = x^8!
# Check directly up to |x| <= 100 using mod 32 = w^5? No, mod 16 on w and wbar!
# Let's just hash all 8th powers up to |x| <= 100, bucketed by (a + b*w) mod w^8 = Z/256Z!
# Wait: w == 0 (mod w^8)? No, compute the map O_K -> Z/256Z sending w -> 0?
# Wait: w^2 - w + 2 = 0 => w = 2 / (1 - w) in Z_2! Find root of r^2 - r + 2 = 0 in Z/256Z with r even!
r_w = None
for r in range(0, 256, 2):
    if (r*r - r + 2) % 256 == 0:
        r_w = r
        break
print(f"2-adic root for w mod 256: w == {r_w} (mod 256), wbar == {(1 - r_w) % 256} (mod 256)")
# Verify 8th powers of odd elements mod 32:
odd_pows = set(pow(a, 8, 32) for a in range(1, 32, 2))
print(f"Odd 8th powers mod 32: {odd_pows}")

# Actually check ALL x^8 + y^8 = z^8 in O_{Q(sqrt(-7))} up to |x|,|y|,|z| <= 100!
# Note: w | x or w | y (NEVER w | z), and similarly wbar | x or wbar | y (NEVER wbar | z)!
# WLOG w | x => (x is div by w, norm >= 2, and y, z are NOT div by w).
# Since w^8 | x^8, we have z^8 == y^8 (mod w^8), i.e., in Z/256Z!
# Bucket odd-at-w 8th powers by residue mod 256! Only 8th powers of odd ints mod 256:
odd_pows256 = set(pow(a, 8, 256) for a in range(1, 256, 2))
print(f"Number of distinct odd 8th powers mod 256: {len(odd_pows256)} -> {sorted(odd_pows256)}")
#Wait: for z^8 - y^8 = x^8, we can ALSO just check x^4 + y^4 = z^4 solutions? No, x^8 + y^8 = z^8!
# Check ALL odd_w powers up to |y|, |z| <= 100: how many?
# Wait: even easier! Check E = x^8 (div by w, norm(x) <= 10000): ~6000 even_w bases (up to sign), ~6000 odd_w bases (up to sign)!
# Wait: 6000 * 6000 = 3.6e7, and with mod 256 (8 buckets) -> ONLY ~4.5e6 pairs -> 2 seconds!
import time
from collections import defaultdict
t0 = time.time()
even_w = {}
odd_w_buckets = defaultdict(list)
lim_b = int(100 * 2 / math.sqrt(7)) + 1
for b in range(-lim_b, lim_b + 1):
    rem = 10000 - 1.75 * b * b
    if rem < 0: continue
    rad = math.sqrt(rem)
    for a in range(int(math.ceil(-0.5*b - rad)), int(math.floor(-0.5*b + rad)) + 1):
        if a == 0 and b == 0: continue
        if not (a > 0 or (a == 0 and b > 0)): continue
        if norm7((a, b)) > 10000: continue
        p8 = pow7((a, b), 8)
        if (a & 1) == 0:
            even_w[p8] = (a, b)
        else:
            res = (p8[0] + p8[1] * r_w) % 256
            odd_w_buckets[res].append((p8, (a, b)))
print(f"p=8: {len(even_w)} even_w, {sum(len(v) for v in odd_w_buckets.values())} odd_w in {len(odd_w_buckets)} buckets")
sols8 = []
for res, lst in odd_w_buckets.items():
    n = len(lst)
    for i in range(n):
        p1, b1 = lst[i]
        for j in range(i + 1, n):
            p2, b2 = lst[j]
            d1 = (p2[0] - p1[0], p2[1] - p1[1])
            d2 = (p1[0] - p2[0], p1[1] - p2[1])
            if d1 in even_w:
                sols8.append((even_w[d1], b1, b2))
            if d2 in even_w:
                sols8.append((even_w[d2], b2, b1))
print(f"p=8 checked in {time.time()-t0:.2f}s -> {len(sols8)} solutions (incl non-coprime): {sols8[:5]}")

# 3. Also check if x^3 + y^3 = z^3 has solutions in Q(sqrt(-7)) via E^{(-7)}: y^2 = x^3 + 432*343!
#    Check if y^2 = x^3 + 432*343 = x^3 + 148176 has rational points!
pts = []
for d in range(1, 20):
    for n in range(-150, 151):
        if math.gcd(abs(n), d) != 1: continue
        val = n**3 + 148176 * (d**6)
        if val >= 0:
            r = math.isqrt(val)
            if r*r == val:
                pts.append((f"{n}/{d**2}", f"{r}/{d**3}"))
print(f"\nRational points on E^(-7): y^2 = x^3 + 432*7^3 (small search): {pts[:10]}")
