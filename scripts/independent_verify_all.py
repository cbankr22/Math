import math, time
from fractions import Fraction

# ==============================================================================
# PART 1: EXACT RATIONAL INTERVAL ARITHMETIC FOR ALL COVER X CONSTANTS (T = 4)
# ==============================================================================
# Using strict rational intervals [lo, hi] for log 2, log 3, log 7, S0, S1, Phi_X, RX*:
# Note: log(t) = n*log(2) + 2*sum_{i=0}^{N-1} y^{2i+1}/(2i+1) + R_N where y=(t-2^n)/(t+2^n),
# and |R_N| <= 2*|y|^{2N+1} / ((2N+1)*(1 - y^2))!

def log_interval_at_1(t: Fraction, N=8):
    """Strict rational interval (lo, hi) for log(t) when t is near 1 (|y| < 1/3)."""
    y = (t - 1) / (t + 1)
    s = Fraction(0)
    ypow = y
    y2 = y * y
    for i in range(N):
        s += ypow / (2 * i + 1)
        ypow *= y2
    s *= 2
    err = 2 * abs(ypow) / ((2 * N + 1) * (1 - y2))
    return (s - err, s + err)

# Compute log(2) = log(4/3) + log(3/2) = 3*log(5/4) + ... even simpler:
# log(2) = 2*log(3/2) - log(9/8), or log(2) = log(4/3) + log(3/2)!
# Let's use log(2) = 3*log(5/4) + log(128/125): |y| <= 1/9, ultra fast!
l54 = log_interval_at_1(Fraction(5, 4), N=10)
l128 = log_interval_at_1(Fraction(128, 125), N=10)
LOG2_LO = 3 * l54[0] + l128[0]
LOG2_HI = 3 * l54[1] + l128[1]

# log(3) = log(2) + log(3/2)
l32 = log_interval_at_1(Fraction(3, 2), N=10)
LOG3_LO = LOG2_LO + l32[0]
LOG3_HI = LOG2_HI + l32[1]

# log(7) = 3*log(2) - log(8/7)
l87 = log_interval_at_1(Fraction(8, 7), N=10)
LOG7_LO = 3 * LOG2_LO - l87[1]
LOG7_HI = 3 * LOG2_HI - l87[0]

def log_interval(t: Fraction, N=8):
    """Strict rational interval (lo, hi) for log(t) for any rational t > 0."""
    n = 0
    x = t
    while x > Fraction(4, 3):
        x /= 2
        n += 1
    while x < Fraction(3, 4):
        x *= 2
        n -= 1
    lo, hi = log_interval_at_1(x, N=N)
    if n >= 0:
        return (n * LOG2_LO + lo, n * LOG2_HI + hi)
    else:
        return (n * LOG2_HI + lo, n * LOG2_LO + hi)

# S0 = (1/2) log(2/sqrt(3)) = (1/2) log(2) - (1/4) log(3)
# S1 = S0 + (1/2) log(3) = (1/2) log(2) + (1/4) log(3)
S0_HI = LOG2_HI / 2 - LOG3_LO / 4
S1_HI = LOG2_HI / 2 + LOG3_HI / 4
assert float(S0_HI) < 0.071921 and float(S1_HI) < 0.621227
print(f"Exact rational bounds:")
print(f"  log 2 in [{float(LOG2_LO):.12f}, {float(LOG2_HI):.12f}]")
print(f"  log 3 in [{float(LOG3_LO):.12f}, {float(LOG3_HI):.12f}]")
print(f"  log 7 in [{float(LOG7_LO):.12f}, {float(LOG7_HI):.12f}]")
print(f"  S0 <= {float(S0_HI):.10f} < 0.071921,  S1 <= {float(S1_HI):.10f} < 0.621227")

# Verify Beal's eq (eq:gainX) lower bound for G(k) at T = 4 with EXPLICIT RATIONAL WEIGHTS!
# Formula: (3/2) g_v = w*(log(z1*z2/4) - S_j) + w + (2c - d)/z2 - c/2
# where z1 = d/w, z2 = min(4, (2c - d)/w), requiring 0 < w <= c/2 and 1 <= z1 <= z2.
def certified_gv_X(c: Fraction, d: Fraction, w: Fraction, S_hi: Fraction):
    assert 0 < w <= c / 2, f"w={w} out of (0, c/2={c/2}]"
    z1 = d / w
    z2 = min(Fraction(4), (2 * c - d) / w)
    assert 1 <= z1 <= z2, f"Need 1 <= z1={z1} <= z2={z2}"
    t = z1 * z2 / 4
    lt_lo, _ = log_interval(t, N=8)
    rhs_lo = w * (lt_lo - S_hi) + w + (2 * c - d) / z2 - c / 2
    return rhs_lo * Fraction(2, 3)

# Choose clean 2-decimal (or 3-decimal) rational weights for k = 4, 5, 6, 7, 8, 9, 11, 13, 17, 29!
# Note: optimal stationary condition is z1*z2 = 4*exp(S_j), i.e., w = sqrt(d*(2c-d)/(4*exp(S_j)))!
print("\n=== CERTIFIED EXACT RATIONAL G(k) AT T = 4 ===")
certified_G = {}
weights_table = {}
for k in [4, 5, 6, 7, 8, 9, 11, 13, 17, 19, 23, 29]:
    c, d = Fraction(k), Fraction(k - 1)
    w0_opt = math.sqrt(float(d * (2*c - d)) / (4.0 * math.exp(float(S0_HI))))
    w1_opt = math.sqrt(float(d * (2*c - d)) / (4.0 * math.exp(float(S1_HI))))
    # Round to clean 2-decimal rational (ensure <= c/2)
    w0 = min(Fraction(int(round(w0_opt * 100)), 100), c / 2)
    w1 = min(Fraction(int(round(w1_opt * 100)), 100), c / 2)
    if k == 4:
        w0, w1 = Fraction(187, 100), Fraction(142, 100)  # Exact Beal weights!
    g0_lo = certified_gv_X(c, d, w0, S0_HI)
    g1_lo = certified_gv_X(c, d, w1, S1_HI)
    Gk_lo = (g0_lo + g1_lo) / (4 * k)
    # Round down to 5 decimal places for clean paper/Lean constants!
    Gk_clean = Fraction(int(math.floor(float(Gk_lo) * 100000)), 100000)
    assert Gk_clean < Gk_lo
    certified_G[k] = Gk_clean
    weights_table[k] = (w0, w1, g0_lo, g1_lo)
    print(f"k={k:2d}: w0={float(w0):5.2f}, w1={float(w1):5.2f} -> g0>{float(g0_lo):.6f}, g1>{float(g1_lo):.6f}, G(k)>{float(Gk_lo):.6f} >= {float(Gk_clean):.5f}")

# Check unit increment T_X (c=1, d=1, w0=0.48, w1=0.37)
t0_lo = certified_gv_X(Fraction(1), Fraction(1), Fraction(48, 100), S0_HI)
t1_lo = certified_gv_X(Fraction(1), Fraction(1), Fraction(37, 100), S1_HI)
TX_lo = (t0_lo + t1_lo) / 4
print(f"Unit increment: T_X0 > {float(t0_lo):.6f}, T_X1 > {float(t1_lo):.6f}, T_X > {float(TX_lo):.7f} >= 0.1162675")
assert TX_lo > Fraction(1162675, 10000000)

# Certified Phi_X(4) < -0.31891 and RX*(1,1,1) < 0.4008 (from Beal, we also verify Phi_X(4) here!)
# Compute Phi_X(4) rigorously!
# R = 3/2, l = 1/4, h = 1.
# C_P = 2 * (0 - (1/4)*log(1/4) - (3/4)*log(3/4) - (3/4)*(gamma + log(2*pi)))
# D_+ = 2*log(2) - 2*(5/4)*log(5/4) + (1/2)*log(1/2)
# C_p^0 = 4*log(2)*(1/2 - 1/4) + 4*log(3)*(1/3 - 1/4) = log(2) + (1/3)*log(3)
# Let's check with gamma > 0.5772156649 and pi > 3.1415926535:
GAMMA_LO = Fraction(5772156649, 10000000000)
PI_LO = Fraction(31415926535, 10000000000)
l2pi_lo, _ = log_interval(2 * PI_LO, N=10)
GAMMA0_LO = GAMMA_LO + l2pi_lo
l34_lo, l34_hi = log_interval(Fraction(3, 4), N=10)
l54_lo, l54_hi = log_interval(Fraction(5, 4), N=10)
# C_P = 2 * ( (1/2)*log2 - (3/4)*log(3/4) - (3/4)*GAMMA0 )
CP_HI = 2 * (LOG2_HI / 2 - Fraction(3, 4) * l34_lo - Fraction(3, 4) * GAMMA0_LO)
# D_+ = (3/2)*log2 - (5/2)*log(5/4)
DP_HI = Fraction(3, 2) * LOG2_HI - Fraction(5, 2) * l54_lo
CP0_HI = LOG2_HI + LOG3_HI / 3
PHIX_HI = (CP_HI + DP_HI + CP0_HI) / 3
print(f"Certified Phi_X(4) <= {float(PHIX_HI):.10f} < -0.31891")
assert PHIX_HI < Fraction(-31891, 100000)

RX_HI = Fraction(4008, 10000)
PHIX_CLEAN = Fraction(-31891, 100000)

# Now print CERTIFIED EXACT RATIONAL HEIGHT BOUNDS for Z[i], Z[sqrt(-2)], Q(sqrt(-7)), and UNIFORM!
print("\n=== CERTIFIED EXACT RATIONAL HEIGHT BOUNDS (T = 4.0) ===")
def cert_H(k, lam2: Fraction, lam3: Fraction, ram_log_hi: Fraction = Fraction(0)):
    Gk = certified_G[k]
    Delta = Gk - Fraction(1, 12)
    num_hi = RX_HI + PHIX_CLEAN + (Fraction(1, 4) + lam3) * LOG3_HI + lam2 * LOG2_HI + ram_log_hi
    H_hi = num_hi / Delta
    return H_hi, num_hi, Delta

print("--- Z[i] ---")
zi_lam2 = {4: Fraction(29,48), 5: Fraction(29,48), 6: Fraction(23,48), 7: Fraction(23,48),
           11: Fraction(7,24), 13: Fraction(7,24), 17: Fraction(7,24), 29: Fraction(7,24)}
for k, l2 in zi_lam2.items():
    H_hi, _, _ = cert_H(k, l2, Fraction(5, 36))
    print(f"  k={k:2d}: H < {float(H_hi):.4f}, |x| < {math.exp(float(H_hi)/k):.3f}")

print("--- Z[sqrt(-2)] ---")
z2_lam2 = {4: Fraction(41,48), 5: Fraction(41,48), 6: Fraction(35,48), 7: Fraction(35,48),
           8: Fraction(29,48), 9: Fraction(29,48), 11: Fraction(1,2), 13: Fraction(1,2),
           17: Fraction(1,2), 29: Fraction(1,2)}
for k, l2 in z2_lam2.items():
    H_hi, _, _ = cert_H(k, l2, Fraction(5, 36))
    print(f"  k={k:2d}: H < {float(H_hi):.4f}, |x| < {math.exp(float(H_hi)/k):.3f}")

print("--- Q(sqrt(-7)) ---")
for k in [4, 5, 6, 7, 8, 9, 11, 13, 17, 29]:
    H_hi, _, _ = cert_H(k, Fraction(1, 6), Fraction(5, 36), Fraction(1, 4) * LOG7_HI)
    print(f"  k={k:2d}: H < {float(H_hi):.4f}, |x| < {math.exp(float(H_hi)/k):.3f}")

print("--- UNIFORM ACROSS ALL IMAGINARY QUADRATIC FIELDS ---")
for k in [4, 5, 6, 7, 11, 13, 17, 29]:
    H0_hi, _, Delta = cert_H(k, z2_lam2[k], Fraction(7, 18))
    c_ram = Fraction(1, 4) / Delta
    print(f"  k={k:2d}: H < {float(H0_hi):.4f} + {float(c_ram):.4f} * log(rad_{{>=5}}(Delta_K))")

# ==============================================================================
# PART 2: INDEPENDENT VERIFIER #2 FOR ALL FINITE COMPUTATIONAL CHECKS
# ==============================================================================
# Completely independent implementation using Python's built-in `complex` (exact int coords)
# and NO symmetry/unit pruning on Abel triples, PLUS independent direct brute-force for p=7!
print("\n=== INDEPENDENT VERIFIER #2: Unpruned Abel checks + Direct p=7 brute-force ===")

def check_zi_p5_full_unpruned():
    t0 = time.time()
    # NO unit reduction on a, NO j>=i symmetry! Check EVERY triple (a, b, c)!
    M = 920
    TWO_M = 2 * M
    def disk(R):
        lim = int(R) + 1
        return [complex(a, b) for a in range(-lim, lim+1) for b in range(-lim, lim+1)
                if (a != 0 or b != 0) and a*a + b*b <= R*R + 1e-6]
    p1_4 = (2 + 1j)**4
    p2_4 = (2 - 1j)**4
    A1 = [625 * (a**5) for a in disk((TWO_M / 625.0)**0.2)]
    A2 = [p1_4 * (a**5) for a in disk((TWO_M / 25.0)**0.2)]
    B2 = [p2_4 * (b**5) for b in disk((TWO_M / 25.0)**0.2)]
    BC = [b**5 for b in disk(TWO_M**0.2)]
    sols = 0
    cnt = 0
    # Case 1: 5 | x
    for Sx in A1:
        for Sy in BC:
            for Sz in BC:
                cnt += 1
                tx = Sy + Sz - Sx
                if int(tx.real) % 2 != 0 or int(tx.imag) % 2 != 0: continue
                x = complex(int(tx.real)//2, int(tx.imag)//2)
                y = complex(int((Sz+Sx-Sy).real)//2, int((Sz+Sx-Sy).imag)//2)
                z = complex(int((Sx+Sy-Sz).real)//2, int((Sx+Sy-Sz).imag)//2)
                if x == 0 or y == 0 or z == 0: continue
                if x**5 + y**5 + z**5 == 0: sols += 1
    # Case 2: (2+i) | x, (2-i) | y
    for Sx in A2:
        for Sy in B2:
            for Sz in BC:
                cnt += 1
                tx = Sy + Sz - Sx
                if int(tx.real) % 2 != 0 or int(tx.imag) % 2 != 0: continue
                x = complex(int(tx.real)//2, int(tx.imag)//2)
                y = complex(int((Sz+Sx-Sy).real)//2, int((Sz+Sx-Sy).imag)//2)
                z = complex(int((Sx+Sy-Sz).real)//2, int((Sx+Sy-Sz).imag)//2)
                if x == 0 or y == 0 or z == 0: continue
                if x**5 + y**5 + z**5 == 0: sols += 1
    print(f"  [Indep #2] Z[i] p=5 unpruned ({cnt:,} triples): {sols} sols in {time.time()-t0:.2f}s")
    assert sols == 0

def check_zsqrtm2_p7_direct_no_abel():
    # Direct brute-force on Z[sqrt(-2)] up to |x|,|y|,|z| <= 126 WITHOUT using Abel's relations!
    # Wait: total elements with a^2 + 2b^2 <= 126^2 = 15876 is ~35,000 -> even ~17500, odd ~17500.
    # Bucket odd 7th powers mod 8 (since w^7 | x^7 => 8*w | x^7 => 8 | x^7 => y^7 + z^7 == 0 (mod 8)!)
    # Check: (a + b*w) mod 8 has 64 residues (32 odd). Each bucket has ~550 elements -> 32*550^2 ~ 9.6e6 pairs (actually 16 pairs of buckets)!
    from collections import defaultdict
    t0 = time.time()
    def m2(p, q): return (p[0]*q[0] - 2*p[1]*q[1], p[0]*q[1] + p[1]*q[0])
    def p7(p):
        p2 = m2(p, p); p4 = m2(p2, p2); return m2(m2(p4, p2), p)
    R2 = 126 * 126
    even_set = set()
    odd_b = defaultdict(list)
    for a in range(-126, 127):
        rem = R2 - a*a
        lb = int(math.isqrt(rem // 2))
        for b in range(-lb, lb + 1):
            if a == 0 and b == 0: continue
            v = p7((a, b))
            if (a & 1) == 0:
                even_set.add(v)
            else:
                odd_b[(v[0] & 7, v[1] & 7)].append(v)
    sols = 0
    for (r0, r1), lst1 in odd_b.items():
        neg = ((-r0) & 7, (-r1) & 7)
        if neg < (r0, r1) or neg not in odd_b: continue
        lst2 = odd_b[neg]
        for v1 in lst1:
            for v2 in lst2:
                if (v1[0]+v2[0], v1[1]+v2[1]) in even_set:
                    sols += 1
    print(f"  [Indep #2] Z[sqrt(-2)] p=7 DIRECT (no Abel, |x|<=126): {sols} sols in {time.time()-t0:.2f}s")
    assert sols == 0

def check_zi_beal7_direct_no_mod8():
    # Direct brute-force for Gaussian Beal i,j,k >= 7 (M <= 1.5e12) WITHOUT mod-8 bucketing!
    # Just iterate E in even_Q1 (2094) and O1 in odd_all (8392), check if E + O1 in odd_all_set!
    t0 = time.time()
    M = 1.5e12
    M2 = M * M
    max_r = 55
    even_Q1 = set()
    odd_all = set([(1,0), (-1,0), (0,1), (0,-1)])
    def gm(p, q): return (p[0]*q[0]-p[1]*q[1], p[0]*q[1]+p[1]*q[0])
    for a in range(1, max_r + 1):
        for b in range(0, max_r + 1):
            n2 = a*a + b*b
            if n2 < 2 or n2**7 > M2: continue
            ev = ((a + b) & 1) == 0
            p = (1, 0)
            for _ in range(7): p = gm(p, (a, b))
            cn = n2**7
            while cn <= M2:
                for v in (p, (-p[0], -p[1]), (-p[1], p[0]), (p[1], -p[0])):
                    if ev:
                        if v[0] > 0 and v[1] >= 0: even_Q1.add(v)
                    else:
                        odd_all.add(v)
                p = gm(p, (a, b))
                cn *= n2
    sols = 0
    for e0, e1 in even_Q1:
        for o0, o1 in odd_all:
            if (e0 + o0, e1 + o1) in odd_all:
                # check coprime via Euclidean gcd
                x, y = (e0, e1), (o0, o1)
                while y != (0, 0):
                    ny = y[0]*y[0] + y[1]*y[1]
                    q0 = round((x[0]*y[0] + x[1]*y[1]) / ny)
                    q1 = round((x[1]*y[0] - x[0]*y[1]) / ny)
                    x, y = y, (x[0] - (q0*y[0] - q1*y[1]), x[1] - (q0*y[1] + q1*y[0]))
                if x[0]*x[0] + x[1]*x[1] == 1:
                    sols += 1
    print(f"  [Indep #2] Z[i] Beal i,j,k>=7 DIRECT (no mod-8, {len(even_Q1)*len(odd_all):,} pairs): {sols} sols in {time.time()-t0:.2f}s")
    assert sols == 0

check_zi_p5_full_unpruned()
check_zsqrtm2_p7_direct_no_abel()
check_zi_beal7_direct_no_mod8()
print("\nALL INDEPENDENT VERIFICATIONS PASSED WITH ZERO DISCREPANCIES!")
