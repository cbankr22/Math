import math, os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from optimize_bounds import Phi_X, O_X, gain_2, S0, S1, log2, log3, RX

# 1. Exact Cover X bounds for Q(sqrt(-7)):
#    2 splits (unramified -> lam2 <= 1/6 for k >= 4!)
#    3 inert  (unramified -> lam3 <= 5/36 for k >= 4!)
#    7 ramified (e_0 = 2, p=7 > 3 -> lam7 <= 1/4 for k >= 4!)
log7 = math.log(7)
print("=== Cover X bounds for Q(sqrt(-7)) (T = 4.0) ===")
for k in [4, 5, 6, 7, 11, 13, 17, 19, 23, 29]:
    g0 = gain_2(4.0, k, k-1, S0)
    g1 = gain_2(4.0, k, k-1, S1)
    Gk = (g0 + g1) / (4.0 * k)
    Delta = Gk - 1.0/12.0
    phi = Phi_X(4.0)
    lam2 = 1.0/6.0
    lam3 = 5.0/36.0
    lam7 = 0.25
    num = RX + phi + (0.25 + lam3)*log3 + lam2*log2 + lam7*log7
    H = num / Delta
    lim = math.exp(H / k)
    abel_lb = 2**(k/2.0 - 1.0)
    status = "DEAD BY ABEL!" if (k >= 5 and abel_lb > lim) else ""
    print(f"k={k:2d}: H<{H:6.3f}, M<2^{H/log2:5.2f}, |x|<{lim:8.2f}  (2^(k/2-1)={abel_lb:7.2f}) {status}")

# 2. Check O_K for K = Q(sqrt(-7)): basis 1, w = (1 + sqrt(-7))/2, w^2 = w - 2.
#    Norm(a + b*w) = a^2 + a*b + 2*b^2.
#    Note: 2 = w * (1 - w), both of norm 2!
def m7(p, q):
    # (a + b*w)(c + d*w) = (ac - 2bd) + (ad + bc + bd)w
    return (p[0]*q[0] - 2*p[1]*q[1], p[0]*q[1] + p[1]*q[0] + p[1]*q[1])

def pow7(p, e):
    res = (1, 0)
    base = p
    while e > 0:
        if e & 1:
            res = m7(res, base)
        base = m7(base, base)
        e >>= 1
    return res

def add7(p, q):
    return (p[0]+q[0], p[1]+q[1])

def norm7(p):
    return p[0]*p[0] + p[0]*p[1] + 2*p[1]*p[1]

# Check w^4 + (1-w)^4 = 1
assert add7(pow7((0, 1), 4), pow7((1, -1), 4)) == (1, 0)
print("\nVerified Q(sqrt(-7)) 4th power: w^4 + (1-w)^4 = 1^4!")

# Check small solutions to x^3 + y^3 = z^3 in O_{Q(sqrt(-7))}
cubes = {}
for a in range(-15, 16):
    for b in range(-10, 11):
        if a == 0 and b == 0: continue
        c = pow7((a, b), 3)
        cubes[c] = (a, b)
found3 = []
for k1, v1 in cubes.items():
    for k2, v2 in cubes.items():
        s = add7(k1, k2)
        if s in cubes:
            found3.append((v1, v2, cubes[s]))
            if len(found3) >= 3: break
    if len(found3) >= 3: break
print("Small x^3 + y^3 = z^3 in Q(sqrt(-7)):", found3)

# Check Abel verifier for p = 5, 7, 11 in Q(sqrt(-7))!
# Note: in O_{Q(sqrt(-7))}:
#   2 = w * wbar, where w = (0,1), wbar = (1,-1), both norm 2.
#   Check divisibility by w: (a + b*w) is div by w iff a is even!
#   Proof: (a + b*w) * wbar = (a + b*w)(1 - w) = (a + 2b) + (b - a)w.
#   Divisible by 2 iff a is even AND b - a is even? Wait: w * (c + d*w) = (-2d) + (c + d)w!
#   So a + b*w is a multiple of w iff 2 | a! (Then d = -a/2, c = b + a/2!)
#   And a + b*w is a multiple of wbar = 1 - w iff (a + b*w) mod wbar = a + b*1 = a + b == 0 (mod 2), i.e. 2 | (a + b)!
#   Check! wbar * (c + d*w) = (c + 2d) + (-c)w -> sum of coords is 2d (even)! YES!!
#
#   In ANY coprime x^p + y^p + z^p = 0 in O_{Q(sqrt(-7))}:
#   EXACTLY ONE of x,y,z is divisible by w (so a even), AND EXACTLY ONE is divisible by wbar (so a+b even)!
#   Wait: if w | x, then w | (y+z) => 2 | (y+z)_0!
#   Let's check p = 11 first: |x| < 23.90 => |y+z| < 47.80!
#   Wait: 11 splits into (2+w)(3-w) of norm 11! Since 11^5 = 161051 > 47.8, NO prime above 11 divides x,y,z!
#   Wait: w | x => w^11 | (y+z), so |y+z| >= 2^(11/2) = 45.255!
#   AND since y+z = a^11 with w | a, |a| >= sqrt(2), so |a|^11 >= 45.255; next norm div by w is norm 4 (|a|=2, |a|^11 = 2048 >> 47.8)!
#   SO FOR p=11: a = +/- w ONLY, and |b|, |c| <= 47.8^(1/11) = 1.421 < sqrt(2), SO b, c in {+1, -1} ONLY!!
#   CHECK THAT: if b, c in {+1, -1} and a = w, then 2x = b^11 + c^11 - w^11, 2y = c^11 - b^11 + w^11:
#   Wait: w^11 has odd/even check: let's just check ALL a, b, c for p=5, 7, 11 in Q(sqrt(-7))!!

def disk7(R, pos=False):
    res = []
    R2 = R * R
    # a^2 + a*b + 2*b^2 = (a + b/2)^2 + (7/4)*b^2 <= R^2
    lim_b = int(math.floor(R * 2.0 / math.sqrt(7.0))) + 1
    for b in range(-lim_b, lim_b + 1):
        rem = R2 - 1.75 * b * b
        if rem < -1e-9: continue
        rad = math.sqrt(max(0.0, rem))
        lo = int(math.ceil(-0.5*b - rad - 1e-9))
        hi = int(math.floor(-0.5*b + rad + 1e-9))
        for a in range(lo, hi + 1):
            if a == 0 and b == 0: continue
            if norm7((a, b)) <= R2 + 1e-9:
                if pos:
                    if a > 0 or (a == 0 and b > 0):
                        res.append((a, b))
                else:
                    res.append((a, b))
    return res

def check7_abel(p, M, factors_list):
    """factors_list: list of (f_x, f_y, f_z) extra factor tuples for y+z = fx*a^p, z+x = fy*b^p, x+y = fz*c^p."""
    t0 = time.time()
    TWO_M = 2.0 * M
    total_cnt = 0
    sols = []
    for (fx, fy, fz, sym_yz) in factors_list:
        nx, ny, nz = math.sqrt(norm7(fx)), math.sqrt(norm7(fy)), math.sqrt(norm7(fz))
        Ra = (TWO_M / nx) ** (1.0 / p)
        Rb = (TWO_M / ny) ** (1.0 / p)
        Rc = (TWO_M / nz) ** (1.0 / p)
        # Note: w divides one of x,y,z; since factors might break symmetry, require w | (one of a,b,c) or just check all!
        # Even simpler: check if disk sizes are tiny!
        As = [m7(fx, pow7(a, p)) for a in disk7(Ra, pos=True)]
        Bs = [m7(fy, pow7(b, p)) for b in disk7(Rb, pos=False)]
        Cs = Bs if sym_yz else [m7(fz, pow7(c, p)) for c in disk7(Rc, pos=False)]
        for Sx in As:
            for i, Sy in enumerate(Bs):
                st = i if sym_yz else 0
                for j in range(st, len(Cs)):
                    Sz = Cs[j]
                    total_cnt += 1
                    tx0, tx1 = Sy[0]+Sz[0]-Sx[0], Sy[1]+Sz[1]-Sx[1]
                    if (tx0 & 1) or (tx1 & 1): continue
                    ty0, ty1 = Sz[0]+Sx[0]-Sy[0], Sz[1]+Sx[1]-Sy[1]
                    tz0, tz1 = Sx[0]+Sy[0]-Sz[0], Sx[1]+Sy[1]-Sz[1]
                    x = (tx0//2, tx1//2)
                    y = (ty0//2, ty1//2)
                    z = (tz0//2, tz1//2)
                    if x == (0,0) or y == (0,0) or z == (0,0): continue
                    if add7(add7(pow7(x, p), pow7(y, p)), pow7(z, p)) == (0,0):
                        sols.append((x, y, z))
    print(f"Q(sqrt(-7)) p={p} (M={M}): checked {total_cnt:,} triples in {time.time()-t0:.3f}s -> {len(sols)} sols: {sols}")

# p = 11: M = 25 (Cover X gives 23.90), 11 splits into norm-11 primes, 11^(10/2)=161051 > 50, so no factor!
check7_abel(11, 25, [((1,0), (1,0), (1,0), True)])

# p = 7: M = 205 (Cover X gives 199.4), 7 = -(sqrt(-7))^2 = -(-1 + 2w)^2 is RAMIFIED!
# Wait: let pi7 = sqrt(-7) = (-1, 2), norm = 7.
# If pi7 | x, what is v_{pi7}(P_7(y,z))?
# P_7(y,z) = 7 z^6 - 21 z^5 s + 35 z^4 s^2 - 35 z^3 s^3 + 21 z^2 s^4 - 7 z s^5 + s^6 where s = y+z, v_{pi7}(s) = e >= 1.
# v_{pi7}(7 z^6) = 2.
# For j=2..6: v(binom(7,j) s^{j-1}) = 2 + (j-1)e >= 3.
# For j=7: v(s^6) = 6e >= 6.
# SO v_{pi7}(P_7(y,z)) = 2 UNIQUELY!
# Hence v_{pi7}(y+z) = 7 v_{pi7}(x) - 2 >= 5!!
# Wait: |pi7^5| = 7^(5/2) = 129.64 < 410 = 2*205!! So pi7 | x CAN happen with |a|^7 <= 410/129.64 = 3.16 => |a| = 1 (a = +/- 1)!
pi7 = (-1, 2)
pi7_5 = pow7(pi7, 5)
check7_abel(7, 205, [
    ((1,0), (1,0), (1,0), True),
    (pi7_5, (1,0), (1,0), True),
])

# p = 5: M = 3550 (Cover X gives 3500), 5 is INERT in Q(sqrt(-7)) since (-7/5) = (3/5) = -1!
# So either 5 nmid xyz (factor 1) or 5 | x (factor 5^4 = 625).
# Also remember: for 5 nmid xyz, w | x => w | a (a0 even) and w nmid b, c (b0, c0 odd)!
# Let's check disk size for 2M = 7100, R5 = 7100^(1/5) = 5.89!
R5 = 7100.0 ** 0.2
d5 = disk7(R5, pos=False)
d5_even_pos = [z for z in disk7(R5, pos=True) if (z[0] & 1) == 0]
d5_odd = [z for z in d5 if (z[0] & 1) == 1]
print(f"Q(sqrt(-7)) p=5: R5={R5:.3f}, total={len(d5)}, even_pos={len(d5_even_pos)}, odd={len(d5_odd)}")
# Run exact check for p=5 in Q(sqrt(-7))!
t0 = time.time()
sols5 = []
cnt5 = 0
# Case 1: 5 nmid xyz, WLOG w | x (so a0 even, b0 odd, c0 odd)
As = [pow7(a, 5) for a in d5_even_pos]
BCs = [pow7(b, 5) for b in d5_odd]
for Sx in As:
    for i, Sy in enumerate(BCs):
        for j in range(i, len(BCs)):
            Sz = BCs[j]
            cnt5 += 1
            tx0, tx1 = Sy[0]+Sz[0]-Sx[0], Sy[1]+Sz[1]-Sx[1]
            if (tx0 & 1) or (tx1 & 1): continue
            x = (tx0//2, tx1//2)
            y = ((Sz[0]+Sx[0]-Sy[0])//2, (Sz[1]+Sx[1]-Sy[1])//2)
            z = ((Sx[0]+Sy[0]-Sz[0])//2, (Sx[1]+Sy[1]-Sz[1])//2)
            if x == (0,0) or y == (0,0) or z == (0,0): continue
            if add7(add7(pow7(x, 5), pow7(y, 5)), pow7(z, 5)) == (0,0):
                sols5.append((x, y, z))
# Case 2: 5 | x (so y+z = 625*a^5, |a| <= (7100/625)^0.2 = 1.625)
R5_d5 = (7100.0 / 625.0) ** 0.2
As2 = [(625*pow7(a,5)[0], 625*pow7(a,5)[1]) for a in disk7(R5_d5, pos=True)]
BCs_all = [pow7(b, 5) for b in d5]
for Sx in As2:
    for i, Sy in enumerate(BCs_all):
        for j in range(i, len(BCs_all)):
            Sz = BCs_all[j]
            cnt5 += 1
            tx0, tx1 = Sy[0]+Sz[0]-Sx[0], Sy[1]+Sz[1]-Sx[1]
            if (tx0 & 1) or (tx1 & 1): continue
            x = (tx0//2, tx1//2)
            y = ((Sz[0]+Sx[0]-Sy[0])//2, (Sz[1]+Sx[1]-Sy[1])//2)
            z = ((Sx[0]+Sy[0]-Sz[0])//2, (Sx[1]+Sy[1]-Sz[1])//2)
            if x == (0,0) or y == (0,0) or z == (0,0): continue
            if add7(add7(pow7(x, 5), pow7(y, 5)), pow7(z, 5)) == (0,0):
                sols5.append((x, y, z))
print(f"Q(sqrt(-7)) p=5 (M=3550): checked {cnt5:,} triples in {time.time()-t0:.3f}s -> {len(sols5)} sols: {sols5}")
