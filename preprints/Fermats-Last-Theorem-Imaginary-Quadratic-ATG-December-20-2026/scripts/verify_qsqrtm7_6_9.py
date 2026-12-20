import math, os, sys, time
from collections import defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from optimize_bounds import gain_2, S0, S1, log2, log3, RX, Phi_X

def m7(p, q):
    return (p[0]*q[0] - 2*p[1]*q[1], p[0]*q[1] + p[1]*q[0] + p[1]*q[1])

def pow7(p, e):
    res = (1, 0)
    base = p
    while e > 0:
        if e & 1: res = m7(res, base)
        base = m7(base, base)
        e >>= 1
    return res

def norm7(p):
    return p[0]*p[0] + p[0]*p[1] + 2*p[1]*p[1]

def disk7(R, pos=False):
    res = []
    R2 = R * R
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

# Compute exact Cover X bounds for k=6 and k=9 in Q(sqrt(-7))
for k in [6, 9]:
    g0 = gain_2(4.0, k, k-1, S0)
    g1 = gain_2(4.0, k, k-1, S1)
    Gk = (g0 + g1) / (4.0 * k)
    H = (RX + Phi_X(4.0) + (0.25 + 5/36)*log3 + (1/6)*log2 + 0.25*math.log(7)) / (Gk - 1/12)
    M = math.exp(H)
    print(f"Q(sqrt(-7)) k={k}: H < {H:.4f}, M < {M:.4e}, |x| < {M**(1/k):.2f}")

# === 1. Check x^9 + y^9 + z^9 = 0 in O_{Q(sqrt(-7))} up to |x|,|y|,|z| <= 60 ===
# Remember: w = (0,1) splits 2 = w * wbar. Exactly one of x,y,z is div by w (WLOG w | x).
# Then w^9 | (y^9 + z^9) = (y+z)(y^2-yz+z^2)(y^6-y^3z^3+z^6).
# Mod w (O_K/(w) = F_2): y == z == 1, so y^2-yz+z^2 == 1 and y^6-y^3z^3+z^6 == 1 (both odd at w!).
# Wait: EVEN EASIER! Just check directly via mod w^9 (norm 512, O_K/(w^9) = Z/512Z)!
# Find root r_w of r^2 - r + 2 == 0 (mod 512) with r even:
r_w = next(r for r in range(0, 512, 2) if (r*r - r + 2) % 512 == 0)
t0 = time.time()
even_w9 = {}
odd_w9_buckets = defaultdict(list)
for elem in disk7(60.0, pos=True):
    p9 = pow7(elem, 9)
    if (elem[0] & 1) == 0:
        even_w9[p9] = elem
        even_w9[(-p9[0], -p9[1])] = (-elem[0], -elem[1])
    else:
        for sgn in (1, -1):
            v = (sgn*p9[0], sgn*p9[1])
            res = (v[0] + v[1]*r_w) % 512
            odd_w9_buckets[res].append((v, (sgn*elem[0], sgn*elem[1])))

# In y^9 + z^9 = -x^9, y^9 == -z^9 (mod w^9), so bucket(y^9) + bucket(z^9) == 0 (mod 512)!
sols9 = []
pairs9 = 0
for res, lst1 in odd_w9_buckets.items():
    neg_res = (-res) % 512
    if neg_res < res or neg_res not in odd_w9_buckets: continue
    lst2 = odd_w9_buckets[neg_res]
    for v1, b1 in lst1:
        for v2, b2 in lst2:
            pairs9 += 1
            s = (v1[0]+v2[0], v1[1]+v2[1])
            if s in even_w9:
                sols9.append((even_w9[s], b1, b2))
print(f"Q(sqrt(-7)) n=9 (|x|<=60): {pairs9:,} bucketed pairs in {time.time()-t0:.2f}s -> {len(sols9)} sols: {sols9}")

# === 2. Check x^6 + y^6 = z^6 in O_{Q(sqrt(-7))} up to |x|,|y|,|z| <= 600 ===
# Remember: mod w^3 (O_K/(w^3) = Z/8Z), every odd 6th power == 1 (mod 8)!
# So w nmid z! Exactly one of x, y is div by w (WLOG w | x, w nmid y, z).
# Write x^6 = z^6 - y^6 = (z^3 - y^3)(z^3 + y^3)!
# What is gcd(z^3 - y^3, z^3 + y^3)?
# Any prime p dividing both divides 2*z^3 and 2*y^3, hence divides 2 = w * wbar!
# Look at BOTH primes w and wbar:
#   - At w: w | x => w^6 | (z^3-y^3)(z^3+y^3). Since w nmid y, z, both z^3 +/- y^3 are div by w (as 1 +/- 1 = 0 in F_2).
#     Their sum is 2*z^3 which has v_w = 1!
#     Therefore ONE of (z^3 - y^3, z^3 + y^3) has v_w = 1 and the OTHER has v_w = 6*v_w(x) - 1 >= 5!
#   - At wbar: either wbar | x (same: one has v_wbar = 1, the other has v_wbar = 6*v_wbar(x) - 1 >= 5!),
#     OR wbar nmid x (then wbar divides NEITHER z^3 - y^3 nor z^3 + y^3!).
#   - At EVERY other prime q: q divides at most one of z^3 - y^3 and z^3 + y^3, so v_q is a multiple of 6!
# Since O_{Q(sqrt(-7))} is a UFD with units {+1, -1}:
# Up to swapping y <-> -y (which swaps z^3 - y^3 and z^3 + y^3) and scaling (x,y,z) by -1:
#   z^3 + y^3 = f1 * a^6,   z^3 - y^3 = f2 * b^6
# where (f1, f2) is one of:
#   Case 1 (wbar nmid x):      f1 = +/- w^5,       f2 = +/- w           (since f1*f2 = x^6/(ab)^6 is a 6th power -> same sign!)
#   Case 2 (wbar | x, same):   f1 = +/- 2^5 = 32,  f2 = +/- 2
#   Case 3 (wbar | x, split):  f1 = +/- w^5*wbar,  f2 = +/- w*wbar^5    (note w*wbar = 2, so f1 = +/- 2*w^4, f2 = +/- 2*wbar^4)
# Wait: check sign! f1 * f2 * a^6 * b^6 = x^6 = (x^3)^2.
# Wait: in O_K, -1 is NOT a square! Wait: IS -1 a 6th power? NO! (-1)^6 = +1!
# So (f1 * f2) must be + (something)^6!!
# Check signs of the products:
#   - w^5 * w = w^6 (+1!) => signs of f1 and f2 MUST BE EQUAL!
#   - 32 * 2 = 2^6 (+1!) => signs of f1 and f2 MUST BE EQUAL!
#   - (w^5 * wbar) * (w * wbar^5) = w^6 * wbar^6 = 2^6 (+1!) => signs of f1 and f2 MUST BE EQUAL!
# By replacing z by -z (which negates BOTH z^3 + y^3 and z^3 - y^3!), we can fix BOTH signs to be PLUS (+)!!
# CHECK THAT! Replacing (x, y, z) by (x, -y, -z) negates BOTH z^3 + y^3 AND z^3 - y^3!!
# So we ONLY have the THREE POSITIVE factor pairs (f1, f2):
#   (w^5, w),  (32, 2),  (2*w^4, 2*wbar^4)!!
# And since |z^3 +/- y^3| <= 2 * 600^3 = 4.32e8:
#   |a| <= (4.32e8 / |f1|)^(1/6),  |b| <= (4.32e8 / |f2|)^(1/6)!
# And for each (a, b), check if (f1*a^6 + f2*b^6)/2 AND (f1*a^6 - f2*b^6)/2 are BOTH cubes in O_K (with |y|,|z| <= 600)!!

print("\n=== UFD Factorization Verifier for x^6 + y^6 = z^6 in Q(sqrt(-7)) (|x|,|y|,|z| <= 600) ===")
t0 = time.time()
MAX_CUBE_VAL = 2.0 * (600.0 ** 3)
# Precompute ALL cubes z^3 for |z| <= 600!
cubes_set = {}
for elem in disk7(600.0, pos=True):
    c = pow7(elem, 3)
    cubes_set[c] = elem
    cubes_set[(-c[0], -c[1])] = (-elem[0], -elem[1])
print(f"Precomputed {len(cubes_set):,} cubes up to |z| <= 600 in {time.time()-t0:.2f}s")

w = (0, 1)
wbar = (1, -1)
cases6 = [
    ("Case 1 (w^5, w)",       pow7(w, 5), w),
    ("Case 2 (32, 2)",        (32, 0),    (2, 0)),
    ("Case 3 (2w^4, 2wbar^4)", m7((2,0), pow7(w, 4)), m7((2,0), pow7(wbar, 4))),
]
sols6 = []
total6 = 0
for name, f1, f2 in cases6:
    nf1 = math.sqrt(norm7(f1))
    nf2 = math.sqrt(norm7(f2))
    Ra = (MAX_CUBE_VAL / nf1) ** (1.0 / 6.0)
    Rb = (MAX_CUBE_VAL / nf2) ** (1.0 / 6.0)
    # Note a^6 = (-a)^6, so pos=True for BOTH a and b!
    As = [m7(f1, pow7(a, 6)) for a in disk7(Ra, pos=True)]
    Bs = [m7(f2, pow7(b, 6)) for b in disk7(Rb, pos=True)]
    print(f"  {name}: Ra={Ra:.2f} ({len(As)} a's), Rb={Rb:.2f} ({len(Bs)} b's) -> {len(As)*len(Bs):,} pairs")
    for A in As:
        A0, A1 = A
        for B in Bs:
            total6 += 1
            s0 = A0 + B[0]
            if s0 & 1: continue
            s1 = A1 + B[1]
            if s1 & 1: continue
            z3 = (s0 // 2, s1 // 2)
            if z3 in cubes_set:
                y3 = ((A0 - B[0]) // 2, (A1 - B[1]) // 2)
                if y3 in cubes_set:
                    z = cubes_set[z3]
                    y = cubes_set[y3]
                    # check coprime / nonzero
                    if y != (0,0) and z != (0,0):
                        sols6.append((name, y, z))
print(f"Q(sqrt(-7)) n=6: checked {total6:,} pairs in {time.time()-t0:.2f}s -> {len(sols6)} sols: {sols6}")
