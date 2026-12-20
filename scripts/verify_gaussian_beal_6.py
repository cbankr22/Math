import math, os, sys, time
from collections import defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from optimize_bounds import exact_H_Zi, log2

print("=== Cover X bound for k=6 over Z[i] ===")
H6, d6 = exact_H_Zi(4.0, 6)
M6 = math.exp(H6)
print(f"k=6: H < {H6:.4f}, M < 2^{H6/log2:.2f} = {M6:.4e}, |x| < {M6**(1/6):.2f}")
print("Details:", d6)

def gmul(p, q):
    return (p[0]*q[0] - p[1]*q[1], p[0]*q[1] + p[1]*q[0])

def gpow(p, e):
    res = (1, 0)
    base = p
    while e > 0:
        if e & 1:
            res = gmul(res, base)
        base = gmul(base, base)
        e >>= 1
    return res

def ggcd(a, b):
    while b != (0, 0):
        nb = b[0]*b[0] + b[1]*b[1]
        num0 = a[0]*b[0] + a[1]*b[1]
        num1 = a[1]*b[0] - a[0]*b[1]
        q0 = round(num0 / nb)
        q1 = round(num1 / nb)
        a, b = b, (a[0] - (q0*b[0] - q1*b[1]), a[1] - (q0*b[1] + q1*b[0]))
    return a

def is_unit(z):
    return z[0]*z[0] + z[1]*z[1] == 1

# Run exhaustive Gaussian Beal check for i, j, k >= 6 up to M = 1.7e13 (strictly above M6!)
M = max(1.05 * M6, 1.7e13)
M2 = M * M
max_r = int(math.floor(M ** (1.0 / 6.0))) + 1
print(f"\n=== Exhaustive Gaussian Beal Check for i, j, k >= 6 (M <= {M:.3e}, |x| <= {max_r}) ===")
t0 = time.time()

even_Q1 = {}
odd_all = {}
for u in [(1,0), (-1,0), (0,1), (0,-1)]:
    odd_all[u] = ((1,0), 6)

for a in range(1, max_r + 1):
    a2 = a * a
    max_b = int(math.isqrt(max_r*max_r - a2))
    for b in range(0, max_b + 1):
        n2 = a2 + b*b
        if n2 < 2: continue
        if n2**6 > M2: continue
        is_even = ((a + b) & 1) == 0
        p = gpow((a, b), 6)
        cur_n2 = n2 ** 6
        e = 6
        while cur_n2 <= M2:
            units = (p, (-p[0], -p[1]), (-p[1], p[0]), (p[1], -p[0]))
            if is_even:
                for v in units:
                    if v[0] > 0 and v[1] >= 0:
                        if v not in even_Q1:
                            even_Q1[v] = ((a, b), e)
            else:
                for v in units:
                    if v not in odd_all:
                        odd_all[v] = ((a, b), e)
            p = gmul(p, (a, b))
            cur_n2 *= n2
            e += 1

print(f"Generated {len(even_Q1):,} even Q1 powers, {len(odd_all):,} odd powers in {time.time()-t0:.2f}s")

# Note: every even 6th+ power E has pi^6 | E, and pi^6 = -8i, so 8 | E!
# Hence in O2 - O1 = E, we MUST have O2 == O1 (mod 8)!!
# Wait: for O1 = (x1, y1) and O2 = (x2, y2), O2 - O1 = E in even_Q1 has E0 > 0, E1 >= 0 AND 8 | E0, 8 | E1!
# Also notice: E = pi^6 * k = 8 * k', and if we bucket odd_all by (x & 7, y & 7), wait:
# There are 32 buckets (since x+y is odd), max size ~ 1500!
t1 = time.time()
odd_buckets = defaultdict(list)
for o in odd_all:
    odd_buckets[(o[0] & 7, o[1] & 7)].append(o)

print(f"Buckets: {len(odd_buckets)}, max bucket size: {max(len(v) for v in odd_buckets.values())}")
sols = []
pairs = 0
even_set = set(even_Q1.keys())
for key, lst in odd_buckets.items():
    # Sort by real part so o2[0] > o1[0] cuts loops in half!
    lst.sort()
    n = len(lst)
    for i in range(n):
        o1_0, o1_1 = lst[i]
        for j in range(i + 1, n):
            o2_0, o2_1 = lst[j]
            d0 = o2_0 - o1_0
            if d0 <= 0:
                continue
            d1 = o2_1 - o1_1
            if d1 >= 0:
                pairs += 1
                if (d0, d1) in even_set:
                    if is_unit(ggcd((d0, d1), (o1_0, o1_1))):
                        sols.append(((d0, d1), even_Q1[(d0, d1)], (o1_0, o1_1), odd_all[(o1_0, o1_1)], (o2_0, o2_1), odd_all[(o2_0, o2_1)]))
            # Wait: what if o2_0 == o1_0? Handled by d0 <= 0 skip!
            # What if d1 < 0? Then (o1 - o2) has d0 < 0, NOT in Q1!
            # Wait: COULD o2 - o1 have d0 > 0 and d1 < 0? That's in Q4, NOT Q1!
            # Since we scaled E to Q1, multiplying the whole equation by i maps Q4 -> Q1, which ALSO maps (o1, o2) -> (i*o1, i*o2) in odd_all!
            # So EVERY coprime solution up to unit scaling DOES have E in Q1 (d0 > 0, d1 >= 0)!
            # Check edge case: d0 == 0, d1 > 0 -> that's on positive imaginary axis, NOT in Q1 (a > 0, b >= 0)!
            # Multiplying by -i maps (0, d1) -> (d1, 0), which IS in Q1 (a > 0, b == 0)!
            # So d0 > 0 and d1 >= 0 covers ALL 4 quadrants modulo units!

print(f"Checked {pairs:,} pairs in {time.time()-t1:.2f}s -> {len(sols)} coprime solutions: {sols}")
