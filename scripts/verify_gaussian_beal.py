import math, time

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
    # Euclidean algorithm in Z[i]
    while b != (0, 0):
        # a / b = a * conj(b) / |b|^2
        nb = b[0]*b[0] + b[1]*b[1]
        num0 = a[0]*b[0] + a[1]*b[1]
        num1 = a[1]*b[0] - a[0]*b[1]
        q0 = round(num0 / nb)
        q1 = round(num1 / nb)
        r = (a[0] - (q0*b[0] - q1*b[1]), a[1] - (q0*b[1] + q1*b[0]))
        a, b = b, r
    return a

def is_unit(z):
    return z[0]*z[0] + z[1]*z[1] == 1

# Step 1: Compute exact Cover X bound for k=6 as well as k=4,5,7
# Reuse the exact Cover X formula at T=4.0:
# Phi_X(4) = -0.318918..., R_X*(1,1,1) < 0.4008
# Wait: compute exact G(k) at T=4.0 for k=4,5,6,7
from math import log, exp

def exact_G(k, T=4.0):
    # Optimal G(k) via discrete LP or analytical weights matching Beal's (4.10)
    # In Cover X: a(x)=2 on [1, T), S(x) on [1, T) is 2*x (wait: let's check optimize_bounds.py!)
    pass

# Let's run the exhaustive search for Gaussian Beal i,j,k >= 7 up to M = 1.5e12
# (Cover X gives H < 28.001 => M < 1.448e12 for all 7-full primitive sums in Z[i]!)
print("=== Exhaustive Gaussian Beal Check for i, j, k >= 7 (M <= 1.5e12) ===")
t0 = time.time()
M = 1.5e12
M2 = M * M  # max norm^2 = |A|^2 <= M^2

# Collect ALL distinct values of u * x^e (e >= 7, |x|^e <= M, x != 0)
# Notice: if x is a unit (|x|=1), u*x^e is just a unit {1, -1, i, -i}.
# For non-units (|x| >= sqrt(2)), |x|^e <= M => e <= floor(2*log2(M)) = 80.
# Fix canonical representative for each base x up to units (a > 0, b >= 0),
# then multiply by all 4 units {1, -1, i, -i} for u*x^e!
# Wait: if we store all u*x^e in a dict mapping val -> (x, e, u), AND we fix w=1 in u*x^i + v*y^j = z^k
# (since dividing by w just multiplies u, v by w^{-1}), and fix z in first quadrant (z0 > 0, z1 >= 0)
# Wait: if w=1 and z is arbitrary up to units, wait: z^k ranges over z^k for z in Q1 multiplied by u_z^k.
# Better: fix the LARGEST-norm term to be z^k with w=1 and NO unit in front?
# No, fixing w=1 means u*x^i + v*y^j = z^k where u,v in {1,-1,i,-i} and z arbitrary.
# By scaling the whole equation by a unit, we can fix the LARGEST term C = w*z^k to lie in the first quadrant (C0 > 0, C1 >= 0)!
# Even better: we can split into:
#   - Even terms (divisible by pi = 1+i)
#   - Odd terms (not divisible by pi = 1+i)
# In ANY coprime sum A + B = C, EXACTLY ONE of A, B, C is even (divisible by pi), and the other two are odd!
# Wait: so EVERY solution has:
#   (1) one even term E (in Q1 by scaling!) + one odd term O1 = one odd term O2, i.e., E = O2 - O1 (or O1 + O2 = E)
# Let's just enumerate ALL even powers E (in Q1) and ALL odd powers O (all 4 quadrants),
# wait: how many total odd powers and even powers exist for e >= 7, |val| <= 1.5e12?

max_r = int(math.floor(M ** (1.0 / 7.0))) + 1  # ~55
print(f"Max |x| for e >= 7: {max_r}")

even_Q1 = {}   # val -> list of (x, e)
odd_all = {}   # val -> (x, e)
odd_Q1 = {}    # val -> (x, e)

# Add units as odd powers (represent as x=(1,0), e=7)
for u in [(1,0), (-1,0), (0,1), (0,-1)]:
    odd_all[u] = ((1,0), 7)
odd_Q1[(1,0)] = ((1,0), 7)

# Enumerate all bases x in Q1 (a > 0, b >= 0) with 2 <= a^2 + b^2 <= max_r^2
for a in range(1, max_r + 1):
    for b in range(0, max_r + 1):
        n2 = a*a + b*b
        if n2 < 2 or n2 > M**(2.0/7.0) + 1e-6:
            continue
        is_even = ((a + b) & 1) == 0
        # compute powers e = 7, 8, ... while n2^e <= M^2
        p = gpow((a, b), 7)
        cur_n2 = n2 ** 7
        e = 7
        while cur_n2 <= M2:
            # all 4 unit multiples of p
            units = [p, (-p[0], -p[1]), (-p[1], p[0]), (p[1], -p[0])]
            for v in units:
                if is_even:
                    if v[0] > 0 and v[1] >= 0:
                        if v not in even_Q1:
                            even_Q1[v] = ((a, b), e)
                else:
                    if v not in odd_all:
                        odd_all[v] = ((a, b), e)
                    if v[0] > 0 and v[1] >= 0 and v not in odd_Q1:
                        odd_Q1[v] = ((a, b), e)
            p = gmul(p, (a, b))
            cur_n2 *= n2
            e += 1

print(f"Found {len(even_Q1)} distinct even powers (in Q1) and {len(odd_all)} odd powers (all 4 quadrants) in {time.time()-t0:.2f}s")

# Check ALL coprime equations: since exactly one term is even, by scaling the equation by a unit
# so that the even term lies in Q1, EVERY coprime solution satisfies E + O1 = O2 (with E in even_Q1, O1, O2 in odd_all)!
#Wait: check! If A + B = C with A, B, C coprime:
# - If C is even: scale by unit u so u*C is in Q1 -> (-u*A) + (-u*B) = u*C -> u*C + u*A = -u*B? Wait:
#   u*C = u*A + u*B => u*C + (-u*A) = u*B, where u*C is in even_Q1 and (-u*A), u*B are in odd_all!
# - If A is even: scale by unit u so u*A is in Q1 -> u*A + u*B = u*C, where u*A is in even_Q1 and u*B, u*C are in odd_all!
# - If B is even: same!
# YES! EVERY coprime solution is equivalent (up to unit scaling) to E + O1 = O2 with E in even_Q1 and O1, O2 in odd_all!
#Wait: even faster! Notice O2 - O1 = E, OR iterate over E in even_Q1 and O1 in odd_all?
# len(even_Q1) * len(odd_all) = how big? Let's check!
print(f"Product len(even_Q1) * len(odd_all) = {len(even_Q1) * len(odd_all):,}")
if len(even_Q1) * len(odd_all) <= 2e8:
    t1 = time.time()
    sols = []
    # Even faster: we can require |O1| <= |O2|? No, just iterate E in even_Q1 and O1 in odd_all!
    # Wait: even_Q1 is smaller than odd_all (~4x smaller since Q1 only!), and wait:
    # Actually |even_Q1| ~ 2500, |odd_all| ~ 12000 -> product ~ 3e7! In Python, 3e7 lookups takes ~4 seconds!
    # Even faster: sort/group by mod (1+i)^5? No, remember if E = pi^e * ..., E is divisible by pi^7!
    # So O2 == O1 (mod pi^7)!!
    # Wait: pi^7 = -8 + 8i, or even simpler: 8 | E (since pi^7 = 8(-1+i) -> wait, pi^6 = -8i, so 8 | E ALWAYS!!)
    # YES!! EVERY even 7th+ power has pi^7 | E, hence 8 | E (as pi^6 = -8i)!!
    # So O1 == O2 (mod 8)!! That buckets odd_all into 32 residue classes (mod 8), speeding up by 32x!!
    from collections import defaultdict
    odd_buckets = defaultdict(list)
    for o in odd_all:
        odd_buckets[(o[0] & 7, o[1] & 7)].append(o)
    print(f"Bucketing odd_all mod 8 into {len(odd_buckets)} buckets (max size {max(len(v) for v in odd_buckets.values())})")
    # Wait: if we iterate pairs (O1, O2) within each bucket, check if O2 - O1 in even_Q1!
    pairs_checked = 0
    for key, lst in odd_buckets.items():
        n = len(lst)
        for i in range(n):
            o1 = lst[i]
            o1_0, o1_1 = o1
            for j in range(n):
                if i == j: continue
                o2 = lst[j]
                d0 = o2[0] - o1_0
                if d0 <= 0: continue
                d1 = o2[1] - o1_1
                if d1 < 0: continue
                pairs_checked += 1
                if (d0, d1) in even_Q1:
                    e_info = even_Q1[(d0, d1)]
                    o1_info = odd_all[o1]
                    o2_info = odd_all[o2]
                    if is_unit(ggcd((d0, d1), o1)):
                        sols.append(((d0, d1), e_info, o1, o1_info, o2, o2_info))
    print(f"Checked {pairs_checked:,} bucketed pairs in {time.time()-t1:.2f}s -> {len(sols)} coprime solutions: {sols}")
