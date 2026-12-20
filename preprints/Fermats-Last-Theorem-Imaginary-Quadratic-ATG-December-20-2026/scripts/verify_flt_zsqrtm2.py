import math, time

# Ring Z[sqrt(-2)]: represent a + b*sqrt(-2) as (a, b), norm = a^2 + 2*b^2.
def m2(p, q):
    return (p[0]*q[0] - 2*p[1]*q[1], p[0]*q[1] + p[1]*q[0])

def pow2(p, e):
    res = (1, 0)
    base = p
    while e > 0:
        if e & 1:
            res = m2(res, base)
        base = m2(base, base)
        e >>= 1
    return res

def add2(p, q):
    return (p[0]+q[0], p[1]+q[1])

def disk_z2(R, positive_only=False):
    """All nonzero a + b*sqrt(-2) with a^2 + 2*b^2 <= R^2."""
    res = []
    R2 = R * R
    lim_a = int(math.floor(R))
    lim_b = int(math.floor(R / math.sqrt(2.0)))
    for a in range(-lim_a, lim_a + 1):
        for b in range(-lim_b, lim_b + 1):
            if a == 0 and b == 0:
                continue
            if a*a + 2*b*b <= R2 + 1e-9:
                if positive_only:
                    if a > 0 or (a == 0 and b > 0):
                        res.append((a, b))
                else:
                    res.append((a, b))
    return res

print("=== Verify sharp counterexamples in Z[sqrt(-2)] and Z[i] ===")
# Z[sqrt(-2)] cube: (1+w)^3 + (-1+w)^3 = (-w)^3
c1 = pow2((1, 1), 3)
c2 = pow2((-1, 1), 3)
c3 = pow2((0, -1), 3)
assert add2(c1, c2) == c3, f"Cube mismatch: {c1} + {c2} != {c3}"
print(f"Verified Z[sqrt(-2)] cube: (1+sqrt(-2))^3 + (-1+sqrt(-2))^3 = (-sqrt(-2))^3 = {c3}")

# Z[sqrt(-2)] (4,4,7): (1+w)^4 + (-w)^7 = (1-w)^4
b1 = pow2((1, 1), 4)
b2 = pow2((0, -1), 7)
b3 = pow2((1, -1), 4)
assert add2(b1, b2) == b3, f"(4,4,7) mismatch: {b1} + {b2} != {b3}"
print(f"Verified Z[sqrt(-2)] (4,4,7): (1+sqrt(-2))^4 + (-sqrt(-2))^7 = (1-sqrt(-2))^4 = {b3}")

# === Verifier for p = 7 in Z[sqrt(-2)] ===
# Cover X bound: |x|, |y|, |z| < 124.47 -> use M = 130, 2M = 260.
# 7 is inert in Z[sqrt(-2)], and 7^6 = 117649 > 260, so 7 divides none of x, y, z!
# Hence y+z = a^7, z+x = b^7, x+y = c^7 with |a|,|b|,|c| <= 260^(1/7) = 2.2134.
# Also exactly one of x,y,z is divisible by w = sqrt(-2) (since Z[w]/(w) = F_2).
# WLOG w | x => w | (y+z) = a^7 => w | a (i.e. a[0] even), and w nmid b, c (b[0], c[0] odd).
print("\n=== Abel Verifier for x^7 + y^7 + z^7 = 0 in Z[sqrt(-2)] (|x|,|y|,|z| <= 130) ===")
t0 = time.time()
R7 = (260.0) ** (1.0 / 7.0)
A7 = [z for z in disk_z2(R7, positive_only=True) if (z[0] & 1) == 0]
BC7 = [z for z in disk_z2(R7, positive_only=False) if (z[0] & 1) == 1]
print(f"R7={R7:.4f}, {len(A7)} even a's (up to sign), {len(BC7)} odd b,c's")
sols7 = []
c7 = 0
for a in A7:
    Sx = pow2(a, 7)
    for i, b in enumerate(BC7):
        Sy = pow2(b, 7)
        for j in range(i, len(BC7)):
            Sz = pow2(BC7[j], 7)
            c7 += 1
            tx0, tx1 = Sy[0]+Sz[0]-Sx[0], Sy[1]+Sz[1]-Sx[1]
            if (tx0 & 1) or (tx1 & 1): continue
            x = (tx0//2, tx1//2)
            y = ((Sz[0]+Sx[0]-Sy[0])//2, (Sz[1]+Sx[1]-Sy[1])//2)
            z = ((Sx[0]+Sy[0]-Sz[0])//2, (Sx[1]+Sy[1]-Sz[1])//2)
            if x == (0,0) or y == (0,0) or z == (0,0): continue
            if add2(add2(pow2(x, 7), pow2(y, 7)), pow2(z, 7)) == (0,0):
                sols7.append((x, y, z))
print(f"p=7 checked {c7} triples in {time.time()-t0:.4f}s -> {len(sols7)} solutions: {sols7}")

# === Verifier for p = 5 in Z[sqrt(-2)] ===
# Cover X bound: |x|, |y|, |z| < 3255.88 -> use M = 3300, 2M = 6600.
# 5 is inert in Z[sqrt(-2)]!
# Two cases for 5-divisibility (at most one of x,y,z is divisible by 5):
#   Case A: 5 nmid x, y, z. WLOG w | x => w | a, w nmid b, c.
#     y+z = a^5, z+x = b^5, x+y = c^5 with |a|,|b|,|c| <= 6600^(1/5) = 5.8058.
#   Case B: 5 | one term (say t1) and w | one term (either same term t1 or another term t2):
#     Subcase B1: 5 | x and w | x (so 5w | x): y+z = 625*a^5 (w|a), z+x = b^5 (w nmid b), x+y = c^5 (w nmid c).
#     Subcase B2: 5 | x and w | y: y+z = 625*a^5 (w nmid a), z+x = b^5 (w | b), x+y = c^5 (w nmid c).
print("\n=== Abel Verifier for x^5 + y^5 + z^5 = 0 in Z[sqrt(-2)] (|x|,|y|,|z| <= 3300) ===")
t0 = time.time()
TWO_M = 6600.0
R5 = TWO_M ** (1.0 / 5.0)
R5_div5 = (TWO_M / 625.0) ** (1.0 / 5.0)

even_pos = [z for z in disk_z2(R5, positive_only=True) if (z[0] & 1) == 0]
even_all = [z for z in disk_z2(R5, positive_only=False) if (z[0] & 1) == 0]
odd_all  = [z for z in disk_z2(R5, positive_only=False) if (z[0] & 1) == 1]

even_div5_pos = [z for z in disk_z2(R5_div5, positive_only=True) if (z[0] & 1) == 0]
odd_div5_pos  = [z for z in disk_z2(R5_div5, positive_only=True) if (z[0] & 1) == 1]

print(f"R5={R5:.4f} (even_pos={len(even_pos)}, even_all={len(even_all)}, odd_all={len(odd_all)}), R5_div5={R5_div5:.4f} (even_pos={len(even_div5_pos)}, odd_pos={len(odd_div5_pos)})")

def check_triples(Sx_list, Sy_list, Sz_list, sym_yz=False):
    sols = []
    cnt = 0
    for Sx in Sx_list:
        for i, Sy in enumerate(Sy_list):
            start_j = i if sym_yz else 0
            for j in range(start_j, len(Sz_list)):
                Sz = Sz_list[j]
                cnt += 1
                tx0, tx1 = Sy[0]+Sz[0]-Sx[0], Sy[1]+Sz[1]-Sx[1]
                if (tx0 & 1) or (tx1 & 1): continue
                ty0, ty1 = Sz[0]+Sx[0]-Sy[0], Sz[1]+Sx[1]-Sy[1]
                tz0, tz1 = Sx[0]+Sy[0]-Sz[0], Sx[1]+Sy[1]-Sz[1]
                x = (tx0//2, tx1//2)
                y = (ty0//2, ty1//2)
                z = (tz0//2, tz1//2)
                if x == (0,0) or y == (0,0) or z == (0,0): continue
                if add2(add2(pow2(x, 5), pow2(y, 5)), pow2(z, 5)) == (0,0):
                    sols.append((x, y, z))
    return cnt, sols

odd_5 = [pow2(z, 5) for z in odd_all]
even_pos_5 = [pow2(z, 5) for z in even_pos]
even_all_5 = [pow2(z, 5) for z in even_all]
even_div5_5 = [(625*pow2(z,5)[0], 625*pow2(z,5)[1]) for z in even_div5_pos]
odd_div5_5  = [(625*pow2(z,5)[0], 625*pow2(z,5)[1]) for z in odd_div5_pos]

cA, sA = check_triples(even_pos_5, odd_5, odd_5, sym_yz=True)
cB1, sB1 = check_triples(even_div5_5, odd_5, odd_5, sym_yz=True)
cB2, sB2 = check_triples(odd_div5_5, even_all_5, odd_5, sym_yz=False)
print(f"Case A  (5 nmid xyz):    {cA:,} triples -> {len(sA)} sols: {sA}")
print(f"Case B1 (5w | x):        {cB1:,} triples -> {len(sB1)} sols: {sB1}")
print(f"Case B2 (5 | x, w | y):  {cB2:,} triples -> {len(sB2)} sols: {sB2}")
print(f"TOTAL TIME for p=5 in Z[sqrt(-2)]: {time.time()-t0:.4f}s")
