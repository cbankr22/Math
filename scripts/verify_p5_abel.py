import math, time

print("=== Verifier 1: Abel's Relations for x^5 + y^5 + z^5 = 0 in Z[i] (|x|,|y|,|z| <= 950) ===")
t0 = time.time()

# Bound M = 950 (Cover X gives M < 911.80)
# Hence |y+z|, |z+x|, |x+y| <= 2*M = 1900.
M = 950
TWO_M = 2 * M

def gauss_disk(R):
    """All nonzero Gaussian integers a+bi with a^2 + b^2 <= R^2."""
    res = []
    lim = int(math.floor(R))
    R2 = R * R
    for a in range(-lim, lim + 1):
        for b in range(-lim, lim + 1):
            if a == 0 and b == 0:
                continue
            if a*a + b*b <= R2 + 1e-9:
                res.append((a, b))
    return res

def gmul(p, q):
    return (p[0]*q[0] - p[1]*q[1], p[0]*q[1] + p[1]*q[0])

def gpow(p, e):
    res = (1, 0)
    for _ in range(e):
        res = gmul(res, p)
    return res

def gadd(p, q):
    return (p[0]+q[0], p[1]+q[1])

def gsub(p, q):
    return (p[0]-q[0], p[1]-q[1])

def gnorm(p):
    return p[0]*p[0] + p[1]*p[1]

# Case 1: 5 | x (so both (2+i) and (2-i) divide x)
# y+z = 5^4 * a^5 = 625 * a^5, z+x = b^5, x+y = c^5
# Up to scaling (x,y,z) by unit u (which scales a^5 by u), fix a in first quadrant (a0 > 0, a1 >= 0)
R_a1 = (TWO_M / 625.0) ** (1.0 / 5.0)
R_bc = (TWO_M) ** (1.0 / 5.0)
A1 = [z for z in gauss_disk(R_a1) if z[0] > 0 and z[1] >= 0]
BC = gauss_disk(R_bc)
print(f"Case 1 (5 | x): R_a={R_a1:.4f} ({len(A1)} a's up to units), R_bc={R_bc:.4f} ({len(BC)} b,c's)")

A1_vals = [(625*gpow(a, 5)[0], 625*gpow(a, 5)[1]) for a in A1]
BC_vals = [gpow(b, 5) for b in BC]

checked1 = 0
sols1 = []
for Sx in A1_vals:
    for i, Sy in enumerate(BC_vals):
        # By symmetry between y and z, require j >= i
        for j in range(i, len(BC_vals)):
            Sz = BC_vals[j]
            checked1 += 1
            # 2x = Sy + Sz - Sx, 2y = Sz + Sx - Sy, 2z = Sx + Sy - Sz
            tx0 = Sy[0] + Sz[0] - Sx[0]
            tx1 = Sy[1] + Sz[1] - Sx[1]
            if (tx0 & 1) or (tx1 & 1):
                continue
            ty0 = Sz[0] + Sx[0] - Sy[0]
            ty1 = Sz[1] + Sx[1] - Sy[1]
            tz0 = Sx[0] + Sy[0] - Sz[0]
            tz1 = Sx[1] + Sy[1] - Sz[1]
            x = (tx0 // 2, tx1 // 2)
            y = (ty0 // 2, ty1 // 2)
            z = (tz0 // 2, tz1 // 2)
            if x == (0, 0) or y == (0, 0) or z == (0, 0):
                continue
            s = gadd(gadd(gpow(x, 5), gpow(y, 5)), gpow(z, 5))
            if s == (0, 0):
                sols1.append((x, y, z))

print(f"Case 1 checked {checked1} triples -> {len(sols1)} solutions: {sols1}")

# Case 2: (2+i) | x and (2-i) | y (and neither divides z)
# y+z = (2+i)^4 * a^5, z+x = (2-i)^4 * b^5, x+y = c^5
# Note |(2+i)^4| = 25. Up to units, fix a in first quadrant (a0 > 0, a1 >= 0).
p1_4 = gpow((2, 1), 4)   # (-7, 24)
p2_4 = gpow((2, -1), 4)  # (-7, -24)
R_ab2 = (TWO_M / 25.0) ** (1.0 / 5.0)
A2 = [z for z in gauss_disk(R_ab2) if z[0] > 0 and z[1] >= 0]
B2 = gauss_disk(R_ab2)
print(f"Case 2 ((2+i)|x, (2-i)|y): R_ab={R_ab2:.4f} ({len(A2)} a's up to units, {len(B2)} b's, {len(BC)} c's)")

A2_vals = [gmul(p1_4, gpow(a, 5)) for a in A2]
B2_vals = [gmul(p2_4, gpow(b, 5)) for b in B2]

checked2 = 0
sols2 = []
for Sx in A2_vals:
    for Sy in B2_vals:
        for Sz in BC_vals:
            checked2 += 1
            tx0 = Sy[0] + Sz[0] - Sx[0]
            tx1 = Sy[1] + Sz[1] - Sx[1]
            if (tx0 & 1) or (tx1 & 1):
                continue
            ty0 = Sz[0] + Sx[0] - Sy[0]
            ty1 = Sz[1] + Sx[1] - Sy[1]
            tz0 = Sx[0] + Sy[0] - Sz[0]
            tz1 = Sx[1] + Sy[1] - Sz[1]
            x = (tx0 // 2, tx1 // 2)
            y = (ty0 // 2, ty1 // 2)
            z = (tz0 // 2, tz1 // 2)
            if x == (0, 0) or y == (0, 0) or z == (0, 0):
                continue
            s = gadd(gadd(gpow(x, 5), gpow(y, 5)), gpow(z, 5))
            if s == (0, 0):
                sols2.append((x, y, z))

print(f"Case 2 checked {checked2} triples -> {len(sols2)} solutions: {sols2}")
print(f"TOTAL TIME for p=5 Abel verification: {time.time() - t0:.4f} s")

# Also verify p=7 via Abel's relations (M = 60, 2M = 120)
print("\n=== Verifier 1b: Abel's Relations for x^7 + y^7 + z^7 = 0 in Z[i] (|x|,|y|,|z| <= 60) ===")
# Note 7^6 = 117649 > 120, so 7 divides none of x,y,z!
# Hence y+z = a^7, z+x = b^7, x+y = c^7 with |a|,|b|,|c| <= 120^(1/7) = 1.9817.
R7 = (120.0) ** (1.0 / 7.0)
A7 = [z for z in gauss_disk(R7) if z[0] > 0 and z[1] >= 0]
BC7 = gauss_disk(R7)
print(f"p=7: R7={R7:.4f}, {len(A7)} a's up to units, {len(BC7)} b,c's")
sols7 = []
c7 = 0
for a in A7:
    Sx = gpow(a, 7)
    for b in BC7:
        Sy = gpow(b, 7)
        for c in BC7:
            Sz = gpow(c, 7)
            c7 += 1
            tx0 = Sy[0] + Sz[0] - Sx[0]
            tx1 = Sy[1] + Sz[1] - Sx[1]
            if (tx0 & 1) or (tx1 & 1): continue
            x = (tx0 // 2, tx1 // 2)
            y = ((Sz[0] + Sx[0] - Sy[0]) // 2, (Sz[1] + Sx[1] - Sy[1]) // 2)
            z = ((Sx[0] + Sy[0] - Sz[0]) // 2, (Sx[1] + Sy[1] - Sz[1]) // 2)
            if x == (0, 0) or y == (0, 0) or z == (0, 0): continue
            if gadd(gadd(gpow(x, 7), gpow(y, 7)), gpow(z, 7)) == (0, 0):
                sols7.append((x, y, z))
print(f"p=7 checked {c7} triples -> {len(sols7)} solutions: {sols7}")
