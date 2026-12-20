"""
Independent exhaustive verification of FLT for n = 6 and n = 9 over Z[sqrt(-2)]
below the certified Cover X height cutoffs:
  - n = 6: H < 35.001 => |x|, |y|, |z| < 341.53 (check |x|, |y|, |z| <= 345)
  - n = 9: H < 29.754 => |x|, |y|, |z| < 27.28  (check |x|, |y|, |z| <= 30)
"""
import math, time

def mul2(p, q):
    return (p[0]*q[0] - 2*p[1]*q[1], p[0]*q[1] + p[1]*q[0])

def pow2(p, e):
    r = (1, 0)
    for _ in range(e):
        r = mul2(r, p)
    return r

def norm2(p):
    return p[0]*p[0] + 2*p[1]*p[1]

def disk(R):
    R2 = int(R * R) + 1
    la = int(R) + 1
    out = []
    for a in range(-la, la + 1):
        rem = R2 - a*a
        if rem < 0: continue
        lb = int(math.isqrt(rem // 2))
        for b in range(-lb, lb + 1):
            if a == 0 and b == 0: continue
            if a*a + 2*b*b <= R*R + 1e-9:
                out.append((a, b))
    return out

def check_n9():
    t0 = time.time()
    R = 30.0
    elems = disk(R)
    # Direct brute-force on ALL elements with |x| <= 30 (|x|^2 <= 900) — NO Abel assumptions needed!
    # In x^9 + y^9 = z^9, split into even (2 | a) and odd (2 ∤ a).
    even_p9 = set()
    odd_p9 = []
    for p in elems:
        v = pow2(p, 9)
        if p[0] % 2 == 0:
            even_p9.add(v)
        else:
            odd_p9.append(v)
    odd_set = set(odd_p9)
    # Bucket odd_p9 by mod 16 (since w^9 | x^9 => 16*w | x^9 => 16 | x^9 => y^9 + z^9 == 0 mod 16!)
    from collections import defaultdict
    buckets = defaultdict(list)
    for v in odd_p9:
        buckets[(v[0] & 15, v[1] & 15)].append(v)
    sols = 0
    for (r0, r1), lst1 in buckets.items():
        # Case 1: odd + odd = even (z^9 = x^9 + y^9 with even z, or x^9 = z^9 - y^9 with even x)
        neg = ((-r0) & 15, (-r1) & 15)
        if neg in buckets and neg >= (r0, r1):
            lst2 = buckets[neg]
            for v1 in lst1:
                for v2 in lst2:
                    if (v1[0] + v2[0], v1[1] + v2[1]) in even_p9:
                        sols += 1
                    if (v1[0] - v2[0], v1[1] - v2[1]) in even_p9:
                        sols += 1
        # Wait: for v1 - v2 == 0 (mod 16), need SAME bucket!
        for v1 in lst1:
            for v2 in lst1:
                if v1 != v2 and (v1[0] - v2[0], v1[1] - v2[1]) in even_p9:
                    sols += 1
    print(f"[Z[sqrt(-2)] n=9 DIRECT |x|<=30 ({len(elems)} elems)]: {sols} sols in {time.time()-t0:.3f}s")
    assert sols == 0

def check_n6():
    t0 = time.time()
    # Coprime x^6 + y^6 = z^6 in UFD Z[sqrt(-2)] (units +-1), max(|x|,|y|,|z|) <= 345!
    # Factor x^6 = (z^3 - y^3)(z^3 + y^3)!
    # Note: gcd(z^3 - y^3, z^3 + y^3) divides 2 = -w^2, so gcd in {1, w, 2}:
    #   Case 1 (w ∤ x): z^3 - y^3 = +-a^6, z^3 + y^3 = +-b^6  => 2*z^3 = +-a^6 +- b^6, 2*y^3 = +-b^6 -+ a^6
    #   Case 2 (w | x, gcd = w): z^3 - y^3 = +-w*a^6, z^3 + y^3 = +-w^5*b^6 (or swap) => 2*z^3 = +-w*a^6 +- 4*w*b^6
    #   Case 3 (w | x, gcd = 2): z^3 - y^3 = +-2*a^6, z^3 + y^3 = +-4*b^6 (or swap) => z^3 = +-a^6 +- 2*b^6, y^3 = +-2*b^6 -+ a^6
    # Wait: in ALL cases, 2*z^3 = U + V and 2*y^3 = V - U where U = z^3 - y^3, V = z^3 + y^3!
    # Wait: could z^3 + y^3 and z^3 - y^3 have signs? Units of Z[sqrt(-2)] are JUST {+1, -1},
    # and replacing (z, y) by (+-z, +-y) absorbs signs, we test ALL +- combinations!
    M = 345.0
    LIM = 2.0 * (M ** 3)  # upper bound on |z^3 +- y^3| <= 2 * 345^3 = 8.212e7
    # Build lookup set of ALL cubes c^3 (and 2*c^3) for |c| <= 345!
    cubes = set()
    two_cubes = set()
    for p in disk(M):
        c3 = pow2(p, 3)
        cubes.add(c3)
        two_cubes.add((2*c3[0], 2*c3[1]))
    print(f"  Built cube lookup table: {len(cubes)} nonzero cubes in {time.time()-t0:.2f}s")

    # Dedup 6th powers (since (-p)^6 = p^6!)
    def sixths(R):
        s = set()
        for p in disk(R):
            s.add(pow2(p, 6))
        return list(s)

    sols = 0
    # Case 1: U = +-a^6, V = +-b^6, |a|, |b| <= LIM^(1/6)
    A1 = sixths(LIM ** (1.0/6.0) + 0.5)
    # By symmetry WLOG U = +a^6 (negating z, y negates both U, V) and V = +-b^6
    for u in A1:
        u0, u1 = u
        for v in A1:
            v0, v1 = v
            if (u0 + v0, u1 + v1) in two_cubes and (v0 - u0, v1 - u1) in two_cubes:
                sols += 1
            if (u0 - v0, u1 - v1) in two_cubes and (-v0 - u0, -v1 - u1) in two_cubes:
                sols += 1
    print(f"  Case 1 (gcd=1, {len(A1)}^2 = {len(A1)**2:,} pairs): sols={sols}")

    # Case 2: U = w * a^6, V = +-w^5 * b^6 = +-4*w * b^6 (since w^4 = 4!)
    # Note: |U| <= LIM => |a|^6 <= LIM / sqrt(2); |V| <= LIM => |b|^6 <= LIM / (4*sqrt(2))
    A2 = [mul2((0, 1), p) for p in sixths((LIM / math.sqrt(2)) ** (1.0/6.0) + 0.5)]
    B2 = [mul2((0, 4), p) for p in sixths((LIM / (4 * math.sqrt(2))) ** (1.0/6.0) + 0.5)]
    for u in A2:
        u0, u1 = u
        for v in B2:
            v0, v1 = v
            if (u0 + v0, u1 + v1) in two_cubes and (v0 - u0, v1 - u1) in two_cubes:
                sols += 1
            if (u0 - v0, u1 - v1) in two_cubes and (-v0 - u0, -v1 - u1) in two_cubes:
                sols += 1
    print(f"  Case 2 (gcd=w, {len(A2)}*{len(B2)} = {len(A2)*len(B2):,} pairs): sols={sols}")

    # Case 3: U = 2 * a^6, V = +-4 * b^6 => z^3 = a^6 +- 2*b^6, y^3 = +-2*b^6 - a^6
    A3 = sixths((LIM / 2.0) ** (1.0/6.0) + 0.5)
    B3 = [(2*p[0], 2*p[1]) for p in sixths((LIM / 4.0) ** (1.0/6.0) + 0.5)]
    for u in A3:
        u0, u1 = u
        for v in B3:
            v0, v1 = v
            if (u0 + v0, u1 + v1) in cubes and (v0 - u0, v1 - u1) in cubes:
                sols += 1
            if (u0 - v0, u1 - v1) in cubes and (-v0 - u0, -v1 - u1) in cubes:
                sols += 1
    print(f"  Case 3 (gcd=2, {len(A3)}*{len(B3)} = {len(A3)*len(B3):,} pairs): sols={sols}")
    print(f"[Z[sqrt(-2)] n=6 EXHAUSTIVE |x|,|y|,|z|<=345]: {sols} sols in {time.time()-t0:.2f}s")
    assert sols == 0

check_n9()
check_n6()
print("ALL Z[sqrt(-2)] n=6 AND n=9 CHECKS PASSED WITH ZERO SOLUTIONS!")
