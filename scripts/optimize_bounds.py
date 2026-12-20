import math

S0 = 0.5 * math.log(2 / math.sqrt(3))
S1 = S0 + 0.5 * math.log(3)
GAMMA0 = 0.5772156649015329 + math.log(2 * math.pi)
log2, log3 = math.log(2), math.log(3)
RX = 0.4008

def F(t):
    return 0.0 if t <= 0 else t * math.log(t)

def Phi_X(T):
    R = 2.0 * (1.0 - 1.0/T)
    l, h = 1.0/T, 1.0
    C_P = 2.0 * (F(h) - F(l) - F(h-l) - (h-l)*GAMMA0)
    D_plus = 1.0 * (F(2*h) - 2*F(h+l) + F(2*l))
    Cp0 = 0.0
    for p in [2, 3, 5, 7]:
        if p >= T:
            break
        pk = p
        s = 0.0
        while pk < T:
            s += 1.0/pk - 1.0/T
            pk *= p
        Cp0 += 4.0 * math.log(p) * s
    return (C_P + D_plus + Cp0) / (2.0 * R)

def O_X(T, p, ell):
    R = 2.0 * (1.0 - 1.0/T)
    if T <= p:
        return (-ell * (1.0 - 1.0/T)) / R
    else:
        m_pair = 1.0 - p / T
        m_unpair = p / T - 1.0 / p
        pair_val = min(0.0, (2.0 - (p + 1.0) * ell) / p)
        return (m_pair * pair_val - m_unpair * ell) / R

def gain_2(T, c, d, S):
    R = 2.0 * (1.0 - 1.0/T)
    def eval_w(w):
        if w <= 1e-12:
            return (min(0.0, d) * (1.0 - 1.0/T)) / R
        z1 = d / w
        z2 = (2*c - d) / w
        pts = sorted(set([1.0, T] + [z for z in [z1, z2] if 1.0 < z < T]))
        integ = 0.0
        for a, b in zip(pts[:-1], pts[1:]):
            zm = 0.5 * (a + b)
            val = min(w*zm, d, 2*c - w*zm)
            if abs(val - w*zm) < 1e-12:
                integ += w * math.log(b / a)
            elif abs(val - d) < 1e-12:
                integ += d * (1.0/a - 1.0/b)
            else:
                integ += 2*c*(1.0/a - 1.0/b) - w*math.log(b / a)
        return (integ - S * w) / R
    cands = [0.0, d, (2*c-d)/T, d/T, (2*c-d)]
    if d > 0:
        cands += [
            math.sqrt(d*(2*c-d)/(T*math.exp(S))),
            d/math.exp(S),
            (2*c-d)/(T*math.exp(S)),
        ]
    return max(eval_w(w) for w in cands if w >= 0)

def exact_H_Zi(T, k):
    g0 = gain_2(T, k, k-1, S0)
    g1 = gain_2(T, k, k-1, S1)
    Gk = (g0 + g1) / (4.0 * k)
    t0 = gain_2(T, 1, 1, S0)
    t1 = gain_2(T, 1, 1, S1)
    TX = (t0 + t1) / 4.0
    assert TX > Gk
    Delta = Gk - 1.0/12.0
    if Delta <= 0:
        return 1e9, {}
    phi = Phi_X(T)

    # 3-adic loss (unramified at 3):
    lam3_u = -O_X(T, 3, 0.5)
    g3_0 = gain_2(T, k - 1.5, k - 2.5, S0)
    g3_1 = gain_2(T, k - 0.5, k - 1.5, S1)
    mean3_A = 0.5 * O_X(T, 3, 0.5) + 0.25 * (g3_0 + 0.5) + 0.25 * g3_1
    lam3_A = k * Gk - mean3_A
    lam3 = max(lam3_u, lam3_A)

    # 2-adic loss for Z[i] (pi = 1+i, v(pi) = 1/2):
    lam2_BC = 0.0
    for n in range(k, k + 12):
        m = n / 2.0
        dlog_T4 = -1.0 if n % 2 == 0 else -1.5
        v_dr = min(-1.0, m / 4.0 - 1.0 + dlog_T4)
        lam2_BC = max(lam2_BC, -O_X(T, 2, -v_dr))

    lam2_A = 0.0
    # Check n from k up to max(k+4, 12) (since for n >= 10, adding m-4.5 increases gain by (m-4.5)*TX > (m-4.5)*Gk!)
    for n in range(k, max(k + 5, 13)):
        m = n / 2.0
        if n == 4:
            mean2 = O_X(T, 2, 1.0) + 1.0/6.0
        elif n == 5:
            mean2 = 0.5 * (O_X(T, 2, 1.5) + 0.25) + 0.5 * (O_X(T, 2, 1.0) + 1.0/6.0)
        elif n == 6:
            mean2 = 0.5 * (O_X(T, 2, 1.0) + 1.0/3.0) + 0.5 * (1.0/6.0)
        elif n == 7:
            mean2 = 0.5 * (O_X(T, 2, 4.0/3.0) + 1.0/3.0) + 0.5 * (1.0/6.0)
        else:
            d2 = m - 3.0 if n % 2 == 0 else m - 3.5
            g2_0 = gain_2(T, m - 2.0, d2, S0)
            g2_1 = gain_2(T, m - 2.0, d2, S1)
            mean2 = 0.5 * (O_X(T, 2, 1.0) + 1.0/3.0) + 0.25 * (g2_0 + 1.0/6.0) + 0.25 * (g2_1 + 1.0/6.0)
        lam2_A = max(lam2_A, m * Gk - mean2)
    lam2 = max(lam2_BC, lam2_A)

    num = RX + phi + (0.25 + lam3) * log3 + lam2 * log2
    H = num / Delta
    return H, {
        'Gk': Gk, 'TX': TX, 'Delta': Delta, 'phi': phi,
        'lam3': lam3, 'lam2': lam2, 'lam2_BC': lam2_BC, 'lam2_A': lam2_A, 'num': num
    }

print('=== FIXED T = 4.0 (Beal profile) OVER Z[i] ===')
for k in [4, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
    H, d = exact_H_Zi(4.0, k)
    bits = H / log2
    lim = math.exp(H / k)
    print(f'k={k:2d}: H<{H:6.3f}, M<2^{bits:5.2f}, |x|<{lim:8.2f}  (lam2={d["lam2"]:.4f} [BC:{d["lam2_BC"]:.4f},A:{d["lam2_A"]:.4f}], lam3={d["lam3"]:.4f}, Delta={d["Delta"]:.5f})')

print('\n=== OPTIMIZED T IN [2.5, 4.5] OVER Z[i] ===')
for k in [4, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
    best_H, best_T, best_d = 1e9, None, None
    for Ti in range(25, 46):
        T = Ti / 10.0
        H, d = exact_H_Zi(T, k)
        if H < best_H:
            best_H, best_T, best_d = H, T, d
    bits = best_H / log2
    lim = math.exp(best_H / k)
    print(f'k={k:2d}: best T={best_T:.1f}, H<{best_H:6.3f}, M<2^{bits:5.2f}, |x|<{lim:8.2f}  (lam2={best_d["lam2"]:.4f}, lam3={best_d["lam3"]:.4f}, Delta={best_d["Delta"]:.5f})')
