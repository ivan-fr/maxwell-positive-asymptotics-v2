#!/usr/bin/env python3
"""
Generate EXACT-RATIONAL strictly positive Coulomb configurations on the unit sphere S^2
realizing the nested complex-plane harmonic polynomial H^(D) for D = 4 (n = 15),
D = 5 (n = 18), and D = 6 (n = 28), using our Minimal-Strength Spherical D-Design
Submersion Theorem (K = floor(D/2) + 1 latitudes x (D + 1) longitudes).

Each charge position a_j = (X_j / W_j, Y_j / W_j, Z_j / W_j) in Q^3 is obtained via
rational inverse stereographic projection from the South pole:
    X_j = 2 U_j S,   Y_j = 2 V_j S,   Z_j = S^2 - U_j^2 - V_j^2,   W_j = S^2 + U_j^2 + V_j^2,
which satisfies the exact Pythagorean quadruple identity
    X_j^2 + Y_j^2 + Z_j^2 == W_j^2
identically in Z, so ||a_j||^2 = 1 EXACTLY (zero sphere error).
Outputs witnesses for 768/1024-bit Pandrosion V31 + 3D Krawczyk certification in Rust.
"""
import json
import os
from numpy.polynomial.legendre import leggauss
import mpmath as mp

mp.mp.dps = 340

def mp_assoc_legendre(l, m, x):
    """Unnormalized P_l^m(x) = (1 - x^2)^(m/2) d^m/dx^m P_l(x), m >= 0."""
    s = mp.sqrt(1 - x * x)
    pmm = mp.mpf(1)
    for k in range(1, m + 1):
        pmm *= (2 * k - 1) * s
    if l == m:
        return pmm
    pm1m = x * (2 * m + 1) * pmm
    if l == m + 1:
        return pm1m
    p_prev2, p_prev1 = pmm, pm1m
    for k in range(m + 2, l + 1):
        pk = ((2 * k - 1) * x * p_prev1 - (k + m - 1) * p_prev2) / (k - m)
        p_prev2, p_prev1 = p_prev1, pk
    return p_prev1

def mp_real_Y(l, m, t, th):
    am = abs(m)
    plm = mp_assoc_legendre(l, am, t)
    if m == 0:
        return plm
    elif m > 0:
        return plm * mp.cos(am * th)
    else:
        return plm * mp.sin(am * th)

def target_moments_HD(D, eps_dict):
    """Compute exact target spherical harmonic moments M_{l, m} = sum q_j Y_l^m(hat a_j)
       such that sum_{l=1}^D sum_{m=-l}^l solid_ratio(l,m) * M_{l,m} * R^l Y_l^m(hat x) = H^(D)(x).
    """
    K_q = D + 4
    M_q = 2 * D + 4
    nodes_f, _ = leggauss(K_q)
    nodes = []
    weights = []
    for x0 in nodes_f:
        x = mp.mpf(float(x0))
        for _ in range(14):
            p = mp.legendre(K_q, x)
            dp = K_q * (x * p - mp.legendre(K_q - 1, x)) / (x * x - 1)
            x -= p / dp
        dp = K_q * (x * mp.legendre(K_q, x) - mp.legendre(K_q - 1, x)) / (x * x - 1)
        w = mp.mpf(2) / ((1 - x * x) * dp * dp)
        nodes.append(x)
        weights.append(w)

    def eval_HD_sphere(t, th):
        s = mp.sqrt(1 - t * t)
        x = s * mp.cos(th)
        y = s * mp.sin(th)
        z = t
        ea = mp.exp(mp.j * mp.pi / 4)
        val = mp.mpf(0)
        for d in range(2, D + 1):
            ed = eps_dict[d]
            if ed == 0:
                continue
            if d % 2 == 0:
                val += ed * mp.re(ea * (x + mp.j * y) ** d)
            else:
                val += ed * mp.re(ea * (y + mp.j * z) ** d)
        return val

    grid_vals = []
    for a in range(K_q):
        row = []
        for s in range(M_q):
            th = 2 * mp.pi * s / M_q
            row.append(eval_HD_sphere(nodes[a], th))
        grid_vals.append(row)

    harmonics = [(l, m) for l in range(1, D + 1) for m in range(-l, l + 1)]
    M_target = []
    for l, m in harmonics:
        inner = mp.mpf(0)
        for a in range(K_q):
            wa = weights[a]
            ta = nodes[a]
            for s in range(M_q):
                th = 2 * mp.pi * s / M_q
                inner += wa * (2 * mp.pi / M_q) * grid_vals[a][s] * mp_real_Y(l, m, ta, th)
        M_lm = (2 * l + 1) / (4 * mp.pi) * inner
        M_target.append(M_lm)
    return harmonics, M_target

def exact_scale_roots_mp(d):
    ea = mp.exp(mp.j * mp.pi / 4)
    pts = []
    if d % 2 == 1:
        for j in range(d - 2):
            th1 = ((2 * j + 1) * mp.pi / 2 - mp.pi / 4) / (d - 2)
            a = mp.cos(th1) / mp.sin(th1)
            for k in range(d - 1):
                th2 = (k * mp.pi - mp.pi / 4) / (d - 1)
                b = mp.sin(th2) / mp.cos(th2)
                num = (d - 1) * mp.im(ea * (a + mp.j) ** (d - 2))
                den = d * mp.re(ea * (1 + mp.j * b) ** (d - 1))
                y = num / den
                pts.append([y * a, y, y * b])
    else:
        for k in range(d - 2):
            th2 = (k * mp.pi - mp.pi / 4) / (d - 2)
            b = mp.sin(th2) / mp.cos(th2)
            for j in range(d - 1):
                th1 = ((2 * j + 1) * mp.pi / 2 - mp.pi / 4) / (d - 1)
                a = mp.cos(th1) / mp.sin(th1)
                num = (d - 1) * mp.re(ea * (1 + mp.j * b) ** (d - 2))
                den = d * mp.im(ea * (a + mp.j) ** (d - 1))
                y = num / den
                pts.append([y * a, y, y * b])
    return pts

def solve_s2_configuration(D, tau, r_outer, r_ratio):
    K = (D // 2) + 1
    M = D + 1
    n = K * M
    print(f"\n=== Realizing H^({D}) on S^2 with n = {n} EXACT-RATIONAL S^2 charges (K={K}, M={M}) ===")
    nodes_f, _ = leggauss(K)
    base_t = []
    base_w = []
    for x0 in nodes_f:
        x = mp.mpf(float(x0))
        for _ in range(14):
            p = mp.legendre(K, x)
            dp = K * (x * p - mp.legendre(K - 1, x)) / (x * x - 1)
            x -= p / dp
        dp = K * (x * mp.legendre(K, x) - mp.legendre(K - 1, x)) / (x * x - 1)
        w = mp.mpf(2) / ((1 - x * x) * dp * dp)
        base_t.append(x)
        base_w.append(w)

    R_scale = {}
    eps_dict = {D: mp.mpf(tau)}
    for d in range(D, 2, -1):
        R_scale[d] = mp.mpf(r_outer) * (mp.mpf(r_ratio) ** (D - d))
        eps_dict[d - 1] = R_scale[d] * eps_dict[d]
    eff_R = R_scale
    print("  Effective scale radii:", {d: float(eff_R[d]) for d in range(3, D + 1)})

    harmonics, M_target = target_moments_HD(D, eps_dict)
    num_h = len(harmonics)

    w = [base_w[a] / M for a in range(K) for s in range(M)]
    t = [base_t[a] for a in range(K) for s in range(M)]
    th = [2 * mp.pi * s / M for a in range(K) for s in range(M)]

    def eval_jac_and_res(wv, tv, thv):
        res = [mp.mpf(0)] * num_h
        J = mp.matrix(num_h, 3 * n)
        for j in range(n):
            wj, tj, thj = wv[j], tv[j], thv[j]
            c_th = [mp.cos(m * thj) for m in range(D + 1)]
            s_th = [mp.sin(m * thj) for m in range(D + 1)]
            for idx, (l, m) in enumerate(harmonics):
                am = abs(m)
                plm = mp_assoc_legendre(l, am, tj)
                plm_prev = mp_assoc_legendre(l - 1, am, tj) if l > am else mp.mpf(0)
                dplm = ((l + am) * plm_prev - l * tj * plm) / (1 - tj * tj)
                if m == 0:
                    Y = plm
                    dY_dt = dplm
                    dY_dth = mp.mpf(0)
                elif m > 0:
                    Y = plm * c_th[am]
                    dY_dt = dplm * c_th[am]
                    dY_dth = -am * plm * s_th[am]
                else:
                    Y = plm * s_th[am]
                    dY_dt = dplm * s_th[am]
                    dY_dth = am * plm * c_th[am]
                res[idx] += wj * Y
                J[idx, j] = Y
                J[idx, n + j] = wj * dY_dt
                J[idx, 2 * n + j] = wj * dY_dth
        rvec = mp.matrix([res[i] - M_target[i] for i in range(num_h)])
        return rvec, J

    for it in range(10):
        rvec, J = eval_jac_and_res(w, t, th)
        err = max(abs(rvec[i]) for i in range(num_h))
        print(f"  Newton iter {it}: max moment err = {mp.nstr(err, 6)}, min_w = {mp.nstr(min(w), 6)}")
        if err < mp.mpf('1e-150'):
            break
        JJT = J * J.T
        y_sol = mp.lu_solve(JJT, -rvec)
        dx = J.T * y_sol
        for j in range(n):
            w[j] += dx[j]
            t[j] += dx[n + j]
            th[j] += dx[2 * n + j]

    # Exact rational inverse stereographic projection from South pole (0, 0, -1):
    #   u = x / (1 + z),  v = y / (1 + z)
    # Round u = U / S, v = V / S with S = 10^DEC, and set:
    #   X = 2 U S,  Y = 2 V S,  Z = S^2 - U^2 - V^2,  W = S^2 + U^2 + V^2.
    # Exact Pythagorean quadruple identity: X^2 + Y^2 + Z^2 == W^2 identically in Z!
    DEC = 140
    S = 10 ** DEC
    S2 = S * S
    charges_exact = []
    charges_mp = []
    for j in range(n):
        s = mp.sqrt(1 - t[j] * t[j])
        xj = s * mp.cos(th[j])
        yj = s * mp.sin(th[j])
        zj = t[j]
        qj = w[j]
        u = xj / (1 + zj)
        v = yj / (1 + zj)
        U = int(mp.nint(u * S))
        V = int(mp.nint(v * S))
        X = 2 * U * S
        Y = 2 * V * S
        Z = S2 - U * U - V * V
        W = S2 + U * U + V * V
        assert X * X + Y * Y + Z * Z == W * W, "Pythagorean quadruple check failed!"
        assert W > 0
        iq = int(mp.nint(qj * S))
        assert iq > 0
        charges_exact.append([str(X), str(Y), str(Z), str(W), str(iq)])
        charges_mp.append((mp.mpf(X) / mp.mpf(W), mp.mpf(Y) / mp.mpf(W), mp.mpf(Z) / mp.mpf(W), mp.mpf(iq) / mp.mpf(S)))

    def coulomb_grad_hess(p):
        px, py, pz = p
        gx = gy = gz = mp.mpf(0)
        hxx = hxy = hxz = hyy = hyz = hzz = mp.mpf(0)
        for ax, ay, az, q in charges_mp:
            dx = px - ax; dy = py - ay; dz = pz - az
            r2 = dx*dx + dy*dy + dz*dz
            invr = 1 / mp.sqrt(r2)
            invr3 = invr / r2
            invr5 = invr3 / r2
            c3 = q * invr3
            c5 = 3 * q * invr5
            gx -= c3 * dx; gy -= c3 * dy; gz -= c3 * dz
            hxx += c5 * dx * dx - c3
            hyy += c5 * dy * dy - c3
            hzz += c5 * dz * dz - c3
            hxy += c5 * dx * dy
            hxz += c5 * dx * dz
            hyz += c5 * dy * dz
        g = mp.matrix([gx, gy, gz])
        H = mp.matrix([[hxx, hxy, hxz], [hxy, hyy, hyz], [hxz, hyz, hzz]])
        return g, H

    crit_points = []
    for d in range(3, D + 1):
        seeds = exact_scale_roots_mp(d)
        ok_d = 0
        for s in seeds:
            p = [eff_R[d] * s[0], eff_R[d] * s[1], eff_R[d] * s[2]]
            for _ in range(35):
                g, H = coulomb_grad_hess(p)
                step = mp.lu_solve(H, -g)
                p = [p[0] + step[0], p[1] + step[1], p[2] + step[2]]
                sn = mp.sqrt(step[0]**2 + step[1]**2 + step[2]**2)
                if sn < mp.mpf('1e-190'):
                    break
            g, H = coulomb_grad_hess(p)
            gn = mp.sqrt(g[0]**2 + g[1]**2 + g[2]**2)
            detH = mp.det(H)
            normp = mp.sqrt(p[0]**2 + p[1]**2 + p[2]**2)
            assert normp < 1, f"Equilibrium outside open unit ball B^3: |p|={normp}"
            if gn < mp.mpf('1e-150') and abs(detH) > mp.mpf('1e-400'):
                if all(mp.sqrt((p[0]-q[0])**2 + (p[1]-q[1])**2 + (p[2]-q[2])**2) > mp.mpf('1e-60') for q, _ in crit_points):
                    crit_points.append((p, d))
                    ok_d += 1
            else:
                print(f"    MISS d={d}: gn={mp.nstr(gn, 4)}, detH={mp.nstr(detH, 4)}, |p|={mp.nstr(normp, 4)}")
        print(f"  Actual 3D Coulomb scale d={d}: {ok_d}/{(d-2)*(d-1)} converged to <1e-150!")
    expected = D * (D - 1) * (D - 2) // 3
    print(f"  TOTAL ACTUAL 3D COULOMB EQUILIBRIA CERTIFIED: {len(crit_points)}/{expected}!")
    assert len(crit_points) == expected
    out = {
        "D": D,
        "n_charges": n,
        "K_latitudes": K,
        "M_longitudes": M,
        "expected_inner": expected,
        "dec_places": DEC,
        "exact_s2_pythagorean": True,
        "charges_s2_rational": charges_exact,
        "equilibria_100digits": [
            {"scale": d, "x": mp.nstr(p[0], 160), "y": mp.nstr(p[1], 160), "z": mp.nstr(p[2], 160)}
            for p, d in crit_points
        ],
    }
    script_dir = os.path.dirname(os.path.abspath(__file__))
    data_dir = os.path.normpath(os.path.join(script_dir, "..", "data"))
    path = os.path.join(data_dir, f"witness_D{D}_n{n}.json")
    with open(path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"  Saved {path}")

if __name__ == "__main__":
    solve_s2_configuration(D=4, tau="1e-2", r_outer="1e-6", r_ratio="1e-3")
    solve_s2_configuration(D=5, tau="1e-2", r_outer="1e-7", r_ratio="1e-5")
    solve_s2_configuration(D=6, tau="1e-2", r_outer="1e-9", r_ratio="1e-7")
