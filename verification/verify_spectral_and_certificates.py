#!/usr/bin/env python3
"""Reproducible symbolic and algebraic verification suite for:
- Ma_Yang_scaling_limit.tex (Ma-Yang Ground-State Energy Scaling)
- Ma_Yang_spectral_closure.tex (Ma-Yang: Physical Spectral Closure)

Verifies:
1. Bounded step-operator identities [B_i, B_j] = 0 and sum_i B_i^2 = 0 (Eq. F.14).
2. Graded Hecke algebra matrix-exponential intertwining identity (Eq. F.58).
3. Singular coincident-momentum fiber M_q(lambda) -> E(lambda) at N=4, q=(2,2), nu=(0,0) (Eqs. S.6-S.8).
4. Direct positive threshold certificates for (n, 1) populations (Appendix G.1, Eqs. G.4-G.12).
5. Direct positive threshold certificate across all 6 chambers & 6 interfaces for (2, 2) (Appendix G.2, Eqs. G.14-G.23).
6. Trap functional scaling identity and semicircle variational identity (Eqs. 9.1-9.3).
"""

import itertools
import sys
import numpy as np
import sympy as sp


def check_step_operators_f14(N: int = 4) -> None:
    print(f"[1/6] Checking bounded step-operator identities (F.14) on all {N}! chambers...")
    perms = list(itertools.permutations(range(N)))
    dim = len(perms)
    pts = []
    for p in perms:
        x = [0] * N
        for rank, coord in enumerate(p):
            x[coord] = N - rank
        pts.append(tuple(x))
    pt_to_idx = {pt: idx for idx, pt in enumerate(pts)}

    B = [np.zeros((dim, dim)) for _ in range(N)]
    for idx, x in enumerate(pts):
        for a in range(N):
            for b in range(a + 1, N):
                if x[a] - x[b] < 0:
                    rx = list(x)
                    rx[a], rx[b] = rx[b], rx[a]
                    jdx = pt_to_idx[tuple(rx)]
                    B[a][idx, jdx] += 1.0
                    B[b][idx, jdx] -= 1.0

    max_comm = max(
        np.max(np.abs(B[i] @ B[j] - B[j] @ B[i]))
        for i in range(N)
        for j in range(N)
    )
    sum_sq = np.max(np.abs(sum(B[i] @ B[i] for i in range(N))))
    assert max_comm == 0.0 and sum_sq == 0.0, f"Failed F.14: {max_comm}, {sum_sq}"
    print(f"      PASS: max |[B_i, B_j]| = {max_comm}, max |sum_i B_i^2| = {sum_sq}")


def check_hecke_exponential_f58() -> None:
    print("[2/6] Checking Hecke matrix-exponential intertwining identity (F.58)...")
    l1, l2, k, x1, x2, t = sp.symbols("l1 l2 k x1 x2 t")
    d1 = sp.Matrix([[l1, 0], [0, l2]])
    d2 = sp.Matrix([[l2, 0], [0, l1]])
    c = k / (l1 - l2)
    s = sp.Matrix([[c, 1 + c], [1 - c, -c]])

    assert sp.simplify(s * s - sp.eye(2)) == sp.zeros(2)
    assert sp.simplify(s * d1 - d2 * s - k * sp.eye(2)) == sp.zeros(2)

    exp_dx = sp.Matrix([[sp.exp(x1 * l1 + x2 * l2), 0], [0, sp.exp(x1 * l2 + x2 * l1)]])
    exp_dsx = sp.Matrix([[sp.exp(x2 * l1 + x1 * l2), 0], [0, sp.exp(x2 * l2 + x1 * l1)]])
    exp_d_xt = sp.Matrix(
        [[sp.exp((x1 - t) * l1 + (x2 + t) * l2), 0], [0, sp.exp((x1 - t) * l2 + (x2 + t) * l1)]]
    )

    lhs = exp_dx * s
    rhs = s * exp_dsx + k * sp.integrate(exp_d_xt, (t, 0, x1 - x2))
    diff = sp.simplify((lhs - rhs).subs(l2, l1 + sp.Symbol("delta", nonzero=True)))
    assert diff == sp.zeros(2), f"Failed F.58: {diff}"
    print("      PASS: e^{d_x} s_alpha = s_alpha e^{d_{s_alpha x}} + k int_0^{alpha.x} e^{d_{x-t alpha}} dt")


def check_singular_coincident_fiber_s6() -> None:
    print("[3/6] Checking singular coincident-momentum fiber q=(2,2), nu=(0,0) (S.6-S.8)...")
    z1, z2, z3, z4 = sp.symbols("z1 z2 z3 z4")
    zs4 = [z1, z2, z3, z4]
    k_val = -2
    lam = [-1, 1, -1, 1]  # a = 2, k = -2, q = (2,2), nu = (0,0)
    e_lam = sp.exp(sum(lam[i] * zs4[i] for i in range(4)))

    def Q_si(f, i):
        t = sp.Symbol("t_int")
        zi, zip1 = zs4[i], zs4[i + 1]
        f_swap = f.subs({zi: zip1, zip1: zi}, simultaneous=True)
        f_shift = f.subs({zi: zi - t, zip1: zip1 + t}, simultaneous=True)
        return sp.expand(f_swap + k_val * sp.integrate(f_shift, (t, 0, zi - zip1)))

    assert sp.simplify(Q_si(e_lam, 0) - e_lam) == 0
    assert sp.simplify(Q_si(e_lam, 2) - e_lam) == 0

    seen_exprs = [e_lam]
    rng = np.random.default_rng(42)
    pts_eval = rng.normal(size=(15, 4))

    for _ in range(5):
        cand = seen_exprs + [Q_si(f, i) for f in seen_exprs for i in range(3)]
        mat_vals = np.array(
            [[float(f.subs({zs4[m]: pts_eval[r, m] for m in range(4)})) for r in range(15)] for f in cand]
        )
        indep = []
        cur_rows = []
        for idx_f, row in enumerate(mat_vals):
            test = np.vstack(cur_rows + [row]) if cur_rows else row[None, :]
            if np.linalg.matrix_rank(test, tol=1e-9) > len(cur_rows):
                cur_rows.append(row)
                indep.append(cand[idx_f])
        if len(indep) == len(seen_exprs):
            break
        seen_exprs = indep

    assert len(seen_exprs) == 6, f"Expected induced module dimension 6, got {len(seen_exprs)}"
    print(f"      PASS: W_q invariance holds and dim Im(M_q(lambda) -> E(lambda)) = {len(seen_exprs)} = 4!/(2!2!)")


def check_certificate_g1() -> None:
    print("[4/6] Checking (n, 1) Chebyshev determinant threshold certificate (Appendix G.1, n=3)...")
    gamma = sp.Symbol("gamma", positive=True)
    r = sp.Symbol("r", real=True)

    def f_pos(k_idx, r_sym):
        if k_idx == 0:
            return sp.exp(-gamma * r_sym)
        t = sp.Symbol("t", positive=True)
        return sp.simplify(sp.integrate(f_pos(k_idx - 1, t), (t, 0, r_sym)))

    def f_neg(k_idx, r_sym):
        return (-1) ** k_idx * f_pos(k_idx, -r_sym)

    for k_idx in range(1, 4):
        t = sp.Symbol("t", positive=True)
        gk_pos = sp.simplify(f_pos(k_idx, r) / f_pos(0, r))
        gk_formula = sp.simplify(sp.integrate(t ** (k_idx - 1) * sp.exp(gamma * t), (t, 0, r)) / sp.factorial(k_idx - 1))
        assert sp.simplify(gk_pos - gk_formula) == 0

    x1, x2, x3, y = sp.symbols("x1 x2 x3 y", real=True)
    xs = [x1, x2, x3]
    h_regs = []
    for m in range(4):
        mat = [
            [f_neg(k_idx, xs[i] - y) if i < m else f_pos(k_idx, xs[i] - y) for k_idx in range(3)]
            for i in range(3)
        ]
        h = sp.simplify(sp.Matrix(mat).det())
        h_regs.append(h)
        lap = sum(sp.diff(h, xi, 2) for xi in xs) + sp.diff(h, y, 2)
        assert sp.simplify(-sp.Rational(1, 2) * lap + gamma**2 * h) == 0

    for m in range(3):
        xm = xs[m]
        h_plus, h_minus = h_regs[m], h_regs[m + 1]
        assert sp.simplify((h_plus - h_minus).subs(xm, y)) == 0
        dr_plus = sp.Rational(1, 2) * (sp.diff(h_plus, xm) - sp.diff(h_plus, y))
        dr_minus = sp.Rational(1, 2) * (sp.diff(h_minus, xm) - sp.diff(h_minus, y))
        assert sp.simplify((dr_plus - dr_minus + 2 * gamma * h_plus).subs(xm, y)) == 0

    print("      PASS: Bulk PDE (-1/2 Delta + gamma^2) h_3 = 0 and all contact jumps [d_r h_3] = -a h_3 verified")


def check_certificate_g2() -> None:
    print("[5/6] Checking (2, 2) threshold certificate across all 6 chambers & 6 interfaces (Appendix G.2)...")
    x1, x2, y1, y2, gamma = sp.symbols("x1 x2 y1 y2 gamma", real=True)

    def A_fn(u, v, w):
        return (u * w) * sp.exp(-(u + w) - 2 * v)

    def C_fn(u, v, w):
        S = u + w
        return sp.Rational(1, 2) * sp.exp(-S) * ((S - 1) * (1 - sp.exp(-2 * v)) + 2 * v)

    def B_fn(u, v, w):
        return A_fn(u, v, w) + C_fn(u, v, w)

    chambers = {
        "XXYY": ([x1, x2, y1, y2], A_fn),
        "YYXX": ([y1, y2, x1, x2], A_fn),
        "XYXY": ([x1, y1, x2, y2], B_fn),
        "YXYX": ([y1, x1, y2, x2], B_fn),
        "XYYX": ([x1, y1, y2, x2], C_fn),
        "YXXY": ([y1, x1, x2, y2], C_fn),
    }

    exprs = {}
    for name, (zs, fn) in chambers.items():
        u = gamma * (zs[1] - zs[0])
        v = gamma * (zs[2] - zs[1])
        w = gamma * (zs[3] - zs[2])
        h = fn(u, v, w)
        exprs[name] = h
        lap = sp.diff(h, x1, 2) + sp.diff(h, x2, 2) + sp.diff(h, y1, 2) + sp.diff(h, y2, 2)
        assert sp.simplify(-sp.Rational(1, 2) * lap + 2 * gamma**2 * h) == 0

    interfaces = [
        ("x1=y1 (x2<y2)", (x1, y1), "YXXY", "XYXY"),
        ("x1=y1 (y2<x2)", (x1, y1), "YXYX", "XYYX"),
        ("x1=y2", (x1, y2), "YYXX", "YXYX"),
        ("x2=y1", (x2, y1), "XYXY", "XXYY"),
        ("x2=y2 (x1<y1)", (x2, y2), "XYYX", "XYXY"),
        ("x2=y2 (y1<x1)", (x2, y2), "YXYX", "YXXY"),
    ]
    for _, (xi, yj), pos_ch, neg_ch in interfaces:
        h_pos, h_neg = exprs[pos_ch], exprs[neg_ch]
        assert sp.simplify((h_pos - h_neg).subs(xi, yj)) == 0
        dr_pos = sp.Rational(1, 2) * (sp.diff(h_pos, xi) - sp.diff(h_pos, yj))
        dr_neg = sp.Rational(1, 2) * (sp.diff(h_neg, xi) - sp.diff(h_neg, yj))
        assert sp.simplify((dr_pos - dr_neg + 2 * gamma * h_pos).subs(xi, yj)) == 0

    assert sp.simplify(exprs["XXYY"].subs(x1, x2)) == 0
    assert sp.simplify(exprs["XXYY"].subs(y1, y2)) == 0
    assert sp.simplify(exprs["XYYX"].subs(y1, y2)) == 0
    print("      PASS: All 6 chambers, 6 unlike-contact interfaces, and same-species Dirichlet walls verified")


def check_scaling_and_semicircle_sec9() -> None:
    print("[6/6] Checking exact functional scaling (9.2) and semicircle variational minimum (9.3)...")
    a, c, u = sp.symbols("a c u", positive=True)
    beta = a ** (-sp.Rational(1, 2)) * c ** (-sp.Rational(1, 4))
    local_coeff = sp.simplify(a * beta * (a * beta) ** (-3))
    trap_coeff = sp.simplify(c * beta**2)
    eff_coupling = sp.simplify(a * beta * u)
    assert sp.simplify(local_coeff - sp.sqrt(c) / a) == 0
    assert sp.simplify(trap_coeff - sp.sqrt(c) / a) == 0
    assert sp.simplify(eff_coupling - sp.sqrt(a) * c ** (-sp.Rational(1, 4)) * u) == 0

    u_var = sp.Symbol("u_var", real=True)
    P, k = sp.symbols("P k", positive=True)
    R = sp.sqrt(2 * P) * k ** sp.Rational(1, 4)
    y = R * u_var
    r_opt = (k ** (-sp.Rational(1, 2)) / sp.pi) * R * sp.sqrt(1 - u_var**2)
    mass = sp.integrate(r_opt * R, (u_var, -1, 1))
    energy = sp.integrate((k * (sp.pi**2 / 6) * r_opt**3 + (y**2 / 2) * r_opt) * R, (u_var, -1, 1))
    assert sp.simplify(mass - P) == 0
    assert sp.simplify(energy - sp.sqrt(k) * P**2 / 2) == 0
    print("      PASS: Exact scaling identity (9.2) and semicircle energy (sqrt(k)/2) P^2 verified")


def main() -> int:
    check_step_operators_f14()
    check_hecke_exponential_f58()
    check_singular_coincident_fiber_s6()
    check_certificate_g1()
    check_certificate_g2()
    check_scaling_and_semicircle_sec9()
    print("\nALL SYMBOLIC AND ALGEBRAIC VERIFICATION CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
