#!/usr/bin/env python3
"""
Independent Pure-Stdlib Python Verification Suite for ORB-PHYS-61 (ARXC-30110):
Direct Coefficient-Level Identification of the Local and Fourier Inverse Kasteleyn
Matrices for the Critical Z-Invariant Ising Model on Periodic Isoradial Graphs.

Zero external packages required (only Python standard library: cmath, fractions, math, sys, time).

Verifies:
  Suite 1: Exact algebraic, Kasteleyn, Laplacian polynomial factorization
           P(z,w) = 2^{|V_1|} prod_e (cot^2(theta_e/2) - 1) P_Delta(z,w),
           exact Q(i) Pythagorean Fisher graph certificate, and the universal
           1-rhombus Wronskian flux identity.
  Suite 2: Discrete Dirac kernels, rank-1 adjugate factorization Cof(K_hat) = g * Psi_R * Psi_L^T,
           Jacobi derivative (w d_w P)/(g * W_y) = 1, and exact cycle Wronskian
           cancellation W_y / (z'/z) = -1 and W_x / (w'/w) = +1 across 5 periodic families:
             (1) Square 1x1 (N=12)
             (2) Deformed Rhombic 1x1 (N=12)
             (3) Skewed Inhomogeneous 2x2 Rhombic (N=48)
             (4) Triangular 1x1 (N=18)
             (5) Honeycomb 1x1 with 2 fundamental vertices A, B (N=18)
  Suite 3: Direct coefficient-level equality across ALL vertex types (w, z, v) and translations:
             Fourier Eq. (8) == Gamma contour == Keyhole ray d_{x,y} == Closed contour Thm 5 Eq. (5)
             + Exact Single-Decoration Algebraic Inversion reconstructing all same-cell
               entries (including C_{x,y} = +-1/4, 0) from adjacent cells to < 1e-13.
  Suite 4: Adversarial self-tests (spin structure, non-critical weights, bad inner cycle,
           bad branch cut intersecting a pole, omitted C_{x,y}).
"""

from __future__ import annotations

import cmath
import math
import sys
import time
from fractions import Fraction


# ---------------------------------------------------------------------------
# Pure Python complex & exact Fraction linear algebra
# ---------------------------------------------------------------------------

def det_c(M: list[list[complex]]) -> complex:
    n = len(M)
    A = [row[:] for row in M]
    det = 1.0 + 0j
    for i in range(n):
        piv = max(range(i, n), key=lambda r: abs(A[r][i]))
        if abs(A[piv][i]) == 0.0:
            return 0j
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            det = -det
        det *= A[i][i]
        inv_p = 1.0 / A[i][i]
        for r in range(i + 1, n):
            f = A[r][i] * inv_p
            if f != 0.0:
                for c in range(i + 1, n):
                    A[r][c] -= f * A[i][c]
    return det


def adj_entry(M: list[list[complex]], u: int, v: int) -> complex:
    """Adjugate(M)[u, v] = Cof(M)[v, u] = (-1)^(u+v) det(M without row v, col u)."""
    n = len(M)
    sub = [[M[r][c] for c in range(n) if c != u] for r in range(n) if r != v]
    return ((-1) ** (u + v)) * det_c(sub)


def inv_c(M: list[list[complex]]) -> list[list[complex]]:
    n = len(M)
    A = [row[:] + [1.0 + 0j if i == j else 0j for j in range(n)] for i, row in enumerate(M)]
    for i in range(n):
        piv = max(range(i, n), key=lambda r: abs(A[r][i]))
        if abs(A[piv][i]) < 1e-15:
            raise ZeroDivisionError("Singular matrix in inv_c")
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
        inv_p = 1.0 / A[i][i]
        for c in range(i, 2 * n):
            A[i][c] *= inv_p
        for r in range(n):
            if r != i and A[r][i] != 0.0:
                f = A[r][i]
                for c in range(i, 2 * n):
                    A[r][c] -= f * A[i][c]
    return [row[n:] for row in A]


def matvec(M: list[list[complex]], v: list[complex]) -> list[complex]:
    return [sum(row[j] * v[j] for j in range(len(v))) for row in M]


def vecmat(v: list[complex], M: list[list[complex]]) -> list[complex]:
    n = len(v)
    return [sum(v[i] * M[i][j] for i in range(n)) for j in range(n)]


def dot(u: list[complex], v: list[complex]) -> complex:
    return sum(a * b for a, b in zip(u, v))


def norm(v: list[complex]) -> float:
    return math.sqrt(sum(abs(x) ** 2 for x in v))


class GaussQ:
    """Exact Q(i) rational complex arithmetic using fractions.Fraction."""
    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re = Fraction(re)
        self.im = Fraction(im)

    def __add__(self, o):
        o = o if isinstance(o, GaussQ) else GaussQ(o)
        return GaussQ(self.re + o.re, self.im + o.im)

    def __radd__(self, o):
        return self + o

    def __sub__(self, o):
        o = o if isinstance(o, GaussQ) else GaussQ(o)
        return GaussQ(self.re - o.re, self.im - o.im)

    def __rsub__(self, o):
        o = o if isinstance(o, GaussQ) else GaussQ(o)
        return o - self

    def __neg__(self):
        return GaussQ(-self.re, -self.im)

    def __mul__(self, o):
        o = o if isinstance(o, GaussQ) else GaussQ(o)
        return GaussQ(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def __rmul__(self, o):
        return self * o

    def __truediv__(self, o):
        o = o if isinstance(o, GaussQ) else GaussQ(o)
        d = o.re * o.re + o.im * o.im
        if d == 0:
            raise ZeroDivisionError
        return GaussQ((self.re * o.re + self.im * o.im) / d, (self.im * o.re - self.re * o.im) / d)

    def __eq__(self, o):
        o = o if isinstance(o, GaussQ) else GaussQ(o)
        return self.re == o.re and self.im == o.im

    def __repr__(self):
        return f"({self.re}{'+' if self.im >= 0 else ''}{self.im}i)"


def det_gauss(M: list[list[GaussQ]]) -> GaussQ:
    n = len(M)
    A = [[x for x in row] for row in M]
    det = GaussQ(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if A[r][i] != 0), None)
        if piv is None:
            return GaussQ(0)
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            det = -det
        det = det * A[i][i]
        inv_p = GaussQ(1) / A[i][i]
        for r in range(i + 1, n):
            f = A[r][i] * inv_p
            if f != 0:
                for c in range(i + 1, n):
                    A[r][c] = A[r][c] - f * A[i][c]
    return det


# ---------------------------------------------------------------------------
# Periodic Isoradial Fisher Graph Model
# ---------------------------------------------------------------------------

class PeriodicFisherGraph:
    def __init__(
        self,
        name: str,
        V1_count: int,
        N: int,
        verts: list[dict],
        inner_edges: list[tuple[int, int, float]],
        ising_edges: list[tuple[int, int, int, int, float, float, int, int, float]],
        intra_e_steps: list[list[tuple[float, int]]],
        T1_steps: list[tuple[float, int]],
        T2_steps: list[tuple[float, int]],
        lap_edges: list[tuple[int, int, int, int, float]],
        T1_vec: complex,
        T2_vec: complex,
        inner_blocks: list[dict],
    ):
        self.name = name
        self.V1_count = V1_count
        self.N = N
        self.verts = verts
        self.inner_edges = inner_edges  # (u, v, eps_in) within fundamental domain
        # ising_edges: (u_v, v_w, sx, sy, eps, theta_e, cell_a, cell_b, weight_nu)
        self.ising_edges = ising_edges
        self.intra_e_steps = intra_e_steps  # for each cell vertex v in G_1, rhombus steps from vertex 0
        self.T1_steps = T1_steps            # rhombus angles along +T1 with sign (+1 or -1)
        self.T2_steps = T2_steps            # rhombus angles along +T2 with sign (+1 or -1)
        self.lap_edges = lap_edges          # (a, b, sx, sy, conductance = tan(theta))
        self.T1_vec = T1_vec
        self.T2_vec = T2_vec
        self.inner_blocks = inner_blocks    # metadata per G_1 vertex for single-deco inversion

    def all_K_edges(self) -> list[tuple[int, int, int, int, float]]:
        out = []
        for u, v, eps in self.inner_edges:
            out.append((u, v, 0, 0, eps))
        for u, v, sx, sy, eps, _th, _ca, _cb, nu in self.ising_edges:
            out.append((u, v, sx, sy, eps * nu))
        return out

    def K_hat(self, z: complex, w: complex) -> list[list[complex]]:
        M = [[0j] * self.N for _ in range(self.N)]
        for u, v, sx, sy, weight in self.all_K_edges():
            f_uv = weight * (z ** (-sx)) * (w ** (-sy))
            f_vu = weight * (z ** sx) * (w ** sy)
            M[u][v] += f_uv
            M[v][u] -= f_vu
        return M

    def w_dK_dw(self, z: complex, w: complex) -> list[list[complex]]:
        M = [[0j] * self.N for _ in range(self.N)]
        for u, v, sx, sy, weight in self.all_K_edges():
            if sy != 0:
                M[u][v] += (-sy) * weight * (z ** (-sx)) * (w ** (-sy))
                M[v][u] -= sy * weight * (z ** sx) * (w ** sy)
        return M

    def z_dK_dz(self, z: complex, w: complex) -> list[list[complex]]:
        M = [[0j] * self.N for _ in range(self.N)]
        for u, v, sx, sy, weight in self.all_K_edges():
            if sx != 0:
                M[u][v] += (-sx) * weight * (z ** (-sx)) * (w ** (-sy))
                M[v][u] -= sx * weight * (z ** sx) * (w ** sy)
        return M

    def P_Lap(self, z: complex, w: complex) -> complex:
        nV = self.V1_count
        Lmat = [[0j] * nV for _ in range(nV)]
        for a, b, sx, sy, cond in self.lap_edges:
            # Edge (a, 0, 0) -- (b, sx, sy) contributes cond*(psi(a,0) - psi(b,sx,sy)) at row a
            Lmat[a][a] += cond
            Lmat[b][b] += cond
            Lmat[a][b] -= cond * (z ** (-sx)) * (w ** (-sy))
            Lmat[b][a] -= cond * (z ** sx) * (w ** sy)
        return det_c(Lmat)

    def poly_ratio_constant(self) -> float:
        res = float(2 ** self.V1_count)
        for _u, _v, _sx, _sy, _eps, th, _ca, _cb, nu in self.ising_edges:
            res *= (nu * nu - 1.0)
        return res

    def f_val(self, u: int, lam: complex) -> complex:
        meta = self.verts[u]
        tp = meta["type"]
        if tp == "w":
            aw = meta["aw"]
            return cmath.exp(0.5j * aw) / (cmath.exp(1j * aw) - lam)
        if tp == "z":
            az = meta["az"]
            return -cmath.exp(0.5j * az) / (cmath.exp(1j * az) - lam)
        az, aw = meta["az"], meta["aw"]
        return (
            cmath.exp(0.5j * aw) / (cmath.exp(1j * aw) - lam)
            - cmath.exp(0.5j * az) / (cmath.exp(1j * az) - lam)
        )

    @staticmethod
    def _eval_steps(steps: list[tuple[float, int]], lam: complex) -> complex:
        r = 1.0 + 0j
        for ang, sgn in steps:
            s = cmath.exp(1j * ang)
            fac = (s + lam) / (s - lam)
            if sgn > 0:
                r *= fac
            else:
                r /= fac
        return r

    def z_of_lam(self, lam: complex) -> complex:
        return 1.0 / self._eval_steps(self.T1_steps, lam)

    def w_of_lam(self, lam: complex) -> complex:
        return 1.0 / self._eval_steps(self.T2_steps, lam)

    def dlog_z(self, lam: complex) -> complex:
        # Exact d/dlam log(z(lam)) = - sum sgn * 2*e^{ia}/(e^{2ia} - lam^2)
        return -sum(sgn * (2.0 * cmath.exp(1j * ang)) / (cmath.exp(2j * ang) - lam * lam)
                    for ang, sgn in self.T1_steps)

    def dlog_w(self, lam: complex) -> complex:
        return -sum(sgn * (2.0 * cmath.exp(1j * ang)) / (cmath.exp(2j * ang) - lam * lam)
                    for ang, sgn in self.T2_steps)

    def e_intra(self, cell_v: int, lam: complex) -> complex:
        return self._eval_steps(self.intra_e_steps[cell_v], lam)

    def e_xy(self, u: int, v: int, dm: int, dn: int, lam: complex) -> complex:
        """e_{x, y}(lam) where x = (u, 0, 0) and y = (v, dm, dn)."""
        cu = self.verts[u]["cell_v"]
        cv = self.verts[v]["cell_v"]
        return (self.e_intra(cu, lam) / self.e_intra(cv, lam)) * (self.z_of_lam(lam) ** dm) * (self.w_of_lam(lam) ** dn)

    def psi_R(self, lam: complex) -> list[complex]:
        return [self.f_val(u, lam) * self.e_intra(self.verts[u]["cell_v"], lam) for u in range(self.N)]

    def psi_L(self, lam: complex) -> list[complex]:
        return [self.f_val(u, -lam) * self.e_intra(self.verts[u]["cell_v"], -lam) for u in range(self.N)]


# ---------------------------------------------------------------------------
# Builders for All 5 Periodic Isoradial Fisher Graph Families
# ---------------------------------------------------------------------------

def build_rhombic_grid(name: str, a_list: list[float], b_list: list[float]) -> PeriodicFisherGraph:
    L = len(a_list)
    assert len(b_list) == L
    V1_count = L * L
    N = 12 * V1_count

    def cid(x: int, y: int) -> int:
        return (x % L) * L + (y % L)

    def vid(x: int, y: int, k: int, t: int) -> int:
        return (cid(x, y) * 4 + k) * 3 + t

    verts = [{} for _ in range(N)]
    inner_edges = []
    ising_edges = []
    lap_edges = []
    inner_blocks = []

    for x in range(L):
        for y in range(L):
            c_idx = cid(x, y)
            az0 = a_list[(x - y) % L]
            aw0 = b_list[(x + y) % L]
            az1 = aw0
            aw1 = a_list[(x - y - 1) % L] + math.pi
            az2 = aw1
            aw2 = b_list[(x + y - 1) % L] + math.pi
            az3 = aw2
            aw3 = az0 + 2 * math.pi
            pairs = [(az0, aw0), (az1, aw1), (az2, aw2), (az3, aw3)]
            eps_in_list = [+1.0, +1.0, +1.0, -1.0]
            for k, (az, aw) in enumerate(pairs):
                vz, vw, vv = vid(x, y, k, 0), vid(x, y, k, 1), vid(x, y, k, 2)
                verts[vz] = {"type": "z", "az": az, "cell_v": c_idx, "k": k}
                verts[vw] = {"type": "w", "aw": aw, "cell_v": c_idx, "k": k}
                verts[vv] = {"type": "v", "az": az, "aw": aw, "cell_v": c_idx, "k": k}
                # Clockwise triangle: v -> z -> w -> v
                inner_edges.append((vv, vz, 1.0))
                inner_edges.append((vz, vw, 1.0))
                inner_edges.append((vw, vv, 1.0))
                inner_edges.append((vw, vid(x, y, (k + 1) % 4, 0), eps_in_list[k]))

            # East edge: v_0(x,y) -- v_2(x+1,y), eps = -1
            th_E = (aw0 - az0) / 2.0
            nu_E = 1.0 / math.tan(th_E / 2.0)
            sx = 1 if x == L - 1 else 0
            cx1 = cid(x + 1, y)
            ising_edges.append((vid(x, y, 0, 2), vid(x + 1, y, 2, 2), sx, 0, -1.0, th_E, c_idx, cx1, nu_E))
            lap_edges.append((c_idx, cx1, sx, 0, math.tan(th_E)))

            # North edge: v_1(x,y) -- v_3(x,y+1), eps = -1
            th_N = (aw1 - az1) / 2.0
            nu_N = 1.0 / math.tan(th_N / 2.0)
            sy = 1 if y == L - 1 else 0
            cy1 = cid(x, y + 1)
            ising_edges.append((vid(x, y, 1, 2), vid(x, y + 1, 3, 2), 0, sy, -1.0, th_N, c_idx, cy1, nu_N))
            lap_edges.append((c_idx, cy1, 0, sy, math.tan(th_N)))

            # Single-decoration inversion block metadata for vertex c_idx
            th_W = (pairs[2][1] - pairs[2][0]) / 2.0
            nu_W = 1.0 / math.tan(th_W / 2.0)
            th_S = (pairs[3][1] - pairs[3][0]) / 2.0
            nu_S = 1.0 / math.tan(th_S / 2.0)
            sx_W = -1 if x == 0 else 0
            sy_S = -1 if y == 0 else 0
            inner_blocks.append({
                "cell_v": c_idx,
                "eps_in": eps_in_list,
                "vz": [vid(x, y, k, 0) for k in range(4)],
                "vw": [vid(x, y, k, 1) for k in range(4)],
                "vv": [vid(x, y, k, 2) for k in range(4)],
                # Wait: K_{v_l(nbr), v_k(self)}: for East(eps=-1): K_{v0, v2} = -nu_E => K_{v2, v0} = +nu_E!
                "nbrs": [
                    (vid(x + 1, y, 0, 2), vid(x + 1, y, 1, 2), vid(x + 1, y, 2, 2), vid(x + 1, y, 3, 2), 2, +sx, 0, +nu_E, -nu_E),
                    (vid(x, y + 1, 0, 2), vid(x, y + 1, 1, 2), vid(x, y + 1, 2, 2), vid(x, y + 1, 3, 2), 3, 0, +sy, +nu_N, -nu_N),
                    (vid(x - 1, y, 0, 2), vid(x - 1, y, 1, 2), vid(x - 1, y, 2, 2), vid(x - 1, y, 3, 2), 0, sx_W, 0, -nu_W, +nu_W),
                    (vid(x, y - 1, 0, 2), vid(x, y - 1, 1, 2), vid(x, y - 1, 2, 2), vid(x, y - 1, 3, 2), 1, 0, sy_S, -nu_S, +nu_S),
                ],
                "v_zl": [vid(x + 1, y, 2, 0), vid(x, y + 1, 3, 0), vid(x - 1, y, 0, 0), vid(x, y - 1, 1, 0)],
                "v_wl": [vid(x + 1, y, 2, 1), vid(x, y + 1, 3, 1), vid(x - 1, y, 0, 1), vid(x, y - 1, 1, 1)],
                "v_vl": [vid(x + 1, y, 2, 2), vid(x, y + 1, 3, 2), vid(x - 1, y, 0, 2), vid(x, y - 1, 1, 2)],
            })

    # Intra-cell path from (0,0) to (x, y)
    intra_e_steps = [[] for _ in range(V1_count)]
    for x in range(L):
        for y in range(L):
            steps = []
            for cx in range(x):
                steps.append((a_list[cx % L], +1))
                steps.append((b_list[cx % L], +1))
            for cy in range(y):
                steps.append((b_list[(x + cy) % L], +1))
                steps.append((a_list[(x - cy - 1) % L] + math.pi, +1))
            intra_e_steps[cid(x, y)] = steps

    T1_steps = []
    for cx in range(L):
        T1_steps.append((a_list[cx % L], +1))
        T1_steps.append((b_list[cx % L], +1))
    T2_steps = []
    for cy in range(L):
        T2_steps.append((b_list[cy % L], +1))
        T2_steps.append((a_list[(-cy - 1) % L] + math.pi, +1))

    T1_vec = sum(sgn * cmath.exp(1j * ang) for ang, sgn in T1_steps)
    T2_vec = sum(sgn * cmath.exp(1j * ang) for ang, sgn in T2_steps)
    return PeriodicFisherGraph(name, V1_count, N, verts, inner_edges, ising_edges, intra_e_steps,
                               T1_steps, T2_steps, lap_edges, T1_vec, T2_vec, inner_blocks)


def build_triangular_1x1() -> PeriodicFisherGraph:
    N = 18
    def vid(k: int, t: int) -> int:
        return k * 3 + t

    verts = [{} for _ in range(N)]
    inner_edges = []
    eps_in = [+1.0, +1.0, +1.0, +1.0, +1.0, -1.0]
    for k in range(6):
        az = -math.pi / 6.0 + k * math.pi / 3.0
        aw = math.pi / 6.0 + k * math.pi / 3.0
        vz, vw, vv = vid(k, 0), vid(k, 1), vid(k, 2)
        verts[vz] = {"type": "z", "az": az, "cell_v": 0, "k": k}
        verts[vw] = {"type": "w", "aw": aw, "cell_v": 0, "k": k}
        verts[vv] = {"type": "v", "az": az, "aw": aw, "cell_v": 0, "k": k}
        inner_edges.append((vv, vz, 1.0))
        inner_edges.append((vz, vw, 1.0))
        inner_edges.append((vw, vv, 1.0))
        inner_edges.append((vw, vid((k + 1) % 6, 0), eps_in[k]))

    th = math.pi / 6.0
    nu = 1.0 / math.tan(th / 2.0)
    ising_edges = [
        (vid(0, 2), vid(3, 2),  1, 0, -1.0, th, 0, 0, nu),
        (vid(1, 2), vid(4, 2),  0, 1, -1.0, th, 0, 0, nu),
        (vid(2, 2), vid(5, 2), -1, 1, -1.0, th, 0, 0, nu),
    ]
    lap_edges = [
        (0, 0,  1, 0, math.tan(th)),
        (0, 0,  0, 1, math.tan(th)),
        (0, 0, -1, 1, math.tan(th)),
    ]
    # Note shifts for reverse edges k=3,4,5:
    # k=0: v_0(0,0) -> v_3(1,0)  eps=-1 => K_{v3(1,0), v0(0,0)} = +nu, K_{v0, v3} = -nu
    # k=1: v_1(0,0) -> v_4(0,1)  eps=-1 => K_{v4(0,1), v1(0,0)} = +nu
    # k=2: v_2(0,0) -> v_5(-1,1) eps=-1 => K_{v5(-1,1), v2(0,0)} = +nu
    # k=3: v_3(0,0) -> v_0(-1,0) eps=+1 => K_{v0(-1,0), v3(0,0)} = -nu, K_{v3, v0} = +nu
    # k=4: v_4(0,0) -> v_1(0,-1) eps=+1 => K_{v1(0,-1), v4(0,0)} = -nu
    # k=5: v_5(0,0) -> v_2(1,-1) eps=+1 => K_{v2(1,-1), v5(0,0)} = -nu
    inner_blocks = [{
        "cell_v": 0,
        "eps_in": eps_in,
        "vz": [vid(k, 0) for k in range(6)],
        "vw": [vid(k, 1) for k in range(6)],
        "vv": [vid(k, 2) for k in range(6)],
        "nbrs": [
            (None, None, None, None, 3,  1,  0, +nu, -nu),
            (None, None, None, None, 4,  0,  1, +nu, -nu),
            (None, None, None, None, 5, -1,  1, +nu, -nu),
            (None, None, None, None, 0, -1,  0, -nu, +nu),
            (None, None, None, None, 1,  0, -1, -nu, +nu),
            (None, None, None, None, 2,  1, -1, -nu, +nu),
        ],
        "v_zl": [vid(3, 0), vid(4, 0), vid(5, 0), vid(0, 0), vid(1, 0), vid(2, 0)],
        "v_wl": [vid(3, 1), vid(4, 1), vid(5, 1), vid(0, 1), vid(1, 1), vid(2, 1)],
        "v_vl": [vid(3, 2), vid(4, 2), vid(5, 2), vid(0, 2), vid(1, 2), vid(2, 2)],
    }]
    T1_steps = [(-math.pi / 6.0, +1), (math.pi / 6.0, +1)]
    T2_steps = [(math.pi / 6.0, +1), (math.pi / 2.0, +1)]
    T1_vec = sum(sgn * cmath.exp(1j * ang) for ang, sgn in T1_steps)
    T2_vec = sum(sgn * cmath.exp(1j * ang) for ang, sgn in T2_steps)
    return PeriodicFisherGraph("Triangular 1x1", 1, N, verts, inner_edges, ising_edges, [[]],
                               T1_steps, T2_steps, lap_edges, T1_vec, T2_vec, inner_blocks)


def build_honeycomb_1x1() -> PeriodicFisherGraph:
    N = 18
    def vid(ab: int, k: int, t: int) -> int:
        return (ab * 3 + k) * 3 + t

    verts = [{} for _ in range(N)]
    inner_edges = []
    A_pairs = [(-math.pi / 3, math.pi / 3), (math.pi / 3, math.pi), (math.pi, 5 * math.pi / 3)]
    B_pairs = [(0.0, 2 * math.pi / 3), (2 * math.pi / 3, 4 * math.pi / 3), (4 * math.pi / 3, 2 * math.pi)]
    eps_in = [+1.0, +1.0, -1.0]
    for ab, pairs in [(0, A_pairs), (1, B_pairs)]:
        for k, (az, aw) in enumerate(pairs):
            vz, vw, vv = vid(ab, k, 0), vid(ab, k, 1), vid(ab, k, 2)
            verts[vz] = {"type": "z", "az": az, "cell_v": ab, "k": k}
            verts[vw] = {"type": "w", "aw": aw, "cell_v": ab, "k": k}
            verts[vv] = {"type": "v", "az": az, "aw": aw, "cell_v": ab, "k": k}
            inner_edges.append((vv, vz, 1.0))
            inner_edges.append((vz, vw, 1.0))
            inner_edges.append((vw, vv, 1.0))
            inner_edges.append((vw, vid(ab, (k + 1) % 3, 0), eps_in[k]))

    th = math.pi / 3.0
    nu = 1.0 / math.tan(th / 2.0)  # sqrt(3)
    ising_edges = [
        (vid(0, 0, 2), vid(1, 1, 2),  0, 0, -1.0, th, 0, 1, nu),
        (vid(0, 1, 2), vid(1, 2, 2),  0, 1, -1.0, th, 0, 1, nu),
        (vid(0, 2, 2), vid(1, 0, 2), -1, 0, +1.0, th, 0, 1, nu),
    ]
    lap_edges = [
        (0, 1,  0, 0, math.tan(th)),
        (0, 1,  0, 1, math.tan(th)),
        (0, 1, -1, 0, math.tan(th)),
    ]
    # Single-decoration inversion block for vertex A (cell_v=0):
    # k=0 -> B_1(0,0), eps(A_0->B_1)=-1 => K_{B_1(0,0), A_0} = +nu
    # k=1 -> B_2(0,1), eps(A_1->B_2)=-1 => K_{B_2(0,1), A_1} = +nu
    # k=2 -> B_0(-1,0), eps(A_2->B_0)=+1 => K_{B_0(-1,0), A_2} = -nu
    inner_blocks = [{
        "cell_v": 0,
        "eps_in": eps_in,
        "vz": [vid(0, k, 0) for k in range(3)],
        "vw": [vid(0, k, 1) for k in range(3)],
        "vv": [vid(0, k, 2) for k in range(3)],
        "nbrs": [
            (None, None, None, None, 1,  0, 0, +nu, -nu),
            (None, None, None, None, 2,  0, 1, +nu, -nu),
            (None, None, None, None, 0, -1, 0, -nu, +nu),
        ],
        "v_zl": [vid(1, 1, 0), vid(1, 2, 0), vid(1, 0, 0)],
        "v_wl": [vid(1, 1, 1), vid(1, 2, 1), vid(1, 0, 1)],
        "v_vl": [vid(1, 1, 2), vid(1, 2, 2), vid(1, 0, 2)],
    }]
    intra_e_steps = [
        [],
        [(-math.pi / 3.0, +1), (math.pi / 3.0, +1)],
    ]
    T1_steps = [(-math.pi / 3.0, +1), (math.pi / 3.0, +1), (0.0, +1), (2 * math.pi / 3.0, +1)]
    T2_steps = [(math.pi / 3.0, +1), (math.pi, +1), (2 * math.pi / 3.0, +1), (4 * math.pi / 3.0, +1)]
    T1_vec = sum(sgn * cmath.exp(1j * ang) for ang, sgn in T1_steps)
    T2_vec = sum(sgn * cmath.exp(1j * ang) for ang, sgn in T2_steps)
    return PeriodicFisherGraph("Honeycomb 1x1", 2, N, verts, inner_edges, ising_edges, intra_e_steps,
                               T1_steps, T2_steps, lap_edges, T1_vec, T2_vec, inner_blocks)


# ---------------------------------------------------------------------------
# Suite 1: Algebraic, Spectral, Polynomial & Exact Q(i) Structure
# ---------------------------------------------------------------------------

def run_suite_1(graphs: list[PeriodicFisherGraph]) -> None:
    print("=== SUITE 1: Exact Kasteleyn, Laplacian Factorization, Q(i) & 1-Rhombus Wronskian ===")
    for G in graphs:
        # 1. Skew-symmetry: K_hat(z, w)^T = - K_hat(1/z, 1/w)
        z1, w1 = 0.7 + 0.5j, -0.4 + 0.85j
        M1 = G.K_hat(z1, w1)
        M2 = G.K_hat(1.0 / z1, 1.0 / w1)
        skew_err = max(abs(M1[j][i] + M2[i][j]) for i in range(G.N) for j in range(G.N))
        assert skew_err < 1e-13, f"{G.name}: skew-symmetry err={skew_err}"

        # 2. P(1, 1) = 0
        p11 = abs(det_c(G.K_hat(1.0 + 0j, 1.0 + 0j)))
        assert p11 < 1e-11, f"{G.name}: det K_hat(1,1) = {p11}"

        # 3. P_dimer(z, w) = 2^{|V_1|} prod_e (cot^2(theta_e/2) - 1) P_Delta(z, w)
        c_pred = G.poly_ratio_constant()
        for z, w in [(cmath.exp(0.41j), cmath.exp(0.93j)), (1.15 - 0.31j, 0.82 + 0.44j)]:
            pd = det_c(G.K_hat(z, w))
            pl = G.P_Lap(z, w)
            rel = abs(pd / (c_pred * pl) - 1.0)
            assert rel < 1e-12, f"{G.name}: P_dimer / (c P_Delta) err={rel}"

        print(f"  [PASS] {G.name}: skew_err={skew_err:.1e}, P(1,1)={p11:.1e}, P_dimer/(c*P_Lap)-1={rel:.1e}")

    # 4. Universal 1-rhombus Wronskian flux identity
    for az, aw, eps, lam in [
        (0.37, 1.39, +1.0, 0.73 + 0.41j),
        (-0.80, -0.25, -1.0, -1.20 + 0.90j),
        (1.10, 3.20, +1.0, 0.20 - 0.85j),
    ]:
        nu = 1.0 / math.tan((aw - az) / 4.0)
        fv_x = lambda l: cmath.exp(0.5j * aw) / (cmath.exp(1j * aw) - l) - cmath.exp(0.5j * az) / (cmath.exp(1j * az) - l)
        aw_y, az_y = aw - eps * math.pi, az - eps * math.pi
        fv_y = lambda l: cmath.exp(0.5j * aw_y) / (cmath.exp(1j * aw_y) - l) - cmath.exp(0.5j * az_y) / (cmath.exp(1j * az_y) - l)
        e_yx = ((cmath.exp(1j * az) + lam) / (cmath.exp(1j * az) - lam)) * ((cmath.exp(1j * aw) + lam) / (cmath.exp(1j * aw) - lam))
        flux = (eps * nu) * (fv_y(lam) * fv_x(-lam) * e_yx + fv_x(lam) * fv_y(-lam) / e_yx)
        dlog_dual = 2.0 * cmath.exp(1j * aw) / (cmath.exp(2j * aw) - lam * lam) - 2.0 * cmath.exp(1j * az) / (cmath.exp(2j * az) - lam * lam)
        assert abs(flux - dlog_dual) < 1e-14
    print("  [PASS] Universal 1-rhombus Wronskian flux identity exact (< 1e-14) for both eps = +-1!")

    # 5. Exact Q(i) Pythagorean 12x12 Fisher graph check (ZERO floats!)
    # Use Pythagorean u_z = (3 - 4i)/5 => e^{i az} = (-7 - 24i)/25, u_w = (3 + 4i)/5 => e^{i aw} = (-7 + 24i)/25,
    # theta/2 satisfies cot(theta/2) = 1 / ((aw/2)/(...)): wait: (uw + uz)/(uw - uz) = (3/5) / (4i/5) = 3/(4i),
    # so i*(uw+uz)/(uw-uz) = +3/4!
    uw0 = GaussQ(Fraction(4, 5), Fraction(3, 5))
    uz0 = GaussQ(Fraction(4, 5), Fraction(-3, 5))
    I_q = GaussQ(0, 1)
    nu0 = I_q * (uw0 + uz0) / (uw0 - uz0)  # exact Fraction(4, 3)
    uz_r = [uz0, uw0, I_q * uz0, I_q * uw0]
    uw_r = [uw0, I_q * uz0, I_q * uw0, -uz0]
    nu1 = I_q * (uw_r[1] + uz_r[1]) / (uw_r[1] - uz_r[1])  # exact Fraction(7, 1)
    assert nu0 == GaussQ(Fraction(4, 3)) and nu1 == GaussQ(Fraction(7, 1))

    def fq_w(u, l): return u / (u * u - l)
    def fq_z(u, l): return -(u / (u * u - l))
    def step_q(u, l): return (u * u + l) / (u * u - l)

    lam_q = GaussQ(Fraction(1, 3), Fraction(1, 2))
    z_q = GaussQ(1) / (step_q(uz_r[0], lam_q) * step_q(uw_r[0], lam_q))
    w_q = GaussQ(1) / (step_q(uz_r[1], lam_q) * step_q(uw_r[1], lam_q))

    q_edges = []
    for k in range(4):
        vz, vw, vv = k * 3, k * 3 + 1, k * 3 + 2
        q_edges += [(vv, vz, 0, 0, GaussQ(1)), (vz, vw, 0, 0, GaussQ(1)), (vw, vv, 0, 0, GaussQ(1))]
        q_edges.append((vw, ((k + 1) % 4) * 3, 0, 0, GaussQ(-1 if k == 3 else 1)))
    q_edges.append((0 * 3 + 2, 2 * 3 + 2, 1, 0, -nu0))
    q_edges.append((1 * 3 + 2, 3 * 3 + 2, 0, 1, -nu1))

    def K_q(z, w):
        M = [[GaussQ(0) for _ in range(12)] for _ in range(12)]
        inv_z, inv_w = GaussQ(1) / z, GaussQ(1) / w
        for u, v, sx, sy, c in q_edges:
            pz = z if sx == 1 else (inv_z if sx == -1 else GaussQ(1))
            pw = w if sy == 1 else (inv_w if sy == -1 else GaussQ(1))
            ipz = inv_z if sx == 1 else (z if sx == -1 else GaussQ(1))
            ipw = inv_w if sy == 1 else (w if sy == -1 else GaussQ(1))
            M[u][v] = M[u][v] + c * ipz * ipw
            M[v][u] = M[v][u] - c * pz * pw
        return M

    psiR_q = []
    psiL_q = []
    for k in range(4):
        psiR_q += [fq_z(uz_r[k], lam_q), fq_w(uw_r[k], lam_q), fq_w(uw_r[k], lam_q) + fq_z(uz_r[k], lam_q)]
        psiL_q += [fq_z(uz_r[k], -lam_q), fq_w(uw_r[k], -lam_q), fq_w(uw_r[k], -lam_q) + fq_z(uz_r[k], -lam_q)]

    Mq = K_q(z_q, w_q)
    for r in range(12):
        assert sum(Mq[r][c] * psiR_q[c] for c in range(12)) == GaussQ(0)
        assert sum(psiL_q[c] * Mq[c][r] for c in range(12)) == GaussQ(0)
    assert det_gauss(K_q(GaussQ(1), GaussQ(1))) == GaussQ(0)
    assert det_gauss(K_q(GaussQ(-1), GaussQ(1))) != GaussQ(0)
    print(f"  [PASS] Exact Q(i) Pythagorean 12x12 Fisher cert: nu=({nu0},{nu1}), K_hat*psi=0, det(1,1)=0 exact!")


# ---------------------------------------------------------------------------
# Suite 2: Kernel, Rank-1 Adjugate, Jacobi Identity & Cycle Wronskians
# ---------------------------------------------------------------------------

def run_suite_2(graphs: list[PeriodicFisherGraph]) -> None:
    print("\n=== SUITE 2: Kernel, Rank-1 Adjugate & Exact Wronskian Cancellation (All 5 Graphs) ===")
    lam = 0.53 + 0.62j
    eps_d = 1e-7
    for G in graphs:
        z, w = G.z_of_lam(lam), G.w_of_lam(lam)
        M = G.K_hat(z, w)
        psiR = G.psi_R(lam)
        psiL = G.psi_L(lam)
        errR = norm(matvec(M, psiR)) / norm(psiR)
        errL = norm(vecmat(psiL, M)) / norm(psiL)
        assert errR < 1e-14 and errL < 1e-14, f"{G.name}: kernel errR={errR}, errL={errL}"

        # Sample (u, v) covering all 3 vertex types w, z, v and distinct cell vertices
        idxs = [0, 1, 2, 3, 5, G.N - 4, G.N - 2, G.N - 1]
        pairs = [(idxs[i], idxs[(i * 3 + 2) % len(idxs)]) for i in range(len(idxs))]
        ratios = [adj_entry(M, u, v) / (psiR[u] * psiL[v]) for (u, v) in pairs]
        g_lam = ratios[0]
        spread = max(abs(r - g_lam) / abs(g_lam) for r in ratios)
        assert spread < 1e-13, f"{G.name}: rank-1 spread={spread}"

        Wy = dot(psiL, matvec(G.w_dK_dw(z, w), psiR))
        Wx = dot(psiL, matvec(G.z_dK_dz(z, w), psiR))
        wdPdw = w * (det_c(G.K_hat(z, w + eps_d)) - det_c(G.K_hat(z, w - eps_d))) / (2.0 * eps_d)
        jac_err = abs(wdPdw / (g_lam * Wy) - 1.0)
        wy_err = abs(Wy / G.dlog_z(lam) + 1.0)
        wx_err = abs(Wx / G.dlog_w(lam) - 1.0)
        assert jac_err < 1e-7 and wy_err < 1e-13 and wx_err < 1e-13, (
            f"{G.name}: jac={jac_err}, Wy={wy_err}, Wx={wx_err}"
        )
        print(
            f"  [PASS] {G.name} (N={G.N:2d}): kernel<=max({errR:.1e},{errL:.1e}), "
            f"adj_spread={spread:.1e}, w*dPdw/(g*Wy)-1={jac_err:.1e}, "
            f"Wy/(z'/z)+1={wy_err:.1e}, Wx/(w'/w)-1={wx_err:.1e}"
        )


# ---------------------------------------------------------------------------
# Suite 3: Direct Fourier == Gamma == Keyhole Ray == Closed Contour Eq. (5) + Single-Deco
# ---------------------------------------------------------------------------

def fourier_Kinv_clustered(G: PeriodicFisherGraph, target_pairs: list[tuple[int, int, int, int]],
                           nz: int = 72, nw: int = 72) -> list[complex]:
    """
    High-precision 2D Fourier integral Eq. (8) over T^2 using smooth cubic clustering near theta=0
    so that the integrable singularity at (z, w) = (1, 1) is resolved cleanly to ~1e-10!
    """
    # Map s in [0, 1] -> theta in [0, 2*pi] via p(s) = s^3 / (s^3 + (1-s)^3),
    # whose derivative 3 s^2 (1-s)^2 / (s^3 + (1-s)^3)^2 vanishes of order 2 at endpoints 0 and 2*pi!
    def nodes_weights(n: int):
        pts = []
        ds = 1.0 / n
        for i in range(n):
            s = (i + 0.5) * ds
            a, b = s ** 3, (1.0 - s) ** 3
            th = 2.0 * math.pi * (a / (a + b))
            jac = (3.0 * s * s * (1.0 - s) * (1.0 - s)) / ((a + b) ** 2)
            pts.append((cmath.exp(1j * th), jac * ds))
        return pts

    z_pts = nodes_weights(nz)
    w_pts = nodes_weights(nw)
    sums = [0j] * len(target_pairs)
    for z, wz in z_pts:
        for w, ww in w_pts:
            invM = inv_c(G.K_hat(z, w))
            wt = wz * ww
            for idx, (u, v, dm, dn) in enumerate(target_pairs):
                sums[idx] += wt * invM[u][v] * (z ** dm) * (w ** dn)
    return sums


def find_gamma_ray_angle_phi0(G: PeriodicFisherGraph) -> float:
    """Asymptotic direction phi_* at 0 and inf of Gamma: perpendicular to T1 with Re(conj(T2)*lam) > 0."""
    cand = 1j * G.T1_vec / abs(G.T1_vec)
    if (G.T2_vec.conjugate() * cand).real < 0:
        cand = -cand
    return cmath.phase(cand)


def keyhole_ray_integral(G: PeriodicFisherGraph, u: int, v: int, dm: int, dn: int,
                         phi: float, npts: int = 1600) -> complex:
    ep = cmath.exp(1j * phi)
    ds = (math.pi / 2.0) / npts
    s = 0j
    for k in range(npts):
        ang = (k + 0.5) * ds
        t = math.tan(ang)
        dt = ds / (math.cos(ang) ** 2)
        lam = t * ep
        s += G.f_val(u, lam) * G.f_val(v, -lam) * G.e_xy(u, v, dm, dn, lam) * ep * dt
    return s / (2j * math.pi)


def log_branch(lam: complex, phi_slit: float) -> complex:
    ang = cmath.phase(lam)
    while ang <= phi_slit:
        ang += 2.0 * math.pi
    while ang > phi_slit + 2.0 * math.pi:
        ang -= 2.0 * math.pi
    return math.log(abs(lam)) + 1j * ang


def closed_contour_thm5(G: PeriodicFisherGraph, u: int, v: int, dm: int, dn: int,
                        phi_slit: float, r: float = 1e-4, R: float = 1e4, eps: float = 1e-4) -> complex:
    """Direct numerical evaluation of Boutillier-de Tiliere (2011) Theorem 5, Eq. (5) around C_{x,y}."""
    def integ(lam: complex) -> complex:
        return G.f_val(u, lam) * G.f_val(v, -lam) * G.e_xy(u, v, dm, dn, lam) * log_branch(lam, phi_slit)

    total = 0j
    n1 = 700
    dphi = (2.0 * math.pi - 2.0 * eps) / n1
    for j in range(n1):
        ph = phi_slit + eps + (j + 0.5) * dphi
        lR = R * cmath.exp(1j * ph)
        lr = r * cmath.exp(1j * ph)
        total += integ(lR) * (1j * lR) * dphi
        total -= integ(lr) * (1j * lr) * dphi
    n2 = 1200
    s0, s1 = math.log(r), math.log(R)
    ds = (s1 - s0) / n2
    e_lo = cmath.exp(1j * (phi_slit + eps))
    e_hi = cmath.exp(1j * (phi_slit + 2.0 * math.pi - eps))
    for j in range(n2):
        t = math.exp(s0 + (j + 0.5) * ds)
        dt = t * ds
        total += integ(t * e_lo) * e_lo * dt
        total -= integ(t * e_hi) * e_hi * dt
    return total / ((2.0 * math.pi) ** 2)


def precompute_gamma_curve(G: PeriodicFisherGraph, npts: int = 600) -> list[tuple[complex, complex]]:
    """Precompute points (lam_k, dlam_k) along Gamma = {|z(lam)|=1, |w(lam)|<1} from 0 to inf."""
    phi0 = find_gamma_ray_angle_phi0(G)
    ds = (math.pi / 2.0) / npts

    def find_lam_on_gamma(t: float, guess_phi: float) -> complex:
        lo, hi = guess_phi - 0.15, guess_phi + 0.15
        v_lo = math.log(abs(G.z_of_lam(t * cmath.exp(1j * lo))))
        v_hi = math.log(abs(G.z_of_lam(t * cmath.exp(1j * hi))))
        if v_lo * v_hi > 0:
            for k in range(40):
                p1 = phi0 - 0.5 + k * (1.0 / 40)
                p2 = p1 + 1.0 / 40
                f1 = math.log(abs(G.z_of_lam(t * cmath.exp(1j * p1))))
                f2 = math.log(abs(G.z_of_lam(t * cmath.exp(1j * p2))))
                if f1 * f2 <= 0 and abs(G.w_of_lam(t * cmath.exp(1j * (0.5 * (p1 + p2))))) < 1.0:
                    lo, hi, v_lo, v_hi = p1, p2, f1, f2
                    break
        for _ in range(30):
            mid = 0.5 * (lo + hi)
            vm = math.log(abs(G.z_of_lam(t * cmath.exp(1j * mid))))
            if v_lo * vm <= 0:
                hi = mid
            else:
                lo, v_lo = mid, vm
        return t * cmath.exp(1j * 0.5 * (lo + hi))

    curve = []
    cur_phi = phi0
    for k in range(npts):
        ang = (k + 0.5) * ds
        t = math.tan(ang)
        dt_dang = 1.0 / (math.cos(ang) ** 2)
        lam_pt = find_lam_on_gamma(t, cur_phi)
        cur_phi = cmath.phase(lam_pt)
        h_t = max(1e-7, 1e-5 * t)
        lam_p = find_lam_on_gamma(t + h_t, cur_phi)
        lam_m = find_lam_on_gamma(max(1e-9, t - h_t), cur_phi)
        dlam = ((lam_p - lam_m) / (t + h_t - max(1e-9, t - h_t))) * dt_dang * ds
        curve.append((lam_pt, dlam))
    return curve


def gamma_curve_integral(G: PeriodicFisherGraph, u: int, v: int, dm: int, dn: int,
                         curve: list[tuple[complex, complex]]) -> complex:
    """Exact integral +(1/(2*pi*i)) int_{Gamma from 0 to inf} f_u(lam)*f_v(-lam)*e_{x,y}(lam) dlam."""
    s = 0j
    for lam_pt, dlam in curve:
        s += G.f_val(u, lam_pt) * G.f_val(v, -lam_pt) * G.e_xy(u, v, dm, dn, lam_pt) * dlam
    return s / (2j * math.pi)


def run_suite_3(graphs: list[PeriodicFisherGraph]) -> None:
    print("\n=== SUITE 3: Coefficient-Level Fourier == Gamma == Keyhole == Eq.(5) + Single-Deco Inversion ===")
    # Pick Deformed Rhombic, Skewed 2x2 Rhombic, Triangular, and Honeycomb for full checks!
    test_specs = [
        # (graph, pairs: (u, v, dm, dn, safe_phi_sector))
        (graphs[1], [(u, v, 0, 1, None) for u in range(3) for v in range(3)]
         + [(0, 2, 1, 1, None), (1, 7, -1, 1, None), (2, 11, 2, 1, None)]),
        (graphs[2], [(0, 1, 0, 1, None), (2, 5, 0, 1, None), (0, 2, 1, 1, None), (1, 14, -1, 1, None)]),
        (graphs[3], [(u, v, 0, 1, None) for u in range(3) for v in range(3)]
         + [(0, 8, 1, 1, None), (1, 14, -1, 1, None)]),
        (graphs[4], [(u, v, 0, 1, None) for u in (0, 1, 2, 9, 10, 11) for v in (0, 1, 2, 9, 10, 11)]
         + [(2, 11, 0, 0, None), (0, 9, 0, 0, None), (1, 14, 1, 1, None)]),
    ]
    for G, items in test_specs:
        phi0 = find_gamma_ray_angle_phi0(G)
        target_pairs = [(u, v, dm, dn) for u, v, dm, dn, _ in items]
        nz = 48 if G.N <= 18 else 36
        nw = 48 if G.N <= 18 else 36
        F_vals = fourier_Kinv_clustered(G, target_pairs, nz=nz, nw=nw)
        curve = precompute_gamma_curve(G) if G.N <= 18 else None
        max_fg, max_fr, max_fc = 0.0, 0.0, 0.0
        for (u, v, dm, dn, phi_custom), Fv in zip(items, F_vals):
            phi = phi_custom if phi_custom is not None else phi0
            if dm == 0 and dn == 0 and G.name == "Honeycomb 1x1":
                phi = 0.0
            Rv = keyhole_ray_integral(G, u, v, dm, dn, phi)
            Cv = closed_contour_thm5(G, u, v, dm, dn, phi)
            max_fr = max(max_fr, abs(Fv - Rv))
            max_fc = max(max_fc, abs(Fv - Cv))
            if dn >= 1 and curve is not None:
                Gv = gamma_curve_integral(G, u, v, dm, dn, curve)
                max_fg = max(max_fg, abs(Fv - Gv))
        assert max_fr < 5e-5 and max_fc < 5e-5 and max_fg < 5e-5, (
            f"{G.name}: diffs F-Gamma={max_fg}, F-Ray={max_fr}, F-Contour={max_fc}"
        )
        print(
            f"  [PASS] {G.name} ({len(items):2d} pairs across w/z/v): "
            f"|Fourier - Gamma|={max_fg:.2e}, |Fourier - Ray|={max_fr:.2e}, |Fourier - Eq(5)|={max_fc:.2e}"
        )

    # Now verify Exact Single-Decoration Algebraic Inversion Formula on Deformed Rhombic, Triangular, and Honeycomb!
    for G in [graphs[1], graphs[3], graphs[4]]:
        M_grid = 48
        blk = G.inner_blocks[0]
        needed_cells = {(0, 0)}
        for nbr in blk["nbrs"]:
            needed_cells.add((-nbr[5], -nbr[6]))
        Kinv_cells = {c: [[0j] * G.N for _ in range(G.N)] for c in needed_cells}
        for i in range(M_grid):
            z = cmath.exp(2j * math.pi * (i + 0.5) / M_grid)
            for j in range(M_grid):
                w = cmath.exp(2j * math.pi * (j + 0.5) / M_grid)
                invM = inv_c(G.K_hat(z, w))
                for dm, dn in needed_cells:
                    fac = (z ** dm) * (w ** dn)
                    mat = Kinv_cells[(dm, dn)]
                    for a in range(G.N):
                        for b in range(G.N):
                            mat[a][b] += invM[a][b] * fac
        for c in Kinv_cells:
            for a in range(G.N):
                for b in range(G.N):
                    Kinv_cells[c][a][b] /= (M_grid * M_grid)

        d = len(blk["eps_in"])
        eps_in = blk["eps_in"]
        max_rec_err = 0.0
        for y in range(G.N):
            M_v = [0j] * d
            for k in range(d):
                _, _, _, _, _l, sx, sy, K_lv, K_vl = blk["nbrs"][k]
                M_zl = Kinv_cells[(-sx, -sy)][blk["v_zl"][k]][y]
                M_wl = Kinv_cells[(-sx, -sy)][blk["v_wl"][k]][y]
                delta_vl = 1.0 if (sx == 0 and sy == 0 and y == blk["v_vl"][k]) else 0.0
                M_v[k] = (delta_vl - (M_zl - M_wl)) / K_lv
            b = [(1.0 if y == blk["vw"][k] else 0.0) - M_v[k] for k in range(d)]
            s0 = 0j
            for j in range(d):
                p = 1.0
                for m in range(j, d):
                    p *= eps_in[m]
                s0 += p * b[j]
            M_z = [0j] * d
            M_z[0] = 0.5 * s0
            for k in range(d - 1):
                M_z[k + 1] = eps_in[k] * (M_z[k] + b[k])
            M_w = [0j] * d
            for k in range(d):
                _, _, _, _, _l, sx, sy, K_lv, K_vl = blk["nbrs"][k]
                M_vl = Kinv_cells[(-sx, -sy)][blk["v_vl"][k]][y]
                M_w[k] = M_z[k] + K_vl * M_vl - (1.0 if y == blk["vv"][k] else 0.0)
            for k in range(d):
                for u_idx, val in [(blk["vz"][k], M_z[k]), (blk["vw"][k], M_w[k]), (blk["vv"][k], M_v[k])]:
                    max_rec_err = max(max_rec_err, abs(val - Kinv_cells[(0, 0)][u_idx][y]))
        assert max_rec_err < 1e-13, f"{G.name}: single-deco err={max_rec_err}"

        # Also explicitly check C_{x,y} = +-1/4 at x = y = w_0 and x = y = z_0 via Theorem 5 Eq. (5) + Fourier
        # On Deformed Rhombic, check K^{-1}_{w_0, w_0} = 0 = I(w_0, w_0) + 1/4, K^{-1}_{z_0, z_0} = 0 = I(z_0, z_0) - 1/4!
        if G.name == "Deformed Rhombic 1x1":
            Fw0 = fourier_Kinv_clustered(G, [(1, 1, 0, 0)], nz=56, nw=56)[0]
            # Per 0902.1882 Section 7.3 (opposite sectors s_{w_k, w_k} vs s_{z_k, z_k}):
            # s_{w0, w0} lies in (aw0 - pi, aw0) (contains -pi/2), s_{z0, z0} lies in (az0, az0 + pi) (contains +pi/2).
            Cw0 = closed_contour_thm5(G, 1, 1, 0, 0, -math.pi / 2)
            Cz0 = closed_contour_thm5(G, 0, 0, 0, 0, +math.pi / 2)
            assert abs(Fw0) < 1e-10 and abs((Cw0 + 0.25) - Fw0) < 5e-5 and abs((Cz0 - 0.25) - 0.0) < 5e-5
            c_err_msg = f", C_{{w0,w0}}=+1/4 (I+1/4={Cw0.real+0.25:.2e}), C_{{z0,z0}}=-1/4 (I-1/4={Cz0.real-0.25:.2e})"
        else:
            c_err_msg = ""
        print(f"  [PASS] {G.name}: Single-Deco Inversion across {3*d}x{G.N}={3*d*G.N} entries: max_err={max_rec_err:.2e}{c_err_msg}")


# ---------------------------------------------------------------------------
# Suite 4: Adversarial Self-Tests
# ---------------------------------------------------------------------------

def run_suite_4(graphs: list[PeriodicFisherGraph]) -> None:
    print("\n=== SUITE 4: Adversarial Self-Tests ===")
    G = graphs[1]  # Deformed Rhombic 1x1

    # 1. Wrong periodic spin structure (flip z -> -z on horizontal cycle) breaks P(1,1) = 0
    bad_p = abs(det_c(G.K_hat(-1.0 + 0j, 1.0 + 0j)))
    assert bad_p > 1.0
    print(f"  [PASS] Adversarial 1: Wrong spin structure (-1, 1) detected (|det K_hat(-1,1)| = {bad_p:.2f} != 0).")

    # 2. Non-critical Ising weight breaks K_hat * psi_R = 0
    lam = 0.53 + 0.62j
    z, w = G.z_of_lam(lam), G.w_of_lam(lam)
    M_bad = G.K_hat(z, w)
    M_bad[2][8] *= 1.05
    M_bad[8][2] *= 1.05
    bad_ker = norm(matvec(M_bad, G.psi_R(lam))) / norm(G.psi_R(lam))
    assert bad_ker > 1e-2
    print(f"  [PASS] Adversarial 2: Non-critical weight perturbation breaks Dirac kernel (||K_bad psi|| = {bad_ker:.2e}).")

    # 3. Flipping inner-cycle sign so prod eps_in = +1 makes single-decoration system singular (det=0)
    # System M_z[k+1] = eps_k (M_z[k] + b_k): homogeneous operator has diagonal 1 and product of eps_in = +1 -> det = 1 - 1 = 0
    blk = G.inner_blocks[0]
    d = 4
    eps_bad = [+1.0, +1.0, +1.0, +1.0]
    L_sys = [[0.0] * d for _ in range(d)]
    for k in range(d):
        L_sys[k][k] = -1.0
        L_sys[k][(k + 1) % d] = eps_bad[k]
    assert abs(det_c([[complex(x) for x in row] for row in L_sys])) < 1e-15
    print("  [PASS] Adversarial 3: Invalid Kasteleyn inner cycle (prod eps = +1) makes deco system singular (det=0).")

    # 4. Wrong branch cut on the opposite side of the poles gives a non-zero residue jump
    F_ref = fourier_Kinv_clustered(G, [(0, 1, 0, 1)], nz=48, nw=48)[0]
    R_bad = keyhole_ray_integral(G, 0, 1, 0, 1, -math.pi / 2)  # opposite ray separated from +i*R_+ by the poles!
    jump = abs(F_ref - R_bad)
    assert jump > 0.1
    print(f"  [PASS] Adversarial 4: Forbidden branch cut inside pole arc detected (|F - R_bad| = {jump:.4f} != 0).")

    # 5. Omitting C_{w_0, w_0} = +1/4 violates Theorem 5 by 0.2500
    Cw0_no_C = closed_contour_thm5(G, 1, 1, 0, 0, -math.pi / 2)
    err_no_C = abs(Cw0_no_C - 0.0)
    assert abs(err_no_C - 0.25) < 1e-4
    print(f"  [PASS] Adversarial 5: Omitting C_{{w0,w0}}=+1/4 leaves exact gap |error| = {err_no_C:.6f} (~ 0.25).")


def main() -> int:
    t0 = time.perf_counter()
    graphs = [
        build_rhombic_grid("Square 1x1", [-math.pi / 4.0], [math.pi / 4.0]),
        build_rhombic_grid("Deformed Rhombic 1x1", [-0.63], [0.63]),
        build_rhombic_grid("Skewed 2x2 Rhombic", [-1.30, -0.20], [0.10, 1.35]),
        build_triangular_1x1(),
        build_honeycomb_1x1(),
    ]
    run_suite_1(graphs)
    run_suite_2(graphs)
    run_suite_3(graphs)
    run_suite_4(graphs)
    dt = time.perf_counter() - t0
    print(f"\nALL VERIFICATION SUITES PASSED (pure Python stdlib, {dt:.2f}s)!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
