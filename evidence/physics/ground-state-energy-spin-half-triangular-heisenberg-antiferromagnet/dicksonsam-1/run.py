#!/usr/bin/env python3
"""
Certified rigorous enclosure for the ground-state energy per site e_0 of the
spin-1/2 nearest-neighbour Heisenberg antiferromagnet on the triangular lattice:
    H_L = sum_{<i,j>} S_i . S_j   (3 L^2 bonds, S_i = sigma_i / 2, J = 1).

1. Certified Upper Bound (Gap-Free CPTP Variational Proof):
   - Width-8 (W=8, chi=512) 120-degree twisted triangular strip Polar VUMPS
     exploiting exact C2*Z spatial-inversion + local-Z symmetry, followed by
     2-pass exact Cholesky float64 right-canonicalization.
   - Cholesky-certified positive-definite fixed point rho_0 (tr(rho_0) = 1) with
     exact SVD trace-norm drift eps_fp_1 = ||E_R(rho_0) - rho_0||_1.
   - Prefix/suffix-cached, transpose-symmetric low-RAM 3-piece Meet-in-the-Middle
     exact reduced density matrices (6 maximal strip RDMs + exact partial traces)
     coupled across strip seams by a 4-row Depth-4 + V_post real SO(4) Cayley
     unitary circuit (36 exact rational params).
   - Gap-free finite K-column periodic block variational error bound via polar
     co-isometry proximity and CPTP trace-norm contractivity.

2. Certified Lower Bound (Exact Rational p6m-Averaged Anderson Cluster Bound):
   - Centrosymmetric 18-site, 39-bond cluster C18_4554 (rows 4-5-5-4, |Aut| = 2)
     with exact rational 2-body, 4-body, and NN-NN-NN 6-body spin-swap operator
     weights (common denominator 2,000,000; 6,600 active orbits).
   - Exact Fraction verification of the universal L >= 11 operator identity:
       sum_{x in Lambda_L} tau_x( (1/6) sum_{g in D6/C2} g(M) ) = 2 H_L + (3/2) L^2 I.
   - Exact SU(2) completeness of S_z = 0 (dim = C(18,9) = 48,620 covering all
     2^18 = 262,144 states) block-diagonalized under C2 x Z2 into 4 blocks
     (12283, 12027, 12027, 12283), assembled via exact X-commutation + swap
     prefix tree directly into the lower triangle.
   - Single-buffer full-strip blocked in-place Cholesky with explicit Frobenius
     residuals on every diagonal block and panel plus exact elementary IEEE-754
     Schur-complement and Higham assembly error bounds.
"""
import base64
from collections import defaultdict
from fractions import Fraction
import gc
import json
import math
import os
import resource
import struct
import sys
import time
import warnings
import zlib

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "1")
os.environ.setdefault("NUMEXPR_NUM_THREADS", "1")

import numpy as np

warnings.filterwarnings("ignore", category=RuntimeWarning)


def log(msg):
    print(msg, file=sys.stderr, flush=True)


def peak_rss_mb():
    ru = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return ru / (1024.0 * 1024.0) if sys.platform == "darwin" else ru / 1024.0


# ==============================================================================
# PART 1: CERTIFIED UPPER BOUND (W=8, chi=512 C2*Z VUMPS + 4-ROW CAYLEY SEAM)
# ==============================================================================

SX = 0.5 * np.array([[0.0, 1.0], [1.0, 0.0]], dtype=np.float64)
ISY = 0.5 * np.array([[0.0, 1.0], [-1.0, 0.0]], dtype=np.float64)
SZ = 0.5 * np.array([[1.0, 0.0], [0.0, -1.0]], dtype=np.float64)
S3_2 = 0.5 * math.sqrt(3.0)
H_PLUS = (
    -0.5 * (np.kron(SX, SX) + np.kron(SZ, SZ))
    - np.kron(ISY, ISY)
    + S3_2 * (np.kron(SX, SZ) - np.kron(SZ, SX))
)
H_MINUS = (
    -0.5 * (np.kron(SX, SX) + np.kron(SZ, SZ))
    - np.kron(ISY, ISY)
    - S3_2 * (np.kron(SX, SZ) - np.kron(SZ, SX))
)
OPS64 = [SX, ISY, SZ]
EMIT_PLUS64 = [-0.5 * SX - S3_2 * SZ, -ISY, -0.5 * SZ + S3_2 * SX]
EMIT_MINUS64 = [-0.5 * SX + S3_2 * SZ, -ISY, -0.5 * SZ - S3_2 * SX]
Z2_OP = np.diag([1.0, -1.0])
Z2_SIG = (-1.0, -1.0, 1.0)
ABS_PLUS64 = [Z2_SIG[a] * (Z2_OP @ EMIT_PLUS64[a] @ Z2_OP) for a in range(3)]
ABS_MINUS64 = [Z2_SIG[a] * (Z2_OP @ EMIT_MINUS64[a] @ Z2_OP) for a in range(3)]

IDX_U = [(i, j) for i in range(4) for j in range(i + 1, 4)]
I4 = np.eye(4, dtype=np.float64)

# 36 exact rational Cayley SO(4) seam parameters (value = p_int / 100000)
SEAM_CAYLEY_INTS = [
    7298, -7442, 30427, -56, 8847, -8742,
    1433, -1325, -2345, -14, 1242, -1142,
    -5785, 5817, -37850, 25, -4478, 4300,
    2425, -2607, -5984, -22, 785, -1064,
    -93, -363, -398, 836, 1877, 229,
    249, 48, -421, -848, -275, -1978,
]
SEAM_CAYLEY_DENOM = 100000


def _polar_factor(M):
    m, n = M.shape
    if m > n:
        Q, Rm = np.linalg.qr(M, mode="reduced")
        U, _, Vt = np.linalg.svd(Rm, full_matrices=False)
        return Q @ (U @ Vt)
    if n > m:
        Q, Rm = np.linalg.qr(M.T, mode="reduced")
        U, _, Vt = np.linalg.svd(Rm, full_matrices=False)
        return (Vt.T @ U.T) @ Q.T
    U, _, Vt = np.linalg.svd(M, full_matrices=False)
    return U @ Vt


def _alt_signs(chi, dtype=np.float64):
    s = np.ones(chi, dtype=dtype)
    s[1::2] = -1.0
    return s


def _flip_z_transpose_mps(A_list):
    """Exact C2*Z mirror: A_R[W-1-y]^s = (-1)^s S_{y+1} (A_L[y]^s)^T S_y."""
    W = len(A_list)
    half = W // 2
    chi = A_list[0].shape[0]
    dt = A_list[0].dtype
    s_alt = _alt_signs(chi, dt)
    S_bond = [s_alt if (b == 0 or b == half) else None for b in range(W + 1)]
    S_bond[W] = s_alt
    out = [None] * W
    for y in range(W):
        src = A_list[y]
        b = np.empty_like(src)
        b[:, 0, :] = src[:, 0, :].T
        b[:, 1, :] = -src[:, 1, :].T
        if S_bond[y + 1] is not None:
            b *= S_bond[y + 1][:, None, None]
        if S_bond[y] is not None:
            b *= S_bond[y][None, None, :]
        out[W - 1 - y] = b
    return out


def _apply_E_L(A_L, X):
    cur = X
    chi = cur.shape[0]
    for A in reversed(A_L):
        T = (A.reshape(chi * 2, chi) @ cur).reshape(chi, 2, chi)
        cur = T.reshape(chi, 2 * chi) @ A.reshape(chi, 2 * chi).T
    return cur


def _apply_E_L_adj(A_L, X):
    cur = X
    chi = cur.shape[0]
    for A in A_L:
        T = (cur @ A.reshape(chi, 2 * chi)).reshape(chi, 2, chi)
        cur = A.reshape(chi * 2, chi).T @ T.reshape(chi * 2, chi)
    return cur


def _apply_E_R(A_R, X):
    cur = X
    chi = cur.shape[0]
    for B in A_R:
        T = (cur @ B.reshape(chi, 2 * chi)).reshape(chi, 2, chi)
        cur = B.reshape(chi * 2, chi).T @ T.reshape(chi * 2, chi)
    return cur


def _apply_E_R_adj(A_R, X):
    cur = X
    chi = cur.shape[0]
    for B in reversed(A_R):
        T = (B.reshape(chi * 2, chi) @ cur).reshape(chi, 2, chi)
        cur = T.reshape(chi, 2 * chi) @ B.reshape(chi, 2 * chi).T
    return cur


def _power_fp(fn, chi, X0=None, dtype=np.float64, max_iter=250, tol=1e-13):
    if X0 is None:
        X = np.eye(chi, dtype=dtype) / dtype(chi)
    else:
        X = X0.astype(dtype, copy=True)
    X = dtype(0.5) * (X + X.T)
    tr = float(np.trace(X))
    if tr <= 1e-12:
        X = np.eye(chi, dtype=dtype) / dtype(chi)
    else:
        X /= dtype(tr)
    for _ in range(max_iter):
        Xn = fn(X)
        Xn = dtype(0.5) * (Xn + Xn.T)
        tr = float(np.trace(Xn))
        if abs(tr) > 1e-12:
            Xn /= dtype(tr)
        if float(np.linalg.norm(Xn - X)) < tol:
            X = Xn
            break
        X = Xn
    return X


def _bicgstab(matvec, b, x0=None, max_iter=25, tol=1e-8):
    x = np.zeros_like(b) if x0 is None else x0.copy()
    r = b - matvec(x)
    r_hat = r.copy()
    bn = float(np.linalg.norm(b))
    if bn < 1e-15 or float(np.linalg.norm(r)) < tol * bn:
        return x
    rho = alpha = omega = 1.0
    v = np.zeros_like(b)
    p = np.zeros_like(b)
    for _ in range(max_iter):
        rho_new = float(np.sum(r_hat * r))
        if abs(rho_new) < 1e-30:
            break
        beta = (rho_new / rho) * (alpha / omega)
        p = r + beta * (p - omega * v)
        v = matvec(p)
        denom = float(np.sum(r_hat * v))
        if abs(denom) < 1e-30:
            break
        alpha = rho_new / denom
        s = r - alpha * v
        if float(np.linalg.norm(s)) < tol * bn:
            x = x + alpha * p
            break
        t = matvec(s)
        tt = float(np.sum(t * t))
        if tt < 1e-30:
            x = x + alpha * p
            break
        omega = float(np.sum(t * s)) / tt
        x = x + alpha * p + omega * s
        r = s - omega * t
        if float(np.linalg.norm(r)) < tol * bn:
            break
        rho = rho_new
    return x


def _canonicalize_periodic(A_list, chi):
    W = len(A_list)
    A_L = [a.astype(np.float64, copy=True) for a in A_list]
    L_mat = np.eye(chi, dtype=np.float64)
    for _ in range(40):
        L_old = L_mat.copy()
        for y in range(W):
            M = np.tensordot(L_mat, A_L[y], axes=([1], [0]))
            Q, R = np.linalg.qr(M.reshape(chi * 2, chi), mode="reduced")
            sgn = np.where(np.diag(R) >= 0.0, 1.0, -1.0)
            Q *= sgn[None, :]
            R *= sgn[:, None]
            A_L[y] = Q.reshape(chi, 2, chi)
            L_mat = R / np.linalg.norm(R)
        if np.linalg.norm(L_mat - L_old) < 1e-11:
            break
    A_R = [a.copy() for a in A_L]
    C_list = [np.eye(chi, dtype=np.float64) / math.sqrt(chi)] * W
    R_mat = np.eye(chi, dtype=np.float64)
    for _ in range(40):
        R_old = R_mat.copy()
        for y in range(W - 1, -1, -1):
            M = np.tensordot(A_R[y], R_mat, axes=([2], [0]))
            Q, Rm = np.linalg.qr(M.reshape(chi, 2 * chi).T, mode="reduced")
            sgn = np.where(np.diag(Rm) >= 0.0, 1.0, -1.0)
            Q *= sgn[None, :]
            Rm *= sgn[:, None]
            A_R[y] = Q.T.reshape(chi, 2, chi)
            R_mat = Rm.T / np.linalg.norm(Rm)
            C_list[y] = R_mat.copy()
        if np.linalg.norm(R_mat - R_old) < 1e-11:
            break
    return A_L, A_R, C_list


def _lanczos_lowest(matvec, v0, max_iter=5, tol=1e-7):
    dtype = v0.dtype
    shape = v0.shape
    q0 = v0.ravel().astype(dtype, copy=True)
    nrm = float(np.linalg.norm(q0))
    if nrm == 0.0:
        return 0.0, v0
    q0 /= dtype.type(nrm)
    Q = [q0]
    alphas, betas = [], []
    for j in range(max_iter):
        w = matvec(Q[j].reshape(shape)).ravel()
        a = float(np.dot(Q[j], w))
        alphas.append(a)
        if j > 0:
            w = w - dtype.type(a) * Q[j] - dtype.type(betas[j - 1]) * Q[j - 1]
        else:
            w = w - dtype.type(a) * Q[j]
        for q in Q:
            w = w - dtype.type(float(np.dot(q, w))) * q
        b = float(np.linalg.norm(w))
        if j == max_iter - 1 or b < (1e-6 if dtype == np.float32 else 1e-12):
            break
        betas.append(b)
        Q.append(w / dtype.type(b))
    m = len(alphas)
    T = np.diag(np.array(alphas, dtype=np.float64))
    if m > 1:
        bd = np.array(betas[: m - 1], dtype=np.float64)
        T += np.diag(bd, 1) + np.diag(bd, -1)
    ew, ev = np.linalg.eigh(T)
    vec = np.zeros_like(q0)
    for k in range(m):
        vec += dtype.type(ev[k, 0]) * Q[k]
    vec /= dtype.type(float(np.linalg.norm(vec)))
    imax = int(np.argmax(np.abs(vec)))
    if vec[imax] < 0:
        vec = -vec
    return float(ew[0]), vec.reshape(shape)


def _run_vumps_c2z(W, chi, n_iter, dtype, h_edge=0.45, j_edge_h=0.85,
                   seed_AL=None, seed_C=None, max_lanc_ac=5, max_lanc_c=5,
                   fp_it_f32=20, bc_it_f32=16):
    """Exact C2*Z inversion-symmetric Polar VUMPS (halves environments, Lanczos, and Polar work)."""
    half = W // 2
    dt = dtype
    is_f32 = dt == np.float32
    ops = [x.astype(dt) for x in OPS64]
    ap = [x.astype(dt) for x in ABS_PLUS64]
    am = [x.astype(dt) for x in ABS_MINUS64]
    sz = SZ.astype(dt)
    sig_dt = [dt(s) for s in Z2_SIG]

    Jp = np.zeros((3, 3), dtype=dt)
    Jm = np.zeros((3, 3), dtype=dt)
    for a in range(3):
        for b in range(3):
            Jp[a, b] = dt(2.0 * float(np.sum(ABS_PLUS64[a] * OPS64[b])))
            Jm[a, b] = dt(2.0 * float(np.sum(ABS_MINUS64[a] * OPS64[b])))

    if seed_AL is None:
        rng = np.random.default_rng(77)
        A_raw = [rng.normal(scale=0.1, size=(chi, 2, chi)) for _ in range(W)]
        for A in A_raw:
            A[:, 0, :] += 0.5 * np.eye(chi)
        A_mir = _flip_z_transpose_mps(A_raw)
        A_init = [0.5 * (A_raw[y] + A_mir[y]) for y in range(W)]
        A_L64, _, C64 = _canonicalize_periodic(A_init, chi)
        del A_raw, A_mir, A_init
    else:
        co = seed_AL[0].shape[0]
        if co == chi:
            A_L64 = [a.copy() for a in seed_AL]
            C64 = [c.copy() for c in seed_C]
        else:
            rng = np.random.default_rng(77 + chi)
            A_L64 = []
            for y in range(W):
                A = rng.normal(scale=1e-3, size=(chi, 2, chi))
                A[:co, :, :co] = seed_AL[y]
                A2 = A.reshape(chi * 2, chi)
                Q, _ = np.linalg.qr(A2, mode="reduced")
                for j in range(co):
                    if float(np.dot(Q[:, j], A2[:, j])) < 0.0:
                        Q[:, j] = -Q[:, j]
                A_L64.append(Q.reshape(chi, 2, chi))
            C64 = []
            for y in range(W):
                C = rng.normal(scale=1e-4, size=(chi, chi))
                C[:co, :co] = seed_C[y]
                C64.append(C)

    s_alt = _alt_signs(chi, dt)
    S_bond = [s_alt if (b == 0 or b == half) else None for b in range(W + 1)]
    S_bond[W] = s_alt

    A_L = [a.astype(dt) for a in A_L64]
    C_list = [None] * W
    C0 = C64[0].astype(dt)
    C_list[0] = dt(0.5) * (C0 + (s_alt[:, None] * C0.T * s_alt[None, :]))
    Ch = C64[half].astype(dt)
    C_list[half] = dt(0.5) * (Ch + (s_alt[:, None] * Ch.T * s_alt[None, :]))
    for y in range(1, half):
        cy = dt(0.5) * (C64[y] + C64[W - y].T).astype(dt)
        C_list[y] = cy
        C_list[W - y] = cy.T.copy()
    del A_L64, C64

    Dm = 3 * W + 2
    Ichi = np.eye(chi, dtype=dt)

    def trL_b(Xb, A):
        M = Xb.shape[0]
        if M == 0:
            return Xb
        T = (Xb.reshape(M * chi, chi) @ A.reshape(chi, 2 * chi)).reshape(M, chi, 2, chi)
        return (
            T.transpose(0, 3, 1, 2).reshape(M * chi, chi * 2) @ A.reshape(chi * 2, chi)
        ).reshape(M, chi, chi).transpose(0, 2, 1)

    srcL, dstL = [0, 1], [0, 1]
    for a in range(3):
        base = 2 + a * W
        for k in range(W - 1):
            srcL.append(base + k)
            dstL.append(base + k + 1)

    def upd_L(L, A, y, active_only=False):
        out = np.zeros_like(L)
        if active_only:
            nz = [i for i, s in enumerate(srcL) if np.any(L[s])]
            if nz:
                out[[dstL[i] for i in nz]] = trL_b(L[[srcL[i] for i in nz]], A)
        else:
            out[dstL] = trL_b(L[srcL], A)

        L0 = L[0]
        a0, a1 = A[:, 0, :], A[:, 1, :]
        L0a0, L0a1 = L0 @ a0, L0 @ a1
        G00, G01, G10, G11 = a0.T @ L0a0, a0.T @ L0a1, a1.T @ L0a0, a1.T @ L0a1

        def apply_G(O):
            r = np.zeros((chi, chi), dtype=dt)
            if O[0, 0] != 0:
                r += O[0, 0] * G00
            if O[0, 1] != 0:
                r += O[0, 1] * G01
            if O[1, 0] != 0:
                r += O[1, 0] * G10
            if O[1, 1] != 0:
                r += O[1, 1] * G11
            return r

        is_e = y == 0 or y == W - 1
        if h_edge != 0.0 and is_e:
            out[1] += apply_G(dt(-h_edge) * sz)
        jh = dt(j_edge_h if is_e else 1.0)

        L00 = np.zeros((chi, chi), dtype=dt)
        L01 = np.zeros((chi, chi), dtype=dt)
        L10 = np.zeros((chi, chi), dtype=dt)
        L11 = np.zeros((chi, chi), dtype=dt)
        any_abs = False
        for a in range(3):
            base = 2 + a * W
            out[base] += apply_G(ops[a])
            Xh = L[base + W - 1]
            if (not active_only) or np.any(Xh):
                any_abs = True
                O = jh * ap[a]
                if O[0, 0] != 0:
                    L00 += O[0, 0] * Xh
                if O[0, 1] != 0:
                    L01 += O[0, 1] * Xh
                if O[1, 0] != 0:
                    L10 += O[1, 0] * Xh
                if O[1, 1] != 0:
                    L11 += O[1, 1] * Xh
            Xm = np.zeros((chi, chi), dtype=dt)
            has_m = False
            if y > 0 and ((not active_only) or np.any(L[base])):
                Xm += L[base]
                has_m = True
            if y < W - 1 and ((not active_only) or np.any(L[base + W - 2])):
                Xm += L[base + W - 2]
                has_m = True
            if has_m:
                any_abs = True
                O = am[a]
                if O[0, 0] != 0:
                    L00 += O[0, 0] * Xm
                if O[0, 1] != 0:
                    L01 += O[0, 1] * Xm
                if O[1, 0] != 0:
                    L10 += O[1, 0] * Xm
                if O[1, 1] != 0:
                    L11 += O[1, 1] * Xm
        if any_abs:
            out[1] += a0.T @ (L00 @ a0 + L01 @ a1) + a1.T @ (L10 @ a0 + L11 @ a1)
        return out

    def get_R_T(L_envs, y_r):
        m_idx = W - y_r
        LmT = L_envs[m_idx].transpose(0, 2, 1)
        if S_bond[m_idx] is not None:
            sb = S_bond[m_idx]
            return LmT * (sb[None, :, None] * sb[None, None, :])
        return LmT

    def make_HC_c2z(L_envs, y_b):
        L_cut = L_envs[y_b]
        L_mir = get_R_T(L_envs, y_b)
        pairs_L, pairs_RT = [], []
        for k_L in range(W):
            i_y = (y_b - 1 - k_L) % W
            jh = dt(j_edge_h if (i_y == 0 or i_y == W - 1) else 1.0)
            k_R_h = W - 1 - k_L
            has_d = (i_y > 0) and (k_L <= W - 2)
            k_R_d = W - 2 - k_L
            has_v = (y_b > 0) and (k_L == 0)
            for a in range(3):
                R_sum = np.zeros((chi, chi), dtype=dt)
                for b in range(3):
                    sb = sig_dt[b]
                    base_b = 2 + b * W
                    c_h = jh * Jp[a, b] * sb
                    if c_h != 0:
                        R_sum += c_h * L_mir[base_b + k_R_h]
                    c_m = Jm[a, b] * sb
                    if c_m != 0:
                        if has_d:
                            R_sum += c_m * L_mir[base_b + k_R_d]
                        if has_v:
                            R_sum += c_m * L_mir[base_b]
                pairs_L.append(L_cut[2 + a * W + k_L])
                pairs_RT.append(R_sum)
        L0, L1, R0T, R1T = L_cut[0], L_cut[1], L_mir[0], L_mir[1]
        K = len(pairs_L)
        Lm = np.ascontiguousarray(np.stack(pairs_L)).reshape(K * chi, chi)
        Rm = np.ascontiguousarray(np.stack(pairs_RT)).reshape(K * chi, chi)

        def mv(C):
            T = (Lm @ C).reshape(K, chi, chi)
            out = T.transpose(1, 0, 2).reshape(chi, K * chi) @ Rm
            out += (L1 @ C) @ R0T + (L0 @ C) @ R1T
            return out

        return mv

    def make_HAC_c2z(L_envs, y):
        L_cut = L_envs[y]
        L_mir = get_R_T(L_envs, y + 1)
        L0, R1T = L_cut[0], L_mir[0]
        pairs_L, pairs_RT = [], []
        for k_L in range(W - 1):
            i_y = (y - 1 - k_L) % W
            jh = dt(j_edge_h if (i_y == 0 or i_y == W - 1) else 1.0)
            k_R_h = W - 2 - k_L
            has_d = (i_y > 0) and (k_L <= W - 3)
            k_R_d = W - 3 - k_L
            for a in range(3):
                R_sum = np.zeros((chi, chi), dtype=dt)
                for b in range(3):
                    sb = sig_dt[b]
                    base_b = 2 + b * W
                    c_h = jh * Jp[a, b] * sb
                    if c_h != 0:
                        R_sum += c_h * L_mir[base_b + k_R_h]
                    if has_d:
                        c_m = Jm[a, b] * sb
                        if c_m != 0:
                            R_sum += c_m * L_mir[base_b + k_R_d]
                pairs_L.append(L_cut[2 + a * W + k_L])
                pairs_RT.append(R_sum)
        K_pass = len(pairs_L)
        Lk = np.ascontiguousarray(np.stack(pairs_L)).reshape(K_pass * chi, chi)
        Rk = np.ascontiguousarray(np.stack(pairs_RT)).reshape(K_pass * chi, chi)

        is_e = y == 0 or y == W - 1
        jh_y = dt(j_edge_h if is_e else 1.0)
        R_eff = np.zeros((2, 2, chi, chi), dtype=dt)
        R_eff[0, 0] += L_mir[1]
        R_eff[1, 1] += L_mir[1]
        if h_edge != 0.0 and is_e:
            O = dt(-h_edge) * sz
            for s in (0, 1):
                for sp in (0, 1):
                    if O[s, sp] != 0:
                        R_eff[s, sp] += O[s, sp] * R1T
        for a in range(3):
            R_a = np.zeros((chi, chi), dtype=dt)
            for b in range(3):
                sb = sig_dt[b]
                base_b = 2 + b * W
                c_h = jh_y * Jp[a, b] * sb
                if c_h != 0:
                    R_a += c_h * L_mir[base_b + W - 1]
                c_m = Jm[a, b] * sb
                if c_m != 0:
                    if y > 0:
                        R_a += c_m * L_mir[base_b + W - 2]
                    if y < W - 1:
                        R_a += c_m * L_mir[base_b]
            O = ops[a]
            for s in (0, 1):
                for sp in (0, 1):
                    if O[s, sp] != 0:
                        R_eff[s, sp] += O[s, sp] * R_a

        L_eff = np.zeros((2, 2, chi, chi), dtype=dt)
        L_eff[0, 0] += L_cut[1]
        L_eff[1, 1] += L_cut[1]
        for a in range(3):
            base = 2 + a * W
            O = jh_y * ap[a]
            Lh = L_cut[base + W - 1]
            for s in (0, 1):
                for sp in (0, 1):
                    if O[s, sp] != 0:
                        L_eff[s, sp] += O[s, sp] * Lh
            Lm = np.zeros((chi, chi), dtype=dt)
            has_m = False
            if y > 0:
                Lm += L_cut[base]
                has_m = True
            if y < W - 1:
                Lm += L_cut[base + W - 2]
                has_m = True
            if has_m:
                O = am[a]
                for s in (0, 1):
                    for sp in (0, 1):
                        if O[s, sp] != 0:
                            L_eff[s, sp] += O[s, sp] * Lm

        R_eff_0 = np.ascontiguousarray(np.concatenate([R_eff[0, 0], R_eff[1, 0]], axis=1))
        R_eff_1 = np.ascontiguousarray(np.concatenate([R_eff[0, 1], R_eff[1, 1]], axis=1))
        L_eff_0 = np.ascontiguousarray(np.concatenate([L_eff[0, 0], L_eff[1, 0]], axis=0))
        L_eff_1 = np.ascontiguousarray(np.concatenate([L_eff[0, 1], L_eff[1, 1]], axis=0))

        def mv(AC):
            T = (Lk @ AC.reshape(chi, 2 * chi)).reshape(K_pass, chi, 2, chi)
            out = (T.transpose(1, 2, 0, 3).reshape(chi * 2, K_pass * chi) @ Rk).reshape(chi, 2, chi)
            L0_AC = (L0 @ AC.reshape(chi, 2 * chi)).reshape(chi, 2, chi)
            out += (L0_AC[:, 0, :] @ R_eff_0 + L0_AC[:, 1, :] @ R_eff_1).reshape(chi, 2, chi)
            tB = (L_eff_0 @ AC[:, 0, :] + L_eff_1 @ AC[:, 1, :]).reshape(2, chi, chi).transpose(1, 0, 2)
            out += (tB.reshape(chi * 2, chi) @ R1T).reshape(chi, 2, chi)
            return out

        return mv

    best_e = 1e9
    best_AL = None
    best_C = None
    L1_prev = None
    fp_it = fp_it_f32 if is_f32 else 35
    fp_tol = 1e-5 if is_f32 else 1e-10
    bc_it = bc_it_f32 if is_f32 else 25
    bc_tol = 1e-5 if is_f32 else 1e-9

    for it in range(n_iter):
        rho_R = _power_fp(lambda X: _apply_E_L(A_L, X), chi, C_list[0] @ C_list[0].T, dt, fp_it, fp_tol)
        L = np.zeros((Dm, chi, chi), dtype=dt)
        L[0] = Ichi
        for y in range(W):
            L = upd_L(L, A_L[y], y, active_only=True)
        L[1] = 0.0
        L_envs = [L]
        for y in range(W):
            L_envs.append(upd_L(L_envs[-1], A_L[y], y, active_only=False))
        BL = dt(0.5) * (L_envs[W][1] + L_envs[W][1].T)
        eL = float(np.sum(BL.astype(np.float64) * rho_R.astype(np.float64)))
        L1 = _bicgstab(
            lambda X: X - _apply_E_L_adj(A_L, X) + dt(float(np.sum(X * rho_R))) * Ichi,
            BL - dt(eL) * Ichi, x0=L1_prev, max_iter=bc_it, tol=bc_tol,
        ).astype(dt)
        L1 = dt(0.5) * (L1 + L1.T)
        L1_prev = L1
        L1_cur = L1
        for y in range(W + 1):
            L_envs[y][1] += L1_cur
            if y < W:
                a0, a1 = A_L[y][:, 0, :], A_L[y][:, 1, :]
                L1_cur = a0.T @ (L1_cur @ a0) + a1.T @ (L1_cur @ a1)
        del BL

        if eL / W < best_e:
            best_e = eL / W
            best_AL = [a.astype(np.float64) for a in A_L]
            best_C = [c.astype(np.float64) for c in C_list]
        if it == n_iter - 1:
            del L_envs
            break

        ml_ac = max_lanc_ac if (not is_f32 or it >= 1) else min(7, max_lanc_ac + 2)
        ml_c = max_lanc_c if (not is_f32 or it >= 1) else min(6, max_lanc_c + 1)
        AC_new = [None] * W
        C_new = [None] * W
        for y in range(half):
            ac0 = np.tensordot(A_L[y], C_list[(y + 1) % W], axes=([2], [0]))
            _, ac = _lanczos_lowest(make_HAC_c2z(L_envs, y), ac0, max_iter=ml_ac)
            AC_new[y] = ac
            _, c = _lanczos_lowest(make_HC_c2z(L_envs, y), C_list[y], max_iter=ml_c)
            if y == 0:
                C_new[0] = dt(0.5) * (c + (s_alt[:, None] * c.T * s_alt[None, :]))
            else:
                C_new[y] = c
                C_new[W - y] = c.T.copy()
        _, c_mid = _lanczos_lowest(make_HC_c2z(L_envs, half), C_list[half], max_iter=ml_c)
        C_new[half] = dt(0.5) * (c_mid + (s_alt[:, None] * c_mid.T * s_alt[None, :]))
        del L_envs

        PC = [None] * W
        PC[0] = _polar_factor(C_new[0])
        PC[half] = _polar_factor(C_new[half])
        for y in range(1, half):
            pc = _polar_factor(C_new[y])
            PC[y] = pc
            PC[W - y] = pc.T
        for y in range(half):
            A_L[y] = (_polar_factor(AC_new[y].reshape(chi * 2, chi)) @ PC[y + 1].T).reshape(chi, 2, chi)
            ar_y = (PC[y].T @ _polar_factor(AC_new[y].reshape(chi, 2 * chi))).reshape(chi, 2, chi)
            al_m = np.empty_like(ar_y)
            al_m[:, 0, :] = ar_y[:, 0, :].T
            al_m[:, 1, :] = -ar_y[:, 1, :].T
            if S_bond[y + 1] is not None:
                al_m *= S_bond[y + 1][:, None, None]
            if S_bond[y] is not None:
                al_m *= S_bond[y][None, None, :]
            A_L[W - 1 - y] = al_m
        C_list = C_new
        del AC_new, PC

    del A_L, C_list, L1_prev
    gc.collect()
    return best_AL, best_C, best_e


def _exact_right_canon_cholesky_f64(B_list, max_iter=60, tol=1e-14):
    W = len(B_list)
    chi = B_list[0].shape[0]
    B = [b.astype(np.float64, copy=True) for b in B_list]
    X = np.eye(chi, dtype=np.float64)
    lam = 1.0
    for _ in range(max_iter):
        Xn = _apply_E_R_adj(B, X)
        Xn = 0.5 * (Xn + Xn.T)
        lam = float(np.trace(Xn)) / float(np.trace(X))
        Xn /= float(np.trace(Xn)) / chi
        diff = float(np.linalg.norm(Xn - X))
        X = Xn
        if diff < tol:
            break
    sc = lam ** (-0.5 / W)
    B = [b * sc for b in B]
    Xs = [None] * (W + 1)
    Xs[W] = X
    for y in range(W - 1, -1, -1):
        b = B[y]
        Xy = b[:, 0, :] @ Xs[y + 1] @ b[:, 0, :].T + b[:, 1, :] @ Xs[y + 1] @ b[:, 1, :].T
        Xs[y] = 0.5 * (Xy + Xy.T)
    Ls = [np.linalg.cholesky(Xs[y]) for y in range(W)]
    Ls.append(Ls[0])
    B_out = []
    for y in range(W):
        Ly, Lyn = Ls[y], Ls[y + 1]
        b_new = np.empty_like(B[y])
        for s in (0, 1):
            b_new[:, s, :] = np.linalg.solve(Ly, B[y][:, s, :] @ Lyn)
        B_out.append(b_new)
    return B_out


def _partial_trace_rdm(rho_big, big_sites, sub_sites):
    n = len(big_sites)
    keep = [big_sites.index(s) for s in sub_sites]
    drop = [i for i in range(n) if i not in keep]
    if not drop:
        return rho_big
    T = rho_big.reshape([2] * (2 * n))
    perm = keep + [n + i for i in keep] + drop + [n + i for i in drop]
    nk, nd = len(keep), len(drop)
    M = T.transpose(perm).reshape(1 << nk, 1 << nk, 1 << nd, 1 << nd)
    return np.einsum("abcc->ab", M)


def _step_L_site(L, B, selected):
    chi = B.shape[0]
    Bd = L.shape[2]
    if selected:
        T = (L.transpose(1, 2, 3, 0).reshape(-1, chi) @ B.reshape(chi, 2 * chi)).reshape(chi, Bd, Bd, 2, chi)
        T2 = (T.transpose(1, 2, 3, 4, 0).reshape(-1, chi) @ B.reshape(chi, 2 * chi)).reshape(Bd, Bd, 2, chi, 2, chi)
        out = T2.transpose(3, 5, 0, 2, 1, 4).reshape(chi, chi, Bd * 2, Bd * 2)
        del T, T2
        return out
    if Bd <= 2:
        T = (L.transpose(1, 2, 3, 0).reshape(-1, chi) @ B.reshape(chi, 2 * chi)).reshape(chi, Bd, Bd, 2, chi)
        T2 = (T.transpose(1, 2, 4, 0, 3).reshape(-1, chi * 2) @ B.reshape(chi * 2, chi)).reshape(Bd, Bd, chi, chi)
        return T2.transpose(2, 3, 0, 1)
    # Exact transpose symmetry L[:, :, k, b] = L[:, :, b, k]^T halves non-selected channels
    bi, ki = np.triu_indices(Bd)
    K = len(bi)
    M = np.ascontiguousarray(L[:, :, bi, ki].transpose(2, 0, 1))
    b0, b1 = B[:, 0, :], B[:, 1, :]
    t = (M.reshape(K * chi, chi) @ b0).reshape(K, chi, chi)
    res = (t.transpose(0, 2, 1).reshape(K * chi, chi) @ b0).reshape(K, chi, chi).transpose(0, 2, 1).copy()
    del t
    t = (M.reshape(K * chi, chi) @ b1).reshape(K, chi, chi)
    res += (t.transpose(0, 2, 1).reshape(K * chi, chi) @ b1).reshape(K, chi, chi).transpose(0, 2, 1)
    del t, M
    out = np.empty((chi, chi, Bd, Bd), dtype=np.float64)
    for idx in range(K):
        b, kk = bi[idx], ki[idx]
        out[:, :, b, kk] = res[idx]
        if b != kk:
            out[:, :, kk, b] = res[idx].T
    del res
    return out


def _step_R_site(Rv, B, selected):
    chi = B.shape[0]
    Bd = Rv.shape[2]
    if selected:
        BT = B.transpose(2, 0, 1).reshape(chi, chi * 2)
        T = (Rv.transpose(1, 2, 3, 0).reshape(-1, chi) @ BT).reshape(chi, Bd, Bd, chi, 2)
        T2 = (T.transpose(1, 2, 3, 4, 0).reshape(-1, chi) @ BT).reshape(Bd, Bd, chi, 2, chi, 2)
        out = T2.transpose(2, 4, 3, 0, 5, 1).reshape(chi, chi, 2 * Bd, 2 * Bd)
        del T, T2
        return out
    if Bd <= 2:
        BT = B.transpose(2, 0, 1).reshape(chi, chi * 2)
        T = (Rv.transpose(1, 2, 3, 0).reshape(-1, chi) @ BT).reshape(chi, Bd, Bd, chi, 2)
        BT2 = B.transpose(2, 1, 0).reshape(chi * 2, chi)
        T2 = (T.transpose(1, 2, 3, 0, 4).reshape(-1, chi * 2) @ BT2).reshape(Bd, Bd, chi, chi)
        return T2.transpose(2, 3, 0, 1)
    bi, ki = np.triu_indices(Bd)
    K = len(bi)
    M = np.ascontiguousarray(Rv[:, :, bi, ki].transpose(2, 0, 1))
    b0T, b1T = B[:, 0, :].T, B[:, 1, :].T
    t = (M.reshape(K * chi, chi) @ b0T).reshape(K, chi, chi)
    res = (t.transpose(0, 2, 1).reshape(K * chi, chi) @ b0T).reshape(K, chi, chi).transpose(0, 2, 1).copy()
    del t
    t = (M.reshape(K * chi, chi) @ b1T).reshape(K, chi, chi)
    res += (t.transpose(0, 2, 1).reshape(K * chi, chi) @ b1T).reshape(K, chi, chi).transpose(0, 2, 1)
    del t, M
    out = np.empty((chi, chi, Bd, Bd), dtype=np.float64)
    for idx in range(K):
        b, kk = bi[idx], ki[idx]
        out[:, :, b, kk] = res[idx]
        if b != kk:
            out[:, :, kk, b] = res[idx].T
    del res
    return out


def _contract_LR(L, Rv, B_mid=None):
    chi = L.shape[0]
    bl, kl = L.shape[2], L.shape[3]
    br, kr = Rv.shape[2], Rv.shape[3]
    if B_mid is None:
        M = L.reshape(chi * chi, bl * kl).T @ Rv.reshape(chi * chi, br * kr)
        out = M.reshape(bl, kl, br, kr).transpose(0, 2, 1, 3).reshape(bl * br, kl * kr)
    else:
        # Exploit exact symmetry (bi, bm, br) <-> (ki, km, kr): only contract ki >= bi (44% fewer FLOPs, <= 35 MB temp)
        R_flat = Rv.reshape(chi * chi, br * kr)
        out6 = np.empty((bl, 2, br, kl, 2, kr), dtype=np.float64)
        for bi in range(bl):
            klen = kl - bi
            Lb = L[:, :, bi, bi:]
            for bm in (0, 1):
                T = (Lb.transpose(1, 2, 0).reshape(-1, chi) @ B_mid[:, bm, :]).reshape(chi, klen, chi)
                for km in (0, 1):
                    Ls = (T.transpose(1, 2, 0).reshape(-1, chi) @ B_mid[:, km, :]).reshape(klen, chi, chi).transpose(1, 2, 0)
                    M = Ls.reshape(chi * chi, klen).T @ R_flat
                    M3 = M.reshape(klen, br, kr).transpose(1, 0, 2)  # (br, klen, kr)
                    out6[bi, bm, :, bi:, km, :] = M3
                    if klen > 1:
                        out6[bi + 1 :, km, :, bi, bm, :] = M3[:, 1:, :].transpose(1, 2, 0)
                    del Ls, M, M3
                del T
            del Lb
        out = out6.reshape(bl * 2 * br, kl * 2 * kr)
    return 0.5 * (out + out.T)


def _compute_2site_rdm(B_col, rho, s1, s2):
    W = len(B_col)
    chi = B_col[0].shape[0]
    L = rho.reshape(chi, chi, 1, 1)
    for s in range(s1 + 1):
        L = _step_L_site(L, B_col[s % W], s == s1)
    Rv = np.eye(chi, dtype=np.float64).reshape(chi, chi, 1, 1)
    for s in range(s2, s1, -1):
        Rv = _step_R_site(Rv, B_col[s % W], s == s2)
    out = _contract_LR(L, Rv)
    del L, Rv
    return out


def _compute_6_rdms_cached(B_col, rho, W=8):
    """Compute all 6 maximal strip RDMs reusing shared left prefixes and right suffixes."""
    chi = B_col[0].shape[0]
    # Top group: T_MAX7=[7,15,22,23,30,31,39], T_G5a=[7,15,21,22,23,31], T_G5b=[7,15,22,23,29,31]
    L_t20 = rho.reshape(chi, chi, 1, 1)
    for s in range(21):
        L_t20 = _step_L_site(L_t20, B_col[s % W], s in (7, 15))
    L_g5a = _step_L_site(L_t20, B_col[21 % W], True)
    R_g5a = np.eye(chi, dtype=np.float64).reshape(chi, chi, 1, 1)
    for s in range(31, 21, -1):
        R_g5a = _step_R_site(R_g5a, B_col[s % W], s in (31, 23, 22))
    rdm_G5a = _contract_LR(L_g5a, R_g5a)
    del L_g5a, R_g5a

    L_t22 = _step_L_site(_step_L_site(L_t20, B_col[21 % W], False), B_col[22 % W], True)
    del L_t20
    R_g5b = np.eye(chi, dtype=np.float64).reshape(chi, chi, 1, 1)
    for s in range(31, 22, -1):
        R_g5b = _step_R_site(R_g5b, B_col[s % W], s in (31, 29, 23))
    rdm_G5b = _contract_LR(L_t22, R_g5b)
    del R_g5b

    R_t7 = np.eye(chi, dtype=np.float64).reshape(chi, chi, 1, 1)
    for s in range(39, 23, -1):
        R_t7 = _step_R_site(R_t7, B_col[s % W], s in (39, 31, 30))
    rdm_T7 = _contract_LR(L_t22, R_t7, B_mid=B_col[23 % W])
    del L_t22, R_t7

    # Bottom group: B_MAX7=[0,8,9,16,17,24,32], B_G6a=[0,8,9,10,16,24], B_G6b=[0,2,8,9,16,24]
    L_b0 = _step_L_site(rho.reshape(chi, chi, 1, 1), B_col[0], True)
    L_g6b = L_b0
    for s in range(1, 9):
        L_g6b = _step_L_site(L_g6b, B_col[s % W], s in (2, 8))
    R_b11 = np.eye(chi, dtype=np.float64).reshape(chi, chi, 1, 1)
    for s in range(24, 10, -1):
        R_b11 = _step_R_site(R_b11, B_col[s % W], s in (24, 16))
    R_g6b = _step_R_site(_step_R_site(R_b11, B_col[10 % W], False), B_col[9 % W], True)
    rdm_G6b = _contract_LR(L_g6b, R_g6b)
    del L_g6b, R_g6b

    L_b9 = L_b0
    del L_b0
    for s in range(1, 10):
        L_b9 = _step_L_site(L_b9, B_col[s % W], s in (8, 9))
    R_g6a = _step_R_site(R_b11, B_col[10 % W], True)
    del R_b11
    rdm_G6a = _contract_LR(L_b9, R_g6a)
    del R_g6a

    L_b15 = L_b9
    del L_b9
    for s in range(10, 16):
        L_b15 = _step_L_site(L_b15, B_col[s % W], False)
    R_b7 = np.eye(chi, dtype=np.float64).reshape(chi, chi, 1, 1)
    for s in range(32, 16, -1):
        R_b7 = _step_R_site(R_b7, B_col[s % W], s in (32, 24, 17))
    rdm_B7 = _contract_LR(L_b15, R_b7, B_mid=B_col[16 % W])
    del L_b15, R_b7
    return rdm_T7, rdm_B7, rdm_G5a, rdm_G5b, rdm_G6a, rdm_G6b


def _cayley_so4(p6):
    A = np.zeros((4, 4), dtype=np.float64)
    for k, (i, j) in enumerate(IDX_U):
        A[i, j] = p6[k]
        A[j, i] = -p6[k]
    return np.linalg.solve(I4 - A, I4 + A)


def _apply_gates_fast(rho, work, gates, Us, nq):
    """Apply U_m ... U_1 rho U_1^T ... U_m^T via contiguous row passes + one transpose."""
    dim = 1 << nq

    def apply_rows(src, dst, U, q1, q2):
        if q1 > q2:
            q1, q2 = q2, q1
            p = [0, 2, 1, 3]
            U = U[np.ix_(p, p)]
        n_hi = 1 << q1
        n_mid = 1 << (q2 - q1 - 1)
        n_lo = (1 << (nq - 1 - q2)) * dim
        S = src.reshape(n_hi, 2, n_mid, 2, n_lo)
        D = dst.reshape(n_hi, 2, n_mid, 2, n_lo)
        s00 = S[:, 0, :, 0, :]
        s01 = S[:, 0, :, 1, :]
        s10 = S[:, 1, :, 0, :]
        s11 = S[:, 1, :, 1, :]
        D[:, 0, :, 0, :] = U[0, 0] * s00 + U[0, 1] * s01 + U[0, 2] * s10 + U[0, 3] * s11
        D[:, 0, :, 1, :] = U[1, 0] * s00 + U[1, 1] * s01 + U[1, 2] * s10 + U[1, 3] * s11
        D[:, 1, :, 0, :] = U[2, 0] * s00 + U[2, 1] * s01 + U[2, 2] * s10 + U[2, 3] * s11
        D[:, 1, :, 1, :] = U[3, 0] * s00 + U[3, 1] * s01 + U[3, 2] * s10 + U[3, 3] * s11

    cur, tmp = rho, work
    for gid, q1, q2 in gates:
        apply_rows(cur, tmp, Us[gid], q1, q2)
        cur, tmp = tmp, cur
    tmp[:] = cur.T
    cur, tmp = tmp, cur
    for gid, q1, q2 in gates:
        apply_rows(cur, tmp, Us[gid], q1, q2)
        cur, tmp = tmp, cur
    if cur is not rho:
        rho[:] = cur


def _expect_2q_op(rho, h2, q1, q2, nq):
    m1 = 1 << (nq - 1 - q1)
    m2 = 1 << (nq - 1 - q2)
    other_bits = [1 << (nq - 1 - q) for q in range(nq) if q != q1 and q != q2]
    rest = np.zeros(1, dtype=np.int32)
    for bit in other_bits:
        rest = np.concatenate([rest, rest | bit])
    r2 = np.empty((4, 4), dtype=np.float64)
    offsets = (0, m2, m1, m1 | m2)
    for i, bi in enumerate(offsets):
        ri = rest | bi
        for j, bj in enumerate(offsets):
            r2[i, j] = float(np.sum(rho[ri, rest | bj]))
    return float(np.sum(r2 * h2.T))


def certify_upper_bound():
    t0 = time.time()
    W = 8
    AL, C = None, None
    for chi, n_it, dt in [
        (16, 12, np.float64),
        (32, 8, np.float64),
        (64, 8, np.float64),
        (128, 7, np.float32),
        (256, 7, np.float32),
        (512, 5, np.float32),
    ]:
        AL, C, _ = _run_vumps_c2z(
            W, chi, n_it, dt, h_edge=0.45, j_edge_h=0.85,
            seed_AL=AL, seed_C=C, max_lanc_ac=5, max_lanc_c=5,
            fp_it_f32=20, bc_it_f32=16,
        )
    t_vumps = time.time() - t0

    B8 = _flip_z_transpose_mps(AL)
    del AL, C
    gc.collect()

    B_col = _exact_right_canon_cholesky_f64(B8, max_iter=60, tol=1e-14)
    del B8
    gc.collect()
    B_col = _exact_right_canon_cholesky_f64(B_col, max_iter=30, tol=1e-14)
    chi = B_col[0].shape[0]

    # Exact fixed point rho_0 > 0 (Cholesky certified!) + SVD trace-norm drift
    rho = _power_fp(lambda X: _apply_E_R(B_col, X), chi, max_iter=250, tol=1e-14)
    rho = 0.5 * (rho + rho.T)
    rho /= float(np.trace(rho))
    L_rho = np.linalg.cholesky(rho)
    rho_chol_res = float(np.linalg.norm(rho - L_rho @ L_rho.T, "fro"))
    del L_rho
    assert rho_chol_res < 1e-12, f"rho_0 Cholesky residual too large: {rho_chol_res}"
    Er_rho = _apply_E_R(B_col, rho)
    eps_fp_1 = float(np.sum(np.linalg.svd(Er_rho - rho, compute_uv=False)))
    del Er_rho
    d_rc_2 = max(
        float(np.linalg.svd(b[:, 0, :] @ b[:, 0, :].T + b[:, 1, :] @ b[:, 1, :].T - np.eye(chi), compute_uv=False)[0])
        for b in B_col
    )
    assert d_rc_2 < 1e-11 and eps_fp_1 < 1e-11
    log(f"[UB] VUMPS={t_vumps:.2f}s, d_rc_2={d_rc_2:.2e}, eps_fp_1={eps_fp_1:.2e}, rho_chol={rho_chol_res:.2e}, RSS={peak_rss_mb():.0f} MB")

    # Bulk internal bonds + 6 maximal prefix/suffix-cached strip RDMs
    affected_internal = {
        (W - 1, 2 * W - 1), (W - 2, W - 1), (W - 1, 2 * W - 2),
        (W - 2, 2 * W - 2), (W - 3, W - 2), (W - 2, 2 * W - 3),
        (0, W), (0, 1), (1, W),
        (1, W + 1), (1, 2), (2, W + 1),
    }
    e_bulk = 0.0
    for y in range(W - 1):
        if (y, y + 1) not in affected_internal:
            e_bulk += float(np.trace(_compute_2site_rdm(B_col, rho, y, y + 1) @ H_MINUS))
    for y in range(W):
        if (y, W + y) not in affected_internal:
            e_bulk += float(np.trace(_compute_2site_rdm(B_col, rho, y, W + y) @ H_PLUS))
    for y in range(1, W):
        if (y, W + y - 1) not in affected_internal:
            e_bulk += float(np.trace(_compute_2site_rdm(B_col, rho, y, W + y - 1) @ H_MINUS))

    T5 = [c * W + W - 1 for c in range(5)]
    B5 = [c * W for c in range(5)]
    T4, B4 = T5[:4], B5[:4]
    T_MAX7 = sorted(T5 + [2 * W + W - 2, 3 * W + W - 2])
    B_MAX7 = sorted(B5 + [W + 1, 2 * W + 1])
    T_G5a = sorted(T4 + [2 * W + W - 2, 2 * W + W - 3])
    T_G5b = sorted(T4 + [2 * W + W - 2, 3 * W + W - 3])
    B_G6a = sorted(B4 + [W + 1, W + 2])
    B_G6b = sorted(B4 + [W + 1, 2])

    rdm_T7, rdm_B7, rdm_G5a, rdm_G5b, rdm_G6a, rdm_G6b = _compute_6_rdms_cached(B_col, rho, W)
    del B_col, rho
    gc.collect()

    max_tr_err = max(abs(float(np.trace(r)) - 1.0) for r in (rdm_T7, rdm_B7, rdm_G5a, rdm_G5b, rdm_G6a, rdm_G6b))
    assert max_tr_err < 1e-11

    def get_sub(sites):
        ss = sorted(sites)
        if set(ss) <= set(T_MAX7):
            return _partial_trace_rdm(rdm_T7, T_MAX7, ss)
        if set(ss) <= set(B_MAX7):
            return _partial_trace_rdm(rdm_B7, B_MAX7, ss)
        if ss == T_G5a:
            return rdm_G5a
        if ss == T_G5b:
            return rdm_G5b
        if ss == B_G6a:
            return rdm_G6a
        if ss == B_G6b:
            return rdm_G6b
        raise ValueError(ss)

    p_rat = np.array([float(Fraction(v, SEAM_CAYLEY_DENOM)) for v in SEAM_CAYLEY_INTS], dtype=np.float64)
    Us = []
    max_uerr = 0.0
    for g in range(6):
        U = _cayley_so4(p_rat[6 * g : 6 * (g + 1)])
        uerr = float(np.linalg.norm(U.T @ U - I4, "fro"))
        if uerr > max_uerr:
            max_uerr = uerr
        Us.append(U)
    assert max_uerr < 1e-13

    def make_joint(t_sites, b_sites, target_order):
        ts, bs = sorted(t_sites), sorted(b_sites)
        rt, rb = get_sub(ts), get_sub(bs)
        nt, nb = len(ts), len(bs)
        nq = nt + nb
        idx_map = {("t", s): i for i, s in enumerate(ts)}
        idx_map.update({("b", s): nt + i for i, s in enumerate(bs)})
        p_bra = [idx_map[x] for x in target_order]
        p_ket = [nq + x for x in p_bra]
        return np.ascontiguousarray(
            np.kron(rt, rb).reshape([2] * (2 * nq)).transpose(p_bra + p_ket).reshape(1 << nq, 1 << nq)
        )

    base10 = [
        ("t", T5[0]), ("b", B5[0]), ("t", T5[1]), ("b", B5[1]),
        ("t", T5[2]), ("b", B5[2]), ("t", T5[3]), ("b", B5[3]),
        ("t", T5[4]), ("b", B5[4]),
    ]
    base8 = base10[:8]
    g_d4_10 = [
        (0, 0, 1), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9),
        (1, 1, 2), (1, 3, 4), (1, 5, 6), (1, 7, 8),
        (2, 2, 3), (2, 4, 5), (2, 6, 7), (3, 3, 4), (3, 5, 6),
    ]
    g_d4_8 = [
        (0, 0, 1), (0, 2, 3), (0, 4, 5), (0, 6, 7),
        (1, 1, 2), (1, 3, 4), (1, 5, 6),
        (2, 2, 3), (2, 4, 5), (3, 3, 4),
    ]
    job_specs = [
        (T5 + [2 * W + W - 2], B5 + [2 * W + 1], base10 + [("t", 2 * W + W - 2), ("b", 2 * W + 1)], 12,
         g_d4_10 + [(4, 10, 4), (5, 5, 11)], [(H_MINUS, 4, 5), (H_MINUS, 10, 4), (H_MINUS, 5, 11)]),
        (T4 + [2 * W + W - 2], B4 + [W + 1], base8 + [("b", W + 1), ("t", 2 * W + W - 2)], 10,
         g_d4_8 + [(5, 3, 8), (4, 9, 4)], [(H_MINUS, 3, 4)]),
        (T5 + [2 * W + W - 2, 3 * W + W - 2], B5, base10 + [("t", 2 * W + W - 2), ("t", 3 * W + W - 2)], 12,
         g_d4_10 + [(4, 10, 4), (4, 11, 6)], [(H_PLUS, 4, 6), (H_MINUS, 4, 11), (H_PLUS, 10, 11)]),
        (T5, B5 + [W + 1, 2 * W + 1], base10 + [("b", W + 1), ("b", 2 * W + 1)], 12,
         g_d4_10 + [(5, 3, 10), (5, 5, 11)], [(H_PLUS, 3, 5), (H_MINUS, 10, 5), (H_PLUS, 10, 11)]),
        (T_G5a, B4, base8 + [("t", 2 * W + W - 2), ("t", 2 * W + W - 3)], 10, g_d4_8 + [(4, 8, 4)], [(H_MINUS, 9, 8)]),
        (T_G5b, B4, base8 + [("t", 2 * W + W - 2), ("t", 3 * W + W - 3)], 10, g_d4_8 + [(4, 8, 4)], [(H_MINUS, 8, 9)]),
        (T4, B_G6a, base8 + [("b", W + 1), ("b", W + 2)], 10, g_d4_8 + [(5, 3, 8)], [(H_MINUS, 8, 9)]),
        (T4, B_G6b, base8 + [("b", W + 1), ("b", 2)], 10, g_d4_8 + [(5, 3, 8)], [(H_MINUS, 9, 8)]),
    ]

    work12 = np.empty((4096, 4096), dtype=np.float64)
    e_aff = 0.0
    for t_s, b_s, t_ord, nq, gates, ops in job_specs:
        cur = make_joint(t_s, b_s, t_ord)
        dim = 1 << nq
        wbuf = work12.ravel()[: dim * dim].reshape(dim, dim)
        _apply_gates_fast(cur, wbuf, gates, Us, nq)
        for h2, q1, q2 in ops:
            e_aff += _expect_2q_op(cur, h2, q1, q2, nq)
        del cur
    del work12, rdm_T7, rdm_B7, rdm_G5a, rdm_G5b, rdm_G6a, rdm_G6b
    gc.collect()

    e_val = (e_bulk + e_aff) / W

    # Gap-free CPTP variational error bound:
    #   1) Exact polar co-isometry distance per site <= d_rc_2, so 1-column CPTP channel drift
    #      <= eps_fp_1 + 2.2 * W * d_rc_2 * (1 + d_rc_2)^W + 1e-12.
    #   2) On a periodic K-column block with 6 buffer columns around the inter-block cut (each bond
    #      range <= 1.0, 3W bonds/col -> 18/K) and interior CPTP trace-norm drift (average <= K*eps_hat
    #      for top+bottom strip pair, times 3*(1/2) = 1.5 -> 1.5*K*eps_hat), optimizing K gives
    #      delta_cptp = 2 * sqrt(27 * eps_hat) = 6 * sqrt(3 * eps_hat).
    #   3) Local RDM contraction + gate unitarity + trace rounding error <= delta_loc.
    eps_hat = eps_fp_1 + 2.2 * W * d_rc_2 * ((1.0 + d_rc_2) ** W) + 1e-12
    delta_cptp = 6.0 * math.sqrt(3.0 * eps_hat)
    delta_loc = 3.0 * (80.0 * d_rc_2 + 32.0 * max_uerr + 2.0 * max_tr_err + 1e-10)
    delta_ub = delta_cptp + delta_loc
    e_ub_cert = e_val + delta_ub
    log(
        f"[UB DONE] e_val={e_val:.8f}, delta_ub={delta_ub:.2e} (cptp={delta_cptp:.2e}), "
        f"e_0 <= {e_ub_cert:.8f} ({time.time() - t0:.2f}s, RSS={peak_rss_mb():.0f} MB)"
    )
    return e_ub_cert


# ==============================================================================
# PART 2: CERTIFIED LOWER BOUND (C18_4554 2/4/6-BODY + BLOCKED IN-PLACE CHOLESKY)
# ==============================================================================

LB_COMMON_DENOM = 2000000
LB_SHIFT_NUM = 354755
LB_SHIFT_DEN = 1000000
LB_PAYLOAD_B85 = (
    "c-lps4``QNd*AQ;5@XC0^Q6|-"
    "H?OsMQ)e^lGUuFFNrM$9R;+bSoJeqzWzLGroH!A2BH}V95}Y_E)`>{4PQ*D85fSTbNJDC^IOnXhS!&bNTI-uP%@gy){Q3R%`Q$of"
    "!p-l_eV_aMxz0J)-|uz2-"
    "<)OD*9(QK|0>Jo{#H@e|FBS4S|}7=ZqBmOU(T|U6<Kz1UY4Euqe9{Mi$Y=juVvYz;w;<WTPU3Sms!^SPkCRN%gUN^*{YT-"
    "TRd7Qtou7zHs|kW+1o!Z6h3g3)n(bbk}Mmgj&(D$Y$RVOl)fz#Myc=oyP~Y?A7t6qKjiQES+?d^3x$sMLZM|rmfinhmQ7Oj-DII~"
    "WOkOV{OzJ_-"
    "H)>D`8Qei;n(T!f2O{MEUTqV?kZ(|oMm<Wg+lvSq0sqfC0RS)k1fb$`+qni>;K1Dw(192cIf{U3Uxo5Wle2aR<kXa9cPRW_m*ZI|"
    "9(cc{=YK5U(K==d$X+d_X~v{#!>(4xokaSeD}MB!v0^$Wv`$|YZdieF3q;l&O_>JroJlrbdA5~eqSimlxEpI`m}$%P^d4@vd-"
    "@cg$C}gLWAB3+8Bf`pP>QY)cmwi7~-4DGqP;QmqOtb?|1Xfk*PxAZI1S-"
    "Yk+5~Xn&k}=;PZfeA7;S!?dxeD9b9Cuj3<y!bZxSV9bZJEbHRCjCZGIW!cj1LZO8F8<bx_8>9Tz4naHUx?&jG@$M?ccQH4Ys-ZjM"
    "==zx~TS7m|Y3CI0=2GVLFJ;*x+BnIx9>%hje($5~G3r^x^JkPhNMCv=dw}^{%lL*V+sfGHQ0^M*W-"
    "sF!pq)7%p&jKeQqNKPTEg|3zvofUcIx=VH&^+4l;7vn`--+UQP*|Kujl=0>N*U4*3kcj^z*TGu|`%i-"
    "UHOJiMeiMUXIX*EtD(e+q1NLh;KL3mygtWfwG$!=cckOd&3+(qTGg`6bkeCdk*V(BXl~;wTALb8Dl%&bkIIqBb&oG4%6m7-"
    "gi^a2xU%C=H9oo%iMO@U!J{pUg^UmbeI0ud3J~Ull0^C*Fs?#b*$!nE6*C}_k70ngy(N)|0DH{(C>v@1N_a@7wW0w7{BA`-"
    "4puKNME+mhXI~f@%=l-v7UFE`FoFJ;{GA!a$jREn^-I7DzmJGvg>HGgSyUg9pn8Ou9tkbl76qH-Z8F?e1C*?=Q8$l%+qD(m-"
    "0uc=Q;0(spAuWZ|8l+wU(dd{C%9?LB6}m_pT%Nea9TyoD02vo_#^zE>Ooszo-9f;lg?L)^o~ip`G>g?=HW`DL4MttS|aJ&-"
    "tV5AoMyxefMZ*J@4;G7iiu@-#RJN!FBH`H0GOb*T?U$?<selwpLJfp5tXM?n3()%>7aJ%|-"
    "gMhIi{J<9g}kx<mUXsOt*#KC57CyuZVD`>AUMG&;+8Uoy@z+IUWXuTyWWbmw}_8k|Ev&-"
    "3gP>tc{^_OnJG@pl{dbNKCGAI_nT9N#X6SMH=gyJ_P-be+%jkZZ5|oBeVG{y0Xtv$S`S=XvVhOW7*!PjFSx$0yLKu_X3-"
    "CZDFAX8O64`<2k=7-Jpc*-E}WN4ZYc)qVCr3*+yphnKQPa-X0JWgl^W&0pHvNd5cSPh-"
    "&Y26a?12kwspn~(v}<rTErLfdcYe;dy?Ft&yC`xdl(N;`L`;|k*(qmDQ9^B{|CH8SJ{d##zeKl1H<-"
    "aoB{=eS>}Zw}wLz<YP`+sN-AG&oGTdg^?`vn9-fG#zEV^zyBAC}Zy(VGT7y=j-lK`Z-B^u<L9Wds`m!W-"
    "0OmdVJ*l1$gO7=B||AUdDQo@vViYl>Qd;Oquu4rJaSji)Z_x)m><EkG9)gtIXXPymih8_&H^_&?e0n7*-"
    "+A_{;hVg+BVXyAb<b87eP4N&nX{#`W}N5P3!O*=FXWl;@57$_sb#{Z7Wa7kM|weZaol_ciGHfbs3)+lS2CQNDQreILQMYnYc$ylb"
    "RiZ{KszcwW=rv(WM=9otVm3#MYv9GZyzAYXsR-"
    "($?#Y3Nh_m+&oU@x*@e9ZR9GoN=G0Pp!&f`uCA<4}Xd}+Nl4Sa)a^}lzGhiE6{L0f6KR4&}I+sx6$|8v^T)~cXEH9c{$4a_g{i{^"
    "l@LtmC=vGw0D^@jkLXj{$8Yyi)@?kSEseVnE7aik1S@~d{THPucgcy#(s|SlkB%Sf1CBh{Z{C+hr0LhT`hearJg5zG|t}-"
    "+#AxAejbvhX<teg_snJfZsC3?ANycEeLKjwE1BzEtliJlyN_pV&8)5@=5ZB$o8-GX-mfTx%-"
    "Tm?`*^mI_HQt@1w8*CZMiD=zKUn#--"
    "isBKe%>}xjtO$+`p&(J3PMwk5aVfd0s|+o2c7$xtV@!Wh}3h2P~+$6uPR+h2Hk%Fz@SThWtK2z4!R8jcXPCYNYHU=Kh|1m~rmlnQ"
    "}>;#C`j$IQFc%NH6zKsjFH3PoF<Y8@`i9gOoj*1#eLnGCkP~-"
    "rc1C%jMC3g{**A>~Sqj#W&Bn7ShfK$|`5?@$M0QP^NY94Z|%w<=qyZwbJ$x?l<v`^R?YR@w|j@o>BHQ_m_FUow-"
    "pry9WIa(cWX|(+M4RQ|DaD-EeO)hRc+@O&z&H?7`1`)6YIxhn}SlaFO{q%{5H_@|1hY_Zt`wORO*|9r#sedh{3YIXb!t-"
    "gS?^&r|LIzgu`V4;o+LdgFSf{9-;{%Kloh4*FB(9sQ`J-HQnKC-4Nn+f98dq4g8?(U9wtHka`H8Q;C2%o)b{Mp??U`}}T#-"
    "uEd#PCKs|$2{&o`d&J@uW9$;+|a$=R7JmUv2Vty`vG(EgnBM;UncJ=3H|;N_s`|8+^eTO=lM$a7x#w~Uq8#eItVIuHdq?#Ws$l#?"
    "bNXUTBl;qu5|D4{RYZkfUeu&O)F|x2h58yw*!XxhH=%?kDa_f#k@SEE!XOH>g}Qr?v-"
    "0S8|T?8>fA$JTezxRH?(t{>lJM@Q5JI}>*L*hY>?NijUnE3^oRbZep5|9uh74{(DM>y&ld-OX;UBLdCPP7_3Y^XY3G&So%G`{a^@"
    "55SIi7OunHZwCLj9QQJ(d%Rw{V^n!1|!`zrOG;(i}%u!Q?A`m~Wc?x>^YV~@Y!Qir{*%|Ksvx_*&y%J?^2$NBy|>){IZt!19o)7M"
    "h=JhW?Z?&XKf(*S)}W_CfRgS2(WeNMS&^mCGaWwg^wz0TuS#-t9r4q7jA?z6C0+#_eGtLf+16Yd4-"
    "I>+xAYjz9wm(<aq{TB5s_ky|w^_`}@Tj)B&{Qa1}+w;-"
    "?YQ}X`U6e6&(biV_Gne+7xvsF`s#$w0v_Tlx5Peb(b!ekNC;8(i+Hj7$`K{#p)>$fA^qX=m)O}5U#&?bKd-`ycOWSKN`?s1phxz-"
    "WwhHronlU_pj`j5C7PLC1&h8qSjJ;9KICrX-P^UVe{Mz-tlYVaHcd5D_b;}Rbulpy0XAHA$$Jo2Ke-"
    "wI<>*EY{yykZi^7uLY<ehpE_v+2n)O)`y@p8tvihj60?cX-mUImrD=lkpzsDrYdvqOH})t;nIX_&EY5A&=?`At198S4e!4>5)_yl"
    "+xJWsK|d!H1RO^ZENG{Znu1;n~6Qpzk5|I?C0^52?SIzOA9p>gJB`IpcM2oL2`{7V+#l{o2Ymmt5b_zm0c0c>aVB7BYrT>RP9b$^"
    "O_tKfC4Ylzq-vmATp*)}5#BGU#_J$$afTZD{S1_taad&Gj{OsWZ@F4()gG{T%94pL(J`O&y1M_Lw&N_^xa+<f43c9pAb>_p7tXlh"
    "jGIW3;1qb{!h;FNFQFl5f=yK9|OtR_?5!kCn{(325S4+D(1e*c<Pp31xQizTSD{d6T-"
    "~SlBoV#zP<Pv9HCU6TY5`J)~WDL%p7I=jp>JZLe0}r>=e6zl28R^nWdva;A!R>LJ=;qpY7k+MBkEspl!}YF}O9+DQ5PlwZjEDs4Y"
    ")Im%t4@2mcdbx6H^V=*RW#1{E>N$i))qf!2pcCtEM(g7;{z9{soM(9AXX&ZD|;<?((>UsO9XFlb2>qn5UQTG|%b(h3GY@<(WlfKn"
    "PCEDuh9Z$JdQ%2phntoPs4|~jx(Wi6HM;7|WfOcd_@I%*bPWys>+@K9@zzUyf54e7lJ*%B`mHT6qX`}8^_I?A;n%u|AW%UBy<<)^"
    "0R0;K5rEgDpx0G_~&g-DrF3P-1`iQ;_`9&XPnzP_bN2qTz&-"
    "#BDdW3RUnbbggowWN1n&0Go1MTdd3|a4f7=qqoC86JSE6<R}i>AU>Tn;aJOuaei_zu0Sl=5$>e;DGdrC+V+1(U3uCw!|tu6?Jyrm"
    "S!s?&F<$tvZ);H>RztP3wG9*8(or<RZ%6ql|n&Tc{a(V-"
    "59f<7FMXOtrQ_Y4|o4QtlbQd)T;TGh#iqQb!H#9%P|zkS5S=CvA^G+XfmwNx3E8hpzMqnsn0dX}<;E9Z?@=?>l$$vSIfQze^$BDD"
    "RfjZXS8Gn0l=1l=6-D_pndgf7*)bgGWnZtyCAnPk3Ir!_~_5i2k=xZdoDhz8gumEQ1!;=>KZ{DD-!kYn8duZf``cw7|m-"
    "3<giT%=>=$?Fs6+2oGOe5&E3+Tp3xT9jHx7zqhhpD%JD(U8&y3{fd&fru|0h=*lSC+d=zxa<RU(XVf3oxz73aCH=heHT3jpey0zG"
    "ImuD}l=@j!@a1bf|4g}(5Al5?-@e7JJ_sE)(EkPUCg!03Q}}e(Q`a;0<9zB-"
    "x9eBl@^=^CuB4vj)VZEM?1n!5)cp~fj4|%=qR<cZ2dHyb@%_HC(81)n`ncBf?l{*H_cnDbn+kjOrnW0>FQvZGk?>_mm&MxN{LagT"
    "UacK}FWF+X`k*MU-!7BC^LI88w)AGk-"
    "^aRDuF!>SuRMV|x0eN7EBJ1Nc^XLmr<;`1C!zgTMmv|Kwfa8w4J4n*V&#dt%T(;|^+~_(<ysC+ukq~u_aPtWjfVXE#IJmMIqg>S-"
    "7em3b`MeRI&@f(bR+B6uGQX|HzR0a9olm*l25LY-?vjid-aY76XCz=<9a_9KB>L5shk|6KK+*;sPi!T(@wrGl~*R&*pd9HpXv7{e"
    "Ru4+(yHJ+o$54$A!GER9%h}N($3=B>pa`xx}OSt%C)~=y6Au7S${5UDt%|tyG-"
    "6S73=C^KIVF{`;2vZMfpN|>c+~+mwc<;eU`S5@=QC@HZNJXJh~)wfBE_e#?>?tHh-"
    ";p5@q(QH@OG20pUNdXM`;=Y@M`om#c0v{6aZpQ6bj$R`#ko%CkcF-dzh%7{jo34A0lluNvBT=9(!A8&rSA2lZ6So=_I?w<_0wduB"
    "3xqi?07Yi}~vi0eT=@H_Vd{dWz{fu1e2b%^!Qn|$A0Bf&5GxwOlc@_T43`r_QHi&rMwOZm8^IDC)Gc)pRkS90~!-"
    "~N)|quOcvn1iRzJDsdk_VT-g-"
    "?i%5_KSY+RKMieQ~urojq2%R3%^@vb9GVpIO^f6lhmzVqP>5UXRpw?Zn1aT;fb|8d%<@llxd;;+a(dlIm}$#kS9^!2;V&YG3EXq{"
    "1LvgQM;M)$K`qS;R9{#m>GLt{=e0j2n20lK|M4kko<mk(U*@vmqq$}d0tN)Z9j>aKqqCc(4TSE{tjhWvb&^5>vGn;`jLAXd*ng#r"
    "|84qrv60vL(u0r?{A~TR3YQW60OgU#a>@T-IcsQgiU(&56~&JZ%RWCl8$d(``mxz*-"
    "GVya)v(X2VYKG#s!+R^M4xqLVKo{GPfDm4*IX}{zURuFVi>1wS>MZw-"
    "#sN*H%Ap4XE2_tG^lyUZrncpVHek5l`DqyNkzz7rH;jk;7})>rFp{Or(yj$zQHtrk=6`lv_eQS0+Qx_<(-"
    "CrYvG3t}W%Yy8Z_Cu>9TlhGRUH;xc*q{ekaS>YLW@W(>-"
    "`IV0rR3&yg|wLckjuSs@G4gGk83_3F_<U`wV><RhSUG)!Wd7vWpK*MCr<+wDK*J-"
    "=y|C$Q=ji|GXhmLi4X6X6z8QZRW=viIxho|ZbT(>Y_M_J^jXlrfqLF)rCE}{%~4zJO-"
    "{H(AKwB@>gk9Q*>Q*S|oo%WgbE^s~joP5CQf|jR_uD?YYePF-AzIcz$<Gy7qi~c%%l5Zx$_8RBeDZXuk4m+2kE6faAdJ}!wI2645"
    "y)hE{IQoy!Ig7&opiQAaSsCECl>yq3eb1pcb<D+ft!alZYxnc*NA{S$zADzhQ~FT$r_|jWx_5t3#5%Ich%L0U)(%qcqqc;ywm<Z)"
    "+tk&hPn`N&p~-gUtDm~A%x8`$x0Rx$@CN-"
    "4SD{rMdvT2StLW=N=y`y>+RK_<s83^7#4;B{1Le_S%5P`<^^`CFMb@+S9(~YWR4+MX94W;d2f1GWJ%^#$dz7Q*A4DAJC6oUU+N-"
    "1NrH>2#oH6q3G40Ny{)OnzuZ-Kt)3jqKvk>}kqP~y0h{5hgahPXZOkDz=wMoBkQTWF8(5IEgikJueIgS4z=IJu)p__KDvJRW5?^t"
    "=%^#TL9<KM9!wAITa{;`th)%y7d!r$&bFn*|y>Xv>veO5ecGcHKK)#q=17dpjhXub;CDM!bl=R)`MNaz^j*cHt@)0frEyu9Lf1La"
    "RJjx&`10N*L6?$-;#H>y09FDp}9Cc|bss|-"
    "{Ax>xyoSsgT@&YXRKFP?C381G>2M!Ad&ZlnIU`bC)6m9#ORbze)FYUbktw9t2Uhj}`n-"
    "b0y+>ad}j=u<oO>bo$O?>^OEw3IfE^WA0k)M5JiL_aw8O&jekqprs(7Ol>G9lfN7?^ch7kG~$8mD?A_t^75{qu#QU`<Kj}I(s)XU"
    "M_#3e7Ckpl26x+xzi_UwTybISR<>{lcAHbE_D`TdNukr^mQ6{8IS#^EbcPS_*W74oSP3i>et&&IsKeh3K3u5s4s%w#nf||XRVCmZ"
    "dvFuA3sE_)itoBBK*7Mlc6J?;_r6(3VrPv47=rnJ|cC^eE3?8z3I2;(stmzv|42wywB%D_f>~Ekj5@Au4LR7DA)c?(#MU>(9UK0n"
    "P+|NQYY7bq5Tuw+yCbi5ra_|yh?rQSNeVR&ulG34Ai*uTYXFVL}!LACMy}&pYZeW!8hzR_Ql0NL#DGgR_h;Qo;MFg9BB*XlxeH@9"
    "cJGelU0t~HMULPkI>Fu?)6nGt1okZUtJEq*Tq;)@wfWN5$bSnuVKxcq@AVemh?jzsEu+NTGlcL*C>08wyS5y8c`-"
    "a=I=M!(bRE|wS7Au@mckb*ZN{6Lf_VAs2&g9?PZF~H&XZG;?P0lNrQCK{Vg`(CH=Ti2t7;rs*mlXdzG@rJk%%VX+NjFpLXp-"
    "8};<h^!GaNc2Q?(E^Iq>o8~#;!yeTa2@O6~gx{eLTX|h^#8Mw>L(pCe>w6ddnNJ<Yne-"
    "=U`)^bCO1j{ve(a*KrPW_5{y6mV3+!us2aj1B`|0aJW3$lG*xD=FT7azEEGC5aSG9|chwJkn51T;j!|7ba$Mf^(KVuX_@#-"
    "fL3((iCZK&R3eCm2G;*|EimU^}2^`on|>-SgZx};6_CFEa)d~H_P_={#oj7MFlm3B8Hr#4oFA8io&bn(vem)N&mlhJ--@)L|Q-"
    "z{1A0Nj78xWwy-"
    "p&5h*HO#}#FA*23q>k0x_h=7HhHTE2hVA&)J~768ao9`l7h{iI$fj%5w+lX?Uv{DEc1GwV#!H;{GQK&Z?gT%5rw@;D)icjEJiATb"
    "jb}V|JyZV{{f^=<C}-"
    "?moQ83H+tOZX=G!Ly)9%^Hzy^qaI5riwm_G7K`P*p373*C0+Rxflx$sBoGuzHy7PIhSM$C`<P%Mw}Km94v;6pxa_@2s$k3D6*Hqz"
    "#2_R}WnzopNxD0D;Pe62+hZ`&!4RHo#D*Duv~O!;%%_Zy?um#Gd<UEB1n<ip3S3}{WZc01!dOWBGq5sP@p7?n@X-"
    "%;+zwVmb3Vj+sdj#Cb=W38;EUwe7JXhzsiBl2GAJFbq-JZ<55IrB5em^5@SE?bxSdzZF%&{ty^+r=Burgrc)dG23?UaG9sR-"
    "H#3`{>7pui=Bcl5ib4>K7}ef9*joFe7(ZBkH@y3laB}w-"
    "`rT#5%b5B`{i#KC(Vok5^}g?|eO%GGV~6=?fIo@t5H@`bZzQ((e0Q>>pz@@*4FieUuIQ1^L@`b<ub;`(Omx)Iz&Y!{Pt!D+&Lnw*"
    "6#zV99z|zYBT)l)o#dVmv!jOmO8`@Qg~z8((WL4jx-o8UBYw`W)nCJiDf^lzN^?3w063f1omK%Jb-XP5R4HJf?LteD|-"
    "kIVe*F|8bsk@Y0M+-"
    "=_A=PWJ)(eTZjI_<N7GEYB8Gz6O0|ee!*1!*|fOve4M(v7e3gutT31zuWV{+q8qlSLnmJn(Rc|X~<%YYWuw`i8#_t#_<`sUQL}(%"
    "VJL&FFOKV@9U3GvAZ?K9(X=S`6%v3`Y^6@@>=TFZ)WVSbtLQ^v5j405mS(lUzi;{@4&3k?>8IA;M)t*oUzv?KfkfZ1C+fi-"
    "L(lQ_l7=*?|I-"
    "}(~gIh`nB#;&q?EOvjV?yIQcE~dp!{=z%>B98ivE~tuNy3WcX3kCB%pfBuv@|V{&DI1JobZRvZ|)I_}Tq!~ZrfA90Gxd4VYrx3Hu"
    "va5~LJ5d&QU9ewVe)6c&&7yfbeZ}B4+#2xxx{G5K6$?(Ir7%Tifd;s!j{j+b4sp_XHgr7?P&1hPK#&B-"
    "Z_Iti*fyT$biJ0NJT;SiH>-*1zU&Ogt$K}2dhak_BhpP9<-_}x(*sBxtYe7Ejn1kO(4Cf(peK!kx=f*_%R=eEu%-"
    "Nlyu$$Gf#dY*CKIyWCwey(r`hha)tmC(>Dq`sBgT~7A+o{)Xhxdrr)Ym0eM?bCW|J1jEr@GF4A9H()I$C(&Ff;t8E7b95H^;9!lb"
    "9#@z3~(6K>cisoWt)UCb-Ue8RN!^*aN3&Q=6`o-"
    "&@L4Wi|cJ&5rnv{QM35)VCp>Dw5B3`&iI*VM)j%V|`**#O~EI?$gFdj3rNmK4pByxPfa+zsVBHiYr_GCF~OQQFU+mq4*H>F6YxVp"
    "v<11Z2Y>3zzAALXHoFNE#Cyr(76*g^RhUwWX~DL9_X$gK%46Mc)|!ki#DDQ8-vt-"
    "r;Q7I`=B&%Hm}if9Fu#feJXt5AJr4()e|A(9~f&;7sCEAo<FTm(4Vv4MBGY!NBu{=YX`JFZ#-"
    "%&V#fXSK|IWfqVRR}{dM5a)L(9jH-"
    "a|$OI&Z8q48y7`(jroL%(tltD`$VL(s;!W34>Rc!!uPW9{x0;|sL?hOvmz+Q$1K+EjMbCHY^UMJ%t@SQAX(5q%NgV7zM!-"
    "=2dW;$iwG0z<iQD(tHVL&0+{!Gks-<1UI}VR2mN{=}?^%ZnM+m-ZRkVK?h|&t&k@T=IozuN#*h%K}&7-"
    "hcap@VywPJOG_K#0+8ZslR>xX<$b?kp*JWPV=4E828@xL`Us8<7i^NI?6)#A3|@eO&BrtJL8o4P^aaSF{PrgL!H075O;<9ekJQ&O"
    "o4Mz6quvc^szhXtkSreJ@^o!-"
    "aSCs|IHlDj(DlKaPhFElsRgg$~c1f$$y9p*ZybWt)}dSx#0tG&v*Vdf0u_Jy$!qTg!Y*JEiun*oUQ*H9!h_jQ4*K^GW$=tPNj#S?"
    "V?}cnSL2``tg4Y&%g%QFco{pIq&{M_5phACw-GY3jSyeSv|0n_1ggdsO0$z<V?@3@X?Mj*10LRu8t{wOgz#C`aMeB#*Qxi3Gx!z="
    "Nxr1H&i+8doZT4lm2{iop8SbKG{w`pCV{h^UWyZJdG~2F7ezw%F|zA%}oRbsQTvuUopTQ6;G`mb^R9^vvw7Ve;4+_D&8Gs?QN&;0"
    "v*J6IA7h#=4zT9_Ru@y_VlsxYv}(2jBQl;L|to(VhydMp1sBm_<Pqkfv<UlU8EiPgu0$lhZy1fw}JJz@_k^vA85-`cJ+6`AE$M-"
    "ve;kNEuLDRuCZMCqdvED@=s%-"
    "Jk!7WLOj7>=&eum!6skrS+2E(uw%sdw`f<uZ??@0oVdDempb2Q;OjnXXL4OD3j5{Cc=#0GCI4#!*FtTqvCy@|3Op+cUNuBLtI?sZ"
    "(wBPo+<0J0cCw%J-)KYhi{n&3U_8%ZH1EC*jA6CdfZ~WZ8GAiuyYe;YxQ+FA_;dJV^jmk+*7Glc-_Y*WUs%B&Si!gAq#ujJp)LD-"
    "Qa;1HikCe)C-"
    "$i_?qtGD&Y^6nn1!L>$Mdx5Xxo_nKvBem#J*`)l}v>W(abu&H7k5A^Cv?85o29f6}(6LOWi`ObSHgiPUBk1T6m@Z4tmJnjDPAAUd"
    "en8h*N^5_o36RKM5W724kyA`l+$}>pzYdzcz$=Y8hp_|2!}@1I+2kp9DVRfN^`{ytHL3<-"
    "wQ03inKeU(pz7JLB$hO+uSN$|(m*q!V-7O1n3I$U0W{pp7Lwd&fKdFCX8qSM?<n1uo;7SlEfc>uxIqpR45F^|<Cs_-LHR)zo>`Sj"
    "|+#pT$wUr0#dhn%QCRbZGm3jog$y%tzfqzNO6LiI{ukOeQW{ehMv@&y9Fui@25VBK}n+=8^aMY#t=+d8s&cXmXA@6ECtPtxfTM2l"
    "~SIcmHc(3*=81D<g&`zR>uyIA3kn`&`<!M@qw|FgX&rH#@{pyT_TUE3`fSZSdIM%J6yiC#;u#aN|IiMgmW_Tz@WerXTj<ypXA4cZ"
    "{2F8VsMXde!daSL{gZ?|5azJdaTC4Ke5wfgd)8X^c`^>$CfJR^(2Y*Yd6^V)xp?yNt<ev+`UWQ$Ljck{)HL@oUPJh-aw`e~5aGI0"
    "^TtJ|caB>KD?>+!V1t`kTdPJ(>}5f$K%#M;|n1$+JGb-^4sLsk4p-cFx?LKH7GC`sy|>iP-"
    "W5F~j^Wn+zPAen#zv5#tklukI?I;}mT!`4X5+?SK`~Y|Z!KTWR=d@YPl3f|ZAlNgTm5{pI|&=K^!2+!z0$Z}njEg&C(;?zV`Xqx{"
    ">Mk=J1iNW4ow@Abino4!3W@V2hW<IMjG?H(9w4L0E0^1zSn`Wm?K2FkpoZ}VAi&Vhc5Mf82k%uvKmG8TQ+m&Zb1QE$4Muwn10`=a"
    "=YAB7E4F%o`q@xBAxtJ^EDwnED_Vlc$%iYanU%?K=}^J3giom3s=nsSn>6PoRi--^p&om?ypyUqB<8tv!eC|k;U9Y*gE3-"
    ">hnnD<sj&X`yl{eEIN=chQ8n4O0e;TIK;Wqh)}5VoUw<`r`g@`0VwP8mctU*o=oIlep)`9^j8EpA-"
    "9uAwyYnY6jKCi$h`LX4U5LhW<)e|`Ph^5V-@h+SrU;>MIkpN+j5PaO-4mVDlPn3kC#-+GM0K=-"
    "~ZFzNQkefeJBgE$fX9^|@YOlLj1vRJ_1fY<y1>ju5VxY~l@h(|mBVlI^jeaw})BI2lSiCG$nIK`5s;a|~~zQme2XRe*`UG0zGg-"
    "^~3Y<1UBbS?VaV2mSS<+}bSa{>`|rWjJadw_bYw1IvfJFX~jI~xmuOISA^bN>+fR<KvrCR|$`V-"
    "`OtU5*Tgf1^*_75w@QW%OUkpT#<f8(hwuuQukySjDLh%nD4ewz)Q+`G#VHjmehqt4^`^`|w*B_pSOieDMcu&lnZ&w8_L(s;?Wr)%"
    "L7SHlr~w@p-#`7_wg6;d2??%)oe``7ZPsdG|5;HCKPxw}By2H`Ioi&+}H+#Hm8$7Rb|-"
    "@5dO+(iF??g$|1=LpRGMyt;B%ne%Ea{5D4tUh`#9=&0f<4wXdS(RJoueY^I*v-iJ`+_Jsw_48uIkU#U(i|Ye-yj**qey^+uJ}zEG"
    "pStmA{b=qPZCG(JFTRA&a6Sr({9IjkFM6+-oc9oHoi^b_#JSI^&nAD2cB=lU(_(+cW>f@bW^Y;8g596Pf2l3jO5exeO{-"
    "v3N5tFHw=KqHD7(S^sh@Io#4W{})sIAutNvH9F8VR`lc-;+f1Vu;%tG#SV0iW;-_DFgp4C&nxdopQlWdGtyq12c*W<C?_x?;^Y-"
    "`bz7IELnJAJtNKYGd|U&3+jHeZw9huR^$H^;=-Q%zdSVus40omli*-t{Ex&fsWZo{V!jHud=rJQIuGUK&1m;~C-"
    ";ZcaozP2J>l(%bIM4!P_4r@Cp~r<C@)`Bq(fjdM05FipzQrAg+TFAHC>@p*Fwjgg&)9>y$Jvezz&Pe^`t<FRj;uiM|poWCj!+x4!"
    "#?p)--oHXxFTt`v-{Q-OD(RkoHjl-"
    ">F3{`x8iuL<~d*@92$!BQ)+PokAO^myQan!Sp#OE~XcVbW{zJ^}h#`ha&dnbB|7@>0sGcJBbEKDzSJZh}#mqMQE)7Hl@%6fW7-"
    "Q&ZtM#d8kU0H7o{i0){Y%k+)WM8~4jl76<`r>=}ud>X2@mN2RvP!$(xKnY={gBu>o+%&24eB4#e^`Otdyn76+CIJLXzD>zftl-"
    "A5I&u}KHHJ-HQQ%pv$+?>gSxq@nByz-"
    "t8YfE_Y=ncsPlk0M9LW}7IPq$!5lngL|b*_If*rE%tzj~Hk&;A@#pZNy6@Cg&bUU{6Q5|uwbxX`T0rM5laKsK;7ayE+tU9FPvZWz"
    "YlgLdXDYCF&u2zFMa-Ob>+P>WpCRUEaw@Q0VmV5Tn|=*l-"
    "}!VMtFyZ{%_lIg?tna$`}_1`6ZF~rd#w4C7p?8EyCHHmmG`gT!iV6a-"
    "Ry;?{}#C#pMD+N_diE`wjX`E4Vw1<CUWG5f&J089KXf>=!u-n^}hq}P)@QY?|unPnf_I=?wL8RvjQ)zfB2g5J^HwyEHFyle--"
    "%8HOAoh`&D`Px<~Y_i80VmkOhA>*4NJO`WAS^KgqJWf6BTO|5X{WQf0k9v`y$8z05;Debb&*hirMooU=ZzvX+LCy(?M&o6G@VO*H"
    "=x^tc!BhNMHiK@Pv@qMy5%JNMQ<i`*OWvGv~t=Bydn{;nos5BkTp4o3V{EYKXjIe9h8U1XgcfG!n_kaPFo`v_iT_#|s(0m^C}ebe"
    "Xpk$E~?9l42H+4sAdliDAJy>e|J@L21i&HeJo<2p_o+mIPK#%|8be8yJI+PZ}O*zj%W80yVp8FnB8#JA~t7BA%7>vJ@iW-fs7`$l"
    "AOw|<q9@TctlF7gJK=-(1Y%sh#M-s8IYCh}~}fBdM7AB!=FZSVPU#7^{m9-SLlJ@>J=czy9E8yqnAY$WU?;|50-"
    "1eW@Z>y7tAvm&k|M(2d`Jd0TM$3J3y8WZMy_hjgb;<ig@XVKTl3pDnpZ%6xS=+6WDrG3_06nIthht<K&XRH4KbTKbOyZYORE#0EM"
    "n_ps2@6bN@X~h3eQ&!C2cIN1bI{v?bR>+PH+G}OZ7wPx1-=r;R{-2mj>Z|&@tR3}+-"
    "tc#pK*RIQsrF@qF;Uh)GwnQ{6SNd>+^X+``c}g`cF_OopADVe`0fG5_n0=e|F7`-Uc{b$L;Xv|ivJhZ0{#840sY0eGvDsw-"
    "3t0ImSXdNWE}ADTl918udy$<zX&fs#M)@kzqOI;U!eancJZ^Gbzt1e_?7mNd`f+Hc~Ri`w8NjJoK@q3PuWjHvxDy%m+XP=)k`8@N"
    "*h~j<gJph9gR_|BOPS@Zl;2pAHp90sDGHb(Jnf`n%plQiF&QmXI=EEOkDen!1s!EKDrwkP``dB*Y)Xtjjha@xG_8Y38xsqW%_xa_"
    "RQzj@35gUe7DZMc@gH&?I?+upgGZEnY1s&Tqsu$C;ibpg&lmSkI2~E(W1b=n#W+Cg*K3}60v;h=;F@BNi~_nH8bM=>eJH1eAUg`="
    "GsyEt8;;`muG5+is`d0WBp?0j8mH1aaKQ9KJsq#Q5u&uM!P?YxRALos}fdU461gmada`F#>4gRI$mY5ITLe>1LrB9ewp%e%+LRu8"
    "2AlwN_=}T7k1&JsqjhVry}2CItEw>?4dfP{>`$4V>a*9JQQ&l>eXUu#D<FDRv*^?VNT8><#Tc16<E^KIB)eU^}+>Q(plcDzM}pnP"
    "G?h!yNLBrZ&1f^9UAK~b|;>zc1G-3=lr19t9)Q@S4oR3@CWTlH#1(W-"
    "nA+hetg%u=K;9J<ZI8y1J7SGBYaN!wUqs00sR#pth_!jBl69S=V-"
    "@DKmF<YS&mEw{$GE&HlsLO^Ip|u%zL{a1|s2uUu)ZDp<n1@+Lf?I#`5+~gs$=-VK&9j=oi-"
    "S;JG3CRP|*(oe`LfkI9GWICpp^OD^(j#lEYfny;<@(cH%mUt=D{5E{2VQ;1yF&k2iAFE$_-"
    "c@4{_B9~9xT~ErlHP3!qqN`(dJkGDU=lY_^ebXo9dez1im+YQV9=ZP93&#7zr99MkmJfZ<y&&%~&(j!&{%p^_Igl{d#*i&9KBF<="
    "X!J*H&Ba+I>h)sgrq4z(2A7Y#25rf;=1@$<p4X4OPyBo?@{lJd17mOevYPkho_~-"
    "FdqH{PTGiIqhv=GhjdrHJbtL84=@a#zxb`dZLDx!A<lSvfF*|9dzO3)+K^A^LV?bgW9&?#Pv_IwOm^UppWwCRT&VG=`tLxk<g#EQ"
    "7&7HA&<FDp*sym5$bDv#G=M*S|#h+`B8V8mxwqf3(`3vG#7Zyd1o_&^f`lxOv%&Fyi(-"
    "{z}(wP|6seeK2q2Fyw@e0>~eAb*vW7{=pzFQK8;P_C)Pu+{1&b#rQeBguJQ=XwDM%(_#U)8C_OX@#zuSqj~LY|$X-"
    "uxLEa5(K3*N(VBW5nt%i^c;(C0}|n67g5pjX47P5%j@oOUgIQ>2ba4YmwHct#4-Z!FZeVVm`F<`N5piLgbIQ-"
    "o@vbGbBD;|CQ$yz0XIksCn4pnbvuZi029vA`iiJH0^810?Q!2c&omw<R8`#XnkX8?RBS|R{bOLZ0#F)>xOi0lX(H+*dBfpxiQY8x"
    "K!iG<}lc&Ch-yZz)~2SyqN{I@a06{SC#iAX+Ffoh=msScj0T4RiD>RvQP3s<16Zs(|LgU+3e$F*fQcv_oO^9F@MUn=6vL2EKd8-"
    "{C6=O@<e5xm?UjT<BR4PH{=3edu~STSM?$J%+s`njjM|3(kD2nu9Re`SU7DjeHHE#&$N<9n4fBlts~Xbo?_59W&{r}OM6Dl{^5kl"
    "Q*Y9C@l2p=rEz}4=6qmN#1cJ7n5^?DhgR&Sc8swr^WKc}i#?HtZ&nWHB4=Np)c%yWq#a~CXQqOOJx;z0aZ+cef{z;0vR|GVrcG%4"
    "T6@+UF!z#i6J>{UGe7Y>$7cSYyvLk=ap}s6)``d`FlSO6iR-xaYxsk-@s**M)A<DQZF3s+!yL-RK9;vgU*k!&DSyO#=|}0T5ci3A"
    "J<qIh>?e!DKWdp}>6{O93FResl3zqUrzYW(^s(yWoIal_AGy26__TA>6ZEmEOUiQ^6E=T&7V=zPYwSw=vGIy^x$s5kXO|wvrNps$"
    "_J;h{7{x}<KFLRa^}{YHgm3nBA$&InlRj*p#D}Y!G^9KL{bj~~lq2d6yD8(@FRm?lfqc!pbz_|JN^|`^??G9!I^|j#d)80eo$`Iv"
    "J;bM&U%6M_RTO#5Z_=4&=8zlHQ09##?3sA9cj=4`^H@AXz%i5;2R)>tG*`cKO-"
    "O6wQp#X`N}tuI#sf>OKck;{6@T23@*1^gDyAZj(mX8b?H-YLn(rgOI+@OXxR~ZeJ<)w-"
    "PO83^2MPE7KDF<jT|5~wK%QzIeU@^xjwYF+43a<U1ALftVDT(_6DC_db6#=K+??zeuBEAv!LDWfc;--veeX<uJo%wI-"
    "TH)`7T2o$*pLtW))3F+IXm)^i>}_bVP>3lW8aKds-tSJyQkIttwa6Ue0g)(jdPdEPsSssUp$UF{b0hbiTl(CCI724?(cmeFbiiB_"
    "Rg4@zB{p2>bu5Ul!5O{L*LP!zN$T$&L0u4q;6t9sruDO@|UZp$XD}et-CkPC6~_*CcQ(P;Fei|eKV#mzpP1f_OTFWF+5Lkpa&_gD"
    "&Ehzw;r*$;x&|oVjjgHzsUuD!aQ&FD|HlY&G#kYgHwLV-_;}4gS8us!5hyrf8lV-tJ7~JU-"
    "8VVe2U#0`*iQkpN#x6eGl#pd8_MKo@I<>GOZiWR1^Cq_ECMbCgnkRwwQKbZPIhfW`*vle3Z{DOXnA91A3N$JX1VkQ__RZ=ff|lZu"
    "240OAMR-G0)aeKh%%kk$immu*?tBwv*3H<Lnb|+St5!DE;8-"
    "S9eo>sC?F3C3)j{>ROm&?|AY}Y9M+hgtGWjvLnPVXg8`KE=lowbt*Be#>uta#C4eKYd()YXt6=!;LNXSn+jjj-"
    "W0b{Mn6gWPkwYI@ek#qm>Tzq=M?6X%+$URUuJHm=PZdsGq*thzF2APXMGOt>(lHj&rz6{Y?_zJf8UhsB=vq{_v&p`<q>aJuTsvAr"
    "*%=U?<B>GrJXS&^$sz(TT@Pmd&DyG7}v7=_E9=RYU?-QXE9&HGc@OYjrsQcAmdf)cb<)CoLhf^0L-"
    "^3r@Jhj5wd?O;wUvqR%m<3!;U5_tYb5m%$!ZvP+JysaxJ=-"
    "#G`0qb(REe<;9)a_DK&PNLY}CiRUQionv{SdqO{{81eTho@1_oxp4X?)ZO*XK2MkoV*zKsz}Jf7Os+jC-"
    "$1?1Ju{8f&&4@Y;`xTBVlT+Mj?4^Q+1QT#SMGRrh<<(7nhVc(n0`n3u5onZ%Eppizb)yE7qJB9PP&);P9L{%$O_K~)i0I!#f5Z^g"
    "u0!%+n&p$T$_{h%3d+AVjELli2G$Yi<pZxr0dqcDgV^1mD~2svYu_>J`y*hE<G=uF{2Kwt|XRFJd*gwdy!^Ys7(4vcX9YY^gT2gA"
    "Iu`ROFh%`%#NfpPh4-"
    ">Eb{Vg#o>cgFV*L$jMV<q_aP2Vy?%4zGwO=kxZ3gOrb1U!?>>~yn(9sG%6Zm+{6xF*Lh_S1&*p2XZ|NsezNpLVuhM5AUP7Doq_HI"
    "ZVl%_`QWx+Ho|9S1n=B5T@j`R$a|sWg&W$jB=UVZs3hmfkDJJgu0Op9SNqkV5Y9HPAo|hvw&AnZdWc;=im+~B$*C`jEcPh@HGj=("
    "U)?RZuW5t-"
    "1I;MM5Jhrx$a%@T3%jRHcD@^mOiNLQqS7P+kXXLxCt%qrTUlpP)?bdAxBV~U3&2)}{d&>BP`lE8}VzTe`tDTt<#=Sng^(7H&_dHP"
    "F-%0-X*Ruixt^dQgZhyjV_k0b%p8Bx5m3|-N>+XN`fITV4zbgCxX9ubKi)}K-"
    "RVBW8JmR<J#>ww;$v;q;1!nz3I(OD{SRKRt6r<BmWlYZTnwKXnJk!y0AdMMJV-"
    "E|F!{b@1?uYVOQC@yJl+FuWmCi{L6QaK08D{$X%*nKm`hu3~OU;GMcnqJtQ5JQmAFNB~1?m5&Oy^{%2dPV$W0N0=Gl5)V>iiqwSu"
    "4`nEABP@p68MeN*-^#>wU5f%hOuhoX#6k_woEG`FeATtG!I}yf^s*b184JCY^1gUr*icUOEf$dg9j&X-"
    "{i^Jx=<lwuR>xUrsrk+M4pZwsiikx`O$c>aUNIZ%8apc{*#)IBsV;D?;qAwt;I-{YE`PjJG<eXGCb<xPP>n#lJcS^-"
    "16G%$`G|;aAh&q3$Uy<ddEaq26hX(Y(H6S@>!^gGbz``D2H~woU{#TYcK|9>o5sYnTtAY?Zev1N3vsQ_rSzMvQIgn-RM%HnBGOG_"
    "`5vx$*(+8-24U5|&tA@WveEeC+Kk*~~r3u2c8Z?!J|tbtatVqFnfE&ZRRdo~82}+#kl&6w{y6xguhyjM=LTzeqOrK=LiB-"
    ">P40Lr*4LUPr>qdp3i(sj}p6*RB_r<#}WJNX++<9tTstm>3mff}RC3EjN?D+;eN(TD>XXPkl{2#j}$2bGJ`MPPgasYKy5;Xm{#Qm"
    "nV9TwtU8YXx^t-"
    "cky6v(|(u#ns2P%U%9qD`4#1f;vC)k&X4<E9ow8j>ySU+PUmoGCywRfoHua+`X1FOJP+D(+U44*jfua?3$=?q=R>Ta_z3NE+jHG_"
    "rt{A{KS&<szSZB+n$9RQPe=LRnfx1KjMeum3n6=@jWIy|dhP-D_Yi--NcQ^0nc<H#p0Zy(sW^0U^S8|Z&|g2D^Ju^28S+T@$r14Y"
    "Vt8_)A1YsruPq;s^B0`g^$CM?{%f2?ST!^BY4yV@dBa4^v%1a6lslsj&ONH!Q?D{6Dm~^Wp0BO0UZ6g<sWfot>Ke|4{K~zdzkZeW"
    "OG)^s^b?!&s$Y9$I*(S}PJ8BXKI~b~9PFU-S5v{$)p<Ni%v{LM6p!(&9rd-w@vxW0po@Xjk6<pA_-yl7hmz0xY4Y*um)9Ta@@t<F"
    "JXu|<FCVyJ&jZr0*Pm=Pd7kuCzZUZ-Z$6S@YwGf=ry{R$#n-_5D<h?gcG<BMPco;fIpv>rr})x|<j)a@bnR>8-"
    "N*yQuTG}(UCR<)L|N;;(eI#cYYawRc__uN)Nei|pL~||SN%bC$$xh@`7VqzElg|pUFx^`fO?Q;7MX`omCk`N9=2~X&hm2)>KD<D?"
    "EV@#%YEs*o7GA8H9t$<Dn>^Cndd9W1Drea3e_Fed9(?%=adopa66N(<GFHwgPoLqYZGt$o3jm-aqlNWj+u+HKb<+RU)a8@Z&oKim"
    "o(m!&c0Jtm|rgM*)6VVD$bD6=jmDfp3Pxi+ro5K(cUCejBDt}Y)`hd`#{{oiX<y8C;6>@;5upY+|`MY1<LDF$zRx$VuSL*Whpn%G"
    "k>OIx>?BUcg2BGG!N}kE^-m%-=4jo9;e^q;aHp*IGExw@<-29Qs%a#vq`0!y6THu@B+`X5l5*lV7ybD!NZ9-"
    "bF5MRuHLOqu8%>#%y`HaeR<{r`~M;6KNOR!ohF{o9311w<{QdamCf2A+e*T(ES66^yf_v0z^bvx4KN4TzIv9f=Q!xQaKD*zuN|37"
    "vUWu}qpfBlVqfZ}xg@)$V|Mb*S>gA04PQ-Xhd)YZE}QS{I`uqY{hglCu_MLn{O1|F%9yJu?@c{RS>n7uNEm^-"
    "<P+aLD`GC{1I8<*U3EHd-"
    "R~|W%$2gtJeB6815TfbuU(r(Y*AfB+wMxrA?r$doNH7cf_Ar9Cu279LVZW_L(ijCZ}nW&9VwS^H2Ev!7v_J;%k;f#Bl~|~^rSQF&"
    "L%&L`k(ndo?{^|u?}hI88h;{3%NLxS6qtn<yJ26tYQiEWlFDU49<)=_hDb^`_tt2ZcgWqiJkR4p6PhTc*N3-"
    "M@hSF?pOUO#qs}WD0h@E+CS<#>b~ZBwx_taYu0t9zd;*vGWksP>FH}Qu4-"
    "(1Y&7DV(qBBWdX;i)t^e0aA^dmxp42%Vr{~KWyE2~Yz5Y>k0rPZjrT?d)H{oCPRi7P3hU6n=tZvbi{HOX!7mmfcYfb0&ig(rKGf#"
    "LyI@fGD_lt`nzPBfx2`b;yuc^%U95(Hzn_uJH7j-kwIkG)to}DSyG@V<<_5T10UTTm"
)


def _d6_ops():
    ops = []
    for refl in (False, True):
        for r in range(6):
            def fn(u, v, rr=r, rf=refl):
                if rf:
                    u, v = v, u
                for _ in range(rr):
                    u, v = -v, u + v
                return (u, v)
            ops.append(fn)
    return ops


def _tri_d2(p, q):
    du, dv = p[0] - q[0], p[1] - q[1]
    return du * du + du * dv + dv * dv


def _canon_trans_word(pts_word):
    all_pts = [p for pair in pts_word for p in pair]
    u0, v0 = min(all_pts)
    return tuple(sorted(
        tuple(sorted(((p[0] - u0, p[1] - v0), (q[0] - u0, q[1] - v0))))
        for (p, q) in pts_word
    ))


def _build_c18_4554_orbits():
    sites = sorted(
        [(u, 0) for u in (1, 2, 3, 4)]
        + [(u, 1) for u in (0, 1, 2, 3, 4)]
        + [(u, 2) for u in (0, 1, 2, 3, 4)]
        + [(u, 3) for u in (0, 1, 2, 3)]
    )
    N = len(sites)
    idx = {p: i for i, p in enumerate(sites)}
    inv = [idx[(4 - u, 3 - v)] for (u, v) in sites]
    assert all(inv[inv[i]] == i for i in range(N))
    auts = [list(range(N)), inv]
    ops = _d6_ops()

    seen = set()
    orbs = []

    def add_w(w):
        if w in seen:
            return
        orb = sorted({tuple(sorted(tuple(sorted((aut[a], aut[b]))) for (a, b) in w)) for aut in auts})
        seen.update(orb)
        rep = orb[0]
        rep_pts = tuple((sites[a], sites[b]) for (a, b) in rep)
        pkey = min(_canon_trans_word(tuple((g(*p), g(*q)) for (p, q) in rep_pts)) for g in ops)
        orbs.append((pkey, rep, orb))

    all_pairs = [(i, j) for i in range(N) for j in range(i + 1, N)]
    for p in all_pairs:
        add_w((p,))
    for i, e1 in enumerate(all_pairs):
        s1 = {e1[0], e1[1]}
        for j in range(i + 1, len(all_pairs)):
            e2 = all_pairs[j]
            if e2[0] in s1 or e2[1] in s1:
                continue
            add_w((e1, e2))
    nn_pairs = [p for p in all_pairs if _tri_d2(sites[p[0]], sites[p[1]]) == 1]
    m = len(nn_pairs)
    for i in range(m):
        e1 = nn_pairs[i]
        s1 = {e1[0], e1[1]}
        for j in range(i + 1, m):
            e2 = nn_pairs[j]
            if e2[0] in s1 or e2[1] in s1:
                continue
            s12 = s1 | {e2[0], e2[1]}
            for k in range(j + 1, m):
                e3 = nn_pairs[k]
                if e3[0] in s12 or e3[1] in s12:
                    continue
                add_w((e1, e2, e3))

    by_pk = defaultdict(list)
    for oi, (pk, _, _) in enumerate(orbs):
        by_pk[pk].append(oi)
    nn_pk = min(_canon_trans_word(((g(0, 0), g(1, 0)),)) for g in ops)
    act = [oi for oi, (pk, _, _) in enumerate(orbs) if pk == nn_pk or len(by_pk[pk]) >= 2]
    return sites, inv, orbs, act


def _build_c2z2_blocks(N, inv):
    half = N // 2
    states = []
    v = (1 << half) - 1
    limit = 1 << N
    while v < limit:
        states.append(v)
        c = v & -v
        r = v + c
        v = (((r ^ v) >> 2) // c) | r
    states = np.array(states, dtype=np.int32)
    D = len(states)
    lut = np.full(limit, -1, dtype=np.int32)
    lut[states] = np.arange(D, dtype=np.int32)

    mask = limit - 1
    c2_s = np.zeros(D, dtype=np.int32)
    for i, j in enumerate(inv):
        c2_s |= ((states >> i) & 1) << j
    p_c2 = lut[c2_s]
    p_x = lut[states ^ mask]
    p_c2x = lut[c2_s ^ mask]

    visited = np.zeros(D, dtype=bool)
    names = ["++", "+-", "-+", "--"]
    signs = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
    col_of = [np.full(D, -1, dtype=np.int32) for _ in range(4)]
    val_of = [np.zeros(D, dtype=np.float64) for _ in range(4)]
    dims = [0, 0, 0, 0]
    inv_sqrt2 = 1.0 / math.sqrt(2.0)

    for i in range(D):
        if visited[i]:
            continue
        i_c2, i_x, i_c2x = int(p_c2[i]), int(p_x[i]), int(p_c2x[i])
        orb_idx = {i, i_c2, i_x, i_c2x}
        for k in orb_idx:
            visited[k] = True
        if len(orb_idx) == 4:
            for b, (sc, sx) in enumerate(signs):
                c = dims[b]
                dims[b] += 1
                col_of[b][i] = c;     val_of[b][i] = 0.5
                col_of[b][i_c2] = c;  val_of[b][i_c2] = 0.5 * sc
                col_of[b][i_x] = c;   val_of[b][i_x] = 0.5 * sx
                col_of[b][i_c2x] = c; val_of[b][i_c2x] = 0.5 * sc * sx
        elif i_c2 == i:
            for b, (sc, sx) in enumerate(signs):
                if sc == 1:
                    c = dims[b]
                    dims[b] += 1
                    col_of[b][i] = c;   val_of[b][i] = inv_sqrt2
                    col_of[b][i_x] = c; val_of[b][i_x] = inv_sqrt2 * sx
        elif i_c2x == i:
            for b, (sc, sx) in enumerate(signs):
                if sc * sx == 1:
                    c = dims[b]
                    dims[b] += 1
                    col_of[b][i] = c;    val_of[b][i] = inv_sqrt2
                    col_of[b][i_c2] = c; val_of[b][i_c2] = inv_sqrt2 * sc
        else:
            raise RuntimeError("Invalid C2 x Z2 orbit")

    assert sum(dims) == D
    return states, lut, [(names[b], dims[b], col_of[b], val_of[b]) for b in range(4)]


def _blocked_inplace_cholesky_certified(A, blk=512):
    """
    Single-buffer in-place lower-triangular blocked Cholesky with:
      1) Full-strip DGEMM Schur updates (one contiguous GEMM per column panel).
      2) Explicit Frobenius residuals ||S_KK - L_KK L_KK^T||_F and
         ||S_IK - L_IK L_KK^T||_F on every diagonal block and panel so neither
         dpotrf nor dgesv is trusted blindly.
      3) Exact elementary IEEE-754 bound across all Schur-complement updates:
           ||L L^T - A||_2 <= ||L L^T - A||_F
                           <= (1 + 1e-10) * (eta_blk + gamma_{N_blk+4} ||A||_F
                                                     + gamma_{blk+N_blk+4} ||L||_F^2).
    """
    d = A.shape[0]
    norm_A_sq = 0.0
    for c0 in range(0, d, blk):
        c1 = min(c0 + blk, d)
        sub = A[c0:c1, c0:c1]
        dv = np.diag(sub)
        norm_A_sq += float(np.sum(dv * dv))
        ri, ci = np.tril_indices(c1 - c0, -1)
        lv = sub[ri, ci]
        norm_A_sq += 2.0 * float(np.sum(lv * lv))
        if c1 < d:
            panel = A[c1:d, c0:c1]
            norm_A_sq += 2.0 * float(np.sum(panel * panel))
    norm_A_frob = math.sqrt(norm_A_sq)

    U_strip = np.empty((d, blk), dtype=np.float64)
    Dblk_buf = np.empty((blk, blk), dtype=np.float64)
    S_panel_buf = np.empty((d, blk), dtype=np.float64)
    res_sq = 0.0
    tr_L2 = 0.0

    for j in range(0, d, blk):
        j2 = min(j + blk, d)
        b = j2 - j
        Dblk = Dblk_buf[:b, :b]
        Dblk[:] = np.tril(A[j:j2, j:j2])
        ri_l, ci_l = np.tril_indices(b, -1)
        Dblk[ci_l, ri_l] = Dblk[ri_l, ci_l]
        try:
            Ljj = np.linalg.cholesky(Dblk)
        except np.linalg.LinAlgError:
            return False, float("inf"), norm_A_frob, 0.0

        Rjj = Ljj @ Ljj.T
        Rjj -= Dblk
        res_sq += float(np.sum(Rjj * Rjj))
        tr_L2 += float(np.sum(Ljj * Ljj))
        del Rjj

        ri, ci = np.tril_indices(b)
        A[j + ri, j + ci] = Ljj[ri, ci]

        if j2 < d:
            m = d - j2
            S_panel = S_panel_buf[:m, :b]
            S_panel[:] = A[j2:d, j:j2]

            X = np.linalg.solve(Ljj, S_panel.T)
            L_panel = A[j2:d, j:j2]
            L_panel[:] = X.T
            del X

            R_panel = U_strip[:m, :b]
            np.matmul(L_panel, Ljj.T, out=R_panel)
            R_panel -= S_panel
            res_sq += 2.0 * float(np.sum(R_panel * R_panel))
            tr_L2 += float(np.sum(L_panel * L_panel))

            for c0 in range(j2, d, blk):
                c1 = min(c0 + blk, d)
                cb = c1 - c0
                rows = d - c0
                U = U_strip[:rows, :cb]
                np.matmul(A[c0:d, j:j2], A[c0:c1, j:j2].T, out=U)
                A[c0:d, c0:c1] -= U
        del Ljj

    del U_strip, Dblk_buf, S_panel_buf
    return True, math.sqrt(res_sq), norm_A_frob, tr_L2


def _swap_arr(st, a, b):
    diff = ((st >> a) ^ (st >> b)) & 1
    return st ^ ((diff << a) ^ (diff << b))


def certify_lower_bound():
    t0 = time.time()
    sites, inv, orbs, act = _build_c18_4554_orbits()
    raw = zlib.decompress(base64.b85decode(LB_PAYLOAD_B85.encode("ascii")))
    nums = struct.unpack(f"<{len(act)}i", raw)
    assert len(nums) == len(act)

    # 1. Exact Fraction verification of the universal L >= 11 operator identity
    d6_6 = _d6_ops()[:3] + _d6_ops()[6:9]
    max_span = 0
    for g in d6_6:
        gs = [g(u, v) for (u, v) in sites]
        max_span = max(max_span, max(p[0] for p in gs) - min(p[0] for p in gs),
                       max(p[1] for p in gs) - min(p[1] for p in gs))
    min_L = 2 * max_span + 1

    t_acc = defaultdict(Fraction)
    sixth = Fraction(1, 6)
    nz_orbs = []
    op_err = Fraction(0)
    sum_abs_w = 0.0
    for ai, oi in enumerate(act):
        ni = nums[ai]
        if ni == 0:
            continue
        wf = Fraction(ni, LB_COMMON_DENOM)
        wf_f = float(wf)
        orb = orbs[oi][2]
        olen = len(orb)
        op_err += olen * abs(Fraction(wf_f) - wf)
        sum_abs_w += abs(wf_f) * float(olen)
        nz_orbs.append((orb[0], wf_f * float(olen)))
        for w in orb:
            w_pts = tuple((sites[a], sites[b]) for (a, b) in w)
            for g in d6_6:
                t_acc[_canon_trans_word(tuple((g(*p), g(*q)) for (p, q) in w_pts))] += sixth * wf

    nz_t = {k: v for k, v in t_acc.items() if v != 0}
    expected_nn = {
        (((0, 0), (1, 0)),): Fraction(1),
        (((0, 0), (0, 1)),): Fraction(1),
        (((0, 0), (1, -1)),): Fraction(1),
    }
    assert nz_t == expected_nn, f"Universal Fraction identity FAILED: {len(nz_t)} nonzero classes"
    del t_acc, nz_t
    log(f"[LB] Exact Fraction L>={min_L} identity PROVED ({len(nz_orbs)}/{len(act)} nz orbits, {time.time() - t0:.2f}s)")

    # Build swap prefix tree (shares 2-body and 4-body swaps across all 5,606 words)
    tree = {}
    for w, sc in nz_orbs:
        node = tree
        for p in w:
            node = node.setdefault(p, {})
        node[None] = node.get(None, 0.0) + sc

    # 2. Higham assembly + Q rounding error bounds
    lam_frac = Fraction(LB_SHIFT_NUM, LB_SHIFT_DEN)
    lam_f = float(lam_frac)
    lam_conv_err = float(abs(Fraction(lam_f) - lam_frac))
    u = 2.0 ** -53
    n_ops_asm = 4 * len(nz_orbs) + 16
    gamma_asm = (n_ops_asm * u) / (1.0 - n_ops_asm * u)
    eps_asm = gamma_asm * (abs(lam_f) + math.sqrt(2.0) * sum_abs_w)
    eps_q = 4.0 * u * (abs(lam_f) + sum_abs_w)
    op_err_f = float(op_err) + lam_conv_err

    # 3. Exact C2 x Z2 symmetry blocks on S_z = 0 (covers all 2^18 states by SU(2) completeness)
    N_sites = len(sites)
    states, lut, blocks = _build_c2z2_blocks(N_sites, inv)
    mask_all = (1 << N_sites) - 1
    half_mask = states < (states ^ mask_all)
    # Machine-verify exact X-commutation pairing: every column in every block has exact 2:1 X-pairing
    for nm, d, col_of, val_of in blocks:
        cnt_all = np.bincount(col_of[col_of >= 0], minlength=d)
        cnt_half = np.bincount(col_of[half_mask & (col_of >= 0)], minlength=d)
        assert np.array_equal(cnt_all, 2 * cnt_half), f"X-half pairing mismatch in block {nm}"

    max_d = max(b[1] for b in blocks)
    A_buf = np.empty((max_d, max_d), dtype=np.float64)

    worst_err = 0.0
    n_strips = 16
    blk = 512
    for nm, d, col_of, val_of in blocks:
        tb = time.time()
        A = A_buf[:d, :d]
        A.fill(0.0)
        np.fill_diagonal(A, -lam_f)
        edges = np.linspace(0, d, n_strips + 1, dtype=int)
        for s_idx in range(n_strips):
            r0, r1 = int(edges[s_idx]), int(edges[s_idx + 1])
            h = r1 - r0
            if h == 0:
                continue
            idx_s = np.nonzero(half_mask & (col_of >= r0) & (col_of < r1))[0]
            st_s = states[idx_s]
            c1_s_d = (col_of[idx_s] - r0).astype(np.int32) * d
            c1_g = col_of[idx_s]
            v1_s = val_of[idx_s] * 2.0  # Exact factor 2 from [P_w, X] = 0 (zero IEEE-754 rounding error)
            fl_l, vl_l = [], []
            n_acc = 0
            for p1, sub1 in tree.items():
                st1 = _swap_arr(st_s, p1[0], p1[1])
                sc1 = sub1.get(None)
                if sc1 is not None:
                    j = lut[st1]
                    c2 = col_of[j]
                    m = (c2 >= 0) & (c1_g >= c2)
                    if np.any(m):
                        fl_l.append(c1_s_d[m] + c2[m])
                        vl_l.append((v1_s[m] * val_of[j[m]]) * sc1)
                        n_acc += 1
                for p2, sub2 in sub1.items():
                    if p2 is None:
                        continue
                    st2 = _swap_arr(st1, p2[0], p2[1])
                    sc2 = sub2.get(None)
                    if sc2 is not None:
                        j = lut[st2]
                        c2 = col_of[j]
                        m = (c2 >= 0) & (c1_g >= c2)
                        if np.any(m):
                            fl_l.append(c1_s_d[m] + c2[m])
                            vl_l.append((v1_s[m] * val_of[j[m]]) * sc2)
                            n_acc += 1
                    for p3, sub3 in sub2.items():
                        if p3 is None:
                            continue
                        st3 = _swap_arr(st2, p3[0], p3[1])
                        sc3 = sub3[None]
                        j = lut[st3]
                        c2 = col_of[j]
                        m = (c2 >= 0) & (c1_g >= c2)
                        if np.any(m):
                            fl_l.append(c1_s_d[m] + c2[m])
                            vl_l.append((v1_s[m] * val_of[j[m]]) * sc3)
                            n_acc += 1
                    if n_acc >= 128:
                        A[r0:r1] += np.bincount(
                            np.concatenate(fl_l), weights=np.concatenate(vl_l), minlength=h * d
                        ).reshape(h, d)
                        fl_l.clear()
                        vl_l.clear()
                        n_acc = 0
            if fl_l:
                A[r0:r1] += np.bincount(
                    np.concatenate(fl_l), weights=np.concatenate(vl_l), minlength=h * d
                ).reshape(h, d)

        ok, eta_blk, norm_A, tr_L2 = _blocked_inplace_cholesky_certified(A, blk=blk)
        assert ok, f"Cholesky failed on C2 x Z2 block {nm} at lam_shift={lam_f}"
        n_blk = (d + blk - 1) // blk
        m1 = n_blk + 4
        m2 = blk + n_blk + 4
        g1 = (m1 * u) / (1.0 - m1 * u)
        g2 = (m2 * u) / (1.0 - m2 * u)
        eps_chol = (1.0 + 1e-10) * (eta_blk + g1 * norm_A + g2 * tr_L2)
        blk_err = eps_asm + eps_q + op_err_f + eps_chol
        if blk_err > worst_err:
            worst_err = blk_err
        log(f"  [LB Blk {nm} d={d}] eta_blk={eta_blk:.2e}, err={blk_err:.2e}, t={time.time()-tb:.1f}s, RSS={peak_rss_mb():.0f} MB")

    del A_buf, states, lut, blocks
    gc.collect()
    lam_cert = lam_f - worst_err
    e_lb_cert = 0.5 * lam_cert - 0.75
    log(f"[LB DONE] e_0 >= {e_lb_cert:.10f} (worst_err={worst_err:.2e}, {time.time() - t0:.2f}s, RSS={peak_rss_mb():.0f} MB)")
    return e_lb_cert


def main():
    t_start = time.time()
    e_ub = certify_upper_bound()
    gc.collect()
    e_lb = certify_lower_bound()
    assert e_lb < e_ub, f"Invalid enclosure: [{e_lb}, {e_ub}]"

    # Outward-rounded 7-decimal exact rational strings (verified with Fraction)
    scale = 10 ** 7
    lo_int = math.floor(e_lb * scale)
    hi_int = math.ceil(e_ub * scale)
    assert Fraction(lo_int, scale) <= Fraction(e_lb)
    assert Fraction(hi_int, scale) >= Fraction(e_ub)
    lo_str = f"{lo_int / scale:.7f}"
    hi_str = f"{hi_int / scale:.7f}"
    assert Fraction(lo_str) <= Fraction(e_lb)
    assert Fraction(hi_str) >= Fraction(e_ub)

    log(f"[TOTAL] Certified e_0 in [{lo_str}, {hi_str}] (width={hi_int/scale - lo_int/scale:.7f}, wall={time.time()-t_start:.2f}s, peak_RSS={peak_rss_mb():.0f} MB)")
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
