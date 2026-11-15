"""Spike (general curves, foundation 1; untrusted): integral-basis maximality certificates over
A = Q[x], and a mirror checker.

The producer runs the Round-2 iteration (Pohst-Zassenhaus) from the equation order of a curve
f(x, y) = 0 (f monic in y over Q[x]) and emits a witness-only certificate. The checker verifies the
hypotheses of `Spike.Maximal.eq_integralClosure` (spike/general-curves/MaxOrder.lean) by
multiplications and comparisons only (rule 9c; no gcd, no HNF, no division except exact checks
replaced by multiplied-back witnesses):

  (c1) the basis b (coordinates in 1, y, ..., y^(n-1), entries in Q(x)) is closed under
       multiplication: b_i b_j = sum_k m_ijk b_k with m_ijk in Q[x] (witnesses m);
  (c2) T_ij = Tr(b_i b_j) from m; disc = det T; p^e = q disc (witness q, e);
       s p + t p' = 1 (p squarefree: (p) radical);
  (c3) the trace radical I = {c : T c in p A^n} is spanned by G: witnesses U, V, Ui, Vi, D, g_i:
       U T V = D diagonal, U Ui = Vi V = 1 (unimodular), g_i = al_i p + be_i d_i, g_i | p,
       g_i | d_i; then I = V diag(p/g_i) A^n and G = V diag(p/g_i);
  (c4) I^k in pO: every product of k columns of G (as elements) has b-coordinates p * (witness);
  (c5) O/pO -> End(I/pI) injective: Phi (coordinates of b_m * G_j in the G-basis, witness C with
       G C = coordinates of the product), and Psi with Psi Phi = Id + p R (witnesses Psi, R).

Usage: ~/venvs/risch/bin/python -I maxcert.py [--selftest]
"""
import itertools
import sys
import sympy as sp

x = sp.Symbol("x")
WEAK_C3 = False   # negative-control switch: drop the gcd Bezout check (a weakened checker)
QQ = sp.QQ
A = QQ[x]                  # polynomial ring (sympy PolyElement)
K = QQ.frac_field(x)       # rational functions


def Aof(e):
    return A.from_sympy(sp.sympify(e))


def Kof(a):
    return K.convert(a)


def is_poly(k):
    """k in K lies in A."""
    return K.denom(k) == K.one or K.denom(k).is_ground


def toA(k):
    assert is_poly(k), k
    return A.from_sympy(K.to_sympy(k))


# ---------------------------------------------------------------- the curve: K[y]/(f)
class Curve:
    def __init__(self, fexpr, name):
        self.name = name
        Y = sp.Symbol("y")
        P = sp.Poly(sp.expand(fexpr), Y)
        self.n = P.degree()
        cs = P.all_coeffs()
        assert cs[0] == 1, "f must be monic in y"
        self.a = [Kof(Aof(c)) for c in cs[::-1]]     # a[0] + a[1] y + ... + a[n] y^n, a[n] = 1
        self.fexpr = fexpr

    def mul(self, u, v):
        n = self.n
        prod = [K.zero] * (2 * n - 1)
        for i in range(n):
            for j in range(n):
                prod[i + j] += u[i] * v[j]
        for d in range(2 * n - 2, n - 1, -1):         # reduce y^d = -sum a_k y^(d-n+k)
            c = prod[d]
            if c != K.zero:
                prod[d] = K.zero
                for k in range(n):
                    prod[d - n + k] -= c * self.a[k]
        return prod[:n]

    def mulmat(self, u):
        n = self.n
        cols = []
        for j in range(n):
            e = [K.zero] * n
            e[j] = K.one
            cols.append(self.mul(u, e))
        return [[cols[j][i] for j in range(n)] for i in range(n)]

    def trace(self, u):
        M = self.mulmat(u)
        return sum((M[i][i] for i in range(self.n)), K.zero)


# ---------------------------------------------------------------- linear algebra over K and A
def kmat_inv(M):
    n = len(M)
    Mi = sp.polys.matrices.DomainMatrix([[K.convert(e) for e in r] for r in M], (n, n), K).inv()
    return [[Mi[i, j].element for j in range(n)] for i in range(n)]


def kmat_mul(X, Y):
    return [[sum((X[i][t] * Y[t][j] for t in range(len(Y))), X[0][0] * 0 if X and X[0] else 0)
             for j in range(len(Y[0]))] for i in range(len(X))]


def amat_mul(X, Y):
    return [[sum((X[i][t] * Y[t][j] for t in range(len(Y))), A.zero) for j in range(len(Y[0]))]
            for i in range(len(X))]


def ident(n, R):
    return [[R.one if i == j else R.zero for j in range(n)] for i in range(n)]


def adiv(a, b):
    q, r = A.div(a, b)
    return q, r


def row_hnf(M):
    """Extended row echelon (HNF-like) over A = Q[x]: U M = H, U unimodular (with inverse Ui).
    Returns (H, U, Ui)."""
    m, n = len(M), len(M[0])
    H = [r[:] for r in M]
    U = ident(m, A)
    Ui = ident(m, A)

    def rowop(i, j, c):          # row_i += c row_j
        H[i] = [H[i][t] + c * H[j][t] for t in range(n)]
        U[i] = [U[i][t] + c * U[j][t] for t in range(m)]
        for t in range(m):       # Ui: column_j -= c column_i
            Ui[t][j] = Ui[t][j] - c * Ui[t][i]

    def swap(i, j):
        H[i], H[j] = H[j], H[i]
        U[i], U[j] = U[j], U[i]
        for t in range(m):
            Ui[t][i], Ui[t][j] = Ui[t][j], Ui[t][i]

    def scale(i, c):             # c a nonzero rational
        H[i] = [c * e for e in H[i]]
        U[i] = [c * e for e in U[i]]
        for t in range(m):
            Ui[t][i] = Ui[t][i] * A.from_sympy(sp.Rational(1) / A.to_sympy(c))

    r = 0
    for col in range(n):
        if r >= m:
            break
        while True:
            nz = [i for i in range(r, m) if H[i][col] != A.zero]
            if not nz:
                break
            piv = min(nz, key=lambda i: H[i][col].degree())
            swap(r, piv)
            done = True
            for i in range(r + 1, m):
                if H[i][col] != A.zero:
                    q, _ = adiv(H[i][col], H[r][col])
                    rowop(i, r, -q)
                    if H[i][col] != A.zero:
                        done = False
            if done:
                break
        if r < m and H[r][col] != A.zero:
            lc = A.from_sympy(sp.Poly(A.to_sympy(H[r][col]), x).LC())
            scale(r, A.from_sympy(1 / A.to_sympy(lc)))
            for i in range(r):
                q, _ = adiv(H[i][col], H[r][col])
                rowop(i, r, -q)
            r += 1
    return H, U, Ui


def smith(T):
    """U T V = D diagonal over A, with inverses: returns (D, U, Ui, V, Vi)."""
    n = len(T)
    M = [r[:] for r in T]
    U, Ui, V, Vi = ident(n, A), ident(n, A), ident(n, A), ident(n, A)

    def transpose(X):
        return [list(r) for r in zip(*X)]
    for _ in range(4 * n + 8):
        H, u, ui = row_hnf(M)
        M, U, Ui = H, amat_mul(u, U), amat_mul(Ui, ui)
        if all(M[i][j] == A.zero for i in range(n) for j in range(n) if i != j):
            break
        Ht, v, vi = row_hnf(transpose(M))
        M = transpose(Ht)
        V, Vi = amat_mul(V, transpose(v)), amat_mul(transpose(vi), Vi)
        if all(M[i][j] == A.zero for i in range(n) for j in range(n) if i != j):
            break
    assert all(M[i][j] == A.zero for i in range(n) for j in range(n) if i != j), "smith failed"
    return M, U, Ui, V, Vi


# ---------------------------------------------------------------- the order and Round 2
def coords(B, Binv, v):
    """coordinates of v (power basis) in the basis B (columns), over K"""
    return [sum((Binv[i][t] * v[t] for t in range(len(v))), K.zero) for i in range(len(v))]


def col(B, j):
    return [B[i][j] for i in range(len(B))]


def structure(C, B):
    n = C.n
    Binv = kmat_inv(B)
    m = {}
    for i in range(n):
        for j in range(n):
            m[i, j] = coords(B, Binv, C.mul(col(B, i), col(B, j)))
    return m


def trace_matrix(C, B):
    n = C.n
    return [[C.trace(C.mul(col(B, i), col(B, j))) for j in range(n)] for i in range(n)]


def gens_to_basis(Gc):
    """Gc: list of coordinate vectors over A (spanning a full-rank module): an A-basis (HNF)."""
    H, _, _ = row_hnf([list(g) for g in Gc])
    rows = [r for r in H if any(e != A.zero for e in r)]
    return rows


def round2_step(C, B):
    """One Round-2 step. Returns (B', data) with B' the multiplier order (B' == B iff maximal)."""
    n = C.n
    T = [[toA(e) for e in r] for r in trace_matrix(C, B)]
    disc = sp.Poly(A.to_sympy(sp.polys.matrices.DomainMatrix(T, (n, n), A).det()), x)
    p = sp.Poly(sp.sqf_part(disc.as_expr()), x)
    pA = Aof(p.as_expr())
    D, U, Ui, V, Vi = smith(T)
    gs = []
    for i in range(n):
        g = A.gcd(pA, D[i][i]) if D[i][i] != A.zero else pA
        gs.append(g)
    Gm = [[V[r][c] * adiv(pA, gs[c])[0] for c in range(n)] for r in range(n)]   # columns: I-gens
    G = [col(Gm, j) for j in range(n)]
    Bi = kmat_inv(B)
    m = structure(C, B)
    # Phi: o (coords c in b) -> coords of o*G_j in the G-basis
    Ginv = kmat_inv([[Kof(e) for e in r] for r in Gm])
    Phi = []          # rows indexed by (j, l), columns by m
    Cw = {}
    for j in range(n):
        for mm in range(n):
            # b_mm * G_j in b-coords: sum_t G_j[t] m[mm, t]
            prod = [sum((Kof(G[j][t]) * m[mm, t][s] for t in range(n)), K.zero) for s in range(n)]
            cG = [sum((Ginv[l][s] * prod[s] for s in range(n)), K.zero) for l in range(n)]
            Cw[j, mm] = [toA(e) for e in cG]
    for j in range(n):
        for l in range(n):
            Phi.append([Cw[j, mm][l] for mm in range(n)])
    # kernel of Phi mod p: row HNF of [Phi; p I]
    stack = Phi + [[pA if i == j else A.zero for j in range(n)] for i in range(n)]
    H, Uh, _ = row_hnf(stack)
    Hn = H[:n]
    is_id = all(Hn[i][j] == (A.one if i == j else A.zero) for i in range(n) for j in range(n))
    data = dict(T=T, disc=disc, p=p, pA=pA, D=D, U=U, Ui=Ui, V=V, Vi=Vi, gs=gs, Gm=Gm, G=G, m=m,
                Phi=Phi, Cw=Cw, Uh=Uh, H=H)
    if is_id:
        return B, data
    # multiplier ring: {c/p : Phi c = 0 mod p}: kernel of [Phi | -p] via column ops
    N = len(Phi)
    big = [Phi[r] + [(-pA if r == s else A.zero) for s in range(N)] for r in range(N)]
    Ht, Ut, _ = row_hnf([list(r) for r in zip(*big)])
    ker = [Ut[i][:n] for i in range(len(Ht)) if all(e == A.zero for e in Ht[i])]
    basis = gens_to_basis(ker)
    assert len(basis) == n
    # new order: elements (1/p) * sum c_t b_t
    Bnew_cols = []
    for c in basis:
        v = [sum((Kof(c[t]) * B[s][t] for t in range(n)), K.zero) / Kof(pA) for s in range(n)]
        Bnew_cols.append(v)
    Bnew = [[Bnew_cols[j][i] for j in range(n)] for i in range(n)]
    return Bnew, data


def integral_basis(C, maxit=12):
    n = C.n
    B = ident(n, K)
    for it in range(maxit):
        Bn, data = round2_step(C, B)
        if Bn is B:
            return B, data, it
        B = Bn
    raise RuntimeError("no convergence")


# ---------------------------------------------------------------- the certificate and the checker
def certificate(C, B, data):
    n = C.n
    pA = data["pA"]
    disc = Aof(data["disc"].as_expr())
    e = 1
    while True:
        q, r = adiv(pA ** e, disc)
        if r == A.zero:
            break
        e += 1
    pp = A.from_sympy(sp.diff(A.to_sympy(pA), x))
    s, t, g = A.gcdex(pA, pp)
    # exponent k with I^k in pO
    G = data["G"]
    m = data["m"]

    def elem_mul(c1, c2):     # b-coordinates
        return [sum((Kof(c1[i]) * Kof(c2[j]) * m[i, j][s_] for i in range(n) for j in range(n)),
                    K.zero) for s_ in range(n)]
    k = 1
    while True:
        ok = True
        for tup in itertools.product(range(n), repeat=k):
            v = [Kof(e_) for e_ in G[tup[0]]]
            for j in tup[1:]:
                v = elem_mul([toA(e_) for e_ in v], G[j])
            if not all(is_poly(e_ / Kof(pA)) for e_ in v):
                ok = False
                break
        if ok:
            break
        k += 1
        if k > 8:
            raise RuntimeError("k too large")
    # Psi: from the HNF of [Phi; pI] = U [..] with top block Id
    Uh = data["Uh"]
    Nphi = len(data["Phi"])
    Psi = [Uh[i][:Nphi] for i in range(n)]
    Rw = [[-Uh[i][Nphi + j] for j in range(n)] for i in range(n)]   # Psi Phi + p*U2 = Id
    albe = []
    for i in range(n):
        Dii = data["D"][i][i]
        if Dii == A.zero:
            albe.append((A.one, A.zero))
        else:
            al, be, gg = A.gcdex(pA, Dii)          # al p + be Dii = gg (monic gcd); data g = gg
            albe.append((al, be) if gg == data["gs"][i] else (A.zero, A.zero))
    Binv = kmat_inv(B)
    one = [toA(Binv[i][0]) for i in range(n)]
    return dict(one=one, albe=albe, B=B, m={key: [toA(e_) for e_ in v] for key, v in m.items()}, e=e, q=adiv(pA ** e, disc)[0],
                p=pA, s=s, t=t, T=data["T"], U=data["U"], Ui=data["Ui"], V=data["V"], Vi=data["Vi"],
                D=data["D"], gs=data["gs"], Gm=data["Gm"], k=k, Cw=data["Cw"], Psi=Psi, R=Rw)


def check(C, c):
    """The mirror checker: multiplications and comparisons only. Returns a list of failures."""
    n = C.n
    fails = []
    B, m, p = c["B"], c["m"], c["p"]
    # (c0) b is a K-basis of L (det B != 0) and 1 is in the A-span of b (witness: coordinates one)
    detB = sp.polys.matrices.DomainMatrix([[K.convert(e) for e in r] for r in B], (n, n), K).det()
    if detB == K.zero:
        fails.append("c0 det B = 0")
    one = [sum((Kof(c["one"][k_]) * B[s_][k_] for k_ in range(n)), K.zero) for s_ in range(n)]
    if one != [K.one] + [K.zero] * (n - 1):
        fails.append("c0 1 in span b")
    # (c1) closure: b_i b_j == sum m_ijk b_k, m in A
    for i in range(n):
        for j in range(n):
            lhs = C.mul(col(B, i), col(B, j))
            rhs = [sum((Kof(m[i, j][k_]) * B[s_][k_] for k_ in range(n)), K.zero) for s_ in range(n)]
            if lhs != rhs:
                fails.append(f"c1 closure {i},{j}")
    # (c2) T from m: Tr(b_i b_j) = sum_k m_ijk Tr(b_k); Tr(b_k) from mult matrices in the basis
    trb = []
    for k_ in range(n):
        trb.append(sum((m[k_, j][j] for j in range(n)), A.zero))    # Tr(b_k) = sum_j coeff_j(b_k b_j)
    T = [[sum((m[i, j][k_] * trb[k_] for k_ in range(n)), A.zero) for j in range(n)] for i in range(n)]
    if T != c["T"]:
        fails.append("c2 trace matrix")
    disc = sp.polys.matrices.DomainMatrix(T, (n, n), A).det()
    if p ** c["e"] != c["q"] * disc:
        fails.append("c2 p^e = q disc")
    pp = A.from_sympy(sp.diff(A.to_sympy(p), x))
    if c["s"] * p + c["t"] * pp != A.one:
        fails.append("c2 Bezout (p squarefree)")
    # (c3) Smith witnesses
    U, Ui, V, Vi, D = c["U"], c["Ui"], c["V"], c["Vi"], c["D"]
    if amat_mul(amat_mul(U, T), V) != D or any(D[i][j] != A.zero for i in range(n) for j in range(n) if i != j):
        fails.append("c3 U T V = D diagonal")
    if amat_mul(U, Ui) != ident(n, A) or amat_mul(Vi, V) != ident(n, A):
        fails.append("c3 unimodular")
    for i, g in enumerate(c["gs"]):
        qp, rp = adiv(p, g)
        qd, rd = adiv(D[i][i], g)
        al, be = c["albe"][i]
        if rp != A.zero or rd != A.zero:
            fails.append(f"c3 g_{i} divides p and d_{i}")
        if not WEAK_C3 and al * p + be * D[i][i] != g:
            fails.append(f"c3 g_{i} = al p + be d_{i} (g is the gcd)")
    Gm = [[V[r][cc] * adiv(p, c["gs"][cc])[0] for cc in range(n)] for r in range(n)]
    if Gm != c["Gm"]:
        fails.append("c3 G = V diag(p/g)")
    G = [col(Gm, j) for j in range(n)]

    def elem_mul(c1, c2):
        return [sum((c1[i] * c2[j] * m[i, j][s_] for i in range(n) for j in range(n)), A.zero)
                for s_ in range(n)]
    # (c4) I^k in pO
    for tup in itertools.product(range(n), repeat=c["k"]):
        v = G[tup[0]]
        for j in tup[1:]:
            v = elem_mul(v, G[j])
        if any(adiv(e_, p)[1] != A.zero for e_ in v):
            fails.append(f"c4 product {tup}")
            break
    # (c5) Phi from witnesses Cw: G * Cw[j, mm] == b_mm * G_j (b-coords); Psi Phi = Id + p R
    for j in range(n):
        for mm in range(n):
            prod = elem_mul([A.one if t_ == mm else A.zero for t_ in range(n)], G[j])
            back = [sum((Gm[s_][l] * c["Cw"][j, mm][l] for l in range(n)), A.zero) for s_ in range(n)]
            if prod != back:
                fails.append(f"c5 coords {j},{mm}")
    Phi = []
    for j in range(n):
        for l in range(n):
            Phi.append([c["Cw"][j, mm][l] for mm in range(n)])
    lhs = amat_mul(c["Psi"], Phi)
    rhs = [[(A.one if i == j else A.zero) + p * c["R"][i][j] for j in range(n)] for i in range(n)]
    if lhs != rhs:
        fails.append("c5 Psi Phi = Id + p R")
    return fails


CURVES = [
    ("cusp y^2 = x^3 (genus 0; basis 1, y/x)", "y**2 - x**3"),
    ("hyperelliptic with a singularity: y^2 = x^4 (x^3 + x + 1) (genus 1)", "y**2 - x**4*(x**3 + x + 1)"),
    ("smooth plane quartic y^4 + x^4 - 1 (non-hyperelliptic, genus 3)", "y**4 + x**4 - 1"),
    ("singular plane quartic y^4 + x^2 y^2 - x^3 (one singular point: genus <= 2, so hyperelliptic)",
     "y**4 + x**2*y**2 - x**3"),
    ("trigonal y^3 = x^4 (x-1)^2 (x+1)(x+2)(x+3) (genus 3 by Riemann-Hurwitz; non-hyperelliptic by "
     "Castelnuovo-Severi (unverified), g > (2-1)(3-1); singular at x = 0, 1)",
     "y**3 - x**4*(x - 1)**2*(x + 1)*(x + 2)*(x + 3)"),
    ("monomial curve y^3 = x^7 (basis 1, y^2/x^4, y/x^2 type)", "y**3 - x**7"),
]


def run(selftest=False):
    bad = 0
    out = []
    for name, f in CURVES:
        C = Curve(sp.sympify(f, locals={"x": x}), name)
        B, data, it = integral_basis(C)
        cert = certificate(C, B, data)
        fl = check(C, cert)
        basis = [sp.factor(sum(K.to_sympy(B[i][j]) * sp.Symbol("y") ** i for i in range(C.n)))
                 for j in range(C.n)]
        print(f"{name}\n  rounds {it}, disc = {sp.factor(data['disc'].as_expr())}, p = {data['p'].as_expr()}, "
              f"k = {cert['k']}, e = {cert['e']}\n  basis {basis}\n  checker: {'ok' if not fl else fl}")
        bad += bool(fl)
        out.append((C, B, cert))
    if selftest:
        bad += negatives(out)
    print(f"{bad} failures")
    return bad


x_A = None


def forge_g_one(C, B, data):
    """Certificate for the equation order with g_i := 1 (claimed I = pO): Phi, Psi recomputed."""
    n = C.n
    pA = data["pA"]
    d2 = dict(data)
    d2["gs"] = [A.one] * n
    V = data["V"]
    Gm = [[V[r][c] * pA for c in range(n)] for r in range(n)]
    d2["Gm"] = Gm
    G = [col(Gm, j) for j in range(n)]
    d2["G"] = G
    m = data["m"]
    Ginv = kmat_inv([[Kof(e) for e in r] for r in Gm])
    Cw = {}
    for j in range(n):
        for mm in range(n):
            prod = [sum((Kof(G[j][t]) * m[mm, t][s] for t in range(n)), K.zero) for s in range(n)]
            Cw[j, mm] = [toA(sum((Ginv[l][s] * prod[s] for s in range(n)), K.zero)) for l in range(n)]
    Phi = [[Cw[j, mm][l] for mm in range(n)] for j in range(n) for l in range(n)]
    stack = Phi + [[pA if i == j else A.zero for j in range(n)] for i in range(n)]
    H, Uh, _ = row_hnf(stack)
    d2.update(Cw=Cw, Phi=Phi, Uh=Uh, H=H)
    c = certificate(C, B, d2)
    c["albe"] = [(A.one, A.zero)] * n          # cannot satisfy al p + be d = 1 honestly
    return c


def negatives(out):
    """Negative controls (rule 9, 9b): each must be rejected."""
    global x_A
    x_A = Aof(x)
    bad = 0

    class copy:                       # sympy ring elements are immutable: copy the containers only
        @staticmethod
        def deepcopy(v):
            if type(v) is dict:
                return {k: copy.deepcopy(w) for k, w in v.items()}
            if type(v) is list:
                return [copy.deepcopy(w) for w in v]
            return v

    def expect_fail(label, C, cert):
        nonlocal bad
        fl = check(C, cert)
        print(("ok   " if fl else "FAIL ") + f"rejected: {label}" + (f" ({fl[0]})" if fl else ""))
        bad += not fl

    C, B, cert = out[0]                 # the cusp
    # N1: the equation order (not maximal) with the maximal order's witnesses
    eq = Curve(C.fexpr, "eq")
    Beq = ident(eq.n, K)
    _, deq = round2_step(eq, Beq)
    try:
        ceq = certificate(eq, Beq, deq)
        expect_fail("equation order of the cusp (not maximal)", eq, ceq)
    except Exception as ex:
        print(f"ok   rejected: equation order of the cusp (producer cannot certify: {type(ex).__name__})")
    # N2: drop the prime x from p (p = 1)
    c2 = copy.deepcopy(cert)
    c2["p"] = A.one
    expect_fail("p missing a prime of the discriminant", C, c2)
    # N3: p = x^2 (not squarefree)
    c3 = copy.deepcopy(cert)
    c3["p"] = Aof(x ** 2)
    c3["q"] = adiv(Aof(x ** 2) ** cert["e"], Aof(4 * x))[0]       # keep p^e = q disc true
    expect_fail("p = x^2 not squarefree (p^e = q disc kept true)", C, c3)
    c3b = copy.deepcopy(cert)
    c3b["B"] = [[K.one, K.one], [K.zero, K.zero]]
    expect_fail("degenerate basis (det B = 0)", C, c3b)
    # N4: a basis not closed under multiplication (1, y/x^2), keeping the structure constants
    c4 = copy.deepcopy(cert)
    c4["B"] = [[K.one, K.zero], [K.zero, Kof(A.one) / Kof(Aof(x ** 2))]]
    expect_fail("basis 1, y/x^2 (not a ring)", C, c4)
    # N5: forged Psi (identity-shaped, zero padding)
    c5 = copy.deepcopy(cert)
    c5["Psi"] = [[A.one if i == j else A.zero for j in range(len(cert["Psi"][0]))] for i in range(C.n)]
    expect_fail("forged Psi", C, c5)
    # N6: forged Smith witness (V replaced by the identity)
    c6 = copy.deepcopy(cert)
    V6 = copy.deepcopy(cert["V"])
    V6[0] = [V6[0][j] + x_A * V6[1][j] for j in range(C.n)]       # an elementary row op on V
    c6["V"] = V6
    expect_fail("forged V (U T V != D)", C, c6)
    # N8 (adversarial, rule 9b): the equation order of the cusp with every g_i = 1, so the claimed
    # trace radical is pO; all other witnesses made consistent with that claim.
    global WEAK_C3
    c8 = forge_g_one(eq, Beq, deq)
    expect_fail("forgery: g_i = 1 (I := pO) on the non-maximal equation order", eq, c8)
    WEAK_C3 = True
    fl = check(eq, c8)
    WEAK_C3 = False
    print(("ok   " if not fl else "FAIL ") + "control of the control: the weakened checker (no gcd Bezout) "
          + ("ACCEPTS the forgery, so the Bezout check is necessary" if not fl else f"rejects it ({fl[0]})"))
    bad += bool(fl)
    # N7: k = 0 with I^0 = O claimed inside pO
    c7 = copy.deepcopy(cert)
    c7["k"] = 1
    C3, B3, cert3 = out[2]
    c7b = copy.deepcopy(cert3)
    if cert3["k"] > 1:
        c7b["k"] = cert3["k"] - 1
        expect_fail("quartic: k one too small (I^k not in pO)", C3, c7b)
    return bad


if __name__ == "__main__":
    sys.exit(1 if run("--selftest" in sys.argv) else 0)
