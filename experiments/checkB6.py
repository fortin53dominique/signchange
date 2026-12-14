"""checkB6.py -- piste B, étape 11 : le relevé (lifted map) de la condition
suffisante du Q-sous-différentiel, sur la relaxation par le comptage.

Pour un ordre σ fixé et un seuil t, chaque entrée manquante {x,y} est
dupliquée en deux copies y[x,{x,y}] (ligne de x) et y[y,{x,y}] (ligne de y)
dans [-1,1] : application relevée R^p -> R^n, p = 2|Z| copies pour |Z| entrées.
Le système linéaire L_t(σ) demande que chaque demi-ligne de S_t, lue en
s'éloignant de la diagonale (+1), soit non croissante (critère (a), i.e.
τ° ≤ 1 sur la demi-ligne, en version continue), avec les copies liées par
l'égalité y[x,p] = y[y,p]. On vérifie sur toutes les paires (instance, ordre) :

  1. relâché (sans les égalités de couplage) réalisable pour tout t  <=> (b) ;
  2. couplé réalisable pour tout t  <=> (c)  (pas de saut fractionnaire :
     l'arrondi y -> signe(y), 0 -> +1, est croissant et garde les contraintes) ;
  3. quand le couplé est irréalisable, un sous-système d'au plus deux lignes
     (x, y et la seule égalité de leur entrée partagée) l'est déjà : le
     certificat de Farkas est porté par une violation de (b) (une ligne) ou
     un conflit direct (deux lignes), comme le prévoit thm:resultB ;
  4. les multiplicateurs (duaux de la phase I qui minimise la violation des
     égalités) touchent toujours un conflit direct ; ils ne sont pas portés
     par les seuls conflits (duaux dégénérés), le certificat minimal étant
     celui du point 3 : une seule égalité, celle d'un conflit direct.

Usage : python3 experiments/checkB6.py  (numpy, scipy >= 1.9 pour HiGHS).
"""
import itertools
import random
import sys

import numpy as np
from scipy.optimize import linprog

MISSING = None


def punch(D, holes, rng):
    n = len(D)
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    rng.shuffle(pairs)
    E = [row[:] for row in D]
    for (i, j) in pairs[:holes]:
        E[i][j] = E[j][i] = MISSING
    perm = list(range(n))
    rng.shuffle(perm)
    return [[E[perm[i]][perm[j]] for j in range(n)] for i in range(n)]


def random_robinson(n, rng, maxinc=2):
    D = [[0] * n for _ in range(n)]
    for k in range(1, n):
        for i in range(n - k):
            j = i + k
            base = max(D[i][j - 1], D[i + 1][j]) if k > 1 else 0
            D[i][j] = D[j][i] = base + rng.randint(1 if k == 1 else 0, maxinc)
    return D


def random_any(n, rng, vmax=4):
    D = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            D[i][j] = D[j][i] = rng.randint(1, vmax)
    return D


def crit_n(s, D):
    """(n) : nesting monotone on known pairs, s an order."""
    n = len(s)
    for a in range(n):
        for b in range(a + 1, n):
            dp = D[s[a]][s[b]]
            if dp is MISSING:
                continue
            for c in range(a, b + 1):
                for d in range(c + 1, b + 1):
                    dq = D[s[c]][s[d]]
                    if dq is not MISSING and dq > dp:
                        return False
    return True


def crit_b(s, D):
    n = len(s)
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                u, v, w = s[a], s[b], s[c]
                duw, duv, dvw = D[u][w], D[u][v], D[v][w]
                if duw is MISSING:
                    continue
                if duv is not MISSING and duv > duw:
                    return False
                if dvw is not MISSING and dvw > duw:
                    return False
    return True


def half_rows(s, x):
    pos = s.index(x)
    left = [s[i] for i in range(pos - 1, -1, -1)]
    right = [s[i] for i in range(pos + 1, len(s))]
    return [left, right]


def build(s, D, t, rows, couple):
    """Linear system of the rows `rows` at threshold t.
    Returns (A_ub, b_ub, A_eq, b_eq, nvar, keys, coupled_pairs) or None when a
    constant inequality already fails."""
    n = len(D)
    var = {}
    for x in rows:
        for y in range(n):
            if y != x and D[x][y] is MISSING:
                var[(x, y)] = len(var)
    A_ub, b_ub = [], []

    def term(x, y):
        if D[x][y] is MISSING:
            return ("v", var[(x, y)])
        return ("c", 1.0 if D[x][y] <= t else -1.0)

    for x in rows:
        for h in half_rows(s, x):
            seq = [("c", 1.0)] + [term(x, y) for y in h]
            for a, b in zip(seq, seq[1:]):
                # b <= a  <=>  b - a <= 0
                if a[0] == "c" and b[0] == "c":
                    if b[1] > a[1]:
                        return None
                    continue
                row = np.zeros(len(var))
                rhs = 0.0
                if b[0] == "v":
                    row[b[1]] += 1
                else:
                    rhs -= b[1]
                if a[0] == "v":
                    row[a[1]] -= 1
                else:
                    rhs += a[1]
                A_ub.append(row)
                b_ub.append(rhs)
    A_eq, b_eq, cpairs = [], [], []
    if couple:
        for (x, y), i in var.items():
            if x < y and (y, x) in var:
                row = np.zeros(len(var))
                row[i] = 1
                row[var[(y, x)]] = -1
                A_eq.append(row)
                b_eq.append(0.0)
                cpairs.append((x, y))
    return A_ub, b_ub, A_eq, b_eq, len(var), cpairs


def feasible(s, D, t, rows, couple, want_duals=False):
    sysm = build(s, D, t, rows, couple)
    if sysm is None:
        return (False, None) if want_duals else False
    A_ub, b_ub, A_eq, b_eq, nv, cpairs = sysm
    if nv == 0:
        return (True, None) if want_duals else True
    res = linprog(np.zeros(nv), A_ub=np.array(A_ub) if A_ub else None, b_ub=b_ub or None,
                  A_eq=np.array(A_eq) if A_eq else None, b_eq=b_eq or None,
                  bounds=[(-1, 1)] * nv, method="highs")
    ok = res.status == 0
    if not want_duals:
        return ok
    if ok:
        return True, None
    # Phase I: minimise the total violation of the coupling equalities, the
    # rows staying feasible; its duals on the equalities are a Farkas-type
    # certificate supported on the conflicting entries.
    if not A_eq:
        return False, None
    m = len(A_eq)
    A_eq2 = np.hstack([np.array(A_eq), -np.eye(m), np.eye(m)])
    A_ub2 = np.hstack([np.array(A_ub), np.zeros((len(A_ub), 2 * m))]) if A_ub else None
    c = np.concatenate([np.zeros(nv), np.ones(2 * m)])
    r2 = linprog(c, A_ub=A_ub2, b_ub=b_ub or None, A_eq=A_eq2, b_eq=b_eq,
                 bounds=[(-1, 1)] * nv + [(0, None)] * (2 * m), method="highs")
    if r2.status != 0:
        return False, None   # a single row is already infeasible: (b) fails
    duals = r2.eqlin.marginals
    return False, {cpairs[k]: duals[k] for k in range(m) if abs(duals[k]) > 1e-9}


def direct_conflicts(s, D, t):
    """Missing pairs {x,y} forced to +1 by one row and to -1 by the other."""
    out = set()
    n = len(D)
    pos = {v: i for i, v in enumerate(s)}
    for x in range(n):
        for y in range(x + 1, n):
            if D[x][y] is not MISSING:
                continue

            def force(a, b):
                beyond = [z for z in range(n) if D[a][z] is not MISSING and z != a and
                          (pos[a] < pos[b] < pos[z] or pos[z] < pos[b] < pos[a])]
                between = [w for w in range(n) if D[a][w] is not MISSING and w != a and
                           (pos[a] < pos[w] < pos[b] or pos[b] < pos[w] < pos[a])]
                plus = any(D[a][z] <= t for z in beyond)
                minus = any(D[a][w] > t for w in between)
                return plus, minus

            px, mx = force(x, y)
            py, my = force(y, x)
            if (px and my) or (py and mx):
                out.add((x, y))
    return out


def run(make, ns, holes, trials, seed, label):
    rng = random.Random(seed)
    print(f"== {label} ==")
    print("n trous | inst | paires (σ) | (b)=relâché | (c)=couplé | ≤2 lignes | multiplicateurs ∩ conflits ≠ ∅")
    for n in ns:
        for h in holes:
            stats = [0, 0, 0, 0, 0, 0]
            for _ in range(trials):
                D = punch(make(n, rng), h, rng)
                W = sorted({D[i][j] for i in range(n) for j in range(i + 1, n) if D[i][j] is not MISSING})
                for s in itertools.permutations(range(n)):
                    s = list(s)
                    if s[0] > s[-1]:
                        continue
                    stats[0] += 1
                    rel = all(feasible(s, D, t, range(n), False) for t in W)
                    stats[1] += rel == crit_b(s, D)
                    cpl = True
                    two_ok = True
                    mult_ok = True
                    for t in W:
                        ok, mult = feasible(s, D, t, range(n), True, want_duals=True)
                        if ok:
                            continue
                        cpl = False
                        small = any(not feasible(s, D, t, [x], False) for x in range(n)) or any(
                            not feasible(s, D, t, [x, y], True)
                            for x in range(n) for y in range(x + 1, n))
                        two_ok &= small
                        if mult is not None:
                            mult_ok &= len(set(mult) & direct_conflicts(s, D, t)) > 0
                    stats[2] += cpl == crit_n(s, D)
                    stats[3] += two_ok
                    stats[4] += mult_ok
            P = stats[0]
            print(f"{n} {h:5d} | {trials:4d} | {P:10d} | {stats[1]:11d} | {stats[2]:10d} | {stats[3]:9d} | {stats[4]:10d}")
            sys.stdout.flush()


if __name__ == "__main__":
    run(random_robinson, [4, 5, 6], [2, 4], 10, 1, "Robinson à trous (toutes les paires, ordres à renversement près)")
    run(random_any, [4, 5], [2, 4, 6], 10, 2, "dissimilarités quelconques à trous")
