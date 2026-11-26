#!/usr/bin/env python3
"""
verify.py -- standalone brute-force verifier for the group-theoretical Gauss function

    S(G) = sum_{H <= G} |Aut(H)|,        f(G) = S(G) / |G|.

Python 3 standard library only.  All arithmetic is exact (integers and fractions.Fraction).
No randomness: the run is deterministic.  Every check prints one PASS or FAIL line, and the
process exits with status 1 if any check fails (or if any section raises an exception),
status 0 otherwise.  This script is independent of the Lean development: it neither reads
nor runs any Lean file, and it never uses a closed formula from the paper to compute S(G).

METHOD (how S(G) is computed for every group below)
  * Each group G is an explicit multiplication table on {0, ..., |G|-1} (identity = 0), built
    from cyclic groups, direct products, metacyclic presentations
    <a, b | a^m = 1, b^k = a^t, b a b^-1 = a^r> (normal form a^i b^j), or permutations.
    Every table is validated before use: 0 is a two-sided identity, every element has a
    right inverse, and associativity holds (Light's associativity test over a generating
    set, which is equivalent to full associativity).
  * All subgroups of G are enumerated by closure: for abelian G, by joining each found
    subgroup H with one representative g of every coset gH; for nonabelian G, by joining
    each found subgroup with every cyclic subgroup.  Both enumerations are exhaustive.
  * |Aut(H)| is computed for every subgroup H:
      - H nonabelian: depth-first search over images of a greedy generating set of H
        (images must have the same element order), extending the partial map through the
        multiplication table and pruning on any failure of the homomorphism property or of
        injectivity; every automorphism is enumerated and counted.  This is done once per
        conjugacy class of subgroups (conjugate subgroups are isomorphic).
      - H abelian: the isomorphism type of H is read off from the multiset of its element
        orders (which determines a finite abelian group up to isomorphism), and |Aut(H)| is
        computed once per type on the model Z_{n_1} x ... x Z_{n_r} (prime-power n_i) as the
        exact number of tuples (h_1, ..., h_r) with ord(h_i) | n_i that generate the model
        (these tuples are exactly the images of the standard basis under automorphisms).
        The count is an exact dynamic program over the subgroup <h_1, ..., h_i> generated so
        far (no closed formula).  The type read-off is re-validated by rebuilding the model
        and comparing its element-order multiset.  Section (k) cross-checks every type that
        occurred against the Hillar-Rhea closed formula, and the small types against the
        plain table-based search used for nonabelian groups.
  * Coprime multiplicativity of f is never used to compute a value; it is only tested
    (sections (g) and (i)).

WHAT IS CHECKED (exactly; "brute force" means the method above)
  (0) Sanity: brute-force |Aut| of Z2^2, Z2^3, Z2^4, Z4xZ2, S3, D8, Q8, A4, D10 equal the
      standard values 6, 168, 20160, 8, 6, 8, 24, 24, 20; f(Z_n) = 1 for n = 1..24.
  (a) Paper Table tab:errata, all nine rows (S3, Z3 x| Z4, Z2^2, Z4xZ2, D8, D12, A4, Q8,
      Q8xZ2): brute-force S(G) and f(G) equal the paper's "Actual" columns.  The
      "S(G)/f(G) in [Tar26]" values are hard-coded here AS TRANSCRIBED IN THE PAPER'S TABLE
      (arXiv:2611.34371 itself is not fetched or parsed); the check is that they differ from
      the brute-force values exactly in the four rows marked Corrected (D8, D12, A4, Q8xZ2),
      and that in those rows the corrected f exceeds the transcribed one.  Also: |Aut(G)| for
      all nine groups; for the four corrected rows, the multiset of (order, abelian?, |Aut|)
      over noncyclic subgroups matches the decompositions (1)-(4) in the paper's text; D12
      is computed both as a dihedral presentation and as S3 x Z2, S3 both as Sym(3) and as
      Z3 x| Z2; the expression 1 + 5*1 + (2 + 2*6) + 8 quoted from [Tar26] equals S(D8).
  (b) H_k = Z9 x| Z_{2^k} (inverting action), k = 1..4: nonabelian, |Aut(H_k)| = 27*2^k,
      S = 45*2^k, f = 5, exactly three noncyclic proper subgroups, each nonabelian of order
      and |Aut| 3*2^k; the [Tar26] inline values |Aut| = 9*2^k and f = 3 (as quoted in the
      paper) differ from these.  Z3 x| Z_{2^k}, k = 1..4: |Aut| = 3*2^k and f = 2.
  (c) Theorem 3.1 (thm:rank2): brute-force f(Z_{p^a} x Z_{p^b}) equals the closed form for
      every prime p and all 1 <= b <= a with p^{a+b} <= 256 (27 groups); on the b = 1 cases
      the form p^2 - p + 1 - (p - 1)/p^a of Corollary 3.2 (cor:zpk-zp) agrees with it.
  (d) Theorem 3.3 (thm:elem-ab): brute-force f(Z_{p^k} x Z_p^r) equals the closed form for
      every prime p and all k, r >= 1 with p^{k+r} <= 128 (32 groups, up to Z2^7).
  (e) Theorem 3.4 (thm:modular): for (p, n) in {(2,4), (2,5), (2,6), (3,3), (3,4), (5,3)},
      the table of M_{p^n} is nonabelian, brute-force |Aut(M_{p^n})| = p^n (p - 1), and
      brute-force f(M_{p^n}) = 2p - 1 - (p - 1)/p^{n-1}.
  (f) Theorem 5.1 (thm:lower-bound): for EVERY finite abelian p-group P of order <= 64 (all
      55 nontrivial ones: every prime p <= 64, every isomorphism type; plus the trivial
      group): S(P) >= |P| + (|P| - 1)(|Omega_1(P)| - p), with |Omega_1(P)| counted in the
      table; for noncyclic P also |Omega_1(P)| >= p^2 and the chain
      f(P) >= 1 + (|Omega_1(P)| - p)(1 - 1/|P|) >= 1 + (p + 1)(p - 1)^2/p >= 5/2; and among
      these P, f(P) = 5/2 holds only for Z2 x Z2 (and does hold there).
  (g) Theorem 5.2 (thm:abelian-lt3): for EVERY finite abelian group G of order <= 64 (all 117
      isomorphism types, each built from its invariant factors, e.g. Z2 x Z6, Z3 x Z3,
      Z2 x Z2 x Z12), brute-force f(G) < 3 holds iff G is cyclic or G = (Z_{2^k} x Z2) x Z_m
      with m odd, and then f(G) = 1, resp. 3 - 2^{-k}; the type read from the table matches
      the construction; the set of values of f below 3 on these groups is exactly
      {1} u {3 - 2^{-k} : 1 <= k <= 5}.  As a cross-check only: f(G) equals the product of
      the separately brute-forced f of its Sylow subgroups (taken from (f)).
  (h) f(D10) = 3 with |Aut(D10)| = 20 and every proper subgroup of D10 cyclic;
      f(Z_{2^k} x Z2) = 3 - 2^{-k} for k = 1..6 (strictly increasing, all < 3, 3 - f = 2^{-k});
      M_{2^n} nonabelian with f(M_{2^n}) = 3 - 2^{1-n} for n = 4..6.  (The limit k -> oo is
      not computed; only these exact terms are.)
  (i) Coprime multiplicativity on S3 x Z5, Z2^2 x (Z7 x| Z3), D8 x Z3, Z2^2 x Z3^2, Q8 x Z5:
      the product table and both factors are brute-forced independently and
      S(G1 x G2) = S(G1) S(G2), f(G1 x G2) = f(G1) f(G2).
  (j) f(Z2 x Z2) = 5/2; f(Z_{3^k} x Z3) = 7 - 2/3^k for k = 1..4; brute-force
      f(Z2^2 x (Z_{3^k} x Z3)) = (5/2)(7 - 2/3^k) for k = 1..3, these terms are strictly
      increasing with 35/2 - term = 5/3^k > 0, and 35/2 is not an integer.  (Only these
      terms are computed; no limit is evaluated.)
  (k) Engine cross-checks: for every abelian type whose |Aut| was used, the dynamic-program
      count equals the Hillar-Rhea formula; for every such type of order <= 64 with
      |Aut| <= 20160 it also equals the plain table-based automorphism search.

NOT CHECKED: the embedding identity (lem:embedding) and coprime multiplicativity (prop:mult)
as general statements; the accumulation-point theorems of Section 4 (thm:not-discrete,
thm:acc-families, thm:cb-rank) and Corollary 5.4 (cor:min-acc-ab) beyond the finite data
above (no limit is computed); any group outside the stated families and order ranges; the
Lean development; and anything about arXiv:2611.34371 beyond the values as quoted in the
paper.  Theorem numbers refer to the paper draft; its LaTeX labels are given in parentheses.

Usage:  python3 verify.py        (about 4 s on a loaded laptop; no arguments)
"""
from __future__ import annotations

import sys
import time
import traceback
from collections import Counter
from fractions import Fraction
from itertools import permutations

T0 = time.time()

# =============================================================================================
# Reporting
# =============================================================================================
_COUNTS = {"pass": 0, "fail": 0}


def check(label, ok, detail=""):
    ok = bool(ok)
    _COUNTS["pass" if ok else "fail"] += 1
    line = ("  PASS  " if ok else "  FAIL  ") + label
    if detail:
        line += "   [" + detail + "]"
    print(line, flush=True)
    return ok


def section(title):
    print("\n=== %s ===   (t = %.1fs)" % (title, time.time() - T0), flush=True)


def fs(x):
    return str(x)


# =============================================================================================
# Groups as multiplication tables
# =============================================================================================
def _closure(t, gens):
    """Set of all products e*g_1*...*g_k (left-normed) of the given elements; for a group
    table this is the subgroup they generate."""
    elems = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        row = t[u]
        for g in gens:
            v = row[g]
            if v not in elems:
                elems.add(v)
                stack.append(v)
    return frozenset(elems)


def _greedy_gens(t, elems, order=None):
    """A generating set of the subgroup `elems`, each generator outside the span of the
    previous ones (elements tried in order of decreasing element order if `order` given)."""
    pool = sorted(elems, key=(lambda x: (-order[x], x))) if order else sorted(elems)
    gens, cur, m = [], frozenset([0]), len(elems)
    for x in pool:
        if len(cur) == m:
            break
        if x not in cur:
            gens.append(x)
            cur = _closure(t, gens)
    return gens


_N_TABLES = [0]


def _validate_table(t):
    n = len(t)
    if any(len(row) != n for row in t):
        return "table not square"
    if any(not (0 <= v < n) for row in t for v in row):
        return "entry out of range"
    if any(t[0][j] != j or t[j][0] != j for j in range(n)):
        return "0 is not a two-sided identity"
    if any(0 not in row for row in t):
        return "some element has no right inverse"
    gens = _greedy_gens(t, range(n))
    if len(_closure(t, gens)) != n:
        return "generating set not found"
    # Light's associativity test: (x a) y = x (a y) for all x, y and all a in a generating set.
    for a in gens:
        ta = t[a]
        for x in range(n):
            tx = t[x]
            txa = t[tx[a]]
            for y in range(n):
                if txa[y] != tx[ta[y]]:
                    return "associativity fails"
    return None


class Group:
    __slots__ = ("t", "n", "name", "inv", "order", "abelian", "_res")

    def __init__(self, table, name):
        err = _validate_table(table)
        if err is not None:
            raise ValueError("%s: not a group table (%s)" % (name, err))
        _N_TABLES[0] += 1
        self.t = table
        self.n = n = len(table)
        self.name = name
        self.inv = [row.index(0) for row in table]
        order = [1] * n
        for a in range(n):
            o, y = 1, a
            while y != 0:
                y = table[y][a]
                o += 1
            order[a] = o
        self.order = order
        self.abelian = all(table[a][b] == table[b][a] for a in range(n) for b in range(a + 1, n))
        self._res = None


def cyclic_table(m):
    return [[(i + j) % m for j in range(m)] for i in range(m)]


def product_table(t1, t2):
    n1, n2 = len(t1), len(t2)
    tab = [None] * (n1 * n2)
    for a1 in range(n1):
        r1 = t1[a1]
        for a2 in range(n2):
            r2 = t2[a2]
            tab[a1 * n2 + a2] = [r1[b1] * n2 + r2[b2] for b1 in range(n1) for b2 in range(n2)]
    return tab


def metacyclic_table(m, k, r, t=0):
    """<a, b | a^m = 1, b^k = a^t, b a b^-1 = a^r>, element a^i b^j <-> index i + m j."""
    if not (pow(r, k, m) == 1 % m and (t * (r - 1)) % m == 0):
        raise ValueError("invalid metacyclic parameters")
    rp = [pow(r, j, m) for j in range(k)]
    n = m * k
    tab = [[0] * n for _ in range(n)]
    for j1 in range(k):
        c = rp[j1]
        for i1 in range(m):
            row = tab[i1 + m * j1]
            for j2 in range(k):
                j, extra = j1 + j2, 0
                if j >= k:
                    j, extra = j - k, t
                for i2 in range(m):
                    row[i2 + m * j2] = (i1 + i2 * c + extra) % m + m * j
    return tab


def perm_table(gens):
    deg = len(gens[0])
    ident = tuple(range(deg))
    elems, idx = [ident], {ident: 0}
    i = 0
    while i < len(elems):
        x = elems[i]
        for g in gens:
            y = tuple(x[g[q]] for q in range(deg))
            if y not in idx:
                idx[y] = len(elems)
                elems.append(y)
        i += 1
    return [[idx[tuple(a[b[q]] for q in range(deg))] for b in elems] for a in elems]


_GCACHE = {}


def grp(key, builder, name):
    G = _GCACHE.get(key)
    if G is None:
        G = Group(builder(), name)
        _GCACHE[key] = G
    return G


def abelian(factors, name=None):
    """Z_{d_1} x ... x Z_{d_s} built literally as a direct product of cyclic tables."""
    factors = tuple(factors) or (1,)
    name = name or " x ".join("Z%d" % d for d in factors)

    def build():
        t = cyclic_table(factors[0])
        for d in factors[1:]:
            t = product_table(t, cyclic_table(d))
        return t
    return grp(("ab",) + factors, build, name)


def product(G1, G2, name=None):
    return grp(("prod", G1.name, G2.name), lambda: product_table(G1.t, G2.t),
               name or "%s x %s" % (G1.name, G2.name))


def metacyclic(m, k, r, t, name):
    return grp(("meta", m, k, r, t), lambda: metacyclic_table(m, k, r, t), name)


def dihedral(n):
    return metacyclic(n, 2, n - 1, 0, "D%d" % (2 * n))


def quaternion8():
    return metacyclic(4, 2, 3, 2, "Q8")


def modular(p, n):
    return metacyclic(p ** (n - 1), p, 1 + p ** (n - 2), 0, "M_%d^%d" % (p, n))


def sym3():
    return grp(("perm", "S3"), lambda: perm_table([(1, 2, 0), (1, 0, 2)]), "Sym(3)")


def alt4():
    return grp(("perm", "A4"), lambda: perm_table([(1, 2, 0, 3), (1, 0, 3, 2)]), "A4")


# =============================================================================================
# Subgroups
# =============================================================================================
def subgroups_abelian(G):
    """All subgroups of an abelian group: close the trivial subgroup under H -> <H, g>, with g
    running over one representative of each coset gH."""
    t, n = G.t, G.n
    triv = frozenset([0])
    found = {triv: None}
    frontier = [triv]
    while frontier:
        nxt = []
        for H in frontier:
            if len(H) == n:
                continue
            Hl = list(H)
            seen = set(Hl)
            for g in range(n):
                if g in seen:
                    continue
                rg = t[g]
                coset = [rg[h] for h in Hl]
                seen.update(coset)
                K = set(Hl)
                K.update(coset)
                x = rg[g]
                while x not in H:          # K = union of H + j g, j = 0, 1, ...
                    rx = t[x]
                    K.update([rx[h] for h in Hl])
                    x = rx[g]
                K = frozenset(K)
                if K not in found:
                    found[K] = None
                    nxt.append(K)
        frontier = nxt
    return list(found)


def subgroups_generic(G):
    """All subgroups of an arbitrary group: joins of cyclic subgroups, built by closure."""
    t = G.t
    cyc = {}
    for g in range(G.n):
        C = _closure(t, [g])
        if C not in cyc:
            cyc[C] = g
    items = sorted(cyc.items(), key=lambda kv: (-len(kv[0]), kv[1]))
    found = {C: [g] for C, g in items}
    frontier = list(found)
    while frontier:
        nxt = []
        for H in frontier:
            if len(H) == G.n:
                continue
            gH = found[H]
            for C, g in items:
                if g in H:
                    continue
                K = _closure(t, gH + [g])
                if K not in found:
                    found[K] = gH + [g]
                    nxt.append(K)
        frontier = nxt
    return list(found)


# =============================================================================================
# Automorphism counts
# =============================================================================================
def aut_search(G, H):
    """|Aut(H)| for a subgroup H of G by pruned generator-image search through the table."""
    m = len(H)
    if m == 1:
        return 1
    t, order = G.t, G.order
    gens = _greedy_gens(t, H, order)
    k = len(gens)
    by_ord = {}
    for x in sorted(H):
        by_ord.setdefault(order[x], []).append(x)
    count = 0

    def dfs(i, phi, img):
        nonlocal count
        if i == k:
            if len(phi) == m:
                count += 1
            return
        g = gens[i]
        gl = gens[: i + 1]
        for c in by_ord[order[g]]:
            if c in img:
                continue
            ph, im = dict(phi), set(img)
            imgs = [phi[x] for x in gens[:i]] + [c]
            ok = True
            queue = [(u, True) for u in phi]
            while queue and ok:
                u, old = queue.pop()
                pu = ph[u]
                pairs = ((g, c),) if old else tuple(zip(gl, imgs))
                for gg, cc in pairs:
                    v, w = t[u][gg], t[pu][cc]
                    if v in ph:
                        if ph[v] != w:
                            ok = False
                            break
                    else:
                        if w in im:
                            ok = False
                            break
                        ph[v] = w
                        im.add(w)
                        queue.append((v, False))
            if ok:
                dfs(i + 1, ph, im)

    dfs(0, {0: 0}, {0})
    return count


def factorize(n):
    out, p = [], 2
    while p * p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            out.append((p, e))
        p += 1
    if n > 1:
        out.append((n, 1))
    return out


def _ilog(p, v):
    e = 0
    while v % p == 0:
        v //= p
        e += 1
    if v != 1:
        raise ValueError("not a power of %d" % p)
    return e


def order_key(order, H):
    return tuple(sorted(Counter(order[x] for x in H).items()))


def type_from_key(key):
    """Abelian type (prime-power cyclic orders, descending) determined by the multiset of
    element orders of a finite abelian group."""
    cnt = dict(key)
    n = sum(cnt.values())
    lam = []
    for p, e in factorize(n):
        sizes = [sum(cnt.get(p ** j, 0) for j in range(kk + 1)) for kk in range(e + 1)]
        logs = [_ilog(p, s) for s in sizes]                     # log_p |A[p^kk]|
        r = [logs[kk] - logs[kk - 1] for kk in range(1, e + 1)]  # #{i : lambda_i >= kk}
        parts = [sum(1 for x in r if x > i) for i in range(r[0])] if r else []
        lam += [p ** x for x in parts]
    return tuple(sorted(lam, reverse=True))


def aut_count_abelian_dp(A, ns):
    """Number of tuples (h_1..h_r), ord(h_i) | n_i, generating the abelian group
    A = Z_{n_1} x ... x Z_{n_r}  (= |Aut(A)|).  Exact forward dynamic program over the
    subgroup K = <h_1, ..., h_i>; <K, h> only depends on the coset h + (K n A[n_i])."""
    t, n, order = A.t, A.n, A.order
    r = len(ns)
    rem = [1] * r
    for i in range(r - 2, -1, -1):
        rem[i] = rem[i + 1] * ns[i + 1]
    states = {frozenset([0]): 1}
    for i in range(r):
        ni = ns[i]
        Ai = [x for x in range(n) if ni % order[x] == 0]
        Aset = frozenset(Ai)
        new = {}
        for K, mult in states.items():
            Kl = list(K)
            L = [x for x in Kl if x in Aset]
            w = mult * len(L)
            seen = set()
            for h in Ai:
                if h in seen:
                    continue
                rh = t[h]
                seen.update([rh[l] for l in L])
                if h in K:
                    K2 = K
                else:
                    s = set(Kl)
                    s.update([rh[x] for x in Kl])
                    y = rh[h]
                    while y not in K:
                        ry = t[y]
                        s.update([ry[x] for x in Kl])
                        y = ry[h]
                    K2 = frozenset(s)
                if n <= len(K2) * rem[i]:        # otherwise the rest cannot generate A
                    new[K2] = new.get(K2, 0) + w
        states = new
    return states.get(frozenset(range(n)), 0)


def hillar_rhea(lam):
    """Closed formula of Hillar-Rhea for |Aut| of a finite abelian group (cross-check only)."""
    by_p = {}
    for q in lam:
        (p, e), = factorize(q)
        by_p.setdefault(p, []).append(e)
    total = 1
    for p, es in sorted(by_p.items()):
        es = sorted(es)
        k = len(es)
        d = [max(l for l in range(1, k + 1) if es[l - 1] == es[j]) for j in range(k)]
        c = [min(l for l in range(1, k + 1) if es[l - 1] == es[j]) for j in range(k)]
        x = 1
        for j in range(k):
            x *= p ** d[j] - p ** j
        for j in range(k):
            x *= (p ** es[j]) ** (k - d[j])
        for i in range(k):
            x *= (p ** (es[i] - 1)) ** (k - c[i] + 1)
        total *= x
    return total


_AB_AUT = {}     # element-order key -> |Aut|
_AB_TYPE = {}    # element-order key -> type (prime-power orders)


def aut_abelian(key):
    a = _AB_AUT.get(key)
    if a is None:
        lam = type_from_key(key)
        A = abelian(lam)
        if order_key(A.order, range(A.n)) != key:
            raise RuntimeError("abelian type read-off inconsistent for key %r" % (key,))
        a = aut_count_abelian_dp(A, list(lam)) if lam else 1
        _AB_AUT[key] = a
        _AB_TYPE[key] = lam
    return a


def subgroup_is_abelian(G, H):
    t = G.t
    gens = _greedy_gens(t, H, G.order)
    return all(t[a][b] == t[b][a] for a in gens for b in gens)


# =============================================================================================
# S(G), f(G)
# =============================================================================================
def analyse(G):
    """Brute force: S(G), f(G), number of subgroups, |Aut(G)|, and the multiset of
    (order, abelian?, |Aut|) over the noncyclic subgroups of G."""
    if G._res is not None:
        return G._res
    order = G.order
    S, autG, prof = 0, None, Counter()
    if G.abelian:
        subs = subgroups_abelian(G)
        for H in subs:
            key = order_key(order, H)
            a = aut_abelian(key)
            S += a
            if key[-1][0] != len(H):
                prof[(len(H), True, a)] += 1
            if len(H) == G.n:
                autG = a
    else:
        subs = subgroups_generic(G)
        t, inv = G.t, G.inv
        done = set()
        for H in subs:
            if H in done:
                continue
            cls = {frozenset([t[t[g][h]][inv[g]] for h in H]) for g in range(G.n)}
            done |= cls
            if subgroup_is_abelian(G, H):
                key = order_key(order, H)
                a, cyc, ab = aut_abelian(key), key[-1][0] == len(H), True
            else:
                a, cyc, ab = aut_search(G, H), False, False
            S += a * len(cls)
            if not cyc:
                prof[(len(H), ab, a)] += len(cls)
            if len(H) == G.n:
                autG = a
    G._res = {"S": S, "f": Fraction(S, G.n), "nsubs": len(subs), "aut": autG, "prof": prof}
    return G._res


def f_of(G):
    return analyse(G)["f"]


def is_cyclic(G):
    return max(G.order) == G.n


def omega1(G, p):
    return sum(1 for x in range(G.n) if p % G.order[x] == 0)


def partitions(e, maxpart=None):
    maxpart = e if maxpart is None else maxpart
    if e == 0:
        yield []
        return
    for first in range(min(e, maxpart), 0, -1):
        for rest in partitions(e - first, first):
            yield [first] + rest


def primes_upto(n):
    return [p for p in range(2, n + 1) if all(p % q for q in range(2, int(p ** 0.5) + 1))]


# =============================================================================================
# Closed forms from the paper (only ever compared against brute force)
# =============================================================================================
def thm31(p, a, b):
    return (1 + Fraction(p * (p ** (2 * b) - 1), p + 1)
            - Fraction((p - 1) * (p ** (4 * b) - 1), (p ** 4 - 1) * p ** (a + b - 1)))


def cor32(p, k):
    return Fraction(p * p - p + 1) - Fraction(p - 1, p ** k)


def thm33(p, k, r):
    tot = 0
    for s in range(1, r + 1):
        prod = 1
        for j in range(1, s + 1):
            prod *= p ** (r + 1) - p ** j
        tot += prod
    return 1 + (1 - Fraction(1, p ** (k + r))) * tot


def thm34(p, n):
    return Fraction(2 * p - 1) - Fraction(p - 1, p ** (n - 1))


# =============================================================================================
# Sections
# =============================================================================================
def sec0():
    section("(0) Engine sanity: standard |Aut| values, f(Z_n) = 1")
    known = [(abelian((2, 2)), 6), (abelian((2, 2, 2)), 168), (abelian((2, 2, 2, 2)), 20160),
             (abelian((4, 2)), 8), (sym3(), 6), (dihedral(4), 8), (quaternion8(), 24),
             (alt4(), 24), (dihedral(5), 20)]
    for G, a in known:
        got = analyse(G)["aut"]
        check("|Aut(%s)| = %d" % (G.name, a), got == a, "brute force %d" % got)
    bad = [n for n in range(1, 25) if f_of(abelian((n,))) != 1]
    check("f(Z_n) = 1 for n = 1..24", not bad, "failures: %s" % bad if bad else "")


TABLE = [
    # label, group builder, |G|, S [Tar26], f [Tar26], S actual, f actual, status
    ("S3 = Z3 x| Z2", sym3, 6, 12, Fraction(2), 12, Fraction(2), "Correct"),
    ("Z3 x| Z4", lambda: metacyclic(3, 4, 2, 0, "Z3 x| Z4"), 12, 24, Fraction(2), 24,
     Fraction(2), "Correct"),
    ("Z2 x Z2", lambda: abelian((2, 2)), 4, 10, Fraction(5, 2), 10, Fraction(5, 2), "Correct"),
    ("Z4 x Z2", lambda: abelian((4, 2)), 8, 22, Fraction(11, 4), 22, Fraction(11, 4), "Correct"),
    ("D8", lambda: dihedral(4), 8, 22, Fraction(11, 4), 28, Fraction(7, 2), "Corrected"),
    ("D12 = S3 x Z2", lambda: dihedral(6), 12, 36, Fraction(3), 54, Fraction(9, 2), "Corrected"),
    ("A4", alt4, 12, 40, Fraction(10, 3), 42, Fraction(7, 2), "Corrected"),
    ("Q8", quaternion8, 8, 32, Fraction(4), 32, Fraction(4), "Correct"),
    ("Q8 x Z2", lambda: product(quaternion8(), abelian((2,))), 16, 136, Fraction(17, 2), 334,
     Fraction(167, 8), "Corrected"),
]

# |Aut(G)| and noncyclic-subgroup decompositions stated in the paper (Section 6, items (1)-(4))
TABLE_AUT = {"S3 = Z3 x| Z2": 6, "Z3 x| Z4": 12, "Z2 x Z2": 6, "Z4 x Z2": 8, "D8": 8,
             "D12 = S3 x Z2": 12, "A4": 24, "Q8": 24, "Q8 x Z2": 192}
TABLE_PROFILE = {
    "D8": {(4, True, 6): 2, (8, False, 8): 1},
    "D12 = S3 x Z2": {(4, True, 6): 3, (6, False, 6): 2, (12, False, 12): 1},
    "A4": {(4, True, 6): 1, (12, False, 24): 1},
    "Q8 x Z2": {(4, True, 6): 1, (8, True, 8): 3, (8, False, 24): 4, (16, False, 192): 1},
}


def sec_a():
    section("(a) Paper Table tab:errata (all nine rows) vs brute force")
    for label, build, n, S_t, f_t, S_a, f_a, status in TABLE:
        G = build()
        R = analyse(G)
        check("%-14s |G| = %d, S = %d, f = %s (paper 'Actual')" % (label, n, S_a, f_a),
              G.n == n and R["S"] == S_a and R["f"] == f_a,
              "brute force: |G| = %d, S = %d, f = %s, #subgroups = %d"
              % (G.n, R["S"], R["f"], R["nsubs"]))
        differs = (S_t, f_t) != (R["S"], R["f"])
        check("%-14s transcribed [Tar26] (S, f) = (%d, %s) %s brute force; status '%s'"
              % (label, S_t, f_t, "differs from" if differs else "equals", status),
              differs == (status == "Corrected"))
        if status == "Corrected":
            check("%-14s corrected f = %s > transcribed f = %s" % (label, R["f"], f_t),
                  R["f"] > f_t)
        check("%-14s |Aut(G)| = %d" % (label, TABLE_AUT[label]), R["aut"] == TABLE_AUT[label],
              "brute force %s" % R["aut"])
        if label in TABLE_PROFILE:
            got = dict(R["prof"])
            check("%-14s noncyclic subgroups (order, abelian?, |Aut|): %s"
                  % (label, sorted(TABLE_PROFILE[label].items())), got == TABLE_PROFILE[label],
                  "brute force %s" % sorted(got.items()))
    alt = [(product(sym3(), abelian((2,)), "Sym(3) x Z2"), 54),
           (metacyclic(3, 2, 2, 0, "Z3 x| Z2"), 12)]
    for G, S in alt:
        check("alternative construction %s: S = %d" % (G.name, S), analyse(G)["S"] == S,
              "brute force %d" % analyse(G)["S"])
    expr = 1 + 5 * 1 + (2 + 2 * 6) + 8
    check("expression 1 + 5*1 + (2 + 2*6) + 8 quoted from [Tar26] = %d = brute-force S(D8)"
          % expr, expr == analyse(dihedral(4))["S"] == 28)


def sec_b():
    section("(b) Z9 x| Z_{2^k} and Z3 x| Z_{2^k} (inverting action), k = 1..4")
    for k in range(1, 5):
        m = 2 ** k
        G = metacyclic(9, m, 8, 0, "Z9 x| Z%d" % m)
        R = analyse(G)
        check("Z9 x| Z%-2d nonabelian, |Aut| = 27*2^%d = %d" % (m, k, 27 * m),
              (not G.abelian) and R["aut"] == 27 * m, "brute force |Aut| = %s" % R["aut"])
        check("Z9 x| Z%-2d S = 45*2^%d = %d, f = 5" % (m, k, 45 * m),
              R["S"] == 45 * m and R["f"] == 5, "brute force S = %d, f = %s" % (R["S"], R["f"]))
        proper = {key: v for key, v in R["prof"].items() if key[0] != G.n}
        check("Z9 x| Z%-2d noncyclic proper subgroups: exactly 3, nonabelian, order = |Aut| = %d"
              % (m, 3 * m), proper == {(3 * m, False, 3 * m): 3},
              "brute force %s" % sorted(proper.items()))
        check("Z9 x| Z%-2d [Tar26] inline values |Aut| = %d, f = 3 differ from brute force"
              % (m, 9 * m), R["aut"] != 9 * m and R["f"] != 3)
    for k in range(1, 5):
        m = 2 ** k
        G = metacyclic(3, m, 2, 0, "Z3 x| Z%d" % m)
        R = analyse(G)
        check("Z3 x| Z%-2d nonabelian, |Aut| = 3*2^%d = %d, f = 2" % (m, k, 3 * m),
              (not G.abelian) and R["aut"] == 3 * m and R["f"] == 2,
              "brute force |Aut| = %s, f = %s" % (R["aut"], R["f"]))


def sec_c():
    section("(c) Theorem 3.1: f(Z_{p^a} x Z_{p^b}), 1 <= b <= a, p^{a+b} <= 256")
    cases = [(p, a, b) for p in primes_upto(256) for a in range(1, 9) for b in range(1, a + 1)
             if p ** (a + b) <= 256]
    cor_ok = True
    for p, a, b in cases:
        G = abelian((p ** a, p ** b))
        R = analyse(G)
        exp = thm31(p, a, b)
        check("Z%d x Z%d: f = %s" % (p ** a, p ** b, exp), R["f"] == exp,
              "brute force S = %d, #subgroups = %d" % (R["S"], R["nsubs"]))
        if b == 1:
            cor_ok = cor_ok and exp == cor32(p, a)
    check("%d cases checked; Corollary 3.2 form p^2 - p + 1 - (p-1)/p^k agrees for all b = 1 cases"
          % len(cases), cor_ok and len(cases) == 27)


def sec_d():
    section("(d) Theorem 3.3: f(Z_{p^k} x Z_p^r), k, r >= 1, p^{k+r} <= 128")
    cases = [(p, k, r) for p in primes_upto(128) for k in range(1, 8) for r in range(1, 8)
             if p ** (k + r) <= 128]
    for p, k, r in cases:
        G = abelian((p ** k,) + (p,) * r)
        R = analyse(G)
        exp = thm33(p, k, r)
        check("Z%d x Z%d^%d: f = %s" % (p ** k, p, r, exp), R["f"] == exp,
              "brute force S = %d, #subgroups = %d" % (R["S"], R["nsubs"]))
    check("%d cases checked" % len(cases), len(cases) == 32)


def sec_e():
    section("(e) Theorem 3.4: modular groups M_{p^n}")
    for p, n in [(2, 4), (2, 5), (2, 6), (3, 3), (3, 4), (5, 3)]:
        G = modular(p, n)
        R = analyse(G)
        check("M_%d (p=%d, n=%d) nonabelian, |Aut| = p^n(p-1) = %d"
              % (p ** n, p, n, p ** n * (p - 1)),
              (not G.abelian) and R["aut"] == p ** n * (p - 1), "brute force %s" % R["aut"])
        check("M_%d f = 2p - 1 - (p-1)/p^{n-1} = %s" % (p ** n, thm34(p, n)), R["f"] == thm34(p, n),
              "brute force S = %d, f = %s" % (R["S"], R["f"]))


FP = {}   # (p, partition) -> f(P), filled by section (f)


def sec_f():
    section("(f) Theorem 5.1: every abelian p-group of order <= 64 (all primes p, all types)")
    cyc_ok, cyc_n, groups = True, 0, []
    for p in primes_upto(64):
        e = 1
        while p ** e <= 64:
            for lam in partitions(e):
                groups.append((p, tuple(lam)))
            e += 1
    G1 = abelian((1,))
    check("trivial group: S = 1 >= 1 + 0", analyse(G1)["S"] == 1)
    eq52 = []
    for p, lam in groups:
        G = abelian(tuple(p ** x for x in sorted(lam)))
        R = analyse(G)
        N, S, f = G.n, R["S"], R["f"]
        om = omega1(G, p)
        bound = N + (N - 1) * (om - p)
        FP[(p, lam)] = f
        if f == Fraction(5, 2):
            eq52.append(G.name)
        if len(lam) == 1:
            cyc_n += 1
            cyc_ok = cyc_ok and is_cyclic(G) and S >= bound and f == 1
            continue
        mid = 1 + (om - p) * (1 - Fraction(1, N))
        low = 1 + Fraction((p + 1) * (p - 1) ** 2, p)
        ok = (not is_cyclic(G)) and S >= bound and om >= p * p and f >= mid >= low >= Fraction(5, 2)
        check("%-22s S = %-6d >= %-6d = |P| + (|P|-1)(|Omega_1| - p); |Omega_1| = %d; f = %s"
              % (G.name, S, bound, om, f), ok,
              "f >= %s >= %s >= 5/2" % (mid, low))
    check("all %d cyclic p-groups (orders p^e <= 64): S = |P| meets the bound, f = 1" % cyc_n,
          cyc_ok)
    check("%d nontrivial abelian p-groups of order <= 64 enumerated (expected 55)" % len(groups),
          len(groups) == 55)
    check("among the %d p-groups, f(P) = 5/2 exactly for Z2 x Z2" % len(groups),
          eq52 == ["Z2 x Z2"], "found: %s" % eq52)


def invariant_factor_types(n):
    """All abelian groups of order n as invariant-factor lists d_1 | d_2 | ... (ascending)."""
    per_prime = [[(p, lam) for lam in partitions(e)] for p, e in factorize(n)]
    combos = [[]]
    for opts in per_prime:
        combos = [c + [o] for c in combos for o in opts]
    out = []
    for combo in combos:
        s = max([len(lam) for _, lam in combo] + [1])
        d = [1] * s
        for p, lam in combo:
            for i, x in enumerate(lam):              # largest part -> largest factor
                d[s - 1 - i] *= p ** x
        out.append((tuple(d), combo))
    return out


def sec_g():
    section("(g) Theorem 5.2: every abelian group of order <= 64, f < 3 classification")
    total, cyc_ok, cyc_n, syl_bad, vals_lt3 = 0, True, 0, [], set()
    for n in range(1, 65):
        for d, combo in invariant_factor_types(n):
            total += 1
            G = abelian(d)
            R = analyse(G)
            f = R["f"]
            lam_expected = tuple(sorted([p ** x for p, lam in combo for x in lam], reverse=True))
            type_ok = type_from_key(order_key(G.order, range(G.n))) == lam_expected
            syl = Fraction(1)
            for p, lam in combo:
                syl *= FP[(p, tuple(lam))]
            if syl != f:
                syl_bad.append(G.name)
            if f < 3:
                vals_lt3.add(f)
            if len(d) == 1:
                cyc_n += 1
                cyc_ok = cyc_ok and is_cyclic(G) and f == 1 and type_ok
                continue
            special = len(d) == 2 and d[0] == 2
            if special:
                k = 0
                while d[1] % 2 ** (k + 1) == 0:
                    k += 1
                m = d[1] // 2 ** k
                ok = type_ok and (not is_cyclic(G)) and f < 3 and f == 3 - Fraction(1, 2 ** k)
                check("%-18s = (Z%d x Z2) x Z%d: f = %s = 3 - 2^-%d < 3"
                      % (G.name, 2 ** k, m, f, k), ok)
            else:
                ok = type_ok and (not is_cyclic(G)) and f >= 3
                check("%-18s not cyclic, not (Z_2^k x Z2) x Z_odd: f = %s >= 3" % (G.name, f), ok)
    check("all %d cyclic groups Z_n (n <= 64): f = 1 < 3" % cyc_n, cyc_ok)
    check("%d abelian groups of order <= 64 checked (expected 117)" % total, total == 117)
    expect = {Fraction(1)} | {3 - Fraction(1, 2 ** k) for k in range(1, 6)}
    check("values of f below 3 on these groups = {1} u {3 - 2^-k : k = 1..5}", vals_lt3 == expect,
          "found %s" % ", ".join(str(v) for v in sorted(vals_lt3)))
    check("cross-check: f(G) = product of brute-force f(Sylow) for all %d groups" % total,
          not syl_bad, "mismatches: %s" % syl_bad if syl_bad else "")


def sec_h():
    section("(h) Accumulation at 3: D10, Z_{2^k} x Z2 (k = 1..6), M_{2^n} (n = 4..6)")
    D10 = dihedral(5)
    R = analyse(D10)
    check("f(D10) = 3, |Aut(D10)| = 20, every proper subgroup of D10 cyclic",
          R["f"] == 3 and R["aut"] == 20 and dict(R["prof"]) == {(10, False, 20): 1},
          "brute force f = %s, |Aut| = %s, noncyclic: %s" % (R["f"], R["aut"], dict(R["prof"])))
    seq = []
    for k in range(1, 7):
        f = f_of(abelian((2 ** k, 2)))
        seq.append(f)
        check("f(Z%d x Z2) = 3 - 2^-%d = %s" % (2 ** k, k, 3 - Fraction(1, 2 ** k)),
              f == 3 - Fraction(1, 2 ** k), "brute force %s" % f)
    check("these six values are strictly increasing, < 3, and 3 - f_k = 2^-k",
          all(seq[i] < seq[i + 1] for i in range(5)) and all(x < 3 for x in seq)
          and all(3 - seq[k - 1] == Fraction(1, 2 ** k) for k in range(1, 7)))
    for n in range(4, 7):
        G = modular(2, n)
        f = f_of(G)
        check("M_%d nonabelian, f = 3 - 2^(1-%d) = %s" % (2 ** n, n, 3 - Fraction(2, 2 ** n)),
              (not G.abelian) and f == 3 - Fraction(2, 2 ** n), "brute force %s" % f)


def sec_i():
    section("(i) Coprime multiplicativity (product and factors brute-forced separately)")
    F21 = metacyclic(7, 3, 2, 0, "(Z7 x| Z3)")
    V4 = abelian((2, 2))
    pairs = [(sym3(), abelian((5,))), (V4, F21), (dihedral(4), abelian((3,))),
             (V4, abelian((3, 3))), (quaternion8(), abelian((5,)))]
    for A, B in pairs:
        P = product(A, B)
        RA, RB, RP = analyse(A), analyse(B), analyse(P)
        check("%-22s S = %d = %d * %d, f = %s = %s * %s"
              % (P.name, RP["S"], RA["S"], RB["S"], RP["f"], RA["f"], RB["f"]),
              RP["S"] == RA["S"] * RB["S"] and RP["f"] == RA["f"] * RB["f"]
              and P.n == A.n * B.n and P.abelian == (A.abelian and B.abelian))


def sec_j():
    section("(j) Non-integer accumulation point 35/2: f(Z2^2) * f(Z_{3^k} x Z3)")
    V4 = abelian((2, 2))
    check("f(Z2 x Z2) = 5/2", f_of(V4) == Fraction(5, 2), "brute force %s" % f_of(V4))
    for k in range(1, 5):
        f = f_of(abelian((3 ** k, 3)))
        check("f(Z%d x Z3) = 7 - 2/3^%d = %s" % (3 ** k, k, 7 - Fraction(2, 3 ** k)),
              f == 7 - Fraction(2, 3 ** k), "brute force %s" % f)
    terms = []
    for k in range(1, 4):
        P = product(V4, abelian((3 ** k, 3)), "Z2^2 x (Z%d x Z3)" % 3 ** k)
        f = f_of(P)
        terms.append(f)
        exp = Fraction(5, 2) * (7 - Fraction(2, 3 ** k))
        check("f(%s) = (5/2)(7 - 2/3^%d) = %s" % (P.name, k, exp), f == exp,
              "brute force %s, 35/2 - f = %s" % (f, Fraction(35, 2) - f))
    check("terms strictly increasing, 35/2 - term_k = 5/3^k > 0, 35/2 not an integer",
          all(terms[i] < terms[i + 1] for i in range(len(terms) - 1))
          and all(Fraction(35, 2) - terms[k - 1] == Fraction(5, 3 ** k) for k in range(1, 4))
          and Fraction(35, 2).denominator != 1)


def sec_k():
    section("(k) Engine cross-checks for the abelian |Aut| counts")
    keys = sorted(_AB_AUT, key=lambda kk: (sum(c for _, c in kk), kk))
    bad_hr, n_plain, bad_plain = [], 0, []
    for key in keys:
        lam, a = _AB_TYPE[key], _AB_AUT[key]
        if hillar_rhea(lam) != a:
            bad_hr.append((lam, a, hillar_rhea(lam)))
        A = abelian(lam)
        if A.n <= 64 and a <= 20160:
            n_plain += 1
            b = aut_search(A, frozenset(range(A.n)))
            if b != a:
                bad_plain.append((lam, a, b))
    big = max(keys, key=lambda kk: _AB_AUT[kk])
    check("dynamic-program |Aut| = Hillar-Rhea formula for all %d abelian types used" % len(keys),
          not bad_hr, "mismatches: %s" % bad_hr if bad_hr else
          "largest: |Aut(%s)| = %d" % (" x ".join("Z%d" % q for q in _AB_TYPE[big]), _AB_AUT[big]))
    check("dynamic-program |Aut| = plain table search for the %d types of order <= 64 with "
          "|Aut| <= 20160" % n_plain, not bad_plain and n_plain > 0,
          "mismatches: %s" % bad_plain if bad_plain else "")
    check("all %d group tables constructed passed the group-axiom validation (a failing table "
          "raises, which fails its section)" % _N_TABLES[0], _N_TABLES[0] == len(_GCACHE))


def main():
    print(__doc__.split("METHOD")[0].strip())
    print("Python %s" % sys.version.split()[0])
    for sec in (sec0, sec_a, sec_b, sec_c, sec_d, sec_e, sec_f, sec_g, sec_h, sec_i, sec_j, sec_k):
        try:
            sec()
        except Exception:                       # report, count as a failure, keep going
            traceback.print_exc()
            check("section %s ran to completion" % sec.__name__, False)
    dt = time.time() - T0
    print("\n=== SUMMARY ===")
    print("checks: %d passed, %d failed; runtime %.1fs"
          % (_COUNTS["pass"], _COUNTS["fail"], dt))
    print("RESULT: %s" % ("ALL CHECKS PASSED" if _COUNTS["fail"] == 0 else "FAILURES PRESENT"))
    return 0 if _COUNTS["fail"] == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
