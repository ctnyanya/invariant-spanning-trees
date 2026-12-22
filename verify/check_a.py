#!/usr/bin/env python3
"""Program A: brute force straight from the definitions, using no theorem from the proof.
It enumerates all labelled simple graphs on {0..n-1} as edge masks, keeps one representative per
isomorphism class (the smallest mask), finds Aut(G) by trying all permutations, enumerates all spanning
trees of K_n from Pruefer sequences, and checks for each tree that it is a subgraph of G preserved by every
element of Aut(G). Practical for n <= 6. Standard library only."""
import itertools as it, sys
from collections import defaultdict
def prufer_trees(n, eid):
    if n == 2: return [1 << eid[0, 1]]
    out = []
    for seq in it.product(range(n), repeat=n - 2):
        deg = [1] * n
        for x in seq: deg[x] += 1
        m = 0
        for x in seq:
            leaf = min(v for v in range(n) if deg[v] == 1)
            m |= 1 << eid[min(leaf, x), max(leaf, x)]; deg[leaf] -= 1; deg[x] -= 1
        a, b = [v for v in range(n) if deg[v] == 1]
        out.append(m | 1 << eid[a, b])
    assert len(set(out)) == n ** (n - 2)
    return out
def run(n):
    E = list(it.combinations(range(n), 2)); eid = {e: i for i, e in enumerate(E)}
    perms = list(it.permutations(range(n)))
    emap = [[eid[min(p[a], p[b]), max(p[a], p[b])] for a, b in E] for p in perms]
    def act(em, m):
        r = 0
        for i in range(len(E)):
            if m >> i & 1: r |= 1 << em[i]
        return r
    trees = prufer_trees(n, eid); seen = bytearray(1 << len(E)); best = defaultdict(lambda: (-1, []))
    ncl = 0
    for g in range(1 << len(E)):
        if seen[g]: continue
        aut = []
        for p, em in zip(perms, emap):
            h = act(em, g); seen[h] = 1
            if h == g: aut.append((p, em))
        sub = [t for t in trees if t & g == t]
        if not sub: continue                      # disconnected
        ncl += 1
        if len(aut) == 1: continue
        fix = sum(all(p[v] == v for p, _ in aut) for v in range(n))
        cnt = sum(all(act(em, t) == t for _, em in aut) for t in sub)
        b, L = best[fix]
        if cnt > b: best[fix] = (cnt, [(g, len(aut))])
        elif cnt == b: L.append((g, len(aut)))
    print(f"n={n} connected graphs up to isomorphism: {ncl}")
    for f in sorted(best):
        c, L = best[f]
        print(f"  |fix|={f}: max invariant spanning trees {c}, attained by {len(L)} graph(s)" + (f", e.g. edges {[E[i] for i in range(len(E)) if L[0][0]>>i&1]} |Aut|={L[0][1]}" if c else ""))
if __name__ == "__main__":
    for n in map(int, sys.argv[1:] or ["5", "6"]): run(n)
