# Invariant spanning trees: a conjecture of Ortiz-Aquino and Gabbard

[中文说明](README.zh.md)

This repository settles Conjecture 1 of A. Ortiz-Aquino and M. Gabbard, *Counting Invariant Spanning Trees of Symmetric Graphs*, [arXiv:2612.31667v1](https://arxiv.org/abs/2612.31667) (18 December 2026):

> **Conjecture 1.** For |V(G)| ≥ 5, the maximum number of invariant spanning trees obtained by a graph with non-trivial automorphism group is obtained only by graphs which have automorphism group Z₂ and |fix(G)| = |V(G)| − 2.

A spanning tree of G is *invariant* if every automorphism of G maps it to itself, and fix(G) is the set of vertices fixed by every automorphism.

**Answer: the conjecture is false for n = 5 and true for every n ≥ 6.**

## Status

- The proof, the Lean formalization and the programs were produced by Claude, an AI model made by Anthropic, at the request of the repository owner.
- **No human mathematician has reviewed this work yet.** Corrections are welcome; please open an issue.
- Theorems A and B are fully formalized in Lean 4. Theorem C has only a written proof.
- A search on 22 December 2026 (arXiv, web, GitHub) found no earlier solution. That does not rule out unpublished or unindexed work.

## Results

Let n = |V(G)|, let τ̃(G) be the number of invariant spanning trees of G, and let M(n) be the maximum of τ̃(G) over connected graphs on n vertices with non-trivial automorphism group.

- **Theorem A.** The conjecture fails for n = 5. The fan K₁ ∨ P₄ has 3 invariant spanning trees and only one fixed vertex, while every 5-vertex graph with |fix(G)| = 3 has at most 2.
- **Theorem B.** The conjecture holds for all n ≥ 6. Moreover, for n ≥ 7 every graph with non-trivial automorphism group and |fix(G)| ≤ n − 3 satisfies τ̃(G) ≤ (n−3)^(n−4) < M(n).
- **Theorem C.** M(n) = (e⁻² + o(1)) · (n−2)^(n−3).

The exception at n = 5 is already visible in the data of the original paper: the unique maximizer it lists for n = 5, with graph6 code `DU{`, is this fan. The new content here is mainly the proof for n ≥ 6 and the asymptotic formula.

## Contents

| Path | What it is |
|---|---|
| [`PROOF.md`](PROOF.md) | Complete written proof ([Chinese version](PROOF.zh.md)) |
| [`lean/`](lean/) | Lean 4 formalization of Theorems A and B |
| [`verify/`](verify/) | Independent computer checks, with their output |

## Checking it yourself

**Lean** (Lean 4.36.0, Mathlib v4.36.0). In `lean/`:

```bash
lake exe cache get
```

```bash
lake build
```

The build ends by printing the axioms used by the main theorems. They are `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean. There is no `sorry` and no `native_decide`. See [`lean/README.md`](lean/README.md) for the exact statements.

**Enumeration.** Two programs that share no code count invariant spanning trees. In `verify/`:

```bash
python3 check_a.py
```

```bash
g++ -O2 -std=c++17 -o check_b check_b.cpp
```

```bash
for n in 5 6 7 8 9; do geng -cq $n | ./check_b; done
```

```bash
python3 check_c.py
```

- `check_a.py` works straight from the definitions, for n = 5 and 6.
- `check_b.cpp` reads graphs from `geng` (part of [nauty](https://pallini.di.uniroma1.it/); called `nauty-geng` on Debian and Ubuntu), for n = 5 to 9.
- The two agree for n = 5 and 6. The cases n = 7, 8, 9 were enumerated by `check_b.cpp` only. The maxima 3, 16, 120, 1440, 23520 for n = 5, …, 9 match Table 3 of the paper.
- `check_c.py` checks the inequalities and the lower bound construction in exact arithmetic.

## License

Released under the [Apache License 2.0](LICENSE).
