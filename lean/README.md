# Lean formalization

Lean 4.36.0 with Mathlib v4.36.0. `lake-manifest.json` pins all dependencies.

```bash
lake exe cache get
```

```bash
lake build
```

There is no `sorry`, no `native_decide` and no custom axiom. `Final.lean` ends with `#print axioms`, which reports only `propext`, `Classical.choice` and `Quot.sound`.

## Definitions (`Upper.lean`, `Main7.lean`)

- `fixSet G`: the vertices fixed by every automorphism `G ≃g G`.
- `invTrees G`: the graphs `T` with `T ≤ G` and `T.IsTree` whose adjacency is preserved by every automorphism of `G`. `tauInv G` is the number of them.
- `IsMaximizer G`: `G` is connected with non-trivial automorphism group, and `tauInv G` is the maximum over all such graphs on the same vertex set.

## Main theorems

| Name | Statement |
|---|---|
| `conjecture_ge_six` (`Final.lean`) | for n ≥ 6, every maximizer has `(fixSet G).ncard = n - 2` and `Nat.card (G ≃g G) = 2` |
| `conjecture_false_five` (`Small.lean`) | for n = 5, maximizers exist and none of them has exactly 3 fixed vertices |
| `maximizer_exists` (`Final.lean`) | maximizers exist for n ≥ 2, so the theorems are not vacuous |
| `fan_ge`, `fan_fix`, `upper5` (`Small.lean`) | the fan has at least 3 invariant spanning trees; its fixed set is {0}; a 5-vertex graph with 3 fixed vertices has at most 2 |

## Files

- `MatrixTree.lean`: a weighted matrix tree theorem for parent functions.
- `TreeFun.lean`: rooted trees and parent functions.
- `CountUpper.lean`, `CountUpperB.lean`: upper bounds for equivariant parent functions, inverted edges, reduction to prime order.
- `Numerics.lean`: the numerical inequalities.
- `Tridiag.lean`, `Lower.lean`: tridiagonal determinants and the lower bound construction.
- `Main7.lean`: n ≥ 7. `Small.lean`: n = 5. `Final.lean`: n = 6 and the final theorem.

## Differences from the written proof

- Theorem C is not formalized.
- The upper bound in Lean uses a single automorphism of prime order, while `PROOF.md` counts over all orbits of the group. The conclusions of Theorems A and B are the same.
