# The maximum number of invariant spanning trees: the conjecture fails for n = 5 and holds for n ≥ 6

[中文版](PROOF.zh.md)

## 0. Source and notation

A. Ortiz-Aquino, M. Gabbard, *Counting Invariant Spanning Trees of Symmetric Graphs*, [arXiv:2612.31667v1](https://arxiv.org/abs/2612.31667) (18 December 2026), page 11:

> **Conjecture 1.** For |V(G)| ≥ 5, the maximum number of invariant spanning trees obtained by a graph with non-trivial automorphism group is obtained only by graphs which have automorphism group Z₂ and |fix(G)| = |V(G)| − 2.

G is a connected simple graph on n vertices, Γ = Aut(G), fix(G) is the set of vertices fixed by every element of Γ, and f = |fix(G)|.
A spanning tree T of G is *invariant* if every element of Γ maps the edge set of T to itself. The number of invariant spanning trees is τ̃(G), and the number of all spanning trees is τ(G). Put

M(n) = max{ τ̃(G) : |V(G)| = n, G connected, Aut(G) ≠ 1 }.

Disconnected graphs have no spanning trees, so restricting to connected graphs loses nothing.

## 1. Results

**Theorem A.** The conjecture fails for n = 5: M(5) ≥ 3, attained by the fan K₁ ∨ P₄, which has only one fixed vertex, while every graph with f = 3 has τ̃ ≤ 2.

**Theorem B.** The conjecture holds for n ≥ 6: if Aut(G) ≠ 1 and τ̃(G) = M(n), then |fix(G)| = n−2 and Aut(G) ≅ Z₂.
Moreover, for n ≥ 7, every graph with Aut(G) ≠ 1 and f ≤ n−3 satisfies τ̃(G) ≤ (n−3)^{n−4} < M(n).

**Theorem C.** M(n) = (e^{−2} + o(1))·(n−2)^{n−3}.

## 2. Upper bounds

**Lemma 1 (weighted Cayley formula, classical).** Let x₀,…,x_r be commuting variables, r ≥ 1. Summing over all trees on {0,…,r} rooted at 0, written as parent maps q:{1..r}→{0..r},
Σ_q ∏\_{i=1}^r x_{q(i)} = x₀ (x₀+x₁+…+x_r)^{r−1}.

**Lemma 2.** Let Γ act on a set V with n elements. Let f be the number of fixed points and r ≥ 1 the number of orbits of length ≥ 2. The number of Γ-invariant trees on V is

- at most f^{f−1}·n^{r−1} if f ≥ 1;
- 0 if f = 0 and n is odd, and at most n^{r−1} ≤ n^{n/2−1} if f = 0 and n ≥ 4 is even.

*Proof.* Let T be an invariant tree and F the set of fixed points.

(1) f ≥ 1. The T-path between two fixed points is unique and its ends are fixed, so it is fixed pointwise. Hence T[F] is a tree on F, and there are at most f^{f−2} choices for it (Cayley; one choice if f = 1).
For v ∉ F let p(v) be the first step from v towards the subtree T[F]. T is determined by T[F] and p, and p(γv) = γp(v).
Let O₁,…,O_r be the orbits of length ≥ 2. The image p(O_i) is an orbit, so it is either a single point of F or some O_j. Put q(i) = 0 or q(i) = j accordingly.
The distance to F is constant on each orbit and drops by 1 along p, so q is a tree on {0,…,r} rooted at 0.
Given q, the restriction of p to O_i is determined by the image of one representative: at most f choices if q(i) = 0, and at most |O_j| choices if q(i) = j.
By Lemma 1 with x₀ = f and x_j = |O_j|, whose total is n, there are at most f·n^{r−1} maps p. Multiplying gives f^{f−1}·n^{r−1}.

(2) f = 0. The centre of a finite tree is a vertex or an edge and is preserved by every automorphism of the tree. There is no fixed point, so the centre is an edge ab. Γ preserves {a,b} but does not fix a, so {a,b} is an orbit of length 2, and some γ ∈ Γ swaps a and b.
This γ swaps the two components of T−ab, so n is even. If n ≥ 4, then r ≥ 2. Fix the central orbit O_c, of length 2, and attach the other r−1 orbits to it as in (1). By Lemma 1 there are at most 2·n^{r−2} such trees T.
There are at most r orbits of length 2, so the total is at most 2r·n^{r−2} ≤ n^{r−1}, because 2r ≤ n. ∎

**Lemma 3.** If n ≥ 7, Aut(G) ≠ 1 and f ≤ n−3, then τ̃(G) ≤ (n−3)^{n−4}.

*Proof.* Put m = n−f ≥ 3, so r ≤ ⌊m/2⌋. For n ≥ 7 we have n² ≤ (n−3)³ (for n = 7 this is 49 ≤ 64, and the right side grows faster), that is, n ≤ (n−3)^{3/2}. (∗)

- f ≥ 1, m = 3: here r = 1 and the bound is (n−3)^{n−4}.
- f ≥ 1, m = 4: the bound is n(n−4)^{n−5}. By Bernoulli, (n−3)^{n−5} ≥ (n−4)^{n−5}·(1+(n−5)/(n−4)), so it suffices that (n−3)(2n−9) ≥ n(n−4), that is, n²−11n+27 ≥ 0, which holds for n ≥ 8. For n = 7 directly, 7·3² = 63 ≤ 64 = 4³.
- f ≥ 1, m ≥ 5: put j = ⌊m/2⌋−1. Since f ≤ n−3, f^{f−1} ≤ (n−3)^{f−1} = (n−3)^{n−m−1}, so it suffices that n^j ≤ (n−3)^{m−3}.
  For m = 5, j = 1 and (∗) gives n ≤ (n−3)^{3/2} ≤ (n−3)². For m ≥ 6, (∗) gives n^j ≤ (n−3)^{3j/2}, and 3j/2 ≤ 3(m/2−1)/2 = 3m/4−3/2 ≤ m−3.
- f = 0: if n is odd, τ̃ = 0. If n is even the bound is n^{n/2−1}. For n = 8, 8³ = 512 ≤ 625 = 5⁴. For n ≥ 10, by (∗) it suffices that (3/2)(n/2−1) ≤ n−4, that is, n ≥ 10. ∎

## 3. Graphs with n−2 fixed vertices

**Lemma 4.** Let |fix(G)| = n−2 and let u, v be the other two vertices. Then Aut(G) = {1,(u v)} ≅ Z₂. Put H = G−{u,v} and S = N(u)∖{v}; then S = N(v)∖{u}. If n ≥ 3, then τ̃(G) = |S|·τ(H).

*Proof.* Every element of Γ can move only u and v, so Γ = {1,(u v)}, and hence S = N(v)∖{u}.
Let T be invariant. If uv ∈ T, then since n ≥ 3 and T is connected, one of u, v has another neighbour w in T. By invariance w is adjacent to both u and v, which gives a triangle, a contradiction. So uv ∉ T, and u and v have the same neighbours in T, all in S. Two common neighbours would give a 4-cycle, so there is exactly one common neighbour w ∈ S, both u and v are leaves, and T−{u,v} is a spanning tree of H.
Conversely, any w ∈ S and any spanning tree of H give an invariant spanning tree after adding uw and vw. ∎

## 4. The lower bound construction

**Lemma 5.** Let n ≥ 6 and x = n−4. Define a₀ = 1, a₁ = x, a_{k+1} = x·a_k − a_{k−1}. There is a graph G_n on n vertices with |fix(G_n)| = n−2 and τ̃(G_n) = (n−3)·a_x.

*Proof.* Let the complement of G_n be the path p₁p₂…p_{n−3} together with two leaves u, v attached to p₁ and an isolated vertex z.
Since n−3 ≥ 3, p₁ is the only vertex of degree 3 in the complement, and the three legs starting at it have lengths 1, 1 and n−4 ≥ 2. So the only automorphisms of the complement are the identity and (u v). A graph and its complement have the same automorphisms, so |fix(G_n)| = n−2.
S consists of all vertices of H except p₁, so |S| = n−3. H has N = n−2 vertices and is the complement of P_{N−1} ∪ K₁.
The Laplacian eigenvalues of P_m, with m = N−1, are 2−2cos(πi/m) for 0 ≤ i ≤ m−1, and those of P_m ∪ K₁ have one additional 0.
The Laplacian eigenvalues of the complement are 0 and N−λ, where λ runs over the eigenvalues belonging to vectors orthogonal to the all-ones vector. These are 0, N, and N−2+2cos(πi/m) for 1 ≤ i ≤ m−1. By the matrix tree theorem
τ(H) = ∏\_{i=1}^{m−1}(x+2cos(πi/m)) = U_{m−1}(x/2), where x = N−2 and U is the Chebyshev polynomial of the second kind. Since a_k = U_k(x/2) and m−1 = x, τ(H) = a_x. Lemma 4 gives the claim. ∎

**Lemma 6.** For x ≥ 3, a_x > (x+1)^{x−1}.

*Proof.* Put ρ_k = a_k/a_{k−1}. Then ρ₁ = x and ρ_{k+1} = x−1/ρ_k. By induction ρ_k ≥ x−1 ≥ 2, so ρ_k ≥ x−1/(x−1) for k ≥ 2. Hence a_x ≥ x·(x−1/(x−1))^{x−1}.
Put y = x/(x²−1). Then (x−1/(x−1))/(x+1) = 1−y and 0 < y < 1. With m = x−1 ≥ 2, Bernoulli gives
(1−y)^m = (1−y)²(1−y)^{m−2} ≥ (1−2y+y²)(1−(m−2)y) = 1−my+(2m−3)y²−(m−2)y³ ≥ 1−my+(m−1)y².
(Bernoulli's inequality for the exponent m−2 holds for 0 < y < 1, (1−y)² ≥ 0, and the last step uses y³ ≤ y².)
Moreover 1−my = 1−x/(x+1) = 1/(x+1). Therefore
a_x/(x+1)^{x−1} ≥ x/(x+1) + x³(x−2)/(x²−1)².
The right side exceeds 1 if and only if x³(x−2) > (x−1)²(x+1) = x³−x²−x+1, which holds because x³(x−2) ≥ x³ for x ≥ 3. ∎

## 5. Proof of Theorem B

**n ≥ 7.** By Lemmas 5 and 6 with x = n−4 ≥ 3, M(n) ≥ (n−3)·a_{n−4} > (n−3)·(n−3)^{n−5} = (n−3)^{n−4}. By Lemma 3, no graph with f ≤ n−3 attains M(n).
A non-trivial automorphism moves at least two vertices, so f ≤ n−2. A maximizer therefore has f = n−2, and Aut(G) ≅ Z₂ by Lemma 4.

**n = 6.**
- M(6) ≥ 16: let H be K₄ on {1,2,3,4} minus the edge 34, so τ(H) = 8, and let S = {1,3}, with u and v adjacent only to S. The complement has edges 34, u2, u4, v2, v4, uv. In the complement, vertex 1 has degree 0, vertex 3 has degree 1, vertex 2 has degree 2, and 4, u, v have degree 3. Vertex 4 is the only neighbour of 3. So 1, 2, 3, 4 are all fixed and f = 4. By Lemma 4, τ̃ = 2·8 = 16.
- f = 3: r = 1 and the bound is 3² = 9. f = 2: r ≤ 2 and the bound is 2·6 = 12. f = 1: r ≤ 2 and the bound is 6.
- f = 0: suppose τ̃(G) > 0. By the proof of Lemma 2(2) there is a central orbit of length 2. If r ≤ 2, the bound is n^{r−1} ≤ 6. If r = 3, the three orbits A, B, C all have length 2.
  The tree of orbits is connected and there are equivariant maps between adjacent orbits, so the actions of Γ on A, B and C have the same kernel. This kernel is therefore trivial, and Γ = {1,γ}, where γ swaps all three pairs at once.
  Under γ, the edges between A and B split into orbits of size 2, which are perfect matchings; let α ∈ {0,1,2} be their number, and define β for B, C and δ for A, C in the same way. Let k ≤ 3 be the number of edges inside the pairs. Then τ̃(G) = k(αβ+βδ+αδ).
  If two of α, β, δ equal 2, say A is completely joined to both B and C, then swapping the two vertices of A and fixing everything else is an automorphism of G, which contradicts Γ = {1,γ}. So at most one of them equals 2, and τ̃(G) ≤ 3·(2+2+1) = 15 < 16.

So for n = 6 a maximizer also has f = 4, and Aut(G) ≅ Z₂ by Lemma 4. ∎

## 6. Proof of Theorem A

In the fan K₁ ∨ P₄ the centre w is adjacent to every vertex of the path b–a–a′–b′. It is the only vertex of degree 4, and removing it leaves P₄, whose only non-trivial automorphism is the reversal. So Aut ≅ Z₂, fix = {w} and f = 1 ≠ 3.
The trees {wa,wa′,wb,wb′}, {wa,wa′,ab,a′b′} and {wb,wb′,ab,a′b′} are all invariant, so M(5) ≥ 3.

Now let n = 5 and f = 3. By Lemma 4, τ̃ = |S|·τ(H) with |V(H)| = 3, and H has no non-trivial automorphism preserving S, since such an automorphism would extend to G.
If H = K₃, two vertices are both in S or both outside S, and swapping them is a contradiction. If H = P₃, then τ(H) = 1, and |S| = 3 is impossible because the reversal would preserve S, so τ̃ ≤ 2. If H is disconnected, τ̃ = 0.
So no graph with f = 3 attains M(5), and the conjecture fails for n = 5. ∎

*Remark.* The paper states that all maximizers it found, except the trees, have a fixed point set of size |V(G)|−2. This is not correct for n = 5: the unique maximizer it gives there, with graph6 code `DU{`, is the fan K₁ ∨ P₄.

## 7. Proof of Theorem C

Put N = n−2.

*Lower bound.* By Lemma 5, M(n) ≥ (N−1)·∏\_{i=1}^{N−2}(N−2+2cosθ_i) with θ_i = πi/(N−1). Taking out N^{N−2} leaves the factors 1−(2−2cosθ_i)/N, and Σ_i cosθ_i = 0. The logarithm of their product is −2(N−2)/N+O(1/N) → −2. So M(n) ≥ (e^{−2}−o(1))·N^{N−1}.

*Upper bound.* By Theorem B we may assume f = n−2, so τ̃ = |S|·τ(H) ≤ N·τ(H), and H has no non-trivial automorphism preserving S.
Colour the vertices of the complement H̄ with two colours according to membership in S. The connected components of H̄ that are trees are then pairwise non-isomorphic as coloured graphs, since otherwise two of them could be swapped.
Fix t. There are only finitely many two-coloured trees on at most t vertices, say C_t. So at most C_t+N/t components of H̄ are trees, and |E(H̄)| ≥ N−N/t−C_t.
By the matrix tree theorem and the inequality of arithmetic and geometric means,
τ(H) ≤ (1/N)·(2|E(H)|/(N−1))^{N−1} = N^{N−2}·(1−2|E(H̄)|/(N(N−1)))^{N−1} ≤ N^{N−2}·exp(−2|E(H̄)|/N).
So limsup M(n)/N^{N−1} ≤ e^{−2(1−1/t)}, and letting t → ∞ gives the claim. ∎

By Lemma 3, all other graphs have τ̃ ≤ (n−3)^{n−4} = O(M(n)/n), so the maximizers beat every other type of graph by a factor of order n.
