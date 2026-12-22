import Main7

/-! # The case n = 5, and general lemmas also used for n = 6 -/

open Finset SimpleGraph

namespace InvTree

section general
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- A family of equivariant parent functions bounds the number of invariant spanning trees from below. -/
lemma tauInv_ge_of_family (G : SimpleGraph V) (z : V) (hz : ∀ φ : Equiv.Perm V, InvUnder G φ → φ z = z)
    {ι : Type*} [Fintype ι] (P : ι → V → V) (hinj : Function.Injective P) (h0 : ∀ i, P i z = z)
    (hr : ∀ i v, ∃ k, (P i)^[k] v = z) (hadj : ∀ i v, v ≠ z → G.Adj v (P i v))
    (heq : ∀ φ : Equiv.Perm V, InvUnder G φ → ∀ i v, P i (φ v) = φ (P i v)) :
    Fintype.card ι ≤ tauInv G := by
  classical
  have h1 : (Set.range fun i => treeOf z (P i)).ncard = Fintype.card ι := by
    rw [← Set.image_univ, Set.ncard_image_of_injective, Set.ncard_univ, Nat.card_eq_fintype_card]
    intro i j hij
    exact hinj (treeOf_injective (h0 i) (h0 j) (hr i) (hr j) hij)
  rw [← h1]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨i, rfl⟩
  refine ⟨?_, treeOf_isTree (hr i), ?_⟩
  · intro a b hab
    rcases (treeOf_adj (hr i) a b).1 hab with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [← h3]; exact hadj i a h2
    · rw [← h3]; exact (hadj i b h2).symm
  · intro φ
    have hφ := invUnder_of_iso φ
    exact treeOf_inv (φ := φ.toEquiv) (hr i) (hz _ hφ) (heq _ hφ i)

omit [DecidableEq V] in
/-- The degree sum of a tree. -/
lemma tree_deg_sum {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    (∑ a, ∑ b, if T.Adj a b then 1 else 0) + 2 = 2 * Fintype.card V := by
  classical
  have h1 := T.sum_degrees_eq_twice_card_edges
  have h2 := hT.card_edgeFinset
  have h3 : ∀ a, (∑ b, if T.Adj a b then 1 else 0) = T.degree a := by
    intro a
    rw [← Finset.card_filter, ← T.card_neighborFinset_eq_degree]
    congr 1; ext b; simp
  simp only [h3]
  rw [h1, ← h2]; ring

omit [Fintype V] [DecidableEq V] in
/-- A connected graph has an edge across every nontrivial cut. -/
lemma crossing {T : SimpleGraph V} (hT : T.Connected) (S : V → Bool) {a b : V} (ha : S a = true) (hb : S b = false) :
    ∃ u v, T.Adj u v ∧ S u = true ∧ S v = false := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p⟩ := hT.1 a b
  have : ∀ {x y : V}, T.Walk x y → S x = true → S y = true := by
    intro x y p
    induction p with
    | nil => exact id
    | cons h _ ih =>
      intro hx
      apply ih
      have := hcon _ _ h hx
      simpa using this
  rw [this p ha] at hb
  exact absurd hb (by simp)

end general

/-! ## n = 5 -/

/-- Indices of the 7 edge orbits of the transposition (3 4) on 5 points. -/
def idx5 (a b : Fin 5) : Option (Fin 7) :=
  match a.1, b.1 with
  | 0,1 => some 0 | 1,0 => some 0
  | 0,2 => some 1 | 2,0 => some 1
  | 1,2 => some 2 | 2,1 => some 2
  | 0,3 => some 3 | 0,4 => some 3 | 3,0 => some 3 | 4,0 => some 3
  | 1,3 => some 4 | 1,4 => some 4 | 3,1 => some 4 | 4,1 => some 4
  | 2,3 => some 5 | 2,4 => some 5 | 3,2 => some 5 | 4,2 => some 5
  | 3,4 => some 6 | 4,3 => some 6
  | _,_ => none

def bit {n : ℕ} (g : Fin n → Bool) : Option (Fin n) → Bool
  | none => false
  | some i => g i

def end5 : Fin 7 → Fin 5 × Fin 5 := ![(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(3,4)]

noncomputable def bits5 (S : SimpleGraph (Fin 5)) : Fin 7 → Bool := by
  classical exact fun i => decide (S.Adj (end5 i).1 (end5 i).2)

lemma bits5_iff (S : SimpleGraph (Fin 5)) (i : Fin 7) : bits5 S i = true ↔ S.Adj (end5 i).1 (end5 i).2 := by
  simp only [bits5, decide_eq_true_eq]

lemma adj_bits5 {S : SimpleGraph (Fin 5)} (h : InvUnder S (Equiv.swap 3 4)) (a b : Fin 5) :
    S.Adj a b ↔ bit (bits5 S) (idx5 a b) = true := by
  classical
  have e : ∀ x y, S.Adj x y ↔ S.Adj y x := fun x y => S.adj_comm x y
  have h0 := h 0 3; have h1 := h 1 3; have h2 := h 2 3
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at h0 h1 h2
  fin_cases a <;> fin_cases b <;>
    simp [bit, idx5, bits5_iff, end5, h0, h1, h2, e 1 0, e 2 0, e 2 1, e 3 0, e 3 1, e 3 2, e 4 0, e 4 1, e 4 2, e 4 3]

/-- Bit table of the invariant trees: `w` is the common neighbour of 3 and 4, `o` is the edge missing on `H`. -/
def tb5 (w o : Fin 3) : Fin 7 → Bool := ![o ≠ 0, o ≠ 1, o ≠ 2, w = 0, w = 1, w = 2, false]

def cuts5 : Fin 7 → Fin 5 → Bool :=
  ![![true,false,false,false,false], ![false,true,false,false,false], ![false,false,true,false,false],
    ![false,false,false,true,true], ![true,true,false,false,false], ![true,false,true,false,false], ![false,true,true,false,false]]

lemma tree5_bits : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
    (∑ a : Fin 5, ∑ b : Fin 5, if bit ![b0,b1,b2,b3,b4,b5,b6] (idx5 a b) = true then 1 else 0) + 2 = 10 →
    (∀ c : Fin 7, ∃ u v : Fin 5, bit ![b0,b1,b2,b3,b4,b5,b6] (idx5 u v) = true ∧ cuts5 c u = true ∧ cuts5 c v = false) →
    ∃ w o : Fin 3, ![b0,b1,b2,b3,b4,b5,b6] = tb5 w o := by
  decide +kernel

lemma count5 : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
    (∀ p : Fin 3, ∃ a b : Fin 5, bit ![b0,b1,b2,b3,b4,b5,b6] (idx5 (Equiv.swap (![0,0,1] p) (![1,2,2] p) a) (Equiv.swap (![0,0,1] p) (![1,2,2] p) b))
        ≠ bit ![b0,b1,b2,b3,b4,b5,b6] (idx5 a b)) →
    (univ.filter fun x : Fin 3 × Fin 3 => ∀ i : Fin 7, tb5 x.1 x.2 i = true → ![b0,b1,b2,b3,b4,b5,b6] i = true).card ≤ 2 := by
  decide +kernel

lemma vec7 (g : Fin 7 → Bool) : g = ![g 0, g 1, g 2, g 3, g 4, g 5, g 6] := by
  funext i; fin_cases i <;> rfl

lemma upper5_std {G : SimpleGraph (Fin 5)} (hs : InvUnder G (Equiv.swap 3 4))
    (hf : ∀ φ : Equiv.Perm (Fin 5), InvUnder G φ → φ 0 = 0 ∧ φ 1 = 1 ∧ φ 2 = 2) : tauInv G ≤ 2 := by
  classical
  have hG := adj_bits5 hs
  have hcount := count5 (bits5 G 0) (bits5 G 1) (bits5 G 2) (bits5 G 3) (bits5 G 4) (bits5 G 5) (bits5 G 6)
  rw [← vec7] at hcount
  have hc := hcount (by
    intro p
    by_contra hcon
    push Not at hcon
    have hinv : InvUnder G (Equiv.swap (![0,0,1] p) (![1,2,2] p)) := by
      intro a b; rw [hG, hG, hcon a b]
    have := hf _ hinv
    revert this
    fin_cases p <;> decide)
  refine le_trans ?_ hc
  let F : Fin 3 × Fin 3 → SimpleGraph (Fin 5) := fun x =>
    SimpleGraph.fromRel fun a b => bit (tb5 x.1 x.2) (idx5 a b) = true
  have hsub : invTrees G ⊆ F '' ((univ.filter fun x : Fin 3 × Fin 3 => ∀ i : Fin 7, tb5 x.1 x.2 i = true → bits5 G i = true : Finset _) : Set _) := by
    rintro T ⟨h1, h2, h3⟩
    have hTs : InvUnder T (Equiv.swap 3 4) := h3 (isoOf hs)
    have hT := adj_bits5 hTs
    have hdeg := tree_deg_sum h2
    simp only [hT] at hdeg
    have hcut : ∀ c : Fin 7, ∃ u v : Fin 5, bit (bits5 T) (idx5 u v) = true ∧ cuts5 c u = true ∧ cuts5 c v = false := by
      intro c
      have : ∃ a b, cuts5 c a = true ∧ cuts5 c b = false := by revert c; decide
      obtain ⟨a, b, ha, hb⟩ := this
      obtain ⟨u, v, h, hu, hv⟩ := crossing h2.1 (cuts5 c) ha hb
      exact ⟨u, v, (hT u v).1 h, hu, hv⟩
    have htb := tree5_bits (bits5 T 0) (bits5 T 1) (bits5 T 2) (bits5 T 3) (bits5 T 4) (bits5 T 5) (bits5 T 6)
    rw [← vec7] at htb
    obtain ⟨w, o, hwo⟩ := htb (by rw [hdeg]; simp) hcut
    refine ⟨(w, o), ?_, ?_⟩
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      intro i hi
      rw [← hwo] at hi
      rw [bits5_iff] at hi ⊢
      exact h1 hi
    · ext a b
      simp only [F, fromRel_adj, ← hwo, ← hT]
      constructor
      · rintro ⟨_, h | h⟩
        · exact h
        · exact h.symm
      · intro h; exact ⟨h.ne, Or.inl h⟩
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_image_le (Set.toFinite _)).trans ?_)
  rw [Set.ncard_coe_finset]

/-- If `|V| = 5` and `|fix(G)| = 3`, there are at most 2 invariant spanning trees. -/
theorem upper5 {G : SimpleGraph (Fin 5)} (h : (fixSet G).ncard = 3) : tauInv G ≤ 2 := by
  classical
  have hc := Set.ncard_add_ncard_compl (fixSet G)
  rw [h, Nat.card_eq_fintype_card, Fintype.card_fin] at hc
  obtain ⟨x, y, hxy, hcov⟩ := Set.ncard_eq_two.1 (by omega : (fixSet G)ᶜ.ncard = 2)
  have hmem : ∀ v, v ∉ fixSet G ↔ v = x ∨ v = y := by
    intro v; have := Set.ext_iff.1 hcov v; simpa using this
  obtain ⟨φ, hφ, hφx⟩ := not_mem_fixSet ((hmem x).2 (Or.inl rfl))
  have hnf : ∀ v, v ∉ fixSet G → φ v ∉ fixSet G := by
    intro v hv h'
    apply hv
    have h1 := h' (isoOf ((autGroup G).inv_mem hφ))
    have e : (isoOf ((autGroup G).inv_mem hφ)) (φ v) = v := φ.symm_apply_apply v
    rw [e] at h1; rw [h1]; exact h'
  have h1 : φ x = y := by
    rcases (hmem _).1 (hnf x ((hmem x).2 (Or.inl rfl))) with e | e
    · exact absurd e hφx
    · exact e
  have h2 : φ y = x := by
    rcases (hmem _).1 (hnf y ((hmem y).2 (Or.inr rfl))) with e | e
    · exact e
    · exact absurd (φ.injective (h1.trans e.symm)) hxy
  have hsw : φ = Equiv.swap x y := by
    ext v : 1
    by_cases hv : v ∈ fixSet G
    · have hvx : v ≠ x := fun e => (hmem x).2 (Or.inl rfl) (e ▸ hv)
      have hvy : v ≠ y := fun e => (hmem y).2 (Or.inr rfl) (e ▸ hv)
      rw [Equiv.swap_apply_of_ne_of_ne hvx hvy]
      exact hv (isoOf hφ)
    · rcases (hmem v).1 hv with rfl | rfl
      · rw [h1, Equiv.swap_apply_left]
      · rw [h2, Equiv.swap_apply_right]
  obtain ⟨e, hex, hey⟩ : ∃ e : Equiv.Perm (Fin 5), e x = 3 ∧ e y = 4 := by
    revert hxy; clear * -; revert x y; decide +kernel
  let G' := G.comap e.symm
  let f : G ≃g G' := ⟨e, by intro a b; simp [G']⟩
  refine (tauInv_le_of_iso f).trans (upper5_std ?_ ?_)
  · intro a b
    have h3 := hφ (e.symm a) (e.symm b)
    have key : ∀ a, e.symm (Equiv.swap 3 4 a) = φ (e.symm a) := by
      intro a
      rw [hsw, ← hex, ← hey]
      rw [Equiv.swap_apply_apply]
      exact e.symm_apply_apply _
    simp only [G', comap_adj, key]; exact h3
  · intro θ hθ
    have hfix : ∀ v, v ≠ x → v ≠ y → θ (e v) = e v := by
      intro v hvx hvy
      have hv : v ∈ fixSet G := by by_contra hc; rcases (hmem v).1 hc with h | h; exacts [hvx h, hvy h]
      have := hv ((f.trans (isoOf hθ)).trans f.symm)
      have h5 := congrArg e this
      have h6 : e (((f.trans (isoOf hθ)).trans f.symm) v) = θ (e v) := e.apply_symm_apply _
      rw [h6] at h5; exact h5
    have hall : ∀ t : Fin 5, t ≠ 3 → t ≠ 4 → θ t = t := by
      intro t h3 h4
      have := hfix (e.symm t) (fun h => h3 (by rw [← hex, ← h, e.apply_symm_apply]))
        (fun h => h4 (by rw [← hey, ← h, e.apply_symm_apply]))
      rwa [e.apply_symm_apply] at this
    exact ⟨hall 0 (by decide) (by decide), hall 1 (by decide) (by decide), hall 2 (by decide) (by decide)⟩

/-- The fan `K₁ ∨ P₄`: 0 is the centre and 1–2–3–4 is the path. -/
def fanB (a b : Fin 5) : Bool := (a ≠ b) && (a = 0 || b = 0 || a.1 + 1 = b.1 || b.1 + 1 = a.1)
def fan : SimpleGraph (Fin 5) where
  Adj a b := fanB a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

lemma fan_aut : ∀ φ : Equiv.Perm (Fin 5), (∀ a b, (fanB (φ a) (φ b) = true ↔ fanB a b = true)) →
    φ = 1 ∨ φ = ⟨![0,4,3,2,1], ![0,4,3,2,1], by decide, by decide⟩ := by decide +kernel

def fanP : Fin 3 → Fin 5 → Fin 5 := ![![0,0,0,0,0], ![0,2,0,0,3], ![0,0,1,4,0]]

theorem fan_ge : 3 ≤ tauInv fan := by
  refine tauInv_ge_of_family fan 0 ?_ fanP (by decide) (by decide) ?_ (by unfold fan; decide) ?_
  · intro φ h
    rcases fan_aut φ h with rfl | rfl <;> rfl
  · intro i v
    refine ⟨3, ?_⟩
    revert i v; decide
  · intro φ h
    rcases fan_aut φ h with rfl | rfl
    · intro i v; rfl
    · decide

lemma fan_rev : InvUnder fan (⟨![0,4,3,2,1], ![0,4,3,2,1], by decide, by decide⟩ : Equiv.Perm (Fin 5)) := by
  unfold InvUnder fan; decide

theorem fan_fix : fixSet fan = {0} := by
  ext v
  simp only [Set.mem_singleton_iff]
  constructor
  · intro h
    have := h (isoOf fan_rev)
    change (![0,4,3,2,1] : Fin 5 → Fin 5) v = v at this
    clear h; revert v; decide
  · rintro rfl φ
    rcases fan_aut φ.toEquiv (invUnder_of_iso φ) with h | h
    · exact congrArg (fun g : Equiv.Perm (Fin 5) => g 0) h
    · exact congrArg (fun g : Equiv.Perm (Fin 5) => g 0) h

lemma fan_nontrivial : Nontrivial (fan ≃g fan) := by
  refine ⟨isoOf fan_rev, 1, fun e => ?_⟩
  have := congrArg (fun g : fan ≃g fan => g 1) e
  exact absurd this (by change ¬ ((4 : Fin 5) = 1); decide)

lemma exists_maximizer {V : Type*} [Finite V] {G₀ : SimpleGraph V} (h1 : G₀.Connected) (h2 : Nontrivial (G₀ ≃g G₀)) :
    ∃ G : SimpleGraph V, IsMaximizer G := by
  obtain ⟨G, ⟨hG1, hG2⟩, hG⟩ := Set.exists_max_image {G : SimpleGraph V | G.Connected ∧ Nontrivial (G ≃g G)} tauInv
    (Set.toFinite _) ⟨G₀, h1, h2⟩
  exact ⟨G, hG1, hG2, fun G' h h' => hG G' ⟨h, h'⟩⟩

/-- **Theorem A**: the conjecture fails for `n = 5`. Maximizers exist, and no maximizer has `n - 2 = 3` fixed vertices. -/
theorem conjecture_false_five :
    (∃ G : SimpleGraph (Fin 5), IsMaximizer G) ∧
      ∀ G : SimpleGraph (Fin 5), IsMaximizer G → (fixSet G).ncard ≠ 3 := by
  have hc : fan.Connected := connected_of_tauInv_pos (lt_of_lt_of_le (by norm_num) fan_ge)
  refine ⟨exists_maximizer hc fan_nontrivial, ?_⟩
  intro G hG h
  have h1 := upper5 h
  have h2 := hG.2.2 fan hc fan_nontrivial
  have h3 := fan_ge
  omega

end InvTree
