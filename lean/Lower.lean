import Upper
import Tridiag

/-! # The lower bound construction -/

open Finset SimpleGraph

namespace InvTree

/-- Vertex set: `inl none = z`, `inl (some i) = p_{i+1}`, `inr _ = u, v`. -/
abbrev W (m : ℕ) := Option (Fin m) ⊕ Bool

/-- Adjacency on the path. -/
def pathAdj {m : ℕ} : Option (Fin m) → Option (Fin m) → Prop
  | some i, some j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  | _, _ => False

/-- Adjacency in the complement of `G₀`. -/
def coAdj {m : ℕ} : W m → W m → Prop
  | Sum.inl a, Sum.inl b => pathAdj a b
  | Sum.inl (some i), Sum.inr _ => i.1 = 0
  | Sum.inr _, Sum.inl (some i) => i.1 = 0
  | _, _ => False

lemma coAdj_symm {m : ℕ} (a b : W m) (h : coAdj a b) : coAdj b a := by
  rcases a with (_ | i) | s <;> rcases b with (_ | j) | t <;> simp_all [coAdj, pathAdj, or_comm]

lemma coAdj_irrefl {m : ℕ} (a : W m) : ¬ coAdj a a := by
  rcases a with (_ | i) | s <;> simp [coAdj, pathAdj]

/-- The graph of the construction. -/
def G0 (m : ℕ) : SimpleGraph (W m) where
  Adj a b := a ≠ b ∧ ¬ coAdj a b
  symm := ⟨fun a b h => ⟨h.1.symm, fun h' => h.2 (coAdj_symm b a h')⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma coAdj_iff {m : ℕ} (a b : W m) : coAdj a b ↔ a ≠ b ∧ ¬ (G0 m).Adj a b := by
  constructor
  · intro h; exact ⟨fun e => coAdj_irrefl a (e ▸ h), fun h' => h'.2 h⟩
  · rintro ⟨h1, h2⟩; by_contra h3; exact h2 ⟨h1, h3⟩

lemma coAdj_map {m : ℕ} {φ : Equiv.Perm (W m)} (h : InvUnder (G0 m) φ) (a b : W m) :
    coAdj (φ a) (φ b) ↔ coAdj a b := by
  rw [coAdj_iff, coAdj_iff, h a b]; simp

/-- Every automorphism of `G₀` fixes every vertex of `H`. -/
lemma rigid {m : ℕ} (hm : 3 ≤ m) {φ : Equiv.Perm (W m)} (h : InvUnder (G0 m) φ) (a : Option (Fin m)) :
    φ (Sum.inl a) = Sum.inl a := by
  have hc := coAdj_map h
  let P : (i : ℕ) → (hi : i < m) → W m := fun i hi => Sum.inl (some ⟨i, hi⟩)
  -- z
  have hz : φ (Sum.inl none) = Sum.inl none := by
    have h1 : ∀ y, ¬ coAdj (φ (Sum.inl none)) y := by
      intro y hy
      have := (hc (Sum.inl none) (φ.symm y)).1 (by rwa [φ.apply_symm_apply])
      revert this
      rcases φ.symm y with (_ | j) | t <;> simp [coAdj, pathAdj]
    generalize φ (Sum.inl none) = x at h1
    rcases x with (_ | i) | t
    · rfl
    · exfalso
      by_cases hi : i.1 = 0
      · exact h1 (Sum.inr true) hi
      · exact h1 (P (i.1-1) (by omega)) (Or.inr (by simp only; omega))
    · exact absurd rfl (h1 (P 0 (by omega)))
  -- p₁
  have h0 : φ (P 0 (by omega)) = P 0 (by omega) := by
    have h1 : coAdj (φ (P 0 (by omega))) (φ (Sum.inr true)) := (hc _ _).2 rfl
    have h2 : coAdj (φ (P 0 (by omega))) (φ (Sum.inr false)) := (hc _ _).2 rfl
    have h3 : coAdj (φ (P 0 (by omega))) (φ (P 1 (by omega))) := (hc _ _).2 (Or.inl rfl)
    have d1 : φ (Sum.inr true) ≠ φ (Sum.inr false) := fun e => by simpa using φ.injective e
    have d2 : φ (Sum.inr true) ≠ φ (P 1 (by omega)) := fun e => by simpa [P] using φ.injective e
    have d3 : φ (Sum.inr false) ≠ φ (P 1 (by omega)) := fun e => by simpa [P] using φ.injective e
    generalize φ (P 0 (by omega)) = x at h1 h2 h3
    generalize φ (Sum.inr true) = a at h1 d1 d2
    generalize φ (Sum.inr false) = b at h2 d1 d3
    generalize φ (P 1 (by omega)) = c at h3 d2 d3
    rcases x with (_ | i) | t
    · rcases a with (_ | j) | s <;> simp [coAdj, pathAdj] at h1
    · by_cases hi : i.1 = 0
      · simp only [P]; congr 2; exact Fin.ext hi
      · exfalso
        rcases a with (_ | j1) | s1 <;> simp only [coAdj, pathAdj] at h1
        · rcases b with (_ | j2) | s2 <;> simp only [coAdj, pathAdj] at h2
          · rcases c with (_ | j3) | s3 <;> simp only [coAdj, pathAdj] at h3
            · simp only [ne_eq, Sum.inl.injEq, Option.some.injEq, Fin.ext_iff] at d1 d2 d3
              omega
            · exact hi h3
          · exact hi h2
        · exact hi h1
    · exfalso
      rcases a with (_ | j1) | s1 <;> simp only [coAdj] at h1
      rcases b with (_ | j2) | s2 <;> simp only [coAdj] at h2
      apply d1; congr 2; exact Fin.ext (h1.trans h2.symm)
  -- p₂
  have h1 : φ (P 1 (by omega)) = P 1 (by omega) := by
    have e1 : coAdj (P 0 (by omega)) (φ (P 1 (by omega))) := by
      rw [← h0]; exact (hc _ _).2 (Or.inl rfl)
    have e2 : coAdj (φ (P 1 (by omega))) (φ (P 2 (by omega))) := (hc _ _).2 (Or.inl rfl)
    have e3 : φ (P 2 (by omega)) ≠ P 0 (by omega) := fun e => by
      rw [← h0] at e; simpa [P] using φ.injective e
    generalize φ (P 1 (by omega)) = x at e1 e2
    generalize φ (P 2 (by omega)) = y at e2 e3
    rcases x with (_ | i) | t
    · simp [P, coAdj, pathAdj] at e1
    · simp only [P, coAdj, pathAdj] at e1
      simp only [P]; congr 2; apply Fin.ext; simp only; omega
    · exfalso
      rcases y with (_ | j) | s <;> simp only [coAdj] at e2
      apply e3; simp only [P]; congr 2; exact Fin.ext e2
  have key : ∀ i, ∀ hi : i + 1 < m, φ (P i (by omega)) = P i (by omega) ∧ φ (P (i+1) hi) = P (i+1) hi := by
    intro i
    induction i with
    | zero => intro hi; exact ⟨h0, h1⟩
    | succ i ih =>
      intro hi
      obtain ⟨g1, g2⟩ := ih (by omega)
      refine ⟨g2, ?_⟩
      have e1 : coAdj (P (i+1) (by omega)) (φ (P (i+1+1) hi)) := by
        rw [← g2]; exact (hc _ _).2 (Or.inl rfl)
      have e2 : φ (P (i+1+1) hi) ≠ P i (by omega) := fun e => by
        rw [← g1] at e
        have := φ.injective e
        simp only [P, Sum.inl.injEq, Option.some.injEq, Fin.mk.injEq] at this
        omega
      generalize φ (P (i+1+1) hi) = x at e1 e2
      rcases x with (_ | j) | t
      · simp [P, coAdj, pathAdj] at e1
      · simp only [P, coAdj, pathAdj] at e1
        simp only [P, ne_eq, Sum.inl.injEq, Option.some.injEq, Fin.ext_iff] at e2
        simp only [P]; congr 2; apply Fin.ext; simp only; omega
      · simp [P, coAdj] at e1
  cases a with
  | none => exact hz
  | some i =>
    obtain ⟨i, hi⟩ := i
    by_cases h' : i + 1 < m
    · exact (key i h').1
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i-1, by omega⟩
      exact (key j hi).2

/-- Automorphisms send `inr` to `inr`. -/
lemma rigid_inr {m : ℕ} (hm : 3 ≤ m) {φ : Equiv.Perm (W m)} (h : InvUnder (G0 m) φ) (b : Bool) :
    ∃ b', φ (Sum.inr b) = Sum.inr b' := by
  cases hx : φ (Sum.inr b) with
  | inr b' => exact ⟨b', rfl⟩
  | inl a =>
    rw [← rigid hm h a] at hx
    exact absurd (φ.injective hx) (by simp)

/-- `inr false ↔ inr true` is an automorphism. -/
lemma swap_inv (m : ℕ) : InvUnder (G0 m) (Equiv.swap (Sum.inr true) (Sum.inr false)) := by
  have hs : ∀ x : W m, Equiv.swap (Sum.inr true : W m) (Sum.inr false) x = match x with
      | Sum.inl a => Sum.inl a
      | Sum.inr b => Sum.inr (!b) := by
    intro x
    rcases x with a | b
    · exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    · cases b <;> simp
  intro a b
  change (_ ≠ _ ∧ ¬ coAdj _ _) ↔ (_ ≠ _ ∧ ¬ coAdj _ _)
  rw [hs, hs]
  rcases a with (_ | i) | s <;> rcases b with (_ | j) | t <;> simp [coAdj]

/-- Equivariant parent functions give invariant trees. -/
lemma treeOf_inv {V : Type*} {z : V} {P : V → V} (hr : ∀ v, ∃ k, P^[k] v = z) {φ : Equiv.Perm V}
    (hz : φ z = z) (hc : ∀ v, P (φ v) = φ (P v)) : InvUnder (treeOf z P) φ := by
  intro a b
  have hne : ∀ x, φ x ≠ z ↔ x ≠ z := fun x => by
    rw [ne_eq, ne_eq, not_iff_not]
    constructor
    · intro e; exact φ.injective (e.trans hz.symm)
    · rintro rfl; exact hz
  rw [treeOf_adj hr, treeOf_adj hr, hne, hne, hc, hc, φ.injective.eq_iff, φ.injective.eq_iff]

/-- Build a parent function on all vertices from `w` and a parent function `q` on `H`. -/
def glue {m : ℕ} (w : Option (Fin m)) (q : Fin m → Option (Fin m)) : W m → W m
  | Sum.inl a => Sum.inl (step q a)
  | Sum.inr _ => Sum.inl w

lemma glue_iter {m : ℕ} (w : Option (Fin m)) (q : Fin m → Option (Fin m)) (k : ℕ) (a : Option (Fin m)) :
    (glue w q)^[k] (Sum.inl a) = Sum.inl ((step q)^[k] a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply]; exact ih _

lemma glue_reach {m : ℕ} (w : Option (Fin m)) {q : Fin m → Option (Fin m)} (hq : Rooted q) (v : W m) :
    ∃ k, (glue w q)^[k] v = Sum.inl none := by
  rcases v with a | b
  · obtain ⟨k, hk⟩ := hq a
    exact ⟨k, by rw [glue_iter, hk]⟩
  · obtain ⟨k, hk⟩ := hq w
    refine ⟨k+1, ?_⟩
    rw [Function.iterate_succ_apply]
    change (glue w q)^[k] (Sum.inl w) = _
    rw [glue_iter, hk]

/-- Admissible parents in `H`. -/
def okH {m : ℕ} (i : Fin m) (o : Option (Fin m)) : Prop := some i ≠ o ∧ ¬ pathAdj (some i) o

noncomputable instance {m : ℕ} (i : Fin m) (o) : Decidable (okH i o) := Classical.dec _

open Classical in
/-- Parent functions of the spanning trees of `H`, rooted at `z`. -/
noncomputable def QH (m : ℕ) : Finset (Fin m → Option (Fin m)) :=
  univ.filter fun q => Rooted (id ∘ q) ∧ ∀ i, okH i (q i)

lemma tau_G0_ge {m : ℕ} (hm : 3 ≤ m) : m * (QH m).card ≤ tauInv (G0 m) := by
  classical
  let w0 : Option (Fin m) := some ⟨0, by omega⟩
  let S : Finset (Option (Fin m) × (Fin m → Option (Fin m))) := (univ.erase w0) ×ˢ (QH m)
  have hS : S.card = m * (QH m).card := by
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_option,
      Fintype.card_fin, Nat.add_sub_cancel]
  rw [← hS, ← Set.ncard_coe_finset S]
  refine Set.ncard_le_ncard_of_injOn (fun x => treeOf (Sum.inl none) (glue x.1 x.2)) ?_ ?_ (Set.toFinite _)
  · rintro ⟨w, q⟩ hx
    simp only [S, QH, Finset.coe_product, Set.mem_prod, Finset.coe_erase, Finset.coe_univ, Finset.coe_filter,
      Finset.mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff] at hx
    obtain ⟨hw, hq, hok⟩ := hx
    have hr := glue_reach w hq
    refine ⟨?_, treeOf_isTree hr, ?_⟩
    · have key : ∀ a, a ≠ Sum.inl none → (G0 m).Adj a (glue w q a) := by
        intro a ha
        rcases a with (_ | i) | b
        · exact absurd rfl ha
        · have h1 := hok i
          refine ⟨fun e => h1.1 (Sum.inl.inj e), ?_⟩
          exact h1.2
        · refine ⟨by simp [glue], ?_⟩
          change ¬ coAdj (Sum.inr b) (Sum.inl w)
          rcases w with _ | i
          · exact fun h => h
          · intro h; exact hw (congrArg some (Fin.ext h))
      intro a b hab
      rcases (treeOf_adj hr a b).1 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h2]; exact key a h1
      · rw [← h2]; exact (key b h1).symm
    · intro φ
      have hφ := invUnder_of_iso φ
      refine treeOf_inv (φ := φ.toEquiv) hr (rigid hm hφ none) ?_
      intro v
      rcases v with a | b
      · rw [rigid hm hφ a]; exact (rigid hm hφ _).symm
      · obtain ⟨b', hb'⟩ := rigid_inr hm hφ b
        rw [hb']; exact (rigid hm hφ w).symm
  · rintro ⟨w, q⟩ hx ⟨w', q'⟩ hx' he
    simp only [S, QH, Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hx hx'
    have := treeOf_injective (z := (Sum.inl none : W m)) rfl rfl (glue_reach w hx.2.1) (glue_reach w' hx'.2.1) he
    have e1 : w = w' := Sum.inl.inj (congrFun this (Sum.inr true))
    have e2 : q = q' := by
      funext i; exact Sum.inl.inj (congrFun this (Sum.inl (some i)))
    rw [e1, e2]

end InvTree
