import CountUpperB
import Numerics

/-! # Definitions, and the upper bound for n ≥ 7 -/

open Finset SimpleGraph

namespace InvTree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `fix(G)`: the vertices fixed by every automorphism of `G`. -/
def fixSet {V : Type*} (G : SimpleGraph V) : Set V := {v | ∀ φ : G ≃g G, φ v = v}

/-- Invariant spanning trees: spanning trees `T` of `G` whose adjacency is preserved by every automorphism of `G`. -/
def invTrees {V : Type*} (G : SimpleGraph V) : Set (SimpleGraph V) :=
  {T | T ≤ G ∧ T.IsTree ∧ ∀ φ : G ≃g G, ∀ a b, T.Adj (φ a) (φ b) ↔ T.Adj a b}

/-- The number of invariant spanning trees. -/
noncomputable def tauInv {V : Type*} (G : SimpleGraph V) : ℕ := (invTrees G).ncard

/-- The automorphism group, as a subgroup of the permutation group. -/
def autGroup {V : Type*} (G : SimpleGraph V) : Subgroup (Equiv.Perm V) where
  carrier := {φ | InvUnder G φ}
  mul_mem' := by intro a b ha hb x y; exact (ha _ _).trans (hb x y)
  one_mem' := by intro x y; exact Iff.rfl
  inv_mem' := by
    intro a ha x y
    have := ha (a⁻¹ x) (a⁻¹ y)
    have h : ∀ z, a (a⁻¹ z) = z := fun z => a.apply_symm_apply z
    rw [h, h] at this
    exact this.symm

lemma mem_autGroup {V : Type*} {G : SimpleGraph V} {φ : Equiv.Perm V} : φ ∈ autGroup G ↔ InvUnder G φ := Iff.rfl

def isoOf {V : Type*} {G : SimpleGraph V} {φ : Equiv.Perm V} (h : InvUnder G φ) : G ≃g G := ⟨φ, by intro a b; exact h a b⟩

lemma invUnder_of_iso {V : Type*} {G : SimpleGraph V} (φ : G ≃g G) : InvUnder G φ.toEquiv := fun _ _ => φ.map_adj_iff

lemma not_mem_fixSet {V : Type*} {G : SimpleGraph V} {v : V} (h : v ∉ fixSet G) : ∃ φ ∈ autGroup G, φ v ≠ v := by
  simp only [fixSet, Set.mem_ofPred_eq, not_forall] at h
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.toEquiv, invUnder_of_iso φ, hφ⟩

omit [DecidableEq V] in
lemma tauInv_le {G : SimpleGraph V} {ψ : Equiv.Perm V} (hψ : ψ ∈ autGroup G) :
    tauInv G ≤ ({T : SimpleGraph V | T.IsTree ∧ InvUnder T ψ}).ncard := by
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro T ⟨_, h2, h3⟩
  exact ⟨h2, h3 (isoOf hψ)⟩

/-- Lemma 2(1): the upper bound when there is a fixed point. -/
theorem upper_fixed {G : SimpleGraph V} {ψ : Equiv.Perm V} (hψ : ψ ∈ autGroup G) {z : V} (hz : ψ z = z)
    (hsupp : 0 < ψ.support.card) :
    ∃ g r, g + 1 + ψ.support.card = Fintype.card V ∧ 2 * (r+1) ≤ ψ.support.card ∧
      tauInv G ≤ (g+1)^g * (Fintype.card V)^r := by
  classical
  have hsupp' : (univ.filter fun v => ψ v ≠ v) = ψ.support := by ext v; simp
  have htwo := two_mul_card_CycI ψ
  rw [hsupp'] at htwo
  have htot : (univ.filter fun v => ψ v = v).card + ψ.support.card = Fintype.card V := by
    rw [← Finset.card_univ, ← hsupp']; exact Finset.card_filter_add_card_filter_not _
  have hA := upperA ψ z hz
  have hfix : (univ.filter fun v => ψ v = v).card = Fintype.card (FixI ψ z) + 1 := by
    have h1 : (univ.filter fun v => ψ v = v) = insert z (univ.filter fun v => ψ v = v ∧ v ≠ z) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases h : v = z
      · simp [h, hz]
      · simp [h]
    rw [h1, Finset.card_insert_of_notMem (by simp), Fintype.card_subtype]
  have hr : 0 < Fintype.card (CycI ψ) := by
    obtain ⟨v, hv⟩ := Finset.card_pos.1 hsupp
    exact Fintype.card_pos_iff.2 ⟨⟨_, out_moved (Equiv.Perm.mem_support.1 hv)⟩⟩
  obtain ⟨r, hr'⟩ : ∃ r, Fintype.card (CycI ψ) = r + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [hr', pow_succ, ← mul_assoc] at hA
  have hA' := Nat.le_of_mul_le_mul_right hA (Fintype.card_pos_iff.2 ⟨z⟩)
  exact ⟨_, r, by omega, by omega, (tauInv_le hψ).trans hA'⟩

/-- Lemma 3: the upper bound when `n = N+3 ≥ 7` and at least three vertices are not fixed. -/
theorem upper_main (N : ℕ) (hN : 4 ≤ N) (hV : Fintype.card V = N + 3) (G : SimpleGraph V)
    {x y w : V} (hx : x ∉ fixSet G) (hy : y ∉ fixSet G) (hw : w ∉ fixSet G)
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w) :
    tauInv G ≤ N ^ (N-1) ∨ (N = 5 ∧ tauInv G ≤ 9 ^ 3) := by
  classical
  obtain ⟨φ, hφ, h3⟩ := exists_moves_three (autGroup G) (not_mem_fixSet hx) (not_mem_fixSet hy)
    (not_mem_fixSet hw) hxy hxw hyw
  obtain ⟨k, q, hq, hpow, hsupp⟩ := exists_prime_pow h3
  set ψ := φ ^ k with hψdef
  have hψ : ψ ∈ autGroup G := (autGroup G).pow_mem hφ k
  have hle := tauInv_le hψ
  have hsupp' : (univ.filter fun v => ψ v ≠ v) = ψ.support := by ext v; simp
  have htwo := two_mul_card_CycI ψ
  rw [hsupp'] at htwo
  have htot : (univ.filter fun v => ψ v = v).card + ψ.support.card = N + 3 := by
    rw [← hV, ← Finset.card_univ, ← hsupp']; exact Finset.card_filter_add_card_filter_not _
  by_cases hf : ∃ z, ψ z = z
  · left
    obtain ⟨z, hz⟩ := hf
    obtain ⟨g, r, h1, h2, h4⟩ := upper_fixed hψ hz (by omega)
    rw [hV] at h1 h4
    exact h4.trans (num_fixed N g ψ.support.card r hN h1 hsupp h2)
  · push Not at hf
    have hsub : ({T : SimpleGraph V | T.IsTree ∧ InvUnder T ψ})
        ⊆ {T : SimpleGraph V | T.IsTree ∧ InvUnder T ψ ∧ ∃ a, T.Adj a (ψ a) ∧ ψ (ψ a) = a} := by
      rintro T ⟨h1, h2⟩
      exact ⟨h1, h2, exists_inverted h1 h2 hq hpow hf⟩
    have hle2 := hle.trans (Set.ncard_le_ncard hsub (Set.toFinite _))
    have hB := upperB ψ
    have hcyc : Fintype.card (CycI ψ) = Fintype.card (Cyc ψ) :=
      Fintype.card_congr (Equiv.subtypeUnivEquiv fun c => hf _)
    have hs : ψ.support.card = N + 3 := by
      have : (univ.filter fun v => ψ v = v).card = 0 := by simp [hf]
      omega
    have hr : 0 < Fintype.card (Cyc ψ) := Fintype.card_pos_iff.2 ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid ψ) x⟩
    obtain ⟨r, hr'⟩ : ∃ r, Fintype.card (Cyc ψ) = r + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
    rw [hr', hV, pow_succ] at hB
    have hB' := hle2.trans (Nat.le_of_mul_le_mul_right hB (by omega))
    by_cases h5 : N = 5
    · right
      refine ⟨h5, hB'.trans ?_⟩
      subst h5
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    · left
      exact hB'.trans (num_free N r hN h5 (by omega))

end InvTree
