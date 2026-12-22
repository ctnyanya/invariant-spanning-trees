import Mathlib

/-! # Trees and parent functions -/

open Finset SimpleGraph

namespace InvTree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Parent function: for `v ≠ z` it is the unique neighbour of `v` closer to `z`. -/
def IsPar (T : SimpleGraph V) (z : V) (p : V → V) : Prop :=
  p z = z ∧ ∀ v, v ≠ z → T.Adj v (p v) ∧ T.dist (p v) z < T.dist v z ∧
    ∀ w, T.Adj v w → T.dist w z < T.dist v z → w = p v

omit [Fintype V] in
lemma exists_isPar {T : SimpleGraph V} (hT : T.IsTree) (z : V) : ∃ p, IsPar T z p := by
  classical
  have key : ∀ v, v ≠ z → ∃ w, T.Adj v w ∧ T.dist w z < T.dist v z ∧
      ∀ w', T.Adj v w' → T.dist w' z < T.dist v z → w' = w := by
    intro v hv
    obtain ⟨P, hP, hlen⟩ := (hT.1 v z).exists_path_of_dist
    cases P with
    | nil => exact absurd rfl hv
    | @cons _ w _ hvw P' =>
      have hP' := (Walk.cons_isPath_iff _ _).1 hP
      refine ⟨w, hvw, ?_, ?_⟩
      · have := dist_le P'
        simp only [Walk.length_cons] at hlen
        omega
      · intro w' hw' hd
        obtain ⟨Q, hQ, hQl⟩ := (hT.1 w' z).exists_path_of_dist
        have hvQ : v ∉ Q.support := by
          intro hmem
          have h1 := dist_le (Q.dropUntil v hmem)
          have h2 := Q.length_dropUntil_le_length hmem
          omega
        have hc : (Walk.cons hw' Q).IsPath := (Walk.cons_isPath_iff _ _).2 ⟨hQ, hvQ⟩
        have := (hT.existsUnique_path v z).unique hc hP
        simp only [Walk.cons.injEq] at this
        exact this.1
  choose! f hf using key
  refine ⟨fun v => if v = z then z else f v, by simp, ?_⟩
  intro v hv
  simp only [hv, ite_false]
  exact hf v hv

noncomputable def par (T : SimpleGraph V) (hT : T.IsTree) (z : V) : V → V := (exists_isPar hT z).choose
omit [Fintype V] in
lemma par_spec (T : SimpleGraph V) (hT : T.IsTree) (z : V) : IsPar T z (par T hT z) := (exists_isPar hT z).choose_spec

omit [Fintype V] [DecidableEq V] in
/-- Adjacency in a tree is determined by its parent function. -/
lemma IsPar.adj_iff {T : SimpleGraph V} (hT : T.IsTree) {z : V} {p : V → V} (hp : IsPar T z p) (a b : V) :
    T.Adj a b ↔ (a ≠ z ∧ p a = b) ∨ (b ≠ z ∧ p b = a) := by
  constructor
  · intro h
    have hne := hT.dist_ne_of_adj z h
    rw [dist_comm (u := z), dist_comm (u := z)] at hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · right
      have hb : b ≠ z := by rintro rfl; simp at hl
      exact ⟨hb, ((hp.2 b hb).2.2 a h.symm hl).symm⟩
    · left
      have ha : a ≠ z := by rintro rfl; simp at hl
      exact ⟨ha, ((hp.2 a ha).2.2 b h hl).symm⟩
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact (hp.2 a h).1
    · exact (hp.2 b h).1.symm

omit [Fintype V] [DecidableEq V] in
lemma IsPar.reach {T : SimpleGraph V} {z : V} {p : V → V} (hp : IsPar T z p) (v : V) : ∃ k, p^[k] v = z := by
  induction hd : T.dist v z using Nat.strong_induction_on generalizing v with
  | _ d ih =>
    by_cases hv : v = z
    · exact ⟨0, hv⟩
    · obtain ⟨k, hk⟩ := ih (T.dist (p v) z) (hd ▸ (hp.2 v hv).2.1) (p v) rfl
      exact ⟨k+1, by rw [Function.iterate_succ_apply]; exact hk⟩

/-- The graph of a parent function. -/
def treeOf (z : V) (p : V → V) : SimpleGraph V := SimpleGraph.fromRel fun a b => a ≠ z ∧ p a = b

omit [Fintype V] [DecidableEq V] in
lemma ne_of_reach {z : V} {p : V → V} (hr : ∀ v, ∃ k, p^[k] v = z) {v : V} (hv : v ≠ z) : p v ≠ v := by
  intro h
  obtain ⟨k, hk⟩ := hr v
  rw [Function.iterate_fixed h] at hk
  exact hv hk

omit [Fintype V] [DecidableEq V] in
lemma treeOf_adj {z : V} {p : V → V} (hr : ∀ v, ∃ k, p^[k] v = z) (a b : V) :
    (treeOf z p).Adj a b ↔ (a ≠ z ∧ p a = b) ∨ (b ≠ z ∧ p b = a) := by
  rw [treeOf, fromRel_adj]
  constructor
  · exact fun h => h.2
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact ⟨fun e => ne_of_reach hr h (h'.trans e.symm), Or.inl ⟨h, h'⟩⟩
    · exact ⟨fun e => ne_of_reach hr h (h'.trans e), Or.inr ⟨h, h'⟩⟩

omit [DecidableEq V] in
lemma treeOf_isTree {z : V} {p : V → V} (hr : ∀ v, ∃ k, p^[k] v = z) : (treeOf z p).IsTree := by
  classical
  have hconn : (treeOf z p).Connected := by
    have hz : ∀ v, (treeOf z p).Reachable v z := by
      intro v
      obtain ⟨k, hk⟩ := hr v
      induction k generalizing v with
      | zero => exact hk ▸ Reachable.refl _
      | succ k ih =>
        by_cases hv : v = z
        · exact hv ▸ Reachable.refl _
        · rw [Function.iterate_succ_apply] at hk
          exact (Adj.reachable ((treeOf_adj hr v (p v)).2 (Or.inl ⟨hv, rfl⟩))).trans (ih (p v) hk)
    have : Nonempty V := ⟨z⟩
    exact ⟨fun a b => (hz a).trans (hz b).symm⟩
  refine isTree_iff_connected_and_card.2 ⟨hconn, ?_⟩
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  have h2 : Nat.card (treeOf z p).edgeSet ≤ Nat.card {v : V // v ≠ z} := by
    refine Nat.card_le_card_of_surjective
      (fun v : {v : V // v ≠ z} => (⟨s(v.1, p v.1), (treeOf_adj hr _ _).2 (Or.inl ⟨v.2, rfl⟩)⟩ : (treeOf z p).edgeSet)) ?_
    rintro ⟨e, he⟩
    induction e with
    | _ a b =>
      rcases (treeOf_adj hr a b).1 he with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · exact ⟨⟨a, h⟩, rfl⟩
      · exact ⟨⟨b, h⟩, Subtype.ext Sym2.eq_swap⟩
  have h3 : Nat.card {v : V // v ≠ z} + 1 = Nat.card V := by
    have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨z⟩
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_unique]
    omega
  omega

omit [Fintype V] [DecidableEq V] in
/-- The tree built from a parent function determines the parent function. -/
lemma treeOf_injective {z : V} {p p' : V → V} (hp : p z = z) (hp' : p' z = z)
    (hr : ∀ v, ∃ k, p^[k] v = z) (hr' : ∀ v, ∃ k, p'^[k] v = z) (h : treeOf z p = treeOf z p') : p = p' := by
  have key : ∀ k v, p^[k] v = z → p v = p' v := by
    intro k
    induction k with
    | zero => intro v hv; have hv : v = z := hv; rw [hv, hp, hp']
    | succ k ih =>
      intro v hk
      by_cases hv : v = z
      · rw [hv, hp, hp']
      · rw [Function.iterate_succ_apply] at hk
        have h1 := ih (p v) hk
        have h2 : (treeOf z p').Adj v (p v) := h ▸ (treeOf_adj hr v (p v)).2 (Or.inl ⟨hv, rfl⟩)
        rcases (treeOf_adj hr' _ _).1 h2 with ⟨_, h3⟩ | ⟨h3, h4⟩
        · exact h3.symm
        · exfalso
          rw [← h1] at h4
          -- p (p v) = v contradicts reaching the root
          obtain ⟨j, hj⟩ := hr v
          have h5 : ∀ j, p^[j] v = v ∨ p^[j] v = p v := by
            intro j
            induction j with
            | zero => exact Or.inl rfl
            | succ j ihj =>
              rw [Function.iterate_succ_apply']
              rcases ihj with e | e
              · right; rw [e]
              · left; rw [e, h4]
          rcases h5 j with e | e
          · exact hv (e.symm.trans hj)
          · exact h3 (e.symm.trans hj)
  funext v
  obtain ⟨k, hk⟩ := hr v
  exact key k v hk

end InvTree
