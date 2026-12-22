import MatrixTree
import TreeFun

/-! # Upper bounds for invariant trees (equivariant parent functions + matrix tree theorem) -/

open Finset SimpleGraph Matrix Equiv.Perm

namespace InvTree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The permutation `φ` preserves `T`. -/
def InvUnder (T : SimpleGraph V) (φ : Equiv.Perm V) : Prop := ∀ a b, T.Adj (φ a) (φ b) ↔ T.Adj a b

omit [Fintype V] [DecidableEq V] in
lemma InvUnder.dist {T : SimpleGraph V} {φ : Equiv.Perm V} (h : InvUnder T φ) (a b : V) :
    T.dist (φ a) (φ b) = T.dist a b :=
  Iso.dist_eq (⟨φ, by intro a b; exact h a b⟩ : T ≃g T) a b

omit [Fintype V] [DecidableEq V] in
lemma IsPar.equivariant {T : SimpleGraph V} {φ : Equiv.Perm V} (h : InvUnder T φ) {z : V} (hz : φ z = z)
    {p : V → V} (hp : IsPar T z p) (v : V) : p (φ v) = φ (p v) := by
  by_cases hv : v = z
  · rw [hv, hz, hp.1, hz]
  · have hv' : φ v ≠ z := fun e => hv (φ.injective (e.trans hz.symm))
    have h1 := hp.2 v hv
    refine ((hp.2 (φ v) hv').2.2 (φ (p v)) ((h _ _).2 h1.1) ?_).symm
    have e1 := h.dist (p v) z
    have e2 := h.dist v z
    rw [hz] at e1 e2
    rw [e1, e2]; exact h1.2.1

/-- Rootedness passes through a semiconjugacy. -/
lemma rooted_of_semiconj {W I : Type*} (π : W → Option I) (hs : Function.Surjective π) (P : W → W)
    (q : I → Option I) (h : ∀ w, π (P w) = step q (π w)) (hr : ∀ w, ∃ k, π (P^[k] w) = none) : Rooted q := by
  intro o
  obtain ⟨w, rfl⟩ := hs o
  obtain ⟨k, hk⟩ := hr w
  refine ⟨k, ?_⟩
  have : ∀ k w, π (P^[k] w) = (step q)^[k] (π w) := by
    intro k
    induction k with
    | zero => intro w; rfl
    | succ k ih => intro w; rw [Function.iterate_succ_apply, ih, h, Function.iterate_succ_apply]
  rw [← this]; exact hk

lemma card_choice {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (π : K → Option I) (A : I → K → Prop) [∀ i k, Decidable (A i k)]
    [DecidablePred fun s : I → K => Rooted (π ∘ s)] :
    ((univ.filter fun s : I → K => Rooted (π ∘ s) ∧ ∀ i, A i (s i)).card : ℚ)
      = (Matrix.of fun i j => ∑ k, (if A i k then (1:ℚ) else 0) *
          ((if i = j then 1 else 0) - (if π k = some j then 1 else 0))).det := by
  rw [matrixTree π (fun i k => if A i k then (1:ℚ) else 0), Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : Rooted (π ∘ s)
  · simp only [h1, true_and, ite_true]
    rw [Finset.prod_ite_zero]
    simp
  · simp [h1]

omit [DecidableEq V] in
lemma fixed_of_sameCycle {φ : Equiv.Perm V} {x y : V} (h : SameCycle φ x y) (hx : φ x = x) : y = x := by
  obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
  rw [← hi]
  exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hx i

abbrev Cyc (φ : Equiv.Perm V) := Quotient (SameCycle.setoid φ)
abbrev FixI (φ : Equiv.Perm V) (z : V) := {a : V // φ a = a ∧ a ≠ z}
abbrev CycI (φ : Equiv.Perm V) := {c : Cyc φ // φ c.out ≠ c.out}

omit [Fintype V] [DecidableEq V] in
lemma same_out (φ : Equiv.Perm V) (v : V) : SameCycle φ (Quotient.mk (SameCycle.setoid φ) v).out v :=
  Quotient.mk_out (s := SameCycle.setoid φ) v

omit [DecidableEq V] in
lemma out_moved {φ : Equiv.Perm V} {v : V} (h : φ v ≠ v) :
    φ (Quotient.mk (SameCycle.setoid φ) v).out ≠ (Quotient.mk (SameCycle.setoid φ) v).out := by
  intro e
  have := fixed_of_sameCycle (same_out φ v) e
  rw [← this] at e; exact h e

omit [DecidableEq V] in
lemma moved_of_same {φ : Equiv.Perm V} {x y : V} (h : SameCycle φ x y) (hx : φ x ≠ x) : φ y ≠ y := by
  intro e; have := fixed_of_sameCycle h.symm e; rw [this] at hx; exact hx e

omit [Fintype V] [DecidableEq V] in
lemma mk_eq_iff (φ : Equiv.Perm V) (x y : V) :
    (Quotient.mk (SameCycle.setoid φ) x) = Quotient.mk (SameCycle.setoid φ) y ↔ SameCycle φ x y := Quotient.eq (r := SameCycle.setoid φ)

noncomputable instance (φ : Equiv.Perm V) : Fintype (Cyc φ) := by classical exact Quotient.fintype _
noncomputable instance (φ : Equiv.Perm V) : DecidableEq (Cyc φ) := Classical.decEq _

/-- The projection used when `φ` has a fixed point `z`. -/
noncomputable def projA (φ : Equiv.Perm V) (z : V) : V → Option (FixI φ z ⊕ CycI φ) := fun v =>
  if hz : v = z then none
  else if h : φ v = v then some (Sum.inl ⟨v, h, hz⟩)
  else some (Sum.inr ⟨Quotient.mk (SameCycle.setoid φ) v, out_moved h⟩)

lemma projA_inl {φ : Equiv.Perm V} {z v : V} {a : FixI φ z} : projA φ z v = some (Sum.inl a) ↔ v = a.1 := by
  unfold projA
  split_ifs with h1 h2
  · simp only [false_iff, reduceCtorEq]; rintro rfl; exact a.2.2 h1
  · simp [Subtype.ext_iff]
  · simp only [Option.some.injEq, reduceCtorEq, false_iff]; rintro rfl; exact h2 a.2.1

lemma projA_inr {φ : Equiv.Perm V} {z v : V} (hz : φ z = z) {c : CycI φ} :
    projA φ z v = some (Sum.inr c) ↔ φ v ≠ v ∧ Quotient.mk (SameCycle.setoid φ) v = c.1 := by
  unfold projA
  split_ifs with h1 h2
  · subst h1; simp [hz]
  · simp [h2]
  · simp [Subtype.ext_iff, h2]

lemma projA_none {φ : Equiv.Perm V} {z v : V} : projA φ z v = none ↔ v = z := by
  unfold projA; split_ifs with h1 h2 <;> simp [h1]

lemma projA_congr {φ : Equiv.Perm V} {z : V} (hz : φ z = z) {x y : V} (h : SameCycle φ x y) :
    projA φ z x = projA φ z y := by
  by_cases hx : φ x = x
  · rw [fixed_of_sameCycle h hx]
  · have hy := moved_of_same h hx
    have h1 : projA φ z y = some (Sum.inr ⟨Quotient.mk (SameCycle.setoid φ) y, out_moved hy⟩) :=
      (projA_inr hz).2 ⟨hy, rfl⟩
    rw [h1]
    exact (projA_inr hz).2 ⟨hx, (mk_eq_iff φ x y).2 h⟩

/-- A representative of each cycle. -/
noncomputable def repA (φ : Equiv.Perm V) (z : V) : FixI φ z ⊕ CycI φ → V
  | Sum.inl a => a.1
  | Sum.inr c => c.1.out

lemma projA_repA {φ : Equiv.Perm V} {z : V} (hz : φ z = z) (i) : projA φ z (repA φ z i) = some i := by
  cases i with
  | inl a => exact projA_inl.2 rfl
  | inr c => exact (projA_inr hz).2 ⟨c.2, Quotient.out_eq (s := SameCycle.setoid φ) c.1⟩

/-- Admissible choices: the parent of a fixed point is again a fixed point. -/
def okA (φ : Equiv.Perm V) (z : V) : FixI φ z ⊕ CycI φ → V → Prop
  | Sum.inl _, v => φ v = v
  | Sum.inr _, _ => True

noncomputable instance (φ : Equiv.Perm V) (z : V) (i v) : Decidable (okA φ z i v) := Classical.dec _

lemma okA_inl (φ : Equiv.Perm V) (z : V) (a : FixI φ z) (v : V) :
    (if okA φ z (Sum.inl a) v then (1:ℚ) else 0) = if φ v = v then 1 else 0 :=
  if_congr Iff.rfl rfl rfl

lemma okA_inr (φ : Equiv.Perm V) (z : V) (c : CycI φ) (v : V) :
    (if okA φ z (Sum.inr c) v then (1:ℚ) else 0) = 1 := ite_eq_left trivial

omit [Fintype V] [DecidableEq V] in
lemma commute_pow {φ : Equiv.Perm V} {p : V → V} (h : ∀ v, p (φ v) = φ (p v)) (k : ℕ) (v : V) :
    p ((φ ^ k) v) = (φ ^ k) (p v) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ih, Equiv.Perm.mul_apply]

lemma card_moved_fibers (φ : Equiv.Perm V) (z : V) (hz : φ z = z) :
    ∑ c : CycI φ, (univ.filter fun v => projA φ z v = some (Sum.inr c)).card
      = (univ.filter fun v => φ v ≠ v).card := by
  classical
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : φ v = v
  · simp [projA_inr hz, hv]
  · rw [Finset.sum_eq_single (⟨Quotient.mk (SameCycle.setoid φ) v, out_moved hv⟩ : CycI φ)]
    · simp [projA_inr hz, hv]
    · intro c _ hc
      rw [ite_eq_right]
      rintro h
      exact hc (Subtype.ext ((projA_inr hz).1 h).2.symm)
    · simp

/-- A nontrivial cycle has at least two points. -/
lemma two_mul_card_CycI (φ : Equiv.Perm V) : 2 * Fintype.card (CycI φ) ≤ (univ.filter fun v => φ v ≠ v).card := by
  classical
  have h1 : ∑ c : CycI φ, (univ.filter fun v => φ v ≠ v ∧ Quotient.mk (SameCycle.setoid φ) v = c.1).card
      = (univ.filter fun v => φ v ≠ v).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : φ v = v
    · simp [hv]
    · rw [Finset.sum_eq_single (⟨Quotient.mk (SameCycle.setoid φ) v, out_moved hv⟩ : CycI φ)]
      · simp [hv]
      · intro c _ hc
        rw [ite_eq_right]
        rintro h
        exact hc (Subtype.ext h.2.symm)
      · simp
  rw [← h1, mul_comm, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun c _ => ?_
  have hsub : ({c.1.out, φ c.1.out} : Finset V) ⊆ univ.filter fun v => φ v ≠ v ∧ Quotient.mk (SameCycle.setoid φ) v = c.1 := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have ho := Quotient.out_eq (s := SameCycle.setoid φ) c.1
    rcases hv with rfl | rfl
    · exact ⟨c.2, ho⟩
    · refine ⟨fun e => c.2 (φ.injective e), ?_⟩
      rw [← ho] ; nth_rewrite 2 [← ho]
      refine (mk_eq_iff φ _ _).2 ?_
      rw [ho]
      exact (SameCycle.refl φ _).apply_left
  calc 2 = ({c.1.out, φ c.1.out} : Finset V).card := (Finset.card_pair (Ne.symm c.2)).symm
    _ ≤ _ := Finset.card_le_card hsub

lemma detA (φ : Equiv.Perm V) (z : V) (hz : φ z = z) :
    (Matrix.of fun i j => ∑ k, (if okA φ z i k then (1:ℚ) else 0) *
          ((if i = j then 1 else 0) - (if projA φ z k = some j then 1 else 0))).det * Fintype.card V
      = ((Fintype.card (FixI φ z) + 1 : ℕ) : ℚ) ^ (Fintype.card (FixI φ z)) * (Fintype.card V : ℚ) ^ (Fintype.card (CycI φ)) := by
  classical
  have hfix : (univ.filter fun v => φ v = v).card = Fintype.card (FixI φ z) + 1 := by
    have h1 : (univ.filter fun v => φ v = v) = insert z (univ.filter fun v => φ v = v ∧ v ≠ z) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases h : v = z
      · simp [h, hz]
      · simp [h]
    rw [h1, Finset.card_insert_of_notMem (by simp), Fintype.card_subtype]
  have htot : (univ.filter fun v => φ v = v).card + (univ.filter fun v => φ v ≠ v).card = Fintype.card V := by
    rw [← Finset.card_univ]; exact Finset.card_filter_add_card_filter_not _
  set g := Fintype.card (FixI φ z) with hg
  set n := Fintype.card V with hn
  have hn0 : (n : ℚ) ≠ 0 := by
    have : 0 < n := Fintype.card_pos_iff.2 ⟨z⟩
    exact_mod_cast this.ne'
  let M := (Matrix.of fun i j => ∑ k, (if okA φ z i k then (1:ℚ) else 0) *
          ((if i = j then 1 else 0) - (if projA φ z k = some j then 1 else 0)))
  have hM : M = Matrix.fromBlocks
      (Matrix.of fun a b : FixI φ z => (if a = b then ((g + 1 : ℕ) : ℚ) else 0) - (fun _ => (1:ℚ)) b)
      0
      (Matrix.of fun (c : CycI φ) (b : FixI φ z) => M (Sum.inr c) (Sum.inl b))
      (Matrix.of fun c d : CycI φ => (if c = d then (n : ℚ) else 0)
        - (fun d => ((univ.filter fun v => projA φ z v = some (Sum.inr d)).card : ℚ)) d) := by
    ext i j
    rcases i with a | c <;> rcases j with b | d
    · simp only [M, Matrix.of_apply, Matrix.fromBlocks_apply₁₁, okA_inl, projA_inl, Sum.inl.injEq, mul_sub,
        Finset.sum_sub_distrib]
      congr 1
      · rw [← Finset.sum_mul, Finset.sum_boole, hfix]; split_ifs <;> simp
      · rw [Finset.sum_eq_single b.1]
        · simp [b.2.1]
        · intro v _ hv; simp [hv]
        · simp
    · simp only [M, Matrix.of_apply, Matrix.fromBlocks_apply₁₂, okA_inl, projA_inr hz, reduceCtorEq, ite_false,
        Matrix.zero_apply]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases h : φ v = v <;> simp [h]
    · simp [Matrix.fromBlocks_apply₂₁]
    · simp only [M, Matrix.of_apply, Matrix.fromBlocks_apply₂₂, okA_inr, Sum.inr.injEq, one_mul,
        Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_const, Finset.card_univ]; split_ifs <;> simp [hn]
      · rw [Finset.sum_boole]
  change M.det * n = _
  rw [hM, Matrix.det_fromBlocks_zero₁₂, det_scalar_sub _ (by positivity), det_scalar_sub _ hn0]
  have h1 : ∑ d : CycI φ, ((univ.filter fun v => projA φ z v = some (Sum.inr d)).card : ℚ) = n - (g + 1 : ℕ) := by
    rw [← Nat.cast_sum, card_moved_fibers φ z hz, ← hfix, ← htot]; push_cast; ring
  rw [h1]
  simp only [Finset.sum_const, Finset.card_univ, ← hg, nsmul_eq_mul, mul_one]
  have hg1 : ((g + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

/-- Upper bound A: `φ` has a fixed point `z`. -/
theorem upperA (φ : Equiv.Perm V) (z : V) (hz : φ z = z) :
    ({T : SimpleGraph V | T.IsTree ∧ InvUnder T φ}).ncard * Fintype.card V
      ≤ (Fintype.card (FixI φ z) + 1) ^ (Fintype.card (FixI φ z)) * (Fintype.card V) ^ (Fintype.card (CycI φ)) := by
  classical
  let S : Finset (FixI φ z ⊕ CycI φ → V) :=
    univ.filter fun s => Rooted (projA φ z ∘ s) ∧ ∀ i, okA φ z i (s i)
  let F : SimpleGraph V → (FixI φ z ⊕ CycI φ → V) := fun T =>
    if h : T.IsTree then fun i => par T h z (repA φ z i) else fun _ => z
  have hle : ({T : SimpleGraph V | T.IsTree ∧ InvUnder T φ}).ncard ≤ S.card := by
    rw [← Set.ncard_coe_finset S]
    refine Set.ncard_le_ncard_of_injOn F ?_ ?_ (Set.toFinite _)
    · rintro T ⟨hT, hi⟩
      have hp := par_spec T hT z
      have heq := fun v => hp.equivariant hi hz v
      simp only [S, F, hT, dite_true, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      refine ⟨rooted_of_semiconj (projA φ z) ?_ (par T hT z) _ ?_ ?_, ?_⟩
      · intro o
        cases o with
        | none => exact ⟨z, projA_none.2 rfl⟩
        | some i => exact ⟨_, projA_repA hz i⟩
      · intro v
        cases hv : projA φ z v with
        | none => rw [projA_none.1 hv, hp.1]; exact projA_none.2 rfl
        | some i =>
          change _ = projA φ z (par T hT z (repA φ z i))
          have hs : SameCycle φ (repA φ z i) v := by
            cases i with
            | inl a => rw [projA_inl.1 hv]; exact SameCycle.refl _ _
            | inr c =>
              obtain ⟨_, h2⟩ := (projA_inr hz).1 hv
              have := same_out φ v; rw [h2] at this; exact this
          obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
          rw [← hk, commute_pow heq]
          exact (projA_congr hz (SameCycle.refl φ _).pow_right).symm
      · intro v
        obtain ⟨k, hk⟩ := hp.reach v
        exact ⟨k, projA_none.2 hk⟩
      · intro i
        cases i with
        | inl a => change φ _ = _; rw [← heq]; congr 1; exact a.2.1
        | inr c => trivial
    · rintro T ⟨hT, hi⟩ T' ⟨hT', hi'⟩ he
      have hp := par_spec T hT z
      have hp' := par_spec T' hT' z
      have heq := fun v => hp.equivariant hi hz v
      have heq' := fun v => hp'.equivariant hi' hz v
      simp only [F, hT, hT', dite_true] at he
      have hpp : par T hT z = par T' hT' z := by
        funext v
        by_cases hv : φ v = v
        · by_cases hvz : v = z
          · rw [hvz, hp.1, hp'.1]
          · exact congrFun he (Sum.inl ⟨v, hv, hvz⟩)
        · have h1 := congrFun he (Sum.inr ⟨Quotient.mk (SameCycle.setoid φ) v, out_moved hv⟩)
          obtain ⟨k, hk⟩ := (same_out φ v).exists_nat_pow_eq
          rw [← hk, commute_pow heq, commute_pow heq']
          exact congrArg _ h1
      ext a b
      rw [hp.adj_iff hT, hp'.adj_iff hT', hpp]
  have h2 := card_choice (projA φ z) (okA φ z)
  have h3 := detA φ z hz
  rw [← h2] at h3
  have h4 : S.card * Fintype.card V = (Fintype.card (FixI φ z) + 1) ^ (Fintype.card (FixI φ z)) * (Fintype.card V) ^ (Fintype.card (CycI φ)) := by
    exact_mod_cast h3
  rw [← h4]
  exact Nat.mul_le_mul_right _ hle

end InvTree
