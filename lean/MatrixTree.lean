import Mathlib

/-! # A matrix tree theorem for parent functions
`I` is the finite set of non-root vertices, `none` is the root, and `q : I → Option I` is the parent map. -/

open Finset Matrix

namespace InvTree

/-- One step of the parent map on `Option I`. -/
def step {I : Type*} (q : I → Option I) : Option I → Option I := fun o => o.bind q

/-- Following the parent map from any point reaches the root. -/
def Rooted {I : Type*} (q : I → Option I) : Prop := ∀ o, ∃ k, (step q)^[k] o = none

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

/-- `1 - P_q` -/
def funMat (q : I → Option I) : Matrix I I ℚ :=
  fun i j => (if i = j then 1 else 0) - (if q i = some j then 1 else 0)

omit [Fintype I] [DecidableEq I] in
lemma step_none (q : I → Option I) (k : ℕ) : (step q)^[k] none = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih

lemma det_funMat_of_not_rooted (q : I → Option I) (h : ¬ Rooted q) : (funMat q).det = 0 := by
  classical
  let B : Option I → Prop := fun o => ∀ k, (step q)^[k] o ≠ none
  have hB : ∀ i, B (some i) ↔ B (q i) := by
    intro i
    constructor
    · intro hi k hk
      exact hi (k+1) (by rw [Function.iterate_succ_apply]; exact hk)
    · intro hi k hk
      cases k with
      | zero => simp at hk
      | succ k => rw [Function.iterate_succ_apply] at hk; exact hi k hk
  have hn : ¬ B none := fun hh => hh 0 rfl
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun i => if B (some i) then 1 else 0, ?_, ?_⟩
  · simp only [Rooted, not_forall, not_exists] at h
    obtain ⟨o, ho⟩ := h
    cases o with
    | none => exact absurd rfl (ho 0)
    | some i =>
      intro h0
      have := congrFun h0 i
      have hb : B (some i) := ho
      simp [hb] at this
  · funext i
    simp only [Matrix.mulVec, dotProduct, funMat, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
    have h1 : ∑ j, (if i = j then (1:ℚ) else 0) * (if B (some j) then 1 else 0)
        = if B (some i) then 1 else 0 := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have h2 : ∑ j, (if q i = some j then (1:ℚ) else 0) * (if B (some j) then 1 else 0)
        = if B (q i) then 1 else 0 := by
      cases hq : q i with
      | none => simp [hn]
      | some j => simp only [Option.some.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
    rw [h1, h2]
    simp [hB i]

lemma det_funMat_of_rooted (q : I → Option I) (h : Rooted q) : (funMat q).det = 1 := by
  classical
  let P : Matrix I I ℚ := fun i j => if q i = some j then 1 else 0
  have hP : ∀ k i j, (P ^ k) i j = if (step q)^[k] (some i) = some j then 1 else 0 := by
    intro k
    induction k with
    | zero => intro i j; simp [Matrix.one_apply]
    | succ k ih =>
      intro i j
      rw [pow_succ', Matrix.mul_apply, Function.iterate_succ_apply]
      simp only [ih]
      change ∑ x, (if q i = some x then (1:ℚ) else 0) * _ = if (step q)^[k] (q i) = some j then 1 else 0
      cases hq : q i with
      | none => simp [step_none]
      | some x => simp only [Option.some.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
  have hnil : IsNilpotent P := by
    choose k hk using fun i => h (some i)
    refine ⟨∑ i, k i, ?_⟩
    ext i j
    rw [hP]
    have : (step q)^[∑ i, k i] (some i) = none := by
      have hle : k i ≤ ∑ i, k i := Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ i)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hle
      rw [hd, Function.iterate_add_apply, hk, step_none]
    simp [this]
  have hc : P.charpoly = Polynomial.X ^ Fintype.card I := by
    have := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil
    exact sub_eq_zero.mp this.eq_zero
  have : funMat q = 1 - P := by
    ext i j; rw [Matrix.sub_apply, Matrix.one_apply]; rfl
  rw [this]
  have h2 := Matrix.eval_charpoly P 1
  rw [hc] at h2
  simpa using h2.symm

/-- Matrix tree theorem for parent functions, with a set of choices `K`; `π k` is the parent selected by choice `k`. -/
theorem matrixTree [DecidableEq K] (π : K → Option I) (w : I → K → ℚ) [DecidablePred fun s : I → K => Rooted (π ∘ s)] :
    (Matrix.of fun i j => ∑ k, w i k * ((if i = j then 1 else 0) - (if π k = some j then 1 else 0))).det
      = ∑ s : I → K, if Rooted (π ∘ s) then ∏ i, w i (s i) else 0 := by
  classical
  have h1 : (Matrix.of fun i j => ∑ k, w i k * ((if i = j then (1:ℚ) else 0) - (if π k = some j then 1 else 0)))
      = fun i => ∑ k, w i k • (fun j => (if i = j then (1:ℚ) else 0) - (if π k = some j then 1 else 0)) := by
    funext i j
    simp [Finset.sum_apply]
  rw [h1]
  have h2 := (Matrix.detRowAlternating (n := I) (R := ℚ)).toMultilinearMap.map_sum
    (fun i k => w i k • (fun j => (if i = j then (1:ℚ) else 0) - (if π k = some j then 1 else 0)))
  change Matrix.det _ = ∑ s : I → K, Matrix.det (fun i => w i (s i) • (fun j => (if i = j then (1:ℚ) else 0) - (if π (s i) = some j then 1 else 0))) at h2
  rw [h2]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h3 := (Matrix.detRowAlternating (n := I) (R := ℚ)).toMultilinearMap.map_smul_univ
    (fun i => w i (s i)) (funMat (π ∘ s))
  change Matrix.det (fun i => w i (s i) • funMat (π ∘ s) i) = (∏ i, w i (s i)) • (funMat (π ∘ s)).det at h3
  change Matrix.det (fun i => w i (s i) • funMat (π ∘ s) i) = _
  rw [h3]
  split_ifs with hr
  · rw [det_funMat_of_rooted _ hr]; simp
  · rw [det_funMat_of_not_rooted _ hr]; simp

/-- Determinant of a rank one perturbation. -/
lemma det_scalar_sub (c : ℚ) (hc : c ≠ 0) (y : I → ℚ) :
    (Matrix.of fun i j : I => (if i = j then c else 0) - y j).det
      = c ^ (Fintype.card I) * (1 - (∑ j, y j) / c) := by
  have h : (Matrix.of fun i j : I => (if i = j then c else 0) - y j)
      = c • (1 + Matrix.replicateCol Unit (fun _ : I => (1:ℚ)) * Matrix.replicateRow Unit (fun j => - y j / c)) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, smul_eq_mul, Finset.univ_unique, Finset.sum_singleton, one_mul]
    split_ifs <;> field_simp <;> ring
  rw [h, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  simp only [dotProduct, mul_one, Finset.sum_div]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

end InvTree
