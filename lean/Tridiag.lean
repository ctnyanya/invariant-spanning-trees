import MatrixTree
import Numerics

/-! # Tridiagonal determinants, used to count the spanning trees of `H` -/

open Finset Matrix

namespace InvTree

/-- The principal minor of order `k` starting at `(s,s)` of a matrix on `ℕ×ℕ`. -/
def D (t : ℕ → ℕ → ℚ) (s k : ℕ) : ℚ := (Matrix.of fun i j : Fin k => t (s + i) (s + j)).det

lemma D_rec (t : ℕ → ℕ → ℚ) (h1 : ∀ i, t i (i+1) = 1) (h2 : ∀ i, t (i+1) i = 1)
    (h3 : ∀ i j, i + 1 < j → t i j = 0) (h4 : ∀ i j, i + 1 < j → t j i = 0) (s k : ℕ) :
    D t s (k+2) = t s s * D t (s+1) (k+1) - D t (s+2) k := by
  unfold D
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hz : ∑ i : Fin k, (-1:ℚ) ^ ((i.succ.succ : Fin (k+2)) : ℕ) * (Matrix.of fun i j : Fin (k+2) => t (s + i) (s + j)) i.succ.succ 0 *
      ((Matrix.of fun i j : Fin (k+2) => t (s + i) (s + j)).submatrix i.succ.succ.succAbove Fin.succ).det = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have : (Matrix.of fun i j : Fin (k+2) => t (s + i) (s + j)) i.succ.succ 0 = 0 := by
      simp only [Matrix.of_apply]; apply h4; simp
    rw [this]; ring
  rw [hz]
  have ha : (Matrix.of fun i j : Fin (k+2) => t (s + i) (s + j)).submatrix (Fin.succAbove 0) Fin.succ
      = Matrix.of fun i j : Fin (k+1) => t (s + 1 + i) (s + 1 + j) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_zero, Fin.val_succ]
    congr 1 <;> ring
  have hb : ((Matrix.of fun i j : Fin (k+2) => t (s + i) (s + j)).submatrix (Fin.succAbove (Fin.succ 0)) Fin.succ).det
      = (Matrix.of fun i j : Fin k => t (s + 2 + i) (s + 2 + j)).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hz2 : ∑ j : Fin k, (-1:ℚ) ^ ((j.succ : Fin (k+1)) : ℕ) *
        ((Matrix.of fun i j : Fin (k+2) => t (s + i) (s + j)).submatrix (Fin.succAbove (Fin.succ 0)) Fin.succ) 0 j.succ *
        (((Matrix.of fun i j : Fin (k+2) => t (s + i) (s + j)).submatrix (Fin.succAbove (Fin.succ 0)) Fin.succ).submatrix
          Fin.succ j.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have : ((Matrix.of fun i j : Fin (k+2) => t (s + i) (s + j)).submatrix (Fin.succAbove (Fin.succ 0)) Fin.succ) 0 j.succ = 0 := by
        simp only [Matrix.submatrix_apply, Matrix.of_apply]
        apply h3
        simp [Fin.succAbove]
      rw [this]; ring
    rw [hz2]
    have e1 : ((Matrix.of fun i j : Fin (k+2) => t (s + i) (s + j)).submatrix (Fin.succAbove (Fin.succ 0)) Fin.succ) 0 0 = 1 := by
      simp only [Matrix.submatrix_apply, Matrix.of_apply]
      have := h1 s
      simpa [Fin.succAbove] using this
    have e2 : ((Matrix.of fun i j : Fin (k+2) => t (s + i) (s + j)).submatrix (Fin.succAbove (Fin.succ 0)) Fin.succ).submatrix
          Fin.succ (Fin.succAbove 0) = Matrix.of fun i j : Fin k => t (s + 2 + i) (s + 2 + j) := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_zero, Fin.val_succ]
      have : ((Fin.succAbove (Fin.succ 0 : Fin (k+2)) i.succ : Fin (k+2)) : ℕ) = i + 2 := by
        rw [Fin.succAbove_of_le_castSucc]
        · simp
        · simp [Fin.le_def]
      rw [this]
      congr 1 <;> ring
    rw [e1, e2]; simp
  rw [ha, hb]
  have e3 : (Matrix.of fun i j : Fin (k+2) => t (s + i) (s + j)) 0 0 = t s s := by simp
  have e4 : (Matrix.of fun i j : Fin (k+2) => t (s + i) (s + j)) (Fin.succ 0) 0 = 1 := by
    simpa using h2 s
  rw [e3, e4]
  simp
  ring

/-- The entries of `(m+1)I - L(P_m)`. -/
def tri (m : ℕ) (i j : ℕ) : ℚ :=
  if i = j then (if i = 0 ∨ i + 1 = m then (m:ℚ) else (m:ℚ) - 1) else if i + 1 = j ∨ j + 1 = i then 1 else 0

lemma tri_rec (m s k : ℕ) : D (tri m) s (k+2) = tri m s s * D (tri m) (s+1) (k+1) - D (tri m) (s+2) k := by
  apply D_rec
  · intro i; simp [tri]
  · intro i; simp [tri]
  · intro i j h; have h1 : i ≠ j := by omega
    have h2 : ¬ (i + 1 = j ∨ j + 1 = i) := by omega
    simp [tri, h1, h2]
  · intro i j h; have h1 : j ≠ i := by omega
    have h2 : ¬ (j + 1 = i ∨ i + 1 = j) := by omega
    simp [tri, h1, h2]

lemma D_zero (t s) : D t s 0 = 1 := by simp [D]
lemma D_one (t s) : D t s 1 = t s s := by simp [D]

/-- The trailing principal minors. -/
lemma tri_tail (m : ℕ) : ∀ k, k + 1 < m → D (tri m) (m - (k+1)) (k+1) = cheb ((m:ℚ)-1) (k+1) + cheb ((m:ℚ)-1) k
  | 0, h => by
    rw [D_one]
    have : m - (0+1) + 1 = m := by omega
    simp [tri, this, cheb]
  | 1, h => by
    have h1 : m - (1+1) + 1 = m - 1 := by omega
    have h2 : m - 1 + 1 = m := by omega
    rw [show (1+1) = 0+2 from rfl, tri_rec, D_zero, D_one]
    have h3 : ¬ (m - (0+2) = 0 ∨ m - (0+2) + 1 = m) := by omega
    have h4 : m - (0+2) + 1 + 1 = m := by omega
    simp only [tri, h3, h4, cheb, ite_true, ite_false, or_true]
    ring
  | k+2, h => by
    have ih1 := tri_tail m (k+1) (by omega)
    have ih0 := tri_tail m k (by omega)
    have e1 : m - (k+2+1) + 1 = m - (k+1+1) := by omega
    have e2 : m - (k+2+1) + 2 = m - (k+1) := by omega
    rw [show k+2+1 = (k+1)+2 from rfl, tri_rec]
    rw [show k+1+2 = k+2+1 from rfl, e1, e2, ih1, ih0]
    have h3 : ¬ (m - (k+2+1) = 0 ∨ m - (k+2+1) + 1 = m) := by omega
    simp only [tri, h3, cheb, ite_true, ite_false]
    ring

lemma tri_det (k : ℕ) : D (tri (k+3)) 0 (k+3) = ((k:ℚ)+4) * cheb ((k:ℚ)+2) (k+2) := by
  rw [show k+3 = (k+1)+2 from rfl, tri_rec]
  have h1 := tri_tail (k+3) (k+1) (by omega)
  have h0 := tri_tail (k+3) k (by omega)
  have e1 : k+3 - (k+1+1) = 0+1 := by omega
  have e0 : k+3 - (k+1) = 0+2 := by omega
  rw [e1] at h1; rw [e0] at h0
  rw [show k+1+2 = k+3 from rfl, h1, h0]
  have hc : (((k+3 : ℕ)):ℚ) - 1 = (k:ℚ)+2 := by push_cast; ring
  rw [hc]
  simp only [tri, true_or, ite_true]
  cases k with
  | zero => simp [cheb]; norm_num
  | succ k => simp only [cheb]; push_cast; ring

end InvTree
