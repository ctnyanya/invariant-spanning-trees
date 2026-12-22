import Mathlib

/-! # Numerical inequalities -/

namespace InvTree

/-- `a_k`: `a₀=1, a₁=x, a_{k+2}=x a_{k+1}-a_k` (that is, `U_k(x/2)`). -/
def cheb (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => x
  | k+2 => x * cheb x (k+1) - cheb x k

lemma cheb_pos_ratio (x : ℚ) (hx : 3 ≤ x) (k : ℕ) : 0 < cheb x k ∧ (x - 1) * cheb x k ≤ cheb x (k+1) := by
  induction k with
  | zero => simp only [cheb]; constructor <;> linarith
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : 0 < cheb x (k+1) := lt_of_lt_of_le (mul_pos (by linarith) h1) h2
    refine ⟨h3, ?_⟩
    simp only [cheb]
    nlinarith

lemma cheb_ratio (x : ℚ) (hx : 3 ≤ x) (k : ℕ) : (x - 1/(x-1)) * cheb x (k+1) ≤ cheb x (k+2) := by
  obtain ⟨h1, h2⟩ := cheb_pos_ratio x hx k
  have hx1 : 0 < x - 1 := by linarith
  simp only [cheb]
  have : cheb x k ≤ 1/(x-1) * cheb x (k+1) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hx1]; linarith
  linarith

lemma cheb_lower (x : ℚ) (hx : 3 ≤ x) (k : ℕ) : x * (x - 1/(x-1)) ^ k ≤ cheb x (k+1) := by
  have hx1 : 0 < x - 1 := by linarith
  have hr : 0 ≤ x - 1/(x-1) := by
    have : 1/(x-1) ≤ 1 := by rw [div_le_one hx1]; linarith
    linarith
  induction k with
  | zero => simp [cheb]
  | succ k ih =>
    calc x * (x - 1/(x-1)) ^ (k+1) = (x - 1/(x-1)) * (x * (x - 1/(x-1)) ^ k) := by ring
      _ ≤ (x - 1/(x-1)) * cheb x (k+1) := mul_le_mul_of_nonneg_left ih hr
      _ ≤ _ := cheb_ratio x hx k

/-- `(1-y)^(k+2) ≥ 1-(k+2)y+(k+1)y²` -/
lemma bernoulli2 (y : ℚ) (_h0 : 0 ≤ y) (h1 : y ≤ 1) (k : ℕ) :
    1 - (k+2) * y + (k+1) * y^2 ≤ (1-y)^(k+2) := by
  have hb := one_add_mul_le_pow (a := -y) (by linarith) k
  have h2 : (1-y)^(k+2) = (1-y)^2 * (1 + -y)^k := by ring
  rw [h2]
  have h3 : (1-y)^2 * (1 + k * -y) ≤ (1-y)^2 * (1 + -y)^k := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  refine le_trans ?_ h3
  have hk : (0:ℚ) ≤ k := Nat.cast_nonneg k
  have : (1-y)^2 * (1 + k * -y) - (1 - (k+2) * y + (k+1) * y^2) = k * y^2 * (1 - y) := by ring
  have h4 : 0 ≤ k * y^2 * (1 - y) := by have := sub_nonneg.2 h1; positivity
  linarith

/-- Lemma 6: `a_x > (x+1)^(x-1)`, with `x = k+3`. -/
theorem cheb_gt (k : ℕ) : ((k:ℚ)+4)^(k+2) < cheb ((k:ℚ)+3) (k+3) := by
  set x : ℚ := (k:ℚ)+3 with hx
  have hk : (0:ℚ) ≤ k := Nat.cast_nonneg k
  have hx3 : 3 ≤ x := by linarith
  refine lt_of_lt_of_le ?_ (cheb_lower x hx3 (k+2))
  have hx1 : 0 < x - 1 := by linarith
  have hxp : 0 < x + 1 := by linarith
  have hx2 : 0 < x^2 - 1 := by nlinarith
  set y := x / (x^2-1) with hy
  have hfac : x - 1/(x-1) = (x+1) * (1-y) := by
    rw [hy]; have : x^2-1 = (x-1)*(x+1) := by ring
    rw [this]; field_simp; ring
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by rw [hy, div_le_one hx2]; nlinarith
  have hb := bernoulli2 y hy0 hy1 k
  have e1 : ((k:ℚ)+4) = x+1 := by rw [hx]; ring
  rw [hfac, mul_pow, e1]
  have hpos : 0 < (x+1)^(k+2) := by positivity
  have hk2 : ((k:ℚ)+2) = x - 1 := by rw [hx]; ring
  have hk1 : ((k:ℚ)+1) = x - 2 := by rw [hx]; ring
  rw [hk2, hk1] at hb
  have hmain : 1 < x * (1-y)^(k+2) := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hb (by linarith))
    have : x * (1 - (x-1)*y + (x-2)*y^2) - 1 = (x^3*(x-2) - (x-1)^2*(x+1)) / (x^2-1)^2 := by
      rw [hy]; have h0 : x^2-1 ≠ 0 := hx2.ne'
      field_simp; ring
    have h2 : 0 < (x^3*(x-2) - (x-1)^2*(x+1)) / (x^2-1)^2 := by
      apply div_pos _ (by positivity)
      nlinarith [mul_nonneg (by positivity : (0:ℚ) ≤ x^3) (by linarith : (0:ℚ) ≤ x-3), mul_self_nonneg x]
    linarith
  calc (x+1)^(k+2) = 1 * (x+1)^(k+2) := (one_mul _).symm
    _ < (x * (1-y)^(k+2)) * (x+1)^(k+2) := mul_lt_mul_of_pos_right hmain hpos
    _ = _ := by ring

lemma pow_aux {N n r e : ℕ} (hN : 1 ≤ N) (h : n^2 ≤ N^3) (hr : 3*r ≤ 2*e) : n^r ≤ N^e := by
  have h1 : (n^r)^2 ≤ (N^e)^2 := by
    calc (n^r)^2 = (n^2)^r := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (N^3)^r := Nat.pow_le_pow_left h r
      _ = N^(3*r) := by rw [← pow_mul]
      _ ≤ N^(2*e) := Nat.pow_le_pow_right hN hr
      _ = (N^e)^2 := by rw [← pow_mul, mul_comm]
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h1

lemma four_case (t : ℕ) (ht : 3 ≤ t) : t^(t-1) * (t+4) ≤ (t+1)^t := by
  rcases ht.eq_or_lt with rfl | ht
  · norm_num
  · obtain ⟨s, rfl⟩ : ∃ s, t = s+1 := ⟨t-1, by omega⟩
    have hs : 3 ≤ s := by omega
    simp only [Nat.add_sub_cancel]
    have h00 : (0:ℚ) ≤ 1/((s:ℚ)+1) := by positivity
    have hb := one_add_mul_le_pow (a := (1:ℚ)/(s+1)) (by linarith) s
    have hs1 : (0:ℚ) < (s:ℚ)+1 := by positivity
    have h1 : ((s:ℚ)+1)^s * (1 + s * (1/((s:ℚ)+1))) ≤ ((s:ℚ)+2)^s := by
      calc _ ≤ ((s:ℚ)+1)^s * (1 + 1/((s:ℚ)+1))^s := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = ((s:ℚ)+2)^s := by rw [← mul_pow]; congr 1; field_simp; ring
    have hs3 : (3:ℚ) ≤ s := by exact_mod_cast hs
    have h2 : ((s:ℚ)+1)^s * ((s:ℚ)+5) ≤ ((s:ℚ)+2)^(s+1) := by
      calc ((s:ℚ)+1)^s * ((s:ℚ)+5) ≤ ((s:ℚ)+1)^s * ((1 + s * (1/((s:ℚ)+1))) * ((s:ℚ)+2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have : (1 + s * (1/((s:ℚ)+1))) * ((s:ℚ)+2) = (2*s+1)*(s+2)/(s+1) := by field_simp; ring
            rw [this, le_div_iff₀ hs1]; nlinarith
        _ = ((s:ℚ)+1)^s * (1 + s * (1/((s:ℚ)+1))) * ((s:ℚ)+2) := by ring
        _ ≤ ((s:ℚ)+2)^s * ((s:ℚ)+2) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by ring
    have h3 : (((s+1)^s * (s+1+4) : ℕ) : ℚ) ≤ (((s+1+1)^(s+1) : ℕ) : ℚ) := by
      push_cast
      have e1 : (s:ℚ)+1+4 = s+5 := by ring
      have e2 : (s:ℚ)+1+1 = s+2 := by ring
      rw [e1, e2]; exact h2
    exact_mod_cast h3

/-- Lemma 3 (with a fixed point): `n = N+3 ≥ 7`. -/
theorem num_fixed (N g m r : ℕ) (hN : 4 ≤ N) (hn : g + 1 + m = N + 3) (hm : 3 ≤ m) (hr : 2*(r+1) ≤ m) :
    (g+1)^g * (N+3)^r ≤ N^(N-1) := by
  have hsq : (N+3)^2 ≤ N^3 := by nlinarith [mul_le_mul hN hN (by norm_num) (by omega : 0 ≤ N)]
  rcases Nat.lt_or_ge m 5 with h5 | h5
  · have hr' : r = 0 ∨ (r = 1 ∧ m = 4) := by omega
    rcases hr' with rfl | ⟨rfl, rfl⟩
    · have : (g+1)^g ≤ N^g := Nat.pow_le_pow_left (by omega) g
      simp only [pow_zero, mul_one]
      exact this.trans (Nat.pow_le_pow_right (by omega) (by omega))
    · obtain ⟨t, rfl⟩ : ∃ t, N = t+1 := ⟨N-1, by omega⟩
      have hg : g = t - 1 := by omega
      have := four_case t (by omega)
      have e : t - 1 + 1 = t := by omega
      rw [hg, e, pow_one, Nat.add_sub_cancel]
      exact this
  · have h1 : (g+1)^g ≤ N^g := Nat.pow_le_pow_left (by omega) g
    have h2 : (N+3)^r ≤ N^(m-3) := pow_aux (by omega) hsq (by omega)
    calc _ ≤ N^g * N^(m-3) := Nat.mul_le_mul h1 h2
      _ = N^(N-1) := by rw [← pow_add]; congr 1; omega

/-- Lemma 3 (no fixed point): `n = N+3 ≥ 7`, `n ≠ 8`. -/
theorem num_free (N r : ℕ) (hN : 4 ≤ N) (h8 : N ≠ 5) (hr : 2*(r+1) ≤ N+3) :
    (N+4)^r ≤ N^(N-1) := by
  have hsq : (N+4)^2 ≤ N^3 := by nlinarith [mul_le_mul hN hN (by norm_num) (by omega : 0 ≤ N)]
  exact pow_aux (by omega) hsq (by omega)

end InvTree
