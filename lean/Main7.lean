import Lower

/-! # The main theorem for n ≥ 7 -/

open Finset SimpleGraph

namespace InvTree

lemma sum_succ_eq {m : ℕ} (i : Fin m) : ∑ j : Fin m, (if i.1 + 1 = j.1 then (1:ℚ) else 0) = if i.1 + 1 < m then 1 else 0 := by
  by_cases h : i.1 + 1 < m
  · rw [Finset.sum_eq_single (⟨i.1+1, h⟩ : Fin m)]
    · simp [h]
    · intro j _ hj; rw [ite_eq_right]; intro e; exact hj (Fin.ext e.symm)
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right]; have := j.2; omega

lemma sum_pred_eq {m : ℕ} (i : Fin m) : ∑ j : Fin m, (if j.1 + 1 = i.1 then (1:ℚ) else 0) = if i.1 = 0 then 0 else 1 := by
  by_cases h : i.1 = 0
  · rw [ite_eq_left h]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right]; omega
  · rw [Finset.sum_eq_single (⟨i.1-1, by have := i.2; omega⟩ : Fin m)]
    · have : i.1 - 1 + 1 = i.1 := by omega
      simp [h, this]
    · intro j _ hj; rw [ite_eq_right]; intro e; exact hj (Fin.ext (by simp only; omega))
    · simp

/-- The number of spanning trees of `H` (as parent functions) is a Chebyshev value. -/
lemma QH_card (k : ℕ) : ((QH (k+3)).card : ℚ) = cheb ((k:ℚ)+2) (k+2) := by
  classical
  set m := k+3 with hm
  have h1 := card_choice (I := Fin m) (K := Option (Fin m)) id (fun i o => okH i o)
  have h2 : ((QH m).card : ℚ) = (Matrix.of fun i j : Fin m => ∑ o : Option (Fin m), (if okH i o then (1:ℚ) else 0) *
      ((if i = j then 1 else 0) - (if id o = some j then 1 else 0))).det := by
    rw [← h1]; unfold QH; congr
  rw [h2]
  let A : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i j : Fin m => tri m (0 + i) (0 + j)
  have hpath : ∀ i j : Fin m, (if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (1:ℚ) else 0)
      = (if i.1 + 1 = j.1 then (1:ℚ) else 0) + (if j.1 + 1 = i.1 then (1:ℚ) else 0) := by
    intro i j
    by_cases a : i.1 + 1 = j.1 <;> by_cases b : j.1 + 1 = i.1 <;> simp [a, b]
    omega
  have hpd : ∀ i : Fin m, ∑ j : Fin m, (if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (1:ℚ) else 0)
      = (m:ℚ) + 1 - tri m i i := by
    intro i
    simp only [hpath, Finset.sum_add_distrib, sum_succ_eq, sum_pred_eq, tri, ite_true]
    have := i.2
    by_cases a : i.1 = 0
    · have b : i.1 + 1 < m := by omega
      simp [a]; omega
    · by_cases b : i.1 + 1 < m
      · have c : ¬ (i.1 + 1 = m) := by omega
        simp [a, b, c]
      · have c : i.1 + 1 = m := by omega
        simp [a, c]
  have hA : ∀ i j : Fin m, A i j = (if i = j then tri m i i else 0) + (if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (1:ℚ) else 0) := by
    intro i j
    simp only [A, Matrix.of_apply, zero_add]
    by_cases h : i = j
    · subst h; simp
    · have h' : i.1 ≠ j.1 := fun e => h (Fin.ext e)
      simp [tri, h, h']
  have hrow : ∀ i, ∑ j, A i j = (m:ℚ) + 1 := by
    intro i
    simp only [hA, Finset.sum_add_distrib, hpd, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; ring
  have hok : ∀ i j : Fin m, (if okH i (some j) then (1:ℚ) else 0) = 1 - (if i = j then 1 else 0) - (if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (1:ℚ) else 0) := by
    intro i j
    have : okH i (some j) ↔ ¬ i = j ∧ ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by simp [okH, pathAdj]
    rw [if_congr this rfl rfl]
    by_cases a : i = j
    · subst a; simp
    · by_cases b : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 <;> simp [a, b]
  have hon : ∀ i : Fin m, (if okH i none then (1:ℚ) else 0) = 1 := by
    intro i; exact ite_eq_left ⟨by simp, by simp [pathAdj]⟩
  have hdeg : ∀ i : Fin m, ∑ o : Option (Fin m), (if okH i o then (1:ℚ) else 0) = tri m i i - 1 := by
    intro i
    rw [Fintype.sum_option, hon]
    simp only [hok, Finset.sum_sub_distrib, hpd, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp; ring
  have hM : (Matrix.of fun i j : Fin m => ∑ o : Option (Fin m), (if okH i o then (1:ℚ) else 0) *
      ((if i = j then 1 else 0) - (if id o = some j then 1 else 0)))
      = A * (Matrix.of fun i j : Fin m => (if i = j then (1:ℚ) else 0) - (fun _ => 1/((m:ℚ)+1)) j) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hdeg, hrow, id]
    have e1 : ∑ o : Option (Fin m), (if okH i o then (1:ℚ) else 0) * (if o = some j then 1 else 0) = if okH i (some j) then 1 else 0 := by
      rw [Finset.sum_eq_single (some j)]
      · simp
      · intro o _ ho; simp [ho]
      · simp
    have e2 : ∑ l, A i l * (if l = j then (1:ℚ) else 0) = A i j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro o _ ho; simp [ho]
      · simp
    rw [e1, e2, hok, hA]
    have hm1 : (m:ℚ) + 1 ≠ 0 := by positivity
    by_cases h : i = j
    · simp [h]; field_simp
    · simp [h]; field_simp
  rw [hM, Matrix.det_mul, det_scalar_sub 1 one_ne_zero]
  have h3 : A.det = ((k:ℚ)+4) * cheb ((k:ℚ)+2) (k+2) := tri_det k
  rw [h3]
  have hk : (k:ℚ) + 4 ≠ 0 := by positivity
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_pow, one_mul, hm]
  push_cast
  field_simp
  ring

/-- Isomorphic graphs have the same number of invariant spanning trees. -/
lemma tauInv_le_of_iso {V V' : Type*} [Finite V] [Finite V'] {G : SimpleGraph V} {G' : SimpleGraph V'} (f : G ≃g G') :
    tauInv G ≤ tauInv G' := by
  refine Set.ncard_le_ncard_of_injOn (fun T => T.comap f.symm) ?_ ?_ (Set.toFinite _)
  · rintro T ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      exact f.symm.map_adj_iff.1 (h1 hab)
    · have : (T.comap f.symm) ≃g T := ⟨f.symm.toEquiv, Iff.rfl⟩
      exact (Iso.isTree_iff this).2 h2
    · intro φ a b
      have := h3 ((f.trans φ).trans f.symm) (f.symm a) (f.symm b)
      simp only [RelIso.trans_apply, RelIso.apply_symm_apply] at this
      exact this
  · intro T _ T' _ h
    ext a b
    have := congrArg (fun S : SimpleGraph V' => S.Adj (f a) (f b)) h
    simp only [comap_adj, RelIso.symm_apply_apply] at this
    exact iff_of_eq this

/-- `G` attains the maximum number of invariant spanning trees among the connected graphs on the
same vertex set with nontrivial automorphism group. -/
def IsMaximizer {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ Nontrivial (G ≃g G) ∧
    ∀ G' : SimpleGraph V, G'.Connected → Nontrivial (G' ≃g G') → tauInv G' ≤ tauInv G

lemma connected_of_tauInv_pos {V : Type*} {G : SimpleGraph V} (h : 0 < tauInv G) : G.Connected := by
  obtain ⟨T, hT⟩ := Set.nonempty_of_ncard_ne_zero h.ne'
  exact hT.2.1.1.mono hT.1

lemma nontrivial_iso {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} (f : G ≃g G') (h : Nontrivial (G' ≃g G')) :
    Nontrivial (G ≃g G) := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨(f.trans a).trans f.symm, (f.trans b).trans f.symm, fun e => hab ?_⟩
  ext x
  have := congrArg (fun g : G ≃g G => f (g (f.symm x))) e
  simpa using this

/-- An example on some `V'` bounds the maximum on `V` from below. -/
lemma maximizer_ge {V V' : Type*} [Fintype V] [Fintype V'] (hc : Fintype.card V = Fintype.card V')
    (G' : SimpleGraph V') (hn : Nontrivial (G' ≃g G')) (hp : 0 < tauInv G') {G : SimpleGraph V} (hG : IsMaximizer G) :
    tauInv G' ≤ tauInv G := by
  let e : V ≃ V' := Fintype.equivOfCardEq hc
  let f : (G'.comap e) ≃g G' := ⟨e, Iff.rfl⟩
  have h1 := tauInv_le_of_iso f.symm
  exact h1.trans (hG.2.2 _ (connected_of_tauInv_pos (hp.trans_le h1)) (nontrivial_iso f hn))

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If there are no three non-fixed vertices, then `|fix| = n-2` and `|Aut| = 2`. -/
lemma conclusion {G : SimpleGraph V} (hn : Nontrivial (G ≃g G))
    (h3 : ∀ x y w, x ∉ fixSet G → y ∉ fixSet G → w ∉ fixSet G → x ≠ y → x ≠ w → y ≠ w → False) :
    (fixSet G).ncard + 2 = Fintype.card V ∧ Nat.card (G ≃g G) = 2 := by
  classical
  obtain ⟨φ, hφ⟩ := exists_ne (1 : G ≃g G)
  obtain ⟨x, hx⟩ : ∃ x, φ x ≠ x := by
    by_contra hcon; push Not at hcon; exact hφ (RelIso.ext hcon)
  have hxf : x ∉ fixSet G := fun h => hx (h φ)
  have hyf : φ x ∉ fixSet G := fun h => hx (φ.injective (h φ))
  have hcov : ∀ v, v ∉ fixSet G → v = x ∨ v = φ x := by
    intro v hv
    by_contra hcon; push Not at hcon
    exact h3 x (φ x) v hxf hyf hv hx.symm hcon.1.symm hcon.2.symm
  constructor
  · have hcompl : (fixSet G)ᶜ = {x, φ x} := by
      ext v
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨hcov v, by rintro (rfl | rfl) <;> assumption⟩
    have h1 := Set.ncard_add_ncard_compl (fixSet G)
    rw [hcompl, Set.ncard_pair hx.symm, Nat.card_eq_fintype_card] at h1
    exact h1
  · have hdet : ∀ ψ : G ≃g G, ψ = 1 ∨ ψ = φ := by
      intro ψ
      have hmem : ∀ θ : G ≃g G, ∀ v, v ∉ fixSet G → θ v ∉ fixSet G := by
        intro θ v hv h
        apply hv
        have := h θ⁻¹
        have e : θ⁻¹ (θ v) = v := θ.symm_apply_apply v
        rw [e] at this
        rw [this]; exact h
      have hφφ : φ (φ x) = x := by
        rcases hcov _ (hmem φ _ hyf) with h | h
        · exact h
        · exact absurd (φ.injective h) hx
      rcases hcov _ (hmem ψ x hxf) with h | h
      · left
        ext v
        by_cases hv : v ∈ fixSet G
        · exact hv ψ
        · rcases hcov v hv with rfl | rfl
          · exact h
          · rcases hcov _ (hmem ψ _ hyf) with h' | h'
            · exact absurd (ψ.injective (h'.trans h.symm)) hx
            · exact h'
      · right
        ext v
        by_cases hv : v ∈ fixSet G
        · rw [hv ψ, hv φ]
        · rcases hcov v hv with rfl | rfl
          · exact h
          · rcases hcov _ (hmem ψ _ hyf) with h' | h'
            · rw [h', hφφ]
            · exact absurd (ψ.injective (h'.trans h.symm)) hx
    rw [Nat.card_eq_two_iff]
    refine ⟨1, φ, hφ.symm, ?_⟩
    ext ψ; simpa using hdet ψ

lemma swap_nontrivial (m : ℕ) : Nontrivial (G0 m ≃g G0 m) := by
  refine ⟨isoOf (swap_inv m), 1, fun e => ?_⟩
  have := congrArg (fun g : G0 m ≃g G0 m => g (Sum.inr true)) e
  have h : (isoOf (swap_inv m)) (Sum.inr true) = Sum.inr false := by
    change (Equiv.swap (Sum.inr true : W m) (Sum.inr false)) (Sum.inr true) = _
    exact Equiv.swap_apply_left _ _
  simp only [h] at this
  exact absurd this (by simp [RelIso.one_apply])

/-- Lower bound: `tauInv G₀ > N^(N-1)` for `N = m = n-3 ≥ 4`; for `N = 5` it exceeds `9³`. -/
lemma tau_G0_gt (k : ℕ) : (k+4)^(k+3) < tauInv (G0 (k+4)) ∧ (k = 1 → 9^3 < tauInv (G0 (k+4))) := by
  have h1 := tau_G0_ge (m := k+4) (by omega)
  have h2 := QH_card (k+1)
  have e : ((k+1 : ℕ) : ℚ) + 2 = (k:ℚ) + 3 := by push_cast; ring
  rw [e] at h2
  have h3 := cheb_gt k
  rw [show k+1+3 = k+4 from rfl, show k+1+2 = k+3 from rfl] at h2
  rw [← h2] at h3
  constructor
  · have h4 : (k+4)^(k+2) < (QH (k+4)).card := by exact_mod_cast h3
    calc (k+4)^(k+3) = (k+4) * (k+4)^(k+2) := by ring
      _ < (k+4) * (QH (k+4)).card := Nat.mul_lt_mul_of_pos_left h4 (by omega)
      _ ≤ _ := h1
  · rintro rfl
    have h5 : (QH (1+4)).card = 209 := by
      have : ((QH (1+4)).card : ℚ) = 209 := by rw [h2]; norm_num [cheb]
      exact_mod_cast this
    rw [h5] at h1
    omega

/-- **Theorem B for n ≥ 7**. -/
theorem conjecture_ge_seven (hV : 7 ≤ Fintype.card V) {G : SimpleGraph V} (hG : IsMaximizer G) :
    (fixSet G).ncard + 2 = Fintype.card V ∧ Nat.card (G ≃g G) = 2 := by
  refine conclusion hG.2.1 ?_
  intro x y w hx hy hw hxy hxw hyw
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = (k+4) + 3 := ⟨Fintype.card V - 7, by omega⟩
  have hup := upper_main (k+4) (by omega) hk G hx hy hw hxy hxw hyw
  obtain ⟨h1, h2⟩ := tau_G0_gt k
  have hcard : Fintype.card V = Fintype.card (W (k+4)) := by
    simp [hk]
  have hge := maximizer_ge hcard (G0 (k+4)) (swap_nontrivial _) (by omega) hG
  rcases hup with h | ⟨h5, h⟩
  · have : k + 4 - 1 = k + 3 := by omega
    rw [this] at h
    omega
  · have := h2 (by omega)
    omega

end InvTree
