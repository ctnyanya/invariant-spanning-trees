import CountUpper

/-! # No fixed point: inverted edges -/

open Finset SimpleGraph Matrix Equiv.Perm

namespace InvTree

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- An invariant tree with an inverted edge `a – ψ a` gives an equivariant parent function with values in `Option V`. -/
lemma exists_optPar {T : SimpleGraph V} (hT : T.IsTree) {ψ : Equiv.Perm V} (hi : InvUnder T ψ)
    (ha : ∃ a, T.Adj a (ψ a) ∧ ψ (ψ a) = a) :
    ∃ p : V → Option V, (∀ v, p (ψ v) = (p v).map ψ) ∧ Rooted p ∧
      (∀ x y, T.Adj x y ↔ p x = some y ∨ p y = some x ∨ (p x = none ∧ p y = none ∧ x ≠ y)) := by
  obtain ⟨a, hab, haa⟩ := ha
  set b := ψ a with hb
  have hp := par_spec T hT a
  set p0 := par T hT a with hp0
  have hpb : p0 b = a := by
    have := ((hp.2 b hab.ne').2.2 a hab.symm (by rw [dist_self]; exact (hT.1.pos_dist_of_ne hab.ne'))).symm
    exact this
  have hd1 : T.dist a b = 1 := dist_eq_one_iff_adj.2 hab
  have hd1' : T.dist b a = 1 := dist_eq_one_iff_adj.2 hab.symm
  have hcl : ∀ v, v ≠ a → v ≠ b → T.dist (p0 v) b < T.dist v b := by
    intro v hva hvb
    have h1 := (hp.2 v hva)
    have hne := hT.dist_ne_of_adj v hab
    have t1 := hT.1.dist_triangle (u := v) (v := b) (w := a)
    have t2 := hT.1.dist_triangle (u := v) (v := a) (w := b)
    have t3 := hT.1.dist_triangle (u := p0 v) (v := a) (w := b)
    rcases lt_or_gt_of_ne hne with hl | hl
    · omega
    · have hq := par_spec T hT b
      have h2 := hq.2 v hvb
      have t4 := hT.1.dist_triangle (u := par T hT b v) (v := b) (w := a)
      have := h1.2.2 _ h2.1 (by omega)
      rw [← this]; exact h2.2.1
  have heq : ∀ v, v ≠ a → v ≠ b → p0 (ψ v) = ψ (p0 v) := by
    intro v hva hvb
    have hva' : ψ v ≠ a := fun e => hvb (ψ.injective (e.trans haa.symm))
    have h1 := hp.2 v hva
    refine ((hp.2 (ψ v) hva').2.2 (ψ (p0 v)) ((hi _ _).2 h1.1) ?_).symm
    have e1 := hi.dist (p0 v) b
    have e2 := hi.dist v b
    rw [haa] at e1 e2
    rw [e1, e2]; exact hcl v hva hvb
  refine ⟨fun v => if v = a ∨ v = b then none else some (p0 v), ?_, ?_, ?_⟩
  · intro v
    by_cases h : v = a ∨ v = b
    · have h' : ψ v = a ∨ ψ v = b := by
        rcases h with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl haa
      simp [h, h']
    · have h' : ¬ (ψ v = a ∨ ψ v = b) := by
        rintro (e | e)
        · exact h (Or.inr (ψ.injective (e.trans haa.symm)))
        · exact h (Or.inl (ψ.injective e))
      simp only [h, h', ite_false, Option.map_some]
      push Not at h
      rw [heq v h.1 h.2]
  · intro o
    cases o with
    | none => exact ⟨0, rfl⟩
    | some v =>
      obtain ⟨k, hk⟩ := hp.reach v
      induction k generalizing v with
      | zero => exact ⟨1, by have hk : v = a := hk; simp [step, hk]⟩
      | succ k ih =>
        by_cases h : v = a ∨ v = b
        · exact ⟨1, by simp [step, h]⟩
        · rw [Function.iterate_succ_apply] at hk
          obtain ⟨j, hj⟩ := ih _ hk
          refine ⟨j + 1, ?_⟩
          rw [Function.iterate_succ_apply]
          have : step (fun v => if v = a ∨ v = b then none else some (p0 v)) (some v) = some (p0 v) := by
            simp [step, h]
          rw [this]; exact hj
  · intro x y
    rw [hp.adj_iff hT]
    constructor
    · rintro (⟨h, e⟩ | ⟨h, e⟩)
      · by_cases hx : x = b
        · right; right
          rw [hx, hpb] at e
          subst e; subst hx; exact ⟨by simp, by simp, hab.ne'⟩
        · left; simp [h, hx, e]
      · by_cases hy : y = b
        · right; right
          rw [hy, hpb] at e
          subst e; subst hy; exact ⟨by simp, by simp, hab.ne⟩
        · right; left; simp [h, hy, e]
    · rintro (h | h | ⟨h1, h2, h3⟩)
      · by_cases hx : x = a ∨ x = b
        · simp [hx] at h
        · simp only [hx, ite_false, Option.some.injEq] at h
          push Not at hx; exact Or.inl ⟨hx.1, h⟩
      · by_cases hx : y = a ∨ y = b
        · simp [hx] at h
        · simp only [hx, ite_false, Option.some.injEq] at h
          push Not at hx; exact Or.inr ⟨hx.1, h⟩
      · have hx : x = a ∨ x = b := by by_contra hc; simp [hc] at h1
        have hy : y = a ∨ y = b := by by_contra hc; simp [hc] at h2
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl h3
        · exact Or.inr ⟨hab.ne', hpb⟩
        · exact Or.inl ⟨hab.ne', hpb⟩
        · exact absurd rfl h3

omit [Fintype V] [DecidableEq V] in
lemma optPar_pow {ψ : Equiv.Perm V} {p : V → Option V} (h : ∀ v, p (ψ v) = (p v).map ψ) (k : ℕ) (v : V) :
    p ((ψ ^ k) v) = (p v).map (ψ ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, h, ih, Option.map_map]; rfl

/-- The projection used when there is no distinguished fixed point. -/
def projB (ψ : Equiv.Perm V) : Option V → Option (Cyc ψ) := Option.map (Quotient.mk (SameCycle.setoid ψ))

omit [Fintype V] [DecidableEq V] in
lemma projB_pow (ψ : Equiv.Perm V) (k : ℕ) (o : Option V) : projB ψ (o.map (ψ ^ k)) = projB ψ o := by
  cases o with
  | none => rfl
  | some v =>
    simp only [projB, Option.map_some, Option.some.injEq]
    exact (mk_eq_iff ψ _ _).2 (SameCycle.refl ψ _).pow_left

/-- Upper bound B: the number of invariant trees with an inverted edge. -/
theorem upperB (ψ : Equiv.Perm V) :
    ({T : SimpleGraph V | T.IsTree ∧ InvUnder T ψ ∧ ∃ a, T.Adj a (ψ a) ∧ ψ (ψ a) = a}).ncard * (Fintype.card V + 1)
      ≤ (Fintype.card V + 1) ^ (Fintype.card (Cyc ψ)) := by
  classical
  let S : Finset (Cyc ψ → Option V) := univ.filter fun s => Rooted (projB ψ ∘ s) ∧ ∀ i : Cyc ψ, True
  let P : SimpleGraph V → Prop := fun T => T.IsTree ∧ InvUnder T ψ ∧ ∃ a, T.Adj a (ψ a) ∧ ψ (ψ a) = a
  let F : SimpleGraph V → (Cyc ψ → Option V) := fun T =>
    if h : P T then fun c => (exists_optPar h.1 h.2.1 h.2.2).choose c.out else fun _ => none
  have hle : ({T : SimpleGraph V | T.IsTree ∧ InvUnder T ψ ∧ ∃ a, T.Adj a (ψ a) ∧ ψ (ψ a) = a}).ncard ≤ S.card := by
    rw [← Set.ncard_coe_finset S]
    refine Set.ncard_le_ncard_of_injOn F ?_ ?_ (Set.toFinite _)
    · intro T hT
      have hPT : P T := hT
      obtain ⟨h1, h2, _⟩ := (exists_optPar hPT.1 hPT.2.1 hPT.2.2).choose_spec
      simp only [S, F, hPT, dite_true, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, implies_true, and_true]
      set p := (exists_optPar hPT.1 hPT.2.1 hPT.2.2).choose with hpdef
      refine rooted_of_semiconj (projB ψ) ?_ (step p) _ ?_ ?_
      · intro o
        cases o with
        | none => exact ⟨none, rfl⟩
        | some c => exact ⟨some c.out, congrArg some (Quotient.out_eq (s := SameCycle.setoid ψ) c)⟩
      · intro o
        cases o with
        | none => rfl
        | some v =>
          change projB ψ (p v) = projB ψ (p (Quotient.mk (SameCycle.setoid ψ) v).out)
          obtain ⟨k, hk⟩ := (same_out ψ v).exists_nat_pow_eq
          nth_rewrite 1 [← hk]
          rw [optPar_pow h1, projB_pow]
      · intro o
        obtain ⟨k, hk⟩ := h2 o
        exact ⟨k, by rw [hk]; rfl⟩
    · intro T hT T' hT' he
      have hPT : P T := hT
      have hPT' : P T' := hT'
      obtain ⟨h1, _, h3⟩ := (exists_optPar hPT.1 hPT.2.1 hPT.2.2).choose_spec
      obtain ⟨h1', _, h3'⟩ := (exists_optPar hPT'.1 hPT'.2.1 hPT'.2.2).choose_spec
      simp only [F, hPT, hPT', dite_true] at he
      set p := (exists_optPar hPT.1 hPT.2.1 hPT.2.2).choose with hpdef
      set p' := (exists_optPar hPT'.1 hPT'.2.1 hPT'.2.2).choose with hpdef'
      have hpp : p = p' := by
        funext v
        obtain ⟨k, hk⟩ := (same_out ψ v).exists_nat_pow_eq
        rw [← hk, optPar_pow h1, optPar_pow h1']
        exact congrArg _ (congrFun he (Quotient.mk (SameCycle.setoid ψ) v))
      ext x y
      rw [h3, h3', hpp]
  have h2 := card_choice (projB ψ) (fun _ _ => True)
  set n := Fintype.card V with hn
  have hsum : ∑ c : Cyc ψ, ((univ.filter fun o => projB ψ o = some c).card : ℚ) = n := by
    rw [← Nat.cast_sum]
    congr 1
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, Fintype.sum_option]
    simp [projB, hn]
  have h3 : (S.card : ℚ) * (n + 1) = (n + 1) ^ (Fintype.card (Cyc ψ)) := by
    have hdet := det_scalar_sub (I := Cyc ψ) ((n : ℚ) + 1) (by positivity)
      (fun c => ((univ.filter fun o => projB ψ o = some c).card : ℚ))
    have hMeq : (Matrix.of fun i j : Cyc ψ => ∑ k : Option V, (if True then (1:ℚ) else 0) *
          ((if i = j then 1 else 0) - (if projB ψ k = some j then 1 else 0)))
        = Matrix.of fun i j : Cyc ψ => (if i = j then (n : ℚ) + 1 else 0) - ((univ.filter fun o => projB ψ o = some j).card : ℚ) := by
      ext i j
      simp only [Matrix.of_apply, ite_true, one_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_option]; split_ifs <;> simp [hn]
      · rw [Finset.sum_boole]
    rw [h2, hMeq, hdet, hsum]
    field_simp
    ring
  have h4 : S.card * (n + 1) = (n + 1) ^ (Fintype.card (Cyc ψ)) := by exact_mod_cast h3
  rw [← h4]
  exact Nat.mul_le_mul_right _ hle

/-- An automorphism of prime order without fixed points inverts some edge. -/
lemma exists_inverted {T : SimpleGraph V} (hT : T.IsTree) {ψ : Equiv.Perm V} (hi : InvUnder T ψ)
    {q : ℕ} (hq : q.Prime) (hψ : ψ ^ q = 1) (h0 : ∀ v, ψ v ≠ v) : ∃ a, T.Adj a (ψ a) ∧ ψ (ψ a) = a := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hit : ∀ v, (ψ : V → V)^[q] v = v := by
    intro v
    have := congrArg (fun e : Equiv.Perm V => e v) hψ
    simpa [Equiv.Perm.coe_pow] using this
  by_contra hcon
  push Not at hcon
  have hV : Fintype.card V ≡ 0 [MOD q] := by
    have := Equiv.Perm.card_fixedPoints_modEq (f := (ψ : V → V)) (p := q) (n := 1)
      (by rw [pow_one]; funext v; exact hit v)
    have he : Fintype.card (Function.fixedPoints (ψ : V → V)) = 0 := by
      rw [Fintype.card_eq_zero_iff]; exact ⟨fun x => h0 x.1 x.2⟩
    rwa [he] at this
  let g : T.edgeSet → T.edgeSet := fun e => ⟨Sym2.map ψ e.1, by
    obtain ⟨e, he⟩ := e
    induction e with
    | _ a b => exact (hi a b).2 he⟩
  have hg : ∀ k (e : T.edgeSet), (g^[k] e).1 = Sym2.map ((ψ : V → V)^[k]) e.1 := by
    intro k
    induction k with
    | zero => intro e; simp
    | succ k ih =>
      intro e
      rw [Function.iterate_succ_apply', Function.iterate_succ', ← Sym2.map_map, ← ih]
  have hE : Fintype.card T.edgeSet ≡ 0 [MOD q] := by
    have := Equiv.Perm.card_fixedPoints_modEq (f := g) (p := q) (n := 1) (by
      rw [pow_one]; funext e
      apply Subtype.ext
      rw [hg]
      have : (ψ : V → V)^[q] = id := funext hit
      rw [this]; simp)
    have he : Fintype.card (Function.fixedPoints g) = 0 := by
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun x => ?_⟩
      obtain ⟨⟨e, he⟩, hx⟩ := x
      have hx' : Sym2.map ψ e = e := congrArg Subtype.val hx
      induction e with
      | _ a b =>
        rw [Sym2.map_mk] at hx'
        rcases Sym2.eq_iff.1 hx' with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact h0 a h1
        · have hab : T.Adj a b := he
          exact hcon a (h1 ▸ hab) (by rw [h1, h2])
    rwa [he] at this
  have hc := hT.card_edgeFinset
  rw [← Set.toFinset_card] at hE
  have hc' : T.edgeSet.toFinset.card + 1 = Fintype.card V := by
    rw [← hc]; congr
  rw [← hc'] at hV
  have h1 : q ∣ 1 := (Nat.dvd_add_right ((Nat.modEq_zero_iff_dvd).1 hE)).1 ((Nat.modEq_zero_iff_dvd).1 hV)
  exact hq.one_lt.ne' (Nat.dvd_one.1 h1)

/-- If a permutation moves at least 3 points, some power of it has prime order and moves at least 3 points. -/
lemma exists_prime_pow {φ : Equiv.Perm V} (h : 3 ≤ φ.support.card) :
    ∃ k q : ℕ, q.Prime ∧ (φ ^ k) ^ q = 1 ∧ 3 ≤ (φ ^ k).support.card := by
  have hN : orderOf φ ≠ 0 := (orderOf_pos φ).ne'
  by_cases hodd : ∃ q, q.Prime ∧ q ∣ orderOf φ ∧ q ≠ 2
  · obtain ⟨q, hq, hd, hq2⟩ := hodd
    have ho := orderOf_pow_orderOf_div hN hd
    refine ⟨orderOf φ / q, q, hq, ?_, ?_⟩
    · exact (congrArg (fun m => (φ ^ (orderOf φ / q)) ^ m) ho.symm).trans (pow_orderOf_eq_one _)
    · have hne : φ ^ (orderOf φ / q) ≠ 1 := by
        intro e; rw [e, orderOf_one] at ho; exact hq.one_lt.ne ho
      have h2 := two_le_card_support_of_ne_one hne
      rcases h2.lt_or_eq with h3 | h3
      · exact h3
      · exfalso
        obtain ⟨x, y, hxy, he⟩ := card_support_eq_two.1 h3.symm
        have h4 : (φ ^ (orderOf φ / q)) ^ 2 = 1 := by rw [he, pow_two, Equiv.swap_mul_self]
        have h5 := orderOf_dvd_of_pow_eq_one h4
        rw [ho] at h5
        exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h5)
  · push Not at hodd
    have hp := Nat.eq_prime_pow_of_unique_prime_dvd (p := 2) hN (fun {d} hd hd' => hodd d hd hd')
    generalize (orderOf φ).primeFactorsList.length = k at hp
    match k, hp with
    | 0, hp =>
      rw [pow_zero, orderOf_eq_one_iff] at hp
      rw [hp] at h; simp at h
    | 1, hp =>
      exact ⟨1, 2, Nat.prime_two, by rw [pow_one, ← pow_one 2, ← hp]; exact pow_orderOf_eq_one φ, by rwa [pow_one]⟩
    | k+2, hp =>
      have hpow : (φ ^ (2 ^ (k+1))) ^ 2 = 1 := by
        rw [← pow_mul, ← pow_succ, ← hp]; exact pow_orderOf_eq_one φ
      have hne : φ ^ (2 ^ (k+1)) ≠ 1 := by
        intro e
        have h1 := orderOf_dvd_of_pow_eq_one e
        rw [hp] at h1
        have h2 := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).1 h1
        omega
      refine ⟨2 ^ (k+1), 2, Nat.prime_two, hpow, ?_⟩
      have h2 := two_le_card_support_of_ne_one hne
      rcases h2.lt_or_eq with h3 | h3
      · exact h3
      · exfalso
        obtain ⟨x, y, hxy, he⟩ := card_support_eq_two.1 h3.symm
        have h4 := congrArg Equiv.Perm.sign he
        rw [sign_swap hxy, pow_succ, pow_mul, map_pow] at h4
        rcases Int.units_eq_one_or (Equiv.Perm.sign (φ ^ 2 ^ k)) with e | e <;> rw [e] at h4 <;> simp at h4

omit [Fintype V] in
lemma swap_swap_ne {x x' t t' v : V} (h1 : x' ≠ x) (h2 : t ≠ x) (h3 : t ≠ x') (h4 : t' ≠ t)
    (hv : v = x ∨ v = x' ∨ v = t) : Equiv.swap x x' (Equiv.swap t t' v) ≠ v := by
  simp only [Equiv.swap_apply_def]
  rcases hv with rfl | rfl | rfl <;> split_ifs <;> simp_all <;>
    (intro e; exact absurd e.symm (by assumption))

/-- If a subgroup moves at least 3 points, some element of it moves at least 3 points. -/
lemma exists_moves_three (H : Subgroup (Equiv.Perm V))
    {x y w : V} (hx : ∃ φ ∈ H, φ x ≠ x) (hy : ∃ φ ∈ H, φ y ≠ y) (hw : ∃ φ ∈ H, φ w ≠ w)
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w) : ∃ φ ∈ H, 3 ≤ φ.support.card := by
  by_contra hcon
  push Not at hcon
  have hsw : ∀ φ ∈ H, ∀ x, φ x ≠ x → φ = Equiv.swap x (φ x) := by
    intro φ hφ x hx
    have h1 := hcon φ hφ
    have h2 : 2 ≤ φ.support.card := two_le_card_support_of_ne_one (by rintro rfl; exact hx rfl)
    obtain ⟨a, b, hab, he⟩ := card_support_eq_two.1 (by omega : φ.support.card = 2)
    have : x = a ∨ x = b := by
      by_contra hc
      push Not at hc
      exact hx (by rw [he, Equiv.swap_apply_of_ne_of_ne hc.1 hc.2])
    rcases this with rfl | rfl
    · rw [he, Equiv.swap_apply_left]
    · rw [he, Equiv.swap_apply_right, Equiv.swap_comm]
  obtain ⟨φ, hφ, hφx⟩ := hx
  have e1 := hsw φ hφ x hφx
  set x' := φ x with hx'
  -- pick another moved point outside {x, x'}
  have : ∃ t, (∃ ψ ∈ H, ψ t ≠ t) ∧ t ≠ x ∧ t ≠ x' := by
    by_cases hyx : y = x'
    · exact ⟨w, hw, hxw.symm, fun e => hyw (hyx.trans e.symm)⟩
    · exact ⟨y, hy, hxy.symm, hyx⟩
  obtain ⟨t, ⟨ψ, hψ, hψt⟩, htx, htx'⟩ := this
  have e2 := hsw ψ hψ t hψt
  set t' := ψ t with ht'
  have h3 := hcon _ (H.mul_mem hφ hψ)
  have hsub : ({x, x', t} : Finset V) ⊆ (φ * ψ).support := by
    intro v hv
    rw [Equiv.Perm.mem_support, Equiv.Perm.mul_apply, e1, e2]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    exact swap_swap_ne hφx htx htx' hψt hv
  have h4 := Finset.card_le_card hsub
  rw [Finset.card_eq_three.2 ⟨x, x', t, Ne.symm hφx, htx.symm, htx'.symm, rfl⟩] at h4
  omega

end InvTree
