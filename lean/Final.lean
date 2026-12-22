import Small

/-! # The case n = 6 and the final theorem -/

open Finset SimpleGraph

namespace InvTree

/-- Indices of the 9 edge orbits of (0 1)(2 3)(4 5) on 6 points. -/
def idx6 (a b : Fin 6) : Option (Fin 9) :=
  match a.1, b.1 with
  | 0,1 => some 0 | 1,0 => some 0
  | 2,3 => some 1 | 3,2 => some 1
  | 4,5 => some 2 | 5,4 => some 2
  | 0,2 => some 3 | 2,0 => some 3
  | 1,3 => some 3 | 3,1 => some 3
  | 0,3 => some 4 | 3,0 => some 4
  | 1,2 => some 4 | 2,1 => some 4
  | 2,4 => some 5 | 4,2 => some 5
  | 3,5 => some 5 | 5,3 => some 5
  | 2,5 => some 6 | 5,2 => some 6
  | 3,4 => some 6 | 4,3 => some 6
  | 0,4 => some 7 | 4,0 => some 7
  | 1,5 => some 7 | 5,1 => some 7
  | 0,5 => some 8 | 5,0 => some 8
  | 1,4 => some 8 | 4,1 => some 8
  | _,_ => none

def end6 : Fin 9 → Fin 6 × Fin 6 := ![(0,1),(2,3),(4,5),(0,2),(0,3),(2,4),(2,5),(0,4),(0,5)]

/-- The standard fixed-point-free involution. -/
def inv6 : Equiv.Perm (Fin 6) := ⟨![1,0,3,2,5,4], ![1,0,3,2,5,4], by decide, by decide⟩

noncomputable def bits6 (S : SimpleGraph (Fin 6)) : Fin 9 → Bool := by
  classical exact fun i => decide (S.Adj (end6 i).1 (end6 i).2)

lemma bits6_iff (S : SimpleGraph (Fin 6)) (i : Fin 9) : bits6 S i = true ↔ S.Adj (end6 i).1 (end6 i).2 := by
  simp only [bits6, decide_eq_true_eq]

lemma adj_bits6 {S : SimpleGraph (Fin 6)} (h : InvUnder S inv6) (a b : Fin 6) :
    S.Adj a b ↔ bit (bits6 S) (idx6 a b) = true := by
  have e : ∀ x y, S.Adj x y ↔ S.Adj y x := fun x y => S.adj_comm x y
  have h0 : S.Adj 1 3 ↔ S.Adj 0 2 := h 0 2
  have h1 : S.Adj 1 2 ↔ S.Adj 0 3 := h 0 3
  have h2 : S.Adj 3 5 ↔ S.Adj 2 4 := h 2 4
  have h3 : S.Adj 3 4 ↔ S.Adj 2 5 := h 2 5
  have h4 : S.Adj 1 5 ↔ S.Adj 0 4 := h 0 4
  have h5 : S.Adj 1 4 ↔ S.Adj 0 5 := h 0 5
  fin_cases a <;> fin_cases b <;>
    simp [bit, idx6, bits6_iff, end6, h0, h1, h2, h3, h4, h5, e 1 0, e 3 2, e 5 4, e 2 0, e 3 1, e 3 0, e 2 1, e 4 2, e 5 3, e 5 2, e 4 3, e 4 0, e 5 1, e 5 0, e 4 1]

/-- Bit table of the invariant trees: `r` is the pair carrying the inverted edge, `o` is the edge missing from the
quotient triangle, and the two booleans choose the parallel or the crossed matching. -/
def tb6 (t : Fin 3 × Fin 3 × Bool × Bool) (i : Fin 9) : Bool :=
  if i.1 < 3 then i.1 == t.1.1 else
    let e := (i.1 - 3) / 2
    let s := (i.1 - 3) % 2 == 1
    if e = t.2.1.1 then false else if e = (t.2.1.1 + 1) % 3 then s == t.2.2.1 else s == t.2.2.2

def cuts6 : Fin 31 → Fin 6 → Bool :=
  ![![true,false,false,false,false,false], ![false,true,false,false,false,false], ![true,true,false,false,false,false], ![false,false,true,false,false,false], ![true,false,true,false,false,false], ![false,true,true,false,false,false], ![true,true,true,false,false,false], ![false,false,false,true,false,false], ![true,false,false,true,false,false], ![false,true,false,true,false,false], ![true,true,false,true,false,false], ![false,false,true,true,false,false], ![true,false,true,true,false,false], ![false,true,true,true,false,false], ![true,true,true,true,false,false], ![false,false,false,false,true,false], ![true,false,false,false,true,false], ![false,true,false,false,true,false], ![true,true,false,false,true,false], ![false,false,true,false,true,false], ![true,false,true,false,true,false], ![false,true,true,false,true,false], ![true,true,true,false,true,false], ![false,false,false,true,true,false], ![true,false,false,true,true,false], ![false,true,false,true,true,false], ![true,true,false,true,true,false], ![false,false,true,true,true,false], ![true,false,true,true,true,false], ![false,true,true,true,true,false], ![true,true,true,true,true,false]]

lemma tree6_bits : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
    (∑ a : Fin 6, ∑ b : Fin 6, if bit ![b0,b1,b2,b3,b4,b5,b6,b7,b8] (idx6 a b) = true then 1 else 0) + 2 = 12 →
    (∀ c : Fin 31, ∃ u v : Fin 6, bit ![b0,b1,b2,b3,b4,b5,b6,b7,b8] (idx6 u v) = true ∧ cuts6 c u = true ∧ cuts6 c v = false) →
    ∃ t, ![b0,b1,b2,b3,b4,b5,b6,b7,b8] = tb6 t := by
  decide +kernel

/-- Swap a single pair. -/
def sw6 (p : Fin 3) : Equiv.Perm (Fin 6) := Equiv.swap (![0,2,4] p) (![1,3,5] p)

/-- No invariant tree is also preserved by the swap of a single pair. -/
lemma tb6_not_sw : ∀ t p, ∃ a b : Fin 6, bit (tb6 t) (idx6 (sw6 p a) (sw6 p b)) ≠ bit (tb6 t) (idx6 a b) := by
  decide +kernel

lemma count6 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
    (∀ p : Fin 3, ∃ a b : Fin 6, bit ![b0,b1,b2,b3,b4,b5,b6,b7,b8] (idx6 (sw6 p a) (sw6 p b)) ≠ bit ![b0,b1,b2,b3,b4,b5,b6,b7,b8] (idx6 a b)) →
    (univ.filter fun t => ∀ i : Fin 9, tb6 t i = true → ![b0,b1,b2,b3,b4,b5,b6,b7,b8] i = true).card ≤ 15 := by
  decide +kernel

lemma vec9 (g : Fin 9 → Bool) : g = ![g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7, g 8] := by
  funext i; fin_cases i <;> rfl

lemma upper6_std {G : SimpleGraph (Fin 6)} (hs : InvUnder G inv6) : tauInv G ≤ 15 := by
  classical
  have hG := adj_bits6 hs
  have htab : ∀ T ∈ invTrees G, ∃ t, bits6 T = tb6 t := by
    rintro T ⟨_, h2, h3⟩
    have hT := adj_bits6 (h3 (isoOf hs) : InvUnder T inv6)
    have hdeg := tree_deg_sum h2
    simp only [hT] at hdeg
    have hcut : ∀ c : Fin 31, ∃ u v : Fin 6, bit (bits6 T) (idx6 u v) = true ∧ cuts6 c u = true ∧ cuts6 c v = false := by
      intro c
      have : ∃ a b, cuts6 c a = true ∧ cuts6 c b = false := by revert c; decide +kernel
      obtain ⟨a, b, ha, hb⟩ := this
      obtain ⟨u, v, h, hu, hv⟩ := crossing h2.1 (cuts6 c) ha hb
      exact ⟨u, v, (hT u v).1 h, hu, hv⟩
    have htb := tree6_bits (bits6 T 0) (bits6 T 1) (bits6 T 2) (bits6 T 3) (bits6 T 4) (bits6 T 5) (bits6 T 6) (bits6 T 7) (bits6 T 8)
    rw [← vec9] at htb
    exact htb (by rw [hdeg]; simp) hcut
  by_cases hsw : ∃ p, InvUnder G (sw6 p)
  · obtain ⟨p, hp⟩ := hsw
    have : invTrees G = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro T hT
      obtain ⟨t, ht⟩ := htab T hT
      have hTa := adj_bits6 (hT.2.2 (isoOf hs) : InvUnder T inv6)
      obtain ⟨a, b, hab⟩ := tb6_not_sw t p
      apply hab
      rw [Bool.eq_iff_iff, ← ht, ← hTa, ← hTa]
      exact hT.2.2 (isoOf hp) a b
    rw [tauInv, this, Set.ncard_empty]; omega
  · push Not at hsw
    have hcount := count6 (bits6 G 0) (bits6 G 1) (bits6 G 2) (bits6 G 3) (bits6 G 4) (bits6 G 5) (bits6 G 6) (bits6 G 7) (bits6 G 8)
    rw [← vec9] at hcount
    refine le_trans ?_ (hcount ?_)
    · let F : Fin 3 × Fin 3 × Bool × Bool → SimpleGraph (Fin 6) := fun t =>
        SimpleGraph.fromRel fun a b => bit (tb6 t) (idx6 a b) = true
      have hsub : invTrees G ⊆ F '' ((univ.filter fun t => ∀ i : Fin 9, tb6 t i = true → bits6 G i = true : Finset _) : Set _) := by
        intro T hT
        obtain ⟨t, ht⟩ := htab T hT
        have hTa := adj_bits6 (hT.2.2 (isoOf hs) : InvUnder T inv6)
        refine ⟨t, ?_, ?_⟩
        · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
          intro i hi
          rw [← ht, bits6_iff] at hi
          rw [bits6_iff]
          exact hT.1 hi
        · ext a b
          simp only [F, fromRel_adj, ← ht, ← hTa]
          constructor
          · rintro ⟨_, h | h⟩
            · exact h
            · exact h.symm
          · intro h; exact ⟨h.ne, Or.inl h⟩
      refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_image_le (Set.toFinite _)).trans ?_)
      rw [Set.ncard_coe_finset]
    · intro p
      by_contra hcon
      push Not at hcon
      apply hsw p
      intro a b; rw [hG, hG, hcon a b]

lemma conj_inv6 {ψ : Equiv.Perm (Fin 6)} (h2 : ψ ^ 2 = 1) (h0 : ∀ v, ψ v ≠ v) :
    ∃ e : Equiv.Perm (Fin 6), e * ψ * e⁻¹ = inv6 := by
  have key : ∀ θ : Equiv.Perm (Fin 6), θ ^ 2 = 1 → (∀ v, θ v ≠ v) → θ.cycleType = Multiset.replicate 3 2 := by
    intro θ ht h
    have ho : orderOf θ = 2 := orderOf_eq_prime ht (by rintro rfl; exact h 0 rfl)
    obtain ⟨n, hn⟩ := Equiv.Perm.cycleType_prime_order (σ := θ) (by rw [ho]; exact Nat.prime_two)
    have hs := θ.sum_cycleType
    have hsu : θ.support = univ := by ext v; simp [h v]
    rw [hn, ho, hsu, Multiset.sum_replicate, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
    rw [hn, ho]; congr 1; omega
  have h1 := key ψ h2 h0
  have h3 := key inv6 (by decide) (by decide)
  exact isConj_iff.1 (Equiv.Perm.isConj_iff_cycleType_eq.2 (h1.trans h3.symm))

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On 6 vertices, if three vertices are not fixed then there are at most 15 invariant spanning trees. -/
theorem upper_six (hV : Fintype.card V = 6) (G : SimpleGraph V)
    {x y w : V} (hx : x ∉ fixSet G) (hy : y ∉ fixSet G) (hw : w ∉ fixSet G)
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w) : tauInv G ≤ 15 := by
  classical
  obtain ⟨φ, hφ, h3⟩ := exists_moves_three (autGroup G) (not_mem_fixSet hx) (not_mem_fixSet hy)
    (not_mem_fixSet hw) hxy hxw hyw
  obtain ⟨k, q, hq, hpow, hsupp⟩ := exists_prime_pow h3
  set ψ := φ ^ k with hψdef
  have hψ : ψ ∈ autGroup G := (autGroup G).pow_mem hφ k
  by_cases hf : ∃ z, ψ z = z
  · obtain ⟨z, hz⟩ := hf
    obtain ⟨g, r, h1, h2, h4⟩ := upper_fixed hψ hz (by omega)
    rw [hV] at h1 h4
    refine h4.trans ?_
    have hg : g ≤ 2 := by omega
    have hr : r ≤ 1 := by
      have : ψ.support.card ≤ 5 := by omega
      omega
    interval_cases g <;> interval_cases r <;> omega
  · push Not at hf
    by_cases hq2 : q = 2
    · subst hq2
      let e0 : V ≃ Fin 6 := Fintype.equivFinOfCardEq hV
      let ψ' : Equiv.Perm (Fin 6) := (e0.symm.trans ψ).trans e0
      have hψ' : ∀ v, ψ' v = e0 (ψ (e0.symm v)) := fun _ => rfl
      have hpp : ∀ v, ψ (ψ v) = v := fun v => by
        have := congrArg (fun g : Equiv.Perm V => g v) hpow
        simpa [pow_two] using this
      obtain ⟨e, he⟩ := conj_inv6 (ψ := ψ') (by
          ext v : 1
          rw [pow_two, Equiv.Perm.mul_apply, hψ', hψ', e0.symm_apply_apply, hpp, e0.apply_symm_apply]; rfl)
        (fun v h => hf (e0.symm v) (by rw [hψ'] at h; exact (e0.symm_apply_eq.2 h.symm).symm))
      let E : V ≃ Fin 6 := e0.trans e
      let f : G ≃g G.comap E.symm := ⟨E, by intro a b; simp⟩
      refine (tauInv_le_of_iso f).trans (upper6_std ?_)
      intro a b
      have key : ∀ a, E.symm (inv6 a) = ψ (E.symm a) := by
        intro a
        rw [← he, E.symm_apply_eq]
        change e (ψ' (e.symm a)) = e (e0 (ψ (e0.symm (e.symm a))))
        rw [hψ']
      simp only [comap_adj, key]
      exact hψ _ _
    · -- if q is an odd prime there is no inverted edge
      have : invTrees G = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro T hT
        have hTi : InvUnder T ψ := hT.2.2 (isoOf hψ)
        obtain ⟨a, _, ha⟩ := exists_inverted hT.2.1 hTi hq hpow hf
        have hodd : q = 2 * (q/2) + 1 := by
          have := hq.eq_two_or_odd; omega
        have hit : ∀ m, (ψ ^ (2*m)) a = a := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [show 2*(m+1) = 2 + 2*m by ring, pow_add, Equiv.Perm.mul_apply, ih, pow_two, Equiv.Perm.mul_apply, ha]
        have h1 := congrArg (fun g : Equiv.Perm V => g a) hpow
        simp only [Equiv.Perm.one_apply] at h1
        rw [hodd, pow_succ', Equiv.Perm.mul_apply, hit] at h1
        exact hf a h1
      rw [tauInv, this, Set.ncard_empty]; omega

end

/-- An extremal graph on 6 vertices; its complement has edges 23, 14, 15, 34, 35, 45. -/
def ext6B (a b : Fin 6) : Bool := (a ≠ b) &&
  !(([(2,3),(1,4),(1,5),(3,4),(3,5),(4,5)] : List (Fin 6 × Fin 6)).any fun p => p = (a,b) || p = (b,a))
def ext6 : SimpleGraph (Fin 6) where
  Adj a b := ext6B a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

lemma ext6_aut : ∀ φ : Equiv.Perm (Fin 6), (∀ a b, (ext6B (φ a) (φ b) = true ↔ ext6B a b = true)) →
    φ = 1 ∨ φ = Equiv.swap 4 5 := by decide +kernel

def ext6P : Fin 16 → Fin 6 → Fin 6 :=
  ![![0,0,0,0,0,0], ![0,0,0,1,0,0], ![0,0,1,0,0,0], ![0,0,1,1,0,0], ![0,2,0,0,0,0], ![0,2,0,1,0,0], ![0,3,0,0,0,0], ![0,3,1,0,0,0], ![0,0,0,0,2,2], ![0,0,0,1,2,2], ![0,0,1,0,2,2], ![0,0,1,1,2,2], ![0,2,0,0,2,2], ![0,2,0,1,2,2], ![0,3,0,0,2,2], ![0,3,1,0,2,2]]

theorem ext6_ge : 16 ≤ tauInv ext6 := by
  refine tauInv_ge_of_family ext6 0 ?_ ext6P (by decide +kernel) (by decide +kernel) ?_ (by unfold ext6; decide +kernel) ?_
  · intro φ h
    rcases ext6_aut φ h with rfl | rfl
    · rfl
    · decide
  · intro i v
    refine ⟨5, ?_⟩
    revert i v; decide +kernel
  · intro φ h
    rcases ext6_aut φ h with rfl | rfl
    · intro i v; rfl
    · decide +kernel

lemma ext6_nontrivial : Nontrivial (ext6 ≃g ext6) := by
  have hs : InvUnder ext6 (Equiv.swap 4 5) := by unfold InvUnder ext6; decide +kernel
  refine ⟨isoOf hs, 1, fun e => ?_⟩
  have := congrArg (fun g : ext6 ≃g ext6 => g 4) e
  exact absurd this (by change ¬ (Equiv.swap (4 : Fin 6) 5 4 = 4); decide)

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem B**: for `n ≥ 6`, every maximizer has `|fix(G)| = n - 2` and `|Aut(G)| = 2`. -/
theorem conjecture_ge_six (hV : 6 ≤ Fintype.card V) {G : SimpleGraph V} (hG : IsMaximizer G) :
    (fixSet G).ncard = Fintype.card V - 2 ∧ Nat.card (G ≃g G) = 2 := by
  have : (fixSet G).ncard + 2 = Fintype.card V ∧ Nat.card (G ≃g G) = 2 := by
    rcases hV.eq_or_lt with h6 | h7
    · refine conclusion hG.2.1 ?_
      intro x y w hx hy hw hxy hxw hyw
      have h1 := upper_six h6.symm G hx hy hw hxy hxw hyw
      have h2 := ext6_ge
      have h3 := maximizer_ge (by rw [← h6]; simp) ext6 ext6_nontrivial (by omega) hG
      omega
    · exact conjecture_ge_seven h7 hG
  exact ⟨by omega, this.2⟩

/-- Maximizers exist (`n ≥ 2`), so Theorem B is not vacuous. -/
theorem maximizer_exists (hV : 2 ≤ Fintype.card V) : ∃ G : SimpleGraph V, IsMaximizer G := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  have hs : InvUnder (⊤ : SimpleGraph V) (Equiv.swap x y) := by
    intro a b; simp
  refine exists_maximizer (G₀ := ⊤) connected_top ⟨isoOf hs, 1, fun e => ?_⟩
  have := congrArg (fun g : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph V) => g x) e
  have h1 : (isoOf hs) x = y := Equiv.swap_apply_left x y
  simp only [h1] at this
  exact hxy this.symm

end

end InvTree

#print axioms InvTree.conjecture_ge_six
#print axioms InvTree.conjecture_false_five
#print axioms InvTree.maximizer_exists
