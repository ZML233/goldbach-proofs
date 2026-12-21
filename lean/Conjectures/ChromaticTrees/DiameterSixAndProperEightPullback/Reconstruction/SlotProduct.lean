module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.CoreStarCuts
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.StarBlocks
public import Mathlib.Algebra.Polynomial.BigOperators
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.CutsMixedModel
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.Cuts

section

public section


namespace DiameterSix
open Classical Finset Polynomial CoreStarCuts StarBlocks
open scoped Polynomial BigOperators
noncomputable section

abbrev StarRing := StarBlocks.Star
abbrev TauRing := Polynomial StarRing
abbrev singletonStar : StarRing := X
abbrev rho (m : ℕ) : StarRing := C (MvPolynomial.X m)


abbrev gradedSlot (q : ℕ) : TauRing :=
  if 2 ≤ q then C (slot (q-2)) * X else C singletonStar

@[simp] theorem gradedSlot_one : gradedSlot 1 = C singletonStar := rfl
@[simp] theorem gradedSlot_add_two (m : ℕ) : gradedSlot (m+2) = C (slot m) * X := by
  simp [gradedSlot]

theorem slot_succ (m : ℕ) : slot (m+1) = slot m * (singletonStar + rho m) :=
  prod_range_succ _ _

theorem slot_nonzero (m : ℕ) : slot m ≠ 0 := by
  induction m with
  | zero => simp [slot]
  | succ m ih =>
    rw [slot_succ]
    exact mul_ne_zero ih (Polynomial.X_add_C_ne_zero _)


theorem starBlock_degree (k l : ℕ) : (starBlock gradedSlot k l).natDegree ≤ 1 := by
  unfold starBlock
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hc : ((k-1).choose j : TauRing) * (-gradedSlot 1)^j =
      C (((k-1).choose j : StarRing) * (-singletonStar)^j) := by simp
  rw [hc]
  apply (natDegree_C_mul_le _ _).trans
  by_cases h : 2 ≤ k+l-j
  · simp only [gradedSlot, if_pos h]
    exact (natDegree_C_mul_le _ _).trans_eq natDegree_X
  · simp [gradedSlot, h]

@[simp] theorem starBlock_isolated :
    starBlock gradedSlot 1 0 = C singletonStar := by simp [starBlock]

@[simp] theorem starBlock_terminal (m : ℕ) :
    starBlock gradedSlot 1 (m+1) = C (slot m) * X := by
  simp [starBlock, show 1 + (m+1) = m+2 by omega]

theorem starBlock_with_root (m : ℕ) :
    starBlock gradedSlot 2 (m+1) = C (slot m * rho m) * X := by
  simp [starBlock, sum_range_succ, show 2 + (m+1) = m+1+2 by omega, add_comm 1 m, prod_range_succ, rho]
  ring


theorem starBlock_central {s k : ℕ} (hk : k ≤ s) :
    (starBlock gradedSlot (k+1) 0).coeff 1 = bareBlock s k := by
  simp only [starBlock, finsetSum_coeff, gradedSlot_one, Nat.add_sub_cancel,
    Nat.add_zero]
  have term (j : ℕ) :
      ((((k.choose j : TauRing) * (-C singletonStar)^j) * gradedSlot (k+1-j)).coeff 1) =
      if j < k then slot (k-1-j) * ((-singletonStar)^j * k.choose j) else 0 := by
    rw [show (k.choose j : TauRing) * (-C singletonStar)^j =
      C ((k.choose j : StarRing) * (-singletonStar)^j) by simp, coeff_C_mul]
    by_cases hj : j < k
    · simp [gradedSlot, show 2 ≤ k+1-j by omega, hj, show k+1-j-2 = k-1-j by omega]
      simp only [slot, coeff_zero_eq_eval_zero, eval_prod, eval_add, eval_C]
      ring
    · simp [gradedSlot, show ¬ 2 ≤ k+1-j by omega, hj]
  simp_rw [term]
  rw [sum_range_succ, if_neg (lt_irrefl _), add_zero]
  rw [sum_congr rfl (fun j hj => if_pos (mem_range.mp hj))]
  rw [bareBlock_binomial]
  have rev (j : ℕ) (hj : j ∈ range k) : k - (k-1-j+1) = j ∧ k-1-j+1 = k-j := by
    have := mem_range.mp hj
    omega
  calc
    _ = ∑ j ∈ range k, slot (k-1-j) *
        ((-singletonStar) ^ (k-(k-1-j+1)) * (k.choose (k-1-j+1) : StarRing)) := by
      apply sum_congr rfl
      intro j hj
      rw [(rev j hj).1,(rev j hj).2,Nat.choose_symm (Nat.le_of_lt (mem_range.mp hj))]
    _ = _ := by
      rw [sum_range_reflect (fun j => slot j * ((-singletonStar)^(k-(j+1)) * (k.choose (j+1) : StarRing))) k]
      exact sum_subset (range_mono hk) (by
        intro j _ hj
        simp only [mem_range, not_lt] at hj
        simp [Nat.choose_eq_zero_of_lt (show k < j+1 by omega)])

end
end DiameterSix
end
end

section

public section


namespace DiameterSix
open Classical Finset Polynomial StarBlocks CoreStarCuts Cuts
open scoped Polynomial BigOperators
noncomputable section

variable {D : Type*} [Fintype D]

abbrev cutTerm (m : D → ℕ) (k : ℕ) (Q : Finset D) : TauRing :=
  starBlock gradedSlot (k+Q.card) (∑ d ∈ Q, (m d+1)) *
    ∏ d ∈ Qᶜ, starBlock gradedSlot 1 (m d+1)

private theorem term_monomial (m : D → ℕ) (k : ℕ) (Q : Finset D) :
    cutTerm m k Q =
      C (∏ d ∈ Qᶜ, slot (m d)) * starBlock gradedSlot (k+Q.card) (∑ d ∈ Q, (m d+1)) *
        X^(Qᶜ.card) := by
  simp only [cutTerm, starBlock_terminal, prod_mul_distrib, prod_const, ← map_prod]
  ring

theorem term_bound (m : D → ℕ) (k : ℕ) (Q : Finset D) :
    (cutTerm m k Q).natDegree ≤ 1+Qᶜ.card := by
  rw [term_monomial]
  exact (natDegree_mul_le.trans (Nat.add_le_add
    ((natDegree_C_mul_le _ _).trans (starBlock_degree _ _)) (natDegree_X_pow_le _)))

theorem term_coeff (m : D → ℕ) (k r : ℕ) (Q : Finset D) :
    (cutTerm m k Q).coeff (r + Qᶜ.card) =
      (∏ d ∈ Qᶜ, slot (m d)) *
        (starBlock gradedSlot (k+Q.card) (∑ d ∈ Q, (m d+1))).coeff r := by
  rw [term_monomial, coeff_mul_X_pow, coeff_C_mul]


theorem central_cut_lower (m : D → ℕ) (k : ℕ) {Q : Finset D} (hn : Q.Nonempty) :
    (cutTerm m k Q).natDegree ≤ Fintype.card D := by
  have hc := Q.card_add_card_compl
  have hq := hn.card_pos
  exact (term_bound m k Q).trans (by omega)


theorem wing_cut_lower (m : D → ℕ) {Q : Finset D} (hQ : 2 ≤ Q.card) :
    (cutTerm m 1 Q).natDegree < Fintype.card D := by
  have hc := Q.card_add_card_compl
  exact (term_bound m 1 Q).trans_lt (by omega)

theorem central_fibre_degree (m : D → ℕ) (k : ℕ) :
    (fibreSum (k+1) m (starBlock gradedSlot)).natDegree ≤ Fintype.card D + 1 := by
  unfold fibreSum
  apply natDegree_sum_le_of_forall_le
  intro Q _
  exact (term_bound m (k+1) Q).trans (by have := Q.card_add_card_compl; omega)

theorem central_fibre_coeff (m : D → ℕ) {s k : ℕ} (hk : k ≤ s) :
    (fibreSum (k+1) m (starBlock gradedSlot)).coeff (Fintype.card D + 1) =
      (∏ d, slot (m d)) * bareBlock s k := by
  change (∑ Q : Finset D, cutTerm m (k+1) Q).coeff _ = _
  rw [finsetSum_coeff, sum_eq_single (∅ : Finset D)]
  · simpa only [card_empty, compl_empty, sum_empty, card_univ, Nat.add_zero, Nat.add_comm 1,
      starBlock_central (s := s) hk] using term_coeff m (k+1) 1 ∅
  · intro Q _ hQ
    exact coeff_eq_zero_of_natDegree_lt ((central_cut_lower m (k+1) (nonempty_iff_ne_empty.mpr hQ)).trans_lt (Nat.lt_succ_self _))
  · simp

theorem isolated_term (m : D → ℕ) :
    cutTerm m 1 ∅ = C ((∏ d, slot (m d)) * singletonStar) * X ^ (Fintype.card D) := by
  rw [term_monomial]
  simp

theorem wing_fibre_degree (m : D → ℕ) :
    (fibreSum 1 m (starBlock gradedSlot)).natDegree ≤ Fintype.card D := by
  unfold fibreSum
  apply natDegree_sum_le_of_forall_le
  intro Q _
  by_cases hQ : Q = ∅
  · subst Q
    change (cutTerm m 1 ∅).natDegree ≤ _
    rw [isolated_term]
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
  · exact central_cut_lower m 1 (nonempty_iff_ne_empty.mpr hQ)

theorem wing_fibre_coeff (m : D → ℕ) :
    (fibreSum 1 m (starBlock gradedSlot)).coeff (Fintype.card D) =
      (∏ d, slot (m d)) * (singletonStar + ∑ d, rho (m d)) := by
  let n := Fintype.card D
  let Z := ∏ d, slot (m d)
  let value := fun Q : Finset D => (cutTerm m 1 Q).coeff n
  have empty : value ∅ = Z * singletonStar := by
    change (cutTerm m 1 ∅).coeff (Fintype.card D) = _
    rw [isolated_term]
    simpa only [Nat.zero_add,coeff_C_zero] using coeff_mul_X_pow (C (Z * singletonStar)) n 0
  have single (d : D) : value {d} = Z * rho (m d) := by
    have hc : n = 1 + ({d} : Finset D)ᶜ.card := by
      simpa [n] using ({d} : Finset D).card_add_card_compl.symm
    have hp : slot (m d) * (∏ a ∈ ({d} : Finset D)ᶜ, slot (m a)) = Z := by
      simpa [Z] using ({d} : Finset D).prod_mul_prod_compl (fun a => slot (m a))
    dsimp only [value]
    rw [hc, term_coeff]
    simp only [card_singleton, sum_singleton, Nat.one_add, starBlock_with_root, coeff_mul_X,
      coeff_C_zero]
    rw [← hp]
    ring
  let singles := (univ : Finset D).image (fun d => ({d} : Finset D))
  have skip : ∀ Q ∈ (univ : Finset (Finset D)), Q ∉ insert ∅ singles → value Q = 0 := by
    intro Q _ hQ
    have hn : 2 ≤ Q.card := by
      by_cases two : 2 ≤ Q.card
      · exact two
      exfalso
      rcases (show Q.card = 0 ∨ Q.card = 1 by omega) with h | h
      · exact hQ (by simp [card_eq_zero.mp h])
      · obtain ⟨d,rfl⟩ := card_eq_one.mp h
        exact hQ (mem_insert_of_mem (mem_image.mpr ⟨d, mem_univ _, rfl⟩))
    exact coeff_eq_zero_of_natDegree_lt (wing_cut_lower m hn)
  change (∑ Q : Finset D, cutTerm m 1 Q).coeff n = _
  rw [finsetSum_coeff]
  change (∑ Q, value Q) = _
  rw [← sum_subset (subset_univ (insert ∅ singles)) skip,
    sum_insert (by simp [singles]), empty, sum_image]
  · simp_rw [single]
    rw [mul_add, mul_sum]
  · exact fun _ _ _ _ h => singleton_inj.mp h

end
end DiameterSix
end
end

section

public section


namespace DiameterSix
open Classical Finset Polynomial StarBlocks CoreStarCuts Cuts
open scoped Polynomial BigOperators
noncomputable section
variable {I D : Type*} [Fintype I] [Fintype D]

abbrev siteFamily [DecidableEq I] (site : D → Option I) (m : D → ℕ) (i : I) : Multiset ℕ :=
  univ.val.map fun d : {d // site d = some i} => m d.val

theorem coeff_prod_bounds {A R : Type*} [CommSemiring R] (U : Finset A)
    (f : A → Polynomial R) (n : A → ℕ) (h : ∀ i ∈ U, (f i).natDegree ≤ n i) :
    (∏ i ∈ U, f i).coeff (∑ i ∈ U, n i) = ∏ i ∈ U, (f i).coeff (n i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    rw [prod_insert ha, sum_insert ha, prod_insert ha, coeff_mul_add_eq_of_natDegree_le,
      ih (fun i hi => h i (mem_insert_of_mem hi))]
    · exact h a (mem_insert_self _ _)
    · exact (natDegree_prod_le ..).trans (sum_le_sum fun i hi => h i (mem_insert_of_mem hi))

omit [Fintype I] in
theorem group_some_iff (J : Finset I) (i : {i : I // i ∉ J}) (v : Option I) :
    group J v = some i ↔ v = some i.val := by
  cases v with
  | none => simp [group]
  | some a =>
    by_cases h : a ∈ J
    · simp [group, h]
      rintro rfl
      exact i.property h
    · simp [group, h, Subtype.ext_iff]

private def outsideEquiv (site : D → Option I) (J : Finset I) (i : {i : I // i ∉ J}) :
    Fibre site J (some i) ≃ {d : D // site d = some i.val} :=
  Equiv.subtypeEquivRight fun d => group_some_iff J i (site d)

omit [Fintype I] in
theorem outside_sum [DecidableEq I] (site : D → Option I) (m : D → ℕ) (J : Finset I)
    (i : {i : I // i ∉ J}) :
    (∑ d : Fibre site J (some i), rho (m d.val)) =
      C (((siteFamily site m i.val).map MvPolynomial.X).sum) := by
  rw [show C (((siteFamily site m i.val).map MvPolynomial.X).sum) =
    ∑ d : {d // site d = some i.val}, rho (m d.val) by
      simp only [siteFamily, Finset.sum, map_multiset_sum, Multiset.map_map, Function.comp_def, rho]]
  exact (outsideEquiv site J i).sum_comp (fun d => rho (m d.val))

private theorem fixed_trunk_coeff {b : ℕ} (site : D → Option (Fin b)) (m : D → ℕ)
    (J : Finset (Fin b)) :
    (∏ w : Cuts.Group J, fibreSum (base J w) (fun d : Fibre site J w => m d.val)
      (starBlock gradedSlot)).coeff (Fintype.card D + 1) =
      (∏ d, slot (m d)) * (bareBlock b J.card *
        ∏ i ∈ Jᶜ, (singletonStar + C (((siteFamily site m i).map MvPolynomial.X).sum))) := by
  let n := fun w : Cuts.Group J => Fintype.card (Fibre site J w) + if w = none then 1 else 0
  let f := fun w : Cuts.Group J => fibreSum (base J w) (fun d : Fibre site J w => m d.val) (starBlock gradedSlot)
  let Z := fun w : Cuts.Group J => ∏ d : Fibre site J w, slot (m d.val)
  let g : Cuts.Group J → StarRing
    | none => bareBlock b J.card
    | some i => singletonStar + C (((siteFamily site m i.val).map MvPolynomial.X).sum)
  have ns : ∑ w, n w = Fintype.card D + 1 := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (termSite site J))
    rw [Fintype.card_sigma] at h
    simp [n, sum_add_distrib,h]
  have bound (w) : (f w).natDegree ≤ n w := by
    cases w with
    | none => simpa [f, n, base] using central_fibre_degree (fun d : Fibre site J none => m d.val) J.card
    | some i => simpa [f, n, base] using wing_fibre_degree (fun d : Fibre site J (some i) => m d.val)
  have at_top (w) : (f w).coeff (n w) = Z w * g w := by
    cases w with
    | none =>
      have hk : J.card ≤ b := by simpa using J.card_le_univ
      simpa [f, n, base, Z,g] using central_fibre_coeff (fun d : Fibre site J none => m d.val) hk
    | some i =>
      have hwing := wing_fibre_coeff (fun d : Fibre site J (some i) => m d.val)
      rw [outside_sum site m J i] at hwing
      simpa [f, n, base, Z, g] using hwing
  have zp : ∏ w, Z w = ∏ d, slot (m d) := by
    change (∏ w, ∏ d : Fibre site J w, slot (m d.val)) = _
    rw [← Fintype.prod_sigma (fun d : Σ w, Fibre site J w => slot (m d.2.val))]
    exact (Equiv.sigmaFiberEquiv (termSite site J)).prod_comp (fun d => slot (m d))
  have gp : ∏ w, g w = bareBlock b J.card *
      ∏ i ∈ Jᶜ, (singletonStar + C (((siteFamily site m i).map MvPolynomial.X).sum)) := by
    rw [Fintype.prod_option]
    apply congrArg (bareBlock b J.card * ·)
    exact (prod_subtype (p := fun i => i ∉ J) Jᶜ (fun i => mem_compl)
      (fun i => singletonStar + C (((siteFamily site m i).map MvPolynomial.X).sum))).symm
  change (∏ w, f w).coeff _ = _
  rw [← ns, coeff_prod_bounds _ _ _ (fun w _ => bound w)]
  simp only [at_top, prod_mul_distrib, zp, gp]


theorem grouped_top {b : ℕ} (site : D → Option (Fin b)) (m : D → ℕ) :
    (∑ J : Finset (Fin b), ∏ w : Cuts.Group J,
      fibreSum (base J w) (fun d : Fibre site J w => m d.val) (starBlock gradedSlot)).coeff
        (Fintype.card D+1) =
      (∏ d, slot (m d)) * classifiedTop (siteFamily site m) := by
  rw [finsetSum_coeff, classifiedTop, mul_sum]
  exact sum_congr rfl fun J _ => fixed_trunk_coeff site m J

end
end DiameterSix
end
end

section

public section

namespace DiameterSix
open Classical Finset SimpleGraph Graph CoreStarCuts StarBlocks
noncomputable section
variable {D L : Type*} [Fintype D] [Fintype L]


theorem model_top {b : ℕ} (site : D → Option (Fin b)) (q : L → D) (m : D → ℕ)
    (hm : ∀ d, (univ.filter fun l => q l = d).card = m d + 1) :
    (coreSum (Cuts.core site) (fun l => Sum.inr (q l)) (starBlock gradedSlot)).coeff
      (Fintype.card D+1) = (∏ d, slot (m d)) * classifiedTop (siteFamily site m) := by
  have actual := Cuts.coreSum_groups site q m hm (starBlock gradedSlot)
  refine (congrArg (fun P : TauRing => P.coeff (Fintype.card D+1)) actual).trans ?_
  refine Eq.trans (congrArg (fun P : TauRing => P.coeff (Fintype.card D+1)) ?_) (grouped_top site m)
  apply sum_congr _ (fun J _ => ?_)
  · ext
    simp
  · apply prod_congr _ (fun w _ => ?_)
    · ext
      simp
    · unfold Cuts.fibreSum
      apply sum_congr _ (fun Q _ => ?_)
      · ext
        simp
      · apply congrArg₂ (· * ·)
        · rfl
        · apply prod_congr _ (fun _ _ => rfl)
          ext d
          simp only [mem_compl]

end
end DiameterSix
end
end

section

public section

namespace DiameterSix
open StarBlocks
noncomputable section


theorem common_slot_product_ne_zero (K : Multiset ℕ) : (K.map slot).prod ≠ 0 := by
  intro hz
  obtain ⟨m,_,h⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
  exact slot_nonzero m h

end
end DiameterSix
end
end
