import Conjectures.BenGreen.BinaryStepCount.Pack042
import Conjectures.BenGreen.BinaryStepCount.Pack073

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/TernaryUnitPhaseWitness.lean
section
open scoped BigOperators
namespace Green17
open Classical

def hasWordUnitPhaseOverlap {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (δ : ℝ) : Prop :=
  ∃ q : I → S → ℂ, (∀ i x, ‖q i x‖ = 1) ∧
    δ ≤ ‖finiteWeightedInner (fun z : I → S => ∏ i, w i (z i)) f (wordProductTest q)‖

private theorem phaseProductTest_conj {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ) :
    phaseProductTest (fun x => ((∏ i, w i (x i) : ℝ) : ℂ)*f x) (fun i a => star (P i a)) =
      finiteWeightedInner (fun z : I → S => ∏ i, w i (z i)) f (wordProductTest P) := by
  simp only [phaseProductTest,finiteWeightedInner,wordProductTest,star_prod,mul_assoc]

theorem hasWordUnitPhaseOverlap_of_productOverlap {I S : Type*} [Fintype I]
    [DecidableEq I] [Fintype S] (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (d : ℝ) (hd : 0 < d) (h : hasWordProductOverlap w f d) :
    hasWordUnitPhaseOverlap w f (gaussianProductUpgradeBound (min d 1)) := by
  obtain ⟨P,hP,hPcor⟩ := h
  have hF4 : ∑ x : I → S, (∏ i, w i (x i)) * ‖f x‖^4 ≤ 1 := by
    calc
      _ ≤ ∑ x : I → S, ∏ i, w i (x i) := by
        apply Finset.sum_le_sum
        intro x _
        exact mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => hw i (x i))
          (pow_le_one₀ (norm_nonneg _) (hf x))
      _ = _ := wordProductMass_total w hw1
  obtain ⟨q,hq,hqcor⟩ := gaussianUnitProductUpgrade w f (fun i a => star (P i a))
    (min d 1) (lt_min hd zero_lt_one) (min_le_right _ _) hw hw1 hF4
    (fun i => by simpa only [norm_star] using (hP i).le)
    ((min_le_left _ _).trans (by simpa only [phaseProductTest_conj] using hPcor))
  refine ⟨fun i a => star (q i a), fun i a => by rw [norm_star,hq],?_⟩
  rw [← phaseProductTest_conj]
  simpa only [star_star] using hqcor

 
theorem ternary_correlation_unitPhaseWitness_of_swapInverse
    (hinv : ∀ q : ℝ, 0 < q → SwapBandInverse q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ l d μ : ℝ, 0 < l ∧ l < 1 ∧ 0 < d ∧ 0 < μ ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (f g h : (I → Sym3) → ℂ),
        (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
        ε ≤ ‖tensorCorr ternaryBaseMass g f h‖ →
        μ ≤ ∑ b : BernoulliRestriction I Sym3,
          if hasWordUnitPhaseOverlap symUniform (maskSlice (fun i => b.1 i = true) f b.2) d
          then bernoulliRestrictionMass l symUniform b else 0 := by
  obtain ⟨l,d,μ,hl,hl1,hd,hμ,H⟩ := ternary_correlation_productWitness_of_swapInverse hinv ε hε
  refine ⟨l,gaussianProductUpgradeBound (min d 1),μ,hl,hl1,
    gaussianProductUpgradeBound_pos (lt_min hd zero_lt_one),hμ,?_⟩
  intro I _ _ f g h hf hg hh hcor
  apply (H f g h hf hg hh hcor).trans
  apply Finset.sum_le_sum
  intro b _
  by_cases hx : hasWordProductOverlap symUniform (maskSlice (fun i => b.1 i = true) f b.2) d
  · have hu : hasWordUnitPhaseOverlap symUniform (maskSlice (fun i => b.1 i = true) f b.2)
        (gaussianProductUpgradeBound (min d 1)) :=
      hasWordUnitPhaseOverlap_of_productOverlap symUniform _
        symUniform_nonneg (fun _ => by simp [symUniform,Sym3]) (fun _ => hf _) d hd hx
    rw [ite_eq_left hx,ite_eq_left hu]
  · rw [ite_eq_right hx]
    split
    · exact bernoulliRestrictionMass_nonneg l hl.le hl1.le symUniform symUniform_nonneg b
    · rfl

end Green17
end

-- Green17/PhaseRestrictionPersistence.lean
section
open scoped BigOperators
namespace Green17
open Classical

 
noncomputable def phaseFreezeScore {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (a : {i : I // i ∉ m} → S) : ℝ :=
  ‖finiteWeightedInner (maskWeight m w) (freezeOutside m f a)
    (wordProductTest (fun i : ↥m => P i.val))‖

theorem phaseFreezeScore_sum_ge_overlap {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (hP : ∀ i a, ‖P i a‖ = 1) :
    ‖finiteWeightedInner (fun x : I → S => ∏ i, w i (x i)) f (wordProductTest P)‖ ≤
       ∑ a : {i : I // i ∉ m} → S, outsideWeight m w a * phaseFreezeScore m w f P a := by
  let A := {i : I // i ∉ m} → S
  let X := ↥m → S
  let U : A → ℝ := outsideWeight m w
  let W : X → ℝ := maskWeight m w
  let G (a : A) (x : X) := freezeOutside m f a x
  let L : A → ℂ := wordProductTest (fun i : {i : I // i ∉ m} => P i.val)
  let Q : X → ℂ := wordProductTest (fun i : ↥m => P i.val)
  have hsplit (x : I → S) :
      wordProductTest P x = L (maskWords m x).2 * Q (maskWords m x).1 := by
    have H := Fintype.prod_subtype_mul_prod_subtype (· ∈ m) (fun i => P i (x i))
    simp only [L,Q,wordProductTest,maskWords,Equiv.coe_fn_mk]
    rw [mul_comm]
    convert H.symm using 2
    exact Finset.prod_congr (Finset.ext fun i => by simp) (fun i _ => rfl)
  have hcor : finiteWeightedInner (fun x : I → S => ∏ i, w i (x i)) f (wordProductTest P) =
      finiteWeightedInner (fun z : A × X => U z.1 * W z.2)
        (fun z => G z.1 z.2) (fun z => L z.1 * Q z.2) := by
    unfold finiteWeightedInner
    apply Fintype.sum_equiv ((maskWords m).trans (Equiv.prodComm _ _))
    intro x
    change _ = ((U (maskWords m x).2 * W (maskWords m x).1 : ℝ):ℂ) *
      (f ((maskWords m).symm ((maskWords m x).1,(maskWords m x).2)) *
        star (L (maskWords m x).2 * Q (maskWords m x).1))
    rw [hsplit,mul_comm (U _)]
    change _ = ((maskWeight m w ((maskWords m x).1) *
      outsideWeight m w ((maskWords m x).2) : ℝ):ℂ) * _
    rw [show maskWeight m w ((maskWords m x).1) * outsideWeight m w ((maskWords m x).2) =
      ∏ i, w i (x i) from maskWords_product_weight m w x]
    rw [Prod.eta,Equiv.symm_apply_apply]
  rw [hcor,finiteWeightedInner_rect_right U W G L Q]
  unfold finiteWeightedInner
  refine (norm_sum_le _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro a _
  have hU : 0 ≤ U a := Finset.prod_nonneg fun _ _ => hw _ _
  have hL : ‖L a‖ = 1 := by simp [L,wordProductTest,norm_prod,hP]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hU,norm_star,hL,mul_one]
  rfl

theorem phaseFreezeScore_le_one {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hP : ∀ i a, ‖P i a‖ = 1)
    (a : {i : I // i ∉ m} → S) : phaseFreezeScore m w f P a ≤ 1 := by
  unfold phaseFreezeScore finiteWeightedInner
  refine (norm_sum_le _ _).trans ?_
  have hmass : ∑ x : ↥m → S, maskWeight m w x = 1 :=
    wordProductMass_total (fun i : ↥m => w i.val) (fun i => hw1 i.val)
  rw [← hmass]
  apply Finset.sum_le_sum
  intro x _
  have hw' : 0 ≤ maskWeight m w x := Finset.prod_nonneg fun i _ => hw i.val (x i)
  have hp : ‖wordProductTest (fun i : ↥m => P i.val) x‖ = 1 := by
    simp [wordProductTest,norm_prod,hP]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw',norm_star,hp,mul_one]
  exact mul_le_of_le_one_right hw' (hf _)

 
theorem fixedMask_phaseOverlap_persistence {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (ε : ℝ) (hε : 0 ≤ ε) (hw : ∀ i a, 0 ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hP : ∀ i a, ‖P i a‖ = 1)
    (hcor : ε ≤ ‖finiteWeightedInner (fun x : I → S => ∏ i, w i (x i)) f (wordProductTest P)‖) :
    ε/2 ≤ ∑ a : {i : I // i ∉ m} → S,
      if ε/2 ≤ phaseFreezeScore m w f P a then outsideWeight m w a else 0 := by
  have H := finite_mass_ge_of_mean_ge (outsideWeight m w) (phaseFreezeScore m w f P)
    (t := ε/2) (M := 1) (d := ε/2)
    (fun a => Finset.prod_nonneg fun i _ => hw i.val (a i))
    (wordProductMass_total (fun i : {i : I // i ∉ m} => w i.val) (fun i => hw1 i.val))
    (by positivity) (by norm_num) (phaseFreezeScore_le_one m w f P hw hw1 hf hP)
    (by rw [show ε/2+ε/2=ε by ring]; exact hcor.trans (phaseFreezeScore_sum_ge_overlap m w f P hw hP))
  simpa only [div_one] using H

 
theorem randomMask_phaseOverlap_persistence {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (ε : ℝ) (hε : 0 ≤ ε) (hw : ∀ i a, 0 ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hP : ∀ i a, ‖P i a‖ = 1)
    (hcor : ε ≤ ‖finiteWeightedInner (fun x : I → S => ∏ i, w i (x i)) f (wordProductTest P)‖) :
    ε/2 ≤ ∑ m : Finset I, mixtureMaskMass p m *
      ∑ a : {i : I // i ∉ m} → S,
        if ε/2 ≤ phaseFreezeScore m w f P a then outsideWeight m w a else 0 := by
  calc
    _ = ∑ m : Finset I, mixtureMaskMass p m * (ε/2) := by
      rw [← Finset.sum_mul,mixtureMaskMass_total,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
      (fixedMask_phaseOverlap_persistence m w f P ε hε hw hw1 hf hP hcor)
      (mixtureMaskMass_nonneg p hp hp1 m)

end Green17
end

-- Green17/PhaseLocalShortlist.lean
section
open scoped BigOperators
namespace Green17
open Classical

abbrev UnitPhaseWord (I S : Type*) := {P : I → S → ℂ // ∀ i a, ‖P i a‖ = 1}

theorem phase_canonical_distance_le_of_overlap {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (η δ : ℝ) (σ : S) (w : I → S → ℝ) (P Q : UnitPhaseWord I S)
    (hη : 0 < η) (hδ : 0 < δ) (hw : ∀ i a, η ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1)
    (h : δ ≤ ‖finiteWeightedInner (fun x : I → S => ∏ i, w i (x i))
      (wordProductTest P.val) (wordProductTest Q.val)‖) :
    canonicalPhaseDistanceSq σ P.val Q.val ≤ -Real.log δ / (η^2/4) := by
  have hh := phaseProductOverlap_le_exp_canonicalDistanceSq η σ w P.val Q.val
    hη.le hw hw1 P.property Q.property
  have H : δ ≤ Real.exp (-(η^2/4)*canonicalPhaseDistanceSq σ P.val Q.val) := h.trans hh
  have H' := Real.log_le_log hδ H
  rw [Real.log_exp] at H'
  apply (le_div_iff₀ (by positivity : 0 < η^2/4)).2
  linarith

theorem exists_local_phase_shortlist {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (η ε δ : ℝ) (σ : S) (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hη : 0 < η) (hε : 0 < ε) (hδ : 0 < δ) (hgap : δ < ε^2)
    (hw : ∀ i a, η ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1) (hf : ∀ x, ‖f x‖ ≤ 1) :
    let μ (x : I → S) := ∏ i, w i (x i)
    let cor (Q : UnitPhaseWord I S) := ‖finiteWeightedInner μ f (wordProductTest Q.val)‖
    ∃ L : Finset (UnitPhaseWord I S), (L.card : ℝ) ≤ 1/(ε^2-δ) ∧
      (∀ Q ∈ L, ε ≤ cor Q) ∧
      (∀ P, ε ≤ cor P → ∃ Q ∈ L, canonicalPhaseDistanceSq σ P.val Q.val ≤ -Real.log δ/(η^2/4)) := by
  let μ (x : I → S) := ∏ i, w i (x i)
  have hμ (x : I → S) : 0 ≤ μ x := Finset.prod_nonneg fun i _ => hη.le.trans (hw i (x i))
  have hμ1 : ∑ x, μ x = 1 := wordProductMass_total w hw1
  have hf' : ∑ x, μ x * ‖f x‖^2 ≤ 1 := by
    rw [← hμ1]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hμ x)
      (pow_le_one₀ (norm_nonneg _) (hf x))
  have hu (Q : UnitPhaseWord I S) :
      finiteWeightedInner μ (wordProductTest Q.val) (wordProductTest Q.val) = 1 := by
    rw [finiteWeightedInner_self]
    have hn (x : I → S) : ‖wordProductTest Q.val x‖ = 1 := by
      simp [wordProductTest,norm_prod,Q.property]
    simp only [hn,one_pow,mul_one,hμ1,Complex.ofReal_one]
  obtain ⟨L,hL,hLc,hcov⟩ := weightedCorrelatedShortList μ f
    (fun P : UnitPhaseWord I S => wordProductTest P.val) ε δ hμ hf' hε hδ.le hgap hu
  refine ⟨L,hL,hLc,?_⟩
  intro P hP
  obtain ⟨Q,hQ,ho⟩ := hcov P hP
  exact ⟨Q,hQ,phase_canonical_distance_le_of_overlap η δ σ w P Q hη hδ hw hw1 ho⟩

end Green17
end

-- Green17/PhaseWitnessNested.lean
section
open scoped BigOperators
namespace Green17
open Classical
variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]

noncomputable def phaseSliceScore (p : I → Prop) [DecidablePred p]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (a : {i : I // ¬p i} → S) : ℝ :=
  ‖finiteWeightedInner (fun x : {i : I // p i} → S => ∏ i, w i.val (x i))
    (maskSlice p f a) (wordProductTest (fun i : {i : I // p i} => P i.val))‖

omit [Fintype I] [Fintype S] in
theorem maskSlice_finite_eq (m : Finset I) (f : (I → S) → ℂ)
    (z : {i : I // i ∉ m} → S) :
    maskSlice (fun i => i ∈ m) f z = freezeOutside m f z := by
  funext x
  rfl

theorem phaseSliceScore_finite_eq (m : Finset I) (w : I → S → ℝ)
    (f : (I → S) → ℂ) (P : I → S → ℂ) (z : {i : I // i ∉ m} → S) :
    phaseSliceScore (fun i => i ∈ m) w f P z = phaseFreezeScore m w f P z := by
  unfold phaseSliceScore phaseFreezeScore
  rw [maskSlice_finite_eq]
  have he : Subtype.fintype (fun i : I => i ∈ m) = Finset.Subtype.fintype m := Subsingleton.elim _ _
  rw [he]
  unfold maskWeight
  rfl

theorem reindex_nested_phase_slice (p q : I → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ i, q i → p i) (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (a : {i : I // ¬p i} → S) (b : {i : {j // p j} // ¬q i.val} → S) :
    phaseSliceScore (fun i : {i // p i} => q i.val) (fun i => w i.val)
      (maskSlice p f a) (fun i => P i.val) b =
    phaseSliceScore q w f P (maskComposeOutside p q a b) := by
  unfold phaseSliceScore
  congr 1
  unfold finiteWeightedInner
  let E := maskKeepEquiv p q hpq
  refine Fintype.sum_equiv (wordReindex E) _ _ ?_
  intro x
  have hx := maskSlice_nested p q hpq f a b (wordReindex E x)
  change maskSlice (fun i : {j // p j} => q i.val) (maskSlice p f a) b
    ((wordReindex E).symm (wordReindex E x)) = _ at hx
  rw [Equiv.symm_apply_apply] at hx
  rw [hx]
  have hw : (∏ i, w i.val.val (x i)) =
      ∏ i : {i // q i}, w i.val (wordReindex E x i) := by
    symm
    refine Fintype.prod_equiv E.symm _ _ ?_
    intro i
    rfl
  have hP : wordProductTest (fun i : {i : {j // p j} // q i.val} => P i.val.val) x =
      wordProductTest (fun i : {i // q i} => P i.val) (wordReindex E x) := by
    unfold wordProductTest
    symm
    refine Fintype.prod_equiv E.symm _ _ ?_
    intro i
    rfl
  dsimp only
  rw [hw,hP]

theorem phaseSliceScore_congr_restrict (p q : I → Prop)
    [dp : DecidablePred p] [dq : DecidablePred q]
    (he : ∀ i, p i ↔ q i) (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (a : {i : I // ¬p i} → S) :
    phaseSliceScore p w f P a = phaseSliceScore q w f P
      (wordReindex (Equiv.subtypeEquivRight (fun i => not_congr (he i))) a) := by
  have heq : p = q := funext fun i => propext (he i)
  subst q
  have hd : dq = dp := Subsingleton.elim _ _
  subst dq
  rfl

 
theorem nested_phase_persistence (m k : Finset I) (hkm : k ⊆ m)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (a : {i : I // i ∉ m} → S) (ε : ℝ)
    (hε : 0 ≤ ε) (hw : ∀ i v, 0 ≤ w i v) (hw1 : ∀ i, ∑ v, w i v = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hP : ∀ i v, ‖P i v‖ = 1)
    (hcor : ε ≤ phaseSliceScore (fun i => i ∈ m) w f P a) :
    letI : Fintype ↥m := Subtype.fintype (fun i : I => i ∈ m)
    ε/2 ≤ ∑ b : {i : ↥m // i.val ∉ k} → S,
      if ε/2 ≤ phaseSliceScore (fun i => i ∈ k) w f P
        (maskComposeOutside (fun i => i ∈ m) (fun i => i ∈ k) a b)
      then ∏ i, w i.val.val (b i) else 0 := by
  let A := ↥m
  let : Fintype A := Subtype.fintype (fun i : I => i ∈ m)
  let k' : Finset A := Finset.univ.filter (fun i => i.val ∈ k)
  have hcor' : ε ≤ ‖finiteWeightedInner (fun x : A → S => ∏ i, w i.val (x i))
      (maskSlice (fun i => i ∈ m) f a) (wordProductTest (fun i : A => P i.val))‖ := by
    unfold phaseSliceScore at hcor
    exact hcor
  have hh := fixedMask_phaseOverlap_persistence k' (fun i : A => w i.val)
    (maskSlice (fun i => i ∈ m) f a) (fun i : A => P i.val) ε hε
    (fun i => hw i.val) (fun i => hw1 i.val) (fun x => hf _) (fun i => hP i.val) hcor'
  let hk (i : A) : i.val ∈ k ↔ i ∈ k' := by simp [k']
  let e : {i : A // i.val ∉ k} ≃ {i : A // i ∉ k'} :=
    Equiv.subtypeEquivRight (fun i => not_congr (hk i))
  apply hh.trans_eq
  refine Fintype.sum_equiv (wordReindex e).symm _ _ ?_
  intro b
  let b' := (wordReindex e).symm b
  have hb (i : {i : A // i.val ∉ k}) : b (e i) = b' i := rfl
  have hμ : outsideWeight k' (fun i : A => w i.val) b = ∏ i, w i.val.val (b' i) := by
    unfold outsideWeight
    exact Fintype.prod_equiv e.symm _ _ (fun i => rfl)
  have hn := reindex_nested_phase_slice (fun i => i ∈ m) (fun i => i ∈ k)
    (fun _ h => hkm h) w f P a b'
  have he := phaseSliceScore_congr_restrict (fun i : A => i.val ∈ k) (fun i : A => i ∈ k') hk
    (fun i : A => w i.val) (maskSlice (fun i => i ∈ m) f a) (fun i : A => P i.val) b'
  change _ = phaseSliceScore (fun i : A => i ∈ k') (fun i => w i.val)
    (maskSlice (fun i => i ∈ m) f a) (fun i => P i.val) (wordReindex e b') at he
  rw [show wordReindex e b' = b from (wordReindex e).apply_symm_apply b,
    phaseSliceScore_finite_eq] at he
  have he' : phaseFreezeScore k' (fun i : A => w i.val) (maskSlice (fun i => i ∈ m) f a)
    (fun i : A => P i.val) b = phaseSliceScore (fun i => i ∈ k) w f P
      (maskComposeOutside (fun i => i ∈ m) (fun i => i ∈ k) a b') := he.symm.trans hn
  by_cases h : ε/2 ≤ phaseSliceScore (fun i => i ∈ k) w f P
      (maskComposeOutside (fun i => i ∈ m) (fun i => i ∈ k) a b')
  · have h' := he'.symm ▸ h
    rw [ite_eq_left h',ite_eq_left h]
    exact hμ
  · have h' := he'.symm ▸ h
    rw [ite_eq_right h',ite_eq_right h]

end Green17
end

-- Green17/PhaseWitnessMass.lean
section
open scoped BigOperators
namespace Green17
open Classical
variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]

noncomputable def maskedPhaseDistance (m : Finset I) (σ : S)
    (P Q : I → S → ℂ) : ℝ :=
  ∑ i ∈ m, ∑ s, ‖canonicalPhase σ (P i) s-canonicalPhase σ (Q i) s‖^2

theorem maskedPhaseDistance_mono {m k : Finset I} (h : k ⊆ m) (σ : S) (P Q : I → S → ℂ) :
    maskedPhaseDistance k σ P Q ≤ maskedPhaseDistance m σ P Q :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

noncomputable def frequentPhaseMass (m : Finset I) (σ : S)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ) (ε K : ℝ) : ℝ :=
  ∑ a : {i : I // i ∉ m} → S,
    if ∃ Q : UnitPhaseWord I S, ε ≤ phaseSliceScore (fun i => i ∈ m) w f Q.val a ∧
      maskedPhaseDistance m σ P Q.val ≤ K then ∏ i, w i.val (a i) else 0

set_option maxHeartbeats 800000 in
theorem frequentPhaseMass_child (m k : Finset I) (hk : k ⊆ m) (σ : S)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ) (ε K : ℝ)
    (hε : 0 ≤ ε) (hw : ∀ i s, 0 ≤ w i s) (hw1 : ∀ i, ∑ s, w i s = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    frequentPhaseMass m σ w f P ε K * (ε/2) ≤ frequentPhaseMass k σ w f P (ε/2) K := by
  let A := {i : I // i ∉ m} → S
  let M := {j : I // j ∈ m}
  let : Fintype M := Subtype.fintype (fun i : I => i ∈ m)
  let B := {i : M // i.val ∉ k} → S
  let Z := {i : I // i ∉ k} → S
  let Pa (a : A) := ∃ Q : UnitPhaseWord I S,
    ε ≤ phaseSliceScore (fun i => i ∈ m) w f Q.val a ∧ maskedPhaseDistance m σ P Q.val ≤ K
  let Pc (z : Z) := ∃ Q : UnitPhaseWord I S,
    ε/2 ≤ phaseSliceScore (fun i => i ∈ k) w f Q.val z ∧ maskedPhaseDistance k σ P Q.val ≤ K
  let c (a : A) (b : B) := maskComposeOutside (fun i => i ∈ m) (fun i => i ∈ k) a b
  let μ (a : A) := ∏ i, w i.val (a i)
  let ν (b : B) := ∏ i, w i.val.val (b i)
  have hμ (a : A) : 0 ≤ μ a := Finset.prod_nonneg fun i _ => hw i.val (a i)
  have hν (b : B) : 0 ≤ ν b := Finset.prod_nonneg fun i _ => hw i.val.val (b i)
  have hcond (a : A) :
      (if Pa a then ε/2 else 0) ≤ ∑ b : B, if Pc (c a b) then ν b else 0 := by
    by_cases h : Pa a
    · obtain ⟨Q,hQ,hD⟩ := h
      rw [ite_eq_left (show Pa a from ⟨Q,hQ,hD⟩)]
      have H := nested_phase_persistence m k hk w f Q.val a ε hε hw hw1 hf Q.property hQ
      refine H.trans (Finset.sum_le_sum ?_)
      intro b _
      by_cases hb : ε/2 ≤ phaseSliceScore (fun i => i ∈ k) w f Q.val (c a b)
      · have hC : Pc (c a b) := ⟨Q,hb,(maskedPhaseDistance_mono hk σ P Q.val).trans hD⟩
        simp [hb,hC,c,ν]
        apply le_of_eq
        apply Finset.prod_congr
        · ext x
          simp
        · intro x _
          rfl
      · simpa only [c,ν,ite_eq_right hb] using
          (show 0 ≤ if Pc (c a b) then ν b else 0 from by split <;> simp [hν])
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg fun b _ => by split <;> simp [hν]
  calc
    _ = ∑ a : A, μ a * (if Pa a then ε/2 else 0) := by
      unfold frequentPhaseMass
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : Pa a <;> simp [Pa,μ] at ha ⊢ <;> simp [ha]
    _ ≤ ∑ a : A, μ a * (∑ b : B, if Pc (c a b) then ν b else 0) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hcond a) (hμ a)
    _ = _ := by
      have H := maskOutside_sum_compose (fun i => i ∈ m) (fun i => i ∈ k) (fun _ h => hk h)
        w (fun z => if Pc z then (1:ℝ) else 0)
      simp only [mul_ite,mul_one,mul_zero] at H
      unfold frequentPhaseMass
      exact H

end Green17
end

-- Green17/SectionPhaseLists.lean
section
open scoped BigOperators
namespace Green17
open Classical
variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]

omit [Fintype I] [Fintype S] in
def unitPhaseRestrict (m : Finset I) (P : UnitPhaseWord I S) : UnitPhaseWord ↥m S :=
  ⟨fun i => P.val i.val,fun i a => P.property i.val a⟩

omit [Fintype I] [Fintype S] in
def unitPhaseExtend (m : Finset I) (P : UnitPhaseWord ↥m S) : UnitPhaseWord I S :=
  ⟨fun i a => if hi : i ∈ m then P.val ⟨i,hi⟩ a else 1, fun i a => by
    dsimp only
    split
    · exact P.property _ _
    · exact norm_one⟩

omit [Fintype I] [Fintype S] in
@[simp] theorem unitPhaseRestrict_extend (m : Finset I) (P : UnitPhaseWord ↥m S) :
    unitPhaseRestrict m (unitPhaseExtend m P) = P := by
  apply Subtype.ext
  funext i a
  simp [unitPhaseRestrict,unitPhaseExtend]

omit [Fintype I] [Fintype S] in
theorem unitPhaseExtend_injective (m : Finset I) :
    Function.Injective (unitPhaseExtend (S := S) m) := by
  intro P Q h
  simpa using congrArg (unitPhaseRestrict m) h

omit [Fintype I] [DecidableEq I] in
theorem maskDistance_eq_restrict (m : Finset I) (σ : S) (P Q : UnitPhaseWord I S) :
    maskedPhaseDistance m σ P.val Q.val =
      canonicalPhaseDistanceSq σ (unitPhaseRestrict m P).val (unitPhaseRestrict m Q).val := by
  unfold maskedPhaseDistance canonicalPhaseDistanceSq unitPhaseRestrict
  exact (Finset.sum_coe_sort m (fun i => ∑ x : S,
    ‖canonicalPhase σ (P.val i) x-canonicalPhase σ (Q.val i) x‖^2)).symm

 
theorem exists_section_phase_lists
    (η ε δ : ℝ) (σ : S) (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hη : 0 < η) (hε : 0 < ε) (hδ : 0 < δ) (hgap : δ < ε^2)
    (hw : ∀ i x, η ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ L : (m : Finset I) → ({i : I // i ∉ m} → S) → Finset (UnitPhaseWord I S),
      ∀ m a, ((L m a).card : ℝ) ≤ 1/(ε^2-δ) ∧
        (∀ Q ∈ L m a, ε ≤ phaseSliceScore (fun i => i ∈ m) w f Q.val a) ∧
        (∀ P : UnitPhaseWord I S, ε ≤ phaseSliceScore (fun i => i ∈ m) w f P.val a →
          ∃ Q ∈ L m a, maskedPhaseDistance m σ P.val Q.val ≤ -Real.log δ/(η^2/4)) := by
  have H (m : Finset I) (a : {i : I // i ∉ m} → S) := exists_local_phase_shortlist
    η ε δ σ (fun i : ↥m => w i.val) (freezeOutside m f a)
    hη hε hδ hgap (fun i => hw i.val) (fun i => hw1 i.val) (fun x => hf _)
  choose L hL using H
  let emb (m : Finset I) : UnitPhaseWord ↥m S ↪ UnitPhaseWord I S :=
    ⟨unitPhaseExtend m,unitPhaseExtend_injective m⟩
  refine ⟨fun m a => (L m a).map (emb m),?_⟩
  intro m a
  obtain ⟨hcard,hcor,hcover⟩ := hL m a
  have hscore (P : UnitPhaseWord I S) :
      phaseSliceScore (fun i => i ∈ m) w f P.val a =
      ‖finiteWeightedInner (fun x : ↥m → S => ∏ i, w i.val (x i))
        (freezeOutside m f a) (wordProductTest (unitPhaseRestrict m P).val)‖ := by
    rw [phaseSliceScore_finite_eq]
    unfold phaseFreezeScore maskWeight unitPhaseRestrict
    rfl
  refine ⟨by simpa using hcard,?_ ,?_⟩
  · intro P hP
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_map.mp hP
    change ε ≤ phaseSliceScore (fun i => i ∈ m) w f (unitPhaseExtend m Q).val a
    rw [hscore,unitPhaseRestrict_extend]
    exact hcor Q hQ
  · intro P hp
    rw [hscore] at hp
    obtain ⟨Q,hQ,hd⟩ := hcover (unitPhaseRestrict m P) hp
    refine ⟨unitPhaseExtend m Q,Finset.mem_map.mpr ⟨Q,hQ,rfl⟩,?_⟩
    rwa [maskDistance_eq_restrict,unitPhaseRestrict_extend]

end Green17
end

-- Green17/ChildPhasePair.lean
section
open scoped BigOperators
namespace Green17
open Classical
variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]

omit [Fintype I] [DecidableEq I] in
theorem maskedPhaseDistance_symm (m : Finset I) (σ : S) (P Q : I → S → ℂ) :
    maskedPhaseDistance m σ P Q = maskedPhaseDistance m σ Q P := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  rw [norm_sub_rev]

omit [Fintype I] [DecidableEq I] in
theorem maskedPhaseDistance_triangle (m : Finset I) (σ : S) (P Q R : I → S → ℂ) :
    maskedPhaseDistance m σ P Q ≤
      2*(maskedPhaseDistance m σ P R + maskedPhaseDistance m σ Q R) := by
  simp only [maskedPhaseDistance, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro a _
  let x := canonicalPhase σ (P i) a
  let y := canonicalPhase σ (Q i) a
  let z := canonicalPhase σ (R i) a
  change ‖x-y‖^2 ≤ 2*(‖x-z‖^2+‖y-z‖^2)
  have h : ‖x-y‖ ≤ ‖x-z‖+‖y-z‖ := by
    rw [show x-y=(x-z)+(z-y) by ring, norm_sub_rev y z]
    exact norm_add_le _ _
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖x-z‖-‖y-z‖)]

omit [Fintype I] [DecidableEq I] in
theorem maskedPhaseDistance_nonneg (m : Finset I) (σ : S) (P Q : I → S → ℂ) :
    0 ≤ maskedPhaseDistance m σ P Q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

 
theorem child_phase_pair_mass
    (m k : Finset I) (hkm : k ⊆ m) (σ : S)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P : UnitPhaseWord I S)
    (a : {i : I // i ∉ m} → S) (ε T : ℝ)
    (L : ({i : I // i ∉ k} → S) → Finset (UnitPhaseWord I S))
    (hε : 0 ≤ ε) (hw : ∀ i s, 0 ≤ w i s) (hw1 : ∀ i, ∑ s, w i s = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1)
    (hP : ε ≤ phaseSliceScore (fun i => i ∈ m) w f P.val a)
    (hL : ∀ z, ε/2 ≤ phaseSliceScore (fun i => i ∈ k) w f P.val z →
      ∃ Q ∈ L z, maskedPhaseDistance k σ P.val Q.val ≤ T) :
    letI : Fintype ↥m := Subtype.fintype (fun i : I => i ∈ m)
    let B := {i : ↥m // i.val ∉ k} → S
    let W (b : B) := ∏ i, w i.val.val (b i)
    let Z (b : B) := maskComposeOutside (fun i => i ∈ m) (fun i => i ∈ k) a b
    (ε/2)^2 ≤ ∑ b : B, ∑ c : B, if ∃ Q ∈ L (Z b), ∃ R ∈ L (Z c),
      maskedPhaseDistance k σ Q.val R.val ≤ 4*T then W b * W c else 0 := by
  let M := ↥m
  let : Fintype M := Subtype.fintype (fun i : I => i ∈ m)
  let B := {i : M // i.val ∉ k} → S
  let W (b : B) := ∏ i, w i.val.val (b i)
  let Z (b : B) := maskComposeOutside (fun i => i ∈ m) (fun i => i ∈ k) a b
  let E (b : B) := ε/2 ≤ phaseSliceScore (fun i => i ∈ k) w f P.val (Z b)
  let V (b : B) := if E b then W b else 0
  have hw₀ (b : B) : 0 ≤ W b := Finset.prod_nonneg fun i _ => hw i.val.val (b i)
  have hh : ε/2 ≤ ∑ b : B, V b := nested_phase_persistence m k hkm w f P.val a ε hε hw hw1 hf P.property hP
  have hm := pow_le_pow_left₀ (show 0 ≤ ε/2 by positivity) hh 2
  change (ε/2)^2 ≤ ∑ b : B, ∑ c : B, if ∃ Q ∈ L (Z b), ∃ R ∈ L (Z c),
      maskedPhaseDistance k σ Q.val R.val ≤ 4*T then W b * W c else 0
  apply hm.trans
  rw [pow_two, Finset.sum_mul_sum]
  apply Finset.sum_le_sum
  intro b _
  apply Finset.sum_le_sum
  intro c _
  by_cases heb : E b <;> by_cases hec : E c
  · obtain ⟨Q,hQ,hQP⟩ := hL (Z b) heb
    obtain ⟨R,hR,hRP⟩ := hL (Z c) hec
    have hD := maskedPhaseDistance_triangle k σ Q.val R.val P.val
    rw [maskedPhaseDistance_symm k σ Q.val P.val, maskedPhaseDistance_symm k σ R.val P.val] at hD
    have H : maskedPhaseDistance k σ Q.val R.val ≤ 4*T := by linarith
    rw [ite_eq_left (show ∃ Q ∈ L (Z b), ∃ R ∈ L (Z c), maskedPhaseDistance k σ Q.val R.val ≤ 4*T
      from ⟨Q,hQ,R,hR,H⟩)]
    simp [V,heb,hec]
  · simp only [V,hec,ite_false,mul_zero]
    split
    · exact mul_nonneg (hw₀ b) (hw₀ c)
    · exact le_rfl
  · simp only [V,heb,ite_false,zero_mul]
    split
    · exact mul_nonneg (hw₀ b) (hw₀ c)
    · exact le_rfl
  · simp only [V,heb,ite_false,zero_mul]
    split
    · exact mul_nonneg (hw₀ b) (hw₀ c)
    · exact le_rfl

end Green17
end

-- Green17/FrequentPhaseNet.lean
section
open scoped BigOperators
namespace Green17
open Classical WeightedWitnessNet SlotWitnessNet
variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]

theorem exists_frequent_phase_net (m : Finset I) (σ : S)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (ε K R q : ℝ) (N : ℕ)
    (L : ({i : I // i ∉ m} → S) → Finset (UnitPhaseWord I S))
    (hw : ∀ i s, 0 ≤ w i s) (hw1 : ∀ i, ∑ s, w i s = 1)
    (hq : 0 < q) (hN : ∀ z, (L z).card ≤ N)
    (hL : ∀ z (P : UnitPhaseWord I S), ε ≤ phaseSliceScore (fun i => i ∈ m) w f P.val z →
      ∃ Q ∈ L z, maskedPhaseDistance m σ P.val Q.val ≤ R) :
    ∃ C : Finset (UnitPhaseWord I S), (C.card : ℝ) ≤ (N:ℝ)/q ∧
      (∀ P ∈ C, q ≤ frequentPhaseMass m σ w f P.val ε K) ∧
      ∀ P : UnitPhaseWord I S, q ≤ frequentPhaseMass m σ w f P.val ε K →
        ∃ Q ∈ C, maskedPhaseDistance m σ P.val Q.val ≤ 8*(K+R) := by
  let Z := {i : I // i ∉ m} → S
  let μ (z : Z) : ℝ := ∏ i, w i.val (z i)
  have hμ (z : Z) : 0 ≤ μ z := Finset.prod_nonneg fun i _ => hw i.val (z i)
  have hμ1 : ∑ z : Z, μ z = 1 := wordProductMass_total (fun i : {i : I // i ∉ m} => w i.val) (fun i => hw1 i.val)
  let dummy : UnitPhaseWord I S := ⟨fun _ _ => 1,fun _ _ => norm_one⟩
  obtain ⟨l,hl⟩ := exists_slot_paddedShortlist L dummy N hN
  let U := UnitPhaseWord I S
  let d (P Q : U) := maskedPhaseDistance m σ P.val Q.val
  let r := 2*(K+R)
  let T := {P : U // q ≤ frequentPhaseMass m σ w f P.val ε K}
  let Tw (z : Z × Fin N) := μ z.1
  let Ss (P : T) := witnessSet (fun Q (z : Z × Fin N) => (L z.1).Nonempty ∧ d Q (l z.1 z.2) ≤ r) P.val
  have cap : ∑ z, Tw z ≤ (N:ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [Tw,nsmul_eq_mul,← Finset.mul_sum,hμ1]
  have Hcap (P : T) :
      frequentPhaseMass m σ w f P.val.val ε K ≤ finiteSubsetMass Tw (Ss P) := by
    unfold frequentPhaseMass finiteSubsetMass
    simp only [Ss,witnessSet,Finset.sum_filter,Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : ∃ Q : U, ε ≤ phaseSliceScore (fun i => i ∈ m) w f Q.val z ∧ d P.val Q ≤ K
    · obtain ⟨Q,hQc,hQd⟩ := hz
      obtain ⟨A,hA,hR⟩ := hL z Q hQc
      obtain ⟨hLz,j,hj⟩ := (hl z A).mp hA
      have hD := maskedPhaseDistance_triangle m σ P.val.val A.val Q.val
      rw [maskedPhaseDistance_symm m σ A.val Q.val] at hD
      have hr : d P.val (l z j) ≤ r := by rw [hj]; change _ ≤ 2*(K+R); linarith
      have H := Finset.single_le_sum (f := fun i : Fin N =>
        if (L z).Nonempty ∧ d P.val (l z i) ≤ r then μ z else 0)
        (fun i _ => by split <;> simp [hμ]) (Finset.mem_univ j)
      have hgood : ∃ Q : U, ε ≤ phaseSliceScore (fun i => i ∈ m) w f Q.val z ∧
          maskedPhaseDistance m σ P.val.val Q.val ≤ K := ⟨Q,hQc,hQd⟩
      rw [ite_eq_left hgood]
      simpa [Tw,hLz,hr,μ] using H
    · have hn : ¬ ∃ Q : U, ε ≤ phaseSliceScore (fun i => i ∈ m) w f Q.val z ∧
          maskedPhaseDistance m σ P.val.val Q.val ≤ K := hz
      rw [ite_eq_right hn]
      exact Finset.sum_nonneg fun i _ => by split <;> simp [Tw,hμ]
  obtain ⟨c,hc,_,hcover⟩ := exists_maximal_witness_net Tw Ss q (N:ℝ)
    (fun z => hμ z.1) hq cap
  let e : T ↪ U := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨c.map e,by simpa using hc,?_,?_⟩
  · intro P hp
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hp
    exact b.property
  · intro P hp
    let P' : T := ⟨P,hp⟩
    obtain ⟨b,hb,z,hza,hzb⟩ := hcover P' (hp.trans (Hcap P'))
    simp only [Ss,witnessSet,Finset.mem_filter,Finset.mem_univ,true_and] at hza hzb
    refine ⟨b.val, Finset.mem_map.mpr ⟨b,hb,rfl⟩,?_⟩
    have H := maskedPhaseDistance_triangle m σ P.val b.val.val (l z.1 z.2).val
    have H' := H.trans (show 2*(d P (l z.1 z.2)+d b.val (l z.1 z.2)) ≤ 2*(r+r) by
      linarith [hza.2,hzb.2])
    dsimp [r] at H'
    linarith

end Green17
end
