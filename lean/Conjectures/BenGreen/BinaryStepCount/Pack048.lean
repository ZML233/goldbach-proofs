import Conjectures.BenGreen.BinaryStepCount.Pack019
import Conjectures.BenGreen.BinaryStepCount.Pack036
import Conjectures.BenGreen.BinaryStepCount.Pack037
import Conjectures.BenGreen.BinaryStepCount.Pack039
import Conjectures.BenGreen.BinaryStepCount.Pack040
import Conjectures.BenGreen.BinaryStepCount.Pack042
import Conjectures.BenGreen.BinaryStepCount.Pack044
import Conjectures.BenGreen.BinaryStepCount.Pack045
import Conjectures.BenGreen.BinaryStepCount.Pack046
import Conjectures.BenGreen.BinaryStepCount.Pack047

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/BernoulliOverlapReindex.lean
section
open scoped BigOperators
namespace Green17

def activeReindexEquiv {I J S : Type*} (e : I ≃ J) (o : I → Option S) :
    HalfActive o ≃ HalfActive (wordReindex e o) where
  toFun x := ⟨e x.val,by simpa only [wordReindex_apply,Equiv.symm_apply_apply] using x.property⟩
  invFun x := ⟨e.symm x.val,x.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)

theorem halfActiveSlice_reindex {I J S : Type*} (e : I ≃ J) (o : I → Option S)
    (f : (I → S) → ℂ) (y : HalfActive (wordReindex e o) → S) :
    halfActiveSlice (wordReindex e o) (fun x => f ((wordReindex e).symm x)) y =
      halfActiveSlice o f ((wordReindex (activeReindexEquiv e o)).symm y) := by
  unfold halfActiveSlice maskSlice
  apply congrArg f
  funext i
  let j := e i
  have ho : wordReindex e o j = o i := by simp [j]
  change (if hp : (wordReindex e o j).isNone = true then _ else _) =
    (if hq : (o i).isNone = true then _ else _)
  by_cases h0 : (o i).isNone = true
  · have h1 : (wordReindex e o j).isNone = true := by rwa [ho]
    rw [dite_eq_left h0, dite_eq_left h1]
    rfl
  · have h1 : ¬(wordReindex e o j).isNone = true := by rwa [ho]
    rw [dite_eq_right h0, dite_eq_right h1]
    have ha {a b : Option S} (h : a=b) (ha : ¬a.isNone = true) (hb : ¬b.isNone = true) :
        optionOutsideLetter a ha = optionOutsideLetter b hb := by subst b; rfl
    exact ha ho h1 h0

theorem optionWordOverlapSq_reindex {I J S : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype S]
    (e : I ≃ J) (w : I → S → ℝ) (f : (I → S) → ℂ) (o : I → Option S) :
    optionWordOverlapSq (fun j => w (e.symm j)) (fun x => f ((wordReindex e).symm x)) (wordReindex e o) =
      optionWordOverlapSq w f o := by
  unfold optionWordOverlapSq
  rw [funext (halfActiveSlice_reindex e o f)]
  exact wordProductOverlapSq_reindex (activeReindexEquiv e o) (fun i => w i.val) (halfActiveSlice o f)

theorem bernoulliMaskOverlapSq_reindex {I J S : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype S]
    (e : I ≃ J) (w : I → S → ℝ) (f : (I → S) → ℂ) (k : ℝ) :
    bernoulliMaskOverlapSq k (fun j => w (e.symm j)) (fun x => f ((wordReindex e).symm x)) =
      bernoulliMaskOverlapSq k w f := by
  rw [bernoulliMaskOverlapSq_eq_optionSum,bernoulliMaskOverlapSq_eq_optionSum]
  symm
  apply Fintype.sum_equiv (wordReindex e)
  intro o
  rw [optionWordOverlapSq_reindex e w f o]
  have h := wordReindex_prod e (fun i => halfOutputMass (w i) k) o
  rw [h]

end Green17
end

-- Green17/ColoredConditionalOverlap.lean
section
open scoped BigOperators
namespace Green17

theorem coloredTail_active_outcome {I S : Type*} [DecidableEq I]
    (o : I → Option S) (m : Finset (HalfActive o)) (color : I → Bool) (side : Bool)
    (hcolor : ∀ i : HalfActive o, i ∈ m ↔ color i.val = side)
    (z : I → Bool × S) :
    (fun i => coloredTailApply side (o i) (color i,z i)) =
      optionMerge o (fun i => if color i = side then symbolOption (z i) else some (z i).2) := by
  funext i
  cases ho : o i with
  | some r => simp [coloredTailApply,optionMerge,ho]
  | none =>
    by_cases hc : color i = side <;> cases hb : (z i).1 <;>
      simp [coloredTailApply,optionMerge,symbolOption,ho,hc,hb]

theorem coloredTail_expectedOverlapSq {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (o : I → Option S) (m : Finset (HalfActive o)) (color : I → Bool) (side : Bool)
    (hcolor : ∀ i : HalfActive o, i ∈ m ↔ color i.val = side)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (p : ℝ) (h1 : ∀ i, ∑ x, w i x = 1) :
    let v (i : HalfActive o) := w i.val
    let g := halfActiveSlice o f
    (∑ z : I → Bool × S, (∏ i, biasedSymbolMass (w i) p (z i)) *
      optionWordOverlapSq w f (fun i => coloredTailApply side (o i) (color i,z i))) =
      ∑ a : {i : HalfActive o // i ∉ m} → S, outsideWeight m v a *
        bernoulliMaskOverlapSq p (fun i : ↥m => v i.val) (sliceMask m a g) := by
  dsimp only
  let v (i : HalfActive o) := w i.val
  let g := halfActiveSlice o f
  have hloc (z : I → Bool × S) :
      optionTailOnActive o (fun i => if color i = side then symbolOption (z i) else some (z i).2) =
      blockOptionOfSymbols m (fun i => z i.val) := by
    funext i
    change (if color i.val = side then symbolOption (z i.val) else some (z i.val).2) =
      (if i ∈ m then symbolOption (z i.val) else some (z i.val).2)
    by_cases h : i ∈ m
    · simp [h,(hcolor i).1 h]
    · have hc : color i.val ≠ side := fun e => h ((hcolor i).2 e)
      simp [h,hc]
  simp_rw [coloredTail_active_outcome o m color side hcolor, optionWordOverlapSq_merge, hloc]
  rw [productWord_sum_marginal (fun i => (o i).isNone = true) (fun i => biasedSymbolMass (w i) p)
    (fun i => biasedSymbolMass_total (w i) p (h1 i))
    (fun z => optionWordOverlapSq v g (blockOptionOfSymbols m z))]
  exact blockTail_symbols_expectedOverlap m v g p (fun i => h1 i.val)

end Green17
end

-- Green17/BlockProbeOverlap.lean
section
open scoped BigOperators
namespace Green17

theorem blockProbe_bernoulli_overlap {A J S : Type*}
    [Fintype A] [Fintype J] [DecidableEq J] [Fintype S]
    (u : A → ℝ) (v : J → S → ℝ) (F : A → (J → S) → ℂ) (H : (J → S) → ℂ)
    (G : A → ℂ) (d : ℂ) (p : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ i a, 0 ≤ v i a) (h1 : ∀ i, ∑ a, v i a = 1)
    (hG : ∑ x, u x*‖G x‖^2 = 1)
    (hcol : ∀ y, finiteWeightedInner u (fun x => F x y) G = d*H y) :
    bernoulliMaskOverlapSq p v H * ‖d‖^2 ≤
      ∑ x, u x * bernoulliMaskOverlapSq p v (F x) := by
  simp_rw [bernoulliMaskOverlapSq_eq_restrictionSum]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro r _
  let O (f : (J → S) → ℂ) := wordProductOverlapSq
    (fun i : {i : J // r.1 i = true} => v i.val) (maskSlice (fun i => r.1 i = true) f r.2)
  let m := bernoulliRestrictionMass p v r
  have h := mul_le_mul_of_nonneg_left
    (boostedFactor_freeze_slice u v F H G d hu hv h1 hG hcol (fun i => r.1 i = true) r.2)
    (bernoulliRestrictionMass_nonneg p hp hp₁ v hv r)
  change m*(O H*‖d‖^2) ≤ m*∑ x, u x*O (F x) at h
  change (m*O H)*‖d‖^2 ≤ ∑ x, u x*(m*O (F x))
  rw [Finset.mul_sum] at h
  rw [mul_assoc]
  refine h.trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem blockProbe_bernoulli_overlap_right {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ)
    (H : (↥m → S) → ℂ) (G : ({i : I // i ∉ m} → S) → ℂ)
    (d : ℂ) (p : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hw : ∀ i x, 0 ≤ w i x) (h1 : ∀ i, ∑ x, w i x = 1)
    (hG : ∑ a, outsideWeight m w a * ‖G a‖^2 = 1)
    (hcol : ∀ b, finiteWeightedInner (outsideWeight m w)
      (fun a => f ((maskWords m).symm (b,a))) G = d*H b) :
    bernoulliMaskOverlapSq p (fun i : ↥m => w i.val) H * ‖d‖^2 ≤
      ∑ a, outsideWeight m w a *
        bernoulliMaskOverlapSq p (fun i : ↥m => w i.val) (sliceMask m a f) :=
  blockProbe_bernoulli_overlap (outsideWeight m w) (fun i : ↥m => w i.val)
    (fun a => sliceMask m a f) H G d p hp hp₁
    (fun a => Finset.prod_nonneg fun i _ => hw i.val _) (fun i => hw i.val)
    (fun i => h1 i.val) hG hcol

end Green17
end

-- Green17/BlockProbeOverlapLeft.lean
section
open scoped BigOperators
namespace Green17

theorem complement_blockOverlap {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (p : ℝ) :
    (∑ a : {i : I // i ∉ mᶜ} → S, outsideWeight mᶜ w a *
      bernoulliMaskOverlapSq p (fun i : ↥(mᶜ) => w i.val) (sliceMask mᶜ a f)) =
    ∑ y : ↥m → S, maskWeight m w y *
      bernoulliMaskOverlapSq p (fun i : {i : I // i ∉ m} => w i.val)
        (fun x => f ((maskWords m).symm (y,x))) := by
  classical
  let eL : {i : I // i ∉ m} ≃ ↥(mᶜ) :=
    Equiv.subtypeEquivRight (fun i => Finset.mem_compl.symm)
  let eR : ↥m ≃ {i : I // i ∉ mᶜ} :=
    Equiv.subtypeEquivRight (fun i => by simp)
  symm
  apply Fintype.sum_equiv (wordReindex eR)
  intro y
  have hm : outsideWeight mᶜ w (wordReindex eR y) = maskWeight m w y :=
    wordReindex_prod eR (fun i => w i.val) y
  rw [hm]
  congr 1
  have he (x : ↥(mᶜ) → S) :
      sliceMask mᶜ (wordReindex eR y) f x =
      f ((maskWords m).symm (y,(wordReindex eL).symm x)) := by
    unfold sliceMask
    apply congrArg f
    funext i
    by_cases hi : i ∈ m
    · have h' : i ∉ mᶜ := by simpa using hi
      change (if h : i ∈ mᶜ then x ⟨i,h⟩ else (wordReindex eR y) ⟨i,h⟩) =
        (if h : i ∈ m then y ⟨i,h⟩ else (wordReindex eL).symm x ⟨i,h⟩)
      rw [dite_eq_right h',dite_eq_left hi]
      rfl
    · have h' : i ∈ mᶜ := by simpa using hi
      change (if h : i ∈ mᶜ then x ⟨i,h⟩ else (wordReindex eR y) ⟨i,h⟩) =
        (if h : i ∈ m then y ⟨i,h⟩ else (wordReindex eL).symm x ⟨i,h⟩)
      rw [dite_eq_left h',dite_eq_right hi]
      rfl
  rw [funext he]
  exact (bernoulliMaskOverlapSq_reindex eL (fun i => w i.val)
    (fun x => f ((maskWords m).symm (y,x))) p).symm

theorem blockProbe_bernoulli_overlap_left {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ)
    (H : ({i : I // i ∉ m} → S) → ℂ) (G : (↥m → S) → ℂ)
    (d : ℂ) (p : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hw : ∀ i x, 0 ≤ w i x) (h1 : ∀ i, ∑ x, w i x = 1)
    (hG : ∑ y, maskWeight m w y * ‖G y‖^2 = 1)
    (hcol : ∀ x, finiteWeightedInner (maskWeight m w)
      (fun y => f ((maskWords m).symm (y,x))) G = d*H x) :
    bernoulliMaskOverlapSq p (fun i : {i : I // i ∉ m} => w i.val) H * ‖d‖^2 ≤
      ∑ a, outsideWeight mᶜ w a *
        bernoulliMaskOverlapSq p (fun i : ↥(mᶜ) => w i.val) (sliceMask mᶜ a f) := by
  rw [complement_blockOverlap]
  exact blockProbe_bernoulli_overlap (maskWeight m w) (fun i : {i : I // i ∉ m} => w i.val)
    (fun y x => f ((maskWords m).symm (y,x))) H G d p hp hp₁
    (fun a => Finset.prod_nonneg fun i _ => hw i.val _) (fun i => hw i.val)
    (fun i => h1 i.val) hG hcol

end Green17
end

-- Green17/ContinuationCases.lean
section
open scoped BigOperators
namespace Green17
open Classical

noncomputable def finiteEventMass {X : Type*} [Fintype X]
    (μ : X → ℝ) (A : X → Prop) : ℝ := ∑ x, if A x then μ x else 0

theorem finiteEventMass_le_three {X : Type*} [Fintype X]
    (μ : X → ℝ) (A B C D : X → Prop) (hμ : ∀ x, 0 ≤ μ x)
    (h : ∀ x, A x → B x ∨ C x ∨ D x) :
    finiteEventMass μ A ≤ finiteEventMass μ B+finiteEventMass μ C+finiteEventMass μ D := by
  unfold finiteEventMass
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hA : A x
  · rcases h x hA with hB | hC | hD
    · simp only [hA,hB,ite_true]
      have h₁ : 0 ≤ if C x then μ x else 0 := by split <;> simp [hμ]
      have h₂ : 0 ≤ if D x then μ x else 0 := by split <;> simp [hμ]
      linarith
    · simp only [hA,hC,ite_true]
      have h₁ : 0 ≤ if B x then μ x else 0 := by split <;> simp [hμ]
      have h₂ : 0 ≤ if D x then μ x else 0 := by split <;> simp [hμ]
      linarith
    · simp only [hA,hD,ite_true]
      have h₁ : 0 ≤ if B x then μ x else 0 := by split <;> simp [hμ]
      have h₂ : 0 ≤ if C x then μ x else 0 := by split <;> simp [hμ]
      linarith
  · simp only [hA,ite_false]
    exact add_nonneg (add_nonneg (by split <;> simp [hμ]) (by split <;> simp [hμ]))
      (by split <;> simp [hμ])

theorem finiteEventMass_three_pigeonhole {X : Type*} [Fintype X]
    (μ : X → ℝ) (A B C D : X → Prop) (hμ : ∀ x, 0 ≤ μ x)
    (h : ∀ x, A x → B x ∨ C x ∨ D x) (m : ℝ) (hm : m ≤ finiteEventMass μ A) :
    m/3 ≤ finiteEventMass μ B ∨ m/3 ≤ finiteEventMass μ C ∨ m/3 ≤ finiteEventMass μ D := by
  have H := hm.trans (finiteEventMass_le_three μ A B C D hμ h)
  by_contra! hh
  obtain ⟨hB,hC,hD⟩ := hh
  linarith

theorem finiteEventMass_mul_le_expectation {X : Type*} [Fintype X]
    (μ : X → ℝ) (A : X → Prop) (H : X → ℝ) (k : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hH : ∀ x, 0 ≤ H x) (h : ∀ x, A x → k ≤ H x) :
    finiteEventMass μ A*k ≤ ∑ x, μ x*H x := by
  unfold finiteEventMass
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : A x
  · exact (by simpa only [hx,ite_true] using mul_le_mul_of_nonneg_left (h x hx) (hμ x))
  · exact (by simpa only [hx,ite_false,zero_mul] using mul_nonneg (hμ x) (hH x))

end Green17
end

-- Green17/FixedTimeAggregation.lean
section
open scoped BigOperators
namespace Green17

abbrev ColoredHistory (I S : Type*) [Fintype I] [DecidableEq I] (t : ℕ) :=
  (I → Bool) × (Fin t → HalfAction I S)

noncomputable def coloredHistoryMass {I S : Type*} [Fintype I] [DecidableEq I]
    (w : I → S → ℝ) {t : ℕ} (h : ColoredHistory I S t) : ℝ :=
  (1/2 : ℝ)^Fintype.card I * ∏ j, halfActionMass w (h.2 j)

noncomputable def rawContinuationScore {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w : I → S → ℝ) (f : (I → S) → ℂ) (p : ℝ)
    {t : ℕ} (h : ColoredHistory I S t) : ℝ :=
  ∑ b : I → Option S, (∏ i, halfOutputMass (w i) p (b i)) *
    optionWordOverlapSq w f (fun i => (halfActionOutput h.2 i).or (b i))

noncomputable def sideContinuationScore {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w : I → S → ℝ) (f : (I → S) → ℂ) (p : ℝ) (side : Bool)
    {t : ℕ} (h : ColoredHistory I S t) : ℝ :=
  ∑ b : I → Bool × S, (∏ i, biasedSymbolMass (w i) p (b i)) *
    optionWordOverlapSq w f (fun i => coloredTailApply side (halfActionOutput h.2 i) (h.1 i,b i))

theorem coloredHistoryMass_nonneg {I S : Type*} [Fintype I] [DecidableEq I]
    (w : I → S → ℝ) (hw : ∀ i x, 0 ≤ w i x) {t : ℕ} (h : ColoredHistory I S t) :
    0 ≤ coloredHistoryMass w h :=
  mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => halfActionMass_nonneg w hw (h.2 j))

theorem rawContinuationScore_nonneg {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w : I → S → ℝ) (f : (I → S) → ℂ) (p : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hw : ∀ i x, 0 ≤ w i x)
    (hw1 : ∀ i, ∑ x, w i x = 1) {t : ℕ} (h : ColoredHistory I S t) :
    0 ≤ rawContinuationScore w f p h := by
  unfold rawContinuationScore
  apply Finset.sum_nonneg
  intro b _
  refine mul_nonneg (Finset.prod_nonneg fun i _ => ?_) ?_
  · cases b i with
    | none => exact hp
    | some x => exact mul_nonneg (sub_nonneg.mpr hp1) (hw i x)
  · exact wordProductOverlapSq_nonneg _ _ (fun i => hw i.val) (fun i => hw1 i.val)

theorem sideContinuationScore_nonneg {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w : I → S → ℝ) (f : (I → S) → ℂ) (p : ℝ) (side : Bool)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hw : ∀ i x, 0 ≤ w i x)
    (hw1 : ∀ i, ∑ x, w i x = 1) {t : ℕ} (h : ColoredHistory I S t) :
    0 ≤ sideContinuationScore w f p side h := by
  unfold sideContinuationScore
  apply Finset.sum_nonneg
  intro b _
  refine mul_nonneg (Finset.prod_nonneg fun i _ => ?_) ?_
  · apply mul_nonneg _ (hw i (b i).2)
    split
    · exact hp
    · exact sub_nonneg.mpr hp1
  · exact wordProductOverlapSq_nonneg _ _ (fun i => hw i.val) (fun i => hw1 i.val)

private theorem sum_color_mass (I : Type*) [Fintype I] [DecidableEq I] :
    ∑ _ : I → Bool, (1/2 : ℝ)^Fintype.card I = 1 := by
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  norm_num

theorem rawContinuationScore_average {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] (w : I → S → ℝ) (f : (I → S) → ℂ)
    (p : ℝ) (t : ℕ) (hw1 : ∀ i, ∑ x, w i x = 1) :
    (∑ h : ColoredHistory I S t, coloredHistoryMass w h * rawContinuationScore w f p h) =
      bernoulliMaskOverlapSq ((1/2)^t*p) w f := by
  rw [Fintype.sum_prod_type]
  let U (a : Fin t → HalfAction I S) :=
    (∏ j, halfActionMass w (a j)) * rawContinuationScore w f p ((fun _ => false),a)
  have hsum : (∑ c : I → Bool, ∑ a : Fin t → HalfAction I S,
      coloredHistoryMass w (c,a) * rawContinuationScore w f p (c,a)) = ∑ a, U a := by
    calc
      _ = ∑ _ : I → Bool, (1/2 : ℝ)^Fintype.card I * ∑ a, U a := by
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        simp only [U,coloredHistoryMass,rawContinuationScore,mul_assoc]
      _ = _ := by rw [← Finset.sum_mul,sum_color_mass,one_mul]
  rw [hsum]
  let F (r : BernoulliRestriction I S) := wordProductOverlapSq
    (fun i : {i : I // r.1 i = true} => w i.val) (maskSlice (fun i => r.1 i = true) f r.2)
  have H := uncoloredTail_after_history_expectation w hw1 t p F
  have he (o : I → Option S) : F (optionAsRestriction o) = optionWordOverlapSq w f o := rfl
  simp_rw [he] at H
  rw [bernoulliMaskOverlapSq_eq_restrictionSum]
  exact H

theorem sideContinuationScore_average {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] (w : I → S → ℝ) (f : (I → S) → ℂ)
    (p : ℝ) (t : ℕ) (side : Bool) (hw1 : ∀ i, ∑ x, w i x = 1) :
    (∑ h : ColoredHistory I S t, coloredHistoryMass w h * sideContinuationScore w f p side h) =
      bernoulliMaskOverlapSq ((1/2)^t*(p/2)) w f := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  let F (r : BernoulliRestriction I S) := wordProductOverlapSq
    (fun i : {i : I // r.1 i = true} => w i.val) (maskSlice (fun i => r.1 i = true) f r.2)
  have H := coloredTail_after_history_expectation w hw1 t p side F
  have he (o : I → Option S) : F (optionAsRestriction o) = optionWordOverlapSq w f o := rfl
  simp_rw [he] at H
  rw [bernoulliMaskOverlapSq_eq_restrictionSum,← H]
  apply Finset.sum_congr rfl
  intro a _
  simp only [coloredHistoryMass,sideContinuationScore]
  rw [show (∑ c : I → Bool, ((1/2 : ℝ)^Fintype.card I * ∏ j, halfActionMass w (a j)) *
        ∑ b : I → Bool × S, (∏ i, biasedSymbolMass (w i) p (b i)) *
          optionWordOverlapSq w f (fun i => coloredTailApply side (halfActionOutput a i) (c i,b i))) =
      (∏ j, halfActionMass w (a j)) *
        ∑ c : I → Bool, ∑ b : I → Bool × S, ((1/2:ℝ)^Fintype.card I * ∏ i, biasedSymbolMass (w i) p (b i)) *
          optionWordOverlapSq w f (fun i => coloredTailApply side (halfActionOutput a i) (c i,b i)) by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro b _
        ring]
  congr 1
  rw [← Fintype.sum_prod_type (fun xy : (I → Bool) × (I → Bool × S) =>
    ((1/2:ℝ)^Fintype.card I * ∏ i, biasedSymbolMass (w i) p (xy.2 i)) *
      optionWordOverlapSq w f (fun i => coloredTailApply side (halfActionOutput a i) (xy.1 i,xy.2 i)))]
  apply Fintype.sum_equiv (pairWordEquiv I Bool (Bool × S))
  intro xy
  change (((1/2 : ℝ)^Fintype.card I) * ∏ i, biasedSymbolMass (w i) p (xy.2 i)) * _ =
    (∏ i, coloredTailMass (w i) p (xy.1 i,xy.2 i)) * _
  congr 1
  simp only [coloredTailMass,biasedSymbolMass,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]

 
theorem fixedTime_threeContinuation_bound {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (p k m : ℝ) (t N : ℕ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hk : 0 ≤ k) (htN : t ≤ N)
    (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (Success Raw Left Right : ColoredHistory I S t → Prop)
    (hm : m ≤ finiteEventMass (coloredHistoryMass w) Success)
    (hcover : ∀ h, Success h → Raw h ∨ Left h ∨ Right h)
    (hR : ∀ h, Raw h → k ≤ rawContinuationScore w f p h)
    (hL : ∀ h, Left h → k ≤ sideContinuationScore w f p false h)
    (hT : ∀ h, Right h → k ≤ sideContinuationScore w f p true h) :
    m*k/3 ≤ bernoulliMaskOverlapSq ((1/2)^(N+1)*p) w f := by
  let μ := coloredHistoryMass (t := t) w
  let d : ℝ := (1/2)^(N+1)*p
  let dt : ℝ := (1/2)^t*(p/2)
  let dr : ℝ := (1/2)^t*p
  have hμ (h : ColoredHistory I S t) : 0 ≤ μ h := coloredHistoryMass_nonneg w hw h
  have hdn : 0 ≤ d := by dsimp [d]; positivity
  have hdt : d ≤ dt := by
    have hpw : (1/2:ℝ)^N ≤ (1/2)^t :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) htN
    dsimp [d,dt]
    rw [pow_succ]
    have he : ((1/2:ℝ)^N * (1/2))*p = (1/2)^N*(p/2) := by ring
    rw [he]
    exact mul_le_mul_of_nonneg_right hpw (by positivity)
  have htr : dt ≤ dr :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hdr1 : dr ≤ 1 := by
    dsimp [dr]
    exact (mul_le_mul_of_nonneg_left hp1 (by positivity)).trans
      (by simpa using pow_le_one₀ (a := (1/2:ℝ)) (by norm_num) (by norm_num) (n := t))
  have hside (side : Bool) (A : ColoredHistory I S t → Prop)
      (hA : m/3 ≤ finiteEventMass μ A)
      (hs : ∀ h, A h → k ≤ sideContinuationScore w f p side h) :
      m*k/3 ≤ bernoulliMaskOverlapSq d w f := by
    have hb := finiteEventMass_mul_le_expectation μ A (sideContinuationScore w f p side) k
      hμ (sideContinuationScore_nonneg w f p side hp hp1 hw hw1) hs
    rw [sideContinuationScore_average w f p t side hw1] at hb
    rw [show m*k/3 = (m/3)*k by ring]
    exact ((mul_le_mul_of_nonneg_right hA hk).trans hb).trans
      (bernoulliMaskOverlapSq_anti d dt hdn hdt (htr.trans hdr1) w f hw hw1)
  rcases finiteEventMass_three_pigeonhole μ Success Raw Left Right hμ hcover m hm with h | h | h
  · have hb := finiteEventMass_mul_le_expectation μ Raw (rawContinuationScore w f p) k hμ
      (rawContinuationScore_nonneg w f p hp hp1 hw hw1) hR
    rw [rawContinuationScore_average w f p t hw1] at hb
    rw [show m*k/3 = (m/3)*k by ring]
    exact ((mul_le_mul_of_nonneg_right h hk).trans hb).trans
      (bernoulliMaskOverlapSq_anti d dr hdn (hdt.trans htr) hdr1 w f hw hw1)
  · exact hside false Left h hL
  · exact hside true Right h hT

 
theorem firstStopMass_average_eq_coloredHistoryEvent {I S State : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (step : State → HalfAction I S → State)
    (stop : State → Prop) (good : State → HalfAction I S → Prop)
    (init : (I → Bool) → State) (t : ℕ) :
    (∑ c : I → Bool, (1/2 : ℝ)^Fintype.card I *
      firstStopMass (fun _ => halfActionMass w) step stop good t (init c)) =
      finiteEventMass (coloredHistoryMass w)
        (fun h : ColoredHistory I S t => isFirstStopOnWord step stop good t (init h.1) h.2) := by
  classical
  rw [finiteEventMass,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  rw [firstStopMass_eq_actionWordSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : isFirstStopOnWord step stop good t (init c) a <;>
    simp [ha,coloredHistoryMass]

end Green17
end

-- Green17/ContinuationNormalization.lean
section
open scoped BigOperators
namespace Green17

theorem positive_sqrt_inv_sq {E : ℝ} (he : 0 < E) : (√E)⁻¹^2 = E⁻¹ := by
  rw [inv_pow,Real.sq_sqrt he.le]

theorem sqrt_inv_sq_lower_unscale {E L R : ℝ} (he : 0 < E)
    (h : L ≤ (√E)⁻¹^2 * R) : L*E ≤ R := by
  rw [positive_sqrt_inv_sq he, ← div_eq_inv_mul] at h
  exact (le_div_iff₀ he).mp h

theorem normalizedSwap_normalize {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i x, 0 ≤ w i x)
    (he : 0 < wordL2Energy w f) :
    HalfSwapState.normalizedSwap w (fun x => ((√(wordL2Energy w f))⁻¹:ℝ) * (f x : ℂ)) =
      HalfSwapState.normalizedSwap w f := by
  let F (x : I → S) := (((√(wordL2Energy w f))⁻¹:ℝ):ℂ) * f x
  have h := normalizedSwap_scale_unit w f hw he
  change HalfSwapState.normalizedSwap w F = _
  unfold HalfSwapState.normalizedSwap at ⊢
  rw [h.1, div_one, h.2]
  exact Real.sqrt_sq (normalizedSwap_nonneg w f hw)

theorem bernoulli_blockMean_scale {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (c p : ℝ) (hc : c ≠ 0)
    (hw : ∀ i x, 0 ≤ w i x) (h1 : ∀ i, ∑ x, w i x = 1) :
    (∑ a : {i : I // i ∉ m} → S, outsideWeight m w a *
      bernoulliMaskOverlapSq p (fun i : ↥m => w i.val) (sliceMask m a (fun y => (c:ℂ)*f y))) =
    c^2 * ∑ a : {i : I // i ∉ m} → S, outsideWeight m w a *
      bernoulliMaskOverlapSq p (fun i : ↥m => w i.val) (sliceMask m a f) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hh : sliceMask m a (fun y => (c:ℂ)*f y) = fun x => (c:ℂ)*sliceMask m a f x := rfl
  rw [hh,bernoulliMaskOverlapSq_scale (fun i : ↥m => w i.val) (sliceMask m a f) c p hc (fun i => hw i.val) (fun i => h1 i.val)]
  ring

theorem rawContinuationScore_at_memory {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (p : ℝ) (t : ℕ)
    (h1 : ∀ i, ∑ x, w i x = 1) (h : ColoredHistory I S t)
    (o : I → Option S) (ho : o = halfActionOutput h.2) :
    rawContinuationScore w f p h =
      bernoulliMaskOverlapSq p (fun i : HalfActive o => w i.val) (halfActiveSlice o f) := by
  subst o
  exact optionMerge_expectedOverlapSq p w f _ h1

theorem sideContinuationScore_at_memory {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (p : ℝ) (side : Bool) (t : ℕ)
    (h1 : ∀ i, ∑ x, w i x = 1) (h : ColoredHistory I S t)
    (o : I → Option S) (ho : o = halfActionOutput h.2) (m : Finset (HalfActive o))
    (hcolor : ∀ i : HalfActive o, i ∈ m ↔ h.1 i.val = side) :
    let v (i : HalfActive o) := w i.val
    let g := halfActiveSlice o f
    sideContinuationScore w f p side h =
      ∑ a : {i : HalfActive o // i ∉ m} → S, outsideWeight m v a *
        bernoulliMaskOverlapSq p (fun i : ↥m => v i.val) (sliceMask m a g) := by
  subst o
  exact coloredTail_expectedOverlapSq _ m h.1 side hcolor w f p h1

end Green17
end

-- Green17/SwapBandStep.lean
section
open scoped BigOperators
namespace Green17
open HalfSwapState
open Classical

set_option maxHeartbeats 2200000 in
theorem swapBandInverse_step (a s ρ C γ : ℝ) (N : ℕ)
    (ha : 0 < a) (has : a ≤ s) (hs : s < 98/100)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hρ₂ : ρ^2 = a/2)
    (hC : 0 < C) (hγ : 0 < γ) (hγa : γ ≤ a)
    (hcut : √γ ≤ ((ρ/1000)^2/48)*ρ) (hN : 2 ≤ (N:ℝ)*(γ^2/4))
    (heB : 1/C ≤ a*((ρ/1000)^2/6)/16) (heS : 1/C ≤ 1/1000)
    (IH : SwapBandInverse (s+1/C)) : SwapBandInverse s := by
  unfold SwapBandInverse at IH ⊢
  intro B hB
  let κ := (γ^2/8)/(C+γ^2/4+1)
  let U := κ^N
  let M := B/√U
  let l := √((ρ/1000)^2*ρ^4/10)
  let M' := 2*M+(M/l+N*M/ρ)
  let d₀ := min (1/2) (min l (ρ/√(N:ℝ)))
  have hNpos : 0 < (N:ℝ) := by
    by_contra! h
    have h0 : (N:ℝ) = 0 := le_antisymm h (by positivity)
    norm_num [h0] at hN
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hU : 0 < U := pow_pos hκ _
  have hM : 0 < M := div_pos hB (Real.sqrt_pos.mpr hU)
  have hl : 0 < l := by dsimp [l]; positivity
  have hM' : 0 < M' := by dsimp only [M']; positivity
  have hd₀ : 0 < d₀ := lt_min (by norm_num) (lt_min hl (by positivity))
  obtain ⟨p,L,hp,hp₁,hL,hIH⟩ := IH M' hM'
  let b := min 1 ((γ^2/2)*((γ^2/8)*U/((C+γ^2/4+1)*B^2)))
  let mass := b^N/(N+1 : ℝ)
  let k := L * U * min 1 (d₀^2)
  have hb : 0 < b := lt_min zero_lt_one (by positivity)
  have hm : 0 < mass := by dsimp only [mass]; positivity
  have hk : 0 < k := mul_pos (mul_pos hL hU) (lt_min zero_lt_one (sq_pos_of_pos hd₀))
  refine ⟨(1/2)^(N+1)*p, mass*k/3, by positivity, ?_, by positivity, ?_⟩
  · calc
      _ ≤ (1/2:ℝ)^(N+1)*1 := mul_le_mul_of_nonneg_left hp₁ (by positivity)
      _ ≤ 1 := by rw [mul_one]; exact pow_le_one₀ (by norm_num) (by norm_num)
  intro I S _ _ _ w f hw hw1 hf hE hscore
  letI : DecidableEq S := Classical.decEq S
  have hw0 (i : I) (x : S) := (hw i x).le
  have hEp : 0 < wordL2Energy w f := by rw [hE]; norm_num
  obtain ⟨t,ht,hmass⟩ := exists_averaged_good_stop w f C γ B N hw hw1 hC hγ hB hf hEp
  let A (h : ColoredHistory I S t) :=
    isFirstStopOnWord (next w f C γ hw) (Stop w f γ N) (IsGood w f C γ) t (initial h.1) h.2
  have hmA : mass ≤ finiteEventMass (coloredHistoryMass w) A := by
    rw [← firstStopMass_average_eq_coloredHistoryEvent]
    simpa only [hE,mul_one,U,κ,b,mass] using hmass
  let Raw (h : ColoredHistory I S t) := k ≤ rawContinuationScore w f p h
  let Left (h : ColoredHistory I S t) := k ≤ sideContinuationScore w f p false h
  let Right (h : ColoredHistory I S t) := k ≤ sideContinuationScore w f p true h
  apply fixedTime_threeContinuation_bound w f p k mass t N hp.le hp₁ hk.le ht hw0 hw1
    A Raw Left Right hmA _ (fun _ h => h) (fun _ h => h) (fun _ h => h)
  intro h hgood
  let z := actionWalk (next w f C γ hw) t (initial h.1) h.2
  let v := z.weights w
  let g := z.target f
  let E := wordL2Energy v g
  let c := (√E)⁻¹
  let F (x : HalfActive z.memory → S) := (c:ℂ)*g x
  have hmemo : z.memory = halfActionOutput h.2 := by
    have H := actionWalk_tracking_of_firstStop (next w f C γ hw) (Stop w f γ N)
      (IsGood w f C γ) (fun z : HalfSwapState I S => z.memory)
      (fun z a _ ha => next_memory w f C γ hw z a ha) t (initial h.1) h.2 hgood
    change z.memory = halfRun t (fun _ => none) h.2 at H
    exact H.trans (halfRun_initial _ _)
  have hcolor : z.TracksColors h.1 :=
    (actionWalk_terminal_of_firstStop (next w f C γ hw) (Stop w f γ N) (IsGood w f C γ)
      (TracksColors h.1) (fun z a hz _ ha => next_tracksColors w f C γ hw z a ha h.1 hz)
      t (initial h.1) (initial_tracksColors (S := S) h.1) h.2 hgood).1
  have hcolor' (i : HalfActive z.memory) : i ∈ z.splitᶜ ↔ h.1 i.val = false := by
    rw [Finset.mem_compl]
    exact (not_congr (hcolor i)).trans (by cases h.1 i.val <;> simp)
  obtain ⟨hUe,hEe,_,hFE,hFB,hbranch⟩ :=
    successful_terminal_improvement w f C γ ρ a s B N t hw hw1 hC hγ hγa hρ hρ₁ hρ₂ hcut
      ha has hs hscore heB heS hE hB.le hf ht hN h.1 h.2 hgood
  have hc : c ≠ 0 := (inv_pos.mpr (Real.sqrt_pos.mpr hEe)).ne'
  have hv i x : 0 ≤ v i x := hw0 i.val x
  have hv' i x : 0 < v i x := hw i.val x
  have hv1 i : ∑ x, v i x = 1 := hw1 i.val
  have hbraw : k ≤ L*E := by
    have H : L*U*min 1 (d₀^2) ≤ L*U :=
      mul_le_of_le_one_right (mul_nonneg hL.le hU.le) (min_le_left _ _)
    exact H.trans (mul_le_mul_of_nonneg_left hUe hL.le)
  have hbs (d : ℝ) (hd : d₀ ≤ d) : k ≤ (L*‖(d:ℂ)‖^2)*E := by
    have hd' : d₀^2 ≤ ‖(d:ℂ)‖^2 := by
      rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
      exact pow_le_pow_left₀ hd₀.le hd 2
    calc
      _ ≤ (L*U)*‖(d:ℂ)‖^2 := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hd') (mul_nonneg hL.le hU.le)
      _ = (L*‖(d:ℂ)‖^2)*U := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hUe (by positivity)
  have applyIH {J : Type} [Fintype J] [DecidableEq J]
      (w' : J → S → ℝ) (f' : (J → S) → ℂ)
      (hwp : ∀ i x, 0 < w' i x) (hw1' : ∀ i, ∑ x, w' i x = 1)
      (hB' : ∀ x, ‖f' x‖ ≤ M') (hE' : wordL2Energy w' f' = 1)
      (hq : (s+1/C)^2 ≤ wordSwapEnergy w' f' f') :
      L ≤ bernoulliMaskOverlapSq p w' f' := by
    apply hIH J S w' f' hwp hw1' hB' hE'
    unfold normalizedSwap
    rw [hE',div_one]
    exact (Real.le_sqrt (add_nonneg (ha.trans_le has).le (by positivity) : 0 ≤ s+1/C) (wordSwapEnergy_nonneg w' f' f' (fun i x => (hwp i x).le))).2 hq
  rcases hbranch with hRaw | hLeft | hRight
  · left
    have hq : s+1/C ≤ normalizedSwap v F := by
      exact hRaw.trans_eq (normalizedSwap_normalize v g hv hEe).symm
    have H := hIH (HalfActive z.memory) S v F hv' hv1 hFB hFE hq
    change L ≤ bernoulliMaskOverlapSq p v (fun x => (c:ℂ)*g x) at H
    rw [bernoulliMaskOverlapSq_scale v g c p hc hv hv1] at H
    have HR := sqrt_inv_sq_lower_unscale hEe H
    change k ≤ rawContinuationScore w f p h
    rw [rawContinuationScore_at_memory w f p t hw1 h z.memory hmemo]
    exact hbraw.trans HR
  · right; left
    obtain ⟨probe,H,d,hprobe,hunit,hq,hB',hd,_,hcol⟩ := hLeft
    have HI := applyIH (fun i : {i : HalfActive z.memory // i ∉ z.split} => v i.val) H
      (fun i => hv' i.val) (fun i => hv1 i.val) hB' hunit hq
    have HB := blockProbe_bernoulli_overlap_left z.split v F H probe (d:ℂ) p hp.le hp₁ hv hv1 hprobe hcol
    have HX := (mul_le_mul_of_nonneg_right HI (sq_nonneg ‖(d:ℂ)‖)).trans HB
    rw [bernoulli_blockMean_scale z.splitᶜ v g c p hc hv hv1] at HX
    change k ≤ sideContinuationScore w f p false h
    rw [sideContinuationScore_at_memory w f p false t hw1 h z.memory hmemo z.splitᶜ hcolor']
    exact (hbs d hd).trans (sqrt_inv_sq_lower_unscale hEe HX)
  · right; right
    obtain ⟨probe,H,d,hprobe,hunit,hq,hB',hd,_,hcol⟩ := hRight
    have HI := applyIH (fun i : ↥z.split => v i.val) H
      (fun i => hv' i.val) (fun i => hv1 i.val) hB' hunit hq
    have HB := blockProbe_bernoulli_overlap_right z.split v F H probe (d:ℂ) p hp.le hp₁ hv hv1 hprobe hcol
    have HX := (mul_le_mul_of_nonneg_right HI (sq_nonneg ‖(d:ℂ)‖)).trans HB
    rw [bernoulli_blockMean_scale z.split v g c p hc hv hv1] at HX
    change k ≤ sideContinuationScore w f p true h
    rw [sideContinuationScore_at_memory w f p true t hw1 h z.memory hmemo z.split hcolor]
    exact (hbs d hd).trans (sqrt_inv_sq_lower_unscale hEe HX)

 
theorem qualitativeSwapInverse (a : ℝ) (ha : 0 < a) : SwapBandInverse a := by
  by_cases h : 98/100 ≤ a
  · exact SwapBandInverse_near_base h
  · obtain ⟨ρ,C,γ,N,hρ,hρ₁,hρ₂,hC,hγ,hγa,hcut,hN,he,heB,heS⟩ :=
      exists_swap_induction_parameters a ha (by linarith)
    apply positive_score_band_descent SwapBandInverse a (98/100) (1/C) he
      (fun _ hs => SwapBandInverse_near_base hs)
    intro s has hs hIH
    exact swapBandInverse_step a s ρ C γ N ha has hs hρ hρ₁ hρ₂ hC hγ hγa hcut hN heB heS hIH

end Green17
end

-- Green17/TernaryLocalProductInverse.lean
section
open scoped BigOperators
namespace Green17
open Classical

theorem ternary_correlation_productWitness (ε : ℝ) (hε : 0 < ε) :
    ∃ l d μ : ℝ, 0 < l ∧ l < 1 ∧ 0 < d ∧ 0 < μ ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (f g h : (I → Sym3) → ℂ),
        (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
        ε ≤ ‖tensorCorr ternaryBaseMass g f h‖ →
        μ ≤ ∑ b : BernoulliRestriction I Sym3,
          if hasWordProductOverlap symUniform (maskSlice (fun i => b.1 i = true) f b.2) d
          then bernoulliRestrictionMass l symUniform b else 0 :=
  ternary_correlation_productWitness_of_swapInverse qualitativeSwapInverse ε hε

theorem ternary_correlation_unitPhaseWitness (ε : ℝ) (hε : 0 < ε) :
    ∃ l d μ : ℝ, 0 < l ∧ l < 1 ∧ 0 < d ∧ 0 < μ ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (f g h : (I → Sym3) → ℂ),
        (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
        ε ≤ ‖tensorCorr ternaryBaseMass g f h‖ →
        μ ≤ ∑ b : BernoulliRestriction I Sym3,
          if hasWordUnitPhaseOverlap symUniform (maskSlice (fun i => b.1 i = true) f b.2) d
          then bernoulliRestrictionMass l symUniform b else 0 :=
  ternary_correlation_unitPhaseWitness_of_swapInverse qualitativeSwapInverse ε hε

end Green17
end

-- Green17/LatentChildPhasePair.lean
section
open scoped BigOperators
namespace Green17.TernaryRestrictionPairLaw
open Classical
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem mem_maskFinset_iff (p : I → Bool) (i : I) :
    i ∈ maskFinset p ↔ p i = true := by simp [maskFinset]

omit [DecidableEq I] in
theorem childMask_subset (p c : I → Bool) : maskFinset (childMask p c) ⊆ maskFinset p := by
  intro i h
  simp [mem_maskFinset_iff, childMask] at h ⊢
  exact h.1

omit [DecidableEq I] in
noncomputable def oldExteriorFinset (p : I → Bool) (z : OldExterior p) :
    {i : I // i ∉ maskFinset p} → Letter :=
  fun i => z ⟨i.val, fun h => i.property ((mem_maskFinset_iff _ _).mpr h)⟩

omit [DecidableEq I] in
noncomputable def childFillFinset (p c : I → Bool) :
    ChildFill p c ≃ ({i : ↥(maskFinset p) // i.val ∉ maskFinset (childMask p c)} → Letter) where
  toFun x i := x ⟨⟨i.val.val,(mem_maskFinset_iff _ _).mp i.val.property⟩,
    fun h => i.property ((mem_maskFinset_iff _ _).mpr h)⟩
  invFun x i := x ⟨⟨i.val.val,(mem_maskFinset_iff _ _).mpr i.val.property⟩,
    fun h => i.property ((mem_maskFinset_iff _ _).mp h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem childPair_finset_compose (p c : I → Bool) (z : OldExterior p) (x y : ChildFill p c) :
    oldExteriorFinset (childMask p c) (fun i => ((childPair p c z x y).2 i).1) =
      maskComposeOutside (fun i => i ∈ maskFinset p) (fun i => i ∈ maskFinset (childMask p c))
        (oldExteriorFinset p z) (childFillFinset p c x) ∧
    oldExteriorFinset (childMask p c) (fun i => ((childPair p c z x y).2 i).2) =
      maskComposeOutside (fun i => i ∈ maskFinset p) (fun i => i ∈ maskFinset (childMask p c))
        (oldExteriorFinset p z) (childFillFinset p c y) := by
  constructor <;> funext i <;>
    by_cases h : p i.val = true <;>
      simp [oldExteriorFinset,childPair,maskComposeOutside,childFillFinset,h,mem_maskFinset_iff]

omit [DecidableEq I] in
noncomputable def latentPhasePairEvent
    (σ : Letter) (T : ℝ)
    (L : (m : Finset I) → ({i : I // i ∉ m} → Letter) → Finset (UnitPhaseWord I Letter))
    (b : BernoulliRestriction I (Letter × Letter)) : Prop :=
  ∃ Q ∈ L (maskFinset b.1) (oldExteriorFinset b.1 (fun i => (b.2 i).1)),
    ∃ R ∈ L (maskFinset b.1) (oldExteriorFinset b.1 (fun i => (b.2 i).2)),
      maskedPhaseDistance (maskFinset b.1) σ Q.val R.val ≤ 4*T

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
 
theorem latent_phase_pair_mass
    (ρ ε T : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hε : 0 ≤ ε) (σ : Letter)
    (f : (I → Letter) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (G : ∀ p : I → Bool, OldExterior p → Prop)
    (L : (m : Finset I) → ({i : I // i ∉ m} → Letter) → Finset (UnitPhaseWord I Letter))
    (hG : ∀ p z, G p z → ∃ P : UnitPhaseWord I Letter,
      ε ≤ phaseSliceScore (fun i => i ∈ maskFinset p) (fun _ => ternaryNoiseWeight) f
        P.val (oldExteriorFinset p z))
    (hL : ∀ (m : Finset I) (z : {i : I // i ∉ m} → Letter) (P : UnitPhaseWord I Letter),
      ε/2 ≤ phaseSliceScore (fun i => i ∈ m) (fun _ => ternaryNoiseWeight) f P.val z →
        ∃ Q ∈ L m z, maskedPhaseDistance m σ P.val Q.val ≤ T) :
    (ε/2)^2 * (∑ p : I → Bool, bernoulliWordMass ρ p *
      ∑ z : OldExterior p, uniformWord z * (if G p z then 1 else 0)) ≤
      ∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
        (if latentPhasePairEvent σ T L (optionAsRestriction (fun i => outcome (a i))) then 1 else 0) := by
  apply latentWord_event_lower ρ _ hρ hρ1 G (latentPhasePairEvent σ T L)
  intro p c z hgood
  obtain ⟨P,hP⟩ := hG p z hgood
  have h := child_phase_pair_mass (maskFinset p) (maskFinset (childMask p c))
    (childMask_subset p c) σ (fun _ => ternaryNoiseWeight) f P (oldExteriorFinset p z)
      ε T (L (maskFinset (childMask p c))) hε
      (fun _ _ => by norm_num [ternaryNoiseWeight])
      (fun _ => by simp [ternaryNoiseWeight]) hf hP (fun z => hL _ z P)
  refine h.trans_eq ?_
  symm
  let : Fintype ↥(maskFinset p) := Subtype.fintype (fun i : I => i ∈ maskFinset p)
  let e := childFillFinset p c
  apply Fintype.sum_equiv e
  intro x
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv e
  intro y
  have hcomp := childPair_finset_compose p c z x y
  change uniformWord x * (uniformWord y *
      (if latentPhasePairEvent σ T L (childPair p c z x y) then 1 else 0)) = _
  have hEvent :
      latentPhasePairEvent σ T L (childPair p c z x y) ↔
        ∃ Q ∈ L (maskFinset (childMask p c))
          (maskComposeOutside (fun i => i ∈ maskFinset p) (fun i => i ∈ maskFinset (childMask p c))
            (oldExteriorFinset p z) (e x)),
        ∃ R ∈ L (maskFinset (childMask p c))
          (maskComposeOutside (fun i => i ∈ maskFinset p) (fun i => i ∈ maskFinset (childMask p c))
            (oldExteriorFinset p z) (e y)),
        maskedPhaseDistance (maskFinset (childMask p c)) σ Q.val R.val ≤ 4*T := by
    unfold latentPhasePairEvent
    change (∃ Q ∈ L (maskFinset (childMask p c))
        (oldExteriorFinset (childMask p c) (fun i => ((childPair p c z x y).2 i).1)),
      ∃ R ∈ L (maskFinset (childMask p c))
        (oldExteriorFinset (childMask p c) (fun i => ((childPair p c z x y).2 i).2)),
        maskedPhaseDistance (maskFinset (childMask p c)) σ Q.val R.val ≤ 4*T) ↔ _
    rw [hcomp.1,hcomp.2]
  have hweight (w : ChildFill p c) : uniformWord w =
      ∏ i : {i : ↥(maskFinset p) // i.val ∉ maskFinset (childMask p c)}, ternaryNoiseWeight (e w i) := by
    unfold uniformWord
    refine Fintype.prod_equiv ?_ _ _ ?_
    · exact {
        toFun := fun i => ⟨⟨i.val.val,(mem_maskFinset_iff _ _).mpr i.val.property⟩,
          fun h => i.property ((mem_maskFinset_iff _ _).mp h)⟩
        invFun := fun i => ⟨⟨i.val.val,(mem_maskFinset_iff _ _).mp i.val.property⟩,
          fun h => i.property ((mem_maskFinset_iff _ _).mpr h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · intro i
      rfl
  rw [hweight x,hweight y]
  by_cases he : latentPhasePairEvent σ T L (childPair p c z x y)
  · simp only [he, hEvent.mp he, ite_true, mul_one]
  · rw [ite_eq_right (mt hEvent.mpr he)]
    simp only [he,ite_false,mul_zero]

end Green17.TernaryRestrictionPairLaw
end

-- Green17/LocalPhaseSourceMass.lean
section
open scoped BigOperators
namespace Green17
open Classical TernaryRestrictionPairLaw

theorem phaseSliceScore_bool_eq {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (a : I → Bool) (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (z : Exterior a → S) :
    phaseSliceScore (fun i => a i = true) w f P z =
      phaseSliceScore (fun i => i ∈ maskFinset a) w f P (maskExteriorWord a z) := by
  have h (i : I) : a i = true ↔ i ∈ maskFinset a := by simp [maskFinset]
  have e := phaseSliceScore_congr_restrict (fun i => a i = true) (fun i => i ∈ maskFinset a) h w f P z
  refine e.trans ?_
  congr 1

theorem boolSection_unitOverlap_exists {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (a : I → Bool) (w : I → S → ℝ) (f : (I → S) → ℂ) (z : Exterior a → S) (τ : ℝ) :
    hasWordUnitPhaseOverlap (fun i : {i : I // a i = true} => w i.val)
      (maskSlice (fun i => a i = true) f z) τ ↔
        ∃ P : UnitPhaseWord I S, τ ≤ phaseSliceScore (fun i => i ∈ maskFinset a) w f P.val
          (maskExteriorWord a z) := by
  constructor
  · rintro ⟨P,hP,hc⟩
    let Q (i : I) (s : S) := if hi : a i = true then P ⟨i,hi⟩ s else 1
    have hQ (i : I) (s : S) : ‖Q i s‖ = 1 := by
      unfold Q
      split
      · exact hP _ _
      · exact norm_one
    refine ⟨⟨Q,hQ⟩,?_⟩
    rw [← phaseSliceScore_bool_eq]
    unfold phaseSliceScore
    have he : (fun i : {i : I // a i = true} => Q i.val) = P := by
      funext i s
      simp [Q, i.property]
    simpa only [he] using hc
  · rintro ⟨P,hc⟩
    refine ⟨fun i => P.val i.val,fun i => P.property i.val,?_⟩
    rw [← phaseSliceScore_bool_eq] at hc
    exact hc

theorem local_unit_witness_mass_source {n : ℕ} (r τ : ℝ) (f : (Fin n → Fin 3) → ℂ) :
    (∑ b : BernoulliRestriction (Fin n) (Fin 3),
      if hasWordUnitPhaseOverlap (fun i => symUniform (I := Fin n) i.val)
        (maskSlice (fun i => b.1 i = true) f b.2) τ
      then bernoulliRestrictionMass r symUniform b else 0) =
    ∑ a : Fin n → Bool, bernoulliWordMass r a *
      ∑ z : OldExterior a, uniformWord z *
        (if ∃ P : UnitPhaseWord (Fin n) (Fin 3),
          τ ≤ phaseSliceScore (fun i => i ∈ maskFinset a) symUniform f P.val (maskExteriorWord a z)
         then 1 else 0) := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  have h := boolSection_unitOverlap_exists a (symUniform (I := Fin n)) f z τ
  by_cases he : ∃ P : UnitPhaseWord (Fin n) (Fin 3),
      τ ≤ phaseSliceScore (fun i => i ∈ maskFinset a) symUniform f P.val (maskExteriorWord a z)
  · rw [ite_eq_left (h.mpr he),ite_eq_left he,mul_one]
    unfold bernoulliRestrictionMass uniformWord
    rfl
  · rw [ite_eq_right (fun hv => he (h.mp hv)),ite_eq_right he,mul_zero,mul_zero]

end Green17
end

-- Green17/TernaryGlobalInverse.lean
section
open scoped BigOperators
namespace Green17
open Classical TernaryRestrictionPairLaw PhaseModulatedStability GlobalFixedPhase

private theorem radius_nonneg (η δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ -Real.log δ/(η^2/4) :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos hδ.le hδ1)) (by positivity)

private theorem phase_list_parameters (t : ℝ) (ht : 0 < t) :
    ∃ Δ : ℝ, 0 < Δ ∧ Δ < t^2 ∧ Δ ≤ 1 := by
  let Δ := min (1/2 : ℝ) (t^2/2)
  exact ⟨Δ,lt_min (by norm_num) (by positivity),
    (min_le_right _ _).trans_lt (by nlinarith [sq_pos_of_pos ht]),
    (min_le_left _ _).trans (by norm_num)⟩

set_option maxHeartbeats 1400000 in

 
theorem ternary_correlation_global_low_degree (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (f g h : (Fin n → Fin 3) → ℂ),
        (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
        ε ≤ ‖tensorCorr ternaryBaseMass g f h‖ →
        ∃ P : UnitPhaseWord (Fin n) (Fin 3), (∀ i, P.val i 0 = 1) ∧
          δ ≤ ∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ d),
            ternaryComplexCoefficientEnergy (modulate f P.val) k := by
  obtain ⟨ρ,τ,μ,hρ,hρ1,hτ,hμ,Hlocal⟩ := ternary_correlation_unitPhaseWitness ε hε
  let t := τ/2
  have ht : 0 < t := by positivity
  obtain ⟨Δ,hΔ,hgap,hΔ1⟩ := phase_list_parameters t ht
  obtain ⟨Δ',hΔ',hgap',hΔ1'⟩ := phase_list_parameters (t/2) (by positivity)
  let η : ℝ := 1/3
  let T := -Real.log Δ/(η^2/4)
  let T' := -Real.log Δ'/(η^2/4)
  have hT : 0 ≤ T := radius_nonneg η Δ hΔ hΔ1
  have hT' : 0 ≤ T' := radius_nonneg η Δ' hΔ' hΔ1'
  let N := ⌈1/(t^2-Δ)⌉₊+1
  let N' := ⌈1/((t/2)^2-Δ')⌉₊+1
  have hN : 0 < N := by omega
  let e := (τ/2)^2*μ
  have he : 0 < e := by positivity
  obtain ⟨K,q,hK,hq,Hsource⟩ := source_exterior_frequent_phase ρ (4*T) e N hN
    hρ hρ1 (by positivity) he
  have hmass : 0 < e/(2*(N:ℝ)^2) := div_pos he (by positivity)
  obtain ⟨d,δ,hδ,Hglobal⟩ := ternary_low_degree_of_frequent_parents (0:Fin 3) N'
    (ρ/2) (e/(2*(N:ℝ)^2)) t q K T' (by positivity) (by linarith) hmass ht hq hK hT'
  refine ⟨d,δ,hδ,?_⟩
  intro n f g h hf hg hh hcor
  let w : Fin n → Fin 3 → ℝ := fun _ => ternaryNoiseWeight
  let U := UnitPhaseWord (Fin n) (Fin 3)
  have hη : 0 < η := by norm_num [η]
  have hw (i : Fin n) (a : Fin 3) : η ≤ w i a := le_rfl
  have hw1 (i : Fin n) : ∑ a, w i a = 1 := by norm_num [w,ternaryNoiseWeight]
  obtain ⟨L,hL⟩ := exists_section_phase_lists η t Δ (0:Fin 3) w f hη ht hΔ hgap hw hw1 hf
  obtain ⟨L',hL'⟩ := exists_section_phase_lists η (t/2) Δ' (0:Fin 3) w f
    hη (by positivity) hΔ' hgap' hw hw1 hf
  have hList' (m : Finset (Fin n)) (z : {i : Fin n // i ∉ m} → Fin 3) :
      ∃ A : Finset U, A.card ≤ N' ∧ ∀ P : U,
        t/2 ≤ phaseSliceScore (fun i => i ∈ m) w f P.val z →
          ∃ Q ∈ A, maskedPhaseDistance m 0 P.val Q.val ≤ T' := by
    refine ⟨L' m z,?_,(hL' m z).2.2⟩
    have W := (hL' m z).1.trans (Nat.le_ceil (1/((t/2)^2-Δ')))
    have H : (L' m z).card ≤ ⌈1/((t/2)^2-Δ')⌉₊ := by exact_mod_cast W
    exact H.trans (Nat.le_succ _)
  apply Hglobal n f hf hList'
  let S := (a : Fin n → Bool) × (Exterior a → Letter)
  let localList (a : S) := L (maskFinset a.1) (maskExteriorWord a.1 a.2)
  have hList (a : S) : (localList a).card ≤ N := by
    have W := (hL (maskFinset a.1) (maskExteriorWord a.1 a.2)).1.trans (Nat.le_ceil (1/(t^2-Δ)))
    have H : (localList a).card ≤ ⌈1/(t^2-Δ)⌉₊ := by exact_mod_cast W
    exact H.trans (Nat.le_succ _)
  let dummy : U := ⟨fun _ _ => 1,fun _ _ => norm_one⟩
  obtain ⟨list,hlist⟩ := exists_slot_paddedShortlist localList dummy N hList
  let slots (a : Fin n → Bool) (x : Exterior a → Letter) := list ⟨a,x⟩
  let Good (a : Fin n → Bool) (x : Exterior a → Letter) := (localList ⟨a,x⟩).Nonempty
  refine Hsource n t 0 f slots Good ?_ ?_
  · intro a x hgood j
    have hl : slots a x j ∈ localList ⟨a,x⟩ := (hlist ⟨a,x⟩ _).mpr ⟨hgood,j,rfl⟩
    exact (hL (maskFinset a) (maskExteriorWord a x)).2.1 _ hl
  · let G (a : Fin n → Bool) (z : OldExterior a) := ∃ P : U,
      τ ≤ phaseSliceScore (fun i => i ∈ maskFinset a) w f P.val (maskExteriorWord a z)
    have hgood : μ ≤ ∑ p : Fin n → Bool, bernoulliWordMass ρ p *
        ∑ z : OldExterior p, uniformWord z * (if G p z then 1 else 0) := by
      exact (Hlocal f g h hf hg hh hcor).trans_eq (local_unit_witness_mass_source ρ τ f)
    have hP := latent_phase_pair_mass ρ τ T hρ.le hρ1.le hτ.le 0 f hf G L
      (fun p z hz => by
        obtain ⟨P,hP⟩ := hz
        exact ⟨P,hP⟩)
      (fun m z P hP => (hL m z).2.2 P hP)
    apply ((mul_le_mul_of_nonneg_left hgood (sq_nonneg (τ/2))).trans hP).trans
    apply Finset.sum_le_sum
    intro a _
    let o := optionAsRestriction (fun i => outcome (a i))
    let x := fun i => (o.2 i).1
    let y := fun i => (o.2 i).2
    by_cases hp : latentPhasePairEvent 0 T L o
    · obtain ⟨P,hPm,Q,hQm,hPQ⟩ := hp
      have hmP : P ∈ localList ⟨o.1,x⟩ := hPm
      have hmQ : Q ∈ localList ⟨o.1,y⟩ := hQm
      obtain ⟨hx,j,hj⟩ := (hlist ⟨o.1,x⟩ P).mp hmP
      obtain ⟨hy,k,hk⟩ := (hlist ⟨o.1,y⟩ Q).mp hmQ
      have hE : Good o.1 x ∧ Good o.1 y ∧ ∃ j k,
          maskedPhaseDistance (maskFinset o.1) 0 (slots o.1 x j).val (slots o.1 y k).val ≤ 4*T := by
        refine ⟨hx,hy,j,k,?_⟩
        change maskedPhaseDistance (maskFinset o.1) 0 (list ⟨o.1,x⟩ j).val (list ⟨o.1,y⟩ k).val ≤ _
        rwa [hj,hk]
      have hp' : latentPhasePairEvent 0 T L o := ⟨P,hPm,Q,hQm,hPQ⟩
      rw [ite_eq_left hp',ite_eq_left hE,mul_one]
    · rw [ite_eq_right hp,mul_zero]
      split
      · apply Finset.prod_nonneg
        intro i _
        unfold sourceMass
        refine mul_nonneg (mul_nonneg ?_ (by norm_num)) ?_
        · cases (a i).1 <;> simp [bernoulliBitMass,hρ.le,hρ1.le]
        · split
          · norm_num [ternaryNoiseWeight]
          · split <;> norm_num [ternaryNoiseWeight]
      · exact le_rfl

end Green17
end

-- Green17/TernaryLowDegreeProjection.lean
section
open scoped BigOperators
namespace Green17
open Classical PhaseModulatedStability

noncomputable def complexTernaryMode {n : ℕ} (k x : Fin n → Fin 3) : ℂ :=
  (ternaryWordScore k x : ℂ)

noncomputable def complexTernaryCoeff {n : ℕ} (f : (Fin n → Fin 3) → ℂ)
    (k : Fin n → Fin 3) : ℂ :=
  finiteWeightedInner (tensorWordMass ternaryNoiseWeight) f (complexTernaryMode k)

noncomputable def ternaryDegreeProject {n : ℕ}
    (D : ℕ) (f : (Fin n → Fin 3) → ℂ) (x : Fin n → Fin 3) : ℂ :=
  ∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ D),
    complexTernaryCoeff f k * complexTernaryMode k x

theorem complexTernaryMode_orthogonal {n : ℕ} (k l : Fin n → Fin 3) :
    finiteWeightedInner (tensorWordMass ternaryNoiseWeight) (complexTernaryMode k) (complexTernaryMode l) =
      if k = l then 1 else 0 := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) (ternaryWordScore_orthogonal k l)
  simpa [finiteWeightedInner,complexTernaryMode,Complex.ofReal_sum,Complex.ofReal_mul,apply_ite] using h

theorem complexTernaryCoeff_norm_sq {n : ℕ} (f : (Fin n → Fin 3) → ℂ) (k : Fin n → Fin 3) :
    ‖complexTernaryCoeff f k‖^2 = ternaryComplexCoefficientEnergy f k := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  have hr : (complexTernaryCoeff f k).re = ternaryWordCoeff (fun x => (f x).re) k := by
    unfold complexTernaryCoeff finiteWeightedInner ternaryWordCoeff
    simp only [Complex.re_sum,Complex.re_ofReal_mul,complexTernaryMode]
    apply Finset.sum_congr rfl
    intro x _
    rw [show star (ternaryWordScore k x : ℂ) = (ternaryWordScore k x : ℂ) from Complex.conj_ofReal _]
    simp [Complex.mul_re,mul_assoc]
  have hi : (complexTernaryCoeff f k).im = ternaryWordCoeff (fun x => (f x).im) k := by
    unfold complexTernaryCoeff finiteWeightedInner ternaryWordCoeff
    simp only [Complex.im_sum,Complex.im_ofReal_mul,complexTernaryMode]
    apply Finset.sum_congr rfl
    intro x _
    rw [show star (ternaryWordScore k x : ℂ) = (ternaryWordScore k x : ℂ) from Complex.conj_ofReal _]
    simp [Complex.mul_im,mul_assoc]
  rw [hr,hi]
  unfold ternaryComplexCoefficientEnergy
  ring

theorem finiteWeightedInner_sum_right_set {X K : Type*} [Fintype X]
    (w : X → ℝ) (f : X → ℂ) (u : K → ℂ) (v : K → X → ℂ) (s : Finset K) :
    finiteWeightedInner w f (fun x => ∑ k ∈ s, u k * v k x) =
      ∑ k ∈ s, star (u k) * finiteWeightedInner w f (v k) := by
  unfold finiteWeightedInner
  simp only [star_sum,star_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem finiteWeightedInner_sum_left_set {X K : Type*} [Fintype X]
    (w : X → ℝ) (f : X → ℂ) (u : K → ℂ) (v : K → X → ℂ) (s : Finset K) :
    finiteWeightedInner w (fun x => ∑ k ∈ s, u k * v k x) f =
      ∑ k ∈ s, u k * finiteWeightedInner w (v k) f := by
  unfold finiteWeightedInner
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem ternaryProject_pairing {n : ℕ} (D : ℕ) (f : (Fin n → Fin 3) → ℂ) :
    finiteWeightedInner (tensorWordMass ternaryNoiseWeight) f (ternaryDegreeProject D f) =
      ((∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ D),
        ternaryComplexCoefficientEnergy f k : ℝ) : ℂ) := by
  unfold ternaryDegreeProject
  rw [finiteWeightedInner_sum_right_set,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k _
  change star (complexTernaryCoeff f k) * complexTernaryCoeff f k = _
  rw [← complexTernaryCoeff_norm_sq,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  rfl

theorem ternaryProject_inner_mode {n : ℕ} (D : ℕ) (f : (Fin n → Fin 3) → ℂ)
    (k : Fin n → Fin 3) :
    finiteWeightedInner (tensorWordMass ternaryNoiseWeight) (ternaryDegreeProject D f) (complexTernaryMode k) =
      if ternaryWordDegree k ≤ D then complexTernaryCoeff f k else 0 := by
  unfold ternaryDegreeProject
  rw [finiteWeightedInner_sum_left_set]
  simp only [complexTernaryMode_orthogonal,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_filter,
    Finset.mem_univ,true_and]

theorem ternaryProject_norm {n : ℕ} (D : ℕ) (f : (Fin n → Fin 3) → ℂ) :
    (∑ x, tensorWordMass ternaryNoiseWeight x * ‖ternaryDegreeProject D f x‖^2) =
      (∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ D), ternaryComplexCoefficientEnergy f k) := by
  apply Complex.ofReal_injective
  rw [← finiteWeightedInner_self]
  conv_lhs => arg 3; unfold ternaryDegreeProject
  rw [finiteWeightedInner_sum_right_set,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [ternaryProject_inner_mode,ite_eq_left (Finset.mem_filter.mp hk).2,
    ← complexTernaryCoeff_norm_sq,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  rfl

theorem modulated_inner_eq_product {n : ℕ} (f L : (Fin n → Fin 3) → ℂ) (P : Fin n → Fin 3 → ℂ) :
    finiteWeightedInner (tensorWordMass ternaryNoiseWeight) (modulate f P) L =
      finiteWeightedInner (tensorWordMass ternaryNoiseWeight) f (fun x => L x * wordProductTest P x) := by
  unfold finiteWeightedInner modulate
  apply Finset.sum_congr rfl
  intro x _
  rw [star_mul]
  ring

theorem ternaryProject_norm_le_one {n : ℕ} (D : ℕ) (f : (Fin n → Fin 3) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∑ x, tensorWordMass ternaryNoiseWeight x * ‖ternaryDegreeProject D f x‖^2 ≤ 1 := by
  rw [ternaryProject_norm]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_).trans ?_
  · intro k _ _
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  · rw [ternaryComplexEnergy_parseval]
    have hw : ∑ x : Fin n → Fin 3, tensorWordMass ternaryNoiseWeight x = 1 := by
      unfold tensorWordMass
      rw [← Fintype.prod_sum]
      have h : ∑ x : Fin 3, ternaryNoiseWeight x = 1 := by norm_num [ternaryNoiseWeight]
      simp [h]
    rw [← hw]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right
      (Finset.prod_nonneg (fun i _ => by norm_num [ternaryNoiseWeight]))
      (pow_le_one₀ (norm_nonneg _) (hf x))

 
theorem ternary_global_inverse_product_correlation (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (f g h : (Fin n → Fin 3) → ℂ),
        (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
        ε ≤ ‖tensorCorr ternaryBaseMass g f h‖ →
        ∃ P : UnitPhaseWord (Fin n) (Fin 3), ∃ L : (Fin n → Fin 3) → ℂ,
          (∀ i, P.val i 0 = 1) ∧
          (∀ k, D < ternaryWordDegree k → complexTernaryCoeff L k = 0) ∧
          (∑ x, tensorWordMass ternaryNoiseWeight x * ‖L x‖^2) ≤ 1 ∧
          δ ≤ ‖finiteWeightedInner (tensorWordMass ternaryNoiseWeight) f
            (fun x => L x * wordProductTest P.val x)‖ := by
  obtain ⟨D,δ,hδ,H⟩ := ternary_correlation_global_low_degree ε hε
  refine ⟨D,δ,hδ,?_⟩
  intro n f g h hf hg hh hcor
  obtain ⟨P,hP,hE⟩ := H n f g h hf hg hh hcor
  let F := modulate f P.val
  let L := ternaryDegreeProject D F
  refine ⟨P,L,hP,?_,?_,?_⟩
  · intro k hk
    unfold complexTernaryCoeff L
    rw [ternaryProject_inner_mode,ite_eq_right hk.not_ge]
  · exact ternaryProject_norm_le_one D F
      (fun x => (norm_modulate f P.val P.property x).trans_le (hf x))
  · rw [← modulated_inner_eq_product]
    change δ ≤ ‖finiteWeightedInner _ F (ternaryDegreeProject D F)‖
    rw [ternaryProject_pairing,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hδ.le.trans hE)]
    exact hE

end Green17
end
