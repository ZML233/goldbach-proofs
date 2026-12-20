import Mathlib.Algebra.BigOperators.Fin
import Conjectures.BenGreen.BinaryStepCount.Pack030

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/PotentialPeelArithmetic.lean
section
namespace Green17

 
theorem peel_and_restrict_potential_gain {C γ s E G G' newPotential : ℝ}
    (hE : 0 < E) (hpeel : G' ≤ G-γ^2*E/2)
    (hrestrict : (C*s-G')/E-γ^2/4 ≤ newPotential) :
    (C*s-G)/E+γ^2/4 ≤ newPotential := by
  have H : (C*s-G)/E+γ^2/2 ≤ (C*s-G')/E := by
    apply (le_div_iff₀ hE).2
    have hcancel : (C*s-G)/E*E = C*s-G := div_mul_cancel₀ _ hE.ne'
    rw [add_mul, hcancel]
    nlinarith
  linarith

 
theorem potential_gain_iterate (N : ℕ) (Φ : ℕ → ℝ) (r : ℝ)
    (hΦ : ∀ n < N, Φ n + r ≤ Φ (n+1)) :
    Φ 0 + (N : ℝ)*r ≤ Φ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hb := ih (fun n hn => hΦ n (Nat.lt_succ_of_lt hn))
      have hc := hΦ N (Nat.lt_succ_self N)
      push_cast
      linarith

end Green17
end

-- Green17/MaskRestrictionPotential.lean
section
open scoped BigOperators
namespace Green17

def outsideInsideEquiv {I : Type*} [DecidableEq I] (m : Finset I) :
    ({i : I // i ∉ m} ⊕ ↥m) ≃ I :=
  (Equiv.sumComm _ _).trans (Equiv.sumCompl (fun i => i ∈ m))

@[simp] theorem outsideInsideEquiv_inl {I : Type*} [DecidableEq I] (m : Finset I)
    (i : {i : I // i ∉ m}) : outsideInsideEquiv m (Sum.inl i) = i.1 := rfl

@[simp] theorem outsideInsideEquiv_inr {I : Type*} [DecidableEq I] (m : Finset I)
    (i : ↥m) : outsideInsideEquiv m (Sum.inr i) = i.1 := rfl

theorem wordReindex_outsideInside {I S : Type*} [DecidableEq I] (m : Finset I)
    (z : {i : I // i ∉ m} → S) (x : ↥m → S) :
    wordReindex (outsideInsideEquiv m) (Sum.elim z x) = (maskWords m).symm (x,z) := by
  let e := outsideInsideEquiv m
  funext i
  by_cases h : i ∈ m
  · have he : (outsideInsideEquiv m).symm i = Sum.inr ⟨i,h⟩ := e.symm_apply_eq.mpr rfl
    simp only [wordReindex_apply,maskWords,Equiv.symm_mk,Equiv.coe_fn_mk,he,h,dite_true,Sum.elim_inr]
  · have he : (outsideInsideEquiv m).symm i = Sum.inl ⟨i,h⟩ := e.symm_apply_eq.mpr rfl
    simp only [wordReindex_apply,maskWords,Equiv.symm_mk,Equiv.coe_fn_mk,he,h,dite_false,Sum.elim_inl]

 
theorem mask_restriction_potential_mass {I S : Type} [Fintype I] [Fintype S] [DecidableEq I]
    (m : Finset I) (w : I → S → ℝ) (f g : (I → S) → ℂ) (C δ B : ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (hC : 0 < C) (hδ : 0 < δ) (hB : 0 < B) (hf : ∀ x, ‖f x‖ ≤ B)
    (hfE : 0 < wordL2Energy w f) :
    let v : ↥m → S → ℝ := fun i => w i.1
    let E := wordL2Energy w f
    let G := wordL2Energy w g
    let e (z : {i : I // i ∉ m} → S) := wordL2Energy v (sliceMask m z f)
    let d (z : {i : I // i ∉ m} → S) := wordL2Energy v (sliceMask m z g)
    let s (z : {i : I // i ∉ m} → S) :=
      √(wordSwapEnergy v (sliceMask m z f) (sliceMask m z f))
    let Φ := (C*√(wordSwapEnergy w f f)-G)/E
    let K := C+2*δ+G/E
    δ*E/(K*B^2) ≤ ∑ z, if Φ-2*δ ≤ (C*s z-d z)/e z ∧ δ*E/K ≤ e z
      then outsideWeight m w z else 0 := by
  classical
  let e := outsideInsideEquiv m
  let W (i : {i : I // i ∉ m} ⊕ ↥m) := w (e i)
  let F (h : (I → S) → ℂ) (x : ({i : I // i ∉ m} ⊕ ↥m) → S) := h (wordReindex e x)
  have hRi (x : ({i : I // i ∉ m} ⊕ ↥m) → S) :
      (wordReindex e.symm).symm x = wordReindex e x := by funext i; rfl
  have hL (h : (I → S) → ℂ) : wordL2Energy W (F h) = wordL2Energy w h := by
    simpa only [W,F,hRi,Equiv.symm_symm] using wordL2Energy_reindex e.symm w h
  have hS : wordSwapEnergy W (F f) (F f) = wordSwapEnergy w f f := by
    simpa only [W,F,hRi,Equiv.symm_symm] using wordSwapEnergy_reindex e.symm w f f
  have hRestr (h : (I → S) → ℂ) (z : {i : I // i ∉ m} → S) :
      restrictSumLeft (F h) z = sliceMask m z h := by
    funext x
    simp only [restrictSumLeft,F,e,wordReindex_outsideInside,sliceMask]
  have H := word_restriction_potential_mass W (F f) (F g) C δ B
    (fun i a => hw (e i) a) (fun i => hw₁ (e i)) hC hδ hB
    (fun x => hf (wordReindex e x)) (by rwa [hL])
  dsimp only at H ⊢
  simp_rw [hL, hS, hRestr] at H
  simp only [W,e,outsideInsideEquiv_inl,outsideInsideEquiv_inr,outsideWeight] at H ⊢
  refine H.trans_eq ?_
  apply Finset.sum_congr rfl
  intro z _
  split <;> simp_all

end Green17
end

-- Green17/SwapIterationStep.lean
section
open scoped BigOperators
namespace Green17

noncomputable def swapResidualPotential {I S : Type*} [Fintype I] [Fintype S]
    [DecidableEq I] (w : I → S → ℝ) (f G : (I → S) → ℂ) (C : ℝ) : ℝ :=
  (C * √(wordSwapEnergy w f f) - wordL2Energy w (fun x => f x-G x)) / wordL2Energy w f

theorem mask_restriction_select {I S : Type} [Fintype I] [Fintype S] [DecidableEq I]
    (m : Finset I) (w : I → S → ℝ) (f g : (I → S) → ℂ) (C δ B : ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (hC : 0 < C) (hδ : 0 < δ) (hB : 0 < B) (hf : ∀ x, ‖f x‖ ≤ B)
    (hfE : 0 < wordL2Energy w f) :
    let v : ↥m → S → ℝ := fun i => w i.1
    let E := wordL2Energy w f
    let G := wordL2Energy w g
    let e (z : {i : I // i ∉ m} → S) := wordL2Energy v (sliceMask m z f)
    let d (z : {i : I // i ∉ m} → S) := wordL2Energy v (sliceMask m z g)
    let s (z : {i : I // i ∉ m} → S) :=
      √(wordSwapEnergy v (sliceMask m z f) (sliceMask m z f))
    ∃ z, 0 < outsideWeight m w z ∧
      (C*√(wordSwapEnergy w f f)-G)/E-2*δ ≤ (C*s z-d z)/e z ∧
      δ*E/(C+2*δ+G/E) ≤ e z := by
  classical
  dsimp only
  let H := C + 2*δ + wordL2Energy w g / wordL2Energy w f
  have hH : 0 < H := by
    have hn := div_nonneg (wordL2Energy_nonneg w g hw) hfE.le
    dsimp only [H]
    linarith
  let Q (z : {i : I // i ∉ m} → S) :=
    (C*√(wordSwapEnergy w f f)-wordL2Energy w g)/wordL2Energy w f-2*δ ≤
      (C*√(wordSwapEnergy (fun i => w i.1) (sliceMask m z f) (sliceMask m z f))-
        wordL2Energy (fun i => w i.1) (sliceMask m z g)) /
        wordL2Energy (fun i => w i.1) (sliceMask m z f) ∧
    δ*wordL2Energy w f/H ≤ wordL2Energy (fun i => w i.1) (sliceMask m z f)
  change ∃ z, 0 < outsideWeight m w z ∧ Q z
  have hmass := mask_restriction_potential_mass m w f g C δ B hw hw₁ hC hδ hB hf hfE
  have hpos : 0 < δ*wordL2Energy w f/(H*B^2) :=
    div_pos (mul_pos hδ hfE) (mul_pos hH (sq_pos_of_pos hB))
  by_contra hn
  have hz (z : {i : I // i ∉ m} → S) : (if Q z then outsideWeight m w z else 0) ≤ 0 := by
    by_cases h : Q z
    · simpa [h] using le_of_not_gt (fun hp : 0 < outsideWeight m w z => hn ⟨z,hp,h⟩)
    · simp [h]
  have hnon := Finset.sum_nonpos (s := Finset.univ) (fun z _ => hz z)
  exact (not_le_of_gt hpos) (hmass.trans hnon)

 
theorem swap_iteration_success_branch {I S : Type} [Fintype I] [Fintype S] [DecidableEq I]
    (s t : Finset I) (w : I → S → ℝ) (f G : (I → S) → ℂ) (r : ℕ)
    (C γ B : ℝ) (hw : ∀ i a, 0 < w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (hC : 0 < C) (hγ : 0 < γ) (hB : 0 < B) (hf : ∀ x, ‖f x‖ ≤ B)
    (hfE : 0 < wordL2Energy w f) (hr : MaskRankLE r s G)
    (hD : wordL2Energy w (fun x => f x-G x) ≤ wordL2Energy w f)
    (hbig : γ*wordL2Energy w f ≤ √(wordSwapEnergy w (fun x => f x-G x) (fun x => f x-G x)))
    (ht : wordSwapEnergy w (fun x => f x-G x) (fun x => f x-G x) / 2 ≤
      maskEnergy t w (fun x => f x-G x) (fun x => f x-G x)) :
    let m := agreementMask s t
    let w' : ↥m → S → ℝ := fun i => w i.1
    ∃ (z : {i : I // i ∉ m} → S) (G' : (↥m → S) → ℂ),
      0 < outsideWeight m w z ∧ MaskRankLE (r+1) (pullMask m s) G' ∧
      (γ^2/8)*wordL2Energy w f/(C+γ^2/4+1) ≤ wordL2Energy w' (sliceMask m z f) ∧
      swapResidualPotential w f G C + γ^2/4 ≤
        swapResidualPotential w' (sliceMask m z f) G' C ∧
      wordL2Energy w' (fun x => sliceMask m z f x - G' x) ≤ wordL2Energy w' (sliceMask m z f) := by
  classical
  let E := wordL2Energy w f
  let D (x : I → S) := f x-G x
  let R := wordL2Energy w D
  let q := wordSwapEnergy w D D
  let δ := γ^2/8
  have hw₀ (i x) : 0 ≤ w i x := (hw i x).le
  have hR : 0 < R := (mul_pos hγ hfE).trans_le
    (hbig.trans (sqrt_wordSwapEnergy_le_L2 w D hw₀))
  have hq : γ^2*E^2 ≤ q := by
    have H := pow_le_pow_left₀ (mul_nonneg hγ.le hfE.le) hbig 2
    rw [mul_pow, Real.sq_sqrt (wordSwapEnergy_nonneg w D D hw₀)] at H
    exact H
  obtain ⟨c,a,b,hc,hc₂,hres⟩ := high_mask_quantitative_peel t w D hw hR ht
  let P (x : I → S) := (c:ℂ) * (a (maskWords t x).2 * b (maskWords t x).1)
  let D' (x : I → S) := D x - P x
  have hP : MaskRankLE 1 t P := by
    have hfun : P = fun x => b (maskWords t x).1 * ((c:ℂ) * a (maskWords t x).2) := by
      funext x
      dsimp only [P]
      ring
    rw [hfun]
    exact maskRankLE_one t b (fun y => (c : ℂ) * a y)
  have hdrop : wordL2Energy w D' ≤ R-γ^2*E/2 := by
    have H : γ^2*E/2 ≤ q/(2*R) := by
      apply (le_div_iff₀ (mul_pos (by norm_num) hR)).2
      have hh := mul_le_mul_of_nonneg_left hD (mul_nonneg (sq_nonneg γ) hfE.le)
      dsimp only [E,R,D,q] at hh hq ⊢
      nlinarith
    change wordL2Energy w D' = R-c^2 at hres
    rw [hres]
    linarith [H.trans hc₂]
  let m := agreementMask s t
  let w' : ↥m → S → ℝ := fun i => w i.1
  have hδ : 0 < δ := div_pos (sq_pos_of_pos hγ) (by norm_num)
  obtain ⟨z,hz,hpot,he'⟩ := mask_restriction_select m w f D' C δ B hw₀ hw₁ hC hδ hB hf hfE
  let f' := sliceMask m z f
  let Q := sliceMask m z (fun x => G x+P x)
  have hQ : MaskRankLE (r+1) (pullMask m s) Q := maskRankLE_agreement_add s t r 1 z G P hr hP
  obtain ⟨G',hG',hopt,henergy⟩ := optimalMaskRank (pullMask m s) w' f'
    (fun i a => hw i.1 a) (r+1)
  have he0 : 0 ≤ wordL2Energy w D' := wordL2Energy_nonneg w D' hw₀
  have hratio : wordL2Energy w D'/E ≤ 1 := by
    apply (div_le_iff₀ hfE).2
    rw [one_mul]
    change R ≤ E at hD
    linarith [mul_nonneg (sq_nonneg γ) hfE.le]
  have hden : 0 < C+2*δ+wordL2Energy w D'/E := by
    linarith [div_nonneg he0 hfE.le]
  have hden' : C+2*δ+wordL2Energy w D'/E ≤ C+γ^2/4+1 := by
    dsimp only [δ]
    linarith
  have hElower : δ*E/(C+γ^2/4+1) ≤ wordL2Energy w' f' :=
    (div_le_div_of_nonneg_left (mul_nonneg hδ.le hfE.le) hden hden').trans he'
  have hE' : 0 < wordL2Energy w' f' :=
    (div_pos (mul_pos hδ hfE) (hden.trans_le hden')).trans_le hElower
  have hD' : (fun x => f' x-Q x) = sliceMask m z D' := by
    funext x
    dsimp only [f',Q,D',D,sliceMask]
    ring
  have hh := hopt Q hQ
  rw [hD'] at hh
  have hprec :
      (C*√(wordSwapEnergy w' f' f')-wordL2Energy w' (sliceMask m z D'))/wordL2Energy w' f' ≤
        swapResidualPotential w' f' G' C := by
    unfold swapResidualPotential
    exact div_le_div_of_nonneg_right (sub_le_sub_left hh _) hE'.le
  have hp' : (C*√(wordSwapEnergy w f f)-wordL2Energy w D')/E-γ^2/4 ≤
      swapResidualPotential w' f' G' C := by
    have hid : 2*δ = γ^2/4 := by dsimp [δ]; ring
    rw [hid] at hpot
    exact hpot.trans hprec
  refine ⟨z,G',hz,hG',hElower,?_,henergy⟩
  exact peel_and_restrict_potential_gain hfE hdrop hp'

 
theorem iteration_high_mask_mass {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I]
    (w : I → S → ℝ) (f D : (I → S) → ℂ) (γ : ℝ)
    (hw : ∀ i a, 0 < w i a) (hγ : 0 < γ) (hE : 0 < wordL2Energy w f)
    (hD : wordL2Energy w D ≤ wordL2Energy w f)
    (hbig : γ*wordL2Energy w f ≤ √(wordSwapEnergy w D D)) :
    γ^2/2 ≤ ∑ t : Finset I, if wordSwapEnergy w D D/2 ≤ maskEnergy t w D D
      then (Fintype.card (Finset I) : ℝ)⁻¹ else 0 := by
  have hw₀ (i x) : 0 ≤ w i x := (hw i x).le
  have hDpos : 0 < wordL2Energy w D :=
    (mul_pos hγ hE).trans_le (hbig.trans (sqrt_wordSwapEnergy_le_L2 w D hw₀))
  have hq := pow_le_pow_left₀ (mul_nonneg hγ.le hE.le) hbig 2
  rw [mul_pow, Real.sq_sqrt (wordSwapEnergy_nonneg w D D hw₀)] at hq
  have H : γ^2/2 ≤ wordSwapEnergy w D D/(2*wordL2Energy w D^2) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hDpos))).2
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hDpos.le hD 2) (sq_nonneg γ)
    nlinarith
  exact H.trans (high_mask_mass w D hw hDpos)

theorem iteration_high_mask_exists {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I]
    (w : I → S → ℝ) (f D : (I → S) → ℂ) (γ : ℝ)
    (hw : ∀ i a, 0 < w i a) (hγ : 0 < γ) (hE : 0 < wordL2Energy w f)
    (hD : wordL2Energy w D ≤ wordL2Energy w f)
    (hbig : γ*wordL2Energy w f ≤ √(wordSwapEnergy w D D)) :
    ∃ t : Finset I, wordSwapEnergy w D D/2 ≤ maskEnergy t w D D := by
  by_contra hn
  push Not at hn
  have H := iteration_high_mask_mass w f D γ hw hγ hE hD hbig
  simp [not_le.mpr (hn _)] at H
  exact (not_le_of_gt (div_pos (sq_pos_of_pos hγ) (by norm_num))) H

end Green17
end

-- Green17/SwapIterationProbability.lean
section
open scoped BigOperators
namespace Green17

def isGoodFrozenStep {I S : Type} [Fintype I] [Fintype S] [DecidableEq I]
    (s t : Finset I) (w : I → S → ℝ) (f G : (I → S) → ℂ) (r : ℕ) (C γ : ℝ)
    (z : {i : I // i ∉ agreementMask s t} → S) : Prop :=
  let m := agreementMask s t
  let w' : ↥m → S → ℝ := fun i => w i.1
  let f' := sliceMask m z f
  ∃ G' : (↥m → S) → ℂ,
    MaskRankLE (r+1) (pullMask m s) G' ∧
    (γ^2/8)*wordL2Energy w f/(C+γ^2/4+1) ≤ wordL2Energy w' f' ∧
    swapResidualPotential w f G C + γ^2/4 ≤ swapResidualPotential w' f' G' C ∧
    wordL2Energy w' (fun x => f' x-G' x) ≤ wordL2Energy w' f'

open Classical

 
theorem frozen_step_success_mass {I S : Type} [Fintype I] [Fintype S] [DecidableEq I]
    (s t : Finset I) (w : I → S → ℝ) (f G : (I → S) → ℂ) (r : ℕ)
    (C γ B : ℝ) (hw : ∀ i a, 0 < w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (hC : 0 < C) (hγ : 0 < γ) (hB : 0 < B) (hf : ∀ x, ‖f x‖ ≤ B)
    (hfE : 0 < wordL2Energy w f) (hr : MaskRankLE r s G)
    (hD : wordL2Energy w (fun x => f x-G x) ≤ wordL2Energy w f)
    (hbig : γ*wordL2Energy w f ≤ √(wordSwapEnergy w (fun x => f x-G x) (fun x => f x-G x)))
    (ht : wordSwapEnergy w (fun x => f x-G x) (fun x => f x-G x) / 2 ≤
      maskEnergy t w (fun x => f x-G x) (fun x => f x-G x)) :
    let m := agreementMask s t
    (γ^2/8)*wordL2Energy w f/((C+γ^2/4+1)*B^2) ≤
      ∑ z : {i : I // i ∉ m} → S, if isGoodFrozenStep s t w f G r C γ z
        then outsideWeight m w z else 0 := by
  classical
  let E := wordL2Energy w f
  let D (x : I → S) := f x-G x
  let R := wordL2Energy w D
  let q := wordSwapEnergy w D D
  let δ := γ^2/8
  have hw₀ (i x) : 0 ≤ w i x := (hw i x).le
  have hR : 0 < R := (mul_pos hγ hfE).trans_le
    (hbig.trans (sqrt_wordSwapEnergy_le_L2 w D hw₀))
  have hq : γ^2*E^2 ≤ q := by
    have H := pow_le_pow_left₀ (mul_nonneg hγ.le hfE.le) hbig 2
    rw [mul_pow, Real.sq_sqrt (wordSwapEnergy_nonneg w D D hw₀)] at H
    exact H
  obtain ⟨c,a,b,hc,hc₂,hres⟩ := high_mask_quantitative_peel t w D hw hR ht
  let P (x : I → S) := (c:ℂ) * (a (maskWords t x).2 * b (maskWords t x).1)
  let D' (x : I → S) := D x - P x
  have hP : MaskRankLE 1 t P := by
    have hfun : P = fun x => b (maskWords t x).1 * ((c:ℂ) * a (maskWords t x).2) := by
      funext x
      dsimp only [P]
      ring
    rw [hfun]
    exact maskRankLE_one t b (fun y => (c : ℂ) * a y)
  have hdrop : wordL2Energy w D' ≤ R-γ^2*E/2 := by
    have H : γ^2*E/2 ≤ q/(2*R) := by
      apply (le_div_iff₀ (mul_pos (by norm_num) hR)).2
      have hh := mul_le_mul_of_nonneg_left hD (mul_nonneg (sq_nonneg γ) hfE.le)
      dsimp only [E,R,D,q] at hh hq ⊢
      nlinarith
    change wordL2Energy w D' = R-c^2 at hres
    rw [hres]
    linarith [H.trans hc₂]
  let m := agreementMask s t
  let w' : ↥m → S → ℝ := fun i => w i.1
  have hδ : 0 < δ := div_pos (sq_pos_of_pos hγ) (by norm_num)
  let A (z : {i : I // i ∉ m} → S) :=
    (C*√(wordSwapEnergy w f f)-wordL2Energy w D')/E-2*δ ≤
      (C*√(wordSwapEnergy w' (sliceMask m z f) (sliceMask m z f))-
        wordL2Energy w' (sliceMask m z D'))/wordL2Energy w' (sliceMask m z f) ∧
    δ*E/(C+2*δ+wordL2Energy w D'/E) ≤ wordL2Energy w' (sliceMask m z f)
  have hgood (z : {i : I // i ∉ m} → S) (hz : A z) : isGoodFrozenStep s t w f G r C γ z := by
    obtain ⟨hpot,he'⟩ := hz
    let f' := sliceMask m z f
    let Q := sliceMask m z (fun x => G x+P x)
    have hQ : MaskRankLE (r+1) (pullMask m s) Q := maskRankLE_agreement_add s t r 1 z G P hr hP
    obtain ⟨G',hG',hopt,henergy⟩ := optimalMaskRank (pullMask m s) w' f'
      (fun i a => hw i.1 a) (r+1)
    have he0 : 0 ≤ wordL2Energy w D' := wordL2Energy_nonneg w D' hw₀
    have hratio : wordL2Energy w D'/E ≤ 1 := by
      apply (div_le_iff₀ hfE).2
      rw [one_mul]
      change R ≤ E at hD
      linarith [mul_nonneg (sq_nonneg γ) hfE.le]
    have hden : 0 < C+2*δ+wordL2Energy w D'/E := by
      linarith [div_nonneg he0 hfE.le]
    have hden' : C+2*δ+wordL2Energy w D'/E ≤ C+γ^2/4+1 := by
      dsimp only [δ]
      linarith
    have hElower : δ*E/(C+γ^2/4+1) ≤ wordL2Energy w' f' :=
      (div_le_div_of_nonneg_left (mul_nonneg hδ.le hfE.le) hden hden').trans he'
    have hE' : 0 < wordL2Energy w' f' :=
      (div_pos (mul_pos hδ hfE) (hden.trans_le hden')).trans_le hElower
    have hD' : (fun x => f' x-Q x) = sliceMask m z D' := by
      funext x
      dsimp only [f',Q,D',D,sliceMask]
      ring
    have hh := hopt Q hQ
    rw [hD'] at hh
    have hprec :
        (C*√(wordSwapEnergy w' f' f')-wordL2Energy w' (sliceMask m z D'))/wordL2Energy w' f' ≤
          swapResidualPotential w' f' G' C := by
      unfold swapResidualPotential
      exact div_le_div_of_nonneg_right (sub_le_sub_left hh _) hE'.le
    have hp' : (C*√(wordSwapEnergy w f f)-wordL2Energy w D')/E-γ^2/4 ≤
        swapResidualPotential w' f' G' C := by
      have hid : 2*δ = γ^2/4 := by dsimp [δ]; ring
      rw [hid] at hpot
      exact hpot.trans hprec
    refine ⟨G',hG',hElower,?_,henergy⟩
    exact peel_and_restrict_potential_gain hfE hdrop hp'
  have hmass := mask_restriction_potential_mass m w f D' C δ B hw₀ hw₁ hC hδ hB hf hfE
  have he₀ : 0 ≤ wordL2Energy w D' := wordL2Energy_nonneg w D' hw₀
  have hratio : wordL2Energy w D'/E ≤ 1 := by
    apply (div_le_iff₀ hfE).2
    rw [one_mul]
    change R ≤ E at hD
    linarith [mul_nonneg (sq_nonneg γ) hfE.le]
  have hden : 0 < C+2*δ+wordL2Energy w D'/E := by linarith [div_nonneg he₀ hfE.le]
  have hden' : C+2*δ+wordL2Energy w D'/E ≤ C+γ^2/4+1 := by dsimp only [δ]; linarith
  have hbound : δ*E/((C+γ^2/4+1)*B^2) ≤ δ*E/((C+2*δ+wordL2Energy w D'/E)*B^2) :=
    div_le_div_of_nonneg_left (mul_nonneg hδ.le hfE.le) (mul_pos hden (sq_pos_of_pos hB))
      (mul_le_mul_of_nonneg_right hden' (sq_nonneg _))
  apply hbound.trans
  refine hmass.trans ?_
  apply Finset.sum_le_sum
  intro z _
  change (if A z then outsideWeight m w z else 0) ≤
    (if isGoodFrozenStep s t w f G r C γ z then outsideWeight m w z else 0)
  have hm : 0 ≤ outsideWeight m w z := Finset.prod_nonneg fun i _ => hw₀ i.1 _
  by_cases hz : A z
  · simp [hz,hgood z hz]
  · by_cases hg : isGoodFrozenStep s t w f G r C γ z <;> simp [hz,hg,hm]

 
theorem swap_iteration_success_mass {I S : Type} [Fintype I] [Fintype S] [DecidableEq I]
    (s : Finset I) (w : I → S → ℝ) (f G : (I → S) → ℂ) (r : ℕ)
    (C γ B : ℝ) (hw : ∀ i a, 0 < w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (hC : 0 < C) (hγ : 0 < γ) (hB : 0 < B) (hf : ∀ x, ‖f x‖ ≤ B)
    (hfE : 0 < wordL2Energy w f) (hr : MaskRankLE r s G)
    (hD : wordL2Energy w (fun x => f x-G x) ≤ wordL2Energy w f)
    (hbig : γ*wordL2Energy w f ≤ √(wordSwapEnergy w (fun x => f x-G x) (fun x => f x-G x))) :
    (γ^2/2)*((γ^2/8)*wordL2Energy w f/((C+γ^2/4+1)*B^2)) ≤
      ∑ t : Finset I, (Fintype.card (Finset I) : ℝ)⁻¹ *
        ∑ z : {i : I // i ∉ agreementMask s t} → S, if isGoodFrozenStep s t w f G r C γ z
          then outsideWeight (agreementMask s t) w z else 0 := by
  classical
  let p : ℝ := (Fintype.card (Finset I) : ℝ)⁻¹
  let L := (γ^2/8)*wordL2Energy w f/((C+γ^2/4+1)*B^2)
  let D (x : I → S) := f x-G x
  let High (t : Finset I) := wordSwapEnergy w D D / 2 ≤ maskEnergy t w D D
  let Prob (t : Finset I) :=
    ∑ z : {i : I // i ∉ agreementMask s t} → S,
      if isGoodFrozenStep s t w f G r C γ z then outsideWeight (agreementMask s t) w z else 0
  have hp : 0 ≤ p := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hL : 0 ≤ L := by
    have hM : 0 ≤ C+γ^2/4+1 := by linarith [sq_nonneg γ]
    exact div_nonneg (mul_nonneg (div_nonneg (sq_nonneg γ) (by norm_num)) hfE.le)
      (mul_nonneg hM (sq_nonneg B))
  have hzero (t) : 0 ≤ Prob t := Finset.sum_nonneg fun z _ => by
    split
    · exact Finset.prod_nonneg fun i _ => (hw i.1 _).le
    · exact le_rfl
  have hhigh : γ^2/2 ≤ ∑ t, if High t then p else 0 :=
    iteration_high_mask_mass w f D γ hw hγ hfE hD hbig
  change (γ^2/2)*L ≤ ∑ t, p*Prob t
  calc
    _ ≤ (∑ t, if High t then p else 0)*L := mul_le_mul_of_nonneg_right hhigh hL
    _ = ∑ t, (if High t then p else 0)*L := Finset.sum_mul _ _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro t _
      by_cases ht : High t
      · have hl : L ≤ Prob t :=
          frozen_step_success_mass s t w f G r C γ B hw hw₁ hC hγ hB hf hfE hr hD hbig ht
        simp only [ht,ite_true]
        exact mul_le_mul_of_nonneg_left hl hp
      · simp only [ht,ite_false,zero_mul]
        exact mul_nonneg hp (hzero t)

end Green17
end

-- Green17/SwapTerminationArithmetic.lean
section
namespace Green17

 
theorem swap_terminal_score {C score₀ score residual γ : ℝ} (t : ℕ)
    (hC : 0 < C) (hr : 0 ≤ residual)
    (h : C*score₀-1+(t:ℝ)*(γ^2/4) ≤ C*score-residual) :
    score₀-1/C ≤ score ∧
      (2 ≤ (t:ℝ)*(γ^2/4) → score₀+1/C ≤ score) := by
  have ht : 0 ≤ (t : ℝ)*(γ^2/4) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sq_nonneg _) (by norm_num))
  have h1 : 1/C*C = 1 := div_mul_cancel₀ _ hC.ne'
  constructor
  · apply le_of_mul_le_mul_right _ hC
    rw [sub_mul,h1]
    nlinarith
  · intro h2
    apply le_of_mul_le_mul_right _ hC
    rw [add_mul,h1]
    nlinarith

 
theorem retained_energy_iterate (N : ℕ) (E : ℕ → ℝ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hstep : ∀ j < N, κ*E j ≤ E (j+1)) :
    κ^N * E 0 ≤ E N := by
  induction N with
  | zero => simp
  | succ N ih =>
      have h := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
      calc
        _ = κ*(κ^N*E 0) := by rw [pow_succ]; ring
        _ ≤ κ*E N := mul_le_mul_of_nonneg_left h hκ
        _ ≤ _ := hstep N (Nat.lt_succ_self _)

end Green17
end

-- Green17/AdaptiveSuccess.lean
section
open scoped BigOperators
namespace Green17
open Classical

 
noncomputable def adaptiveSuccessMass {State Z : Type*} [Fintype Z]
    (p : State → Z → ℝ) (step : State → Z → State)
    (stop : State → Prop) (good : State → Z → Prop) : ℕ → State → ℝ
  | 0, _ => 1
  | n+1, s => if stop s then 1 else
      ∑ z, if good s z then p s z * adaptiveSuccessMass p step stop good n (step s z) else 0

theorem adaptiveSuccessMass_bounds {State Z : Type*} [Fintype Z]
    (p : State → Z → ℝ) (step : State → Z → State)
    (stop : State → Prop) (good : State → Z → Prop)
    (hp : ∀ s z, 0 ≤ p s z) (hp₁ : ∀ s, ∑ z, p s z = 1)
    (n : ℕ) (s : State) :
    0 ≤ adaptiveSuccessMass p step stop good n s ∧ adaptiveSuccessMass p step stop good n s ≤ 1 := by
  induction n generalizing s with
  | zero => exact ⟨zero_le_one,le_rfl⟩
  | succ n ih =>
    rw [adaptiveSuccessMass]
    split
    · exact ⟨zero_le_one,le_rfl⟩
    constructor
    · apply Finset.sum_nonneg
      intro z _
      split
      · exact mul_nonneg (hp s z) (ih (step s z)).1
      · exact le_rfl
    · rw [← hp₁ s]
      apply Finset.sum_le_sum
      intro z _
      split
      · exact mul_le_of_le_one_right (hp s z) (ih (step s z)).2
      · exact hp s z

 
theorem adaptiveSuccessMass_ge_pow {State Z : Type*} [Fintype Z]
    (p : State → Z → ℝ) (step : State → Z → State) (stop : State → Prop)
    (good : State → Z → Prop) (Inv : State → Prop) (b : ℝ)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1) (hp : ∀ s z, 0 ≤ p s z)
    (hstep : ∀ s, Inv s → ¬ stop s → b ≤ ∑ z, if good s z then p s z else 0)
    (hInv : ∀ s z, Inv s → ¬ stop s → good s z → Inv (step s z))
    (n : ℕ) (s : State) (hs : Inv s) :
    b^n ≤ adaptiveSuccessMass p step stop good n s := by
  induction n generalizing s with
  | zero => simp [adaptiveSuccessMass]
  | succ n ih =>
    rw [adaptiveSuccessMass]
    split
    · exact pow_le_one₀ hb hb₁
    · rename_i hstop
      calc
        _ = b*b^n := by rw [pow_succ']
        _ ≤ (∑ z, if good s z then p s z else 0)*b^n :=
          mul_le_mul_of_nonneg_right (hstep s hs hstop) (pow_nonneg hb _)
        _ = ∑ z, (if good s z then p s z else 0)*b^n := Finset.sum_mul _ _ _
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro z _
          by_cases h : good s z
          · simp only [h,ite_true]
            exact mul_le_mul_of_nonneg_left (ih _ (hInv s z hs hstop h)) (hp s z)
          · simp [h]

end Green17
end

-- Green17/AdaptiveStoppingTime.lean
section
open scoped BigOperators
namespace Green17
open Classical

noncomputable def firstStopMass {State Z : Type*} [Fintype Z]
    (p : State → Z → ℝ) (step : State → Z → State)
    (stop : State → Prop) (good : State → Z → Prop) : ℕ → State → ℝ
  | 0, s => if stop s then 1 else 0
  | n+1, s => if stop s then 0 else
      ∑ z, if good s z then p s z * firstStopMass p step stop good n (step s z) else 0

theorem firstStopMass_nonneg {State Z : Type*} [Fintype Z]
    (p : State → Z → ℝ) (step : State → Z → State) (stop : State → Prop)
    (good : State → Z → Prop) (hp : ∀ s z, 0 ≤ p s z)
    (n : ℕ) (s : State) : 0 ≤ firstStopMass p step stop good n s := by
  induction n generalizing s with
  | zero => rw [firstStopMass]; split <;> norm_num
  | succ n ih =>
    rw [firstStopMass]
    split
    · rfl
    · apply Finset.sum_nonneg
      intro z _
      split
      · exact mul_nonneg (hp s z) (ih _)
      · rfl

 
def stopsBy {State Z : Type*} (step : State → Z → State)
    (stop : State → Prop) (good : State → Z → Prop) : ℕ → State → Prop
  | 0, s => stop s
  | n+1, s => ¬stop s → ∀ z, good s z → stopsBy step stop good n (step s z)

theorem adaptiveSuccessMass_eq_sum_firstStopMass {State Z : Type*} [Fintype Z]
    (p : State → Z → ℝ) (step : State → Z → State) (stop : State → Prop)
    (good : State → Z → Prop) (n : ℕ) (s : State)
    (h : stopsBy step stop good n s) :
    adaptiveSuccessMass p step stop good n s =
      ∑ t ∈ Finset.range (n+1), firstStopMass p step stop good t s := by
  induction n generalizing s with
  | zero => simpa [adaptiveSuccessMass, firstStopMass] using (show stop s from h)
  | succ n ih =>
    rw [adaptiveSuccessMass, Finset.sum_range_succ']
    by_cases hs : stop s
    · simp [hs, firstStopMass]
    · rw [ite_eq_right hs]
      simp only [firstStopMass, hs, ite_false, add_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : good s z
      · simp only [hz, ite_true, ← Finset.mul_sum]
        rw [ih _ (h hs z hz)]
      · simp [hz]

theorem exists_firstStopMass_ge {State Z : Type*} [Fintype Z]
    (p : State → Z → ℝ) (step : State → Z → State) (stop : State → Prop)
    (good : State → Z → Prop) (n : ℕ) (s : State)
    (h : stopsBy step stop good n s) (b : ℝ)
    (hb : b ≤ adaptiveSuccessMass p step stop good n s) :
    ∃ t ≤ n, b / (n+1 : ℝ) ≤ firstStopMass p step stop good t s := by
  rw [adaptiveSuccessMass_eq_sum_firstStopMass p step stop good n s h] at hb
  by_contra! hc
  have hlt : (∑ t ∈ Finset.range (n+1), firstStopMass p step stop good t s) <
      ∑ _t ∈ Finset.range (n+1), b / (n+1 : ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_add_one)
    intro t ht
    exact hc t (Nat.le_of_lt_succ (Finset.mem_range.mp ht))
  have hn : (n+1 : ℝ) ≠ 0 := by positivity
  simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, hn,
    mul_comm (n+1 : ℝ)] at hlt
  exact (not_lt_of_ge hb) hlt

 
theorem stopsBy_of_potential_cap {State Z : Type*}
    (step : State → Z → State) (stop : State → Prop) (good : State → Z → Prop)
    (Inv : State → Prop) (V : State → ℝ) (C d : ℝ)
    (hcap : ∀ s, Inv s → ¬stop s → V s ≤ C)
    (hg : ∀ s z, Inv s → ¬stop s → good s z →
      Inv (step s z) ∧ V s + d ≤ V (step s z))
    (n : ℕ) (s : State) (hs : Inv s) (hV : C < V s + n*d) :
    stopsBy step stop good n s := by
  induction n generalizing s with
  | zero =>
    change stop s
    by_contra hn
    have h := hcap s hs hn
    simpa using (not_lt_of_ge h) (by simpa using hV)
  | succ n ih =>
    intro hstop z hz
    obtain ⟨hInv,hgain⟩ := hg s z hs hstop hz
    apply ih _ hInv
    push_cast at hV
    linarith

 
theorem exists_firstStopMass_ge_pow_of_potential_cap {State Z : Type*} [Fintype Z]
    (p : State → Z → ℝ) (step : State → Z → State) (stop : State → Prop)
    (good : State → Z → Prop) (Inv : State → Prop) (V : State → ℝ) (C d b : ℝ)
    (hcap : ∀ s, Inv s → ¬stop s → V s ≤ C)
    (hg : ∀ s z, Inv s → ¬stop s → good s z →
      Inv (step s z) ∧ V s + d ≤ V (step s z))
    (hb : 0 ≤ b) (hb₁ : b ≤ 1) (hp : ∀ s z, 0 ≤ p s z)
    (hstep : ∀ s, Inv s → ¬ stop s → b ≤ ∑ z, if good s z then p s z else 0)
    (n : ℕ) (s : State) (hs : Inv s) (hV : C < V s + n*d) :
    ∃ t ≤ n, b^n / (n+1 : ℝ) ≤ firstStopMass p step stop good t s := by
  apply exists_firstStopMass_ge p step stop good n s
    (stopsBy_of_potential_cap step stop good Inv V C d hcap hg n s hs hV)
  exact adaptiveSuccessMass_ge_pow p step stop good Inv b hb hb₁ hp hstep
    (fun x z hx hstop hz => (hg x z hx hstop hz).1) n s hs

end Green17
end

-- Green17/AdaptiveActionLaw.lean
section
open scoped BigOperators
namespace Green17
open Classical

def actionWordConsEquiv (Z : Type*) (n : ℕ) :
    (Fin (n+1) → Z) ≃ Z × (Fin n → Z) where
  toFun a := (a 0, fun j => a j.succ)
  invFun a := Fin.cons a.1 a.2
  left_inv a := by
    funext j
    exact Fin.cases (by simp) (fun k => by simp) j
  right_inv a := by ext <;> simp

def isFirstStopOnWord {State Z : Type*}
    (step : State → Z → State) (stop : State → Prop) (good : State → Z → Prop) :
    (t : ℕ) → State → (Fin t → Z) → Prop
  | 0, s, _ => stop s
  | t+1, s, a => ¬stop s ∧ good s (a 0) ∧
      isFirstStopOnWord step stop good t (step s (a 0)) (fun j => a j.succ)

theorem firstStopMass_eq_actionWordSum {State Z : Type*} [Fintype Z]
    (q : Z → ℝ) (step : State → Z → State) (stop : State → Prop)
    (good : State → Z → Prop) (t : ℕ) (s : State) :
    firstStopMass (fun _ => q) step stop good t s =
      ∑ a : Fin t → Z, if isFirstStopOnWord step stop good t s a
        then ∏ j, q (a j) else 0 := by
  induction t generalizing s with
  | zero =>
    simp only [firstStopMass, isFirstStopOnWord, Finset.univ_eq_empty,
      Finset.prod_empty, Fintype.sum_unique]
  | succ t ih =>
    rw [firstStopMass]
    rw [Fintype.sum_equiv (actionWordConsEquiv Z t) _
      (fun a => if ¬stop s ∧ good s a.1 ∧
        isFirstStopOnWord step stop good t (step s a.1) a.2
        then q a.1 * ∏ j, q (a.2 j) else 0) (fun a => by
          simp [actionWordConsEquiv, isFirstStopOnWord, Fin.prod_univ_succ] <;> split <;> simp [*])]
    rw [Fintype.sum_prod_type]
    by_cases hs : stop s
    · simp [hs]
    · rw [ite_eq_right hs]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : good s z
      · simp only [hs, not_false_eq_true, hz, true_and, ite_true, ih]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        split <;> simp [*]
      · simp [hz]

theorem firstStopMass_mul_le_actionWordExpectation {State Z : Type*} [Fintype Z]
    (q : Z → ℝ) (step : State → Z → State) (stop : State → Prop)
    (good : State → Z → Prop) (t : ℕ) (s : State) (L : ℝ)
    (F : (Fin t → Z) → ℝ) (hq : ∀ z, 0 ≤ q z) (hF : ∀ a, 0 ≤ F a)
    (hstop : ∀ a, isFirstStopOnWord step stop good t s a → L ≤ F a) :
    firstStopMass (fun _ => q) step stop good t s * L ≤
      ∑ a : Fin t → Z, (∏ j, q (a j)) * F a := by
  rw [firstStopMass_eq_actionWordSum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  have hq' : 0 ≤ ∏ j, q (a j) := Finset.prod_nonneg fun j _ => hq (a j)
  by_cases ha : isFirstStopOnWord step stop good t s a
  · simpa only [ha, ite_true] using mul_le_mul_of_nonneg_left (hstop a ha) hq'
  · simpa only [ha, ite_false, zero_mul] using mul_nonneg hq' (hF a)

end Green17
end
