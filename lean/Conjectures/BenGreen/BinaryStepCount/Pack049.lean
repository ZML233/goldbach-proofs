import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Conjectures.BenGreen.BinaryStepCount.Pack002
import Conjectures.BenGreen.BinaryStepCount.Pack028
import Conjectures.BenGreen.BinaryStepCount.Pack048

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/FiniteFactorEnergy.lean
section
open scoped BigOperators
namespace Green17
namespace FiniteFactorEnergy
open Classical
variable {X Y Z : Type*} [Fintype X]

noncomputable def cellMass (w : X → ℝ) (a : X → Y) (y : Y) : ℝ :=
  ∑ x, if a x = y then w x else 0

noncomputable def cellMean (w f : X → ℝ) (a : X → Y) (y : Y) : ℝ :=
  (∑ x, if a x = y then w x * f x else 0) / cellMass w a y

theorem cellMean_nonneg (w f : X → ℝ) (a : X → Y) (y : Y)
    (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x) : 0 ≤ cellMean w f a y := by
  apply div_nonneg
  · exact Finset.sum_nonneg fun x _ => by split <;> simp [mul_nonneg (hw x) (hf x)]
  · exact Finset.sum_nonneg fun x _ => by split <;> simp [hw]

theorem cellMean_le_one (w f : X → ℝ) (a : X → Y) (y : Y)
    (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, f x ≤ 1) : cellMean w f a y ≤ 1 := by
  let m := cellMass w a y
  have hm : 0 ≤ m := Finset.sum_nonneg fun x _ => by split <;> simp [hw]
  by_cases h : m = 0
  · simp [cellMean,show cellMass w a y = 0 from h]
  · apply (div_le_iff₀ (lt_of_le_of_ne hm (Ne.symm h))).2
    rw [one_mul]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : a x = y
    · simp only [hx,ite_true]
      exact mul_le_of_le_one_right (hw x) (hf x)
    · simp [hx]

theorem cellMean_balance (w f : X → ℝ) (a : X → Y) (y : Y)
    (hw : ∀ x, 0 ≤ w x) :
    (∑ x, if a x = y then w x * (f x - cellMean w f a y) else 0) = 0 := by
  let m := cellMass w a y
  let W (x : X) := if a x = y then w x else 0
  have hw' (x : X) : 0 ≤ W x := by by_cases h : a x = y <;> simp [W,h,hw]
  have hsum : ∑ x, W x = m := rfl
  have hs : (∑ x, if a x = y then w x * (f x-cellMean w f a y) else 0) =
      (∑ x, W x*f x) - m * cellMean w f a y := by
    rw [← hsum,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : a x = y <;> simp [W,hx,mul_sub]
  rw [hs]
  by_cases hm : m = 0
  · have hz (x : X) : W x = 0 := by
      have h := Finset.single_le_sum (fun x _ => hw' x) (Finset.mem_univ x)
      rw [hsum,hm] at h
      exact le_antisymm h (hw' x)
    simp [hz,hm]
  · have he : m * cellMean w f a y = ∑ x, W x*f x := by
      unfold cellMean
      change m * ((_ : ℝ) / m) = _
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ hm]
      exact Finset.sum_congr rfl fun x _ => by by_cases hx : a x = y <;> simp [W,hx]
    rw [he,sub_self]

theorem residual_orthogonal [Fintype Y] (w f : X → ℝ) (a : X → Y) (g : Y → ℝ)
    (hw : ∀ x, 0 ≤ w x) :
    (∑ x, w x * (f x - cellMean w f a (a x)) * g (a x)) = 0 := by
  calc
    _ = ∑ x, ∑ y : Y, if a x = y then w x * (f x-cellMean w f a y)*g y else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      simp [Finset.sum_ite_eq]
    _ = ∑ y : Y, (∑ x, if a x = y then w x * (f x-cellMean w f a y) else 0)*g y := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : a x = y <;> simp [hx]
    _ = 0 := by simp [cellMean_balance w f a _ hw]

 
theorem refine_energy [Fintype Y] [Fintype Z] (w f : X → ℝ) (a : X → Y) (b : X → Z)
    (forget : Z → Y) (hsub : ∀ x, forget (b x) = a x) (hw : ∀ x, 0 ≤ w x) :
    (∑ x, w x * (cellMean w f b (b x))^2) =
      (∑ x, w x * (cellMean w f a (a x))^2) +
      ∑ x, w x * (cellMean w f b (b x)-cellMean w f a (a x))^2 := by
  let g (x : X) := cellMean w f a (a x)
  let h (x : X) := cellMean w f b (b x)
  have H₁ := residual_orthogonal w f a (cellMean w f a) hw
  have H₂ := residual_orthogonal w f b (fun z => cellMean w f a (forget z)) hw
  simp only [hsub] at H₂
  have he : (∑ x, w x * (h x-g x)*g x) = 0 := by
    calc
      _ = (∑ x, w x * (f x-g x)*g x)-(∑ x, w x * (f x-h x)*g x) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      _ = 0 := by rw [H₁,H₂,sub_self]
  calc
    _ = (∑ x, w x *(g x)^2) + (∑ x, w x *(h x-g x)^2) +
        2*(∑ x, w x *(h x-g x)*g x) := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by dsimp [h,g]; ring
    _ = _ := by rw [he,mul_zero,add_zero]

end FiniteFactorEnergy
end Green17
end

-- Green17/FiniteFactorGain.lean
section
open scoped BigOperators
namespace Green17
namespace FiniteFactorEnergy
open Classical

theorem residual_orthogonal_complex {X Z : Type*} [Fintype X] [Fintype Z]
    (w f : X → ℝ) (b : X → Z) (v : Z → ℂ) (hw : ∀ x, 0 ≤ w x) :
    finiteWeightedInner w (fun x => ((f x-cellMean w f b (b x) : ℝ) : ℂ)) (fun x => v (b x)) = 0 := by
  have hre := residual_orthogonal w f b (fun z => (v z).re) hw
  have him := residual_orthogonal w f b (fun z => (v z).im) hw
  apply Complex.ext
  · simpa [finiteWeightedInner, Complex.re_sum, Complex.re_ofReal_mul, Complex.conj_re,mul_assoc]
      using hre
  · have H : ∑ x, -(w x * (f x-cellMean w f b (b x)) * (v (b x)).im) = 0 := by
      rw [Finset.sum_neg_distrib,him,neg_zero]
    simpa [finiteWeightedInner, Complex.im_sum, Complex.im_ofReal_mul, Complex.conj_im,mul_neg,mul_assoc]
      using H

 
theorem refine_energy_gain {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (w f : X → ℝ) (a : X → Y) (b : X → Z) (forget : Z → Y)
    (hsub : ∀ x, forget (b x) = a x) (hw : ∀ x, 0 ≤ w x) (v : Z → ℂ)
    (η M : ℝ) (hη : 0 ≤ η) (hM : 0 < M)
    (hV : ∑ x, w x * ‖v (b x)‖^2 ≤ M)
    (hcor : η ≤ ‖finiteWeightedInner w (fun x => ((f x-cellMean w f a (a x) : ℝ) : ℂ))
      (fun x => v (b x))‖) :
    (∑ x, w x * (cellMean w f a (a x))^2) + η^2/M ≤
      ∑ x, w x * (cellMean w f b (b x))^2 := by
  let R (x : X) : ℂ := ((cellMean w f b (b x)-cellMean w f a (a x) : ℝ) : ℂ)
  let V (x : X) := v (b x)
  have hR : finiteWeightedInner w (fun x => ((f x-cellMean w f a (a x) : ℝ):ℂ)) V =
      finiteWeightedInner w R V := by
    have H := residual_orthogonal_complex w f b v hw
    have he : finiteWeightedInner w (fun x => ((f x-cellMean w f a (a x) : ℝ):ℂ)) V =
        finiteWeightedInner w (fun x => ((f x-cellMean w f b (b x) : ℝ):ℂ)) V +
          finiteWeightedInner w R V := by
      unfold finiteWeightedInner
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      simp only [R,Complex.ofReal_sub]
      ring
    rw [he,H,zero_add]
  rw [hR] at hcor
  let E := ∑ x, w x * ‖R x‖^2
  have he : 0 ≤ E := Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  have HC := finiteWeightedInner_norm_sq_le_weightedSq w R V hw
  have HH := (pow_le_pow_left₀ hη hcor 2).trans (HC.trans (mul_le_mul_of_nonneg_left hV he))
  have Hη : η^2/M ≤ E := (div_le_iff₀ hM).2 HH
  have hE : E = ∑ x, w x * (cellMean w f b (b x)-cellMean w f a (a x))^2 := by
    unfold E R
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [refine_energy w f a b forget hsub hw]
  exact add_le_add_right (Hη.trans_eq hE) _

end FiniteFactorEnergy
end Green17
end

-- Green17/CharacteristicRefinement.lean
section
open scoped BigOperators
namespace Green17
namespace CharacteristicRefinement
open FiniteFactorEnergy CharacteristicQuantization
open Classical

noncomputable def factorEnergy {X Y : Type*} [Fintype X]
    (w f : X → ℝ) (a : X → Y) : ℝ :=
  ∑ x, w x * (cellMean w f a (a x))^2

noncomputable def residual {X Y : Type*} [Fintype X]
    (w f : X → ℝ) (a : X → Y) (x : X) : ℂ :=
  ((f x - cellMean w f a (a x) : ℝ) : ℂ)

theorem residual_unit_bound {X Y : Type*} [Fintype X]
    (w f : X → ℝ) (a : X → Y) (hw : ∀ x, 0 ≤ w x)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (x : X) :
    ‖residual w f a x‖ ≤ 1 := by
  have h₀ := cellMean_nonneg w f a (a x) hw hf0
  have h₁ := cellMean_le_one w f a (a x) hw hf1
  rw [residual,Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [hf0 x,hf1 x]

theorem factorEnergy_mem {X Y : Type*} [Fintype X]
    (w f : X → ℝ) (a : X → Y) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    0 ≤ factorEnergy w f a ∧ factorEnergy w f a ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  · rw [← hw1]
    apply Finset.sum_le_sum
    intro x _
    calc
      _ ≤ w x * (1 : ℝ)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (cellMean_nonneg w f a _ hw hf0) (cellMean_le_one w f a _ hw hf1) 2) (hw x)
      _ = _ := by simp

 
theorem quantized_refine_gain {X Y : Type*} [Fintype X] [Fintype Y]
    (w f : X → ℝ) (a : X → Y) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (V : X → ℂ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hV : energy w V ≤ 1) (hcor : δ ≤ ‖finiteWeightedInner w (residual w f a) V‖) :
    ∃ b : X → ↥(bins (4/δ) (δ/8)),
      (∀ x, ‖clip (4/δ) (V x)-binValue (δ/8) (b x).val‖ ≤ δ/4) ∧
      factorEnergy w f a + δ^2/16 ≤ factorEnergy w f (fun x => (a x,b x)) := by
  have hres := residual_unit_bound w f a hw hf0 hf1
  have hcval : ∀ U, corr w (residual w f a) U = finiteWeightedInner w (residual w f a) U := by
    intro U
    simp [corr,finiteWeightedInner,mul_assoc]
  obtain ⟨label,hl,happrox,hpower,hcorr⟩ := exists_quantized_witness w hw hw1 (residual w f a) V
    1 (4/δ) (δ/8) (by norm_num) hres (by positivity) (by positivity) (by linarith) hV
  let b (x : X) : ↥(bins (4/δ) (δ/8)) := ⟨label x,hl x⟩
  let Q (x : X) := binValue (δ/8) (b x).val
  refine ⟨b,fun x => (happrox x).trans_eq (by ring),?_⟩
  have herror : ‖finiteWeightedInner w (residual w f a) V -
      finiteWeightedInner w (residual w f a) Q‖ ≤ δ/2 := by
    rw [← hcval,← hcval]
    change ‖corr w (residual w f a) V -
      corr w (residual w f a) (fun x => binValue (δ/8) (label x))‖ ≤ _
    exact hcorr.trans_eq (by field_simp; ring)
  have hQ : δ/2 ≤ ‖finiteWeightedInner w (residual w f a) Q‖ := by
    let A := finiteWeightedInner w (residual w f a) V
    let B := finiteWeightedInner w (residual w f a) Q
    have h := norm_add_le (A-B) B
    rw [sub_add_cancel] at h
    change δ ≤ ‖A‖ at hcor
    change ‖A-B‖ ≤ δ/2 at herror
    linarith only [h,hcor,herror]
  have hgain := refine_energy_gain w f a (fun x => (a x,b x)) Prod.fst (fun _ => rfl)
    hw (fun z => binValue (δ/8) z.2.val) (δ/2) 4 (by positivity) (by norm_num) hpower hQ
  simpa only [factorEnergy,show (δ/2)^2/4=δ^2/16 by ring] using hgain

abbrev TWord (n : ℕ) := Fin n → Fin 3

theorem ternaryWordMass_mem (n : ℕ) :
    (∀ x : TWord n, 0 ≤ tensorWordMass ternaryNoiseWeight x) ∧
      (∑ x : TWord n, tensorWordMass ternaryNoiseWeight x) = 1 := by
  constructor
  · intro x
    exact Finset.prod_nonneg fun i _ => by norm_num [ternaryNoiseWeight]
  · unfold tensorWordMass
    rw [← Fintype.prod_sum (fun _ : Fin n => ternaryNoiseWeight)]
    simp [ternaryNoiseWeight]

 
theorem ternary_characteristic_one_step_with_norm (ε : ℝ) (hε : 0 < ε) :
    ∃ (D : ℕ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧
      ∀ (n : ℕ) {Y : Type} [Fintype Y] (f : TWord n → ℝ) (a : TWord n → Y)
        (g h : TWord n → ℂ),
        (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
        (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
        ε ≤ ‖tensorCorr ternaryBaseMass g (residual (tensorWordMass ternaryNoiseWeight) f a) h‖ →
        ∃ (P : UnitPhaseWord (Fin n) (Fin 3)) (L : TWord n → ℂ)
          (b : TWord n → ↥(bins (4/δ) (δ/8))),
          (∀ i, P.val i 0 = 1) ∧
          (∀ k, D < ternaryWordDegree k → complexTernaryCoeff L k = 0) ∧
          (∑ x, tensorWordMass ternaryNoiseWeight x * ‖L x‖^2) ≤ 1 ∧
          (∀ x, ‖clip (4/δ) (L x * wordProductTest P.val x)-binValue (δ/8) (b x).val‖ ≤ δ/4) ∧
          factorEnergy (tensorWordMass ternaryNoiseWeight) f a + δ^2/16 ≤
          factorEnergy (tensorWordMass ternaryNoiseWeight) f (fun x => (a x,b x)) := by
  obtain ⟨D,δ₀,hδ₀,H⟩ := ternary_global_inverse_product_correlation ε hε
  let δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ1 : δ ≤ 1 := min_le_right _ _
  refine ⟨D,δ,hδ,hδ1,?_⟩
  intro n Y inst f a g h hf0 hf1 hg hh hfail
  let w := tensorWordMass (n := n) ternaryNoiseWeight
  obtain ⟨hw,hw1⟩ := ternaryWordMass_mem n
  obtain ⟨P,L,hP,hL,hLE,hcor⟩ :=
    H n (residual w f a) g h (residual_unit_bound w f a hw hf0 hf1) hg hh hfail
  have hV : energy w (fun x => L x * wordProductTest P.val x) ≤ 1 := by
    have hphase (x : TWord n) : ‖wordProductTest P.val x‖ = 1 := by
      simp [wordProductTest,norm_prod,P.property]
    simpa [energy,Complex.norm_mul,hphase] using hLE
  obtain ⟨b,hb,hgain⟩ := quantized_refine_gain w f a hw hw1 hf0 hf1
    (fun x => L x * wordProductTest P.val x) δ hδ hδ1 hV ((min_le_left _ _).trans hcor)
  exact ⟨P,L,b,hP,hL,hLE,hb,hgain⟩

theorem ternary_characteristic_one_step (ε : ℝ) (hε : 0 < ε) :
    ∃ (D : ℕ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧
      ∀ (n : ℕ) {Y : Type} [Fintype Y] (f : TWord n → ℝ) (a : TWord n → Y)
        (g h : TWord n → ℂ),
        (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
        (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
        ε ≤ ‖tensorCorr ternaryBaseMass g (residual (tensorWordMass ternaryNoiseWeight) f a) h‖ →
        ∃ (P : UnitPhaseWord (Fin n) (Fin 3)) (L : TWord n → ℂ)
          (b : TWord n → ↥(bins (4/δ) (δ/8))),
          (∀ i, P.val i 0 = 1) ∧
          (∀ k, D < ternaryWordDegree k → complexTernaryCoeff L k = 0) ∧
          (∀ x, ‖clip (4/δ) (L x * wordProductTest P.val x)-binValue (δ/8) (b x).val‖ ≤ δ/4) ∧
          factorEnergy (tensorWordMass ternaryNoiseWeight) f a + δ^2/16 ≤
          factorEnergy (tensorWordMass ternaryNoiseWeight) f (fun x => (a x,b x)) := by
  obtain ⟨D,δ,hδ,hδ1,H⟩ := ternary_characteristic_one_step_with_norm ε hε
  refine ⟨D,δ,hδ,hδ1,?_⟩
  intro n Y inst f a g h hf0 hf1 hg hh hbad
  obtain ⟨P,L,b,hP,hL,_,hb,hgain⟩ := H n f a g h hf0 hf1 hg hh hbad
  exact ⟨P,L,b,hP,hL,hb,hgain⟩

end CharacteristicRefinement
end Green17
end

-- Green17/CharacteristicIteration.lean
section
open scoped BigOperators
namespace Green17.CharacteristicRefinement
open Green17 FiniteFactorEnergy CharacteristicQuantization
open Classical

theorem factorEnergy_snoc {X B : Type*} [Fintype X] {r : ℕ}
    (w f : X → ℝ) (a : X → Fin r → B) (b : X → B) :
    factorEnergy w f (fun x => Fin.snoc (α := fun _ => B) (a x) (b x)) =
      factorEnergy w f (fun x => (a x,b x)) := by
  unfold factorEnergy
  apply Finset.sum_congr rfl
  intro x _
  have he (y : X) : Fin.snoc (α := fun _ => B) (a y) (b y) = Fin.snoc (α := fun _ => B) (a x) (b x) ↔
      (a y,b y) = (a x,b x) := by
    constructor
    · intro h
      exact Prod.ext (by simpa using congrArg Fin.init h)
        (by simpa using congrFun h (Fin.last r))
    · intro h
      exact congrArg (fun ij : (Fin r → B) × B => Fin.snoc (α := fun _ => B) ij.1 ij.2) h
  have hsum (g : X → ℝ) :
      (∑ y, @ite ℝ (Fin.snoc (α := fun _ => B) (a y) (b y) = Fin.snoc (a x) (b x)) (Classical.propDecidable _) (g y) 0) =
        ∑ y, @ite ℝ ((a y,b y) = (a x,b x)) (Classical.propDecidable _) (g y) 0 := by
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : (a y,b y) = (a x,b x)
    · simp [h,(he y).mpr h]
    · simp [h,mt (he y).mp h]
  simpa only [cellMean,cellMass] using congrArg (fun ij : ℝ × ℝ => w x * (ij.1 / ij.2)^2)
    (congrArg₂ Prod.mk (hsum (fun y => w y*f y)) (hsum w))

 
structure TernaryCharacteristicTuple (n D r : ℕ) (δ : ℝ) where
  phases : Fin r → UnitPhaseWord (Fin n) (Fin 3)
  lows : Fin r → TWord n → ℂ
  label : TWord n → Fin r → ↥(bins (4/δ) (δ/8))
  anchored : ∀ j i, (phases j).val i 0 = 1
  degreeBound : ∀ j k, D < ternaryWordDegree k → complexTernaryCoeff (lows j) k = 0
  lowEnergy : ∀ j, (∑ x, tensorWordMass ternaryNoiseWeight x * ‖lows j x‖^2) ≤ 1
  approximation : ∀ j x,
    ‖clip (4/δ) (lows j x * wordProductTest (phases j).val x)-
      binValue (δ/8) (label x j).val‖ ≤ δ/4

noncomputable def TernaryCharacteristicTuple.empty (n D : ℕ) (δ : ℝ) :
    TernaryCharacteristicTuple n D 0 δ where
  phases := Fin.elim0
  lows := Fin.elim0
  label := fun _ => Fin.elim0
  anchored := fun j => Fin.elim0 j
  degreeBound := fun j => Fin.elim0 j
  lowEnergy := fun j => Fin.elim0 j
  approximation := fun j => Fin.elim0 j

noncomputable def TernaryCharacteristicTuple.extend {n D r : ℕ} {δ : ℝ}
    (A : TernaryCharacteristicTuple n D r δ)
    (P : UnitPhaseWord (Fin n) (Fin 3)) (L : TWord n → ℂ)
    (b : TWord n → ↥(bins (4/δ) (δ/8)))
    (hP : ∀ i, P.val i 0 = 1)
    (hL : ∀ k, D < ternaryWordDegree k → complexTernaryCoeff L k = 0)
    (hLE : (∑ x, tensorWordMass ternaryNoiseWeight x * ‖L x‖^2) ≤ 1)
    (hb : ∀ x, ‖clip (4/δ) (L x * wordProductTest P.val x)-binValue (δ/8) (b x).val‖ ≤ δ/4) :
    TernaryCharacteristicTuple n D (r+1) δ where
  phases := Fin.snoc A.phases P
  lows := Fin.snoc A.lows L
  label x := Fin.snoc (A.label x) (b x)
  anchored := by
    intro j
    induction j using Fin.lastCases with
    | last => simpa using hP
    | cast j => simpa using A.anchored j
  degreeBound := by
    intro j
    induction j using Fin.lastCases with
    | last => simpa using hL
    | cast j => simpa using A.degreeBound j
  lowEnergy := by
    intro j
    induction j using Fin.lastCases with
    | last => simpa using hLE
    | cast j => simpa using A.lowEnergy j
  approximation := by
    intro j
    induction j using Fin.lastCases with
    | last => simpa using hb
    | cast j => simpa using A.approximation j

 
theorem bounded_energy_induction (S : ℕ → Type*) (E : ∀ r, S r → ℝ)
    (Good : ∀ r, S r → Prop) (start : S 0) (c : ℝ)
    (h0 : 0 ≤ E 0 start) (hcap : ∀ r a, E r a ≤ 1)
    (step : ∀ r a, ¬ Good r a → ∃ b : S (r+1), E r a+c ≤ E (r+1) b) :
    ∀ N : ℕ, 1 < (N : ℝ)*c → ∃ (r : ℕ) (_ : r ≤ N) (a : S r), Good r a := by
  intro N hN'
  have run (k : ℕ) : (∃ (r : ℕ) (_ : r ≤ k) (a : S r), Good r a) ∨
      ∃ a : S k, (k : ℝ)*c ≤ E k a := by
    induction k with
    | zero => exact Or.inr ⟨start,by simpa using h0⟩
    | succ k ih =>
      rcases ih with ⟨r,hr,a,ha⟩ | ⟨a,ha⟩
      · exact Or.inl ⟨r,hr.trans (Nat.le_succ _),a,ha⟩
      by_cases hg : Good k a
      · exact Or.inl ⟨k,Nat.le_succ _,a,hg⟩
      · obtain ⟨b,hb⟩ := step k a hg
        refine Or.inr ⟨b,?_⟩
        rw [Nat.cast_succ,add_mul,one_mul]
        exact (add_le_add_left ha c).trans hb
  rcases run N with h | ⟨a,ha⟩
  · exact h
  · exact (not_le_of_gt hN' (ha.trans (hcap N a))).elim

set_option maxHeartbeats 1200000 in

 
theorem exists_ternary_characteristic_tuple (ε : ℝ) (hε : 0 < ε) :
    ∃ (N D : ℕ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧
      ∀ (n : ℕ) (f : TWord n → ℝ), (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
        ∃ (r : ℕ) (_ : r ≤ N) (A : TernaryCharacteristicTuple n D r δ),
          ∀ g h : TWord n → ℂ, (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
            ‖tensorCorr ternaryBaseMass g
              (residual (tensorWordMass ternaryNoiseWeight) f A.label) h‖ < ε := by
  obtain ⟨D,δ,hδ,hδ1,step⟩ := ternary_characteristic_one_step_with_norm ε hε
  let c := δ^2/16
  have hc : 0 < c := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1/c)
  have hN' : 1 < (N : ℝ)*c := (div_lt_iff₀ hc).mp hN
  refine ⟨N,D,δ,hδ,hδ1,?_⟩
  intro n f hf0 hf1
  let w := tensorWordMass (n := n) ternaryNoiseWeight
  obtain ⟨hw,hw1⟩ := ternaryWordMass_mem n
  let S (r : ℕ) := TernaryCharacteristicTuple n D r δ
  let G (r : ℕ) (A : S r) :=
    ∀ g h : TWord n → ℂ, (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
      ‖tensorCorr ternaryBaseMass g (residual w f A.label) h‖ < ε
  let E (r : ℕ) (A : S r) := factorEnergy w f A.label
  have next (r : ℕ) (A : S r) (hbad : ¬G r A) : ∃ B : S (r+1), E r A+c ≤ E (r+1) B := by
    have hbad' : ∃ (g h : TWord n → ℂ) (_ : ∀ x, ‖g x‖ ≤ 1) (_ : ∀ x, ‖h x‖ ≤ 1),
        ε ≤ ‖tensorCorr ternaryBaseMass g (residual w f A.label) h‖ := by
      simpa only [G,not_forall,not_imp,not_lt] using hbad
    obtain ⟨g,h,hg,hh,hfail⟩ := hbad'
    obtain ⟨P,L,b,hP,hL,hLE,hb,hgain⟩ := step n (Y := Fin r → ↥(bins (4/δ) (δ/8)))
      f A.label g h hf0 hf1 hg hh hfail
    refine ⟨A.extend P L b hP hL hLE hb,?_⟩
    exact hgain.trans_eq (factorEnergy_snoc w f A.label b).symm
  exact bounded_energy_induction S E G (TernaryCharacteristicTuple.empty n D δ) c
    ((factorEnergy_mem w f (TernaryCharacteristicTuple.empty n D δ).label hw hw1 hf0 hf1).1)
    (fun _ A => (factorEnergy_mem w f A.label hw hw1 hf0 hf1).2) next N hN'

end Green17.CharacteristicRefinement
end

-- Green17/CharacteristicTableEnergy.lean
section
open scoped BigOperators Topology
namespace Green17.CharacteristicRefinement
open Filter FiniteFactorEnergy
open Classical

noncomputable def cellMoment {X Y : Type*} [Fintype X]
    (w f : X → ℝ) (a : X → Y) (y : Y) : ℝ :=
  ∑ x, if a x = y then w x*f x else 0

theorem cellMoment_mem {X Y : Type*} [Fintype X] (w f : X → ℝ) (a : X → Y)
    (hw : ∀ x, 0 ≤ w x) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (y : Y) :
    0 ≤ cellMoment w f a y ∧ cellMoment w f a y ≤ cellMass w a y := by
  constructor
  · exact Finset.sum_nonneg fun x _ => by
      split <;> simp [mul_nonneg (hw x) (hf0 x)]
  · apply Finset.sum_le_sum
    intro x _
    split <;> simp [mul_le_of_le_one_right (hw x) (hf1 x)]

 
theorem factorEnergy_eq_moment_table {X Y : Type*} [Fintype X] [Fintype Y]
    (w f : X → ℝ) (a : X → Y) (hw : ∀ x, 0 ≤ w x) :
    factorEnergy w f a = ∑ y, (cellMoment w f a y)^2 / cellMass w a y := by
  let G := cellMean w f a
  have hz := residual_orthogonal w f a G hw
  have h₁ : factorEnergy w f a = ∑ x, w x*f x*G (a x) := by
    unfold factorEnergy
    have hh : (∑ x, w x * (f x-G (a x)) * G (a x)) =
        (∑ x, w x*f x*G (a x)) - (∑ x, w x*(G (a x))^2) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hh] at hz
    exact (sub_eq_zero.mp hz).symm
  rw [h₁]
  calc
    _ = ∑ x, ∑ y : Y, if a x = y then w x*f x*G y else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      simp [Finset.sum_ite_eq]
    _ = ∑ y, (cellMoment w f a y)^2 / cellMass w a y := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      have hs : (∑ x, if a x = y then w x*f x*G y else 0) = cellMoment w f a y * G y := by
        unfold cellMoment
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        by_cases h : a x = y <;> simp [h]
      rw [hs]
      change cellMoment w f a y * (cellMoment w f a y / cellMass w a y) = _
      rw [← mul_div_assoc,pow_two]

theorem cell_table_energy_mem {p m : ℝ} (h₀ : 0 ≤ m) (hm : m ≤ p) :
    0 ≤ m^2/p ∧ m^2/p ≤ p := by
  have hp : 0 ≤ p := h₀.trans hm
  refine ⟨div_nonneg (sq_nonneg _) hp,?_⟩
  rcases hp.eq_or_lt with hz | hz
  · simp [← hz]
  · exact (div_le_iff₀ hz).mpr ((pow_le_pow_left₀ h₀ hm 2).trans_eq (pow_two _))

 
theorem tendsto_cell_table_energy {ι : Type*} {l : Filter ι}
    {p m : ι → ℝ} {p₀ m₀ : ℝ}
    (hp : Tendsto p l (𝓝 p₀)) (hm : Tendsto m l (𝓝 m₀))
    (hbounds : ∀ᶠ i in l, 0 ≤ m i ∧ m i ≤ p i) :
    Tendsto (fun i => (m i)^2/(p i)) l (𝓝 (m₀^2/p₀)) := by
  by_cases hzero : p₀ = 0
  · subst p₀
    simp only [div_zero]
    apply squeeze_zero' _ _ hp
    · exact hbounds.mono fun i h => (cell_table_energy_mem h.1 h.2).1
    · exact hbounds.mono fun i h => (cell_table_energy_mem h.1 h.2).2
  · exact (hm.pow 2).div hp hzero

theorem tendsto_finite_table_energy {ι Y : Type*} [Fintype Y] {l : Filter ι}
    {p m : ι → Y → ℝ} {p₀ m₀ : Y → ℝ}
    (hp : ∀ y, Tendsto (fun i => p i y) l (𝓝 (p₀ y)))
    (hm : ∀ y, Tendsto (fun i => m i y) l (𝓝 (m₀ y)))
    (hbound : ∀ y, ∀ᶠ i in l, 0 ≤ m i y ∧ m i y ≤ p i y) :
    Tendsto (fun i => ∑ y, (m i y)^2/(p i y)) l (𝓝 (∑ y, (m₀ y)^2/(p₀ y))) :=
  tendsto_finsetSum _ fun y _ => tendsto_cell_table_energy (hp y) (hm y) (hbound y)

 
theorem tendsto_factorEnergy_of_tables {ι Y : Type*} [Fintype Y] {l : Filter ι}
    {X : ι → Type*} [∀ i, Fintype (X i)]
    (w f : ∀ i, X i → ℝ) (a : ∀ i, X i → Y)
    (hw : ∀ i x, 0 ≤ w i x) (hf0 : ∀ i x, 0 ≤ f i x) (hf1 : ∀ i x, f i x ≤ 1)
    (p₀ m₀ : Y → ℝ)
    (hp : ∀ y, Tendsto (fun i => cellMass (w i) (a i) y) l (𝓝 (p₀ y)))
    (hm : ∀ y, Tendsto (fun i => cellMoment (w i) (f i) (a i) y) l (𝓝 (m₀ y))) :
    Tendsto (fun i => factorEnergy (w i) (f i) (a i)) l (𝓝 (∑ y, (m₀ y)^2/(p₀ y))) := by
  simpa only [factorEnergy_eq_moment_table _ _ _ (hw _)] using
    (tendsto_finite_table_energy hp hm (fun y => Filter.Eventually.of_forall
      (fun i => cellMoment_mem _ _ _ (hw i) (hf0 i) (hf1 i) y)))

end Green17.CharacteristicRefinement
end

-- Green17/ShiftedCharacteristicGain.lean
section
open scoped BigOperators
namespace Green17.CharacteristicRefinement
open FiniteFactorEnergy CharacteristicQuantization
open Classical

theorem shifted_quantized_refine_gain {X Y : Type*} [Fintype X] [Fintype Y]
    (w f : X → ℝ) (a : X → Y) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (V : X → ℂ) (δ M o₁ o₂ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM : 4/δ ≤ M)
    (hV : energy w V ≤ 1) (hcor : δ ≤ ‖finiteWeightedInner w (residual w f a) V‖) :
    let b (x : X) := shiftedFiniteLabel M o₁ o₂ (δ/8) (by positivity) (V x)
    factorEnergy w f a + δ^2/16 ≤ factorEnergy w f (fun x => (a x,b x)) := by
  have hq : 0 < δ/8 := by positivity
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity : 0 < 4/δ) hM
  let b (x : X) := shiftedFiniteLabel M o₁ o₂ (δ/8) hq (V x)
  let Q (x : X) := shiftedValue o₁ o₂ (δ/8) ((b x).map Subtype.val)
  have hres := residual_unit_bound w f a hw hf0 hf1
  have hcval : ∀ U, corr w (residual w f a) U = finiteWeightedInner w (residual w f a) U := by
    intro U
    simp [corr,finiteWeightedInner,mul_assoc]
  obtain ⟨_,hpower,hcorr⟩ := shifted_quantized_witness w hw hw1 (residual w f a) V
    1 M o₁ o₂ (δ/8) (by norm_num) hres hM0 hq (by linarith) hV
  have hfrac : 1/M ≤ δ/4 := by
    apply (div_le_iff₀ hM0).mpr
    have H := (div_le_iff₀ hδ).mp hM
    linarith
  have herror : ‖finiteWeightedInner w (residual w f a) V -
      finiteWeightedInner w (residual w f a) Q‖ ≤ δ/2 := by
    rw [← hcval,← hcval]
    exact hcorr.trans (by linarith)
  have hQ : δ/2 ≤ ‖finiteWeightedInner w (residual w f a) Q‖ := by
    let A := finiteWeightedInner w (residual w f a) V
    let B := finiteWeightedInner w (residual w f a) Q
    have h := norm_add_le (A-B) B
    rw [sub_add_cancel] at h
    change δ ≤ ‖A‖ at hcor
    change ‖A-B‖ ≤ δ/2 at herror
    linarith only [h,hcor,herror]
  have hgain := refine_energy_gain w f a (fun x => (a x,b x)) Prod.fst (fun _ => rfl)
    hw (fun z => shiftedValue o₁ o₂ (δ/8) (z.2.map Subtype.val))
    (δ/2) 4 (by positivity) (by norm_num) hpower hQ
  simpa only [factorEnergy,show (δ/2)^2/4=δ^2/16 by ring] using hgain

 
theorem ternary_characteristic_shifted_step (ε : ℝ) (hε : 0 < ε) :
    ∃ (D : ℕ) (δ : ℝ) (_ : 0 < δ), δ ≤ 1 ∧
      ∀ (n : ℕ) {Y : Type} [Fintype Y] (f : TWord n → ℝ) (a : TWord n → Y)
        (g h : TWord n → ℂ),
        (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
        (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
        ε ≤ ‖tensorCorr ternaryBaseMass g (residual (tensorWordMass ternaryNoiseWeight) f a) h‖ →
        ∃ (P : UnitPhaseWord (Fin n) (Fin 3)) (L : TWord n → ℂ),
          (∀ i, P.val i 0 = 1) ∧
          (∀ k, D < ternaryWordDegree k → complexTernaryCoeff L k = 0) ∧
          (∑ x, tensorWordMass ternaryNoiseWeight x * ‖L x‖^2) ≤ 1 ∧
          ∀ M o₁ o₂ : ℝ, 4/δ ≤ M →
            let b (x : TWord n) := shiftedFiniteLabel M o₁ o₂ (δ/8) (by positivity)
              (L x * wordProductTest P.val x)
            factorEnergy (tensorWordMass ternaryNoiseWeight) f a + δ^2/16 ≤
              factorEnergy (tensorWordMass ternaryNoiseWeight) f (fun x => (a x,b x)) := by
  obtain ⟨D,δ₀,hδ₀,H⟩ := ternary_global_inverse_product_correlation ε hε
  let δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ1 : δ ≤ 1 := min_le_right _ _
  refine ⟨D,δ,hδ,hδ1,?_⟩
  intro n Y inst f a g h hf0 hf1 hg hh hfail
  let w := tensorWordMass (n := n) ternaryNoiseWeight
  obtain ⟨hw,hw1⟩ := ternaryWordMass_mem n
  obtain ⟨P,L,hP,hL,hLE,hcor⟩ :=
    H n (residual w f a) g h (residual_unit_bound w f a hw hf0 hf1) hg hh hfail
  have hV : energy w (fun x => L x * wordProductTest P.val x) ≤ 1 := by
    have hphase (x : TWord n) : ‖wordProductTest P.val x‖ = 1 := by
      simp [wordProductTest,norm_prod,P.property]
    simpa [energy,Complex.norm_mul,hphase] using hLE
  exact ⟨P,L,hP,hL,hLE,fun M o₁ o₂ hM =>
    shifted_quantized_refine_gain w f a hw hw1 hf0 hf1 _ δ M o₁ o₂ hδ hδ1 hM hV
      ((min_le_left _ _).trans hcor)⟩

end Green17.CharacteristicRefinement
end

-- Green17/CharacteristicNested.lean
section
open scoped BigOperators
namespace Green17.CharacteristicRefinement
open Green17 FiniteFactorEnergy CharacteristicQuantization
open Classical

theorem factorEnergy_relabel {X Y Z : Type*} [Fintype X] (w f : X → ℝ)
    (a : X → Y) (e : Y → Z) (he : Function.Injective e) :
    factorEnergy w f (fun x => e (a x)) = factorEnergy w f a := by
  unfold factorEnergy
  apply Finset.sum_congr rfl
  intro x _
  have hsum (g : X → ℝ) :
      (∑ y, @ite ℝ (e (a y) = e (a x)) (Classical.propDecidable _) (g y) 0) =
        ∑ y, @ite ℝ (a y = a x) (Classical.propDecidable _) (g y) 0 := by
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : a y = a x
    · simp [h]
    · have hn : e (a y) ≠ e (a x) := fun hh => h (he hh)
      simp [h,hn]
  simpa only [cellMean,cellMass] using congrArg (fun ij : ℝ × ℝ => w x * (ij.1 / ij.2)^2)
    (congrArg₂ Prod.mk (hsum (fun y => w y*f y)) (hsum w))

theorem factorEnergy_nested_snoc {X Y B : Type*} [Fintype X] {r : ℕ}
    (w f : X → ℝ) (old : X → Y) (a : X → Fin r → B) (b : X → B) :
    factorEnergy w f (fun x => (old x,Fin.snoc (α := fun _ => B) (a x) (b x))) =
      factorEnergy w f (fun x => ((old x,a x),b x)) := by
  let e (p : (Y × (Fin r → B)) × B) :=
    (p.1.1,Fin.snoc (α := fun _ => B) p.1.2 p.2)
  have he : Function.Injective e := by
    intro p q h
    apply Prod.ext
    · apply Prod.ext
      · exact congrArg (fun t : Y × (Fin (r+1) → B) => t.1) h
      · simpa [e] using congrArg (fun t : Y × (Fin (r+1) → B) => Fin.init t.2) h
    · simpa [e] using congrArg (fun t : Y × (Fin (r+1) → B) => t.2 (Fin.last r)) h
  exact factorEnergy_relabel w f (fun x => ((old x,a x),b x)) e he

 
theorem exists_ternary_characteristic_tuple_over (ε : ℝ) (hε : 0 < ε) :
    ∃ (N D : ℕ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧
      ∀ (n : ℕ) {Y : Type} [Fintype Y] (old : TWord n → Y)
        (f : TWord n → ℝ), (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
        ∃ (r : ℕ) (_ : r ≤ N) (A : TernaryCharacteristicTuple n D r δ),
          ∀ g h : TWord n → ℂ, (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
            ‖tensorCorr ternaryBaseMass g
              (residual (tensorWordMass ternaryNoiseWeight) f (fun x => (old x,A.label x))) h‖ < ε := by
  obtain ⟨D,δ,hδ,hδ1,step⟩ := ternary_characteristic_one_step_with_norm ε hε
  let c := δ^2/16
  have hc : 0 < c := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1/c)
  have hN' : 1 < (N : ℝ)*c := (div_lt_iff₀ hc).mp hN
  refine ⟨N,D,δ,hδ,hδ1,?_⟩
  intro n Y inst old f hf0 hf1
  let w := tensorWordMass (n := n) ternaryNoiseWeight
  obtain ⟨hw,hw1⟩ := ternaryWordMass_mem n
  let S (r : ℕ) := TernaryCharacteristicTuple n D r δ
  let label (r : ℕ) (A : S r) (x : TWord n) := (old x,A.label x)
  let G (r : ℕ) (A : S r) :=
    ∀ g h : TWord n → ℂ, (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
      ‖tensorCorr ternaryBaseMass g (residual w f (label r A)) h‖ < ε
  let E (r : ℕ) (A : S r) := factorEnergy w f (label r A)
  have next (r : ℕ) (A : S r) (hbad : ¬G r A) : ∃ B : S (r+1), E r A+c ≤ E (r+1) B := by
    have hbad' : ∃ (g h : TWord n → ℂ) (_ : ∀ x, ‖g x‖ ≤ 1) (_ : ∀ x, ‖h x‖ ≤ 1),
        ε ≤ ‖tensorCorr ternaryBaseMass g (residual w f (label r A)) h‖ := by
      simpa only [G,not_forall,not_imp,not_lt] using hbad
    obtain ⟨g,h,hg,hh,hfail⟩ := hbad'
    obtain ⟨P,L,b,hP,hL,hLE,hb,hgain⟩ :=
      step n (Y := Y × (Fin r → ↥(bins (4/δ) (δ/8)))) f (label r A) g h hf0 hf1 hg hh hfail
    refine ⟨A.extend P L b hP hL hLE hb,?_⟩
    exact hgain.trans_eq (factorEnergy_nested_snoc w f old A.label b).symm
  exact bounded_energy_induction S E G (TernaryCharacteristicTuple.empty n D δ) c
    ((factorEnergy_mem w f (label 0 (TernaryCharacteristicTuple.empty n D δ)) hw hw1 hf0 hf1).1)
    (fun r A => (factorEnergy_mem w f (label r A) hw hw1 hf0 hf1).2) next N hN'

end Green17.CharacteristicRefinement
end

-- Green17/CharacteristicUltralimit.lean
section
open scoped BigOperators Topology
namespace Green17.CharacteristicRefinement
open Green17 Filter FiniteFactorEnergy CharacteristicQuantization
open Classical

structure TableLimit {ι Y : Type*} (l : Filter ι) {X : ι → Type*} [∀ i, Fintype (X i)]
    (w f : ∀ i, X i → ℝ) (a : ∀ i, X i → Y) where
  masses : Y → ℝ
  moments : Y → ℝ
  mass_tendsto : ∀ y, Tendsto (fun i => cellMass (w i) (a i) y) l (𝓝 (masses y))
  moment_tendsto : ∀ y, Tendsto (fun i => cellMoment (w i) (f i) (a i) y) l (𝓝 (moments y))

noncomputable def TableLimit.energy {ι Y : Type*} [Fintype Y] {l : Filter ι}
    {X : ι → Type*} [∀ i, Fintype (X i)] {w f : ∀ i, X i → ℝ} {a : ∀ i, X i → Y}
    (T : TableLimit l w f a) : ℝ :=
  ∑ y, (T.moments y)^2/(T.masses y)

theorem TableLimit.tendsto_energy {ι Y : Type*} [Fintype Y] {l : Filter ι}
    {X : ι → Type*} [∀ i, Fintype (X i)] {w f : ∀ i, X i → ℝ} {a : ∀ i, X i → Y}
    (T : TableLimit l w f a) (hw : ∀ i x, 0 ≤ w i x)
    (hf0 : ∀ i x, 0 ≤ f i x) (hf1 : ∀ i x, f i x ≤ 1) :
    Tendsto (fun i => factorEnergy (w i) (f i) (a i)) l (𝓝 T.energy) :=
  tendsto_factorEnergy_of_tables w f a hw hf0 hf1 T.masses T.moments T.mass_tendsto T.moment_tendsto

theorem TableLimit.energy_mem {ι Y : Type*} [Fintype Y] {l : Filter ι} [l.NeBot]
    {X : ι → Type*} [∀ i, Fintype (X i)] {w f : ∀ i, X i → ℝ} {a : ∀ i, X i → Y}
    (T : TableLimit l w f a) (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (hf0 : ∀ i x, 0 ≤ f i x) (hf1 : ∀ i x, f i x ≤ 1) :
    0 ≤ T.energy ∧ T.energy ≤ 1 := by
  have H := T.tendsto_energy hw hf0 hf1
  have h i := factorEnergy_mem (w i) (f i) (a i) (hw i) (hw1 i) (hf0 i) (hf1 i)
  exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds H (.of_forall fun i => (h i).1),
    le_of_tendsto_of_tendsto H tendsto_const_nhds (.of_forall fun i => (h i).2)⟩

 
theorem TableLimit.gain_of_eventual {ι Y Z : Type*} [Fintype Y] [Fintype Z]
    {l : Filter ι} [l.NeBot] {X : ι → Type*} [∀ i, Fintype (X i)]
    {w f : ∀ i, X i → ℝ} {a : ∀ i, X i → Y} {b : ∀ i, X i → Z}
    (old : TableLimit l w f a) (new : TableLimit l w f b)
    (hw : ∀ i x, 0 ≤ w i x) (hf0 : ∀ i x, 0 ≤ f i x) (hf1 : ∀ i x, f i x ≤ 1) (c : ℝ)
    (h : ∀ᶠ i in l, factorEnergy (w i) (f i) (a i)+c ≤ factorEnergy (w i) (f i) (b i)) :
    old.energy+c ≤ new.energy := by
  exact le_of_tendsto_of_tendsto ((old.tendsto_energy hw hf0 hf1).add tendsto_const_nhds)
    (new.tendsto_energy hw hf0 hf1) h

 
theorem TableLimit.shifted_gain {ι Y : Type*} [Fintype Y] {l : Filter ι} [l.NeBot]
    {X : ι → Type*} [∀ i, Fintype (X i)]
    {w f : ∀ i, X i → ℝ} {a : ∀ i, X i → Y} (old : TableLimit l w f a)
    (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (hf0 : ∀ i x, 0 ≤ f i x) (hf1 : ∀ i x, f i x ≤ 1)
    (V : ∀ i, X i → ℂ) (δ M o₁ o₂ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM : 4/δ ≤ M)
    (h : ∀ᶠ i in l, CharacteristicQuantization.energy (w i) (V i) ≤ 1 ∧
      δ ≤ ‖finiteWeightedInner (w i) (residual (w i) (f i) (a i)) (V i)‖)
    (new : TableLimit l w f (fun i x =>
      (a i x,shiftedFiniteLabel M o₁ o₂ (δ/8) (by positivity) (V i x)))) :
    old.energy+δ^2/16 ≤ new.energy := by
  apply TableLimit.gain_of_eventual old new hw hf0 hf1
  filter_upwards [h] with i hi
  exact shifted_quantized_refine_gain (w i) (f i) (a i) (hw i) (hw1 i) (hf0 i) (hf1 i)
    (V i) δ M o₁ o₂ hδ hδ1 hM hi.1 hi.2

theorem exists_unit_interval_ultralimit {ι : Type*} (U : Ultrafilter ι) (g : ι → ℝ)
    (h : ∀ᶠ i in (U : Filter ι), g i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, Tendsto g (U : Filter ι) (𝓝 t) := by
  obtain ⟨t,ht,hlim⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).ultrafilter_le_nhds'
    (U.map g) (Ultrafilter.mem_map.mpr h)
  rw [Ultrafilter.coe_map] at hlim
  exact ⟨t,ht,hlim⟩

 
theorem TableLimit.nonempty_of_ultrafilter {ι Y : Type*} (U : Ultrafilter ι)
    {X : ι → Type*} [∀ i, Fintype (X i)]
    (w f : ∀ i, X i → ℝ) (a : ∀ i, X i → Y)
    (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (hf0 : ∀ i x, 0 ≤ f i x) (hf1 : ∀ i x, f i x ≤ 1) :
    Nonempty (TableLimit (U : Filter ι) w f a) := by
  have hp (i : ι) (y : Y) : cellMass (w i) (a i) y ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact Finset.sum_nonneg fun x _ => by split <;> simp [hw]
    · rw [← hw1 i]
      apply Finset.sum_le_sum
      intro x _
      split <;> simp [hw]
  have hm (i : ι) (y : Y) : cellMoment (w i) (f i) (a i) y ∈ Set.Icc (0 : ℝ) 1 :=
    let H := cellMoment_mem (w i) (f i) (a i) (hw i) (hf0 i) (hf1 i) y
    ⟨H.1,H.2.trans (hp i y).2⟩
  have EP (y : Y) := exists_unit_interval_ultralimit U (fun i => cellMass (w i) (a i) y)
    (.of_forall fun i => hp i y)
  have EM (y : Y) := exists_unit_interval_ultralimit U (fun i => cellMoment (w i) (f i) (a i) y)
    (.of_forall fun i => hm i y)
  choose p hp₀ hp_lim using EP
  choose m hm₀ hm_lim using EM
  exact ⟨⟨p,m,hp_lim,hm_lim⟩⟩

 
theorem exists_eventual_ternary_characteristic_witness (ε : ℝ) (hε : 0 < ε) :
    ∃ (D : ℕ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧
      ∀ {ι Y : Type} {l : Filter ι} (n : ι → ℕ)
        (f : ∀ i, TWord (n i) → ℝ) (a : ∀ i, TWord (n i) → Y)
        (_hf0 : ∀ i x, 0 ≤ f i x) (_hf1 : ∀ i x, f i x ≤ 1),
        (∀ᶠ i in l, ∃ (g h : TWord (n i) → ℂ),
          (∀ x, ‖g x‖ ≤ 1) ∧ (∀ x, ‖h x‖ ≤ 1) ∧
          ε ≤ ‖tensorCorr ternaryBaseMass g (residual (tensorWordMass ternaryNoiseWeight) (f i) (a i)) h‖) →
        ∃ (P : ∀ i, UnitPhaseWord (Fin (n i)) (Fin 3)) (L : ∀ i, TWord (n i) → ℂ),
          (∀ᶠ i in l, (∀ j, (P i).val j 0 = 1) ∧
            (∀ k, D < ternaryWordDegree k → complexTernaryCoeff (L i) k = 0) ∧
            CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight)
              (fun x => L i x * wordProductTest (P i).val x) ≤ 1 ∧
            δ ≤ ‖finiteWeightedInner (tensorWordMass ternaryNoiseWeight)
              (residual (tensorWordMass ternaryNoiseWeight) (f i) (a i))
              (fun x => L i x * wordProductTest (P i).val x)‖) := by
  obtain ⟨D,δ₀,hδ₀,H⟩ := ternary_global_inverse_product_correlation ε hε
  let δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  refine ⟨D,δ,hδ,min_le_right _ _,?_⟩
  intro ι Y l n f a hf0 hf1 bad
  let W (i : ι) := UnitPhaseWord (Fin (n i)) (Fin 3) × (TWord (n i) → ℂ)
  let Good (i : ι) (p : W i) :=
    (∀ j, p.1.val j 0 = 1) ∧
    (∀ k, D < ternaryWordDegree k → complexTernaryCoeff p.2 k = 0) ∧
    CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight)
      (fun x => p.2 x * wordProductTest p.1.val x) ≤ 1 ∧
    δ ≤ ‖finiteWeightedInner (tensorWordMass ternaryNoiseWeight)
      (residual (tensorWordMass ternaryNoiseWeight) (f i) (a i))
      (fun x => p.2 x * wordProductTest p.1.val x)‖
  have hev : ∀ᶠ i in l, ∃ p : W i, Good i p := by
    filter_upwards [bad] with i hi
    obtain ⟨g,h,hg,hh,hfail⟩ := hi
    let w := tensorWordMass (n := n i) ternaryNoiseWeight
    obtain ⟨hw,_⟩ := ternaryWordMass_mem (n i)
    obtain ⟨P,L,hP,hL,hLE,hcor⟩ := H (n i) (residual w (f i) (a i)) g h
      (residual_unit_bound w (f i) (a i) hw (hf0 i) (hf1 i)) hg hh hfail
    refine ⟨(P,L),hP,hL,?_,(min_le_left _ _).trans hcor⟩
    have hphase (x : TWord (n i)) : ‖wordProductTest P.val x‖ = 1 := by
      simp [wordProductTest,norm_prod,P.property]
    simpa [CharacteristicQuantization.energy,Complex.norm_mul,hphase] using hLE
  let p (i : ι) : W i := if hi : ∃ p : W i, Good i p then Classical.choose hi
    else (⟨fun _ _ => 1,fun _ _ => norm_one⟩,fun _ => 0)
  have hp : ∀ᶠ i in l, Good i (p i) := by
    filter_upwards [hev] with i hi
    dsimp [p]
    rw [dite_eq_left hi]
    exact Classical.choose_spec hi
  exact ⟨fun i => (p i).1,fun i => (p i).2,hp⟩

end Green17.CharacteristicRefinement
end
