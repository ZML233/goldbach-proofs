import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecificLimits.Basic
import Conjectures.BenGreen.BinaryStepCount.Pack001
import Conjectures.BenGreen.BinaryStepCount.Pack018
import Conjectures.BenGreen.BinaryStepCount.Pack020
import Conjectures.BenGreen.BinaryStepCount.Pack028
import Conjectures.BenGreen.BinaryStepCount.Pack036
import Conjectures.BenGreen.BinaryStepCount.Pack044
import Conjectures.BenGreen.BinaryStepCount.Pack045

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/TernaryComplexStability.lean
section
open scoped BigOperators
namespace Green17
open Classical

noncomputable def ternaryComplexStability (θ : ℝ) {n : ℕ}
    (f : (Fin n → Fin 3) → ℂ) : ℝ :=
  ∑ x, ∑ y, tensorWordMass ternaryNoiseWeight x *
    tensorWordNoise (ternaryNoiseKernel θ) x y * (f x * star (f y)).re

noncomputable def ternaryComplexCoefficientEnergy {n : ℕ}
    (f : (Fin n → Fin 3) → ℂ) (k : Fin n → Fin 3) : ℝ :=
  (ternaryWordCoeff (fun x => (f x).re) k)^2 + (ternaryWordCoeff (fun x => (f x).im) k)^2

theorem ternaryComplexStability_factor (θ : ℝ) {n : ℕ} (f : (Fin n → Fin 3) → ℂ) :
    ternaryComplexStability θ f =
      ∑ k, θ ^ ternaryWordDegree k * ternaryComplexCoefficientEnergy f k := by
  let fr := fun x => (f x).re
  let fi := fun x => (f x).im
  let μ := tensorWordMass (n := n) ternaryNoiseWeight
  let K := tensorWordNoise (n := n) (ternaryNoiseKernel θ)
  have h := (ternaryWordNoise_bilinear θ fr fr)
  have hi := (ternaryWordNoise_bilinear θ fi fi)
  calc
    _ = (∑ x, μ x * fr x * ∑ y, K x y * fr y) +
        (∑ x, μ x * fi x * ∑ y, K x y * fi y) := by
      unfold ternaryComplexStability
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      dsimp [fr,fi,μ,K]
      rw [Complex.mul_re,Complex.conj_re,Complex.conj_im]
      ring
    _ = _ := by
      rw [h,hi,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      unfold ternaryComplexCoefficientEnergy
      change _ = θ^ternaryWordDegree k*((ternaryWordCoeff fr k)^2+(ternaryWordCoeff fi k)^2)
      ring

theorem ternaryComplexEnergy_parseval {n : ℕ} (f : (Fin n → Fin 3) → ℂ) :
    ∑ k, ternaryComplexCoefficientEnergy f k =
      ∑ x, tensorWordMass ternaryNoiseWeight x * ‖f x‖^2 := by
  unfold ternaryComplexCoefficientEnergy
  rw [Finset.sum_add_distrib, ← ternaryWordCoeff_parseval, ← ternaryWordCoeff_parseval,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_add,Complex.sq_norm,Complex.normSq_apply]
  ring

 
theorem ternaryComplexStability_low_degree (θ δ : ℝ)
    (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hδ : 0 < δ) :
    ∃ D : ℕ, ∀ {n : ℕ} (f : (Fin n → Fin 3) → ℂ),
      (∀ x, ‖f x‖ ≤ 1) → δ ≤ ternaryComplexStability θ f →
      δ/2 ≤ ∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ D),
        ternaryComplexCoefficientEnergy f k := by
  obtain ⟨D,hD⟩ : ∃ D : ℕ, θ^D < δ/2 := exists_pow_lt_of_lt_one (by positivity) hθ1
  refine ⟨D,?_⟩
  intro n f hf hstab
  have energy : ∑ k, ternaryComplexCoefficientEnergy f k ≤ 1 := by
    rw [ternaryComplexEnergy_parseval]
    have hμ1 : ∑ x : Fin n → Fin 3, tensorWordMass ternaryNoiseWeight x = 1 := by
      unfold tensorWordMass
      rw [← Fintype.prod_sum]
      have e : ∑ s : Fin 3, ternaryNoiseWeight s = 1 := by norm_num [ternaryNoiseWeight]
      simp [e]
    rw [← hμ1]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right
      (Finset.prod_nonneg (fun i _ => by norm_num [ternaryNoiseWeight]))
      (pow_le_one₀ (norm_nonneg _) (hf x))
  have hs : ternaryComplexStability θ f ≤
      (∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ D), ternaryComplexCoefficientEnergy f k) +
        (δ/2)*(∑ k, ternaryComplexCoefficientEnergy f k) := by
    rw [ternaryComplexStability_factor,Finset.sum_filter,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    have h₀ : 0 ≤ ternaryComplexCoefficientEnergy f k := add_nonneg (sq_nonneg _) (sq_nonneg _)
    by_cases hk : ternaryWordDegree k ≤ D
    · simp only [hk,ite_true]
      exact (mul_le_of_le_one_left h₀ (pow_le_one₀ hθ hθ1.le)).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) h₀))
    · simp only [hk,ite_false,zero_add]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_of_le_one hθ hθ1.le (by omega : D ≤ ternaryWordDegree k)).trans hD.le) h₀
  have ht := mul_le_of_le_one_right (show 0 ≤ δ/2 by positivity) energy
  linarith

end Green17
end

-- Green17/PhaseModulatedStability.lean
section
open scoped BigOperators
namespace Green17
namespace PhaseModulatedStability
open Classical

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]

noncomputable def modulate (f : (I → S) → ℂ) (G : I → S → ℂ) (x : I → S) : ℂ :=
  f x * star (wordProductTest G x)

noncomputable def exteriorMean (m : Finset I) (w : I → S → ℝ)
    (f : (I → S) → ℂ) (z : {i : I // i ∉ m} → S) : ℂ :=
  ∑ x : m → S, (maskWeight m w x : ℂ) * splitFn m f x z

noncomputable def exteriorEnergy (m : Finset I) (w : I → S → ℝ)
    (f : (I → S) → ℂ) : ℝ :=
    ∑ z : {i : I // i ∉ m} → S, outsideWeight m w z * ‖exteriorMean m w f z‖^2

omit [Fintype S] in
theorem maskWords_split_product (m : Finset I) (G : I → S → ℂ)
    (x : m → S) (z : {i : I // i ∉ m} → S) :
    wordProductTest G ((maskWords m).symm (x,z)) =
      wordProductTest (fun i : m => G i.val) x * (∏ i, G i.val (z i)) := by
  unfold wordProductTest
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ m)
    (fun i => G i ((maskWords m).symm (x,z) i))]
  congr 1 <;> exact Finset.prod_congr (Finset.ext fun i => by simp) (fun i _ => by
    change G i.val (if h : i.val ∈ m then x ⟨i.val,h⟩ else z ⟨i.val,h⟩) = _
    simp [i.property])

 
theorem exteriorMean_modulate_norm (m : Finset I) (w : I → S → ℝ)
    (f : (I → S) → ℂ) (G : I → S → ℂ) (z : {i : I // i ∉ m} → S)
    (hG : ∀ i a, ‖G i a‖ = 1) :
    ‖exteriorMean m w (modulate f G) z‖ =
      phaseFreezeScore m w f G z := by
  let c := ∏ i, G i.val (z i)
  have hc : ‖c‖ = 1 := by simp [c,norm_prod,hG]
  have he : exteriorMean m w (modulate f G) z = star c *
      finiteWeightedInner (maskWeight m w) (freezeOutside m f z) (wordProductTest (fun i : m => G i.val)) := by
    unfold exteriorMean finiteWeightedInner
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    change (maskWeight m w x : ℂ) * (f ((maskWords m).symm (x,z)) *
      star (wordProductTest G ((maskWords m).symm (x,z)))) = _
    rw [maskWords_split_product m G,star_mul]
    change _ = star c * ((maskWeight m w x : ℂ) *
      (f ((maskWords m).symm (x,z)) * star (wordProductTest (fun i : m => G i.val) x)))
    dsimp only [c]
    ring
  rw [he,norm_mul,norm_star,hc,one_mul,phaseFreezeScore]

theorem exteriorEnergy_modulate (m : Finset I) (w : I → S → ℝ)
    (f : (I → S) → ℂ) (G : I → S → ℂ) (hG : ∀ i a, ‖G i a‖ = 1) :
    exteriorEnergy m w (modulate f G) =
      ∑ z : {i : I // i ∉ m} → S, outsideWeight m w z *
        (phaseSliceScore (fun i => i ∈ m) w f G z)^2 := by
  unfold exteriorEnergy
  simp only [exteriorMean_modulate_norm m w f G _ hG,phaseSliceScore_finite_eq]

noncomputable def fullWeight (w : I → S → ℝ) (x : I → S) : ℝ :=
  ∏ i, w i (x i)

noncomputable def fixedCopyKernel (m : Finset I) (w : I → S → ℝ) (x y : I → S) : ℝ :=
  ∏ i, if i ∈ m then w i (y i) else if x i = y i then 1 else 0

omit [Fintype S] in
theorem fixedCopyKernel_split (m : Finset I) (w : I → S → ℝ) (x y : I → S) :
    fixedCopyKernel m w x y =
      if (maskWords m x).2 = (maskWords m y).2 then maskWeight m w (maskWords m y).1 else 0 := by
  let F (i : I) : ℝ := if i ∈ m then w i (y i) else if x i = y i then 1 else 0
  change (∏ i, F i) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ m) F]
  have h₁ : (∏ i : {i : I // i ∈ m}, F i.val) = maskWeight m w (maskWords m y).1 := by
    unfold maskWeight
    exact Finset.prod_congr (Finset.ext fun i => by simp) (fun i _ => by simp [F, i.property,maskWords])
  have h₂ : (∏ i : {i : I // i ∉ m}, F i.val) =
      if (maskWords m x).2 = (maskWords m y).2 then 1 else 0 := by
    by_cases h : (maskWords m x).2 = (maskWords m y).2
    · simp only [h, ite_true]
      apply Finset.prod_eq_one
      intro i _
      have hi := congrFun h i
      change x i.val = y i.val at hi
      simp [F,i.property,hi]
    · rw [ite_eq_right h]
      simp only [funext_iff, not_forall] at h
      obtain ⟨i, hi⟩ := h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      change x i.val ≠ y i.val at hi
      simp [F,i.property,hi]
  calc
    _ = maskWeight m w (maskWords m y).1 *
        (if (maskWords m x).2 = (maskWords m y).2 then 1 else 0) := by
      congr 1
      · exact (Finset.prod_congr (Finset.ext fun i => by simp) (fun i _ => rfl)).trans h₁
    _ = _ := by split <;> simp

 
theorem exteriorEnergy_eq_fixedCopy (m : Finset I) (w : I → S → ℝ) (g : (I → S) → ℂ) :
    (exteriorEnergy m w g : ℂ) =
      ∑ x : I → S, ∑ y : I → S,
        ((fullWeight w x * fixedCopyKernel m w x y : ℝ) : ℂ) * (g x * star (g y)) := by
  let X := ↥m → S
  let Z := {i : I // i ∉ m} → S
  let e := maskWords (S := S) m
  let wx := maskWeight m w
  let wz := outsideWeight m w
  let G := splitFn m g
  let F (x y : I → S) : ℂ :=
    ((fullWeight w x * fixedCopyKernel m w x y : ℝ) : ℂ) * (g x * star (g y))
  have hf (a b : X × Z) :
      F (e.symm a) (e.symm b) =
        if a.2 = b.2 then ((wx a.1 * wz a.2 * wx b.1 : ℝ) : ℂ) *
          (G a.1 a.2 * star (G b.1 b.2)) else 0 := by
    have hW := maskWords_product_weight m w (e.symm a)
    change wx (e (e.symm a)).1 * wz (e (e.symm a)).2 = fullWeight w (e.symm a) at hW
    rw [Equiv.apply_symm_apply] at hW
    unfold F
    rw [← hW, fixedCopyKernel_split, show maskWords m (e.symm a) = a from e.apply_symm_apply a,
      show maskWords m (e.symm b) = b from e.apply_symm_apply b]
    rcases a with ⟨a,z⟩
    rcases b with ⟨b,z'⟩
    change _ = if z = z' then _ else _
    by_cases h : z = z'
    · subst z'
      simp [G,splitFn,e,wx]
    · simp [h]
  change _ = ∑ x, ∑ y, F x y
  trans (∑ a : X × Z, ∑ b : X × Z, F (e.symm a) (e.symm b))
  · simp only [hf]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    have hs (x y : X) (z : Z) :
        (∑ z' : Z, if z = z' then ((wx x * wz z * wx y : ℝ) : ℂ) *
          (G x z * star (G y z')) else 0) =
        ((wx x * wz z * wx y : ℝ) : ℂ) * (G x z * star (G y z)) := by
      rw [Finset.sum_eq_single z]
      · simp
      · intro z' _ hz'
        simp [Ne.symm hz']
      · simp
    simp_rw [hs]
    rw [Finset.sum_comm]
    unfold exteriorEnergy exteriorMean
    simp only [Complex.ofReal_sum,Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro z _
    let H (x : X) : ℂ := (wx x : ℂ) * G x z
    have hself : ((‖∑ x, H x‖^2 : ℝ) : ℂ) = (∑ x, H x) * star (∑ x, H x) := by
      rw [Complex.sq_norm]
      exact (Complex.mul_conj (∑ x, H x)).symm
    
    change (wz z : ℂ) * ((‖∑ x, H x‖ ^ 2 : ℝ) : ℂ) = _
    rw [hself,star_sum,Finset.sum_mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [H, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  · symm
    refine Fintype.sum_equiv e _ _ ?_
    intro x
    refine Fintype.sum_equiv e _ _ ?_
    intro y
    simp

omit [Fintype S] in
def boolMask (b : I → Bool) : Finset I := Finset.univ.filter fun i => b i = true

noncomputable def mixedCopyKernel (κ : ℝ) (w : I → S → ℝ) (x y : I → S) : ℝ :=
  ∏ i, ((if x i = y i then (1-κ) else 0) + κ * w i (y i))

omit [Fintype S] in
theorem average_fixedCopyKernel (κ : ℝ) (w : I → S → ℝ) (x y : I → S) :
    (∑ b : I → Bool, bernoulliWeight (fun _ => κ) b * fixedCopyKernel (boolMask b) w x y) =
      mixedCopyKernel κ w x y := by
  let H (i : I) (b : Bool) := bernoulliAtom κ b *
    (if b = true then w i (y i) else if x i = y i then 1 else 0)
  have h (b : I → Bool) :
      bernoulliWeight (fun _ => κ) b * fixedCopyKernel (boolMask b) w x y =
      ∏ i, H i (b i) := by
    rw [bernoulliWeight,fixedCopyKernel,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp [H,boolMask]
  simp_rw [h]
  rw [← Fintype.prod_sum H]
  unfold mixedCopyKernel
  apply Finset.prod_congr rfl
  intro i _
  by_cases hh : x i = y i <;> simp [H,bernoulliAtom,hh,mul_comm,add_comm]

noncomputable def averagedExteriorEnergy (κ : ℝ) (w : I → S → ℝ)
    (g : (I → S) → ℂ) : ℝ :=
  ∑ b : I → Bool, bernoulliWeight (fun _ => κ) b * exteriorEnergy (boolMask b) w g

 
theorem averagedExteriorEnergy_eq_noise (κ : ℝ) (w : I → S → ℝ) (g : (I → S) → ℂ) :
    (averagedExteriorEnergy κ w g : ℂ) =
      ∑ x : I → S, ∑ y : I → S,
        ((fullWeight w x * mixedCopyKernel κ w x y : ℝ) : ℂ) * (g x * star (g y)) := by
  unfold averagedExteriorEnergy
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  simp_rw [exteriorEnergy_eq_fixedCopy, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [Complex.ofReal_mul]
  have he (b : I → Bool) :
      (bernoulliWeight (fun _ => κ) b : ℂ) *
        ((fullWeight w x : ℂ) * (fixedCopyKernel (boolMask b) w x y : ℂ) *
          (g x * star (g y))) =
      ((bernoulliWeight (fun _ => κ) b * fixedCopyKernel (boolMask b) w x y : ℝ) : ℂ) *
        ((fullWeight w x : ℂ) * (g x * star (g y))) := by
    push_cast
    ring
  simp_rw [he]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, average_fixedCopyKernel]
  ring

noncomputable def ternaryComplexNoiseStability {n : ℕ}
    (r : ℝ) (g : (Fin n → Fin 3) → ℂ) : ℂ :=
  ∑ x, ∑ y,
    ((tensorWordMass ternaryNoiseWeight x * tensorWordNoise (ternaryNoiseKernel r) x y : ℝ) : ℂ) *
      (g x * star (g y))

theorem averagedExteriorEnergy_ternary {n : ℕ} (κ : ℝ) (g : (Fin n → Fin 3) → ℂ) :
    (averagedExteriorEnergy κ (fun (_ : Fin n) => ternaryNoiseWeight) g : ℂ) =
      ternaryComplexNoiseStability (1-κ) g := by
  rw [averagedExteriorEnergy_eq_noise]
  unfold ternaryComplexNoiseStability
  have e (x y : Fin n → Fin 3) :
      mixedCopyKernel κ (fun (_ : Fin n) => ternaryNoiseWeight) x y =
      tensorWordNoise (ternaryNoiseKernel (1-κ)) x y := by
    unfold mixedCopyKernel tensorWordNoise
    apply Finset.prod_congr rfl
    intro i _
    rw [ternaryNoiseKernel]
    ring
  simp only [fullWeight,tensorWordMass,e]

noncomputable def fixedPhaseOverlapMass (κ : ℝ) (w : I → S → ℝ)
    (f : (I → S) → ℂ) (G : I → S → ℂ) (η : ℝ) : ℝ :=
  ∑ b : I → Bool, bernoulliWeight (fun _ => κ) b *
    ∑ z : {i : I // i ∉ boolMask b} → S,
      if η ≤ phaseSliceScore (fun i => i ∈ boolMask b) w f G z
        then outsideWeight (boolMask b) w z else 0

theorem exteriorEnergy_ge_fixedPhaseOverlapMass (κ η : ℝ) (w : I → S → ℝ)
    (f : (I → S) → ℂ) (G : I → S → ℂ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hη : 0 ≤ η)
    (hw : ∀ i v, 0 ≤ w i v) (hG : ∀ i v, ‖G i v‖ = 1) :
    η^2 * fixedPhaseOverlapMass κ w f G η ≤ averagedExteriorEnergy κ w (modulate f G) := by
  unfold fixedPhaseOverlapMass averagedExteriorEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [exteriorEnergy_modulate _ _ _ _ hG, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (bernoulliWeight_nonneg _ (fun _ => hκ) (fun _ => hκ1) _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  have hz : 0 ≤ outsideWeight (boolMask b) w z := Finset.prod_nonneg fun i _ => hw i.val _
  by_cases h : η ≤ phaseSliceScore (fun i => i ∈ boolMask b) w f G z
  · rw [ite_eq_left h, mul_comm (η^2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη h 2) hz
  · rw [ite_eq_right h, mul_zero]
    exact mul_nonneg hz (sq_nonneg _)

omit [DecidableEq I] [Fintype S] in
theorem norm_modulate (f : (I → S) → ℂ) (G : I → S → ℂ)
    (hG : ∀ i v, ‖G i v‖ = 1) (x : I → S) : ‖modulate f G x‖ = ‖f x‖ := by
  simp [modulate,wordProductTest,norm_prod,hG]

 
theorem ternary_stability_ge_fixedPhase_overlap {n : ℕ}
    (κ η δ : ℝ) (f : (Fin n → Fin 3) → ℂ) (G : Fin n → Fin 3 → ℂ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hη : 0 ≤ η) (hG : ∀ i v, ‖G i v‖ = 1)
    (hd : δ ≤ fixedPhaseOverlapMass κ (fun (_ : Fin n) => ternaryNoiseWeight) f G η) :
    η^2*δ ≤ (ternaryComplexNoiseStability (1-κ) (modulate f G)).re := by
  have H := exteriorEnergy_ge_fixedPhaseOverlapMass κ η
    (fun (_ : Fin n) => ternaryNoiseWeight) f G hκ hκ1 hη
    (fun _ _ => by norm_num [ternaryNoiseWeight]) hG
  have he := congrArg Complex.re (averagedExteriorEnergy_ternary κ (modulate f G))
  rw [Complex.ofReal_re] at he
  exact ((mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans H).trans_eq he

end PhaseModulatedStability
end Green17
end

-- Green17/FixedPhaseThinning.lean
section
open scoped BigOperators
namespace Green17
namespace FixedPhaseThinning
open Classical

theorem inner_scale_right {A : Type*} [Fintype A]
    (w : A → ℝ) (f q : A → ℂ) (c : ℂ) :
    finiteWeightedInner w f (fun a => c * q a) = star c * finiteWeightedInner w f q := by
  unfold finiteWeightedInner
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [star_mul]
  ring

theorem inner_sub_right {A : Type*} [Fintype A]
    (w : A → ℝ) (f q r : A → ℂ) :
    finiteWeightedInner w f (fun a => q a - r a) =
      finiteWeightedInner w f q - finiteWeightedInner w f r := by
  simp only [finiteWeightedInner, star_sub, mul_sub, Finset.sum_sub_distrib]

theorem norm_inner_canonical_product {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S]
    (σ : S) (w : (J → S) → ℝ) (f : (J → S) → ℂ) (P : J → S → ℂ)
    (hP : ∀ i, ‖P i σ‖ = 1) :
    ‖finiteWeightedInner w f (fun x => ∏ i, canonicalPhase σ (P i) (x i))‖ =
      ‖finiteWeightedInner w f (wordProductTest P)‖ := by
  let c := ∏ i, star (P i σ)
  have hc : ‖c‖ = 1 := by simp [c, norm_prod,hP]
  have h : (fun x : J → S => ∏ i, canonicalPhase σ (P i) (x i)) =
      fun x => c * wordProductTest P x := by
    funext x
    simp only [canonicalPhase, Finset.prod_mul_distrib, c, wordProductTest, mul_comm]
  rw [h, inner_scale_right, norm_mul, norm_star, hc, one_mul]

 
theorem phase_overlap_transfer {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S]
    (σ : S) (w : J → S → ℝ) (f : (J → S) → ℂ)
    (P G : J → S → ℂ) (r : ℝ)
    (hw : ∀ i v, 0 ≤ w i v) (hw1 : ∀ i, ∑ v, w i v = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hP : ∀ i v, ‖P i v‖ = 1)
    (hG : ∀ i v, ‖G i v‖ = 1) (hr : 0 ≤ r)
    (hclose : canonicalPhaseDistanceSq σ P G ≤ r^2) :
    let W := fun x : J → S => ∏ i, w i (x i)
    ‖finiteWeightedInner W f (wordProductTest P)‖ ≤
      ‖finiteWeightedInner W f (wordProductTest G)‖ + r := by
  dsimp only
  let W (x : J → S) := ∏ i, w i (x i)
  let P' (x : J → S) := ∏ i, canonicalPhase σ (P i) (x i)
  let G' (x : J → S) := ∏ i, canonicalPhase σ (G i) (x i)
  obtain ⟨c,hc,hD⟩ := canonicalPhase_product_distance_le σ w P G hw hw1 hP hG
  let PC (x : J → S) := c * P' x
  have hW (x : J → S) : 0 ≤ W x := Finset.prod_nonneg fun i _ => hw i _
  have he : ∑ x, W x * ‖f x‖^2 ≤ 1 := by
    rw [← wordProductMass_total w hw1]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hW x)
      (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hf x) 2)
  have hd : ‖finiteWeightedInner W f PC - finiteWeightedInner W f G'‖ ≤ r := by
    rw [← inner_sub_right]
    apply (sq_le_sq₀ (norm_nonneg _) hr).1
    have H := finiteWeightedInner_norm_sq_le_weightedSq W f (fun a => PC a - G' a) hW
    refine H.trans ?_
    refine (mul_le_of_le_one_left (Finset.sum_nonneg fun x _ => mul_nonneg (hW x) (sq_nonneg _)) he).trans ?_
    exact hD.trans hclose
  have hp : ‖finiteWeightedInner W f PC‖ = ‖finiteWeightedInner W f (wordProductTest P)‖ := by
    unfold PC
    rw [inner_scale_right,norm_mul,norm_star,hc,one_mul]
    exact norm_inner_canonical_product σ W f P (fun i => hP i σ)
  have hg : ‖finiteWeightedInner W f G'‖ = ‖finiteWeightedInner W f (wordProductTest G)‖ :=
    norm_inner_canonical_product σ W f G (fun i => hG i σ)
  rw [← hp, ← hg]
  let A := finiteWeightedInner W f PC
  let B := finiteWeightedInner W f G'
  calc
    ‖A‖ = ‖B+(A-B)‖ := by rw [add_sub_cancel]
    _ ≤ ‖B‖ + ‖A-B‖ := norm_add_le _ _
    _ ≤ ‖B‖ + r := add_le_add_right hd _

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]

theorem phase_slice_transfer (k : Finset I) (σ : S) (w : I → S → ℝ)
    (f : (I → S) → ℂ) (P G : I → S → ℂ) (z : {i : I // i ∉ k} → S) (r : ℝ)
    (hw : ∀ i v, 0 ≤ w i v) (hw1 : ∀ i, ∑ v, w i v = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hP : ∀ i v, ‖P i v‖ = 1)
    (hG : ∀ i v, ‖G i v‖ = 1) (hr : 0 ≤ r)
    (hd : maskedPhaseDistance k σ P G ≤ r^2) :
    phaseSliceScore (fun i => i ∈ k) w f P z ≤
      phaseSliceScore (fun i => i ∈ k) w f G z + r := by
  let J := {i : I // i ∈ k}
  let : Fintype J := Subtype.fintype (fun i => i ∈ k)
  have hD : canonicalPhaseDistanceSq σ (fun i : J => P i.val) (fun i : J => G i.val) =
      maskedPhaseDistance k σ P G := by
    unfold canonicalPhaseDistanceSq maskedPhaseDistance
    convert Finset.sum_coe_sort k (fun i => ∑ a, ‖canonicalPhase σ (P i) a -
      canonicalPhase σ (G i) a‖^2) using 1
    congr 1
    exact congrArg (fun h : Fintype J => @Finset.univ J h) (Subsingleton.elim _ _)
  unfold phaseSliceScore
  exact phase_overlap_transfer σ (fun i : J => w i.val) (maskSlice (fun i => i ∈ k) f z)
    (fun i => P i.val) (fun i => G i.val) r (fun i => hw i.val) (fun i => hw1 i.val)
    (fun _ => hf _) (fun i => hP i.val) (fun i => hG i.val) hr (hD.trans_le hd)

def thinMask (m : Finset I) (b : m → Bool) : Finset I :=
  (Finset.univ.filter fun i => b i = true).image Subtype.val

omit [Fintype I] in
theorem thinMask_subset (m : Finset I) (b : m → Bool) : thinMask m b ⊆ m := by
  intro i hi
  rcases Finset.mem_image.mp hi with ⟨j,_,rfl⟩
  exact j.property

omit [Fintype I] in
theorem thinMask_distance_eq (m : Finset I) (b : m → Bool) (σ : S)
    (P G : I → S → ℂ) :
    maskedPhaseDistance (thinMask m b) σ P G =
      ∑ i : m, if b i then ∑ s, ‖canonicalPhase σ (P i.val) s -
        canonicalPhase σ (G i.val) s‖^2 else 0 := by
  unfold maskedPhaseDistance thinMask
  rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h), Finset.sum_filter]

omit [Fintype I] in
theorem thinMask_distance_mean (m : Finset I) (σ : S) (P G : I → S → ℂ) (γ : ℝ) :
    (∑ b : m → Bool, bernoulliWeight (fun _ => γ) b *
      maskedPhaseDistance (thinMask m b) σ P G) = γ * maskedPhaseDistance m σ P G := by
  let d (i : I) : ℝ := ∑ s, ‖canonicalPhase σ (P i) s - canonicalPhase σ (G i) s‖^2
  change _ = γ * ∑ i ∈ m, d i
  rw [← Finset.sum_coe_sort m d, Finset.mul_sum]
  simp_rw [thinMask_distance_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have H (b : m → Bool) : bernoulliWeight (fun _ => γ) b *
      (if b i then d i.val else 0) =
      ((if b i then (1:ℝ) else 0) * bernoulliWeight (fun _ => γ) b) * d i.val := by
    cases b i <;> simp [mul_comm]
  change (∑ b : m → Bool, bernoulliWeight (fun _ => γ) b *
    (if b i then d i.val else 0)) = _
  simp_rw [H]
  rw [← Finset.sum_mul, bernoulli_weighted_indicator]

 
noncomputable def freshPhaseMass (m k : Finset I)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (G : I → S → ℂ)
    (a : {i : I // i ∉ m} → S) (ε : ℝ) : ℝ :=
  letI : Fintype ↥m := Subtype.fintype (fun i : I => i ∈ m)
  ∑ b : {i : ↥m // i.val ∉ k} → S,
    if ε ≤ phaseSliceScore (fun i => i ∈ k) w f G
        (maskComposeOutside (fun i => i ∈ m) (fun i => i ∈ k) a b)
    then ∏ i, w i.val.val (b i) else 0

theorem freshPhaseMass_nonneg (m k : Finset I)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (G : I → S → ℂ)
    (a : {i : I // i ∉ m} → S) (ε : ℝ) (hw : ∀ i s, 0 ≤ w i s) :
    0 ≤ freshPhaseMass m k w f G a ε := by
  unfold freshPhaseMass
  apply Finset.sum_nonneg
  intro b _
  split
  · exact Finset.prod_nonneg fun i _ => hw i.val.val (b i)
  · exact le_rfl

theorem freshPhaseMass_le (m k : Finset I) (hkm : k ⊆ m) (σ : S)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P G : I → S → ℂ)
    (a : {i : I // i ∉ m} → S) (ε : ℝ)
    (hε : 0 ≤ ε) (hw : ∀ i v, 0 ≤ w i v) (hw1 : ∀ i, ∑ v, w i v = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hP : ∀ i v, ‖P i v‖ = 1) (hG : ∀ i v, ‖G i v‖ = 1)
    (hcor : ε ≤ phaseSliceScore (fun i => i ∈ m) w f P a)
    (hd : maskedPhaseDistance k σ P G ≤ (ε/4)^2) :
    ε/2 ≤ freshPhaseMass m k w f G a (ε/4) := by
  let : Fintype ↥m := Subtype.fintype (fun i : I => i ∈ m)
  have H := nested_phase_persistence m k hkm w f P a ε hε hw hw1 hf hP hcor
  unfold freshPhaseMass
  refine H.trans (Finset.sum_le_sum ?_)
  intro b _
  let z := maskComposeOutside (fun i => i ∈ m) (fun i => i ∈ k) a b
  let μ := ∏ i, w i.val.val (b i)
  have hμ : 0 ≤ μ := Finset.prod_nonneg fun i _ => hw i.val.val (b i)
  change (if ε/2 ≤ phaseSliceScore (fun i => i ∈ k) w f P z then μ else 0) ≤
    if ε/4 ≤ phaseSliceScore (fun i => i ∈ k) w f G z then μ else 0
  by_cases hb : ε/2 ≤ phaseSliceScore (fun i => i ∈ k) w f P z
  · have H' := phase_slice_transfer k σ w f P G z (ε/4) hw hw1 hf hP hG (by positivity) hd
    have hG' : ε/4 ≤ phaseSliceScore (fun i => i ∈ k) w f G z := by linarith
    rw [ite_eq_left hb, ite_eq_left hG']
  · rw [ite_eq_right hb]
    split <;> first | exact hμ | exact le_rfl

 
theorem thin_fixed_phase_mass (m : Finset I) (σ : S)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P G : I → S → ℂ)
    (a : {i : I // i ∉ m} → S) (ε K γ : ℝ)
    (hε : 0 < ε) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hw : ∀ i v, 0 ≤ w i v) (hw1 : ∀ i, ∑ v, w i v = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hP : ∀ i v, ‖P i v‖ = 1) (hG : ∀ i v, ‖G i v‖ = 1)
    (hcor : ε ≤ phaseSliceScore (fun i => i ∈ m) w f P a)
    (hd : maskedPhaseDistance m σ P G ≤ K) (hγK : γ*K ≤ (ε/4)^2 / 2) :
    ε/4 ≤ ∑ b : m → Bool, bernoulliWeight (fun _ => γ) b *
      freshPhaseMass m (thinMask m b) w f G a (ε/4) := by
  let μ (b : m → Bool) := bernoulliWeight (fun _ => γ) b
  let D (b : m → Bool) := maskedPhaseDistance (thinMask m b) σ P G
  let t := (ε/4)^2
  have hμ (b : m → Bool) : 0 ≤ μ b :=
    bernoulliWeight_nonneg _ (fun _ => hγ) (fun _ => hγ1) b
  have hD (b : m → Bool) : 0 ≤ D b := by
    unfold D maskedPhaseDistance
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun s _ => sq_nonneg _
  have ht : 0 < t := by dsimp [t]; positivity
  have hmean : ∑ b, μ b * D b ≤ t/2 := by
    change (∑ b : m → Bool, bernoulliWeight (fun _ => γ) b *
      maskedPhaseDistance (thinMask m b) σ P G) ≤ _
    rw [thinMask_distance_mean]
    exact (mul_le_mul_of_nonneg_left hd hγ).trans hγK
  have hbad : (∑ b, if t < D b then μ b else 0) ≤ 1/2 := by
    have H := VoteGoodEdges.finite_markov_bound μ D t (t/2) hμ hD ht hmean
    convert H using 1
    field_simp [ht.ne']
  have htot : (∑ b, if D b ≤ t then μ b else 0) +
      (∑ b, if t < D b then μ b else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← sum_bernoulliWeight (fun (_ : m) => γ)]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : D b ≤ t
    · simp [h,not_lt_of_ge h,μ]
    · simp [h,lt_of_not_ge h,μ]
  have hmass : 1/2 ≤ ∑ b, if D b ≤ t then μ b else 0 := by linarith
  calc
    ε/4 = (ε/2) * (1/2) := by ring
    _ ≤ (ε/2) * (∑ b, if D b ≤ t then μ b else 0) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro b _
      by_cases hb : D b ≤ t
      · rw [ite_eq_left hb, mul_comm (ε/2)]
        exact mul_le_mul_of_nonneg_left
          (freshPhaseMass_le m (thinMask m b) (thinMask_subset m b) σ w f P G a ε hε.le
            hw hw1 hf hP hG hcor hb) (hμ b)
      · rw [ite_eq_right hb, mul_zero]
        exact mul_nonneg (hμ b) (freshPhaseMass_nonneg _ _ w f G a _ hw)

 
noncomputable def phaseExteriorMass (k : Finset I)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (G : I → S → ℂ) (ε : ℝ) : ℝ :=
  ∑ z : {i : I // i ∉ k} → S,
    if ε ≤ phaseSliceScore (fun i => i ∈ k) w f G z
    then ∏ i, w i.val (z i) else 0

theorem sum_freshPhaseMass_eq (m k : Finset I) (hkm : k ⊆ m)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (G : I → S → ℂ) (ε : ℝ) :
    (∑ a : {i : I // i ∉ m} → S, (∏ i, w i.val (a i)) *
      freshPhaseMass m k w f G a ε) = phaseExteriorMass k w f G ε := by
  let p (z : {i : I // i ∉ k} → S) := ε ≤ phaseSliceScore (fun i => i ∈ k) w f G z
  have H := maskOutside_sum_compose (fun i => i ∈ m) (fun i => i ∈ k) (fun _ h => hkm h)
    w (fun z => if p z then (1:ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero] at H
  unfold freshPhaseMass phaseExteriorMass
  exact H

 
theorem frequentPhaseMass_thin_fixed (m : Finset I) (σ : S)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (G : I → S → ℂ) (ε K γ : ℝ)
    (hε : 0 < ε) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hw : ∀ i v, 0 ≤ w i v) (hw1 : ∀ i, ∑ v, w i v = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hG : ∀ i v, ‖G i v‖ = 1)
    (hγK : γ*K ≤ (ε/4)^2 / 2) :
    frequentPhaseMass m σ w f G ε K * (ε/4) ≤
      ∑ b : m → Bool, bernoulliWeight (fun _ => γ) b *
        phaseExteriorMass (thinMask m b) w f G (ε/4) := by
  let A := {i : I // i ∉ m} → S
  let μ (a : A) := ∏ i, w i.val (a i)
  let ν (b : m → Bool) := bernoulliWeight (fun _ => γ) b
  let T (a : A) := ∃ P : UnitPhaseWord I S,
    ε ≤ phaseSliceScore (fun i => i ∈ m) w f P.val a ∧ maskedPhaseDistance m σ G P.val ≤ K
  let F (a : A) (b : m → Bool) := freshPhaseMass m (thinMask m b) w f G a (ε/4)
  have h (a : A) : (if T a then ε/4 else 0) ≤ ∑ b, ν b * F a b := by
    by_cases hT : T a
    · rw [ite_eq_left hT]
      obtain ⟨P,hP,hD⟩ := hT
      have same : maskedPhaseDistance m σ P.val G = maskedPhaseDistance m σ G P.val := by
        unfold maskedPhaseDistance
        simp only [norm_sub_rev]
      exact thin_fixed_phase_mass m σ w f P.val G a ε K γ hε hγ hγ1 hw hw1 hf
        P.property hG hP (same.trans_le hD) hγK
    · rw [ite_eq_right hT]
      apply Finset.sum_nonneg
      intro b _
      exact mul_nonneg (bernoulliWeight_nonneg _ (fun _ => hγ) (fun _ => hγ1) _)
        (freshPhaseMass_nonneg _ _ w f G a _ hw)
  calc
    _ = ∑ a : A, μ a * (if T a then ε/4 else 0) := by
      unfold frequentPhaseMass
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      by_cases he : T a <;> simp [T,μ] at he ⊢
    _ ≤ ∑ a : A, μ a * ∑ b, ν b * F a b :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a)
        (Finset.prod_nonneg fun i _ => hw i.val (a i))
    _ = ∑ b, ν b * ∑ a : A, μ a * F a b := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [show (∑ a : A, μ a * F a b) = phaseExteriorMass (thinMask m b) w f G (ε/4)
        from sum_freshPhaseMass_eq m (thinMask m b) (thinMask_subset m b) w f G (ε/4)]

 
theorem exists_positive_thinning_rate (ε K : ℝ) (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ γ*K ≤ (ε/4)^2/2 := by
  let M := max 1 K
  let t := (ε/4)^2/2
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left ..)
  have ht : 0 < t := by dsimp [t]; positivity
  let γ := min 1 (t/M)
  have hγ : 0 < γ := lt_min zero_lt_one (div_pos ht hM)
  refine ⟨γ,hγ,min_le_left ..,?_⟩
  calc
    γ*K ≤ γ*M := mul_le_mul_of_nonneg_left (le_max_right 1 K) hγ.le
    _ ≤ t := (le_div_iff₀ hM).mp (min_le_right _ _)

end FixedPhaseThinning
end Green17
end

-- Green17/GlobalFrequentPhase.lean
section
open scoped BigOperators
namespace Green17
open Classical FairChildMaskLaw

theorem frequentPhaseMass_of_near {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (m : Finset I) (σ : S) (w : I → S → ℝ)
    (f : (I → S) → ℂ) (P Q : I → S → ℂ) (ε K D : ℝ)
    (hw : ∀ i s, 0 ≤ w i s) (hD : maskedPhaseDistance m σ P Q ≤ D) :
    frequentPhaseMass m σ w f Q ε K ≤
      frequentPhaseMass m σ w f P ε (2*(D+K)) := by
  unfold frequentPhaseMass
  apply Finset.sum_le_sum
  intro a _
  let H (R : UnitPhaseWord I S) := ε ≤ phaseSliceScore (fun i => i ∈ m) w f R.val a
  by_cases ha : ∃ R : UnitPhaseWord I S, H R ∧ maskedPhaseDistance m σ Q R.val ≤ K
  · obtain ⟨R,hR,hd⟩ := ha
    have htri := maskedPhaseDistance_triangle m σ P R.val Q
    rw [maskedPhaseDistance_symm m σ R.val Q] at htri
    have h : maskedPhaseDistance m σ P R.val ≤ 2*(D+K) := by linarith
    rw [ite_eq_left (show ∃ R : UnitPhaseWord I S, H R ∧ maskedPhaseDistance m σ Q R.val ≤ K from ⟨R,hR,hd⟩),
      ite_eq_left (show ∃ R : UnitPhaseWord I S, H R ∧ maskedPhaseDistance m σ P R.val ≤ 2*(D+K) from ⟨R,hR,h⟩)]
  · rw [ite_eq_right ha]
    split
    · exact Finset.prod_nonneg fun i _ => hw i.val (a i)
    · exact le_rfl

 
theorem global_frequent_phase_of_parents {S : Type} [Fintype S]
    (σ : S) (N : ℕ) (r ε τ q K R : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hε : 0 < ε) (hτ : 0 < τ) (hq : 0 < q) (hK : 0 ≤ K) (hR : 0 ≤ R) :
    ∃ C δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (w : Fin n → S → ℝ) (f : (Fin n → S) → ℂ),
    (∀ i s, 0 ≤ w i s) → (∀ i, ∑ s, w i s = 1) → (∀ x, ‖f x‖ ≤ 1) →
    (∀ (m : Finset (Fin n)) (z : {i : Fin n // i ∉ m} → S),
      ∃ L : Finset (UnitPhaseWord (Fin n) S), L.card ≤ N ∧
        ∀ P : UnitPhaseWord (Fin n) S, τ/2 ≤ phaseSliceScore (fun i => i ∈ m) w f P.val z →
          ∃ Q ∈ L, maskedPhaseDistance m σ P.val Q.val ≤ R) →
    (ε ≤ ∑ a : Fin n → Bool, if ∃ P : UnitPhaseWord (Fin n) S,
      q ≤ frequentPhaseMass (maskFinset a) σ w f P.val τ K then bernoulliWordMass r a else 0) →
    ∃ G : UnitPhaseWord (Fin n) S, (∀ i, G.val i σ = 1) ∧
      δ ≤ ∑ a : Fin n → Bool,
        if q*(τ/2) ≤ frequentPhaseMass (maskFinset a) σ w f G.val (τ/2) C
        then bernoulliWordMass (childBias r) a else 0 := by
  let s := q*(τ/2)
  have hs : 0 < s := by positivity
  let N' := ⌈(N:ℝ)/s⌉₊ + 1
  have hN' : 0 < N' := by omega
  obtain ⟨C,δ,hδ,H⟩ := global_phase_choice_of_parent_lists σ N' hN' r ε (8*(K+R))
    hr hr1 hε (by positivity)
  refine ⟨2*(C+K),δ,hδ,?_⟩
  intro n w f hw hw1 hf hLoc hPa
  choose L hL using hLoc
  let W := Fin n → Bool
  let U := UnitPhaseWord (Fin n) S
  let d (a : W) (P : U) := frequentPhaseMass (maskFinset a) σ w f P.val (τ/2) K
  have hn (a : W) := exists_frequent_phase_net (maskFinset a) σ w f (τ/2) K R s N
    (L (maskFinset a)) hw hw1 hs (fun z => (hL _ z).1) (fun z => (hL _ z).2)
  choose A hA using hn
  have hCard (a : W) : (A a).card ≤ N' := by
    have he := (hA a).1.trans (Nat.le_ceil ((N:ℝ)/s))
    have he' : (A a).card ≤ ⌈(N:ℝ)/s⌉₊ := by exact_mod_cast he
    exact he'.trans (Nat.le_succ _)
  let dummy : U := ⟨fun _ _ => 1,fun _ _ => norm_one⟩
  obtain ⟨l,hl⟩ := exists_slot_paddedShortlist A dummy N' hCard
  let Pa (a : W) := ∃ P : U, q ≤ frequentPhaseMass (maskFinset a) σ w f P.val τ K
  let Ch (a : W) := (A a).Nonempty
  have hW (p : W) (hp : Pa p) : ∃ P : U,
      ∀ a, childOf p a → Ch a ∧ ∃ j, maskedPhaseDistance (maskFinset a) σ P.val (l a j).val ≤ 8*(K+R) := by
    obtain ⟨P,hP⟩ := hp
    refine ⟨P,?_⟩
    intro a ha
    have h := frequentPhaseMass_child (maskFinset p) (maskFinset a)
      (maskFinset_subset_of_child ha) σ w f P.val τ K hτ.le hw hw1 hf
    have hg : s ≤ d a P := (mul_le_mul_of_nonneg_right hP (by positivity)).trans h
    obtain ⟨Q,hQ,hDQ⟩ := (hA a).2.2 P hg
    obtain ⟨hCh,j,hj⟩ := (hl a Q).mp hQ
    exact ⟨hCh,j,by simpa [hj] using hDQ⟩
  obtain ⟨G,hG,hmass⟩ := H n Pa Ch l hPa hW
  refine ⟨G,hG,hmass.trans ?_⟩
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : Ch a ∧ ∃ j, maskedPhaseDistance (maskFinset a) σ G.val (l a j).val ≤ C
  · obtain ⟨ha',j,hD⟩ := ha
    have hmem : l a j ∈ A a := (hl a _).mpr ⟨ha',j,rfl⟩
    have hh : s ≤ d a (l a j) := (hA a).2.1 _ hmem
    have hfq := frequentPhaseMass_of_near (maskFinset a) σ w f G.val (l a j).val (τ/2) K C hw hD
    have Hq : q*(τ/2) ≤ frequentPhaseMass (maskFinset a) σ w f G.val (τ/2) (2*(C+K)) :=
      hh.trans hfq
    rw [ite_eq_left (show Ch a ∧ ∃ j, maskedPhaseDistance (maskFinset a) σ G.val (l a j).val ≤ C
      from ⟨ha',j,hD⟩),ite_eq_left Hq]
  · rw [ite_eq_right ha]
    split
    · have hp := childParameters r hr hr1
      exact bernoulliWordMass_nonneg _ hp.1.le hp.2.1.le a
    · exact le_rfl

end Green17
end

-- Green17/PhaseThinMaskLaw.lean
section
open scoped BigOperators
namespace Green17
open Classical FixedPhaseThinning

theorem thinMask_eq_and {n : ℕ} (a b : Fin n → Bool) :
    thinMask (maskFinset a) (fun i => b i.val) = maskFinset (fun i => a i && b i) := by
  ext i
  simp only [thinMask,maskFinset,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,
    true_and,Bool.and_eq_true]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨(Finset.mem_filter.mp j.property).2,(Finset.mem_filter.mp hj).2⟩
  · rintro ⟨ha,hb⟩
    exact ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,rfl⟩

private theorem bit_and_push (p q : ℝ) (x : Bool) :
    (∑ a : Bool × Bool, if (a.1 && a.2) = x
      then bernoulliBitMass p a.1 * bernoulliBitMass q a.2 else 0) =
      bernoulliBitMass (p*q) x := by
  cases x <;> simp [Fintype.sum_prod_type,bernoulliBitMass] <;> ring

theorem phase_thin_mask_expectation {n : ℕ} (p q : ℝ) (F : Finset (Fin n) → ℝ) :
    (∑ a : Fin n → Bool, bernoulliWordMass p a *
        ∑ b : maskFinset a → Bool, bernoulliWeight (fun _ => q) b *
          F (thinMask (maskFinset a) b)) =
      ∑ c : Fin n → Bool, bernoulliWordMass (p*q) c * F (maskFinset c) := by
  have hq : ∑ b : Bool, bernoulliBitMass q b = 1 := by simp [bernoulliBitMass]
  have h (a : Fin n → Bool) :
      (∑ b : maskFinset a → Bool, bernoulliWeight (fun _ => q) b * F (thinMask (maskFinset a) b)) =
        ∑ b : Fin n → Bool, bernoulliWordMass q b * F (maskFinset (fun i => a i && b i)) := by
    symm
    have H := productWord_sum_marginal (fun i => i ∈ maskFinset a)
      (fun _ => bernoulliBitMass q) (fun _ => hq) (fun b => F (thinMask (maskFinset a) b))
    calc
      _ = ∑ b : Fin n → Bool, (∏ i, bernoulliBitMass q (b i)) *
          F (thinMask (maskFinset a) (fun i => b i.val)) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [thinMask_eq_and]
        rfl
      _ = _ := H.trans (by
        apply Finset.sum_congr
        · ext i
          simp
        · intro b _
          unfold bernoulliWeight
          congr 2
          ext i
          simp)
  simp_rw [h, Finset.mul_sum]
  let W (z : Bool × Bool) := bernoulliBitMass p z.1 * bernoulliBitMass q z.2
  let e := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool)).symm
  calc
    _ = ∑ z : Fin n → Bool × Bool, (∏ i, W (z i)) *
        F (maskFinset (fun i => (z i).1 && (z i).2)) := by
      rw [← Fintype.sum_prod_type (fun z : (Fin n → Bool) × (Fin n → Bool) =>
        bernoulliWordMass p z.1 * (bernoulliWordMass q z.2 * F (maskFinset (fun i => z.1 i && z.2 i))))]
      apply Fintype.sum_equiv e
      intro z
      unfold bernoulliWordMass
      dsimp [e,W]
      rw [Finset.prod_mul_distrib]
      simp only [Equiv.arrowProdEquivProdArrow, Equiv.symm_mk, Equiv.coe_fn_mk]
      ring
    _ = _ := by
      rw [productWord_sum_pushforward (fun _ : Fin n => fun z : Bool × Bool => z.1 && z.2)
        (fun _ => W) (fun c => F (maskFinset c))]
      simp_rw [W,bit_and_push]
      rfl

end Green17
end

-- Green17/GlobalFixedPhase.lean
section
open scoped BigOperators
namespace Green17
namespace GlobalFixedPhase
open Classical FixedPhaseThinning PhaseModulatedStability

theorem boolMask_eq_maskFinset {n : ℕ} (c : Fin n → Bool) : boolMask c = maskFinset c := rfl

theorem bernoulliWeight_eq_wordMass {n : ℕ} (p : ℝ) (b : Fin n → Bool) :
    bernoulliWeight (fun _ => p) b = bernoulliWordMass p b := rfl

theorem fixedPhaseOverlapMass_eq_maskSum {n : ℕ} {S : Type*} [Fintype S]
    (p : ℝ) (w : Fin n → S → ℝ) (f : (Fin n → S) → ℂ) (G : Fin n → S → ℂ) (η : ℝ) :
    fixedPhaseOverlapMass p w f G η =
      ∑ b : Fin n → Bool, bernoulliWordMass p b * phaseExteriorMass (maskFinset b) w f G η := by
  unfold fixedPhaseOverlapMass phaseExteriorMass outsideWeight
  simp only [boolMask_eq_maskFinset,bernoulliWeight_eq_wordMass]
  apply Finset.sum_congr rfl
  intro b _
  congr 1

 
theorem fixedPhaseOverlapMass_of_global {n : ℕ} {S : Type*} [Fintype S]
    (σ : S) (ρ γ q δ τ K : ℝ) (w : Fin n → S → ℝ)
    (f : (Fin n → S) → ℂ) (G : UnitPhaseWord (Fin n) S)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hq : 0 ≤ q) (hτ : 0 < τ) (hγK : γ*K ≤ (τ/4)^2/2)
    (hw : ∀ i v, 0 ≤ w i v) (hw1 : ∀ i, ∑ v, w i v = 1) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hm : δ ≤ ∑ a : Fin n → Bool,
      if q ≤ frequentPhaseMass (maskFinset a) σ w f G.val τ K then bernoulliWordMass ρ a else 0) :
    δ*(q*(τ/4)) ≤ fixedPhaseOverlapMass (ρ*γ) w f G.val (τ/4) := by
  rw [fixedPhaseOverlapMass_eq_maskSum, ← phase_thin_mask_expectation ρ γ
    (fun m => phaseExteriorMass m w f G.val (τ/4))]
  have hqτ : 0 ≤ q*(τ/4) := by positivity
  refine (mul_le_mul_of_nonneg_right hm hqτ).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  have ha : 0 ≤ bernoulliWordMass ρ a := bernoulliWordMass_nonneg ρ hρ hρ1 a
  by_cases h : q ≤ frequentPhaseMass (maskFinset a) σ w f G.val τ K
  · rw [ite_eq_left h]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h (by positivity)).trans
      (frequentPhaseMass_thin_fixed (maskFinset a) σ w f G.val τ K γ hτ hγ hγ1
        hw hw1 hf G.property hγK)) ha
  · rw [ite_eq_right h, zero_mul]
    apply mul_nonneg ha
    apply Finset.sum_nonneg
    intro b _
    apply mul_nonneg (bernoulliWeight_nonneg _ (fun _ => hγ) (fun _ => hγ1) _)
    unfold phaseExteriorMass
    apply Finset.sum_nonneg
    intro z _
    split
    · exact Finset.prod_nonneg fun i _ => hw i.val (z i)
    · exact le_rfl

theorem ternaryComplexNoiseStability_re_eq {n : ℕ} (r : ℝ) (g : (Fin n → Fin 3) → ℂ) :
    (ternaryComplexNoiseStability r g).re = ternaryComplexStability r g := by
  unfold ternaryComplexNoiseStability ternaryComplexStability
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re]

 
theorem ternary_stability_of_global_frequent (ρ q δ τ K : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hq : 0 < q) (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ r L : ℝ, 0 ≤ r ∧ r < 1 ∧ 0 < L ∧
      ∀ {n : ℕ} (σ : Fin 3) (f : (Fin n → Fin 3) → ℂ)
        (G : UnitPhaseWord (Fin n) (Fin 3)),
        (∀ x, ‖f x‖ ≤ 1) →
        (δ ≤ ∑ a : Fin n → Bool, if q ≤ frequentPhaseMass (maskFinset a) σ
          (fun _ => ternaryNoiseWeight) f G.val τ K then bernoulliWordMass ρ a else 0) →
        L ≤ ternaryComplexStability r (modulate f G.val) := by
  obtain ⟨γ,hγ,hγ1,hγK⟩ := exists_positive_thinning_rate τ K hτ
  let κ := ρ*γ
  have hκ : 0 < κ := mul_pos hρ hγ
  have hκ1 : κ ≤ 1 := (mul_le_of_le_one_right hρ.le hγ1).trans hρ1
  refine ⟨1-κ,(τ/4)^2*(δ*(q*(τ/4))),sub_nonneg.mpr hκ1,by linarith,by positivity,?_⟩
  intro n σ f G hf hm
  have H := fixedPhaseOverlapMass_of_global σ ρ γ q δ τ K (fun _ => ternaryNoiseWeight)
    f G hρ.le hρ1 hγ.le hγ1 hq.le hτ hγK (fun _ _ => by norm_num [ternaryNoiseWeight])
    (fun _ => by norm_num [ternaryNoiseWeight]) hf hm
  have HS := ternary_stability_ge_fixedPhase_overlap κ (τ/4) (δ*(q*(τ/4))) f G.val
    hκ.le hκ1 (by positivity) G.property H
  rw [ternaryComplexNoiseStability_re_eq] at HS
  exact HS

theorem ternary_low_degree_of_global_frequent (ρ q δ τ K : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hq : 0 < q) (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ D : ℕ, ∃ L : ℝ, 0 < L ∧
      ∀ {n : ℕ} (σ : Fin 3) (f : (Fin n → Fin 3) → ℂ)
        (G : UnitPhaseWord (Fin n) (Fin 3)),
        (∀ x, ‖f x‖ ≤ 1) →
        (δ ≤ ∑ a : Fin n → Bool, if q ≤ frequentPhaseMass (maskFinset a) σ
          (fun _ => ternaryNoiseWeight) f G.val τ K then bernoulliWordMass ρ a else 0) →
        L ≤ ∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ D),
          ternaryComplexCoefficientEnergy (modulate f G.val) k := by
  obtain ⟨r,L,hr,hr1,hL,H⟩ := ternary_stability_of_global_frequent ρ q δ τ K hρ hρ1 hq hδ hτ
  obtain ⟨D,HD⟩ := ternaryComplexStability_low_degree r L hr hr1 hL
  refine ⟨D,L/2,by positivity,?_⟩
  intro n σ f G hf hm
  exact HD (modulate f G.val)
    (fun x => (norm_modulate f G.val G.property x).trans_le (hf x)) (H σ f G hf hm)

 
theorem ternary_low_degree_of_frequent_parents (σ : Fin 3) (N : ℕ)
    (p ε τ q K R : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hε : 0 < ε) (hτ : 0 < τ) (hq : 0 < q) (hK : 0 ≤ K) (hR : 0 ≤ R) :
    ∃ D : ℕ, ∃ L : ℝ, 0 < L ∧ ∀ (n : ℕ) (f : (Fin n → Fin 3) → ℂ),
      (∀ x, ‖f x‖ ≤ 1) →
      (∀ (m : Finset (Fin n)) (z : {i : Fin n // i ∉ m} → Fin 3),
        ∃ A : Finset (UnitPhaseWord (Fin n) (Fin 3)), A.card ≤ N ∧
          ∀ P : UnitPhaseWord (Fin n) (Fin 3),
            τ/2 ≤ phaseSliceScore (fun i => i ∈ m) (fun _ => ternaryNoiseWeight) f P.val z →
              ∃ Q ∈ A, maskedPhaseDistance m σ P.val Q.val ≤ R) →
      (ε ≤ ∑ a : Fin n → Bool, if ∃ P : UnitPhaseWord (Fin n) (Fin 3),
        q ≤ frequentPhaseMass (maskFinset a) σ (fun _ => ternaryNoiseWeight) f P.val τ K
        then bernoulliWordMass p a else 0) →
      ∃ G : UnitPhaseWord (Fin n) (Fin 3), (∀ i, G.val i σ = 1) ∧
        L ≤ ∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ D),
          ternaryComplexCoefficientEnergy (modulate f G.val) k := by
  obtain ⟨C,δ,hδ,H⟩ := global_frequent_phase_of_parents σ N p ε τ q K R hp hp1 hε hτ hq hK hR
  have hchild := FairChildMaskLaw.childParameters p hp hp1
  obtain ⟨D,L,hL,HL⟩ := ternary_low_degree_of_global_frequent
    (FairChildMaskLaw.childBias p) (q*(τ/2)) δ (τ/2) C
    hchild.1 hchild.2.1.le (by positivity) hδ (by positivity)
  refine ⟨D,L,hL,?_⟩
  intro n f hf hloc hparents
  obtain ⟨G,hG,hm⟩ := H n (fun _ => ternaryNoiseWeight) f
    (fun _ _ => by norm_num [ternaryNoiseWeight]) (fun _ => by norm_num [ternaryNoiseWeight])
    hf hloc hparents
  exact ⟨G,hG,HL σ f G hf hm⟩

end GlobalFixedPhase
end Green17
end
