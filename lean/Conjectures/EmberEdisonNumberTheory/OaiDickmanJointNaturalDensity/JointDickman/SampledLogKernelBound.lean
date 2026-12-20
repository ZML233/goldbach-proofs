import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CandidatePairSum
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.EndpointSplitAverage
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphResidueNormalization

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/GeometricHistogramErrors.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

noncomputable def geometricHistogramWindow (m B : ℕ) (t L U : ℝ) (k : ℤ) :
    Finset (Fin (channelFineCount m B)) :=
  histogramWindowCells (channelFineCount m B) (((k : ℝ)*t+L)/B) (((k : ℝ)*t+U)/B)

theorem geometric_histogram_error_sum
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → ∀ᶠ B : ℕ in atTop,
      ∀ q : ℕ, [NeZero q] → q ≤ B →
      ∀ t L U : ℝ, 0 < t → L ≤ U → ∀ S : Finset ℤ,
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      ∀ M₁ M₂ L₁ L₂ : ℝ, 0 ≤ M₁ → 0 ≤ M₂ → 0 ≤ L₁ → 0 ≤ L₂ →
      let A := fun k => manuscriptAmplitudeEnergy m B q (geometricHistogramWindow m B t L U k)
      let R := fun k => manuscriptResidueEnergy m B q (geometricHistogramWindow m B t L U k) g
      let T := fun k => manuscriptResidueEnergy m B q (geometricHistogramWindow m B t L U k) h
      (∑ k ∈ S, (2*A k*channelMesh (channelFineCount m B)*(L₁*M₂+M₁*L₂)+
        M₁*M₂*(Real.sqrt (R k)*Real.sqrt (A k)+Real.sqrt (A k)*Real.sqrt (T k)))) ≤
      ((q : ℝ)/(q.totient : ℝ))*((U-L+2)/B)*C*((1+U-L)/t+1)*
        (2*channelMesh (channelFineCount m B)*(L₁*M₂+M₁*L₂)+
          2*M₁*M₂*(B : ℝ)^(-(1/80 : ℝ))) := by
  obtain ⟨C₁,hC₁,hamp⟩ := manuscript_geometric_box_energy hSD hSW hM hMP
  obtain ⟨C₂,hC₂,hres⟩ := manuscript_geometric_residue_energy hSD hSW hM hMP
  refine ⟨C₁+C₂,by positivity,?_⟩
  intro m hm
  filter_upwards [hamp m hm,hres m hm,eventually_ge_atTop 1] with B ha hr hB
  intro q _ hq t L U ht hLU S g h hg hh M₁ M₂ L₁ L₂ hM₁ hM₂ hL₁ hL₂
  dsimp only
  let A := fun k => manuscriptAmplitudeEnergy m B q (geometricHistogramWindow m B t L U k)
  let R := fun k => manuscriptResidueEnergy m B q (geometricHistogramWindow m B t L U k) g
  let T := fun k => manuscriptResidueEnergy m B q (geometricHistogramWindow m B t L U k) h
  let P := ((q : ℝ)/(q.totient : ℝ))*((U-L+2)/B)*((1+U-L)/t+1)
  let D := P*(C₁+C₂)
  let r := (B : ℝ)^(-(1/40 : ℝ))
  have hBpos : 0 < B := by omega
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hBpos
  have hP : 0 ≤ P := by
    dsimp [P]
    have : 0 ≤ U-L+2 := by linarith
    have : 0 ≤ 1+U-L := by linarith
    positivity
  have hD : 0 ≤ D := mul_nonneg hP (by positivity)
  have hA : ∀ k ∈ S, 0 ≤ A k := fun k _ => manuscriptAmplitudeEnergy_nonneg hm hBpos _
  have hR : ∀ k ∈ S, 0 ≤ R k := fun k _ => manuscriptResidueEnergy_nonneg hm hBpos _ g
  have hT : ∀ k ∈ S, 0 ≤ T k := fun k _ => manuscriptResidueEnergy_nonneg hm hBpos _ h
  have hAt : ∑ k ∈ S, A k ≤ D := by
    have ha' : (∑ k ∈ S, A k) ≤ P*C₁ := (ha q hq t L U ht hLU S).trans_eq (by dsimp [P,A,geometricHistogramWindow]; ring)
    exact ha'.trans (mul_le_mul_of_nonneg_left (by linarith) hP)
  have hRt : ∑ k ∈ S, R k ≤ D*r := by
    have he := hr q hq t L U ht hLU S g
    have he' : (∑ k ∈ S, R k) ≤ P*C₂*r*(∑ x, fullPrimeMass (auxiliaryPrimes B) x*g x^2) :=
      he.trans_eq (by dsimp [R,P,r,geometricHistogramWindow]; ring)
    calc
      _ ≤ P*C₂*r := (he'.trans (mul_le_mul_of_nonneg_left (fullPrimeMass_unit_energy B g hg) (by dsimp [r]; positivity))).trans_eq (mul_one _)
      _ ≤ D*r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hP) (by dsimp [r]; positivity)
  have hTt : ∑ k ∈ S, T k ≤ D*r := by
    have he := hr q hq t L U ht hLU S h
    have he' : (∑ k ∈ S, T k) ≤ P*C₂*r*(∑ x, fullPrimeMass (auxiliaryPrimes B) x*h x^2) :=
      he.trans_eq (by dsimp [T,P,r,geometricHistogramWindow]; ring)
    calc
      _ ≤ P*C₂*r := (he'.trans (mul_le_mul_of_nonneg_left (fullPrimeMass_unit_energy B h hh) (by dsimp [r]; positivity))).trans_eq (mul_one _)
      _ ≤ D*r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hP) (by dsimp [r]; positivity)
  have hsR : (∑ k ∈ S, Real.sqrt (R k)*Real.sqrt (A k)) ≤ D*Real.sqrt r := by
    simpa only [mul_comm] using sum_sqrt_product_of_totals S A R hA hR hD hAt hRt
  have hsT := sum_sqrt_product_of_totals S A T hA hT hD hAt hTt
  have hsqrt : Real.sqrt r = (B : ℝ)^(-(1/80 : ℝ)) := by
    dsimp [r]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hB0.le]
    norm_num
  calc
    _ = (2*channelMesh (channelFineCount m B)*(L₁*M₂+M₁*L₂))*(∑ k ∈ S, A k)+
        M₁*M₂*((∑ k ∈ S, Real.sqrt (R k)*Real.sqrt (A k))+
          (∑ k ∈ S, Real.sqrt (A k)*Real.sqrt (T k))) := by
      simp only [mul_sum,sum_add_distrib]
      apply congrArg₂ (· + ·)
      · apply sum_congr rfl
        intro k _
        ring
      · simp only [A,R,T,mul_sum,sum_add_distrib,mul_add]
    _ ≤ (2*channelMesh (channelFineCount m B)*(L₁*M₂+M₁*L₂))*D+
        M₁*M₂*(D*Real.sqrt r+D*Real.sqrt r) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hAt (by unfold channelMesh; positivity))
        (mul_le_mul_of_nonneg_left (add_le_add hsR hsT) (mul_nonneg hM₁ hM₂))
    _ = _ := by rw [hsqrt]; dsimp [D,P]; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SampledLogKernelBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory Filter
open scoped SchwartzMap Topology

theorem sampledProjectedValue_one_norm_le {m B : ℕ}
    (hm : 0 < m) (hB : 0 < B) (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (F : Fin (channelFineCount m B) → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ i ∈ J, ‖F i‖ ≤ M) :
    ‖sampledProjectedValue m B 1 J g F‖ ≤ Real.sqrt (manuscriptAmplitudeEnergy m B 1 J*M^2) := by
  have h := sampledProjectedFourier_norm_le (q := 1) hm hB J g hg F hM hF 0
  simpa only [sampledProjectedFourier_eq,ramanujanSum_zero,Nat.totient_one,
    Nat.cast_one,div_one,one_mul] using h

theorem sampledLogKernel_norm_le {m B : ℕ}
    (hm : 0 < m) (hB : 0 < B) (J : Finset (Fin (channelFineCount m B)))
    (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (hg : ∀ x, |g x| ≤ 1) (hh : ∀ x, |h x| ≤ 1)
    (a b : Fin (channelFineCount m B) → ℂ)
    (x y : Fin (channelFineCount m B) → ℝ) (w : 𝓢(ℝ,ℝ))
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (ha : ∀ i ∈ J, ‖a i‖ ≤ M₁) (hb : ∀ i ∈ J, ‖b i‖ ≤ M₂) :
    ‖sampledLogKernel m B J J g h a b x y w‖ ≤
      manuscriptAmplitudeEnergy m B 1 J*M₁*M₂*(∫ ξ : ℝ, ‖testFourierTransform w ξ‖) := by
  have hcut : 1 ≤ auxiliaryCutoff B := Nat.succ_le_of_lt (pow_pos hB _)
  have he := (sampledProjectedValue_fourier_inversion m B 1 J J g h a b x y w).trans
    (sampledLogKernel_residue_weights hm hB hcut J J g h a b x y w)
  rw [← he]
  let A := manuscriptAmplitudeEnergy m B 1 J
  have hA : 0 ≤ A := manuscriptAmplitudeEnergy_nonneg hm hB J
  have hsqrt : Real.sqrt (A*M₁^2)*Real.sqrt (A*M₂^2) = A*M₁*M₂ := by
    rw [Real.sqrt_mul hA,Real.sqrt_mul hA,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,
      abs_of_nonneg hM₁,abs_of_nonneg hM₂]
    calc
      _ = (Real.sqrt A)^2*(M₁*M₂) := by ring
      _ = _ := by rw [Real.sq_sqrt hA]; ring
  have hp (ξ : ℝ) :
      ‖sampledProjectedValue m B 1 J g (fun i => a i*additivePhase (ξ*x i))‖*
      ‖sampledProjectedValue m B 1 J h (fun i => b i*additivePhase (-ξ*y i))‖ ≤ A*M₁*M₂ := by
    rw [← hsqrt]
    apply mul_le_mul
    · apply sampledProjectedValue_one_norm_le hm hB J g hg _ hM₁
      intro i hi
      simpa only [norm_mul,norm_additivePhase,mul_one] using ha i hi
    · apply sampledProjectedValue_one_norm_le hm hB J h hh _ hM₂
      intro i hi
      simpa only [norm_mul,norm_additivePhase,mul_one] using hb i hi
    · exact norm_nonneg _
    · positivity
  calc
    _ ≤ ∫ ξ : ℝ, (A*M₁*M₂)*‖testFourierTransform w ξ‖ := by
      apply norm_integral_le_of_norm_le ((schwartz_testFourier_integrable w).norm.const_mul _)
      filter_upwards [] with ξ
      simp only [norm_mul]
      nlinarith [mul_le_mul_of_nonneg_left (hp ξ) (norm_nonneg (testFourierTransform w ξ))]
    _ = _ := integral_const_mul _ _

theorem geometric_sampled_log_kernel_bound
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {t L U : ℝ} (ht : 0 < t) (hLU : L ≤ U)
    (w₁ w₂ : ℝ → ℝ) (w : 𝓢(ℝ,ℝ))
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hw₁ : ∀ x, |w₁ x| ≤ M₁) (hw₂ : ∀ x, |w₂ x| ≤ M₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m → ∀ᶠ B : ℕ in atTop,
      ∀ S : Finset ℤ, ∀ β : ℝ, ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      (∑ k ∈ S, ‖sampledLogKernel m B
        (geometricHistogramWindow m B t L U k) (geometricHistogramWindow m B t L U k) g h
        (fun i => (w₁ (Real.exp ((B : ℝ)*channelLower (channelFineCount m B) i)/Real.exp ((k : ℝ)*t)) : ℂ))
        (fun i => (w₂ (Real.exp ((B : ℝ)*channelLower (channelFineCount m B) i)/Real.exp ((k : ℝ)*t)) : ℂ))
        (fun i => β*(Real.exp ((B : ℝ)*channelLower (channelFineCount m B) i)/Real.exp ((k : ℝ)*t)))
        (fun i => β*(Real.exp ((B : ℝ)*channelLower (channelFineCount m B) i)/Real.exp ((k : ℝ)*t))) w‖) ≤ C/B := by
  obtain ⟨C,hC,he⟩ := manuscript_geometric_box_energy hSD hSW hM hMP
  let V := M₁*M₂*(∫ ξ : ℝ, ‖testFourierTransform w ξ‖)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hwidth : 0 ≤ U-L+2 := by linarith
  have hwidth' : 0 ≤ 1+U-L := by linarith
  have hover : 0 ≤ (1+U-L)/t+1 := by positivity
  refine ⟨(U-L+2)*C*((1+U-L)/t+1)*V,by positivity,?_⟩
  intro m hm
  filter_upwards [he m hm,eventually_ge_atTop 1] with B heB hB
  intro S β g h hg hh
  have hBpos : 0 < B := by omega
  have henergy := heB 1 (by omega) t L U ht hLU S
  simp only [Nat.cast_one,Nat.totient_one,div_self (one_ne_zero : (1 : ℝ) ≠ 0),one_mul] at henergy
  calc
    _ ≤ ∑ k ∈ S, manuscriptAmplitudeEnergy m B 1 (geometricHistogramWindow m B t L U k)*V := by
      apply sum_le_sum
      intro k _
      exact (sampledLogKernel_norm_le hm hBpos _ g h hg hh _ _ _ _ w hM₁ hM₂
        (fun _ _ => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hw₁ _)
        (fun _ _ => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hw₂ _)).trans_eq (by dsimp [V]; ring)
    _ = (∑ k ∈ S, manuscriptAmplitudeEnergy m B 1 (geometricHistogramWindow m B t L U k))*V :=
      (sum_mul _ _ _).symm
    _ ≤ (((U-L+2)/B)*C*((1+U-L)/t+1))*V := mul_le_mul_of_nonneg_right henergy hV
    _ = _ := by ring

end JointDickman

end OAI

end
