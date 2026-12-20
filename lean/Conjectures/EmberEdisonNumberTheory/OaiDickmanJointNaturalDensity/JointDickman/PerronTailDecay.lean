import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SquarefreeLSeriesBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.MellinPrimeSamplingArithmetic
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RieszDenominatorBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeAgreementZeroDistance
import Conjectures.EmberEdisonNumberTheory.OaiDickmanMertensInputs.JointDickman.Arithmetic.MertensDischarge
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SubsequencePositiveGraph
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BlockOriginSum
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.PrimeNumberTheoremAnd.ResidueCalcOnRectangles_ec4f493893aa
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PerronLeftDecay
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RieszSecantBounds

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterDistanceEuler.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex


theorem characterDistance_ge_log_sub_L : ∃ C : ℝ,
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (X : ℝ), max 2 (Real.exp 1) ≤ X → ∀ t : ℝ,
      Real.log (Real.log X) -
        Real.log ‖χ.LFunction ((1+1/Real.log X:ℝ)+(t:ℂ)*I)‖ - C ≤
        PublishedInputs.primeDistanceSquared (characterArithmetic χ) X t := by
  obtain ⟨K,hK⟩ := dampedPrimeMass_log_bound
  obtain ⟨M,hM⟩ := primeCutoff_mass_lower
  let E : ℝ := 1+(Real.log 4+4)/Real.log 2
  refine ⟨2*M+2*E+K+primeEulerRemainderConstant,?_⟩
  intro q _ χ X hX t
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hXe : Real.exp 1 ≤ X := (le_max_right _ _).trans hX
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hs : 1 < 1+1/Real.log X := by linarith [one_div_pos.mpr hlog]
  have hdist := characterDistance_damped_lower χ X t hs
  have hmass := hM X hX2
  have hdamp := primeCutoff_log_scale_damping hX2
  have htotal := hK X hXe
  have hsC : 1 < (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I).re := by simpa using hs
  have hlinear := (abs_le.mp (primeCharacterLinearSum_re_error χ hsC)).2
  dsimp [E]
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterLogFrequency.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Complex

lemma character_log_frequency_norm {A : ℝ} (hA : 0 ≤ A)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, Real.exp 1 ≤ X → ∀ t : ℝ,
      |t| ≤ (Real.log X)^A →
      ‖χ.LFunction (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖ ≤
        K*(Real.log X)^(1/4:ℝ) := by
  let ε : ℝ := 1/(8*(A+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1/2 := by
    dsimp [ε]
    apply (div_le_iff₀ (by positivity : 0<8*(A+1))).mpr
    linarith
  have hAε : A*(2*ε) ≤ (1/4:ℝ) := by
    dsimp [ε]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    have he : A*(2*(1/(8*(A+1))))*4 = A/(A+1) := by
      field_simp
      ring
    rw [he]
    exact (div_le_one (by positivity : 0<A+1)).mpr (by linarith)
  obtain ⟨K,hK,hbound⟩ := LargePrimeGaps.LFunction_norm_small_power hε hε1
  refine ⟨K*(5*(q+2:ℝ))^(2*ε),by positivity,?_⟩
  intro X hX t ht
  have hlog1 : 1 ≤ Real.log X := by
    simpa using Real.log_le_log (Real.exp_pos 1) hX
  have hlog : 0 < Real.log X := by linarith
  have hp : 1 ≤ (Real.log X)^A := Real.one_le_rpow hlog1 hA
  have hσ : 0 < 1+1/Real.log X := by positivity
  have hσ2 : 1+1/Real.log X ≤ 2 := by
    have h := (div_le_one hlog).mpr hlog1
    linarith
  have hs : 1-ε ≤ (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I).re := by
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.I_im,Complex.ofReal_im,mul_zero,sub_zero,zero_mul,add_zero]
    linarith [one_div_pos.mpr hlog]
  have hnorm : ‖(((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖+2 ≤ 5*(Real.log X)^A := by
    have h := norm_add_le (((1+1/Real.log X:ℝ):ℂ)) ((t:ℂ)*I)
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hσ,Complex.norm_real,Real.norm_eq_abs] at h
    linarith
  calc
    _ ≤ K*((q+2)*(‖(((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖+2))^(2*ε) :=
      hbound q χ hχ _ hs
    _ ≤ K*((5*(q+2:ℝ))*(Real.log X)^A)^(2*ε) := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      nlinarith
    _ = (K*(5*(q+2:ℝ))^(2*ε))*(Real.log X)^(A*(2*ε)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul hlog.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hlog1 hAε) (by positivity)


theorem characterDistance_log_frequency {A : ℝ} (hA : 0 ≤ A)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ C : ℝ, ∀ X : ℝ, max 2 (Real.exp 1) ≤ X → ∀ t : ℝ,
      |t| ≤ (Real.log X)^A →
      (3/4:ℝ)*Real.log (Real.log X)-C ≤
        PublishedInputs.primeDistanceSquared (characterArithmetic χ) X t := by
  obtain ⟨B,hB⟩ := characterDistance_ge_log_sub_L
  obtain ⟨K,hK,hbound⟩ := character_log_frequency_norm hA χ hχ
  refine ⟨B+Real.log K,?_⟩
  intro X hX t ht
  have hXe : Real.exp 1 ≤ X := (le_max_right _ _).trans hX
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hs : 1 < (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I).re := by
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.I_im,Complex.ofReal_im,mul_zero,sub_zero,zero_mul,add_zero]
    linarith [one_div_pos.mpr hlog]
  have hn : 0 < ‖χ.LFunction (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖ :=
    norm_pos_iff.mpr (by
      rw [χ.LFunction_eq_LSeries hs]
      exact χ.LSeries_ne_zero_of_one_lt_re hs)
  have hl := Real.log_le_log hn (hbound X hXe t ht)
  rw [Real.log_mul hK.ne' (Real.rpow_pos_of_pos hlog _).ne',Real.log_rpow hlog] at hl
  have hd := hB q χ X hX t
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterUniformSublog.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Filter
open scoped Topology

theorem character_LFunction_uniform_sublog {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, |t| ≤ X →
      ‖χ.LFunction (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖ ≤ η*Real.log X := by
  let B : ℝ := 2+2/η
  have hB : 2 ≤ B := by dsimp [B]; linarith [div_pos (show (0:ℝ) < 2 by norm_num) hη]
  have hB0 : 0 < B := by linarith
  have hBcoef : 1/B ≤ η/2 := by
    apply (div_le_iff₀ hB0).mpr
    have he : (η/2)*B = η+1 := by dsimp [B]; field_simp
    rw [he]
    linarith
  obtain ⟨C,hC,hlarge⟩ := character_LFunction_logarithmic_bound hB χ hχ
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp hlarge
  obtain ⟨K,hK,hsmall⟩ := character_log_frequency_norm (show (0:ℝ) ≤ 1 by norm_num) χ hχ
  have hlog := Real.tendsto_log_atTop
  have hpower := (tendsto_rpow_atTop (show (0:ℝ) < 3/4 by norm_num)).comp hlog
  filter_upwards [eventually_ge_atTop (Real.exp 1),hlog.eventually_ge_atTop T₀,
    hlog.eventually_ge_atTop (2*C/η),hpower.eventually_ge_atTop (K/η)]
    with X hX hXT hXC hXK
  intro t ht
  have hlog1 : 1 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos 1) hX
  have hlog0 : 0 < Real.log X := by linarith
  have hσ1 : 1 ≤ 1+1/Real.log X := by linarith [one_div_pos.mpr hlog0]
  have hσ2 : 1+1/Real.log X ≤ 2 := by
    have hh := (div_le_one hlog0).mpr hlog1
    linarith
  by_cases htlog : |t| ≤ Real.log X
  · have hb := hsmall X hX t (by simpa using htlog)
    have hKbound : K ≤ η*(Real.log X)^(3/4:ℝ) := by
      simpa only [Function.comp_def, mul_comm] using (div_le_iff₀ hη).mp hXK
    have he : (Real.log X)^(3/4:ℝ)*(Real.log X)^(1/4:ℝ) = Real.log X := by
      rw [←Real.rpow_add hlog0]
      norm_num
    exact hb.trans (by
      calc
        _ ≤ (η*(Real.log X)^(3/4:ℝ))*(Real.log X)^(1/4:ℝ) :=
          mul_le_mul_of_nonneg_right hKbound (by positivity)
        _ = _ := by rw [mul_assoc,he])
  · have ht0 : 0 < |t| := hlog0.trans (lt_of_not_ge htlog)
    have hb := hT₀ |t| (hXT.trans (lt_of_not_ge htlog).le) t (1+1/Real.log X) rfl hσ1 hσ2
    have hCbound : C ≤ (η/2)*Real.log X := by
      have hh := (div_le_iff₀ hη).mp hXC
      nlinarith
    have hlt := Real.log_le_log ht0 ht
    calc
      _ ≤ (1/B)*Real.log |t|+C := hb
      _ ≤ (1/B)*Real.log X+C := add_le_add (mul_le_mul_of_nonneg_left hlt (by positivity : 0 ≤ 1/B)) le_rfl
      _ ≤ (η/2)*Real.log X+(η/2)*Real.log X :=
        (add_le_add) (mul_le_mul_of_nonneg_right hBcoef hlog0.le) hCbound
      _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterDistanceDivergence.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Complex Filter PublishedInputs
open scoped Topology


theorem characterDistanceDivergence : CharacterDistanceDivergence := by
  intro q _ χ hχ R
  obtain ⟨C,hC⟩ := characterDistance_ge_log_sub_L
  let η := Real.exp (-(R+C+1))
  have hη : 0 < η := Real.exp_pos _
  filter_upwards [character_LFunction_uniform_sublog χ hχ hη,
    eventually_ge_atTop (max 2 (Real.exp 1))] with X hbound hX
  intro t ht
  have hXe : Real.exp 1 ≤ X := (le_max_right _ _).trans hX
  have hlog1 : 1 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos 1) hXe
  have hlog : 0 < Real.log X := by linarith
  have hs : 1 < (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I).re := by
    simp only [add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,mul_zero,sub_zero,zero_mul,add_zero]
    linarith [one_div_pos.mpr hlog]
  have hn : 0 < ‖χ.LFunction (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖ := by
    apply norm_pos_iff.mpr
    rw [χ.LFunction_eq_LSeries hs]
    exact χ.LSeries_ne_zero_of_one_lt_re hs
  have hl := Real.log_le_log hn (hbound t ht)
  rw [Real.log_mul hη.ne' hlog.ne'] at hl
  dsimp only [η] at hl
  rw [Real.log_exp] at hl
  have hd := hC q χ X hX t
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterPolynomialDistance.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Filter Finset PublishedInputs
open scoped Topology

theorem character_LFunction_sublog_polynomial {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (A : ℝ) (hA : 1 ≤ A)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, |t| ≤ X^A →
      ‖χ.LFunction (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖ ≤ η*Real.log X := by
  let B : ℝ := 2+2*A/η
  have hA0 : 0 < A := by linarith
  have hB : 2 ≤ B := by
    dsimp [B]
    linarith [div_pos (mul_pos (by norm_num : (0:ℝ)<2) hA0) hη]
  have hB0 : 0 < B := by linarith
  have hcoef : 1/B ≤ η/(2*A) := by
    apply (div_le_iff₀ hB0).mpr
    have he : (η/(2*A))*B = η/A+1 := by dsimp [B]; field_simp
    rw [he]
    linarith [div_pos hη hA0]
  obtain ⟨C,_,hlarge⟩ := character_LFunction_logarithmic_bound hB χ hχ
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp hlarge
  filter_upwards [character_LFunction_uniform_sublog χ hχ hη,
    eventually_ge_atTop (max T₀ (Real.exp 1)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2*C/η))]
    with X hbase hX hXC
  intro t ht
  by_cases hsmall : |t| ≤ X
  · exact hbase t hsmall
  have hXe : Real.exp 1 ≤ X := (le_max_right _ _).trans hX
  have hXT : T₀ ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := (Real.exp_pos 1).trans_le hXe
  have hlog1 : 1 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos 1) hXe
  have hlog0 : 0 < Real.log X := by linarith
  have ht0 : 0 < |t| := by linarith
  have hσ1 : 1 ≤ 1+1/Real.log X := by linarith [one_div_pos.mpr hlog0]
  have hσ2 : 1+1/Real.log X ≤ 2 := by
    have := (div_le_one hlog0).mpr hlog1
    linarith
  have hb := hT₀ |t| (by linarith) t (1+1/Real.log X) rfl hσ1 hσ2
  have hCbound : C ≤ (η/2)*Real.log X := by
    have hh := (div_le_iff₀ hη).mp hXC
    nlinarith
  have hlt : Real.log |t| ≤ A*Real.log X := by
    have hh := Real.log_le_log ht0 ht
    rwa [Real.log_rpow hX0] at hh
  calc
    _ ≤ (1/B)*Real.log |t|+C := hb
    _ ≤ (1/B)*(A*Real.log X)+C :=
      (add_le_add) (mul_le_mul_of_nonneg_left hlt (by positivity)) le_rfl
    _ ≤ (η/(2*A))*(A*Real.log X)+(η/2)*Real.log X :=
      (add_le_add) (mul_le_mul_of_nonneg_right hcoef (by positivity)) hCbound
    _ = _ := by field_simp; ring

theorem character_distance_polynomial {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (A : ℝ) (hA : 1 ≤ A) (R : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, |t| ≤ X^A →
      R ≤ primeDistanceSquared (characterArithmetic χ) X t := by
  obtain ⟨C,hC⟩ := characterDistance_ge_log_sub_L
  filter_upwards [character_LFunction_sublog_polynomial χ hχ A hA
    (Real.exp_pos (-(R+C+1))),eventually_ge_atTop (max 2 (Real.exp 1))]
    with X hbound hX
  intro t ht
  have hXe : Real.exp 1 ≤ X := (le_max_right _ _).trans hX
  have hlog1 : 1 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos 1) hXe
  have hlog : 0 < Real.log X := by linarith
  have hs : 1 < (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I).re := by
    simp only [add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,mul_zero,sub_zero,zero_mul,add_zero]
    linarith [one_div_pos.mpr hlog]
  have hn : 0 < ‖χ.LFunction (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖ := by
    apply norm_pos_iff.mpr
    rw [χ.LFunction_eq_LSeries hs]
    exact χ.LSeries_ne_zero_of_one_lt_re hs
  have hl := Real.log_le_log hn (hbound t ht)
  rw [Real.log_mul (Real.exp_pos _).ne' hlog.ne',Real.log_exp] at hl
  have hd := hC q χ X hX t
  linarith

theorem character_agreement_distance_polynomial {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (P : Finset ℕ) (A : ℝ) (hA : 1 ≤ A) (R : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ f : ArithmeticFunction ℂ,
      (∀ n, ‖f n‖ ≤ 1) →
      (∀ p : ℕ, p.Prime → p ∉ P → (p:ℝ) ≤ X^c → f p = χ p) →
      ∀ t : ℝ, |t| ≤ X^A → R ≤ primeDistanceSquared f X t := by
  let M : ℝ := -Real.log c+1+∑ p ∈ P, 1/(p:ℝ)
  have htail := (largePrimeSet_reciprocal_tendsto primeReciprocalMertensInput hc hc1).eventually
    (eventually_le_nhds (lt_add_one (-Real.log c)))
  filter_upwards [character_distance_polynomial χ hχ A hA (R+2*M),htail]
    with X hX htailX
  intro f hf heq t ht
  have hg := characterArithmetic_norm_le_one χ
  have hh := primeDistanceSquared_lower_of_agree f (characterArithmetic χ) hf hg P X (X^c) t (by
    intro p hp hpP hpX
    rw [heq p hp hpP hpX,characterArithmetic_prime χ hp])
  have hd := hX t ht
  dsimp only [M] at hd
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterCofactorWindow.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations PublishedInputs
open scoped Topology

theorem character_count_window {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (E : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ (N : ℕ) (a : ℝ), 1 ≤ a → K ≤ ⌊(N:ℝ)/a⌋₊ →
      ∀ f : ArithmeticFunction ℂ, f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      (∀ p : ℕ, p.Prime → p ∉ E → (p:ℝ) ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ)^c → f p = χ p) →
      ∀ Q P : Finset ℕ, (∀ p ∈ Q, p.Prime) → (∀ p ∈ P, p.Prime) →
      ∀ t : ℝ, |t| ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ)^2 →
        ‖mrtCofactorPolynomial P (mrtMissingCoefficient f Q) N a t‖ ≤ ε := by
  obtain ⟨C,D,X₀,hC,_,hbound⟩ := halasz_local_count_window
  have hMsmall : ∀ᶠ M : ℝ in atTop, C*distanceError M < ε/2 := (tendsto_distanceError.const_mul C).eventually
    (eventually_lt_nhds (by simpa using (show 0 < ε/2 by positivity)))
  obtain ⟨M,hM,hMsmall⟩ := ((eventually_ge_atTop (0:ℝ)).and hMsmall).exists
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have herr : Tendsto (fun n : ℕ => C*(Real.log (Real.log (n:ℝ))/Real.log n))
      atTop (𝓝 0) := by
    have hh := (log_power_div_power_tendsto_zero 1 (by norm_num : (0:ℝ)<1)).comp hlog
    simpa only [Function.comp_def,Real.rpow_one,mul_zero] using hh.const_mul C
  have hheight : ∀ᶠ n : ℕ in atTop, (Real.log n)^8 ≤ (n:ℝ) := by
    have hh := ((log_power_div_power_tendsto_zero 8 (by norm_num : (0:ℝ)<1)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1))
    filter_upwards [hh,eventually_ge_atTop 1] with n hn hn1
    simp only [Function.comp_def,Real.rpow_one,Real.rpow_ofNat] at hn
    exact (div_le_one (by exact_mod_cast (show 0<n by omega))).mp hn
  have hevent := (tendsto_natCast_atTop_atTop.eventually
    (character_agreement_distance_polynomial χ hχ hc hc1 E 3 (by norm_num) (2*M+D))).and
    ((herr.eventually (eventually_lt_nhds (show 0<ε/2 by positivity))).and
    ((hlog.eventually (eventually_ge_atTop 1)).and hheight))
  obtain ⟨K₀,hK₀⟩ := eventually_atTop.mp hevent
  let K := max K₀ (max ⌈X₀⌉₊ 3)
  refine ⟨K,by dsimp [K]; omega,?_⟩
  intro N a ha hm f hf hfb heq Q P hQ hP t hthi
  let m := ⌊(N:ℝ)/a⌋₊
  let n := ⌊(2*N:ℝ)/a⌋₊
  have hm3 : 3 ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have ha0 : 0 < a := by linarith
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hx : 2 ≤ (N:ℝ)/a := hm2.trans (Nat.floor_le (by positivity))
  obtain ⟨_,hmn,_⟩ := mrt_cofactor_window_ratio N ha0 hx
  change m ≤ n at hmn
  have hnK : K₀ ≤ n := (le_max_left _ _).trans (hm.trans hmn)
  obtain ⟨hdis,herrn,hlogn,hheightn⟩ := hK₀ n hnK
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hm3.trans hmn
  have hmX : X₀ ≤ (m:ℝ) := (Nat.le_ceil X₀).trans (by
    exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hm))
  have hdist : ∀ v : ℝ, |v-t| ≤ (Real.log (n:ℝ))^8 →
      2*M+D ≤ squaredDistance f (mrtArchimedeanTwist v) n := by
    intro v hv
    have hvhi : |v| ≤ (n:ℝ)^(3:ℝ) := by
      have htri' : |v| ≤ |v-t|+|t| := by
        calc
          _ = |(v-t)+t| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
      rw [Real.rpow_ofNat]
      change |t| ≤ (n:ℝ)^2 at hthi
      nlinarith
    rw [halasz_distance_eq]
    exact hdis f hfb heq v hvhi
  have hb := hbound N a ha hmX f hf.1
    (fun x y _ _ hxy => hf.2 hxy) (fun n _ => hfb n) Q P hQ hP t M hM hdist
  apply hb.trans
  dsimp only [distanceError] at hMsmall
  change C*(Real.log (Real.log (n:ℝ))/Real.log n) < ε/2 at herrn
  change _ ≤ C*((M+1)*Real.exp (-M)+Real.log (Real.log (n:ℝ))/Real.log n) at hb
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/LaplaceBinShort.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem measurable_unitProgressionBinAverage {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (ζ : ι → ℂ) (μ : ℂ) (w : ArithmeticFunction ℝ)
    {q : ℕ} (r : (ZMod q)ˣ) (H : ℝ) :
    Measurable (unitProgressionBinAverage E ζ μ w r H) := by
  let f : ArithmeticFunction ℂ := ⟨fun n => if (n : ZMod q) = r then
    (binLabel E ζ n-μ)*(w n : ℂ) else 0,by split_ifs <;> simp⟩
  exact measurable_complexShortAverage f H

theorem unit_laplace_combination {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (ζ : ι → ℂ) (μ : ℂ) (Q : Finset ℕ)
    (B : ℝ) (V : Finset ℕ) (a : ℕ → ℝ) {q : ℕ} (r : (ZMod q)ˣ) (H z : ℝ) :
    unitProgressionBinAverage E ζ μ
      (primeSiteWeight Q (fun x => ∑ v ∈ V, a v*primeLaplaceFeature Q B v x)) r H z =
    ∑ v ∈ V, (a v : ℂ)*unitProgressionBinAverage E ζ μ
      (finitePrimeWeight Q (fun p => (1+(p : ℝ)^(-(v : ℝ)/B))/2)) r H z := by
  unfold unitProgressionBinAverage
  simp only [primeSiteWeight_laplace,Complex.ofReal_sum,Complex.ofReal_mul,← mul_div_assoc]
  rw [← sum_div]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  by_cases hk : (k : ZMod q) = r
  · simp only [hk,ite_true]
    apply sum_congr rfl
    intro v _
    ring
  · simp [hk]

theorem finite_complex_sum_energy {ι : Type*} (V : Finset ι) (a : ι → ℂ)
    (g : ι → ℝ → ℂ) {X : ℝ} (hX : 0 < X)
    (hg : ∀ v ∈ V, IntervalIntegrable (fun z => ‖g v z‖^2) volume X (2*X))
    (hgm : ∀ v ∈ V, AEStronglyMeasurable (g v) (volume.restrict (Set.uIoc X (2*X)))) :
    (1/X)*(∫ z in X..2*X, ‖∑ v ∈ V, a v*g v z‖^2) ≤
      (∑ v ∈ V, ‖a v‖^2)*∑ v ∈ V, (1/X)*(∫ z in X..2*X, ‖g v z‖^2) := by
  have hK : 0 ≤ ∑ v ∈ V, ‖a v‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hb z : ‖∑ v ∈ V, a v*g v z‖^2 ≤
      (∑ v ∈ V, ‖a v‖^2)*(∑ v ∈ V, ‖g v z‖^2) := by
    have hn : ‖∑ v ∈ V, a v*g v z‖ ≤ ∑ v ∈ V, ‖a v‖*‖g v z‖ := by
      simpa only [norm_mul] using norm_sum_le V (fun v => a v*g v z)
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
      (sum_mul_sq_le_sq_mul_sq V (fun v => ‖a v‖) (fun v => ‖g v z‖))
  have hi : IntervalIntegrable (fun z => (∑ v ∈ V, ‖a v‖^2)*∑ v ∈ V, ‖g v z‖^2)
      volume X (2*X) := by
    simpa only [Finset.sum_apply] using (IntervalIntegrable.sum V hg).const_mul (∑ v ∈ V, ‖a v‖^2)
  have hs : IntervalIntegrable (fun z => ‖∑ v ∈ V, a v*g v z‖^2) volume X (2*X) := by
    apply hi.mono_fun'
    · convert ((Finset.aestronglyMeasurable_sum V (fun v hv => (hgm v hv).const_mul (a v))).norm.pow 2) using 1
      ext z
      simp only [Pi.pow_apply,Finset.sum_apply]
    · exact Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs,abs_pow,abs_norm] using hb z)
  have he := intervalIntegral.integral_mono (by linarith : X ≤ 2*X) hs hi hb
  have hh := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1/X)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum hg] at hh
  simpa only [mul_sum,mul_assoc,mul_left_comm (1/X)] using hh

theorem unit_laplace_short_with_center
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (μ : ℂ)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0))
    (Q : ℕ → Finset ℕ) (hQ : ∀ B p, p ∈ Q B → p.Prime)
    (V : Finset ℕ) (a : ℕ → ℝ)
    {q : ℕ} [NeZero q] (A scale H : ℕ → ℝ) (hA : ∀ B, 0 < A B)
    (hscale : Tendsto scale atTop atTop) (hH : Tendsto H atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop, ∀ r : (ZMod q)ˣ,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖unitProgressionBinAverage (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (primeSiteWeight (Q B) (fun x => ∑ v ∈ V, a v*primeLaplaceFeature (Q B) B v x))
          r (H B) z‖^2) < ε := by
  intro ε hε
  let K := ∑ v ∈ V, |a v|^2
  have hK : 0 ≤ K := sum_nonneg (fun _ _ => sq_nonneg _)
  let δ := ε/(K*(V.card : ℝ)+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hsmall v (_ : v ∈ V) := unit_progressions_short_with_center hMR hMRT hKMT hM hJ ζ μ hmean
    Q hQ (fun B p => (1+(p : ℝ)^(-(v : ℝ)/(B : ℝ)))/2)
    (fun B p hp => primeLaplaceWeight_bounds (hQ B) (Nat.cast_nonneg B) (Nat.cast_nonneg v) p hp)
    (q := q) A scale H hA hscale hH δ hδ
  filter_upwards [(eventually_all_finset V).mpr hsmall,hH.eventually_gt_atTop 0] with B hB hHB
  have hX := hscale.const_mul_atTop (hA B)
  filter_upwards [(eventually_all_finset V).mpr hB,hX.eventually_gt_atTop 0] with n hn hXn
  intro r
  let E := fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)
  let w := fun v => finitePrimeWeight (Q B) (fun p => (1+(p : ℝ)^(-(v : ℝ)/(B : ℝ)))/2)
  have he := finite_complex_sum_energy V (fun v => (a v : ℂ))
    (fun v z => unitProgressionBinAverage E ζ μ (w v) r (H B) z) hXn
    (fun v _ => unitProgressionBinAverage_sq_integrable E ζ μ (w v) r hHB _ _)
    (fun v _ => (measurable_unitProgressionBinAverage E ζ μ (w v) r (H B)).aestronglyMeasurable)
  simp only [Complex.norm_real,Real.norm_eq_abs] at he
  have hs := sum_le_sum (s := V) (fun v hv => (hn v hv r).le)
  have hb := he.trans (mul_le_mul_of_nonneg_left hs hK)
  simp only [sum_const,nsmul_eq_mul] at hb
  have hδid : (K*(V.card : ℝ)+1)*δ = ε := by dsimp [δ]; field_simp
  have hfinal : K*((V.card : ℝ)*δ) < ε := by nlinarith
  simp_rw [unit_laplace_combination]
  exact hb.trans_lt hfinal

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreePerronBounds.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex

noncomputable def squarefreeNormalizedPerron (z L : ℝ) (w : ℂ) : ℂ :=
  LSeries (fun n => (squarefreeWeight z n:ℂ)) (1+w) * exp ((L:ℂ)*w) / ((1+w)*(2+w))

theorem squarefreeNormalizedPerron_norm (z L : ℝ) (w : ℂ) :
    ‖squarefreeNormalizedPerron z L w‖ =
      ‖LSeries (fun n => (squarefreeWeight z n:ℂ)) (1+w)‖ * Real.exp (L*w.re) /
        (‖1+w‖*‖2+w‖) := by
  simp only [squarefreeNormalizedPerron,norm_div,norm_mul,Complex.norm_exp,
    mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]

theorem squarefreeNormalizedPerron_high_bound {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (w : ℂ), 0 < w.re → w.re ≤ 1 → 3 < |w.im| →
      ‖squarefreeNormalizedPerron z L w‖ ≤
        C*Real.exp (L*w.re)*|w.im|^(-3/2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := squarefreeLSeries_high_bound hz hz1
  refine ⟨C,hC,?_⟩
  intro L w hw hw1 ht
  have ht0 : 0 < |w.im| := by linarith
  have hs := hb (1+w) (by simpa using hw) (by simp only [add_re,one_re]; linarith) (by simpa using ht)
  simp only [add_im,one_im,zero_add] at hs
  have hd : |w.im|^2 ≤ ‖1+w‖*‖2+w‖ := by
    simpa only [add_im,one_im,zero_add,sq_abs,
      show (1:ℂ)+w+1 = 2+w by ring] using rieszDenominator_im_lower_bound (1+w)
  have hp : |w.im|^(1/2:ℝ)/|w.im|^2 = |w.im|^(-3/2:ℝ) := by
    rw [←Real.rpow_ofNat,←Real.rpow_sub ht0]
    norm_num
  rw [squarefreeNormalizedPerron_norm]
  calc
    _ ≤ (C*|w.im|^(1/2:ℝ)*Real.exp (L*w.re))/|w.im|^2 := by
      apply div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le) (pow_pos ht0 2) hd
    _ = C*Real.exp (L*w.re)*(|w.im|^(1/2:ℝ)/|w.im|^2) := by ring
    _ = _ := by rw [hp]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreePerronIntegrable.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex MeasureTheory

theorem squarefreeLSeries_measurable (z : ℝ) :
    Measurable (LSeries (fun n => (squarefreeWeight z n:ℂ))) := by
  apply Measurable.tsum
  intro n
  apply Continuous.measurable
  exact continuous_iff_continuousAt.mpr (fun s => (LSeries.hasDerivAt_term _ n s).continuousAt)

theorem squarefreeLSeries_vertical_bound {z σ : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hσ : 1 < σ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ,
      ‖LSeries (fun n => (squarefreeWeight z n:ℂ)) ((σ:ℂ)+(t:ℂ)*I)‖ ≤ M := by
  have hs (t : ℝ) : LSeriesSummable (fun n => (squarefreeWeight z n:ℂ)) ((σ:ℂ)+(t:ℂ)*I) :=
    LSeriesSummable_of_bounded_of_one_lt_re
      (fun n _ => by simpa only [Complex.norm_real,Real.norm_eq_abs] using squarefreeWeight_abs_le_one hz hz1 n)
      (by simpa using hσ)
  let M := ∑' n, ‖LSeries.term (fun n => (squarefreeWeight z n:ℂ)) ((σ:ℂ)+(0:ℂ)*I) n‖
  refine ⟨M,tsum_nonneg (fun _ => norm_nonneg _),fun t => ?_⟩
  calc
    _ ≤ ∑' n, ‖LSeries.term (fun n => (squarefreeWeight z n:ℂ)) ((σ:ℂ)+(t:ℂ)*I) n‖ :=
      norm_tsum_le_tsum_norm (hs t).norm
    _ = M := by
      apply tsum_congr
      intro n
      simp only [LSeries.norm_term_eq,add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,
        mul_zero,zero_mul,sub_zero,add_zero]

theorem squarefreeNormalizedPerron_integrable {z L c : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hc : 0 < c) :
    Integrable (fun t : ℝ => squarefreeNormalizedPerron z L ((c:ℂ)+(t:ℂ)*I)) := by
  obtain ⟨M,hM,hMb⟩ := squarefreeLSeries_vertical_bound hz hz1 (show 1 < 1+c by linarith)
  have hm : Measurable (fun t : ℝ => squarefreeNormalizedPerron z L ((c:ℂ)+(t:ℂ)*I)) := by
    unfold squarefreeNormalizedPerron
    exact ((squarefreeLSeries_measurable z).comp (by fun_prop)).mul (by fun_prop) |>.div (by fun_prop)
  have hi : Integrable (fun t : ℝ => (5*M*Real.exp (L*c))/(1+t^2)) := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul (5*M*Real.exp (L*c))
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with t
  rw [squarefreeNormalizedPerron_norm]
  have hseries : ‖LSeries (fun n => (squarefreeWeight z n:ℂ)) (1+((c:ℂ)+(t:ℂ)*I))‖ ≤ M := by
    convert hMb t using 1
    congr 2
    push_cast
    ring
  have hden := rieszDenominator_inv_bound (s := 1+((c:ℂ)+(t:ℂ)*I)) (by simp; linarith)
  have hden' : 1/(‖1+((c:ℂ)+(t:ℂ)*I)‖*‖2+((c:ℂ)+(t:ℂ)*I)‖) ≤ 5/(1+t^2) := by
    simpa only [show (1:ℂ)+((c:ℂ)+(t:ℂ)*I)+1 = 2+((c:ℂ)+(t:ℂ)*I) by ring,
      (add_im),one_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,zero_add,add_zero] using hden
  simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero]
  calc
    _ ≤ (M*Real.exp (L*c))*(5/(1+t^2)) := by
      rw [div_eq_mul_inv]
      apply mul_le_mul (mul_le_mul_of_nonneg_right hseries (Real.exp_pos _).le)
        _ (by positivity) (by positivity)
      simpa only [one_div] using hden'
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreePerronTails.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex MeasureTheory Set

theorem squarefreeNormalizedPerron_tail_bound {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L c T ε : ℝ), 0 < c → c ≤ 1 → 3 < T → |ε| = 1 →
      ‖∫ t : ℝ in Ioi T, squarefreeNormalizedPerron z L ((c:ℂ)+((ε*t:ℝ):ℂ)*I)‖ ≤
        2*C*Real.exp (L*c)*T^(-1/2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := squarefreeNormalizedPerron_high_bound hz hz1
  refine ⟨C,hC,?_⟩
  intro L c T ε hc hc1 hT hε
  have hT0 : 0 < T := by linarith
  have hi : IntegrableOn (fun t : ℝ => C*Real.exp (L*c)*t^(-3/2:ℝ)) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ) < -1) hT0).const_mul _
  calc
    _ ≤ ∫ t : ℝ in Ioi T, C*Real.exp (L*c)*t^(-3/2:ℝ) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := hT0.trans ht
      have hp := hb L ((c:ℂ)+((ε*t:ℝ):ℂ)*I)
        (by simpa using hc) (by simpa using hc1)
        (by simpa only [add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,
          zero_add,add_zero,abs_mul,hε,one_mul,abs_of_pos ht0] using hT.trans ht)
      simpa only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
        sub_zero,add_zero,add_im,mul_im,mul_one,zero_add,add_zero,abs_mul,hε,one_mul,abs_of_pos ht0] using hp
    _ = _ := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ) < -1) hT0]
      norm_num
      ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreePerronTruncation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex MeasureTheory Set

theorem perron_normalization_norm :
    ‖(1/(2*(Real.pi:ℂ)*I):ℂ)‖ = 1/(2*Real.pi) := by
  simp [Real.norm_eq_abs,abs_of_pos Real.pi_pos]

theorem squarefreeNormalizedPerron_truncation_bound {z : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ L c T : ℝ, 0 < c → c ≤ 1 → 3 < T →
      ‖VerticalIntegral' (squarefreeNormalizedPerron z L) c -
        (1/(2*(Real.pi:ℂ)*I))*VIntegral (squarefreeNormalizedPerron z L) c (-T) T‖ ≤
        C*Real.exp (L*c)*T^(-1/2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := squarefreeNormalizedPerron_tail_bound hz hz1
  refine ⟨4*C/(2*Real.pi),by positivity,?_⟩
  intro L c T hc hc1 hT
  let P := squarefreeNormalizedPerron z L
  have hlo : ‖∫ t : ℝ in Iic (-T), P ((c:ℂ)+(t:ℂ)*I)‖ ≤
      2*C*Real.exp (L*c)*T^(-1/2:ℝ) := by
    rw [←integral_comp_neg_Ioi T (fun t : ℝ => P ((c:ℂ)+(t:ℂ)*I))]
    simpa only [neg_one_mul] using hb L c T (-1) hc hc1 hT (by norm_num)
  have hhi : ‖∫ t : ℝ in Ici T, P ((c:ℂ)+(t:ℂ)*I)‖ ≤
      2*C*Real.exp (L*c)*T^(-1/2:ℝ) := by
    rw [integral_Ici_eq_integral_Ioi]
    simpa only [one_mul] using hb L c T 1 hc hc1 hT (by norm_num)
  have heq : VerticalIntegral' P c -
      (1/(2*(Real.pi:ℂ)*I))*VIntegral P c (-T) T =
      (1/(2*(Real.pi:ℂ)*I))*I*
        ((∫ t : ℝ in Iic (-T), P ((c:ℂ)+(t:ℂ)*I)) +
         (∫ t : ℝ in Ici T, P ((c:ℂ)+(t:ℂ)*I))) := by
    rw [VerticalIntegral',verticalIntegral_split_three (-T) T
      (squarefreeNormalizedPerron_integrable hz hz1 hc)]
    simp only [smul_eq_mul]
    ring
  rw [heq,norm_mul,norm_mul,perron_normalization_norm,norm_I,mul_one]
  calc
    _ ≤ (1/(2*Real.pi))*(
      ‖∫ t : ℝ in Iic (-T), P ((c:ℂ)+(t:ℂ)*I)‖ +
      ‖∫ t : ℝ in Ici T, P ((c:ℂ)+(t:ℂ)*I)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ (1/(2*Real.pi))*(2*C*Real.exp (L*c)*T^(-1/2:ℝ) +
        2*C*Real.exp (L*c)*T^(-1/2:ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hlo hhi) (by positivity)
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/PerronScaleGeometry.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Set Complex

theorem zeta_rectangle_log_below : ∃ A₀ : ℝ, 0 < A₀ ∧ A₀ ≤ 1/4 ∧
    ∀ A : ℝ, 0 < A → A ≤ A₀ → ∀ T : ℝ, 0 < T →
      ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (zetaOpenRectangle (zetaContourWidth A T) T) ∧
        f 1 = 0 ∧ ∀ s ∈ zetaOpenRectangle (zetaContourWidth A T) T,
          exp (f s) = zetaPoleFactor s := by
  obtain ⟨A₀,hA₀,hA₀4,hlog⟩ := zeta_rectangle_log
  refine ⟨A₀,hA₀,hA₀4,?_⟩
  intro A _ hAA T hT
  obtain ⟨f,hf,hf1,he⟩ := hlog T hT
  have hw : zetaContourWidth A T ≤ zetaContourWidth A₀ T := by
    unfold zetaContourWidth
    exact div_le_div_of_nonneg_right hAA (pow_nonneg (by
      have := Real.log_pos (show 1 < T+3 by linarith)
      linarith) _)
  have hsub : zetaOpenRectangle (zetaContourWidth A T) T ⊆
      zetaOpenRectangle (zetaContourWidth A₀ T) T := by
    intro s hs
    exact ⟨⟨by linarith [hs.1.1],hs.1.2⟩,hs.2⟩
  exact ⟨f,hf.mono hsub,hf1,fun s hs => he s (hsub hs)⟩

theorem perronScale_height_gt_three {q : ℝ} (hq : 8 ≤ q) :
    3 < Real.exp q/2 := by
  linarith [Real.add_one_le_exp q]

theorem perronScaleWidth_le_log_height {A q : ℝ} (hA : 0 < A) (hq : 8 ≤ q) :
    perronScaleWidth A q ≤ A/Real.log (Real.exp q/2) := by
  have hq0 : 0 < q := by linarith
  have hT := perronScale_height_gt_three hq
  have hlog : 0 < Real.log (Real.exp q/2) := Real.log_pos (by linarith)
  have hlogq : Real.log (Real.exp q/2) ≤ q := by
    calc
      _ ≤ Real.log (Real.exp q) := Real.log_le_log (by positivity) (by linarith [Real.exp_pos q])
      _ = q := Real.log_exp q
  apply (le_div_iff₀ hlog).mpr
  calc
    perronScaleWidth A q*Real.log (Real.exp q/2) ≤ perronScaleWidth A q*q :=
      mul_le_mul_of_nonneg_left hlogq (perronScaleWidth_pos hA).le
    _ ≤ (A/(4*q))*q :=
      mul_le_mul_of_nonneg_right (perronScaleWidth_upper hA.le (by linarith)) hq0.le
    _ = A/4 := by field_simp
    _ ≤ A := by linarith

theorem perronScaleWidth_four_le {A q : ℝ} (hA : 0 < A) (hq : 2 ≤ q) :
    4*perronScaleWidth A q ≤ A := by
  have hq0 : 0 < q := by linarith
  calc
    _ ≤ 4*(A/(4*q)) := mul_le_mul_of_nonneg_left (perronScaleWidth_upper hA.le hq) (by norm_num)
    _ = A/q := by ring
    _ ≤ A := div_le_self hA.le (by linarith)

theorem perron_inner_contour_mem {η c T : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/4)
    (hc : c ≤ η) (hT : 0 < T) {w : ℂ}
    (hr : -η ≤ w.re ∧ w.re ≤ c) (hi : |w.im| ≤ T) :
    1+w ∈ zetaOpenRectangle (4*η) (2*T) := by
  have him := abs_le.mp hi
  change (1-4*η < (1+w).re ∧ (1+w).re < 2) ∧
    (-(2*T) < (1+w).im ∧ (1+w).im < 2*T)
  simp only [add_re,one_re,add_im,one_im,zero_add]
  constructor <;> constructor <;> linarith [hr.1,hr.2,him.1,him.2]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeRieszHorizontalBound.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Set

theorem squarefreeRieszKernel_high_bound {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ A C : ℝ, A ∈ Ioc 0 (1/2) ∧ 0 < C ∧
      ∀ (L : ℝ) (f : ℂ → ℂ) (w : ℂ), 3 < |w.im| →
        3/4 ≤ (1+w).re → (1+w).re ≤ 2 →
        1-A/Real.log |w.im| ≤ (1+w).re →
        exp (f (1+w)) = zetaPoleFactor (1+w) →
        ‖fractionalContourIntegrand z (squarefreeRieszKernel z L f) w‖ ≤
          C*Real.exp (L*w.re)*|w.im|^(-3/2:ℝ) := by
  obtain ⟨A,C,hA,hC,hζ⟩ := zeta_fractional_power_high_bound
  obtain ⟨G,hG,hGb⟩ := squarefreeAnalyticFactor_uniform_bound hz hz1 (by norm_num : (1/2:ℝ) < 3/4)
  refine ⟨A,G*C,hA,mul_pos hG hC,?_⟩
  intro L f w ht hs hs2 hsA hf
  have ht0 : 0 < |w.im| := by linarith
  have hw : w ≠ 0 := by
    intro hw
    simp only [hw,zero_im,abs_zero] at ht
    linarith
  have heq : (((1+w).re:ℝ):ℂ)+(w.im:ℂ)*I = 1+w := by
    apply Complex.ext <;> simp
  have hb := hζ z (1+w).re w.im hz hz1 ht ⟨hsA,hs2⟩
  rw [heq] at hb
  have hd : |w.im|^2 ≤ ‖1+w‖*‖2+w‖ := by
    simpa only [add_im,one_im,zero_add,sq_abs,
      show (1:ℂ)+w+1 = 2+w by ring] using rieszDenominator_im_lower_bound (1+w)
  have hp : |w.im|^(1/2:ℝ)/|w.im|^2 = |w.im|^(-3/2:ℝ) := by
    rw [←Real.rpow_ofNat,←Real.rpow_sub ht0]
    norm_num
  rw [squarefreeRieszKernel_norm hw hf]
  calc
    _ ≤ (G*(C*|w.im|^(1/2:ℝ))*Real.exp (L*w.re))/|w.im|^2 := by
      apply div_le_div₀ (by positivity) _ (pow_pos ht0 2) hd
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hGb (1+w) hs) hb (Real.rpow_nonneg (norm_nonneg _) _) hG.le)
        (Real.exp_pos _).le
    _ = (G*C)*Real.exp (L*w.re)*(|w.im|^(1/2:ℝ)/|w.im|^2) := by ring
    _ = _ := by rw [hp]

theorem squarefreeRiesz_horizontal_bound {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ A C : ℝ, A ∈ Ioc 0 (1/2) ∧ 0 < C ∧
      ∀ (δ c T L ε : ℝ) (f : ℂ → ℂ), 0 ≤ δ → δ ≤ 1/4 → 0 ≤ c → c ≤ 1 →
        3 < T → 0 ≤ L → δ ≤ A/Real.log T → |ε| = 1 →
        (∀ u ∈ Icc (-δ) c, exp (f (1+((u:ℂ)+((ε*T:ℝ):ℂ)*I))) =
          zetaPoleFactor (1+((u:ℂ)+((ε*T:ℝ):ℂ)*I))) →
        ‖HIntegral (fractionalContourIntegrand z (squarefreeRieszKernel z L f))
          (-δ) c (ε*T)‖ ≤ C*Real.exp (L*c)*T^(-3/2:ℝ)*(δ+c) := by
  obtain ⟨A,C,hA,hC,hb⟩ := squarefreeRieszKernel_high_bound hz hz1
  refine ⟨A,C,hA,hC,?_⟩
  intro δ c T L ε f hδ hδ4 hc hc1 hT hL hδA hε hf
  have hT0 : 0 < T := by linarith
  have hac : -δ ≤ c := by linarith
  unfold HIntegral
  have hbound : ‖∫ u in -δ..c,
      fractionalContourIntegrand z (squarefreeRieszKernel z L f)
        ((u:ℂ)+((ε*T:ℝ):ℂ)*I)‖ ≤
      (C*Real.exp (L*c)*T^(-3/2:ℝ))*|c-(-δ)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    have hu' : -δ ≤ u ∧ u ≤ c := by
      have hh : u ∈ Ioc (-δ) c := by simpa only [uIoc_of_le hac] using hu
      exact ⟨hh.1.le,hh.2⟩
    have hi : |(((u:ℂ)+((ε*T:ℝ):ℂ)*I)).im| = T := by
      simp only [add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,
        zero_add,add_zero,abs_mul,hε,one_mul,abs_of_pos hT0]
    have hr : (((u:ℂ)+((ε*T:ℝ):ℂ)*I)).re = u := by simp
    have hs : (1+((u:ℂ)+((ε*T:ℝ):ℂ)*I)).re = 1+u := by simp
    have ht := hb L f ((u:ℂ)+((ε*T:ℝ):ℂ)*I)
      (by rwa [hi]) (by rw [hs]; linarith) (by rw [hs]; linarith)
      (by rw [hi,hs]; linarith) (hf u hu')
    rw [hi,hr] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu'.2 hL)) hC.le)
      (Real.rpow_nonneg hT0.le _))
  rw [abs_of_nonneg (by linarith : 0 ≤ c-(-δ))] at hbound
  simpa only [sub_neg_eq_add,add_comm c δ] using hbound

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeRieszPerronLocal.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter Asymptotics Finset
open scoped Topology

noncomputable def perronLogScaleWidth (A L : ℝ) : ℝ :=
  perronScaleWidth A (L^(1/10:ℝ))

theorem perronScaleWidth_tendsto_zero {A : ℝ} (hA : 0 < A) :
    Tendsto (perronScaleWidth A) atTop (𝓝 0) := by
  have hlim : Tendsto (fun q : ℝ => A/(4*q)) atTop (𝓝 0) := by
    simpa only [div_div,id_eq] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => A/4) atTop (𝓝 (A/4))).div_atTop tendsto_id
  apply squeeze_zero' (Eventually.of_forall (fun q => (perronScaleWidth_pos hA (q := q)).le)) _ hlim
  filter_upwards [eventually_ge_atTop (2:ℝ)] with q hq
  exact perronScaleWidth_upper hA.le hq

theorem perronLogScaleWidth_tendsto_zero {A : ℝ} (hA : 0 < A) :
    Tendsto (perronLogScaleWidth A) atTop (𝓝 0) :=
  (perronScaleWidth_tendsto_zero hA).comp (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10))

theorem perronLogScaleWidth_growth {A : ℝ} (hA : 0 < A) :
    ∀ᶠ L in atTop, (A/4096)*L^(1/10:ℝ) ≤ L*perronLogScaleWidth A L/2 := by
  filter_upwards [eventually_ge_atTop (0:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).eventually (eventually_ge_atTop (2:ℝ))] with L hL hq
  have he : (L^(1/10:ℝ))^10 = L := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hL]
    norm_num
  have h := perronScaleWidth_mul_lower hA hq
  rw [he] at h
  change (A/4096)*L^(1/10:ℝ) ≤ L*perronScaleWidth A (L^(1/10:ℝ))/2
  linarith

theorem squarefreeRiesz_perron_local_expansion {z A : ℝ}
    (hz : 0 < z) (hz1 : z < 1) (hA : 0 < A) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant z / 2 ∧ 0 < c 0 ∧
      ∀ H : ℕ, (fun L : ℝ => squarefreeRieszLocalHankel z (perronLogScaleWidth A L) L -
        ∑ j ∈ range (H+1), c j*L^(z-1-j)) =O[atTop] (fun L => L^(z-2-H)) := by
  exact squarefreeRiesz_moving_hankel_expansion hz hz1
    (div_pos hA (by norm_num)) (by norm_num : (0:ℝ) < 1/10)
    (Eventually.of_forall (fun L => (perronScaleWidth_pos hA (q := L^(1/10:ℝ))).le))
    (perronLogScaleWidth_tendsto_zero hA) (perronLogScaleWidth_growth hA)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/PerronTailDecay.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter Asymptotics
open scoped Topology

theorem perronScale_tail_scalar_decay (b : ℝ) :
    (fun q : ℝ => (Real.exp q/2)^(-1/2:ℝ)) =o[atTop] (fun q => q^b) := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0:ℝ) < 1/2) b).const_mul_left
    (1/(2:ℝ)^(-1/2:ℝ))
  apply h.congr_left
  intro q
  rw [Real.div_rpow (Real.exp_pos q).le (by norm_num),←Real.exp_mul]
  rw [show -(1/2:ℝ)*q = q*(-1/2) by ring]
  ring

end JointDickman

end OAI

end
