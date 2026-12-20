import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RieszDenominatorBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PerronTailDecay
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeAgreementZeroDistance
import Conjectures.EmberEdisonNumberTheory.OaiDickmanMertensInputs.JointDickman.Arithmetic.MertensDischarge

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimePhaseDivergence.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Filter Finset PublishedInputs
open scoped Topology

lemma principalDistance_eq_cosine (X t : ℝ) :
    primeDistanceSquared (characterArithmetic (1 : DirichletCharacter ℂ 1)) X t =
      ∑ p ∈ (Icc 2 ⌊X⌋₊).filter Nat.Prime,
        (1 - Real.cos (t * Real.log (p : ℝ))) / (p : ℝ) := by
  unfold primeDistanceSquared
  apply sum_congr rfl
  intro p hp
  rw [characterArithmetic_prime _ (mem_filter.mp hp).2]
  have hc : (1 : DirichletCharacter ℂ 1) (p : ZMod 1) = 1 := by
    rw [show (p : ZMod 1) = 1 from Subsingleton.elim _ _]; exact map_one _
  simp only [hc, one_mul, Complex.exp_re, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
    neg_zero, add_zero, Real.exp_zero, Real.cos_neg]


theorem prime_cosine_defect_diverges (R : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, 1 ≤ |t| → |t| ≤ 2*X →
      R ≤ ∑ p ∈ (Icc 2 ⌊X⌋₊).filter Nat.Prime,
        (1 - Real.cos (t * Real.log (p : ℝ))) / (p : ℝ) := by
  obtain ⟨C,hC⟩ := characterDistance_ge_log_sub_L
  let η := Real.exp (-(R+C+1))
  have hη : 0 < η := Real.exp_pos _
  filter_upwards [zeta_uniform_sublog hη,
    eventually_ge_atTop (max 2 (Real.exp 1))] with X hbound hX
  intro t htlo ht
  have hXe : Real.exp 1 ≤ X := (le_max_right _ _).trans hX
  have hlog1 : 1 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos 1) hXe
  have hlog : 0 < Real.log X := by linarith
  have hs : 1 < (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I).re := by
    simp only [add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,mul_zero,sub_zero,zero_mul,add_zero]
    linarith [one_div_pos.mpr hlog]
  have hn : 0 < ‖riemannZeta (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hs)
  have hl := Real.log_le_log hn (hbound t htlo ht)
  rw [Real.log_mul hη.ne' hlog.ne'] at hl
  dsimp only [η] at hl
  rw [Real.log_exp] at hl
  have hd := hC 1 (1 : DirichletCharacter ℂ 1) X hX t
  rw [DirichletCharacter.LFunction_modOne_eq, principalDistance_eq_cosine] at hd
  linarith

lemma cosine_defect_le_four_abs_defect (v : ℝ) :
    1 - Real.cos v ≤ 4 * (1 - |Real.cos (v/2)|) := by
  have hc := Real.cos_two_mul (v/2)
  rw [show 2*(v/2) = v by ring] at hc
  have ha := sq_abs (Real.cos (v/2))
  nlinarith [sq_nonneg (1 - |Real.cos (v/2)|)]


theorem prime_abs_cosine_defect_diverges (R : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, 1 ≤ |t| → |t| ≤ 2*X →
      R ≤ ∑ p ∈ (Icc 2 ⌊X⌋₊).filter Nat.Prime,
        (1 - |Real.cos (t * Real.log (p : ℝ) / 2)|) / (p : ℝ) := by
  filter_upwards [prime_cosine_defect_diverges (4*R)] with X hX
  intro t htlo ht
  have hsum : (∑ p ∈ (Icc 2 ⌊X⌋₊).filter Nat.Prime,
      (1 - Real.cos (t * Real.log (p : ℝ))) / (p : ℝ)) ≤
      4 * ∑ p ∈ (Icc 2 ⌊X⌋₊).filter Nat.Prime,
        (1 - |Real.cos (t * Real.log (p : ℝ) / 2)|) / (p : ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right
      (cosine_defect_le_four_abs_defect (t * Real.log (p : ℝ))) (Nat.cast_nonneg p)
  linarith [hX t htlo ht]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimePhasePolynomial.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Filter Finset
open scoped Topology

theorem zeta_uniform_sublog_polynomial (A : ℝ) (hA : 1 ≤ A) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, 1 ≤ |t| → |t| ≤ X^A →
      ‖riemannZeta (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖ ≤ η*Real.log X := by
  let B : ℝ := 2+2*A/η
  have hA0 : 0 < A := by linarith
  have hB : 2 ≤ B := by dsimp [B]; linarith [div_pos (mul_pos (by norm_num : (0:ℝ)<2) hA0) hη]
  have hB0 : 0 < B := by linarith
  have hcoef : 1/B ≤ η/(2*A) := by
    apply (div_le_iff₀ hB0).mpr
    have he : (η/(2*A))*B = η/A+1 := by dsimp [B]; field_simp
    rw [he]
    linarith [div_pos hη hA0]
  obtain ⟨C,hC,hlarge⟩ := zeta_logarithmic_bound hB
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp hlarge
  filter_upwards [zeta_uniform_sublog hη,eventually_ge_atTop (max T₀ (Real.exp 1)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2*C/η))]
    with X hbase hX hXC
  intro t htlo ht
  by_cases hsmall : |t| ≤ 2*X
  · exact hbase t htlo hsmall
  have hXe : Real.exp 1 ≤ X := (le_max_right _ _).trans hX
  have hXT : T₀ ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := (Real.exp_pos 1).trans_le hXe
  have hlog1 : 1 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos 1) hXe
  have hlog0 : 0 < Real.log X := by linarith
  have ht0 : 0 < |t| := by linarith
  have hσ1 : 1 < 1+1/Real.log X := by linarith [one_div_pos.mpr hlog0]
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

theorem prime_cosine_defect_polynomial (A : ℝ) (hA : 1 ≤ A) (R : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, 1 ≤ |t| → |t| ≤ X^A →
      R ≤ ∑ p ∈ (Icc 2 ⌊X⌋₊).filter Nat.Prime,
        (1-Real.cos (t*Real.log (p:ℝ)))/(p:ℝ) := by
  obtain ⟨C,hC⟩ := characterDistance_ge_log_sub_L
  let η := Real.exp (-(R+C+1))
  filter_upwards [zeta_uniform_sublog_polynomial A hA (Real.exp_pos (-(R+C+1))),
    eventually_ge_atTop (max 2 (Real.exp 1))] with X hbound hX
  intro t htlo ht
  have hXe : Real.exp 1 ≤ X := (le_max_right _ _).trans hX
  have hlog1 : 1 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos 1) hXe
  have hlog : 0 < Real.log X := by linarith
  have hs : 1 < (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I).re := by
    simp only [add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,mul_zero,sub_zero,zero_mul,add_zero]
    linarith [one_div_pos.mpr hlog]
  have hn : 0 < ‖riemannZeta (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hs)
  have hl := Real.log_le_log hn (hbound t htlo ht)
  rw [Real.log_mul (Real.exp_pos _).ne' hlog.ne',Real.log_exp] at hl
  have hd := hC 1 (1 : DirichletCharacter ℂ 1) X hX t
  rw [DirichletCharacter.LFunction_modOne_eq,principalDistance_eq_cosine] at hd
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeAgreementPolynomial.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology

theorem prime_agreement_distance_polynomial {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (P : Finset ℕ) (A : ℝ) (hA : 1 ≤ A) (R : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ f : ArithmeticFunction ℂ,
      (∀ n, ‖f n‖ ≤ 1) →
      (∀ p : ℕ, p.Prime → p ∉ P → (p:ℝ) ≤ X^c → f p = 1) →
      ∀ t : ℝ, 1 ≤ |t| → |t| ≤ X^A → R ≤ primeDistanceSquared f X t := by
  let M : ℝ := -Real.log c+1+∑ p ∈ P, 1/(p:ℝ)
  have htail := (largePrimeSet_reciprocal_tendsto primeReciprocalMertensInput hc hc1).eventually
    (eventually_le_nhds (lt_add_one (-Real.log c)))
  filter_upwards [prime_cosine_defect_polynomial A hA (R+2*M),htail]
    with X hX htailX
  intro f hf heq t htlo ht
  let g := characterArithmetic (1 : DirichletCharacter ℂ 1)
  have hg : ∀ n, ‖g n‖ ≤ 1 := characterArithmetic_norm_le_one _
  have hgp (p : ℕ) (hp : p.Prime) : g p = 1 := by
    dsimp [g]
    rw [characterArithmetic_prime _ hp,
      show (p:ZMod 1) = 1 from Subsingleton.elim _ _]
    exact map_one _
  have hh := primeDistanceSquared_lower_of_agree f g hf hg P X (X^c) t (by
    intro p hp hpP hpX
    rw [heq p hp hpP hpX,hgp p hp])
  have hd := hX t htlo ht
  rw [← principalDistance_eq_cosine] at hd
  change R+2*M ≤ primeDistanceSquared g X t at hd
  dsimp only [M] at hd
  linarith

end JointDickman

end OAI

end
