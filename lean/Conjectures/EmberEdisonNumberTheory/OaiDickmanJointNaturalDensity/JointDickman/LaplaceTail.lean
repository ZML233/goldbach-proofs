import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CandidateExpectedDegree
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AdditionScaleDichotomy
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SquarefreeCharacterEuler
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeAgreementZeroDistance
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FractionalPowerBoundary
import Conjectures.EmberEdisonNumberTheory.OaiDickmanMertensInputs.JointDickman.Arithmetic.MertensDischarge
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HankelGammaCoefficients

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/LogPhaseDerivatives.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Set Filter Problem337
open scoped Topology ContDiff

lemma logarithmic_phase_smooth (Z : ℝ) :
    ContDiffOn ℝ ∞ (fun y : ℝ => Z*Real.log y) (Ioi 0) :=
  contDiffOn_const.mul (Real.contDiffOn_log.mono (fun _ hx => ne_of_gt hx))

lemma logarithmic_phase_iteratedDeriv (k : ℕ) (Z : ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv (k+1) (fun y : ℝ => Z*Real.log y) x =
      (-1:ℝ)^k*(k.factorial:ℝ)*Z/x^(k+1) := by
  have he : deriv (fun y : ℝ => Z*Real.log y) =ᶠ[𝓝 x] (fun y => Z/y) := by
    have hxIoi : x ∈ Ioi (0 : ℝ) := hx
    filter_upwards [isOpen_Ioi.mem_nhds hxIoi] with y hy
    have hyPos : 0 < y := hy
    have hd := (Real.hasDerivAt_log hyPos.ne').const_mul Z
    simpa only [div_eq_mul_inv] using hd.deriv
  rw [iteratedDeriv_succ',he.iteratedDeriv_eq k]
  exact reciprocal_phase_iteratedDeriv k Z x

lemma abs_logarithmic_phase_iteratedDeriv (k : ℕ) (Z : ℝ) {x : ℝ} (hx : 0 < x) :
    |iteratedDeriv (k+1) (fun y : ℝ => Z*Real.log y) x| =
      (k.factorial:ℝ)*|Z|/x^(k+1) := by
  rw [logarithmic_phase_iteratedDeriv k Z hx]
  simp [abs_div,abs_mul,abs_pow,abs_of_pos hx]


theorem logarithmic_forwardDifference_second_bounds (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 < h) (Z : ℝ) {U V x : ℝ}
    (hU : 0 < U) (hx : U ≤ x) (hxV : x+hs.sum ≤ V) :
    hs.prod*((hs.length+1).factorial:ℝ)*|Z|/V^(hs.length+2) ≤
      |iteratedDeriv 2 (forwardDifference hs (fun y => Z*Real.log y)) x| ∧
    |iteratedDeriv 2 (forwardDifference hs (fun y => Z*Real.log y)) x| ≤
      hs.prod*((hs.length+1).factorial:ℝ)*|Z|/U^(hs.length+2) := by
  obtain ⟨ξ,hxξ,hξ,he⟩ := iteratedDeriv_forwardDifference_eq 2 hs hhs
    (logarithmic_phase_smooth Z) (hU.trans_le hx)
  have hξ0 : 0 < ξ := hU.trans_le (hx.trans hxξ)
  have hp : 0 ≤ hs.prod := List.prod_nonneg (fun h hh => (hhs h hh).le)
  rw [he,abs_mul,abs_of_nonneg hp]
  rw [show hs.length+2 = (hs.length+1)+1 by omega,
    abs_logarithmic_phase_iteratedDeriv (hs.length+1) Z hξ0]
  constructor
  · have hpow := pow_le_pow_left₀ hξ0.le (hξ.trans hxV) (hs.length+1+1)
    have hd := div_le_div_of_nonneg_left (by positivity : 0≤((hs.length+1).factorial:ℝ)*|Z|)
      (pow_pos hξ0 _) hpow
    simpa only [mul_div_assoc,mul_assoc] using mul_le_mul_of_nonneg_left hd hp
  · have hpow := pow_le_pow_left₀ hU.le (hx.trans hxξ) (hs.length+1+1)
    have hd := div_le_div_of_nonneg_left (by positivity : 0≤((hs.length+1).factorial:ℝ)*|Z|)
      (pow_pos hU _) hpow
    simpa only [mul_div_assoc,mul_assoc] using mul_le_mul_of_nonneg_left hd hp

lemma logarithmic_linear_phase_smooth (a Z : ℝ) :
    ContDiffOn ℝ ∞ (fun y : ℝ => a*y+Z*Real.log y) (Ioi 0) :=
  (contDiffOn_const.mul contDiffOn_id).add (logarithmic_phase_smooth Z)

lemma logarithmic_linear_phase_iteratedDeriv (k : ℕ) (a Z : ℝ)
    {x : ℝ} (hx : 0 < x) :
    iteratedDeriv (k+2) (fun y : ℝ => a*y+Z*Real.log y) x =
      (-1:ℝ)^(k+1)*((k+1).factorial:ℝ)*Z/x^(k+2) := by
  have hlin : ContDiffAt ℝ (k+2) (fun y : ℝ => a*y) x :=
    (contDiff_const.mul contDiff_id).contDiffAt
  have hlog : ContDiffAt ℝ (k+2) (fun y : ℝ => Z*Real.log y) x :=
    ((logarithmic_phase_smooth Z).contDiffAt (isOpen_Ioi.mem_nhds hx)).of_le (by simp)
  rw [iteratedDeriv_fun_add hlin hlog,iteratedDeriv_const_mul_field]
  simp only [iteratedDeriv_fun_id,show k+2 ≠ 0 by omega,show k+2 ≠ 1 by omega,
    ite_false,mul_zero,zero_add]
  exact logarithmic_phase_iteratedDeriv (k+1) Z hx

lemma abs_logarithmic_linear_phase_iteratedDeriv (k : ℕ) (a Z : ℝ)
    {x : ℝ} (hx : 0 < x) :
    |iteratedDeriv (k+2) (fun y : ℝ => a*y+Z*Real.log y) x| =
      ((k+1).factorial:ℝ)*|Z|/x^(k+2) := by
  rw [logarithmic_linear_phase_iteratedDeriv k a Z hx]
  simp [abs_div,abs_mul,abs_pow,abs_of_pos hx]

lemma logarithmic_linear_forwardDifference_second_bounds (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 < h) (a Z : ℝ) {U V x : ℝ}
    (hU : 0 < U) (hx : U ≤ x) (hxV : x+hs.sum ≤ V) :
    hs.prod*((hs.length+1).factorial:ℝ)*|Z|/V^(hs.length+2) ≤
      |iteratedDeriv 2 (forwardDifference hs (fun y => a*y+Z*Real.log y)) x| ∧
    |iteratedDeriv 2 (forwardDifference hs (fun y => a*y+Z*Real.log y)) x| ≤
      hs.prod*((hs.length+1).factorial:ℝ)*|Z|/U^(hs.length+2) := by
  obtain ⟨ξ,hxξ,hξ,he⟩ := iteratedDeriv_forwardDifference_eq 2 hs hhs
    (logarithmic_linear_phase_smooth a Z) (hU.trans_le hx)
  have hξ0 : 0 < ξ := hU.trans_le (hx.trans hxξ)
  have hp : 0 ≤ hs.prod := List.prod_nonneg (fun h hh => (hhs h hh).le)
  rw [he,abs_mul,abs_of_nonneg hp,
    abs_logarithmic_linear_phase_iteratedDeriv hs.length a Z hξ0]
  constructor
  · have hpow := pow_le_pow_left₀ hξ0.le (hξ.trans hxV) (hs.length+2)
    have hd := div_le_div_of_nonneg_left (by positivity : 0≤((hs.length+1).factorial:ℝ)*|Z|)
      (pow_pos hξ0 _) hpow
    simpa only [mul_div_assoc,mul_assoc] using mul_le_mul_of_nonneg_left hd hp
  · have hpow := pow_le_pow_left₀ hU.le (hx.trans hxξ) (hs.length+2)
    have hd := div_le_div_of_nonneg_left (by positivity : 0≤((hs.length+1).factorial:ℝ)*|Z|)
      (pow_pos hU _) hpow
    simpa only [mul_div_assoc,mul_assoc] using mul_le_mul_of_nonneg_left hd hp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/LogPhaseSecondDerivative.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Set Problem337
open scoped ContDiff


theorem logarithmic_difference_sum_bound (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 < h) (a Z U x : ℝ) (N : ℕ)
    (hZ : Z ≠ 0) (hU : 0 < U) (hx : U ≤ x)
    (hend : x+(N:ℝ)+hs.sum ≤ 4*U) :
    let lam : ℝ := hs.prod*((hs.length+1).factorial:ℝ)*|Z|/(4*U)^(hs.length+2)
    ‖∑ j ∈ Finset.range N, ExponentialSum.phase
      (forwardDifference hs (fun y => a*y+Z*Real.log y) ((j:ℝ)+x))‖ ≤
      (6*(4:ℝ)^(hs.length+2)+15)*((N:ℝ)*Real.sqrt lam+1/Real.sqrt lam) := by
  let g : ℝ → ℝ := forwardDifference hs (fun y => a*y+Z*Real.log y)
  let lam : ℝ := hs.prod*((hs.length+1).factorial:ℝ)*|Z|/(4*U)^(hs.length+2)
  have hlam : 0 < lam := by
    dsimp [lam]
    exact div_pos (mul_pos (mul_pos (List.prod_pos hhs)
      (by exact_mod_cast Nat.factorial_pos _)) (abs_pos.mpr hZ)) (by positivity)
  have hg : ContDiffOn ℝ ∞ g (Ioi 0) :=
    forwardDifference_contDiffOn hs (fun h hh => (hhs h hh).le)
      (logarithmic_linear_phase_smooth a Z)
  have hg' : ContDiffOn ℝ ∞ (deriv g) (Ioi 0) :=
    hg.deriv_of_isOpen isOpen_Ioi (by simp)
  have hy0 (y : ℝ) (hy : y ∈ Icc x (x+N)) : 0 < y := hU.trans_le (hx.trans hy.1)
  have hf (y : ℝ) (hy : y ∈ Icc x (x+N)) : HasDerivAt g (deriv g y) y :=
    ((hg.contDiffAt (isOpen_Ioi.mem_nhds (hy0 y hy))).differentiableAt (by simp)).hasDerivAt
  have hf' (y : ℝ) (hy : y ∈ Icc x (x+N)) :
      HasDerivAt (deriv g) (iteratedDeriv 2 g y) y := by
    simpa only [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_zero] using
      ((hg'.contDiffAt (isOpen_Ioi.mem_nhds (hy0 y hy))).differentiableAt (by simp)).hasDerivAt
  have hb (y : ℝ) (hy : y ∈ Icc x (x+N)) :
      lam ≤ |iteratedDeriv 2 g y| ∧
      |iteratedDeriv 2 g y| ≤ (4:ℝ)^(hs.length+2)*lam := by
    have hh := logarithmic_linear_forwardDifference_second_bounds hs hhs a Z (V := 4*U) hU
      (hx.trans hy.1) (by linarith [hy.2])
    refine ⟨hh.1,hh.2.trans_eq ?_⟩
    dsimp [lam]
    rw [mul_pow]
    field_simp
  exact ExponentialSum.second_derivative_test g (deriv g) (iteratedDeriv 2 g)
    x N lam ((4:ℝ)^(hs.length+2)) hlam (by positivity) hf hf' hb

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/LogPhaseSharpBounds.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Problem337
open scoped ComplexConjugate

lemma log_phase_sum_neg (Z : ℝ) (L R : ℕ) :
    (∑ n ∈ Icc L R, ExponentialSum.phase (-Z*Real.log (n:ℝ))) =
      conj (∑ n ∈ Icc L R, ExponentialSum.phase (Z*Real.log (n:ℝ))) := by
  simp only [map_sum, neg_mul, ExponentialSum.phase_neg]

lemma log_phase_sum_trivial {U : ℝ} (hU : 1 ≤ U) (Z : ℝ) (L R : ℕ)
    (hR : (R:ℝ) ≤ 2*U) :
    ‖∑ n ∈ Icc L R, ExponentialSum.phase (Z*Real.log (n:ℝ))‖ ≤ 3*U := by
  calc
    _ ≤ ∑ n ∈ Icc L R, ‖ExponentialSum.phase (Z*Real.log (n:ℝ))‖ := norm_sum_le _ _
    _ = ((Icc L R).card:ℝ) := by simp only [ExponentialSum.phase_norm, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (R:ℝ)+1 := by
      exact_mod_cast (show (Icc L R).card ≤ R+1 by rw [Nat.card_Icc]; omega)
    _ ≤ 3*U := by linarith

lemma log_phase_second_bound {U Z : ℝ} (hU : 1 ≤ U)
    (hZ : U/4 ≤ |Z|) (L R : ℕ)
    (hL : U ≤ (L:ℝ)) (hR : (R:ℝ) ≤ 2*U) :
    ‖∑ n ∈ Icc L R, ExponentialSum.phase (Z*Real.log (n:ℝ))‖ ≤
      2000*Real.sqrt |Z| := by
  have hU0 : 0 < U := by linarith
  have hZ0 : 0 < |Z| := by linarith
  by_cases hLR : L ≤ R
  · let N := R+1-L
    have hN : (L:ℝ)+(N:ℝ) = (R:ℝ)+1 := by
      exact_mod_cast (show L+N=R+1 by dsimp [N]; omega)
    have hNle : (N:ℝ) ≤ 2*U := by linarith
    have hh := logarithmic_difference_sum_bound [] (by simp) 0 Z U L N
      (abs_pos.mp hZ0) hU0 hL (by simp only [List.sum_nil, add_zero]; linarith)
    simp only [List.prod_nil, List.length_nil, zero_add, Nat.factorial_one,
      Nat.cast_one, one_mul, forwardDifference, zero_mul] at hh
    norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at hh
    have hs : Real.sqrt (|Z|/(4*U)^2) = Real.sqrt |Z|/(4*U) := by
      rw [Real.sqrt_div (abs_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hs] at hh
    have hsq : (Real.sqrt |Z|)^2 = |Z| := Real.sq_sqrt hZ0.le
    have hsqrt : 0 < Real.sqrt |Z| := Real.sqrt_pos.mpr hZ0
    have hn : (N:ℝ)*(Real.sqrt |Z|/(4*U)) ≤ Real.sqrt |Z| := by
      calc
        _ = ((N:ℝ)/(4*U))*Real.sqrt |Z| := by ring
        _ ≤ 1*Real.sqrt |Z| := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) (Real.sqrt_nonneg |Z|)
        _ = _ := one_mul _
    have hi : 1/(Real.sqrt |Z|/(4*U)) ≤ 16*Real.sqrt |Z| := by
      rw [one_div_div]
      apply (div_le_iff₀ hsqrt).mpr
      nlinarith
    have hset : Icc L R = Ico L (R+1) := by ext n; simp
    rw [hset, sum_Ico_eq_sum_range]
    have he : (∑ k ∈ range (R+1-L), ExponentialSum.phase (Z*Real.log ((L+k:ℕ):ℝ))) =
        ∑ j ∈ range N, ExponentialSum.phase (Z*Real.log ((j:ℝ)+(L:ℝ))) := by
      apply sum_congr rfl
      intro j _
      simp only [Nat.cast_add, add_comm]
    rw [he]
    apply hh.trans
    nlinarith
  · rw [Icc_eq_empty (by omega), sum_empty, norm_zero]
    positivity


theorem log_phase_sharp_bound {U : ℝ} (hU : 1 ≤ U) (Z : ℝ) (L R : ℕ)
    (hL : U ≤ (L:ℝ)) (hR : (R:ℝ) ≤ 2*U) :
    ‖∑ n ∈ Icc L R, ExponentialSum.phase (Z*Real.log (n:ℝ))‖ ≤
      2000*(U/(1+|Z|)+Real.sqrt |Z|) := by
  have hU0 : 0 < U := by linarith
  by_cases hz : |Z| ≤ 1
  · have hu : 3*U ≤ 2000*(U/(1+|Z|)+Real.sqrt |Z|) := by
      have hd : U/2 ≤ U/(1+|Z|) :=
        div_le_div_of_nonneg_left hU0.le (by positivity) (by linarith)
      nlinarith [Real.sqrt_nonneg |Z|]
    exact (log_phase_sum_trivial hU Z L R hR).trans hu
  · by_cases hhi : U/4 ≤ |Z|
    · apply (log_phase_second_bound hU hhi L R hL hR).trans
      have hd : 0 ≤ U/(1+|Z|) := by positivity
      nlinarith
    · have hpos : 0 < |Z| := lt_trans zero_lt_one (lt_of_not_ge hz)
      have hh : ‖∑ n ∈ Icc L R, ExponentialSum.phase (Z*Real.log (n:ℝ))‖ ≤ 8*U/|Z| := by
        by_cases hp : 0 ≤ Z
        · simpa only [abs_of_nonneg hp] using
            positive_log_phase_first_bound hU (by simpa only [abs_of_nonneg hp] using hpos)
              (by simpa only [abs_of_nonneg hp] using le_of_not_ge hhi) L R hL hR
        · have hn : |Z| = -Z := abs_of_neg (lt_of_not_ge hp)
          have hh := positive_log_phase_first_bound hU hpos (le_of_not_ge hhi) L R hL hR
          rw [hn, log_phase_sum_neg, Complex.norm_conj] at hh
          simpa only [hn] using hh
      apply hh.trans
      have hd : U/|Z| ≤ 2*(U/(1+|Z|)) := by
        rw [show 2*(U/(1+|Z|)) = (2*U)/(1+|Z|) by ring]
        apply (div_le_div_iff₀ hpos (by positivity)).mpr
        nlinarith [mul_le_mul_of_nonneg_left (show 1+|Z| ≤ 2*|Z| by linarith) hU0.le]
      have hd0 : 0 ≤ U/(1+|Z|) := by positivity
      calc
        _ = 8*(U/|Z|) := by ring
        _ ≤ 8*(2*(U/(1+|Z|))) := mul_le_mul_of_nonneg_left hd (by norm_num)
        _ ≤ _ := by nlinarith [Real.sqrt_nonneg |Z|]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterDistanceTransfer.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology

theorem minimumDistance_tendsto_of_prime_agreement
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (P : Finset ℕ)
    (f : ℕ → ArithmeticFunction ℂ) (hf : ∀ n k, ‖f n k‖ ≤ 1)
    (X : ℕ → ℝ) (hX : Tendsto X atTop atTop)
    (heq : ∀ᶠ n in atTop, ∀ p : ℕ, p.Prime → p ∉ P →
      (p : ℝ) ≤ (X n)^c → f n p = χ (p : ZMod q)) :
    Tendsto (fun n => minimumDistance (f n) (X n)) atTop atTop := by
  have htail := (largePrimeSet_reciprocal_tendsto hM hc hc1).comp hX
  let K := -Real.log c+1+(∑ p ∈ P, 1/(p : ℝ))
  apply tendsto_atTop.mpr
  intro R
  have hbase := hX.eventually (hKMT q χ hχ (R+2*K))
  filter_upwards [heq,hX.eventually_ge_atTop 10,
    htail.eventually (eventually_le_nhds (by linarith : -Real.log c < -Real.log c+1)),
    hbase] with n heq h10 htail hlarge
  unfold minimumDistance
  apply le_csInf
  · exact ⟨primeDistanceSquared (f n) (X n) 0,
      ⟨0,Set.mem_Icc.mpr ⟨by linarith,by linarith⟩,rfl⟩⟩
  · rintro y ⟨t,ht,rfl⟩
    have ht' : |t| ≤ X n := abs_le.mpr ⟨by linarith [ht.1],ht.2⟩
    have hb := hlarge t ht'
    have hd := primeDistanceSquared_lower_of_agree (f n) (characterArithmetic χ)
      (hf n) (characterArithmetic_norm_le_one χ) P (X n) ((X n)^c) t
      (fun p hp hpP hpX => (heq p hp hpP hpX).trans (characterArithmetic_prime χ hp).symm)
    dsimp only [Function.comp_def,K] at hb htail
    linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeCharacterDirichletSeries.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

noncomputable def squarefreeCharacterDirichletSummand {q : ℕ}
    (χ : DirichletCharacter ℂ q) (z : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  squarefreeDirichletSummand z s n * χ (n:ZMod q)

theorem squarefreeCharacterDirichletSummand_term {q : ℕ}
    (χ : DirichletCharacter ℂ q) (z : ℝ) (s : ℂ) (n : ℕ) :
    squarefreeCharacterDirichletSummand χ z s n =
      LSeries.term (fun n => (squarefreeWeight z n:ℂ)*χ (n:ZMod q)) s n := by
  rw [LSeries.term_def₀ (f := fun n : ℕ => (squarefreeWeight z n:ℂ)*χ (n:ZMod q)) (by simp)]
  dsimp [squarefreeCharacterDirichletSummand, squarefreeDirichletSummand]
  ring

theorem squarefreeCharacterDirichletSummand_summable {q : ℕ}
    (χ : DirichletCharacter ℂ q) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n => ‖squarefreeCharacterDirichletSummand χ z s n‖) := by
  apply (squarefreeDirichletSummand_summable hz hz1 hs).of_nonneg_of_le
    (fun n => norm_nonneg _)
  intro n
  rw [squarefreeCharacterDirichletSummand, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)

theorem squarefreeCharacterDirichletSeries_eulerProduct {q : ℕ}
    (χ : DirichletCharacter ℂ q) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => 1+(z:ℂ)*characterPrimePower χ s p)
      (LSeries (fun n => (squarefreeWeight z n:ℂ)*χ (n:ZMod q)) s) := by
  have hmul {m n : ℕ} (hmn : m.Coprime n) :
      squarefreeCharacterDirichletSummand χ z s (m*n) =
        squarefreeCharacterDirichletSummand χ z s m *
        squarefreeCharacterDirichletSummand χ z s n := by
    rw [squarefreeCharacterDirichletSummand, squarefreeDirichletSummand_mul z s hmn]
    simp only [Nat.cast_mul, map_mul, squarefreeCharacterDirichletSummand]
    ring
  have hone : squarefreeCharacterDirichletSummand χ z s 1 = 1 := by
    simp [squarefreeCharacterDirichletSummand, squarefreeDirichletSummand_one]
  have hzero : squarefreeCharacterDirichletSummand χ z s 0 = 0 := by
    simp [squarefreeCharacterDirichletSummand, squarefreeDirichletSummand_zero]
  have h := EulerProduct.eulerProduct_hasProd hone (fun {m n} hmn => hmul hmn)
    (squarefreeCharacterDirichletSummand_summable χ hz hz1 hs) hzero
  have he (p : Nat.Primes) :
      (∑' e : ℕ, squarefreeCharacterDirichletSummand χ z s (p.val^e)) =
        1+(z:ℂ)*characterPrimePower χ s p := by
    have hpw : squarefreeWeight z p.val = z := by
      simpa only [pow_one, ite_true] using
        squarefreeWeight_prime_pow z p.property (by omega : (1:ℕ) ≠ 0)
    rw [tsum_eq_sum (s := {0,1})]
    · simp [squarefreeCharacterDirichletSummand, squarefreeDirichletSummand,
        hpw, characterPrimePower]
      ring
    · intro e he
      have he0 : e ≠ 0 := by intro h; apply he; simp [h]
      have he1 : e ≠ 1 := by intro h; apply he; simp [h]
      simp [squarefreeCharacterDirichletSummand, squarefreeDirichletSummand,
        squarefreeWeight_prime_pow z p.property he0, he1]
  rw [show (fun p : Nat.Primes => ∑' e : ℕ,
    squarefreeCharacterDirichletSummand χ z s (p.val^e)) =
      (fun p => 1+(z:ℂ)*characterPrimePower χ s p) from funext he] at h
  simpa only [squarefreeCharacterDirichletSummand_term, LSeries] using h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeCharacterFactorization.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

noncomputable def primeCharacterLog {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, -Complex.log (1-characterPrimePower χ s p)

theorem primeCharacterLog_summable {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => -Complex.log (1-characterPrimePower χ s p)) := by
  convert! (summable_dirichletSummand χ hs).of_norm.clog_one_sub.neg.subtype Nat.Prime using 1

theorem primeCharacterLog_exp {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : Complex.exp (primeCharacterLog χ s) = χ.LFunction s := by
  rw [χ.LFunction_eq_LSeries hs]
  exact χ.LSeries_eulerProduct_exp_log hs

theorem primeCharacterLog_summand_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) {s : ℂ} (hs : σ ≤ s.re) (p : Nat.Primes) :
    ‖-Complex.log (1-characterPrimePower χ s p)‖ ≤ (3/2:ℝ)*(p.val:ℝ)^(-σ) := by
  have hhalf : ‖characterPrimePower χ s p‖ ≤ 1/2 :=
    (characterPrimePower_norm_le χ p).trans
      (Complex.norm_prime_cpow_le_one_half p (hσ.trans_le hs))
  have hh := Complex.norm_log_one_add_half_le_self
    (z := -characterPrimePower χ s p) (by simpa only [norm_neg] using hhalf)
  rw [norm_neg]
  calc
    _ ≤ (3/2:ℝ)*‖characterPrimePower χ s p‖ := by
      simpa only [sub_eq_add_neg, norm_neg] using hh
    _ ≤ (3/2:ℝ)*‖(p.val:ℂ)^(-s)‖ :=
      mul_le_mul_of_nonneg_left (characterPrimePower_norm_le χ p) (by norm_num)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.property.one_le) (by linarith)

theorem primeCharacterLog_differentiableOn {q : ℕ} (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) :
    DifferentiableOn ℂ (primeCharacterLog χ) {s : ℂ | σ < s.re} := by
  have hsum : Summable (fun p : Nat.Primes => (3/2:ℝ)*(p.val:ℝ)^(-σ)) :=
    ((Real.summable_nat_rpow.mpr (by linarith : -σ < -1)).subtype Nat.Prime).mul_left _
  apply Complex.differentiableOn_tsum_of_summable_norm hsum
  · intro p s hs
    have hw : ‖-characterPrimePower χ s p‖ < 1 := by
      rw [norm_neg]
      exact ((characterPrimePower_norm_le χ p).trans
        (Complex.norm_prime_cpow_le_one_half p (by dsimp at hs; linarith))).trans_lt (by norm_num)
    have hc : DifferentiableAt ℂ (fun t => characterPrimePower χ t p) s :=
      (differentiableAt_id.neg.const_cpow (Or.inl
        (by exact_mod_cast p.property.ne_zero))).const_mul _
    exact (((differentiableAt_const (1:ℂ)).sub hc).clog
      (by simpa only [Pi.add_apply, Pi.neg_apply, sub_eq_add_neg] using
        Complex.mem_slitPlane_of_norm_lt_one hw)).neg.differentiableWithinAt
  · exact isOpen_lt continuous_const Complex.continuous_re
  · intro p s hs
    exact primeCharacterLog_summand_bound χ hσ hs.le p

theorem primeCharacterLog_analyticOnNhd {q : ℕ} (χ : DirichletCharacter ℂ q) :
    AnalyticOnNhd ℂ (primeCharacterLog χ) {s : ℂ | 1 < s.re} := by
  intro s hs
  have hσ : 1 < (1+s.re)/2 := by dsimp at hs; linarith
  have hm : s ∈ {t : ℂ | (1+s.re)/2 < t.re} := by dsimp at hs ⊢; linarith
  exact (primeCharacterLog_differentiableOn χ hσ).analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re) s hm

theorem squarefreeCharacterDirichletSeries_factorization {q : ℕ}
    (χ : DirichletCharacter ℂ q) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (squarefreeWeight z n:ℂ)*χ (n:ZMod q)) s =
      squarefreeCharacterAnalyticFactor χ z s * Complex.exp ((z:ℂ)*primeCharacterLog χ s) := by
  have hG := squarefreeCharacterPrimeLog_summable χ hz hz1 (show 1/2 < s.re by linarith)
  have hZ := (primeCharacterLog_summable χ hs).mul_left (z:ℂ)
  have hsum := (hG.add hZ).hasSum.cexp
  rw [Summable.tsum_add hG hZ, tsum_mul_left, Complex.exp_add] at hsum
  have heq (p : Nat.Primes) :
      Complex.exp (squarefreeCharacterPrimeLog χ z s p+
        (z:ℂ)*(-Complex.log (1-characterPrimePower χ s p))) =
      1+(z:ℂ)*characterPrimePower χ s p := by
    have hn : ‖(z:ℂ)*characterPrimePower χ s p‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz1).trans_lt
        (((characterPrimePower_norm_le χ p).trans
          (Complex.norm_prime_cpow_le_one_half p hs)).trans_lt (by norm_num))
    have hne : 1+(z:ℂ)*characterPrimePower χ s p ≠ 0 := by
      intro he
      have hv : (z:ℂ)*characterPrimePower χ s p = -1 := by linear_combination he
      rw [hv, norm_neg, norm_one] at hn
      exact lt_irrefl _ hn
    have hcancel : squarefreeCharacterPrimeLog χ z s p+
        (z:ℂ)*(-Complex.log (1-characterPrimePower χ s p)) =
        Complex.log (1+(z:ℂ)*characterPrimePower χ s p) := by
      unfold squarefreeCharacterPrimeLog squarefreeEulerLog
      ring
    rw [hcancel, Complex.exp_log hne]
  have hp : HasProd (fun p : Nat.Primes => 1+(z:ℂ)*characterPrimePower χ s p)
      (squarefreeCharacterAnalyticFactor χ z s * Complex.exp ((z:ℂ)*primeCharacterLog χ s)) := by
    have hf : (Complex.exp ∘ (fun p : Nat.Primes => squarefreeCharacterPrimeLog χ z s p+
        (z:ℂ)*(-Complex.log (1-characterPrimePower χ s p)))) =
        (fun p => 1+(z:ℂ)*characterPrimePower χ s p) := funext heq
    rw [hf] at hsum
    simpa only [squarefreeCharacterAnalyticFactor, squarefreeCharacterLogFactor,
      primeCharacterLog] using hsum
  exact (squarefreeCharacterDirichletSeries_eulerProduct χ hz hz1 hs).unique hp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterEulerRemainder.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Complex

noncomputable def primeCharacterLinearSum {q : ℕ}
    (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, characterPrimePower χ s p

noncomputable def primeEulerRemainderConstant : ℝ :=
  ∑' p : Nat.Primes, 2 * (p.val : ℝ)^(-2:ℝ)

theorem primeEulerRemainderConstant_nonneg : 0 ≤ primeEulerRemainderConstant :=
  tsum_nonneg (fun _ => by positivity)

theorem primeCharacterLinearSum_summable {q : ℕ}
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => characterPrimePower χ s p) := by
  apply Summable.of_norm
  convert! (summable_dirichletSummand χ hs).subtype Nat.Prime using 1

theorem primeCharacterLog_linear_error {q : ℕ}
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    ‖primeCharacterLog χ s - primeCharacterLinearSum χ s‖ ≤
      primeEulerRemainderConstant := by
  have hsum : Summable (fun p : Nat.Primes => 2*(p.val:ℝ)^(-2:ℝ)) :=
    ((Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ) < -1)).subtype Nat.Prime).mul_left 2
  have hpoint (p : Nat.Primes) :
      ‖-Complex.log (1-characterPrimePower χ s p)-characterPrimePower χ s p‖ ≤
        2*(p.val:ℝ)^(-2:ℝ) := by
    have hhalf : ‖characterPrimePower χ s p‖ ≤ 1/2 :=
      (characterPrimePower_norm_le χ p).trans (Complex.norm_prime_cpow_le_one_half p hs)
    have hnorm : ‖characterPrimePower χ s p‖ ≤ (p.val:ℝ)^(-1:ℝ) := by
      calc
        _ ≤ ‖(p.val:ℂ)^(-s)‖ := characterPrimePower_norm_le χ p
        _ = (p.val:ℝ)^(-s.re) := by
          rw [Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast p.property.one_le) (by linarith)
    have hlog := complex_log_error_bound (by norm_num : (1/2:ℝ) < 1)
      (show ‖-characterPrimePower χ s p‖ ≤ 1/2 by simpa using hhalf)
    have he : -Complex.log (1-characterPrimePower χ s p)-characterPrimePower χ s p =
        -(Complex.log (1+(-characterPrimePower χ s p))-(-characterPrimePower χ s p)) := by
      simp only [sub_eq_add_neg]; ring
    rw [he, norm_neg]
    calc
      _ ≤ ‖characterPrimePower χ s p‖^2/(1-(1/2:ℝ)) := by simpa using hlog
      _ ≤ ((p.val:ℝ)^(-1:ℝ))^2/(1-(1/2:ℝ)) := by gcongr
      _ = 2*(p.val:ℝ)^(-2:ℝ) := by
        rw [←Real.rpow_mul_natCast (by positivity)]
        norm_num
        ring
  rw [primeCharacterLog, primeCharacterLinearSum,
    ←Summable.tsum_sub (primeCharacterLog_summable χ hs)
      (primeCharacterLinearSum_summable χ hs)]
  have herror := hsum.of_norm_bounded hpoint
  exact (norm_tsum_le_tsum_norm herror.norm).trans
    (herror.norm.tsum_le_tsum hpoint hsum)

theorem primeCharacterLog_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    (primeCharacterLog χ s).re = Real.log ‖χ.LFunction s‖ := by
  rw [←primeCharacterLog_exp χ hs, Complex.norm_exp, Real.log_exp]

theorem primeCharacterLinearSum_re_error {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    |(primeCharacterLinearSum χ s).re - Real.log ‖χ.LFunction s‖| ≤
      primeEulerRemainderConstant := by
  rw [←primeCharacterLog_re χ hs, abs_sub_comm]
  exact (Complex.abs_re_le_norm (primeCharacterLog χ s-primeCharacterLinearSum χ s)).trans
    (primeCharacterLog_linear_error χ hs)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterPrimeCutoff.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Finset
open scoped BigOperators


theorem finite_distance_lower {ι : Type*} (S : Finset ι) (a b v : ι → ℝ)
    (hb : Summable b) (hb0 : ∀ i, 0 ≤ b i)
    (hv : ∀ i, |v i| ≤ 1) (hba : ∀ i ∈ S, b i ≤ a i) :
    2*(∑ i ∈ S, b i) - ∑' i, b i - ∑' i, v i*b i ≤
      ∑ i ∈ S, (1-v i)*a i := by
  have hprod : Summable (fun i => v i*b i) := hb.of_norm_bounded
    (fun i => by rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hb0 i)]
                 exact mul_le_of_le_one_left (hb0 i) (hv i))
  have hp : ∀ i, 0 ≤ b i+v i*b i := by
    intro i
    have h := (abs_le.mp (hv i)).1
    nlinarith [hb0 i]
  have hsum := (hb.add hprod).sum_le_tsum S (fun i _ => hp i)
  rw [Summable.tsum_add hb hprod, sum_add_distrib] at hsum
  have hlocal : (∑ i ∈ S, b i) - (∑ i ∈ S, v i*b i) ≤
      ∑ i ∈ S, (1-v i)*a i := by
    rw [←sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    have h := (abs_le.mp (hv i)).2
    nlinarith [hba i hi]
  linarith

noncomputable def characterPrimePhase {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (p : Nat.Primes) : ℂ :=
  χ (p.val : ZMod q)*Complex.exp (-((t*Real.log p.val:ℝ):ℂ)*Complex.I)

theorem characterPrimePhase_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (p : Nat.Primes) : ‖characterPrimePhase χ t p‖ ≤ 1 := by
  rw [characterPrimePhase, norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re,Complex.neg_im,Complex.ofReal_im,
    Complex.I_re,Complex.I_im, mul_zero, zero_sub, neg_zero, Real.exp_zero, mul_one]
  exact χ.norm_le_one (p.val:ZMod q)

theorem characterPrimePower_eq_phase {q : ℕ} (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) (p : Nat.Primes) :
    characterPrimePower χ ((σ:ℂ)+(t:ℂ)*I) p =
      characterPrimePhase χ t p*((p.val:ℝ)^(-σ):ℝ) := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have hpC : (p.val:ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  rw [characterPrimePower, Complex.cpow_def_of_ne_zero hpC]
  rw [show (p.val:ℂ) = ((p.val:ℝ):ℂ) by simp,
    ←Complex.ofReal_log hp.le]
  have he : (Real.log (p.val:ℝ):ℂ)*(-((σ:ℂ)+(t:ℂ)*I)) =
      -((t*Real.log p.val:ℝ):ℂ)*I + ((Real.log p.val*(-σ):ℝ):ℂ) := by
    push_cast; ring
  rw [he,Complex.exp_add,←Complex.ofReal_exp,←Real.rpow_def_of_pos hp]
  simp only [characterPrimePhase]
  ring

noncomputable def primeCutoff (X : ℝ) : Finset Nat.Primes :=
  (Icc 2 ⌊X⌋₊).subtype Nat.Prime

theorem primeCutoff_sum (f : ℕ → ℝ) (X : ℝ) :
    (∑ p ∈ primeCutoff X, f p.val) = ∑ p ∈ (Icc 2 ⌊X⌋₊).filter Nat.Prime, f p := by
  exact sum_subtype_eq_sum_filter f

theorem characterDistance_primeCutoff {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X t : ℝ) :
    PublishedInputs.primeDistanceSquared (characterArithmetic χ) X t =
      ∑ p ∈ primeCutoff X, (1-(characterPrimePhase χ t p).re)/(p.val:ℝ) := by
  unfold PublishedInputs.primeDistanceSquared
  rw [←primeCutoff_sum]
  apply sum_congr rfl
  intro p _
  rw [characterArithmetic_prime χ p.property]
  rfl


theorem characterDistance_damped_lower {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X t : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    2*(∑ p ∈ primeCutoff X, (p.val:ℝ)^(-σ)) -
      (∑' p : Nat.Primes, (p.val:ℝ)^(-σ)) -
      (primeCharacterLinearSum χ ((σ:ℂ)+(t:ℂ)*I)).re ≤
      PublishedInputs.primeDistanceSquared (characterArithmetic χ) X t := by
  have hs : 1 < ((σ:ℂ)+(t:ℂ)*I).re := by simpa using hσ
  have hb : Summable (fun p : Nat.Primes => (p.val:ℝ)^(-σ)) :=
    (Real.summable_nat_rpow.mpr (by linarith : -σ < -1)).subtype Nat.Prime
  have hlin : (∑' p : Nat.Primes, (characterPrimePhase χ t p).re*(p.val:ℝ)^(-σ)) =
      (primeCharacterLinearSum χ ((σ:ℂ)+(t:ℂ)*I)).re := by
    rw [primeCharacterLinearSum,Complex.re_tsum (primeCharacterLinearSum_summable χ hs)]
    apply tsum_congr
    intro p
    rw [characterPrimePower_eq_phase,Complex.mul_re]
    simp
  rw [characterDistance_primeCutoff]
  simp_rw [div_eq_mul_inv]
  rw [←hlin]
  apply finite_distance_lower (primeCutoff X)
    (fun p => (p.val:ℝ)⁻¹) (fun p => (p.val:ℝ)^(-σ))
    (fun p => (characterPrimePhase χ t p).re) hb
    (fun _ => by positivity)
    (fun p => (Complex.abs_re_le_norm _).trans (characterPrimePhase_norm_le χ t p))
  intro p _
  rw [←Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast p.property.one_le) (by linarith)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinFloorEndpoints.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory

lemma mellinPolynomial_consecutive (a : ℕ → ℂ) {K L N : ℕ}
    (hKL : K ≤ L) (hLN : L ≤ N) (t : ℝ) :
    mellinPolynomial (Ioc K N) a t =
      mellinPolynomial (Ioc K L) a t + mellinPolynomial (Ioc L N) a t := by
  simp only [mellinPolynomial_eq_angular]
  exact angularMellinPolynomial_consecutive a hKL hLN _

lemma norm_mellinPolynomial_interval_le (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    {K L : ℕ} (hK : 0 < K) (_hKL : K ≤ L) (t : ℝ) :
    ‖mellinPolynomial (Ioc K L) a t‖ ≤ (L - K : ℕ) / (K : ℝ) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  unfold mellinPolynomial
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _n ∈ Ioc K L, 1 / (K : ℝ) := by
      apply sum_le_sum
      intro n hn
      have hKn : K ≤ n := (mem_Ioc.mp hn).1.le
      have hnr : (0 : ℝ) < n := hKr.trans_le (by exact_mod_cast hKn)
      rw [norm_mul, norm_additivePhase, mul_one, norm_div, Complex.norm_natCast]
      exact (div_le_div_of_nonneg_right (ha n) hnr.le).trans
        (one_div_le_one_div_of_le hKr (by exact_mod_cast hKn))
    _ = _ := by simp [Nat.card_Ioc, div_eq_mul_inv]

lemma nat_floor_four_bounds {X : ℝ} (hX : 0 ≤ X) :
    4 * ⌊X⌋₊ ≤ ⌊4 * X⌋₊ ∧ ⌊4 * X⌋₊ ≤ 4 * ⌊X⌋₊ + 3 := by
  have hlo := Nat.floor_le hX
  have hhi := Nat.lt_floor_add_one X
  constructor
  · apply Nat.le_floor
    push_cast
    linarith
  · have hh : ⌊4 * X⌋₊ < 4 * ⌊X⌋₊ + 4 := by
      apply (Nat.floor_lt (by positivity : (0 : ℝ) ≤ 4 * X)).mpr
      push_cast
      linarith
    omega


theorem mellinPolynomial_real_cutoff_energy (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    {X A B : ℝ} (hX : 1 ≤ X)
    (hbound : ∀ T : ℝ, 1 ≤ T →
      (∫ t in -T..T, ‖mellinPolynomial (Ioc ⌊X⌋₊ (4 * ⌊X⌋₊)) a t‖ ^ 2) ≤ A + B * T) :
    ∀ T : ℝ, 1 ≤ T →
      (∫ t in -T..T, ‖mellinPolynomial (Ioc ⌊X⌋₊ ⌊4 * X⌋₊) a t‖ ^ 2) ≤
        2 * A + (2 * B + 3 / (⌊X⌋₊ : ℝ) ^ 2) * T := by
  let N := ⌊X⌋₊
  have hN : 0 < N := by
    change 0 < ⌊X⌋₊
    exact Nat.floor_pos.mpr hX
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hlo, hhi⟩ := nat_floor_four_bounds (show 0 ≤ X by linarith)
  have htail (t : ℝ) : ‖mellinPolynomial (Ioc (4 * N) ⌊4 * X⌋₊) a t‖ ≤ 3 / (4 * (N : ℝ)) := by
    have hh := norm_mellinPolynomial_interval_le a ha
      (show 0 < 4 * N by omega) hlo t
    have hdiff : ⌊4 * X⌋₊ - 4 * N ≤ 3 := by omega
    have hdiff' : ((⌊4 * X⌋₊ - 4 * N : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hdiff
    apply hh.trans
    push_cast
    exact div_le_div_of_nonneg_right hdiff' (by positivity)
  intro T hT
  have hpoint (t : ℝ) : ‖mellinPolynomial (Ioc N ⌊4 * X⌋₊) a t‖ ^ 2 ≤
      2 * ‖mellinPolynomial (Ioc N (4 * N)) a t‖ ^ 2 + 2 * (3 / (4 * (N : ℝ))) ^ 2 := by
    rw [mellinPolynomial_consecutive a (by omega : N ≤ 4 * N) hlo]
    have hh := norm_add_le (mellinPolynomial (Ioc N (4 * N)) a t)
      (mellinPolynomial (Ioc (4 * N) ⌊4 * X⌋₊) a t)
    have hb := htail t
    have hn := norm_nonneg (mellinPolynomial (Ioc N (4 * N)) a t)
    have ht := norm_nonneg (mellinPolynomial (Ioc (4 * N) ⌊4 * X⌋₊) a t)
    have hs := norm_nonneg (mellinPolynomial (Ioc N (4 * N)) a t +
      mellinPolynomial (Ioc (4 * N) ⌊4 * X⌋₊) a t)
    have he : 0 ≤ 3 / (4 * (N : ℝ)) := by positivity
    nlinarith [sq_nonneg (‖mellinPolynomial (Ioc N (4 * N)) a t‖ - 3 / (4 * (N : ℝ)))]
  have hI (L U : ℕ) : IntervalIntegrable
      (fun t => ‖mellinPolynomial (Ioc L U) a t‖ ^ 2) volume (-T) T :=
    ((continuous_mellinPolynomial _ _).norm.pow 2).intervalIntegrable _ _
  have hi := intervalIntegral.integral_mono (by linarith : -T ≤ T) (hI _ _)
    (((hI _ _).const_mul 2).add intervalIntegrable_const) hpoint
  rw [intervalIntegral.integral_add ((hI _ _).const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hi
  simp only [smul_eq_mul] at hi
  have herr : (T - -T) * (2 * (3 / (4 * (N : ℝ))) ^ 2) ≤ 3 / (N : ℝ) ^ 2 * T := by
    field_simp
    nlinarith
  have hb := hbound T hT
  change (∫ t in -T..T, ‖mellinPolynomial (Ioc N (4 * N)) a t‖ ^ 2) ≤ A + B * T at hb
  change (∫ t in -T..T, ‖mellinPolynomial (Ioc N ⌊4 * X⌋₊) a t‖ ^ 2) ≤ _
  nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/FractionalPowerHorizontal.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter Set MeasureTheory
open scoped Topology

theorem fractionalPower_upper_horizontal (z : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε : ℝ => fractionalPowerKernel z (-(t:ℂ)+(ε:ℂ)*Complex.I)) (𝓝[>] 0)
      (𝓝 ((t^(-z):ℝ)*Complex.exp ((-(z*Real.pi):ℝ)*Complex.I))) := by
  apply (fractionalPower_upper_cut z ht).comp
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have he : Tendsto (fun ε : ℝ => (ε:ℂ)) (𝓝[>] 0) (𝓝 (0:ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [zero_mul,add_zero] using he.mul_const Complex.I |>.const_add (-(t:ℂ))
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa only [Complex.add_im,Complex.neg_im,Complex.ofReal_im,neg_zero,
      Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,
      (add_zero),zero_add] using hε.le

theorem fractionalPower_lower_horizontal (z : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε : ℝ => fractionalPowerKernel z (-(t:ℂ)-(ε:ℂ)*Complex.I)) (𝓝[>] 0)
      (𝓝 ((t^(-z):ℝ)*Complex.exp (((z*Real.pi):ℝ)*Complex.I))) := by
  apply (fractionalPower_lower_cut z ht).comp
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have he : Tendsto (fun ε : ℝ => (ε:ℂ)) (𝓝[>] 0) (𝓝 (0:ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [zero_mul,sub_zero] using tendsto_const_nhds.sub (he.mul_const Complex.I)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa only [Complex.sub_im,Complex.neg_im,Complex.ofReal_im,neg_zero,
      Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,
      (add_zero),zero_sub,neg_lt_zero] using (show 0 < ε from hε)

theorem fractionalPower_positive (z : ℝ) {t : ℝ} (ht : 0 < t) :
    fractionalPowerKernel z (t:ℂ) = (t^(-z):ℝ) := by
  rw [fractionalPowerKernel,←Complex.ofReal_log ht.le,Real.rpow_def_of_pos ht,
    Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
  congr 1
  ring

theorem fractionalPower_continuousAt_positive (z : ℝ) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fractionalPowerKernel z) (t:ℂ) := by
  change ContinuousAt (fun w : ℂ => Complex.exp (-(z:ℂ)*Complex.log w)) (t:ℂ)
  have hl := continuousAt_clog (Complex.ofReal_mem_slitPlane.mpr ht)
  exact (continuousAt_const.mul hl).cexp

theorem integrable_abs_rpow_on_bounded_interval {z a b : ℝ} (hz : z < 1) :
    IntegrableOn (fun u : ℝ => |u|^(-z)) (Icc a b) := by
  have hm : AEStronglyMeasurable (fun u : ℝ => |u|^(-z)) volume := by
    exact (continuous_abs.measurable.pow_const (-z)).aestronglyMeasurable
  have hb : IntegrableOn (fun u : ℝ => |u|^(-z)) (Metric.ball 0 (|a|+|b|+1)) := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := z) (by simp : 1 ≤ Module.finrank ℝ ℝ)
      (by simpa using hz) _ hm
    filter_upwards with u
    simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _),one_mul]
    exact le_rfl
  apply hb.mono_set
  intro u hu
  rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
  have hua : -(|a|+|b|+1) < u := by linarith [neg_abs_le a,abs_nonneg b,hu.1]
  have hub : u < |a|+|b|+1 := by linarith [le_abs_self b,abs_nonneg a,hu.2]
  exact abs_lt.mpr ⟨hua,hub⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/FractionalCutIntegral.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter Set MeasureTheory
open scoped Topology

theorem fractionalCut_upper_integral {z η R : ℝ} (hz : 0 ≤ z) (hz1 : z < 1)
    (hη : 0 < η) (hR : 2*η < R) {F : ℂ → ℂ}
    (hF : ContinuousOn F (Metric.closedBall 0 R)) :
    Tendsto (fun ε : ℝ => ∫ t : ℝ in Ioc 0 η,
      F (-(t:ℂ)+(ε:ℂ)*Complex.I)*fractionalPowerKernel z (-(t:ℂ)+(ε:ℂ)*Complex.I))
      (𝓝[>] 0) (𝓝 (∫ t : ℝ in Ioc 0 η,
        F (-(t:ℂ))*((t^(-z):ℝ)*Complex.exp ((-(z*Real.pi):ℝ)*Complex.I)))) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn hF
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  have hpath (ε : ℝ) : Continuous (fun t : ℝ => -(t:ℂ)+(ε:ℂ)*Complex.I) := by fun_prop
  have hmap (ε : ℝ) (hε : 0 < ε) (hεη : ε < η) (t : ℝ) (ht : t ∈ Ioc 0 η) :
      -(t:ℂ)+(ε:ℂ)*Complex.I ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall,dist_zero_right]
    calc
      _ ≤ ‖-(t:ℂ)‖+‖(ε:ℂ)*Complex.I‖ := norm_add_le _ _
      _ = t+ε := by simp [abs_of_pos ht.1,abs_of_pos hε]
      _ ≤ R := by linarith [ht.2]
  have hpow : IntegrableOn (fun t : ℝ => t^(-z)) (Ioc 0 η) := by
    apply ((integrable_abs_rpow_on_bounded_interval (a := 0) (b := η) hz1).mono_set
      Ioc_subset_Icc_self).congr_fun _ measurableSet_Ioc
    intro t ht
    dsimp only
    rw [abs_of_pos ht.1]
  apply tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => B*t^(-z))
  · filter_upwards [Ioo_mem_nhdsGT hη] with ε hε
    have hFε : ContinuousOn (fun t : ℝ => F (-(t:ℂ)+(ε:ℂ)*Complex.I)) (Ioc 0 η) :=
      hF.comp' (hpath ε).continuousOn (hmap ε hε.1 hε.2)
    have hKε : ContinuousOn (fun t : ℝ => fractionalPowerKernel z (-(t:ℂ)+(ε:ℂ)*Complex.I))
        (Ioc 0 η) := by
      intro t _
      have hslit : -(t:ℂ)+(ε:ℂ)*Complex.I ∈ Complex.slitPlane := by
        right
        simpa using hε.1.ne'
      have hk : ContinuousAt (fractionalPowerKernel z) (-(t:ℂ)+(ε:ℂ)*Complex.I) := by
        change ContinuousAt (fun w : ℂ => Complex.exp (-(z:ℂ)*Complex.log w)) _
        exact (continuousAt_const.mul (continuousAt_clog hslit)).cexp
      exact (ContinuousAt.comp (f := fun t : ℝ => -(t:ℂ)+(ε:ℂ)*Complex.I)
        hk (hpath ε).continuousAt).continuousWithinAt
    exact (hFε.mul hKε).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [Ioo_mem_nhdsGT hη] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul]
    apply mul_le_mul (le_trans (hC _ (hmap ε hε.1 hε.2 t ht)) (le_max_left _ _))
      _ (norm_nonneg _) hB
    simpa only [Complex.ofReal_neg,abs_neg,abs_of_pos ht.1] using
      (fractionalPower_horizontal_bound hz (u := -t) (v := ε) (neg_ne_zero.mpr ht.1.ne'))
  · exact hpow.const_mul B
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htR : -(t:ℂ) ∈ Metric.ball 0 R := by
      simp only [Metric.mem_ball,dist_zero_right,norm_neg,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos ht.1]
      linarith [ht.2]
    have hc := hF.continuousAt (Metric.closedBall_mem_nhds_of_mem htR)
    have he : Tendsto (fun ε : ℝ => (ε:ℂ)) (𝓝[>] 0) (𝓝 (0:ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have hp : Tendsto (fun ε : ℝ => -(t:ℂ)+(ε:ℂ)*Complex.I) (𝓝[>] 0) (𝓝 (-(t:ℂ))) := by
      simpa only [zero_mul,add_zero] using he.mul_const Complex.I |>.const_add (-(t:ℂ))
    exact (hc.tendsto.comp hp).mul (fractionalPower_upper_horizontal z ht.1)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/FractionalCutJump.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter Set MeasureTheory ComplexConjugate
open scoped Topology

theorem fractionalPower_conj (z : ℝ) {w : ℂ} (hw : w.im ≠ 0) :
    conj (fractionalPowerKernel z w) = fractionalPowerKernel z (conj w) := by
  have ha : w.arg ≠ Real.pi := Complex.slitPlane_arg_ne_pi (Or.inr hw)
  rw [fractionalPowerKernel,fractionalPowerKernel,Complex.log_conj w ha,←Complex.exp_conj]
  simp only [map_mul,map_neg,Complex.conj_ofReal]

theorem fractionalCut_lower_integral {z η R : ℝ} (hz : 0 ≤ z) (hz1 : z < 1)
    (hη : 0 < η) (hR : 2*η < R) {F : ℂ → ℂ}
    (hF : ContinuousOn F (Metric.closedBall 0 R)) :
    Tendsto (fun ε : ℝ => ∫ t : ℝ in Ioc 0 η,
      F (-(t:ℂ)-(ε:ℂ)*Complex.I)*fractionalPowerKernel z (-(t:ℂ)-(ε:ℂ)*Complex.I))
      (𝓝[>] 0) (𝓝 (∫ t : ℝ in Ioc 0 η,
        F (-(t:ℂ))*((t^(-z):ℝ)*Complex.exp (((z*Real.pi):ℝ)*Complex.I)))) := by
  let G : ℂ → ℂ := fun w => conj (F (conj w))
  have hG : ContinuousOn G (Metric.closedBall 0 R) := by
    apply Complex.continuous_conj.comp_continuousOn
    apply hF.comp Complex.continuous_conj.continuousOn
    intro w hw
    simpa only [Metric.mem_closedBall,dist_zero_right,Complex.norm_conj] using hw
  have h := (Complex.continuous_conj.tendsto _).comp (fractionalCut_upper_integral hz hz1 hη hR hG)
  have hvalue : conj (∫ t : ℝ in Ioc 0 η,
      G (-(t:ℂ))*((t^(-z):ℝ)*Complex.exp ((-(z*Real.pi):ℝ)*Complex.I))) =
      ∫ t : ℝ in Ioc 0 η,
        F (-(t:ℂ))*((t^(-z):ℝ)*Complex.exp (((z*Real.pi):ℝ)*Complex.I)) := by
    rw [←integral_conj]
    apply integral_congr_ae
    filter_upwards with t
    simp only [G,map_mul,map_neg,Complex.conj_ofReal,starRingEnd_self_apply,←Complex.exp_conj,
      Complex.conj_I,Complex.ofReal_neg,neg_mul,mul_neg,neg_neg]
  rw [hvalue] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  dsimp only [Function.comp_apply]
  rw [←integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  have him : (-(t:ℂ)+(ε:ℂ)*Complex.I).im ≠ 0 := by
    simpa using (show 0 < ε from hε).ne'
  rw [map_mul,fractionalPower_conj z him]
  simp only [G,map_add,map_mul,map_neg,Complex.conj_ofReal,starRingEnd_self_apply,
    Complex.conj_I,sub_eq_add_neg,mul_neg]

theorem fractionalCut_boundary_integral_phase (z η θ : ℝ) (F : ℂ → ℂ) :
    (∫ t : ℝ in Ioc 0 η, F (-(t:ℂ))*((t^(-z):ℝ)*Complex.exp ((θ:ℂ)*Complex.I))) =
      (∫ t : ℝ in Ioc 0 η, (t^(-z):ℝ) • F (-(t:ℂ)))*Complex.exp ((θ:ℂ)*Complex.I) := by
  rw [←integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  rw [Complex.real_smul]
  ring

theorem fractionalCut_boundary_difference (z η : ℝ) (F : ℂ → ℂ) :
    (1/(2*(Real.pi:ℂ)*Complex.I)) *
      ((∫ t : ℝ in Ioc 0 η, F (-(t:ℂ))*((t^(-z):ℝ)*Complex.exp (((z*Real.pi):ℝ)*Complex.I))) -
       (∫ t : ℝ in Ioc 0 η, F (-(t:ℂ))*((t^(-z):ℝ)*Complex.exp ((-(z*Real.pi):ℝ)*Complex.I)))) =
      (Real.sin (Real.pi*z)/Real.pi) • (∫ t : ℝ in Ioc 0 η, (t^(-z):ℝ) • F (-(t:ℂ))) := by
  rw [fractionalCut_boundary_integral_phase,fractionalCut_boundary_integral_phase,←mul_sub]
  have hp : Complex.exp (((z*Real.pi):ℝ)*Complex.I) -
      Complex.exp ((-(z*Real.pi):ℝ)*Complex.I) = (2:ℂ)*Complex.I*(Real.sin (Real.pi*z):ℂ) := by
    simpa only [Real.one_rpow,Complex.ofReal_one,one_mul,mul_one] using fractionalPower_jump z 1
  rw [hp,Complex.real_smul,Complex.ofReal_div]
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem fractionalCut_jump_integral {z η R : ℝ} (hz : 0 ≤ z) (hz1 : z < 1)
    (hη : 0 < η) (hR : 2*η < R) {F : ℂ → ℂ}
    (hF : ContinuousOn F (Metric.closedBall 0 R)) :
    Tendsto (fun ε : ℝ => (1/(2*(Real.pi:ℂ)*Complex.I)) *
      ((∫ t : ℝ in Ioc 0 η, F (-(t:ℂ)-(ε:ℂ)*Complex.I)*
        fractionalPowerKernel z (-(t:ℂ)-(ε:ℂ)*Complex.I)) -
       (∫ t : ℝ in Ioc 0 η, F (-(t:ℂ)+(ε:ℂ)*Complex.I)*
        fractionalPowerKernel z (-(t:ℂ)+(ε:ℂ)*Complex.I))))
      (𝓝[>] 0) (𝓝 ((Real.sin (Real.pi*z)/Real.pi) •
        (∫ t : ℝ in Ioc 0 η, (t^(-z):ℝ) • F (-(t:ℂ))))) := by
  have h := ((fractionalCut_lower_integral hz hz1 hη hR hF).sub
    (fractionalCut_upper_integral hz hz1 hη hR hF)).const_mul (1/(2*(Real.pi:ℂ)*Complex.I))
  rwa [fractionalCut_boundary_difference] at h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/FractionalPositiveIntegral.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter Set MeasureTheory
open scoped Topology

theorem fractionalPositive_integral {z c R : ℝ} (hz : 0 ≤ z) (hz1 : z < 1)
    (hc : 0 < c) (hR : 2*c < R) {F : ℂ → ℂ}
    (hF : ContinuousOn F (Metric.closedBall 0 R)) :
    Tendsto (fun ε : ℝ => ∫ t : ℝ in Ioc 0 c,
      F ((t:ℂ)+(ε:ℂ)*Complex.I)*fractionalPowerKernel z ((t:ℂ)+(ε:ℂ)*Complex.I))
      (𝓝 0) (𝓝 (∫ t : ℝ in Ioc 0 c, F (t:ℂ)*(t^(-z):ℝ))) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn hF
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  have hpath (ε : ℝ) : Continuous (fun t : ℝ => (t:ℂ)+(ε:ℂ)*Complex.I) := by fun_prop
  have hmap (ε : ℝ) (hε : |ε| < c) (t : ℝ) (ht : t ∈ Ioc 0 c) :
      (t:ℂ)+(ε:ℂ)*Complex.I ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall,dist_zero_right]
    calc
      _ ≤ ‖(t:ℂ)‖+‖(ε:ℂ)*Complex.I‖ := norm_add_le _ _
      _ = t+|ε| := by simp [abs_of_pos ht.1]
      _ ≤ R := by linarith [ht.2]
  have hsmall : ∀ᶠ ε : ℝ in 𝓝 0, |ε| < c := by
    filter_upwards [Ioo_mem_nhds (by linarith : -c < 0) hc] with ε hε
    exact abs_lt.mpr hε
  have hpow : IntegrableOn (fun t : ℝ => t^(-z)) (Ioc 0 c) := by
    apply ((integrable_abs_rpow_on_bounded_interval (a := 0) (b := c) hz1).mono_set
      Ioc_subset_Icc_self).congr_fun _ measurableSet_Ioc
    intro t ht
    dsimp only
    rw [abs_of_pos ht.1]
  apply tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => B*t^(-z))
  · filter_upwards [hsmall] with ε hε
    have hFε : ContinuousOn (fun t : ℝ => F ((t:ℂ)+(ε:ℂ)*Complex.I)) (Ioc 0 c) :=
      hF.comp' (hpath ε).continuousOn (hmap ε hε)
    have hKε : ContinuousOn (fun t : ℝ => fractionalPowerKernel z ((t:ℂ)+(ε:ℂ)*Complex.I))
        (Ioc 0 c) := by
      intro t ht
      have hslit : (t:ℂ)+(ε:ℂ)*Complex.I ∈ Complex.slitPlane := by
        left
        simpa using ht.1
      have hk : ContinuousAt (fractionalPowerKernel z) ((t:ℂ)+(ε:ℂ)*Complex.I) := by
        change ContinuousAt (fun w : ℂ => Complex.exp (-(z:ℂ)*Complex.log w)) _
        exact (continuousAt_const.mul (continuousAt_clog hslit)).cexp
      exact (ContinuousAt.comp (f := fun t : ℝ => (t:ℂ)+(ε:ℂ)*Complex.I)
        hk (hpath ε).continuousAt).continuousWithinAt
    exact (hFε.mul hKε).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [hsmall] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul]
    apply mul_le_mul (le_trans (hC _ (hmap ε hε t ht)) (le_max_left _ _))
      _ (norm_nonneg _) hB
    simpa only [abs_of_pos ht.1] using fractionalPower_horizontal_bound hz (v := ε) ht.1.ne'
  · exact hpow.const_mul B
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htR : (t:ℂ) ∈ Metric.ball 0 R := by
      simp only [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
      linarith [ht.2]
    have hp : Tendsto (fun ε : ℝ => (t:ℂ)+(ε:ℂ)*Complex.I) (𝓝 0) (𝓝 (t:ℂ)) := by
      simpa only [Complex.ofReal_zero,zero_mul,add_zero] using
        ((Complex.continuous_ofReal.tendsto 0).mul_const Complex.I).const_add (t:ℂ)
    have hlim := ((hF.continuousAt (Metric.closedBall_mem_nhds_of_mem htR)).tendsto.comp hp).mul
      ((fractionalPower_continuousAt_positive z ht.1).tendsto.comp hp)
    rwa [fractionalPower_positive z ht.1] at hlim

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/LaplaceRemainder.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open MeasureTheory Set Filter

 theorem laplace_remainder_bound {z L C η : ℝ} (hz1 : z < 1) (hL : 0 < L)
    (hC : 0 ≤ C) (k : ℕ) (f : ℝ → ℂ)
    (hf : ∀ t ∈ Ioc 0 η, ‖f t‖ ≤ C*t^k) :
    ‖∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) • f t‖ ≤
      C*L^(z-k-1)*Real.Gamma ((k:ℝ)+1-z) := by
  have hg := (fractional_laplace_integrable hz1 hL k).const_mul C
  have hnorm (t : ℝ) (ht : t ∈ Ioc 0 η) :
      ‖(t^(-z)*Real.exp (-(L*t))) • f t‖ ≤ C*(t^((k:ℝ)-z)*Real.exp (-(L*t))) := by
    have ht0 : 0 < t := ht.1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    calc
      _ ≤ (t^(-z)*Real.exp (-(L*t)))*(C*t^k) :=
        mul_le_mul_of_nonneg_left (hf t ht) (by positivity)
      _ = _ := by
        rw [← Real.rpow_natCast,show (k:ℝ)-z = -z+k by ring,Real.rpow_add ht0]
        ring
  calc
    _ ≤ ∫ t : ℝ in Ioc 0 η, C*(t^((k:ℝ)-z)*Real.exp (-(L*t))) := by
      apply norm_integral_le_of_norm_le (IntegrableOn.mono_set hg Ioc_subset_Ioi_self)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hnorm t ht
    _ ≤ ∫ t : ℝ in Ioi 0, C*(t^((k:ℝ)-z)*Real.exp (-(L*t))) := by
      apply setIntegral_mono_set hg
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg hC (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
      · exact Eventually.of_forall (fun _ ht => Ioc_subset_Ioi_self ht)
    _ = _ := by rw [integral_const_mul,fractional_laplace_gamma hz1 hL k]; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/LaplaceIntegrability.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open MeasureTheory Set

 theorem laplace_weighted_integrable {z L C η : ℝ} (hz1 : z < 1) (hL : 0 < L)
    (k : ℕ) (f : ℝ → ℂ) (hf : AEStronglyMeasurable f (volume.restrict (Ioc 0 η)))
    (hbound : ∀ t ∈ Ioc 0 η, ‖f t‖ ≤ C*t^k) :
    IntegrableOn (fun t => (t^(-z)*Real.exp (-(L*t))) • f t) (Ioc 0 η) := by
  have hg : IntegrableOn (fun t : ℝ => C*(t^((k:ℝ)-z)*Real.exp (-(L*t)))) (Ioc 0 η) :=
    IntegrableOn.mono_set ((fractional_laplace_integrable hz1 hL k).const_mul C) Ioc_subset_Ioi_self
  have hw : Measurable (fun t : ℝ => t^(-z)*Real.exp (-(L*t))) := by fun_prop
  apply hg.mono' (hw.aestronglyMeasurable.smul hf)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 : 0 < t := ht.1
  change ‖(t^(-z)*Real.exp (-(L*t))) • f t‖ ≤ C*(t^((k:ℝ)-z)*Real.exp (-(L*t)))
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _ ≤ (t^(-z)*Real.exp (-(L*t)))*(C*t^k) :=
      mul_le_mul_of_nonneg_left (hbound t ht) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast,show (k:ℝ)-z = -z+k by ring,Real.rpow_add ht0]
      ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/LaplaceTail.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open MeasureTheory Set Filter

 theorem fractional_laplace_tail_bound {z L η : ℝ} (hz1 : z < 1) (hL : 0 < L)
    (hη : 0 ≤ η) (j : ℕ) :
    (∫ t : ℝ in Ioi η, t^((j:ℝ)-z)*Real.exp (-(L*t))) ≤
      Real.exp (-(L*η/2))*(L/2)^(z-j-1)*Real.Gamma ((j:ℝ)+1-z) := by
  have hL2 : 0 < L/2 := by linarith
  have hg := fractional_laplace_integrable hz1 hL2 j
  have hdom : IntegrableOn
      (fun t : ℝ => Real.exp (-(L*η/2))*(t^((j:ℝ)-z)*Real.exp (-((L/2)*t)))) (Ioi 0) :=
    hg.const_mul _
  have hsub : Ioi η ⊆ Ioi (0:ℝ) := fun t ht => lt_of_le_of_lt hη ht
  calc
    _ ≤ ∫ t : ℝ in Ioi η,
        Real.exp (-(L*η/2))*(t^((j:ℝ)-z)*Real.exp (-((L/2)*t))) := by
      apply integral_mono_ae (IntegrableOn.mono_set (fractional_laplace_integrable hz1 hL j) hsub)
        (IntegrableOn.mono_set hdom hsub)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htt : η < t := ht
      have ht0 : 0 < t := hη.trans_lt htt
      have he : Real.exp (-((L/2)*t)) ≤ Real.exp (-(L*η/2)) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      have hsplit : Real.exp (-(L*t)) = Real.exp (-((L/2)*t))*Real.exp (-((L/2)*t)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hsplit]
      calc
        _ = (t^((j:ℝ)-z)*Real.exp (-((L/2)*t)))*Real.exp (-((L/2)*t)) := by ring
        _ ≤ (t^((j:ℝ)-z)*Real.exp (-((L/2)*t)))*Real.exp (-(L*η/2)) :=
          mul_le_mul_of_nonneg_left he (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le)
        _ = _ := by ring
    _ ≤ ∫ t : ℝ in Ioi 0,
        Real.exp (-(L*η/2))*(t^((j:ℝ)-z)*Real.exp (-((L/2)*t))) := by
      apply setIntegral_mono_set hdom
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        positivity
      · exact Eventually.of_forall (fun _ ht => hsub ht)
    _ = _ := by rw [integral_const_mul,fractional_laplace_gamma hz1 hL2 j]; ring

end JointDickman

end OAI

end
