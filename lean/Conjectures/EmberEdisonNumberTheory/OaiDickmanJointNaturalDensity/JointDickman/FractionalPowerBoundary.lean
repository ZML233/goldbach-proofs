import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.MonotoneSumComparison
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeLogMeasure
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeProductLocalLaw
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiDickmanBrunUpperSieve.JointDickman.Arithmetic.BrunUpperSieve
import Conjectures.EmberEdisonNumberTheory.OaiDickmanMertensInputs.JointDickman.Arithmetic.MertensDischarge
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SelectedPrimeOdds
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Complex.Log

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterInputs.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def squarefreeCharacterSum {q : ℕ}
    (χ : DirichletCharacter ℂ q) (z Y : ℝ) : ℂ :=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊, (squarefreeWeight z n : ℂ) * χ (n : ZMod q)

namespace PublishedInputs


def SquarefreeCharacterEstimateInput : Prop :=
  ∀ z : ℝ, z = 1 / 4 ∨ z = 1 / 2 →
    ∀ C D : ℝ, 0 < C → 0 ≤ D → ∃ K : ℝ, 0 ≤ K ∧
      ∀ Y : ℝ, 3 ≤ Y → ∀ q : ℕ, ∀ [NeZero q],
        (q : ℝ) ≤ (Real.log Y) ^ C →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ‖squarefreeCharacterSum χ z Y‖ ≤ K * Y * (Real.log Y) ^ (-D)

end PublishedInputs

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterConvolution.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset ArithmeticFunction

noncomputable def characterTwist {q : ℕ} (χ : DirichletCharacter ℂ q)
    (f : ArithmeticFunction ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => (f n : ℂ) * χ (n : ZMod q), by simp⟩

@[simp] theorem characterTwist_apply {q : ℕ} (χ : DirichletCharacter ℂ q)
    (f : ArithmeticFunction ℝ) (n : ℕ) :
    characterTwist χ f n = (f n : ℂ) * χ (n : ZMod q) := rfl

theorem characterTwist_mul {q : ℕ} (χ : DirichletCharacter ℂ q)
    (f g : ArithmeticFunction ℝ) :
    characterTwist χ (f * g) = characterTwist χ f * characterTwist χ g := by
  ext n
  simp only [characterTwist_apply]
  rw [ArithmeticFunction.mul_apply (f := f) (g := g),
    ArithmeticFunction.mul_apply (f := characterTwist χ f) (g := characterTwist χ g),
    Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ab hab
  have hmul : ab.1 * ab.2 = n := (Nat.mem_divisorsAntidiagonal.mp hab).1
  have hχ : χ (n : ZMod q) = χ (ab.1 : ZMod q) * χ (ab.2 : ZMod q) := by
    rw [← hmul, Nat.cast_mul, map_mul]
  rw [hχ, Complex.ofReal_mul, characterTwist_apply, characterTwist_apply]
  ring

noncomputable def roughCharacterSum {q : ℕ} (χ : DirichletCharacter ℂ q)
    (E : Finset ℕ) (z Y : ℝ) : ℂ :=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊, (roughSquarefreeWeight E z n : ℂ) * χ (n : ZMod q)

noncomputable def characterConvolutionTail {q : ℕ} (χ : DirichletCharacter ℂ q)
    (E : Finset ℕ) (z : ℝ) (N V : ℕ) : ℂ :=
  ∑ v ∈ Ioc V N, (smoothCorrection E z v : ℂ) * χ (v : ZMod q) *
    squarefreeCharacterSum χ z ((N / v : ℕ) : ℝ)

theorem roughCharacterSum_split {q : ℕ} (χ : DirichletCharacter ℂ q)
    (E : Finset ℕ) (z Y : ℝ) (V : ℕ) (hV : V ≤ ⌊Y⌋₊) :
    roughCharacterSum χ E z Y =
      (∑ v ∈ Ioc 0 V, (smoothCorrection E z v : ℂ) * χ (v : ZMod q) *
        squarefreeCharacterSum χ z (Y / v)) +
      characterConvolutionTail χ E z ⌊Y⌋₊ V := by
  have hconv := congrArg (characterTwist χ) (squarefreeWeight_mul_smoothCorrection E z)
  rw [characterTwist_mul, mul_comm] at hconv
  change (∑ n ∈ Ioc 0 ⌊Y⌋₊, characterTwist χ (roughSquarefreeWeight E z) n) = _
  rw [← hconv, sum_Ioc_mul_eq_sum_sum,
    ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le V) hV, sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  congr 1
  · apply sum_congr rfl
    intro v _
    simp only [characterTwist_apply, squarefreeCharacterSum, Nat.floor_div_natCast]
  · simp only [characterConvolutionTail, squarefreeCharacterSum, Nat.floor_natCast,
      characterTwist_apply]

theorem squarefreeCharacterSum_norm_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (N : ℕ) :
    ‖squarefreeCharacterSum χ z N‖ ≤ N := by
  unfold squarefreeCharacterSum
  rw [Nat.floor_natCast]
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, ‖(squarefreeWeight z n : ℂ) * χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ioc 0 N, (1 : ℝ) := by
      apply sum_le_sum
      intro n _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ (1 : ℝ) * 1 := mul_le_mul (squarefreeWeight_abs_le_one hz hz1 n)
          (χ.norm_le_one _) (norm_nonneg _) zero_le_one
        _ = _ := by ring
    _ = _ := by simp

theorem characterConvolutionTail_rankin {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (E : Finset ℕ) {z ε : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hε : 0 ≤ ε) (N V : ℕ) (hV : 0 < V) :
    ‖characterConvolutionTail χ E z N V‖ ≤
      ((N : ℝ) / (V : ℝ) ^ ε) *
        ∑ v ∈ Ioc V N, |smoothCorrection E z v| / (v : ℝ) ^ (1 - ε) := by
  have hV' : (0 : ℝ) < V := by exact_mod_cast hV
  have htail := harmonic_tail_rankin (Ioc V N) (fun v : ℕ => (v : ℝ))
    (fun v => |smoothCorrection E z v|) hV' hε
    (fun v hv => by exact_mod_cast (mem_Ioc.mp hv).1.le)
    (fun _ _ => abs_nonneg _)
  calc
    _ ≤ (N : ℝ) * ∑ v ∈ Ioc V N, |smoothCorrection E z v| / (v : ℝ) := by
      unfold characterConvolutionTail
      rw [mul_sum]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro v hv
      have hvpos : (0 : ℝ) < v := by exact_mod_cast
        ((mem_Ioc.mp hv).1.trans_le' (Nat.zero_le V))
      have hfloor : ((N / v : ℕ) : ℝ) ≤ (N : ℝ) / v := by
        apply (le_div_iff₀ hvpos).mpr
        exact_mod_cast Nat.div_mul_le_self N v
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ |smoothCorrection E z v| * ((N / v : ℕ) : ℝ) :=
          mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _))
            (squarefreeCharacterSum_norm_le χ hz hz1 _) (norm_nonneg _) (abs_nonneg _)
        _ ≤ |smoothCorrection E z v| * ((N : ℝ) / v) :=
          mul_le_mul_of_nonneg_left hfloor (abs_nonneg _)
        _ = _ := by ring
    _ ≤ (N : ℝ) * ((∑ v ∈ Ioc V N, |smoothCorrection E z v| /
        (v : ℝ) ^ (1 - ε)) / (V : ℝ) ^ ε) :=
      mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _)
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterTruncation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

theorem smallCharacterConvolution_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (E : Finset ℕ) (z Y D : ℝ) (V : ℕ)
    {K : ℝ} (hK : 0 ≤ K) (hY : 1 < Y) (hD : 0 ≤ D)
    (hbound : ∀ v ∈ Ioc 0 V,
      ‖squarefreeCharacterSum χ z (Y / v)‖ ≤
        K * (Y / v) * (Real.log (Y / v)) ^ (-D))
    (hlog : ∀ v ∈ Ioc 0 V, Real.log Y / 2 ≤ Real.log (Y / v)) :
    ‖∑ v ∈ Ioc 0 V, (smoothCorrection E z v : ℂ) * χ (v : ZMod q) *
      squarefreeCharacterSum χ z (Y / v)‖ ≤
        K * Y * (Real.log Y / 2) ^ (-D) *
          ∑ v ∈ Ioc 0 V, |smoothCorrection E z v| / (v : ℝ) := by
  have hlogpos : 0 < Real.log Y / 2 := div_pos (Real.log_pos hY) (by norm_num)
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro v hv
  have hpow := Real.rpow_le_rpow_of_nonpos hlogpos (hlog v hv) (neg_nonpos.mpr hD)
  have hv0 : (0 : ℝ) < v := by exact_mod_cast (mem_Ioc.mp hv).1
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |smoothCorrection E z v| * (K * (Y / v) * (Real.log (Y / v)) ^ (-D)) :=
      mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _))
        (hbound v hv) (norm_nonneg _) (abs_nonneg _)
    _ ≤ |smoothCorrection E z v| * (K * (Y / v) * (Real.log Y / 2) ^ (-D)) := by
      gcongr
    _ = _ := by ring


theorem roughCharacterSum_truncated
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput) {z : ℝ}
    (hz : z = 1 / 4 ∨ z = 1 / 2) {C D : ℝ} (hC : 0 < C) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (E : Finset ℕ) (Y : ℝ) (V : ℕ),
      9 ≤ Y → (V : ℝ) ^ 2 ≤ Y → ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ (Real.log Y / 2) ^ C → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖roughCharacterSum χ E z Y‖ ≤
        K * Y * (Real.log Y / 2) ^ (-D) *
          (∑ v ∈ Ioc 0 V, |smoothCorrection E z v| / (v : ℝ)) +
        ‖characterConvolutionTail χ E z ⌊Y⌋₊ V‖ := by
  obtain ⟨K, hK, hbound⟩ := hSW z hz C D hC hD
  refine ⟨K, hK, fun E Y V hY hV q _ hq χ hχ => ?_⟩
  obtain ⟨hVN, hsize⟩ := square_root_truncation_conditions hY hV
  have hY1 : 1 < Y := by linarith
  have hsmall := smallCharacterConvolution_bound χ E z Y D V hK hY1 hD
    (fun v hv => hbound (Y / v) (hsize v hv).1 q
      (hq.trans (Real.rpow_le_rpow (by positivity [Real.log_pos hY1])
        (hsize v hv).2 hC.le)) χ hχ)
    (fun v hv => (hsize v hv).2)
  rw [roughCharacterSum_split χ E z Y V hVN]
  exact (norm_add_le _ _).trans (add_le_add hsmall (le_refl _))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MovingCharacterBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset Filter
open scoped Topology

theorem roughTruncation_rankin_full {Y : ℝ} {P : ℕ}
    (hY : 0 < Y) (hL : 16 ≤ Real.log Y) (hP : 0 < Real.log P) :
    1 / (roughTruncation Y : ℝ) ^ (1 / Real.log P) ≤
      Real.exp (-(Real.log Y / (8 * Real.log P))) := by
  obtain ⟨hV, _, hlogV⟩ := roughTruncation_bounds hY hL
  have hV0 : (0 : ℝ) < roughTruncation Y := by exact_mod_cast hV
  rw [Real.rpow_def_of_pos hV0, one_div, ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right hlogV
    (show 0 ≤ 1 / Real.log P by positivity)
  have hpos : 0 ≤ Real.log Y / (8 * Real.log P) := by positivity
  have heq : (Real.log Y / 4) * (1 / Real.log P) =
      2 * (Real.log Y / (8 * Real.log P)) := by ring
  rw [heq] at h
  linarith


theorem roughCharacterSum_exponential
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {z : ℝ}
    (hz : z = 1 / 4 ∨ z = 1 / 2) {D : ℝ} (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : ℕ) (Y : ℝ),
      2 ≤ P → 1 ≤ Real.log P → 9 ≤ Y → 16 ≤ Real.log Y →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log Y / 2) ^ (200 : ℝ) →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖roughCharacterSum χ (Nat.primesLE P) z Y‖ ≤
        Y * K * ((Real.log Y) ^ (-D) * (Real.log P) ^ (Real.exp 1 + 1) +
          (Real.log P) ^ (Real.exp 1) * Real.exp (-(Real.log Y / (8 * Real.log P)))) := by
  obtain ⟨C, hC, hbound⟩ := roughCharacterSum_truncated hSW hz (by norm_num : (0 : ℝ) < 200) hD
  obtain ⟨A, hA, hmom⟩ := smoothCorrection_log_moments_bound hM
  obtain ⟨A', hA', hshift⟩ := smoothCorrection_shifted_bound hM
  let K := C * A * (2 : ℝ) ^ D + A'
  have hz0 : 0 ≤ z := by rcases hz with rfl | rfl <;> norm_num
  have hzh : z ≤ 1 / 2 := by rcases hz with rfl | rfl <;> norm_num
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K, hK, fun P Y hP hlogP hY hL q _ hq χ hχ => ?_⟩
  have hY0 : 0 < Y := by linarith
  have hLP : 0 < Real.log P := by linarith
  have hLY : 0 < Real.log Y := by linarith
  obtain ⟨hV, hV2, _⟩ := roughTruncation_bounds hY0 hL
  have hmain := hbound (Nat.primesLE P) Y (roughTruncation Y) hY hV2 q hq χ hχ
  have habs : (∑ v ∈ Ioc 0 (roughTruncation Y),
      |smoothCorrection (Nat.primesLE P) z v| / (v : ℝ)) ≤ A * (Real.log P) ^ (Real.exp 1) := by
    simpa using hmom P (Ioc 0 (roughTruncation Y)) z 0 hP hlogP hz0 hzh
  have htail : ‖characterConvolutionTail χ (Nat.primesLE P) z ⌊Y⌋₊ (roughTruncation Y)‖ ≤
      Y * A' * (Real.log P) ^ (Real.exp 1) * Real.exp (-(Real.log Y / (8 * Real.log P))) := by
    have ht := characterConvolutionTail_rankin χ (Nat.primesLE P) hz0 (by linarith)
      (by positivity : 0 ≤ 1 / Real.log P) ⌊Y⌋₊ (roughTruncation Y) hV
    calc
      _ ≤ ((⌊Y⌋₊ : ℝ) / (roughTruncation Y : ℝ) ^ (1 / Real.log P)) *
          (A' * (Real.log P) ^ (Real.exp 1)) :=
        ht.trans (mul_le_mul_of_nonneg_left
          (hshift P (Ioc (roughTruncation Y) ⌊Y⌋₊) z hP hlogP hz0 hzh) (by positivity))
      _ ≤ (Y / (roughTruncation Y : ℝ) ^ (1 / Real.log P)) *
          (A' * (Real.log P) ^ (Real.exp 1)) := by
        gcongr
        exact Nat.floor_le hY0.le
      _ = Y * (A' * (Real.log P) ^ (Real.exp 1)) *
          (1 / (roughTruncation Y : ℝ) ^ (1 / Real.log P)) := by ring
      _ ≤ Y * (A' * (Real.log P) ^ (Real.exp 1)) *
          Real.exp (-(Real.log Y / (8 * Real.log P))) :=
        mul_le_mul_of_nonneg_left (roughTruncation_rankin_full hY0 hL hLP) (by positivity)
      _ = _ := by ring
  have hfactor : (Real.log Y / 2) ^ (-D) = (2 : ℝ) ^ D * (Real.log Y) ^ (-D) := by
    rw [Real.div_rpow hLY.le (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
    ring
  have hlogpow : (Real.log P) ^ (Real.exp 1) ≤ (Real.log P) ^ (Real.exp 1 + 1) :=
    Real.rpow_le_rpow_of_exponent_le hlogP (by linarith)
  have hK1 : C * A * (2 : ℝ) ^ D ≤ K := by dsimp [K]; linarith
  have hK2 : A' ≤ K := by
    dsimp [K]
    have hpos : 0 ≤ C * A * (2 : ℝ) ^ D := by positivity
    linarith
  calc
    _ ≤ C * Y * (Real.log Y / 2) ^ (-D) * (A * (Real.log P) ^ (Real.exp 1)) +
        Y * A' * (Real.log P) ^ (Real.exp 1) * Real.exp (-(Real.log Y / (8 * Real.log P))) :=
      hmain.trans (add_le_add (mul_le_mul_of_nonneg_left habs (by positivity)) htail)
    _ = Y * (C * A * (2 : ℝ) ^ D) * (Real.log Y) ^ (-D) * (Real.log P) ^ (Real.exp 1) +
        Y * A' * (Real.log P) ^ (Real.exp 1) * Real.exp (-(Real.log Y / (8 * Real.log P))) := by
      rw [hfactor]
      ring
    _ ≤ Y * K * (Real.log Y) ^ (-D) * (Real.log P) ^ (Real.exp 1 + 1) +
        Y * K * (Real.log P) ^ (Real.exp 1) * Real.exp (-(Real.log Y / (8 * Real.log P))) := by
      apply add_le_add
      · exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hK1 hY0.le) (by positivity)) hlogpow (by positivity) (by positivity)
      · gcongr
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterAuxiliaryBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset Filter
open scoped Topology

theorem auxiliary_modulus_bound : ∀ᶠ B : ℕ in atTop,
    ∀ L : ℝ, (B : ℝ) ^ (89 / 100 : ℝ) ≤ L →
      (B : ℝ) ^ (100 : ℝ) ≤ (L / 2) ^ (200 : ℝ) := by
  have hlarge : ∀ᶠ B : ℕ in atTop, (2 : ℝ) ≤ (B : ℝ) ^ (39 / 100 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 39 / 100)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  filter_upwards [hlarge, eventually_gt_atTop 0] with B hlargeB hB
  intro L hL
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hpow : (B : ℝ) ^ (1 / 2 : ℝ) ≤ L / 2 := by
    have heq : (B : ℝ) ^ (89 / 100 : ℝ) =
        (B : ℝ) ^ (1 / 2 : ℝ) * (B : ℝ) ^ (39 / 100 : ℝ) := by
      rw [← Real.rpow_add hB0]
      norm_num
    rw [heq] at hL
    nlinarith [Real.rpow_pos_of_pos hB0 (1 / 2 : ℝ)]
  calc
    _ = ((B : ℝ) ^ (1 / 2 : ℝ)) ^ (200 : ℝ) := by
      rw [← Real.rpow_mul hB0.le]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) hpow (by norm_num)


theorem moving_rough_character_bound
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {z D : ℝ}
    (hz : z = 1 / 4 ∨ z = 1 / 2) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ B : ℕ in atTop, ∀ Y : ℝ,
      (B : ℝ) ^ (89 / 100 : ℝ) ≤ Real.log Y → 9 ≤ Y →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (B : ℝ) ^ (100 : ℝ) →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖roughCharacterSum χ (Nat.primesLE (auxiliaryCutoff B)) z Y‖ ≤
        K * Y * (B : ℝ) ^ (-D) := by
  let E : ℝ := 2 * (D + 1)
  have hE : 0 ≤ E := by dsimp [E]; linarith
  obtain ⟨K, hK, hbound⟩ := roughCharacterSum_exponential hSW hM hz hE
  refine ⟨K, hK, ?_⟩
  have hgap : D + (89 / 100 : ℝ) * ((2 - E) - 2 - (0 : ℕ)) < 0 := by
    dsimp [E]
    norm_num
    linarith
  have hlim := (roughErrorEnvelope_tendsto hgap).comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ B : ℕ in atTop,
      (B : ℝ) ^ D * roughErrorEnvelope (2 - E) 0 B ≤ 1 :=
    hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  have hlarge : ∀ᶠ B : ℕ in atTop, (16 : ℝ) ≤ (B : ℝ) ^ (89 / 100 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 89 / 100)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 16)
  have hP : ∀ᶠ B : ℕ in atTop, 2 ≤ auxiliaryCutoff B :=
    auxiliaryCutoff_tendsto.eventually (eventually_ge_atTop 2)
  have hlog : ∀ᶠ B : ℕ in atTop, 1 ≤ Real.log (auxiliaryCutoff B) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp auxiliaryCutoff_tendsto)).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hsmall, hlarge, hP, hlog, auxiliary_modulus_bound,
    eventually_gt_atTop 1] with B hs hl hp hlogP hmod hB
  intro Y hY hY9 q _ hq χ hχ
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (lt_trans Nat.zero_lt_one hB)
  have henv : roughErrorEnvelope (2 - E) 0 B ≤ (B : ℝ) ^ (-D) := by
    rw [Real.rpow_neg hB0.le, ← one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hB0 D)).mpr (by simpa [mul_comm] using hs)
  have hpoint : (Real.log Y) ^ (-E) *
      (Real.log (auxiliaryCutoff B)) ^ (Real.exp 1 + 1) +
      (Real.log (auxiliaryCutoff B)) ^ (Real.exp 1) *
        Real.exp (-(Real.log Y / (8 * Real.log (auxiliaryCutoff B)))) ≤
      roughErrorEnvelope (2 - E) 0 B := by
    have h := rough_error_at_auxiliaryCutoff (H := 0) (z := 2 - E) hB
      (by dsimp [E]; linarith) hY
    simp only [Nat.cast_zero, sub_zero, Nat.reduceAdd, Nat.cast_one, add_zero] at h
    rw [show 2 - E - 2 = -E by ring] at h
    exact h
  calc
    _ ≤ Y * K * ((Real.log Y) ^ (-E) *
        (Real.log (auxiliaryCutoff B)) ^ (Real.exp 1 + 1) +
        (Real.log (auxiliaryCutoff B)) ^ (Real.exp 1) *
          Real.exp (-(Real.log Y / (8 * Real.log (auxiliaryCutoff B))))) :=
      hbound (auxiliaryCutoff B) Y hp hlogP hY9 (hl.trans hY) q
        (hq.trans (hmod (Real.log Y) hY)) χ hχ
    _ ≤ Y * K * roughErrorEnvelope (2 - E) 0 B :=
      mul_le_mul_of_nonneg_left hpoint (by positivity)
    _ ≤ Y * K * (B : ℝ) ^ (-D) := mul_le_mul_of_nonneg_left henv (by positivity)
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterResidues.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def progressionSum {q : ℕ} (S : Finset ℕ) (w : ℕ → ℝ)
    (r : ZMod q) : ℝ := ∑ n ∈ S, if (n : ZMod q) = r then w n else 0

open Classical in
theorem progressionSum_characters {q : ℕ} [NeZero q]
    (S : Finset ℕ) (w : ℕ → ℝ) (r : (ZMod q)ˣ) :
    (q.totient : ℂ) * (progressionSum S w (r : ZMod q) : ℂ) =
      ∑ χ : DirichletCharacter ℂ q, χ (r⁻¹ : (ZMod q)ˣ) *
        ∑ n ∈ S, (w n : ℂ) * χ (n : ZMod q) := by
  rw [progressionSum, Complex.ofReal_sum, mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  calc
    _ = (w n : ℂ) * (if (r : ZMod q) = (n : ZMod q) then (q.totient : ℂ) else 0) := by
      split_ifs <;> simp_all
      ring
    _ = (w n : ℂ) * ∑ χ : DirichletCharacter ℂ q,
        χ (r⁻¹ : (ZMod q)ˣ) * χ (n : ZMod q) := by
      rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ r.isUnit, ZMod.inv_coe_unit]
    _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro χ _; ring

open Classical in

theorem progressionSum_error_le {q : ℕ} [NeZero q]
    (S : Finset ℕ) (w : ℕ → ℝ) (r : (ZMod q)ˣ) {E : ℝ} (hE : 0 ≤ E)
    (hunit : ∀ n ∈ S, w n ≠ 0 → IsUnit (n : ZMod q))
    (hbound : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ n ∈ S, (w n : ℂ) * χ (n : ZMod q)‖ ≤ E) :
    |progressionSum S w (r : ZMod q) - (∑ n ∈ S, w n) / (q.totient : ℝ)| ≤ E := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q))
  have hprincipal : (∑ n ∈ S, (w n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q)) =
      (∑ n ∈ S, w n : ℝ) := by
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro n hn
    by_cases hw : w n = 0
    · simp [hw]
    · rw [MulChar.one_apply (hunit n hn hw), mul_one]
  have hid : (q.totient : ℂ) *
      ((progressionSum S w (r : ZMod q) : ℂ) - (∑ n ∈ S, w n : ℝ) / (q.totient : ℂ)) =
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        χ (r⁻¹ : (ZMod q)ˣ) * ∑ n ∈ S, (w n : ℂ) * χ (n : ZMod q) := by
    have hφ0 : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
    rw [mul_sub, mul_div_cancel₀ _ hφ0, progressionSum_characters]
    rw [← sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ q)), hprincipal,
      MulChar.one_apply_coe, one_mul, add_sub_cancel_right]
  have hsum : ‖∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
      χ (r⁻¹ : (ZMod q)ˣ) * ∑ n ∈ S, (w n : ℂ) * χ (n : ZMod q)‖ ≤
      (q.totient : ℝ) * E := by
    calc
      _ ≤ ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
          ‖χ (r⁻¹ : (ZMod q)ˣ) * ∑ n ∈ S, (w n : ℂ) * χ (n : ZMod q)‖ := norm_sum_le _ _
      _ ≤ ∑ _χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, E := by
        apply sum_le_sum
        intro χ hχ
        rw [norm_mul, χ.unit_norm_eq_one, one_mul]
        exact hbound χ (ne_of_mem_erase hχ)
      _ ≤ ∑ _χ : DirichletCharacter ℂ q, E :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => hE)
      _ = _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  rw [← hid, norm_mul, Complex.norm_natCast] at hsum
  have heq : ‖(progressionSum S w (r : ZMod q) : ℂ) - (∑ n ∈ S, w n : ℝ) / (q.totient : ℂ)‖ =
      |progressionSum S w (r : ZMod q) - (∑ n ∈ S, w n) / (q.totient : ℝ)| := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  rw [heq] at hsum
  exact (mul_le_mul_iff_right₀ hφ).mp hsum

theorem roughSquarefreeWeight_coprime {P q n : ℕ} (hq : q ≠ 0) (hqP : q ≤ P)
    (z : ℝ) (hn : roughSquarefreeWeight (Nat.primesLE P) z n ≠ 0) : n.Coprime q := by
  have hn0 : n ≠ 0 := by intro h; subst n; simp at hn
  have hd : Disjoint n.primeFactors (Nat.primesLE P) := by
    by_contra h
    simp [roughSquarefreeWeight, h] at hn
  by_contra h
  obtain ⟨p, hp, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact disjoint_left.mp hd (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩)
    (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hpq).trans hqP, hp⟩)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/LogPhaseScale.lean
Apache License 2.0.
-/

namespace OAI
noncomputable section

namespace JointDickman


theorem logarithmic_phase_order {U Z B : ℝ} (hU : 1 < U) (_hB : 1/2 ≤ B)
    (hlower : U ^ (1/2:ℝ) ≤ |Z|) (hupper : |Z| ≤ U ^ B) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Nat.ceil B + 1 ∧
      U ^ (-(3 : ℝ) / 2) ≤ |Z| * U ^ (-((k : ℝ) + 1)) ∧
      |Z| * U ^ (-((k : ℝ) + 1)) ≤ U ^ (-(1 : ℝ) / 2) := by
  have hU0 : 0 < U := by linarith
  have hlogU : 0 < Real.log U := Real.log_pos hU
  have hZ0 : 0 < |Z| := (Real.rpow_pos_of_pos hU0 (1/2:ℝ)).trans_le hlower
  let a : ℝ := Real.log |Z| / Real.log U
  have ha4 : 1/2 ≤ a := by
    apply (le_div_iff₀ hlogU).2
    have h := Real.log_le_log (Real.rpow_pos_of_pos hU0 (1/2:ℝ)) hlower
    simpa only [Real.log_rpow hU0] using h
  have haB : a ≤ B := by
    apply (div_le_iff₀ hlogU).2
    have h := Real.log_le_log hZ0 hupper
    rwa [Real.log_rpow hU0] at h
  let k : ℕ := Nat.floor (a + 1 / 2)
  have ha0 : 0 ≤ a + 1 / 2 := by linarith
  have hklo : (k : ℝ) ≤ a + 1 / 2 := Nat.floor_le ha0
  have hkhi : a + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk4 : 1 ≤ k := (Nat.le_floor_iff ha0).2 (by norm_num; linarith)
  have hkB : k ≤ Nat.ceil B + 1 := by
    have hceil := Nat.le_ceil B
    have h : (k : ℝ) ≤ (Nat.ceil B : ℝ) + 1 := by linarith
    exact_mod_cast h
  have hZa : |Z| = U ^ a := by
    rw [Real.rpow_def_of_pos hU0]
    have heq : Real.log U * a = Real.log |Z| := by
      dsimp [a]
      field_simp
    rw [heq, Real.exp_log hZ0]
  refine ⟨k, hk4, hkB, ?_, ?_⟩ <;>
    rw [hZa, ← Real.rpow_add hU0]
  · exact Real.rpow_le_rpow_of_exponent_le hU.le (by linarith)
  · exact Real.rpow_le_rpow_of_exponent_le hU.le (by linarith)

theorem logarithmic_shift_product {U : ℝ} (hU : 1 < U) {k : ℕ} (hk : 1 ≤ k)
    (hs : List ℝ) (hlen : hs.length ≤ k)
    (hhs : ∀ h ∈ hs, 1 ≤ h ∧ h ≤ U ^ (1 / (10 * (k : ℝ)))) :
    1 ≤ hs.prod ∧ hs.prod ≤ U ^ ((1 : ℝ) / 10) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hU0 : 0 < U := by linarith
  refine ⟨List.one_le_prod (fun h hh => (hhs h hh).1), ?_⟩
  have hp : hs.prod ≤ (U ^ (1 / (10 * (k : ℝ)))) ^ hs.length := by
    have h := List.prod_map_le_prod_map₀ (s := hs) (fun x : ℝ => x)
      (fun _ => U ^ (1 / (10 * (k : ℝ))))
      (fun h hh => le_trans (by norm_num) (hhs h hh).1)
      (fun h hh => (hhs h hh).2)
    simpa [List.map_const, List.prod_replicate] using h
  rw [← Real.rpow_mul_natCast hU0.le] at hp
  apply hp.trans
  apply Real.rpow_le_rpow_of_exponent_le hU.le
  have hlenR : (hs.length : ℝ) ≤ k := by exact_mod_cast hlen
  calc
    1 / (10 * (k : ℝ)) * (hs.length : ℝ) = (hs.length : ℝ) / (10 * (k : ℝ)) := by ring
    _ ≤ 1 / 10 := (div_le_iff₀ (by positivity)).2 (by nlinarith)

theorem logarithmic_phase_shift_scale {U Z : ℝ} (hU : 1 < U) {k : ℕ} (hk : 1 ≤ k)
    (hlower : U ^ (-(3 : ℝ) / 2) ≤ |Z| * U ^ (-((k : ℝ) + 1)))
    (hupper : |Z| * U ^ (-((k : ℝ) + 1)) ≤ U ^ (-(1 : ℝ) / 2))
    (hs : List ℝ) (hlen : hs.length ≤ k)
    (hhs : ∀ h ∈ hs, 1 ≤ h ∧ h ≤ U ^ (1 / (10 * (k : ℝ)))) :
    U ^ (-(3 : ℝ) / 2) ≤ |Z| * U ^ (-((k : ℝ) + 1)) * hs.prod ∧
    |Z| * U ^ (-((k : ℝ) + 1)) * hs.prod ≤ U ^ (-(2 : ℝ) / 5) := by
  have hU0 : 0 < U := by linarith
  obtain ⟨hplo, hphi⟩ := logarithmic_shift_product hU hk hs hlen hhs
  have hbase0 : 0 ≤ |Z| * U ^ (-((k : ℝ) + 1)) := by positivity
  constructor
  · exact hlower.trans (le_mul_of_one_le_right hbase0 hplo)
  · calc
      |Z| * U ^ (-((k : ℝ) + 1)) * hs.prod ≤
          U ^ (-(1 : ℝ) / 2) * U ^ ((1 : ℝ) / 10) :=
        mul_le_mul hupper hphi (by linarith) (by positivity)
      _ = U ^ (-(2 : ℝ) / 5) := by rw [← Real.rpow_add hU0]; norm_num

end JointDickman

end

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/LogPhaseTerminalBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

theorem logarithmic_terminal_error_bound {U a b Λ : ℝ} (hU : 1 ≤ U)
    (ha : 0 < a) (hb : 0 ≤ b)
    (hlower : a * U ^ (-(3 : ℝ) / 2) ≤ Λ)
    (hupper : Λ ≤ b * U ^ (-(2 : ℝ) / 5)) :
    U * Λ ^ ((1 : ℝ) / 2) + Λ ^ (-(1 : ℝ) / 2) + 1 ≤
      (b ^ ((1 : ℝ) / 2) + a ^ (-(1 : ℝ) / 2) + 1) * U ^ ((4 : ℝ) / 5) := by
  have hU0 : 0 < U := by linarith
  have hΛ : 0 < Λ := (mul_pos ha (Real.rpow_pos_of_pos hU0 _)).trans_le hlower
  have hroot := Real.rpow_le_rpow hΛ.le hupper (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [Real.mul_rpow hb (by positivity), ← Real.rpow_mul hU0.le] at hroot
  norm_num at hroot
  have hfirst : U * Λ ^ ((1 : ℝ) / 2) ≤ b ^ ((1 : ℝ) / 2) * U ^ ((4 : ℝ) / 5) := by
    calc
      U * Λ ^ ((1 : ℝ) / 2) ≤ U * (b ^ ((1 : ℝ) / 2) * U ^ (-(1 : ℝ) / 5)) :=
        mul_le_mul_of_nonneg_left (by simpa only [neg_div] using hroot) hU0.le
      _ = b ^ ((1 : ℝ) / 2) * U ^ ((4 : ℝ) / 5) := by
        rw [mul_left_comm]
        congr 1
        calc
          U * U ^ (-(1 : ℝ) / 5) = U ^ (1 : ℝ) * U ^ (-(1 : ℝ) / 5) := by rw [Real.rpow_one]
          _ = U ^ ((1 : ℝ) + -(1 : ℝ) / 5) := (Real.rpow_add hU0 _ _).symm
          _ = U ^ ((4 : ℝ) / 5) := by norm_num
  have hinv := Real.rpow_le_rpow_of_nonpos
    (mul_pos ha (Real.rpow_pos_of_pos hU0 _)) hlower
    (by norm_num : (-(1 : ℝ) / 2) ≤ 0)
  rw [Real.mul_rpow ha.le (by positivity), ← Real.rpow_mul hU0.le] at hinv
  norm_num at hinv
  have hsecond : Λ ^ (-(1 : ℝ) / 2) ≤ a ^ (-(1 : ℝ) / 2) * U ^ ((4 : ℝ) / 5) := by
    simpa only [neg_div] using hinv.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hU (by norm_num : (3 : ℝ) / 4 ≤ 4 / 5)) (by positivity))
  have hone : 1 ≤ U ^ ((4 : ℝ) / 5) := Real.one_le_rpow hU (by norm_num)
  nlinarith

theorem logarithmic_terminal_sqrt_budget {U a lam T : ℝ} (hU : 1 ≤ U)
    (ha : 0 < a) (hT : T ≤ 3 * U)
    (hlower : a * U ^ (-(3 : ℝ) / 2) ≤ lam)
    (hupper : lam ≤ a * U ^ (-(2 : ℝ) / 5)) :
    T * Real.sqrt lam + 1 / Real.sqrt lam ≤
      3 * (a ^ ((1 : ℝ) / 2) + a ^ (-(1 : ℝ) / 2) + 1) * U ^ ((4 : ℝ) / 5) := by
  have hlam : 0 < lam := (mul_pos ha (Real.rpow_pos_of_pos (by linarith) _)).trans_le hlower
  have h := logarithmic_terminal_error_bound hU ha ha.le hlower hupper
  have hinv : lam ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt lam := by
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring,
      Real.rpow_neg hlam.le, ← Real.sqrt_eq_rpow, one_div]
  rw [← Real.sqrt_eq_rpow, hinv] at h
  have hs := mul_le_mul_of_nonneg_right hT (Real.sqrt_nonneg lam)
  have hi : 0 ≤ 1 / Real.sqrt lam := by positivity
  nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinPrimeSieve.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset
open scoped Classical

lemma sieve_level_card_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Z : ℕ) :
    (P.powerset.filter (fun D => (∏ p ∈ D, p) ≤ Z)).card ≤ Z+1 := by
  rw [← card_range (Z+1)]
  apply card_le_card_of_injOn (fun D => ∏ p ∈ D, p)
  · intro D hD
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hD).2)
  · intro D hD E hE hDE
    exact primeProduct_injective hP (mem_powerset.mp (mem_filter.mp hD).1)
      (mem_powerset.mp (mem_filter.mp hE).1) hDE

noncomputable def primeDivisorEvents (P : Finset ℕ) (n : ℕ) : Finset ℕ :=
  P.filter (fun p => p ∣ n)

lemma primeDivisorEvents_prime {P : Finset ℕ} {Z n : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ Z) (hn : n.Prime) (hZn : Z < n) :
    primeDivisorEvents P n = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hpP, hpn⟩ := mem_filter.mp hp
  have he := (Nat.prime_dvd_prime_iff_eq (hP p hpP).1 hn).mp hpn
  have := (hP p hpP).2
  omega


theorem prime_weighted_sieve : ∃ C : ℝ, 0 < C ∧
    ∀ (K Z : ℕ) (P Q : Finset ℕ) (w : ℕ → ℝ) (M R : ℝ),
      2 ≤ Z → 0 ≤ M → 0 ≤ R →
      (∀ p ∈ P, p.Prime ∧ p ≤ Z) →
      Q ⊆ Icc 1 K → (∀ q ∈ Q, q.Prime ∧ Z < q) →
      (∀ n ∈ Icc 1 K, 0 ≤ w n) →
      (∀ D ∈ P.powerset.filter (fun D => (∏ p ∈ D, p) ≤ Z),
        |sieveRemainder (fun n : Icc 1 K => primeDivisorEvents P n)
          (fun n => w n) M (fun p => 1/(p : ℝ)) D| ≤ R) →
      (∑ q ∈ Q, w q) ≤ C*M*(∏ p ∈ P, (1-1/(p : ℝ))) + (Z+1:ℕ)*R := by
  obtain ⟨A, hA, hdim⟩ := sieveDimension_of_reciprocal_bound primeReciprocalMertensInput
    (k := 1) (by norm_num)
  obtain ⟨C, hC, hbound⟩ := fordUpperSieveInput 2 A (by norm_num) hA
  refine ⟨C, hC, ?_⟩
  intro K Z P Q w M R hZ hM hR hP hQ hQprime hw herr
  have hg : ∀ p ∈ P, 0 ≤ 1/(p : ℝ) ∧ 1/(p : ℝ) ≤ 1/2 ∧
      1/(p : ℝ) ≤ 1/(p : ℝ) := by
    intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (hP p hp).1.two_le
    exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hp2, le_rfl⟩
  have hs := hbound (Icc 1 K) P (fun n => primeDivisorEvents P n)
    (fun n => w n) M Z (fun p => 1/(p : ℝ)) (by exact_mod_cast hZ) hM
    (fun n => hw n n.property)
    (fun p hp => ⟨(hP p hp).1, by exact_mod_cast (hP p hp).2⟩)
    (fun p hp => ⟨(hg p hp).1, lt_of_le_of_lt (hg p hp).2.1 (by norm_num)⟩)
    (by simpa only [mul_one] using hdim P _ Z (fun p hp => (hP p hp).1) hg)
  simp only [Nat.cast_le] at hs
  have havoid (q : ℕ) (hq : q ∈ Q) : avoidsSelected P (primeDivisorEvents P q) = 1 := by
    rw [primeDivisorEvents_prime hP (hQprime q hq).1 (hQprime q hq).2]
    simp [avoidsSelected]
  have hleft : (∑ q ∈ Q, w q) ≤
      ∑ n : Icc 1 K, w n*avoidsSelected P (primeDivisorEvents P n) := by
    rw [(Icc 1 K).sum_coe_sort (fun n : ℕ => w n*avoidsSelected P (primeDivisorEvents P n))]
    calc
      _ = ∑ q ∈ Q, w q*avoidsSelected P (primeDivisorEvents P q) := by
        apply sum_congr rfl
        intro q hq
        rw [havoid q hq, mul_one]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hQ (by
        intro n hn _
        exact mul_nonneg (hw n hn) (by unfold avoidsSelected; split_ifs <;> norm_num))
  apply hleft.trans (hs.trans _)
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _D ∈ P.powerset.filter (fun D => (∏ p ∈ D, p) ≤ Z), R :=
      sum_le_sum herr
    _ = ((P.powerset.filter (fun D => (∏ p ∈ D, p) ≤ Z)).card : ℝ)*R := by simp
    _ ≤ _ := by
      have hh : ((P.powerset.filter (fun D => (∏ p ∈ D, p) ≤ Z)).card : ℝ) ≤ (Z+1 : ℕ) := by
        exact_mod_cast sieve_level_card_le P (fun p hp => (hP p hp).1) Z
      exact mul_le_mul_of_nonneg_right hh hR

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterDistanceInput.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Classical

noncomputable def characterArithmetic {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else χ (n : ZMod q),by simp⟩

theorem characterArithmetic_prime {q p : ℕ} (χ : DirichletCharacter ℂ q) (hp : p.Prime) :
    characterArithmetic χ p = χ (p : ZMod q) := by
  simp only [characterArithmetic,ArithmeticFunction.coe_mk,hp.ne_zero,ite_false]

theorem characterArithmetic_norm_le_one {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ℕ) : ‖characterArithmetic χ n‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · simpa only [characterArithmetic,ArithmeticFunction.coe_mk,hn,ite_false] using χ.norm_le_one (n : ZMod q)

theorem characterArithmetic_multiplicative {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (characterArithmetic χ).IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨?_,?_⟩
  · simp [characterArithmetic]
  · intro m n hm hn _
    simp only [characterArithmetic,ArithmeticFunction.coe_mk,hm,hn,mul_ne_zero hm hn,
      ite_false,Nat.cast_mul,map_mul]

namespace PublishedInputs

def CharacterDistanceInput : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∃ C : ℝ, ∀ X : ℝ, 10 ≤ X → (q : ℝ) ≤ X → ∀ t : ℝ, |t| ≤ X →
      Real.log (Real.log X)/4-C ≤ primeDistanceSquared (characterArithmetic χ) X t

end PublishedInputs
open Filter PublishedInputs
open scoped Topology

def CharacterDistanceDivergence : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ R : ℝ, ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, |t| ≤ X →
      R ≤ primeDistanceSquared (characterArithmetic χ) X t

theorem characterDistanceDivergence_of_published (hKMT : CharacterDistanceInput) :
    CharacterDistanceDivergence := by
  intro q _ χ hχ R
  obtain ⟨C,hC⟩ := hKMT q χ hχ
  have hlog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (10:ℝ),eventually_ge_atTop (q:ℝ),
    hlog.eventually_ge_atTop (4*(R+C))] with X hX hq hlarge
  intro t ht
  have hh := hC X hX hq t ht
  dsimp only [Function.comp_def] at hlarge
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeDirichletSeries.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset ArithmeticFunction

 theorem squarefreeLeadingConstant_pos {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    0 < squarefreeLeadingConstant z := by
  unfold squarefreeLeadingConstant
  apply div_pos _ (Real.Gamma_pos_of_pos hz)
  change 0 < ∏' p : {p : ℕ // p.Prime}, squarefreeEulerFactor z p
  rw [← squarefreeEulerProduct_eq]
  exact squarefreeEulerProduct_pos hz.le hz1

noncomputable def squarefreeDirichletSummand (z : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  (squarefreeWeight z n : ℂ)*(n:ℂ)^(-s)

 theorem squarefreeDirichletSummand_term (z : ℝ) (s : ℂ) (n : ℕ) :
    squarefreeDirichletSummand z s n = LSeries.term (fun n => (squarefreeWeight z n : ℂ)) s n := by
  rw [LSeries.term_def₀ (by simp : (squarefreeWeight z 0 : ℂ) = 0)]
  rfl

 theorem squarefreeDirichletSummand_zero (z : ℝ) (s : ℂ) : squarefreeDirichletSummand z s 0 = 0 := by
  simp [squarefreeDirichletSummand]

 theorem squarefreeDirichletSummand_one (z : ℝ) (s : ℂ) : squarefreeDirichletSummand z s 1 = 1 := by
  simp [squarefreeDirichletSummand]

 theorem squarefreeDirichletSummand_mul (z : ℝ) (s : ℂ) {m n : ℕ} (hmn : m.Coprime n) :
    squarefreeDirichletSummand z s (m*n) =
      squarefreeDirichletSummand z s m * squarefreeDirichletSummand z s n := by
  unfold squarefreeDirichletSummand
  rw [(squarefreeWeight_isMultiplicative z).2 hmn]
  push_cast
  rw [← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
    Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring

 theorem squarefreeDirichletSummand_summable {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {s : ℂ} (hs : 1 < s.re) : Summable (fun n => ‖squarefreeDirichletSummand z s n‖) := by
  have h : LSeriesSummable (fun n => (squarefreeWeight z n : ℂ)) s :=
    LSeriesSummable_of_bounded_of_one_lt_re
      (fun n _ => by simpa only [Complex.norm_real,Real.norm_eq_abs] using squarefreeWeight_abs_le_one hz hz1 n) hs
  simpa only [squarefreeDirichletSummand_term] using h.norm

 theorem squarefreeDirichletSummand_prime_tsum (z : ℝ) (s : ℂ) {p : ℕ} (hp : p.Prime) :
    (∑' e : ℕ, squarefreeDirichletSummand z s (p^e)) = 1+(z:ℂ)*(p:ℂ)^(-s) := by
  have hpw : squarefreeWeight z p = z := by
    simpa only [pow_one,ite_true] using squarefreeWeight_prime_pow z hp (by omega : (1:ℕ) ≠ 0)
  rw [tsum_eq_sum (s := {0,1})]
  · simp [squarefreeDirichletSummand,hpw]
  · intro e he
    have he0 : e ≠ 0 := by intro h; apply he; simp [h]
    have he1 : e ≠ 1 := by intro h; apply he; simp [h]
    simp [squarefreeDirichletSummand,squarefreeWeight_prime_pow z hp he0,he1]

 theorem squarefreeDirichletSeries_eulerProduct {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => 1+(z:ℂ)*(p:ℂ)^(-s))
      (LSeries (fun n => (squarefreeWeight z n : ℂ)) s) := by
  have h := EulerProduct.eulerProduct_hasProd (squarefreeDirichletSummand_one z s)
    (fun {m n} hmn => squarefreeDirichletSummand_mul z s hmn)
    (squarefreeDirichletSummand_summable hz hz1 hs) (squarefreeDirichletSummand_zero z s)
  have he (p : Nat.Primes) : (∑' e : ℕ, squarefreeDirichletSummand z s (p.val^e)) =
      1+(z:ℂ)*(p:ℂ)^(-s) := squarefreeDirichletSummand_prime_tsum z s p.property
  have heq : (fun p : Nat.Primes => ∑' e : ℕ, squarefreeDirichletSummand z s (p.val^e)) =
      (fun p : Nat.Primes => 1+(z:ℂ)*(p:ℂ)^(-s)) := funext he
  rw [heq] at h
  simpa only [squarefreeDirichletSummand_term,LSeries] using h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/AnalyticLogBranch.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter Set
open scoped Topology

theorem analyticAt_of_continuousAt_exp {f : ℂ → ℂ} {x : ℂ}
    (hf : ContinuousAt f x) (he : AnalyticAt ℂ (fun y => Complex.exp (f y)) x) :
    AnalyticAt ℂ f x := by
  have hE : AnalyticAt ℂ Complex.exp (f x) := analyticAt_cexp
  have hd : deriv Complex.exp (f x) ≠ 0 := by
    rw [Complex.deriv_exp]
    exact Complex.exp_ne_zero _
  let r := hE.hasStrictDerivAt.localInverse _ _ _ hd
  have hr : AnalyticAt ℂ r (Complex.exp (f x)) := hE.analyticAt_localInverse hd
  have hi : (fun y => r (Complex.exp (f y))) =ᶠ[𝓝 x] f :=
    hf.eventually (hE.hasStrictDerivAt.eventually_left_inverse hd)
  have har : AnalyticAt ℂ (fun y => r (Complex.exp (f y))) x :=
    AnalyticAt.comp (f := fun y => Complex.exp (f y)) hr he
  exact har.congr hi

theorem exists_analytic_log_on {U : Set ℂ} (hUc : IsSimplyConnected U) (hUo : IsOpen U)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g U) (hne : ∀ x ∈ U, g x ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f U ∧ ∀ x ∈ U, Complex.exp (f x) = g x := by
  obtain ⟨f,hf,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hUc hUo hg.continuousOn
    (by rintro ⟨x,hx,heq⟩; exact hne x hx heq)
  refine ⟨f,fun x hx => ?_,he⟩
  apply analyticAt_of_continuousAt_exp (hf.continuousAt (hUo.mem_nhds hx))
  apply (hg x hx).congr
  exact (Filter.eventuallyEq_of_mem (hUo.mem_nhds hx) (fun y hy => he hy)).symm

theorem exists_normalized_analytic_log_on {U : Set ℂ} (hUc : IsSimplyConnected U)
    (hUo : IsOpen U) {x₀ : ℂ} (hx₀ : x₀ ∈ U)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g U) (hne : ∀ x ∈ U, g x ≠ 0)
    (hg₀ : g x₀ = 1) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f U ∧ f x₀ = 0 ∧
      ∀ x ∈ U, Complex.exp (f x) = g x := by
  obtain ⟨f,hf,he⟩ := exists_analytic_log_on hUc hUo hg hne
  refine ⟨fun x => f x-f x₀,fun x hx => (hf x hx).sub analyticAt_const,sub_self _,?_⟩
  intro x hx
  rw [Complex.exp_sub,he x hx,he x₀ hx₀,hg₀,div_one]

theorem normalized_log_eq_principal_near {f g : ℂ → ℂ} {x : ℂ}
    (hf : ContinuousAt f x) (hf₀ : f x = 0)
    (he : (fun y => Complex.exp (f y)) =ᶠ[𝓝 x] g) :
    f =ᶠ[𝓝 x] (fun y => Complex.log (g y)) := by
  have him : Tendsto (fun y => (f y).im) (𝓝 x) (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,hf₀,Complex.zero_im] using Complex.continuous_im.continuousAt.tendsto.comp hf
  have hstrip := him.eventually (Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos)
  filter_upwards [he,hstrip] with y hy hh
  rw [←hy,Complex.log_exp hh.1 hh.2.le]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/AnalyticLogUniqueness.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Set Filter
open scoped Topology

theorem analytic_log_unique {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (he : ∀ s ∈ U, Complex.exp (f s) = Complex.exp (g s))
    {x₀ : ℂ} (hx₀ : x₀ ∈ U) (h₀ : f x₀ = g x₀) : EqOn f g U := by
  have hd : ∀ s ∈ U, deriv f s = deriv g s := by
    intro s hs
    have heq : (fun t => Complex.exp (f t)) =ᶠ[𝓝 s] (fun t => Complex.exp (g t)) := by
      filter_upwards [hU.mem_nhds hs] with t ht
      exact he t ht
    have hh := ((hf s hs).differentiableAt.hasDerivAt.cexp.congr_of_eventuallyEq heq.symm).unique
      (hg s hs).differentiableAt.hasDerivAt.cexp
    rw [he s hs] at hh
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hh
  exact hU.eqOn_of_deriv_eq hc hf.differentiableOn hg.differentiableOn hd hx₀ h₀

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/ZetaPoleFactor.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter
open scoped Topology

noncomputable def zetaPoleFactor (s : ℂ) : ℂ :=
  if s = 1 then 1 else (s-1)*riemannZeta s

@[simp] theorem zetaPoleFactor_one : zetaPoleFactor 1 = 1 := by simp [zetaPoleFactor]

 theorem zetaPoleFactor_eq {s : ℂ} (hs : s ≠ 1) : zetaPoleFactor s = (s-1)*riemannZeta s := by
  simp only [zetaPoleFactor,hs,ite_false]

 theorem zetaPoleFactor_continuousAt_one : ContinuousAt zetaPoleFactor 1 := by
  rw [← continuousWithinAt_compl_self,ContinuousWithinAt,zetaPoleFactor_one]
  apply riemannZeta_residue_one.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (zetaPoleFactor_eq hs).symm

 theorem zetaPoleFactor_differentiableAt {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ zetaPoleFactor s := by
  have heq : zetaPoleFactor =ᶠ[𝓝 s] (fun t => (t-1)*riemannZeta t) := by
    filter_upwards [eventually_ne_nhds hs] with t ht
    exact zetaPoleFactor_eq ht
  exact ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq heq

 theorem zetaPoleFactor_analyticAt_one : AnalyticAt ℂ zetaPoleFactor 1 := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ zetaPoleFactor_continuousAt_one
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact zetaPoleFactor_differentiableAt hs

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/ZetaPoleBranch.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Set

theorem zetaPoleFactor_differentiable : Differentiable ℂ zetaPoleFactor := by
  intro s
  by_cases hs : s = 1
  · subst s
    exact zetaPoleFactor_analyticAt_one.differentiableAt
  · exact zetaPoleFactor_differentiableAt hs

theorem exists_zetaPoleLog {U : Set ℂ} (hUc : IsSimplyConnected U) (hUo : IsOpen U)
    (h1 : (1:ℂ) ∈ U) (hζ : ∀ s ∈ U, s ≠ 1 → riemannZeta s ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f U ∧ f 1 = 0 ∧
      ∀ s ∈ U, Complex.exp (f s) = zetaPoleFactor s := by
  apply exists_normalized_analytic_log_on hUc hUo h1
    (fun s _ => zetaPoleFactor_differentiable.analyticAt s) _ zetaPoleFactor_one
  intro s hs
  by_cases he : s = 1
  · subst s
    simp only [zetaPoleFactor_one,ne_eq,one_ne_zero,not_false_eq_true]
  · rw [zetaPoleFactor_eq he]
    exact mul_ne_zero (sub_ne_zero.mpr he) (hζ s hs he)

theorem norm_exp_real_mul_of_exp_eq (z : ℝ) {w v : ℂ} (he : Complex.exp w = v) :
    ‖Complex.exp ((z:ℂ)*w)‖ = ‖v‖^z := by
  rw [←he,Complex.norm_exp,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,←Real.exp_mul]
  congr 1
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/FractionalPowerBoundary.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter Set
open scoped Topology

noncomputable def fractionalPowerKernel (z : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (-(z:ℂ)*Complex.log w)

theorem fractionalPower_boundary_value (z θ : ℝ) {t : ℝ} (ht : 0 < t) :
    Complex.exp (-(z:ℂ)*((Real.log t:ℂ)+(θ:ℂ)*Complex.I)) =
      (t^(-z):ℝ)*Complex.exp ((-(z*θ):ℝ)*Complex.I) := by
  rw [Real.rpow_def_of_pos ht,Complex.ofReal_exp]
  push_cast
  rw [show -(z:ℂ)*((Real.log t:ℂ)+(θ:ℂ)*Complex.I) =
    (Real.log t:ℂ)*(-z) + -(z*θ)*Complex.I by ring,Complex.exp_add]

theorem fractionalPower_upper_cut (z : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fractionalPowerKernel z)
      (𝓝[{w : ℂ | 0 ≤ w.im}] (-(t:ℂ)))
      (𝓝 ((t^(-z):ℝ)*Complex.exp ((-(z*Real.pi):ℝ)*Complex.I))) := by
  change Tendsto (fun w : ℂ => Complex.exp (-(z:ℂ)*Complex.log w)) _ _
  have hh := Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
    (z := -(t:ℂ)) (by simpa using neg_neg_of_pos ht) (by simp)
  have h := (hh.const_mul (-(z:ℂ))).cexp
  have hn : ‖-(t:ℂ)‖ = t := by simp [abs_of_pos ht]
  simpa only [hn,fractionalPower_boundary_value z Real.pi ht] using h

theorem fractionalPower_lower_cut (z : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fractionalPowerKernel z)
      (𝓝[{w : ℂ | w.im < 0}] (-(t:ℂ)))
      (𝓝 ((t^(-z):ℝ)*Complex.exp (((z*Real.pi):ℝ)*Complex.I))) := by
  change Tendsto (fun w : ℂ => Complex.exp (-(z:ℂ)*Complex.log w)) _ _
  have hh := Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
    (z := -(t:ℂ)) (by simpa using neg_neg_of_pos ht) (by simp)
  have h := (hh.const_mul (-(z:ℂ))).cexp
  have hn : ‖-(t:ℂ)‖ = t := by simp [abs_of_pos ht]
  rw [hn,show (Real.log t:ℂ)-(Real.pi:ℂ)*Complex.I =
    (Real.log t:ℂ)+(-Real.pi:ℝ)*Complex.I by push_cast; ring] at h
  simpa only [fractionalPower_boundary_value z (-Real.pi) ht,
    mul_neg,neg_neg] using h

theorem fractionalPower_jump (z t : ℝ) :
    (t^(-z):ℝ)*Complex.exp (((z*Real.pi):ℝ)*Complex.I) -
      (t^(-z):ℝ)*Complex.exp ((-(z*Real.pi):ℝ)*Complex.I) =
      (2:ℂ)*Complex.I*(Real.sin (Real.pi*z):ℂ)*(t^(-z):ℝ) := by
  rw [←mul_sub,Complex.exp_mul_I,Complex.exp_mul_I]
  simp only [Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg]
  rw [←Complex.ofReal_sin]
  rw [mul_comm Real.pi z]
  ring

theorem fractionalPower_norm (z : ℝ) {w : ℂ} (hw : w ≠ 0) :
    ‖fractionalPowerKernel z w‖ = ‖w‖^(-z) := by
  unfold fractionalPowerKernel
  rw [show -(z:ℂ) = ((-z:ℝ):ℂ) by simp]
  exact norm_exp_real_mul_of_exp_eq (-z) (Complex.exp_log hw)

theorem fractionalPower_horizontal_bound {z : ℝ} (hz : 0 ≤ z) {u v : ℝ} (hu : u ≠ 0) :
    ‖fractionalPowerKernel z ((u:ℂ)+(v:ℂ)*Complex.I)‖ ≤ |u|^(-z) := by
  have hn : |u| ≤ ‖(u:ℂ)+(v:ℂ)*Complex.I‖ := by
    simpa only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.ofReal_im,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero] using
      Complex.abs_re_le_norm ((u:ℂ)+(v:ℂ)*Complex.I)
  have hw : (u:ℂ)+(v:ℂ)*Complex.I ≠ 0 := by
    intro he
    rw [he,norm_zero] at hn
    exact hu (abs_eq_zero.mp (le_antisymm hn (abs_nonneg u)))
  rw [fractionalPower_norm z hw]
  exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hu) hn (neg_nonpos.mpr hz)

end JointDickman

end OAI

end
