import Conjectures.EmberEdisonNumberTheory.OaiDickmanRoughEulerCorrection.JointDickman.Arithmetic.RoughConvolution
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.MonotoneSumComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanFiniteMcdiarmid.JointDickman.Counting.SamplingConcentration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ConvolutionTail.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

theorem squarefreeWeight_abs_le_one {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (n : ℕ) :
    |squarefreeWeight z n| ≤ 1 := by
  unfold squarefreeWeight
  simp only [ArithmeticFunction.coe_mk]
  split_ifs
  · rw [abs_of_nonneg (pow_nonneg hz _)]
    exact pow_le_one₀ hz hz1
  · norm_num

theorem squarefreeWeight_sum_abs_le {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (N : ℕ) :
    |∑ n ∈ Ioc 0 N, squarefreeWeight z n| ≤ N := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, |squarefreeWeight z n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Ioc 0 N, (1 : ℝ) := sum_le_sum fun n _ => squarefreeWeight_abs_le_one hz hz1 n
    _ = _ := by simp

noncomputable def roughConvolutionTail (E : Finset ℕ) (z : ℝ) (N V : ℕ) : ℝ :=
  ∑ v ∈ Ioc V N, smoothCorrection E z v *
    ∑ m ∈ Ioc 0 (N / v), squarefreeWeight z m

theorem roughConvolutionTail_abs_le (E : Finset ℕ) {z : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (N V : ℕ) :
    |roughConvolutionTail E z N V| ≤
      (N : ℝ) * ∑ v ∈ Ioc V N, |smoothCorrection E z v| / (v : ℝ) := by
  unfold roughConvolutionTail
  calc
    _ ≤ ∑ v ∈ Ioc V N, |smoothCorrection E z v *
        ∑ m ∈ Ioc 0 (N / v), squarefreeWeight z m| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ Ioc V N, (N : ℝ) * (|smoothCorrection E z v| / v) := by
      apply sum_le_sum
      intro v hv
      have hvpos : 0 < v := (mem_Ioc.mp hv).1.trans_le' (Nat.zero_le V)
      have hvpos' : (0 : ℝ) < v := by exact_mod_cast hvpos
      have hfloor : ((N / v : ℕ) : ℝ) ≤ (N : ℝ) / v := by
        apply (le_div_iff₀ hvpos').mpr
        exact_mod_cast Nat.div_mul_le_self N v
      rw [abs_mul]
      calc
        _ ≤ |smoothCorrection E z v| * ((N / v : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (squarefreeWeight_sum_abs_le hz hz1 _) (abs_nonneg _)
        _ ≤ |smoothCorrection E z v| * ((N : ℝ) / v) :=
          mul_le_mul_of_nonneg_left hfloor (abs_nonneg _)
        _ = _ := by ring
    _ = _ := (mul_sum _ _ _).symm

theorem harmonic_tail_rankin {ι : Type*} (s : Finset ι) (v a : ι → ℝ)
    {V ε : ℝ} (hV : 0 < V) (hε : 0 ≤ ε)
    (hv : ∀ i ∈ s, V ≤ v i) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i / v i) ≤
      (∑ i ∈ s, a i / (v i) ^ (1 - ε)) / V ^ ε := by
  have hVpow : 0 < V ^ ε := Real.rpow_pos_of_pos hV _
  apply (le_div_iff₀ hVpow).mpr
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  have hvi : 0 < v i := hV.trans_le (hv i hi)
  have hpow : V ^ ε ≤ (v i) ^ ε := Real.rpow_le_rpow hV.le (hv i hi) hε
  calc
    a i / v i * V ^ ε ≤ a i / v i * (v i) ^ ε :=
      mul_le_mul_of_nonneg_left hpow (div_nonneg (ha i hi) hvi.le)
    _ = a i / (v i) ^ (1 - ε) := by
      rw [Real.rpow_sub hvi, Real.rpow_one]
      field_simp


theorem roughConvolutionTail_rankin (E : Finset ℕ) {z ε : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hε : 0 ≤ ε) (N V : ℕ) (hV : 0 < V) :
    |roughConvolutionTail E z N V| ≤
      ((N : ℝ) / (V : ℝ) ^ ε) *
        ∑ v ∈ Ioc V N, |smoothCorrection E z v| / (v : ℝ) ^ (1 - ε) := by
  have hV' : (0 : ℝ) < V := by exact_mod_cast hV
  have h := harmonic_tail_rankin (Ioc V N) (fun v : ℕ => (v : ℝ))
    (fun v => |smoothCorrection E z v|) hV' hε
    (fun v hv => by exact_mod_cast (mem_Ioc.mp hv).1.le)
    (fun _ _ => abs_nonneg _)
  calc
    _ ≤ (N : ℝ) * ∑ v ∈ Ioc V N, |smoothCorrection E z v| / (v : ℝ) :=
      roughConvolutionTail_abs_le E hz hz1 N V
    _ ≤ (N : ℝ) * ((∑ v ∈ Ioc V N, |smoothCorrection E z v| /
        (v : ℝ) ^ (1 - ε)) / (V : ℝ) ^ ε) :=
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientWindow.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter
open scoped Topology

theorem coefficient_support_window {a : ℝ} (ha : 0 < a) :
    ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X →
      (9 / 10 : ℝ) * B ≤ Real.log X →
      9 ≤ a * X ∧ (B : ℝ) ^ (89 / 100 : ℝ) ≤ Real.log (a * X) := by
  have hloglim : Tendsto (fun B : ℕ => Real.log a / B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hpowlim : Tendsto (fun B : ℕ => (B : ℝ) ^ (-(11 / 100 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 11 / 100)).comp tendsto_natCast_atTop_atTop
  have hpowlarge : Tendsto (fun B : ℕ => (B : ℝ) ^ (89 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 89 / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hloglim.eventually (Ioi_mem_nhds (by norm_num : -(9 / 20 : ℝ) < 0)),
    hpowlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 9 / 20)),
    hpowlarge.eventually_ge_atTop (Real.log 9), eventually_gt_atTop 0] with B hloga hsmall hlarge hB
  intro X hX hlogX
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hlower : -(9 / 20 : ℝ) * B ≤ Real.log a := (lt_div_iff₀ hB0).mp hloga |>.le
  have hpower : (B : ℝ) ^ (89 / 100 : ℝ) = (B : ℝ) ^ (-(11 / 100 : ℝ)) * B := by
    calc
      _ = (B : ℝ) ^ (-(11 / 100 : ℝ) + 1) := by norm_num
      _ = _ := by rw [Real.rpow_add hB0, Real.rpow_one]
  have hs : (B : ℝ) ^ (89 / 100 : ℝ) ≤ (9 / 20 : ℝ) * B := by
    rw [hpower]
    exact mul_le_mul_of_nonneg_right hsmall.le hB0.le
  have hbound : (B : ℝ) ^ (89 / 100 : ℝ) ≤ Real.log (a * X) := by
    rw [Real.log_mul ha.ne' hX.ne']
    linarith
  exact ⟨(Real.log_le_log_iff (by norm_num) (mul_pos ha hX)).mp (hlarge.trans hbound), hbound⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/MinorArcSupportWindow.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter
open scoped Topology

theorem minorArc_support_window {a b : ℝ} (ha : 0 < a) :
    ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X →
      (9/10 : ℝ)*B ≤ Real.log X →
      (B : ℝ)^12 ≤ X ∧ ∀ t ∈ Set.Icc (a*X) (b*X),
        2 ≤ ⌊t⌋₊ ∧ (B : ℝ)/2 ≤ Real.log (⌊t⌋₊ : ℝ) ∧
          X ≤ (⌊t⌋₊ : ℝ)*(B : ℝ)^2 ∧ (⌊t⌋₊ : ℝ) ≤ b*X := by
  have hpoly : ∀ᶠ B : ℕ in atTop, (B : ℝ)^12 ≤ Real.exp ((9/10 : ℝ)*B) := by
    have hh := (isLittleO_pow_exp_pos_mul_atTop 12
      (by norm_num : (0 : ℝ) < 9/10)).def (by norm_num : (0 : ℝ) < 1)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hh] with B hB
    simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg B : (0 : ℝ) ≤ B) 12),
      abs_of_pos (Real.exp_pos _),one_mul] using hB
  have hlog : ∀ᶠ B : ℕ in atTop, -Real.log (a/2) ≤ (2/5 : ℝ)*B :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2/5)).eventually_ge_atTop _
  have hpow : ∀ᶠ B : ℕ in atTop, 2/a ≤ (B : ℝ)^2 :=
    ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hpoly,hlog,hpow,coefficient_support_window ha] with B hp hl hB hw
  intro X hX hlogX
  have hexp : Real.exp ((9/10 : ℝ)*B) ≤ X := by
    simpa only [Real.exp_log hX] using Real.exp_le_exp.mpr hlogX
  refine ⟨hp.trans hexp,?_⟩
  intro t ht
  have hlarge : 9 ≤ a*X := (hw X hX hlogX).1
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have hfloor : t/2 ≤ (⌊t⌋₊ : ℝ) := by
    have hh := Nat.lt_floor_add_one t
    linarith [ht.1]
  have hlow : a/2*X ≤ (⌊t⌋₊ : ℝ) := by linarith [ht.1]
  have hfloor0 : 0 < (⌊t⌋₊ : ℝ) := (mul_pos (half_pos ha) hX).trans_le hlow
  refine ⟨(Nat.le_floor_iff ht0).mpr (by norm_num; linarith [ht.1]),?_,?_,
    (Nat.floor_le ht0).trans ht.2⟩
  · have hh := Real.log_le_log (mul_pos (half_pos ha) hX) hlow
    rw [Real.log_mul (half_pos ha).ne' hX.ne'] at hh
    linarith
  · have hscale : 1 ≤ a/2*(B : ℝ)^2 := by
      have hh := mul_le_mul_of_nonneg_left hB (half_pos ha).le
      have he : a/2*(2/a) = 1 := by field_simp
      rwa [he] at hh
    calc
      X = X*1 := (mul_one _).symm
      _ ≤ X*(a/2*(B : ℝ)^2) := mul_le_mul_of_nonneg_left hscale hX.le
      _ = (a/2*X)*(B : ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlow (sq_nonneg _)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/SamplingMoments.lean
Apache License 2.0.
-/

namespace OAI


open Finset
open scoped BigOperators
open JointDickman.PublishedInputs

namespace JointDickman

section Expectation

variable {Ω : Type*} [Fintype Ω]

theorem finiteExpectation_add (w f g : Ω → ℝ) :
    finiteExpectation w (fun x => f x + g x) = finiteExpectation w f + finiteExpectation w g := by
  simp [finiteExpectation, mul_add, sum_add_distrib]

theorem finiteExpectation_sub (w f g : Ω → ℝ) :
    finiteExpectation w (fun x => f x - g x) = finiteExpectation w f - finiteExpectation w g := by
  simp [finiteExpectation, mul_sub, sum_sub_distrib]

theorem finiteExpectation_const_mul (w f : Ω → ℝ) (c : ℝ) :
    finiteExpectation w (fun x => c * f x) = c * finiteExpectation w f := by
  simp only [finiteExpectation, mul_sum]
  apply sum_congr rfl
  intro x _
  ring

theorem finiteExpectation_mul_const (w f : Ω → ℝ) (c : ℝ) :
    finiteExpectation w (fun x => f x * c) = finiteExpectation w f * c := by
  simp only [finiteExpectation, sum_mul, mul_assoc]

theorem finiteExpectation_const (w : Ω → ℝ) (hw : (∑ x, w x) = 1) (c : ℝ) :
    finiteExpectation w (fun _ => c) = c := by
  rw [finiteExpectation, ← sum_mul, hw, one_mul]

theorem finiteExpectation_sum {J : Type*} [Fintype J] (w : Ω → ℝ) (f : J → Ω → ℝ) :
    finiteExpectation w (fun x => ∑ j, f j x) = ∑ j, finiteExpectation w (f j) := by
  simp only [finiteExpectation, mul_sum]
  exact sum_comm

theorem finiteExpectation_mono (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    {f g : Ω → ℝ} (hfg : ∀ x, f x ≤ g x) : finiteExpectation w f ≤ finiteExpectation w g := by
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfg x) (hw x)

theorem finiteExpectation_abs_le_sqrt_sq (w f : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hwone : (∑ x, w x) = 1) :
    finiteExpectation w (fun x => |f x|) ≤ Real.sqrt (finiteExpectation w (fun x => f x ^ 2)) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset Ω)
    (f := w) (g := fun x => w x * f x ^ 2) (r := fun x => w x * |f x|)
    (fun x _ => hw x) (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
    (fun x _ => by rw [mul_pow, sq_abs]; ring_nf; exact le_rfl)
  rw [hwone, one_mul] at h
  exact Real.le_sqrt_of_sq_le h

theorem finiteExpectation_centered_sq (w f : Ω → ℝ) (hwone : (∑ x, w x) = 1) :
    finiteExpectation w (fun x => (f x - finiteExpectation w f) ^ 2) =
      finiteExpectation w (fun x => f x ^ 2) - (finiteExpectation w f) ^ 2 := by
  simp_rw [sub_sq, finiteExpectation_add, finiteExpectation_sub]
  rw [finiteExpectation_const w hwone, finiteExpectation_mul_const,
    finiteExpectation_const_mul]
  ring

end Expectation

section IndependentSites

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]

omit [DecidableEq ι] [Fintype A] in
theorem siteProductMass_nonneg (p : ι → A → ℝ) (hp : ∀ i a, 0 ≤ p i a) (x : ι → A) :
    0 ≤ siteProductMass p x := prod_nonneg fun i _ => hp i (x i)

theorem siteProduct_expectation_prod (p f : ι → A → ℝ) :
    finiteExpectation (siteProductMass p) (fun x => ∏ i, f i (x i)) =
      ∏ i, finiteExpectation (p i) (f i) := by
  simp only [finiteExpectation, siteProductMass, ← prod_mul_distrib]
  simpa using (prod_univ_sum (fun _ : ι => (univ : Finset A))
    (fun i a => p i a * f i a)).symm

theorem siteProductMass_sum (p : ι → A → ℝ) (hpone : ∀ i, ∑ a, p i a = 1) :
    (∑ x, siteProductMass p x) = 1 := by
  have h := siteProduct_expectation_prod p (fun _ _ => 1)
  simpa [finiteExpectation, hpone] using h

theorem siteProduct_expectation_coordinate (p : ι → A → ℝ)
    (hpone : ∀ i, ∑ a, p i a = 1) (i : ι) (f : A → ℝ) :
    finiteExpectation (siteProductMass p) (fun x => f (x i)) = finiteExpectation (p i) f := by
  classical
  let g : ι → A → ℝ := fun j a => if j = i then f a else 1
  have hl (x : ι → A) : (∏ j, g j (x j)) = f (x i) := by simp [g]
  have hr : (∏ j, finiteExpectation (p j) (g j)) = finiteExpectation (p i) f := by
    rw [prod_eq_single i]
    · simp [g]
    · intro j _ hji
      simp [g, hji, finiteExpectation, hpone]
    · simp
  simpa only [hl, hr] using siteProduct_expectation_prod p g

theorem siteProduct_expectation_pair (p : ι → A → ℝ)
    (hpone : ∀ i, ∑ a, p i a = 1) {i j : ι} (hij : i ≠ j) (f g : A → ℝ) :
    finiteExpectation (siteProductMass p) (fun x => f (x i) * g (x j)) =
      finiteExpectation (p i) f * finiteExpectation (p j) g := by
  classical
  let h : ι → A → ℝ := fun k a => if k = i then f a else if k = j then g a else 1
  have hl (x : ι → A) : (∏ k, h k (x k)) = f (x i) * g (x j) := by
    rw [prod_eq_mul_of_mem i j (mem_univ _) (mem_univ _) hij]
    · simp [h, hij.symm]
    · intro k _ ⟨hki, hkj⟩
      simp [h, hki, hkj]
  have hr : (∏ k, finiteExpectation (p k) (h k)) =
      finiteExpectation (p i) f * finiteExpectation (p j) g := by
    rw [prod_eq_mul_of_mem i j (mem_univ _) (mem_univ _) hij]
    · simp [h, hij.symm]
    · intro k _ ⟨hki, hkj⟩
      simp [h, hki, hkj, finiteExpectation, hpone]
  simpa only [hl, hr] using siteProduct_expectation_prod p h

theorem siteProduct_centered_sum_sq (p f : ι → A → ℝ)
    (hpone : ∀ i, ∑ a, p i a = 1) (hf : ∀ i, finiteExpectation (p i) (f i) = 0) :
    finiteExpectation (siteProductMass p) (fun x => (∑ i, f i (x i)) ^ 2) =
      ∑ i, finiteExpectation (p i) (fun a => f i a ^ 2) := by
  simp_rw [pow_two, sum_mul, mul_sum]
  rw [finiteExpectation_sum]
  simp_rw [finiteExpectation_sum]
  have hp (i j : ι) :
      finiteExpectation (siteProductMass p) (fun x => f i (x i) * f j (x j)) =
        if i = j then finiteExpectation (p i) (fun a => f i a * f i a) else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [ite_true]
      exact siteProduct_expectation_coordinate p hpone i (fun a => f i a * f i a)
    · rw [siteProduct_expectation_pair p hpone hij, hf, hf, zero_mul, ite_eq_right hij]
  simp_rw [hp]
  simp

theorem siteProduct_sum_centered_sq (p f : ι → A → ℝ)
    (hpone : ∀ i, ∑ a, p i a = 1) :
    finiteExpectation (siteProductMass p)
      (fun x => ((∑ i, f i (x i)) - ∑ i, finiteExpectation (p i) (f i)) ^ 2) =
      ∑ i, (finiteExpectation (p i) (fun a => f i a ^ 2) -
        (finiteExpectation (p i) (f i)) ^ 2) := by
  have hc (i : ι) : finiteExpectation (p i)
      (fun a => f i a - finiteExpectation (p i) (f i)) = 0 := by
    rw [finiteExpectation_sub, finiteExpectation_const _ (hpone i), sub_self]
  have he (x : ι → A) : (∑ i, f i (x i)) - ∑ i, finiteExpectation (p i) (f i) =
      ∑ i, (f i (x i) - finiteExpectation (p i) (f i)) := by rw [sum_sub_distrib]
  simp_rw [he]
  rw [siteProduct_centered_sum_sq _ _ hpone hc]
  apply sum_congr rfl
  intro i _
  exact finiteExpectation_centered_sq _ _ (hpone i)

theorem siteProduct_sum_centered_sq_le (p f : ι → A → ℝ)
    (hpone : ∀ i, ∑ a, p i a = 1) :
    finiteExpectation (siteProductMass p)
      (fun x => ((∑ i, f i (x i)) - ∑ i, finiteExpectation (p i) (f i)) ^ 2) ≤
      ∑ i, finiteExpectation (p i) (fun a => f i a ^ 2) := by
  rw [siteProduct_sum_centered_sq p f hpone]
  exact sum_le_sum fun i _ => sub_le_self _ (sq_nonneg _)

theorem siteProduct_sum_abs_centered_le (p f : ι → A → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hpone : ∀ i, ∑ a, p i a = 1) :
    finiteExpectation (siteProductMass p)
      (fun x => |(∑ i, f i (x i)) - ∑ i, finiteExpectation (p i) (f i)|) ≤
      Real.sqrt (∑ i, finiteExpectation (p i) (fun a => f i a ^ 2)) := by
  exact (finiteExpectation_abs_le_sqrt_sq _ _ (siteProductMass_nonneg p hp)
    (siteProductMass_sum p hpone)).trans
      (Real.sqrt_le_sqrt (siteProduct_sum_centered_sq_le p f hpone))

theorem siteProduct_sum_mean (p f : ι → A → ℝ)
    (hpone : ∀ i, ∑ a, p i a = 1) :
    finiteExpectation (siteProductMass p) (fun x => ∑ i, f i (x i)) =
      ∑ i, finiteExpectation (p i) (f i) := by
  rw [finiteExpectation_sum]
  apply sum_congr rfl
  intro i _
  exact siteProduct_expectation_coordinate p hpone i (f i)

theorem siteProduct_sum_sq_le (p f : ι → A → ℝ)
    (hpone : ∀ i, ∑ a, p i a = 1) :
    finiteExpectation (siteProductMass p) (fun x => (∑ i, f i (x i)) ^ 2) ≤
      (∑ i, finiteExpectation (p i) (f i)) ^ 2 +
        ∑ i, finiteExpectation (p i) (fun a => f i a ^ 2) := by
  have hvar := siteProduct_sum_centered_sq_le p f hpone
  have he := finiteExpectation_centered_sq (siteProductMass p)
    (fun x => ∑ i, f i (x i)) (siteProductMass_sum p hpone)
  rw [siteProduct_sum_mean p f hpone] at he
  linarith

end IndependentSites

section ConditionalSite

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]

def insertSite (k : ι) (a : A) (x : {i : ι // i ≠ k} → A) (i : ι) : A :=
  if h : i = k then a else x ⟨i, h⟩

omit [Fintype ι] [Fintype A] in
@[simp] theorem insertSite_self (k : ι) (a : A) (x : {i : ι // i ≠ k} → A) :
    insertSite k a x k = a := by simp [insertSite]

omit [Fintype ι] [Fintype A] in
@[simp] theorem insertSite_other (k : ι) (a : A) (x : {i : ι // i ≠ k} → A)
    (i : {i : ι // i ≠ k}) : insertSite k a x i = x i := by simp [insertSite, i.property]

omit [Fintype ι] [Fintype A] in
theorem insertSite_restrict (k : ι) (x : ι → A) :
    insertSite k (x k) (fun i => x i) = x := by
  funext i
  by_cases hi : i = k <;> simp [insertSite, hi]

omit [Fintype A] in
theorem siteProductMass_insertSite (p : ι → A → ℝ) (k : ι) (a : A)
    (x : {i : ι // i ≠ k} → A) :
    siteProductMass p (insertSite k a x) =
      p k a * siteProductMass (fun i : {i : ι // i ≠ k} => p i) x := by
  unfold siteProductMass
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ k]
  simp

theorem siteProduct_disintegrate (p : ι → A → ℝ) (k : ι) (F : (ι → A) → ℝ) :
    finiteExpectation (siteProductMass p) F =
      finiteExpectation (p k) (fun a =>
        finiteExpectation (siteProductMass (fun i : {i : ι // i ≠ k} => p i))
          (fun x => F (insertSite k a x))) := by
  classical
  unfold finiteExpectation
  calc
    _ = ∑ z : A × ({i : ι // i ≠ k} → A),
        siteProductMass p (insertSite k z.1 z.2) * F (insertSite k z.1 z.2) := by
      refine Fintype.sum_equiv (Equiv.funSplitAt k A) _ _ ?_
      intro x
      change siteProductMass p x * F x =
        siteProductMass p (insertSite k (x k) (fun i => x i)) *
          F (insertSite k (x k) (fun i => x i))
      rw [insertSite_restrict]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [siteProductMass_insertSite, mul_sum, mul_assoc]

theorem siteProduct_expectation_two (p : ι → A → ℝ)
    (hpone : ∀ i, ∑ a, p i a = 1) {k j : ι} (hkj : k ≠ j) (F : A → A → ℝ) :
    finiteExpectation (siteProductMass p) (fun x => F (x k) (x j)) =
      finiteExpectation (p k) (fun a => finiteExpectation (p j) (F a)) := by
  rw [siteProduct_disintegrate p k]
  congr 1
  funext a
  have hj : j ≠ k := hkj.symm
  have hh := siteProduct_expectation_coordinate
    (fun i : {i : ι // i ≠ k} => p i) (fun i => hpone i) ⟨j, hj⟩ (F a)
  simpa [insertSite, hj] using hh

noncomputable def siteRowSum (K : ι → ι → A → A → ℝ) (k : ι) (x : ι → A) : ℝ :=
  ∑ j, K k j (x k) (x j)

noncomputable def siteRowMean (p : ι → A → ℝ) (K : ι → ι → A → A → ℝ)
    (k : ι) (a : A) : ℝ :=
  ∑ j : {j : ι // j ≠ k}, finiteExpectation (p j) (fun b => K k j a b)

noncomputable def siteRowSquareMass (p : ι → A → ℝ) (K : ι → ι → A → A → ℝ)
    (k : ι) : ℝ :=
  finiteExpectation (p k) (fun a =>
    ∑ j : {j : ι // j ≠ k}, finiteExpectation (p j) (fun b => K k j a b ^ 2))

omit [Fintype A] in
theorem siteRowSum_insertSite (K : ι → ι → A → A → ℝ)
    (hdiag : ∀ i a, K i i a a = 0) (k : ι) (a : A)
    (x : {i : ι // i ≠ k} → A) :
    siteRowSum K k (insertSite k a x) =
      ∑ j : {j : ι // j ≠ k}, K k j a (x j) := by
  unfold siteRowSum
  rw [Fintype.sum_eq_add_sum_subtype_ne _ k]
  simp [hdiag]


theorem siteRowSquareMass_eq_sum_entries (p : ι → A → ℝ)
    (hpone : ∀ i, ∑ a, p i a = 1) (K : ι → ι → A → A → ℝ)
    (hdiag : ∀ i a, K i i a a = 0) (k : ι) :
    siteRowSquareMass p K k =
      ∑ j, finiteExpectation (siteProductMass p) (fun x => K k j (x k) (x j) ^ 2) := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ k]
  have hz : finiteExpectation (siteProductMass p) (fun x => K k k (x k) (x k) ^ 2) = 0 := by
    simp [finiteExpectation, hdiag]
  rw [hz, zero_add]
  unfold siteRowSquareMass
  rw [finiteExpectation_sum]
  apply sum_congr rfl
  intro j _
  exact (siteProduct_expectation_two p hpone (Ne.symm j.property)
    (fun a b => K k j a b ^ 2)).symm


theorem siteRow_centered_sq_le (p : ι → A → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hpone : ∀ i, ∑ a, p i a = 1)
    (K : ι → ι → A → A → ℝ) (hdiag : ∀ i a, K i i a a = 0) (k : ι) :
    finiteExpectation (siteProductMass p)
      (fun x => (siteRowSum K k x - siteRowMean p K k (x k)) ^ 2) ≤
        siteRowSquareMass p K k := by
  rw [siteProduct_disintegrate p k]
  unfold siteRowSquareMass
  apply finiteExpectation_mono (p k) (hp k)
  intro a
  simp only [siteRowSum_insertSite K hdiag, insertSite_self, siteRowMean]
  exact siteProduct_sum_centered_sq_le
    (fun i : {i : ι // i ≠ k} => p i) (fun j b => K k j a b) (fun i => hpone i)

theorem siteRow_abs_centered_le (p : ι → A → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hpone : ∀ i, ∑ a, p i a = 1)
    (K : ι → ι → A → A → ℝ) (hdiag : ∀ i a, K i i a a = 0) (k : ι) :
    finiteExpectation (siteProductMass p)
      (fun x => |siteRowSum K k x - siteRowMean p K k (x k)|) ≤
        Real.sqrt (siteRowSquareMass p K k) := by
  exact (finiteExpectation_abs_le_sqrt_sq _ _ (siteProductMass_nonneg p hp)
    (siteProductMass_sum p hpone)).trans
      (Real.sqrt_le_sqrt (siteRow_centered_sq_le p hp hpone K hdiag k))

theorem siteRow_abs_mean_le (p : ι → A → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hpone : ∀ i, ∑ a, p i a = 1)
    (K : ι → ι → A → A → ℝ) (hdiag : ∀ i a, K i i a a = 0) (k : ι) :
    finiteExpectation (siteProductMass p) (fun x => |siteRowSum K k x|) ≤
      finiteExpectation (p k) (fun a => |siteRowMean p K k a|) +
        Real.sqrt (siteRowSquareMass p K k) := by
  have htriangle (x : ι → A) : |siteRowSum K k x| ≤
      |siteRowSum K k x - siteRowMean p K k (x k)| + |siteRowMean p K k (x k)| := by
    simpa using abs_add_le (siteRowSum K k x - siteRowMean p K k (x k))
      (siteRowMean p K k (x k))
  have ht := finiteExpectation_mono (siteProductMass p) (siteProductMass_nonneg p hp) htriangle
  rw [finiteExpectation_add, siteProduct_expectation_coordinate p hpone k
    (fun a => |siteRowMean p K k a|)] at ht
  have he := siteRow_abs_centered_le p hp hpone K hdiag k
  linarith


theorem siteRow_sq_le (p : ι → A → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hpone : ∀ i, ∑ a, p i a = 1)
    (K : ι → ι → A → A → ℝ) (hdiag : ∀ i a, K i i a a = 0)
    (k : ι) (C : ℝ) (hmean : ∀ a, |siteRowMean p K k a| ≤ C) :
    finiteExpectation (siteProductMass p) (fun x => siteRowSum K k x ^ 2) ≤
      C ^ 2 + siteRowSquareMass p K k := by
  rw [siteProduct_disintegrate p k]
  have hb (a : A) : finiteExpectation
      (siteProductMass (fun j : {j : ι // j ≠ k} => p j))
      (fun x => siteRowSum K k (insertSite k a x) ^ 2) ≤
        C ^ 2 + ∑ j : {j : ι // j ≠ k}, finiteExpectation (p j) (fun b => K k j a b ^ 2) := by
    simp only [siteRowSum_insertSite K hdiag]
    have hs := siteProduct_sum_sq_le (fun j : {j : ι // j ≠ k} => p j)
      (fun j b => K k j a b) (fun j => hpone j)
    have hm : siteRowMean p K k a ^ 2 ≤ C ^ 2 := by
      have hC : 0 ≤ C := (abs_nonneg _).trans (hmean a)
      nlinarith [sq_abs (siteRowMean p K k a),
        (sq_le_sq₀ (abs_nonneg (siteRowMean p K k a)) hC).mpr (hmean a)]
    change _ ≤ C ^ 2 + _
    change _ ≤ siteRowMean p K k a ^ 2 + _ at hs
    linarith
  calc
    _ ≤ finiteExpectation (p k) (fun a => C ^ 2 +
        ∑ j : {j : ι // j ≠ k}, finiteExpectation (p j) (fun b => K k j a b ^ 2)) :=
      finiteExpectation_mono (p k) (hp k) hb
    _ = _ := by rw [finiteExpectation_add, finiteExpectation_const _ (hpone k)]; rfl


theorem siteRow_total_abs_mean_le (p : ι → A → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hpone : ∀ i, ∑ a, p i a = 1)
    (K : ι → ι → A → A → ℝ) (hdiag : ∀ i a, K i i a a = 0) :
    finiteExpectation (siteProductMass p) (fun x => ∑ k, |siteRowSum K k x|) ≤
      (∑ k, finiteExpectation (p k) (fun a => |siteRowMean p K k a|)) +
        ∑ k, Real.sqrt (siteRowSquareMass p K k) := by
  rw [finiteExpectation_sum, ← sum_add_distrib]
  exact sum_le_sum fun k _ => siteRow_abs_mean_le p hp hpone K hdiag k

theorem siteRow_multiply_test_mean (p : ι → A → ℝ)
    (hpone : ∀ i, ∑ a, p i a = 1) (K : ι → ι → A → A → ℝ)
    (hdiag : ∀ i a, K i i a a = 0) (k : ι) (h : A → ℝ) :
    finiteExpectation (siteProductMass p) (fun x => siteRowSum K k x * h (x k)) =
      finiteExpectation (p k) (fun a => siteRowMean p K k a * h a) := by
  rw [siteProduct_disintegrate p k]
  congr 1
  funext a
  simp only [siteRowSum_insertSite K hdiag, insertSite_self]
  rw [finiteExpectation_mul_const,
    siteProduct_sum_mean (fun j : {j : ι // j ≠ k} => p j)
      (fun j b => K k j a b) (fun j => hpone j)]
  rfl


theorem siteRow_total_abs_of_tests (p : ι → A → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hpone : ∀ i, ∑ a, p i a = 1)
    (K : ι → ι → A → A → ℝ) (hdiag : ∀ i a, K i i a a = 0) (C : ℝ)
    (htest : ∀ h : ι → A → ℝ, (∀ i a, |h i a| ≤ 1) →
      finiteExpectation (siteProductMass p) (fun x => ∑ k, siteRowSum K k x * h k (x k)) ≤ C) :
    finiteExpectation (siteProductMass p) (fun x => ∑ k, |siteRowSum K k x|) ≤
      C + ∑ k, Real.sqrt (siteRowSquareMass p K k) := by
  let h : ι → A → ℝ := fun k a => responseSign (siteRowMean p K k a)
  have hb := htest h (fun i a => by simp [h])
  have he : finiteExpectation (siteProductMass p)
      (fun x => ∑ k, siteRowSum K k x * h k (x k)) =
        ∑ k, finiteExpectation (p k) (fun a => |siteRowMean p K k a|) := by
    rw [finiteExpectation_sum]
    apply sum_congr rfl
    intro k _
    rw [siteRow_multiply_test_mean p hpone K hdiag k (h k)]
    simp only [h, mul_responseSign]
  rw [he] at hb
  have hh := siteRow_total_abs_mean_le p hp hpone K hdiag
  linarith

end ConditionalSite

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/SamplingTransfer.lean
Apache License 2.0.
-/

namespace OAI


open Finset
open scoped BigOperators
open JointDickman.PublishedInputs

namespace JointDickman

section ProbabilityTransfer

variable {Ω : Type*} [Fintype Ω]

theorem finiteProbability_nonneg (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (E : Ω → Prop) :
    0 ≤ finiteProbability w E := by
  classical
  exact sum_nonneg fun x _ => by by_cases h : E x <;> simp [h, hw x]

theorem finiteExpectation_nonneg (w f : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ finiteExpectation w f :=
  sum_nonneg fun x _ => mul_nonneg (hw x) (hf x)

theorem finiteExpectation_indicator_cs (w A : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (B : Ω → Prop) [DecidablePred B] :
    finiteExpectation w (fun x => if B x then A x else 0) ≤
      Real.sqrt (finiteExpectation w (fun x => A x ^ 2) * finiteProbability w B) := by
  classical
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset Ω)
    (f := fun x => w x * A x ^ 2) (g := fun x => if B x then w x else 0)
    (r := fun x => w x * (if B x then A x else 0))
    (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
    (fun x _ => by by_cases hb : B x <;> simp [hb, hw x])
    (fun x _ => by
      by_cases hb : B x
      · simp only [hb, ite_true]
        ring_nf
        exact le_rfl
      · simp [hb])
  have hprob : (∑ x, if B x then w x else 0) = finiteProbability w B := by
    unfold finiteProbability
    apply sum_congr rfl
    intro x _
    by_cases hx : B x <;> simp [hx]
  rw [hprob] at h
  exact Real.le_sqrt_of_sq_le h

theorem finiteProbability_bad_family {J : Type*} [Fintype J]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (G : Ω → Prop) (E : J → Ω → Prop) :
    finiteProbability w (fun x => ¬ G x ∨ ∃ j, E j x) ≤
      finiteProbability w (fun x => ¬ G x) +
        ∑ j, finiteProbability w (fun x => G x ∧ E j x) := by
  classical
  have hs : finiteProbability w (fun x => ¬ G x ∨ ∃ j, E j x) =
      finiteProbability w (fun x => ¬ G x) +
        finiteProbability w (fun x => ∃ j, G x ∧ E j x) := by
    unfold finiteProbability
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hg : G x <;> simp [hg]
  rw [hs]
  have hu := finiteProbability_union_le w hw (fun j x => G x ∧ E j x)
  linarith

theorem finiteExpectation_transfer {J : Type*} [Fintype J]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hwone : (∑ x, w x) = 1)
    (X A : Ω → ℝ) (Z : J → Ω → ℝ) (G : Ω → Prop)
    (e u V t : ℝ) (hthreshold : 0 ≤ u + e) (hV : 0 ≤ V)
    (hdom : ∀ x, X x ≤ A x)
    (hgood : ∀ x, G x → ∃ j, X x ≤ Z j x + e)
    (htail : ∀ j, finiteProbability w (fun x => G x ∧ u < Z j x) ≤ t)
    (hmoment : finiteExpectation w (fun x => A x ^ 2) ≤ V) :
    finiteExpectation w X ≤ u + e +
      Real.sqrt (V * (finiteProbability w (fun x => ¬ G x) + (Fintype.card J : ℝ) * t)) := by
  classical
  let B : Ω → Prop := fun x => ¬ G x ∨ ∃ j, u < Z j x
  have hB : finiteProbability w B ≤
      finiteProbability w (fun x => ¬ G x) + (Fintype.card J : ℝ) * t := by
    have hu := finiteProbability_bad_family w hw G (fun j x => u < Z j x)
    have hs := sum_le_sum (s := (univ : Finset J)) (fun j _ => htail j)
    simp only [sum_const, card_univ, nsmul_eq_mul] at hs
    exact hu.trans (by linarith)
  have hpoint (x : Ω) : X x ≤ u + e + (if B x then A x else 0) := by
    by_cases hb : B x
    · simp only [hb, ite_true]
      linarith [hdom x]
    · have hg : G x := by
        by_contra hng
        exact hb (Or.inl hng)
      obtain ⟨j, hj⟩ := hgood x hg
      have hz : Z j x ≤ u := by
        by_contra hzu
        exact hb (Or.inr ⟨j, lt_of_not_ge hzu⟩)
      simp only [hb, ite_false, add_zero]
      linarith
  have hE := finiteExpectation_mono w hw hpoint
  rw [finiteExpectation_add, finiteExpectation_const w hwone] at hE
  have hcs := finiteExpectation_indicator_cs w A hw B
  have hmul : finiteExpectation w (fun x => A x ^ 2) * finiteProbability w B ≤
      V * (finiteProbability w (fun x => ¬ G x) + (Fintype.card J : ℝ) * t) :=
    mul_le_mul hmoment hB (finiteProbability_nonneg w hw B) hV
  have hsqrt := Real.sqrt_le_sqrt hmul
  linarith

end ProbabilityTransfer

section CutFamily

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def kernelCutMaximum (K : ι → ι → ℝ) : ℝ :=
  (univ : Finset ((ι → Bool) × (ι → Bool))).sup' univ_nonempty
    (fun st => |realBilinear K (fun i => cutSign (st.1 i)) (fun j => cutSign (st.2 j))|)

theorem kernelCutMaximum_le (K : ι → ι → ℝ) (C : ℝ)
    (hC : ∀ s t : ι → Bool,
      |realBilinear K (fun i => cutSign (s i)) (fun j => cutSign (t j))| ≤ C) :
    kernelCutMaximum K ≤ C := by
  apply Finset.sup'_le
  intro st _
  exact hC st.1 st.2

theorem kernelCutMaximum_nonneg (K : ι → ι → ℝ) : 0 ≤ kernelCutMaximum K := by
  exact (abs_nonneg _).trans (Finset.le_sup'
    (fun st : (ι → Bool) × (ι → Bool) =>
      |realBilinear K (fun i => cutSign (st.1 i)) (fun j => cutSign (st.2 j))|)
    (mem_univ ((fun _ => false), (fun _ => false))))

theorem kernelCutMaximum_le_absolute_mass (K : ι → ι → ℝ) :
    kernelCutMaximum K ≤ ∑ i, ∑ j, |K i j| := by
  apply kernelCutMaximum_le
  intro s t
  unfold realBilinear
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp [abs_mul, abs_cutSign]

abbrev ColumnSample (m : ℕ) := (Fin m → ι) × (Fin m → Bool)

omit [DecidableEq ι] in
theorem card_columnSample (m : ℕ) :
    Fintype.card (ColumnSample (ι := ι) m) = (2 * Fintype.card ι) ^ m := by
  simp only [ColumnSample, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool]
  rw [← Nat.mul_pow, Nat.mul_comm]

noncomputable def columnSampleResponse {m : ℕ} (K : ι → ι → ℝ)
    (s : ColumnSample (ι := ι) m) (i : ι) : ℝ :=
  responseSign (∑ a, K i (s.1 a) * cutSign (s.2 a))

noncomputable def columnSampleResidual {m : ℕ} (K : ι → ι → ℝ)
    (s : ColumnSample (ι := ι) m) : ℝ :=
  residualColumnBound K (univ.image s.1) (columnSampleResponse K s)

theorem kernelCutMaximum_sample_bound [Nonempty ι] (K : ι → ι → ℝ)
    (hsym : ∀ i j, K i j = K j i) (d Q : ℝ)
    (hrow : ∀ i, (∑ j, |K i j|) ≤ d) (hsquare : (∑ i, ∑ j, K i j ^ 2) ≤ Q)
    (m : ℕ) (hm : 0 < m) :
    ∃ s : ColumnSample (ι := ι) m, kernelCutMaximum K ≤ columnSampleResidual K s +
      (2 * Real.sqrt ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) / m * Q)) + 2 * m * d) := by
  obtain ⟨δ, σ, _, hσ⟩ := exists_small_column_skeleton K hsym d hrow m hm
  refine ⟨(σ, fun a => δ (σ a)), ?_⟩
  have hc := kernelCutMaximum_le K _ hσ
  have hmult : (Fintype.card ι : ℝ) *
      ((Fintype.card ι : ℝ) / m * ∑ i, ∑ j, K i j ^ 2) ≤
        (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) / m * Q) := by
    gcongr
  have hsqrt := Real.sqrt_le_sqrt hmult
  change kernelCutMaximum K ≤
    residualColumnBound K (univ.image σ) (sampledResponse K (fun j => cutSign (δ j)) σ) + _
  linarith

noncomputable def kernelCutNorm (K : ι → ι → ℝ) : ℝ :=
  kernelCutMaximum K / Fintype.card ι

noncomputable def kernelAbsoluteMass (K : ι → ι → ℝ) : ℝ :=
  (∑ i, ∑ j, |K i j|) / Fintype.card ι

noncomputable def columnSampleNorm {m : ℕ} (K : ι → ι → ℝ)
    (s : ColumnSample (ι := ι) m) : ℝ := columnSampleResidual K s / Fintype.card ι

noncomputable def samplingError (d Q : ℝ) (m : ℕ) : ℝ :=
  (2 * Real.sqrt ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) / m * Q)) +
    2 * m * d) / Fintype.card ι

theorem kernelCutNorm_le_absolute_mass (K : ι → ι → ℝ) :
    kernelCutNorm K ≤ kernelAbsoluteMass K :=
  div_le_div_of_nonneg_right (kernelCutMaximum_le_absolute_mass K) (Nat.cast_nonneg _)

theorem kernelCutNorm_sample_bound [Nonempty ι] (K : ι → ι → ℝ)
    (hsym : ∀ i j, K i j = K j i) (d Q : ℝ)
    (hrow : ∀ i, (∑ j, |K i j|) ≤ d) (hsquare : (∑ i, ∑ j, K i j ^ 2) ≤ Q)
    (m : ℕ) (hm : 0 < m) :
    ∃ s : ColumnSample (ι := ι) m,
      kernelCutNorm K ≤ columnSampleNorm K s + samplingError (ι := ι) d Q m := by
  obtain ⟨s, hs⟩ := kernelCutMaximum_sample_bound K hsym d Q hrow hsquare m hm
  refine ⟨s, ?_⟩
  have hh := div_le_div_of_nonneg_right hs (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)
  simpa only [kernelCutNorm, columnSampleNorm, samplingError, add_div] using hh

end CutFamily

section RandomMatrix

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]


theorem randomMatrix_sampling_transfer
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hwone : (∑ x, w x) = 1)
    (K : Ω → ι → ι → ℝ) (G : Ω → Prop) (d Q u V t : ℝ)
    (m : ℕ) (hm : 0 < m) (hV : 0 ≤ V)
    (hthreshold : 0 ≤ u + samplingError (ι := ι) d Q m)
    (hsym : ∀ x, G x → ∀ i j, K x i j = K x j i)
    (hrow : ∀ x, G x → ∀ i, (∑ j, |K x i j|) ≤ d)
    (hsquare : ∀ x, G x → (∑ i, ∑ j, K x i j ^ 2) ≤ Q)
    (htail : ∀ s : ColumnSample (ι := ι) m,
      finiteProbability w (fun x => G x ∧ u < columnSampleNorm (K x) s) ≤ t)
    (hmoment : finiteExpectation w (fun x => kernelAbsoluteMass (K x) ^ 2) ≤ V) :
    finiteExpectation w (fun x => kernelCutNorm (K x)) ≤
      u + samplingError (ι := ι) d Q m +
        Real.sqrt (V * (finiteProbability w (fun x => ¬ G x) +
          (((2 * Fintype.card ι) ^ m : ℕ) : ℝ) * t)) := by
  have hh := finiteExpectation_transfer w hw hwone
    (fun x => kernelCutNorm (K x)) (fun x => kernelAbsoluteMass (K x))
    (fun s x => columnSampleNorm (K x) s) G
    (samplingError (ι := ι) d Q m) u V t hthreshold hV
    (fun x => kernelCutNorm_le_absolute_mass (K x))
    (fun x hx => kernelCutNorm_sample_bound (K x) (hsym x hx) d Q (hrow x hx) (hsquare x hx) m hm)
    htail hmoment
  simpa only [card_columnSample] using hh

end RandomMatrix

section KernelMoments

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem finiteExpectation_div (w f : Ω → ℝ) (c : ℝ) :
    finiteExpectation w (fun x => f x / c) = finiteExpectation w f / c := by
  simp only [div_eq_mul_inv, finiteExpectation_mul_const]

omit [DecidableEq ι] in
theorem kernelAbsoluteMass_sq_le_average_rows (K : ι → ι → ℝ) :
    kernelAbsoluteMass K ^ 2 ≤
      (∑ i, (∑ j, |K i j|) ^ 2) / Fintype.card ι := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ι)
    (fun _ => (1 : ℝ)) (fun i => ∑ j, |K i j|)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hcs
  unfold kernelAbsoluteMass
  calc
    _ = (∑ i, ∑ j, |K i j|) ^ 2 / (Fintype.card ι : ℝ) ^ 2 := div_pow _ _ _
    _ ≤ ((Fintype.card ι : ℝ) * ∑ i, (∑ j, |K i j|) ^ 2) /
        (Fintype.card ι : ℝ) ^ 2 := div_le_div_of_nonneg_right hcs (sq_nonneg _)
    _ = _ := by field_simp

omit [DecidableEq ι] in
theorem kernelAbsoluteMass_second_moment
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (K : Ω → ι → ι → ℝ) (V : ℝ)
    (hrow : ∀ i, finiteExpectation w (fun x => (∑ j, |K x i j|) ^ 2) ≤ V) :
    finiteExpectation w (fun x => kernelAbsoluteMass (K x) ^ 2) ≤ V := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ finiteExpectation w
        (fun x => (∑ i, (∑ j, |K x i j|) ^ 2) / Fintype.card ι) :=
      finiteExpectation_mono w hw (fun x => kernelAbsoluteMass_sq_le_average_rows (K x))
    _ = (∑ i, finiteExpectation w (fun x => (∑ j, |K x i j|) ^ 2)) /
        Fintype.card ι := by rw [finiteExpectation_div, finiteExpectation_sum]
    _ ≤ (∑ _i : ι, V) / Fintype.card ι :=
      div_le_div_of_nonneg_right (sum_le_sum (fun i _ => hrow i)) hN.le
    _ = V := by simp [hN.ne']

end KernelMoments

section SiteKernel

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype A]

def realizedSiteKernel (E : ι → ι → A → A → ℝ) (x : ι → A) (i j : ι) : ℝ :=
  E i j (x i) (x j)


theorem realizedSiteKernel_second_moment
    (p : ι → A → ℝ) (hp : ∀ i a, 0 ≤ p i a) (hpone : ∀ i, ∑ a, p i a = 1)
    (E H : ι → ι → A → A → ℝ)
    (hdom : ∀ i j a b, |E i j a b| ≤ H i j a b)
    (hdiag : ∀ i a, H i i a a = 0) (C q : ℝ)
    (hmean : ∀ i a, |siteRowMean p H i a| ≤ C)
    (hsquare : ∀ i, (∑ j, finiteExpectation (siteProductMass p)
      (fun x => H i j (x i) (x j) ^ 2)) ≤ q) :
    finiteExpectation (siteProductMass p)
      (fun x => kernelAbsoluteMass (realizedSiteKernel E x) ^ 2) ≤ C ^ 2 + q := by
  apply kernelAbsoluteMass_second_moment _ (siteProductMass_nonneg p hp)
  intro i
  have hrow : finiteExpectation (siteProductMass p) (fun x => siteRowSum H i x ^ 2) ≤
      C ^ 2 + q := by
    have hh := siteRow_sq_le p hp hpone H hdiag i C (hmean i)
    rw [siteRowSquareMass_eq_sum_entries p hpone H hdiag i] at hh
    linarith [hsquare i]
  refine (finiteExpectation_mono (siteProductMass p) (siteProductMass_nonneg p hp) ?_).trans hrow
  intro x
  have hsum : (∑ j, |realizedSiteKernel E x i j|) ≤ siteRowSum H i x :=
    sum_le_sum fun j _ => hdom i j (x i) (x j)
  exact sq_le_sq₀ (sum_nonneg fun _ _ => abs_nonneg _)
    ((sum_nonneg fun _ _ => abs_nonneg _).trans hsum) |>.mpr hsum


theorem siteKernel_sampling_transfer
    (p : ι → A → ℝ) (hp : ∀ i a, 0 ≤ p i a) (hpone : ∀ i, ∑ a, p i a = 1)
    (E H : ι → ι → A → A → ℝ) (G : (ι → A) → Prop)
    (hdom : ∀ i j a b, |E i j a b| ≤ H i j a b)
    (hdiag : ∀ i a, H i i a a = 0) (hsym : ∀ i j a b, E i j a b = E j i b a)
    (C q d Q u t : ℝ) (m : ℕ) (hm : 0 < m) (hq : 0 ≤ q)
    (hmean : ∀ i a, |siteRowMean p H i a| ≤ C)
    (hsquare : ∀ i, (∑ j, finiteExpectation (siteProductMass p)
      (fun x => H i j (x i) (x j) ^ 2)) ≤ q)
    (hthreshold : 0 ≤ u + samplingError (ι := ι) d Q m)
    (hrowG : ∀ x, G x → ∀ i, (∑ j, |E i j (x i) (x j)|) ≤ d)
    (hsquareG : ∀ x, G x → (∑ i, ∑ j, E i j (x i) (x j) ^ 2) ≤ Q)
    (htail : ∀ s : ColumnSample (ι := ι) m,
      finiteProbability (siteProductMass p)
        (fun x => G x ∧ u < columnSampleNorm (realizedSiteKernel E x) s) ≤ t) :
    finiteExpectation (siteProductMass p) (fun x => kernelCutNorm (realizedSiteKernel E x)) ≤
      u + samplingError (ι := ι) d Q m +
        Real.sqrt ((C ^ 2 + q) * (finiteProbability (siteProductMass p) (fun x => ¬ G x) +
          (((2 * Fintype.card ι) ^ m : ℕ) : ℝ) * t)) := by
  apply randomMatrix_sampling_transfer _ (siteProductMass_nonneg p hp) (siteProductMass_sum p hpone)
    (realizedSiteKernel E) G d Q u (C ^ 2 + q) t m hm (add_nonneg (sq_nonneg C) hq) hthreshold
  · intro x _ i j
    exact hsym i j (x i) (x j)
  · exact hrowG
  · exact hsquareG
  · exact htail
  · exact realizedSiteKernel_second_moment p hp hpone E H hdom hdiag C q hmean hsquare

end SiteKernel

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/EndpointScaleWindow.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter
open scoped Topology

theorem endpoint_scale_window {b : ℝ} (hb : 0 < b) :
    ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X →
      (9/10 : ℝ)*B ≤ Real.log X → Real.log X ≤ (5/2 : ℝ)*B →
      9 ≤ b*X ∧ (1/2 : ℝ)*B ≤ Real.log (b*X) ∧
        b*X ≤ Real.exp ((16/5 : ℝ)*B) := by
  have hlo : ∀ᶠ B : ℕ in atTop, -Real.log b ≤ (2/5 : ℝ)*B :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2/5)).eventually_ge_atTop _
  have hhi : ∀ᶠ B : ℕ in atTop, Real.log b ≤ (7/10 : ℝ)*B :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 7/10)).eventually_ge_atTop _
  filter_upwards [hlo,hhi,coefficient_support_window hb] with B hloB hhiB hw
  intro X hX hloglo hloghi
  have he : Real.log (b*X) = Real.log b+Real.log X := Real.log_mul hb.ne' hX.ne'
  refine ⟨(hw X hX hloglo).1,?_,?_⟩
  · rw [he]
    linarith
  · apply (Real.log_le_iff_le_exp (mul_pos hb hX)).mp
    rw [he]
    linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ComplexShortIntervalConsequences.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman.PublishedInputs

open Filter MeasureTheory
open scoped Topology

noncomputable def distanceError (M : ℝ) : ℝ := (1 + M) * Real.exp (-M)

noncomputable def shortLengthError (H : ℝ) : ℝ :=
  (Real.log (Real.log H) / Real.log H) ^ 2

noncomputable def longScaleError (X : ℝ) : ℝ :=
  (Real.log X) ^ (-(1 : ℝ) / 50)

theorem tendsto_distanceError : Tendsto distanceError atTop (𝓝 0) := by
  change Tendsto (fun M : ℝ => (1 + M) * Real.exp (-M)) atTop (𝓝 0)
  have hzero : Tendsto (fun M : ℝ => Real.exp (-M)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have hone : Tendsto (fun M : ℝ => M * Real.exp (-M)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  simpa [distanceError, add_mul] using hzero.add hone

theorem tendsto_shortLengthError : Tendsto shortLengthError atTop (𝓝 0) := by
  change Tendsto (fun H : ℝ => (Real.log (Real.log H) / Real.log H) ^ 2) atTop (𝓝 0)
  have hlog : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simpa [shortLengthError, Function.comp_def] using
    (hlog.comp Real.tendsto_log_atTop).pow 2

theorem tendsto_longScaleError : Tendsto longScaleError atTop (𝓝 0) := by
  change Tendsto (fun X : ℝ => (Real.log X) ^ (-(1 : ℝ) / 50)) atTop (𝓝 0)
  simpa only [longScaleError, neg_div, Function.comp_def] using
    (tendsto_rpow_neg_atTop (y := (1 : ℝ) / 50) (by norm_num)).comp
      Real.tendsto_log_atTop


theorem tendsto_complex_error {M H X : ℕ → ℝ}
    (hM : Tendsto M atTop atTop) (hH : Tendsto H atTop atTop)
    (hX : Tendsto X atTop atTop) (C : ℝ) :
    Tendsto (fun n => C * (distanceError (M n) + shortLengthError (H n) +
      longScaleError (X n))) atTop (𝓝 0) := by
  simpa using (((tendsto_distanceError.comp hM).add
    (tendsto_shortLengthError.comp hH)).add
      (tendsto_longScaleError.comp hX)).const_mul C


theorem complexShortAverage_eventually_eventually (hMRT : ComplexShortIntervalInput)
    (f : ℕ → ℕ → ArithmeticFunction ℂ)
    (hmult : ∀ B n, (f B n).IsMultiplicative)
    (hf : ∀ B n k, ‖f B n k‖ ≤ 1)
    (H : ℕ → ℝ) (X : ℕ → ℕ → ℝ)
    (hH : Tendsto H atTop atTop)
    (hX : ∀ B, Tendsto (X B) atTop atTop)
    (hdistance : ∀ B, Tendsto (fun n => minimumDistance (f B n) (X B n))
      atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      (1 / X B n) * (∫ z in X B n..2 * X B n,
        ‖complexShortAverage (f B n) (H B) z‖ ^ 2) < ε := by
  obtain ⟨C, _, hbound⟩ := hMRT
  intro ε hε
  have hlarge : ∀ᶠ B in atTop, 10 ≤ H B :=
    hH.eventually (eventually_ge_atTop 10)
  have hshort : ∀ᶠ B in atTop, C * shortLengthError (H B) < ε / 3 := by
    have ht := (tendsto_shortLengthError.comp hH).const_mul C
    exact ht.eventually (gt_mem_nhds (by simpa using div_pos hε (by norm_num : (0 : ℝ) < 3)))
  filter_upwards [hlarge, hshort] with B hB hBshort
  have hlength : ∀ᶠ n in atTop, H B ≤ X B n :=
    (hX B).eventually (eventually_ge_atTop (H B))
  have hdist : ∀ᶠ n in atTop,
      C * distanceError (minimumDistance (f B n) (X B n)) < ε / 3 := by
    have ht := (tendsto_distanceError.comp (hdistance B)).const_mul C
    exact ht.eventually (gt_mem_nhds (by simpa using div_pos hε (by norm_num : (0 : ℝ) < 3)))
  have hlong : ∀ᶠ n in atTop, C * longScaleError (X B n) < ε / 3 := by
    have ht := (tendsto_longScaleError.comp (hX B)).const_mul C
    exact ht.eventually (gt_mem_nhds (by simpa using div_pos hε (by norm_num : (0 : ℝ) < 3)))
  filter_upwards [hlength, hdist, hlong] with n hn hndist hnlong
  have hb := hbound (f B n) (hmult B n) (hf B n) (H B) (X B n) hB hn
  change (1 / X B n) * (∫ z in X B n..2 * X B n,
    ‖complexShortAverage (f B n) (H B) z‖ ^ 2) ≤
      C * (distanceError (minimumDistance (f B n) (X B n)) +
        shortLengthError (H B) + longScaleError (X B n)) at hb
  nlinarith

end JointDickman.PublishedInputs

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ShortIntervalConsequences.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman.PublishedInputs

open Filter MeasureTheory
open scoped Topology

theorem measurable_realShortAverage (f : ArithmeticFunction ℝ) (H : ℝ) :
    Measurable (realShortAverage f H) := by
  have hm : Measurable (fun p : ℕ × ℕ => ∑ n ∈ Finset.Ioc p.1 p.2, f n) :=
    measurable_of_countable _
  exact (hm.comp (Nat.measurable_floor.prodMk
    (measurable_id.add_const H).nat_floor)).div_const H

theorem abs_realShortAverage_le (f : ArithmeticFunction ℝ)
    (hf : ∀ n : ℕ, |f n| ≤ 1) {H z b : ℝ} (hH : 0 < H) (hz : z ≤ b) :
    |realShortAverage f H z| ≤ (⌊b + H⌋₊ : ℝ) / H := by
  rw [realShortAverage, abs_div, abs_of_pos hH]
  apply div_le_div_of_nonneg_right _ hH.le
  calc
    |∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊z + H⌋₊, f n| ≤
        ∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊z + H⌋₊, |f n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Ioc ⌊z⌋₊ ⌊z + H⌋₊, (1 : ℝ) :=
      Finset.sum_le_sum fun n _ => hf n
    _ = ((Finset.Ioc ⌊z⌋₊ ⌊z + H⌋₊).card : ℝ) := by simp
    _ ≤ (⌊b + H⌋₊ : ℝ) := by
      exact_mod_cast (show (Finset.Ioc ⌊z⌋₊ ⌊z + H⌋₊).card ≤ ⌊b + H⌋₊ from by
        simpa only [Nat.card_Ioc] using (Nat.sub_le ⌊z + H⌋₊ ⌊z⌋₊).trans
          (Nat.floor_mono (by linarith : z + H ≤ b + H)))

theorem realShortAverage_sub_sq_integrable (f : ArithmeticFunction ℝ)
    (hf : ∀ n : ℕ, |f n| ≤ 1) {H : ℝ} (hH : 0 < H) (c a b : ℝ) :
    IntervalIntegrable (fun z => (realShortAverage f H z - c) ^ 2) volume a b := by
  let K : ℝ := (⌊max a b + H⌋₊ : ℝ) / H + |c|
  have hm := ((measurable_realShortAverage f H).sub_const c).pow_const 2
  refine (intervalIntegrable_const (c := K ^ 2)).mono_fun' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with z hz
  have hz' : z ≤ max a b := hz.2
  have hbound : |realShortAverage f H z - c| ≤ K :=
    (abs_sub _ _).trans (add_le_add (abs_realShortAverage_le f hf hH hz') le_rfl)
  simpa only [Real.norm_eq_abs, abs_pow, sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) hbound 2

noncomputable def centeredCombination {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (f : ι → ArithmeticFunction ℝ) (H X z : ℝ) : ℝ :=
  ∑ i ∈ s, c i * (realShortAverage (f i) H z - realLongAverage (f i) X)

noncomputable def shortCombination {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (f : ι → ArithmeticFunction ℝ) (H z : ℝ) : ℝ :=
  ∑ i ∈ s, c i * realShortAverage (f i) H z

noncomputable def longCombination {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (f : ι → ArithmeticFunction ℝ) (X : ℝ) : ℝ :=
  ∑ i ∈ s, c i * realLongAverage (f i) X

theorem shortCombination_eq_centered_add_long {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (f : ι → ArithmeticFunction ℝ) (H X z : ℝ) :
    shortCombination s c f H z =
      centeredCombination s c f H X z + longCombination s c f X := by
  simp only [shortCombination, centeredCombination, longCombination, mul_sub,
    Finset.sum_sub_distrib]
  ring

theorem centeredCombination_sq_le {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (f : ι → ArithmeticFunction ℝ) (H X z : ℝ) :
    (centeredCombination s c f H X z) ^ 2 ≤
      (∑ i ∈ s, c i ^ 2) *
        ∑ i ∈ s, (realShortAverage (f i) H z - realLongAverage (f i) X) ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq s c
    (fun i => realShortAverage (f i) H z - realLongAverage (f i) X)

theorem measurable_centeredCombination {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (f : ι → ArithmeticFunction ℝ) (H X : ℝ) :
    Measurable (centeredCombination s c f H X) := by
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_realShortAverage (f i) H).sub_const _).const_mul _

theorem centeredCombination_sq_integrable {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (f : ι → ArithmeticFunction ℝ)
    (hf : ∀ i ∈ s, ∀ n : ℕ, |f i n| ≤ 1) {H : ℝ} (hH : 0 < H) (X : ℝ) :
    IntervalIntegrable (fun z => (centeredCombination s c f H X z) ^ 2)
      volume X (2 * X) := by
  have hsum : IntervalIntegrable
      (fun z => (∑ i ∈ s, c i ^ 2) *
        ∑ i ∈ s, (realShortAverage (f i) H z - realLongAverage (f i) X) ^ 2)
      volume X (2 * X) := by
    apply IntervalIntegrable.const_mul
    convert IntervalIntegrable.sum s (fun i hi =>
      realShortAverage_sub_sq_integrable (f i) (hf i hi) hH
        (realLongAverage (f i) X) X (2 * X)) using 1
    ext z
    simp only [Finset.sum_apply]
  apply hsum.mono_fun'
    (((measurable_centeredCombination s c f H X).pow_const 2).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun z => by
    simpa only [Real.norm_eq_abs, abs_pow, sq_abs] using
      centeredCombination_sq_le s c f H X z


theorem real_input_finite_combination_bound (hMR : RealShortIntervalInput) :
    ∃ r : ℝ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → ArithmeticFunction ℝ),
      (∀ i ∈ s, (f i).IsMultiplicative) →
      (∀ i ∈ s, ∀ n : ℕ, |f i n| ≤ 1) →
      ∀ H X : ℝ, 2 ≤ H → H ≤ X →
        (1 / X) * (∫ z in X..2 * X, (centeredCombination s c f H X z) ^ 2) ≤
          (∑ i ∈ s, c i ^ 2) * (s.card : ℝ) * r H := by
  obtain ⟨r, hr, hbound⟩ := hMR
  refine ⟨r, hr, ?_⟩
  intro ι s c f hmult hf H X hH hHX
  have hHpos : 0 < H := by linarith
  have hXpos : 0 < X := lt_of_lt_of_le hHpos hHX
  have hK : 0 ≤ ∑ i ∈ s, c i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hfi (i : ι) (hi : i ∈ s) : IntervalIntegrable
      (fun z => (realShortAverage (f i) H z - realLongAverage (f i) X) ^ 2)
      volume X (2 * X) := realShortAverage_sub_sq_integrable (f i) (hf i hi) hHpos _ _ _
  have hsum : IntervalIntegrable
      (fun z => (∑ i ∈ s, c i ^ 2) *
        ∑ i ∈ s, (realShortAverage (f i) H z - realLongAverage (f i) X) ^ 2)
      volume X (2 * X) := by
    simpa only [Finset.sum_apply] using
      (IntervalIntegrable.sum s hfi).const_mul (∑ i ∈ s, c i ^ 2)
  have hint := intervalIntegral.integral_mono (by linarith : X ≤ 2 * X)
    (centeredCombination_sq_integrable s c f hf hHpos X) hsum
    (centeredCombination_sq_le s c f H X)
  calc
    _ ≤ (1 / X) * ((∑ i ∈ s, c i ^ 2) *
        ∫ z in X..2 * X,
          ∑ i ∈ s, (realShortAverage (f i) H z - realLongAverage (f i) X) ^ 2) := by
      simpa only [intervalIntegral.integral_const_mul] using
        mul_le_mul_of_nonneg_left hint (by positivity : 0 ≤ 1 / X)
    _ = (∑ i ∈ s, c i ^ 2) *
        ∑ i ∈ s, (1 / X) *
          (∫ z in X..2 * X,
            (realShortAverage (f i) H z - realLongAverage (f i) X) ^ 2) := by
      rw [intervalIntegral.integral_finsetSum hfi, ← Finset.mul_sum]
      ring
    _ ≤ (∑ i ∈ s, c i ^ 2) * ∑ _i ∈ s, r H := by
      apply mul_le_mul_of_nonneg_left _ hK
      apply Finset.sum_le_sum
      intro i hi
      simpa only [sq_abs] using hbound (f i) (hmult i hi) (hf i hi) H X hH hHX
    _ = _ := by simp [mul_assoc]


theorem centeredCombination_tendsto_zero (hMR : RealShortIntervalInput)
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ℕ → ι → ArithmeticFunction ℝ)
    (hmult : ∀ k, ∀ i ∈ s, (f k i).IsMultiplicative)
    (hf : ∀ k, ∀ i ∈ s, ∀ n : ℕ, |f k i n| ≤ 1)
    (H X : ℕ → ℝ) (hH : Tendsto H atTop atTop)
    (hHX : ∀ᶠ n in atTop, H n ≤ X n) :
    Tendsto (fun n => (1 / X n) *
      (∫ z in X n..2 * X n, (centeredCombination s c (f n) (H n) (X n) z) ^ 2))
      atTop (𝓝 0) := by
  obtain ⟨r, hr, hbound⟩ := real_input_finite_combination_bound hMR
  have hlarge : ∀ᶠ n in atTop, 2 ≤ H n := hH.eventually (eventually_ge_atTop 2)
  have hlower : ∀ᶠ n in atTop, 0 ≤ (1 / X n) *
      (∫ z in X n..2 * X n, (centeredCombination s c (f n) (H n) (X n) z) ^ 2) := by
    filter_upwards [hlarge, hHX] with n hn hnX
    have hX : 0 < X n := by linarith
    apply mul_nonneg (by positivity)
    exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  have hupper := hlarge.and hHX |>.mono fun n hn =>
    hbound s c (f n) (hmult n) (hf n) (H n) (X n) hn.1 hn.2
  apply squeeze_zero' hlower hupper
  simpa using (tendsto_const_nhds.mul (hr.comp hH) :
    Tendsto (fun n => ((∑ i ∈ s, c i ^ 2) * (s.card : ℝ)) * r (H n)) atTop
      (𝓝 (((∑ i ∈ s, c i ^ 2) * (s.card : ℝ)) * 0)))

theorem meanSquare_add_const_le {u : ℝ → ℝ} (hu : Measurable u)
    {X : ℝ} (hX : 0 < X)
    (huint : IntervalIntegrable (fun z => u z ^ 2) volume X (2 * X)) (a : ℝ) :
    (1 / X) * (∫ z in X..2 * X, (u z + a) ^ 2) ≤
      2 * ((1 / X) * (∫ z in X..2 * X, u z ^ 2)) + 2 * a ^ 2 := by
  have hpoint (z : ℝ) : (u z + a) ^ 2 ≤ 2 * u z ^ 2 + 2 * a ^ 2 := by
    nlinarith [sq_nonneg (u z - a)]
  have hrhs : IntervalIntegrable (fun z => 2 * u z ^ 2 + 2 * a ^ 2)
      volume X (2 * X) := (huint.const_mul 2).add intervalIntegrable_const
  have hlhs : IntervalIntegrable (fun z => (u z + a) ^ 2)
      volume X (2 * X) := hrhs.mono_fun' (((hu.add_const a).pow_const 2).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z => by
          simpa only [Real.norm_eq_abs, abs_pow, sq_abs] using hpoint z)
  have hmono := intervalIntegral.integral_mono (by linarith : X ≤ 2 * X)
    hlhs hrhs hpoint
  have h := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 1 / X)
  rw [intervalIntegral.integral_add (huint.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at h
  convert h using 1
  field_simp
  ring


theorem shortCombination_tendsto_zero (hMR : RealShortIntervalInput)
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ℕ → ι → ArithmeticFunction ℝ)
    (hmult : ∀ k, ∀ i ∈ s, (f k i).IsMultiplicative)
    (hf : ∀ k, ∀ i ∈ s, ∀ n : ℕ, |f k i n| ≤ 1)
    (H X : ℕ → ℝ) (hH : Tendsto H atTop atTop)
    (hHX : ∀ᶠ n in atTop, H n ≤ X n)
    (hlong : Tendsto (fun n => longCombination s c (f n) (X n)) atTop (𝓝 0)) :
    Tendsto (fun n => (1 / X n) *
      (∫ z in X n..2 * X n, (shortCombination s c (f n) (H n) z) ^ 2))
      atTop (𝓝 0) := by
  have hcenter := centeredCombination_tendsto_zero hMR s c f hmult hf H X hH hHX
  have hlarge : ∀ᶠ n in atTop, 2 ≤ H n := hH.eventually (eventually_ge_atTop 2)
  have hlower : ∀ᶠ n in atTop, 0 ≤ (1 / X n) *
      (∫ z in X n..2 * X n, (shortCombination s c (f n) (H n) z) ^ 2) := by
    filter_upwards [hlarge, hHX] with n hn hnX
    have hX : 0 < X n := by linarith
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _)
  have hupper : ∀ᶠ n in atTop,
      (1 / X n) * (∫ z in X n..2 * X n, (shortCombination s c (f n) (H n) z) ^ 2) ≤
        2 * ((1 / X n) *
          (∫ z in X n..2 * X n, (centeredCombination s c (f n) (H n) (X n) z) ^ 2)) +
          2 * longCombination s c (f n) (X n) ^ 2 := by
    filter_upwards [hlarge, hHX] with n hn hnX
    have hX : 0 < X n := by linarith
    simpa only [← shortCombination_eq_centered_add_long] using
      meanSquare_add_const_le (measurable_centeredCombination s c (f n) (H n) (X n)) hX
        (centeredCombination_sq_integrable s c (f n) (hf n) (by linarith) (X n))
        (longCombination s c (f n) (X n))
  apply squeeze_zero' hlower hupper
  simpa using (hcenter.const_mul 2).add ((hlong.pow 2).const_mul 2)


theorem shortCombination_eventually_eventually (hMR : RealShortIntervalInput)
    {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ℕ → ℕ → ι → ArithmeticFunction ℝ)
    (hmult : ∀ B n, ∀ i ∈ s, (f B n i).IsMultiplicative)
    (hf : ∀ B n, ∀ i ∈ s, ∀ k : ℕ, |f B n i k| ≤ 1)
    (H : ℕ → ℝ) (X : ℕ → ℕ → ℝ) (hH : Tendsto H atTop atTop)
    (hHX : ∀ B, ∀ᶠ n in atTop, H B ≤ X B n)
    (hlong : ∀ B, Tendsto (fun n => longCombination s c (f B n) (X B n))
      atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      (1 / X B n) * (∫ z in X B n..2 * X B n,
        (shortCombination s c (f B n) (H B) z) ^ 2) < ε := by
  obtain ⟨r, hr, hbound⟩ := real_input_finite_combination_bound hMR
  intro ε hε
  have hlarge : ∀ᶠ B in atTop, 2 ≤ H B := hH.eventually (eventually_ge_atTop 2)
  have hrsmall : ∀ᶠ B in atTop,
      2 * ((∑ i ∈ s, c i ^ 2) * (s.card : ℝ) * r (H B)) < ε / 2 := by
    have ht := ((hr.comp hH).const_mul ((∑ i ∈ s, c i ^ 2) * (s.card : ℝ))).const_mul 2
    exact ht.eventually (gt_mem_nhds (by simpa using half_pos hε))
  filter_upwards [hlarge, hrsmall] with B hB hBr
  have hlongsmall : ∀ᶠ n in atTop,
      2 * longCombination s c (f B n) (X B n) ^ 2 < ε / 2 := by
    have ht := ((hlong B).pow 2).const_mul 2
    exact ht.eventually (gt_mem_nhds (by simpa using half_pos hε))
  filter_upwards [hHX B, hlongsmall] with n hn hnlong
  have hX : 0 < X B n := by linarith
  have hmean := meanSquare_add_const_le
    (measurable_centeredCombination s c (f B n) (H B) (X B n)) hX
    (centeredCombination_sq_integrable s c (f B n) (hf B n) (by linarith) (X B n))
    (longCombination s c (f B n) (X B n))
  have hb := hbound s c (f B n) (hmult B n) (hf B n) (H B) (X B n) hB hn
  simp only [← shortCombination_eq_centered_add_long] at hmean
  linarith

theorem shortCombination_sq_integrable {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (f : ι → ArithmeticFunction ℝ)
    (hf : ∀ i ∈ s, ∀ n : ℕ, |f i n| ≤ 1) {H : ℝ} (hH : 0 < H) (X : ℝ) :
    IntervalIntegrable (fun z => shortCombination s c f H z ^ 2)
      volume X (2 * X) := by
  have hc := centeredCombination_sq_integrable s c f hf hH X
  have hrhs : IntervalIntegrable
      (fun z => 2 * centeredCombination s c f H X z ^ 2 +
        2 * longCombination s c f X ^ 2) volume X (2 * X) :=
    (hc.const_mul 2).add intervalIntegrable_const
  have hm : Measurable (shortCombination s c f H) :=
    Finset.measurable_sum _ fun i _ =>
      (measurable_realShortAverage (f i) H).const_mul _
  apply hrhs.mono_fun' (hm.pow_const 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro z
  simp only [Real.norm_eq_abs, abs_pow, sq_abs]
  rw [shortCombination_eq_centered_add_long s c f H X z]
  nlinarith [sq_nonneg (centeredCombination s c f H X z - longCombination s c f X)]


noncomputable def complexShortCombination {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (f : ι → ArithmeticFunction ℝ) (H z : ℝ) : ℂ :=
  ∑ i ∈ s, c i * (realShortAverage (f i) H z : ℂ)

noncomputable def complexLongCombination {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (f : ι → ArithmeticFunction ℝ) (X : ℝ) : ℂ :=
  ∑ i ∈ s, c i * (realLongAverage (f i) X : ℂ)

theorem complexShortCombination_norm_sq {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (f : ι → ArithmeticFunction ℝ) (H z : ℝ) :
    ‖complexShortCombination s c f H z‖ ^ 2 =
      shortCombination s (fun i => (c i).re) f H z ^ 2 +
        shortCombination s (fun i => (c i).im) f H z ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [complexShortCombination, shortCombination, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, pow_two]

theorem complexShortCombination_energy {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (f : ι → ArithmeticFunction ℝ)
    (hf : ∀ i ∈ s, ∀ n : ℕ, |f i n| ≤ 1) {H : ℝ} (hH : 0 < H) (X : ℝ) :
    (1 / X) * (∫ z in X..2 * X, ‖complexShortCombination s c f H z‖ ^ 2) =
      (1 / X) * (∫ z in X..2 * X,
        shortCombination s (fun i => (c i).re) f H z ^ 2) +
      (1 / X) * (∫ z in X..2 * X,
        shortCombination s (fun i => (c i).im) f H z ^ 2) := by
  simp_rw [complexShortCombination_norm_sq]
  rw [intervalIntegral.integral_add
    (shortCombination_sq_integrable s _ f hf hH X)
    (shortCombination_sq_integrable s _ f hf hH X), mul_add]


theorem complexShortCombination_eventually_eventually (hMR : RealShortIntervalInput)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (f : ℕ → ℕ → ι → ArithmeticFunction ℝ)
    (hmult : ∀ B n, ∀ i ∈ s, (f B n i).IsMultiplicative)
    (hf : ∀ B n, ∀ i ∈ s, ∀ k : ℕ, |f B n i k| ≤ 1)
    (H : ℕ → ℝ) (X : ℕ → ℕ → ℝ) (hH : Tendsto H atTop atTop)
    (hHX : ∀ B, ∀ᶠ n in atTop, H B ≤ X B n)
    (hlong : ∀ B, Tendsto (fun n => complexLongCombination s c (f B n) (X B n))
      atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      (1 / X B n) * (∫ z in X B n..2 * X B n,
        ‖complexShortCombination s c (f B n) (H B) z‖ ^ 2) < ε := by
  have hlongre (B : ℕ) :
      Tendsto (fun n => longCombination s (fun i => (c i).re) (f B n) (X B n))
        atTop (𝓝 0) := by
    simpa [Function.comp_def, complexLongCombination, longCombination, Complex.mul_re] using (Complex.continuous_re.tendsto (0 : ℂ)).comp (hlong B)
  have hlongim (B : ℕ) :
      Tendsto (fun n => longCombination s (fun i => (c i).im) (f B n) (X B n))
        atTop (𝓝 0) := by
    simpa [Function.comp_def, complexLongCombination, longCombination, Complex.mul_im] using (Complex.continuous_im.tendsto (0 : ℂ)).comp (hlong B)
  intro ε hε
  have hre := shortCombination_eventually_eventually hMR s (fun i => (c i).re)
    f hmult hf H X hH hHX hlongre (ε / 2) (half_pos hε)
  have him := shortCombination_eventually_eventually hMR s (fun i => (c i).im)
    f hmult hf H X hH hHX hlongim (ε / 2) (half_pos hε)
  have hlarge : ∀ᶠ B in atTop, 2 ≤ H B := hH.eventually (eventually_ge_atTop 2)
  filter_upwards [hre, him, hlarge] with B hBre hBim hB
  filter_upwards [hBre, hBim] with n hnre hnim
  rw [complexShortCombination_energy s c (f B n) (hf B n) (by linarith)]
  linarith

end JointDickman.PublishedInputs

end OAI

end
