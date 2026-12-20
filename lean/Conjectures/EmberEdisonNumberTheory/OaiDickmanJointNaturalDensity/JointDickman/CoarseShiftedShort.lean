import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PerronTailDecay
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BlockOriginSum
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LaplaceMovingCutoff
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CountingKernelBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SquarefreeLSeriesBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SubsetPairTests
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeAgreementPolynomial
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SubsequencePositiveGraph
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleBigO
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FirstPairMassBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SingularSeriesMoments
import Mathlib.Algebra.BigOperators.Intervals

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoarseBinShort.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem unit_coarse_short_with_center
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hMP : PrimeProductMertensInput)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0))
    {m : ℕ} (hm : 0 < m) (d : Fin m)
    {q : ℕ} [NeZero q] (A scale H : ℕ → ℝ) (hA : ∀ B, 0 < A B)
    (hscale : Tendsto scale atTop atTop) (hH : Tendsto H atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop, ∀ r : (ZMod q)ˣ,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖unitProgressionBinAverage (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature m B d)) r (H B) z‖^2) < ε := by
  intro ε hε
  obtain ⟨P,hP⟩ := primeCoarseFeature_laplace_approximation hSD hSW hM hMP hm d
    (show 0 < ε/384 by positivity)
  have hpoly := unit_laplace_short_with_center hMR hMRT hKMT hM hJ ζ μ hmean
    auxiliaryPrimes auxiliaryPrimes_prime (range (P.natDegree+1)) P.coeff
    (q := q) A scale H hA hscale hH (ε/8) (by positivity)
  filter_upwards [hP,hpoly,hH.eventually_ge_atTop 1] with B hPB hpolyB hHB
  have herr := unit_prime_feature_error ζ hζ μ hμ (auxiliaryPrimes B) (auxiliaryPrimes_prime B)
    (primeCoarseFeature m B d)
    (fun x => ∑ v ∈ range (P.natDegree+1), P.coeff v*primeLaplaceFeature (auxiliaryPrimes B) B v x)
    hHB (hA B) scale hscale (q := q) (show 0 < ε/16 by positivity)
  have hX := hscale.const_mul_atTop (hA B)
  filter_upwards [hpolyB,herr,hX.eventually_gt_atTop 0] with n hpolyN herrN hXn
  intro r
  have he := unitProgressionBinAverage_energy_triangle
    (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
    (primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature m B d))
    (primeSiteWeight (auxiliaryPrimes B)
      (fun x => ∑ v ∈ range (P.natDegree+1), P.coeff v*primeLaplaceFeature (auxiliaryPrimes B) B v x))
    r (by linarith : 0 < H B) hXn
  have hp := hpolyN r
  have hr := herrN (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) r
  nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ResidueCoarseShort.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem fixed_residue_coarse_short_with_center
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hMP : PrimeProductMertensInput)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0))
    {m : ℕ} (hm : 0 < m) (b : Fin m)
    {d e : ℕ} (hd : 0 < d) [NeZero e] (a : ℕ) (ha : a.Coprime e)
    (A scale H : ℕ → ℝ) (hA : ∀ B, 0 < A B)
    (hscale : Tendsto scale atTop atTop) (hH : Tendsto H atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖residueBinAverage (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature m B b))
          ((d*a : ℕ) : ZMod (d*e)) (H B) z‖^2) < ε := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hH' : Tendsto (fun B => H B/(d : ℝ)) atTop atTop := by
    simpa only [div_eq_mul_inv,mul_comm] using hH.const_mul_atTop (inv_pos.mpr hdR)
  have hu := unit_coarse_short_with_center hMR hMRT hKMT hM hSD hSW hMP hJ ζ hζ μ hμ hmean hm b
    (q := e) (fun B => A B/d) scale (fun B => H B/d)
    (fun B => div_pos (hA B) hdR) hscale hH'
  have hbin := hscale.eventually (binLabel_eventually_mul_invariant J hJ
    (fun i : Fin (J-1) => i.val+1) (fun _ => by omega) ζ hd.ne')
  have hw := auxiliaryPrimeFeature_eventually_mul_fixed hd.ne' (fun B => primeCoarseFeature m B b)
  intro ε hε
  filter_upwards [hu ε hε,hH.eventually_gt_atTop 0,hw] with B hB hHB hwB
  have hX := hscale.const_mul_atTop (hA B)
  filter_upwards [hB,hbin,hX.eventually_gt_atTop 0] with n hn hbn hXn
  have he := residueBinAverage_dilate_energy_le
    (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
    (primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature m B b))
    (primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature m B b)) 1 hd e a
    ⟨by norm_num,by exact_mod_cast hd⟩ (fun k => by simpa only [one_mul] using hwB k) hbn hHB hXn
  have hh := hn (ZMod.unitOfCoprime a ha)
  have hxd : A B*scale n/(d : ℝ) = (A B/d)*scale n := by ring
  simp only [hxd] at he
  have hu' : (1/((A B/d)*scale n))*(∫ z in ((A B/d)*scale n)..2*((A B/d)*scale n),
      ‖residueBinAverage (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
        (primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature m B b))
        (a : ZMod e) (H B/d) z‖^2) < ε := by
    simpa only [← residueBinAverage_unit,ZMod.coe_unitOfCoprime] using hh
  exact he.trans_lt hu'

theorem all_residues_coarse_short_with_center
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hMP : PrimeProductMertensInput)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0))
    {m : ℕ} (hm : 0 < m) (b : Fin m)
    {q : ℕ} [NeZero q] (A scale H : ℕ → ℝ) (hA : ∀ B, 0 < A B)
    (hscale : Tendsto scale atTop atTop) (hH : Tendsto H atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop, ∀ r : ZMod q,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖residueBinAverage (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature m B b)) r (H B) z‖^2) < ε := by
  intro ε hε
  have hr (r : ZMod q) : ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖residueBinAverage (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature m B b)) r (H B) z‖^2) < ε := by
    obtain ⟨d,e,a,hd,he,hq,hr,ha⟩ := residue_fixed_divisor_representation r
    subst q
    let : NeZero e := ⟨he.ne'⟩
    rw [hr]
    exact fixed_residue_coarse_short_with_center hMR hMRT hKMT hM hSD hSW hMP hJ ζ hζ μ hμ hmean
      hm b hd a ha A scale H hA hscale hH ε hε
  filter_upwards [eventually_all.mpr hr] with B hB
  exact eventually_all.mpr hB

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/DiscreteShortEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem complexShortAverage_integer_cell (f : ArithmeticFunction ℂ) (H u : ℕ)
    {z : ℝ} (hz : (u : ℝ) < z ∧ z < (u : ℝ)+1) :
    complexShortAverage f H z = complexShortAverage f H u := by
  have hz0 : 0 ≤ z := (Nat.cast_nonneg u).trans hz.1.le
  have hf : ⌊z⌋₊ = u := (Nat.floor_eq_iff hz0).mpr ⟨hz.1.le,hz.2⟩
  have hfH : ⌊z+(H : ℝ)⌋₊ = u+H := by rw [Nat.floor_add_natCast hz0,hf]
  simp only [complexShortAverage,hf,hfH,Nat.floor_natCast,← Nat.cast_add]

theorem complexShortAverage_cell_integral (f : ArithmeticFunction ℂ) (H u : ℕ) :
    (∫ z in (u : ℝ)..(u+1 : ℕ), ‖complexShortAverage f H z‖^2) =
      ‖complexShortAverage f H u‖^2 := by
  calc
    _ = ∫ _z in (u : ℝ)..(u+1 : ℕ), ‖complexShortAverage f H u‖^2 := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_cast; omega)
      intro z hz
      exact congrArg (fun w : ℂ => ‖w‖^2)
        (complexShortAverage_integer_cell f H u (z := z) (by simpa using hz))
    _ = _ := by simp

theorem complexShortAverage_discrete_energy (f : ArithmeticFunction ℂ) {H : ℕ}
    (hH : 0 < H) (a b : ℕ) (hab : a ≤ b) :
    (∑ u ∈ Ico a b, ‖complexShortAverage f H u‖^2) =
      ∫ z in (a : ℝ)..(b : ℝ), ‖complexShortAverage f H z‖^2 := by
  have h := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := fun u : ℕ => (u : ℝ))
    (f := fun z => ‖complexShortAverage f (H : ℝ) z‖^2) (μ := volume) hab
    (fun u _ => by
      simpa only [Nat.cast_add,Nat.cast_one] using
        complexShortAverage_sq_integrable_any f (H := (H : ℝ)) (by exact_mod_cast hH) u (u+1))
  simpa only [complexShortAverage_cell_integral] using h

theorem residueBinAverage_discrete_energy {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (ζ : ι → ℂ) (μ : ℂ) (w : ArithmeticFunction ℝ)
    {q : ℕ} (r : ZMod q) {H : ℕ} (hH : 0 < H) (a b : ℕ) (hab : a ≤ b) :
    (∑ u ∈ Ico a b, ‖residueBinAverage E ζ μ w r H u‖^2) =
      ∫ z in (a : ℝ)..(b : ℝ), ‖residueBinAverage E ζ μ w r H z‖^2 := by
  let f : ArithmeticFunction ℂ := ⟨fun n => if (n : ZMod q) = r then
    (binLabel E ζ n-μ)*(w n : ℂ) else 0,by split_ifs <;> simp⟩
  exact complexShortAverage_discrete_energy f hH a b hab

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/FiniteConvolutionShift.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

noncomputable def finiteConvolution (K : ℕ → ℝ) (g : ℕ → ℂ) (N v : ℕ) : ℂ :=
  ∑ j ∈ range N, (K j : ℂ)*g (v+j)

noncomputable def finiteCoefficientVariation (K : ℕ → ℝ) (N : ℕ) : ℝ :=
  |K 0|+|K N|+∑ j ∈ range N, |K j-K (j+1)|

theorem finiteConvolution_step (K : ℕ → ℝ) (g : ℕ → ℂ) (N v : ℕ) :
    finiteConvolution K g (N+1) (v+1)-finiteConvolution K g (N+1) v =
      (K N : ℂ)*g (v+N+1)-(K 0 : ℂ)*g v+
        ∑ j ∈ range N, ((K j-K (j+1) : ℝ) : ℂ)*g (v+j+1) := by
  have h₁ : finiteConvolution K g (N+1) (v+1) =
      (∑ j ∈ range N, (K j : ℂ)*g (v+j+1))+(K N : ℂ)*g (v+N+1) := by
    simp [finiteConvolution,sum_range_succ,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  have h₂ : finiteConvolution K g (N+1) v =
      (∑ j ∈ range N, (K (j+1) : ℂ)*g (v+j+1))+(K 0 : ℂ)*g v := by
    rw [finiteConvolution,sum_range_succ']
    simp only [Nat.add_assoc,add_zero]
  rw [h₁,h₂]
  simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib]
  ring

theorem finiteConvolution_step_bound (K : ℕ → ℝ) (g : ℕ → ℂ) (N v : ℕ)
    {G : ℝ} (hG : ∀ n, ‖g n‖ ≤ G) :
    ‖finiteConvolution K g (N+1) (v+1)-finiteConvolution K g (N+1) v‖ ≤
      G*finiteCoefficientVariation K N := by
  rw [finiteConvolution_step]
  have hb (a : ℝ) (n : ℕ) : ‖(a : ℂ)*g n‖ ≤ |a| *G := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hG n) (abs_nonneg a)
  calc
    _ ≤ ‖(K N : ℂ)*g (v+N+1)-(K 0 : ℂ)*g v‖+
        ‖∑ j ∈ range N, ((K j-K (j+1) : ℝ) : ℂ)*g (v+j+1)‖ := norm_add_le _ _
    _ ≤ (|K N| *G+|K 0| *G)+∑ j ∈ range N, |K j-K (j+1)| *G := by
      apply add_le_add
      · exact (norm_sub_le _ _).trans (add_le_add (hb _ _) (hb _ _))
      · exact (norm_sum_le _ _).trans (sum_le_sum (fun j _ => hb _ _))
    _ = _ := by rw [← sum_mul]; unfold finiteCoefficientVariation; ring

theorem finiteConvolution_shift_bound (K : ℕ → ℝ) (g : ℕ → ℂ) (N v h : ℕ)
    {G : ℝ} (hG : ∀ n, ‖g n‖ ≤ G) :
    ‖finiteConvolution K g (N+1) (v+h)-finiteConvolution K g (N+1) v‖ ≤
      G*finiteCoefficientVariation K N*h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hs := finiteConvolution_step_bound K g N (v+h) hG
    calc
      _ ≤ ‖finiteConvolution K g (N+1) (v+h+1)-finiteConvolution K g (N+1) (v+h)‖+
          ‖finiteConvolution K g (N+1) (v+h)-finiteConvolution K g (N+1) v‖ := by
        convert norm_sub_le_norm_sub_add_norm_sub
          (finiteConvolution K g (N+1) (v+h+1))
          (finiteConvolution K g (N+1) (v+h)) (finiteConvolution K g (N+1) v) using 1
      _ ≤ G*finiteCoefficientVariation K N+G*finiteCoefficientVariation K N*h := add_le_add hs ih
      _ = _ := by push_cast; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/TruncatedCoefficientVariation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

noncomputable def cutLagWeight (H T : ℕ) (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  if H < j ∧ j < T then w j else 0

theorem cutLagWeight_variation (H T : ℕ) (w : ℕ → ℝ) {A L : ℝ}
    (hT : 0 < T) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hw : ∀ j, H < j → j < T → |w j| ≤ A/(T : ℝ))
    (hd : ∀ j, H < j → j+1 < T → |w j-w (j+1)| ≤ L/(T : ℝ)^2) :
    finiteCoefficientVariation (cutLagWeight H T w) T ≤ (2*A+L)/T := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hstep (j : ℕ) :
      |cutLagWeight H T w j-cutLagWeight H T w (j+1)| ≤
        L/(T : ℝ)^2+(if j=H then A/(T : ℝ) else 0)+
          (if j+1=T then A/(T : ℝ) else 0) := by
    have hleft : 0 ≤ (if j=H then A/(T : ℝ) else 0) := by positivity
    have hright : 0 ≤ (if j+1=T then A/(T : ℝ) else 0) := by positivity
    have hder : 0 ≤ L/(T : ℝ)^2 := by positivity
    unfold cutLagWeight
    by_cases hj : H < j ∧ j < T <;> by_cases hj' : H < j+1 ∧ j+1 < T
    · rw [ite_eq_left hj,ite_eq_left hj']
      exact (hd j hj.1 hj'.2).trans (by linarith)
    · rw [ite_eq_left hj,ite_eq_right hj',sub_zero]
      have he : j+1=T := by omega
      rw [ite_eq_left he]
      exact (hw j hj.1 hj.2).trans (by linarith)
    · rw [ite_eq_right hj,ite_eq_left hj',zero_sub,abs_neg]
      have he : j=H := by omega
      rw [ite_eq_left he]
      exact (hw (j+1) hj'.1 hj'.2).trans (by linarith)
    · rw [ite_eq_right hj,ite_eq_right hj',sub_self,abs_zero]
      positivity
  have hsumH : (∑ j ∈ range T, if j=H then A/(T : ℝ) else 0) ≤ A/T := by
    rw [sum_ite_eq']
    split_ifs
    · exact le_rfl
    · positivity
  have hsumT : (∑ j ∈ range T, if j+1=T then A/(T : ℝ) else 0) ≤ A/T := by
    have he (j : ℕ) : j+1=T ↔ j=T-1 := by omega
    simp only [he,sum_ite_eq']
    split_ifs
    · exact le_rfl
    · positivity
  have hsum := (sum_le_sum (fun j (_ : j ∈ range T) => hstep j)).trans
    (show (∑ j ∈ range T, (L/(T : ℝ)^2+(if j=H then A/(T : ℝ) else 0)+
      (if j+1=T then A/(T : ℝ) else 0))) ≤ (T : ℝ)*(L/(T : ℝ)^2)+A/T+A/T by
        rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
        exact add_le_add (add_le_add le_rfl hsumH) hsumT)
  have h0 : cutLagWeight H T w 0 = 0 := by simp [cutLagWeight]
  have hTT : cutLagWeight H T w T = 0 := by simp [cutLagWeight]
  rw [finiteCoefficientVariation,h0,hTT,abs_zero,zero_add,zero_add]
  apply hsum.trans_eq
  field_simp
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingLagVariation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem counting_lag_variation
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (P : MvPolynomial (Fin 4) ℝ) (d : Fin 4 →₀ ℕ)
    {m : ℕ} (hm : 0 < m) (c : ℕ → ℝ) (hc : c 0 = squarefreeLeadingConstant (1/2))
    (D : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ B : ℕ in atTop, ∀ (T H : ℕ) (σ : ℝ),
      0 < T → Real.log T ≤ (B : ℝ)/10 → η*T ≤ H → |σ| ≤ 3 → ∀ a b : Fin m,
      finiteCoefficientVariation (cutLagWeight H T
        (fun j => countingTermCoefficient P d m B j c D T σ a b/(j : ℝ))) T ≤ C/T := by
  obtain ⟨A,L,hA,hL,hreg⟩ := counting_normalized_coefficient_regular hM hMP P d hm c hc D hη
  refine ⟨2*A+L,by positivity,?_⟩
  filter_upwards [hreg] with B hB
  intro T H σ hT hlog hH hσ a b
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  let f := fun j => countingTermCoefficient P d m B j c D T σ a b
  have he (j : ℕ) : f j/(j : ℝ) = ((T : ℝ)/j*f j)/T := by field_simp
  have hj (j : ℕ) (hh : H < j) : η*(T : ℝ) ≤ j := hH.trans (by exact_mod_cast hh.le)
  apply cutLagWeight_variation H T _ hT hA hL
  · intro j hh _
    rw [he,abs_div,abs_of_pos hTr]
    exact div_le_div_of_nonneg_right (hB j j T σ hT1 hlog (hj j hh) (hj j hh) hσ a b).1 hTr.le
  · intro j hh _
    rw [he,he,← sub_div,abs_div,abs_of_pos hTr]
    have hj' : η*(T : ℝ) ≤ (j+1 : ℕ) := (hj j hh).trans (by norm_cast; omega)
    have hv := (hB j (j+1) T σ hT1 hlog (hj j hh) hj' hσ a b).2
    have habs : |(j : ℝ)-(j+1 : ℕ)| = 1 := by push_cast; ring_nf; norm_num
    rw [habs,mul_one] at hv
    exact (div_le_div_of_nonneg_right hv hTr.le).trans_eq (by ring)

theorem counting_lag_weight_bound
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (P : MvPolynomial (Fin 4) ℝ) (d : Fin 4 →₀ ℕ)
    {m : ℕ} (hm : 0 < m) (c : ℕ → ℝ) (hc : c 0 = squarefreeLeadingConstant (1/2))
    (D : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ B : ℕ in atTop, ∀ (T H : ℕ) (σ : ℝ),
      0 < T → Real.log T ≤ (B : ℝ)/10 → η*T ≤ H → |σ| ≤ 3 → ∀ (a b : Fin m) (j : ℕ),
      |cutLagWeight H T (fun k => countingTermCoefficient P d m B k c D T σ a b/(k : ℝ)) j| ≤ A/T := by
  obtain ⟨A,hA,hbound⟩ := countingTermCoefficient_bounded hM hMP P d hm c hc D
  refine ⟨A/η,by positivity,?_⟩
  filter_upwards [hbound] with B hB
  intro T H σ hT hlog hH hσ a b j
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  unfold cutLagWeight
  split_ifs with hj
  · have hjr : η*(T : ℝ) ≤ j := hH.trans (by exact_mod_cast hj.1.le)
    have hj0 : (0 : ℝ) < j := (mul_pos hη hTr).trans_le hjr
    rw [abs_div,abs_of_pos hj0]
    calc
      _ ≤ A/(j : ℝ) := div_le_div_of_nonneg_right (hB j T σ hT1 hlog hσ a b) hj0.le
      _ ≤ A/(η*T) := div_le_div_of_nonneg_left hA (mul_pos hη hTr) hjr
      _ = _ := by ring
  · rw [abs_zero]
    positivity

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/FiniteWeightedCoefficient.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset
open scoped Classical

noncomputable def finiteWeightedCoefficient (f : ArithmeticFunction ℂ)
    (E : Finset ℕ) (w : ℕ → ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => f n*(finitePrimeWeight E w n:ℂ),by simp⟩

lemma finiteWeightedCoefficient_multiplicative (f : ArithmeticFunction ℂ)
    (hf : f.IsMultiplicative) {E : Finset ℕ} (hE : ∀ p ∈ E, p.Prime) (w : ℕ → ℝ) :
    (finiteWeightedCoefficient f E w).IsMultiplicative := by
  have hw := finitePrimeWeight_multiplicative hE w
  refine ⟨?_,?_⟩
  · change f 1*(finitePrimeWeight E w 1:ℂ)=1
    rw [hf.1,hw.1]
    simp
  · intro m n hcop
    change f (m*n)*(finitePrimeWeight E w (m*n):ℂ)=
      (f m*(finitePrimeWeight E w m:ℂ))*(f n*(finitePrimeWeight E w n:ℂ))
    rw [hf.2 hcop,hw.2 hcop,Complex.ofReal_mul]
    ring

lemma finiteWeightedCoefficient_norm (f : ArithmeticFunction ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {E : Finset ℕ} {w : ℕ → ℝ}
    (hw : ∀ p ∈ E, 0 ≤ w p ∧ w p ≤ 1) (n : ℕ) :
    ‖finiteWeightedCoefficient f E w n‖ ≤ 1 := by
  change ‖f n*(finitePrimeWeight E w n:ℂ)‖ ≤ 1
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (finitePrimeWeight_bounds hw n).1]
  exact (mul_le_mul (hf n) (finitePrimeWeight_bounds hw n).2
    (finitePrimeWeight_bounds hw n).1 zero_le_one).trans_eq (mul_one 1)

lemma finitePrimeWeight_prime_outside {E : Finset ℕ} (hE : ∀ p ∈ E, p.Prime)
    (w : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (hpE : p ∉ E) :
    finitePrimeWeight E w p = 1 := by
  simp only [finitePrimeWeight,ArithmeticFunction.coe_mk,hp.ne_zero,ite_false]
  apply prod_eq_one
  intro q hq
  apply ite_eq_right
  intro hd
  have he : q=p := ((Nat.dvd_prime hp).mp hd).resolve_left (hE q hq).ne_one
  exact hpE (he ▸ hq)

lemma finiteWeightedCoefficient_prime_outside {f : ArithmeticFunction ℂ}
    {E : Finset ℕ} (hE : ∀ p ∈ E, p.Prime) (w : ℕ → ℝ)
    {p : ℕ} (hp : p.Prime) (hpE : p ∉ E) :
    finiteWeightedCoefficient f E w p = f p := by
  change f p*(finitePrimeWeight E w p:ℂ)=f p
  rw [finitePrimeWeight_prime_outside hE w hp hpE]
  simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/HighCofactorWindow.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations PublishedInputs
open scoped Topology

theorem high_frequency_count_window {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (E : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ (N : ℕ) (a : ℝ), 1 ≤ a → K ≤ ⌊(N:ℝ)/a⌋₊ →
      ∀ f : ArithmeticFunction ℂ, f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      (∀ p : ℕ, p.Prime → p ∉ E → (p:ℝ) ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ)^c → f p = 1) →
      ∀ Q P : Finset ℕ, (∀ p ∈ Q, p.Prime) → (∀ p ∈ P, p.Prime) →
      ∀ t : ℝ, 2*(Real.log (⌊(2*N:ℝ)/a⌋₊:ℝ))^8 ≤ |t| →
        |t| ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ)^2 →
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
    (prime_agreement_distance_polynomial hc hc1 E 3 (by norm_num) (2*M+D))).and
    ((herr.eventually (eventually_lt_nhds (show 0<ε/2 by positivity))).and
    ((hlog.eventually (eventually_ge_atTop 1)).and hheight))
  obtain ⟨K₀,hK₀⟩ := eventually_atTop.mp hevent
  let K := max K₀ (max ⌈X₀⌉₊ 3)
  refine ⟨K,by dsimp [K]; omega,?_⟩
  intro N a ha hm f hf hfb heq Q P hQ hP t htlo hthi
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
    have hl8 : 1 ≤ (Real.log (n:ℝ))^8 := one_le_pow₀ hlogn
    have htri : |t| ≤ |v-t|+|v| := by
      calc
        _ = |(t-v)+v| := by congr 1; ring
        _ ≤ |t-v|+|v| := abs_add_le _ _
        _ = _ := by rw [abs_sub_comm]
    have hvlo : 1 ≤ |v| := by dsimp [n] at hv hl8; linarith
    have hvhi : |v| ≤ (n:ℝ)^(3:ℝ) := by
      have htri' : |v| ≤ |v-t|+|t| := by
        calc
          _ = |(v-t)+t| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
      rw [Real.rpow_ofNat]
      change |t| ≤ (n:ℝ)^2 at hthi
      nlinarith
    rw [halasz_distance_eq]
    exact hdis f hfb heq v hvlo hvhi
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
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/FiniteWeightCofactorWindow.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology

theorem finite_weight_count_window_logarithmic {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime) {ε : ℝ} (hε : 0 < ε) : ∃ T : ℝ, ∃ K : ℕ, 0 < T ∧ 2 ≤ K ∧
    ∀ (N : ℕ) (a : ℝ), 1 ≤ a → K ≤ ⌊(N:ℝ)/a⌋₊ →
      ∀ f : ArithmeticFunction ℂ, f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      (∀ p k : ℕ, p.Prime → (p:ℝ) ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ)^c →
        p^k ≤ ⌊(2*N:ℝ)/a⌋₊ → f (p^k) = 1) →
      (∀ D ∈ E.powerset, ∀ n : ℕ, 0 < n → f ((∏ p ∈ D,p)*n) = f n) →
      ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ (⌊(2*N:ℝ)/a⌋₊:ℝ)^c < (p:ℝ) ∧
        (p:ℝ) ≤ (⌊(N:ℝ)/a⌋₊:ℝ)) → Disjoint E P →
      ∀ w : ℕ → ℝ, (∀ p ∈ E, 0 ≤ w p ∧ w p ≤ 1) →
      ∀ t : ℝ, T ≤ |t| → |t| ≤ 3*(Real.log (⌊(N:ℝ)/a⌋₊:ℝ))^8 →
        ‖mrtCofactorPolynomial P (finiteWeightedCoefficient f E w) N a t‖ ≤ ε := by
  obtain ⟨T,hT,hprefix⟩ := finite_weight_count_prefix hc hc1 E hE (show 0<ε/5 by positivity)
  obtain ⟨K,hK⟩ := eventually_atTop.mp hprefix
  refine ⟨T,max K 2,hT,le_max_right _ _,?_⟩
  intro N a ha hm f hf hfb hsmall hinv P hP hdis w hw t htlo hthi
  let m := ⌊(N:ℝ)/a⌋₊
  let n := ⌊(2*N:ℝ)/a⌋₊
  have hm2 : 2 ≤ m := (le_max_right _ _).trans hm
  have hmr : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm2r : (2:ℝ) ≤ m := by exact_mod_cast hm2
  have hx : 2 ≤ (N:ℝ)/a := hm2r.trans (Nat.floor_le (by positivity))
  have hb := mrt_cofactor_bound_of_prefix P (finiteWeightedCoefficient f E w) N ha hx t (A := ε/5) (by positivity) (by
    intro k hk
    change k ∈ Icc m n at hk
    obtain ⟨hmk,hkn⟩ := mem_Icc.mp hk
    have hkr : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hkN : K ≤ k := (le_max_left _ _).trans (hm.trans hmk)
    have hknr : (k:ℝ) ≤ n := by exact_mod_cast hkn
    have hsmallk : ∀ p j : ℕ, p.Prime → (p:ℝ) ≤ (k:ℝ)^c → p^j ≤ k → f (p^j) = 1 := by
      intro p j hp hpc hpj
      exact hsmall p j hp (hpc.trans (Real.rpow_le_rpow hkr.le hknr hc.le)) (hpj.trans hkn)
    have hPk : ∀ p ∈ P, p.Prime ∧ (k:ℝ)^c < (p:ℝ)  := by
      intro p hp
      refine ⟨(hP p hp).1,?_⟩
      · exact (Real.rpow_le_rpow hkr.le hknr hc.le).trans_lt (hP p hp).2.1
    have hlogm : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
    have hlogk : Real.log (m:ℝ) ≤ Real.log (k:ℝ) :=
      Real.log_le_log hmr (by exact_mod_cast hmk)
    have htk : |t| ≤ 3*(Real.log (k:ℝ))^8 := hthi.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogm hlogk 8) (by norm_num))
    have hh := (div_le_iff₀ hkr).mp (hK k hkN f hf hfb hsmallk hinv P hPk hdis w hw t htlo htk)
    simpa only [halaszPowerPhase_eq_conj_twist,finiteWeightedCoefficient,ArithmeticFunction.coe_mk] using hh)
  exact hb.trans_eq (by ring)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingCandidateModel.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

theorem subsetKernelBilinear_const_mul (B : ℕ) (g h : Finset ℕ → ℝ)
    (K : Finset ℕ → Finset ℕ → ℝ) (c : ℝ) :
    subsetKernelBilinear B g h (fun S R => c*K S R) = c*subsetKernelBilinear B g h K := by
  unfold subsetKernelBilinear
  simp only [mul_sum]
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro R _
  ring

noncomputable def countingCandidateModel (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B L j : ℕ) (τ C : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (H : (Fin 4 →₀ ℕ) → ℕ) (T σ : ℝ)
    (S R : Finset ℕ) : ℝ :=
  (independentRootMean B L τ C*(singularSeries j/(j : ℝ)))*
    subsetPrimeModel B (fun x y => countingPrimeKernel P m B j c H T σ y x) S R

theorem countingCandidateModel_mean (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B L j : ℕ) (τ C : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (H : (Fin 4 →₀ ℕ) → ℕ) (T σ : ℝ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) :
    subsetKernelBilinear B (subsetSiteTest (auxiliaryPrimes B) g)
      (subsetSiteTest (auxiliaryPrimes B) h) (countingCandidateModel P m B L j τ C c H T σ) =
    independentRootMean B L τ C*((singularSeries j/(j : ℝ))*(∑ x, ∑ y,
      fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*h x*g y*
        countingPrimeKernel P m B j c H T σ x y)) := by
  unfold countingCandidateModel
  rw [subsetKernelBilinear_const_mul,subsetKernelBilinear_primeModel]
  rw [sum_comm]
  simp only [mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

theorem countingCandidateModel_bound (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B L j : ℕ) (τ C : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (H : (Fin 4 →₀ ℕ) → ℕ) (T σ K : ℝ)
    (hseries : 0 ≤ singularSeries j)
    (hK : ∀ x y, |countingPrimeKernel P m B j c H T σ x y| ≤ K)
    (S R : Finset ℕ) :
    |countingCandidateModel P m B L j τ C c H T σ S R| ≤
      (independentRootMean B L τ C*(singularSeries j/(j : ℝ)))*K := by
  unfold countingCandidateModel subsetPrimeModel
  rw [abs_mul,abs_of_nonneg (mul_nonneg (independentRootMean_nonneg ..)
    (div_nonneg hseries (Nat.cast_nonneg _)))]
  exact mul_le_mul_of_nonneg_left (hK _ _) (mul_nonneg (independentRootMean_nonneg ..)
    (div_nonneg hseries (Nat.cast_nonneg _)))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingCandidateComparison.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem counting_candidate_feature_comparison
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    :
    ∃ Kr Kc : ℝ, 0 < Kr ∧ 0 < Kc ∧ ∀ L : ℕ, ∀ τ : ℝ, 0 < L → 0 < τ →
      ∃ er ec : ℕ → ℝ, (∀ B, 0 ≤ er B) ∧ (∀ B, 0 ≤ ec B) ∧
        Tendsto er atTop (𝓝 0) ∧ Tendsto ec atTop (𝓝 0) ∧
        ∀ η w δ : ℝ, 0 < η → 0 < w → 0 < δ →
        ∃ P : MvPolynomial (Fin 4) ℝ,
        ∃ c : (Fin 4 →₀ ℕ) → ℕ → ℝ,
        (∀ d, c d 0 = squarefreeLeadingConstant (1/2) ∧ 0 < c d 0) ∧
        ∃ D m : (Fin 4 →₀ ℕ) → ℕ, (∀ d, 0 < m d) ∧
        ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M U V Q : ℕ),
          0 ≤ C → 0 < T → Real.log T ≤ (B : ℝ)/10 →
          (∏ p ∈ auxiliaryPrimes B,p) ≤ U → ⌊Real.exp (2*(B : ℝ))⌋₊ ≤ V →
          (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
            ⌊(17/4 : ℝ)*Real.exp ((k : ℝ)*Real.log 2)⌋₊ ≤ U) →
          (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
            ⌊(17/4 : ℝ)*(Real.exp ((k : ℝ)*Real.log 2)/T)⌋₊ ≤ V) →
          0 < Q → (B : ℝ)^(2/5 : ℝ) ≤ Q →
          ∀ i t : Fin M, i < t → H < t.val-i.val → t.val-i.val < T →
          (t.val-i.val)*Q ≤ B → η*T ≤ ((t.val-i.val : ℕ) : ℝ) →
          ∀ σ : ℝ, |σ| ≤ 3 →
          ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
          (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
          (T : ℝ)*|subsetKernelBilinear B (subsetSiteTest (auxiliaryPrimes B) g)
              (subsetSiteTest (auxiliaryPrimes B) h)
              (candidateSiteKernel B L T H M τ C (rampedCandidateCutoff B T w σ) i t)-
            subsetKernelBilinear B (subsetSiteTest (auxiliaryPrimes B) g)
              (subsetSiteTest (auxiliaryPrimes B) h)
              (countingCandidateModel P m B L (t.val-i.val) τ C c D T σ)| ≤
          independentRootMean B L τ C*
            ((T : ℝ)*(Kr*(er B+Real.exp (-(1/10 : ℝ)*C))*
                amplificationArithmeticSum B (t.val-i.val) T U V (fun _ => 1) (fun _ => 1)+
              ((B : ℝ)*coefficientScale B)/(4*(auxiliaryCutoff B : ℝ))+
              Kc/T*singularFactor 24 (t.val-i.val)*(ec B+Real.exp (-(1/10 : ℝ)*C)))+
              ε B+δ*((T : ℝ)/((t.val-i.val : ℕ) : ℝ))*singularSeries (t.val-i.val)) ∧
          ∀ x y, |countingPrimeKernel P m B (t.val-i.val) c D T σ x y| ≤ C₀ := by
  obtain ⟨Kr,Kc,hKr,hKc,hcandidate⟩ := ramped_candidate_arithmetic_comparison hFord hM
  refine ⟨Kr,Kc,hKr,hKc,?_⟩
  intro L τ hL hτ
  obtain ⟨er,ec,her0,hec0,her,hec,hcandidate⟩ := hcandidate L τ hL hτ
  refine ⟨er,ec,her0,hec0,her,hec,?_⟩
  intro η w δ hη hw hδ
  obtain ⟨P,c,hc,D,m,hm,C₀,hC₀,ε,hε,hfeature⟩ :=
    counting_arithmetic_feature_comparison hSD hSW hM hMP hη hw δ hδ
  refine ⟨P,c,hc,D,m,hm,C₀,hC₀,ε,hε,?_⟩
  filter_upwards [hcandidate,hfeature] with B hb hf
  intro C T H M U V Q hC hT hlog hU hV hdyU hdyV hQ hcut i t hit hH hjT hscale hlag σ hσ g h hg hh
  let j := t.val-i.val
  have : NeZero j := ⟨Nat.ne_of_gt (Nat.sub_pos_of_lt hit)⟩
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have ha := hb C T H M U V hC hT hlog hU hV hdyU hdyV i t hit hH hjT w σ hw g h hg hh
  obtain ⟨hf,hbound⟩ := hf j Q hQ hscale hcut T hT1 hlog hlag σ hσ U V hdyU hdyV h g hh hg
  refine ⟨?_,hbound⟩
  rw [countingCandidateModel_mean]
  let A := subsetKernelBilinear B (subsetSiteTest (auxiliaryPrimes B) g)
    (subsetSiteTest (auxiliaryPrimes B) h)
    (candidateSiteKernel B L T H M τ C (rampedCandidateCutoff B T w σ) i t)
  let R := independentRootMean B L τ C
  let S := (singularSeries j/(j : ℝ))*(∑ x, ∑ y,
    fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*h x*g y*
      countingPrimeKernel P m B j c D T σ x y)
  let a := rampedAmplificationArithmeticSum B j T U V w σ h g
  have hR : 0 ≤ R := independentRootMean_nonneg ..
  have ht : |A-R*S| ≤ |A-R*a|+R*|a-S| := by
    have h := abs_sub_le A (R*a) (R*S)
    have he : |R*a-R*S| = R*|a-S| := by rw [← mul_sub,abs_mul,abs_of_nonneg hR]
    exact h.trans_eq (congrArg (fun z => |A-R*a|+z) he)
  calc
    _ = (T : ℝ)*|A-R*S| := rfl
    _ ≤ (T : ℝ)*|A-R*a|+R*((T : ℝ)*|a-S|) :=
      (mul_le_mul_of_nonneg_left ht hTr.le).trans_eq (by ring)
    _ ≤ (T : ℝ)*(R*(Kr*(er B+Real.exp (-(1/10 : ℝ)*C))*
                amplificationArithmeticSum B j T U V (fun _ => 1) (fun _ => 1)+
              ((B : ℝ)*coefficientScale B)/(4*(auxiliaryCutoff B : ℝ))+
              Kc/T*singularFactor 24 j*(ec B+Real.exp (-(1/10 : ℝ)*C))))+
        R*(ε B+δ*((T : ℝ)/j)*singularSeries j) :=
      (add_le_add) (mul_le_mul_of_nonneg_left ha hTr.le) (mul_le_mul_of_nonneg_left hf hR)
    _ = _ := by dsimp only [R,j]; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingErrorRate.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter
open scoped Topology

noncomputable def countingErrorRate (R Kr Kc Kp η : ℝ)
    (er ec ep ef : ℕ → ℝ) (B : ℕ) : ℝ :=
  R*(Kr*(er B+1)*|ep B|+
    (amplificationMultiplier B : ℝ)*(((B : ℝ)*coefficientScale B)/(4*(auxiliaryCutoff B : ℝ)))+
    Kc*ec B+|ef B|+(Kr*Kp/η)*er B)

theorem countingErrorRate_nonneg {R Kr Kc Kp η : ℝ}
    (hR : 0 ≤ R) (hKr : 0 ≤ Kr) (hKc : 0 ≤ Kc) (hKp : 0 ≤ Kp) (hη : 0 ≤ η)
    {er ec ep ef : ℕ → ℝ} (her : ∀ B, 0 ≤ er B) (hec : ∀ B, 0 ≤ ec B) (B : ℕ) :
    0 ≤ countingErrorRate R Kr Kc Kp η er ec ep ef B := by
  have hg : 0 ≤ (amplificationMultiplier B : ℝ)*
      (((B : ℝ)*coefficientScale B)/(4*(auxiliaryCutoff B : ℝ))) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (coefficientScale_nonneg _)) (by positivity))
  unfold countingErrorRate
  exact mul_nonneg hR (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (mul_nonneg (mul_nonneg hKr (by linarith [her B])) (abs_nonneg _)) hg)
    (mul_nonneg hKc (hec B))) (abs_nonneg _))
    (mul_nonneg (div_nonneg (mul_nonneg hKr hKp) hη) (her B)))

theorem countingErrorRate_tendsto (R Kr Kc Kp η : ℝ)
    {er ec ep ef : ℕ → ℝ} (her : Tendsto er atTop (𝓝 0))
    (hec : Tendsto ec atTop (𝓝 0)) (hep : Tendsto ep atTop (𝓝 0))
    (hef : Tendsto ef atTop (𝓝 0)) :
    Tendsto (countingErrorRate R Kr Kc Kp η er ec ep ef) atTop (𝓝 0) := by
  unfold countingErrorRate
  have hp := ((her.add_const 1).const_mul Kr).mul hep.abs
  have h := ((((hp.add amplification_gcd_rate_tendsto).add (hec.const_mul Kc)).add hef.abs).add
    (her.const_mul (Kr*Kp/η))).const_mul R
  simpa only [zero_add,add_zero,zero_mul,mul_zero,abs_zero] using h

theorem countingErrorProfile_bound {R Kr Kc Kp η er ec ep ef g δ q s : ℝ}
    (hR : 0 ≤ R) (hKr : 0 ≤ Kr) (her : 0 ≤ er) (hep : 0 ≤ ep)
    (hef : 0 ≤ ef) (hg : 0 ≤ g) (hq : q ≤ 1) (hs : 1 ≤ s) :
    R*(Kr*(er+q)*(ep+(Kp/η)*s)+g+Kc*s*(ec+q)+ef+(δ/η)*s) ≤
      (R*(Kr*(er+1)*ep+g+Kc*ec+ef+(Kr*Kp/η)*er)+
        R*(Kr*Kp/η+Kc)*q+R*δ/η)*s := by
  have hpos : 0 ≤ R*(Kr*ep*(er*(s-1)+(s-q))+(g+ef)*(s-1)) := by
    apply mul_nonneg hR
    exact add_nonneg
      (mul_nonneg (mul_nonneg hKr hep)
        (add_nonneg (mul_nonneg her (by linarith)) (by linarith)))
      (mul_nonneg (add_nonneg hg hef) (by linarith))
  have he : (R*(Kr*(er+1)*ep+g+Kc*ec+ef+(Kr*Kp/η)*er)+
        R*(Kr*Kp/η+Kc)*q+R*δ/η)*s-
      R*(Kr*(er+q)*(ep+(Kp/η)*s)+g+Kc*s*(ec+q)+ef+(δ/η)*s) =
      R*(Kr*ep*(er*(s-1)+(s-q))+(g+ef)*(s-1)) := by ring
  linarith only [hpos,he]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingErrorBound.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

theorem countingError_bound
    {T j η R r Kr Kc Kp er ec ep ef pa g G δ q s Sj x : ℝ}
    (hT : 0 < T) (hη : 0 < η) (hlag : η*T ≤ j)
    (hr : 0 ≤ r) (hrR : r ≤ R) (hKr : 0 ≤ Kr) (hKc : 0 ≤ Kc) (hKp : 0 ≤ Kp)
    (her : 0 ≤ er) (hec : 0 ≤ ec) (hG : 0 ≤ G) (hq0 : 0 ≤ q) (hq : q ≤ 1)
    (hδ : 0 ≤ δ) (hs : 1 ≤ s) (hSj : 0 ≤ Sj) (hSjs : Sj ≤ s)
    (hg : T*g ≤ G) (hp : T*pa ≤ ep+Kp*(T/j)*Sj)
    (hx : T*x ≤ r*(T*(Kr*(er+q)*pa+g+Kc/T*s*(ec+q))+ef+δ*(T/j)*Sj)) :
    T*x ≤ (R*(Kr*(er+1)*|ep|+G+Kc*ec+|ef|+(Kr*Kp/η)*er)+
      R*(Kr*Kp/η+Kc)*q+R*δ/η)*s := by
  have hj : 0 < j := (mul_pos hη hT).trans_le hlag
  have hR : 0 ≤ R := hr.trans hrR
  have hratio : T/j ≤ 1/η := (div_le_div_iff₀ hj hη).mpr (by nlinarith only [hlag])
  have hSJ : (T/j)*Sj ≤ s/η :=
    (mul_le_mul hratio hSjs hSj (by positivity)).trans_eq (by ring)
  have hpa : T*pa ≤ |ep|+(Kp/η)*s := by
    have he := mul_le_mul_of_nonneg_left hSJ hKp
    calc
      _ ≤ ep+Kp*((T/j)*Sj) := by simpa only [mul_assoc] using hp
      _ ≤ |ep|+Kp*(s/η) := add_le_add (le_abs_self _) he
      _ = _ := by ring
  let V := Kr*(er+q)*(|ep|+(Kp/η)*s)+G+Kc*s*(ec+q)+|ef|+(δ/η)*s
  have hraw : T*(Kr*(er+q)*pa+g+Kc/T*s*(ec+q))+ef+δ*(T/j)*Sj ≤ V := by
    have he : T*(Kr*(er+q)*pa+g+Kc/T*s*(ec+q))+ef+δ*(T/j)*Sj =
        Kr*(er+q)*(T*pa)+T*g+Kc*s*(ec+q)+ef+δ*((T/j)*Sj) := by
      field_simp
    rw [he]
    dsimp only [V]
    have hδS := mul_le_mul_of_nonneg_left hSJ hδ
    calc
      _ ≤ Kr*(er+q)*(|ep|+(Kp/η)*s)+G+Kc*s*(ec+q)+|ef|+δ*(s/η) := by
        exact add_le_add
          (add_le_add (add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left hpa (mul_nonneg hKr (add_nonneg her hq0))) hg)
            le_rfl) (le_abs_self ef)) hδS
      _ = _ := by ring
  have hV : 0 ≤ V := by
    dsimp [V]
    positivity
  calc
    T*x ≤ r*(T*(Kr*(er+q)*pa+g+Kc/T*s*(ec+q))+ef+δ*(T/j)*Sj) := hx
    _ ≤ r*V := mul_le_mul_of_nonneg_left hraw hr
    _ ≤ R*V := mul_le_mul_of_nonneg_right hrR hV
    _ ≤ _ := countingErrorProfile_bound hR hKr her (abs_nonneg _) (abs_nonneg _) hG hq hs

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingCandidateApproximation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem counting_candidate_approximation
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {L : ℕ} {τ η w δ : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hη : 0 < η) (hw : 0 < w) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ P : MvPolynomial (Fin 4) ℝ,
      ∃ c : (Fin 4 →₀ ℕ) → ℕ → ℝ,
      (∀ d, c d 0 = squarefreeLeadingConstant (1/2) ∧ 0 < c d 0) ∧
      ∃ D m : (Fin 4 →₀ ℕ) → ℕ, (∀ d, 0 < m d) ∧
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ ε : ℕ → ℝ, (∀ B, 0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M U V Q : ℕ),
        0 ≤ C → 0 < T → T ≤ amplificationMultiplier B → Real.log T ≤ (B : ℝ)/10 →
        (∏ p ∈ auxiliaryPrimes B,p) ≤ U → ⌊Real.exp (2*(B : ℝ))⌋₊ ≤ V →
        (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
          ⌊(17/4 : ℝ)*Real.exp ((k : ℝ)*Real.log 2)⌋₊ ≤ U) →
        (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
          ⌊(17/4 : ℝ)*(Real.exp ((k : ℝ)*Real.log 2)/T)⌋₊ ≤ V) →
        0 < Q → (B : ℝ)^(2/5 : ℝ) ≤ Q →
        ∀ i t : Fin M, i < t → H < t.val-i.val → t.val-i.val < T →
        (t.val-i.val)*Q ≤ B → η*T ≤ ((t.val-i.val : ℕ) : ℝ) →
        ∀ σ : ℝ, |σ| ≤ 3 →
        ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
        (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
        (T : ℝ)*|subsetKernelBilinear B (subsetSiteTest (auxiliaryPrimes B) g)
            (subsetSiteTest (auxiliaryPrimes B) h)
            (candidateSiteKernel B L T H M τ C (rampedCandidateCutoff B T w σ) i t)-
          subsetKernelBilinear B (subsetSiteTest (auxiliaryPrimes B) g)
            (subsetSiteTest (auxiliaryPrimes B) h)
            (countingCandidateModel P m B L (t.val-i.val) τ C c D T σ)| ≤
          (ε B+K*Real.exp (-(1/10 : ℝ)*C)+δ)*singularFactor 24 (t.val-i.val) ∧
        ∀ x y, |countingPrimeKernel P m B (t.val-i.val) c D T σ x y| ≤ C₀ := by
  obtain ⟨Kr,Kc,hKr,hKc,hcompare⟩ := counting_candidate_feature_comparison hFord hSD hSW hM hMP
  obtain ⟨er,ec,her0,hec0,her,hec,hcompare⟩ := hcompare L τ hL hτ
  obtain ⟨R,hR,hroot⟩ := independentRootMean_bounded hM
  obtain ⟨Kp,hKp,ep,hep,hpositive⟩ := amplification_positive_mass_bound hSD hSW hM hMP hη
  let δ₀ := δ*η/R
  have hδ₀ : 0 < δ₀ := div_pos (mul_pos hδ hη) hR
  obtain ⟨P,c,hc,D,m,hm,C₀,hC₀,ef,hef,hcompare⟩ := hcompare η w δ₀ hη hw hδ₀
  let K := R*(Kr*Kp/η+Kc)
  let ε := countingErrorRate R Kr Kc Kp η er ec ep ef
  refine ⟨K,by dsimp [K]; positivity,P,c,hc,D,m,hm,C₀,hC₀,ε,
    countingErrorRate_nonneg hR.le hKr.le hKc.le hKp hη.le her0 hec0,
    countingErrorRate_tendsto R Kr Kc Kp η her hec hep hef,?_⟩
  filter_upwards [hcompare,hpositive,hroot] with B hb hp hr
  intro C T H M U V Q hC hT hTcap hlog hU hV hdyU hdyV hQ hcut i t hit hH hjT hscale hlag σ hσ g h hg hh
  let j := t.val-i.val
  have hj : 0 < j := Nat.sub_pos_of_lt hit
  have : NeZero j := ⟨hj.ne'⟩
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨he,hbound⟩ := hb C T H M U V Q hC hT hlog hU hV hdyU hdyV hQ hcut
    i t hit hH hjT hscale hlag σ hσ g h hg hh
  have hpa := hp j Q hQ hscale hcut T hT1 hlog hlag U V hdyU hdyV
  refine ⟨?_,hbound⟩
  have hG : 0 ≤ (amplificationMultiplier B : ℝ)*
      (((B : ℝ)*coefficientScale B)/(4*(auxiliaryCutoff B : ℝ))) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (coefficientScale_nonneg _)) (by positivity))
  have hgcd : (T : ℝ)*(((B : ℝ)*coefficientScale B)/(4*(auxiliaryCutoff B : ℝ))) ≤
      (amplificationMultiplier B : ℝ)*(((B : ℝ)*coefficientScale B)/(4*(auxiliaryCutoff B : ℝ))) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hTcap)
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (coefficientScale_nonneg _)) (by positivity))
  have hq : Real.exp (-(1/10 : ℝ)*C) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he' := countingError_bound hTr hη hlag (independentRootMean_nonneg B L τ C)
    (hr L τ C) hKr.le hKc.le hKp (her0 B) (hec0 B) hG (Real.exp_pos _).le hq hδ₀.le
    (singularFactor_one_le (by norm_num) j) (singularSeries_bounds hMP j).1
    (singularSeries_le_singularFactor hMP hj) hgcd hpa he
  have hd : R*δ₀/η = δ := by dsimp [δ₀]; field_simp
  simpa only [hd,ε,countingErrorRate,K,j] using he'

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoarseDiscreteShort.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem residueBinAverage_discrete_energy_le {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (ζ : ι → ℂ) (μ : ℂ) (w : ArithmeticFunction ℝ)
    {q : ℕ} (r : ZMod q) {H : ℕ} (hH : 0 < H) (a b : ℕ) {X Y : ℝ}
    (hXY : X ≤ Y) (hXa : X ≤ a) (hbY : (b : ℝ) ≤ Y) :
    (∑ u ∈ Ico a b, ‖residueBinAverage E ζ μ w r H u‖^2) ≤
      ∫ z in X..Y, ‖residueBinAverage E ζ μ w r H z‖^2 := by
  let f : ArithmeticFunction ℂ := ⟨fun n => if (n : ZMod q) = r then
    (binLabel E ζ n-μ)*(w n : ℂ) else 0,by split_ifs <;> simp⟩
  by_cases hab : a ≤ b
  · rw [residueBinAverage_discrete_energy E ζ μ w r hH a b hab]
    exact intervalIntegral.integral_mono_interval hXa (by exact_mod_cast hab) hbY
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (complexShortAverage_sq_integrable_any f (by exact_mod_cast hH) X Y)
  · rw [Ico_eq_empty_of_le (by omega : b ≤ a),sum_empty]
    exact intervalIntegral.integral_nonneg hXY (fun _ _ => sq_nonneg _)

theorem all_residues_coarse_discrete_short
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hMP : PrimeProductMertensInput)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0))
    {m : ℕ} (hm : 0 < m) (b : Fin m)
    {q : ℕ} [NeZero q] (A scale : ℕ → ℝ) (H : ℕ → ℕ) (hA : ∀ B, 0 < A B)
    (hscale : Tendsto scale atTop atTop) (hH : Tendsto H atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop, ∀ r : ZMod q,
      (1/(A B*scale n))*(∑ u ∈ Ico ⌈A B*scale n⌉₊ ⌊2*(A B*scale n)⌋₊,
        ‖residueBinAverage (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature m B b)) r (H B) u‖^2) < ε := by
  have hshort := all_residues_coarse_short_with_center hMR hMRT hKMT hM hSD hSW hMP
    hJ ζ hζ μ hμ hmean hm b (q := q) A scale (fun B => (H B : ℝ)) hA hscale
    (tendsto_natCast_atTop_atTop.comp hH)
  intro ε hε
  filter_upwards [hshort ε hε,hH.eventually_gt_atTop 0] with B hB hHB
  filter_upwards [hB,(hscale.const_mul_atTop (hA B)).eventually_gt_atTop 0] with n hn hX
  intro r
  apply lt_of_le_of_lt _ (hn r)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply residueBinAverage_discrete_energy_le _ ζ μ _ r hHB
  · linarith
  · exact Nat.le_ceil _
  · exact Nat.floor_le (by linarith)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoarseShiftedShort.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem residueBinAverage_sq_integrable {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (ζ : ι → ℂ) (μ : ℂ) (w : ArithmeticFunction ℝ)
    {q : ℕ} (r : ZMod q) {H : ℝ} (hH : 0 < H) (a b : ℝ) :
    IntervalIntegrable (fun z => ‖residueBinAverage E ζ μ w r H z‖^2) volume a b := by
  let f : ArithmeticFunction ℂ := ⟨fun n => if (n : ZMod q) = r then
    (binLabel E ζ n-μ)*(w n : ℂ) else 0,by split_ifs <;> simp⟩
  exact complexShortAverage_sq_integrable_any f hH a b

theorem residueBinAverage_shifted_discrete_energy_le {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (ζ : ι → ℂ) (μ : ℂ) (w : ArithmeticFunction ℝ)
    {q : ℕ} (r : ZMod q) {H : ℕ} (hH : 0 < H) {X : ℝ} (hX : 0 < X)
    (j : ℕ) (hj : (j : ℝ) ≤ X) :
    (∑ u ∈ Ico ⌈X⌉₊ ⌊2*X⌋₊, ‖residueBinAverage E ζ μ w r H (u+j)‖^2) ≤
      ∫ z in X..4*X, ‖residueBinAverage E ζ μ w r H z‖^2 := by
  have hs := sum_Ico_add' (fun u : ℕ => ‖residueBinAverage E ζ μ w r H u‖^2)
    ⌈X⌉₊ ⌊2*X⌋₊ j
  simp only [Nat.cast_add] at hs
  rw [hs]
  apply residueBinAverage_discrete_energy_le E ζ μ w r hH
  · linarith
  · push_cast
    exact (Nat.le_ceil X).trans (le_add_of_nonneg_right (Nat.cast_nonneg j))
  · push_cast
    have hf := Nat.floor_le (show 0 ≤ 2*X by positivity)
    linarith

theorem all_residues_coarse_shifted_short
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hMP : PrimeProductMertensInput)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0))
    {m : ℕ} (hm : 0 < m) (b : Fin m)
    {q : ℕ} [NeZero q] (A scale : ℕ → ℝ) (H M : ℕ → ℕ) (hA : ∀ B, 0 < A B)
    (hscale : Tendsto scale atTop atTop) (hH : Tendsto H atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop, ∀ (j : ℕ), j ≤ M B → ∀ r : ZMod q,
      (1/(A B*scale n))*(∑ u ∈ Ico ⌈A B*scale n⌉₊ ⌊2*(A B*scale n)⌋₊,
        ‖residueBinAverage (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature m B b)) r (H B) (u+j)‖^2) < ε := by
  have hs₁ := all_residues_coarse_short_with_center hMR hMRT hKMT hM hSD hSW hMP
    hJ ζ hζ μ hμ hmean hm b (q := q) A scale (fun B => (H B : ℝ)) hA hscale
    (tendsto_natCast_atTop_atTop.comp hH)
  have hs₂ := all_residues_coarse_short_with_center hMR hMRT hKMT hM hSD hSW hMP
    hJ ζ hζ μ hμ hmean hm b (q := q) (fun B => 2*A B) scale (fun B => (H B : ℝ))
    (fun B => mul_pos (by norm_num) (hA B)) hscale (tendsto_natCast_atTop_atTop.comp hH)
  intro ε hε
  filter_upwards [hs₁ (ε/4) (by positivity),hs₂ (ε/4) (by positivity),hH.eventually_gt_atTop 0]
    with B h₁ h₂ hHB
  filter_upwards [h₁,h₂,(hscale.const_mul_atTop (hA B)).eventually_gt_atTop (M B)]
    with n h₁ h₂ hX
  intro j hj r
  have hX0 : 0 < A B*scale n := (Nat.cast_nonneg (M B)).trans_lt hX
  let E := fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)
  let w := primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature m B b)
  let f := fun z => ‖residueBinAverage E ζ μ w r (H B) z‖^2
  have hi₁ := residueBinAverage_sq_integrable E ζ μ w r (by exact_mod_cast hHB : (0 : ℝ) < H B)
    (A B*scale n) (2*(A B*scale n))
  have hi₂ := residueBinAverage_sq_integrable E ζ μ w r (by exact_mod_cast hHB : (0 : ℝ) < H B)
    (2*(A B*scale n)) (4*(A B*scale n))
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
  have hh₂ : (1/(2*(A B*scale n)))*(∫ z in 2*(A B*scale n)..4*(A B*scale n), f z) < ε/4 := by
    have hb := h₂ r
    have heA : (2*A B)*scale n = 2*(A B*scale n) := by ring
    have heU : 2*((2*A B)*scale n) = 4*(A B*scale n) := by ring
    rw [heU,heA] at hb
    exact hb
  have hratio : (1/(A B*scale n))*(∫ z in (A B*scale n)..4*(A B*scale n), f z) =
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n), f z)+
        2*((1/(2*(A B*scale n)))*(∫ z in 2*(A B*scale n)..4*(A B*scale n), f z)) := by
    rw [← hadd]
    ring
  have hsmall : (1/(A B*scale n))*(∫ z in (A B*scale n)..4*(A B*scale n), f z) < ε := by
    rw [hratio]
    have hh₁ := h₁ r
    change (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n), f z) < ε/4 at hh₁
    linarith
  apply lt_of_le_of_lt _ hsmall
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact residueBinAverage_shifted_discrete_energy_le E ζ μ w r hHB hX0 j
    ((by exact_mod_cast hj : (j : ℝ) ≤ M B).trans hX.le)

end JointDickman

end OAI

end
