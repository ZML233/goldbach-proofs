import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoarseShiftedShort
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LaplaceShortDischarge

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoarseBinShortDischarge.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem unit_coarse_short_with_center_proved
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
  have hpoly := unit_laplace_short_with_center_proved hKMT hM hJ ζ (fun i => (hζ i).le) μ hμ hmean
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
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ResidueCoarseShortDischarge.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem fixed_residue_coarse_short_with_center_proved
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
  have hu := unit_coarse_short_with_center_proved hKMT hM hSD hSW hMP hJ ζ hζ μ hμ hmean hm b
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

theorem all_residues_coarse_short_with_center_proved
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
    exact fixed_residue_coarse_short_with_center_proved hKMT hM hSD hSW hMP hJ ζ hζ μ hμ hmean
      hm b hd a ha A scale H hA hscale hH ε hε
  filter_upwards [eventually_all.mpr hr] with B hB
  exact eventually_all.mpr hB

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoarseDiscreteShortDischarge.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem all_residues_coarse_discrete_short_proved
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
  have hshort := all_residues_coarse_short_with_center_proved hKMT hM hSD hSW hMP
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
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoarseShiftedShortDischarge.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem all_residues_coarse_shifted_short_proved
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
  have hs₁ := all_residues_coarse_short_with_center_proved hKMT hM hSD hSW hMP
    hJ ζ hζ μ hμ hmean hm b (q := q) A scale (fun B => (H B : ℝ)) hA hscale
    (tendsto_natCast_atTop_atTop.comp hH)
  have hs₂ := all_residues_coarse_short_with_center_proved hKMT hM hSD hSW hMP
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
