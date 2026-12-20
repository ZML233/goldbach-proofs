import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part037
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part042
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part043
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part044
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part045
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part047

noncomputable section WrapFile1147
noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem H1Zero.weak_derivative {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {q : H1Pair m}
    (hq : q ∈ H1Zero Ω) (j : Fin (m + 1))
    (φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    (∫ x, (q.2 x) j * φ x) = -(∫ x, q.1 x * fderiv ℝ φ x (Pi.single j 1)) := by
  let dφ := fun x => fderiv ℝ φ x (Pi.single j 1)
  have hdc : Continuous dφ := OAI.Analysis.PDE.Green.continuous_directional hφ _
  have hds : HasCompactSupport dφ := hs.fderiv_apply ℝ _
  have hd : MemLp dφ 2 volume := hdc.memLp_of_hasCompactSupport hds
  have hvc : Continuous (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) := OAI.Analysis.PDE.Variational.continuous_coordinateTestVector j hφ.continuous
  have hvs : HasCompactSupport (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) := by
    change HasCompactSupport ((fun t : ℝ => t • EuclideanSpace.single j (1 : ℝ)) ∘ φ)
    apply hs.comp_left
    simp
  have hv : MemLp (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) 2 volume := hvc.memLp_of_hasCompactSupport hvs
  let Dφ := hd.toLp dφ
  let Vφ := hv.toLp (OAI.Analysis.PDE.Variational.coordinateTestVector j φ)
  have hleft (p : H1Pair m) : inner ℝ Vφ p.2 = ∫ x, φ x * (p.2 x) j := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with x hx
    change inner ℝ (hv.toLp (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) x) (p.2 x) = _
    rw [hx, OAI.Analysis.PDE.Variational.inner_coordinateTestVector]
  have hright (p : H1Pair m) : inner ℝ Dφ p.1 = ∫ x, dφ x * p.1 x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hd.coeFn_toLp] with x hx
    change inner ℝ (hd.toLp dφ x) (p.1 x) = _
    rw [hx]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have hc : IsClosed {p : H1Pair m | inner ℝ Vφ p.2 = -inner ℝ Dφ p.1} :=
    isClosed_eq (continuous_const.inner continuous_snd) (continuous_const.inner continuous_fst).neg
  have hmain : inner ℝ Vφ q.2 = -inner ℝ Dφ q.1 := by
    apply closure_minimal (s := smoothH1Graph Ω) _ hc hq
    rintro p ⟨u, hu, hus, _, rfl⟩
    change inner ℝ Vφ (smoothH1Pair u hu hus).2 = -inner ℝ Dφ (smoothH1Pair u hu hus).1
    rw [hleft, hright]
    have hgu : (smoothH1Pair u hu hus).2 =ᵐ[volume] OAI.Analysis.PDE.Variational.cellGradient u :=
      ((OAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by simp))).memLp_of_hasCompactSupport
        (hasCompactSupport_cellGradient hus)).coeFn_toLp
    have hvu : (smoothH1Pair u hu hus).1 =ᵐ[volume] u :=
      (hu.continuous.memLp_of_hasCompactSupport hus).coeFn_toLp
    have hli : (∫ x, φ x * ((smoothH1Pair u hu hus).2 x) j) =
        ∫ x, φ x * fderiv ℝ u x (Pi.single j 1) := by
      apply integral_congr_ae
      filter_upwards [hgu] with x hx
      rw [hx]
      rfl
    have hri : (∫ x, dφ x * (smoothH1Pair u hu hus).1 x) = ∫ x, dφ x * u x := by
      apply integral_congr_ae
      filter_upwards [hvu] with x hx
      rw [hx]
    rw [hli, hri]
    exact OAI.Analysis.PDE.Green.integral_directional_by_parts hφ (hu.of_le (by simp)) hs (Pi.single j 1)
  rw [hleft, hright] at hmain
  simpa only [dφ, mul_comm] using hmain

end OAI.Analysis.PDE.Weak
end
end WrapFile1147

noncomputable section WrapFile1148
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasWeakDirectionalDerivativeOn.component
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {v : OAI.Analysis.PDE.Variational.CellCoordinates m}
    {u g : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    (hd : HasWeakDirectionalDerivativeOn volume Ω v u g)
    (j : Fin (m + 1)) (φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (hΩ : tsupport φ ⊆ Ω) :
    (∫ x, g x j * φ x) = -(∫ x, u x j * fderiv ℝ φ x v) := by
  have ht : ContDiff ℝ 1 (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) := hφ.smul contDiff_const
  have hts : HasCompactSupport (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) := by
    change HasCompactSupport ((fun t : ℝ => t • EuclideanSpace.single j (1 : ℝ)) ∘ φ)
    apply hs.comp_left
    simp
  have hsub : tsupport (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) ⊆ Ω := by
    apply Subset.trans (b := tsupport φ) _ hΩ
    change tsupport (fun x => φ x • EuclideanSpace.single j (1 : ℝ)) ⊆ tsupport φ
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    by_contra hnot
    have hz := image_eq_zero_of_notMem_tsupport hnot
    exact hx (by simp only [hz, zero_smul])
  have he := hd (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) ht hts hsub
  have hf (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      fderiv ℝ (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) x v =
        OAI.Analysis.PDE.Variational.coordinateTestVector j (fun x => fderiv ℝ φ x v) x := by
    have h := ((hφ.differentiable (by norm_num) x).hasFDerivAt.smul_const
      (EuclideanSpace.single j (1 : ℝ))).fderiv
    exact congrArg (fun L => L v) h
  have hi (w : OAI.Analysis.PDE.Variational.CellVectors m) (ψ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      inner ℝ w (OAI.Analysis.PDE.Variational.coordinateTestVector j ψ x) = w j * ψ x := by
    rw [real_inner_comm, OAI.Analysis.PDE.Variational.inner_coordinateTestVector, mul_comm]
  simpa only [hf, hi] using he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem H1Zero.mixed_weak_pairing {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {p : H1Pair m}
    (hp : p ∈ H1Zero Ω) (i j : Fin (m + 1))
    (φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hφ : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) :
    (∫ x, p.2 x j * fderiv ℝ φ x (Pi.single i 1)) =
      ∫ x, p.2 x i * fderiv ℝ φ x (Pi.single j 1) := by
  have hi : ContDiff ℝ 1 (fun x => fderiv ℝ φ x (Pi.single i 1)) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hφ (by norm_num) _
  have hj : ContDiff ℝ 1 (fun x => fderiv ℝ φ x (Pi.single j 1)) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hφ (by norm_num) _
  rw [OAI.Analysis.PDE.Weak.H1Zero.weak_derivative hp j _ hi (hs.fderiv_apply ℝ _),
    OAI.Analysis.PDE.Weak.H1Zero.weak_derivative hp i _ hj (hs.fderiv_apply ℝ _)]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  exact congrArg (fun t => p.1 x * t)
    (OAI.Analysis.PDE.Dirichlet.directionalDerivative_comm hφ (Pi.single j 1) (Pi.single i 1) x)

end OAI.Analysis.PDE.Weak
end
end WrapFile1148

noncomputable section WrapFile1149
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_cell_component {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    (hH : MemLp H 2 volume) (i : Fin (m + 1)) : MemLp (fun x => H x i) 2 volume := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toContinuousLinearMap
  exact ((ContinuousLinearMap.proj i).comp e).comp_memLp' hH

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem WeakDivergenceEquation.normal_flux_derivative
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    {f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hweak : WeakDivergenceEquation Ω H f)
    (hH : MemLp H 2 volume) (hf : MemLp f 2 volume)
    (k : Fin (m + 1)) (g : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hg : ∀ i, MemLp (g i) 2 volume)
    (hpartial : ∀ i, i ≠ k → ∀ φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, g i x * φ x) = -(∫ x, H x i * fderiv ℝ φ x (Pi.single i 1))) :
    MemLp (fun x => -f x - ∑ i ∈ Finset.univ.erase k, g i x) 2 volume ∧
      ∀ φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, (-f x - ∑ i ∈ Finset.univ.erase k, g i x) * φ x) =
        -(∫ x, H x k * fderiv ℝ φ x (Pi.single k 1)) := by
  have hsum : MemLp (fun x => ∑ i ∈ Finset.univ.erase k, g i x) 2 volume :=
    memLp_finsetSum _ (fun i _ => hg i)
  refine ⟨hf.neg.sub hsum, ?_⟩
  intro φ hφ hs hφΩ
  have hφ2 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hs
  have hD (i : Fin (m + 1)) : MemLp (fun x => fderiv ℝ φ x (Pi.single i 1)) 2 volume := by
    exact (OAI.Analysis.PDE.Green.continuous_directional (hφ.of_le (by simp)) _).memLp_of_hasCompactSupport
      (hs.fderiv_apply ℝ _)
  have hi (i : Fin (m + 1)) : Integrable (fun x => H x i * fderiv ℝ φ x (Pi.single i 1)) :=
    (memLp_cell_component hH i).integrable_mul (hD i)
  have hgφ (i : Fin (m + 1)) : Integrable (fun x => g i x * φ x) :=
    (hg i).integrable_mul hφ2
  have hfφ : Integrable (fun x => f x * φ x) := hf.integrable_mul hφ2
  have he := hweak φ hφ hs hφΩ
  have hinner (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      inner ℝ (H x) (OAI.Analysis.PDE.Variational.cellGradient φ x) = ∑ i, H x i * fderiv ℝ φ x (Pi.single i 1) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, OAI.Analysis.PDE.Variational.cellGradient_apply]
    congr 1
    funext i
    ring
  simp_rw [hinner] at he
  rw [integral_finsetSum _ (fun i _ => hi i)] at he
  have herase : (∑ i ∈ Finset.univ.erase k, ∫ x, H x i * fderiv ℝ φ x (Pi.single i 1)) =
      -(∑ i ∈ Finset.univ.erase k, ∫ x, g i x * φ x) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hp := hpartial i (Finset.mem_erase.mp hi).1 φ hφ hs hφΩ
    linarith
  have hsplit := Finset.sum_erase_add Finset.univ
    (fun i => ∫ x, H x i * fderiv ℝ φ x (Pi.single i 1)) (Finset.mem_univ k)
  rw [herase, he] at hsplit
  have hprod (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      (-f x - ∑ i ∈ Finset.univ.erase k, g i x) * φ x =
        -(f x * φ x) - ∑ i ∈ Finset.univ.erase k, g i x * φ x := by
    rw [sub_mul, neg_mul, Finset.sum_mul]
  simp_rw [hprod]
  have hsφ : Integrable (fun x => ∑ i ∈ Finset.univ.erase k, g i x * φ x) :=
    integrable_finsetSum _ (fun i _ => hgφ i)
  have hI : (∫ x, -(f x * φ x) - ∑ i ∈ Finset.univ.erase k, g i x * φ x) =
      (∫ x, -(f x * φ x)) - ∫ x, ∑ i ∈ Finset.univ.erase k, g i x * φ x :=
    integral_sub (μ := volume) (f := fun x => -(f x * φ x))
      (g := fun x => ∑ i ∈ Finset.univ.erase k, g i x * φ x) hfφ.neg hsφ
  rw [hI, integral_neg, integral_finsetSum _ (fun i _ => hgφ i)]
  linarith

end OAI.Analysis.PDE.Weak
end
end WrapFile1149

noncomputable section WrapFile1235
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weak_division_identity
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (w : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (a u v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (ha : ContDiff ℝ ∞ a) (hane : ∀ x, a x ≠ 0)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hprod : ∀ φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, v x * φ x) = -(∫ x, (a x * u x) * fderiv ℝ φ x w)) :
    ∀ φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, ((v x - fderiv ℝ a x w * u x) / a x) * φ x) =
        -(∫ x, u x * fderiv ℝ φ x w) := by
  intro φ hφ hs hφΩ
  let ψ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x => φ x / a x
  have hψ : ContDiff ℝ ∞ ψ := hφ.div ha hane
  have hsψ : HasCompactSupport ψ := by
    change HasCompactSupport (fun x => φ x * (a x)⁻¹)
    exact hs.mul_right
  have hψΩ : tsupport ψ ⊆ Ω := by
    apply Subset.trans (b := tsupport φ) _ hφΩ
    change tsupport (fun x => φ x * (a x)⁻¹) ⊆ tsupport φ
    exact tsupport_mul_subset_left
  have haψ : (fun x => a x * ψ x) = φ := by
    funext x
    dsimp [ψ]
    field_simp [hane x]
  have hD (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      fderiv ℝ φ x w = fderiv ℝ a x w * ψ x + a x * fderiv ℝ ψ x w := by
    have h := ((ha.differentiable (by simp) x).hasFDerivAt.mul
      (hψ.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (fun y => a y * ψ y) x = _ at h
    rw [haψ] at h
    have hh := congrArg (fun L => L w) h
    simpa only [add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, add_comm, mul_comm] using hh
  have hflux (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      (a x * u x) * fderiv ℝ ψ x w =
        u x * fderiv ℝ φ x w - u x * (fderiv ℝ a x w * ψ x) := by
    rw [hD]
    ring
  have htest : ContDiff ℝ ∞ (fun x => fderiv ℝ a x w * ψ x) :=
    (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative ha (by simp) w).mul hψ
  have hstest : HasCompactSupport (fun x => fderiv ℝ a x w * ψ x) := hsψ.mul_left
  have hi1 : Integrable (fun x => u x * fderiv ℝ φ x w) :=
    hu.integrable_mul ((OAI.Analysis.PDE.Green.continuous_directional (hφ.of_le (by simp)) w).memLp_of_hasCompactSupport (p := 2)
      (hs.fderiv_apply ℝ w))
  have hi2 : Integrable (fun x => u x * (fderiv ℝ a x w * ψ x)) :=
    hu.integrable_mul (htest.continuous.memLp_of_hasCompactSupport (p := 2) hstest)
  have hi3 : Integrable (fun x => v x * ψ x) :=
    hv.integrable_mul (hψ.continuous.memLp_of_hasCompactSupport (p := 2) hsψ)
  have he := hprod ψ hψ hsψ hψΩ
  simp_rw [hflux] at he
  rw [integral_sub hi1 hi2] at he
  have hleft (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      ((v x - fderiv ℝ a x w * u x) / a x) * φ x =
        v x * ψ x - u x * (fderiv ℝ a x w * ψ x) := by
    dsimp [ψ]
    ring
  simp_rw [hleft]
  rw [integral_sub hi3 hi2]
  linarith

end OAI.Analysis.PDE.Weak
end
end WrapFile1235

noncomputable section WrapFile1236
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Convolution Topology
namespace OAI.Analysis.PDE.Weak

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def testBump (n : ℕ) : ContDiffBump (0 : X) where
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := half_pos (by positivity)
  rIn_lt_rOut := half_lt_self (by positivity)

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem testBump_radius_tendsto :
    Tendsto (fun n => (testBump (X := X) n).rOut) atTop (𝓝 0) := by
  simpa only [testBump] using tendsto_one_div_add_atTop_nhds_zero_nat

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def smoothTestApprox (μ : Measure X) (φ : X → F) (n : ℕ) : X → F :=
  ((testBump n).normed μ ⋆[lsmul ℝ ℝ, μ] φ)

variable (μ : Measure X) [μ.IsAddHaarMeasure]

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothTestApprox_contDiff {φ : X → F} (hφ : Continuous φ) (n : ℕ) :
    ContDiff ℝ ∞ (smoothTestApprox μ φ n) :=
  (testBump n).hasCompactSupport_normed.contDiff_convolution_left _
    (testBump n).contDiff_normed hφ.locallyIntegrable

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothTestApprox_tendsto {φ : X → F} (hφ : Continuous φ) (x : X) :
    Tendsto (fun n => smoothTestApprox μ φ n x) atTop (𝓝 (φ x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous testBump_radius_tendsto hφ x

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothTestApprox_derivative {φ : X → F} (hφ : ContDiff ℝ 1 φ)
    (hs : HasCompactSupport φ) (n : ℕ) (x w : X) :
    fderiv ℝ (smoothTestApprox μ φ n) x w =
      smoothTestApprox μ (fun y => fderiv ℝ φ y w) n x := by
  unfold smoothTestApprox
  rw [(hs.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    ((testBump n).contDiff_normed (μ := μ) (n := 1)).continuous.locallyIntegrable hφ x).fderiv]
  exact convolution_precompR_apply (lsmul ℝ ℝ)
    ((testBump n).contDiff_normed (μ := μ) (n := 1)).continuous.locallyIntegrable (hs.fderiv ℝ)
    (hφ.continuous_fderiv one_ne_zero) x w

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothTestApprox_derivative_tendsto {φ : X → F} (hφ : ContDiff ℝ 1 φ)
    (hs : HasCompactSupport φ) (x w : X) :
    Tendsto (fun n => fderiv ℝ (smoothTestApprox μ φ n) x w) atTop
      (𝓝 (fderiv ℝ φ x w)) := by
  simp_rw [smoothTestApprox_derivative μ hφ hs]
  exact smoothTestApprox_tendsto μ
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const) x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothTestApprox_norm_le {φ : X → F} (hφ : Continuous φ)
    {B : ℝ} (hB : ∀ x, ‖φ x‖ ≤ B) (n : ℕ) (x : X) :
    ‖smoothTestApprox μ φ n x‖ ≤ 3 * B := by
  have hd : dist (smoothTestApprox μ φ n x) (φ x) ≤ 2 * B := by
    apply (testBump n).dist_normed_convolution_le hφ.aestronglyMeasurable
    intro y _
    calc
      dist (φ y) (φ x) ≤ ‖φ y‖ + ‖φ x‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 * B := by linarith [hB y, hB x]
  calc
    ‖smoothTestApprox μ φ n x‖ ≤ dist (smoothTestApprox μ φ n x) (φ x) + ‖φ x‖ :=
      by simpa only [dist_zero_right] using dist_triangle (smoothTestApprox μ φ n x) (φ x) 0
    _ ≤ 3 * B := by linarith [hB x]

end OAI.Analysis.PDE.Weak
end
end WrapFile1236

noncomputable section WrapFile1237
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_compact_test_cutoff {Ω K : Set X} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ η : X → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ω ∧
      ∀ x ∈ K, η x = 1 := by
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 (0 : X)
  let U := Ω ∩ Metric.ball (0 : X) R
  have hU : IsOpen U := hΩ.inter Metric.isOpen_ball
  have hKU : K ⊆ U := fun x hx => ⟨hKΩ hx, hKR hx⟩
  obtain ⟨η, hη, _, hone, hzero⟩ :=
    OAI.Analysis.PDE.Green.exists_smooth_cutoff_near_compact hK hU hKU (k := ⊤)
  have hsU : tsupport η ⊆ U := by
    intro x hx
    by_contra hnot
    exact ((notMem_tsupport_iff_eventuallyEq).2 (hzero x hnot)) hx
  refine ⟨η, hη, ?_, fun x hx => (hsU hx).1, fun x hx => (hone x hx).self_of_nhds⟩
  exact (isCompact_closedBall (0 : X) R).of_isClosed_subset (isClosed_tsupport η)
    (fun x hx => Metric.ball_subset_closedBall (hsU hx).2)

variable (μ : Measure X) [μ.IsAddHaarMeasure]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smooth_test_identity_extends_c1
    {Ω : Set X} (hΩ : IsOpen Ω) (u g : X → ℝ)
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) (w : X)
    (hweak : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, g x * φ x ∂μ) = -(∫ x, u x * fderiv ℝ φ x w ∂μ))
    (φ : X → ℝ) (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (hsΩ : tsupport φ ⊆ Ω) :
    (∫ x, g x * φ x ∂μ) = -(∫ x, u x * fderiv ℝ φ x w ∂μ) := by
  obtain ⟨η, hη, hsη, hηΩ, hone⟩ := exists_compact_test_cutoff hΩ hs.isCompact hsΩ
  have hηφ : (fun x => η x * φ x) = φ := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [hone x hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  let ψ : ℕ → X → ℝ := fun n x => η x * smoothTestApprox μ φ n x
  have hψ (n : ℕ) : ContDiff ℝ ∞ (ψ n) :=
    hη.mul (smoothTestApprox_contDiff μ hφ.continuous n)
  have hsψ (n : ℕ) : HasCompactSupport (ψ n) := hsη.mul_right
  have hψΩ (n : ℕ) : tsupport (ψ n) ⊆ Ω :=
    (tsupport_mul_subset_left).trans hηΩ
  have hψt (x : X) : Tendsto (fun n => ψ n x) atTop (𝓝 (φ x)) := by
    have h := (tendsto_const_nhds (x := η x)).mul (smoothTestApprox_tendsto μ hφ.continuous x)
    have he : η x * φ x = φ x := congrFun hηφ x
    simpa only [ψ, he] using h
  have hDψ (n : ℕ) (x : X) : fderiv ℝ (ψ n) x w =
      η x * fderiv ℝ (smoothTestApprox μ φ n) x w +
        fderiv ℝ η x w * smoothTestApprox μ φ n x := by
    have h := ((hη.differentiable (by simp) x).hasFDerivAt.mul
      ((smoothTestApprox_contDiff μ hφ.continuous n).differentiable (by simp) x).hasFDerivAt).fderiv
    have hh := congrArg (fun L => L w) h
    change fderiv ℝ (ψ n) x w = _ at hh
    simpa only [ψ, add_apply, smul_apply, smul_eq_mul, mul_comm] using hh
  have hDηφ (x : X) : fderiv ℝ φ x w = η x * fderiv ℝ φ x w + fderiv ℝ η x w * φ x := by
    have h := ((hη.differentiable (by simp) x).hasFDerivAt.mul
      (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv
    change fderiv ℝ (fun y => η y * φ y) x = _ at h
    rw [hηφ] at h
    have hh := congrArg (fun L => L w) h
    simpa only [add_apply, smul_apply, smul_eq_mul, mul_comm] using hh
  have hDψt (x : X) : Tendsto (fun n => fderiv ℝ (ψ n) x w) atTop (𝓝 (fderiv ℝ φ x w)) := by
    simp_rw [hDψ]
    have h := ((tendsto_const_nhds (x := η x)).mul (smoothTestApprox_derivative_tendsto μ hφ hs x w)).add
      ((tendsto_const_nhds (x := fderiv ℝ η x w)).mul (smoothTestApprox_tendsto μ hφ.continuous x))
    rwa [← hDηφ x] at h
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hφ.continuous
  have hDφ : Continuous (fun x => fderiv ℝ φ x w) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨D, hD⟩ := (hs.fderiv_apply ℝ w).exists_bound_of_continuous hDφ
  have hη2 : MemLp η 2 μ := hη.continuous.memLp_of_hasCompactSupport hsη
  have hDη2 : MemLp (fun x => fderiv ℝ η x w) 2 μ :=
    ((hη.of_le (by simp) : ContDiff ℝ 1 η).continuous_fderiv one_ne_zero).clm_apply
      continuous_const |>.memLp_of_hasCompactSupport (hsη.fderiv_apply ℝ w)
  have hL : Tendsto (fun n => ∫ x, g x * ψ n x ∂μ) atTop (𝓝 (∫ x, g x * φ x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ * (‖η x‖ * (3 * B)))
    · intro n
      exact hg.aestronglyMeasurable.mul (hψ n).continuous.aestronglyMeasurable
    · exact hg.norm.integrable_mul (hη2.norm.mul_const _)
    · intro n
      filter_upwards with x
      simp only [ψ, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (smoothTestApprox_norm_le μ hφ.continuous hB n x) (norm_nonneg _)) (norm_nonneg _)
    · filter_upwards with x
      exact tendsto_const_nhds.mul (hψt x)
  have hR : Tendsto (fun n => ∫ x, u x * fderiv ℝ (ψ n) x w ∂μ) atTop
      (𝓝 (∫ x, u x * fderiv ℝ φ x w ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun x => ‖u x‖ * (‖η x‖ * (3 * D) + ‖fderiv ℝ η x w‖ * (3 * B)))
    · intro n
      exact hu.aestronglyMeasurable.mul
        ((((hψ n).of_le (by simp) : ContDiff ℝ 1 (ψ n)).continuous_fderiv
          one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
    · exact hu.norm.integrable_mul ((hη2.norm.mul_const _).add (hDη2.norm.mul_const _))
    · intro n
      filter_upwards with x
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [hDψ]
      apply (norm_add_le _ _).trans
      simp only [norm_mul]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [smoothTestApprox_derivative μ hφ hs]
        exact smoothTestApprox_norm_le μ hDφ hD n x
      · exact mul_le_mul_of_nonneg_left
          (smoothTestApprox_norm_le μ hφ.continuous hB n x) (norm_nonneg _)
    · filter_upwards with x
      exact tendsto_const_nhds.mul (hDψt x)
  exact tendsto_nhds_unique hL (hR.neg.congr (fun n => (hweak (ψ n) (hψ n) (hsψ n) (hψΩ n)).symm))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasWeakDirectionalDerivativeOn_of_smooth
    {Ω : Set X} (hΩ : IsOpen Ω) (u g : X → ℝ)
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) (w : X)
    (hweak : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, g x * φ x ∂μ) = -(∫ x, u x * fderiv ℝ φ x w ∂μ)) :
    HasWeakDirectionalDerivativeOn μ Ω w u g := by
  intro φ hφ hs hsub
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
    smooth_test_identity_extends_c1 μ hΩ u g hu hg w hweak φ hφ hs hsub

end OAI.Analysis.PDE.Weak
end
end WrapFile1237

noncomputable section WrapFile0468
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem transition_deriv_zero_nonpos {t : ℝ} (ht : t ≤ 0) :
    deriv Real.smoothTransition t = 0 := by
  rcases ht.eq_or_lt with rfl | ht
  · have hm : IsLocalMin Real.smoothTransition 0 := by
      filter_upwards [] with x
      simpa only [Real.smoothTransition.zero_of_nonpos le_rfl] using Real.smoothTransition.nonneg x
    exact hm.deriv_eq_zero
  · exact transition_deriv_zero_left ht

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalCutoffWeight_zero {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    normalCutoffWeight r k = 0 := by
  unfold normalCutoffWeight
  have ht : -((k : ℝ) + 1) * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) hr
  rw [transition_deriv_zero_nonpos ht, mul_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalCutoffWeight_integral_bound_on_sublevel {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 1 r)
    {c C D R : ℝ} (hc : 0 < c) (hC : ∀ t, ‖transitionSlope t‖ ≤ C)
    (hD0 : 0 ≤ D) (hR0 : 0 ≤ R)
    (hmin : ∀ x ∈ Icc a b, r x < 0 →
      c ≤ (∑ i, fderiv ℝ r x (Pi.single i 1) * F i x) + r x ^ 2)
    (hD : ∀ x ∈ Icc a b, r x < 0 →
      ‖∑ i, fderiv ℝ (F i) x (Pi.single i 1)‖ ≤ D)
    (hR : ∀ x ∈ Icc a b, r x < 0 → ‖r x‖ ≤ R)
    (hface : CompatibleBoxFaces a b r F) (k : ℕ) :
    (∫ x in Icc a b, normalCutoffWeight (r x) k) ≤
      ((D + C * R) * boxVolume a b) / c := by
  let g := fun x => ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x
  let divF := fun x => ∑ i, fderiv ℝ (F i) x (Pi.single i 1)
  have hC0 : 0 ≤ C := (norm_nonneg (transitionSlope 0)).trans (hC 0)
  have hg : Continuous g := continuous_finsetSum _ (fun i _ =>
    (continuous_directional hr (Pi.single i 1)).mul (hF i).continuous)
  have hd : Continuous divF := continuous_finsetSum _
    (fun i _ => continuous_directional (hF i) (Pi.single i 1))
  have hw : Continuous (fun x => normalCutoffWeight (r x) k) :=
    (continuous_normalCutoffWeight k).comp hr.continuous
  have hwg : Continuous (fun x => normalCutoffWeight (r x) k * g x) := hw.mul hg
  have hright : Continuous (fun x => normalCutoffWeight (r x) k * g x + C * R) :=
    hwg.add continuous_const
  have hmain : (∫ x in Icc a b, c * normalCutoffWeight (r x) k) ≤
      ∫ x in Icc a b, normalCutoffWeight (r x) k * g x + C * R := by
    apply setIntegral_mono_on (continuous_const.mul hw).integrableOn_Icc hright.integrableOn_Icc
      measurableSet_Icc
    intro x hx
    change c * normalCutoffWeight (r x) k ≤ normalCutoffWeight (r x) k * g x + C * R
    by_cases hneg : r x < 0
    · have hh := mul_le_mul_of_nonneg_left (hmin x hx hneg) (normalCutoffWeight_nonneg (r x) k)
      have hs := (normalCutoffWeight_square_bound hC (r x) k).trans
        (mul_le_mul_of_nonneg_left (hR x hx hneg) hC0)
      change normalCutoffWeight (r x) k * c ≤ normalCutoffWeight (r x) k * (g x + r x ^ 2) at hh
      nlinarith
    · rw [normalCutoffWeight_zero (le_of_not_gt hneg), mul_zero, zero_mul, zero_add]
      exact mul_nonneg hC0 hR0
  have hchi : Continuous (fun x => boundaryCutoff (r x) k) := (contDiff_boundaryCutoff hr k).continuous
  have hchiD : Continuous (fun x => boundaryCutoff (r x) k * divF x) := hchi.mul hd
  have hdiv : (∫ x in Icc a b, boundaryCutoff (r x) k * divF x) ≤ D * boxVolume a b := by
    change (∫ x in Icc a b, boundaryCutoff (r x) k * divF x) ≤
      D * (∫ x in Icc a b, (1 : ℝ))
    rw [← integral_const_mul]
    apply setIntegral_mono_on hchiD.integrableOn_Icc continuous_const.integrableOn_Icc measurableSet_Icc
    intro x hx
    change boundaryCutoff (r x) k * divF x ≤ D * 1
    rw [mul_one]
    by_cases hneg : r x < 0
    · have hchi0 : 0 ≤ boundaryCutoff (r x) k := Real.smoothTransition.nonneg _
      have hchi1 : boundaryCutoff (r x) k ≤ 1 := Real.smoothTransition.le_one _
      have hnorm : ‖boundaryCutoff (r x) k * divF x‖ ≤ D := by
        rw [norm_mul, Real.norm_of_nonneg hchi0]
        calc
          _ ≤ boundaryCutoff (r x) k * D := mul_le_mul_of_nonneg_left (hD x hx hneg) hchi0
          _ ≤ 1 * D := mul_le_mul_of_nonneg_right hchi1 hD0
          _ = D := one_mul D
      exact (le_abs_self _).trans hnorm
    · rw [boundaryCutoff_zero (le_of_not_gt hneg), zero_mul]
      exact hD0
  have hconst : (∫ x in Icc a b, C * R) = C * R * boxVolume a b := by
    change _ = C * R * (∫ x in Icc a b, (1 : ℝ))
    rw [← integral_const_mul]
    simp only [mul_one]
  rw [integral_const_mul, integral_add hwg.integrableOn_Icc continuous_const.integrableOn_Icc,
    hconst] at hmain
  have hformula := cutoff_divergence_formula a b hab F hF hr hface k
  change (∫ x in Icc a b, boundaryCutoff (r x) k * divF x) =
    ∫ x in Icc a b, normalCutoffWeight (r x) k * g x at hformula
  rw [← hformula] at hmain
  apply (le_div_iff₀ hc).mpr
  nlinarith

end OAI.Analysis.PDE.Green
end
end WrapFile0468

noncomputable section WrapFile0469
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def complexSpatialProjection (c : (ι × Fin 3) ≃ Fin N) :
    (Fin N → ℝ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (c (i, 1))) +
      Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj (c (i, 2)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def realSpatialLift (c : (ι × Fin 3) ≃ Fin N) :
    (ι → ℂ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun j =>
    if (c.symm j).2 = 1 then Complex.reCLM.comp (ContinuousLinearMap.proj (c.symm j).1)
    else if (c.symm j).2 = 2 then Complex.imCLM.comp (ContinuousLinearMap.proj (c.symm j).1)
    else 0

omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexSpatialProjection_apply (c : (ι × Fin 3) ≃ Fin N) (x : Fin N → ℝ) (i : ι) :
    complexSpatialProjection c x i = (x (c (i, 1)) : ℂ) + Complex.I * x (c (i, 2)) := rfl

omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexSpatialProjection_realSpatialLift (c : (ι × Fin 3) ≃ Fin N) (v : ι → ℂ) :
    complexSpatialProjection c (realSpatialLift c v) = v := by
  ext i
  simp [complexSpatialProjection, realSpatialLift, Complex.ext_iff]

omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexSpatialProjection_norm_le (c : (ι × Fin 3) ≃ Fin N) :
    ‖complexSpatialProjection c‖ ≤ 2 := by
  apply (complexSpatialProjection c).opNorm_le_bound (by norm_num)
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  rw [complexSpatialProjection_apply]
  calc
    _ ≤ ‖(x (c (i, 1)) : ℂ)‖ + ‖Complex.I * x (c (i, 2))‖ := norm_add_le _ _
    _ = ‖x (c (i, 1))‖ + ‖x (c (i, 2))‖ := by simp
    _ ≤ 2 * ‖x‖ := by linarith [norm_le_pi_norm x (c (i, 1)), norm_le_pi_norm x (c (i, 2))]

omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realSpatialLift_norm_le (c : (ι × Fin 3) ≃ Fin N) :
    ‖realSpatialLift c‖ ≤ 1 := by
  apply (realSpatialLift c).opNorm_le_bound (by norm_num)
  intro v
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro j
  simp only [realSpatialLift, ContinuousLinearMap.pi_apply]
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm v _)
  · exact (Complex.abs_im_le_norm _).trans (norm_le_pi_norm v _)
  · simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sum_coordinate_derivative (L : (Fin N → ℝ) →L[ℝ] ℝ) (v : Fin N → ℝ) :
    (∑ i, L (Pi.single i 1) * v i) = L v := by
  have hv : (∑ i, v i • Pi.single i (1 : ℝ)) = v := by
    ext j
    simp [Pi.single_apply]
  calc
    _ = ∑ i, L (v i • Pi.single i (1 : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_comm]
    _ = L (∑ i, v i • Pi.single i (1 : ℝ)) := (map_sum L _ _).symm
    _ = L v := congrArg L hv

omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexSpatialProjection_update_real (c : (ι × Fin 3) ≃ Fin N)
    (x : Fin N → ℝ) (j : Fin N) (t : ℝ) (hj : (c.symm j).2 = 0) :
    complexSpatialProjection c (Function.update x j t) = complexSpatialProjection c x := by
  ext i
  have hn (k : Fin 3) (hk : k ≠ 0) : c (i, k) ≠ j := by
    intro he
    have h := congrArg (fun z => (c.symm z).2) he
    exact hk (by simpa [hj] using h)
  simp [complexSpatialProjection_apply, Function.update_of_ne (hn 1 (by decide)),
    Function.update_of_ne (hn 2 (by decide))]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def liftedSpatialField (c : (ι × Fin 3) ≃ Fin N) (V : (ι → ℂ) → (ι → ℂ)) :
    (Fin N → ℝ) → (Fin N → ℝ) :=
  fun x => realSpatialLift c (V (complexSpatialProjection c x))

omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_liftedSpatialField (c : (ι × Fin 3) ≃ Fin N)
    {V : (ι → ℂ) → (ι → ℂ)} {k : WithTop ℕ∞} (hV : ContDiff ℝ k V) :
    ContDiff ℝ k (liftedSpatialField c V) :=
  (realSpatialLift c).contDiff.comp (hV.comp (complexSpatialProjection c).contDiff)

omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem liftedSpatialField_fderiv (c : (ι × Fin 3) ≃ Fin N)
    {V : (ι → ℂ) → (ι → ℂ)} (x : Fin N → ℝ)
    (hV : DifferentiableAt ℝ V (complexSpatialProjection c x)) :
    fderiv ℝ (liftedSpatialField c V) x = (realSpatialLift c).comp
      ((fderiv ℝ V (complexSpatialProjection c x)).comp (complexSpatialProjection c)) :=
  ((realSpatialLift c).hasFDerivAt.comp x
    (hV.hasFDerivAt.comp x (complexSpatialProjection c).hasFDerivAt)).fderiv

omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem liftedSpatialField_derivative_norm_le (c : (ι × Fin 3) ≃ Fin N)
    {V : (ι → ℂ) → (ι → ℂ)} (x : Fin N → ℝ)
    (hV : DifferentiableAt ℝ V (complexSpatialProjection c x))
    {C : ℝ} (hC : ‖fderiv ℝ V (complexSpatialProjection c x)‖ ≤ C) :
    ‖fderiv ℝ (liftedSpatialField c V) x‖ ≤ 2 * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  rw [liftedSpatialField_fderiv c x hV]
  calc
    _ ≤ ‖realSpatialLift c‖ *
        (‖fderiv ℝ V (complexSpatialProjection c x)‖ * ‖complexSpatialProjection c‖) :=
      ((realSpatialLift c).opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (C * 2) := by
      gcongr
      · exact realSpatialLift_norm_le c
      · exact complexSpatialProjection_norm_le c
    _ = 2 * C := by ring

omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem liftedSpatialField_transverse (c : (ι × Fin 3) ≃ Fin N)
    {R : (ι → ℂ) → ℝ} (V : (ι → ℂ) → (ι → ℂ)) (x : Fin N → ℝ)
    (hR : DifferentiableAt ℝ R (complexSpatialProjection c x)) :
    (∑ i, fderiv ℝ (R ∘ complexSpatialProjection c) x (Pi.single i 1) *
      liftedSpatialField c V x i) =
      fderiv ℝ R (complexSpatialProjection c x) (V (complexSpatialProjection c x)) := by
  rw [sum_coordinate_derivative,
    (hR.hasFDerivAt.comp x (complexSpatialProjection c).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, liftedSpatialField,
    complexSpatialProjection_realSpatialLift]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem vectorField_divergence_norm_le {W : (Fin N → ℝ) → (Fin N → ℝ)}
    {x : Fin N → ℝ} (hW : DifferentiableAt ℝ W x)
    {C : ℝ} (hC : ‖fderiv ℝ W x‖ ≤ C) :
    ‖∑ i, fderiv ℝ (fun y => W y i) x (Pi.single i 1)‖ ≤ (N : ℝ) * C := by
  calc
    _ ≤ ∑ i, ‖fderiv ℝ (fun y => W y i) x (Pi.single i 1)‖ :=
      norm_sum_le Finset.univ (fun i : Fin N =>
        (fderiv ℝ (fun y => W y i) x) (Pi.single i (1 : ℝ)))
    _ ≤ ∑ _i : Fin N, C := by
      apply Finset.sum_le_sum
      intro i _
      have hi := (ContinuousLinearMap.proj i : (Fin N → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp x hW.hasFDerivAt
      change ‖fderiv ℝ ((ContinuousLinearMap.proj i : (Fin N → ℝ) →L[ℝ] ℝ) ∘ W) x
        (Pi.single i 1)‖ ≤ C
      rw [hi.fderiv]
      change ‖(fderiv ℝ W x (Pi.single i 1)) i‖ ≤ C
      have hsingle : ‖(Pi.single i (1 : ℝ) : Fin N → ℝ)‖ ≤ 1 := by
        apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
        intro j
        by_cases hj : i = j <;> simp [hj]
      calc
        _ ≤ ‖fderiv ℝ W x (Pi.single i 1)‖ := norm_le_pi_norm _ _
        _ ≤ ‖fderiv ℝ W x‖ * ‖(Pi.single i (1 : ℝ) : Fin N → ℝ)‖ :=
          (fderiv ℝ W x).le_opNorm _
        _ ≤ ‖fderiv ℝ W x‖ * 1 := by
          exact mul_le_mul_of_nonneg_left hsingle (norm_nonneg _)
        _ ≤ C := by simpa only [mul_one] using hC
    _ = (N : ℝ) * C := by simp

omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem abs_coordinate_le_complexProjection_norm (c : (ι × Fin 3) ≃ Fin N)
    (x : Fin N → ℝ) (j : Fin N) (hj : (c.symm j).2 ≠ 0) :
    ‖x j‖ ≤ ‖complexSpatialProjection c x‖ := by
  rcases c.surjective j with ⟨⟨i, k⟩, rfl⟩
  simp only [Equiv.symm_apply_apply] at hj
  fin_cases k
  · exact False.elim (hj rfl)
  · have h := Complex.abs_re_le_norm (complexSpatialProjection c x i)
    simp only [complexSpatialProjection_apply, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul,
      mul_zero, sub_zero, add_zero] at h
    exact h.trans (norm_le_pi_norm (complexSpatialProjection c x) i)
  · have h := Complex.abs_im_le_norm (complexSpatialProjection c x i)
    simp only [complexSpatialProjection_apply, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul,
      one_mul, zero_add] at h
    exact h.trans (norm_le_pi_norm (complexSpatialProjection c x) i)

omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem liftedSpatialField_zero_real (c : (ι × Fin 3) ≃ Fin N)
    (V : (ι → ℂ) → (ι → ℂ)) (x : Fin N → ℝ) (j : Fin N)
    (hj : (c.symm j).2 = 0) : liftedSpatialField c V x j = 0 := by
  simp [liftedSpatialField, realSpatialLift, hj]

end OAI.Analysis.PDE.Green
end
end WrapFile0469

noncomputable section WrapFile0470
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory OAI.Analysis.Calculus.Current
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalBoxLower (c : (ι × Fin 3) ≃ Fin (m + 1)) (j : Fin (m + 1)) : ℝ :=
  if (c.symm j).2 = 0 then 0 else -29

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalBoxUpper (c : (ι × Fin 3) ≃ Fin (m + 1)) (j : Fin (m + 1)) : ℝ :=
  if (c.symm j).2 = 0 then 1 else 29

omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalBoxLower_le_upper (c : (ι × Fin 3) ≃ Fin (m + 1)) :
    physicalBoxLower c ≤ physicalBoxUpper c := by
  intro j
  simp only [physicalBoxLower, physicalBoxUpper]
  split_ifs <;> norm_num

omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalBox_compatible_faces (c : (ι × Fin 3) ≃ Fin (m + 1))
    (R : (ι → ℂ) → ℝ) (V : (ι → ℂ) → (ι → ℂ))
    (hbounded : ∀ q, R q ≤ 0 → ‖q‖ ≤ 28) :
    CompatibleBoxFaces (physicalBoxLower c) (physicalBoxUpper c)
      (R ∘ complexSpatialProjection c) (fun i x => liftedSpatialField c V x i) := by
  intro i y hy
  by_cases hi : (c.symm i).2 = 0
  · exact Or.inr (Or.inr ⟨liftedSpatialField_zero_real c V _ i hi,
      liftedSpatialField_zero_real c V _ i hi⟩)
  · apply Or.inr ∘ Or.inl
    constructor
    · by_contra hn
      have hb := hbounded _ (le_of_lt (lt_of_not_ge hn))
      have hc := abs_coordinate_le_complexProjection_norm c
        (i.insertNth (physicalBoxUpper c i) y) i hi
      simp only [Fin.insertNth_apply_same, physicalBoxUpper, ite_eq_right hi, Real.norm_eq_abs,
        abs_of_nonneg (show (0 : ℝ) ≤ 29 by norm_num)] at hc
      simp only [physicalBoxUpper, ite_eq_right hi] at hb
      linarith
    · by_contra hn
      have hb := hbounded _ (le_of_lt (lt_of_not_ge hn))
      have hc := abs_coordinate_le_complexProjection_norm c
        (i.insertNth (physicalBoxLower c i) y) i hi
      simp only [Fin.insertNth_apply_same, physicalBoxLower, ite_eq_right hi, Real.norm_eq_abs,
        abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 29 by norm_num)] at hc
      simp only [physicalBoxLower, ite_eq_right hi] at hb
      linarith

omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_extension_cutoff_bound (c : (ι × Fin 3) ≃ Fin (m + 1))
    {R : (ι → ℂ) → ℝ} {V : (ι → ℂ) → (ι → ℂ)}
    (hR : ContDiff ℝ 3 R) (hV : ContDiff ℝ 3 V)
    {C S : ℝ} (hC : 0 ≤ C) (hS : ∀ t, ‖transitionSlope t‖ ≤ S)
    (hgeom : ∀ q, R q ≤ 0 →
      1 ≤ fderiv ℝ R q (V q) + (R q) ^ 2 ∧
      ‖fderiv ℝ V q‖ ≤ C ∧ ‖R q‖ ≤ 1 ∧ ‖q‖ ≤ 28)
    (k : ℕ) :
    (∫ x in Icc (physicalBoxLower c) (physicalBoxUpper c),
      normalCutoffWeight (R (complexSpatialProjection c x)) k) ≤
      ((m + 1 : ℝ) * (2 * C) + S) *
        boxVolume (physicalBoxLower c) (physicalBoxUpper c) := by
  have hW := contDiff_liftedSpatialField c hV
  have hR' : ContDiff ℝ 1 (R ∘ complexSpatialProjection c) :=
    (hR.of_le (by norm_num)).comp (complexSpatialProjection c).contDiff
  have hF : ∀ i, ContDiff ℝ 1 (fun x => liftedSpatialField c V x i) := fun i =>
    (ContinuousLinearMap.proj i : (Fin (m + 1) → ℝ) →L[ℝ] ℝ).contDiff.comp
      (hW.of_le (by norm_num))
  have hbound := normalCutoffWeight_integral_bound_on_sublevel
    (physicalBoxLower c) (physicalBoxUpper c) (physicalBoxLower_le_upper c)
    (fun i x => liftedSpatialField c V x i) hF hR'
    (c := 1) (C := S) (D := (m + 1 : ℝ) * (2 * C)) (R := 1)
    (by norm_num) hS (by positivity) (by norm_num) ?_ ?_ ?_
    (physicalBox_compatible_faces c R V (fun q hq => (hgeom q hq).2.2.2)) k
  · simpa only [mul_one, div_one, Function.comp_apply] using hbound
  · intro x hx hneg
    rw [liftedSpatialField_transverse c V x (hR.differentiable (by norm_num) _)]
    exact (hgeom _ (le_of_lt hneg)).1
  · intro x hx hneg
    have hd := vectorField_divergence_norm_le (hW.differentiable (by norm_num) x)
      (liftedSpatialField_derivative_norm_le c x (hV.differentiable (by norm_num) _)
        (hgeom _ (le_of_lt hneg)).2.1)
    simpa only [Nat.cast_add, Nat.cast_one] using hd
  · intro x hx hneg
    exact (hgeom _ (le_of_lt hneg)).2.2.1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_physical_cutoff_bound (d : ℕ)
    (c : (Option (Fin d) × Fin 3) ≃ Fin (m + 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : ℝ) (τ : ℂ), 0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 →
      ∀ k : ℕ, (∫ x in Icc (physicalBoxLower c) (physicalBoxUpper c),
        normalCutoffWeight (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ
          (complexSpatialProjection c x)) k) ≤ M := by
  obtain ⟨C, hC, hCbound⟩ := exists_physical_bounded_extensions d
  obtain ⟨S, hS0, hS⟩ := exists_transitionSlope_bound
  let M := ((m + 1 : ℝ) * (2 * C) + S) * boxVolume (physicalBoxLower c) (physicalBoxUpper c)
  have hvol : 0 ≤ boxVolume (physicalBoxLower c) (physicalBoxUpper c) :=
    integral_nonneg (fun _ => by norm_num)
  refine ⟨M, mul_nonneg (by positivity) hvol, ?_⟩
  intro a τ ha ht ht' k
  obtain ⟨R, V, hR, hV, heq, hneg, hnonpos, hgeom⟩ := hCbound a τ ha ht ht'
  have hw (q : Option (Fin d) → ℂ) :
      normalCutoffWeight (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q) k =
        normalCutoffWeight (R q) k := by
    by_cases hq : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0
    · rw [((heq q (le_of_lt hq)).1).eq_of_nhds]
    · rw [normalCutoffWeight_zero (le_of_not_gt hq), normalCutoffWeight_zero
        (le_of_not_gt (fun h => hq ((hneg q).mp h)))]
  calc
    _ = ∫ x in Icc (physicalBoxLower c) (physicalBoxUpper c),
        normalCutoffWeight (R (complexSpatialProjection c x)) k :=
      setIntegral_congr_fun measurableSet_Icc (fun x _ => hw _)
    _ ≤ M := physical_extension_cutoff_bound c hR hV hC.le hS hgeom k

end OAI.Analysis.PDE.Green
end
end WrapFile0470

noncomputable section WrapFile0460
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped ContDiff Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def periodicPhysicalFiberIntegral {E : Type} {d k : ℕ}
    (a : ℝ) (τ : E → ℂ)
    (f : (E × (Fin k → ℝ)) × (Option (Fin d) → ℂ) → ℝ) (z : E) : ℝ :=
  ∫ x in Icc (0 : Fin k → ℝ) 1,
    ∫ q in {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (τ z) q < 0}, f ((z, x), q)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_periodicPhysicalFiberIntegral {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {d k : ℕ} (a : ℝ) (ha : 0 < a) (τ : E → ℂ) (hτ : ContDiff ℝ ∞ τ)
    (f : (E × (Fin k → ℝ)) × (Option (Fin d) → ℂ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (periodicPhysicalFiberIntegral a τ f) {z | a < ‖τ z‖} := by
  have hinner := contDiffOn_physical_fiber_integral a ha
    (fun p : E × (Fin k → ℝ) => τ p.1) (hτ.comp contDiff_fst) f hf
  exact contDiffOn_compact_setIntegral volume isCompact_Icc measurableSet_Icc
    (Subset.rfl) isCompact_Icc.measure_lt_top
    (isOpen_lt continuous_const hτ.continuous.norm)
    (isOpen_lt continuous_const (hτ.continuous.comp continuous_fst).norm)
    _ hinner (by intros; assumption)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_periodicPhysicalCombinedEnergy {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {d k n s : ℕ} (a : ℝ) (ha : 0 < a) (τ : E → ℂ) (hτ : ContDiff ℝ ∞ τ)
    (L : (E × (Fin k → ℝ)) × (Option (Fin d) → ℂ) → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)
    (hL : ContDiff ℝ ∞ L) (e : Fin s → Quaternion ℝ) (lam : ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : ContDiff ℝ ∞ A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hB : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ u) :
    ContDiffOn ℝ ∞
      (periodicPhysicalFiberIntegral a τ (fun p => combinedEnergyDensity e lam A B u (L p)))
      {z | a < ‖τ z‖} :=
  contDiffOn_periodicPhysicalFiberIntegral a ha τ hτ _
    ((contDiff_combinedEnergyDensity e lam hA hB hu).comp hL)

end OAI.Analysis.PDE.Green
end
end WrapFile0460

noncomputable section WrapFile0461
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalSpatialEquiv (d : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 ≃ᵐ
    ((Fin (d + 1) → ℝ) × (Option (Fin d) → ℂ)) :=
  (spatialRealComplexEquiv (Fin (d + 1))).trans
    ((MeasurableEquiv.refl _).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ => ℂ) (finSuccEquiv d)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurePreserving_physicalSpatialEquiv (d : ℕ) :
    MeasurePreserving (physicalSpatialEquiv d) :=
  (measurePreserving_spatialRealComplexEquiv (Fin (d + 1))).trans
    ((MeasurePreserving.id volume).prod
      (volume_measurePreserving_piCongrLeft (fun _ => ℂ) (finSuccEquiv d)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalSpatialEmbedding (d : ℕ) (x : Fin (d + 1) → ℝ) (q : Option (Fin d) → ℂ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 := (physicalSpatialEquiv d).symm (x, q)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalSpatialEmbedding_eq (d : ℕ) (x : Fin (d + 1) → ℝ)
    (q : Option (Fin d) → ℂ) :
    physicalSpatialEmbedding d x q =
      spatialRealComplexEmbedding (Fin (d + 1)) x (fun i => q (finSuccEquiv d i)) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_physicalSpatialEmbedding (d : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (fun p : (Fin (d + 1) → ℝ) × (Option (Fin d) → ℂ) =>
      physicalSpatialEmbedding d p.1 p.2) := by
  simp only [physicalSpatialEmbedding_eq]
  have hq : ContDiff ℝ k
      (fun p : (Fin (d + 1) → ℝ) × (Option (Fin d) → ℂ) =>
        fun i => p.2 (finSuccEquiv d i)) := by fun_prop
  exact (contDiff_spatialRealComplexEmbedding (Fin (d + 1)) k).comp
    (contDiff_fst.prodMk hq)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalSpatialFiber (d : ℕ) (a : ℝ) (τ : ℂ) : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :=
  (physicalSpatialEquiv d) ⁻¹'
    (Icc (0 : Fin (d + 1) → ℝ) 1 ×ˢ {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0})

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_physical_fiber {d : ℕ} (a : ℝ) (τ : ℂ) (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    IsOpen {q : Option (Fin d) → ℂ | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0} := by
  apply (OAI.Analysis.Calculus.Current.contDiffOn_physicalFiberDefining (1 / 10) a τ).continuousOn.isOpen_preimage
    (OAI.Analysis.Calculus.Current.isOpen_physicalRegularDomain τ) ?_ isOpen_Iio
  intro q hq
  change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0 at hq
  exact OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht (by change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 1; linarith)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalSpatialFiber_integral {d : ℕ} (a : ℝ) (τ : ℂ) (ha : 0 < a)
    (ht : a ≤ ‖τ‖) {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ}
    (hf : IntegrableOn f (physicalSpatialFiber d a τ)) :
    (∫ y in physicalSpatialFiber d a τ, f y) =
      ∫ x in Icc (0 : Fin (d + 1) → ℝ) 1,
        ∫ q in {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0},
          f (physicalSpatialEmbedding d x q) := by
  classical
  let e := physicalSpatialEquiv d
  let K := Icc (0 : Fin (d + 1) → ℝ) 1
  let D := {q : Option (Fin d) → ℂ | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0}
  have hKD : MeasurableSet (K ×ˢ D) := measurableSet_Icc.prod
    (isOpen_physical_fiber a τ ha ht).measurableSet
  have hS : MeasurableSet (e ⁻¹' (K ×ˢ D)) := hKD.preimage e.measurable
  have hmp := (measurePreserving_physicalSpatialEquiv d).symm
  have hi := hmp.integrable_comp_of_integrable ((integrable_indicator_iff hS).2 hf)
  have he : (fun p => ((e ⁻¹' (K ×ˢ D)).indicator f) (e.symm p)) =
      (K ×ˢ D).indicator (fun p => f (e.symm p)) := by
    funext p
    have hp : e.symm p ∈ e ⁻¹' (K ×ˢ D) ↔ p ∈ K ×ˢ D := by
      change e (e.symm p) ∈ K ×ˢ D ↔ p ∈ K ×ˢ D
      rw [e.apply_symm_apply]
    simp only [indicator, hp]
  have hp : IntegrableOn (fun p => f (e.symm p)) (K ×ˢ D) :=
    (integrable_indicator_iff hKD).1 (he ▸ hi)
  change (∫ y in e ⁻¹' (K ×ˢ D), f y) = _
  rw [← integral_indicator hS]
  calc
    _ = ∫ p, ((e ⁻¹' (K ×ˢ D)).indicator f) (e.symm p) :=
      (hmp.integral_comp e.symm.measurableEmbedding _).symm
    _ = ∫ p in K ×ˢ D, f (e.symm p) := by rw [he, integral_indicator hKD]
    _ = _ := by
      rw [Measure.volume_eq_prod] at hp ⊢
      exact setIntegral_prod _ hp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalSpatialFiber_bounded (d : ℕ) (a : ℝ) (τ : ℂ) (ha : 0 < a)
    (ht : a ≤ ‖τ‖) : Bornology.IsBounded (physicalSpatialFiber d a τ) := by
  have hK := isCompact_Icc (α := Fin (d + 1) → ℝ)
    (a := 0) (b := 1)
  have hD := OAI.Analysis.Calculus.Current.isCompact_physical_fiber_sublevel (d := d) a τ ha ht (0 : ℝ) (by norm_num)
  have hc := (hK.prod hD).image (contDiff_physicalSpatialEmbedding d 0).continuous
  apply hc.isBounded.subset
  intro y hy
  refine ⟨physicalSpatialEquiv d y, ⟨hy.1, ?_⟩, (physicalSpatialEquiv d).symm_apply_apply y⟩
  exact (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ ((physicalSpatialEquiv d y).2) < 0 from hy.2).le

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_real_physical_fiber_integral {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {d : ℕ} (a : ℝ) (ha : 0 < a) (τ : E → ℂ) (hτ : ContDiff ℝ ∞ τ)
    (f : E × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞
      (fun z => ∫ y in physicalSpatialFiber d a (τ z), f (z, y))
      {z | a < ‖τ z‖} := by
  have hL : ContDiff ℝ ∞
      (fun p : (E × (Fin (d + 1) → ℝ)) × (Option (Fin d) → ℂ) =>
        (p.1.1, physicalSpatialEmbedding d p.1.2 p.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_physicalSpatialEmbedding d ∞).comp
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  have hphys := contDiffOn_periodicPhysicalFiberIntegral a ha τ hτ _ (hf.comp hL)
  apply hphys.congr
  intro z hz
  exact physicalSpatialFiber_integral a (τ z) ha (le_of_lt hz)
    (OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded (physicalSpatialFiber_bounded d a (τ z) ha (le_of_lt hz))
      (hf.continuous.comp (continuous_const.prodMk continuous_id)))

end OAI.Analysis.PDE.Green
end
end WrapFile0461

noncomputable section WrapFile0472
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open scoped Topology ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalSpatialProjection (d : ℕ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 →L[ℝ] (Option (Fin d) → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    Complex.ofRealCLM.comp (EuclideanSpace.proj ((finSuccEquiv d).symm i, 1)) +
      Complex.I • Complex.ofRealCLM.comp
        (EuclideanSpace.proj ((finSuccEquiv d).symm i, 2))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalSpatialProjection_apply (d : ℕ) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3)
    (i : Option (Fin d)) :
    physicalSpatialProjection d y i =
      (y ((finSuccEquiv d).symm i, 1) : ℂ) +
        Complex.I * (y ((finSuccEquiv d).symm i, 2) : ℂ) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalSpatialProjection_embedding (d : ℕ) (x : Fin (d + 1) → ℝ)
    (q : Option (Fin d) → ℂ) :
    physicalSpatialProjection d (physicalSpatialEmbedding d x q) = q := by
  ext i
  simp [physicalSpatialProjection_apply, physicalSpatialEmbedding_eq,
    spatialRealComplexEmbedding_apply, Complex.ext_iff]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalSpatialProjection_eq (d : ℕ) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    physicalSpatialProjection d y = (physicalSpatialEquiv d y).2 := by
  have h := physicalSpatialProjection_embedding d (physicalSpatialEquiv d y).1
    (physicalSpatialEquiv d y).2
  simpa only [physicalSpatialEmbedding, Prod.mk.eta,
    MeasurableEquiv.symm_apply_apply] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalSpatialEquiv_fst (d : ℕ) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3)
    (i : Fin (d + 1)) : (physicalSpatialEquiv d y).1 i = y (i, 0) := by
  have h : physicalSpatialEmbedding d (physicalSpatialEquiv d y).1
      (physicalSpatialEquiv d y).2 = y :=
    (physicalSpatialEquiv d).symm_apply_apply y
  have hi := congrArg (fun z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 => z (i, 0)) h
  simpa only [physicalSpatialEmbedding_eq, spatialRealComplexEmbedding_apply,
    Matrix.cons_val_zero] using hi

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalOptionCoordinates {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1)) :
    (Option (Fin d) × Fin 3) ≃ Fin (m + 1) :=
  (Equiv.prodCongr (finSuccEquiv d).symm (Equiv.refl (Fin 3))).trans c

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_euclideanCoordinates_apply {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (j : Fin (m + 1)) :
    euclideanCoordinates c x j = x (c.symm j) := by
  obtain ⟨i, rfl⟩ := c.surjective j
  simp [euclideanCoordinates, ContinuousLinearEquiv.piCongrLeft,
    Equiv.piCongrLeft_apply_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexSpatialProjection_euclidean {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    complexSpatialProjection (physicalOptionCoordinates c) (euclideanCoordinates c x) =
      physicalSpatialProjection d x := by
  ext i
  simp [complexSpatialProjection_apply, physicalSpatialProjection_apply,
    physicalOptionCoordinates, physical_euclideanCoordinates_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalOptionCoordinates_slot {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1)) (j : Fin (m + 1)) :
    ((physicalOptionCoordinates c).symm j).2 = (c.symm j).2 := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalSpatialFiber_eq_cell {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (a : ℝ) (τ : ℂ) (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4)
    {R : (Option (Fin d) → ℂ) → ℝ}
    (hneg : ∀ q, R q < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) :
    physicalSpatialFiber d a τ =
      (euclideanCoordinates c ⁻¹'
        Icc (physicalBoxLower (physicalOptionCoordinates c))
          (physicalBoxUpper (physicalOptionCoordinates c))) ∩
        {y | R (physicalSpatialProjection d y) < 0} := by
  ext y
  change ((physicalSpatialEquiv d y).1 ∈ Icc 0 1 ∧
      OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ (physicalSpatialEquiv d y).2 < 0) ↔ _
  rw [← physicalSpatialProjection_eq]
  constructor
  · rintro ⟨hX, hq⟩
    refine ⟨?_, (hneg _).mpr hq⟩
    have hb : ‖physicalSpatialProjection d y‖ ≤ 28 := by
      have hh := OAI.Analysis.Calculus.Current.physical_fiber_collar_norm_bound a τ (physicalSpatialProjection d y)
        ha ht (hq.le.trans (by norm_num))
      linarith
    constructor
    · intro j
      by_cases hj : (c.symm j).2 = 0
      · have hci : c.symm j = ((c.symm j).1, 0) := Prod.ext rfl hj
        simp only [physicalBoxLower, physicalOptionCoordinates_slot, hj, ite_true,
          physical_euclideanCoordinates_apply]
        rw [hci]
        simpa only [physicalSpatialEquiv_fst, Pi.zero_apply] using hX.1 (c.symm j).1
      · have hh := abs_coordinate_le_complexProjection_norm
          (physicalOptionCoordinates c) (euclideanCoordinates c y) j hj
        rw [complexSpatialProjection_euclidean] at hh
        have hl := (abs_le.mp ((Real.norm_eq_abs _ ▸ hh).trans hb)).1
        simpa [physicalBoxLower, physicalOptionCoordinates_slot, hj] using
          (show (-29 : ℝ) ≤ euclideanCoordinates c y j by linarith)
    · intro j
      by_cases hj : (c.symm j).2 = 0
      · have hci : c.symm j = ((c.symm j).1, 0) := Prod.ext rfl hj
        simp only [physicalBoxUpper, physicalOptionCoordinates_slot, hj, ite_true,
          physical_euclideanCoordinates_apply]
        rw [hci]
        simpa only [physicalSpatialEquiv_fst, Pi.one_apply] using hX.2 (c.symm j).1
      · have hh := abs_coordinate_le_complexProjection_norm
          (physicalOptionCoordinates c) (euclideanCoordinates c y) j hj
        rw [complexSpatialProjection_euclidean] at hh
        have hl := (abs_le.mp ((Real.norm_eq_abs _ ▸ hh).trans hb)).2
        simpa [physicalBoxUpper, physicalOptionCoordinates_slot, hj] using
          (show euclideanCoordinates c y j ≤ (29 : ℝ) by linarith)
  · rintro ⟨hbox, hr⟩
    refine ⟨⟨?_, ?_⟩, (hneg _).mp hr⟩
    · intro i
      have h := hbox.1 (c (i, 0))
      simpa [physicalBoxLower, physicalOptionCoordinates_slot, physicalSpatialEquiv_fst,
        physical_euclideanCoordinates_apply] using h
    · intro i
      have h := hbox.2 (c (i, 0))
      simpa [physicalBoxUpper, physicalOptionCoordinates_slot, physicalSpatialEquiv_fst,
        physical_euclideanCoordinates_apply] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_physical_spatial_defining (d : ℕ) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4) :
    ∃ R : (Option (Fin d) → ℂ) → ℝ,
      ContDiff ℝ 3 R ∧
      (∀ q, R q < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) ∧
      (∀ q, R q = 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q = 0) ∧
      (∀ q, R q ≤ 0 → ‖q‖ ≤ 28) ∧
      (∀ y, R (physicalSpatialProjection d y) = 0 →
        fderiv ℝ (fun v => R (physicalSpatialProjection d v)) y ≠ 0) := by
  obtain ⟨C, hC, hgeom⟩ := exists_physical_bounded_extensions d
  obtain ⟨R, V, hR, hV, heq, hneg, hnonpos, hbound⟩ := hgeom a τ ha ht ht'
  refine ⟨R, hR, hneg, ?_, fun q hq => (hbound q hq).2.2.2, ?_⟩
  · intro q
    constructor
    · intro hq
      have hq' := (hnonpos q).mp hq.le
      exact (heq q hq').1.eq_of_nhds.symm.trans hq
    · intro hq
      exact (heq q hq.le).1.eq_of_nhds.trans hq
  · intro y hy hz
    let q := physicalSpatialProjection d y
    have htrans := (hbound q hy.le).1
    have hd : fderiv ℝ (fun v => R (physicalSpatialProjection d v)) y =
        (fderiv ℝ R q).comp (physicalSpatialProjection d) :=
      (((hR.differentiable (by norm_num) q).hasFDerivAt).comp y
        (physicalSpatialProjection d).hasFDerivAt).fderiv
    have h := congrArg
      (fun L : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 →L[ℝ] ℝ =>
        L (physicalSpatialEmbedding d 0 (V q))) (hd.symm.trans hz)
    simp only [ContinuousLinearMap.comp_apply, physicalSpatialProjection_embedding,
      zero_apply] at h
    change 1 ≤ fderiv ℝ R q (V q) + (R q) ^ 2 at htrans
    change R q = 0 at hy
    rw [h, hy] at htrans
    norm_num at htrans

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_cell_compatible_faces {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (R : (Option (Fin d) → ℂ) → ℝ)
    (hbounded : ∀ q, R q ≤ 0 → ‖q‖ ≤ 28)
    (F : (Fin (d + 1) × Fin 3) → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ)
    (hperiod : ∀ p j x, F p (x + OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)) = F p x) :
    CompatibleCellFaces c (physicalBoxLower (physicalOptionCoordinates c))
      (physicalBoxUpper (physicalOptionCoordinates c))
      (fun x => R (physicalSpatialProjection d x)) F := by
  intro i y hy
  let e := euclideanCoordinates c
  let cp := physicalOptionCoordinates c
  by_cases hi : (c.symm i).2 = 0
  · apply Or.inl
    constructor
    · simp only [← complexSpatialProjection_euclidean c, ContinuousLinearEquiv.apply_symm_apply]
      apply congrArg R
      simpa only [Fin.update_insertNth] using
        complexSpatialProjection_update_real cp
          (i.insertNth (physicalBoxLower cp i) y) i (physicalBoxUpper cp i) hi
    · have hdiff : physicalBoxUpper cp i - physicalBoxLower cp i = 1 := by
        simp [cp, physicalBoxUpper, physicalBoxLower, physicalOptionCoordinates_slot, hi]
      have hci : c.symm i = ((c.symm i).1, 0) := Prod.ext rfl hi
      rw [insertNth_eq_add_single, hdiff, map_add, euclideanCoordinates_symm_single, hci]
      exact hperiod _ _ _
  · apply Or.inr ∘ Or.inl
    constructor
    · by_contra hn
      have hb := hbounded _ (le_of_lt (lt_of_not_ge hn))
      have hc := abs_coordinate_le_complexProjection_norm cp
        (i.insertNth (physicalBoxUpper cp i) y) i hi
      have hp := complexSpatialProjection_euclidean c
        (e.symm (i.insertNth (physicalBoxUpper cp i) y))
      simp only [e, ContinuousLinearEquiv.apply_symm_apply] at hp
      rw [hp] at hc
      simp only [Fin.insertNth_apply_same, cp, physicalBoxUpper,
        physicalOptionCoordinates_slot, hi, ite_false, Real.norm_eq_abs,
        abs_of_nonneg (show (0 : ℝ) ≤ 29 by norm_num)] at hc
      simp only [physicalBoxUpper, physicalOptionCoordinates_slot, hi, ite_false] at hb
      linarith
    · by_contra hn
      have hb := hbounded _ (le_of_lt (lt_of_not_ge hn))
      have hc := abs_coordinate_le_complexProjection_norm cp
        (i.insertNth (physicalBoxLower cp i) y) i hi
      have hp := complexSpatialProjection_euclidean c
        (e.symm (i.insertNth (physicalBoxLower cp i) y))
      simp only [e, ContinuousLinearEquiv.apply_symm_apply] at hp
      rw [hp] at hc
      simp only [Fin.insertNth_apply_same, cp, physicalBoxLower,
        physicalOptionCoordinates_slot, hi, ite_false, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (show (0 : ℝ) ≤ 29 by norm_num)] at hc
      simp only [physicalBoxLower, physicalOptionCoordinates_slot, hi, ite_false] at hb
      linarith

end OAI.Analysis.PDE.Green
end
end WrapFile0472

noncomputable section WrapFile0475
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped ContDiff Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def energyTimeInjectionLinear (n s : ℕ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s where
  toFun := timeInjection n s
  map_add' x y := by
    ext ⟨i, j⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [timeInjection]
  map_smul' c x := by
    ext ⟨i, j⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [timeInjection]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_fiberEmbedding (n s : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s =>
      fiberEmbedding n s p.1 p.2) :=
  ((energyTimeInjectionLinear n s).toContinuousLinearMap.contDiff.comp contDiff_fst).add
    ((spatialInjection n s).contDiff.comp contDiff_snd)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def energyComplexTime (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) : ℂ :=
  (z (0, 1) : ℂ) + Complex.I * (z (0, 2) : ℂ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_energyComplexTime (k : ℕ∞ω) : ContDiff ℝ k energyComplexTime := by
  have h₁ : ContDiff ℝ k (fun z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 => z (0, 1)) := by fun_prop
  have h₂ : ContDiff ℝ k (fun z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 => z (0, 2)) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h₁).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h₂))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalEnergyCell (d : ℕ) (a : ℝ) : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :=
  {v | (timeSpaceEquiv (d + 1) 3 v).2 ∈
    physicalSpatialFiber d a (energyComplexTime (timeSpaceEquiv (d + 1) 3 v).1)}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalEnergyCell_fiber (d : ℕ) (a : ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
    (fiberEmbedding (d + 1) 3 z) ⁻¹' physicalEnergyCell d a =
      physicalSpatialFiber d a (energyComplexTime z) := by
  ext y
  change (timeSpaceEquiv (d + 1) 3 (fiberEmbedding (d + 1) 3 z y)).2 ∈
      physicalSpatialFiber d a
        (energyComplexTime (timeSpaceEquiv (d + 1) 3 (fiberEmbedding (d + 1) 3 z y)).1) ↔ _
  rw [← timeSpaceEquiv_symm_apply, MeasurableEquiv.apply_symm_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_physicalCombinedEnergy {d : ℕ} (a : ℝ) (ha : 0 < a)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ)}
    (hA : ContDiff ℝ ∞ A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hB : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ u) :
    ContDiffOn ℝ ∞
      (setFiberCombinedEnergy e lam (physicalEnergyCell d a) A B u)
      {z | a < ‖energyComplexTime z‖} := by
  have h := contDiffOn_real_physical_fiber_integral a ha energyComplexTime
    (contDiff_energyComplexTime ∞)
    (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 =>
      combinedEnergyDensity e lam A B u (fiberEmbedding (d + 1) 3 p.1 p.2))
    ((contDiff_combinedEnergyDensity e lam hA hB hu).comp
      (contDiff_fiberEmbedding (d + 1) 3 ∞))
  have he : setFiberCombinedEnergy e lam (physicalEnergyCell d a) A B u =
      (fun z => ∫ y in physicalSpatialFiber d a (energyComplexTime z),
        combinedEnergyDensity e lam A B u (fiberEmbedding (d + 1) 3 z y)) := by
    funext z
    unfold setFiberCombinedEnergy
    rw [physicalEnergyCell_fiber]
  rw [he]
  exact h

end OAI.Analysis.PDE.Green
end
end WrapFile0475

noncomputable section WrapFile0476
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fullPhysicalProjection (d : ℕ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 →L[ℝ] (ℂ × (Option (Fin d) → ℂ)) :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj ((0 : Fin (d + 2)), (1 : Fin 3))) +
    Complex.I • Complex.ofRealCLM.comp
      (EuclideanSpace.proj ((0 : Fin (d + 2)), (2 : Fin 3)))).prod
  (ContinuousLinearMap.pi fun i =>
    Complex.ofRealCLM.comp (EuclideanSpace.proj (((finSuccEquiv d).symm i).succ, (1 : Fin 3))) +
      Complex.I • Complex.ofRealCLM.comp
        (EuclideanSpace.proj (((finSuccEquiv d).symm i).succ, (2 : Fin 3))))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullPhysicalProjection_fiber (d : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    fullPhysicalProjection d (fiberEmbedding (d + 1) 3 z y) =
      (energyComplexTime z, physicalSpatialProjection d y) := by
  apply Prod.ext
  · change ((fiberEmbedding (d + 1) 3 z y (0, 1) : ℂ) +
        Complex.I * (fiberEmbedding (d + 1) 3 z y (0, 2) : ℂ)) = _
    simp [fiberEmbedding, timeInjection, spatialInjection, spatialInjectionLinear,
      energyComplexTime]
  · ext i
    change ((fiberEmbedding (d + 1) 3 z y (((finSuccEquiv d).symm i).succ, 1) : ℂ) +
      Complex.I * (fiberEmbedding (d + 1) 3 z y (((finSuccEquiv d).symm i).succ, 2) : ℂ)) = _
    simp [fiberEmbedding, timeInjection, spatialInjection, spatialInjectionLinear,
      physicalSpatialProjection_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullPhysicalProjection_eq (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    fullPhysicalProjection d x =
      (energyComplexTime (timeSpaceEquiv (d + 1) 3 x).1,
        physicalSpatialProjection d (timeSpaceEquiv (d + 1) 3 x).2) := by
  have h := fullPhysicalProjection_fiber d (timeSpaceEquiv (d + 1) 3 x).1
    (timeSpaceEquiv (d + 1) 3 x).2
  simpa only [← timeSpaceEquiv_symm_apply, Prod.mk.eta,
    MeasurableEquiv.symm_apply_apply] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullPhysicalProjection_fst (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    (fullPhysicalProjection d x).1 = energyComplexTime (timeProjection (d + 1) 3 x) := by
  rw [fullPhysicalProjection_eq, timeSpaceEquiv_fst]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullPhysicalProjection_real_translation (d : ℕ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (i : Fin (d + 2)) :
    fullPhysicalProjection d (x + OAI.Analysis.PDE.Dirichlet.coordinateVector (i, 0)) = fullPhysicalProjection d x := by
  rw [map_add]
  have hz : fullPhysicalProjection d (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, 0)) = 0 := by
    apply Prod.ext
    · simp [fullPhysicalProjection, OAI.Analysis.PDE.Dirichlet.coordinateVector]
    · ext j
      simp [fullPhysicalProjection, OAI.Analysis.PDE.Dirichlet.coordinateVector]
  rw [hz, add_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullPhysicalProjection_surjective (d : ℕ) :
    Function.Surjective (fullPhysicalProjection d) := by
  rintro ⟨τ, q⟩
  let z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 := WithLp.toLp 2 (fun p => ![(0 : ℝ), τ.re, τ.im] p.2)
  refine ⟨fiberEmbedding (d + 1) 3 z (physicalSpatialEmbedding d 0 q), ?_⟩
  rw [fullPhysicalProjection_fiber, physicalSpatialProjection_embedding]
  apply Prod.ext
  · change (τ.re : ℂ) + Complex.I * (τ.im : ℂ) = τ
    apply Complex.ext <;> simp
  · rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_comp_surjective_ne_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hL : Function.Surjective L) {f : F → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f (L x)) (hne : fderiv ℝ f (L x) ≠ 0) :
    fderiv ℝ (fun y => f (L y)) x ≠ 0 := by
  intro hz
  apply hne
  ext v
  obtain ⟨w, rfl⟩ := hL v
  have h := congrArg (fun D : E →L[ℝ] ℝ => D w)
    ((hf.hasFDerivAt.comp x L.hasFDerivAt).fderiv.symm.trans hz)
  simpa only [ContinuousLinearMap.comp_apply, zero_apply] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullPhysical_extension_regular {d : ℕ}
    {R : (ℂ × (Option (Fin d) → ℂ)) → ℝ} (hR : ContDiff ℝ 1 R)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3}
    (hne : fderiv ℝ R (fullPhysicalProjection d x) ≠ 0) :
    fderiv ℝ (fun y => R (fullPhysicalProjection d y)) x ≠ 0 :=
  fderiv_comp_surjective_ne_zero (fullPhysicalProjection d)
    (fullPhysicalProjection_surjective d) (hR.differentiable (by norm_num) _) hne

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem time_test_eventually_zero_of_notMem {d : ℕ}
    {T : Set ℂ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ}
    (hs : energyComplexTime '' tsupport η ⊆ T)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3} (hx : (fullPhysicalProjection d x).1 ∉ T) :
    (fun y => η (timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) := by
  have ht : timeProjection (d + 1) 3 x ∉ tsupport η := by
    intro h
    apply hx
    rw [fullPhysicalProjection_fst]
    exact hs (mem_image_of_mem energyComplexTime h)
  have hzero : η =ᶠ[𝓝 (timeProjection (d + 1) 3 x)] (fun _ => 0) := by
    have hU : IsOpen ((tsupport η)ᶜ) := isClosed_closure.isOpen_compl
    filter_upwards [hU.mem_nhds ht] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hzero.comp_tendsto ((timeProjection (d + 1) 3).continuous.tendsto x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullPhysical_extension_regular_or_test_zero {d : ℕ}
    {R : (ℂ × (Option (Fin d) → ℂ)) → ℝ} (hR : ContDiff ℝ 1 R)
    {T : Set ℂ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ}
    (hs : energyComplexTime '' tsupport η ⊆ T)
    (hreg : ∀ τ ∈ T, ∀ q, R (τ, q) = 0 → fderiv ℝ R (τ, q) ≠ 0)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : R (fullPhysicalProjection d x) = 0) :
    fderiv ℝ (fun y => R (fullPhysicalProjection d y)) x ≠ 0 ∨
      (fun y => η (timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) := by
  by_cases ht : (fullPhysicalProjection d x).1 ∈ T
  · exact Or.inl (fullPhysical_extension_regular hR
      (hreg _ ht (fullPhysicalProjection d x).2 hx))
  · exact Or.inr (time_test_eventually_zero_of_notMem hs ht)

end OAI.Analysis.PDE.Green
end
end WrapFile0476

noncomputable section WrapFile0477
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem nullIndexEquiv_symm_none (d : ℕ) :
    (nullIndexEquiv d).symm none = 0 :=
  (nullIndexEquiv d).symm_apply_eq.mpr (nullIndexEquiv_zero d).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem nullIndexEquiv_symm_some_none (d : ℕ) :
    (nullIndexEquiv d).symm (some none) = 1 :=
  (nullIndexEquiv d).symm_apply_eq.mpr (nullIndexEquiv_one d).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem nullIndexEquiv_symm_some_some (d : ℕ) (i : Fin d) :
    (nullIndexEquiv d).symm (some (some i)) = i.succ.succ :=
  (nullIndexEquiv d).symm_apply_eq.mpr (nullIndexEquiv_transverse d i).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalToNullCurrentPoint_imaginary (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    (physicalToNullCurrentPoint d x).2 =
      OAI.Analysis.Calculus.Current.physicalEmbedding (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1 (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2 := by
  funext i
  change (nullCoordinateProjection d
    (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x)).2 i = _
  rw [nullCoordinateProjection_imaginary]
  cases i with
  | none =>
    simp only [nullIndexEquiv_symm_none, nullRotation_action_time]
    apply Complex.ext <;>
      simp [OAI.Analysis.Calculus.Current.physicalEmbedding, OAI.Analysis.Calculus.Current.physicalLift, OAI.Analysis.Calculus.Current.physicalTimeOffset, OAI.Analysis.PDE.Green.fullPhysicalProjection,
        Complex.real_smul, div_eq_mul_inv] <;> ring
  | some i =>
    cases i with
    | none =>
      simp only [nullIndexEquiv_symm_some_none, nullRotation_action_longitudinal]
      apply Complex.ext <;>
        simp [OAI.Analysis.Calculus.Current.physicalEmbedding, OAI.Analysis.Calculus.Current.physicalLift, OAI.Analysis.Calculus.Current.physicalTimeOffset, OAI.Analysis.PDE.Green.fullPhysicalProjection,
          Complex.real_smul, div_eq_mul_inv] <;> ring
    | some i =>
      simp [nullIndexEquiv_symm_some_some, nullRotation_action_transverse,
        OAI.Analysis.Calculus.Current.physicalEmbedding, OAI.Analysis.Calculus.Current.physicalLift, OAI.Analysis.Calculus.Current.physicalTimeOffset, OAI.Analysis.PDE.Green.fullPhysicalProjection]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem imaginaryTime_physicalToNullCurrentPoint (d : ℕ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    OAI.Analysis.Calculus.Current.imaginaryTime (physicalToNullCurrentPoint d x).2 = (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1 := by
  rw [physicalToNullCurrentPoint_imaginary, OAI.Analysis.Calculus.Current.imaginaryTime_physicalEmbedding]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0477

noncomputable section WrapFile0478
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
open scoped Matrix ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalBackground (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) : ℝ :=
  ‖OAI.Analysis.Calculus.Current.phi (physicalToNullCurrentPoint d x).2‖ ^ 2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalBackground_hessian (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x =
      physicalMatrix (OAI.Analysis.Calculus.Current.backgroundHessian (physicalToNullCurrentPoint d x).2) := by
  have hU : IsOpen {z : OAI.Analysis.Calculus.Current.Index d → ℂ | z none ≠ 0} :=
    isOpen_ne.preimage (continuous_apply none)
  have hf : ContDiffOn ℝ 2 (fun z : OAI.Analysis.Calculus.Current.Index d → ℂ => ‖OAI.Analysis.Calculus.Current.phi z‖ ^ 2) {z | z none ≠ 0} := by
    intro z hz
    exact (((OAI.Analysis.Calculus.Current.contDiffAt_phi_real z hz).norm_sq ℂ).of_le (by norm_num)).contDiffWithinAt
  exact quaternionHessian_physical_null hU hf x hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalBackground_mul_current_zero {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (hh : 0 < h) (ha : a ≠ 0) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x *
      physicalPacketCurrent h a κ cR cI v x = 0 := by
  rw [physicalBackground_hessian d x hx, physicalPacketCurrent_eq_physicalMatrix]
  apply physicalMatrix_mul_zero
  exact OAI.Analysis.Calculus.Current.regularizedCurrent_background_mul _ _ h a κ cR cI v
    (physicalToNullCurrentPoint d x).1 (physicalToNullCurrentPoint d x).2 ha hx
    (OAI.Analysis.Calculus.Current.integrable_sourceWave_translates h hh κ cR cI v _ _ hx)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalCurrent_background_pairing_zero {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (hh : 0 < h) (ha : a ≠ 0) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    OAI.OLinearAlgebra.Moore.realTrace (physicalPacketCurrent h a κ cR cI v x *
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x) = 0 := by
  rw [OAI.OLinearAlgebra.Moore.realTrace_mul_comm, physicalBackground_mul_current_zero h a hh ha κ cR cI v x hx]
  simp [OAI.OLinearAlgebra.Moore.realTrace]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0478

noncomputable section WrapFile0479
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
open scoped Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalVector {d : ℕ} (v : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) : Fin (d + 2) → Quaternion ℝ :=
  (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ *ᵥ (v ∘ nullIndexEquiv d)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalMatrix_smul {d : ℕ} (c : ℝ) (M : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)) :
    physicalMatrix (c • M) = c • physicalMatrix M := by
  simp [physicalMatrix, Matrix.submatrix_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalMatrix_outer {d : ℕ} (v : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) :
    physicalMatrix (OAI.Analysis.Calculus.Quaternion.outer v) = OAI.Analysis.Calculus.Quaternion.outer (physicalVector v) := by
  change (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ * OAI.Analysis.Calculus.Quaternion.outer (v ∘ nullIndexEquiv d) *
    OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d) = _
  simpa only [Matrix.conjTranspose_conjTranspose, physicalVector] using!
    OAI.OLinearAlgebra.Moore.outer_congruence (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ (v ∘ nullIndexEquiv d)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalBackground_hessian_rank_one (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x = (4 : ℝ) •
      OAI.Analysis.Calculus.Quaternion.outer (physicalVector (fun b =>
        OAI.Analysis.Calculus.Current.complexK (star (OAI.Analysis.Calculus.Current.phaseRow (OAI.Analysis.Calculus.Current.ratio (physicalToNullCurrentPoint d x).2) b)))) := by
  rw [physicalBackground_hessian d x hx, OAI.Analysis.Calculus.Current.backgroundHessian_formula _ hx,
    physicalMatrix_smul, physicalMatrix_outer]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalBackground_mooreDet_zero (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    OAI.OLinearAlgebra.Moore.mooreDet (d + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x) = 0 := by
  rw [physicalBackground_hessian_rank_one d x hx, OAI.OLinearAlgebra.Moore.mooreDet_smul, OAI.OLinearAlgebra.Moore.mooreDet_outer_zero]
  simp

end OAI.Analysis.PDE.Concentration
end
end WrapFile0479

noncomputable section WrapFile0480
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem physicalVector_zero (d : ℕ) :
    physicalVector (0 : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) = 0 := by
  simp [physicalVector]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalVector_injective (d : ℕ) :
    Function.Injective (physicalVector : (OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) → _) := by
  intro v w h
  have hh := congrArg (fun y => OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d) *ᵥ y) h
  simp only [physicalVector, Matrix.mulVec_mulVec,
    realLift_orthogonal (nullRotation_orthogonal d), Matrix.one_mulVec] at hh
  funext i
  have hi := congrFun hh ((nullIndexEquiv d).symm i)
  simpa using hi

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalMatrix_mulVec {d : ℕ} (M : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ))
    (v : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) :
    physicalMatrix M *ᵥ physicalVector v = physicalVector (M *ᵥ v) := by
  unfold physicalMatrix physicalVector
  have hc (u : Fin (d + 2) → Quaternion ℝ) :
      OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d) *ᵥ ((OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, realLift_orthogonal (nullRotation_orthogonal d), Matrix.one_mulVec]
  simp only [← Matrix.mulVec_mulVec]
  rw [hc, Matrix.submatrix_mulVec_equiv]
  simp [Function.comp_def]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalVector_dot {d : ℕ} (v w : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) :
    star (physicalVector v) ⬝ᵥ physicalVector w = star v ⬝ᵥ w := by
  unfold physicalVector
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, realLift_orthogonal (nullRotation_orthogonal d), Matrix.one_mulVec]
  exact (nullIndexEquiv d).sum_comp (fun i => star (v i) * w i)

end OAI.Analysis.PDE.Concentration
end
end WrapFile0480

noncomputable section WrapFile0482
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open scoped Topology Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalFullDefining (d : ℕ) (a : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) : ℝ :=
  OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (fullPhysicalProjection d x).1 (fullPhysicalProjection d x).2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionGradient_congr_nhds {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s} (h : f =ᶠ[𝓝 x] g) :
    OAI.Analysis.PDE.Dirichlet.quaternionGradient e f x = OAI.Analysis.PDE.Dirichlet.quaternionGradient e g x := by
  unfold OAI.Analysis.PDE.Dirichlet.quaternionGradient
  rw [realGradient_congr_nhds h]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_extension_boundary_germ {d : ℕ} (a : ℝ)
    (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ) {T : Set ℂ}
    (heq : ∀ τ ∈ T, ∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      R =ᶠ[𝓝 (τ, q)] (fun p => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2))
    (hnonpos : ∀ τ ∈ T, ∀ q, R (τ, q) ≤ 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3} (hxT : (fullPhysicalProjection d x).1 ∈ T)
    (hx : R (fullPhysicalProjection d x) = 0) :
    (fun y => R (fullPhysicalProjection d y)) =ᶠ[𝓝 x] physicalFullDefining d a := by
  have hraw := (hnonpos _ hxT _).mp hx.le
  exact (heq _ hxT _ hraw).comp_tendsto ((fullPhysicalProjection d).continuous.tendsto x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_extension_local_boundary_data {d : ℕ} (a : ℝ)
    (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ) {T : Set ℂ}
    (heq : ∀ τ ∈ T, ∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      R =ᶠ[𝓝 (τ, q)] (fun p => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2))
    (hnonpos : ∀ τ ∈ T, ∀ q, R (τ, q) ≤ 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0)
    (hT : ∀ τ ∈ T, a < ‖τ‖ ∧ ‖τ‖ < 4)
    (e : Fin 3 → Quaternion ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ))
    (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ) (ε G : ℝ)
    (hdata : ∀ x, (a < ‖(fullPhysicalProjection d x).1‖ ∧ ‖(fullPhysicalProjection d x).1‖ < 4) →
      physicalFullDefining d a x = 0 → u x = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (physicalFullDefining d a) x) ᵥ* A x‖ ≤ ε ∧
        ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x‖ ≤ G)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3} (hxT : (fullPhysicalProjection d x).1 ∈ T)
    (hx : R (fullPhysicalProjection d x) = 0) :
    ∀ᶠ y in 𝓝 x, R (fullPhysicalProjection d y) = 0 → u y = 0 ∧
      ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (fun z => R (fullPhysicalProjection d z)) y) ᵥ* A y‖ ≤ ε ∧
      ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u y‖ ≤ G := by
  have hg := physical_extension_boundary_germ a R heq hnonpos hxT hx
  have hg' := eventually_eventually_nhds.mpr hg
  have hc : Continuous (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 => ‖(fullPhysicalProjection d y).1‖) :=
    (continuous_fst.comp (fullPhysicalProjection d).continuous).norm
  have hann : ∀ᶠ y in 𝓝 x,
      a < ‖(fullPhysicalProjection d y).1‖ ∧ ‖(fullPhysicalProjection d y).1‖ < 4 :=
    ((isOpen_lt (continuous_const : Continuous fun _ => (_ : ℝ)) hc).inter (isOpen_lt hc continuous_const)).mem_nhds (hT _ hxT)
  filter_upwards [hg', hann] with y hy hya hyr
  change (fun z => R (fullPhysicalProjection d z)) =ᶠ[𝓝 y] physicalFullDefining d a at hy
  have hd := hdata y hya (hy.eq_of_nhds.symm.trans hyr)
  rw [quaternionGradient_congr_nhds e hy]
  exact hd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_extension_common_kernel {d : ℕ} (a : ℝ)
    (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ) {T : Set ℂ}
    (heq : ∀ τ ∈ T, ∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      R =ᶠ[𝓝 (τ, q)] (fun p => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2))
    (hnonpos : ∀ τ ∈ T, ∀ q, R (τ, q) ≤ 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0)
    (e : Fin 3 → Quaternion ℝ) (B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3} (hxT : (fullPhysicalProjection d x).1 ∈ T)
    (hx : R (fullPhysicalProjection d x) = 0)
    (hker : ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e (physicalFullDefining d a) x *ᵥ w = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (physicalFullDefining d a) x) ⬝ᵥ w = 0) :
    ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => R (fullPhysicalProjection d y)) x *ᵥ w = 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (fun y => R (fullPhysicalProjection d y)) x) ⬝ᵥ w = 0 := by
  have hg := physical_extension_boundary_germ a R heq hnonpos hxT hx
  rw [quaternionHessian_congr_nhds e hg, quaternionGradient_congr_nhds e hg]
  exact hker

end OAI.Analysis.PDE.Green
end
end WrapFile0482

noncomputable section WrapFile0481
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
open scoped Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionGradient_slot_comp {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (R : Matrix (Fin n) (Fin n) ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (hf : DifferentiableAt ℝ f (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x)) :
    OAI.Analysis.PDE.Dirichlet.quaternionGradient e (f ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R)) x =
      (OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ *ᵥ OAI.Analysis.PDE.Dirichlet.quaternionGradient e f (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x) := by
  have hd := (hf.hasFDerivAt.comp x (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R)).hasFDerivAt).fderiv
  funext a
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionGradient, OAI.Analysis.Calculus.Quaternion.gradientMap, OAI.Analysis.PDE.Dirichlet.realGradient, hd,
    ContinuousLinearMap.comp_apply, slot_action_coordinateVector, map_sum, map_smul,
    Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, OAI.Analysis.PDE.Dirichlet.realLift_apply]
  simp only [smul_eq_mul, Finset.sum_smul,
    Quaternion.star_smul, star_one, smul_mul_assoc, one_mul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionGradient_nullImaginary {d : ℕ} {f : (OAI.Analysis.Calculus.Current.Index d → ℂ) → ℝ}
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hf : DifferentiableAt ℝ f (nullImaginaryProjection d x)) :
    OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (f ∘ nullImaginaryProjection d) x =
      OAI.Analysis.Calculus.Quaternion.imaginaryGradient f (nullImaginaryProjection d x) ∘ nullIndexEquiv d := by
  have hd := (hf.hasFDerivAt.comp x (nullImaginaryProjection d).hasFDerivAt).fderiv
  funext a
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionGradient, OAI.Analysis.Calculus.Quaternion.gradientMap, OAI.Analysis.PDE.Dirichlet.realGradient, hd,
    ContinuousLinearMap.comp_apply, nullImaginaryProjection_coordinateVector,
    Function.comp_apply, OAI.Analysis.Calculus.Quaternion.imaginaryGradient]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionGradient_physical_null {d : ℕ} {f : (OAI.Analysis.Calculus.Current.Index d → ℂ) → ℝ}
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hf : DifferentiableAt ℝ f (physicalToNullCurrentPoint d x).2) :
    OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => f (physicalToNullCurrentPoint d y).2) x =
      physicalVector (OAI.Analysis.Calculus.Quaternion.imaginaryGradient f (physicalToNullCurrentPoint d x).2) := by
  change OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots
    ((f ∘ nullImaginaryProjection d) ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d))) x = _
  have hf' : DifferentiableAt ℝ f
      (nullImaginaryProjection d (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x)) := hf
  have hc : DifferentiableAt ℝ (f ∘ nullImaginaryProjection d)
      (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x) :=
    hf'.comp _ (nullImaginaryProjection d).differentiableAt
  rw [quaternionGradient_slot_comp OAI.Analysis.Calculus.Quaternion.threeSlots _ _ hc,
    quaternionGradient_nullImaginary _ hf']
  rfl

end OAI.Analysis.PDE.Concentration
end
end WrapFile0481
