import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Compactness.Lindelof
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part054
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part055
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part057
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part058

noncomputable section WrapFile1150
noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weak_negative_divergence
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {R : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    (hR : MemLp R 2 volume) (G : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m)
    (hG : ∀ i, MemLp (G i) 2 volume)
    (hder : ∀ i, HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) R (G i)) :
    MemLp (fun x ↦ -∑ i, G i x i) 2 volume ∧
      WeakDivergenceEquation Ω R (fun x ↦ -∑ i, G i x i) := by
  refine ⟨(memLp_finsetSum _ (fun i _ ↦ memLp_cell_component (hG i) i)).neg, ?_⟩
  intro φ hφ hs hsub
  have hφ2 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hs
  have hD (i : Fin (m + 1)) : MemLp (fun x ↦ fderiv ℝ φ x (Pi.single i 1)) 2 volume :=
    (OAI.Analysis.PDE.Green.continuous_directional (hφ.of_le (by simp)) _).memLp_of_hasCompactSupport
      (hs.fderiv_apply ℝ _)
  have hi (i : Fin (m + 1)) : Integrable (fun x ↦ R x i * fderiv ℝ φ x (Pi.single i 1)) :=
    (memLp_cell_component hR i).integrable_mul (hD i)
  have hgφ (i : Fin (m + 1)) : Integrable (fun x ↦ G i x i * φ x) :=
    (memLp_cell_component (hG i) i).integrable_mul hφ2
  have hinner (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      inner ℝ (R x) (OAI.Analysis.PDE.Variational.cellGradient φ x) = ∑ i, R x i * fderiv ℝ φ x (Pi.single i 1) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, OAI.Analysis.PDE.Variational.cellGradient_apply]
    congr 1
    funext i
    ring
  simp_rw [hinner]
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  have he : (∑ i, ∫ x, R x i * fderiv ℝ φ x (Pi.single i 1)) =
      -∑ i, ∫ x, G i x i * φ x := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hh := (hder i).component i φ (hφ.of_le (by simp)) hs hsub
    linarith
  rw [he]
  simp_rw [neg_mul, Finset.sum_mul]
  rw [integral_neg, integral_finsetSum _ (fun i _ ↦ hgφ i)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_inner_memLp_test
    {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} (hH : MemLp H 2 volume)
    {φ : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun x ↦ inner ℝ (H x) (φ x)) := by
  apply (integrable_inner_compact_test volume (hH.toLp H) hφ hs).congr
  filter_upwards [hH.coeFn_toLp] with x hx
  rw [hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem WeakDivergenceEquation.subtract_flux
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {H R : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    {f r : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hweak : WeakDivergenceEquation Ω (fun x ↦ H x + R x) f)
    (hRder : WeakDivergenceEquation Ω R r)
    (hH : MemLp H 2 volume) (hR : MemLp R 2 volume)
    (hf : MemLp f 2 volume) (hr : MemLp r 2 volume) :
    WeakDivergenceEquation Ω H (fun x ↦ f x - r x) := by
  intro φ hφ hs hsub
  have hiH := integrable_inner_memLp_test hH
    (OAI.Analysis.PDE.Variational.continuous_cellGradient (hφ.of_le (by simp))) (hasCompactSupport_cellGradient hs)
  have hiR := integrable_inner_memLp_test hR
    (OAI.Analysis.PDE.Variational.continuous_cellGradient (hφ.of_le (by simp))) (hasCompactSupport_cellGradient hs)
  have hp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hs
  have he := hweak φ hφ hs hsub
  have heR := hRder φ hφ hs hsub
  simp_rw [inner_add_left] at he
  rw [integral_add hiH hiR, heR] at he
  simp_rw [sub_mul]
  rw [integral_sub (f := fun x ↦ f x * φ x) (g := fun x ↦ r x * φ x)
    (hf.integrable_mul hp) (hr.integrable_mul hp)]
  linarith

end OAI.Analysis.PDE.Weak
end
end WrapFile1150

noncomputable section WrapFile1151
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem H1Zero.gradient_component_eq_of_value_eq
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {p : H1Pair m}
    (hp : p ∈ H1Zero univ) (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ 1 u)
    (heq : ∀ᵐ x ∂volume, x ∈ Ω → p.1 x = u x) (j : Fin (m + 1)) :
    ∀ᵐ x ∂volume, x ∈ Ω → p.2 x j = fderiv ℝ u x (Pi.single j 1) := by
  let du := fun x ↦ fderiv ℝ u x (Pi.single j 1)
  have hdu : Continuous du := OAI.Analysis.PDE.Green.continuous_directional hu _
  have hpj : MemLp (fun x ↦ p.2 x j) 2 volume := memLp_cell_component (Lp.memLp p.2) j
  have hlocal : LocallyIntegrableOn (fun x ↦ p.2 x j - du x) Ω volume :=
    ((hpj.locallyIntegrable (by norm_num)).locallyIntegrableOn Ω).sub
      (hdu.locallyIntegrable.locallyIntegrableOn Ω)
  have hz := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocal ?_
  · filter_upwards [hz] with x hx
    exact fun hxs ↦ sub_eq_zero.mp (hx hxs)
  intro φ hφ hs hsub
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hφ2 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hs
  have hi : Integrable (fun x ↦ φ x * p.2 x j) :=
    hφ2.integrable_mul hpj
  have hd : Integrable (fun x ↦ φ x * du x) :=
    (hφ.continuous.mul hdu).integrable_of_hasCompactSupport hs.mul_right
  have he := OAI.Analysis.PDE.Weak.H1Zero.weak_derivative hp j φ hφ1 hs
  have he' := OAI.Analysis.PDE.Green.integral_directional_by_parts (μ := volume) hφ1 hu hs (Pi.single j 1)
  have hv : (∫ x, p.1 x * fderiv ℝ φ x (Pi.single j 1)) =
      ∫ x, u x * fderiv ℝ φ x (Pi.single j 1) := by
    apply integral_congr_ae
    filter_upwards [heq] with x hx
    by_cases hxs : x ∈ tsupport φ
    · rw [hx (hsub hxs)]
    · have hdφ : fderiv ℝ φ x = 0 := by
        by_contra hn
        exact hxs ((support_fderiv_subset ℝ) hn)
      simp [hdφ]
  rw [hv] at he
  simp only [smul_eq_mul, mul_sub]
  rw [integral_sub hi hd]
  have he'' : (∫ x, φ x * p.2 x j) = -(∫ x, u x * fderiv ℝ φ x (Pi.single j 1)) := by
    simpa only [mul_comm] using he
  have hu' : (∫ x, φ x * du x) = -(∫ x, u x * fderiv ℝ φ x (Pi.single j 1)) := by
    simpa only [du, mul_comm] using he'
  rw [he'', hu', sub_self]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem H1Zero.gradient_eq_of_value_eq
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {p : H1Pair m}
    (hp : p ∈ H1Zero univ) (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ 1 u)
    (heq : ∀ᵐ x ∂volume, x ∈ Ω → p.1 x = u x) :
    ∀ᵐ x ∂volume, x ∈ Ω → p.2 x = OAI.Analysis.PDE.Variational.cellGradient u x := by
  have hcomp := fun j ↦ OAI.Analysis.PDE.Weak.H1Zero.gradient_component_eq_of_value_eq hΩ hp u hu heq j
  filter_upwards [ae_all_iff.mpr hcomp] with x hx
  intro hxs
  ext j
  exact hx j hxs

end OAI.Analysis.PDE.Weak
end
end WrapFile1151

noncomputable section WrapFile1218
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def classicalDivergence (H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) : ℝ :=
  ∑ i : Fin (m + 1), fderiv ℝ (fun y ↦ H y i) x (Pi.single i 1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_classicalDivergence {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    (hH : ContDiff ℝ 1 H) : Continuous (classicalDivergence H) := by
  apply continuous_finsetSum
  intro i _
  exact OAI.Analysis.PDE.Green.continuous_directional
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hH) _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem classicalDivergence_weak_equation {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    (hH : ContDiff ℝ 1 H) (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) :
    WeakDivergenceEquation Ω H (fun x ↦ -classicalDivergence H x) := by
  intro φ hφ hs hsub
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hHi (i : Fin (m + 1)) : ContDiff ℝ 1 (fun y ↦ H y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hH
  have hi (i : Fin (m + 1)) :
      Integrable (fun x ↦ H x i * fderiv ℝ φ x (Pi.single i 1)) :=
    ((hHi i).continuous.mul (OAI.Analysis.PDE.Green.continuous_directional hφ1 _)).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ _).mul_left
  have hdi (i : Fin (m + 1)) :
      Integrable (fun x ↦ fderiv ℝ (fun y ↦ H y i) x (Pi.single i 1) * φ x) :=
    ((OAI.Analysis.PDE.Green.continuous_directional (hHi i) _).mul hφ.continuous).integrable_of_hasCompactSupport
      hs.mul_left
  have hinner (x : OAI.Analysis.PDE.Variational.CellCoordinates m) : inner ℝ (H x) (OAI.Analysis.PDE.Variational.cellGradient φ x) =
      ∑ i, H x i * fderiv ℝ φ x (Pi.single i 1) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, OAI.Analysis.PDE.Variational.cellGradient_apply]
    congr 1
    funext i
    ring
  simp_rw [hinner]
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  have he : (∑ i, ∫ x, H x i * fderiv ℝ φ x (Pi.single i 1)) =
      -∑ i, ∫ x, fderiv ℝ (fun y ↦ H y i) x (Pi.single i 1) * φ x := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hh := OAI.Analysis.PDE.Green.integral_directional_by_parts (μ := volume) hφ1 (hHi i) hs (Pi.single i 1)
    have hh' : (∫ x, fderiv ℝ (fun y ↦ H y i) x (Pi.single i 1) * φ x) =
        -(∫ x, H x i * fderiv ℝ φ x (Pi.single i 1)) := by
      simpa only [mul_comm] using hh
    linarith
  rw [he]
  simp_rw [classicalDivergence, neg_mul, Finset.sum_mul]
  rw [integral_neg, integral_finsetSum _ (fun i _ ↦ hdi i)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem WeakDivergenceEquation.classical_eq
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} (hH : ContDiff ℝ 1 H)
    {f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hf : Continuous f)
    (he : WeakDivergenceEquation Ω H f) :
    ∀ x ∈ Ω, -classicalDivergence H x = f x := by
  have hd := continuous_classicalDivergence hH
  have hlocal : LocallyIntegrableOn (fun x ↦ -classicalDivergence H x - f x) Ω volume :=
    (hd.neg.sub hf).locallyIntegrable.locallyIntegrableOn Ω
  have hz : ∀ᵐ x ∂volume, x ∈ Ω → -classicalDivergence H x - f x = 0 := by
    apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocal
    intro φ hφ hs hsub
    have hi : Integrable (fun x ↦ φ x * -classicalDivergence H x) :=
      (hφ.continuous.mul hd.neg).integrable_of_hasCompactSupport hs.mul_right
    have hj : Integrable (fun x ↦ φ x * f x) :=
      (hφ.continuous.mul hf).integrable_of_hasCompactSupport hs.mul_right
    have heq := classicalDivergence_weak_equation hH Ω φ hφ hs hsub
    rw [he φ hφ hs hsub] at heq
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub hi hj]
    have heq' : (∫ x, φ x * -classicalDivergence H x) = ∫ x, φ x * f x := by
      simpa only [mul_comm] using heq.symm
    exact sub_eq_zero.mpr heq'
  have hae : (fun x ↦ -classicalDivergence H x) =ᵐ[volume.restrict Ω] f := by
    change ∀ᵐ x ∂volume.restrict Ω, -classicalDivergence H x = f x
    rw [ae_restrict_iff' hΩ.measurableSet]
    filter_upwards [hz] with x hx
    exact fun hy ↦ sub_eq_zero.mp (hx hy)
  exact Measure.eqOn_open_of_ae_eq (μ := volume) hae hΩ hd.neg.continuousOn hf.continuousOn

end OAI.Analysis.PDE.Weak
end
end WrapFile1218

noncomputable section WrapFile1219
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_one_cellGradient {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (OAI.Analysis.PDE.Variational.cellGradient u) := by
  apply (contDiff_piLp 2).mpr
  intro i
  change ContDiff ℝ 1 (fun x ↦ fderiv ℝ u x (Pi.single i 1))
  exact (hu.fderiv_right (by norm_num)).clm_apply contDiff_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem classical_equation_of_H1_representative
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hA : ContDiff ℝ 1 A)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : Continuous g)
    (hfg : ∀ᵐ x ∂volume, x ∈ Ω → f x = g x)
    (he : WeakDivergenceEquation Ω (fun y ↦ A y (p.2 y)) f)
    (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ 2 u)
    (hpu : ∀ᵐ x ∂volume, x ∈ Ω → p.1 x = u x) :
    (∀ᵐ x ∂volume, x ∈ Ω → p.2 x = OAI.Analysis.PDE.Variational.cellGradient u x) ∧
      ∀ x ∈ Ω, -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient u y)) x = g x := by
  have hgrad := OAI.Analysis.PDE.Weak.H1Zero.gradient_eq_of_value_eq hΩ hp u (hu.of_le (by norm_num)) hpu
  refine ⟨hgrad, ?_⟩
  have he' : WeakDivergenceEquation Ω (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient u y)) g := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on he (subset_refl _)
    · filter_upwards [hgrad] with x hx
      intro hxs
      rw [hx hxs]
    · filter_upwards [hfg] with x hx
      exact fun hxs ↦ (hx hxs).symm
  exact he'.classical_eq hΩ (hA.clm_apply (contDiff_one_cellGradient hu)) hg

end OAI.Analysis.PDE.Weak
end
end WrapFile1219

noncomputable section WrapFile1152
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_eqOn_of_local_ae
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {u v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hu : ContinuousOn u Ω) (hv : ContinuousOn v Ω)
    (heq : ∀ᵐ x ∂volume, x ∈ Ω → u x = v x) : EqOn u v Ω := by
  have hae : u =ᵐ[volume.restrict Ω] v := by
    change ∀ᵐ x ∂volume.restrict Ω, u x = v x
    exact (ae_restrict_iff' hΩ.measurableSet).mpr heq
  exact Measure.eqOn_open_of_ae_eq (μ := volume) hae hΩ hu hv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_of_local_ae_representatives
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (_ : IsOpen Ω) {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hu : ContinuousOn u Ω) (q : ℕ)
    (hlocal : ∀ x ∈ Ω, ∃ (V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ContDiff ℝ q v ∧
        (∀ᵐ y ∂volume, y ∈ V → u y = v y)) : ContDiffOn ℝ q u Ω := by
  intro x hx
  obtain ⟨V, v, hV, hxV, hVΩ, hv, hae⟩ := hlocal x hx
  have heq := continuous_eqOn_of_local_ae hV (hu.mono hVΩ) hv.continuous.continuousOn hae
  have hevent : u =ᶠ[𝓝 x] v := Filter.eventuallyEq_of_mem (hV.mem_nhds hxV) heq
  exact (hv.contDiffAt.congr_of_eventuallyEq hevent).contDiffWithinAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothOn_of_local_finite_representatives
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hu : ContinuousOn u Ω)
    (hlocal : ∀ q : ℕ, ∀ x ∈ Ω,
      ∃ (V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
        IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ContDiff ℝ q v ∧
          (∀ᵐ y ∂volume, y ∈ V → u y = v y)) : ContDiffOn ℝ ∞ u Ω := by
  apply contDiffOn_infty.mpr
  intro q
  exact contDiffOn_of_local_ae_representatives hΩ hu q (hlocal q)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_contDiffOn_representative
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (_ : IsOpen Ω) (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (q : ℕ)
    (hlocal : ∀ x ∈ Ω, ∃ (V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ContDiff ℝ q v ∧
        (∀ᵐ y ∂volume, y ∈ V → f y = v y)) :
    ∃ u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ q u Ω ∧
      (∀ᵐ y ∂volume, y ∈ Ω → u y = f y) := by
  classical
  choose V v hV hxV hVΩ hv hfv using fun a : Ω ↦ hlocal a a.property
  have hcompat (a b : Ω) : EqOn (v a) (v b) (V a ∩ V b) := by
    apply continuous_eqOn_of_local_ae ((hV a).inter (hV b))
      (hv a).continuous.continuousOn (hv b).continuous.continuousOn
    filter_upwards [hfv a, hfv b] with y ha hb
    intro hy
    exact (ha hy.1).symm.trans (hb hy.2)
  let u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun y ↦ if h : y ∈ Ω then v ⟨y, h⟩ y else 0
  have huV (a : Ω) : EqOn u (v a) (V a) := by
    intro y hy
    have hyΩ := hVΩ a hy
    change (if h : y ∈ Ω then v ⟨y, h⟩ y else 0) = v a y
    rw [dite_eq_left hyΩ]
    exact hcompat ⟨y, hyΩ⟩ a ⟨hxV ⟨y, hyΩ⟩, hy⟩
  have hu : ContDiffOn ℝ q u Ω := by
    intro x hx
    let a : Ω := ⟨x, hx⟩
    have hevent : u =ᶠ[𝓝 x] v a :=
      Filter.eventuallyEq_of_mem ((hV a).mem_nhds (hxV a)) (huV a)
    exact ((hv a).contDiffAt.congr_of_eventuallyEq hevent).contDiffWithinAt
  have hcover : Ω ⊆ ⋃ a : Ω, V a := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  obtain ⟨t, ht, htcov⟩ := (HereditarilyLindelofSpace.isLindelof Ω).elim_countable_subcover V hV hcover
  let : Countable t := ht.to_subtype
  have ha (a : t) : ∀ᵐ y ∂volume, y ∈ V a.val → u y = f y := by
    filter_upwards [hfv a.val] with y hy
    intro hyV
    exact (huV a.val hyV).trans (hy hyV).symm
  refine ⟨u, hu, ?_⟩
  filter_upwards [ae_all_iff.mpr ha] with y hy
  intro hyΩ
  obtain ⟨a, ha⟩ := mem_iUnion.mp (htcov hyΩ)
  obtain ⟨hat, hay⟩ := mem_iUnion.mp ha
  exact hy ⟨a, hat⟩ hay

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smoothOn_representative
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hlocal : ∀ q : ℕ, ∀ x ∈ Ω,
      ∃ (V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
        IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ContDiff ℝ q v ∧
          (∀ᵐ y ∂volume, y ∈ V → f y = v y)) :
    ∃ u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ ∞ u Ω ∧
      (∀ᵐ y ∂volume, y ∈ Ω → u y = f y) := by
  obtain ⟨u, hu, hue⟩ := exists_contDiffOn_representative hΩ f 2 (hlocal 2)
  refine ⟨u, smoothOn_of_local_finite_representatives hΩ hu.continuousOn ?_, hue⟩
  intro q x hx
  obtain ⟨V, v, hV, hxV, hVΩ, hv, hfv⟩ := hlocal q x hx
  refine ⟨V, v, hV, hxV, hVΩ, hv, ?_⟩
  filter_upwards [hue, hfv] with y hy hz
  intro hyV
  exact (hy (hVΩ hyV)).trans (hz hyV)

end OAI.Analysis.PDE.Weak
end
end WrapFile1152

noncomputable section WrapFile1220
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellGradient_eventuallyEq {u v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (h : u =ᶠ[𝓝 x] v) : OAI.Analysis.PDE.Variational.cellGradient u =ᶠ[𝓝 x] OAI.Analysis.PDE.Variational.cellGradient v := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  ext i
  exact congrArg (fun L : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ ↦ L (Pi.single i 1)) hy

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem classicalDivergence_congr_of_eventuallyEq
    {H K : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (h : H =ᶠ[𝓝 x] K) : classicalDivergence H x = classicalDivergence K x := by
  apply Finset.sum_congr rfl
  intro i _
  have hi : (fun y ↦ H y i) =ᶠ[𝓝 x] fun y ↦ K y i :=
    h.mono fun y hy ↦ congrArg (fun z : OAI.Analysis.PDE.Variational.CellVectors m ↦ z i) hy
  exact congrArg (fun L : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ ↦ L (Pi.single i 1)) hi.fderiv_eq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem classical_elliptic_operator_congr
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    {u v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (h : u =ᶠ[𝓝 x] v) :
    classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient u y)) x =
      classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient v y)) x := by
  apply classicalDivergence_congr_of_eventuallyEq
  exact (cellGradient_eventuallyEq h).mono fun y hy ↦ congrArg (A y) hy

end OAI.Analysis.PDE.Weak
end
end WrapFile1220

noncomputable section WrapFile1689
open Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Variational OAI.Analysis.PDE.Weak OAI.Analysis.Calculus.Quaternion

variable {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def cellEuclideanReindex (e : Fin (m + 1) ≃ I) :
    OAI.Analysis.PDE.Variational.CellCoordinates m ≃L[ℝ] EuclideanSpace ℝ I :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).symm.trans
    (coordinateReindex e).toContinuousLinearEquiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem cellEuclideanReindex_single (e : Fin (m + 1) ≃ I) (i : Fin (m + 1)) :
    cellEuclideanReindex e (Pi.single i 1) = EuclideanSpace.single (e i) 1 := by
  change coordinateReindex e (EuclideanSpace.single i 1) = _
  exact coordinateReindex_single e i 1

omit [DecidableEq I] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem coordinateReindex_apply_image (e : Fin (m + 1) ≃ I)
    (v : OAI.Analysis.PDE.Variational.CellVectors m) (i : Fin (m + 1)) : coordinateReindex e v (e i) = v i := by
  change v (e.symm (e i)) = v i
  rw [e.symm_apply_apply]

omit [DecidableEq I] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem coordinateReindex_symm_apply_coordinate (e : Fin (m + 1) ≃ I)
    (v : EuclideanSpace ℝ I) (i : Fin (m + 1)) : coordinateReindex e.symm v i = v (e i) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellGradient_comp_reindex (e : Fin (m + 1) ≃ I)
    {u : EuclideanSpace ℝ I → ℝ} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hu : DifferentiableAt ℝ u (cellEuclideanReindex e x)) (i : Fin (m + 1)) :
    OAI.Analysis.PDE.Variational.cellGradient (u ∘ cellEuclideanReindex e) x i =
      fderiv ℝ u (cellEuclideanReindex e x) (EuclideanSpace.single (e i) 1) := by
  change fderiv ℝ (u ∘ cellEuclideanReindex e) x (Pi.single i 1) = _
  rw [fderiv_comp x hu (cellEuclideanReindex e).differentiableAt,
    (cellEuclideanReindex e).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    cellEuclideanReindex_single]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def cellMatrixCoefficient (e : Fin (m + 1) ≃ I)
    (A : EuclideanSpace ℝ I → Matrix I I ℝ) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m :=
  Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℝ)
    (fun i j ↦ A (cellEuclideanReindex e x) (e i) (e j))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellMatrixCoefficient_gradient (e : Fin (m + 1) ≃ I)
    (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    {u : EuclideanSpace ℝ I → ℝ} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hu : DifferentiableAt ℝ u (cellEuclideanReindex e x)) :
    cellMatrixCoefficient e A x (OAI.Analysis.PDE.Variational.cellGradient (u ∘ cellEuclideanReindex e) x) =
      coordinateReindex e.symm (indexedFlux A u (cellEuclideanReindex e x)) := by
  apply PiLp.ext
  intro i
  change (∑ j, A (cellEuclideanReindex e x) (e i) (e j) *
      OAI.Analysis.PDE.Variational.cellGradient (u ∘ cellEuclideanReindex e) x j) =
    ∑ j, A (cellEuclideanReindex e x) (e i) j *
      fderiv ℝ u (cellEuclideanReindex e x) (EuclideanSpace.single j 1)
  simp_rw [cellGradient_comp_reindex e hu]
  exact e.sum_comp (fun j ↦ A (cellEuclideanReindex e x) (e i) j *
    fderiv ℝ u (cellEuclideanReindex e x) (EuclideanSpace.single j 1))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem classicalDivergence_reindex (e : Fin (m + 1) ≃ I)
    {H : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hH : DifferentiableAt ℝ H (cellEuclideanReindex e x)) :
    OAI.Analysis.PDE.Weak.classicalDivergence (fun y ↦ coordinateReindex e.symm (H (cellEuclideanReindex e y))) x =
      indexedDivergence H (cellEuclideanReindex e x) := by
  have hi (i : Fin (m + 1)) :
      fderiv ℝ (fun y ↦ coordinateReindex e.symm (H (cellEuclideanReindex e y)) i)
        x (Pi.single i 1) =
      fderiv ℝ (fun y ↦ H y (e i)) (cellEuclideanReindex e x)
        (EuclideanSpace.single (e i) 1) := by
    change fderiv ℝ ((fun y ↦ H y (e i)) ∘ cellEuclideanReindex e) x (Pi.single i 1) = _
    have hh : DifferentiableAt ℝ (fun y ↦ H y (e i)) (cellEuclideanReindex e x) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (e i)).differentiableAt.comp _ hH
    rw [fderiv_comp x hh (cellEuclideanReindex e).differentiableAt,
      (cellEuclideanReindex e).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      cellEuclideanReindex_single]
  unfold OAI.Analysis.PDE.Weak.classicalDivergence indexedDivergence
  simp_rw [hi]
  exact e.sum_comp (fun i ↦ fderiv ℝ (fun y ↦ H y i) (cellEuclideanReindex e x)
    (EuclideanSpace.single i 1))

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1689

noncomputable section WrapFile1153
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational OAI.Analysis.Calculus.SmoothExtension

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def closedDirichletValue (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) :
    OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := Ω.indicator v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem closedDirichletValue_local_representatives
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {q : ℕ}
    (w v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hv : ContDiffOn ℝ q v Ω)
    (hvw : ∀ᵐx, x ∈ Ω → v x = w x)
    (hbd : ∀x ∈ closure Ω \ Ω, ∃U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen U ∧ x ∈ U ∧
      ∃g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ q g U ∧
        (∀ᵐy, y ∈ Ω ∩ U → g y = w y) ∧ (∀y ∈ (closure Ω \ Ω) ∩ U, g y = 0)) :
    ∀x ∈ closure Ω, ∃U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen U ∧ x ∈ U ∧
      ∃g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ q g U ∧
        ∀y ∈ closure Ω ∩ U, g y = closedDirichletValue Ω v y := by
  intro x hx
  by_cases hxin : x ∈ Ω
  · refine ⟨Ω,hΩ,hxin,v,hv,?_⟩
    intro y hy
    simp [closedDirichletValue,hy.2]
  · obtain ⟨U,hU,hxU,g,hg,hgw,hgz⟩ := hbd x ⟨hx,hxin⟩
    have heq : EqOn g v (Ω ∩ U) := by
      apply continuous_eqOn_of_local_ae (hΩ.inter hU)
        (hg.continuousOn.mono inter_subset_right) (hv.continuousOn.mono inter_subset_left)
      filter_upwards [hvw,hgw] with y hyv hyg
      intro hy
      exact (hyg hy).trans (hyv hy.1).symm
    refine ⟨U,hU,hxU,g,hg,?_⟩
    intro y hy
    by_cases hyin : y ∈ Ω
    · simpa [closedDirichletValue,hyin] using heq ⟨hyin,hy.2⟩
    · simp [closedDirichletValue,hyin,hgz y ⟨⟨hy.1,hyin⟩,hy.2⟩]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem add_mem_of_backward_invariant {T : Type*} [AddCommGroup T]
    (L : T →+ OAI.Analysis.PDE.Variational.CellCoordinates m) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hΩ : ∀z x, x + L z ∈ Ω → x ∈ Ω) :
    ∀z x, x ∈ Ω → x + L z ∈ Ω := by
  intro z x hx
  apply hΩ (-z) (x + L z)
  simpa only [map_neg,add_neg_cancel_right] using hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem closure_add_mem_of_invariant {T : Type*} [AddCommGroup T]
    (L : T →+ OAI.Analysis.PDE.Variational.CellCoordinates m) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hΩ : ∀z x, x ∈ Ω → x + L z ∈ Ω) :
    ∀x ∈ closure Ω, ∀z, x + L z ∈ closure Ω := by
  intro x hx z
  have hs : Ω ⊆ (fun y ↦ y + L z) ⁻¹' closure Ω :=
    fun y hy ↦ subset_closure (hΩ z y hy)
  exact closure_minimal hs (isClosed_closure.preimage (continuous_id.add_const _)) hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem closedDirichletValue_periodic {T : Type*} [AddCommGroup T]
    (L : T →+ OAI.Analysis.PDE.Variational.CellCoordinates m) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hΩ : ∀z x, x + L z ∈ Ω → x ∈ Ω)
    {v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hv : ∀z x, x ∈ Ω → v (x + L z) = v x) :
    ∀x z, closedDirichletValue Ω v (x + L z) = closedDirichletValue Ω v x := by
  intro x z
  by_cases hx : x ∈ Ω
  · simp [closedDirichletValue,hx,add_mem_of_backward_invariant L hΩ z x hx,hv z x hx]
  · have hz : x + L z ∉ Ω := fun h ↦ hx (hΩ z x h)
    simp [closedDirichletValue,hx,hz]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem global_periodic_dirichlet_representative
    {T : Type*} [AddCommGroup T] (L : T →+ OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {Ω C : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) (hC : IsCompact C)
    (hΩper : ∀z x, x + L z ∈ Ω → x ∈ Ω)
    (hcover : ∀x ∈ closure Ω, ∃z, x + L z ∈ C)
    (q : ℕ) (w v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hv : ContDiffOn ℝ q v Ω)
    (hvw : ∀ᵐx, x ∈ Ω → v x = w x)
    (hvper : ∀z x, x ∈ Ω → v (x + L z) = v x)
    (hbd : ∀x ∈ closure Ω \ Ω, ∃U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen U ∧ x ∈ U ∧
      ∃g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ q g U ∧
        (∀ᵐy, y ∈ Ω ∩ U → g y = w y) ∧ (∀y ∈ (closure Ω \ Ω) ∩ U, g y = 0)) :
    ∃f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiff ℝ q f ∧ (∀x z, f (x + L z) = f x) ∧
      EqOn f v Ω ∧ (∀x ∈ closure Ω \ Ω, f x = 0) ∧
      (∀ᵐx, x ∈ Ω → f x = w x) := by
  obtain ⟨f,hf,hfp,hfe⟩ := OAI.Analysis.Calculus.SmoothExtension.exists_periodic_contDiff_extension_of_local_on L hL
    isClosed_closure hC (closure_add_mem_of_invariant L (add_mem_of_backward_invariant L hΩper))
    hcover q (closedDirichletValue Ω v)
    (fun x _ z ↦ closedDirichletValue_periodic L hΩper hvper x z)
    (closedDirichletValue_local_representatives hΩ w v hv hvw hbd)
  have he : EqOn f v Ω := fun x hx ↦ by
    simpa [closedDirichletValue,hx] using hfe x (subset_closure hx)
  refine ⟨f,hf,hfp,he,?_,?_⟩
  · intro x hx
    simpa [closedDirichletValue,hx.2] using hfe x hx.1
  · filter_upwards [hvw] with x hx
    intro hxin
    exact (he hxin).trans (hx hxin)

end OAI.Analysis.PDE.Weak
end
end WrapFile1153

noncomputable section WrapFile1690
open Set Filter InnerProductSpace
open scoped ContDiff Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexedDivergence_eq_trace
    {H : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {x : EuclideanSpace ℝ I}
    (hH : DifferentiableAt ℝ H x) :
    indexedDivergence H x =
      LinearMap.trace ℝ (EuclideanSpace ℝ I) (fderiv ℝ H x).toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun I ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  have hd : fderiv ℝ (fun y ↦ H y i) x =
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ H x) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hH.hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ H y i) x (EuclideanSpace.single i 1) = _
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexedDivergence_linear_pullback
    (L : EuclideanSpace ℝ I ≃L[ℝ] EuclideanSpace ℝ J)
    {H : EuclideanSpace ℝ J → EuclideanSpace ℝ J} {x : EuclideanSpace ℝ I}
    (hH : DifferentiableAt ℝ H (L x)) :
    indexedDivergence (fun y ↦ L.symm (H (L y))) x = indexedDivergence H (L x) := by
  have hd : HasFDerivAt (fun y ↦ L.symm (H (L y)))
      (L.symm.toContinuousLinearMap.comp ((fderiv ℝ H (L x)).comp L.toContinuousLinearMap)) x :=
    L.symm.hasFDerivAt.comp x (hH.hasFDerivAt.comp x L.hasFDerivAt)
  rw [indexedDivergence_eq_trace hd.differentiableAt,
    indexedDivergence_eq_trace hH, hd.fderiv]
  change LinearMap.trace ℝ (EuclideanSpace ℝ I)
    (L.symm.toLinearEquiv.conj (fderiv ℝ H (L x)).toLinearMap) = _
  exact LinearMap.trace_conj' _ _

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1690

noncomputable section WrapFile1165
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem closure_transverse_bounds
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (htrans : Ω ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ closure Ω) :
    ∀ i, i ∉ J → a i ≤ x i ∧ x i ≤ b i := by
  intro i hi
  have h1 : IsClosed {y : OAI.Analysis.PDE.Variational.CellCoordinates m | a i ≤ y i} :=
    isClosed_le (continuous_const : Continuous fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m => a i) (continuous_apply i)
  have h2 : IsClosed {y : OAI.Analysis.PDE.Variational.CellCoordinates m | y i ≤ b i} :=
    isClosed_le (continuous_apply i) (continuous_const : Continuous fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m => b i)
  constructor
  · exact closure_minimal (fun y hy ↦ show y ∈ {y : OAI.Analysis.PDE.Variational.CellCoordinates m | a i ≤ y i} from (htrans hy i hi).1.le) h1 hx
  · exact closure_minimal (fun y hy ↦ show y ∈ {y : OAI.Analysis.PDE.Variational.CellCoordinates m | y i ≤ b i} from (htrans hy i hi).2.le) h2 hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coordinateWrap_mem_closed_cell
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hL : ∀ i ∈ J, a i < b i) {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hx : ∀ i, i ∉ J → a i ≤ x i ∧ x i ≤ b i) :
    OAI.Analysis.PDE.Variational.coordinateWrap J a (b-a) x ∈ Icc a b := by
  have hbnd (i : Fin (m+1)) :
      a i ≤ OAI.Analysis.PDE.Variational.coordinateWrap J a (b-a) x i ∧ OAI.Analysis.PDE.Variational.coordinateWrap J a (b-a) x i ≤ b i := by
    by_cases hi : i ∈ J
    · have hpos : 0 < b i-a i := sub_pos.mpr (hL i hi)
      have hlo := (le_div_iff₀ hpos).mp (Int.floor_le ((x i-a i)/(b i-a i)))
      have hhi := (div_lt_iff₀ hpos).mp (Int.lt_floor_add_one ((x i-a i)/(b i-a i)))
      simp only [OAI.Analysis.PDE.Variational.coordinateWrap,ite_eq_left hi,Pi.sub_apply]
      constructor <;> nlinarith
    · simpa only [OAI.Analysis.PDE.Variational.coordinateWrap,ite_eq_right hi] using hx i hi
  exact ⟨fun i ↦ (hbnd i).1, fun i ↦ (hbnd i).2⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem closed_domain_has_cell_representatives
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hL : ∀ i ∈ J, a i < b i) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (htrans : Ω ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b) :
    ∀ x ∈ closure Ω, ∃ z : J → ℤ, x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z ∈ Icc a b := by
  intro x hx
  refine ⟨fun i ↦ -⌊(x i-a i)/(b i-a i)⌋,?_⟩
  have hw := coordinateWrap_mem_closed_cell J a b hL (closure_transverse_bounds J a b htrans hx)
  rw [OAI.Analysis.PDE.Variational.coordinateWrap_eq_add_shift] at hw
  simpa only [Pi.sub_apply] using hw

end OAI.Analysis.PDE.Weak
end
end WrapFile1165

noncomputable section WrapFile1691
open Set Filter InnerProductSpace
open scoped ContDiff Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

section LinearCoordinates
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gradient_comp_linearEquiv (L : E ≃L[ℝ] F) {u : F → ℝ} {x : E}
    (hu : DifferentiableAt ℝ u (L x)) :
    gradient (u ∘ L) x = L.toContinuousLinearMap.adjoint (gradient u (L x)) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, ContinuousLinearMap.adjoint_inner_left, inner_gradient_left]
  rw [fderiv_comp x hu L.differentiableAt, L.fderiv]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverse_adjoint_cancel (L : E ≃L[ℝ] F) (v : F) :
    L.symm.toContinuousLinearMap.adjoint (L.toContinuousLinearMap.adjoint v) = v := by
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def linearPullbackCoefficient (L : E ≃L[ℝ] F) (A : F → F →L[ℝ] F) (x : E) : E →L[ℝ] E :=
  L.symm.toContinuousLinearMap.comp
    ((A (L x)).comp L.symm.toContinuousLinearMap.adjoint)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem linearPullbackCoefficient_flux (L : E ≃L[ℝ] F)
    (A : F → F →L[ℝ] F) {u : F → ℝ} {x : E}
    (hu : DifferentiableAt ℝ u (L x)) :
    linearPullbackCoefficient L A x (gradient (u ∘ L) x) = L.symm (A (L x) (gradient u (L x))) := by
  simp only [linearPullbackCoefficient, ContinuousLinearMap.comp_apply,
    gradient_comp_linearEquiv L hu, inverse_adjoint_cancel, ContinuousLinearEquiv.coe_coe]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem linearPullbackCoefficient_quadratic (L : E ≃L[ℝ] F)
    (A : F → F →L[ℝ] F) (x v : E) :
    inner ℝ (linearPullbackCoefficient L A x v) v =
      inner ℝ (A (L x) (L.symm.toContinuousLinearMap.adjoint v))
        (L.symm.toContinuousLinearMap.adjoint v) := by
  change inner ℝ (L.symm.toContinuousLinearMap
    (A (L x) (L.symm.toContinuousLinearMap.adjoint v))) v = _
  exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

end LinearCoordinates

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem divergence_linearPullbackCoefficient
    (L : EuclideanSpace ℝ I ≃L[ℝ] EuclideanSpace ℝ J)
    {A : EuclideanSpace ℝ J → EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ J}
    {u : EuclideanSpace ℝ J → ℝ} (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ I) :
    indexedDivergence (fun y ↦ linearPullbackCoefficient L A y (gradient (u ∘ L) y)) x =
      indexedDivergence (fun y ↦ A y (gradient u y)) (L x) := by
  have hg : ContDiff ℝ 1 (gradient u) :=
    (toDual ℝ (EuclideanSpace ℝ J)).symm.contDiff.comp (hu.fderiv_right (by norm_num))
  have he : (fun y ↦ linearPullbackCoefficient L A y (gradient (u ∘ L) y)) =
      (fun y ↦ L.symm (A (L y) (gradient u (L y)))) := by
    funext y
    exact linearPullbackCoefficient_flux L A (hu.differentiable (by norm_num) _)
  rw [he]
  exact indexedDivergence_linear_pullback L ((hA.clm_apply hg).differentiable one_ne_zero _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexedFlux_eq_matrix_gradient (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (x : EuclideanSpace ℝ I) :
    indexedFlux A u x = Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (A x) (gradient u x) := by
  apply PiLp.ext
  intro i
  change (∑ j, A x i j * fderiv ℝ u x (EuclideanSpace.single j 1)) =
    ∑ j, A x i j * (gradient u x) j
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  simpa only [EuclideanSpace.inner_single_right, mul_one, one_mul,
    starRingEnd_apply, star_trivial] using
    (inner_gradient_left (f := u) (x := x) (y := EuclideanSpace.single j 1)).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_flux_divergence_linear_pullback {n : ℕ}
    (L : EuclideanSpace ℝ I ≃L[ℝ] CoordinateSpace n 4)
    {ψ u : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 3 ψ) (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ I) :
    indexedDivergence (fun y ↦ linearPullbackCoefficient L
      (fun z ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)
        (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ z))) y
      (gradient (u ∘ L) y)) x =
        mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u (L x) := by
  let A := fun z ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ z)
  have hA : ContDiff ℝ 1 A :=
    (contDiff_mooreRealMatrix n 1).comp
      (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots hψ)
  have he : (fun y ↦ linearPullbackCoefficient L
      (fun z ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ) (A z)) y
        (gradient (u ∘ L) y)) = (fun y ↦ L.symm (indexedFlux A u (L y))) := by
    funext y
    rw [linearPullbackCoefficient_flux L _ (hu.differentiable (by norm_num) _),
      ← indexedFlux_eq_matrix_gradient A u]
  change indexedDivergence (fun y ↦ linearPullbackCoefficient L
      (fun z ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ) (A z)) y
        (gradient (u ∘ L) y)) x = _
  rw [he, indexedDivergence_linear_pullback L
    ((contDiff_indexedFlux hA hu).differentiable one_ne_zero _)]
  exact moore_flux_divergence hψ hu _

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1691

noncomputable section WrapFile1234
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational OAI.Analysis.PDE.Dirichlet

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_coefficient_bounded_on_domain
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hL : ∀ i ∈ J, a i < b i) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (htrans : Ω ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : Continuous A)
    (hAp : ∀ z x, A (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = A x) :
    ∃ M : ℝ, ∀ x ∈ Ω, ‖A x‖ ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn hA.continuousOn
  refine ⟨M,?_⟩
  intro x hx
  obtain ⟨z,hz⟩ := closed_domain_has_cell_representatives J a b hL htrans x (subset_closure hx)
  simpa only [hAp] using hM (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) hz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem identityExtendCoefficient_periodic
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hΩ : ∀ z x, x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hAp : ∀ z x, A (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = A x) :
    ∀ z x, OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient Ω A (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) =
      OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient Ω A x := by
  intro z x
  by_cases hx : x ∈ Ω
  · have hz := add_mem_of_backward_invariant (OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a)) hΩ z x hx
    simp only [OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient_of_mem Ω A hx,OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient_of_mem Ω A hz,hAp]
  · have hz : x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z ∉ Ω := fun h ↦ hx (hΩ z x h)
    simp only [OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient_of_not_mem Ω A hx,OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient_of_not_mem Ω A hz]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_weak_solution_of_domain_ellipticity
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b)
    (hL : ∀ i ∈ J, a i < b i) (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hopen : IsOpen Ω)
    (htrans : Ω ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    (hΩ : ∀ z x, x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (k : Fin (m+1))
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hA : Continuous A)
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ z, lam*‖z‖^2 ≤ inner ℝ (A x z) z)
    (hAp : ∀ z x, A (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = A x)
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) :
    ∃ u : OAI.Analysis.PDE.Variational.PeriodicH10 a b Ω (OAI.Analysis.PDE.Variational.coordinatePeriodSet J (b-a)),
      WeakDivergenceEquation Ω
        (fun x ↦ A x (OAI.Analysis.PDE.Variational.periodicRepresentative J a b u.val x)) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b f) ∧
      min lam 1*‖u‖ ≤ (2*(b k-a k))*‖f‖ := by
  obtain ⟨M,hM⟩ := periodic_coefficient_bounded_on_domain J a b hL htrans A hA hAp
  have hmeas : AEStronglyMeasurable (OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient Ω A) volume :=
    OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient_measurable Ω hopen.measurableSet A hA.aestronglyMeasurable.restrict
  have hbound : ∀ᵐ x ∂volume, ‖OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient Ω A x‖ ≤ max M 1 :=
    OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient_bound Ω A (Eventually.of_forall hM)
  have hell' : ∀ᵐ x ∂volume, x ∈ Ω → ∀ z : OAI.Analysis.PDE.Variational.CellVectors m,
      lam*‖z‖^2 ≤ inner ℝ z (A x z) := by
    exact Eventually.of_forall fun x hx z ↦ by simpa only [real_inner_comm] using hell x hx z
  obtain ⟨u,hu,hue⟩ := OAI.Analysis.PDE.Variational.exists_global_periodic_weak_solution J a b hab hL Ω hopen htrans hΩ
    k hface (OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient Ω A) hmeas
    (show 0 ≤ max M 1 from le_trans zero_le_one (le_max_right _ _)) hbound
    (lt_min hlam zero_lt_one) (OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient_elliptic Ω A hell')
    (identityExtendCoefficient_periodic J a b hΩ A hAp) f
  refine ⟨u,?_,hue⟩
  apply OAI.Analysis.PDE.Variational.weakEquation_congr_on hu Subset.rfl
  · exact Eventually.of_forall fun x hx ↦ by rw [OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient_of_mem Ω A hx]
  · exact Eventually.of_forall fun _ _ ↦ rfl

end OAI.Analysis.PDE.Weak
end
end WrapFile1234

noncomputable section WrapFile1692
open Set Filter InnerProductSpace
open scoped ContDiff Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_linearPullbackCoefficient (L : E ≃L[ℝ] F)
    {A : F → F →L[ℝ] F} {k : ℕ∞ω} (hA : ContDiff ℝ k A) :
    ContDiff ℝ k (linearPullbackCoefficient L A) := by
  unfold linearPullbackCoefficient
  exact contDiff_const.clm_comp ((hA.comp L.contDiff).clm_comp contDiff_const)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_linearPullbackCoefficient_le (L : E ≃L[ℝ] F)
    (A : F → F →L[ℝ] F) (x : E) :
    ‖linearPullbackCoefficient L A x‖ ≤
      ‖L.symm.toContinuousLinearMap‖ ^ 2 * ‖A (L x)‖ := by
  let T := L.symm.toContinuousLinearMap
  change ‖T.comp ((A (L x)).comp T.adjoint)‖ ≤ ‖T‖ ^ 2 * ‖A (L x)‖
  calc
    _ ≤ ‖T‖ * ‖(A (L x)).comp T.adjoint‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖T‖ * (‖A (L x)‖ * ‖T.adjoint‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = _ := by rw [LinearIsometryEquiv.norm_map]; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_sub_linearPullbackCoefficient_le (L : E ≃L[ℝ] F)
    (A : F → F →L[ℝ] F) (x y : E) :
    ‖linearPullbackCoefficient L A x - linearPullbackCoefficient L A y‖ ≤
      ‖L.symm.toContinuousLinearMap‖ ^ 2 * ‖A (L x) - A (L y)‖ := by
  have he : linearPullbackCoefficient L A x - linearPullbackCoefficient L A y =
      linearPullbackCoefficient L (fun z ↦ A z - A (L y)) x := by
    simp only [linearPullbackCoefficient, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_sub]
  rw [he]
  exact norm_linearPullbackCoefficient_le L _ x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem linearPullbackCoefficient_elliptic (L : E ≃L[ℝ] F)
    (A : F → F →L[ℝ] F) {x : E} {lam : ℝ} (hlam : 0 ≤ lam)
    (hell : ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A (L x) z) z) (v : E) :
    (lam / (‖L.toContinuousLinearMap‖ + 1) ^ 2) * ‖v‖ ^ 2 ≤
      inner ℝ (linearPullbackCoefficient L A x v) v := by
  let w := L.symm.toContinuousLinearMap.adjoint v
  let B := ‖L.toContinuousLinearMap‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hrec : L.toContinuousLinearMap.adjoint w = v := by
    simpa only [w, ContinuousLinearEquiv.symm_symm] using inverse_adjoint_cancel L.symm v
  have hv : ‖v‖ ≤ ‖L.toContinuousLinearMap‖ * ‖w‖ := by
    calc
      ‖v‖ = ‖L.toContinuousLinearMap.adjoint w‖ := congrArg norm hrec.symm
      _ ≤ ‖L.toContinuousLinearMap.adjoint‖ * ‖w‖ :=
        L.toContinuousLinearMap.adjoint.le_opNorm w
      _ = _ := by rw [LinearIsometryEquiv.norm_map]
  have hvB : ‖v‖ ≤ B * ‖w‖ := hv.trans
    (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (norm_nonneg w))
  have hsq : ‖v‖ ^ 2 ≤ B ^ 2 * ‖w‖ ^ 2 := by
    calc
      ‖v‖ ^ 2 ≤ (B * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvB 2
      _ = _ := mul_pow B ‖w‖ 2
  rw [linearPullbackCoefficient_quadratic]
  change (lam / B ^ 2) * ‖v‖ ^ 2 ≤ inner ℝ (A (L x) w) w
  calc
    _ ≤ (lam / B ^ 2) * (B ^ 2 * ‖w‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (div_nonneg hlam (sq_nonneg _))
    _ = lam * ‖w‖ ^ 2 := by field_simp
    _ ≤ _ := hell w

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1692

noncomputable section WrapFile1693
open Set Filter InnerProductSpace
open scoped ContDiff Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Variational OAI.Analysis.PDE.Weak OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def rawCellEuclidean (m : ℕ) : OAI.Analysis.PDE.Variational.CellCoordinates m ≃L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m :=
  cellEuclideanReindex (Equiv.refl (Fin (m + 1)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem rawCellEuclidean_apply {m : ℕ} (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    rawCellEuclidean m x = WithLp.toLp 2 x := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellGradient_comp_raw {m : ℕ} {u : OAI.Analysis.PDE.Variational.CellVectors m → ℝ} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hu : DifferentiableAt ℝ u (rawCellEuclidean m x)) :
    OAI.Analysis.PDE.Variational.cellGradient (u ∘ rawCellEuclidean m) x = gradient u (rawCellEuclidean m x) := by
  apply PiLp.ext
  intro i
  have hi : OAI.Analysis.PDE.Variational.cellGradient (u ∘ rawCellEuclidean m) x i =
      fderiv ℝ u (rawCellEuclidean m x) (EuclideanSpace.single i 1) :=
    cellGradient_comp_reindex (Equiv.refl (Fin (m + 1))) hu i
  rw [hi]
  change fderiv ℝ u (rawCellEuclidean m x) (EuclideanSpace.single i 1) = _
  simpa only [EuclideanSpace.inner_single_right, mul_one, one_mul,
    starRingEnd_apply, star_trivial] using
    (inner_gradient_left (f := u) (x := rawCellEuclidean m x)
      (y := EuclideanSpace.single i 1)).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem classicalDivergence_comp_raw {m : ℕ}
    {H : OAI.Analysis.PDE.Variational.CellVectors m → OAI.Analysis.PDE.Variational.CellVectors m} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hH : DifferentiableAt ℝ H (rawCellEuclidean m x)) :
    OAI.Analysis.PDE.Weak.classicalDivergence (H ∘ rawCellEuclidean m) x = indexedDivergence H (rawCellEuclidean m x) := by
  have hh := classicalDivergence_reindex (Equiv.refl (Fin (m + 1))) hH
  have he : (fun y ↦ coordinateReindex (Equiv.refl (Fin (m + 1))).symm
      (H (cellEuclideanReindex (Equiv.refl (Fin (m + 1))) y))) = H ∘ rawCellEuclidean m := rfl
  rw [he] at hh
  exact hh

section Coefficients
variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def cellPhysicalEquiv (L : OAI.Analysis.PDE.Variational.CellVectors m ≃L[ℝ] F) : OAI.Analysis.PDE.Variational.CellCoordinates m ≃L[ℝ] F :=
  (rawCellEuclidean m).trans L

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def rawCellCoefficient (L : OAI.Analysis.PDE.Variational.CellVectors m ≃L[ℝ] F) (A : F → F →L[ℝ] F)
    (x : OAI.Analysis.PDE.Variational.CellCoordinates m) : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m :=
  linearPullbackCoefficient L A (rawCellEuclidean m x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_rawCellCoefficient (L : OAI.Analysis.PDE.Variational.CellVectors m ≃L[ℝ] F)
    {A : F → F →L[ℝ] F} {k : ℕ∞ω} (hA : ContDiff ℝ k A) :
    ContDiff ℝ k (rawCellCoefficient L A) :=
  (contDiff_linearPullbackCoefficient L hA).comp (rawCellEuclidean m).contDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem rawCellCoefficient_flux (L : OAI.Analysis.PDE.Variational.CellVectors m ≃L[ℝ] F)
    (A : F → F →L[ℝ] F) {u : F → ℝ} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hu : DifferentiableAt ℝ u (cellPhysicalEquiv L x)) :
    rawCellCoefficient L A x (OAI.Analysis.PDE.Variational.cellGradient (u ∘ cellPhysicalEquiv L) x) =
      L.symm (A (cellPhysicalEquiv L x) (gradient u (cellPhysicalEquiv L x))) := by
  have hcomp : u ∘ cellPhysicalEquiv L = (u ∘ L) ∘ rawCellEuclidean m := rfl
  have hu' : DifferentiableAt ℝ u (L (rawCellEuclidean m x)) := hu
  have huL : DifferentiableAt ℝ (u ∘ L) (rawCellEuclidean m x) :=
    hu'.comp _ L.differentiableAt
  rw [hcomp, cellGradient_comp_raw huL]
  exact linearPullbackCoefficient_flux L A hu

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem rawCellCoefficient_elliptic (L : OAI.Analysis.PDE.Variational.CellVectors m ≃L[ℝ] F)
    (A : F → F →L[ℝ] F) {x : OAI.Analysis.PDE.Variational.CellCoordinates m} {lam : ℝ} (hlam : 0 ≤ lam)
    (hell : ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A (cellPhysicalEquiv L x) z) z)
    (v : OAI.Analysis.PDE.Variational.CellVectors m) :
    (lam / (‖L.toContinuousLinearMap‖ + 1) ^ 2) * ‖v‖ ^ 2 ≤
      inner ℝ (rawCellCoefficient L A x v) v :=
  linearPullbackCoefficient_elliptic L A hlam hell v

end Coefficients

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem rawCell_moore_flux_divergence {m n : ℕ}
    (L : OAI.Analysis.PDE.Variational.CellVectors m ≃L[ℝ] CoordinateSpace n 4)
    {ψ u : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 3 ψ) (hu : ContDiff ℝ 2 u)
    (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    OAI.Analysis.PDE.Weak.classicalDivergence (fun y ↦ rawCellCoefficient L
      (fun z ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)
        (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ z))) y
      (OAI.Analysis.PDE.Variational.cellGradient (u ∘ cellPhysicalEquiv L) y)) x =
        mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u (cellPhysicalEquiv L x) := by
  let A := fun z ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ z)
  let H := fun y : OAI.Analysis.PDE.Variational.CellVectors m ↦ L.symm (indexedFlux A u (L y))
  have hA : ContDiff ℝ 1 A :=
    (contDiff_mooreRealMatrix n 1).comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots hψ)
  have hH : ContDiff ℝ 1 H :=
    L.symm.contDiff.comp ((contDiff_indexedFlux hA hu).comp L.contDiff)
  have he : (fun y ↦ rawCellCoefficient L
      (fun z ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ) (A z)) y
        (OAI.Analysis.PDE.Variational.cellGradient (u ∘ cellPhysicalEquiv L) y)) = H ∘ rawCellEuclidean m := by
    funext y
    rw [rawCellCoefficient_flux L _ (hu.differentiable (by norm_num) _),
      ← indexedFlux_eq_matrix_gradient A u]
    rfl
  change OAI.Analysis.PDE.Weak.classicalDivergence (fun y ↦ rawCellCoefficient L
      (fun z ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ) (A z)) y
        (OAI.Analysis.PDE.Variational.cellGradient (u ∘ cellPhysicalEquiv L) y)) x = _
  rw [he, classicalDivergence_comp_raw (hH.differentiable one_ne_zero _)]
  change indexedDivergence (fun y ↦ L.symm (indexedFlux A u (L y))) _ = _
  rw [indexedDivergence_linear_pullback L
    ((contDiff_indexedFlux hA hu).differentiable one_ne_zero _)]
  exact moore_flux_divergence hψ hu _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_linearization_of_rawCell_equation {m n : ℕ}
    (L : OAI.Analysis.PDE.Variational.CellVectors m ≃L[ℝ] CoordinateSpace n 4)
    {ψ : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 3 ψ)
    {v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hv : ContDiff ℝ 2 v) {x : OAI.Analysis.PDE.Variational.CellCoordinates m} {g : ℝ}
    (heq : -OAI.Analysis.PDE.Weak.classicalDivergence (fun y ↦ rawCellCoefficient L
      (fun z ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)
        (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ z))) y (OAI.Analysis.PDE.Variational.cellGradient v y)) x = -g) :
    mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ)
      (v ∘ (cellPhysicalEquiv L).symm) (cellPhysicalEquiv L x) = g := by
  have hu := hv.comp (cellPhysicalEquiv L).symm.contDiff
  have hc : (v ∘ (cellPhysicalEquiv L).symm) ∘ cellPhysicalEquiv L = v := by
    funext y
    simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  have h := rawCell_moore_flux_divergence L hψ hu x
  rw [hc] at h
  exact h.symm.trans (neg_injective heq)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1693

noncomputable section WrapFile1694
open Set Module
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Variational

variable {m : ℕ} {E P V ι κ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype ι] [Fintype κ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def latticeCellEquiv (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (c : Basis κ ℝ V) (d : Fin (m + 1) ≃ ι ⊕ κ) : OAI.Analysis.PDE.Variational.CellCoordinates m ≃L[ℝ] E :=
  (((b.prod c).reindex d.symm).equivFun.symm.toContinuousLinearEquiv).trans e.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def latticeCellIndices (d : Fin (m + 1) ≃ ι ⊕ κ) : Finset (Fin (m + 1)) :=
  Finset.univ.filter (fun i ↦ (d i).isLeft)

omit [Fintype ι] [Fintype κ] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem inl_mem_latticeCellIndices (d : Fin (m + 1) ≃ ι ⊕ κ) (i : ι) :
    d.symm (Sum.inl i) ∈ latticeCellIndices d := by
  simp [latticeCellIndices]

omit [Fintype ι] [Fintype κ] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem inr_not_mem_latticeCellIndices (d : Fin (m + 1) ≃ ι ⊕ κ) (i : κ) :
    d.symm (Sum.inr i) ∉ latticeCellIndices d := by
  simp [latticeCellIndices]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Fintype ι] [Fintype κ] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeCellEquiv_symm_apply (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (c : Basis κ ℝ V) (d : Fin (m + 1) ≃ ι ⊕ κ) (x : E) (i : Fin (m + 1)) :
    (latticeCellEquiv e b c d).symm x i = (b.prod c).repr (e x) (d i) := by
  change ((b.prod c).reindex d.symm).equivFun (e x) i = _
  simp only [Basis.equivFun_apply, Basis.repr_reindex_apply, Equiv.symm_symm]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Fintype ι] [Fintype κ] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeCellEquiv_inl_repr (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (c : Basis κ ℝ V) (d : Fin (m + 1) ≃ ι ⊕ κ) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (i : ι) :
    b.repr (e (latticeCellEquiv e b c d x)).1 i = x (d.symm (Sum.inl i)) := by
  have h := latticeCellEquiv_symm_apply e b c d (latticeCellEquiv e b c d x)
    (d.symm (Sum.inl i))
  simpa only [ContinuousLinearEquiv.symm_apply_apply, Equiv.apply_symm_apply,
    Basis.prod_repr_inl] using h.symm

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Fintype ι] [Fintype κ] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeCellEquiv_inr_repr (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (c : Basis κ ℝ V) (d : Fin (m + 1) ≃ ι ⊕ κ) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (i : κ) :
    c.repr (e (latticeCellEquiv e b c d x)).2 i = x (d.symm (Sum.inr i)) := by
  have h := latticeCellEquiv_symm_apply e b c d (latticeCellEquiv e b c d x)
    (d.symm (Sum.inr i))
  simpa only [ContinuousLinearEquiv.symm_apply_apply, Equiv.apply_symm_apply,
    Basis.prod_repr_inr] using h.symm

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeCellEquiv_period (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (c : Basis κ ℝ V) (d : Fin (m + 1) ≃ ι ⊕ κ)
    (L : OAI.Analysis.PDE.Variational.CellCoordinates m) (hL : ∀ i ∈ latticeCellIndices d, L i = 1)
    (z : latticeCellIndices d → ℤ) :
    ∃ l : Submodule.span ℤ (Set.range b),
      e (latticeCellEquiv e b c d (OAI.Analysis.PDE.Variational.coordinatePeriodShift (latticeCellIndices d) L z)) =
        ((l : P), 0) := by
  classical
  let w : ι → ℤ := fun i ↦ z ⟨d.symm (Sum.inl i), inl_mem_latticeCellIndices d i⟩
  let l : P := ∑ i, w i • b i
  have hl : l ∈ Submodule.span ℤ (Set.range b) := by
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨⟨l, hl⟩, Prod.ext ?_ ?_⟩
  · apply b.equivFun.injective
    funext i
    change b.repr _ i = b.repr l i
    rw [latticeCellEquiv_inl_repr]
    have he : l = b.equivFun.symm (fun i ↦ (w i : ℝ)) := by
      simp only [l, Basis.equivFun_symm_apply, Int.cast_smul_eq_zsmul]
    rw [he]
    change OAI.Analysis.PDE.Variational.coordinatePeriodShift (latticeCellIndices d) L z (d.symm (Sum.inl i)) =
      b.equivFun (b.equivFun.symm (fun i ↦ (w i : ℝ))) i
    rw [LinearEquiv.apply_symm_apply]
    simp [OAI.Analysis.PDE.Variational.coordinatePeriodShift, hL _ (inl_mem_latticeCellIndices d i), w]
  · apply c.equivFun.injective
    funext i
    change c.repr _ i = c.repr 0 i
    rw [latticeCellEquiv_inr_repr]
    simp [OAI.Analysis.PDE.Variational.coordinatePeriodShift, inr_not_mem_latticeCellIndices]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem LatticePeriodic.comp_latticeCellEquiv {W : Type*}
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {f : E → W}
    (hf : LatticePeriodic e b f) (c : Basis κ ℝ V)
    (d : Fin (m + 1) ≃ ι ⊕ κ) (L : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hL : ∀ i ∈ latticeCellIndices d, L i = 1)
    (z : latticeCellIndices d → ℤ) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    f (latticeCellEquiv e b c d (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift (latticeCellIndices d) L z)) =
      f (latticeCellEquiv e b c d x) := by
  obtain ⟨l, hl⟩ := latticeCellEquiv_period e b c d L hL z
  have he : latticeCellEquiv e b c d
      (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift (latticeCellIndices d) L z) =
      e.symm ((e (latticeCellEquiv e b c d x)).1 + (l : P),
        (e (latticeCellEquiv e b c d x)).2) := by
    apply e.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, map_add, map_add, hl]
    apply Prod.ext <;> simp
  rw [he]
  exact hf _ l

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeCellEquiv_period_surjective (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (c : Basis κ ℝ V) (d : Fin (m + 1) ≃ ι ⊕ κ)
    (L : OAI.Analysis.PDE.Variational.CellCoordinates m) (hL : ∀ i ∈ latticeCellIndices d, L i = 1)
    (l : Submodule.span ℤ (Set.range b)) :
    ∃ z : latticeCellIndices d → ℤ,
      e (latticeCellEquiv e b c d (OAI.Analysis.PDE.Variational.coordinatePeriodShift (latticeCellIndices d) L z)) =
        ((l : P), 0) := by
  classical
  have hw : ∀ i, ∃ z : ℤ, (z : ℝ) = b.repr (l : P) i := by
    intro i
    obtain ⟨z, hz⟩ := (b.mem_span_iff_repr_mem ℤ (l : P)).mp l.property i
    exact ⟨z, hz⟩
  choose w hw using hw
  let z : latticeCellIndices d → ℤ := fun i ↦ Sum.elim w (fun _ ↦ 0) (d i)
  refine ⟨z, Prod.ext ?_ ?_⟩
  · apply b.equivFun.injective
    funext i
    change b.repr _ i = b.repr (l : P) i
    rw [latticeCellEquiv_inl_repr, ← hw i]
    simp [OAI.Analysis.PDE.Variational.coordinatePeriodShift, hL _ (inl_mem_latticeCellIndices d i), z]
  · apply c.equivFun.injective
    funext i
    change c.repr _ i = c.repr 0 i
    rw [latticeCellEquiv_inr_repr]
    simp [OAI.Analysis.PDE.Variational.coordinatePeriodShift, inr_not_mem_latticeCellIndices]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticePeriodic_of_coordinate_periodic {W : Type*}
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (c : Basis κ ℝ V)
    (d : Fin (m + 1) ≃ ι ⊕ κ) (L : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hL : ∀ i ∈ latticeCellIndices d, L i = 1) {v : OAI.Analysis.PDE.Variational.CellCoordinates m → W}
    (hv : ∀ z x, v (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift (latticeCellIndices d) L z) = v x) :
    LatticePeriodic e b (v ∘ (latticeCellEquiv e b c d).symm) := by
  intro x l
  obtain ⟨z, hz⟩ := latticeCellEquiv_period_surjective e b c d L hL l
  have he : latticeCellEquiv e b c d
      ((latticeCellEquiv e b c d).symm x + OAI.Analysis.PDE.Variational.coordinatePeriodShift (latticeCellIndices d) L z) =
      e.symm ((e x).1 + (l : P), (e x).2) := by
    apply e.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, map_add,
      ContinuousLinearEquiv.apply_symm_apply, map_add, hz]
    apply Prod.ext <;> simp
  change v ((latticeCellEquiv e b c d).symm _) = v ((latticeCellEquiv e b c d).symm x)
  rw [← he, ContinuousLinearEquiv.symm_apply_apply]
  exact hv z _

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1694

noncomputable section WrapFile1695
open Set Module
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Variational

variable {m : ℕ} {E P V ι κ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype ι] [Fintype κ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def latticeCellLower (d : Fin (m + 1) ≃ ι ⊕ κ) (R : ℝ) : OAI.Analysis.PDE.Variational.CellCoordinates m :=
  fun i ↦ if (d i).isLeft then 0 else -R

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def latticeCellUpper (d : Fin (m + 1) ≃ ι ⊕ κ) (R : ℝ) : OAI.Analysis.PDE.Variational.CellCoordinates m :=
  fun i ↦ if (d i).isLeft then 1 else R

omit [Fintype ι] [Fintype κ] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeCellLower_le_upper (d : Fin (m + 1) ≃ ι ⊕ κ) {R : ℝ} (hR : 0 < R) :
    latticeCellLower d R ≤ latticeCellUpper d R := by
  intro i
  simp only [latticeCellLower, latticeCellUpper]
  split_ifs <;> linarith

omit [Fintype ι] [Fintype κ] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeCell_period_length (d : Fin (m + 1) ≃ ι ⊕ κ) (R : ℝ)
    (i : Fin (m + 1)) (hi : i ∈ latticeCellIndices d) :
    (latticeCellUpper d R - latticeCellLower d R) i = 1 := by
  have hid : (d i).isLeft := by simpa [latticeCellIndices] using hi
  simp [latticeCellUpper, latticeCellLower, hid]

omit [Fintype ι] [Fintype κ] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeCell_period_pos (d : Fin (m + 1) ≃ ι ⊕ κ) (R : ℝ)
    (i : Fin (m + 1)) (hi : i ∈ latticeCellIndices d) :
    latticeCellLower d R i < latticeCellUpper d R i := by
  have := latticeCell_period_length d R i hi
  change latticeCellUpper d R i - latticeCellLower d R i = 1 at this
  linarith

omit [FiniteDimensional ℝ P] [Fintype ι] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_latticeCell_transverse_bound (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (c : Basis κ ℝ V) (d : Fin (m + 1) ≃ ι ⊕ κ)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ}
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C) :
    ∃ R : ℝ, 0 < R ∧
      {x | r (latticeCellEquiv e b c d x) ≤ 0} ⊆
        OAI.Analysis.PDE.Variational.transverseInterior (latticeCellIndices d) (latticeCellLower d R) (latticeCellUpper d R) := by
  obtain ⟨R, hR, hRC⟩ :=
    (hC.image c.equivFun.toContinuousLinearEquiv.continuous).isBounded.exists_pos_norm_lt
  refine ⟨R, hR, ?_⟩
  intro x hx i hi
  have hnot : ¬(d i).isLeft := by simpa [latticeCellIndices] using hi
  obtain ⟨j, hj⟩ : ∃ j : κ, d i = Sum.inr j := by
    cases hd : d i with
    | inl j => simp [hd] at hnot
    | inr j => exact ⟨j, rfl⟩
  have hi' : d.symm (Sum.inr j) = i := by rw [← hj, Equiv.symm_apply_apply]
  have hnorm : ‖c.equivFun (e (latticeCellEquiv e b c d x)).2‖ < R :=
    hRC _ ⟨_, hbounded _ hx, rfl⟩
  have hcoord : |x i| < R := by
    have h := (norm_le_pi_norm (c.equivFun (e (latticeCellEquiv e b c d x)).2) j).trans_lt hnorm
    change ‖c.repr (e (latticeCellEquiv e b c d x)).2 j‖ < R at h
    rwa [latticeCellEquiv_inr_repr, hi', Real.norm_eq_abs] at h
  simpa [latticeCellLower, latticeCellUpper, hj] using abs_lt.mp hcoord

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1695

noncomputable section WrapFile1167
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Weak

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
  {μ : Measure X} [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ]

omit [BorelSpace X] [SecondCountableTopology X] [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasWeakDirectionalDerivative.complex_test_of_compact_support
    {v : X} {u g : X → ℝ} (h : HasWeakDirectionalDerivative μ v u g)
    {K : Set X} (hK : IsCompact K)
    (hu : ∀ᵐ x ∂μ, x ∉ K → u x = 0) (hg : ∀ᵐ x ∂μ, x ∉ K → g x = 0)
    {φ : X → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hgφ : Integrable (fun x ↦ (g x : ℂ) * φ x) μ)
    (huφ : Integrable (fun x ↦ (u x : ℂ) * fderiv ℝ φ x v) μ) :
    (∫ x, (g x : ℂ) * φ x ∂μ) = -(∫ x, (u x : ℂ) * fderiv ℝ φ x v ∂μ) := by
  have hφd (x : X) : HasFDerivAt φ (fderiv ℝ φ x) x :=
    (hφ.differentiable (by norm_num) x).hasFDerivAt
  have hreD (x : X) : fderiv ℝ (fun x ↦ (φ x).re) x v = (fderiv ℝ φ x v).re := by
    exact congrArg (fun L : X →L[ℝ] ℝ ↦ L v)
      ((Complex.reCLM.hasFDerivAt.comp x (hφd x)).fderiv)
  have himD (x : X) : fderiv ℝ (fun x ↦ (φ x).im) x v = (fderiv ℝ φ x v).im := by
    exact congrArg (fun L : X →L[ℝ] ℝ ↦ L v)
      ((Complex.imCLM.hasFDerivAt.comp x (hφd x)).fderiv)
  have hre := h.test_of_compact_support hK hu hg (Complex.reCLM.contDiff.comp hφ)
  have him := h.test_of_compact_support hK hu hg (Complex.imCLM.contDiff.comp hφ)
  apply Complex.ext
  · rw [Complex.neg_re]
    change Complex.reCLM (∫ x, (g x : ℂ) * φ x ∂μ) =
      -Complex.reCLM (∫ x, (u x : ℂ) * fderiv ℝ φ x v ∂μ)
    rw [← Complex.reCLM.integral_comp_comm hgφ, ← Complex.reCLM.integral_comp_comm huφ]
    simpa [Function.comp_def, hreD, mul_comm] using hre
  · rw [Complex.neg_im]
    change Complex.imCLM (∫ x, (g x : ℂ) * φ x ∂μ) =
      -Complex.imCLM (∫ x, (u x : ℂ) * fderiv ℝ φ x v ∂μ)
    rw [← Complex.imCLM.integral_comp_comm hgφ, ← Complex.imCLM.integral_comp_comm huφ]
    simpa [Function.comp_def, himD, mul_comm] using him

end OAI.Analysis.PDE.Weak
end
end WrapFile1167

noncomputable section WrapFile1169
open OAI.Analysis.Fourier.Wave

open Set MeasureTheory FourierTransform Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

open OAI.Analysis.PDE.Weak

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fourierKernel {d : ℕ} (ξ x : Space d) : ℂ :=
  Real.fourierChar (-(inner ℝ x ξ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem norm_fourierKernel {d : ℕ} (ξ x : Space d) :
    ‖fourierKernel ξ x‖ = 1 := by
  simp [fourierKernel]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_fourierKernel {d : ℕ} (ξ : Space d) :
    ContDiff ℝ 1 (fourierKernel ξ) := by
  unfold fourierKernel
  simp only [Real.fourierChar_apply]
  change ContDiff ℝ 1 (fun x : Space d ↦
    Complex.exp (Complex.ofRealCLM (2 * Real.pi * -(inner ℝ x ξ)) * Complex.I))
  have hi : ContDiff ℝ 1 (fun x : Space d ↦ inner ℝ x ξ) :=
    ((innerSL ℝ).flip ξ).contDiff
  have hr : ContDiff ℝ 1 (fun x : Space d ↦ 2 * Real.pi * -(inner ℝ x ξ)) :=
    contDiff_const.mul hi.neg
  have hz := Complex.ofRealCLM.contDiff.comp hr
  exact (hz.mul contDiff_const).cexp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_fourierKernel {d : ℕ} (ξ x v : Space d) :
    fderiv ℝ (fourierKernel ξ) x v =
      (-2 * Real.pi * Complex.I * (inner ℝ v ξ : ℂ)) * fourierKernel ξ x := by
  simpa only [fourierKernel] using!
    Real.fderiv_fourierChar_neg_bilinear_left_apply (innerSL ℝ) x v ξ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourier_eq_kernel {d : ℕ} (f : Space d → ℂ) (ξ : Space d) :
    𝓕 f ξ = ∫ x, f x * fourierKernel ξ x := by
  simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul, fourierKernel, mul_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_mul_fourierKernel {d : ℕ} {f : Space d → ℂ}
    (hf : Integrable f) (ξ : Space d) :
    Integrable (fun x ↦ f x * fourierKernel ξ x) := by
  apply hf.norm.mono'
    (hf.aestronglyMeasurable.mul (contDiff_fourierKernel ξ).continuous.aestronglyMeasurable)
  exact Eventually.of_forall fun x ↦ by simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def realFourier {d : ℕ} (f : Space d → ℝ) : Space d → ℂ :=
  𝓕 (fun x ↦ (f x : ℂ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realFourier_weakDerivative {d : ℕ} {v : Space d} {u g : Space d → ℝ}
    (h : OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume v u g)
    {K : Set (Space d)} (hK : IsCompact K)
    (huK : ∀ᵐ x, x ∉ K → u x = 0) (hgK : ∀ᵐ x, x ∉ K → g x = 0)
    (hu : Integrable u) (hg : Integrable g) (ξ : Space d) :
    realFourier g ξ =
      (2 * Real.pi * Complex.I * (inner ℝ v ξ : ℂ)) * realFourier u ξ := by
  let c : ℂ := 2 * Real.pi * Complex.I * (inner ℝ v ξ : ℂ)
  have hd (x : Space d) : fderiv ℝ (fourierKernel ξ) x v = -c * fourierKernel ξ x := by
    rw [fderiv_fourierKernel]
    dsimp only [c]
    ring
  have hiu := integrable_mul_fourierKernel hu.ofReal ξ
  have hig := integrable_mul_fourierKernel hg.ofReal ξ
  have hid : Integrable (fun x ↦ (u x : ℂ) * fderiv ℝ (fourierKernel ξ) x v) := by
    simpa only [hd, mul_left_comm, mul_assoc] using! hiu.const_mul (-c)
  have he := h.complex_test_of_compact_support hK huK hgK (contDiff_fourierKernel ξ) hig hid
  change 𝓕 (fun x ↦ (g x : ℂ)) ξ = c * 𝓕 (fun x ↦ (u x : ℂ)) ξ
  rw [fourier_eq_kernel, fourier_eq_kernel]
  rw [he]
  simp_rw [hd]
  have hfun : (fun x ↦ (u x : ℂ) * (-c * fourierKernel ξ x)) =
      (fun x ↦ -c * ((u x : ℂ) * fourierKernel ξ x)) := by
    funext x
    ring
  rw [hfun, integral_const_mul]
  ring

end OAI.Analysis.Normed.Function.Sobolev
end
end WrapFile1169

noncomputable section WrapFile1170
open OAI.Analysis.Fourier.Wave

open Set MeasureTheory FourierTransform Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

open OAI.Analysis.PDE.Weak

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_realFourier_le {d : ℕ} (u : Space d → ℝ) (ξ : Space d) :
    ‖realFourier u ξ‖ ≤ ∫ x, ‖u x‖ := by
  rw [realFourier, fourier_eq_kernel]
  calc
    ‖∫ x, (u x : ℂ) * fourierKernel ξ x‖ ≤
        ∫ x, ‖(u x : ℂ) * fourierKernel ξ x‖ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖u x‖ := by simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realFourier_iterated_weakDerivative {d k : ℕ} (v : Space d)
    (U : ℕ → Space d → ℝ) {K : Set (Space d)} (hK : IsCompact K)
    (hUK : ∀ j ≤ k, ∀ᵐ x, x ∉ K → U j x = 0)
    (hUi : ∀ j ≤ k, Integrable (U j))
    (hUD : ∀ j < k, OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume v (U j) (U (j + 1)))
    (ξ : Space d) :
    realFourier (U k) ξ =
      (2 * Real.pi * Complex.I * (inner ℝ v ξ : ℂ)) ^ k * realFourier (U 0) ξ := by
  have hi (j : ℕ) : j ≤ k → realFourier (U j) ξ =
      (2 * Real.pi * Complex.I * (inner ℝ v ξ : ℂ)) ^ j * realFourier (U 0) ξ := by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjk : j < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hj
      rw [realFourier_weakDerivative (hUD j hjk) hK (hUK j hjk.le) (hUK (j + 1) hj)
        (hUi j hjk.le) (hUi (j + 1) hj), ih hjk.le, pow_succ]
      ring
  exact hi k le_rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_multiplier_iterated_weakDerivative {d k : ℕ} (v : Space d)
    (U : ℕ → Space d → ℝ) {K : Set (Space d)} (hK : IsCompact K)
    (hUK : ∀ j ≤ k, ∀ᵐ x, x ∉ K → U j x = 0)
    (hUi : ∀ j ≤ k, Integrable (U j))
    (hUD : ∀ j < k, OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume v (U j) (U (j + 1)))
    (ξ : Space d) :
    (2 * Real.pi * |inner ℝ v ξ|) ^ k * ‖realFourier (U 0) ξ‖ ≤ ∫ x, ‖U k x‖ := by
  have he := congrArg norm (realFourier_iterated_weakDerivative v U hK hUK hUi hUD ξ)
  have he' : ‖realFourier (U k) ξ‖ =
      (2 * Real.pi * |inner ℝ v ξ|) ^ k * ‖realFourier (U 0) ξ‖ := by
    simpa only [norm_mul, norm_pow, Complex.norm_I, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one] using he
  rw [← he']
  exact norm_realFourier_le (U k) ξ

end OAI.Analysis.Normed.Function.Sobolev
end
end WrapFile1170

noncomputable section WrapFile1172
open OAI.Analysis.Fourier.Wave

open Set MeasureTheory FourierTransform Filter InnerProductSpace
open scoped Topology BigOperators
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

open OAI.Analysis.PDE.Weak

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_large_coordinate {d : ℕ} (hd : 0 < d) (ξ : Space d) :
    ∃ i : Fin d, ‖ξ‖ ≤ (d : ℝ) * |ξ i| := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ (fun j : Fin d ↦ |ξ j|) hne
  refine ⟨i, ?_⟩
  have heq : (∑ j : Fin d, EuclideanSpace.single j (ξ j)) = ξ := by
    ext j
    simp
  calc
    ‖ξ‖ = ‖∑ j : Fin d, EuclideanSpace.single j (ξ j)‖ := congrArg norm heq.symm
    _ ≤ ∑ j : Fin d, ‖EuclideanSpace.single j (ξ j)‖ := norm_sum_le _ _
    _ = ∑ j : Fin d, |ξ j| := by simp
    _ ≤ ∑ _j : Fin d, |ξ i| := Finset.sum_le_sum fun j hj ↦ hmax j hj
    _ = (d : ℝ) * |ξ i| := by simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coordinate_fourier_decay {d k : ℕ} (i : Fin d)
    (U : ℕ → Space d → ℝ) {K : Set (Space d)} (hK : IsCompact K)
    (hUK : ∀ j ≤ k, ∀ᵐ x, x ∉ K → U j x = 0)
    (hUi : ∀ j ≤ k, Integrable (U j))
    (hUD : ∀ j < k, OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume
      (EuclideanSpace.single i 1) (U j) (U (j + 1)))
    (ξ : Space d) :
    |ξ i| ^ k * ‖realFourier (U 0) ξ‖ ≤ ∫ x, ‖U k x‖ := by
  have he := norm_multiplier_iterated_weakDerivative
    (EuclideanSpace.single i 1) U hK hUK hUi hUD ξ
  have hi : inner ℝ (EuclideanSpace.single i 1) ξ = ξ i := by
    simpa using! EuclideanSpace.inner_single_left i (1 : ℝ) ξ
  rw [hi] at he
  apply le_trans _ he
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply pow_le_pow_left₀ (abs_nonneg _)
  have hp : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  nlinarith [abs_nonneg (ξ i)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem polynomial_decay_of_coordinate_bounds {d k : ℕ} (hd : 0 < d)
    (F : Space d → ℂ) {N M : ℝ} (hN : 0 ≤ N) (hM : 0 ≤ M)
    (hbound : ∀ ξ, ‖F ξ‖ ≤ N)
    (hcoord : ∀ i : Fin d, ∀ ξ, |ξ i| ^ k * ‖F ξ‖ ≤ M) :
    ∀ ξ, (1 + ‖ξ‖) ^ k * ‖F ξ‖ ≤ 2 ^ k * (N + (d : ℝ) ^ k * M) := by
  intro ξ
  have hradial : ‖ξ‖ ^ k * ‖F ξ‖ ≤ (d : ℝ) ^ k * M := by
    obtain ⟨i, hi⟩ := exists_large_coordinate hd ξ
    calc
      ‖ξ‖ ^ k * ‖F ξ‖ ≤ ((d : ℝ) * |ξ i|) ^ k * ‖F ξ‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hi k) (norm_nonneg _)
      _ = (d : ℝ) ^ k * (|ξ i| ^ k * ‖F ξ‖) := by rw [mul_pow]; ring
      _ ≤ (d : ℝ) ^ k * M := mul_le_mul_of_nonneg_left (hcoord i ξ) (by positivity)
  by_cases hsmall : ‖ξ‖ ≤ 1
  · calc
      (1 + ‖ξ‖) ^ k * ‖F ξ‖ ≤ 2 ^ k * N := by
        apply mul_le_mul _ (hbound ξ) (norm_nonneg _) (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by linarith) k
      _ ≤ 2 ^ k * (N + (d : ℝ) ^ k * M) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hlarge : 1 ≤ ‖ξ‖ := (lt_of_not_ge hsmall).le
    calc
      (1 + ‖ξ‖) ^ k * ‖F ξ‖ ≤ (2 * ‖ξ‖) ^ k * ‖F ξ‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = 2 ^ k * (‖ξ‖ ^ k * ‖F ξ‖) := by rw [mul_pow]; ring
      _ ≤ 2 ^ k * ((d : ℝ) ^ k * M) :=
        mul_le_mul_of_nonneg_left hradial (by positivity)
      _ ≤ 2 ^ k * (N + (d : ℝ) ^ k * M) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hN) (by positivity)

end OAI.Analysis.Normed.Function.Sobolev
end
end WrapFile1172

noncomputable section WrapFile1173
open OAI.Analysis.Fourier.Wave

open Set MeasureTheory FourierTransform Filter InnerProductSpace
open scoped Topology BigOperators
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

open OAI.Analysis.PDE.Weak

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_of_memLp_two_compact_support {d : ℕ} {u : Space d → ℝ}
    (hu : MemLp u 2) {K : Set (Space d)} (hK : IsCompact K)
    (hs : ∀ᵐ x, x ∉ K → u x = 0) : Integrable u := by
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  have hi : IntegrableOn u K := (hu.restrict K).integrable (by norm_num)
  have he : u =ᵐ[volume] K.indicator u := by
    filter_upwards [hs] with x hx
    by_cases h : x ∈ K
    · simp [h]
    · simp [h, hx h]
  exact (hi.integrable_indicator hK.measurableSet).congr he.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_contDiff_representative_of_compact_derivative_family {d k q : ℕ}
    (hd : 0 < d) (hk : d + q < k)
    (U : List (Fin d) → Space d → ℝ) {K : Set (Space d)} (hK : IsCompact K)
    (hUK : ∀ α, α.length ≤ k → ∀ᵐ x, x ∉ K → U α x = 0)
    (hU2 : ∀ α, α.length ≤ k → MemLp (U α) 2)
    (hUD : ∀ α, α.length < k → ∀ i : Fin d,
      OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume (EuclideanSpace.single i 1) (U α) (U (i :: α))) :
    ∃ g : Space d → ℝ, ContDiff ℝ q g ∧ U [] =ᵐ[volume] g := by
  have hUi (α : List (Fin d)) (hα : α.length ≤ k) : Integrable (U α) :=
    integrable_of_memLp_two_compact_support (hU2 α hα) hK (hUK α hα)
  let N : ℝ := ∫ x, ‖U [] x‖
  let M : ℝ := ∑ i : Fin d, ∫ x, ‖U (List.replicate k i) x‖
  have hN : 0 ≤ N := integral_nonneg fun _ ↦ norm_nonneg _
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hcoord (i : Fin d) (ξ : Space d) :
      |ξ i| ^ k * ‖realFourier (U []) ξ‖ ≤ M := by
    have h := coordinate_fourier_decay i (fun j ↦ U (List.replicate j i)) hK
      (fun j hj ↦ hUK _ (by simpa using hj))
      (fun j hj ↦ hUi _ (by simpa using hj))
      (fun j hj ↦ by
        simpa only [List.replicate_succ] using
          hUD (List.replicate j i) (by simpa using hj) i) ξ
    simp only [List.replicate_zero] at h
    refine h.trans ?_
    exact Finset.single_le_sum
      (f := fun j : Fin d ↦ ∫ x : Space d, ‖U (List.replicate k j) x‖)
      (fun j _ ↦ integral_nonneg fun x ↦ norm_nonneg _)
      (Finset.mem_univ i)
  have hpoly := polynomial_decay_of_coordinate_bounds hd (realFourier (U [])) hN hM
    (norm_realFourier_le (U [])) hcoord
  obtain ⟨g, hg, hgeq⟩ := exists_contDiff_representative_of_polynomial_fourier_decay
    (hUi [] (by simp)).ofReal (hU2 [] (by simp)).ofReal
    (show 0 ≤ 2 ^ k * (N + (d : ℝ) ^ k * M) by positivity) hk hpoly
  refine ⟨fun x ↦ (g x).re, Complex.reCLM.contDiff.comp hg, ?_⟩
  filter_upwards [hgeq] with x hx
  simpa using congrArg Complex.re hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_C2_representative_of_compact_derivative_family {d k : ℕ}
    (hd : 0 < d) (hk : d + 2 < k)
    (U : List (Fin d) → Space d → ℝ) {K : Set (Space d)} (hK : IsCompact K)
    (hUK : ∀ α, α.length ≤ k → ∀ᵐ x, x ∉ K → U α x = 0)
    (hU2 : ∀ α, α.length ≤ k → MemLp (U α) 2)
    (hUD : ∀ α, α.length < k → ∀ i : Fin d,
      OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume (EuclideanSpace.single i 1) (U α) (U (i :: α))) :
    ∃ g : Space d → ℝ, ContDiff ℝ 2 g ∧ U [] =ᵐ[volume] g :=
  exists_contDiff_representative_of_compact_derivative_family hd hk U hK hUK hU2 hUD

end OAI.Analysis.Normed.Function.Sobolev
end
end WrapFile1173

noncomputable section WrapFile1175
open OAI.Analysis.Fourier.Wave

open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

open OAI.Analysis.PDE.Weak

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_contDiff_pi_representative_of_compact_derivative_family {d k q : ℕ}
    (hd : 0 < d) (hk : d + q < k)
    (U : List (Fin d) → (Fin d → ℝ) → ℝ) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hUK : ∀ α, α.length ≤ k → ∀ᵐ x, x ∉ K → U α x = 0)
    (hU2 : ∀ α, α.length ≤ k → MemLp (U α) 2)
    (hUD : ∀ α, α.length < k → ∀ i : Fin d,
      OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume (Pi.single i 1) (U α) (U (i :: α))) :
    ∃ g : (Fin d → ℝ) → ℝ, ContDiff ℝ q g ∧ U [] =ᵐ[volume] g := by
  let e : Space d ≃L[ℝ] (Fin d → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  have he : MeasurePreserving e := PiLp.volume_preserving_ofLp (Fin d)
  have hei : MeasurePreserving e.symm := PiLp.volume_preserving_toLp (Fin d)
  let V : List (Fin d) → Space d → ℝ := fun α ↦ U α ∘ e
  have hVK (α : List (Fin d)) (hα : α.length ≤ k) :
      ∀ᵐ x, x ∉ e.symm '' K → V α x = 0 := by
    filter_upwards [he.quasiMeasurePreserving.ae (hUK α hα)] with x hx
    intro hnot
    apply hx
    intro hmem
    exact hnot ⟨e x, hmem, e.symm_apply_apply x⟩
  have hVD (α : List (Fin d)) (hα : α.length < k) (i : Fin d) :
      OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume (EuclideanSpace.single i 1) (V α) (V (i :: α)) := by
    apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative.comp_measurePreserving_equiv e he
    have hs : e (EuclideanSpace.single i 1) = Pi.single i 1 := by
      rfl
    rw [hs]
    exact hUD α hα i
  obtain ⟨g, hg, hgeq⟩ := exists_contDiff_representative_of_compact_derivative_family hd hk V
    (hK.image e.symm.continuous) hVK (fun α hα ↦ (hU2 α hα).comp_measurePreserving he) hVD
  refine ⟨g ∘ e.symm, hg.comp e.symm.contDiff, ?_⟩
  have h := hei.quasiMeasurePreserving.ae hgeq
  filter_upwards [h] with x hx
  simpa only [V, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_contDiff_pi_representative_of_compact_L2_derivatives {d k q : ℕ}
    (hd : 0 < d) (hk : d + q < k)
    (U : List (Fin d) → Lp ℝ 2 (volume : Measure (Fin d → ℝ)))
    {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hUK : ∀ α, α.length ≤ k → ∀ᵐ x, x ∉ K → U α x = 0)
    (hUD : ∀ α, α.length < k → ∀ i : Fin d,
      OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume (Pi.single i 1) (U α) (U (i :: α))) :
    ∃ g : (Fin d → ℝ) → ℝ, ContDiff ℝ q g ∧ (U [] : (Fin d → ℝ) → ℝ) =ᵐ[volume] g := by
  exact exists_contDiff_pi_representative_of_compact_derivative_family hd hk
    (fun α ↦ U α) hK hUK (fun α _ ↦ Lp.memLp (U α)) hUD

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_C2_pi_representative_of_compact_derivative_family {d k : ℕ}
    (hd : 0 < d) (hk : d + 2 < k)
    (U : List (Fin d) → (Fin d → ℝ) → ℝ) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hUK : ∀ α, α.length ≤ k → ∀ᵐ x, x ∉ K → U α x = 0)
    (hU2 : ∀ α, α.length ≤ k → MemLp (U α) 2)
    (hUD : ∀ α, α.length < k → ∀ i : Fin d,
      OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume (Pi.single i 1) (U α) (U (i :: α))) :
    ∃ g : (Fin d → ℝ) → ℝ, ContDiff ℝ 2 g ∧ U [] =ᵐ[volume] g :=
  exists_contDiff_pi_representative_of_compact_derivative_family hd hk U hK hUK hU2 hUD

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_C2_pi_representative_of_compact_L2_derivatives {d k : ℕ}
    (hd : 0 < d) (hk : d + 2 < k)
    (U : List (Fin d) → Lp ℝ 2 (volume : Measure (Fin d → ℝ)))
    {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hUK : ∀ α, α.length ≤ k → ∀ᵐ x, x ∉ K → U α x = 0)
    (hUD : ∀ α, α.length < k → ∀ i : Fin d,
      OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume (Pi.single i 1) (U α) (U (i :: α))) :
    ∃ g : (Fin d → ℝ) → ℝ, ContDiff ℝ 2 g ∧ (U [] : (Fin d → ℝ) → ℝ) =ᵐ[volume] g :=
  exists_contDiff_pi_representative_of_compact_L2_derivatives hd hk U hK hUK hUD

end OAI.Analysis.Normed.Function.Sobolev
end
end WrapFile1175

noncomputable section WrapFile1271
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

open OAI.Analysis.PDE.Weak

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_contDiff_halfspace_representative_of_compact_derivative_family
    {d N q : ℕ} (k : Fin d) (hN : d + q < N)
    (U : List (Fin d) → (Fin d → ℝ) → ℝ)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hUK : ∀α, α.length ≤ N → ∀ᵐx, x ∉ K → U α x = 0)
    (hU2 : ∀α, α.length ≤ N → MemLp (U α) 2)
    (hUD : ∀α, α.length < N → ∀i : Fin d,
      OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn volume {x | 0 < x k}
        (Pi.single i 1) (U α) (U (i :: α))) :
    ∃g : (Fin d → ℝ) → ℝ, ContDiff ℝ q g ∧
      ∀ᵐx, 0 < x k → U [] x = g x := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le k.val) k.isLt
  have hUi (α : List (Fin d)) (hα : α.length ≤ N) : Integrable (U α) :=
    integrable_of_memLp_two_compact_support_pi (hU2 α hα) hK (hUK α hα)
  obtain ⟨g,hg,hgeq⟩ := exists_contDiff_pi_representative_of_compact_derivative_family
    hd hN (reflectedDerivativeFamily N k U)
    (isCompact_reflectedSupport k reflectionNode hK)
    (fun α hα ↦ reflectedDerivativeFamily_zero_off N k U α (hUK α hα))
    (fun α hα ↦ reflectedDerivativeFamily_memLp N k U α (hU2 α hα))
    (fun α hα i ↦ reflectedDerivativeFamily_weakDerivative N k i U α hα
      (hUi α hα.le) (hUi (i :: α) (by simpa using hα)) (hUD α hα i))
  refine ⟨g,hg,?_⟩
  filter_upwards [hgeq] with x hx
  intro hxk
  rw [reflectedDerivativeFamily_eq N k U [] hxk] at hx
  exact hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_contDiff_halfspace_representative_of_compact_L2_derivatives
    {d N q : ℕ} (k : Fin d) (hN : d + q < N)
    (U : List (Fin d) → Lp ℝ 2 (volume : Measure (Fin d → ℝ)))
    {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hUK : ∀α, α.length ≤ N → ∀ᵐx, x ∉ K → U α x = 0)
    (hUD : ∀α, α.length < N → ∀i : Fin d,
      OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn volume {x | 0 < x k}
        (Pi.single i 1) (U α) (U (i :: α))) :
    ∃g : (Fin d → ℝ) → ℝ, ContDiff ℝ q g ∧
      ∀ᵐx, 0 < x k → U [] x = g x :=
  exists_contDiff_halfspace_representative_of_compact_derivative_family k hN
    (fun α ↦ U α) hK hUK (fun α _ ↦ Lp.memLp (U α)) hUD

end OAI.Analysis.Normed.Function.Sobolev
end
end WrapFile1271
