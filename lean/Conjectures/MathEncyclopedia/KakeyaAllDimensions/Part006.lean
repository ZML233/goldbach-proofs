import Mathlib
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.HausdorffDimension

noncomputable section WrapFile1139
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Weak

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_weak_limit_preserving_scalar_limits {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (u : ℕ → H) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ g : H, ‖g‖ ≤ C ∧ ∀ (v : H) (l : ℝ),
      Tendsto (fun n ↦ inner ℝ (u n) v) atTop (𝓝 l) → inner ℝ g v = l := by
  let w : ℕ → WeakDual ℝ H := fun n ↦ StrongDual.toWeakDual (toDual ℝ H (u n))
  let K : Set (WeakDual ℝ H) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 C
  have hc : IsCompact K := WeakDual.isCompact_closedBall 0 C
  have hmem : Tendsto w atTop (𝓟 K) := by
    apply tendsto_principal.mpr
    apply Eventually.of_forall
    intro n
    change toDual ℝ H (u n) ∈ Metric.closedBall 0 C
    simpa using hC n
  obtain ⟨z, hz, hcluster⟩ := hc.exists_clusterPt hmem
  let g : H := (toDual ℝ H).symm (WeakDual.toStrongDual z)
  refine ⟨g, ?_, ?_⟩
  · change WeakDual.toStrongDual z ∈ Metric.closedBall 0 C at hz
    simpa [g] using hz
  · intro v l hl
    have hlim : Tendsto (fun a : WeakDual ℝ H ↦ a v) (map w atTop) (𝓝 l) := by
      change Tendsto (fun n ↦ inner ℝ (u n) v) atTop (𝓝 l)
      exact hl
    have hc' := hcluster.map (WeakDual.eval_continuous v).continuousAt hlim
    have he : z v = l := eq_of_nhds_neBot hc'
    change (toDual ℝ H g) v = l
    simpa [g] using he

end OAI.Analysis.PDE.Weak
end
end WrapFile1139

noncomputable section WrapFile1185
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Weak

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_weak_limit_in_submodule {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : Submodule ℝ H) (hS : IsClosed (S : Set H))
    (u : ℕ → H) (hu : ∀ n, u n ∈ S) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ g : H, g ∈ S ∧ ‖g‖ ≤ C ∧ ∀ (φ : H →L[ℝ] ℝ) (l : ℝ),
      Tendsto (fun n ↦ φ (u n)) atTop (𝓝 l) → φ g = l := by
  let : CompleteSpace S := hS.completeSpace_coe
  let us : ℕ → S := fun n ↦ ⟨u n, hu n⟩
  obtain ⟨gs, hgs, hlimit⟩ := exists_weak_limit_preserving_scalar_limits us hC
  refine ⟨gs, gs.property, hgs, ?_⟩
  intro φ l hl
  let φs : S →L[ℝ] ℝ := φ.comp S.subtypeL
  let v : S := (toDual ℝ S).symm φs
  have hv (w : S) : inner ℝ w v = φs w := by
    rw [real_inner_comm]
    change toDual ℝ S v w = φs w
    simp [v]
  have he := hlimit v l (by simpa [hv, φs, us] using hl)
  simpa [hv, φs] using he

end OAI.Analysis.PDE.Weak
end
end WrapFile1185

noncomputable section WrapFile0282
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter
open scoped Topology Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_cutoff_near_compact {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {k : ℕ∞} :
    ∃ χ : E → ℝ, ContDiff ℝ k χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      (∀ x ∈ K, χ =ᶠ[𝓝 x] (fun _ => 1)) ∧
      (∀ x ∉ U, χ =ᶠ[𝓝 x] (fun _ => 0)) := by
  have hd : Disjoint Uᶜ K := disjoint_left.mpr (fun x hx hk => hx (hKU hk))
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ, E)) hU.isClosed_compl hK.isClosed hd (n := k)
  refine ⟨f, ?_, hf, ?_, ?_⟩
  · exact contMDiff_iff_contDiff.mp f.contMDiff
  · intro x hx
    exact hf1.filter_mono (nhds_le_nhdsSet hx)
  · intro x hx
    exact hf0.filter_mono (nhds_le_nhdsSet hx)

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_cutoff_smul {U : Set E} (hU : IsOpen U) {k : ℕ∞}
    {χ : E → ℝ} (hχ : ContDiff ℝ k χ)
    (hzero : ∀ x ∉ U, χ =ᶠ[𝓝 x] (fun _ => 0))
    {f : E → F} (hf : ContDiffOn ℝ k f U) :
    ContDiff ℝ k (fun x => χ x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.smul ((hf x hx).contDiffAt (hU.mem_nhds hx))
  · apply (contDiffAt_const : ContDiffAt ℝ k (fun _ : E => (0 : F)) x).congr_of_eventuallyEq
    filter_upwards [hzero x hx] with y hy
    simp only [hy, zero_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_global_sublevel_extension {U : Set E} (hU : IsOpen U)
    {r : E → ℝ} {k : ℕ∞} (hr : ContDiffOn ℝ k r U)
    {δ : ℝ} (hδ : 0 ≤ δ) (hK : IsCompact {x | r x ≤ δ})
    (hKU : {x | r x ≤ δ} ⊆ U) :
    ∃ R : E → ℝ, ContDiff ℝ k R ∧
      (∀ x, r x ≤ 0 → R =ᶠ[𝓝 x] r) ∧
      (∀ x, R x < 0 ↔ r x < 0) ∧ (∀ x, R x ≤ 0 ↔ r x ≤ 0) := by
  obtain ⟨χ, hχ, hχrange, hχone, hχzero⟩ := exists_smooth_cutoff_near_compact hK hU hKU (k := k)
  let R : E → ℝ := fun x => χ x * (r x - 1) + 1
  have hR : ContDiff ℝ k R := by
    exact (contDiff_cutoff_smul hU hχ hχzero (hr.sub contDiffOn_const)).add contDiff_const
  have hsame (x : E) (hx : r x ≤ 0) : R =ᶠ[𝓝 x] r := by
    filter_upwards [hχone x (hx.trans hδ)] with y hy
    dsimp only [R]
    rw [hy]
    ring
  have hpos (x : E) (hx : 0 < r x) : 0 < R x := by
    have hχ0 := (hχrange x).1
    have hχ1 := (hχrange x).2
    dsimp only [R]
    by_cases hc : χ x = 1
    · simpa only [hc, one_mul, sub_add_cancel] using hx
    · have hlt : χ x < 1 := lt_of_le_of_ne hχ1 hc
      have hn := mul_nonneg hχ0 hx.le
      nlinarith
  refine ⟨R, hR, hsame, ?_, ?_⟩
  · intro x
    by_cases hx : r x ≤ 0
    · rw [(hsame x hx).eq_of_nhds]
    · have hp := hpos x (lt_of_not_ge hx)
      exact iff_of_false (not_lt.mpr hp.le) (not_lt.mpr (lt_of_not_ge hx).le)
  · intro x
    by_cases hx : r x ≤ 0
    · rw [(hsame x hx).eq_of_nhds]
    · exact iff_of_false (not_le.mpr (hpos x (lt_of_not_ge hx))) hx

end OAI.Analysis.PDE.Green
end
end WrapFile0282

noncomputable section WrapFile0473
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_active_sublevel_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {r : E → ℝ} {k : ℕ∞} (hr : ContDiffOn ℝ k r U)
    (hcover : ∀ x ∈ S, r x ≤ 0 → x ∈ K) :
    ∃ R : E → ℝ, ContDiff ℝ k R ∧
      (∀ x ∈ S, r x ≤ 0 → R =ᶠ[𝓝 x] r) ∧
      (∀ x ∈ S, R x < 0 ↔ r x < 0) ∧
      (∀ x ∈ S, R x ≤ 0 ↔ r x ≤ 0) ∧
      (∀ x, 0 < r x → 0 < R x) := by
  obtain ⟨χ, hχ, hχrange, hχone, hχzero⟩ :=
    exists_smooth_cutoff_near_compact hK hU hKU (k := k)
  let R : E → ℝ := fun x => χ x * (r x - 1) + 1
  have hR : ContDiff ℝ k R :=
    (contDiff_cutoff_smul hU hχ hχzero (hr.sub contDiffOn_const)).add contDiff_const
  have hsame (x : E) (hx : x ∈ S) (hrx : r x ≤ 0) : R =ᶠ[𝓝 x] r := by
    filter_upwards [hχone x (hcover x hx hrx)] with y hy
    dsimp only [R]
    rw [hy]
    ring
  have hpos (x : E) (hx : 0 < r x) : 0 < R x := by
    have hχ0 := (hχrange x).1
    have hχ1 := (hχrange x).2
    dsimp only [R]
    by_cases hc : χ x = 1
    · simpa only [hc, one_mul, sub_add_cancel] using hx
    · have hlt : χ x < 1 := lt_of_le_of_ne hχ1 hc
      have hn := mul_nonneg hχ0 hx.le
      nlinarith
  refine ⟨R, hR, hsame, ?_, ?_, hpos⟩
  · intro x hx
    by_cases hrx : r x ≤ 0
    · rw [(hsame x hx hrx).eq_of_nhds]
    · have hp := hpos x (lt_of_not_ge hrx)
      exact iff_of_false (not_lt.mpr hp.le) (not_lt.mpr (lt_of_not_ge hrx).le)
  · intro x hx
    by_cases hrx : r x ≤ 0
    · rw [(hsame x hx hrx).eq_of_nhds]
    · exact iff_of_false (not_le.mpr (hpos x (lt_of_not_ge hrx))) hrx

end OAI.Analysis.PDE.Green
end
end WrapFile0473

noncomputable section WrapFile1244
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_compact_chart_test
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    {G P : E → E} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hinv : ∀ x ∈ U, P (G x) = x)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ V ∧
      (∀ x ∈ U, ψ (G x) = φ x) ∧
      (∀ x ∈ U, (fderiv ℝ ψ (G x)).comp (fderiv ℝ G x) = fderiv ℝ φ x) := by
  have hKV : G '' tsupport φ ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact hGU (hφU hx)
  obtain ⟨χ, hχ, _, hχone, hχzero⟩ :=
    OAI.Analysis.PDE.Green.exists_smooth_cutoff_near_compact
      (hs.image hG.continuous) hV hKV (k := ⊤)
  let ψ := fun x => χ x * φ (P x)
  have hψ : ContDiff ℝ ∞ ψ := hχ.mul (hφ.comp hP)
  have hψV : tsupport ψ ⊆ V := by
    intro x hx
    by_contra hxV
    have he : ψ =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hχzero x hxV] with y hy
      simp [ψ, hy]
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hx
  have hψs : HasCompactSupport ψ :=
    isCompact_of_isClosed_isBounded isClosed_closure (hVb.subset hψV)
  have hψG (x) (hx : x ∈ U) : ψ (G x) = φ x := by
    by_cases hz : φ x = 0
    · simp [ψ, hinv x hx, hz]
    · have hxS : x ∈ tsupport φ := subset_tsupport φ hz
      have hc := (hχone (G x) ⟨x, hxS, rfl⟩).eq_of_nhds
      simp [ψ, hc, hinv x hx]
  refine ⟨ψ, hψ, hψs, hψV, hψG, ?_⟩
  intro x hx
  have he : (fun y => ψ (G y)) =ᶠ[𝓝 x] φ := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hψG y hy
  have hc := ((hψ.differentiable (by simp) (G x)).hasFDerivAt.comp x
    (hG.differentiable (by simp) x).hasFDerivAt).fderiv
  exact hc.symm.trans he.fderiv_eq

end OAI.Analysis.PDE.Weak
end
end WrapFile1244

noncomputable section WrapFile1245
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def WeakFluxEquation (μ : Measure E) (Ω : Set E) (H : E → E) (f : E → ℝ) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x, fderiv ℝ φ x (H x) ∂μ) = ∫ x, f x * φ x ∂μ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem WeakFluxEquation.pullback (μ : Measure E) [μ.IsAddHaarMeasure]
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    {G P : E → E} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ x ∈ U, P (G x) = x) (hGP : ∀ x ∈ V, G (P x) = x)
    {H : E → E} {f : E → ℝ} (hweak : WeakFluxEquation μ V H f) :
    WeakFluxEquation μ U
      (fun y => |(fderiv ℝ G y).det| • (fderiv ℝ P (G y) (H (G y))))
      (fun y => |(fderiv ℝ G y).det| * f (G y)) := by
  have himage : G '' U = V := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hGU hy
    · intro hx
      exact ⟨P x, hPV hx, hGP x hx⟩
  have hinj : InjOn G U := by
    intro x hx y hy hxy
    have hh := congrArg P hxy
    simpa only [hPG x hx, hPG y hy] using hh
  have hchange (k : E → ℝ) : (∫ x in V, k x ∂μ) =
      ∫ y in U, |(fderiv ℝ G y).det| * k (G y) ∂μ := by
    rw [← himage]
    simpa only [smul_eq_mul] using integral_image_eq_integral_abs_det_fderiv_smul μ
      hU.measurableSet (fun y _ => (hG.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt)
      hinj k
  intro φ hφ hs hφU
  obtain ⟨ψ, hψ, hψs, hψV, hψG, hdψG⟩ :=
    exists_compact_chart_test hU hV hVb hG hP hGU hPG φ hφ hs hφU
  have hJQ (y) (hy : y ∈ U) :
      (fderiv ℝ G y).comp (fderiv ℝ P (G y)) = ContinuousLinearMap.id ℝ E := by
    have he : (fun x => G (P x)) =ᶠ[𝓝 (G y)] id := by
      filter_upwards [hV.mem_nhds (hGU hy)] with x hx
      exact hGP x hx
    have hc := ((hG.differentiable (by simp) (P (G y))).hasFDerivAt.comp (G y)
      (hP.differentiable (by simp) (G y)).hasFDerivAt).fderiv
    rw [hPG y hy] at hc
    have hh := hc.symm.trans he.fderiv_eq
    simpa using hh
  have hpull (y) (hy : y ∈ U) :
      fderiv ℝ φ y (fderiv ℝ P (G y) (H (G y))) = fderiv ℝ ψ (G y) (H (G y)) := by
    have hd := congrArg (fun T => T (fderiv ℝ P (G y) (H (G y)))) (hdψG y hy)
    have hi := congrArg (fun T => T (H (G y))) (hJQ y hy)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hd hi
    rw [hi] at hd
    exact hd.symm
  have hψleft : (∫ x in V, fderiv ℝ ψ x (H x) ∂μ) =
      ∫ x, fderiv ℝ ψ x (H x) ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun ht => hx (hψV ht))]
    rfl
  have hψright : (∫ x in V, f x * ψ x ∂μ) = ∫ x, f x * ψ x ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hψV ht))]
    ring
  have hφleft : (∫ y in U, fderiv ℝ φ y
      (|(fderiv ℝ G y).det| • fderiv ℝ P (G y) (H (G y))) ∂μ) =
      ∫ y, fderiv ℝ φ y (|(fderiv ℝ G y).det| • fderiv ℝ P (G y) (H (G y))) ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [fderiv_of_notMem_tsupport ℝ (fun ht => hy (hφU ht))]
    rfl
  have hφright : (∫ y in U, (|(fderiv ℝ G y).det| * f (G y)) * φ y ∂μ) =
      ∫ y, (|(fderiv ℝ G y).det| * f (G y)) * φ y ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hy (hφU ht))]
    ring
  rw [← hφleft, ← hφright]
  calc
    (∫ y in U, fderiv ℝ φ y (|(fderiv ℝ G y).det| • fderiv ℝ P (G y) (H (G y))) ∂μ) =
        ∫ y in U, |(fderiv ℝ G y).det| * fderiv ℝ ψ (G y) (H (G y)) ∂μ := by
      apply setIntegral_congr_fun hU.measurableSet
      intro y hy
      dsimp only
      rw [map_smul, smul_eq_mul, hpull y hy]
    _ = ∫ x in V, fderiv ℝ ψ x (H x) ∂μ :=
      (hchange (fun x => fderiv ℝ ψ x (H x))).symm
    _ = ∫ x in V, f x * ψ x ∂μ := by rw [hψleft, hψright]; exact hweak ψ hψ hψs hψV
    _ = ∫ y in U, (|(fderiv ℝ G y).det| * f (G y)) * φ y ∂μ := by
      rw [hchange]
      apply setIntegral_congr_fun hU.measurableSet
      intro y hy
      dsimp only
      rw [hψG y hy]
      ring

end OAI.Analysis.PDE.Weak
end
end WrapFile1245

noncomputable section WrapFile1253
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_map_measure_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {U V : Set E} (_ : MeasurableSet U) (hV : MeasurableSet V)
    {G P : E → E} (hG : Measurable G) (hP : DifferentiableOn ℝ P V)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ x ∈ U, P (G x) = x) (hGP : ∀ x ∈ V, G (P x) = x)
    {C : ℝ} (hC : ∀ x ∈ V, |(fderivWithin ℝ P V x).det| ≤ C) :
    Measure.map G (μ.restrict U) ≤ ENNReal.ofReal C • μ := by
  apply Measure.le_iff.mpr
  intro s hs
  have hinj : InjOn P V := by
    intro x hx y hy he
    have hh := congrArg G he
    simpa only [hGP x hx, hGP y hy] using hh
  have himage : P '' (s ∩ V) = G ⁻¹' s ∩ U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by simpa only [mem_preimage, hGP y hy.2] using hy.1, hPV hy.2⟩
    · rintro ⟨hx, hxU⟩
      exact ⟨G x, ⟨hx, hGU hxU⟩, hPG x hxU⟩
  have hderiv : ∀ x ∈ s ∩ V, HasFDerivWithinAt P (fderivWithin ℝ P V x) (s ∩ V) x := by
    intro x hx
    exact (hP x hx.2).hasFDerivWithinAt.mono inter_subset_right
  rw [Measure.map_apply hG hs, Measure.restrict_apply (hs.preimage hG),
    ← himage, ← lintegral_abs_det_fderiv_eq_addHaar_image μ (hs.inter hV) hderiv
      (hinj.mono inter_subset_right), Measure.smul_apply, smul_eq_mul]
  calc
    (∫⁻ x in s ∩ V, ENNReal.ofReal |(fderivWithin ℝ P V x).det| ∂μ) ≤
        ∫⁻ _x in s ∩ V, ENNReal.ofReal C ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hs.inter hV)] with x hx
      exact ENNReal.ofReal_le_ofReal (hC x hx.2)
    _ = ENNReal.ofReal C * μ (s ∩ V) := by simp
    _ ≤ ENNReal.ofReal C * μ s := mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) (by positivity)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_map_measure_le_of_fderiv (μ : Measure E) [μ.IsAddHaarMeasure]
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {G P : E → E} (hG : Continuous G) (hP : Differentiable ℝ P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ x ∈ U, P (G x) = x) (hGP : ∀ x ∈ V, G (P x) = x)
    {C : ℝ} (hC : ∀ x ∈ V, |(fderiv ℝ P x).det| ≤ C) :
    Measure.map G (μ.restrict U) ≤ ENNReal.ofReal C • μ := by
  apply chart_map_measure_le μ hU.measurableSet hV.measurableSet hG.measurable
    hP.differentiableOn hGU hPV hPG hGP
  intro x hx
  rw [fderivWithin_of_isOpen hV hx]
  exact hC x hx

end OAI.Analysis.PDE.Weak
end
end WrapFile1253

noncomputable section WrapFile1302
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_quasiMeasurePreserving (μ : Measure E) [μ.IsAddHaarMeasure]
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    {G P : E → E} (hG : Continuous G) (hP : ContDiff ℝ 1 P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ y ∈ U, P (G y) = y) (hGP : ∀ z ∈ V, G (P z) = z) :
    MeasureTheory.QuasiMeasurePreserving G (μ.restrict U) μ := by
  have hVc : IsCompact (closure V) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hVb.closure
  have hd : Continuous (fun y => (fderiv ℝ P y).det) :=
    ContinuousLinearMap.continuous_det.comp (hP.continuous_fderiv (by norm_num))
  obtain ⟨C, hC⟩ := hVc.exists_bound_of_continuousOn hd.continuousOn
  refine ⟨hG.aemeasurable, Measure.absolutelyContinuous_of_le_smul
    (chart_map_measure_le_of_fderiv μ hU hV hG (hP.differentiable one_ne_zero) (C := C)
      hGU hPV hPG hGP ?_)⟩
  intro y hy
  simpa only [Real.norm_eq_abs] using hC y (subset_closure hy)

end OAI.Analysis.PDE.Weak
end
end WrapFile1302

noncomputable section WrapFile0695
open Set Filter
open scoped ContDiff Topology
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def discretePeriodization (L : T →+ E) (φ : E → ℝ) (x : E) : ℝ :=
  ∑' z, φ (x + L z)

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem locallyFinite_discrete_translates (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {φ : E → ℝ} (hφ : HasCompactSupport φ) :
    LocallyFinite (fun z : T ↦ Function.support (fun x ↦ φ (x + L z))) := by
  obtain ⟨R, hR, hbound⟩ := hφ.isBounded.exists_pos_norm_le
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x (by norm_num), ?_⟩
  apply (hL (R + (‖x‖+1))).subset
  rintro z ⟨y, hy, hyx⟩
  have hnorm := hbound (y + L z) (subset_tsupport _ hy)
  have hxy : ‖y-x‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hyx
  have hny : ‖y‖ ≤ ‖y-x‖ + ‖x‖ := by
    simpa only [sub_add_cancel] using norm_add_le (y-x) x
  have hz : ‖L z‖ ≤ ‖y+L z‖ + ‖y‖ := by
    simpa only [add_sub_cancel_left] using norm_sub_le (y+L z) y
  change ‖L z‖ ≤ R + (‖x‖+1)
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_discretePeriodization (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ ∞ (discretePeriodization L φ) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨U, hU, hfin⟩ := locallyFinite_discrete_translates L hL hc x
  have heq : discretePeriodization L φ =ᶠ[𝓝 x]
      (fun y ↦ ∑ z ∈ hfin.toFinset, φ (y + L z)) := by
    filter_upwards [hU] with y hy
    apply tsum_eq_sum
    intro z hz
    by_contra hne
    exact hz (hfin.mem_toFinset.mpr ⟨y, hne, hy⟩)
  have hs : ContDiff ℝ ∞ (fun y ↦ ∑ z ∈ hfin.toFinset, φ (y + L z)) :=
    ContDiff.sum (fun z _ ↦ hφ.comp (contDiff_id.add contDiff_const))
  exact hs.contDiffAt.congr_of_eventuallyEq heq

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem discretePeriodization_add (L : T →+ E) (φ : E → ℝ) (k : T) (x : E) :
    discretePeriodization L φ (x + L k) = discretePeriodization L φ x := by
  classical
  simpa only [discretePeriodization, Equiv.coe_addRight, map_add, add_assoc, add_comm, add_left_comm] using (Equiv.addRight k).tsum_eq (fun z ↦ φ (x + L z))

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem discretePeriodization_eq_self (L : T →+ E) (φ : E → ℝ) (x : E)
    (hoff : ∀ z : T, z ≠ 0 → φ (x + L z) = 0) :
    discretePeriodization L φ x = φ x := by
  classical
  unfold discretePeriodization
  rw [tsum_eq_single 0 (fun z hz ↦ hoff z hz)]
  simp

end OAI.Analysis.PDE.Variational
end
end WrapFile0695

noncomputable section WrapFile0696
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension

open OAI.Analysis.PDE.Variational

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_discretePeriodization_order (L : T →+ E)
    (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {φ : E → ℝ} {q : ℕ} (hφ : ContDiff ℝ q φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ q (OAI.Analysis.PDE.Variational.discretePeriodization L φ) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨U,hU,hfin⟩ := OAI.Analysis.PDE.Variational.locallyFinite_discrete_translates L hL hc x
  have heq : OAI.Analysis.PDE.Variational.discretePeriodization L φ =ᶠ[𝓝 x]
      (fun y ↦ ∑z ∈ hfin.toFinset, φ (y + L z)) := by
    filter_upwards [hU] with y hy
    apply tsum_eq_sum
    intro z hz
    by_contra hne
    exact hz (hfin.mem_toFinset.mpr ⟨y,hne,hy⟩)
  have hs : ContDiff ℝ q (fun y ↦ ∑z ∈ hfin.toFinset, φ (y + L z)) :=
    ContDiff.sum (fun z _ ↦ hφ.comp (contDiff_id.add contDiff_const))
  exact hs.contDiffAt.congr_of_eventuallyEq heq

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem summable_discrete_translates (L : T →+ E)
    (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {φ : E → ℝ} (hc : HasCompactSupport φ) (x : E) :
    Summable (fun z ↦ φ (x + L z)) := by
  have hf : (Function.support (fun z ↦ φ (x + L z))).Finite :=
    (OAI.Analysis.PDE.Variational.locallyFinite_discrete_translates L hL hc).point_finite x
  exact summable_of_hasFiniteSupport hf

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def smoothReciprocal (t : ℝ) : ℝ := Real.smoothTransition (2*t-1) / t

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_smoothReciprocal : ContDiff ℝ ∞ smoothReciprocal := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst t
    have he : smoothReciprocal =ᶠ[𝓝 (0 : ℝ)] (fun _ ↦ 0) := by
      filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)] with y hy
      simp [smoothReciprocal,Real.smoothTransition.zero_of_nonpos (show 2*y-1 ≤ 0 by linarith)]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt.div
      contDiffAt_id ht)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothReciprocal_mul {t : ℝ} (ht : 1 ≤ t) : smoothReciprocal t * t = 1 := by
  have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht)
  simp [smoothReciprocal,Real.smoothTransition.one_of_one_le (show 1 ≤ 2*t-1 by linarith),ht0]

end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile0696

noncomputable section WrapFile1086
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension

open OAI.Analysis.PDE.Variational

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_extension_of_weight
    (L : T →+ E) (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {q : ℕ} {K : Set E} (hK : ∀x ∈ K, ∀z, x + L z ∈ K)
    (u g ρ : E → ℝ) (hu : ∀x ∈ K, ∀z, u (x + L z) = u x)
    (hg : ContDiff ℝ q g) (hgu : ∀x ∈ K, g x = u x)
    (hρ : ContDiff ℝ q ρ) (hρc : HasCompactSupport ρ)
    (hρ0 : ∀x, 0 ≤ ρ x) (hρ1 : ∀x ∈ K, ∃z, ρ (x + L z) = 1) :
    ∃f : E → ℝ, ContDiff ℝ q f ∧
      (∀x z, f (x + L z) = f x) ∧ ∀x ∈ K, f x = u x := by
  let D := OAI.Analysis.PDE.Variational.discretePeriodization L ρ
  let B := OAI.Analysis.PDE.Variational.discretePeriodization L (fun x ↦ ρ x * g x)
  have hDc : ContDiff ℝ q D := contDiff_discretePeriodization_order L hL hρ hρc
  have hBc : ContDiff ℝ q B :=
    contDiff_discretePeriodization_order L hL (hρ.mul hg) hρc.mul_right
  refine ⟨fun x ↦ smoothReciprocal (D x) * B x,
    ((contDiff_smoothReciprocal.of_le (by simp)).comp hDc).mul hBc, ?_, ?_⟩
  · intro x z
    simp only [D,B,OAI.Analysis.PDE.Variational.discretePeriodization_add]
  · intro x hx
    have hD1 : 1 ≤ D x := by
      obtain ⟨z,hz⟩ := hρ1 x hx
      rw [← hz]
      exact (summable_discrete_translates L hL hρc x).le_tsum z (fun j _ ↦ hρ0 _)
    have hB : B x = D x * u x := by
      calc
        B x = ∑'z, ρ (x + L z) * u x := by
          apply tsum_congr
          intro z
          change ρ (x + L z) * g (x + L z) = _
          rw [hgu _ (hK x hx z),hu x hx z]
        _ = D x * u x := by rw [tsum_mul_right]; rfl
    change smoothReciprocal (D x) * B x = u x
    rw [hB,← mul_assoc,smoothReciprocal_mul hD1,one_mul]

end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile1086

noncomputable section WrapFile0697
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Metric OAI.Analysis.PDE.Variational OAI.Analysis.Calculus.SmoothExtension OAI.Analysis.PDE.Green
open scoped Topology ContDiff Manifold

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup T]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_compact_localizing_weight {C U : Set E} (hC : IsCompact C)
    (hU : IsOpen U) (hCU : C ⊆ U) {u : E → ℝ} (hu : ContDiffOn ℝ ∞ u U) :
    ∃ ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      (∀ x, 0 ≤ ρ x) ∧ (∀ x ∈ C, ρ =ᶠ[𝓝 x] (fun _ => 1)) ∧
      ContDiff ℝ ∞ (fun x => ρ x * u x) := by
  obtain ⟨χ, hχ, hχrange, hχone, hχzero⟩ :=
    OAI.Analysis.PDE.Green.exists_smooth_cutoff_near_compact hC hU hCU (k := ⊤)
  obtain ⟨R, hR, hCR⟩ := hC.isBounded.exists_pos_norm_le
  have hsub : C ⊆ interior (closedBall (0 : E) (R + 1)) := by
    intro x hx
    apply isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall
    simp only [mem_ball, dist_zero_right]
    linarith [hCR x hx]
  obtain ⟨β, hβone, hβzero, hβrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, E)) hC.isClosed hsub
      (n := (⊤ : ℕ∞))
  have hβ : ContDiff ℝ ∞ β := contMDiff_iff_contDiff.mp β.contMDiff
  have hβc : HasCompactSupport β :=
    HasCompactSupport.intro (isCompact_closedBall (0 : E) (R + 1)) hβzero
  refine ⟨fun x => χ x * β x, hχ.mul hβ, hβc.mul_left,
    fun x => mul_nonneg (hχrange x).1 (hβrange x).1, ?_, ?_⟩
  · intro x hx
    filter_upwards [hχone x hx, hβone.filter_mono (nhds_le_nhdsSet hx)] with y hy hz
    rw [hy, hz, one_mul]
  · have hf := OAI.Analysis.PDE.Green.contDiff_cutoff_smul hU hχ hχzero hu
    simpa only [smul_eq_mul, mul_right_comm] using hf.mul hβ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_extension_near_compact
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {C U : Set E} (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U)
    (u : E → ℝ) (hu : ContDiffOn ℝ ∞ u U)
    (huper : ∀ x z, u (x + L z) = u x) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ x z, g (x + L z) = g x) ∧
      ∀ x, (∃ z, x + L z ∈ C) → g =ᶠ[𝓝 x] u := by
  obtain ⟨ρ, hρ, hρc, hρ0, hρone, hρu⟩ := exists_compact_localizing_weight hC hU hCU hu
  let D := OAI.Analysis.PDE.Variational.discretePeriodization L ρ
  let B := OAI.Analysis.PDE.Variational.discretePeriodization L (fun x => ρ x * u x)
  have hDc : ContDiff ℝ ∞ D := OAI.Analysis.PDE.Variational.contDiff_discretePeriodization L hL hρ hρc
  have hBc : ContDiff ℝ ∞ B := OAI.Analysis.PDE.Variational.contDiff_discretePeriodization L hL hρu hρc.mul_right
  have hB (x : E) : B x = D x * u x := by
    calc
      B x = ∑' z, ρ (x + L z) * u x := by
        apply tsum_congr
        intro z
        exact congrArg (fun t : ℝ => ρ (x + L z) * t) (huper x z)
      _ = D x * u x := by rw [tsum_mul_right]; rfl
  refine ⟨fun x => OAI.Analysis.Calculus.SmoothExtension.smoothReciprocal (D x) * B x,
    (OAI.Analysis.Calculus.SmoothExtension.contDiff_smoothReciprocal.comp hDc).mul hBc, ?_, ?_⟩
  · intro x z
    simp only [D, B, OAI.Analysis.PDE.Variational.discretePeriodization_add]
  · rintro x ⟨z, hz⟩
    have he : (fun y => ρ (y + L z)) =ᶠ[𝓝 x] (fun _ => 1) :=
      (hρone _ hz).comp_tendsto (continuous_id.add continuous_const).continuousAt
    filter_upwards [he] with y hy
    have hD1 : 1 ≤ D y := by
      rw [← hy]
      exact (OAI.Analysis.Calculus.SmoothExtension.summable_discrete_translates L hL hρc y).le_tsum z (fun j _ => hρ0 _)
    rw [hB, ← mul_assoc, OAI.Analysis.Calculus.SmoothExtension.smoothReciprocal_mul hD1, one_mul]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0697

noncomputable section WrapFile0002
open MeasureTheory FourierTransform
open scoped Real
noncomputable section
namespace OAI.Analysis.Fourier.Wave

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev WaveL2 (n : ℕ) := Lp (α := Space n) ℂ 2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def wavePhase {n : ℕ} (t : ℝ) (ξ : Space n) : ℂ :=
  Complex.exp (((-2 * Real.pi * t * ‖ξ‖ : ℝ) : ℂ) * Complex.I)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem norm_wavePhase {n : ℕ} (t : ℝ) (ξ : Space n) :
    ‖wavePhase t ξ‖ = 1 := by
  simp [wavePhase, Complex.norm_exp]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_wavePhase {n : ℕ} (t : ℝ) :
    Continuous (wavePhase (n := n) t) := by
  unfold wavePhase
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem memLp_wavePhase_mul {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    MemLp (fun ξ ↦ wavePhase t ξ * f ξ) 2 := by
  apply (Lp.memLp f).congr_norm
    ((continuous_wavePhase t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  exact Filter.Eventually.of_forall fun ξ ↦ by simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def phaseMultiply {n : ℕ} (t : ℝ) (f : WaveL2 n) : WaveL2 n :=
  (memLp_wavePhase_mul t f).toLp _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseMultiply_coe {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    (phaseMultiply t f : Space n → ℂ) =ᵐ[volume] fun ξ ↦ wavePhase t ξ * f ξ :=
  MemLp.coeFn_toLp _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem norm_phaseMultiply {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    ‖phaseMultiply t f‖ = ‖f‖ := by
  rw [phaseMultiply, Lp.norm_toLp, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae
    ((continuous_wavePhase t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Lp.aestronglyMeasurable f)
  exact Filter.Eventually.of_forall fun ξ ↦ by simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def halfWaveL2 {n : ℕ} (t : ℝ) (f : WaveL2 n) : WaveL2 n :=
  (Lp.fourierTransformₗᵢ (Space n) ℂ).symm
    (phaseMultiply t ((Lp.fourierTransformₗᵢ (Space n) ℂ) f))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem norm_halfWaveL2 {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    ‖halfWaveL2 t f‖ = ‖f‖ := by
  simp [halfWaveL2]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfWaveL2_time_energy {n : ℕ} (f : WaveL2 n) :
    (∫ t : ℝ in (1 : ℝ)..2, ‖halfWaveL2 t f‖ ^ 2) = ‖f‖ ^ 2 := by
  simp only [norm_halfWaveL2, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem wavePhase_zero {n : ℕ} (ξ : Space n) : wavePhase 0 ξ = 1 := by
  simp [wavePhase]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem wavePhase_add {n : ℕ} (s t : ℝ) (ξ : Space n) :
    wavePhase (s + t) ξ = wavePhase s ξ * wavePhase t ξ := by
  simp only [wavePhase, mul_add, add_mul, Complex.ofReal_add, Complex.exp_add]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem phaseMultiply_zero {n : ℕ} (f : WaveL2 n) :
    phaseMultiply 0 f = f := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe 0 f] with ξ hξ
  simpa using hξ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseMultiply_add {n : ℕ} (s t : ℝ) (f : WaveL2 n) :
    phaseMultiply (s + t) f = phaseMultiply s (phaseMultiply t f) := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe (s + t) f,
    phaseMultiply_coe s (phaseMultiply t f), phaseMultiply_coe t f] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, wavePhase_add, mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseMultiply_map_add {n : ℕ} (t : ℝ) (f g : WaveL2 n) :
    phaseMultiply t (f + g) = phaseMultiply t f + phaseMultiply t g := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe t (f + g), phaseMultiply_coe t f,
    phaseMultiply_coe t g, Lp.coeFn_add f g,
    Lp.coeFn_add (phaseMultiply t f) (phaseMultiply t g)] with ξ h h₁ h₂ h₃ h₄
  simp only [h, h₄, h₃, Pi.add_apply, h₁, h₂, mul_add]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseMultiply_map_smul {n : ℕ} (t : ℝ) (c : ℂ) (f : WaveL2 n) :
    phaseMultiply t (c • f) = c • phaseMultiply t f := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe t (c • f), phaseMultiply_coe t f,
    Lp.coeFn_smul c f, Lp.coeFn_smul c (phaseMultiply t f)] with ξ h h₁ h₂ h₃
  simp only [h, h₃, h₂, Pi.smul_apply, h₁, smul_eq_mul]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def phaseMultiplyEquiv {n : ℕ} (t : ℝ) : WaveL2 n ≃ₗᵢ[ℂ] WaveL2 n where
  toFun := phaseMultiply t
  invFun := phaseMultiply (-t)
  left_inv f := by rw [← phaseMultiply_add]; simp
  right_inv f := by rw [← phaseMultiply_add]; simp
  map_add' := phaseMultiply_map_add t
  map_smul' := phaseMultiply_map_smul t
  norm_map' := norm_phaseMultiply t

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def halfWaveEquiv {n : ℕ} (t : ℝ) : WaveL2 n ≃ₗᵢ[ℂ] WaveL2 n :=
  (Lp.fourierTransformₗᵢ (Space n) ℂ).trans
    ((phaseMultiplyEquiv t).trans (Lp.fourierTransformₗᵢ (Space n) ℂ).symm)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem halfWaveEquiv_apply {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    halfWaveEquiv t f = halfWaveL2 t f := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem halfWaveL2_zero {n : ℕ} (f : WaveL2 n) : halfWaveL2 0 f = f := by
  simp [halfWaveL2]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfWaveL2_add {n : ℕ} (s t : ℝ) (f : WaveL2 n) :
    halfWaveL2 (s + t) f = halfWaveL2 s (halfWaveL2 t f) := by
  simp [halfWaveL2, phaseMultiply_add]

end OAI.Analysis.Fourier.Wave
end
end WrapFile0002

noncomputable section WrapFile0003
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def criticalExponent (n : ℕ) : ℝ := 2 * n / (n - 1)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def smoothingOrder (n : ℕ) (p : ℝ) : ℝ := max 0 (((n : ℝ) - 1) / 2 - n / p)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def angularFourier {n : ℕ} (f : Space n → ℂ) (ξ : Space n) : ℂ :=
  ∫ x, Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * f x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def angularInverse {n : ℕ} (g : Space n → ℂ) (x : Space n) : ℂ :=
  (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
    ∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * g ξ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def halfWaveIntegral {n : ℕ} (t : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
    angularFourier f ξ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def besselPotential {n : ℕ} (s : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • angularFourier f ξ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def logBesselPotential {n : ℕ} (s B : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦
    ((1 + ‖ξ‖ ^ 2) ^ (s / 2) *
      Real.log (2 + Real.sqrt (1 + ‖ξ‖ ^ 2)) ^ B : ℝ) • angularFourier f ξ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def frequencyHalfWave {n : ℕ} (φ : Space n → ℂ) (h t : ℝ)
    (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
    φ (h • ξ) * angularFourier f ξ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def observationMeasure (n : ℕ) : Measure (Space n × ℝ) :=
  volume.prod (volume.restrict (Set.Icc 1 2))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def EuclideanLocalSmoothing : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p ε : ℝ, 2 ≤ p → (0 < ε ∨ (p = 2 ∧ ε = 0)) →
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (besselPotential (smoothingOrder n p + ε) f) (ENNReal.ofReal p) ∧
      MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (observationMeasure n) ≤
      ENNReal.ofReal C *
        eLpNorm (besselPotential (smoothingOrder n p + ε) f) (ENNReal.ofReal p) volume

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def LogarithmicRefinement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ φ : Space n → ℂ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → 0 ∉ tsupport φ →
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (fun z : Space n × ℝ ↦ frequencyHalfWave φ h z.2 f z.1)
        (ENNReal.ofReal (criticalExponent n)) (observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ ↦ frequencyHalfWave φ h z.2 f z.1)
        (ENNReal.ofReal (criticalExponent n)) (observationMeasure n) ≤
      ENNReal.ofReal (C * (1 + Real.log (1 / h)) ^ (2 * n + 5)) *
        eLpNorm f (ENNReal.ofReal (criticalExponent n)) volume

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def LogarithmicSobolev : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p B : ℝ, 2 < p → 2 * n + 6 < B →
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (logBesselPotential (smoothingOrder n p) B f) (ENNReal.ofReal p) ∧
      MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (observationMeasure n) ≤
      ENNReal.ofReal C *
        eLpNorm (logBesselPotential (smoothingOrder n p) B f) (ENNReal.ofReal p) volume

end OAI.Analysis.Fourier.LocalSmoothing
end
end WrapFile0003

noncomputable section WrapFile0005
open MeasureTheory FourierTransform
noncomputable section
namespace OAI.Analysis.Fourier.Wave

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularFourier_scaled {n : ℕ} (f : Space n → ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ((2 * Real.pi) • ξ) = 𝓕 f ξ := by
  rw [OAI.Analysis.Fourier.LocalSmoothing.angularFourier, Real.fourier_eq']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    simp only [inner_smul_right, Complex.ofReal_mul, Complex.ofReal_neg, smul_eq_mul]
    congr 2
    push_cast
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularInverse_eq_fourierInv_scaled {n : ℕ} (g : Space n → ℂ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse g x = 𝓕⁻ (fun ξ ↦ g ((2 * Real.pi) • ξ)) x := by
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  have hchange := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n))
    (fun ξ ↦ Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * g ξ)
    (2 * Real.pi) (hR := hπ)
  calc
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse g x =
      ∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ((2 * Real.pi) • ξ) : ℝ) : ℂ)) *
        g ((2 * Real.pi) • ξ) := by
      simpa [OAI.Analysis.Fourier.LocalSmoothing.angularInverse, Space] using hchange.symm
    _ = 𝓕⁻ (fun ξ ↦ g ((2 * Real.pi) • ξ)) x := by
      rw [Real.fourierInv_eq']
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ ↦ by
        simp only [inner_smul_right, real_inner_comm x ξ, Complex.ofReal_mul, smul_eq_mul]
        congr 2
        push_cast
        ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfWaveIntegral_eq_fourierInv {n : ℕ} (t : ℝ) (f : Space n → ℂ) :
    OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f = 𝓕⁻ (fun ξ ↦ wavePhase t ξ * 𝓕 f ξ) := by
  funext x
  rw [OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral, angularInverse_eq_fourierInv_scaled]
  rw [Real.fourierInv_eq', Real.fourierInv_eq']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ ↦ by
    have hphase : Complex.exp (-Complex.I * (t * ‖(2 * Real.pi) • ξ‖ : ℝ)) =
        wavePhase t ξ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      unfold wavePhase
      congr 1
      push_cast
      ring
    dsimp only
    rw [hphase, angularFourier_scaled]

end OAI.Analysis.Fourier.Wave
end
end WrapFile0005

noncomputable section WrapFile0006
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularFourier_dilate {n : ℕ} (f : Space n → ℂ) {r : ℝ} (hr : 0 < r)
    (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (r • x)) ξ = (r ^ n)⁻¹ • OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (r⁻¹ • ξ) := by
  have hchange := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n))
    (fun y ↦ Complex.exp (-Complex.I * ((inner ℝ y (r⁻¹ • ξ) : ℝ) : ℂ)) * f y)
    r (hR := hr.le)
  have hid (x : Space n) : inner ℝ (r • x) (r⁻¹ • ξ) = inner ℝ x ξ := by
    rw [real_inner_smul_left, inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  simpa only [OAI.Analysis.Fourier.LocalSmoothing.angularFourier, hid, Space, finrank_euclideanSpace_fin] using hchange

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularInverse_dilate {n : ℕ} (g : Space n → ℂ) {r : ℝ} (hr : 0 < r)
    (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ g (r • ξ)) x = (r ^ n)⁻¹ • OAI.Analysis.Fourier.LocalSmoothing.angularInverse g (r⁻¹ • x) := by
  have hchange := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n))
    (fun ξ ↦ Complex.exp (Complex.I * ((inner ℝ (r⁻¹ • x) ξ : ℝ) : ℂ)) * g ξ)
    r (hR := hr.le)
  have hid (ξ : Space n) : inner ℝ (r⁻¹ • x) (r • ξ) = inner ℝ x ξ := by
    rw [real_inner_smul_left, inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  simp only [hid, Space, finrank_euclideanSpace_fin] at hchange
  simp only [OAI.Analysis.Fourier.LocalSmoothing.angularInverse]
  rw [hchange]
  exact smul_comm _ _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularInverse_smul_real {n : ℕ} (c : ℝ) (g : Space n → ℂ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ c • g ξ) x = c • OAI.Analysis.Fourier.LocalSmoothing.angularInverse g x := by
  simp only [OAI.Analysis.Fourier.LocalSmoothing.angularInverse, mul_smul_comm, integral_smul]
  exact smul_comm _ _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfWaveIntegral_dilate {n : ℕ} (f : Space n → ℂ) {r : ℝ} (hr : 0 < r)
    (t : ℝ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t (fun y ↦ f (r • y)) x = OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral (r * t) f (r • x) := by
  let g : Space n → ℂ := fun ξ ↦ Complex.exp (-Complex.I * ((r * t) * ‖ξ‖ : ℝ)) *
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ
  have hphase (ξ : Space n) : (r * t) * ‖r⁻¹ • ξ‖ = t * ‖ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    field_simp
  have heq : (fun ξ ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
      OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun y ↦ f (r • y)) ξ) =
      (fun ξ ↦ (r ^ n)⁻¹ • g (r⁻¹ • ξ)) := by
    funext ξ
    rw [angularFourier_dilate f hr ξ]
    dsimp only [g]
    rw [hphase, mul_smul_comm]
  rw [OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral, heq, angularInverse_smul_real,
    angularInverse_dilate g (inv_pos.mpr hr)]
  simp only [inv_pow, inv_inv, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_smul]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def realDilationEquiv (n : ℕ) (r : ℝ) (hr : r ≠ 0) : Space n ≃L[ℝ] Space n where
  toFun x := r • x
  invFun x := r⁻¹ • x
  left_inv x := by simp [smul_smul, hr]
  right_inv x := by simp [smul_smul, hr]
  map_add' x y := smul_add _ _ _
  map_smul' c x := smul_comm _ _ _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def schwartzDilate {n : ℕ} (r : ℝ) (hr : r ≠ 0) (f : SchwartzMap (Space n) ℂ) :
    SchwartzMap (Space n) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (realDilationEquiv n r hr) f

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem schwartzDilate_apply {n : ℕ} (r : ℝ) (hr : r ≠ 0)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : schwartzDilate r hr f x = f (r • x) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_dilate {n : ℕ} (f : Space n → ℂ) (hf : Measurable f) (p : ℝ≥0∞)
    {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun x ↦ f (r • x)) p (volume : Measure (Space n)) =
      ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / p.toReal) * eLpNorm f p (volume : Measure (Space n)) := by
  have hcont : Continuous (fun x : Space n ↦ r • x) := by fun_prop
  have hm : AEMeasurable (fun x : Space n ↦ r • x) (volume : Measure (Space n)) :=
    hcont.measurable.aemeasurable
  have h := (eLpNorm_map_measure (p := p) (g := f) hf.aestronglyMeasurable hm).symm
  rw [Measure.map_addHaar_smul (volume : Measure (Space n)) hr.ne'] at h
  simp only [Space, finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos hr n))] at h
  rw [eLpNorm_smul_measure_of_ne_zero (by positivity) _ _ _] at h
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_schwartzDilate {n : ℕ} (f : SchwartzMap (Space n) ℂ) (p : ℝ≥0∞)
    {r : ℝ} (hr : 0 < r) :
    eLpNorm (schwartzDilate r hr.ne' f) p (volume : Measure (Space n)) =
      ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / p.toReal) * eLpNorm f p (volume : Measure (Space n)) :=
  eLpNorm_dilate f f.continuous.measurable p hr

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0006

noncomputable section WrapFile0019
open MeasureTheory FourierTransform
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.Wave

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseFourier_integral_pairing {n : ℕ} (g : Space n → ℂ)
    (hg : Integrable g) (φ : SchwartzMap (Space n) ℂ) :
    (∫ ξ, (𝓕⁻ φ) ξ * g ξ) = ∫ x, φ x * (𝓕⁻ g) x := by
  have hL : (-(innerₗ (Space n))).flip = -(innerₗ (Space n)) := by
    ext x y
    simp [real_inner_comm]
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (L := -(innerₗ (Space n)))
    (μ := volume) (ν := volume)
    Real.continuous_fourierChar
    (by
      change Continuous (fun z : Space n × Space n ↦ -(inner ℝ z.1 z.2))
      exact continuous_inner.neg)
    φ.integrable hg
  rw [hL] at h
  have hφ (ξ : Space n) : (𝓕⁻ φ) ξ = (𝓕⁻ (φ : Space n → ℂ)) ξ :=
    congrFun (SchwartzMap.fourierInv_coe φ) ξ
  simp_rw [hφ]
  change (∫ ξ, VectorFourier.fourierIntegral Real.fourierChar volume
    (-(innerₗ (Space n))) φ ξ * g ξ) =
    ∫ x, φ x * VectorFourier.fourierIntegral Real.fourierChar volume
      (-(innerₗ (Space n))) g x
  simpa only [smul_eq_mul] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseFourierL2_integral_pairing {n : ℕ} (g : WaveL2 n)
    (φ : SchwartzMap (Space n) ℂ) :
    (∫ x, φ x * ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm g) x) =
      ∫ ξ, (𝓕⁻ φ) ξ * g ξ := by
  have h := congrArg (fun T : TemperedDistribution (Space n) ℂ ↦ T φ)
    (Lp.fourierInv_toTemperedDistribution_eq g)
  simp only [TemperedDistribution.fourierInv_apply,
    Lp.toTemperedDistribution_apply, smul_eq_mul] at h
  exact h.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseFourierL2_coe {n : ℕ} (g : WaveL2 n)
    (hg : Integrable (g : Space n → ℂ)) :
    (fun x ↦ ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm g) x) =ᵐ[volume]
      𝓕⁻ (g : Space n → ℂ) := by
  have hc : Continuous (𝓕⁻ (g : Space n → ℂ)) := by
    rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hg)]
    exact (Real.Lp.fourierTransformInv _).continuous
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm g)).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro ψ hψ hsψ
  have hsc : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hsψ.comp_left rfl
  have hdiff : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ) := by fun_prop
  let φ := hsc.toSchwartzMap hdiff
  have h := (inverseFourierL2_integral_pairing g φ).trans
    (inverseFourier_integral_pairing (g : Space n → ℂ) hg φ)
  simpa [φ, Complex.real_smul] using h

end OAI.Analysis.Fourier.Wave
end
end WrapFile0019

noncomputable section WrapFile0020
open MeasureTheory
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Wave

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem waveL2_norm_sq_integral {n : ℕ} (f : WaveL2 n) :
    ‖f‖ ^ 2 = ∫ ξ, ‖f ξ‖ ^ 2 := by
  calc
    ‖f‖ ^ 2 = inner ℝ f f := (real_inner_self_eq_norm_sq f).symm
    _ = ∫ ξ, inner ℝ (f ξ) (f ξ) := rfl
    _ = _ := by simp_rw [real_inner_self_eq_norm_sq]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem continuous_wavePhase_time {n : ℕ} (ξ : Space n) :
    Continuous (fun t : ℝ ↦ wavePhase t ξ) := by
  unfold wavePhase
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_phaseMultiply {n : ℕ} (f : WaveL2 n) :
    Continuous (fun t : ℝ ↦ phaseMultiply t f) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have hi : Integrable (fun ξ ↦ ‖f ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hc : Continuous (fun t : ℝ ↦
      ∫ ξ, ‖wavePhase t ξ * f ξ - wavePhase s ξ * f ξ‖ ^ 2) := by
    apply continuous_of_dominated (bound := fun ξ ↦ 4 * ‖f ξ‖ ^ 2)
    · intro t
      exact (((continuous_wavePhase t).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f)).sub
        ((continuous_wavePhase s).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f))).norm.aemeasurable.pow_const 2 |>.aestronglyMeasurable
    · intro t
      exact Filter.Eventually.of_forall fun ξ ↦ by
        have hb := norm_sub_le (wavePhase t ξ * f ξ) (wavePhase s ξ * f ξ)
        simp only [norm_mul, norm_wavePhase, one_mul] at hb
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg (wavePhase t ξ * f ξ - wavePhase s ξ * f ξ)]
    · exact hi.const_mul 4
    · exact Filter.Eventually.of_forall fun ξ ↦
        (((continuous_wavePhase_time ξ).mul continuous_const).sub
          continuous_const).norm.pow 2
  have heq : ∀ t : ℝ, ‖phaseMultiply t f - phaseMultiply s f‖ ^ 2 =
      ∫ ξ, ‖wavePhase t ξ * f ξ - wavePhase s ξ * f ξ‖ ^ 2 := by
    intro t
    rw [waveL2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (phaseMultiply t f) (phaseMultiply s f),
      phaseMultiply_coe t f, phaseMultiply_coe s f] with ξ h h₁ h₂
    simp only [h, Pi.sub_apply, h₁, h₂]
  have hnorm : Continuous (fun t : ℝ ↦ ‖phaseMultiply t f - phaseMultiply s f‖) := by
    have hh := Real.continuous_sqrt.comp hc
    convert hh using 1
    funext t
    simp only [Function.comp_apply, ← heq, Real.sqrt_sq (norm_nonneg _)]
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [sub_self, norm_zero] using hnorm.tendsto s

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_halfWaveL2 {n : ℕ} (f : WaveL2 n) :
    Continuous (fun t : ℝ ↦ halfWaveL2 t f) :=
  (Lp.fourierTransformₗᵢ (Space n) ℂ).symm.continuous.comp
    (continuous_phaseMultiply ((Lp.fourierTransformₗᵢ (Space n) ℂ) f))

end OAI.Analysis.Fourier.Wave
end
end WrapFile0020

noncomputable section WrapFile0034
open MeasureTheory
noncomputable section
namespace OAI.Analysis.Fourier.Wave

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fourierMultiplierL2 {n : ℕ} (m : Space n → ℂ) (f : WaveL2 n)
    (hmf : MemLp (fun ξ ↦ m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) 2) :
    WaveL2 n :=
  (Lp.fourierTransformₗᵢ (Space n) ℂ).symm (hmf.toLp _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_sq_fourierMultiplierL2 {n : ℕ} (m : Space n → ℂ) (f : WaveL2 n)
    (hmf : MemLp (fun ξ ↦ m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) 2) :
    ‖fourierMultiplierL2 m f hmf‖ ^ 2 =
      ∫ ξ, ‖m ξ‖ ^ 2 * ‖((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2 := by
  unfold fourierMultiplierL2
  rw [LinearIsometryEquiv.norm_map, waveL2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [hmf.coeFn_toLp] with ξ hξ
  simp only [hξ, norm_mul, mul_pow]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_mul_bounded_symbol {n : ℕ} (m : Space n → ℂ)
    (hm : AEStronglyMeasurable m volume) (M : ℝ)
    (hM : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ M) (g : WaveL2 n) :
    MemLp (fun ξ ↦ m ξ * g ξ) 2 := by
  apply (Lp.memLp g).of_le_mul (c := M) (hm.mul (Lp.aestronglyMeasurable g))
  filter_upwards [hM] with ξ hξ
  simpa only [Pi.mul_apply, norm_mul] using mul_le_mul_of_nonneg_right hξ (norm_nonneg (g ξ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_fourierMultiplierL2_le {n : ℕ} (m : Space n → ℂ) (f : WaveL2 n)
    (hm : AEStronglyMeasurable m volume) (M : ℝ) (hM₀ : 0 ≤ M)
    (hM : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ M) :
    ‖fourierMultiplierL2 m f
      (memLp_mul_bounded_symbol m hm M hM ((Lp.fourierTransformₗᵢ (Space n) ℂ) f))‖
      ≤ M * ‖f‖ := by
  let g := (Lp.fourierTransformₗᵢ (Space n) ℂ) f
  have hb : ∀ᵐ ξ ∂volume, ‖m ξ * g ξ‖ ≤ M * ‖g ξ‖ := by
    filter_upwards [hM] with ξ hξ
    simpa only [norm_mul] using mul_le_mul_of_nonneg_right hξ (norm_nonneg (g ξ))
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (hm.mul (Lp.aestronglyMeasurable g)) hb 2
  unfold fourierMultiplierL2
  rw [LinearIsometryEquiv.norm_map, Lp.norm_toLp]
  have ht := ENNReal.toReal_mono (by finiteness) he
  simpa only [Pi.mul_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM₀, ← Lp.norm_def,
    g, LinearIsometryEquiv.norm_map] using ht

end OAI.Analysis.Fourier.Wave
end
end WrapFile0034

noncomputable section WrapFile0021
open MeasureTheory FourierTransform
noncomputable section
namespace OAI.Analysis.Fourier.Wave

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_wavePhase_mul {n : ℕ} (t : ℝ) (g : Space n → ℂ)
    (hg : Integrable g) : Integrable (fun ξ ↦ wavePhase t ξ * g ξ) := by
  have hm : AEStronglyMeasurable (fun ξ : Space n ↦ wavePhase t ξ * g ξ)
      (volume : Measure (Space n)) :=
    (continuous_wavePhase t).aestronglyMeasurable.mul hg.aestronglyMeasurable
  rw [← integrable_norm_iff hm]
  simpa only [norm_mul, norm_wavePhase, one_mul] using hg.norm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfWaveL2_schwartz_coe {n : ℕ} (t : ℝ) (f : SchwartzMap (Space n) ℂ) :
    (fun x ↦ halfWaveL2 t (f.toLp 2) x) =ᵐ[volume] OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f := by
  have hF : (Lp.fourierTransformₗᵢ (Space n) ℂ) (f.toLp 2) = (𝓕 f).toLp 2 := by
    change 𝓕 (f.toLp 2) = (𝓕 f).toLp 2
    exact SchwartzMap.toLp_fourier_eq f
  let g : WaveL2 n := phaseMultiply t ((𝓕 f).toLp 2)
  have hcoe : (g : Space n → ℂ) =ᵐ[volume]
      fun ξ ↦ wavePhase t ξ * (𝓕 f) ξ := by
    filter_upwards [phaseMultiply_coe t ((𝓕 f).toLp 2),
      (𝓕 f).coeFn_toLp 2 volume] with ξ h₁ h₂
    dsimp only [g]
    rw [h₁, h₂]
  have hg : Integrable (g : Space n → ℂ) :=
    (integrable_wavePhase_mul t (⇑(𝓕 f : SchwartzMap (Space n) ℂ))
      (𝓕 f).integrable).congr hcoe.symm
  have hInv := inverseFourierL2_coe g hg
  have heq : halfWaveL2 t (f.toLp 2) =
      (Lp.fourierTransformₗᵢ (Space n) ℂ).symm g := by
    simp only [halfWaveL2, hF, g]
  rw [heq, halfWaveIntegral_eq_fourierInv]
  filter_upwards [hInv] with x hx
  rw [hx, Real.fourierInv_congr_ae hcoe x]
  simp only [SchwartzMap.fourier_coe]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_halfWaveIntegral_two {n : ℕ} (t : ℝ) (f : SchwartzMap (Space n) ℂ) :
    MemLp (OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f) 2 := by
  let u : WaveL2 n := halfWaveL2 t (f.toLp 2 volume)
  have hcoe : (u : Space n → ℂ) =ᵐ[volume] OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f :=
    halfWaveL2_schwartz_coe t f
  exact (memLp_congr_ae (p := (2 : ENNReal)) hcoe).mp (Lp.memLp u)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfWaveIntegral_energy {n : ℕ} (t : ℝ) (f : SchwartzMap (Space n) ℂ) :
    (∫ x, ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  let f₂ : WaveL2 n := f.toLp 2 volume
  let u₂ : WaveL2 n := halfWaveL2 t f₂
  have hcoe : (fun x : Space n ↦ u₂ x) =ᵐ[volume] OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f :=
    halfWaveL2_schwartz_coe t f
  calc
    (∫ x, ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ ^ 2) =
        ∫ x, ‖u₂ x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hcoe] with x hx
      rw [hx]
    _ = ‖u₂‖ ^ 2 := (waveL2_norm_sq_integral u₂).symm
    _ = ‖f₂‖ ^ 2 := by simp only [u₂, norm_halfWaveL2]
    _ = ∫ x, ‖f₂ x‖ ^ 2 := waveL2_norm_sq_integral f₂
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [f.coeFn_toLp 2 volume] with x hx
      rw [hx]

end OAI.Analysis.Fourier.Wave
end
end WrapFile0021

noncomputable section WrapFile0022
open OAI.Analysis.Fourier.Wave

open MeasureTheory FourierTransform
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem smoothingOrder_two (n : ℕ) : smoothingOrder n 2 = 0 := by
  unfold smoothingOrder
  have h : ((n : ℝ) - 1) / 2 - n / 2 = -(1 / 2 : ℝ) := by ring
  rw [h]
  norm_num

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem besselPotential_zero {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    besselPotential 0 f = f := by
  have hF : Integrable (𝓕 (f : Space n → ℂ)) := by
    simpa only [← SchwartzMap.fourier_coe] using (𝓕 f).integrable
  funext x
  simp only [besselPotential, zero_div, Real.rpow_zero, one_smul]
  rw [OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  simp_rw [OAI.Analysis.Fourier.Wave.angularFourier_scaled]
  exact f.integrable.fourierInv_fourier_eq hF f.continuous.continuousAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_halfWaveIntegral {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    Continuous (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) := by
  let F : (Space n × ℝ) → Space n → ℂ := fun z ξ ↦
    Complex.exp (((2 * Real.pi * inner ℝ ξ z.1 : ℝ) : ℂ) * Complex.I) *
      OAI.Analysis.Fourier.Wave.wavePhase z.2 ξ * (𝓕 f) ξ
  have hrep : (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) =
      fun z ↦ ∫ ξ, F z ξ := by
    funext z
    rw [OAI.Analysis.Fourier.Wave.halfWaveIntegral_eq_fourierInv, Real.fourierInv_eq']
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ξ ↦ by
      simp only [F, smul_eq_mul, mul_assoc, SchwartzMap.fourier_coe]
  rw [hrep]
  apply continuous_of_dominated (bound := fun ξ ↦ ‖(𝓕 f) ξ‖)
  · intro z
    have hleft : Continuous (fun ξ : Space n ↦
        Complex.exp (((2 * Real.pi * inner ℝ ξ z.1 : ℝ) : ℂ) * Complex.I) *
          OAI.Analysis.Fourier.Wave.wavePhase z.2 ξ) := by
      unfold OAI.Analysis.Fourier.Wave.wavePhase
      fun_prop
    exact (hleft.mul (𝓕 f).continuous).aestronglyMeasurable
  · intro z
    exact Filter.Eventually.of_forall fun ξ ↦ by
      simp [F, Complex.norm_exp]
  · exact (𝓕 f).integrable.norm
  · exact Filter.Eventually.of_forall fun ξ ↦ by
      unfold F OAI.Analysis.Fourier.Wave.wavePhase
      fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_halfWaveIntegral_spacetime_two {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) 2
      (observationMeasure n) := by
  have hm : AEStronglyMeasurable
      (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) (observationMeasure n) :=
    (continuous_halfWaveIntegral f).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have hsq : AEStronglyMeasurable
      (fun z : Space n × ℝ ↦ ‖halfWaveIntegral z.2 f z.1‖ ^ 2) (observationMeasure n) :=
    ((continuous_halfWaveIntegral f).norm.pow 2).aestronglyMeasurable
  apply (integrable_prod_iff' hsq).mpr
  constructor
  · exact Filter.Eventually.of_forall fun t ↦
      (memLp_two_iff_integrable_sq_norm
        ((continuous_halfWaveIntegral f).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable).mp
        (OAI.Analysis.Fourier.Wave.memLp_halfWaveIntegral_two t f)
  · simp only [norm_pow, norm_norm, OAI.Analysis.Fourier.Wave.halfWaveIntegral_energy]
    exact integrable_const _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfWaveIntegral_spacetime_energy {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    (∫ z : Space n × ℝ, ‖halfWaveIntegral z.2 f z.1‖ ^ 2 ∂observationMeasure n) =
      ∫ x, ‖f x‖ ^ 2 := by
  have hsq := (memLp_two_iff_integrable_sq_norm
    ((continuous_halfWaveIntegral f).aestronglyMeasurable :
      AEStronglyMeasurable (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
        (observationMeasure n))).mp (memLp_halfWaveIntegral_spacetime_two f)
  rw [observationMeasure, integral_prod_symm _ hsq]
  simp only [OAI.Analysis.Fourier.Wave.halfWaveIntegral_energy, integral_const]
  norm_num [Measure.real, Real.volume_Icc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfWaveIntegral_spacetime_eLpNorm_two {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) 2 (observationMeasure n) =
      eLpNorm f 2 volume := by
  rw [(memLp_halfWaveIntegral_spacetime_two f).eLpNorm_eq_integral_rpow_norm
      (by norm_num) (by norm_num),
    (f.memLp 2 volume).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [halfWaveIntegral_spacetime_energy]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_two {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    MemLp (besselPotential (smoothingOrder n 2) f) 2 volume ∧
    MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) 2 (observationMeasure n) ∧
    eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) 2 (observationMeasure n) ≤
      eLpNorm (besselPotential (smoothingOrder n 2) f) 2 volume := by
  simp only [smoothingOrder_two, besselPotential_zero]
  exact ⟨f.memLp 2 volume, memLp_halfWaveIntegral_spacetime_two f,
    (halfWaveIntegral_spacetime_eLpNorm_two f).le⟩

end OAI.Analysis.Fourier.LocalSmoothing
end
end WrapFile0022

noncomputable section WrapFile0018
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def timeSlabMeasure (n : ℕ) (r : ℝ) : Measure (Space n × ℝ) :=
  volume.prod (volume.restrict (Set.Icc r (2 * r)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem map_time_interval_dilate {r : ℝ} (hr : 0 < r) :
    Measure.map (fun t : ℝ ↦ r * t) (volume.restrict (Set.Icc 1 2)) =
      ENNReal.ofReal r⁻¹ • volume.restrict (Set.Icc r (2 * r)) := by
  have hpre : (fun t : ℝ ↦ r * t) ⁻¹' Set.Icc r (2 * r) = Set.Icc 1 2 := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith
  rw [← hpre, ← Measure.restrict_map (by fun_prop) measurableSet_Icc]
  have hm : Measure.map (fun t : ℝ ↦ r * t) volume = ENNReal.ofReal r⁻¹ • volume := by
    simpa [smul_eq_mul, abs_of_pos (inv_pos.mpr hr)] using
      Measure.map_addHaar_smul (volume : Measure ℝ) hr.ne'
  rw [hm, Measure.restrict_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem map_observation_dilate {n : ℕ} {r : ℝ} (hr : 0 < r) :
    Measure.map (fun z : Space n × ℝ ↦ (r • z.1, r * z.2)) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) =
      ENNReal.ofReal ((r ^ (n + 1))⁻¹) • timeSlabMeasure n r := by
  change Measure.map (Prod.map (fun x : Space n ↦ r • x) (fun t : ℝ ↦ r * t))
    (volume.prod (volume.restrict (Set.Icc 1 2))) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), map_time_interval_dilate hr]
  rw [Measure.map_addHaar_smul (volume : Measure (Space n)) hr.ne']
  simp only [Space, finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos hr n))]
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hr.le n))]
  congr 1
  rw [pow_succ, mul_inv_rev]
  ring_nf

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_spacetime_dilate {n : ℕ} (F : Space n × ℝ → ℂ) (hF : Measurable F)
    (p : ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun z : Space n × ℝ ↦ F (r • z.1, r * z.2)) p (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) =
      ENNReal.ofReal ((r ^ (n + 1))⁻¹) ^ (1 / p.toReal) *
        eLpNorm F p (timeSlabMeasure n r) := by
  have hm : AEMeasurable (fun z : Space n × ℝ ↦ (r • z.1, r * z.2))
      (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) := (by fun_prop : Measurable
        (fun z : Space n × ℝ ↦ (r • z.1, r * z.2))).aemeasurable
  have h := (eLpNorm_map_measure (p := p) (g := F) hF.aestronglyMeasurable hm).symm
  rw [map_observation_dilate hr,
    eLpNorm_smul_measure_of_ne_zero (by positivity) _ _ _] at h
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spacetime_dilation_factor {n : ℕ} {r : ℝ} (hr : 0 < r) (q : ℝ) :
    ENNReal.ofReal ((r ^ (n + 1))⁻¹) ^ q * ENNReal.ofReal (r ^ q) =
      ENNReal.ofReal ((r ^ n)⁻¹) ^ q := by
  rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (pow_pos hr _)),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)) _),
    ← Real.mul_rpow (inv_nonneg.mpr (pow_nonneg hr.le _)) hr.le]
  have hid : (r ^ (n + 1))⁻¹ * r = (r ^ n)⁻¹ := by
    rw [pow_succ, mul_inv_rev]
    field_simp
  rw [hid, ← ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (pow_pos hr _))]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem map_spacetime_dilate {n : ℕ} {r : ℝ} (hr : 0 < r) :
    Measure.map (fun z : Space n × ℝ ↦ (r • z.1, r * z.2)) (volume.prod volume) =
      ENNReal.ofReal ((r ^ (n + 1))⁻¹) • (volume : Measure (Space n)).prod (volume : Measure ℝ) := by
  change Measure.map (Prod.map (fun x : Space n ↦ r • x) (fun t : ℝ ↦ r • t))
    (volume.prod volume) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_addHaar_smul (volume : Measure (Space n)) hr.ne',
    Measure.map_addHaar_smul (volume : Measure ℝ) hr.ne']
  simp only [Space, finrank_euclideanSpace_fin, Module.finrank_self, pow_one,
    abs_of_pos (inv_pos.mpr (pow_pos hr n)), abs_of_pos (inv_pos.mpr hr)]
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hr.le n))]
  congr 1
  rw [pow_succ, mul_inv_rev]
  ring_nf

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_spacetime_dilate_univ {n : ℕ} (F : Space n × ℝ → ℂ) (hF : Measurable F)
    (p : ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun z : Space n × ℝ ↦ F (r • z.1, r * z.2)) p (volume.prod volume) =
      ENNReal.ofReal ((r ^ (n + 1))⁻¹) ^ (1 / p.toReal) *
        eLpNorm F p (volume.prod volume) := by
  have hm : AEMeasurable (fun z : Space n × ℝ ↦ (r • z.1, r * z.2))
      (volume.prod volume) := (by fun_prop : Measurable
        (fun z : Space n × ℝ ↦ (r • z.1, r * z.2))).aemeasurable
  have H := (eLpNorm_map_measure (p := p) (g := F) hF.aestronglyMeasurable hm).symm
  rw [map_spacetime_dilate hr, eLpNorm_smul_measure_of_ne_zero (by positivity) _ _ _] at H
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul] using H

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0018

noncomputable section WrapFile0036
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def sphereMeasure (n : ℕ) : Measure (Space n) :=
  (volume : Measure (Space n)).toSphere.map Subtype.val

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def sphericalExtension {n : ℕ} (g : Space n → ℂ) (x : Space n) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω ∂sphereMeasure n

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def conjugateExponent (a : ℝ≥0∞) : ℝ :=
  if a = ∞ then 1 else a.toReal / (a.toReal - 1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def SphericalRestrictionConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ a : ℝ≥0∞, 1 < a → ∀ b : ℝ,
    OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n < b →
    ((n : ℝ) + 1) / ((n : ℝ) - 1) * conjugateExponent a < b →
    ∃ C : ℝ, 0 < C ∧ ∀ g : Space n → ℂ, MemLp g a (sphereMeasure n) →
      MemLp (sphericalExtension g) (ENNReal.ofReal b) ∧
      eLpNorm (sphericalExtension g) (ENNReal.ofReal b) volume ≤
        ENNReal.ofReal C * eLpNorm g a (sphereMeasure n)

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0036

noncomputable section WrapFile0037
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def bochnerRieszSymbol {n : ℕ} (δ R : ℝ) (ξ : Space n) : ℝ :=
  (max (1 - (‖ξ‖ / R) ^ 2) 0) ^ δ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def bochnerRiesz {n : ℕ} (δ R : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ bochnerRieszSymbol δ R ξ • OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def bochnerRieszMaximal {n : ℕ} (δ : ℝ) (f : Space n → ℂ) (x : Space n) : ℝ≥0∞ :=
  ⨆ R : ℝ, ⨆ (_ : 0 < R), ‖bochnerRiesz δ R f x‖ₑ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def bochnerRieszIndex (n : ℕ) (p : ℝ≥0∞) : ℝ :=
  max ((n : ℝ) * |(p⁻¹).toReal - 1 / 2| - 1 / 2) 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def BochnerRieszConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ δ : ℝ,
    bochnerRieszIndex n p < δ → ∃ C : ℝ, 0 < C ∧
      ∀ R : ℝ, 0 < R → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (bochnerRiesz δ R f) p ∧
      eLpNorm (bochnerRiesz δ R f) p volume ≤
        ENNReal.ofReal C * eLpNorm f p volume

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def MaximalBochnerRieszConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p δ : ℝ, 2 ≤ p → OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p < δ →
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (bochnerRieszMaximal δ f) (ENNReal.ofReal p) ∧
      eLpNorm (bochnerRieszMaximal δ f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0037

noncomputable section WrapFile0038
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

noncomputable section
namespace OAI.OMeasureTheory.Kakeya

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def unitSegment {n : ℕ} (ω x : Space n) : Set (Space n) :=
  {y | ∃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), y = x + t • ω}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def tube {n : ℕ} (δ : ℝ) (ω x : Space n) : Set (Space n) :=
  ⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def kakeyaMaximal {n : ℕ} (δ : ℝ) (f : Space n → ℂ) (ω : Space n) : ℝ≥0∞ :=
  ⨆ x : Space n,
    (∫⁻ y in tube δ ω x, ‖f y‖ₑ) / volume (tube δ ω x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def KakeyaMaximalConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ f : Space n → ℂ, MemLp f n →
    MemLp (kakeyaMaximal δ f) n (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ∧
    eLpNorm (kakeyaMaximal δ f) n (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ENNReal.ofReal (C * δ ^ (-ε)) * eLpNorm f n volume

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def IsKakeyaSet {n : ℕ} (F : Set (Space n)) : Prop :=
  ∀ ω : Space n, ‖ω‖ = 1 → ∃ x, unitSegment ω x ⊆ F

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def KakeyaConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ F : Set (Space n), IsKakeyaSet F →
    dimH F = n

end OAI.OMeasureTheory.Kakeya
end
end WrapFile0038

noncomputable section WrapFile0039
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.SquareFunction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def radiusDerivativeSymbol {n : ℕ} (α r : ℝ) (ξ : Space n) : ℝ :=
  if ‖ξ‖ < r then
    2 * α * (‖ξ‖ ^ 2 / r ^ 2) * (1 - ‖ξ‖ ^ 2 / r ^ 2) ^ (α - 1)
  else 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def radiusDerivative {n : ℕ} (α r : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ radiusDerivativeSymbol α r ξ • OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def steinSquareFunction {n : ℕ} (α : ℝ) (f : Space n → ℂ) (x : Space n) : ℝ≥0∞ :=
  (∫⁻ r in Set.Ioi (0 : ℝ), ‖radiusDerivative α r f x‖ₑ ^ 2 /
    ENNReal.ofReal r) ^ (1 / 2 : ℝ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def SteinSquareConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 ≤ p →
    max (1 / 2) ((n : ℝ) * (1 / 2 - 1 / p)) < α →
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (steinSquareFunction α f) (ENNReal.ofReal p) ∧
      eLpNorm (steinSquareFunction α f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume

end OAI.Analysis.Fourier.SquareFunction
end
end WrapFile0039

noncomputable section WrapFile0040

end WrapFile0040

noncomputable section WrapFile0043
open MeasureTheory FourierTransform
open scoped ContDiff ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.SquareFunction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev LineL2 := Lp (α := ℝ) ℂ 2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem fourier_line_pairing (g : ℝ → ℂ) (hg : Integrable g)
    (φ : SchwartzMap ℝ ℂ) :
    (∫ ξ, (𝓕 φ) ξ * g ξ) = ∫ x, φ x * (𝓕 g) x := by
  have hL : (innerₗ ℝ).flip = innerₗ ℝ := by
    ext
    simp []
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (L := innerₗ ℝ) (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner φ.integrable hg
  rw [hL] at h
  have hφ (ξ : ℝ) : (𝓕 φ) ξ = (𝓕 (φ : ℝ → ℂ)) ξ :=
    congrFun (SchwartzMap.fourier_coe φ) ξ
  simp_rw [hφ]
  change (∫ ξ, VectorFourier.fourierIntegral Real.fourierChar volume
    (innerₗ ℝ) φ ξ * g ξ) =
    ∫ x, φ x * VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) g x
  simpa only [smul_eq_mul] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem fourier_lineL2_pairing (g : LineL2) (φ : SchwartzMap ℝ ℂ) :
    (∫ x, φ x * ((Lp.fourierTransformₗᵢ ℝ ℂ) g) x) = ∫ ξ, (𝓕 φ) ξ * g ξ := by
  have h := congrArg (fun T : TemperedDistribution ℝ ℂ => T φ)
    (Lp.fourier_toTemperedDistribution_eq g)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    smul_eq_mul] at h
  exact h.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourier_lineL2_coe (g : LineL2) (hg : Integrable (g : ℝ → ℂ)) :
    (fun x => ((Lp.fourierTransformₗᵢ ℝ ℂ) g) x) =ᵐ[volume] 𝓕 (g : ℝ → ℂ) := by
  have hc : Continuous (𝓕 (g : ℝ → ℂ)) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hg)]
    exact (Real.Lp.fourierTransform _).continuous
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp ((Lp.fourierTransformₗᵢ ℝ ℂ) g)).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro ψ hψ hsψ
  have hsc : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hsψ.comp_left rfl
  have hdiff : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ) := by fun_prop
  let φ := hsc.toSchwartzMap hdiff
  have h := (fourier_lineL2_pairing g φ).trans (fourier_line_pairing g hg φ)
  simpa [φ, Complex.real_smul] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_fourier_line {g : ℝ → ℂ} (hg : Integrable g) (hg₂ : MemLp g 2) :
    eLpNorm (𝓕 g) 2 volume = eLpNorm g 2 volume := by
  let g₂ : LineL2 := hg₂.toLp g
  have hcoe : (g₂ : ℝ → ℂ) =ᵐ[volume] g := hg₂.coeFn_toLp
  have hfg : (fun x => ((Lp.fourierTransformₗᵢ ℝ ℂ) g₂) x) =ᵐ[volume] 𝓕 g := by
    filter_upwards [fourier_lineL2_coe g₂ (hg.congr hcoe.symm)] with x hx
    exact hx.trans (Real.fourier_congr_ae hcoe x)
  rw [← eLpNorm_congr_ae hfg, ← Lp.enorm_def, ← ofReal_norm,
    LinearIsometryEquiv.norm_map, ofReal_norm, Lp.enorm_def, eLpNorm_congr_ae hcoe]

end OAI.Analysis.Fourier.SquareFunction
end
end WrapFile0043

noncomputable section WrapFile0101
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_dilate_vector {H : Type*} [NormedAddCommGroup H] {n : ℕ}
    (f : Space n → H) (hf : StronglyMeasurable f) (p : ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun x ↦ f (r • x)) p (volume : Measure (Space n)) =
      ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / p.toReal) * eLpNorm f p (volume : Measure (Space n)) := by
  have hcont : Continuous (fun x : Space n ↦ r • x) := by fun_prop
  have hm : AEMeasurable (fun x : Space n ↦ r • x) (volume : Measure (Space n)) :=
    hcont.measurable.aemeasurable
  have h := (eLpNorm_map_measure (p := p) (g := f) hf.aestronglyMeasurable hm).symm
  rw [Measure.map_addHaar_smul (volume : Measure (Space n)) hr.ne'] at h
  simp only [Space, finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos hr n))] at h
  rw [eLpNorm_smul_measure_of_ne_zero (by positivity) _ _ _] at h
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul] using h

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0101

noncomputable section WrapFile0052
open OAI.Analysis.Fourier.Wave

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
instance sphereMeasure_isFinite (n : ℕ) : IsFiniteMeasure (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  unfold OAI.Analysis.Fourier.Restriction.sphereMeasure
  infer_instance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_spherical_character {n : ℕ} (x ω : Space n) :
    ‖Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ))‖ = 1 := by
  simp [Complex.norm_exp]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_spherical_integrand {n : ℕ} (g : Space n → ℂ) (x ω : Space n) :
    ‖Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω‖ = ‖g ω‖ := by
  rw [norm_mul, norm_spherical_character, one_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spherical_integrand_integrable {n : ℕ} {g : Space n → ℂ}
    (hg : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) (x : Space n) :
    Integrable (fun ω ↦ Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω)
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  apply hg.norm.mono'
  · have hchar : Continuous (fun ω : Space n ↦
        Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ))) := by fun_prop
    exact hchar.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · exact Eventually.of_forall fun ω ↦ (norm_spherical_integrand g x ω).le

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_sphericalExtension_le {n : ℕ} (g : Space n → ℂ) (x : Space n) :
    ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ ≤ ∫ ω, ‖g ω‖ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
  unfold OAI.Analysis.Fourier.Restriction.sphericalExtension
  calc
    ‖∫ ω, Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n‖ ≤
      ∫ ω, ‖Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω‖ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
        norm_integral_le_integral_norm _
    _ = ∫ ω, ‖g ω‖ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by simp only [norm_spherical_integrand]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_sphericalExtension {n : ℕ} {g : Space n → ℂ}
    (hg : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) : Continuous (OAI.Analysis.Fourier.Restriction.sphericalExtension g) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (fun ω ↦ ‖g ω‖)
  · exact Eventually.of_forall fun z ↦ (spherical_integrand_integrable hg z).aestronglyMeasurable
  · exact Eventually.of_forall fun z ↦
      Eventually.of_forall fun ω ↦ (norm_spherical_integrand g z ω).le
  · exact hg.norm
  · exact Eventually.of_forall fun ω ↦ Continuous.tendsto (by fun_prop) x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem enorm_sphericalExtension_le {n : ℕ} (g : Space n → ℂ) (x : Space n) :
    ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ₑ ≤ ∫⁻ ω, ‖g ω‖ₑ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
  unfold OAI.Analysis.Fourier.Restriction.sphericalExtension
  calc
    ‖∫ ω, Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n‖ₑ ≤
      ∫⁻ ω, ‖Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω‖ₑ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
        enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ ω, ‖g ω‖ₑ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      congr 1
      funext ω
      simp only [← ofReal_norm, norm_spherical_integrand]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphericalExtension_L1_Linfty {n : ℕ} {g : Space n → ℂ}
    (hg : MemLp g 1 (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) :
    MemLp (OAI.Analysis.Fourier.Restriction.sphericalExtension g) ∞ ∧
    eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) ∞ volume ≤ eLpNorm g 1 (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  have hgi : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := memLp_one_iff_integrable.mp hg
  have hm := (continuous_sphericalExtension hgi).aestronglyMeasurable (μ := volume)
  have hb : eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) ∞ volume ≤ eLpNorm g 1 (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    rw [eLpNorm_exponent_top hm, eLpNorm_one_eq_lintegral_enorm hgi.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_enorm_bound
      (Eventually.of_forall (enorm_sphericalExtension_le g))
  exact ⟨hb.trans_lt hg, hb⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphericalExtension_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Space n → ℂ) (hg : ∀ i ∈ s, Integrable (g i) (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    (x : Space n) :
    OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ ∑ i ∈ s, g i ω) x = ∑ i ∈ s, OAI.Analysis.Fourier.Restriction.sphericalExtension (g i) x := by
  simp only [OAI.Analysis.Fourier.Restriction.sphericalExtension, Finset.mul_sum]
  exact integral_finsetSum s fun i hi ↦ spherical_integrand_integrable (hg i hi) x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphericalExtension_const_mul {n : ℕ} (c : ℂ) (g : Space n → ℂ) (x : Space n) :
    OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ c * g ω) x = c * OAI.Analysis.Fourier.Restriction.sphericalExtension g x := by
  unfold OAI.Analysis.Fourier.Restriction.sphericalExtension
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω ↦ by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_norm_rpow_le_of_eLpNorm_le
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → ℂ} {g : β → ℂ}
    {p q C : ℝ} (hp : 0 < p) (hq : 0 < q) (hC : 0 ≤ C)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) ν)
    (hbound : eLpNorm g (ENNReal.ofReal q) ν ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) μ) :
    (∫ y, ‖g y‖ ^ q ∂ν) ≤ C ^ q * (∫ x, ‖f x‖ ^ p ∂μ) ^ (q / p) := by
  have hr := (ENNReal.toReal_le_toReal hg.eLpNorm_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top)).mpr hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hr
  change lpNorm g (ENNReal.ofReal q) ν ≤ C * lpNorm f (ENNReal.ofReal p) μ at hr
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hpower := Real.rpow_le_rpow (lpNorm_nonneg (f := g)) hr hq.le
  rw [Real.mul_rpow hC lpNorm_nonneg] at hpower
  rw [lpNorm_eq_integral_norm_rpow_toReal hq0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable] at hpower
  simp only [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hq.le] at hpower
  rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    inv_mul_cancel₀ hq.ne', Real.rpow_one,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hpower
  convert hpower using 1
  congr 2
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem small_phase_integral_lower_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (θ : α → ℝ) (hθ : Measurable θ)
    (hsmall : ∀ᵐ a ∂μ, |θ a| ≤ 1 / 4) :
    μ.real Set.univ / 2 ≤ ‖∫ a, Complex.exp (Complex.I * (θ a : ℂ)) ∂μ‖ := by
  have hn (a : α) : ‖Complex.exp (Complex.I * (θ a : ℂ))‖ = 1 := by
    simp [Complex.norm_exp]
  have hi : Integrable (fun a ↦ Complex.exp (Complex.I * (θ a : ℂ))) μ := by
    apply (integrable_const (1 : ℝ)).mono'
    · exact ((Complex.measurable_ofReal.comp hθ).const_mul Complex.I).cexp.aestronglyMeasurable
    · exact Eventually.of_forall fun a ↦ (hn a).le
  have hre : ∀ᵐ a ∂μ, (1 / 2 : ℝ) ≤
      (Complex.exp (Complex.I * (θ a : ℂ))).re := by
    filter_upwards [hsmall] with a ha
    have habs := abs_le.mp ha
    have hcos := Real.one_sub_sq_div_two_le_cos (x := θ a)
    have hr : (Complex.exp (Complex.I * (θ a : ℂ))).re = Real.cos (θ a) := by
      simp [Complex.exp_re]
    rw [hr]
    nlinarith
  calc
    μ.real Set.univ / 2 = ∫ _ : α, (1 / 2 : ℝ) ∂μ := by
      simp [integral_const, smul_eq_mul, div_eq_mul_inv]
    _ ≤ ∫ a, (Complex.exp (Complex.I * (θ a : ℂ))).re ∂μ :=
      integral_mono_ae (integrable_const _) hi.re hre
    _ = (∫ a, Complex.exp (Complex.I * (θ a : ℂ)) ∂μ).re := integral_re hi
    _ ≤ ‖∫ a, Complex.exp (Complex.I * (θ a : ℂ)) ∂μ‖ := Complex.re_le_norm _

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0052

noncomputable section WrapFile0128
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped Pointwise ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphereMeasure_apply_cone {n : ℕ} {s : Set (Space n)} (hs : MeasurableSet s) :
    OAI.Analysis.Fourier.Restriction.sphereMeasure n s = (n : ℝ≥0∞) *
      volume (Ioo (0 : ℝ) 1 • (s ∩ sphere (0 : Space n) 1)) := by
  have he : (Subtype.val : sphere (0 : Space n) 1 → Space n) ''
      ((Subtype.val : sphere (0 : Space n) 1 → Space n) ⁻¹' s) =
      s ∩ sphere (0 : Space n) 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.property⟩
    · rintro ⟨hx, hxS⟩
      exact ⟨⟨x, hxS⟩, hx, rfl⟩
  rw [OAI.Analysis.Fourier.Restriction.sphereMeasure, Measure.map_apply measurable_subtype_coe hs,
    Measure.toSphere_apply' _ (hs.preimage measurable_subtype_coe), he]
  simp [Space]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem volume_preimage_orthogonal {n : ℕ} (e : Space n ≃ₗᵢ[ℝ] Space n)
    (s : Set (Space n)) : volume (e ⁻¹' s) = volume s := by
  calc
    _ = (Measure.map e volume) s := (e.toHomeomorph.measurableEmbedding.map_apply _ _).symm
    _ = _ := congrArg (fun μ : Measure (Space n) => μ s) e.measurePreserving.map_eq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem orthogonal_preimage_cone {n : ℕ} (e : Space n ≃ₗᵢ[ℝ] Space n)
    (s : Set (Space n)) :
    Ioo (0 : ℝ) 1 • ((e ⁻¹' s) ∩ sphere (0 : Space n) 1) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • (s ∩ sphere (0 : Space n) 1)) := by
  ext x
  constructor
  · rintro ⟨r, hr, y, hy, rfl⟩
    refine ⟨r, hr, e y, ⟨hy.1, ?_⟩, ?_⟩
    · simpa only [mem_sphere, dist_zero_right, e.norm_map] using hy.2
    · simp only [map_smul]
  · rintro ⟨r, hr, y, hy, he⟩
    refine ⟨r, hr, e.symm y, ⟨?_, ?_⟩, ?_⟩
    · simpa only [mem_preimage, e.apply_symm_apply] using hy.1
    · simpa only [mem_sphere, dist_zero_right, e.symm.norm_map] using hy.2
    · apply e.injective
      simpa only [map_smul, e.apply_symm_apply] using he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurePreserving_sphere_orthogonal {n : ℕ}
    (e : Space n ≃ₗᵢ[ℝ] Space n) :
    MeasurePreserving e (OAI.Analysis.Fourier.Restriction.sphereMeasure n) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  refine ⟨e.continuous.measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply e.continuous.measurable hs,
    sphereMeasure_apply_cone (hs.preimage e.continuous.measurable),
    orthogonal_preimage_cone, volume_preimage_orthogonal, sphereMeasure_apply_cone hs]

end OAI.Analysis.Fourier.Radial
end
end WrapFile0128

noncomputable section WrapFile0178
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_polar_sphereMeasure {n : ℕ} (hn : 1 ≤ n)
    {F : Space n → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x) = ∫⁻ ω, ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (n - 1)) * F (t • ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
  let : NeZero n := ⟨by omega⟩
  let E := Space n
  let H := homeomorphUnitSphereProd E
  have h1 : (∫⁻ x, F x) = ∫⁻ x : ({(0 : E)}ᶜ : Set E), F x ∂volume.comap Subtype.val := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  have h2 : (∫⁻ x : ({(0 : E)}ᶜ : Set E), F x ∂volume.comap Subtype.val) =
      ∫⁻ z : sphere (0 : E) 1 × Ioi (0 : ℝ), F (z.2.1 • z.1.1)
        ∂(volume.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    have h := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
      H.measurableEmbedding (fun z ↦ F (H.symm z))
    simpa only [H, Homeomorph.symm_apply_apply, homeomorphUnitSphereProd_symm_apply_coe,
      E, Space, finrank_euclideanSpace, Fintype.card_fin] using h
  rw [h1, h2, lintegral_prod _ (by fun_prop)]
  have hinner (ω : sphere (0 : E) 1) :
      (∫⁻ t : Ioi (0 : ℝ), F (t.1 • ω.1) ∂Measure.volumeIoiPow (n - 1)) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (n - 1)) * F (t • ω.1) := by
    rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul]
    · exact lintegral_subtype_comap measurableSet_Ioi
        (fun t : ℝ ↦ ENNReal.ofReal (t ^ (n - 1)) * F (t • ω.1))
    · fun_prop
    · fun_prop
  simp_rw [hinner]
  rw [OAI.Analysis.Fourier.Restriction.sphereMeasure, lintegral_map]
  · fun_prop
  · exact measurable_subtype_coe

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0178

noncomputable section WrapFile1475
noncomputable section
open Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_of_holder_remainder
    (f : E → F) (L : E →L[ℝ] F) (x : E) {C α : ℝ} (hα : 0 < α)
    (hbound : ∀ᶠ y in 𝓝 x,
      ‖f y - f x - L (y - x)‖ ≤ C * ‖y - x‖ ^ (1 + α)) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_tendsto]
  have hmajor : ∀ᶠ y in 𝓝 x,
      ‖y - x‖⁻¹ * ‖f y - f x - L (y - x)‖ ≤ C * ‖y - x‖ ^ α := by
    filter_upwards [hbound] with y hy
    by_cases he : y = x
    · subst y
      simp [Real.zero_rpow hα.ne']
    · have hn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
      calc
        _ ≤ ‖y - x‖⁻¹ * (C * ‖y - x‖ ^ (1 + α)) :=
          mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hn.le)
        _ = C * ‖y - x‖ ^ α := by
          rw [Real.rpow_add hn, Real.rpow_one]
          field_simp
  have ht : Tendsto (fun y : E ↦ C * ‖y - x‖ ^ α) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y : E ↦ C * ‖y - x‖ ^ α) :=
      continuous_const.mul
        ((continuous_id.sub continuous_const).norm.rpow_const (fun _ ↦ Or.inr hα.le))
    simpa only [sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero] using hc.tendsto x
  exact squeeze_zero' (Filter.Eventually.of_forall (fun y ↦ mul_nonneg
    (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))) hmajor ht

end OAI.Analysis.PDE.Schauder
end
end WrapFile1475
