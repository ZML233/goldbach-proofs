import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part066
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part067
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part069
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part071
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part072
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part074

noncomputable section WrapFile1209
noncomputable section
open Set MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lp_coeFn_finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (u : ι → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))) :
    (⇑(∑ i ∈ s, u i)) =ᵐ[volume] fun x ↦ ∑ i ∈ s, u i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero E 2 volume
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (u i) (∑ j ∈ s, u j), ih] with x hx hy
    simpa only [Finset.sum_insert hi, Pi.add_apply, hy] using hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weak_negative_divergence_regular
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    (R : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (G : Fin (m + 1) → Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hG : ∀ i, WeakRegularity Ω k (G i))
    (hder : ∀ i, HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) R (G i)) :
    ∃ D : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
      WeakRegularity Ω k D ∧ WeakDivergenceEquation Ω R D := by
  let g : Fin (m + 1) → Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).compLp (G i)
  let D := -(∑ i, g i)
  have hgreg (i : Fin (m + 1)) : WeakRegularity Ω k (g i) :=
    (hG i).map (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hD : WeakRegularity Ω k D :=
    (OAI.Analysis.PDE.Weak.WeakRegularity.finset_sum Finset.univ g (fun i _ ↦ hgreg i)).neg
  have hproj : ∀ᵐ x ∂volume, ∀ i, g i x = G i x i := by
    apply ae_all_iff.mpr
    intro i
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLp (G i)
  have hDcoe : (D : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) =ᵐ[volume] fun x ↦ -∑ i, G i x i := by
    filter_upwards [Lp.coeFn_neg (∑ i, g i), lp_coeFn_finset_sum Finset.univ g, hproj]
      with x hx hy hz
    change D x = -(∑ i, g i) x at hx
    rw [hx, hy]
    simp only [hz]
  obtain ⟨-, he⟩ := weak_negative_divergence (Lp.memLp R) (fun i ↦ G i)
    (fun i ↦ Lp.memLp (G i)) hder
  refine ⟨D, hD, ?_⟩
  intro φ hφ hs hsub
  rw [he φ hφ hs hsub]
  apply integral_congr_ae
  filter_upwards [hDcoe] with x hx
  rw [hx]

end OAI.Analysis.PDE.Weak
end
end WrapFile1209

noncomputable section WrapFile1211
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiated_equation_regular
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hA : SmoothBounded A)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    (G : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (Gd : Fin (m + 1) → Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hG : ∀ i, HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) G (Gd i))
    (hGreg : WeakRegularity Ω k G) (hGdreg : ∀ i, WeakRegularity Ω k (Gd i))
    (f fd : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hfdreg : WeakRegularity Ω k fd) (j : Fin (m + 1))
    (hf : HasWeakDirectionalDerivativeOn volume Ω (Pi.single j 1) f fd)
    (hweak : WeakDivergenceEquation Ω (fun x ↦ A x (G x)) f) :
    ∃ F : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
      WeakRegularity Ω k F ∧ WeakDivergenceEquation Ω (fun x ↦ A x (Gd j x)) F := by
  let Aj := coordinateDerivative A j
  have hAj : SmoothBounded Aj := hA.coordPartial j
  obtain ⟨M, hM⟩ := hA.bound
  obtain ⟨D, hD⟩ := hAj.bound
  have hAji (i : Fin (m + 1)) : SmoothBounded (coordinateDerivative Aj i) := hAj.coordPartial i
  choose B hB using fun i ↦ (hAji i).bound
  let T := fieldMultiplierCLM (μ := volume) Aj hAj.1.continuous.aestronglyMeasurable (Eventually.of_forall hD)
  let Ti := fun i ↦ fieldMultiplierCLM (μ := volume) (coordinateDerivative Aj i)
    (hAji i).1.continuous.aestronglyMeasurable (Eventually.of_forall (hB i))
  let R := T G
  let Rd := fun i ↦ T (Gd i) + Ti i G
  have hRdreg (i : Fin (m + 1)) : WeakRegularity Ω k (Rd i) :=
    ((hGdreg i).operator_mul Aj hAj hD).add
      (hGreg.operator_mul (coordinateDerivative Aj i) (hAji i) (hB i))
  have hRcoe : (R : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) =ᵐ[volume] fun x ↦ Aj x (G x) :=
    fieldMultiplierCLM_ae Aj hAj.1.continuous.aestronglyMeasurable (Eventually.of_forall hD) G
  have hRder (i : Fin (m + 1)) :
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) R (Rd i) := by
    have hr := (hG i).operator_apply volume Aj (hAj.1.of_le (by simp)) G (Gd i)
    apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on volume hr
    · filter_upwards [hRcoe] with x hx
      exact fun _ ↦ hx.symm
    · filter_upwards [fieldMultiplierCLM_ae Aj hAj.1.continuous.aestronglyMeasurable
        (Eventually.of_forall hD) (Gd i),
        fieldMultiplierCLM_ae (coordinateDerivative Aj i) (hAji i).1.continuous.aestronglyMeasurable
          (Eventually.of_forall (hB i)) G, Lp.coeFn_add (T (Gd i)) (Ti i G)] with x hx hy hz
      intro _
      change Aj x (Gd i x) + fderiv ℝ Aj x (Pi.single i 1) (G x) = Rd i x
      rw [hz]
      change Aj x (Gd i x) + fderiv ℝ Aj x (Pi.single i 1) (G x) = T (Gd i) x + Ti i G x
      rw [hx, hy]
      rfl
  obtain ⟨divR, hdivreg, heR⟩ := weak_negative_divergence_regular R Rd hRdreg hRder
  have heW := hweak.differentiate_coefficient A (hA.1.of_le (by simp)) G (Gd j) (hG j) hf
  have heW' : WeakDivergenceEquation Ω (fun x ↦ A x (Gd j x) + R x) fd := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on heW (subset_refl _)
    · filter_upwards [hRcoe] with x hx
      intro _
      rw [hx]
      rfl
    · exact Eventually.of_forall fun _ _ ↦ rfl
  have hAG : MemLp (fun x ↦ A x (Gd j x)) 2 volume :=
    fieldMultiplier_memLp A hA.1.continuous.aestronglyMeasurable (Eventually.of_forall hM) (Gd j)
  have he := heW'.subtract_flux heR hAG (Lp.memLp R) (Lp.memLp fd) (Lp.memLp divR)
  refine ⟨fd - divR, hfdreg.sub hdivreg, ?_⟩
  intro φ hφ hs hsub
  rw [he φ hφ hs hsub]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub fd divR] with x hx
  rw [hx]
  rfl

end OAI.Analysis.PDE.Weak
end
end WrapFile1211

noncomputable section WrapFile1212
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem interior_regular_near_point
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : SmoothBounded A) {lam : ℝ} (hlam : 0 < lam) (k : ℕ)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))) (hf : WeakRegularity Ω k f)
    (he : WeakDivergenceEquation Ω (fun y ↦ A y (p.2 y)) f)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ Ω) :
    ∃ V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧
      H1Regularity V (k + 1) p := by
  induction k generalizing Ω p f with
  | zero =>
    obtain ⟨V, hV, hxV, hsub, hd⟩ := interior_H1_derivatives_near_point
      A (hA.1.of_le (by simp)) hlam hΩ hell p hp f he hx
    refine ⟨V, hV, hxV, hsub, ?_⟩
    intro i
    obtain ⟨q, hq, hdv, hdg⟩ := hd i
    exact ⟨q, hq, hdv, hdg, trivial⟩
  | succ k ih =>
    obtain ⟨U, hU, hxU, hUΩ, hreg⟩ := ih hΩ hell p hp f hf.pred he hx
    have hgradreg := OAI.Analysis.PDE.Weak.H1Regularity.gradient hreg
    choose Q hQ hQv hQg hQr using hreg
    have heU : WeakDivergenceEquation U (fun y ↦ A y (p.2 y)) f :=
      OAI.Analysis.PDE.Variational.weakEquation_congr_on he hUΩ (Eventually.of_forall fun _ _ ↦ rfl)
        (Eventually.of_forall fun _ _ ↦ rfl)
    have hnext (j : Fin (m + 1)) :
        ∃ W : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
          H1Regularity W (k + 1) (Q j) := by
      obtain ⟨fd, hfd, hfdreg⟩ := hf j
      obtain ⟨F, hF, heF⟩ := differentiated_equation_regular A hA p.2
        (fun i ↦ (Q i).2) hQg hgradreg.pred (fun i ↦ (hQr i).gradient)
        f fd (hfdreg.mono_domain hUΩ) j (hfd.mono volume hUΩ) heU
      exact ih hU (fun y hy z ↦ hell y (hUΩ hy) z) (Q j) (hQ j) F hF heF hxU
    choose W hW hxW hWU hWr using hnext
    let V := U ∩ ⋂ j, W j
    have hVU : V ⊆ U := inter_subset_left
    have hVW (j : Fin (m + 1)) : V ⊆ W j := fun y hy ↦ mem_iInter.mp hy.2 j
    refine ⟨V, hU.inter (isOpen_iInter_of_finite hW), ⟨hxU, mem_iInter.mpr hxW⟩,
      hVU.trans hUΩ, ?_⟩
    intro j
    exact ⟨Q j, hQ j, (hQv j).mono volume hVU, (hQg j).mono volume hVU,
      (hWr j).mono_domain (hVW j)⟩

end OAI.Analysis.PDE.Weak
end
end WrapFile1212

noncomputable section WrapFile1215
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smooth_interior_regular_near_point
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam) (k : ℕ)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ x ∂volume, x ∈ Ω → f x = g x)
    (he : WeakDivergenceEquation Ω (fun y ↦ A y (p.2 y)) f)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ Ω) :
    ∃ V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧
      H1Regularity V (k + 1) p := by
  obtain ⟨θ, U, hU, hxU, hUΩ, hθ, hθs, hθsub, hθrange, hθone⟩ :=
    exists_cutoff_with_open_plateau hΩ hx
  let B := ellipticExtension A θ lam
  have hB : SmoothBounded B := ellipticExtension_smoothBounded hA hθ hθs lam
  have hBe : ∀ y z, lam * ‖z‖ ^ 2 ≤ inner ℝ (B y z) z :=
    ellipticExtension_elliptic hθrange hθsub hell
  let gθ := fun y ↦ θ y * g y
  have hgθ : ContDiff ℝ ∞ gθ := hθ.mul hg
  have hsθ : HasCompactSupport gθ := hθs.mul_right
  let fθ : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) :=
    (hgθ.continuous.memLp_of_hasCompactSupport hsθ).toLp gθ
  have hfθ : WeakRegularity U k fθ := weakRegularity_of_smooth_compact hgθ hsθ U k
  have heB : WeakDivergenceEquation U (fun y ↦ B y (p.2 y)) fθ := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on he hUΩ
    · apply Eventually.of_forall
      intro y hy
      rw [show B y = A y from ellipticExtension_eq lam (hθone y hy)]
    · filter_upwards [hfg, (hgθ.continuous.memLp_of_hasCompactSupport hsθ).coeFn_toLp] with y hy hz
      intro hyU
      rw [hz, hy (hUΩ hyU)]
      change θ y * g y = g y
      rw [hθone y hyU, one_mul]
  obtain ⟨V, hV, hxV, hVU, hreg⟩ := interior_regular_near_point B hB hlam k hU
    (fun y _ z ↦ hBe y z) p hp fθ hfθ heB hxU
  exact ⟨V, hV, hxV, hVU.trans hUΩ, hreg⟩

end OAI.Analysis.PDE.Weak
end
end WrapFile1215

noncomputable section WrapFile1297
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weakRegularity_local_family_on
    {Ω V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hV : IsOpen V) {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ V)
    {k : ℕ} {u : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity (Ω ∩ V) k u) :
    ∃ (W K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m))
      (U : List (Fin (m + 1)) → Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))),
      IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧ IsCompact K ∧ K ⊆ V ∧
      (∀ᵐ y ∂volume, y ∈ W → U [] y = u y) ∧
      (∀ α, α.length ≤ k → ∀ᵐ y ∂volume, y ∉ K → U α y = 0) ∧
      (∀ α, α.length < k → ∀ i,
        HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) (U α) (U (i :: α))) := by
  obtain ⟨η, W, hW, hxW, hWV, hη, hηs, hηsub, _, hηone⟩ :=
    exists_cutoff_with_open_plateau hV hx
  let A : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ →L[ℝ] ℝ := fun y => η y • ContinuousLinearMap.id ℝ ℝ
  have hA : ContDiff ℝ ∞ A := hη.smul contDiff_const
  have hAs : HasCompactSupport A := hηs.smul_right
  have hAsub : tsupport A ⊆ tsupport η := tsupport_smul_subset_left η _
  obtain ⟨M, hM⟩ := (smoothBounded_of_hasCompactSupport hA hAs).bound
  let v := fieldMultiplierCLM (μ := volume) A hA.continuous.aestronglyMeasurable
    (Eventually.of_forall hM) u
  have hv : SupportedRegularityOn Ω (tsupport η) k v :=
    hu.compact_operator_mul_on A hA hAs hAsub (hAsub.trans hηsub) hM
  obtain ⟨U, hU, hUs, hUd⟩ := supportedRegularityOn_derivative_family hv
  refine ⟨W, tsupport η, U, hW, hxW, hWV, hηs, hηsub, ?_, hUs, hUd⟩
  rw [hU]
  filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
    (Eventually.of_forall hM) u] with y hy
  intro hyW
  rw [hy]
  change η y * u y = u y
  rw [hηone y hyW, one_mul]

end OAI.Analysis.PDE.Weak
end
end WrapFile1297

noncomputable section WrapFile1280
noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem local_halfspace_H2_near_point
    (k : Fin (m + 1)) (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam Λ D : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D)
    (hAM : ∀ x, ‖A x‖ ≤ Λ) (hDA : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < x k})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (hweak : WeakDivergenceEquation ({x | 0 < x k} ∩ U)
      (fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m) (hx₀ : x₀ ∈ U) :
    ∃ V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      (∀ j : Fin (m + 1), ∃ g : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
        HasWeakDirectionalDerivativeOn volume ({x | 0 < x k} ∩ V) (Pi.single j 1) p.2 g) ∧
      (∀ j : Fin (m + 1), j ≠ k → ∃ q : H1Pair m, q ∈ H1Zero {x | 0 < x k} ∧
        HasWeakDirectionalDerivativeOn volume ({x | 0 < x k} ∩ V) (Pi.single j 1) p.1 q.1 ∧
        HasWeakDirectionalDerivativeOn volume ({x | 0 < x k} ∩ V) (Pi.single j 1) p.2 q.2) := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  obtain ⟨η, hη, hηrange, hone, hzero⟩ := OAI.Analysis.PDE.Green.exists_smooth_cutoff_near_compact
    (isCompact_closedBall x₀ (r / 2)) (isOpen_ball : IsOpen (ball x₀ r))
    (closedBall_subset_ball (by linarith)) (k := ⊤)
  have hηsupp : tsupport η ⊆ ball x₀ r := by
    intro x hx
    by_contra hnot
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hzero x hnot)) hx
  have hs : HasCompactSupport η :=
    isCompact_of_isClosed_isBounded (isClosed_tsupport η) (isBounded_ball.subset hηsupp)
  have hηM : ∀ x, |η x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hηrange x).1]
    exact (hηrange x).2
  have hηone : ∀ x ∈ ball x₀ (r / 2), η x = 1 := fun x hx =>
    (hone x (ball_subset_closedBall hx)).eq_of_nhds
  obtain ⟨K, hK⟩ := (hasCompactSupport_cellGradient hs).exists_bound_of_continuous
    (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by simp)))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  obtain ⟨L, hL⟩ := (hs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((hη.of_le (by simp) : ContDiff ℝ 1 η).continuous_fderiv one_ne_zero)
  refine ⟨ball x₀ (r / 2), isOpen_ball, mem_ball_self (by positivity), (ball_subset_ball (by linarith)).trans hrU, ?_, ?_⟩
  · exact local_halfspace_gradient_weak_derivatives_on_plateau k A hA hlam hΛ hD hK0 hAM hDA hell
      p hp f hU hweak η hη hs (hηsupp.trans hrU) hηM hK hL isOpen_ball hηone ((ball_subset_ball (by linarith)).trans hrU)
  · intro j hj
    let ℓ : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ := ContinuousLinearMap.proj k
    obtain ⟨q, hq, hv, hg⟩ := local_halfspace_tangential_H1_derivative ℓ A (hA.of_le (by simp))
      hlam hΛ hD hK0 hAM hDA hell p hp f hU hweak η hη hs (hηsupp.trans hrU) hηM hK hL j
      (by simp [ℓ, Ne.symm hj])
    have he := OAI.Analysis.PDE.Variational.cutoffH1Pair_eq_on (ball x₀ (r / 2)) isOpen_ball η (hη.of_le (by simp)) hηM hK hηone p
    refine ⟨q, hq, ?_, ?_⟩
    · apply (hv.on).congr_on volume
      · filter_upwards [he] with x hx
        exact fun hxs => (hx hxs.2).1
      · exact Eventually.of_forall fun _ _ => rfl
    · apply (hg.on).congr_on volume
      · filter_upwards [he] with x hx
        exact fun hxs => (hx hxs.2).2
      · exact Eventually.of_forall fun _ _ => rfl

end OAI.Analysis.PDE.Weak
end
end WrapFile1280

noncomputable section WrapFile1289
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfspace_regular_near_point
    (k : Fin (m + 1)) (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : SmoothBounded A)
    (hinv : SmoothBounded (fun x => (realOperatorEntry (A x) k k)⁻¹))
    {lam Λ D : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D)
    (hAM : ∀ x, ‖A x‖ ≤ Λ) (hDA : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (N : ℕ) {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < x k})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hf : WeakRegularity ({x | 0 < x k} ∩ U) N f)
    (he : WeakDivergenceEquation ({x | 0 < x k} ∩ U) (fun x => A x (p.2 x)) f)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx₀ : x₀ ∈ U) :
    ∃ V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      WeakRegularity ({x | 0 < x k} ∩ V) (N + 1) p.2 := by
  let H : Set (OAI.Analysis.PDE.Variational.CellCoordinates m) := {x | 0 < x k}
  have hH : IsOpen H := isOpen_lt (continuous_const : Continuous fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m => (0 : ℝ)) (continuous_apply k)
  have hAm := fieldMultiplierCLM_ae (μ := volume) A hA.1.continuous.aestronglyMeasurable
    (Eventually.of_forall hAM)
  induction N generalizing U p f with
  | zero =>
    have hem := he.congr_ae (hAm p.2).symm Filter.EventuallyEq.rfl
    obtain ⟨V, hV, hxV, hVU, hder, _⟩ := local_halfspace_H2_near_point k A hA.1
      hlam hΛ hD hAM hDA hell p hp f hU hem x₀ hx₀
    refine ⟨V, hV, hxV, hVU, ?_⟩
    intro j
    obtain ⟨g, hg⟩ := hder j
    exact ⟨g, hg, trivial⟩
  | succ N ih =>
    obtain ⟨U₁, hU₁, hxU₁, hU₁U, hreg⟩ := ih hU p hp f hf.pred he hx₀
    have he₁ : WeakDivergenceEquation (H ∩ U₁) (fun x => A x (p.2 x)) f :=
      OAI.Analysis.PDE.Variational.weakEquation_congr_on he (inter_subset_inter_right H hU₁U)
        (Eventually.of_forall fun _ _ => rfl) (Eventually.of_forall fun _ _ => rfl)
    have hem := he₁.congr_ae (hAm p.2).symm Filter.EventuallyEq.rfl
    obtain ⟨U₂, hU₂, hxU₂, hU₂₁, _, htan⟩ := local_halfspace_H2_near_point k A hA.1
      hlam hΛ hD hAM hDA hell p hp f hU₁ hem x₀ hxU₁
    have h21 : H ∩ U₂ ⊆ H ∩ U₁ := inter_subset_inter_right H hU₂₁
    have h2U : H ∩ U₂ ⊆ H ∩ U := h21.trans (inter_subset_inter_right H hU₁U)
    have hchoices (j : Fin (m + 1)) : ∃ q : H1Pair m, q ∈ H1Zero H ∧
        (j ≠ k → HasWeakDirectionalDerivativeOn volume (H ∩ U₂) (Pi.single j 1) p.2 q.2) := by
      by_cases hj : j = k
      · exact ⟨p, hp, fun hn => False.elim (hn hj)⟩
      · obtain ⟨q, hq, _, hd⟩ := htan j hj
        exact ⟨q, hq, fun _ => hd⟩
    choose Q hQ hQg using hchoices
    have hbase : WeakRegularity (H ∩ U₁) (N + 1) p.2 := hreg
    choose Gd hGd hGreg using hreg
    have hGd₂ (j) := (hGd j).mono volume h21
    have hGreg₂ (j) := (hGreg j).mono_domain h21
    have he₂ : WeakDivergenceEquation (H ∩ U₂) (fun x => A x (p.2 x)) f :=
      OAI.Analysis.PDE.Variational.weakEquation_congr_on he h2U (Eventually.of_forall fun _ _ => rfl)
        (Eventually.of_forall fun _ _ => rfl)
    have hnext (j : Fin (m + 1)) : ∃ W : Set (OAI.Analysis.PDE.Variational.CellCoordinates m),
        IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U₂ ∧
          (j ≠ k → WeakRegularity (H ∩ W) (N + 1) (Q j).2) := by
      by_cases hj : j = k
      · exact ⟨U₂, hU₂, hxU₂, subset_rfl, fun hn => False.elim (hn hj)⟩
      obtain ⟨fd, hfd, hfdreg⟩ := hf j
      obtain ⟨F, hF, heF⟩ := differentiated_equation_regular A hA p.2 Gd hGd₂
        (hbase.pred.mono_domain h21) hGreg₂ f fd (hfdreg.mono_domain h2U) j
        (hfd.mono volume h2U) he₂
      have heq := OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.vector_unique (hH.inter hU₂)
        (Lp.memLp (Gd j)) (Lp.memLp (Q j).2) (hGd₂ j) (hQg j hj)
      have heQ : WeakDivergenceEquation (H ∩ U₂) (fun x => A x ((Q j).2 x)) F := by
        apply OAI.Analysis.PDE.Variational.weakEquation_congr_on heF (subset_refl _)
        · filter_upwards [heq] with x hx
          exact fun hxs => congrArg (A x) (hx hxs).symm
        · exact Eventually.of_forall fun _ _ => rfl
      obtain ⟨W, hW, hxW, hWU₂, hWr⟩ := ih hU₂ (Q j) (hQ j) F hF heQ hxU₂
      exact ⟨W, hW, hxW, hWU₂, fun _ => hWr⟩
    choose W hW hxW hWU₂ hWr using hnext
    let V := U₂ ∩ ⋂ j, W j
    have hVU₂ : V ⊆ U₂ := inter_subset_left
    have hVW (j : Fin (m + 1)) : V ⊆ W j := fun x hx => mem_iInter.mp hx.2 j
    have hV : IsOpen V := hU₂.inter (isOpen_iInter_of_finite hW)
    have hxV : x₀ ∈ V := ⟨hxU₂, mem_iInter.mpr hxW⟩
    have hV₂ : H ∩ V ⊆ H ∩ U₂ := inter_subset_inter_right H hVU₂
    have hVU : V ⊆ U := hVU₂.trans (hU₂₁.trans hU₁U)
    have hder (j) (hj : j ≠ k) := (hQg j hj).mono volume hV₂
    have hregular (j) (hj : j ≠ k) :=
      (hWr j hj).mono_domain (inter_subset_inter_right H (hVW j))
    have heV : WeakDivergenceEquation (H ∩ V) (fun x => A x (p.2 x)) f :=
      OAI.Analysis.PDE.Variational.weakEquation_congr_on he (inter_subset_inter_right H hVU)
        (Eventually.of_forall fun _ _ => rfl) (Eventually.of_forall fun _ _ => rfl)
    obtain ⟨gn, hgn, hgnreg⟩ := OAI.Analysis.PDE.Weak.H1Zero.normal_gradient_regular (hH.inter hV) hp k (N + 1)
      (fun i j x => realOperatorEntry (A x) i j)
      (fun i j => smoothBounded_realOperatorEntry hA i j) hinv hlam
      (fun i j x => (realOperatorEntry_norm_le (A x) i j).trans (hAM x))
      (fun i j l x => (realOperatorEntry_derivative_norm_le A (hA.1.of_le (by simp)) i j l x).trans (hDA x))
      (fun x => realOperatorEntry_diagonal_lower (A x) (hell x) k)
      (fun x => A x (p.2 x))
      (fieldMultiplier_memLp A hA.1.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2)
      (fun x i => realOperatorEntry_apply (A x) (p.2 x) i) f (Lp.memLp f) heV
      (fun j => (Q j).2) (fun j => Lp.memLp (Q j).2) hder
      ((hbase.mono_domain (hV₂.trans h21)).function)
      ((hf.mono_domain (inter_subset_inter_right H hVU)).function)
      (fun j hj => (hregular j hj).function)
    refine ⟨V, hV, hxV, hVU, ?_⟩
    intro j
    by_cases hj : j = k
    · subst j
      exact ⟨gn, hgn, hgnreg⟩
    · exact ⟨(Q j).2, hder j hj, hregular j hj⟩

end OAI.Analysis.PDE.Weak
end
end WrapFile1289

noncomputable section WrapFile1292
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfspace_smooth_regular_near_point
    (k : Fin (m + 1)) (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hK : IsCompact K)
    (A₀ : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hfixed : ∀ x ∉ K, A x = A₀)
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (N : ℕ) {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < x k})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hf : WeakRegularity ({x | 0 < x k} ∩ U) N f)
    (he : WeakDivergenceEquation ({x | 0 < x k} ∩ U) (fun x => A x (p.2 x)) f)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx₀ : x₀ ∈ U) :
    ∃ V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      WeakRegularity ({x | 0 < x k} ∩ V) (N + 1) p.2 ∧
      WeakRegularity ({x | 0 < x k} ∩ V) (N + 2) p.1 := by
  have hAb := smoothBounded_of_eq_const_off_compact hA hK A₀ hfixed
  obtain ⟨Λ, hΛ⟩ := hAb.bound
  obtain ⟨D, hD0, hD⟩ := exists_fderiv_bound_of_eq_const_off_compact hA hK A₀ hfixed
  have hi : SmoothBounded (fun x => (realOperatorEntry (A x) k k)⁻¹) :=
    smoothBounded_inv_of_eq_const_off_compact (contDiff_realOperatorEntry A hA k k)
      (fun x => ne_of_gt (hlam.trans_le (realOperatorEntry_diagonal_lower (A x) (hell x) k)))
      hK (realOperatorEntry A₀ k k) (fun x hx => by rw [hfixed x hx])
  obtain ⟨V, hV, hxV, hVU, hr⟩ := halfspace_regular_near_point k A hAb hi hlam
    ((norm_nonneg _).trans (hΛ 0)) hD0 hΛ hD hell N hU p hp f hf he hx₀
  exact ⟨V, hV, hxV, hVU, hr, OAI.Analysis.PDE.Weak.H1Zero.value_regular_of_gradient_regular hp hr⟩

end OAI.Analysis.PDE.Weak
end
end WrapFile1292

noncomputable section WrapFile1293
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfspace_local_smooth_regular_near_point
    (k : Fin (m + 1)) (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    (N : ℕ) {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (hell : ∀ x ∈ U, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < x k})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ x ∂volume, x ∈ {x | 0 < x k} ∩ U → f x = g x)
    (he : WeakDivergenceEquation ({x | 0 < x k} ∩ U) (fun x => A x (p.2 x)) f)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx₀ : x₀ ∈ U) :
    ∃ V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      WeakRegularity ({x | 0 < x k} ∩ V) (N + 1) p.2 ∧
      WeakRegularity ({x | 0 < x k} ∩ V) (N + 2) p.1 := by
  obtain ⟨θ, U₀, hU₀, hxU₀, hU₀U, hθ, hθs, hθsub, hθrange, hθone⟩ :=
    exists_cutoff_with_open_plateau hU hx₀
  let B := ellipticExtension A θ lam
  have hB : ContDiff ℝ ∞ B := (ellipticExtension_smoothBounded hA hθ hθs lam).1
  have hBe : ∀ y z, lam * ‖z‖ ^ 2 ≤ inner ℝ (B y z) z :=
    ellipticExtension_elliptic hθrange hθsub hell
  have hfixed : ∀ y ∉ tsupport θ, B y = lam • ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Variational.CellVectors m) := by
    intro y hy
    simp [B, ellipticExtension, image_eq_zero_of_notMem_tsupport hy]
  let gθ := fun y => θ y * g y
  have hgθ : ContDiff ℝ ∞ gθ := hθ.mul hg
  have hsθ : HasCompactSupport gθ := hθs.mul_right
  let fθ : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) :=
    (hgθ.continuous.memLp_of_hasCompactSupport hsθ).toLp gθ
  have hfθ : WeakRegularity ({x | 0 < x k} ∩ U₀) N fθ :=
    weakRegularity_of_smooth_compact hgθ hsθ _ N
  have heB : WeakDivergenceEquation ({x | 0 < x k} ∩ U₀) (fun y => B y (p.2 y)) fθ := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on he (inter_subset_inter_right _ hU₀U)
    · apply Eventually.of_forall
      intro y hy
      rw [show B y = A y from ellipticExtension_eq lam (hθone y hy.2)]
    · filter_upwards [hfg, (hgθ.continuous.memLp_of_hasCompactSupport hsθ).coeFn_toLp] with y hy hz
      intro hyU
      rw [hz, hy ⟨hyU.1, hU₀U hyU.2⟩]
      change θ y * g y = g y
      rw [hθone y hyU.2, one_mul]
  obtain ⟨V, hV, hxV, hVU₀, hr, hv⟩ := halfspace_smooth_regular_near_point k B hB hθs
    (lam • ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Variational.CellVectors m)) hfixed hlam hBe N hU₀ p hp fθ hfθ heB hxU₀
  exact ⟨V, hV, hxV, hVU₀.trans hU₀U, hr, hv⟩

end OAI.Analysis.PDE.Weak
end
end WrapFile1293

noncomputable section WrapFile1298
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfspace_smooth_derivative_family
    (k : Fin (m + 1)) (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    (N : ℕ) {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (hell : ∀ x ∈ U, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < x k})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ x ∂volume, x ∈ {x | 0 < x k} ∩ U → f x = g x)
    (he : WeakDivergenceEquation ({x | 0 < x k} ∩ U) (fun x => A x (p.2 x)) f)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx₀ : x₀ ∈ U) :
    ∃ (V K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m))
      (F : List (Fin (m + 1)) → Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ IsCompact K ∧ K ⊆ U ∧
      (∀ᵐ y ∂volume, y ∈ V → F [] y = p.1 y) ∧
      (∀ α, α.length ≤ N + 2 → ∀ᵐ y ∂volume, y ∉ K → F α y = 0) ∧
      (∀ α, α.length < N + 2 → ∀ i,
        HasWeakDirectionalDerivativeOn volume {x | 0 < x k} (Pi.single i 1) (F α) (F (i :: α))) := by
  obtain ⟨W, hW, hxW, hWU, _, hr⟩ := halfspace_local_smooth_regular_near_point
    k A hA hlam N hU hell p hp f g hg hfg he hx₀
  obtain ⟨V, K, F, hV, hxV, hVW, hK, hKW, hF, hs, hd⟩ :=
    weakRegularity_local_family_on hW hxW hr
  exact ⟨V, K, F, hV, hxV, hVW.trans hWU, hK, hKW.trans hWU, hF, hs, hd⟩

end OAI.Analysis.PDE.Weak
end
end WrapFile1298

noncomputable section WrapFile1299
open Set Filter MeasureTheory
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

open OAI.Analysis.PDE.Weak OAI.Analysis.PDE.Variational

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfspace_weak_solution_contDiff_representative
    {m : ℕ} (k : Fin (m + 1))
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    (q : ℕ) {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (hell : ∀x ∈ U, ∀z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : OAI.Analysis.PDE.Weak.H1Pair m) (hp : p ∈ OAI.Analysis.PDE.Weak.H1Zero {x | 0 < x k})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐx, x ∈ {x | 0 < x k} ∩ U → f x = g x)
    (he : OAI.Analysis.PDE.Weak.WeakDivergenceEquation ({x | 0 < x k} ∩ U) (fun x ↦ A x (p.2 x)) f)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx₀ : x₀ ∈ U) :
    ∃(V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ ContDiff ℝ q w ∧
      ∀ᵐx, x ∈ {x | 0 < x k} ∩ V → p.1 x = w x := by
  obtain ⟨V,K,F,hV,hxV,hVU,hK,_hKU,hFeq,hFs,hFd⟩ :=
    OAI.Analysis.PDE.Weak.halfspace_smooth_derivative_family k A hA hlam (m + q) hU hell p hp f g hg hfg he hx₀
  obtain ⟨w,hw,hweq⟩ := exists_contDiff_halfspace_representative_of_compact_L2_derivatives
    k (show m + 1 + q < m + q + 2 by omega) F hK hFs hFd
  refine ⟨V,w,hV,hxV,hVU,hw,?_⟩
  filter_upwards [hFeq,hweq] with x hxF hxw
  intro hx
  exact (hxF hx.2).symm.trans (hxw hx.1)

end OAI.Analysis.Normed.Function.Sobolev
end
end WrapFile1299

noncomputable section WrapFile1300
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfspace_weak_solution_classical_dirichlet
    (j : Fin (m + 1))
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    (q : ℕ) (hq : 2 ≤ q) {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (hell : ∀ x ∈ U, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < x j})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ x ∂volume, x ∈ {x | 0 < x j} ∩ U → f x = g x)
    (he : WeakDivergenceEquation ({x | 0 < x j} ∩ U) (fun x ↦ A x (p.2 x)) f)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx₀ : x₀ ∈ U) :
    ∃ (V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ ContDiff ℝ q w ∧
      (∀ᵐ x ∂volume, x ∈ {x | 0 < x j} ∩ V → p.1 x = w x) ∧
      (∀ᵐ x ∂volume, x ∈ {x | 0 < x j} ∩ V → p.2 x = OAI.Analysis.PDE.Variational.cellGradient w x) ∧
      (∀ x ∈ {x | 0 < x j} ∩ V,
        -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient w y)) x = g x) ∧
      (∀ x ∈ V, x j = 0 → w x = 0) := by
  obtain ⟨V, w, hV, hxV, hVU, hw, heq⟩ :=
    OAI.Analysis.Normed.Function.Sobolev.halfspace_weak_solution_contDiff_representative
      j A hA hlam q hU hell p hp f g hg hfg he hx₀
  have hpall : p ∈ H1Zero univ := by
    apply closure_mono (s := smoothH1Graph {x | 0 < x j}) (t := smoothH1Graph univ) _ hp
    rintro v ⟨u, hu, hs, _, rfl⟩
    exact ⟨u, hu, hs, subset_univ _, rfl⟩
  have hsub : {x | 0 < x j} ∩ V ⊆ {x | 0 < x j} ∩ U :=
    fun _ hx ↦ ⟨hx.1, hVU hx.2⟩
  have heV : WeakDivergenceEquation ({x | 0 < x j} ∩ V) (fun x ↦ A x (p.2 x)) f := by
    intro φ hφ hs hφV
    exact he φ hφ hs (hφV.trans hsub)
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by exact_mod_cast hq)
  obtain ⟨hgrad, hpde⟩ := classical_equation_of_H1_representative
    ((isOpen_lt (continuous_const : Continuous fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m => (0 : ℝ)) (continuous_apply j)).inter hV)
    A (hA.of_le (by simp)) p hpall f g hg.continuous
    (hfg.mono fun x hx hxs ↦ hx (hsub hxs)) heV w hw2 heq
  exact ⟨V, w, hV, hxV, hVU, hw, heq, hgrad, hpde,
    OAI.Analysis.PDE.Weak.H1Zero.halfspace_boundary_zero_on j hp hV hw.continuous.continuousOn heq⟩

end OAI.Analysis.PDE.Weak
end
end WrapFile1300

noncomputable section WrapFile1301
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_weak_solution_classical
    (k : Fin (m+1)) {U V Ω W : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hU : IsOpen U) (hV : IsOpen V) (hΩ : IsOpen Ω) (hW : IsOpen W)
    (hUb : Bornology.IsBounded U) (hVb : Bornology.IsBounded V)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ y ∈ U, P (G y) = y) (hGP : ∀ z ∈ V, G (P z) = z)
    (hflat : ∀ y ∈ U, G y ∈ Ω ↔ 0 < y k)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ z ∈ V, ∀ v, lam * ‖v‖^2 ≤ inner ℝ (A z v) v)
    (p : H1Pair m) (hp : p ∈ H1Zero (V ∩ Ω))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (he : WeakDivergenceEquation (W ∩ Ω) (fun z => A z (p.2 z)) g)
    (q : ℕ) (hq : 2 ≤ q) {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ U) (hxW : G x ∈ W) :
    ∃ (O : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
      IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧ ContDiff ℝ q u ∧
      (∀ᵐ y ∂volume, y ∈ {y | 0 < y k} ∩ O → p.1 (G y) = u y) ∧
      (∀ y ∈ O, y k = 0 → u y = 0) := by
  obtain ⟨T, hTv, hTg, hT0⟩ := exists_chartH1Pullback hU hV hUb hVb hG hP hGU hPV hPG hGP
  let p' := T p
  have hp' : p' ∈ H1Zero {y | 0 < y k} := by
    have hpt := hT0 (V ∩ Ω) inter_subset_left p hp
    apply closure_mono (s := smoothH1Graph (U ∩ G ⁻¹' (V ∩ Ω)))
      (t := smoothH1Graph {y | 0 < y k}) _ hpt
    rintro a ⟨v, hv, hvs, hvsub, rfl⟩
    refine ⟨v, hv, hvs, ?_, rfl⟩
    intro y hy
    have hh := hvsub hy
    exact (hflat y hh.1).mp hh.2.2
  have hgrad : ∀ᵐ y ∂volume, y ∈ U → p'.2 y = chartGradientMap G y (p.2 (G y)) := by
    filter_upwards [hTg p] with y hy
    intro hyU
    simpa only [indicator_of_mem hyU] using hy
  obtain ⟨Ue, w, lam', hUe, hxUe, hUeU, hw, hlam', hwe, hBe⟩ :=
    exists_chart_local_ellipticity hU hG hP hGU hPG A hlam hell hx
  let U₀ := Ue ∩ G ⁻¹' W
  let V₀ := V ∩ P ⁻¹' U₀
  have hU₀ : IsOpen U₀ := hUe.inter (hW.preimage hG.continuous)
  have hV₀ : IsOpen V₀ := hV.inter (hU₀.preimage hP.continuous)
  have hU₀U : U₀ ⊆ U := inter_subset_left.trans hUeU
  have hx₀ : x ∈ U₀ := ⟨hxUe, hxW⟩
  have hG₀ : MapsTo G U₀ V₀ := by
    intro y hy
    exact ⟨hGU (hU₀U hy), by simpa only [mem_preimage, hPG y (hU₀U hy)] using hy⟩
  have hP₀ : MapsTo P V₀ U₀ := fun _ hz => hz.2
  have hV₀W : V₀ ⊆ W := by
    intro z hz
    have hh : G (P z) ∈ W := hz.2.2
    simpa only [hGP z hz.1] using hh
  have he₀ : WeakDivergenceEquation (V₀ ∩ Ω) (fun z => A z (p.2 z)) g := by
    intro φ hφ hs hsub
    exact he φ hφ hs (hsub.trans (fun z hz => ⟨hV₀W hz.1, hz.2⟩))
  have htrans := chart_weakDivergenceEquation hU₀ hV₀ hΩ
    (hVb.subset inter_subset_left) hG hP hG₀ hP₀
    (fun y hy => hPG y (hU₀U hy)) (fun z hz => hGP z hz.1) A p p' g w
    (fun y hy => hwe y hy.1)
    (hgrad.mono (fun y hy hz => hy (hU₀U hz))) he₀
  have hdom : U₀ ∩ G ⁻¹' Ω = {y | 0 < y k} ∩ U₀ := by
    ext y
    exact ⟨fun hy => ⟨(hflat y (hU₀U hy.1)).mp hy.2, hy.1⟩,
      fun hy => ⟨hy.2, (hflat y (hU₀U hy.2)).mpr hy.1⟩⟩
  rw [hdom] at htrans
  obtain ⟨θ, U₁, hU₁, hxU₁, hU₁₀, hθ, hθs, _, _, hθone⟩ :=
    exists_cutoff_with_open_plateau hU₀ hx₀
  let g' := fun y => w y * g (G y)
  have hg' : ContDiff ℝ ∞ g' := hw.mul (hg.comp hG)
  have hfmem : MemLp (fun y => θ y * g' y) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) :=
    (hθ.mul hg').continuous.memLp_of_hasCompactSupport hθs.mul_right
  let f' := hfmem.toLp (fun y => θ y * g' y)
  have hfg : ∀ᵐ y ∂volume, y ∈ {y | 0 < y k} ∩ U₁ → f' y = g' y := by
    filter_upwards [hfmem.coeFn_toLp] with y hy
    intro hyU
    rw [hy, hθone y hyU.2, one_mul]
  have he' : WeakDivergenceEquation ({y | 0 < y k} ∩ U₁)
      (fun y => chartCoefficient A G P w y (p'.2 y)) f' := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on htrans (inter_subset_inter_right _ hU₁₀)
    · exact Eventually.of_forall (fun _ _ => rfl)
    · exact hfg
  obtain ⟨O, u, hO, hxO, hO₁, hu, hval, _, _, hzero⟩ :=
    halfspace_weak_solution_classical_dirichlet k (chartCoefficient A G P w)
      (contDiff_chartCoefficient hA hG hP hw) hlam' q hq hU₁
      (fun y hy => hBe y (hU₁₀ hy).1) p' hp' f' g' hg' hfg he' hxU₁
  refine ⟨O, u, hO, hxO, hO₁.trans (hU₁₀.trans hU₀U), hu, ?_, hzero⟩
  filter_upwards [hTv p, hval] with y hy hv
  intro hyO
  have hyU := hU₀U (hU₁₀ (hO₁ hyO.2))
  have hpv : p'.1 y = p.1 (G y) := by simpa only [indicator_of_mem hyU] using hy
  exact hpv.symm.trans (hv hyO)

end OAI.Analysis.PDE.Weak
end
end WrapFile1301

noncomputable section WrapFile1303
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem curved_boundary_weak_solution_classical
    (r : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hr : ContDiff ℝ ∞ r)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    {W : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hW : IsOpen W)
    (hell : ∀ z ∈ W, ∀ v, lam * ‖v‖^2 ≤ inner ℝ (A z v) v)
    (p : H1Pair m) (hp : p ∈ H1Zero {z | r z < 0})
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (he : WeakDivergenceEquation (W ∩ {z | r z < 0}) (fun z => A z (p.2 z)) g)
    (q : ℕ) (hq : 2 ≤ q) {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hx : x ∈ W) (hrx : r x = 0) (hreg : fderiv ℝ r x ≠ 0) :
    ∃ (O : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
      IsOpen O ∧ x ∈ O ∧ O ⊆ W ∧ ContDiff ℝ q u ∧
      (∀ᵐ z ∂volume, z ∈ {z | r z < 0} ∩ O → p.1 z = u z) ∧
      (∀ z ∈ O, r z = 0 → u z = 0) := by
  obtain ⟨k, U, V, G, P, hU, hV, hUb, hVb, h0U, hxV, hG, hP, hG0, hPx,
    hGU, hPV, hPG, hGP, hlevel⟩ := exists_smooth_boundary_chart r hr x hreg
  let U₀ := U ∩ G ⁻¹' W
  let V₀ := V ∩ W
  have hU₀ : IsOpen U₀ := hU.inter (hW.preimage hG.continuous)
  have hV₀ : IsOpen V₀ := hV.inter hW
  have hxV₀ : x ∈ V₀ := ⟨hxV, hx⟩
  have h0U₀ : (0 : OAI.Analysis.PDE.Variational.CellCoordinates m) ∈ U₀ := ⟨h0U, by simpa only [mem_preimage, hG0] using hx⟩
  have hG₀ : MapsTo G U₀ V₀ := fun _ hy => ⟨hGU hy.1, hy.2⟩
  have hP₀ : MapsTo P V₀ U₀ := by
    intro z hz
    exact ⟨hPV hz.1, by simpa only [mem_preimage, hGP z hz.1] using hz.2⟩
  have hflat : ∀ y ∈ U₀, G y ∈ {z | r z < 0} ↔ 0 < y k := by
    intro y hy
    have hh := hlevel y hy.1
    rw [hrx, sub_zero] at hh
    change r (G y) < 0 ↔ _
    rw [hh]
    exact neg_neg_iff_pos
  obtain ⟨η, W₀, hW₀, hxW₀, hW₀V₀, hη, hηs, hηsub, hηrange, hηone⟩ :=
    exists_cutoff_with_open_plateau hV₀ hxV₀
  have hηM : ∀ z, |η z| ≤ 1 := by
    intro z
    rw [abs_of_nonneg (hηrange z).1]
    exact (hηrange z).2
  obtain ⟨K, hK⟩ := (hasCompactSupport_cellGradient hηs).exists_bound_of_continuous
    (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by simp)))
  let p' := cutoffH1Pair η (hη.of_le (by simp)) hηM hK p
  have hp' : p' ∈ H1Zero (V₀ ∩ {z | r z < 0}) :=
    OAI.Analysis.PDE.Weak.H1Zero.cutoff hp η hη hηM hK (fun z hz => ⟨hηsub hz.1, hz.2⟩)
  have hp'eq := OAI.Analysis.PDE.Variational.cutoffH1Pair_eq_on W₀ hW₀ η (hη.of_le (by simp)) hηM hK hηone p
  have hΩ : IsOpen {z | r z < 0} := isOpen_lt hr.continuous continuous_const
  have he' : WeakDivergenceEquation (W₀ ∩ {z | r z < 0}) (fun z => A z (p'.2 z)) g := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on he
      (fun z (hz : z ∈ W₀ ∩ {z | r z < 0}) => ⟨(hW₀V₀ hz.1).2, hz.2⟩)
    · filter_upwards [hp'eq] with z hz
      intro hzW
      rw [(hz hzW.1).2]
    · exact Eventually.of_forall (fun _ _ => rfl)
  obtain ⟨O₀, u₀, hO₀, h0O₀, hO₀U₀, hu₀, heq₀, hzero₀⟩ :=
    chart_weak_solution_classical k hU₀ hV₀ hΩ hW₀
      (hUb.subset inter_subset_left) (hVb.subset inter_subset_left) hG hP hG₀ hP₀
      (fun y hy => hPG y hy.1) (fun z hz => hGP z hz.1) hflat A hA hlam
      (fun z hz => hell z hz.2) p' hp' g hg he' q hq h0U₀ (by rwa [hG0])
  let O := (V₀ ∩ P ⁻¹' O₀) ∩ W₀
  let u := u₀ ∘ P
  have hO : IsOpen O := (hV₀.inter (hO₀.preimage hP.continuous)).inter hW₀
  have hxO : x ∈ O := ⟨⟨hxV₀, by simpa only [mem_preimage, hPx] using h0O₀⟩, hxW₀⟩
  have hback := chart_quasiMeasurePreserving volume hV₀ hU₀ (hUb.subset inter_subset_left)
    hP.continuous (hG.of_le (by simp)) hP₀ hG₀ (fun z hz => hGP z hz.1) (fun y hy => hPG y hy.1)
  have heqback := (ae_restrict_iff' hV₀.measurableSet).mp (hback.ae heq₀)
  refine ⟨O, u, hO, hxO, fun z hz => hz.1.1.2, hu₀.comp (hP.of_le (by simp)), ?_, ?_⟩
  · filter_upwards [heqback, hp'eq] with z hz hz'
    intro hzO
    have hzV₀ : z ∈ V₀ := hzO.2.1.1
    have hpz : P z ∈ U₀ := hP₀ hzV₀
    have hpzk : 0 < (P z) k := (hflat (P z) hpz).mp (by simpa only [hGP z hzV₀.1] using hzO.1)
    have hh := hz hzV₀ ⟨hpzk, hzO.2.1.2⟩
    rw [hGP z hzV₀.1] at hh
    exact (hz' hzO.2.2).1.symm.trans hh
  · intro z hz hrz
    apply hzero₀ (P z) hz.1.2
    have hh := hlevel (P z) (hPV hz.1.1.1)
    rw [hGP z hz.1.1.1, hrx, hrz] at hh
    linarith

end OAI.Analysis.PDE.Weak
end
end WrapFile1303

noncomputable section WrapFile1309
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_weak_solution_boundary_representative
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b)
    (hL : ∀ i ∈ J, a i < b i)
    (r : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hr : ContDiff ℝ ∞ r)
    (hΩ : ∀ z x, r (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) < 0 → r x < 0)
    (k : Fin (m+1)) (hk : k ∉ J)
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove),
      ¬ r (k.insertNth (b k) y) < 0)
    (u : OAI.Analysis.PDE.Variational.PeriodicH10 a b {x | r x < 0} (OAI.Analysis.PDE.Variational.coordinatePeriodSet J (b-a)))
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ y ∂volume, r y < 0 → OAI.Analysis.PDE.Variational.periodicRepresentative J a b f y = g y)
    (hweak : WeakDivergenceEquation {x | r x < 0}
      (fun y => A y (OAI.Analysis.PDE.Variational.periodicRepresentative J a b u.val y)) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b f))
    {V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hV : IsOpen V) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ V, ∀ z, lam * ‖z‖^2 ≤ inner ℝ (A y z) z)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (htrans : closure {x | r x < 0} ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    (hcoeff : closure {x | r x < 0} ⊆ V)
    (q : ℕ) (hq : 2 ≤ q) :
    ∀ x ∈ closure {x | r x < 0} \ {x | r x < 0},
      ∃ (O : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
        IsOpen O ∧ x ∈ O ∧ ContDiff ℝ q v ∧
        (∀ᵐ y ∂volume, y ∈ {x | r x < 0} ∩ O →
          v y = OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.periodicValue a b {x | r x < 0} _ u) y) ∧
        (∀ y ∈ (closure {x | r x < 0} \ {x | r x < 0}) ∩ O, v y = 0) := by
  intro x hx
  have hzero (z : OAI.Analysis.PDE.Variational.CellCoordinates m) (hz : z ∈ closure {x | r x < 0} \ {x | r x < 0}) :
      r z = 0 := by
    have hcl : IsClosed {y : OAI.Analysis.PDE.Variational.CellCoordinates m | r y ≤ 0} :=
      isClosed_le hr.continuous (continuous_const : Continuous fun _ => (0 : ℝ))
    have hsub : {x : OAI.Analysis.PDE.Variational.CellCoordinates m | r x < 0} ⊆
        {y : OAI.Analysis.PDE.Variational.CellCoordinates m | r y ≤ 0} :=
      fun y hy => show y ∈ {y | r y ≤ 0} from le_of_lt (show r y < 0 from hy)
    have hle : r z ≤ 0 := closure_minimal hsub hcl hz.1
    have hge : 0 ≤ r z := le_of_not_gt hz.2
    linarith
  obtain ⟨U, p, F, hU, hxU, hp, he, hpe⟩ :=
    OAI.Analysis.PDE.Variational.periodicRepresentative_boundary_H1_equation J a b hab hL {x | r x < 0} hΩ k hk hface
      u A f hweak x (htrans hx.1)
  have he' : WeakDivergenceEquation ((U ∩ V) ∩ {x | r x < 0}) (fun y => A y (p.2 y)) g := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on he
      (fun y (hy : y ∈ (U ∩ V) ∩ {x | r x < 0}) => ⟨hy.2, hy.1.1⟩)
    · exact Eventually.of_forall (fun _ _ => rfl)
    · filter_upwards [hpe, hfg] with y hy hf
      intro hyU
      exact (hf hyU.2).symm.trans (hy hyU.1.1).2.2.symm
  obtain ⟨O, v, hO, hxO, hOU, hv, hve, hvzero⟩ :=
    curved_boundary_weak_solution_classical r hr A hA hlam (hU.inter hV)
      (fun y hy => hell y hy.2) p hp g hg he' q hq
      ⟨hxU, hcoeff hx.1⟩ (hzero x hx) (hreg x (hzero x hx))
  refine ⟨O, v, hO, hxO, hv, ?_, ?_⟩
  · filter_upwards [hve, hpe] with y hy hpv
    intro hyO
    exact (hy hyO).symm.trans (hpv (hOU hyO.2).1).1
  · intro y hy
    exact hvzero y hy.2 (hzero y hy.1)

end OAI.Analysis.PDE.Weak
end
end WrapFile1309

noncomputable section WrapFile1208
noncomputable section
open Set MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def supportedDerivativeChoice (K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (k : ℕ)
    (u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))) (i : Fin (m + 1)) :
    Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) := by
  classical
  exact if h : SupportedRegularity K (k + 1) u then Classical.choose (h.2 i) else 0

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem supportedDerivativeChoice_spec {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : SupportedRegularity K (k + 1) u) (i : Fin (m + 1)) :
    HasWeakDirectionalDerivativeOn volume univ (Pi.single i 1) u (supportedDerivativeChoice K k u i) ∧
      SupportedRegularity K k (supportedDerivativeChoice K k u i) := by
  unfold supportedDerivativeChoice
  rw [dite_eq_left hu]
  exact Classical.choose_spec (hu.2 i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def weakDerivativeWord (K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (k : ℕ)
    (u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))) :
    List (Fin (m + 1)) → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))
  | [] => u
  | i :: α => supportedDerivativeChoice K (k - (α.length + 1)) (weakDerivativeWord K k u α) i

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weakDerivativeWord_regular {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : SupportedRegularity K k u) (α : List (Fin (m + 1))) (hα : α.length ≤ k) :
    SupportedRegularity K (k - α.length) (weakDerivativeWord K k u α) := by
  induction α with
  | nil => simpa only [weakDerivativeWord, List.length_nil, Nat.sub_zero] using hu
  | cons i α ih =>
    have hlt : α.length < k := hα
    have ht : α.length ≤ k := hlt.le
    have heq : k - α.length = k - (α.length + 1) + 1 := by omega
    have hr := ih ht
    rw [heq] at hr
    exact (supportedDerivativeChoice_spec hr i).2

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem supportedRegularity_derivative_family {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))} (hu : SupportedRegularity K k u) :
    ∃ U : List (Fin (m + 1)) → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)), U [] = u ∧
      (∀ α, α.length ≤ k → ∀ᵐ x ∂volume, x ∉ K → U α x = 0) ∧
      (∀ α, α.length < k → ∀ i,
        HasWeakDirectionalDerivative volume (Pi.single i 1) (U α) (U (i :: α))) := by
  refine ⟨weakDerivativeWord K k u, rfl, ?_, ?_⟩
  · intro α hα
    exact (weakDerivativeWord_regular hu α hα).support
  · intro α hα i
    have hr := weakDerivativeWord_regular hu α hα.le
    have heq : k - α.length = k - (α.length + 1) + 1 := by omega
    rw [heq] at hr
    have hd := (supportedDerivativeChoice_spec hr i).1
    intro φ hφ hs
    exact hd φ hφ hs (subset_univ _)

end OAI.Analysis.PDE.Weak
end
end WrapFile1208

noncomputable section WrapFile1216
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weakRegularity_local_family
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ Ω)
    {k : ℕ} {u : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u) :
    ∃ (V K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m))
      (U : List (Fin (m + 1)) → Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))),
      IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ IsCompact K ∧ K ⊆ Ω ∧
      (∀ᵐ y ∂volume, y ∈ V → U [] y = u y) ∧
      (∀ α, α.length ≤ k → ∀ᵐ y ∂volume, y ∉ K → U α y = 0) ∧
      (∀ α, α.length < k → ∀ i,
        HasWeakDirectionalDerivative volume (Pi.single i 1) (U α) (U (i :: α))) := by
  obtain ⟨η, V, hV, hxV, hVΩ, hη, hηs, hηsub, hηrange, hηone⟩ :=
    exists_cutoff_with_open_plateau hΩ hx
  let A : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ →L[ℝ] ℝ := fun y ↦ η y • ContinuousLinearMap.id ℝ ℝ
  have hA : ContDiff ℝ ∞ A := hη.smul contDiff_const
  have hAs : HasCompactSupport A := hηs.smul_right
  have hAsub : tsupport A ⊆ tsupport η := tsupport_smul_subset_left η _
  obtain ⟨M, hM⟩ := (smoothBounded_of_hasCompactSupport hA hAs).bound
  let v := fieldMultiplierCLM (μ := volume) A hA.continuous.aestronglyMeasurable
    (Eventually.of_forall hM) u
  have hv : SupportedRegularity (tsupport η) k v :=
    hu.compact_operator_mul A hA hAs hAsub (hAsub.trans hηsub) hM
  obtain ⟨U, hU, hUs, hUd⟩ := supportedRegularity_derivative_family hv
  refine ⟨V, tsupport η, U, hV, hxV, hVΩ, hηs, hηsub, ?_, hUs, hUd⟩
  rw [hU]
  filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
    (Eventually.of_forall hM) u] with y hy
  intro hyV
  rw [hy]
  change η y * u y = u y
  rw [hηone y hyV, one_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smooth_elliptic_local_derivative_family
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam) (k : ℕ)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ x ∂volume, x ∈ Ω → f x = g x)
    (he : WeakDivergenceEquation Ω (fun y ↦ A y (p.2 y)) f)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ Ω) :
    ∃ (V K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m))
      (U : List (Fin (m + 1)) → Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))),
      IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ IsCompact K ∧ K ⊆ Ω ∧
      (∀ᵐ y ∂volume, y ∈ V → U [] y = p.1 y) ∧
      (∀ α, α.length ≤ k → ∀ᵐ y ∂volume, y ∉ K → U α y = 0) ∧
      (∀ α, α.length < k → ∀ i,
        HasWeakDirectionalDerivative volume (Pi.single i 1) (U α) (U (i :: α))) := by
  obtain ⟨W, hW, hxW, hWΩ, hreg⟩ := smooth_interior_regular_near_point
    A hA hlam k hΩ hell p hp f g hg hfg he hx
  obtain ⟨V, K, U, hV, hxV, hVW, hK, hKW, hU, hUs, hUd⟩ :=
    weakRegularity_local_family hW hxW hreg.value.pred
  exact ⟨V, K, U, hV, hxV, hVW.trans hWΩ, hK, hKW.trans hWΩ, hU, hUs, hUd⟩

end OAI.Analysis.PDE.Weak
end
end WrapFile1216

noncomputable section WrapFile1217
open Set MeasureTheory Filter
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smooth_elliptic_contDiff_local_representative {m : ℕ} (q : ℕ)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ x ∂volume, x ∈ Ω → f x = g x)
    (he : WeakDivergenceEquation Ω (fun y ↦ A y (p.2 y)) f)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ Ω) :
    ∃ (V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ContDiff ℝ q u ∧
      (∀ᵐ y ∂volume, y ∈ V → p.1 y = u y) := by
  obtain ⟨V, K, U, hV, hxV, hVΩ, hK, _hKΩ, hU, hUs, hUd⟩ :=
    smooth_elliptic_local_derivative_family A hA hlam (m + q + 2)
      hΩ hell p hp f g hg hfg he hx
  obtain ⟨u, hu, hueq⟩ := OAI.Analysis.Normed.Function.Sobolev.exists_contDiff_pi_representative_of_compact_L2_derivatives
    (show 0 < m + 1 by omega) (show (m + 1) + q < m + q + 2 by omega) U hK hUs hUd
  refine ⟨V, u, hV, hxV, hVΩ, hu, ?_⟩
  filter_upwards [hU, hueq] with y hy hyeq
  intro hyV
  exact (hy hyV).symm.trans hyeq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smooth_elliptic_C2_local_representative {m : ℕ}
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ x ∂volume, x ∈ Ω → f x = g x)
    (he : WeakDivergenceEquation Ω (fun y ↦ A y (p.2 y)) f)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ Ω) :
    ∃ (V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ContDiff ℝ 2 u ∧
      (∀ᵐ y ∂volume, y ∈ V → p.1 y = u y) :=
  smooth_elliptic_contDiff_local_representative 2 A hA hlam hΩ hell p hp f g hg hfg he hx

end OAI.Analysis.PDE.Weak
end
end WrapFile1217

noncomputable section WrapFile1221
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smooth_classical_representative_of_weak_solution
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ x ∂volume, x ∈ Ω → f x = g x)
    (he : WeakDivergenceEquation Ω (fun y ↦ A y (p.2 y)) f) :
    ∃ u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ ∞ u Ω ∧
      (∀ᵐ y ∂volume, y ∈ Ω → u y = p.1 y) ∧
      (∀ x ∈ Ω, -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient u y)) x = g x) := by
  have hlocal (q : ℕ) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (hx : x ∈ Ω) :=
    smooth_elliptic_contDiff_local_representative q A hA hlam hΩ hell p hp f g hg hfg he hx
  obtain ⟨u, hu, hue⟩ := exists_smoothOn_representative hΩ p.1 hlocal
  refine ⟨u, hu, hue, ?_⟩
  intro x hx
  obtain ⟨V, v, hV, hxV, hVΩ, hv, hfv⟩ := hlocal 2 x hx
  have hfgV : ∀ᵐ y ∂volume, y ∈ V → f y = g y :=
    hfg.mono fun y hy hys ↦ hy (hVΩ hys)
  have heV : WeakDivergenceEquation V (fun y ↦ A y (p.2 y)) f :=
    OAI.Analysis.PDE.Variational.weakEquation_congr_on he hVΩ (Eventually.of_forall fun _ _ ↦ rfl)
      (Eventually.of_forall fun _ _ ↦ rfl)
  have hvPDE := classical_equation_of_H1_representative hV A (hA.of_le (by simp))
    p hp f g hg.continuous hfgV heV v hv hfv
  have heq : EqOn u v V := by
    apply continuous_eqOn_of_local_ae hV (hu.continuousOn.mono hVΩ) hv.continuous.continuousOn
    filter_upwards [hue, hfv] with y hy hz
    intro hys
    exact (hy (hVΩ hys)).trans (hz hys)
  have hevent : u =ᶠ[𝓝 x] v := Filter.eventuallyEq_of_mem (hV.mem_nhds hxV) heq
  rw [classical_elliptic_operator_congr A hevent]
  exact hvPDE.2 x hxV

end OAI.Analysis.PDE.Weak
end
end WrapFile1221

noncomputable section WrapFile1222
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smooth_classical_representative_of_local_weak_solution
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (w g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hlocal : ∀ x ∈ Ω, ∃ (U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (p : H1Pair m)
      (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))),
      IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ p ∈ H1Zero univ ∧
      (∀ᵐ y ∂volume, y ∈ U → p.1 y = w y) ∧
      (∀ᵐ y ∂volume, y ∈ U → f y = g y) ∧
      WeakDivergenceEquation U (fun y ↦ A y (p.2 y)) f) :
    ∃ u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ ∞ u Ω ∧
      (∀ᵐ y ∂volume, y ∈ Ω → u y = w y) ∧
      (∀ x ∈ Ω, -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient u y)) x = g x) := by
  have hreps (q : ℕ) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (hx : x ∈ Ω) :
      ∃ (V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
        IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ContDiff ℝ q v ∧
          (∀ᵐ y ∂volume, y ∈ V → w y = v y) := by
    obtain ⟨U, p, f, hU, hxU, hUΩ, hp, hpw, hfg, he⟩ := hlocal x hx
    obtain ⟨V, v, hV, hxV, hVU, hv, hpv⟩ := smooth_elliptic_contDiff_local_representative
      q A hA hlam hU (fun y hy z ↦ hell y (hUΩ hy) z) p hp f g hg hfg he hxU
    refine ⟨V, v, hV, hxV, hVU.trans hUΩ, hv, ?_⟩
    filter_upwards [hpw, hpv] with y hy hz
    intro hys
    exact (hy (hVU hys)).symm.trans (hz hys)
  obtain ⟨u, hu, hue⟩ := exists_smoothOn_representative hΩ w hreps
  refine ⟨u, hu, hue, ?_⟩
  intro x hx
  obtain ⟨U, p, f, hU, hxU, hUΩ, hp, hpw, hfg, he⟩ := hlocal x hx
  obtain ⟨V, v, hV, hxV, hVU, hv, hpv⟩ := smooth_elliptic_contDiff_local_representative
    2 A hA hlam hU (fun y hy z ↦ hell y (hUΩ hy) z) p hp f g hg hfg he hxU
  have hfgV : ∀ᵐ y ∂volume, y ∈ V → f y = g y :=
    hfg.mono fun y hy hys ↦ hy (hVU hys)
  have heV : WeakDivergenceEquation V (fun y ↦ A y (p.2 y)) f :=
    OAI.Analysis.PDE.Variational.weakEquation_congr_on he hVU (Eventually.of_forall fun _ _ ↦ rfl)
      (Eventually.of_forall fun _ _ ↦ rfl)
  have hvPDE := classical_equation_of_H1_representative hV A (hA.of_le (by simp))
    p hp f g hg.continuous hfgV heV v hv hpv
  have heq : EqOn u v V := by
    apply continuous_eqOn_of_local_ae hV
      (hu.continuousOn.mono (hVU.trans hUΩ)) hv.continuous.continuousOn
    filter_upwards [hue, hpw, hpv] with y hy hz ht
    intro hys
    exact (hy (hUΩ (hVU hys))).trans ((hz (hVU hys)).symm.trans (ht hys))
  have hevent : u =ᶠ[𝓝 x] v := Filter.eventuallyEq_of_mem (hV.mem_nhds hxV) heq
  rw [classical_elliptic_operator_congr A hevent]
  exact hvPDE.2 x hxV

end OAI.Analysis.PDE.Weak
end
end WrapFile1222

noncomputable section WrapFile1230
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_weak_solution_classical_representative
    (J : Finset (Fin (m + 1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b)
    (hL : ∀ i ∈ J, a i < b i) (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hopen : IsOpen Ω)
    (htrans : Ω ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    (hΩ : ∀ z x, x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b - a) z ∈ Ω → x ∈ Ω)
    (k : Fin (m + 1)) (hk : k ∉ J)
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (u : OAI.Analysis.PDE.Variational.PeriodicH10 a b Ω (OAI.Analysis.PDE.Variational.coordinatePeriodSet J (b - a)))
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hA : ContDiff ℝ ∞ A)
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (hweak : WeakDivergenceEquation Ω
      (fun y ↦ A y (OAI.Analysis.PDE.Variational.periodicRepresentative J a b u.val y)) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b f))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ y ∂volume, y ∈ Ω → OAI.Analysis.PDE.Variational.periodicRepresentative J a b f y = g y) :
    ∃ v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ ∞ v Ω ∧
      (∀ᵐ y ∂volume, y ∈ Ω → v y = OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.periodicValue a b Ω _ u) y) ∧
      (∀ x ∈ Ω, -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient v y)) x = g x) := by
  apply smooth_classical_representative_of_local_weak_solution A hA hlam hopen hell
    (OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.periodicValue a b Ω _ u)) g hg
  intro x hx
  obtain ⟨U, q, F, hU, hxU, hUΩ, hq, heq, hqe⟩ := OAI.Analysis.PDE.Variational.periodicRepresentative_local_H1_equation
    J a b hab hL Ω hopen htrans hΩ k hk hface u A f hweak x hx
  refine ⟨U, q, F, hU, hxU, hUΩ, hq, ?_, ?_, heq⟩
  · exact hqe.mono fun y hy hys ↦ (hy hys).1
  · filter_upwards [hqe, hfg] with y hy hz
    intro hys
    exact (hy hys).2.2.trans (hz (hUΩ hys))

end OAI.Analysis.PDE.Weak
end
end WrapFile1230

noncomputable section WrapFile1231
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coordinatePeriodShift_mem_of_backward_invariant
    (J : Finset (Fin (m + 1))) (L : OAI.Analysis.PDE.Variational.CellCoordinates m)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hΩ : ∀ z x, x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J L z ∈ Ω → x ∈ Ω) :
    ∀ z x, x ∈ Ω → x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J L z ∈ Ω := by
  intro z x hx
  apply hΩ (-z) (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J L z)
  simpa only [map_neg, add_neg_cancel_right] using hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_representative_translation
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    {u w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : ContinuousOn u Ω)
    (heq : ∀ᵐ x ∂volume, x ∈ Ω → u x = w x)
    (c : OAI.Analysis.PDE.Variational.CellCoordinates m) (hc : ∀ x ∈ Ω, x + c ∈ Ω)
    (hw : ∀ x, w (x + c) = w x) : ∀ x ∈ Ω, u (x + c) = u x := by
  have hu' : ContinuousOn (fun x ↦ u (x + c)) Ω :=
    hu.comp (continuous_id.add_const c).continuousOn hc
  apply continuous_eqOn_of_local_ae hΩ hu' hu
  have heq' := (measurePreserving_add_right (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) c).quasiMeasurePreserving.ae heq
  filter_upwards [heq, heq'] with x hx hy
  intro hxs
  rw [hy (hc x hxs), hx hxs, hw x]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_periodic_value_representative
    (J : Finset (Fin (m + 1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hL : ∀ i ∈ J, a i < b i)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hshift : ∀ z x, x ∈ Ω → x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b - a) z ∈ Ω)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContinuousOn u Ω)
    (heq : ∀ᵐ x ∂volume, x ∈ Ω → u x = OAI.Analysis.PDE.Variational.periodicRepresentative J a b f x) :
    ∀ (z : J → ℤ) x, x ∈ Ω → u (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b - a) z) = u x := by
  intro z
  exact continuous_representative_translation hΩ hu heq _ (hshift z)
    (OAI.Analysis.PDE.Variational.periodicRepresentative_periodic J a b hL f z)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_weak_solution_smooth_periodic
    (J : Finset (Fin (m + 1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b)
    (hL : ∀ i ∈ J, a i < b i) (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hopen : IsOpen Ω)
    (htrans : Ω ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    (hΩ : ∀ z x, x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b - a) z ∈ Ω → x ∈ Ω)
    (k : Fin (m + 1)) (hk : k ∉ J)
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (u : OAI.Analysis.PDE.Variational.PeriodicH10 a b Ω (OAI.Analysis.PDE.Variational.coordinatePeriodSet J (b - a)))
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hA : ContDiff ℝ ∞ A)
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (hweak : WeakDivergenceEquation Ω
      (fun y ↦ A y (OAI.Analysis.PDE.Variational.periodicRepresentative J a b u.val y)) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b f))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ y ∂volume, y ∈ Ω → OAI.Analysis.PDE.Variational.periodicRepresentative J a b f y = g y) :
    ∃ v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ ∞ v Ω ∧
      (∀ᵐ y ∂volume, y ∈ Ω → v y = OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.periodicValue a b Ω _ u) y) ∧
      (∀ x ∈ Ω, -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient v y)) x = g x) ∧
      (∀ (z : J → ℤ) x, x ∈ Ω → v (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b - a) z) = v x) := by
  obtain ⟨v, hv, heq, hpde⟩ := periodic_weak_solution_classical_representative
    J a b hab hL Ω hopen htrans hΩ k hk hface u A hA hlam hell f hweak g hg hfg
  refine ⟨v, hv, heq, hpde, ?_⟩
  exact continuous_periodic_value_representative J a b hL hopen
    (coordinatePeriodShift_mem_of_backward_invariant J (b - a) hΩ)
    (OAI.Analysis.PDE.Variational.periodicValue a b Ω _ u) v hv.continuousOn heq

end OAI.Analysis.PDE.Weak
end
end WrapFile1231

noncomputable section WrapFile1232
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_weak_solution_global_smooth_dirichlet
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b)
    (hL : ∀ i ∈ J, a i < b i) (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hopen : IsOpen Ω)
    (htrans : Ω ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    (hΩ : ∀ z x, x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (k : Fin (m+1)) (hk : k ∉ J)
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (u : OAI.Analysis.PDE.Variational.PeriodicH10 a b Ω (OAI.Analysis.PDE.Variational.coordinatePeriodSet J (b-a)))
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hA : ContDiff ℝ ∞ A)
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ z, lam*‖z‖^2 ≤ inner ℝ (A x z) z)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (hweak : WeakDivergenceEquation Ω
      (fun y ↦ A y (OAI.Analysis.PDE.Variational.periodicRepresentative J a b u.val y)) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b f))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ y, y ∈ Ω → OAI.Analysis.PDE.Variational.periodicRepresentative J a b f y = g y)
    (q : ℕ)
    (hbd : ∀ x ∈ closure Ω \ Ω, ∃ U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen U ∧ x ∈ U ∧
      ∃ v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ q v U ∧
        (∀ᵐ y, y ∈ Ω ∩ U → v y = OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.periodicValue a b Ω _ u) y) ∧
        (∀ y ∈ (closure Ω \ Ω) ∩ U, v y = 0)) :
    ∃ v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiff ℝ q v ∧
      (∀ (z : J → ℤ) x, v (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = v x) ∧
      (∀ᵐ y, y ∈ Ω → v y = OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.periodicValue a b Ω _ u) y) ∧
      (∀ x ∈ closure Ω \ Ω, v x = 0) ∧
      (∀ x ∈ Ω, -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient v y)) x = g x) := by
  obtain ⟨v,hv,hve,hvpde,hvper⟩ := periodic_weak_solution_smooth_periodic
    J a b hab hL Ω hopen htrans hΩ k hk hface u A hA hlam hell f hweak g hg hfg
  obtain ⟨w,hw,hwp,hwe,hwz,hwae⟩ := global_periodic_dirichlet_representative
    (OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a))
    (OAI.Analysis.PDE.Variational.finite_coordinatePeriodShift_norm J (b-a) (fun i hi ↦ sub_pos.mpr (hL i hi)))
    hopen (isCompact_Icc) hΩ (closed_domain_has_cell_representatives J a b hL htrans)
    q (OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.periodicValue a b Ω _ u)) v
    (hv.of_le (by simp)) hve hvper hbd
  refine ⟨w,hw,fun z x ↦ hwp x z,hwae,hwz,?_⟩
  intro x hx
  have he : w =ᶠ[𝓝 x] v := Filter.Eventually.mono (hopen.mem_nhds hx) fun y hy ↦ hwe hy
  rw [classical_elliptic_operator_congr A he]
  exact hvpde x hx

end OAI.Analysis.PDE.Weak
end
end WrapFile1232

noncomputable section WrapFile1310
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_global_periodic_classical_dirichlet_solution
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b)
    (hL : ∀ i ∈ J, a i < b i)
    (r : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hr : ContDiff ℝ ∞ r)
    (hΩ : ∀ z x, r (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) < 0 → r x < 0)
    (k : Fin (m+1)) (hk : k ∉ J)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hA : ContDiff ℝ ∞ A)
    (hAp : ∀ z x, A (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = A x)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ y, r y < 0 → OAI.Analysis.PDE.Variational.periodicRepresentative J a b f y = g y)
    {V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hV : IsOpen V) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ V, ∀ z, lam*‖z‖^2 ≤ inner ℝ (A x z) z)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (htrans : closure {x | r x < 0} ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    (hcoeff : closure {x | r x < 0} ⊆ V)
    (q : ℕ) (hq : 2 ≤ q) :
    ∃ u : OAI.Analysis.PDE.Variational.PeriodicH10 a b {x | r x < 0} (OAI.Analysis.PDE.Variational.coordinatePeriodSet J (b-a)),
      ∃ v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ,
        min lam 1*‖u‖ ≤ (2*(b k-a k))*‖f‖ ∧
        ContDiff ℝ q v ∧
        (∀ (z : J → ℤ) x, v (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = v x) ∧
        (∀ᵐ y, r y < 0 → v y = OAI.Analysis.PDE.Variational.periodicRepresentative J a b
          (OAI.Analysis.PDE.Variational.periodicValue a b {x | r x < 0} _ u) y) ∧
        (∀ x ∈ closure {y | r y < 0} \ {y | r y < 0}, v x = 0) ∧
        (∀ x, r x < 0 → -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient v y)) x = g x) := by
  have hopen : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have htrans' : {x | r x < 0} ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b := subset_closure.trans htrans
  have hell' : ∀ x ∈ {x | r x < 0}, ∀ z, lam*‖z‖^2 ≤ inner ℝ (A x z) z :=
    fun x hx ↦ hell x (hcoeff (subset_closure hx))
  have hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove),
      k.insertNth (b k) y ∉ {x | r x < 0} := by
    intro y _ hy
    have hlt := (htrans' hy k hk).2
    simp at hlt
  obtain ⟨u,hu,hue⟩ := exists_periodic_weak_solution_of_domain_ellipticity J a b hab hL
    {x | r x < 0} hopen htrans' hΩ k hface A hA.continuous hlam hell' hAp f
  have hbd := periodic_weak_solution_boundary_representative J a b hab hL r hr hΩ k hk
    hface u A hA f g hg hfg hu hV hlam hell hreg htrans hcoeff q hq
  obtain ⟨v,hv,hvp,hve,hvz,hvpde⟩ := periodic_weak_solution_global_smooth_dirichlet
    J a b hab hL {x | r x < 0} hopen htrans' hΩ k hk hface u A hA hlam hell' f hu g hg hfg q
    (fun x hx ↦ by
      obtain ⟨O,w,hO,hxO,hw,hwe,hwz⟩ := hbd x hx
      exact ⟨O,hO,hxO,w,hw.contDiffOn,hwe,hwz⟩)
  exact ⟨u,v,hue,hv,hvp,hve,hvz,hvpde⟩

end OAI.Analysis.PDE.Weak
end
end WrapFile1310

noncomputable section WrapFile1311
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_ae_eq_of_cell
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hL : ∀ i ∈ J, a i < b i)
    {f g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hfp : ∀ z x, f (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = f x)
    (hgp : ∀ z x, g (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = g x)
    (he : f =ᵐ[volume.restrict (Icc a b)] g) :
    ∀ᵐ x, x ∈ OAI.Analysis.PDE.Variational.transverseBox J a b → f x = g x := by
  have he' : ∀ᵐ x ∂volume, x ∈ Icc a b → f x = g x :=
    (ae_restrict_iff' measurableSet_Icc).mp he
  have hall : ∀ᵐ x ∂volume, ∀ z : J → ℤ,
      x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z ∈ Icc a b →
      f (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = g (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) := by
    apply ae_all_iff.mpr
    intro z
    exact (measurePreserving_add_right volume (OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z)).quasiMeasurePreserving.ae he'
  filter_upwards [hall] with x hx
  intro hxt
  obtain ⟨z,hz⟩ := OAI.Analysis.PDE.Variational.exists_translate_in_cell J a b hL x hxt
  simpa only [hfp,hgp] using hx z hz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicRepresentative_cellToL2_ae
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hL : ∀ i ∈ J, a i < b i)
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : Continuous g)
    (hgp : ∀ z x, g (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = g x) :
    ∀ᵐ x, x ∈ OAI.Analysis.PDE.Variational.transverseBox J a b →
      OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.cellToL2 a b g hg) x = g x := by
  apply periodic_ae_eq_of_cell J a b hL
    (OAI.Analysis.PDE.Variational.periodicRepresentative_periodic J a b hL _) hgp
  filter_upwards [OAI.Analysis.PDE.Variational.coordinateWrap_ae_eq_self J a b hL,
    (OAI.Analysis.PDE.Variational.memLp_continuous_cell a b hg).coeFn_toLp] with x hx hy
  simpa only [OAI.Analysis.PDE.Variational.periodicRepresentative,Function.comp_apply,hx,id_eq,OAI.Analysis.PDE.Variational.cellToL2] using hy

end OAI.Analysis.PDE.Weak
end
end WrapFile1311

noncomputable section WrapFile1312
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem closure_strict_sublevel_of_regular {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : E → ℝ) (hr : ContDiff ℝ 1 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :
    closure {x | r x < 0} = {x | r x ≤ 0} := by
  apply Subset.antisymm
  · exact closure_minimal (fun x (hx : r x < 0) ↦ hx.le) (isClosed_le hr.continuous continuous_const)
  · intro x hx
    by_cases hz : r x = 0
    · obtain ⟨v,hv⟩ := OAI.Analysis.PDE.Dirichlet.linear_form_exists_negative (fderiv ℝ r x) (hreg x hz)
      have hline : HasDerivAt (fun t : ℝ ↦ x+t • v) v 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
      have hslope : Tendsto (fun t : ℝ ↦ r (x+t • v)/t) (𝓝[>] 0)
          (𝓝 (fderiv ℝ r x v)) := by
        simpa only [hz, sub_zero, smul_eq_mul, div_eq_inv_mul] using
          ((hr.differentiable (by norm_num) x).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
      have hpoint : Tendsto (fun t : ℝ ↦ x+t • v) (𝓝[>] 0) (𝓝 x) := by
        simpa only [zero_smul, add_zero] using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      apply mem_closure_of_tendsto hpoint
      filter_upwards [hslope.eventually (eventually_lt_nhds hv),self_mem_nhdsWithin] with t ht htp
      simpa using (div_lt_iff₀ (show 0 < t from htp)).mp ht
    · exact subset_closure (lt_of_le_of_ne hx hz)

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_periodic_dirichlet_solution
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b)
    (hL : ∀ i ∈ J, a i < b i)
    (r : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hr : ContDiff ℝ ∞ r)
    (hΩ : ∀ z x, r (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) < 0 → r x < 0)
    (k : Fin (m+1)) (hk : k ∉ J)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hA : ContDiff ℝ ∞ A)
    (hAp : ∀ z x, A (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = A x)
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hgp : ∀ z x, g (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = g x)
    {V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hV : IsOpen V) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ V, ∀ z, lam*‖z‖^2 ≤ inner ℝ (A x z) z)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (htrans : {x | r x ≤ 0} ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    (hcoeff : {x | r x ≤ 0} ⊆ V)
    (q : ℕ) (hq : 2 ≤ q) :
    ∃ v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiff ℝ q v ∧
      (∀ (z : J → ℤ) x, v (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = v x) ∧
      (∀ x, r x = 0 → v x = 0) ∧
      (∀ x, r x < 0 → -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient v y)) x = g x) := by
  have hcl := closure_strict_sublevel_of_regular r (hr.of_le (by simp)) hreg
  have hfg : ∀ᵐ y, r y < 0 → OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.cellToL2 a b g hg.continuous) y = g y := by
    filter_upwards [periodicRepresentative_cellToL2_ae J a b hL g hg.continuous hgp] with y hy
    intro hyr
    apply hy
    intro i hi
    exact ⟨(htrans hyr.le i hi).1.le,(htrans hyr.le i hi).2.le⟩
  obtain ⟨u,v,_,hv,hvp,_,hvz,hve⟩ := exists_global_periodic_classical_dirichlet_solution
    J a b hab hL r hr hΩ k hk A hA hAp (OAI.Analysis.PDE.Variational.cellToL2 a b g hg.continuous) g hg hfg
    hV hlam hell hreg (by rwa [hcl]) (by rwa [hcl]) q hq
  refine ⟨v,hv,hvp,?_,hve⟩
  intro x hx
  apply hvz x
  rw [hcl]
  exact ⟨hx.le,by simp [hx]⟩

end OAI.Analysis.PDE.Weak
end
end WrapFile1312

noncomputable section WrapFile1696
open Set Module InnerProductSpace
open scoped ContDiff Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Variational OAI.Analysis.PDE.Weak OAI.Analysis.Calculus.Quaternion

variable {m n : ℕ} {P V ι κ : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype ι] [Fintype κ] [Nonempty κ]

omit [FiniteDimensional ℝ P] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_moore_dirichlet_solution_of_elliptic
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (c : Basis κ ℝ V) (d : Fin (m + 1) ≃ ι ⊕ κ)
    {C : Set V} (hC : IsCompact C)
    {r ψ g : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ ∞ ψ) (hψp : LatticePeriodic e lat ψ)
    (hg : ContDiff ℝ ∞ g) (hgp : LatticePeriodic e lat g)
    (hA : ContDiff ℝ ∞ (fun x ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)
      (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x))))
    {U : Set (CoordinateSpace n 4)} (hU : IsOpen U)
    (hDU : {x | r x ≤ 0} ⊆ U) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ U, ∀ z : CoordinateSpace n 4, lam * ‖z‖ ^ 2 ≤
      inner ℝ (Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)
        (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) z) z)
    (q : ℕ) (hq : 2 ≤ q) :
    ∃ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ q u ∧ LatticePeriodic e lat u ∧
      (∀ x, r x = 0 → u x = 0) ∧
      (∀ x, r x < 0 → mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u x = g x) := by
  let T := latticeCellEquiv e lat c d
  let L : OAI.Analysis.PDE.Variational.CellVectors m ≃L[ℝ] CoordinateSpace n 4 := (rawCellEuclidean m).symm.trans T
  have hLT : cellPhysicalEquiv L = T := by
    apply ContinuousLinearEquiv.ext
    funext x
    change T ((rawCellEuclidean m).symm (rawCellEuclidean m x)) = T x
    rw [ContinuousLinearEquiv.symm_apply_apply]
  let A := fun x ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)
    (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x))
  have hAp : LatticePeriodic e lat A :=
    ((hψp.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp mooreRealMatrix).comp
      (Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ))
  obtain ⟨R, hR, htrans⟩ := exists_latticeCell_transverse_bound e lat c d hC hbounded
  let a := latticeCellLower d R
  let b := latticeCellUpper d R
  let J := latticeCellIndices d
  have hlen : ∀ i ∈ J, (b - a) i = 1 := latticeCell_period_length d R
  have hrT : ∀ z x, r (T (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z)) = r (T x) :=
    hrp.comp_latticeCellEquiv c d (b-a) hlen
  have hAT : ∀ z x, rawCellCoefficient L A (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) =
      rawCellCoefficient L A x := by
    intro z x
    have ha := hAp.comp_latticeCellEquiv c d (b-a) hlen z x
    change L.symm.toContinuousLinearMap.comp
        ((A (cellPhysicalEquiv L (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z))).comp
          L.symm.toContinuousLinearMap.adjoint) =
      L.symm.toContinuousLinearMap.comp
        ((A (cellPhysicalEquiv L x)).comp L.symm.toContinuousLinearMap.adjoint)
    rw [hLT]
    exact congrArg (fun B : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 ↦ L.symm.toContinuousLinearMap.comp
      (B.comp L.symm.toContinuousLinearMap.adjoint)) ha
  have hgT : ∀ z x, -(g (T (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z))) = -(g (T x)) := by
    intro z x
    rw [hgp.comp_latticeCellEquiv c d (b-a) hlen]
  have hregT : ∀ x, (r ∘ T) x = 0 → fderiv ℝ (r ∘ T) x ≠ 0 := by
    intro x hx hz
    have hder : fderiv ℝ (r ∘ T) x = (fderiv ℝ r (T x)).comp T.toContinuousLinearMap := by
      rw [fderiv_comp x (hr.differentiable (by simp) _) T.differentiableAt, T.fderiv]
    apply hreg (T x) hx
    ext y
    have hy := congrArg (fun B : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ ↦ B (T.symm y)) hz
    rw [hder] at hy
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, zero_apply] using hy
  have hellT : ∀ x ∈ T ⁻¹' U, ∀ z : OAI.Analysis.PDE.Variational.CellVectors m,
      (lam / (‖L.toContinuousLinearMap‖ + 1)^2) * ‖z‖^2 ≤
        inner ℝ (rawCellCoefficient L A x z) z := by
    intro x hx z
    apply rawCellCoefficient_elliptic L A hlam.le
    simpa only [hLT] using hell (T x) hx
  have hlamT : 0 < lam / (‖L.toContinuousLinearMap‖ + 1)^2 := by positivity
  let k : Fin (m + 1) := d.symm (Sum.inr (Classical.choice (inferInstance : Nonempty κ)))
  have hk : k ∉ J := inr_not_mem_latticeCellIndices d _
  obtain ⟨v, hv, hvp, hvz, hve⟩ := OAI.Analysis.PDE.Weak.exists_smooth_periodic_dirichlet_solution J a b
    (latticeCellLower_le_upper d hR) (latticeCell_period_pos d R)
    (r ∘ T) (hr.comp T.contDiff) (fun z x hx ↦ by
      change r (T (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z)) < 0 at hx
      rwa [hrT z x] at hx)
    k hk (rawCellCoefficient L A) (contDiff_rawCellCoefficient L hA) hAT
    (fun x ↦ -(g (T x))) (hg.comp T.contDiff).neg hgT
    (hU.preimage T.continuous) hlamT hellT hregT htrans
    (fun x hx ↦ hDU hx) q hq
  refine ⟨v ∘ T.symm, hv.comp T.symm.contDiff,
    latticePeriodic_of_coordinate_periodic e lat c d (b-a) hlen hvp, ?_, ?_⟩
  · intro x hx
    apply hvz
    simpa only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using hx
  · intro x hx
    have hxT : (r ∘ T) (T.symm x) < 0 := by
      simpa only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using hx
    have he := hve (T.symm x) hxT
    simp only [ContinuousLinearEquiv.apply_symm_apply] at he
    have h := moore_linearization_of_rawCell_equation L (hψ.of_le (by simp))
      (hv.of_le (by exact_mod_cast hq)) he
    simpa only [hLT, ContinuousLinearEquiv.apply_symm_apply] using h

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1696

noncomputable section WrapFile1697
open Set Module InnerProductSpace
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  [Fintype ι]

omit [FiniteDimensional ℝ P] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_moore_dirichlet_solution
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {r ψ g : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ ∞ ψ) (hψp : LatticePeriodic e lat ψ)
    (hpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (hg : ContDiff ℝ ∞ g) (hgp : LatticePeriodic e lat g)
    (q : ℕ) (hq : 2 ≤ q) :
    ∃ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ q u ∧ LatticePeriodic e lat u ∧
      (∀ x, r x = 0 → u x = 0) ∧
      (∀ x, r x < 0 → mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u x = g x) := by
  classical
  let N := finrank ℝ V
  have hN : 0 < N := Module.finrank_pos (R := ℝ) (M := V)
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let c : Basis (Fin N) ℝ V := Module.finBasis ℝ V
  let m := Fintype.card ι + N - 1
  have hcard : Fintype.card (Fin (m + 1)) = Fintype.card (ι ⊕ Fin N) := by
    simp only [Fintype.card_fin, Fintype.card_sum]
    dsimp [m]
    omega
  let d : Fin (m + 1) ≃ ι ⊕ Fin N := Fintype.equivOfCardEq hcard
  obtain ⟨U, lam, hU, hDU, hlam, hell⟩ :=
    smooth_mooreCoefficient_elliptic_neighborhood hn e lat hC hr.continuous hrp hbounded
      hψ hψp hpos
  apply exists_smooth_moore_dirichlet_solution_of_elliptic e lat c d hC
    hr hrp hbounded hreg hψ hψp hg hgp (contDiff_smooth_mooreCoefficient hψ)
    hU hDU hlam ?_ q hq
  intro x hx z
  simpa only [real_inner_comm] using hell x hx z

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1697

noncomputable section WrapFile1924
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {Z X Y : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_implicit_family
    (Q : Z × X → Y) (z₀ : Z) (v₀ : X)
    (hQ : ContDiffAt ℝ ∞ Q (z₀,v₀)) (hzero : Q (z₀,v₀) = 0)
    (hder : ((fderiv ℝ Q (z₀,v₀)).comp (ContinuousLinearMap.inr ℝ Z X)).IsInvertible)
    {N : Set (Z × X)} (hN : N ∈ 𝓝 (z₀,v₀)) :
    ∃ v : Z → X, ContDiffAt ℝ ∞ v z₀ ∧ v z₀ = v₀ ∧
      ∀ᶠ z in 𝓝 z₀, (z,v z) ∈ N ∧ Q (z,v z) = 0 := by
  let v := hQ.implicitFunction (by simp) hder
  have hv : ContDiffAt ℝ ∞ v z₀ := hQ.contDiffAt_implicitFunction (by simp) hder
  have hv0 : v z₀ = v₀ := hQ.implicitFunction_apply_self (by simp) hder
  have hp : Tendsto (fun z => (z,v z)) (𝓝 z₀) (𝓝 (z₀,v₀)) := by
    simpa only [hv0,id_eq] using continuousAt_id.tendsto.prodMk_nhds hv.continuousAt.tendsto
  refine ⟨v,hv,hv0,?_⟩
  filter_upwards [hp hN,hQ.eventually_apply_implicitFunction (by simp) hder] with z hz he
  exact ⟨hz,he.trans hzero⟩

end OAI.Analysis.PDE.Schauder
end
end WrapFile1924
