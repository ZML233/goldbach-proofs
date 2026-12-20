import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part087
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part088
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part089
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part090
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part091

noncomputable section WrapFile1895
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private abbrev fourthPullHolderNorm (X F : Type*) [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ) : Norm (OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthPull1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthPull1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthPull2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthPull2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthPull3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthPull3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthPull4Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthPull4Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthPullMap1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthPullMap1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthPullMap2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthPullMap2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthPullMap3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthPullMap3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthPullMap4Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthPullMap4Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthPullMap4Norm {S : Set (EuclideanSpace ℝ I)} {α : ℝ} :
    Norm (OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α) := fourthPullHolderNorm _ _ α

omit [DecidableEq I] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_fourth_holder_of_chart_jets
    {S K : Set (EuclideanSpace ℝ I)} {α A L : ℝ} (hα : 0 ≤ α) (hA : 1 ≤ A) (hL : 0 ≤ L)
    {P : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hP : ContDiff ℝ 4 P) (hPK : MapsTo P S K)
    (hpl : ∀ x y : S, dist (P x) (P y) ≤ L*dist x y)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (J₂ : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (J₃ : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (J₄ : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (hJ : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ P x)
    (hJ₂ : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J₂ x = fderiv ℝ (fderiv ℝ P) x)
    (hJ₃ : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J₃ x = fderiv ℝ (fderiv ℝ (fderiv ℝ P)) x)
    (hJ₄ : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J₄ x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ P))) x)
    (hJn : ‖J‖ ≤ A) (hJ₂n : ‖J₂‖ ≤ A) (hJ₃n : ‖J₃‖ ≤ A) (hJ₄n : ‖J₄‖ ≤ A)
    (v : (EuclideanSpace ℝ I) → ℝ) (hv : ContDiff ℝ 4 v) {N M : ℝ} (hN : 0 ≤ N) (hM : 0 ≤ M)
    (hvb : OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn v K α N)
    (hvn : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ ≤ N)
    (hvh : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y‖ ≤ N*‖x-y‖^α)
    (hvfour : HasFourthHolderBound K α v M) :
    HasFourthHolderBound S α (fun y => v (P y))
      ((Fintype.card I : ℝ)^4*(15*((2*A)^4*(max 1 (L^α)*(N+M))))) := by
  let B := max 1 (L^α)
  have hB : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  let p : S → K := fun x => ⟨P x,hPK x.property⟩
  have hp : Continuous p := (hP.continuous.comp continuous_subtype_val).subtype_mk _
  obtain ⟨D',H',T',hD',hH',hT',hD'n,hH'n,hT'n⟩ :=
    exists_pulledback_jet_holders hα hL hN hN p hp hpl v (hv.of_le (by norm_num)) hvb hvn hvh
  obtain ⟨Q,hQ,hQn⟩ := hvfour
  obtain ⟨Q',hQ',hQ'n⟩ := OAI.Analysis.Normed.Function.Holder.exists_holder_lipschitz_pullback hα Q p hp hL hpl
  have hNlarge : B*N ≤ B*(N+M) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hM) hB
  have hMlarge : B*M ≤ B*(N+M) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hN) hB
  have hqval (x : S) : OAI.Analysis.Normed.Function.Holder.HolderMap.value Q' x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) (P x) := (hQ' x).trans (hQ (p x))
  have hqnorm : ‖Q'‖ ≤ B*(N+M) :=
    hQ'n.trans ((mul_le_mul_of_nonneg_left hQn hB).trans hMlarge)
  exact exists_composed_fourth_holder (EuclideanSpace.basisFun I ℝ) hα hv hP
    D' H' T' Q' J J₂ J₃ J₄ hD' hH' hT' hqval hJ hJ₂ hJ₃ hJ₄
    (mul_nonneg hB (add_nonneg hN hM)) hA
    (hD'n.trans hNlarge) (hH'n.trans hNlarge) (hT'n.trans hNlarge) hqnorm hJn hJ₂n hJ₃n hJ₄n

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1895

noncomputable section WrapFile1897
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseFourthScalar1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseFourthScalar1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseFourthScalar2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseFourthScalar2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseFourthScalar3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseFourthScalar3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseFourthScalar4Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseFourthScalar4Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseFourthMap1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseFourthMap1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseFourthMap2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseFourthMap2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseFourthMap3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseFourthMap3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseFourthMap4Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseFourthMap4Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance

omit [DecidableEq I] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_inverse_chart_fourth_holder {S : Set (EuclideanSpace ℝ I)} (hS : IsCompact S)
    {P : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hP : ContDiff ℝ 5 P) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ K : Set (EuclideanSpace ℝ I), MapsTo P S K → ∀ v u : (EuclideanSpace ℝ I) → ℝ, ContDiff ℝ 4 v →
      (∀ x ∈ S, (fun y => v (P y)) =ᶠ[𝓝 x] u) →
      ∀ N M : ℝ, 0 ≤ N → 0 ≤ M → OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn v K α N →
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ ≤ N) →
      (∀ x ∈ K, ∀ y ∈ K,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y‖ ≤
          N*‖x-y‖^α) →
      HasFourthHolderBound K α v M → HasFourthHolderBound S α u (C*(N+M)) := by
  obtain ⟨A,hA,J,J₂,J₃,J₄,hJ,hJ₂,hJ₃,hJ₄,hJn,hJ₂n,hJ₃n,hJ₄n⟩ :=
    exists_bounded_fourth_chart_jets hS hP hα hα1
  obtain ⟨L,hL,_,hLip⟩ := OAI.Analysis.PDE.Dirichlet.smooth_jet_compact_holder_bound P (hP.of_le (by norm_num))
    hS (by norm_num : (0 : ℝ) ≤ 1) le_rfl
  let B := max 1 (L^α)
  have hB : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  let C := (Fintype.card I : ℝ)^4*15*(2*A)^4*B+1
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro K hPK v u hv heq N M hN hM hvb hvn hvh hvfour
  have hpl (x y : S) : dist (P x) (P y) ≤ L*dist x y := by
    simpa only [Subtype.dist_eq,dist_eq_norm,Real.rpow_one] using hLip x x.property y y.property
  have hc := exists_fourth_holder_of_chart_jets hα hA hL.le (hP.of_le (by norm_num))
    hPK hpl J J₂ J₃ J₄ hJ hJ₂ hJ₃ hJ₄
    hJn hJ₂n hJ₃n hJ₄n
    v hv hN hM hvb hvn hvh hvfour
  have hc' : HasFourthHolderBound S α (fun y => v (P y)) (C*(N+M)) := hc.mono (by
    calc
      _ = (C-1)*(N+M) := by dsimp only [C]; ring
      _ ≤ C*(N+M) := mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hN hM))
  obtain ⟨U,hU,hUn⟩ := hc'
  refine ⟨U,?_,hUn⟩
  intro x
  exact (hU x).trans ((((heq x x.property).fderiv.fderiv).fderiv).fderiv_eq)

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1897

noncomputable section WrapFile1898
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

variable {I : Type*} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseSubFourth1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseSubFourth1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseSubFourth2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseSubFourth2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseSubFourth3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseSubFourth3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseSubFourth4Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseSubFourth4Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance

omit [DecidableEq I] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_inverse_subtracted_fourth_holder {S : Set (EuclideanSpace ℝ I)} (hS : IsCompact S)
    {P : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hP : ContDiff ℝ 5 P) (B₀ : (EuclideanSpace ℝ I) → ℝ) (hB₀ : ContDiff ℝ 5 B₀)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ K : Set (EuclideanSpace ℝ I), MapsTo P S K → ∀ v u : (EuclideanSpace ℝ I) → ℝ,
      ContDiff ℝ 4 v → ContDiff ℝ 4 u →
      (∀ x ∈ S, (fun y => v (P y)) =ᶠ[𝓝 x] (fun y => u y-B₀ y)) →
      ∀ N M : ℝ, 0 ≤ N → 0 ≤ M → OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn v K α N →
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ ≤ N) →
      (∀ x ∈ K, ∀ y ∈ K,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y‖ ≤
          N*‖x-y‖^α) →
      HasFourthHolderBound K α v M → HasFourthHolderBound S α u (C*(1+N+M)) := by
  obtain ⟨C₀,hC₀,hreturn⟩ := exists_inverse_chart_fourth_holder hS hP hα hα1
  obtain ⟨Q,hQ⟩ := exists_fixed_fourth_holder hS B₀ hB₀ hα hα1
  refine ⟨C₀+‖Q‖+1,by positivity,?_⟩
  intro K hPK v u hv hu heq N M hN hM hvb hvn hvh hvfour
  have hreturned := hreturn K hPK v (fun y => u y-B₀ y) hv heq N M hN hM hvb hvn hvh hvfour
  exact (restored_fourth_holder hu (hB₀.of_le (by norm_num)) hreturned Q hQ).mono
    (third_background_bound hC₀.le (norm_nonneg Q) hN hM le_rfl)

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1898

noncomputable section WrapFile1899
noncomputable section
open Set Filter Metric
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

variable {I : Type*} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthCover1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthCover1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthCover2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthCover2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthCover3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthCover3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance

omit [DecidableEq I] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_physical_fourth_return {P G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} {a : (EuclideanSpace ℝ I)}
    {r ℓ : (EuclideanSpace ℝ I) → ℝ} {c : ℝ} (hc : 0 < c) (hr : Continuous r)
    (hP : ContDiff ℝ 5 P) (hG : ContDiff ℝ 5 G) (hG0 : G 0 = a)
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : (EuclideanSpace ℝ I))] id)
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*ℓ z)
    (hra : r a = 0) (B₀ : (EuclideanSpace ℝ I) → ℝ) (hB₀ : ContDiff ℝ 5 B₀)
    {α δ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ : 0 < δ) :
    ∃ R > 0, ∃ C > 0, ∀ u : (EuclideanSpace ℝ I) → ℝ, ContDiff ℝ 4 u →
      ∀ N M : ℝ, 0 ≤ N → 0 ≤ M →
      OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn (fun z => u (G z)-B₀ (G z))
        (ball 0 δ ∩ {z | 0 ≤ ℓ z}) α N →
      (∀ z ∈ ball 0 δ ∩ {z | 0 ≤ ℓ z},
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)-B₀ (G y)))) z‖ ≤ N) →
      (∀ z ∈ ball 0 δ ∩ {z | 0 ≤ ℓ z}, ∀ w ∈ ball 0 δ ∩ {z | 0 ≤ ℓ z},
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)-B₀ (G y)))) z-
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)-B₀ (G y)))) w‖ ≤ N*‖z-w‖^α) →
      HasFourthHolderBound (ball 0 δ ∩ {z | 0 ≤ ℓ z}) α (fun z => u (G z)-B₀ (G z)) M →
      HasFourthHolderBound (closedBall a R ∩ {x | r x ≤ 0}) α u (C*(1+N+M)) := by
  obtain ⟨R,hR,V,hV,_,hRV,hleft,hmaps⟩ := exists_level_chart_coverage hc
    (hP.of_le (by norm_num)) (hG.of_le (by norm_num)) hG0 hinv hlevel hra hδ
  have hcompact : IsCompact (closedBall a R ∩ {x | r x ≤ 0}) :=
    (isCompact_closedBall a R).inter_right (isClosed_le hr continuous_const)
  obtain ⟨C,hC,hreturn⟩ := exists_inverse_subtracted_fourth_holder hcompact hP B₀ hB₀ hα hα1
  refine ⟨R,hR,C,hC,?_⟩
  intro u hu N M hN hM hb hn hh hf
  have heq (x) (hx : x ∈ closedBall a R ∩ {x | r x ≤ 0}) :
      (fun y => u (G (P y))-B₀ (G (P y))) =ᶠ[𝓝 x] (fun y => u y-B₀ y) := by
    filter_upwards [hV.mem_nhds (hRV hx.1)] with y hy
    rw [hleft y hy]
  exact hreturn _ hmaps _ u
    ((hu.sub (hB₀.of_le (by norm_num))).comp (hG.of_le (by norm_num)))
    hu heq N M hN hM hb hn hh hf

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1899

noncomputable section WrapFile0226
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRieszIndex_ofReal_le_two (n : ℕ) {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n (ENNReal.ofReal p) = OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n (p / (p - 1)) := by
  have hp0 : 0 < p := by linarith
  have hi : 1 / 2 ≤ p⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hp0 hp2
  have hpq : p.HolderConjugate (p / (p - 1)) := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hqi : (p / (p - 1))⁻¹ = 1 - p⁻¹ := by
    have H := (Real.holderConjugate_iff.mp hpq).2
    linarith
  unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le, abs_of_nonneg (by linarith), max_comm 0]
  rw [show (n : ℝ) / (p / (p - 1)) = (n : ℝ) * (1 - p⁻¹) by rw [div_eq_mul_inv, hqi]]
  congr 1
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_bochnerRiesz_le_two (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {p δ : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hδ : OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n (ENNReal.ofReal p) < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) (ENNReal.ofReal p) volume ∧
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hq2 : 2 ≤ p / (p - 1) := by
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  have hδq : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n (p / (p - 1)) < δ := by
    rwa [← bochnerRieszIndex_ofReal_le_two n hp hp2]
  have hδ0 : 0 < δ := lt_of_le_of_lt (le_max_left _ _) hδq
  obtain ⟨J, hJ, C, hC, hpartial⟩ := localSmoothing_brInteriorCycles_uniform hls hn hq2 hδq
  have hunit (f : SchwartzMap (Space n) ℂ) :
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
    apply eLpNorm_le_of_tendsto_pointwise volume
      (fun N ↦ (continuous_brInteriorCycles hδ0 (show 2 ≤ J + N by omega) f).aestronglyMeasurable)
      (continuous_bochnerRiesz_schwartz hδ0.le 1 f).aestronglyMeasurable
      (tendsto_brInteriorCycles hδ0 hJ f) (by linarith)
    intro N
    exact brInteriorCycles_dual_bound hδ0 (by omega) hp (hpartial N) f
  refine ⟨C, hC, ?_⟩
  intro R hR f
  have H := bochnerRiesz_uniform_radius_of_unit hunit hR f
  exact ⟨H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top), H⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_bochnerRiesz_strict_finite (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) {δ : ℝ}
    (hδ : OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n p < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ∧
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume := by
  by_cases hp2 : 2 ≤ p
  · exact localSmoothing_bochnerRiesz_strict_ge_two hls hn hp2 hpt hδ
  have he : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hpt
  have hpR : 1 < p.toReal := by
    by_contra h
    have H := ENNReal.ofReal_le_ofReal (le_of_not_gt h)
    rw [he, ENNReal.ofReal_one] at H
    exact (not_le_of_gt hp) H
  have hpR2 : p.toReal ≤ 2 := by
    have H := ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (le_of_not_ge hp2)
    simpa using H
  have hδR : OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n (ENNReal.ofReal p.toReal) < δ := by simpa only [he] using hδ
  simpa only [he] using localSmoothing_bochnerRiesz_le_two hls hn hpR hpR2 hδR

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0226

noncomputable section WrapFile0227
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRieszIndex_one {n : ℕ} (hn : 1 ≤ n) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n 1 = ((n : ℝ) - 1) / 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  norm_num [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex]
  rw [max_eq_left (by linarith)]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRieszIndex_top {n : ℕ} (hn : 1 ≤ n) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n ∞ = ((n : ℝ) - 1) / 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  norm_num [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex]
  rw [max_eq_left (by linarith)]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_bochnerRieszConjecture (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing) :
    OAI.Analysis.Fourier.BochnerRiesz.BochnerRieszConjecture := by
  intro n hn p hp δ hδ
  have hn1 : 1 ≤ n := by omega
  by_cases ht : p = ∞
  · subst p
    rw [bochnerRieszIndex_top hn1] at hδ
    obtain ⟨C, hC, h⟩ := bochnerRiesz_high_order_all_exponents hn1 hδ
    exact ⟨C, hC, fun R hR f => h ∞ (by simp) R hR f⟩
  by_cases h1 : p = 1
  · subst p
    rw [bochnerRieszIndex_one hn1] at hδ
    obtain ⟨C, hC, h⟩ := bochnerRiesz_high_order_all_exponents hn1 hδ
    exact ⟨C, hC, fun R hR f => h 1 le_rfl R hR f⟩
  exact OAI.Analysis.Fourier.BochnerRiesz.localSmoothing_bochnerRiesz_strict_finite hls hn
    (lt_of_le_of_ne hp (Ne.symm h1)) ht hδ

end OAI.Analysis.Fourier.Radial
end
end WrapFile0227

noncomputable section WrapFile0228
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_convolveKernel_sub_le {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} (hK : Continuous K) {B : ℝ}
    (hB : ∀ x, ‖K x‖ ≤ B) {f g : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g) {ε : ℝ} (hε : 0 ≤ ε)
    (he : eLpNorm (f - g) 1 volume ≤ ENNReal.ofReal ε) (x : Space n) :
    ‖OAI.Analysis.Fourier.SquareFunction.convolveKernel K f x - OAI.Analysis.Fourier.SquareFunction.convolveKernel K g x‖ ≤ ε * B := by
  have hBb : BddAbove (range fun x => ‖K x‖) :=
    ⟨B, by rintro _ ⟨y, rfl⟩; exact hB y⟩
  have hB0 : 0 ≤ B := (norm_nonneg (K 0)).trans (hB 0)
  have hei : (∫ y, ‖(f - g) y‖) ≤ ε := by
    rw [eLpNorm_one_eq_lintegral_enorm (hf.sub hg).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hf.sub hg)] at he
    exact (ENNReal.ofReal_le_ofReal_iff hε).mp he
  have hid : f = g + (f - g) := by ext y; simp
  have hsum := congrFun ((congrArg (OAI.Analysis.Fourier.SquareFunction.convolveKernel K) hid).trans
    (OAI.Analysis.Fourier.SquareFunction.convolveKernel_add hK hBb hg (hf.sub hg))) x
  rw [hsum, add_sub_cancel_left]
  exact (OAI.Analysis.Fourier.SquareFunction.norm_convolveKernel_le (hf.sub hg) hK hB x).trans
    (mul_le_mul_of_nonneg_right hei hB0)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem convolution_bound_of_schwartz_compact {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} (hK : Continuous K)
    (hKb : BddAbove (range fun x => ‖K x‖)) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hbound : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (OAI.Analysis.Fourier.SquareFunction.convolveKernel K g) p volume ≤ A * eLpNorm g p volume)
    {f : Space n → ℂ} (hfi : Integrable f) (hfp : MemLp f p volume)
    {R : ℝ} (hR : 0 ≤ R) (hs : ∀ x, R < ‖x‖ → f x = 0) :
    eLpNorm (OAI.Analysis.Fourier.SquareFunction.convolveKernel K f) p volume ≤ A * eLpNorm f p volume := by
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε (k) : 0 < ε k := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose g hgp hg1 using fun k =>
    exists_schwartz_compact_approx_two_norms hp hpt hfi.aestronglyMeasurable hfp hR hs (hε k)
  obtain ⟨B, hB⟩ := hKb
  have hB' (x) : ‖K x‖ ≤ B := hB (mem_range_self x)
  have hKb : BddAbove (range fun x => ‖K x‖) := ⟨B, hB⟩
  have hlim (x) : Tendsto (fun k => OAI.Analysis.Fourier.SquareFunction.convolveKernel K (g k) x) atTop
      (𝓝 (OAI.Analysis.Fourier.SquareFunction.convolveKernel K f x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun k => norm_nonneg _) _ (by simpa using hεlim.mul_const B)
    intro k
    rw [norm_sub_rev]
    exact norm_convolveKernel_sub_le hK hB' hfi (g k).integrable (hε k).le (hg1 k) x
  have hnorm (k) : eLpNorm (g k) p volume ≤ eLpNorm f p volume + ENNReal.ofReal (ε k) := by
    have hid : (g k : Space n → ℂ) = f - (f - (g k : Space n → ℂ)) := by ext x; simp
    rw [hid]
    exact (eLpNorm_sub_le hp).trans (add_le_add le_rfl (hgp k))
  have hb (k) : eLpNorm (OAI.Analysis.Fourier.SquareFunction.convolveKernel K (g k)) p volume ≤
      A * (eLpNorm f p volume + ENNReal.ofReal (ε k)) :=
    (hbound (g k)).trans (mul_le_mul' le_rfl (hnorm k))
  have hright : Tendsto (fun k => A * (eLpNorm f p volume + ENNReal.ofReal (ε k)))
      atTop (𝓝 (A * eLpNorm f p volume)) := by
    have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hεlim
    simpa using ENNReal.Tendsto.const_mul
      ((tendsto_const_nhds (x := eLpNorm f p volume)).add he) (Or.inr hA)
  calc
    _ ≤ atTop.liminf (fun k => eLpNorm (OAI.Analysis.Fourier.SquareFunction.convolveKernel K (g k)) p volume) :=
      Lp.eLpNorm_lim_le_liminf_eLpNorm
        (fun k => (OAI.Analysis.Fourier.SquareFunction.continuous_convolveKernel (g k).integrable hK hKb).aestronglyMeasurable)
        _ (OAI.Analysis.Fourier.SquareFunction.continuous_convolveKernel hfi hK hKb).aestronglyMeasurable
        (Eventually.of_forall hlim)
    _ ≤ atTop.liminf (fun k => A * (eLpNorm f p volume + ENNReal.ofReal (ε k))) :=
      liminf_le_liminf (Eventually.of_forall hb)
    _ = _ := hright.liminf_eq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem convolveKernel_bochnerRiesz_eq {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {f : Space n → ℂ} (hf : Integrable f) :
    OAI.Analysis.Fourier.SquareFunction.convolveKernel (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ) f = OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f := by
  rw [OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz_eq_frequencyHalfWave δ (by norm_num : (0 : ℝ) < 1)]
  funext x
  rw [OAI.Analysis.Fourier.BochnerRiesz.frequencyHalfWave_zero_eq_convolution
    (φ := fun ξ : Space n => (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ : ℂ))
    (Complex.continuous_ofReal.comp (OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol hδ.le 1))
    (OAI.Analysis.Fourier.Radial.hasCompactSupport_complex_bochnerRieszSymbol_unit hδ) (by norm_num) hf]
  simp only [inv_one, one_smul]
  rw [OAI.Analysis.Fourier.SquareFunction.convolveKernel_commuted]
  unfold OAI.Analysis.Fourier.WavePackets.complexConvolution OAI.Analysis.Fourier.Radial.bochnerRieszKernel
  congr 1
  funext y
  simp only [smul_eq_mul, mul_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bddAbove_norm_bochnerRieszKernel {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    BddAbove (range fun x : Space n => ‖OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ x‖) := by
  obtain ⟨C, hC, hb⟩ := OAI.Analysis.Fourier.Radial.bochnerRieszKernel_polynomial_decay hn hδ
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  apply (hb x).trans
  calc
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x])
        (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)) hC.le
    _ = C := mul_one _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_bochnerRiesz_compact_convolution (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {δ : ℝ} (hδ : OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n p < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Space n → ℂ, Integrable f → MemLp f p volume →
      ∀ R : ℝ, 0 ≤ R → (∀ x, R < ‖x‖ → f x = 0) →
      MemLp (fun x => ∫ y, OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y) * f y) p volume ∧
      eLpNorm (fun x => ∫ y, OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y) * f y) p volume ≤
        ENNReal.ofReal C * eLpNorm f p volume := by
  have hd : 0 < δ := lt_of_le_of_lt (le_max_right _ _) hδ
  obtain ⟨C, hC, hb⟩ := OAI.Analysis.Fourier.Radial.localSmoothing_bochnerRieszConjecture hls n hn p hp δ hδ
  refine ⟨C, hC, fun f hf hfp R hR hs => ?_⟩
  have he : (fun x => ∫ y, OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y) * f y) =
      OAI.Analysis.Fourier.SquareFunction.convolveKernel (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ) f := by
    funext x
    unfold OAI.Analysis.Fourier.SquareFunction.convolveKernel
    congr 1
    funext y
    simp only [smul_eq_mul, mul_comm]
  rw [he]
  have H := convolution_bound_of_schwartz_compact
    (OAI.Analysis.Fourier.Radial.continuous_bochnerRieszKernel hd) (bddAbove_norm_bochnerRieszKernel (by omega) hd)
    hp hpt ENNReal.ofReal_ne_top
    (fun g => by
      rw [convolveKernel_bochnerRiesz_eq hd g.integrable]
      exact (hb 1 (by norm_num) g).2) hf hfp hR hs
  exact ⟨H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfp), H⟩

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0228

noncomputable section WrapFile0229
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRiesz_farField_norm {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c D : ℝ, 0 < c ∧ 0 ≤ D ∧ ∀ R : ℝ, 0 ≤ R → ∀ f : Space n → ℂ,
      Measurable f → Integrable f → (∀ y, R < ‖y‖ → f y = 0) →
      ∀ p T : ℝ, 1 ≤ p → 2 ≤ T → 2 * R ≤ T → Real.pi / 2 ≤ T →
      ENNReal.ofReal c * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ENNReal.ofReal (2 * 3 ^ (((n : ℝ) + 2 * δ + 1) / 2) *
        T ^ (((n : ℝ) + 2 * δ + 1) / 2 - (n : ℝ) / p)) *
        eLpNorm (sphericalKernelConvolution (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ) f) (ENNReal.ofReal p) volume +
      ENNReal.ofReal (D * (1 + R ^ 2) / T * ∫ y, ‖f y‖) *
        OAI.Analysis.Fourier.Restriction.sphereMeasure n univ ^ (1 / p) := by
  obtain ⟨A, B, C, hC, hAB, hAs⟩ := OAI.Analysis.Fourier.Radial.bochnerRieszKernel_asymptotic hn hδ
  obtain ⟨M, hM⟩ := OAI.Analysis.Fourier.BochnerRiesz.bddAbove_norm_bochnerRieszKernel hn hδ
  have hKb (x : Space n) : ‖OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ x‖ ≤ M := hM (mem_range_self x)
  have hβ : 0 ≤ ((n : ℝ) + 2 * δ + 1) / 2 := by positivity
  obtain ⟨D, hD, H⟩ := twoRadius_fourier_norm_bound hn
    (OAI.Analysis.Fourier.Radial.continuous_bochnerRieszKernel hδ).measurable hKb
    (((n : ℝ) + 2 * δ + 1) / 2) A B C hβ hC hAs
  refine ⟨‖(A : ℂ) - Complex.I * (B : ℂ)‖, D,
    norm_pos_iff.mpr (outgoing_coefficient_ne_zero hAB), hD, ?_⟩
  intro R hR f hfm hfi hfs p T hp hT hRT hpi
  exact annular_inequality_normalize hn (by linarith) (by linarith)
    (((n : ℝ) + 2 * δ + 1) / 2) _ _ _ _ _ (H R hR f hfm hfi hfs p T hp hT hRT hpi)

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0229

noncomputable section WrapFile0231
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_compact_eq_restrict {n : ℕ} {f : Space n → ℂ} {R : ℝ}
    (hs : ∀ x, R < ‖x‖ → f x = 0) (p : ℝ≥0∞) :
    eLpNorm f p volume = eLpNorm f p (volume.restrict (closedBall 0 R)) := by
  have he : (closedBall (0 : Space n) R).indicator f = f := by
    funext x
    by_cases hx : x ∈ closedBall (0 : Space n) R
    · simp only [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hs x (by simpa only [mem_closedBall, dist_zero_right, not_le] using hx)]
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall.nullMeasurableSet, he]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_norm_le_compact_Lp {n : ℕ} {f : Space n → ℂ} {R p : ℝ}
    (hf : Integrable f) (hs : ∀ x, R < ‖x‖ → f x = 0) (hp : 1 ≤ p) :
    ENNReal.ofReal (∫ x, ‖f x‖) ≤ eLpNorm f (ENNReal.ofReal p) volume *
      volume (closedBall (0 : Space n) R) ^ (1 - 1 / p) := by
  have H := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (ENNReal.one_le_ofReal.mpr hp)
    (hf.aestronglyMeasurable.mono_measure
      (Measure.restrict_le_self (s := closedBall (0 : Space n) R)))
  rw [← eLpNorm_compact_eq_restrict hs 1,
    ← eLpNorm_compact_eq_restrict hs (ENNReal.ofReal p),
    Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofReal (by linarith),
    div_one, eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hf] at H
  exact H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_ball_volume_factor {n : ℕ} {R p : ℝ} (hR : 1 ≤ R) (hp : 1 ≤ p) :
    volume (closedBall (0 : Space n) R) ^ (1 - 1 / p) ≤
      ENNReal.ofReal (R ^ n) * volume (ball (0 : Space n) 1) ^ (1 - 1 / p) := by
  have hs : 0 ≤ 1 - 1 / p := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp
    simpa only [div_one] using sub_nonneg.mpr this
  rw [Measure.addHaar_closedBall volume _ (by linarith : 0 ≤ R)]
  simp only [Space, finrank_euclideanSpace_fin]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs]
  apply mul_le_mul' _ le_rfl
  calc
    _ ≤ ENNReal.ofReal (R ^ n) ^ (1 : ℝ) :=
      ENNReal.rpow_le_rpow_of_exponent_le
        (ENNReal.one_le_ofReal.mpr (one_le_pow₀ hR)) (sub_le_self _ (by positivity))
    _ = _ := ENNReal.rpow_one _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_norm_le_compact_Lp_polynomial {n : ℕ} {f : Space n → ℂ} {R p : ℝ}
    (hf : Integrable f) (hs : ∀ x, R < ‖x‖ → f x = 0) (hR : 1 ≤ R) (hp : 1 ≤ p) :
    ENNReal.ofReal (∫ x, ‖f x‖) ≤ ENNReal.ofReal (R ^ n) *
      volume (ball (0 : Space n) 1) ^ (1 - 1 / p) * eLpNorm f (ENNReal.ofReal p) volume := by
  calc
    _ ≤ eLpNorm f (ENNReal.ofReal p) volume * volume (closedBall (0 : Space n) R) ^ (1 - 1 / p) :=
      integral_norm_le_compact_Lp hf hs hp
    _ ≤ eLpNorm f (ENNReal.ofReal p) volume *
        (ENNReal.ofReal (R ^ n) * volume (ball (0 : Space n) 1) ^ (1 - 1 / p)) :=
      mul_le_mul' le_rfl (compact_ball_volume_factor hR hp)
    _ = _ := by ring

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0231

noncomputable section WrapFile0230
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def restrictionInputExponent (n : ℕ) : ℝ := 2 * (n : ℝ) / ((n : ℝ) + 1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem restrictionInputExponent_bounds {n : ℕ} (hn : 2 ≤ n) :
    1 < restrictionInputExponent n ∧ restrictionInputExponent n < 2 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold restrictionInputExponent
  constructor
  · apply (lt_div_iff₀ (by positivity)).mpr
    linarith
  · apply (div_lt_iff₀ (by positivity)).mpr
    linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem div_restrictionInputExponent {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) / restrictionInputExponent n = ((n : ℝ) + 1) / 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold restrictionInputExponent
  field_simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRieszIndex_restrictionInputExponent {n : ℕ} (hn : 2 ≤ n) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n (ENNReal.ofReal (restrictionInputExponent n)) = 0 := by
  have hp := restrictionInputExponent_bounds hn
  have hp0 : 0 < restrictionInputExponent n := by linarith
  have hi : 0 ≤ (restrictionInputExponent n)⁻¹ - 1 / 2 := by
    have : 1 / 2 < 1 / restrictionInputExponent n := by
      exact one_div_lt_one_div_of_lt hp0 hp.2
    simpa only [one_div] using sub_nonneg.mpr this.le
  unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le, abs_of_nonneg hi]
  have he : (n : ℝ) * ((restrictionInputExponent n)⁻¹ - 1 / 2) - 1 / 2 = 0 := by
    have H := div_restrictionInputExponent hn
    rw [div_eq_mul_inv] at H
    linarith
  rw [he, max_self]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRiesz_critical_farField (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c D B : ℝ, 0 < c ∧ 0 ≤ D ∧ 0 < B ∧ ∀ R : ℝ, 0 ≤ R → ∀ f : Space n → ℂ,
      Measurable f → Integrable f → MemLp f (ENNReal.ofReal (restrictionInputExponent n)) volume →
      (∀ y, R < ‖y‖ → f y = 0) → ∀ T : ℝ, 2 ≤ T → 2 * R ≤ T → Real.pi / 2 ≤ T →
      ENNReal.ofReal c * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal (restrictionInputExponent n))
        (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ENNReal.ofReal (B * T ^ δ) * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume +
      ENNReal.ofReal (D * (1 + R ^ 2) / T * ∫ y, ‖f y‖) *
        OAI.Analysis.Fourier.Restriction.sphereMeasure n univ ^ (1 / restrictionInputExponent n) := by
  have hp := restrictionInputExponent_bounds hn
  obtain ⟨c, D, hc, hD, H⟩ := bochnerRiesz_farField_norm (by omega : 1 ≤ n) hδ
  obtain ⟨B, hB, HB⟩ := OAI.Analysis.Fourier.BochnerRiesz.localSmoothing_bochnerRiesz_compact_convolution hls hn
    (ENNReal.one_le_ofReal.mpr hp.1.le) ENNReal.ofReal_ne_top
    (show OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n (ENNReal.ofReal (restrictionInputExponent n)) < δ by
      rw [bochnerRieszIndex_restrictionInputExponent hn]; exact hδ)
  refine ⟨c, D, 2 * 3 ^ (((n : ℝ) + 2 * δ + 1) / 2) * B, hc, hD, by positivity, ?_⟩
  intro R hR f hfm hfi hfp hfs T hT hRT hpi
  have he : ((n : ℝ) + 2 * δ + 1) / 2 - (n : ℝ) / restrictionInputExponent n = δ := by
    rw [div_restrictionInputExponent hn]
    ring
  have H := H R hR f hfm hfi hfs (restrictionInputExponent n) T hp.1.le hT hRT hpi
  rw [he] at H
  have HB := (HB f hfi hfp R hR hfs).2
  change eLpNorm (sphericalKernelConvolution (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ) f) _ _ ≤ _ at HB
  apply H.trans
  apply add_le_add _ le_rfl
  calc
    _ ≤ ENNReal.ofReal (2 * 3 ^ (((n : ℝ) + 2 * δ + 1) / 2) * T ^ δ) *
        (ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume) :=
      mul_le_mul' le_rfl HB
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0230

noncomputable section WrapFile0233
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem restriction_local_error_bound {n : ℕ} {f : Space n → ℂ} {R p D : ℝ}
    (hf : Integrable f) (hs : ∀ x, R < ‖x‖ → f x = 0)
    (hR : 1 ≤ R) (hp : 1 ≤ p) (hD : 0 ≤ D) (S : ℝ≥0∞) :
    ENNReal.ofReal (D * (1 + R ^ 2) / restrictionObservationRadius n R * ∫ y, ‖f y‖) * S ≤
      ENNReal.ofReal D * volume (ball (0 : Space n) 1) ^ (1 - 1 / p) * S *
        eLpNorm f (ENNReal.ofReal p) volume := by
  have hT : 0 < restrictionObservationRadius n R := by
    have := (restrictionObservationRadius_bounds n hR).1
    linarith
  have he : D * (1 + R ^ 2) / restrictionObservationRadius n R * R ^ n ≤ D := by
    calc
      _ = D * ((1 + R ^ 2) / restrictionObservationRadius n R * R ^ n) := by ring
      _ ≤ D * 1 := mul_le_mul_of_nonneg_left (restrictionObservationRadius_error n hR) hD
      _ = D := mul_one D
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ D * (1 + R ^ 2) / restrictionObservationRadius n R)]
  calc
    _ ≤ ENNReal.ofReal (D * (1 + R ^ 2) / restrictionObservationRadius n R) *
        (ENNReal.ofReal (R ^ n) * volume (ball (0 : Space n) 1) ^ (1 - 1 / p) *
          eLpNorm f (ENNReal.ofReal p) volume) * S := by
      gcongr
      exact integral_norm_le_compact_Lp_polynomial hf hs hR hp
    _ = (ENNReal.ofReal (D * (1 + R ^ 2) / restrictionObservationRadius n R) *
        ENNReal.ofReal (R ^ n)) *
        (volume (ball (0 : Space n) 1) ^ (1 - 1 / p) * S * eLpNorm f (ENNReal.ofReal p) volume) := by ring
    _ ≤ ENNReal.ofReal D *
        (volume (ball (0 : Space n) 1) ^ (1 - 1 / p) * S * eLpNorm f (ENNReal.ofReal p) volume) := by
      apply mul_le_mul' _ le_rfl
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal he
    _ = _ := by ring

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0233

noncomputable section WrapFile0234
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_local_restriction_critical (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : Space n → ℂ,
      Measurable f → Integrable f → MemLp f (ENNReal.ofReal (restrictionInputExponent n)) volume →
      (∀ x, R < ‖x‖ → f x = 0) →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal (restrictionInputExponent n)) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume := by
  let p := restrictionInputExponent n
  have hp : 1 < p := (restrictionInputExponent_bounds hn).1
  have hp0 : 0 < p := by linarith
  let δ := ε / ((n : ℝ) + 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδε : ((n : ℝ) + 2) * δ = ε := by
    dsimp [δ]
    field_simp
  obtain ⟨c, D, B, hc, hD, hB, H⟩ := bochnerRiesz_critical_farField hls hn hδ
  let A := ENNReal.ofReal (B * (2 + Real.pi) ^ δ)
  let S := OAI.Analysis.Fourier.Restriction.sphereMeasure n univ ^ (1 / p)
  let V := volume (ball (0 : Space n) 1) ^ (1 - 1 / p)
  let E := ENNReal.ofReal D * V * S
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hs0 : 0 ≤ 1 - 1 / p := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp.le
    simpa only [div_one] using sub_nonneg.mpr hh
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs0
    (measure_ball_lt_top : volume (ball (0 : Space n) 1) < ⊤).ne
  have hS : S ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (measure_lt_top (OAI.Analysis.Fourier.Restriction.sphereMeasure n) univ).ne
  have hE : E ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV) hS
  refine ⟨(ENNReal.ofReal c)⁻¹ * (A + E),
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc0)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hE⟩), ?_⟩
  intro R hR f hfm hfi hfp hfs
  have hR0 : 0 < R := by linarith
  obtain ⟨hT, hRT, hpi⟩ := restrictionObservationRadius_bounds n hR
  have H := H R hR0.le f hfm hfi hfp hfs (restrictionObservationRadius n R) hT hRT hpi
  have HE := restriction_local_error_bound hfi hfs hR hp.le hD S
  change _ ≤ E * eLpNorm f (ENNReal.ofReal p) volume at HE
  rw [restrictionObservationRadius_power n hR0 δ, hδε] at H
  have hmain : ENNReal.ofReal (B * ((2 + Real.pi) ^ δ * R ^ ε)) =
      A * ENNReal.ofReal (R ^ ε) := by
    dsimp [A]
    rw [← mul_assoc, ENNReal.ofReal_mul (by positivity)]
  rw [hmain] at H
  have HQ : 1 ≤ ENNReal.ofReal (R ^ ε) :=
    ENNReal.one_le_ofReal.mpr (Real.one_le_rpow hR hε.le)
  have HH : ENNReal.ofReal c *
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (A + E) * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal p) volume := by
    calc
      _ ≤ A * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal p) volume +
          E * eLpNorm f (ENNReal.ofReal p) volume := H.trans (add_le_add le_rfl HE)
      _ ≤ A * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal p) volume +
          (E * ENNReal.ofReal (R ^ ε)) * eLpNorm f (ENNReal.ofReal p) volume := by
        gcongr
        simpa only [mul_one] using mul_le_mul' (le_refl E) HQ
      _ = _ := by ring
  calc
    _ = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c *
        eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal c)⁻¹ * ((A + E) * ENNReal.ofReal (R ^ ε) *
        eLpNorm f (ENNReal.ofReal p) volume) := mul_le_mul' le_rfl HH
    _ = _ := by ring

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0234

noncomputable section WrapFile0235
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_local_restriction (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : Space n → ℂ,
      Measurable f → Integrable f → (∀ x, R < ‖x‖ → f x = 0) →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal (restrictionInputExponent n)) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume := by
  obtain ⟨C, hC, H⟩ := localSmoothing_local_restriction_critical hls hn hε
  refine ⟨C + 1, by finiteness, ?_⟩
  intro R hR f hfm hfi hfs
  by_cases hp : MemLp f (ENNReal.ofReal (restrictionInputExponent n)) volume
  · exact (H R hR f hfm hfi hp hfs).trans (by gcongr; exact le_self_add)
  · have he : eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume = ⊤ :=
      top_le_iff.mp (not_lt.mp hp)
    have hpos : 0 < R ^ ε := Real.rpow_pos_of_pos (by linarith) ε
    have hc0 : C + 1 ≠ 0 := by positivity
    rw [he, ENNReal.mul_top (mul_ne_zero hc0 (ENNReal.ofReal_pos.mpr hpos).ne')]
    exact le_top

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0235

noncomputable section WrapFile0236
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def restrictionModulate {n : ℕ} (v : Space n) (f : Space n → ℂ) (x : Space n) : ℂ :=
  Complex.exp (-Complex.I * ((inner ℝ x v : ℝ) : ℂ)) * f x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_restrictionModulate {n : ℕ} (v : Space n) (f : Space n → ℂ) (x : Space n) :
    ‖restrictionModulate v f x‖ = ‖f x‖ := by
  simp [restrictionModulate, Complex.norm_exp]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_restrictionModulate {n : ℕ} (v : Space n) {f : Space n → ℂ}
    (hf : Measurable f) : Measurable (restrictionModulate v f) := by
  unfold restrictionModulate
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_restrictionModulate {n : ℕ} (v : Space n) {f : Space n → ℂ}
    (hf : Integrable f) : Integrable (restrictionModulate v f) := by
  apply hf.norm.mono'
  · exact ((show Continuous (fun x : Space n ↦ Complex.exp (-Complex.I * ((inner ℝ x v : ℝ) : ℂ)))
      by fun_prop).aestronglyMeasurable).mul hf.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x ↦ (norm_restrictionModulate v f x).le

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_restrictionModulate {n : ℕ} (v : Space n) {f : Space n → ℂ}
    (hf : Measurable f) (p : ℝ≥0∞) :
    eLpNorm (restrictionModulate v f) p volume = eLpNorm f p volume := by
  exact eLpNorm_congr_norm_ae (measurable_restrictionModulate v hf).aestronglyMeasurable
    hf.aestronglyMeasurable (Filter.Eventually.of_forall (norm_restrictionModulate v f))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularFourier_restrictionModulate {n : ℕ} (v : Space n) (f : Space n → ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (restrictionModulate v f) ξ = OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (ξ + v) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier restrictionModulate
  apply integral_congr_ae
  filter_upwards [] with x
  rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_local_restriction_translated (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : Space n → ℂ,
      Measurable f → Integrable f → (∀ x, R < ‖x‖ → f x = 0) → ∀ v : Space n,
      eLpNorm (fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (ω + v)) (ENNReal.ofReal (restrictionInputExponent n))
        (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume := by
  obtain ⟨C, hC, H⟩ := localSmoothing_local_restriction hls hn hε
  refine ⟨C, hC, ?_⟩
  intro R hR f hfm hfi hfs v
  have HM := H R hR (restrictionModulate v f) (measurable_restrictionModulate v hfm)
    (integrable_restrictionModulate v hfi) (fun x hx ↦ by simp [restrictionModulate, hfs x hx])
  have he : OAI.Analysis.Fourier.LocalSmoothing.angularFourier (restrictionModulate v f) = fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (ω + v) :=
    funext (angularFourier_restrictionModulate v f)
  rwa [he, eLpNorm_restrictionModulate v hfm] at HM

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0236

noncomputable section WrapFile0237
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def translatedFrequencyBump {n : ℕ} (f : Space n → ℂ) (R : ℝ) (v : Space n) : Space n → ℂ :=
  restrictionModulate (-v) (fun x ↦ f (R⁻¹ • x))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularFourier_translatedFrequencyBump {n : ℕ} (f : Space n → ℂ) {R : ℝ}
    (hR : 0 < R) (v ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump f R v) ξ =
      (R ^ n : ℝ) • OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (R • (ξ - v)) := by
  rw [translatedFrequencyBump, angularFourier_restrictionModulate,
    OAI.Analysis.Fourier.BochnerRiesz.angularFourier_dilate f (inv_pos.mpr hR)]
  simp only [inv_pow, inv_inv, sub_eq_add_neg]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_translatedFrequencyBump {n : ℕ} (f : Space n → ℂ) (R : ℝ) (v x : Space n) :
    ‖translatedFrequencyBump f R v x‖ = ‖f (R⁻¹ • x)‖ := norm_restrictionModulate _ _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_translatedFrequencyBump {n : ℕ} {f : Space n → ℂ} (hf : Integrable f)
    {R : ℝ} (hR : 0 < R) (v : Space n) : Integrable (translatedFrequencyBump f R v) :=
  integrable_restrictionModulate _ (hf.comp_smul (inv_ne_zero hR.ne'))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem translatedFrequencyBump_weight_bound {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {R a : ℝ} (hR : 1 ≤ R) (ha : 0 ≤ a) (v : Space n) :
    Integrable (fun x ↦ ‖translatedFrequencyBump f R v x‖ * (1 + ‖x‖) ^ a) ∧
    (∫ x, ‖translatedFrequencyBump f R v x‖ * (1 + ‖x‖) ^ a) ≤
      (R ^ n * R ^ a) * ∫ x, ‖f x‖ * (1 + ‖x‖) ^ a := by
  simp only [norm_translatedFrequencyBump]
  exact dilated_schwartz_weight_bound f hR ha

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0237

noncomputable section WrapFile0238
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set FourierTransform
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_angularFourier_schwartz {n : ℕ} (u : SchwartzMap (Space n) ℂ) :
    Integrable (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u) := by
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hFu : Integrable (⇑(𝓕 u : SchwartzMap (Space n) ℂ)) volume := (𝓕 u).integrable
  have H := hFu.comp_smul (inv_ne_zero hπ)
  have he : OAI.Analysis.Fourier.LocalSmoothing.angularFourier u = fun ξ ↦ (𝓕 u : SchwartzMap (Space n) ℂ) ((2 * Real.pi)⁻¹ • ξ) := by
    funext ξ
    exact angularFourier_eq_scaled u ξ
  rwa [he]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularInverse_angularFourier_schwartz {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (x : Space n) : OAI.Analysis.Fourier.LocalSmoothing.angularInverse (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u) x = u x := by
  rw [OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  simp_rw [OAI.Analysis.Fourier.Wave.angularFourier_scaled]
  change 𝓕⁻ (𝓕 (u : Space n → ℂ)) x = u x
  rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe]
  rw [FourierTransform.fourierInv_fourier_eq]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularFourier_mul_angularInverse {n : ℕ} {f g : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g) (ω : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f x * OAI.Analysis.Fourier.LocalSmoothing.angularInverse g x) ω =
      (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
        ∫ ξ, g ξ * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (ω - ξ) := by
  let F : Space n × Space n → ℂ := fun p ↦
    Complex.exp (-Complex.I * ((inner ℝ p.1 (ω - p.2) : ℝ) : ℂ)) * f p.1 * g p.2
  have hi : Integrable F (volume.prod volume) := by
    apply (hf.norm.mul_prod hg.norm).mono'
    · have hc : Continuous (fun p : Space n × Space n ↦
          Complex.exp (-Complex.I * ((inner ℝ p.1 (ω - p.2) : ℝ) : ℂ))) := by fun_prop
      exact (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_fst).mul
        hg.aestronglyMeasurable.comp_snd
    · filter_upwards [] with p
      simp [F, Complex.norm_exp]
  have hphase (x ξ : Space n) :
      Complex.exp (-Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((inner ℝ x (ω - ξ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, inner_sub_right, Complex.ofReal_sub]
    congr 1
    ring
  calc
    _ = (((2 * Real.pi) ^ n)⁻¹ : ℝ) • ∫ x, ∫ ξ, F (x, ξ) := by
      unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [OAI.Analysis.Fourier.LocalSmoothing.angularInverse, Complex.real_smul]
      simp only [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with ξ
      dsimp [F]
      rw [← hphase]
      ring
    _ = (((2 * Real.pi) ^ n)⁻¹ : ℝ) • ∫ ξ, ∫ x, F (x, ξ) := by
      rw [integral_integral_swap hi]
    _ = _ := by
      refine congrArg₂ (HSMul.hSMul : ℝ → ℂ → ℂ) rfl ?_
      apply integral_congr_ae
      filter_upwards [] with ξ
      dsimp [F, OAI.Analysis.Fourier.LocalSmoothing.angularFourier]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      ring

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0238

noncomputable section WrapFile0239
open OAI.Analysis.Fourier.Wave

open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_angularKernel_mul {n : ℕ} {g : Space n → ℂ}
    (hg : Integrable g) (x : Space n) :
    Integrable (fun ξ ↦ Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ) := by
  apply hg.norm.mono'
  · exact (by fun_prop : Continuous (fun ξ : Space n ↦
      Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)))).aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  · filter_upwards [] with ξ
    simp [Complex.norm_exp]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularInverse_sub_of_integrable {n : ℕ} {g k : Space n → ℂ}
    (hg : Integrable g) (hk : Integrable k) (x : Space n) :
    angularInverse (fun ξ ↦ g ξ - k ξ) x = angularInverse g x - angularInverse k x := by
  simp only [angularInverse, mul_sub,
    integral_sub (integrable_angularKernel_mul hg x) (integrable_angularKernel_mul hk x), smul_sub]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_wave_cutoff_symbol {n : ℕ} {χ : Space n → ℂ}
    (hχ : Continuous χ) {C : ℝ} (hC : ∀ ξ, ‖χ ξ‖ ≤ C)
    (h t : ℝ) (f : SchwartzMap (Space n) ℂ) :
    Integrable (fun ξ ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
      χ (h • ξ) * angularFourier f ξ) := by
  have hF := OAI.Analysis.Fourier.Restriction.integrable_angularFourier_schwartz f
  apply (hF.norm.const_mul C).mono'
  · exact (by fun_prop : Continuous (fun ξ : Space n ↦
      Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) * χ (h • ξ))).aestronglyMeasurable.mul
      hF.aestronglyMeasurable
  · filter_upwards [] with ξ
    simpa only [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_mul, sub_zero, neg_zero, Real.exp_zero, one_mul] using
      mul_le_mul_of_nonneg_right (hC (h • ξ)) (norm_nonneg (angularFourier f ξ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfWaveIntegral_projected {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) (t : ℝ) (x : Space n) :
    halfWaveIntegral t (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f) x =
      frequencyHalfWave χ h t f x := by
  simp only [halfWaveIntegral, frequencyHalfWave,
    OAI.Analysis.Fourier.BochnerRiesz.angularFourier_annularProject hχ hc hh f, mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_frequencyHalfWave_schwartz {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) :
    Continuous (fun z : Space n × ℝ ↦ frequencyHalfWave χ h z.2 f z.1) := by
  simpa only [halfWaveIntegral_projected hχ hc hh f] using
    continuous_halfWaveIntegral (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothing_annular_wave_eq_sub {n : ℕ} (j : ℕ) (t : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) t f x =
      frequencyHalfWave smoothingLowCutoff (smoothingDyadicScale (j + 1)) t f x -
      frequencyHalfWave smoothingLowCutoff (smoothingDyadicScale j) t f x := by
  have hI (h : ℝ) := integrable_wave_cutoff_symbol (contDiff_smoothingLowCutoff n).continuous
    norm_smoothingLowCutoff_le_one h t f
  unfold frequencyHalfWave
  rw [← angularInverse_sub_of_integrable (hI _) (hI _) x]
  congr 1
  funext ξ
  simp only [smoothingAnnularCutoff, smoothingDyadicScale_succ, smul_smul]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothing_wave_dyadic_partition {n : ℕ} (N : ℕ) (t : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    frequencyHalfWave smoothingLowCutoff 1 t f x +
      ∑ j ∈ Finset.range N,
        frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) t f x =
      frequencyHalfWave smoothingLowCutoff (smoothingDyadicScale N) t f x := by
  induction N with
  | zero => simp [smoothingDyadicScale]
  | succ N hN =>
    rw [Finset.sum_range_succ, ← add_assoc, hN, smoothing_annular_wave_eq_sub]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tendsto_smoothing_low_wave {n : ℕ} (t : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Tendsto (fun N : ℕ ↦
      frequencyHalfWave smoothingLowCutoff (smoothingDyadicScale N) t f x)
      atTop (𝓝 (halfWaveIntegral t f x)) := by
  unfold frequencyHalfWave halfWaveIntegral angularInverse
  apply Tendsto.const_smul
  apply tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖angularFourier f ξ‖)
  · intro N
    exact (integrable_angularKernel_mul
      (integrable_wave_cutoff_symbol (contDiff_smoothingLowCutoff n).continuous
        norm_smoothingLowCutoff_le_one _ t f) x).aestronglyMeasurable
  · exact (OAI.Analysis.Fourier.Restriction.integrable_angularFourier_schwartz f).norm
  · intro N
    filter_upwards [] with ξ
    have H := mul_le_mul_of_nonneg_right
      (norm_smoothingLowCutoff_le_one (smoothingDyadicScale N • ξ))
      (norm_nonneg (angularFourier f ξ))
    simpa [norm_mul, Complex.norm_exp] using H
  · filter_upwards [] with ξ
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_smoothingLowCutoff_dyadic_eq_one ξ] with N hN
    simp only [hN, mul_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tendsto_smoothing_wave_dyadic_partition {n : ℕ} (t : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Tendsto (fun N : ℕ ↦ frequencyHalfWave smoothingLowCutoff 1 t f x +
      ∑ j ∈ Finset.range N,
        frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) t f x)
      atTop (𝓝 (halfWaveIntegral t f x)) := by
  simpa only [smoothing_wave_dyadic_partition] using tendsto_smoothing_low_wave t f x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_le_base_add_tsum_of_tendsto {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {u₀ v : X → E} {u : ℕ → X → E}
    (h₀ : AEStronglyMeasurable u₀ μ) (hu : ∀ j, AEStronglyMeasurable (u j) μ)
    (hv : AEStronglyMeasurable v μ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hlim : ∀ x, Tendsto (fun N ↦ u₀ x + ∑ j ∈ Finset.range N, u j x)
      atTop (𝓝 (v x))) :
    eLpNorm v p μ ≤ eLpNorm u₀ p μ + ∑' j, eLpNorm (u j) p μ := by
  apply Lp.eLpNorm_le_of_ae_tendsto
    (f := fun N x ↦ u₀ x + ∑ j ∈ Finset.range N, u j x)
    (Eventually.of_forall fun N ↦ ?_)
    (fun N ↦ h₀.add (Finset.aestronglyMeasurable_fun_sum _ (fun j _ ↦ hu j))) hv
    (Eventually.of_forall hlim)
  have he : (fun x ↦ u₀ x + ∑ j ∈ Finset.range N, u j x) =
      u₀ + ∑ j ∈ Finset.range N, u j := by
    funext x
    simp only [Pi.add_apply, Finset.sum_apply]
  rw [he]
  calc
    eLpNorm (u₀ + ∑ j ∈ Finset.range N, u j) p μ ≤
        eLpNorm u₀ p μ + eLpNorm (∑ j ∈ Finset.range N, u j) p μ :=
      eLpNorm_add_le (μ := μ) (p := p) (f := u₀)
        (g := ∑ j ∈ Finset.range N, u j) hp
    _ ≤ eLpNorm u₀ p μ + ∑ j ∈ Finset.range N, eLpNorm (u j) p μ := add_le_add le_rfl (eLpNorm_sum_le (μ := μ) (p := p) (f := u)
        (s := Finset.range N) hp)
    _ ≤ eLpNorm u₀ p μ + ∑' j, eLpNorm (u j) p μ := add_le_add le_rfl (ENNReal.sum_le_tsum (s := Finset.range N)
        (f := fun j ↦ eLpNorm (u j) p μ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem aestronglyMeasurable_smoothing_low {n : ℕ}
    (f : SchwartzMap (Space n) ℂ) {h : ℝ} (hh : 0 < h) :
    AEStronglyMeasurable (fun z : Space n × ℝ ↦
      frequencyHalfWave smoothingLowCutoff h z.2 f z.1) (observationMeasure n) :=
  (continuous_frequencyHalfWave_schwartz (n := n) (χ := @smoothingLowCutoff n)
    (h := h) (contDiff_smoothingLowCutoff n) (hasCompactSupport_smoothingLowCutoff n)
    hh f).aestronglyMeasurable

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem aestronglyMeasurable_smoothing_annular {n : ℕ}
    (f : SchwartzMap (Space n) ℂ) (j : ℕ) :
    AEStronglyMeasurable (fun z : Space n × ℝ ↦
      frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) z.2 f z.1)
      (observationMeasure n) :=
  (continuous_frequencyHalfWave_schwartz (n := n) (χ := @smoothingAnnularCutoff n)
    (h := smoothingDyadicScale j) (contDiff_smoothingAnnularCutoff n)
    (hasCompactSupport_smoothingAnnularCutoff n) (smoothingDyadicScale_pos j) f).aestronglyMeasurable

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_halfWave_le_dyadic {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) p (observationMeasure n) ≤
      eLpNorm (fun z : Space n × ℝ ↦ frequencyHalfWave smoothingLowCutoff 1 z.2 f z.1)
        p (observationMeasure n) +
      ∑' j, eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) z.2 f z.1)
        p (observationMeasure n) := by
  exact eLpNorm_le_base_add_tsum_of_tendsto
    (aestronglyMeasurable_smoothing_low f (by norm_num))
    (aestronglyMeasurable_smoothing_annular f)
    (continuous_halfWaveIntegral f).aestronglyMeasurable hp
    (fun z ↦ tendsto_smoothing_wave_dyadic_partition z.2 f z.1)

end OAI.Analysis.Fourier.LocalSmoothing
end
end WrapFile0239

noncomputable section WrapFile0241
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothing_bound_of_dyadic_bounds {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g : Space n → ℂ} (hg : MemLp g p volume)
    {w : ℕ → ℝ} (hw₀ : ∀ j, 0 ≤ w j) (hw : Summable w)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hlow : eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingLowCutoff 1 z.2 f z.1) p (observationMeasure n) ≤
      ENNReal.ofReal C₀ * eLpNorm g p volume)
    (hann : ∀ j, eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) z.2 f z.1)
        p (observationMeasure n) ≤
      ENNReal.ofReal (C₁ * w j) * eLpNorm g p volume) :
    MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) p (observationMeasure n) ∧
    eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) p (observationMeasure n) ≤
      ENNReal.ofReal (C₀ + C₁ * ∑' j, w j) * eLpNorm g p volume := by
  have hsum : (∑' j, ENNReal.ofReal (C₁ * w j) * eLpNorm g p volume) =
      ENNReal.ofReal (C₁ * ∑' j, w j) * eLpNorm g p volume := by
    simp_rw [ENNReal.ofReal_mul hC₁]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
      ← ENNReal.ofReal_tsum_of_nonneg hw₀ hw, ← ENNReal.ofReal_mul hC₁]
  have hb : eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
      p (observationMeasure n) ≤
      ENNReal.ofReal (C₀ + C₁ * ∑' j, w j) * eLpNorm g p volume := by
    calc
      _ ≤ eLpNorm (fun z : Space n × ℝ ↦
          frequencyHalfWave smoothingLowCutoff 1 z.2 f z.1) p (observationMeasure n) +
          ∑' j, eLpNorm (fun z : Space n × ℝ ↦
            frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) z.2 f z.1)
            p (observationMeasure n) := eLpNorm_halfWave_le_dyadic f hp
      _ ≤ ENNReal.ofReal C₀ * eLpNorm g p volume +
          ∑' j, ENNReal.ofReal (C₁ * w j) * eLpNorm g p volume := add_le_add hlow (ENNReal.tsum_le_tsum hann)
      _ = _ := by
        rw [hsum, ← add_mul, ← ENNReal.ofReal_add hC₀ (mul_nonneg hC₁ (tsum_nonneg hw₀))]
  refine ⟨?_, hb⟩
  exact lt_of_le_of_lt hb (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)

end OAI.Analysis.Fourier.LocalSmoothing
end
end WrapFile0241

noncomputable section WrapFile0251
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_sobolev_of_frequency_bounds {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) (s : ℝ) (A : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hfreq : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff h z.2 f z.1) p (observationMeasure n) ≤
      ENNReal.ofReal (C * h^(-s) * (1+Real.log (1/h))^A) * eLpNorm f p volume)
    {ε : ℝ} (hε : 0 < ε) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hlow : ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ ↦ frequencyHalfWave smoothingLowCutoff 1 z.2 f z.1)
        p (observationMeasure n) ≤ ENNReal.ofReal C₀ * eLpNorm (besselPotential (s+ε) f) p volume) :
    ∃ D : ℝ, 0 < D ∧ ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (besselPotential (s+ε) f) p volume ∧
      MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) p (observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) p (observationMeasure n) ≤
        ENNReal.ofReal D * eLpNorm (besselPotential (s+ε) f) p volume := by
  obtain ⟨C₁,hC₁,hann⟩ := smoothing_dyadic_sobolev_estimate hp hpt s A hC hfreq ε
  let w : ℕ → ℝ := fun j ↦ smoothingDyadicScale j ^ ε * smoothingDyadicLog j ^ A
  have hw₀ (j : ℕ) : 0 ≤ w j := mul_nonneg
    (Real.rpow_nonneg (smoothingDyadicScale_pos j).le _)
    (pow_nonneg (smoothingDyadicLog_pos j).le _)
  have hw : Summable w := summable_smoothing_sobolev_weights A hε
  let D : ℝ := C₀ + C₁ * ∑' j, w j
  have hD : 0 ≤ D := add_nonneg hC₀ (mul_nonneg hC₁ (tsum_nonneg hw₀))
  refine ⟨D+1, by linarith, ?_⟩
  intro f
  have hmem := OAI.Analysis.Fourier.BesselPotential.memLp_besselPotential (s+ε) f p
  obtain ⟨hsol,hbound⟩ := smoothing_bound_of_dyadic_bounds f hp hmem hw₀ hw hC₀ hC₁
    (hlow f) (fun j ↦ hann j f)
  refine ⟨hmem,hsol,hbound.trans ?_⟩
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (show D ≤ D+1 by linarith)) le_rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_log_of_frequency_bounds {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) (s : ℝ) (A : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hfreq : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff h z.2 f z.1) p (observationMeasure n) ≤
      ENNReal.ofReal (C * h^(-s) * (1+Real.log (1/h))^A) * eLpNorm f p volume)
    {B : ℝ} (hB : (A : ℝ)+1 < B) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hlow : ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ ↦ frequencyHalfWave smoothingLowCutoff 1 z.2 f z.1)
        p (observationMeasure n) ≤ ENNReal.ofReal C₀ * eLpNorm (logBesselPotential s B f) p volume) :
    ∃ D : ℝ, 0 < D ∧ ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (logBesselPotential s B f) p volume ∧
      MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) p (observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) p (observationMeasure n) ≤
        ENNReal.ofReal D * eLpNorm (logBesselPotential s B f) p volume := by
  obtain ⟨C₁,hC₁,hann⟩ := smoothing_dyadic_log_estimate hp hpt s A hC hfreq B
  let w : ℕ → ℝ := fun j ↦ smoothingDyadicLog j ^ A * smoothingDyadicLog j ^ (-B)
  have hw₀ (j : ℕ) : 0 ≤ w j := mul_nonneg
    (pow_nonneg (smoothingDyadicLog_pos j).le _)
    (Real.rpow_nonneg (smoothingDyadicLog_pos j).le _)
  have hw : Summable w := summable_smoothing_log_weights A hB
  let D : ℝ := C₀ + C₁ * ∑' j, w j
  have hD : 0 ≤ D := add_nonneg hC₀ (mul_nonneg hC₁ (tsum_nonneg hw₀))
  refine ⟨D+1, by linarith, ?_⟩
  intro f
  have hmem := OAI.Analysis.Fourier.BesselPotential.memLp_logBesselPotential s B f p
  obtain ⟨hsol,hbound⟩ := smoothing_bound_of_dyadic_bounds f hp hmem hw₀ hw hC₀ hC₁
    (hlow f) (fun j ↦ hann j f)
  refine ⟨hmem,hsol,hbound.trans ?_⟩
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (show D ≤ D+1 by linarith)) le_rfl

end OAI.Analysis.Fourier.LocalSmoothing
end
end WrapFile0251

noncomputable section WrapFile0781
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Module MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_input_Green_X0 {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ (h L : ℝ), 0 < h → h ≤ 1 → 1 ≤ L → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ) (m : ι → Option (Fin (n + 1)) → ℤ),
      Function.Injective m → (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k)) (R (EuclideanSpace.single i 1)) =
        (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      (∀ b < (1 : ℝ), ∃ y, b < ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) →
      ∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3), z (0, 0) = 0 →
      h * L ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ → ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4 * (h * L) →
      ∀ (basis : Basis (Fin (n + 2)) ℝ (Fin (n + 2) → ℝ))
        (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ) (lam : ℝ), 0 ≤ lam →
      ContDiffOn ℝ 2 u {y | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0} →
      ContinuousOn u {y | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0} →
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit (n + 1)) basis u →
      (∀ y, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0 → u y = 0) →
      (∀ y, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 → u y ≤ 0) →
      (∀ y, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 →
        OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
          (fun w => lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + u w) y) =
        lam * (physicalLatticeCurrent R h (h * L) κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) →
      (∫ y in spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
          OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z),
          (-u y) * (physicalLatticeCurrent R h (h * L) κ cR cI v
            (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) ≤
        C * h ^ 2 * L ^ ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) *
          (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := packet_input_X0_normalized hK hpos A hA
  refine ⟨C, hC, ?_⟩
  intro R hR h L hh hh1 hL ι _ κ cR cI v m hinj hκ hm hfreq hsector hnorm hnorm'
    z hz ht ht' basis u lam hlam hu huc huper hubd hu0 hPDE
  have ha : 0 < h * L := mul_pos hh (lt_of_lt_of_le zero_lt_one hL)
  rw [integral_physicalLatticeFiber R (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z)
    (OAI.Analysis.PDE.Green.isOpen_physical_fiber (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht).measurableSet
    (integrable_packet_weighted_physicalCell R h (h * L) hh ha κ cR cI v z ht huc)]
  exact hbound R hR h L hh hh1 hL κ cR cI v m hinj hκ hm hfreq hsector hnorm hnorm'
    z hz ht ht' basis u lam hlam hu huc huper hubd hu0 hPDE

end OAI.Analysis.PDE.Concentration
end
end WrapFile0781

noncomputable section WrapFile0808
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Matrix MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def timeSpatialSplit (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s ≃ₗ[ℝ]
    (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) := {
    toEquiv := (OAI.Analysis.PDE.Green.timeSpaceEquiv n s).toEquiv
    map_add' := by
      intro x y
      change OAI.Analysis.PDE.Green.timeSpaceEquiv n s (x + y) = OAI.Analysis.PDE.Green.timeSpaceEquiv n s x + OAI.Analysis.PDE.Green.timeSpaceEquiv n s y
      apply Prod.ext
      · simp only [Prod.fst_add, OAI.Analysis.PDE.Green.timeSpaceEquiv_fst, map_add]
      · ext ⟨i, α⟩
        simp only [Prod.snd_add, PiLp.add_apply, OAI.Analysis.PDE.Green.timeSpaceEquiv_snd_apply]
    map_smul' := by
      intro c x
      change OAI.Analysis.PDE.Green.timeSpaceEquiv n s (c • x) = c • OAI.Analysis.PDE.Green.timeSpaceEquiv n s x
      apply Prod.ext
      · change (OAI.Analysis.PDE.Green.timeSpaceEquiv n s (c • x)).1 = c • (OAI.Analysis.PDE.Green.timeSpaceEquiv n s x).1
        simp only [OAI.Analysis.PDE.Green.timeSpaceEquiv_fst, map_smul]
      · ext ⟨i, α⟩
        change (OAI.Analysis.PDE.Green.timeSpaceEquiv n s (c • x)).2 (i, α) = c * (OAI.Analysis.PDE.Green.timeSpaceEquiv n s x).2 (i, α)
        simp only [PiLp.smul_apply, OAI.Analysis.PDE.Green.timeSpaceEquiv_snd_apply, smul_eq_mul]
  }

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem timeSpatialSplit_symm (n s : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    (timeSpatialSplit n s).symm (z, y) = OAI.Analysis.PDE.Green.fiberEmbedding n s z y :=
  OAI.Analysis.PDE.Green.timeSpaceEquiv_symm_apply n s z y

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem det_spatialFiberEquiv {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) :
    (spatialFiberEquiv L).toLinearEquiv.toLinearMap.det = L.toLinearEquiv.toLinearMap.det := by
  let e := physicalSpatialSplit d
  have he : e.toLinearEquiv.toLinearMap.comp
      ((spatialFiberEquiv L).toLinearEquiv.toLinearMap.comp e.toLinearEquiv.symm.toLinearMap) =
      LinearMap.prodMap L.toLinearEquiv.toLinearMap (LinearMap.id :
        (Option (Fin d) → ℂ) →ₗ[ℝ] (Option (Fin d) → ℂ)) := by
    apply LinearMap.ext
    rintro ⟨x, q⟩
    change e (spatialFiberEquiv L (e.symm (x, q))) = (L x, q)
    rw [show e.symm (x, q) = OAI.Analysis.PDE.Green.physicalSpatialEmbedding d x q from rfl,
      spatialFiberEquiv_physicalEmbedding]
    exact e.apply_symm_apply (L x, q)
  have hd := LinearMap.det_conj (spatialFiberEquiv L).toLinearEquiv.toLinearMap e.toLinearEquiv
  rw [he, LinearMap.det_prodMap, LinearMap.det_id, mul_one] at hd
  exact hd.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem det_physicalLatticeEquiv {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) :
    (physicalLatticeEquiv L).toLinearEquiv.toLinearMap.det = L.toLinearEquiv.toLinearMap.det := by
  let e := timeSpatialSplit (d + 1) 3
  have he : e.toLinearMap.comp
      ((physicalLatticeEquiv L).toLinearEquiv.toLinearMap.comp e.symm.toLinearMap) =
      LinearMap.prodMap (LinearMap.id : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
        (spatialFiberEquiv L).toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    rintro ⟨z, y⟩
    change e (physicalLatticeEquiv L (e.symm (z, y))) = (z, spatialFiberEquiv L y)
    rw [show e.symm (z, y) = OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y from timeSpatialSplit_symm _ _ _ _,
      physicalLatticeEquiv_fiberEmbedding]
    simpa only [e, timeSpatialSplit_symm] using e.apply_symm_apply (z, spatialFiberEquiv L y)
  have hd := LinearMap.det_conj (physicalLatticeEquiv L).toLinearEquiv.toLinearMap e
  rw [he, LinearMap.det_prodMap, LinearMap.det_id, one_mul, det_spatialFiberEquiv] at hd
  exact hd.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem det_sideHundred_spatialFrame {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    (sideHundredLattice (spatialFramePi R)).toLinearEquiv.toLinearMap.det =
      (spatialCellMap R).toLinearMap.det := by
  let e := spatialPiCoordinates d
  have he : e.toLinearEquiv.toLinearMap.comp
      ((spatialCellMap R).toLinearMap.comp e.toLinearEquiv.symm.toLinearMap) =
      (sideHundredLattice (spatialFramePi R)).toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro y
    funext i
    change (e ((100 : ℝ) • R (e.symm y))) i = (100 : ℝ) * spatialFramePi R y i
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    rfl
  have hd := LinearMap.det_conj (spatialCellMap R).toLinearMap e.toLinearEquiv
  rw [he] at hd
  exact hd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem det_physicalCellLatticeMap {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    (physicalCellLatticeMap c R).toLinearEquiv.toLinearMap.det =
      (spatialCellMap R).toLinearMap.det := by
  have hd := LinearMap.det_conj
    (physicalLatticeEquiv (sideHundredLattice (spatialFramePi R))).toLinearEquiv.toLinearMap
    (OAI.Analysis.PDE.Green.euclideanCoordinates c).toLinearEquiv
  change (physicalCellLatticeMap c R).toLinearEquiv.toLinearMap.det =
    (physicalLatticeEquiv (sideHundredLattice (spatialFramePi R))).toLinearEquiv.toLinearMap.det at hd
  exact hd.trans ((det_physicalLatticeEquiv _).trans (det_sideHundred_spatialFrame R))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem abs_det_physicalCellLatticeMap {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    |(physicalCellLatticeMap c R).toLinearEquiv.toLinearMap.det| =
      volume.real (physicalSpatialCell R) := by
  rw [det_physicalCellLatticeMap, physicalSpatialCell_volume]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0808

noncomputable section WrapFile0813
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_packet_frequency_lower {d : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η) :
    ∃ k : ℝ, 0 < k ∧ ∀ {h κ : ℝ} (v : Fin d → ℝ), 0 < h → 0 < κ →
      h • packetSpatialFrequency κ v ∈ K → k / h ≤ κ := by
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · refine ⟨1, zero_lt_one, ?_⟩
    intro h κ v hh hκ hmem
    simp only [hK0, mem_empty_iff_false] at hmem
  obtain ⟨η, hη, hmin⟩ := hK.exists_isMinOn hKne continuous_gaussianFrequencyK.continuousOn
  refine ⟨gaussianFrequencyK η, hpos η hη, ?_⟩
  intro h κ v hh hκ hmem
  have hb := hmin hmem
  change gaussianFrequencyK η ≤ gaussianFrequencyK (h • packetSpatialFrequency κ v) at hb
  rw [gaussianFrequencyK_smul hh.le, gaussianFrequencyK_packet hκ.le] at hb
  exact (div_le_iff₀ hh).mpr (by simpa only [mul_comm] using hb)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_flux_prefactor_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (h N F : ℝ) (hh : 0 < h) (_ : 0 ≤ N) (hF : 0 ≤ F)
    (hcount : (Fintype.card ι : ℝ) ≤ N / h ^ (d + 1)) :
    (Fintype.card ι : ℝ) * ((d : ℝ) + 1) * (F / h ^ 2) ^ ((d : ℝ) / 2) ≤
      (N * ((d : ℝ) + 1) * F ^ ((d : ℝ) / 2)) / h ^ (2 * d + 1) := by
  rw [OAI.Analysis.Calculus.Current.scale_rpow_half h F d hh hF]
  have hb := mul_le_mul_of_nonneg_right hcount
    (show 0 ≤ ((d : ℝ) + 1) * (F ^ ((d : ℝ) / 2) / h ^ d) by positivity)
  convert hb using 1
  · ring
  · rw [show 2 * d + 1 = (d + 1) + d by omega, pow_add]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalized_packet_boundary_flux {d : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) (J : ℕ) :
    ∃ h₀ B : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < B ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ {ι : Type} [Fintype ι] (h L : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
      (m : ι → Option (Fin d) → ℤ),
      0 < h → h ≤ h₀ → 1 ≤ L → B * Real.log h⁻¹ ≤ L →
      Function.Injective m → (∀ j, 0 < κ j) →
      (∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
        (m j i : ℝ) * (2 * Real.pi) / 100) →
      (∀ j, h • packetSpatialFrequency (κ j) (v j) ∈ K) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      ∀ x, h * L ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ → OAI.Analysis.PDE.Green.physicalFullDefining d (h * L) x = 0 →
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d (h * L)) x) ᵥ*
          physicalLatticeCurrent R h (h * L) κ cR cI v x‖ ≤
            (40 * ((d : ℝ) + 2) * ((d : ℝ) + 1) ^ 2) * h ^ J := by
  obtain ⟨N, hN, hcount⟩ := compact_angular_frequency_count hK
  obtain ⟨F, hF, hfreq⟩ := compact_packet_frequency_bound hK
  obtain ⟨k, hk, hlow⟩ := compact_packet_frequency_lower hK hpos
  let P := N * ((d : ℝ) + 1) * F ^ ((d : ℝ) / 2)
  obtain ⟨h₀, hh₀, hh₀1, habs⟩ := exists_crude_absorption_scale (2 * d + 1) (2 * d + 2)
    (by omega) (show 0 ≤ P by dsimp [P]; positivity)
  let b : ℝ := (2 * d + 2 : ℕ)
  let M : ℝ := (J : ℝ) + 1
  let B := 3200 * (b + M / 2) / k
  have hb : 0 < b := by dsimp [b]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨h₀, B, hh₀, hh₀1, hB, ?_⟩
  intro R hR ι inst h L κ cR cI v m hh hsmall hL hlog hinj hκ hm hf hnorm x ht hr
  have hh1 := hsmall.trans hh₀1
  have hha : h ≤ h * L := by nlinarith
  have ha : 0 < h * L := hh.trans_le hha
  have hy := physicalNullHeight_on_closed_fiber d (h * L) ha x ht hr.le
  have hcard : (Fintype.card ι : ℝ) ≤ N / h ^ (d + 1) := by
    apply (le_div_iff₀ (pow_pos hh _)).mpr
    exact hcount R hR h hh hh1 _ m hinj hf hm
  have hpref : (Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      ((F / h ^ 2) ^ ((d : ℝ) / 2) * 1) ≤ h ^ (-b) := by
    rw [mul_one]
    have hp := (packet_flux_prefactor_bound h N F hh hN.le hF.le hcard).trans (habs h hh hsmall)
    simpa only [b, Real.rpow_neg hh.le, Real.rpow_natCast, one_div] using hp
  have hdecay : (b + M / 2) * Real.log h⁻¹ ≤
      (k / h) * ‖(physicalToNullCurrentPoint d x).2 none‖ / 3200 := by
    have hs := mul_le_mul_of_nonneg_left hlog (show 0 ≤ k / 3200 by positivity)
    have he : k / 3200 * (B * Real.log h⁻¹) = (b + M / 2) * Real.log h⁻¹ := by
      dsimp only [B]
      field_simp
    rw [he] at hs
    have ht' := mul_le_mul_of_nonneg_left hy (show 0 ≤ k / h / 3200 by positivity)
    have he' : k / h / 3200 * (h * L) = k / 3200 * L := by field_simp
    rw [he'] at ht'
    exact hs.trans (by convert ht' using 1 ; dsimp only [physicalNullHeight] ; ring)
  have hflux := physicalLatticeCurrent_lateral_power_flux_bound R h (h * L) (F / h ^ 2) 1
    (k / h) b M hh hha (by positivity) (by norm_num) κ cR cI v hκ
    (fun j => hlow (v j) hh (hκ j) (hf j)) x hy
    (fun j => OAI.Analysis.Calculus.Current.frequency_over_height_bound h F (κ j) _ hh (hκ j).le
      (hfreq (v j) hh (hκ j) (hf j)) (hha.trans hy))
    (packet_coefficient_le_one R κ cR cI v m hinj hm hnorm)
    (fun j => packet_velocity_bound (v j) hh (hκ j) (hcap _ (hf j))) hr hpref hdecay
  simpa only [M, add_sub_cancel_right, Real.rpow_natCast] using hflux

end OAI.Analysis.PDE.Concentration
end
end WrapFile0813

noncomputable section WrapFile1780
open Set Module
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
  {B₀ f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicDeformationFields.hessianField_periodic
    (C : PeriodicDeformationFields r α I Φ B₀ f e b) (J : LatticeJetLifts hΩK α e b)
    (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α) {t : ℝ} (ht : t ∈ I)
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.fields.hessianField hα J.first J.second (t,v)))) := by
  apply holder_periodic_of_value_eq e b hr
  intro x y l hy
  have hBg := holder_value_eq_of_periodic e b (C.fields.background t)
    (C.background_periodic t ht) x y l hy
  have hJ := holder_value_eq_of_periodic e b (C.fields.jacobian t)
    (C.jacobian_periodic t ht) x y l hy
  have hT := holder_value_eq_of_periodic e b (C.fields.curvature t)
    (C.curvature_periodic t ht) x y l hy
  have hp := holder_value_eq_of_periodic e b (J.first v) (J.first_periodic v) x y l hy
  have hB := holder_value_eq_of_periodic e b (J.second v) (J.second_periodic v) x y l hy
  change OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j =>
    (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.fields.background t) y +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (transformedHessianField hα (C.fields.jacobian t)
        (C.fields.curvature t) (J.first v) (J.second v)) y) (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)) =
    OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j =>
    (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.fields.background t) x +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (transformedHessianField hα (C.fields.jacobian t)
        (C.fields.curvature t) (J.first v) (J.second v)) x) (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j))
  congr 1
  funext i j
  simp only [add_apply,value_transformedHessianField,hBg,hJ,hT,hp,hB]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1780
