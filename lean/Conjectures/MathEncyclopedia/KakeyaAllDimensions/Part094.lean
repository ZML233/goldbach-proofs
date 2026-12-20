import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part086
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part087
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part088
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part089
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part090

noncomputable section WrapFile1530
noncomputable section
open Set Filter Metric
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundGenericFirstGroup (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (F →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundGenericFirstSpace (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (F →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundGenericSecondGroup (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundGenericSecondSpace (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundGenericThirdGroup (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundGenericThirdSpace (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def ThirdDerivativeBound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : F → ℝ) (S : Set F) (α M : ℝ) : Prop :=
  (∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ M) ∧
  (∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-
    fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤ M*‖x-y‖^α)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ThirdDerivativeBound.mono {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : F → ℝ} {S : Set F} {α M N : ℝ} (h : ThirdDerivativeBound u S α M)
    (hMN : M ≤ N) : ThirdDerivativeBound u S α N :=
  ⟨fun x hx => (h.1 x hx).trans hMN, fun x hx y hy => (h.2 x hx y hy).trans
    (mul_le_mul_of_nonneg_right hMN (by positivity))⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem third_return_small_error {C A ε R V D T Y : ℝ}
    (hC : 0 < C) (hA : 0 < A) (hε : 0 < ε) (hY : Y ≤ A*(1+R+T)) :
    C*(1+V+(ε/(C*A)*Y+D)) ≤ ε*T+C*(1+V+ε/(C*A)*A*(1+R)+D) := by
  have hμ : 0 ≤ ε/(C*A) := by positivity
  calc
    _ ≤ C*(1+V+(ε/(C*A)*(A*(1+R+T))+D)) := by gcongr
    _ = (C*(ε/(C*A))*A)*T+C*(1+V+ε/(C*A)*A*(1+R)+D) := by ring
    _ = _ := by congr 2; field_simp

variable {m n : ℕ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalThirdFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalThirdFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalThirdSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalThirdSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalThirdThirdGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalThirdThirdSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalThirdFlatFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalThirdFlatFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalThirdFlatSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalThirdFlatSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalThirdFlatThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalThirdFlatThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_subtracted_flat_holder
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) {Ω K S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hΩK : Ω ⊆ K)
    (hS : IsOpen S) (hconv : Convex ℝ S) (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (G : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hG : ContDiff ℝ 4 G) (hGK : MapsTo G (closure S) K)
    (hGΩ : MapsTo G S Ω) (B₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ A > 0, ∀ u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ, ContDiff ℝ 4 u →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap K ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) →
      ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap (e ⁻¹' closure S) ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α,
        ‖Q‖ ≤ A*(1+‖U‖+‖T‖) ∧ ∀ x : e ⁻¹' closure S,
          OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x = fderiv ℝ (fderiv ℝ (fderiv ℝ
            (((fun z => u z-B₀ z) ∘ G) ∘ e))) x := by
  obtain ⟨A,hA,hforward⟩ := exists_uniform_subtracted_chart_third_holder hΩK hS hconv
    hcompact hdiam hG hGK hGΩ B₀ hB₀ hα hα1
  refine ⟨A,hA,?_⟩
  intro u hu U hU₁ hU₂ T hT
  obtain ⟨Q,hQ,hQn⟩ := hforward U u (hu.of_le (by norm_num)) hU₁ hU₂ T hT
  obtain ⟨Qf,hQfn,hQf⟩ := OAI.Analysis.PDE.Schauder.exists_third_holder_isometry e hα
    ((fun z => u z-B₀ z) ∘ G) ((hu.sub hB₀).comp hG) Q hQ
  exact ⟨Qf,hQfn.trans hQn,hQf⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem small_halfball_subset_chart_closure (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (k : Fin m)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ e ⁻¹' closure S)
    {δ : ℝ} (hδ : δ ≤ 1/2) :
    ball (0 : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) δ ∩ {z | 0 ≤ e.symm z k} ⊆ closure S := by
  intro z hz
  have hb : e.symm z ∈ closedCoordinateHalfPatch k 0 (1/2) := by
    refine ⟨?_, hz.2⟩
    have hn : ‖z‖ < δ := by simpa only [mem_ball, dist_zero_right] using hz.1
    simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using hn.le.trans hδ
  simpa only [mem_preimage, e.apply_symm_apply] using hinclude hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem restrict_third_lower_jets {S K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hSK : S ⊆ K)
    {u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {α M : ℝ} (h : OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn u K α M) :
    OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn u S α M :=
  ⟨fun x hx => h.value x (hSK hx), fun x hx => h.first x (hSK hx),
    fun x hx => h.second x (hSK hx),
    fun x hx y hy => h.value_sub x (hSK hx) y (hSK hy),
    fun x hx y hy => h.first_sub x (hSK hx) y (hSK hy),
    fun x hx y hy => h.second_sub x (hSK hx) y (hSK hy)⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_flat_to_physical_third_return (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (k : Fin m)
    (r : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (hr : Continuous r) (a : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hra : r a = 0)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ e ⁻¹' closure S)
    (G P : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 4 P)
    (hG0 : G 0 = a) (hinv0 : (fun z => P (G z)) =ᶠ[𝓝 (0 : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))] id)
    {c : ℝ} (hc : 0 < c)
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*(e.symm z) k)
    (B₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α δ₀ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ₀ : 0 < δ₀) :
    ∃ ρ > 0, ∃ C > 0, ∀ u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ, ContDiff ℝ 3 u →
      ∀ V M : ℝ, 0 ≤ V → 0 ≤ M →
      OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn (fun z => u (G z)-B₀ (G z)) (closure S) α V →
      ThirdDerivativeBound (((fun z => u z-B₀ z) ∘ G) ∘ e)
        (ball 0 δ₀ ∩ {z | 0 ≤ z k}) α M →
      ThirdDerivativeBound u (closedBall a ρ ∩ {x | r x ≤ 0}) α (C*(1+V+M)) := by
  let δ := min δ₀ (1/2)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hsub := small_halfball_subset_chart_closure e k hinclude (min_le_right δ₀ (1/2))
  obtain ⟨ρ,hρ,C,hC,hreturn⟩ := exists_physical_third_return hc hr hP hG hG0
    hinv0 hlevel hra B₀ hB₀ hα hα1 hδ
  refine ⟨ρ,hρ,C,hC,?_⟩
  intro u hu V M hV hM hlo hflat
  let v : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ := fun z => u (G z)-B₀ (G z)
  have hv : ContDiff ℝ 3 v := (hu.sub (hB₀.of_le (by norm_num))).comp (hG.of_le (by norm_num))
  obtain ⟨hn,hh⟩ := third_halfball_estimate_isometry_return e k v hv
    (fun x hx hk => hflat.1 x ⟨hx,hk⟩)
    (fun x hx hk y hy hj => hflat.2 x ⟨hx,hk⟩ y ⟨hy,hj⟩)
  obtain ⟨hpn,hph⟩ := hreturn u hu V M hV hM (restrict_third_lower_jets hsub hlo)
    (fun z hz => hn z (ball_subset_ball (min_le_left δ₀ (1/2)) hz.1) hz.2)
    (fun z hz w hw => hh z (ball_subset_ball (min_le_left δ₀ (1/2)) hz.1) hz.2
      w (ball_subset_ball (min_le_left δ₀ (1/2)) hw.1) hw.2)
  exact ⟨fun x hx => hpn x hx.1 hx.2, fun x hx y hy => hph x hx.1 hx.2 y hy.1 hy.2⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nonlinear_physical_boundary_third_estimate
    (hm : 3 ≤ m) (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (k : Fin m)
    (r : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (hr : Continuous r) (a : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hra : r a = 0)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hS : IsOpen S) (hconv : Convex ℝ S)
    (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ e ⁻¹' closure S)
    (hinterior : ∀ x ∈ ball (0 : (EuclideanSpace ℝ (Fin m))) (1/8), 0 < x k → e x ∈ S)
    (G P : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 4 P)
    (hG0 : G 0 = a) (hinv0 : (fun z => P (G z)) =ᶠ[𝓝 (0 : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))] id)
    (hGK : MapsTo G (closure S) {x | r x ≤ 0}) (hGΩ : MapsTo G S {x | r x < 0})
    (hinv : ∀ x ∈ closure S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    {c : ℝ} (hc : 0 < c)
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*(e.symm z) k)
    (B₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α R N Z ell Λ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hR : 0 ≤ R) (hN : 0 ≤ N) (hZ : 0 ≤ Z) (hell : 0 < ell) (hΛ : 0 ≤ Λ) :
    ∃ ρ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ p : BoundaryLogSolution e k hΩK S G B₀ α R N Z ell Λ,
      ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α,
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ p.u)) x) →
      (∀ x ∈ closedBall a ρ, r x ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ p.u)) x‖ ≤ ε*‖T‖+D) ∧
      (∀ x ∈ closedBall a ρ, r x ≤ 0 → ∀ y ∈ closedBall a ρ, r y ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ p.u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ p.u)) y‖ ≤
          (ε*‖T‖+D)*‖x-y‖^α) := by
  obtain ⟨V, hV, hlower⟩ := exists_chart_remainder_jet_bound G (hG.of_le (by norm_num))
    B₀ (hB₀.of_le (by norm_num)) hcompact hconv.closure hGK hα.le hα1.le hR
  obtain ⟨A, hA, hforward⟩ := exists_uniform_subtracted_flat_holder e hΩK hS hconv
    hcompact hdiam G hG hGK hGΩ B₀ hB₀ hα.le hα1.le
  obtain ⟨δ₀, hδ₀, hflat⟩ := nonlinear_boundary_third_estimate hm e k hΩK
    (isOpen_lt hr continuous_const) hS hconv hcompact hdiam hinclude hinterior
    G P hG hP hGK hGΩ hinv B₀ hB₀ hα hα1 hR hN hZ hell hΛ
  obtain ⟨ρ,hρ,C,hC,hreturn⟩ := exists_flat_to_physical_third_return e k r hr a hra
    hinclude G P hG hP hG0 hinv0 hc hlevel B₀ hB₀ hα.le hα1.le hδ₀
  refine ⟨ρ, hρ, ?_⟩
  intro ε hε
  let μ := ε/(C*A)
  have hμ : 0 < μ := by positivity
  obtain ⟨D₀, hD₀, hestimate⟩ := hflat μ hμ
  let D := C*(1+V+μ*A*(1+R)+D₀)
  refine ⟨D, by dsimp only [D]; positivity, ?_⟩
  intro p T hT
  obtain ⟨Qf, hQn, hQf⟩ := hforward p.u p.smooth p.U
    p.first_U p.second_U T hT
  obtain ⟨hn, hh⟩ := hestimate p Qf hQf
  let M := μ*‖Qf‖+D₀
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hlo := hlower p.u (p.smooth.of_le (by norm_num)) p.U p.norm_U
    p.value_U p.first_U p.second_U
  have hp := hreturn p.u (p.smooth.of_le (by norm_num)) V M hV.le hM hlo
    ⟨fun x hx => hn x hx.1 hx.2, fun x hx y hy => hh x hx.1 hx.2 y hy.1 hy.2⟩
  have hQbound : ‖Qf‖ ≤ A*(1+R+‖T‖) := hQn.trans (by gcongr; exact p.norm_U)
  have hbound : C*(1+V+M) ≤ ε*‖T‖+D := third_return_small_error hC hA hε hQbound
  have hfinal := hp.mono hbound
  exact ⟨fun x hx hrx => hfinal.1 x ⟨hx,hrx⟩,
    fun x hx hrx y hy hry => hfinal.2 x ⟨hx,hrx⟩ y ⟨hy,hry⟩⟩

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1530

noncomputable section WrapFile1612
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Elliptic

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryPathThirdFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryPathThirdFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryPathThirdSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryPathThirdSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryPathThirdThirdGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryPathThirdThirdSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem physical_positive_chart_properties (e₀ : (EuclideanSpace ℝ (Fin (n*4))) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (k : Fin (n*4))
    {r : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {a : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hra : r a = 0) {c : ℝ} (hc : 0 < c) (G : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*(e₀.symm z) k) :
    (closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k) ⊆ closedBall 0 2) ∧
    MapsTo G (closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k)) {x | r x ≤ 0} ∧
    MapsTo G (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k) {x | r x < 0} ∧
    (∀ x ∈ ball (0 : (EuclideanSpace ℝ (Fin (n*4)))) (1/2), x k = 0 → r (G (e₀ x)) = 0) := by
  have hclosed (z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hz : z ∈ closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k)) :
      e₀.symm z ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2) := by
    rw [OAI.Analysis.PDE.Elliptic.closure_positiveIsometryHalfPatch] at hz
    exact hz
  have hball (z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hz : z ∈ closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k)) : z ∈ closedBall 0 2 := by
    have hnz : ‖z‖ ≤ (1/2 : ℝ) := by
      simpa only [mem_closedBall, dist_zero_right, e₀.symm.norm_map] using (hclosed z hz).1
    simpa only [mem_closedBall, dist_zero_right] using hnz.trans (by norm_num)
  refine ⟨fun z hz => hball z hz, ?_, ?_, ?_⟩
  · intro z hz
    have h := hlevel z (hball z hz)
    have hp : 0 ≤ e₀.symm z k := (hclosed z hz).2
    change r (G z) ≤ 0
    rw [hra, sub_zero] at h
    nlinarith
  · intro z hz
    have hp : 0 < e₀.symm z k := hz.2
    have h := hlevel z (hball z (subset_closure hz))
    change r (G z) < 0
    rw [hra, sub_zero] at h
    nlinarith
  · intro x hx hxk
    have hxnorm : ‖x‖ < (1/2 : ℝ) := by simpa only [mem_ball, dist_zero_right] using hx
    have hb : e₀ x ∈ closedBall 0 2 := by
      simpa only [mem_closedBall, dist_zero_right, e₀.norm_map] using
        hxnorm.le.trans (by norm_num : (1/2 : ℝ) ≤ 2)
    simpa only [hra, sub_zero, e₀.symm_apply_apply, hxk, mul_zero] using hlevel (e₀ x) hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem BoundaryThirdPathData.boundary_estimate
    {e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK} (b : BoundaryThirdPathData d)
    (hn : 3 ≤ n*4) (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) : BoundaryThirdPathEstimate d := by
  intro a hra
  let e₀ : (EuclideanSpace ℝ (Fin (n*4))) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) := (OAI.Analysis.PDE.Dirichlet.flattenFourSlots n).symm
  let k : Fin (n*4) := ⟨0, by omega⟩
  obtain ⟨c,G,Q,hc,hG,hQ,hG0,hchart⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_physical_smooth_coordinate_chart e₀ k hr a (hreg a hra)
  let S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) := OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k
  have hSC : IsCompact (closure S) := OAI.Analysis.PDE.Elliptic.isCompact_closure_positiveIsometryHalfPatch e₀ k
  obtain ⟨hball,hGK,hGΩ,hboundary⟩ := physical_positive_chart_properties e₀ k hra hc G
    (fun z hz => (hchart z hz).2)
  obtain ⟨ρ,hρ,hestimate⟩ := OAI.Analysis.PDE.Elliptic.nonlinear_physical_boundary_third_estimate hn e₀ k r hr.continuous a hra
    hΩK (OAI.Analysis.PDE.Elliptic.isOpen_positiveIsometryHalfPatch e₀ k) (OAI.Analysis.PDE.Elliptic.convex_positiveIsometryHalfPatch e₀ k)
    hSC (OAI.Analysis.PDE.Elliptic.diameter_positiveIsometryHalfPatch e₀ k) (OAI.Analysis.PDE.Elliptic.halfPatch_subset_isometry_closure e₀ k)
    (fun x hx hxk => OAI.Analysis.PDE.Elliptic.positive_halfBall_mem_isometry_patch e₀ k hx hxk)
    G Q (hG.of_le (by simp)) (hQ.of_le (by simp)) hG0
    (hchart 0 (mem_closedBall_self (by norm_num))).1 hGK hGΩ
    (fun z hz => (hchart z (hball hz)).1) hc (fun z hz => (hchart z hz).2)
    B₀ hB₀ d.exponent_pos d.exponent_lt_one d.normBound_pos.le b.coefficientBound_nonneg
    b.gradientBound_pos.le b.lower_pos b.upper_nonneg
  refine ⟨ρ,hρ,?_⟩
  intro ε hε
  obtain ⟨D,hD,hbound⟩ := hestimate ε hε
  refine ⟨D,hD,?_⟩
  intro s T hT
  let p := b.toBoundaryLogSolution hr.continuous hB₀ hF₀ hF₁ e₀ k S G hGΩ hboundary s
  have hpu : p.u = fun y => B₀ y+s.u y := rfl
  obtain ⟨hval,hholder⟩ := hbound p T hT
  exact ⟨hval, fun x hx hrx y hy hry => by
    simpa only [hpu, dist_eq_norm] using hholder x hx hrx y hy hry⟩

end OAI.Analysis.PDE.Schauder
end
end WrapFile1612

noncomputable section WrapFile1629
noncomputable section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformThird1Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformThird1Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformThird2Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformThird2Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformThird3Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformThird3Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.boundary_third_estimate
    (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (hn : 3 ≤ n*4)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r)
    (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    BoundaryThirdPathEstimate d := by
  obtain ⟨b⟩ := nonempty_boundaryThirdPathData e lat hK d (hr.of_le (by simp)) hB₀ hF₀ hF₁
    hrper hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁
  exact b.boundary_estimate hn hr hB₀ hF₀ hF₁ hreg

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.uniform_third_bounds
    (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (hn : 3 ≤ n*4)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ M > 0, ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
      (∀ x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x‖ ≤ M) ∧
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) x-
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) y‖ ≤ M*dist x y^d.exponent) := by
  exact d.uniform_third_bounds_of_boundary e lat hK hn hr.continuous hB₀ hF₀ hF₁
    hrper hBper hbounded (d.boundary_third_estimate e lat hK hn hr hB₀ hF₀ hF₁
      hrper hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_third_bounds_densityPath_lattice
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4 → ℝ} (hr : ContDiff ℝ ∞ r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hbase : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet (n+1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x-r₀ •
        (1 : Matrix (Fin (n+1)) (Fin (n+1)) (Quaternion ℝ)))).PosSemidef) :
    ∃ α M : ℝ, 0 < α ∧ α < 1 ∧ 0 < M ∧
      ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
        (∀ x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x‖ ≤ M) ∧
        (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
          ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) x-
            fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) y‖ ≤ M*dist x y^α) := by
  have hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0} := by
    intro x hx
    change r x ≤ 0
    exact (show r x < 0 from hx).le
  obtain ⟨d⟩ := nonempty_interiorThirdPathData (hΩK := hΩK)
    e lat hK (hr.of_le (by simp)) hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg
    hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨M,hM,hbound⟩ := d.uniform_third_bounds e lat hK (by omega) hr hB₀ hF₀ hF₁
    hrper hBper hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁
  exact ⟨d.exponent,M,d.exponent_pos,d.exponent_lt_one,hM,hbound⟩

end OAI.Analysis.PDE.Schauder
end
end WrapFile1629

noncomputable section WrapFile1630
noncomputable section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore OAI.Analysis.Calculus.SmoothExtension OAI.Analysis.PDE.Schauder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem BanachPathLimit.exists_C3_positive_representative
    (hn : 1 ≤ n) (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {β t : ℝ}
    {s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁}
    (L : BanachPathLimit e lat r B₀ F₀ F₁ hΩD β s t)
    (hthree : ContDiffOn ℝ 3 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)) {x | r x ≤ 0}) :
    ∃ ψ : (CoordinateSpace n 4) → ℝ, ContDiff ℝ 3 ψ ∧ LatticePeriodic e lat ψ ∧
      (∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD β OAI.Analysis.Calculus.Quaternion.fourSlots L.value) x =
          quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) ∧
      (∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) := by
  obtain ⟨ψ,hψ,hψp,hψeq⟩ := OAI.Analysis.Calculus.SmoothExtension.exists_latticePeriodic_extension_regular_sublevel_equiv
    (m := n*4) (by omega) (flattenFourSlots n).symm.toContinuousLinearEquiv e lat hK
    r hr hrp hbounded hreg (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)) L.periodic hthree
  have heq (x : {x | r x ≤ 0}) : ψ x = OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value x := by
    simpa only [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ x.property] using hψeq x x.property
  have hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular r (hr.of_le (by simp)) hreg]
  have hjets := OAI.Analysis.Normed.Function.Holder.C2Holder.classical_extension_derivatives
    (isOpen_lt hr.continuous continuous_const) hclosure L.value ψ
    (hψ.of_le (by norm_num)) heq
  have hfield (x : {x | r x ≤ 0}) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD β OAI.Analysis.Calculus.Quaternion.fourSlots L.value) x =
        quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x :=
    quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots L.value ψ x (hjets.2 x).symm
  refine ⟨ψ,hψ,hψp,hfield,?_⟩
  intro x hx
  rw [← hfield ⟨x,hx⟩]
  exact (L.admissible ⟨x,hx⟩).2

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1630

noncomputable section WrapFile1636
noncomputable section
open Set Module Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseCompactFirstGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseCompactFirstSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseCompactSecondGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseCompactSecondSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.exists_banach_limit_with_norm_convergence
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ 3 r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hslim : Tendsto (fun k => (s k).t) atTop (𝓝 t)) :
    ∃ L : BanachPathLimit e lat r B₀ F₀ F₁ hΩK (d.exponent/2) s t,
      Tendsto (fun k => OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf d.exponent_pos.le (d.jets (s (L.subsequence k))))
        atTop (𝓝 L.value) := by
  have hp (s : SmoothPathSolution e lat r B₀ F₀ F₁) :
      LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value (d.jets s))) :=
    OAI.Analysis.Normed.Function.Holder.latticePeriodic_of_value_eq (hrper.comp (fun t => t ≤ 0)) (d.jets s)
      (fun x => B₀ x+s.u x) (hBper.add s.periodic) (d.jet_value s)
  have hΦ (s : SmoothPathSolution e lat r B₀ F₀ F₁) :=
    And.intro (d.jet_norm s) (And.intro (d.jet_value s)
      (And.intro (d.jet_first s) (And.intro (d.jet_second s) (hp s))))
  obtain ⟨g,φ,hφ,hlim⟩ := exists_densityPath_banach_subsequence e lat hK hr hB₀
    hrper hBper hbounded hreg d.exponent_pos d.normBound_pos.le s d.jets hΦ
  obtain ⟨hgp,hboundary,hadmissible,hpoint⟩ := densityPath_banach_limit_properties
    e lat hr hB₀ hF₀ hF₁ hreg hpos₀ hpos₁ (fun k => s (φ k)) ht
    (hslim.comp hφ.tendsto_atTop)
    (fun k => OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf d.exponent_pos.le (d.jets (s (φ k)))) g hlim
    (fun k x => by
      rw [OAI.Analysis.Normed.Function.Holder.C2Holder.value_lowerHalf]
      exact d.jet_value (s (φ k)) x)
    (fun k x => by
      rw [OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf]
      exact d.jet_second (s (φ k)) x)
    (fun k => by
      rw [OAI.Analysis.Normed.Function.Holder.C2Holder.value_lowerHalf]
      exact hp (s (φ k)))
  exact ⟨⟨g,hgp,hboundary,hadmissible,φ,hφ,hpoint⟩,hlim⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1636

noncomputable section WrapFile1860
noncomputable section
open Set Module Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseClosedFirstGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseClosedFirstSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseClosedSecondGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseClosedSecondSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseClosedThirdGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseClosedThirdSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem BanachPathLimit.contDiffOn_three_fixed_data
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    {s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁} {t β : ℝ}
    (L : BanachPathLimit e lat r B₀ F₀ F₁ hΩK β s t) :
    ContDiffOn ℝ 3 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)) {x | r x ≤ 0} := by
  exact L.contDiffOn_three_closed_of_boundary (by omega) e lat hK d
    (hr.of_le (by simp)) hB₀ hF₀ hF₁ hrper hBper hbounded hreg
    (d.boundary_third_estimate e lat hK (by omega) hr hB₀ hF₀ hF₁
      hrper hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1860

noncomputable section WrapFile1861
noncomputable section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Schauder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseFamilyFirstGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseFamilyFirstSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseFamilySecondGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseFamilySecondSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseFamilyThirdGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseFamilyThirdSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def HasC3CompactLimit
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁) : Prop :=
    ∃ (φ : ℕ → ℕ) (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (d.exponent/2)) (ψ : (CoordinateSpace (n+1) 4) → ℝ),
      StrictMono φ ∧
      Tendsto (fun k => OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf d.exponent_pos.le (d.jets (s (φ k)))) atTop (𝓝 g) ∧
      ContDiff ℝ 3 ψ ∧ LatticePeriodic e lat ψ ∧
      LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)) ∧
      (∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK (d.exponent/2) OAI.Analysis.Calculus.Quaternion.fourSlots g) x =
          quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) ∧
      (∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.exists_C3_compact_limit
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁) : HasC3CompactLimit e lat d s := by
  obtain ⟨t,ht,σ,hσ,hσlim⟩ := isCompact_Icc.tendsto_subseq (fun k => (s k).parameter)
  obtain ⟨L,hLlim⟩ := OAI.Analysis.PDE.Dirichlet.InteriorThirdPathData.exists_banach_limit_with_norm_convergence
    (n := n) (hΩK := hΩK) e lat hK d
    (hr.of_le (by simp)) hB₀ hF₀ hF₁ hrper hBper hbounded hreg hpos₀ hpos₁
    (fun k => s (σ k)) (t := t) ht hσlim
  have hthird := L.contDiffOn_three_fixed_data e lat hK d hr hB₀ hF₀ hF₁
    hrper hBper hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁
  obtain ⟨ψ,hψ,hψp,hfield,hpos⟩ := L.exists_C3_positive_representative
    (by omega) e lat hK hr hrper hbounded hreg hthird
  exact ⟨σ ∘ L.subsequence,L.value,ψ,hσ.comp L.strict,hLlim,hψ,hψp,L.periodic,hfield,hpos⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1861

noncomputable section WrapFile1654
noncomputable section
open Set Module
open scoped BoundedContinuousFunction ContDiff
open OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance lowerJets1Group : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance lowerJets1Space : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance lowerJets2Group : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance lowerJets2Space : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance lowerJets3Group : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance lowerJets3Space : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

namespace OAI.Analysis.PDE.Dirichlet
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_holder_field_of_continuous_bounds {X F : Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α M : ℝ} (hα : 0 ≤ α) (hM : 0 ≤ M)
    (f : X → F) (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ M)
    (hh : ∀ x y, ‖f x-f y‖ ≤ M*dist x y^α) :
    ∃ U : OAI.Analysis.Normed.Function.Holder.HolderMap X F α, (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U x=f x) ∧ ‖U‖ ≤ M := by
  let v : X →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup f hf M hb
  let U := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα v hh
  refine ⟨U, fun _ => rfl, ?_⟩
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα v hM hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM _) le_rfl)

end OAI.Analysis.PDE.Dirichlet
namespace OAI.Analysis.PDE.Schauder
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.uniform_lower_jet_fields
    (hn : 1 ≤ n) (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ R > 0, ∀ s : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ (U1 : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((CoordinateSpace n 4) →L[ℝ] ℝ) d.exponent)
        (U2 : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) d.exponent)
        (U3 : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) d.exponent),
        ‖U1‖ ≤ R ∧ ‖U2‖ ≤ R ∧ ‖U3‖ ≤ R ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U1 x = fderiv ℝ (fun y => B₀ y+s.u y) x) ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U2 x = fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y)) x) ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U3 x =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x) := by
  obtain ⟨C,hC,hgrad⟩ := OAI.Analysis.Normed.Function.Holder.C2Holder.exists_uniform_periodic_gradient_field (by omega)
    e lat hK hr hrp hbounded hreg hΩK d.exponent_pos d.exponent_lt_one.le
  obtain ⟨M,hM,hthird⟩ := d.uniform_third_bounds e lat hK (by omega) hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁
  have hdN := d.normBound_pos
  let R := 1+C*d.normBound+d.normBound+M
  have hR : 0 < R := by dsimp [R]; positivity
  have h1R : C*d.normBound ≤ R := by
    dsimp [R]
    linarith only [hdN.le,hM.le]
  have h2R : d.normBound ≤ R := by
    dsimp [R]
    linarith only [mul_nonneg hC.le hdN.le,hM.le]
  have h3R : M ≤ R := by
    dsimp [R]
    linarith only [mul_nonneg hC.le hdN.le,hdN.le]
  refine ⟨R,hR,?_⟩
  intro s
  have hjp : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value (d.jets s))) :=
    OAI.Analysis.Normed.Function.Holder.latticePeriodic_of_value_eq (hrp.comp (fun t => t ≤ 0)) (d.jets s)
      (fun y => B₀ y+s.u y) (hBp.add s.periodic) (d.jet_value s)
  obtain ⟨U1,hU1,hU1n⟩ := hgrad (d.jets s) hjp
  let U2 := OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM (d.jets s)
  have hU2n : ‖U2‖ ≤ d.normBound :=
    (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_hessianCLM_apply_le (d.jets s)).trans (d.jet_norm s)
  let f3 := fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y)))
  have hf3 : Continuous f3 := by
    exact ((((hB₀.add s.smooth).fderiv_right (m := 3) (by norm_num)).fderiv_right
      (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).continuous
  obtain ⟨U3,eU3,hU3n⟩ := exists_holder_field_of_continuous_bounds d.exponent_pos.le hM.le
    (fun x : {x | r x ≤ 0} => f3 x) (hf3.comp continuous_subtype_val)
    (fun x => (hthird s).1 x x.property)
    (fun x y => (hthird s).2 x x.property y y.property)
  refine ⟨U1,U2,U3,?_,?_,?_,?_,?_,eU3⟩
  · exact (hU1n.trans (mul_le_mul_of_nonneg_left (d.jet_norm s) hC.le)).trans h1R
  · exact hU2n.trans h2R
  · exact hU3n.trans h3R
  · intro x
    rw [hU1]
    exact d.jet_first s x
  · exact d.jet_second s

end OAI.Analysis.PDE.Schauder
end
end WrapFile1654

noncomputable section WrapFile1850
noncomputable section
open Set Module
open scoped BoundedContinuousFunction ContDiff
open OAI.Analysis.PDE.Dirichlet
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance psG1 : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance psS1 : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance psG2 : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance psS2 : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance psG3 : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance psS3 : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance psV1 : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance psW1 : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance psV2 : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance psW2 : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance psV3 : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance psW3 : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.uniform_second_field_forcing
    (hn : 1 ≤ n) (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (T S : (CoordinateSpace n 4) → (CoordinateSpace n 4)) (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 4 S)
    (hTp : LatticePeriodic e lat T) (hSp : LatticePeriodic e lat S) :
    ∃ C > 0, ∀ s : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ F : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ℝ d.exponent,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = mooreSecondFieldForcing (fun y => B₀ y+s.u y)
          (densityPath F₀ F₁ s.t) T S x) ∧ ‖F‖ ≤ C := by
  obtain ⟨R0,hR0,hjet⟩ := d.uniform_lower_jet_fields hn e lat hK hr hB₀
    (hF₀.of_le (by norm_num)) (hF₁.of_le (by norm_num)) hrp hBp hp₀ hp₁
    hbounded hne hreg hpos₀ hpos₁
  obtain ⟨RT,hRT,T0,T1,T2,T3,nT0,nT1,nT2,nT3,eT0,eT1,eT2,eT3⟩ :=
    exists_periodic_field_four_jets e lat hK hr.continuous hrp hbounded T hT hTp
      d.exponent_pos.le d.exponent_lt_one.le
  obtain ⟨RS,hRS,S0,S1,S2,S3,nS0,nS1,nS2,nS3,eS0,eS1,eS2,eS3⟩ :=
    exists_periodic_field_four_jets e lat hK hr.continuous hrp hbounded S hS hSp
      d.exponent_pos.le d.exponent_lt_one.le
  obtain ⟨RF,hRF,hF2⟩ := exists_densityPath_hessian_holder e lat hK hr.continuous hrp hbounded
    F₀ F₁ hF₀ hF₁ hp₀ hp₁ d.exponent_pos.le d.exponent_lt_one.le
  let R := R0+RT+RS+RF+d.densityBound
  have hdB := d.densityBound_nonneg
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have h0R : R0 ≤ R := by dsimp [R]; linarith
  have hTR : RT ≤ R := by dsimp [R]; linarith
  have hSR : RS ≤ R := by dsimp [R]; linarith
  have hFR : RF ≤ R := by dsimp [R]; linarith
  have hBR : d.densityBound ≤ R := by dsimp [R]; linarith
  obtain ⟨C,hC,hsource⟩ := exists_uniform_moore_second_source_bound (n := n)
    (X := {x | r x ≤ 0}) d.exponent_pos.le hR
  refine ⟨C+1,by linarith,?_⟩
  intro s
  obtain ⟨U1,U2,U3,nU1,nU2,nU3,eU1,eU2,eU3⟩ := hjet s
  obtain ⟨H2,eH2,nH2⟩ := hF2 s.t s.parameter
  have hf : ContDiff ℝ 2 (densityPath F₀ F₁ s.t) :=
    contDiff_densityPath (hF₀.of_le (by norm_num)) (hF₁.of_le (by norm_num)) s.t
  obtain ⟨H1,eH1,nH1⟩ := exists_holder_field_of_continuous_bounds d.exponent_pos.le hdB
    (fun x : {x | r x ≤ 0} => fderiv ℝ (densityPath F₀ F₁ s.t) x)
    ((hf.continuous_fderiv (by norm_num)).comp continuous_subtype_val)
    (fun x => d.density_norm s.t s.parameter x x.property)
    (fun x y => d.density_holder s.t s.parameter x x.property y y.property)
  obtain ⟨F,eF,nF⟩ := hsource (fun y => B₀ y+s.u y) (densityPath F₀ F₁ s.t) T S
    ((hB₀.add s.smooth).of_le (by norm_num)) hf (hT.of_le (by norm_num)) Subtype.val
    ⟨U1,U2,U3,T0,T1,T2,T3,S0,S1,S2,H1,H2⟩
    ⟨nU1.trans h0R,nU2.trans h0R,nU3.trans h0R,
      nT0.trans hTR,nT1.trans hTR,nT2.trans hTR,nT3.trans hTR,
      nS0.trans hSR,nS1.trans hSR,nS2.trans hSR,nH1.trans hBR,nH2.trans hFR⟩
    ⟨eU1,eU2,eU3,eT0,eT1,eT2,eT3,eS0,eS1,eS2,eH1,eH2⟩
  exact ⟨F,eF,nF.trans (by linarith)⟩

end OAI.Analysis.PDE.Schauder
end
end WrapFile1850

noncomputable section WrapFile1856
noncomputable section
open Set Module
open scoped BoundedContinuousFunction ContDiff
open OAI.Analysis.PDE.Dirichlet
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pbG1 : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pbS1 : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pbG2 : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pbS2 : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pbV1 : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pbW1 : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pbV2 : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pbW2 : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.uniform_second_background_forcing
    (hn : 1 ≤ n) (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (T S : (CoordinateSpace n 4) → (CoordinateSpace n 4)) (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 4 S)
    (hTp : LatticePeriodic e lat T) (hSp : LatticePeriodic e lat S) :
    ∃ C > 0, ∀ s : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ F : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := d.exponent) e lat,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value F.val x = mooreSecondBackgroundForcing
          (fun y => B₀ y+s.u y) B₀ (densityPath F₀ F₁ s.t) T S x) ∧ ‖F‖ ≤ C := by
  obtain ⟨C,hC,hsource⟩ := d.uniform_second_field_forcing hn e lat hK hr
    (hB₀.of_le (by norm_num)) hF₀ hF₁ hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁ T S hT hS hTp hSp
  let w := OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative B₀ T) S
  have hw : ContDiff ℝ 3 w := OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative
    (OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hB₀ hT (by norm_num)) (hS.of_le (by norm_num)) (by norm_num)
  have hwp : LatticePeriodic e lat w := (hBp.fieldDerivative hTp).fieldDerivative hSp
  obtain ⟨W,eW⟩ := exists_periodic_holder_field e lat hK hr.continuous hrp hbounded
    (fderiv ℝ (fderiv ℝ w)) ((hw.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num))
    hwp.fderiv.fderiv d.exponent_pos.le d.exponent_lt_one.le
  let R := d.normBound+‖W‖
  have hdN := d.normBound_pos
  have hR : 0 ≤ R := add_nonneg hdN.le (norm_nonneg W)
  obtain ⟨B,hB,htrace⟩ := exists_moore_trace_holder_bound (n := n)
    (X := {x | r x ≤ 0}) d.exponent_pos.le hR
  refine ⟨C+B,add_pos_of_pos_of_nonneg hC hB,?_⟩
  intro s
  obtain ⟨F,eF,nF⟩ := hsource s
  let U2 := OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM (d.jets s)
  have nU2 : ‖U2‖ ≤ R := ((OAI.Analysis.Normed.Function.Holder.C2Holder.norm_hessianCLM_apply_le (d.jets s)).trans
    (d.jet_norm s)).trans (le_add_of_nonneg_right (norm_nonneg W))
  have nW : ‖W‖ ≤ R := le_add_of_nonneg_left hdN.le
  obtain ⟨G,eG,nG⟩ := htrace U2 W nU2 nW
  have eH : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (F-G) x =
      mooreSecondBackgroundForcing (fun y => B₀ y+s.u y) B₀ (densityPath F₀ F₁ s.t) T S x := by
    intro x
    change OAI.Analysis.Normed.Function.Holder.HolderMap.value F x - OAI.Analysis.Normed.Function.Holder.HolderMap.value G x = _
    rw [eF,eG]
    have hU2 : OAI.Analysis.Normed.Function.Holder.HolderMap.value U2 x =
        fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y)) x := d.jet_second s x
    rw [hU2,eW,mooreTraceJetExpression_actual]
    rfl
  have hperiodic := periodic_mooreSecondBackgroundForcing (hBp.add s.periodic) hBp
    (densityPath_periodic e lat hp₀ hp₁ s.t) hTp hSp
  have hp : F-G ∈ OAI.Analysis.Normed.Function.Holder.latticeHolder (K := {x | r x ≤ 0}) (α := d.exponent) e lat :=
    latticePeriodic_restriction_zeroExtension e lat (hrp.comp (fun t => t ≤ 0))
      _ hperiodic (OAI.Analysis.Normed.Function.Holder.HolderMap.value (F-G)) eH
  refine ⟨⟨F-G,hp⟩,eH,?_⟩
  exact (norm_sub_le F G).trans (add_le_add nF nG)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1856

noncomputable section WrapFile1656
noncomputable section
open Set Module
open scoped ContDiff BoundedContinuousFunction
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Elliptic

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
namespace Inst_flG1
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance flG1 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] ℝ) := inferInstance
end Inst_flG1
open scoped Inst_flG1
namespace Inst_flS1
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance flS1 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance
end Inst_flS1
open scoped Inst_flS1
namespace Inst_flG2
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance flG2 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
end Inst_flG2
open scoped Inst_flG2
namespace Inst_flS2
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance flS2 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
end Inst_flS2
open scoped Inst_flS2
namespace Inst_flG3
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance flG3 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
end Inst_flG3
open scoped Inst_flG3
namespace Inst_flS3
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance flS3 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
end Inst_flS3
open scoped Inst_flS3
namespace Inst_flG4
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance flG4 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
end Inst_flG4
open scoped Inst_flG4
namespace Inst_flS4
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance flS4 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
end Inst_flS4
open scoped Inst_flS4

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_holder_field_half_of_bounds {X F : Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α M : ℝ} (hα : 0 ≤ α) (hM : 0 ≤ M)
    (f : X → F) (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ M)
    (hh : ∀ x y, ‖f x-f y‖ ≤ M*dist x y^α) :
    ∃ U : OAI.Analysis.Normed.Function.Holder.HolderMap X F (α/2), (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U x=f x) ∧ ‖U‖ ≤ 2*M := by
  obtain ⟨U,eU,hU⟩ := exists_holder_field_of_continuous_bounds hα hM f hf hb hh
  exact ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.lowerHalf hα U,
    fun x => by
      rw [OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf]
      exact eU x,
    (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_lowerHalf_le_twice hα U).trans
      (mul_le_mul_of_nonneg_left hU (by norm_num))⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem BanachPathLimit.contDiffOn_four_closed_of_holder_fields
    (hn : 1 ≤ n) {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    {β t : ℝ} {s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁}
    (L : BanachPathLimit e lat r B₀ F₀ F₁ hΩK β s t)
    (hr : ContDiff ℝ 3 r) (hB₀ : ContDiff ℝ 4 B₀)
    (hreg : ∀ x, r x=0 → fderiv ℝ r x ≠ 0)
    {γ M₃ M₄ : ℝ} (hγ : 0 < γ) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄)
    (hthird : ∀ a : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) γ,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+a.u y))) x) ∧ ‖T‖ ≤ M₃)
    (hfourth : ∀ a : SmoothPathSolution e lat r B₀ F₀ F₁,
      OAI.Analysis.PDE.Elliptic.HasFourthHolderBound {x | r x ≤ 0} γ (fun y => B₀ y+a.u y) M₄) :
    ContDiffOn ℝ 4 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)) {x | r x ≤ 0} := by
  have h₀ : ∀ j x, r x ≤ 0 → ‖B₀ x+(s j).u x‖ ≤ d.normBound := by
    intro j x hx
    rw [← d.jet_value (s j) ⟨x,hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.value (d.jets (s j))).norm_coe_le_norm _).trans
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le _).trans (d.jet_norm _))
  have h₁ : ∀ j x, r x ≤ 0 →
      ‖fderiv ℝ (fun y => B₀ y+(s j).u y) x‖ ≤ d.normBound := by
    intro j x hx
    rw [← d.jet_first (s j) ⟨x,hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (d.jets (s j))).norm_coe_le_norm _).trans
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le _).trans (d.jet_norm _))
  have h₂ : ∀ j x, r x ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y)) x‖ ≤ d.normBound := by
    intro j x hx
    rw [← d.jet_second (s j) ⟨x,hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le (OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM (d.jets (s j))) _).trans
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.norm_hessianCLM_apply_le _).trans (d.jet_norm _))
  apply L.contDiffOn_four_closed hn hr hB₀ hreg hγ
    d.normBound_pos.le d.normBound_pos.le hM₃ hM₄ h₀ h₁ h₂
  · intro j x hx
    obtain ⟨T,eT,hT⟩ := hthird (s j)
    rw [← eT ⟨x,hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le T _).trans hT
  · intro j x hx
    obtain ⟨T,eT,hT⟩ := hfourth (s j)
    rw [← eT ⟨x,hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le T _).trans hT
  · intro j x hx y hy
    obtain ⟨T,eT,hT⟩ := hthird (s j)
    rw [← eT ⟨x,hx⟩,← eT ⟨y,hy⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le T _ _).trans
      (mul_le_mul_of_nonneg_right hT (Real.rpow_nonneg dist_nonneg _))
  · intro j x hx y hy
    obtain ⟨T,eT,hT⟩ := hfourth (s j)
    rw [← eT ⟨x,hx⟩,← eT ⟨y,hy⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le T _ _).trans
      (mul_le_mul_of_nonneg_right hT (Real.rpow_nonneg dist_nonneg _))

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1656

noncomputable section WrapFile1858
noncomputable section
open Set Module
open scoped ContDiff
open OAI.Analysis.PDE.Dirichlet
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.uniform_second_background_forcing_half
    (hn : 1 ≤ n) (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (T S : (CoordinateSpace n 4) → (CoordinateSpace n 4)) (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 4 S)
    (hTp : LatticePeriodic e lat T) (hSp : LatticePeriodic e lat S) :
    ∃ C > 0, ∀ s : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ F : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := d.exponent/2) e lat,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value F.val x = mooreSecondBackgroundForcing
          (fun y => B₀ y+s.u y) B₀ (densityPath F₀ F₁ s.t) T S x) ∧ ‖F‖ ≤ C := by
  obtain ⟨C,hC,hF⟩ := d.uniform_second_background_forcing hn e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁ T S hT hS hTp hSp
  refine ⟨2*C,by positivity,?_⟩
  intro s
  obtain ⟨F,eF,nF⟩ := hF s
  exact ⟨F.lowerHalf d.exponent_pos.le,
    fun x => by
      rw [OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf]
      exact eF x,
    (F.norm_lowerHalf_le_twice d.exponent_pos.le).trans (by linarith only [nF])⟩

end OAI.Analysis.PDE.Schauder
end
end WrapFile1858

noncomputable section WrapFile1657
noncomputable section
open Set Module
open scoped ContDiff
open OAI.Analysis.PDE.Dirichlet
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
open scoped OAI.Analysis.PDE.Dirichlet.Inst_flG1 OAI.Analysis.PDE.Dirichlet.Inst_flS1 OAI.Analysis.PDE.Dirichlet.Inst_flG2 OAI.Analysis.PDE.Dirichlet.Inst_flS2 OAI.Analysis.PDE.Dirichlet.Inst_flG3 OAI.Analysis.PDE.Dirichlet.Inst_flS3

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.uniform_third_holder_fields_half
    (hn : 1 ≤ n) (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x=0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ M > 0, ∀ a : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) (d.exponent/2),
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+a.u y))) x) ∧ ‖T‖ ≤ M := by
  obtain ⟨R,hR,hthird⟩ := d.uniform_third_bounds e lat hK (by omega) hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁
  refine ⟨2*R,mul_pos (by norm_num) hR,?_⟩
  intro a
  let f3 := fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+a.u y)))
  have hf3 : Continuous f3 := by
    exact ((((hB₀.add a.smooth).fderiv_right (m := 3) (by norm_num)).fderiv_right
      (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).continuous
  exact exists_holder_field_half_of_bounds d.exponent_pos.le hR.le
    (fun x : {x | r x ≤ 0} => f3 x) (hf3.comp continuous_subtype_val)
    (fun x => (hthird a).1 x x.property)
    (fun x y => (hthird a).2 x x.property y y.property)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1657

noncomputable section WrapFile1878
noncomputable section
open Set Module
open scoped ContDiff
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Elliptic

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
open scoped OAI.Analysis.PDE.Dirichlet.Inst_flG1 OAI.Analysis.PDE.Dirichlet.Inst_flS1 OAI.Analysis.PDE.Dirichlet.Inst_flG2 OAI.Analysis.PDE.Dirichlet.Inst_flS2 OAI.Analysis.PDE.Dirichlet.Inst_flG3 OAI.Analysis.PDE.Dirichlet.Inst_flS3

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.uniform_subtracted_chart_jets
    (hn : 1 ≤ n) (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (G : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hG : ContDiff ℝ 4 G)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hS : IsOpen S) (hSc : Convex ℝ S) (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (hGK : MapsTo G (closure S) {x | r x ≤ 0}) (hGΩ : MapsTo G S {x | r x < 0}) :
    ∃ N > 0, ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
      OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn (s.u ∘ G) (closure S) (d.exponent/2) N ∧
      ∃ D : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) (d.exponent/2),
        (∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (s.u ∘ G))) x) ∧ ‖D‖ ≤ N := by
  have hα : 0 ≤ d.exponent/2 := (half_pos d.exponent_pos).le
  have hα1 : d.exponent/2 ≤ 1 := by linarith [d.exponent_lt_one]
  have hd : 0 < d.normBound := d.normBound_pos
  obtain ⟨R,hR,hthird⟩ := d.uniform_third_holder_fields_half hn e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁
  choose T hT hTn using hthird
  let U := fun s => OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf d.exponent_pos.le (d.jets s)
  have hUn (s) : ‖U s‖ ≤ 2*d.normBound :=
    (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_lowerHalf_le_twice d.exponent_pos.le (d.jets s)).trans
      (mul_le_mul_of_nonneg_left (d.jet_norm s) (by norm_num))
  have hU₀ s : ∀ x, OAI.Analysis.Normed.Function.Holder.C2Holder.value (U s) x = B₀ x+s.u x := by
    simpa only [U,OAI.Analysis.Normed.Function.Holder.C2Holder.value_lowerHalf] using d.jet_value s
  have hU₁ s : ∀ x, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (U s) x = fderiv ℝ (fun y => B₀ y+s.u y) x := by
    simpa only [U,OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_lowerHalf] using d.jet_first s
  have hU₂ s : ∀ x, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (U s) x =
      fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y)) x := by
    simpa only [U,OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf] using d.jet_second s
  obtain ⟨N,hN,hout⟩ := OAI.Analysis.PDE.Elliptic.uniform_subtracted_chart_jets_of_fields hΩK hS hSc hcompact hdiam
    hG hGK hGΩ B₀ hB₀ hα hα1 (by positivity : 0 ≤ 2*d.normBound) hR.le
    (fun s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁ => fun y => B₀ y+s.u y)
    (fun s => (hB₀.add s.smooth).of_le (by norm_num)) U hUn hU₀ hU₁ hU₂ T hTn hT
  refine ⟨N,hN,?_⟩
  intro s
  have hsub : (fun z => (B₀ (G z)+s.u (G z))-B₀ (G z)) = s.u ∘ G := by
    funext z; dsimp only [Function.comp_apply]; ring
  simpa only [hsub] using hout s

end OAI.Analysis.PDE.Schauder
end
end WrapFile1878

noncomputable section WrapFile1637
noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance continuityClosedFirstGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance continuityClosedFirstSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance continuityClosedSecondGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance continuityClosedSecondSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def HasC4PathLimits
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) : Prop :=
  ∀ {s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁} {t : ℝ}
    (L : BanachPathLimit e lat r B₀ F₀ F₁ hΩK (d.exponent/2) s t),
    ContDiffOn ℝ 4 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)) {x | r x ≤ 0}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.sequentially_closed_of_C4_limits
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hfour : HasC4PathLimits e lat d)
    (s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hlim : Tendsto (fun k => (s k).t) atTop (𝓝 t)) :
    SmoothPathSolvable e lat r B₀ F₀ F₁ t := by
  obtain ⟨L,_⟩ := OAI.Analysis.PDE.Dirichlet.InteriorThirdPathData.exists_banach_limit_with_norm_convergence
    (n := n) (hΩK := hΩK) e lat hK d (hr.of_le (by simp)) hB₀ hF₀ hF₁
    hrper hBper hbounded hreg hpos₀ hpos₁ s ht hlim
  obtain ⟨S,hS,_⟩ := L.exists_smoothPathSolution_of_closed_contDiff
    (by omega) e lat hK hr hrper hbounded hreg hB₀ hBper ht (hfour L)
  exact ⟨S,hS⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1637

noncomputable section WrapFile1658
noncomputable section
open Set Module
open scoped ContDiff BoundedContinuousFunction
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Elliptic

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
open scoped Inst_flG1 Inst_flS1 Inst_flG2 Inst_flS2 Inst_flG3 Inst_flS3 Inst_flG4 Inst_flS4

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem BanachPathLimit.contDiffOn_four_closed_of_uniform_fourth
    (hn : 1 ≤ n) {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    {β t : ℝ} {s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁}
    (L : BanachPathLimit e lat r B₀ F₀ F₁ hΩK β s t)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x=0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hfourth : ∃ M > 0, ∀ a : SmoothPathSolution e lat r B₀ F₀ F₁,
      OAI.Analysis.PDE.Elliptic.HasFourthHolderBound {x | r x ≤ 0} (d.exponent/2) (fun y => B₀ y+a.u y) M) :
    ContDiffOn ℝ 4 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)) {x | r x ≤ 0} := by
  obtain ⟨R,hR,hthird⟩ := d.uniform_third_holder_fields_half hn e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁
  obtain ⟨M,hM,hfourth⟩ := hfourth
  exact L.contDiffOn_four_closed_of_holder_fields hn d (hr.of_le (by simp)) hB₀ hreg
    (half_pos d.exponent_pos) hR.le hM.le hthird hfourth

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1658

noncomputable section WrapFile1659
noncomputable section
open Set Module
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Elliptic

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasC4PathLimits_of_uniform_fourth
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hfourth : ∃ M > 0, ∀ a : SmoothPathSolution e lat r B₀ F₀ F₁,
      OAI.Analysis.PDE.Elliptic.HasFourthHolderBound {x | r x ≤ 0} (d.exponent/2) (fun y => B₀ y+a.u y) M) :
    HasC4PathLimits e lat d := by
  intro s t L
  exact L.contDiffOn_four_closed_of_uniform_fourth (by omega) hK d hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁ hfourth

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1659

noncomputable section WrapFile0699
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def timeSpaceSplit (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s ≃L[ℝ]
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s where
    toEquiv := (OAI.Analysis.PDE.Green.timeSpaceEquiv n s).toEquiv
    map_add' := by
      intro x y
      change OAI.Analysis.PDE.Green.timeSpaceEquiv n s (x + y) = OAI.Analysis.PDE.Green.timeSpaceEquiv n s x + OAI.Analysis.PDE.Green.timeSpaceEquiv n s y
      apply Prod.ext
      · simp only [Prod.fst_add, OAI.Analysis.PDE.Green.timeSpaceEquiv_fst, map_add]
      · ext ⟨i, α⟩
        simp only [OAI.Analysis.PDE.Green.timeSpaceEquiv_snd_apply, PiLp.add_apply, Prod.snd_add]
    map_smul' := by
      intro c x
      change OAI.Analysis.PDE.Green.timeSpaceEquiv n s (c • x) = c • OAI.Analysis.PDE.Green.timeSpaceEquiv n s x
      apply Prod.ext
      · simp only [Prod.smul_fst, OAI.Analysis.PDE.Green.timeSpaceEquiv_fst, map_smul]
      · ext ⟨i, α⟩
        simp only [OAI.Analysis.PDE.Green.timeSpaceEquiv_snd_apply, PiLp.smul_apply, Prod.smul_snd]
    continuous_toFun := by
      change Continuous (fun x => OAI.Analysis.PDE.Green.timeSpaceEquiv n s x)
      apply Continuous.prodMk
      · change Continuous (fun x => (OAI.Analysis.PDE.Green.timeSpaceEquiv n s x).1)
        simpa only [OAI.Analysis.PDE.Green.timeSpaceEquiv_fst] using (OAI.Analysis.PDE.Green.timeProjection n s).continuous
      · apply (PiLp.continuous_toLp 2 (fun _ : Fin n × Fin s => ℝ)).comp
        apply continuous_pi
        intro ⟨i, α⟩
        change Continuous (fun x => (OAI.Analysis.PDE.Green.timeSpaceEquiv n s x).2 (i, α))
        simpa only [OAI.Analysis.PDE.Green.timeSpaceEquiv_snd_apply] using
          (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) × Fin s => ℝ) (i.succ, α))
    continuous_invFun := by
      change Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s =>
        (OAI.Analysis.PDE.Green.timeSpaceEquiv n s).symm (p.1, p.2))
      simpa only [OAI.Analysis.PDE.Green.timeSpaceEquiv_symm_apply] using OAI.Analysis.PDE.Green.continuous_fiberEmbedding n s

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem timeSpaceSplit_fst (n s : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
    (timeSpaceSplit n s x).1 = OAI.Analysis.PDE.Green.timeProjection n s x := OAI.Analysis.PDE.Green.timeSpaceEquiv_fst n s x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem timeSpaceSplit_symm (n s : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    (timeSpaceSplit n s).symm (z, y) = OAI.Analysis.PDE.Green.fiberEmbedding n s z y := OAI.Analysis.PDE.Green.timeSpaceEquiv_symm_apply n s z y

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fullPhysicalSplit (d : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 ≃L[ℝ]
    (Fin (d + 1) → ℝ) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ)) :=
  (timeSpaceSplit (d + 1) 3).trans
    (((ContinuousLinearEquiv.refl ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)).prodCongr (physicalSpatialSplit d)).trans
    ((ContinuousLinearEquiv.prodAssoc ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (Fin (d + 1) → ℝ)
      (Option (Fin d) → ℂ)).symm.trans
    (((ContinuousLinearEquiv.prodComm ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (Fin (d + 1) → ℝ)).prodCongr
      (ContinuousLinearEquiv.refl ℝ (Option (Fin d) → ℂ))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ (Fin (d + 1) → ℝ) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
      (Option (Fin d) → ℂ)))))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullPhysicalSplit_snd_fst (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    (fullPhysicalSplit d x).2.1 = OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x := OAI.Analysis.PDE.Green.timeSpaceEquiv_fst _ _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullPhysicalSplit_symm (d : ℕ) (p : Fin (d + 1) → ℝ)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (q : Option (Fin d) → ℂ) :
    (fullPhysicalSplit d).symm (p, z, q) =
      OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (OAI.Analysis.PDE.Green.physicalSpatialEmbedding d p q) := OAI.Analysis.PDE.Green.timeSpaceEquiv_symm_apply _ _ _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullPhysicalSplit_fullProjection (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    OAI.Analysis.PDE.Green.fullPhysicalProjection d x =
      (OAI.Analysis.PDE.Green.energyComplexTime (fullPhysicalSplit d x).2.1, (fullPhysicalSplit d x).2.2) := by
  obtain ⟨⟨p, z, q⟩, rfl⟩ := (fullPhysicalSplit d).symm.surjective x
  rw [ContinuousLinearEquiv.apply_symm_apply, fullPhysicalSplit_symm,
    OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, OAI.Analysis.PDE.Green.physicalSpatialProjection_embedding]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullPhysicalSplit_period {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (j : Fin (d + 1)) :
    (fullPhysicalSplit d).symm (packetSpatialBasis R j, 0) = physicalCellPeriod c R j := by
  rw [show (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ)) = (0, 0) from rfl,
    fullPhysicalSplit_symm, ← physicalSpatialSplit_symm, packetSpatialBasis_period]
  rw [spatial_coordinateVector_eq_packetEmbedding, spatialPacketEmbedding_lattice]
  have he := fiberEmbedding_add_packetEmbedding_real (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) ((100 : ℝ) • R (EuclideanSpace.single (finSuccEquiv d j) 1))
  have hz : OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 0 0 = 0 := by
    ext ⟨i, α⟩
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp only [OAI.Analysis.PDE.Green.fiberEmbedding_apply_zero, OAI.Analysis.PDE.Green.fiberEmbedding_apply_succ, PiLp.zero_apply]
  simpa only [zero_add, hz, zero_sub, physicalCellPeriod_eq] using he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticePeriodic_full_of_cell_period {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hp : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R j) = u x) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (fullPhysicalSplit d) (packetSpatialBasis R) u := by
  apply latticePeriodic_of_basis_periods
  intro j
  rw [fullPhysicalSplit_period c R j]
  exact hp j

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cell_period_of_latticePeriodic_full {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (fullPhysicalSplit d) (packetSpatialBasis R) u)
    (j : Fin (d + 1)) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    u (x + physicalCellPeriod c R j) = u x := by
  let z : Submodule.span ℤ (range (packetSpatialBasis R)) :=
    ⟨packetSpatialBasis R j, Submodule.subset_span (mem_range_self j)⟩
  have he : x + physicalCellPeriod c R j = (fullPhysicalSplit d).symm
      (((fullPhysicalSplit d) x).1 + (z : Fin (d + 1) → ℝ), ((fullPhysicalSplit d) x).2) := by
    rw [← fullPhysicalSplit_period c R j]
    apply (fullPhysicalSplit d).injective
    simp only [map_add, ContinuousLinearEquiv.apply_symm_apply]
    ext <;> simp [z]
  rw [he]
  exact hp x z

end OAI.Analysis.PDE.Concentration
end
end WrapFile0699
