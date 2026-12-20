import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part027
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part029

noncomputable section WrapFile0874
open Set Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complex_posSemidef_of_tendsto {ι : Type*} [Fintype ι]
    {A : ℕ → Matrix ι ι ℂ} {B : Matrix ι ι ℂ}
    (h : Tendsto A atTop (𝓝 B)) (hpos : ∀ k, (A k).PosSemidef) : B.PosSemidef := by
  have hh : Continuous (fun M : Matrix ι ι ℂ ↦ Mᴴ) := by fun_prop
  have hherm : B.IsHermitian := by
    apply tendsto_nhds_unique (hh.continuousAt.tendsto.comp h)
    change Tendsto (fun k ↦ (A k)ᴴ) atTop (𝓝 B)
    have he (k) : (A k)ᴴ = A k := (hpos k).isHermitian
    simpa only [he] using h
  refine ⟨hherm, ?_⟩
  intro z
  have hz : Continuous (fun M : Matrix ι ι ℂ ↦
      z.sum fun i zi ↦ z.sum fun j zj ↦ star zi * M i j * zj) := by
    classical
    simp only [Finsupp.sum]
    fun_prop
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (hz.continuousAt.tendsto.comp h)
    (Eventually.of_forall (fun k ↦ (hpos k).2 z))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_posSemidef_of_tendsto {n : ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) Q} {B : Matrix (Fin n) (Fin n) Q}
    (h : Tendsto A atTop (𝓝 B))
    (hpos : ∀ k, (OAI.OLinearAlgebra.Moore.complexify (A k)).PosSemidef) : (OAI.OLinearAlgebra.Moore.complexify B).PosSemidef := by
  have hc := (continuous_complexify_map
    (continuous_id : Continuous (fun A : Matrix (Fin n) (Fin n) Q ↦ A))).continuousAt.tendsto.comp h
  exact complex_posSemidef_of_tendsto hc hpos

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_tendsto_of_second_derivative {n s : ℕ}
    (e : Fin s → Q) {u : ℕ → CoordinateSpace n s → ℝ}
    {v : CoordinateSpace n s → ℝ} {x : CoordinateSpace n s}
    (h : Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ (u k)) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ v) x))) :
    Tendsto (fun k ↦ quaternionHessian e (u k) x) atTop (𝓝 (quaternionHessian e v x)) := by
  have hr : Tendsto (fun k ↦ realHessian (u k) x) atTop (𝓝 (realHessian v x)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have hc : Continuous (fun T : CoordinateSpace n s →L[ℝ] CoordinateSpace n s →L[ℝ] ℝ ↦
        T (coordinateVector i) (coordinateVector j)) :=
      (continuous_id.clm_apply continuous_const).clm_apply continuous_const
    exact hc.continuousAt.tendsto.comp h
  exact (hessianMatrixCLM e).continuous.continuousAt.tendsto.comp hr

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_equation_posDef_of_second_derivative_limit {n : ℕ}
    {u : ℕ → CoordinateSpace n 4 → ℝ} {v : CoordinateSpace n 4 → ℝ}
    {x : CoordinateSpace n 4} {f : ℕ → ℝ} {g : ℝ}
    (h : Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ (u k)) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ v) x)))
    (hf : Tendsto f atTop (𝓝 g)) (hg : 0 < g)
    (heq : ∀ k, OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u k) x) = f k)
    (hpos : ∀ k, (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u k) x)).PosDef) :
    OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v x) = g ∧
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v x)).PosDef := by
  have hA := quaternionHessian_tendsto_of_second_derivative OAI.Analysis.Calculus.Quaternion.fourSlots h
  have hd := (OAI.OLinearAlgebra.Moore.continuous_mooreDet n).continuousAt.tendsto.comp hA
  have heq' : OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v x) = g := by
    apply tendsto_nhds_unique hd
    change Tendsto (fun k ↦ OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u k) x)) atTop (𝓝 g)
    simpa only [heq] using hf
  have hsem := complexify_posSemidef_of_tendsto hA (fun k ↦ (hpos k).posSemidef)
  exact ⟨heq', complexify_posDef_of_posSemidef_mooreDet_pos _ hsem (by rwa [heq'])⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem local_moore_equation_limit {n : ℕ} {Ω : Set (CoordinateSpace n 4)}
    (hΩ : IsOpen Ω) {u : ℕ → CoordinateSpace n 4 → ℝ} {v : CoordinateSpace n 4 → ℝ}
    {G : CoordinateSpace n 4 → CoordinateSpace n 4 →L[ℝ] ℝ}
    {H : CoordinateSpace n 4 → CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ}
    {F : ℕ → CoordinateSpace n 4 → ℝ} {g : CoordinateSpace n 4 → ℝ}
    (hu : ∀ k, ContDiff ℝ 2 (u k))
    (hv : ∀ x ∈ Ω, Tendsto (fun k ↦ u k x) atTop (𝓝 (v x)))
    (hG : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (u k)) G atTop Ω)
    (hH : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (u k))) H atTop Ω)
    (hF : ∀ x ∈ Ω, Tendsto (fun k ↦ F k x) atTop (𝓝 (g x)))
    (hg : ∀ x ∈ Ω, 0 < g x)
    (heq : ∀ k x, x ∈ Ω → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u k) x) = F k x)
    (hpos : ∀ k x, x ∈ Ω → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u k) x)).PosDef) :
    ∀ x ∈ Ω, OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v x) = g x ∧
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v x)).PosDef := by
  have hder := second_fderiv_of_locally_uniform_limit hΩ hu hv hG hH
  intro x hx
  apply moore_equation_posDef_of_second_derivative_limit
    (by rw [(hder x hx).2]; exact hH.tendsto_at hx)
    (hF x hx) (hg x hx) (fun k ↦ heq k x hx) (fun k ↦ hpos k x hx)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0874

noncomputable section WrapFile0875
open Set Metric Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def zeroExtend {E Y : Type*} [Zero Y] {K : Set E} (f : K → Y) (x : E) : Y := by
  classical
  exact if hx : x ∈ K then f ⟨x, hx⟩ else 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem zeroExtend_apply {E Y : Type*} [Zero Y] {K : Set E}
    (f : K → Y) {x : E} (hx : x ∈ K) : zeroExtend f x = f ⟨x, hx⟩ := by
  simp only [zeroExtend, dite_eq_left hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_limit_zeroExtend {E Y : Type*} [UniformSpace Y] [Zero Y]
    {K : Set E} {u : ℕ → E → Y} {v : K → Y}
    (h : TendstoUniformly (fun k (x : K) ↦ u k x) v atTop) :
    TendstoUniformlyOn u (zeroExtend v) atTop K := by
  intro U hU
  filter_upwards [h U hU] with k hk
  intro x hx
  simpa only [zeroExtend_apply v hx] using hk ⟨x, hx⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_local_solution_limit_on_compact {n : ℕ}
    {K : Set (CoordinateSpace n 4)} (hK : IsCompact K) (hconv : Convex ℝ K)
    (u : ℕ → CoordinateSpace n 4 → ℝ) (hu : ∀ k, ContDiff ℝ 2 (u k))
    {α C M₀ M₁ M₂ : ℝ} (hα : 0 < α)
    (h₀ : ∀ k x, x ∈ K → ‖u k x‖ ≤ M₀)
    (h₁ : ∀ k x, x ∈ K → ‖fderiv ℝ (u k) x‖ ≤ M₁)
    (h₂ : ∀ k x, x ∈ K → ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M₂)
    (hholder : ∀ k x, x ∈ K → ∀ y, y ∈ K →
      ‖fderiv ℝ (fderiv ℝ (u k)) x - fderiv ℝ (fderiv ℝ (u k)) y‖ ≤ C * (dist x y) ^ α)
    {F : ℕ → CoordinateSpace n 4 → ℝ} {g : CoordinateSpace n 4 → ℝ}
    (hF : ∀ x ∈ interior K, Tendsto (fun k ↦ F k x) atTop (𝓝 (g x)))
    (hg : ∀ x ∈ interior K, 0 < g x)
    (heq : ∀ k x, x ∈ interior K → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u k) x) = F k x)
    (hpos : ∀ k x, x ∈ interior K → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u k) x)).PosDef) :
    ∃ v : CoordinateSpace n 4 → ℝ, ContDiffOn ℝ 2 v (interior K) ∧
      (∀ x ∈ interior K, OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v x) = g x ∧
        (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v x)).PosDef) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        TendstoUniformlyOn (fun k ↦ u (φ k)) v atTop K ∧
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (u (φ k))) (fderiv ℝ v) atTop (interior K) ∧
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (u (φ k))))
          (fderiv ℝ (fderiv ℝ v)) atTop (interior K) := by
  obtain ⟨v₀, G₀, H₀, _, _, _, φ, hφ, hv₀, hG₀, hH₀⟩ :=
    exists_jet_uniform_limit_on_compact_convex hK hconv u hu hα h₀ h₁ h₂ hholder
  let v := zeroExtend v₀
  let G := zeroExtend G₀
  let H := zeroExtend H₀
  have hv : TendstoUniformlyOn (fun k ↦ u (φ k)) v atTop K := uniform_limit_zeroExtend hv₀
  have hG : TendstoUniformlyOn (fun k ↦ fderiv ℝ (u (φ k))) G atTop (interior K) :=
    (uniform_limit_zeroExtend hG₀).mono interior_subset
  have hH : TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (u (φ k)))) H atTop (interior K) :=
    (uniform_limit_zeroExtend hH₀).mono interior_subset
  have hvpoint : ∀ x ∈ interior K, Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 (v x)) :=
    fun x hx ↦ hv.tendsto_at (interior_subset hx)
  have hGlocal := hG.tendstoLocallyUniformlyOn
  have hHlocal := hH.tendstoLocallyUniformlyOn
  have hder := second_fderiv_of_locally_uniform_limit isOpen_interior
    (fun k ↦ hu (φ k)) hvpoint hGlocal hHlocal
  refine ⟨v, contDiffOn_two_of_locally_uniform_derivatives isOpen_interior
    (fun k ↦ hu (φ k)) hvpoint hGlocal hHlocal, ?_, φ, hφ, hv, ?_, ?_⟩
  · exact local_moore_equation_limit isOpen_interior (fun k ↦ hu (φ k)) hvpoint hGlocal hHlocal
      (fun x hx ↦ (hF x hx).comp hφ.tendsto_atTop) hg
      (fun k x hx ↦ heq (φ k) x hx) (fun k x hx ↦ hpos (φ k) x hx)
  · intro U hU
    filter_upwards [hG U hU] with k hk
    intro x hx
    simpa only [(hder x hx).1] using hk x hx
  · intro U hU
    filter_upwards [hH U hU] with k hk
    intro x hx
    simpa only [(hder x hx).2] using hk x hx

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0875

noncomputable section WrapFile0876
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

open OAI.Analysis.PDE.Dirichlet

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def boundedZeroExtension {K : Set E} (f : K →ᵇ F) : E → F := OAI.Analysis.PDE.Dirichlet.zeroExtend (fun x ↦ f x)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundedZeroExtension_apply {K : Set E} (f : K →ᵇ F) {x : E} (hx : x ∈ K) :
    boundedZeroExtension f x = f ⟨x, hx⟩ := OAI.Analysis.PDE.Dirichlet.zeroExtend_apply _ hx

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundedZeroExtension_zero {K : Set E} :
    boundedZeroExtension (0 : K →ᵇ F) = 0 := by
  ext x
  by_cases hx : x ∈ K <;> simp [boundedZeroExtension, OAI.Analysis.PDE.Dirichlet.zeroExtend, hx]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundedZeroExtension_add {K : Set E} (f g : K →ᵇ F) :
    boundedZeroExtension (f + g) = boundedZeroExtension f + boundedZeroExtension g := by
  ext x
  by_cases hx : x ∈ K <;> simp [boundedZeroExtension, OAI.Analysis.PDE.Dirichlet.zeroExtend, hx]

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundedZeroExtension_smul {K : Set E} (c : ℝ) (f : K →ᵇ F) :
    boundedZeroExtension (c • f) = c • boundedZeroExtension f := by
  ext x
  by_cases hx : x ∈ K <;> simp [boundedZeroExtension, OAI.Analysis.PDE.Dirichlet.zeroExtend, hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def derivativeGraph {Ω K : Set E} (hΩK : Ω ⊆ K) :
    Submodule ℝ ((K →ᵇ F) × (K →ᵇ (E →L[ℝ] F))) :=
  { carrier := {p | ∀ x (hx : x ∈ Ω),
      HasFDerivAt (boundedZeroExtension p.1) (p.2 ⟨x, hΩK hx⟩) x}
    zero_mem' := by
      intro x hx
      change HasFDerivAt (boundedZeroExtension (0 : K →ᵇ F)) 0 x
      rw [boundedZeroExtension_zero]
      exact hasFDerivAt_const (0 : F) x
    , add_mem' := by
      intro p q hp hq x hx
      change HasFDerivAt (boundedZeroExtension (p.1 + q.1))
        (p.2 ⟨x, hΩK hx⟩ + q.2 ⟨x, hΩK hx⟩) x
      rw [boundedZeroExtension_add]
      exact (hp x hx).add (hq x hx)
    smul_mem' := by
      intro c p hp x hx
      change HasFDerivAt (boundedZeroExtension (c • p.1)) (c • p.2 ⟨x, hΩK hx⟩) x
      rw [boundedZeroExtension_smul]
      exact (hp x hx).const_smul c }

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isClosed_derivativeGraph {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) :
    IsClosed (derivativeGraph (F := F) hΩK : Set ((K →ᵇ F) × (K →ᵇ (E →L[ℝ] F)))) := by
  let : MetricSpace (K →ᵇ F) := BoundedContinuousFunction.instMetricSpace
  let : MetricSpace (K →ᵇ (E →L[ℝ] F)) := BoundedContinuousFunction.instMetricSpace
  apply IsSeqClosed.isClosed
  intro p q hp hq
  have hf : TendstoUniformly (fun k x ↦ (p k).1 x) q.1 atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      ((continuous_fst.tendsto q).comp hq)
  have hD : TendstoUniformly (fun k x ↦ (p k).2 x) q.2 atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      ((continuous_snd.tendsto q).comp hq)
  have hf' : TendstoUniformly (fun k (x : K) ↦ boundedZeroExtension (p k).1 x)
      (fun x ↦ q.1 x) atTop := by
    have heq : (fun k (x : K) ↦ boundedZeroExtension (p k).1 x) =
        fun k (x : K) ↦ (p k).1 x := by
      funext k x
      exact boundedZeroExtension_apply _ x.property
    rw [heq]
    exact hf
  have hD' : TendstoUniformly (fun k (x : K) ↦ boundedZeroExtension (p k).2 x)
      (fun x ↦ q.2 x) atTop := by
    have heq : (fun k (x : K) ↦ boundedZeroExtension (p k).2 x) =
        fun k (x : K) ↦ (p k).2 x := by
      funext k x
      exact boundedZeroExtension_apply _ x.property
    rw [heq]
    exact hD
  have hflim : TendstoUniformlyOn (fun k ↦ boundedZeroExtension (p k).1)
      (boundedZeroExtension q.1) atTop Ω := (OAI.Analysis.PDE.Dirichlet.uniform_limit_zeroExtend hf').mono hΩK
  have hDlim : TendstoLocallyUniformlyOn (fun k ↦ boundedZeroExtension (p k).2)
      (boundedZeroExtension q.2) atTop Ω :=
    ((OAI.Analysis.PDE.Dirichlet.uniform_limit_zeroExtend hD').mono hΩK).tendstoLocallyUniformlyOn
  intro x hx
  have hh := hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hDlim
    (fun k y hy ↦ by
      rw [boundedZeroExtension_apply _ (hΩK hy)]
      exact hp k y hy)
    (fun y hy ↦ hflim.tendsto_at hy) hx
  rwa [boundedZeroExtension_apply _ (hΩK hx)] at hh

end OAI.Analysis.Normed.Function.Holder
end
end WrapFile0876

noncomputable section WrapFile0877
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance firstDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance firstDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance secondDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance secondDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev SecondJetAmbient (K : Set E) (α : ℝ) :=
  (K →ᵇ F) × (K →ᵇ (E →L[ℝ] F)) × HolderMap K (E →L[ℝ] E →L[ℝ] F) α

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def valueGradientMap (K : Set E) (α : ℝ) :
    SecondJetAmbient (F := F) K α →L[ℝ] ((K →ᵇ F) × (K →ᵇ (E →L[ℝ] F))) where
  toFun p := (p.1, p.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.prodMk continuous_snd.fst

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gradientHessianMap (K : Set E) (α : ℝ) :
    SecondJetAmbient (F := F) K α →L[ℝ]
      ((K →ᵇ (E →L[ℝ] F)) × (K →ᵇ (E →L[ℝ] E →L[ℝ] F))) where
  toFun p := (p.2.1, OAI.Analysis.Normed.Function.Holder.HolderMap.value p.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_snd.fst.prodMk (OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM.continuous.comp continuous_snd.snd)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def secondJetGraph {Ω K : Set E} (hΩK : Ω ⊆ K) (α : ℝ) :
    Submodule ℝ (SecondJetAmbient (F := F) K α) :=
  (derivativeGraph (F := F) hΩK).comap (valueGradientMap K α).toLinearMap ⊓
  (derivativeGraph (F := E →L[ℝ] F) hΩK).comap (gradientHessianMap K α).toLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev C2Holder {Ω K : Set E} (hΩK : Ω ⊆ K) (α : ℝ) : Type _ :=
  ↥(secondJetGraph (F := F) hΩK α)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
instance instC2HolderNormedAddCommGroup {Ω K : Set E} (hΩK : Ω ⊆ K) (α : ℝ) :
    NormedAddCommGroup (C2Holder (F := F) hΩK α) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
instance instC2HolderNormedSpace {Ω K : Set E} (hΩK : Ω ⊆ K) (α : ℝ) :
    NormedSpace ℝ (C2Holder (F := F) hΩK α) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isClosed_secondJetGraph {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) (α : ℝ) :
    IsClosed (secondJetGraph (F := F) hΩK α : Set (SecondJetAmbient (F := F) K α)) := by
  exact ((isClosed_derivativeGraph (F := F) hΩ hΩK).preimage
    (valueGradientMap K α).continuous).inter
    ((isClosed_derivativeGraph (F := E →L[ℝ] F) hΩ hΩK).preimage
      (gradientHessianMap K α).continuous)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
instance {Ω K : Set E} [Fact (IsOpen Ω)] (hΩK : Ω ⊆ K) (α : ℝ) [CompleteSpace F] :
    CompleteSpace (C2Holder (F := F) hΩK α) := by
  let : CompleteSpace (E →L[ℝ] F) := inferInstance
  let : CompleteSpace (E →L[ℝ] E →L[ℝ] F) := inferInstance
  let : CompleteSpace (K →ᵇ F) := inferInstance
  let : CompleteSpace (K →ᵇ (E →L[ℝ] F)) := inferInstance
  let : CompleteSpace (HolderMap K (E →L[ℝ] E →L[ℝ] F) α) := inferInstance
  let : CompleteSpace ((K →ᵇ (E →L[ℝ] F)) ×
      HolderMap K (E →L[ℝ] E →L[ℝ] F) α) := inferInstance
  let : CompleteSpace (SecondJetAmbient (F := F) K α) := inferInstance
  exact (isClosed_secondJetGraph (F := F) Fact.out hΩK α).isComplete.completeSpace_coe

namespace C2Holder

variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def value (f : C2Holder (F := F) hΩK α) : K →ᵇ F := f.val.1
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def firstDerivative (f : C2Holder (F := F) hΩK α) : K →ᵇ (E →L[ℝ] F) := f.val.2.1
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def secondDerivative (f : C2Holder (F := F) hΩK α) : K →ᵇ (E →L[ℝ] E →L[ℝ] F) :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val.2.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_value (f : C2Holder (F := F) hΩK α) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (boundedZeroExtension (C2Holder.value f)) (C2Holder.firstDerivative f ⟨x, hΩK hx⟩) x :=
  f.property.1 x hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_firstDerivative (f : C2Holder (F := F) hΩK α) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (boundedZeroExtension (C2Holder.firstDerivative f))
      (C2Holder.secondDerivative f ⟨x, hΩK hx⟩) x := f.property.2 x hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_value_le (f : C2Holder (F := F) hΩK α) : ‖C2Holder.value f‖ ≤ ‖f‖ := le_max_left _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_firstDerivative_le (f : C2Holder (F := F) hΩK α) :
    ‖C2Holder.firstDerivative f‖ ≤ ‖f‖ := (le_max_left _ _).trans (le_max_right _ _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem secondDerivative_holder (f : C2Holder (F := F) hΩK α) (x y : K) :
    ‖C2Holder.secondDerivative f x - C2Holder.secondDerivative f y‖ ≤ ‖f‖ * (dist x y) ^ α := by
  have hh := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f.val.2.2 x y
  exact hh.trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg dist_nonneg _))

end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end WrapFile0877

noncomputable section WrapFile0878
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuousOn_boundedZeroExtension {K : Set E} (f : K →ᵇ F) :
    ContinuousOn (boundedZeroExtension f) K := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have heq : (fun x : K ↦ boundedZeroExtension f x) = fun x ↦ f x := by
    funext x
    exact boundedZeroExtension_apply f x.property
  change Continuous (fun x : K ↦ boundedZeroExtension f x)
  rw [heq]
  exact f.continuous

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_two_of_derivative_fields {Ω : Set E} (hΩ : IsOpen Ω)
    {v : E → F} {G : E → E →L[ℝ] F} {H : E → E →L[ℝ] E →L[ℝ] F}
    (hv : ∀ x ∈ Ω, HasFDerivAt v (G x) x)
    (hG : ∀ x ∈ Ω, HasFDerivAt G (H x) x)
    (hH : ContinuousOn H Ω) : ContDiffOn ℝ 2 v Ω := by
  have hGcont : ContDiffOn ℝ 1 G Ω := by
    change ContDiffOn ℝ (0 + 1) G Ω
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine ⟨fun x hx ↦ (hG x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hH.congr (fun x hx ↦ (hG x hx).fderiv)
  change ContDiffOn ℝ (1 + 1) v Ω
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  exact ⟨fun x hx ↦ (hv x hx).differentiableAt.differentiableWithinAt, by simp,
    hGcont.congr (fun x hx ↦ (hv x hx).fderiv)⟩

namespace C2Holder

variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_value_extension (f : C2Holder (F := F) hΩK α) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (boundedZeroExtension (C2Holder.value f))
      (boundedZeroExtension (C2Holder.firstDerivative f) x) x := by
  rw [boundedZeroExtension_apply _ (hΩK hx)]
  exact C2Holder.hasFDerivAt_value f hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_first_extension (f : C2Holder (F := F) hΩK α) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (boundedZeroExtension (C2Holder.firstDerivative f))
      (boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative f) x) x := by
  rw [boundedZeroExtension_apply _ (hΩK hx)]
  exact C2Holder.hasFDerivAt_firstDerivative f hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem genuine_derivatives (hΩ : IsOpen Ω) (f : C2Holder (F := F) hΩK α)
    {x : E} (hx : x ∈ Ω) :
    fderiv ℝ (boundedZeroExtension (C2Holder.value f)) x = C2Holder.firstDerivative f ⟨x, hΩK hx⟩ ∧
    fderiv ℝ (fderiv ℝ (boundedZeroExtension (C2Holder.value f))) x =
      C2Holder.secondDerivative f ⟨x, hΩK hx⟩ := by
  refine ⟨(C2Holder.hasFDerivAt_value f hx).fderiv, ?_⟩
  have heq : fderiv ℝ (boundedZeroExtension (C2Holder.value f)) =ᶠ[𝓝 x]
      boundedZeroExtension (C2Holder.firstDerivative f) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact (C2Holder.hasFDerivAt_value_extension f hy).fderiv
  exact heq.fderiv_eq.trans (C2Holder.hasFDerivAt_firstDerivative f hx).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_value (hΩ : IsOpen Ω) (f : C2Holder (F := F) hΩK α) :
    ContDiffOn ℝ 2 (boundedZeroExtension (C2Holder.value f)) Ω :=
  contDiffOn_two_of_derivative_fields hΩ
    (fun _ hx ↦ C2Holder.hasFDerivAt_value_extension f hx)
    (fun _ hx ↦ C2Holder.hasFDerivAt_first_extension f hx)
    ((continuousOn_boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F)
      (C2Holder.secondDerivative f)).mono hΩK)

end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end WrapFile0878

noncomputable section WrapFile0879
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def boundedRestriction {K : Set E} (f : E → F) (hf : ContinuousOn f K) (C : ℝ)
    (hC : ∀ x ∈ K, ‖f x‖ ≤ C) : K →ᵇ F :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : K ↦ f x)
    (continuousOn_iff_continuous_domRestrict.mp hf) C (fun x ↦ hC x x.property)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundedRestriction_germ {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (f : E → F) (hf : ContinuousOn f K) (C : ℝ) (hC : ∀ x ∈ K, ‖f x‖ ≤ C)
    {x : E} (hx : x ∈ Ω) :
    boundedZeroExtension (boundedRestriction f hf C hC) =ᶠ[𝓝 x] f := by
  filter_upwards [hΩ.mem_nhds hx] with y hy
  rw [boundedZeroExtension_apply _ (hΩK hy)]
  rfl

namespace C2Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def ofContDiff {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) {α : ℝ} (hα : 0 ≤ α)
    (f : E → F) (hf : ContDiff ℝ 2 f) {M₀ M₁ M₂ H : ℝ}
    (h₀ : ∀ x ∈ K, ‖f x‖ ≤ M₀)
    (h₁ : ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ M₁)
    (h₂ : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M₂)
    (hh : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ H * (dist x y) ^ α) :
    C2Holder (F := F) hΩK α := by
  have hf₁ : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := hf₁.fderiv_right (by norm_num)
  let v := boundedRestriction f hf.continuous.continuousOn M₀ h₀
  let G := boundedRestriction (fderiv ℝ f) hf₁.continuous.continuousOn M₁ h₁
  let B := boundedRestriction (fderiv ℝ (fderiv ℝ f)) hf₂.continuous.continuousOn M₂ h₂
  let J := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα B (fun x y ↦ hh x x.property y y.property)
  refine ⟨(v, G, J), ?_, ?_⟩
  · intro x hx
    change HasFDerivAt (boundedZeroExtension v) (fderiv ℝ f x) x
    exact ((hf.differentiable (by norm_num) x).hasFDerivAt).congr_of_eventuallyEq
      (boundedRestriction_germ hΩ hΩK f hf.continuous.continuousOn M₀ h₀ hx)
  · intro x hx
    change HasFDerivAt (boundedZeroExtension G) (fderiv ℝ (fderiv ℝ f) x) x
    exact ((hf₁.differentiable (by norm_num) x).hasFDerivAt).congr_of_eventuallyEq
      (boundedRestriction_germ hΩ hΩK (fderiv ℝ f) hf₁.continuous.continuousOn M₁ h₁ hx)

section Evaluation

variable {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) {α : ℝ} (hα : 0 ≤ α)
  (f : E → F) (hf : ContDiff ℝ 2 f) {M₀ M₁ M₂ H : ℝ}
  (h₀ : ∀ x ∈ K, ‖f x‖ ≤ M₀)
  (h₁ : ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ M₁)
  (h₂ : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M₂)
  (hh : ∀ x ∈ K, ∀ y ∈ K,
    ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ H * (dist x y) ^ α)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_ofContDiff (x : K) :
    C2Holder.value (C2Holder.ofContDiff hΩ hΩK hα f hf h₀ h₁ h₂ hh) x = f x := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem firstDerivative_ofContDiff (x : K) :
    C2Holder.firstDerivative (C2Holder.ofContDiff hΩ hΩK hα f hf h₀ h₁ h₂ hh) x = fderiv ℝ f x := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem secondDerivative_ofContDiff (x : K) :
    C2Holder.secondDerivative (C2Holder.ofContDiff hΩ hΩK hα f hf h₀ h₁ h₂ hh) x =
      fderiv ℝ (fderiv ℝ f) x := rfl

end Evaluation

end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end WrapFile0879

noncomputable section WrapFile0881
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

namespace C2Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance normFirstDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance normFirstDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance normSecondDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance normSecondDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_sub (f g : C2Holder (F := F) hΩK α) :
    C2Holder.value (f - g) = C2Holder.value f - C2Holder.value g := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem firstDerivative_sub (f g : C2Holder (F := F) hΩK α) :
    C2Holder.firstDerivative (f - g) = C2Holder.firstDerivative f - C2Holder.firstDerivative g := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem secondDerivative_sub (f g : C2Holder (F := F) hΩK α) :
    C2Holder.secondDerivative (f - g) = C2Holder.secondDerivative f - C2Holder.secondDerivative g := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_le_of_bounds (hα : 0 ≤ α) {C : ℝ} (hC : 0 ≤ C)
    (f : C2Holder (F := F) hΩK α)
    (h₀ : ∀ x, ‖C2Holder.value f x‖ ≤ C)
    (h₁ : ∀ x, ‖C2Holder.firstDerivative f x‖ ≤ C)
    (h₂ : ∀ x, ‖C2Holder.secondDerivative f x‖ ≤ C)
    (hh : ∀ x y, ‖C2Holder.secondDerivative f x - C2Holder.secondDerivative f y‖ ≤ C * (dist x y) ^ α) :
    ‖f‖ ≤ C := by
  have hb₀ : ‖f.val.1‖ ≤ C := (BoundedContinuousFunction.norm_le hC).mpr h₀
  have hb₁ : ‖f.val.2.1‖ ≤ C := (BoundedContinuousFunction.norm_le hC).mpr h₁
  have hb₂ : ‖f.val.2.2‖ ≤ C := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα hC _ h₂ hh
  exact max_le hb₀ (max_le hb₁ hb₂)

end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end WrapFile0881

noncomputable section WrapFile1109
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance extFirstDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance extFirstDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance extSecondDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance extSecondDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem value_injective (hKΩ : K ⊆ closure Ω) :
    Function.Injective (C2Holder.value (F := F) (hΩK := hΩK) (α := α)) := by
  intro f g hfg
  have hG : EqOn (boundedZeroExtension (C2Holder.firstDerivative f))
      (boundedZeroExtension (C2Holder.firstDerivative g)) Ω := by
    intro x hx
    rw [← (C2Holder.hasFDerivAt_value_extension f hx).fderiv,
      ← (C2Holder.hasFDerivAt_value_extension g hx).fderiv, hfg]
  have hGK := hG.of_subset_closure
    (continuousOn_boundedZeroExtension (C2Holder.firstDerivative f))
    (continuousOn_boundedZeroExtension (C2Holder.firstDerivative g)) hΩK hKΩ
  have hGval : C2Holder.firstDerivative f = C2Holder.firstDerivative g := by
    apply BoundedContinuousFunction.ext
    intro x
    simpa only [boundedZeroExtension_apply _ x.property] using hGK x.property
  have hH : EqOn (boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative f))
      (boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative g)) Ω := by
    intro x hx
    rw [← (C2Holder.hasFDerivAt_first_extension f hx).fderiv,
      ← (C2Holder.hasFDerivAt_first_extension g hx).fderiv, hGval]
  have hHK := hH.of_subset_closure
    (continuousOn_boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative f))
    (continuousOn_boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative g)) hΩK hKΩ
  have hHval : C2Holder.secondDerivative f = C2Holder.secondDerivative g := by
    apply BoundedContinuousFunction.ext
    intro x
    simpa only [boundedZeroExtension_apply _ x.property] using hHK x.property
  apply Subtype.ext
  apply Prod.ext hfg
  apply Prod.ext hGval
  exact OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective hHval

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end WrapFile1109

noncomputable section WrapFile0882
open Set
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance dirichletFirstDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance dirichletFirstDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance dirichletSecondDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance dirichletSecondDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def valueCLM : C2Holder (F := F) hΩK α →L[ℝ] (K →ᵇ F) where
  toFun := C2Holder.value
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.comp continuous_subtype_val

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def firstDerivativeCLM : C2Holder (F := F) hΩK α →L[ℝ] (K →ᵇ (E →L[ℝ] F)) where
  toFun := C2Holder.firstDerivative
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_snd.fst.comp continuous_subtype_val

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def secondDerivativeCLM : C2Holder (F := F) hΩK α →L[ℝ] (K →ᵇ (E →L[ℝ] E →L[ℝ] F)) where
  toFun := C2Holder.secondDerivative
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM.continuous.comp
    (continuous_snd.snd.comp continuous_subtype_val)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def zeroTrace : Submodule ℝ (C2Holder (F := F) hΩK α) :=
  { carrier := {f | ∀ x : K, x.val ∉ Ω → C2Holder.value f x = 0}
    zero_mem' := by
      change ∀ x : K, x.val ∉ Ω → C2Holder.value (0 : C2Holder (F := F) hΩK α) x = 0
      intro x hx
      rfl
    , add_mem' := by
      intro f g hf hg x hx
      change C2Holder.value f x + C2Holder.value g x = 0
      rw [hf x hx, hg x hx, add_zero]
    smul_mem' := by
      intro c f hf x hx
      change c • C2Holder.value f x = 0
      rw [hf x hx, smul_zero] }

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isClosed_zeroTrace :
    IsClosed (C2Holder.zeroTrace (F := F) (hΩK := hΩK) (α := α) : Set (C2Holder (F := F) hΩK α)) := by
  change IsClosed {f : C2Holder (F := F) hΩK α | ∀ x : K, x.val ∉ Ω → C2Holder.value f x = 0}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro hx
  exact isClosed_eq ((BoundedContinuousFunction.evalCLM ℝ x).continuous.comp
    (C2Holder.valueCLM (F := F) (hΩK := hΩK) (α := α)).continuous) continuous_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev DirichletSpace (hΩK : Ω ⊆ K) (α : ℝ) : Type _ :=
  ↥(C2Holder.zeroTrace (F := F) (hΩK := hΩK) (α := α))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
instance [Fact (IsOpen Ω)] [CompleteSpace F] :
    CompleteSpace (C2Holder.DirichletSpace (F := F) hΩK α) :=
  (C2Holder.isClosed_zeroTrace (F := F) (hΩK := hΩK) (α := α)).isComplete.completeSpace_coe

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end WrapFile0882

noncomputable section WrapFile1110
noncomputable section
open MeasureTheory Set Metric
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def supportedHolderSubmodule (m : ℕ) (α R : ℝ) :
    Submodule ℝ (OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :=
  { carrier := {f | ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value f x = 0}
    zero_mem' := by simp
    , add_mem' := by intro f g hf hg x hx; simp [hf x hx, hg x hx]
    smul_mem' := by intro c f hf x hx; simp [hf x hx] }

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev SupportedHolder (m : ℕ) (α R : ℝ) := ↥(supportedHolderSubmodule m α R)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
instance instSupportedHolderNormedGroup (m : ℕ) (α R : ℝ) :
    NormedAddCommGroup (SupportedHolder m α R) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
instance instSupportedHolderNormedSpace (m : ℕ) (α R : ℝ) :
    NormedSpace ℝ (SupportedHolder m α R) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isClosed_supportedHolderSubmodule (m : ℕ) (α R : ℝ) :
    IsClosed (supportedHolderSubmodule m α R : Set (OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)) := by
  change IsClosed {f : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α |
    ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value f x = 0}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro _hx
  exact isClosed_eq ((OAI.Analysis.Normed.Function.Holder.boundedEvaluation x).continuous.comp OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM.continuous) continuous_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
instance (m : ℕ) (α R : ℝ) : CompleteSpace (SupportedHolder m α R) :=
  (isClosed_supportedHolderSubmodule m α R).isComplete.completeSpace_coe

namespace SupportedHolder

variable {m : ℕ} {α R : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def value (f : SupportedHolder m α R) : EuclideanSpace ℝ (Fin m) → ℝ :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous (f : SupportedHolder m α R) : Continuous (SupportedHolder.value f) :=
  (OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val).continuous

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem support_subset (f : SupportedHolder m α R) :
    Function.support (SupportedHolder.value f) ⊆ closedBall 0 R := by
  intro x hx
  by_contra hc
  exact hx (f.property x hc)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport (f : SupportedHolder m α R) : HasCompactSupport (SupportedHolder.value f) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) (SupportedHolder.support_subset f)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem support_subset_ball (f : SupportedHolder m α R) :
    Function.support (SupportedHolder.value f) ⊆ ball 0 (R + 1) :=
  (SupportedHolder.support_subset f).trans (closedBall_subset_ball (by linarith))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_value_le (f : SupportedHolder m α R) (x) : |SupportedHolder.value f x| ≤ ‖f‖ :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f.val x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holder (f : SupportedHolder m α R) (x y) :
    |SupportedHolder.value f x - SupportedHolder.value f y| ≤ ‖f‖ * ‖x - y‖ ^ α := by
  change |OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x - OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val y| ≤ ‖f.val‖ * ‖x - y‖ ^ α
  simpa only [SupportedHolder.value, Real.norm_eq_abs, dist_eq_norm] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f.val x y

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_add (f g : SupportedHolder m α R) : SupportedHolder.value (f + g) = SupportedHolder.value f + SupportedHolder.value g := rfl
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_smul (c : ℝ) (f : SupportedHolder m α R) : SupportedHolder.value (c • f) = c • SupportedHolder.value f := rfl

end SupportedHolder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev GlobalC2Holder (m : ℕ) (α : ℝ) :=
  OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) (show (univ : Set (EuclideanSpace ℝ (Fin m))) ⊆ univ from Subset.rfl) α

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
instance instGlobalC2HolderNormedGroup (m : ℕ) (α : ℝ) :
    NormedAddCommGroup (GlobalC2Holder m α) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
instance instGlobalC2HolderNormedSpace (m : ℕ) (α : ℝ) :
    NormedSpace ℝ (GlobalC2Holder m α) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end WrapFile1110

noncomputable section WrapFile0884
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance operatorFirstDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance operatorFirstDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance operatorSecondDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance operatorSecondDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance coefficientNormedGroup :
    NormedAddCommGroup ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance coefficientNormedSpace :
    NormedSpace ℝ ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] G) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def hessianCLM : C2Holder (F := F) hΩK α →L[ℝ] HolderMap K (E →L[ℝ] E →L[ℝ] F) α where
  toFun f := f.val.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_snd.snd.comp continuous_subtype_val

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_hessianCLM_apply_le (f : C2Holder (F := F) hΩK α) :
    ‖C2Holder.hessianCLM f‖ ≤ ‖f‖ := (le_max_right _ _).trans (le_max_right _ _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def secondOrderCLM (hα : 0 ≤ α)
    (a : HolderMap K ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] G) α) :
    C2Holder (F := F) hΩK α →L[ℝ] HolderMap K G α :=
  (OAI.Analysis.Normed.Function.Holder.HolderMap.actionCLM hα a).comp C2Holder.hessianCLM

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem secondOrderCLM_apply (hα : 0 ≤ α)
    (a : HolderMap K ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] G) α)
    (f : C2Holder (F := F) hΩK α) (x : K) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (C2Holder.secondOrderCLM hα a f) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value a x (C2Holder.secondDerivative f x) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_secondOrderCLM_apply_le (hα : 0 ≤ α)
    (a : HolderMap K ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] G) α)
    (f : C2Holder (F := F) hΩK α) :
    ‖C2Holder.secondOrderCLM hα a f‖ ≤ (2 * ‖a‖) * ‖f‖ :=
  (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα a (C2Holder.hessianCLM f)).trans
    (mul_le_mul_of_nonneg_left (C2Holder.norm_hessianCLM_apply_le f) (by positivity))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem secondOrderCLM_eq_fderiv (hΩ : IsOpen Ω) (hα : 0 ≤ α)
    (a : HolderMap K ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] G) α)
    (f : C2Holder (F := F) hΩK α) {x : E} (hx : x ∈ Ω) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (C2Holder.secondOrderCLM hα a f) ⟨x, hΩK hx⟩ =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value a ⟨x, hΩK hx⟩
        (fderiv ℝ (fderiv ℝ (boundedZeroExtension (C2Holder.value f))) x) := by
  rw [C2Holder.secondOrderCLM_apply, (C2Holder.genuine_derivatives hΩ f hx).2]

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end WrapFile0884

noncomputable section WrapFile1111
noncomputable section
open MeasureTheory Set Metric Laplacian
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseFirstNormedGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseFirstNormedSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseSecondNormedGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseSecondNormedSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseGlobalNormedGroup (m : ℕ) (α : ℝ) :
    NormedAddCommGroup (GlobalC2Holder m α) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseGlobalNormedSpace (m : ℕ) (α : ℝ) :
    NormedSpace ℝ (GlobalC2Holder m α) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem newtonianPotential_add {m : ℕ} (hm : 1 ≤ m)
    (f g : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    newtonianPotential (f + g) = newtonianPotential f + newtonianPotential g := by
  funext x
  simp only [newtonianPotential, Pi.add_apply, mul_add]
  exact integral_add (newtonianPotential_integrable hm f hf hfc x)
    (newtonianPotential_integrable hm g hg hgc x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem newtonianPotential_smul {m : ℕ}
    (c : ℝ) (f : EuclideanSpace ℝ (Fin m) → ℝ) :
    newtonianPotential (c • f) = c • newtonianPotential f := by
  funext x
  simp only [newtonianPotential, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  exact integral_const_mul c _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_newtonianHolder_operator {m : ℕ} (hm : 2 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (R : ℝ) :
    ∃ T : SupportedHolder m α R →L[ℝ] GlobalC2Holder m α,
      ∀ f x, OAI.Analysis.Normed.Function.Holder.C2Holder.value (T f) ⟨x, mem_univ x⟩ = newtonianPotential (OAI.Analysis.PDE.Schauder.SupportedHolder.value f) x := by
  obtain ⟨C, hC, hc⟩ := newtonianPotential_holder_bounds hm hα hα1 (R + 1)
  have hlift (f : SupportedHolder m α R) :
      ∃ u : GlobalC2Holder m α,
        (∀ x, OAI.Analysis.Normed.Function.Holder.C2Holder.value u ⟨x, mem_univ x⟩ = newtonianPotential (OAI.Analysis.PDE.Schauder.SupportedHolder.value f) x) ∧
        ‖u‖ ≤ C * ‖f‖ := by
    have hb := hc (OAI.Analysis.PDE.Schauder.SupportedHolder.value f) f.continuous f.hasCompactSupport
      f.support_subset_ball ‖f‖ (norm_nonneg f) f.norm_value_le f.holder
    have hreg := (newtonianPotential_C2_limit hm (OAI.Analysis.PDE.Schauder.SupportedHolder.value f) f.continuous
      f.hasCompactSupport (norm_nonneg f) hα hα1 f.holder).1
    let u : GlobalC2Holder m α := OAI.Analysis.Normed.Function.Holder.C2Holder.ofContDiff isOpen_univ Subset.rfl hα.le
      (newtonianPotential (OAI.Analysis.PDE.Schauder.SupportedHolder.value f)) hreg
      (fun x _ => hb.1 x) (fun x _ => hb.2.1 x) (fun x _ => hb.2.2.1 x)
      (fun x _ y _ => by simpa only [dist_eq_norm] using hb.2.2.2 x y)
    refine ⟨u, fun x => rfl, ?_⟩
    apply OAI.Analysis.Normed.Function.Holder.C2Holder.norm_le_of_bounds hα.le (mul_nonneg hC.le (norm_nonneg f))
    · intro x
      exact hb.1 x
    · intro x
      exact hb.2.1 x
    · intro x
      exact hb.2.2.1 x
    · intro x y
      change ‖fderiv ℝ (fderiv ℝ (newtonianPotential (OAI.Analysis.PDE.Schauder.SupportedHolder.value f))) x -
        fderiv ℝ (fderiv ℝ (newtonianPotential (OAI.Analysis.PDE.Schauder.SupportedHolder.value f))) y‖ ≤
          C * ‖f‖ * (dist x y) ^ α
      simpa only [Subtype.dist_eq, dist_eq_norm] using! hb.2.2.2 x y
  choose u hu hn using hlift
  have hinj : Function.Injective (OAI.Analysis.Normed.Function.Holder.C2Holder.value (F := ℝ)
      (hΩK := (show (univ : Set (EuclideanSpace ℝ (Fin m))) ⊆ univ from Subset.rfl)) (α := α)) :=
    OAI.Analysis.Normed.Function.Holder.C2Holder.value_injective (by simp)
  let T : SupportedHolder m α R →ₗ[ℝ] GlobalC2Holder m α := {
    toFun := u
    map_add' := by
      intro f g
      apply hinj
      apply BoundedContinuousFunction.ext
      intro x
      change OAI.Analysis.Normed.Function.Holder.C2Holder.value (u (f + g)) x = OAI.Analysis.Normed.Function.Holder.C2Holder.value (u f) x + OAI.Analysis.Normed.Function.Holder.C2Holder.value (u g) x
      rw [hu, hu, hu, OAI.Analysis.PDE.Schauder.SupportedHolder.value_add,
        newtonianPotential_add (show 1 ≤ m by omega) _ _ f.continuous g.continuous f.hasCompactSupport g.hasCompactSupport]
      rfl
    map_smul' := by
      intro c f
      apply hinj
      apply BoundedContinuousFunction.ext
      intro x
      change OAI.Analysis.Normed.Function.Holder.C2Holder.value (u (c • f)) x = c * OAI.Analysis.Normed.Function.Holder.C2Holder.value (u f) x
      rw [hu, hu, OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul, newtonianPotential_smul]
      rfl }
  refine ⟨T.mkContinuous C (fun f => hn f), ?_⟩
  intro f x
  exact hu f x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def newtonianHolderOperator {m : ℕ} (hm : 2 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (R : ℝ) :
    SupportedHolder m α R →L[ℝ] GlobalC2Holder m α :=
  (exists_newtonianHolder_operator hm hα hα1 R).choose

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem newtonianHolderOperator_value {m : ℕ} (hm : 2 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (R : ℝ)
    (f : SupportedHolder m α R) (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.C2Holder.value (newtonianHolderOperator hm hα hα1 R f) ⟨x, mem_univ x⟩ =
      newtonianPotential (OAI.Analysis.PDE.Schauder.SupportedHolder.value f) x :=
  (exists_newtonianHolder_operator hm hα hα1 R).choose_spec f x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def poissonHolderOperator {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (R : ℝ) :
    SupportedHolder m α R →L[ℝ] GlobalC2Holder m α :=
  (newtonianHolderOperator (m := m) (by omega) hα hα1 R).comp
    ((poissonNormalization m)⁻¹ • ContinuousLinearMap.id ℝ (SupportedHolder m α R))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem poissonHolderOperator_value {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (R : ℝ)
    (f : SupportedHolder m α R) (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.C2Holder.value (poissonHolderOperator hm hα hα1 R f) ⟨x, mem_univ x⟩ =
      poissonPotential (OAI.Analysis.PDE.Schauder.SupportedHolder.value f) x := by
  change OAI.Analysis.Normed.Function.Holder.C2Holder.value (newtonianHolderOperator (m := m) (by omega) hα hα1 R
    ((poissonNormalization m)⁻¹ • f)) ⟨x, mem_univ x⟩ = _
  rw [newtonianHolderOperator_value, OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul, newtonianPotential_smul]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem poissonHolderOperator_solves {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (R : ℝ)
    (f : SupportedHolder m α R) (x : EuclideanSpace ℝ (Fin m)) :
    laplacian (fun y => OAI.Analysis.Normed.Function.Holder.C2Holder.value (poissonHolderOperator hm hα hα1 R f) ⟨y, mem_univ y⟩) x =
      OAI.Analysis.PDE.Schauder.SupportedHolder.value f x := by
  simp only [poissonHolderOperator_value]
  exact laplacian_poissonPotential_holder hm _ f.continuous f.hasCompactSupport
    (norm_nonneg f) hα hα1 f.holder x

end OAI.Analysis.PDE.Schauder
end
end WrapFile1111

noncomputable section WrapFile1112
noncomputable section
open Set Metric
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev EuclideanHessian (m : ℕ) :=
  EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
instance instEuclideanHessianNormedGroup (m : ℕ) : NormedAddCommGroup (EuclideanHessian m) :=
  inferInstanceAs (NormedAddCommGroup
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
instance instEuclideanHessianNormedSpace (m : ℕ) : NormedSpace ℝ (EuclideanHessian m) :=
  inferInstanceAs (NormedSpace ℝ
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
instance instEuclideanHessianFunctionalNormedGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanHessian m →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
instance instEuclideanHessianFunctionalNormedSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanHessian m →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def globalC2Value {m : ℕ} {α : ℝ} (u : GlobalC2Holder m α) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  OAI.Analysis.Normed.Function.Holder.C2Holder.value u ⟨x, mem_univ x⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem globalC2Value_eq_extension {m : ℕ} {α : ℝ} (u : GlobalC2Holder m α) :
    globalC2Value u = OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value u) := by
  funext x
  exact (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ (mem_univ x)).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_globalC2Value {m : ℕ} {α : ℝ} (u : GlobalC2Holder m α) :
    ContDiff ℝ 2 (globalC2Value u) := by
  rw [globalC2Value_eq_extension]
  exact contDiffOn_univ.mp (OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value isOpen_univ u)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def globalHessianHolder {m : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    GlobalC2Holder m α →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m) α :=
  (holderIsometricPullback hα (fun x => (⟨x, mem_univ x⟩ : (univ : Set (EuclideanSpace ℝ (Fin m)))))
    (fun _ _ => rfl)).comp OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem globalHessianHolder_apply {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (u : GlobalC2Holder m α) (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (globalHessianHolder hα u) x = fderiv ℝ (fderiv ℝ (globalC2Value u)) x := by
  change OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative u ⟨x, mem_univ x⟩ = _
  rw [globalC2Value_eq_extension]
  exact (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives isOpen_univ u (mem_univ x)).2.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_globalHessianHolder_le {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (u : GlobalC2Holder m α) :
    ‖globalHessianHolder hα u‖ ≤ ‖u‖ :=
  (norm_holderIsometricPullback_le hα
    (fun x => (⟨x, mem_univ x⟩ : (univ : Set (EuclideanSpace ℝ (Fin m)))))
    (fun _ _ => rfl) (OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM u)).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_hessianCLM_apply_le u)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def supportedCoefficientAction {m : ℕ} {α R : ℝ} (hα : 0 ≤ α)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m →L[ℝ] ℝ) α)
    (ha : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = 0) :
    GlobalC2Holder m α →L[ℝ] SupportedHolder m α R := by
  let A := (OAI.Analysis.Normed.Function.Holder.HolderMap.actionCLM hα a).comp (globalHessianHolder hα)
  refine A.codRestrict (supportedHolderSubmodule m α R) ?_
  intro u x hx
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value a x (OAI.Analysis.Normed.Function.Holder.HolderMap.value (globalHessianHolder hα u) x) = 0
  rw [ha x hx]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem supportedCoefficientAction_apply {m : ℕ} {α R : ℝ} (hα : 0 ≤ α)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m →L[ℝ] ℝ) α)
    (ha : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = 0)
    (u : GlobalC2Holder m α) (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.PDE.Schauder.SupportedHolder.value (supportedCoefficientAction hα a ha u) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value a x (fderiv ℝ (fderiv ℝ (globalC2Value u)) x) := by
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value a x (OAI.Analysis.Normed.Function.Holder.HolderMap.value (globalHessianHolder hα u) x) = _
  rw [globalHessianHolder_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_supportedCoefficientAction_le {m : ℕ} {α R : ℝ} (hα : 0 ≤ α)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m →L[ℝ] ℝ) α)
    (ha : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = 0)
    (u : GlobalC2Holder m α) :
    ‖supportedCoefficientAction hα a ha u‖ ≤ 2 * ‖a‖ * ‖u‖ := by
  change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα a (globalHessianHolder hα u)‖ ≤ 2 * ‖a‖ * ‖u‖
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα a (globalHessianHolder hα u)).trans
    (mul_le_mul_of_nonneg_left (norm_globalHessianHolder_le hα u) (by positivity))

end OAI.Analysis.PDE.Schauder
end
end WrapFile1112

noncomputable section WrapFile1113
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance functionalMatrixNormedGroup (m : ℕ) :
    NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance functionalMatrixNormedSpace (m : ℕ) :
    NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def matrixHessianFunctional {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    EuclideanHessian m →L[ℝ] ℝ :=
  LinearMap.mkContinuous {
    toFun B := ∑ i : Fin m, ∑ j : Fin m,
      A i j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    map_add' := by
      intro B C
      simp only [add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c B
      simp only [smul_apply, smul_eq_mul, RingHom.id_apply,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring }
    (∑ i : Fin m, ∑ j : Fin m, |A i j|) (by
      intro B
      change |∑ i : Fin m, ∑ j : Fin m,
        A i j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ _
      calc
        _ ≤ ∑ i : Fin m, ∑ j : Fin m,
            |A i j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ i : Fin m, ∑ j : Fin m, |A i j| * ‖B‖ := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (euclidean_bilinear_entry_le_norm B i j) (abs_nonneg _)
        _ = _ := by simp only [Finset.sum_mul])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem matrixHessianFunctional_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (B : EuclideanHessian m) :
    matrixHessianFunctional A B = ∑ i : Fin m, ∑ j : Fin m,
      A i j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_matrixHessianFunctional_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ‖matrixHessianFunctional A‖ ≤ (m : ℝ) * m * ‖A‖ := by
  have hb : ‖matrixHessianFunctional A‖ ≤ ∑ i : Fin m, ∑ j : Fin m, |A i j| :=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  apply hb.trans
  calc
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact Matrix.norm_entry_le_entrywise_sup_norm A
    _ = _ := by simp; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def matrixHessianFunctionalCLM (m : ℕ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] (EuclideanHessian m →L[ℝ] ℝ) :=
  LinearMap.mkContinuous {
    toFun := matrixHessianFunctional
    map_add' := by
      intro A B
      ext H
      simp only [matrixHessianFunctional_apply, Matrix.add_apply, add_mul, add_apply, Finset.sum_add_distrib]
    map_smul' := by
      intro c A
      ext H
      simp only [matrixHessianFunctional_apply, Matrix.smul_apply, smul_eq_mul,
        RingHom.id_apply, smul_apply, Finset.mul_sum, mul_assoc] }
    ((m : ℝ) * m) norm_matrixHessianFunctional_le

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def matrixCoefficientField {m : ℕ} {α : ℝ}
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m →L[ℝ] ℝ) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (matrixHessianFunctionalCLM m) A

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_matrixCoefficientField_le {m : ℕ} {α : ℝ}
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α) :
    ‖matrixCoefficientField A‖ ≤ (m : ℝ) * m * ‖A‖ := by
  change max ‖(matrixHessianFunctionalCLM m).compLeftContinuousBounded _ A.val.1‖
    ‖(matrixHessianFunctionalCLM m).compLeftContinuousBounded _ A.val.2‖ ≤ _
  apply max_le
  · apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro x
    change ‖matrixHessianFunctional (A.val.1 x)‖ ≤ _
    exact (norm_matrixHessianFunctional_le _).trans
      (mul_le_mul_of_nonneg_left (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le A x) (by positivity))
  · apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro q
    change ‖matrixHessianFunctional (A.val.2 q)‖ ≤ _
    exact (norm_matrixHessianFunctional_le _).trans
      (mul_le_mul_of_nonneg_left
        ((A.val.2.norm_coe_le_norm q).trans (le_max_right _ _)) (by positivity))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem matrixCoefficientField_zero {m : ℕ} {α : ℝ}
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (x : EuclideanSpace ℝ (Fin m)) (hx : OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = 0) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (matrixCoefficientField A) x = 0 := by
  change matrixHessianFunctionalCLM m (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x) = 0
  rw [hx, map_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem matrixCoefficientField_apply {m : ℕ} {α : ℝ}
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (matrixCoefficientField A) x (fderiv ℝ (fderiv ℝ u) x) =
      nondivergenceOperator (fun y => OAI.Analysis.Normed.Function.Holder.HolderMap.value A y) u x := rfl

end OAI.Analysis.PDE.Schauder
end
end WrapFile1113

noncomputable section WrapFile1116
noncomputable section
open Set Metric Laplacian
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def coefficientFeedback {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m →L[ℝ] ℝ) α)
    (ha : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = 0) :
    SupportedHolder m α R →L[ℝ] SupportedHolder m α R :=
  (supportedCoefficientAction hα.le a ha).comp (poissonHolderOperator hm hα hα1 R)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_coefficientFeedback_le {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m →L[ℝ] ℝ) α)
    (ha : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = 0) :
    ‖coefficientFeedback hm hα hα1 a ha‖ ≤ 2 * ‖a‖ * ‖poissonHolderOperator hm hα hα1 R‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  change ‖supportedCoefficientAction hα.le a ha (poissonHolderOperator hm hα hα1 R f)‖ ≤ _
  calc
    _ ≤ 2 * ‖a‖ * ‖poissonHolderOperator hm hα hα1 R f‖ :=
      norm_supportedCoefficientAction_le hα.le a ha _
    _ ≤ 2 * ‖a‖ * (‖poissonHolderOperator hm hα hα1 R‖ * ‖f‖) :=
      mul_le_mul_of_nonneg_left ((poissonHolderOperator hm hα hα1 R).le_opNorm f) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def smallCoefficientSolutionOperator {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m →L[ℝ] ℝ) α)
    (ha : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = 0)
    (hsmall : 2 * ‖a‖ * ‖poissonHolderOperator hm hα hα1 R‖ < 1) :
    SupportedHolder m α R →L[ℝ] GlobalC2Holder m α :=
  (poissonHolderOperator hm hα hα1 R).comp
    (oneSubInverse (coefficientFeedback hm hα hα1 a ha)
      ((norm_coefficientFeedback_le hm hα hα1 a ha).trans_lt hsmall))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smallCoefficientSolutionOperator_solves {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m →L[ℝ] ℝ) α)
    (ha : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = 0)
    (hsmall : 2 * ‖a‖ * ‖poissonHolderOperator hm hα hα1 R‖ < 1)
    (f : SupportedHolder m α R) (x : EuclideanSpace ℝ (Fin m)) :
    let u := globalC2Value (smallCoefficientSolutionOperator hm hα hα1 a ha hsmall f)
    laplacian u x - OAI.Analysis.Normed.Function.Holder.HolderMap.value a x (fderiv ℝ (fderiv ℝ u) x) = OAI.Analysis.PDE.Schauder.SupportedHolder.value f x := by
  let K := coefficientFeedback hm hα hα1 a ha
  have hK : ‖K‖ < 1 := (norm_coefficientFeedback_le hm hα hα1 a ha).trans_lt hsmall
  let g := oneSubInverse K hK f
  change laplacian (globalC2Value (poissonHolderOperator hm hα hα1 R g)) x -
    OAI.Analysis.Normed.Function.Holder.HolderMap.value a x (fderiv ℝ (fderiv ℝ (globalC2Value (poissonHolderOperator hm hα hα1 R g))) x) = _
  rw [show laplacian (globalC2Value (poissonHolderOperator hm hα hα1 R g)) x =
    OAI.Analysis.PDE.Schauder.SupportedHolder.value g x from poissonHolderOperator_solves hm hα hα1 R g x]
  rw [← supportedCoefficientAction_apply hα.le a ha]
  have he := congrArg (fun v : SupportedHolder m α R => OAI.Analysis.PDE.Schauder.SupportedHolder.value v x)
    (oneSubInverse_equation K hK f)
  exact he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smallCoefficientSolutionOperator_bound {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m →L[ℝ] ℝ) α)
    (ha : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = 0)
    (hsmall : 2 * ‖a‖ * ‖poissonHolderOperator hm hα hα1 R‖ < 1)
    (f : SupportedHolder m α R) :
    ‖smallCoefficientSolutionOperator hm hα hα1 a ha hsmall f‖ ≤
      ‖poissonHolderOperator hm hα hα1 R‖ *
        (‖f‖ / (1 - ‖coefficientFeedback hm hα hα1 a ha‖)) := by
  exact ((poissonHolderOperator hm hα hα1 R).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (oneSubInverse_bound _ _ f) (norm_nonneg _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smallCoefficientSolutionOperator_tendsto_zero {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m →L[ℝ] ℝ) α)
    (ha : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = 0)
    (hsmall : 2 * ‖a‖ * ‖poissonHolderOperator hm hα hα1 R‖ < 1)
    (f : SupportedHolder m α R) :
    Filter.Tendsto (globalC2Value (smallCoefficientSolutionOperator hm hα hα1 a ha hsmall f))
      (Filter.cocompact _) (nhds 0) := by
  let g := oneSubInverse (coefficientFeedback hm hα hα1 a ha)
    ((norm_coefficientFeedback_le hm hα hα1 a ha).trans_lt hsmall) f
  change Filter.Tendsto (globalC2Value (poissonHolderOperator hm hα hα1 R g)) _ _
  have he : globalC2Value (poissonHolderOperator hm hα hα1 R g) =
      poissonPotential (OAI.Analysis.PDE.Schauder.SupportedHolder.value g) := funext (poissonHolderOperator_value hm hα hα1 R g)
  rw [he]
  exact poissonPotential_tendsto_zero hm _ g.continuous g.hasCompactSupport

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_small_coefficient_solution {m : ℕ} (hm : 3 ≤ m) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (R : ℝ) :
    ∃ ε > 0, ∀ (a : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m →L[ℝ] ℝ) α),
      (∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = 0) → ‖a‖ < ε →
      ∃ T : SupportedHolder m α R →L[ℝ] GlobalC2Holder m α,
        ∀ f x, laplacian (globalC2Value (T f)) x -
          OAI.Analysis.Normed.Function.Holder.HolderMap.value a x (fderiv ℝ (fderiv ℝ (globalC2Value (T f))) x) = OAI.Analysis.PDE.Schauder.SupportedHolder.value f x := by
  let P := poissonHolderOperator hm hα hα1 R
  have hP : 0 < 2 * (‖P‖ + 1) := by positivity
  refine ⟨(2 * (‖P‖ + 1))⁻¹, inv_pos.mpr hP, ?_⟩
  intro a ha hsmall
  have ht : ‖a‖ * (2 * (‖P‖ + 1)) < 1 := by
    have h := mul_lt_mul_of_pos_right hsmall hP
    simpa only [inv_mul_cancel₀ hP.ne'] using h
  have hs : 2 * ‖a‖ * ‖P‖ < 1 := by nlinarith [norm_nonneg a]
  exact ⟨smallCoefficientSolutionOperator hm hα hα1 a ha hs,
    smallCoefficientSolutionOperator_solves hm hα hα1 a ha hs⟩

end OAI.Analysis.PDE.Schauder
end
end WrapFile1116

noncomputable section WrapFile1119
noncomputable section
open Set Metric Filter Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nondivergenceOperator_one_sub {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    nondivergenceOperator (fun y => 1 - A y) u x = laplacian u x - nondivergenceOperator A u x := by
  rw [laplacian_sub_nondivergenceOperator]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem matrixCoefficient_small {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hsmall : 2 * ((m : ℝ) * m * ‖B‖) * ‖poissonHolderOperator hm hα hα1 R‖ < 1) :
    2 * ‖matrixCoefficientField B‖ * ‖poissonHolderOperator hm hα hα1 R‖ < 1 := by
  apply lt_of_le_of_lt _ hsmall
  gcongr
  exact norm_matrixCoefficientField_le B

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def smallMatrixSolutionOperator {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hB : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0)
    (hsmall : 2 * ((m : ℝ) * m * ‖B‖) * ‖poissonHolderOperator hm hα hα1 R‖ < 1) :
    SupportedHolder m α R →L[ℝ] GlobalC2Holder m α :=
  smallCoefficientSolutionOperator hm hα hα1 (matrixCoefficientField B)
    (fun x hx => matrixCoefficientField_zero B x (hB x hx))
    (matrixCoefficient_small hm hα hα1 B hsmall)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smallMatrixSolutionOperator_solves {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hB : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0)
    (hsmall : 2 * ((m : ℝ) * m * ‖B‖) * ‖poissonHolderOperator hm hα hα1 R‖ < 1)
    (f : SupportedHolder m α R) (x : EuclideanSpace ℝ (Fin m)) :
    nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y)
      (globalC2Value (smallMatrixSolutionOperator hm hα hα1 B hB hsmall f)) x = OAI.Analysis.PDE.Schauder.SupportedHolder.value f x := by
  rw [nondivergenceOperator_one_sub]
  exact smallCoefficientSolutionOperator_solves hm hα hα1 (matrixCoefficientField B)
    (fun x hx => matrixCoefficientField_zero B x (hB x hx))
    (matrixCoefficient_small hm hα hα1 B hsmall) f x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smallMatrixSolutionOperator_tendsto_zero {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hB : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0)
    (hsmall : 2 * ((m : ℝ) * m * ‖B‖) * ‖poissonHolderOperator hm hα hα1 R‖ < 1)
    (f : SupportedHolder m α R) :
    Tendsto (globalC2Value (smallMatrixSolutionOperator hm hα hα1 B hB hsmall f)) (cocompact _) (𝓝 0) :=
  smallCoefficientSolutionOperator_tendsto_zero hm hα hα1 (matrixCoefficientField B)
    (fun x hx => matrixCoefficientField_zero B x (hB x hx))
    (matrixCoefficient_small hm hα hα1 B hsmall) f

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_C2_small_coefficient_holder {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hB : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0)
    (hsmall : 2 * ((m : ℝ) * m * ‖B‖) * ‖poissonHolderOperator hm hα hα1 R‖ < 1)
    (hPD : ∀ x, (1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B x).PosDef)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    (f : SupportedHolder m α R)
    (heq : ∀ x, nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.PDE.Schauder.SupportedHolder.value f x) :
    ∃ U : GlobalC2Holder m α, globalC2Value U = u ∧
      ‖U‖ ≤ ‖smallMatrixSolutionOperator hm hα hα1 B hB hsmall‖ * ‖f‖ := by
  let T := smallMatrixSolutionOperator hm hα hα1 B hB hsmall
  refine ⟨T f, ?_, T.le_opNorm f⟩
  apply matrix_uniqueness_at_infinity (by omega) (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) hPD
    (globalC2Value (T f)) u (contDiff_globalC2Value _) hu
  · intro x
    exact (smallMatrixSolutionOperator_solves hm hα hα1 B hB hsmall f x).trans (heq x).symm
  · exact smallMatrixSolutionOperator_tendsto_zero hm hα hα1 B hB hsmall f
  · exact compactSupport_tendsto_zero u huc

end OAI.Analysis.PDE.Schauder
end
end WrapFile1119

noncomputable section WrapFile1120
noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def compactC1Holder {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) : OAI.Analysis.Normed.Function.Holder.HolderMap E F α := by
  let C := (compact_C1_holder f hf hfc hα hα1).choose
  have hsup := (compact_C1_holder f hf hfc hα hα1).choose_spec.2.1
  have hholder := (compact_C1_holder f hf hfc hα hα1).choose_spec.2.2
  exact OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα
    (BoundedContinuousFunction.ofNormedAddCommGroup f hf.continuous C hsup)
    (by
      intro x y
      change ‖f x - f y‖ ≤ _
      simpa only [dist_eq_norm] using hholder x y)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem compactC1Holder_value {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (x : E) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (compactC1Holder f hf hfc hα hα1) x = f x := by
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def cutoffCommutatorEntry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (v w x : E) : ℝ :=
  u x * fderiv ℝ (fderiv ℝ χ) x v w +
  fderiv ℝ χ x v * fderiv ℝ u x w + fderiv ℝ u x v * fderiv ℝ χ x w

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoff_hessian_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (hχ : ContDiff ℝ 2 χ) (hu : ContDiff ℝ 2 u) (v w x : E) :
    fderiv ℝ (fderiv ℝ (fun y => χ y * u y)) x v w =
      χ x * fderiv ℝ (fderiv ℝ u) x v w + cutoffCommutatorEntry χ u v w x := by
  rw [OAI.Analysis.PDE.Dirichlet.hessian_mul hχ hu]
  simp only [cutoffCommutatorEntry]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_cutoffCommutatorEntry {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (hχ : ContDiff ℝ 3 χ) (hu : ContDiff ℝ 2 u) (v w : E) :
    ContDiff ℝ 1 (cutoffCommutatorEntry χ u v w) := by
  have hDχ : ContDiff ℝ 2 (fderiv ℝ χ) := hχ.fderiv_right (by norm_num)
  have hDDχ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ χ)) := hDχ.fderiv_right (by norm_num)
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  exact (((hu.of_le (by norm_num)).mul
    ((hDDχ.clm_apply contDiff_const).clm_apply contDiff_const)).add
    (((hDχ.of_le (by norm_num)).clm_apply contDiff_const).mul
      (hDu.clm_apply contDiff_const))).add
    ((hDu.clm_apply contDiff_const).mul
      ((hDχ.of_le (by norm_num)).clm_apply contDiff_const))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_cutoffCommutatorEntry {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (hχc : HasCompactSupport χ) (v w : E) :
    HasCompactSupport (cutoffCommutatorEntry χ u v w) := by
  have hDD : HasCompactSupport (fun x => fderiv ℝ (fderiv ℝ χ) x v w) := by
    apply ((hχc.fderiv (𝕜 := ℝ)).fderiv_apply ℝ v).mono
    intro x hx
    contrapose! hx
    simp only [Function.mem_support, not_not] at hx ⊢
    rw [hx]
    rfl
  exact (hDD.mul_left.add ((hχc.fderiv_apply ℝ v).mul_right)).add
    ((hχc.fderiv_apply ℝ w).mul_left)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nondivergence_cutoff {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (χ u : EuclideanSpace ℝ (Fin m) → ℝ)
    (hχ : ContDiff ℝ 2 χ) (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin m)) :
    nondivergenceOperator A (fun y => χ y * u y) x =
      χ x * nondivergenceOperator A u x +
        ∑ i, ∑ j, A x i j * cutoffCommutatorEntry χ u
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) x := by
  unfold nondivergenceOperator
  simp_rw [cutoff_hessian_entry χ u hχ hu, mul_add, Finset.sum_add_distrib]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

end OAI.Analysis.PDE.Schauder
end
end WrapFile1120

noncomputable section WrapFile1121
noncomputable section
open Set Metric
open scoped Topology BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoff_holder_product {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (χ : E → ℝ) (g : E → F) {α H K M : ℝ}
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχh : ∀ x y, |χ x - χ y| ≤ K * ‖x - y‖ ^ α)
    (hgh : ∀ x y, ‖g x - g y‖ ≤ H * ‖x - y‖ ^ α)
    (hgm : ∀ x, χ x ≠ 0 → ‖g x‖ ≤ M) :
    (∀ x, ‖χ x • g x‖ ≤ M) ∧
    (∀ x y, ‖χ x • g x - χ y • g y‖ ≤ (H + K * M) * ‖x - y‖ ^ α) := by
  have hone (x) : |χ x| ≤ 1 := by rw [abs_of_nonneg (hχ x).1]; exact (hχ x).2
  have hb (x y) (hx : χ x ≠ 0) :
      ‖χ x • g x - χ y • g y‖ ≤ (H + K * M) * ‖x - y‖ ^ α := by
    have he : χ x • g x - χ y • g y =
        χ y • (g x - g y) + (χ x - χ y) • g x := by
      simp only [smul_sub, sub_smul]
      abel
    rw [he]
    calc
      _ ≤ ‖χ y • (g x - g y)‖ + ‖(χ x - χ y) • g x‖ := norm_add_le _ _
      _ = |χ y| * ‖g x - g y‖ + |χ x - χ y| * ‖g x‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * (H * ‖x - y‖ ^ α) + (K * ‖x - y‖ ^ α) * M := by
        apply add_le_add
        · exact mul_le_mul (hone y) (hgh x y) (norm_nonneg _) (by norm_num)
        · exact mul_le_mul (hχh x y) (hgm x hx) (norm_nonneg _)
            (mul_nonneg hK (Real.rpow_nonneg (norm_nonneg _) _))
      _ = _ := by ring
  constructor
  · intro x
    by_cases hx : χ x = 0
    · simpa only [hx, zero_smul, norm_zero] using hM
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hone x) (hgm x hx) (norm_nonneg _) (by norm_num)).trans_eq (one_mul M)
  · intro x y
    by_cases hx : χ x = 0
    · by_cases hy : χ y = 0
      · simp only [hx, hy, zero_smul, sub_self, norm_zero]
        positivity
      · simpa only [norm_sub_rev] using hb y x hy
    · exact hb x y hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def dilatedDifference {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (f : E → F) (x₀ : E) (r : ℝ) (x : E) : F :=
  f x₀ - f (x₀ + r • x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dilatedDifference_holder {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α r : ℝ}
    (hr : 0 ≤ r) (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ x y : E) :
    ‖dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r x - dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r y‖ ≤
      (‖f‖ * r ^ α) * ‖x - y‖ ^ α := by
  have he : x₀ + r • x - (x₀ + r • y) = r • (x - y) := by
    rw [smul_sub]
    abel
  have h := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (x₀ + r • x) (x₀ + r • y)
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    Real.mul_rpow hr (norm_nonneg _)] at h
  have he' : dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r x -
      dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r y =
      -(OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + r • x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + r • y)) := by
    unfold dilatedDifference
    abel
  rw [he', norm_neg]
  exact h.trans_eq (by ring)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dilatedDifference_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α r : ℝ}
    (hr : 0 ≤ r) (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ x : E) :
    ‖dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r x‖ ≤ (‖f‖ * r ^ α) * ‖x‖ ^ α := by
  simpa only [dilatedDifference, smul_zero, add_zero, sub_self, sub_zero] using
    dilatedDifference_holder hr f x₀ x 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_localized_difference_holder
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ : E) (r : ℝ), 0 ≤ r →
      ∃ B : OAI.Analysis.Normed.Function.Holder.HolderMap E F α,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = radialCutoff 1 x •
          dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r x) ∧
        ‖B‖ ≤ C * ‖f‖ * r ^ α ∧
        (∀ x, x ∉ closedBall 0 2 → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0) := by
  obtain ⟨K, hK, hχsup, hχholder⟩ := compact_C1_holder (radialCutoff (E := E) 1)
    ((contDiff_radialCutoff 1).of_le (by simp))
    (hasCompactSupport_radialCutoff zero_lt_one) hα hα1
  let C := (1 + K) * (1 + (2 : ℝ) ^ α)
  have hp : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₁ : (2 : ℝ) ^ α ≤ C := by dsimp [C]; nlinarith
  have hC₂ : 1 + K * (2 : ℝ) ^ α ≤ C := by dsimp [C]; nlinarith
  refine ⟨C, hC, ?_⟩
  intro f x₀ r hr
  let H := ‖f‖ * r ^ α
  have hH : 0 ≤ H := mul_nonneg (norm_nonneg f) (Real.rpow_nonneg hr _)
  let g := dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r
  have hgm : ∀ x, radialCutoff 1 x ≠ 0 → ‖g x‖ ≤ H * (2 : ℝ) ^ α := by
    intro x hx
    have hx2 : ‖x‖ ≤ 2 := by
      by_contra hh
      exact hx (radialCutoff_zero zero_lt_one (by linarith [lt_of_not_ge hh]))
    exact (dilatedDifference_bound hr f x₀ x).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hx2 hα) hH)
  have hprod := cutoff_holder_product (radialCutoff (E := E) 1) g hH hK.le
    (mul_nonneg hH hp.le) (fun x => ⟨radialCutoff_nonneg 1 x, radialCutoff_le_one 1 x⟩)
    (by simpa only [Real.norm_eq_abs] using hχholder)
    (dilatedDifference_holder hr f x₀) hgm
  have hsup : ∀ x, ‖radialCutoff 1 x • g x‖ ≤ C * H := by
    intro x
    exact (hprod.1 x).trans (by nlinarith [mul_le_mul_of_nonneg_right hC₁ hH])
  have hholder : ∀ x y, ‖radialCutoff 1 x • g x - radialCutoff 1 y • g y‖ ≤
      (C * H) * (dist x y) ^ α := by
    intro x y
    rw [dist_eq_norm]
    apply (hprod.2 x y).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
    nlinarith [mul_le_mul_of_nonneg_right hC₂ hH]
  have hg : Continuous g := by
    exact continuous_const.sub (f.val.1.continuous.comp
      (continuous_const.add (continuous_const.smul continuous_id)))
  let b : E →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => radialCutoff 1 x • g x) ((contDiff_radialCutoff 1).continuous.smul hg) (C * H) hsup
  let B : OAI.Analysis.Normed.Function.Holder.HolderMap E F α := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b hholder
  refine ⟨B, (fun x => rfl), ?_, ?_⟩
  · have hb : ‖b‖ ≤ C * H :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (mul_nonneg hC.le hH) hsup
    calc
      ‖B‖ ≤ max ‖b‖ (C * H) := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα b (mul_nonneg hC.le hH) hholder
      _ ≤ C * H := max_le hb le_rfl
      _ = _ := by dsimp [H]; ring
  · intro x hx
    change radialCutoff 1 x • g x = 0
    have hx2 : 2 < ‖x‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hx
    rw [radialCutoff_zero zero_lt_one (by linarith), zero_smul]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1121

noncomputable section WrapFile1122
noncomputable section
open Set Metric
open scoped Topology BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : ContDiff ℝ 2 u) (L : E →L[ℝ] E) (x₀ x v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => u (x₀ + L y))) x v w =
      fderiv ℝ (fderiv ℝ u) (x₀ + L x) (L v) (L w) := by
  let φ := fun y => x₀ + L y
  have hφ (y) : HasFDerivAt φ L y := by
    simpa only [zero_add] using (L.hasFDerivAt (x := y)).const_add x₀
  have hφc : ContDiff ℝ 2 φ := contDiff_const.add L.contDiff
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDcomp : ContDiff ℝ 1 (fderiv ℝ (u ∘ φ)) := (hu.comp hφc).fderiv_right (by norm_num)
  have he : (fun y => fderiv ℝ (u ∘ φ) y w) = fun y => fderiv ℝ u (φ y) (L w) := by
    funext y
    rw [fderiv_comp y (hu.differentiable (by norm_num) _) (hφ y).differentiableAt, (hφ y).fderiv]
    rfl
  change fderiv ℝ (fderiv ℝ (u ∘ φ)) x v w = _
  rw [← fderiv_apply_const _ x w v (hDcomp.differentiable one_ne_zero x), he]
  have hfun : (fun y => fderiv ℝ u (φ y) (L w)) = (fun y => fderiv ℝ u y (L w)) ∘ φ := rfl
  rw [hfun, fderiv_comp x ((hD.clm_apply contDiff_const).differentiable one_ne_zero _)
    (hφ x).differentiableAt, (hφ x).fderiv, ContinuousLinearMap.comp_apply,
    fderiv_apply_const _ (φ x) (L w) (L v) (hD.differentiable one_ne_zero _)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nondivergence_dilate {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (x₀ x : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    nondivergenceOperator (fun y => A (x₀ + r • y)) (fun y => u (x₀ + r • y)) x =
      r ^ 2 * nondivergenceOperator A u (x₀ + r • x) := by
  have hD (v w : EuclideanSpace ℝ (Fin m)) :=
    second_fderiv_comp_affine u hu (r • ContinuousLinearMap.id ℝ _) x₀ x v w
  simp only [smul_apply, ContinuousLinearMap.id_apply] at hD
  unfold nondivergenceOperator
  simp_rw [hD]
  simp only [map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def holderAffinePullback {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
    (hα : 0 ≤ α) (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ : E) (r : ℝ) : OAI.Analysis.Normed.Function.Holder.HolderMap E F α := by
  let φ : C(E, E) := ⟨fun x => x₀ + r • x, continuous_const.add (continuous_const.smul continuous_id)⟩
  let b : E →ᵇ F := (OAI.Analysis.Normed.Function.Holder.HolderMap.value f).compContinuous φ
  refine OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b (C := ‖f‖ * |r| ^ α) ?_
  intro x y
  change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + r • x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + r • y)‖ ≤ _
  have he : x₀ + r • x - (x₀ + r • y) = r • (x - y) := by rw [smul_sub]; abel
  have h := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (x₀ + r • x) (x₀ + r • y)
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg _) (norm_nonneg _)] at h
  rw [dist_eq_norm]
  exact h.trans_eq (by ring)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem holderAffinePullback_value {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : 0 ≤ α) (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ : E) (r : ℝ) (x : E) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderAffinePullback hα f x₀ r) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + r • x) := rfl

end OAI.Analysis.PDE.Schauder
end
end WrapFile1122
