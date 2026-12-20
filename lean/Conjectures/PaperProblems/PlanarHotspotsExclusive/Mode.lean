import Conjectures.PaperProblems.PlanarHotspotsExclusive.Contraction
import Conjectures.PaperProblems.PlanarHotspotsExclusive.Derivatives
import Conjectures.PaperProblems.PlanarHotspotsExclusive.Variational

/- SPDX-License-Identifier: Apache-2.0
The weak Neumann equation and its extension to smooth interior tests of finite energy.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace PlanarHotspotsExclusiveProof

structure Mode (D : Domain) (u : ℂ → ℝ) : Prop where
  sm : ContDiffOn ℝ ∞ u D.U
  ct : ContinuousOn u (closure D.U)
  gr : MemLp (gradient u) 2 D.m
  ne : ∃ x ∈ D.U, u x ≠ 0
  weak : ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f →
    (∫ x in D.U, inner ℝ (gradient u x) (gradient f x)) =
      D.mu * (∫ x in D.U, u x * f x)

namespace Mode

variable {D : Domain} {u f : ℂ → ℝ} (h : Mode D u)

include h

lemma lp : MemLp u 2 D.m := D.lp h.ct

lemma grad_sm : ContDiffOn ℝ ∞ (gradient u) D.U := smoothOn_grad D.op h.sm

lemma grad_ct : ContinuousOn (gradient u) D.U := h.grad_sm.continuousOn

lemma weak_l2 (hf : ContDiff ℝ ∞ f) :
    inner ℝ (l2 D.m (gradient u)) (l2 D.m (gradient f)) =
      D.mu * inner ℝ (l2 D.m u) (l2 D.m f) := by
  rw [l2_inner h.gr (D.lp (continuous_grad hf).continuousOn),
    l2_real h.lp (D.lp hf.continuous.continuousOn)]
  exact h.weak f hf

lemma weak_on (hf : ContDiffOn ℝ ∞ f D.U) (hl : MemLp f 2 D.m) (hg : MemLp (gradient f) 2 D.m) :
    (∫ x in D.U, inner ℝ (gradient u x) (gradient f x)) =
      D.mu * (∫ x in D.U, u x * f x) := by
  rw [← l2_inner h.gr hg,← l2_real h.lp hl]
  have hs := D.approx_grad hf hg
  have ht := D.shrink_l2 hf.continuousOn hl
  apply tendsto_nhds_unique (tendsto_const_nhds.inner hs)
  refine ((tendsto_const_nhds.inner ht).const_mul D.mu).congr' ?_
  filter_upwards [eventually_shrink] with t ht'
  obtain ⟨g,hg',h1,h2⟩ := D.shrink_test_l2 hf ht'
  simpa only [h1,h2] using (h.weak_l2 hg').symm

lemma energy : sq D.m (gradient u) = D.mu * sq D.m u := by
  simpa only [real_inner_self_eq_norm_sq,sq_real,sq,pow_two,Real.norm_eq_abs,abs_mul_abs_self]
    using h.weak_on h.sm h.lp h.gr

lemma mass : 0 < sq D.m u := by
  apply sq_pos h.lp
  intro he
  obtain ⟨x,hx,hu⟩ := h.ne
  exact hu (Measure.eqOn_open_of_ae_eq he D.op h.sm.continuousOn continuousOn_const hx)

lemma grad_pos : 0 < sq D.m (gradient u) := by
  rw [h.energy]
  exact mul_pos D.mu_pos h.mass

lemma grad_ne : ¬ (gradient u =ᵐ[D.m] 0) := by
  intro he
  have hz := h.grad_pos
  rw [sq_congr he] at hz
  simp [sq] at hz

end Mode
end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
The first and second order equations for the gradient field.
-/
noncomputable section
open MeasureTheory Complex Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace PlanarHotspotsExclusiveProof.Mode

variable {D : Domain} {u : ℂ → ℝ} (h : Mode D u)
include h

lemma grad_div {x : ℂ} (hx : x ∈ D.U) :
    2 * (dz (gradient u) x).re + D.mu * u x = 0 := by
  have hc := sm_re (smooth_dz D.op h.grad_sm)
  have hn : ContinuousOn (fun z => 2 * (dz (gradient u) z).re + D.mu * u z) D.U :=
    (continuousOn_const.mul hc.continuousOn).add (continuousOn_const.mul h.sm.continuousOn)
  refine fundamental D.op hn ?_ x hx
  intro φ hφ
  have hv := h.weak φ hφ.sm
  rw [hφ.div_ibp D.op h.grad_sm] at hv
  have hi := (hφ.int_mul D.op hc.continuousOn).integrableOn (s := D.U)
  have hj := (hφ.int_mul D.op h.sm.continuousOn).integrableOn (s := D.U)
  simp only [add_mul,mul_assoc]
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul]
  linarith

lemma grad_dz {x : ℂ} (hx : x ∈ D.U) :
    dz (gradient u) x = (-(D.mu:ℂ) / 2) * (u x:ℂ) := by
  have h₁ := h.grad_div hx
  have h₂ := grad_curl (h.sm.contDiffAt (D.nhds hx))
  apply Complex.ext
  · simp only [mul_re,div_ofNat_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    linarith
  · simp only [mul_im,div_ofNat_im,neg_im,ofReal_im,neg_zero,zero_div,zero_mul,mul_zero,add_zero,h₂]

lemma grad_second {x : ℂ} (hx : x ∈ D.U) :
    dz (db (gradient u)) x = (-(D.mu:ℂ) / 4) * gradient u x := by
  have he : dz (gradient u) =ᶠ[𝓝 x] fun y => (-(D.mu:ℂ) / 2) * (u y:ℂ) :=
    mem_of_superset (D.nhds hx) fun _ hy => h.grad_dz hy
  have hu := diff_at D.op h.sm hx
  rw [mixed (h.grad_sm.contDiffAt (D.nhds hx)),db_eq he,db_const_mul _ (diff_real hu),
    db_real hu]
  ring

lemma grad_dz_lp : MemLp (dz (gradient u)) 2 D.m := by
  have hl : MemLp (fun x => (u x:ℂ)) 2 D.m := h.lp.ofReal
  exact (hl.const_mul (-(D.mu:ℂ) / 2)).ae_eq (D.ae.mono fun _ hx => (h.grad_dz hx).symm)

lemma grad_eq_energy : 4 * sq D.m (dz (gradient u)) = D.mu * sq D.m (gradient u) := by
  rw [h.energy, sq_congr (g := fun x => (-(D.mu:ℂ) / 2) * (u x:ℂ))
    (D.ae.mono fun _ hx => h.grad_dz hx),sq,sq]
  simp only [norm_mul,norm_div,norm_neg,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_of_nonneg D.mu_pos.le,mul_pow,integral_const_mul]
  ring

end PlanarHotspotsExclusiveProof.Mode
end

/- SPDX-License-Identifier: Apache-2.0
Invariance of the smooth Rayleigh quotients under linear isometric equivalences.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace PlanarHotspotsExclusiveProof

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]

lemma grad_pull (e : E ≃ₗᵢ[ℝ] G) {f : G → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f (e x)) : gradient (f ∘ e) x = e.symm (gradient f (e x)) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left,← e.inner_map_map (e.symm _) v,e.apply_symm_apply,inner_gradient_left,
    fderiv_comp x hf e.hasFDerivAt.differentiableAt,e.hasFDerivAt.fderiv]
  rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G]

def quotients (U : Set E) : Set ℝ :=
  {q | ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
    (∫ x in U, f x) = 0 ∧ ¬ f =ᵐ[volume.restrict U] 0 ∧
    q = (∫ x in U, ‖gradient f x‖^2) / (∫ x in U, (f x)^2)}

variable (e : E ≃ₗᵢ[ℝ] G) {U : Set G}

lemma restrict_isometry (ho : IsOpen U) :
    MeasurePreserving e (volume.restrict (e ⁻¹' U)) (volume.restrict U) :=
  e.measurePreserving.restrict_preimage ho.measurableSet

lemma integral_pull (ho : IsOpen U) (f : G → ℝ) :
    (∫ x in e ⁻¹' U, f (e x)) = ∫ y in U, f y :=
  (restrict_isometry e ho).integral_comp e.toMeasurableEquiv.measurableEmbedding f

lemma quotients_sub (ho : IsOpen U) : quotients U ⊆ quotients (e ⁻¹' U) := by
  rintro q ⟨f,hf,hm,hn,rfl⟩
  refine ⟨f ∘ e,hf.comp e.contDiff,(integral_pull e ho f).trans hm,?_,?_⟩
  · intro he
    apply hn
    rw [← (restrict_isometry e ho).map_eq]
    exact (show MeasurableEmbedding e from e.toMeasurableEquiv.measurableEmbedding).ae_map_iff.mpr he
  · have hg (x : E) : ‖gradient (f ∘ e) x‖ = ‖gradient f (e x)‖ := by
      rw [grad_pull e (hf.differentiable (by simp) (e x)),e.symm.norm_map]
    simp only [Function.comp_apply,hg]
    rw [integral_pull e ho (fun y => ‖gradient f y‖ ^ 2),integral_pull e ho (fun y => (f y)^2)]

lemma quotients_eq (ho : IsOpen U) : quotients (e ⁻¹' U) = quotients U := by
  refine Subset.antisymm ?_ (quotients_sub e ho)
  have h := quotients_sub e.symm (ho.preimage e.continuous)
  have he : e.symm ⁻¹' (e ⁻¹' U) = U := e.toEquiv.symm_preimage_preimage U
  rwa [he] at h

end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
Transfer of the finite gradient energy and the global smooth weak equation.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace PlanarHotspotsExclusiveProof

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable (e : ℂ ≃ₗᵢ[ℝ] Plane) {Ω : Set Plane} {u : Plane → ℝ} {p : Plane}

def pullDomain (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : Convex ℝ Ω) (hp : p ∈ Ω) :
    Domain where
  U := e ⁻¹' Ω
  op := ho.preimage e.continuous
  bd := e.antilipschitzWith.isBounded_preimage hb
  cv := hc.linear_preimage e.toLinearEquiv.toLinearMap
  p := e.symm p
  mem := by rw [mem_preimage,e.apply_symm_apply]; exact hp

lemma pull_gradient (ho : IsOpen Ω) (hs : ContDiffOn ℝ ∞ u Ω)
    (hg : IntegrableOn (fun x => ‖gradient u x‖^2) Ω) :
    MemLp (gradient (u ∘ e)) 2 (volume.restrict (e ⁻¹' Ω)) := by
  have ho' := ho.preimage e.continuous
  have hs' := hs.comp e.contDiff.contDiffOn (mapsTo_preimage e Ω)
  have hc := (smoothOn_grad ho' hs').continuousOn
  apply (memLp_two_iff_integrable_sq_norm (hc.aestronglyMeasurable ho'.measurableSet)).mpr
  have hi := ((restrict_isometry e ho).integrable_comp_emb
    (show MeasurableEmbedding e from e.toMeasurableEquiv.measurableEmbedding)
    (g:=fun x => ‖gradient u x‖^2)).mpr hg
  apply hi.congr
  filter_upwards [ae_restrict_mem ho'.measurableSet] with x hx
  have hd := (hs.contDiffAt (ho.mem_nhds (show e x ∈ Ω from hx))).differentiableAt (by simp)
  rw [grad_pull e hd,e.symm.norm_map]
  rfl

lemma pull_weak (ho : IsOpen Ω) (hs : ContDiffOn ℝ ∞ u Ω)
    (hw : ∀ f : Plane → ℝ, ContDiff ℝ ∞ f →
      (∫ x in Ω, inner ℝ (gradient u x) (gradient f x)) =
        sInf (quotients Ω) * ∫ x in Ω, u x * f x)
    {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) :
    (∫ x in e ⁻¹' Ω, inner ℝ (gradient (u ∘ e) x) (gradient g x)) =
      sInf (quotients (e ⁻¹' Ω)) * ∫ x in e ⁻¹' Ω, (u ∘ e) x * g x := by
  let f := g ∘ e.symm
  have hf : ContDiff ℝ ∞ f := hg.comp e.symm.contDiff
  have he : f ∘ e = g := funext fun x => by simp [f]
  have hi : (∫ x in e ⁻¹' Ω, inner ℝ (gradient (u ∘ e) x) (gradient g x)) =
      ∫ x in Ω, inner ℝ (gradient u x) (gradient f x) := by
    rw [← integral_pull e ho (fun y => inner ℝ (gradient u y) (gradient f y))]
    apply setIntegral_congr_fun (ho.preimage e.continuous).measurableSet
    intro x hx
    have hd := (hs.contDiffAt (ho.mem_nhds (show e x ∈ Ω from hx))).differentiableAt (by simp)
    change inner ℝ (gradient (u ∘ e) x) (gradient g x) = inner ℝ (gradient u (e x)) (gradient f (e x))
    rw [← he,grad_pull e hd,grad_pull e (hf.differentiable (by simp) (e x)),e.symm.inner_map_map]
  rw [hi,hw f hf,quotients_eq e ho,← integral_pull e ho (fun y => u y * f y)]
  simp only [Function.comp_apply,f,e.symm_apply_apply]

lemma pull_mode (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : Convex ℝ Ω) (hp : p ∈ Ω)
    (hs : ContDiffOn ℝ ∞ u Ω) (ht : ContinuousOn u (closure Ω))
    (hg : IntegrableOn (fun x => ‖gradient u x‖^2) Ω) (hn : ∃ x ∈ Ω, u x ≠ 0)
    (hw : ∀ f : Plane → ℝ, ContDiff ℝ ∞ f →
      (∫ x in Ω, inner ℝ (gradient u x) (gradient f x)) =
        sInf (quotients Ω) * ∫ x in Ω, u x * f x) :
    Mode (pullDomain e ho hb hc hp) (u ∘ e) := by
  have hm : MapsTo e (e ⁻¹' Ω) Ω := mapsTo_preimage e Ω
  refine ⟨hs.comp e.contDiff.contDiffOn hm,ht.comp e.continuous.continuousOn (hm.closure e.continuous),
    pull_gradient e ho hs hg,?_,fun _ hf => pull_weak e ho hs hw hf⟩
  obtain ⟨x,hx,hne⟩ := hn
  refine ⟨e.symm x,?_,?_⟩
  · change e (e.symm x) ∈ Ω
    rwa [e.apply_symm_apply]
  · rwa [Function.comp_apply,e.apply_symm_apply]

end PlanarHotspotsExclusiveProof
end
