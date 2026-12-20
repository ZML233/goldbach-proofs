import Conjectures.PaperProblems.PlanarHotspotsExclusive.Contraction
import Conjectures.PaperProblems.PlanarHotspotsExclusive.Derivatives
import Conjectures.PaperProblems.PlanarHotspotsExclusive.Variational
import Conjectures.PaperProblems.PlanarHotspotsExclusive.Weyl

/- SPDX-License-Identifier: Apache-2.0
Weak solutions of the first order equation on a general open set.
-/
noncomputable section
open MeasureTheory Complex Set Filter Metric
open scoped ContDiff Topology ComplexConjugate Laplacian
namespace PlanarHotspotsExclusiveProof

variable {U : Set ℂ} {u f : ℂ → ℂ}

def WeakAnti (U : Set ℂ) (u : ℂ → ℂ) : Prop :=
  ∀ φ : ℂ → ℂ, Test U φ → (∫ x in U, u x * dz φ x) = 0

lemma laplace_dz {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (x : ℂ) :
    ((Δ g) x:ℂ) = 4 * dz (db (fun y => (g y:ℂ))) x := by
  have h1 (x : ℂ) := db_real (hg.differentiable (by simp) x)
  have he : db (fun y => (g y:ℂ)) = fun y => 2⁻¹ * gradient g y :=
    funext fun y => by rw [h1,div_eq_inv_mul]
  have hd := (smooth_grad hg).differentiable (by simp) x
  rw [he,dz_const_mul _ hd]
  have hx := dz_re (gradient g) x
  rw [← df_re hd,← df_im hd] at hx
  simp only [gradient_re,gradient_im,second hg.contDiffAt] at hx
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    iteratedFDeriv_two_apply,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [← hx]
  have hi := grad_curl (x:=x) hg.contDiffAt
  have hreal : ((dz (gradient g) x).re:ℂ) = dz (gradient g) x := by
    simpa only [hi,ofReal_zero,zero_mul,add_zero] using re_add_im (dz (gradient g) x)
  rw [ofReal_mul,hreal]
  push_cast
  ring

lemma WeakAnti.indicator_pde (h : WeakAnti U u) {B : Set ℂ} (hs : B ⊆ U) :
    Helmholtz.WeakEquation B 0 (B.indicator u) := by
  intro g hg hc hsub
  have ht : Test B g := ⟨hg,hc,hsub⟩
  have hφ := ht.ofReal.db_test
  have he := h _ (hφ.subdomain hs)
  rw [(hφ.dz_test.subdomain hs).restrict_mul] at he
  rw [neg_zero,zero_smul]
  have heq (x : ℂ) : (Δ g) x • B.indicator u x =
      4 * (u x * dz (db (fun y => (g y:ℂ))) x) := by
    rw [Complex.real_smul,laplace_dz hg]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      ring
    · rw [indicator_of_notMem hx,hφ.dz_test.zero_out hx]
      ring
  simp only [heq,integral_const_mul,he,mul_zero]

lemma WeakAnti.smooth (h : WeakAnti U u) (ho : IsOpen U) (hu : LocallyIntegrableOn u U) :
    ∃ f : ℂ → ℂ, ContDiffOn ℝ ∞ f U ∧ f =ᵐ[volume.restrict U] u := by
  obtain ⟨f,hf,he⟩ := Weyl.representative (u:=u) ho (by
    intro x
    obtain ⟨R,hR,hx⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds x.property)
    have hs : ball (x:ℂ) R ⊆ U := ball_subset_closedBall.trans hx
    have hi : IntegrableOn u (ball (x:ℂ) R) :=
      (hu.integrableOn_compact_subset hx (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have hl : Integrable ((ball (x:ℂ) R).indicator u) volume :=
      (integrable_indicator_iff measurableSet_ball).mpr hi
    obtain ⟨v,hv,hev⟩ := Weyl.local_representative hl.locallyIntegrable hR (h.indicator_pde hs)
    refine ⟨R,hR,hs,v,hv,?_⟩
    filter_upwards [hev] with y hy
    intro hm
    exact (hy hm).trans (indicator_of_mem (ball_subset_ball (by linarith : R/4 ≤ R) hm) _))
  exact ⟨f,hf,(ae_restrict_iff' ho.measurableSet).mpr he⟩

lemma fundamentalC (ho : IsOpen U) (hf : ContinuousOn f U)
    (h : ∀ g : ℂ → ℝ, Test U g → (∫ x in U, f x * (g x:ℂ)) = 0) :
    ∀ x ∈ U, f x = 0 := by
  have hr : ContinuousOn (fun y => (f y).re) U := reCLM.continuous.comp_continuousOn hf
  have hi : ContinuousOn (fun y => (f y).im) U := imCLM.continuous.comp_continuousOn hf
  intro x hx
  apply Complex.ext
  · refine fundamental ho hr ?_ x hx
    intro g hg
    have e := int_re (hg.ofReal.int_mul ho hf).integrableOn (m := volume.restrict U)
    simpa only [h g hg,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,zero_re] using e
  · refine fundamental ho hi ?_ x hx
    intro g hg
    have e := int_im (hg.ofReal.int_mul ho hf).integrableOn (m := volume.restrict U)
    simpa only [h g hg,mul_im,ofReal_re,ofReal_im,mul_zero,zero_add,zero_im] using e

lemma WeakAnti.analytic (h : WeakAnti U u) (ho : IsOpen U) (hu : LocallyIntegrableOn u U) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ (fun x => conj (f x)) =ᵐ[volume.restrict U] u := by
  obtain ⟨g,hg,he⟩ := h.smooth ho hu
  have hz : ∀ x ∈ U, dz g x = 0 := by
    apply fundamentalC ho (smooth_dz ho hg).continuousOn
    intro φ hφ
    have hw := h _ hφ.ofReal
    rw [← neg_eq_zero,← hφ.ofReal.dz_ibp ho hg,← hw]
    apply integral_congr_ae
    filter_upwards [he] with x hx using by rw [hx]
  refine ⟨fun y => conj (g y),?_,?_⟩
  · intro x hx
    have hd := diff_at ho hg hx
    exact (holo_of_db (diff_conj hd) (by rw [db_conj hd,hz x hx,map_zero])).differentiableWithinAt
  · simpa only [starRingEnd_self_apply] using he

end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
Smooth gradients and rotated gradients as a real subspace of the field space.
-/
noncomputable section
open MeasureTheory Complex Set Filter
open scoped ContDiff Topology InnerProductSpace ComplexConjugate
namespace PlanarHotspotsExclusiveProof

lemma Test.zero (U : Set ℂ) : Test U (0 : ℂ → ℝ) := by
  refine ⟨contDiff_const,?_,?_⟩
  · rw [HasCompactSupport,tsupport_zero]
    exact isCompact_empty
  · rw [tsupport_zero]
    exact empty_subset _

lemma lp_conj {m : Measure ℂ} {f : ℂ → ℂ} (h : MemLp f 2 m) :
    MemLp (fun x => conj (f x)) 2 m := conjCLE.toContinuousLinearMap.comp_memLp' h

lemma l2_rep {m : Measure ℂ} (Y : Lp ℂ 2 m) : l2 m Y = Y := Lp.ext (l2_coe (Lp.memLp Y))

lemma l2_rot {m : Measure ℂ} {f : ℂ → ℂ} (h : MemLp f 2 m) :
    l2 m (fun x => I * f x) = I • l2 m f := l2_smul h I

lemma grad_scale {f : ℂ → ℝ} {x : ℂ} (hf : DifferentiableAt ℝ f x) (a : ℝ) :
    gradient (fun y => a * f y) x = a • gradient f x := by
  change gradient (fun y => a • f y) x = _
  unfold gradient
  rw [fderiv_fun_const_smul hf,map_smul]

namespace Domain
variable (D : Domain)

abbrev Fields := Lp ℂ 2 D.m

def gl (u : ℂ → ℝ) : D.Fields := l2 D.m (gradient u)

lemma grad_lp {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) : MemLp (gradient u) 2 D.m :=
  D.lp (continuous_grad hu).continuousOn

lemma gl_add {u v : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    D.gl (fun x => u x + v x) = D.gl u + D.gl v := by
  have he : gradient (fun x => u x + v x) = fun x => gradient u x + gradient v x := by
    funext x
    simpa only [one_mul,one_smul] using grad_add_mul (hu.differentiable (by simp) x)
      (hv.differentiable (by simp) x) 1
  rw [gl,he,l2_add (D.grad_lp hu) (D.grad_lp hv)]
  rfl

lemma gl_mul {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (a : ℝ) :
    D.gl (fun x => a * u x) = a • D.gl u := by
  have he : gradient (fun x => a * u x) = fun x => a • gradient u x :=
    funext fun x => grad_scale (hu.differentiable (by simp) x) a
  rw [gl,he,l2_smul (D.grad_lp hu)]
  rfl

lemma gl_zero : D.gl 0 = 0 := by
  simpa using! D.gl_mul (u := 0) contDiff_const 0

lemma gl_center (u : ℂ → ℝ) : D.gl (D.center u) = D.gl u := by
  rw [gl,gl,show gradient (D.center u) = gradient u from funext (D.center_grad u)]

def directions : Submodule ℝ D.Fields := by
  refine { carrier := {Y | ∃ u v : ℂ → ℝ, ContDiff ℝ ∞ u ∧ Test D.U v ∧ Y = D.gl u + I • D.gl v},
           zero_mem' := ?_, add_mem' := ?_, smul_mem' := ?_ }
  · rintro _ _ ⟨u,v,hu,hv,rfl⟩ ⟨a,b,ha,hb,rfl⟩
    refine ⟨_,_,hu.add ha,hv.add hb,?_⟩
    rw [D.gl_add hu ha,D.gl_add hv.sm hb.sm,smul_add]
    abel
  · exact ⟨0,0,contDiff_const,Test.zero _,by rw [D.gl_zero,smul_zero,add_zero]⟩
  · rintro t _ ⟨u,v,hu,hv,rfl⟩
    refine ⟨fun x => t * u x,_,contDiff_const.mul hu,hv.mul_const_left t,?_⟩
    rw [D.gl_mul hu,D.gl_mul hv.sm,smul_add,smul_comm t I]

lemma gl_mem {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) : D.gl u ∈ D.directions :=
  ⟨u,0,hu,Test.zero _,by rw [D.gl_zero,smul_zero,add_zero]⟩

lemma rot_mem {g : ℂ → ℝ} (hg : Test D.U g) : I • D.gl g ∈ D.directions :=
  ⟨0,g,contDiff_const,hg,by rw [D.gl_zero,zero_add]⟩

lemma gl_pair {Y : ℂ → ℂ} (hY : MemLp Y 2 D.m) {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) :
    inner ℝ (l2 D.m Y) (D.gl u) = ∫ x in D.U, inner ℝ (Y x) (gradient u x) :=
  l2_inner hY (D.grad_lp hu)

lemma rot_pair {Y : ℂ → ℂ} (hY : MemLp Y 2 D.m) {g : ℂ → ℝ} (hg : Test D.U g) :
    inner ℝ (l2 D.m Y) (I • D.gl g) = ∫ x in D.U, inner ℝ (Y x) (I * gradient g x) := by
  rw [gl,← l2_rot (D.grad_lp hg.sm)]
  exact l2_inner hY ((D.grad_lp hg.sm).const_mul I)

lemma gl_perp_rot {u g : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (hg : Test D.U g) :
    inner ℝ (D.gl u) (I • D.gl g) = 0 := by
  rw [gl,D.rot_pair (D.grad_lp hu) hg,hg.curl_ibp D.op (smooth_grad hu).contDiffOn]
  simp only [grad_curl hu.contDiffAt,zero_mul,integral_zero,mul_zero]

end Domain
end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
Density by orthogonal complements, following the Hodge argument of
OpenAI, OAI-369, Hodge.lean and Potentials.lean, at
d8a83e95f2784780115951f4e26343f0de305676. See LICENSE and NOTICE.
The tests here are smooth. Contractions replace boundary regularity.
-/
noncomputable section
open MeasureTheory Complex Set Filter
open scoped ContDiff Topology InnerProductSpace ComplexConjugate
namespace PlanarHotspotsExclusiveProof.Domain

variable (D : Domain) {Y : D.Fields}

lemma perp_complex (hy : Y ∈ D.directionsᗮ) {g : ℂ → ℝ} (hg : Test D.U g) :
    (∫ x in D.U, Y x * conj (gradient g x)) = 0 := by
  have h := (D.directions.mem_orthogonal' Y).mp hy
  have hr := h _ (D.gl_mem hg.sm)
  have hi := h _ (D.rot_mem hg)
  have hm : Integrable (fun x => Y x * conj (gradient g x)) D.m := (Lp.memLp Y).integrable_mul (lp_conj (D.grad_lp hg.sm))
  rw [← l2_rep Y,D.gl_pair (Lp.memLp Y) hg.sm] at hr
  rw [← l2_rep Y,D.rot_pair (Lp.memLp Y) hg] at hi
  apply Complex.ext
  · rw [← int_re hm,zero_re]
    simpa only [inner_mul] using hr
  · rw [← int_im hm,zero_im]
    simpa only [inner_rot] using hi

lemma perp_dz (hy : Y ∈ D.directionsᗮ) {g : ℂ → ℝ} (hg : Test D.U g) :
    (∫ x in D.U, Y x * dz (fun z => (g z:ℂ)) x) = 0 := by
  have he (x : ℂ) := dz_real (hg.sm.differentiable (by simp) x)
  simp only [he,← mul_div_assoc,integral_div,D.perp_complex hy hg,zero_div]

lemma perp_weak (hy : Y ∈ D.directionsᗮ) : WeakAnti D.U Y := by
  intro φ hφ
  let a (x : ℂ) := ((φ x).re:ℂ)
  let b (x : ℂ) := ((φ x).im:ℂ)
  have ha : Test D.U a := hφ.reTest.ofReal
  have hb : Test D.U b := hφ.imTest.ofReal
  have he : φ = fun x => a x + I * b x := by
    funext x
    unfold a b
    rw [mul_comm I,re_add_im]
  have hd (x : ℂ) : Y x * dz φ x = Y x * dz a x + I * (Y x * dz b x) := by
    have h₁ := ha.sm.differentiable (by simp) x
    have h₂ := hb.sm.differentiable (by simp) x
    have hi : DifferentiableAt ℝ (fun y => I * b y) x := h₂.const_mul I
    rw [he,dz_add h₁ hi,dz_const_mul I h₂]
    ring
  have hi : Integrable (fun x => Y x * dz a x) D.m := (Lp.memLp Y).integrable_mul (ha.dz_test.lp (q:=2))
  have hj : Integrable (fun x => Y x * dz b x) D.m := (Lp.memLp Y).integrable_mul (hb.dz_test.lp (q:=2))
  have h₁ : (∫ x in D.U, Y x * dz a x) = 0 := D.perp_dz hy hφ.reTest
  have h₂ : (∫ x in D.U, Y x * dz b x) = 0 := D.perp_dz hy hφ.imTest
  simp only [hd]
  rw [integral_add hi (hj.const_mul _),integral_const_mul,h₁,h₂,mul_zero,add_zero]

lemma perp_primitive (hy : Y ∈ D.directionsᗮ) :
    ∃ g : ℂ → ℝ, ContDiffOn ℝ ∞ g D.U ∧ gradient g =ᵐ[D.m] Y := by
  let := D.fin
  have hl : IntegrableOn Y D.U := (Lp.memLp Y).integrable (by norm_num)
  obtain ⟨f,hf,he⟩ := (D.perp_weak hy).analytic D.op hl.locallyIntegrableOn
  obtain ⟨c⟩ := Chart.exists_chart D
  obtain ⟨p,_,hp⟩ := c.primitive f hf
  have hd : DifferentiableOn ℂ p D.U :=
    fun x hx => (hp x hx).differentiableAt.differentiableWithinAt
  refine ⟨fun x => (p x).re,sm_re ((hd.contDiffOn D.op).restrict_scalars ℝ),?_⟩
  filter_upwards [D.ae,he] with x hx heq
  exact (grad_holo (hp x hx)).trans heq

lemma perp_zero (hy : Y ∈ D.directionsᗮ) : Y = 0 := by
  obtain ⟨g,hg,he⟩ := D.perp_primitive hy
  have hm := (Lp.memLp Y).ae_eq he.symm
  have hl : l2 D.m (gradient g) = Y := Lp.ext ((l2_coe hm).trans he)
  have ht := D.approx_grad hg hm
  rw [hl] at ht
  apply (inner_self_eq_zero (𝕜:=ℝ)).mp
  refine tendsto_nhds_unique (tendsto_const_nhds.inner ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_shrink] with t h
  obtain ⟨u,hu,_,hu'⟩ := D.shrink_test_l2 hg h
  rw [← hu']
  exact ((D.directions.mem_orthogonal' Y).mp hy _ (D.gl_mem hu)).symm

lemma directions_dense : Dense (D.directions : Set D.Fields) := by
  have hb : D.directionsᗮ = ⊥ := (Submodule.eq_bot_iff _).mpr fun _ h => D.perp_zero h
  intro Y
  rw [← Submodule.topologicalClosure_coe,← Submodule.orthogonal_orthogonal_eq_closure,hb,
    Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

end PlanarHotspotsExclusiveProof.Domain
end

/- SPDX-License-Identifier: Apache-2.0
The Hodge inequality for fields of zero weak normal trace.
Adapted from the variational method in OpenAI, OAI-369, Hodge.lean,
at d8a83e95f2784780115951f4e26343f0de305676. See LICENSE and NOTICE.
-/
noncomputable section
open MeasureTheory Complex Set Filter
open scoped ContDiff Topology InnerProductSpace ComplexConjugate
namespace PlanarHotspotsExclusiveProof

structure Normal (D : Domain) (X : ℂ → ℂ) : Prop where
  lp : MemLp X 2 D.m
  der : MemLp (dz X) 2 D.m
  div : ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f →
    (∫ x in D.U, inner ℝ (X x) (gradient f x)) = -2 * ∫ x in D.U, (dz X x).re * f x
  curl : ∀ g : ℂ → ℝ, Test D.U g →
    (∫ x in D.U, inner ℝ (X x) (I * gradient g x)) = -2 * ∫ x in D.U, (dz X x).im * g x

namespace Domain
variable (D : Domain) {f g : ℂ → ℝ}

def pair (f g : ℂ → ℝ) (x : ℂ) := (f x:ℂ) + g x * I

lemma pair_lp (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    MemLp (pair f g) 2 D.m :=
  D.lp (by unfold pair; have := hf.continuous; have := hg.continuous; fun_prop)

lemma pair_sq (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    sq D.m (pair f g) = (∫ x in D.U, f x ^ 2) + ∫ x in D.U, g x ^ 2 := by
  rw [← integral_add (D.lp hf.continuous.continuousOn (q:=2)).integrable_sq
    (D.lp hg.continuous.continuousOn (q:=2)).integrable_sq]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [Complex.sq_norm,normSq_apply]
  simp [pair,pow_two]

lemma pair_lower (hf : ContDiff ℝ ∞ f) (hm : (∫ x in D.U, f x) = 0)
    (hg : Test D.U g) :
    D.mu * sq D.m (pair f g) ≤ ‖D.gl f + I • D.gl g‖ ^ 2 := by
  rw [D.pair_sq hf hg.sm,mul_add,norm_add_sq_real,D.gl_perp_rot hf hg,norm_smul,
    norm_I,one_mul,mul_zero,add_zero,gl,gl,l2_norm (D.grad_lp hf),l2_norm (D.grad_lp hg.sm)]
  exact add_le_add (D.rayleigh hf hm) (D.dirichlet hg)

lemma pair_inner {A : ℂ → ℂ} (ha : MemLp A 2 D.m)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    inner ℝ (l2 D.m A) (l2 D.m (pair f g)) =
    (∫ x in D.U, (A x).re * f x) + ∫ x in D.U, (A x).im * g x := by
  have hi : Integrable (fun x => (A x).re * f x) D.m :=
    ha.re.integrable_mul (D.lp hf.continuous.continuousOn (q:=2))
  have hj : Integrable (fun x => (A x).im * g x) D.m :=
    ha.im.integrable_mul (D.lp hg.continuous.continuousOn (q:=2))
  rw [l2_inner ha (D.pair_lp hf hg),← integral_add hi hj]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [pair,Complex.inner]
  ring

end Domain

namespace Normal
variable {D : Domain} {X : ℂ → ℂ} (h : Normal D X)
include h

lemma bound_direction {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hm : (∫ x in D.U, f x) = 0)
    (hg : Test D.U g) :
    D.mu * (inner ℝ (l2 D.m X) (D.gl f + I • D.gl g)) ^ 2 ≤
      4 * sq D.m (dz X) * ‖D.gl f + I • D.gl g‖ ^ 2 := by
  have he : inner ℝ (l2 D.m X) (D.gl f + I • D.gl g) =
      -2 * inner ℝ (l2 D.m (dz X)) (l2 D.m (Domain.pair f g)) := by
    rw [inner_add_right,D.gl_pair h.lp hf,D.rot_pair h.lp hg,
      h.div f hf,h.curl g hg,D.pair_inner h.der hf hg.sm,mul_add]
  have hc := real_inner_mul_inner_self_le (l2 D.m (dz X)) (l2 D.m (Domain.pair f g))
  rw [← pow_two, real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    l2_norm h.der,l2_norm (D.pair_lp hf hg.sm)] at hc
  rw [he,mul_pow]
  have h₁ := mul_le_mul_of_nonneg_left hc D.mu_pos.le
  have h₂ := mul_le_mul_of_nonneg_left (D.pair_lower hf hm hg) (sq_nonneg' D.m (dz X))
  nlinarith only [h₁,h₂]

lemma bound_all (Y : D.Fields) :
    D.mu * (inner ℝ (l2 D.m X) Y) ^ 2 ≤ 4 * sq D.m (dz X) * ‖Y‖ ^ 2 := by
  let S := {Z : D.Fields | D.mu * (inner ℝ (l2 D.m X) Z) ^ 2 ≤ 4 * sq D.m (dz X) * ‖Z‖ ^ 2}
  have hc : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  refine closure_minimal (s := (D.directions : Set D.Fields)) ?_ hc (D.directions_dense Y)
  rintro _ ⟨f,g,hf,hg,rfl⟩
  have hb := h.bound_direction (D.center_sm hf) (D.center_mean hf.continuous) hg
  rw [D.gl_center] at hb
  exact hb

theorem hodge : D.mu * sq D.m X ≤ 4 * sq D.m (dz X) := by
  have hb := h.bound_all (l2 D.m X)
  rw [real_inner_self_eq_norm_sq,l2_norm h.lp,pow_two,← mul_assoc] at hb
  rcases (sq_nonneg' D.m X).eq_or_lt with hz | hp
  · rw [← hz,mul_zero]
    exact mul_nonneg (by norm_num) (sq_nonneg' _ _)
  exact le_of_mul_le_mul_right hb hp

end Normal
end PlanarHotspotsExclusiveProof
end
