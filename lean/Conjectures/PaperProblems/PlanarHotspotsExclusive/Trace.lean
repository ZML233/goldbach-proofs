import Conjectures.PaperProblems.PlanarHotspotsExclusive.Cutoff
import Conjectures.PaperProblems.PlanarHotspotsExclusive.Hodge
import Conjectures.PaperProblems.PlanarHotspotsExclusive.Mode

/- SPDX-License-Identifier: Apache-2.0
A smooth bounded real multiplier with bounded gradient preserves the weak normal condition.
-/
noncomputable section
open MeasureTheory Complex Set Filter
open scoped ContDiff Topology ComplexConjugate
namespace PlanarHotspotsExclusiveProof

structure RealFactor (D : Domain) (b : ℂ → ℝ) : Prop where
  sm : ContDiffOn ℝ ∞ b D.U
  lp : MemLp b ⊤ D.m
  gr : MemLp (gradient b) ⊤ D.m

def scale (b : ℂ → ℝ) (X : ℂ → ℂ) (x : ℂ) := (b x : ℂ) * X x

lemma grad_product {f b : ℂ → ℝ} {x : ℂ} (hb : DifferentiableAt ℝ b x)
    (hf : DifferentiableAt ℝ f x) :
    gradient (fun y => b y * f y) x = (b x:ℂ) * gradient f x + (f x:ℂ) * gradient b x := by
  apply ext_inner_right ℝ
  intro v
  rw [← real_smul,← real_smul,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    inner_gradient_left,inner_gradient_left,inner_gradient_left,
    fderiv_fun_mul hb hf,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]

namespace RealFactor

variable {D : Domain} {b f u : ℂ → ℝ} {X : ℂ → ℂ} {x : ℂ} (r : RealFactor D b)
include r

lemma prod_grad_lp (hf : ContDiff ℝ ∞ f) :
    MemLp (gradient (fun y => b y * f y)) 2 D.m := by
  have ha : MemLp (fun x => (b x : ℂ) * gradient f x) 2 D.m :=
    r.lp.ofReal.fun_mul (D.grad_lp hf)
  have hb : MemLp (fun x => (f x : ℂ) * gradient b x) 2 D.m :=
    (D.lp hf.continuous.continuousOn (q:=2)).ofReal.fun_mul r.gr
  exact (ha.add hb).ae_eq (D.ae.mono fun x hx =>
    (grad_product (diff_at D.op r.sm hx) (hf.differentiable (by simp) x)).symm)

lemma scale_sm (hs : ContDiffOn ℝ ∞ X D.U) : ContDiffOn ℝ ∞ (scale b X) D.U :=
  (sm_real r.sm).mul hs

lemma scale_lp (hl : MemLp X 2 D.m) : MemLp (scale b X) 2 D.m := r.lp.ofReal.fun_mul hl

lemma scale_dz (hs : ContDiffOn ℝ ∞ X D.U) (hx : x ∈ D.U) :
    dz (scale b X) x = conj (gradient b x) / 2 * X x + (b x:ℂ) * dz X x := by
  have hb := diff_at D.op r.sm hx
  unfold scale
  rw [dz_mul (diff_real hb) (diff_at D.op hs hx),dz_real hb]

lemma scale_der (hs : ContDiffOn ℝ ∞ X D.U) (hl : MemLp X 2 D.m) (hd : MemLp (dz X) 2 D.m) :
    MemLp (dz (scale b X)) 2 D.m := by
  have hb : MemLp (fun x => conj (gradient b x)) ⊤ D.m :=
    conjCLE.toContinuousLinearMap.comp_memLp' r.gr
  have ha : MemLp (fun x => conj (gradient b x) / 2 * X x) 2 D.m :=
    by simpa only [div_eq_inv_mul] using (hb.const_mul (2:ℂ)⁻¹).fun_mul hl (r:=2)
  exact (ha.add (r.scale_lp hd)).ae_eq (D.ae.mono fun _ hx => (r.scale_dz hs hx).symm)

lemma trace_eq (h : Mode D u) (hf : ContDiff ℝ ∞ f) (hx : x ∈ D.U) :
    inner ℝ (scale b (gradient u) x) (gradient f x) -
      -2 * ((dz (scale b (gradient u)) x).re * f x) =
    inner ℝ (gradient u x) (gradient (fun y => b y * f y) x) -
      D.mu * (u x * (b x * f x)) := by
  rw [r.scale_dz h.grad_sm hx,h.grad_dz hx,grad_product (diff_at D.op r.sm hx)
    (hf.differentiable (by simp) x),scale]
  simp only [inner_mul,map_add,map_mul,conj_ofReal,add_re,add_im,mul_re,mul_im,ofReal_re,
    ofReal_im,div_ofNat_re,div_ofNat_im,neg_re,neg_im]
  ring

theorem normal (h : Mode D u) : Normal D (scale b (gradient u)) := by
  have hl := r.scale_lp h.gr
  have hd := r.scale_der h.grad_sm h.gr h.grad_dz_lp
  refine ⟨hl,hd,?_,fun _ hg => hg.curl_ibp D.op (r.scale_sm h.grad_sm)⟩
  intro f hf
  have hv : MemLp f 2 D.m := D.lp hf.continuous.continuousOn
  have hp : MemLp (fun y => b y * f y) 2 D.m := r.lp.fun_mul hv
  have hg := r.prod_grad_lp hf
  have hw := h.weak_on (r.sm.mul hf.contDiffOn) hp hg
  have he := integral_congr_ae (D.ae.mono fun _ hx => r.trace_eq h hf hx)
  have hi : Integrable (fun x => (dz (scale b (gradient u)) x).re * f x) D.m := hd.re.integrable_mul hv
  have hj : Integrable (fun x => u x * (b x * f x)) D.m := h.lp.integrable_mul hp
  rw [integral_sub (integrable_inner_of_memLp hl (D.grad_lp hf))
    (hi.const_mul (-2)),
    integral_sub (integrable_inner_of_memLp h.gr hg) (hj.const_mul D.mu),
    integral_const_mul,integral_const_mul,hw,sub_self] at he
  exact sub_eq_zero.mp he

end RealFactor

namespace Chart
variable {D : Domain} (c : Chart D)

lemma re_factor : RealFactor D (fun x => (c.w x).re) := by
  refine ⟨sm_re c.w_smooth,c.w_top.re,?_⟩
  have hw : MemLp (fun x => conj (deriv c.w x)) ⊤ D.m :=
    conjCLE.toContinuousLinearMap.comp_memLp' c.wp_top
  exact hw.ae_eq (D.ae.mono fun _ hx => (grad_holo (c.at_w hx)).symm)

lemma im_factor : RealFactor D (fun x => (c.w x).im) := by
  refine ⟨sm_im c.w_smooth,c.w_top.im,?_⟩
  have hw : MemLp (fun x => conj (-I * deriv c.w x)) ⊤ D.m :=
    conjCLE.toContinuousLinearMap.comp_memLp' (c.wp_top.const_mul (-I))
  refine hw.ae_eq (D.ae.mono fun x hx => ?_)
  have he := grad_holo ((c.at_w hx).const_mul (-I))
  simpa only [neg_mul,neg_re,I_mul_re,neg_neg] using he.symm

end Chart
end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
The disk-weighted remainder has vanishing weak boundary trace.
-/
noncomputable section
open MeasureTheory Complex Set Filter
open scoped ContDiff Topology ComplexConjugate
namespace PlanarHotspotsExclusiveProof

variable {D : Domain} {X Y Z R : ℂ → ℂ} {f : ℂ → ℝ}

lemma Normal.combine (hy : Normal D Y) (hz : Normal D Z)
    (ha : ∀ᵐ x ∂D.m, X x = Y x + Z x)
    (hb : ∀ᵐ x ∂D.m, dz X x = dz Y x + dz Z x) : Normal D X := by
  have hl : MemLp X 2 D.m := (hy.lp.add hz.lp).ae_eq (ha.mono fun _ hx => hx.symm)
  have hd : MemLp (dz X) 2 D.m := (hy.der.add hz.der).ae_eq (hb.mono fun _ hx => hx.symm)
  have hsum : l2 D.m X = l2 D.m Y + l2 D.m Z := by
    rw [← l2_add hy.lp hz.lp]
    exact (l2_eq_iff hl (hy.lp.add hz.lp)).mpr ha
  refine ⟨hl,hd,?_,?_⟩
  · intro g hg
    have hg' : MemLp g 2 D.m := D.lp hg.continuous.continuousOn
    have hi : Integrable (fun x => (dz Y x).re * g x) D.m := hy.der.re.integrable_mul hg'
    have hj : Integrable (fun x => (dz Z x).re * g x) D.m := hz.der.re.integrable_mul hg'
    rw [← D.gl_pair hl hg,hsum,inner_add_left,D.gl_pair hy.lp hg,D.gl_pair hz.lp hg,
      hy.div _ hg,hz.div _ hg,← mul_add,← integral_add hi hj]
    congr 1
    apply integral_congr_ae
    filter_upwards [hb] with x hx using by rw [hx,add_re,add_mul]
  · intro g hg
    have hg' : MemLp g 2 D.m := D.lp hg.sm.continuous.continuousOn
    have hi : Integrable (fun x => (dz Y x).im * g x) D.m := hy.der.im.integrable_mul hg'
    have hj : Integrable (fun x => (dz Z x).im * g x) D.m := hz.der.im.integrable_mul hg'
    rw [← D.rot_pair hl hg,hsum,inner_add_left,D.rot_pair hy.lp hg,D.rot_pair hz.lp hg,
      hy.curl _ hg,hz.curl _ hg,← mul_add,← integral_add hi hj]
    congr 1
    apply integral_congr_ae
    filter_upwards [hb] with x hx using by rw [hx,add_im,add_mul]

namespace Chart
variable (c : Chart D)

lemma weight_ibp (hs : ContDiffOn ℝ ∞ Y D.V) (hl : MemLp Y 2 D.m)
    (hd : MemLp (dz Y) 2 D.m) (hm : MemLp R 2 D.m) (hn : BoundedNear D.p R)
    (he : ∀ x ∈ D.V, Y x = c.e x * R x) (hf : ContDiff ℝ ∞ f) :
    (∫ x in D.U, Y x * conj (gradient f x)) = -2 * ∫ x in D.U, dz Y x * (f x:ℂ) := by
  let W := fun x => Y x * (f x:ℂ)
  let V := fun x => R x * (f x:ℂ)
  have hfc : Continuous (fun x => (f x : ℂ)) := ofRealCLM.continuous.comp hf.continuous
  have hs' : ContDiffOn ℝ ∞ W D.V := hs.mul (sm_real hf.contDiffOn)
  have hl' : MemLp V 2 D.m := hm.fun_mul (D.lp hfc.continuousOn (q:=⊤))
  have hn' : BoundedNear D.p V := hn.mul (near_of_cont hfc.continuousAt)
  have hi : Integrable (fun x => dz Y x * (f x:ℂ)) D.m :=
    hd.integrable_mul (D.lp hfc.continuousOn (q:=2))
  have hj : Integrable (fun x => Y x * conj (gradient f x)) D.m :=
    hl.integrable_mul (lp_conj (D.grad_lp hf))
  have he' : dz W =ᵐ[D.m] fun x => dz Y x * (f x:ℂ) + Y x * conj (gradient f x) / 2 := by
    filter_upwards [D.vae] with x hx
    have ha := hf.differentiable (by simp) x
    unfold W
    rw [dz_mul (diff_at D.vo hs hx) (diff_real ha),dz_real ha,← mul_div_assoc]
  have hi' : Integrable (dz W) D.m := (hi.add (hj.div_const 2)).congr he'.symm
  have hh := c.stokes hs' hi' hl' hn' (fun x hx => by unfold W V; rw [he x hx,mul_assoc])
  rw [integral_congr_ae he',integral_add hi (hj.div_const 2),integral_div] at hh
  linear_combination 2 * hh

lemma weight_normal (hs : ContDiffOn ℝ ∞ Y D.V) (hl : MemLp Y 2 D.m)
    (hd : MemLp (dz Y) 2 D.m) (hm : MemLp R 2 D.m) (hn : BoundedNear D.p R)
    (he : ∀ x ∈ D.V, Y x = c.e x * R x) : Normal D Y := by
  have hi {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) :
      Integrable (fun x => Y x * conj (gradient g x)) D.m :=
    hl.integrable_mul (lp_conj (D.grad_lp hg))
  have hj {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) :
      Integrable (fun x => dz Y x * (g x : ℂ)) D.m :=
    hd.integrable_mul (D.lp hg.continuous.continuousOn (q:=2)).ofReal
  refine ⟨hl,hd,?_,?_⟩
  · intro g hg
    have h := congrArg Complex.re (c.weight_ibp hs hl hd hm hn he hg)
    rw [← int_re (hi hg),neg_mul,neg_re,mul_re,← int_re (hj hg)] at h
    simpa only [inner_mul,(show (2:ℂ).re = 2 by norm_num),(show (2:ℂ).im = 0 by norm_num),
      zero_mul,sub_zero,mul_re,ofReal_re,ofReal_im,mul_zero,neg_mul] using h
  · intro g hg
    have h := congrArg Complex.im (c.weight_ibp hs hl hd hm hn he hg.sm)
    rw [← int_im (hi hg.sm),neg_mul,neg_im,mul_im,← int_im (hj hg.sm)] at h
    simpa only [inner_rot,(show (2:ℂ).re = 2 by norm_num),(show (2:ℂ).im = 0 by norm_num),
      zero_mul,add_zero,mul_im,ofReal_re,ofReal_im,mul_zero,zero_add,neg_mul] using h

lemma trial_normal (hs : ContDiffOn ℝ ∞ X D.V) (hl : MemLp X 2 D.m)
    (hd : MemLp (dz X) 2 D.m) (hz : Normal D Z) (hsm : ContDiffOn ℝ ∞ Z D.U)
    (hm : MemLp R 2 D.m) (hn : BoundedNear D.p R)
    (he : ∀ x ∈ D.V, X x = Z x + c.e x * R x) : Normal D X := by
  let Y := fun x => X x - Z x
  have hs' : ContDiffOn ℝ ∞ Y D.V := hs.sub (hsm.mono D.vu)
  have hl' : MemLp Y 2 D.m := hl.sub hz.lp
  have he' : dz Y =ᵐ[D.m] fun x => dz X x - dz Z x :=
    D.vae.mono fun _ hx => dz_sub (diff_at D.vo hs hx) (diff_at D.op hsm hx.1)
  have hd' : MemLp (dz Y) 2 D.m := (hd.sub hz.der).ae_eq he'.symm
  have hy := c.weight_normal hs' hl' hd' hm hn (fun x hx => by unfold Y; rw [he x hx,add_sub_cancel_left])
  exact hy.combine hz (Eventually.of_forall fun _ => (sub_add_cancel _ _).symm)
    (he'.mono fun _ hx => by rw [hx,sub_add_cancel])

end Chart
end PlanarHotspotsExclusiveProof
end
