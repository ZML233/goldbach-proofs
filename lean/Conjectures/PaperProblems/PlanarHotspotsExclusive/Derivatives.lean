import Conjectures.PaperProblems.PlanarHotspotsExclusive.Geometry
import Conjectures.PaperProblems.PlanarHotspotsExclusive.Tests

/- SPDX-License-Identifier: Apache-2.0
Wirtinger derivatives of complex fields on the real plane.
-/
noncomputable section
open Complex Set Filter
open scoped ContDiff Topology ComplexConjugate
namespace PlanarHotspotsExclusiveProof

def dz (f : ℂ → ℂ) (x : ℂ) := (fderiv ℝ f x 1 - I * fderiv ℝ f x I) / 2
def db (f : ℂ → ℂ) (x : ℂ) := (fderiv ℝ f x 1 + I * fderiv ℝ f x I) / 2

variable {f g : ℂ → ℂ} {x : ℂ} {U : Set ℂ}

lemma dz_eq (he : f =ᶠ[𝓝 x] g) : dz f x = dz g x := by
  rw [dz,dz,he.fderiv_eq]

lemma db_eq (he : f =ᶠ[𝓝 x] g) : db f x = db g x := by
  rw [db,db,he.fderiv_eq]

lemma dz_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dz (fun y => f y + g y) x = dz f x + dz g x := by
  simp only [dz,fderiv_fun_add hf hg,add_apply]
  ring

lemma db_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    db (fun y => f y + g y) x = db f x + db g x := by
  simp only [db,fderiv_fun_add hf hg,add_apply]
  ring

lemma dz_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dz (fun y => f y - g y) x = dz f x - dz g x := by
  simp only [dz,fderiv_fun_sub hf hg,sub_apply]
  ring

lemma db_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    db (fun y => f y - g y) x = db f x - db g x := by
  simp only [db,fderiv_fun_sub hf hg,sub_apply]
  ring

lemma dz_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dz (fun y => f y * g y) x = dz f x * g x + f x * dz g x := by
  simp only [dz,fderiv_fun_mul hf hg,add_apply,smul_apply,smul_eq_mul]
  ring

lemma db_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    db (fun y => f y * g y) x = db f x * g x + f x * db g x := by
  simp only [db,fderiv_fun_mul hf hg,add_apply,smul_apply,smul_eq_mul]
  ring

lemma dz_const_mul (a : ℂ) (hf : DifferentiableAt ℝ f x) :
    dz (fun y => a * f y) x = a * dz f x := by
  simp only [dz,fderiv_const_mul hf,smul_apply,smul_eq_mul]
  ring

lemma db_const_mul (a : ℂ) (hf : DifferentiableAt ℝ f x) :
    db (fun y => a * f y) x = a * db f x := by
  simp only [db,fderiv_const_mul hf,smul_apply,smul_eq_mul]
  ring

lemma df_conj (hf : DifferentiableAt ℝ f x) (v : ℂ) :
    fderiv ℝ (fun y => conj (f y)) x v = conj (fderiv ℝ f x v) := by
  change fderiv ℝ (conjCLE ∘ f) x v = _
  rw [fderiv_comp x conjCLE.differentiableAt hf,conjCLE.hasFDerivAt.fderiv]
  rfl

lemma dz_conj (hf : DifferentiableAt ℝ f x) :
    dz (fun y => conj (f y)) x = conj (db f x) := by
  simp only [dz,db,df_conj hf,map_div₀,map_add,map_mul,conj_I,map_ofNat]
  ring

lemma db_conj (hf : DifferentiableAt ℝ f x) :
    db (fun y => conj (f y)) x = conj (dz f x) := by
  simp only [dz,db,df_conj hf,map_div₀,map_sub,map_mul,conj_I,map_ofNat]
  ring

lemma df_holo {a : ℂ} (hf : HasDerivAt f a x) (v : ℂ) :
    fderiv ℝ f x v = v * a := by
  rw [hf.differentiableAt.fderiv_restrictScalars ℝ,hf.hasFDerivAt.fderiv]
  rfl

lemma dz_holo {a : ℂ} (hf : HasDerivAt f a x) : dz f x = a := by
  rw [dz,df_holo hf,df_holo hf,one_mul,← mul_assoc,I_mul_I]
  ring

lemma db_holo {a : ℂ} (hf : HasDerivAt f a x) : db f x = 0 := by
  rw [db,df_holo hf,df_holo hf,one_mul,← mul_assoc,I_mul_I]
  ring

lemma holo_of_db (hf : DifferentiableAt ℝ f x) (hb : db f x = 0) : DifferentiableAt ℂ f x := by
  rw [db,div_eq_zero_iff] at hb
  have h := congrArg (I * ·) (hb.resolve_right (by norm_num))
  rw [mul_add,← mul_assoc I I,I_mul_I,mul_zero,neg_one_mul] at h
  exact differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hf,(eq_of_sub_eq_zero
    (by rw [sub_eq_add_neg]; exact h)).symm⟩

lemma smooth_dz (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (dz f) U := by
  have hd := hf.fderiv_of_isOpen ho (m:=∞) (by simp)
  exact ((hd.clm_apply contDiffOn_const).sub (contDiffOn_const.mul
    (hd.clm_apply contDiffOn_const))).div_const _

lemma smooth_db (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (db f) U := by
  have hd := hf.fderiv_of_isOpen ho (m:=∞) (by simp)
  exact ((hd.clm_apply contDiffOn_const).add (contDiffOn_const.mul
    (hd.clm_apply contDiffOn_const))).div_const _

lemma dz_re (f : ℂ → ℂ) (x : ℂ) :
    2 * (dz f x).re = (fderiv ℝ f x 1).re + (fderiv ℝ f x I).im := by
  simp only [dz,div_ofNat_re,sub_re,I_mul_re]
  ring

lemma dz_im (f : ℂ → ℂ) (x : ℂ) :
    2 * (dz f x).im = (fderiv ℝ f x 1).im - (fderiv ℝ f x I).re := by
  simp only [dz,div_ofNat_im,sub_im,I_mul_im]
  ring

lemma gradient_re (u : ℂ → ℝ) (x : ℂ) : (gradient u x).re = fderiv ℝ u x 1 := by
  rw [← inner_gradient_left,Complex.inner,one_mul,conj_re]

lemma gradient_im (u : ℂ → ℝ) (x : ℂ) : (gradient u x).im = fderiv ℝ u x I := by
  rw [← inner_gradient_left,Complex.inner,I_mul_re,conj_im,neg_neg]

lemma df_ofReal {u : ℂ → ℝ} (hu : DifferentiableAt ℝ u x) (v : ℂ) :
    fderiv ℝ (fun y => (u y:ℂ)) x v = (fderiv ℝ u x v:ℂ) := by
  change fderiv ℝ (ofRealCLM ∘ u) x v = _
  rw [fderiv_comp x ofRealCLM.differentiableAt hu,ofRealCLM.hasFDerivAt.fderiv]
  rfl

lemma db_real {u : ℂ → ℝ} (hu : DifferentiableAt ℝ u x) :
    db (fun y => (u y:ℂ)) x = gradient u x / 2 := by
  unfold db
  rw [df_ofReal hu,df_ofReal hu,← gradient_re,← gradient_im,mul_comm I,re_add_im]

lemma dz_real {u : ℂ → ℝ} (hu : DifferentiableAt ℝ u x) :
    dz (fun y => (u y:ℂ)) x = conj (gradient u x) / 2 := by
  have h := dz_conj (f:= fun y => (u y:ℂ)) (ofRealCLM.differentiableAt.comp x hu)
  simpa only [conj_ofReal,db_real hu,map_div₀,map_ofNat] using h

end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
Mixed derivatives and the vanishing curl of gradients.
-/
noncomputable section
open Complex Set Filter
open scoped ContDiff Topology ComplexConjugate
namespace PlanarHotspotsExclusiveProof

variable {f g : ℂ → ℂ} {x : ℂ} {U : Set ℂ}

lemma df_re (hf : DifferentiableAt ℝ f x) (v : ℂ) :
    fderiv ℝ (fun y => (f y).re) x v = (fderiv ℝ f x v).re := by
  change fderiv ℝ (reCLM ∘ f) x v = _
  rw [fderiv_comp x reCLM.differentiableAt hf,reCLM.hasFDerivAt.fderiv]
  rfl

lemma df_im (hf : DifferentiableAt ℝ f x) (v : ℂ) :
    fderiv ℝ (fun y => (f y).im) x v = (fderiv ℝ f x v).im := by
  change fderiv ℝ (imCLM ∘ f) x v = _
  rw [fderiv_comp x imCLM.differentiableAt hf,imCLM.hasFDerivAt.fderiv]
  rfl

lemma sm_re (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (fun y => (f y).re) U :=
  reCLM.contDiff.comp_contDiffOn hf

lemma sm_im (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (fun y => (f y).im) U :=
  imCLM.contDiff.comp_contDiffOn hf

lemma sm_real {u : ℂ → ℝ} (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (fun y => (u y:ℂ)) U := ofRealCLM.contDiff.comp_contDiffOn hu

lemma sm_conj (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (fun y => conj (f y)) U :=
  conjCLE.contDiff.comp_contDiffOn hf

lemma diff_conj (hf : DifferentiableAt ℝ f x) : DifferentiableAt ℝ (fun y => conj (f y)) x :=
  conjCLE.differentiableAt.comp x hf

lemma diff_real {u : ℂ → ℝ} (hu : DifferentiableAt ℝ u x) :
    DifferentiableAt ℝ (fun y => (u y:ℂ)) x := ofRealCLM.differentiableAt.comp x hu

lemma diff_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℂ → E}
    (ho : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) (hx : x ∈ U) : DifferentiableAt ℝ u x :=
  (hu.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)

lemma diff_df {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℂ → E}
    (hu : ContDiffAt ℝ ∞ u x) (v : ℂ) :
    DifferentiableAt ℝ (fun y => fderiv ℝ u y v) x :=
  ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)

lemma second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℂ → E}
    (hu : ContDiffAt ℝ ∞ u x) (v w : ℂ) :
    fderiv ℝ (fun y => fderiv ℝ u y v) x w = fderiv ℝ (fderiv ℝ u) x w v := by
  have hd := (hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [fderiv_clm_apply hd (differentiableAt_const (c:=v))]
  simp

lemma grad_curl {u : ℂ → ℝ} (hu : ContDiffAt ℝ ∞ u x) :
    (dz (gradient u) x).im = 0 := by
  have hd : DifferentiableAt ℝ (gradient u) x := by
    apply (InnerProductSpace.toDual ℝ ℂ).symm.differentiableAt.comp x
    exact (hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h := dz_im (gradient u) x
  rw [← df_im hd,← df_re hd] at h
  simp only [gradient_im,gradient_re,second hu] at h
  rw [(hu.isSymmSndFDerivAt (by simp)).eq 1 I,sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

lemma grad_holo {a : ℂ} (hf : HasDerivAt f a x) :
    gradient (fun y => (f y).re) x = conj a := by
  have hd := hf.differentiableAt.restrictScalars ℝ
  apply Complex.ext
  · rw [gradient_re,df_re hd,df_holo hf,one_mul,conj_re]
  · rw [gradient_im,df_re hd,df_holo hf,I_mul_re,conj_im]

lemma df_dz (hf : ContDiffAt ℝ ∞ f x) (v : ℂ) :
    fderiv ℝ (dz f) x v =
      (fderiv ℝ (fderiv ℝ f) x v 1 - I * fderiv ℝ (fderiv ℝ f) x v I) / 2 := by
  have h₁ := diff_df hf 1
  have h₂ := diff_df hf I
  have hi : DifferentiableAt ℝ (fun y => I * fderiv ℝ f y I) x := h₂.const_mul _
  have hh : DifferentiableAt ℝ (fun y => fderiv ℝ f y 1 - I * fderiv ℝ f y I) x := h₁.sub hi
  unfold dz
  simp only [div_eq_mul_inv,fderiv_mul_const hh,fderiv_fun_sub h₁ hi,
    fderiv_const_mul h₂,smul_apply,smul_eq_mul,sub_apply,second hf]
  ring

lemma df_db (hf : ContDiffAt ℝ ∞ f x) (v : ℂ) :
    fderiv ℝ (db f) x v =
      (fderiv ℝ (fderiv ℝ f) x v 1 + I * fderiv ℝ (fderiv ℝ f) x v I) / 2 := by
  have h₁ := diff_df hf 1
  have h₂ := diff_df hf I
  have hi : DifferentiableAt ℝ (fun y => I * fderiv ℝ f y I) x := h₂.const_mul _
  have hh : DifferentiableAt ℝ (fun y => fderiv ℝ f y 1 + I * fderiv ℝ f y I) x := h₁.add hi
  unfold db
  simp only [div_eq_mul_inv,fderiv_mul_const hh,fderiv_fun_add h₁ hi,
    fderiv_const_mul h₂,smul_apply,smul_eq_mul,add_apply,second hf]
  ring

lemma mixed (hf : ContDiffAt ℝ ∞ f x) : dz (db f) x = db (dz f) x := by
  rw [dz,df_db hf,df_db hf,db,df_dz hf,df_dz hf,(hf.isSymmSndFDerivAt (by simp)).eq 1 I]
  ring

end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
Integration by parts for Wirtinger derivatives.
-/
noncomputable section
open MeasureTheory Complex Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace PlanarHotspotsExclusiveProof

lemma int_re {m : Measure ℂ} {f : ℂ → ℂ} (hf : Integrable f m) :
    (∫ x, (f x).re ∂m) = (∫ x, f x ∂m).re := integral_re hf

lemma int_im {m : Measure ℂ} {f : ℂ → ℂ} (hf : Integrable f m) :
    (∫ x, (f x).im ∂m) = (∫ x, f x ∂m).im := integral_im hf

lemma inner_mul (a b : ℂ) : inner ℝ a b = (a * conj b).re := by
  rw [real_inner_comm,Complex.inner]

lemma inner_rot (a b : ℂ) : inner ℝ a (I * b) = (a * conj b).im := by
  rw [inner_mul,map_mul,conj_I,neg_mul,mul_neg,neg_re,← mul_assoc,
    mul_comm a I,mul_assoc,I_mul_re,neg_neg]

namespace Test
variable {U : Set ℂ} {f φ : ℂ → ℂ}

lemma ofReal {g : ℂ → ℝ} (hg : Test U g) : Test U (fun x => (g x:ℂ)) :=
  ⟨ofRealCLM.contDiff.comp hg.sm,hg.cs.comp_left (map_zero ofRealCLM),
    (tsupport_comp_subset (map_zero ofRealCLM) _).trans hg.sub⟩

lemma conjTest (hφ : Test U φ) : Test U (fun x => conj (φ x)) :=
  ⟨conjCLE.contDiff.comp hφ.sm,hφ.cs.comp_left (map_zero conjCLE),
    (tsupport_comp_subset (map_zero conjCLE) _).trans hφ.sub⟩

lemma reTest (hφ : Test U φ) : Test U (fun x => (φ x).re) :=
  ⟨reCLM.contDiff.comp hφ.sm,hφ.cs.comp_left (map_zero reCLM),
    (tsupport_comp_subset (map_zero reCLM) _).trans hφ.sub⟩

lemma imTest (hφ : Test U φ) : Test U (fun x => (φ x).im) :=
  ⟨imCLM.contDiff.comp hφ.sm,hφ.cs.comp_left (map_zero imCLM),
    (tsupport_comp_subset (map_zero imCLM) _).trans hφ.sub⟩

lemma dz_test (hφ : Test U φ) : Test U (dz φ) := by
  have h := ((hφ.deriv 1).sub' ((hφ.deriv I).mul_const_left I)).mul_const_left (2⁻¹:ℂ)
  unfold dz
  simpa only [div_eq_inv_mul] using h

lemma db_test (hφ : Test U φ) : Test U (db φ) := by
  have h := ((hφ.deriv 1).add ((hφ.deriv I).mul_const_left I)).mul_const_left (2⁻¹:ℂ)
  unfold db
  simpa only [div_eq_inv_mul] using h

lemma dz_zero (hφ : Test U φ) (ho : IsOpen U) : (∫ x in U, dz φ x) = 0 := by
  unfold dz
  rw [integral_div,integral_sub (hφ.deriv 1).int.integrableOn
    ((hφ.deriv I).int.integrableOn.const_mul I),integral_const_mul,
    hφ.integral_deriv_zero ho,hφ.integral_deriv_zero ho]
  ring

lemma db_zero (hφ : Test U φ) (ho : IsOpen U) : (∫ x in U, db φ x) = 0 := by
  unfold db
  rw [integral_div,integral_add (hφ.deriv 1).int.integrableOn
    ((hφ.deriv I).int.integrableOn.const_mul I),integral_const_mul,
    hφ.integral_deriv_zero ho,hφ.integral_deriv_zero ho]
  ring

lemma dz_ibp (hφ : Test U φ) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    (∫ x in U, f x * dz φ x) = - ∫ x in U, dz f x * φ x := by
  have he : EqOn (dz (fun x => f x * φ x)) (fun x => dz f x * φ x + f x * dz φ x) U :=
    fun x hx => dz_mul (diff_at ho hf hx) (hφ.sm.differentiable (by simp) x)
  have h := (hφ.mul ho hf).dz_zero ho
  rw [setIntegral_congr_fun ho.measurableSet he,
    integral_add (hφ.int_mul ho (smooth_dz ho hf).continuousOn).integrableOn
      (hφ.dz_test.int_mul ho hf.continuousOn).integrableOn,add_comm] at h
  exact eq_neg_of_add_eq_zero_left h

lemma db_ibp (hφ : Test U φ) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    (∫ x in U, f x * db φ x) = - ∫ x in U, db f x * φ x := by
  have he : EqOn (db (fun x => f x * φ x)) (fun x => db f x * φ x + f x * db φ x) U :=
    fun x hx => db_mul (diff_at ho hf hx) (hφ.sm.differentiable (by simp) x)
  have h := (hφ.mul ho hf).db_zero ho
  rw [setIntegral_congr_fun ho.measurableSet he,
    integral_add (hφ.int_mul ho (smooth_db ho hf).continuousOn).integrableOn
      (hφ.db_test.int_mul ho hf.continuousOn).integrableOn,add_comm] at h
  exact eq_neg_of_add_eq_zero_left h

lemma grad_test {g : ℂ → ℝ} (hg : Test U g) : Test U (gradient g) := by
  have he : (fun x => 2 * db (fun y => (g y:ℂ)) x) = gradient g := by
    funext x
    rw [db_real (hg.sm.differentiable (by simp) x)]
    ring
  rw [← he]
  exact hg.ofReal.db_test.mul_const_left 2

lemma grad_ibp {g : ℂ → ℝ} (hg : Test U g) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    (∫ x in U, f x * conj (gradient g x)) = -2 * ∫ x in U, dz f x * (g x:ℂ) := by
  have he (x : ℂ) : f x * conj (gradient g x) = 2 * (f x * dz (fun y => (g y:ℂ)) x) := by
    rw [dz_real (hg.sm.differentiable (by simp) x)]
    ring
  simp only [he,integral_const_mul,hg.ofReal.dz_ibp ho hf,neg_mul,mul_neg]

lemma div_ibp {g : ℂ → ℝ} (hg : Test U g) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    (∫ x in U, inner ℝ (f x) (gradient g x)) = -2 * ∫ x in U, (dz f x).re * g x := by
  have h := congrArg Complex.re (hg.grad_ibp ho hf)
  rw [← int_re (hg.grad_test.conjTest.int_mul ho hf.continuousOn).integrableOn,
    neg_mul,neg_re,mul_re,← int_re (hg.ofReal.int_mul ho (smooth_dz ho hf).continuousOn).integrableOn] at h
  simpa only [inner_mul,(show (2:ℂ).re = 2 by norm_num),(show (2:ℂ).im = 0 by norm_num),zero_mul,sub_zero,mul_re,ofReal_re,ofReal_im,
    mul_zero,neg_mul] using h

lemma curl_ibp {g : ℂ → ℝ} (hg : Test U g) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    (∫ x in U, inner ℝ (f x) (I * gradient g x)) = -2 * ∫ x in U, (dz f x).im * g x := by
  have h := congrArg Complex.im (hg.grad_ibp ho hf)
  rw [← int_im (hg.grad_test.conjTest.int_mul ho hf.continuousOn).integrableOn,
    neg_mul,neg_im,mul_im,← int_im (hg.ofReal.int_mul ho (smooth_dz ho hf).continuousOn).integrableOn] at h
  simpa only [inner_rot,(show (2:ℂ).re = 2 by norm_num),(show (2:ℂ).im = 0 by norm_num),zero_mul,add_zero,mul_im,ofReal_re,ofReal_im,
    mul_zero,zero_add,neg_mul] using h

end Test
end PlanarHotspotsExclusiveProof
end
