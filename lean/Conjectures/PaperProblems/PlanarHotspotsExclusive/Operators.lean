import Conjectures.PaperProblems.PlanarHotspotsExclusive.Derivatives
import Conjectures.PaperProblems.PlanarHotspotsExclusive.Disk
import Conjectures.PaperProblems.PlanarHotspotsExclusive.Measure

/- SPDX-License-Identifier: Apache-2.0
First order operators associated to the conformal disk coordinate.
-/
noncomputable section
open MeasureTheory Complex Set Filter
open scoped ContDiff Topology ComplexConjugate
namespace PlanarHotspotsExclusiveProof

lemma mul_conj_sq (a : ℂ) : a * conj a = (‖a‖^2:ℝ) := by
  rw [mul_conj,normSq_eq_norm_sq]

lemma conj_mul_sq (a : ℂ) : conj a * a = (‖a‖^2:ℝ) := by
  rw [mul_comm,mul_conj_sq]

lemma dz_const (a x : ℂ) : dz (fun _ => a) x = 0 := by simp [dz]
lemma db_const (a x : ℂ) : db (fun _ => a) x = 0 := by simp [db]

namespace Chart
variable {D : Domain} (c : Chart D) {x : ℂ} {P : ℂ → ℂ} {U : Set ℂ}

def e (x : ℂ) : ℂ := c.d x
def s (x : ℂ) := deriv c.w x * conj (c.w x)
def L (P : ℂ → ℂ) (x : ℂ) := c.e x * dz P x - 2 * c.s x * P x
def M (P : ℂ → ℂ) (x : ℂ) := c.e x * db P x
def J (P : ℂ → ℂ) (x : ℂ) := deriv c.w x * P x
def B (P : ℂ → ℂ) (x : ℂ) := c.e x * db P x - 2 * conj (c.s x) * P x

lemma e_eq (x : ℂ) : c.e x = 1 - c.w x * conj (c.w x) := by
  rw [e,d,ofReal_sub,ofReal_one,mul_conj_sq]

lemma e_conj (x : ℂ) : conj (c.e x) = c.e x := conj_ofReal _

lemma e_norm (hx : x ∈ D.U) : ‖c.e x‖ = c.d x := by
  rw [e,norm_real,Real.norm_of_nonneg (c.d_pos hx).le]

lemma e_ne (hx : x ∈ D.U) : c.e x ≠ 0 := by
  exact norm_pos_iff.mp ((c.e_norm hx).symm ▸ c.d_pos hx)

lemma e_sm : ContDiffOn ℝ ∞ c.e D.U := sm_real c.d_smooth
lemma wp_diff : DifferentiableOn ℂ (deriv c.w) D.U := c.w_diff.deriv D.op

lemma wp_sm : ContDiffOn ℝ ∞ (deriv c.w) D.U :=
  (c.wp_diff.contDiffOn D.op).restrict_scalars ℝ

lemma s_sm : ContDiffOn ℝ ∞ c.s D.U := c.wp_sm.mul (sm_conj c.w_smooth)

lemma at_e (hx : x ∈ D.U) : DifferentiableAt ℝ c.e x := diff_at D.op c.e_sm hx
lemma at_s (hx : x ∈ D.U) : DifferentiableAt ℝ c.s x := diff_at D.op c.s_sm hx
lemma w_real (hx : x ∈ D.U) : DifferentiableAt ℝ c.w x := diff_at D.op c.w_smooth hx

lemma w_top : MemLp c.w ⊤ D.m := D.bound c.w_diff.continuousOn (fun _ hx => (c.norm_lt hx).le)
lemma wp_top : MemLp (deriv c.w) ⊤ D.m := by
  obtain ⟨_,_,h⟩ := c.deriv_bound
  exact D.bound c.wp_sm.continuousOn h
lemma e_top : MemLp c.e ⊤ D.m :=
  D.bound c.e_sm.continuousOn (fun _ hx => (c.e_norm hx).le.trans (c.d_le _))
lemma s_top : MemLp c.s ⊤ D.m :=
  c.wp_top.fun_mul (conjCLE.toContinuousLinearMap.comp_memLp' c.w_top)

lemma J_lp (hP : MemLp P 2 D.m) : MemLp (c.J P) 2 D.m := c.wp_top.fun_mul hP

lemma L_lp (hP : MemLp P 2 D.m) (hz : MemLp (dz P) 2 D.m) : MemLp (c.L P) 2 D.m :=
  (c.e_top.fun_mul hz).sub ((c.s_top.const_mul 2).fun_mul hP)

lemma dz_e (hx : x ∈ D.U) : dz c.e x = -c.s x := by
  have hw := c.w_real hx
  have hc := diff_conj hw
  have hi : DifferentiableAt ℝ (fun y => c.w y * conj (c.w y)) x := hw.mul hc
  rw [dz_eq (Eventually.of_forall c.e_eq),dz_sub (differentiableAt_const _) hi,dz_const,
    dz_mul hw hc,dz_conj hw,db_holo (c.at_w hx),dz_holo (c.at_w hx),map_zero,mul_zero,add_zero,zero_sub,s]

lemma db_e (hx : x ∈ D.U) : db c.e x = -conj (c.s x) := by
  rw [← db_eq (Eventually.of_forall c.e_conj),db_conj (c.at_e hx),c.dz_e hx,map_neg]

lemma db_s (hx : x ∈ D.U) :
    db c.s x = deriv c.w x * conj (deriv c.w x) := by
  have hp := c.wp_diff.differentiableAt (D.nhds hx)
  unfold s
  rw [db_mul (hp.restrictScalars ℝ) (diff_conj (c.w_real hx)), db_holo hp.hasDerivAt,
    db_conj (c.w_real hx),dz_holo (c.at_w hx),zero_mul,zero_add]

lemma L_sm (ho : IsOpen U) (hs : U ⊆ D.U) (hP : ContDiffOn ℝ ∞ P U) :
    ContDiffOn ℝ ∞ (c.L P) U :=
  ((c.e_sm.mono hs).mul (smooth_dz ho hP)).sub
    ((contDiffOn_const.mul (c.s_sm.mono hs)).mul hP)

lemma M_sm (ho : IsOpen U) (hs : U ⊆ D.U) (hP : ContDiffOn ℝ ∞ P U) :
    ContDiffOn ℝ ∞ (c.M P) U := (c.e_sm.mono hs).mul (smooth_db ho hP)

lemma L_test (hP : Test D.U P) : Test D.U (c.L P) :=
  (hP.dz_test.mul D.op c.e_sm).sub' (hP.mul D.op (contDiffOn_const.mul c.s_sm))

lemma M_test (hP : Test D.U P) : Test D.U (c.M P) := hP.db_test.mul D.op c.e_sm
lemma J_test (hP : Test D.U P) : Test D.U (c.J P) := hP.mul D.op c.wp_sm
lemma B_test (hP : Test D.U P) : Test D.U (c.B P) :=
  (hP.db_test.mul D.op c.e_sm).sub' (hP.mul D.op (contDiffOn_const.mul (sm_conj c.s_sm)))

end Chart
end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
Weighted first order identity on compactly supported fields.
-/
noncomputable section
open MeasureTheory Complex Set Filter
open scoped ContDiff Topology ComplexConjugate
namespace PlanarHotspotsExclusiveProof.Chart
variable {D : Domain} (c : Chart D) {P : ℂ → ℂ}

lemma commutator (hP : Test D.U P) {x : ℂ} (hx : x ∈ D.U) :
    conj (c.s x) * c.L P x + c.s x * c.M P x +
    c.e x * (db (c.L P) x - dz (c.M P) x) =
    -2 * (deriv c.w x * conj (deriv c.w x)) * P x := by
  have h₁ := hP.dz_test.sm.differentiable (by simp) x
  have h₂ := hP.db_test.sm.differentiable (by simp) x
  have hd := hP.sm.differentiable (by simp) x
  have h₃ : DifferentiableAt ℝ (fun y => c.e y * dz P y) x := (c.at_e hx).mul h₁
  have ht : DifferentiableAt ℝ (fun y => 2 * c.s y) x := (c.at_s hx).const_mul _
  have h₄ : DifferentiableAt ℝ (fun y => 2 * c.s y * P y) x := ht.mul hd
  unfold L M
  rw [db_sub h₃ h₄,db_mul (c.at_e hx) h₁,db_mul ht hd,
    db_const_mul _ (c.at_s hx),dz_mul (c.at_e hx) h₂,mixed hP.sm.contDiffAt,
    c.db_e hx,c.dz_e hx,c.db_s hx,c.e_eq,s,map_mul,starRingEnd_self_apply]
  ring

lemma flux (hP : Test D.U P) {x : ℂ} (hx : x ∈ D.U) :
    dz (fun y => c.e y * P y * conj (c.L P y)) x -
    db (fun y => c.e y * P y * conj (c.M P y)) x =
    c.L P x * conj (c.L P x) - c.M P x * conj (c.M P x) -
      2 * (c.J P x * conj (c.J P x)) := by
  have hk := congrArg (starRingEnd ℂ) (c.commutator hP hx)
  simp only [map_add,map_mul,map_sub,map_neg,map_ofNat,starRingEnd_self_apply,c.e_conj] at hk
  have hp := hP.sm.differentiable (by simp) x
  have hd : DifferentiableAt ℝ (fun y => c.e y * P y) x := (c.at_e hx).mul hp
  have hl := (c.L_test hP).sm.differentiable (by simp) x
  have hm := (c.M_test hP).sm.differentiable (by simp) x
  rw [dz_mul hd (diff_conj hl),db_mul hd (diff_conj hm),dz_conj hl,db_conj hm,
    dz_mul (c.at_e hx) hp,db_mul (c.at_e hx) hp,c.dz_e hx,c.db_e hx]
  calc
    _ = c.L P x * conj (c.L P x) - c.M P x * conj (c.M P x) +
      P x * (c.s x * conj (c.L P x) + conj (c.s x) * conj (c.M P x) +
        c.e x * (conj (db (c.L P) x) - conj (dz (c.M P) x))) := by
          unfold L M
          ring
    _ = _ := by
      rw [hk,J,map_mul]
      ring

lemma flux_re (hP : Test D.U P) {x : ℂ} (hx : x ∈ D.U) :
    (dz (fun y => c.e y * P y * conj (c.L P y)) x -
    db (fun y => c.e y * P y * conj (c.M P y)) x).re =
      ‖c.L P x‖ ^ 2 - ‖c.M P x‖ ^ 2 - 2 * ‖c.J P x‖ ^ 2 := by
  rw [c.flux hP hx,mul_conj_sq,mul_conj_sq,mul_conj_sq]
  simp only [sub_re,ofReal_re,mul_re,ofReal_im,mul_zero,sub_zero,(show (2:ℂ).re = 2 by norm_num)]

theorem identity (hP : Test D.U P) :
    sq D.m (c.L P) = sq D.m (c.M P) + 2 * sq D.m (c.J P) := by
  have he := c.e_sm.mul hP.sm.contDiffOn
  have h₁ := (c.L_test hP).conjTest.mul D.op he
  have h₂ := (c.M_test hP).conjTest.mul D.op he
  have hl := (c.L_test hP).lp (q:=2)
  have hm := (c.M_test hP).lp (q:=2)
  have hj := (c.J_test hP).lp (q:=2)
  have hi : Integrable (fun x =>
      dz (fun y => c.e y * P y * conj (c.L P y)) x -
      db (fun y => c.e y * P y * conj (c.M P y)) x) D.m :=
    h₁.dz_test.int.integrableOn.sub h₂.db_test.int.integrableOn
  have hh := int_re hi
  rw [setIntegral_congr_fun D.ms (fun _ hx => c.flux_re hP hx),
    integral_sub h₁.dz_test.int.integrableOn h₂.db_test.int.integrableOn,
    h₁.dz_zero D.op,h₂.db_zero D.op,sub_self,zero_re,
    integral_sub (f := fun x => ‖c.L P x‖^2 - ‖c.M P x‖^2) ((int_sq hl).sub (int_sq hm)) ((int_sq hj).const_mul _),
    integral_sub (int_sq hl) (int_sq hm),integral_const_mul] at hh
  unfold sq
  linarith

lemma B_bound (hP : Test D.U P) : 2 * sq D.m (c.J P) ≤ sq D.m (c.B P) := by
  have hd (x : ℂ) := hP.sm.differentiable (by simp) x
  have he (x : ℂ) : c.L (fun y => conj (P y)) x = conj (c.B P x) := by
    simp only [L,B,dz_conj (hd x),map_sub,map_mul,map_ofNat,c.e_conj,starRingEnd_self_apply]
  have hb := c.identity hP.conjTest
  have hn := sq_nonneg' D.m (c.M (fun y => conj (P y)))
  have hk : sq D.m (c.L (fun y => conj (P y))) = sq D.m (c.B P) := by
    simp only [sq,he,norm_conj]
  have hj : sq D.m (c.J (fun y => conj (P y))) = sq D.m (c.J P) := by
    simp only [sq,J,norm_mul,norm_conj]
  rw [hk,hj] at hb
  linarith

end PlanarHotspotsExclusiveProof.Chart
end

/- SPDX-License-Identifier: Apache-2.0
Pointwise complex identities for the trial fields.
-/
noncomputable section
open Complex
open scoped ComplexConjugate
namespace PlanarHotspotsExclusiveProof.Chart

lemma mass_identity (w p q : ℂ) :
    ‖w*w*p + q‖^2 + ‖p + conj w * conj w * q‖^2 - 2*‖w*p + conj w * q‖^2 =
      ‖(1-w*conj w)*p‖^2 + ‖(1-w*conj w)*q‖^2 := by
  apply ofReal_injective
  simp only [ofReal_sub,ofReal_add,ofReal_mul,ofReal_ofNat,← mul_conj_sq,map_add,
    map_sub,map_one,map_mul,starRingEnd_self_apply]
  ring

lemma energy_identity (w a p b : ℂ) :
    ‖2*w*a*p + w*w*b‖^2 + ‖b‖^2 - 2*‖a*p + w*b‖^2 =
      ‖(1-w*conj w)*b - 2*(a*conj w)*p‖^2 - 2*‖a*p‖^2 := by
  apply ofReal_injective
  simp only [ofReal_sub,ofReal_add,ofReal_mul,ofReal_ofNat,← mul_conj_sq,map_add,
    map_sub,map_one,map_mul,map_ofNat,starRingEnd_self_apply]
  ring

end PlanarHotspotsExclusiveProof.Chart
end

/- SPDX-License-Identifier: Apache-2.0
Real and imaginary combinations of the two trial fields.
-/
noncomputable section
open MeasureTheory Complex Set Filter
open scoped ContDiff Topology ComplexConjugate
namespace PlanarHotspotsExclusiveProof

def average (A B : ℂ → ℂ) (x : ℂ) := (1/2:ℂ) * (A x + B x)
def skew (A B : ℂ → ℂ) (x : ℂ) := (-I/2) * (A x - B x)

variable {D : Domain} {A B : ℂ → ℂ}

lemma average_sm (ha : ContDiffOn ℝ ∞ A D.V) (hb : ContDiffOn ℝ ∞ B D.V) :
    ContDiffOn ℝ ∞ (average A B) D.V := contDiffOn_const.mul (ha.add hb)
lemma skew_sm (ha : ContDiffOn ℝ ∞ A D.V) (hb : ContDiffOn ℝ ∞ B D.V) :
    ContDiffOn ℝ ∞ (skew A B) D.V := contDiffOn_const.mul (ha.sub hb)

lemma average_lp (ha : MemLp A 2 D.m) (hb : MemLp B 2 D.m) :
    MemLp (average A B) 2 D.m := (ha.add hb).const_mul _
lemma skew_lp (ha : MemLp A 2 D.m) (hb : MemLp B 2 D.m) :
    MemLp (skew A B) 2 D.m := (ha.sub hb).const_mul _

lemma average_near {p : ℂ} (ha : BoundedNear p A) (hb : BoundedNear p B) :
    BoundedNear p (average A B) := (near_of_cont continuousAt_const).mul (ha.add hb)
lemma skew_near {p : ℂ} (ha : BoundedNear p A) (hb : BoundedNear p B) :
    BoundedNear p (skew A B) := (near_of_cont continuousAt_const).mul (ha.sub hb)

lemma average_dz (ha : ContDiffOn ℝ ∞ A D.V) (hb : ContDiffOn ℝ ∞ B D.V) :
    dz (average A B) =ᵐ[D.m] average (dz A) (dz B) := by
  filter_upwards [D.vae] with x hx
  have h₁ := diff_at D.vo ha hx
  have h₂ := diff_at D.vo hb hx
  have h : DifferentiableAt ℝ (fun y => A y + B y) x := h₁.add h₂
  unfold average
  rw [dz_const_mul _ h,dz_add h₁ h₂]

lemma skew_dz (ha : ContDiffOn ℝ ∞ A D.V) (hb : ContDiffOn ℝ ∞ B D.V) :
    dz (skew A B) =ᵐ[D.m] skew (dz A) (dz B) := by
  filter_upwards [D.vae] with x hx
  have h₁ := diff_at D.vo ha hx
  have h₂ := diff_at D.vo hb hx
  have h : DifferentiableAt ℝ (fun y => A y - B y) x := h₁.sub h₂
  unfold skew
  rw [dz_const_mul _ h,dz_sub h₁ h₂]

lemma mix_sq (ha : MemLp A 2 D.m) (hb : MemLp B 2 D.m) :
    2 * (sq D.m (average A B) + sq D.m (skew A B)) = sq D.m A + sq D.m B := by
  unfold sq
  rw [← integral_add (int_sq (average_lp ha hb)) (int_sq (skew_lp ha hb)),
    ← integral_const_mul,← integral_add (int_sq ha) (int_sq hb)]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [average,skew,norm_mul,norm_div,norm_one,norm_neg,norm_I,Complex.norm_ofNat]
  linarith only [parallelogram_law_with_norm ℝ (A x) (B x)]

namespace Chart
variable (c : Chart D) {x : ℂ}

lemma re_identity (w : ℂ) : ((w.re : ℝ) : ℂ) = (w + conj w) / 2 := by
  apply Complex.ext <;> simp

lemma im_identity (w : ℂ) : ((w.im : ℝ) : ℂ) = (-I / 2) * (w - conj w) := by
  apply Complex.ext <;> simp
  ring

end Chart
end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
Local bounds for division by the disk coordinate and its conjugate.
-/
noncomputable section
open MeasureTheory Complex Set Filter Metric
open scoped ContDiff Topology ComplexConjugate
namespace PlanarHotspotsExclusiveProof

lemma sm_div {U : Set ℂ} {f g : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (hn : ∀ x ∈ U, g x ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => f x / g x) U := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hn)

namespace Chart
variable {D : Domain} (c : Chart D) {F P : ℂ → ℂ} {x : ℂ}

lemma w_ne_v (hx : x ∈ D.V) : c.w x ≠ 0 := c.w_ne hx.1 (D.vne hx)

lemma cw_ne_v (hx : x ∈ D.V) : conj (c.w x) ≠ 0 := by
  simpa using c.w_ne_v hx

lemma w_lower {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ D.U, r ≤ ‖x-D.p‖ → δ ≤ ‖c.w x‖ := by
  have hz : (0 : ℂ) ∈ disk := mem_ball_self one_pos
  have hv := c.v_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)
  obtain ⟨δ,hd,hs⟩ := Metric.continuousAt_iff.mp hv r hr
  refine ⟨δ,hd,?_⟩
  intro x hx hx'
  by_contra! hh
  have h := hs (x:=c.w x) (by rwa [dist_zero_right])
  rw [c.vw x hx,c.v_zero,dist_eq_norm] at h
  exact hx'.not_gt h

lemma ratio_near (hf : DifferentiableAt ℝ F D.p) (hz : F D.p = 0)
    (he : ∀ x ∈ D.V, ‖c.w x‖ * ‖P x‖ = ‖F x‖) : BoundedNear D.p P := by
  have h0 : (0:ℂ) ∈ disk := mem_ball_self one_pos
  have hv := diff_at isOpen_ball c.v_smooth h0
  have hf' : DifferentiableAt ℝ F (c.v 0) := by rw [c.v_zero]; exact hf
  obtain ⟨C,hc,h⟩ := (hf'.comp 0 hv).isBigO_sub.exists_nonneg
  have ht : Tendsto c.w (𝓝[≠] D.p) (𝓝 0) := by
    have hw := (c.w_real D.mem).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:={D.p}ᶜ))
    rwa [c.center] at hw
  refine ⟨C,hc,?_⟩
  have hu : ∀ᶠ x in 𝓝[≠] D.p, x ∈ D.V :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (D.nhds D.mem)) self_mem_nhdsWithin
  filter_upwards [hu,ht.eventually h.bound] with x hx hh
  simp only [Function.comp_apply,c.v_zero,c.vw x hx.1,hz,sub_zero] at hh
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (c.w_ne_v hx))
  rw [he _ hx,mul_comm _ C]
  exact hh

lemma ratio_lp (hf : MemLp F 2 D.m) (hp : ContinuousOn P D.V)
    (hn : BoundedNear D.p P) (he : ∀ x ∈ D.V, ‖c.w x‖ * ‖P x‖ = ‖F x‖) :
    MemLp P 2 D.m := by
  let := D.fin
  obtain ⟨B,ρ,hB,hr,_,hb⟩ := hn.ball_bound
  obtain ⟨δ,hδ,hd⟩ := c.w_lower hr
  have hi : MemLp (fun x => B + δ⁻¹ * ‖F x‖) 2 D.m :=
    (memLp_const B).add (hf.norm.const_mul _)
  apply hi.mono' (D.vmeas hp)
  filter_upwards [D.vae] with x hx
  rcases le_total ‖x-D.p‖ ρ with h | h
  · exact (hb x (D.vne hx) h).trans (le_add_of_nonneg_right (by positivity))
  · apply le_add_of_nonneg_of_le hB
    rw [le_inv_mul_iff₀ hδ]
    exact (mul_le_mul_of_nonneg_right (hd _ hx.1 h) (norm_nonneg _)).trans_eq (he _ hx)

lemma ratio_w (F : ℂ → ℂ) (hx : x ∈ D.V) :
    ‖c.w x‖ * ‖F x / c.w x‖ = ‖F x‖ := by
  rw [norm_div,mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (c.w_ne_v hx))]

lemma ratio_cw (F : ℂ → ℂ) (hx : x ∈ D.V) :
    ‖c.w x‖ * ‖F x / conj (c.w x)‖ = ‖F x‖ := by
  rw [norm_div,norm_conj,mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (c.w_ne_v hx))]

lemma quot_sm (hf : ContDiffOn ℝ ∞ F D.U) :
    ContDiffOn ℝ ∞ (fun x => F x / c.w x) D.V :=
  sm_div (hf.mono D.vu) (c.w_smooth.mono D.vu) fun _ hx => c.w_ne_v hx

lemma quot_bar_sm (hf : ContDiffOn ℝ ∞ F D.U) :
    ContDiffOn ℝ ∞ (fun x => F x / conj (c.w x)) D.V :=
  sm_div (hf.mono D.vu) ((sm_conj c.w_smooth).mono D.vu) fun _ hx => c.cw_ne_v hx

lemma quot_near (hf : ContDiffOn ℝ ∞ F D.U) (hz : F D.p = 0) :
    BoundedNear D.p (fun x => F x / c.w x) :=
  c.ratio_near (diff_at D.op hf D.mem) hz fun _ hx => c.ratio_w _ hx

lemma quot_bar_near (hf : ContDiffOn ℝ ∞ F D.U) (hz : F D.p = 0) :
    BoundedNear D.p (fun x => F x / conj (c.w x)) :=
  c.ratio_near (diff_at D.op hf D.mem) hz fun _ hx => c.ratio_cw _ hx

lemma quot_lp (hf : ContDiffOn ℝ ∞ F D.U) (hz : F D.p = 0) (hm : MemLp F 2 D.m) :
    MemLp (fun x => F x / c.w x) 2 D.m :=
  c.ratio_lp hm (c.quot_sm hf).continuousOn (c.quot_near hf hz) fun _ hx => c.ratio_w _ hx

lemma quot_bar_lp (hf : ContDiffOn ℝ ∞ F D.U) (hz : F D.p = 0) (hm : MemLp F 2 D.m) :
    MemLp (fun x => F x / conj (c.w x)) 2 D.m :=
  c.ratio_lp hm (c.quot_bar_sm hf).continuousOn (c.quot_bar_near hf hz) fun _ hx => c.ratio_cw _ hx

end Chart
end PlanarHotspotsExclusiveProof
end
