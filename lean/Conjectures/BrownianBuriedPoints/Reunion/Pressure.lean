import Conjectures.BrownianBuriedPoints.Reunion.MeanGain
import Conjectures.BrownianBuriedPoints.Landing.HarmonicLaw

section

section

/-
SPDX-License-Identifier: Apache-2.0

Squared chordal distance and angular derivative at an old boundary point.
The algebraic relation between a point before and after the slit avoids
choosing an argument across the negative real axis.
-/

open Set Metric Filter Complex
open scoped Topology ComplexConjugate
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

def angle (z : ℂ) : ℝ := ‖1-z‖^2/4

lemma angle_cont : Continuous angle := by unfold angle; fun_prop

lemma angle_plus {z : ℂ} (hz : z ∈ circ) : 1 - angle z = ‖1+z‖^2/4 := by
  have h := on_circ.mp hz
  have he : ‖1-z‖^2 + ‖1+z‖^2 = 2 + 2*‖z‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,one_re,one_im]
    ring
  rw [h] at he
  unfold angle; linarith

lemma angle_range {z : ℂ} (hz : z ∈ circ) : angle z ∈ Icc (0:ℝ) 1 := by
  constructor
  · unfold angle; positivity
  exact sub_nonneg.mp (by rw [angle_plus hz]; positivity)

lemma angle_pos {z : ℂ} (hn : z ≠ 1) : 0 < angle z := by
  have h := sub_ne_zero.mpr (Ne.symm hn)
  unfold angle; positivity

lemma angle_re {z : ℂ} (hz : z ∈ circ) : angle z = (1-z.re)/2 := by
  have h : ‖z‖^2 = 1 := by rw [on_circ.mp hz]; norm_num
  rw [angle,Complex.sq_norm,Complex.normSq_apply]
  rw [Complex.sq_norm,Complex.normSq_apply] at h
  simp only [Complex.sub_re,Complex.sub_im,one_re,one_im]
  nlinarith

lemma angle_cotan {z : ℂ} (hz : z ∈ circ) (_hn : z ≠ 1) :
    (coord z)^2 = (1-angle z)/angle z := by
  have h : -z ∈ circ := by rwa [on_circ,norm_neg,← on_circ]
  have he : ‖(coord z:ℂ)‖^2 = (coord z)^2 := by rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [← he,coord,norm_port_real h,port,sub_neg_eq_add,← sub_eq_add_neg,norm_mul,norm_I,
    one_mul,norm_div,div_pow,angle_plus hz,angle,div_div_div_cancel_right₀ (by norm_num : (4:ℝ) ≠ 0)]

lemma angle_turn {z : ℂ} (hz : z ∈ circ) (hn : z ≠ 1) (e : ℝ) :
    angle (conj (cay e)*z) = angle z/(1+e^2)*(1+e*coord z)^2 := by
  have hx := on_circ.mp (cay_real e)
  have ht : (coord z:ℂ) = I*((1+z)/(1-z)) := by
    rw [coord,norm_port_real (show -z ∈ circ by rwa [on_circ,norm_neg,← on_circ]),
      port,sub_neg_eq_add,← sub_eq_add_neg]
  have he := cay_ne (z := (e:ℂ)) (by simp)
  have hv : cay e-z = (I*(1-z)*(1+(e:ℂ)*coord z))/(I+(e:ℂ)) := by
    have hn' := sub_ne_zero.mpr (Ne.symm hn)
    rw [ht,cay]
    field_simp
    linear_combination -(e:ℂ)*(1+z)*Complex.I_sq
  have h1 : ‖1-conj (cay e)*z‖ = ‖cay e-z‖ := by
    rw [← one_mul ‖1-conj (cay e)*z‖,← hx,← norm_mul,mul_sub,mul_one,
      circ_cancel (cay_real e)]
  have h2 : ‖I+(e:ℂ)‖^2 = 1+e^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; simp; ring
  rw [angle,h1,hv,norm_div,norm_mul,norm_mul,norm_I,one_mul,div_pow,h2,mul_pow,
    show 1+(e:ℂ)*coord z = ((1+e*coord z:ℝ):ℂ) by push_cast; rfl,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,angle]
  ring

namespace Height
variable (s : Height)

lemma pole_relation {z : ℂ} (hz : z ∈ s.slit.U) :
    z*(1+s.slit.inn z)^2 = (s.b:ℂ)^2*s.slit.inn z*(1+z)^2 := by
  let w := s.slit.inn z
  have hw := s.slit.inTo hz
  have he : port z = s.push (port w) := by
    have h : cay (s.push (port w)) = z := s.slit.right z hz
    exact (congrArg port h).symm.trans (port_cay (cay_ne (s.push_off (port_maps hw)).1.le))
  have h1 : 1+(port z)^2 = (s.b:ℂ)^2*(1+(port w)^2) := by
    rw [he,push,tip_sq,mul_pow,show (s.b:ℂ)^2 = 1-(s.d:ℂ)^2 by exact_mod_cast s.b_eq]
    ring
  have h2 (x : ℂ) (hx : x ∈ disk) : 1+(port x)^2 = 4*x/(1+x)^2 := by
    have hn := port_ne hx
    rw [port,mul_pow,I_sq]
    field_simp
    ring
  rw [h2 z hz.1,h2 w hw] at h1
  have hn := port_ne hz.1
  have hn' := port_ne (show w ∈ disk from hw)
  field_simp at h1
  change z*(1+w)^2 = (s.b:ℂ)^2*w*(1+z)^2
  linear_combination h1

lemma access {x : ℂ} (hx : x ∈ circ) (hn : x ≠ 1) :
    ∃ r : ℝ, 0 < r ∧ ball x (2*r) ∩ disk ⊆ s.slit.U := by
  let f := fun t : ℝ => cay (t*I)
  have hf : ContinuousOn f (Icc 0 s.d) := by
    intro t ht
    have ht' : 0 ≤ ((t:ℂ)*I).im := by simpa using ht.1
    exact ((cay_diff (cay_ne ht')).continuousAt.comp
      (f := fun t : ℝ => (t:ℂ)*I) (by fun_prop)).continuousWithinAt
  have hi : x ∉ f '' Icc 0 s.d := by
    rintro ⟨t,ht,rfl⟩
    rcases ht.1.eq_or_lt with h|h
    · exact hn (by simp [f,← h,cay_zero])
    exact (in_disk.mp (cay_maps (show (t:ℂ)*I ∈ upper by simpa [upper]))).ne (on_circ.mp hx)
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (isCompact_Icc.image_of_continuousOn hf).isClosed.isOpen_compl x hi
  refine ⟨r/2,half_pos hr,?_⟩
  rw [mul_div_cancel₀ _ two_ne_zero]
  rintro z ⟨hz,hz'⟩
  refine ⟨hz',port_maps hz',?_⟩
  by_contra! hh
  apply hs hz
  have hp := port_maps hz'
  refine ⟨(port z).im,⟨hp.le,hh.2⟩,?_⟩
  have he : ((port z).im:ℂ)*I = port z := by apply Complex.ext <;> simp [hh.1]
  simp only [f,he,cay_port (port_ne hz')]

lemma edge {x : ℂ} (hx : x ∈ circ) (hn : x ≠ 1) :
    DifferentiableAt ℂ s.slit.reflected x ∧ s.slit.reflected x ∈ circ ∧
      ∀ᶠ z in 𝓝[disk] x, s.slit.reflected z = s.slit.inn z ∧ z ∈ s.slit.U := by
  obtain ⟨r,hr,hs⟩ := s.access hx hn
  refine ⟨s.slit.cap_holo hx hr hs,on_circ.mpr (s.slit.cap_norm hx hr hs),?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x
    (show 0 < 2*r by positivity)),self_mem_nhdsWithin] with z hz hz'
  exact ⟨s.slit.refl_in (hs ⟨hz,hz'⟩),hs ⟨hz,hz'⟩⟩

lemma boundary_equation {x : ℂ} (hx : x ∈ circ) (hn : x ≠ 1) :
    x*(1+s.slit.reflected x)^2 = (s.b:ℂ)^2*s.slit.reflected x*(1+x)^2 := by
  obtain ⟨hd,_,he⟩ := s.edge hx hn
  have := circ_nb hx
  have ht : Tendsto id (𝓝[disk] x) (𝓝 x) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hu := hd.continuousAt.continuousWithinAt (s := disk) |>.tendsto
  apply tendsto_nhds_unique (ht.mul ((hu.const_add 1).pow 2))
  apply (((hu.const_mul ((s.b:ℂ)^2)).mul ((ht.const_add 1).pow 2))).congr'
  filter_upwards [he] with z hz
  simp only [id_eq,hz.1,s.pole_relation hz.2]

lemma boundary_norm {x : ℂ} (hx : x ∈ circ) (hn : x ≠ 1) :
    ‖1+s.slit.reflected x‖^2 = s.b^2*‖1+x‖^2 := by
  have he := congrArg norm (s.boundary_equation hx hn)
  simpa only [norm_mul,norm_pow,on_circ.mp hx,on_circ.mp (s.edge hx hn).2.1,
    one_mul,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos s.b_pos] using he

lemma boundary_angle {x : ℂ} (hx : x ∈ circ) (hn : x ≠ 1) :
    angle (s.slit.reflected x) = stretch (s.d^2) (angle x) := by
  have hm := angle_plus (s.edge hx hn).2.1
  rw [s.boundary_norm hx hn,s.b_eq,mul_div_assoc,← angle_plus hx] at hm
  unfold stretch
  linarith

lemma chord_relation {x z : ℂ} (hx : x ∈ circ) (hn : x ≠ 1) (hz : z ∈ s.slit.U) :
    (s.slit.inn z-s.slit.reflected x) * (1-s.slit.inn z*s.slit.reflected x) * z*x =
      (s.b:ℂ)^2*(z-x)*(1-z*x)*s.slit.inn z*s.slit.reflected x := by
  linear_combination -x * s.slit.reflected x * s.pole_relation hz +
      z * s.slit.inn z * s.boundary_equation hx hn

lemma boundary_rate {x : ℂ} (hx : x ∈ circ) (hn : x ≠ 1) :
    ‖deriv s.slit.reflected x‖^2 = jac (s.d^2) (angle x) := by
  obtain ⟨hd,hy,he⟩ := s.edge hx hn
  have := circ_nb hx
  have ht : Tendsto id (𝓝[disk] x) (𝓝 x) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hu := hd.continuousAt.continuousWithinAt (s := disk) |>.tendsto
  have hmx (z : ℂ) (hz : z ∈ disk) : z ≠ x :=
    fun h => (in_disk.mp hz).ne ((congrArg norm h).trans (on_circ.mp hx))
  have hs := hd.hasDerivAt.tendsto_slope.mono_left
    (nhdsWithin_mono x (show disk ⊆ {x}ᶜ from fun z hz => hmx z hz))
  have hq := s.boundary_norm hx hn
  have h1 := s.boundary_angle hx hn
  have hb := s.b_pos
  have hax := angle_pos hn
  have hu' := sq_pos_of_pos s.pos
  have hp := (stretch_range hu' s.sq_lt hax.le (angle_range hx).2).1
  let y := s.slit.reflected x
  by_cases hc : 1+x = 0
  · have hy1 : 1+y = 0 := norm_eq_zero.mp (by
      rw [hc,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hq
      exact sq_eq_zero_iff.mp hq)
    have hD : ‖deriv s.slit.reflected x‖^2 * ‖x‖ = s.b^2*‖y‖ := by
      apply tendsto_nhds_unique ((hs.norm.pow 2).mul ht.norm)
      apply (hu.norm.const_mul (s.b^2)).congr'
      filter_upwards [he] with z hz
      have hzx := hmx z hz.2.1
      have hne := port_ne hz.2.1
      have hzx' : z-x = 1+z := by linear_combination -hc
      have hzy : s.slit.reflected z-y = 1+s.slit.inn z := by rw [hz.1]; linear_combination -hy1
      have h3 := congrArg norm (s.pole_relation hz.2)
      simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb] at h3
      change s.b^2 * ‖s.slit.reflected z‖ = ‖slope s.slit.reflected x z‖^2 * ‖z‖
      rw [slope_def_field,hzy,hzx',norm_div,div_pow,hz.1]
      have hnen := norm_ne_zero_iff.mpr hne
      field_simp
      linarith
    have ha : angle x = 1 := by
      have h := angle_plus hx
      rw [hc,norm_zero] at h
      linarith
    rw [on_circ.mp hx,show ‖y‖ = 1 from on_circ.mp hy,mul_one,mul_one,s.b_eq] at hD
    simp [ha,hD,jac,stretch]
  have hD : deriv s.slit.reflected x*(1-y*y)*x*x = (s.b:ℂ)^2*(1-x*x)*y*y := by
    apply tendsto_nhds_unique (((hs.mul ((hu.mul_const y).const_sub 1)).mul ht).mul_const x)
    apply (((((ht.mul_const x).const_sub 1).const_mul ((s.b:ℂ)^2)).mul hu).mul_const y).congr'
    filter_upwards [he] with z hz
    have hzx := sub_ne_zero.mpr (hmx z hz.2.1)
    simp only [id_eq,slope_def_field,hz.1]
    field_simp
    linear_combination -s.chord_relation hx hn hz.2
  have hD' := congrArg norm hD
  rw [show 1-y*y = (1-y)*(1+y) by ring,show 1-x*x = (1-x)*(1+x) by ring] at hD'
  simp only [norm_mul,norm_pow,on_circ.mp hx,show ‖y‖ = 1 from on_circ.mp hy,
    mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb] at hD'
  have hD2 := congrArg (fun t : ℝ => t^2) hD'
  change ‖1+y‖^2 = _ at hq
  simp only [mul_pow,hq] at hD2
  have hy2 : ‖1-y‖^2 = 4*stretch (s.d^2) (angle x) := by
    change angle y = _ at h1
    unfold angle at h1
    unfold angle; linarith
  rw [hy2,show ‖1-x‖^2 = 4*angle x by unfold angle; ring] at hD2
  have hnx := norm_pos_iff.mpr hc
  rw [jac,← s.b_eq,eq_div_iff hp.ne']
  apply mul_left_cancel₀ (show 4*‖1+x‖^2*s.b^2 ≠ 0 by positivity)
  linarith only [hD2]

def edgePoint (k : ℝ) (x : ℂ) := conj (cay (s.e k))*s.slit.reflected x
def rate (x : ℂ) := ‖deriv s.slit.reflected x‖

lemma edge_mem {x : ℂ} (hx : x ∈ circ) (hn : x ≠ 1) (k : ℝ) :
    s.edgePoint k x ∈ circ := by
  rw [edgePoint,on_circ,norm_mul,norm_conj,on_circ.mp (cay_real _),
    on_circ.mp (s.edge hx hn).2.1,one_mul]

lemma edge_angle {x : ℂ} (hx : x ∈ circ) (hn : x ≠ 1) {k : ℝ} (hk : k^2 = 3/2) :
    angle (s.edgePoint k x) =
      step (s.d^2) (angle x) (s.e k*coord (s.slit.reflected x)) := by
  have hu := sq_pos_of_pos s.pos
  have hv := s.sq_lt
  have hp := (stretch_range hu hv (angle_pos hn).le (angle_range hx).2).1
  have hy : s.slit.reflected x ≠ 1 := by
    intro he
    have h := s.boundary_angle hx hn
    rw [he,angle,sub_self,norm_zero] at h
    nlinarith
  have hh : 1+(s.e k)^2 = (1+s.d^2/2)/(1-s.d^2) := by
    rw [e,div_pow,mul_pow,hk,s.b_eq]
    have h := sub_pos.mpr hv
    field_simp
    ring
  rw [edgePoint,angle_turn (s.edge hx hn).2.1 hy,hh,s.boundary_angle hx hn,step]
  congr 1
  rw [div_div_eq_mul_div]
  ring

lemma edge_speed {x : ℂ} (hx : x ∈ circ) (hn : x ≠ 1) :
    |s.e variance*coord (s.slit.reflected x)| = speed (s.d^2) (angle x) := by
  have hu := sq_pos_of_pos s.pos
  have hv := s.sq_lt
  have hp := (stretch_range hu hv (angle_pos hn).le (angle_range hx).2).1
  have hy : s.slit.reflected x ≠ 1 := by
    intro he
    have h := s.boundary_angle hx hn
    rw [he,angle,sub_self,norm_zero] at h
    nlinarith
  rw [← Real.sqrt_sq_eq_abs,mul_pow,angle_cotan (s.edge hx hn).2.1 hy,
    s.boundary_angle hx hn,e,div_pow,mul_pow,variance_sq,s.b_eq,speed]
  congr 1
  have h := sub_pos.mpr hv
  field_simp
  unfold stretch
  ring

end Height

def Angular (a ε : ℝ) (s : Height) := ∀ x ∈ Icc (0:ℝ) 1,
  (jac (s.d^2) x)^((3:ℝ)/2) *
    (weight ε (step (s.d^2) x (speed (s.d^2) x)) +
     weight ε (step (s.d^2) x (-speed (s.d^2) x))) ≤
  2*(1-s.d^2)^a*weight ε x

def tariff (ε : ℝ) (x : ℂ) := (weight ε (angle x))^((3:ℝ)⁻¹)

lemma tariff_cont (ε : ℝ) : Continuous (tariff ε) := by
  have h := power_bounds.1
  have ha := angle_cont
  unfold tariff weight
  fun_prop (disch := first | positivity | linarith)

lemma tariff_bounds {ε : ℝ} (he : 0 < ε) {x : ℂ} (hx : x ∈ circ) :
    ε^((3:ℝ)⁻¹) ≤ tariff ε x ∧ tariff ε x ≤ (ε+1)^((3:ℝ)⁻¹) := by
  obtain ⟨h1,h2⟩ := angle_range hx
  obtain ⟨h3,h4⟩ := weight_range h1 h2 ε
  unfold tariff
  exact ⟨Real.rpow_le_rpow he.le (by linarith) (by norm_num),
    Real.rpow_le_rpow (by linarith) h4 (by norm_num)⟩

lemma tariff_pos {ε : ℝ} (he : 0 < ε) {x : ℂ} (hx : x ∈ circ) : 0 < tariff ε x :=
  (Real.rpow_pos_of_pos he _).trans_le (tariff_bounds he hx).1

lemma tariff_cube {ε : ℝ} (he : 0 < ε) {x : ℂ} (hx : x ∈ circ) :
    tariff ε x ^ 3 = weight ε (angle x) := by
  obtain ⟨h1,h2⟩ := angle_range hx
  have ht := (weight_range h1 h2 ε).1
  simpa only [tariff,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
    (by linarith : 0 ≤ weight ε (angle x)) (by decide : (3:ℕ) ≠ 0)

lemma edge_estimate {a ε : ℝ} {s : Height} (he : 0 < ε) (ha : Angular a ε s)
    {x : ℂ} (hx : x ∈ circ) (hn : x ≠ 1) :
    (s.rate x * tariff ε (s.edgePoint variance x))^3 +
    (s.rate x * tariff ε (s.edgePoint (-variance) x))^3 ≤
      2*(1-s.d^2)^a*(tariff ε x)^3 := by
  rw [mul_pow,mul_pow,tariff_cube he (s.edge_mem hx hn _),
    tariff_cube he (s.edge_mem hx hn _),tariff_cube he hx,← mul_add,
    s.edge_angle hx hn variance_sq,s.edge_angle hx hn (by rw [neg_sq,variance_sq]),
    show s.e (-variance) = -s.e variance by unfold Height.e; ring,neg_mul]
  have ht := ha (angle x) (angle_range hx)
  rw [← s.boundary_rate hx hn,← s.edge_speed hx hn] at ht
  have hs : (‖deriv s.slit.reflected x‖^2)^((3:ℝ)/2) = s.rate x ^ 3 := by
    unfold Height.rate
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    norm_num
  rw [hs] at ht
  rcases le_total 0 (s.e variance * coord (s.slit.reflected x)) with hv|hv
  · rwa [abs_of_nonneg hv] at ht
  rw [abs_of_nonpos hv,neg_neg,add_comm (weight _ _)] at ht
  exact ht

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

/-
SPDX-License-Identifier: Apache-2.0

Joint distortion of two covers of the boundary. First treat the two
preimages of the marked point separately, then work on a compact
subset away from the mark.
-/
open Set Metric Filter Complex
open scoped Topology ComplexConjugate NNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

namespace Height
variable (s : Height)

lemma analytic_edge {x : ℂ} (hx : x ∈ circ) (hn : x ≠ 1) :
    AnalyticAt ℂ s.slit.reflected x := by
  obtain ⟨r,hr,hs⟩ := s.access hx hn
  have he := (s.edge hx hn).1.continuousAt
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp ((on_circ.mp hx).trans_ne one_ne_zero)
  have hrev : ContinuousAt rev x := Complex.continuous_conj.continuousAt.inv₀ (by simpa using hx0)
  have hfix : rev x = x := (eq_inv_of_mul_eq_one_left (circle_mul hx)).symm
  apply analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [ball_mem_nhds x (show 0 < 2*r by positivity),eventually_ne_nhds hx0,
    eventually_ne_nhds hn,hrev.eventually
      (show ball x (2*r) ∈ 𝓝 (rev x) by rw [hfix]; exact ball_mem_nhds x (by positivity))]
    with w hw hw' hw1 hrw
  rcases lt_trichotomy ‖w‖ 1 with h|h|h
  · exact s.slit.refl_diff_in (hs ⟨hw,in_disk.mpr h⟩)
  · exact (s.edge (on_circ.mpr h) hw1).1
  have hm := hs ⟨hrw,in_disk.mpr (by rw [norm_rev]; exact inv_lt_one_of_one_lt₀ h)⟩
  apply s.slit.refl_diff_out hw' hm
  intro h0
  have he' := s.slit.right _ hm
  rw [h0,s.pole_out] at he'
  apply hw'
  simpa [rev] using he'.symm

def pin := ((s.b:ℂ)+(s.d:ℂ)*I)^2

lemma pin_mem : s.pin ∈ circ := by
  rw [on_circ,pin,norm_pow,Complex.sq_norm,Complex.normSq_apply]
  simp [s.b_eq,← sq]

lemma pin_re : s.pin.re = 1-2*s.d^2 := by
  rw [pin,sq_real]
  simp [s.b_eq]
  ring

lemma pin_cases {x : ℂ} (hx : x ∈ circ) (h : (1+x)^2 = (s.b:ℂ)^2*x*4) :
    x = s.pin ∨ x = conj s.pin := by
  have hh := congrArg norm h
  rw [norm_pow,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos s.b_pos,on_circ.mp hx,mul_one,Complex.norm_ofNat,s.b_eq] at hh
  have ht := angle_plus hx
  rw [angle_re hx,hh] at ht
  have hr : x.re = s.pin.re := by rw [s.pin_re]; linarith
  have he : x.im^2 = s.pin.im^2 := by
    have h1 : ‖x‖^2 = ‖s.pin‖^2 := by rw [on_circ.mp hx,on_circ.mp s.pin_mem]
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,hr] at h1
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h'|h'
  · exact Or.inl (Complex.ext hr h')
  exact Or.inr (Complex.ext (by rwa [conj_re]) (by rwa [conj_im]))

lemma near_pin {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ disk, dist (s.slit.out z) 1 < δ →
      z ∈ ball s.pin r ∪ ball (conj s.pin) r := by
  by_contra! h
  let u := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hu : (u : Filter ℝ) ≤ 𝓝[>] (0:ℝ) := Ultrafilter.of_le _
  have hpos : ∀ᶠ t in (u : Filter ℝ), 0 < t := hu self_mem_nhdsWithin
  classical
  let z := fun t : ℝ => if ht : 0 < t then (h t ht).choose else (0:ℂ)
  have hz : ∀ᶠ t in (u : Filter ℝ), z t ∈ disk ∧ dist (s.slit.out (z t)) 1 < t ∧
      z t ∉ ball s.pin r ∪ ball (conj s.pin) r := by
    filter_upwards [hpos] with t ht
    simpa only [z,dite_eq_left ht,mem_union,not_or] using (h t ht).choose_spec
  obtain ⟨x,hx,hx'⟩ := compact_limit (u := u) (f := z) (isCompact_closedBall 0 1)
    (hz.mono fun _ h' => ball_subset_closedBall h'.1)
  have h1 : Tendsto (fun t => s.slit.out (z t)) u (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (hz.mono fun _ h' => h'.2.1.le) (tendsto_id.mono_left (hu.trans nhdsWithin_le_nhds))
  rw [mem_closedBall,dist_zero_right] at hx
  have hxc : x ∈ circ := by
    apply on_circ.mpr
    by_contra hh
    have hmem := in_disk.mpr (lt_of_le_of_ne hx hh)
    have he := tendsto_nhds_unique ((s.slit.out_diff hmem).continuousAt.tendsto.comp hx') h1
    exact (in_disk.mp (s.slit.sub (s.slit.outTo hmem))).ne (he ▸ norm_one)
  have he : 1*(1+x)^2 = (s.b:ℂ)^2*x*(1+1)^2 := by
    apply tendsto_nhds_unique (h1.mul ((hx'.const_add 1).pow 2))
    apply (((hx'.const_mul ((s.b:ℂ)^2)).mul ((h1.const_add 1).pow 2))).congr'
    filter_upwards [hz] with t ht
    have hi := s.pole_relation (s.slit.outTo ht.1)
    rw [s.slit.left _ ht.1] at hi
    exact hi.symm
  norm_num at he
  have hm : x ∈ ball s.pin r ∪ ball (conj s.pin) r :=
    (s.pin_cases hxc he).elim (fun h' => Or.inl (h'.symm ▸ mem_ball_self hr))
      (fun h' => Or.inr (h'.symm ▸ mem_ball_self hr))
  obtain ⟨t,ht,ht'⟩ := (hz.and (hx'.eventually ((isOpen_ball.union isOpen_ball).mem_nhds hm))).exists
  exact ht.2.2 ht'

lemma step_dist {z : ℂ} (_hz : z ∈ disk) (k : ℝ) (x : ℂ) :
    dist z (conj (cay (s.e k))*x) = dist (cay (s.e k)*z) x := by
  rw [dist_eq_norm_sub,dist_eq_norm_sub]
  have he := cay_real (s.e k)
  calc
    _ = ‖cay (s.e k)*(z-conj (cay (s.e k))*x)‖ := by rw [norm_mul,on_circ.mp he,one_mul]
    _ = _ := by rw [mul_sub,circ_cancel he]

def bill (ε L : ℝ) (x : ℂ) := (L*tariff ε (s.edgePoint variance x))^3 +
    (L*tariff ε (s.edgePoint (-variance) x))^3

set_option maxHeartbeats 500000 in
lemma sharp_local {a ε Q η : ℝ} (he : 0 < ε) (ha : Angular a ε s)
    (hq : 2*(1-s.d^2)^a < Q) (hη : 0 < η) {x : ℂ} (hx : x ∈ circ) (hn : x ≠ 1) :
    ∀ᶠ p in 𝓝 ((0:ℝ),x), ∃ L : ℝ, 0 < L ∧ L*p.1 < η ∧
      s.bill ε L p.2 ≤ Q*(tariff ε p.2)^3 ∧
      ∀ z ∈ s.slit.U, dist z p.2 < p.1 → dist (s.slit.inn z) (s.slit.reflected p.2) < L*p.1 := by
  have hx' := tariff_pos he hx
  have hb : s.bill ε (s.rate x) x < Q*(tariff ε x)^3 :=
    (edge_estimate he ha hx hn).trans_lt (mul_lt_mul_of_pos_right hq (by positivity))
  have h1 : Continuous (fun L => s.bill ε L x) := by unfold bill; fun_prop
  obtain ⟨L,hl,hb'⟩ := ((show ∀ᶠ L in 𝓝[>] (s.rate x), s.rate x < L from self_mem_nhdsWithin).and
    ((h1.continuousAt.eventually (gt_mem_nhds hb)).filter_mono nhdsWithin_le_nhds)).exists
  have hl' : 0 < L := lt_of_le_of_lt (norm_nonneg _) hl
  have he' : ‖fderiv ℂ s.slit.reflected x‖₊ < (⟨L,hl'.le⟩ : ℝ≥0) := by
    change ‖fderiv ℂ s.slit.reflected x‖ < L
    rw [← norm_deriv_eq_norm_fderiv]; exact hl
  obtain ⟨t,ht,hLip⟩ := (s.analytic_edge hx hn).hasStrictFDerivAt.exists_lipschitzOnWith_of_nnNorm_lt _ he'
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp ht
  have hs := (s.edge hx hn).1.continuousAt
  have hw (k : ℝ) : ContinuousAt (fun y => (L*tariff ε (s.edgePoint k y))^3) x := by
    have hm : ContinuousAt (s.edgePoint k) x := continuousAt_const.mul hs
    exact (continuousAt_const.mul ((tariff_cont ε).continuousAt.comp hm)).pow 3
  have hb2 : ContinuousAt (s.bill ε L) x := (hw variance).add (hw (-variance))
  have ht2 : ContinuousAt (fun z => Q*(tariff ε z)^3) x :=
    continuousAt_const.mul ((tariff_cont ε).continuousAt.pow 3)
  have hsnd : Tendsto (Prod.snd : ℝ × ℂ → ℂ) (𝓝 (0,x)) (𝓝 x) := continuousAt_snd.tendsto
  have h3 : ∀ᶠ p : ℝ × ℂ in 𝓝 (0,x), L*p.1 < η :=
    (continuousAt_const.mul continuousAt_fst).eventually
      (gt_mem_nhds (show L*(0:ℝ) < η by rwa [mul_zero]))
  have h4 : ∀ᶠ p : ℝ × ℂ in 𝓝 (0,x), p.1 + dist p.2 x < r :=
    (continuousAt_fst.add (continuousAt_snd.dist continuousAt_const)).eventually
      (gt_mem_nhds (show (0:ℝ)+dist x x < r by simpa))
  filter_upwards [hsnd.eventually (hb2.eventually_lt ht2 hb'),h3,h4,hsnd.eventually
    (ball_mem_nhds x hr)] with p hp hp' hp'' hp2
  refine ⟨L,hl',hp',hp.le,?_⟩
  intro z hz hz'
  rw [← s.slit.refl_in hz]
  have hzt : z ∈ ball x r := mem_ball.mpr (by linarith [dist_triangle z p.2 x])
  exact (hLip.dist_le_mul z (hsub hzt) p.2 (hsub hp2)).trans_lt (mul_lt_mul_of_pos_left hz' hl')

end Height
end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

/-
SPDX-License-Identifier: Apache-2.0

Finite boundary covers with additive cost. The cubic inequality for
two transformed covers is stable under unions.
-/
open Set Metric Filter Complex
open scoped Topology ComplexConjugate
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

inductive Wrap (ε η : ℝ) : Set ℂ → ℝ → Prop
  | empty : Wrap ε η ∅ 0
  | disk {x : ℂ} {r : ℝ} (hx : x ∈ circ) (hr : 0 < r) (hs : r < η) :
      Wrap ε η (ball x r) (r * tariff ε x)
  | union {S T : Set ℂ} {a b : ℝ} (hp : Wrap ε η S a) (hq : Wrap ε η T b) :
      Wrap ε η (S ∪ T) (a+b)

lemma Wrap.nonneg {ε η a : ℝ} {S : Set ℂ} (h : Wrap ε η S a) (he : 0 < ε) : 0 ≤ a := by
  induction h with
  | empty => exact le_rfl
  | disk hx hr _ => exact (mul_pos hr (tariff_pos he hx)).le
  | union _ _ ih ik => exact add_nonneg ih ik

lemma cubic_mix {x y m n : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 < m) (hn : 0 < n) :
    (x+y)^3 ≤ (m+n)^2*(x^3/m^2+y^3/n^2) := by
  field_simp
  have h := mul_nonneg (sq_nonneg (n*x-m*y))
    (show 0 ≤ n*(2*m+n)*x + m*(m+2*n)*y by positivity)
  linarith only [h]

lemma cubic_join {x y z w m n Q : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (h1 : x^3+z^3 ≤ Q*m^3) (h2 : y^3+w^3 ≤ Q*n^3) :
    (x+y)^3+(z+w)^3 ≤ Q*(m+n)^3 := by
  rcases hm.eq_or_lt with he|hm'
  · rw [← he,zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero] at h1
    have hx' : x = 0 := le_antisymm (by
      by_contra! h; linarith [pow_pos h 3,pow_nonneg hz 3]) hx
    have hz' : z = 0 := le_antisymm (by
      by_contra! h; linarith [pow_pos h 3,pow_nonneg hx 3]) hz
    simpa only [← he,hx',hz',zero_add] using h2
  rcases hn.eq_or_lt with he|hn'
  · rw [← he,zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero] at h2
    have hy' : y = 0 := le_antisymm (by
      by_contra! h; linarith [pow_pos h 3,pow_nonneg hw 3]) hy
    have hw' : w = 0 := le_antisymm (by
      by_contra! h; linarith [pow_pos h 3,pow_nonneg hy 3]) hw
    simpa only [← he,hy',hw',add_zero] using h1
  apply (add_le_add (cubic_mix hx hy hm' hn') (cubic_mix hz hw hm' hn')).trans
  have h3 : (x^3+z^3)/m^2 ≤ Q*m := by rw [div_le_iff₀ (by positivity)]; linarith
  have h4 : (y^3+w^3)/n^2 ≤ Q*n := by rw [div_le_iff₀ (by positivity)]; linarith
  rw [← mul_add,add_add_add_comm,← add_div,← add_div]
  exact (mul_le_mul_of_nonneg_left (add_le_add h3 h4) (sq_nonneg (m+n))).trans_eq (by ring)

namespace Height
variable {a ε Q η ρ : ℝ} (s : Height)

def Lifts (ρ k : ℝ) (S T : Set ℂ) :=
  ∀ z ∈ disk, (s.stepMap k).out z ∈ S → ρ ≤ dist ((s.stepMap k).out z) 1 → z ∈ T

def Twin (ε η ρ Q : ℝ) (S : Set ℂ) (m : ℝ) :=
  ∃ T U : Set ℂ, ∃ x y : ℝ, Wrap ε η T x ∧ Wrap ε η U y ∧ x^3+y^3 ≤ Q*m^3 ∧
    s.Lifts ρ variance S T ∧ s.Lifts ρ (-variance) S U

lemma lift_ball {x : ℂ} {r L : ℝ}
    (h : ∀ z ∈ s.slit.U, dist z x < r → dist (s.slit.inn z) (s.slit.reflected x) < L*r)
    (ρ k : ℝ) : s.Lifts ρ k (ball x r) (ball (s.edgePoint k x) (L*r)) := by
  intro z hz h1 _
  rw [s.step_val] at h1
  have hm := (circ_disk (cay_real (s.e k))).mpr hz
  have hh := h _ (s.slit.outTo hm) (mem_ball.mp h1)
  rw [s.slit.left _ hm] at hh
  rw [mem_ball,edgePoint,s.step_dist hz]
  exact hh

lemma local_twin (he : 0 < ε) (ha : Angular a ε s)
    (hq : 2*(1-s.d^2)^a < Q) (hη : 0 < η) (hρ : 0 < ρ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x ∈ circ, s.Twin ε η ρ Q (ball x r) (r*tariff ε x) := by
  let K := circ ∩ {x : ℂ | ρ/2 ≤ dist x 1}
  have hk : IsCompact K := (isCompact_sphere _ _).inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hb : ∀ᶠ r in 𝓝 (0:ℝ), ∀ x ∈ K, ∃ L : ℝ, 0 < L ∧ L*r < η ∧
      s.bill ε L x ≤ Q*(tariff ε x)^3 ∧
      ∀ z ∈ s.slit.U, dist z x < r → dist (s.slit.inn z) (s.slit.reflected x) < L*r := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    exact s.sharp_local he ha hq hη hx.1 (dist_pos.mp ((half_pos hρ).trans_le hx.2))
  have hQ : 0 < Q := lt_trans (by have h := sub_pos.mpr s.sq_lt; positivity) hq
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hρ))] with r hr hr' hr''
  have hr0 : 0 < r := hr'
  have hr1 : r < ρ/2 := hr''
  intro x hx
  by_cases hx' : ρ/2 ≤ dist x 1
  · obtain ⟨L,hl,hl',hb',hh⟩ := hr x ⟨hx,hx'⟩
    have hn := dist_pos.mp ((half_pos hρ).trans_le hx')
    refine ⟨_,_,_,_,Wrap.disk (s.edge_mem hx hn variance) (mul_pos hl hr0) hl',
      Wrap.disk (s.edge_mem hx hn (-variance)) (mul_pos hl hr0) hl',?_,
      s.lift_ball hh _ _,s.lift_ball hh _ _⟩
    unfold bill at hb'
    linarith only [mul_le_mul_of_nonneg_left hb' (pow_nonneg hr0.le 3)]
  have h0 (k : ℝ) : s.Lifts ρ k (ball x r) ∅ := by
    intro z _ h1 h2
    exact False.elim (by linarith [mem_ball.mp h1,dist_triangle ((s.stepMap k).out z) x 1])
  have := tariff_pos he hx
  exact ⟨_,_,_,_,Wrap.empty,Wrap.empty,by norm_num; positivity,h0 _,h0 _⟩

lemma twin (he : 0 < ε) (ha : Angular a ε s)
    (hq : 2*(1-s.d^2)^a < Q) (hη : 0 < η) (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S m, Wrap ε δ S m → s.Twin ε η ρ Q S m := by
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (s.local_twin he ha hq hη hρ))
  refine ⟨δ,hδ,?_⟩
  intro S m h
  induction h with
  | empty => exact ⟨_,_,_,_,Wrap.empty,Wrap.empty,by simp,fun _ _ h' => h'.elim,fun _ _ h' => h'.elim⟩
  | @disk x r hx hr hr' =>
    exact hs (show r ∈ ball (0:ℝ) δ by simpa [abs_of_pos hr]) hr x hx
  | union h k ih ik =>
    obtain ⟨S,T,x,z,hx,hz,h1,hs1,ht1⟩ := ih
    obtain ⟨U,V,y,w,hy,hw,h2,hu1,hv1⟩ := ik
    refine ⟨_,_,_,_,hx.union hy,hz.union hw,cubic_join (hx.nonneg he) (hy.nonneg he)
      (hz.nonneg he) (hw.nonneg he) (h.nonneg he) (k.nonneg he) h1 h2,?_,?_⟩
    · intro v hv hm hd
      exact hm.imp (fun h' => hs1 _ hv h' hd) (fun h' => hu1 _ hv h' hd)
    intro v hv hm hd
    exact hm.imp (fun h' => ht1 _ hv h' hd) (fun h' => hv1 _ hv h' hd)

lemma pin_cover (he : 0 < ε) (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ k : ℝ, ∃ U : Set ℂ, ∃ b : ℝ, Wrap ε η U b ∧ b ≤ η ∧
      ∀ z ∈ disk, dist ((s.stepMap k).out z) 1 < ρ → z ∈ U := by
  let M := (ε+1)^((3:ℝ)⁻¹)
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨r,hr,hr'⟩ := exists_between (show 0 < min η (η/(2*M)) by positivity)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hr'
  obtain ⟨ρ,hρ,h⟩ := s.near_pin hr
  refine ⟨ρ,hρ,?_⟩
  intro k
  let y := conj (cay (s.e k))
  have hc (x : ℂ) (hx : x ∈ circ) : y*x ∈ circ := by
    rw [on_circ,norm_mul,on_circ.mp hx,mul_one]
    exact on_circ.mp (circ_conj (cay_real _))
  have hv := hc _ s.pin_mem
  have hw := hc _ (circ_conj s.pin_mem)
  refine ⟨_,_,(Wrap.disk hv hr h1).union (Wrap.disk hw hr h1),?_,?_⟩
  · rw [lt_div_iff₀ (by positivity)] at h2
    have h3 := mul_le_mul_of_nonneg_left (tariff_bounds he hv).2 hr.le
    have h4 := mul_le_mul_of_nonneg_left (tariff_bounds he hw).2 hr.le
    unfold M at h2
    linarith
  intro z hz h'
  rw [s.step_val] at h'
  exact (h _ ((circ_disk (cay_real (s.e k))).mpr hz) h').imp
    (fun h'' => mem_ball.mpr (by rw [show y = _ from rfl,s.step_dist hz]; exact h''))
    (fun h'' => mem_ball.mpr (by rw [show y = _ from rfl,s.step_dist hz]; exact h''))

end Height

def Fringe (G : ℂ → ℂ) (S : Set ℂ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ disk, 1-δ < ‖G z‖ → z ∈ S

def Ticket (ε η : ℝ) (G : ℂ → ℂ) (m : ℝ) :=
  ∃ S : Set ℂ, Wrap ε η S m ∧ Fringe G S

def Price (ε : ℝ) (G : ℂ → ℂ) (m : ℝ) :=
  0 ≤ m ∧ ∀ η > (0:ℝ), ∃ b : ℝ, Ticket ε η G b ∧ b ≤ m+η

lemma Ticket.nonneg {ε η m : ℝ} {G : ℂ → ℂ} (h : Ticket ε η G m) (he : 0 < ε) : 0 ≤ m :=
  h.elim fun _ hs => hs.1.nonneg he

lemma Wrap.enlarge {ε η m r : ℝ} {S : Set ℂ} (h : Wrap ε η S m) (hr : η ≤ r) :
    Wrap ε r S m := by
  induction h with
  | empty => exact Wrap.empty
  | disk hx h1 h2 => exact Wrap.disk hx h1 (h2.trans_le hr)
  | union _ _ ih ik => exact ih.union ik

lemma ticket_limit {ε : ℝ} {G : ℂ → ℂ} {ι : Type*} {l : Filter ι} [l.NeBot]
    {m : ℝ} {x η : ι → ℝ} (he : 0 < ε) (hx : Tendsto x l (𝓝 m))
    (hη : Tendsto η l (𝓝 0)) (h : ∀ᶠ i in l, Ticket ε (η i) G (x i)) : Price ε G m := by
  refine ⟨ge_of_tendsto hx (h.mono fun _ hi => hi.nonneg he),?_⟩
  intro r hr
  obtain ⟨i,⟨S,hs,hS⟩,hi,hj⟩ := (h.and ((hx.eventually (gt_mem_nhds
    (lt_add_of_pos_right m hr))).and (hη.eventually (gt_mem_nhds hr)))).exists
  exact ⟨_,⟨_,hs.enlarge hj.le,hS⟩,hi.le⟩

namespace Height
variable {a ε m Q η : ℝ} {G : ℂ → ℂ} (s : Height)

def nextMap (G : ℂ → ℂ) (k : ℝ) := G ∘ (s.stepMap k).out

lemma ticket_next (he : 0 < ε) (ha : Angular a ε s)
    (hq : 2*(1-s.d^2)^a < Q) (hc : Price ε G m) (hη : 0 < η) :
    ∃ x y : ℝ, Ticket ε η (s.nextMap G variance) x ∧ Ticket ε η (s.nextMap G (-variance)) y ∧
      (x-η)^3+(y-η)^3 ≤ Q*(m+η)^3 := by
  obtain ⟨ρ,hρ,hpin⟩ := s.pin_cover he hη
  obtain ⟨δ,hδ,ht⟩ := s.twin he ha hq hη hρ
  obtain ⟨b,⟨S,hs,r,hr,hf⟩,hb⟩ := hc.2 (min δ η) (lt_min hδ hη)
  obtain ⟨T,U,x,y,hx,hy,hxy,hT,hU⟩ := ht S b (hs.enlarge (min_le_left _ _))
  have lift {V : Set ℂ} {k c : ℝ} (hV : s.Lifts ρ k S V) (hv : Wrap ε η V c) :
      ∃ d : ℝ, Ticket ε η (s.nextMap G k) d ∧ d-η ≤ c := by
    obtain ⟨P,p,hp,hp',hP⟩ := hpin k
    refine ⟨_,⟨_,hv.union hp,r,hr,?_⟩,by linarith⟩
    intro z hz h
    rcases le_or_gt ρ (dist ((s.stepMap k).out z) 1) with hd|hd
    · exact Or.inl (hV _ hz (hf _ ((s.stepMap k).sub ((s.stepMap k).outTo hz)) h) hd)
    exact Or.inr (hP _ hz hd)
  obtain ⟨d,hd,hd'⟩ := lift hT hx
  obtain ⟨e,he',he''⟩ := lift hU hy
  have hQ : 0 < Q := lt_trans (by have h := sub_pos.mpr s.sq_lt; positivity) hq
  have h3 := (show Odd 3 by decide).strictMono_pow.monotone (α := ℝ)
  refine ⟨d,e,hd,he',(add_le_add (h3 hd') (h3 he'')).trans (hxy.trans ?_)⟩
  exact mul_le_mul_of_nonneg_left (h3 (hb.trans (by gcongr; exact min_le_right _ _))) hQ.le

theorem price_next (he : 0 < ε) (ha : Angular a ε s)
    (hq : 2*(1-s.d^2)^a < Q) (hc : Price ε G m) :
    ∃ x y : ℝ, Price ε (s.nextMap G variance) x ∧ Price ε (s.nextMap G (-variance)) y ∧
      x^3+y^3 ≤ Q*m^3 := by
  classical
  let u := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hu : (u : Filter ℝ) ≤ 𝓝[>] (0:ℝ) := Ultrafilter.of_le _
  have ht : Tendsto (fun t : ℝ => t) u (𝓝 0) := tendsto_id.mono_left (hu.trans nhdsWithin_le_nhds)
  have hp : ∀ᶠ t in (u : Filter ℝ), 0 < t := hu self_mem_nhdsWithin
  have exist (t : ℝ) : ∃ x y : ℝ, 0 < t →
      Ticket ε t (s.nextMap G variance) x ∧ Ticket ε t (s.nextMap G (-variance)) y ∧
      (x-t)^3+(y-t)^3 ≤ Q*(m+t)^3 := by
    by_cases h : 0 < t
    · obtain ⟨x,y,hxy⟩ := s.ticket_next he ha hq hc h
      exact ⟨x,y,fun _ => hxy⟩
    exact ⟨0,0,fun h' => (h h').elim⟩
  choose x y hxy using exist
  let M := Q*(m+1)^3
  have hQ : 0 < Q := lt_trans (by have h := sub_pos.mpr s.sq_lt; positivity) hq
  have hm := hc.1
  have hM : 0 ≤ M := by unfold M; positivity
  have hb : ∀ᶠ t in (u : Filter ℝ), ‖x t‖ ≤ M+3 ∧ ‖y t‖ ≤ M+3 := by
    filter_upwards [hp,ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with t h1 h2
    obtain ⟨h3,h4,h5⟩ := hxy t h1
    have h6 := h3.nonneg he
    have h7 := h4.nonneg he
    have h8 : (x t-t)^3+(y t-t)^3 ≤ M := h5.trans (by unfold M; gcongr)
    have h9 := (show Odd 3 by decide).strictMono_pow.monotone (α := ℝ)
    have h10 : M+1 ≤ (M+2)^3 := by nlinarith [pow_nonneg hM 3,sq_nonneg M]
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h6,abs_of_nonneg h7]
    have hc' {a b : ℝ} : a^3 ≤ b^3 ↔ a ≤ b := (show Odd 3 by decide).strictMono_pow.le_iff_le
    constructor
    · have hh : x t-t ≤ M+2 := hc'.mp (by linarith [h9 (show -1 ≤ y t-t by linarith)])
      linarith
    have hh : y t-t ≤ M+2 := hc'.mp (by linarith [h9 (show -1 ≤ x t-t by linarith)])
    linarith
  obtain ⟨a',ha'⟩ := bounded_limit (hb.mono fun _ h => h.1)
  obtain ⟨b',hb'⟩ := bounded_limit (hb.mono fun _ h => h.2)
  have hh := hp.mono fun t h => hxy t h
  refine ⟨a',b',ticket_limit he ha' ht (hh.mono fun _ h => h.1),
    ticket_limit he hb' ht (hh.mono fun _ h => h.2.1),?_⟩
  have hs := le_of_tendsto_of_tendsto
    (((ha'.sub ht).pow 3).add ((hb'.sub ht).pow 3))
    (((ht.const_add m).pow 3).const_mul Q) (hh.mono fun _ h => h.2.2)
  simpa using hs

end Height

open Real in
lemma phase_dist (x y : ℝ) :
    dist (Complex.exp (I*x)) (Complex.exp (I*y)) ≤ |x-y| := by
  rw [dist_eq_norm_sub,show Complex.exp (I*x) - Complex.exp (I*y) =
      (Complex.exp (I*((x-y:ℝ):ℂ))-1)*Complex.exp (I*y) by
        rw [sub_mul,one_mul,← Complex.exp_add,Complex.ofReal_sub,mul_sub,sub_add_cancel],
    norm_mul,norm_exp_I_mul_ofReal,mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

def baseCost (ε : ℝ) := 2*(2*Real.pi+1)*(ε+1)^((3:ℝ)⁻¹)

lemma arc_cover {ε r η : ℝ} (he : 0 < ε) (hr : 0 < r) (hr' : 2*r < η) (n : ℕ) (x : ℝ) :
    ∃ S : Set ℂ, ∃ m : ℝ, Wrap ε η S m ∧ m ≤ 2*(n*r)*(ε+1)^((3:ℝ)⁻¹) ∧
      ∀ t ∈ Ico x (x+n*r), ball (Complex.exp (I*t)) r ⊆ S := by
  induction n generalizing x with
  | zero => exact ⟨_,_,Wrap.empty,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨S,m,hw,hm,hs⟩ := ih (x+r)
    have hx := on_circ.mpr (Complex.norm_exp_I_mul_ofReal x)
    refine ⟨_,_,(Wrap.disk hx (by positivity : 0 < 2*r) hr').union hw,?_,?_⟩
    · push_cast
      linarith only [hm,mul_le_mul_of_nonneg_left (tariff_bounds he hx).2 hr.le]
    intro t ht z hz
    rcases lt_or_ge t (x+r) with h|h
    · left
      have hd := phase_dist t x
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at hd
      have htri := dist_triangle z (Complex.exp (I*t)) (Complex.exp (I*x))
      exact mem_ball.mpr (by linarith [mem_ball.mp hz])
    right
    apply hs t _ hz
    have ht' := ht.2
    push_cast at ht'
    exact ⟨h,by linarith⟩

lemma initial_price {ε : ℝ} (he : 0 < ε) {G : ℂ → ℂ}
    (hG : ∀ z ∈ disk, ‖G z‖ = ‖z‖) : Price ε G (baseCost ε) := by
  refine ⟨by unfold baseCost; positivity,?_⟩
  intro η hη
  obtain ⟨r,hr,hr'⟩ := exists_between (show 0 < min (1/2) (η/2) by positivity)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hr'
  let n := ⌈2*Real.pi/r⌉₊ + 1
  obtain ⟨S,m,hs,hm,h⟩ := arc_cover he hr (by linarith : 2*r < η) n (-Real.pi)
  refine ⟨m,⟨S,hs,r/2,half_pos hr,?_⟩,?_⟩
  · intro z hz hz'
    rw [hG z hz] at hz'
    have hu : 2*Real.pi < (n:ℝ)*r := by
      unfold n; push_cast
      linarith [(div_le_iff₀ hr).mp (Nat.le_ceil (2*Real.pi/r))]
    apply h z.arg ⟨(neg_pi_lt_arg z).le,by linarith [arg_le_pi z]⟩
    rw [mem_ball,dist_eq_norm_sub,mul_comm I,
      show z-Complex.exp (↑z.arg*I) = ((‖z‖:ℂ)-1)*Complex.exp (↑z.arg*I) by
        rw [sub_mul,one_mul,Complex.norm_mul_exp_arg_mul_I],
      norm_mul,norm_exp_ofReal_mul_I,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith [in_disk.mp hz] : ‖z‖-1 < 0)]
    linarith
  · have h3 : (n:ℝ)*r ≤ 2*Real.pi+1 := by
      have h4 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*Real.pi/r)
      have h5 := (lt_div_iff₀ hr).mp (show (⌈2*Real.pi/r⌉₊:ℝ)-1 < 2*Real.pi/r by linarith)
      unfold n; push_cast
      linarith
    exact hm.trans ((show 2*((n:ℝ)*r)*(ε+1)^((3:ℝ)⁻¹) ≤ baseCost ε by
      unfold baseCost; gcongr).trans (le_add_of_nonneg_right hη.le))

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

end

section

-- SPDX-License-Identifier: Apache-2.0

open Set Metric Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology ComplexConjugate ENNReal NNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open ExcursionsBrownianBase AvoidanceRotationalTube LandingAux LandingHarmonicLaw
noncomputable section

def costFactor (ε : ℝ) := 8 / ε^((3:ℝ)⁻¹)

lemma barrier_one {x : ℂ} (hx : x ∈ circ) {r : ℝ} (hr : 0 < r) :
    ∃ u, IsHarmonicOn u disk ∧ (∀ z ∈ disk, 0 ≤ u z) ∧
      (∀ z ∈ disk, z ∈ ball x r → 1 ≤ u z) ∧ (∀ z : ℂ, ‖z‖ ≤ 1/2 → u z ≤ 8*r) := by
  let f : ℂ → ℂ := fun z => 1+(r:ℂ)-conj x*z
  have h₁ (z : ℂ) : 1+r-‖z‖ ≤ (f z).re := by
    have h := re_le_norm (conj x*z)
    rw [norm_mul,norm_conj,on_circ.mp hx,one_mul] at h
    simp only [f,sub_re,add_re,one_re,ofReal_re]
    linarith
  have hp {z : ℂ} (hz : z ∈ disk) : r ≤ (f z).re := by
    linarith [h₁ z,in_disk.mp hz]
  have hn {z : ℂ} (hz : z ∈ disk) : f z ≠ 0 :=
    fun h => (hr.trans_le (hp hz)).ne (by rw [h,zero_re])
  have hd : DifferentiableOn ℂ (fun z => (f z)⁻¹) disk :=
    (show DifferentiableOn ℂ f disk by unfold f; fun_prop).inv (fun _ h => hn h)
  refine ⟨_,isHarmonicOn_const_mul (4*r) (isHarmonicOn_re_of_holo open_disk hd),?_,?_,?_⟩
  · intro z hz
    simp only [inv_re,normSq_eq_norm_sq]
    exact mul_nonneg (by positivity) (div_nonneg (hr.le.trans (hp hz)) (sq_nonneg _))
  · intro z hz h
    have h₂ : ‖f z‖ ≤ 2*r := by
      have he : f z = (r:ℂ)-conj x*(z-x) := by
        unfold f; rw [mul_sub,mul_comm (conj x) x,circle_mul hx]; ring
      rw [he]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,norm_conj,on_circ.mp hx,one_mul,norm_real,Real.norm_eq_abs,abs_of_pos hr]
      linarith [show ‖z-x‖ < r from dist_eq_norm_sub z x ▸ mem_ball.mp h]
    simp only [inv_re,normSq_eq_norm_sq,← mul_div_assoc]
    rw [le_div_iff₀ (pow_pos (norm_pos_iff.mpr (hn hz)) 2)]
    nlinarith [norm_nonneg (f z),hp hz]
  · intro z hz
    have h₂ : 1/2 ≤ ‖f z‖ := by linarith [re_le_norm (f z),h₁ z]
    have h₃ : ((f z)⁻¹).re ≤ 2 := by
      refine (re_le_norm _).trans ?_
      rw [norm_inv,inv_le_comm₀ (by linarith) (by norm_num)]
      simpa only [one_div] using h₂
    nlinarith

lemma cover_barrier {ε η m : ℝ} {S : Set ℂ} (hw : Wrap ε η S m) (he : 0 < ε) :
    ∃ u, IsHarmonicOn u disk ∧ (∀ z ∈ disk, 0 ≤ u z) ∧
      (∀ z ∈ disk, z ∈ S → 1 ≤ u z) ∧ (∀ z : ℂ, ‖z‖ ≤ 1/2 → u z ≤ costFactor ε*m) := by
  induction hw with
  | empty => exact ⟨_,isHarmonicOn_const 0 open_disk,by simp,by simp,by simp⟩
  | @disk x r hx hr _ =>
    obtain ⟨u,hu,ha,hb,hc⟩ := barrier_one hx hr
    refine ⟨u,hu,ha,hb,fun z hz => (hc z hz).trans ?_⟩
    unfold costFactor
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (tariff_bounds he hx).1 hr.le]
  | union _ _ ih ik =>
    obtain ⟨u,hu,ha,hb,hc⟩ := ih
    obtain ⟨v,hv,hd,hf,hg⟩ := ik
    refine ⟨_,isHarmonicOn_add hu hv,fun z hz => add_nonneg (ha z hz) (hd z hz),?_,?_⟩
    · rintro z hz (h|h)
      · exact (hb z hz h).trans (le_add_of_nonneg_right (hd z hz))
      · exact (hf z hz h).trans (le_add_of_nonneg_left (ha z hz))
    intro z hz
    rw [mul_add]
    exact add_le_add (hc z hz) (hg z hz)


variable {P : Measure F} [IsProbabilityMeasure P]

lemma upper_law (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g disk) (hi : InjOn g disk)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {G : Set ℂ} (ho : IsOpen G)
    {u : ℂ → ℝ} (hu : IsHarmonicOn u disk) (ha : ∀ z ∈ disk, 0 ≤ u z)
    (hb : ∀ z ∈ disk, g z ∈ closure G → 1 ≤ u z)
    {x : ℂ} (hx : x ∈ ball (0:ℂ) r) :
    (P.prod P).real (landingInOpen (g '' sphere (0:ℂ) r) G (g x)) ≤ u x := by
  let S := g '' sphere (0:ℂ) r
  have hs : sphere (0:ℂ) r ⊆ disk := sphere_subset_ball hr'
  have hp : ball (0:ℂ) r ⊆ disk := ball_subset_ball hr'.le
  have hc := hg.continuousOn.mono hs
  have hsc : IsCompact S := (isCompact_sphere _ _).image_of_continuousOn hc
  have hco : IsConnected S := (isConnected_sphere (by simp) _ hr.le).image g hc
  have hn : ¬S.Subsingleton := by
    have h1 : (r:ℂ) ∈ sphere (0:ℂ) r := by simp [abs_of_pos hr]
    have h2 : -(r:ℂ) ∈ sphere (0:ℂ) r := by simp [abs_of_pos hr]
    intro h
    have h3 := hi (hs h1) (hs h2) (h (mem_image_of_mem _ h1) (mem_image_of_mem _ h2))
    have h4 := congrArg Complex.re h3
    simp only [neg_re,ofReal_re] at h4
    linarith
  let v := fun z => (P.prod P).real (landingInOpen S G z)
  have hv : IsHarmonicOn v Sᶜ :=
    isHarmonicOn_of_exitProb hB hsc.isClosed.isOpen_compl (landingInOpen S G)
      ((hsc.isClosed.measurableSet.compl.preimage measurable_fst).inter
        (measurableSet_landingInOpen hsc.isClosed ho))
      (fun _ _ _ _ hball _ _ hstay => landingInOpen_local hsc.isClosed ho fun s hh =>
        hball (hstay s hh))
  have hw := isHarmonicOn_comp_holo hv isOpen_ball (hg.mono hp) (by
    rintro z hz ⟨w,hw,h⟩
    obtain rfl := hi (hs hw) (hp hz) h
    exact (mem_ball.mp hz).ne (mem_sphere.mp hw))
  suffices v (g x) - u x ≤ 0 from sub_nonpos.mp this
  refine max_principle_harmonic_limsup isOpen_ball isBounded_ball
    (isHarmonicOn_sub hw (isHarmonicOn_mono hu isOpen_ball hp)) ?_ x hx
  rw [frontier_ball _ hr.ne']
  intro q hq ε he
  have hq' := hs hq
  have hgq := hg.continuousOn.continuousAt (open_disk.mem_nhds hq')
  have huq := (isHarmonicOn_continuousOn hu).continuousAt (open_disk.mem_nhds hq')
  by_cases h : g q ∈ closure G
  · obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
      (huq.eventually (lt_mem_nhds (show 1-ε < u q by linarith [hb q hq' h])))
    refine ⟨δ,hδ,fun z _ hz => ?_⟩
    have h1 : v (g z) ≤ 1 := measureReal_le_one
    have h2 : 1-ε < u z := hd hz
    linarith
  have hm : Tendsto (fun z => (P.prod P).real (landingInOpen S (closure G)ᶜ (g z)))
      (𝓝 q) (𝓝 1) :=
    (probReal_landingInOpen_tendsto_one hB hsc hco hn isClosed_closure.isOpen_compl
      (mem_image_of_mem _ hq) h).comp hgq
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
    (hm.eventually (lt_mem_nhds (show 1-ε < 1 by linarith)))
  refine ⟨δ,hδ,fun z hz hz' => ?_⟩
  have h1 : v (g z) ≤ 1-(P.prod P).real (landingInOpen S (closure G)ᶜ (g z)) := by
    have hme : MeasurableSet (landingInOpen S (closure G)ᶜ (g z)) :=
      (measurableSet_landingInOpen hsc.isClosed isClosed_closure.isOpen_compl).preimage
        (measurable_const.prodMk measurable_id)
    rw [← probReal_compl_eq_one_sub hme]
    exact measureReal_mono (fun _ hf h' => h'.2 (subset_closure hf.2))
  have h2 : 1-ε < (P.prod P).real (landingInOpen S (closure G)ᶜ (g z)) := hd hz'
  linarith [ha z (hp hz)]

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

-- SPDX-License-Identifier: Apache-2.0

open Set Metric Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology ComplexConjugate ENNReal NNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open ExcursionsBrownianBase AvoidanceRotationalTube LandingAux LandingHarmonicLaw
noncomputable section

lemma eventually_upper {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {E : Set α} {T : ℝ → Set α} {p : ℝ}
    (h : ∀ᵐ f ∂μ, f ∈ E → ∀ᶠ r in 𝓝[<] (1:ℝ), f ∈ T r)
    (hp : ∀ᶠ r in 𝓝[<] (1:ℝ), μ.real (T r) ≤ p) :
    μ.real E ≤ p := by
  obtain ⟨s,_,hs,hs'⟩ := exists_seq_strictMono_tendsto (1:ℝ)
  have hv : Tendsto s atTop (𝓝[<] (1:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs',Eventually.of_forall hs⟩
  let U := fun n : ℕ => {f | ∀ m ≥ n, f ∈ T (s m)}
  have hu : Monotone U := fun _ _ hle _ hf m hm => hf m (hle.trans hm)
  have ha : E ≤ᵐ[μ] (⋃ n, U n) := by
    filter_upwards [h] with f hf
    intro he
    exact mem_iUnion.mpr (eventually_atTop.1 (hv.eventually (hf he)))
  have hn : 0 ≤ p := measureReal_nonneg.trans hp.exists.choose_spec
  apply ENNReal.toReal_le_of_le_ofReal hn
  apply (measure_mono_ae ha).trans
  rw [hu.measure_iUnion]
  refine iSup_le fun n => ?_
  obtain ⟨m,hm,hmp⟩ := ((eventually_ge_atTop n).and (hv.eventually hp)).exists
  exact (measure_mono (show U n ⊆ T (s m) from fun _ hf => hf m hm)).trans
    ((le_of_eq (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm).trans (ENNReal.ofReal_le_ofReal hmp))

namespace Atlas

def escape (A : Atlas) (c y : ℂ) (G : Set ℂ) : Set Ω :=
  {f | ∃ t : ℝ, 0 < t ∧ LandingAux.Y y f t ∈ G ∧ LandingAux.Y y f t/c ∉ A.U ∧
    ∀ s ∈ Ico 0 t, LandingAux.Y y f s/c ∈ A.U}

def edge (A : Atlas) (c : ℂ) (r : ℝ) := (fun z => c*A.out z) '' sphere (0:ℂ) r

lemma escape_edge {A : Atlas} {c y : ℂ} (hc : c ≠ 0) {G : Set ℂ} (ho : IsOpen G)
    {f : Ω} (hf : f ∈ A.escape c y G) :
    ∀ᶠ r in 𝓝[<] (1:ℝ), f ∈ landingInOpen (A.edge c r) G y := by
  obtain ⟨t,ht,hg,hbad,hstay⟩ := hf
  let w := fun s => A.inn (LandingAux.Y y f s/c)
  have hw : ContinuousOn w (Ico 0 t) :=
    A.dIn.continuousOn.comp ((continuous_Y y f).div_const c).continuousOn hstay
  have hd (s) (hs : s ∈ Ico 0 t) : w s ∈ disk := A.inTo (hstay s hs)
  have he (s) (hs : s ∈ Ico 0 t) : c*A.out (w s) = LandingAux.Y y f s := by
    unfold w; rw [A.right _ (hstay s hs),mul_div_cancel₀ _ hc]
  obtain ⟨t₀,⟨h₀,h₁⟩,h₂⟩ : ∃ t₀ ∈ Ioo 0 t, ∀ s ∈ Icc t₀ t, LandingAux.Y y f s ∈ G := by
    obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp (ho.preimage (continuous_Y y f)) t hg
    obtain ⟨a,ha,hb'⟩ := exists_between (max_lt ht (sub_lt_self t hδ))
    exact ⟨a,⟨(le_max_left _ _).trans_lt ha,hb'⟩,fun s hs => hb
      (mem_ball.mpr (by rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hs.2)]
                        linarith [hs.1,(le_max_right _ _).trans_lt ha]))⟩
  have hm : Icc 0 t₀ ⊆ Ico (0:ℝ) t := fun _ h => ⟨h.1,h.2.trans_lt h₁⟩
  obtain ⟨b,hb,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h₀.le)
    (hw.norm.mono hm)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (in_disk.mp (hd b (hm hb)))),self_mem_nhdsWithin] with r hr hr'
  change r < 1 at hr'
  have hsub : closedBall (0:ℂ) r ⊆ disk := closedBall_subset_ball hr'
  have hs : sphere (0:ℂ) r ⊆ disk := sphere_subset_ball hr'
  have hh : IsClosed (A.edge c r) :=
    ((isCompact_sphere _ _).image_of_continuousOn
      (continuousOn_const.mul (A.dOut.continuousOn.mono hs))).isClosed
  have hlt (s) (h : s ∈ Icc 0 t₀) : ‖w s‖ < r := lt_of_le_of_lt (hmax h) hr
  let K := (fun z => c*A.out z) '' closedBall (0:ℂ) r
  have hk : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    (continuousOn_const.mul (A.dOut.continuousOn.mono hsub))).isClosed
  have htK : LandingAux.Y y f t ∉ K := by
    rintro ⟨z,hz,heq⟩
    apply hbad
    rw [← heq]; dsimp; rw [mul_div_cancel_left₀ _ hc]
    exact A.outTo (hsub hz)
  obtain ⟨a,has,ha,hak⟩ := ((eventually_mem_nhdsWithin (a := t) (s := Iio t)).and
    (((lt_mem_nhds ht).filter_mono nhdsWithin_le_nhds).and
      ((continuous_Y y f).continuousWithinAt.eventually
        (hk.isOpen_compl.mem_nhds htK)))).exists
  have hat : a < t := has
  have hat' : 0 < a := ha
  have har : r ≤ ‖w a‖ := by
    by_contra! h
    exact hak ⟨w a,by simpa using h.le,he _ ⟨hat'.le,hat⟩⟩
  have hac : Icc 0 a ⊆ Ico (0:ℝ) t := fun _ h => ⟨h.1,h.2.trans_lt hat⟩
  obtain ⟨v,hv,hvr⟩ := intermediate_value_Icc hat'.le (hw.norm.mono hac)
    (show r ∈ Icc ‖w 0‖ ‖w a‖ from ⟨(hlt 0 (left_mem_Icc.mpr h₀.le)).le,har⟩)
  have hvS : LandingAux.Y y f v ∈ A.edge c r := ⟨w v,by simpa using hvr,he _ (hac hv)⟩
  have hhit : ∃ s : ℝ, 0 ≤ s ∧ LandingAux.Y y f s ∈ A.edge c r := ⟨v,hv.1,hvS⟩
  refine ⟨hhit,?_⟩
  obtain ⟨hpos,hS,hmin⟩ := hitTime_spec hh hhit
  have hle : hitTime (A.edge c r) y f ≤ v :=
    le_of_not_gt fun h => hmin v ⟨hv.1,h⟩ hvS
  refine h₂ _ ⟨le_of_not_gt fun h => ?_,hle.trans (hac hv).2.le⟩
  obtain ⟨z,hz,hz'⟩ := hS
  have hz'' : A.out z = A.out (w (hitTime (A.edge c r) y f)) :=
    mul_left_cancel₀ hc (hz'.trans (he _ (hm ⟨hpos,h.le⟩)).symm)
  have h3 := A.out_inj (hs hz) (hd _ (hm ⟨hpos,h.le⟩)) hz''
  rw [h3] at hz
  exact (hlt _ ⟨hpos,h.le⟩).ne (by simpa using hz)

variable {P : Measure F} [IsProbabilityMeasure P]

theorem escape_bound (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {A : Atlas} {c y : ℂ} (hc : c ≠ 0) (hy : y/c ∈ A.U) {G : Set ℂ} (ho : IsOpen G)
    {u : ℂ → ℝ} (hu : IsHarmonicOn u disk) (ha : ∀ z ∈ disk, 0 ≤ u z)
    (hb : ∀ z ∈ disk, c*A.out z ∈ closure G → 1 ≤ u z) :
    (P.prod P).real (A.escape c y G) ≤ u (A.inn (y/c)) := by
  apply eventually_upper (T := fun r => landingInOpen (A.edge c r) G y)
    (Eventually.of_forall fun _ hf => escape_edge hc ho hf)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (in_disk.mp (A.inTo hy))),
    self_mem_nhdsWithin] with r hr hr'
  change ‖A.inn (y/c)‖ < r at hr
  have h := upper_law hB (differentiableOn_const c |>.mul A.dOut)
    (fun _ hx _ hx' he => A.out_inj hx hx' (mul_left_cancel₀ hc he))
    ((norm_nonneg _).trans_lt hr) hr' ho hu ha hb
    (show A.inn (y/c) ∈ ball (0:ℂ) r by simpa using hr)
  simp only [Pi.mul_apply] at h; rw [A.right _ hy,mul_div_cancel₀ _ hc] at h
  exact h

def survive (A : Atlas) (c y : ℂ) : Set Ω :=
  {f | ∃ t : ℝ, 0 < t ∧ 1 ≤ ‖LandingAux.Y y f t/c‖ ∧
    ∀ s ∈ Ico 0 t, LandingAux.Y y f s/c ∈ A.U}

theorem price_bound (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {A : Atlas} {c y : ℂ} (hc : c ≠ 0) (hy : y/c ∈ A.U) (hy' : ‖A.inn (y/c)‖ ≤ 1/2)
    {ε m : ℝ} (he : 0 < ε) (hp : Price ε A.out m) :
    (P.prod P).real (A.survive c y) ≤ costFactor ε*m := by
  have ht : Tendsto (fun η => costFactor ε*(m+η)) (𝓝[>] (0:ℝ)) (𝓝 (costFactor ε*m)) := by
    have h0 : Tendsto (fun η : ℝ => η) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using (h0.const_add m).const_mul (costFactor ε)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  obtain ⟨b,⟨S,hw,δ,hδ,hs⟩,hb⟩ := hp.2 η hη
  obtain ⟨u,hu,h₁,h₂,h₃⟩ := cover_barrier hw he
  let G := {z : ℂ | 1-δ/2 < ‖z/c‖}
  have ho : IsOpen G := isOpen_lt continuous_const (continuous_id.div_const c).norm
  have sub : A.survive c y ⊆ A.escape c y G := by
    rintro f ⟨t,hh,h,h'⟩
    exact ⟨t,hh,show 1-δ/2 < ‖LandingAux.Y y f t/c‖ by linarith,
      fun h'' => h.not_gt (in_disk.mp (A.sub h'')),h'⟩
  have hcl : closure G ⊆ {z : ℂ | 1-δ/2 ≤ ‖z/c‖} :=
    closure_minimal (fun z h => (show 1-δ/2 < ‖z/c‖ from h).le)
      (isClosed_le continuous_const (continuous_id.div_const c).norm)
  have hu' : ∀ z ∈ disk, c*A.out z ∈ closure G → 1 ≤ u z := by
    intro z hz hh
    have h : 1-δ/2 ≤ ‖c*A.out z/c‖ := hcl hh
    rw [mul_div_cancel_left₀ _ hc] at h
    exact h₂ z hz (hs z hz (by linarith))
  exact (measureReal_mono sub).trans ((escape_bound hB hc hy ho hu h₁ hu').trans
    ((h₃ _ hy').trans (mul_le_mul_of_nonneg_left hb (by unfold costFactor; positivity))))

end Atlas
end
end Conjectures.BrownianBuriedPoints.ReunionAux

end
