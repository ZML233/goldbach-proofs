import Conjectures.PaperProblems.PlanarHotspotsExclusive.Domain
import Conjectures.PaperProblems.PlanarHotspotsExclusive.Riemann

/- SPDX-License-Identifier: Apache-2.0
Interior disk coordinates. The mapping theorem is the adaptation of OAI-369 in Riemann.
-/

noncomputable section
open Filter Set Metric Complex
open scoped Topology ContDiff
namespace PlanarHotspotsExclusiveProof

abbrev disk := ball (0 : ℂ) 1

structure Chart (D : Domain) where
  w : ℂ → ℂ
  v : ℂ → ℂ
  w_diff : DifferentiableOn ℂ w D.U
  v_diff : DifferentiableOn ℂ v disk
  w_mem : MapsTo w D.U disk
  v_mem : MapsTo v disk D.U
  vw : ∀ x ∈ D.U, v (w x) = x
  wv : ∀ z ∈ disk, w (v z) = z
  center : w D.p = 0

namespace Chart

open PlanarHotspotsExclusiveProofOAI.StrictHotSpots.Riemann

theorem exists_chart (D : Domain) : Nonempty (Chart D) := by
  obtain ⟨f,h0,hbij,hfd,hpos⟩ :=
    exists_normalized_bijective D.op D.conn D.proper ⟨D.p,D.mem⟩
  obtain ⟨e,he,hs,ht,hd,_⟩ := exists_biholomorphic_inverse D.op
    D.cv.isPreconnected hfd hbij D.mem (norm_pos_iff.mp hpos)
  refine ⟨⟨f,e.symm,hfd,hd,hbij.mapsTo,?_,?_,?_,h0⟩⟩
  · intro z hz
    rw [← hs]
    exact e.map_target (ht.symm ▸ hz)
  · intro x hx
    rw [← he]
    exact e.left_inv (hs.symm ▸ hx)
  · intro z hz
    rw [← he]
    exact e.right_inv (ht.symm ▸ hz)

variable {D : Domain} (c : Chart D) {x : ℂ}

lemma norm_lt (hx : x ∈ D.U) : ‖c.w x‖ < 1 := mem_ball_zero_iff.mp (c.w_mem hx)

lemma at_w (hx : x ∈ D.U) : HasDerivAt c.w (deriv c.w x) x :=
  (c.w_diff.differentiableAt (D.nhds hx)).hasDerivAt

lemma at_v (hz : x ∈ disk) : HasDerivAt c.v (deriv c.v x) x :=
  (c.v_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt

lemma w_smooth : ContDiffOn ℝ ∞ c.w D.U :=
  (c.w_diff.contDiffOn D.op).restrict_scalars ℝ

lemma v_smooth : ContDiffOn ℝ ∞ c.v disk :=
  (c.v_diff.contDiffOn isOpen_ball).restrict_scalars ℝ

lemma v_zero : c.v 0 = D.p := by rw [← c.center, c.vw _ D.mem]

lemma vw_deriv (hx : x ∈ D.U) : deriv c.v (c.w x) * deriv c.w x = 1 := by
  have h := (c.at_v (c.w_mem hx)).comp x (c.at_w hx)
  have hid : HasDerivAt (fun z : ℂ => z) (deriv c.v (c.w x) * deriv c.w x) x := by
    apply h.congr_of_eventuallyEq
    filter_upwards [D.nhds hx] with z hz using (c.vw z hz).symm
  exact hid.unique (hasDerivAt_id' _)

lemma w_deriv_ne (hx : x ∈ D.U) : deriv c.w x ≠ 0 := by
  intro h
  have h1 := c.vw_deriv hx
  rw [h,mul_zero] at h1
  exact zero_ne_one h1

lemma w_ne (hx : x ∈ D.U) (hn : x ≠ D.p) : c.w x ≠ 0 := by
  intro h
  apply hn
  rw [← c.vw _ hx,h,c.v_zero]

def d (x : ℂ) : ℝ := 1 - ‖c.w x‖ ^ 2

lemma d_pos (hx : x ∈ D.U) : 0 < c.d x := by
  unfold d
  nlinarith [c.norm_lt hx,norm_nonneg (c.w x)]

lemma d_le (x : ℂ) : c.d x ≤ 1 := sub_le_self _ (sq_nonneg _)

lemma d_smooth : ContDiffOn ℝ ∞ c.d D.U :=
  contDiffOn_const.sub (c.w_smooth.norm_sq ℝ)

lemma compact_core {r : ℝ} (hr : r < 1) :
    IsCompact {x ∈ D.U | ‖c.w x‖ ≤ r} := by
  have hsub : closedBall (0:ℂ) r ⊆ disk := closedBall_subset_ball hr
  have he : {x ∈ D.U | ‖c.w x‖ ≤ r} = c.v '' closedBall (0:ℂ) r := by
    ext x
    constructor
    · exact fun h => ⟨c.w x,mem_closedBall_zero_iff.mpr h.2,c.vw _ h.1⟩
    · rintro ⟨z,hz,rfl⟩
      refine ⟨c.v_mem (hsub hz),?_⟩
      rw [c.wv _ (hsub hz)]
      exact mem_closedBall_zero_iff.mp hz
  rw [he]
  exact (isCompact_closedBall _ _).image_of_continuousOn (c.v_diff.continuousOn.mono hsub)

lemma core_subset {ε : ℝ}  {x : ℂ} (hx : x ∈ D.U) (hd : ε ≤ c.d x) :
    x ∈ {y ∈ D.U | ‖c.w y‖ ≤ 1 - ε / 2} := by
  unfold d at hd
  exact ⟨hx,by nlinarith [sq_nonneg (1 - ‖c.w x‖)]⟩

lemma schwarz {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g D.U) (hm : MapsTo g D.U disk)
    (h0 : g D.p = 0) (hx : x ∈ D.U) : ‖g x‖ ≤ ‖c.w x‖ := by
  have hd : DifferentiableOn ℂ (g ∘ c.v) disk := hg.comp c.v_diff c.v_mem
  have h := schwarz_mobius_ball hd (hm.comp c.v_mem) (c.w_mem hx)
  simpa only [Function.comp_apply,c.v_zero,h0,c.vw _ hx,mobius,map_zero,zero_mul,sub_zero,
    div_one,dist_zero_right] using h

lemma d_shrink {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ D.U) :
    c.d x ≤ c.d (D.shrink t x) := by
  have hs : MapsTo (D.shrink t) D.U D.U := fun _ h => D.shrink_mem ht h
  have h := c.schwarz (c.w_diff.comp (D.shrink_diff t).differentiableOn hs)
    (c.w_mem.comp hs) (by rw [Function.comp_apply,D.shrink_p,c.center]) hx
  exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) h 2) _

lemma primitive (c : Chart D) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f D.U) :
    ∃ g : ℂ → ℂ, g D.p = 0 ∧ ∀ z ∈ D.U, HasDerivAt g (f z) z := by
  have h : DifferentiableOn ℂ (fun z => f (c.v z) * deriv c.v z) disk :=
    (hf.comp c.v_diff c.v_mem).mul (c.v_diff.deriv isOpen_ball)
  obtain ⟨g,hg⟩ := h.isExactOn_ball
  refine ⟨fun z => g (c.w z) - g (c.w D.p),sub_self _,?_⟩
  intro z hz
  have hg' := ((hg _ (c.w_mem hz)).comp z (c.at_w hz)).sub_const (g (c.w D.p))
  simpa only [c.vw _ hz,mul_assoc,c.vw_deriv hz,mul_one,Function.comp_def] using hg'

end Chart
end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
Uniform bound on the derivative of the map to the disk via supporting half-planes.
-/

noncomputable section
open Set Filter Metric Complex
open scoped Topology ComplexConjugate

namespace PlanarHotspotsExclusiveProof.Chart

variable {D : Domain}

lemma support_direction {y : ℂ} (hy : y ∉ D.U) :
    ∃ n : ℂ, ‖n‖ = 1 ∧ ∀ x ∈ D.U, 0 < (n * (y - x)).re := by
  obtain ⟨f,hf⟩ := RCLike.geometric_hahn_banach_open_point (𝕜 := ℂ) D.cv D.op hy
  have h (x) (hx : x ∈ D.U) : 0 < (f 1 * (y - x)).re := by
    have he : f 1 * (y - x) = f (y - x) := by
      simpa [smul_eq_mul,mul_comm] using (map_smul f (y - x) (1 : ℂ)).symm
    rw [he,map_sub,sub_re]
    exact sub_pos.mpr (hf x hx)
  have hne : f 1 ≠ 0 := by
    intro he
    have hh := h D.p D.mem
    simp [he] at hh
  refine ⟨f 1 / (‖f 1‖ : ℂ),?_,?_⟩
  · rw [norm_div,norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hne)]
  · intro x hx
    rw [div_mul_eq_mul_div,div_ofReal_re]
    exact div_pos (h x hx) (norm_pos_iff.mpr hne)

lemma halfplane_identity (a z : ℂ) :
    ‖z + conj a‖ ^ 2 - ‖z - a‖ ^ 2 = 4 * z.re * a.re := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,add_re,add_im,
    sub_re,sub_im,conj_re,conj_im]
  ring

lemma halfplane_denom {a z : ℂ} (_ha : 0 < a.re) (hz : 0 < z.re) :
    a.re < ‖z + conj a‖ := by
  apply lt_of_lt_of_le _ (re_le_norm _)
  rw [add_re,conj_re]
  linarith

lemma halfplane_norm {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    ‖(z - a) / (z + conj a)‖ < 1 := by
  rw [norm_div,div_lt_one (ha.trans (halfplane_denom ha hz))]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  exact sub_pos.mp ((halfplane_identity a z).symm ▸ mul_pos (by positivity) ha)

lemma halfplane_est {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    (1 - ‖(z - a) / (z + conj a)‖ ^ 2) * a.re ≤ 4 * z.re := by
  have h := halfplane_denom ha hz
  have hpos := ha.trans h
  rw [norm_div,div_pow,one_sub_div (sq_pos_of_pos hpos).ne',halfplane_identity,div_mul_eq_mul_div,
    div_le_iff₀ (sq_pos_of_pos hpos)]
  nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le h.le 2) hz.le]

variable (c : Chart D)

lemma d_le_dist {R : ℝ} (hR : 0 < R) (hr : closedBall D.p R ⊆ D.U)
    {x : ℂ} (hx : x ∈ D.U) {y : ℂ} (hy : y ∉ D.U) : c.d x * R ≤ 4 * dist x y := by
  obtain ⟨n,hn,h⟩ := support_direction hy
  let A := fun z => n * (y - z)
  let a := A D.p
  have hp : 0 < a.re := h _ D.mem
  have hx' : 0 < (A x).re := h x hx
  have hR' : R < a.re := by
    have hm : D.p + R • conj n ∈ closedBall D.p R := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_conj,hn,mul_one,
        Real.norm_of_nonneg hR.le]
    have hb := h _ (hr hm)
    have e : n * (y - (D.p + R • conj n)) = a - R := by
      change _ = n * (y - D.p) - R
      rw [Complex.real_smul,← sub_sub,mul_sub,mul_left_comm n (R:ℂ),Complex.mul_conj,
        Complex.normSq_eq_norm_sq,hn,one_pow,ofReal_one,mul_one]
    rwa [e,sub_re,ofReal_re,sub_pos] at hb
  let g : ℂ → ℂ := fun z => (A z - a) / (A z + conj a)
  have hg : DifferentiableOn ℂ g D.U := by
    have ha : DifferentiableOn ℂ A D.U :=
      (differentiableOn_const _).mul (differentiableOn_const _ |>.sub differentiableOn_id)
    exact (ha.sub_const _).div (ha.add_const _) fun z hz =>
      norm_pos_iff.mp (hp.trans (halfplane_denom hp (h z hz)))
  have hm : MapsTo g D.U disk := fun z hz =>
    mem_ball_zero_iff.mpr (halfplane_norm hp (h z hz))
  have hle := c.schwarz hg hm (by simp [g,a]) hx
  have hd : c.d x ≤ 1 - ‖g x‖ ^ 2 :=
    sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) 1
  have hz : (A x).re ≤ dist x y := by
    refine (re_le_norm _).trans ?_
    rw [show A x = n * (y - x) from rfl,norm_mul,hn,one_mul,dist_comm,dist_eq_norm]
  calc
    c.d x * R ≤ c.d x * a.re := mul_le_mul_of_nonneg_left hR'.le (c.d_pos hx).le
    _ ≤ (1 - ‖g x‖ ^ 2) * a.re := mul_le_mul_of_nonneg_right hd hp.le
    _ ≤ 4 * (A x).re := halfplane_est hp hx'
    _ ≤ 4 * dist x y := by linarith only [hz]

theorem deriv_bound : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ D.U, ‖deriv c.w x‖ ≤ C := by
  obtain ⟨R,hR,hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (D.nhds D.mem)
  refine ⟨4 / R,by positivity,?_⟩
  intro x hx
  let r := c.d x * R / 4
  have hd := c.d_pos hx
  have hr0 : 0 < r := by unfold r; positivity
  have hball : ball x r ⊆ D.U := by
    intro y hy
    by_contra hny
    have h := c.d_le_dist hR hr hx hny
    rw [mem_ball,dist_comm] at hy
    unfold r at hy
    linarith
  let g := fun z : ℂ => x + (r:ℂ) * z
  have hg : MapsTo g disk D.U := by
    intro z hz
    apply hball
    rw [mem_ball,dist_eq_norm,show g z = x + (r:ℂ) * z from rfl,add_sub_cancel_left,
      norm_mul,norm_real,Real.norm_of_nonneg hr0.le]
    exact mul_lt_of_lt_one_right hr0 (mem_ball_zero_iff.mp hz)
  have hgd (z : ℂ) : HasDerivAt g (r:ℂ) z := by
    simpa [g] using (((hasDerivAt_id' z).const_mul (r:ℂ)).const_add x)
  have hdiff : Differentiable ℂ g := fun z => (hgd z).differentiableAt
  have h := PlanarHotspotsExclusiveProofOAI.StrictHotSpots.Riemann.schwarz_pick_deriv
    (c.w_diff.comp hdiff.differentiableOn hg) (c.w_mem.comp hg)
    (mem_ball_self (by norm_num : (0:ℝ) < 1))
  have h0 : g 0 = x := by simp [g]
  have hw : HasDerivAt c.w (deriv c.w x) (g 0) := h0.symm ▸ c.at_w hx
  rw [(hw.comp 0 (hgd 0)).deriv,Function.comp_apply,h0,norm_zero,zero_pow (by decide : 2 ≠ 0),
    sub_zero,mul_one,norm_mul,norm_real,Real.norm_of_nonneg hr0.le] at h
  change ‖deriv c.w x‖ * r ≤ c.d x at h
  rw [le_div_iff₀ hR]
  apply le_of_mul_le_mul_right _ hd
  unfold r at h
  linarith

end PlanarHotspotsExclusiveProof.Chart
end
