import Conjectures.BrownianBuriedPoints.FiniteArms.RectangleExit

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules BrownianBuriedPoints.InfiniteArms,
FiniteContact, Excursions, FrozenTargets and Avoidance (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceAnnulusExit AvoidanceRotationalTube
noncomputable section

namespace Cuts
variable {P : Measure F} [IsProbabilityMeasure P] {K h T d y : ℝ} {f g : Ω}

/-- Start at (h,y) and stay in the truncated cone for duration T,
ending at height at least one. -/
def climb (K d h y T : ℝ) : Set Ω :=
  {f | 1 ≤ h + (X f T).re ∧ ∀ t ∈ Icc (0:ℝ) T,
    d ≤ h + (X f t).re ∧ |y + (X f t).im| ≤ K * (h + (X f t).re)}

lemma climb_meas (K d h y T : ℝ) : MeasurableSet (climb K d h y T) := by
  have hc (t : ℝ) : Continuous (fun f => X f t) :=
    continuous_X_uncurry.comp (continuous_id.prodMk continuous_const)
  have hx (t : ℝ) : Continuous (fun f => h + (X f t).re) :=
    continuous_const.add (Complex.continuous_re.comp (hc t))
  apply IsClosed.measurableSet
  simp only [climb,ofPred_and,ofPred_forall]
  exact (isClosed_le continuous_const (hx T)).inter
    (isClosed_iInter fun t => isClosed_iInter fun _ =>
      (isClosed_le continuous_const (hx t)).inter
        (isClosed_le (continuous_const.add (Complex.continuous_im.comp (hc t))).abs
          (continuous_const.mul (hx t))))

set_option maxHeartbeats 600000 in
/-- Before reaching height one, the path must double its height. At the
first rectangle exit it is too high for the left edge and the transverse
increment is at most 3Kh, strictly short of either horizontal edge. -/
lemma climb_step (hK : 0 < K) (hd : 0 < d) (hh : 0 < h) (hh' : 2*h ≤ 1)
    (ht : 0 ≤ T) (hf : X f 0 = 0) (hi : f ∈ hits (wall K h) 0) (hg : X g 0 = 0)
    (hp : paste (first (wall K h) 0 f) f g ∈ climb K d h y T) :
    let u := first (wall K h) 0 f
    f ∈ rightFace K h ∧ (u:ℝ) ≤ T ∧ g ∈ climb K d (2*h) (y + (X f u).im) (T-u) := by
  let u := first (wall K h) 0 f
  obtain ⟨he,hs⟩ := hp
  have hu : (u:ℝ) ≤ T := by
    by_contra! hn
    rw [X_paste_before hn.le] at he
    have hx : h ≤ |(X f T).re| := le_trans (by linarith : h ≤ (X f T).re) (le_abs_self _)
    obtain ⟨s,hs',hw⟩ := wall_by (K := K) hf hh ht (Or.inl hx)
    exact hn.not_ge ((first_le (K := wall K h) (z := 0) (f := f) (u := s)
      ⟨hs'.1,hw⟩).trans hs'.2)
  have h0 := (hs 0 ⟨le_rfl,ht⟩).2
  rw [X_paste_before (t := u) (NNReal.coe_nonneg _),hf,Complex.zero_re,
    Complex.zero_im,add_zero,add_zero] at h0
  have ha := hs u ⟨u.2,hu⟩
  rw [X_paste_before (t := u) le_rfl] at ha
  have hw : 0 + X f u ∈ wall K h := (first_mem (wall_closed K h) hi).2
  rw [zero_add] at hw
  have hx : (X f u).re = h := by
    rcases hw with h1 | ⟨h1,h2⟩
    · rcases (abs_eq (by positivity : 0 ≤ h)).mp h1 with h'|h'
      · exact h'
      linarith [ha.1]
    have h3 := (le_abs_self _).trans h1
    have h4 := abs_sub (y + (X f u).im) y
    rw [add_sub_cancel_left] at h4
    linarith only [mul_le_mul_of_nonneg_left h3 hK.le,h4,ha.2,h0,h2,mul_pos hK hh]
  refine ⟨hx,hu,?_,?_⟩
  · have h' := X_paste_after (t := u) (sub_nonneg.mpr hu) f g hg
    rw [add_sub_cancel] at h'
    rw [h',Complex.add_re,hx] at he
    linarith
  intro s hs'
  have h' := hs (u+s) ⟨add_nonneg u.2 hs'.1,by linarith [hs'.2]⟩
  rw [X_paste_after hs'.1 f g hg,Complex.add_re,Complex.add_im,hx,
    show h + (h + (X g s).re) = 2*h + (X g s).re by ring,← add_assoc y] at h'
  exact h'

/-- Uniform in duration and initial ordinate, so the estimate can be
reapplied after stopping at a random time and place. -/
lemma climb_bound (hB : IsBrownianReal (fun t (x : F) => x t) P) (hK : 0 < K)
    (hd : 0 < d) (n : ℕ) (y T : ℝ) (ht : 0 ≤ T) :
    (P.prod P).real (climb K d (ρ n) y T) ≤ ((P.prod P).real (rightFace K 7))^n := by
  let μ := P.prod P
  let q := μ.real (rightFace K 7)
  have hq : 0 ≤ q := measureReal_nonneg
  have hp := hB.toIsPreBrownianReal
  induction n generalizing y T with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ n ih =>
    let r := ρ (n+1)
    have hr : 0 < r := rho_pos _
    have he : 2*r = ρ n := by unfold r; rw [rho_succ]; ring
    have hr' : 2*r ≤ 1 := he.trans_le (rho_one _).le
    have hi := wall_hit hB hK hr
    have hl := first_law hp (wall_closed K r) hi
    rw [pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (right_scale hp K r hr) (pow_nonneg hq n))
    apply upper_section hl (climb_meas _ _ _ _ _).nullMeasurableSet
      (right_meas K r) (pow_nonneg hq n)
    filter_upwards [ae_X_zero hp,hi] with f hf hif
    let u := first (wall K r) 0 f
    have step := fun {g : Ω} (hg : X g 0 = 0) =>
      climb_step (y := y) hK hd hr hr' ht hf hif hg
    constructor
    · by_cases hu : (u:ℝ) ≤ T
      · refine le_trans (outer_mono ?_) (ih (y + (X f u).im) (T-u) (sub_nonneg.mpr hu))
        filter_upwards [ae_X_zero hp] with g hg h
        rw [← he]
        exact (step hg h).2.2
      refine le_trans (outer_mono (t := ∅) ?_) ?_
      · filter_upwards [ae_X_zero hp] with g hg h
        exact (hu (step hg h).2.1).elim
      rw [measureReal_empty]
      exact pow_nonneg hq n
    intro hn
    filter_upwards [ae_X_zero hp] with g hg h
    exact hn (step hg h).1

/-- The width can depend on the pair of slopes. -/
def aperture (v w : ℝ) := 2*(2/|v-w|)+1

lemma aperture_pos (v w : ℝ) : 0 < aperture v w := by
  unfold aperture
  positivity

set_option maxHeartbeats 600000 in
lemma cone_geometry {v w m : ℝ} (hv : v ∈ small) (hw : w ∈ small) (hne : v ≠ w)
    (hm : m = (v+w)/2) (hd : 0 < d) (z : ℂ)
    (ha : -d ≤ prism v z) (hb : -d ≤ prism w z) :
    d ≤ 2*d + (z.re + m*z.im) ∧
      |z.im - m*z.re| ≤ aperture v w * (2*d + (z.re + m*z.im)) := by
  let x := z.re + m*z.im
  let H := 2*d+x
  have hm0 : 0 ≤ m := by linarith [hv.1,hw.1]
  have hm1 : m ≤ 1 := by linarith [hv.2,hw.2]
  have hsum : prism v z + prism w z = 2*x := by
    unfold x
    rw [prism_eq,prism_eq,hm]
    ring
  have hH : d ≤ H := by unfold H; linarith
  have hx : |x| ≤ H := by
    unfold H at hH ⊢
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hdiff : |(v-w)*z.im| ≤ 2*H := by
    have e : (v-w)*z.im = prism v z - prism w z := by rw [prism_eq,prism_eq]; ring
    rw [e]
    unfold H
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hy : |z.im| ≤ 2/|v-w| * H := by
    rw [abs_mul,mul_comm] at hdiff
    rw [div_mul_eq_mul_div,le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))]
    exact hdiff
  refine ⟨hH,?_⟩
  have h1 : |(1+m^2)*z.im| ≤ 2*(2/|v-w| * H) := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 1+m^2)]
    exact mul_le_mul (by nlinarith : 1+m^2 ≤ 2) hy (abs_nonneg _) (by norm_num)
  have h2 : |m*x| ≤ H := by
    rw [abs_mul,abs_of_nonneg hm0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm1).trans hx
  rw [show z.im - m*z.re = (1+m^2)*z.im - m*x by unfold x; ring]
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
  change 2*(2/|v-w| * H)+H ≤ aperture v w * H
  unfold aperture
  exact le_of_eq (by ring)

/-- Complex multiplication aligns the sum of the two normals with the
real axis. Brownian scaling absorbs its length into the time horizon. -/
lemma ray_bound (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {v w : ℝ} (hv : v ∈ small) (hw : w ∈ small) (hne : v ≠ w) (n : ℕ) :
    (P.prod P).real (ray v (δ n) ∩ ray w (δ n)) ≤
      ((P.prod P).real (rightFace (aperture v w) 7))^n := by
  let m := (v+w)/2
  let k : ℂ := ⟨1,-m⟩
  have hk : k ≠ 0 := by
    intro e
    have h := congrArg Complex.re e
    exact one_ne_zero (show (1:ℝ) = 0 from h)
  obtain ⟨τ,ht,φ,hφ,hx⟩ := zoom hB.toIsPreBrownianReal hk
  have hd : 0 < δ n := rho_pos _
  have he : ρ n = 2*δ n := by rw [δ,rho_succ]; ring
  have hre (z : ℂ) : (k*z).re = z.re + m*z.im := by simp [k]
  have him (z : ℂ) : (k*z).im = z.im - m*z.re := by simp [k,sub_eq_add_neg]
  refine le_trans (image_probability hφ ?_)
    (climb_bound hB (aperture_pos v w) hd n 0 τ ht.le)
  rintro f ⟨⟨ha,ha'⟩,⟨hb,hb'⟩⟩
  constructor
  · have h1 := hx f 1 zero_le_one
    rw [mul_one] at h1
    rw [h1,hre,he]
    rw [prism_eq] at ha hb
    unfold m
    linarith
  intro t ht'
  have hu : t/τ ∈ I_unit := ⟨div_nonneg ht'.1 ht.le,(div_le_iff₀ ht).mpr (by simpa using ht'.2)⟩
  have h' := hx f (t/τ) hu.1
  rw [mul_div_cancel₀ _ ht.ne'] at h'
  rw [h',hre,him,zero_add,he]
  exact cone_geometry hv hw hne rfl hd _ (ha' _ hu) (hb' _ hu)

theorem wedge_estimate (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    WedgeEstimate (P.prod P) := by
  intro v hv w hw hne e he
  let q := (P.prod P).real (rightFace (aperture v w) 7)
  have hq : 0 ≤ q := measureReal_nonneg
  have hq' : q < 1/2 := right_lt_half hB.toIsPreBrownianReal _
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 2*q)
    (by linarith : 2*q < 1)
  filter_upwards [ht.eventually (gt_mem_nhds (by positivity : 0 < e/8))] with n hn
  refine (ray_bound hB hv hw hne n).trans ?_
  have hδ : (2:ℝ)^n * δ n = 1/8 := by
    rw [δ,ρ,show n+1+2=n+3 by omega,pow_add,← mul_assoc,← mul_pow]
    norm_num
  change q^n ≤ e * δ n
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^n)
  rw [← mul_pow,mul_left_comm ((2:ℝ)^n) e,hδ]
  exact hn.le.trans_eq (by ring)

end Cuts

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
