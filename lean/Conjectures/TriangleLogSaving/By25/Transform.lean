import Mathlib
import Conjectures.TriangleLogSaving.By25.Geometry

namespace PairScale
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
open Real
open scoped ComplexConjugate

/- The Cauchy transform and its exact first moment. -/
def wash (z x : ℝ) := 4*z*x/(z^2+x^2)^2
def arc (z x : ℝ) := 2*arctan (x/z)

lemma ck_pos {z : ℝ} (hz : 0 < z) (x : ℝ) : 0 < ck z x := by unfold ck; positivity
lemma wash_pos {z x : ℝ} (hz : 0 < z) (hx : 0 < x) : 0 < wash z x := by unfold wash; positivity
lemma arc_deriv {z : ℝ} (hz : 0 < z) (x : ℝ) : HasDerivAt (arc z) (ck z x) x := by
  have h := ((hasDerivAt_arctan _).comp x ((hasDerivAt_id' x).div_const z)).const_mul 2
  convert h using 1
  · rfl
  unfold ck
  field_simp
  <;> ring

lemma ck_deriv {z : ℝ} (hz : 0 < z) (x : ℝ) :
    HasDerivAt (ck z) (-wash z x) x := by
  have h := (hasDerivAt_const x (2*z)).div
    (((hasDerivAt_id' x).pow 2).const_add (z^2)) (by change z^2+x^2 ≠ 0; positivity)
  convert h using 1
  · rfl
  simp only [wash,Pi.pow_apply]
  ring

lemma arc_top {z : ℝ} (hz : 0 < z) : Tendsto (arc z) atTop (𝓝 π) := by
  have h := tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have ht := (h.comp (tendsto_id.atTop_div_const hz)).const_mul 2
  rw [show 2*(π/2) = π by ring] at ht
  exact ht

lemma ck_top (z : ℝ) : Tendsto (ck z) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)))

lemma moment_top {z : ℝ} (hz : 0 < z) :
    Tendsto (fun x => x * ck z x) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x:=2*z)).div_atTop tendsto_id)
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact (mul_pos hx (ck_pos hz _)).le
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [ck,id_eq]
  field_simp
  nlinarith [sq_nonneg z]

lemma moment_deriv {z : ℝ} (hz : 0 < z) (x : ℝ) :
    HasDerivAt (fun t => arc z t - t * ck z t) (x * wash z x) x := by
  convert (arc_deriv hz x).sub ((hasDerivAt_id' x).mul (ck_deriv hz x)) using 1
  ring

lemma positive_tail {F f : ℝ → ℝ} {A a : ℝ}
    (hd : ∀ x, HasDerivAt F (f x) x) (hp : ∀ x, a < x → 0 ≤ f x)
    (h : Tendsto F atTop (𝓝 A)) :
    IntegrableOn f (Set.Ioi a) ∧ (∫ x in Set.Ioi a, f x) = A-F a := by
  have hc := (hd a).continuousAt.continuousWithinAt (s:=Set.Ici a)
  have hi := integrableOn_Ioi_deriv_of_nonneg hc (fun x _ => hd x) hp h
  exact ⟨hi,integral_Ioi_of_hasDerivAt_of_tendsto hc (fun x _ => hd x) hi h⟩

lemma ck_int {z : ℝ} (hz : 0 < z) : (∫ x in Set.Ioi 0, ck z x) = π := by
  simpa [arc] using (positive_tail (a:=0) (arc_deriv hz)
    (fun x _ => (ck_pos hz x).le) (arc_top hz)).2

lemma wash_int {z a : ℝ} (hz : 0 < z) (ha : 0 ≤ a) :
    IntegrableOn (wash z) (Set.Ioi a) ∧ (∫ x in Set.Ioi a, wash z x) = ck z a := by
  have hh : ∀ x, HasDerivAt (fun y => -ck z y) (wash z x) x :=
    fun x => by simpa using! (ck_deriv hz x).neg
  simpa using positive_tail hh (fun x h => (wash_pos hz (ha.trans_lt h)).le) (ck_top z).neg

lemma wash_moment {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun x => x*wash z x) (Set.Ioi 0) ∧
    (∫ x in Set.Ioi 0, x*wash z x) = π := by
  simpa [arc] using positive_tail (a:=0) (moment_deriv hz)
    (fun x h => (mul_pos h (wash_pos hz h)).le) ((arc_top hz).sub (moment_top hz))

set_option maxHeartbeats 1000000 in
lemma wash_formula {z : ℝ} (hz : 0 < z) (u : ℝ) {X : ℕ} (hx : 1 < X) :
    IntegrableOn (fun t => obsCDF u X t * wash z t) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi 0, obsCDF u X t * wash z t) = observed u X (ck z) := by
  let F (p : Point) := (Set.Ici (rad X p)).indicator (fun x => charge u X p * wash z x)
  have he : (fun t => obsCDF u X t * wash z t) = (fun t => ∑ p ∈ frame u X, F p t) := by
    funext t
    rw [obsCDF,inner,sum_mul,sum_filter]
    exact sum_congr rfl fun p _ => by simp only [F,Set.indicator,Set.mem_Ici]
  have hi (p : Point) (_ : p ∈ frame u X) : IntegrableOn (F p) (Set.Ioi 0) :=
    (((wash_int hz le_rfl).1).const_mul _).indicator measurableSet_Ici
  rw [he,observed_id,integral_finsetSum _ hi]
  refine ⟨integrable_finsetSum _ hi,sum_congr rfl fun p hp => ?_⟩
  have hr := (rad_lower hx hp).1
  unfold F
  rw [setIntegral_indicator measurableSet_Ici,
    Set.inter_eq_right.mpr (show Set.Ici (rad X p) ⊆ Set.Ioi 0 from
      fun _ h => hr.trans_le h),integral_Ici_eq_integral_Ioi,integral_const_mul,
    (wash_int hz hr.le).2]

lemma wash_bound (u : ℝ) (z : ℝ) (hz : 0 < z) :
    Unif (fun X => observed u X (ck z)) := by
  obtain ⟨C,_,hC⟩ := observed_linear u
  refine ⟨C*π,?_⟩
  filter_upwards [hC,eventually_gt_atTop 1] with X hn hx
  rw [← (wash_formula hz u hx).2,← (wash_moment hz).2,← integral_const_mul]
  refine integral_mono_ae (wash_formula hz u hx).1 ((wash_moment hz).1.const_mul C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change obsCDF u X t * wash z t ≤ C*(t * wash z t)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hn t ht) (wash_pos hz ht).le

set_option maxHeartbeats 1000000 in
lemma obs_poisson {u : ℝ} (h : ObsLimit u) : PoissonAt u := by
  intro z hz
  obtain ⟨C,_,hC⟩ := observed_linear u
  let F (X : ℕ) (t : ℝ) := obsCDF u X t * wash z t
  have hh : Tendsto (fun X => ∫ t in Set.Ioi 0, F X t) atTop
      (𝓝 (∫ t in Set.Ioi 0, exp u*mass*(t*wash z t))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      ?_ ?_ ((wash_moment hz).1.const_mul C) ?_
    · filter_upwards [eventually_gt_atTop 1] with X hx
      exact (wash_formula hz u hx).1.aestronglyMeasurable
    · filter_upwards [hC,obs_nn u] with X hx hn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hp := (wash_pos hz ht).le
      rw [Real.norm_of_nonneg (show 0 ≤ F X t from mul_nonneg (hn t) hp),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hx t ht) hp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [← mul_assoc]
      exact (h t ht).mul_const _
  rw [integral_const_mul,(wash_moment hz).2,show exp u*mass*π=exp u*(π*mass) by ring] at hh
  exact hh.congr' ((eventually_gt_atTop 1).mono fun _ hx => (wash_formula hz u hx).2)

def squash (x : ℝ) := (1+x^2)⁻¹
def soften (f : ℝ → ℝ) (x : ℝ) := squash x * f (squash x)
def pairRef (u : ℝ) : Obs := fun f => exp u * mass * ∫ x in Set.Ioi 0, soften f x
def pairObs (u : ℝ) (X : ℕ) : Obs := fun f => observed u X (soften f)

lemma squash_mem (x : ℝ) : squash x ∈ UnitSeg :=
  ⟨by unfold squash; positivity,inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])⟩

lemma squash_cts : Continuous squash := by
  unfold squash; fun_prop (disch := intro x; positivity)

lemma soften_int {f : ℝ → ℝ} (hf : Test f) :
    IntegrableOn (soften f) (Set.Ioi 0) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hi : Integrable squash := integrable_inv_one_add_sq
  exact (hi.mul_bdd (hf.comp_continuous squash_cts squash_mem).aestronglyMeasurable
    (ae_of_all _ fun x => hC _ (squash_mem x))).integrableOn

lemma soften_mono {f g : ℝ → ℝ} (h : ∀ x ∈ UnitSeg, f x ≤ g x) (x) :
    soften f x ≤ soften g x := mul_le_mul_of_nonneg_left (h _ (squash_mem _)) (squash_mem _).1

set_option maxHeartbeats 1000000 in
lemma pairRef_pos (u : ℝ) : Positive (pairRef u) := by
  constructor
  · intro f g hf hg
    unfold pairRef
    rw [← mul_add,← integral_add (soften_int hf) (soften_int hg)]
    simp only [soften,mul_add]
  · intro a f hf
    unfold pairRef
    rw [mul_left_comm a,← integral_const_mul a]
    simp only [soften,mul_left_comm a]
  · intro f g hf hg h
    exact mul_le_mul_of_nonneg_left
      (integral_mono (soften_int hf) (soften_int hg) (soften_mono h))
      (mul_nonneg (exp_pos _).le mass_nn)

lemma pairObs_pos (u : ℝ) : ∀ᶠ X in atTop, Positive (pairObs u X) := by
  filter_upwards [charge_nn u] with X hx
  constructor
  · intro f g hf hg
    simp only [pairObs,observed_id,soften,mul_add,sum_add_distrib]
  · intro a f hf
    simp only [pairObs,observed_id,mul_sum]
    exact sum_congr rfl fun p _ => by unfold soften; ring
  · intro f g hf hg h
    simp only [pairObs,observed_id]
    exact sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_left (soften_mono h _) (hx _ (frame_sub _ _ hp))

lemma soften_res {z v : ℝ} (hz : 0 < z) (he : z^2 = 1+v) :
    soften (resF v 0) = fun x => (2*z)⁻¹ * ck z x := by
  funext x
  have hv : v = z^2-1 := by linarith
  subst v
  have hp : 0 < 1+x^2 := by positivity
  have hq : 0 < z^2+x^2 := by positivity
  rw [soften,squash,resF,pow_zero,ck,one_div,← mul_inv]
  rw [show (1+x^2)*(1+(z^2-1)*(1+x^2)⁻¹) = z^2+x^2 by field_simp; ring]
  field_simp

lemma pair_res {u : ℝ} (h : PoissonAt u) {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun X => pairObs u X (resF v 0)) atTop (𝓝 (pairRef u (resF v 0))) := by
  let z := √(1+v)
  have hz : 0 < z := by unfold z; positivity
  have he : z^2 = 1+v := sq_sqrt (by positivity)
  simp only [pairObs,pairRef,soften_res hz he,integral_const_mul,ck_int hz]
  rw [show exp u * mass * ((2*z)⁻¹ * π) = (2*z)⁻¹ * (exp u*(π*mass)) by ring]
  exact ((h z hz).const_mul _).congr fun X => (off_mul _ _ _ _ _ _).symm

lemma pair_test {u : ℝ} (h : PoissonAt u) {f : ℝ → ℝ} (hf : Test f) :
    Tendsto (fun X => pairObs u X f) atTop (𝓝 (pairRef u f)) := by
  have he : resF 0 0 = oneF := by ext; simp [resF,oneF]
  have h₀ := pair_res h (v:=0) le_rfl
  rw [he] at h₀
  exact resolvent_density (pairObs_pos u) (pairRef_pos u) h₀ (fun v hv => pair_res h hv.le) hf

def depth (t : ℝ) := log (1+t^2)
def fade (l h : ℝ) := bandSoft (depth l) (depth h)
def disc (t : ℝ) := (Set.Iic t).indicator oneF

set_option maxHeartbeats 1000000 in
lemma soften_cut {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    soften (bandRaw (depth t)) x = disc t x := by
  have he : exp (-depth t) = squash t := by rw [depth,exp_neg,exp_log (by positivity),squash]
  have hp : 0 < squash x := by unfold squash; positivity
  have hi : exp (-depth t) ≤ squash x ↔ x ≤ t := by
    rw [he,squash,squash,inv_le_inv₀ (by positivity) (by positivity)]
    constructor
    · intro h; nlinarith
    · intro h; gcongr
  rw [soften,disc]
  by_cases h : x ≤ t
  · rw [band_eq (hi.mpr h),mul_inv_cancel₀ hp.ne',Set.indicator_of_mem (Set.mem_Iic.mpr h)]
  · rw [band_zero (lt_of_not_ge (mt hi.mp h)),mul_zero,
      Set.indicator_of_notMem (mt Set.mem_Iic.mp h)]

lemma fade_bd {x l h : ℝ} (hx : 0 < x) (hl : 0 < l) (hh : l < h) :
    disc l x ≤ soften (fade l h) x ∧ soften (fade l h) x ≤ disc h x := by
  have hd : depth l < depth h := log_lt_log (by positivity) (by gcongr)
  rw [← soften_cut hx hl,← soften_cut hx (hl.trans hh)]
  exact ⟨soften_mono (fun _ _ => (band_le hd _).1) _,
    soften_mono (fun _ _ => (band_le hd _).2) _⟩

lemma disc_integral {t : ℝ} (ht : 0 < t) :
    IntegrableOn (disc t) (Set.Ioi 0) ∧ (∫ x in Set.Ioi 0, disc t x) = t := by
  constructor
  · rw [disc,integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet,
      Set.inter_comm,Set.Ioi_inter_Iic]
    exact continuous_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [disc,setIntegral_indicator measurableSet_Iic,Set.Ioi_inter_Iic]
  unfold oneF
  rw [setIntegral_const,volume_real_Ioc,smul_eq_mul,sub_zero,max_eq_left ht.le,mul_one]

set_option maxHeartbeats 1000000 in
lemma fade_ref (u : ℝ) {l h : ℝ} (hl : 0 < l) (hh : l < h) :
    exp u * mass * l ≤ pairRef u (fade l h) ∧ pairRef u (fade l h) ≤ exp u * mass * h := by
  have hn := mul_nonneg (exp_pos u).le mass_nn
  have hm : IntegrableOn (soften (fade l h)) (Set.Ioi 0) := soften_int (band_test _ _)
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ hn
    refine (disc_integral hl).2.symm.le.trans ?_
    refine setIntegral_mono_on (disc_integral hl).1 hm measurableSet_Ioi (fun x hx => ?_)
    exact (fade_bd hx hl hh).1
  · refine mul_le_mul_of_nonneg_left ?_ hn
    refine le_trans ?_ (disc_integral (hl.trans hh)).2.le
    refine setIntegral_mono_on hm (disc_integral (hl.trans hh)).1 measurableSet_Ioi (fun x hx => ?_)
    exact (fade_bd hx hl hh).2

lemma disc_obs (u t : ℝ) (X : ℕ) : observed u X (disc t) = obsCDF u X t := by
  rw [observed_id,obsCDF,inner,sum_filter]
  exact sum_congr rfl fun p _ => by simp [disc,Set.indicator,oneF]

lemma fade_obs (u : ℝ) {l h : ℝ} (hl : 0 < l) (hh : l < h) :
    ∀ᶠ X in atTop, obsCDF u X l ≤ pairObs u X (fade l h) ∧
      pairObs u X (fade l h) ≤ obsCDF u X h := by
  filter_upwards [charge_nn u,eventually_gt_atTop 1] with X hn hx
  simp only [← disc_obs,pairObs,observed_id]
  exact ⟨sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
    (fade_bd (rad_lower hx hp).1 hl hh).1 (hn _ (frame_sub _ _ hp)),
    sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
    (fade_bd (rad_lower hx hp).1 hl hh).2 (hn _ (frame_sub _ _ hp))⟩

set_option maxHeartbeats 1000000 in
lemma poisson_obs {u : ℝ} (hp : PoissonAt u) : ObsLimit u := by
  intro t ht
  have hc : ContinuousAt (fun x => exp u * mass * x) t := by fun_prop
  rw [tendsto_order]
  constructor
  · intro y hy
    obtain ⟨x,hx,hx',hxy⟩ := ((show ∀ᶠ x in 𝓝[<] t, x < t from self_mem_nhdsWithin).and
      (((show ∀ᶠ x in 𝓝 t, 0 < x from lt_mem_nhds ht).filter_mono nhdsWithin_le_nhds).and
        ((hc.eventually (lt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds))).exists
    have hh := pair_test hp (f:=fade x t) (band_test _ _)
    have h' := lt_of_lt_of_le hxy (fade_ref u hx' hx).1
    filter_upwards [fade_obs u hx' hx,hh.eventually (lt_mem_nhds h')] with X h₁ h₂
    exact h₂.trans_le h₁.2
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := ((show ∀ᶠ x in 𝓝[>] t, t < x from self_mem_nhdsWithin).and
      ((hc.eventually (gt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds)).exists
    have hh := pair_test hp (f:=fade t x) (band_test _ _)
    have h' := lt_of_le_of_lt (fade_ref u ht hx).2 hxy
    filter_upwards [fade_obs u ht hx,hh.eventually (gt_mem_nhds h')] with X h₁ h₂
    exact h₁.1.trans_lt h₂

theorem equivalence : Dyadic ↔ ∀ u, CriticalAt u := by
  refine dyadic_criterion.trans (forall_congr' fun u => ?_)
  exact (show ObsLimit u ↔ PoissonAt u from ⟨obs_poisson,poisson_obs⟩).trans
    (critical_poisson u (wash_bound u)).symm

def Reaches (f : ℕ → ℝ) (c : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → |f X - c| < ε

lemma reaches_iff {f : ℕ → ℝ} {c : ℝ} :
    Reaches f c ↔ Tendsto f atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  simp only [Real.dist_eq,eventually_atTop]
  constructor
  · intro h ε he
    obtain ⟨m,_,hm⟩ := h ε he
    exact ⟨m,hm⟩
  intro h ε he
  obtain ⟨m,hm⟩ := h ε he
  exact ⟨max 3 m,le_max_left _ _,fun X hx => hm X ((le_max_right _ _).trans hx)⟩

set_option maxHeartbeats 1000000 in
lemma critical_form :
    (∀ a l : ℝ, 0 < a → 0 < l →
      Reaches (fun X => energy (l*X/log X) (log (a*X))) 1) ↔ ∀ u, CriticalAt u := by
  constructor
  · intro h u l hl
    apply (reaches_iff.mp (h (exp u) l (exp_pos _) hl)).congr
    intro X
    rw [scale,← mul_div_assoc]; rfl
  intro h a l ha hl
  rw [reaches_iff]
  apply (h (log a) l hl).congr
  intro X
  rw [focus,exp_log ha,scale,← mul_div_assoc]; rfl

theorem translated :
    (∀ t : ℝ, 0 < t → Reaches (fun X => log X / X * (close X t).card) t) ↔
    (∀ a l : ℝ, 0 < a → 0 < l →
      Reaches (fun X => energy (l*X/log X) (log (a*X))) 1) := by
  rw [critical_form,← equivalence]
  have he (X : ℕ) (t : ℝ) : log X / X * (close X t).card = pack X (close X t) := by
    rw [pack,scale,lg,div_div_eq_mul_div]; ring
  simp only [he,reaches_iff,Dyadic]

end
end PairScale
