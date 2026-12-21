import Mathlib
import Conjectures.TriangleLogSaving.By25.Counts

namespace PairScale
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
open Real
open scoped ComplexConjugate

/- Inversion of the translated windows. On each open half of its support
   the density G satisfies G'' - 2 G' - 3 G = 2 exp. Its first derivative
   has a downward jump of 15/4. Since 2 ∫ exp = 3 on the support, the
   resulting identity on translated test functions is contractive. -/
def jet (s w : ℝ) := (cosh (2*(b+s*w))-1)/2
def slopeG (s w : ℝ) := s * sinh (2*(b+s*w))

lemma jet_eq (s w : ℝ) : jet s w = sinh (b+s*w)^2 := by
  rw [jet,cosh_two_mul]; linarith [sinh_sq (b+s*w)]

lemma jet_deriv (s w : ℝ) : HasDerivAt (jet s) (slopeG s w) w := by
  have h := (((hasDerivAt_id' w).const_mul s).const_add b).const_mul 2
  convert (h.cosh.sub_const 1).div_const 2 using 1
  · rfl
  unfold slopeG; ring

lemma slopeG_deriv {s : ℝ} (hs : s^2=1) (w : ℝ) :
    HasDerivAt (slopeG s) (4*jet s w+2) w := by
  have h := (((hasDerivAt_id' w).const_mul s).const_add b).const_mul 2
  convert h.sinh.const_mul s using 1
  · rfl
  unfold jet
  linear_combination -2*cosh (2*(b+s*w)) * hs

def diffOp (f f₁ f₂ : ℝ → ℝ) (v : ℝ) := f₂ v - 2*f₁ v - 3*f v
def flux (s t : ℝ) (f f₁ : ℝ → ℝ) (w : ℝ) :=
  exp w * ((slopeG s w-jet s w)*f (t-w)+jet s w*f₁ (t-w))

set_option maxHeartbeats 1000000 in
lemma flux_deriv {s : ℝ} (hs : s^2 = 1) {f f₁ f₂ : ℝ → ℝ}
    (h₁ : ∀ x, HasDerivAt f (f₁ x) x) (h₂ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (t w : ℝ) (he : G w = exp w * jet s w) :
    HasDerivAt (flux s t f f₁)
      (2*exp w*f (t-w) - G w*diffOp f f₁ f₂ (t-w)) w := by
  have hx := (hasDerivAt_id' w).const_sub t
  have h := jet_deriv s w
  have hy := (hasDerivAt_exp w).mul ((((slopeG_deriv hs w).sub h).mul
    ((h₁ _).comp w hx)).add (h.mul ((h₂ _).comp w hx)))
  convert hy using 1
  · rfl
  simp only [Function.comp_apply,Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
  rw [he,diffOp]
  ring

lemma flux_jump (t : ℝ) (f f₁ : ℝ → ℝ) :
    flux 1 t f f₁ 0 - flux (-1) t f f₁ 0 = 15/4*f t := by
  simp only [flux,jet,slopeG,mul_zero,add_zero,exp_zero,sub_zero,b,sinh_two_mul,
    sinh_log (by norm_num : (0:ℝ)<2),cosh_log (by norm_num : (0:ℝ)<2)]
  ring

set_option maxHeartbeats 1000000 in
lemma flux_id {f f₁ f₂ : ℝ → ℝ}
    (h₁ : ∀ x, HasDerivAt f (f₁ x) x) (h₂ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (h₃ : Continuous f₂) (t : ℝ) :
    15/4 * f t = 2 * (∫ w in -b..b, exp w * f (t-w)) -
      ∫ w in -b..b, G w * diffOp f f₁ f₂ (t-w) := by
  have hb := bpos
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (h₁ x).continuousAt
  have hf' : Continuous f₁ := continuous_iff_continuousAt.mpr fun x => (h₂ x).continuousAt
  have hi := Gcts
  let F := fun w => 2*exp w * f (t-w) - G w * diffOp f f₁ f₂ (t-w)
  have hc : Continuous F := by unfold F diffOp; fun_prop
  have aux (s : ℝ) (hs : s^2=1) (l r : ℝ) (he : ∀ w ∈ Set.uIcc l r, b+s*w=max (b-|w|) 0) :
      (∫ w in l..r, F w) = flux s t f f₁ r - flux s t f f₁ l := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w hw => flux_deriv hs h₁ h₂ t w ?_)
      (hc.intervalIntegrable _ _)
    rw [jet_eq,he w hw]; rfl
  have hL := aux 1 (by norm_num) (-b) 0 (by
    rw [Set.uIcc_of_le (by linarith : -b ≤ 0)]
    intro w hw
    rw [abs_of_nonpos hw.2,max_eq_left (by linarith [hw.1])]; ring)
  have hR := aux (-1) (by norm_num) 0 b (by
    rw [Set.uIcc_of_le hb.le]
    intro w hw
    rw [abs_of_nonneg hw.1,max_eq_left (by linarith [hw.2])]; ring)
  have hl : flux 1 t f f₁ (-b) = 0 := by simp [flux,jet,slopeG]
  have hr : flux (-1) t f f₁ b = 0 := by simp [flux,jet,slopeG]
  have hm := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ:=volume) (-b) 0) (hc.intervalIntegrable 0 b)
  rw [hL,hR,hl,hr,sub_zero,zero_sub,← sub_eq_add_neg,flux_jump] at hm
  rw [hm,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; unfold diffOp; fun_prop)]
  simp only [F,mul_assoc]

lemma exp_band : (∫ v in -b..b, exp v) = 3/2 := by
  rw [integral_exp,exp_neg,b,exp_log (by norm_num : (0:ℝ)<2)]
  norm_num

lemma mass_val : mass = 1/4 := by
  have h := flux_id (f:=fun _ => 1) (f₁:=fun _ => 0) (f₂:=fun _ => 0)
    (fun _ => hasDerivAt_const _ _) (fun _ => hasDerivAt_const _ _) continuous_const 0
  simp only [diffOp,mul_one,mul_zero,sub_zero,zero_sub,intervalIntegral.integral_mul_const,
    exp_band] at h
  rw [mass,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [bpos] : -b ≤ b)]
  linarith

structure Probe (f : ℝ → ℝ) where
  A : ℝ
  pos : 0 < A
  f₁ : ℝ → ℝ
  f₂ : ℝ → ℝ
  d₁ : ∀ x, HasDerivAt f (f₁ x) x
  d₂ : ∀ x, HasDerivAt f₁ (f₂ x) x
  cont₂ : Continuous f₂
  cut : ∀ x, A ≤ |x| → f x = 0 ∧ f₁ x = 0 ∧ f₂ x = 0

lemma compact_radius {f : ℝ → ℝ} (h : HasCompactSupport f) :
    ∃ r : ℝ, 0 < r ∧ ∀ x, r ≤ |x| → f x = 0 := by
  obtain ⟨r,hr⟩ := h.isCompact.isBounded.subset_closedBall 0
  refine ⟨|r|+1,by positivity,fun x hx => by_contradiction fun hn => ?_⟩
  have h₁ := Metric.mem_closedBall.mp (hr (subset_tsupport f (show x ∈ Function.support f from hn)))
  rw [Real.dist_eq,sub_zero] at h₁
  linarith [le_abs_self r]

lemma probe_of_smooth {f : ℝ → ℝ} (h : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    Nonempty (Probe f) := by
  have hd : ContDiff ℝ 1 (deriv f) := h.deriv'
  obtain ⟨r,hr,hr'⟩ := compact_radius hs
  obtain ⟨s,hsp,hs'⟩ := compact_radius hs.deriv
  obtain ⟨t,ht,ht'⟩ := compact_radius hs.deriv.deriv
  exact ⟨⟨r+s+t,by positivity,deriv f,deriv (deriv f),
    fun x => (h.differentiable (by norm_num) x).hasDerivAt,
    fun x => (hd.differentiable (by norm_num) x).hasDerivAt,hd.continuous_deriv_one,
    fun x hx => ⟨hr' _ (by linarith),hs' _ (by linarith),ht' _ (by linarith)⟩⟩⟩

lemma compact_int {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (h : ∀ x, r ≤ |x| → f x = 0) :
    (∫ x in -r..r, f x) = ∫ x, f x := by
  rw [intervalIntegral.integral_of_le (by linarith : -r ≤ r),← integral_Icc_eq_integral_Ioc]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => h _ ?_
  exact le_of_not_gt fun he => hx ⟨(abs_lt.mp he).1.le,(abs_lt.mp he).2.le⟩

namespace Probe
variable {f : ℝ → ℝ} (h : Probe f)

include h in
lemma cont : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h.d₁ x).continuousAt
lemma cont₁ : Continuous h.f₁ :=
  continuous_iff_continuousAt.mpr fun x => (h.d₂ x).continuousAt
def oper := diffOp f h.f₁ h.f₂

lemma oper_cts : Continuous h.oper := by
  have := h.cont
  have := h.cont₁
  have := h.cont₂
  unfold oper diffOp
  fun_prop

lemma oper_zero (x : ℝ) (hx : h.A ≤ |x|) : h.oper x = 0 := by
  obtain ⟨h₀,h₁,h₂⟩ := h.cut x hx
  simp [oper,diffOp,h₀,h₁,h₂]

set_option maxHeartbeats 1000000 in
lemma oper_int : (∫ x in -h.A..h.A, h.oper x) = -3 * ∫ x, f x := by
  have ha := h.pos
  have hr := h.cut h.A (le_abs_self _)
  have hl := h.cut (-h.A) (by rw [abs_neg]; exact le_abs_self _)
  have hi := h.cont.intervalIntegrable (μ:=volume) (-h.A) h.A
  have hi₁ := h.cont₁.intervalIntegrable (μ:=volume) (-h.A) h.A
  have hi₂ := h.cont₂.intervalIntegrable (μ:=volume) (-h.A) h.A
  unfold oper diffOp
  rw [intervalIntegral.integral_sub (hi₂.sub (hi₁.const_mul _)) (hi.const_mul _),
    intervalIntegral.integral_sub hi₂ (hi₁.const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h.d₂ x) hi₂,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h.d₁ x) hi₁,
    hr.1,hr.2.1,hl.1,hl.2.1,compact_int ha (fun x hx => (h.cut x hx).1)]
  ring
end Probe

def smooth (X : ℕ) (t : ℝ) (f : ℝ → ℝ) (u : ℝ) :=
  ∑ p ∈ scaled X t, weight X p * f (base X p - u)
def err (X : ℕ) (t : ℝ) (f : ℝ → ℝ) (u : ℝ) := smooth X t f u - t * ∫ x, f x
def LocalData := ∀ t : ℝ, 0 < t → ∀ u,
  Tendsto (fun X => smooth X t G u) atTop (𝓝 (mass*t))

lemma G_int : (∫ x, G x) = mass := by
  rw [mass,setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [G,b_outside hx])]

lemma smooth_cts {f : ℝ → ℝ} (h : Continuous f) (X : ℕ) (t : ℝ) :
    Continuous (smooth X t f) := by unfold smooth; fun_prop

lemma err_cts {f : ℝ → ℝ} (h : Continuous f) (X : ℕ) (t : ℝ) :
    Continuous (err X t f) := (smooth_cts h X t).sub continuous_const

set_option maxHeartbeats 1000000 in
lemma Probe.id {f : ℝ → ℝ} (h : Probe f) (s : ℝ) :
    15/4 * f s = 2 * (∫ w in -b..b, exp w * f (s-w)) -
      ∫ v in -h.A..h.A, h.oper v * G (s-v) := by
  rw [flux_id h.d₁ h.d₂ h.cont₂]
  have h₁ : ∀ x, b ≤ |x| → G x * diffOp f h.f₁ h.f₂ (s-x) = 0 :=
    fun x hx => by simp [G,gout hx]
  have h₂ : ∀ x, h.A ≤ |x| → h.oper x * G (s-x) = 0 :=
    fun x hx => by rw [h.oper_zero x hx,zero_mul]
  rw [compact_int bpos h₁,compact_int h.pos h₂]
  congr 1
  rw [← integral_sub_left_eq_self (fun v => h.oper v * G (s-v)) volume s]
  apply integral_congr_ae
  filter_upwards with x
  rw [sub_sub_cancel,mul_comm]; rfl

def avg (r : ℝ) (k f : ℝ → ℝ) (u : ℝ) := ∫ v in -r..r, k v * f (u+v)

lemma avg_smooth {k f : ℝ → ℝ} (hk : Continuous k) (hf : Continuous f)
    (r u t : ℝ) (X : ℕ) :
    avg r k (smooth X t f) u = ∑ p ∈ scaled X t, weight X p *
      ∫ v in -r..r, k v * f (base X p - u - v) := by
  simp only [avg,smooth,mul_sum]
  rw [intervalIntegral.integral_finsetSum (by intros; apply Continuous.intervalIntegrable; fun_prop)]
  exact sum_congr rfl fun p _ => by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun v _ => by ring)

lemma avg_err {k f : ℝ → ℝ} (hk : Continuous k) (hf : Continuous f)
    (r u t : ℝ) (X : ℕ) :
    avg r k (err X t f) u = avg r k (smooth X t f) u -
      (∫ v in -r..r, k v) * (t*∫ x, f x) := by
  have h := smooth_cts hf X t
  simp only [avg,err,mul_sub]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_mul_const]

lemma Probe.balance {f : ℝ → ℝ} (h : Probe f) (u t : ℝ) (X : ℕ) :
    15/4 * err X t f u = 2 * avg b exp (err X t f) u - avg h.A h.oper (err X t G) u := by
  have hs : 15/4 * smooth X t f u = 2 * avg b exp (smooth X t f) u -
      avg h.A h.oper (smooth X t G) u := by
    rw [avg_smooth continuous_exp h.cont,avg_smooth h.oper_cts Gcts,smooth,mul_sum,
      mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by rw [mul_left_comm,h.id]; ring
  rw [avg_err continuous_exp h.cont,avg_err h.oper_cts Gcts,exp_band,h.oper_int,G_int,mass_val,
    err,mul_sub,hs]
  ring

lemma scaled_le {X : ℕ} {t y : ℝ} {p : Point} (ht : 0 < t) (hx : 1 < X)
    (hp : p ∈ scaled X t) (hy : base X p ≤ y) :
    distP p ≤ exp y*t*lg X := by
  obtain ⟨hm,h⟩ := mem_filter.mp hp
  rw [deltaP,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hy)
    (mul_nonneg ht.le (lg_pos hx).le))

set_option maxHeartbeats 1000000 in
lemma scaled_bound {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ∀ᶠ X in atTop, ∀ (S : Finset Point), S ⊆ scaled X t →
      (∀ p ∈ S, base X p ≤ y) → pack X S ≤ boundC*(2*exp y)*(exp y*t) := by
  filter_upwards [box (2*exp y) (by positivity),scale_top.eventually_ge_atTop t,
    eventually_gt_atTop 1] with X hb hs hx S hS hy
  refine hb S (fun _ h => (mem_filter.mp (hS h)).1) _ (by positivity) ?_
  intro p hp
  have hd := scaled_le ht hx (hS hp) (hy _ hp)
  refine ⟨?_,hd⟩
  have hm := (mem_filter.mp (hS hp)).1
  have h : (p.1:ℝ) ≤ exp y * X := by
    have h' := exp_le_exp.mpr (hy _ hp)
    rw [base,loc_exp (by omega) (prime_def hm).1.pos,div_le_iff₀ (by positivity)] at h'
    exact h'
  have h' := mul_le_mul_of_nonneg_left ((le_div_iff₀ (lg_pos hx)).mp hs) (exp_pos y).le
  rw [distP_eq hm] at hd
  linarith

set_option maxHeartbeats 1000000 in
lemma stock_scaled {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ∀ᶠ X in atTop, stock (scaled X t) (base X) (weight X) x y ≤
      2*boundC*t*exp (2*(y-x)) := by
  filter_upwards [scaled_bound ht y,eventually_gt_atTop 1] with X hb hx
  let S := slab (scaled X t) (base X) x y
  have hs := hb S (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
  have hh : stock (scaled X t) (base X) (weight X) x y ≤
      exp (-x) * exp (-x) * pack X S := by
    rw [stock,pack,div_eq_mul_inv,← mul_assoc,mul_comm _ (S.card:ℝ),mul_assoc]
    refine le_trans (sum_le_card_nsmul S _ (exp (-x)*exp (-x)*(scale X)⁻¹) ?_)
      (by rw [nsmul_eq_mul])
    intro p hp
    rw [weight,wt,← mul_assoc]
    have := scale_pos hx
    have := (mem_filter.mp hp).2.1.le
    gcongr
  refine hh.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_)
  rw [show exp (2*(y-x)) = exp (-x)*exp (-x)*exp y*exp y by
    simp only [← exp_add]; congr 1; ring]
  ring

def Within (r : ℝ) (f : ℝ → ℝ) := ∀ x, r ≤ |x| → f x = 0

lemma smooth_slab {r : ℝ} {f : ℝ → ℝ} (h : Within r f) (u t : ℝ) (X : ℕ) :
    smooth X t f u = loadF (scaled X t) (base X) (weight X) (fun x => f (x-u)) (u-r) (u+r) := by
  simp only [smooth,loadF,smul_eq_mul]
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro p hp hn
  rw [h,mul_zero]
  exact le_of_not_gt fun he => hn (mem_filter.mpr ⟨hp,by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp he
    constructor <;> linarith⟩)

lemma G_within : Within b G := by intro x h; simp [G,gout h]

set_option maxHeartbeats 1000000 in
lemma err_bound {t r : ℝ} (ht : 0 < t) (hr : 0 < r) {f : ℝ → ℝ} (hf : Continuous f)
    (hs : Within r f) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, ∀ᶠ X in atTop, ∀ v ∈ Set.Icc (-d) d, |err X t f (u+v)| ≤ C := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s:=Set.Icc (-r) r))
  have hp := bound_pos
  refine ⟨2*boundC*t*exp (4*(r+d))*|M| + |t * ∫ x, f x| + 1,by positivity,?_⟩
  intro u
  let l := u-(r+d)
  let h := u+(r+d)
  filter_upwards [stock_scaled ht l h,eventually_gt_atTop 1] with X hx hn v hv
  rw [show 2*(h-l)=4*(r+d) by unfold h l; ring] at hx
  have hh : |smooth X t f (u+v)| ≤ stock (scaled X t) (base X) (weight X) l h * |M| := by
    let S := slab (scaled X t) (base X) l h
    have he : smooth X t f (u+v) =
        ∑ p ∈ S, weight X p * f (base X p - (u+v)) := by
      refine (sum_subset (filter_subset _ _) ?_).symm
      intro p hp hq
      rw [hs,mul_zero]
      apply le_of_not_gt
      intro he
      obtain ⟨he,he'⟩ := abs_lt.mp he
      apply hq
      exact mem_filter.mpr ⟨hp,by unfold l h; constructor <;> linarith [hv.1,hv.2]⟩
    rw [he,stock,sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
    rw [abs_mul,abs_of_pos (weight_pos hn p)]
    apply mul_le_mul_of_nonneg_left _ (weight_pos hn p).le
    by_cases hu : r ≤ |base X p-(u+v)|
    · rw [hs _ hu,abs_zero]; exact abs_nonneg _
    · rw [← Real.norm_eq_abs]
      exact (hM _ (abs_le.mp (le_of_not_ge hu))).trans (le_abs_self _)
  refine (abs_sub _ _).trans ?_
  linarith [mul_le_mul_of_nonneg_right hx (abs_nonneg M)]

lemma local_data (h : LocalGap) : LocalData := by
  intro t ht u
  have hf : Continuous (fun x => G (x-u)) := Gcts.comp (by fun_prop : Continuous (fun x => x-u))
  have hh := (h t ht).weak (by
    filter_upwards [eventually_gt_atTop 1] with X hx p _
    exact (weight_pos hx p).le) ht.le hf (by linarith [bpos] : u-b < u+b)
  rw [window_shift u G,smul_eq_mul,mul_comm] at hh
  exact hh.congr fun X => (smooth_slab G_within u t X).symm

lemma data_err (h : LocalData) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    Tendsto (fun X => err X t G u) atTop (𝓝 0) := by
  simpa only [err,G_int,mul_comm t mass,sub_self] using (h t ht u).sub_const (t*mass)

set_option maxHeartbeats 1000000 in
lemma avg_null {k : ℝ → ℝ} (hk : Continuous k) {r : ℝ} (hr : 0 < r)
    {F : ℕ → ℝ → ℝ} (hf : ∀ n, Continuous (F n)) (u : ℝ)
    (hb : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x ∈ Set.Icc (-r) r, |F n (u+x)| ≤ C)
    (h : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 0)) :
    Tendsto (fun n => avg r k (F n) u) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hb
  have hm : Tendsto (fun n => avg r k (F n) u) atTop (𝓝 (∫ _ in -r..r, (0:ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F:=fun n v => k v * F n (u+v)) (fun v => |k v| * C) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun n => (by
        have := hf n
        exact (by fun_prop : Continuous (fun v => k v * F n (u+v))).aestronglyMeasurable)
    · filter_upwards [hC] with n hn
      filter_upwards with v hv
      rw [Set.uIoc_of_le (by linarith : -r ≤ r)] at hv
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (hn v ⟨hv.1.le,hv.2⟩) (abs_nonneg _)
    · exact (hk.abs.mul continuous_const).intervalIntegrable _ _
    · filter_upwards with v hv
      simpa only [mul_zero] using (h (u+v)).const_mul (k v)
  simpa using hm

def AsymBound (F : ℕ → ℝ → ℝ) (B : ℝ) :=
  ∀ u ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |F n u| ≤ B+ε

set_option maxHeartbeats 1000000 in
lemma avg_reduce {F : ℕ → ℝ → ℝ} (hf : ∀ n, Continuous (F n))
    (hb : ∃ C : ℝ, ∀ u, ∀ᶠ n in atTop, ∀ x ∈ Set.Icc (-b) b, |F n (u+x)| ≤ C)
    {B : ℝ} (hp : 0 ≤ B) (h : AsymBound F B) :
    AsymBound (fun n => avg b exp (F n)) (3/2*B) := by
  intro u ε he
  let H n x := max (|F n x| - B) 0
  have hH (n) : Continuous (H n) := by have := hf n; unfold H; fun_prop
  have ht (x) : Tendsto (fun n => H n x) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hd
    filter_upwards [h x (δ/2) (half_pos hd)] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ H n x from le_max_right _ _)]
    exact max_lt (by linarith) hd
  obtain ⟨C,hC⟩ := hb
  have hm := avg_null continuous_exp bpos hH u (by
    refine ⟨|C|,?_⟩
    filter_upwards [hC u] with n hn x hx
    rw [abs_of_nonneg (show 0 ≤ H n _ from le_max_right _ _)]
    exact max_le (by linarith [hn x hx,le_abs_self C]) (abs_nonneg _)) ht
  filter_upwards [hm.eventually (ge_mem_nhds he)] with n hn
  have hb' : -b ≤ b := by linarith [bpos]
  have hc := hf n
  have hd := hH n
  have hi (v : ℝ) : |exp v * F n (u+v)| ≤ exp v*B + exp v * H n (u+v) := by
    rw [abs_mul,abs_of_pos (exp_pos v),← mul_add]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp (le_max_left _ _)) (exp_pos _).le
  apply (intervalIntegral.abs_integral_le_integral_abs hb').trans
  refine (intervalIntegral.integral_mono_on hb'
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) (fun v _ => hi v)).trans ?_
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_mul_const,exp_band]
  exact add_le_add_right hn _

set_option maxHeartbeats 1000000 in
lemma Probe.test_limit {f : ℝ → ℝ} (p : Probe f) (h : LocalData)
    {t : ℝ} (ht : 0 < t) (u : ℝ) :
    Tendsto (fun X => smooth X t f u) atTop (𝓝 (t * ∫ x, f x)) := by
  let F (X : ℕ) := err X t f
  let J (X : ℕ) := err X t G
  obtain ⟨C,hC,hC'⟩ := err_bound ht p.pos p.cont
    (fun x hx => (p.cut x hx).1) bpos
  obtain ⟨D,_,hD⟩ := err_bound ht bpos Gcts G_within p.pos
  have hj (v) : Tendsto (fun X => avg p.A p.oper (J X) v) atTop (𝓝 0) :=
    avg_null p.oper_cts p.pos (fun X => err_cts Gcts X t) v ⟨D,hD v⟩ (data_err h ht)
  have hi (m : ℕ) : AsymBound F ((4/5)^m*C) := by
    induction m with
    | zero =>
      intro v ε he
      filter_upwards [hC' v] with n hn
      have hh := hn 0 ⟨neg_nonpos.mpr bpos.le,bpos.le⟩
      rw [add_zero] at hh
      rw [pow_zero,one_mul]
      exact hh.trans (le_add_of_nonneg_right he.le)
    | succ m ih =>
      have ha := avg_reduce (F:=F) (fun n => err_cts p.cont n t) ⟨C,hC'⟩
        (B:=(4/5)^m*C) (by positivity) ih
      intro v ε he
      filter_upwards [ha v ε he,Metric.tendsto_nhds.mp (hj v) _ he] with X hx hy
      rw [Real.dist_eq,sub_zero] at hy
      have hh := abs_sub (2 * avg b exp (F X) v) (avg p.A p.oper (J X) v)
      unfold F J at *
      rw [← p.balance,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<15/4),
        abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
      rw [pow_succ]
      linarith
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤4/5) (by norm_num)).mul_const C
  rw [zero_mul] at hz
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨m,hm⟩ := (hz.eventually (gt_mem_nhds (half_pos he))).exists
  filter_upwards [hi m u (ε/2) (half_pos he)] with X hx
  rw [Real.dist_eq]
  exact hx.trans_lt (by linarith)

set_option maxHeartbeats 1000000 in
lemma bump_int (f : ContDiffBump (0:ℝ)) :
    2*f.rIn ≤ (∫ v : ℝ, f v) ∧ (∫ v : ℝ, f v) ≤ 2*f.rOut := by
  have hp := f.rIn_pos
  have hq := f.rIn_lt_rOut
  constructor
  · refine le_trans ?_ (setIntegral_le_integral (s:=Set.Icc (-f.rIn) f.rIn)
      f.integrable (ae_of_all _ fun _ => f.nonneg))
    have h : (∫ v in Set.Icc (-f.rIn) f.rIn, f v) =
        ∫ _ in Set.Icc (-f.rIn) f.rIn, (1:ℝ) := by
      refine setIntegral_congr_fun measurableSet_Icc fun v hv => f.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
      exact abs_le.mpr hv
    rw [h,setIntegral_const,volume_real_Icc,smul_eq_mul,max_eq_left (by linarith)]
    linarith
  rw [← compact_int (hp.trans hq) (f:=f) (by
    intro x hx
    exact f.zero_of_le_dist (by simpa [Real.dist_eq] using hx))]
  have h := intervalIntegral.integral_mono_on (by linarith : -f.rOut ≤ f.rOut)
    (f.continuous.intervalIntegrable (μ:=volume) _ _) (intervalIntegrable_const (c:=(1:ℝ)))
    (fun _ _ => f.le_one)
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  linarith

lemma bump_limit (h : LocalData) {t : ℝ} (ht : 0 < t) (f : ContDiffBump (0:ℝ)) (u : ℝ) :
    Tendsto (fun X => smooth X t f u) atTop (𝓝 (t*∫ x : ℝ, f x)) := by
  have hf : ContDiff ℝ 2 (f : ℝ → ℝ) := f.contDiff
  obtain ⟨p⟩ := probe_of_smooth hf f.hasCompactSupport
  exact p.test_limit h ht _

set_option maxHeartbeats 1000000 in
lemma data_local (h : LocalData) : LocalGap := by
  intro t ht x y hxy
  let r := (y-x)/2
  let u := (y+x)/2
  have hx : x = u-r := by unfold u r; ring
  have hy : y = u+r := by unfold u r; ring
  have hr : 0 < r := half_pos (sub_pos.mpr hxy)
  rw [tendsto_order]
  constructor
  · intro z hz
    obtain ⟨s,hs,hs'⟩ := exists_between (max_lt hr
      (show z/(2*t)<r from (div_lt_iff₀ (by positivity)).mpr (by unfold r; linarith)))
    obtain ⟨hs₁,hs₂⟩ := max_lt_iff.mp hs
    let f : ContDiffBump (0:ℝ) := ⟨s,r,hs₁,hs'⟩
    have hz' : z < t*∫ v : ℝ, f v := by
      have hh : 2*s ≤ ∫ v : ℝ, f v := (bump_int f).1
      linarith [(div_lt_iff₀ (by positivity : 0<2*t)).mp hs₂,mul_le_mul_of_nonneg_left hh ht.le]
    filter_upwards [eventually_gt_atTop 1,(bump_limit h ht f u).eventually (lt_mem_nhds hz')]
      with X hn hh
    apply hh.trans_le
    have hw : Within r f := fun x hx => f.zero_of_le_dist (by
      rw [Real.dist_eq,sub_zero]; exact hx)
    rw [smooth_slab hw,hx,hy,loadF,stock]
    exact sum_le_sum fun p _ => by
      rw [smul_eq_mul]
      exact mul_le_of_le_one_right (weight_pos hn p).le f.le_one
  · intro z hz
    obtain ⟨s,hs,hs'⟩ := exists_between (show r<z/(2*t) from
      (lt_div_iff₀ (by positivity)).mpr (by unfold r; linarith))
    let f : ContDiffBump (0:ℝ) := ⟨r,s,hr,hs⟩
    have hz' : t*(∫ v : ℝ, f v) < z := by
      have hh : (∫ v : ℝ, f v) ≤ 2*s := (bump_int f).2
      linarith [(lt_div_iff₀ (by positivity : 0<2*t)).mp hs',mul_le_mul_of_nonneg_left hh ht.le]
    filter_upwards [eventually_gt_atTop 1,(bump_limit h ht f u).eventually (gt_mem_nhds hz')]
      with X hn hh
    refine lt_of_le_of_lt ?_ hh
    unfold smooth stock
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=slab (scaled X t) (base X) x y) (filter_subset _ _)
      (fun p _ _ => mul_nonneg (weight_pos hn p).le f.nonneg))
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hl,hu⟩ := (mem_filter.mp hp).2
    rw [f.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
      change |base X p-u| ≤ r
      exact abs_le.mpr ⟨by linarith,by linarith⟩),mul_one]

end
end PairScale
