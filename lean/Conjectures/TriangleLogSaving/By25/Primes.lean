import Mathlib
import Conjectures.TriangleLogSaving.By25.Frequency

namespace PairScale
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
open Real
open scoped ComplexConjugate

/- A local-to-global criterion. We will use it to transfer cumulative
   distributions under slowly varying changes in both coordinates. -/
set_option maxHeartbeats 1000000 in
lemma subdivide {P : ℝ → ℝ → Prop} {a b d : ℝ} (hab : a < b) (hd : 0 < d)
    (h₁ : ∀ x y, a ≤ x → x < y → y ≤ b → y-x < d → P x y)
    (h₂ : ∀ x y z, a ≤ x → x < y → y < z → z ≤ b → P x y → P y z → P x z) : P a b := by
  have aux (n : ℕ) : ∀ x y, a ≤ x → x < y → y ≤ b → y-x < n*d → P x y := by
    induction n with
    | zero => intros; norm_num at *; linarith
    | succ n ih =>
      intro x y hx hxy hy he
      rw [Nat.cast_succ,add_mul,one_mul] at he
      by_cases hl : y-x < d
      · exact h₁ _ _ hx hxy hy hl
      have hn : 1 ≤ n := by
        by_contra! hn
        rw [show n = 0 by omega,Nat.cast_zero,zero_mul] at he
        linarith
      have hn' : d ≤ n*d := le_mul_of_one_le_left hd.le (by exact_mod_cast hn)
      let z := (x+y)/2
      have hxz : x < z := by unfold z; linarith
      have hzy : z < y := by unfold z; linarith
      exact h₂ x z y hx hxz hzy hy
        (ih x z hx hxz (hzy.le.trans hy) (by unfold z; linarith))
        (ih z y (hx.trans hxz.le) hzy hy (by unfold z; linarith))
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/d)
  exact aux n _ _ le_rfl hab le_rfl ((div_lt_iff₀ hd).mp hn)

abbrev Joined {E : Type} [Add E] (f : ℝ → ℝ → E) :=
  ∀ x y z, x < y → y < z → f x z = f x y + f y z

set_option maxHeartbeats 1000000 in
lemma mesh_limit {E : Type} [NormedAddCommGroup E] {a b : ℝ} (hab : a < b)
    {f : ℕ → ℝ → ℝ → E} {g : ℝ → ℝ → E}
    (hf : ∀ n, Joined (f n)) (hg : Joined g)
    (h : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ x y, a ≤ x → x < y → y ≤ b →
      y-x < d → ∀ᶠ n in atTop, ‖f n x y - g x y‖ ≤ ε*(y-x)) :
    Tendsto (fun n => f n a b) atTop (𝓝 (g a b)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let q := ε/2/(b-a)
  obtain ⟨d,hd,hs⟩ := h q (by unfold q; exact div_pos (half_pos hε) (sub_pos.mpr hab))
  have ha : ∀ᶠ n in atTop, ‖f n a b - g a b‖ ≤ q*(b-a) := by
    refine subdivide (P:=fun x y => ∀ᶠ n in atTop, ‖f n x y - g x y‖ ≤ q*(y-x))
      hab hd hs ?_
    intro x y z _ hxy hyz _ h₁ h₂
    filter_upwards [h₁,h₂] with n hn hm
    rw [hf n x y z hxy hyz,hg x y z hxy hyz,add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add hn hm).trans (by apply le_of_eq; ring))
  filter_upwards [ha] with n hn
  rw [dist_eq_norm]
  exact hn.trans_lt (by unfold q; rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne']; linarith)

section Slice
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def slab (S : Finset ι) (t : ι → ℝ) (x y : ℝ) :=
  S.filter fun i => x < t i ∧ t i ≤ y

lemma slab_join (S : Finset ι) (t : ι → ℝ) (w : ι → E) :
    Joined (fun x y => ∑ i ∈ slab S t x y, w i) := by
  intro x y z hxy hyz
  have he : slab S t x z = slab S t x y ∪ slab S t y z := by
    ext i
    simp only [slab,mem_filter,mem_union]
    grind
  dsimp only
  rw [he,sum_union]
  exact disjoint_left.mpr fun i hi hi' =>
    ((mem_filter.mp hi).2.2).not_gt (mem_filter.mp hi').2.1

def stock (S : Finset ι) (t w : ι → ℝ) (x y : ℝ) :=
  ∑ i ∈ slab S t x y, w i

def loadF (S : Finset ι) (t w : ι → ℝ) (f : ℝ → E) (x y : ℝ) :=
  ∑ i ∈ slab S t x y, w i • f (t i)
end Slice

section Slice
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S : ℕ → Finset ι} {t w : ℕ → ι → ℝ} {a b c : ℝ}

lemma loadF_diff {S : Finset ι} {t w : ι → ℝ} {x y D : ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (f h : ℝ → E)
    (he : ∀ v ∈ Set.Ioc x y, ‖f v - h v‖ ≤ D) :
    ‖loadF S t w f x y - loadF S t w h x y‖ ≤ stock S t w x y * D := by
  rw [loadF,loadF,stock,← sum_sub_distrib,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (hw _ hi)]
  exact mul_le_mul_of_nonneg_left (he _ hi') (hw _ hi)

def Cumul (S : ℕ → Finset ι) (t w : ℕ → ι → ℝ) (c : ℝ) :=
  ∀ x y, x < y → Tendsto (fun n => stock (S n) (t n) (w n) x y) atTop (𝓝 (c*(y-x)))

set_option maxHeartbeats 1000000 in
lemma Cumul.weak (hw : ∀ᶠ n in atTop, ∀ i ∈ S n, 0 ≤ w n i) (hc : 0 ≤ c)
    (hs : Cumul S t w c) {f : ℝ → E} (hf : Continuous f) (hab : a < b) :
    Tendsto (fun n => loadF (S n) (t n) (w n) f a b) atTop
      (𝓝 (c • ∫ x in a..b, f x)) := by
  refine mesh_limit (f:=fun n => loadF (S n) (t n) (w n) f)
    (g:=fun x y => c • ∫ z in x..y, f z) hab
    (fun n => slab_join _ _ (fun i => w n i • f (t n i))) ?_ ?_
  · intro x y z _ _
    dsimp only
    rw [← smul_add,intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable x y) (hf.intervalIntegrable y z)]
  intro ε hε
  let q := ε / (2*(c+1))
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨d,hd,hd'⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hf.continuousOn (s:=Set.Icc a b))) q hq
  refine ⟨d,hd,?_⟩
  intro x y hx hxy hy hlen
  have hw' (v) (hv : v ∈ Set.Ioc x y) : ‖f v - f x‖ ≤ q := by
    rw [← dist_eq_norm]
    exact (hd' v ⟨hx.trans hv.1.le,hv.2.trans hy⟩ x ⟨hx,hxy.le.trans hy⟩ (by
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hv.1)]; linarith [hv.2])).le
  have hi : ‖c • (∫ z in x..y, f z) - (c*(y-x)) • f x‖ ≤ c * (q * (y-x)) := by
    rw [mul_smul,← smul_sub,← intervalIntegral.integral_const (a:=x) (b:=y) (f x),
      ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
      norm_smul, Real.norm_of_nonneg hc]
    apply mul_le_mul_of_nonneg_left _ hc
    simpa only [abs_of_pos (sub_pos.mpr hxy)] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun z => f z-f x) (a:=x)
        (b:=y) (C:=q) (by rw [Set.uIoc_of_le hxy.le]; exact hw'))
  have hlim := hs x y hxy
  have hq' := mul_pos hq (sub_pos.mpr hxy)
  filter_upwards [hw,hlim.eventually (ge_mem_nhds (by
    nlinarith : c*(y-x) < (c+1)*(y-x))),
    Metric.tendsto_nhds.mp (hlim.smul_const (f x)) _ hq'] with n hn hn' hb'
  have hu := loadF_diff (t:=t n) hn f (fun _ => f x) hw'
  rw [show loadF (S n) (t n) (w n) (fun _ => f x) x y =
    stock (S n) (t n) (w n) x y • f x by rw [stock,sum_smul]; rfl] at hu
  rw [dist_eq_norm] at hb'
  rw [norm_sub_rev] at hi
  have hs₁ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hb'.le hi)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hu hs₁).trans ?_)
  have hqeq : q*(2*(c+1)) = ε := div_mul_cancel₀ _ (by positivity)
  linarith [congrArg (· * (y-x)) hqeq,mul_le_mul_of_nonneg_right hn' hq.le]
end Slice

lemma param_uniform {E F : Type} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {K : Set E} (hK : IsCompact K) {f : ℝ → E → F}
    (hf : Continuous (fun p : ℝ × E => f p.1 p.2)) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ x, |x| < d → ∀ v ∈ K, dist (f 0 v) (f x v) < ε := by
  have hk := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).prod hK
  obtain ⟨d,hd,hm⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hf.continuousOn) ε he
  refine ⟨min d 1,lt_min hd one_pos,?_⟩
  intro x hx v hv
  obtain ⟨hx,hu⟩ := lt_min_iff.mp hx
  exact hm (0,v) ⟨⟨by norm_num,zero_le_one⟩,hv⟩ (x,v) ⟨abs_le.mp hu.le,hv⟩
    (by rw [Prod.dist_eq]; simpa using (max_lt hx hd))

set_option maxHeartbeats 1000000 in
lemma Cumul.vary {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S : ℕ → Finset ι} {t w : ℕ → ι → ℝ} {a b c : ℝ}
    (hw : ∀ᶠ n in atTop, ∀ i ∈ S n, 0 ≤ w n i) (hc : 0 ≤ c)
    (hs : Cumul S t w c) {f : ℝ → ℝ → E}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (hab : a < b)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => loadF (S n) (t n) (w n) (f (u n)) a b) atTop
      (𝓝 (c • ∫ x in a..b, f 0 x)) := by
  have hf0 : Continuous (f 0) := hf.comp (continuous_const.prodMk continuous_id)
  apply (hs.weak hw hc hf0 hab).congr_dist
  obtain ⟨C,hC⟩ := Unif.of_limit (hs a b hab)
  rw [Metric.tendsto_nhds]
  intro ε he
  let D := ε/(|C|+1)
  have hp : 0 < D := by unfold D; positivity
  obtain ⟨d,hd,h⟩ := param_uniform (f:=f) (isCompact_Icc (a:=a) (b:=b)) hf hp
  filter_upwards [hw,hC,Metric.tendsto_nhds.mp hu _ hd] with n hn hn' hv
  rw [Real.dist_eq,sub_zero] at hv
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_eq_norm]
  refine (loadF_diff hn (f 0) (f (u n)) (fun x hx => ?_)).trans_lt
    ((mul_le_mul_of_nonneg_right hn' hp.le).trans_lt ?_)
  · simpa only [dist_eq_norm] using (h _ hv x ⟨hx.1.le,hx.2⟩).le
  · calc
      _ < (|C|+1)*D := mul_lt_mul_of_pos_right ((le_abs_self _).trans_lt (lt_add_one _)) hp
      _ = ε := mul_div_cancel₀ _ (by positivity)

/- The two scales used for prime counts and frequency. -/
def lg (X : ℕ) := log X
def scale (X : ℕ) := (X:ℝ) / lg X
def loc (X p : ℕ) := log ((p:ℝ)/X)
def pool (X : ℕ) := (X*X).primesLE

lemma lg_top : Tendsto lg atTop atTop := Gap17.log_grows
lemma scale_top : Tendsto scale atTop atTop := by
  refine ((tendsto_exp_div_pow_atTop 1).comp lg_top).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hx
  change exp (log X)/(lg X)^1 = scale X
  rw [exp_log (by positivity : (0:ℝ)<X),pow_one,scale]

lemma lg_pos {X : ℕ} (h : 1 < X) : 0 < lg X := log_pos (by exact_mod_cast h)
lemma scale_pos {X : ℕ} (h : 1 < X) : 0 < scale X :=
  div_pos (by positivity) (lg_pos h)
lemma loc_lg {X p : ℕ} (hx : 0 < X) (hp : 0 < p) :
    loc X p = lg p - lg X := log_div (by positivity) (by positivity)
lemma loc_exp {X p : ℕ} (hx : 0 < X) (hp : 0 < p) :
    exp (loc X p) = p/(X:ℝ) := exp_log (by positivity)

lemma log_ratio {f : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : Tendsto (fun X => f X/X) atTop (𝓝 a)) :
    Tendsto (fun X => log (f X)/lg X) atTop (𝓝 1) := by
  have hh := (hf.log ha.ne').div_atTop lg_top
  rw [show (1:ℝ) = 0+1 by norm_num]
  apply (hh.add_const 1).congr'
  filter_upwards [eventually_gt_atTop 1,hf.eventually (lt_mem_nhds ha)] with X hx hp
  have hn : 0 < f X := by simpa using (lt_div_iff₀ (by positivity : (0:ℝ)<X)).mp hp
  rw [log_div hn.ne' (by positivity),sub_div]
  simp [lg,(lg_pos hx).ne',show log X ≠ 0 from (lg_pos hx).ne']

set_option maxHeartbeats 1000000 in
lemma time_lg {l : ℝ} (hl : 0 < l) :
    Tendsto (fun X => log (l*scale X) / lg X) atTop (𝓝 1) := by
  have hh := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp lg_top)
  have h₁ := (tendsto_const_nhds (x:=log l)).div_atTop lg_top
  have h₂ := (h₁.add_const 1).sub hh
  rw [zero_add,sub_zero] at h₂
  apply h₂.congr'
  filter_upwards [eventually_gt_atTop 1] with X hx
  rw [log_mul hl.ne' (scale_pos hx).ne',scale,log_div (by positivity) (lg_pos hx).ne',add_div,sub_div]
  change _ = log l/lg X + (lg X/lg X-log (lg X)/lg X)
  rw [div_self (lg_pos hx).ne']
  dsimp
  ring

def zoom (a : ℝ) (X : ℕ) := ⌊a*X⌋₊

lemma zoom_top {a : ℝ} (ha : 0 < a) : Tendsto (zoom a) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha)

lemma zoom_lim {a : ℝ} (ha : 0 < a) :
    Tendsto (fun X => (zoom a X:ℝ) / X) atTop (𝓝 a) := by
  have h := (tendsto_const_nhds (x:=a)).sub
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with X hx
    rw [le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity)]
    exact (Nat.sub_one_lt_floor _).le
  · filter_upwards [eventually_gt_atTop 0] with X hx
    exact (div_le_iff₀ (by positivity : (0:ℝ)<X)).mpr (Nat.floor_le (by positivity))

lemma zoom_scale {a : ℝ} (ha : 0 < a) :
    Tendsto (fun X => scale (zoom a X) / scale X) atTop (𝓝 a) := by
  have h := (zoom_lim ha).div (log_ratio ha (zoom_lim ha)) one_ne_zero
  rw [div_one] at h
  exact h.congr fun _ => div_div_div_comm ..

def Surrounded (f : ℕ → ℝ) (c d : ℝ) :=
  ∃ (l r : ℕ → ℝ) (A B : ℝ), Tendsto l atTop (𝓝 A) ∧ Tendsto r atTop (𝓝 B) ∧
    c*d*exp (-d) ≤ A ∧ B ≤ c*d*exp d ∧ ∀ᶠ n in atTop, l n ≤ f n ∧ f n ≤ r n

set_option maxHeartbeats 1000000 in
lemma mesh_flat {f : ℕ → ℝ → ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ n, Joined (f n))
    (h : ∀ x y, x < y → Surrounded (fun n => f n x y) c (y-x)) (a b : ℝ) (hab : a < b) :
    Tendsto (fun n => f n a b) atTop (𝓝 (c*(b-a))) := by
  refine mesh_limit (g:=fun x y => c*(y-x)) hab hf (by intro x y z _ _; ring) ?_
  intro ε he
  have ht : Tendsto (fun v : ℝ => c*exp v) (𝓝 0) (𝓝 c) := by
    simpa using (continuous_exp.tendsto 0).const_mul c
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp ht ε he)
  refine ⟨d,hd,?_⟩
  intro x y _ hxy _ hl
  have hp := sub_pos.mpr hxy
  have h₁ : c - ε < c * exp (-(y-x)) := by
    have hh := hd' (y:=-(y-x)) (by rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos hp]; exact hl)
    rw [Real.dist_eq] at hh
    linarith [(abs_lt.mp hh).1]
  have h₂ : c * exp (y-x) < c + ε := by
    have hh := hd' (y:=y-x) (by simpa [Real.dist_eq,abs_of_pos hp] using hl)
    rw [Real.dist_eq] at hh
    linarith [(abs_lt.mp hh).2]
  obtain ⟨l,r,A,B,ha,hb,hm,hn,hr⟩ := h _ _ hxy
  have hu : c*(y-x)-ε*(y-x) < A := by linarith [mul_lt_mul_of_pos_right h₁ hp]
  have hv : B < c*(y-x)+ε*(y-x) := by linarith [mul_lt_mul_of_pos_right h₂ hp]
  filter_upwards [hr,ha.eventually (le_mem_nhds hu),hb.eventually (ge_mem_nhds hv)]
    with n hn ha hb
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [hn.1],by linarith [hn.2]⟩

lemma exp_secant (x y : ℝ) :
    exp x * (y-x) ≤ exp y - exp x ∧ exp y - exp x ≤ exp y * (y-x) := by
  have h (u v : ℝ) := mul_le_mul_of_nonneg_left (add_one_le_exp (v-u)) (exp_pos u).le
  simp only [← exp_add,add_sub_cancel] at h
  constructor <;> linarith [h x y,h y x]

set_option maxHeartbeats 1000000 in
lemma log_cumul {ι : Type} {S : ℕ → Finset ι} {t w : ℕ → ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hw : ∀ᶠ n in atTop, ∀ i ∈ S n, 0 ≤ w n i)
    (h : ∀ x y, x < y →
      Tendsto (fun n => stock (S n) (t n) (w n) x y) atTop (𝓝 (c*(exp y-exp x)))) :
    Cumul S t (fun n i => exp (-(t n i))*w n i) c := by
  refine mesh_flat (f:=fun n => stock (S n) (t n) (fun i => exp (-(t n i))*w n i)) hc
    (fun _ => slab_join _ _ _) ?_
  intro x y hxy
  refine ⟨_,_,_,_,(h x y hxy).const_mul (exp (-y)),(h x y hxy).const_mul (exp (-x)),
    ?_,?_,?_⟩
  · rw [show -(y-x) = -y+x by ring,exp_add]
    linarith [mul_le_mul_of_nonneg_left (exp_secant x y).1 (mul_nonneg (exp_pos (-y)).le hc)]
  · rw [show y-x = -x+y by ring,exp_add]
    linarith [mul_le_mul_of_nonneg_left (exp_secant x y).2 (mul_nonneg (exp_pos (-x)).le hc)]
  filter_upwards [hw] with n hn
  unfold stock
  rw [mul_sum,mul_sum]
  constructor
  · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (neg_le_neg (mem_filter.mp hi).2.2)) (hn _ (mem_filter.mp hi).1)
  · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (neg_le_neg (mem_filter.mp hi).2.1.le)) (hn _ (mem_filter.mp hi).1)

lemma pnt_zoom {a : ℝ} (ha : 0 < a) :
    Tendsto (fun X => ((zoom a X).primeCounting:ℝ) / scale X) atTop (𝓝 a) := by
  have h := (Gap17.pnt.comp (zoom_top ha)).mul (zoom_scale ha)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [(zoom_top ha).eventually_gt_atTop 1] with X hx
  have hn : (zoom a X:ℝ) ≠ 0 := by positivity
  have hm := (lg_pos hx).ne'
  change _ * lg (zoom a X) / (zoom a X) * ((zoom a X:ℝ) / lg (zoom a X) / scale X) = _
  rw [← mul_div_assoc,← mul_div_assoc,div_mul_cancel₀ _ hn,mul_div_cancel_right₀ _ hm]

lemma loc_le_zoom {X p : ℕ} (hx : 0 < X) (hp : 0 < p) (a : ℝ) :
    loc X p ≤ a ↔ p ≤ zoom (exp a) X := by
  rw [← exp_le_exp,loc_exp hx hp,div_le_iff₀ (by positivity),zoom,Nat.le_floor_iff
    (by positivity)]

set_option maxHeartbeats 1000000 in
lemma prime_stock (x y : ℝ) (hxy : x < y) :
    Tendsto (fun X => stock (pool X) (loc X) (fun _ => (scale X)⁻¹) x y)
      atTop (𝓝 (1*(exp y-exp x))) := by
  rw [one_mul]
  apply ((pnt_zoom (exp_pos y)).sub (pnt_zoom (exp_pos x))).congr'
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (exp y)] with X hx hX
  let S := slab (pool X) (loc X) x y
  have hu : zoom (exp y) X ≤ X*X := by
    exact_mod_cast (Nat.floor_le (show 0 ≤ exp y * X by positivity)).trans
      (mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg X))
  have he : S ∪ (zoom (exp x) X).primesLE = (zoom (exp y) X).primesLE := by
    ext p
    simp only [S,slab,pool,mem_union,mem_filter,Nat.mem_primesLE]
    by_cases hp : Nat.Prime p
    · rw [← loc_le_zoom hx hp.pos,← loc_le_zoom hx hp.pos y]
      have : loc X p ≤ y → p ≤ X*X := fun h => ((loc_le_zoom hx hp.pos y).mp h).trans hu
      grind
    · simp [hp]
  have hd : Disjoint S (zoom (exp x) X).primesLE := by
    refine disjoint_left.mpr fun p hp h => ?_
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp h
    exact (mem_filter.mp hp).2.1.not_ge ((loc_le_zoom hx hpr.pos x).mpr hle)
  have hn := card_union_of_disjoint hd
  rw [he,Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at hn
  rw [hn,Nat.cast_add,add_div,add_sub_cancel_right,stock,sum_const,nsmul_eq_mul,div_eq_mul_inv]

def sieveWeight (X p : ℕ) := exp (-(loc X p)) * (scale X)⁻¹

lemma prime_cumul : Cumul pool loc sieveWeight 1 :=
  log_cumul (w:=fun X _ => (scale X)⁻¹) zero_le_one (by
    filter_upwards [scale_top.eventually_gt_atTop 0] with n hn i _
    exact inv_nonneg.mpr hn.le) prime_stock

lemma stock_nn : ∀ᶠ X in atTop, ∀ p ∈ pool X, 0 ≤ sieveWeight X p := by
  filter_upwards [scale_top.eventually_gt_atTop 0] with X hx p _
  unfold sieveWeight
  positivity

def scope (u : ℝ) (X : ℕ) := slab (pool X) (loc X) (u-b) (u+b)
def angle (u : ℝ) (X p : ℕ) := loc X p - u
def amp (u v t : ℝ) := (1 + v*t) * exp (-t/2) * g (t-u)
def ampX (u : ℝ) (X p : ℕ) := amp u (lg X)⁻¹ (loc X p)
def fieldX (u : ℝ) (X : ℕ) := raw (scale X) (scope u X) (ampX u X) (angle u X)

lemma scope_def {u : ℝ} {X p : ℕ} :
    p ∈ scope u X ↔ p ∈ pool X ∧ u-b < loc X p ∧ loc X p ≤ u+b := mem_filter

lemma scope_prime {u : ℝ} {X p : ℕ} (h : p ∈ scope u X) : Nat.Prime p :=
  (Nat.mem_primesLE.mp (scope_def.mp h).1).2

lemma amp_cts (u : ℝ) : Continuous (fun p : ℝ × ℝ => amp u p.1 p.2) := by
  unfold amp
  have := gcts
  fun_prop

lemma amp_eq {X p : ℕ} (hx : 1 < X) (hp : 0 < p) (u : ℝ) :
    ampX u X p = lg p / lg X * exp (-loc X p/2) * g (angle u X p) := by
  have he : 1+(lg X)⁻¹*loc X p = lg p/lg X := by
    rw [loc_lg (by omega) hp]
    field_simp [(lg_pos hx).ne']
    <;> ring
  rw [ampX,amp,he,angle]

lemma amp_nn (u : ℝ) : ∀ᶠ X in atTop, ∀ p ∈ scope u X, 0 ≤ ampX u X p := by
  filter_upwards [eventually_gt_atTop 1] with X hx p hp
  have h := scope_prime hp
  rw [amp_eq hx h.pos]
  exact mul_nonneg (mul_nonneg (div_nonneg (lg_pos h.one_lt).le (lg_pos hx).le)
    (exp_pos _).le) (gnn _)

lemma window_shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ) (f : ℝ → E) :
    (∫ x in (u-b)..(u+b), f (x-u)) = ∫ v in Set.Icc (-b) b, f v := by
  rw [intervalIntegral.integral_comp_sub_right f u,show u-b-u = -b by ring,add_sub_cancel_left,
    intervalIntegral.integral_of_le (by linarith [bpos] : -b ≤ b),
    integral_Icc_eq_integral_Ioc]

set_option maxHeartbeats 1000000 in
lemma diag_limit (u : ℝ) :
    Tendsto (fun X => diag (scale X) (scope u X) (ampX u X)) atTop (𝓝 ig) := by
  let f (v t : ℝ) := (1 + v*t)^2 * g (t-u)^2
  have hc : Continuous (fun p : ℝ × ℝ => f p.1 p.2) := by
    unfold f
    have := gcts
    fun_prop
  have hh := prime_cumul.vary stock_nn zero_le_one (f:=f) hc
    (by linarith [bpos] : u-b < u+b) lg_top.inv_tendsto_atTop
  have he : (∫ x in (u-b)..(u+b), f 0 x) = ig := by
    simpa [f] using (window_shift u (fun x => g x ^ 2)).trans ig_integral
  rw [one_smul,he] at hh
  apply hh.congr
  intro X
  rw [loadF,diag,scope,sum_div]
  apply sum_congr rfl
  intro p _
  rw [smul_eq_mul,sieveWeight,ampX,amp,mul_pow,mul_pow,← exp_nat_mul]
  push_cast
  rw [show 2*(-loc X p/2) = -loc X p by ring]
  dsimp [f]
  ring

set_option maxHeartbeats 1000000 in
lemma field_limit (u : ℝ) (k : ℕ) :
    Tendsto (fun X => fieldX u X k) atTop (𝓝 ((√(exp u):ℂ)*coeff k)) := by
  let f (v t : ℝ) := ((1+v*t:ℝ):ℂ)* (exp (u/2):ℂ) *
    ((bell (t-u):ℂ)*cis k (t-u))
  have hc : Continuous (fun p : ℝ × ℝ => f p.1 p.2) := by
    have := bects
    unfold f cis
    fun_prop
  have hh := prime_cumul.vary stock_nn zero_le_one (f:=f) hc
    (by linarith [bpos] : u-b < u+b) lg_top.inv_tendsto_atTop
  have he : (∫ x in (u-b)..(u+b), f 0 x) = (√(exp u):ℂ)*coeff k := by
    have hv : (∫ v in Set.Icc (-b) b, (bell v:ℂ)*cis k v) = coeff k := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by simp [bell,b_outside hx]),coeff_harm,harm]
      simp only [cis,Int.cast_natCast]
    simp only [f,zero_mul,add_zero,Complex.ofReal_one,one_mul]
    rw [intervalIntegral.integral_const_mul,window_shift u (fun x => (bell x:ℂ)*cis k x),
      hv,exp_half]
  rw [one_smul,he] at hh
  apply hh.congr
  intro X
  rw [loadF,fieldX,raw,mix,scope,sum_div]
  apply sum_congr rfl
  intro p _
  have he' : exp (-loc X p)*exp (u/2)*exp ((loc X p-u)/2) = exp (-loc X p/2) := by
    rw [← exp_add,← exp_add]; congr 1; ring
  dsimp only [f]
  rw [Complex.real_smul,sieveWeight,bell,ampX,amp,angle,← he']
  simp only [Pi.inv_apply,Complex.ofReal_inv,Complex.ofReal_mul]
  ring

lemma centered_zero (U : ℕ → ℂ) : centered U 0 = 0 := by
  rw [centered,div_mul_cancel₀ _ coeff_ne,sub_self]

lemma freq_centered (R l : ℝ) (U : ℕ → ℂ) :
    freqPart R (powFreq (centered U)) l =
      ∑ k ∈ Icc 1 ⌊l*R⌋₊, Complex.normSq (centered U k) := by
  unfold freqPart
  have he : range (⌊l*R⌋₊+1) = insert 0 (Icc 1 ⌊l*R⌋₊) := by
    ext k
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [he,sum_insert (by simp),powFreq,centered_zero,map_zero,mul_zero,zero_add]
  exact sum_congr rfl fun i hi => by
    rw [powFreq,hw,ite_eq_right (by have := (mem_Icc.mp hi).1; omega),one_mul]

def window (u : ℝ) := (range (⌈2*exp u⌉₊+1)).filter fun p =>
  Nat.Prime p ∧ exp u < 2*p ∧ (p:ℝ) < 2*exp u
def beam (T u : ℝ) (p k : ℕ) :=
  let v := log ((p:ℝ)/exp u)
  let d := log p * g v / √((p:ℝ)*T*log T*ig)
  (d:ℂ) * (cis k v - coeff k / coeff 0)
def energy (T u : ℝ) := ∑ k ∈ Icc 1 ⌊T⌋₊, Complex.normSq (∑ p ∈ window u, beam T u p k)
def focus (u : ℝ) (X : ℕ) := log (exp u*X)

lemma focus_exp (u : ℝ) {X : ℕ} (hx : 0 < X) : exp (focus u X) = exp u * X :=
  exp_log (by positivity)

lemma focus_angle (u : ℝ) {X p : ℕ} (hx : 0 < X) (hp : 0 < p) :
    log ((p:ℝ)/exp (focus u X)) = angle u X p := by
  rw [focus_exp u hx,show (p:ℝ)/(exp u*X)=p/X/exp u by ring,
    log_div (by positivity) (exp_pos _).ne',log_exp]
  rfl

lemma focus_in (u : ℝ) {p X : ℕ} (hx : 0 < X) (hp : 0 < p) :
    (u-b < loc X p ↔ exp (focus u X) < 2*p) ∧
      (loc X p < u+b ↔ (p:ℝ) < 2*exp (focus u X)) := by
  have hX : 0 < (X:ℝ) := by positivity
  rw [← exp_lt_exp,← exp_lt_exp (x:=loc X p),loc_exp hx hp,focus_exp u hx,
    exp_sub,exp_add,b,exp_log (by norm_num : (0:ℝ)<2),lt_div_iff₀ hX,
    div_lt_iff₀ hX]
  constructor <;> constructor <;> intro <;> linarith

lemma window_in (u : ℝ) {X : ℕ} (hx : 0 < X) (hy : 2*exp u ≤ X) :
    window (focus u X) ⊆ scope u X := by
  intro p hp
  obtain ⟨_,hp',h₁,h₂⟩ := mem_filter.mp hp
  obtain ⟨h₃,h₄⟩ := focus_in u hx hp'.pos
  refine scope_def.mpr ⟨Nat.mem_primesLE.mpr ⟨?_,hp'⟩,h₃.mpr h₁,(h₄.mpr h₂).le⟩
  rw [focus_exp u hx,← mul_assoc] at h₂
  exact_mod_cast h₂.le.trans (mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg X))

lemma amp_end {u : ℝ} {p X : ℕ} (hx : 0 < X)
    (hp : p ∈ scope u X) (hn : p ∉ window (focus u X)) : ampX u X p = 0 := by
  have hpr := scope_prime hp
  obtain ⟨_,h₁,h₂⟩ := scope_def.mp hp
  obtain ⟨h₃,h₄⟩ := focus_in u hx hpr.pos
  have he : loc X p = u+b := by
    refine h₂.eq_of_not_lt (fun h => hn ?_)
    have h' := h₄.mp h
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),hpr,h₃.mp h₁,h'⟩
    exact_mod_cast h'.le.trans (Nat.le_ceil _)
  rw [ampX,amp,he,add_sub_cancel_left,gout (le_abs_self b),mul_zero]

def adjust (X : ℕ) (T : ℝ) := √(X:ℝ)/√(T*log T*ig)

set_option maxHeartbeats 1000000 in
lemma coeff_amp {X p : ℕ} (hx : 1 < X) (hp : 0 < p) (T u : ℝ) :
    log p * g (angle u X p) / √((p:ℝ)*T*log T*ig) =
      adjust X T * (ampX u X p / scale X) := by
  have hl : 0 < lg X := lg_pos hx
  have hX : 0 < (X:ℝ) := by positivity
  have hp' : 0 < (p:ℝ) := by positivity
  rw [amp_eq hx hp,adjust,scale,show -loc X p/2 = -(loc X p/2) by ring,
    exp_neg,exp_half,loc_exp (by omega) hp,Real.sqrt_div hp'.le,
    show (p:ℝ)*T*log T*ig = p*(T*log T*ig) by ring,Real.sqrt_mul hp'.le]
  change lg p * _ / _ = _
  by_cases he : √(T*log T*ig) = 0
  · simp [he]
  field_simp
  <;> ring_nf
  <;> simp [sq_sqrt hX.le]

lemma mix_center (R : ℝ) (S : Finset ℕ) (A θ : ℕ → ℝ) (k : ℕ) :
    (∑ p ∈ S, ((A p / R:ℝ):ℂ) * (cis k (θ p) - coeff k / coeff 0)) =
      centered (raw R S A θ) k := by
  unfold centered raw mix
  simp only [Complex.ofReal_div,cis,Nat.cast_zero,neg_zero,zero_mul,Complex.exp_zero,
    mul_one,sum_div,sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun p _ => by ring

lemma beam_center (T u : ℝ) {X : ℕ} (hx : 1 < X) (hy : 2*exp u ≤ X) (k : ℕ) :
    (∑ p ∈ window (focus u X), beam T (focus u X) p k) =
      (adjust X T:ℂ) * centered (fieldX u X) k := by
  rw [fieldX,← mix_center,mul_sum]
  refine Eq.trans ?_ (sum_subset (window_in u (by omega) hy) ?_)
  · refine sum_congr rfl fun p hp => ?_
    have hpr := (mem_filter.mp hp).2.1
    dsimp only [beam]
    rw [focus_angle u (by omega) hpr.pos,coeff_amp hx hpr.pos,Complex.ofReal_mul,mul_assoc]
  · intro p hp hn
    simp [amp_end (by omega) hp hn]

lemma energy_eq {X : ℕ} (hx : 1 < X) {u : ℝ} (hy : 2*exp u ≤ X) (l : ℝ) :
    energy (l*scale X) (focus u X) = adjust X (l*scale X)^2 *
      freqPart (scale X) (powFreq (centered (fieldX u X))) l := by
  rw [energy,freq_centered,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [beam_center _ _ hx hy,Complex.normSq_mul,Complex.normSq_ofReal,pow_two]

set_option maxHeartbeats 1000000 in
lemma adjust_limit {l : ℝ} (hl : 0 < l) :
    Tendsto (fun X => adjust X (l*scale X)^2) atTop (𝓝 (ig*l)⁻¹) := by
  have hi := igpos
  have h := ((time_lg hl).const_mul (ig*l)).inv₀ (by positivity)
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1,(scale_top.const_mul_atTop hl).eventually_gt_atTop 1]
    with X hx ht
  have ht' := log_pos ht
  have hs := scale_pos hx
  have hh := lg_pos hx
  rw [adjust,div_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  rw [scale] at ht' ⊢
  field_simp
  <;> ring

set_option maxHeartbeats 1000000 in
lemma energy_part {l : ℝ} (hl : 0 < l) (u : ℝ) :
    Tendsto (fun X => energy (l*scale X) (focus u X)) atTop (𝓝 1) ↔
      Tendsto (fun X => freqPart (scale X) (powFreq (centered (fieldX u X))) l)
        atTop (𝓝 (ig*l)) := by
  have hp := mul_pos igpos hl
  have hh := adjust_limit hl
  have he : ∀ᶠ X : ℕ in atTop, 1 < X ∧ 2*exp u ≤ X :=
    (eventually_gt_atTop 1).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)
  constructor
  · intro h
    have ht := h.div hh (inv_ne_zero hp.ne')
    rw [one_div,inv_inv] at ht
    apply ht.congr'
    filter_upwards [he,hh.eventually_ne (inv_ne_zero hp.ne')] with X hx hn
    rw [Pi.div_apply,energy_eq hx.1 hx.2,mul_div_cancel_left₀ _ hn]
  · intro h
    have ht := hh.mul h
    rw [inv_mul_cancel₀ hp.ne'] at ht
    exact ht.congr' (he.mono fun X hx => (energy_eq hx.1 hx.2 _).symm)

def observed (u : ℝ) (X : ℕ) (f : ℝ → ℝ) :=
  off (scale X) (scope u X) (ampX u X) (angle u X) f
def CriticalAt (u : ℝ) :=
  ∀ l, 0 < l → Tendsto (fun X => energy (l*scale X) (focus u X)) atTop (𝓝 1)
def PoissonAt (u : ℝ) :=
  ∀ z, 0 < z → Tendsto (fun X => observed u X (ck z)) atTop (𝓝 (exp u*(π*mass)))

set_option maxHeartbeats 1000000 in
lemma critical_poisson (u : ℝ)
    (h : ∀ z, 0 < z → Unif (fun X => observed u X (ck z))) :
    CriticalAt u ↔ PoissonAt u := by
  have hu : Admissible scale (fun X => powFreq (fieldX u X)) := by
    simp only [fieldX,power_raw]
    exact gram_admissible scale_top (amp_nn u) (diag_limit u) h
  have h₁ := gram_criterion (θ:=angle u) scale_top (amp_nn u)
    (mul_nonneg (exp_pos u).le (mul_nonneg pi_pos.le mass_nn)) igpos.le (diag_limit u) h
  refine Iff.trans ?_ h₁
  unfold CriticalAt
  refine forall_congr' fun l => forall_congr' fun hl => ?_
  rw [energy_part hl,freq_center (exp_pos u).le hl scale_top hu (field_limit u)]
  simp only [fieldX,power_raw]

end
end PairScale
