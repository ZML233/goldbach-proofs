import Mathlib

namespace SignedHinges
noncomputable section
open Filter Finset Real MeasureTheory
open scoped Classical Topology



def up := fun (k : ℕ) (u : ℝ) (y : Fin k → ℝ) (i : Fin (k+1)) =>
    if h : i.val < k then y ⟨i.val,h⟩ else u - ∑ j, y j
def mass := fun (k : ℕ) (u : ℝ) (f : (Fin (k+1) → ℝ) → ℝ) (y : Fin k → ℝ) =>
    let x := up k u y
    if ∀ i, 0 < x i then f x / (((k+1).factorial:ℝ) * ∏ i, x i) else 0
def F := fun (k : ℕ) (x : Fin (k+1) → ℝ) (t : ℝ) =>
    ∑ J ∈ (Finset.univ : Finset (Fin (k+1))).powerset,
    (-1:ℝ)^J.card * max (t - ∑ i ∈ J, x i) 0

abbrev Ω := Σ n : ℕ, Fin n → ℝ
def inc (k : ℕ) (y : Fin k → ℝ) : Ω := ⟨k,y⟩

local instance fibers : MeasurableSpace Ω where
  MeasurableSet' s := ∀ n, MeasurableSet (inc n ⁻¹' s)
  measurableSet_empty _ := MeasurableSet.empty
  measurableSet_compl _ h n := (h n).compl
  measurableSet_iUnion f hf n := by
    rw [Set.preimage_iUnion]
    exact MeasurableSet.iUnion fun i => hf i n

lemma meas_inc (k : ℕ) : Measurable (inc k) := fun _ hs => hs k

def μ : Measure Ω := Measure.sum fun k => volume.map (inc k)

lemma slices {f : Ω → ℝ} (hf : Integrable f μ) :
    (∀ k, Integrable (fun y => f (inc k y))) ∧
    HasSum (fun k => ∫ y, f (inc k y)) (∫ w, f w ∂μ) := by
  have hi := (integrable_sum_measure_iff.mp hf).1
  refine ⟨fun k => (integrable_map_measure (hi k).aestronglyMeasurable
    (meas_inc k).aemeasurable).mp (hi k), ?_⟩
  convert hasSum_integral_measure hf using 1
  exact funext fun k => (integral_map (meas_inc k).aemeasurable
    (hi k).aestronglyMeasurable).symm
  rfl

def E (a z : ℝ) := exp (-a * z)

def wt (u : ℝ) (w : Ω) : ℝ := √(mass w.1 u (fun _ => 1) w.2)
def H (u s : ℝ) (w : Ω) := wt u w * F w.1 (up w.1 u w.2) s
lemma cont_E (a : ℝ) : Continuous (E a) := by unfold E; fun_prop

lemma primitive {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    (∫ z in Set.Icc 0 r, E a z) = (1 - E a r)/a := by
  unfold E
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr ha.ne'), integral_exp,
    mul_zero, exp_zero, smul_eq_mul]
  ring

lemma empty_diff (k : ℕ) (c : ℝ) :
    (∑ J ∈ (univ : Finset (Fin (k+1))).powerset, (-1:ℝ)^J.card * c) = 0 := by
  have h := prod_sub (fun _ : Fin (k+1) => (1:ℝ)) (fun _ => 1) univ
  rw [← sum_mul]
  simp only [prod_const_one, mul_one, sub_self, prod_const, card_univ,
    Fintype.card_fin, zero_pow (Nat.succ_ne_zero k)] at h
  rw [← h, zero_mul]

lemma no_mass {k : ℕ} (u : ℝ) (y : Fin k → ℝ) (h : ¬∀ i, 0 < up k u y i) :
    wt u (inc k y) = 0 := by simp [wt,inc,mass,h]

lemma wt_pair (u : ℝ) (k : ℕ) (y : Fin k → ℝ) (f g : (Fin (k+1) → ℝ) → ℝ) :
    wt u (inc k y) * f (up k u y) * (wt u (inc k y) * g (up k u y)) =
      mass k u (fun x => f x * g x) y := by
  rw [mul_mul_mul_comm]
  by_cases h : ∀ i, 0 < up k u y i
  · change √(mass k u (fun _ => 1) y) * √(mass k u (fun _ => 1) y) * _ = _
    simp only [mass,h, forall_const,↓reduceIte]
    rw [Real.mul_self_sqrt]
    · ring
    exact div_nonneg zero_le_one (mul_nonneg (by positivity) (prod_nonneg fun i _ => (h i).le))
  · simp [mass, h, no_mass u y h]


def I (u s t : ℝ) (k : ℕ) := mass k u (fun x => F k x s * F k x t)


local instance : SFinite μ := by unfold μ; infer_instance

def Gram := ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
    (∀ k, Integrable (I 1 s t k)) ∧ HasSum (fun k => ∫ y, I 1 s t k y) (min 1 (min s t))

set_option maxHeartbeats 1200000 in
lemma measH (t : ℝ) : Measurable (H 1 t) := by
  intro s hs k
  suffices Measurable (fun y => H 1 t (inc k y)) from this hs
  have hm (i : Fin (k+1)) : Measurable (fun y => up k 1 y i) := by
    unfold up
    split <;> fun_prop
  have ht : MeasurableSet {y | ∀ i, 0 < up k 1 y i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hm i)
  change Measurable (fun y => √(mass k 1 (fun _ => 1) y) * F k (up k 1 y) t)
  have hf : Measurable (fun y => F k (up k 1 y) t) := by
    unfold F
    fun_prop
  refine Measurable.mul ?_ hf
  · apply Measurable.sqrt
    unfold mass
    apply Measurable.ite ht _ measurable_const
    fun_prop


lemma joinNN {f : Ω → ℝ} (hm : Measurable f) (hn : ∀ w, 0 ≤ f w)
    (hi : ∀ k, Integrable (fun y => f (inc k y)))
    (hs : Summable (fun k => ∫ y, f (inc k y))) : Integrable f μ := by
  apply integrable_sum_measure
  · intro k
    exact (integrable_map_measure hm.aestronglyMeasurable (meas_inc k).aemeasurable).mpr (hi k)
  · apply hs.congr
    intro k
    rw [integral_map (meas_inc k).aemeasurable hm.norm.aestronglyMeasurable]
    simp only [Real.norm_eq_abs,abs_of_nonneg (hn _)]

set_option maxHeartbeats 1200000 in
lemma pair (h : Gram) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Integrable (fun w => H 1 s w * H 1 t w) μ ∧
    (∫ w, H 1 s w * H 1 t w ∂μ) = min 1 (min s t) := by
  have sqi (s : ℝ) (h₁ : 0 ≤ s) : MemLp (H 1 s) 2 μ := by
    rw [memLp_two_iff_integrable_sq (measH _).aestronglyMeasurable]
    apply joinNN ((measH _).pow_const 2) (fun w => sq_nonneg _)
    · intro k
      convert (h s s h₁ h₁).1 k using 1
      ext y
      rw [sq]
      exact wt_pair 1 k y (fun x => F k x s) (fun x => F k x s)
    · refine (h s s h₁ h₁).2.summable.congr ?_
      intro k
      congr 1
      ext y
      rw [sq]
      exact (wt_pair 1 k y (fun x => F k x s) (fun x => F k x s)).symm
  have hi := (sqi s hs).integrable_mul (sqi t ht)
  refine ⟨hi, (slices hi).2.unique ?_⟩
  convert (h s t hs ht).2 using 1
  ext k
  congr 1
  ext y
  exact wt_pair 1 k y (fun x => F k x s) (fun x => F k x t)


def Test (f : Ω → ℝ) (b : ℝ) :=
  Measurable f ∧ ∀ t, 0 ≤ t → Integrable (fun w => H 1 t w * f w) μ ∧
    (∫ w, ‖H 1 t w * f w‖ ∂μ) ≤ b

lemma start (h : Gram) {s : ℝ} (hs : 0 ≤ s) : Test (H 1 s) 2 := by
  refine ⟨measH _,fun t ht => ⟨(pair h ht hs).1,?_⟩⟩
  have tt := pair h ht ht
  have ss := pair h hs hs
  refine (integral_mono (pair h ht hs).1.norm (tt.1.add ss.1) ?_).trans ?_
  · intro w
    simp only [Pi.add_apply,Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (H 1 t w - H 1 s w),sq_nonneg (H 1 t w + H 1 s w)]
  · simp only [Pi.add_apply]
    rw [integral_add tt.1 ss.1, tt.2,ss.2]
    linarith [min_le_left (1:ℝ) (min t t),min_le_left (1:ℝ) (min s s)]

def mix (ν : Measure ℝ) (b : ℝ → ℝ) (w : Ω) := ∫ s, b s * H 1 s w ∂ν

lemma joint (b : ℝ → ℝ) (hb : Continuous b) :
    Measurable (Function.uncurry (fun s w => b s * H 1 s w)) := by
  apply measurable_uncurry_of_continuous_of_measurable
  · intro w
    unfold H F
    fun_prop
  · exact fun s => measurable_const.mul (measH s)



set_option maxHeartbeats 1200000 in
lemma integrate {ν : Measure ℝ} [SFinite ν] (hv : ∀ᵐ s ∂ν, 0 ≤ s)
    {b : ℝ → ℝ} (hb : Continuous b) (hi : Integrable b ν)
    {f : Ω → ℝ} {c : ℝ} (hf : Test f c) :
    Integrable (fun w => mix ν b w * f w) μ ∧
    (∫ w, mix ν b w * f w ∂μ) = ∫ s, b s * (∫ w, H 1 s w * f w ∂μ) ∂ν ∧
    (∫ w, ‖mix ν b w * f w‖ ∂μ) ≤ ∫ s, ‖b s‖ * c ∂ν := by
  let L (s : ℝ) (w : Ω) := b s * (H 1 s w * f w)
  have hm : Measurable (Function.uncurry L) := by
    change Measurable (fun z : ℝ × Ω => b z.1 * (H 1 z.1 z.2 * f z.2))
    simp only [← mul_assoc]
    exact (joint b hb).mul (hf.1.comp measurable_snd)
  have hle : ∀ᵐ s ∂ν, (∫ w, ‖L s w‖ ∂μ) ≤ ‖b s‖ * c := by
    filter_upwards [hv] with s hs
    simp only [L, norm_mul,integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [norm_mul] using (hf.2 s hs).2
  have hi' : Integrable (Function.uncurry L) (ν.prod μ) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hv] with s hs
      exact ((hf.2 s hs).1.const_mul (b s))
    · have hn : Measurable (Function.uncurry (fun s w => ‖L s w‖)) := hm.norm
      have hm' := hn.stronglyMeasurable.integral_prod_right (ν := μ)
      refine (hi.norm.mul_const c).mono' hm'.aestronglyMeasurable ?_
      filter_upwards [hle] with s hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hs
  have eq (w) : mix ν b w * f w = ∫ s, L s w ∂ν := by
    simp only [mix,L,← mul_assoc,integral_mul_const]
  simp_rw [eq]
  refine ⟨hi'.integral_prod_right,?_,?_⟩
  · rw [← integral_integral_swap hi']
    simp only [L,integral_const_mul]
  · refine (integral_mono hi'.integral_prod_right.norm hi'.integral_norm_prod_right
      (fun w => norm_integral_le_integral_norm _)).trans ?_
    simp only [Function.uncurry_apply_pair]
    rw [← integral_integral_swap (f := fun s w => ‖L s w‖) hi'.norm]
    exact integral_mono_ae hi'.norm.integral_prod_left (hi.norm.mul_const _) hle


def ray : Measure ℝ := volume.restrict (Set.Ioi 0)
def wind (a s : ℝ) := a^2 * E a s

lemma wind_cont (a : ℝ) : Continuous (wind a) := continuous_const.mul (cont_E _)
lemma wind_int {a : ℝ} (ha : 0 < a) : Integrable (wind a) ray :=
  (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).integrable.const_mul _

lemma wing_int {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    Integrable (fun s => wind a s * max (s-r) 0) ray := by
  have h : Integrable (fun s : ℝ => s * E a s) ray := by
    simpa only [Real.rpow_one,E,IntegrableOn,ray] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (show (-1:ℝ)<1 by norm_num) zero_lt_one ha)
  refine (h.const_mul (a^2)).mono' (by unfold wind E; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : 0 < s := hs
  simp only [wind,Real.norm_eq_abs,E]
  rw [abs_of_nonneg (mul_nonneg (by positivity) (le_max_right _ _)),mul_assoc,mul_comm s]
  gcongr
  exact max_le (by linarith) hs'.le

set_option maxHeartbeats 1200000 in
lemma wing {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    (∫ s, wind a s * max (s-r) 0 ∂ray) = E a r := by
  have gam : (∫ x : ℝ in Set.Ioi 0, x * exp (-a*x)) = (a^2)⁻¹ := by
    have h := integral_rpow_mul_exp_neg_mul_rpow zero_lt_one (show (-1:ℝ)<1 by norm_num) ha
    norm_num [Real.Gamma_two] at h
    simpa using h
  have im : (fun x : ℝ => x+r) '' Set.Ioi 0 = Set.Ioi r := by
    ext x
    simp only [Set.mem_image,Set.mem_Ioi]
    constructor
    · rintro ⟨y,hy,rfl⟩; linarith
    · intro h; exact ⟨x-r,by linarith,by ring⟩
  have der : ∀ x ∈ Set.Ioi (0:ℝ), HasDerivWithinAt (fun x => x+r) 1 (Set.Ioi 0) x :=
    fun x _ => ((hasDerivAt_id' x).add_const r).hasDerivWithinAt
  have htr := integral_image_eq_integral_abs_deriv_smul (f' := fun _ => 1)
    measurableSet_Ioi der (fun _ _ _ _ eq => add_right_cancel eq) (fun s => wind a s * (s-r))
  rw [im] at htr
  have eq : (fun s => wind a s * max (s-r) 0) =
      (Set.Ioi r).indicator (fun s => wind a s * (s-r)) := by
    ext s
    by_cases h : r < s
    · simp [Set.indicator,h,max_eq_left (sub_nonneg.mpr h.le)]
    · simp [Set.indicator,h,max_eq_right (sub_nonpos.mpr (not_lt.mp h))]
  rw [eq,ray,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_self_of_subset_left (Set.Ioi_subset_Ioi hr),htr]
  simp only [abs_one,one_smul,add_sub_cancel_right]
  have ex (x : ℝ) : wind a (x+r) * x = (a^2 * E a r) * (x * exp (-a*x)) := by
    rw [wind,E,E,mul_add,exp_add]
    ring
  simp_rw [ex]
  rw [integral_const_mul,gam]
  field_simp


def damp (a : ℝ) := mix ray (wind a)
def factor (a : ℝ) (k : ℕ) (x : Fin (k+1) → ℝ) := ∏ i, (1-E a (x i))

set_option maxHeartbeats 1200000 in
lemma damp_eval {a : ℝ} (ha : 0 < a) (k : ℕ) (y : Fin k → ℝ) :
    damp a (inc k y) = wt 1 (inc k y) * factor a k (up k 1 y) := by
  unfold damp mix H
  simp_rw [mul_left_comm (wind a _) (wt 1 _), integral_const_mul]
  by_cases h : ∀ i, 0 < up k 1 y i
  · congr 1
    change (∫ s, wind a s * F k (up k 1 y) s ∂ray) = _
    simp only [F,mul_sum,mul_left_comm (wind a _) ((-1:ℝ)^_)]
    rw [integral_finsetSum]
    · unfold factor
      rw [prod_sub]
      refine sum_congr rfl fun s _ => ?_
      rw [integral_const_mul,wing ha (sum_nonneg fun i _ => (h i).le)]
      simp only [E,mul_sum,exp_sum,prod_const_one,mul_one,one_mul]
    · exact fun s _ => (wing_int ha (sum_nonneg fun i _ => (h i).le)).const_mul _
  · simp [no_mass 1 y h]

lemma ray_mem : ∀ᵐ s ∂ray, 0 ≤ s :=
  (ae_restrict_mem measurableSet_Ioi).mono fun _ h => le_of_lt h

lemma kernel {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∫ s, wind a s * min 1 (min s t) ∂ray) = 1 - E a t := by
  have eq : ∀ᵐ s ∂ray, wind a s * min 1 (min s t) =
      wind a s * max (s-0) 0 - wind a s * max (s-t) 0 := by
    filter_upwards [ray_mem] with s hs
    rw [min_eq_right ((min_le_right s t).trans ht'),sub_zero,max_eq_left hs]
    rcases le_total s t with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]; ring
  rw [integral_congr_ae eq,integral_sub (wing_int ha le_rfl) (wing_int ha ht),
    wing ha le_rfl,wing ha ht]
  simp [E]

lemma damp_test (h : Gram) {a : ℝ} (ha : 0 < a) :
    Test (damp a) (∫ s, ‖wind a s‖ * 2 ∂ray) := by
  have : SFinite ray := by unfold ray; infer_instance
  refine ⟨(joint _ (wind_cont a)).stronglyMeasurable.integral_prod_left.measurable,?_⟩
  intro t ht
  obtain ⟨hi,_,hn⟩ := integrate ray_mem (wind_cont a) (wind_int ha) (start h ht)
  simp_rw [mul_comm (H 1 t _)]
  exact ⟨hi,hn⟩

lemma damp_pair (h : Gram) {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∫ w, H 1 t w * damp a w ∂μ) = 1 - E a t := by
  have : SFinite ray := by unfold ray; infer_instance
  simp_rw [mul_comm (H 1 t _)]
  rw [damp,(integrate ray_mem (wind_cont a) (wind_int ha) (start h ht)).2.1,
    ← kernel ha ht ht']
  apply integral_congr_ae
  filter_upwards [ray_mem] with s hs
  rw [(pair h hs ht).2]


def val := fun (k : ℕ) (x : Fin (k+1) → ℝ) =>
      ∑ J ∈ (Finset.univ : Finset (Fin (k+1))).powerset,
        (-1:ℝ)^J.card * (max (1-2*(∑ i ∈ J, x i)) 0)^2

def box : Measure ℝ := volume.restrict (Set.Icc 0 (1/2))
def full := mix box (fun _ => 8)

set_option maxHeartbeats 1200000 in
lemma triangle {r : ℝ} (hr : 0 ≤ r) :
    (∫ s, (8:ℝ) * max (s-r) 0 ∂box) = (max (1-2*r) 0)^2 := by
  by_cases ht : r ≤ 1/2
  · have eq : (fun s => (8:ℝ) * max (s-r) 0) =
        (Set.Ici r).indicator (fun s => 8 * (s-r)) := by
      ext s
      by_cases h : r ≤ s
      · simp [Set.indicator,h,max_eq_left (sub_nonneg.mpr h)]
      · simp [Set.indicator,h,max_eq_right (sub_nonpos.mpr (not_le.mp h).le)]
    have hi : Set.Ici r ∩ Set.Icc 0 (1/2) = Set.Icc r (1/2) := by
      ext x; simp; intros; linarith
    rw [eq,box,integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
      hi,integral_const_mul,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_sub (by exact continuous_id.intervalIntegrable _ _)
        (by exact continuous_const.intervalIntegrable _ _),integral_id,intervalIntegral.integral_const,
      smul_eq_mul, max_eq_left (by linarith)]
    ring
  · have hz : ∀ᵐ s ∂box, 8 * max (s-r) 0 = (0:ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [max_eq_right (sub_nonpos.mpr (hs.2.trans (not_le.mp ht).le)),mul_zero]
    rw [integral_congr_ae hz,integral_zero,max_eq_right (by linarith),zero_pow (by decide)]

set_option maxHeartbeats 1200000 in
lemma full_eval (k : ℕ) (y : Fin k → ℝ) :
    full (inc k y) = wt 1 (inc k y) * val k (up k 1 y) := by
  unfold full mix H
  simp_rw [mul_left_comm (8:ℝ) (wt 1 _), integral_const_mul]
  by_cases h : ∀ i, 0 < up k 1 y i
  · congr 1
    rw [← integral_const_mul]
    change (∫ s, 8 * F k (up k 1 y) s ∂box) = _
    simp only [F,mul_sum,mul_left_comm (8:ℝ) ((-1:ℝ)^_)]
    rw [integral_finsetSum,val]
    · refine sum_congr rfl fun s _ => ?_
      rw [integral_const_mul,triangle (sum_nonneg fun i _ => (h i).le)]
    · intro s _
      unfold box
      apply Continuous.integrableOn_Icc
      fun_prop
  · simp [no_mass 1 y h]

set_option maxHeartbeats 1200000 in
lemma total (h : Gram) {a : ℝ} (ha : 0 < a) :
    Integrable (fun w => full w * damp a w) μ ∧
    (∫ w, full w * damp a w ∂μ) = 4 - 8 * ((1-E a (1/2))/a) := by
  have : IsFiniteMeasure box := by unfold box; infer_instance
  have mem : ∀ᵐ t ∂box, t ∈ Set.Icc 0 (1/2) := ae_restrict_mem measurableSet_Icc
  obtain ⟨hi,he,_⟩ := integrate (ν := box) (mem.mono fun _ h' => h'.1)
    (b := fun _ => 8) continuous_const (integrable_const _) (damp_test h ha)
  refine ⟨hi,he.trans ?_⟩
  have h' : ∀ᵐ t ∂box, 8 * (∫ w, H 1 t w * damp a w ∂μ) = 8 * (1-E a t) := by
    filter_upwards [mem] with t ht
    rw [damp_pair h ha ht.1 (ht.2.trans (by norm_num))]
  rw [integral_congr_ae h',integral_const_mul,box,integral_sub (integrableOn_const
    measure_Icc_lt_top.ne) ((cont_E a).integrableOn_Icc),primitive ha (by norm_num),setIntegral_const,
    volume_real_Icc,smul_eq_mul]
  norm_num
  ring


def pos (k : ℕ) := mass k 1 (fun x => max (val k x) 0)
def neg (k : ℕ) := mass k 1 (fun x => max (-(val k x)) 0)
def raw (w : Ω) := mass w.1 1 (val w.1) w.2

lemma raw_pair (k : ℕ) (y : Fin k → ℝ) :
    max (raw (inc k y)) 0 = pos k y ∧ max (-raw (inc k y)) 0 = neg k y := by
  change max (mass k 1 (val k) y) 0 = _ ∧ max (-(mass k 1 (val k) y)) 0 = _
  unfold pos neg mass
  dsimp only
  split
  · rename_i h
    have hp : 0 < ((k+1).factorial:ℝ) * ∏ i, up k 1 y i :=
      mul_pos (by positivity) (prod_pos fun i _ => h i)
    simp only [← max_div_div_right hp.le,zero_div,← neg_div]
    simp
  · simp

lemma measurable_raw : Measurable raw := by
  intro s hs k
  suffices Measurable (fun y => mass k 1 (val k) y) from this hs
  have hm (i : Fin (k+1)) : Measurable (fun y => up k 1 y i) := by
    unfold up
    split <;> fun_prop
  have ht : MeasurableSet {y | ∀ i, 0 < up k 1 y i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hm i)
  unfold mass
  apply Measurable.ite ht _ measurable_const
  unfold val
  fun_prop

def approx (n : ℕ) (w : Ω) := full w * damp ((n:ℝ)+1) w

lemma entry (n k : ℕ) (y : Fin k → ℝ) :
    approx n (inc k y) = raw (inc k y) * factor ((n:ℝ)+1) k (up k 1 y) := by
  rw [approx,full_eval,damp_eval (by positivity),
    wt_pair 1 k y (val k) (factor ((n:ℝ)+1) k)]
  unfold raw inc
  dsimp only
  unfold mass
  dsimp only
  split <;> ring

lemma fac_bounds {k : ℕ} {x : Fin (k+1) → ℝ} (hx : ∀ i, 0 < x i) (n : ℕ) :
    0 ≤ factor ((n:ℝ)+1) k x ∧ factor ((n:ℝ)+1) k x ≤ 1 := by
  have hh (i) (_ : i ∈ univ) : 0 ≤ 1 - E ((n:ℝ)+1) (x i) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (hx i).le))
  refine ⟨prod_nonneg hh,?_⟩
  simpa [factor] using prod_le_prod₀ hh (g := fun _ => (1:ℝ)) (fun i _ => sub_le_self _ (exp_pos _).le)

lemma speed : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

lemma decay {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => E ((n:ℝ)+1) x) atTop (𝓝 0) := by
  simpa only [E,neg_mul,Function.comp_def] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (speed.atTop_mul_const hx)

set_option maxHeartbeats 1200000 in
lemma approximation (w : Ω) :
    (∀ n, ‖approx n w‖ ≤ ‖raw w‖ ∧ approx n w ≤ max (raw w) 0) ∧
      Tendsto (fun n => approx n w) atTop (𝓝 (raw w)) := by
  obtain ⟨k,y⟩ := w
  change (∀ n, ‖approx n (inc k y)‖ ≤ ‖raw (inc k y)‖ ∧
    approx n (inc k y) ≤ max (raw (inc k y)) 0) ∧
      Tendsto (fun n => approx n (inc k y)) atTop (𝓝 (raw (inc k y)))
  simp_rw [entry]
  by_cases h : ∀ i, 0 < up k 1 y i
  · constructor
    · intro n
      obtain ⟨hp,hq⟩ := fac_bounds h n
      constructor
      · rw [norm_mul,Real.norm_of_nonneg hp]
        exact mul_le_of_le_one_right (norm_nonneg _) hq
      · exact (mul_le_mul_of_nonneg_right (le_max_left _ (0:ℝ)) hp).trans
          (mul_le_of_le_one_right (le_max_right _ _) hq)
    · have ht : Tendsto (fun n : ℕ => factor ((n:ℝ)+1) k (up k 1 y)) atTop (𝓝 1) := by
        simpa only [prod_const_one,sub_zero,factor] using
          tendsto_finsetProd (f := fun i (n : ℕ) => 1 - E ((n:ℝ)+1) (up k 1 y i))
            (a := fun _ => (1:ℝ)-0) univ (fun i _ => tendsto_const_nhds.sub (decay (h i)))
      simpa only [mul_one] using ht.const_mul (raw (inc k y))
  · have he : raw (inc k y) = 0 := by simp [raw,mass,inc,h]
    simp [he]


lemma computed (h : Gram) :
    Tendsto (fun n => ∫ w, approx n w ∂μ) atTop (𝓝 4) := by
  have e (n : ℕ) : (∫ w, approx n w ∂μ) =
      4 - 8*((1-E ((n:ℝ)+1) (1/2))/((n:ℝ)+1)) := (total h (by positivity)).2
  simp_rw [e]
  have h' := (tendsto_const_nhds (x := (1:ℝ))).sub (decay (x := 1/2) (by norm_num))
  simpa using (tendsto_const_nhds (x := (4:ℝ))).sub ((h'.div_atTop speed).const_mul 8)

set_option maxHeartbeats 1200000 in
lemma recover (h : Gram) (hp : Integrable (fun w => max (raw w) 0) μ) :
    Integrable raw μ ∧ (∫ w, raw w ∂μ) = 4 := by
  have hi (n : ℕ) : Integrable (approx n) μ := (total h (by positivity)).1
  have lim := computed h
  have ht : Integrable raw μ := by
    refine ⟨measurable_raw.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_def]
    have hh (w : Ω) : ‖raw w‖ₑ = liminf (fun n => ‖approx n w‖ₑ) atTop :=
      (approximation w).2.enorm.liminf_eq.symm
    simp_rw [hh]
    apply lt_of_le_of_lt (lintegral_liminf_le' (μ := μ)
      (f := fun n w => ‖approx n w‖ₑ) (fun n => (hi n).aestronglyMeasurable.eNorm))
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := 2 * ∫ w, max (raw w) 0 ∂μ))
    refine liminf_le_of_frequently_le ?_
    apply Eventually.frequently
    filter_upwards [lim.eventually (lt_mem_nhds (show (0:ℝ) < 4 by norm_num))] with n hn
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi n)]
    apply ENNReal.ofReal_le_ofReal
    have he : (∫ w, ‖approx n w‖ ∂μ) ≤ ∫ w, 2 * max (raw w) 0 - approx n w ∂μ := by
      apply integral_mono (hi n).norm ((hp.const_mul _).sub (hi n))
      intro w
      simp only [Real.norm_eq_abs,Pi.sub_apply]
      rw [abs_le]
      constructor <;> linarith [le_max_right (raw w) 0, ((approximation w).1 n).2]
    rw [integral_sub (hp.const_mul _) (hi n),integral_const_mul] at he
    linarith
  refine ⟨ht,tendsto_nhds_unique ?_ lim⟩
  exact tendsto_integral_of_dominated_convergence (fun w => ‖raw w‖)
    (fun n => (hi n).aestronglyMeasurable) ht.norm
    (fun n => Eventually.of_forall fun w => ((approximation w).1 n).1)
    (Eventually.of_forall fun w => (approximation w).2)

set_option maxHeartbeats 1200000 in
lemma finish (h : Gram) (hi : ∀ k, Integrable (pos k))
    (hs : Summable (fun k => ∫ y, pos k y)) {V : ℝ}
    (hv : (∑' k, ∫ y, pos k y) ≤ 1+V+0.0673) :
    (∀ k, Integrable (neg k)) ∧ Summable (fun k => ∫ y, neg k y) ∧
    (∑' k, ∫ y, neg k y) ≤ V-3+0.0673 ∧
    (∑' k, ∫ y, pos k y) - (∑' k, ∫ y, neg k y) = 4 := by
  have hp : Integrable (fun w => max (raw w) 0) μ := by
    apply joinNN (measurable_raw.max measurable_const) (fun _ => le_max_right _ _)
    · intro k
      simpa only [(fun y => (raw_pair k y).1)] using hi k
    · simp_rw [fun k y => (raw_pair k y).1]
      exact hs
  obtain ⟨hr,he⟩ := recover h hp
  have hn : Integrable (fun w => max (-raw w) 0) μ := by
    convert hp.sub hr using 1
    ext w
    simp only [Pi.sub_apply]
    rcases le_total (raw w) 0 with e|e
    · rw [max_eq_right e,max_eq_left (neg_nonneg.mpr e),zero_sub]
    · rw [max_eq_left e,max_eq_right (neg_nonpos.mpr e),sub_self]
  have pp := (slices hp).2
  have np := slices hn
  simp_rw [fun k y => (raw_pair k y).1] at pp
  simp_rw [fun k y => (raw_pair k y).2] at np
  refine ⟨np.1,np.2.summable,?_⟩
  rw [pp.tsum_eq] at hv
  rw [pp.tsum_eq,np.2.tsum_eq]
  have id : (∫ w, max (raw w) 0 ∂μ) - (∫ w, max (-raw w) 0 ∂μ) = 4 := by
    rw [← integral_sub hp hn, ← he]
    apply integral_congr_ae
    filter_upwards with w
    rcases le_total (raw w) 0 with e|e
    · rw [max_eq_right e,max_eq_left (neg_nonneg.mpr e),zero_sub,neg_neg]
    · rw [max_eq_left e,max_eq_right (neg_nonpos.mpr e),sub_zero]
  exact ⟨by linarith,id⟩


end
end SignedHinges

theorem Conjectures.Goldbach.RoughSignedMassFromHinges : (by
  classical
  exact
    let lift := fun (k : ℕ) (u : ℝ) (y : Fin k → ℝ) (i : Fin (k+1)) =>
      if h : i.val < k then y ⟨i.val,h⟩ else u - ∑ j, y j
    let mass := fun (k : ℕ) (u : ℝ) (f : (Fin (k+1) → ℝ) → ℝ) (y : Fin k → ℝ) =>
      let x := lift k u y
      if ∀ i, 0 < x i then f x / (((k+1).factorial:ℝ) * ∏ i, x i) else 0
    let v := fun (k : ℕ) (x : Fin (k+1) → ℝ) =>
      ∑ J ∈ (Finset.univ : Finset (Fin (k+1))).powerset,
        (-1:ℝ)^J.card * (max (1-2*(∑ i ∈ J, x i)) 0)^2
    let pos := fun k => mass k 1 (fun x => max (v k x) 0)
    let neg := fun k => mass k 1 (fun x => max (-(v k x)) 0)
    let V : ℝ := 2+4*Real.log 2-Real.pi^2/6
    let F := fun (k : ℕ) (x : Fin (k+1) → ℝ) (t : ℝ) =>
      ∑ J ∈ (Finset.univ : Finset (Fin (k+1))).powerset,
        (-1:ℝ)^J.card * max (t - ∑ i ∈ J, x i) 0
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      let I := fun k => mass k 1 (fun x => F k x s * F k x t)
      (∀ k, MeasureTheory.Integrable (I k)) ∧
      HasSum (fun k => ∫ y, I k y) (min 1 (min s t))) →
    (∀ k, MeasureTheory.Integrable (pos k)) →
    Summable (fun k => ∫ y, pos k y) →
    (∑' k, ∫ y, pos k y) ≤ 1+V+0.0673 →
    (∀ k, MeasureTheory.Integrable (neg k)) ∧
    Summable (fun k => ∫ y, neg k y) ∧
    (∑' k, ∫ y, neg k y) ≤ V-3+0.0673 ∧
    (∑' k, ∫ y, pos k y) - (∑' k, ∫ y, neg k y) = 4) := by
  intro lift mass v pos neg V F h hi hs hv
  exact SignedHinges.finish h hi hs hv
