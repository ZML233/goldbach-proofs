import Mathlib

namespace HingeSpace
noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical Topology

def up := fun (k : ℕ) (u : ℝ) (y : Fin k → ℝ) (i : Fin (k+1)) =>
    if h : i.val < k then y ⟨i.val,h⟩ else u - ∑ j, y j
def mass := fun (k : ℕ) (u : ℝ) (f : (Fin (k+1) → ℝ) → ℝ) (y : Fin k → ℝ) =>
    let x := up k u y
    if ∀ i, 0 < x i then f x / (((k+1).factorial:ℝ) * ∏ i, x i) else 0
def phi := fun (k : ℕ) (a : ℝ) (x : Fin (k+1) → ℝ) =>
    (∏ i, (1-Real.exp (-a*x i)))/a^2
def T := fun (a b u : ℝ) (k : ℕ) => mass k u (fun x => phi k a x * phi k b x)
def G := fun a b u : ℝ => (1-Real.exp (-(a+b)*u))/(a*b*(a+b))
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

lemma join_sq {f : Ω → ℝ} (hm : Measurable f)
    (hi : ∀ k, Integrable (fun y => f (inc k y) * f (inc k y)))
    (hs : Summable (fun k => ∫ y, f (inc k y) * f (inc k y))) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  apply integrable_sum_measure
  · intro k
    rw [integrable_map_measure (hm.pow_const 2).aestronglyMeasurable (meas_inc k).aemeasurable]
    simpa [Function.comp_def,sq] using hi k
  · apply hs.congr
    intro k
    rw [integral_map (meas_inc k).aemeasurable (hm.pow_const 2).norm.aestronglyMeasurable]
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ)), ← sq]

def ν (u : ℝ) : Measure ℝ := volume.restrict (Set.Icc 0 u)

def E (a z : ℝ) := exp (-a * z)

def wt (u : ℝ) (w : Ω) : ℝ := √(mass w.1 u (fun _ => 1) w.2)
def B (u : ℝ) (f : ℝ → ℝ) (w : Ω) : ℝ :=
  wt u w * (∑ J ∈ (univ : Finset (Fin (w.1+1))).powerset,
    (-1:ℝ)^J.card * (-(∫ z in Set.Icc 0 (∑ i ∈ J, up w.1 u w.2 i), f z)))

def H (u s : ℝ) (w : Ω) := wt u w * F w.1 (up w.1 u w.2) s
def step (s z : ℝ) := if z ≤ s then (1:ℝ) else 0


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

lemma step_int {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    (∫ z in Set.Icc 0 r, step s z) = min s r := by
  have e : step s = (Set.Iic s).indicator fun _ => (1:ℝ) := by
    ext z
    simp [step,Set.indicator]
  have inter : Set.Iic s ∩ Set.Icc 0 r = Set.Icc 0 (min s r) := by
    ext; simp; tauto
  rw [e, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    inter, setIntegral_const, volume_real_Icc, sub_zero, max_eq_left (le_min hs hr)]
  simp

lemma no_mass {k : ℕ} (u : ℝ) (y : Fin k → ℝ) (h : ¬∀ i, 0 < up k u y i) :
    wt u (inc k y) = 0 := by simp [wt,inc,mass,h]

set_option maxHeartbeats 1300000 in
lemma B_step {s : ℝ} (hs : 0 ≤ s) (u : ℝ) : B u (step s) = H u s := by
  funext ⟨k,y⟩
  by_cases h : ∀ i, 0 < up k u y i
  · unfold B H
    change wt u (inc k y) * (∑ J ∈ (univ : Finset (Fin (k+1))).powerset,
      (-1:ℝ)^J.card * (-(∫ z in Set.Icc 0 (∑ i ∈ J, up k u y i), step s z))) = _
    congr 1
    unfold F
    rw [← sub_zero (∑ J ∈ (univ : Finset (Fin (k+1))).powerset,
      (-1:ℝ)^J.card * max (s - ∑ i ∈ J, up k u y i) 0)]
    conv_rhs => rhs; rw [← empty_diff k s]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun J _ => ?_
    rw [step_int hs (sum_nonneg fun i _ => (h i).le)]
    rcases le_total s (∑ i ∈ J, up k u y i) with e | e
    · rw [min_eq_left e, max_eq_right (sub_nonpos.mpr e)]; ring
    · rw [min_eq_right e, max_eq_left (sub_nonneg.mpr e)]; ring
  · unfold B H
    rw [show wt u ⟨k,y⟩ = 0 from no_mass u y h, zero_mul, zero_mul]

set_option maxHeartbeats 1300000 in
lemma B_exp {a : ℝ} (ha : 0 < a) (u : ℝ) (k : ℕ) (y : Fin k → ℝ) :
    B u (E a) (inc k y) = wt u (inc k y) * (a * phi k a (up k u y)) := by
  by_cases h : ∀ i, 0 < up k u y i
  · unfold B
    congr 1
    change (∑ J ∈ (univ : Finset (Fin (k+1))).powerset,
      (-1:ℝ)^J.card * (-(∫ z in Set.Icc 0 (∑ i ∈ J, up k u y i), E a z))) = _
    unfold phi
    rw [prod_sub, ← mul_div_assoc, mul_sum, sum_div]
    rw [← add_zero (∑ J ∈ (univ : Finset (Fin (k+1))).powerset,
      (-1:ℝ)^J.card * (-(∫ z in Set.Icc 0 (∑ i ∈ J, up k u y i), E a z)))]
    conv_lhs => rhs; rw [← empty_diff k (1/a)]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun J _ => ?_
    rw [primitive ha (sum_nonneg fun i _ => (h i).le)]
    simp only [E,mul_sum, exp_sum, prod_const_one]
    field_simp
    ring
  · unfold B
    rw [no_mass u y h,zero_mul,zero_mul]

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


def GramAt (u : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    (∀ k, Integrable (T a b u k)) ∧ HasSum (fun k => ∫ y, T a b u k y) (G a b u)

set_option maxHeartbeats 1300000 in
lemma meas_E {a : ℝ} (ha : 0 < a) (u : ℝ) : Measurable (B u (E a)) := by
  intro s hs k
  suffices Measurable (fun y => B u (E a) (inc k y)) from this hs
  simp_rw [B_exp ha]
  have hm (i : Fin (k+1)) : Measurable (fun y => up k u y i) := by
    unfold up
    split <;> fun_prop
  have ht : MeasurableSet {y | ∀ i, 0 < up k u y i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hm i)
  apply Measurable.mul
  · change Measurable (fun y => √(mass k u (fun _ => 1) y))
    apply Measurable.sqrt
    unfold mass
    apply Measurable.ite ht _ measurable_const
    fun_prop
  · change Measurable (fun y => a * phi k a (up k u y))
    unfold phi
    fun_prop

lemma exp_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : ℝ) (k : ℕ) (y : Fin k → ℝ) :
    B u (E a) (inc k y) * B u (E b) (inc k y) = (a*b) * T a b u k y := by
  rw [B_exp ha, B_exp hb, wt_pair u k y (fun x => a * phi k a x) (fun x => b * phi k b x)]
  unfold T mass
  dsimp
  split <;> ring

lemma exp_mem {u : ℝ} (hg : GramAt u) {a : ℝ} (ha : 0 < a) : MemLp (B u (E a)) 2 μ := by
  obtain ⟨hi,hs⟩ := hg a a ha ha
  apply join_sq (meas_E ha u)
  · intro k
    simp_rw [exp_pair ha ha]
    exact (hi k).const_mul _
  · simp_rw [exp_pair ha ha, integral_const_mul]
    exact (hs.mul_left _).summable

lemma exp_gram {u : ℝ} (hu : 0 < u) (hg : GramAt u) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ w, B u (E a) w * B u (E b) w ∂μ) = ∫ z, E a z * E b z ∂ν u := by
  have hi : Integrable (fun w => B u (E a) w * B u (E b) w) μ :=
    (exp_mem hg ha).integrable_mul (exp_mem hg hb)
  have hs := (slices hi).2
  simp_rw [exp_pair ha hb, integral_const_mul] at hs
  have e (z : ℝ) : E a z * E b z = E (a+b) z := by
    unfold E; rw [← exp_add]; congr 1; ring
  simp_rw [e]
  rw [hs.unique (((hg a b ha hb).2).mul_left _),ν,primitive (add_pos ha hb) hu.le]
  unfold G E
  field_simp

def packet (p : Polynomial ℝ) (z : ℝ) := exp (-z) * p.eval (exp (-z))

lemma packet_cont (p : Polynomial ℝ) : Continuous (packet p) := by
  unfold packet
  fun_prop

lemma packet_eq (p : Polynomial ℝ) (z : ℝ) :
    packet p z = ∑ i ∈ p.support, p.coeff i * E (i+1) z := by
  rw [packet,Polynomial.eval_eq_sum,Polynomial.sum_def,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [E, ← exp_nat_mul]
  rw [mul_left_comm, ← exp_add]
  congr 2; ring

lemma packet_B (u : ℝ) (p : Polynomial ℝ) (w : Ω) :
    B u (packet p) w = ∑ i ∈ p.support, p.coeff i * B u (E (i+1)) w := by
  have h (r : ℝ) : (∫ z in Set.Icc 0 r, packet p z) =
      ∑ i ∈ p.support, p.coeff i * (∫ z in Set.Icc 0 r, E (i+1) z) := by
    simp_rw [packet_eq]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
    · exact fun i _ => ((cont_E _).integrableOn_Icc).const_mul _
  unfold B
  simp_rw [h, ← sum_neg_distrib, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun J _ => ?_
  ring

lemma packet_mem {u : ℝ} (hg : GramAt u) (p : Polynomial ℝ) :
    MemLp (B u (packet p)) 2 μ := by
  rw [funext (packet_B u p)]
  exact memLp_finsetSum _ fun i _ => (exp_mem hg (a := i+1) (by positivity)).const_mul _

lemma expand_pair {α : Type} [MeasurableSpace α] {m : Measure α} {f : ℕ → α → ℝ}
    (p q : Polynomial ℝ) (hf : ∀ i j, Integrable (fun z => f i z * f j z) m) :
    (∫ z, (∑ i ∈ p.support, p.coeff i * f i z) * (∑ j ∈ q.support, q.coeff j * f j z) ∂m)
      = ∑ i ∈ p.support, ∑ j ∈ q.support,
        (p.coeff i * q.coeff j) * ∫ z, f i z * f j z ∂m := by
  simp_rw [sum_mul_sum, mul_mul_mul_comm (p.coeff _) _ (q.coeff _)]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (hf i j).const_mul _)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (hf i j).const_mul _)]
  simp_rw [integral_const_mul]

lemma packet_gram {u : ℝ} (hu : 0 < u) (hg : GramAt u) (p q : Polynomial ℝ) :
    (∫ w, B u (packet p) w * B u (packet q) w ∂μ) =
      ∫ z, packet p z * packet q z ∂ν u := by
  simp_rw [packet_B,packet_eq]
  rw [expand_pair (f := fun i => B u (E (i+1))) p q (fun i j =>
      (exp_mem hg (by positivity)).integrable_mul (exp_mem hg (by positivity))),
    expand_pair (m := ν u) (f := fun i => E (i+1)) p q (fun i j =>
      ((cont_E _).mul (cont_E _)).integrableOn_Icc)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (_ * ·)
    (exp_gram hu hg (by positivity) (by positivity))


/- Approximate the cutoff on the compactified half-line. Multiplication by
   exp(-z) removes the zero frequency so that only positive parameters occur. -/
def cap (c : ℝ) (n : ℕ) (t : ℝ) := min 1 (max 0 (1 + (n : ℝ) * (t-c)))

set_option maxHeartbeats 1300000 in
lemma approx (s : ℝ) : ∃ p : ℕ → Polynomial ℝ,
    (∀ n, ∀ z, 0 ≤ z → ‖packet (p n) z‖ ≤ 2) ∧
    (∀ z, 0 ≤ z → Tendsto (fun n => packet (p n) z) atTop (𝓝 (step s z))) := by
  let c := exp (-s)
  have hc : 0 < c := exp_pos _
  let h (n : ℕ) (t : ℝ) := cap c n t / max c t
  have hcont (n : ℕ) : Continuous (h n) := by
    unfold h cap
    exact (by fun_prop : Continuous (fun t : ℝ => min 1 (max 0 (1 + (n:ℝ)*(t-c))))).div
      (by fun_prop) (fun t => (lt_max_of_lt_left hc).ne')
  let H (n : ℕ) : C(Set.Icc (0:ℝ) 1, ℝ) := ⟨_,(hcont n).comp continuous_subtype_val⟩
  choose p hp using fun n : ℕ => exists_polynomial_near_continuousMap 0 1 (H n)
    (1 / ((n:ℝ) + 1)) (by positivity)
  have err (n : ℕ) (z : ℝ) (hz : 0 ≤ z) :
      |packet (p n) z - exp (-z) * h n (exp (-z))| ≤ 1/((n:ℝ)+1) := by
    have ht : exp (-z) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hz)
    have e := ((ContinuousMap.norm_coe_le_norm
      ((p n).toContinuousMapOn (Set.Icc 0 1) - H n) ⟨exp (-z), (exp_pos _).le, ht⟩).trans
      (hp n).le)
    change ‖(p n).eval (exp (-z)) - h n (exp (-z))‖ ≤ _ at e
    rw [packet, ← mul_sub, abs_mul, abs_of_pos (exp_pos _)]
    rw [norm_eq_abs] at e
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans e
  refine ⟨p, ?_, ?_⟩
  · intro n z hz
    have eh : 0 ≤ exp (-z) * h n (exp (-z)) := by unfold h cap; positivity
    have lh : exp (-z) * h n (exp (-z)) ≤ 1 := by
      unfold h; rw [ ← mul_div_assoc, div_le_iff₀ (lt_max_of_lt_left hc),one_mul]
      exact (mul_le_of_le_one_right (exp_pos _).le (min_le_left _ _)).trans (le_max_right _ _)
    have e := abs_le.mp ((err n z hz).trans (one_div_le_one_div_of_le
      (by norm_num : (0:ℝ) < 1) (by simp) |>.trans (by norm_num : (1:ℝ)/1 ≤ 1)))
    rw [norm_eq_abs,abs_le]
    constructor <;> linarith
  · intro z hz
    have ev : ∀ᶠ n in atTop, exp (-z) * h n (exp (-z)) = step s z := by
      by_cases hzs : z ≤ s
      · have e : c ≤ exp (-z) := exp_le_exp.mpr (neg_le_neg hzs)
        filter_upwards with n
        have em := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr e)
        unfold h; rw [cap,min_eq_left (le_max_of_le_right (by linarith)),max_eq_right e,
          step,if_pos hzs,mul_one_div, div_self (exp_pos _).ne']
      · have e : exp (-z) < c := exp_lt_exp.mpr (neg_lt_neg (lt_of_not_ge hzs))
        filter_upwards [tendsto_natCast_atTop_atTop.eventually
          (eventually_ge_atTop (1/(c-exp (-z))))] with n hn
        have ev' := (div_le_iff₀ (sub_pos.mpr e)).mp hn
        unfold h; rw [cap,max_eq_left (by linarith : 1 + (n:ℝ) * (exp (-z)-c) ≤ 0),
          min_eq_right zero_le_one,zero_div,mul_zero,step,if_neg hzs]
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [ev,(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hε)] with n he hn
    rw [Real.dist_eq, ← he]
    exact (err n z hz).trans_lt hn

def Good (s : ℝ) (p : ℕ → Polynomial ℝ) : Prop :=
  (∀ n, ∀ z, 0 ≤ z → ‖packet (p n) z‖ ≤ 2) ∧
  (∀ z, 0 ≤ z → Tendsto (fun n => packet (p n) z) atTop (𝓝 (step s z)))

lemma B_limit {s : ℝ} (hs : 0 ≤ s) {p : ℕ → Polynomial ℝ} (hp : Good s p)
    (u : ℝ) (w : Ω) : Tendsto (fun n => B u (packet (p n)) w) atTop (𝓝 (H u s w)) := by
  rw [← B_step hs]
  unfold B
  refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun J _ =>
    tendsto_const_nhds.mul (Tendsto.neg ?_))
  apply tendsto_integral_of_dominated_convergence (fun _ => 2)
  · exact fun n => (packet_cont _).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz using hp.1 n z hz.1
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz using hp.2 z hz.1


abbrev V := Lp ℝ 2 μ
def vec {u : ℝ} (hg : GramAt u) (p : Polynomial ℝ) : V :=
  (packet_mem hg p).toLp _

lemma inner_vec {u : ℝ} (hu : 0 < u) (hg : GramAt u) (p q : Polynomial ℝ) :
    inner ℝ (vec hg p) (vec hg q) = ∫ z, packet p z * packet q z ∂ν u := by
  rw [L2.inner_def, ← packet_gram hu hg]
  apply integral_congr_ae
  filter_upwards [(packet_mem hg p).coeFn_toLp,(packet_mem hg q).coeFn_toLp] with w hp hq
  rw [Real.inner_apply,vec,vec,hp,hq]

set_option maxHeartbeats 1300000 in
lemma inner_limit {u s t : ℝ} (hu : 0 < u) (hg : GramAt u)
    (hs : 0 ≤ s) (ht : 0 ≤ t) {p q : ℕ → Polynomial ℝ} (hp : Good s p) (hq : Good t q)
    {ι : Type} [Preorder ι] [(atTop : Filter ι).IsCountablyGenerated]
    {a b : ι → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    Tendsto (fun i => inner ℝ (vec hg (p (a i))) (vec hg (q (b i)))) atTop
      (𝓝 (min u (min s t))) := by
  have e : (∫ z, step s z * step t z ∂ν u) = min u (min s t) := by
    have e' (z : ℝ) : step s z * step t z = step (min s t) z := by
      simp only [step, le_min_iff]
      split_ifs <;> simp_all
    simp_rw [e']
    rw [ν,step_int (le_min hs ht) hu.le,min_comm]
  simp_rw [inner_vec hu]
  rw [← e]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 4)
  · exact Eventually.of_forall fun i =>
      ((packet_cont _).mul (packet_cont _)).aestronglyMeasurable
  · refine Eventually.of_forall fun i => ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    rw [norm_mul]
    exact (mul_le_mul (hp.1 _ z hz.1) (hq.1 _ z hz.1) (norm_nonneg _) (by norm_num)).trans
      (by norm_num)
  · unfold ν
    exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    exact ((hp.2 z hz.1).comp ha).mul ((hq.2 z hz.1).comp hb)

set_option maxHeartbeats 1300000 in
lemma close_vec {u s : ℝ} (hu : 0 < u) (hg : GramAt u) (hs : 0 ≤ s)
    {p : ℕ → Polynomial ℝ} (hp : Good s p) :
    ∃ v : V, Tendsto (fun n => vec hg (p n)) atTop (𝓝 v) ∧
      (⇑v) =ᵐ[μ] H u s := by
  have hc : CauchySeq (fun n => vec hg (p n)) := by
    have hf : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_fst
    have hr : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_snd
    have hh := @inner_limit u s s hu hg hs hs p p hp hp (ℕ × ℕ) _ _
    have e := (((hh hf hf).sub ((hh hf hr).const_mul 2)).add (hh hr hr)).sqrt
    rw [show min u (min s s) - 2 * min u (min s s) + min u (min s s) = 0 by ring,
      sqrt_zero] at e
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simp only [dist_eq_norm]
    simpa only [real_inner_self_eq_norm_sq, ← norm_sub_sq_real,sqrt_sq (norm_nonneg _)] using e
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v,hv,?_⟩
  obtain ⟨a,ha,ht⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have he : ∀ᵐ w ∂μ, ∀ n, vec hg (p n) w = B u (packet (p n)) w :=
    ae_all_iff.mpr fun n => (packet_mem hg (p n)).coeFn_toLp
  filter_upwards [ht,he] with w hw hew
  have hw' : Tendsto (fun i => B u (packet (p (a i))) w) atTop (𝓝 (v w)) :=
    hw.congr (fun i => hew (a i))
  exact tendsto_nhds_unique hw' ((B_limit hs hp u w).comp ha.tendsto_atTop)


def I (u s t : ℝ) (k : ℕ) := mass k u (fun x => F k x s * F k x t)

set_option maxHeartbeats 1300000 in
lemma iso {u : ℝ} (hu : 0 < u) (hg : GramAt u) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∀ k, Integrable (I u s t k)) ∧
      HasSum (fun k => ∫ y, I u s t k y) (min u (min s t)) := by
  obtain ⟨p,hp⟩ := approx s
  obtain ⟨q,hq⟩ := approx t
  obtain ⟨v,hv,ev⟩ := close_vec hu hg hs hp
  obtain ⟨w,hw,ew⟩ := close_vec hu hg ht hq
  have e : inner ℝ v w = min u (min s t) :=
    tendsto_nhds_unique (hv.inner hw) (inner_limit hu hg hs ht hp hq
      (tendsto_id (α := ℕ)) tendsto_id)
  have eq : (∫ z, H u s z * H u t z ∂μ) = min u (min s t) := by
    rw [← e,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ev,ew] with z he he'
    rw [Real.inner_apply,he,he']
  have hl : Integrable (fun w => H u s w * H u t w) μ :=
    ((Lp.memLp v).ae_eq ev).integrable_mul ((Lp.memLp w).ae_eq ew)
  have hI (k : ℕ) (y : Fin k → ℝ) : H u s (inc k y) * H u t (inc k y) = I u s t k y :=
    wt_pair u k y (fun x => F k x s) (fun x => F k x t)
  have hs' := slices hl
  simpa only [hI,eq] using hs'

def g : ℝ := 0.249
def J (k : ℕ) := mass (k+1) 1 (fun x => (F (k+1) x g / g)^2)

lemma mass0 (y : Fin 0 → ℝ) : I 1 g g 0 y = g*g := by
  have eu : (univ : Finset (Fin (0+1))) = {0} := by ext i; fin_cases i; simp
  have ef : F 0 (up 0 1 y) g = g := by
    have es : ({0} : Finset (Fin (0+1))).powerset = {∅,{0}} := by decide
    rw [F,eu,es]
    norm_num [g,up,Finset.sum_insert]
  simp [I,mass,ef,up]

lemma i0 : (∫ y, I 1 g g 0 y) = g*g := by
  simp_rw [mass0]
  rw [integral_const]
  have h : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    rw [show (volume : Measure (Fin 0 → ℝ)) = Measure.pi (fun _ => volume) from rfl,
      Measure.pi_univ]
    simp
  simp [Measure.real,h]

set_option maxHeartbeats 1300000 in
lemma corollary (hg : GramAt 1) :
    (∀ k, Integrable (J k)) ∧ HasSum (fun k => ∫ y, J k y) (1/g-1) := by
  have eg : 0 < g := by unfold g; norm_num
  have ele : g ≤ 1 := by unfold g; norm_num
  obtain ⟨hi,hs⟩ := iso zero_lt_one hg eg.le eg.le
  have eq (k : ℕ) (y : Fin (k+1) → ℝ) :
      J k y = (g^2)⁻¹ * I 1 g g (k+1) y := by
    unfold J I mass
    dsimp
    split <;> ring
  have ht := (hasSum_nat_add_iff' 1).mpr hs
  rw [min_self,min_eq_right ele,sum_range_one,i0] at ht
  constructor
  · intro k
    rw [funext (eq k)]
    exact (hi _).const_mul _
  · simp_rw [eq,integral_const_mul]
    convert ht.mul_left (g^2)⁻¹ using 1
    field_simp

end
end HingeSpace

theorem Conjectures.Goldbach.RoughAllRankHingeIsometry : (by
  classical
  exact
    let lift := fun (k : ℕ) (u : ℝ) (y : Fin k → ℝ) (i : Fin (k+1)) =>
      if h : i.val < k then y ⟨i.val,h⟩ else u - ∑ j, y j
    let mass := fun (k : ℕ) (u : ℝ) (f : (Fin (k+1) → ℝ) → ℝ) (y : Fin k → ℝ) =>
      let x := lift k u y
      if ∀ i, 0 < x i then f x / (((k+1).factorial:ℝ) * ∏ i, x i) else 0
    let phi := fun (k : ℕ) (a : ℝ) (x : Fin (k+1) → ℝ) =>
      (∏ i, (1-Real.exp (-a*x i)))/a^2
    let T := fun (a b u : ℝ) (k : ℕ) => mass k u (fun x => phi k a x * phi k b x)
    let G := fun a b u : ℝ => (1-Real.exp (-(a+b)*u))/(a*b*(a+b))
    let F := fun (k : ℕ) (x : Fin (k+1) → ℝ) (t : ℝ) =>
      ∑ J ∈ (Finset.univ : Finset (Fin (k+1))).powerset,
        (-1:ℝ)^J.card * max (t - ∑ i ∈ J, x i) 0
    let Gram : Prop :=
      ∀ a b : ℝ, 0 < a → 0 < b →
        (∀ u : ℝ, 0 < u →
          (∀ k, MeasureTheory.Integrable (T a b u k)) ∧
          HasSum (fun k => ∫ y, T a b u k y) (G a b u)) ∧
        (∀ U ε : ℝ, 0 < U → 0 < ε → ∃ m : ℕ, ∀ n : ℕ, m ≤ n →
          ∀ u : ℝ, 0 < u → u ≤ U →
          |(∑ k ∈ Finset.range n, ∫ y, T a b u k y) - G a b u| ≤ ε)
    Gram →
      (∀ u s t : ℝ, 0 < u → 0 ≤ s → 0 ≤ t →
        let I := fun k => mass k u (fun x => F k x s * F k x t)
        (∀ k, MeasureTheory.Integrable (I k)) ∧
        HasSum (fun k => ∫ y, I k y) (min u (min s t))) ∧
      (let g : ℝ := 0.249
       let J := fun k : ℕ => mass (k+1) 1 (fun x => (F (k+1) x g / g)^2)
       (∀ k, MeasureTheory.Integrable (J k)) ∧
       HasSum (fun k => ∫ y, J k y) (1/g-1))) := by
  intro lift mass phi T G F Gram hg
  have he (u : ℝ) (hu : 0 < u) : HingeSpace.GramAt u :=
    fun a b ha hb => (hg a b ha hb).1 u hu
  exact ⟨fun u s t hu hs ht => HingeSpace.iso hu (he u hu) hs ht,
    HingeSpace.corollary (he 1 zero_lt_one)⟩
