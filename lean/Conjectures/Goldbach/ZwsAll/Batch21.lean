import Conjectures.Goldbach.ZwsAll.Batch14
import Conjectures.Goldbach.ZwsAll.Batch18
import Mathlib

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- Chen.Estimates.Common.ReciprocalMoment -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real MeasureTheory SpectralChen.Intervals.Rows.Ordered
variable (d : Cell)

set_option maxHeartbeats 1400000 in
def base (x : ℝ) := x*(1-x)
set_option maxHeartbeats 1400000 in
def penalty (x : ℝ) := base x * (0.7 - (1-25/(12*106))*minor (1-x))

set_option maxHeartbeats 1400000 in
lemma int_unit {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (Set.Ioc 0 1) :=
  hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

set_option maxHeartbeats 1400000 in
lemma moment (j : ℕ) :
    (∫ x in Set.Ioc (0:ℝ) 1, base x * x^j) = 1/(j+2:ℝ) - 1/(j+3:ℝ) := by
  have he : (fun x : ℝ => base x * x^j) = (fun x : ℝ => x^(j+1) - x^(j+2)) := by
    ext x
    simp [base,pow_succ]
    ring
  rw [he,integral_sub (int_unit (by fun_prop)) (int_unit (by fun_prop)),
    ←intervalIntegral.integral_of_le zero_le_one, ←intervalIntegral.integral_of_le zero_le_one,
    integral_pow,integral_pow]
  norm_num
  ring

set_option maxHeartbeats 1400000 in
lemma baseline : (∫ x in Set.Ioc (0:ℝ) 1, base x) = 1/6 := by
  simpa using (show (∫ x in Set.Ioc (0:ℝ) 1, base x * x^0) = 1/6 by rw [moment]; norm_num)

set_option maxHeartbeats 1400000 in
lemma correction_moment :
    (∫ x in Set.Ioc (0:ℝ) 1, base x * Cell.correction x) = 79/630 := by
  have he : (fun x => base x * Cell.correction x) = fun x =>
      base x*x^1 + base x*x^2/2 + base x*x^3/3 + base x*x^4/4 := by
    ext
    unfold Cell.correction
    ring
  have hb : Continuous base := by unfold base; fun_prop
  rw [he,integral_add (int_unit (by fun_prop)) (int_unit (by fun_prop)),
    integral_add (int_unit (by fun_prop)) (int_unit (by fun_prop)),
    integral_add (int_unit (by fun_prop)) (int_unit (by fun_prop)),
    integral_div,integral_div,integral_div,moment,moment,moment,moment]
  norm_num

set_option maxHeartbeats 1400000 in
lemma minor_moment : (∫ x in Set.Ioc (0:ℝ) 1, base x * minor (1-x)) = 79/630-0.675/110 := by
  have he : (fun x => base x * minor (1-x)) = fun x => base (1-x)*minor (1-x) := by
    ext x
    simp [base,mul_comm]
  rw [he,←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun x => base x*minor x) 1,
    sub_self,sub_zero,intervalIntegral.integral_of_le zero_le_one]
  have hh : (fun x => base x*minor x) = fun x =>
      base x*Cell.correction x - 0.675 * (base x*x^8) := by
    ext
    unfold minor
    ring
  have hb : Continuous base := by unfold base; fun_prop
  have hc : Continuous Cell.correction := by unfold Cell.correction; fun_prop
  rw [hh,integral_sub (int_unit (by fun_prop)) (int_unit (by fun_prop)),
    correction_moment,integral_const_mul,moment]
  norm_num

set_option maxHeartbeats 1400000 in
lemma penalty_cont : Continuous penalty := by unfold penalty base minor Cell.correction; fun_prop

set_option maxHeartbeats 1400000 in
lemma penalty_mean : (∫ x in Set.Ioc (0:ℝ) 1, penalty x) ≤ 0 := by
  have he : penalty = fun x => 0.7*base x - (1-25/(12*106))*(base x * minor (1-x)) := by
    ext
    unfold penalty
    ring
  have hb : Continuous base := by unfold base; fun_prop
  have hc : Continuous minor := by unfold minor Cell.correction; fun_prop
  rw [he,integral_sub (int_unit (by fun_prop)) (int_unit (by fun_prop)),
    integral_const_mul,integral_const_mul,baseline,minor_moment]
  norm_num

set_option maxHeartbeats 1400000 in
lemma avg_W : (∫ x in Set.Ioc (0:ℝ) 1, d.W x) ≤ (1-0.7/d.b)/6 := by
  have he : Set.EqOn d.W (fun x => base x - (base x * Cell.correction x)/d.b)
      (Set.Ioc 0 1) := by
    intro x hx
    simp only [Cell.W,Cell.w,ite_eq_left (show 0 ≤ x ∧ x ≤ 1 from ⟨hx.1.le,hx.2⟩),base]
    ring
  have hb : Continuous base := by unfold base; fun_prop
  have hc : Continuous Cell.correction := by unfold Cell.correction; fun_prop
  have h := d.bpos
  rw [setIntegral_congr_fun measurableSet_Ioc he,integral_sub (int_unit hb)
    (int_unit (by fun_prop)),integral_div,baseline,correction_moment]
  field_simp
  linarith

end SignedReflection.Reciprocal.Window
end
end

/- Chen.Estimates.Common.ReciprocalT16 -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real MeasureTheory SpectralChen.Intervals.Rows.Ordered
variable (d : Cell) {A v x : ℝ}

set_option maxHeartbeats 1500000 in
lemma K_max (A v : ℝ) : K A v = K A (max 0 v) := by
  rcases le_total 0 v with h|h
  · rw [max_eq_right h]
  rw [max_eq_left h,K_zero]
  rcases h.eq_or_lt with h|h
  · rw [h,K_zero]
  rw [K,ite_eq_right (not_le.mpr h)]

set_option maxHeartbeats 1500000 in
lemma W_lower (hb : 106 ≤ d.b) (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    (1-25/(12*106))*base x ≤ d.W x := by
  have h₀ : 0 ≤ base x := mul_nonneg hx.1.le (sub_nonneg.mpr hx.2)
  have h₁ : Cell.correction x ≤ 25/12 := by
    unfold Cell.correction
    linarith only [hx.2,pow_le_one₀ hx.1.le hx.2 (n:=2),
      pow_le_one₀ hx.1.le hx.2 (n:=3),pow_le_one₀ hx.1.le hx.2 (n:=4)]
  rw [Cell.W,Cell.w,ite_eq_left ⟨hx.1.le,hx.2⟩,mul_comm]
  apply mul_le_mul_of_nonneg_left _ h₀
  rw [sub_le_sub_iff_left,div_le_iff₀ d.bpos]
  linarith

set_option maxHeartbeats 1500000 in
lemma penalty_bound (hb : 106 ≤ d.b) (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    d.W x * (0.7-minor (1-x)) ≤ penalty x := by
  have h₁ : d.W x ≤ base x := by
    have h := (d.W_bounds x).2
    rw [Cell.w,ite_eq_left ⟨hx.1.le,hx.2⟩] at h
    exact h
  have h₂ := mul_le_mul_of_nonneg_right (W_lower d hb hx)
    (minor_range (sub_nonneg.mpr hx.2) (sub_le_self _ hx.1.le)).1
  unfold penalty
  linarith only [h₁,h₂]

set_option maxHeartbeats 1500000 in
lemma shifted (hb : 106 ≤ d.b) (hA : 0 < A) (hv : 0 ≤ v) (hv' : v ≤ A)
    (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    d.W x * K A (v+log x) ≤
      d.W x * K A (k v) + (slope A (k v)*coeff v) * penalty x := by
  obtain ⟨hk,hk'⟩ := k_bounds hv
  have hs := slope_pos hA hk (hk'.trans hv')
  have h₁ := (coeff_bounds hv).1
  have hw := (d.W_bounds x).1
  have hu : max 0 (v+log x) - k v ≤ coeff v * (0.7-minor (1-x)) := by
    rw [k_eq]
    linarith only [argument_bound hv hx.1 hx.2]
  rw [K_max A (v+log x)]
  have h₂ := tangent hA hk (hk'.trans hv') (le_max_left 0 (v+log x))
  have h₃ := mul_le_mul_of_nonneg_left (penalty_bound d hb hx) (mul_nonneg hs h₁)
  linarith only [mul_le_mul_of_nonneg_left h₂ hw,
    mul_le_mul_of_nonneg_left hu (mul_nonneg hw hs),h₃]

set_option maxHeartbeats 1500000 in
theorem t16 (hb : 106 ≤ d.b) (hA : 0 < A) (hv : 0 ≤ v) (hv' : v ≤ A) :
    I d A v ≤ (1-0.7/d.b)/6 * K A (k v) := by
  have h₁ := int_unit (show Continuous (fun x => d.W x * K A (k v)) from
    (continuous_W d).mul continuous_const)
  have h₂ := int_unit (show Continuous (fun x => slope A (k v)*coeff v * penalty x) from
    continuous_const.mul penalty_cont)
  let rhs := fun x => d.W x*K A (k v) + slope A (k v)*coeff v * penalty x
  have hi : I d A v ≤ ∫ x in Set.Ioc (0:ℝ) 1, rhs x := by
    refine integral_mono_of_nonneg ?_ (h₁.add h₂) ?_
    · filter_upwards with x
      exact mul_nonneg (d.W_bounds _).1 (K_pos hA _)
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
      exact shifted d hb hA hv hv' hx
  unfold rhs at hi
  rw [integral_add h₁ h₂,integral_mul_const,integral_const_mul] at hi
  have hs := slope_pos hA (k_bounds hv).1 ((k_bounds hv).2.trans hv')
  have he := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs (coeff_bounds hv).1) penalty_mean
  linarith only [hi,he,mul_le_mul_of_nonneg_right (avg_W d) (K_pos hA (k v))]

end SignedReflection.Reciprocal.Window
end
end

/- Chen.Estimates.Common.ReciprocalGrid -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real Finset

variable {Z w ε : ℝ} {s : Finset ℕ} {m : ℕ} {x : ℕ → ℝ} {F : ℝ → ℝ}

set_option maxHeartbeats 1200000 in
def upto (s : Finset ℕ) (t : ℝ) := s.filter fun q : ℕ => log q ≤ t

set_option maxHeartbeats 1200000 in
def mass (s : Finset ℕ) := ∑ q ∈ s, 1/(q:ℝ)
set_option maxHeartbeats 1200000 in
def debit (s : Finset ℕ) (F : ℝ → ℝ) (t : ℝ) :=
  ∑ q ∈ upto s t, (F (log q) - F t)/q

set_option maxHeartbeats 1200000 in
def cost (ε : ℝ) (x : ℕ → ℝ) (m : ℕ) (F : ℝ → ℝ) :=
  ε*F (x 0) + ∑ i ∈ range m, F (x i)*(x (i+1)-x i)/(x i)

set_option maxHeartbeats 1200000 in
structure Mesh (x : ℕ → ℝ) (m : ℕ) (Z w : ℝ) : Prop where
  start : x 0 = Z
  stop : x m = w
  mono : Monotone x

set_option maxHeartbeats 1200000 in
structure Cumulative (s : Finset ℕ) (Z w ε : ℝ) : Prop where
  pos : 0 < Z
  lower : ∀ q ∈ s, Z < log q
  upper : ∀ q ∈ s, log q ≤ w
  bound : ∀ t ∈ Set.Icc Z w, mass (upto s t) ≤ log (t/Z) + ε

set_option maxHeartbeats 1200000 in
lemma Mesh.mem (hx : Mesh x m Z w) (i : ℕ) (hi : i ≤ m) : x i ∈ Set.Icc Z w :=
  ⟨hx.start.symm.trans_le (hx.mono (Nat.zero_le _)),(hx.mono hi).trans_eq hx.stop⟩

set_option maxHeartbeats 1200000 in
lemma Cumulative.total (hc : Cumulative s Z w ε) (h : Z ≤ w) : mass s ≤ log (w/Z) + ε := by
  have he : upto s w = s := filter_true_of_mem hc.upper
  simpa only [he] using hc.bound w ⟨h,le_rfl⟩

set_option maxHeartbeats 1200000 in
lemma debit_step (hc : Cumulative s Z w ε) (hf : AntitoneOn F (Set.Icc Z w))
    {a b : ℝ} (ha : a ∈ Set.Icc Z w) (hb : b ∈ Set.Icc Z w) (h : a ≤ b) :
    debit s F b ≤ debit s F a + (F a-F b)*(log (b/Z)+ε) := by
  have hd := sub_nonneg.mpr (hf ha hb h)
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hc.bound b hb) hd))
  have he : debit s F a = ∑ q ∈ upto s b,
      if log q ≤ a then (F (log q)-F a)/q else 0 := by
    rw [←sum_filter]
    have hsub : (upto s b).filter (fun q : ℕ => log q ≤ a) = upto s a := by
      ext q
      simp only [upto,mem_filter]
      exact ⟨fun u => ⟨u.1.1,u.2⟩,fun u => ⟨⟨u.1,u.2.trans h⟩,u.2⟩⟩
    rw [hsub]
    rfl
  rw [he,mass,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro q hq
  split
  · exact le_of_eq (by ring)
  · rename_i hqa
    obtain ⟨hqs,hqb⟩ := mem_filter.mp hq
    rw [zero_add,mul_one_div]
    exact div_le_div_of_nonneg_right (sub_le_sub
      (hf ha ⟨(hc.lower q hqs).le,hqb.trans hb.2⟩ (not_le.mp hqa).le) le_rfl) (Nat.cast_nonneg _)

set_option maxHeartbeats 1200000 in
lemma grid_price (hc : Cumulative s Z w ε) (hx : Mesh x m Z w)
    (hf : AntitoneOn F (Set.Icc Z w)) (hp : ∀ t ∈ Set.Icc Z w, 0 ≤ F t) :
    (∑ q ∈ s, F (log q)/q) ≤ cost ε x m F := by
  have h : ∀ i ≤ m, debit s F (x i) + (log (x i/Z)+ε)*F (x i) ≤ cost ε x i F := by
    intro i
    induction i with
    | zero =>
      intro _
      have he : upto s Z = ∅ := by
        apply eq_empty_of_forall_notMem
        intro q hq
        obtain ⟨hs,h₀⟩ := mem_filter.mp hq
        exact (hc.lower q hs).not_ge h₀
      simp [debit,cost,hx.start,he,div_self hc.pos.ne']
    | succ i ih =>
      intro hi
      have hi' := Nat.le_of_succ_le hi
      have h₁ := hx.mem i hi'
      have h₂ := hx.mem (i+1) hi
      have ha := hc.pos.trans_le h₁.1
      have hb := hc.pos.trans_le h₂.1
      have h₃ := debit_step hc hf h₁ h₂ (hx.mono (Nat.le_succ _))
      have h₄ : log (x (i+1)/Z)-log (x i/Z) ≤ (x (i+1)-x i)/x i := by
        rw [log_div hb.ne' hc.pos.ne', log_div ha.ne' hc.pos.ne',sub_sub_sub_cancel_right,
          ←log_div hb.ne' ha.ne',sub_div,div_self ha.ne']
        exact log_le_sub_one_of_pos (div_pos hb ha)
      have h₅ := mul_le_mul_of_nonneg_left h₄ (hp _ h₁)
      rw [←mul_div_assoc] at h₅
      specialize ih hi'
      unfold cost at ih ⊢
      rw [sum_range_succ]
      linarith only [ih,h₃,h₅]
  specialize h m le_rfl
  rw [hx.stop,debit,show upto s w = s from filter_true_of_mem hc.upper] at h
  simp only [sub_div,sum_sub_distrib] at h
  have he := mul_le_mul_of_nonneg_right (hc.total (hx.start.symm.trans_le (hx.mem 0 (Nat.zero_le m)).2))
    (hp w ⟨hx.start.symm.trans_le (hx.mem 0 (Nat.zero_le m)).2,le_rfl⟩)
  rw [mass,sum_mul] at he
  simp only [one_div,inv_mul_eq_div] at he
  linarith only [h,he]

end SignedReflection.Reciprocal.Window
end
end

/- Chen.Estimates.Common.ReciprocalTransfer -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real Finset MeasureTheory
variable {s : Finset ℕ} {Z w ε a b : ℝ} {F : ℝ → ℝ}

set_option maxHeartbeats 1500000 in
lemma int_div (ha : 0 < a) (hf : Continuous F) :
    IntegrableOn (fun t => F t/t) (Set.Ioc a b) := by
  have h : ContinuousOn (fun t => F t/t) (Set.Icc a b) :=
    hf.continuousOn.div (continuousOn_id' _) (fun _ ht => (ha.trans_le ht.1).ne')
  exact h.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

set_option maxHeartbeats 1500000 in
lemma int_const_div (ha : 0 < a) (hab : a ≤ b) (c : ℝ) :
    (∫ t in Set.Ioc a b, c/t) = c*log (b/a) := by
  rw [show (fun t => c/t) = (fun t => c * (1/t)) by ext; ring,integral_const_mul,
    ←intervalIntegral.integral_of_le hab,integral_one_div_of_pos ha (ha.trans_le hab)]

set_option maxHeartbeats 1500000 in
lemma int_split (hf : Continuous F) (hZ : 0 < Z) (ha : Z ≤ a) (hab : a ≤ b) :
    (∫ t in Set.Ioc Z b, F t/t) =
      (∫ t in Set.Ioc Z a, F t/t) + ∫ t in Set.Ioc a b, F t/t := by
  rw [←intervalIntegral.integral_of_le (ha.trans hab),←intervalIntegral.integral_of_le ha,
    ←intervalIntegral.integral_of_le hab]
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mpr (int_div hZ hf))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (int_div (hZ.trans_le ha) hf))).symm

set_option maxHeartbeats 1500000 in
def Covered (Z ε : ℝ) (F : ℝ → ℝ) (r : Finset ℕ) (a : ℝ) : Prop :=
  (∑ q ∈ r, F (log q)/q) + (log (a/Z)+ε-mass r)*F a ≤
    ε*F Z + ∫ t in Set.Ioc Z a, F t/t

set_option maxHeartbeats 1500000 in
lemma covered_later (hc : Cumulative s Z w ε) (hf : Continuous F)
    (hm : AntitoneOn F (Set.Icc Z w)) {r : Finset ℕ}
    (ha : Z ≤ a) (hab : a ≤ b) (hb : b ≤ w)
    (hr : r ⊆ upto s a) (h : Covered Z ε F r a) : Covered Z ε F r b := by
  have hZ := hc.pos
  have hp := hZ.trans_le ha
  have hp' := hp.trans_le hab
  have h₁ : mass r ≤ log (a/Z)+ε :=
    le_trans (sum_le_sum_of_subset_of_nonneg hr (fun _ _ _ => by positivity))
      (hc.bound a ⟨ha,hab.trans hb⟩)
  have h₂ := hm ⟨ha,hab.trans hb⟩ ⟨ha.trans hab,hb⟩ hab
  have hi : (∫ t in Set.Ioc a b, F b/t) ≤ ∫ t in Set.Ioc a b, F t/t := by
    apply setIntegral_mono_on (int_div hp continuous_const) (int_div hp hf) measurableSet_Ioc
    intro t ht
    exact div_le_div_of_nonneg_right (hm ⟨ha.trans ht.1.le,ht.2.trans hb⟩
      ⟨ha.trans hab,hb⟩ ht.2) (hp.trans ht.1).le
  rw [int_const_div hp hab,log_div hp'.ne' hp.ne'] at hi
  unfold Covered at h ⊢
  rw [int_split hf hZ ha hab,log_div hp'.ne' hZ.ne']
  have hx := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  rw [log_div hp.ne' hZ.ne'] at hx h
  linarith only [hx,h,hi]

set_option maxHeartbeats 1500000 in
lemma covered_subset (hc : Cumulative s Z w ε) (hf : Continuous F)
    (hm : AntitoneOn F (Set.Icc Z w)) (r : Finset ℕ) :
    ∀ b ∈ Set.Icc Z w, r ⊆ upto s b → Covered Z ε F r b := by
  induction r using Finset.strongInductionOn with
  | _ r ih =>
    intro b hb hr
    by_cases h : r.Nonempty
    · obtain ⟨q,hq,hmax⟩ := exists_max_image r (fun q : ℕ => log q) h
      obtain ⟨hs,hb'⟩ := mem_filter.mp (hr hq)
      have ha := (hc.lower q hs).le
      have hsub : r ⊆ upto s (log q) := fun p hp =>
        mem_filter.mpr ⟨(mem_filter.mp (hr hp)).1,hmax p hp⟩
      apply covered_later hc hf hm ha hb' hb.2 hsub
      have h₀ := ih (r.erase q) (erase_ssubset hq) (log q) ⟨ha,hb'.trans hb.2⟩
        ((erase_subset q r).trans hsub)
      unfold Covered mass at h₀ ⊢
      have he := sum_erase_add _ (fun n : ℕ => F (log n)/n) hq
      have he' := sum_erase_add _ (fun n : ℕ => 1/(n:ℝ)) hq
      rw [←he,←he']
      simp only [div_eq_mul_inv]
      simp only [div_eq_mul_inv] at h₀
      linarith only [h₀]
    · rw [not_nonempty_iff_eq_empty.mp h]
      apply covered_later hc hf hm le_rfl hb.1 hb.2 (empty_subset _)
      simp [Covered,mass,div_self hc.pos.ne']

set_option maxHeartbeats 1500000 in
theorem transfer (hc : Cumulative s Z w ε) (hz : Z ≤ w) (hf : Continuous F)
    (hm : AntitoneOn F (Set.Icc Z w)) (hp : 0 ≤ F w) :
    (∑ q ∈ s, F (log q)/q) ≤ ε*F Z + ∫ t in Set.Ioc Z w, F t/t := by
  have h := covered_subset hc hf hm s w ⟨hz,le_rfl⟩
    (fun q hq => mem_filter.mpr ⟨hq,hc.upper q hq⟩)
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hc.total hz)) hp)) h

end SignedReflection.Reciprocal.Window
end
end

/- Chen.Estimates.Upper.ReciprocalS09Price -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real SpectralChen.Intervals.Rows.Ordered
variable (d : Cell) {A v u : ℝ}

set_option maxHeartbeats 1000000 in
def factor := (1-0.7/d.b)/6
set_option maxHeartbeats 1000000 in
def delta : ℝ := 1/1000000
set_option maxHeartbeats 1000000 in
def deltaCost (A : ℝ) := 3 * 8 * delta/(27*A)

set_option maxHeartbeats 1000000 in
lemma scale35 : 52000000 ≤ exp (35.8/2) := by
  have h := add_one_le_exp (35.8/2 - 25 * log 2)
  rw [exp_sub,← show (↑(25:ℕ):ℝ) = 25 by norm_num,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)] at h
  push_cast at h
  linarith only [h,log_two_lt_d9]

set_option maxHeartbeats 1000000 in
lemma rel35 (hA : 35.8 ≤ A) : rel A ≤ delta := by
  apply (rel_decreasing (by norm_num) hA).trans
  rw [rel,delta,neg_div,exp_neg]
  field_simp
  linarith only [scale35]

set_option maxHeartbeats 1000000 in
lemma loss35 (hA : 35.8 ≤ A) : loss A * 3 ≤ deltaCost A := by
  have ha : 0 < A := by linarith
  have hs := scale35.trans (exp_le_exp.mpr (by linarith : 35.8/2 ≤ A/2))
  rw [loss,deltaCost,delta,sqrt_exp]
  field_simp
  linarith only [hs]

set_option maxHeartbeats 1000000 in
lemma allowance35 (hA : 35.8 ≤ A) (hv : 0 ≤ v) (hv' : v ≤ A) :
    loss A * ((2+rel A)*log (1+v/A)+2*rel A/A) ≤ deltaCost A := by
  have ha : 0 < A := by linarith
  have hl : log (1+v/A) ≤ 1 := by
    linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+v/A),(div_le_one ha).mpr hv']
  have hr := rel35 hA
  have hp : 0 ≤ rel A := by unfold rel; positivity
  have h : 2*rel A/A ≤ 1/100 := by
    rw [div_le_iff₀ ha]
    unfold delta at hr
    linarith
  apply le_trans _ (loss35 hA)
  apply mul_le_mul_of_nonneg_left _ (loss_nonneg ha)
  unfold delta at hr
  linarith only [h,hr,mul_le_of_le_one_right (by linarith : 0 ≤ 2+rel A) hl]

set_option maxHeartbeats 1000000 in
lemma factor_pos : 0 ≤ factor d := by
  unfold factor
  apply div_nonneg _ (by norm_num)
  rw [sub_nonneg, div_le_one d.bpos]
  linarith only [d.bmin]

set_option maxHeartbeats 1000000 in
lemma deltaCost_pos (hA : 0 < A) : 0 ≤ deltaCost A := by unfold deltaCost delta; positivity

set_option maxHeartbeats 1000000 in
lemma price35 (hb : 106 ≤ d.b) (hA : 35.8 ≤ A)
    (hv : v ≤ u) (hu : u ≤ A) :
    price d A v ≤ factor d * K A (k u) + deltaCost A := by
  have ha : 0 < A := by linarith
  unfold price
  split
  · rename_i hv'
    have hm := K_mono ha (k_bounds hv').1 (k_mono hv) ((k_bounds (hv'.trans hv)).2.trans hu)
    exact add_le_add ((t16 d hb ha hv' (hv.trans hu)).trans
      (mul_le_mul_of_nonneg_left hm (factor_pos d))) (allowance35 hA hv' (hv.trans hu))
  · exact add_nonneg (mul_nonneg (factor_pos d) (K_pos ha _)) (deltaCost_pos ha)

end SignedReflection.Reciprocal.Window
end
end

/- Chen.Estimates.Upper.ReciprocalS09 -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real Targets SpectralChen.Intervals.Rows.Ordered Finset
variable (d : Cell) {A w t Z : ℝ} {N m : ℕ} {x : ℕ → ℝ}

set_option maxHeartbeats 1300000 in
def w₀ := d.b-2*d.Y
set_option maxHeartbeats 1300000 in
def envelope (A t : ℝ) := K A (k (d.b-t-2*A))
set_option maxHeartbeats 1300000 in
def Θ (A : ℝ) (x : ℕ → ℝ) (m : ℕ) := cost 0.002 x m (envelope d A)
set_option maxHeartbeats 1300000 in
def S := log (w₀ d / d.Z) + 0.002
set_option maxHeartbeats 1300000 in
def panels (j : ℕ) := d.Z + (j:ℝ)*(w₀ d-d.Z)/1024
set_option maxHeartbeats 1300000 in
def s09cost (A : ℝ) := 3*d.b/2 *
  ((1+delta)^2 * factor d * Θ d A (panels d) 1024 + deltaCost A*S d)

set_option maxHeartbeats 1300000 in
lemma mesh1024 (hz : d.Z ≤ w₀ d) : Mesh (panels d) 1024 d.Z (w₀ d) := by
  refine ⟨by simp [panels],?_,?_⟩
  · unfold panels
    push_cast
    ring
  intro i j hij
  have h := sub_nonneg.mpr hz
  unfold panels
  gcongr

set_option maxHeartbeats 1300000 in
lemma short_log {q : ℕ} (hq : q ∈ d.short N) :
    q.Prime ∧ exp d.Z < (q:ℝ) ∧ log q ∈ Set.Ioc d.Z (w₀ d) := by
  obtain ⟨h₀,h₁,h₂,_⟩ := mem_filter.mp hq
  have hp : 0 < (q:ℝ) := by exact_mod_cast h₁.pos
  refine ⟨h₁,h₂,(lt_log_iff_exp_lt hp).mpr h₂,(log_le_iff_le_exp hp).mpr ?_⟩
  exact (Nat.le_floor_iff (exp_pos _).le).mp (Nat.lt_succ_iff.mp (mem_range.mp h₀))

set_option maxHeartbeats 1300000 in
lemma short_cumulative (hz : 0 < d.Z)
    (h : ∀ t ∈ Set.Icc d.Z (w₀ d), ∀ s : Finset ℕ,
      (∀ p ∈ s, p.Prime ∧ exp d.Z < (p:ℝ) ∧ (p:ℝ) ≤ exp t) →
      (∑ p ∈ s, 1/(p:ℝ)) ≤ log (t/d.Z)+0.002) :
    Cumulative (d.short N) d.Z (w₀ d) 0.002 := by
  refine ⟨hz,fun _ hq => (short_log d hq).2.2.1,fun _ hq => (short_log d hq).2.2.2,?_⟩
  intro t ht
  apply h t ht
  intro q hq
  obtain ⟨h₀,h₁⟩ := mem_filter.mp hq
  obtain ⟨hp,hp',_⟩ := short_log d h₀
  exact ⟨hp,hp',(log_le_iff_le_exp (by exact_mod_cast hp.pos : 0 < (q:ℝ))).mp h₁⟩

set_option maxHeartbeats 1300000 in
lemma env_anti (ha : A = d.Y-d.h) (hA : 0 < A) (hu : d.b-d.Z-2*A ≤ A) :
    AntitoneOn (envelope d A) (Set.Icc d.Z (w₀ d)) := by
  intro a h₁ b h₂ h
  have hp : 0 ≤ d.b-b-2*A := by
    have hh := h₂.2
    unfold w₀ at hh
    linarith only [hh,ha,d.hpos]
  have hq : d.b-b-2*A ≤ d.b-a-2*A := by linarith
  exact K_mono hA (k_bounds hp).1 (k_mono hq)
    ((k_bounds (hp.trans hq)).2.trans (by linarith only [h₁.1,hu]))

set_option maxHeartbeats 1300000 in
theorem s09sum (ha : A = d.Y-d.h) (hA : 35.8 ≤ A) (hb : 106 ≤ d.b)
    (hu : d.b-d.Z-2*A ≤ A) (hl : log N ≤ d.b)
    (hc : Cumulative (d.short N) d.Z (w₀ d) 0.002)
    (hx : Mesh x m d.Z (w₀ d)) :
    (∑ q ∈ d.short N, price d A (log N-log q-2*A)/q) ≤
      (1+delta)^2 * factor d * Θ d A x m + deltaCost A*S d := by
  have h : 0 < A := by linarith
  have hm := env_anti d ha h hu
  have hF : ∀ t ∈ Set.Icc d.Z (w₀ d), 0 ≤ envelope d A t := fun _ _ => K_pos h _
  have hp := grid_price hc hx hm hF
  have hz : d.Z ≤ w₀ d := hx.start.symm.trans_le (hx.mem 0 (Nat.zero_le m)).2
  have hΘ : 0 ≤ Θ d A x m :=
    le_trans (sum_nonneg fun q hq =>
      div_nonneg (hF _ (Set.Ioc_subset_Icc_self (short_log d hq).2.2)) (Nat.cast_nonneg _)) hp
  calc
    _ ≤ ∑ q ∈ d.short N, (factor d * (envelope d A (log q)/q) + deltaCost A * (1/(q:ℝ))) := by
      apply sum_le_sum
      intro q hq
      have hq' := (short_log d hq).2.2
      have h₁ := price35 d hb hA (by linarith : log N-log q-2*A ≤ d.b-log q-2*A)
        (by linarith only [hu,hq'.1])
      apply (div_le_div_of_nonneg_right h₁ (Nat.cast_nonneg q)).trans
      unfold envelope
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      apply add_le_add
      · apply (mul_le_mul_of_nonneg_left hp (factor_pos d)).trans
        apply mul_le_mul_of_nonneg_right _ hΘ
        exact le_mul_of_one_le_left (factor_pos d) (by norm_num [delta])
      exact mul_le_mul_of_nonneg_left (hc.total hz) (deltaCost_pos h)

set_option maxHeartbeats 1300000 in
theorem s09_grid (g : GRH) (hh : d.h = 1/64) (ha : A = d.Y-d.h)
    (hA : 35.8 ≤ A) (hb : 106 ≤ d.b) (hz : d.Z ≤ w₀ d)
    (hu : d.b-d.Z-2*A ≤ A) (hn : 0 < N) (hl : log N ≤ d.b)
    (hc : Cumulative (d.short N) d.Z (w₀ d) 0.002) :
    d.L N (fun _ => 1) ≤ N/6 * s09cost d A := by
  have := d.bpos
  apply (finite_main d g hh ha (by linarith) (by linarith) hn).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (s09sum d ha hA hb hu hl hc (mesh1024 d hz)) (by positivity)) (by positivity)

end SignedReflection.Reciprocal.Window
end
end

/- Chen.Estimates.Upper.ReciprocalFastSlice -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Window.Fast
open Real MeasureTheory
variable {A c k l r L : ℝ}

set_option maxHeartbeats 1400000 in
lemma K_cont (hA : 0 < A) : Continuous (K A) := by
  have he : K A = fun t => 2*log (1+max 0 t/A)/(2*A+max 0 t) := by
    ext t
    rw [K_max A t,K,ite_eq_left (le_max_left _ _)]
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro t
  have hm : 0 ≤ max 0 t := le_max_left _ _
  fun_prop (disch := positivity)

set_option maxHeartbeats 1400000 in
lemma log_lower (hl : 0 < l) (hr : 0 < r) : (r-l)/r ≤ log (r/l) := by
  have h := log_le_sub_one_of_pos (div_pos hl hr)
  rw [log_div hl.ne' hr.ne'] at h
  rw [log_div hr.ne' hl.ne',sub_div,div_self hr.ne']
  linarith only [h]

set_option maxHeartbeats 1400000 in
lemma affine_price (hA : 0 < A) (hl : 0 < l) (hlr : l < r)
    (hk : 0 ≤ k) (hc : k*r ≤ c) (hc' : c-k*l ≤ A)
    (hL : log (r/l) ≤ L) (hL' : L ≤ (r-l)/l) :
    (∫ t in Set.Ioc l r, K A (c-k*t)/t) ≤ L*K A (c-k*((r-l)/L)) := by
  have hr := hl.trans hlr
  have hlo := (log_lower hl hr).trans hL
  have hp := (div_pos (sub_pos.mpr hlr) hr).trans_le hlo
  have hu : (r-l)/L ≤ r := (div_le_iff₀ hp).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ hr).mp hlo)
  have hv : l ≤ (r-l)/L := (le_div_iff₀ hp).mpr
    (by rw [mul_comm]; exact (le_div_iff₀ hl).mp hL')
  let u := c-k*((r-l)/L)
  have h₁ : 0 ≤ u := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hu hk).trans hc)
  have h₂ : u ≤ A := le_trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hv hk)) hc'
  let m := slope A u
  let b := K A u + m*(c-u)
  have hm : 0 ≤ m := slope_pos hA h₁ h₂
  have hb : 0 ≤ b := add_nonneg (K_pos hA _) (mul_nonneg hm (by
    unfold u
    rw [sub_sub_cancel]
    exact mul_nonneg hk (div_nonneg (sub_nonneg.mpr hlr.le) hp.le)))
  have hmain := int_div (b := r) hl (show Continuous (fun t : ℝ => K A (c-k*t)) from
    (K_cont hA).comp (by fun_prop))
  have hi := int_div (b := r) hl (show Continuous (fun _ : ℝ => b) from continuous_const)
  have hj : IntegrableOn (fun _ => m*k) (Set.Ioc l r) :=
    continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hh : (∫ t in Set.Ioc l r, K A (c-k*t)/t) ≤ ∫ t in Set.Ioc l r, b/t-m*k := by
    apply setIntegral_mono_on hmain (hi.sub hj) measurableSet_Ioc
    intro t ht
    have ht₀ := hl.trans ht.1
    have ht₁ := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left ht.2 hk).trans hc)
    change K A (c-k*t)/t ≤ b/t-m*k
    rw [div_le_iff₀ ht₀,sub_mul,div_mul_cancel₀ _ ht₀.ne']
    unfold b m
    linarith only [tangent hA h₁ h₂ ht₁]
  rw [integral_sub hi hj,int_const_div hl hlr.le,setIntegral_const,Real.volume_real_Ioc_of_le hlr.le,
    smul_eq_mul] at hh
  refine hh.trans ((sub_le_sub (mul_le_mul_of_nonneg_left hL hb) le_rfl).trans ?_)
  change b*L-(r-l)*(m*k) ≤ L*K A u
  have he : (c-u)*L = k*(r-l) := by
    unfold u
    rw [sub_sub_cancel,mul_assoc,div_mul_cancel₀ _ hp.ne']
  unfold b
  linarith only [congrArg (m * ·) he]

end SignedReflection.Reciprocal.Window.Fast
end
end

/- Chen.Estimates.Upper.ReciprocalS09Main -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real Targets SpectralChen.Intervals.Rows.Ordered

theorem s09_main (d : Cell) (g : GRH) {A : ℝ} (hh : d.h = 1/64) (ha : A = d.Y-d.h)
    (hA : 35.8 ≤ A) (hb : 106 ≤ d.b) (hz₀ : 9.875 ≤ d.Z) (hz : d.Z ≤ w₀ d)
    (hu : d.b-d.Z-2*A ≤ A) {N : ℕ} (hn : 0 < N) (hl : log N ≤ d.b) :
    d.L N (fun _ => 1) ≤ N/6 * s09cost d A :=
  s09_grid d g hh ha hA hb hz hu hn hl
    (short_cumulative d (by linarith) fun _ ht s hs => Grid.T15 g hz₀ ht.1 s hs)

end SignedReflection.Reciprocal.Window
end
end

/- Chen.Estimates.Middle.ReciprocalSmallMoment -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Window.Small
open Real MeasureTheory SpectralChen.Intervals.Rows.Ordered

set_option maxHeartbeats 1600000 in
def penalty (x : ℝ) := base x * (0.7 - (1-25*x/(12*42))*minor (1-x))

set_option maxHeartbeats 1600000 in
lemma moment2 :
    (∫ x in Set.Ioc (0:ℝ) 1, base x * minor (1-x) * (1-x)) =
      1/20+1/60+1/126+1/224-0.675/132 := by
  have he : (fun x => base x * minor (1-x) * (1-x)) =
      fun x => base (1-x) * minor (1-x) * (1-x) := by
    ext x
    simp [base,mul_comm]
  rw [he,←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun x => base x*minor x*x) 1,
    sub_self,sub_zero,intervalIntegral.integral_of_le zero_le_one]
  have hh : (fun x => base x * minor x * x) = fun x =>
      base x*x^2 + base x*x^3/2 + base x*x^4/3 + base x*x^5/4 - 0.675*(base x*x^9) := by
    ext
    unfold minor Cell.correction
    ring
  have hb : Continuous base := by unfold base; fun_prop
  rw [hh,integral_sub (int_unit (by fun_prop)) (int_unit (by fun_prop)),
    integral_add (int_unit (by fun_prop)) (int_unit (by fun_prop)),
    integral_add (int_unit (by fun_prop)) (int_unit (by fun_prop)),
    integral_add (int_unit (by fun_prop)) (int_unit (by fun_prop)),
    integral_div,integral_div,integral_div,integral_const_mul,moment,moment,moment,moment,moment]
  norm_num

set_option maxHeartbeats 1600000 in
lemma penalty_cont : Continuous penalty := by unfold penalty base minor Cell.correction; fun_prop

set_option maxHeartbeats 1600000 in
lemma penalty_mean : (∫ x in Set.Ioc (0:ℝ) 1, penalty x) ≤ 0 := by
  have he : penalty = fun x => 0.7*base x - (1-25/(12*42))*(base x * minor (1-x))
      - (25/(12*42))*(base x * minor (1-x) * (1-x)) := by
    ext
    unfold penalty
    ring
  have hb : Continuous base := by unfold base; fun_prop
  have hc : Continuous minor := by unfold minor Cell.correction; fun_prop
  rw [he,integral_sub (int_unit (by fun_prop)) (int_unit (by fun_prop)),
    integral_sub (int_unit (by fun_prop)) (int_unit (by fun_prop)),
    integral_const_mul,integral_const_mul,integral_const_mul,baseline,minor_moment,moment2]
  norm_num

end SignedReflection.Reciprocal.Window.Small
end
end

/- Chen.Estimates.Middle.ReciprocalSmallT16 -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Window.Small
open Real MeasureTheory SpectralChen.Intervals.Rows.Ordered
variable (d : Cell) {A v x : ℝ}

set_option maxHeartbeats 1500000 in
lemma W_lower (hb : 42 ≤ d.b) (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    (1-25*x/(12*42))*base x ≤ d.W x := by
  have h₀ : 0 ≤ base x := mul_nonneg hx.1.le (sub_nonneg.mpr hx.2)
  have h₁ : Cell.correction x ≤ 25*x/12 := by
    unfold Cell.correction
    have hr (n : ℕ) : x^(n+1) ≤ x := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hx.1.le (pow_le_one₀ hx.1.le hx.2)
    linarith only [show x^2 ≤ x from hr 1,show x^3 ≤ x from hr 2,show x^4 ≤ x from hr 3]
  rw [Cell.W,Cell.w,ite_eq_left ⟨hx.1.le,hx.2⟩,mul_comm]
  apply mul_le_mul_of_nonneg_left _ h₀
  rw [sub_le_sub_iff_left,div_le_iff₀ d.bpos]
  linarith only [h₁,mul_le_mul_of_nonneg_right hb hx.1.le]

set_option maxHeartbeats 1500000 in
lemma penalty_bound (hb : 42 ≤ d.b) (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    d.W x * (0.7-minor (1-x)) ≤ penalty x := by
  have h₁ : d.W x ≤ base x := by
    have h := (d.W_bounds x).2
    rw [Cell.w,ite_eq_left ⟨hx.1.le,hx.2⟩] at h
    exact h
  have h₂ := mul_le_mul_of_nonneg_right (W_lower d hb hx)
    (minor_range (sub_nonneg.mpr hx.2) (sub_le_self _ hx.1.le)).1
  unfold penalty
  linarith only [h₁,h₂]

set_option maxHeartbeats 1500000 in
lemma shifted (hb : 42 ≤ d.b) (hA : 0 < A) (hv : 0 ≤ v) (hv' : v ≤ A)
    (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    d.W x * K A (v+log x) ≤
      d.W x * K A (k v) + (slope A (k v)*coeff v) * penalty x := by
  obtain ⟨hk,hk'⟩ := k_bounds hv
  have hs := slope_pos hA hk (hk'.trans hv')
  have h₁ := (coeff_bounds hv).1
  have hw := (d.W_bounds x).1
  have hu : max 0 (v+log x) - k v ≤ coeff v * (0.7-minor (1-x)) := by
    rw [k_eq]
    linarith only [argument_bound hv hx.1 hx.2]
  rw [K_max A (v+log x)]
  have h₂ := tangent hA hk (hk'.trans hv') (le_max_left 0 (v+log x))
  have h₃ := mul_le_mul_of_nonneg_left (penalty_bound d hb hx) (mul_nonneg hs h₁)
  linarith only [mul_le_mul_of_nonneg_left h₂ hw,
    mul_le_mul_of_nonneg_left hu (mul_nonneg hw hs),h₃]

set_option maxHeartbeats 1500000 in
theorem t16 (hb : 42 ≤ d.b) (hA : 0 < A) (hv : 0 ≤ v) (hv' : v ≤ A) :
    I d A v ≤ (1-0.7/d.b)/6 * K A (k v) := by
  have h₁ := int_unit (show Continuous (fun x => d.W x * K A (k v)) from
    (continuous_W d).mul continuous_const)
  have h₂ := int_unit (show Continuous (fun x => slope A (k v)*coeff v * penalty x) from
    continuous_const.mul penalty_cont)
  let rhs := fun x => d.W x*K A (k v) + slope A (k v)*coeff v * penalty x
  have hi : I d A v ≤ ∫ x in Set.Ioc (0:ℝ) 1, rhs x := by
    refine integral_mono_of_nonneg ?_ (h₁.add h₂) ?_
    · filter_upwards with x
      exact mul_nonneg (d.W_bounds _).1 (K_pos hA _)
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
      exact shifted d hb hA hv hv' hx
  unfold rhs at hi
  rw [integral_add h₁ h₂,integral_mul_const,integral_const_mul] at hi
  have hs := slope_pos hA (k_bounds hv).1 ((k_bounds hv).2.trans hv')
  have he := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs (coeff_bounds hv).1) penalty_mean
  linarith only [hi,he,mul_le_mul_of_nonneg_right (avg_W d) (K_pos hA (k v))]

end SignedReflection.Reciprocal.Window.Small
end
end

/- Chen.Estimates.Middle.ReciprocalSmallPrice -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Window.Small
open Real SpectralChen.Intervals.Rows.Ordered
variable (d : Cell) {A v u : ℝ}

set_option maxHeartbeats 1000000 in
lemma rel15 (hA : 15.16 ≤ A) : rel A ≤ 0.01 := by
  have h : 1024 ≤ exp (15.16/2) := by
    rw [←log_le_iff_le_exp (by norm_num : (0:ℝ)<1024),show (1024:ℝ)=2^10 by norm_num,log_pow]
    push_cast
    linarith only [log_two_lt_d9]
  apply (rel_decreasing (by norm_num) hA).trans
  rw [rel,neg_div,exp_neg]
  field_simp
  linarith only [h]

set_option maxHeartbeats 1000000 in
def cost (A : ℝ) := loss A * 1.42

set_option maxHeartbeats 1000000 in
lemma allowance15 (hA : 15.16 ≤ A) (hv : 0 ≤ v) (hv' : v ≤ A) :
    loss A * ((2+rel A)*log (1+v/A)+2*rel A/A) ≤ cost A := by
  have ha : 0 < A := by linarith
  have hl : log (1+v/A) ≤ 0.694 := (log_le_log (by positivity)
    (show 1+v/A ≤ 2 by linarith only [(div_le_one ha).mpr hv'])).trans
    (by linarith only [log_two_lt_d9])
  have hr := rel15 hA
  have hp : 0 ≤ rel A := by unfold rel; positivity
  have h : 2*rel A/A ≤ 1/100 := by
    rw [div_le_iff₀ ha]
    linarith
  apply mul_le_mul_of_nonneg_left _ (loss_nonneg ha)
  linarith only [h,hr,mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 2+rel A)]

set_option maxHeartbeats 1000000 in
lemma cost_pos (hA : 0 < A) : 0 ≤ cost A := mul_nonneg (loss_nonneg hA) (by norm_num)

set_option maxHeartbeats 1000000 in
lemma price15 (hb : 42 ≤ d.b) (hA : 15.16 ≤ A)
    (hv : v ≤ u) (hu : u ≤ A) :
    price d A v ≤ factor d * K A (k u) + cost A := by
  have ha : 0 < A := by linarith
  unfold price
  split
  · rename_i hv'
    have hm := K_mono ha (k_bounds hv').1 (k_mono hv) ((k_bounds (hv'.trans hv)).2.trans hu)
    exact add_le_add ((t16 d hb ha hv' (hv.trans hu)).trans
      (mul_le_mul_of_nonneg_left hm (factor_pos d))) (allowance15 hA hv' (hv.trans hu))
  · exact add_nonneg (mul_nonneg (factor_pos d) (K_pos ha _)) (cost_pos ha)

end SignedReflection.Reciprocal.Window.Small
end
end

/- Chen.Estimates.Upper.ReciprocalFastNat -/
section
namespace SignedReflection.Reciprocal.Window.Fast

def D : ℕ := 2^52

def num (n d : ℕ) : ℕ :=
  2*n*((105*d^4 + 35*n^2*d^2 + 21*n^4)*(d^2-n^2) + 15*n^6)
def den (n d : ℕ) : ℕ := 105*d^5*(d^2-n^2)
def p (a b : ℕ) := num (b-a) (b+a)
def q (a b : ℕ) := den (b-a) (b+a)
def up (a b : ℕ) := a/b+1
def logval (a b : ℕ) := up (D*p a b) (q a b)
def kern (a t m : ℕ) := up (D*m*2*p a (a+t)) ((2*a+t)*q a (a+t))

def branch (l r a c m : ℕ) :=
  let u := p l r
  let v := q l r
  let t := c*u - (r-l)*v
  up (D*m*2*u*u*p (a*u) (a*u+t)) (v*(2*a*u+t)*q (a*u) (a*u+t))

def W (h y : ℕ) := h-2*y
def A (y : ℕ) := 80*(y-2)
def Z (z : ℕ) := 80*z
def U (h y : ℕ) := 80*W h y+320
def C (h y : ℕ) := U h y-7168
def J (h z y : ℕ) := 10*(W h y-188-z)
def x (h z y i : ℕ) := Z z+i*J h z y
def step (h z y i : ℕ) :=
  branch (x h z y i) (x h z y (i+1)) (A y) (C h y) 10240
def part (h z y : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => part h z y i + step h z y i

def θ (h z y : ℕ) :=
  up (kern (A y) (C h y-Z z) 10240) 500 +
  part h z y 8 +
  branch (8*x h z y 8) (8*(80*W h y)) (15*A y) (8*U h y) (15*10240)

def S (h z y : ℕ) := up D 500 + logval z (2*z) + logval (2*z) (W h y)
def M (h z y : ℕ) :=
  up ((10*h-896)*θ h z y) 5120 + up (3*h*24*S h z y) (2*27*(y-2)*1000000)

end SignedReflection.Reciprocal.Window.Fast
end

/- Chen.Estimates.Upper.ReciprocalFastLog -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Window.Fast
open Real

set_option maxHeartbeats 1800000 in
def Ulog (z : ℝ) := 2*(z+z^3/3+z^5/5+z^7/(7*(1-z^2)))
set_option maxHeartbeats 1800000 in
def gap (z : ℝ) := Ulog z - (log (1+z)-log (1-z))

set_option maxHeartbeats 1800000 in
lemma gap_d {z : ℝ} (h : z ∈ Set.Ico (0:ℝ) 1) :
    HasDerivAt gap (4*z^8/(7*(1-z^2)^2)) z := by
  have h₁ : 0 < 1+z := by linarith [h.1]
  have h₂ : 0 < 1-z := by linarith [h.2]
  have h₃ : 0 < 1-z^2 := by nlinarith only [mul_pos h₁ h₂]
  have hi := hasDerivAt_id' z
  have hc := hasDerivAt_const z (1:ℝ)
  have hq := (hi.pow 7).div (((hc.sub (hi.pow 2)).const_mul 7))
    (by simpa using (show (7:ℝ)*(1-z^2) ≠ 0 by positivity))
  have hp := (((hi.add ((hi.pow 3).div_const 3)).add
    ((hi.pow 5).div_const 5)).add hq).const_mul 2
  have hl := ((hc.add hi).log h₁.ne').sub ((hc.sub hi).log h₂.ne')
  unfold gap Ulog
  convert hp.sub hl using 1
  simp
  field_simp
  ring

set_option maxHeartbeats 1800000 in
lemma Ulog_bound {z : ℝ} (h : z ∈ Set.Ico (0:ℝ) 1) :
    log (1+z)-log (1-z) ≤ Ulog z := by
  have hm : MonotoneOn gap (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico _ _)
      (fun t ht => (gap_d ht).continuousAt.continuousWithinAt)
      (fun t ht => (gap_d (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(gap_d (interior_subset ht)).deriv]
    positivity
  have hh := hm (show (0:ℝ) ∈ Set.Ico 0 1 from ⟨le_rfl,zero_lt_one⟩) h h.1
  rw [gap,gap] at hh
  norm_num [Ulog] at hh
  unfold Ulog
  linarith only [hh]

set_option maxHeartbeats 1800000 in
lemma ratio_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    log (b/a) ≤ Ulog ((b-a)/(b+a)) := by
  have hb := ha.trans_le hab
  have hh : (b-a)/(b+a) ∈ Set.Ico (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hab) (by positivity),
     (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hp : 0 < 1+(b-a)/(b+a) := by linarith [hh.1]
  have hq : 0 < 1-(b-a)/(b+a) := by linarith [hh.2]
  have h := Ulog_bound hh
  rw [←log_div hp.ne' hq.ne',
    show (1+(b-a)/(b+a))/(1-(b-a)/(b+a)) = b/a by rw [div_eq_div_iff hq.ne' ha.ne']; field_simp; ring] at h
  exact h

set_option maxHeartbeats 1800000 in
lemma numden {n d : ℕ} (h : n < d) : 0 < den n d ∧
    Ulog ((n:ℝ)/d) = (num n d:ℝ)/den n d := by
  have hd : 0 < d := by omega
  have hn : n^2 < d^2 := Nat.pow_lt_pow_left h (by decide)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hh : (n:ℝ) < d := by exact_mod_cast h
  have h₂ : 0 < (d:ℝ)^2 - n^2 := sub_pos.mpr (by exact_mod_cast hn)
  have h₁ : 0 < 1-((n:ℝ)/d)^2 := by
    rw [div_pow,sub_pos,div_lt_one (by positivity)]
    exact sub_pos.mp h₂
  constructor
  · unfold den
    exact Nat.mul_pos (by positivity) (Nat.sub_pos_of_lt hn)
  · unfold num den Ulog
    rw [Nat.cast_mul,Nat.cast_mul (105*d^5) (d^2-n^2)]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hn.le,Nat.cast_pow]
    push_cast
    field_simp
    ring

set_option maxHeartbeats 1800000 in
lemma pq_log {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    0 < (q a b:ℝ) ∧ log ((b:ℝ)/a) ≤ (p a b:ℝ)/q a b := by
  have h := numden (show b-a < b+a by omega)
  refine ⟨by exact_mod_cast h.1,?_⟩
  unfold p q
  rw [←h.2,Nat.cast_sub hab,Nat.cast_add]
  exact ratio_log (by exact_mod_cast ha) (by exact_mod_cast hab)

set_option maxHeartbeats 1800000 in
lemma Ulog_upper {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) : Ulog z ≤ 2*z/(1-z^2) := by
  have h : 0 < 1-z^2 := sub_pos.mpr (pow_lt_one₀ hz hz' (by decide))
  unfold Ulog
  field_simp
  linarith only [pow_nonneg hz 3,pow_nonneg hz 5,pow_nonneg hz 7]

set_option maxHeartbeats 1800000 in
lemma pq_upper {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (p a b:ℝ)/q a b ≤ ((b:ℝ)-a)/a := by
  have h := numden (show b-a < b+a by omega)
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hb := hp.trans_le hab'
  have hz : 0 ≤ ((b:ℝ)-a)/(b+a) := div_nonneg (sub_nonneg.mpr hab') (by positivity)
  have hz' : ((b:ℝ)-a)/(b+a) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  unfold p q
  rw [←h.2,Nat.cast_sub hab,Nat.cast_add]
  apply (Ulog_upper hz hz').trans
  have h₁ : 0 < 1-(((b:ℝ)-a)/(b+a))^2 := sub_pos.mpr (pow_lt_one₀ hz hz' (by decide))
  rw [div_le_div_iff₀ h₁ hp]
  field_simp
  linarith only [mul_nonneg hp.le (sq_nonneg ((b:ℝ)-a))]

set_option maxHeartbeats 1800000 in
lemma up_bound {a b : ℕ} (hb : 0 < (b:ℝ)) : (a:ℝ)/b ≤ up a b := by
  rw [div_le_iff₀ hb]
  have h : 0 < b := by exact_mod_cast hb
  have hh : a < (a/b+1)*b := (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _)
  exact_mod_cast hh.le

set_option maxHeartbeats 1800000 in
lemma D_pos : 0 < (D:ℝ) := by norm_num [D]
set_option maxHeartbeats 1800000 in
lemma logval_bound {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    log ((b:ℝ)/a) ≤ (logval a b:ℝ)/D := by
  obtain ⟨hq,h⟩ := pq_log ha hab
  apply h.trans
  rw [logval,le_div_iff₀ D_pos]
  apply le_trans _ (up_bound hq)
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

end SignedReflection.Reciprocal.Window.Fast
end
end

/- Chen.Estimates.Middle.ReciprocalSmallState -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Small
open Real Finset SpectralChen.Intervals.Rows.Ordered.Grid
open Window.Fast
variable {a b : ℝ} {n k d l r : ℕ}

set_option maxHeartbeats 1200000 in
lemma log_ratio (ha : 0 < a) (hab : a ≤ b) :
    2*(b-a)/(b+a) ≤ log b-log a := by
  have hb := ha.trans_le hab
  let f := fun t => log t - 2*(t-a)/(t+a)
  have h : ∀ t ∈ Set.Ici a, HasDerivAt f ((t-a)^2/(t*(t+a)^2)) t := by
    intro t ht
    have hp := ha.trans_le ht
    have hi := hasDerivAt_id' t
    have h₀ := (((hi.sub_const a).const_mul 2).div (hi.add_const a) (by positivity))
    unfold f
    convert (hasDerivAt_log hp.ne').sub h₀ using 1
    simp
    field_simp
    ring
  have hm : MonotoneOn f (Set.Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t ht => (h t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have hp := ha.trans_le (show a ≤ t from interior_subset ht)
    rw [(h t (interior_subset ht)).deriv]
    positivity
  have he := hm (Set.mem_Ici.mpr le_rfl) hab hab
  simp only [f,sub_self,mul_zero,zero_div,sub_zero] at he
  linarith only [he]

set_option maxHeartbeats 1200000 in
lemma mid_debit (ha : 3 < a) :
    2/((a-1)*log (a-1)) ≤ log (log a)-log (log (a-2)) := by
  have ha₁ : 0 < a := by linarith
  have ha₂ : 0 < a-2 := by linarith
  have ha₃ : 0 < a-1 := by linarith
  have hl := log_pos (by linarith : 1 < a-2)
  have hu := log_pos (by linarith : 1 < a)
  have hm := log_pos (by linarith : 1 < a-1)
  have h₁ := log_ratio ha₂ (show a-2 ≤ a by linarith)
  have h₂ : log a + log (a-2) ≤ 2*log (a-1) := by
    rw [←log_mul ha₁.ne' ha₂.ne',show 2*log (a-1) = log ((a-1)^2) by rw [log_pow]; norm_num]
    apply log_le_log (by positivity)
    nlinarith
  have h₃ := log_le_log ha₂ (show a-2 ≤ a by linarith)
  apply le_trans _ (log_ratio hl h₃)
  rw [show 2 / ((a-1)*log (a-1)) = 2*(2/(a-1))/(2*log (a-1)) by field_simp]
  apply div_le_div₀ (by linarith) _ (by positivity) h₂
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ h₁
  exact le_of_eq (by field_simp;ring)

set_option maxHeartbeats 1200000 in
def State (n b : ℕ) : Prop := ∀ u, log n ≤ u → Cap (log n) u (b/scale)

set_option maxHeartbeats 1200000 in
lemma odd_gap (hn : 3 < n) (ho : n % 2=1) (hu : log (↑(n-2:ℕ):ℝ) ≤ a)
    {p : ℕ} (hp : p.Prime) (he : exp a < p) : n ≤ p := by
  have h₀ : 0 < (↑(n-2:ℕ):ℝ) := by exact_mod_cast (show 0 < n-2 by omega)
  have h : n-2 < p := by exact_mod_cast ((log_le_iff_le_exp h₀).mp hu).trans_lt he
  have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  omega

set_option maxHeartbeats 1200000 in
lemma backward (hn : 3 < n) (ho : n % 2=1)
    (hd : d = 0 ∨ 1 < d ∧ d < n ∧ n % d = 0) (h : State n r)
    (ha : 0 < a) (hu : log (↑(n-2:ℕ):ℝ) ≤ a)
    (he : (r:ℝ)/scale + (charge n d:ℝ)/scale - (log (log n)-log a) ≤ (l:ℝ)/scale) :
    ∀ v, a ≤ v → Cap a v (l/scale) := by
  intro v hv s hs
  have h₁ := log_le_log ha hv
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq : (0:ℝ) ≤ l/scale := by positivity
  rcases le_or_gt (log n) v with hl|hl
  · have h₂ := h v hl (s.erase n) (by
      intro p hps
      obtain ⟨h₀,hp'⟩ := mem_erase.mp hps
      obtain ⟨hpp,hp₁,hp₂⟩ := hs p hp'
      have hle := odd_gap hn ho hu hpp hp₁
      rw [exp_log hp]
      exact ⟨hpp,by exact_mod_cast (show n < p by omega),hp₂⟩)
    by_cases hj : n ∈ s
    · rw [←sum_erase_add _ _ hj]
      linarith only [he,h₂,charge_le (by omega) (hs n hj).1 hd]
    · rw [erase_eq_of_notMem hj] at h₂
      linarith only [he,h₂,show (0:ℝ) ≤ charge n d/scale by positivity]
  · have hem : s = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp'
      obtain ⟨hpp,hp₁,hp₂⟩ := hs p hp'
      have hle := Nat.cast_le (α := ℝ) |>.mpr (odd_gap hn ho hu hpp hp₁)
      exact ((lt_log_iff_exp_lt hp).mp hl).not_ge (hle.trans hp₂)
    rw [hem,sum_empty]
    linarith only [h₁,hq]

end SignedReflection.Reciprocal.Small
end
end

/- Chen.Estimates.Upper.ReciprocalFastBranch -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Window.Fast
open Real MeasureTheory
variable {l r a c m t u v : ℕ} {d : ℝ}

set_option maxHeartbeats 1700000 in
lemma up_scale {a b : ℕ} (hb : 0 < (b:ℝ)) :
    (a:ℝ)/b/D ≤ (up a b:ℝ)/D :=
  div_le_div_of_nonneg_right (up_bound hb) D_pos.le

set_option maxHeartbeats 1700000 in
lemma scale_K (ha : 0 < a) (hm : 0 < m) (hu : 0 < u) (t : ℕ) :
    K ((a:ℝ)/m) (t/((m:ℝ)*u)) ≤
      (m:ℝ)*2*u*p (a*u) (a*u+t) / ((2*(a:ℝ)*u+t)*q (a*u) (a*u+t)) := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  obtain ⟨hq,h⟩ := pq_log (Nat.mul_pos ha hu) (Nat.le_add_right (a*u) t)
  have he : 1+(t/((m:ℝ)*u))/((a:ℝ)/m) = ((↑(a*u+t:ℕ)):ℝ)/(a*u:ℕ) := by
    push_cast
    field_simp
  rw [K,ite_eq_left (by positivity),he]
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
  exact le_of_eq (by field_simp)

set_option maxHeartbeats 1700000 in
lemma kern_bound (ha : 0 < a) (hm : 0 < m) (t : ℕ) :
    K ((a:ℝ)/m) (t/(m:ℝ)) ≤ (kern a t m:ℝ)/D := by
  have h := scale_K ha hm (show 0 < 1 by decide) t
  simp only [Nat.cast_one,mul_one] at h
  have hq := (pq_log ha (Nat.le_add_right a t)).1
  have hd := D_pos
  have hb : 0 < ((↑((2*a+t)*q a (a+t):ℕ)):ℝ) := by push_cast; positivity
  apply h.trans
  apply le_trans _ (up_scale hb)
  push_cast
  apply le_of_eq
  field_simp

set_option maxHeartbeats 1700000 in
lemma scaled_branch (ha : 0 < a) (hm : 0 < m) (hu : 0 < u) (hv : 0 < v) (t : ℕ) :
    (u:ℝ)/v*K ((a:ℝ)/m) (t/((m:ℝ)*u)) ≤
    (up (D*m*2*u*u*p (a*u) (a*u+t)) (v*(2*a*u+t)*q (a*u) (a*u+t)):ℝ)/D := by
  have hq := (pq_log (Nat.mul_pos ha hu) (Nat.le_add_right (a*u) t)).1
  have hd := D_pos
  have hb : 0 < ((↑(v*(2*a*u+t)*q (a*u) (a*u+t):ℕ)):ℝ) := by push_cast; positivity
  apply (mul_le_mul_of_nonneg_left (scale_K ha hm hu t) (by positivity : 0 ≤ (u:ℝ)/v)).trans
  apply le_trans _ (up_scale hb)
  push_cast
  apply le_of_eq
  field_simp

set_option maxHeartbeats 1700000 in
lemma branch_bound (ha : 0 < a) (hm : 0 < m) (hd : 0 < d)
    (hl : 0 < l) (hlr : l < r) (hc : r ≤ c) (hA : c ≤ a+l) :
    (∫ t in Set.Ioc ((l:ℝ)/d) (r/d),
      K ((a:ℝ)/m) (c/(m:ℝ)-d/m*t)/t) ≤ (branch l r a c m:ℝ)/D := by
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hl.trans hlr
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have h₁ : (l:ℝ) < r := by exact_mod_cast hlr
  have h₂ : (r:ℝ) ≤ c := by exact_mod_cast hc
  have h₃ : (c:ℝ) ≤ (a:ℝ)+l := by exact_mod_cast hA
  obtain ⟨hv,h⟩ := pq_log hl hlr.le
  have hu₀ := (log_lower hl' hr').trans h
  have hu := (div_pos (sub_pos.mpr h₁) hr').trans_le hu₀
  have hu' : 0 < (p l r:ℝ) := (div_pos_iff_of_pos_right hv).mp hu
  have hp : 0 < p l r := by exact_mod_cast hu'
  have hq : 0 < q l r := by exact_mod_cast hv
  have hL : log ((r/d)/(l/d)) ≤ (p l r:ℝ)/q l r := by
    rw [div_div_div_cancel_right₀ hd.ne']
    exact h
  have hL' : (p l r:ℝ)/q l r ≤ (r/d-l/d)/(l/d) := by
    rw [←sub_div,div_div_div_cancel_right₀ hd.ne']
    exact pq_upper hl hlr.le
  have ht : (r-l)*q l r ≤ c*p l r := by
    have h₀ := (div_le_div_iff₀ hr' hv).mp hu₀
    have h₄ : ((r:ℝ)-l)*(q l r:ℝ) ≤ (c:ℝ)*p l r := by
      linarith only [h₀,mul_le_mul_of_nonneg_right h₂ hu'.le]
    rw [←Nat.cast_sub hlr.le] at h₄
    exact_mod_cast h₄
  have ha' : 0 < (a:ℝ)/m := by positivity
  have hlr' := (div_lt_div_iff_of_pos_right hd).mpr h₁
  apply (affine_price ha' (div_pos hl' hd) hlr' (by positivity : 0 ≤ d/m)
    (show d/m*(r/d) ≤ (c:ℝ)/m by field_simp; exact h₂)
    (by field_simp; linarith only [h₃]) hL hL').trans
  let t := c*p l r - (r-l)*q l r
  have he : c/(m:ℝ)-d/m*((r/d-l/d)/((p l r:ℝ)/q l r)) = t/((m:ℝ)*p l r) := by
    unfold t
    rw [Nat.cast_sub ht,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hlr.le]
    field_simp
  rw [he]
  exact scaled_branch ha hm hp hq t

end SignedReflection.Reciprocal.Window.Fast
end
end

/- Chen.Estimates.Middle.ReciprocalSmallLog -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Small
open Real SpectralChen.Intervals.Rows.Ordered.Grid
open Window.Fast
variable {a b k n : ℕ}

set_option maxHeartbeats 1300000 in
def stepLog (a b : ℕ) := up (scale * p a b) (q a b)
set_option maxHeartbeats 1300000 in
def hiLog (n k : ℕ) := k*6931471810 + stepLog (2^k) n
set_option maxHeartbeats 1300000 in
def loLog (n k : ℕ) := k*6931471800 - stepLog n (2^k)

set_option maxHeartbeats 1300000 in
lemma stepLog_ge (ha : 0 < a) (hab : a ≤ b) :
    log ((b:ℝ)/a) ≤ (stepLog a b:ℝ)/scale := by
  obtain ⟨hq,h⟩ := pq_log ha hab
  apply h.trans
  rw [stepLog,le_div_iff₀ scale_pos]
  apply le_trans _ (up_bound hq)
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

set_option maxHeartbeats 1300000 in
lemma log_hi (hn : 2^k ≤ n) : log n ≤ (hiLog n k:ℝ)/scale := by
  have h := stepLog_ge (by positivity) hn
  have hp : 0 < n := by have := Nat.two_pow_pos k; omega
  rw [Nat.cast_pow,Nat.cast_ofNat,log_div (by positivity) (by positivity),log_pow] at h
  rw [hiLog,Nat.cast_add,Nat.cast_mul,add_div]
  have hu : (k:ℝ)*log 2 ≤ k*((6931471810:ℕ):ℝ)/scale := by
    unfold scale
    push_cast
    linarith only [mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg k)]
  linarith only [hu,h]

set_option maxHeartbeats 1300000 in
lemma log_lo (hp : 0 < n) (hn : n ≤ 2^k) : (loLog n k:ℝ)/scale ≤ log n := by
  have h := stepLog_ge hp hn
  rw [Nat.cast_pow,Nat.cast_ofNat,log_div (by positivity) (by positivity),log_pow] at h
  by_cases hq : stepLog n (2^k) ≤ k*6931471800
  · rw [loLog,Nat.cast_sub hq,Nat.cast_mul,sub_div]
    have hu : (k:ℝ)*((6931471800:ℕ):ℝ)/scale ≤ k*log 2 := by
      unfold scale
      push_cast
      linarith only [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg k)]
    linarith only [hu,h]
  rw [loLog,Nat.sub_eq_zero_of_le (le_of_not_ge hq),Nat.cast_zero,zero_div]
  exact log_natCast_nonneg _

set_option maxHeartbeats 1300000 in
def debitMid (n k : ℕ) := debit (n-1) (hiLog (n-1) k)
set_option maxHeartbeats 1300000 in
lemma debitMid_le (hn : 3 < n) (hk : 2^k ≤ n-1) :
    (debitMid n k:ℝ)/scale ≤ log (log n)-log (log (↑(n-2:ℕ):ℝ)) := by
  have hn' : (3:ℝ) < n := by exact_mod_cast hn
  have hl : log ((n:ℝ)-1) ≤ (hiLog (n-1) k:ℝ)/scale := by
    rw [←show (↑(n-1:ℕ):ℝ) = (n:ℝ)-1 by rw [Nat.cast_sub (by omega : 1 ≤ n)];norm_num]
    exact log_hi hk
  have hp : 0 < (n:ℝ)-1 := by linarith
  have ht := log_pos (show 1 < (n:ℝ)-1 by linarith)
  have hs := scale_pos
  rw [Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat]
  apply le_trans _ (mid_debit hn')
  rw [le_div_iff₀ (by positivity : 0 < ((n:ℝ)-1)*log ((n:ℝ)-1))]
  have he : (debitMid n k:ℝ)*((↑(n-1:ℕ):ℝ)*(hiLog (n-1) k:ℝ)) ≤ 2*scale*(scale:ℝ) := by
    unfold debitMid debit
    exact_mod_cast Nat.div_mul_le_self (2*scale*scale) ((n-1)*hiLog (n-1) k)
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at he
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hp.le)
    (by positivity : 0 ≤ (debitMid n k:ℝ)/scale))
  field_simp
  linarith only [he]

end SignedReflection.Reciprocal.Small
end
end

/- Chen.Estimates.Middle.ReciprocalSmallDebit -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Small
open Real Finset SpectralChen.Intervals.Rows.Ordered.Grid
open Window.Fast
variable {n d k i b r : ℕ}

set_option maxHeartbeats 1500000 in
def factorOK (n d : ℕ) : Prop := d = 0 ∨ 1 < d ∧ d < n ∧ n % d = 0
set_option maxHeartbeats 1500000 in
instance (n d : ℕ) : Decidable (factorOK n d) := by unfold factorOK; infer_instance

set_option maxHeartbeats 1500000 in
def upd (n d k b : ℕ) := b + charge n d - debitMid n k

set_option maxHeartbeats 1500000 in
lemma next_state (hn : 3 < n) (ho : n % 2=1) (hd : factorOK n d) (h : State n b)
    (hk : 2^k ≤ n-1) : State (n-2) (upd n d k b) := by
  have ha := log_pos (show 1 < (↑(n-2:ℕ):ℝ) by exact_mod_cast (show 1 < n-2 by omega))
  apply backward hn ho hd h ha le_rfl
  have he : b + charge n d ≤ upd n d k b + debitMid n k := by unfold upd; omega
  have he' : (b:ℝ)+charge n d ≤ (upd n d k b:ℝ)+debitMid n k := by exact_mod_cast he
  have hi := div_le_div_of_nonneg_right he' scale_pos.le
  rw [add_div,add_div] at hi
  linarith only [hi,debitMid_le hn hk]

set_option maxHeartbeats 1500000 in
def markOK (n d b i r : ℕ) : Bool :=
  let a := Nat.log2 (n-2)
  let c := Nat.log2 n + 1
  let l := loLog n c
  decide (0 < i ∧ 2^a ≤ n-2 ∧ n ≤ 2^c ∧ 0 < l ∧ 32*hiLog (n-2) a ≤ i*scale ∧
    b + charge n d + up (i*scale*scale) (32*l) ≤ r+scale)

set_option maxHeartbeats 1500000 in
lemma at_mark (hn : 3 < n) (ho : n % 2=1) (hd : factorOK n d) (h : State n b)
    (hi : markOK n d b i r = true) :
    ∀ v : ℝ, (i:ℝ)/32 ≤ v → Cap (i/32) v (r/scale) := by
  unfold markOK at hi
  obtain ⟨hi',ha,hc,hl,hu,hb⟩ := of_decide_eq_true hi
  let l := loLog n (Nat.log2 n + 1)
  have hp : 0 < (l:ℝ) := by exact_mod_cast hl
  have hs := scale_pos
  have h₁ : 0 < (i:ℝ)/32 := by positivity
  have h₂ : log (↑(n-2:ℕ):ℝ) ≤ (i:ℝ)/32 := by
    apply (log_hi ha).trans
    rw [div_le_div_iff₀ hs (by norm_num),mul_comm]
    exact_mod_cast hu
  apply backward hn ho hd h h₁ h₂
  have h₃ := log_pos (show 1 < (n:ℝ) by exact_mod_cast (show 1 < n by omega))
  have he : log ((i:ℝ)/32)-log (log n) ≤ ((i:ℝ)/32)/(l/scale) - 1 := by
    rw [←log_div h₁.ne' h₃.ne']
    exact (log_le_sub_one_of_pos (div_pos h₁ h₃)).trans
      (sub_le_sub (div_le_div_of_nonneg_left h₁.le (div_pos hp hs)
        (log_lo (by omega) hc)) le_rfl)
  have h₄ : ((i:ℝ)/32)/(l/scale) ≤ (up (i*scale*scale) (32*l):ℝ)/scale := by
    rw [le_div_iff₀ hs]
    apply le_trans _ (up_bound (show 0 < (↑(32*l:ℕ):ℝ) by push_cast; positivity))
    push_cast
    exact le_of_eq (by field_simp)
  have ht : (b:ℝ)+charge n d+up (i*scale*scale) (32*l) ≤ (r:ℝ)+scale := by exact_mod_cast hb
  have h₅ := div_le_div_of_nonneg_right ht hs.le
  rw [add_div,add_div,add_div,div_self hs.ne'] at h₅
  linarith only [h₅,h₄,he]

end SignedReflection.Reciprocal.Small
end
end
