import Conjectures.Goldbach.ZwsAll.Batch01
import Mathlib
import Conjectures.Goldbach.ZwsAll.Batch10

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- Chen.Estimates.Common.ReciprocalDerivatives -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell

variable (d : Cell) {x t X : ℝ}

set_option maxHeartbeats 1200000 in
def R (x : ℝ) := 1 - correction x / d.b
set_option maxHeartbeats 1200000 in
def R1 (x : ℝ) := -(1+x+x^2+x^3)/d.b
set_option maxHeartbeats 1200000 in
def R2 (x : ℝ) := -(1+2*x+3*x^2)/d.b
set_option maxHeartbeats 1200000 in
def P (x : ℝ) := x*(1-x)*R d x
set_option maxHeartbeats 1200000 in
def P1 (x : ℝ) := (1-2*x)*R d x + x*(1-x)*R1 d x
set_option maxHeartbeats 1200000 in
def P2 (x : ℝ) := -2*R d x + 2*(1-2*x)*R1 d x + x*(1-x)*R2 d x

set_option maxHeartbeats 1200000 in
lemma poly_eq (hx : 0 ≤ x) (hx' : x ≤ 1) : P d x = d.W x := by
  rw [W,w,ite_eq_left ⟨hx,hx'⟩]
  rfl

set_option maxHeartbeats 1200000 in
lemma R_bounds (hb : 42 ≤ d.b) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ R d x ∧ R d x ≤ 1 ∧ |R1 d x| ≤ 0.1 ∧ |R2 d x| ≤ 0.15 := by
  have h₀ := d.bpos
  refine ⟨?_,?_,?_,?_⟩
  · rw [R,sub_nonneg,div_le_one h₀,correction]
    linarith only [hb,hx',pow_le_one₀ hx hx' (n:=2),pow_le_one₀ hx hx' (n:=3),
      pow_le_one₀ hx hx' (n:=4)]
  · unfold R correction
    exact sub_le_self _ (by positivity)
  · rw [R1,abs_div,abs_neg,abs_of_nonneg (by positivity),abs_of_pos h₀,div_le_iff₀ h₀]
    linarith only [hb,hx',pow_le_one₀ hx hx' (n:=2),pow_le_one₀ hx hx' (n:=3)]
  · rw [R2,abs_div,abs_neg,abs_of_nonneg (by positivity),abs_of_pos h₀,div_le_iff₀ h₀]
    linarith only [hb,hx',pow_le_one₀ hx hx' (n:=2)]

set_option maxHeartbeats 1200000 in
lemma P_bounds (hb : 42 ≤ d.b) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ P d x ∧ P d x ≤ x ∧ x*P d x ≤ 4/27 ∧ |P1 d x| ≤ 1.025 ∧ |P2 d x| ≤ 2.25 := by
  obtain ⟨hr,hr',h₁,h₂⟩ := R_bounds d hb hx hx'
  have h₀ := mul_nonneg hx (sub_nonneg.mpr hx')
  have h₃ : x*(1-x) ≤ 1/4 := by nlinarith only [sq_nonneg (x-1/2)]
  have h₄ : |1-2*x| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  have h₅ : P d x ≤ x*(1-x) := mul_le_of_le_one_right h₀ hr'
  refine ⟨mul_nonneg h₀ hr, h₅.trans (mul_le_of_le_one_right hx (sub_le_self _ hx)),?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left h₅ hx,
      mul_nonneg (sq_nonneg (x-2/3)) (by linarith : 0 ≤ x+1/3)]
  · unfold P1
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg h₀]
    linarith only [mul_le_mul h₄ hr' hr zero_le_one,
      mul_le_mul h₃ h₁ (abs_nonneg _) (by norm_num)]
  · unfold P2
    apply (abs_add_le _ _).trans
    apply le_trans (add_le_add_left (abs_add_le _ _) _)
    simp only [abs_mul,abs_neg,abs_of_nonneg hr,abs_of_nonneg h₀,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hr',mul_le_mul h₄ h₁ (abs_nonneg _) zero_le_one,
      mul_le_mul h₃ h₂ (abs_nonneg _) (by norm_num)]

set_option maxHeartbeats 1200000 in
lemma derivR (x : ℝ) : HasDerivAt (R d) (R1 d x) x := by
  have h := hasDerivAt_id' x
  convert (((((h.add ((h.pow 2).div_const 2)).add ((h.pow 3).div_const 3)).add
    ((h.pow 4).div_const 4)).div_const d.b).const_sub 1) using 1
  all_goals first | rfl | (norm_num [R1]; ring)

set_option maxHeartbeats 1200000 in
lemma derivR1 (x : ℝ) : HasDerivAt (R1 d) (R2 d x) x := by
  have h := hasDerivAt_id' x
  convert ((((h.const_add 1).add (h.pow 2)).add (h.pow 3)).neg.div_const d.b) using 1
  all_goals first | rfl | (norm_num [R2] <;> ring)

set_option maxHeartbeats 1200000 in
lemma derivP (x : ℝ) : HasDerivAt (P d) (P1 d x) x := by
  have h := hasDerivAt_id' x
  convert (h.mul (h.const_sub 1)).mul (derivR d x) using 1
  all_goals first | rfl | (simp only [P1,Pi.mul_apply]; ring)

set_option maxHeartbeats 1200000 in
lemma derivP1 (x : ℝ) : HasDerivAt (P1 d) (P2 d x) x := by
  have h := hasDerivAt_id' x
  convert ((((h.const_mul 2).const_sub 1).mul (derivR d x)).add
    ((h.mul (h.const_sub 1)).mul (derivR1 d x))) using 1
  all_goals first | rfl | (norm_num [P2]; ring)

set_option maxHeartbeats 1200000 in
def F (X t : ℝ) := P d (t/X)/log t
set_option maxHeartbeats 1200000 in
def D (X t : ℝ) := P1 d (t/X)/X/log t - P d (t/X)/(t*log t^2)
set_option maxHeartbeats 1200000 in
def H (X t : ℝ) := P2 d (t/X)/X^2/log t - 2*P1 d (t/X)/(X*t*log t^2)
  + P d (t/X)*(log t+2)/(t^2*log t^3)

set_option maxHeartbeats 1200000 in
lemma derivF (hX : 0 < X) (ht : 1 < t) :
    HasDerivAt (F d X) (D d X t) t := by
  have ht₀ : 0 < t := by linarith
  have hl := log_pos ht
  have hp := (derivP d (t/X)).comp t ((hasDerivAt_id' t).div_const X)
  convert hp.fun_div (hasDerivAt_log ht₀.ne') hl.ne' using 1
  all_goals first | rfl | (simp only [D,Function.comp_apply]; field_simp <;> ring)

set_option maxHeartbeats 1200000 in
lemma derivD (hX : 0 < X) (ht : 1 < t) :
    HasDerivAt (D d X) (H d X t) t := by
  have ht₀ : 0 < t := by linarith
  have hl := log_pos ht
  have hp := (derivP d (t/X)).comp t ((hasDerivAt_id' t).div_const X)
  have hp' := (derivP1 d (t/X)).comp t ((hasDerivAt_id' t).div_const X)
  have h := hasDerivAt_log ht₀.ne'
  convert ((hp'.div_const X).fun_div h hl.ne').sub
    (hp.fun_div ((hasDerivAt_id' t).mul (h.pow 2)) (by dsimp; positivity)) using 1
  all_goals first | rfl | (simp [H];field_simp;ring)

end SignedReflection.Reciprocal.Window
end
end

/- Chen.Estimates.Common.ReciprocalTwice -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Targets Real Finset MeasureTheory
open scoped ArithmeticFunction
variable {a b : ℝ} {f d h : ℝ → ℝ}

set_option maxHeartbeats 800000 in
private lemma abel (c : ℕ → ℝ) (w d : ℝ → ℝ) (ha : 1 < a) (hab : a ≤ b)
    (hc : ContinuousOn d (Set.Icc a b)) (hd : ∀ x ∈ Set.Icc a b, HasDerivAt w (d x) x) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, w k * c k =
      w b * (∑ k ∈ Icc 0 ⌊b⌋₊, c k) - w a * (∑ k ∈ Icc 0 ⌊a⌋₊, c k) -
      ∫ t in Set.Ioc a b, d t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k := by
  have he : Set.EqOn (deriv w) d (Set.Icc a b) := fun x hx => (hd x hx).deriv
  rw [sum_mul_eq_sub_sub_integral_mul c (by linarith : 0 ≤ a) hab
    (fun x hx => (hd x hx).differentiableAt) (hc.congr he).integrableOn_Icc]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx => by rw [he (Set.Ioc_subset_Icc_self hx)]

set_option maxHeartbeats 800000 in
private def weighted (t : ℝ) := ∑ n ∈ Icc 0 ⌊t⌋₊, (n:ℝ) * Λ n

set_option maxHeartbeats 800000 in
private lemma first_eq (x : ℝ) : first x = x * psi x - weighted x := by
  simp only [first, sub_mul, sum_sub_distrib, psi, weighted, mul_sum]

set_option maxHeartbeats 800000 in
lemma intFirst (ha : 1 < a) (hh : ContinuousOn h (Set.Icc a b)) :
    IntegrableOn (fun t => h t * first t) (Set.Ioc a b) := by
  have h₁ : IntegrableOn (fun t => h t * t * psi t) (Set.Icc a b) :=
    integrableOn_mul_sum_Icc (fun n => Λ n) (by linarith)
      (hh.mul (continuousOn_id' _)).integrableOn_Icc
  have h₂ : IntegrableOn (fun t => h t * weighted t) (Set.Icc a b) :=
    integrableOn_mul_sum_Icc (fun n => (n:ℝ) * Λ n) (by linarith) hh.integrableOn_Icc
  simp only [first_eq, mul_sub, ← mul_assoc]
  exact (h₁.sub h₂).mono_set Set.Ioc_subset_Icc_self

set_option maxHeartbeats 800000 in
structure Smooth (a b : ℝ) (f d h : ℝ → ℝ) : Prop where
  d1 : ∀ t ∈ Set.Icc a b, HasDerivAt f (d t) t
  d2 : ∀ t ∈ Set.Icc a b, HasDerivAt d (h t) t
  cont : ContinuousOn h (Set.Icc a b)

set_option maxHeartbeats 800000 in
lemma Smooth.base (h₀ : Smooth a b f d h) : ContinuousOn f (Set.Icc a b) :=
  fun _ ht => (h₀.d1 _ ht).continuousAt.continuousWithinAt

set_option maxHeartbeats 800000 in
lemma Smooth.mid (h₀ : Smooth a b f d h) : ContinuousOn d (Set.Icc a b) :=
  fun _ ht => (h₀.d2 _ ht).continuousAt.continuousWithinAt

set_option maxHeartbeats 800000 in
lemma summation (ha : 1 < a) (hab : a ≤ b) (hw : Smooth a b f d h) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * Λ n) =
      f b * psi b - f a * psi a - d b * first b + d a * first a +
      ∫ t in Set.Ioc a b, h t * first t := by
  have hf := abel (fun n => Λ n) f d ha hab hw.mid hw.d1
  have hc := (hw.cont.mul (continuousOn_id' _)).add hw.mid
  have h₁ := abel (fun n => Λ n) (fun t => d t * t) (fun t => h t * t + d t) ha hab hc
    (fun t ht => by simpa using (hw.d2 t ht).fun_mul (hasDerivAt_id' t))
  have h₂ := abel (fun n => (n:ℝ) * Λ n) d h ha hab hw.cont hw.d2
  have hi : IntegrableOn (fun t => (h t * t + d t) * psi t) (Set.Ioc a b) :=
    (integrableOn_mul_sum_Icc (fun n => Λ n) (by linarith : 0 ≤ a)
      hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hj : IntegrableOn (fun t => h t * weighted t) (Set.Ioc a b) :=
    (integrableOn_mul_sum_Icc (fun n => (n:ℝ) * Λ n) (by linarith : 0 ≤ a)
      hw.cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hk : IntegrableOn (fun t => d t * psi t) (Set.Ioc a b) :=
    (integrableOn_mul_sum_Icc (fun n => Λ n) (by linarith : 0 ≤ a)
      hw.mid.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have he : (∫ t in Set.Ioc a b, (h t * t + d t) * psi t) -
      (∫ t in Set.Ioc a b, h t * weighted t) =
      (∫ t in Set.Ioc a b, d t * psi t) + ∫ t in Set.Ioc a b, h t * first t := by
    rw [← integral_sub hi hj, ← integral_add hk (intFirst ha hw.cont)]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ => by rw [first_eq]; ring
  rw [first_eq b, first_eq a]
  simp only [mul_assoc] at h₁
  unfold psi weighted at he ⊢
  linarith only [hf,h₁,h₂,he]

set_option maxHeartbeats 800000 in
lemma continuous_identity (hab : a ≤ b) (hw : Smooth a b f d h) :
    (∫ t in Set.Ioc a b, f t) = f b*b - f a*a - d b*(b^2/2) + d a*(a^2/2) +
      ∫ t in Set.Ioc a b, h t * (t^2/2) := by
  let F := fun t : ℝ => f t*t - d t*(t^2/2)
  have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt F (f t - h t*(t^2/2)) t := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    convert ((hw.d1 t ht).fun_mul (hasDerivAt_id' t)).sub
      ((hw.d2 t ht).fun_mul (((hasDerivAt_id' t).pow 2).div_const 2)) using 1
    norm_num; ring
  have hc : ContinuousOn (fun t => h t * (t^2/2)) (Set.Icc a b) := hw.cont.mul (show ContinuousOn (fun t : ℝ => t^2/2) (Set.Icc a b) by fun_prop)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun t => f t - h t*(t^2/2)) hd ((hw.base.sub hc).intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_of_le hab,integral_sub
    (hw.base.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)] at hi
  unfold F at hi
  linarith only [hi]

set_option maxHeartbeats 800000 in
def edge (f d : ℝ → ℝ) (t : ℝ) :=
  f t * (psi t-t) - d t * (first t - t^2/2)

set_option maxHeartbeats 800000 in
lemma first_sharp (g : GRH) {t : ℝ} (ha : 0 < a) (hl : 15.16 ≤ log a) (ht : a ≤ t) :
    |first t - t^2/2| ≤ 0.0521*t^2/√a := by
  have hx := ha.trans_le ht
  have hs : 1950 ≤ √a := by
    have hh := log_le_sub_one_of_pos (show (0:ℝ) < 1950/2048 by norm_num)
    rw [log_div (by norm_num) (by norm_num),show (2048:ℝ) = 2^11 by norm_num,log_pow] at hh
    apply (log_le_log_iff (by norm_num) (sqrt_pos.mpr ha)).mp
    rw [log_sqrt ha.le]
    push_cast at hh
    linarith only [hh,hl,log_two_lt_d9]
  have h₂ : 2 ≤ t := by nlinarith only [hs,ht,sq_sqrt ha.le]
  have he := PrimitiveQuadratic.primitive_zeta_first_psi_bound (zeta_rh g) t h₂
  rw [first, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), ArithmeticFunction.map_zero,
    mul_zero, zero_add, ← Icc_add_one_left_eq_Ioc]
  apply he.trans
  rw [le_div_iff₀ (sqrt_pos.mpr ha)]
  have hs' := sqrt_le_sqrt ht
  have h₁ : (√t/20 + 4)*√a ≤ 0.0521*t := by
    linarith only [mul_le_mul_of_nonneg_left hs' (sqrt_nonneg t),sq_sqrt hx.le,
      mul_le_mul_of_nonneg_left (hs.trans hs') (sqrt_nonneg t),hs',hs]
  linarith only [mul_le_mul_of_nonneg_left h₁ hx.le]

set_option maxHeartbeats 800000 in
lemma estimate (g : GRH) {C : ℝ} (_hC : 0 ≤ C) (ha : 1 < a) (hl : 15.16 ≤ log a)
    (hab : a ≤ b) (hw : Smooth a b f d h)
    (hp : ∀ t ∈ Set.Icc a b, |h t| * t^2 ≤ C) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * Λ n) ≤
      (∫ t in Set.Ioc a b, f t) + edge f d b - edge f d a + (b-a)*(0.0521*C/√a) := by
  have hc : ContinuousOn (fun t => h t * (t^2/2)) (Set.Icc a b) := hw.cont.mul (show ContinuousOn (fun t : ℝ => t^2/2) (Set.Icc a b) by fun_prop)
  have hi := (intFirst ha hw.cont).sub (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have ha₀ : 0 < a := by linarith
  have hs := sqrt_pos.mpr ha₀
  have hir : IntegrableOn (fun _ : ℝ => 0.0521*C/√a) (Set.Ioc a b) :=
    continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hdiff := setIntegral_mono_on hi hir measurableSet_Ioc
  have hpt : ∀ t ∈ Set.Ioc a b, h t * first t - h t * (t^2/2) ≤ 0.0521*C/√a := by
    intro t ht
    have he : |first t - t^2/2| ≤ 0.0521 * t^2 / √a := first_sharp g ha₀ hl ht.1.le
    rw [← mul_sub]
    calc
      _ ≤ |h t * (first t - t^2/2)| := le_abs_self _
      _ ≤ |h t| * (0.0521 * t^2 / √a) := by rw [abs_mul]; gcongr
      _ ≤ _ := by
        rw [← mul_div_assoc,div_le_div_iff_of_pos_right hs]
        linarith only [hp t (Set.Ioc_subset_Icc_self ht)]
  specialize hdiff hpt
  simp only [Pi.sub_apply] at hdiff
  rw [integral_sub (intFirst ha hw.cont)
    (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self),setIntegral_const,
    Real.volume_real_Ioc_of_le hab,smul_eq_mul] at hdiff
  rw [summation ha hab hw,continuous_identity hab hw,edge,edge]
  linarith only [hdiff]

end SignedReflection.Reciprocal.Window
end
end

/- Chen.Estimates.Common.ReciprocalDerivativeBounds -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real SpectralChen.Intervals.Rows.Ordered

variable (d : Cell) {a b t X A : ℝ}

set_option maxHeartbeats 900000 in
lemma smoothF (hX : 0 < X) (ha : 1 < a) :
    Smooth a b (F d X) (D d X) (H d X) := by
  refine ⟨fun _ ht => derivF _ hX (ha.trans_le ht.1),
    fun _ ht => derivD _ hX (ha.trans_le ht.1),?_⟩
  intro t ht
  have ht' := ha.trans_le ht.1
  have h₀ : 0 < t := by linarith
  have hl := log_pos ht'
  have hb := d.bpos
  apply ContinuousAt.continuousWithinAt
  unfold H P P1 P2 R R1 R2 SpectralChen.Intervals.Rows.Ordered.Cell.correction
  fun_prop (disch := positivity)

set_option maxHeartbeats 900000 in
structure Good (d : Cell) (A X t : ℝ) : Prop where
  left : 15.16 ≤ A
  cap : 42 ≤ d.b
  time : exp A ≤ t
  stop : t ≤ X

set_option maxHeartbeats 900000 in
lemma Good.gt {d : Cell} (h : Good d A X t) : 1 < t :=
  (one_lt_exp_iff.mpr (by linarith only [h.left] : 0 < A)).trans_le h.time
set_option maxHeartbeats 900000 in
lemma Good.ltX {d : Cell} (h : Good d A X t) : 0 < X :=
  (exp_pos _).trans_le (h.time.trans h.stop)
set_option maxHeartbeats 900000 in
lemma Good.gtA {d : Cell} (h : Good d A X t) : 0 < A := by linarith only [h.left]
set_option maxHeartbeats 900000 in
lemma Good.log {d : Cell} (h : Good d A X t) : A ≤ Real.log t :=
  (le_log_iff_exp_le ((exp_pos _).trans_le h.time)).mpr h.time
set_option maxHeartbeats 900000 in
lemma Good.unit {d : Cell} (h : Good d A X t) : 0 ≤ t/X ∧ t/X ≤ 1 :=
  ⟨div_nonneg ((exp_pos _).le.trans h.time) h.ltX.le,(div_le_one h.ltX).mpr h.stop⟩

set_option maxHeartbeats 900000 in
lemma F_cap (ht : Good d A X t) : 0 ≤ F d X t ∧ t * F d X t ≤ (4/27)*X/A := by
  have hp := P_bounds d ht.cap ht.unit.1 ht.unit.2
  have h₀ := log_pos ht.gt
  have hx := ht.ltX
  have ha := ht.gtA
  have h₁ := (div_le_div_of_nonneg_left hp.1 ha ht.log)
  refine ⟨div_nonneg hp.1 h₀.le, (mul_le_mul_of_nonneg_left h₁ ((exp_pos _).le.trans ht.time)).trans ?_⟩
  have h₂ := hp.2.2.1
  rw [div_mul_eq_mul_div,div_le_iff₀ hx] at h₂
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h₂ ha.le

set_option maxHeartbeats 900000 in
lemma D_cap (ht : Good d A X t) : |D d X t| ≤ 1.1/(X*A) := by
  obtain ⟨h,hp,_,hd,_⟩ := P_bounds d ht.cap ht.unit.1 ht.unit.2
  have h₀ := log_pos ht.gt
  have hx := ht.ltX
  have ha := ht.gtA
  have ht' : 0 < t := (exp_pos _).trans_le ht.time
  unfold D
  apply (abs_sub _ _).trans
  rw [abs_div,abs_div,abs_div,abs_of_nonneg h,abs_of_pos hx,abs_of_pos h₀,
    abs_of_pos (by positivity : 0 < t*log t^2)]
  have h₂ : |P1 d (t/X)| / X / log t ≤ 1.025 / (X*A) := by
    field_simp
    linarith only [mul_le_mul hd ht.log ha.le (by norm_num)]
  have h₃ : P d (t/X)/(t*log t^2) ≤ 1/(15*X*A) := by
    apply (div_le_div_of_nonneg_right hp (by positivity : 0 ≤ t*log t^2)).trans
    field_simp
    linarith only [mul_le_mul (show 15 ≤ log t by linarith only [ht.left,ht.log]) ht.log ha.le h₀.le]
  apply (add_le_add h₂ h₃).trans
  field_simp
  norm_num

set_option maxHeartbeats 900000 in
lemma H_cap (ht : Good d A X t) : |H d X t| * t^2 ≤ 2.5/A := by
  obtain ⟨h,hp,_,hd,hd'⟩ := P_bounds d ht.cap ht.unit.1 ht.unit.2
  have h₀ := log_pos ht.gt
  have hx := ht.ltX
  have ha := ht.gtA
  have ht' : 0 < t := (exp_pos _).trans_le ht.time
  have hl : 15 ≤ log t := by linarith only [ht.log,ht.left]
  have h₁ : |P2 d (t/X) / X^2 / log t| * t^2 ≤ 2.25 / log t := by
    rw [abs_div,abs_div,abs_of_pos h₀,abs_of_pos (by positivity : 0 < X^2)]
    field_simp
    gcongr
    · exact ht.stop
  have h₂ : |2 * P1 d (t/X) / (X*t*log t^2)| * t^2 ≤ 2.05/log t^2 := by
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by positivity : 0 < X*t*log t^2)]
    field_simp
    linarith only [mul_le_mul hd ht.stop ht'.le (by norm_num)]
  have h₃ : |P d (t/X)*(log t+2)/(t^2*log t^3)| * t^2 ≤ (log t+2)/log t^3 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ P d (t/X)*(log t+2)/(t^2*log t^3))]
    field_simp
    exact hp.trans ht.unit.2
  have h₄ : 2.25/log t + 2.05/log t^2 + (log t+2)/log t^3 ≤ 2.5/log t := by
    field_simp
    nlinarith only [hl,sq_nonneg (log t-15)]
  unfold H
  apply le_trans _ (h₄.trans (div_le_div_of_nonneg_left (by norm_num) ha ht.log))
  apply le_trans (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add_left (abs_sub _ _) _)) (sq_nonneg t))
  linarith only [h₁,h₂,h₃]

end SignedReflection.Reciprocal.Window
end
end

/- Chen.Estimates.Common.ReciprocalRamp -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Targets Real SpectralChen.Intervals.Rows.Ordered

variable (d : Cell) {a b t X A : ℝ}

set_option maxHeartbeats 1000000 in
def ramp (a t : ℝ) := 64/a * (t-a)
set_option maxHeartbeats 1000000 in
def T (a X t : ℝ) := ramp a t * F d X t
set_option maxHeartbeats 1000000 in
def DT (a X t : ℝ) := 64/a * F d X t + ramp a t * D d X t
set_option maxHeartbeats 1000000 in
def HT (a X t : ℝ) := 2*(64/a) * D d X t + ramp a t * H d X t

set_option maxHeartbeats 1000000 in
lemma ramp_range (ha : 0 < a) (ht : a ≤ t) (ht' : t ≤ 65*a/64) :
    0 ≤ ramp a t ∧ ramp a t ≤ 1 := by
  unfold ramp
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr ht), ?_⟩
  field_simp
  linarith

set_option maxHeartbeats 1000000 in
lemma ramp_smooth (hX : 0 < X) (ha : 1 < a) :
    Smooth a b (T d a X) (DT d a X) (HT d a X) := by
  have h : Smooth a b _ _ _ := smoothF d hX ha
  have hr : ∀ t, HasDerivAt (ramp a) (64/a) t := fun t => by
    unfold ramp
    simpa using (((hasDerivAt_id' t).sub_const a).const_mul (64/a))
  refine ⟨fun t ht => (hr t).fun_mul (h.d1 t ht),?_,?_⟩
  · intro t ht
    convert ((h.d1 t ht).const_mul (64/a)).add ((hr t).mul (h.d2 t ht)) using 1
    all_goals first | rfl | (simp [HT,DT,funext_iff]; ring)
  · exact (continuousOn_const.mul h.mid).add
      ((show ContinuousOn (ramp a) (Set.Icc a b) by unfold ramp; fun_prop).mul h.cont)

set_option maxHeartbeats 1000000 in
lemma ramp_cap (ht : Good d A X t) (ht' : t ≤ 65*exp A/64) :
    |HT d (exp A) X t| * t^2 ≤ 148/A := by
  have ha := exp_pos A
  have hA := ht.gtA
  have hx := ht.ltX
  have ht₀ := ha.trans_le ht.time
  obtain ⟨hr,hr'⟩ := ramp_range ha ht.time ht'
  have h₁ : |2*(64/exp A) * D d X t| * t^2 ≤ 145/A := by
    rw [abs_mul,abs_of_pos (show 0 < 2 * (64/exp A) by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (D_cap d ht) (by positivity : 0 ≤ 2 * (64/exp A))) (sq_nonneg t))
    field_simp
    linarith only [mul_le_mul ht.stop ht' ht₀.le hx.le,mul_pos ha hx]
  have h₂ : |ramp (exp A) t * H d X t| * t^2 ≤ 2.5/A := by
    rw [abs_mul,abs_of_nonneg hr,mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) hr').trans (H_cap d ht)
  apply le_trans (mul_le_mul_of_nonneg_right (abs_add_le _ _) (sq_nonneg t))
  rw [add_mul]
  apply (add_le_add h₁ h₂).trans
  field_simp
  norm_num

set_option maxHeartbeats 1000000 in
def budget (A X : ℝ) := 0.0521 * X / (A * √(exp A))

set_option maxHeartbeats 1000000 in
lemma budget_pos (hA : 0 < A) (hX : 0 < X) : 0 < budget A X := by
  unfold budget
  positivity

set_option maxHeartbeats 1000000 in
lemma F_zero (hx : 0 < X) : F d X X = 0 := by simp [F,P,div_self hx.ne']

set_option maxHeartbeats 1000000 in
lemma edge_F (g : GRH) (ht : Good d A X t) (ht' : t ≤ 65*exp A/64) :
    |64 / exp A * F d X t * (first t - t^2/2)| ≤ 65*(4/27)*budget A X := by
  have ha := exp_pos A
  have hA := ht.gtA
  have hx := ht.ltX
  have ht₀ := ha.trans_le ht.time
  obtain ⟨hf,hf'⟩ := F_cap d ht
  have he := first_sharp g ha (by rw [log_exp]; exact ht.left) ht.time
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 64 / exp A * F d X t)]
  apply le_trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 64 / exp A * F d X t))
  have h := mul_le_mul hf' ht' ht₀.le (show 0 ≤ 4/27*X/A by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ hA] at h
  unfold budget
  field_simp
  linarith only [h]

set_option maxHeartbeats 1000000 in
lemma edge_D (g : GRH) (ht : Good d A X X) :
    |D d X X * (first X - X^2/2)| ≤ 1.1 * budget A X := by
  have ha := exp_pos A
  have hA := ht.gtA
  have hx := ht.ltX
  have he := first_sharp g ha (by rw [log_exp]; exact ht.left) ht.time
  rw [abs_mul]
  apply le_trans (mul_le_mul (D_cap d ht) he (abs_nonneg _) (by positivity))
  unfold budget
  field_simp
  exact le_rfl

end SignedReflection.Reciprocal.Window
end
end

/- Chen.Estimates.Common.ReciprocalEdge -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Targets Real SpectralChen.Intervals.Rows.Ordered MeasureTheory Finset
open scoped ArithmeticFunction

variable (d : Cell) {m X A : ℝ}

set_option maxHeartbeats 1300000 in
def knee (A X : ℝ) := min X (65*exp A/64)

set_option maxHeartbeats 1300000 in
lemma knee_spec (hX : exp A ≤ X) : exp A ≤ knee A X ∧ knee A X ≤ X ∧ knee A X ≤ 65*exp A/64 :=
  ⟨le_min hX (by linarith only [exp_pos A]),min_le_left _ _,min_le_right _ _⟩

set_option maxHeartbeats 1300000 in
lemma edge_bound (g : GRH) (hx : Good d A X X) (hm : m = knee A X) :
    edge (T d (exp A) X) (DT d (exp A) X) m -
    edge (T d (exp A) X) (DT d (exp A) X) (exp A) +
    edge (F d X) (D d X) X - edge (F d X) (D d X) m ≤
    (2*65*(4/27)+1.1)*budget A X := by
  have ha := exp_pos A
  have hX := hx.ltX
  have hg : Good d A X (exp A) := ⟨hx.left,hx.cap,le_rfl,hx.time⟩
  have h₁ := le_trans (le_abs_self _) (edge_F d g hg (by linarith only [ha]))
  have h₂ := edge_D d g hx
  have h₃ := abs_le.mp h₂
  have hb := budget_pos hx.gtA hX
  obtain ⟨ham,hmX,hm'⟩ := knee_spec hx.time
  rw [←hm] at ham hmX hm'
  have he : ramp (exp A) (exp A) = 0 := by simp [ramp]
  unfold edge T DT
  rw [he,F_zero d hX]
  rcases le_total X (65*exp A/64) with hl|hl
  · rw [knee,min_eq_left hl] at hm
    subst m
    rw [F_zero d hX]
    obtain ⟨hr,hr'⟩ := ramp_range ha hx.time hl
    linarith only [h₁,mul_le_mul_of_nonneg_left h₃.1 hr,
      mul_le_mul_of_nonneg_right hr' hb.le,hb]
  · have hs : ramp (exp A) m = 1 := by
      rw [ramp,hm,knee,min_eq_right hl]
      field_simp
      ring
    rw [hs]
    have h₄ := abs_le.mp (edge_F d g (show Good d A X m from ⟨hx.left,hx.cap,ham,hmX⟩) hm')
    linarith only [h₁,h₃.1,h₄.1]

set_option maxHeartbeats 1300000 in
lemma area_bound (hA : 0 < A) (hX : exp A ≤ X) (hm : m = knee A X) :
    (m-exp A)*(0.0521*(148/A)/√(exp A)) + (X-m)*(0.0521*(2.5/A)/√m) ≤
      (148/64+2.5)*budget A X := by
  have ha := exp_pos A
  obtain ⟨ham,hmX,hm'⟩ := knee_spec hX
  rw [←hm] at ham hmX hm'
  have hh := ha.trans_le ham
  have h : 0.0521*(2.5/A)/√m ≤ 0.0521*(2.5/A)/√(exp A) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (sqrt_le_sqrt ham)
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hmX)))
  unfold budget
  field_simp
  linarith only [hm',hh,hX]

set_option maxHeartbeats 1300000 in
lemma weighted_bound (g : GRH) (hx : Good d A X X) (hm : m = knee A X) :
    (∑ n ∈ Ioc ⌊exp A⌋₊ ⌊m⌋₊, T d (exp A) X n * Λ n) +
    (∑ n ∈ Ioc ⌊m⌋₊ ⌊X⌋₊, F d X n * Λ n) ≤
    (∫ t in Set.Ioc (exp A) X, F d X t) + 1.32*X/(A*√(exp A)) := by
  have ha := exp_pos A
  have hA := hx.gtA
  have hX := hx.ltX
  have ha' := one_lt_exp_iff.mpr hA
  obtain ⟨ham,hmX,hm'⟩ := knee_spec hx.time
  rw [←hm] at ham hmX hm'
  have hh := ha'.trans_le ham
  have hw : Smooth (exp A) m _ _ _ := ramp_smooth d hX ha'
  have h₁ := estimate g (by positivity : 0 ≤ 148/A) ha' (by rw [log_exp]; exact hx.left) ham hw
    (fun t ht => ramp_cap d ⟨hx.left,hx.cap,ht.1,ht.2.trans hmX⟩ (ht.2.trans hm'))
  have hv : Smooth m X _ _ _ := smoothF d hX hh
  have h₂ := estimate g (by positivity : 0 ≤ 2.5/A) hh
    (hx.left.trans ((le_log_iff_exp_le (ha.trans_le ham)).mpr ham)) hmX hv
    (fun t ht => H_cap d ⟨hx.left,hx.cap,ham.trans ht.1,ht.2⟩)
  have hu : Smooth (exp A) m _ _ _ := smoothF d hX ha'
  have hi : (∫ t in Set.Ioc (exp A) m, T d (exp A) X t) ≤
      (∫ t in Set.Ioc (exp A) m, F d X t) := by
    apply setIntegral_mono_on (hw.base.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (hu.base.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc
    intro t ht
    exact mul_le_of_le_one_left (F_cap d ⟨hx.left,hx.cap,ht.1.le,ht.2.trans hmX⟩).1
      (ramp_range ha ht.1.le (ht.2.trans hm')).2
  have hj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hu.base.intervalIntegrable_of_Icc ham) (hv.base.intervalIntegrable_of_Icc hmX)
  rw [intervalIntegral.integral_of_le ham,intervalIntegral.integral_of_le hmX,
    intervalIntegral.integral_of_le hx.time] at hj
  have hb : (2*65*(4/27)+1.1+148/64+2.5)*budget A X ≤ 1.32*X/(A*√(exp A)) := by
    unfold budget
    field_simp
    norm_num
  linarith only [h₁,h₂,hi,hj,edge_bound d g hx hm,area_bound hA hx.time hm,hb]

end SignedReflection.Reciprocal.Window
end
end

/- Chen.Estimates.Common.ReciprocalWindow -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Targets Real SpectralChen.Intervals.Rows.Ordered MeasureTheory Finset
open scoped ArithmeticFunction

variable (d : Cell) {m X A t : ℝ}

set_option maxHeartbeats 1000000 in
lemma greater {n : ℕ} (hA : A = d.Y-d.h) (hn : n ∈ d.long) :
    n.Prime ∧ exp A < (n:ℝ) := by
  obtain ⟨hp,hl,_⟩ := (mem_filter.mp hn).2
  exact ⟨hp,(lt_log_iff_exp_lt (by exact_mod_cast hp.pos : 0 < (n:ℝ))).mp (hA.trans_lt hl)⟩

set_option maxHeartbeats 1000000 in
lemma G_ramp (hh : d.h = 1/64) (hA : A = d.Y-d.h) (ht : exp A < t) :
    d.G (log t) ≤ ramp (exp A) t := by
  have h := exp_pos A
  have hp := h.trans ht
  have h₁ := log_le_sub_one_of_pos (div_pos hp h)
  rw [log_div hp.ne' h.ne', log_exp] at h₁
  apply max_le (mul_nonneg (by positivity : 0 ≤ 64/exp A) (sub_nonneg.mpr ht.le))
  apply (min_le_of_right_le (min_le_of_left_le ?_))
  rw [hh]
  rw [hh] at hA
  rw [le_sub_iff_add_le,le_div_iff₀ h] at h₁
  field_simp
  linarith only [h₁,congrArg (fun x => x * exp A) hA]

set_option maxHeartbeats 1000000 in
lemma W_large (hx : 1 < t) : d.W t = 0 := by
  simp [Cell.W,Cell.w,not_le.mpr hx]

set_option maxHeartbeats 1000000 in
lemma upper_sum (s : Finset ℕ)
    (hX : 0 < X) :
    (∑ n ∈ s, d.G (log n) * d.W (n/X)) =
    ∑ n ∈ s.filter (fun n : ℕ => (n:ℝ) ≤ X), d.G (log n) * d.W (n/X) := by
  symm
  exact sum_subset (filter_subset _ _) fun n hn he => by
    have hn' : X < (n:ℝ) := lt_of_not_ge fun hn' => he (mem_filter.mpr ⟨hn,hn'⟩)
    rw [W_large d ((one_lt_div hX).mpr hn'), mul_zero]

set_option maxHeartbeats 1000000 in
lemma prime_eq {n : ℕ} (hn : n.Prime) (ht : Good d A X n) :
    d.W (n/X) = F d X n * Λ n := by
  rw [F,poly_eq d ht.unit.1 ht.unit.2, ArithmeticFunction.vonMangoldt_apply_prime hn,
    div_mul_cancel₀ _ (log_pos ht.gt).ne']

set_option maxHeartbeats 1000000 in
def loss (A : ℝ) := 1.32 / (A * √(exp A))

set_option maxHeartbeats 1000000 in
lemma loss_nonneg (hA : 0 < A) : 0 ≤ loss A := by unfold loss; positivity

set_option maxHeartbeats 1000000 in
theorem t3 (g : GRH) (hh : d.h = 1/64) (hA : A = d.Y-d.h)
    (hl : 15.16 ≤ A) (hb : 42 ≤ d.b) (hx : exp A ≤ X)
    (s : Finset ℕ) (hs : s ⊆ d.long) :
    (∑ n ∈ s, d.G (log n) * d.W (n/X)) ≤
    (∫ t in Set.Ioc (exp A) X, d.W (t/X)/log t) + X * loss A := by
  let m := knee A X
  have ha := exp_pos A
  have hX := ha.trans_le hx
  obtain ⟨ham,hmX,hm'⟩ := knee_spec hx
  have hm : 0 < m := ha.trans_le ham
  have hv : Good d A X X := ⟨hl,hb,hx,le_rfl⟩
  have he : (∫ t in Set.Ioc (exp A) X, d.W (t/X)/log t) =
      (∫ t in Set.Ioc (exp A) X, F d X t) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have ht' : Good d A X t := ⟨hl,hb,ht.1.le,ht.2⟩
    rw [F, poly_eq _ ht'.unit.1 ht'.unit.2]
  rw [he,loss,←mul_div_assoc,mul_comm X (1.32:ℝ),upper_sum d s hX]
  apply le_trans _ (weighted_bound d g hv (show m = knee A X from rfl))
  let S := s.filter (fun n : ℕ => (n:ℝ) ≤ X)
  have hpr : ∀ n ∈ S, n.Prime ∧ exp A < (n:ℝ) ∧ (n:ℝ) ≤ X := by
    intro n hn
    obtain ⟨hns,hn'⟩ := mem_filter.mp hn
    obtain ⟨hp,ht⟩ := greater d hA (hs hns)
    exact ⟨hp,ht,hn'⟩
  rw [←sum_filter_add_sum_filter_not S (fun n : ℕ => (n:ℝ) ≤ m)]
  apply add_le_add
  · have hsub : S.filter (fun n : ℕ => (n:ℝ) ≤ m) ⊆ Ioc ⌊exp A⌋₊ ⌊m⌋₊ := by
      intro n hn
      obtain ⟨hs',hn'⟩ := mem_filter.mp hn
      exact mem_Ioc.mpr ⟨(Nat.floor_lt ha.le).mpr (hpr n hs').2.1,Nat.le_floor hn'⟩
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub ?_)
    · apply sum_le_sum
      intro n hn
      obtain ⟨hp,ht,ht'⟩ := hpr n (mem_filter.mp hn).1
      rw [T,mul_assoc,←prime_eq d hp (show Good d A X n from ⟨hl,hb,ht.le,ht'⟩)]
      exact mul_le_mul_of_nonneg_right (G_ramp d hh hA ht) (d.W_bounds _).1
    · intro n hn _
      obtain ⟨hi,hj⟩ := mem_Ioc.mp hn
      have ht := ((Nat.floor_lt ha.le).mp hi).le
      have ht' : (n:ℝ) ≤ m := (Nat.le_floor_iff hm.le).mp hj
      have hv' : Good d A X n := ⟨hl,hb,ht,ht'.trans hmX⟩
      exact mul_nonneg (mul_nonneg (ramp_range ha ht (ht'.trans hm')).1 (F_cap d hv').1)
        ArithmeticFunction.vonMangoldt_nonneg
  · have hsub : S.filter (fun n : ℕ => ¬ (n:ℝ) ≤ m) ⊆ Ioc ⌊m⌋₊ ⌊X⌋₊ := by
      intro n hn
      obtain ⟨hs',hn'⟩ := mem_filter.mp hn
      exact mem_Ioc.mpr ⟨(Nat.floor_lt hm.le).mpr (lt_of_not_ge hn'),Nat.le_floor (hpr n hs').2.2⟩
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub ?_)
    · apply sum_le_sum
      intro n hn
      obtain ⟨hp,ht,ht'⟩ := hpr n (mem_filter.mp hn).1
      rw [←prime_eq d hp (show Good d A X n from ⟨hl,hb,ht.le,ht'⟩)]
      exact mul_le_of_le_one_left (d.W_bounds _).1 (d.G_bounds _).2
    · intro n hn _
      obtain ⟨hi,hj⟩ := mem_Ioc.mp hn
      have ht := ((Nat.floor_lt hm.le).mp hi).le
      have ht' := (Nat.le_floor_iff hX.le).mp hj
      have hv' : Good d A X n := ⟨hl,hb,ham.trans ht,ht'⟩
      exact mul_nonneg (F_cap d hv').1 ArithmeticFunction.vonMangoldt_nonneg

end SignedReflection.Reciprocal.Window
end
end

/- Chen.Estimates.Common.ReciprocalSections -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real Targets MeasureTheory SpectralChen.Intervals.Rows.Ordered Finset
variable (d : Cell) {a b X t A : ℝ}

set_option maxHeartbeats 1000000 in
lemma continuous_W : Continuous d.W := by
  have he : Cell.w = fun y : ℝ => max 0 (y*(1-y)) := by
    ext y
    unfold Cell.w
    split
    · rename_i h
      exact (max_eq_right (mul_nonneg h.1 (sub_nonneg.mpr h.2))).symm
    · rename_i h
      symm
      apply max_eq_left
      rcases lt_or_ge y 0 with h'|h'
      · exact mul_nonpos_of_nonpos_of_nonneg h'.le (by linarith)
      · exact mul_nonpos_of_nonneg_of_nonpos h' (by have := not_le.mp (fun hh => h ⟨h',hh⟩); linarith)
  unfold Cell.W Cell.correction
  rw [he]
  have := d.bpos
  fun_prop

set_option maxHeartbeats 1000000 in
lemma W_integrable (ha : 1 < a) (y b : ℝ) :
    IntegrableOn (fun s => d.W (s/y)/log s) (Set.Ioc a b) := by
  have hc : ContinuousOn (fun s => d.W (s/y)/log s) (Set.Icc a b) := by
    intro s hs
    have hs' := ha.trans_le hs.1
    have hp : 0 < s := by linarith
    have hl := log_pos hs'
    exact (((continuous_W d).continuousAt.comp ((show ContinuousAt (fun u : ℝ => u/y) s by fun_prop))).div
      (continuousAt_log hp.ne') hl.ne').continuousWithinAt
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

set_option maxHeartbeats 1000000 in
def U (a b X t : ℝ) := ∫ s in Set.Ioc a b, d.W (s/(X/t))/log s

set_option maxHeartbeats 1000000 in
lemma U_integrable (ha : 1 < a) (b X : ℝ) :
    IntegrableOn (fun t => U d a b X t / log t) (Set.Ioc a b) := by
  let f := fun p : ℝ × ℝ => d.W (p.2/(X/p.1))/log p.2/log p.1
  have hf : ContinuousOn f (Set.Icc a b ×ˢ Set.Icc a b) := by
    intro p hp
    have h₁ := ha.trans_le hp.1.1
    have h₂ := ha.trans_le hp.2.1
    have hp₁ : 0 < p.1 := by linarith
    have hp₂ : 0 < p.2 := by linarith
    have hl₁ := log_pos h₁
    have hl₂ := log_pos h₂
    have hc := continuous_W d
    apply ContinuousAt.continuousWithinAt
    unfold f
    simp only [div_div_eq_mul_div]
    fun_prop (disch := positivity)
  have hi : Integrable f ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc a b))) := by
    rw [Measure.prod_restrict]
    exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have h := hi.integral_prod_left
  simp only [f,integral_div] at h
  exact h

set_option maxHeartbeats 1000000 in
lemma t3_section (g : GRH) (hh : d.h = 1/64) (hA : A = d.Y-d.h)
    (hl : 15.16 ≤ A) (hb : 42 ≤ d.b) (hX : 0 < X)
    (ht : t ∈ Set.Icc (exp A) (X / exp A)) (s : Finset ℕ) (hs : s ⊆ d.long) :
    (∑ n ∈ s, d.G (log n) * d.W (n/(X/t))) ≤ U d (exp A) (X/exp A) X t + X/t * loss A := by
  have ha := exp_pos A
  have hp := ha.trans_le ht.1
  have ha' := one_lt_exp_iff.mpr (by linarith : 0 < A)
  have hx : exp A ≤ X/t := by
    rw [le_div_iff₀ hp,mul_comm]
    exact (le_div_iff₀ ha).mp ht.2
  apply (t3 d g hh hA hl hb hx s hs).trans
  apply add_le_add_left
  apply setIntegral_mono_set (W_integrable d ha' (X/t) (X/exp A))
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact div_nonneg (d.W_bounds _).1 (log_pos (ha'.trans hx.1)).le
  · exact Filter.Eventually.of_forall fun x hx =>
      ⟨hx.1,hx.2.trans (div_le_div_of_nonneg_left hX.le ha ht.1)⟩

set_option maxHeartbeats 1000000 in
lemma error_int (ha : 1 < a) (b C : ℝ) :
    IntegrableOn (fun s => C / s / log s) (Set.Ioc a b) := by
  have hc : ContinuousOn (fun s => C / s / log s) (Set.Icc a b) := by
    intro s hs
    have hs' := ha.trans_le hs.1
    have hp : 0 < s := by linarith
    have hl := log_pos hs'
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

set_option maxHeartbeats 1000000 in
lemma error_eval (ha : 1 < a) (hab : a ≤ b) (C : ℝ) :
    (∫ s in Set.Ioc a b, C/s/log s) = C * log (log b / log a) := by
  have hd : ∀ s ∈ Set.uIcc a b, HasDerivAt (fun y => C * log (log y)) (C/s/log s) s := by
    rw [Set.uIcc_of_le hab]
    intro s hs
    have hp := ha.trans_le hs.1
    have hp' : 0 < s := by linarith
    have hl := log_pos hp
    convert (((hasDerivAt_log hp'.ne').log hl.ne').const_mul C) using 1
    field_simp
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (error_int ha b C))
  rw [intervalIntegral.integral_of_le hab] at hi
  rw [hi,log_div (log_pos (ha.trans_le hab)).ne' (log_pos ha).ne',mul_sub]

end SignedReflection.Reciprocal.Window
end
end

/- Chen.Estimates.Common.ReciprocalDouble -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real Targets MeasureTheory SpectralChen.Intervals.Rows.Ordered Finset
variable (d : Cell) {a b X t A : ℝ}

set_option maxHeartbeats 1200000 in
def pair (X : ℝ) := ∑ r ∈ d.long, ∑ s ∈ d.long,
  d.G (log r) * d.G (log s) * d.W (((r:ℝ)*s)/X)

set_option maxHeartbeats 1200000 in
def main (A X : ℝ) :=
  ∫ t in Set.Ioc (exp A) (X/exp A), U d (exp A) (X/exp A) X t / log t

set_option maxHeartbeats 1200000 in
def allowance (A X : ℝ) :=
  loss A * ((2 + rel A)*log (log (X/exp A)/A) + 2*rel A/A)

set_option maxHeartbeats 1200000 in
def cutoff (A X : ℝ) := d.long.filter fun r : ℕ => (r:ℝ) ≤ X / exp A

set_option maxHeartbeats 1200000 in
lemma pair_cut (hA : A = d.Y-d.h) (hX : 0 < X) :
    pair d X = ∑ r ∈ cutoff d A X, ∑ s ∈ d.long,
      d.G (log r) * d.G (log s) * d.W (((r:ℝ)*s)/X) := by
  unfold pair
  symm
  apply sum_subset (filter_subset _ _)
  intro r hr he
  have hh := (greater d hA hr).2
  have hp := (exp_pos _).trans hh
  have hk : X < (r:ℝ)*exp A := (div_lt_iff₀ (exp_pos _)).mp
    (lt_of_not_ge fun hl => he (mem_filter.mpr ⟨hr,hl⟩))
  apply sum_eq_zero
  intro s hs
  rw [W_large d ((one_lt_div hX).mpr
    (hk.trans (mul_lt_mul_of_pos_left (greater d hA hs).2 hp))),mul_zero]

set_option maxHeartbeats 1200000 in
lemma pair_empty (hA : A = d.Y-d.h) (hx : 0 < X) (hX : X ≤ exp A * exp A) :
    pair d X = 0 := by
  rw [pair_cut d hA hx]
  apply sum_eq_zero
  intro r hr
  obtain ⟨h,hr'⟩ := mem_filter.mp hr
  exact ((greater d hA h).2.not_ge (hr'.trans ((div_le_iff₀ (exp_pos A)).mpr hX))).elim

set_option maxHeartbeats 1200000 in
lemma U_sum (ha : 1 < a) (b X : ℝ) (s : Finset ℕ) :
    (∑ r ∈ s, d.G (log r) * U d a b X r) =
      ∫ t in Set.Ioc a b, (∑ r ∈ s, d.G (log r) * d.W (r/(X/t)))/log t := by
  have hi : ∀ r ∈ s, IntegrableOn (fun t => d.G (log r) * d.W (r/(X/t))/log t) (Set.Ioc a b) := by
    intro r _
    have h := (W_integrable d ha (X/r) b).const_mul (d.G (log r))
    apply h.congr
    exact Filter.Eventually.of_forall fun t => by simp [div_div_eq_mul_div,mul_div_assoc,mul_comm]
  simp_rw [sum_div]
  rw [integral_finsetSum s hi]
  apply sum_congr rfl
  intro r hr
  unfold U
  rw [←integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioc fun t _ => by
    rw [←mul_div_assoc,div_div_eq_mul_div,div_div_eq_mul_div,mul_comm t]

set_option maxHeartbeats 1200000 in
lemma U_price (g : GRH) (hh : d.h = 1/64) (hA : A = d.Y-d.h)
    (hl : 15.16 ≤ A) (hb : 42 ≤ d.b) (hX : 0 < X) (hx : exp A ≤ X / exp A)
    (s : Finset ℕ) (hs : s ⊆ d.long) :
    (∑ r ∈ s, d.G (log r) * U d (exp A) (X/exp A) X r) ≤
      main d A X + (X*loss A)*log (log (X/exp A)/A) := by
  have ha := one_lt_exp_iff.mpr (by linarith : 0 < A)
  have hi : IntegrableOn (fun t => (∑ r ∈ s, d.G (log r) * d.W (r/(X/t)))/log t)
      (Set.Ioc (exp A) (X/exp A)) := by
    simp_rw [sum_div]
    apply integrable_finsetSum
    intro r hr
    have h := (W_integrable d ha (X/r) (X/exp A)).const_mul (d.G (log r))
    apply h.congr
    exact Filter.Eventually.of_forall fun t => by simp [div_div_eq_mul_div,mul_div_assoc,mul_comm]
  rw [U_sum d ha]
  have h := setIntegral_mono_on hi ((U_integrable d ha (X/exp A) X).add
    (error_int ha (X/exp A) (X*loss A))) measurableSet_Ioc
  have hpt : ∀ t ∈ Set.Ioc (exp A) (X/exp A),
      (∑ r ∈ s, d.G (log r) * d.W (r/(X/t)))/log t ≤
        U d (exp A) (X/exp A) X t / log t + (X*loss A)/t/log t := by
    intro t ht
    rw [←add_div, mul_div_right_comm]
    exact div_le_div_of_nonneg_right
      (t3_section d g hh hA hl hb hX (Set.Ioc_subset_Icc_self ht) s hs) (log_pos (ha.trans ht.1)).le
  specialize h hpt
  simp only [Pi.add_apply] at h
  rw [integral_add (U_integrable d ha (X/exp A) X) (error_int ha (X/exp A) (X*loss A)),
    error_eval ha hx,log_exp] at h
  exact h

set_option maxHeartbeats 1200000 in
theorem pair_bound (g : GRH) (hh : d.h = 1/64) (hA : A = d.Y-d.h)
    (hl : 15.16 ≤ A) (hb : 42 ≤ d.b) (hx : exp A * exp A ≤ X) :
    pair d X ≤ main d A X + X * allowance A X := by
  have ha := exp_pos A
  have hX := (mul_pos ha ha).trans_le hx
  have hB := (le_div_iff₀ ha).mpr hx
  have hlo := loss_nonneg (by linarith : 0 < A)
  let s := cutoff d A X
  have hs : s ⊆ d.long := filter_subset _ _
  have hpos : 0 < X/exp A := by positivity
  have hv := (le_log_iff_exp_le hpos).mpr hB
  have h₁ := z3 g (by linarith : 15 ≤ A) hv s (by
    intro p hp
    obtain ⟨hp',h⟩ := mem_filter.mp hp
    obtain ⟨hpp,h₀⟩ := greater d hA hp'
    exact ⟨hpp,h₀.le,by rw [exp_log hpos]; exact h⟩)
  have h₂ := U_price d g hh hA hl hb hX hB s hs
  rw [pair_cut d hA hX]
  calc
    _ ≤ ∑ r ∈ s, (d.G (log r)*U d (exp A) (X/exp A) X r + (X*loss A)*(1/(r:ℝ))) := by
      apply sum_le_sum
      intro r hr
      obtain ⟨hr',hr₀⟩ := mem_filter.mp hr
      have h₀ := (greater d hA hr').2
      have h := t3_section d g hh hA hl hb hX ⟨h₀.le,hr₀⟩ d.long (Finset.Subset.refl _)
      have hg := d.G_bounds (log r)
      simp_rw [mul_assoc,←mul_sum]
      rw [show X*(loss A*(1/(r:ℝ))) = X/r*loss A by ring]
      have he := mul_le_mul_of_nonneg_left h hg.1
      rw [mul_add] at he
      apply le_trans _ (he.trans (add_le_add le_rfl (mul_le_of_le_one_left (by positivity) hg.2)))
      apply le_of_eq
      simp only [div_div_eq_mul_div,mul_comm (r:ℝ)]
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum]
      unfold allowance
      linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (mul_nonneg hX.le hlo)]

end SignedReflection.Reciprocal.Window
end
end

/- Chen.Estimates.Common.ReciprocalLogKernel -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real MeasureTheory
variable {A T t : ℝ}

set_option maxHeartbeats 1200000 in
def K (A v : ℝ) := if 0 ≤ v then 2 * log (1+v/A) / (2*A+v) else 0
set_option maxHeartbeats 1200000 in
def kernelBase (T t : ℝ) := (log (log t)-log (log T-log t))/log T

set_option maxHeartbeats 1200000 in
lemma kernel_pos (ha : 0 < A) (ht : t ∈ Set.Icc (exp A) (T / exp A)) :
    0 < t ∧ 0 < log t ∧ 0 < T ∧ 0 < log T ∧ 0 < log T-log t := by
  have h₁ := (exp_pos _).trans_le ht.1
  have h₂ := ha.trans_le ((le_log_iff_exp_le h₁).mpr ht.1)
  have h₃ := (mul_pos h₁ (exp_pos A)).trans_le ((le_div_iff₀ (exp_pos A)).mp ht.2)
  have h₄ := log_le_log h₁ ht.2
  rw [log_div h₃.ne' (exp_pos A).ne',log_exp] at h₄
  exact ⟨h₁,h₂,h₃,by linarith,by linarith⟩

set_option maxHeartbeats 1200000 in
lemma kernel_deriv (ha : 0 < A) (ht : t ∈ Set.Icc (exp A) (T / exp A)) :
    HasDerivAt (kernelBase T) (1/(t*log t*(log T-log t))) t := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := kernel_pos ha ht
  have h := hasDerivAt_log h₁.ne'
  have h' := (hasDerivAt_const t (log T)).sub h
  unfold kernelBase
  convert ((h.log h₂.ne').sub (h'.log h₅.ne')).div_const (log T) using 1
  simp only [Pi.sub_apply]
  field_simp
  ring

set_option maxHeartbeats 1200000 in
lemma kernel_integrable (ha : 0 < A) (T : ℝ) :
    IntegrableOn (fun t => 1/(t*log t*(log T-log t))) (Set.Ioc (exp A) (T / exp A)) := by
  have hc : ContinuousOn (fun t => 1/(t*log t*(log T-log t))) (Set.Icc (exp A) (T / exp A)) := by
    intro t ht
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := kernel_pos ha ht
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

set_option maxHeartbeats 1200000 in
lemma kernel_eval (ha : 0 < A) (hT : 0 < T) :
    (∫ t in Set.Ioc (exp A) (T/exp A), 1/(t*log t*(log T-log t))) = K A (log T-2*A) := by
  have hiff : exp A ≤ T/exp A ↔ 0 ≤ log T-2*A := by
    rw [le_div_iff₀ (exp_pos A),←exp_add,←le_log_iff_exp_le hT]
    constructor <;> intro h <;> linarith
  by_cases h : exp A ≤ T/exp A
  · have h₀ := hiff.mp h
    have h₁ : 0 < log T-A := by linarith
    have h₂ : 0 < log T := by linarith
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f' := fun t => 1/(t*log t*(log T-log t))) (f := kernelBase T)
      (a := exp A) (b := T/exp A) (by
        rw [Set.uIcc_of_le h]
        exact fun t ht => kernel_deriv ha ht)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr (kernel_integrable ha T))
    rw [intervalIntegral.integral_of_le h] at hi
    rw [hi,K,if_pos h₀,kernelBase,kernelBase,log_exp,
      log_div hT.ne' (exp_pos A).ne',log_exp,sub_sub_cancel,
      show 1+(log T-2*A)/A = (log T-A)/A by field_simp; ring,
      log_div h₁.ne' ha.ne',add_sub_cancel]
    ring
  · rw [Set.Ioc_eq_empty_of_le (not_le.mp h).le,setIntegral_empty,K,if_neg (mt hiff.mpr h)]

end SignedReflection.Reciprocal.Window
end
end

/- Chen.Estimates.Common.ReciprocalTriangle -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real MeasureTheory SpectralChen.Intervals.Rows.Ordered
variable (d : Cell) {a b X t x : ℝ}

set_option maxHeartbeats 1200000 in
def line (a X t x : ℝ) := d.W x / (t*log t*log (max a (X*x/t)))
set_option maxHeartbeats 1200000 in
def triangle (a X t x : ℝ) := if a*t ≤ X*x then line d a X t x else 0

set_option maxHeartbeats 1200000 in
lemma triangle_integrable (ha : 1 < a) (X : ℝ) :
    Integrable (Function.uncurry (triangle d a X))
      ((volume.restrict (Set.Ioc a (X/a))).prod (volume.restrict (Set.Ioc (0:ℝ) 1))) := by
  let s := {p : ℝ × ℝ | a*p.1 ≤ X*p.2}
  have hs : MeasurableSet s := (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have he : Function.uncurry (triangle d a X) = s.indicator (Function.uncurry (line d a X)) := by
    ext p
    simp [Function.uncurry,triangle,s,Set.indicator]
  have hc : ContinuousOn (Function.uncurry (line d a X))
      (Set.Icc a (X/a) ×ˢ Set.Icc (0:ℝ) 1) := by
    intro p hp
    have ht := ha.trans_le hp.1.1
    have h₁ : 0 < p.1 := by linarith
    have h₂ := log_pos ht
    have h₃ : 1 < max a (X*p.2/p.1) := ha.trans_le (le_max_left _ _)
    have h₄ : 0 < max a (X*p.2/p.1) := by linarith
    have h₅ := log_pos h₃
    have hw := continuous_W d
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun q : ℝ × ℝ => d.W q.2 / (q.1*log q.1*log (max a (X*q.2/q.1)))) p
    fun_prop (disch := positivity)
  rw [he,Measure.prod_restrict]
  exact ((hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)).indicator hs

set_option maxHeartbeats 1200000 in
lemma U_short (hX : 0 < X) (ha : 0 < a) (ht : a ≤ t) :
    U d a (X/a) X t = ∫ s in Set.Ioc a (X/t), d.W (s/(X/t))/log s := by
  have hp := ha.trans_le ht
  let f := fun s => d.W (s/(X/t))/log s
  have he : (∫ s in Set.Ioc a (X/a), f s) =
      ∫ s in Set.Ioc a (X/a), (Set.Iic (X/t)).indicator f s := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    by_cases h : s ≤ X/t
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      simp [f,W_large d ((one_lt_div (div_pos hX hp)).mpr (not_le.mp h))]
  rw [setIntegral_indicator measurableSet_Iic,Set.Ioc_inter_Iic,inf_eq_right.mpr
    (div_le_div_of_nonneg_left hX.le ha ht)] at he
  exact he

set_option maxHeartbeats 1200000 in
lemma in_x (hX : 0 < X) (ha : 0 < a) (ht : t ∈ Set.Ioc a (X/a)) :
    (∫ x in Set.Ioc (0:ℝ) 1, triangle d a X t x) =
      ∫ x in Set.Ioc (a*t/X) 1, line d a X t x := by
  have hp := ha.trans ht.1
  have h₀ : 0 < a*t/X := by positivity
  have he : Set.EqOn (triangle d a X t) ((Set.Icc (a*t/X) 1).indicator (line d a X t)) (Set.Ioc 0 1) := by
    intro x hx
    simp [triangle,Set.indicator,div_le_iff₀ hX,mul_comm X x,hx.2]
  have hh : Set.Ioc (0:ℝ) 1 ∩ Set.Icc (a*t/X) 1 = Set.Icc (a*t/X) 1 :=
    Set.inter_eq_right.mpr (fun x hx => ⟨h₀.trans_le hx.1,hx.2⟩)
  rw [setIntegral_congr_fun measurableSet_Ioc he,setIntegral_indicator measurableSet_Icc,hh,
    integral_Icc_eq_integral_Ioc]

set_option maxHeartbeats 1200000 in
lemma slice (hX : 0 < X) (ha' : 1 < a) (ht : t ∈ Set.Ioc a (X/a)) :
    U d a (X/a) X t / log t = X * ∫ x in Set.Ioc (0:ℝ) 1, triangle d a X t x := by
  have ha : 0 < a := by linarith
  have hp := ha.trans ht.1
  have hc := div_pos hp hX
  have h₁ : a ≤ X/t := (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact (le_div_iff₀ ha).mp ht.2)
  have h₂ := mul_le_mul_of_nonneg_right h₁ hc.le
  have h₃ : X/t * (t/X) = 1 := by field_simp
  have hi := intervalIntegral.integral_comp_mul_right (a := a) (b := X/t)
    (line d a X t) hc.ne'
  rw [intervalIntegral.integral_of_le h₁,intervalIntegral.integral_of_le h₂,h₃,
    ←mul_div_assoc,smul_eq_mul] at hi
  rw [U_short d hX ha ht.1.le,in_x d hX ha ht,←integral_div]
  have he : X * (∫ x in Set.Ioc (a*t/X) 1, line d a X t x) =
      t * ∫ s in Set.Ioc a (X/t), line d a X t (s*(t/X)) := by
    rw [hi]
    field_simp
  rw [he,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  have he₁ : X*(s*(t/X))/t = s := by field_simp
  have he₂ : s/(X/t) = s*(t/X) := by field_simp
  have hlt := log_pos (ha'.trans ht.1)
  have hls := log_pos (ha'.trans hs.1)
  simp only [line,he₁,max_eq_right hs.1.le,he₂]
  field_simp

end SignedReflection.Reciprocal.Window
end
end

/- Chen.Estimates.Common.ReciprocalFinite -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real Targets MeasureTheory SpectralChen.Intervals.Rows.Ordered Finset
variable (d : Cell) {A a X x : ℝ}

set_option maxHeartbeats 1300000 in
def I (A v : ℝ) := ∫ x in Set.Ioc (0:ℝ) 1, d.W x * K A (v+log x)

set_option maxHeartbeats 1300000 in
def price (A v : ℝ) := if 0 ≤ v then I d A v +
  loss A * ((2+rel A)*log (1+v/A)+2*rel A/A) else 0

set_option maxHeartbeats 1300000 in
lemma in_t (ha : 0 < a) (hX : 0 < X) (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    (∫ t in Set.Ioc a (X/a), triangle d a X t x) =
      ∫ t in Set.Ioc a (X*x/a), line d a X t x := by
  have he : (fun t => triangle d a X t x) =
      (Set.Iic (X*x/a)).indicator (fun t => line d a X t x) := by
    ext t
    simp [triangle,Set.indicator,le_div_iff₀ ha,mul_comm a t]
  have hh := div_le_div_of_nonneg_right (mul_le_of_le_one_right hX.le hx.2) ha.le
  rw [he,setIntegral_indicator measurableSet_Iic,Set.Ioc_inter_Iic,inf_eq_right.mpr hh]

set_option maxHeartbeats 1300000 in
lemma eval_slice (hA : 0 < A) (hX : 0 < X) (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    (∫ t in Set.Ioc (exp A) (X/exp A), triangle d (exp A) X t x) =
      d.W x * K A (log X - 2*A + log x) := by
  have ha := exp_pos A
  have hT := mul_pos hX hx.1
  rw [in_t d ha hX hx,show log X-2*A+log x = log (X*x)-2*A by
    rw [log_mul hX.ne' hx.1.ne']; ring,←kernel_eval hA hT,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have hp := ha.trans ht.1
  have h₀ : exp A ≤ X*x/t := (le_div_iff₀ hp).mpr (by
    rw [mul_comm]; exact (le_div_iff₀ ha).mp ht.2)
  simp only [line,max_eq_right h₀,log_div hT.ne' hp.ne',←mul_div_assoc,mul_one]

set_option maxHeartbeats 1300000 in
lemma main_eq (hA : 0 < A) (hX : 0 < X) : main d A X = X*I d A (log X-2*A) := by
  have ha := one_lt_exp_iff.mpr hA
  have hs := integral_integral_swap (triangle_integrable d ha X)
  unfold main I
  rw [setIntegral_congr_fun measurableSet_Ioc (show Set.EqOn
    (fun t => U d (exp A) (X/exp A) X t / log t)
    (fun t => X * ∫ x in Set.Ioc (0:ℝ) 1, triangle d (exp A) X t x)
    (Set.Ioc (exp A) (X/exp A)) from fun _ ht => slice d hX ha ht)]
  rw [integral_const_mul,hs]
  exact congrArg (X * ·) (setIntegral_congr_fun measurableSet_Ioc fun _ hx => eval_slice d hA hX hx)

set_option maxHeartbeats 1300000 in
theorem t4 (g : GRH) (hh : d.h = 1/64) (hA : A = d.Y-d.h)
    (hl : 15.16 ≤ A) (hb : 42 ≤ d.b) (hX : 0 < X) :
    pair d X ≤ X * price d A (log X - 2*A) := by
  have ha : 0 < A := by linarith
  have hi : exp A * exp A ≤ X ↔ 0 ≤ log X - 2*A := by
    rw [←exp_add,←le_log_iff_exp_le hX]
    constructor <;> intro h <;> linarith
  by_cases hx : exp A * exp A ≤ X
  · have he : log (X/exp A)/A = 1+(log X-2*A)/A := by
      rw [log_div hX.ne' (exp_pos A).ne',log_exp]
      field_simp
      ring
    have h := pair_bound d g hh hA hl hb hx
    rw [main_eq d ha hX,allowance,he,←mul_add] at h
    rw [price,ite_eq_left (hi.mp hx)]
    exact h
  · rw [pair_empty d hA hX (not_le.mp hx).le,price,ite_eq_right (mt hi.mpr hx),mul_zero]

set_option maxHeartbeats 1300000 in
theorem finite_main (g : GRH) (hh : d.h = 1/64) (hA : A = d.Y-d.h)
    (hl : 15.16 ≤ A) (hb : 42 ≤ d.b) {N : ℕ} (hN : 0 < N) :
    d.L N (fun _ => 1) ≤ N/6 * (3*d.b/2 * ∑ q ∈ d.short N,
      price d A (log N - log q - 2*A) / q) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have h := d.bpos
  rw [d.L_eq,show (N:ℝ)/6 * (3*d.b/2 * ∑ q ∈ d.short N,
      price d A (log N - log q - 2*A) / q) =
      d.b/4 * ((N:ℝ)*∑ q ∈ d.short N, price d A (log N - log q - 2*A) / q) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  have hq₀ := (mem_filter.mp hq).2.1.pos
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq₀
  have hh₁ := t4 d g hh hA hl hb (div_pos hn hq')
  rw [log_div hn.ne' hq'.ne',div_mul_eq_mul_div,mul_div_assoc] at hh₁
  apply le_trans _ hh₁
  unfold pair
  apply sum_le_sum
  intro r hr
  apply sum_le_sum
  intro s hs
  push_cast
  rw [mul_one,div_div_eq_mul_div,show (q:ℝ)*r*s = r*s*q by ring]

end SignedReflection.Reciprocal.Window
end
end

/- Chen.Estimates.Common.ReciprocalShiftKernel -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real SpectralChen.Intervals.Rows.Ordered
variable {A x y t v : ℝ}

set_option maxHeartbeats 1200000 in
def slope (A t : ℝ) := (2/(A+t)-K A t)/(2*A+t)
set_option maxHeartbeats 1200000 in
def k (v : ℝ) := max (v-0.7) (8*v/15)
set_option maxHeartbeats 1200000 in
def coeff (v : ℝ) := min 1 (2*v/3)
set_option maxHeartbeats 1200000 in
def minor (y : ℝ) := Cell.correction y - 0.675*y^8

set_option maxHeartbeats 1200000 in
lemma K_zero (A : ℝ) : K A 0 = 0 := by simp [K]

set_option maxHeartbeats 1200000 in
lemma K_pos (hA : 0 < A) (v : ℝ) : 0 ≤ K A v := by
  unfold K
  split
  · rename_i hv
    have := log_nonneg (show 1 ≤ 1+v/A from le_add_of_nonneg_right (by positivity))
    positivity
  exact le_rfl

set_option maxHeartbeats 1200000 in
lemma slope_pos (hA : 0 < A) (ht : 0 ≤ t) (ht' : t ≤ A) : 0 ≤ slope A t := by
  have hl := log_le_sub_one_of_pos (by positivity : 0 < 1+t/A)
  have hl' : log (1+t/A) ≤ 1 := by linarith only [hl,(div_le_one hA).mpr ht']
  unfold slope
  apply div_nonneg _ (by positivity)
  rw [sub_nonneg,K,ite_eq_left ht]
  exact div_le_div₀ (by norm_num) (by linarith) (by positivity) (by linarith)

set_option maxHeartbeats 1200000 in
lemma tangent (hA : 0 < A) (ht : 0 ≤ t) (ht' : t ≤ A) (hy : 0 ≤ y) :
    K A y ≤ K A t + slope A t * (y-t) := by
  have hs := slope_pos hA ht ht'
  have hd : slope A t * (2*A+t) = 2/(A+t)-K A t := by
    rw [slope,div_mul_cancel₀ _ (by positivity)]
  have he : K A t * (2*A+t) = 2 * log (1+t/A) := by
    rw [K,ite_eq_left ht,div_mul_cancel₀ _ (by positivity)]
  have hl := log_le_sub_one_of_pos (show 0 < (1+y/A)/(1+t/A) by positivity)
  rw [log_div (by positivity) (by positivity),
    show (1+y/A)/(1+t/A)-1 = (2/(A+t))*(y-t)/2 by field_simp; ring] at hl
  rw [K,ite_eq_left hy,div_le_iff₀ (by positivity : 0 < 2*A+y)]
  linarith only [hl,he,congrArg (fun z => z*(y-t)) hd,mul_nonneg hs (sq_nonneg (y-t))]

set_option maxHeartbeats 1200000 in
lemma K_mono (hA : 0 < A) (hy : 0 ≤ y) (hyt : y ≤ t) (ht : t ≤ A) :
    K A y ≤ K A t := by
  have ht' := hy.trans hyt
  apply (tangent hA ht' ht hy).trans
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (slope_pos hA ht' ht)
    (sub_nonpos.mpr hyt))

set_option maxHeartbeats 1200000 in
lemma k_bounds (hv : 0 ≤ v) : 0 ≤ k v ∧ k v ≤ v := by
  refine ⟨le_trans (by positivity) (le_max_right _ _),max_le ?_ ?_⟩ <;> linarith

set_option maxHeartbeats 1200000 in
lemma k_mono (h : y ≤ t) : k y ≤ k t := by unfold k; gcongr

set_option maxHeartbeats 1200000 in
lemma coeff_bounds (hv : 0 ≤ v) : 0 ≤ coeff v ∧ coeff v ≤ 1 ∧ coeff v * (3/2) ≤ v := by
  refine ⟨le_min zero_le_one (by positivity),min_le_left _ _,?_⟩
  linarith only [show coeff v ≤ 2*v/3 from min_le_right _ _]

set_option maxHeartbeats 1200000 in
lemma k_eq (v : ℝ) : k v = v - 0.7 * coeff v := by
  unfold k coeff
  rcases le_total 1 (2*v/3) with h|h
  · rw [min_eq_left h,max_eq_left (by linarith)]; ring
  · rw [min_eq_right h,max_eq_right (by linarith)]; ring

set_option maxHeartbeats 1200000 in
lemma minor_range (hy : 0 ≤ y) (hy' : y ≤ 1) : 0 ≤ minor y ∧ minor y ≤ 3/2 := by
  have h₂ := pow_le_pow_of_le_one hy hy' (show 2 ≤ 3 by decide)
  have h₃ := pow_le_pow_of_le_one hy hy' (show 2 ≤ 4 by decide)
  unfold minor Cell.correction
  constructor
  · linarith only [hy,pow_le_pow_of_le_one hy hy' (show 1 ≤ 8 by decide),
      sq_nonneg y,pow_nonneg hy 3,pow_nonneg hy 4]
  · have h : 0 ≤ (y^2-0.92^2)^2*(y^4+2*0.92^2*y^2+3*0.92^4) := by positivity
    linarith only [h₂,h₃,sq_nonneg (y-0.92),h,pow_nonneg hy 8]

set_option maxHeartbeats 1200000 in
lemma argument_bound (hv : 0 ≤ v) (hx : 0 < x) (hx' : x ≤ 1) :
    max 0 (v+log x) ≤ v - coeff v * minor (1-x) := by
  obtain ⟨hc,hc',hc₁⟩ := coeff_bounds hv
  obtain ⟨hp,hp'⟩ := minor_range (sub_nonneg.mpr hx') (sub_le_self _ hx.le)
  apply max_le
  · rw [sub_nonneg]
    exact (mul_le_mul_of_nonneg_left hp' hc).trans hc₁
  · have hh := Cell.log_four (sub_nonneg.mpr hx') (by linarith : 1-x < 1)
    rw [sub_sub_cancel] at hh
    have hf : minor (1-x) ≤ Cell.correction (1-x) :=
      sub_le_self _ (by positivity)
    linarith only [hh,hf,mul_le_of_le_one_left hp hc']

end SignedReflection.Reciprocal.Window
end
end
