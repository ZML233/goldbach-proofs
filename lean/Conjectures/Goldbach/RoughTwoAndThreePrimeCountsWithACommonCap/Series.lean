import Conjectures.Goldbach.RoughTwoAndThreePrimeCountsWithACommonCap.Defs

noncomputable section
open Finset
open scoped Classical
namespace CapRow

def D (m:ℕ) (t:ℝ) := ∑ j ∈ Icc 1 m, coef j*t^j
def L (m:ℕ) (t:ℝ) := ∑ j ∈ Icc 1 m, t^j/(j:ℝ)
def G (m:ℕ) (t:ℝ) := ∑ j ∈ range m, t^j

private lemma coef_succ (m:ℕ) :
    2*coef (m+1) = coef m + 1/((m:ℝ)+1) := by
  unfold coef
  rw [sum_Icc_succ_top (show 1 ≤ m+1 by omega),mul_add,mul_sum]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    have hk' := (mem_Icc.mp hk).2
    rw [show m+1-k+1=m-k+1+1 by omega,pow_succ]
    ring
  · rw [Nat.sub_self]; push_cast; field_simp

private lemma coef_bd (m:ℕ) : 0 ≤ coef m ∧ coef m ≤ 1/2 := by
  induction m with
  | zero => norm_num [coef]
  | succ m ih =>
    have h := coef_succ m
    have hp : 0 < 1/((m:ℝ)+1) := by positivity
    rcases eq_or_ne m 0 with rfl | hm
    · norm_num [coef] at h ⊢
    · have hu : 1/((m:ℝ)+1) ≤ 1/2 :=
        one_div_le_one_div_of_le (by norm_num) (by
          have : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
          linarith)
      constructor <;> linarith [ih.1,ih.2]

private lemma factor (m:ℕ) (t:ℝ) :
    (2-t)*D m t = L m t - coef m*t^(m+1) := by
  induction m with
  | zero => simp [D,L,coef]
  | succ m ih =>
    unfold D L at *
    rw [sum_Icc_succ_top (show 1 ≤ m+1 by omega),sum_Icc_succ_top (show 1 ≤ m+1 by omega),
      mul_add,ih,pow_succ t (m+1)]
    push_cast
    linear_combination (t^(m+1)) * coef_succ m

theorem der_poly (m:ℕ) (t:ℝ) : HasDerivAt (poly m) (D m t) t := by
  unfold poly D
  apply HasDerivAt.fun_sum
  intro i _
  convert (((hasDerivAt_id' t).pow (i+1)).const_mul (coef i)).div_const ((i:ℝ)+1) using 1
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  field_simp

private lemma der_logsum (m:ℕ) (t:ℝ) : HasDerivAt (L m) (G m t) t := by
  induction m with
  | zero => rw [show L 0 = fun _ => 0 by ext; simp [L],show G 0 t = 0 by simp [G]];exact hasDerivAt_const t _
  | succ m ih =>
    have hh : L (m+1) = fun x => L m x + x^(m+1)/((m:ℝ)+1) := by
      ext x
      unfold L
      rw [sum_Icc_succ_top (show 1 ≤ m+1 by omega)]
      push_cast
      rfl
    rw [hh]
    convert ih.add (((hasDerivAt_id' t).pow (m+1)).div_const ((m:ℝ)+1)) using 1
    simp only [G,sum_range_succ,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    field_simp

theorem incr {f:ℝ→ℝ} {a b:ℝ} (hab:a≤b) (h:∀ x ∈ Set.Icc a b, ∃ r:ℝ, 0 ≤ r ∧ HasDerivAt f r x) :
    f a ≤ f b := by
  have h' : ∀ x ∈ Set.Icc a b, HasDerivAt f (deriv f x) x ∧ 0 ≤ deriv f x := by
    intro x hx
    obtain ⟨r,hr,hf⟩ := h x hx
    rw [hf.deriv]
    exact ⟨hf,hr⟩
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (f:=f) (fun x hx => (h' x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (h' x (interior_subset hx)).1.differentiableAt.differentiableWithinAt)
    (fun x hx => (h' x (interior_subset hx)).2)
  exact hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

private lemma logder {x:ℝ} (hx:x≤1/2) (m:ℕ) :
    HasDerivAt (fun y => -Real.log (1-y)-L m y) (x^m/(1-x)) x := by
  have hx' : 0 < 1-x := by linarith
  convert ((((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).log hx'.ne').neg.sub
    (der_logsum m x)) using 1
  have h := geom_sum_mul x m
  unfold G
  simp only [Pi.sub_apply]
  field_simp
  linarith
private lemma D_log {t:ℝ} (ht:0 ≤ t) (ht':t≤1/2) {m:ℕ} (hm:1 ≤ m) :
    0 ≤ -Real.log (1-t)-L m t ∧ -Real.log (1-t)-L m t ≤ t^(m+1) := by
  have hl : L m 0 = 0 := sum_eq_zero fun i hi => by
    rw [zero_pow (show i ≠ 0 by have := (mem_Icc.mp hi).1; omega),zero_div]
  constructor
  · have h := incr (f:=fun y => -Real.log (1-y)-L m y) ht (by
      intro x hx
      have hx' := hx.2.trans ht'
      have hx0 := hx.1
      exact ⟨_,div_nonneg (pow_nonneg hx0 _) (by linarith), logder hx' m⟩)
    simpa only [sub_zero,hl,Real.log_one,neg_zero] using h
  · have h := incr (f:=fun y => y^(m+1)-(-Real.log (1-y)-L m y)) ht (by
      intro x hx
      have hx' := hx.2.trans ht'
      have hx0 := hx.1
      refine ⟨_,?_,((hasDerivAt_id' x).pow (m+1)).sub (logder hx' m)⟩
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_one,sub_nonneg]
      rw [div_le_iff₀ (show 0 < 1-x by linarith),mul_right_comm]
      have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
      have : 1 ≤ ((m:ℝ)+1)*(1-x) := by nlinarith
      exact le_mul_of_one_le_left (pow_nonneg hx0 _) this)
    simpa only [sub_zero,hl,Real.log_one,neg_zero,zero_pow (Nat.succ_ne_zero m),sub_nonneg] using h

theorem rate {t:ℝ} (ht:0 ≤ t) (ht':t≤1/2) {m:ℕ} (hm:1 ≤ m) :
    D m t ≤ -Real.log (1-t)/(2-t) ∧ -Real.log (1-t)/(2-t) ≤ D m t + t^(m+1) := by
  obtain ⟨h,h'⟩ := D_log ht ht' hm
  obtain ⟨hc,hc'⟩ := coef_bd m
  have ht0 : 0 < 2-t := by linarith
  have h0 := pow_nonneg ht (m+1)
  rw [le_div_iff₀ ht0,div_le_iff₀ ht0,mul_comm (D m t),factor, add_mul,mul_comm (D m t),factor]
  constructor
  · linarith [mul_nonneg hc h0]
  · linarith [mul_le_mul_of_nonneg_right (show coef m+1 ≤ 2-t by linarith) h0]

theorem poly_zero (m:ℕ) : poly m 0 = 0 := sum_eq_zero fun i _ => by simp
