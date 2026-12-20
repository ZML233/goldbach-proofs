import Conjectures.TriangleLogSaving.SI16V2.Central

/- Divide the logarithmic parameter into Q cells. A fixed integer multiplier
on each cell puts every sample in the central part of the scan. The scale
P is a constant fraction of X once δ has been fixed. -/

namespace Sixteen
open Real Finset
noncomputable section

def box (P : ℕ) := Icc P (5*P/4)
def coord (P k : ℕ) := log ((k:ℝ)/P)
def slot (Q j : ℕ) (t : ℝ) := (Q:ℝ)*t-j
def mulAt (X δ : ℝ) (Q P j : ℕ) :=
  ⌈(X+δ*X/4) / ((P:ℝ)*exp ((j:ℝ)/Q))⌉₊
def location (m P : ℕ) (t : ℝ) := (m:ℝ)*P*exp t

structure Scale (X δ : ℝ) (Q P : ℕ) : Prop where
  xp : 0 < X
  dp : 0 < δ
  small : δ < 1/2
  pp : 1 ≤ P
  qp : 2 ≤ Q
  fine : 100 ≤ δ*Q
  lo : (Q:ℝ)*P ≤ X
  hi : X ≤ 2*(Q:ℝ)*P

variable {X δ t : ℝ} {Q P j k m : ℕ}

lemma Scale.p (sc : Scale X δ Q P) : 0 < (P:ℝ) := by exact_mod_cast sc.pp
lemma Scale.q (sc : Scale X δ Q P) : 0 < (Q:ℝ) := by
  exact_mod_cast (show 0 < Q by have := sc.qp; omega)

lemma Scale.le (sc : Scale X δ Q P) : (P:ℝ) ≤ X := by
  have hq : 2 ≤ (Q:ℝ) := by exact_mod_cast sc.qp
  exact (le_mul_of_one_le_left sc.p.le (by linarith : 1 ≤ (Q:ℝ))).trans sc.lo

lemma Scale.mul_pos (sc : Scale X δ Q P) (j : ℕ) : 1 ≤ mulAt X δ Q P j := by
  have h₁ := sc.p
  have h₂ := sc.dp
  have h₃ := sc.xp
  exact Nat.ceil_pos.mpr (by positivity)

lemma exp_lip {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) : |exp x-exp y| ≤ 3*|x-y| := by
  have hb (z) (hz : z ∈ Set.Iic (1:ℝ)) : ‖deriv exp z‖ ≤ 3 := by
    rw [Real.deriv_exp,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact (exp_le_exp.mpr hz).trans exp_one_lt_three.le
  simpa only [Real.norm_eq_abs] using
    (convex_Iic (1:ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => Real.differentiable_exp z) hb hy hx

lemma Scale.covers (sc : Scale X δ Q P) (hj : j ∈ range Q)
    (ht : slot Q j t ∈ Set.Icc (0:ℝ) 1) :
    location (mulAt X δ Q P j) P t ∈ central X δ := by
  let z := (j:ℝ)/Q
  let A := X+δ*X/4
  let m := mulAt X δ Q P j
  have hm : 1 ≤ m := sc.mul_pos j
  have hq := sc.q
  have hp := sc.p
  have hx := sc.xp
  obtain ⟨h₁,h₂⟩ := ht
  unfold slot at h₁ h₂
  have hj' : (j:ℝ)+1 ≤ Q := by exact_mod_cast (mem_range.mp hj)
  have hz : 0 ≤ z := by unfold z; positivity
  have hzt : z ≤ t := (div_le_iff₀ hq).mpr (by linarith)
  have ht1 : t ≤ 1 := by apply le_of_mul_le_mul_left _ hq; linarith
  have he : exp z ≤ 3 := (exp_le_exp.mpr (hzt.trans ht1)).trans exp_one_lt_three.le
  have ha : 0 < A := by unfold A; have := sc.dp; positivity
  have hu : (m:ℝ) ≤ A/(P*exp z)+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hl : A/(P*exp z) ≤ m := Nat.le_ceil _
  have hab : A ≤ (m:ℝ)*P*exp z := by
    rw [mul_assoc]
    exact (div_le_iff₀ (by positivity)).mp hl
  have hcap : (m:ℝ)*P*exp z ≤ A + 3*P := by
    have hh := mul_le_mul_of_nonneg_right hu (show 0 ≤ (P:ℝ)*exp z by positivity)
    rw [add_mul,div_mul_cancel₀ _ (by positivity)] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left he hp.le]
  have hb : (m:ℝ)*P ≤ 5*X := by
    have hv := le_mul_of_one_le_right (show 0 ≤ (m:ℝ)*P by positivity) (Real.one_le_exp hz)
    unfold A at hcap
    linarith only [hv,hcap,mul_le_mul_of_nonneg_right sc.small.le hx.le,sc.le,hx]
  have hs : (Q:ℝ)*(exp t-exp z) ≤ 3 := by
    have h₃ := exp_lip ht1 (hzt.trans ht1)
    rw [abs_of_nonneg (sub_nonneg.mpr hzt)] at h₃
    have hz' : (Q:ℝ)*z = j := mul_div_cancel₀ _ hq.ne'
    linarith only [mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₃) hq.le,hz',h₂]
  change A ≤ (m:ℝ)*P*exp t ∧ (m:ℝ)*P*exp t ≤ X+3*(δ*X)/4
  refine ⟨hab.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hzt) (by positivity)),?_⟩
  apply le_of_mul_le_mul_left _ hq
  unfold A at hcap
  linarith only [mul_le_mul_of_nonneg_left hcap hq.le,sc.lo,
    mul_le_mul_of_nonneg_right hs (show 0 ≤ (m:ℝ)*P by positivity),hb,
    mul_le_mul_of_nonneg_right sc.fine hx.le,hx]

lemma box_data (hp : 1 ≤ P) (hk : k ∈ box P) :
    1 ≤ k ∧ k ≤ 2*P ∧ 0 ≤ coord P k ∧ coord P k ≤ 1/4 := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  have hk' : 1 ≤ k := hp.trans hl
  have hr : 1 ≤ (k:ℝ)/P := (one_le_div (by positivity)).mpr (by exact_mod_cast hl)
  refine ⟨hk',by omega,Real.log_nonneg hr,?_⟩
  have h' : (k:ℝ)/P ≤ 5/4 := by
    rw [div_le_iff₀ (by positivity)]
    have : 4*(k:ℝ) ≤ 5*P := by exact_mod_cast (show 4*k ≤ 5*P by omega)
    linarith
  exact (log_le_sub_one_of_pos (by positivity)).trans (by linarith)

lemma at_sample (hp : 1 ≤ P) (hk : 1 ≤ k) (m : ℕ) :
    location m P (coord P k) = ((m*k:ℕ):ℝ) := by
  unfold location coord
  rw [exp_log (by positivity),Nat.cast_mul]
  field_simp

lemma location_deriv (m P : ℕ) (t : ℝ) :
    HasDerivAt (location m P) (location m P t) t :=
  (Real.hasDerivAt_exp t).const_mul _

end
end Sixteen
