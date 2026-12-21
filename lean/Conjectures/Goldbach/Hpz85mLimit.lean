import Mathlib

namespace Ladder
open Finset Filter Topology

def Costs (Z : ℝ) (k : ℕ) := {v : ℝ | ∃ t : ℕ → ℝ,
        t 0 = 1 ∧ t k = Z ∧ (∀ i < k, t i < t (i+1)) ∧
        v = 1 + ∑ i ∈ Finset.range k, ((t (i+1))^2 - (t i)^2) / t i}

lemma leftStepSq (a b d : ℝ) (h : 0 < a) (le : a ≤ b) :
    (2*b^2+8*d*b) - (2*a^2+8*d*a) - 4*d^2 ≤ ((b^2)^2-(a^2)^2)/a^2 := by
  have hz : 0 ≤ (b-a)^3 * (b+3*a) :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr le) 3) (by linarith)
  rw [le_div_iff₀ (by positivity : 0 < a^2)]
  linear_combination hz + 4*a^2 * sq_nonneg (b-a-d)

lemma lower (Z : ℝ) (k : ℕ) (d v : ℝ) (hv : v ∈ Costs Z k) :
    2*Z-1+8*d*(√Z-1)-k*(4*d^2) ≤ v := by
  obtain ⟨t,t0,tk,h,rfl⟩ := hv
  have ht (i) (hi : i ≤ k) : 0 < t i := by
    induction i with
    | zero => rw [t0]; norm_num
    | succ i ih => exact (ih (by omega)).trans (h i hi)
  let F (i : ℕ) := 2*t i + 8*d*√(t i)
  have he (i) (hi : i ∈ range k) :
      F (i+1)-F i - 4*d^2 ≤ ((t (i+1))^2-(t i)^2)/t i := by
    have i' := mem_range.mp hi
    have hx := ht i i'.le
    have hy := ht (i+1) i'
    have g := leftStepSq _ _ d (Real.sqrt_pos.mpr hx) (Real.sqrt_le_sqrt (h i i').le)
    simpa only [F,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le] using g
  have b := sum_le_sum he
  rw [sum_sub_distrib,sum_range_sub F,sum_const,card_range,nsmul_eq_mul] at b
  simp only [F,tk,t0,Real.sqrt_one] at b
  linarith

lemma rightStep (a d : ℝ) (ha : 1 ≤ a) (hd : 0 < d) :
    (((a+d)^2)^2-(a^2)^2)/a^2 ≤ 2*(a+d)^2-2*a^2+(2*d+d^2)^2 := by
  have ha' : 0 < a := by linarith
  have h : d^2/a ≤ d^2 := (div_le_iff₀ ha').mpr (by nlinarith)
  have u : (2*d+d^2/a)^2 ≤ (2*d+d^2)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have e : (((a+d)^2)^2-(a^2)^2)/a^2 =
      2*(a+d)^2-2*a^2+(2*d+d^2/a)^2 := by field_simp; ring
  rw [e]; linarith

lemma upper (Z d : ℝ) (k : ℕ) (hz : 1 < Z) (hd : 0 < d) (eq : k*d = √Z-1) :
    ∃ v ∈ Costs Z k, v ≤ 2*Z-1+k*(2*d+d^2)^2 := by
  let t (i : ℕ) : ℝ := (1+i*d)^2
  have t0 : t 0 = 1 := by simp [t]
  have tk : t k = Z := by unfold t; rw [eq]; ring_nf; nlinarith [Real.sq_sqrt (by linarith : 0 ≤ Z)]
  have ti (i : ℕ) : t (i+1) = (1+i*d+d)^2 := by unfold t; push_cast; ring
  have up (i : ℕ) (_ : i < k) : t i < t (i+1) := by
    rw [ti]; unfold t
    exact pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
  refine ⟨_,⟨t,t0,tk,up,rfl⟩,?_⟩
  let F i := 2*t i
  have he (i) (_ : i ∈ range k) :
      ((t (i+1))^2-(t i)^2)/t i ≤ F (i+1)-F i+(2*d+d^2)^2 := by
    unfold F
    rw [ti]
    exact rightStep (1+i*d) d (le_add_of_nonneg_right (by positivity)) hd
  have b := sum_le_sum he
  rw [sum_add_distrib,sum_range_sub F,sum_const,card_range,nsmul_eq_mul] at b
  simp only [F,tk,t0] at b
  linarith

lemma sandwich (Z : ℝ) (hz : 1 < Z) (k : ℕ) (hk : 0 < k) :
    4*(√Z-1)^2 ≤ k*(sInf (Costs Z k)-(2*Z-1)) ∧
    k*(sInf (Costs Z k)-(2*Z-1)) ≤ ((√Z-1)*(2+(√Z-1)/k))^2 := by
  have hp : 0 < (k:ℝ) := by positivity
  have hh : 0 < √Z - 1 := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ Z),Real.sqrt_nonneg Z]
  let d := (√Z-1)/k
  have he : (k:ℝ)*d = √Z-1 := mul_div_cancel₀ _ hp.ne'
  obtain ⟨v,hv,b⟩ := upper Z d k hz (div_pos hh hp) he
  have low := le_csInf (show (Costs Z k).Nonempty from ⟨v,hv⟩) (lower Z k d)
  have hi := (csInf_le (show BddBelow (Costs Z k) from ⟨_,lower Z k d⟩) hv).trans b
  change _ ∧ _ ≤ ((√Z-1)*(2+d))^2
  rw [← he] at low ⊢
  constructor
  · linear_combination (k:ℝ)*low
  · linear_combination (k:ℝ)*hi

theorem hpzLimit (Z : ℝ) (hz : 1 < Z) :
    Tendsto (fun k : ℕ => (k:ℝ)*(sInf (Costs Z k)-(2*Z-1))) atTop (𝓝 (4*(√Z-1)^2)) := by
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (√Z-1)
  have t := ((h.const_add 2).const_mul (√Z-1)).pow 2
  rw [show ((√Z-1)*(2+0))^2 = 4*(√Z-1)^2 by ring] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    ((eventually_gt_atTop 0).mono fun k hk => (sandwich Z hz k hk).1)
    ((eventually_gt_atTop 0).mono fun k hk => (sandwich Z hz k hk).2)

end Ladder

theorem Conjectures.Goldbach.Hpz85mLimit : (
by
  classical
  exact
    ∀ Z : ℝ, 1 < Z →
      let V := fun k : ℕ => sInf {v : ℝ | ∃ t : ℕ → ℝ,
        t 0 = 1 ∧ t k = Z ∧ (∀ i < k, t i < t (i+1)) ∧
        v = 1 + ∑ i ∈ Finset.range k, ((t (i+1))^2 - (t i)^2) / t i}
      Filter.Tendsto (fun k : ℕ => (k : ℝ) * (V k - (2*Z-1))) Filter.atTop
        (nhds (4 * (Real.sqrt Z - 1)^2))
) :=
  Ladder.hpzLimit
