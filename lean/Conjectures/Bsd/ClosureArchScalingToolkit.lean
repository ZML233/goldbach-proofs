import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
open Filter Topology



theorem Conjectures.Bsd.ClosureArchScalingToolkit : (by
  classical
  exact
    (∀ (x : ℝ) (N : ℕ), (N : ℝ) ^ 3 ≤ x → ∃ n : ℕ, N ≤ n ∧ (n : ℝ) ^ 3 ≤ x ∧ x ≤ ((n : ℝ) + 1) ^ 3) ∧
        (∀ (t : ℕ+) (w cap x y : ℝ), w ≤ Real.sqrt (1 / (t : ℝ)) →
          (cap ≤ Real.log (t : ℝ) / 2 ∨ w + 1 / (t : ℝ) ≤ 0) → x ≤ cap → y ≤ Real.exp x → 0 ≤ y →
            (w + 1 / (t : ℝ)) * y ≤ 2) ∧
        (∀ (t : ℕ+) (m C v : ℝ), 0 ≤ m → m * C ≤ Real.log (t : ℝ) / 2 →
          v ≤ C * (1 + Real.log (t : ℝ)) → m * v ≤ 2 * (t : ℝ)) ∧
        (∀ (C H J cost : ℝ) {ε : ℝ}, 0 < ε → ∀ᶠ L in (Filter.atTop : Filter ℝ),
          ∃ n : ℕ, 0 < n ∧ (n : ℝ) ^ 2 * C ≤ L / 2 ∧ 1 + L ≤ 9 * (n : ℝ) ^ 3 ∧
            J * ((J * (H * (C * (9 * (n : ℝ) ^ 3)))) / (2 : ℝ) ^ n + cost / (n : ℝ)) ≤ ε)) := by

  have cube (x : ℝ) (N : ℕ) (h : (N : ℝ)^3 ≤ x) :
      ∃ n : ℕ, N ≤ n ∧ (n : ℝ) ^ 3 ≤ x ∧ x ≤ ((n : ℝ) + 1) ^ 3 := by
    have ex : ∃ k : ℕ, x < (k : ℝ)^3 := by
      obtain ⟨k,hk⟩ := exists_nat_gt (max x 1)
      exact ⟨k,(lt_of_le_of_lt (le_max_left _ _) hk).trans_le
        (le_self_pow₀ ((le_max_right _ _).trans hk.le) (by decide))⟩
    have a := Nat.find_spec ex
    have b : N < Nat.find ex := by
      by_contra! c
      exact (not_le_of_gt a) ((pow_le_pow_left₀ (by positivity) (by exact_mod_cast c) 3).trans h)
    refine ⟨Nat.find ex - 1, by omega, le_of_not_gt (Nat.find_min ex (by omega)), ?_⟩
    rw [← Nat.cast_succ, show (Nat.find ex - 1).succ = Nat.find ex by omega]
    exact a.le
  refine ⟨cube, ?_, ?_, ?_⟩
  · intro t w cap x y hw h hx hy h0
    have ht : 1 ≤ (t : ℝ) := by exact_mod_cast t.property
    have hp : 0 < (t : ℝ) := by linarith
    have hs := Real.sq_sqrt hp.le
    have hl : 1 ≤ Real.sqrt t := by nlinarith [Real.sqrt_nonneg (t : ℝ)]
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one] at hw
    rcases h with h | h
    · have u := hy.trans (Real.exp_le_exp.mpr (hx.trans h))
      rw [Real.exp_half, Real.exp_log hp] at u
      have hl' : Real.sqrt t ≤ (t : ℝ) := by nlinarith
      have hw' := add_le_add hw (one_div_le_one_div_of_le (by linarith) hl')
      refine (mul_le_mul_of_nonneg_right hw' h0).trans ?_
      rw [← add_div, div_mul_eq_mul_div]
      exact (div_le_iff₀ (by linarith : 0 < Real.sqrt t)).mpr (by linarith)
    · exact (mul_nonpos_of_nonpos_of_nonneg h h0).trans (by norm_num)
  · intro t m C v hm hmC hv
    have ht : 1 ≤ (t : ℝ) := by exact_mod_cast t.property
    have hp : 0 < (t : ℝ) := by linarith
    have hn := Real.log_nonneg ht
    have u := Real.add_one_le_exp (Real.log (t : ℝ) / 2)
    rw [Real.exp_half, Real.exp_log hp] at u
    calc
      _ ≤ m * C * (1 + Real.log t) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hv hm
      _ ≤ Real.log t / 2 * (1 + Real.log t) :=
        mul_le_mul_of_nonneg_right hmC (by linarith)
      _ ≤ 2 * (t : ℝ) := by
        nlinarith [Real.sq_sqrt hp.le, sq_nonneg (Real.log (t : ℝ) / 2 + 1),
          pow_le_pow_left₀ (by linarith) u 2]
  · intro C H J cost ε he
    have v := tendsto_pow_const_div_const_pow_of_one_lt 3 (show (1:ℝ) < 2 by norm_num)
    have w : Tendsto (fun n : ℕ => cost / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have u := ((v.const_mul (J*(H*(C*9)))).add w).const_mul J
    simp only [mul_zero, zero_add] at u
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((u.eventually (gt_mem_nhds he)).and
      ((eventually_ge_atTop 1).and (tendsto_natCast_atTop_atTop.eventually
         (eventually_ge_atTop (2*C)))))
    filter_upwards [eventually_ge_atTop ((N : ℝ)^3)] with L hL
    obtain ⟨n,hn,a,b⟩ := cube L N hL
    obtain ⟨c,d,e⟩ := hN n hn
    have pos : 1 ≤ (n : ℝ) := by exact_mod_cast d
    refine ⟨n,d,?_,?_,?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left e (sq_nonneg (n : ℝ))]
    · nlinarith [pow_le_pow_left₀ (show 0 ≤ (n : ℝ)+1 by positivity)
        (show (n : ℝ)+1 ≤ 2*n by linarith) 3, one_le_pow₀ pos (n:=3)]
    · refine le_trans (le_of_eq ?_) c.le
      ring
