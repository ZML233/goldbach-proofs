import Mathlib
import Conjectures.TwinPrimes.ChangingOneSmallFactorAndReversingTheProductivePrimeClass.Rows
import Conjectures.TwinPrimes.ChangingOneSmallFactorAndReversingTheProductivePrimeClass.ErrorBound

open Filter Finset Topology
noncomputable section
namespace ProductiveT70


variable {m X : ℕ}

lemma bad_mult_props (hm : 1 ≤ m) (hL : 2 ≤ Real.log X) (v : Bool) :
    ∀ a ∈ badMult m X v, 1 ≤ a ∧ a % 3 = 1 ∧ score X a v < 0.01 ∧
      4 * (a:ℝ) * X ≤ paramX m X := by
  intro a ha
  obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
  obtain ⟨hbox,hscore⟩ := mem_filter.mp hf
  refine ⟨mult_pos hm hL hbox,mult_mod hm hL hbox,hscore,?_⟩
  rw [paramX, mul_assoc (4:ℝ) (2^m) ((Real.log X)^total m)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mult_le hm hL hbox) (by norm_num : (0:ℝ) ≤ 4)) (Nat.cast_nonneg X)

lemma bad_size (sw : SW) (hm : 1 ≤ m) (v : Bool) (hr : raw m (shift v)) :
    ∀ᶠ X : ℕ in atTop,
      20 * ((bad m X v).card:ℝ) ≤ ((box m (Real.log X)).card:ℝ) := by
  filter_upwards [raw_use hr (density sw hm),par_log m,allQ_lb sw,
    tend_log_nat.eventually_ge_atTop 2,eventually_ge_atTop 10] with X hu hl hq hL hX
  have hx := par_ge m hL
  have hs := bad_mult_props hm hL v
  have hh : Real.log (paramX m X) ≤ 2 * Real.log X := by linarith [hl.2]
  specialize hu (lower X (shift v) (badMult m X v)) (upper X (shift v) (badMult m X v))
    (fun a _ => row_valid hX hx hs a)
  have hd := row_deficit hX hx hh (rho_lb (shift v)) (badMult_sub hm hL v) hs
  have hres := le_trans hd hu
  rw [badMult_card hm hL v,mass] at hres
  apply (mul_le_mul_iff_left₀ hq.2).mp
  linarith only [hres]

end ProductiveT70
