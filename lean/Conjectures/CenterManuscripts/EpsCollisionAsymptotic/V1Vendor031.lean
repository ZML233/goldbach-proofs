import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor005

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.CorrelationScales =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.HighFrequency.CorrelationScales with local module paths and explicit expressions.

namespace AllScalesEPSElliott
open Filter Real
noncomputable section

def bandCount (L W : ℝ) : ℕ := ⌊log L / (1200*W)⌋₊

theorem eta_at_correlation_scale {κ W u : ℝ} :
    exp (-(bandCount (exp (κ*√u)) W : ℝ)) ≤ exp 1 * exp (-(κ/(1200*W))*√u) := by
  have h := Nat.lt_floor_add_one (log (exp (κ*√u))/(1200*W))
  rw [log_exp] at h
  rw [← exp_add, exp_le_exp]
  unfold bandCount
  rw [log_exp]
  have hid : -(κ/(1200*W))*√u = -(κ*√u/(1200*W)) := by ring
  linarith

theorem centering_modulus_scale {L W l : ℝ} (hL : 1 ≤ L) (hW : 10 ≤ W)
    (hl : l ≤ L^(1/100 : ℝ)) :
    l * (2:ℝ)^bandCount L W * exp (bandCount L W) * L^(-(1/20):ℝ) ≤
      exp (-(bandCount L W : ℝ)) := by
  let J := bandCount L W
  have hlog := log_nonneg hL
  have hwpos : 0 < 1200*W := by linarith
  have hJ : (J:ℝ) * (1200*W) ≤ log L :=
    (le_div_iff₀ hwpos).mp (Nat.floor_le (div_nonneg hlog hwpos.le))
  have hJsmall : 12000*(J:ℝ) ≤ log L := by
    nlinarith only [hJ, mul_le_mul_of_nonneg_left hW (show 0 ≤ 1200*(J:ℝ) by positivity)]
  have hb : (2:ℝ)^J ≤ exp J := by
    rw [show (J:ℝ) = (J:ℝ)*1 by ring, exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1:ℝ)]) _
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  change l * 2^J * exp J * _ ≤ _
  calc
    _ ≤ L^(1/100:ℝ) * exp J * exp J * L^(-(1/20):ℝ) := by
      gcongr
    _ ≤ _ := by
      rw [rpow_def_of_pos hLpos, rpow_def_of_pos hLpos, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
      change _ ≤ -(J:ℝ)
      linarith only [hJsmall, Nat.cast_nonneg (α:=ℝ) J]

theorem spectral_scale {C W : ℝ} (hC : 0 ≤ C)
    (hCW : C / √W ≤ exp (-6)) (J : ℕ) :
    exp (4*J) / exp (-(J:ℝ)) * (C / √W)^J ≤ exp (-(J:ℝ)) := by
  have h := pow_le_pow_left₀ (div_nonneg hC (sqrt_nonneg W)) hCW J
  calc
    _ ≤ exp (4*J) / exp (-(J:ℝ)) * (exp (-6))^J := by gcongr
    _ = _ := by rw [← exp_sub, ← exp_nat_mul, ← exp_add]; congr 1; ring

theorem correlation_scale_ranges {κ : ℝ} (hκ : 0 < κ) (hshort : κ ≤ 1/1280) :
    ∀ᶠ u : ℝ in atTop, ∀ l : ℝ, l ≤ exp (4*u^(1/4:ℝ)) →
      l ≤ (exp (κ*√u))^(1/100:ℝ) ∧ u ≤ exp (κ*√u) ∧
      exp (-√u/640) ≤ (exp (κ*√u))^(-2:ℝ) := by
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).eventually_ge_atTop (400/κ)
  have huE := (tendsto_exp_mul_div_rpow_atTop 2 κ hκ).comp tendsto_sqrt_atTop
  filter_upwards [hlim, huE.eventually_ge_atTop 1, eventually_gt_atTop (0:ℝ)]
    with u hu hex hpos l hl
  have hp : 0 < u^(1/4:ℝ) := rpow_pos_of_pos hpos _
  have hs : (u^(1/4:ℝ))^2 = √u := by
    rw [← rpow_mul_natCast hpos.le, sqrt_eq_rpow]
    norm_num
  have h400 : 400 ≤ κ*u^(1/4:ℝ) := by
    change 400/κ ≤ u^(1/4:ℝ) at hu
    rw [div_le_iff₀ hκ] at hu
    linarith
  have hx : u ≤ exp (κ*√u) := by
    change 1 ≤ exp (κ*√u) / (√u)^(2:ℝ) at hex
    rw [rpow_two, sq_sqrt hpos.le, one_le_div hpos] at hex
    exact hex
  refine ⟨hl.trans ?_, hx, ?_⟩
  · rw [← exp_mul, exp_le_exp, ← hs]
    nlinarith only [mul_le_mul_of_nonneg_right h400 hp.le]
  · rw [← exp_mul, exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_right hshort (sqrt_nonneg u)]

end
end AllScalesEPSElliott

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.PrimeBands =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.TruncatedPadding.PrimeBands with local module paths and explicit expressions.

namespace AllScalesEPSElliott
open Real Finset
noncomputable section

def primeBandEdge (L W : ℝ) (i : ℕ) : ℝ :=
  exp ((199/200)*log L + 6*W*i)

def centeredPrimeBand (L W : ℝ) (l i : ℕ) : Finset ℕ :=
  (primesTo (exp L)).filter fun p =>
    p % 5=1 ∧ primeBandEdge L W i ≤ log p ∧ log p < primeBandEdge L W (i+1) ∧ ¬p ∣ l

theorem last_primeBandEdge_le {L W : ℝ} (hL : 1 ≤ L) (hW : 0 < W) :
    primeBandEdge L W (bandCount L W) ≤ L := by
  have hf := Nat.floor_le (div_nonneg (log_nonneg hL) (show 0 ≤ 1200*W by positivity))
  have hj := (le_div_iff₀ (show 0 < 1200*W by positivity)).mp hf
  change (bandCount L W:ℝ) * (1200*W) ≤ log L at hj
  apply (le_log_iff_exp_le (zero_lt_one.trans_le hL)).mp
  linarith only [hj]

private theorem edge_sum_le {L W : ℝ} (hW : 1 ≤ W) (n : ℕ) :
    (∑ i ∈ range n, primeBandEdge L W (i+1)) ≤ 2 * primeBandEdge L W n := by
  have hg : 2 ≤ exp (6*W) := by linarith [add_one_le_exp (6*W)]
  induction n with
  | zero => simp [primeBandEdge, (exp_pos _).le]
  | succ n ih =>
    rw [sum_range_succ]
    have he : primeBandEdge L W (n+1) = primeBandEdge L W n * exp (6*W) := by
      rw [primeBandEdge, primeBandEdge, ← exp_add]
      push_cast
      congr 1
      ring
    rw [he]
    have h := mul_le_mul_of_nonneg_left hg (exp_nonneg ((199/200)*log L+6*W*n))
    change primeBandEdge L W n * 2 ≤ primeBandEdge L W n * exp (6*W) at h
    linarith only [ih,h]

theorem centered_label_log_le {L W : ℝ} (hL : 1 ≤ L) (hW : 1 ≤ W) (l : ℕ)
    (p : ℕ → ℕ) (hp : ∀ i < bandCount L W, p i ∈ centeredPrimeBand L W l i) :
    log ((∏ i ∈ range (bandCount L W), p i : ℕ) : ℝ) ≤ 2*L := by
  push_cast
  rw [Real.log_prod]
  · calc
      _ ≤ ∑ i ∈ range (bandCount L W), primeBandEdge L W (i+1) :=
        sum_le_sum fun i hi => (mem_filter.mp (hp i (mem_range.mp hi))).2.2.2.1.le
      _ ≤ 2 * primeBandEdge L W (bandCount L W) := edge_sum_le hW _
      _ ≤ 2*L := by gcongr; exact last_primeBandEdge_le hL (zero_lt_one.trans_le hW)
  · intro i hi
    exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp (hp i (mem_range.mp hi))).1).ne_zero

theorem centeredPrimeBand_disjoint {L W : ℝ} (hW : 0 ≤ W) (l : ℕ) {i j : ℕ} (hij : i < j) :
    Disjoint (centeredPrimeBand L W l i) (centeredPrimeBand L W l j) := by
  apply disjoint_left.mpr
  intro p hpi hpj
  have hlo := (mem_filter.mp hpj).2.2.1
  have hhi := (mem_filter.mp hpi).2.2.2.1
  have hm : primeBandEdge L W (i+1) ≤ primeBandEdge L W j := by
    unfold primeBandEdge
    gcongr
    exact_mod_cast hij
  exact (not_lt_of_ge (hm.trans hlo)) hhi

end
end AllScalesEPSElliott
