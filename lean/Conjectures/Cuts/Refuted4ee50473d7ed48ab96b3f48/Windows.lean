import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.WindowsLift
import Mathlib.Analysis.SpecificLimits.Normed

/-!
Simultaneous arithmetic progressions in translated dyadic windows.
The hypothesis is the statement of Q17.shortProgressionMoment.
-/

namespace Drift.Windows

open Filter
open scoped Topology

theorem poly_small (A : ℝ) :
    ∀ᶠ t : ℕ in atTop, A * (t:ℝ)^18 < 2^t := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 18
    (by norm_num : (1:ℝ) < 2)).const_mul A
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at ht
  exact ht

theorem log_size (N : ℕ) (h : 1 ≤ N) :
    Real.log (4*(scale (2^(256*N)) (64*N):ℝ)+2) ≤ 1000*(N:ℝ) := by
  have he : (scale (2^(256*N)) (64*N):ℝ) = 2*2^(320*N) := by
    unfold scale
    push_cast
    rw [← pow_add, show 256*N + 64*N = 320*N by omega]
  rw [he]
  have hh : (1:ℝ) ≤ 2^(320*N) := one_le_pow₀ (by norm_num)
  calc
    _ ≤ Real.log ((2:ℝ)^(320*N+4)) := by
      apply Real.log_le_log (by positivity)
      rw [pow_add]
      linarith only [hh]
    _ = ((320*N+4:ℕ):ℝ) * Real.log 2 := Real.log_pow _ _
    _ ≤ ((320*N+4:ℕ):ℝ) * 2 :=
      mul_le_mul_of_nonneg_left (Real.log_le_self (by norm_num)) (by positivity)
    _ ≤ _ := by
      push_cast
      linarith only [show (1:ℝ) ≤ N by exact_mod_cast h]

theorem exponent_budget (t : ℕ) (h : 2 ≤ t) :
    t + (t^2/16)*2 + t^2 ≤ (t^2-t^2/8)*2 := by
  have : 2*t ≤ t^2 := by nlinarith
  omega

theorem budget_at (K : ℝ) (hK : 0 < K) :
    ∀ᶠ t : ℕ in atTop,
      (((64*t^2:ℕ):ℝ)+1) * ((64*t^2:ℕ):ℝ)^2 * 2*K*
        ((2^(t^2/16):ℕ):ℝ)^2 * ((2^(t^2):ℕ):ℝ) *
        (1000*((t^2:ℕ):ℝ))^6 < ((2^(t^2-t^2/8):ℕ):ℝ)^2 := by
  let A := 65*64^2*2*K*1000^6
  filter_upwards [eventually_ge_atTop (2:ℕ), poly_small A] with t ht hp
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hlt : 64*(t:ℝ)^2+1 ≤ 65*(t:ℝ)^2 := by nlinarith
  push_cast
  calc
    _ ≤ (65*(t:ℝ)^2) * (64*(t:ℝ)^2)^2 * 2*K*
        ((2:ℝ)^(t^2/16))^2 * 2^(t^2) * (1000*(t:ℝ)^2)^6 := by gcongr
    _ = (A*(t:ℝ)^18) * ((2:ℝ)^(t^2/16))^2 * 2^(t^2) := by unfold A; ring
    _ < (2:ℝ)^t * ((2:ℝ)^(t^2/16))^2 * 2^(t^2) := by gcongr
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (exponent_budget t ht)

/-- For any prescribed translates satisfying the family bounds there is
one top coordinate with all required AP estimates simultaneously. -/
theorem supply (hm : Moment) :
    ∀ᶠ t : ℕ in atTop, Family (2^(256*t^2)) (64*t^2) (2^(t^2))
      (2^(t^2/16)) (2^(t^2-t^2/8)) := by
  obtain ⟨K,hK,hc⟩ := bound hm
  filter_upwards [eventually_ge_atTop (2:ℕ), budget_at K hK] with t ht hb
  have ht2 : 1 ≤ t^2 := by nlinarith
  have hM : 1000 ≤ 2^(256*t^2) :=
    (by norm_num : 1000 ≤ 2^10).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hs : 100*2^(t^2) ≤ 2^(256*t^2) := calc
    _ ≤ 2^7*2^(t^2) := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq : 2^(t^2/16) ≤ 2^(256*t^2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have he : (2^(t^2-t^2/8))^2 ≤ 2^(256*t^2) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : (1:ℝ) ≤ 1000*((t^2:ℕ):ℝ) := by
    exact_mod_cast (by omega : 1 ≤ 1000*t^2)
  exact family_of_budget hc hK hM (by positivity) hs (by positivity) hq he h1
    (log_size _ ht2) hb

end Drift.Windows
