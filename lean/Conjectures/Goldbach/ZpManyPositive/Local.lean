import Mathlib

namespace ZpMass

open Finset Filter

noncomputable section

private lemma log_six_le {u v : ℕ} (hu : 0 < u) (hv : 6^20 ≤ v) (h : u ≤ 6*v) :
    Real.log (u : ℝ) ≤ (21/20:ℝ) * Real.log (v : ℝ) := by
  have hv' : (6 : ℝ)^20 ≤ (v : ℝ) := by exact_mod_cast hv
  have hv0 : 0 < (v : ℝ) := lt_of_lt_of_le (by norm_num) hv'
  have hlog := Real.log_le_log (by norm_num) hv'
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have h' : (u : ℝ) ≤ 6 * (v : ℝ) := by exact_mod_cast h
  have hlog' := Real.log_le_log (by positivity) h'
  rw [Real.log_mul (by norm_num) hv0.ne'] at hlog'
  linarith

private lemma weighted_cube {x : ℝ} (hx : 0 ≤ x) (hhalf : x ≤ 1/2) :
    (21/20 : ℝ)^2 * (x^3 * (1-2*x)) ≤ (1-x)/32 := by
  have h : x^3 * (1-2*x) ≤ 27/2048 := by
    have hsq : 0 ≤ (3-8*x)^2 * (64*x^2+16*x+3) := by positivity
    linarith only [hsq]
  linarith only [h, hhalf]

theorem local_bound : ∀ᶠ X : ℕ in atTop, ∀ n m a b : ℕ,
    X < n → n ≤ 2*X → n ≤ 4*m → 4*m ≤ 3*n → 2 ≤ a → a ≤ b → m = a*b →
    let x := Real.log (a:ℝ) / Real.log (m:ℝ)
    Real.log (((3*X/2:ℕ)):ℝ) * ((Real.log (n:ℝ))^2 * (x^4*(1-2*x)) / (n:ℝ)) ≤
      (21/20:ℝ) / (32 * X) * (Real.log (a:ℝ) * Real.log (b:ℝ) * Real.log ((n-m:ℕ):ℝ)) := by
  filter_upwards [eventually_ge_atTop (4 * (6:ℕ)^20)] with X hX
  intro n m a b hXn _hnX hnm hmn ha hab hm x
  have hXpos : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have ha' : 1 < (a : ℝ) := by exact_mod_cast (show 1 < a by omega)
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hb' : 1 < (b : ℝ) := ha'.trans_le hab'
  have hla := Real.log_pos ha'
  have hlb := Real.log_pos hb'
  have hlab := Real.log_le_log (by linarith : 0 < (a : ℝ)) hab'
  have hlm : Real.log (m : ℝ) = Real.log (a : ℝ) + Real.log (b : ℝ) := by
    rw [hm, Nat.cast_mul, Real.log_mul (by linarith) (by linarith)]
  have hmpos : 0 < Real.log (m : ℝ) := by linarith
  have hx : 0 ≤ x := div_nonneg hla.le hmpos.le
  have hhalf : x ≤ 1/2 := (div_le_iff₀ hmpos).mpr (by linarith)
  have hax : x * Real.log (m : ℝ) = Real.log (a : ℝ) := div_mul_cancel₀ _ hmpos.ne'
  have hbx : (1-x) * Real.log (m : ℝ) = Real.log (b : ℝ) := by
    rw [sub_mul, one_mul, hax, hlm]
    ring
  have hn0 := Real.log_nonneg (show 1 ≤ (n : ℝ) by exact_mod_cast (show 1 ≤ n by omega))
  have hq0 := Real.log_nonneg (show 1 ≤ ((n-m:ℕ) : ℝ) by
    exact_mod_cast (show 1 ≤ n-m by omega))
  have h1 := log_six_le (u := n) (v := m) (by omega) (by omega) (by omega)
  have h2 := log_six_le (u := 3*X/2) (v := n-m) (by omega) (by omega) (by omega)
  have h0 : 0 ≤ 1-2*x := by linarith
  have hnum : (Real.log (n:ℝ))^2 * (x^4*(1-2*x)) ≤
      Real.log (a:ℝ) * Real.log (b:ℝ) / 32 := by
    calc
      _ ≤ ((21/20 : ℝ) * Real.log (m : ℝ))^2 * (x^4*(1-2*x)) := by gcongr
      _ = x * Real.log (m : ℝ)^2 * ((21/20 : ℝ)^2 * (x^3*(1-2*x))) := by ring
      _ ≤ x * Real.log (m : ℝ)^2 * ((1-x)/32) :=
        mul_le_mul_of_nonneg_left (weighted_cube hx hhalf) (by positivity)
      _ = _ := by rw [← hax, ← hbx]; ring
  calc
    _ ≤ ((21/20:ℝ) * Real.log ((n-m:ℕ):ℝ)) *
        ((Real.log (a:ℝ) * Real.log (b:ℝ) / 32) / (X:ℝ)) := by
      apply mul_le_mul h2 _ (by positivity) (by positivity)
      exact div_le_div₀ (by positivity) hnum hXpos (by exact_mod_cast hXn.le)
    _ = _ := by rw [div_eq_mul_inv _ (32 * (X:ℝ)), mul_inv_rev]; ring

end

end ZpMass
