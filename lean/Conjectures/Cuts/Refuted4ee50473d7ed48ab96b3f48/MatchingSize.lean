import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.MatchingLikely

namespace Drift.Matching

open Finset
noncomputable section

variable {t n : ℕ} {S : Finset ℕ}

def scale (t : ℕ) : ℝ := ((2^(t^2):ℕ):ℝ) / (16 * (t:ℝ)^40)

theorem small_power (ht : 1024 ≤ t) {j : ℕ} (hj : j ≤ 1024) :
    t^j ≤ 2^(t^2) := calc
  t^j ≤ (2^t)^j := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  _ ≤ 2^(t^2) := by
    rw [← pow_mul, sq t]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (hj.trans ht))

theorem level_small (ht : 1024 ≤ t) : t^64 < 2^(t^2) := calc
  t^64 < (2^t)^64 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
  _ ≤ 2^(t^2) := by
    rw [← pow_mul, sq t]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

theorem double_five (ht : 1024 ≤ t) : 2*t^5 ≤ t^64 := calc
  2*t^5 ≤ t * t^5 := Nat.mul_le_mul_right _ (by omega)
  _ ≤ t^64 := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by decide)

theorem scale_pos (ht : 1024 ≤ t) : 0 < scale t := by
  have : 0 < t := by omega
  unfold scale
  positivity

theorem scale_left (ht : 1024 ≤ t) (hn : 2^(t^2) / t^40 ≤ n) :
    8 * scale t ≤ n := by
  have hp : 0 < t := by omega
  have hp' : 0 < t^40 := by positivity
  have hn' : 1 ≤ n := (Nat.div_pos (small_power ht (by decide : 40 ≤ 1024)) hp').trans_le hn
  have h₁ := (Nat.div_lt_iff_lt_mul hp').mp (Nat.lt_succ_of_le hn)
  have h₂ : 2^(t^2) ≤ (2*n)*t^40 :=
    h₁.le.trans (Nat.mul_le_mul_right _ (by omega))
  have h₃ : ((2^(t^2):ℕ):ℝ) ≤ (2*(n:ℝ))*(t:ℝ)^40 := by exact_mod_cast h₂
  unfold scale
  rw [mul_div_assoc',div_le_iff₀ (by positivity)]
  linarith

theorem scale_right (ht : 1024 ≤ t) (hn : n ≤ 2^(t^2)*t^5) :
    (n:ℝ) ≤ scale t * (t^64 : ℕ) := by
  have hp : 0 < t := by omega
  have h₁ : 16*t^45 ≤ t^64 := calc
    _ ≤ t * t^45 := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right hp (by decide)
  have h₂ : n*(16*t^40) ≤ (2^(t^2))*t^64 := calc
    _ ≤ (2^(t^2)*t^5)*(16*t^40) := Nat.mul_le_mul_right _ hn
    _ = (2^(t^2))*(16*t^45) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₁
  unfold scale
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact_mod_cast h₂

theorem scale_ready (ht : 1024 ≤ t) (hS : S.card ≤ 2^(t^2)*t^5) :
    Ready S (t^64) (t^2+1+3*t^2) (scale t) := by
  have hp : 0 < t := by omega
  have hr : t^2+1+3*t^2 ≤ 5*t^2 := by
    have hh : 1 ≤ t^2 := Nat.pow_pos hp
    omega
  have hc : 26114560 ≤ t^3 :=
    (by decide : 26114560 ≤ (1024:ℕ)^3).trans (Nat.pow_le_pow_left ht _)
  have huge : 26114560*t^983 ≤ 2^(t^2) := calc
    _ ≤ t^3 * t^983 := Nat.mul_le_mul_right _ hc
    _ ≤ _ := by
      rw [← pow_add]
      exact small_power ht (by decide)
  have hn :
      2 * (t^2+1+3*t^2) * S.card * (101*(t^64)^7)^2 * (16*t^40)^2 ≤ (2^(t^2))^2 := by
    calc
      _ ≤ 2 * (5*t^2) * (2^(t^2)*t^5) * (101*(t^64)^7)^2 * (16*t^40)^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ hr) hS))
      _ = 2^(t^2) * (26114560*t^983) := by ring
      _ ≤ _ := by rw [sq (2^(t^2))]; exact Nat.mul_le_mul_left _ huge
  unfold Ready cost scale
  rw [div_pow,le_div_iff₀ (by positivity)]
  exact_mod_cast hn

theorem scale_unions (ht : 1024 ≤ t) (hS : S.card ≤ 2^(t^2)*t^5)
    {C : ℕ → Finset ℕ} (hC : ∀ y ∈ S, (C y).card ≤ 2^(t^2)) :
    S.card ≤ 2^(3*t^2) ∧ (S.biUnion C).card ≤ 2^(3*t^2) := by
  have hw : t^5 ≤ 2^(t^2) := small_power ht (by decide)
  have h := hS.trans (Nat.mul_le_mul_left _ hw)
  have bound : S.card * 2^(t^2) ≤ 2^(3*t^2) := by
    apply (Nat.mul_le_mul_right _ h).trans
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨(Nat.le_mul_of_pos_right _ (by positivity)).trans bound,?_⟩
  apply card_biUnion_le.trans
  exact (sum_le_sum hC).trans (by rw [sum_const, smul_eq_mul]; exact bound)

end
end Drift.Matching
