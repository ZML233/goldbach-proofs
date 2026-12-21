import Conjectures.Goldbach.FctBalanced.Global

/-
SPDX-License-Identifier: Apache-2.0
A uniform finite cutoff in the imbalanced region.
-/
noncomputable section
namespace SquareProfile
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OrderTriple Real

variable {t y v M k : ℕ}

theorem far_cap (g : PrimitiveSum t (y^3) v) (fv : Full 2 v) (ft : Full k t)
    (hk : 11 ≤ k) (hf : 3000000000000000*t ≤ y^3) : y^3 < 2^202 := by
  by_contra! hy
  have h := global_inequality g fv ft hk hf
  have ht : 0 < (t:ℝ) := by exact_mod_cast g.a_pos
  have h₁ : (2:ℝ)^202 ≤ ↑(y^3:ℕ) := by exact_mod_cast hy
  have ht' : 2^51*t ≤ y^3 :=
    le_trans (Nat.mul_le_mul_right t (by decide +kernel : 2^51 ≤ 3000000000000000)) hf
  have h₂ : (2:ℝ)^51*t ≤ ↑(y^3:ℕ) := by exact_mod_cast ht'
  have ha := log_le_log (by positivity) h₁
  have hb := log_le_log (by positivity) h₂
  rw [log_pow,Nat.cast_ofNat] at ha
  rw [log_mul (by positivity) ht.ne',log_pow,Nat.cast_ofNat] at hb
  unfold charge at h
  split at h <;> linarith only [ha,hb,h,log_two_gt_d9]

lemma relative (hm : 2^202 ≤ M) (hs : 16*t^4 < M^3) :
    3000000000000001*t < M := by
  by_contra! h
  have hn : 0 < M := by omega
  have h₁ := Nat.pow_le_pow_left h 4
  rw [mul_pow] at h₁
  have h₂ : 3000000000000001^4 ≤ 16*M :=
    le_trans (by decide +kernel : 3000000000000001^4 ≤ 16*2^202) (Nat.mul_le_mul_left _ hm)
  have h₃ := calc
    M^4 ≤ (16*M)*t^4 := le_trans h₁ (Nat.mul_le_mul_right _ h₂)
    _ = M*(16*t^4) := by ring
    _ < M*M^3 := Nat.mul_lt_mul_of_pos_left hs hn
    _ = M^4 := by ring
  exact (lt_irrefl _ h₃)

theorem balanced_cap (g : PrimitiveSum t (y^3) v) (fv : Full 2 v) (ft : Full k t)
    (hk : 11 ≤ k) (hM : y^3 ≤ M) (hm : M ≤ y^3+t) (hs : 16*t^4 < M^3) :
    y^3 < 2^202 ∧ M < 2^203 ∧ t < 2^152 := by
  have hy : y^3 < 2^202 := by
    by_contra! he
    have ht := relative (he.trans hM) hs
    exact (not_lt_of_ge he) (far_cap g fv ft hk (by omega))
  have h₀ : M < 2^203 := by
    by_contra! he
    have ht := relative (show 2^202 ≤ M by omega) hs
    omega
  refine ⟨hy,h₀,?_⟩
  by_contra! ht
  have hv := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left ht 4)
  have hu := Nat.pow_le_pow_left h₀.le 3
  have h₁ : 16*(2^152)^4 < (2^203)^3 := hv.trans_lt (hs.trans_le hu)
  exact (by decide +kernel : ¬16*(2^152)^4 < (2^203)^3) h₁

end SquareProfile
end
