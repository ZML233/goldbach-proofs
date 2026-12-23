import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Defs

-- Copy of OddtwinLowUnsignedCounts.HSDefs by zcxiaobao; module and space names changed only (HalfSelected to HalfSelectedLow).
/- SPDX-License-Identifier: Apache-2.0
Source: CGandGameEngineLearner/goldbach-proofs, OddtwinHalfSelectedSwitch (PR #13068,
a399d7a2791003b33ef914a740fd632ef1fedd6a), contributor kanfanle233.
Adapted for this proof with local module references and names. -/

namespace HalfSelectedLow
open Hat EightSecondProof Finset
open scoped Classical
noncomputable section

def raw (I : Set ℝ) (g : ℝ → ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(mLabels m),
    if mass n m S ∈ I then g (mass n m S) * (-1:ℝ)^Sᶜ.card else 0

def sel (φ : ℝ → ℝ) (b : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(mLabels m),
    if mass n m S ≤ b then (-1:ℝ)^S.card * φ (mass n m S) else 0

def restricted (I : Set ℝ) (g : ℝ → ℝ) (κ : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  if ∀ j ∈ m, Hat.y κ n < j then raw I g n m else 0

lemma raw_bound (I : Set ℝ) (g : ℝ → ℝ) (hg : ∀ t ∈ I, |g t| ≤ 1)
    (n : ℕ) (m : Multiset ℕ) : |raw I g n m| ≤ (2:ℝ)^m.card := by
  unfold raw
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun S _ => ?_).trans_eq ?_
  · split
    next h => rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]; exact hg _ h
    · norm_num
  · rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_coe, card_mLabels,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]

lemma sel_bound (φ : ℝ → ℝ) (hp : ∀ t, |φ t| ≤ 1) (b : ℝ)
    (n : ℕ) (m : Multiset ℕ) : |sel φ b n m| ≤ (2:ℝ)^m.card := by
  unfold sel
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun S _ => ?_).trans_eq ?_
  · split
    · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hp _
    · norm_num
  · rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_coe, card_mLabels,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]

lemma restricted_bound (I : Set ℝ) (g : ℝ → ℝ) (hg : ∀ t ∈ I, |g t| ≤ 1)
    (κ : ℝ) (n : ℕ) (m : Multiset ℕ) : |restricted I g κ n m| ≤ (2:ℝ)^m.card := by
  unfold restricted
  split
  · exact raw_bound I g hg n m
  · rw [abs_zero]; positivity

end
end HalfSelectedLow
