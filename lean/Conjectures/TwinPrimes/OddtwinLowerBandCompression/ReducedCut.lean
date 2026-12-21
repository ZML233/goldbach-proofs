import Conjectures.TwinPrimes.OddtwinLowerBandCompression.ReducedCompare
import Conjectures.TwinPrimes.OddtwinLowerBandCompression.ReducedPeel
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Linear

namespace LowerRectClosed
open Hat LowerRectSelected Finset
open scoped Classical
noncomputable section

private def extra (f : ℝ → ℕ → Multiset ℕ → ℝ) (κ : ℝ) (n : ℕ) (m : Multiset ℕ) :=
  if ∀ j ∈ m, Hat.y κ n < j then 0 else f κ n m

private lemma extra_zero (f : ℝ → ℕ → Multiset ℕ → ℝ)
    (κ : ℝ) (hκ : 0 < κ) (hk : κ ≤ 1/100) (n : ℕ) (m : Multiset ℕ)
    (h : ∀ j ∈ m, 1/50 ≤ (j:ℝ)/n) : extra f κ n m = 0 := by
  unfold extra
  apply ite_eq_left
  intro j hj
  have h1 := h _ hj
  have hn : 0 < (n:ℝ) := by
    by_contra! hnot
    have hz := le_antisymm hnot (Nat.cast_nonneg n)
    rw [hz, div_zero] at h1
    norm_num at h1
  have h2 : κ * (n:ℝ) < (j:ℝ) := (lt_div_iff₀ hn).mp (by linarith only [hk, h1])
  exact lt_of_le_of_lt (min_le_left _ _) (Nat.floor_lt (by positivity) |>.mpr h2)

set_option maxHeartbeats 1200000 in
private lemma extra_eq {F : Type} [Field F] [Fintype F] (I : Set ℝ) (g : ℝ → ℝ)
    (f : ℝ → ℕ → Multiset ℕ → ℝ) (κ η : ℝ) (hκη : η ≤ κ)
    (n : ℕ) (s : Fˣ) (h : Polynomial F) :
    emp η n s h (f κ n) (restricted I g κ n) - emp κ n s h (f κ n) (raw I g n) =
      emp η n s h (extra f κ n) (restricted I g κ n) := by
  have hcut : Hat.y η n ≤ Hat.y κ n :=
    min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_right
      hκη (Nat.cast_nonneg n))) le_rfl
  have aux (A B C : Prop) [Decidable A] [Decidable B] [Decidable C] (x z : Multiset ℕ) :
      (if A ∧ B ∧ C ∧ (∀ j ∈ x, Hat.y η n < j) ∧ (∀ j ∈ z, Hat.y η n < j)
       then f κ n x * restricted I g κ n z else 0) -
      (if A ∧ B ∧ C ∧ (∀ j ∈ x, Hat.y κ n < j) ∧ (∀ j ∈ z, Hat.y κ n < j)
       then f κ n x * raw I g n z else 0) =
      (if A ∧ B ∧ C ∧ (∀ j ∈ x, Hat.y η n < j) ∧ (∀ j ∈ z, Hat.y η n < j)
       then extra f κ n x * restricted I g κ n z else 0) := by
    unfold restricted extra
    by_cases hz : ∀ j ∈ z, Hat.y κ n < j
    · by_cases hx : ∀ j ∈ x, Hat.y κ n < j
      · have hz' : ∀ j ∈ z, Hat.y η n < j :=
          fun j hj => hcut.trans_lt (hz j hj)
        have hx' : ∀ j ∈ x, Hat.y η n < j :=
          fun j hj => hcut.trans_lt (hx j hj)
        simp [eq_true hz, eq_true hx, eq_true hz', eq_true hx']
      · simp [hx]
    · simp [hz]
  unfold emp
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  let X := Hat.enc n x
  let Y := Polynomial.C (s:F) * X + h
  exact aux Y.Monic (Y.natDegree = n) (Squarefree (X * Y)) (Hat.typ X) (Hat.typ Y)

theorem cut (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (I : Set ℝ) (g : ℝ → ℝ) (hI : ∀ t ∈ I, 0 ≤ t ∧ t ≤ 9/20)
    (hg : ∀ t ∈ I, |g t| ≤ 1)
    (f : ℝ → ℕ → Multiset ℕ → ℝ) (hf : ∀ κ n m, |f κ n m| ≤ (2:ℝ)^m.card) :
    Vanish (F := F) (fun κ n s h =>
      emp (κ^512) n s h (f κ n) (restricted I g κ n) - emp κ n s h (f κ n) (raw I g n)) := by
  have hfb (κ : ℝ) (n : ℕ) (m : Multiset ℕ) : |extra f κ n m| ≤ (2:ℝ)^m.card := by
    unfold extra
    split
    · rw [abs_zero]; positivity
    · exact hf κ n m
  have ha := LowerRectClosed.compare F h2 I g hI hg (extra f) hfb
  have hb := LowerRectClosed.peel F h2 (1/50) 0 (46/100)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (extra f) (LowerRectClosed.W I g) (fun κ _ _ => LowerRectClosed.valid I g κ hI)
    (fun κ hκ hk => extra_zero f κ hκ hk)
    (fun κ _ _ => Or.inr ⟨fun n m => (hfb κ n m).trans
      ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 8) _).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 6))),
      fun n {_} [_] deg S => LowerRectClosed.W_bound I g κ hg n deg S⟩)
  have hv := Hat.van_add ha hb
  intro ε hε
  obtain ⟨k, hk, H⟩ := hv ε hε
  refine ⟨min k 1, lt_min hk zero_lt_one, fun κ hκ hkκ => ?_⟩
  filter_upwards [H κ hκ (hkκ.trans (min_le_left _ _))] with n hn s h hh
  have hh' := hn s h hh
  rw [sub_add_cancel] at hh'
  have hpow : κ^512 ≤ κ :=
    pow_le_of_le_one hκ.le (hkκ.trans (min_le_right _ _)) (by decide : (512:ℕ) ≠ 0)
  rw [extra_eq I g f κ _ hpow]
  exact hh'

end
end LowerRectClosed
