import Conjectures.TwinPrimes.OddtwinHalfComplementCross.Reflect
import Conjectures.TwinPrimes.OddtwinHalfComplementCross.Marks

open scoped Classical Polynomial
open Polynomial Finset Filter
open DswCubicOT DswCubicOT.Mark DswCubicOT.Certs.Char3 DswCubicOT.Char3ClosureAssembly
open DswCubicOT.RoughDiscrepancy DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure

namespace HalfCross
noncomputable section

def normalized (c t : ℝ) := lin c t / (c + 1)

lemma norm_bound {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hu : t ≤ 1) :
    |normalized c t| ≤ 1 := by
  unfold normalized lin
  rw [abs_div, abs_of_pos (by linarith : 0 < c + 1), div_le_iff₀ (by linarith), one_mul]
  unfold tieWeight
  split <;> rw [abs_le] <;> constructor <;> linarith

lemma normalize_band {c : ℝ} (hc : 0 < c) (n : ℕ) (I : Set ℝ) :
    ZRawType n I (lin c) = fun m => (c + 1) * ZRawType n I (normalized c) m := by
  funext m
  unfold ZRawType ZRaw
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  split
  · unfold normalized
    field_simp
  · simp

lemma normalized_bound {n : ℕ} (I : Set ℝ) (f : ℝ → ℝ)
    (hf : ∀ t ∈ I, |f t| ≤ 1) (m : Multiset ℕ) :
    |ZRawType n I f m| ≤ 0 + 1 * (2 : ℝ)^m.card := by
  unfold ZRawType ZRaw
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun s _ => ?_).trans_eq ?_
  · split
    next ht =>
      rw [abs_mul, mobiusSign, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      exact hf _ ht
    · norm_num
  · rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_coe, card_partLabels,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, one_mul, zero_add]

variable (F : Type) [Field F] [Fintype F]

private lemma scale_limit {T : ℝ → ℕ → Fˣ → F[X] → ℝ} (r : ℝ) (hr : 0 < r)
    (hv : VanishesUniformly T) :
    VanishesUniformly (fun κ n s h => r * T κ n s h) := by
  intro ε hε
  obtain ⟨k, hk, H⟩ := hv (ε / r) (div_pos hε hr)
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [H κ hκ hκk] with n hn s h hh
  rw [abs_mul, abs_of_pos hr, mul_comm]
  exact (le_div_iff₀ hr).mp (hn s h hh)

lemma low_vanish (hq : 3 ≤ Fintype.card F) (c : ℝ) (hc : 0 < c) :
    VanishesUniformly (F := F) (fun κ n s h =>
      roughDiscrepancy F κ n s h (remLow c n) (terminal c n)) := by
  let I : Set ℝ := Set.Ioc (9/20) (1/2)
  let g := fun n => ZRawType n I (normalized c)
  have hu : VanishesUniformly (F := F) (fun κ n s h =>
      directedRoughDiscrepancy F κ n s h (remLow c n) (g n)) := by
    refine vanishesUniformly_unsignedMark_of_bounded hq (c := 9/20) (M_φ := c+1)
      (C₁ := 0) (C₂ := 1) (by norm_num) (by norm_num) (by positivity) le_rfl zero_le_one
      (fun t => if t ∈ Set.Icc 0 (9/20) then 1 - c - t else 0) ?_ g ?_
    · intro t
      split
      next ht => rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      · rw [abs_zero]; positivity
    · intro n _ m _ _
      exact normalized_bound I (normalized c)
        (fun t ht => norm_bound hc (by linarith [ht.1]) (by linarith [ht.2])) m
  have hv := scale_limit F (c+1) (by positivity)
    (vanishesUniformly_roughDiscrepancy_of_directed F (remLow c) g hu)
  unfold terminal
  simp_rw [normalize_band hc, roughDiscrepancy_const_mul_right]
  exact hv

lemma high_vanish (hq : 3 ≤ Fintype.card F) (c : ℝ) (hc : 0 < c) :
    VanishesUniformly (F := F) (fun κ n s h =>
      roughDiscrepancy F κ n s h (remHigh c n) (terminal c n)) := by
  let I : Set ℝ := Set.Ioc (9/20) (1/2)
  let J : Set ℝ := Set.Ico (1/2) (11/20)
  let f := fun n => ZRawType n J (normalized c)
  let g := fun n => ZRawType n I (normalized c)
  have hd : VanishesUniformly (F := F) (fun κ n s h =>
      directedRoughDiscrepancy F κ n s h (f n) (g n)) := by
    refine prop26_weighted_vanish hq (9/20) (1/2) (1/2) (11/20) (1/4) I J
      (normalized c) (normalized c) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      norm_num
      exact ⟨ht.1.le, ht.2⟩
    · intro t ht
      norm_num
      exact ⟨ht.1, ht.2.le⟩
    · exact fun t ht => norm_bound hc (by linarith [ht.1]) (by linarith [ht.2])
    · exact fun t ht => norm_bound hc (by linarith [ht.1]) (by linarith [ht.2])
    · intro u v hu₁ hu₂ hv₁ hv₂
      unfold ReflectionMargins
      constructor
      · linarith
      · constructor
        · linarith
        · constructor <;> linarith
  have hpos : 0 < c + 1 := by linarith
  have hv := scale_limit F (c+1) hpos (scale_limit F (c+1) hpos
    (vanishesUniformly_roughDiscrepancy_of_directed F f g hd))
  unfold remHigh terminal
  simp_rw [normalize_band hc, roughDiscrepancy_const_mul_left, roughDiscrepancy_const_mul_right]
  exact hv

lemma cross_vanish (hq : 3 ≤ Fintype.card F) (c : ℝ) (hc : 0 < c) :
    VanishesUniformly (F := F) (fun κ n s h =>
      roughDiscrepancy F κ n s h (remLow c n) (terminal c n) +
      roughDiscrepancy F κ n s h (remHigh c n) (terminal c n)) := by
  intro ε hε
  obtain ⟨k₁, hk₁, H₁⟩ := low_vanish F hq c hc (ε/2) (by linarith)
  obtain ⟨k₂, hk₂, H₂⟩ := high_vanish F hq c hc (ε/2) (by linarith)
  refine ⟨min k₁ k₂, lt_min hk₁ hk₂, fun κ hκ hk => ?_⟩
  filter_upwards [H₁ κ hκ (hk.trans (min_le_left _ _)),
    H₂ κ hκ (hk.trans (min_le_right _ _))] with n h₁ h₂ s h hh
  exact (abs_add_le _ _).trans (by linarith [h₁ s h hh, h₂ s h hh])

end
end HalfCross
