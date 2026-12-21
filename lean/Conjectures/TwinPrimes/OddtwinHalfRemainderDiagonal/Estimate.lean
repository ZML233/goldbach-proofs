import Conjectures.TwinPrimes.OddtwinHalfRemainderDiagonal.Reflect
import Conjectures.TwinPrimes.OddtwinHalfRemainderDiagonal.Marks

open scoped Classical Polynomial
open Polynomial Finset Filter
open DswCubicOT DswCubicOT.Mark DswCubicOT.Certs.Char3 DswCubicOT.Char3ClosureAssembly
open DswCubicOT.RoughDiscrepancy DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure

open HalfDiagAux

namespace HalfDiag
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

lemma low_low (hq : 3 ≤ Fintype.card F) (c : ℝ) (hc : 0 < c) :
    VanishesUniformly (F := F) (fun κ n s h =>
      roughDiscrepancy F κ n s h (remLow c n) (remLow c n)) := by
  let φ := fun t : ℝ => if t ∈ Set.Icc 0 (9/20) then 1 - c - t else 0
  have hφ (t : ℝ) : |φ t| ≤ c + 1 := by
    unfold φ
    split
    next ht => rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    · rw [abs_zero]; positivity
  apply vanishesUniformly_roughDiscrepancy_of_directed F (remLow c) (remLow c)
  refine vanishesUniformly_unsignedMark_of_bounded hq (c := 9/20) (M_φ := c+1)
    (C₁ := 0) (C₂ := c+1) (by norm_num) (by norm_num) (by positivity) le_rfl
    (by positivity) φ hφ (remLow c) ?_
  intro n _ m _ _
  unfold remLow unsignedMarkType
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => c + 1) fun s _ => ?_).trans_eq ?_
  · split
    · rw [abs_mul, mobiusSign, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hφ _
    · rw [abs_zero]; positivity
  · rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_coe, card_partLabels,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, zero_add, mul_comm]

lemma low_high (hq : 3 ≤ Fintype.card F) (c : ℝ) (hc : 0 < c) :
    VanishesUniformly (F := F) (fun κ n s h =>
      roughDiscrepancy F κ n s h (remLow c n) (remHigh c n)) := by
  let I : Set ℝ := Set.Ico (1/2) (11/20)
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
  unfold remHigh
  simp_rw [normalize_band hc, roughDiscrepancy_const_mul_right]
  exact hv

lemma high_high (hq : 3 ≤ Fintype.card F) (c : ℝ) (hc : 0 < c) :
    VanishesUniformly (F := F) (fun κ n s h =>
      roughDiscrepancy F κ n s h (remHigh c n) (remHigh c n)) := by
  let I : Set ℝ := Set.Ico (1/2) (11/20)
  let J : Set ℝ := Set.Ico (1/2) (11/20)
  let f := fun n => ZRawType n J (normalized c)
  let g := fun n => ZRawType n I (normalized c)
  have hd : VanishesUniformly (F := F) (fun κ n s h =>
      directedRoughDiscrepancy F κ n s h (f n) (g n)) := by
    refine prop26_weighted_vanish hq (1/2) (11/20) (1/2) (11/20) (1/4) I J
      (normalized c) (normalized c) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      norm_num
      exact ⟨ht.1, ht.2.le⟩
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
  unfold remHigh
  simp_rw [normalize_band hc, roughDiscrepancy_const_mul_left, roughDiscrepancy_const_mul_right]
  exact hv

lemma diag_identity {F : Type} [Field F] [Fintype F]
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : F[X]) (c : ℝ) :
    let D := roughDiscrepancy F κ n s h
    let A := band c (Set.Iic (1/2)) n
    let L := remLow c n
    let H := remHigh c n
    D p1Type p1Type - 2 * D p1Type A + D A A = D L L + 2 * D L H + D H H := by
  intro D A L H
  have hs (f g : Multiset ℕ → ℝ) : D f g = D g f := by
    unfold D roughDiscrepancy
    rw [add_comm]
  have hp (g : Multiset ℕ → ℝ) : D p1Type g = D A g + (D L g + D H g) := by
    change roughDiscrepancy F κ n s h p1Type g = _
    rw [roughDiscrepancy_congr_left F (f₂ := fun m => A m + (L m + H m))
      (fun hn m hm _ => prime_split c hn hm), roughDiscrepancy_add_left,
      roughDiscrepancy_add_left]
  rw [hp p1Type, hs A p1Type, hs L p1Type, hs H p1Type, hp A, hp L, hp H,
    hs A L, hs A H, hs H L]
  ring

lemma diag_vanish (hq : 3 ≤ Fintype.card F) (c : ℝ) (hc : 0 < c) :
    VanishesUniformly (F := F) (fun κ n s h =>
      roughDiscrepancy F κ n s h (remLow c n) (remLow c n) +
      2 * roughDiscrepancy F κ n s h (remLow c n) (remHigh c n) +
      roughDiscrepancy F κ n s h (remHigh c n) (remHigh c n)) := by
  intro ε hε
  obtain ⟨k₁, hk₁, H₁⟩ := low_low F hq c hc (ε/4) (by linarith)
  obtain ⟨k₂, hk₂, H₂⟩ := low_high F hq c hc (ε/4) (by linarith)
  obtain ⟨k₃, hk₃, H₃⟩ := high_high F hq c hc (ε/4) (by linarith)
  refine ⟨min k₁ (min k₂ k₃), lt_min hk₁ (lt_min hk₂ hk₃), fun κ hκ hk => ?_⟩
  obtain ⟨h₁, h₂₃⟩ := le_min_iff.mp hk
  obtain ⟨h₂, h₃⟩ := le_min_iff.mp h₂₃
  filter_upwards [H₁ κ hκ h₁, H₂ κ hκ h₂, H₃ κ hκ h₃] with n hn₁ hn₂ hn₃ s h hh
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (hn₁ s h hh), abs_le.mp (hn₂ s h hh),
    abs_le.mp (hn₃ s h hh)]

end
end HalfDiag
