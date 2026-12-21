import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Matrix
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.DiskFrobenius

/- Adapted from PrimeGap186Kloosterman2Correlation, IterCore.
   Based on gfhdhytghd and Google DeepMind formal-papers, Apache-2.0,
   via FriedlanderIwaniec1985Tau3Ap58over115, revision
   f4c721348ad9eaa771f94ca31ca511989fca50c4. -/
noncomputable section
namespace Kl3Mill.Moving
open Dwork Dwork.Birch
open Finset

variable {p : ℕ} [Fact p.Prime]

abbrev Block (p : ℕ) [Fact p.Prime] := Matrix I9 I9 ℂ_[p]
abbrev Coeff (p : ℕ) [Fact p.Prime] := ℕ → Block p

def OneStep (m : Coeff p) (D E : Block p) : Prop :=
  ∀ n : ℕ,
    m n * N9 + (if 0 < n then m (n-1) * D else 0) =
      (p : ℂ_[p]) • (N9 * m n + (if p ≤ n then E * m (n-p) else 0)) +
        (n : ℂ_[p]) • m n

def Step (m : ℕ → Coeff p) (D : ℕ → Block p) : Prop :=
  ∀ r : ℕ, OneStep (m r) (D r) (D (r+1))

variable (m : ℕ → Coeff p)

/-- Coefficients of the ordered product, starting with the identity matrix. -/
def H : ℕ → ℕ → Matrix I9 I9 ℂ_[p]
  | 0, n => if n = 0 then 1 else 0
  | r + 1, n => ∑ de ∈ antidiagonal n,
      if p ^ r ∣ de.1 then
        m r (de.1 / p ^ r) * H r de.2
      else 0

/-- The block of the compression operator in row i and column j. -/
def T (r i j : ℕ) : Matrix I9 I9 ℂ_[p] :=
  if j ≤ p ^ r * i then H m r (p ^ r * i - j) else 0

lemma H_zero (n : ℕ) : H m 0 n = if n = 0 then 1 else 0 := by rw [H]

lemma H_succ (r n : ℕ) : H m (r + 1) n = ∑ de ∈ antidiagonal n,
    if p ^ r ∣ de.1 then
      m r (de.1 / p ^ r) * H m r de.2
    else 0 := by rw [H]

lemma H_one (n : ℕ) : H m 1 n = m 0 n := by
  rw [H_succ, sum_eq_single (n, 0)]
  · simp [H_zero]
  · rintro ⟨x, y⟩ h hne
    have hxy : x + y = n := mem_antidiagonal.mp h
    have hy : y ≠ 0 := by
      rintro rfl
      exact hne (by simp [← hxy])
    simp [H_zero, hy]
  · simp

lemma T_zero (i j : ℕ) : T m 0 i j = if i = j then 1 else 0 := by
  rw [T, pow_zero, one_mul, H_zero]
  split_ifs <;> first | rfl | omega

lemma T_one (i j : ℕ) : T m 1 i j =
    if j ≤ p * i then m 0 (p * i - j) else 0 := by
  rw [T, pow_one, H_one]

private lemma convolution {R : Type*} [Semiring R] {q : ℕ} (hq : 0 < q) (l j : ℕ)
    (f g : ℕ → R) :
    (if j ≤ q * l then ∑ de ∈ antidiagonal (q * l - j),
      if q ∣ de.1 then f (de.1 / q) * g de.2 else 0
    else 0) =
    ∑ k ∈ range (l + 1), f (l - k) * (if j ≤ q * k then g (q * k - j) else 0) := by
  by_cases hj : j ≤ q * l
  · rw [ite_eq_left hj]
    simp only [mul_ite, mul_zero, ← sum_filter]
    symm
    refine sum_bij (fun k _ => (q * (l - k), q * k - j)) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk, h⟩ := mem_filter.mp hk
      have hk' := Nat.mul_le_mul_left q (Nat.le_of_lt_succ (mem_range.mp hk))
      refine mem_filter.mpr ⟨mem_antidiagonal.mpr ?_, dvd_mul_right q _⟩
      dsimp
      rw [Nat.mul_sub]
      omega
    · intro k hk k' hk' he
      have h := (mem_filter.mp hk).2
      have h' := (mem_filter.mp hk').2
      have h₁ : q * k - j = q * k' - j := congrArg Prod.snd he
      exact Nat.eq_of_mul_eq_mul_left hq (by omega)
    · rintro ⟨x, y⟩ h
      obtain ⟨hxy, hx⟩ := mem_filter.mp h
      have hy : x + y = q * l - j := mem_antidiagonal.mp hxy
      change q ∣ x at hx
      obtain ⟨d, rfl⟩ := hx
      have hd := Nat.le_of_mul_le_mul_left (show q * d ≤ q * l by omega) hq
      refine ⟨l - d, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩
      · rw [Nat.mul_sub]
        omega
      · rw [Nat.sub_sub_self hd, Nat.mul_sub]
        exact Prod.ext rfl (by dsimp; omega)
    · intro k _
      dsimp
      rw [Nat.mul_div_cancel_left _ hq]
  · rw [ite_eq_right hj]
    symm
    refine sum_eq_zero fun k hk => ?_
    have hk' := Nat.mul_le_mul_left q (Nat.le_of_lt_succ (mem_range.mp hk))
    rw [ite_eq_right (by omega : ¬ j ≤ q * k), mul_zero]

theorem T_succ (r i j : ℕ) :
    T m (r + 1) i j =
      ∑ k ∈ range (p * i + 1),
        m r (p * i - k) * T m r k j := by
  simp only [T, H_succ, pow_succ, Nat.mul_assoc]
  exact convolution (Nat.pow_pos (Fact.out : p.Prime).pos) (p * i) j
    (m r) (H m r)

theorem H_succ_mul (r i : ℕ) :
    H m (r + 1) (p ^ (r + 1) * i) =
      ∑ k ∈ range (p * i + 1),
        m r (p * i - k) * H m r (p ^ r * k) := by
  simpa only [T, Nat.zero_le, ite_true, Nat.sub_zero] using T_succ m r i 0

end Kl3Mill.Moving
end
