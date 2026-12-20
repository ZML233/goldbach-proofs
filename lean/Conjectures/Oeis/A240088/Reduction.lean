import Conjectures.Goldbach.Lagrange1770FourSquaresAndLegendreThreeSquares

-- SPDX-License-Identifier: Apache-2.0

/-! # Ordinary triangular, square and pentagonal numbers

Completing the squares gives an *oriented* condition on the first
coordinate. The sign matters since the pentagonal index must be natural.
-/

namespace Polygonal345

def tri (i : ℕ) : ℕ := i * (i + 1) / 2

def pent (k : ℕ) : ℕ := 3 * k * (k - 1) / 2 + k

def Rep (n : ℕ) : Prop := ∃ i j k : ℕ, tri i + j ^ 2 + pent k = n

def Q (x b y : ℤ) : ℤ := x ^ 2 + 3 * b ^ 2 + 6 * y ^ 2

lemma twice_tri (i : ℕ) : 2 * tri i = i * (i + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self i).two_dvd

lemma twice_pent (k : ℕ) : 2 * pent k + k = 3 * k ^ 2 := by
  have h : 2 ∣ 3 * k * (k - 1) := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (Nat.even_mul_pred_self k).two_dvd _
  rw [pent, mul_add, Nat.mul_div_cancel' h]
  cases k with
  | zero => decide
  | succ k => rw [Nat.add_sub_cancel]; ring

lemma coeff_identity (i j k n : ℕ) :
    tri i + j ^ 2 + pent k = n ↔
    (6 * (k : ℤ) - 1) ^ 2 + 3 * (2 * (i : ℤ) + 1) ^ 2 + 24 * (j : ℤ) ^ 2 =
      24 * (n : ℤ) + 4 := by
  have hi : 2 * (tri i : ℤ) = i * ((i : ℤ) + 1) := by exact_mod_cast twice_tri i
  have hk : 2 * (pent k : ℤ) + k = 3 * (k : ℤ) ^ 2 := by exact_mod_cast twice_pent k
  constructor
  · intro H
    have H' : (tri i : ℤ) + (j : ℤ) ^ 2 + pent k = n := by exact_mod_cast H
    linarith
  · intro H
    suffices (tri i : ℤ) + (j : ℤ) ^ 2 + pent k = n by exact_mod_cast this
    linarith

lemma sq_mod_two (x : ℤ) : x ^ 2 % 2 = x % 2 := by
  rw [sq, Int.mul_emod]
  rcases show x % 2 = 0 ∨ x % 2 = 1 by omega with h | h <;> rw [h] <;> decide

lemma sq_mod_three (x : ℤ) : x ^ 2 % 3 = if x % 3 = 0 then 0 else 1 := by
  rw [sq, Int.mul_emod]
  rcases show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega with h | h | h <;> rw [h] <;> decide

lemma parity {n : ℕ} {x b y : ℤ} (h : Q x b y = 6 * (n : ℤ) + 1) :
    (x + b) % 2 = 1 ∧ x % 3 ≠ 0 := by
  unfold Q at h
  have h₂ := sq_mod_two x
  have h₂' := sq_mod_two b
  have h₃ := sq_mod_three x
  split at h₃ <;> omega

lemma rep_signed {n : ℕ} {x b y : ℤ} (h : Q x b y = 6 * (n : ℤ) + 1)
    (hx : x % 3 = 2) (hl : -1 ≤ x + 3 * b) : Rep n := by
  have ho := (parity h).1
  obtain ⟨i, hi⟩ : ∃ i : ℕ, 2 * (i : ℤ) + 1 = |x - b| := by
    refine ⟨(|x - b| / 2).toNat, ?_⟩
    rcases le_total 0 (x - b) with ht | ht
    · rw [abs_of_nonneg ht]
      omega
    · rw [abs_of_nonpos ht]
      omega
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 6 * (k : ℤ) - 1 = x + 3 * b :=
    ⟨((x + 3 * b + 1) / 6).toNat, by omega⟩
  refine ⟨i, y.natAbs, k, (coeff_identity ..).2 ?_⟩
  rw [hi, hk, sq_abs, Int.natAbs_sq]
  unfold Q at h
  linarith

theorem rep_iff_signed (n : ℕ) : Rep n ↔
    ∃ x b y : ℤ, Q x b y = 6 * (n : ℤ) + 1 ∧ x % 3 = 2 ∧ -1 ≤ x + 3 * b := by
  constructor
  · rintro ⟨i, j, k, h⟩
    replace h := (coeff_identity ..).1 h
    obtain ⟨v, hv⟩ : ∃ v : ℤ, (v = 2 * (i : ℤ) + 1 ∨ v = -(2 * (i : ℤ) + 1)) ∧
        (6 * (k : ℤ) - 1 - v) % 4 = 0 := by
      by_cases h4 : (6 * (k : ℤ) - 1 - (2 * (i : ℤ) + 1)) % 4 = 0
      · exact ⟨_, Or.inl rfl, h4⟩
      · exact ⟨_, Or.inr rfl, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b : ℤ, 4 * b = 6 * (k : ℤ) - 1 - v :=
      ⟨(6 * (k : ℤ) - 1 - v) / 4, by have := hv.2; omega⟩
    refine ⟨v + b, b, j, ?_, by omega, by omega⟩
    have h1 : 6 * (k : ℤ) - 1 = v + 4 * b := by omega
    have h2 : (2 * (i : ℤ) + 1) ^ 2 = v ^ 2 := by
      rcases hv.1 with rfl | rfl <;> ring
    rw [h1, h2] at h
    unfold Q
    linarith
  · rintro ⟨x, b, y, h, hx, hl⟩
    exact rep_signed h hx hl

theorem rep_of_good {n : ℕ} {x b y : ℤ} (h : Q x b y = 6 * (n : ℤ) + 1)
    (hx : 0 ≤ x) (hb : 0 ≤ b) (hg : x % 3 = 2 ∨ x ≤ 3 * b + 1) : Rep n := by
  by_cases hx' : x % 3 = 2
  · exact rep_signed h hx' (by omega)
  · have hm := (parity h).2
    have h' : Q (-x) b y = 6 * (n : ℤ) + 1 := by simpa [Q] using h
    exact rep_signed h' (by omega) (by omega)

theorem rep_of_q {n : ℕ} {x b y : ℤ} (h : Q x b y = 6 * (n : ℤ) + 1)
    (hg : |x| % 3 = 2 ∨ |x| ≤ 3 * |b| + 1) : Rep n :=
  rep_of_good (x := |x|) (b := |b|) (y := y) (by simpa [Q] using h)
    (abs_nonneg _) (abs_nonneg _) hg

open Finset

open scoped Classical in
noncomputable def count (n : ℕ) : ℕ :=
  letI := Classical.propDecidable
  ∑ i ∈ range (n + 2), ∑ j ∈ range (n + 2), ∑ k ∈ range (n + 2),
    if tri i + j ^ 2 + pent k = n then 1 else 0

lemma count_pos_iff (n : ℕ) : 0 < count n ↔ Rep n := by
  have ht (i : ℕ) : i ≤ tri i := by
    have h := twice_tri i
    have : i ≤ i ^ 2 := Nat.le_self_pow (by decide) i
    nlinarith
  have hp (k : ℕ) : k ≤ pent k := by unfold pent; omega
  unfold count
  simp only [sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _), mem_range]
  constructor
  · rintro ⟨i, _, j, _, k, _, h⟩
    exact ⟨i, j, k, by split at h <;> simp_all⟩
  · rintro ⟨i, j, k, h⟩
    have hi := ht i
    have hk := hp k
    have hj : j ≤ j ^ 2 := Nat.le_self_pow (by decide) j
    exact ⟨i, by omega, j, by omega, k, by omega, by rw [ite_eq_left h]; decide⟩

end Polygonal345

namespace Polygonal345

lemma split_three {N : ℤ} {a b c : ℤ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 2 * N)
    (hc : c % 2 = 0) : ∃ u v r : ℤ, u ^ 2 + v ^ 2 + 2 * r ^ 2 = N := by
  have ha := sq_mod_two a
  have hb := sq_mod_two b
  have hc' := sq_mod_two c
  obtain ⟨u, hu⟩ : ∃ u : ℤ, 2 * u = a + b := ⟨(a + b) / 2, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v : ℤ, 2 * v = a - b := ⟨(a - b) / 2, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r : ℤ, 2 * r = c := ⟨c / 2, by omega⟩
  have h₁ : a = u + v := by omega
  have h₂ : b = u - v := by omega
  refine ⟨u, v, r, ?_⟩
  rw [h₁, h₂, ← hr] at h
  linarith

lemma odd_seed (N : ℕ) (hN : N % 2 = 1) :
    ∃ u v r : ℤ, u ^ 2 + v ^ 2 + 2 * r ^ 2 = (N : ℤ) := by
  have h : ¬ ∃ k m : ℕ, 2 * N = 4 ^ k * (8 * m + 7) := by
    rintro ⟨k, m, he⟩
    cases k with
    | zero => simp only [pow_zero, one_mul] at he; omega
    | succ k => rw [pow_succ', mul_assoc] at he; omega
  obtain ⟨a, b, c, habc⟩ :=
    (Conjectures.Goldbach.Lagrange1770FourSquaresAndLegendreThreeSquares.2 (2 * N)).2 h
  have e : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 2 * (N : ℤ) := by
    exact_mod_cast habc
  have ha := sq_mod_two a
  have hb := sq_mod_two b
  have hc := sq_mod_two c
  rcases show (c : ℤ) % 2 = 0 ∨ (b : ℤ) % 2 = 0 ∨ (a : ℤ) % 2 = 0 by omega with t | t | t
  · exact split_three e t
  · exact split_three (a := a) (b := c) (by linarith) t
  · exact split_three (a := b) (b := c) (by linarith) t

lemma binary_change {v r : ℤ} (hv : (v ^ 2 + 2 * r ^ 2) % 3 = 0) :
    ∃ b y : ℤ, 3 * b ^ 2 + 6 * y ^ 2 = v ^ 2 + 2 * r ^ 2 := by
  have h₁ := sq_mod_three v
  have h₂ := sq_mod_three r
  obtain ⟨s, hs, ht⟩ : ∃ s : ℤ, s ^ 2 = r ^ 2 ∧ (v - s) % 3 = 0 := by
    by_cases hvs : (v - r) % 3 = 0
    · exact ⟨r, rfl, hvs⟩
    · refine ⟨-r, neg_sq _, ?_⟩
      rcases show v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 by omega with hv₀ | hv₀ | hv₀ <;>
        split at h₁ <;> split at h₂ <;> omega
  obtain ⟨y, hy⟩ : ∃ y : ℤ, v = s + 3 * y := ⟨(v - s) / 3, by omega⟩
  exact ⟨s + y, y, by rw [hy, ← hs]; ring⟩

lemma q_seed_of_sum {N u v r : ℤ} (h : u ^ 2 + v ^ 2 + 2 * r ^ 2 = N)
    (hN : N % 3 = 1) : ∃ x b y : ℤ, Q x b y = N ∧ (x = u ∨ x = v) := by
  have hu := sq_mod_three u
  have hv := sq_mod_three v
  have hr := sq_mod_three r
  rcases show (v ^ 2 + 2 * r ^ 2) % 3 = 0 ∨ (u ^ 2 + 2 * r ^ 2) % 3 = 0 by
    split at hu <;> split at hv <;> split at hr <;> omega with h₀ | h₀
  · obtain ⟨b, y, he⟩ := binary_change h₀
    exact ⟨u, b, y, by unfold Q; linarith, Or.inl rfl⟩
  · obtain ⟨b, y, he⟩ := binary_change h₀
    exact ⟨v, b, y, by unfold Q; linarith, Or.inr rfl⟩

theorem q_seed (n : ℕ) : ∃ x b y : ℤ, Q x b y = 6 * (n : ℤ) + 1 := by
  obtain ⟨u, v, r, h⟩ := odd_seed (6 * n + 1) (by omega)
  push_cast at h
  obtain ⟨x, b, y, e, _⟩ := q_seed_of_sum h (by omega)
  exact ⟨x, b, y, e⟩

end Polygonal345

namespace Polygonal345

/-- The first coordinate is signed so as to have residue 1. -/
def Sol (n : ℕ) (x b y : ℤ) : Prop := Q x b y = 6 * (n : ℤ) + 1 ∧ x % 3 = 1

variable {n : ℕ} {x b y : ℤ}

lemma sol_exists (n : ℕ) : ∃ x b y : ℤ, Sol n x b y := by
  obtain ⟨x, b, y, h⟩ := q_seed n
  have hx := (parity h).2
  by_cases h₁ : x % 3 = 1
  · exact ⟨x, b, y, h, h₁⟩
  · exact ⟨-x, b, y, by simpa [Q] using h, by omega⟩

lemma Sol.negB (h : Sol n x b y) : Sol n x (-b) y := by simpa [Sol, Q] using h

lemma Sol.negY (h : Sol n x b y) : Sol n x b (-y) := by simpa [Sol, Q] using h

lemma Sol.upper (h : Sol n x b y) (hn : ¬ Rep n) : 3 * b + 1 < x := by
  by_contra! hc
  have hx := h.2
  have hq : Q (-x) b y = 6 * (n : ℤ) + 1 := by simpa [Q] using h.1
  exact hn (rep_signed hq (by omega) (by omega))

lemma Sol.bounds (h : Sol n x b y) (hn : ¬ Rep n) :
    3 * b + 1 < x ∧ -3 * b + 1 < x ∧ 0 < x := by
  have := h.upper hn
  have := h.negB.upper hn
  omega

lemma Sol.byThree (h : Sol n x b y) (ht : (b + y) % 3 = 0) :
    Sol n x ((b + y) / 3 + y) ((b + y) / 3 - b) := by
  refine ⟨?_, h.2⟩
  generalize ht' : (b + y) / 3 = t
  have he : b = 3 * t - y := by omega
  rw [← h.1, he]
  unfold Q
  ring

lemma Sol.rot (h : Sol n x b y) (ht : (x + b + y) % 3 = 0) :
    Sol n (2 * y - b) (x - 2 * ((x + b + y) / 3)) ((x + b + y) / 3) := by
  refine ⟨?_, by have := h.2; omega⟩
  generalize ht' : (x + b + y) / 3 = t
  have he : x = 3 * t - b - y := by omega
  rw [← h.1, he]
  unfold Q
  ring

lemma Sol.rot_bound (h : Sol n x b y) (hn : ¬ Rep n) (ht : (x + b + y) % 3 = 0) :
    x + 1 < 4 * y + b ∧ 0 < y := by
  have := (h.rot ht).upper hn
  have := h.bounds hn
  omega

/-- A closed collection of bad triples must contain a binary move.
If it did not, both signs of the other move could be iterated. Subtracting
their middle coordinates gives the divisibility step. -/
lemma binary_available (n : ℕ) (hn : ¬ Rep n) :
    ∃ x b y : ℤ, Sol n x b y ∧ (b + y) % 3 = 0 := by
  by_contra! h
  have hu : ∀ x b y : ℤ, Sol n x b y → b % 3 = 0 ∧ y % 3 ≠ 0 := by
    intro x b y hs
    have h₁ := h x b y hs
    have h₂ := h x b (-y) hs.negY
    have hx := hs.2
    have hy : y % 3 ≠ 0 := by
      intro hy
      by_cases hb : b % 3 = 1
      · have hp := (hs.negB.rot_bound hn (by omega)).2
        have hm := (hs.negB.negY.rot_bound hn (by omega)).2
        omega
      · have hp := (hs.rot_bound hn (by omega)).2
        have hm := (hs.negY.rot_bound hn (by omega)).2
        omega
    refine ⟨?_, hy⟩
    rcases show y % 3 = 1 ∨ y % 3 = 2 by omega with h₃ | h₃ <;> omega
  have hd (k : ℕ) : ∀ x b y : ℤ, Sol n x b y → (3 : ℤ) ^ k ∣ b := by
    induction k with
    | zero => intro x b y _; simp
    | succ k ih =>
      have step (x b y : ℤ) (hs : Sol n x b y) (hy : y % 3 = 2) :
          (3 : ℤ) ^ (k + 1) ∣ x - 2 * y - 2 * b := by
        have hb := (hu _ _ _ hs).1
        have hx := hs.2
        have ht : (x + b + y) % 3 = 0 := by omega
        obtain ⟨w, hw⟩ := ih _ _ _ (hs.rot ht)
        exact ⟨w, by rw [pow_succ', mul_assoc]; omega⟩
      have pair (x b y : ℤ) (hs : Sol n x b y) (hy : y % 3 = 2) :
          (3 : ℤ) ^ (k + 1) ∣ b := by
        have h4 : (3 : ℤ) ^ (k + 1) ∣ 4 * b := by
          convert dvd_sub (step _ _ _ hs.negB hy) (step _ _ _ hs hy) using 1
          ring
        have hc : IsCoprime (3 : ℤ) 4 := ⟨-1, 1, by decide⟩
        exact hc.pow_left.dvd_of_dvd_mul_left h4
      intro x b y hs
      have hy := (hu _ _ _ hs).2
      by_cases ht : y % 3 = 2
      · exact pair _ _ _ hs ht
      · exact pair _ _ _ hs.negY (by omega)
  have hz (x b y : ℤ) (hs : Sol n x b y) : b = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hd b.natAbs x b y hs)
    rw [Int.natAbs_pow]
    exact Nat.lt_pow_self (by decide)
  obtain ⟨x, b, y, hs⟩ := sol_exists n
  have hb := hz _ _ _ hs
  have hx := hs.2
  have hy := (hu _ _ _ hs).2
  have hp := (parity hs.1).1
  rcases show y % 3 = 1 ∨ y % 3 = 2 by omega with hy | hy
  · have := hz _ _ _ (hs.negY.rot (by omega))
    omega
  · have := hz _ _ _ (hs.rot (by omega))
    omega

end Polygonal345
