import Conjectures.Oeis.A240088.Reduction
import Conjectures.Oeis.A240088.Cone

-- SPDX-License-Identifier: Apache-2.0

namespace Polygonal345

/-- A multiplier for which an integral similarity reverses the first axis
in the sense that the coefficient of x is strictly negative. -/
def Multiplier (d : ℕ) : Prop := ∃ r s u v : ℤ,
  r ^ 2 + 2 * s ^ 2 + 3 * u ^ 2 + 6 * v ^ 2 = d ∧ 2 * (r ^ 2 + 2 * s ^ 2) < d

def first (r s u v x b y : ℤ) : ℤ :=
  (r ^ 2 + 2 * s ^ 2 - 3 * u ^ 2 - 6 * v ^ 2) * x +
    (12 * s * v - 6 * r * u) * b + (12 * s * u + 12 * r * v) * y

/- Conjugation by a quaternion of squared norm d, written in coordinates. -/
set_option maxHeartbeats 2000000 in
lemma similarity (r s u v x b y : ℤ) :
    Q (first r s u v x b y)
      ((4 * s * v + 2 * r * u) * x + (r ^ 2 - 2 * s ^ 2 + 6 * v ^ 2 - 3 * u ^ 2) * b +
       (12 * v * u - 4 * r * s) * y)
      ((2 * s * u - 2 * r * v) * x + (6 * v * u + 2 * r * s) * b +
       (r ^ 2 - 2 * s ^ 2 - 6 * v ^ 2 + 3 * u ^ 2) * y) =
    (r ^ 2 + 2 * s ^ 2 + 3 * u ^ 2 + 6 * v ^ 2) ^ 2 * Q x b y := by
  unfold Q first
  ring

lemma similar_pos {n : ℕ} (hn : ¬ Rep n) {r s u v d x b y : ℤ}
    (hd : r ^ 2 + 2 * s ^ 2 + 3 * u ^ 2 + 6 * v ^ 2 = d)
    (hq : d ^ 2 * Q x b y = 6 * (n : ℤ) + 1) (hc : (d * x) % 3 = 1) :
    0 < first r s u v x b y := by
  have e := similarity r s u v x b y
  rw [hd, hq] at e
  have hmod : (first r s u v x b y) % 3 = 1 := by
    have h : first r s u v x b y = d * x + 3 *
        ((-2 * u ^ 2 - 4 * v ^ 2) * x + (4 * s * v - 2 * r * u) * b +
          (4 * s * u + 4 * r * v) * y) := by
      rw [← hd]
      unfold first
      ring
    omega
  exact (Sol.bounds ⟨e, hmod⟩ hn).2.2

lemma rep_similar {n : ℕ} {d x b y : ℤ} (hd : 0 < d)
    (hq : d ^ 2 * Q x b y = 6 * (n : ℤ) + 1) (hc : (d * x) % 3 = 1)
    {r s u v : ℤ} (he : r ^ 2 + 2 * s ^ 2 + 3 * u ^ 2 + 6 * v ^ 2 = d)
    (hl : 2 * (r ^ 2 + 2 * s ^ 2) < d) : Rep n := by
  by_contra hn
  have h₀ : Sol n (d * x) (d * b) (d * y) := by
    refine ⟨?_, hc⟩
    rw [← hq]
    unfold Q
    ring
  have hx := pos_of_mul_pos_right (h₀.bounds hn).2.2 hd.le
  have h₁ := similar_pos hn he hq hc
  have hq' : d ^ 2 * Q x (-b) (-y) = 6 * (n : ℤ) + 1 := by simpa [Q] using hq
  have h₂ := similar_pos hn he hq' hc
  have he' : r ^ 2 + 2 * s ^ 2 - 3 * u ^ 2 - 6 * v ^ 2 < 0 := by omega
  unfold first at h₁ h₂
  linarith only [h₁, h₂, mul_neg_of_neg_of_pos he' hx]

lemma cofactor {d n : ℕ} (h : d ^ 2 ∣ 6 * n + 1) :
    ∃ m : ℕ, 6 * n + 1 = d ^ 2 * (6 * m + 1) ∧ d % 2 = 1 ∧ d % 3 ≠ 0 := by
  obtain ⟨c, hc⟩ := h
  have ht : ((d % 6) ^ 2 * (c % 6)) % 6 = 1 := by
    have hdc : (d ^ 2 * c) % 6 = 1 := by omega
    rw [Nat.mul_mod, Nat.pow_mod] at hdc
    rwa [Nat.mod_mul_mod] at hdc
  have h : c % 6 = 1 ∧ d % 2 = 1 ∧ d % 3 ≠ 0 := by
    have hb : d % 6 < 6 := Nat.mod_lt _ (by decide)
    interval_cases ha : d % 6 <;> norm_num [ha] at ht <;> omega
  exact ⟨c / 6, by rw [hc, show 6 * (c / 6) + 1 = c by omega], h.2⟩

theorem rep_multiplier {d n : ℕ} (hd : 0 < d) (h : d ^ 2 ∣ 6 * n + 1)
    (hm : Multiplier d) : Rep n := by
  obtain ⟨m, he, _⟩ := cofactor h
  obtain ⟨x, b, y, h₀⟩ := q_seed m
  obtain ⟨r, s, u, v, h₁, h₂⟩ := hm
  have hq : (d : ℤ) ^ 2 * Q x b y = 6 * (n : ℤ) + 1 := by
    rw [h₀]
    exact_mod_cast he.symm
  have hx : Q ((d : ℤ) * x) (d * b) (d * y) = 6 * (n : ℤ) + 1 := by
    rw [← hq]
    unfold Q
    ring
  have hmod := (parity hx).2
  by_cases hc : ((d : ℤ) * x) % 3 = 1
  · exact rep_similar (by omega) hq hc h₁ h₂
  · have hq' : (d : ℤ) ^ 2 * Q (-x) b y = 6 * (n : ℤ) + 1 := by simpa [Q] using hq
    exact rep_similar (by omega) hq' (by rw [mul_neg]; omega) h₁ h₂

end Polygonal345

namespace Polygonal345

lemma small_first_aux {m : ℕ} (hm : m % 2 = 1) (h3 : m % 3 = 1)
    {r s t : ℤ} (he : r ^ 2 + s ^ 2 + 2 * t ^ 2 = m)
    (hr : r ^ 2 % 3 = 1) (hs : s ^ 2 % 3 = 1) (hle : r ^ 2 ≤ s ^ 2) :
    ∃ x b y : ℤ, Q x b y = m ∧ 2 * x ^ 2 + 5 ≤ m := by
  have ht := sq_nonneg t
  obtain ⟨b, y, hb⟩ := binary_change (v := s) (r := t) (by omega)
  refine ⟨r, b, y, by unfold Q; linarith, ?_⟩
  have ht' : 0 < t ^ 2 := by omega
  have hlt : r ^ 2 < s ^ 2 := by omega
  omega

lemma small_first {m : ℕ} (hm : m % 2 = 1) (h1 : 1 < m) (h3 : m % 3 = 1) :
    ∃ x b y : ℤ, Q x b y = m ∧ 2 * x ^ 2 + 5 ≤ m := by
  obtain ⟨r, s, t, he, hr, hs⟩ := unit_seed hm h1 h3
  rcases le_total (r ^ 2) (s ^ 2) with hl | hl
  · exact small_first_aux hm h3 he hr hs hl
  · exact small_first_aux hm h3 (r := s) (s := r) (t := t) (by linarith) hs hr hl

lemma sum_two_even {d : ℕ} (hd : d % 4 = 1) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + 2 * c ^ 2 = 2 * d ∧ a % 2 = 0 ∧
        b % 2 = 0 ∧ 0 < c ^ 2 := by
  have hs : ¬ ∃ k m : ℕ, d = 4 ^ k * (8 * m + 7) := by
    rintro ⟨k, m, he⟩
    cases k with
    | zero => simp only [pow_zero, one_mul] at he; omega
    | succ k => rw [pow_succ', mul_assoc] at he; omega
  obtain ⟨u, v, w, e⟩ :=
    (Conjectures.Goldbach.Lagrange1770FourSquaresAndLegendreThreeSquares.2 d).2 hs
  obtain ⟨a, b, c, h, hc⟩ : ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = d ∧ c % 2 = 1 := by
    have h : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 + (w : ℤ) ^ 2 = d := by exact_mod_cast e
    have := sq_mod_two u
    have := sq_mod_two v
    have := sq_mod_two w
    rcases show (w : ℤ) % 2 = 1 ∨ (v : ℤ) % 2 = 1 ∨ (u : ℤ) % 2 = 1 by omega with hp | hp | hp
    · exact ⟨u, v, w, h, hp⟩
    · exact ⟨u, w, v, by linarith, hp⟩
    · exact ⟨v, w, u, by linarith, hp⟩
  have := sq_mod_two a
  have := sq_mod_two b
  have := sq_mod_two c
  exact ⟨a + b, a - b, c, by linarith, by omega, by omega, sq_pos_of_ne_zero (by omega)⟩

lemma even_multiplier {d : ℕ} (h3 : d % 3 = 2)
    {r s t : ℤ} (he : r ^ 2 + s ^ 2 + 2 * t ^ 2 = 2 * d)
    (hr : r ^ 2 % 3 = 1) (ht : 0 < t ^ 2) (hp : r % 2 = 0)
    (hl : r ^ 2 ≤ s ^ 2) : Multiplier d := by
  obtain ⟨b, y, hb⟩ := binary_change (v := s) (r := t) (by omega)
  have := sq_mod_two b
  have := sq_mod_two r
  obtain ⟨z, hz⟩ : ∃ z : ℤ, r = 2 * z := ⟨r / 2, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w : ℤ, b = 2 * w := ⟨b / 2, by omega⟩
  rw [hz] at he hl
  rw [hw] at hb
  exact ⟨0, z, y, w, by linarith, by linarith⟩

lemma multiplier_one_four {d : ℕ} (h4 : d % 4 = 1) (h3 : d % 3 = 2) : Multiplier d := by
  obtain ⟨a, b, c, he, ha, hb, hc⟩ := sum_two_even h4
  obtain ⟨r, v, e, hr, hp, hv⟩ : ∃ r v : ℤ,
      r ^ 2 + v ^ 2 + 2 * c ^ 2 = 2 * d ∧ r ^ 2 % 3 = 1 ∧ r % 2 = 0 ∧ v % 2 = 0 := by
    by_cases h : a ^ 2 % 3 = 1
    · exact ⟨a, b, he, h, ha, hb⟩
    · refine ⟨b, a, by linarith, ?_, hb, ha⟩
      have h₁ := sq_mod_three a
      have h₂ := sq_mod_three b
      have h₃ := sq_mod_three c
      split at h₁ <;> split at h₂ <;> split at h₃ <;> omega
  obtain ⟨s, t, est, hst⟩ := primitive_binary v c (by linarith [sq_nonneg v])
  have hq : r ^ 2 + s ^ 2 + 2 * t ^ 2 = 2 * d := by linarith
  obtain ⟨hs, ht⟩ : s ^ 2 % 3 = 1 ∧ 0 < t ^ 2 := by
    have hs := sq_mod_three s
    have ht := sq_mod_three t
    have := sq_nonneg t
    split at hs <;> split at ht <;> omega
  have hs' : s % 2 = 0 := by
    have := sq_mod_two v
    have := sq_mod_two s
    omega
  rcases le_total (r ^ 2) (s ^ 2) with hl | hl
  · exact even_multiplier h3 hq hr ht hp hl
  · exact even_multiplier (r := s) (s := r) (t := t) h3 (by linarith) hs ht hs' hl

theorem multiplier_exists (d : ℕ) (hd : 1 < d) (ho : d % 2 = 1) (h3 : d % 3 ≠ 0) :
    Multiplier d := by
  by_cases h : d % 3 = 1
  · obtain ⟨x, b, y, he, hl⟩ := small_first ho hd h
    exact ⟨x, 0, b, y, by simpa [Q] using he, by norm_num; omega⟩
  by_cases h4 : d % 4 = 1
  · exact multiplier_one_four h4 (by omega)
  by_cases h11 : d = 11
  · rw [h11]
    exact ⟨0, 1, 1, 1, by decide, by decide⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, d = 9 + 2 * m := ⟨(d - 9) / 2, by omega⟩
  obtain ⟨x, b, y, he, hl⟩ := small_first (m := m) (by omega) (by omega) (by omega)
  have hdm : (d : ℤ) = 9 + 2 * m := by exact_mod_cast hm
  unfold Q at he
  exact ⟨3, x, 2 * y, b, by linarith, by linarith⟩

theorem rep_factor {n d : ℕ} (hd : 1 < d) (h : d ^ 2 ∣ 6 * n + 1) : Rep n := by
  obtain ⟨m, _, ho, h3⟩ := cofactor h
  exact rep_multiplier (by omega) h (multiplier_exists d hd ho h3)

end Polygonal345
