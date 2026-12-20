import Conjectures.Oeis.A240088.Reduction

-- SPDX-License-Identifier: Apache-2.0

namespace Polygonal345

variable {n : ℕ} {x b y : ℤ}

lemma cast_test {p : ℕ} (z : ℤ) (r : ℕ) (hr : r < p) :
    (z : ZMod p) = r ↔ z % (p : ℤ) = r := by
  rw [← Int.cast_natCast r, ZMod.intCast_eq_intCast_iff_dvd_sub, ← Int.modEq_iff_dvd]
  unfold Int.ModEq
  rw [Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ r) (by omega : (r : ℤ) < p)]

lemma Sol.noFive (h : Sol n x b y) (hn : ¬ Rep n) : (x + 2 * b - y) % 5 ≠ 0 := by
  intro he
  obtain ⟨t, ht⟩ : ∃ t : ℤ, y = x + 2 * b - 5 * t :=
    ⟨(x + 2 * b - y) / 5, by omega⟩
  have hx := h.2
  have h' : Sol n (-2 * x - 3 * b + 6 * t) (-x - 2 * b + 6 * t) (-b + t) := by
    refine ⟨?_, by omega⟩
    rw [← h.1, ht]
    unfold Q
    ring
  have := h.bounds hn
  have := h'.bounds hn
  omega

lemma Sol.noFiveAxis (h : Sol n x b y) (hn : ¬ Rep n) (hy : 0 ≤ y) :
    (x + 2 * y) % 5 ≠ 0 := by
  intro he
  obtain ⟨t, ht⟩ : ∃ t : ℤ, x = 5 * t - 2 * y := ⟨(x + 2 * y) / 5, by omega⟩
  have hx := h.2
  have h' : Sol n (-t - 2 * y) b (2 * t - y) := by
    refine ⟨?_, by omega⟩
    rw [← h.1, ht]
    unfold Q
    ring
  have := h.bounds hn
  have := h'.bounds hn
  omega

lemma tableFive : ∀ a c z : ZMod 5,
    a ^ 2 + 3 * c ^ 2 + 6 * z ^ 2 ≠ 1 → a ^ 2 + 3 * c ^ 2 + 6 * z ^ 2 ≠ 4 →
    a + 2 * c - z ≠ 0 → a + 2 * c - -z ≠ 0 →
    a + 2 * -c - z ≠ 0 → a + 2 * -c - -z ≠ 0 →
    (a = 0 ∧ z = 0) ∨ (c = 0 ∧ z ≠ 0) := by decide +kernel

lemma Sol.five (h : Sol n x b y) (hn : ¬ Rep n)
    (h₁ : n % 5 ≠ 0) (h₄ : n % 5 ≠ 3) : b % 5 = 0 ∧ y % 5 ≠ 0 := by
  have hm (v w : ℤ) (hs : Sol n x v w) : (x : ZMod 5) + 2 * v - w ≠ 0 := by
    have hc : ((x + 2 * v - w : ℤ) : ZMod 5) ≠ 0 := by
      simpa using (mt (cast_test (p := 5) (x + 2 * v - w) 0 (by decide)).mp (by
        norm_num
        exact mt Int.emod_eq_zero_of_dvd (hs.noFive hn)))
    push_cast at hc
    exact hc
  have hq := h.1
  have he : (x : ZMod 5) ^ 2 + 3 * (b : ZMod 5) ^ 2 + 6 * (y : ZMod 5) ^ 2 =
      ((6 * (n : ℤ) + 1 : ℤ) : ZMod 5) := by
    rw [← hq]
    unfold Q
    push_cast
    rfl
  have h₁' : ((6 * (n : ℤ) + 1 : ℤ) : ZMod 5) ≠ (1 : ℕ) :=
    mt (cast_test _ _ (by decide)).mp (by norm_num; omega)
  have h₄' : ((6 * (n : ℤ) + 1 : ℤ) : ZMod 5) ≠ (4 : ℕ) :=
    mt (cast_test _ _ (by decide)).mp (by norm_num; omega)
  simp only [Nat.cast_one, Nat.cast_ofNat] at h₁' h₄'
  have ht := tableFive x b y (he ▸ h₁') (he ▸ h₄') (hm _ _ h)
    (by simpa using hm _ _ h.negY) (by simpa using hm _ _ h.negB)
    (by simpa using hm _ _ h.negB.negY)
  have hc (a : ℤ) : (a : ZMod 5) = 0 ↔ a % 5 = 0 := by
    simpa using cast_test (p := 5) a 0 (by decide)
  simp only [hc] at ht
  rcases ht with ⟨hx, hy⟩ | t
  · rcases le_total 0 y with hp | hp
    · have := h.noFiveAxis hn hp
      omega
    · have := h.negY.noFiveAxis hn (by omega)
      omega
  · exact ⟨t.1, mt (hc y).mpr t.2⟩

/-- Whenever 6n+1 has residue 0, 2 or 3 modulo five. -/
theorem rep_five (n : ℕ) (h₁ : n % 5 ≠ 0) (h₄ : n % 5 ≠ 3) : Rep n := by
  by_contra hn
  obtain ⟨x, b, y, h, ht⟩ := binary_available n hn
  obtain ⟨hb, hy⟩ := h.five hn h₁ h₄
  have := ((h.byThree ht).five hn h₁ h₄).1
  omega

end Polygonal345

namespace Polygonal345

variable {n : ℕ} {x b y : ℤ}

lemma Sol.signs (h : Sol n x b y) (hn : ¬ Rep n) (hb : b % 3 = 1) (hy : y % 3 = 1) :
    0 < b ∧ 0 < y := by
  have hx := h.2
  have := h.rot_bound hn (by omega)
  have := (h.negY.byThree (by omega)).bounds hn
  omega

lemma binary_pair (n : ℕ) (hn : ¬ Rep n) :
    ∃ x b y : ℤ, Sol n x b y ∧ 0 ≤ b ∧ 0 ≤ y ∧ (b - y) % 3 = 0 := by
  obtain ⟨x, b, y, h, ht⟩ := binary_available n hn
  rcases show b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 by omega with h₀ | h₁ | h₂
  · refine ⟨x, |b|, |y|, ?_, abs_nonneg _, abs_nonneg _, ?_⟩
    · simpa [Sol, Q] using h
    · rcases le_total 0 b with hb | hb <;> rcases le_total 0 y with hy | hy <;>
        simp only [abs_of_nonneg, abs_of_nonpos, hb, hy] <;> omega
  · obtain ⟨hb, hy⟩ := h.negY.signs hn h₁ (by omega)
    exact ⟨x, b, -y, h.negY, hb.le, hy.le, by omega⟩
  · obtain ⟨hb, hy⟩ := h.negB.signs hn (by omega) (by omega)
    exact ⟨x, -b, y, h.negB, hb.le, hy.le, by omega⟩

lemma Sol.seven₁ (h : Sol n x b y) (hn : ¬ Rep n) : (x + 2 * b) % 7 ≠ 0 := by
  intro he
  obtain ⟨t, ht⟩ : ∃ t : ℤ, x = 7 * t - 2 * b := ⟨(x + 2 * b) / 7, by omega⟩
  have hx := h.2
  have h' : Sol n (t - 2 * b) (4 * t - b) y := by
    refine ⟨?_, by omega⟩
    rw [← h.1, ht]
    unfold Q
    ring
  have := h.bounds hn
  have := h'.upper hn
  omega

lemma Sol.seven₂ (h : Sol n x b y) (hn : ¬ Rep n) (hy : 0 ≤ y) :
    (x + y) % 7 ≠ 0 := by
  intro he
  obtain ⟨t, ht⟩ : ∃ t : ℤ, x = 7 * t - y := ⟨(x + y) / 7, by omega⟩
  have hx := h.2
  have h' : Sol n (-5 * t - y) b (2 * t - y) := by
    refine ⟨?_, by omega⟩
    rw [← h.1, ht]
    unfold Q
    ring
  have := h.bounds hn
  have := h'.bounds hn
  omega

lemma Sol.seven₃ (h : Sol n x b y) (hn : ¬ Rep n) (hy : 0 ≤ y) :
    (x + 3 * b + 2 * y) % 7 ≠ 0 := by
  intro he
  obtain ⟨t, ht⟩ : ∃ t : ℤ, x = 7 * t - 3 * b - 2 * y :=
    ⟨(x + 3 * b + 2 * y) / 7, by omega⟩
  have hx := h.2
  have h' : Sol n (4 * t - 3 * b - 2 * y) (3 * t - b) (t - y) := by
    refine ⟨?_, by omega⟩
    rw [← h.1, ht]
    unfold Q
    ring
  have := h.bounds hn
  have := h'.upper hn
  omega

abbrev Pass7 (a c z : ZMod 7) : Prop :=
  a + 2 * c ≠ 0 ∧ a + 2 * -c ≠ 0 ∧ a + z ≠ 0 ∧
  a + 3 * c + 2 * z ≠ 0 ∧ a + 3 * -c + 2 * z ≠ 0

lemma Sol.pass7 (h : Sol n x b y) (hn : ¬ Rep n) (hy : 0 ≤ y) :
    Pass7 x b y := by
  have nz (u : ℤ) (hu : u % 7 ≠ 0) : (u : ZMod 7) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
    exact hu
  exact ⟨by simpa using nz _ (h.seven₁ hn), by simpa using nz _ (h.negB.seven₁ hn),
    by simpa using nz _ (h.seven₂ hn hy), by simpa using nz _ (h.seven₃ hn hy),
    by simpa using nz _ (h.negB.seven₃ hn hy)⟩

lemma tableSeven : ∀ a b y : ZMod 7, Pass7 a b y →
    Pass7 (3 * a) (b - 4 * y) (y + 2 * b) →
    let q := a ^ 2 + 3 * b ^ 2 + 6 * y ^ 2
    q = 1 ∨ q = 2 ∨ q = 4 := by decide +kernel

lemma pass7_triple : ∀ a b y : ZMod 7, Pass7 a b y → Pass7 (3 * a) (3 * b) (3 * y) := by
  decide +kernel

theorem rep_seven (n : ℕ) (h₇ : n % 7 ≠ 0 ∧ n % 7 ≠ 6 ∧ n % 7 ≠ 4) : Rep n := by
  by_contra hn
  obtain ⟨x, b, y, h, hb, hy, ht⟩ := binary_pair n hn
  let c := (b + -y) / 3 + -y
  let z := -((b + -y) / 3 - b)
  have hc : 3 * c = b - 4 * y := by unfold c; omega
  have hz : 3 * z = y + 2 * b := by unfold z; omega
  have h' : Sol n x c z := (h.negY.byThree (by omega)).negY
  have h₁ := pass7_triple _ _ _ (h'.pass7 hn (by omega))
  have hc' : (3 : ZMod 7) * c = (b : ZMod 7) - 4 * y := by
    simpa using congrArg (fun v : ℤ => (v : ZMod 7)) hc
  have hz' : (3 : ZMod 7) * z = (y : ZMod 7) + 2 * b := by
    simpa using congrArg (fun v : ℤ => (v : ZMod 7)) hz
  rw [hc', hz'] at h₁
  have h₂ := tableSeven x b y (h.pass7 hn hy) h₁
  have h₃ : ((6 * (n : ℤ) + 1 : ℤ) : ZMod 7) = (x : ZMod 7) ^ 2 +
      3 * (b : ZMod 7) ^ 2 + 6 * (y : ZMod 7) ^ 2 := by
    rw [← h.1]
    unfold Q
    push_cast
    rfl
  have hh (a : ℕ) (ha : a < 7) (he : ((6 * (n : ℤ) + 1 : ℤ) : ZMod 7) = a) :
      (6 * (n : ℤ) + 1) % 7 = a := (cast_test _ _ ha).mp he
  dsimp only at h₂
  rw [← h₃] at h₂
  rcases h₂ with h₂ | h₂ | h₂
  · have := hh 1 (by decide) (by simpa only [Nat.cast_one] using h₂)
    omega
  · have := hh 2 (by decide) (by simpa only [Nat.cast_ofNat] using h₂)
    omega
  · have := hh 4 (by decide) (by simpa only [Nat.cast_ofNat] using h₂)
    omega

end Polygonal345

namespace Polygonal345

/-- Dividing out a common factor 3 and restoring its square by the
norm of 1 ± 2√(-2) avoids simultaneous divisibility by 3. -/
lemma primitive_binary (v r : ℤ) (h : 0 < v ^ 2 + 2 * r ^ 2) :
    ∃ a b : ℤ, a ^ 2 + 2 * b ^ 2 = v ^ 2 + 2 * r ^ 2 ∧ (a % 3 ≠ 0 ∨ b % 3 ≠ 0) := by
  by_cases hv : v % 3 = 0
  · by_cases hr : r % 3 = 0
    · obtain ⟨x, hx⟩ : ∃ x : ℤ, v = 3 * x := ⟨v / 3, by omega⟩
      obtain ⟨y, hy⟩ : ∃ y : ℤ, r = 3 * y := ⟨r / 3, by omega⟩
      have he : v ^ 2 + 2 * r ^ 2 = 9 * (x ^ 2 + 2 * y ^ 2) := by rw [hx, hy]; ring
      obtain ⟨a, b, hq, hab⟩ := primitive_binary x y (by omega)
      by_cases hs : (a + 4 * b) % 3 = 0
      · exact ⟨a - 4 * b, b + 2 * a, by rw [he, ← hq]; ring, Or.inl (by omega)⟩
      · exact ⟨a + 4 * b, b - 2 * a, by rw [he, ← hq]; ring, Or.inl hs⟩
    · exact ⟨v, r, rfl, Or.inr hr⟩
  · exact ⟨v, r, rfl, Or.inl hv⟩
termination_by (v ^ 2 + 2 * r ^ 2).toNat
decreasing_by omega

lemma axial_or_mixed {m : ℕ} (hm : m % 2 = 1) (h1 : 1 < m) :
    ∃ r s t : ℤ, r ^ 2 + s ^ 2 + 2 * t ^ 2 = m ∧ 0 < r ^ 2 ∧ 0 < s ^ 2 + 2 * t ^ 2 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hu : ∃ u : ℕ, m = u ^ 2
    · obtain ⟨u, hu⟩ := hu
      have ho : u % 2 = 1 := by
        have hsq := sq_mod_two u
        zify at hu
        omega
      have hl : 1 < u := by
        by_contra! h
        interval_cases u <;> simp_all
      have hlt : u < m := by nlinarith
      obtain ⟨x, y, z, he, hx, hy⟩ := ih u hlt ho hl
      have hn : 2 * x ^ 2 - (u : ℤ) ≠ 0 := by omega
      refine ⟨2 * x ^ 2 - u, 2 * x * y, 2 * x * z, ?_, sq_pos_of_ne_zero hn, ?_⟩
      · rw [hu, Nat.cast_pow, ← he]
        ring
      · nlinarith [mul_pos hx hy]
    · obtain ⟨a, b, c, e⟩ := odd_seed m hm
      have nonsquare (w : ℤ) : (m : ℤ) ≠ w ^ 2 := by
        intro h
        exact hu ⟨w.natAbs, by exact_mod_cast (h.trans (Int.natAbs_sq w).symm)⟩
      by_cases ha : a ^ 2 = 0
      · refine ⟨b, a, c, by linarith, ?_, ?_⟩
        · have := sq_nonneg b
          omega
        · have := nonsquare b
          have := sq_nonneg c
          omega
      · refine ⟨a, b, c, e, lt_of_le_of_ne (sq_nonneg a) (Ne.symm ha), ?_⟩
        have := nonsquare a
        have := sq_nonneg b
        have := sq_nonneg c
        omega

lemma unit_seed {m : ℕ} (hm : m % 2 = 1) (h1 : 1 < m) (h3 : m % 3 = 1) :
    ∃ r s t : ℤ, r ^ 2 + s ^ 2 + 2 * t ^ 2 = m ∧ r ^ 2 % 3 = 1 ∧ s ^ 2 % 3 = 1 := by
  obtain ⟨u, v, w, he, hu, hv⟩ := axial_or_mixed hm h1
  obtain ⟨x, z, hx, hz, hw⟩ : ∃ x z : ℤ,
      x ^ 2 + (z ^ 2 + 2 * w ^ 2) = m ∧ x ^ 2 % 3 = 1 ∧ 0 < z ^ 2 + 2 * w ^ 2 := by
    have hm₁ := sq_mod_three u
    have hm₂ := sq_mod_three v
    have hm₃ := sq_mod_three w
    by_cases h : u ^ 2 % 3 = 1
    · exact ⟨u, v, by linarith, h, hv⟩
    · refine ⟨v, u, by linarith, ?_, by linarith [sq_nonneg w]⟩
      split at hm₁ <;> split at hm₂ <;> split at hm₃ <;> omega
  obtain ⟨s, t, est, hst⟩ := primitive_binary z w hw
  refine ⟨x, s, t, by linarith, hz, ?_⟩
  have hs := sq_mod_three s
  have ht := sq_mod_three t
  split at hs <;> split at ht <;> omega

lemma rep_of_small_square {n m : ℕ} {r s t : ℤ} (he : r ^ 2 + s ^ 2 + 2 * t ^ 2 = m)
    (h3 : m % 3 = 1) (hr : r ^ 2 % 3 = 1) (hle : r ^ 2 ≤ s ^ 2)
    (hm : 6 * n + 1 = m ^ 2) : Rep n := by
  have hq : (2 * r * s) ^ 2 + 2 * (2 * r * t) ^ 2 + (2 * r ^ 2 - m) ^ 2 =
      6 * (n : ℤ) + 1 := by
    have hsq : 6 * (n : ℤ) + 1 = (m : ℤ) ^ 2 := by exact_mod_cast hm
    rw [hsq, ← he]
    ring
  have hx : (2 * r ^ 2 - m) % 3 = 1 := by omega
  have hx' := sq_mod_three (2 * r ^ 2 - m)
  obtain ⟨b, y, hby⟩ := binary_change (v := 2 * r * s) (r := 2 * r * t) (by
    split at hx' <;> omega)
  have hz : 2 * r ^ 2 - (m : ℤ) ≤ 0 := by linarith [sq_nonneg t]
  exact rep_of_q (x := 2 * r ^ 2 - m) (b := b) (y := y)
    (by unfold Q; linarith) (Or.inl (by rw [abs_of_nonpos hz]; omega))

theorem rep_square {n m : ℕ} (hm : 6 * n + 1 = m ^ 2) : Rep n := by
  have ho : m % 2 = 1 := by
    have h := sq_mod_two m
    zify at hm
    omega
  by_cases h : m ≤ 1
  · interval_cases m
    · simp at hm
    · have hn : n = 0 := by norm_num at hm; omega
      exact ⟨0, 0, 0, by rw [hn]; rfl⟩
  by_cases h3 : m % 3 = 1
  · obtain ⟨r, s, t, e, hr, hs⟩ := unit_seed ho (by omega) h3
    rcases le_total (r ^ 2) (s ^ 2) with hle | hle
    · exact rep_of_small_square e h3 hr hle hm
    · exact rep_of_small_square (r := s) (s := r) (t := t) (by linarith) h3 hs hle hm
  · have hq : Q m 0 0 = 6 * (n : ℤ) + 1 := by
      simp only [Q, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      exact_mod_cast hm.symm
    have hmod := (parity hq).2
    exact rep_of_good hq (by omega) (by omega) (Or.inl (by omega))

end Polygonal345

namespace Polygonal345

structure Middle (n : ℕ) (x b y : ℤ) : Prop where
  sol : Sol n x b y
  pos : 0 < b
  left : 3 * b + 1 < x
  lower : x + 1 < 4 * y + b
  upper : 4 * y + 1 < x + b
  bmod : b % 3 = 1
  ymod : y % 3 = 1

variable {n : ℕ} {x b y : ℤ}

lemma mkMiddle (h : Sol n x b y) (hn : ¬ Rep n) (hb : b % 3 = 1) (hy : y % 3 = 1) :
    Middle n x b y := by
  have hx := h.2
  have h₁ := h.rot_bound hn (by omega)
  have h₂ := (h.negY.byThree (by omega)).bounds hn
  exact ⟨h, (h.signs hn hb hy).1, h.upper hn, h₁.1, by omega, hb, hy⟩

lemma middle_exists (n : ℕ) (hn : ¬ Rep n) : ∃ x b y : ℤ, Middle n x b y := by
  obtain ⟨x, b, y, hs, _, _, ht⟩ := binary_pair n hn
  have hx := hs.2
  have hq := hs.1
  unfold Q at hq
  have hp : 0 < b ^ 2 + 2 * y ^ 2 := by
    have hb := sq_nonneg b
    have hy := sq_nonneg y
    by_contra! h
    apply hn
    apply rep_square (m := x.natAbs)
    have e : 6 * (n : ℤ) + 1 = (x.natAbs : ℤ) ^ 2 := by rw [Int.natAbs_sq]; omega
    exact_mod_cast e
  have hm : (b ^ 2 + 2 * y ^ 2) % 3 = 0 := by
    have hb := sq_mod_three b
    have hy := sq_mod_three y
    split at hb <;> split at hy <;> omega
  obtain ⟨u, v, he, huv⟩ := primitive_binary b y hp
  have hr : Sol n x u v := ⟨by unfold Q; linarith, hx⟩
  obtain ⟨hu, hv⟩ : u % 3 ≠ 0 ∧ v % 3 ≠ 0 := by
    have hu := sq_mod_three u
    have hv := sq_mod_three v
    split at hu <;> split at hv <;> omega
  by_cases h₁ : u % 3 = 1
  · by_cases h₂ : v % 3 = 1
    · exact ⟨x, u, v, mkMiddle hr hn h₁ h₂⟩
    · exact ⟨x, u, -v, mkMiddle hr.negY hn h₁ (by omega)⟩
  · by_cases h₂ : v % 3 = 1
    · exact ⟨x, -u, v, mkMiddle hr.negB hn (by omega) h₂⟩
    · exact ⟨x, -u, -v, mkMiddle hr.negB.negY hn (by omega) (by omega)⟩

lemma Middle.edge (h : Middle n x b y) : ∃ c z : ℤ, Sol n x c z ∧
    3 * c = b - 4 * y ∧ 3 * z = y + 2 * b := by
  have hb := h.bmod
  have hy := h.ymod
  exact ⟨_, _, (h.sol.negY.byThree (by omega)).negY, by omega, by omega⟩

lemma Middle.other (h : Middle n x b y) : ∃ c z : ℤ, Sol n (2 * y - b) c z ∧
    3 * c = x - 2 * b - 2 * y ∧ 3 * z = x + b + y := by
  have hx := h.sol.2
  have hb := h.bmod
  have hy := h.ymod
  exact ⟨_, _, h.sol.rot (by omega), by omega, by omega⟩

end Polygonal345

namespace Polygonal345

variable {n : ℕ} {x b y : ℤ}

/-- The full circle at a fixed first coordinate cannot be too small. -/
theorem Sol.cap (h : Sol n x b y) (hn : ¬ Rep n) :
    x ^ 2 < 9 * (b ^ 2 + 2 * y ^ 2) := by
  have he := h.1
  unfold Q at he
  have hx := h.2
  have hp : 0 < b ^ 2 + 2 * y ^ 2 := by
    by_contra! h₀
    have := sq_nonneg b
    have := sq_nonneg y
    apply hn
    apply rep_square (m := x.natAbs)
    have e : 6 * (n : ℤ) + 1 = (x.natAbs : ℤ) ^ 2 := by rw [Int.natAbs_sq]; omega
    exact_mod_cast e
  obtain ⟨u, v, e, huv⟩ := primitive_binary b y hp
  have hs : Sol n x u v := ⟨by unfold Q; linarith, hx⟩
  have aux (a c : ℤ) (ht : Sol n x a c) (hm : (x + a + c) % 3 = 0) :
      x ^ 2 < 9 * (b ^ 2 + 2 * y ^ 2) := by
    have hb := (ht.rot_bound hn hm).1
    have hx₀ := (h.bounds hn).2.2
    have hq := ht.1
    unfold Q at hq
    have hl : x ^ 2 < (a + 4 * c) ^ 2 := by
      nlinarith only [hb, hx₀, sq_nonneg (x - (a + 4 * c))]
    linarith [sq_nonneg (2 * a - c)]
  rcases show (x + u + v) % 3 = 0 ∨ (x + -u + v) % 3 = 0 ∨
      (x + u + -v) % 3 = 0 ∨ (x + -u + -v) % 3 = 0 by
    rcases show u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 by omega with hu | hu | hu <;>
      rcases show v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 by omega with hv | hv | hv <;> omega
    with ht | ht | ht | ht
  · exact aux _ _ hs ht
  · exact aux _ _ hs.negB ht
  · exact aux _ _ hs.negY ht
  · exact aux _ _ hs.negB.negY ht

theorem rep_binary (n : ℕ) (h : ∃ x b : ℤ, x ^ 2 + 3 * b ^ 2 = 6 * (n : ℤ) + 1) :
    Rep n := by
  obtain ⟨x, b, hq⟩ := h
  have he : Q |x| |b| 0 = 6 * (n : ℤ) + 1 := by simpa [Q] using hq
  by_contra hn
  have h₀ := (parity he).2
  have h₁ : |x| % 3 ≠ 2 := fun h₁ => hn (rep_of_good he (abs_nonneg _) (abs_nonneg _) (Or.inl h₁))
  have hs : Sol n |x| |b| 0 := ⟨he, by omega⟩
  have hx := hs.upper hn
  nlinarith [hs.cap hn, abs_nonneg b, abs_nonneg x]

end Polygonal345

namespace Polygonal345

variable {n : ℕ} {x b y : ℤ}

lemma Sol.forward (h : Sol n x b y) (hn : ¬ Rep n) (hy : 0 < y) :
    ((b + y) % 3 = 0 ∧ b + 4 * y + 1 < x) ∨
    ((x + b + y) % 3 = 0 ∧ x + 1 < b + 4 * y) := by
  have hx := h.2
  by_cases hz : (b + y) % 3 = 0
  · have := (h.byThree hz).upper hn
    exact Or.inl ⟨hz, by omega⟩
  by_cases hu : (x + b + y) % 3 = 0
  · have := h.rot_bound hn hu
    exact Or.inr ⟨hu, by omega⟩
  have := h.negB.negY.rot_bound hn (by omega)
  omega

lemma Sol.between (h : Sol n x b y) (hn : ¬ Rep n)
    (hl : x ≤ b + 4 * y) (hr : 4 * y ≤ x + b) : Middle n x b y := by
  have hx := h.2
  have hb := h.bounds hn
  have h₁ := h.forward hn (by omega)
  have h₂ := h.negB.forward hn (by omega)
  rcases h₁ with h₁ | h₁
  · omega
  rcases h₂ with h₂ | h₂
  · apply mkMiddle h hn <;> omega
  · omega

lemma Middle.twice (h : Middle n x b y) (hn : ¬ Rep n) :
    ∃ a c z : ℤ, Sol n a c z ∧
      3 * a = x + 4 * b + 4 * y ∧ 9 * c = -4 * x - b + 8 * y ∧
      9 * z = 2 * x - 4 * b + 5 * y := by
  obtain ⟨u, v, hs, he, hf⟩ := h.other
  have := h.pos
  have := h.left
  have := h.lower
  have := h.upper
  rcases hs.forward hn (by omega) with h₀ | h₀
  · omega
  exact ⟨_, _, _, hs.rot h₀.1, by omega, by omega, by omega⟩

lemma Middle.back (h : Middle n x b y) (hn : ¬ Rep n) (hh : 3 * x ≤ 7 * b + 8 * y) :
    ∃ d e : ℤ, Middle n x d e ∧ 3 * d = 4 * y - b ∧ 3 * e = y + 2 * b := by
  obtain ⟨c, z, hs, he, hf⟩ := h.edge
  have := h.left
  exact ⟨-c, z, hs.negB.between hn (by omega) (by omega), by omega, hf⟩

lemma Middle.next (h : Middle n x b y) (hn : ¬ Rep n) (hh : x + 16 * y ≤ 29 * b) :
    ∃ a d e : ℤ, Middle n a d e ∧ 3 * a = x + 4 * b + 4 * y ∧
      9 * d = 4 * x + b - 8 * y ∧ 9 * e = 2 * x - 4 * b + 5 * y := by
  obtain ⟨a, c, z, hs, ha, hc, hz⟩ := h.twice hn
  have := h.left
  exact ⟨a, -c, z, hs.negB.between hn (by omega) (by omega), ha, by omega, hz⟩

/-- A sequence consisting only of double U steps separated by single Z steps
forces all vertices onto the axis of the resulting rotation. -/
theorem longer (n : ℕ) (hn : ¬ Rep n) :
    ∃ x b y : ℤ, Middle n x b y ∧ (7 * b + 8 * y < 3 * x ∨ 29 * b < x + 16 * y) := by
  by_contra! h
  have recpair (a c z : ℤ) (m : Middle n a c z) :
      ∃ r s t u v w : ℤ, Middle n r s t ∧ Middle n u v w ∧
        27 * ((r - 4 * s) + (u - 4 * v)) = -46 * (a - 4 * c) ∧
        27 * ((s - t) + (v - w)) = -46 * (c - z) := by
    obtain ⟨d, e, l, hl₁, hl₂⟩ := m.back hn (h _ _ _ m).1
    obtain ⟨r, s, t, p, hp₁, hp₂, hp₃⟩ := l.next hn (h _ _ _ l).2
    obtain ⟨u, i, j, q, hq₁, hq₂, hq₃⟩ := m.next hn (h _ _ _ m).2
    obtain ⟨v, w, o, ho₁, ho₂⟩ := q.back hn (h _ _ _ q).1
    refine ⟨r, s, t, u, v, w, p, o, ?_, ?_⟩ <;>
      linarith only [hl₁, hl₂, hp₁, hp₂, hp₃, hq₁, hq₂, hq₃, ho₁, ho₂]
  have powers (k : ℕ) : ∀ a c z : ℤ, Middle n a c z →
      (3 : ℤ) ^ k ∣ a - 4 * c ∧ (3 : ℤ) ^ k ∣ c - z := by
    induction k with
    | zero => intro a c z m; simp
    | succ k ih =>
      intro a c z m
      obtain ⟨r, s, t, u, v, w, p, q, he, hf⟩ := recpair _ _ _ m
      have step (i j l : ℤ) (e : 27 * (i + j) = -46 * l)
          (hi : (3 : ℤ) ^ k ∣ i) (hj : (3 : ℤ) ^ k ∣ j) :
          (3 : ℤ) ^ (k + 1) ∣ l := by
        have hc : IsCoprime (3 : ℤ) (-46) := ⟨-15, -1, by decide⟩
        apply hc.pow_left.dvd_of_dvd_mul_left
        obtain ⟨d, hd⟩ := dvd_add hi hj
        rw [← e, hd, pow_succ]
        exact ⟨9 * d, by ring⟩
      exact ⟨step _ _ _ he (ih _ _ _ p).1 (ih _ _ _ q).1,
        step _ _ _ hf (ih _ _ _ p).2 (ih _ _ _ q).2⟩
  obtain ⟨a, c, z, m⟩ := middle_exists n hn
  have hz (i : ℤ) (hi : ∀ k : ℕ, (3 : ℤ) ^ k ∣ i) : i = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hi i.natAbs)
    rw [Int.natAbs_pow]
    exact Nat.lt_pow_self (by decide)
  have h₁ := hz _ (fun k => (powers k a c z m).1)
  have h₂ := hz _ (fun k => (powers k a c z m).2)
  have hq := m.sol.1
  unfold Q at hq
  have he : 6 * (n : ℤ) + 1 = ((5 * c).natAbs : ℤ) ^ 2 := by
    rw [Int.natAbs_sq, ← hq, show a = 4 * c by omega, show z = c by omega]
    ring
  exact hn (rep_square (m := (5 * c).natAbs) (by exact_mod_cast he))

end Polygonal345
