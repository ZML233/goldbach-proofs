import Mathlib

namespace Hpz77vRepairAux

open scoped Classical

private lemma prime_dvd_mul_eq {p a b : ℕ} (hp : p.Prime) (ha : a.Prime) (hb : b.Prime)
    (h : p ∣ a * b) : p = a ∨ p = b := by
  rcases hp.dvd_mul.mp h with h1 | h2
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp ha).mp h1)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp hb).mp h2)

private lemma prime_not_dvd_mul2 {p a b : ℕ} (hp : p.Prime) (ha : a.Prime) (hb : b.Prime)
    (h1 : p ≠ a) (h2 : p ≠ b) : ¬ (p ∣ a * b) := by
  intro h
  rcases prime_dvd_mul_eq hp ha hb h with rfl | rfl
  · exact h1 rfl
  · exact h2 rfl

private lemma prime_not_dvd_mul3 {p a b c : ℕ} (hp : p.Prime) (ha : a.Prime) (hb : b.Prime)
    (hc : c.Prime) (h1 : p ≠ a) (h2 : p ≠ b) (h3 : p ≠ c) : ¬ (p ∣ a * b * c) := by
  intro h
  rcases hp.dvd_mul.mp h with hab | hpc
  · exact prime_not_dvd_mul2 hp ha hb h1 h2 hab
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hp hc).mp hpc)

private lemma not_sq_dvd_mul {p r : ℕ} (hp : p.Prime) (hr : ¬ p ∣ r) : ¬ p * p ∣ p * r := by
  intro h
  exact hr ((mul_dvd_mul_iff_left hp.ne_zero).mp h)

private lemma not_sq_pow_dvd_mul {p r : ℕ} (hp : p.Prime) (hr : ¬ p ∣ r) : ¬ p ^ 2 ∣ p * r := by
  rw [sq]
  exact not_sq_dvd_mul hp hr

private lemma not_cube_dvd_mul {p r : ℕ} (hp : p.Prime) (hr : ¬ p ∣ r) :
    ¬ p ^ 2 * p ∣ p * p * r := by
  intro h
  have h1 : p * p * p ∣ p * p * r := by
    simpa [sq, mul_assoc] using h
  exact hr ((mul_dvd_mul_iff_left (mul_ne_zero hp.ne_zero hp.ne_zero)).mp h1)

private lemma ne_mul_primes {a b c d : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a < b) (hbc : b < c) : a * d ≠ b * c := by
  intro heq
  have hdvd : a ∣ b * c := ⟨d, heq.symm⟩
  rcases prime_dvd_mul_eq ha hb hc hdvd with rfl | rfl <;> omega

private lemma prime_not_mul_lt {a b c : ℕ} (hc : c.Prime) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hle : a * b ≤ c) : a * b < c := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    rcases hc.eq_one_or_self_of_dvd a ⟨b, heq.symm⟩ with h1 | ha_eq
    · omega
    · have : a * b = a * 1 := by omega
      have hb1 : b = 1 := Nat.eq_of_mul_eq_mul_left (by omega) this
      omega

private lemma coprime_mul_dvd {x y q : ℕ} (hx : x.Prime) (hy : y.Prime) (hne : x ≠ y)
    (hxq : x ∣ q) (hyq : y ∣ q) : x * y ∣ q :=
  ((Nat.coprime_primes hx hy).mpr hne).mul_dvd_of_dvd_of_dvd hxq hyq

private lemma not_prime_of_mul_ge2 {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) : ¬ Nat.Prime (x * y) := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd x (dvd_mul_right x y) with h1 | h2
  · omega
  · have : x * y = x * 1 := by omega
    have : y = 1 := Nat.eq_of_mul_eq_mul_left (by omega) this
    omega

private lemma sq_le_mul_of_le {u v : ℕ} (h : u ≤ v) : u ^ 2 ≤ u * v := by
  rw [sq]; exact Nat.mul_le_mul_left u h

private lemma sq_lt_mul_of_lt {u v : ℕ} (hu : 0 < u) (h : u < v) : u ^ 2 < u * v := by
  rw [sq]; exact Nat.mul_lt_mul_of_pos_left h hu

private lemma mul_lt_sq_of_lt {u v : ℕ} (hu : 0 < u) (h : v < u) : v * u < u ^ 2 := by
  rw [sq]; exact Nat.mul_lt_mul_of_pos_right h hu

private lemma le_pow4 {a b c d : ℕ} (h1 : a ≤ d) (h2 : b ≤ d) (h3 : c ≤ d) :
    a * b * c * d ≤ d ^ 4 := by
  have h12 : a * b ≤ d * d := Nat.mul_le_mul h1 h2
  have h123 : a * b * c ≤ d * d * d := Nat.mul_le_mul h12 h3
  have h1234 : a * b * c * d ≤ d * d * d * d := Nat.mul_le_mul_right d h123
  have h4 : d ^ 4 = d * d * d * d := by ring
  omega

private def GoalProp (q : ℕ) : Prop :=
  let P := q.primeFactors
  let D := P ×ˢ P
  let X := (D.filter fun t => t.1 ^ 3 ≤ q ∧ q < t.2 ^ 3 ∧ t.2 ^ 2 ≤ q).card
  let B := D.filter fun t => t.1 ≤ t.2 ∧ t.1 * t.2 ∣ q ∧ (t.1 * t.2) ^ 2 ≤ q
  let V := (P.filter fun p => p ^ 2 ≤ q).card
  let H := (B.filter fun t => t.1 < t.2).card
  let J := (D.filter fun t => t.1 ^ 2 * t.2 ∣ q ∧ t.1 ^ 4 < q ∧ (t.1 * t.2) ^ 2 < q).card
  1 + H + (if B = ∅ then X else 0) + J = V + (if Nat.Prime q then 1 else 0)

private lemma case_len1 {a : ℕ} (ha : a.Prime) : GoalProp a := by
  unfold GoalProp
  dsimp only
  have hP : a.primeFactors = {a} := ha.primeFactors
  have ha2 : 2 ≤ a := ha.two_le
  have hV : (a.primeFactors.filter fun p => p ^ 2 ≤ a) = ∅ := by
    rw [hP, Finset.filter_eq_empty_iff]
    intro p hp
    simp only [Finset.mem_singleton] at hp
    subst hp
    nlinarith
  have hB : ((a.primeFactors ×ˢ a.primeFactors).filter fun t =>
      t.1 ≤ t.2 ∧ t.1 * t.2 ∣ a ∧ (t.1 * t.2) ^ 2 ≤ a) = ∅ := by
    rw [hP, Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_product, Finset.mem_singleton] at hxy
    rcases hxy with ⟨hx, hy⟩
    subst x; subst y
    intro h
    dsimp only at h
    have h1 : a * a ≤ (a * a) ^ 2 := by nlinarith
    nlinarith [h.2.2]
  have hX : ((a.primeFactors ×ˢ a.primeFactors).filter fun t =>
      t.1 ^ 3 ≤ a ∧ a < t.2 ^ 3 ∧ t.2 ^ 2 ≤ a) = ∅ := by
    rw [hP, Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_product, Finset.mem_singleton] at hxy
    rcases hxy with ⟨hx, hy⟩
    subst x; subst y
    intro h
    dsimp only at h
    nlinarith [h.2.2]
  have hJ : ((a.primeFactors ×ˢ a.primeFactors).filter fun t =>
      t.1 ^ 2 * t.2 ∣ a ∧ t.1 ^ 4 < a ∧ (t.1 * t.2) ^ 2 < a) = ∅ := by
    rw [hP, Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_product, Finset.mem_singleton] at hxy
    rcases hxy with ⟨hx, hy⟩
    subst x; subst y
    intro h
    dsimp only at h
    have h1 : a * a ≤ (a * a) ^ 2 := by nlinarith
    nlinarith [h.2.2]
  simp only [hV, hB, hX, hJ, ha, ↓reduceIte, Finset.filter_empty, Finset.card_empty]

private lemma case_len2 {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≤ b) :
    GoalProp (a * b) := by
  unfold GoalProp
  dsimp only
  have ha2 : 2 ≤ a := ha.two_le
  have hb2 : 2 ≤ b := hb.two_le
  have hnp : ¬ Nat.Prime (a * b) := not_prime_of_mul_ge2 ha2 hb2
  have hP : (a * b).primeFactors = {a, b} := by
    rw [Nat.primeFactors_mul ha.ne_zero hb.ne_zero, ha.primeFactors, hb.primeFactors]
    ext x
    simp
  have hB : (((a * b).primeFactors ×ˢ (a * b).primeFactors).filter fun t =>
      t.1 ≤ t.2 ∧ t.1 * t.2 ∣ a * b ∧ (t.1 * t.2) ^ 2 ≤ a * b) = ∅ := by
    rw [hP, Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hxy ⟨_, hdvd, hsq⟩
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hxy
    rcases hxy with ⟨hx, hy⟩
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> (subst x; subst y; dsimp only at hdvd hsq)
    · have h1 : a ∣ b := (mul_dvd_mul_iff_left ha.ne_zero).mp hdvd
      have hab_eq : a = b := (Nat.prime_dvd_prime_iff_eq ha hb).mp h1
      subst hab_eq
      have h2 : a * a < (a * a) ^ 2 := by
        have : 1 < a * a := by nlinarith
        have := sq_lt_mul_of_lt (u := 1) (v := a * a) Nat.one_pos this
        have := mul_lt_sq_of_lt (u := a * a) (v := 1) (mul_pos ha.pos ha.pos) (by nlinarith)
        omega
      omega
    · have h2 : a * b < (a * b) ^ 2 := by
        have := mul_lt_sq_of_lt (u := a * b) (v := 1) (mul_pos ha.pos hb.pos) (by nlinarith)
        omega
      omega
    · have h2 : b * a < (b * a) ^ 2 := by
        have := mul_lt_sq_of_lt (u := b * a) (v := 1) (mul_pos hb.pos ha.pos) (by nlinarith)
        omega
      have h3 : b * a = a * b := mul_comm b a
      omega
    · have h1 : a * b ≤ b * b := Nat.mul_le_mul_right b hab
      have h2 : b * b < (b * b) ^ 2 := by
        have := mul_lt_sq_of_lt (u := b * b) (v := 1) (mul_pos hb.pos hb.pos) (by nlinarith)
        omega
      omega
  have hJ : (((a * b).primeFactors ×ˢ (a * b).primeFactors).filter fun t =>
      t.1 ^ 2 * t.2 ∣ a * b ∧ t.1 ^ 4 < a * b ∧ (t.1 * t.2) ^ 2 < a * b) = ∅ := by
    rw [hP, Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hxy ⟨hdvd, _, _⟩
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hxy
    have hx_le : x ^ 2 * y ≤ a * b := Nat.le_of_dvd (mul_pos ha.pos hb.pos) hdvd
    rcases hxy with ⟨hx, hy⟩
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> (subst x; subst y; dsimp only at hdvd hx_le)
    · have h1 : a * a ∣ a * b := dvd_trans ⟨a, by ring⟩ hdvd
      have h2 : a ∣ b := (mul_dvd_mul_iff_left ha.ne_zero).mp h1
      have hab_eq : a = b := (Nat.prime_dvd_prime_iff_eq ha hb).mp h2
      subst hab_eq
      have h3 : a ^ 2 * a = a * (a * a) := by ring
      nlinarith
    · have h1 : a * a ∣ a * b := dvd_trans ⟨b, by ring⟩ hdvd
      have h2 : a ∣ b := (mul_dvd_mul_iff_left ha.ne_zero).mp h1
      have hab_eq : a = b := (Nat.prime_dvd_prime_iff_eq ha hb).mp h2
      subst hab_eq
      have h3 : a ^ 2 * a = a * (a * a) := by ring
      nlinarith
    · have h3 : b ^ 2 * a = b * (a * b) := by ring
      nlinarith [mul_pos ha.pos hb.pos]
    · have h1 : a * b ≤ b * b := Nat.mul_le_mul_right b hab
      have h3 : b ^ 2 * b = b * (b * b) := by ring
      nlinarith
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hP1 : (a * a).primeFactors = {a} := by rw [hP]; simp
    have hV : ((a * a).primeFactors.filter fun p => p ^ 2 ≤ a * a) = {a} := by
      rw [hP1]
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl
      nlinarith
    have hX : (((a * a).primeFactors ×ˢ (a * a).primeFactors).filter fun t =>
        t.1 ^ 3 ≤ a * a ∧ a * a < t.2 ^ 3 ∧ t.2 ^ 2 ≤ a * a) = ∅ := by
      rw [hP1, Finset.filter_eq_empty_iff]
      rintro ⟨x, y⟩ hxy ⟨h1, _, _⟩
      simp only [Finset.mem_product, Finset.mem_singleton] at hxy
      rcases hxy with ⟨hx, hy⟩
      subst x; subst y
      dsimp only at h1
      have h3 : a ^ 3 = a * (a * a) := by ring
      nlinarith
    simp only [hV, hB, hX, hJ, hnp, ↓reduceIte, Finset.filter_empty, Finset.card_empty,
      Finset.card_singleton]
  · have hV : ((a * b).primeFactors.filter fun p => p ^ 2 ≤ a * b) = {a} := by
      rw [hP]
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx | hx, hsq⟩
        · exact hx
        · subst x; exfalso; nlinarith
      · rintro rfl
        exact ⟨Or.inl rfl, by nlinarith⟩
    have hX : (((a * b).primeFactors ×ˢ (a * b).primeFactors).filter fun t =>
        t.1 ^ 3 ≤ a * b ∧ a * b < t.2 ^ 3 ∧ t.2 ^ 2 ≤ a * b) = ∅ := by
      rw [hP, Finset.filter_eq_empty_iff]
      rintro ⟨x, y⟩ hxy ⟨h1, h2, h3⟩
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hxy
      rcases hxy with ⟨hx, hy⟩
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> (subst x; subst y; dsimp only at h1 h2 h3)
      · omega
      · nlinarith
      · have hb3 : b ^ 3 = b * (b * b) := by ring
        have hbb : a * b < b * b := by nlinarith
        nlinarith
      · nlinarith
    simp only [hV, hB, hX, hJ, hnp, ↓reduceIte, Finset.filter_empty, Finset.card_empty,
      Finset.card_singleton]

private lemma len3_J_empty {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≤ b) (hbc : b ≤ c) :
    (((a * b * c).primeFactors ×ˢ (a * b * c).primeFactors).filter fun t =>
      t.1 ^ 2 * t.2 ∣ a * b * c ∧ t.1 ^ 4 < a * b * c ∧ (t.1 * t.2) ^ 2 < a * b * c) = ∅ := by
  have ha2 : 2 ≤ a := ha.two_le
  have hb2 : 2 ≤ b := hb.two_le
  have hc2 : 2 ≤ c := hc.two_le
  have hP : (a * b * c).primeFactors = {a, b, c} := by
    rw [Nat.primeFactors_mul (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero,
      Nat.primeFactors_mul ha.ne_zero hb.ne_zero, ha.primeFactors, hb.primeFactors, hc.primeFactors]
    ext x
    simp
  rw [hP, Finset.filter_eq_empty_iff]
  rintro ⟨x, y⟩ hxy ⟨hdvd, hx4, hxy2⟩
  simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hxy
  rcases hxy with ⟨hx, hy⟩
  have hx2 : x ^ 2 ∣ a * b * c := dvd_trans (dvd_mul_right _ _) hdvd
  rcases hx with hx | hx | hx <;> subst x
  · dsimp only at hdvd hx4 hxy2 hx2
    have ha_bc : a ∣ b * c := (mul_dvd_mul_iff_left ha.ne_zero).mp (by simpa [sq, mul_assoc] using hx2)
    have hab_eq : a = b := by
      rcases prime_dvd_mul_eq ha hb hc ha_bc with h1 | h2
      · exact h1
      · omega
    subst hab_eq
    rcases hy with hy | hy | hy <;> subst y
    · have ha_c : a ∣ c := (mul_dvd_mul_iff_left (mul_ne_zero ha.ne_zero ha.ne_zero)).mp
        (by simpa [sq, mul_assoc] using hdvd)
      have hac_eq : a = c := (Nat.prime_dvd_prime_iff_eq ha hc).mp ha_c
      subst hac_eq
      have h4 : a ^ 4 = a * (a * a * a) := by ring
      have h3 : 1 ≤ a * a * a := by nlinarith
      nlinarith
    · have ha_c : a ∣ c := (mul_dvd_mul_iff_left (mul_ne_zero ha.ne_zero ha.ne_zero)).mp
        (by simpa [sq, mul_assoc] using hdvd)
      have hac_eq : a = c := (Nat.prime_dvd_prime_iff_eq ha hc).mp ha_c
      subst hac_eq
      have h4 : a ^ 4 = a * (a * a * a) := by ring
      have h3 : 1 ≤ a * a * a := by nlinarith
      nlinarith
    · have h1 : (a * c) ^ 2 = c * (a * a * c) := by ring
      have h2 : 1 ≤ a * a * c := by nlinarith [mul_pos ha.pos hc.pos]
      nlinarith
  · dsimp only at hdvd hx4 hxy2 hx2
    have hb_ac : b ∣ a * c := (mul_dvd_mul_iff_left hb.ne_zero).mp
      (by simpa [sq, mul_left_comm, mul_comm, mul_assoc] using hx2)
    rcases prime_dvd_mul_eq hb ha hc hb_ac with hba | hbc_eq
    · subst hba
      rcases hy with hy | hy | hy <;> subst y
      · have hb_c : b ∣ c := (mul_dvd_mul_iff_left (mul_ne_zero hb.ne_zero hb.ne_zero)).mp
          (by simpa [sq, mul_assoc] using hdvd)
        have hbc_eq : b = c := (Nat.prime_dvd_prime_iff_eq hb hc).mp hb_c
        subst hbc_eq
        have h4 : b ^ 4 = b * (b * b * b) := by ring
        have h3 : 1 ≤ b * b * b := by nlinarith
        nlinarith
      · have hb_c : b ∣ c := (mul_dvd_mul_iff_left (mul_ne_zero hb.ne_zero hb.ne_zero)).mp
          (by simpa [sq, mul_assoc] using hdvd)
        have hbc_eq : b = c := (Nat.prime_dvd_prime_iff_eq hb hc).mp hb_c
        subst hbc_eq
        have h4 : b ^ 4 = b * (b * b * b) := by ring
        have h3 : 1 ≤ b * b * b := by nlinarith
        nlinarith
      · have h1 : (b * c) ^ 2 = c * (b * b * c) := by ring
        have h2 : 1 ≤ b * b * c := by nlinarith [mul_pos hb.pos hc.pos]
        nlinarith
    · subst hbc_eq
      have h1 : a * b ≤ b * b := Nat.mul_le_mul_right b hab
      have h2 : a * b * b ≤ b * b * b := Nat.mul_le_mul_right b h1
      have h4 : b ^ 4 = b * (b * b * b) := by ring
      have h3 : 1 ≤ b * b * b := by nlinarith
      nlinarith
  · dsimp only at hx4
    have h1 : a * b ≤ c * c := Nat.mul_le_mul (le_trans hab hbc) hbc
    have h2 : a * b * c ≤ c * c * c := Nat.mul_le_mul_right c h1
    have h4 : c ^ 4 = c * (c * c * c) := by ring
    have h3 : 1 ≤ c * c * c := by nlinarith
    nlinarith

private lemma case_len3_le {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≤ b) (hbc : b ≤ c) (habc : a * b ≤ c) : GoalProp (a * b * c) := by
  unfold GoalProp
  dsimp only
  have ha2 : 2 ≤ a := ha.two_le
  have hb2 : 2 ≤ b := hb.two_le
  have hc2 : 2 ≤ c := hc.two_le
  have hlt_c : a * b < c := prime_not_mul_lt hc ha2 hb2 habc
  have hac : a < c := by nlinarith
  have hbc_lt : b < c := by nlinarith
  have hnp : ¬ Nat.Prime (a * b * c) := not_prime_of_mul_ge2 (by nlinarith) hc2
  have hJ := len3_J_empty ha hb hc hab hbc
  have hP : (a * b * c).primeFactors = {a, b, c} := by
    rw [Nat.primeFactors_mul (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero,
      Nat.primeFactors_mul ha.ne_zero hb.ne_zero, ha.primeFactors, hb.primeFactors, hc.primeFactors]
    ext x; simp
  have hab_in_B : (a, b) ∈ ((a * b * c).primeFactors ×ˢ (a * b * c).primeFactors).filter
      fun t => t.1 ≤ t.2 ∧ t.1 * t.2 ∣ a * b * c ∧ (t.1 * t.2) ^ 2 ≤ a * b * c := by
    rw [Finset.mem_filter, hP]
    refine ⟨by simp, hab, dvd_mul_right (a * b) c, ?_⟩
    dsimp only
    rw [sq]
    exact Nat.mul_le_mul_left (a * b) habc
  have hB_ne : (((a * b * c).primeFactors ×ˢ (a * b * c).primeFactors).filter
      fun t => t.1 ≤ t.2 ∧ t.1 * t.2 ∣ a * b * c ∧ (t.1 * t.2) ^ 2 ≤ a * b * c) ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp ⟨(a, b), hab_in_B⟩
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hP2 : (a * a * c).primeFactors = {a, c} := by rw [hP]; ext x; simp
    have hV : ((a * a * c).primeFactors.filter fun p => p ^ 2 ≤ a * a * c) = {a} := by
      rw [hP2]
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx | hx, hsq⟩
        · exact hx
        · subst x; exfalso; nlinarith
      · rintro rfl
        exact ⟨Or.inl rfl, by nlinarith⟩
    have hH : ((((a * a * c).primeFactors ×ˢ (a * a * c).primeFactors).filter
        fun t => t.1 ≤ t.2 ∧ t.1 * t.2 ∣ a * a * c ∧ (t.1 * t.2) ^ 2 ≤ a * a * c).filter
        fun t => t.1 < t.2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro ⟨x, y⟩ hmem hlt_xy
      rw [Finset.mem_filter, hP2] at hmem
      rcases hmem with ⟨hxy, _, _, hsq⟩
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hxy
      rcases hxy with ⟨hx, hy⟩
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> (subst x; subst y; dsimp only at hsq hlt_xy)
      · omega
      · have h1 : a < a * c := by nlinarith
        have h2 : a * (a * c) < (a * c) * (a * c) := Nat.mul_lt_mul_of_pos_right h1 (mul_pos ha.pos hc.pos)
        have h3 : (a * c) ^ 2 = (a * c) * (a * c) := sq (a * c)
        have h4 : a * a * c = a * (a * c) := mul_assoc a a c
        omega
      · omega
      · omega
    simp only [hV, hH, hB_ne, hJ, hnp, ↓reduceIte, Finset.card_empty, Finset.card_singleton]
  · have hV : ((a * b * c).primeFactors.filter fun p => p ^ 2 ≤ a * b * c) = {a, b} := by
      rw [hP]
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx | hx | hx, hsq⟩
        · exact Or.inl hx
        · exact Or.inr hx
        · subst x; exfalso; nlinarith
      · rintro (hx | hx) <;> subst x
        · refine ⟨Or.inl rfl, ?_⟩
          have h1 : a * a ≤ a * (b * c) := Nat.mul_le_mul_left a (by nlinarith)
          nlinarith
        · refine ⟨Or.inr (Or.inl rfl), ?_⟩
          have h1 : b * b ≤ b * (a * c) := Nat.mul_le_mul_left b (by nlinarith)
          nlinarith
    have hH : ((((a * b * c).primeFactors ×ˢ (a * b * c).primeFactors).filter
        fun t => t.1 ≤ t.2 ∧ t.1 * t.2 ∣ a * b * c ∧ (t.1 * t.2) ^ 2 ≤ a * b * c).filter
        fun t => t.1 < t.2) = {(a, b)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, hP, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hx, hy⟩, _, _, hsq⟩, hlt_xy⟩
        rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> (subst x; subst y)
        · omega
        · exact ⟨rfl, rfl⟩
        · exfalso
          have h0 : c ≤ a * c := by nlinarith
          have h1 : a * b < a * c * a := by nlinarith
          have h2 : a * b * c < a * c * a * c := Nat.mul_lt_mul_of_pos_right h1 hc.pos
          have h3 : (a * c) ^ 2 = a * c * a * c := by ring
          omega
        · omega
        · omega
        · exfalso
          have h0 : c ≤ b * c := by nlinarith
          have h1 : a * b < b * c * b := by nlinarith
          have h2 : a * b * c < b * c * b * c := Nat.mul_lt_mul_of_pos_right h1 hc.pos
          have h3 : (b * c) ^ 2 = b * c * b * c := by ring
          omega
        · omega
        · omega
        · omega
      · rintro ⟨hx, hy⟩
        subst x; subst y
        refine ⟨⟨⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩, le_of_lt hab_lt, dvd_mul_right _ _, ?_⟩, hab_lt⟩
        rw [sq]
        exact Nat.mul_le_mul_left (a * b) habc
    have hV_card : ({a, b} : Finset ℕ).card = 2 := Finset.card_pair (Nat.ne_of_lt hab_lt)
    simp only [hV, hH, hB_ne, hJ, hnp, ↓reduceIte, Finset.card_empty, Finset.card_singleton, hV_card]

private lemma case_len3_gt {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≤ b) (hbc : b ≤ c) (hcab : c < a * b) : GoalProp (a * b * c) := by
  unfold GoalProp
  dsimp only
  have ha2 : 2 ≤ a := ha.two_le
  have hb2 : 2 ≤ b := hb.two_le
  have hc2 : 2 ≤ c := hc.two_le
  have hnp : ¬ Nat.Prime (a * b * c) := not_prime_of_mul_ge2 (by nlinarith) hc2
  have hJ := len3_J_empty ha hb hc hab hbc
  have hP : (a * b * c).primeFactors = {a, b, c} := by
    rw [Nat.primeFactors_mul (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero,
      Nat.primeFactors_mul ha.ne_zero hb.ne_zero, ha.primeFactors, hb.primeFactors, hc.primeFactors]
    ext x; simp
  have hab_sq_gt : a * b * c < (a * b) ^ 2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_left hcab (mul_pos ha.pos hb.pos)
  have hB : (((a * b * c).primeFactors ×ˢ (a * b * c).primeFactors).filter
      fun t => t.1 ≤ t.2 ∧ t.1 * t.2 ∣ a * b * c ∧ (t.1 * t.2) ^ 2 ≤ a * b * c) = ∅ := by
    rw [hP, Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hxy ⟨_, hdvd, hsq⟩
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hxy
    rcases hxy with ⟨hx, hy⟩
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
      (subst x; subst y; dsimp only at hdvd hsq)
    · rcases eq_or_lt_of_le hab with rfl | hab_lt
      · omega
      · have hne1 : a ≠ b := Nat.ne_of_lt hab_lt
        have hne2 : a ≠ c := by omega
        exact not_sq_dvd_mul ha (prime_not_dvd_mul2 ha hb hc hne1 hne2) (by simpa [mul_assoc] using hdvd)
    · omega
    · have : (a * b) ^ 2 ≤ (a * c) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left a hbc) 2
      omega
    · have : b * a = a * b := mul_comm b a
      rw [this] at hsq
      omega
    · have : (a * b) ^ 2 ≤ (b * b) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right b hab) 2
      omega
    · have : (a * b) ^ 2 ≤ (b * c) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul hab hbc) 2
      omega
    · have : (a * b) ^ 2 ≤ (c * a) ^ 2 := Nat.pow_le_pow_left (by nlinarith) 2
      omega
    · have : (a * b) ^ 2 ≤ (c * b) ^ 2 := Nat.pow_le_pow_left (by nlinarith) 2
      omega
    · have : (a * b) ^ 2 ≤ (c * c) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul (le_trans hab hbc) hbc) 2
      omega
  have hV_eq : ((a * b * c).primeFactors.filter fun p => p ^ 2 ≤ a * b * c) =
      (a * b * c).primeFactors := by
    rw [Finset.filter_eq_self]
    intro p hp
    rw [hP] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    have hc_sq : c ^ 2 ≤ a * b * c := by
      rw [sq]
      exact Nat.mul_le_mul_right c (le_of_lt hcab)
    rcases hp with hp | hp | hp <;> subst p
    · have : a ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left (le_trans hab hbc) 2
      omega
    · have : b ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hbc 2
      omega
    · exact hc_sq
  have hc_sq : c ^ 2 ≤ a * b * c := by
    rw [sq]
    exact Nat.mul_le_mul_right c (le_of_lt hcab)
  have ha_cube : a ^ 3 ≤ a * b * c := by
    have h1 : a * a ≤ b * c := Nat.mul_le_mul hab (le_trans hab hbc)
    have h2 : a * (a * a) ≤ a * (b * c) := Nat.mul_le_mul_left a h1
    have h3 : a ^ 3 = a * (a * a) := by ring
    have h4 : a * (b * c) = a * b * c := by ring
    omega
  rcases eq_or_lt_of_le hab with rfl | hab_lt <;> rcases eq_or_lt_of_le hbc with rfl | hbc_lt
  · -- a = b = c
    have hP1 : (a * a * a).primeFactors = {a} := by rw [hP]; ext x; simp
    have hX : (((a * a * a).primeFactors ×ˢ (a * a * a).primeFactors).filter fun t =>
        t.1 ^ 3 ≤ a * a * a ∧ a * a * a < t.2 ^ 3 ∧ t.2 ^ 2 ≤ a * a * a) = ∅ := by
      rw [hP1, Finset.filter_eq_empty_iff]
      rintro ⟨x, y⟩ hxy ⟨_, h2, _⟩
      simp only [Finset.mem_product, Finset.mem_singleton] at hxy
      rcases hxy with ⟨hx, hy⟩
      subst x; subst y
      dsimp only at h2
      have : a ^ 3 = a * a * a := by ring
      omega
    rw [hV_eq, hB, hX, hJ]
    simp only [hP1, hnp, ↓reduceIte, Finset.filter_empty, Finset.card_empty, Finset.card_singleton]
  · -- a = b < c
    have hP2 : (a * a * c).primeFactors = {a, c} := by rw [hP]; ext x; simp
    have hc_cube : a * a * c < c ^ 3 := by
      have h1 : a * a < c * c := by nlinarith
      have h2 : a * a * c < c * c * c := Nat.mul_lt_mul_of_pos_right h1 hc.pos
      have h3 : c ^ 3 = c * c * c := by ring
      omega
    have hX : (((a * a * c).primeFactors ×ˢ (a * a * c).primeFactors).filter fun t =>
        t.1 ^ 3 ≤ a * a * c ∧ a * a * c < t.2 ^ 3 ∧ t.2 ^ 2 ≤ a * a * c) = {(a, c)} := by
      rw [hP2]
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, h1, h2, _⟩
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> (subst x; subst y)
        · omega
        · exact ⟨rfl, rfl⟩
        · omega
        · omega
      · rintro ⟨hx, hy⟩
        subst x; subst y
        exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, ha_cube, hc_cube, hc_sq⟩
    have hcard : ({a, c} : Finset ℕ).card = 2 := Finset.card_pair (Nat.ne_of_lt hbc_lt)
    rw [hV_eq, hB, hX, hJ]
    simp only [hP2, hnp, ↓reduceIte, Finset.filter_empty, Finset.card_empty, Finset.card_singleton,
      hcard]
  · -- a < b = c
    have hP2 : (a * b * b).primeFactors = {a, b} := by rw [hP]; ext x; simp
    have hb_cube : a * b * b < b ^ 3 := by
      have h1 : a * b < b * b := by nlinarith
      have h2 : a * b * b < b * b * b := Nat.mul_lt_mul_of_pos_right h1 hb.pos
      have h3 : b ^ 3 = b * b * b := by ring
      omega
    have hX : (((a * b * b).primeFactors ×ˢ (a * b * b).primeFactors).filter fun t =>
        t.1 ^ 3 ≤ a * b * b ∧ a * b * b < t.2 ^ 3 ∧ t.2 ^ 2 ≤ a * b * b) = {(a, b)} := by
      rw [hP2]
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, h1, h2, _⟩
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> (subst x; subst y)
        · omega
        · exact ⟨rfl, rfl⟩
        · omega
        · omega
      · rintro ⟨hx, hy⟩
        subst x; subst y
        exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, ha_cube, hb_cube, hc_sq⟩
    have hcard : ({a, b} : Finset ℕ).card = 2 := Finset.card_pair (Nat.ne_of_lt hab_lt)
    rw [hV_eq, hB, hX, hJ]
    simp only [hP2, hnp, ↓reduceIte, Finset.filter_empty, Finset.card_empty, Finset.card_singleton,
      hcard]
  · -- a < b < c
    have hcardP : ({a, b, c} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (Nat.ne_of_lt hbc_lt)]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hac_lt : a < c := lt_trans hab_lt hbc_lt
    have hc_cube : a * b * c < c ^ 3 := by
      have h1 : a * b < c * c := by nlinarith
      have h2 : a * b * c < c * c * c := Nat.mul_lt_mul_of_pos_right h1 hc.pos
      have h3 : c ^ 3 = c * c * c := by ring
      omega
    have hb_sq : b ^ 2 ≤ a * b * c := by
      have : b ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left (le_of_lt hbc_lt) 2
      omega
    by_cases hb3 : b ^ 3 ≤ a * b * c
    · have hX : (((a * b * c).primeFactors ×ˢ (a * b * c).primeFactors).filter fun t =>
          t.1 ^ 3 ≤ a * b * c ∧ a * b * c < t.2 ^ 3 ∧ t.2 ^ 2 ≤ a * b * c) = {(a, c), (b, c)} := by
        rw [hP]
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hx, hy⟩, h1, h2, _⟩
          rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> (subst x; subst y)
          · omega
          · omega
          · exact Or.inl ⟨rfl, rfl⟩
          · omega
          · omega
          · exact Or.inr ⟨rfl, rfl⟩
          · omega
          · omega
          · omega
        · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩) <;> (subst x; subst y)
          · exact ⟨⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩, ha_cube, hc_cube, hc_sq⟩
          · exact ⟨⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩, hb3, hc_cube, hc_sq⟩
      have hX_card : ({(a, c), (b, c)} : Finset (ℕ × ℕ)).card = 2 := by
        apply Finset.card_pair
        intro h; cases h; omega
      rw [hV_eq, hB, hX, hJ]
      simp only [hP, hnp, ↓reduceIte, Finset.filter_empty, Finset.card_empty, hX_card, hcardP]
    · have hb3_gt : a * b * c < b ^ 3 := Nat.lt_of_not_ge hb3
      have hX : (((a * b * c).primeFactors ×ˢ (a * b * c).primeFactors).filter fun t =>
          t.1 ^ 3 ≤ a * b * c ∧ a * b * c < t.2 ^ 3 ∧ t.2 ^ 2 ≤ a * b * c) = {(a, b), (a, c)} := by
        rw [hP]
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hx, hy⟩, h1, h2, _⟩
          rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> (subst x; subst y)
          · omega
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
        · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩) <;> (subst x; subst y)
          · exact ⟨⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩, ha_cube, hb3_gt, hb_sq⟩
          · exact ⟨⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩, ha_cube, hc_cube, hc_sq⟩
      have hX_card : ({(a, b), (a, c)} : Finset (ℕ × ℕ)).card = 2 := by
        apply Finset.card_pair
        intro h; cases h; omega
      rw [hV_eq, hB, hX, hJ]
      simp only [hP, hnp, ↓reduceIte, Finset.filter_empty, Finset.card_empty, hX_card, hcardP]

private lemma len4_reduce {a b c d : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (h5 : a * b * c * d < a ^ 5)
    (hmain :
      1 + ((((a * b * c * d).primeFactors ×ˢ (a * b * c * d).primeFactors).filter
          fun t => t.1 ≤ t.2 ∧ t.1 * t.2 ∣ a * b * c * d ∧ (t.1 * t.2) ^ 2 ≤ a * b * c * d).filter
          fun t => t.1 < t.2).card +
        (((a * b * c * d).primeFactors ×ˢ (a * b * c * d).primeFactors).filter
          fun t => t.1 ^ 2 * t.2 ∣ a * b * c * d ∧ t.1 ^ 4 < a * b * c * d ∧
            (t.1 * t.2) ^ 2 < a * b * c * d).card =
        (a * b * c * d).primeFactors.card) :
    GoalProp (a * b * c * d) := by
  unfold GoalProp
  dsimp only
  have ha2 : 2 ≤ a := ha.two_le
  have hb2 : 2 ≤ b := hb.two_le
  have hc2 : 2 ≤ c := hc.two_le
  have hd2 : 2 ≤ d := hd.two_le
  have hnp : ¬ Nat.Prime (a * b * c * d) := by
    have hab4 : 4 ≤ a * b := by nlinarith
    have habc2 : 2 ≤ a * b * c := by nlinarith
    exact not_prime_of_mul_ge2 habc2 hd2
  have hP : (a * b * c * d).primeFactors = {a, b, c, d} := by
    rw [Nat.primeFactors_mul (mul_ne_zero (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero) hd.ne_zero,
      Nat.primeFactors_mul (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero,
      Nat.primeFactors_mul ha.ne_zero hb.ne_zero,
      ha.primeFactors, hb.primeFactors, hc.primeFactors, hd.primeFactors]
    ext x; simp
  have hd_lt_a2 : d < a ^ 2 := by
    by_contra h
    have hge : a ^ 2 ≤ d := Nat.le_of_not_lt h
    have h1 : a * a ≤ b * c := Nat.mul_le_mul hab (le_trans hab hbc)
    have h2 : a * (a * a) * d ≤ a * (b * c) * d :=
      Nat.mul_le_mul_right d (Nat.mul_le_mul_left a h1)
    have h3 : a ^ 3 * a ^ 2 ≤ a ^ 3 * d := Nat.mul_le_mul_left (a ^ 3) hge
    have h4 : a ^ 5 = a ^ 3 * a ^ 2 := by ring
    have h5' : a ^ 3 * d = a * (a * a) * d := by ring
    have h6' : a * (b * c) * d = a * b * c * d := by ring
    omega
  have hV_eq : ((a * b * c * d).primeFactors.filter fun p => p ^ 2 ≤ a * b * c * d) =
      (a * b * c * d).primeFactors := by
    rw [Finset.filter_eq_self]
    intro p hp
    rw [hP] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    have hbc_ge : a ^ 2 ≤ b * c := by
      have : a * a ≤ b * c := Nat.mul_le_mul hab (le_trans hab hbc)
      linarith
    have hd_sq : d ^ 2 ≤ a * b * c * d := by
      have h1 : d ≤ b * c := le_trans (le_of_lt hd_lt_a2) hbc_ge
      have h2 : d * d ≤ b * c * d := Nat.mul_le_mul_right d h1
      have h3 : b * c * d ≤ a * b * c * d := by nlinarith [mul_pos hb.pos hc.pos]
      nlinarith
    rcases hp with hp | hp | hp | hp <;> subst p
    · have : a ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left (le_trans hab (le_trans hbc hcd)) 2
      omega
    · have : b ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left (le_trans hbc hcd) 2
      omega
    · have : c ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hcd 2
      omega
    · exact hd_sq
  have hB_ne : (((a * b * c * d).primeFactors ×ˢ (a * b * c * d).primeFactors).filter
      fun t => t.1 ≤ t.2 ∧ t.1 * t.2 ∣ a * b * c * d ∧ (t.1 * t.2) ^ 2 ≤ a * b * c * d) ≠ ∅ := by
    apply Finset.nonempty_iff_ne_empty.mp
    refine ⟨(a, b), ?_⟩
    rw [Finset.mem_filter, hP]
    refine ⟨by simp, hab, ⟨c * d, by ring⟩, ?_⟩
    dsimp only
    have h1 : a * b ≤ c * d := Nat.mul_le_mul (le_trans hab hbc) (le_trans hbc hcd)
    have h2 : (a * b) * (a * b) ≤ (a * b) * (c * d) := Nat.mul_le_mul_left (a * b) h1
    nlinarith
  simp only [hV_eq, hB_ne, hnp, ↓reduceIte, add_zero]
  exact hmain

private lemma len4_P {a b c d : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) :
    (a * b * c * d).primeFactors = {a, b, c, d} := by
  rw [Nat.primeFactors_mul (mul_ne_zero (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero) hd.ne_zero,
    Nat.primeFactors_mul (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero,
    Nat.primeFactors_mul ha.ne_zero hb.ne_zero,
    ha.primeFactors, hb.primeFactors, hc.primeFactors, hd.primeFactors]
  ext x; simp

private lemma case_len4_1111 {a b c d : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hd : d.Prime) (hab : a < b) (hbc : b < c) (hcd : c < d) (h5 : a * b * c * d < a ^ 5) :
    GoalProp (a * b * c * d) := by
  apply len4_reduce ha hb hc hd (le_of_lt hab) (le_of_lt hbc) (le_of_lt hcd) h5
  have hP := len4_P ha hb hc hd
  have hcardP : (a * b * c * d).primeFactors.card = 4 := by
    rw [hP]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair (Nat.ne_of_lt hcd)]
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hJ : (((a * b * c * d).primeFactors ×ˢ (a * b * c * d).primeFactors).filter
      fun t => t.1 ^ 2 * t.2 ∣ a * b * c * d ∧ t.1 ^ 4 < a * b * c * d ∧
        (t.1 * t.2) ^ 2 < a * b * c * d) = ∅ := by
    rw [hP, Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hxy ⟨hdvd, _, _⟩
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hxy
    have hx2 : x ^ 2 ∣ a * b * c * d := dvd_trans (dvd_mul_right _ _) hdvd
    rcases hxy.1 with hx | hx | hx | hx <;> subst x
    · exact not_sq_pow_dvd_mul ha (prime_not_dvd_mul3 ha hb hc hd
        (Nat.ne_of_lt hab) (by omega) (by omega)) (by simpa [mul_assoc] using hx2)
    · have : b ^ 2 ∣ b * (a * c * d) := by simpa [mul_left_comm, mul_comm, mul_assoc] using hx2
      exact not_sq_pow_dvd_mul hb (prime_not_dvd_mul3 hb ha hc hd
        (Nat.ne_of_gt hab) (Nat.ne_of_lt hbc) (by omega)) this
    · have : c ^ 2 ∣ c * (a * b * d) := by simpa [mul_left_comm, mul_comm, mul_assoc] using hx2
      exact not_sq_pow_dvd_mul hc (prime_not_dvd_mul3 hc ha hb hd
        (by omega) (Nat.ne_of_gt hbc) (Nat.ne_of_lt hcd)) this
    · have : d ^ 2 ∣ d * (a * b * c) := by simpa [mul_left_comm, mul_comm, mul_assoc] using hx2
      exact not_sq_pow_dvd_mul hd (prime_not_dvd_mul3 hd ha hb hc
        (by omega) (by omega) (Nat.ne_of_gt hcd)) this
  have hne_ad_bc : a * d ≠ b * c := ne_mul_primes ha hb hc hab hbc
  have hac_lt_bd : a * c < b * d := by nlinarith
  have hab_lt_cd : a * b < c * d := by nlinarith
  have hsq_ab : (a * b) ^ 2 ≤ a * b * c * d := by
    have := sq_le_mul_of_le (le_of_lt hab_lt_cd)
    have hmul : (a * b) * (c * d) = a * b * c * d := by ring
    omega
  have hsq_ac : (a * c) ^ 2 ≤ a * b * c * d := by
    have := sq_le_mul_of_le (le_of_lt hac_lt_bd)
    have hmul : (a * c) * (b * d) = a * b * c * d := by ring
    omega
  have hgt_bd : a * b * c * d < (b * d) ^ 2 := by
    have := mul_lt_sq_of_lt (mul_pos hb.pos hd.pos) hac_lt_bd
    have hmul : (a * c) * (b * d) = a * b * c * d := by ring
    omega
  have hgt_cd : a * b * c * d < (c * d) ^ 2 := by
    have := mul_lt_sq_of_lt (mul_pos hc.pos hd.pos) hab_lt_cd
    have hmul : (a * b) * (c * d) = a * b * c * d := by ring
    omega
  have hH_card : ((((a * b * c * d).primeFactors ×ˢ (a * b * c * d).primeFactors).filter
      fun t => t.1 ≤ t.2 ∧ t.1 * t.2 ∣ a * b * c * d ∧ (t.1 * t.2) ^ 2 ≤ a * b * c * d).filter
      fun t => t.1 < t.2).card = 3 := by
    rcases lt_or_gt_of_ne hne_ad_bc with hlt | hgt
    · have hsq_ad : (a * d) ^ 2 ≤ a * b * c * d := by
        have := sq_le_mul_of_le (le_of_lt hlt)
        have hmul : (a * d) * (b * c) = a * b * c * d := by ring
        omega
      have hgt_bc : a * b * c * d < (b * c) ^ 2 := by
        have := mul_lt_sq_of_lt (mul_pos hb.pos hc.pos) hlt
        have hmul : (a * d) * (b * c) = a * b * c * d := by ring
        omega
      have hH : ((((a * b * c * d).primeFactors ×ˢ (a * b * c * d).primeFactors).filter
          fun t => t.1 ≤ t.2 ∧ t.1 * t.2 ∣ a * b * c * d ∧ (t.1 * t.2) ^ 2 ≤ a * b * c * d).filter
          fun t => t.1 < t.2) = {(a, b), (a, c), (a, d)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, hP, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨hx, hy⟩, _, _, hsq⟩, hlt_xy⟩
          rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
            (subst x; subst y)
          · omega
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
        · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩) <;> (subst x; subst y)
          · exact ⟨⟨⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩, le_of_lt hab, ⟨c * d, by ring⟩, hsq_ab⟩, hab⟩
          · exact ⟨⟨⟨Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩, le_of_lt (lt_trans hab hbc),
              ⟨b * d, by ring⟩, hsq_ac⟩, lt_trans hab hbc⟩
          · exact ⟨⟨⟨Or.inl rfl, Or.inr (Or.inr (Or.inr rfl))⟩,
              le_of_lt (lt_trans hab (lt_trans hbc hcd)), ⟨b * c, by ring⟩, hsq_ad⟩,
              lt_trans hab (lt_trans hbc hcd)⟩
      rw [hH, Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h; cases h; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    · have hsq_bc : (b * c) ^ 2 ≤ a * b * c * d := by
        have := sq_le_mul_of_le (le_of_lt hgt)
        have hmul : (b * c) * (a * d) = a * b * c * d := by ring
        omega
      have hgt_ad : a * b * c * d < (a * d) ^ 2 := by
        have := mul_lt_sq_of_lt (mul_pos ha.pos hd.pos) hgt
        have hmul : (b * c) * (a * d) = a * b * c * d := by ring
        omega
      have hH : ((((a * b * c * d).primeFactors ×ˢ (a * b * c * d).primeFactors).filter
          fun t => t.1 ≤ t.2 ∧ t.1 * t.2 ∣ a * b * c * d ∧ (t.1 * t.2) ^ 2 ≤ a * b * c * d).filter
          fun t => t.1 < t.2) = {(a, b), (a, c), (b, c)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, hP, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨hx, hy⟩, _, _, hsq⟩, hlt_xy⟩
          rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
            (subst x; subst y)
          · omega
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · omega
          · omega
          · omega
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
        · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩) <;> (subst x; subst y)
          · exact ⟨⟨⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩, le_of_lt hab, ⟨c * d, by ring⟩, hsq_ab⟩, hab⟩
          · exact ⟨⟨⟨Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩, le_of_lt (lt_trans hab hbc),
              ⟨b * d, by ring⟩, hsq_ac⟩, lt_trans hab hbc⟩
          · exact ⟨⟨⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))⟩, le_of_lt hbc,
              ⟨a * d, by ring⟩, hsq_bc⟩, hbc⟩
      rw [hH, Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h; cases h; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  rw [hcardP, hH_card, hJ, Finset.card_empty]

private lemma case_len4_112 {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a < b) (hbc : b < c) (h5 : a * b * c * c < a ^ 5) :
    GoalProp (a * b * c * c) := by
  apply len4_reduce ha hb hc hc (le_of_lt hab) (le_of_lt hbc) le_rfl h5
  have hP : (a * b * c * c).primeFactors = {a, b, c} := by
    rw [len4_P ha hb hc hc]; ext x; simp
  have hcardP : (a * b * c * c).primeFactors.card = 3 := by
    rw [hP, Finset.card_insert_of_notMem, Finset.card_pair (Nat.ne_of_lt hbc)]
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hJ : (((a * b * c * c).primeFactors ×ˢ (a * b * c * c).primeFactors).filter
      fun t => t.1 ^ 2 * t.2 ∣ a * b * c * c ∧ t.1 ^ 4 < a * b * c * c ∧
        (t.1 * t.2) ^ 2 < a * b * c * c) = ∅ := by
    rw [hP, Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hxy ⟨hdvd, hx4, _⟩
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hxy
    have hx2 : x ^ 2 ∣ a * b * c * c := dvd_trans (dvd_mul_right _ _) hdvd
    rcases hxy.1 with hx | hx | hx <;> (subst x; dsimp only at hx4 hx2)
    · exact not_sq_pow_dvd_mul ha (prime_not_dvd_mul3 ha hb hc hc
        (Nat.ne_of_lt hab) (by omega) (by omega)) (by simpa [mul_assoc] using hx2)
    · have : b ^ 2 ∣ b * (a * c * c) := by simpa [mul_left_comm, mul_comm, mul_assoc] using hx2
      exact not_sq_pow_dvd_mul hb (prime_not_dvd_mul3 hb ha hc hc
        (Nat.ne_of_gt hab) (Nat.ne_of_lt hbc) (Nat.ne_of_lt hbc)) this
    · have := le_pow4 (le_of_lt (lt_trans hab hbc)) (le_of_lt hbc) le_rfl
      omega
  have hsq_ab : (a * b) ^ 2 ≤ a * b * c * c := by
    have := sq_le_mul_of_le (u := a * b) (v := c * c) (by nlinarith)
    have hmul : (a * b) * (c * c) = a * b * c * c := by ring
    omega
  have hsq_ac : (a * c) ^ 2 ≤ a * b * c * c := by
    have := sq_le_mul_of_le (u := a * c) (v := b * c) (by nlinarith)
    have hmul : (a * c) * (b * c) = a * b * c * c := by ring
    omega
  have hgt_bc : a * b * c * c < (b * c) ^ 2 := by
    have := mul_lt_sq_of_lt (u := b * c) (v := a * c) (mul_pos hb.pos hc.pos) (by nlinarith)
    have hmul : (a * c) * (b * c) = a * b * c * c := by ring
    omega
  have hH : ((((a * b * c * c).primeFactors ×ˢ (a * b * c * c).primeFactors).filter
      fun t => t.1 ≤ t.2 ∧ t.1 * t.2 ∣ a * b * c * c ∧ (t.1 * t.2) ^ 2 ≤ a * b * c * c).filter
      fun t => t.1 < t.2) = {(a, b), (a, c)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, hP, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, _, _, hsq⟩, hlt_xy⟩
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> (subst x; subst y)
      · omega
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩) <;> (subst x; subst y)
      · exact ⟨⟨⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩, le_of_lt hab, ⟨c * c, by ring⟩, hsq_ab⟩, hab⟩
      · exact ⟨⟨⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩, le_of_lt (lt_trans hab hbc),
          ⟨b * c, by ring⟩, hsq_ac⟩, lt_trans hab hbc⟩
  have hH_card : ({(a, b), (a, c)} : Finset (ℕ × ℕ)).card = 2 := by
    apply Finset.card_pair; intro h; cases h; omega
  rw [hcardP, hH, hH_card, hJ, Finset.card_empty]

private lemma case_len4_121 {a b d : ℕ} (ha : a.Prime) (hb : b.Prime) (hd : d.Prime)
    (hab : a < b) (hbd : b < d) (h5 : a * b * b * d < a ^ 5) :
    GoalProp (a * b * b * d) := by
  apply len4_reduce ha hb hb hd (le_of_lt hab) le_rfl (le_of_lt hbd) h5
  have hP : (a * b * b * d).primeFactors = {a, b, d} := by
    rw [len4_P ha hb hb hd]; ext x; simp
  have hcardP : (a * b * b * d).primeFactors.card = 3 := by
    rw [hP, Finset.card_insert_of_notMem, Finset.card_pair (Nat.ne_of_lt hbd)]
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hsq_ab_lt : (a * b) ^ 2 < a * b * b * d := by
    have := sq_lt_mul_of_lt (u := a * b) (v := b * d) (mul_pos ha.pos hb.pos) (by nlinarith)
    have hmul : (a * b) * (b * d) = a * b * b * d := by ring
    omega
  have hgt_bd : a * b * b * d < (b * d) ^ 2 := by
    have := mul_lt_sq_of_lt (u := b * d) (v := a * b) (mul_pos hb.pos hd.pos) (by nlinarith)
    have hmul : (a * b) * (b * d) = a * b * b * d := by ring
    omega
  by_cases had : a * d ≤ b ^ 2
  · have hsq_ad : (a * d) ^ 2 ≤ a * b * b * d := by
      have h1 : a * d ≤ b * b := by simpa [sq] using had
      have := sq_le_mul_of_le h1
      have hmul : (a * d) * (b * b) = a * b * b * d := by ring
      omega
    have hJ : (((a * b * b * d).primeFactors ×ˢ (a * b * b * d).primeFactors).filter
        fun t => t.1 ^ 2 * t.2 ∣ a * b * b * d ∧ t.1 ^ 4 < a * b * b * d ∧
          (t.1 * t.2) ^ 2 < a * b * b * d) = ∅ := by
      rw [hP, Finset.filter_eq_empty_iff]
      rintro ⟨x, y⟩ hxy ⟨hdvd, hx4, _⟩
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hxy
      have hx2 : x ^ 2 ∣ a * b * b * d := dvd_trans (dvd_mul_right _ _) hdvd
      rcases hxy.1 with hx | hx | hx <;> (subst x; dsimp only at hx4 hx2)
      · exact not_sq_pow_dvd_mul ha (prime_not_dvd_mul3 ha hb hb hd
          (Nat.ne_of_lt hab) (Nat.ne_of_lt hab) (by omega)) (by simpa [mul_assoc] using hx2)
      · have h1 : a * d ≤ b * b := by simpa [sq] using had
        have h2 : (a * d) * (b * b) ≤ (b * b) * (b * b) := Nat.mul_le_mul_right (b * b) h1
        have h3 : (a * d) * (b * b) = a * b * b * d := by ring
        have h4 : b ^ 4 = (b * b) * (b * b) := by ring
        omega
      · have := le_pow4 (le_of_lt (lt_trans hab hbd)) (le_of_lt hbd) (le_of_lt hbd)
        omega
    have hH : ((((a * b * b * d).primeFactors ×ˢ (a * b * b * d).primeFactors).filter
        fun t => t.1 ≤ t.2 ∧ t.1 * t.2 ∣ a * b * b * d ∧ (t.1 * t.2) ^ 2 ≤ a * b * b * d).filter
        fun t => t.1 < t.2) = {(a, b), (a, d)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, hP, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hx, hy⟩, _, _, hsq⟩, hlt_xy⟩
        rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> (subst x; subst y)
        · omega
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩) <;> (subst x; subst y)
        · exact ⟨⟨⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩, le_of_lt hab, ⟨b * d, by ring⟩,
            le_of_lt hsq_ab_lt⟩, hab⟩
        · exact ⟨⟨⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩, le_of_lt (lt_trans hab hbd),
            ⟨b * b, by ring⟩, hsq_ad⟩, lt_trans hab hbd⟩
    have hH_card : ({(a, b), (a, d)} : Finset (ℕ × ℕ)).card = 2 := by
      apply Finset.card_pair; intro h; cases h; omega
    rw [hcardP, hH, hH_card, hJ, Finset.card_empty]
  · have hlt_ad : b ^ 2 < a * d := Nat.lt_of_not_ge had
    have hgt_ad : a * b * b * d < (a * d) ^ 2 := by
      have h1 : b * b < a * d := by simpa [sq] using hlt_ad
      have := mul_lt_sq_of_lt (mul_pos ha.pos hd.pos) h1
      have hmul : (b * b) * (a * d) = a * b * b * d := by ring
      omega
    have hb4_lt : b ^ 4 < a * b * b * d := by
      have h1 : b * b < a * d := by simpa [sq] using hlt_ad
      have := sq_lt_mul_of_lt (mul_pos hb.pos hb.pos) h1
      have hmul : (b * b) * (a * d) = a * b * b * d := by ring
      have h4 : b ^ 4 = (b * b) ^ 2 := by ring
      omega
    have hJ : (((a * b * b * d).primeFactors ×ˢ (a * b * b * d).primeFactors).filter
        fun t => t.1 ^ 2 * t.2 ∣ a * b * b * d ∧ t.1 ^ 4 < a * b * b * d ∧
          (t.1 * t.2) ^ 2 < a * b * b * d) = {(b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, hP, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, hdvd, hx4, hxy2⟩
        have hx2 : x ^ 2 ∣ a * b * b * d := dvd_trans (dvd_mul_right _ _) hdvd
        rcases hx with hx | hx | hx <;> subst x
        · exfalso
          exact not_sq_pow_dvd_mul ha (prime_not_dvd_mul3 ha hb hb hd
            (Nat.ne_of_lt hab) (Nat.ne_of_lt hab) (by omega)) (by simpa [mul_assoc] using hx2)
        · rcases hy with hy | hy | hy <;> subst y
          · exact ⟨rfl, rfl⟩
          · exfalso
            have : b ^ 2 * b ∣ b * b * (a * d) := by
              simpa [mul_left_comm, mul_comm, mul_assoc] using hdvd
            exact not_cube_dvd_mul hb (prime_not_dvd_mul2 hb ha hd
              (Nat.ne_of_gt hab) (Nat.ne_of_lt hbd)) this
          · omega
        · exfalso
          have := le_pow4 (le_of_lt (lt_trans hab hbd)) (le_of_lt hbd) (le_of_lt hbd)
          omega
      · rintro ⟨hx, hy⟩
        subst x; subst y
        refine ⟨⟨Or.inr (Or.inl rfl), Or.inl rfl⟩, ⟨d, by ring⟩, hb4_lt, ?_⟩
        simpa [mul_comm] using hsq_ab_lt
    have hH : ((((a * b * b * d).primeFactors ×ˢ (a * b * b * d).primeFactors).filter
        fun t => t.1 ≤ t.2 ∧ t.1 * t.2 ∣ a * b * b * d ∧ (t.1 * t.2) ^ 2 ≤ a * b * b * d).filter
        fun t => t.1 < t.2) = {(a, b)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, hP, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hx, hy⟩, _, _, hsq⟩, hlt_xy⟩
        rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> (subst x; subst y)
        · omega
        · exact ⟨rfl, rfl⟩
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
      · rintro ⟨hx, hy⟩
        subst x; subst y
        exact ⟨⟨⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩, le_of_lt hab, ⟨b * d, by ring⟩,
          le_of_lt hsq_ab_lt⟩, hab⟩
    rw [hcardP, hH, hJ, Finset.card_singleton, Finset.card_singleton]

private lemma case_len4_13 {a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hab : a < b) (h5 : a * b * b * b < a ^ 5) :
    GoalProp (a * b * b * b) := by
  apply len4_reduce ha hb hb hb (le_of_lt hab) le_rfl le_rfl h5
  have hP : (a * b * b * b).primeFactors = {a, b} := by
    rw [len4_P ha hb hb hb]; ext x; simp
  have hcardP : (a * b * b * b).primeFactors.card = 2 := by
    rw [hP, Finset.card_pair (Nat.ne_of_lt hab)]
  have hJ : (((a * b * b * b).primeFactors ×ˢ (a * b * b * b).primeFactors).filter
      fun t => t.1 ^ 2 * t.2 ∣ a * b * b * b ∧ t.1 ^ 4 < a * b * b * b ∧
        (t.1 * t.2) ^ 2 < a * b * b * b) = ∅ := by
    rw [hP, Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hxy ⟨hdvd, hx4, _⟩
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hxy
    have hx2 : x ^ 2 ∣ a * b * b * b := dvd_trans (dvd_mul_right _ _) hdvd
    rcases hxy.1 with hx | hx <;> (subst x; dsimp only at hx4 hx2)
    · exact not_sq_pow_dvd_mul ha (prime_not_dvd_mul3 ha hb hb hb
        (Nat.ne_of_lt hab) (Nat.ne_of_lt hab) (Nat.ne_of_lt hab)) (by simpa [mul_assoc] using hx2)
    · have := le_pow4 (le_of_lt hab) le_rfl le_rfl
      omega
  have hsq_ab : (a * b) ^ 2 ≤ a * b * b * b := by
    have := sq_le_mul_of_le (u := a * b) (v := b * b) (by nlinarith)
    have hmul : (a * b) * (b * b) = a * b * b * b := by ring
    omega
  have hH : ((((a * b * b * b).primeFactors ×ˢ (a * b * b * b).primeFactors).filter
      fun t => t.1 ≤ t.2 ∧ t.1 * t.2 ∣ a * b * b * b ∧ (t.1 * t.2) ^ 2 ≤ a * b * b * b).filter
      fun t => t.1 < t.2) = {(a, b)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, hP, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, _, _, _⟩, hlt_xy⟩
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> (subst x; subst y) <;> omega
    · rintro ⟨hx, hy⟩
      subst x; subst y
      exact ⟨⟨⟨Or.inl rfl, Or.inr rfl⟩, le_of_lt hab, ⟨b * b, by ring⟩, hsq_ab⟩, hab⟩
  rw [hcardP, hH, hJ, Finset.card_singleton, Finset.card_empty]

private lemma case_len4_211 {a c d : ℕ} (ha : a.Prime) (hc : c.Prime) (hd : d.Prime)
    (hac : a < c) (hcd : c < d) (h5 : a * a * c * d < a ^ 5) :
    GoalProp (a * a * c * d) := by
  apply len4_reduce ha ha hc hd le_rfl (le_of_lt hac) (le_of_lt hcd) h5
  have hP : (a * a * c * d).primeFactors = {a, c, d} := by
    rw [len4_P ha ha hc hd]; ext x; simp
  have hcardP : (a * a * c * d).primeFactors.card = 3 := by
    rw [hP, Finset.card_insert_of_notMem, Finset.card_pair (Nat.ne_of_lt hcd)]
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have ha4_lt : a ^ 4 < a * a * c * d := by
    have := sq_lt_mul_of_lt (u := a * a) (v := c * d) (mul_pos ha.pos ha.pos) (by nlinarith)
    have hmul : (a * a) * (c * d) = a * a * c * d := by ring
    have h4 : a ^ 4 = (a * a) ^ 2 := by ring
    omega
  have hsq_ac_lt : (a * c) ^ 2 < a * a * c * d := by
    have := sq_lt_mul_of_lt (u := a * c) (v := a * d) (mul_pos ha.pos hc.pos)
      (Nat.mul_lt_mul_of_pos_left hcd ha.pos)
    have hmul : (a * c) * (a * d) = a * a * c * d := by ring
    omega
  have hgt_ad : a * a * c * d < (a * d) ^ 2 := by
    have := mul_lt_sq_of_lt (u := a * d) (v := a * c) (mul_pos ha.pos hd.pos)
      (Nat.mul_lt_mul_of_pos_left hcd ha.pos)
    have hmul : (a * c) * (a * d) = a * a * c * d := by ring
    omega
  have hgt_cd : a * a * c * d < (c * d) ^ 2 := by
    have := mul_lt_sq_of_lt (u := c * d) (v := a * a) (mul_pos hc.pos hd.pos) (by nlinarith)
    have hmul : (a * a) * (c * d) = a * a * c * d := by ring
    omega
  have hJ : (((a * a * c * d).primeFactors ×ˢ (a * a * c * d).primeFactors).filter
      fun t => t.1 ^ 2 * t.2 ∣ a * a * c * d ∧ t.1 ^ 4 < a * a * c * d ∧
        (t.1 * t.2) ^ 2 < a * a * c * d) = {(a, c)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, hP, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy⟩, hdvd, hx4, hxy2⟩
      have hx2 : x ^ 2 ∣ a * a * c * d := dvd_trans (dvd_mul_right _ _) hdvd
      rcases hx with hx | hx | hx <;> subst x
      · rcases hy with hy | hy | hy <;> subst y
        · exfalso
          exact not_cube_dvd_mul ha (prime_not_dvd_mul2 ha hc hd
            (Nat.ne_of_lt hac) (by omega)) (by simpa [mul_assoc] using hdvd)
        · exact ⟨rfl, rfl⟩
        · omega
      · exfalso
        have : c ^ 2 ∣ c * (a * a * d) := by simpa [mul_left_comm, mul_comm, mul_assoc] using hx2
        exact not_sq_pow_dvd_mul hc (prime_not_dvd_mul3 hc ha ha hd
          (Nat.ne_of_gt hac) (Nat.ne_of_gt hac) (Nat.ne_of_lt hcd)) this
      · exfalso
        have : d ^ 2 ∣ d * (a * a * c) := by simpa [mul_left_comm, mul_comm, mul_assoc] using hx2
        exact not_sq_pow_dvd_mul hd (prime_not_dvd_mul3 hd ha ha hc
          (by omega) (by omega) (Nat.ne_of_gt hcd)) this
    · rintro ⟨hx, hy⟩
      subst x; subst y
      exact ⟨⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩, ⟨d, by ring⟩, ha4_lt, hsq_ac_lt⟩
  have hH : ((((a * a * c * d).primeFactors ×ˢ (a * a * c * d).primeFactors).filter
      fun t => t.1 ≤ t.2 ∧ t.1 * t.2 ∣ a * a * c * d ∧ (t.1 * t.2) ^ 2 ≤ a * a * c * d).filter
      fun t => t.1 < t.2) = {(a, c)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, hP, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, _, _, hsq⟩, hlt_xy⟩
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> (subst x; subst y)
      · omega
      · exact ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · rintro ⟨hx, hy⟩
      subst x; subst y
      exact ⟨⟨⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩, le_of_lt hac, ⟨a * d, by ring⟩,
        le_of_lt hsq_ac_lt⟩, hac⟩
  rw [hcardP, hH, hJ, Finset.card_singleton]

private lemma case_len4_22 {a c : ℕ} (ha : a.Prime) (hc : c.Prime)
    (hac : a < c) (h5 : a * a * c * c < a ^ 5) :
    GoalProp (a * a * c * c) := by
  apply len4_reduce ha ha hc hc le_rfl (le_of_lt hac) le_rfl h5
  have hP : (a * a * c * c).primeFactors = {a, c} := by
    rw [len4_P ha ha hc hc]; ext x; simp
  have hcardP : (a * a * c * c).primeFactors.card = 2 := by
    rw [hP, Finset.card_pair (Nat.ne_of_lt hac)]
  have hJ : (((a * a * c * c).primeFactors ×ˢ (a * a * c * c).primeFactors).filter
      fun t => t.1 ^ 2 * t.2 ∣ a * a * c * c ∧ t.1 ^ 4 < a * a * c * c ∧
        (t.1 * t.2) ^ 2 < a * a * c * c) = ∅ := by
    rw [hP, Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hxy ⟨hdvd, hx4, hxy2⟩
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hxy
    rcases hxy with ⟨hx, hy⟩
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      (subst x; subst y; dsimp only at hdvd hx4 hxy2)
    · exact not_cube_dvd_mul ha (prime_not_dvd_mul2 ha hc hc
        (Nat.ne_of_lt hac) (Nat.ne_of_lt hac)) (by simpa [mul_assoc] using hdvd)
    · have : (a * c) ^ 2 = a * a * c * c := by ring
      omega
    · have := le_pow4 (le_of_lt hac) (le_of_lt hac) le_rfl
      omega
    · have := le_pow4 (le_of_lt hac) (le_of_lt hac) le_rfl
      omega
  have hH : ((((a * a * c * c).primeFactors ×ˢ (a * a * c * c).primeFactors).filter
      fun t => t.1 ≤ t.2 ∧ t.1 * t.2 ∣ a * a * c * c ∧ (t.1 * t.2) ^ 2 ≤ a * a * c * c).filter
      fun t => t.1 < t.2) = {(a, c)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, hP, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, _, _, _⟩, hlt_xy⟩
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> (subst x; subst y) <;> omega
    · rintro ⟨hx, hy⟩
      subst x; subst y
      exact ⟨⟨⟨Or.inl rfl, Or.inr rfl⟩, le_of_lt hac, ⟨a * c, by ring⟩,
        le_of_eq (by ring)⟩, hac⟩
  rw [hcardP, hH, hJ, Finset.card_singleton, Finset.card_empty]

private lemma case_len4_31 {a d : ℕ} (ha : a.Prime) (hd : d.Prime)
    (had : a < d) (h5 : a * a * a * d < a ^ 5) :
    GoalProp (a * a * a * d) := by
  apply len4_reduce ha ha ha hd le_rfl le_rfl (le_of_lt had) h5
  have hP : (a * a * a * d).primeFactors = {a, d} := by
    rw [len4_P ha ha ha hd]; ext x; simp
  have hcardP : (a * a * a * d).primeFactors.card = 2 := by
    rw [hP, Finset.card_pair (Nat.ne_of_lt had)]
  have ha4_lt : a ^ 4 < a * a * a * d := by
    have := sq_lt_mul_of_lt (u := a * a) (v := a * d) (mul_pos ha.pos ha.pos)
      (Nat.mul_lt_mul_of_pos_left had ha.pos)
    have hmul : (a * a) * (a * d) = a * a * a * d := by ring
    have h4 : a ^ 4 = (a * a) ^ 2 := by ring
    omega
  have hgt_ad : a * a * a * d < (a * d) ^ 2 := by
    have := mul_lt_sq_of_lt (u := a * d) (v := a * a) (mul_pos ha.pos hd.pos)
      (Nat.mul_lt_mul_of_pos_left had ha.pos)
    have hmul : (a * a) * (a * d) = a * a * a * d := by ring
    omega
  have hJ : (((a * a * a * d).primeFactors ×ˢ (a * a * a * d).primeFactors).filter
      fun t => t.1 ^ 2 * t.2 ∣ a * a * a * d ∧ t.1 ^ 4 < a * a * a * d ∧
        (t.1 * t.2) ^ 2 < a * a * a * d) = {(a, a)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, hP, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy⟩, _, hx4, hxy2⟩
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> (subst x; subst y)
      · exact ⟨rfl, rfl⟩
      · omega
      · have := le_pow4 (le_of_lt had) (le_of_lt had) (le_of_lt had); omega
      · have := le_pow4 (le_of_lt had) (le_of_lt had) (le_of_lt had); omega
    · rintro ⟨hx, hy⟩
      subst x; subst y
      refine ⟨⟨Or.inl rfl, Or.inl rfl⟩, ⟨d, by ring⟩, ha4_lt, ?_⟩
      have : (a * a) ^ 2 = a ^ 4 := by ring
      omega
  have hH : ((((a * a * a * d).primeFactors ×ˢ (a * a * a * d).primeFactors).filter
      fun t => t.1 ≤ t.2 ∧ t.1 * t.2 ∣ a * a * a * d ∧ (t.1 * t.2) ^ 2 ≤ a * a * a * d).filter
      fun t => t.1 < t.2) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hmem hlt_xy
    rw [Finset.mem_filter, hP] at hmem
    rcases hmem with ⟨hxy, _, _, hsq⟩
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hxy
    rcases hxy with ⟨hx, hy⟩
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> (subst x; subst y; dsimp only at hsq hlt_xy)
    · omega
    · omega
    · omega
    · omega
  rw [hcardP, hH, hJ, Finset.card_empty, Finset.card_singleton]

private lemma case_len4_4 {a : ℕ} (ha : a.Prime) (h5 : a * a * a * a < a ^ 5) :
    GoalProp (a * a * a * a) := by
  apply len4_reduce ha ha ha ha le_rfl le_rfl le_rfl h5
  have hP : (a * a * a * a).primeFactors = {a} := by
    rw [len4_P ha ha ha ha]; ext x; simp
  have hcardP : (a * a * a * a).primeFactors.card = 1 := by
    rw [hP, Finset.card_singleton]
  have hJ : (((a * a * a * a).primeFactors ×ˢ (a * a * a * a).primeFactors).filter
      fun t => t.1 ^ 2 * t.2 ∣ a * a * a * a ∧ t.1 ^ 4 < a * a * a * a ∧
        (t.1 * t.2) ^ 2 < a * a * a * a) = ∅ := by
    rw [hP, Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hxy ⟨_, hx4, _⟩
    simp only [Finset.mem_product, Finset.mem_singleton] at hxy
    rcases hxy with ⟨hx, hy⟩
    subst x; subst y; dsimp only at hx4
    have : a ^ 4 = a * a * a * a := by ring
    omega
  have hH : ((((a * a * a * a).primeFactors ×ˢ (a * a * a * a).primeFactors).filter
      fun t => t.1 ≤ t.2 ∧ t.1 * t.2 ∣ a * a * a * a ∧ (t.1 * t.2) ^ 2 ≤ a * a * a * a).filter
      fun t => t.1 < t.2) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hmem hlt_xy
    rw [Finset.mem_filter, hP] at hmem
    simp only [Finset.mem_product, Finset.mem_singleton] at hmem
    rcases hmem.1 with ⟨hx, hy⟩
    subst x; subst y; dsimp only at hlt_xy
    omega
  rw [hcardP, hH, hJ, Finset.card_empty]

private lemma case_len4 {a b c d : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (h5 : a * b * c * d < a ^ 5) :
    GoalProp (a * b * c * d) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt <;>
    rcases eq_or_lt_of_le hbc with rfl | hbc_lt <;>
    rcases eq_or_lt_of_le hcd with rfl | hcd_lt
  · exact case_len4_4 ha h5
  · exact case_len4_31 ha hd hcd_lt h5
  · exact case_len4_22 ha hc hbc_lt h5
  · exact case_len4_211 ha hc hd hbc_lt hcd_lt h5
  · exact case_len4_13 ha hb hab_lt h5
  · exact case_len4_121 ha hb hd hab_lt hcd_lt h5
  · exact case_len4_112 ha hb hc hab_lt hbc_lt h5
  · exact case_len4_1111 ha hb hc hd hab_lt hbc_lt hcd_lt h5

private lemma prod_ge_pow_length (L : List ℕ) (m : ℕ) (hm : ∀ x ∈ L, m ≤ x) :
    m ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    have hx : m ≤ x := hm x (List.mem_cons_self ..)
    have hxs : m ^ xs.length ≤ xs.prod := ih (fun y hy => hm y (List.mem_cons_of_mem _ hy))
    exact Nat.mul_le_mul hx hxs

private lemma main_goal (q : ℕ) (hq : 1 < q) (h5 : ∀ p ∈ q.primeFactors, q < p ^ 5) :
    GoalProp q := by
  have hq0 : q ≠ 0 := by omega
  let L := q.primeFactorsList
  have hprod : L.prod = q := Nat.prod_primeFactorsList hq0
  have hprime : ∀ p ∈ L, p.Prime := fun p hp => Nat.prime_of_mem_primeFactorsList hp
  have hpw : L.Pairwise (· ≤ ·) := (Nat.primeFactorsList_sorted q).pairwise
  have hmem_pf : ∀ p ∈ L, p ∈ q.primeFactors := fun p hp =>
    (Nat.mem_primeFactorsList hq0).mp hp |> fun h =>
      Nat.mem_primeFactors.mpr ⟨h.1, h.2, hq0⟩
  match hL : L with
  | [] =>
    simp at hprod
    omega
  | [a] =>
    simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
    have ha : a.Prime := hprime a (by simp)
    rw [← hprod]
    exact case_len1 ha
  | [a, b] =>
    simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
    have ha : a.Prime := hprime a (by simp)
    have hb : b.Prime := hprime b (by simp)
    have hab : a ≤ b := (List.pairwise_cons.mp hpw).1 b (by simp)
    rw [← hprod]
    exact case_len2 ha hb hab
  | [a, b, c] =>
    have hq_eq : a * b * c = q := by simpa [List.prod_cons, mul_assoc] using hprod
    have ha : a.Prime := hprime a (by simp)
    have hb : b.Prime := hprime b (by simp)
    have hc : c.Prime := hprime c (by simp)
    have hpw1 := List.pairwise_cons.mp hpw
    have hab : a ≤ b := hpw1.1 b (by simp)
    have hbc : b ≤ c := (List.pairwise_cons.mp hpw1.2).1 c (by simp)
    rw [← hq_eq]
    by_cases habc : a * b ≤ c
    · exact case_len3_le ha hb hc hab hbc habc
    · exact case_len3_gt ha hb hc hab hbc (Nat.lt_of_not_ge habc)
  | [a, b, c, d] =>
    have hq_eq : a * b * c * d = q := by simpa [List.prod_cons, mul_assoc] using hprod
    have ha : a.Prime := hprime a (by simp)
    have hb : b.Prime := hprime b (by simp)
    have hc : c.Prime := hprime c (by simp)
    have hd : d.Prime := hprime d (by simp)
    have hpw1 := List.pairwise_cons.mp hpw
    have hpw2 := List.pairwise_cons.mp hpw1.2
    have hpw3 := List.pairwise_cons.mp hpw2.2
    have hab : a ≤ b := hpw1.1 b (by simp)
    have hbc : b ≤ c := hpw2.1 c (by simp)
    have hcd : c ≤ d := hpw3.1 d (by simp)
    have ha5 : a * b * c * d < a ^ 5 := by
      rw [hq_eq]
      exact h5 a (hmem_pf a (by simp))
    rw [← hq_eq]
    exact case_len4 ha hb hc hd hab hbc hcd ha5
  | a :: b :: c :: d :: e :: rest =>
    exfalso
    have ha_le : ∀ x ∈ (a :: b :: c :: d :: e :: rest), a ≤ x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htail
      · exact le_rfl
      · exact (List.pairwise_cons.mp hpw).1 x htail
    have hpow : a ^ (a :: b :: c :: d :: e :: rest).length ≤ q := by
      rw [← hprod]
      exact prod_ge_pow_length (a :: b :: c :: d :: e :: rest) a ha_le
    have ha_pos : 1 ≤ a := (hprime a (by simp)).one_le
    have hlen : 5 ≤ (a :: b :: c :: d :: e :: rest).length := by simp
    have ha5_le : a ^ 5 ≤ a ^ (a :: b :: c :: d :: e :: rest).length :=
      Nat.pow_le_pow_right ha_pos hlen
    have ha5_lt : q < a ^ 5 := h5 a (hmem_pf a (by simp))
    omega

end Hpz77vRepairAux

theorem Conjectures.Goldbach.Hpz77vRepair : (by
  classical
  exact
    ∀ q : ℕ, 1 < q → (∀ p ∈ q.primeFactors, q < p^5) →
      let P := q.primeFactors
      let D := P ×ˢ P
      let X := (D.filter fun t => t.1^3 ≤ q ∧ q < t.2^3 ∧ t.2^2 ≤ q).card
      let B := D.filter fun t => t.1 ≤ t.2 ∧ t.1*t.2 ∣ q ∧ (t.1*t.2)^2 ≤ q
      let V := (P.filter fun p => p^2 ≤ q).card
      let H := (B.filter fun t => t.1 < t.2).card
      let J := (D.filter fun t => t.1^2*t.2 ∣ q ∧ t.1^4 < q ∧ (t.1*t.2)^2 < q).card
      1 + H + (if B = ∅ then X else 0) + J = V + (if Nat.Prime q then 1 else 0)) := by
  classical
  intro q hq h5
  exact Hpz77vRepairAux.main_goal q hq h5
