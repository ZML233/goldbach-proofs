import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz59mReadings : (by
  classical
  exact
    ∀ (I : Finset ℚ) (a b c : ℚ) (f g : ℚ → ℚ),
      (∀ x ∈ I, 0 ≤ x) → 0 < a → a < b → b < c →
      let D := fun x => (a+x)*(b+x)*(c+x)
      let R := fun (w : ℚ → ℚ) (u : ℚ) => ∑ x ∈ I, w x * D x * u / (u+x)
      let M := fun (w : ℚ → ℚ) (k : ℕ) => ∑ x ∈ I, w x * x^k
      (R f a = R g a ∧ R f b = R g b ∧ R f c = R g c ↔
        M f 0 = M g 0 ∧ M f 1 = M g 1 ∧ M f 2 = M g 2)) := by
  classical
  intro I a b c f g hx ha hab hbc
  dsimp only
  let D : ℚ → ℚ := fun x => (a+x)*(b+x)*(c+x)
  let R : (ℚ → ℚ) → ℚ → ℚ := fun w u => ∑ x ∈ I, w x * D x * u / (u+x)
  let M : (ℚ → ℚ) → ℕ → ℚ := fun w k => ∑ x ∈ I, w x * x^k
  change (R f a = R g a ∧ R f b = R g b ∧ R f c = R g c ↔
    M f 0 = M g 0 ∧ M f 1 = M g 1 ∧ M f 2 = M g 2)
  let m0 : ℚ := ∑ x ∈ I, (f x - g x)
  let m1 : ℚ := ∑ x ∈ I, (f x - g x) * x
  let m2 : ℚ := ∑ x ∈ I, (f x - g x) * x^2
  have hM0 : M f 0 - M g 0 = m0 := by
    simp only [M, m0]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hM1 : M f 1 - M g 1 = m1 := by
    simp only [M, m1, pow_one]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hM2 : M f 2 - M g 2 = m2 := by
    simp only [M, m2]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hexp : ∀ (u v w : ℚ), (∑ x ∈ I, (f x - g x) * ((v+x)*(w+x))) =
      v*w*m0 + (v+w)*m1 + m2 := by
    intro u v w
    have h1 : ∀ x ∈ I, (f x - g x) * ((v+x)*(w+x)) =
        (v*w)*(f x - g x) + (v+w)*((f x - g x)*x) + (f x - g x)*x^2 := by
      intro x _
      ring
    rw [Finset.sum_congr rfl h1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hRa : ∑ x ∈ I, (f x - g x) * D x * a / (a + x) = a * (b*c*m0 + (b+c)*m1 + m2) := by
    have h1 : ∀ x ∈ I, (f x - g x) * D x * a / (a + x) =
        a * ((f x - g x) * ((b+x)*(c+x))) := by
      intro x hxi
      have hpos : 0 < a + x := by linarith [hx x hxi]
      have hne : a + x ≠ 0 := ne_of_gt hpos
      simp only [D]
      field_simp
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hexp a b c]
  have hRb : ∑ x ∈ I, (f x - g x) * D x * b / (b + x) = b * (a*c*m0 + (a+c)*m1 + m2) := by
    have h1 : ∀ x ∈ I, (f x - g x) * D x * b / (b + x) =
        b * ((f x - g x) * ((a+x)*(c+x))) := by
      intro x hxi
      have hpos : 0 < b + x := by linarith [hx x hxi, ha, hab]
      have hne : b + x ≠ 0 := ne_of_gt hpos
      simp only [D]
      field_simp
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hexp b a c]
  have hRc : ∑ x ∈ I, (f x - g x) * D x * c / (c + x) = c * (a*b*m0 + (a+b)*m1 + m2) := by
    have h1 : ∀ x ∈ I, (f x - g x) * D x * c / (c + x) =
        c * ((f x - g x) * ((a+x)*(b+x))) := by
      intro x hxi
      have hpos : 0 < c + x := by linarith [hx x hxi, ha, hab, hbc]
      have hne : c + x ≠ 0 := ne_of_gt hpos
      simp only [D]
      field_simp
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hexp c a b]
  have hdiff : ∀ u : ℚ, u ≠ 0 → R f u - R g u = ∑ x ∈ I, (f x - g x) * D x * u / (u + x) := by
    intro u hu
    simp only [R]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := by linarith
  have hc0 : c ≠ 0 := by linarith
  constructor
  · intro ⟨h1, h2, h3⟩
    have e1a : R f a - R g a = 0 := by rw [h1, sub_self]
    have e1b : R f b - R g b = 0 := by rw [h2, sub_self]
    have e1c : R f c - R g c = 0 := by rw [h3, sub_self]
    have eq1 : b*c*m0 + (b+c)*m1 + m2 = 0 := by
      have h : ∑ x ∈ I, (f x - g x) * D x * a / (a + x) = 0 := by
        rw [← hdiff a ha0]; exact e1a
      rw [hRa] at h
      rcases mul_eq_zero.mp h with h0 | h0
      · exact absurd h0 ha0
      · exact h0
    have eq2 : a*c*m0 + (a+c)*m1 + m2 = 0 := by
      have h : ∑ x ∈ I, (f x - g x) * D x * b / (b + x) = 0 := by
        rw [← hdiff b hb0]; exact e1b
      rw [hRb] at h
      rcases mul_eq_zero.mp h with h0 | h0
      · exact absurd h0 hb0
      · exact h0
    have eq3 : a*b*m0 + (a+b)*m1 + m2 = 0 := by
      have h : ∑ x ∈ I, (f x - g x) * D x * c / (c + x) = 0 := by
        rw [← hdiff c hc0]; exact e1c
      rw [hRc] at h
      rcases mul_eq_zero.mp h with h0 | h0
      · exact absurd h0 hc0
      · exact h0
    have s1 : c * m0 + m1 = 0 := by
      have h : (b*c*m0 + (b+c)*m1 + m2) - (a*c*m0 + (a+c)*m1 + m2) = 0 := by
        rw [eq1, eq2, sub_self]
      have hf : (b - a) * (c * m0 + m1) = 0 := by
        have hh : (b*c*m0 + (b+c)*m1 + m2) - (a*c*m0 + (a+c)*m1 + m2) = (b - a) * (c * m0 + m1) := by
          ring
        rw [hh] at h
        exact h
      rcases mul_eq_zero.mp hf with h0 | h0
      · exact absurd h0 (by linarith)
      · exact h0
    have s2 : a * m0 + m1 = 0 := by
      have h : (a*c*m0 + (a+c)*m1 + m2) - (a*b*m0 + (a+b)*m1 + m2) = 0 := by
        rw [eq2, eq3, sub_self]
      have hf : (c - b) * (a * m0 + m1) = 0 := by
        have hh : (a*c*m0 + (a+c)*m1 + m2) - (a*b*m0 + (a+b)*m1 + m2) = (c - b) * (a * m0 + m1) := by
          ring
        rw [hh] at h
        exact h
      rcases mul_eq_zero.mp hf with h0 | h0
      · exact absurd h0 (by linarith)
      · exact h0
    have hz0 : m0 = 0 := by
      have h : (c - a) * m0 = 0 := by linarith [s1, s2]
      rcases mul_eq_zero.mp h with h0 | h0
      · exact absurd h0 (by linarith)
      · exact h0
    have hz1 : m1 = 0 := by
      have h := s2
      rw [hz0] at h
      simpa using h
    have hz2 : m2 = 0 := by
      have h := eq1
      rw [hz0, hz1] at h
      simpa using h
    exact ⟨by linarith [hM0, hz0], by linarith [hM1, hz1], by linarith [hM2, hz2]⟩
  · intro ⟨h1, h2, h3⟩
    have z0 : m0 = 0 := by linarith [hM0, h1]
    have z1 : m1 = 0 := by linarith [hM1, h2]
    have z2 : m2 = 0 := by linarith [hM2, h3]
    have ea : ∑ x ∈ I, (f x - g x) * D x * a / (a + x) = 0 := by
      rw [hRa, z0, z1, z2]
      ring
    have eb : ∑ x ∈ I, (f x - g x) * D x * b / (b + x) = 0 := by
      rw [hRb, z0, z1, z2]
      ring
    have ec : ∑ x ∈ I, (f x - g x) * D x * c / (c + x) = 0 := by
      rw [hRc, z0, z1, z2]
      ring
    refine ⟨?_, ?_, ?_⟩
    · have h : R f a - R g a = 0 := by rw [hdiff a ha0, ea]
      linarith
    · have h : R f b - R g b = 0 := by rw [hdiff b hb0, eb]
      linarith
    · have h : R f c - R g c = 0 := by rw [hdiff c hc0, ec]
      linarith
