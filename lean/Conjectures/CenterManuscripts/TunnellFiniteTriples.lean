import Mathlib

theorem Conjectures.CenterManuscripts.TunnellFiniteTriples : (by
  classical
  exact ∀ (m t u : ℤ), 0 < t → 0 < u → {p : ℤ × ℤ × ℤ | p.1^2+t*p.2.1^2+u*p.2.2^2=m}.Finite) := by
  intro m t u ht hu
  have box (a : ℤ) (ha : a^2 ≤ m) : a ∈ Set.Icc (-m) m := by
    have hm : 0 ≤ m := (sq_nonneg a).trans ha
    constructor
    · by_contra! h
      have ha' : a ≤ -1 := by omega
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (show a ≤ 0 by omega) (show a+1 ≤ 0 by omega)]
    · by_contra! h
      have ha' : 1 ≤ a := by omega
      nlinarith [mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ a-1 by omega)]
  have f := Set.finite_Icc (-m) m
  apply (f.prod (f.prod f)).subset
  rintro ⟨x,y,z⟩ h
  change x^2 + t*y^2 + u*z^2 = m at h
  have hy : y^2 ≤ t*y^2 := le_mul_of_one_le_left (sq_nonneg y) (by omega)
  have hz : z^2 ≤ u*z^2 := le_mul_of_one_le_left (sq_nonneg z) (by omega)
  have hx0 := sq_nonneg x
  have hy0 := sq_nonneg y
  have hz0 := sq_nonneg z
  exact ⟨box x (by omega), box y (by omega), box z (by omega)⟩
