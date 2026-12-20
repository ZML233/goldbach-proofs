import Mathlib.Tactic

theorem Conjectures.Goldbach.Hpy25mRayBalance : (by
  classical
  exact
    ∀ (a b c : ℚ), 0 < a → 0 < b → c < 0 →
      let q := fun s : ℚ => a*s^2 + 2*c*s*(1-s) + b*(1-s)^2
      let t := (b-c)/(a+b-2*c)
      0 < t ∧ t < 1 ∧ t*a+(1-t)*c = q t ∧ t*c+(1-t)*b = q t ∧
        (∀ s : ℚ, s ≠ t → q t < q s) ∧
        (0 < q t → 1/a + 1/b < 1/q t)) := by
  classical
  intro a b c ha hb hc
  dsimp only
  set D : ℚ := a + b - 2*c with hDdef
  have hD : 0 < D := by
    rw [hDdef]
    linarith
  set t : ℚ := (b - c) / D with htdef
  let q : ℚ → ℚ := fun s => a*s^2 + 2*c*s*(1-s) + b*(1-s)^2
  let M : ℚ := a*b - c^2
  change 0 < t ∧ t < 1 ∧ t*a + (1-t)*c = q t ∧
    t*c + (1-t)*b = q t ∧
    (∀ s : ℚ, s ≠ t → q t < q s) ∧
    (0 < q t → 1/a + 1/b < 1/q t)
  have hbc : 0 < b - c := by linarith
  have ht0 : 0 < t := by
    rw [htdef]
    exact div_pos hbc hD
  have ht1 : t < 1 := by
    rw [htdef, div_lt_one hD]
    linarith
  have hq_t : q t = M / D := by
    simp only [q, htdef, M]
    field_simp [hD.ne']
    rw [hDdef]
    ring
  have hqa : t*a + (1-t)*c = M / D := by
    simp only [htdef, M]
    field_simp [hD.ne']
    rw [hDdef]
    ring
  have hqb : t*c + (1-t)*b = M / D := by
    simp only [htdef, M]
    field_simp [hD.ne']
    rw [hDdef]
    ring
  have hquad : ∀ s : ℚ, q s = D * (s - t)^2 + M / D := by
    intro s
    simp only [q, htdef, M]
    field_simp [hD.ne']
    rw [hDdef]
    ring
  have hmin : ∀ s : ℚ, s ≠ t → q t < q s := by
    intro s hs
    rw [hq_t, hquad s]
    have hsq : 0 < (s - t)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hs)
    have hprod : 0 < D * (s - t)^2 := mul_pos hD hsq
    linarith
  have hrecip : 0 < q t → 1/a + 1/b < 1/q t := by
    intro hqt
    have hMpos : 0 < M := by
      have hpos : 0 < (M / D) * D := by
        rw [← hq_t]
        exact mul_pos hqt hD
      have hmul : (M / D) * D = M := by
        field_simp [hD.ne']
      linarith
    have hDgt : a + b < D := by
      rw [hDdef]
      linarith
    have hc2 : 0 < c^2 := sq_pos_of_ne_zero (ne_of_lt hc)
    have hMlt : M < a*b := by
      simp only [M]
      linarith
    have habpos : 0 < a*b := mul_pos ha hb
    rw [hq_t]
    field_simp [ha.ne', hb.ne', hD.ne', hMpos.ne']
    nlinarith
  exact ⟨ht0, ht1, by rw [hqa, hq_t], by rw [hqb, hq_t], hmin, hrecip⟩
