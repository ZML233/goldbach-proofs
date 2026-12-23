import Mathlib

theorem Conjectures.CenterManuscripts.FieldCircleAtThree : (by
  classical
  exact let A := fun x : ℚ => ∃ n : ℕ, ∃ z : ℤ, x = (z:ℚ)/3^n; ∀ x y : ℚ, (A x ∧ A y ∧ x^2+y^2=1) ↔ ((x=0 ∧ (y=1 ∨ y= -1)) ∨ (y=0 ∧ (x=1 ∨ x= -1)))) := by
  intro A x y
  constructor
  · rintro ⟨⟨m,a,rfl⟩,⟨n,b,rfl⟩,h⟩
    have step : ∀ k : ℕ, ∀ u v : ℤ, u^2 + v^2 = (3^k)^2 →
        (u = 0 ∧ (v = 3^k ∨ v = -(3^k))) ∨ (v = 0 ∧ (u = 3^k ∨ u = -(3^k))) := by
      intro k
      induction k with
      | zero =>
        intro u v e
        rw [pow_zero, one_pow] at e
        have hu : u = 0 ∨ u = 1 ∨ u = -1 := by
          have : -1 ≤ u ∧ u ≤ 1 := by constructor <;> nlinarith [sq_nonneg v]
          omega
        rcases hu with rfl|rfl|rfl
        · left
          exact ⟨rfl, sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using e)⟩
        · exact Or.inr ⟨by nlinarith, Or.inl (by simp)⟩
        · exact Or.inr ⟨by nlinarith, Or.inr (by simp)⟩
      | succ k ih =>
        intro u v e
        rw [pow_succ (3 : ℤ) k] at e
        have mod3 : ∀ s t : ZMod 3, s^2 + t^2 = 0 → s = 0 ∧ t = 0 := by decide
        have hz := mod3 u v (by exact_mod_cast (show (u : ZMod 3)^2 + (v : ZMod 3)^2 = 0 by
          have hh := congrArg (fun z : ℤ => (z : ZMod 3)) e
          push_cast at hh
          simpa [show (3 : ZMod 3) = 0 by decide] using hh))
        obtain ⟨c, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u 3).mp hz.1
        obtain ⟨d, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd v 3).mp hz.2
        rw [pow_succ (3 : ℤ) k]
        norm_num at e
        have hh := ih c d (by nlinarith only [e])
        omega
    have hi : (a * 3^n)^2 + (b * 3^m)^2 = ((3:ℤ)^(m+n))^2 := by
      have e : ((a:ℚ) * 3^n)^2 + ((b:ℚ) * 3^m)^2 = ((3:ℚ)^(m+n))^2 := by
        rw [pow_add]
        field_simp at h
        nlinarith
      exact_mod_cast e
    have f := step _ _ _ hi
    rw [pow_add] at f
    rcases f with ⟨ha,hb|hb⟩|⟨hb,ha|ha⟩
    all_goals
      have ha' := congrArg (fun z : ℤ => (z : ℚ)) ha
      have hb' := congrArg (fun z : ℤ => (z : ℚ)) hb
      push_cast at ha' hb'
      field_simp
      grind
  · have z : A 0 := ⟨0,0,by norm_num⟩
    have o : A 1 := ⟨0,1,by norm_num⟩
    have m : A (-1) := ⟨0,-1,by norm_num⟩
    rintro (⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩) <;> simp [z,o,m]
