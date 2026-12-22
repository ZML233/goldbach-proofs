import Mathlib

open WeierstrassCurve in
theorem Conjectures.Bsd.ClosureRcAHwExistsShort : (by classical exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ (W : WeierstrassCurve ℤ), W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0 ∧ W.Δ ≠ 0 ∧ ∃ c : WeierstrassCurve.VariableChange ℚ, c • E = W.map (Int.castRingHom ℚ)) := by
  intro E _
  letI : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  letI : Invertible (3 : ℚ) := invertibleOfNonzero (by norm_num)
  obtain ⟨u,h⟩ := E.exists_variableChange_isShortNF
  let V := u • E
  let a := V.a₄
  let b := V.a₆
  let w : WeierstrassCurve ℤ := ⟨0,0,0,
    a.num * a.den^3 * b.den^4, b.num * b.den^5 * a.den^6⟩
  have d : (a.den:ℚ)*b.den ≠ 0 :=
    mul_ne_zero (by exact_mod_cast a.den_ne_zero) (by exact_mod_cast b.den_ne_zero)
  let v : WeierstrassCurve.VariableChange ℚ := ⟨(Units.mk0 _ d)⁻¹,0,0,0⟩
  have cmp : (v*u) • E = w.map (Int.castRingHom ℚ) := by
    rw [mul_smul]
    change v • V = _
    have one : V.a₁ = 0 := h.a₁
    have two : V.a₂ = 0 := h.a₂
    have three : V.a₃ = 0 := h.a₃
    apply WeierstrassCurve.ext
    · simp [variableChange_a₁,v,w,one]
    · simp [variableChange_a₂,v,w,two]
    · simp [variableChange_a₃,v,w,three]
    · simp [variableChange_a₄,v,w]
      rw [← Rat.mul_den_eq_num]
      unfold a
      ring
    · simp [variableChange_a₆,v,w]
      rw [← Rat.mul_den_eq_num]
      unfold b
      ring
  refine ⟨w,rfl,rfl,rfl,?_,v*u,cmp⟩
  intro z
  have e := congrArg WeierstrassCurve.Δ cmp
  rw [map_Δ,z,map_zero,variableChange_Δ] at e
  exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) E.isUnit_Δ.ne_zero e
