import Mathlib

theorem Conjectures.Bsd.ClosureEllDoubleDomainPoly : (by classical exact ∀ {R : Type*} [CommRing R] [IsDomain R] {p : Polynomial R}, Odd p.natDegree → IsDomain (QuadraticAlgebra (Polynomial R) p 0)) := by
  intro R _ _ p hp
  have hp0 : p ≠ 0 := by
    rintro rfl
    simpa using hp
  have detect (x : QuadraticAlgebra (Polynomial R) p 0)
      (h : QuadraticAlgebra.norm x = 0) : x = 0 := by
    rw [QuadraticAlgebra.norm_def, zero_mul,zero_mul,add_zero,sub_eq_zero,
      mul_assoc p,← sq,← sq] at h
    by_cases hi : x.im = 0
    · rw [hi, zero_pow (by decide : 2 ≠ 0),mul_zero] at h
      exact QuadraticAlgebra.ext_iff.mpr ⟨sq_eq_zero_iff.mp h,hi⟩
    have hd := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_mul hp0 (pow_ne_zero _ hi),
      Polynomial.natDegree_pow,Polynomial.natDegree_pow] at hd
    obtain ⟨k,hk⟩ := hp
    omega
  haveI : NoZeroDivisors (QuadraticAlgebra (Polynomial R) p 0) := by
    refine ⟨fun {a b} hab => ?_⟩
    have h := congrArg QuadraticAlgebra.norm hab
    rw [map_mul] at h
    have he : QuadraticAlgebra.norm (0 : QuadraticAlgebra (Polynomial R) p 0) = 0 := by
      rw [QuadraticAlgebra.norm_def]
      change (0 : Polynomial R) * 0 + 0 * 0 * 0 - p * 0 * 0 = 0
      simp
    rw [he,mul_eq_zero] at h
    exact h.imp (detect a) (detect b)
  exact NoZeroDivisors.to_isDomain _
