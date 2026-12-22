import Mathlib

theorem Conjectures.Bsd.ClosureIntegralOfLoc : (by classical exact ∀ {x : ℂ}, (∀ p : Nat.Primes, ∃ a : ℤ, ¬ (p.val : ℤ) ∣ a ∧ IsIntegral ℤ ((a : ℂ) * x)) → IsIntegral ℤ x) := by
  intro x h
  let S : Ideal ℤ := ⟨⟨⟨{a : ℤ | IsIntegral ℤ ((a : ℂ)*x)}, by
    intro a b ha hb
    change IsIntegral ℤ (((a+b : ℤ) : ℂ)*x)
    rw [Int.cast_add,add_mul]
    exact IsIntegral.add ha hb⟩,by simp; exact isIntegral_zero⟩,by
    intro c a ha
    change IsIntegral ℤ (((c*a : ℤ) : ℂ)*x)
    rw [Int.cast_mul,mul_assoc]
    exact (isIntegral_intCast c).mul ha⟩
  let d := Submodule.IsPrincipal.generator S
  have he : d.natAbs = 1 := by
    by_contra hn
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨a,ha,hi⟩ := h ⟨p,hp⟩
    exact ha ((Int.natCast_dvd.mpr hd).trans
      ((Submodule.IsPrincipal.mem_iff_generator_dvd S).mp hi))
  have one : (1 : ℤ) ∈ S := by
    rw [Submodule.IsPrincipal.mem_iff_generator_dvd]
    change d ∣ 1
    rcases show d = 1 ∨ d = -1 by omega with h|h <;> simp [h]
  change IsIntegral ℤ (((1 : ℤ) : ℂ)*x) at one
  simpa using one
