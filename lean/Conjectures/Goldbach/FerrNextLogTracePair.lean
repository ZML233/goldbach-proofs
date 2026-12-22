import Mathlib
set_option maxHeartbeats 1200000 in

theorem Conjectures.Goldbach.FerrNextLogTracePair : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let w := fun a : (ZMod N)ˣ => if (a : ZMod N).val.Prime then Real.log ((a : ZMod N).val : ℝ) else 0
    let F := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (w a : ℂ) * χ (a : ZMod N)
    let T := fun η : DirichletCharacter ℂ N => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * F (χ * η)
    let d := (N.totient : ℝ)
    ∀ η : DirichletCharacter ℂ N, T η = (d : ℂ) * ∑ a : (ZMod N)ˣ, ((w a * w (-a) : ℝ) : ℂ) * η (a : ZMod N)) := by
  classical
  intro N inst hn he w F T d
  let f := fun a : (ZMod N)ˣ => (w a : ℂ)
  have ort (a b : (ZMod N)ˣ) : (∑ χ : DirichletCharacter ℂ N, star (χ (a:ZMod N)) * χ (b:ZMod N)) = if a = b then (N.totient : ℂ) else 0 := by
    simpa only [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit, Units.val_inj] using DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit (b:ZMod N)
  have trace (η : DirichletCharacter ℂ N) : T η = (N.totient : ℂ) * ∑ a : (ZMod N)ˣ, f a * f (-a) * η (a : ZMod N) := by
    change (∑ χ : DirichletCharacter ℂ N, χ (-1)*star (F χ)*(∑ b : (ZMod N)ˣ, f b * (χ*η) (b:ZMod N))) = _
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    change (∑ χ : DirichletCharacter ℂ N, χ (-1)*star (∑ a : (ZMod N)ˣ, f a * χ (a:ZMod N)) * (f b * (χ*η) (b:ZMod N))) = _
    simp only [star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    trans ∑ a : (ZMod N)ˣ, (f b*f a*η (b:ZMod N)) * (∑ χ : DirichletCharacter ℂ N, star (χ (a:ZMod N)) * χ ((↑(-b)):ZMod N))
    · apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      have hf : star (f a) = f a := by simp [f]
      have neg : χ ((↑(-b)):ZMod N)=χ (-1)*χ (b:ZMod N) := by rw [←map_mul]; simp
      rw [hf, MulChar.mul_apply, neg]
      ring
    · simp only [ort]; simp <;> ring
  intro η
  simpa [f,d] using trace η
