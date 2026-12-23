import Mathlib
import Conjectures.Goldbach.ZpFactorGap

theorem Conjectures.Goldbach.ExplorepANegativeIndex : (by
  classical
  exact
    ∀ N : ℕ, 8 ≤ N → Even N →
    let A := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N ∧ (N-m).Prime ∧ (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
    let x := fun m : ℕ => Real.log (m.minFac : ℝ) / Real.log (m : ℝ)
    let B := A.filter (fun m => m.Prime)
    let G := fun (f g : ℝ → ℝ) => ∑ m ∈ A, (1-2*x m)*f (x m)*g (x m)
    ∀ f g : ℝ → ℝ, G f f < 0 → (G f g)^2 ≥ G f f * G g g ∧ B.Nonempty) := by
  classical
  intro N hN _ A x B G f g hf
  have nn (u : ℝ → ℝ) (hu : ∀ m ∈ A, m.Prime → u 1 = 0) : 0 ≤ G u u := by
    apply Finset.sum_nonneg
    intro m hm
    have h : N ≤ 4*m := (Finset.mem_filter.mp hm).2.1
    have fac := Conjectures.Goldbach.ZpFactorGap m (by omega)
    by_cases hp : m.Prime
    · have hx : x m = 1 := fac.1 hp
      simp [hx, hu m hm hp]
    · have hx : x m ≤ 1/2 := (fac.2 hp).2.1
      rw [mul_assoc]
      exact mul_nonneg (by linarith) (mul_self_nonneg _)
  have hf1 : f 1 ≠ 0 := fun h => hf.not_ge (nn f (fun _ _ _ => h))
  constructor
  · let u := fun t => f 1 * g t - g 1 * f t
    have h := nn u (fun _ _ _ => by simp [u, mul_comm])
    have he : G u u = (f 1)^2 * G g g - 2 * f 1 * g 1 * G f g + (g 1)^2 * G f f := by
      unfold G
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      unfold u
      ring
    rw [he] at h
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hf1)
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg hf.le h,
      sq_nonneg (f 1 * G f g - g 1 * G f f)]
  · by_contra hb
    apply hf.not_ge
    apply nn
    intro m hm hp
    exact (hb ⟨m, Finset.mem_filter.mpr ⟨hm,hp⟩⟩).elim
