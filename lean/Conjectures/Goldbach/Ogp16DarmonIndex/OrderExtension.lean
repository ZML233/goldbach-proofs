import Conjectures.Goldbach.Ogp16DarmonIndex.RealBase

noncomputable section
namespace RM
open NumberField
variable {κ : Type} [Fintype κ] [DecidableEq κ] {L : Type} [Field L] [NumberField L]
    {j : Matrix κ κ ℝ} {R : Subring (RingOfIntegers L)}

-- A full order supplies integral numerators with ordinary positive denominators.
theorem full_clear (h : Full R) (x : L) :
    ∃ n : ℕ, 0 < n ∧ ∃ r : R, n • x = algebraMap R L r := by
  obtain ⟨d, hd, hh⟩ := h
  have hx : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ L).mpr (.of_finite ℚ x)
  obtain ⟨m, s, hm, he⟩ := hx.exists_nsmul_eq (RingOfIntegers L)
  refine ⟨d * m, Nat.mul_pos hd (Nat.pos_of_ne_zero hm), ⟨d • s, hh s⟩, ?_⟩
  change (d * m) • x = algebraMap (RingOfIntegers L) L (d • s)
  rw [mul_smul, he, map_nsmul]

-- The target need not be commutative. Cross multiplication makes the value
-- independent of the denominator chosen for each element of L.
theorem full_extension {B : Type} [Ring B] [Algebra ℚ B] (h : Full R) (f : R →+* B) :
    ∃ φ : L →ₐ[ℚ] B, ∀ r : R, φ (algebraMap R L r) = f r := by
  choose n hn r hr using full_clear h
  let g : L → B := fun x ↦ ((n x : ℚ)⁻¹) • f (r x)
  have cancelB {m : ℕ} (hm : m ≠ 0) : ∀ {a b : B}, m • a = m • b → a = b := by
    intro a b hEq
    have hj := smul_right_injective B (show (m : ℚ) ≠ 0 by exact_mod_cast hm)
    exact hj (by simpa only [Nat.cast_smul_eq_nsmul] using hEq)
  have spec (x : L) (m : ℕ) (a : R) (e : m • x = algebraMap R L a) : m • g x = f a := by
    have hr' : m • r x = n x • a := by
      apply FaithfulSMul.algebraMap_injective R L
      rw [map_nsmul, map_nsmul, ← hr, ← e, smul_comm]
    have hx : (n x : ℚ) ≠ 0 := by exact_mod_cast (hn x).ne'
    have hg : n x • g x = f (r x) := by
      dsimp only [g]
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ hx]
    apply cancelB (hn x).ne'
    rw [smul_comm, hg, ← map_nsmul, hr', map_nsmul]
  have ext (a : R) : g (algebraMap R L a) = f a := by
    simpa only [one_smul] using spec (algebraMap R L a) 1 a (one_smul _ _)
  let F : L →+* B :=
    { toFun := g
      map_zero' := by simpa only [map_zero] using ext 0
      map_one' := by simpa only [map_one] using ext 1
      map_add' := by
        intro x y
        apply cancelB (Nat.mul_pos (hn x) (hn y)).ne'
        have he : (n x * n y) • (x + y) = algebraMap R L (n y • r x + n x • r y) := by
          rw [smul_add, map_add, map_nsmul, map_nsmul, ← hr, ← hr, mul_smul, mul_smul,
            smul_comm (n x) (n y) x]
        rw [spec _ _ _ he, map_add, map_nsmul, map_nsmul, smul_add, mul_smul, mul_smul,
          smul_comm (n x) (n y) (g x), spec _ _ _ (hr x), spec _ _ _ (hr y)]
      map_mul' := by
        intro x y
        apply cancelB (Nat.mul_pos (hn x) (hn y)).ne'
        have he : (n x * n y) • (x * y) = algebraMap R L (r x * r y) := by
          rw [map_mul, ← hr, ← hr, mul_smul, ← mul_smul_comm, ← smul_mul_assoc]
        rw [spec _ _ _ he, map_mul, mul_smul, ← mul_smul_comm, ← smul_mul_assoc,
          spec _ _ _ (hr x), spec _ _ _ (hr y)] }
  exact ⟨F.toRatAlgHom, ext⟩

theorem extension (h : Full R) (e : R ≃+* End j) :
    ∃ φ : L →ₐ[ℚ] Matrix κ κ ℚ, ∀ r : R, φ (algebraMap R L r) = rat (e r).val :=
  full_extension h ((Int.castRingHom ℚ).mapMatrix.comp ((End j).subtype.comp e.toRingHom))

end RM
end
