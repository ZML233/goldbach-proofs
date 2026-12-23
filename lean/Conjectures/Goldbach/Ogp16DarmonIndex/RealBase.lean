import Mathlib
import Conjectures.Goldbach.Ogp15Cyclic

noncomputable section
namespace RM
open Matrix Module

variable {κ : Type} [Fintype κ] [DecidableEq κ]

def End (j : Matrix κ κ ℝ) : Subring (Matrix κ κ ℤ) where
  toSubsemiring := Subsemiring.mk
    { carrier := {z | IsComplexTorusHom j j z}
      one_mem' := by simp [IsComplexTorusHom]
      mul_mem' := fun {_ _} hx hy => IsComplexTorusHom.mul hx hy }
    (fun {_ _} hx hy => IsComplexTorusHom.add hx hy) (by simp [IsComplexTorusHom])
  neg_mem' := by
    intro x hx
    change IsComplexTorusHom j j x at hx
    change IsComplexTorusHom j j (-x)
    have hz : IsComplexTorusHom j j (0 : Matrix κ κ ℤ) := by simp [IsComplexTorusHom]
    simpa using hz.sub hx

variable {L : Type} [Field L] [NumberField L]

def Full (R : Subring (NumberField.RingOfIntegers L)) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ a : NumberField.RingOfIntegers L, n • a ∈ R

abbrev rat (z : Matrix κ κ ℤ) : Matrix κ κ ℚ := z.map (Int.cast : ℤ → ℚ)

abbrev real (z : Matrix κ κ ℚ) : Matrix κ κ ℝ := z.map (Rat.cast : ℚ → ℝ)

def IndexInput (L : Type) [Field L] [NumberField L] : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ],
  Module.finrank ℚ K ≤ d → ∀ A : AbelianVariety K, A.dim = Module.finrank ℚ L →
  ∀ R : Subring (NumberField.RingOfIntegers L), Full R →
    Nonempty (R ≃+* End A.periodMap.complexStructure) →
    ∀ p : ℕ, Nat.Prime p → N < p →
      ∃ n : ℕ, Nat.Coprime p n ∧ ∀ a : NumberField.RingOfIntegers L, n • a ∈ R

end RM
end
