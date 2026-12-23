import Mathlib
import Conjectures.Goldbach.Ogp16DarmonIndex

noncomputable section

namespace Large
open Matrix NumberField Module

variable {κ : Type} [Fintype κ] [DecidableEq κ]
    {L : Type} [Field L] [NumberField L] {j : Matrix κ κ ℝ}
    {R : Subring (RingOfIntegers L)}
    {k : Type} [Field k]

abbrev redMat (p : ℕ) (e : R ≃+* RM.End j) (r : R) :=
  (e r).val.map (Int.cast : ℤ → ZMod p)

def fiber (p : ℕ) (e : R ≃+* RM.End j) (π : RingOfIntegers L →+* k) :
    Submodule (ZMod p) (κ → ZMod p) where
  toAddSubmonoid := AddSubmonoid.mk (AddSubsemigroup.mk {x | ∀ a : R, π a.val = 0 → redMat p e a *ᵥ x = 0} (by
    intro x y hx hy a ha
    rw [Matrix.mulVec_add, hx a ha, hy a ha, add_zero])) (fun _ _ => Matrix.mulVec_zero _)
  smul_mem' := by
    intro c x hx a ha
    rw [Matrix.mulVec_smul, hx a ha, smul_zero]

omit [NumberField L] in
lemma mem_fiber {p : ℕ} {e : R ≃+* RM.End j} {π : RingOfIntegers L →+* k}
    {x : κ → ZMod p} : x ∈ fiber p e π ↔ ∀ a : R, π a.val = 0 → redMat p e a *ᵥ x = 0 := Iff.rfl

structure ResidueData (p : ℕ) [Fact p.Prime] [CharP k p] (e : R ≃+* RM.End j)
    (π : RingOfIntegers L →+* k) : Prop where
  πsurj : Function.Surjective (fun r : R => π r.val)
  δ : ∃ r : R, π r.val = 1 ∧ ∀ x, redMat p e r *ᵥ x ∈ fiber p e π
  coords :
    letI : Algebra (ZMod p) k := ZMod.algebra _ _
    ∃ v : (κ → ZMod p) →ₗ[ZMod p] (Fin 2 → k),
    Set.BijOn v (fiber p e π) Set.univ ∧
    ∀ x ∈ fiber p e π, ∀ a : R, v (redMat p e a *ᵥ x) = π a.val • v x
  full : ∀ z : R, (∀ x, redMat p e z *ᵥ x ∈ fiber p e π) → redMat p e z ≠ 0 →
    π z.val ≠ 0 ∧ ∀ y ∈ fiber p e π, ∃ x, redMat p e z *ᵥ x = y

end Large
end
