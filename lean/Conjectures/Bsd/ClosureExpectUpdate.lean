import Mathlib

-- Adapted from OpenAI math (Apache-2.0), OAI/NumberTheory/EllipticRank/Inv/Quote/Expect.lean
open scoped BigOperators
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
private theorem expect_prod (f : ι × κ → ℝ) :
    𝔼 p, f p = 𝔼 i, 𝔼 j, f (i,j) := by
  simpa using Finset.expect_product Finset.univ Finset.univ f

theorem Conjectures.Bsd.ClosureExpectUpdate : (by classical exact ∀ {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [DecidableEq ι], ∀ (f : ((i : ι) → X i) → ℝ) (i : ι), (Finset.univ.expect fun x => f x) = (Finset.univ.expect fun x => Finset.univ.expect fun y => f (Function.update x i y))) := by
  intro ι _ X _ _ _ f i
  let e (p : (∀ i, X i) × X i) := (Function.update p.1 i p.2, p.1 i)
  have inv : Function.Involutive e := by intro p; simp [e]
  have h := Fintype.expect_equiv inv.toPerm (fun p => f (Function.update p.1 i p.2))
    (fun p => f p.1) (fun _ => rfl)
  simpa [expect_prod] using h.symm

