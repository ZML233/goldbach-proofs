import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.ModelBound
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.Contract
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.Slope
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.DifferentialIrred

/- Specializing the moment family at 1 returns the centered sum. -/
noncomputable section
open Dwork
open scoped Classical
namespace Kl3Mill

lemma extendU_one {p d : ℕ} [Fact p.Prime] (a : (FqSubfield p d 1)ˣ) :
    extendU p d 1 a = a := by
  apply Units.ext
  exact Subtype.ext rfl

private abbrev unitEnum (F : Type) [Field F] [Fintype F] : Fintype Fˣ := inferInstance

lemma completed_B {F : Type} [Field F] [Fintype F] [units : Fintype Fˣ]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (a b : Fˣ) :
    completed ψ a b = Dwork.Birch.B ψ a b + 1 := by
  have hu : units = unitEnum F := Subsingleton.elim _ _
  subst units
  exact completed_unit ψ hψ a b

theorem canonical_model {p d r s : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    (h : ∀ a b : (FqSubfield p d 1)ˣ,
      ‖centerAt p d r s 1 a b 1 (expTwoPiI p) (expTwoPiI_pow (Fact.out : p.Prime).ne_zero)‖ ≤
        6 * ((p^d : ℕ) : ℝ) ^ (5/2 : ℝ)) : ModelEstimate p d := by
  intro a b
  have h' := h a b
  simp only [centerAt, extendU_one, one_pow, mul_one, Dwork.Birch.C, card_fqSubfield p d 1 hd le_rfl] at h'
  dsimp only
  rw [completed_B (rootChar p d) (rootChar_ne_one p d) a b]
  exact h'

lemma exponent_choice (p : ℕ) [Fact p.Prime] :
    ∃ r s : ℕ, ((r = 17 ∧ s = 16) ∨ (r = 19 ∧ s = 18)) ∧
      (r : PadicResField p)^2 * (r + 2*(s : PadicResField p)) ≠ 0 := by
  rcases choose_path (K := PadicResField p) with h|h
  · refine ⟨17,16,Or.inl ⟨rfl,rfl⟩,?_⟩
    push_cast
    exact h
  · refine ⟨19,18,Or.inr ⟨rfl,rfl⟩,?_⟩
    push_cast
    exact h

end Kl3Mill
end
