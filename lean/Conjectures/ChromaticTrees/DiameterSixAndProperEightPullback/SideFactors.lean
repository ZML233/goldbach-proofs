module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.PowerSumSubstitution
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.Ring

section

public section

namespace DiameterSix.Graph
open Classical MvPolynomial SimpleGraph
noncomputable section

variable {A B C₀ D : Type*}
variable [Fintype A] [Fintype B] [Fintype C₀] [Fintype D]
variable {G₀ : SimpleGraph A} {G₁ : SimpleGraph B} {H₀ : SimpleGraph C₀} {H₁ : SimpleGraph D}
variable [Fintype G₀.edgeSet] [Fintype G₁.edgeSet] [Fintype H₀.edgeSet] [Fintype H₁.edgeSet]

private theorem root_match {W : Type*} [Fintype W] (T : SimpleGraph W) [Fintype T.edgeSet]
    (t : T.IsTree) {k : ℕ} {z P : PowerPoly} (le : Fintype.card W ≤ k)
    (correction : C ((-1 : ℤ)^(k-1)) * (z - X k) = -P)
    (hz : replacePower k z (csfInPowerSums T) = 0) : P = csfInPowerSums T := by
  rw [replacePower_csf T t le] at hz
  by_cases he : Fintype.card W = k
  · rw [if_pos he, correction, ← sub_eq_add_neg, sub_eq_zero] at hz
    exact hz.symm
  · rw [if_neg he, add_zero] at hz
    exact (csf_ne_zero T t hz).elim

set_option maxHeartbeats 350000 in
private theorem largest_factor (g₀ : G₀.IsTree) (g₁ : G₁.IsTree)
    (h₀ : H₀.IsTree) (h₁ : H₁.IsTree)
    (l₁ : Fintype.card B ≤ Fintype.card A)
    (l₂ : Fintype.card C₀ ≤ Fintype.card A)
    (l₃ : Fintype.card D ≤ Fintype.card A)
    (e : csfInPowerSums G₀ * csfInPowerSums G₁ = csfInPowerSums H₀ * csfInPowerSums H₁) :
    (csfInPowerSums G₀ = csfInPowerSums H₀ ∧ csfInPowerSums G₁ = csfInPowerSums H₁) ∨
      (csfInPowerSums G₀ = csfInPowerSums H₁ ∧ csfInPowerSums G₁ = csfInPowerSums H₀) := by
  classical
  let k := Fintype.card A
  let s : PowerPoly := C ((-1 : ℤ)^(k-1))
  let P := csfInPowerSums G₀
  let z := X k - s * P
  have sign : s * s = 1 := by
    dsimp [s]
    rw [← map_mul, ← mul_pow]
    simp
  have correction : s * (z - X k) = -P := by
    have hz : z - X k = -(s * P) := by dsimp [z]; ring
    rw [hz, mul_neg, ← mul_assoc, sign, one_mul]
  have iz : replacePower k z P = 0 := by
    rw [replacePower_csf G₀ g₀ le_rfl, if_pos (show Fintype.card A = k from rfl)]
    change P + s * (z - X k) = 0
    rw [correction, add_neg_cancel]
  have obs := congrArg (replacePower k z) e
  rw [map_mul, map_mul] at obs
  change replacePower k z P * replacePower k z (csfInPowerSums G₁) = _ at obs
  rw [iz, zero_mul] at obs
  rcases mul_eq_zero.mp obs.symm with ha | hb
  · have he := root_match H₀ h₀ l₂ correction ha
    refine Or.inl ⟨he, ?_⟩
    exact mul_left_cancel₀ (csf_ne_zero G₀ g₀)
      (e.trans (congrArg (fun p : PowerPoly => p * csfInPowerSums H₁) he.symm))
  · have he := root_match H₁ h₁ l₃ correction hb
    refine Or.inr ⟨he, ?_⟩
    apply mul_left_cancel₀ (csf_ne_zero G₀ g₀)
    exact e.trans ((mul_comm _ _).trans
      (congrArg (fun p : PowerPoly => p * csfInPowerSums H₀) he.symm))

theorem power_factors (g₀ : G₀.IsTree) (g₁ : G₁.IsTree)
    (h₀ : H₀.IsTree) (h₁ : H₁.IsTree)
    (e : csfInPowerSums G₀ * csfInPowerSums G₁ = csfInPowerSums H₀ * csfInPowerSums H₁) :
    (csfInPowerSums G₀ = csfInPowerSums H₀ ∧ csfInPowerSums G₁ = csfInPowerSums H₁) ∨
      (csfInPowerSums G₀ = csfInPowerSums H₁ ∧ csfInPowerSums G₁ = csfInPowerSums H₀) := by
  by_cases a : Fintype.card B ≤ Fintype.card A ∧ Fintype.card C₀ ≤ Fintype.card A ∧
        Fintype.card D ≤ Fintype.card A
  · exact largest_factor g₀ g₁ h₀ h₁ a.1 a.2.1 a.2.2 e
  by_cases b : Fintype.card A ≤ Fintype.card B ∧ Fintype.card C₀ ≤ Fintype.card B ∧
        Fintype.card D ≤ Fintype.card B
  · rcases largest_factor g₁ g₀ h₀ h₁ b.1 b.2.1 b.2.2 (by rw [mul_comm _ (csfInPowerSums G₀)]; exact e)
      with h | h
    · exact Or.inr h.symm
    · exact Or.inl h.symm
  by_cases c : Fintype.card A ≤ Fintype.card C₀ ∧ Fintype.card B ≤ Fintype.card C₀ ∧
        Fintype.card D ≤ Fintype.card C₀
  · rcases largest_factor h₀ h₁ g₀ g₁ c.2.2 c.1 c.2.1 e.symm with h | h
    · exact Or.inl ⟨h.1.symm,h.2.symm⟩
    · exact Or.inr ⟨h.2.symm,h.1.symm⟩
  · have leA : Fintype.card A ≤ Fintype.card D := by omega
    have leB : Fintype.card B ≤ Fintype.card D := by omega
    have leC : Fintype.card C₀ ≤ Fintype.card D := by omega
    rcases largest_factor h₁ h₀ g₀ g₁ leC leA leB (by rw [mul_comm _ (csfInPowerSums H₀)]; exact e.symm)
        with h | h
    · exact Or.inr ⟨h.1.symm,h.2.symm⟩
    · exact Or.inl ⟨h.2.symm,h.1.symm⟩

end
end DiameterSix.Graph
end
end
