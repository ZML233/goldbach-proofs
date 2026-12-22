import Mathlib
import Conjectures.Goldbach.FerrNextLogLocalContrast

/- Source: FerrNextLogLocalContrast, goldbach-proofs 8a008a9d0. -/

theorem Conjectures.Goldbach.FerrNextLogSparseInversion : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let w := fun a : (ZMod N)ˣ => if (a : ZMod N).val.Prime then Real.log ((a : ZMod N).val : ℝ) else 0
    let F := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (w a : ℂ) * χ (a : ZMod N)
    let T := fun η : DirichletCharacter ℂ N => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * F (χ * η)
    let d := (N.totient : ℝ)
    let E := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun η => η ≠ 1 ∧ η (-1) = 1)
    let h := fun a : (ZMod N)ˣ => w a * w (-a)
    ∀ (A : Finset (DirichletCharacter ℂ N)) (a : (ZMod N)ˣ), A ⊆ E →
    let U := fun η : DirichletCharacter ℂ N => ((star (η (a : ZMod N)) - 1) * T η).re
    ((E \ A).card : ℝ) * (∑ η ∈ E \ A, (U η)^2) < (∑ η ∈ A, U η)^2 →
    (a : ZMod N).val.Prime ∧ (N - (a : ZMod N).val).Prime) := by
  classical
  intro N inst hn he w F T d E h A a hA U hlt
  have hi : (∑ η ∈ E, U η) = d^2 * h a :=
    Conjectures.Goldbach.FerrNextLogLocalContrast N hn he a
  have ha : h a ≠ 0 := by
    intro hz
    rw [hz, mul_zero, ← Finset.sum_sdiff hA] at hi
    have neg : (∑ η ∈ A, U η) = -(∑ η ∈ E \ A, U η) := by linarith only [hi]
    rw [neg, neg_sq] at hlt
    exact (not_lt_of_ge (sq_sum_le_card_mul_sum_sq (s := E \ A) (f := U))) hlt
  haveI : Fact (1 < N) := ⟨by omega⟩
  haveI : NeZero (a : ZMod N) := ⟨a.ne_zero⟩
  have hv : ((-a : (ZMod N)ˣ) : ZMod N).val = N - (a : ZMod N).val :=
    ZMod.val_neg_of_ne_zero (a : ZMod N)
  constructor
  · by_contra hp
    apply ha
    simp [h, w, hp]
  · by_contra hp
    have hm : ¬ ((-a : (ZMod N)ˣ) : ZMod N).val.Prime := by rw [hv]; exact hp
    apply ha
    exact mul_eq_zero_of_right _ (show w (-a) = 0 from if_neg hm)
