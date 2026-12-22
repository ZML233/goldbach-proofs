import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace FerrSupport

variable {N : ℕ} [NeZero N]

noncomputable def coeff (A : Finset (ZMod N)ˣ) (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑ a ∈ A, χ (a : ZMod N)

theorem column_orthogonal (u v : (ZMod N)ˣ) :
    (∑ χ : DirichletCharacter ℂ N, star (χ (u : ZMod N)) * χ (v : ZMod N)) =
      if u=v then (N.totient : ℂ) else 0 := by
  classical
  simp only [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ← map_mul, ← Units.val_mul]
  rw [DirichletCharacter.sum_characters_eq (n := N) ℂ]
  have test : ((↑(u⁻¹ * v) : ZMod N) = 1) ↔ u=v := by
    constructor
    · intro he
      have heu : u⁻¹*v=1 := Units.ext he
      exact inv_mul_eq_one.mp heu
    · rintro rfl
      rw [inv_mul_cancel, Units.val_one]
  simp only [test]

theorem energy (A : Finset (ZMod N)ˣ) :
    (∑ χ : DirichletCharacter ℂ N, ‖coeff A χ‖^2) =
      (N.totient : ℝ) * (A.card : ℝ) := by
  classical
  have hc :
      (∑ χ : DirichletCharacter ℂ N, ((‖coeff A χ‖^2 : ℝ) : ℂ)) =
        (N.totient : ℂ) * (A.card : ℂ) := by
    calc
      _ = ∑ χ : DirichletCharacter ℂ N, star (coeff A χ) * coeff A χ := by
        apply Finset.sum_congr rfl
        intro χ _
        change ((‖coeff A χ‖ ^ 2 : ℝ) : ℂ) =
          (starRingEnd ℂ) (coeff A χ) * coeff A χ
        simpa only [Complex.ofReal_pow] using (Complex.conj_mul' (coeff A χ)).symm
      _ = ∑ χ : DirichletCharacter ℂ N,
          ∑ u ∈ A, ∑ v ∈ A, star (χ (u : ZMod N)) * χ (v : ZMod N) := by
        apply Finset.sum_congr rfl
        intro χ _
        unfold coeff
        simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = ∑ u ∈ A, ∑ v ∈ A, ∑ χ : DirichletCharacter ℂ N,
          star (χ (u : ZMod N)) * χ (v : ZMod N) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_comm]
      _ = (N.totient : ℂ) * (A.card : ℂ) := by
        simp_rw [column_orthogonal]
        rw [mul_comm]
        calc
          _ = ∑ u ∈ A, (N.totient : ℂ) := by
            apply Finset.sum_congr rfl
            intro u hu
            simp [hu]
          _ = _ := by simp [nsmul_eq_mul]
  exact_mod_cast hc

omit [NeZero N] in
theorem coeff_norm (A : Finset (ZMod N)ˣ) (χ : DirichletCharacter ℂ N) :
    ‖coeff A χ‖ ≤ (A.card : ℝ) := by
  calc
    _ ≤ ∑ a ∈ A, ‖χ (a : ZMod N)‖ := norm_sum_le _ _
    _ = _ := by simp

omit [NeZero N] in
theorem coeff_vanishes (A : Finset (ZMod N)ˣ)
    (hclose : ∀ a ∈ A, -a ∈ A) (χ : DirichletCharacter ℂ N) (hχ : χ (-1) ≠ 1) :
    coeff A χ = 0 := by
  apply eq_zero_of_mul_eq_self_left hχ
  unfold coeff
  calc
    χ (-1) * (∑ a ∈ A, χ (a : ZMod N)) =
        ∑ a ∈ A, χ ((-a : (ZMod N)ˣ) : ZMod N) := by
      simp [Finset.mul_sum, Units.val_neg, ← map_mul]
    _ = ∑ a ∈ A, χ (a : ZMod N) :=
      Finset.sum_nbij' (fun a => -a) (fun a => -a) hclose hclose
        (fun a _ => neg_neg a) (fun a _ => neg_neg a) (fun _ _ => rfl)

theorem budget (A : Finset (ZMod N)ˣ) (hclose : ∀ a ∈ A, -a ∈ A)
    (E : Finset (DirichletCharacter ℂ N)) (hsmall : (E.card + 1)*A.card < N.totient)
    (hne : A.Nonempty) : ∃ χ : DirichletCharacter ℂ N, χ ∉ E ∧ χ ≠ 1 ∧ χ (-1) = 1 ∧
      coeff A χ ≠ 0 := by
  classical
  by_contra hnone
  let D := insert 1 E
  have hzero : ∀ χ ∉ D, coeff A χ = 0 := by
    intro χ hχ
    by_cases hsign : χ (-1) = 1
    · by_contra hs
      have hm := Finset.mem_insert.not.mp hχ
      exact hnone ⟨χ, fun he => hm (Or.inr he), fun he => hm (Or.inl he), hsign, hs⟩
    · exact coeff_vanishes A hclose χ hsign
  have hpc : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hcard : (D.card : ℝ) ≤ (E.card : ℝ) + 1 := by
    exact_mod_cast Finset.card_insert_le (1 : DirichletCharacter ℂ N) E
  have hlt : ((E.card : ℝ)+1)*(A.card : ℝ) < (N.totient : ℝ) := by
    exact_mod_cast hsmall
  have hmul := mul_lt_mul_of_pos_right hlt hpc
  have bad : (N.totient : ℝ) * (A.card : ℝ) < (N.totient : ℝ) * (A.card : ℝ) :=
    calc
      _ = ∑ χ : DirichletCharacter ℂ N, ‖coeff A χ‖^2 := (energy A).symm
      _ = ∑ χ ∈ D, ‖coeff A χ‖^2 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ D)
        intro χ _ hnot
        simp [hzero χ hnot]
      _ ≤ ∑ χ ∈ D, (A.card : ℝ)^2 := by
        exact Finset.sum_le_sum fun χ _ => pow_le_pow_left₀ (norm_nonneg _) (coeff_norm A χ) _
      _ = (D.card : ℝ) * (A.card : ℝ)^2 := by simp [nsmul_eq_mul]
      _ ≤ ((E.card : ℝ)+1) * (A.card : ℝ)^2 :=
        mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ < _ := by simpa only [pow_two, mul_assoc] using hmul
  exact (lt_irrefl _ bad)

end FerrSupport

theorem Conjectures.Goldbach.FerrNextSupportBudget : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let P := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)
    let X := (Finset.univ : Finset (DirichletCharacter ℂ N))
    let S := fun χ : DirichletCharacter ℂ N => ∑ a ∈ P, χ (a : ZMod N)
    (∀ E : Finset (DirichletCharacter ℂ N), (E.card + 1) * P.card < N.totient → P.Nonempty → ∃ χ ∈ X, χ ∉ E ∧ χ ≠ 1 ∧ χ (-1) = 1 ∧ S χ ≠ 0)) := by
  intro N hN _ _
  let P := (Finset.univ : Finset (ZMod N)ˣ).filter
    (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)
  change ∀ E : Finset (DirichletCharacter ℂ N), (E.card+1)*P.card < N.totient →
    P.Nonempty → ∃ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)),
      χ ∉ E ∧ χ ≠ 1 ∧ χ (-1) = 1 ∧ FerrSupport.coeff P χ ≠ 0
  intro E hb hn
  have hc : ∀ a ∈ P, -a ∈ P := by
    intro a ha
    simp [P, Units.val_neg, and_comm] at ha ⊢
    exact ha
  obtain ⟨χ, hχ⟩ := FerrSupport.budget P hc E hb hn
  exact ⟨χ, Finset.mem_univ _, hχ⟩

