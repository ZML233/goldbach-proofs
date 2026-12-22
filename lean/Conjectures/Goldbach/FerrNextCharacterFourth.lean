import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace FerrCharacterFourthProof

variable {N : ℕ} [NeZero N]

noncomputable def coeff (A : Finset (ZMod N)ˣ) (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑ a ∈ A, χ (a : ZMod N)

theorem column_orthogonal (u v : (ZMod N)ˣ) :
    (∑ χ : DirichletCharacter ℂ N, star (χ (u : ZMod N)) * χ (v : ZMod N)) =
      if u = v then (N.totient : ℂ) else 0 := by
  classical
  simp only [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ← map_mul, ← Units.val_mul]
  rw [DirichletCharacter.sum_characters_eq (n := N) ℂ]
  have test : ((↑(u⁻¹ * v) : ZMod N) = 1) ↔ u = v := by
    constructor
    · intro he
      have heu : u⁻¹ * v = 1 := Units.ext he
      exact inv_mul_eq_one.mp heu
    · rintro rfl
      rw [inv_mul_cancel, Units.val_one]
  simp only [test]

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

omit [NeZero N] in
theorem fourth_expand (A : Finset (ZMod N)ˣ) (χ : DirichletCharacter ℂ N) :
    ((‖coeff A χ‖ ^ 4 : ℝ) : ℂ) =
      ∑ u ∈ A, ∑ v ∈ A, ∑ w ∈ A, ∑ z ∈ A,
        star (χ ((w * z : (ZMod N)ˣ) : ZMod N)) * χ ((u * v : (ZMod N)ˣ) : ZMod N) := by
  have hs : (coeff A χ)^2 =
      ∑ u ∈ A, ∑ v ∈ A, χ ((u * v : (ZMod N)ˣ) : ZMod N) := by
    simp only [coeff, pow_two, Finset.mul_sum, Units.val_mul, map_mul, mul_comm]
  have hn : ‖coeff A χ‖ ^ 4 = ‖(coeff A χ)^2‖ ^ 2 := by
    rw [norm_pow, ← pow_mul]
  calc
    _ = star ((coeff A χ)^2) * (coeff A χ)^2 := by
      rw [hn]
      change ((‖(coeff A χ)^2‖ ^ 2 : ℝ) : ℂ) =
        (starRingEnd ℂ) ((coeff A χ)^2) * (coeff A χ)^2
      simpa only [Complex.ofReal_pow] using (Complex.conj_mul' ((coeff A χ)^2)).symm
    _ = _ := by
      rw [hs]
      simp only [star_sum, Finset.mul_sum]
      congr 1
      ext u
      congr 1
      ext v
      simp only [Finset.sum_mul]

omit [NeZero N] in
theorem last_index (A : Finset (ZMod N)ˣ) (u v w : (ZMod N)ˣ) :
    (∑ z ∈ A, (if w*z=u*v then (1:ℂ) else 0)) =
      if u*v*w⁻¹ ∈ A then (1:ℂ) else 0 := by
  classical
  have hw (z : (ZMod N)ˣ) : w*z=u*v ↔ z=u*v*w⁻¹ := by
    constructor
    · intro hh
      calc
        z = w⁻¹*(w*z) := by simp
        _ = w⁻¹*(u*v) := by rw [hh]
        _ = (u*v)*w⁻¹ := mul_comm _ _
    · rintro rfl
      calc
        w*(u*v*w⁻¹) = (u*v)*(w*w⁻¹) := by ac_rfl
        _ = u*v := by simp
  simp_rw [hw]
  simp

theorem full_moment (A : Finset (ZMod N)ˣ) :
    (∑ χ : DirichletCharacter ℂ N, ‖coeff A χ‖ ^ 4) =
      (N.totient : ℝ) * ∑ u ∈ A, ∑ v ∈ A, ∑ w ∈ A,
        (if u*v*w⁻¹ ∈ A then (1:ℝ) else 0) := by
  classical
  have hc : (∑ χ : DirichletCharacter ℂ N, ((‖coeff A χ‖ ^ 4 : ℝ) : ℂ)) =
      (N.totient : ℂ) * ∑ u ∈ A, ∑ v ∈ A, ∑ w ∈ A,
        (if u*v*w⁻¹ ∈ A then (1:ℂ) else 0) := by
    calc
      _ = ∑ χ : DirichletCharacter ℂ N, ∑ u ∈ A, ∑ v ∈ A, ∑ w ∈ A, ∑ z ∈ A,
          star (χ ((w * z : (ZMod N)ˣ) : ZMod N)) * χ ((u * v : (ZMod N)ˣ) : ZMod N) := by
        exact Finset.sum_congr rfl (fun χ _ => fourth_expand A χ)
      _ = ∑ u ∈ A, ∑ v ∈ A, ∑ w ∈ A, ∑ z ∈ A, ∑ χ : DirichletCharacter ℂ N,
          star (χ ((w * z : (ZMod N)ˣ) : ZMod N)) * χ ((u * v : (ZMod N)ˣ) : ZMod N) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro w _
        rw [Finset.sum_comm]
      _ = _ := by
        simp_rw [column_orthogonal, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro v _
        apply Finset.sum_congr rfl
        intro w _
        rw [← last_index A u v w, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        split <;> simp_all
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, apply_ite,
    Complex.ofReal_one, Complex.ofReal_zero] using hc

theorem even_moment (A : Finset (ZMod N)ˣ) (hclose : ∀ a ∈ A, -a ∈ A) :
    (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)).filter
      (fun χ => χ (-1) = 1), ‖coeff A χ‖ ^ 4) =
      (N.totient : ℝ) * ∑ u ∈ A, ∑ v ∈ A, ∑ w ∈ A,
        (if u*v*w⁻¹ ∈ A then (1:ℝ) else 0) := by
  classical
  rw [← full_moment A]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro χ _ hχ
  have hχ' : χ (-1) ≠ 1 := by simpa using hχ
  simp [coeff_vanishes A hclose χ hχ']

end FerrCharacterFourthProof

theorem Conjectures.Goldbach.FerrNextCharacterFourth : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let P := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)
    let X := (Finset.univ : Finset (DirichletCharacter ℂ N))
    let S := fun χ : DirichletCharacter ℂ N => ∑ a ∈ P, χ (a : ZMod N)
    ((∑ χ ∈ X.filter (fun χ => χ (-1) = 1), ‖S χ‖^4) = (N.totient : ℝ) * ∑ u ∈ P, ∑ v ∈ P, ∑ w ∈ P, (if u*v*w⁻¹ ∈ P then (1:ℝ) else 0))) := by
  intro N hN _ _
  let P := (Finset.univ : Finset (ZMod N)ˣ).filter
    (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)
  have hc : ∀ a ∈ P, -a ∈ P := by
    intro a ha
    simp [P, Units.val_neg, and_comm] at ha ⊢
    exact ha
  exact FerrCharacterFourthProof.even_moment P hc
