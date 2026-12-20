import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcPrimeBase
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Ring.Periodic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Finite character inversion for a periodic weight and an L¹ bound for its
coefficients. The coefficient is left unnormalised so that cancellation
of the totient takes place only once, after the weighted sum is bounded. -/

namespace GN06.Arc

open Finset
open scoped Classical
noncomputable section

variable {q : ℕ} [NeZero q]

def charCoeff (A : ℕ → ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ u : (ZMod q)ˣ, A (u : ZMod q).val * (starRingEnd ℂ) (χ (u : ZMod q))

omit [NeZero q] in
private theorem conj_at_unit (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    (starRingEnd ℂ) (χ (u : ZMod q)) = χ (u : ZMod q)⁻¹ := by
  have hn : χ (u : ZMod q) ≠ 0 := norm_pos_iff.mp (by
    rw [χ.unit_norm_eq_one u]
    exact zero_lt_one)
  apply mul_right_cancel₀ hn
  rw [Complex.conj_mul', χ.unit_norm_eq_one, ZMod.inv_coe_unit, ← map_mul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  simp

theorem coeff_unit (A : ℕ → ℂ) (u : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q, charCoeff A χ * χ (u : ZMod q)) =
      (q.totient : ℂ) * A (u : ZMod q).val := by
  have orth (v : (ZMod q)ˣ) :
      (∑ χ : DirichletCharacter ℂ q,
        (starRingEnd ℂ) (χ (v : ZMod q)) * χ (u : ZMod q)) =
      if v = u then (q.totient : ℂ) else 0 := by
    simp_rw [conj_at_unit]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ v.isUnit]
    simp only [Units.val_inj]
  simp only [charCoeff, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, orth, mul_ite, mul_zero]
  rw [sum_ite_eq', ite_eq_left (mem_univ u), mul_comm]

theorem coeff_coprime {A : ℕ → ℂ} (hA : Function.Periodic A q) {n : ℕ}
    (hn : n.Coprime q) :
    (∑ χ : DirichletCharacter ℂ q, charCoeff A χ * χ (n : ZMod q)) =
      (q.totient : ℂ) * A n := by
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime n q).mpr hn
  have he := hA.nat_mul (n / q) (n % q)
  rw [Nat.cast_id, Nat.mul_comm, Nat.mod_add_div] at he
  rw [← hu, coeff_unit, hu, ZMod.val_natCast, he]

theorem coeff_principal (A : ℕ → ℂ) :
    charCoeff A (1 : DirichletCharacter ℂ q) = (q.totient : ℂ) * unitMean q A := by
  have ht : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  simp only [charCoeff, MulChar.one_apply_coe, map_one, mul_one, unitMean]
  field_simp

theorem coeff_parseval (A : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖charCoeff A χ‖ ^ 2) =
      (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ‖A (u : ZMod q).val‖ ^ 2 := by
  have hc (χ : DirichletCharacter ℂ q) :
      (starRingEnd ℂ) (charCoeff A χ) =
      ∑ u : (ZMod q)ˣ, χ (u : ZMod q) * (starRingEnd ℂ) (A (u : ZMod q).val) := by
    rw [charCoeff, map_sum]
    refine sum_congr rfl (fun u _ => ?_)
    rw [map_mul, Complex.conj_conj, mul_comm]
  have hid : (∑ χ : DirichletCharacter ℂ q, charCoeff A χ * (starRingEnd ℂ) (charCoeff A χ)) =
      (q.totient : ℂ) * ∑ u : (ZMod q)ˣ,
        A (u : ZMod q).val * (starRingEnd ℂ) (A (u : ZMod q).val) := by
    simp_rw [hc, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun u _ => ?_)
    simp_rw [← mul_assoc, ← sum_mul, coeff_unit]
  simp_rw [Complex.mul_conj'] at hid
  exact_mod_cast hid

theorem coeff_l1_le {A : ℕ → ℂ} (hA : ∀ n, ‖A n‖ ≤ 1) :
    (∑ χ : DirichletCharacter ℂ q, ‖charCoeff A χ‖) ≤
      (q.totient : ℝ) * Real.sqrt q := by
  have hcard : (univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
    rw [card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hmass : (∑ u : (ZMod q)ˣ, ‖A (u : ZMod q).val‖ ^ 2) ≤ (q : ℝ) := by
    calc
      _ ≤ ∑ _ : (ZMod q)ˣ, (1 : ℝ) := by
        exact sum_le_sum fun u _ => pow_le_one₀ (norm_nonneg _) (hA _)
      _ = (q.totient : ℝ) := by
        rw [sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]
      _ ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    _ ≤ ((univ : Finset (DirichletCharacter ℂ q)).card : ℝ) *
        ∑ χ : DirichletCharacter ℂ q, ‖charCoeff A χ‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (q.totient : ℝ) * ((q.totient : ℝ) * (q : ℝ)) := by
      rw [hcard, coeff_parseval]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring

theorem coeff_bound {A : ℕ → ℂ} (hA : ∀ n, ‖A n‖ ≤ 1)
    (D : DirichletCharacter ℂ q → ℂ) {E : ℝ} (hD : ∀ χ, ‖D χ‖ ≤ E) :
    ‖∑ χ : DirichletCharacter ℂ q, charCoeff A χ * D χ‖ ≤
      (q.totient : ℝ) * (Real.sqrt q * E) := by
  have hE := (norm_nonneg _).trans (hD 1)
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖charCoeff A χ‖ * E := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hD χ) (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (coeff_l1_le hA) hE

end
end GN06.Arc
