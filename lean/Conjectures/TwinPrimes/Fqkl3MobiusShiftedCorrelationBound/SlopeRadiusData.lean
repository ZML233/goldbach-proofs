import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.SlopeScales

/- Elementary radius inequalities for the replacement curve of the
rank-six irreducibility argument, following the mill worker's formulas. -/
noncomputable section
namespace Kl3Mill
open Dwork

variable {p : ℕ} [Fact p.Prime]

lemma radius_data {R : PosReal} (n : ℕ) (hn : n = 8 ∨ n = 9)
    (hrad : R.1 = (p:ℝ) ^ (21 * (1 / ((p:ℝ)-1)) / (10*((2*n+1:ℕ):ℝ)))) :
    (∃ γ : ℂ_[p], ‖γ‖ * R.1 = 1) ∧
      1 < ‖dworkGamma p‖^2 * R.1^(2*n+1) ∧
      1 < ‖dworkGamma p‖^6 * R.1^(6*n+1) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : 0 < (p:ℝ) := zero_lt_one.trans hp1
  have hden : 0 < (p:ℝ)-1 := sub_pos.mpr hp1
  have hm : 0 < ((2*n+1:ℕ):ℝ) := by positivity
  have hx : 0 < 10 * ((2*n+1:ℕ):ℝ) := by positivity
  refine ⟨exists_norm_coordinate (p := p) (m := 21)
    (n := 10*(2*n+1)*(p-1)) (Nat.mul_pos (by omega) (Nat.sub_pos_of_lt hp.one_lt)) ?_, ?_, ?_⟩
  · rw [hrad]
    congr 1
    push_cast [Nat.cast_sub hp.one_lt.le]
    field_simp
    <;> ring
  · have h := Real.one_lt_rpow hp1 (show 0 < (1:ℝ)/(10*((p:ℝ)-1)) by positivity)
    convert h using 1
    rw [norm_dworkGamma, hrad, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hp0.le, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]
    congr 1
    push_cast
    field_simp
    <;> ring
  · have h : 0 < (-(1:ℝ)/((p:ℝ)-1))*6 +
        (21 * (1 / ((p:ℝ)-1)) / (10*((2*n+1:ℕ):ℝ))) * ((6*n+1:ℕ):ℝ) := by
      rcases hn with rfl | rfl <;> norm_num <;>
        field_simp [hden.ne'] <;> norm_num
    have hh := Real.one_lt_rpow hp1 h
    convert hh using 1
    rw [norm_dworkGamma, hrad, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hp0.le, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]
    norm_num

end Kl3Mill
