import Conjectures.Goldbach.RoughHybridResidueEnergyOfCenteredInversePhases.Expand

noncomputable section
open Finset
open scoped Classical
namespace Hybrid

theorem f_bound (q k : ℕ) [NeZero q] (A b : ℤ) (hk : k.Coprime q) (j : ℕ) :
    ‖Phi.F q k A b j - Phi.C q A‖ ≤ 2 := by
  obtain ⟨d,u,hF,_⟩ := Phi.reduce hk A b
  have he (x : ZMod q) : ‖Phi.E q (A * (x.val : ℤ))‖ = 1 := by
    rw [Phi.eval_E, ZMod.stdAddChar_apply, Circle.norm_coe]
  have hf : ‖Phi.F q k A b j‖ ≤ 1 := by
    rw [hF, Conjectures.SieveParity.KloostermanGeneralWeilBound_aux.reciprocalPhase]
    split
    · rw [ZMod.stdAddChar_apply, Circle.norm_coe]
    · simp
  have hc : ‖Phi.C q A‖ ≤ 1 := by
    rw [Phi.C, norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast NeZero.pos q : (0:ℝ) < q), one_mul]
    refine (norm_sum_le _ _).trans ?_
    simp only [he, sum_const, card_univ, nsmul_eq_mul, mul_one, ZMod.card_units_eq_totient]
    exact_mod_cast Nat.totient_le q
  exact (norm_sub_le _ _).trans ((add_le_add hf hc).trans_eq (by norm_num))

end Hybrid
