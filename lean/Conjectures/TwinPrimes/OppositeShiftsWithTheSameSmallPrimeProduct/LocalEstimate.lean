import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.PerA
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.Cutoff

open private hS_le_sq from Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.PerA
open Finset Filter Topology KcShiftP71 KcShiftP71.TypeI

noncomputable section
namespace OppositeT75

def LocalEstimate : Prop :=
  ∀ W : ℕ, 2 ≤ W → ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℝ in atTop,
    ∀ Y : ℝ, x ^ (3/5:ℝ) ≤ Y →
    ∀ a b lo hi : ℕ, ∀ r : Bool, Frame W (a*b) lo hi r x Y (cutU x) →
    1 ≤ a → (a:ℝ) ≤ cutZ x → b.Prime → cutU x ^ 2 < (b:ℝ) →
    |phiRow W (a*b) lo hi r (-2) (cutZ x) (cutU x) -
      phiRow W (a*b) lo hi (!r) 2 (cutZ x) (cutU x)| ≤ D * Y / Real.log x ^ 10

lemma local_estimate : LocalEstimate := by
  intro W hW
  obtain ⟨D,hD,H⟩ := cost_bound W hW
  refine ⟨D,hD,?_⟩
  filter_upwards [H,cutZ_atTop.eventually_ge_atTop 2,cut_mod W,eventually_ge_atTop 1]
    with x hc hz hm hx
  intro Y hY a b lo hi r F ha haz hb hbU
  refine le_trans (local_diff (R := cutR x) ?_) (hc Y hY)
  refine ⟨F,hz,Real.rpow_le_self_of_one_le hx (by norm_num),?_,hm Y hY⟩
  intro i hi' hκ
  have hne := hS_ne_zero _ _ hi'
  have hR := (Rz_eq_one_iff (cutZ x) hne).mp (κS_rough _ _ i hi' hκ)
  apply Nat.Coprime.mul_left
  · apply Nat.coprime_of_dvd
    intro p hp hpa hpi
    exact (hR p hp hpi).not_ge ((by exact_mod_cast Nat.le_of_dvd ha hpa : (p:ℝ) ≤ a).trans haz)
  · apply hb.coprime_iff_not_dvd.mpr
    intro hbi
    have hbi' : (b:ℝ) ≤ (hS i:ℝ) := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hbi
    exact hbU.not_ge (hbi'.trans (hS_le_sq _ F.hu hi'))

end OppositeT75
