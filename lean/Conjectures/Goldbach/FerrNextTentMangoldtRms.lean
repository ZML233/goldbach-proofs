import Mathlib
import Conjectures.Goldbach.FerrNextTentPowerParseval

/-!
SPDX-License-Identifier: Apache-2.0
Parseval on units uses TentP.forward by @alkaid910 in
0772874e5693df59003bd6001ef86417d4dbf32b.
The single logarithm comes from majorizing one Mangoldt factor, then
summing the other over the distinct representatives by Chebyshev.
-/

namespace TentRMS
open Finset ArithmeticFunction

lemma unitSum (N : ℕ) [NeZero N] (hn : 4 ≤ N) :
    (∑ a : (ZMod N)ˣ, vonMangoldt (a : ZMod N).val) ≤ (Real.log 4 + 4) * (N:ℝ) := by
  let : Fact (1 < N) := ⟨by omega⟩
  let g := fun a : (ZMod N)ˣ => (a : ZMod N).val
  have hi : Function.Injective g := (ZMod.val_injective N).comp Units.val_injective
  have hs : univ.image g ⊆ Ioc 0 N := by
    intro k hk
    obtain ⟨a,_,rfl⟩ := mem_image.mp hk
    have hz : g a ≠ 0 := by
      intro h
      have ha : (a : ZMod N) = 0 := ZMod.val_injective N (by rw [ZMod.val_zero]; exact h)
      exact a.ne_zero ha
    exact mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hz,(ZMod.val_lt _).le⟩
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N))
  rw [Chebyshev.psi,Nat.floor_natCast,← sum_image (f := fun k => vonMangoldt k) hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => vonMangoldt_nonneg)
end TentRMS

theorem Conjectures.Goldbach.FerrNextTentMangoldtRms : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let W := fun k : ℕ => ((min k (N-k) : ℕ) : ℝ) / (N:ℝ)
    let L := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let F := fun (w : ℕ → ℝ) (χ : DirichletCharacter ℂ N) => ∑ a : (ZMod N)ˣ, (((W (a : ZMod N).val * w (a : ZMod N).val : ℝ) : ℂ) * χ (a : ZMod N))
    (∑ χ : DirichletCharacter ℂ N, ‖F L χ‖^2) ≤ C * (N.totient:ℝ) * (N:ℝ) * Real.log (N:ℝ)) := by
  classical
  refine ⟨Real.log 4 + 4, by positivity, ?_⟩
  intro N inst hn _ W L F
  let r := fun a : (ZMod N)ˣ => ((W (a : ZMod N).val * L (a : ZMod N).val : ℝ) : ℂ)
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ht (a : (ZMod N)ˣ) : ‖r a‖^2 ≤ Real.log N * L (a : ZMod N).val := by
    let k := (a : ZMod N).val
    have hlog : Real.log (k:ℝ) ≤ Real.log (N:ℝ) := by
      by_cases h : k = 0
      · simpa [h] using Real.log_natCast_nonneg N
      exact Real.log_le_log (by positivity) (by exact_mod_cast (ZMod.val_lt (a:ZMod N)).le)
    have hw : W k ≤ 1 := by
      unfold W
      rw [div_le_iff₀ hN,one_mul]
      exact_mod_cast (min_le_right k (N-k)).trans (Nat.sub_le N k)
    have hl : 0 ≤ L k := ArithmeticFunction.vonMangoldt_nonneg
    have ht : W k * L k ≤ L k := mul_le_of_le_one_left hl hw
    have hv : L k ≤ Real.log N := ArithmeticFunction.vonMangoldt_le_log.trans hlog
    change ‖((W k * L k : ℝ) : ℂ)‖^2 ≤ Real.log N * L k
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,sq]
    exact mul_le_mul (ht.trans hv) ht (mul_nonneg (by unfold W; positivity) hl)
      (Real.log_natCast_nonneg N)
  change (∑ χ, ‖TentP.hat r χ‖^2) ≤ _
  rw [TentP.forward]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => ht a)
  rw [← Finset.mul_sum] at h
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
    (TentRMS.unitSum N hn) (Real.log_natCast_nonneg N))) (Nat.cast_nonneg N.totient)).trans_eq ?_
  ring
