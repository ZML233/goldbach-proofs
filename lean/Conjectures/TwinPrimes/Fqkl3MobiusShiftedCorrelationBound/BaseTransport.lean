import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.HyperKloosterman
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.Bridge

/- Arithmetic for the constant term and for changing the finite field.
   The two unit sums use the reindexing in Fqkl3CompletedDegenerateAndFlat and
   the expansion of Fqkl3Kl3WeilBoundAllOddFq, based on the Deligne1977
   hyper-Kloosterman modules and Google DeepMind formal-papers under Apache-2.0. -/
open Finset
open scoped Classical
noncomputable section
namespace Kl3Mill
variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]

lemma splitSum (f : F → ℂ) :
    (∑ x, f x) = (∑ u : Fˣ, f (u : F)) + f 0 := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : F))]
  congr 1
  symm
  refine Finset.sum_bij (fun u _ => (u : F)) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun u _ => mem_erase.mpr ⟨u.ne_zero,mem_univ _⟩
  · exact fun _ _ _ _ h => Units.ext h
  · exact fun s hs => ⟨Units.mk0 s (mem_erase.mp hs).1,mem_univ _,rfl⟩

lemma cubic_zero (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) : cubic ψ 0 = 1 := by
  have h : ∑ x : Fˣ, ψ (x : F) = -1 := by
    have H := AddChar.sum_eq_zero_of_ne_one hψ
    rw [splitSum, AddChar.map_zero_eq_one] at H
    exact eq_neg_of_add_eq_zero_left H
  unfold cubic
  simp only [zero_div, add_zero, AddChar.map_add_eq_mul, ← Finset.mul_sum,
    ← Finset.sum_mul, h, neg_mul_neg, one_mul]

lemma cubic_unit (ψ : AddChar F ℂ) (u : Fˣ) :
    cubic ψ (u : F) = ψ.hyperKloostermanSum 3 u := by
  classical
  rw [AddChar.hyperKloostermanSum_succ ψ 2 u]
  simp_rw [AddChar.hyperKloostermanSum_succ ψ 1, AddChar.hyperKloostermanSum_one, sum_mul]
  unfold cubic
  refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
  rw [← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul]
  congr 1
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_rev, div_eq_mul_inv]
  ring

lemma completed_unit (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (a b : Fˣ) :
    completed ψ a b =
      (∑ y : Fˣ, ψ (y : F) * ψ.hyperKloostermanSum 3 (a*y) *
        ψ.hyperKloostermanSum 3 (b*y)) + 1 := by
  unfold completed
  rw [splitSum, mul_zero, mul_zero, AddChar.map_zero_eq_one, cubic_zero ψ hψ, one_mul, one_mul]
  refine congrArg (fun z : ℂ => z + 1) ?_
  apply sum_congr rfl
  intro y _
  rw [← Units.val_mul, ← Units.val_mul, cubic_unit, cubic_unit]

lemma completed_ringEquiv (e : F ≃+* E) (ψ : AddChar E ℂ) (a b : F) :
    completed (ψ.compAddMonoidHom e.toAddMonoidHom) a b =
      completed ψ (e a) (e b) := by
  have h (x : F) : cubic (ψ.compAddMonoidHom e.toAddMonoidHom) x = cubic ψ (e x) := by
    unfold cubic
    refine Fintype.sum_equiv (Units.mapEquiv e.toMulEquiv) _ _ (fun u =>
      Fintype.sum_equiv (Units.mapEquiv e.toMulEquiv) _ _ (fun v => ?_))
    change ψ (e ((u : F) + (v : F) + x / ((u : F) * v))) =
      ψ (e (u : F) + e (v : F) + e x / (e (u : F) * e (v : F)))
    rw [map_add e, map_add e, map_div₀ e, map_mul e]
  unfold completed
  refine Fintype.sum_equiv e.toEquiv _ _ (fun y => ?_)
  rw [h, h, map_mul, map_mul]
  rfl

end Kl3Mill
end
