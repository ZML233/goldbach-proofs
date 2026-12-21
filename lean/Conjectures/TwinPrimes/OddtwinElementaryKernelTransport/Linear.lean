import Conjectures.TwinPrimes.OddtwinElementaryKernelTransport.Defs

namespace ElementaryKernelTransport
open Finset
open scoped Classical

variable {F : Type} [Field F] [Fintype F]

lemma D_symm (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (f g : Multiset ℕ → ℝ) :
    D κ n s h f g = D κ n s h g f := by
  unfold D
  rw [add_comm]

lemma D_add (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (f g b : Multiset ℕ → ℝ) :
    D κ n s h (fun m => f m + g m) b = D κ n s h f b + D κ n s h g b := by
  have hm : model κ n (fun m => f m + g m) = model κ n f + model κ n g := by
    unfold model
    simp only [mul_add, sum_add_distrib]
  have hr : emp κ n s h b (fun m => f m + g m) = emp κ n s h b f + emp κ n s h b g := by
    unfold emp
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun _ _ => ?_
    dsimp only
    rw [ite_add_ite, zero_add]
    exact if_congr Iff.rfl (mul_add _ _ _) rfl
  have hl : emp κ n s h (fun m => f m + g m) b = emp κ n s h f b + emp κ n s h g b := by
    unfold emp
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun _ _ => ?_
    dsimp only
    rw [ite_add_ite, zero_add]
    exact if_congr Iff.rfl (add_mul _ _ _) rfl
  unfold D dir
  rw [hr, hl, hm]
  ring

lemma D_sub (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (f g b : Multiset ℕ → ℝ) :
    D κ n s h (fun m => f m - g m) b = D κ n s h f b - D κ n s h g b := by
  rw [eq_sub_iff_add_eq, ← D_add]
  simp only [sub_add_cancel]

end ElementaryKernelTransport
