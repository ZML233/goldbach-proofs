import Conjectures.TwinPrimes.OddtwinElementaryKernelTransport.Linear

namespace ElementaryKernelTransport

open Finset
open scoped Classical

private lemma first_center (n : ℕ) (I : Set ℝ) :
    Zc n 1 I = fun m => Zc n 2 I m + Z n I (fun _ => 1) m := by
  funext m
  unfold Zc Z
  rw [← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  dsimp only
  split_ifs <;> ring

private lemma third_center (n : ℕ) (I : Set ℝ) :
    Zc n 3 I = fun m => Zc n 2 I m - Z n I (fun _ => 1) m := by
  funext m
  unfold Zc Z
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  dsimp only
  split_ifs <;> ring

-- 两次相邻差消去常数项和一次项，只留下二次项。
lemma difference {F : Type} [Field F] [Fintype F]
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :
    remainder 1 κ n s h - 2 * remainder 2 κ n s h + remainder 3 κ n s h =
      2 * D κ n s h (flat n) (flat n) := by
  have plus (f g b : Multiset ℕ → ℝ) :
      D κ n s h b (fun m => f m + g m) = D κ n s h b f + D κ n s h b g := by
    rw [D_symm, D_add, D_symm κ n s h f b, D_symm κ n s h g b]
  have minus (f g b : Multiset ℕ → ℝ) :
      D κ n s h b (fun m => f m - g m) = D κ n s h b f - D κ n s h b g := by
    rw [D_symm, D_sub, D_symm κ n s h f b, D_symm κ n s h g b]
  unfold remainder d flat
  simp only [first_center, third_center, D_add, D_sub, plus, minus]
  ring

end ElementaryKernelTransport
