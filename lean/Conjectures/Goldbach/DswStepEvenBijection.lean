import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pi

theorem Conjectures.Goldbach.DswStepEvenBijection : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (n : ℕ) (h : Polynomial K),
    2 ≤ n → h.Monic → h.natDegree = n →
    let prime := fun (d : ℕ) (P : Polynomial K) => P.Monic ∧ P.natDegree = d ∧ Irreducible P
    let A := {Q : Polynomial K | prime (n-1) Q ∧ prime n (Q+h)}
    let B := {P : Polynomial K | prime n P ∧ prime (n-1) (h-P)}
    A.Finite ∧ B.Finite ∧ Set.BijOn (fun Q => Q+h) A B ∧ A.ncard = B.ncard) := by
  intro K _ _ _ n h hn _ _ prime A B
  classical
  have neg (x : Polynomial K) : -x = x := by
    ext i
    rw [Polynomial.coeff_neg,CharTwo.neg_eq]
  have bij : Set.BijOn (fun Q => Q+h) A B := by
    refine ⟨?_,?_,?_⟩
    · intro x hx
      exact ⟨hx.2, by rw [show h-(x+h) = x by rw [add_comm x,sub_add_eq_sub_sub,sub_self,zero_sub,neg]];exact hx.1⟩
    · intro x _ y _ e
      exact add_right_cancel e
    · intro y hy
      have e : h-y+h = y := by rw [sub_eq_add_neg,add_comm h,add_assoc,← sub_neg_eq_add h h,neg h,sub_self,add_zero,neg]
      exact ⟨h-y,⟨hy.2, by rw [e];exact hy.1⟩,e⟩
  let c (x : Polynomial K) (i : Fin n) := x.coeff i.val
  have fa : A.Finite := by
    apply Set.Finite.of_injOn (f := c) (t := Set.univ) (fun _ _ => Set.mem_univ _) _ Set.finite_univ
    intro x hx y hy e
    ext i
    by_cases hi : i < n
    · exact congrFun e ⟨i,hi⟩
    have hx' : x.natDegree = n-1 := hx.1.2.1
    have hy' : y.natDegree = n-1 := hy.1.2.1
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : x.natDegree < i),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : y.natDegree < i)]
  exact ⟨fa,fa.of_surjOn _ bij.2.2,bij,bij.ncard_eq⟩
