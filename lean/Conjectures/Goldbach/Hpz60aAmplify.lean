import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset

theorem Conjectures.Goldbach.Hpz60aAmplify : (by
  classical
  exact
    ∀ (n : ℕ) (D : Finset ℕ) (X Y : Fin n → Finset ℕ),
      (∀ i, X i ⊆ D ∧ Y i ⊆ D) →
      let H := fun (Z : Fin n → Finset ℕ) (S : Finset ℕ) =>
        ((Finset.univ.filter (fun i => Z i = S)).card : ℤ)
      let C := fun (Z : Fin n → Finset ℕ) (T : Finset ℕ) =>
        ((Finset.univ.filter (fun i => T ⊆ Z i)).card : ℤ)
      (∑ S ∈ D.powerset, |H X S - H Y S|) ≤
        ∑ T ∈ D.powerset, (2 : ℤ)^T.card * |C X T - C Y T|) := by
  classical
  have atoms :
    ∀ (n : ℕ) (D : Finset ℕ) (X : Fin n → Finset ℕ),
      (∀ i, X i ⊆ D) →
      let H := fun S : Finset ℕ => ((Finset.univ.filter (fun i => X i = S)).card : ℤ)
      let C := fun T : Finset ℕ => ((Finset.univ.filter (fun i => T ⊆ X i)).card : ℤ)
      ∀ S ∈ D.powerset, H S =
        ∑ T ∈ D.powerset.filter (fun T => S ⊆ T), (-1 : ℤ)^(T.card - S.card) * C T := by
    intro n D X sub H C S _
    let J := D.powerset.filter fun T => S ⊆ T
    have loc (i) : (∑ T ∈ J, (-1:ℤ)^(T.card-S.card) * (if T ⊆ X i then 1 else 0)) =
        if X i = S then 1 else 0 := by
      simp only [mul_ite,mul_one,mul_zero,← Finset.sum_filter]
      by_cases h : S ⊆ X i
      · have eq : (∑ T ∈ J.filter (fun T => T ⊆ X i), (-1:ℤ)^(T.card-S.card)) =
            ∑ A ∈ (X i \ S).powerset, ∏ _a ∈ A, (-1:ℤ) := by
          symm
          refine Finset.sum_bij (fun A _ => S ∪ A) ?_ ?_ ?_ ?_
          · intro A m
            have a := Finset.mem_powerset.mp m
            have b := Finset.union_subset h (a.trans Finset.sdiff_subset)
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (b.trans (sub i)),
              Finset.subset_union_left⟩,b⟩
          · intro A m B l e
            have d (U) (u : U ∈ (X i \ S).powerset) : (S ∪ U) \ S = U := by
              ext x
              have z : x ∈ U → x ∉ S := fun a => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp u a)).2
              simp only [Finset.mem_sdiff,Finset.mem_union]
              tauto
            exact (d A m).symm.trans ((congrArg (fun U => U \ S) e).trans (d B l))
          · intro T m
            obtain ⟨a,b⟩ := Finset.mem_filter.mp m
            have s := (Finset.mem_filter.mp a).2
            exact ⟨T \ S,Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff b (Finset.Subset.refl _)),
              Finset.union_sdiff_of_subset s⟩
          · intro A m
            have dis : Disjoint S A := Finset.sdiff_disjoint.symm.mono_right (Finset.mem_powerset.mp m)
            rw [Finset.card_union_of_disjoint dis,Nat.add_sub_cancel_left,Finset.prod_const]
        rw [eq,← Finset.prod_one_add]
        by_cases e : X i = S
        · simp [e]
        · have u : (X i \ S).Nonempty := Finset.sdiff_nonempty.mpr (fun a => e (Finset.Subset.antisymm a h))
          obtain ⟨x,hx⟩ := u
          rw [Finset.prod_eq_zero hx (by simp)]
          simp [e]
      · have z : J.filter (fun T => T ⊆ X i) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro T m
          obtain ⟨a,b⟩ := Finset.mem_filter.mp m
          exact h ((Finset.mem_filter.mp a).2.trans b)
        have n : X i ≠ S := fun e => h (e ▸ Finset.Subset.refl _)
        simp [n,z]
    have c (T) : C T = ∑ i, if T ⊆ X i then (1:ℤ) else 0 := by rw [← Finset.sum_filter];simp [C]
    simp only [c,Finset.mul_sum]
    rw [Finset.sum_comm]
    change H S = ∑ i, ∑ T ∈ J, _
    simp only [loc,← Finset.sum_filter]
    simp [H]
  intro n D X Y sub H C
  let f := fun T => |C X T - C Y T|
  have bd (S) (hs : S ∈ D.powerset) :
      |H X S - H Y S| ≤ ∑ T ∈ D.powerset.filter (fun T => S ⊆ T), f T := by
    have h (Z : Fin n → Finset ℕ) (p : ∀ i, Z i ⊆ D) :
        H Z S = ∑ T ∈ D.powerset.filter (fun T => S ⊆ T), (-1:ℤ)^(T.card-S.card)*C Z T :=
      atoms n D Z p S hs
    rw [h X (fun i => (sub i).1),h Y (fun i => (sub i).2),← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro T _
    rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  apply (Finset.sum_le_sum bd).trans
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro T ht
  have e : D.powerset.filter (fun S => S ⊆ T) = T.powerset := by
    ext S
    simp only [Finset.mem_filter,Finset.mem_powerset]
    exact ⟨And.right,fun h => ⟨h.trans (Finset.mem_powerset.mp ht),h⟩⟩
  rw [← Finset.sum_filter,e,Finset.sum_const,Finset.card_powerset,nsmul_eq_mul]
  simp [f]
