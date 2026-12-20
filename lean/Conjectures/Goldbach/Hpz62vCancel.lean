import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz62vCancel : (by
  classical
  exact
    ∀ (I : Finset ℕ) (c : ℕ → ℕ → ℚ),
      let valid := fun (p q : ℕ → ℚ) (M : ℕ → ℕ → ℚ) =>
        (∀ i ∈ I, ∀ j ∈ I, 0 ≤ M i j) ∧
        (∀ i ∈ I, (∑ j ∈ I, M i j) ≤ p i) ∧
        (∀ j ∈ I, (∑ i ∈ I, M i j) ≤ q j)
      let cost := fun (p q : ℕ → ℚ) (M : ℕ → ℕ → ℚ) =>
        (∑ i ∈ I, (p i + q i)) - ∑ i ∈ I, ∑ j ∈ I, (2 - c i j) * M i j
      (∀ i ∈ I, c i i = 0) →
      (∀ i ∈ I, ∀ j ∈ I, 0 ≤ c i j ∧ c i j ≤ 1) →
      (∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, c i k ≤ c i j + c j k) →
      ∀ (p q : ℕ → ℚ) (M : ℕ → ℕ → ℚ), valid p q M →
        ∃ N, valid p q N ∧ cost p q N ≤ cost p q M ∧ ∀ i ∈ I, N i i = min (p i) (q i)) := by
  classical

  intro I c valid cost diag bounds tri p q M v
  have sat (P Q : ℕ → ℚ) (F : ℕ → ℕ → ℚ) (h : valid P Q F) (i) (hi : i ∈ I) :
      F i i ≤ min (P i) (Q i) := by
    exact le_min ((Finset.single_le_sum (f := F i) (h.1 i hi) hi).trans (h.2.1 i hi))
      ((Finset.single_le_sum (f := fun k => F k i) (fun k hk => h.1 k hk i hi) hi).trans (h.2.2 i hi))
  have step (F : ℕ → ℕ → ℚ) (h : valid p q F) (a) (ha : a ∈ I) :
      ∃ N, valid p q N ∧ cost p q N ≤ cost p q F ∧ N a a = min (p a) (q a) ∧
        ∀ i ∈ I, F i i ≤ N i i := by
    rcases (sat p q F h a ha).eq_or_lt with e|e
    · exact ⟨F,h,le_rfl,e,fun _ _ => le_rfl⟩
    let t := min (p a) (q a)-F a a
    have tp : 0 < t := sub_pos.mpr e
    have cut (f : ℕ → ℚ) (b : ℚ) (pos : ∀ i ∈ I, 0 ≤ f i)
        (u : (∑ i ∈ I, f i) ≤ b) (l : t ≤ b-f a) :
        ∃ R : ℕ → ℚ, R a = 0 ∧ (∀ i ∈ I, 0 ≤ R i ∧ R i ≤ f i) ∧
          (∑ i ∈ I, R i) ≤ t ∧ (∑ i ∈ I, f i) - (∑ i ∈ I, R i) + t ≤ b := by
      let d := t/(b-f a)
      have bp : 0 < b-f a := tp.trans_le l
      have dn : 0 ≤ d := div_nonneg tp.le bp.le
      have du : d ≤ 1 := (div_le_one bp).mpr l
      have eq : d*(b-f a) = t := div_mul_cancel₀ _ bp.ne'
      let R := fun i => d*f i-(if i = a then d*f a else 0)
      have z : (∑ i ∈ I, R i) = d*((∑ i ∈ I, f i)-f a) := by
        simp [R,Finset.sum_sub_distrib,← Finset.mul_sum,ha,mul_sub]
      refine ⟨R,by simp [R],?_,?_,?_⟩
      · intro i hi
        by_cases k : i = a
        · simpa [R,k] using pos a ha
        simpa [R,k] using And.intro (mul_nonneg dn (pos i hi)) (mul_le_of_le_one_left (pos i hi) du)
      · rw [z]
        nlinarith
      rw [z]
      nlinarith [mul_nonneg (sub_nonneg.mpr du) (sub_nonneg.mpr u)]
    obtain ⟨R,ra,rp,ru,rr⟩ := cut (F a) (p a) (h.1 a ha) (h.2.1 a ha) (sub_le_sub (min_le_left _ _) le_rfl)
    obtain ⟨S,sa,sp,su,ss⟩ := cut (fun i => F i a) (q a) (fun i hi => h.1 i hi a ha) (h.2.2 a ha)
      (sub_le_sub (min_le_right _ _) le_rfl)
    let T := fun i j => S i * R j / t
    have tr (i) (hi : i ∈ I) : (∑ j ∈ I, T i j) ≤ S i := by
      unfold T
      simp only [div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum]
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ tp).mpr (mul_le_mul_of_nonneg_left ru (sp i hi).1)
    have tc (j) (hj : j ∈ I) : (∑ i ∈ I, T i j) ≤ R j := by
      unfold T
      simp only [div_eq_mul_inv,← Finset.sum_mul]
      rw [← div_eq_mul_inv]
      apply (div_le_iff₀ tp).mpr
      rw [mul_comm (R j)]
      exact mul_le_mul_of_nonneg_right su (rp j hj).1
    have nn (i) (hi : i ∈ I) (j) (hj : j ∈ I) : 0 ≤ T i j :=
      div_nonneg (mul_nonneg (sp i hi).1 (rp j hj).1) tp.le
    let N := fun i j => F i j - (if i = a then R j else 0) - (if j = a then S i else 0) +
      (if i = a then (if j = a then t else 0) else 0) + T i j
    have atA : N a a = min (p a) (q a) := by simp [N,T,ra,sa,t]
    refine ⟨N,?_,?_,atA,?_⟩
    · refine ⟨?_,?_,?_⟩
      · intro i hi j hj
        by_cases k : i = a
        · subst i
          by_cases l : j = a
          · subst j
            rw [atA]
            exact (h.1 a ha a ha).trans (sat p q F h a ha)
          simpa [N,T,l,sa] using sub_nonneg.mpr (rp j hj).2
        by_cases l : j = a
        · subst j
          simpa [N,T,k,ra] using sub_nonneg.mpr (sp i hi).2
        simpa [N,k,l] using add_nonneg (h.1 i hi j hj) (nn i hi j hj)
      · intro i hi
        by_cases k : i = a
        · subst i
          simpa [N,T,sa,Finset.sum_add_distrib,Finset.sum_sub_distrib,ha] using rr
        simp only [N,k,ite_false,sub_zero,add_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,
          Finset.sum_ite_eq',ha,ite_true]
        linarith [tr i hi,h.2.1 i hi]
      intro j hj
      by_cases k : j = a
      · subst j
        simpa [N,T,ra,Finset.sum_add_distrib,Finset.sum_sub_distrib,ha] using ss
      simp only [N,k,ite_false,ite_self,sub_zero,add_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,
        Finset.sum_ite_eq',ha,ite_true]
      linarith [tc j hj,h.2.2 j hj]
    · have mass : (∑ i ∈ I, S i)+(∑ j ∈ I, R j) ≤ t+∑ i ∈ I, ∑ j ∈ I, T i j := by
        unfold T
        simp only [div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum]
        rw [← div_eq_mul_inv,← sub_le_iff_le_add',le_div_iff₀ tp]
        nlinarith [mul_nonneg (sub_nonneg.mpr ru) (sub_nonneg.mpr su)]
      have l := Finset.sum_le_sum (s := I) (fun i hi =>
        mul_le_mul_of_nonneg_left (tr i hi) (bounds i hi a ha).1)
      have r := Finset.sum_le_sum (s := I) (fun j hj =>
        mul_le_mul_of_nonneg_left (tc j hj) (bounds a ha j hj).1)
      simp only [Finset.mul_sum] at l r
      rw [Finset.sum_comm] at r
      have g := Finset.sum_le_sum (s := I) (fun i hi => Finset.sum_le_sum (s := I)
        (fun j hj => mul_le_mul_of_nonneg_right (tri i hi a ha j hj) (nn i hi j hj)))
      simp only [add_mul,Finset.sum_add_distrib] at g
      unfold cost N
      simp only [mul_add,mul_sub,mul_ite,mul_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,
        Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',ha,ite_true,diag a ha,sub_zero]
      simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
      linarith
    intro i hi
    by_cases k : i = a
    · subst i
      rw [atA]
      exact sat p q F h a ha
    simpa [N,k] using le_add_of_nonneg_right (a := F i i) (nn i hi i hi)
  have build (J : Finset ℕ) (sub : J ⊆ I) :
      ∃ N, valid p q N ∧ cost p q N ≤ cost p q M ∧ ∀ i ∈ J, N i i = min (p i) (q i) := by
    induction J using Finset.induction_on with
    | empty => exact ⟨M,v,le_rfl,by simp⟩
    | @insert a J _ ih =>
      obtain ⟨F,h,l,u⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) sub)
      obtain ⟨N,g,r,e,mono⟩ := step F h a (sub (Finset.mem_insert_self _ _))
      refine ⟨N,g,r.trans l,?_⟩
      intro i hi
      have m := sub hi
      rcases Finset.mem_insert.mp hi with rfl|k
      · exact e
      exact le_antisymm (sat p q N g i m) ((u i k).symm.le.trans (mono i m))
  exact build I (Finset.Subset.refl I)
