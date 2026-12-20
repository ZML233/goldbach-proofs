import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz65vThin : (by
  classical
  exact
    ∀ (S : Finset ℕ) (a : ℕ → ℚ) (f g : Finset ℕ → ℚ),
      (∀ p ∈ S, 0 ≤ a p ∧ a p ≤ 1) →
      let A := fun T : Finset ℕ => ∏ p ∈ T, a p
      let mu := fun T : Finset ℕ => A T * ∏ p ∈ S \ T, (1 - a p)
      let F := fun (u : Finset ℕ → ℚ) (T : Finset ℕ) => ∑ U ∈ T.powerset, u U
      (∀ u : Finset ℕ → ℚ, (∑ T ∈ S.powerset, mu T * F u T) =
        ∑ U ∈ S.powerset, A U * u U) ∧
      (∑ T ∈ S.powerset, mu T * F f T * F g T) =
        ∑ U ∈ S.powerset, ∑ V ∈ S.powerset, A (U ∪ V) * f U * g V) := by
  classical

  intro S a f g _ A mu F
  have moment (U) (h : U ∈ S.powerset) :
      (∑ T ∈ S.powerset, if U ⊆ T then mu T else 0) = A U := by
    let b := fun i => if i ∈ U then (0:ℚ) else 1-a i
    have e : (∏ i ∈ S, (a i+b i)) = A U := by
      have l (i) : a i+b i = if i ∈ U then a i else 1 := by unfold b;split <;> ring
      simp_rw [l]
      rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (Finset.mem_powerset.mp h)]
    rw [← e,Finset.prod_add]
    apply Finset.sum_congr rfl
    intro T _
    by_cases u : U ⊆ T
    · simp only [u,ite_true,mu,A]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      simp [b,show i ∉ U from fun m => (Finset.mem_sdiff.mp hi).2 (u m)]
    obtain ⟨i,m,n⟩ := Finset.not_subset.mp u
    have z := Finset.prod_eq_zero (f := b) (Finset.mem_sdiff.mpr ⟨(Finset.mem_powerset.mp h) m,n⟩) (by simp [b,m])
    simp [u,z]
  have form (u : Finset ℕ → ℚ) (T) (h : T ∈ S.powerset) :
      F u T = ∑ U ∈ S.powerset, if U ⊆ T then u U else 0 := by
    rw [← Finset.sum_filter]
    have e : S.powerset.filter (fun U => U ⊆ T) = T.powerset := by
      ext U
      simp only [Finset.mem_filter,Finset.mem_powerset]
      exact ⟨And.right,fun m => ⟨m.trans (Finset.mem_powerset.mp h),m⟩⟩
    rw [e]
  constructor
  · intro u
    rw [Finset.sum_congr rfl (fun T h => congrArg (fun v => mu T*v) (form u T h))]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro U h
    rw [← moment U h,Finset.sum_mul]
    simp [mul_ite,ite_mul]
  have expand (T) (h : T ∈ S.powerset) :
      mu T*F f T*F g T = ∑ U ∈ S.powerset, ∑ V ∈ S.powerset,
        (if U ∪ V ⊆ T then mu T else 0)*f U*g V := by
    rw [form f T h,form g T h]
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro U _
    apply Finset.sum_congr rfl
    intro V _
    simp only [Finset.union_subset_iff]
    split_ifs <;> simp_all only [mul_zero,zero_mul] <;> tauto
  rw [Finset.sum_congr rfl expand,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U hu
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro V hv
  rw [← Finset.sum_mul,← Finset.sum_mul,moment _ (Finset.mem_powerset.mpr
    (Finset.union_subset (Finset.mem_powerset.mp hu) (Finset.mem_powerset.mp hv)))]
