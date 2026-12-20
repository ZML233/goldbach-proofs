import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Hpz62aSample : (by
  classical
  exact
    ∀ (n : ℕ) [NeZero n] (H : Finset (ZMod n)) (f : ZMod n → ℤ),
      (∀ t : ZMod n, ∃ h ∈ H, ∃ k ∈ H, h-k = t) →
      let d := fun i h : ZMod n => f (i+h) - f i
      (∑ i, ∑ j, (f i - f j)^2) + 2 * (∑ i, (∑ h ∈ H, d i h)^2) ≤
        2 * (H.card : ℤ) * (∑ i, ∑ h ∈ H, (d i h)^2)) := by
  classical

  intro n _ H f cover d
  let E := fun t => ∑ i, (f (i+t)-f i)^2
  have bound : (∑ t, E t) ≤ ∑ h ∈ H, ∑ k ∈ H, E (h-k) := by
    let F := fun p : ZMod n × ZMod n => p.1-p.2
    have a : (H ×ˢ H).image F = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro t
      obtain ⟨i,u,j,v,e⟩ := cover t
      exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr ⟨u,v⟩,e⟩
    rw [← a]
    conv => rhs; rw [← Finset.sum_product']
    apply Finset.sum_image_le_of_nonneg
    intro t _
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have left : (∑ i, ∑ j, (f i-f j)^2) = ∑ t, E t := by
    unfold E
    rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ) (f := fun t i => (f (i+t)-f i)^2)]
    apply Finset.sum_congr rfl
    intro i _
    exact (Equiv.sum_comp (Equiv.addLeft i) (fun t => (f t-f i)^2)).symm
  have row (h k) : E (h-k) = ∑ i, (d i h-d i k)^2 := by
    unfold E
    rw [← Equiv.sum_comp (Equiv.addRight k) (fun i => (f (i+(h-k))-f i)^2)]
    apply Finset.sum_congr rfl
    intro i _
    change (f (i+k+(h-k))-f (i+k))^2 = _
    rw [show i+k+(h-k)=i+h by ring]
    unfold d
    ring
  simp_rw [row] at bound
  simp_rw [Finset.sum_comm (s := H) (t := Finset.univ)] at bound
  rw [left]
  apply (add_le_add_left bound _).trans
  rw [Finset.mul_sum,Finset.mul_sum (s := Finset.univ),← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,← Finset.mul_sum,← Finset.sum_mul]
  exact le_of_eq (by ring)
