import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin

theorem Conjectures.Goldbach.Hpz55vBudget : (by
  classical
  exact
    ∀ (I : Finset ℕ) (m w : ℕ → ℕ) (H : ℕ),
      0 < H → (∀ i ∈ I, 0 < m i) →
      ∃ B : ℕ,
        IsGreatest {b : ℕ | ∃ x y : ℕ, x < y ∧ y ≤ H ∧
          b = ∑ i ∈ I.filter (fun i => x % m i = y % m i), w i} B ∧
        IsGreatest {b : ℕ | ∃ J ⊆ I, J.lcm m ≤ H ∧ b = ∑ i ∈ J, w i} B) := by
  classical
  intro I m w H h hm
  let T := I.powerset.filter (fun J => J.lcm m ≤ H)
  have ne : T.Nonempty := ⟨∅,by simp [T]; exact h⟩
  obtain ⟨J,hJ,v⟩ := Finset.exists_max_image T (fun K => ∑ i ∈ K, w i) ne
  have sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
  have le := (Finset.mem_filter.mp hJ).2
  have pos : 0 < J.lcm m := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr
    (fun i hi => (hm i (sub hi)).ne'))
  have bound (x y : ℕ) (e : x < y) (hy : y ≤ H) :
      (∑ i ∈ I.filter (fun i => x % m i = y % m i), w i) ≤ ∑ i ∈ J, w i := by
    apply v
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
    have div : (I.filter (fun i => x % m i = y % m i)).lcm m ∣ y-x := by
      apply Finset.lcm_dvd
      intro i hi
      exact (Nat.modEq_iff_dvd' e.le).mp (Finset.mem_filter.mp hi).2
    exact (Nat.le_of_dvd (by omega) div).trans (by omega)
  refine ⟨∑ i ∈ J, w i, ⟨⟨0,J.lcm m,pos,le,?_⟩,?_⟩,⟨⟨J,sub,le,rfl⟩,?_⟩⟩
  · refine le_antisymm (Finset.sum_le_sum_of_subset ?_) (bound _ _ pos le)
    intro i hi
    exact Finset.mem_filter.mpr ⟨sub hi,(Nat.modEq_iff_dvd' pos.le).mpr
      (by rw [Nat.sub_zero]; exact Finset.dvd_lcm hi)⟩
  · rintro _ ⟨x,y,e,f,rfl⟩
    exact bound x y e f
  · rintro _ ⟨K,s,t,rfl⟩
    exact v K (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr s,t⟩)
