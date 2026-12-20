import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Hpz47aBoundary : (by
  classical
  exact
    ∀ (T : Finset ℕ) (w : ℕ → ℤ) (s g : ℕ → ℕ) (U : Finset ℕ), U ⊆ T →
      (∀ i ∈ T, s i ∈ T ∧ s (s i) = i ∧ w (s i) = -w i ∧ g (s i) = g i) →
      (∑ x ∈ U.image g, |∑ i ∈ U.filter (fun i => g i = x), w i|) ≤
        ∑ i ∈ U.filter (fun i => s i ∉ U), |w i|) := by
  classical
  intro T w s g U hu h
  let B := U.filter (fun i => s i ∉ U)
  have map : (B : Set ℕ).MapsTo g (U.image g) :=
    fun i hi => Finset.mem_image_of_mem g (Finset.mem_filter.mp hi).1
  change _ ≤ ∑ i ∈ B, |w i|
  rw [← Finset.sum_fiberwise_of_maps_to map]
  apply Finset.sum_le_sum
  intro x _
  let F := U.filter (fun i => g i = x)
  let C := F.filter (fun i => s i ∈ U)
  have p (i) (hi : i ∈ C) : s i ∈ C ∧ s (s i) = i ∧ w (s i) = -w i := by
    obtain ⟨hf,hs⟩ := Finset.mem_filter.mp hi
    obtain ⟨u,e⟩ := Finset.mem_filter.mp hf
    obtain ⟨_,a,b,c⟩ := h i (hu u)
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hs,c.trans e⟩,a.symm ▸ u⟩,a,b⟩
  have z : ∑ i ∈ C, w i = 0 := by
    have e : (∑ i ∈ C, w i) = -(∑ i ∈ C, w i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_bij' (fun i _ => s i) (fun i _ => s i) (fun i hi => (p i hi).1)
        (fun i hi => (p i hi).1) (fun i hi => (p i hi).2.1) (fun i hi => (p i hi).2.1)
        (fun i hi => by rw [(p i hi).2.2,neg_neg])
    omega
  have eq : B.filter (fun i => g i = x) = F.filter (fun i => s i ∉ U) := by
    ext i; simp only [B,F,Finset.mem_filter]; grind
  change |∑ i ∈ F, w i| ≤ _
  rw [eq,← Finset.sum_filter_add_sum_filter_not F (fun i => s i ∈ U) w,z,zero_add]
  exact Finset.abs_sum_le_sum_abs _ _
