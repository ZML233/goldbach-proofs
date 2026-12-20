import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Hpz57sInversion : (by
  classical
  exact
    ∀ (X : Finset ℕ) (R : ℕ → ℕ → Prop) (f g : ℕ → ℚ) (d a b : ℚ),
      let ok := fun S : Finset ℕ => S ⊆ X ∧ ∀ i ∈ S, ∀ j ∈ X, R i j → j ∈ S
      0 ≤ d → (∀ i ∈ X, g i + d ≤ f i) →
      ∀ U V : Finset ℕ, ok U → ok V →
        (∀ S : Finset ℕ, ok S → (∑ i ∈ S, f i) ≤ (∑ i ∈ U, f i) + a) →
        (∀ S : Finset ℕ, ok S → (∑ i ∈ S, g i) ≤ (∑ i ∈ V, g i) + b) →
        d * ((V \ U).card : ℚ) ≤ a + b) := by
  classical
  intro X R f g d a b ok _hd hfg U V hU hV hUmax hVmax
  have hUV_union : ok (U ∪ V) := by
    refine ⟨Finset.union_subset hU.1 hV.1, ?_⟩
    intro i hi j hj hR
    rcases Finset.mem_union.mp hi with hiU | hiV
    · exact Finset.mem_union_left V (hU.2 i hiU j hj hR)
    · exact Finset.mem_union_right U (hV.2 i hiV j hj hR)
  have hUV_inter : ok (U ∩ V) := by
    refine ⟨Finset.inter_subset_left.trans hU.1, ?_⟩
    intro i hi j hj hR
    rcases Finset.mem_inter.mp hi with ⟨hiU, hiV⟩
    exact Finset.mem_inter.mpr ⟨hU.2 i hiU j hj hR, hV.2 i hiV j hj hR⟩
  have h1 : (∑ i ∈ U ∪ V, f i) ≤ (∑ i ∈ U, f i) + a := hUmax (U ∪ V) hUV_union
  have h2 : (∑ i ∈ U ∩ V, g i) ≤ (∑ i ∈ V, g i) + b := hVmax (U ∩ V) hUV_inter
  have hU_union_sdiff : U ∪ (V \ U) = U ∪ V := Finset.union_sdiff_self_eq_union
  have hdisj1 : Disjoint U (V \ U) := Finset.disjoint_sdiff
  have hsum_f : (∑ i ∈ U ∪ V, f i) = (∑ i ∈ U, f i) + (∑ i ∈ V \ U, f i) := by
    rw [← hU_union_sdiff, Finset.sum_union hdisj1]
  have hV_eq : (U ∩ V) ∪ (V \ U) = V := by
    rw [Finset.inter_comm, Finset.union_comm, Finset.sdiff_union_inter]
  have hdisj2 : Disjoint (U ∩ V) (V \ U) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
  have hsum_g : (∑ i ∈ V, g i) = (∑ i ∈ U ∩ V, g i) + (∑ i ∈ V \ U, g i) := by
    have h := Finset.sum_union (f := g) hdisj2
    rwa [hV_eq] at h
  have hsum_le : (∑ i ∈ V \ U, (g i + d)) ≤ ∑ i ∈ V \ U, f i := by
    apply Finset.sum_le_sum
    intro i hi
    exact hfg i (hV.1 (Finset.mem_sdiff.mp hi).1)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm] at hsum_le
  linarith
