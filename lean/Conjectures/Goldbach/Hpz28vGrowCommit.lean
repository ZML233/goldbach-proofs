import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Ring.Nat

theorem Conjectures.Goldbach.Hpz28vGrowCommit : (by
  classical
  exact
    ∀ (P Q : Finset ℕ) (k l : ℕ) (c : Finset ℕ → Finset ℕ → ℕ),
      0 < k → k ≤ P.card → l ≤ Q.card →
      ∃ p ∈ P, P.card * (∑ X ∈ (P.erase p).powersetCard (k-1),
        ∑ Y ∈ Q.powersetCard l, c (insert p X) Y) ≤
        k * (∑ X ∈ P.powersetCard k, ∑ Y ∈ Q.powersetCard l, c X Y)) := by
  classical
  intro P Q k l c hk hP _
  let w := fun X => ∑ Y ∈ Q.powersetCard l, c X Y
  let f := fun p => ∑ X ∈ (P.erase p).powersetCard (k-1), w (insert p X)
  have part (p : ℕ) (hp : p ∈ P) :
      f p = ∑ X ∈ P.powersetCard k, if p ∈ X then w X else 0 := by
    rw [← Finset.sum_filter]
    unfold f
    apply Finset.sum_bij (fun X _ => insert p X)
    · intro X hx
      obtain ⟨hx, hc⟩ := Finset.mem_powersetCard.mp hx
      have hnot : p ∉ X := fun he => Finset.notMem_erase _ _ (hx he)
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self _ _⟩
      · exact Finset.insert_subset_iff.mpr ⟨hp, hx.trans (Finset.erase_subset _ _)⟩
      · rw [Finset.card_insert_of_notMem hnot, hc]
        omega
    · intro X hx Y hy he
      have h1 : p ∉ X := fun h => Finset.notMem_erase _ _ ((Finset.mem_powersetCard.mp hx).1 h)
      have h2 : p ∉ Y := fun h => Finset.notMem_erase _ _ ((Finset.mem_powersetCard.mp hy).1 h)
      simpa [h1,h2] using congrArg (fun S : Finset ℕ => S.erase p) he
    · intro X hx
      obtain ⟨hx, hpx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx,hc⟩ := Finset.mem_powersetCard.mp hx
      refine ⟨X.erase p, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.insert_erase hpx⟩
      · intro i hi
        obtain ⟨h1,h2⟩ := Finset.mem_erase.mp hi
        exact Finset.mem_erase.mpr ⟨h1,hx h2⟩
      · rw [Finset.card_erase_of_mem hpx,hc]
    · intro X _
      rfl
  have eq : (∑ p ∈ P, f p) = k * ∑ X ∈ P.powersetCard k, w X := by
    rw [Finset.sum_congr rfl part, Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro X hx
    obtain ⟨hx,hc⟩ := Finset.mem_powersetCard.mp hx
    have ex : P.filter (fun p => p ∈ X) = X := by
      ext p
      exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨hx h,h⟩⟩
    rw [← Finset.sum_filter, ex, Finset.sum_const, Nat.nsmul_eq_mul, hc]
  obtain ⟨p,hp,hm⟩ := Finset.exists_min_image P f (Finset.card_pos.mp (hk.trans_le hP))
  refine ⟨p,hp,?_⟩
  change P.card * f p ≤ k * ∑ X ∈ P.powersetCard k, w X
  rw [← eq]
  have hle : (∑ _ ∈ P, f p) ≤ ∑ x ∈ P, f x := Finset.sum_le_sum hm
  rwa [Finset.sum_const, Nat.nsmul_eq_mul] at hle
