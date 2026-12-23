import Mathlib

theorem Conjectures.CenterManuscripts.QuadLocalWeight : (by
  classical
  exact ∀ α β : ℕ, ((Finset.range (α+1) ×ˢ Finset.range (β+1)).filter (fun ij => ij.1=0 ∨ ij.2=0)).card = 1+α+β) := by
  intro α β
  have hset : (Finset.range (α + 1) ×ˢ Finset.range (β + 1)).filter (fun ij => ij.1 = 0 ∨ ij.2 = 0)
      = (({0} : Finset ℕ) ×ˢ Finset.range (β + 1)) ∪ (Finset.Icc 1 α ×ˢ ({0} : Finset ℕ)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (({0} : Finset ℕ) ×ˢ Finset.range (β + 1)) (Finset.Icc 1 α ×ˢ ({0} : Finset ℕ)) := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc] at h1 h2
    omega
  rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product, Finset.card_singleton, Finset.card_range, Nat.card_Icc]
  omega
