import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Join

namespace TwigTree
open Finset SimpleGraph ForestSignature
noncomputable section
open Classical

variable {n m : ℕ} {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)}
variable {A B C D U : Finset (Fin n)} {x y z v w : Fin n} {k l : ℕ}

theorem subsets {R : Type} [AddCommMonoid R] (hd : Disjoint A B)
    (f : Finset (Fin n) → R) :
    (∑ S ∈ (A ∪ B).powerset, f S) = ∑ C ∈ A.powerset, ∑ D ∈ B.powerset, f (C ∪ D) := by
  rw [← sum_product']
  symm
  refine sum_bij' (fun p _ => p.1 ∪ p.2) (fun S _ => (S ∩ A,S ∩ B)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨hc,hd'⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hc) (mem_powerset.mp hd'))
  · intro S _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨C,D⟩ hp
    obtain ⟨hc,hd'⟩ := mem_product.mp hp
    have h1 : C ⊆ A := mem_powerset.mp hc
    have h2 : D ⊆ B := mem_powerset.mp hd'
    apply Prod.ext
    · change (C ∪ D) ∩ A = C
      ext z
      simp only [mem_inter,mem_union]
      exact ⟨fun h => h.1.resolve_right (fun e => Finset.disjoint_left.mp hd h.2 (h2 e)),
        fun hc => ⟨Or.inl hc,h1 hc⟩⟩
    change (C ∪ D) ∩ B = D
    ext z
    simp only [mem_inter,mem_union]
    exact ⟨fun h => h.1.resolve_left (fun e => Finset.disjoint_left.mp hd (h1 e) h.2),
      fun hd => ⟨Or.inr hd,h2 hd⟩⟩
  intro S hS
  change S ∩ A ∪ S ∩ B = S
  rw [← inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp hS)]

end
end TwigTree
