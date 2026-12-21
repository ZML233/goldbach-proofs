import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Join

namespace TwigTree
open Finset SimpleGraph ForestSignature
noncomputable section
open Classical

variable {n m : ℕ} {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)}
variable {A B C D U : Finset (Fin n)} {x y z v w : Fin n} {k l : ℕ}

def cut (G : SimpleGraph (Fin n)) (A C : Finset (Fin n)) : ℕ :=
  (internal G A).card - ((internal G C).card + (internal G (A \ C)).card)

theorem separated (G : SimpleGraph (Fin n)) (h : C ⊆ A) :
    (internal G C).card + (internal G (A \ C)).card ≤ (internal G A).card := by
  rw [← card_union_of_disjoint (int_dis G disjoint_sdiff_self_right)]
  exact card_le_card (union_subset (int_mono _ h) (int_mono _ sdiff_subset))

theorem Join.restrict_count (h : Join G A B x y) (ht : G.IsTree) (hc : C ⊆ A) (hd : D ⊆ B) :
    (internal G (C ∪ D)).card = (internal G C).card + (internal G D).card +
      if x ∈ C ∧ y ∈ D then 1 else 0 := by
  have h1 := h.dj.mono hc hd
  let F := internal G C ∪ internal G D
  have hn : s(x,y) ∉ F := by
    unfold F
    rw [mem_union,in_pair,in_pair]
    exact fun he => he.elim (fun e => h.nleft (hc e.2.2)) (fun e => h.nright (hd e.2.1))
  have hu : internal G (C ∪ D) = if x ∈ C ∧ y ∈ D then insert s(x,y) F else F := by
    have hl : F ⊆ internal G (C ∪ D) :=
      union_subset (int_mono _ subset_union_left) (int_mono _ subset_union_right)
    apply Subset.antisymm
    · intro e he
      have hp := int_mono G (union_subset_union hc hd) he
      rw [(h.edges ht).1,mem_insert] at hp
      rcases hp with rfl|hp
      · have hx := (mem_union.mp (in_pair.mp he).2.1).resolve_right (fun u => h.nright (hd u))
        have hy := (mem_union.mp (in_pair.mp he).2.2).resolve_left (fun u => h.nleft (hc u))
        rw [ite_eq_left (And.intro hx hy)]
        exact mem_insert_self _ _
      have hh : e ∈ F := by
        induction e using Sym2.inductionOn with
        | _ v w =>
          obtain ⟨had,hv,hw⟩ := in_pair.mp he
          rcases mem_union.mp hp with hp|hp
          · obtain ⟨_,hv',hw'⟩ := in_pair.mp hp
            exact mem_union_left _ (in_pair.mpr ⟨had,
              (mem_union.mp hv).resolve_right (fun u => Finset.disjoint_left.mp h.dj hv' (hd u)),
              (mem_union.mp hw).resolve_right (fun u => Finset.disjoint_left.mp h.dj hw' (hd u))⟩)
          obtain ⟨_,hv',hw'⟩ := in_pair.mp hp
          exact mem_union_right _ (in_pair.mpr ⟨had,
            (mem_union.mp hv).resolve_left (fun u => Finset.disjoint_left.mp h.dj (hc u) hv'),
            (mem_union.mp hw).resolve_left (fun u => Finset.disjoint_left.mp h.dj (hc u) hw')⟩)
      split
      · exact mem_insert_of_mem hh
      exact hh
    split
    next e => exact insert_subset (in_pair.mpr ⟨h.edge,mem_union_left _ e.1,mem_union_right _ e.2⟩) hl
    exact hl
  have he : F.card = (internal G C).card + (internal G D).card :=
    card_union_of_disjoint (int_dis _ h1)
  rw [hu]
  split
  · rw [card_insert_of_notMem hn,he]
  exact he.trans (Nat.add_zero _).symm

end
end TwigTree
