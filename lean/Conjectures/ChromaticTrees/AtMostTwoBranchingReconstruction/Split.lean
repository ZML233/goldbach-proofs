import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Links

namespace TwigTree
open Finset SimpleGraph ForestSignature
noncomputable section
open Classical

variable {n m : ℕ} {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)}
variable {A B C D U : Finset (Fin n)} {x y z v w : Fin n} {k l : ℕ}

theorem pick_neighbor (ht : G.IsTree) (ha : full G A) (hx : x ∈ A) (hm : A ≠ {x}) :
    ∃ y ∈ A, G.Adj x y := by
  have hk : 2 ≤ A.card := by
    have h := card_lt_card (show ({x} : Finset (Fin n)) ⊂ A from
      ⟨singleton_subset_iff.mpr hx,fun hs => hm (Subset.antisymm hs (singleton_subset_iff.mpr hx))⟩)
    rw [card_singleton] at h
    omega
  obtain ⟨y,hy⟩ := card_pos.mp (ha.pos ht.2 hk hx)
  exact ⟨y,mem_near.mp hy⟩

theorem toward (ht : G.IsTree) (hu : full G U) (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    ∃ A B z, Join G A B x z ∧ y ∈ B ∧ U = A ∪ B := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    obtain ⟨v,hv,he⟩ := pick_neighbor ht hu hx (fun e =>
      hxy (mem_singleton.mp (e ▸ hy : y ∈ ({x} : Finset (Fin n)))).symm)
    obtain ⟨P,Q,h,rfl⟩ := split_edge ht hu hx hv he
    rcases mem_union.mp hy with hp|hq
    · obtain ⟨R,S,z,g,hys,rfl⟩ := ih _ h.smaller h.left h.fst hp
      obtain ⟨hd1,hd2⟩ := Finset.disjoint_union_left.mp h.dj
      have hq : Join G R Q x v := ⟨g.left,h.right,hd1,g.fst,h.snd,h.edge⟩
      refine ⟨R ∪ Q,S,z,⟨(hq.edges ht).2,g.right,Finset.disjoint_union_left.mpr
        ⟨g.dj,hd2.symm⟩,mem_union_left _ g.fst,g.snd,g.edge⟩,hys,?_⟩
      ac_rfl
    exact ⟨P,Q,v,h,hq,rfl⟩

theorem pop (ht : G.IsTree) (ha : full G A) (hx : x ∈ A) (hm : A ≠ {x})
    (hs : (near G A x).card ≤ 1) :
    ∃ B y, Join G {x} B x y ∧ A = {x} ∪ B := by
  obtain ⟨y,hy,hxy⟩ := pick_neighbor ht ha hx hm
  have h : x ∈ leaves G A := mem_filter.mpr ⟨hx,le_antisymm hs
    (card_pos.mpr ⟨y,mem_near.mpr ⟨hy,hxy⟩⟩)⟩
  exact ⟨A.erase x,y,⟨single G x,ha.drop h,by simp,mem_singleton_self _,
    mem_erase.mpr ⟨hxy.ne.symm,hy⟩,hxy⟩,by simp [hx]⟩

end
end TwigTree
