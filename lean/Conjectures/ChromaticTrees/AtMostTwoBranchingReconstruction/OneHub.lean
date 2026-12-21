import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Shapes
import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Split

namespace TwigTree
open Finset SimpleGraph ForestSignature
noncomputable section
open Classical

variable {n m : ℕ} {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)}
variable {A B C D U : Finset (Fin n)} {x y z v w : Fin n} {k l : ℕ}

theorem stick_of (ht : G.IsTree) (ha : full G A) (hx : x ∈ A)
    (hs : (near G A x).card ≤ 1)
    (hd : ∀ v ∈ A, (near G A v).card ≤ 2) :
    ∃ l, Stick G A x l := by
  induction A using Finset.strongInductionOn generalizing x with
  | _ A ih =>
    by_cases hm : A = {x}
    · rw [hm]; exact ⟨1,.one x⟩
    obtain ⟨B,y,h,rfl⟩ := pop ht ha hx hm hs
    have h1 := hd y (mem_union_right _ h.snd)
    rw [h.degreeR ht h.snd,ite_eq_left rfl] at h1
    have h2 (v) (hv : v ∈ B) : (near G B v).card ≤ 2 :=
      (card_le_card (near_mono _ _ subset_union_right)).trans (hd v (mem_union_right _ hv))
    obtain ⟨l,hl⟩ := ih B h.smallerR h.right h.snd (by omega) h2
    exact ⟨l+1,.step hl h⟩

theorem spider_of (ht : G.IsTree) (ha : full G A) (hx : x ∈ A)
    (hd : ∀ v ∈ A, v ≠ x → (near G A v).card ≤ 2) :
    ∃ L, Spider G x A L ∧ L.card = (near G A x).card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hm : A = {x}
    · rw [hm]
      exact ⟨0,.one,by rw [near,filter_singleton,ite_eq_right (show ¬ G.Adj x x from G.irrefl),card_empty,Multiset.card_zero]⟩
    obtain ⟨y,hy,hyx⟩ := pick_neighbor ht ha hx hm
    obtain ⟨P,Q,h,rfl⟩ := split_edge ht ha hx hy hyx
    have h1 := hd y (mem_union_right _ h.snd) hyx.ne.symm
    rw [h.degreeR ht h.snd,ite_eq_left rfl] at h1
    have h2 (v) (hv : v ∈ Q) : (near G Q v).card ≤ 2 :=
      (card_le_card (near_mono _ _ subset_union_right)).trans
        (hd v (mem_union_right _ hv) (fun e => h.nright (e ▸ hv)))
    obtain ⟨l,hl⟩ := stick_of ht h.right h.snd (by omega) h2
    have h3 (v) (hv : v ∈ P) (hne : v ≠ x) : (near G P v).card ≤ 2 :=
      (card_le_card (near_mono _ _ subset_union_left)).trans (hd v (mem_union_left _ hv) hne)
    obtain ⟨L,hs,hc⟩ := ih _ h.smaller h.left h.fst h3
    exact ⟨_,.add hs hl h,by rw [Multiset.card_cons,h.degree ht h.fst,ite_eq_left rfl,hc]⟩

end
end TwigTree
