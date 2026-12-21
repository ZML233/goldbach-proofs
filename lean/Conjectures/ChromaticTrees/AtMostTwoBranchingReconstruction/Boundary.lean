import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Internal

namespace TwigTree
open Finset SimpleGraph ForestSignature
noncomputable section
open Classical

variable {n m : ℕ} {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)}
variable {A B C D U : Finset (Fin n)} {x y z v w : Fin n} {k l : ℕ}

theorem diff_split (h : Disjoint A B) (hc : C ⊆ A) (hd : D ⊆ B) :
    (A ∪ B) \ (C ∪ D) = (A \ C) ∪ (B \ D) := by
  ext v
  simp only [mem_sdiff,mem_union]
  have h1 : v ∈ A → v ∉ D := fun ha hb => Finset.disjoint_left.mp h ha (hd hb)
  have h2 : v ∈ B → v ∉ C := fun hb ha => Finset.disjoint_left.mp h (hc ha) hb
  tauto

theorem Join.cut_pair (h : Join G A B x y) (ht : G.IsTree) (hc : C ⊆ A) (hd : D ⊆ B) :
    cut G (A ∪ B) (C ∪ D) = cut G A C + cut G B D +
      if (x ∈ C ↔ y ∈ D) then 0 else 1 := by
  have ha := separated G hc
  have hb := separated G hd
  unfold cut
  rw [diff_split h.dj hc hd,h.restrict_count ht hc hd,
    h.restrict_count ht (C:=A \ C) (D:=B \ D) sdiff_subset sdiff_subset,
    h.restrict_count ht (C:=A) (D:=B) Subset.rfl Subset.rfl]
  by_cases hx : x ∈ C <;> by_cases hy : y ∈ D <;>
    simp [h.fst,h.snd,hx,hy] <;> omega

theorem Join.cut_one (h : Join G A B x y) (ht : G.IsTree) (hc : C ⊆ A) :
    cut G (A ∪ B) C = cut G A C + if x ∈ C then 1 else 0 := by
  have he := h.cut_pair ht hc (empty_subset B)
  have he' : cut G B ∅ = 0 := by simp [cut,empty_edges]
  by_cases hx : x ∈ C <;> simpa [he',hx] using he

theorem Join.both (h : Join G A B x y) (ht : G.IsTree) (hc : C ⊆ A) (hd : D ⊆ B)
    (hp : C.Nonempty) (hq : D.Nonempty) :
    full G (C ∪ D) ↔ full G C ∧ full G D ∧ x ∈ C ∧ y ∈ D := by
  have h1 := forest_bound ht.2 hp
  have h2 := forest_bound ht.2 hq
  unfold full
  rw [h.restrict_count ht hc hd,card_union_of_disjoint (h.dj.mono hc hd)]
  by_cases hh : x ∈ C ∧ y ∈ D
  · rw [ite_eq_left hh]
    constructor
    · intro ha
      exact ⟨by omega,by omega,hh⟩
    rintro ⟨_,_,_⟩
    omega
  rw [ite_eq_right hh]
  exact iff_of_false (by omega) (fun e => hh e.2.2)

theorem cut_global (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    cut G univ A = (boundary G A).card := by
  have h : internal G univ = internal G A ∪ internal G (univ \ A) ∪ boundary G A := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [in_pair,mem_union,bd_pair,mem_sdiff,mem_univ]
      tauto
  have hd : Disjoint (internal G A ∪ internal G (univ \ A)) (boundary G A) := by
    apply Finset.disjoint_left.mpr
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [in_pair,mem_union,bd_pair,mem_sdiff,mem_univ]
      tauto
  rw [cut,h,card_union_of_disjoint hd,
    card_union_of_disjoint (int_dis G disjoint_sdiff_self_right)]
  omega

end
end TwigTree
