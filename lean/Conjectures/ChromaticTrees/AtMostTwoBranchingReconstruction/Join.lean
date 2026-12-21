import Conjectures.ChromaticTrees.CsfSubforestInvariantsEngine

namespace TwigTree
open Finset SimpleGraph ForestSignature
noncomputable section
open Classical

variable {n m : ℕ} {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)}
variable {A B C D U : Finset (Fin n)} {x y z v w : Fin n} {k l : ℕ}

structure Join (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) (x y : Fin n) : Prop where
  left : full G A
  right : full G B
  dj : Disjoint A B
  fst : x ∈ A
  snd : y ∈ B
  edge : G.Adj x y

theorem single (G : SimpleGraph (Fin n)) (x : Fin n) : full G {x} := by
  have h : internal G {x} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro he
      obtain ⟨hx,ha,hb⟩ := in_pair.mp he
      exact hx.ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)
  simp [full,h]

theorem empty_edges (G : SimpleGraph (Fin n)) : internal G ∅ = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e
  induction e using Sym2.inductionOn with
  | _ a b => simp [in_pair]

theorem Join.flip (h : Join G A B x y) : Join G B A y x :=
  ⟨h.right,h.left,h.dj.symm,h.snd,h.fst,h.edge.symm⟩

theorem Join.nright (h : Join G A B x y) : x ∉ B := Finset.disjoint_left.mp h.dj h.fst
theorem Join.nleft (h : Join G A B x y) : y ∉ A := h.flip.nright

theorem int_mono (G : SimpleGraph (Fin n)) (h : A ⊆ B) : internal G A ⊆ internal G B :=
  fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1,fun v hv => h ((mem_filter.mp he).2 v hv)⟩

theorem int_dis (G : SimpleGraph (Fin n)) (h : Disjoint A B) :
    Disjoint (internal G A) (internal G B) := by
  apply Finset.disjoint_left.mpr
  intro e
  induction e using Sym2.inductionOn with
  | _ a b =>
    intro ha hb
    exact Finset.disjoint_left.mp h (in_pair.mp ha).2.1 (in_pair.mp hb).2.1

theorem Join.edges (h : Join G A B x y) (ht : G.IsTree) :
    internal G (A ∪ B) = insert s(x,y) (internal G A ∪ internal G B) ∧ full G (A ∪ B) := by
  have hs : insert s(x,y) (internal G A ∪ internal G B) ⊆ internal G (A ∪ B) :=
    insert_subset (in_pair.mpr ⟨h.edge,mem_union_left _ h.fst,mem_union_right _ h.snd⟩)
      (union_subset (int_mono _ subset_union_left) (int_mono _ subset_union_right))
  have hn : s(x,y) ∉ internal G A ∪ internal G B := by simp [in_pair,h.nright,h.nleft]
  have hc := card_le_card hs
  have hl := forest_bound ht.2 (show (A ∪ B).Nonempty from ⟨x,mem_union_left _ h.fst⟩)
  have ha := h.left
  have hb := h.right
  unfold full at *
  rw [card_insert_of_notMem hn,card_union_of_disjoint (int_dis G h.dj)] at hc
  rw [card_union_of_disjoint h.dj] at hl ⊢
  refine ⟨(eq_of_subset_of_card_le hs ?_).symm,by omega⟩
  rw [card_insert_of_notMem hn,card_union_of_disjoint (int_dis G h.dj)]
  omega

theorem Join.cross (h : Join G A B x y) (ht : G.IsTree) (hv : v ∈ A) (hw : w ∈ B) :
    G.Adj v w ↔ v = x ∧ w = y := by
  constructor
  · intro he
    have hm : s(v,w) ∈ internal G (A ∪ B) :=
      in_pair.mpr ⟨he,mem_union_left _ hv,mem_union_right _ hw⟩
    have hv' := Finset.disjoint_left.mp h.dj hv
    have hw' := Finset.disjoint_left.mp h.dj.symm hw
    rw [(h.edges ht).1] at hm
    simp only [mem_insert,mem_union,in_pair,hv',hw',and_false,false_and,or_false] at hm
    exact (Sym2.eq_iff.mp hm).resolve_right (fun e => hv' (e.1.symm ▸ h.snd))
  rintro ⟨rfl,rfl⟩
  exact h.edge

end
end TwigTree
