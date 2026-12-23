import Mathlib
open Finset SimpleGraph
namespace LeafCyclePeel
variable {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
variable (c:V) (p:V→V)
abbrev Comes := fun a b : V => (a≠c ∧ p a=b) ∨ (b≠c ∧ p b=a)

theorem tree_parent (h:∀ x y,G.Adj x y ↔ Comes c p x y)
    (height:V→ℕ) (desc:∀ x,x≠c→height (p x)<height x) : G.IsTree := by
  classical
  have reach (x:V) : G.Reachable x c := by
    induction x using (measure height).wf.induction with
    | h x ih =>
      by_cases e:x=c
      · subst x;exact .refl _
      · exact ((h x (p x)).mpr (.inl ⟨e,rfl⟩)).reachable.trans (ih _ (desc x e))
  letI : Nonempty V := ⟨c⟩
  have conn : G.Connected := ⟨fun x y => (reach x).trans (reach y).symm⟩
  apply G.isTree_iff_connected_and_card.mpr
  refine ⟨conn,?_⟩
  let U := univ.erase c
  have bij : U.card=G.edgeFinset.card := by
    apply card_bij (fun x _=>s(x,p x))
    · intro x hx;exact SimpleGraph.mem_edgeFinset.mpr ((h _ _).mpr (.inl ⟨(mem_erase.mp hx).1,rfl⟩))
    · intro a ha b hb eq
      rcases Sym2.eq_iff.mp eq with z|z
      · exact z.1
      · have ax:=desc a (mem_erase.mp ha).1
        have bx:=desc b (mem_erase.mp hb).1
        rw [z.2] at ax; rw [←z.1] at bx;omega
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rcases (h a b).mp (SimpleGraph.mem_edgeFinset.mp he) with ⟨ne,eq⟩|⟨ne,eq⟩
        · exact ⟨a,mem_erase.mpr ⟨ne,mem_univ _⟩,by rw [eq]⟩
        · exact ⟨b,mem_erase.mpr ⟨ne,mem_univ _⟩,by rw [eq,Sym2.eq_swap]⟩
  rw [Nat.card_eq_fintype_card,←G.edgeFinset_card,Nat.card_eq_fintype_card,←bij]
  exact card_erase_add_one (mem_univ c)

lemma deg_at_most_two (h:∀x y,G.Adj x y ↔ Comes c p x y)
    (x:V) (hchild:∀a b,a≠c→b≠c→p a=x→p b=x→a=b) : G.degree x≤2 := by
  rw [←G.card_neighborFinset_eq_degree]
  by_cases any : ∃ y,y≠c ∧ p y=x
  · obtain ⟨y,ne,eq⟩:=any
    apply (card_le_card (t:={(p x),y}) _).trans card_le_two
    intro j hj
    rcases (h x j).mp ((G.mem_neighborFinset _ _).mp hj) with l|r
    · simp [l.2]
    · simp [hchild j y r.1 ne r.2 eq]
  · have s : G.neighborFinset x ⊆ {p x} := by
      intro y hy
      rcases (h x y).mp ((G.mem_neighborFinset _ _).mp hy) with l|r
      · simpa [l.2]
      · exact False.elim (any ⟨y,r⟩)
    exact (card_le_card s).trans (by simp)
end LeafCyclePeel
