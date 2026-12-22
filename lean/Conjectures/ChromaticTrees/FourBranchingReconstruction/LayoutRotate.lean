import Conjectures.ChromaticTrees.FourBranchingReconstruction.Layout

noncomputable section
namespace FourBoughs
open Finset SimpleGraph ForestSignature TwigTree
open Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}
variable {P Q R L M : Finset (Fin n)} {x y z : Fin n}
variable {g k h : ℕ} {A B C D : Multiset ℕ}

theorem commute_join_span (ht : G.IsTree) (e : Join G Q P y x)
    (s : Span G (Q ∪ P) y R z M k) :
    ∃ U, Span G Q y R z U k ∧ Span G U y P x M 0 := by
  induction k generalizing R z with
  | zero =>
    cases s with
    | direct f =>
      obtain ⟨h1,h2⟩ := Finset.disjoint_union_left.mp f.dj
      have a : Join G Q R y z := ⟨e.left,f.right,h1,e.fst,f.snd,f.edge⟩
      have b : Join G (Q ∪ R) P y x :=
        ⟨(a.edges ht).2,e.right,Finset.disjoint_union_left.mpr ⟨e.dj,h2.symm⟩,
          mem_union_left _ e.fst,e.snd,e.edge⟩
      rw [union_right_comm Q P R]
      exact ⟨Q ∪ R,.direct a,.direct b⟩
  | succ k ih =>
    cases s with
    | step f s =>
      obtain ⟨U,a,b⟩ := ih s
      exact ⟨U,.step f a,b⟩

/-- Two disjoint paths from the same root may be attached in either order. -/
theorem commute_spans (ht : G.IsTree) (a : Span G Q y P x L g)
    (b : Span G L y R z M k) :
    ∃ U, Span G Q y R z U k ∧ Span G U y P x M g := by
  induction g generalizing P x with
  | zero =>
    cases a with
    | direct e => exact commute_join_span ht e b
  | succ g ih =>
    cases a with
    | step e s =>
      obtain ⟨U,c,d⟩ := ih s
      exact ⟨U,c,.step e d⟩

theorem StarForm.swapLeft (s : StarForm G A B C D g k h) (ht : G.IsTree) :
    StarForm G C B A D k g h := by
  obtain ⟨g0,k0,h0,ha,hc,hd,x,y,z,w,P,Q,R,W,L,M,he,a,b,c,d,l,r,e⟩ := s
  obtain ⟨U,s,t⟩ := commute_spans ht l r
  exact ⟨k0,g0,h0,hc,ha,hd,z,y,x,w,R,Q,P,W,U,M,
    by rw [he]; ext; simp only [mem_insert,mem_singleton]; tauto,c,b,a,d,s,t,e⟩

theorem StarForm.swapRight (s : StarForm G A B C D g k h) (ht : G.IsTree) :
    StarForm G A B D C g h k := by
  obtain ⟨g0,k0,h0,ha,hc,hd,x,y,z,w,P,Q,R,W,L,M,he,a,b,c,d,l,r,e⟩ := s
  obtain ⟨U,s,t⟩ := commute_spans ht r e
  exact ⟨g0,h0,k0,ha,hd,hc,x,y,w,z,P,Q,W,R,L,U,
    by rw [he]; ext; simp only [mem_insert,mem_singleton]; tauto,a,b,d,c,l,s,t⟩

theorem StarForm.flip (s : StarForm G A B C D g k h) (ht : G.IsTree) :
    StarForm G D B C A h k g :=
  ((s.swapLeft ht).swapRight ht).swapLeft ht

def terminals (A C D : Multiset ℕ) (g k h : ℕ) : Multiset (Multiset ℕ × ℕ) :=
  (A,g) ::ₘ (C,k) ::ₘ (D,h) ::ₘ 0

theorem StarForm.reorder (s : StarForm G A B C D g k h) (ht : G.IsTree)
    {A' C' D' : Multiset ℕ} {g' k' h' : ℕ}
    (he : terminals A C D g k h = terminals A' C' D' g' k' h') :
    StarForm G A' B C' D' g' k' h' := by
  have first {E F : Multiset ℕ} {i j : ℕ}
      (t : StarForm G A' B E F g' i j)
      (h : terminals A' E F g' i j = terminals A' C' D' g' k' h') :
      StarForm G A' B C' D' g' k' h' := by
    unfold terminals at h
    have hm : (C',k') ∈ ((E,i) ::ₘ (F,j) ::ₘ (0 : Multiset (Multiset ℕ × ℕ))) := by
      have hh : (E,i) ::ₘ (F,j) ::ₘ (0 : Multiset (Multiset ℕ × ℕ)) =
          (C',k') ::ₘ (D',h') ::ₘ 0 := by simpa using h
      rw [hh]
      exact Multiset.mem_cons_self _ _
    simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false,Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp at h
      obtain ⟨rfl,rfl⟩ := h
      exact t
    rw [Multiset.cons_swap (E,i) (C',k')] at h
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    exact t.swapRight ht
  have hm : (A',g') ∈ terminals A C D g k h := by
    rw [he]; exact Multiset.mem_cons_self _ _
  simp only [terminals,Multiset.mem_cons,Multiset.notMem_zero,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact first s he
  · apply first (s.swapLeft ht)
    rw [← he,terminals,terminals,Multiset.cons_swap (A,g) (A',g')]
  apply first ((s.swapRight ht).swapLeft ht)
  rw [← he,terminals,terminals,Multiset.cons_swap (C,k) (A',g'),
    Multiset.cons_swap (A,g) (A',g')]

end FourBoughs
end
