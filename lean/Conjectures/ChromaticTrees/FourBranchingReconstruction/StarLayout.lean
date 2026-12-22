import Conjectures.ChromaticTrees.FourBranchingReconstruction.LayoutRotate
import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarKeep
import Conjectures.ChromaticTrees.FourBranchingReconstruction.MarkedRecover

/- Put a pair of stars into corresponding positions with matching gaps.
   Among arrangements with the same gaps, keep one with the largest
   possible number of exactly matched terminal bags. -/
noncomputable section
namespace StarCompare
open Finset SimpleGraph ForestSignature TwigTree Classical FourBoughs FourHub Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {g h k l j : ℕ}

abbrev Bag := Multiset ℕ
structure Row where
  a : Bag
  b : Bag
  c : Bag
  o : Bag
  deriving DecidableEq

def dat (g h k : ℕ) (x : Row) : Data := ⟨true,x.a,x.o,x.b,x.c,g,h,k⟩
def Has (G : SimpleGraph (Fin n)) (g h k : ℕ) (x : Row) :=
  StarForm G x.a x.o x.b x.c g h k
def total (x : Row) := x.a+x.o+x.b+x.c

variable {x y : Row} {A B C D E O : Bag}

lemma Has.real (a : Has G g h k x) : Realizes G (dat g h k x) := a

lemma Has.valid (a : Has G g h k x) : Valid (dat g h k x) :=
  FourHub.valid a.real

lemma Has.left (ht : G.IsTree) (a : Has G g h k x) :
    Has G h g k ⟨x.b,x.a,x.c,x.o⟩ := StarForm.swapLeft a ht

lemma Has.right (ht : G.IsTree) (a : Has G g h k x) :
    Has G g k h ⟨x.a,x.c,x.b,x.o⟩ := StarForm.swapRight a ht

lemma Has.rev (ht : G.IsTree) (a : Has G g h k x) :
    Has G k h g ⟨x.c,x.b,x.a,x.o⟩ := StarForm.flip a ht

lemma Has.pos (a : Has G g h k x) : 0 < g ∧ 0 < h ∧ 0 < k :=
  ⟨a.1,a.2.1,a.2.2.1⟩

lemma Has.size (a : Has G g h k x) :
    2 ≤ x.a.card ∧ 2 ≤ x.b.card ∧ 2 ≤ x.c.card :=
  ⟨a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1⟩

lemma Has.good (a : Has G g h k x) :
    TwigTree.good x.a ∧ TwigTree.good x.b ∧ TwigTree.good x.c ∧ TwigTree.good x.o := by
  obtain ⟨a,o,b,c⟩ := StarForm.good a
  exact ⟨a,b,c,o⟩

lemma order (ht : G.IsTree) (s : Has G g h k x) :
    ∃ g h k x, Has G g h k x ∧ (g=h ∨ (g<h ∧ h<k)) := by
  by_cases a : g=h
  · exact ⟨_,_,_,_,s,Or.inl a⟩
  by_cases b : h=k
  · exact ⟨_,_,_,_,(s.left ht).right ht,Or.inl b⟩
  by_cases c : g=k
  · exact ⟨_,_,_,_,s.right ht,Or.inl c⟩
  rcases lt_or_gt_of_ne a with e|e
  · rcases lt_or_gt_of_ne b with f|f
    · exact ⟨_,_,_,_,s,Or.inr ⟨e,f⟩⟩
    rcases lt_or_gt_of_ne c with r|r
    · exact ⟨_,_,_,_,s.right ht,Or.inr ⟨r,f⟩⟩
    exact ⟨_,_,_,_,(s.right ht).left ht,Or.inr ⟨r,e⟩⟩
  rcases lt_or_gt_of_ne c with r|r
  · exact ⟨_,_,_,_,s.left ht,Or.inr ⟨e,r⟩⟩
  rcases lt_or_gt_of_ne b with f|f
  · exact ⟨_,_,_,_,(s.left ht).right ht,Or.inr ⟨f,r⟩⟩
  exact ⟨_,_,_,_,s.rev ht,Or.inr ⟨f,e⟩⟩

lemma align (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (a : Has G g h k x) {r s t : ℕ} (b : Has H r s t y) :
    ∃ z, Has H g h k z := by
  have e : ({g,h,k} : Multiset ℕ) = {r,s,t} :=
    (same_of_csf ht hu a.real b.real hs).lengths.2
  have aux {r s : ℕ} {u : Row} (v : Has H g r s u)
      (q : ({g,h,k} : Multiset ℕ) = {g,r,s}) : ∃ z, Has H g h k z := by
    have z : ({h,k} : Multiset ℕ) = {r,s} := by simpa using q
    have qh : h ∈ ({r,s}:Multiset ℕ) := z ▸ (by simp : h ∈ ({h,k}:Multiset ℕ))
    simp at qh
    rcases qh with rfl|rfl
    · simp at z
      subst k
      exact ⟨_,v⟩
    change (h ::ₘ k ::ₘ 0 : Multiset ℕ) = r ::ₘ h ::ₘ 0 at z
    rw [Multiset.cons_swap r h] at z
    simp at z
    subst k
    exact ⟨_,v.right hu⟩
  have qg : g ∈ ({r,s,t}:Multiset ℕ) := e ▸ (by simp : g ∈ ({g,h,k}:Multiset ℕ))
  simp at qg
  rcases qg with rfl|rfl|rfl
  · exact aux b e
  · exact aux (b.left hu) (by rw [e]; exact Multiset.cons_swap _ _ _)
  exact aux ((b.right hu).left hu) (by
    rw [e]
    change r ::ₘ s ::ₘ g ::ₘ (0:Multiset ℕ) = g ::ₘ r ::ₘ s ::ₘ 0
    rw [Multiset.cons_swap s g,Multiset.cons_swap r g])

def loss (A B : Bag) := if A = B then 0 else 1
def cost (x y : Row) := loss x.a y.a + loss x.b y.b + loss x.c y.c

def Clear (A B E D : Bag) :=
  A ≠ E → B ≠ D → A ≠ D ∧ B ≠ E

def Aligned (g h k : ℕ) (x y : Row) :=
  (g=h → Clear x.a x.b y.a y.b) ∧
  (g=k → Clear x.a x.c y.a y.c) ∧
  (h=k → Clear x.b x.c y.b y.c)

lemma clear_of_le (s : loss A E + loss B D ≤ loss A D + loss B E) :
    Clear A B E D := by
  intro a b
  unfold loss at s
  rw [ite_eq_right a,ite_eq_right b] at s
  split_ifs at s <;> first | omega | tauto

lemma arrange (hu : H.IsTree) (b : Has H g h k y) (x : Row) :
    ∃ z, Has H g h k z ∧ Aligned g h k x z := by
  let S := fun n => ∃ z, Has H g h k z ∧ cost x z = n
  have he : ∃ n, S n := ⟨_,y,b,rfl⟩
  obtain ⟨z,hz,e⟩ := Nat.find_spec he
  have best (v : Row) (hv : Has H g h k v) : cost x z ≤ cost x v := by
    rw [e]
    exact Nat.find_min' he ⟨v,hv,rfl⟩
  refine ⟨z,hz,?_,?_,?_⟩
  · intro p
    subst h
    have q := best _ (hz.left hu)
    simp only [cost] at q
    exact clear_of_le (by omega)
  · intro p
    subst k
    have q := best _ (hz.rev hu)
    simp only [cost] at q
    exact clear_of_le (by omega)
  intro p
  subst k
  have q := best _ (hz.right hu)
  simp only [cost] at q
  exact clear_of_le (by omega)

structure Match (G H : SimpleGraph (Fin n)) (g h k : ℕ) (x y : Row) : Prop where
  ht : G.IsTree
  hu : H.IsTree
  hs : ∀ μ, countS G μ = countS H μ
  left : Has G g h k x
  right : Has H g h k y
  ok : Aligned g h k x y

lemma Match.same (p : Match G H g h k x y) : Same (dat g h k x) (dat g h k y) :=
  same_of_csf p.ht p.hu p.left.real p.right.real p.hs

lemma Match.arms (p : Match G H g h k x y) : total x = total y := p.same.lengths.1

lemma Match.iso (p : Match G H g h k x y) (e : x=y) : Nonempty (G ≃g H) := by
  subst y
  exact StarForm.iso p.ht p.hu p.left p.right

lemma Match.flip (p : Match G H g h k x y) : Match H G g h k y x := by
  have sw (A B C D : Bag) (h : Clear A B C D) : Clear C D A B := by
    intro a b
    exact ⟨(h a.symm b.symm).2.symm,(h a.symm b.symm).1.symm⟩
  exact ⟨p.hu,p.ht,fun μ => (p.hs μ).symm,p.right,p.left,
    fun h => sw _ _ _ _ (p.ok.1 h),
    fun h => sw _ _ _ _ (p.ok.2.1 h),
    fun h => sw _ _ _ _ (p.ok.2.2 h)⟩

end StarCompare
