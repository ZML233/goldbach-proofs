import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarUniform

/- The ordered triple of gaps cannot use the same subset of positions
   for its least order in the two trees. -/
noncomputable section
namespace StarCompare
open Finset SimpleGraph ForestSignature TwigTree Classical FourBoughs FourHub Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {g h k l j : ℕ}

variable {x y : Row} {A B C D E O : Bag} {d : ℕ}

open FourHub.Marked

def tag (l : ℕ) (A : Bag) : F := if A.sum=l then decay u0 A else 0

def tagSum (l : ℕ) (x : Row) : F := tag l x.a + tag l x.b + tag l x.c

def short (l : ℕ) (A : Bag) : F[X] := if A.sum=l then reduced A else 0

lemma test_hit (a : TwigTree.good A) (c : 2 ≤ A.card) (y : A.card = d) (l : ℕ) :
    Marked.hit test (1+l) A = common l d * short l A := by
  by_cases p : A.sum=l
  · simp [Marked.hit,short,block_test a c,p,y]
  simp [Marked.hit,short,p]

lemma short_eval (a : 3 ≤ A.card) (l : ℕ) : eval 0 (short l A) = tag l A := by
  by_cases q : A.sum=l <;> simp [short,tag,q,reduced_at a]

lemma at_min (t : Uniform G H g h k d x y)
    (u : 1+l ≤ earliest (dat g h k x)) (v : 1+l ≤ earliest (dat g h k y))
    (e : 2 ≤ 1+l) : tagSum l x = tagSum l y := by
  have p := t.twins
  have h := (scores test p.ht p.hu p.hs p.left.real p.right.real e u v).1
  obtain ⟨xa,xb,xc⟩ := p.left.size
  obtain ⟨ya,yb,yc⟩ := p.right.size
  obtain ⟨ga,gb,gc,_⟩ := p.left.good
  obtain ⟨ge,gf,gi,_⟩ := p.right.good
  obtain ⟨a,b,c⟩ := t.left
  obtain ⟨q,f,i⟩ := t.right
  simp only [score,dat,ite_true,test_hit ga xa a,test_hit gb xb b,test_hit gc xc c,
    test_hit ge ya q,test_hit gf yb f,test_hit gi yc i,← mul_add] at h
  have z := congrArg (eval (0:F)) (mul_left_cancel₀ (common_ne _ _) h)
  have := t.three
  rw [eval_add,eval_add,eval_add,eval_add,short_eval (A:=x.a) (by omega),
    short_eval (A:=x.b) (by omega),short_eval (A:=x.c) (by omega),
    short_eval (A:=y.a) (by omega),short_eval (A:=y.b) (by omega),
    short_eval (A:=y.c) (by omega)] at z
  exact z

lemma at_tag {z : ℤ} {u : ℚ} (h : First (diff0 A B) z u)
    (m : A.sum=l ↔ B.sum=l) :
    First (tag l A - tag l B) z (if A.sum=l then u else 0) := by
  by_cases a : A.sum=l
  · simpa [tag,a,m.mp a,diff0] using h
  simpa [tag,a,mt m.mpr a] using First.empty z

lemma min_diff (t : Uniform G H g h k d x y) (ne : tagSum l x = tagSum l y)
    (w : x.a.sum=l ∨ x.b.sum=l ∨ x.c.sum=l) :
    ¬ ((x.a.sum=l ↔ y.a.sum=l) ∧ (x.b.sum=l ↔ y.b.sum=l) ∧
       (x.c.sum=l ↔ y.c.sum=l)) := by
  rintro ⟨a,b,c⟩
  obtain ⟨z,u,_,n,r,s,t'⟩ := t.jumps.witness
  have m := t.gh
  have v := t.hk
  have r' := at_tag r a
  have s' := at_tag s b
  have q' := at_tag t' c
  have h : tag l x.a - tag l y.a + (tag l x.b - tag l y.b) + (tag l x.c - tag l y.c) = 0 := by
    unfold tagSum at ne
    linear_combination ne
  have ha : x.a.sum≠l := by
    intro i
    rw [ite_eq_left i] at r'
    have d := (r'.sum_left s' (by omega)).sum_left q' (by omega)
    exact d.ne n h
  rw [show tag l x.a = 0 by simp [tag,ha],show tag l y.a=0 by simp [tag,mt a.mpr ha],
    sub_self,zero_add] at h
  have hb : x.b.sum≠l := by
    intro i
    rw [ite_eq_left i] at s'
    exact (s'.sum_left q' (by omega)).ne (neg_ne_zero.mpr n) h
  rw [show tag l x.b = 0 by simp [tag,hb],show tag l y.b=0 by simp [tag,mt b.mpr hb],
    sub_self,zero_add] at h
  rw [ite_eq_left ((w.resolve_left ha).resolve_left hb)] at q'
  exact q'.ne n h

lemma Uniform.minimum (t : Uniform G H g h k d x y) :
    ∃ l, l ≤ x.a.sum ∧ l ≤ x.b.sum ∧ l ≤ x.c.sum ∧
      (x.a.sum=l ∨ x.b.sum=l ∨ x.c.sum=l) ∧
      ¬ ((x.a.sum=l ↔ y.a.sum=l) ∧ (x.b.sum=l ↔ y.b.sum=l) ∧
       (x.c.sum=l ↔ y.c.sum=l)) := by
  have p := t.twins
  have e := (earliest_eq p.ht p.hu p.hs p.left.real p.right.real).1
  have lb := earliest_lb p.left.valid
  obtain ⟨l,z⟩ : ∃ l, earliest (dat g h k x) = 1+l :=
    ⟨earliest (dat g h k x)-1,by omega⟩
  have ne := at_min t z.symm.le (e.symm.trans z).symm.le (by omega)
  simp only [earliest,dat,ite_true] at z
  have w : x.a.sum=l ∨ x.b.sum=l ∨ x.c.sum=l := by omega
  exact ⟨l,by omega,by omega,by omega,w,min_diff t ne w⟩

end StarCompare
