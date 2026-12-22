import Conjectures.ChromaticTrees.FourBranchingReconstruction.PathPeel
import Conjectures.ChromaticTrees.FourBranchingReconstruction.PathWeights

noncomputable section
namespace Line
open FourHub FourBoughs TwigTree SimpleGraph ForestSignature
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B U D M O Z N : Multiset ℕ} {g k h s t r : ℕ}
variable {a i j : ℕ}

open Polynomial
open scoped Polynomial

abbrev path (A B U D : Multiset ℕ) (g k h : ℕ) : Data := ⟨false,A,B,U,D,g,k,h⟩

structure Shape (A B U D : Multiset ℕ) (g k h : ℕ) : Prop where
  pg : 0 < g
  pk : 0 < k
  ph : 0 < h
  ha : 2 ≤ A.card
  hb : 1 ≤ B.card
  hc : 1 ≤ U.card
  hd : 2 ≤ D.card
  va : good A
  vb : good B
  vc : good U
  vd : good D

theorem shape (x : Valid (path A B U D g k h)) : Shape A B U D g k h := by
  obtain ⟨a,b,c,d,e,f,j,l,o,p⟩ := x
  change 1 ≤ B.card ∧ 1 ≤ U.card at f
  exact ⟨a,b,c,d,f.1,f.2,e,j,l,o,p⟩

abbrev Match (A B U D : Multiset ℕ) (g k h : ℕ) (M O Z N : Multiset ℕ) (s t r : ℕ) :=
  Same (path A B U D g k h) (path M O Z N s t r)

theorem matched (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (p : PathForm G A B U D g k h) (q : PathForm H M O Z N s t r) :
    Match A B U D g k h M O Z N s t r := same_of_csf (d:=path A B U D g k h)
      (e:=path M O Z N s t r) ht hu p q hs

theorem base_eq {d e : Data} (x : Same d e) : base d = base e := by
  rw [base,base,x.lengths.1,x.lengths.2]

theorem total_eq {d e : Data} (x : Same d e) : total d = total e := by
  rw [total,total,x.lengths.1,x.lengths.2]

theorem total_ne {d : Data} (x : Valid d) : total d ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ u0_ne) (arms_nonzero x.all)

theorem plain (x : Match A B U D g k h M O Z N s t r) :
    depart (path A B U D g k h) + afterBoth A B U D g k h =
      depart (path M O Z N s t r) + afterBoth M O Z N s t r := by
  have e := x.connected X (C u0)
  rw [break_up,break_up,base_eq x,add_assoc,add_assoc] at e
  exact add_left_cancel e

theorem first_run (p : Shape A B U D g k h) (l : A.card ≤ D.card) :
    (depart (path A B U D g k h) + afterBoth A B U D g k h).coeff (A.card-1) =
      total (path A B U D g k h) * (fringe g A + if A.card=D.card then fringe h D else 0) := by
  obtain ⟨_,_,_,ha,hb,hc,hd,va,vb,_,vd⟩ := p
  rw [coeff_add,late_read ha hb hc hd va vb vd (by omega) (by omega)]
  have a : (depart (path A B U D g k h)).coeff (A.card-1) =
      total (path A B U D g k h) * fringe g A := by
    simp only [depart,total,arms,gaps,Multiset.insert_eq_cons,Multiset.sum_cons,
      Multiset.sum_singleton]
    rw [read _ _ le_rfl (by omega),piece,ite_eq_left rfl,eval_mul,eval_C,
      constant_series,add_assoc A B U, add_assoc A (B+U) D,pay _ _ va]
  rw [a,← mul_add]
  simp only [rush,ite_eq_right (show A.card-1+B.card ≠ A.card-1 by omega),add_zero,
    show (D.card-1=A.card-1) = (A.card=D.card) by exact propext (by omega)]

theorem outer (x : Match A B U D g k h M O Z N s t r)
    (l : A.card ≤ D.card) (l' : M.card ≤ N.card) (e : A.card = M.card) :
    fringe g A + (if A.card=D.card then fringe h D else 0) =
      fringe s M + (if M.card=N.card then fringe r N else 0) := by
  have y := first_run (shape x.left) l
  nth_rw 1 [plain x,e] at y
  rw [first_run (shape x.right) l',total_eq x] at y
  exact mul_left_cancel₀ (total_ne x.right) y.symm

theorem beyond (x : Match A B U D g k h A O Z N g t r)
    (d : a ≤ D.card-1) (e : a ≤ A.card-1+B.card)
    (f : a ≤ N.card-1) (j : a ≤ A.card-1+O.card) :
    rush a A B D g k h = rush a A O N g t r := by
  have u : A+(B+U+D) = A+(O+Z+N) := by
    simpa only [arms,add_assoc] using x.lengths.1
  have v := congrArg Multiset.sum x.lengths.2
  simp [gaps] at v
  have w : depart (path A B U D g k h) = depart (path A O Z N g t r) := by
    simp only [depart,add_left_cancel u,show k+h=t+r by omega]
  have q := plain x
  rw [w] at q
  have z := congrArg (fun y : F[X] => y.coeff a) (add_left_cancel q)
  have p := shape x.left
  have m := shape x.right
  rw [late_read p.ha p.hb p.hc p.hd p.va p.vb p.vd d e,
    late_read m.ha m.hb m.hc m.hd m.va m.vb m.vd f j,total_eq x] at z
  exact mul_left_cancel₀ (total_ne x.right) z

end Line
