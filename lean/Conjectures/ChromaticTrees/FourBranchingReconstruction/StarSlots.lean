import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarPulse
import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarUniform

/- Pair the three terminal directions cyclically. Cross multiplication by
   the common pruning baseline allows each pair to be compared alone. -/
noncomputable section
namespace StarCompare
open Finset SimpleGraph ForestSignature TwigTree Classical FourBoughs FourHub Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {g h k l j : ℕ}

variable {x y : Row} {A B C D E O : Bag} {d : ℕ}

open FourHub.Marked
variable {R : Type} [CommRing R]

lemma Match.compare [IsDomain R] (p : Match G H g h k x y)
    (s : Spin R) {u v w : R} (j0 : 2 ≤ j)
    (a : Visible (dat g h k x) j) (b : Visible (dat g h k y) j)
    (first : Slot s j x.b h y.c k u)
    (second : Slot s j x.c k y.a g v)
    (third : Slot s j x.a g y.b h w) : u+v+w=0 := by
  have eq := both_coeff s p.ht p.hu p.hs p.left.real p.right.real a b
  have cen : (baseline s x.o * baseline s y.o).coeff 0 = 1 := by
    rw [mul_coeff_zero,baseline_zero,baseline_zero,one_mul]
  have r := (((Focus.mul first second j0).mul third j0).mul (Focus.refl j cen) j0)
  rw [add_zero] at r
  apply r.read
  simp only [series,FourHub.arms,dat,ite_true,baseline_add] at eq
  convert eq using 2 <;> ac_rfl

lemma existing_zero {s : Spin R} (A : Bag) (p : 0<g) (q : g<h) (pj : 2 ≤ j)
    (r : j < 1+A.sum+g) : Slot s j A g A h 0 := by
  simpa only [neg_zero] using (slot_before s A p q pj r).flip (by omega)

lemma future {s : Spin R} (ga : TwigTree.good A) (gb : TwigTree.good B)
    (pg : 0<g) (ph : 0<h) (pj : 2 ≤ j) (ma : j < 1+A.sum) (mb : j < 1+B.sum) :
    Slot s j A g B h 0 := by
  simpa only [Marked.hit,ite_eq_right ma.ne',ite_eq_right mb.ne',sub_self] using
    newly s ga gb pg ph pj ma.le mb.le

lemma current {s : Spin R} (ga : TwigTree.good A) (gb : TwigTree.good B)
    (pg : 0<g) (ph : 0<h) (pj : 2 ≤ j) (ma : j = 1+A.sum) (mb : j = 1+B.sum) :
    Slot s j A g B h (blockWeight s A - blockWeight s B) := by
  simpa only [Marked.hit,ite_eq_left ma.symm,ite_eq_left mb.symm] using
    newly s ga gb pg ph pj ma.le mb.le

lemma lower (a : TwigTree.good A) (c : A.card=d) (h : 2 ≤ d) (l : ℕ) (r : d < l) :
    ∃ W : F[X], Marked.hit test (1+l) A = common l (d+1)*(X * W) := by
  by_cases q : A.sum=l
  · refine ⟨(1+1) * reduced A,?_⟩
    rw [Marked.hit,ite_eq_left (by omega),block_test a (by omega),q,c,common,common,
        show 2*l-d+3 = 2*l-(d+1)+3+1 by omega,pow_succ,
        show l-d = l-(d+1)+1 by omega,pow_succ]
    ring
  exact ⟨0,by simp [Marked.hit,q]⟩

lemma collision (ga : TwigTree.good A) (gb : TwigTree.good B)
    (gc : TwigTree.good C) (ge : TwigTree.good E)
    (ca : A.card = d+1) (cb : B.card = d+1) (cc : C.card = d) (ce : E.card = d)
    (sa : A.sum=l) (sb : B.sum=l) (h : 2 ≤ d)
    (e : -blockWeight test A + blockWeight test B +
      (Marked.hit test (1+l) C - Marked.hit test (1+l) E) = 0) : A=B := by
  have large := sum_large ga
  obtain ⟨U,u⟩ := lower gc cc h l (by omega)
  obtain ⟨V,v⟩ := lower ge ce h l (by omega)
  rw [block_test ga (by omega),block_test gb (by omega),ca,cb,sa,sb,u,v] at e
  have w : reduced A - reduced B = X*(U-V) := by
    apply mul_left_cancel₀ (common_ne l (d+1))
    linear_combination -e
  have r := congrArg (eval (0:F)) w
  rw [eval_sub,reduced_at (by omega),reduced_at (by omega),eval_mul,eval_X,zero_mul] at r
  exact decay_injective ga gb (sub_eq_zero.mp r)

end StarCompare
