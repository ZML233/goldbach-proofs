import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarSymmetric

/- Recover the sum of W for equal orders directly. The coefficient of p
   in the normalized spider value is W plus a sum over individual arms. -/
noncomputable section
namespace StarCompare
open Finset SimpleGraph ForestSignature TwigTree Classical FourBoughs FourHub Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {g h k l j : ℕ}

variable {x y : Row} {A B C D E O : Bag} {d : ℕ}

open FourHub.Marked

abbrev varV : Poly[X] := Polynomial.C X
abbrev varT : Poly[X] := Polynomial.C (Polynomial.C u0)
def probe : Spin Poly[X] := pair X varV varT
def high (A : Bag) : Poly[X] := spiderValue X varV varT A
def denom (m d : ℕ) : Poly[X] :=
  probe.cross * (scale X varV ^ (m-d) * (X*varV)^d) * varV^2

lemma probe_eq (a : TwigTree.good A) (b : 2 ≤ A.card) :
    blockWeight probe A = denom A.sum A.card * high A := by
  rw [probe,value X varV varT a b,twigCost_eq X varV a]
  rfl

lemma denom_ne (m d : ℕ) : denom m d ≠ 0 := by
  have n : (varV : Poly[X]) ≠ 0 := C_ne_zero.mpr X_ne_zero
  have a : 1-varT ≠ 0 := by
    have e : 1-u0 ≠ 0 := by simpa using (delta_ne (show 0 < 1 by decide))
    have z : (1:Poly)-Polynomial.C u0 ≠ 0 := by simpa using (C_ne_zero.mpr e)
    simpa [varT] using (C_ne_zero.mpr z)
  have h : (1:Poly[X])+X ≠ 0 := by
    intro eq
    have q := congrArg (eval (0:Poly)) eq
    simp at q
  simp only [denom,probe,pair,scale]
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero n X_ne_zero) a)
      (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ n) X_ne_zero) h))
        (pow_ne_zero _ (mul_ne_zero X_ne_zero n)))) (pow_ne_zero _ n)

def correction (A : Bag) : Poly :=
  (A.map (fun i => Polynomial.C (u0^i) + X*(1-Polynomial.C (u0^i)))).sum

lemma cor_add (A B : Bag) :
    correction (A+B) = correction A + correction B := by simp [correction]

lemma low_coeff (A : Bag) (s : Bool) :
    (cone X varV varT A s).coeff 0 = cone 0 X (Polynomial.C u0) A s := by
  simpa [varV,varT] using
    cone_map (constantCoeff : Poly[X] →+* Poly) X varV varT A s

lemma off_coeff (A : Bag) : (cone X varV varT A false).coeff 1 = correction A := by
  induction A using Multiset.induction_on with
  | empty => simp [cone,correction,one_coeff]
  | cons i A ih =>
    have z : cone X varV varT (i ::ₘ A) false =
        cone X varV varT A false +
        X * (Polynomial.C (Polynomial.C (u0^i)+X*(1-Polynomial.C (u0^i))) *
          cone X varV varT A false) := by
      simp [cone,FourHub.leg,O,varV,varT]
      ring
    rw [z,coeff_add,ih,show 1=0+1 from rfl,coeff_X_mul,mul_coeff_zero,
      coeff_C_zero,low_coeff,cone_low]
    simp [correction,add_comm]

lemma high_coeff (A : Bag) :
    (high A).coeff 1 = X^(A.card-2) * correction A + leaf A := by
  rw [high,spiderValue,coeff_add,show varV^(A.card-2) = Polynomial.C (X^(A.card-2)) by
    simp [varV],coeff_C_mul,off_coeff,show 1 = 0+1 from rfl,coeff_X_mul,low_coeff]
  rfl

def highSum (x : Row) := high x.a + high x.b + high x.c
def probeSum (x : Row) :=
  blockWeight probe x.a + blockWeight probe x.b + blockWeight probe x.c

lemma probe_sum (a : Has G g h k x) (r : flat d x)
    (z : x.a.sum=l ∧ x.b.sum=l ∧ x.c.sum=l) :
    probeSum x = denom l d * highSum x := by
  obtain ⟨a₁,a₂,a₃,_⟩ := a.good
  obtain ⟨b₁,b₂,b₃⟩ := a.size
  rw [probeSum,probe_eq a₁ b₁,probe_eq a₂ b₂,probe_eq a₃ b₃,
    r.1,r.2.1,r.2.2,z.1,z.2.1,z.2.2,highSum,mul_add,mul_add]

lemma high_sum (r : flat d x) :
    (highSum x).coeff 1 = X^(d-2)*correction (allBags x) + firstW x := by
  rw [highSum,coeff_add,coeff_add,high_coeff,high_coeff,high_coeff,r.1,r.2.1,r.2.2,
    allBags,cor_add,cor_add,firstW]
  ring

lemma Triple.iso_three (t : Triple G H g d x y)
    (z : x.a.sum=l ∧ x.b.sum=l ∧ x.c.sum=l)
    (u : y.a.sum=l ∧ y.b.sum=l ∧ y.c.sum=l) : Nonempty (G ≃g H) := by
  have p := t.pairEq
  have h : 2 ≤ 1+l := by
    have a := sum_large p.left.good.1
    have b := p.left.size.1
    omega
  have a : 1+l ≤ earliest (dat g g g x) := by
    rw [before_iff]
    simp [dat,z]
  have b : 1+l ≤ earliest (dat g g g y) := by
    rw [before_iff]
    simp [dat,u]
  have r := (scores probe p.ht p.hu p.hs p.left.real p.right.real h a b).1
  have e : probeSum x = probeSum y := by
    simpa only [probeSum,score,Marked.hit,dat,ite_true,z.1,z.2.1,z.2.2,u.1,u.2.1,u.2.2] using r
  rw [probe_sum p.left t.left z,probe_sum p.right t.right u] at e
  have m := congrArg (fun f : Poly[X] => f.coeff 1) (mul_left_cancel₀ (denom_ne _ _) e)
  change (highSum x).coeff 1 = (highSum y).coeff 1 at m
  rw [high_sum t.left,high_sum t.right,t.unionEq] at m
  exact t.iso_first (add_left_cancel m)

end StarCompare
