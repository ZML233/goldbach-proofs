import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarRepeat
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Expansion

/- For three equal gaps, the connected part determines the second
   elementary symmetric function once the sum is known. -/
noncomputable section
namespace StarCompare
open Finset SimpleGraph ForestSignature TwigTree Classical FourBoughs FourHub Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {g h k l j : ℕ}

variable {x y : Row} {A B C D E O : Bag} {d : ℕ}

abbrev Poly := Polynomial F

def leaf (A : Bag) : Poly := W X (Polynomial.C u0) A
def firstW (x : Row) : Poly := leaf x.a + leaf x.b + leaf x.c
def secondW (x : Row) : Poly :=
  leaf x.a * leaf x.b + leaf x.a * leaf x.c + leaf x.b * leaf x.c
def thirdW (x : Row) : Poly := leaf x.a * leaf x.b * leaf x.c

lemma leaf_zero (A : Bag) : eval 0 (leaf A) = decay u0 A := by
  simpa [leaf,W_zero] using W_map X (Polynomial.C u0) (evalRingHom (0:F)) A

lemma leaf_ne (a : TwigTree.good A) : leaf A ≠ 0 := by
  intro eq
  have w := leaf_zero A
  rw [eq,Polynomial.eval_zero] at w
  exact (decay_at a).ne one_ne_zero w.symm

lemma leaf_one (A : Bag) : eval 1 (leaf A) = 1 := by
  induction A using Multiset.induction_on with
  | empty => simp [leaf,W,cone]
  | cons i A ih =>
    unfold leaf W cone at *
    rw [Multiset.map_cons,Multiset.prod_cons,eval_mul,ih]
    simp [FourHub.leg,I]

lemma leaf_equal (a : TwigTree.good A) (b : TwigTree.good B) (e : leaf A = leaf B) :
    A = B := decay_injective a b (by rw [← leaf_zero,e,leaf_zero])

def readLeaf (q : Poly) : Bag :=
  if h : ∃ A, TwigTree.good A ∧ leaf A = q then Classical.choose h else 0

lemma read_true (h : TwigTree.good A) : readLeaf (leaf A) = A := by
  have hex : ∃ B, TwigTree.good B ∧ leaf B = leaf A := ⟨A,h,rfl⟩
  rw [readLeaf,dite_eq_left hex]
  exact leaf_equal (Classical.choose_spec hex).1 h (Classical.choose_spec hex).2

lemma third_eq (q : allBags x = allBags y) : thirdW x = thirdW y := by
  have h := congrArg leaf q
  simpa only [thirdW,allBags,leaf,W_add] using h

def polyRoots (x : Row) : Multiset Poly := {leaf x.a,leaf x.b,leaf x.c}

lemma roots_eq (a : firstW x = firstW y) (b : secondW x = secondW y)
    (c : thirdW x = thirdW y) : polyRoots x = polyRoots y := by
  let p := fun z : Row => ((polyRoots z).map (fun f => X - Polynomial.C f)).prod
  have eq (z : Row) :
      p z = X^3 - Polynomial.C (firstW z)*X^2 +
        Polynomial.C (secondW z)*X - Polynomial.C (thirdW z) := by
    simp [p,polyRoots,firstW,secondW,thirdW]
    ring
  have q : p x = p y := by rw [eq,eq,a,b,c]
  have r := congrArg roots q
  simpa only [p,roots_multiset_prod_X_sub_C] using r

lemma Triple.iso_roots (t : Triple G H g d x y) (e : polyRoots x = polyRoots y) :
    Nonempty (G ≃g H) := by
  have p := t.pairEq
  have s := congrArg (Multiset.map (fun z => (readLeaf z,g))) e
  obtain ⟨a,b,c,_⟩ := p.left.good
  obtain ⟨f,i,j,_⟩ := p.right.good
  have z : terminals x.a x.b x.c g g g = terminals y.a y.b y.c g g g := by
    simpa [terminals,polyRoots,read_true a,read_true b,read_true c,
      read_true f,read_true i,read_true j] using s
  have h := StarForm.reorder p.left p.ht z
  rw [t.center] at h
  exact StarForm.iso p.ht p.hu h p.right

def power (g : ℕ) : Poly := (Polynomial.C u0)^g
def coeff1 (g d : ℕ) (x : Row) : Poly :=
  X^(d-1)*power g*(1-power g)*leaf x.o + X^(x.o.card+1)*X^(d-1)
def coeff2 (g : ℕ) (x : Row) : Poly := (power g)^2 * leaf x.o

lemma power_ne (g : ℕ) : power g ≠ 0 :=
  pow_ne_zero _ (C_ne_zero.mpr u0_ne)

lemma one_sub_power (a : 0 < g) : 1-power g ≠ 0 := by
  simpa [power] using (C_ne_zero.mpr (delta_ne a))

lemma triple_connected (t : Triple G H g d x y) :
    coeff2 g x * (secondW x - secondW y) +
    coeff1 g d x * (firstW x - firstW y) = 0 := by
  obtain ⟨a,b,c⟩ := t.left
  obtain ⟨e,f,i⟩ := t.right
  have s := t.pairEq.same.connected (X:Poly) (Polynomial.C u0)
  simp only [dat,star_connected,a,b,c,e,f,i,← t.center] at s
  have q := third_eq t.unionEq
  apply mul_left_cancel₀ (mul_ne_zero
    (pow_ne_zero (d-1) (X_ne_zero (R:=F))) (one_sub_power t.pairEq.left.pos.1))
  rw [mul_zero]
  unfold coeff2 coeff1 firstW secondW power leaf
  unfold spStar at s
  unfold thirdW leaf at q
  linear_combination s - (Polynomial.C u0 ^ g)^3 * W X (Polynomial.C u0) x.o * q

theorem Triple.iso_first (t : Triple G H g d x y) (a : firstW x = firstW y) :
    Nonempty (G ≃g H) := by
  have s := triple_connected t
  rw [a,sub_self,mul_zero,add_zero] at s
  have h := mul_ne_zero (pow_ne_zero 2 (power_ne g)) (leaf_ne t.pairEq.left.good.2.2.2)
  have e := sub_eq_zero.mp ((mul_eq_zero.mp s).resolve_left h)
  exact t.iso_roots (roots_eq a e (third_eq t.unionEq))

end StarCompare
