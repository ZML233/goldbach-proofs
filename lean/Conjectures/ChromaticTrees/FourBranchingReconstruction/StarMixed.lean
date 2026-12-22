import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarLayer
import Conjectures.ChromaticTrees.FourBranchingReconstruction.CrossRead

/- Moving a heavier weight from the center to a terminal changes a
   leaf-marked moment. It suffices to keep two positive cardinalities. -/
noncomputable section
namespace StarCompare
open Finset SimpleGraph ForestSignature TwigTree Classical FourBoughs FourHub Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {g h k l j : ℕ}

variable {x y : Row} {A B C D E O : Bag} {d : ℕ}

def selector (d r i : ℕ) : ℤ :=
  if i=0 ∨ i=d ∨ i=3*d+r-2 then 1 else 0

lemma heavy_separation (pd : 2 ≤ d) (pr : 0 < j) :
    Cross.starMom (selector d j) d (d+j-2) d d ≠
      Cross.starMom (selector d j) (d+j) (d-2) d d := by
  let μ := selector d j
  have atD : μ d = 1 := by simp [μ,selector]
  have atF (i : ℕ) (h : i = 3*d+j-2) : μ i = 1 := by simp [μ,selector,h]
  have bad (i : ℕ) (a : i ≠ 0) (b : i ≠ d) (c : i ≠ 3*d+j-2) : μ i = 0 := by
    simp [μ,selector,a,b,c]
  have t1 : Cross.starMom μ d (d+j-2) d d = -3-μ (d+j-2) := by
    rw [Cross.starMom,atD,bad (d+(d+j-2)+d+d) (by omega) (by omega) (by omega),
      atF (d+j-2+d+d) (by omega),atF (d+(d+j-2)+d) (by omega),
      bad (d+j-2+d) (by omega) (by omega) (by omega),
      bad (d+(d+j-2)) (by omega) (by omega) (by omega)]
    ring
  have t2 : Cross.starMom μ (d+j) (d-2) d d = -2 := by
    rw [Cross.starMom,atD,bad (d+j) (by omega) (by omega) (by omega),
      bad (d+j+(d-2)+d+d) (by omega) (by omega) (by omega),
      atF (d+j+(d-2)+d) (by omega),bad (d+j+(d-2)) (by omega) (by omega) (by omega)]
    ring
  rw [t1,t2]
  unfold μ selector
  split <;> omega

theorem no_transfer (p : Match G H g h k x y) (pd : 2 ≤ d)
    (a : x.a.card = d) (b : x.b.card = d) (c : x.c.card = d)
    (o : y.o.card = d-2) (f : y.b.card = d) (i : y.c.card = d)
    (heavy : d < y.a.card) : False := by
  let r := y.a.card-d
  have z := congrArg Multiset.card p.arms
  simp only [total,Multiset.card_add] at z
  have q : x.o.card=d+r-2 := by unfold r; omega
  have v : y.a.card=d+r := by unfold r; omega
  have r0 : 0 < r := by unfold r; omega
  have m := Cross.moments p.ht p.hu p.hs p.left.real p.right.real p.arms
    (selector d r) (by simp [selector]) (by
      unfold selector
      rw [ite_eq_right (by omega)])
  simp only [Cross.weighted,dat,ite_true,a,b,c,o,f,i,q,v] at m
  exact heavy_separation pd r0 m

end StarCompare
