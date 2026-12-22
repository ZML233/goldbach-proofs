import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarSymmetric

/- When a terminal has two arms its unrooted spider is a path. Use
   the order-two Taylor coefficient at v=1 of the connected identity. -/
noncomputable section
namespace StarCompare
open Finset SimpleGraph ForestSignature TwigTree Classical FourBoughs FourHub Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {g h k l j : ℕ}

variable {x y : Row} {A B C D E O : Bag} {d : ℕ}

def moments (L : Bag) : F := (L.map (fun i => u0^i)).sum

lemma moments_add (L M : Bag) :
    moments (L+M) = moments L + moments M := by simp [moments]

lemma leaf_two (q : A.card = 2) :
    leaf A = 1 + (X-1)*Polynomial.C (moments A) + (X-1)^2*Polynomial.C (u0^A.sum) := by
  obtain ⟨i,j,rfl⟩ := Multiset.card_eq_two.mp q
  simp [leaf,W,cone,FourHub.leg,I,moments,pow_add]
  ring

def quadratic (x : Row) := u0^x.a.sum + u0^x.b.sum + u0^x.c.sum

lemma quadratic_formula (q : flat 2 x) :
    firstW x = 3 + (X-1)*Polynomial.C (moments (allBags x)) +
      (X-1)^2*Polynomial.C (quadratic x) := by
  rw [firstW,leaf_two q.1,leaf_two q.2.1,leaf_two q.2.2,
    allBags,moments_add,moments_add,quadratic,map_add,map_add,map_add,map_add]
  ring

def defect (x : Row) := (leaf x.a-1)*(leaf x.b-1)*(leaf x.c-1)

lemma defect_div (x : Row) : (X-1)^3 ∣ defect x := by
  have h (A : Bag) : X-1 ∣ leaf A-1 := by
    have n : X-Polynomial.C 1 ∣ leaf A-1 := by
      rw [dvd_iff_isRoot,IsRoot,eval_sub,leaf_one,eval_one,sub_self]
    simpa using n
  rw [defect,show (X-1:Poly)^3 = (X-1)*(X-1)*(X-1) by ring]
  exact mul_dvd_mul (mul_dvd_mul (h _) (h _)) (h _)

lemma combined (x : Row) (g d : ℕ) :
    eval 1 (coeff2 g x + coeff1 g d x) = 1+u0^g := by
  simp only [coeff1,coeff2,power,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_sub,
    eval_one,leaf_one]
  ring

lemma quadratic_unique (t : Triple G H g 2 x y) :
    firstW x = firstW y := by
  have r : firstW x - firstW y = (X-1)^2 * Polynomial.C (quadratic x - quadratic y) := by
    rw [quadratic_formula t.left,quadratic_formula t.right,t.unionEq,map_sub]
    ring
  obtain ⟨W,w⟩ := dvd_sub (defect_div x) (defect_div y)
  have q : secondW x - secondW y = (X-1)^2 *
      (Polynomial.C (quadratic x - quadratic y) - (X-1) * W) := by
    have j := third_eq t.unionEq
    unfold defect at w
    unfold firstW at r
    unfold thirdW at j
    unfold secondW
    linear_combination r + j - w
  have m := triple_connected t
  rw [q,r] at m
  have e : (coeff2 g x + coeff1 g 2 x)*Polynomial.C (quadratic x - quadratic y) =
      coeff2 g x * ((X-1)*W) := by
    have z : (X-1:Poly) ≠ 0 := by
      intro f
      have b := congrArg (eval (0:F)) f
      simp at b
    apply mul_left_cancel₀ (pow_ne_zero 2 z)
    linear_combination m
  have b := congrArg (eval (1:F)) e
  rw [eval_mul,combined,eval_C,eval_mul,eval_mul,eval_sub,eval_X,eval_one,sub_self,
    zero_mul,mul_zero] at b
  have nn : 1+u0^g ≠ 0 :=
    ((AtZero.one.add (AtZero.power t.pairEq.left.pos.1))).ne (by norm_num)
  have h := (mul_eq_zero.mp b).resolve_left nn
  exact sub_eq_zero.mp (by rw [r,h,map_zero,mul_zero])

end StarCompare
