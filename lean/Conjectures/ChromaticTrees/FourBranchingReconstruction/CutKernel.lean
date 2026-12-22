import Conjectures.ChromaticTrees.FourBranchingReconstruction.Formula

noncomputable section
namespace FourCuts
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs FourBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D U : Finset (Fin n)} {x y z w : Fin n} {k l : ℕ}
variable {L M N P : Multiset ℕ}

private theorem mul0 (p q : Bi) :
    (p*q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  rw [coeff_mul,show (antidiagonal (0:ℕ)) = {(0,0)} by decide]
  simp

private theorem mul1 (p q : Bi) :
    (p*q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [coeff_mul,show (antidiagonal (1:ℕ)) = {(0,1),(1,0)} by decide]
  simp

private theorem mul2 (p q : Bi) :
    (p*q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 +
      p.coeff 2 * q.coeff 0 := by
  rw [coeff_mul,show (antidiagonal (2:ℕ)) = {(0,2),(1,1),(2,0)} by decide]
  simp [add_assoc]

/-- Root degree and non-root leaf count, followed by the two endpoint polynomials.
The normalizations make the contribution of a path telescope. -/
structure Trace (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n)
    (d r : ℕ) (T J : Uni) : Prop where
  degree : (near G A x).card = d
  zero : (mass G A).coeff 0 = if d = 0 then 1 else 0
  leaves : (mass G A).coeff 1 = r + if d = 1 then 1 else 0
  base : (st Xv Yv G A x).coeff 0 = u^A.card
  point : d = 0 → (st Xv Yv G A x).coeff 1 = 0
  size : d = 0 → A.card = 1
  empty : (rootedMark G A x).coeff 0 = 0
  one : u * (rootedMark G A x).coeff 1 = r * u^A.card
  first : (1-u) * (st Xv Yv G A x).coeff 1 = T
  second : u * (rootedMark G A x).coeff 2 - (r+1 : Uni) * (st Xv Yv G A x).coeff 1 = J

theorem tip (G : SimpleGraph (Fin n)) (x : Fin n) : Trace G {x} x 0 0 0 0 := by
  constructor <;> simp [Xv,coeff_one]

variable {d e r s : ℕ} {T J F K : Uni}

def extraLeaf (e : ℕ) := if e = 0 then 1 else 0

theorem Trace.join (ht : G.IsTree) (h : Join G A B x y)
    (p : Trace G A x d r T J) (q : Trace G B y e s F K) :
    Trace G (A ∪ B) x (d+1) (r + (s + extraLeaf e))
      (u^B.card*T + u^A.card*F + u^A.card*(1-u))
      (u^B.card*J + u^A.card*K +
        u^A.card*(u*(s + if e = 1 then 1 else 0) - (s + (extraLeaf e : Uni) + 1))) := by
  have c0 : (Yv : Bi).coeff 0 = 0 := by simp [Yv]
  have c1 : (Yv : Bi).coeff 1 = 1 := by simp [Yv]
  have c2 : (Yv : Bi).coeff 2 = 0 := by simp [Yv,coeff_X]
  have cp (a b : ℕ) : (Yv^a).coeff b = if a = b then 1 else 0 := by
    simp only [Yv,coeff_X_pow,eq_comm (a := b) (b := a)]
  have o0 : (1:Bi).coeff 0 = 1 := by rw [coeff_one,ite_eq_left rfl]
  have o1 : (1:Bi).coeff 1 = 0 := by rw [coeff_one,ite_eq_right one_ne_zero]
  have ap : (extraLeaf e : Uni) = (if e = 0 then 1 else 0) := by
    unfold extraLeaf
    split <;> simp
  have eq : (extraLeaf e : Uni) * (st Xv Yv G B y).coeff 1 = 0 := by
    by_cases he : e = 0
    · rw [q.point he,mul_zero]
    simp [extraLeaf,he]
  have ec : u*(extraLeaf e : Uni) = u^B.card*(extraLeaf e : Uni) := by
    by_cases he : e = 0
    · rw [q.size he,pow_one]
    simp [extraLeaf,he]
  constructor
  · rw [h.degree ht h.fst,p.degree,ite_eq_left rfl]
  · rw [mass_join ht h,p.degree,q.degree]
    simp only [coeff_add,mul0,coeff_sub,o0,c0,p.zero,q.zero,cp,
      ite_eq_right (Nat.succ_ne_zero d)]
    ring
  · rw [mass_join ht h,p.degree,q.degree]
    simp only [coeff_add,mul1,coeff_sub,o0,o1,c0,c1,
      p.leaves,q.leaves,Nat.cast_add,ap,cp,show d+1=1 ↔ d=0 by omega]
    ring
  · rw [h.root_sum Xv Yv ht,mul0,coeff_add,c0,p.base,q.base,
      card_union_of_disjoint h.dj,pow_add,zero_add]
  · omega
  · omega
  · rw [mark_join ht h,armVal,armMark]
    simp only [coeff_add,mul0,c0,p.empty,q.empty,zero_mul,zero_add,mul_zero]
  · rw [mark_join ht h,armVal,armMark,card_union_of_disjoint h.dj,pow_add]
    simp only [coeff_add,mul1,mul0,c0,c1,p.empty,q.empty,p.base,q.base,q.zero,
      Nat.cast_add,← ap,zero_mul,one_mul,zero_add,mul_zero]
    linear_combination u^B.card*p.one + u^A.card*q.one + u^A.card*ec
  · rw [h.root_sum Xv Yv ht,mul1,coeff_add,coeff_add,c0,c1,p.base,q.base,← p.first,← q.first]
    ring
  · rw [mark_join ht h,armVal,armMark,h.root_sum Xv Yv ht]
    simp only [coeff_add,mul2,mul1,mul0,c0,c1,c2,p.empty,q.empty,p.base,q.base,
      q.zero,q.leaves,zero_mul,one_mul,zero_add,mul_zero,Nat.cast_add,← ap]
    linear_combination u^B.card*p.second + u^A.card*q.second +
      (1 + (st Xv Yv G B y).coeff 1)*p.one + (st Xv Yv G A x).coeff 1*q.one -
      u^A.card*eq + (st Xv Yv G A x).coeff 1*ec

end FourCuts
end
