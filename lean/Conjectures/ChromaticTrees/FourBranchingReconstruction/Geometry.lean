import Conjectures.ChromaticTrees.FourBranchingReconstruction.Comparison

noncomputable section
namespace FourHub
open Finset SimpleGraph ForestSignature TwigTree Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D U : Finset (Fin n)} {x y z : Fin n} {k l : ℕ}
variable {R : Type} [CommRing R]

open Polynomial FourBoughs
variable {d e : Data} {L M : Multiset ℕ}

lemma decay_map {K : Type} [CommRing K] (f : R →+* K) (t : R) (L : Multiset ℕ) :
    f (decay t L) = decay (f t) L := by
  induction L using Multiset.induction_on with
  | empty => simp [decay]
  | cons i L ih =>
    unfold decay at *
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,
      Multiset.prod_cons,map_mul,map_sub,map_one,map_pow,ih]

lemma decay_factors (L : Multiset ℕ) :
    decay u L = (1-u)^L.card * factors L := by
  induction L using Multiset.induction_on with
  | empty => simp [decay,factors]
  | cons i L ih =>
    have a : 1-u^i = (1-u) * row u i := by
      have h := geom_sum_mul u i
      unfold row
      linear_combination h
    have q : decay u (i ::ₘ L) = (1-u^i) * decay u L := by simp [decay]
    rw [q,a,ih,Multiset.card_cons,pow_succ,factors_cons]
    ring

lemma decay_ne (h : TwigTree.good L) : decay u L ≠ 0 := by
  rw [decay_factors]
  have e : 1 - u ≠ 0 := by
    intro a
    have d := congrArg (eval (0:ℂ)) a
    simp [u] at d
  exact mul_ne_zero (pow_ne_zero _ e) (factors_ne h)

lemma decay_inj (a : TwigTree.good L) (b : TwigTree.good M) (q : L.card = M.card)
    (e : decay u L = decay u M) : L = M := by
  rw [decay_factors,decay_factors,q] at e
  have f := decay_ne b
  rw [decay_factors] at f
  exact factors_inj a b q (mul_left_cancel₀ (left_ne_zero_of_mul f) e)

def negGap (j : ℕ) := -(u^j)
def gapPoly (L : Multiset ℕ) : Bi :=
  ((L.map negGap).map fun a => X - Polynomial.C a).prod

lemma gapPoly_monic (L : Multiset ℕ) : Monic (gapPoly L) :=
  monic_multisetProd_X_sub_C (L.map negGap)

lemma gapPoly_inj (q : gapPoly L = gapPoly M) : L = M := by
  have z := congrArg roots q
  rw [gapPoly,gapPoly,roots_multiset_prod_X_sub_C,roots_multiset_prod_X_sub_C] at z
  have j : Function.Injective negGap := by
    intro i l h
    have e := congrArg natDegree (neg_injective h : u^i = u^l)
    simpa [u] using e
  exact Multiset.map_injective j z

lemma leading_F (d : Data) :
    leading Yv Xv d = Yv^4 * (Polynomial.C (decay u (arms d)) * gapPoly (gaps d)) := by
  rw [leading,decay_map]
  simp [gapPoly,gaps,negGap,Yv,Xv,mul_assoc]

theorem Same.lengths (h : Same d e) : arms d = arms e ∧ gaps d = gaps e := by
  have a : Yv ≠ 0 := X_ne_zero
  have b : 1 + Yv ≠ 0 := by
    intro q
    have r := congrArg (eval (0:Uni)) q
    simp [Yv] at r
  have r := h.eqn Yv 0 Xv a b
  rw [eval_zero _ _ h.left,eval_zero _ _ h.right,leading_F,leading_F] at r
  have y := mul_left_cancel₀ (pow_ne_zero _ a) r
  have q := congrArg leadingCoeff y
  rw [leadingCoeff_mul,leadingCoeff_mul,(gapPoly_monic _).leadingCoeff,
    (gapPoly_monic _).leadingCoeff,leadingCoeff_C,leadingCoeff_C,mul_one,mul_one] at q
  rw [q] at y
  have neq : (Polynomial.C (decay u (arms e)) : Bi) ≠ 0 := C_ne_zero.mpr (decay_ne h.right.all)
  exact ⟨decay_inj h.left.all h.right.all h.arity q, gapPoly_inj (mul_left_cancel₀ neq y)⟩

end FourHub
