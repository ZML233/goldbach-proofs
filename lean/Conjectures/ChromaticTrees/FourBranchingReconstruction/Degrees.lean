import Conjectures.ChromaticTrees.FourBranchingReconstruction.Geometry

noncomputable section
namespace FourHub
open Finset SimpleGraph ForestSignature TwigTree Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D U : Finset (Fin n)} {x y z : Fin n} {k l : ℕ}
variable {R : Type} [CommRing R]

open Polynomial FourBoughs
variable {d e : Data}

def weights (d : Data) : Multiset ℕ :=
  if d.star then {d.a.card-1,d.b.card+1,d.c.card-1,d.d.card-1}
  else {d.a.card-1,d.b.card,d.c.card,d.d.card-1}

variable (p v : R)
lemma flat_cone {L : Multiset ℕ} (q : TwigTree.good L) (i : Bool) :
    cone p v 0 L i = (1+p*v)^L.card := by
  induction L using Multiset.induction_on with
  | empty => simp [cone]
  | cons l L ih =>
    have e : leg p v 0 i l = (1+p*v) := by
      cases i <;> simp [leg,I,O,zero_pow (q l (by simp)).ne',mul_comm]
    have b := ih q.tail
    unfold cone at *
    rw [Multiset.map_cons,Multiset.prod_cons,e,b,Multiset.card_cons,pow_succ,mul_comm]

lemma flat_sum {L : Multiset ℕ} (q : TwigTree.good L) (a : ℕ) :
    sumEnds (center p v 0 a L) = (1+p*v)^L.card * (p + v^(L.card+a-2)) := by
  simp only [sumEnds,center,Bool.false_eq_true,ite_false,ite_true,flat_cone p v q]
  ring

lemma flat_attach {g : ℕ} (q : 0 < g) (f h : Bool → R) :
    sumEnds (attach p 0 g f h) = p * sumEnds f * sumEnds h := by
  simp only [sumEnds,attach,wire,ker,zero_pow q.ne']
  ring

theorem flat_value (a : Valid d) :
    evalTree Yv Xv 0 d = Yv^3*(1+Yv*Xv)^leaves d * gapPoly (weights d) := by
  rcases d with ⟨s,ma,mb,mc,md,g,k,h⟩
  cases s
  · obtain ⟨g0,k0,h0,_,_,_,ha,hb,hc,hd⟩ := a
    simp only [evalTree, Bool.false_eq_true,ite_false,pathValue,
      flat_attach Yv g0,flat_attach Yv k0,flat_attach Yv h0,
      flat_sum Yv Xv ha,flat_sum Yv Xv hb,flat_sum Yv Xv hc,flat_sum Yv Xv hd]
    simp [weights,gapPoly,negGap,Yv,Xv,leaves,arms,pow_add]
    <;> ring
  · obtain ⟨g0,k0,h0,_,_,_,ha,hb,hc,hd⟩ := a
    simp only [evalTree,ite_true,starValue,flat_attach Yv g0,flat_attach Yv k0,
      flat_attach Yv h0,flat_sum Yv Xv ha,flat_sum Yv Xv hb,
      flat_sum Yv Xv hc,flat_sum Yv Xv hd]
    simp [weights,gapPoly,negGap,Yv,Xv,leaves,arms,pow_add]
    <;> ring

lemma y_one : 1 + Yv ≠ 0 := by
  intro h
  have r := congrArg (eval (0:Uni)) h
  simp [Yv] at r

theorem Same.degrees (h : Same d e) : weights d = weights e := by
  have a : Yv ≠ 0 := X_ne_zero
  have b : 1 + Yv*Xv ≠ 0 := by
    intro q
    have r := congrArg (eval (0:Uni)) q
    simp [Yv] at r
  have r := h.eqn Yv Xv 0 a y_one
  rw [flat_value h.left,flat_value h.right,h.arity] at r
  exact gapPoly_inj (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 a) (pow_ne_zero _ b)) r)

end FourHub
