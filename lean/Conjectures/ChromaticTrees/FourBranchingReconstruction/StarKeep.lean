import Conjectures.ChromaticTrees.FourBranchingReconstruction.Layer

/- State sums with some matched vertices retained. The arms at all other
   vertices occur as one common product, in either trunk shape. -/
noncomputable section
namespace FourHub
open Polynomial FourBoughs

variable {R : Type} [CommRing R] {a b c e : R} {f g h q : Bool → R}

def Proportional (a b : R) (f g : Bool → R) := ∀ i, b * f i = a * g i

lemma Proportional.attach_pair (p t : R) (k : ℕ)
    (m : Proportional a b f g) (n : Proportional c e h q) :
    Proportional (a*c) (b*e) (attach p t k f h) (attach p t k g q) := by
  intro i
  unfold attach wire
  calc
    _ = b * f i * (ker p t k i false * (e * h false) +
        ker p t k i true * (e * h true)) := by ring
    _ = _ := by rw [m,n,n]; ring

lemma Proportional.total (m : Proportional a b f g) :
    b * sumEnds f = a * sumEnds g := by
  rw [sumEnds,sumEnds,mul_add,mul_add,m,m]

lemma proportional_tip (p v t : R) (j : ℕ) {L M : Multiset ℕ} {s : Bool}
    (r : s → L = M) :
    Proportional (cone p v t L true) (cone p v t M true)
      (gated p v t j L s) (gated p v t j M s) := by
  intro i
  cases s
  · cases i <;> simp [gated,center]; ring
  rw [r rfl]

lemma cone_inc (L : Multiset ℕ) : cone bigP X bigT L true ≠ 0 := by
  have h : eval 1 (cone bigP X bigT L true) = (1+X:F[X])^L.card := by
    induction L using Multiset.induction_on with
    | empty => simp [cone]
    | cons i L ih =>
      unfold cone at *
      rw [Multiset.map_cons,Multiset.prod_cons,eval_mul,ih,Multiset.card_cons,pow_succ]
      simp [leg,I,bigP,bigT]
      ring
  have o : (1:F[X])+X ≠ 0 := by
    intro e
    have r := congrArg (eval (0:F)) e
    simp at r
  intro e
  rw [e,Polynomial.eval_zero] at h
  exact pow_ne_zero _ o h.symm

theorem keep_eq (d e : Data) (s : Mask) (st : d.star = e.star)
    (ga : d.g = e.g) (gb : d.k = e.k) (gc : d.h = e.h) (ar : arms d = arms e)
    (a : s.a → d.a = e.a) (b : s.b → d.b = e.b)
    (c : s.c → d.c = e.c) (j : s.d → d.d = e.d) : KeepEq d s e s := by
  have va := proportional_tip bigP X bigT 1 a
  have vd := proportional_tip bigP X bigT 1 j
  have f : cone bigP X bigT d.b true * cone bigP X bigT d.a true *
      (cone bigP X bigT d.c true * cone bigP X bigT d.d true) = cone bigP X bigT (arms d) true := by
    simp [cone,arms]; ring
  have g : cone bigP X bigT e.b true * cone bigP X bigT e.a true *
      (cone bigP X bigT e.c true * cone bigP X bigT e.d true) = cone bigP X bigT (arms e) true := by
    simp [cone,arms]; ring
  unfold KeepEq
  apply mul_left_cancel₀ (cone_inc (arms e))
  simp only [retained,st,ga,gb,gc]
  split
  · have vb := proportional_tip bigP X bigT 3 b
    have vc := proportional_tip bigP X bigT 1 c
    have w := (((vb.attach_pair bigP bigT e.g va).attach_pair bigP bigT e.k vc).attach_pair
      bigP bigT e.h vd).total
    rw [mul_assoc _ (cone bigP X bigT e.c true),mul_assoc _ (cone bigP X bigT d.c true),g,f,ar] at w
    exact w
  have vb := proportional_tip bigP X bigT 2 b
  have vc := proportional_tip bigP X bigT 2 c
  have w := ((vb.attach_pair bigP bigT e.g va).attach_pair
    bigP bigT e.k (vc.attach_pair bigP bigT e.h vd)).total
  rw [g,f,ar] at w
  exact w

end FourHub
