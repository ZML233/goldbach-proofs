import Conjectures.ChromaticTrees.FourBranchingReconstruction.Badge

noncomputable section
namespace FourHub
open Polynomial
open scoped Polynomial

open TwigTree FourBoughs

def tailValue (d : Data) (s : Mask) (n : ℕ) : F :=
  present n (d.a.card-1) s.a (fringe d.g d.a) +
  (if d.star then present n (d.c.card-1) s.c (fringe d.k d.c) else 0) +
  present n (d.d.card-1) s.d (fringe d.h d.d)

lemma card_eval {L : Multiset ℕ} (h : good L) (n w g : ℕ) (s : Bool) :
    (1-u0^g) * eval 0 (cardTerm n w s L) = u0^g * present n w s (fringe g L) := by
  have a : eval 0 (packet L) = (decay u0 L)⁻¹ := eq_inv_of_mul_eq_one_left (packet_at_zero h)
  cases s
  · by_cases e : w=n
    · simp only [present,cardTerm,Bool.false_eq_true,ite_false,e,ite_true,a,fringe]
      rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero g u0_ne),one_mul,div_eq_mul_inv]
    simp [present,cardTerm,e]
  simp [present,cardTerm]

lemma rail_zero (g : ℕ) : eval 0 (rail g) = u0^g := by simp [rail]

lemma tail_eq {d : Data} (h : Valid d) (s : Mask) (n : ℕ) :
    eval 0 (layer d s n) = u0^(gaps d).sum * tailValue d s n := by
  rcases d with ⟨t,A,B,U,D,g,k,r⟩
  obtain ⟨_,_,_,_,_,_,a,b,c,d⟩ := h
  change good A at a
  change good U at c
  change good D at d
  have ea := card_eval a n (A.card-1) g s.a
  have ec := card_eval c n (U.card-1) k s.c
  have ed := card_eval d n (D.card-1) r s.d
  cases t
  · simp only [layer,tailValue,Bool.false_eq_true,ite_false,gaps,Multiset.insert_eq_cons,Multiset.sum_cons,
      Multiset.sum_singleton,pow_add,eval_mul,eval_add,eval_X,eval_port,rail_zero]
    linear_combination u0^k * u0^r * ea + u0^g * u0^k * ed
  · simp only [layer,tailValue,ite_true,gaps,Multiset.insert_eq_cons,Multiset.sum_cons,
      Multiset.sum_singleton,pow_add,eval_mul,eval_add,eval_pow,eval_X,eval_port,rail_zero]
    linear_combination u0^k * u0^r * ea + u0^g * u0^r * ec + u0^g * u0^k * ed

theorem Same.tails {d e : Data} {s r : Mask} {n : ℕ} (a : Same d e)
    (q : layer d s n = layer e r n) : tailValue d s n = tailValue e r n := by
  have f := congrArg (eval (0:F)) q
  rw [tail_eq a.left,tail_eq a.right,a.lengths.2] at f
  exact mul_left_cancel₀ (pow_ne_zero _ u0_ne) f

end FourHub
