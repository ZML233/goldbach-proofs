import Conjectures.ChromaticTrees.FourBranchingReconstruction.Normalize
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Mapping

noncomputable section
namespace FourHub
open Finset SimpleGraph ForestSignature TwigTree Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D U : Finset (Fin n)} {x y z : Fin n} {k l : ℕ}
variable {R : Type} [CommRing R]

open FourBoughs Polynomial
variable {d e : Data}

lemma lead_nonzero (a : Valid d) : evalTree (1 : ℚ) 0 0 d ≠ 0 := by
  rw [eval_zero _ _ a,leading,decay_zero a.all]
  have h := a.1
  have k := a.2.1
  have l := a.2.2.1
  simp [zero_pow h.ne',zero_pow k.ne',zero_pow l.ne']

lemma X_same_order {α : Type} [CommRing α] [IsDomain α] (a b : ℕ) (P Q : α[X])
    (hp : P.eval 0 ≠ 0) (hq : Q.eval 0 ≠ 0)
    (h : X^a * P = X^b * Q) : a = b := by
  have one (i j : ℕ) (U V : α[X]) (u : U.eval 0 ≠ 0)
      (eq : X^i * U = X^j * V) : j ≤ i := by
    by_contra! lt
    nth_rw 1 [show j = i + (j-i) by omega] at eq
    rw [pow_add,mul_assoc] at eq
    have r := mul_left_cancel₀ (pow_ne_zero i X_ne_zero) eq
    apply u
    rw [r,eval_mul,eval_pow,eval_X,zero_pow (show j-i ≠ 0 by omega),zero_mul]
  exact le_antisymm (one b a Q P hq h.symm) (one a b P Q hp h)

lemma lengths_le (h : Realizes G d) : 4 + leaves d ≤ n := by
  have z := data_size h
  have v := sum_large (valid h).all
  unfold leaves
  omega

def prune (d : Data) (n : ℕ) : ℚ[X] :=
  (1 + 1) ^ (n-(4+leaves d)) * evalTree 1 X 0 d

lemma prune_nonzero (a : Valid d) (n : ℕ) : (prune d n).eval 0 ≠ 0 := by
  have t := eval_map (evalRingHom (0:ℚ)) (1:ℚ[X]) X 0 d
  simp at t
  rw [prune,eval_mul,t,eval_pow,eval_add,eval_one]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (lead_nonzero a)

set_option maxHeartbeats 600000 in
theorem leaves_equal (h : Realizes G d) (g : Realizes H e)
    (E : overhead (1:ℚ[X]) X d * evalTree 1 X 0 d =
      overhead 1 X e * evalTree 1 X 0 e) : leaves d = leaves e := by
  rw [overhead_eq _ _ h,overhead_eq _ _ g] at E
  simp only [one_pow,mul_one,one_mul,mul_assoc] at E
  have z := X_same_order (8 + leaves d + 2*(n - (4+leaves d)))
    (8 + leaves e + 2*(n - (4+leaves e))) (prune d n) (prune e n)
    (prune_nonzero (valid h) n) (prune_nonzero (valid g) n) E
  have bound := lengths_le h
  have := lengths_le g
  omega

structure Same (d e : Data) : Prop where
  left : Valid d
  right : Valid e
  arity : leaves d = leaves e
  eqn : ∀ {R : Type} [CommRing R] [IsDomain R] (p v t : R),
    p ≠ 0 → 1+p ≠ 0 → evalTree p v t d = evalTree p v t e

theorem same_of_csf (ht : G.IsTree) (hu : H.IsTree)
    (h : Realizes G d) (g : Realizes H e) (hs : ∀ μ, countS G μ = countS H μ) :
    Same d e := by
  have w {S : Type} [CommRing S] (p v t : S) :
      overhead p v d * evalTree p v t d = overhead p v e * evalTree p v t e := by
    rw [← formula p v t ht h,← formula p v t hu g]
    exact Spin.partition_eq _ ht hu hs
  have le := leaves_equal h g (w 1 X 0)
  refine ⟨valid h,valid g,le,?_⟩
  intro R _ _ p v t hp hq
  have E := w (C p : R[X]) X (C t)
  rw [overhead_eq _ _ h,overhead_eq _ _ g,le] at E
  have c : (C p : R[X]) ≠ 0 := C_ne_zero.mpr hp
  have b : 1 + C p ≠ 0 := by simpa using (C_ne_zero.mpr hq)
  have eq := mul_left_cancel₀ (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (X_ne_zero (R:=R))) (pow_ne_zero _ c))
    (pow_ne_zero _ (mul_ne_zero c b))) E
  have ev := congrArg (evalRingHom v) eq
  rw [eval_map,eval_map] at ev
  simpa using ev

end FourHub
