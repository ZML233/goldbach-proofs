import Conjectures.ChromaticTrees.FourBranchingReconstruction.Connected

noncomputable section
namespace FourHub
open Polynomial
open scoped Polynomial

open FourBoughs TwigTree
variable {R : Type} [CommRing R] (v t : R)
variable {A B U D : Multiset ℕ} {g k h : ℕ}

lemma cone_low (L : Multiset ℕ) : cone 0 v t L false = 1 := by
  induction L using Multiset.induction_on with
  | empty => simp [cone]
  | cons l L ih =>
    unfold cone at *
    simp [leg,O,ih]

lemma W_add (A B : Multiset ℕ) : W v t (A+B) = W v t A * W v t B := by simp [W,cone]

lemma W_zero (A : Multiset ℕ) : W 0 t A = decay t A := by
  have e : leg 0 0 t true = fun l => 1-t^l := by funext l; simp [leg,I]
  rw [W,cone,e]
  rfl

lemma W_map {K : Type} [CommRing K] (f : R →+* K) (A : Multiset ℕ) :
    f (W v t A) = W (f v) (f t) A := by simpa [W] using cone_map f 0 v t A true

def spStar (g k h : R) (a b c d P Q U V : R) :=
  Q * ((1-g)*a + g*P) * ((1-k)*c + k*U) * ((1-h)*d + h*V) +
    b*c*d*(1-g)*P + a*b*d*(1-k)*U + a*b*c*(1-h)*V

def spPath (g k h : R) (a b c d P Q U V : R) :=
  k * Q * ((1-g)*a + g*P) * U * ((1-h)*d + h*V) +
  a*b*(1-k)*U*((1-h)*d + h*V) +
  c*d*(1-k)*Q*((1-g)*a + g*P) +
  b*c*d*(1-g)*P + a*b*c*(1-h)*V

theorem path_connected :
    connected v t ⟨false,A,B,U,D,g,k,h⟩ =
      spPath (t^g) (t^k) (t^h) (v^(A.card-1)) (v^B.card) (v^U.card) (v^(D.card-1))
        (W v t A) (W v t B) (W v t U) (W v t D) := by
  simp only [connected,restSum,totalPair,Bool.false_eq_true,ite_false,link,nodeSum,
    cone_low,spPath,W, Nat.add_sub_cancel,
    show A.card+1-2=A.card-1 by omega,show D.card+1-2=D.card-1 by omega]
  ring

theorem star_connected :
    connected v t ⟨true,A,B,U,D,g,k,h⟩ =
      spStar (t^g) (t^k) (t^h) (v^(A.card-1)) (v^(B.card+1)) (v^(U.card-1)) (v^(D.card-1))
        (W v t A) (W v t B) (W v t U) (W v t D) := by
  simp only [connected,restSum,totalPair,ite_true,link,nodeSum,cone_low,spStar,W,
    show B.card+3-2=B.card+1 by omega,show U.card+1-2=U.card-1 by omega,
    show A.card+1-2=A.card-1 by omega,show D.card+1-2=D.card-1 by omega]
  ring

end FourHub
