import Conjectures.ChromaticTrees.FourBranchingReconstruction.Expansion
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Fringe
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Step

noncomputable section
namespace Line
open FourHub FourBoughs TwigTree SimpleGraph ForestSignature
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B U D M O Z N : Multiset ℕ} {g k h s t r : ℕ}

open Polynomial
open scoped Polynomial

def series (L : Multiset ℕ) := W X (C u0) L

lemma constant_series (L : Multiset ℕ) : eval 0 (series L) = decay u0 L := by
  change evalRingHom (0:F) (W X (C u0) L) = _
  rw [W_map]
  simp [W_zero]

def base (d : Data) := C (u0^(gaps d).sum) * series (arms d)
def depart (d : Data) :=
  X^(d.a.card-1) * (C ((1-u0^d.g)*u0^(d.k+d.h)) * series (d.b+d.c+d.d))

def piece (n i : ℕ) (P : F[X]) := if i=n then eval 0 P else 0

lemma read (i n : ℕ) (h : n ≤ i) (p : 0 < i) (P : F[X]) :
    (X^i*P).coeff n = piece n i P := by
  simpa [piece] using (Step.of_power n i p h P _ rfl).inc_eq

lemma late (i n : ℕ) (h : n < i) (P : F[X]) :
    (X^i*P).coeff n = 0 := by rw [read i n h.le (by omega),piece,ite_eq_right h.ne']

def afterBoth (A B U D : Multiset ℕ) (g k h : ℕ) : F[X] :=
  X^(D.card-1) * (C (u0^(g+k)*(1-u0^h)) * series (A+B+U)) +
  X^(A.card-1+B.card) * (C ((1-u0^k)*u0^h) * series (U+D)) +
  X^(A.card-1+(D.card-1)) * (C ((1-u0^g)*u0^k*(1-u0^h)) * series (B+U)) +
  X^(U.card+(D.card-1)) * (C ((1-u0^k)*u0^g) * series (A+B)) +
  X^(A.card-1+B.card+(D.card-1)) * (C ((1-u0^k)*(1-u0^h)) * series U) +
  X^(A.card-1+U.card+(D.card-1)) * (C ((1-u0^k)*(1-u0^g)) * series B) +
  X^(B.card+U.card+(D.card-1)) * (C (1-u0^g) * series A) +
  X^(A.card-1+B.card+U.card) * (C (1-u0^h) * series D)

set_option maxHeartbeats 800000 in
lemma break_up (A B U D : Multiset ℕ) (g k h : ℕ) :
    let d : Data := ⟨false,A,B,U,D,g,k,h⟩
    connected X (C u0) d = base d + depart d + afterBoth A B U D g k h := by
  dsimp only
  rw [path_connected]
  simp only [spPath,base,depart,afterBoth,series,gaps,arms,W_add,
    Multiset.insert_eq_cons,Multiset.sum_cons,Multiset.sum_singleton,pow_add,
    map_pow,map_one,map_mul,map_sub]
  ring

def rush (n : ℕ) (A B D : Multiset ℕ) (g k h : ℕ) : F :=
  (if D.card-1=n then fringe h D else 0) +
  (if A.card-1+B.card=n then (u0^g)⁻¹ * fringe k (A+B) else 0)

def total (d : Data) := u0^(gaps d).sum * decay u0 (arms d)

lemma pay (L M : Multiset ℕ) (a : good L) (i j : ℕ) :
    u0^(i+j) * decay u0 (L+M) * fringe i L =
      (1-u0^i) * u0^j * decay u0 M := by
  rw [pow_add,decay_join,fringe]
  have p := arms_nonzero a
  have q := pow_ne_zero i u0_ne
  field_simp

lemma pay_deep (L M : Multiset ℕ) (a : good L) (i j k : ℕ) :
    u0^(i+j+k) * decay u0 (L+M) * ((u0^i)⁻¹ * fringe j L) =
      (1-u0^j) * u0^k * decay u0 M := by
  rw [pow_add,pow_add,decay_join,fringe]
  have p := arms_nonzero a
  have q := pow_ne_zero i u0_ne
  have r := pow_ne_zero j u0_ne
  field_simp

variable {a : ℕ}

lemma late_read (ha : 2 ≤ A.card) (hb : 0 < B.card) (hc : 0 < U.card) (hd : 2 ≤ D.card)
    (va : good A) (vb : good B) (vd : good D)
    (x : a ≤ D.card-1) (y : a ≤ A.card-1+B.card) (g k h : ℕ) :
    (afterBoth A B U D g k h).coeff a =
      total ⟨false,A,B,U,D,g,k,h⟩ * rush a A B D g k h := by
  unfold afterBoth
  simp only [coeff_add]
  rw [read _ _ x (by omega),read _ _ y (by omega),
    late _ _ (by omega),late _ _ (by omega),late _ _ (by omega),
    late _ _ (by omega),late _ _ (by omega),late _ _ (by omega)]
  simp only [add_zero,piece,eval_mul,eval_C,constant_series,rush,mul_add,total,arms,
    gaps,Multiset.insert_eq_cons,Multiset.sum_cons,Multiset.sum_singleton]
  congr 1
  · split
    · rw [show g+(k+h)=h+(g+k) by omega,add_comm (A+B+U),pay _ _ vd,mul_comm (1-u0^h)]
    rw [mul_zero]
  split
  · rw [← Nat.add_assoc,add_assoc (A+B) U D,pay_deep _ _ (va.join vb)]
  rw [mul_zero]

end Line
