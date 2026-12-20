import Conjectures.Goldbach.TgfqtLong.LogForms
import Mathlib.LinearAlgebra.Dual.Lemmas

/- TopDDefs -/
section
/-!
# Algebraic reduction in top degree for the graph of a rational phase
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Top
open Finset MvPolynomial
open scoped Classical BigOperators

abbrev K2 := ℂ_[2]
abbrev V (D : ℕ) := Option (Option (Fin D))
abbrev R (D : ℕ) := MvPolynomial (Fin D) K2
abbrev W (D : ℕ) := MvPolynomial (V D) K2

variable {K : ℕ} (D : ℕ) (β u γ : Fin K → K2)

def form (j : Fin K) : R D :=
  C (u j) + ∑ i : Fin D, C (β j ^ i.val) * X i

def Good : Prop :=
  ∀ S : Finset (Fin K), (¬ Set.InjOn β ↑S ∨ D < S.card) →
    ∃ c : Fin K → K2, ∑ j ∈ S, c j • form D β u j = 1

def Q : R D := ∏ j, form D β u j

def P : R D := ∑ j, γ j • ∏ k ∈ univ.erase j, form D β u k

def lift {D : ℕ} : R D →ₐ[K2] W D :=
  rename (fun i : Fin D => some (some i))

def graph : W D :=
  X (some none) * lift (P D β u γ) + X none * (1 - lift (Q D β u) * X (some none))

def twist {D : ℕ} (a : K2) (F : W D) (i : V D) (f : W D) : W D :=
  pderiv i f + C a * pderiv i F * f

def Spans {D : ℕ} (a : K2) (F : W D) (N : ℕ) : Prop :=
  ∃ s : Finset (W D), s.card ≤ N ∧ ∀ f : W D,
    ∃ c : W D → K2, ∃ g : V D → W D,
      f = (∑ h ∈ s, c h • h) + ∑ i, twist a F i (g i)

def Goal : Prop :=
  ∀ (D K : ℕ) (β u γ : Fin K → K2) (a : K2), 1 ≤ D → Good D β u →
    a ≠ 0 → Spans a (graph D β u γ) (2^D * K.choose D)

end ChowlaAndTwinPrimeOverFqT.Pole.Top
end
end

/- TopDGraph -/
section
/-!
# Elimination of the two graph coordinates

A linear functional vanishing on twisted derivatives is determined by
its values on polynomials independent of z. On these polynomials it
kills 1−QY. The remaining equations are rational differentiation on
Y=1/Q, after accounting for the factor 1/Q from the graph projection.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Top
open Finset MvPolynomial
open scoped Classical BigOperators

abbrev B (D : ℕ) := MvPolynomial (Option (Fin D)) K2
abbrev Dual (D : ℕ) := W D →ₗ[K2] K2

variable {D K : ℕ} {β u γ : Fin K → K2} {a : K2} {L : Dual D}

def ins {I : Type} : MvPolynomial I K2 →ₐ[K2] MvPolynomial (Option I) K2 :=
  rename some

def Y : B D := X none
def Z : W D := X none

lemma ins_twice (f : R D) : ins (ins f) = lift f := by
  simp only [ins,lift,rename_rename]
  rfl

lemma ins_C {I : Type} (t : K2) : ins (I:=I) (C t) = C t := rename_C _ _

lemma ins_nonder {I : Type} (h : MvPolynomial I K2) : pderiv none (ins h) = 0 := by
  induction h using MvPolynomial.induction_on with
  | C c => rw [ins_C,pderiv_C]
  | add f g hf hg => rw [map_add,map_add,hf,hg,add_zero]
  | mul_X f i hf =>
    rw [map_mul,pderiv_mul,hf,zero_mul,zero_add,ins,rename_X,pderiv_X_of_ne (by simp),mul_zero]

lemma ins_der {I : Type} (i : I) (h : MvPolynomial I K2) :
    pderiv (some i) (ins h) = ins (pderiv i h) :=
  pderiv_rename (Option.some_injective _) _ _

lemma ins_form (D : ℕ) (β u γ : Fin K → K2) :
    graph D β u γ = ins (Y * ins (P D β u γ)) + Z * ins (1 - Y * ins (Q D β u)) := by
  rw [map_sub,map_one,map_mul,map_mul,ins_twice,ins_twice]
  have hy : ins (Y (D:=D)) = X (some none) := rename_X _ _
  rw [hy,Z,graph,mul_comm (lift (Q D β u))]

lemma dz_graph (D : ℕ) (β u γ : Fin K → K2) :
    pderiv none (graph D β u γ) = ins (1 - Y * ins (Q D β u)) := by
  rw [ins_form,map_add,ins_nonder,pderiv_mul,ins_nonder,Z,pderiv_X_self]
  ring

lemma dy_graph (D : ℕ) (β u γ : Fin K → K2) :
    pderiv (some none) (graph D β u γ) = ins (ins (P D β u γ)) -
      Z * ins (ins (Q D β u)) := by
  rw [ins_form,map_add,pderiv_mul (f:=Z),ins_der,ins_der,map_sub (pderiv (R:=K2) (none : Option (Fin D))),pderiv_one,
    pderiv_mul,pderiv_mul,ins_nonder,ins_nonder,Y,pderiv_X_self,Z,pderiv_X_of_ne (by simp)]
  simp [sub_eq_add_neg]

lemma dx_graph (D : ℕ) (β u γ : Fin K → K2) (i : Fin D) :
    pderiv (some (some i)) (graph D β u γ) = ins (Y * ins (pderiv i (P D β u γ))) -
      Z * ins (Y * ins (pderiv i (Q D β u))) := by
  rw [ins_form,map_add,pderiv_mul (f:=Z),ins_der,ins_der,map_sub (pderiv (R:=K2) (some i)),pderiv_one,pderiv_mul,pderiv_mul,
    ins_der,ins_der,Y,pderiv_X_of_ne (by simp),Z,pderiv_X_of_ne (by simp)]
  simp [sub_eq_add_neg]

structure Kills (L : Dual D) (a : K2) (β u γ : Fin K → K2) : Prop where
  hn : a ≠ 0
  zero : ∀ i f, L (twist a (graph D β u γ) i f) = 0

namespace Kills

variable (h : Kills L a β u γ)
include h

lemma constraint (f : B D) :
    L (ins ((1 - Y * ins (Q D β u)) * f)) = 0 := by
  have he := h.zero none (ins f)
  rw [twist,ins_nonder,dz_graph,zero_add,mul_assoc,C_mul',map_smul,smul_eq_mul] at he
  rw [map_mul]
  exact (mul_eq_zero.mp he).resolve_left h.hn

lemma omit_z (f : W D) :
    L ((C a * Z) * f) = L (C a * ins (Y * ins (P D β u γ)) * f +
      ins Y * pderiv (some none) f - Z * pderiv none f) := by
  have he := (h.zero (some none) (ins Y * f)).trans (h.zero none (Z * f)).symm
  rw [twist,twist,dy_graph,dz_graph,pderiv_mul,pderiv_mul,ins_der,Y,pderiv_X_self,map_one,
    Z,pderiv_X_self,map_sub,map_one,map_mul] at he
  rw [← sub_eq_zero,← map_sub] at he
  rw [← sub_eq_zero,← map_sub]
  convert congrArg Neg.neg he using 1
  · rw [← map_neg,map_mul]
    congr 1
    unfold Z Y
    ring
  rw [neg_zero]

lemma remove_z (f : B D) :
    L (C a * Z * ins f) =
      L (ins (C a * (Y * ins (P D β u γ)) * f + Y * pderiv none f)) := by
  rw [h.omit_z,ins_nonder,ins_der,mul_zero,sub_zero]
  simp only [map_add,map_mul,ins_C]



lemma with_z (hz : ∀ f : B D, L (ins f) = 0) (n : ℕ) (f : B D) :
    L (Z^n * ins f) = 0 := by
  induction n generalizing f with
  | zero => rw [pow_zero,one_mul,hz]
  | succ n ih =>
    have he := h.omit_z (Z^n * ins f)
    have hd : Z * pderiv none (Z^n * ins f) = (n:W D) * Z^n * ins f := by
      rw [pderiv_mul,pderiv_pow,ins_nonder,mul_zero,add_zero,Z,pderiv_X_self,mul_one]
      cases n with
      | zero => simp
      | succ n => rw [Nat.add_sub_cancel,pow_succ]; ring
    have hy : pderiv (some none) (Z^n * ins f) = Z^n * ins (pderiv none f) := by
      rw [pderiv_mul,ins_der,pderiv_pow,Z,pderiv_X_of_ne (by simp)]
      ring
    have hs : L (C a * (Z^(n+1) * ins f)) = 0 := by
      rw [pow_succ', mul_assoc Z, ← mul_assoc (C a)]
      rw [he,hd,hy]
      have hm := ih (C a * (Y * ins (P D β u γ)) * f + Y * pderiv none f - (n:B D) * f)
      simp only [map_sub,map_add,map_mul,map_natCast,ins_C] at hm
      rw [map_mul (ins : B D →ₐ[K2] W D) Y]
      convert hm using 2
      ring
    rw [C_mul',map_smul,smul_eq_mul] at hs
    exact (mul_eq_zero.mp hs).resolve_left h.hn

lemma closed (hz : ∀ f : B D, L (ins f) = 0) (w : W D) : L w = 0 := by
  have he (w : W D) (n : ℕ) (f : B D) : L (w * (Z ^ n * ins f)) = 0 := by
    induction w using MvPolynomial.induction_on generalizing n f with
    | C r =>
      rw [C_mul',map_smul,h.with_z hz,smul_zero]
    | add w w' hw hw' => rw [add_mul,map_add,hw,hw',zero_add]
    | mul_X w i hw =>
      cases i with
      | none =>
        convert hw (n+1) f using 2
        rw [pow_succ',Z]
        ring
      | some i =>
        convert hw n (X i * f) using 2
        rw [map_mul,ins,rename_X]
        ring
  simpa using he w 0 1

end Kills

end ChowlaAndTwinPrimeOverFqT.Pole.Top
end
end

/- TopDResidue -/
section
/-!
# The residue equation in polynomial coordinates

Set Y = 1/Q. Under graph reduction the lift of ∂ᵢ becomes the operator
∂ᵢ − Y² (∂ᵢ Q) ∂Y. Multiplication by Q removes the extra Jacobian term.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Top
open Finset MvPolynomial
open scoped Classical BigOperators

variable {D K : ℕ} {β u γ : Fin K → K2} {a : K2} {L : Dual D}

def δ (q : R D) (i : Fin D) : Derivation K2 (B D) (B D) :=
  pderiv (some i) - (Y^2 * ins (pderiv i q)) • pderiv none

lemma δ_val (q : R D) (i : Fin D) (f : B D) :
    δ q i f = pderiv (some i) f - Y^2 * ins (pderiv i q) * pderiv none f := rfl

lemma δ_Y (q : R D) (i : Fin D) : δ q i Y = -(Y^2 * ins (pderiv i q)) := by
  rw [δ_val,Y,pderiv_X_self,pderiv_X_of_ne (by simp),mul_one,zero_sub]

lemma δ_ins (q : R D) (i : Fin D) (f : R D) :
    δ q i (ins f) = ins (pderiv i f) := by
  rw [δ_val,ins_der,ins_nonder,mul_zero,sub_zero]

lemma δ_mul (q : R D) (i : Fin D) (f g : B D) :
    δ q i (f*g) = δ q i f * g + f * δ q i g := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

def observe (L : Dual D) (q : R D) : B D →ₗ[K2] K2 where
  toFun f := L (ins (ins q * f))
  map_add' f h := by rw [mul_add,map_add,map_add]
  map_smul' t f := by rw [mul_smul_comm,map_smul,map_smul]; rfl

namespace Kills
variable (h : Kills L a β u γ)
include h

lemma basic (i : Fin D) (f : B D) :
    L (ins (pderiv (some i) f + C a * (Y * ins (pderiv i (P D β u γ))) * f)) =
      L (ins (C a * (Y * ins (P D β u γ)) * (Y * ins (pderiv i (Q D β u)) * f) +
        Y * pderiv none (Y * ins (pderiv i (Q D β u)) * f))) := by
  rw [← h.remove_z,←sub_eq_zero,← map_sub]
  have hs := h.zero (some (some i)) (ins f)
  rw [twist,ins_der,dx_graph] at hs
  simp only [map_add,map_mul,ins_C] at hs ⊢
  rw [←map_add] at hs
  convert hs using 2
  ring

lemma equation (i : Fin D) (f : B D) :
    observe L (Q D β u) (δ (Q D β u) i f +
      C a * δ (Q D β u) i (Y * ins (P D β u γ)) * f) = 0 := by
  let q := Q D β u
  have he := h.basic i (ins q * f)
  rw [← sub_eq_zero,←map_sub,←map_sub] at he
  have hh := h.constraint (ins (pderiv i q) * f)
  rw [← he,← sub_zero (L _),← hh,←map_sub,←map_sub]
  change L (ins (ins q * (δ q i f + C a * δ q i (Y * ins (P D β u γ)) * f))) = _
  congr 2
  rw [δ_mul,δ_Y,δ_ins,δ_val,pderiv_mul,ins_der]
  simp only [pderiv_mul,ins_nonder,Y,pderiv_X_self]
  unfold q
  ring

end Kills


end ChowlaAndTwinPrimeOverFqT.Pole.Top
end
end

/- TopDLocal -/
section
/-!
# Simple poles in the graph quotient
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Top
open Finset MvPolynomial
open scoped Classical BigOperators

variable {D K : ℕ} {β u γ : Fin K → K2} {a : K2} {L : Dual D}

def relation (q : R D) : Ideal (B D) := Ideal.span {1 - Y * ins q}
abbrev Loc (q : R D) := B D ⧸ relation q
def reduce (q : R D) : B D →+* Loc q := Ideal.Quotient.mk (relation q)

lemma reduce_one (q : R D) : reduce q Y * reduce q (ins q) = 1 := by
  symm
  rw [←map_mul,←sub_eq_zero,←map_one (reduce q),←map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (by simp)

lemma Kills.same (h : Kills L a β u γ) {f f' : B D}
    (he : reduce (Q D β u) f = reduce (Q D β u) f') :
    observe L (Q D β u) f = observe L (Q D β u) f' := by
  rw [←sub_eq_zero,←map_sub] at he ⊢
  obtain ⟨g,hg⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
  rw [hg]
  let q := Q D β u
  change L (ins (ins q * ((1 - Y * ins q) * g))) = 0
  rw [mul_left_comm]
  exact h.constraint _

lemma reduce_δ (q : R D) (i : Fin D) : reduce q (δ q i (Y * ins q)) = 0 := by
  rw [δ_mul,δ_Y,δ_ins]
  have he : -(Y^2 * ins (pderiv i q)) * ins q + Y * ins (pderiv i q) =
      (Y * ins (pderiv i q)) * (1 - Y * ins q) := by ring
  rw [he,map_mul,map_sub,map_mul (reduce q) Y (ins q),reduce_one,map_one,sub_self,mul_zero]

variable (D : ℕ) (β u γ : Fin K → K2)

def invForm (j : Fin K) : B D :=
  Y * ins (∏ k ∈ univ.erase j, form D β u k)

lemma invForm_mul (j : Fin K) :
    invForm D β u j * ins (form D β u j) = Y * ins (Q D β u) := by
  rw [invForm,mul_assoc,←map_mul,prod_erase_mul _ _ (mem_univ j)]
  rfl

lemma reduce_invForm_mul (j : Fin K) :
    reduce (Q D β u) (invForm D β u j) * reduce (Q D β u) (ins (form D β u j)) = 1 := by
  rw [←map_mul,invForm_mul,map_mul,reduce_one]

lemma der_form (j : Fin K) (i : Fin D) :
    pderiv i (form D β u j) = C (β j ^ i.val) := by
  simp [form,pderiv_X,Pi.single_apply]

lemma reduce_der_invForm (j : Fin K) (i : Fin D) :
    reduce (Q D β u) (δ (Q D β u) i (invForm D β u j)) =
      -reduce (Q D β u) (C (β j ^ i.val)) * reduce (Q D β u) (invForm D β u j)^2 := by
  have h := reduce_δ (Q D β u) i
  rw [← invForm_mul D β u j,δ_mul,δ_ins,der_form,ins_C,map_add,map_mul,map_mul] at h
  let r := reduce (Q D β u)
  have he := congrArg (fun x => x * r (invForm D β u j)) (eq_neg_of_add_eq_zero_left h)
  dsimp only [r] at he
  rw [mul_assoc,mul_comm (reduce _ (ins _)),reduce_invForm_mul,mul_one] at he
  rw [he]
  ring

lemma payload :
    Y * ins (P D β u γ) = ∑ j, C (γ j) * invForm D β u j := by
  rw [P,map_sum,mul_sum]
  exact sum_congr rfl fun j _ => by rw [← C_mul',map_mul,ins_C,invForm]; ring


end ChowlaAndTwinPrimeOverFqT.Pole.Top
end
end

/- TopDMulti -/
section
/-!
# Differentiation of a product of powers of simple poles
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Top
open Finset MvPolynomial
open scoped Classical BigOperators

abbrev Orders (K : ℕ) := Fin K → ℕ

def tick {K : ℕ} (j : Fin K) : Orders K := Pi.single j 1

lemma tick_at {K : ℕ} (i j : Fin K) : tick i j = if j = i then 1 else 0 := by
  simp [tick,Pi.single_apply]

variable {K : ℕ} (D : ℕ) (β u γ : Fin K → K2)

def atoms (k : Orders K) : B D := ∏ j, invForm D β u j ^ k j

lemma atoms_add (k l : Orders K) :
    atoms D β u (k+l) = atoms D β u k * atoms D β u l := by
  simp only [atoms,Pi.add_apply,pow_add,prod_mul_distrib]

lemma atoms_tick (j : Fin K) : atoms D β u (tick j) = invForm D β u j := by
  simp [atoms,tick_at]

lemma atoms_zero : atoms D β u 0 = 1 := by simp [atoms]

lemma atoms_ones : atoms D β u 1 = ∏ j, invForm D β u j := by simp [atoms]

lemma atoms_Y (k : ℕ) :
    reduce (Q D β u) (atoms D β u (fun _ => k)) = reduce (Q D β u) Y ^ k := by
  let r := reduce (Q D β u)
  have he : (∏ j, r (invForm D β u j)) * r (ins (Q D β u)) = 1 := by
    rw [show ins (Q D β u) = ∏ j, ins (form D β u j) from map_prod _ _ _,
      map_prod, ← prod_mul_distrib]
    exact prod_eq_one fun j _ => reduce_invForm_mul D β u j
  have hy : (∏ j, r (invForm D β u j)) = r Y := by
    rw [← one_mul (r Y), ←he, mul_assoc, mul_comm (r (ins _)), reduce_one, mul_one]
  simp only [atoms,map_prod,map_pow,prod_pow]
  exact congrArg (· ^ k) hy

lemma red_power (i : Fin D) (j : Fin K) (n : ℕ) :
    let q := Q D β u
    let t := invForm D β u j
    reduce q (δ q i (t^n)) =
      -(reduce q (C ((n:K2) * (β j ^ i.val)) * t)) * reduce q (t^n) := by
  dsimp only
  cases n with
  | zero => simp
  | succ n =>
    rw [Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,map_mul,map_natCast,map_mul,
      reduce_der_invForm]
    simp only [map_mul,map_pow,map_natCast,Nat.add_sub_cancel,pow_succ]
    ring

def logPart (k : Orders K) (i : Fin D) (j : Fin K) : B D :=
  C ((k j:K2) * β j ^ i.val) * invForm D β u j

lemma red_atoms (i : Fin D) (k : Orders K) :
    let q := Q D β u
    reduce q (δ q i (atoms D β u k)) =
      -(∑ j, reduce q (logPart D β u k i j)) * reduce q (atoms D β u k) := by
  dsimp only [atoms]
  generalize (univ : Finset (Fin K)) = S
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [prod_insert hj,sum_insert hj,δ_mul,map_add,map_mul,map_mul
      (reduce _) (invForm D β u j ^ _),ih,red_power,map_mul]
    simp only [logPart,map_mul]
    ring

def addPart (i : Fin D) (j : Fin K) : B D :=
  C (γ j * β j ^ i.val) * invForm D β u j ^ 2

lemma red_phase (i : Fin D) :
    let q := Q D β u
    reduce q (δ q i (Y * ins (P D β u γ))) =
      -(∑ j, reduce q (addPart D β u γ i j)) := by
  dsimp only
  rw [payload,map_sum,map_sum,←sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [δ_mul,show δ (Q D β u) i (C (γ j)) = 0 by simp,zero_mul,zero_add,
    map_mul,reduce_der_invForm]
  simp only [addPart,map_mul,map_pow]
  ring

lemma red_total (i : Fin D) (k : Orders K) (f : R D) (a : K2) :
    let q := Q D β u
    let U := ins f * atoms D β u k
    reduce q (δ q i U + C a * δ q i (Y * ins (P D β u γ)) * U) =
      reduce q (ins (pderiv i f) * atoms D β u k -
        ∑ j, (logPart D β u k i j + C a * addPart D β u γ i j) * U) := by
  dsimp only
  rw [δ_mul,δ_ins]
  simp only [map_add,map_sub,map_mul,map_sum,red_atoms,red_phase]
  rw [← sum_mul,sum_add_distrib,←mul_sum]
  ring

end ChowlaAndTwinPrimeOverFqT.Pole.Top
end
end

/- TopDPulse -/
section
/-!
# Rational moment equations for a linear functional
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Top
open Finset MvPolynomial
open scoped Classical BigOperators

variable {K D : ℕ} (β u : Fin K → K2) (L : Dual D)

def pulse (k : Orders K) : R D →ₗ[K2] K2 where
  toFun f := observe L (Q D β u) (ins f * atoms D β u k)
  map_add' f g := by rw [map_add,add_mul,map_add]
  map_smul' c f := by rw [map_smul,smul_mul_assoc,map_smul];rfl

lemma pulse_apply (k : Orders K) (f : R D) :
    pulse β u L k f = observe L (Q D β u) (ins f * atoms D β u k) := rfl

def grad (v : Fin D → K2) : Derivation K2 (R D) (R D) :=
  ∑ i, v i • pderiv i

def evalDir (v : Fin D → K2) (t : K2) := ∑ i, v i * t ^ i.val

lemma grad_eq (v : Fin D → K2) (f : R D) :
    grad v f = ∑ i, v i • pderiv i f := by
  simp [grad]

namespace Kills
variable {β u L} {γ : Fin K → K2} {a : K2} (h : Kills L a β u γ)
include h

lemma lower (f : R D) (k : Orders K) (j : Fin K) :
    pulse β u L (k + tick j) (form D β u j * f) = pulse β u L k f := by
  rw [pulse_apply,pulse_apply]
  apply h.same
  rw [atoms_add,atoms_tick,map_mul]
  simp only [map_mul]
  have hh := reduce_invForm_mul D β u j
  rw [show ∀ x y z t : Loc (Q D β u), x * y * (z * t) = t * x * (y * z) by
    intros;ring,hh,one_mul]

lemma acc (k : Orders K) (i : Fin D) (f : R D) :
    pulse β u L k (pderiv i f) =
      ∑ j, β j ^ i.val * ((k j : K2) * pulse β u L (k + tick j) f +
        a * γ j * pulse β u L (k + tick j + tick j) f) := by
  have he := h.equation i (ins f * atoms D β u k)
  rw [h.same (red_total D β u γ i k f a),map_sub,map_sum,sub_eq_zero] at he
  rw [pulse_apply,he]
  refine sum_congr rfl fun j _ => ?_
  have hv :
      (logPart D β u k i j + C a * addPart D β u γ i j) * (ins f * atoms D β u k) =
        (β j ^ i.val) • ((k j : K2) • (ins f * atoms D β u (k + tick j)) +
          (a * γ j) • (ins f * atoms D β u (k + tick j + tick j))) := by
    simp only [logPart,addPart,atoms_add,atoms_tick,← C_mul',map_mul]
    ring
  rw [hv,map_smul,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  rfl

lemma recurrence (k : Orders K) (v : Fin D → K2) (f : R D) :
    pulse β u L k (grad v f) =
      ∑ j, evalDir v (β j) * ((k j : K2) * pulse β u L (k + tick j) f +
        a * γ j * pulse β u L (k + tick j + tick j) f) := by
  simp only [grad_eq,map_sum,map_smul,smul_eq_mul,h.acc,mul_sum,evalDir,sum_mul,mul_assoc]
  rw [sum_comm]

lemma pulse_regular (f : R D) (n : ℕ) :
    pulse β u L (fun _ => n+1) f = L (ins (Y^n * ins f)) := by
  rw [pulse_apply]
  have he : reduce (Q D β u) (ins f * atoms D β u (fun _ => n+1)) =
      reduce (Q D β u) (ins f * Y^(n+1)) := by
    rw [map_mul,map_mul,atoms_Y,map_pow]
  rw [h.same he]
  change L (ins (ins (Q D β u) * (ins f * Y^(n+1)))) = _
  rw [←sub_eq_zero,←map_sub,←map_sub]
  convert h.constraint (-(Y^n * ins f)) using 3
  rw [pow_succ]
  ring

lemma pulse_zero (hz : ∀ k : Orders K, ∀ f : R D, pulse β u L k f = 0) (w : W D) :
    L w = 0 := by
  have hu (v : B D) (n : ℕ) (f : R D) : L (ins (v * (Y^n * ins f))) = 0 := by
    induction v using MvPolynomial.induction_on generalizing n f with
    | C r =>
      rw [map_mul,ins_C,C_mul',map_smul,←h.pulse_regular,hz,smul_zero]
    | add v z hv hu => rw [add_mul,map_add,map_add,hv,hu,zero_add]
    | mul_X v i hv =>
      cases i with
      | none =>
        convert hv (n+1) f using 3
        rw [pow_succ',Y]
        ring
      | some i =>
        convert hv n (X i * f) using 3
        rw [map_mul,ins,rename_X]
        ring
  apply h.closed _ w
  exact fun v => by simpa using hu v 0 1

end Kills

end ChowlaAndTwinPrimeOverFqT.Pole.Top
end
end

/- TopDDeg -/
section
/-!
# Antiderivatives along nonzero directions with a degree bound
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Top
open Finset MvPolynomial
open scoped Classical BigOperators

variable {D : ℕ}

def deg (m : Fin D →₀ ℕ) := ∑ i, m i

lemma degree_support {f : R D} {m : Fin D →₀ ℕ} (hm : m ∈ f.support) :
    deg m ≤ f.totalDegree := by
  have h := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp)] at h
  exact h

lemma deg_succ (m : Fin D →₀ ℕ) (i : Fin D) :
    deg (m + Finsupp.single i 1) = deg m + 1 := by
  simp [deg,Finsupp.single_apply,sum_add_distrib]

lemma der_bound {n : ℕ} {f : R D} (hf : f.totalDegree ≤ n+1) (v : Fin D → K2) :
    (grad v f).totalDegree ≤ n := by
  rw [grad_eq]
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le _ _).trans ?_
  unfold totalDegree
  refine Finset.sup_le ?_
  intro m hm
  have hh : m + Finsupp.single i 1 ∈ f.support := by
    rw [mem_support_iff]
    rw [mem_support_iff,coeff_pderiv] at hm
    exact left_ne_zero_of_mul hm
  have h := (degree_support hh).trans hf
  rw [deg_succ] at h
  rw [Finsupp.sum_fintype _ _ (by simp)]
  exact Nat.le_of_succ_le_succ h

lemma diff_x (v : Fin D → K2) (i : Fin D) :
    grad v (X i) = C (v i) := by
  simp [grad_eq,pderiv_X,Pi.single_apply,smul_ite,← C_mul']

lemma grad_pow (v : Fin D → K2) (i : Fin D) (n : ℕ) (f : R D) :
    grad v (X i ^ (n+1) * f) =
      C (((n:K2)+1) * v i) * (X i ^ n * f) + X i ^ (n+1) * grad v f := by
  rw [Derivation.leibniz,Derivation.leibniz_pow,diff_x]
  simp only [smul_eq_mul,nsmul_eq_mul,Nat.add_sub_cancel,map_mul,map_add,map_one,
    map_natCast,Nat.cast_add,Nat.cast_one]
  ring

lemma anti_aux (v : Fin D → K2) (i : Fin D) (hi : v i ≠ 0) (n : ℕ)
    (f : R D) (hf : f.totalDegree ≤ n) (k : ℕ) :
    ∃ g : R D, grad v g = X i ^ k * f ∧ g.totalDegree ≤ n + k + 1 := by
  induction n generalizing f k with
  | zero =>
    rw [Nat.le_zero, totalDegree_eq_zero_iff_eq_C] at hf
    have hz : grad v f = 0 := by rw [hf]; simp
    let t : K2 := ((k:K2)+1) * v i
    have ht : t ≠ 0 := mul_ne_zero (Nat.cast_add_one_ne_zero _) hi
    refine ⟨t⁻¹ • (X i ^ (k+1) * f),?_,?_⟩
    · rw [Derivation.map_smul,grad_pow,hz,mul_zero,add_zero,C_mul',inv_smul_smul₀ ht]
    · apply (totalDegree_smul_le _ _).trans
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X_pow,hf,totalDegree_C,zero_add,add_zero]
  | succ n ih =>
    obtain ⟨g,hg,hg'⟩ := ih (grad v f) (der_bound hf v) (k+1)
    let t : K2 := ((k:K2)+1) * v i
    have ht : t ≠ 0 := mul_ne_zero (Nat.cast_add_one_ne_zero _) hi
    refine ⟨t⁻¹ • (X i ^ (k+1) * f + (-1:K2) • g),?_,?_⟩
    · rw [Derivation.map_smul,map_add,Derivation.map_smul,grad_pow,hg,neg_one_smul,add_neg_cancel_right,C_mul',
        inv_smul_smul₀ ht]
    refine (totalDegree_smul_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X_pow]
      omega
    · refine (totalDegree_smul_le _ _).trans ?_
      omega

lemma anti {v : Fin D → K2} (hv : ∃ i, v i ≠ 0) (f : R D) :
    ∃ g : R D, grad v g = f ∧ g.totalDegree ≤ f.totalDegree + 1 := by
  obtain ⟨i,hi⟩ := hv
  simpa only [pow_zero,one_mul,add_zero] using anti_aux v i hi _ f le_rfl 0

lemma decompose (T : R D →ₗ[K2] K2) (hc : T 1 = 0) (f : R D)
    (h : ∀ i g, g.totalDegree < f.totalDegree → T (X i * g) = 0) : T f = 0 := by
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff f,map_sum]
  apply sum_eq_zero
  intro m hm
  by_cases hz : m = 0
  · rw [hz,← C_apply,← mul_one (C _),C_mul',map_smul,hc,smul_zero]
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hz
  have hle : Finsupp.single i 1 ≤ m :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  let n := m - Finsupp.single i 1
  have he : Finsupp.single i 1 + n = m := add_tsub_cancel_of_le hle
  have hd := degree_support hm
  rw [←he,add_comm,deg_succ] at hd
  rw [←he,monomial_single_add,pow_one]
  apply h
  have hh := totalDegree_monomial_le n (f.coeff (Finsupp.single i 1+n))
  rw [Finsupp.sum_fintype _ _ (by simp)] at hh
  exact lt_of_le_of_lt hh hd

end ChowlaAndTwinPrimeOverFqT.Pole.Top
end
end

/- TopDGeo -/
section
/-!
# Normal and tangent directions in a Vandermonde arrangement
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Top
open Finset MvPolynomial
open scoped Classical BigOperators

open Matrix

variable {D K : ℕ} {S : Finset (Fin K)} {β u : Fin K → K2}

lemma evalDir_zero {T : Finset K2} (hT : T.card = D) (v : Fin D → K2)
    (hv : ∀ x ∈ T, evalDir v x = 0) : v = 0 := by
  let e : Fin D ≃ T := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans hT)).symm
  exact Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero
    (f:=fun i => (e i).val) (Subtype.val_injective.comp e.injective)
    (fun i => hv _ (e i).property)

def evalRows (T : Finset K2) (D : ℕ) : (Fin D → K2) →ₗ[K2] (↥T → K2) where
  toFun v i := evalDir v i.val
  map_add' v w := by funext i; simp [evalDir,add_mul,sum_add_distrib]
  map_smul' c v := by funext i; simp [evalDir,mul_sum,mul_assoc]

lemma interpolate (D : ℕ) (T : Finset K2) (hT : T.card ≤ D) (f : K2 → K2) :
    ∃ v : Fin D → K2, ∀ t ∈ T, evalDir v t = f t := by
  obtain ⟨U,hU,hu⟩ := Infinite.exists_superset_card_eq T D hT
  have hi : Function.Injective (evalRows U D) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    apply evalDir_zero hu
    intro t ht
    exact congrFun hv ⟨t,ht⟩
  have he : Module.finrank K2 (Fin D → K2) = Module.finrank K2 (↥U → K2) := by
    simp [hu]
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
    (fun t => f t.val)
  exact ⟨v,fun t ht => congrFun hv ⟨t,hU ht⟩⟩

lemma normal_dir (hS : S.card ≤ D) (hi : Set.InjOn β ↑S) (j : Fin K) (hj : j ∈ S) :
    ∃ v : Fin D → K2, evalDir v (β j) = 1 ∧
      ∀ i ∈ S, i ≠ j → evalDir v (β i) = 0 := by
  obtain ⟨v,hv⟩ := interpolate D (S.image β) (card_image_le.trans hS)
    (fun t => if t = β j then 1 else 0)
  refine ⟨v,(hv _ (mem_image_of_mem _ hj)).trans (ite_eq_left rfl), ?_⟩
  intro i hI ne
  exact (hv _ (mem_image_of_mem _ hI)).trans (ite_eq_right (fun h => ne (hi hI hj h)))

lemma tangent_dir (hS : S.card < D) (β : Fin K → K2) :
    ∃ v : Fin D → K2, (∃ i, v i ≠ 0) ∧ ∀ j ∈ S, evalDir v (β j) = 0 := by
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset (S.image β)
  have hh : (insert t (S.image β)).card ≤ D := by
    rw [card_insert_of_notMem ht]
    exact Nat.succ_le_of_lt (card_image_le.trans_lt hS)
  obtain ⟨v,hv⟩ := interpolate D _ hh (fun w => if w = t then 1 else 0)
  refine ⟨v, ?_, ?_⟩
  · by_contra! hn
    have h := hv t (mem_insert_self _ _)
    simp [evalDir,hn] at h
  · intro j hj
    rw [hv _ (mem_insert_of_mem (mem_image_of_mem _ hj))]
    exact ite_eq_right (fun h : β j = t => ht (h ▸ mem_image_of_mem β hj))

lemma full_coordinates (hS : S.card = D) (hi : Set.InjOn β ↑S)
    (T : R D →ₗ[K2] K2) (f : R D) (hf : T f = 0)
    (hh : ∀ j ∈ S, T (form D β u j * f) = 0) (i : Fin D) :
    T (X i * f) = 0 := by
  let v := fun r => T (X r * f)
  have he : v = 0 := by
    apply evalDir_zero ((card_image_iff.mpr hi).trans hS)
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    have hz := hh j hj
    rw [form,add_mul,map_add,C_mul',map_smul,hf,smul_zero,zero_add,sum_mul,map_sum] at hz
    refine Eq.trans (sum_congr rfl fun r _ => ?_) hz
    rw [mul_assoc,C_mul',map_smul,smul_eq_mul,mul_comm]
  exact congrFun he i


end ChowlaAndTwinPrimeOverFqT.Pole.Top
end
end

/- TopDOrders -/
section
/-!
# Orders of poles and two decreasing measures

Below order three the induction compares polynomial growth at infinity,
breaking ties by total pole order. At higher orders the contribution
of a passive pole is counted twice, and each order above two incurs one
additional unit. Removing a high order then pays for the appearance of a
new double pole elsewhere.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Top
open Finset MvPolynomial
open scoped Classical BigOperators

variable {K D : ℕ}

def poles (k : Orders K) := univ.filter (fun j => k j ≠ 0)
def light (k : Orders K) := ∀ i, k i ≤ 2

@[simp] lemma mem_poles {k : Orders K} {i : Fin K} : i ∈ poles k ↔ k i ≠ 0 := by
  simp [poles]

lemma peel {k : Orders K} {j : Fin K} (hj : j ∈ poles k) :
    ∃ m, k = m + tick j := by
  have hle : tick j ≤ k := by
    intro i
    rw [tick_at]
    split
    · subst i
      exact Nat.one_le_iff_ne_zero.mpr (mem_poles.mp hj)
    · exact Nat.zero_le _
  exact ⟨k-tick j,(tsub_add_cancel_of_le hle).symm⟩

lemma keep {k : Orders K} {j : Fin K} (hk : 0 < k j) :
    poles (k + tick j) = poles k := by
  ext i
  by_cases h : i = j
  · subst i
    simp [tick_at,hk.ne']
  simp [tick_at,h]

lemma add_double {k : Orders K} (hk : light k) {j : Fin K} (hj : k j = 0) :
    light (k + tick j + tick j) := by
  intro i
  by_cases h : i = j
  · subst i
    simp [tick_at,hj]
  simpa [tick_at,h] using hk i

lemma tick_light {k : Orders K} {j : Fin K} (hk : light (k+tick j)) : light k :=
  fun i => le_trans (Nat.le_add_right _ _) (hk i)

def total (k : Orders K) := ∑ i, k i

lemma total_tick (k : Orders K) (i : Fin K) : total (k + tick i) = total k + 1 := by
  simp [total,tick_at,sum_add_distrib]

lemma total_le {k : Orders K} (hk : light k) : total k ≤ 2*K :=
  (sum_le_sum (fun i (_ : i ∈ univ) => hk i)).trans_eq (by simp [mul_comm])

def height (k : Orders K) (f : R D) := 3 * (f.totalDegree + 2*K) - 2 * total k

lemma gain {k : Orders K} (hk : light k) (j : Fin K) {f g : R D}
    (hg : g.totalDegree ≤ f.totalDegree + 1) :
    height (k+tick j+tick j) g < height k f := by
  have h := total_le hk
  unfold height
  rw [total_tick,total_tick]
  by_cases hn : K = 0
  · exact (j.isLt.ne (by omega)).elim
  omega

lemma drop {k : Orders K} {j : Fin K} (hk : light (k+tick j)) {f g : R D}
    (hg : g.totalDegree < f.totalDegree) :
    height k g < height (k+tick j) f := by
  have h := total_le hk
  unfold height
  rw [total_tick] at h ⊢
  omega

def tally (γ : Fin K → K2) (i : Fin K) (n : ℕ) :=
  n + (if γ i = 0 then n else 0) + (n-2)

def cost (γ : Fin K → K2) (k : Orders K) := ∑ i, tally γ i (k i)

lemma cost_tick (γ : Fin K → K2) (k : Orders K) (i : Fin K) :
    cost γ (k + tick i) + tally γ i (k i) =
    cost γ k + tally γ i (k i+1) := by
  unfold cost
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (fun j => tally γ j (k j)) (mem_univ i)]
  have he : (∑ j ∈ univ.erase i, tally γ j ((k + tick i) j)) =
      ∑ j ∈ univ.erase i, tally γ j (k j) :=
    sum_congr rfl fun j hj => by simp [tick_at,(mem_erase.mp hj).1]
  rw [he,Pi.add_apply,tick_at,ite_eq_left rfl]
  omega

lemma cost_more (γ : Fin K → K2) (k : Orders K) (i : Fin K) :
    cost γ k < cost γ (k + tick i) := by
  have h := cost_tick γ k i
  simp only [tally] at h
  split at h <;> omega

lemma cost_fresh (γ : Fin K → K2) (k : Orders K) (j : Fin K)
    (hj : k j = 0) (hγ : γ j ≠ 0) :
    cost γ (k + tick j + tick j) = cost γ k + 2 := by
  have h := cost_tick γ k j
  have h' := cost_tick γ (k+tick j) j
  simp [tally,tick_at,hγ,hj] at h h'
  omega

lemma cost_passive (γ : Fin K → K2) (k : Orders K) (j : Fin K)
    (hj : 2 ≤ k j) (hγ : γ j = 0) :
    cost γ k + 2 < cost γ (k + tick j) := by
  have h := cost_tick γ k j
  simp [tally,hγ] at h
  omega

lemma cost_double (γ : Fin K → K2) (k : Orders K) (j : Fin K) (hj : 1 ≤ k j) :
    cost γ k + 2 < cost γ (k + tick j + tick j) := by
  have h := cost_tick γ k j
  have h' := cost_tick γ (k+tick j) j
  by_cases hγ : γ j = 0 <;> simp [tally,tick_at,hγ] at h h' <;> omega


end ChowlaAndTwinPrimeOverFqT.Pole.Top
end
end

/- TopDLow -/
section
/-!
# Reduction at low pole orders

For fewer than D poles choose a tangent direction and integrate the
numerator in that direction. Every new pole from the phase is independent
of the old ones. At D poles the Vandermonde matrix expresses all variables
in the pole coordinates, so constants suffice.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Top
open Finset MvPolynomial
open scoped Classical BigOperators

variable {D K : ℕ} {β u γ : Fin K → K2} {a : K2} {L : Dual D}

def admissible (D : ℕ) (β : Fin K → K2) (k : Orders K) : Prop :=
  Set.InjOn β ↑(poles k) ∧ (poles k).card ≤ D

def First (β u : Fin K → K2) (L : Dual D) : Prop :=
  ∀ k : Orders K, light k → (poles k).card = D → pulse β u L k 1 = 0

lemma admissible_less {k : Orders K} {j : Fin K} (h : admissible D β (k + tick j)) :
    admissible D β k := by
  have hs : poles k ⊆ poles (k+tick j) := by
    intro i hi
    apply mem_poles.mpr
    have := mem_poles.mp hi
    rw [Pi.add_apply]
    omega
  exact ⟨h.1.mono hs,(card_le_card hs).trans h.2⟩

lemma tangent_admits {k : Orders K} {v : Fin D → K2} (hs : (poles k).card < D)
    (hi : Set.InjOn β ↑(poles k)) (hv : ∀ j ∈ poles k, evalDir v (β j) = 0)
    {j : Fin K} (hj : evalDir v (β j) ≠ 0) : admissible D β (k + tick j + tick j) := by
  have he : poles (k+tick j+tick j) = insert j (poles k) := by
    ext i
    by_cases hh : i = j
    · subst i
      simp [tick_at]
    simp [tick_at,hh]
  rw [admissible,he]
  refine ⟨?_,(card_insert_le _ _).trans hs⟩
  intro x hx y hy hxy
  rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
  · rfl
  · exact (hj (hxy.symm ▸ hv y hy')).elim
  · exact (hj (hxy ▸ hv x hx')).elim
  exact hi hx' hy' hxy

namespace Kills
variable (h : Kills L a β u γ)
include h

theorem low (hc : First β u L) (k : Orders K) (f : R D)
    (hk : light k) (hm : admissible D β k) : pulse β u L k f = 0 := by
  generalize he : height k f = n
  induction n using Nat.strong_induction_on generalizing k f with
  | ind n ih =>
    rcases hm.2.eq_or_lt with hs | hs
    · apply decompose _ (hc k hk hs)
      intro i g hg
      apply full_coordinates (u:=u) hs hm.1
      · apply ih (height k g) _ k g hk hm rfl
        rw [←he]
        have ht := total_le hk
        unfold height
        omega
      intro j hj
      obtain ⟨m,rfl⟩ := peel hj
      rw [h.lower]
      exact ih _ ((drop hk hg).trans_eq he) _ _ (tick_light hk) (admissible_less hm) rfl
    obtain ⟨v,hv,hz⟩ := tangent_dir hs β
    obtain ⟨g,hg,hg'⟩ := anti hv f
    have hh := h.recurrence k v g
    rw [hg] at hh
    rw [hh]
    apply sum_eq_zero
    intro j _
    by_cases hx : evalDir v (β j) = 0
    · rw [hx,zero_mul]
    have hkj : k j = 0 := by
      by_contra hne
      exact hx (hz _ (mem_poles.mpr hne))
    have h0 := ih _ ((gain hk j hg').trans_eq he) _ _ (add_double hk hkj)
      (tangent_admits hs hm.1 hz hx) rfl
    rw [h0,hkj,Nat.cast_zero,zero_mul,mul_zero,add_zero,mul_zero]

end Kills

end ChowlaAndTwinPrimeOverFqT.Pole.Top
end
end

/- TopDHigh -/
section
/-!
# Elimination of high and dependent poles

The affine relation reduces dependent supports without differentiating.
For an independent support differentiate in a direction normal to one
chosen pole and tangent to the others. This isolates its high order and
creates only double poles outside the support.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Top
open Finset MvPolynomial
open scoped Classical BigOperators

variable {D K : ℕ} {β u γ : Fin K → K2} {a : K2} {L : Dual D}
namespace Kills
variable (h : Kills L a β u γ)
include h

lemma dependent (k : Orders K) (f : R D) (hg : Good D β u)
    (hn : ¬ admissible D β k)
    (ih : ∀ m : Orders K, cost γ m < cost γ k → ∀ g : R D, pulse β u L m g = 0) :
    pulse β u L k f = 0 := by
  obtain ⟨c,hc⟩ := hg (poles k) (by
    rw [admissible] at hn
    exact or_iff_not_imp_left.mpr fun hi => lt_of_not_ge (fun hle => hn ⟨not_not.mp hi,hle⟩))
  conv_lhs => rw [← one_mul f,←hc,sum_mul,map_sum]
  refine sum_eq_zero fun j hj => ?_
  obtain ⟨m,rfl⟩ := peel hj
  rw [smul_mul_assoc,map_smul,h.lower,ih m (cost_more γ m j),smul_zero]

lemma isolate (k : Orders K) (j : Fin K) (hj : 0 < k j) (hm : admissible D β k)
    (ih : ∀ m : Orders K, cost γ m ≤ cost γ k + 2 → ∀ g : R D, pulse β u L m g = 0)
    (f : R D) :
    (k j : K2) * pulse β u L (k + tick j) f +
      a * γ j * pulse β u L (k + tick j + tick j) f = 0 := by
  obtain ⟨v,hj',hv⟩ := normal_dir hm.2 hm.1 j (mem_poles.mpr hj.ne')
  have he := (h.recurrence k v f).symm.trans (ih k (by omega) _)
  rw [sum_eq_single j,hj',one_mul] at he
  · exact he
  · intro i _ hij
    by_cases ht : i ∈ poles k
    · rw [hv i ht hij,zero_mul]
    have hi : k i = 0 := not_not.mp (mt mem_poles.mpr ht)
    rw [hi,Nat.cast_zero,zero_mul,zero_add]
    by_cases hγ : γ i = 0
    · rw [hγ,mul_zero,zero_mul,mul_zero]
    rw [ih _ (cost_fresh γ k i hi hγ).le,mul_zero,mul_zero]
  · simp

lemma all_poles (hg : Good D β u) (hc : First β u L) (k : Orders K) (f : R D) :
    pulse β u L k f = 0 := by
  generalize he : cost γ k = n
  induction n using Nat.strong_induction_on generalizing k f with
  | ind n ih =>
    by_cases hm : admissible D β k
    · by_cases hk : light k
      · exact h.low hc k f hk hm
      unfold light at hk
      push Not at hk
      obtain ⟨j,hj⟩ := hk
      obtain ⟨m,rfl⟩ := peel (mem_poles.mpr (show k j ≠ 0 by omega))
      have hm' := admissible_less hm
      simp only [Pi.add_apply,tick_at,ite_eq_left] at hj
      by_cases hγ : γ j = 0
      · have ht := cost_passive γ m j (by omega) hγ
        have hv := h.isolate m j (by omega) hm'
          (fun z hz g => ih _ ((hz.trans_lt ht).trans_eq he) _ g rfl) f
        rw [hγ,mul_zero,zero_mul,add_zero] at hv
        exact (mul_eq_zero.mp hv).resolve_left (by exact_mod_cast (show m j ≠ 0 by omega))
      obtain ⟨l,rfl⟩ := peel (mem_poles.mpr (show m j ≠ 0 by omega))
      simp only [Pi.add_apply,tick_at,ite_eq_left] at hj
      have ht := cost_double γ l j (by omega)
      have hv := h.isolate l j (by omega) (admissible_less hm')
        (fun z hz g => ih _ ((hz.trans_lt ht).trans_eq he) _ g rfl) f
      rw [ih _ ((cost_more γ (l + tick j) j).trans_eq he) _ f rfl,mul_zero,zero_add] at hv
      exact (mul_eq_zero.mp hv).resolve_left (mul_ne_zero h.hn hγ)
    exact h.dependent k f hg hm (fun z hz g => ih _ (hz.trans_eq he) _ g rfl)

lemma annihilate (hg : Good D β u) (hc : First β u L) (f : W D) : L f = 0 :=
  h.pulse_zero (h.all_poles hg hc) f

end Kills

end ChowlaAndTwinPrimeOverFqT.Pole.Top
end
end

/- TopD -/
section
/-!
# Algebraic top degree bound

The spanning set has one element for each choice of D distinct indices
and one of two pole orders at each index. A functional killing this set
and the twisted derivatives must vanish on every polynomial by the pole
recurrence.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Top
open Finset MvPolynomial
open scoped Classical BigOperators

variable {K D : ℕ} (β u : Fin K → K2)

def pattern (S T : Finset (Fin K)) : Orders K :=
  fun j => if j ∈ S then (if j ∈ T then 2 else 1) else 0

def sample (D : ℕ) (β u : Fin K → K2) (k : Orders K) : W D :=
  ins (ins (Q D β u) * atoms D β u k)

def candidates (D : ℕ) (β u : Fin K → K2) : Finset (W D) :=
  (powersetCard D (univ : Finset (Fin K))).biUnion
    fun S => S.powerset.image (fun T => sample D β u (pattern S T))

lemma candidate_card (D : ℕ) : (candidates D β u).card ≤ 2^D * K.choose D := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ powersetCard D (univ : Finset (Fin K)), 2^D := by
      refine sum_le_sum fun S hS => card_image_le.trans ?_
      rw [card_powerset,(mem_powersetCard.mp hS).2]
    _ = _ := by
      rw [sum_const,card_powersetCard,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]

lemma sample_mem (k : Orders K) (hk : light k) (hn : (poles k).card = D) :
    sample D β u k ∈ candidates D β u := by
  let T := (poles k).filter (fun i => k i = 2)
  have he : pattern (poles k) T = k := by
    funext i
    have hi := hk i
    simp only [pattern,T,mem_filter,mem_poles]
    split_ifs <;> omega
  exact mem_biUnion.mpr ⟨poles k,mem_powersetCard.mpr ⟨subset_univ _,hn⟩,
    mem_image.mpr ⟨T,mem_powerset.mpr (filter_subset _ _),congrArg (sample D β u) he⟩⟩

def generated (a : K2) (F : W D) (s : Finset (W D)) : Submodule K2 (W D) := by
  refine {
    carrier := {f | ∃ c : W D → K2, ∃ g : V D → W D,
      f = (∑ h ∈ s, c h • h) + ∑ i, twist a F i (g i)},
    zero_mem' := ⟨0,0,by simp [twist]⟩, add_mem' := ?_, smul_mem' := ?_ }
  · rintro _ _ ⟨c,g,rfl⟩ ⟨c',g',rfl⟩
    refine ⟨c+c',g+g',?_⟩
    simp only [Pi.add_apply,twist,map_add,mul_add,add_smul,sum_add_distrib]
    abel
  · rintro t _ ⟨c,g,rfl⟩
    refine ⟨t • c,t • g,?_⟩
    simp only [Pi.smul_apply,twist,Derivation.map_smul,mul_smul_comm,smul_add,smul_sum,
      smul_assoc]

lemma generated_mem {a : K2} {F : W D} {s : Finset (W D)} {f : W D}
    (h : f ∈ s) : f ∈ generated a F s := by
  refine ⟨fun x => if x=f then 1 else 0,0,?_⟩
  simp [twist,ite_smul,h]

lemma generated_deriv (a : K2) (F : W D) (s : Finset (W D)) (j : V D) (f : W D) :
    twist a F j f ∈ generated a F s := by
  refine ⟨0,Pi.single j f,?_⟩
  rw [sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij,twist]
  simp

theorem goal : Goal := by
  intro D K β u γ a _ hg ha
  let s := candidates D β u
  let F := graph D β u γ
  refine ⟨s,candidate_card β u D,?_⟩
  intro f
  change f ∈ generated a F s
  by_contra hn
  obtain ⟨L,hL,hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hv (w) (hw : w ∈ generated a F s) : L w = 0 :=
    Submodule.mem_bot K2 |>.mp (hzero ▸ Submodule.mem_map_of_mem hw)
  have h : Kills L a β u γ := ⟨ha,fun i w => hv _ (generated_deriv a F s i w)⟩
  apply hL
  apply h.annihilate hg
  intro k hk he
  have h0 := hv _ (generated_mem (sample_mem β u k hk he))
  rw [pulse_apply,map_one,one_mul]
  exact h0

end ChowlaAndTwinPrimeOverFqT.Pole.Top
end
end

/- TopDRisingDefs -/
section
/-! Falling products for a filtered Euler operator. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open Finset
open scoped Classical

variable {M : Type} [AddCommGroup M] [Module ℂ_[2] M]

def falling (C : Module.End ℂ_[2] M) : ℕ → Module.End ℂ_[2] M
  | 0 => 1
  | m+1 => falling C m * (C - ((m+1:ℕ):ℂ_[2]) • 1)

theorem falling_comm (C : Module.End ℂ_[2] M) (m : ℕ) :
    Commute (falling C m) C := by
  induction m with
  | zero => rw [falling]; exact Commute.one_left C
  | succ m ih =>
    rw [falling]
    apply ih.mul_left
    exact (Commute.refl C).sub_left ((Commute.one_left C).smul_left _)

theorem falling_succ_pow (C : Module.End ℂ_[2] M) (m r : ℕ) :
    falling C (m+1)^r = falling C m^r * (C - ((m+1:ℕ):ℂ_[2]) • 1)^r := by
  rw [falling]
  apply Commute.mul_pow
  exact (falling_comm C m).sub_right ((Commute.one_right _).smul_right _)

def InvertRising (M : Type) [AddCommGroup M] [Module ℂ_[2] M] : Prop :=
  ∀ (B Y : Module.End ℂ_[2] M), B * (B * Y - Y * B - 1) = 0 → ∀ m r : ℕ,
    ∃ b : ℕ → ℂ_[2], (∀ j, ‖b j‖ ≤ (m:ℝ) + 1) ∧
      ∀ x : M, (falling (B*Y) m ^ r) x = 0 →
        B (Y (∑ j ∈ range (m*r+1), b j • ((j.factorial:ℂ_[2])⁻¹ • ((B^j) ((Y^j) x))))) = x

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end
