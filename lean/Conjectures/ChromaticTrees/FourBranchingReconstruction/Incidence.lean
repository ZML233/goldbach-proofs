import Conjectures.ChromaticTrees.FourBranchingReconstruction.Badge

noncomputable section
namespace FourHub
open Polynomial
open scoped Polynomial

open TwigTree FourBoughs
variable {L M U V : Multiset ℕ} {a b c d : F} {P Q : F[X]} {g k h : ℕ}

structure Rate (P : F[X]) (v u : F) : Prop where
  val : eval (-1:F) P = v
  diff : eval (-1:F) (derivative P) = v*u

lemma Rate.mul (x : Rate P a b) (y : Rate Q c d) :
    Rate (P*Q) (a*c) (b+d) := by
  constructor
  · rw [eval_mul,x.val,y.val]
  rw [derivative_mul,eval_add,eval_mul,eval_mul,x.val,x.diff,y.val,y.diff]
  ring

lemma rate_X : Rate X (-1) (-1) := by constructor <;> simp

lemma rate_pow (n : ℕ) : Rate (X^n) ((-1)^n) (-(n:F)) := by
  induction n with
  | zero => constructor <;> simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,neg_add]
    exact ih.mul rate_X

lemma rate_packet (L : Multiset ℕ) : Rate (packet L) 1 (sumF slant L) :=
  ⟨packet_base L,by rw [packet_deriv,one_mul]⟩

lemma rate_pins (L : Multiset ℕ) : Rate (pins L) (decay u0 L) 0 := by
  rw [pinConst]
  constructor <;> simp

lemma rate_rail (h : 0 < g) : Rate (rail g) (-(1-u0^g)) (-1-slant g) := by
  constructor
  · simp [rail]; ring
  simp only [rail,map_add,derivative_X,derivative_C,add_zero,eval_one,slant]
  have n := delta_ne h
  field_simp
  ring

lemma rate_tracks (h : good L) :
    Rate (tracks L) ((-1)^L.card * decay u0 L) (-(L.card:F) - sumF slant L) := by
  induction L using Multiset.induction_on with
  | empty => constructor <;> simp [tracks,decay,sumF]
  | cons i L ih =>
    have e : tracks (i ::ₘ L) = rail i * tracks L := by simp [tracks]
    rw [e]
    convert (rate_rail (h i (by simp))).mul (ih h.tail) using 1
    · simp [decay,pow_succ]; ring
    · simp [sumF]; ring

lemma rate_badge (L : Multiset ℕ) (p : 1 ≤ U.card)
    (q : U.card+V.card = 3) (h : good V) :
    Rate (badge L U V) (decay u0 (U+V))
      (sumF slant (L+U)-(2 + sumF slant (U+V))) := by
  unfold badge
  have r := (rate_pow (U.card-1)).mul (((rate_pins U).mul (rate_tracks h)).mul (rate_packet L))
  convert r using 1
  · rw [decay_join]
    have e : (-1:F)^(U.card-1) * (-1) ^ V.card = 1 := by
      rw [← pow_add,show U.card - 1 + V.card = 2 by omega]; norm_num
    linear_combination -(decay u0 U * decay u0 V)*e
  rw [sumF_add,sumF_add]
  have e : ((U.card-1:ℕ):F) + V.card = 2 := by exact_mod_cast (show U.card-1+V.card=2 by omega)
  linear_combination e

def tally (n w : ℕ) (s : Bool) : ℕ := if s then 0 else if w=n then 1 else 0

def pick (n w : ℕ) (s : Bool) (L : Multiset ℕ) : Multiset ℕ :=
  if s then 0 else if w=n then L else 0

def badgePart (n w : ℕ) (s : Bool) (L U V : Multiset ℕ) :=
  present n w s (badge L U V)

structure Probe (U : Multiset ℕ) (P : F[X]) (j : ℕ) (L : Multiset ℕ) : Prop where
  val : eval (-1:F) P = j * decay u0 U
  diff : eval (-1:F) (derivative P) =
      decay u0 U * (sumF slant L - j*(2 + sumF slant U))
  pos : good L

lemma Probe.add {j l : ℕ} (x : Probe U P j L) (y : Probe U Q l M) :
    Probe U (P+Q) (j+l) (L+M) := by
  refine ⟨?_,?_,x.pos.join y.pos⟩
  · rw [eval_add,x.val,y.val,Nat.cast_add,add_mul]
  rw [map_add,eval_add,x.diff,y.diff,sumF_add,Nat.cast_add]
  ring

lemma probe_part (n w : ℕ) (s : Bool) (p : 1 ≤ U.card) (q : U.card+V.card = 3)
    (a : good L) (b : good U) (c : good V) :
    Probe (U+V) (badgePart n w s L U V) (tally n w s) (pick n w s (L+U)) := by
  have r := rate_badge L p q c
  have z : Probe (U+V) 0 0 0 := by constructor <;> simp [sumF,good]
  cases s
  · by_cases t : w = n
    · simpa [badgePart,present,tally,pick,t] using
        (show Probe (U+V) (badge L U V) 1 (L+U) from
          ⟨by simpa using r.val,by simpa using r.diff,a.join b⟩)
    simpa [badgePart,present,tally,pick,t] using z
  simpa [badgePart,present,tally,pick] using z

lemma Probe.eq {j l : ℕ} (x : Probe U P j L) (y : Probe U Q l M)
    (a : good U) (e : P = Q) : j = l ∧ L = M := by
  subst Q
  have ne := arms_nonzero a
  have s : j = l := by exact_mod_cast mul_right_cancel₀ ne (x.val.symm.trans y.val)
  subst l
  have b := mul_left_cancel₀ ne (x.diff.symm.trans y.diff)
  exact ⟨rfl,sum_inj slant_first x.pos y.pos (by linear_combination b)⟩

end FourHub
