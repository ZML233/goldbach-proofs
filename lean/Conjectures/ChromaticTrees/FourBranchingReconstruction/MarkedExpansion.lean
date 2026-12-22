import Conjectures.ChromaticTrees.FourBranchingReconstruction.MarkedFormula

/- The first two coefficients after cancellation of the pruning baseline.
   Recording the linear correction avoids division of polynomials. -/
noncomputable section
namespace FourHub.Marked
open Finset SimpleGraph ForestSignature TwigTree Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D U : Finset (Fin n)} {x y z : Fin n} {k l : ℕ}
variable {R : Type} [CommRing R]

open FourBoughs Polynomial
variable {d e : Data} {L M : Multiset ℕ}
variable {P Q U₁ U₂ : R[X]} {a b c f : R}

structure Around (k : ℕ) (P Q : R[X]) (a b : R) : Prop where
  base : Q.coeff 0 = 1
  expand : ∃ W : R[X], P = Q + X^k * W ∧ W.coeff 0 = a ∧ W.coeff 1 = b + a * Q.coeff 1

lemma Around.refl (k : ℕ) (q : Q.coeff 0 = 1) : Around k Q Q 0 0 :=
  ⟨q,0,by simp,by simp,by simp⟩

lemma Around.mul (h : Around k P Q a b) (i : Around k U₁ U₂ c f) (hk : 2 ≤ k) :
    Around k (P * U₁) (Q * U₂) (a+c) (b+f) := by
  obtain ⟨q,W,x,y,z⟩ := h
  obtain ⟨u,V,r,t,o⟩ := i
  have e0 : (X^k * (W*V)).coeff 0 = 0 := by
    rw [coeff_X_pow_mul',ite_eq_right (by omega)]
  have e1 : (X^k * (W*V)).coeff 1 = 0 := by
    rw [coeff_X_pow_mul',ite_eq_right (by omega)]
  refine ⟨by rw [mul_coeff_zero,q,u,one_mul],W*U₂+V*Q+X^k*(W*V),?_,?_,?_⟩
  · rw [x,r]
    ring
  · rw [coeff_add,e0,coeff_add,mul_coeff_zero,mul_coeff_zero,q,u,y,t]
    ring
  rw [coeff_add,e1,coeff_add,mul_coeff_one,mul_coeff_one,mul_coeff_one,q,u,y,z,t,o]
  ring

lemma Around.first (h : Around k P Q a b) : P.coeff k = Q.coeff k + a := by
  obtain ⟨_,W,e,u,_⟩ := h
  rw [e,coeff_add,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,u]

lemma Around.second (h : Around k P Q a b) :
    P.coeff (k+1) = Q.coeff (k+1) + (b + a * Q.coeff 1) := by
  obtain ⟨_,W,e,_,u⟩ := h
  rw [e,coeff_add,coeff_X_pow_mul',ite_eq_left (Nat.le_succ k),Nat.add_sub_cancel_left,u]

variable (s : Spin R)

def singletonWeight := s.cross * sumEnds (seed s)

lemma pruning_zero (l : ℕ) : (pruning s l).coeff 0 = 1 := by
  induction l with
  | zero => simp [pruning]
  | succ l ih => simp [pruning,dropWeight,coeff_X_pow,ih]

lemma one_coeff : (1 : R[X]).coeff 1 = 0 := by
  rw [← map_one (Polynomial.C : R →+* R[X]),coeff_C]
  simp

lemma pruning_one (l : ℕ) (h : 0 < l) : (pruning s l).coeff 1 = singletonWeight s := by
  induction l with
  | zero => omega
  | succ l ih =>
    cases l with
    | zero => simp [pruning,dropWeight,line,singletonWeight,one_coeff]
    | succ k =>
      rw [pruning,dropWeight,coeff_add,coeff_X_pow_mul',ite_eq_right (by omega),zero_add]
      exact ih (by omega)

lemma baseline_zero (L : Multiset ℕ) : (baseline s L).coeff 0 = 1 := by
  induction L using Multiset.induction_on with
  | empty => simp [baseline]
  | cons i L ih =>
    have e : baseline s (i ::ₘ L) = pruning s i * baseline s L := by simp [baseline]
    rw [e,mul_coeff_zero,pruning_zero,ih,one_mul]

lemma baseline_one (h : TwigTree.good L) :
    (baseline s L).coeff 1 = L.card * singletonWeight s := by
  induction L using Multiset.induction_on with
  | empty => simp [baseline,one_coeff]
  | cons i L ih =>
    have e : baseline s (i ::ₘ L) = pruning s i * baseline s L := by simp [baseline]
    rw [e,mul_coeff_one,pruning_zero,pruning_one s i (h _ (by simp)),
      baseline_zero,ih h.tail,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    ring

lemma small_omitted (f : Bool → R) (g : ℕ) (hk : k < l) :
    (omitted s l f g).coeff k = 0 := by
  obtain ⟨W,e⟩ := omitted_dvd s l g f
  rw [e,coeff_X_pow_mul',ite_eq_right (not_le.mpr hk)]

lemma first_omitted (f : Bool → R) (hg : 0 < l) (m : ℕ) (h : k ≤ m) :
    (omitted s m f l).coeff k = if m = k then s.cross * sumEnds f else 0 := by
  cases l with
  | zero => omega
  | succ l =>
    rw [omitted,coeff_add,small_omitted s _ _ (by omega),add_zero,
      dropWeight,mul_comm,coeff_C_mul_X_pow]
    simp [eq_comm]

lemma next_omitted (f : Bool → R) (hg : 0 < l) (m : ℕ) :
    (omitted s m f l).coeff (m+1) =
      if 1 < l then s.cross * sumEnds (advance s f) else 0 := by
  cases l with
  | zero => omega
  | succ l =>
    rw [omitted,coeff_add,dropWeight,mul_comm,coeff_C_mul_X_pow,
      ite_eq_right (by omega),zero_add]
    rcases l with _|l
    · simp [omitted]
    rw [first_omitted s _ (by omega) _ le_rfl]
    simp

def blockWeight (L : Multiset ℕ) := s.cross * sumEnds (spokes s L)
def blockNext (L : Multiset ℕ) := s.cross * sumEnds (advance s (spokes s L))
def hit (k : ℕ) (L : Multiset ℕ) :=
  if 1+L.sum = k then blockWeight s L else 0

def extension (k : ℕ) (L : Multiset ℕ) (g : ℕ) :=
  if 1+L.sum = k then
    (if 1 < g then blockNext s L else 0) -
      blockWeight s L * (L.card * singletonWeight s)
  else hit s (k+1) L

lemma terminal_expand (h : TwigTree.good L) (hg : 0 < l) (hk : k ≤ 1+L.sum) :
    Around k (direction s L l) (baseline s L) (hit s k L) (extension s k L l) := by
  have dv := (pow_dvd_pow (X:R[X]) hk).trans (omitted_dvd s _ l (spokes s L))
  obtain ⟨W,hW⟩ := dv
  refine ⟨baseline_zero s L,W,by rw [direction,hW],?_,?_⟩
  · have r := first_omitted s (spokes s L) hg (1+L.sum) hk
    rw [hW,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self] at r
    exact r
  have e : W.coeff 1 = (omitted s (1+L.sum) (spokes s L) l).coeff (k+1) := by
    rw [hW,coeff_X_pow_mul',ite_eq_left (Nat.le_succ k),Nat.add_sub_cancel_left]
  rw [e,baseline_one s h]
  by_cases z : 1+L.sum = k
  · subst k
    rw [next_omitted s _ hg]
    simp [extension,hit,blockNext]
  rw [first_omitted s _ hg _ (by omega)]
  simp [extension,hit,z,blockWeight]

end FourHub.Marked
