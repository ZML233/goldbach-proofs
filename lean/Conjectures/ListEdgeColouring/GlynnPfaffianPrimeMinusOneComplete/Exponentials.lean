import Conjectures.ListEdgeColouring.GlynnPfaffianPrimeMinusOneComplete.Coefficient


open Finset Matrix MvPolynomial
open scoped BigOperators

namespace Glynn19
noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {I : Type} [Fintype I] [DecidableEq I]


open Finsupp (single)
variable {U R : Type} [DecidableEq U] [CommRing R]


def fac (p n : ℕ) [Fact p.Prime] : ZMod p := (n.factorial : ZMod p)⁻¹

lemma factNZ {n : ℕ} (hn : n < p) : (n.factorial : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial]
  exact hn.not_ge

lemma facAdd {n r : ℕ} (hn : n < p) (hr : r ≤ n) :
    fac p r * fac p (n-r) = fac p n * (n.choose r : ZMod p) := by
  have he : (n.choose r : ZMod p) * r.factorial * (n-r).factorial = n.factorial := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hr]
  unfold fac
  field_simp [factNZ hn, factNZ (hr.trans_lt hn), factNZ (show n-r < p by omega)]
  linear_combination -he

def jet (f : ZMod p →+* R) (i : U) (a : R) : MvPolynomial U R :=
  ∑ d ∈ range p, C (f (fac p d)) * (X i * C a)^d

lemma jetVars [Nontrivial R] (f : ZMod p →+* R) (i u : U) (a : R) (h : u ∈ (jet f i a).vars) :
    u = i := by
  obtain ⟨d, _, hd⟩ := mem_biUnion.mp (vars_sum_subset _ _ h)
  have h' := vars_mul _ _ hd
  rw [vars_C, empty_union] at h'
  have h'' := vars_mul _ _ (vars_pow _ _ h')
  rw [vars_C, union_empty] at h''
  rw [vars_X] at h''
  exact mem_singleton.mp h''

lemma jetCoeff (f : ZMod p →+* R) (i : U) (a : R) (k : ℕ) :
    (jet f i a).coeff (single i k) = if k < p then f (fac p k) * a^k else 0 := by
  rw [jet, coeff_sum]
  have he (d : ℕ) : C (f (fac p d)) * (X i * C a)^d = monomial (single i d) (f (fac p d) * a^d) := by
    rw [mul_pow, ← map_pow, monomial_eq, Finsupp.prod_single_index (by simp), map_mul]
    ring
  simp_rw [he, coeff_monomial, (Finsupp.single_injective i).eq_iff]
  simp


omit [DecidableEq U] in
lemma mulJet (f : ZMod p →+* R) (i : U) (a : R) (k : ℕ) (P : MvPolynomial U R) :
    (P * jet f i a).coeff (single i k) =
      ∑ d ∈ range p, if d ≤ k then P.coeff (single i (k-d)) * (f (fac p d) * a^d) else 0 := by
  rw [jet, Finset.mul_sum, coeff_sum]
  refine sum_congr rfl fun d _ => ?_
  have he : C (f (fac p d)) * (X i * C a)^d = monomial (single i d) (f (fac p d) * a^d) := by
    rw [mul_pow, ← map_pow, monomial_eq, Finsupp.prod_single_index (by simp), map_mul]
    ring
  rw [he, coeff_mul_monomial']
  simp [Finsupp.single_tsub]

omit [DecidableEq U] in
lemma flipCoeff {V : Type} (P : MvPolynomial U (MvPolynomial V R))
    (a : U →₀ ℕ) (b : V →₀ ℕ) :
    ((commAlgEquiv R U V P).coeff b).coeff a = (P.coeff a).coeff b := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q h k => simp [h,k]
  | monomial m c =>
    induction c using MvPolynomial.induction_on' with
    | add P Q h k => simp [h,k]
    | monomial n r =>
      have he : commAlgEquiv R U V (monomial m (monomial n r)) = monomial n (monomial m r) :=
        AddMonoidAlgebra.commAlgEquiv_single_single (R := R) m n r
      rw [he]
      by_cases e : m = a <;> by_cases d : n = b <;> simp only [coeff_monomial, e, d, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]



lemma prodJet {J : Type} (s : Finset J) (f : ZMod p →+* R) (i : U)
    (a : J → R) (k : ℕ) (hk : k < p) :
    (∏ j ∈ s, jet f i (a j)).coeff (single i k) =
      f (fac p k) * (∑ j ∈ s, a j)^k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [fac]
    | succ k =>
      have hn : (0 : U →₀ ℕ) ≠ single i (k+1) := by
        intro h
        simpa using DFunLike.congr_fun h i
      rw [prod_empty, coeff_one, ite_eq_right hn, sum_empty, zero_pow (by omega), mul_zero]
  | @insert j s hj ih =>
    rw [prod_insert hj, mul_comm (jet _ _ _), mulJet, sum_insert hj, add_pow, Finset.mul_sum]
    rw [← sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hk)]
    have hz : ∀ d ∈ Ico (k+1) p, ¬ d ≤ k := fun d h => not_le_of_gt (mem_Ico.mp h).1
    rw [sum_eq_zero (s := Ico (k+1) p) (fun d hd => ite_eq_right (hz d hd)), add_zero]
    refine sum_congr rfl fun d hd => ?_
    have hdk : d ≤ k := Nat.le_of_lt_succ (mem_range.mp hd)
    have hf := congrArg f (facAdd hk hdk)
    simp only [map_mul, map_natCast] at hf
    rw [ite_eq_left hdk, ih _ ((Nat.sub_le _ _).trans_lt hk)]
    linear_combination (a j)^d * (∑ l ∈ s, a l)^(k-d) * hf


def allExp (I : Type) [Fintype I] (k : ℕ) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun _ => k
omit [DecidableEq I] in
@[simp] lemma allExp_apply (i : I) (k : ℕ) : allExp I k i = k := rfl

lemma indivCoeff (m : I →₀ ℕ) (a : I → MvPolynomial I R)
    (h : ∀ i u, u ∈ (a i).vars → u = i) :
    (∏ i, a i).coeff m = ∏ i, (a i).coeff (single i (m i)) := by
  rw [splitCoeff m id a h]
  refine prod_congr rfl fun i _ => ?_
  congr 1
  ext j
  by_cases e : i = j
  · subst j
    simp
  · simp [Ne.symm e]

lemma rowsCoeff [Nontrivial R] (f : ZMod p →+* R) (A : I → I → R) :
    (∏ i, ∏ j, jet f i (A i j)).coeff (allExp I (p-1)) =
      (-1:R)^Fintype.card I * ∏ i, (∑ j, A i j)^(p-1) := by
  have hp : p.Prime := Fact.out
  rw [indivCoeff]
  · have hf : f (fac p (p-1)) = -1 := by simp [fac,ZMod.wilsons_lemma]
    simp_rw [allExp_apply, prodJet _ _ _ _ _ (show p-1 < p by have := hp.pos; omega),
      hf, Finset.prod_mul_distrib, prod_const, card_univ]
  · intro i u h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp (vars_prod _ h)
    exact jetVars _ _ _ _ hj


omit [DecidableEq U] in
lemma jetFlip {V : Type} (i : U) (j : V) (t : ZMod p) :
    commAlgEquiv (ZMod p) U V (jet C i (X j * C t)) =
      jet C j (X i * C t) := by
  simp only [jet, map_sum, map_mul, map_pow, commAlgEquiv_X, commAlgEquiv_C,
    MvPolynomial.map_C, MvPolynomial.map_X]
  refine sum_congr rfl fun d _ => ?_
  ring

omit [DecidableEq U] in
lemma jetZero (f : ZMod p →+* R) (i : U) : jet f i 0 = 1 := by
  have hp := (Fact.out : p.Prime).pos
  rw [jet, sum_eq_single_of_mem 0 (mem_range.mpr hp)]
  · simp [fac]
  · intro j _ hj
    simp [zero_pow hj]


def seriesRows (f : ZMod p →+* R) (A : Matrix I I R) (t : I → ZMod p) :
    MvPolynomial I R :=
  ∏ i, ∏ j, jet f i (A i j * f (t j))

lemma detTransfer [Nontrivial R] (f : ZMod p →+* R) (A : Matrix I I R) :
    A.det ^ (p - 1) =
      ∑ t : I → ZMod p, (seriesRows f A t).coeff (allExp I (p-1)) := by
  let P : MvPolynomial (I × I) (ZMod p) →+* R :=
    eval₂Hom f (fun q => A q.1 q.2)
  have hc (c : ZMod p) : P (C c) = f c := by simp [P]
  have hx (i j : I) : P (X (i,j)) = A i j := by simp [P]
  have hm : P.mapMatrix (genericM I p) = A := by ext i j; simp [genericM,hx]
  have h := congrArg P (polySum (I := I) (p := p))
  rw [map_sum, map_mul, map_pow P (genericM I p).det, RingHom.map_det, hm, hc, map_pow, map_neg, map_one] at h
  simp only [map_prod, map_pow, lin, map_sum, map_mul, hx, hc] at h
  have hh (t : I → ZMod p) : (seriesRows f A t).coeff (allExp I (p-1)) =
      (-1:R)^Fintype.card I * ∏ i, (∑ j, A i j * f (t j))^(p-1) :=
    rowsCoeff f (fun i j => A i j * f (t j))
  simp_rw [hh]
  rw [← Finset.mul_sum, h, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

end
end Glynn19
