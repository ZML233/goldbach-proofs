import Mathlib

open Finset Matrix MvPolynomial
open scoped BigOperators

namespace Glynn19
noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {I : Type} [Fintype I] [DecidableEq I]


lemma fieldPower (x : ZMod p) :
    x ^ (p - 1) = if x = 0 then 0 else 1 := by
  have hp : p.Prime := Fact.out
  split_ifs with h
  · rw [h, zero_pow (by have := hp.two_le; omega)]
  · simpa [ZMod.card] using FiniteField.pow_card_sub_one_eq_one x h

lemma fieldSum : ∑ x : ZMod p, x ^ (p - 1) = -1 := by
  have hp : p.Prime := Fact.out
  have he (x : ZMod p) : x ^ (p - 1) = 1 - (if x = 0 then 1 else 0) := by
    rw [fieldPower]
    split <;> simp
  simp [he, Finset.sum_sub_distrib, ZMod.card]

lemma lineCancel (F : (I → ZMod p) → ZMod p) (v : I → ZMod p) (hv : v ≠ 0)
    (ha : ∀ x (c : ZMod p), F (x + c • v) = F x) : ∑ x, F x = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hc
    exact hv (funext hc)
  let G (x : I → ZMod p) := if x i = 0 then F x else 0
  have hG (x : I → ZMod p) : (∑ c : ZMod p, G (x + c • v)) = F x := by
    have he (c : ZMod p) : G (x + c • v) =
        if c = -x i / v i then F x else 0 := by
      simp only [G, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha]
      simp only [eq_div_iff hi, eq_neg_iff_add_eq_zero, add_comm (x i)]
    simp [he]
  calc
    _ = ∑ x, ∑ c : ZMod p, G (x + c • v) := by simp_rw [hG]
    _ = ∑ _ : ZMod p, ∑ x, G x := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun c _ => ?_
      exact Equiv.sum_comp (Equiv.addRight (c • v)) G
    _ = 0 := by simp [ZMod.card]

lemma kernelSum (A : Matrix I I (ZMod p)) :
    (∑ x : I → ZMod p, ∏ i, (A.mulVec x i) ^ (p - 1)) =
      (-1 : ZMod p) ^ Fintype.card I * A.det ^ (p - 1) := by
  classical
  by_cases h : A.det = 0
  · obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    rw [fieldPower A.det, ite_eq_left h, mul_zero]
    refine lineCancel (fun x => ∏ i, (A.mulVec x i) ^ (p-1)) v hv ?_
    intro x c
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, he, smul_zero, add_zero]
  · have hb : Function.Bijective A.mulVec := by
      exact Finite.injective_iff_bijective.mp (Matrix.mulVec_injective_of_det_ne_zero h)
    rw [fieldPower A.det, ite_eq_right h, mul_one]
    calc
      _ = ∑ x : I → ZMod p, ∏ i, x i ^ (p - 1) :=
        Equiv.sum_comp (Equiv.ofBijective _ hb) (fun x => ∏ i, x i ^ (p - 1))
      _ = ∏ _ : I, ∑ c : ZMod p, c ^ (p - 1) := by
        simpa using (Fintype.prod_sum (fun (_ : I) (c : ZMod p) => c ^ (p-1))).symm
      _ = _ := by simp [fieldSum]


def lin (x : I → ZMod p) (i : I) : MvPolynomial (I × I) (ZMod p) :=
  ∑ j, X (i,j) * C (x j)

def genericM (I : Type) (p : ℕ) : Matrix I I (MvPolynomial (I × I) (ZMod p)) :=
  Matrix.of fun i j => X (i,j)

lemma linDeg (q : I × I) (x : I → ZMod p) (i : I) :
    degreeOf q (lin x i) ≤ if i = q.1 then 1 else 0 := by
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le ?_)
  intro j hj
  refine (degreeOf_mul_le _ _ _).trans ?_
  simp only [degreeOf_X, degreeOf_C, add_zero]
  split_ifs with h he
  · exact le_rfl
  · exact (he (by rw [h])).elim
  all_goals omega

lemma productDeg (q : I × I) (x : I → ZMod p) :
    degreeOf q (∏ i, lin x i ^ (p-1)) ≤ p-1 := by
  refine (degreeOf_prod_le _ _ _).trans ?_
  calc
    _ ≤ ∑ i, (p-1) * (if i = q.1 then 1 else 0) := by
      refine sum_le_sum fun i _ => (degreeOf_pow_le _ _ _).trans ?_
      exact Nat.mul_le_mul_left _ (linDeg q x i)
    _ = _ := by simp [mul_ite]

lemma detDeg (q : I × I) :
    degreeOf q (genericM I p).det ≤ 1 := by
  rw [Matrix.det_apply']
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le ?_)
  intro π _
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [← map_intCast (C : ZMod p →+* MvPolynomial (I × I) (ZMod p)), degreeOf_C, zero_add]
  refine (degreeOf_prod_le _ _ _).trans ?_
  calc
    _ ≤ ∑ i, (if i = q.2 then 1 else 0 : ℕ) := by
      refine sum_le_sum fun i _ => ?_
      simp only [genericM, Matrix.of_apply, degreeOf_X]
      split_ifs with h he
      · exact le_rfl
      · exact (he (by rw [h])).elim
      all_goals omega
    _ = _ := by simp


lemma polySum :
    (∑ x : I → ZMod p, ∏ i, lin x i ^ (p-1)) =
       C ((-1 : ZMod p)^Fintype.card I) * (genericM I p).det ^ (p-1) := by
  apply sub_eq_zero.mp
  refine MvPolynomial.eq_zero_of_eval_eq_zero _ _ _ ?_ ?_
  · intro v
    let A : Matrix I I (ZMod p) := Matrix.of fun i j => v (i,j)
    have hA : (eval v).mapMatrix (genericM I p) = A := by
      ext i j
      simp [genericM,A]
    have hl (x : I → ZMod p) (i : I) : eval v (lin x i) = A.mulVec x i := by
      simp [lin, A, mulVec, dotProduct]
    rw [map_sub, sub_eq_zero, map_sum, map_mul, eval_C, map_pow, RingHom.map_det, hA]
    simpa only [map_prod, map_pow, hl] using kernelSum A
  · rw [mem_restrictDegree, ZMod.card]
    intro a ha q
    refine degreeOf_le_iff.mp ?_ a ha
    refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
    · exact (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun x _ => productDeg q x)
    · refine (degreeOf_mul_le _ _ _).trans ?_
      rw [degreeOf_C, zero_add]
      exact (degreeOf_pow_le _ _ _).trans ((Nat.mul_le_mul_left _ (detDeg q)).trans
        (le_of_eq (Nat.mul_one _)))


section Sep
variable {U J R : Type} [CommSemiring R] [DecidableEq U] [DecidableEq J]

lemma sepCoeff (m : U →₀ ℕ) (φ : U → J) (f : J → MvPolynomial U R)
    (s : Finset J) (hf : ∀ i ∈ s, ∀ a ∈ (f i).vars, φ a = i) :
    (∏ i ∈ s, f i).coeff (m.filter fun a => φ a ∈ s) =
      ∏ i ∈ s, (f i).coeff (m.filter fun a => φ a = i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : m.filter (fun a => φ a ∈ (∅ : Finset J)) = 0 := by
      ext
      simp
    rw [he, prod_empty, prod_empty]
    simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, ∀ a ∈ (f j).vars, φ a = j :=
      fun j hj => hf j (mem_insert_of_mem hj)
    rw [prod_insert hi, prod_insert hi, ← ih hs, coeff_mul]
    refine sum_eq_single (m.filter (fun a => φ a = i),m.filter (fun a => φ a ∈ s)) ?_ ?_
    · rintro ⟨b,c⟩ he hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at he
      change b + c = _ at he
      by_contra hn
      have hb : b ∈ (f i).support := mem_support_iff.mpr (left_ne_zero_of_mul hn)
      have hc : c ∈ (∏ j ∈ s, f j).support := mem_support_iff.mpr (right_ne_zero_of_mul hn)
      have hbi (a : U) (h : φ a ≠ i) : b a = 0 := by
        by_contra hba
        exact h (hf i (mem_insert_self _ _) a
          ((mem_vars_iff_mem_support a).mpr ⟨b, hb, Finsupp.mem_support_iff.mpr hba⟩))
      have hci (a : U) (h : φ a = i) : c a = 0 := by
        by_contra hca
        have hm := (mem_vars_iff_mem_support a).mpr ⟨c, hc, Finsupp.mem_support_iff.mpr hca⟩
        obtain ⟨j, hj, hv⟩ := mem_biUnion.mp (vars_prod f hm)
        exact hi ((hs j hj a hv).symm.trans h ▸ hj)
      apply hne
      have heq (a : U) := DFunLike.congr_fun he a
      apply Prod.ext
      · ext a
        have h := heq a
        by_cases e : φ a = i
        · simpa [Finsupp.filter_apply, e, hci a e] using h
        · simp [e, hbi a e]
      · ext a
        have h := heq a
        by_cases e : φ a = i
        · simp [e, hi, hci a e]
        · simpa [Finsupp.filter_apply, e, hbi a e] using h
    · intro hn
      exfalso
      apply hn
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      ext a
      by_cases h : φ a = i <;> simp [Finsupp.filter_apply, h, hi]

lemma splitCoeff [Fintype J] (m : U →₀ ℕ) (φ : U → J) (f : J → MvPolynomial U R)
    (hf : ∀ i, ∀ a ∈ (f i).vars, φ a = i) :
    (∏ i, f i).coeff m = ∏ i, (f i).coeff (m.filter fun a => φ a = i) := by
  have he : m.filter (fun a => φ a ∈ (univ : Finset J)) = m := by
    ext
    simp
  rw [← sepCoeff m φ f univ (fun i _ => hf i), he]

end Sep


lemma mnFact {U : Type} (d : U →₀ ℕ) :
    d.prod (fun _ m => m.factorial) * d.multinomial =
       (d.sum fun _ m => m).factorial := by
  rw [Finsupp.multinomial_eq]
  exact Nat.multinomial_spec d.support d

def weights (m : I × I →₀ ℕ) (i : I) (p : ℕ) : ZMod p :=
  ∏ j, ((m (i,j)).factorial : ZMod p)

lemma rowCoeff (m : I × I →₀ ℕ) (i : I) (x : I → ZMod p)
    (hr : (∑ j, m (i,j)) = p-1) :
    weights m i p * (lin x i ^ (p-1)).coeff (m.filter fun q => q.1 = i) =
      (-1 : ZMod p) * ∏ j, x j ^ m (i,j) := by
  let d := m.filter fun q => q.1 = i
  let a (q : I × I) := if q.1 = i then x q.2 else 0
  have hlin : lin x i = ∑ q, a q • (X q : MvPolynomial (I × I) (ZMod p)) := by
    rw [Fintype.sum_prod_type]
    simp [a, ite_smul, lin, MvPolynomial.smul_eq_C_mul, mul_comm]
  have hsum : d.sum (fun _ n => n) = p - 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
    simpa [d, Finsupp.filter_apply] using hr
  have hprod : d.prod (fun _ m => m.factorial) = ∏ j, (m (i,j)).factorial := by
    rw [Finsupp.prod_fintype _ _ (fun _ => rfl), Fintype.prod_prod_type, Finset.prod_comm]
    simp [d, Finsupp.filter_apply, apply_ite Nat.factorial]
  have ha : d.prod (fun q n => a q ^ n) = ∏ j, x j ^ m (i,j) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_prod_type, Finset.prod_comm]
    simp [d, a, Finsupp.filter_apply, ite_pow, pow_ite]
  have hfact : weights m i p * (d.multinomial : ZMod p) = -1 := by
    have hm := mnFact d
    rw [hprod,hsum] at hm
    have ht := congrArg (fun z : ℕ => (z : ZMod p)) hm
    simpa [weights, ZMod.wilsons_lemma] using ht
  rw [hlin, coeff_linearCombination_X_pow_of_fintype, ite_eq_left hsum, ← mul_assoc, hfact, ha]


lemma linVars (i : I) (x : I → ZMod p) (q : I × I)
    (hq : q ∈ (lin x i ^ (p-1)).vars) : q.1 = i := by
  obtain ⟨d,hd,hq'⟩ := (mem_vars_iff_mem_support q).mp (vars_pow _ _ hq)
  have hp := degreeOf_le_iff.mp (linDeg q x i) d hd
  by_contra hn
  rw [ite_eq_right (Ne.symm hn)] at hp
  exact Finsupp.mem_support_iff.mp hq' (Nat.eq_zero_of_le_zero hp)

lemma glynn (m : I × I →₀ ℕ)
    (hr : ∀ i, (∑ j, m (i,j)) = p-1)
    (hc : ∀ j, (∑ i, m (i,j)) = p-1) :
    (∏ i, weights m i p) * ((genericM I p).det ^ (p-1)).coeff m =
      (-1 : ZMod p)^Fintype.card I := by
  classical
  let s := (-1 : ZMod p)^Fintype.card I
  have hs : s ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  apply mul_left_cancel₀ hs
  rw [mul_left_comm, ← coeff_C_mul, show C s * (genericM I p).det ^ (p-1) =
      ∑ x : I → ZMod p, ∏ i, lin x i ^ (p-1) from polySum.symm,
    MvPolynomial.coeff_sum, Finset.mul_sum]
  have h (x : I → ZMod p) :
      (∏ i, weights m i p) * (∏ i, lin x i ^ (p-1)).coeff m =
        s * ∏ j, x j ^ (p-1) := by
    rw [splitCoeff m Prod.fst (fun i => lin x i ^ (p-1)) (fun i => linVars i x),
      ← Finset.prod_mul_distrib]
    simp_rw [rowCoeff m _ x (hr _)]
    rw [prod_mul_distrib, prod_const, card_univ, Finset.prod_comm]
    simp_rw [Finset.prod_pow_eq_pow_sum, hc]
    rfl
  simp_rw [h]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : I) (c : ZMod p) => c ^ (p-1))]
  simp [fieldSum, s]

end
end Glynn19
