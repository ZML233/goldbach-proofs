import Conjectures.ListEdgeColouring.GlynnPfaffianPrimeMinusOneComplete.Kernel


open Finset MvPolynomial
open scoped BigOperators

namespace Glynn19
noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {I : Type} [DecidableEq I]


variable {n m : ℕ}
open Finsupp (single)


def vb (p : ℕ) [Fact p.Prime] (i j : I) (a b : ℕ) : MvPolynomial I (ZMod p) :=
  (-X i)^a * (-X j)^b * wedge p (X i) (X j)

lemma vbTerm (i j : I) (hne : i ≠ j) (a b k : ℕ) (hk : k < p-1) :
    ((-X i)^a * (-X j)^b * (C (invStep p k) * X i^(p-1-k) * X j^(k+1))).coeff
      (single i (p-1) + single j (p-1)) =
      if a = k ∧ k+b+2 = p then (-1:ZMod p)^(a+b) * invStep p k else 0 := by
  let d := single i (a+(p-1-k)) + single j (b+(k+1))
  have hm : monomial d ((-1:ZMod p)^(a+b) * invStep p k) =
      (-X i)^a * (-X j)^b * (C (invStep p k) * X i^(p-1-k) * X j^(k+1)) := by
    have he : (monomial d (1:ZMod p)) = X i^(a+(p-1-k)) * X j^(b+(k+1)) := by
      rw [X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul_monomial]
      simp [d]
    have hc (w : ZMod p) : monomial d w = C w * monomial d (1:ZMod p) := by
      rw [C_mul_monomial, mul_one]
    rw [hc, he]
    rw [map_mul, map_pow, map_neg, map_one, pow_add (-1 : MvPolynomial I (ZMod p)), neg_pow (X i : MvPolynomial I (ZMod p)), neg_pow (X j : MvPolynomial I (ZMod p)),
      pow_add (X i : MvPolynomial I (ZMod p)), pow_add (X j : MvPolynomial I (ZMod p))]
    ring
  have hd : d = single i (p-1) + single j (p-1) ↔ a = k ∧ k+b+2 = p := by
    constructor
    · intro h
      have hi := DFunLike.congr_fun h i
      have hj := DFunLike.congr_fun h j
      simp [d,hne,Ne.symm hne] at hi hj
      omega
    · rintro ⟨h,g⟩
      unfold d
      rw [show a+(p-1-k)=p-1 by omega, show b+(k+1)=p-1 by omega]
  rw [← hm, coeff_monomial]
  simp only [hd]

lemma vbCoeff (i j : I) (hne : i ≠ j) (a b : ℕ) (ha : a < p-1) (hp : Odd p) :
    (vb p i j a b).coeff (single i (p-1) + single j (p-1)) =
      if a+b+2 = p then -invStep p a else 0 := by
  rw [vb, wedge, Finset.mul_sum, coeff_sum, sum_eq_single_of_mem a (mem_range.mpr ha)]
  · rw [vbTerm i j hne a b a ha]
    by_cases he : a+b+2=p
    · have ho : Odd (a+b) := by
        obtain ⟨d,hd⟩ := hp
        exact ⟨d-1, by omega⟩
      simp [he,ho.neg_one_pow]
    · simp [he]
  · intro k hk hne'
    rw [vbTerm i j hne a b k (mem_range.mp hk)]
    simp [Ne.symm hne']


lemma vbVars (i j : I) (a b : ℕ) (w : I) (hw : w ∈ (vb p i j a b).vars) :
    w = i ∨ w = j := by
  have hv {k : I} {t : ℕ} (h : w ∈ ((X k)^t : MvPolynomial I (ZMod p)).vars) :
      w = k := by simpa using vars_pow _ _ h
  have hvn {k : I} {t : ℕ} (h : w ∈ ((-X k)^t : MvPolynomial I (ZMod p)).vars) :
      w = k := by simpa using vars_pow _ _ h
  rcases mem_union.mp (vars_mul _ _ hw) with hu|hu
  · rcases mem_union.mp (vars_mul _ _ hu) with h|h
    · exact Or.inl (hvn h)
    · exact Or.inr (hvn h)
  · obtain ⟨k,_,hk⟩ := mem_biUnion.mp (vars_sum_subset _ _ hu)
    rcases mem_union.mp (vars_mul _ _ hk) with hl|hr
    · have he := vars_mul _ _ hl
      rw [vars_C,empty_union] at he
      exact Or.inl (hv he)
    · exact Or.inr (hv hr)

def paired (b : Fin m × Fin 2 ≃ Fin n) (π : Equiv.Perm (Fin n)) :=
  ∀ u, (π (b (u,0))).val + (π (b (u,1))).val + 1 = n

def vw (p : ℕ) [Fact p.Prime] (b : Fin m × Fin 2 ≃ Fin n) :=
  ∏ u, wedge p (X (b (u,0))) (X (b (u,1)))

lemma pickPair (b : Fin m × Fin 2 ≃ Fin n) (u : Fin m) (k : ℕ) :
    (allExp (Fin n) k).filter (fun j => (b.symm j).1 = u) =
      single (b (u,0)) k + single (b (u,1)) k := by
  ext j
  obtain ⟨⟨y,t⟩,rfl⟩ := b.surjective j
  fin_cases t <;> by_cases he : y = u <;>
    simp [Finsupp.filter_apply, Finsupp.single_apply, he, eq_comm]

open scoped Classical in
lemma vandTerm (b : Fin m × Fin 2 ≃ Fin n) (hn : n = p-1) (hp : Odd p)
    (π : Equiv.Perm (Fin n)) :
    ((∏ i : Fin n, (-X i)^(π i).val) * vw p b).coeff (allExp (Fin n) n) =
      if paired b π then ∏ u, -invStep p (π (b (u,0))).val else 0 := by
  classical
  let F (u : Fin m) := vb p (b (u,0)) (b (u,1))
    (π (b (u,0))).val (π (b (u,1))).val
  have hf : ∀ u, ∀ i ∈ (F u).vars, (b.symm i).1 = u := by
    intro u i hi
    rcases vbVars _ _ _ _ i hi with rfl|rfl <;> simp
  have he : (∏ i : Fin n, (-X i)^(π i).val) * vw p b = ∏ u, F u := by
    unfold vw F vb
    rw [prod_mul_distrib, twinWeight b (fun i => (-X i : MvPolynomial (Fin n) (ZMod p))^(π i).val)]
  rw [he, splitCoeff _ (fun j => (b.symm j).1) F hf]
  have hu (u : Fin m) :
      (F u).coeff ((allExp (Fin n) n).filter (fun j => (b.symm j).1 = u)) =
      if (π (b (u,0))).val + (π (b (u,1))).val + 1 = n then
        -invStep p (π (b (u,0))).val else 0 := by
    rw [pickPair, show single (b (u,0)) n + single (b (u,1)) n =
      single (b (u,0)) (p-1) + single (b (u,1)) (p-1) by rw [← hn]]
    have ht : b (u,0) ≠ b (u,1) := by simp
    have hl : (π (b (u,0))).val < p-1 := (π _).isLt.trans_eq hn
    unfold F
    rw [vbCoeff _ _ ht _ _ hl hp]
    split_ifs <;> first | rfl | omega
  split_ifs with h
  · exact prod_congr rfl fun u _ => (hu u).trans (ite_eq_left (h u))
  · unfold paired at h
    push Not at h
    obtain ⟨u,he⟩ := h
    exact prod_eq_zero (mem_univ u) ((hu u).trans (ite_eq_right he))


lemma vandEq (p n : ℕ) :
    vand p (Fin n) =
      (Matrix.vandermonde (fun i : Fin n => (-X i : MvPolynomial (Fin n) (ZMod p)))).det := by
  rw [Matrix.det_vandermonde, vand, upper, prod_filter, Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  have e : Ioi i = univ.filter (fun j : Fin n => i < j) := by ext; simp
  rw [e, prod_filter]
  refine prod_congr rfl fun j _ => ?_
  simp [sub_eq_add_neg,add_comm]

lemma vandExpand (p n : ℕ) :
    vand p (Fin n) =
      ∑ π : Equiv.Perm (Fin n), C (((Equiv.Perm.sign π : ℤ) : ZMod p)) *
        ∏ i : Fin n, (-X i)^(π i).val := by
  rw [vandEq, Matrix.det_apply']
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ ?_
  intro π
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, map_intCast, Matrix.vandermonde_apply]
  congr 1
  exact Fintype.prod_equiv π _ _ fun x => by simp

open scoped Classical in
def admiss (b : Fin m × Fin 2 ≃ Fin n) :=
  univ.filter (paired b)

open scoped Classical in
lemma vandSum (b : Fin m × Fin 2 ≃ Fin n) (hn : n = p-1) (hp : Odd p) :
    (vand p (Fin n) * vw p b).coeff (allExp (Fin n) n) =
      ∑ π ∈ admiss b, ((Equiv.Perm.sign π : ℤ) : ZMod p) *
        ∏ u, -invStep p (π (b (u,0))).val := by
  rw [vandExpand, Finset.sum_mul, coeff_sum, admiss, sum_filter]
  refine sum_congr rfl fun π _ => ?_
  rw [mul_assoc, coeff_C_mul, vandTerm b hn hp]
  split <;> simp

end
end Glynn19
