import Conjectures.ListEdgeColouring.GlynnPfaffianPrimeMinusOneComplete.Exponentials


open Finset Matrix MvPolynomial
open scoped BigOperators

namespace Glynn19
noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {I : Type} [Fintype I]


open Finsupp (single)
variable {U E R : Type} [DecidableEq E] [CommRing R]


lemma coeffLabel (s : Finset U) (l : U → E) (hl : Set.InjOn l s)
    (P : U → MvPolynomial E R) (hP : ∀ q ∈ s, ∀ e ∈ (P q).vars, e = l q)
    (μ : E →₀ ℕ) (hs : μ.support ⊆ s.image l) :
    (∏ q ∈ s, P q).coeff μ = ∏ q ∈ s, (P q).coeff (single (l q) (μ (l q))) := by
  classical
  let F (e : E) := if h : ∃ q ∈ s, l q = e then P h.choose else 1
  have hf (q : U) (hq : q ∈ s) : F (l q) = P q := by
    have he : ∃ w ∈ s, l w = l q := ⟨q,hq,rfl⟩
    simp only [F, dite_eq_left he]
    rw [hl he.choose_spec.1 hq he.choose_spec.2]
  have hp : ∀ e ∈ s.image l, ∀ y ∈ (F e).vars, id y = e := by
    intro e he
    obtain ⟨q,hq,rfl⟩ := mem_image.mp he
    rw [hf q hq]
    exact hP q hq
  have he : μ.filter (fun a => id a ∈ s.image l) = μ := by
    ext a
    rw [Finsupp.filter_apply, id_eq]
    by_cases ha : a ∈ s.image l
    · exact ite_eq_left ha
    · have hz : μ a = 0 := not_ne_iff.mp fun hne => ha (hs (Finsupp.mem_support_iff.mpr hne))
      simp [hz]
  have h := sepCoeff μ id F (s.image l) hp
  rw [he, prod_image hl, prod_image hl] at h
  have ha : (∏ q ∈ s, P q) = ∏ q ∈ s, F (l q) :=
    prod_congr rfl fun q hq => (hf q hq).symm
  rw [ha,h]
  refine prod_congr rfl ?_
  intro q hq
  rw [hf q hq]
  congr 1
  ext a
  by_cases hx : l q = a
  · subst a
    simp
  · simp [Ne.symm hx]

section Upper
variable [LinearOrder I]
def upper (I : Type) [Fintype I] [LinearOrder I] : Finset (I × I) :=
  univ.filter fun q => q.1 < q.2

@[simp] lemma memUpper (q : I × I) : q ∈ upper I ↔ q.1 < q.2 := by simp [upper]

lemma prodUpper {A : Type} [CommMonoid A] (f : I → I → A)
    (h : ∀ i, f i i = 1) :
    (∏ i, ∏ j, f i j) = ∏ q ∈ upper I, f q.1 q.2 * f q.2 q.1 := by
  classical
  let low := univ.filter fun q : I × I => ¬ q.1 < q.2
  have hu : (∏ q : I × I, f q.1 q.2) = (∏ q ∈ upper I, f q.1 q.2) *
      ∏ q ∈ low, f q.1 q.2 :=
    (prod_filter_mul_prod_filter_not _ _ _).symm
  rw [← Fintype.prod_prod_type (fun q : I × I => f q.1 q.2), hu, prod_mul_distrib]
  congr 1
  have hl : (∏ q ∈ low, f q.1 q.2) =
      (∏ q ∈ low.filter (fun q => q.2 < q.1), f q.1 q.2) := by
    symm
    refine prod_subset (filter_subset _ _) ?_
    intro q hq hn
    have hq' : ¬ q.1 < q.2 := (mem_filter.mp hq).2
    have hn' : ¬ q.2 < q.1 := fun ht => hn (mem_filter.mpr ⟨hq,ht⟩)
    rw [le_antisymm (le_of_not_gt hn') (le_of_not_gt hq'), h]
  rw [hl]
  refine prod_bij' (fun q _ => q.swap) (fun q _ => q.swap) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    exact (memUpper _).mpr (mem_filter.mp hq).2
  · intro q hq
    have hlt := (memUpper _).mp hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hlt.not_gt⟩, hlt⟩
  · intros; rfl
  · intros; rfl
  · intros; rfl
end Upper


variable [LinearOrder I]

def skew (a : I × I → R) : Matrix I I R :=
  Matrix.of fun i j => if i < j then a (i,j) else if j < i then -a (j,i) else 0

omit [Fintype I] in
lemma skewDiag (a : I × I → R) (i : I) : skew a i i = 0 := by simp [skew]
omit [Fintype I] in
lemma skewGt (a : I × I → R) {i j : I} (h : i < j) : skew a i j = a (i,j) := by
  simp [skew,h]
omit [Fintype I] in
lemma skewSwap (a : I × I → R) (i j : I) : skew a j i = -skew a i j := by
  rcases lt_trichotomy i j with h|h|h
  · simp [skew,h, h.not_gt]
  · subst j; simp [skew]
  · simp [skew,h, h.not_gt]

def eK (k : ℕ) (a b : MvPolynomial I (ZMod p)) :=
  ∑ d ∈ range p,
    if d ≤ k ∧ k-d < p then C (fac p (k-d) * fac p d) * a^(k-d) * (-b)^d else 0

def eProd (k : I × I → ℕ) (t : I → ZMod p) : MvPolynomial I (ZMod p) :=
  ∏ q ∈ upper I, eK (k q) (X q.1 * C (t q.2)) (X q.2 * C (t q.1))

omit [LinearOrder I] [Fintype I] in
lemma pairJet (k : ℕ) (a b : MvPolynomial I (ZMod p)) (e : E) :
    (jet C e a * jet C e (-b)).coeff (single e k) = eK k a b := by
  rw [mulJet, eK]
  refine sum_congr rfl fun d _ => ?_
  rw [jetCoeff]
  by_cases hd : d ≤ k
  · by_cases he : k-d < p
    · simp only [hd, he, and_self, ↓reduceIte, map_mul]
      ring
    · simp [hd,he]
  · simp [hd]

omit [DecidableEq E] in
lemma rowsFlip (l : I × I → E) (t : I → ZMod p) :
    commAlgEquiv (ZMod p) I E
      (seriesRows C (skew fun q => X (l q)) t) =
    ∏ q ∈ upper I, jet C (l q) (X q.1 * C (t q.2)) *
      jet C (l q) (-(X q.2 * C (t q.1))) := by
  unfold seriesRows
  rw [prodUpper, map_prod]
  · refine prod_congr rfl fun q hq => ?_
    have h := (memUpper q).mp hq
    rw [map_mul, skewSwap _ q.1 q.2, skewGt _ h, jetFlip,
      neg_mul, ← mul_neg, ← map_neg, jetFlip, map_neg, mul_neg]
  · intro i
    rw [skewDiag, zero_mul, jetZero]

lemma skewTarget (l : I × I → E) (hl : Set.InjOn l (upper I))
    (μ : E →₀ ℕ) (hs : μ.support ⊆ (upper I).image l)
    (k : I × I → ℕ) (hk : ∀ q ∈ upper I, μ (l q) = k q) (p : ℕ) [Fact p.Prime] :
    ((skew (fun q => X (l q) : I × I → MvPolynomial E (ZMod p))).det ^ (p-1)).coeff μ =
      ∑ t : I → ZMod p, (eProd k t).coeff (allExp I (p-1)) := by
  rw [detTransfer C, coeff_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← flipCoeff, rowsFlip, coeffLabel _ l hl]
  · unfold eProd
    congr 2
    refine prod_congr rfl fun q hq => ?_
    rw [hk q hq, pairJet]
  · intro q _ e he
    rcases mem_union.mp (vars_mul _ _ he) with h|h
    · exact jetVars _ _ _ _ h
    · exact jetVars _ _ _ _ h
  · exact hs

end
end Glynn19
