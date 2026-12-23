import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.ATDefs
namespace D5PeelAT
open MvPolynomial Finset
variable {m : ℕ}
@[simp] theorem alpha_apply (w : Fin m → ℕ) (i : Fin m) : alpha w i=w i := rfl

abbrev Edge (m : ℕ) := Fin m × Fin m
noncomputable def listPoly (es : List (Edge m)) : MvPolynomial (Fin m) ℤ :=
    (es.map (fun e=> (X e.1 - X e.2 : MvPolynomial (Fin m) ℤ))).prod
def occ (i : Fin m) : List (Edge m) → ℕ
  | [] => 0
  | e::s => (if i=e.1 ∨ i=e.2 then 1 else 0)+occ i s

theorem list_degree_bound (es : List (Edge m)) (i : Fin m) :
    (listPoly es).degreeOf i ≤ occ i es := by
  induction es with
  | nil => simp [listPoly,occ]
  | cons p es ih =>
    have h := degreeOf_sub_le i (X p.1 : MvPolynomial (Fin m) ℤ) (X p.2)
    rw [degreeOf_X,degreeOf_X] at h
    change (((X p.1-X p.2)*listPoly es) : MvPolynomial (Fin m) ℤ).degreeOf i ≤ _
    apply (degreeOf_mul_le _ _ _).trans
    change _ ≤ (if i=p.1 ∨ i=p.2 then 1 else 0)+occ i es
    apply Nat.add_le_add _ ih
    exact h.trans (by by_cases a : i=p.1 <;> by_cases b : i=p.2 <;> simp [a,b] <;> split <;> decide)

theorem coeff_zero_of_bound (es : List (Edge m)) (w : Fin m→ℕ) (i : Fin m)
    (h : occ i es < w i) : (listPoly es).coeff (alpha w)=0 := by
  by_contra hn
  have e := (listPoly es).le_degreeOf_of_mem_support i (mem_support_iff.mpr hn)
  exact (Nat.not_le_of_gt h) (e.trans (list_degree_bound es i))

def lower (w : Fin m→ℕ) (i j : Fin m) := if j=i then w j-1 else w j
theorem alpha_lower (w : Fin m→ℕ) (i : Fin m) :
    alpha w - Finsupp.single i 1=alpha (lower w i) := by
  ext j
  by_cases h : i=j
  · subst j; simp [lower]
  · simp [lower,h,Ne.symm h,Finsupp.single_eq_of_ne]

def gated (es : List (Edge m)) (p : Edge m) (i : Fin m) (w : Fin m→ℕ)
    (f : (Fin m→ℕ)→ℤ) : ℤ :=
  if w i≠0 then
    let v:=lower w i
    if v p.1≤occ p.1 es ∧ v p.2≤occ p.2 es then f v else 0
  else 0
def walk : List (Edge m) → (Fin m→ℕ) → ℤ
  | [],w => if ∀ i,w i=0 then 1 else 0
  | p::es,w => gated es p p.1 w (walk es) - gated es p p.2 w (walk es)

theorem gated_correct (es : List (Edge m)) (p : Edge m) (i : Fin m) (w : Fin m→ℕ)
    (f : (Fin m→ℕ)→ℤ) (hc : ∀ t, (listPoly es).coeff (alpha t)=f t) :
    ((X i)*(listPoly es)).coeff (alpha w) = gated es p i w f := by
  by_cases z : w i=0
  · simp [coeff_X_mul',Finsupp.mem_support_iff,gated,z]
  by_cases a : lower w i p.1 ≤ occ p.1 es
  · by_cases b : lower w i p.2 ≤ occ p.2 es
    · simpa [coeff_X_mul',Finsupp.mem_support_iff,alpha_lower,gated,z,a,b] using hc (lower w i)
    · simpa [coeff_X_mul',Finsupp.mem_support_iff,alpha_lower,gated,z,a,b] using
        coeff_zero_of_bound es (lower w i) p.2 (Nat.lt_of_not_ge b)
  · simpa [coeff_X_mul',Finsupp.mem_support_iff,alpha_lower,gated,z,a] using
      coeff_zero_of_bound es (lower w i) p.1 (Nat.lt_of_not_ge a)

theorem walk_correct (es : List (Edge m)) (w : Fin m→ℕ) :
    (listPoly es).coeff (alpha w)=walk es w := by
  induction es generalizing w with
  | nil =>
    change (1 : MvPolynomial (Fin m) ℤ).coeff (alpha w) = _
    rw [coeff_one]
    have h : ((0 : Fin m→₀ℕ)=alpha w) ↔ ∀ i,w i=0 := by
      constructor
      · intro z i; exact (congrArg (fun f : Fin m→₀ℕ => f i) z).symm
      · intro z; ext i; exact (z i).symm
    simp only [h,walk]
  | cons p es ih =>
    change (((X p.1-X p.2)*listPoly es) : MvPolynomial (Fin m) ℤ).coeff (alpha w) = _
    rw [sub_mul,coeff_sub,gated_correct es p p.1 w _ ih,gated_correct es p p.2 w _ ih]
    rfl

theorem poly_eq_list {n : ℕ} (u v : Fin m→Fin n) (es : List (Edge m))
    (eqs : pairs u v=es.toFinset) (h : es.Nodup) : poly u v=listPoly es := by
  unfold poly listPoly
  rw [eqs,List.prod_toFinset _ h]
end D5PeelAT
