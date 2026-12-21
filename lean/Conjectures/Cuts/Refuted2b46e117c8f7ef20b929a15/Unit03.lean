import Conjectures.Cuts.Refuted2b46e117c8f7ef20b929a15.Unit02

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/Modification.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.AffineModification
open MvPolynomial
variable (R : Type*) [CommRing R] [IsDomain R] (v : R)

abbrev P := MvPolynomial (Fin 2) R
def rel : P R := X 0 ^ 2 * X 1 - C v
abbrev T := P R ⧸ Ideal.span {rel R v}
def π : P R →ₐ[R] T R v := Ideal.Quotient.mkₐ R _
def τ : T R v := π R v (X 0)
def V : T R v := π R v (X 1)

omit [IsDomain R] in
lemma equation : τ R v ^ 2 * V R v = algebraMap R (T R v) v := by
  have h : π R v (rel R v) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  apply sub_eq_zero.mp
  simpa only [rel,map_sub,map_mul,map_pow,τ,V,AlgHom.commutes, MvPolynomial.C_eq_algebraMap] using h

abbrev F := FractionRing R
abbrev K := RatFunc (F R)
def baseEmbedding : Polynomial R →ₐ[R] K R :=
  (IsScalarTower.toAlgHom R (Polynomial (F R)) (K R)).comp
    (Polynomial.mapAlgHom (IsScalarTower.toAlgHom R R (F R)))

lemma baseEmbedding_injective : Function.Injective (baseEmbedding R) :=
  (RatFunc.algebraMap_injective (F R)).comp
    (Polynomial.map_injective _ (IsFractionRing.injective R (F R)))

lemma baseEmbedding_X : baseEmbedding R Polynomial.X = RatFunc.X := by
  change algebraMap (Polynomial (F R)) (K R) (Polynomial.map (algebraMap R (F R)) Polynomial.X) = _
  rw [Polynomial.map_X,RatFunc.algebraMap_X]

lemma X_nonzero : (RatFunc.X : K R) ≠ 0 := RatFunc.X_ne_zero

def values : Fin 2 → K R := ![RatFunc.X, algebraMap R (K R) v / RatFunc.X^2]
def eval : P R →ₐ[R] K R := aeval (values R v)
lemma eval_rel : eval R v (rel R v) = 0 := by
  simp only [rel,eval,map_sub,map_mul,map_pow,aeval_X,aeval_C,values,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  field_simp [X_nonzero R]
  ring

def embedding : T R v →ₐ[R] K R := Ideal.Quotient.liftₐ _ (eval R v) (by
  intro r hr
  obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton.mp hr
  rw [map_mul,eval_rel,zero_mul])

@[simp] lemma embedding_π (r : P R) : embedding R v (π R v r) = eval R v r :=
  Ideal.Quotient.lift_mk _ _ _

def baseMap : Polynomial R →ₐ[R] T R v := Polynomial.aeval (τ R v)
omit [IsDomain R] in
lemma baseMap_X : baseMap R v Polynomial.X = τ R v := Polynomial.aeval_X _

lemma embedding_baseMap : (embedding R v).comp (baseMap R v) = baseEmbedding R := by
  apply Polynomial.algHom_ext
  simp only [AlgHom.comp_apply,baseMap_X,baseEmbedding_X,τ,embedding_π,eval,aeval_X]
  rfl

lemma τ_regular (hv : v ≠ 0) : IsLeftRegular (τ R v) := by
  apply Determinant.regular_quotient_of_prime (MvPolynomial.X_prime (i := 0))
  intro h
  have he := map_dvd (MvPolynomial.eval (fun _ : Fin 2 => (0 : R))) h
  simp [rel,hv] at he

omit [IsDomain R] in
lemma clears (r : T R v) : r ∈ Clearing.subalgebra (baseMap R v) Polynomial.X := by
  have ht : Clearing.subalgebra (baseMap R v) Polynomial.X = ⊤ := by
    apply Clearing.top_of_generators (π R v) (Ideal.Quotient.mkₐ_surjective R _) _ _
    intro i
    fin_cases i
    · exact ⟨0,Polynomial.X,by simp [baseMap_X,τ]⟩
    · refine ⟨2,Polynomial.C v,?_⟩
      rw [baseMap_X]
      change τ R v^2 * V R v = _
      simpa only [baseMap,Polynomial.aeval_C] using equation R v
  rw [ht]
  trivial

lemma embedding_injective (hv : v ≠ 0) : Function.Injective (embedding R v) := by
  apply Clearing.injective_of_clearing (embedding R v) (baseMap R v) Polynomial.X
  · rw [embedding_baseMap]; exact baseEmbedding_injective R
  · rw [baseMap_X]; exact τ_regular R v hv
  · exact top_unique (fun r _ => clears R v r)

lemma isDomain (hv : v ≠ 0) : IsDomain (T R v) :=
  Function.Injective.isDomain (embedding R v) (embedding_injective R v hv)

end ComplexCancellation.AffineModification

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/Quadric.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.Quadric
open MvPolynomial
abbrev Poly := MvPolynomial (Fin 4) ℂ
abbrev Base := MvPolynomial (Fin 3) ℂ
abbrev K := FractionRing Base
def relation : Poly := X 0*X 1-X 2*(X 2+1)
abbrev R := Poly ⧸ Ideal.span {relation}
def π : Poly →ₐ[ℂ] R := Ideal.Quotient.mkₐ ℂ _
def x : R := π (X 0)
def y : R := π (X 1)
def z : R := π (X 2)
def u : R := π (X 3)
def s : R := y-x*(x-u^3)
def f : R := x-s^2-u^3
def g : R := z-s*x

def baseEmbedding : Base →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ Base K
lemma baseEmbedding_injective : Function.Injective baseEmbedding := IsFractionRing.injective Base K
lemma x_field_nonzero : baseEmbedding (X 0) ≠ 0 := by
  simpa only [map_zero] using baseEmbedding_injective.ne (X_ne_zero (0 : Fin 3))
def values : Fin 4 → K := ![baseEmbedding (X 0),
  baseEmbedding (X 1)*(baseEmbedding (X 1)+1)/baseEmbedding (X 0),
  baseEmbedding (X 1),baseEmbedding (X 2)]
def eval : Poly →ₐ[ℂ] K := aeval values
lemma eval_relation : eval relation = 0 := by
  simp only [relation,eval,map_sub,map_mul,map_add,map_one,aeval_X,values,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  field_simp [x_field_nonzero]
  ring

def embedding : R →ₐ[ℂ] K := Ideal.Quotient.liftₐ _ eval (by
  intro r hr
  obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton.mp hr
  rw [map_mul,eval_relation,zero_mul])
@[simp] lemma embedding_π (r : Poly) : embedding (π r) = eval r := Ideal.Quotient.lift_mk _ _ _
lemma equation : x*y=z*(z+1) := by
  apply sub_eq_zero.mp
  have h : π relation = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  simpa only [relation,map_sub,map_mul,map_add,map_one,x,y,z] using h
lemma x_regular : IsLeftRegular x := by
  apply Determinant.regular_quotient_of_prime (MvPolynomial.X_prime (i := 0))
  intro h
  have he := map_dvd (MvPolynomial.eval (fun i : Fin 4 => if i=2 then (1:ℂ) else 0)) h
  norm_num [relation,Fin.ext_iff] at he

def baseMap : Base →ₐ[ℂ] R := aeval ![x,z,u]
lemma baseMap_X_zero : baseMap (X 0) = x := by simp [baseMap]
lemma embedding_baseMap : embedding.comp baseMap = baseEmbedding := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [baseMap,x,z,u,eval,values]
lemma clears : Clearing.subalgebra baseMap (X 0) = ⊤ := by
  apply Clearing.top_of_generators π (Ideal.Quotient.mkₐ_surjective ℂ _) _ _
  intro i
  fin_cases i
  · exact ⟨0,X 0,by simp [baseMap,x]⟩
  · refine ⟨1,X 1*(X 1+1),?_⟩
    simp only [pow_one,baseMap,map_mul,map_add,map_one,aeval_X]
    exact equation
  · exact ⟨0,X 1,by simp [baseMap,z]⟩
  · exact ⟨0,X 2,by simp [baseMap,u]⟩
lemma embedding_injective : Function.Injective embedding := by
  apply Clearing.injective_of_clearing embedding baseMap (X 0)
  · rw [embedding_baseMap]; exact baseEmbedding_injective
  · rw [baseMap_X_zero]; exact x_regular
  · exact clears
instance : IsDomain R := Function.Injective.isDomain embedding embedding_injective
lemma baseMap_injective : Function.Injective baseMap := by
  apply Function.Injective.of_comp (f := embedding)
  rw [← AlgHom.coe_comp,embedding_baseMap]
  exact baseEmbedding_injective
lemma x_ne_zero : x ≠ 0 := by
  rw [← baseMap_X_zero]
  simpa only [map_zero] using baseMap_injective.ne (X_ne_zero (0 : Fin 3))

end ComplexCancellation.Quadric

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/Primitive.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.LND
variable {k R : Type*} [Field k] [CharZero k] [CommRing R] [IsDomain R] [Algebra k R]
omit [CharZero k] [IsDomain R] in
lemma iterate_replica (D : Derivation k R R) (c : R) (hc : D c=0) (r : R) (n : ℕ) :
    ((c • D : Derivation k R R) : R → R)^[n] r=c^n*(D : R → R)^[n] r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Derivation.smul_apply,Derivation.leibniz,
      Derivation.leibniz_pow,hc]
    simp only [smul_eq_mul]
    rw [pow_succ,Function.iterate_succ_apply']
    ring

omit [CharZero k] [IsDomain R] in
lemma replica (D : Derivation k R R) (hD : LocallyNilpotent D) (c : R) (hc : D c=0) :
    LocallyNilpotent (c • D) := by
  intro r
  obtain ⟨n,hn⟩ := hD r
  exact ⟨n,by rw [iterate_replica D c hc,hn,mul_zero]⟩

/-- Remove all common powers of a regular parameter from an LND.
The termination certificate is the exact finite order of a single nonzero image. -/
lemma primitive_of_order (q : R) (hq : q ≠ 0) (w b s : R) (hs : ¬q ∣ s)
    (n : ℕ) (D : Derivation k R R) (hD : LocallyNilpotent D)
    (hDq : D q=0) (hDw : D w=0) (hb : D b=q^n*s) :
    ∃ E : Derivation k R R, LocallyNilpotent E ∧ E q=0 ∧ E w=0 ∧ ∃ r, ¬q ∣ E r := by
  induction n generalizing D with
  | zero =>
    refine ⟨D,hD,hDq,hDw,b,?_⟩
    rw [hb,pow_zero,one_mul]
    exact hs
  | succ n ih =>
    by_cases h : ∃ r, ¬q ∣ D r
    · exact ⟨D,hD,hDq,hDw,h⟩
    · push Not at h
      let f := AlgHom.id k R
      have hfac : ∀ r : R, ∃ s : R, D (f r)=q*f s := h
      let E := FactorDerivation.derivation f Function.injective_id D q hq hfac
      have he (r : R) : D r=q*E r := FactorDerivation.apply_spec f Function.injective_id D q hq hfac r
      have hE : LocallyNilpotent E := cancel_factor_locallyNilpotent f Function.injective_id D hD E hq he
      have hEq : E q=0 := (mul_eq_zero.mp (by rw [← he,hDq])).resolve_left hq
      have hEw : E w=0 := (mul_eq_zero.mp (by rw [← he,hDw])).resolve_left hq
      apply ih E hE hEq hEw
      apply mul_left_cancel₀ hq
      rw [← he,hb,pow_succ]
      ring
end ComplexCancellation.LND

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/ModificationGrading.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.AffineModification
open MvPolynomial
variable (R : Type*) [CommRing R] (v : R)
local instance instWeightedCompat {ι : Type*} {S : Type*} [CommSemiring S] (w : ι → ℤ) :
    GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule S w) :=
  MvPolynomial.weightedGradedAlgebra S w
def weight : Fin 2 → ℤ := ![-1,2]
def sourcePieces (e : ℤ) := weightedHomogeneousSubmodule R weight e
instance sourceGrading : GradedAlgebra (sourcePieces R) :=
  inferInstanceAs (GradedAlgebra (weightedHomogeneousSubmodule R weight))
lemma rel_homogeneous : rel R v ∈ sourcePieces R 0 := by
  apply IsWeightedHomogeneous.sub
  · convert ((isWeightedHomogeneous_X R weight 0).pow 2).mul
      (isWeightedHomogeneous_X R weight 1) using 1; norm_num [weight]
  · exact isWeightedHomogeneous_C _ _
lemma kernel_homogeneous : (RingHom.ker (π R v)).IsHomogeneous (sourcePieces R) := by
  change (RingHom.ker (Ideal.Quotient.mk (Ideal.span {rel R v}))).IsHomogeneous _
  rw [Ideal.mk_ker]
  apply Ideal.homogeneous_span
  intro r hr
  have he : r=rel R v := Set.mem_singleton_iff.mp hr
  subst r
  exact ⟨0,rel_homogeneous R v⟩
def pieces : ℤ → Submodule R (T R v) := QuotientGrading.pieces (sourcePieces R) (π R v)
instance grading : GradedAlgebra (pieces R v) := QuotientGrading.grading _ _
  (Ideal.Quotient.mkₐ_surjective R _) (kernel_homogeneous R v)
lemma monomial_image (d : Fin 2 →₀ ℕ) (r : R) :
    π R v (monomial d r)=τ R v^(d 0)*V R v^(d 1)*algebraMap R (T R v) r := by
  rw [monomial_eq]
  simp only [map_mul,AlgHom.commutes,MvPolynomial.C_eq_algebraMap]
  rw [Finsupp.prod_fintype]
  · simp only [Fin.prod_univ_two,map_mul,map_pow,τ,V]
    ring
  · intro i
    simp
lemma weight_eq (d : Fin 2 →₀ ℕ) :
    Finsupp.weight weight d = 2*(d 1 : ℤ)-(d 0 : ℤ) := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype]
  · simp [Fin.sum_univ_two,weight]
    ring
  · intro i
    simp
lemma monomial_reduction (i h m : ℕ) :
    τ R v^(i+2*m)*V R v^(h+m)=τ R v^i*V R v^h*algebraMap R (T R v) (v^m) := by
  rw [map_pow,← equation R v,pow_add,pow_add,pow_mul,mul_pow]
  ring
lemma piece_negative (n : ℕ) {r : T R v} (hr : r ∈ pieces R v (-(n:ℤ))) :
    ∃ s : R, r=τ R v^n*algebraMap R (T R v) s := by
  obtain ⟨p,hp,rfl⟩ := hr
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨0,by simp⟩
  | add p q hp hq ihp ihq =>
    obtain ⟨a,ha⟩ := ihp
    obtain ⟨b,hb⟩ := ihq
    exact ⟨a+b,by rw [map_add,map_add,ha,hb,mul_add]⟩
  | monomial d a hd =>
    rw [weight_eq] at hd
    have hi : d 0=n+2*d 1 := by omega
    refine ⟨v^(d 1)*a,?_⟩
    change π R v (monomial d a)=_
    rw [monomial_image,hi]
    have he := monomial_reduction R v n 0 (d 1)
    simpa only [zero_add,pow_zero,mul_one,map_mul,mul_assoc] using congrArg (fun x => x*algebraMap R (T R v) a) he
lemma piece_even (n : ℕ) {r : T R v} (hr : r ∈ pieces R v (2*(n:ℤ))) :
    ∃ s : R, r=V R v^n*algebraMap R (T R v) s := by
  obtain ⟨p,hp,rfl⟩ := hr
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨0,by simp⟩
  | add p q hp hq ihp ihq =>
    obtain ⟨a,ha⟩ := ihp
    obtain ⟨b,hb⟩ := ihq
    exact ⟨a+b,by rw [map_add,map_add,ha,hb,mul_add]⟩
  | monomial d a hd =>
    rw [weight_eq] at hd
    have hi : d 0=2*(d 1-n) := by omega
    have hh : d 1=n+(d 1-n) := by omega
    refine ⟨v^(d 1-n)*a,?_⟩
    change π R v (monomial d a)=_
    rw [monomial_image,hi]
    conv_lhs => arg 1; arg 2; rw [hh]
    have he := monomial_reduction R v 0 n (d 1-n)
    simpa only [zero_add,pow_zero,one_mul,map_mul,mul_assoc] using congrArg (fun x => x*algebraMap R (T R v) a) he
lemma piece_odd (n : ℕ) {r : T R v} (hr : r ∈ pieces R v (2*(n:ℤ)+1)) :
    ∃ s : R, r=τ R v*V R v^(n+1)*algebraMap R (T R v) s := by
  obtain ⟨p,hp,rfl⟩ := hr
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨0,by simp⟩
  | add p q hp hq ihp ihq =>
    obtain ⟨a,ha⟩ := ihp
    obtain ⟨b,hb⟩ := ihq
    exact ⟨a+b,by rw [map_add,map_add,ha,hb,mul_add]⟩
  | monomial d a hd =>
    rw [weight_eq] at hd
    have hi : d 0=1+2*(d 1-(n+1)) := by omega
    have hh : d 1=(n+1)+(d 1-(n+1)) := by omega
    refine ⟨v^(d 1-(n+1))*a,?_⟩
    change π R v (monomial d a)=_
    rw [monomial_image,hi]
    conv_lhs => arg 1; arg 2; rw [hh]
    have he := monomial_reduction R v 1 (n+1) (d 1-(n+1))
    simpa only [pow_one,map_mul,mul_assoc] using congrArg (fun x => x*algebraMap R (T R v) a) he
lemma degree_cases (e : ℤ) :
    (∃ n : ℕ, e=-(n+1:ℤ)) ∨ (∃ n : ℕ, e=2*(n:ℤ)) ∨ (∃ n : ℕ, e=2*(n:ℤ)+1) := by
  by_cases hn : e < 0
  · exact Or.inl ⟨(-e-1).toNat,by omega⟩
  · by_cases hm : e % 2=0
    · exact Or.inr (Or.inl ⟨(e/2).toNat,by omega⟩)
    · exact Or.inr (Or.inr ⟨(e/2).toNat,by omega⟩)
lemma piece_monomial (e : ℤ) : ∃ i h : ℕ, ∀ r ∈ pieces R v e,
    ∃ s : R, r=τ R v^i*V R v^h*algebraMap R (T R v) s := by
  rcases degree_cases e with ⟨n,rfl⟩ | ⟨n,rfl⟩ | ⟨n,rfl⟩
  · refine ⟨n+1,0,?_⟩
    intro r hr
    have hr' : r ∈ pieces R v (-((n+1:ℕ):ℤ)) := by simpa using hr
    simpa using piece_negative R v (n+1) hr'
  · refine ⟨0,n,?_⟩
    intro r hr
    simpa using piece_even R v n hr
  · refine ⟨1,n+1,?_⟩
    intro r hr
    simpa using piece_odd R v n hr
lemma V_dvd_of_positive {r : T R v} {e : ℤ} (he : 0 < e) (hr : r ∈ pieces R v e) :
    V R v ∣ r := by
  rcases degree_cases e with ⟨n,hen⟩ | ⟨n,hen⟩ | ⟨n,hen⟩
  · omega
  · rw [hen] at hr
    have hn : 1 ≤ n := by omega
    obtain ⟨s,rfl⟩ := piece_even R v n hr
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : n ≠ 0)) _
  · rw [hen] at hr
    obtain ⟨s,rfl⟩ := piece_odd R v n hr
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : n+1 ≠ 0)) _) _
lemma degree_even_of_not_τ_dvd {r : T R v} {e : ℤ} (hr : r ∈ pieces R v e)
    (h : ¬τ R v ∣ r) : ∃ n : ℕ, e=2*(n:ℤ) := by
  rcases degree_cases e with ⟨n,hen⟩ | he | ⟨n,hen⟩
  · exfalso
    apply h
    rw [hen] at hr
    have hr' : r ∈ pieces R v (-((n+1:ℕ):ℤ)) := by simpa using hr
    obtain ⟨s,rfl⟩ := piece_negative R v (n+1) hr'
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : n+1 ≠ 0)) _
  · exact he
  · exfalso
    apply h
    rw [hen] at hr
    obtain ⟨s,rfl⟩ := piece_odd R v n hr
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
lemma coefficient_mem (r : R) : algebraMap R (T R v) r ∈ pieces R v 0 :=
  ⟨C r,isWeightedHomogeneous_C _ _,(π R v).commutes r⟩
lemma τ_mem : τ R v ∈ pieces R v (-1) := ⟨X 0,isWeightedHomogeneous_X R weight 0,rfl⟩
lemma V_mem : V R v ∈ pieces R v 2 := ⟨X 1,isWeightedHomogeneous_X R weight 1,rfl⟩
end ComplexCancellation.AffineModification

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/Degeneration.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.Degeneration
open MvPolynomial
abbrev P := MvPolynomial (Fin 5) ℂ
def xp : P := X 1^2+X 2^3+X 0^2*X 3
def yp : P := X 1+xp*(xp-X 2^3)
def zp : P := X 1*xp+X 0^2*X 4
def relation : P := xp^2*X 3-(1+2*X 1*xp)*X 4-X 0^2*X 4^2
lemma identity : xp*yp-zp*(zp+1)=X 0^2*relation := by
  simp only [yp,zp,relation,xp]
  ring
abbrev G := P ⧸ Ideal.span {relation}
def π : P →ₐ[ℂ] G := Ideal.Quotient.mkₐ ℂ _
def p : G := π (X 0)
def s : G := π (X 1)
def u : G := π (X 2)
def F : G := π (X 3)
def J : G := π (X 4)
def x : G := π xp
def y : G := π yp
def z : G := π zp
lemma relation_zero : π relation = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
lemma equation : x*y=z*(z+1) := by
  apply sub_eq_zero.mp
  have h := congrArg π identity
  simpa only [map_sub,map_mul,map_add,map_one,map_pow,relation_zero,mul_zero,x,y,z] using h

def coeffEval : Quadric.Poly →ₐ[ℂ] G := aeval ![x,y,z,u]
lemma coeffEval_relation : coeffEval Quadric.relation = 0 := by
  simpa [coeffEval,Quadric.relation,Matrix.cons_val] using sub_eq_zero.mpr equation
def coefficientMap : Quadric.R →ₐ[ℂ] G := Ideal.Quotient.liftₐ _ coeffEval (by
  intro r hr
  obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hr
  rw [map_mul,coeffEval_relation,zero_mul])
@[simp] lemma coefficientMap_π (r : Quadric.Poly) : coefficientMap (Quadric.π r) = coeffEval r :=
  Ideal.Quotient.lift_mk _ _ _
@[simp] lemma coefficientMap_x : coefficientMap Quadric.x=x := by simp [Quadric.x,coeffEval]
@[simp] lemma coefficientMap_y : coefficientMap Quadric.y=y := by simp [Quadric.y,coeffEval]
@[simp] lemma coefficientMap_z : coefficientMap Quadric.z=z := by simp [Quadric.z,coeffEval,Matrix.cons_val]
@[simp] lemma coefficientMap_u : coefficientMap Quadric.u=u := by simp [Quadric.u,coeffEval,Matrix.cons_val]
@[simp] lemma coefficientMap_s : coefficientMap Quadric.s=s := by
  simp only [Quadric.s,map_sub,map_mul,map_pow,coefficientMap_x,coefficientMap_y,coefficientMap_u]
  simp only [x,y,s,u,yp,map_add,map_mul,map_sub,map_pow]
  ring
lemma coefficientMap_f : coefficientMap Quadric.f=p^2*F := by
  simp only [Quadric.f,map_sub,map_pow,coefficientMap_x,coefficientMap_s,coefficientMap_u]
  simp only [x,xp,map_add,map_mul,map_pow,s,u,p,F]
  ring
lemma coefficientMap_g : coefficientMap Quadric.g=p^2*J := by
  simp only [Quadric.g,map_sub,map_mul,coefficientMap_z,coefficientMap_s,coefficientMap_x]
  simp only [z,zp,map_add,map_mul,map_pow,s,p,J,x]
  ring

abbrev K₀ := FractionRing Quadric.R
abbrev K := RatFunc K₀
def ι : Quadric.R →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ Quadric.R K
lemma ι_injective : Function.Injective ι :=
  (RatFunc.C_injective).comp (IsFractionRing.injective Quadric.R K₀)
lemma τ_ne_zero : (RatFunc.X : K) ≠ 0 := RatFunc.X_ne_zero
def values : Fin 5 → K := ![RatFunc.X,ι Quadric.s,ι Quadric.u,
  ι Quadric.f/RatFunc.X^2,ι Quadric.g/RatFunc.X^2]
def eval : P →ₐ[ℂ] K := aeval values
lemma eval_xp : eval xp=ι Quadric.x := by
  simp only [xp,eval,map_add,map_mul,map_pow,aeval_X,values,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  field_simp [τ_ne_zero]
  simp only [Quadric.f,map_sub,map_pow]
  ring
lemma eval_yp : eval yp=ι Quadric.y := by
  simp only [yp,map_add,map_mul,map_sub,map_pow,eval_xp]
  simp only [eval,aeval_X,values,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  simp only [Quadric.s,map_sub,map_mul,map_pow]
  ring
lemma eval_zp : eval zp=ι Quadric.z := by
  simp only [zp,map_add,map_mul,map_pow,eval_xp]
  simp only [eval,aeval_X,values,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  field_simp [τ_ne_zero]
  simp only [Quadric.g,map_sub,map_mul]
  ring
lemma eval_relation : eval relation=0 := by
  have h := congrArg eval identity
  simp only [map_sub,map_mul,map_add,map_one,map_pow,eval_xp,eval_yp,eval_zp] at h
  have he : ι Quadric.x*ι Quadric.y-ι Quadric.z*(ι Quadric.z+1)=0 := by
    simpa only [map_mul,map_add,map_one] using congrArg ι Quadric.equation |> sub_eq_zero.mpr
  rw [he] at h
  have hp : eval (X 0) ≠ 0 := by simpa [eval,values] using τ_ne_zero
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 2 hp)

def embedding : G →ₐ[ℂ] K := Ideal.Quotient.liftₐ _ eval (by
  intro r hr
  obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hr
  rw [map_mul,eval_relation,zero_mul])
@[simp] lemma embedding_π (r : P) : embedding (π r)=eval r := Ideal.Quotient.lift_mk _ _ _
lemma embedding_coefficientMap : embedding.comp coefficientMap=ι := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change embedding (coefficientMap Quadric.x)=ι Quadric.x
    rw [coefficientMap_x,x,embedding_π,eval_xp]
  · change embedding (coefficientMap Quadric.y)=ι Quadric.y
    rw [coefficientMap_y,y,embedding_π,eval_yp]
  · change embedding (coefficientMap Quadric.z)=ι Quadric.z
    rw [coefficientMap_z,z,embedding_π,eval_zp]
  · change embedding (coefficientMap Quadric.u)=ι Quadric.u
    rw [coefficientMap_u,u,embedding_π]
    simp [eval,values,Matrix.cons_val]
lemma coefficientMap_injective : Function.Injective coefficientMap := by
  apply Function.Injective.of_comp (f := embedding)
  rw [← AlgHom.coe_comp,embedding_coefficientMap]
  exact ι_injective
lemma p_regular : IsLeftRegular p := by
  apply Determinant.regular_quotient_of_prime (MvPolynomial.X_prime (i := 0))
  intro h
  have he := map_dvd (MvPolynomial.eval (fun i : Fin 5 => if i=4 then (1:ℂ) else 0)) h
  norm_num [relation,xp,Fin.ext_iff] at he

def baseMap : Polynomial Quadric.R →ₐ[ℂ] G :=
  Polynomial.eval₂AlgHom coefficientMap p (fun _ => Commute.all _ _)
lemma baseMap_X : baseMap Polynomial.X=p := by simp [baseMap]
lemma baseMap_C (r : Quadric.R) : baseMap (Polynomial.C r)=coefficientMap r := by simp [baseMap]
def baseEmbedding : Polynomial Quadric.R →ₐ[ℂ] K :=
  (IsScalarTower.toAlgHom ℂ (Polynomial K₀) K).comp
    (Polynomial.mapAlgHom (IsScalarTower.toAlgHom ℂ Quadric.R K₀))
lemma baseEmbedding_injective : Function.Injective baseEmbedding :=
  (RatFunc.algebraMap_injective K₀).comp
    (Polynomial.map_injective _ (IsFractionRing.injective Quadric.R K₀))
lemma embedding_baseMap : embedding.comp baseMap=baseEmbedding := by
  apply Polynomial.algHom_ext'
  · ext r
    change embedding (baseMap (Polynomial.C r))=baseEmbedding (Polynomial.C r)
    rw [baseMap_C]
    have h := DFunLike.congr_fun embedding_coefficientMap r
    simpa [baseEmbedding,ι,IsScalarTower.algebraMap_apply Quadric.R K₀ K,
      RatFunc.algebraMap_eq_C] using h
  · change embedding (baseMap Polynomial.X)=baseEmbedding Polynomial.X
    rw [baseMap_X]
    change eval (X 0)=algebraMap (Polynomial K₀) K (Polynomial.map (algebraMap Quadric.R K₀) Polynomial.X)
    rw [Polynomial.map_X,RatFunc.algebraMap_X]
    simp [eval,values]
lemma clears : Clearing.subalgebra (S := Polynomial Quadric.R) baseMap Polynomial.X=⊤ := by
  apply Clearing.top_of_generators π (Ideal.Quotient.mkₐ_surjective ℂ _) _ _
  intro i
  fin_cases i
  · exact ⟨0,Polynomial.X,by simp [baseMap_X,p]⟩
  · exact ⟨0,Polynomial.C Quadric.s,by simp [baseMap_C,s]⟩
  · exact ⟨0,Polynomial.C Quadric.u,by simp [baseMap_C,u]⟩
  · exact ⟨2,Polynomial.C Quadric.f,by rw [baseMap_X,baseMap_C,coefficientMap_f]; rfl⟩
  · exact ⟨2,Polynomial.C Quadric.g,by rw [baseMap_X,baseMap_C,coefficientMap_g]; rfl⟩
lemma embedding_injective : Function.Injective embedding := by
  apply Clearing.injective_of_clearing (S := Polynomial Quadric.R) embedding baseMap Polynomial.X
  · rw [embedding_baseMap]; exact baseEmbedding_injective
  · rw [baseMap_X]; exact p_regular
  · exact clears
instance : IsDomain G := Function.Injective.isDomain embedding embedding_injective

end ComplexCancellation.Degeneration

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/Extraction.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.AffineModification
open MvPolynomial
variable {k R : Type*} [Field k] [CharZero k] [CommRing R] [IsDomain R] [Algebra k R]
variable (v : R) (hv : v ≠ 0)
lemma coefficient_injective : Function.Injective (algebraMap R (T R v)) := by
  apply Function.Injective.of_comp (f := embedding R v)
  intro r s he
  change embedding R v (algebraMap R (T R v) r)=embedding R v (algebraMap R (T R v) s) at he
  rw [AlgHom.commutes,AlgHom.commutes] at he
  exact ((RatFunc.C_injective).comp (IsFractionRing.injective R (F R))) he
lemma τ_nonzero : τ R v ≠ 0 := by
  intro h
  have he := congrArg (embedding R v) h
  have he' : (RatFunc.X : K R)=0 := by
    simpa [τ,eval,values] using he
  exact RatFunc.X_ne_zero he'
include hv in
lemma V_nonzero : V R v ≠ 0 := by
  intro h
  have he := equation R v
  rw [h,mul_zero] at he
  exact hv ((coefficient_injective v) (he.symm.trans (map_zero _).symm))

def coefficientHom : R →ₐ[k] T R v := IsScalarTower.toAlgHom k R (T R v)
omit [CharZero k] in
lemma coefficientHom_injective : Function.Injective (coefficientHom (k := k) v) :=
  coefficient_injective v

def eulerPoly (H : Derivation k R R) : Derivation k (P R) (P R) :=
  PolynomialDerivation.mv H ![0,2*X 1]
omit [CharZero k] [IsDomain R] in
lemma eulerPoly_relation (H : Derivation k R R) (hH : H v=2*v) :
    eulerPoly H (rel R v)=2*rel R v := by
  simp only [rel,eulerPoly,map_sub,Derivation.leibniz,Derivation.leibniz_pow,
    PolynomialDerivation.mv_X,PolynomialDerivation.mv_C,hH,map_mul,map_ofNat,
    Matrix.cons_val_zero,Matrix.cons_val_one,smul_eq_mul]
  ring

def euler (H : Derivation k R R) (hH : H v=2*v) : Derivation k (T R v) (T R v) :=
  QuotientDerivation.derivation _ (eulerPoly H)
    (QuotientDerivation.span_singleton_stable _ (by
      rw [eulerPoly_relation v H hH]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
omit [CharZero k] [IsDomain R] in
@[simp] lemma euler_π (H : Derivation k R R) (hH : H v=2*v) (p : P R) :
    euler v H hH (π R v p)=π R v (eulerPoly H p) := rfl
omit [CharZero k] [IsDomain R] in
@[simp] lemma euler_coefficient (H : Derivation k R R) (hH : H v=2*v) (r : R) :
    euler v H hH (coefficientHom (k := k) v r)=coefficientHom (k := k) v (H r) := by
  change euler v H hH (π R v (C r))=π R v (C (H r))
  rw [euler_π]
  simp [eulerPoly]
omit [CharZero k] [IsDomain R] in
@[simp] lemma euler_τ (H : Derivation k R R) (hH : H v=2*v) : euler v H hH (τ R v)=0 := by
  simp [τ,eulerPoly]
omit [CharZero k] [IsDomain R] in
@[simp] lemma euler_V (H : Derivation k R R) (hH : H v=2*v) : euler v H hH (V R v)=2*V R v := by
  simp only [V,euler_π,eulerPoly,PolynomialDerivation.mv_X,Matrix.cons_val_one,Matrix.cons_val_zero,map_mul,map_ofNat]
omit [CharZero k] [IsDomain R] in
lemma euler_monomial (H : Derivation k R R) (hH : H v=2*v) (i h : ℕ) :
    euler v H hH (τ R v^i*V R v^h)=(2*h:ℕ)*(τ R v^i*V R v^h) := by
  simp only [Derivation.leibniz,Derivation.leibniz_pow,euler_τ,euler_V,
    smul_eq_mul,mul_zero,add_zero,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  by_cases hh : h=0
  · subst h; simp
  · have he : V R v^(h-1)*V R v=V R v^h := by rw [← pow_succ]; congr 1; omega
    calc
      _ = (2*(h : T R v))*(τ R v^i*(V R v^(h-1)*V R v)) := by ring
      _ = _ := by rw [he]

omit [CharZero k] [IsDomain R] in
lemma derivation_zero_of_generators (D : Derivation k (T R v) (T R v))
    (hc : ∀ r, D (coefficientHom (k := k) v r)=0)
    (hτ : D (τ R v)=0) (hV : D (V R v)=0) : D=0 := by
  apply Derivation.ext
  intro r
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mkₐ_surjective R (Ideal.span {rel R v}) r
  change D (π R v r)=0
  induction r using MvPolynomial.induction_on with
  | C r => exact hc r
  | add r s hr hs => simp only [map_add,hr,hs,add_zero]
  | mul_X r i hr =>
    have hi : D (π R v (X i))=0 := by
      fin_cases i
      · exact hτ
      · exact hV
    simp only [map_mul,Derivation.leibniz,hr,hi,smul_zero,add_zero]
end ComplexCancellation.AffineModification

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/Bundle.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.Bundle
open MvPolynomial
open Determinant

def quadricEval : Quadric.Poly →ₐ[ℂ] T := aeval ![a*b,d*c,d*b,Determinant.u]
lemma quadricEval_relation : quadricEval Quadric.relation=0 := by
  simp only [Quadric.relation,quadricEval,aeval_X,map_sub,map_mul,map_add,map_one,
    Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one]
  linear_combination b*d*determinant
def inclusion : Quadric.R →ₐ[ℂ] T := Ideal.Quotient.liftₐ _ quadricEval (by
  intro r hr
  obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hr
  rw [map_mul,quadricEval_relation,zero_mul])
@[simp] lemma inclusion_π (r : Quadric.Poly) : inclusion (Quadric.π r)=quadricEval r :=
  Ideal.Quotient.lift_mk _ _ _
@[simp] lemma inclusion_x : inclusion Quadric.x=a*b := by simp [Quadric.x,quadricEval]
@[simp] lemma inclusion_y : inclusion Quadric.y=d*c := by simp [Quadric.y,quadricEval]
@[simp] lemma inclusion_z : inclusion Quadric.z=d*b := by simp [Quadric.z,quadricEval,Matrix.cons_val]
@[simp] lemma inclusion_u : inclusion Quadric.u=Determinant.u := by simp [Quadric.u,quadricEval,Matrix.cons_val]

abbrev K := FractionRing Quadric.R
def ι : Quadric.R →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ Quadric.R K
lemma ι_injective : Function.Injective ι := IsFractionRing.injective Quadric.R K
lemma x_ne_zero : ι Quadric.x ≠ 0 := by simpa using ι_injective.ne Quadric.x_ne_zero
def chartEval : Poly →ₐ[ℂ] K := aeval ![1,ι Quadric.z/ι Quadric.x,ι Quadric.x,
  ι Quadric.z+1,ι Quadric.u]
lemma chartEval_relation : chartEval relation=0 := by
  simp only [relation,chartEval,aeval_X,map_sub,map_mul,map_one,Matrix.cons_val,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  field_simp [x_ne_zero]
  ring
def chart : T →ₐ[ℂ] K := Ideal.Quotient.liftₐ _ chartEval (by
  intro r hr
  obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hr
  rw [map_mul,chartEval_relation,zero_mul])
@[simp] lemma chart_π (r : Poly) : chart (π r)=chartEval r := Ideal.Quotient.lift_mk _ _ _
lemma chart_inclusion : chart.comp inclusion=ι := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change chart (inclusion Quadric.x)=ι Quadric.x
    rw [inclusion_x]
    simp [a,b,chartEval,Matrix.cons_val]
  · change chart (inclusion Quadric.y)=ι Quadric.y
    rw [inclusion_y]
    simp only [map_mul,d,c,chart_π,chartEval,aeval_X,Matrix.cons_val,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff x_ne_zero).mpr
    have he := congrArg ι Quadric.equation
    simp only [map_mul,map_add,map_one] at he
    linear_combination -he
  · change chart (inclusion Quadric.z)=ι Quadric.z
    simp [inclusion_z,d,b,chartEval,Matrix.cons_val,x_ne_zero]
  · change chart (inclusion Quadric.u)=ι Quadric.u
    simp [Determinant.u,chartEval,Matrix.cons_val]
lemma inclusion_injective : Function.Injective inclusion := by
  apply Function.Injective.of_comp (f := chart)
  rw [← AlgHom.coe_comp,chart_inclusion]
  exact ι_injective

def h : T := a*b-Determinant.u^3
def C₁ : T := c^2-b^2*h
def α : T := a^2*(1-2*b*d)
def β : T := d^2*(3+2*b*d)+α*h
lemma inclusion_s : inclusion Quadric.s=d*c-a*b*h := by
  simp only [Quadric.s,map_sub,map_mul,map_pow,inclusion_x,inclusion_y,inclusion_u,h]
lemma inclusion_f : inclusion Quadric.f=C₁*v := by
  simp only [Quadric.f,map_sub,map_pow,inclusion_x,inclusion_s,inclusion_u,C₁,h,v]
  linear_combination -(a*b-Determinant.u^3)*(a*c-b*d+1)*determinant
lemma inclusion_g : inclusion Quadric.g=b^2*v := by
  simp only [Quadric.g,map_sub,map_mul,inclusion_z,inclusion_s,inclusion_x,h,v]
  linear_combination -b*d*determinant
lemma certificate : α*C₁+β*b^2=1 := by
  simp only [α,β,C₁]
  linear_combination (1-2*b*d)*(a*c+b*d+1)*determinant
lemma v_ne_zero : v ≠ 0 := by
  intro hv
  have he : baseMap (X 1^3*X 3-X 1^2*X 0^3-X 2^2)=0 := by
    simpa [baseMap,baseValues,Matrix.cons_val,v] using hv
  have hp := baseMap_injective (he.trans (map_zero baseMap).symm)
  have hs := congrArg (MvPolynomial.eval (fun i : Fin 4 => if i=2 then (1:ℂ) else 0)) hp
  norm_num [Fin.ext_iff] at hs
abbrev B := AffineModification.T T v
instance : IsDomain B := Function.Injective.isDomain (AffineModification.embedding T v)
  (AffineModification.embedding_injective T v v_ne_zero)
def j : T →ₐ[ℂ] B := IsScalarTower.toAlgHom ℂ T B
def τ : B := AffineModification.τ T v
def V : B := AffineModification.V T v
lemma τ_ne_zero : τ ≠ 0 := by
  intro hz
  have he := congrArg (AffineModification.embedding T v) hz
  have hx : (RatFunc.X : AffineModification.K T)=0 := by
    simpa [τ,AffineModification.τ,AffineModification.eval,AffineModification.values] using he
  exact RatFunc.X_ne_zero hx
lemma equation : τ^2*V=j v := AffineModification.equation T v

def values : Fin 5 → B := ![τ,j (inclusion Quadric.s),j Determinant.u,j C₁*V,j (b^2)*V]
def eval : Degeneration.P →ₐ[ℂ] B := aeval values
lemma eval_xp : eval Degeneration.xp=j (inclusion Quadric.x) := by
  simp only [Degeneration.xp,eval,map_add,map_mul,map_pow,aeval_X,values,
    Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one]
  have hf := congrArg j inclusion_f
  simp only [Quadric.f,map_sub,map_pow,inclusion_u,map_mul] at hf
  linear_combination -hf + j C₁*equation
lemma eval_yp : eval Degeneration.yp=j (inclusion Quadric.y) := by
  simp only [Degeneration.yp,map_add,map_mul,map_sub,map_pow,eval_xp]
  simp only [eval,aeval_X,values,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one]
  simp only [Quadric.s,map_sub,map_mul,map_pow,inclusion_u]
  ring
lemma eval_zp : eval Degeneration.zp=j (inclusion Quadric.z) := by
  simp only [Degeneration.zp,map_add,map_mul,map_pow,eval_xp]
  simp only [eval,aeval_X,values,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one]
  have hg := congrArg j inclusion_g
  simp only [Quadric.g,map_sub,map_mul] at hg
  linear_combination -hg + j (b^2)*equation
lemma eval_relation : eval Degeneration.relation=0 := by
  have hi := congrArg eval Degeneration.identity
  simp only [map_sub,map_mul,map_add,map_pow,map_one,eval_xp,eval_yp,eval_zp] at hi
  have he := congrArg (j.comp inclusion) Quadric.equation
  simp only [AlgHom.comp_apply,map_mul,map_add,map_one] at he
  rw [sub_eq_zero.mpr he] at hi
  have hp : eval (X 0)≠0 := by simpa [eval,values] using τ_ne_zero
  exact (mul_eq_zero.mp hi.symm).resolve_left (pow_ne_zero 2 hp)
def pullback : Degeneration.G →ₐ[ℂ] B := Ideal.Quotient.liftₐ _ eval (by
  intro r hr
  obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hr
  rw [map_mul,eval_relation,zero_mul])
@[simp] lemma pullback_π (r : Degeneration.P) : pullback (Degeneration.π r)=eval r :=
  Ideal.Quotient.lift_mk _ _ _
lemma pullback_coefficientMap : pullback.comp Degeneration.coefficientMap=j.comp inclusion := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change pullback (Degeneration.coefficientMap Quadric.x)=j (inclusion Quadric.x)
    rw [Degeneration.coefficientMap_x,Degeneration.x,pullback_π,eval_xp]
  · change pullback (Degeneration.coefficientMap Quadric.y)=j (inclusion Quadric.y)
    rw [Degeneration.coefficientMap_y,Degeneration.y,pullback_π,eval_yp]
  · change pullback (Degeneration.coefficientMap Quadric.z)=j (inclusion Quadric.z)
    rw [Degeneration.coefficientMap_z,Degeneration.z,pullback_π,eval_zp]
  · change pullback (Degeneration.coefficientMap Quadric.u)=j (inclusion Quadric.u)
    rw [Degeneration.coefficientMap_u,inclusion_u,Degeneration.u,pullback_π]
    simp [eval,values,Matrix.cons_val]
def base : Polynomial T →ₐ[ℂ] B := (AffineModification.baseMap T v).restrictScalars ℂ
lemma base_injective : Function.Injective base := by
  apply Function.Injective.of_comp (f := AffineModification.embedding T v)
  intro r s he
  change AffineModification.embedding T v (AffineModification.baseMap T v r)=
    AffineModification.embedding T v (AffineModification.baseMap T v s) at he
  have ht := AffineModification.embedding_baseMap T v
  simp only [← AlgHom.comp_apply,ht] at he
  exact AffineModification.baseEmbedding_injective T he
lemma pullback_baseMap : pullback.comp Degeneration.baseMap =
    base.comp (Polynomial.mapAlgHom inclusion) := by
  apply Polynomial.algHom_ext'
  · ext r
    simp only [AlgHom.comp_apply,Polynomial.CAlgHom_apply,Polynomial.coe_mapAlgHom,Polynomial.map_C]
    rw [Degeneration.baseMap_C]
    simp only [base,AlgHom.restrictScalars_apply,AffineModification.baseMap,Polynomial.aeval_C]
    change pullback (Degeneration.coefficientMap r)=j (inclusion r)
    exact DFunLike.congr_fun pullback_coefficientMap r
  · simp only [AlgHom.comp_apply,Polynomial.coe_mapAlgHom,Polynomial.map_X]
    rw [Degeneration.baseMap_X]
    simp only [base,AlgHom.restrictScalars_apply,AffineModification.baseMap,Polynomial.aeval_X]
    change pullback (Degeneration.π (X 0))=τ
    rw [pullback_π]
    simp [eval,values]
lemma pullback_injective : Function.Injective pullback := by
  apply Clearing.injective_of_clearing (S := Polynomial Quadric.R) pullback Degeneration.baseMap Polynomial.X
  · rw [pullback_baseMap]
    exact base_injective.comp (Polynomial.map_injective _ inclusion_injective)
  · rw [Degeneration.baseMap_X]; exact Degeneration.p_regular
  · exact Degeneration.clears
end ComplexCancellation.Bundle

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/DegenerationGrading.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.Degeneration
open MvPolynomial
local instance instWeightedCompat {ι : Type*} {S : Type*} [CommSemiring S] (w : ι → ℤ) :
    GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule S w) :=
  MvPolynomial.weightedGradedAlgebra S w
def weight (i : Fin 5) : ℤ := if i=0 then -1 else if i=1 ∨ i=2 then 0 else 2
def sourcePieces (e : ℤ) := weightedHomogeneousSubmodule ℂ weight e
instance sourceGrading : GradedAlgebra sourcePieces := inferInstanceAs (GradedAlgebra (weightedHomogeneousSubmodule ℂ weight))
lemma xp_homogeneous : IsWeightedHomogeneous weight xp 0 := by
  have h₁ : IsWeightedHomogeneous weight ((X 1 : P)^2) 0 := by
    convert (isWeightedHomogeneous_X ℂ weight 1).pow 2 using 1; try simp only [map_ofNat]
    all_goals norm_num [weight,Fin.ext_iff]
  have h₂ : IsWeightedHomogeneous weight ((X 2 : P)^3) 0 := by
    convert (isWeightedHomogeneous_X ℂ weight 2).pow 3 using 1; try simp only [map_ofNat]
    all_goals norm_num [weight,Fin.ext_iff]
  have h₃ : IsWeightedHomogeneous weight ((X 0 : P)^2*X 3) 0 := by
    convert ((isWeightedHomogeneous_X ℂ weight 0).pow 2).mul (isWeightedHomogeneous_X ℂ weight 3) using 1; try simp only [map_ofNat]
    all_goals norm_num [weight,Fin.ext_iff]
  exact (h₁.add h₂).add h₃
lemma relation_homogeneous : relation ∈ sourcePieces 2 := by
  have h₁ : IsWeightedHomogeneous weight (xp^2*X 3) 2 := by
    convert (xp_homogeneous.pow 2).mul (isWeightedHomogeneous_X ℂ weight 3) using 1; try simp only [map_ofNat]
    all_goals norm_num [weight,Fin.ext_iff]
  have h₂ : IsWeightedHomogeneous weight (1+2*X 1*xp : P) 0 := by
    apply (isWeightedHomogeneous_one ℂ weight).add
    convert ((isWeightedHomogeneous_C weight (2:ℂ)).mul (isWeightedHomogeneous_X ℂ weight 1)).mul xp_homogeneous using 1 <;> try simp only [map_ofNat]
    all_goals norm_num [weight,Fin.ext_iff]
  have h₃ : IsWeightedHomogeneous weight ((1+2*X 1*xp)*X 4 : P) 2 := by
    convert h₂.mul (isWeightedHomogeneous_X ℂ weight 4) using 1; try simp only [map_ofNat]
    all_goals norm_num [weight,Fin.ext_iff]
  have h₄ : IsWeightedHomogeneous weight (X 0^2*X 4^2 : P) 2 := by
    convert ((isWeightedHomogeneous_X ℂ weight 0).pow 2).mul ((isWeightedHomogeneous_X ℂ weight 4).pow 2) using 1; try simp only [map_ofNat]
    all_goals norm_num [weight,Fin.ext_iff]
  exact (h₁.sub h₃).sub h₄
lemma kernel_homogeneous : (RingHom.ker π).IsHomogeneous sourcePieces := by
  change (RingHom.ker (Ideal.Quotient.mk (Ideal.span {relation}))).IsHomogeneous _
  rw [Ideal.mk_ker]
  apply Ideal.homogeneous_span
  intro r hr
  obtain rfl := Set.mem_singleton_iff.mp hr
  exact ⟨2,relation_homogeneous⟩
def pieces : ℤ → Submodule ℂ G := QuotientGrading.pieces sourcePieces π
instance grading : GradedAlgebra pieces := QuotientGrading.grading _ _ (Ideal.Quotient.mkₐ_surjective ℂ _) kernel_homogeneous
lemma X_mem (i : Fin 5) : π (X i) ∈ pieces (weight i) := ⟨X i,isWeightedHomogeneous_X ℂ weight i,rfl⟩
end ComplexCancellation.Degeneration

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/ReesReduction.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.Rees
open MvPolynomial
def redValues : Fin 6 → Degeneration.G := ![0,Degeneration.p,Degeneration.s,
  Degeneration.u,Degeneration.F,Degeneration.J]
def redEval : Poly →ₐ[ℂ] Degeneration.G := aeval redValues
lemma redEval_relation : redEval relation=0 := by
  have h := Degeneration.relation_zero
  simpa [relation,xp,redEval,redValues,Degeneration.relation,Degeneration.xp,
    Degeneration.p,Degeneration.s,Degeneration.u,Degeneration.F,Degeneration.J,
    Matrix.cons_val,map_ofNat] using h
def red : B →ₐ[ℂ] Degeneration.G := Ideal.Quotient.liftₐ _ redEval (by
  intro r hr
  obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hr
  rw [map_mul,redEval_relation,zero_mul])
@[simp] lemma red_π (r : Poly) : red (π r)=redEval r := Ideal.Quotient.lift_mk _ _ _
@[simp] lemma red_q : red q=0 := by simp [q,redEval,redValues]
abbrev Special := B ⧸ Ideal.span {q}
def ρ : B →ₐ[ℂ] Special := Ideal.Quotient.mkₐ ℂ _
def backRedValues : Fin 5 → Special := ![ρ (π (X 1)),ρ (π (X 2)),ρ (π (X 3)),
  ρ (π (X 4)),ρ (π (X 5))]
def backRedEval : Degeneration.P →ₐ[ℂ] Special := aeval backRedValues
lemma ρ_q : ρ q=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
lemma backRedEval_relation : backRedEval Degeneration.relation=0 := by
  have h := congrArg ρ relation_zero
  have hq := ρ_q
  change ρ (π (X 0))=0 at hq
  simp only [relation,xp,map_sub,map_mul,map_add,map_pow,map_one,map_ofNat,hq] at h
  norm_num at h
  simp only [backRedEval,backRedValues,Degeneration.relation,Degeneration.xp,aeval_X,map_sub,map_mul,map_add,map_pow,map_one,map_ofNat,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one]
  linear_combination h
def backRed : Degeneration.G →ₐ[ℂ] Special := Ideal.Quotient.liftₐ _ backRedEval (by
  intro r hr
  obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hr
  simp only [map_mul,backRedEval_relation]
  ring)
@[simp] lemma backRed_π (r : Degeneration.P) : backRed (Degeneration.π r)=backRedEval r :=
  Ideal.Quotient.lift_mk _ _ _
lemma backRed_red : backRed.comp red=ρ := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change backRed (red (π (X i)))=ρ (π (X i))
  fin_cases i <;>
    simp [redEval,redValues,backRedEval,backRedValues,Matrix.cons_val,
      Degeneration.p,Degeneration.s,Degeneration.u,Degeneration.F,Degeneration.J]
  exact ρ_q.symm
lemma red_zero_iff (r : B) : red r=0 ↔ q ∣ r := by
  constructor
  · intro hr
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change ρ r=0
    rw [← backRed_red]
    simp [hr]
  · rintro ⟨s,rfl⟩
    simp
lemma q_not_isUnit : ¬IsUnit q := by
  intro h
  have := h.map red.toMonoidHom
  change IsUnit (red q) at this
  rw [red_q] at this
  exact not_isUnit_zero this
lemma maximum_q_factor {r : B} (hr : r ≠ 0) :
    ∃ (n : ℕ) (s : B), red s ≠ 0 ∧ r=q^n*s := by
  let : WfDvdMonoid B := IsNoetherianRing.wfDvdMonoid
  obtain ⟨n,s,hs,he⟩ := WfDvdMonoid.max_power_factor' hr q_not_isUnit
  exact ⟨n,s,mt (red_zero_iff s).mp hs,he⟩
end ComplexCancellation.Rees

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/HomogeneousExtraction.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.AffineModification
open MvPolynomial
variable {k R : Type*} [Field k] [CharZero k] [CommRing R] [IsDomain R] [Algebra k R]
variable (v : R) (hv : v ≠ 0)
include hv

omit [CharZero k] in
lemma euler_factor (H : Derivation k R R) (hH : H v=2*v)
    (D : Derivation k (T R v) (T R v))
    (hcomm : ∀ z, euler v H hH (D z)=D (euler v H hH z))
    (E : Derivation k R R) (c : T R v) (hc : c ≠ 0) (n : ℕ)
    (hcn : euler v H hH c=n • c)
    (hspec : ∀ r, D (coefficientHom (k := k) v r)=c*coefficientHom (k := k) v (E r)) :
    ∀ r, H (E r)-E (H r)=-(n • E r) := by
  let := isDomain R v hv
  intro r
  apply coefficientHom_injective (k := k) v
  apply mul_left_cancel₀ hc
  have he := hcomm (coefficientHom (k := k) v r)
  rw [hspec,euler_coefficient,hspec,Derivation.leibniz,euler_coefficient,hcn] at he
  simp only [map_sub,map_neg,smul_eq_mul,nsmul_eq_mul,map_mul,map_natCast] at he ⊢
  linear_combination he

lemma fixed_τ_of_fixed_v (D : Derivation k (T R v) (T R v))
    (hD : LND.LocallyNilpotent D) (h : D (coefficientHom (k := k) v v)=0) : D (τ R v)=0 := by
  let := isDomain R v hv
  have hnτ := τ_nonzero v
  have hnV := V_nonzero v hv
  apply (LND.kernel_factorially_closed D hD hnτ (mul_ne_zero hnτ hnV) _).1
  have he : τ R v*(τ R v*V R v)=coefficientHom (k := k) v v := by
    change τ R v*(τ R v*V R v)=algebraMap R (T R v) v
    simpa only [pow_two,mul_assoc] using equation R v
  rwa [he]

lemma coefficient_order (D : Derivation k (T R v) (T R v))
    (hD : LND.LocallyNilpotent D) (hV : D (V R v)=0) :
    LND.order D hD (coefficientHom (k := k) v v)=2*LND.order D hD (τ R v) := by
  let := isDomain R v hv
  have h₀ := (LND.order_zero_iff D hD (V R v)).mpr hV
  change LND.order D hD (algebraMap R (T R v) v)=_
  rw [← equation R v,pow_two,
    LND.order_mul D hD (mul_ne_zero (τ_nonzero v) (τ_nonzero v)) (V_nonzero v hv),
    LND.order_mul D hD (τ_nonzero v) (τ_nonzero v),h₀]
  omega

lemma order_monomial_fixed_V (D : Derivation k (T R v) (T R v))
    (hD : LND.LocallyNilpotent D) (hV : D (V R v)=0) (n : ℕ) :
    LND.order D hD (τ R v*V R v^n)=LND.order D hD (τ R v) := by
  let := isDomain R v hv
  rw [LND.order_mul D hD (τ_nonzero v) (pow_ne_zero _ (V_nonzero v hv))]
  have he : D (V R v^n)=0 := by simp [Derivation.leibniz_pow,hV]
  rw [(LND.order_zero_iff D hD _).mpr he,add_zero]

/-- Extraction of a coefficient derivation without assuming invariance of the coefficient ring. -/
theorem extract (H : Derivation k R R) (hH : H v=2*v)
    (D : Derivation k (T R v) (T R v)) (hD : LND.LocallyNilpotent D) (hDn : D ≠ 0)
    (j : ℤ) (hshift : ∀ e r, r ∈ pieces R v e → D r ∈ pieces R v (e+j))
    (hcomm : ∀ z, euler v H hH (D z)=D (euler v H hH z))
    (hV : D (V R v)=0) :
    ∃ (E : Derivation k R R) (n : ℕ), E ≠ 0 ∧ LND.LocallyNilpotent E ∧
      (∀ r, H (E r)-E (H r)=-(n • E r)) ∧ E (E v)=0 := by
  let := isDomain R v hv
  let f := coefficientHom (k := k) v
  have hf : Function.Injective f := coefficientHom_injective v
  have hcoeff (r : R) : D (f r) ∈ pieces R v j := by
    simpa only [zero_add] using hshift 0 (f r) (coefficient_mem R v r)
  by_cases ht : D (τ R v)=0
  · obtain ⟨i,h,hpiece⟩ := piece_monomial R v j
    let c := τ R v^i*V R v^h
    have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (τ_nonzero v)) (pow_ne_zero _ (V_nonzero v hv))
    have hspec : ∀ r : R, ∃ s : R, D (f r)=c*f s := fun r => hpiece _ (hcoeff r)
    let E := FactorDerivation.derivation f hf D c hc hspec
    have he (r : R) : D (f r)=c*f (E r) := FactorDerivation.apply_spec f hf D c hc hspec r
    have hEv : E v=0 := by
      apply hf
      apply mul_left_cancel₀ hc
      rw [map_zero,mul_zero,← he]
      change D (algebraMap R (T R v) v)=0
      rw [← equation R v]
      simp [Derivation.leibniz,Derivation.leibniz_pow,ht,hV]
    refine ⟨E,2*h,?_,LND.cancel_factor_locallyNilpotent f hf D hD E hc he,?_,?_⟩
    · intro hE
      apply hDn
      apply derivation_zero_of_generators v D _ ht hV
      intro r
      rw [he,hE,Derivation.zero_apply,map_zero,mul_zero]
    · apply euler_factor v hv H hH D hcomm E c hc (2*h) _ he
      simpa only [nsmul_eq_mul] using euler_monomial v H hH i h
    · rw [hEv,map_zero]
  · have hnt : ¬τ R v ∣ D (τ R v) := fun he => ht (LND.fixed_of_dvd D hD he)
    obtain ⟨l,hl⟩ := degree_even_of_not_τ_dvd R v (hshift (-1) _ (τ_mem R v)) hnt
    have hj : j=2*(l:ℤ)+1 := by omega
    have hspec : ∀ r : R, ∃ s : R, D (f r)=(τ R v*V R v^(l+1))*f s := by
      intro r
      exact piece_odd R v l (hj ▸ hcoeff r)
    let c := τ R v*V R v^(l+1)
    have hc : c ≠ 0 := mul_ne_zero (τ_nonzero v) (pow_ne_zero _ (V_nonzero v hv))
    let E := FactorDerivation.derivation f hf D c hc hspec
    have he (r : R) : D (f r)=c*f (E r) := FactorDerivation.apply_spec f hf D c hc hspec r
    refine ⟨E,2*(l+1),?_,LND.cancel_factor_locallyNilpotent f hf D hD E hc he,?_,?_⟩
    · intro hE
      apply ht
      apply fixed_τ_of_fixed_v v hv D hD
      rw [he,hE,Derivation.zero_apply,map_zero,mul_zero]
    · apply euler_factor v hv H hH D hcomm E c hc (2*(l+1)) _ he
      simpa only [pow_one,nsmul_eq_mul] using euler_monomial v H hH 1 (l+1)
    · apply LND.cancel_factor_square_zero f hf D hD E hc he v
      rw [coefficient_order v hv D hD hV,order_monomial_fixed_V v hv D hD hV]
lemma fixed_V_of_positive_invariant
    (D : Derivation k (T R v) (T R v)) (hD : LND.LocallyNilpotent D)
    (w : T R v) (hw : w ≠ 0) (e : ℤ) (he : 0 < e)
    (hwg : w ∈ pieces R v e) (hDw : D w=0) : D (V R v)=0 := by
  let := isDomain R v hv
  obtain ⟨z,hz⟩ := V_dvd_of_positive R v he hwg
  have hzn : z ≠ 0 := by intro he; rw [he,mul_zero] at hz; exact hw hz
  apply (LND.kernel_factorially_closed D hD (V_nonzero v hv) hzn _).1
  rwa [← hz]
end ComplexCancellation.AffineModification

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/ReesClearing.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.Rees
open MvPolynomial LaurentPolynomial
lemma embedding_q : embedding q=T 1 := by simp [q,eval,values]
lemma q_nonzero : q ≠ 0 := by
  intro h
  have := congrArg embedding h
  rw [embedding_q,map_zero] at this
  exact (isUnit_T (R := A) 1).ne_zero this
lemma clear_coefficient (r : A) : c r ∈ Clearing.subalgebra embedding q := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ _ r
  change c (aπ r) ∈ _
  induction r using MvPolynomial.induction_on with
  | C z =>
    refine ⟨0,algebraMap ℂ B z,?_⟩
    rw [pow_zero,one_mul]
    have ha : aπ (MvPolynomial.C z)=algebraMap ℂ A z := aπ.commutes z
    rw [ha,c.commutes,embedding.commutes]
  | add r s hr hs => rw [map_add,map_add]; exact add_mem hr hs
  | mul_X r i hr =>
    rw [map_mul,map_mul]
    apply mul_mem hr
    fin_cases i
    · refine ⟨0,q*π (X 1),?_⟩
      simp only [pow_zero,one_mul,map_mul,embedding_q,embedding_π,eval,aeval_X,
        values,Matrix.cons_val_zero,Matrix.cons_val_one,a]
      change c (aπ (X 0))=T 1*(c (aπ (X 0))*T (-1))
      rw [mul_left_comm (T 1 : L),← T_add]
      norm_num
    · refine ⟨0,π (X 2),?_⟩
      simp only [pow_zero,one_mul,embedding_π,eval,aeval_X,values,Matrix.cons_val,a]
      rfl
    · refine ⟨0,π (X 3),?_⟩
      simp only [pow_zero,one_mul,embedding_π,eval,aeval_X,values,Matrix.cons_val,a]
      rfl
    · refine ⟨2,π (X 4),?_⟩
      simp only [embedding_q,T_pow,embedding_π,eval,aeval_X,values,Matrix.cons_val,a]
      change T 2*c (aπ (X 3))=c (aπ (X 3))*T 2
      exact mul_comm (T 2 : L) (c (aπ (X 3)))
    · refine ⟨2,π (X 5),?_⟩
      simp only [embedding_q,T_pow,embedding_π,eval,aeval_X,values,Matrix.cons_val,a]
      change T 2*c (aπ (X 4))=c (aπ (X 4))*T 2
      exact mul_comm (T 2 : L) (c (aπ (X 4)))

lemma clear_T (n : ℤ) : (T n : L) ∈ Clearing.subalgebra embedding q := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, 0 ≤ (m : ℤ)+n := ⟨n.natAbs,by omega⟩
  refine ⟨m,q^((m : ℤ)+n).toNat,?_⟩
  rw [map_pow,embedding_q,T_pow,T_pow,← T_add]
  congr 1
  simp only [mul_one,Int.toNat_of_nonneg hm]
lemma clear_all (r : L) : ∃ n : ℕ, ∃ s : B, embedding q^n*r=embedding s := by
  change r ∈ Clearing.subalgebra embedding q
  induction r using LaurentPolynomial.induction_on' with
  | add r s hr hs => exact add_mem hr hs
  | C_mul_T n r => exact mul_mem (clear_coefficient r) (clear_T n)
lemma clear_order (r : L) (hr : r ≠ 0) :
    ∃ (i : ℤ) (s : B), red s ≠ 0 ∧ embedding s=T i*r := by
  obtain ⟨n,b,hb⟩ := clear_all r
  have hb0 : b ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hb
    exact mul_ne_zero (pow_ne_zero n (by rw [embedding_q]; exact (isUnit_T _).ne_zero)) hr hb
  obtain ⟨m,s,hs,hbs⟩ := maximum_q_factor hb0
  refine ⟨(n:ℤ)-m,s,hs,?_⟩
  rw [hbs,map_mul,map_pow,embedding_q,T_pow,T_pow] at hb
  have he := congrArg (fun t : L => T (-(m:ℤ))*t) hb
  simp only [mul_one] at he
  have h₀ : T (-(m:ℤ))*(T (m:ℤ):L)=1 := by rw [← T_add]; simp
  rw [← mul_assoc (T (-(m:ℤ))) (T (m:ℤ)) (embedding s),h₀,one_mul] at he
  rw [← mul_assoc,← T_add] at he
  rw [show -(m:ℤ)+(n:ℤ)=(n:ℤ)-m by omega] at he
  exact he.symm
end ComplexCancellation.Rees

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/PositiveObstruction.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.Determinant
lemma Euler_v : Euler v=2*v := by
  simp only [v,map_sub,Derivation.leibniz,Derivation.leibniz_pow,
    Euler_a,Euler_b,Euler_d,Euler_u,smul_eq_mul]
  ring
end ComplexCancellation.Determinant
namespace ComplexCancellation.Bundle
open Determinant
abbrev valuationPieces (e : ℤ) : Submodule ℂ B :=
  (AffineModification.pieces T v e).restrictScalars ℂ
instance valuationGrading : GradedAlgebra valuationPieces :=
  { (AffineModification.grading T v) with }
def fiberEuler : Derivation ℂ B B := AffineModification.euler v Euler Euler_v
/-- The positive-invariant obstruction on the pullback ring. -/
theorem no_positive_invariant
    (D : Derivation ℂ B B) (hD : LND.LocallyNilpotent D) (hDn : D ≠ 0)
    (j : ℤ) (hshift : ∀ e r, r ∈ valuationPieces e → D r ∈ valuationPieces (e+j))
    (hcomm : ∀ z, fiberEuler (D z)=D (fiberEuler z))
    (w : B) (hw : w ≠ 0) (e : ℤ) (he : 0 < e)
    (hwg : w ∈ valuationPieces e) (hDw : D w=0) : False := by
  have hV := AffineModification.fixed_V_of_positive_invariant v v_ne_zero D hD w hw e he hwg hDw
  obtain ⟨E,n,hEn,hEl,hshiftE,hEv⟩ :=
    AffineModification.extract v v_ne_zero Euler Euler_v D hD hDn j hshift hcomm hV
  apply hEn
  apply rigidity E hEl (-(n : ℤ)) (by omega) _ hEv
  intro r
  rw [hshiftE]
  simp only [Int.cast_neg,Int.cast_natCast,neg_smul,Nat.cast_smul_eq_nsmul]
end ComplexCancellation.Bundle

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/ReesDerivation.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.Rees
open MvPolynomial LaurentPolynomial
lemma uniform_clear (f : Fin 6 → L) :
    ∃ n : ℕ, ∀ i, ∃ b : B, embedding q^n*f i=embedding b := by
  classical
  choose n b hb using fun i => clear_all (f i)
  refine ⟨∑ i, n i, fun i => ⟨q^((∑ j,n j)-n i)*b i,?_⟩⟩
  have hi : n i ≤ ∑ j, n j := Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
  rw [map_mul,map_pow,← hb,← mul_assoc,← pow_add,Nat.sub_add_cancel hi]
lemma stable_of_generators (E : Derivation ℂ L L)
    (h : ∀ i : Fin 6, ∃ t : B, E (embedding (π (X i)))=embedding t) :
    ∀ b : B, ∃ t : B, E (embedding b)=embedding t := by
  intro b
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ _ b
  change ∃ t, E (embedding (π r))=embedding t
  induction r using MvPolynomial.induction_on with
  | C z => exact ⟨0,by simp only [MvPolynomial.C_eq_algebraMap,AlgHom.commutes,
      Derivation.map_algebraMap,map_zero]⟩
  | add r s hr hs =>
    obtain ⟨r',hr'⟩ := hr
    obtain ⟨s',hs'⟩ := hs
    exact ⟨r'+s',by rw [map_add,map_add,map_add,hr',hs',map_add]⟩
  | mul_X r i hr =>
    obtain ⟨r',hr'⟩ := hr
    obtain ⟨s',hs'⟩ := h i
    refine ⟨π r*s'+π (X i)*r',?_⟩
    rw [map_mul,map_mul,Derivation.leibniz,hr',hs',smul_eq_mul,smul_eq_mul,
      map_add,map_mul,map_mul]
lemma clear_annihilate (D : Derivation ℂ A A) (n : ℕ)
    (h : ∀ b : B, embedding q^n * LaurentDerivation.extension D (embedding b)=0) : D=0 := by
  let D' := LaurentDerivation.extension D
  have hq : D' (embedding q)=0 := by rw [embedding_q]; exact LaurentDerivation.extension_T D 1
  have hnon : embedding q^n ≠ 0 := pow_ne_zero n (by rw [embedding_q]; exact (isUnit_T _).ne_zero)
  ext a
  obtain ⟨m,b,hb⟩ := clear_all (c a)
  have hd : D' (embedding b)=0 := (mul_eq_zero.mp (h b)).resolve_left hnon
  have he := congrArg D' hb
  rw [Derivation.leibniz,Derivation.leibniz_pow,hq,smul_zero,smul_zero,smul_zero,add_zero,hd] at he
  have ha : D' (c a)=0 := (smul_eq_zero.mp he).resolve_left (pow_ne_zero m (by rw [embedding_q]; exact (isUnit_T _).ne_zero))
  change LaurentDerivation.extension D (LaurentPolynomial.C a)=0 at ha
  rw [LaurentDerivation.extension_C] at ha
  have hz := congrArg (fun t : L => t.coeff 0) ha
  simpa [LaurentPolynomial.C_apply] using hz
lemma scaled_is_ln (D : Derivation ℂ A A) (hD : LND.LocallyNilpotent D) (n : ℕ) :
    LND.LocallyNilpotent (k := ℂ) (R := L) (embedding q^n • LaurentDerivation.extension D) := by
  apply LND.replica _ (LaurentDerivation.locallyNilpotent D hD)
  rw [Derivation.leibniz_pow,embedding_q,LaurentDerivation.extension_T,smul_zero,smul_zero]
lemma scaled_fixes (D : Derivation ℂ A A) (r : A) (hDr : D r=0) (i : ℤ) (s : B)
    (hs : embedding s=T i*c r) (n : ℕ) :
    (embedding q^n • LaurentDerivation.extension D) (embedding s)=0 := by
  have he : LaurentDerivation.extension D (embedding s)=0 := by
    rw [hs,Derivation.leibniz]
    have hr : LaurentDerivation.extension D (c r)=0 := by
      change LaurentDerivation.extension D (LaurentPolynomial.C r)=0
      rw [LaurentDerivation.extension_C,hDr,map_zero]
    rw [hr,LaurentDerivation.extension_T,smul_zero,smul_zero,add_zero]
  exact (congrArg (fun z : L => embedding q^n*z) he).trans (mul_zero _)

lemma restrict_stable (E' : Derivation ℂ L L) (hE' : LND.LocallyNilpotent (k := ℂ) (R := L) E')
    (hstable : ∀ b : B, ∃ t : B, E' (embedding b)=embedding t) :
    ∃ E : Derivation ℂ B B, LND.LocallyNilpotent E ∧ ∀ b, E' (embedding b)=embedding (E b) := by
  have hfac : ∀ b : B, ∃ t : B, E' (embedding b)=1*embedding t := by simpa only [one_mul] using hstable
  let E := FactorDerivation.derivation (k := ℂ) (R := L) embedding embedding_injective E' 1 one_ne_zero hfac
  have hspec (b : B) : E' (embedding b)=embedding (E b) := by
    simpa only [one_mul] using FactorDerivation.apply_spec (k := ℂ) (R := L) embedding embedding_injective E' 1 one_ne_zero hfac b
  exact ⟨E,LND.cancel_factor_locallyNilpotent (k := ℂ) (R := L) embedding embedding_injective E' hE' E one_ne_zero (by simpa only [one_mul] using hspec),hspec⟩
lemma scaled_restriction (D : Derivation ℂ A A) (hD : LND.LocallyNilpotent D)
    (hDn : D ≠ 0) (r : A) (hDr : D r=0) (i : ℤ) (s : B)
    (hs : embedding s=T i*c r) :
    ∃ E : Derivation ℂ B B, LND.LocallyNilpotent E ∧ E ≠ 0 ∧ E q=0 ∧ E s=0 := by
  obtain ⟨n,hn⟩ := uniform_clear (fun i => LaurentDerivation.extension D (embedding (π (X i))))
  let E' := embedding q^n • LaurentDerivation.extension D
  have hgen (i : Fin 6) : ∃ t : B, E' (embedding (π (X i)))=embedding t := hn i
  obtain ⟨E,hE,hspec⟩ := restrict_stable E' (scaled_is_ln D hD n) (stable_of_generators E' hgen)
  refine ⟨E,hE,?_,?_,?_⟩
  · intro hz
    apply hDn
    apply clear_annihilate D n
    intro b
    change E' (embedding b)=0
    rw [hspec,hz,Derivation.zero_apply,map_zero]
  · apply embedding_injective
    rw [map_zero,← hspec]
    change embedding q^n*LaurentDerivation.extension D (embedding q)=0
    rw [embedding_q,LaurentDerivation.extension_T,mul_zero]
  · apply embedding_injective
    rw [map_zero,← hspec]
    exact scaled_fixes D r hDr i s hs n

def up : Degeneration.P →ₐ[ℂ] B := aeval ![π (X 1),π (X 2),π (X 3),π (X 4),π (X 5)]
lemma red_up : red.comp up=Degeneration.π := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [up,redEval,redValues,Matrix.cons_val,
    Degeneration.p,Degeneration.s,Degeneration.u,Degeneration.F,Degeneration.J]
lemma red_surjective : Function.Surjective red := by
  intro r
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ _ r
  exact ⟨up p,DFunLike.congr_fun red_up p⟩
lemma primitive_reduction (E : Derivation ℂ B B) (hE : LND.LocallyNilpotent E)
    (hEn : E ≠ 0) (hEq : E q=0) (s : B) (hEs : E s=0) :
    ∃ D : Derivation ℂ Degeneration.G Degeneration.G,
      LND.LocallyNilpotent D ∧ D ≠ 0 ∧ D (red s)=0 := by
  obtain ⟨b,hb⟩ : ∃ b, E b ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hEn
    ext b
    exact hn b
  obtain ⟨n,t,ht,he⟩ := maximum_q_factor hb
  obtain ⟨E',hE',hEq',hEs',r,hr⟩ := LND.primitive_of_order q q_nonzero s b t
    (mt (red_zero_iff t).mpr ht) n E hE hEq hEs he
  have hk (b : B) (hb : red b=0) : red (E' b)=0 := by
    obtain ⟨t,rfl⟩ := (red_zero_iff b).mp hb
    simp only [Derivation.leibniz,hEq',smul_eq_mul,mul_zero,add_zero,
      map_mul,red_q,zero_mul]
  let D := Derivation.liftOfSurjective red_surjective hk
  have hspec (b : B) : D (red b)=red (E' b) := Derivation.liftOfSurjective_apply red_surjective hk b
  have hiter (b : B) (n : ℕ) : (D : Degeneration.G → Degeneration.G)^[n] (red b)=red ((E' : B → B)^[n] b) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,hspec,Function.iterate_succ_apply']
  refine ⟨D,?_,?_,?_⟩
  · intro b
    obtain ⟨b,rfl⟩ := red_surjective b
    obtain ⟨n,hn⟩ := hE' b
    exact ⟨n,by rw [hiter,hn,map_zero]⟩
  · intro hz
    apply hr
    apply (red_zero_iff (E' r)).mp
    rw [← hspec,hz,Derivation.zero_apply]
  · rw [hspec,hEs',map_zero]
end ComplexCancellation.Rees

end

end OAI
