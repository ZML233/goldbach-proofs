import Mathlib
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.FifteenField.
-/

/-
SPDX-License-Identifier: Apache-2.0
The case of exponent fifteen. Adapted from Conjectures.Goldbach.FctCube15
under a distinct namespace for this proof.
-/

/- QField -/
section
open Polynomial Algebra NumberField Module

namespace LargeFifteen.Quintic

noncomputable def F : ℤ[X] := X^5-C 2

theorem monic_F : F.Monic := by unfold F; monicity!
theorem degree_F : F.natDegree=5 := by unfold F; compute_degree!

theorem eisenstein_F : F.IsEisensteinAt (Ideal.span {(2:ℤ)}) := by
  constructor
  · rw [monic_F.leadingCoeff, Ideal.mem_span_singleton]; decide
  · intro n hn
    rw [degree_F] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [F,coeff_X_pow]
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [F,coeff_X_pow]

theorem irreducible_F : Irreducible F :=
  eisenstein_F.irreducible ((Ideal.span_singleton_prime (by decide : (2:ℤ) ≠ 0)).mpr
    Int.prime_two) monic_F.isPrimitive (by rw [degree_F]; decide)

variable {O : Type*} [CommRing O]

theorem eval_F {b : O} (hb : b^5 = 2) : aeval b F = 0 := by
  rw [F,map_sub,map_pow,aeval_X,aeval_C,map_ofNat,hb,sub_self]

theorem integral_b {b : O} (hb : b^5 = 2) : IsIntegral ℤ b :=
  ⟨F,monic_F,eval_F hb⟩

theorem adjoinCoordinates {b x : O} (hb : b^5 = 2) (hx : x ∈ adjoin ℤ ({b}:Set O)) :
    ∃ p q r s t : ℤ, x=(p:O)+q*b+r*b^2+s*b^3+t*b^4 := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨0,1,0,0,0,by simp⟩
  | algebraMap a => exact ⟨a,0,0,0,0,by simp⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨p,q,r,s,t,rfl⟩ := h1
    obtain ⟨i,j,k,l,m,rfl⟩ := h2
    exact ⟨p+i,q+j,r+k,s+l,t+m,by push_cast; ring⟩
  | mul x y _ _ h1 h2 =>
    obtain ⟨p,q,r,s,t,rfl⟩ := h1
    obtain ⟨i,j,k,l,m,rfl⟩ := h2
    refine ⟨p*i+2*(q*m+r*l+s*k+t*j),p*j+q*i+2*(r*m+s*l+t*k),
      p*k+q*j+r*i+2*(s*m+t*l),p*l+q*k+r*j+s*i+2*t*m,p*m+q*l+r*k+s*j+t*i,?_⟩
    push_cast
    linear_combination ((q:O)*m+r*l+s*k+t*j+((r:O)*m+s*l+t*k)*b+
      ((s:O)*m+t*l)*b^2+t*m*b^3)*hb

variable [IsDomain O] [CharZero O]

theorem minimum {b : O} {f : ℤ[X]} (hm : f.Monic) (hi : Irreducible f)
    (he : aeval b f = 0) : minpoly ℤ b = f := by
  have hb : IsIntegral ℤ b := ⟨f,hm,he⟩
  have hd : minpoly ℤ b ∣ f := minpoly.isIntegrallyClosed_dvd hb he
  have hd' : f ∣ minpoly ℤ b := (minpoly.irreducible hb).dvd_symm hi hd
  exact (minpoly.IsIntegrallyClosed.unique_of_degree_le_degree_minpoly hm he
    (degree_le_of_dvd hd' (minpoly.ne_zero hb))).symm

theorem minpoly_b {b : O} (hb : b^5=2) : minpoly ℤ b = F :=
  minimum monic_F irreducible_F (eval_F hb)

theorem coordinates_unique {b : O} (hb : b^5=2) {p q r s t : ℤ}
    (h : (p:O)+q*b+r*b^2+s*b^3+t*b^4=0) : p=0 ∧ q=0 ∧ r=0 ∧ s=0 ∧ t=0 := by
  let P : ℤ[X] := C p+C q*X^1+C r*X^2+C s*X^3+C t*X^4
  have hP : aeval b P = 0 := by simpa [P] using h
  have h0 : P=0 := by
    by_contra hn
    have hd := minpoly.IsIntegrallyClosed.degree_le_of_ne_zero hn hP
    rw [minpoly_b hb,degree_eq_natDegree monic_F.ne_zero,degree_F] at hd
    have hu : P.degree ≤ 4 := by unfold P; compute_degree!
    exact (show ¬ ((5:ℕ):WithBot ℕ) ≤ 4 by decide) (hd.trans hu)
  have hcoeff (i : ℕ) := congrArg (fun Q : ℤ[X] => Q.coeff i) h0
  have t0 := hcoeff 0
  have t1 := hcoeff 1
  have t2 := hcoeff 2
  have t3 := hcoeff 3
  have t4 := hcoeff 4
  simp only [P,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_zero] at t0 t1 t2 t3 t4
  norm_num at t0 t1 t2 t3 t4
  exact ⟨t0,t1,t2,t3,t4⟩

noncomputable def FQ : ℚ[X] := F.map (Int.castRingHom ℚ)
theorem irr_FQ : Irreducible FQ :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast monic_F.isPrimitive).mp irreducible_F
instance : Fact (Irreducible FQ) := ⟨irr_FQ⟩
abbrev K := AdjoinRoot FQ
noncomputable def a : K := AdjoinRoot.root FQ
theorem a_relation : a^5=2 := by
  have h : AdjoinRoot.mk FQ FQ=0 := AdjoinRoot.mk_self
  have e : FQ=X^5-2 := by simp [FQ,F]
  conv at h => enter [1,2]; rw [e]
  simp only [map_sub,map_pow,AdjoinRoot.mk_X,map_ofNat] at h
  exact sub_eq_zero.mp h

noncomputable def pb : PowerBasis ℚ K := AdjoinRoot.powerBasis irr_FQ.ne_zero
theorem pb_gen : pb.gen = a := rfl
theorem degree : finrank ℚ K=5 := by
  rw [pb.finrank]
  change FQ.natDegree=5
  rw [FQ,monic_F.natDegree_map,degree_F]
theorem dim : pb.dim = 5 := pb.finrank.symm.trans degree
noncomputable def A : 𝓞 K := ⟨a,integral_b a_relation⟩
theorem A_relation : A^5=2 := by
  apply RingOfIntegers.coe_injective
  rw [map_pow,map_ofNat]
  exact a_relation

end LargeFifteen.Quintic
end

/- QNorm -/
section
open NumberField Algebra Polynomial Module
open scoped nonZeroDivisors

namespace LargeFifteen.Quintic

theorem norm_simple (n k : ℕ) (c : ℤ) (hk : n*k=6) :
    Algebra.norm ℤ (A^n - (c:𝓞 K)) = 2^n - c^5 := by
  let y : K := a^n - (c:K)
  have htop : adjoin ℚ ({y}:Set K) = ⊤ := by
    apply top_unique
    rw [← pb.adjoin_gen_eq_top,pb_gen]
    apply adjoin_singleton_le
    let S := adjoin ℚ ({y}:Set K)
    have h : a^n ∈ S := by
      have h' := add_mem (show y ∈ S from subset_adjoin (Set.mem_singleton _)) (intCast_mem S c)
      simpa [y] using h'
    have h' := S.smul_mem (pow_mem h k) (1/2:ℚ)
    rw [← pow_mul,hk,show (6:ℕ)=5+1 by decide,pow_succ,a_relation,Algebra.smul_def] at h'
    norm_num at h'
    convert h' using 1
    ring
  let b := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ y) htop
  have hd : b.dim = 5 := b.finrank.symm.trans degree
  let f : ℚ[X] := (X+C (c:ℚ))^5-C (2^n)
  have hm : f.Monic := by unfold f; monicity!
  have he : aeval b.gen f = 0 := by
    change aeval (a^n - (c:K)) f = 0
    rw [show f=(X+C (c:ℚ))^5-C (2^n) by rfl,map_sub,map_pow,map_add,aeval_C,aeval_C,
      aeval_X,map_intCast,map_pow,map_ofNat,sub_add_cancel,← pow_mul,mul_comm,
      pow_mul,a_relation,sub_self]
  have hmin : f = minpoly ℚ b.gen := by
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (IsIntegral.of_finite ℚ b.gen)) hm
      (minpoly.dvd ℚ b.gen he)
    rw [b.natDegree_minpoly,hd]
    unfold f
    compute_degree!
  have hn := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly b
  rw [hd,← hmin,coeff_zero_eq_eval_zero] at hn
  simp only [f,eval_sub,eval_pow,eval_add,eval_X,eval_C,zero_add] at hn
  apply (IsFractionRing.injective ℤ ℚ)
  rw [← Algebra.norm_localization (Rₘ:=ℚ) (Sₘ:=K) ℤ (nonZeroDivisors ℤ)]
  simp only [map_sub,map_pow,map_intCast,map_ofNat]
  change Algebra.norm ℚ b.gen = _
  rw [hn]
  norm_num

theorem norm_two : Algebra.norm ℤ A = 2 := by
  simpa using norm_simple 1 6 0 (by decide)
theorem norm_three : Algebra.norm ℤ (A^2-1) = 3 := by
  simpa using norm_simple 2 3 1 (by decide)
theorem norm_five : Algebra.norm ℤ (A^2+1) = 5 := by
  simpa using norm_simple 2 3 (-1) (by decide)
theorem norm_seven : Algebra.norm ℤ (A^3-1) = 7 := by
  simpa using norm_simple 3 2 1 (by decide)
theorem norm_thirteen : Algebra.norm ℤ (A^4-A^2+1) = 13 := by
  have h : Algebra.norm ℤ (A^6+1) = 65 := by simpa using norm_simple 6 1 (-1) (by decide)
  rw [show A^6+1=(A^4-A^2+1)*(A^2+1) by ring,map_mul,norm_five] at h
  omega

end LargeFifteen.Quintic
end

/- QMaximal -/
section
open Polynomial Algebra NumberField Module

namespace LargeFifteen.Quintic

theorem minpoly_a : minpoly ℚ a = X^5-C (2:ℚ) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (integral_b a_relation), minpoly_b a_relation]
  norm_num [F, map_ofNat]

theorem norm_a : Algebra.norm ℚ a = 2 := by
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
  rw [pb_gen,dim,minpoly_a] at h
  norm_num [coeff_X_pow] at h
  exact h

theorem discr_power : Algebra.discr ℚ pb.basis = 50000 := by
  have hh : aeval a (minpoly ℚ a).derivative = (5:K)*a^4 := by
    rw [minpoly_a,derivative_sub,derivative_X_pow,derivative_C]
    norm_num
  have hn : Algebra.norm ℚ (5:K) = 5^5 := by
    simpa [degree] using (Algebra.norm_natCast (S:=K) ℚ 5)
  rw [Algebra.discr_powerBasis_eq_norm,degree,pb_gen,hh,map_mul,map_pow,hn,norm_a]
  norm_num

noncomputable def shift : ℤ[X] := X^5+C 10*X^4+C 40*X^3+C 80*X^2+C 80*X^1+C 30
theorem monic_shift : shift.Monic := by unfold shift; monicity!
theorem degree_shift : shift.natDegree = 5 := by unfold shift; compute_degree!
theorem eisenstein_shift : shift.IsEisensteinAt (Ideal.span {(5:ℤ)}) := by
  constructor
  · rw [monic_shift.leadingCoeff, Ideal.mem_span_singleton]; decide
  · intro n hn
    rw [degree_shift] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [shift,coeff_X,coeff_X_pow,coeff_C_mul_X_pow]
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [shift,coeff_X_pow,coeff_C_mul_X_pow]

theorem p5 : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)

theorem shift_min : minpoly ℤ (a-2) = shift := by
  apply minimum monic_shift (eisenstein_shift.irreducible
    ((Ideal.span_singleton_prime (by decide : (5:ℤ) ≠ 0)).mpr p5)
    monic_shift.isPrimitive (by rw [degree_shift]; decide))
  unfold shift
  simp only [map_add,map_mul,map_pow,aeval_X,map_ofNat]
  linear_combination a_relation

theorem shift_adjoin (R : Type*) [CommRing R] [Algebra R K] :
    adjoin R ({a-2}:Set K) = adjoin R ({a}:Set K) := by
  have h2 (x : K) : (2:K) ∈ adjoin R ({x}:Set K) := by
    simp
  apply le_antisymm
  · exact adjoin_singleton_le (sub_mem (subset_adjoin (Set.mem_singleton _)) (h2 _))
  · apply adjoin_singleton_le
    simpa using add_mem (subset_adjoin (R:=R) (Set.mem_singleton (a-2))) (h2 _)

theorem in_adjoin {x : K} (hx : IsIntegral ℤ x) : x ∈ adjoin ℤ ({a}:Set K) := by
  have hi : IsIntegral ℤ pb.gen := integral_b a_relation
  have h := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B:=pb) hi hx
  rw [discr_power,pb_gen] at h
  have h2 : (2:ℤ)^4 • ((5:ℤ)^5 • x) ∈ adjoin ℤ ({a}:Set K) := by
    rw [← mul_smul, zsmul_eq_mul]
    rw [Algebra.smul_def] at h
    norm_num at h ⊢
    exact h
  have h5 := mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (B:=pb)
    Int.prime_two hi (hx.smul ((5:ℤ)^5)) h2 (by erw [pb_gen,minpoly_b a_relation]; exact eisenstein_F)
  have htop : adjoin ℚ ({a-2}:Set K) = ⊤ := (shift_adjoin ℚ).trans pb.adjoin_gen_eq_top
  let pb' := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ (a-2)) htop
  rw [pb_gen] at h5
  rw [← shift_adjoin ℤ] at h5 ⊢
  exact mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (B:=pb') p5
    ((integral_b a_relation).sub (show IsIntegral ℤ (2:K) by simpa only [one_add_one_eq_two] using (isIntegral_one.add isIntegral_one : IsIntegral ℤ ((1:K)+1)))) hx h5
    (by change (minpoly ℤ (a-2)).IsEisensteinAt _; erw [shift_min]; exact eisenstein_shift)

theorem integralCoordinates (x : 𝓞 K) :
    ∃ p q r s t : ℤ, x=(p:𝓞 K)+q*A+r*A^2+s*A^3+t*A^4 := by
  obtain ⟨p,q,r,s,t,he⟩ := adjoinCoordinates a_relation (in_adjoin x.isIntegral_coe)
  refine ⟨p,q,r,s,t,RingOfIntegers.coe_injective ?_⟩
  simp only [map_add,map_pow,map_mul,map_intCast]
  exact he

theorem discr_K : NumberField.discr K = 50000 := by
  have hi : IsIntegral ℤ pb.gen := integral_b a_relation
  have hmin := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi
  apply Int.cast_injective (α:=ℚ)
  rw [NumberField.coe_discr]
  convert (Algebra.discr_eq_discr_of_toMatrix_coeff_isIntegral K
    (b:=integralBasis K) (b':=pb.basis) ?_ ?_).trans discr_power using 1
  · intro i j
    rw [Basis.toMatrix_apply,pb.basis_eq_pow]
    let y : 𝓞 K := ⟨pb.gen^j.val,hi.pow j.val⟩
    change IsIntegral ℤ ((integralBasis K).repr (algebraMap (𝓞 K) K y) i)
    rw [NumberField.integralBasis_repr_apply]
    exact isIntegral_algebraMap
  · intro i j
    rw [Basis.toMatrix_apply,NumberField.integralBasis_apply]
    have had := in_adjoin (RingOfIntegers.basis K j).isIntegral_coe
    rw [Algebra.adjoin_singleton_eq_range_aeval] at had
    obtain ⟨P,hP⟩ := had
    change aeval pb.gen P = _ at hP
    rw [← hP,aeval_eq_sum_range,map_sum,Finset.sum_apply']
    refine IsIntegral.sum _ fun n _ => ?_
    rw [Algebra.smul_def,IsScalarTower.algebraMap_apply ℤ ℚ K,← Algebra.smul_def,
      map_smul,algebraMap_smul]
    exact (PowerBasis.repr_gen_pow_isIntegral hi hmin _ _).smul _

end LargeFifteen.Quintic
end

/- QPID -/
section
open NumberField NumberField.InfinitePlace Module Ideal
open scoped nonZeroDivisors Real

namespace LargeFifteen.Quintic

theorem principal_of_prime_norm_member {I : Ideal (𝓞 K)} (hI : I.IsPrime) {x : 𝓞 K}
    (hx : x ∈ I) (hn : (Algebra.norm ℤ x).natAbs.Prime) : Submodule.IsPrincipal I := by
  have hnorm : (Ideal.absNorm (Ideal.span {x})).Prime := by
    rw [Ideal.absNorm_span_singleton]; exact hn
  have hp := Ideal.isPrime_of_irreducible_absNorm hnorm.prime.irreducible
  have hne : Ideal.span {x} ≠ ⊥ := by
    intro h
    rw [h,Ideal.absNorm_bot] at hnorm
    exact hnorm.ne_zero rfl
  exact ⟨⟨x,((hp.isMaximal hne).eq_of_le hI.ne_top (I.span_singleton_le_iff_mem.mpr hx)).symm⟩⟩

private theorem principal_prime_degree {I : Ideal (𝓞 K)} (hI : I.IsPrime) (hI0 : I≠⊥)
    (p : ℕ) (hp : p.Prime) (hn : I.absNorm=p) (hp' : p ≤ 15) :
    Submodule.IsPrincipal I := by
  have he : Nat.card ((𝓞 K) ⧸ I) = p := by
    rw [← hn,Ideal.absNorm_of_ne_bot hI0,Submodule.cardQuot_apply]
  let : Finite ((𝓞 K) ⧸ I) := Nat.finite_of_card_ne_zero (he ▸ hp.ne_zero)
  let := Fintype.ofFinite ((𝓞 K) ⧸ I)
  rw [Nat.card_eq_fintype_card] at he
  let e := (ZMod.ringEquivOfPrime ((𝓞 K) ⧸ I) hp he).symm
  let f := e.toRingHom.comp (Ideal.Quotient.mk I)
  have h := congrArg f A_relation
  simp only [map_pow,map_ofNat] at h
  have hmem (x : 𝓞 K) (hx : f x = 0) : x ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply e.injective
    rw [map_zero]
    exact hx
  have hps : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 := by
    exact (show ∀ q:Fin 16, q.val.Prime → q.val=2 ∨ q.val=3 ∨ q.val=5 ∨ q.val=7 ∨ q.val=11 ∨ q.val=13 by decide) ⟨p,by omega⟩ hp
  rcases hps with rfl|rfl|rfl|rfl|rfl|rfl
  · apply principal_of_prime_norm_member hI (x:=A) (hmem _ ?_) (by rw [norm_two]; decide)
    exact (show ∀ z : ZMod 2, z^5=2 → z=0 by decide) (f A) h
  · apply principal_of_prime_norm_member hI (x:=A^2-1) (hmem _ ?_) (by rw [norm_three]; decide)
    rw [map_sub,map_pow,map_one]
    exact (show ∀ z : ZMod 3, z^5=2 → z^2-1=0 by decide) (f A) h
  · apply principal_of_prime_norm_member hI (x:=A^2+1) (hmem _ ?_) (by rw [norm_five]; decide)
    rw [map_add,map_pow,map_one]
    exact (show ∀ z : ZMod 5, z^5=2 → z^2+1=0 by decide) (f A) h
  · apply principal_of_prime_norm_member hI (x:=A^3-1) (hmem _ ?_) (by rw [norm_seven]; decide)
    rw [map_sub,map_pow,map_one]
    exact (show ∀ z : ZMod 7, z^5=2 → z^3-1=0 by decide) (f A) h
  · exact ((show ∀ z : ZMod 11, z^5≠2 by decide) (f A) h).elim
  · apply principal_of_prime_norm_member hI (x:=A^4-A^2+1) (hmem _ ?_) (by rw [norm_thirteen]; decide)
    rw [map_add,map_sub,map_pow,map_pow,map_one]
    exact (show ∀ z : ZMod 13, z^5=2 → z^4-z^2+1=0 by decide) (f A) h

private theorem norm_nine {I : Ideal (𝓞 K)} (hI : I.IsPrime) (hI0 : I≠⊥)
    (hn : I.absNorm=9) (h3 : (3:𝓞 K) ∈ I) : Submodule.IsPrincipal I := by
  have he : Nat.card ((𝓞 K) ⧸ I) = 9 := by
    rw [← hn,Ideal.absNorm_of_ne_bot hI0,Submodule.cardQuot_apply]
  let : Finite ((𝓞 K) ⧸ I) := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite ((𝓞 K) ⧸ I)
  rw [Nat.card_eq_fintype_card] at he
  have : I.IsMaximal := hI.isMaximal hI0
  let := Ideal.Quotient.field I
  let f := Ideal.Quotient.mk I
  have hz : (3:((𝓞 K) ⧸ I))=0 := by
    simpa only [map_ofNat] using (show f 3=0 from Ideal.Quotient.eq_zero_iff_mem.mpr h3)
  have h := congrArg f A_relation
  simp only [map_pow,map_ofNat] at h
  have h9 := FiniteField.pow_card (f A)
  rw [he] at h9
  apply principal_of_prime_norm_member hI (x:=A^2-1) _ (by rw [norm_three]; decide)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f (A^2-1)=0
  rw [map_sub,map_pow,map_one]
  linear_combination ((f A)^5+2)*h - f A*h9 + hz

theorem small_prime_principal {I : Ideal (𝓞 K)} (hI : I.IsPrime) (hI0 : I≠⊥)
    (hn : I.absNorm≤15) : Submodule.IsPrincipal I := by
  have : I.IsMaximal := hI.isMaximal hI0
  obtain ⟨p,n,hnp,hpI,hp,hpn⟩ := Ideal.exists_prime_and_absNorm_eq_pow I
  by_cases h2 : p=2
  · subst p
    apply principal_of_prime_norm_member hI (x:=A) _ (by rw [norm_two]; decide)
    apply hI.mem_of_pow_mem (n:=5)
    rw [A_relation]
    simpa using hpI
  by_cases h1 : n=1
  · rw [h1,pow_one] at hpn
    exact principal_prime_degree hI hI0 p hp hpn (by omega)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hn2 : n=2 := by
    by_contra h
    have hh := (Nat.pow_le_pow_left hp3 3).trans (Nat.pow_le_pow_right hp.pos (show 3≤n by omega))
    omega
  subst n
  have hp3' : p=3 := by
    by_contra h
    have hh := Nat.pow_le_pow_left (show 4 ≤ p by omega) 2
    omega
  subst p
  exact norm_nine hI hI0 hpn (by simpa using hpI)

theorem real_places : nrRealPlaces K=1 := by
  classical
  have hlo : 0 < nrRealPlaces K := nrRealPlaces_pos_of_odd_finrank (by rw [degree]; decide)
  have hhi : nrRealPlaces K ≤ 1 := by
    apply Fintype.card_le_one_iff_subsingleton.mpr
    constructor
    intro v w
    have he : embedding_of_isReal v.prop = embedding_of_isReal w.prop := by
      apply AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _)
      change embedding_of_isReal v.prop a = embedding_of_isReal w.prop a
      apply (show Odd (5:ℕ) by decide).pow_injective
      dsimp only
      rw [← map_pow,← map_pow,a_relation,map_ofNat,map_ofNat]
    apply Subtype.ext
    apply embedding_injective K
    apply DFunLike.ext
    intro x
    rw [← embedding_of_isReal_apply v.prop,← embedding_of_isReal_apply w.prop,he]
  omega

theorem complex_places : nrComplexPlaces K=2 := by
  have hc := (card_add_two_mul_card_eq_rank K).trans degree
  rw [real_places] at hc
  omega

theorem minkowski_bound :
    (4/π)^2 * ((Nat.factorial 5:ℝ) / (5:ℝ)^5 * Real.sqrt |((50000:ℤ):ℝ)|) < 16 := by
  have hs : Real.sqrt 50000 < 224 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  norm_num [Nat.factorial]
  rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith only [hs, Real.pi_gt_three]

theorem quintic_pid : IsPrincipalIdealRing (𝓞 K) := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hI hN
  apply small_prime_principal hI (nonZeroDivisors.ne_zero I.prop)
  rw [degree,complex_places,discr_K] at hN
  have h : (Ideal.absNorm (I:Ideal (𝓞 K)) : ℝ) < 16 := hN.trans_lt minkowski_bound
  have h' : Ideal.absNorm (I:Ideal (𝓞 K)) < 16 := by exact_mod_cast h
  omega

end LargeFifteen.Quintic
end

/- QPlace -/
section
namespace LargeFifteen.Quintic
open Algebra

section
variable {O L : Type*} [CommRing O] [Field L]

theorem place (f : O →+* L) (hf : Function.Injective f) {p : O} (hp : Prime p) :
    ∃ B : ValuationSubring L, (∀ x : O, B.valuation (f x) ≤ 1) ∧ B.valuation (f p) < 1 := by
  let I := Ideal.span ({f.rangeRestrict p} : Set f.range)
  have hI : I ≠ ⊤ := by
    intro h
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp (Ideal.span_singleton_eq_top.mp h)
    obtain ⟨x,hx⟩ := f.rangeRestrict_surjective b
    rw [←hx,←map_mul] at hb
    apply hp.not_isUnit
    refine isUnit_iff_exists_inv.mpr ⟨x,hf ?_⟩
    rw [map_one]
    exact congrArg Subtype.val hb
  obtain ⟨B,hB,hC⟩ := I.image_subset_nonunits_valuationSubring hI
  refine ⟨B,fun x => (B.valuation_le_one_iff _).mpr (hB ⟨x,rfl⟩),?_⟩
  exact B.mem_nonunits_iff.mp (hC ⟨f.rangeRestrict p,Ideal.subset_span (Set.mem_singleton _),rfl⟩)

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] [IsDomain O] [IsPrincipalIdealRing O]
  {v : Valuation L Γ} {f : O →+* L} {p : O}

theorem val_one (hp : Prime p) (hv : ∀ x : O, v (f x) ≤ 1) (hpv : v (f p) < 1)
    {x : O} (h : ¬ p ∣ x) : v (f x) = 1 := by
  apply (hv x).eq_or_lt.resolve_right
  intro hx
  obtain ⟨a,b,hab⟩ := hp.coprime_iff_not_dvd.mpr h
  have hval := v.map_add (f (a*p)) (f (b*x))
  rw [←map_add,hab,map_one,map_one,map_mul,map_mul,map_mul,map_mul] at hval
  exact (not_lt_of_ge hval) (max_lt
    (lt_of_le_of_lt (mul_le_of_le_one_left' (hv a)) hpv)
    (lt_of_le_of_lt (mul_le_of_le_one_left' (hv b)) hx))

theorem val_pow (hp : Prime p) (hv : ∀ x : O, v (f x) ≤ 1) (hpv : v (f p) < 1)
    {x : O} (hx : x ≠ 0) : v (f x) = v (f p) ^ multiplicity p x := by
  obtain ⟨c,hc,h⟩ := (FiniteMultiplicity.of_prime_left hp hx).exists_eq_pow_mul_and_not_dvd
  conv => lhs; rw [hc,map_mul,map_pow,map_mul,map_pow,val_one hp hv hpv h,mul_one]

theorem val_power_even (hp : Prime p) (hf : Function.Injective f)
    (hv : ∀ x : O, v (f x) ≤ 1) (hpv : v (f p) < 1)
    {y a b : O} (hy : y ≠ 0) (hb : b ≠ 0)
    (he : v (f y) = (v (f a)/v (f b))^2) : Even (multiplicity p y) := by
  have hn (c : O) (hc : c ≠ 0) : v (f c) ≠ 0 :=
    v.ne_zero_iff.mpr (by intro h; apply hc; apply hf; rwa [map_zero])
  have ha : a ≠ 0 := by
    intro h
    apply hn y hy
    simpa [h] using he
  rw [div_pow,eq_div_iff (pow_ne_zero 2 (hn b hb)),val_pow hp hv hpv hy,
      val_pow hp hv hpv ha,val_pow hp hv hpv hb,←pow_mul,←pow_mul,←pow_add] at he
  have h := (pow_right_strictAnti₀ (lt_of_le_of_ne zero_le (hn p hp.ne_zero).symm) hpv).injective he
  rw [Nat.even_iff]
  omega
end

end LargeFifteen.Quintic
end

/- QParity -/
section
namespace LargeFifteen.Quintic

variable {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]

private theorem profile (v : Valuation L Γ) {a b c f g d x : L}
    (ha : v a = 1) (hb : v b ≤ 1) (hc : v c ≤ 1) (hf : v f ≤ 1) (hg : v g = 1)
    (hx : x ^ 2 = a * d ^ 5 + b * d ^ 4 + c * d ^ 3 + f * d ^ 2 + g * d) :
    (v d < 1 → v x ^ 2 = v d) ∧ (v d = 1 → v x ≤ 1) ∧ (1 < v d → v x ^ 2 = v d ^ 5) := by
  refine ⟨fun hd => ?_, fun hd => ?_, fun hd => ?_⟩
  · have lt (z : L) (hz : v z ≤ 1) (n : ℕ) (hn : n ≠ 0) : v (z * d ^ n) < 1 := by
      rw [v.map_mul, v.map_pow]
      exact (mul_le_of_le_one_left zero_le hz).trans_lt (pow_lt_one₀ zero_le hd hn)
    have hs : v (a * d ^ 4 + b * d ^ 3 + c * d ^ 2 + f * d ^ 1) < v g := by
      rw [hg]
      exact v.map_add_lt (v.map_add_lt (v.map_add_lt (lt a ha.le 4 (by decide))
        (lt b hb 3 (by decide))) (lt c hc 2 (by decide))) (lt f hf 1 (by decide))
    have hx' : x ^ 2 = (a * d ^ 4 + b * d ^ 3 + c * d ^ 2 + f * d ^ 1 + g) * d := by
      rw [hx]; ring
    rw [← v.map_pow, hx', v.map_mul, v.map_add_eq_of_lt_right hs, hg, one_mul]
  · apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) zero_le
    rw [one_pow, ← v.map_pow, hx]
    repeat' apply v.map_add_le
    all_goals simp only [v.map_mul, v.map_pow, hd, ha, hg, mul_one, one_pow]
    all_goals first | assumption | exact le_rfl
  · have lt (z : L) (hz : v z ≤ 1) (n : ℕ) (hn : n < 5) : v (z * d ^ n) < v d ^ 5 := by
      rw [v.map_mul, v.map_pow]
      exact (mul_le_of_le_one_left zero_le hz).trans_lt (pow_lt_pow_right₀ hd hn)
    have hs : v (b * d ^ 4 + c * d ^ 3 + f * d ^ 2 + g * d ^ 1) < v (a * d ^ 5) := by
      rw [v.map_mul a, v.map_pow, ha, one_mul]
      exact v.map_add_lt (v.map_add_lt (v.map_add_lt (lt b hb 4 (by decide))
        (lt c hc 3 (by decide))) (lt f hf 2 (by decide))) (lt g hg.le 1 (by decide))
    have hx' : x ^ 2 = a * d ^ 5 + (b * d ^ 4 + c * d ^ 3 + f * d ^ 2 + g * d ^ 1) := by
      rw [hx]; ring
    rw [← v.map_pow, hx', v.map_add_eq_of_lt_left hs, v.map_mul, ha, v.map_pow, one_mul]

private theorem small_unit (v : Valuation L Γ) {d e x y : L}
    (hd0 : d ≠ 0) (hd : v d < 1) (he : v e = 1) (hx : v x ^ 2 = v d) (hy : v y ≤ 1) :
    v (d * e) = v (e * x + d * y) ^ 2 := by
  have hlt : v d < v x := by
    apply lt_of_pow_lt_pow_left₀ 2 zero_le
    rw [hx, sq]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hd (v.pos_iff.mpr hd0)
  have hlt' : v (d * y) < v (e * x) := by
    rw [v.map_mul, v.map_mul, he, one_mul]
    exact (mul_le_of_le_one_right zero_le hy).trans_lt hlt
  rw [v.map_add_eq_of_lt_left hlt', v.map_mul, v.map_mul, he, mul_one, one_mul, hx]

private theorem fifth_cancel {a b : Γ} (ha : 1 < a) (hb : b ^ 2 = a ^ 5) :
    a = (b / a ^ 2) ^ 2 := by
  rw [div_pow, hb, ← pow_mul]
  apply (eq_div_iff (pow_ne_zero _ (zero_lt_one.trans ha).ne')).mpr
  exact (pow_succ' a 4).symm

private theorem large_unit (v : Valuation L Γ) {d e x y : L}
    (hd : 1 < v d) (he : v e = 1) (hx : v x ^ 2 = v d ^ 5) (hy : v y ≤ 1) :
    v (d * e) = (v (x + y) / v (d + e) ^ 2) ^ 2 := by
  have hlt : 1 < v x := by
    apply lt_of_pow_lt_pow_left₀ 2 zero_le
    rw [one_pow, hx]
    exact one_lt_pow₀ hd (by decide)
  rw [v.map_add_eq_of_lt_left (hy.trans_lt hlt), v.map_add_eq_of_lt_left (he.trans_lt hd),
    v.map_mul, he, mul_one]
  exact fifth_cancel hd hx

private theorem small_large (v : Valuation L Γ) {d e x y : L}
    (hd : v d < 1) (he : 1 < v e) (hx : v x ^ 2 = v d) (hy : v y ^ 2 = v e ^ 5) :
    v (d * e) = (v (x * y) / v (d + e) ^ 2) ^ 2 := by
  rw [v.map_add_eq_of_lt_right (hd.trans he), v.map_mul, v.map_mul, div_pow, mul_pow,
    hx, hy, ← pow_mul]
  apply (eq_div_iff (pow_ne_zero _ (zero_lt_one.trans he).ne')).mpr
  rw [mul_assoc, pow_succ' (v e) 4]

theorem parity (v : Valuation L Γ) {a b c f g d e x y : L}
    (ha : v a = 1) (hb : v b ≤ 1) (hc : v c ≤ 1) (hf : v f ≤ 1) (hg : v g = 1)
    (hx : x ^ 2 = a * d ^ 5 + b * d ^ 4 + c * d ^ 3 + f * d ^ 2 + g * d)
    (hy : y ^ 2 = a * e ^ 5 + b * e ^ 4 + c * e ^ 3 + f * e ^ 2 + g * e) :
    v (d * e) = v (x * y) ^ 2 ∨
    v (d * e) = (v (x * y) / v (d * e) ^ 2) ^ 2 ∨
    v (d * e) = (v (x * y) / v (d + e) ^ 2) ^ 2 ∨
    v (d * e) = v (e * x + d * y) ^ 2 ∨
    v (d * e) = (v (x + y) / v (d + e) ^ 2) ^ 2 ∨
    v (d * e) = 1 := by
  by_cases hd0 : d = 0
  · simp [hd0] at hx
    exact .inl (by simp [hd0, hx])
  by_cases he0 : e = 0
  · simp [he0] at hy
    exact .inl (by simp [he0, hy])
  obtain ⟨xd, xu, xl⟩ := profile v ha hb hc hf hg hx
  obtain ⟨ye, yu, yl⟩ := profile v ha hb hc hf hg hy
  rcases lt_trichotomy (v d) 1 with hd | hd | hd <;>
    rcases lt_trichotomy (v e) 1 with he | he | he
  · exact .inl (by rw [v.map_mul, v.map_mul, mul_pow, xd hd, ye he])
  · exact .inr (.inr (.inr (.inl (small_unit v hd0 hd he (xd hd) (yu he)))))
  · exact .inr (.inr (.inl (small_large v hd he (xd hd) (yl he))))
  · refine .inr (.inr (.inr (.inl ?_)))
    rw [mul_comm d e, add_comm]
    exact small_unit v he0 he hd (ye he) (xu hd)
  · exact .inr (.inr (.inr (.inr (.inr (by rw [v.map_mul, hd, he, mul_one])))))
  · refine .inr (.inr (.inr (.inr (.inl ?_))))
    rw [mul_comm d e, add_comm x y, add_comm d e]
    exact large_unit v he hd (yl he) (xu hd)
  · refine .inr (.inr (.inl ?_))
    rw [mul_comm d e, mul_comm x y, add_comm d e]
    exact small_large v he hd (ye he) (xl hd)
  · exact .inr (.inr (.inr (.inr (.inl (large_unit v hd he (xl hd) (yu he))))))
  · refine .inr (.inl (fifth_cancel ?_ ?_))
    · rw [v.map_mul]
      exact hd.trans_le (le_mul_of_one_le_right zero_le he.le)
    · rw [v.map_mul, v.map_mul, mul_pow, xl hd, yl he, mul_pow]

end LargeFifteen.Quintic
end

/- QOdd -/
section
open NumberField

namespace LargeFifteen.Quintic

private theorem lift_dvd {r : ℤ} {b y : 𝓞 K} (hr : Prime r)
    (hb : Prime b) (h : (r:𝓞 K) ∣ b^5)
    (hd : r ∣ Algebra.norm ℤ y) : b ∣ y := by
  obtain ⟨J,hJ,hu,hj⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm hr
    (Ideal.span {y}) (by rw [Ideal.absNorm_span_singleton,Int.dvd_natAbs]; exact hd)
  have hrJ : (r:𝓞 K) ∈ J := by
    have : r ∈ J.under ℤ := by rw [hu]; exact Ideal.subset_span (Set.mem_singleton _)
    exact this
  have hbJ : b ∈ J := hJ.isPrime.mem_of_pow_mem 5 (J.mem_of_dvd h hrJ)
  have hmax := ((Ideal.span_singleton_prime hb.ne_zero).mpr hb).isMaximal
    (Ideal.span_singleton_eq_bot.not.mpr hb.ne_zero)
  have hJb := hmax.eq_of_le hJ.ne_top ((J.span_singleton_le_iff_mem).mpr hbJ)
  apply Ideal.mem_span_singleton.mp
  rw [hJb]
  exact (Ideal.dvd_iff_le.mp hj) (Ideal.subset_span (Set.mem_singleton _))

private theorem norm_ramified {r : ℤ} {b p y : 𝓞 K} (hr : Prime r) (hn : Algebra.norm ℤ b=r)
    (hrb : (r:𝓞 K) ∣ b^5) (hp : Prime p) (hpr : p ∣ (r:𝓞 K)) (hy : y ≠ 0) :
    multiplicity r (Algebra.norm ℤ y) = multiplicity p y := by
  have hb : Prime b := by
    apply Ideal.prime_of_irreducible_absNorm_span
    rw [Ideal.absNorm_span_singleton,hn]
    exact (Int.prime_iff_natAbs_prime.mp hr).prime.irreducible
  have hpb := hp.dvd_of_dvd_pow (hpr.trans hrb)
  have hassoc := hp.irreducible.associated_of_dvd hb.irreducible hpb
  rw [multiplicity_eq_of_associated_left hassoc.symm]
  obtain ⟨z,hz,hnd⟩ := (FiniteMultiplicity.of_prime_left hb hy).exists_eq_pow_mul_and_not_dvd
  have hne : Algebra.norm ℤ y ≠ 0 := Algebra.norm_ne_zero_iff.mpr hy
  have he : Algebra.norm ℤ y = r ^ multiplicity b y * Algebra.norm ℤ z := by
    conv => lhs; rw [hz,map_mul,map_pow,hn]
  have hm : ¬ r ∣ Algebra.norm ℤ z := mt (lift_dvd hr hb hrb) hnd
  rw [he] at hne ⊢
  rw [multiplicity_mul hr (.of_prime_left hr hne),multiplicity_pow_self_of_prime hr,
    multiplicity_eq_zero_of_not_dvd hm,add_zero]

theorem even_bad {y p : 𝓞 K} (hy : y ≠ 0) (hn : IsSquare (Algebra.norm ℤ y)) (hp : Prime p)
    (hd : p ∣ 2 ∨ p ∣ 5) : Even (multiplicity p y) := by
  have h (r : ℤ) (hr : Prime r) : Even (multiplicity r (Algebra.norm ℤ y)) := by
    obtain ⟨a,ha⟩ := (isSquare_iff_exists_sq _).mp hn
    rw [ha,multiplicity_pow hr,two_mul]
    exact ⟨_,rfl⟩
  rcases hd with h2|h5
  · have ht : ((2:ℤ):𝓞 K) ∣ A^5 := by rw [A_relation]; norm_num
    rw [← norm_ramified Int.prime_two norm_two ht hp (by simpa using h2) hy]
    exact h _ Int.prime_two
  · have hf : ((5:ℤ):𝓞 K) ∣ (A^2+1)^5 := by
      rw [Int.cast_ofNat]
      refine ⟨A^8+2*A^6+2*A^4+A^2+1,?_⟩
      linear_combination (A^5+2)*A_relation
    have hp5 := Nat.prime_iff_prime_int.mp Nat.prime_five
    rw [← norm_ramified (show Prime (5:ℤ) by exact hp5) norm_five hf hp (by simpa using h5) hy]
    exact h _ hp5

private theorem extract {T : Type} [CommRing T] [IsDomain T] [UniqueFactorizationMonoid T]
    {y : T} (hy : y ≠ 0) (h : ∀ p : T, Prime p → Even (multiplicity p y)) :
    ∃ u z : T, IsUnit u ∧ y=u*z^2 := by
  have part {a b : T} (hc : IsRelPrime a b) (hab : a*b ≠ 0)
      (hh : ∀ p : T, Prime p → Even (multiplicity p (a*b))) :
      ∀ p : T, Prime p → Even (multiplicity p a) := by
    intro p hp
    by_cases ha : p ∣ a
    · have hb : ¬ p ∣ b := fun t => hp.not_isUnit (hc ha t)
      have he := hh p hp
      rwa [multiplicity_mul hp (.of_prime_left hp hab),
        multiplicity_eq_zero_of_not_dvd hb,add_zero] at he
    rw [multiplicity_eq_zero_of_not_dvd ha]
    exact ⟨0,rfl⟩
  induction y using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => contradiction
  | h1 hu => exact ⟨_,1,hu,by ring⟩
  | @hpr p i hp =>
    have hi := h p hp
    rw [multiplicity_pow_self_of_prime hp] at hi
    obtain ⟨j,rfl⟩ := hi
    exact ⟨1,p^j,isUnit_one,by rw [pow_add,one_mul,sq]⟩
  | @hcp a b hc ia ib =>
    obtain ⟨u,z,hu,hz⟩ := ia (left_ne_zero_of_mul hy) (part hc hy h)
    rw [mul_comm] at h hy
    obtain ⟨v,w,hv,hw⟩ := ib (left_ne_zero_of_mul hy) (part hc.symm hy h)
    exact ⟨u*v,z*w,hu.mul hv,by rw [hz,hw]; ring⟩

theorem associated_square {y : 𝓞 K} (hy : y ≠ 0)
    (h : ∀ p : 𝓞 K, Prime p → Even (multiplicity p y)) :
    ∃ u z : 𝓞 K, IsUnit u ∧ y=u*z^2 := by
  let _ := quintic_pid
  exact extract hy h

end LargeFifteen.Quintic
end

/- QUnits -/
section
open NumberField NumberField.InfinitePlace Module

namespace LargeFifteen.Quintic

noncomputable def e : 𝓞 K := A-1
noncomputable def f : 𝓞 K := A^2+A^3-1

noncomputable def E : (𝓞 K)ˣ := Units.mkOfMulEqOne e (A^4+A^3+A^2+A+1) (by
  unfold e
  linear_combination A_relation)
noncomputable def U : (𝓞 K)ˣ := Units.mkOfMulEqOne f (A^4-A^3+A^2-1) (by
  unfold f
  linear_combination A^2*A_relation)

theorem e_unit : IsUnit e := ⟨E,rfl⟩
theorem f_unit : IsUnit f := ⟨U,rfl⟩

theorem sq_parity {p q r s t : ℤ} (x : 𝓞 K)
    (h : (p:𝓞 K)+q*A+r*A^2+s*A^3+t*A^4=x^2) : 2∣q ∧ 2∣s := by
  obtain ⟨i,j,k,l,m,rfl⟩ := integralCoordinates x
  have h' := coordinates_unique A_relation
    (p:=p-(i^2+4*j*m+4*k*l)) (q:=q-2*(i*j+2*k*m+l^2))
    (r:=r-(2*i*k+j^2+4*l*m)) (s:=s-2*(i*l+j*k+m^2)) (t:=t-(2*i*m+2*j*l+k^2))
    (by
      push_cast
      linear_combination h + ((m:𝓞 K)^2*A^3+(2*k*m+l^2:𝓞 K)*A+
        (2*j*m+2*k*l:𝓞 K)+2*l*m*A^2)*A_relation)
  omega

private def SignedSq (z : 𝓞 K) := ∃ x : 𝓞 K, z=x^2 ∨ z= -(x^2)

private theorem non_square {p q r s t : ℤ} {z : 𝓞 K}
    (hz : z=(p:𝓞 K)+q*A+r*A^2+s*A^3+t*A^4) (ho : ¬2∣q ∨ ¬2∣s) : ¬SignedSq z := by
  rintro ⟨x,h|h⟩
  · have hs := sq_parity x (hz.symm.trans h)
    omega
  · have hs := sq_parity (p:= -p) (q:= -q) (r:= -r) (s:= -s) (t:= -t) x (by
      push_cast
      linear_combination hz-h)
    omega

private theorem independent :
    ¬SignedSq e ∧ ¬SignedSq f ∧ ¬SignedSq (e*f) := by
  refine ⟨non_square (p:= -1) (q:=1) (r:=0) (s:=0) (t:=0) ?_ (by decide),
    non_square (p:= -1) (q:=0) (r:=1) (s:=1) (t:=0) ?_ (by decide),
    non_square (p:=1) (q:= -1) (r:= -1) (s:=0) (t:=1) ?_ (by decide)⟩ <;>
    simp only [e,f,Int.cast_neg,Int.cast_one,Int.cast_zero] <;> ring

theorem unit_rank : NumberField.Units.rank K = 2 := by
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,real_places,complex_places]

private noncomputable def i₀ : Fin (NumberField.Units.rank K) := ⟨0,by rw [unit_rank]; decide⟩
private noncomputable def i₁ : Fin (NumberField.Units.rank K) := ⟨1,by rw [unit_rank]; decide⟩
private noncomputable def g := NumberField.Units.fundSystem K i₀
private noncomputable def h := NumberField.Units.fundSystem K i₁

private theorem unit_powers (x : (𝓞 K)ˣ) :
    ∃ a : ℤ × ℤ, x = g^a.1*h^a.2 ∨ x = -(g^a.1*h^a.2) := by
  obtain ⟨⟨z,c⟩,he,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K x
  have hset : (Finset.univ : Finset (Fin (NumberField.Units.rank K))) = {i₀,i₁} := by
    ext i
    have hi : i.val < 2 := i.isLt.trans_eq unit_rank
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,true_iff]
    change i.val=0 ∨ i.val=1
    omega
  change x = (z : (𝓞 K)ˣ) * ∏ i, NumberField.Units.fundSystem K i ^ c i at he
  rw [hset,Finset.prod_insert (by simp [i₀,i₁]),Finset.prod_singleton] at he
  refine ⟨(c i₀,c i₁),?_⟩
  have ho : Odd (finrank ℚ K) := by rw [degree]; decide
  rcases NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank ho z with hz|hz
  · left; simpa only [g,h,hz,one_mul] using he
  · right; simpa only [g,h,hz,neg_one_mul] using he

private noncomputable def expPair (x : (𝓞 K)ˣ) := (unit_powers x).choose
private noncomputable def tag (x : (𝓞 K)ˣ) : Fin 4 :=
  let a := expPair x
  ⟨(2*(a.1 % 2)+a.2 % 2).toNat, by omega⟩

private theorem same_tag {x y : (𝓞 K)ˣ} (he : tag x = tag y) :
    ∃ z : 𝓞 K, (x:𝓞 K) = y*z^2 ∨ (x:𝓞 K) = -(y*z^2) := by
  let a := expPair x
  let b := expPair y
  let i := (a.1-b.1)/2
  let j := (a.2-b.2)/2
  have hp : (2*(a.1 % 2)+a.2 % 2).toNat = (2*(b.1 % 2)+b.2 % 2).toNat := congrArg Fin.val he
  have hz : g^a.1*h^a.2 = g^b.1*h^b.2*(g^i*h^j)^2 := by
    rw [mul_pow, mul_mul_mul_comm, sq, sq, ← zpow_add, ← zpow_add, ← zpow_add, ← zpow_add,
      show b.1+(i+i)=a.1 by unfold i; omega, show b.2+(j+j)=a.2 by unfold j; omega]
  have hx : x=g^a.1*h^a.2 ∨ x= -(g^a.1*h^a.2) := (unit_powers x).choose_spec
  have hy : y=g^b.1*h^b.2 ∨ y= -(g^b.1*h^b.2) := (unit_powers y).choose_spec
  rw [hz] at hx
  refine ⟨↑(g^i*h^j),?_⟩
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> simp [hx,hy]

private theorem key_one {x : (𝓞 K)ˣ} (he : tag x = tag 1) : SignedSq (x:𝓞 K) := by
  obtain ⟨z,hz⟩ := same_tag he
  exact ⟨z, by simpa using hz⟩

private theorem key_prod {x y : (𝓞 K)ˣ} (he : tag x = tag y) :
    SignedSq ((x:𝓞 K)*(y:𝓞 K)) := by
  obtain ⟨z,hz⟩ := same_tag he
  refine ⟨(y:𝓞 K)*z,?_⟩
  rcases hz with hz|hz
  · left; rw [hz]; ring
  · right; rw [hz]; ring

private theorem key_cancel {x y : (𝓞 K)ˣ} (he : tag (x*y) = tag y) : SignedSq (x:𝓞 K) := by
  obtain ⟨z,hz⟩ := same_tag he
  rw [Units.val_mul,mul_comm] at hz
  have hy : (y:𝓞 K) ≠ 0 := y.ne_zero
  refine ⟨z,?_⟩
  rcases hz with hz|hz
  · exact .inl (mul_left_cancel₀ hy hz)
  · rw [← mul_neg] at hz
    exact .inr (mul_left_cancel₀ hy hz)

private theorem tag_cases (x : (𝓞 K)ˣ) :
    tag x=tag 1 ∨ tag x=tag E ∨ tag x=tag U ∨ tag x=tag (E*U) := by
  obtain ⟨he,hf,hef⟩ := independent
  have he1 : tag E ≠ tag 1 := fun h => he (key_one h)
  have hf1 : tag U ≠ tag 1 := fun h => hf (key_one h)
  have hef1 : tag (E*U) ≠ tag 1 := fun h => hef (key_one h)
  have hef2 : tag E ≠ tag U := fun h => hef (key_prod h)
  have hef3 : tag (E*U) ≠ tag U := fun h => he (key_cancel h)
  have hef4 : tag (E*U) ≠ tag E := fun h => hf (key_cancel (by rw [mul_comm]; exact h))
  have hcard : ({tag 1,tag E,tag U,tag (E*U)} : Finset (Fin 4)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [Finset.card_insert_of_notMem,Ne.symm he1,Ne.symm hf1,Ne.symm hef1,hef2,
      Ne.symm hef3,Ne.symm hef4]
  simpa only [Finset.mem_insert,Finset.mem_singleton] using
    (show tag x ∈ ({tag 1,tag E,tag U,tag (E*U)} : Finset (Fin 4)) by rw [hcard]; simp)

theorem unit_cases (x : 𝓞 K) (hu : IsUnit x) :
    ∃ z : 𝓞 K, x=z^2 ∨ x= -(z^2) ∨ x=e*z^2 ∨ x= -(e*z^2) ∨ x=f*z^2 ∨
      x= -(f*z^2) ∨ x=(e*f)*z^2 ∨ x= -((e*f)*z^2) := by
  obtain ⟨u,rfl⟩ := hu
  rcases tag_cases u with h|h|h|h
  · obtain ⟨z,hz⟩ := key_one h
    exact ⟨z, by tauto⟩
  · obtain ⟨z,hz⟩ := same_tag h
    change (u:𝓞 K) = e*z^2 ∨ (u:𝓞 K) = -(e*z^2) at hz
    exact ⟨z, by tauto⟩
  · obtain ⟨z,hz⟩ := same_tag h
    change (u:𝓞 K) = f*z^2 ∨ (u:𝓞 K) = -(f*z^2) at hz
    exact ⟨z, by tauto⟩
  · obtain ⟨z,hz⟩ := same_tag h
    change (u:𝓞 K) = (e*f)*z^2 ∨ (u:𝓞 K) = -((e*f)*z^2) at hz
    exact ⟨z, by tauto⟩

end LargeFifteen.Quintic
end

/- QEliminate -/
section
open NumberField
namespace LargeFifteen.Quintic

private theorem twist {y d z c : 𝓞 K} {p q r s t : ℤ}
    (hm : 2 ∣ y-c) (he : d*c=(p:𝓞 K)+q*A+r*A^2+s*A^3+t*A^4)
    (ho : ¬2∣q ∨ ¬2∣s) (hy : y=d*z^2 ∨ y= -(d*z^2)) : False := by
  obtain ⟨w,hw⟩ := dvd_mul_of_dvd_right hm d
  obtain ⟨i,j,k,l,m,rfl⟩ := integralCoordinates w
  have hdy : ((p+2*i:ℤ):𝓞 K)+((q+2*j:ℤ):𝓞 K)*A+((r+2*k:ℤ):𝓞 K)*A^2+
      ((s+2*l:ℤ):𝓞 K)*A^3+((t+2*m:ℤ):𝓞 K)*A^4 = d*y := by
    push_cast
    linear_combination -hw-he
  rcases hy with h|h
  · rw [h,← mul_assoc,← sq,← mul_pow] at hdy
    have hpar := sq_parity _ hdy
    omega
  · have hpar := sq_parity (p:= -(p+2*i)) (q:= -(q+2*j)) (r:= -(r+2*k))
      (s:= -(s+2*l)) (t:= -(t+2*m)) (d*z) (by
        rw [h] at hdy
        push_cast at hdy ⊢
        linear_combination -hdy)
    omega

private theorem norm_neg (x : 𝓞 K) : Algebra.norm ℤ (-x) = -Algebra.norm ℤ x := by
  have h1 : Algebra.norm ℤ (-1:𝓞 K)= -1 := by
    rw [show (-1:𝓞 K)=algebraMap ℤ (𝓞 K) (-1) by simp,Algebra.norm_algebraMap,
      RingOfIntegers.rank,degree]
    norm_num
  rw [← neg_one_mul x,map_mul,h1,neg_one_mul]

theorem eliminate_unit {y u z : 𝓞 K} {p q r : ℤ} (hu : IsUnit u) (he : y = u*z^2)
    (hm : 2 ∣ y-((p:𝓞 K)+q*A^2+r*A^4)) (hp : p % 2=1)
    (hn : 0 ≤ Algebra.norm ℤ y) : IsSquare y := by
  have he' {m : 𝓞 K} (hx : y=e*m^2 ∨ y= -(e*m^2)) : False := by
    apply twist (p:=2*r-p) (q:=p) (r:= -q) (s:=q) (t:= -r) hm _ (by omega) hx
    unfold e
    push_cast
    linear_combination (r:𝓞 K)*A_relation
  have hf' {m : 𝓞 K} (hx : y=f*m^2 ∨ y= -(f*m^2)) : False := by
    apply twist (p:=2*q-p) (q:=2*r) (r:=p-q+2*r) (s:=p) (t:=q-r) hm _ (by omega) hx
    unfold f
    push_cast
    linear_combination ((q:𝓞 K)+r*A^2+r*A)*A_relation
  have hef' {m : 𝓞 K} (hx : y=e*f*m^2 ∨ y= -(e*f*m^2)) : False := by
    apply twist (p:=p-2*r) (q:= -p+2*q-2*r) (r:= -p+q) (s:= -q+2*r) (t:=p-q+r) hm _ (by omega) hx
    unfold e f
    push_cast
    linear_combination ((r:𝓞 K)*A^3-r+A*(q-r))*A_relation
  obtain ⟨b,hb⟩ := unit_cases u hu
  rcases hb with h|h|h|h|h|h|h|h <;> rw [h] at he
  · exact ⟨b*z, by rw [he]; ring⟩
  · rw [neg_mul,← mul_pow] at he
    have hzero : Algebra.norm ℤ y = 0 := by
      rw [he,norm_neg,map_pow] at hn ⊢
      nlinarith [sq_nonneg (Algebra.norm ℤ (b*z))]
    rw [Algebra.norm_eq_zero_iff.mp hzero]
    exact ⟨0, by simp⟩
  · exact (he' (m:=b*z) (.inl (by rw [he,mul_pow,mul_assoc]))).elim
  · exact (he' (m:=b*z) (.inr (by rw [he,mul_pow,neg_mul,mul_assoc]))).elim
  · exact (hf' (m:=b*z) (.inl (by rw [he,mul_pow,mul_assoc]))).elim
  · exact (hf' (m:=b*z) (.inr (by rw [he,mul_pow,neg_mul,mul_assoc]))).elim
  · exact (hef' (m:=b*z) (.inl (by rw [he,mul_pow,mul_assoc (e*f)]))).elim
  · exact (hef' (m:=b*z) (.inr (by rw [he,mul_pow,neg_mul,mul_assoc (e*f)]))).elim

end LargeFifteen.Quintic
end
