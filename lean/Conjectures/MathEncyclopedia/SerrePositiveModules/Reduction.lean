import Conjectures.MathEncyclopedia.SerrePositiveModules.Additivity
import Conjectures.MathEncyclopedia.SerrePositiveModules.Cohen
import Conjectures.MathEncyclopedia.SerrePositiveModules.Diagonal

-- SPDX-License-Identifier: Apache-2.0
namespace SerrePositiveModulesAux

section
/-
Adapted for version 4.36 from lefttosolve2/open-math-agents (Apache-2.0)
proofs/SerreMultiplicityConjectures.intersectionMultiplicity_pos_of_equalCharacteristic.R1.H3.lean
Equal-characteristic proof credited to treybeathard-jpg, LordMike and peters.
Names expanded, declarations reorganized and universe levels generalized.
-/

universe u

/-!
The equicharacteristic Cohen structure theorem, Stacks Project, Tag 0C0S.

A residue-field section and minimal generators of the maximal ideal give a
surjection from a power-series ring. The dimension drop forced by any nonzero
kernel element makes this surjection injective.

In characteristic zero the residue field is separably generated over the
chosen subfield. In characteristic p we prove formal smoothness over the
prime field by lifting across square-zero ideals. The Frobenius map lifts
canonically. A maximal subring containing these lifts and mapping injectively
to the residue field must cover it, since a missing pth root extends the subring
by a field.
Adic completeness then lifts the residue-field identity through all powers of
the maximal ideal.
-/

-- Credit: @peters

namespace CohenDimension
open IsLocalRing

theorem one_variable (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ringKrullDim (PowerSeries R) = ringKrullDim R + 1 := by
  let P := PowerSeries R
  let c : P →+* R := PowerSeries.constantCoeff
  have ker : Ideal.span ({PowerSeries.X} : Set P) = RingHom.ker c := by
    ext f
    rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff,RingHom.mem_ker]
  have onto : Function.Surjective c := fun z => ⟨PowerSeries.C z,rfl⟩
  have eq : (P ⧸ Ideal.span ({PowerSeries.X} : Set P)) ≃+* R :=
    (Ideal.quotEquivOfEq ker).trans (RingHom.quotientKerEquivOfSurjective onto)
  have hx : PowerSeries.X ∈ maximalIdeal P := by
    change ¬ IsUnit (PowerSeries.X : PowerSeries R)
    rw [PowerSeries.isUnit_iff_constantCoeff,PowerSeries.constantCoeff_X]
    exact not_isUnit_zero
  have h := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (R := P) (x := PowerSeries.X) MvPowerSeries.X_mem_nonZeroDivisors hx
  rw [ringKrullDim_eq_of_ringEquiv eq] at h
  exact h.symm

theorem power_series_dimension (K : Type*) [Field K] (n : ℕ) :
    ringKrullDim (MvPowerSeries (Fin n) K) = n := by
  induction n with
  | zero =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) K).toRingEquiv]
    simp
  | succ n ih =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv K n).toRingEquiv,one_variable,ih]
    simp

theorem bijective_of_dim {K S : Type*} [Field K] [CommRing S] (n : ℕ)
    (f : MvPowerSeries (Fin n) K →+* S) (hf : Function.Surjective f)
    (dimS : ringKrullDim S=n) : Function.Bijective f := by
  refine ⟨?_,hf⟩
  apply (RingHom.injective_iff_ker_eq_bot f).2
  apply le_antisymm _ bot_le
  intro x hx
  change x=0
  by_contra ne
  have a := ringKrullDim_succ_le_of_surjective f hf (mem_nonZeroDivisors_of_ne_zero ne) hx
  rw [dimS,power_series_dimension] at a
  exact (show ¬ ((n:WithBot ℕ∞)+1 ≤ n) by exact_mod_cast (Nat.not_succ_le_self n)) a

end CohenDimension

namespace CohenExtend

theorem transition {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ} (h : m≤n)
    (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I h (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  have cast (j : ℕ) : I^j • (⊤ : Ideal R) ≤ I^j := by simp [smul_eq_mul]
  rw [← AdicCompletion.factor_eval_eq_evalₐ I x (cast n),← AdicCompletion.factor_eval_eq_evalₐ I x (cast m)]
  have pr : AdicCompletion.transitionMap I R h ((AdicCompletion.eval I R n) x)=(AdicCompletion.eval I R m) x :=
    AdicCompletion.transitionMap_comp_eval_apply I R h x
  rw [← pr]
  generalize AdicCompletion.eval I R n x = z
  obtain ⟨r,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rfl

theorem extend {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R) (J : Ideal S)
    [IsAdicComplete J S] (f : R →+* S) (incl : I.map f ≤ J) :
    ∃ g : AdicCompletion I R →+* S, ∀ r, g (AdicCompletion.of I R r)=f r := by
  have inclP (n : ℕ) : I^n ≤ (J^n).comap f := by
    rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
    gcongr
  let q n := Ideal.quotientMap (J^n) f (inclP n)
  let stage n := (q n).comp (AdicCompletion.evalₐ I n).toRingHom
  have compat {m n : ℕ} (h : m≤n) : (Ideal.Quotient.factorPow J h).comp (stage n)=stage m := by
    apply RingHom.ext
    intro x
    change Ideal.Quotient.factorPow J h (q n (AdicCompletion.evalₐ I n x))=q m (AdicCompletion.evalₐ I m x)
    rw [← transition I h x]
    generalize AdicCompletion.evalₐ I n x = z
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  let g := IsAdicComplete.liftRingHom J stage @compat
  have eq : (fun r => g (AdicCompletion.of I R r))=fun r => f r := by
    apply IsHausdorff.funext' J
    intro n r
    rw [IsAdicComplete.mk_liftRingHom J stage @compat]
    change q n (AdicCompletion.evalₐ I n (AdicCompletion.of I R r))=_
    rw [AdicCompletion.evalₐ_of]
    rfl
  exact ⟨g,congrFun eq⟩

end CohenExtend

namespace CohenPresentation

theorem series_map {K S : Type*} [Field K] [CommRing S] (J : Ideal S) [IsAdicComplete J S]
    (s : K →+* S) (res : Function.Surjective ((Ideal.Quotient.mk J).comp s))
    {n : ℕ} (x : Fin n → S) (span : Ideal.span (Set.range x)=J) :
    ∃ F : MvPowerSeries (Fin n) K →+* S, Function.Surjective F := by
  classical
  let P := MvPolynomial (Fin n) K
  let I : Ideal P := MvPolynomial.idealOfVars (Fin n) K
  let f : P →+* S := MvPolynomial.eval₂Hom s x
  have px (i:Fin n) : f (MvPolynomial.X i)=x i := MvPolynomial.eval₂Hom_X' s x i
  have pc (a:K) : f (MvPolynomial.C a)=s a := MvPolynomial.eval₂Hom_C s x a
  have sub : I.map f = J := by
    change (Ideal.span (Set.range MvPolynomial.X)).map f=J
    rw [Ideal.map_span,← Set.range_comp]
    simpa only [Function.comp_def,px] using span
  obtain ⟨g,hg⟩ := CohenExtend.extend I J f sub.le
  let F : MvPowerSeries (Fin n) K →+* S := g.comp (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) K).toRingHom
  have pol (p:P) : F (p : MvPowerSeries (Fin n) K)=f p := by
    change g (MvPowerSeries.toAdicCompletion _ _ (p : MvPowerSeries (Fin n) K))=f p
    rw [MvPowerSeries.toAdicCompletion_coe]
    exact hg p
  have vars (i:Fin n) : F (MvPowerSeries.X i)=x i := by simpa only [MvPolynomial.coe_X,px] using pol (MvPolynomial.X i)
  have coeff (a:K) : F (MvPowerSeries.C a)=s a := by simpa only [MvPolynomial.coe_C,pc] using pol (MvPolynomial.C a)
  let V := Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K))
  have image : V.map F=J := by
    dsimp only [V]
    rw [Ideal.map_span,← Set.range_comp]
    simpa only [Function.comp_def,vars] using span
  have : IsHausdorff (V.map F) S := image ▸ (inferInstance : IsHausdorff J S)
  refine ⟨F,surjective_of_mk_map_comp_surjective (I:=V) F ?_⟩
  rw [image]
  intro y
  obtain ⟨a,ha⟩ := res y
  exact ⟨MvPowerSeries.C a, by simpa only [RingHom.comp_apply,coeff] using ha⟩

theorem from_coefficients (S : Type u) [CommRing S] [IsRegularLocalRing S]
    [IsAdicComplete (IsLocalRing.maximalIdeal S) S] (K : Type u) [Field K]
    (s : K →+* S) (surj : Function.Surjective ((IsLocalRing.residue S).comp s)) :
    ∃ n : ℕ, Nonempty (MvPowerSeries (Fin n) K ≃+* S) := by
  classical
  let m := IsLocalRing.maximalIdeal S
  obtain ⟨b,hcard,hgen⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank (p:=m) m.fg_of_isNoetherianRing
  let e : b ≃ Fin b.card := b.equivFin
  let x (i : Fin b.card) : S := (e.symm i).val
  have range_eq : Set.range x = (b:Set S) := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact (e.symm i).property
    · intro hy
      exact ⟨e ⟨y,hy⟩, by simp [x]⟩
  have gen : Ideal.span (Set.range x)=m := range_eq ▸ hgen
  have dim : ringKrullDim S = b.card := by
    rw [IsRegularLocalRing.spanFinrank_maximalIdeal (R:=S) |>.symm]
    exact_mod_cast hcard.symm
  obtain ⟨F,onto⟩ := series_map m s surj x gen
  exact ⟨b.card,⟨RingEquiv.ofBijective F (CohenDimension.bijective_of_dim b.card F onto dim)⟩⟩

end CohenPresentation

namespace CohenFields
open IsLocalRing

theorem characteristic_zero_smooth (k L : Type*) [Field k] [Field L] [Algebra k L] [CharZero k] :
    Algebra.FormallySmooth k L := by
  obtain ⟨t,basis⟩ := exists_isTranscendenceBasis k L
  let E := IntermediateField.adjoin k (Set.range ((↑) : t → L))
  have : Algebra.IsAlgebraic E L := basis.isAlgebraic_field
  have : Algebra.IsSeparable E L := inferInstance
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable basis.1

theorem section_of_smooth (S : Type u) [CommRing S] [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (k : Type*) [Field k] [Algebra k S] [Algebra.FormallySmooth k (ResidueField S)] :
    ∃ s : ResidueField S →+* S, Function.Surjective ((residue S).comp s) := by
  let m := maximalIdeal S
  let f : ResidueField S →ₐ[k] S ⧸ m := AlgHom.id k _
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  refine ⟨g.toRingHom,fun x => ⟨x,?_⟩⟩
  exact DFunLike.congr_fun hg x

end CohenFields

namespace CohenSmoothCases
open IsLocalRing

theorem smooth_case (S : Type u) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (k : Type*) [Field k] [Algebra k S] [Algebra.FormallySmooth k (ResidueField S)] :
    ∃ n : ℕ, Nonempty (MvPowerSeries (Fin n) (ResidueField S) ≃+* S) := by
  obtain ⟨s,hs⟩ := CohenFields.section_of_smooth S k
  exact CohenPresentation.from_coefficients S (ResidueField S) s hs

theorem characteristic_zero (S : Type u) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (k : Type*) [Field k] [CharZero k] [Algebra k S] :
    ∃ n : ℕ, Nonempty (MvPowerSeries (Fin n) (ResidueField S) ≃+* S) := by
  have := CohenFields.characteristic_zero_smooth k (ResidueField S)
  exact smooth_case S k
end CohenSmoothCases

namespace CohenFrobenius
variable {p : ℕ} [Fact p.Prime] {B K : Type*} [CommRing B] [Field K] [CharP B p] [CharP K p]

theorem base_lift (π : B →+* K) (onto : Function.Surjective π)
    (kill : ∀ b : B, π b=0 → b^p=0) :
    ∃ σ : K →+* B, (∀ b, σ (π b)=b^p) ∧ ∀ k, π (σ k)=k^p := by
  have hk : RingHom.ker π ≤ RingHom.ker (frobenius B p) := fun b hb => kill b hb
  let a := Ideal.Quotient.lift (RingHom.ker π) (frobenius B p) hk
  let σ := a.comp (RingHom.quotientKerEquivOfSurjective onto).symm.toRingHom
  have power (b:B) : σ (π b)=b^p := by
    change a ((RingHom.quotientKerEquivOfSurjective onto).symm (π b)) = _
    rw [RingHom.quotientKerEquivOfSurjective_symm_apply]
    rfl
  refine ⟨σ,power,?_⟩
  intro k
  obtain ⟨b,rfl⟩ := onto k
  rw [power,map_pow]

theorem maximum_range (π : B →+* K) (σ : K →+* B) (back : ∀ k, π (σ k)=k^p) :
    ∃ E : Subring B, σ.range ≤ E ∧ Set.InjOn π E ∧
      ∀ D : Subring B, E ≤ D → Set.InjOn π D → D ≤ E := by
  classical
  let family := {D : Subring B | Set.InjOn π D}
  have good : σ.range ∈ family := by
    rintro u ⟨a,rfl⟩ v ⟨b,rfl⟩ eq
    rw [back,back] at eq
    exact congrArg σ ((frobenius_inj K p) eq)
  have chain_bound (c : Set (Subring B)) (hc : c ⊆ family) (chain : IsChain (· ≤ ·) c)
      (y : Subring B) (hy : y ∈ c) : ∃ U ∈ family, ∀ z ∈ c, z ≤ U := by
    refine ⟨sSup c,?_,fun z hz => le_sSup hz⟩
    intro u hu v hv eq
    obtain ⟨D,hD,huD⟩ := (Subring.mem_sSup_of_directedOn ⟨y,hy⟩ chain.directedOn).1 hu
    obtain ⟨F,hF,hvF⟩ := (Subring.mem_sSup_of_directedOn ⟨y,hy⟩ chain.directedOn).1 hv
    obtain ⟨G,hG,DG,FG⟩ := chain.directedOn D hD F hF
    exact (hc hG) (DG huD) (FG hvF) eq
  obtain ⟨E,hbase,maximal⟩ := zorn_le_nonempty₀ family chain_bound σ.range good
  exact ⟨E,hbase,maximal.1,fun D hD hi => maximal.2 hi hD⟩

theorem subring_field (π : B →+* K) (σ : K →+* B) (power : ∀ b, σ (π b)=b^p)
    (E : Subring B) (base : σ.range ≤ E) (inj : Set.InjOn π E) : IsField E := by
  have : Nontrivial B := π.domain_nontrivial
  refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩
  intro a ha
  have nonzero : π a.val ≠ 0 := by
    intro h
    apply ha
    exact Subtype.ext (inj a.property E.zero_mem (h.trans π.map_zero.symm))
  let inv : E := ⟨σ (π a.val)⁻¹,base ⟨_,rfl⟩⟩
  refine ⟨a^(p-1)*inv,?_⟩
  apply Subtype.ext
  change a.val*(a.val^(p-1)*σ (π a.val)⁻¹) = 1
  have hp := (Fact.out : p.Prime).one_le
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hp,← power,← map_mul,mul_inv_cancel₀ nonzero,map_one]

end CohenFrobenius

namespace CohenAdjoin
open Polynomial

theorem section_char_p {p : ℕ} [Fact p.Prime] {B K : Type*} [CommRing B] [Field K]
    [CharP B p] [CharP K p] (π : B →+* K) (onto : Function.Surjective π)
    (kill : ∀ b : B, π b=0 → b^p=0) :
    ∃ s : K →+* B, ∀ x, π (s x)=x := by
  classical
  obtain ⟨σ,power,back⟩ := CohenFrobenius.base_lift π onto kill
  obtain ⟨E,base,inj,maximal⟩ := CohenFrobenius.maximum_range π σ back
  letI := (CohenFrobenius.subring_field π σ power E base inj).toField
  let h : E →+* K := π.comp E.subtype
  have ontoE : Function.Surjective h := by
    intro x
    by_contra! missing
    obtain ⟨b,hb⟩ := onto x
    let c : E := ⟨σ x, base ⟨_,rfl⟩⟩
    let P : E[X] := X^p - C c
    have irreducible : Irreducible P := by
      apply (irreducible_X_pow_sub_C_iff_of_prime (Fact.out : p.Prime)).2
      intro y hy
      have he := congrArg h hy
      rw [map_pow] at he
      have hc : h c=x^p := back x
      rw [hc] at he
      exact missing y ((frobenius_inj K p) he)
    have : Fact (Irreducible P) := ⟨irreducible⟩
    have rootValue : P.eval₂ E.subtype b = 0 := by
      change (X^p-C c).eval₂ E.subtype b=0
      simp only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero]
      change b^p=σ x
      rw [← hb,power]
    let e : AdjoinRoot P →+* B := AdjoinRoot.lift E.subtype b rootValue
    have contains : E ≤ e.range := by
      intro a ha
      refine ⟨AdjoinRoot.of P ⟨a,ha⟩,?_⟩
      exact AdjoinRoot.lift_of (i:=E.subtype) (x:=⟨a,ha⟩) rootValue
    have faithful : Set.InjOn π e.range := by
      rintro a ⟨u,rfl⟩ d ⟨v,rfl⟩ eq
      exact congrArg e ((π.comp e).injective eq)
    have belongs : b ∈ E := maximal e.range contains faithful ⟨AdjoinRoot.root P,AdjoinRoot.lift_root rootValue⟩
    exact missing ⟨b,belongs⟩ hb
  let iso := RingEquiv.ofBijective h ⟨h.injective,ontoE⟩
  exact ⟨E.subtype.comp iso.symm.toRingHom,fun x => iso.apply_symm_apply x⟩

end CohenAdjoin

namespace CohenPositive

theorem formally_smooth (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [Algebra (ZMod p) K] :
    Algebra.FormallySmooth (ZMod p) K := by
  classical
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro B _ _ I square f
  rcases subsingleton_or_nontrivial B with trivial | nontrivial
  · let g : K →ₐ[ZMod p] B :=
      { toFun := fun _ => 0
        map_zero' := rfl
        map_one' := Subsingleton.elim _ _
        map_add' := fun _ _ => Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _
        commutes' := fun _ => Subsingleton.elim _ _ }
    refine ⟨g,AlgHom.ext fun _ => ?_⟩
    exact Subsingleton.elim _ _
  have : CharP B p := charP_of_injective_algebraMap (algebraMap (ZMod p) B).injective p
  let left := (Ideal.Quotient.mk I).comp (RingHom.fst B K)
  let right := f.toRingHom.comp (RingHom.snd B K)
  let A := left.eqLocus right
  have : CharP (B × K) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (B × K)).injective p
  have : CharP A p := A.subtype.charP Subtype.val_injective p
  let π : A →+* K := (RingHom.snd B K).comp A.subtype
  have relation (v:A) : Ideal.Quotient.mk I v.val.1=f v.val.2 := v.property
  have onto : Function.Surjective π := by
    intro k
    obtain ⟨b,h⟩ := Ideal.Quotient.mk_surjective (f k)
    exact ⟨⟨(b,k),h⟩,rfl⟩
  have kill (v:A) (hv : π v=0) : v^p=0 := by
    have second : v.val.2=0 := hv
    have ideal : v.val.1 ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [relation,second,map_zero]
    have powered : v.val.1^p ∈ I^p := Ideal.pow_mem_pow ideal p
    have reduced := (Ideal.pow_le_pow_right (I:=I) (Fact.out : p.Prime).two_le) powered
    rw [square] at reduced
    apply Subtype.ext
    apply Prod.ext
    · exact reduced
    · change v.val.2^p=0
      rw [second,zero_pow (Fact.out : p.Prime).ne_zero]
  obtain ⟨s,section_eq⟩ := CohenAdjoin.section_char_p π onto kill
  let gR : K →+* B := (RingHom.fst B K).comp (A.subtype.comp s)
  have coefficients : gR.comp (algebraMap (ZMod p) K)=algebraMap (ZMod p) B := Subsingleton.elim _ _
  let g : K →ₐ[ZMod p] B := { gR with commutes' := DFunLike.congr_fun coefficients }
  refine ⟨g,AlgHom.ext fun z => ?_⟩
  change Ideal.Quotient.mk I (s z).val.1=f z
  rw [relation]
  exact congrArg f (section_eq z)

end CohenPositive

open IsLocalRing

theorem Serre.equal_characteristic_presentation (S : Type u) [CommRing S]
    [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S] (k : Type*)
    [Field k] [Algebra k S] :
    ∃ n : ℕ, Nonempty (MvPowerSeries (Fin n) (ResidueField S) ≃+* S) := by
  obtain ⟨p,char_k⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with prime | rfl
  · have : Fact p.Prime := ⟨prime⟩
    letI : Algebra (ZMod p) S := ((algebraMap k S).comp (ZMod.castHom (dvd_refl p) k)).toAlgebra
    have := CohenPositive.formally_smooth p (ResidueField S)
    obtain ⟨n,e⟩ := CohenSmoothCases.smooth_case S (ZMod p)
    exact ⟨n,e⟩
  · have : CharZero k := CharP.charP_to_charZero k
    obtain ⟨n,e⟩ := CohenSmoothCases.characteristic_zero S k
    exact ⟨n,e⟩
end

section
/-
Adapted for version 4.36 from lefttosolve2/open-math-agents (Apache-2.0)
reductions/SerreMultiplicityConjectures.intersectionMultiplicity_pos_of_unramified.R1.lean
Reduction credited to treybeathard-jpg. Adapted to arbitrary ambient rings and universes.
The series shift also uses the equal-characteristic proof H4 from treybeathard-jpg, LordMike and peters.
-/

universe u
open IsLocalRing CategoryTheory TensorProduct

namespace Serre

lemma ringEquiv_transport
    (T S : Type u) [CommRing T] [IsRegularLocalRing T] [CommRing S] [IsRegularLocalRing S]
    (e : T ≃+* S)
    (M₁ N₁ : Type u) [AddCommGroup M₁] [Module S M₁] [Module.Finite S M₁]
    [AddCommGroup N₁] [Module S N₁] [Module.Finite S N₁]
    (hfin : IsFiniteLength S (M₁ ⊗[S] N₁))
    :
    ∃ (M₂ N₂ : Type u) (_ : AddCommGroup M₂) (_ : Module T M₂) (_ : Module.Finite T M₂)
      (_ : AddCommGroup N₂) (_ : Module T N₂) (_ : Module.Finite T N₂),
      IsFiniteLength T (M₂ ⊗[T] N₂) ∧
      (Module.supportDim S M₁ + Module.supportDim S N₁ = ringKrullDim S →
        Module.supportDim T M₂ + Module.supportDim T N₂ = ringKrullDim T) ∧
      intersectionMultiplicity S M₁ N₁ = intersectionMultiplicity T M₂ N₂ := by
  let _ : Algebra T S := e.toRingHom.toAlgebra
  have hlocal : IsLocalHom (algebraMap T S) := by
    constructor
    intro x hx
    have hinv : IsUnit (e.symm (e x)) := hx.map e.symm.toRingHom
    rwa [e.symm_apply_apply] at hinv
  have hmax : (maximalIdeal T).map (algebraMap T S) = maximalIdeal S :=
    IsLocalRing.map_ringEquiv_maximalIdeal e
  have hflat : Module.Flat T S := by
    have eTS : T ≃ₗ[T] S := {
      toFun := e
      invFun := e.symm
      left_inv := e.symm_apply_apply
      right_inv := e.apply_symm_apply
      map_add' := e.map_add
      map_smul' := fun t x => by change e (t * x) = e t * e x; exact e.map_mul t x
    }
    exact Module.Flat.of_linearEquiv eTS.symm
  -- Restrict scalars of M₁ and N₁ along e : T →+* S
  let M₂ : Type u := M₁
  let N₂ : Type u := N₁
  let _ : AddCommGroup M₂ := inferInstanceAs (AddCommGroup M₁)
  let _ : AddCommGroup N₂ := inferInstanceAs (AddCommGroup N₁)
  let _ : Module T M₂ := Module.compHom M₁ e.toRingHom
  let _ : Module T N₂ := Module.compHom N₁ e.toRingHom
  have hfinM₂ : Module.Finite T M₂ := by
    obtain ⟨s, hs⟩ := ‹Module.Finite S M₁›
    refine ⟨s, ?_⟩
    rw [eq_top_iff]
    intro m _
    have hm : m ∈ Submodule.span S (s : Set M₁) := by rw [hs]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · intro x hx; exact Submodule.subset_span hx
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      have hsm : r • x = (e.symm r) • (x : M₂) := by
        change r • x = e (e.symm r) • x; rw [e.apply_symm_apply]
      rw [hsm]
      exact Submodule.smul_mem _ _ hx
  have hfinN₂ : Module.Finite T N₂ := by
    obtain ⟨s, hs⟩ := ‹Module.Finite S N₁›
    refine ⟨s, ?_⟩
    rw [eq_top_iff]
    intro m _
    have hm : m ∈ Submodule.span S (s : Set N₁) := by rw [hs]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · intro x hx; exact Submodule.subset_span hx
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      have hsm : r • x = (e.symm r) • (x : N₂) := by
        change r • x = e (e.symm r) • x; rw [e.apply_symm_apply]
      rw [hsm]
      exact Submodule.smul_mem _ _ hx
  let mkEquiv : ∀ (X : Type u) [AddCommGroup X] [Module S X],
      let _ : Module T X := Module.compHom X e.toRingHom
      S ⊗[T] X ≃ₗ[S] X := fun X _ _ => by
    let _ : Module T X := Module.compHom X e.toRingHom
    let _ : IsScalarTower T S X := {
      smul_assoc := fun t s x => by
        change (e t * s) • x = e t • s • x
        exact mul_smul (e t) s x
    }
    let fwd : S ⊗[T] X →ₗ[S] X :=
      AlgebraTensorModule.lift
        { toFun := fun s =>
            { toFun := fun x => s • x
              map_add' := smul_add s
              map_smul' := fun t x => by
                change s • (e t • x) = e t • (s • x)
                rw [smul_comm] }
          map_add' := fun s₁ s₂ => LinearMap.ext fun x => add_smul s₁ s₂ x
          map_smul' := fun s₁ s₂ => LinearMap.ext fun x => mul_smul s₁ s₂ x }
    let bwd : X →ₗ[S] S ⊗[T] X :=
      { toFun := fun x => (1 : S) ⊗ₜ[T] x
        map_add' := fun x y => TensorProduct.tmul_add 1 x y
        map_smul' := fun s x => by
          have h1 : (1 : S) ⊗ₜ[T] (s • x) = (1 : S) ⊗ₜ[T] ((e.symm s) • x) := by
            congr 1; change s • x = e (e.symm s) • x; rw [e.apply_symm_apply]
          rw [h1, ← TensorProduct.smul_tmul]
          change (e (e.symm s) * 1) ⊗ₜ[T] x = (s * 1) ⊗ₜ[T] x
          rw [e.apply_symm_apply] }
    refine LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun x => ?_) (LinearMap.ext fun z => ?_)
    · change (1 : S) • x = x; exact one_smul S x
    · induction z using TensorProduct.induction_on with
      | zero => simp
      | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂]
      | tmul s x =>
        change (1 : S) ⊗ₜ[T] (s • x) = s ⊗ₜ[T] x
        have h1 : (1 : S) ⊗ₜ[T] (s • x) = (1 : S) ⊗ₜ[T] ((e.symm s) • x) := by
          congr 1; change s • x = e (e.symm s) • x; rw [e.apply_symm_apply]
        rw [h1, ← TensorProduct.smul_tmul]
        change (e (e.symm s) * 1) ⊗ₜ[T] x = s ⊗ₜ[T] x
        rw [e.apply_symm_apply, mul_one]
  let eM : S ⊗[T] M₂ ≃ₗ[S] M₁ := mkEquiv M₁
  let eN : S ⊗[T] N₂ ≃ₗ[S] N₁ := mkEquiv N₁
  have hfinT : IsFiniteLength T (M₂ ⊗[T] N₂) :=
    (flat_baseChange_isFiniteLength_tensor_iff T S hmax M₂ N₂ M₁ N₁ eM eN).mp hfin
  have hinterT : intersectionMultiplicity S M₁ N₁ = intersectionMultiplicity T M₂ N₂ :=
    flat_baseChange_interMult T S hmax M₂ N₂ M₁ N₁ eM eN
  have hdimM : Module.supportDim T M₂ = Module.supportDim S M₁ := by
    rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator,
      Module.supportDim_eq_ringKrullDim_quotient_annihilator]
    have hann : Module.annihilator S M₁ = (Module.annihilator T M₂).map e.toRingHom := by
      change Module.annihilator S M₁ = (Module.annihilator T M₂).map (algebraMap T S)
      rw [← annihilator_baseChange T S M₂]
      ext s
      simp only [Module.mem_annihilator]
      constructor
      · intro h x; apply eM.injective; rw [map_smul, map_zero]; exact h (eM x)
      · intro h y; obtain ⟨x, rfl⟩ := eM.surjective y; rw [← map_smul, h x, map_zero]
    exact ringKrullDim_eq_of_ringEquiv
      (Ideal.quotientEquiv (Module.annihilator T M₂) (Module.annihilator S M₁) e hann)
  have hdimN : Module.supportDim T N₂ = Module.supportDim S N₁ := by
    rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator,
      Module.supportDim_eq_ringKrullDim_quotient_annihilator]
    have hann : Module.annihilator S N₁ = (Module.annihilator T N₂).map e.toRingHom := by
      change Module.annihilator S N₁ = (Module.annihilator T N₂).map (algebraMap T S)
      rw [← annihilator_baseChange T S N₂]
      ext s
      simp only [Module.mem_annihilator]
      constructor
      · intro h x; apply eN.injective; rw [map_smul, map_zero]; exact h (eN x)
      · intro h y; obtain ⟨x, rfl⟩ := eN.surjective y; rw [← map_smul, h x, map_zero]
    exact ringKrullDim_eq_of_ringEquiv
      (Ideal.quotientEquiv (Module.annihilator T N₂) (Module.annihilator S N₁) e hann)
  have hdimT (hdim : Module.supportDim S M₁ + Module.supportDim S N₁ = ringKrullDim S) :
      Module.supportDim T M₂ + Module.supportDim T N₂ = ringKrullDim T := by
    rw [hdimM, hdimN, hdim, ringKrullDim_eq_of_ringEquiv e]
  exact ⟨M₂, N₂, inferInstance, inferInstance, hfinM₂, inferInstance, inferInstance, hfinN₂,
    hfinT, hdimT, hinterT⟩

noncomputable def iteratedSeriesShift (K : Type u) [CommRing K] :
    ∀ n : ℕ, IterPS (PowerSeries K) n ≃+* IterPS K (n+1)
  | 0 => RingEquiv.refl _
  | n+1 => powerSeriesMapEquiv (iteratedSeriesShift K n)

def Positive (R : Type u) [CommRing R] [IsRegularLocalRing R] : Prop :=
  ∀ (M N : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N],
    IsFiniteLength R (M ⊗[R] N) →
    Module.supportDim R M + Module.supportDim R N = ringKrullDim R →
    0 < intersectionMultiplicity R M N

theorem positive_of_ringEquiv {R S : Type u} [CommRing R] [IsRegularLocalRing R]
    [CommRing S] [IsRegularLocalRing S] (e : R ≃+* S) (hR : Positive R) : Positive S := by
  intro M N _ _ _ _ _ _ ht hd
  obtain ⟨M', N', _, _, _, _, _, _, ht', hd', heq⟩ :=
    ringEquiv_transport R S e M N ht
  rw [heq]
  exact hR M' N' ht' (hd' hd)

theorem strong_of_ringEquiv {R S : Type u} [CommRing R] [IsRegularLocalRing R]
    [CommRing S] [IsRegularLocalRing S] (e : R ≃+* S) (hR : Strong R) : Strong S := by
  intro M N _ _ _ _ _ _ ht
  obtain ⟨M', N', _, _, _, _, _, _, ht', hd', he⟩ :=
    ringEquiv_transport R S e M N ht
  rw [he]
  exact ⟨(hR M' N' ht').1, fun hd => (hR M' N' ht').2 (hd' hd)⟩

lemma Strong.positive {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (h : Strong R) : Positive R :=
  fun M N _ _ _ _ _ _ ht => (h M N ht).2

theorem tor_zero_pos {R : Type u} [CommRing R] [IsLocalRing R]
    (M N : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Nontrivial M] [Nontrivial N]
    (ht : IsFiniteLength R (M ⊗[R] N)) (h : ∀ i, Subsingleton (torMod R M N (i + 1))) :
    0 < intersectionMultiplicity R M N := by
  have hs : closedPoint R ∈ Module.support R (M ⊗[R] N) :=
    inter_subset_support_tensor ⟨closedPoint_mem_support R M, closedPoint_mem_support R N⟩
  have hn : Nontrivial (M ⊗[R] N) := by
    rw [← not_subsingleton_iff_nontrivial, ← Module.support_eq_empty_iff (R := R)]
    exact Set.nonempty_iff_ne_empty.mp ⟨_, hs⟩
  unfold intersectionMultiplicity
  rw [finsum_eq_single _ 0]
  · rw [pow_zero, one_mul, (torZeroEquiv R M N).length_eq]
    exact_mod_cast ENat.toNat_pos Module.length_pos.ne' (Module.length_ne_top_iff.mpr ht)
  · intro i hi
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [Module.length_eq_zero_iff.mpr (h n)]
    simp

theorem dimension_nontrivial {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hd : Module.supportDim R M + Module.supportDim R N = ringKrullDim R) :
    Nontrivial M ∧ Nontrivial N := by
  have hne : ringKrullDim R ≠ ⊥ := by
    rw [← Module.supportDim_self_eq_ringKrullDim]
    exact Module.supportDim_ne_bot_of_nontrivial R R
  rw [← Module.supportDim_ne_bot_iff_nontrivial R M, ← Module.supportDim_ne_bot_iff_nontrivial R N]
  constructor
  · intro h
    rw [h, WithBot.bot_add] at hd
    exact hne hd.symm
  · intro h
    rw [h, WithBot.add_bot] at hd
    exact hne hd.symm

theorem field_positive (K : Type u) [Field K] : Positive K := by
  intro M N _ _ _ _ _ _ ht hd
  obtain ⟨_, _⟩ := dimension_nontrivial M N hd
  exact tor_zero_pos M N ht (tor_succ_subsingleton_of_projective M N)

theorem field_strong (K : Type u) [Field K] : Strong K := by
  intro M N _ _ _ _ _ _ ht
  refine ⟨?_, field_positive K M N ht⟩
  rcases subsingleton_or_nontrivial M with hM | hM
  · rw [interMult_eq_zero_of_subsingleton_left]
  rcases subsingleton_or_nontrivial N with hN | hN
  · rw [interMult_eq_zero_of_subsingleton_right]
  exact (tor_zero_pos M N ht (tor_succ_subsingleton_of_projective M N)).le

theorem dvr_series_strong (V : Type u) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (maximalIdeal V) V] (n : ℕ) :
    Strong (IterPS V n) := by
  let e := mvPowerSeriesIterEquiv V n
  letI : IsRegularLocalRing (MvPowerSeries (Fin n) V) := IsRegularLocalRing.of_ringEquiv e.symm
  exact strong_of_ringEquiv e (strong_of_primeSign _ biadditive (powerSeries_primeSign V n))

theorem field_series_strong (K : Type u) [Field K] (n : ℕ) :
    Strong (IterPS K n) := by
  cases n with
  | zero => exact field_strong K
  | succ n =>
    have : IsAdicComplete (maximalIdeal (PowerSeries K)) (PowerSeries K) := by
      rw [PowerSeries.maximalIdeal_eq_span_X]
      infer_instance
    have : IsRegularLocalRing (IterPS K (n+1)) := instIsRegularLocalRingIterPowerSeries K (n+1)
    exact strong_of_ringEquiv (iteratedSeriesShift K n)
      (dvr_series_strong (PowerSeries K) n)

theorem equal_strong (S : Type u) [CommRing S] [IsRegularLocalRing S]
    [IsAdicComplete (maximalIdeal S) S] (k : Type*) [Field k] [Algebra k S] :
    Strong S := by
  obtain ⟨n, ⟨e⟩⟩ := equal_characteristic_presentation S k
  let e' := (mvPowerSeriesIterEquiv (ResidueField S) n).symm.trans e
  exact strong_of_ringEquiv e' (field_series_strong _ _)

theorem unramified_strong (S : Type u) [CommRing S] [IsRegularLocalRing S]
    [IsAdicComplete (maximalIdeal S) S]
    (hp : (ringChar (ResidueField S) : S) ∉ maximalIdeal S ^ 2) : Strong S := by
  have hn : (ringChar (ResidueField S) : S) ≠ 0 := fun h => hp (h ▸ (maximalIdeal S ^ 2).zero_mem)
  obtain ⟨V, _, _, _, _, n, _, ⟨e⟩⟩ := unramified_presentation S hn hp
  exact strong_of_ringEquiv e (dvr_series_strong V n)

theorem equal_strong_of_cast_zero (S : Type u) [CommRing S] [IsRegularLocalRing S]
    [IsAdicComplete (maximalIdeal S) S]
    (hp : (ringChar (ResidueField S) : S) = 0) : Strong S := by
  generalize hx : ringChar (ResidueField S) = p at hp
  have hchar : CharP (ResidueField S) p := hx ▸ ringChar.charP (ResidueField S)
  rcases CharP.char_is_prime_or_zero (ResidueField S) p with pr | rfl
  · have : Fact p.Prime := ⟨pr⟩
    have : CharP S p := (CharP.charP_iff_prime_eq_zero pr).mpr hp
    letI : Algebra (ZMod p) S := ZMod.algebra S p
    exact equal_strong S (ZMod p)
  · have : CharZero (ResidueField S) := CharP.charP_to_charZero _
    let φ : ℚ →+* S := IsLocalization.lift
      (M := nonZeroDivisors ℤ) (g := Int.castRingHom S) (fun z => by
        apply notMem_maximalIdeal.mp
        rw [← residue_eq_zero_iff, Int.coe_castRingHom, map_intCast]
        exact Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero z.2))
    letI : Algebra ℚ S := φ.toAlgebra
    exact equal_strong S ℚ

def Ramified (S : Type u) [CommRing S] [IsRegularLocalRing S] : Prop :=
  (ringChar (ResidueField S) : S) ≠ 0 ∧
    (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2

theorem reduction
    (remaining : ∀ (S : Type u) [CommRing S] [IsRegularLocalRing S]
      [IsAdicComplete (maximalIdeal S) S], Ramified S → Positive S)
    (R : Type u) [CommRing R] [IsRegularLocalRing R] : Positive R := by
  intro M N _ _ _ _ _ _ ht hd
  obtain ⟨S, _, _, _, M', N', _, _, _, _, _, _, ht', hd', he⟩ :=
    completion_reduction R M N ht hd
  rw [he]
  by_cases h : (ringChar (ResidueField S) : S) = 0
  · exact (equal_strong_of_cast_zero S h).positive M' N' ht' hd'
  by_cases hr : (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2
  · exact remaining S ⟨h, hr⟩ M' N' ht' hd'
  · exact (unramified_strong S hr).positive M' N' ht' hd'

end Serre
end

section
open IsLocalRing TensorProduct
universe u
namespace Serre

lemma tor_vanish_regular {S : Type u} [CommRing S] [IsDomain S]
    (g : S) (hg : g ≠ 0) (N : Type u) [AddCommGroup N] [Module S N]
    (reg : IsSMulRegular N g) (i : ℕ) :
    Subsingleton (torMod S (S ⧸ Ideal.span {g}) N (i+1)) := by
  rw [← Ideal.ofList_singleton]
  obtain ⟨e⟩ := torSymm (R := S) (i+1) (S ⧸ Ideal.ofList [g]) N
  have hS : KRegular S [g] := ⟨IsSMulRegular.of_ne_zero hg, trivial⟩
  have hN : KRegular N [g] := ⟨reg, trivial⟩
  obtain ⟨f⟩ := tor_koszul [g] hS N (i+1)
  have := kh_zero_regular [g] N hN i
  exact (e.trans f).toEquiv.subsingleton

lemma tensor_finite_surjection {S R M N : Type u} [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [AddCommGroup N] [Module S N] (hs : Function.Surjective (algebraMap S R))
    (ht : IsFiniteLength S (M ⊗[S] N)) : IsFiniteLength R (M ⊗[R] (R ⊗[S] N)) := by
  rw [← Module.length_ne_top_iff, ← Module.length_eq_of_surjective hs,
    (baseChangeTensorEquiv (M := M) (X := N) hs).length_eq]
  exact Module.length_ne_top_iff.mpr ht

def PairSign {S : Type u} [CommRing S] (P Q : Ideal S) : Prop :=
  0 ≤ intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) ∧
  (ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) = ringKrullDim S →
    0 < intersectionMultiplicity S (S ⧸ P) (S ⧸ Q))

lemma PairSign.swap {S : Type u} [CommRing S] {P Q : Ideal S}
    (h : PairSign P Q) : PairSign Q P := by
  unfold PairSign at *
  rw [interMult_comm, add_comm]
  exact h

lemma dim_cut {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    (Q : Ideal S) [Q.IsPrime] (g : S) (hg : g ∈ maximalIdeal S) (hgQ : g ∉ Q) :
    ringKrullDim ((S ⧸ Ideal.span {g}) ⧸ Q.map (Ideal.Quotient.mk (Ideal.span {g}))) + 1 =
      ringKrullDim (S ⧸ Q) := by
  let I : Ideal S := Ideal.span {g}
  letI : IsLocalRing (S ⧸ Q) := IsLocalRing.of_surjective' (Ideal.Quotient.mk Q)
    Ideal.Quotient.mk_surjective
  have hn : Ideal.Quotient.mk Q g ≠ 0 :=
    fun h => hgQ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hm : Ideal.Quotient.mk Q g ∈ maximalIdeal (S ⧸ Q) := by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk Q) Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem _ hg
  have eq : I.map (Ideal.Quotient.mk Q) = Ideal.span {Ideal.Quotient.mk Q g} := by
    rw [show I = Ideal.span {g} from rfl, Ideal.map_span, Set.image_singleton]
  rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup I Q),
    sup_comm, ← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup Q I), eq]
  exact ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim (IsSMulRegular.of_ne_zero hn) hm

set_option maxHeartbeats 600000 in
lemma sign_of_parameter {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (ht : IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)))
    (g : S) (hgP : g ∈ P) (hgQ : g ∉ Q)
    [IsRegularLocalRing (S ⧸ Ideal.span {g})] (ih : Strong (S ⧸ Ideal.span {g})) :
    PairSign P Q := by
  letI := isDomain_of_isRegularLocalRing S
  let I : Ideal S := Ideal.span {g}
  let A := S ⧸ I
  let p := P.map (Ideal.Quotient.mk I)
  let q := Q.map (Ideal.Quotient.mk I)
  have hg : g ∈ maximalIdeal S := le_maximalIdeal ‹P.IsPrime›.ne_top hgP
  have hn : g ≠ 0 := fun h => hgQ (h ▸ Q.zero_mem)
  have hip : I ≤ P := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hgP)
  have eM : Nonempty ((A ⧸ p) ≃ₗ[S] (S ⧸ P)) := by
    have hh : I ⊔ P = P := sup_eq_right.mpr hip
    exact ⟨(DoubleQuot.quotQuotEquivQuotSupₐ S I P).toLinearEquiv.trans
      (Submodule.quotEquivOfEq _ _ hh)⟩
  obtain ⟨e⟩ := eM
  have ht' : IsFiniteLength S ((A ⧸ p) ⊗[S] (S ⧸ Q)) :=
    (AlgebraTensorModule.congr e.symm (LinearEquiv.refl S (S ⧸ Q))).isFiniteLength ht
  have sur : Function.Surjective (algebraMap S A) := Ideal.Quotient.mk_surjective
  have htA := tensor_finite_surjection sur ht'
  have hnQ : Ideal.Quotient.mk Q g ≠ 0 :=
    fun h => hgQ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hreg : IsSMulRegular (S ⧸ Q) g := by
    intro x y h
    exact mul_left_cancel₀ hnQ h
  have htor := tor_vanish_regular g hn (S ⧸ Q) hreg
  unfold PairSign
  rw [← interMult_congr e (LinearEquiv.refl S (S ⧸ Q)), interMult_surjection sur htor]
  have hA := ih (A ⧸ p) (A ⊗[S] (S ⧸ Q)) htA
  refine ⟨hA.1, fun hd => hA.2 ?_⟩
  have eN : (A ⧸ q) ≃ₗ[A] (A ⊗[S] (S ⧸ Q)) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A Q).toLinearEquiv
  rw [← Module.supportDim_eq_of_equiv eN, Module.supportDim_quotient_eq_ringKrullDim,
    Module.supportDim_quotient_eq_ringKrullDim,
    ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hip)]
  have hadd : ringKrullDim (S ⧸ P) + ringKrullDim (A ⧸ q) + 1 = ringKrullDim A + 1 := by
    rw [add_assoc, dim_cut Q g hg hgQ, hd]
    exact (ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim
      (IsSMulRegular.of_ne_zero hn) hg).symm
  obtain ⟨r, hr⟩ := ringKrullDim_quotient_eq_natCast P ‹P.IsPrime›.ne_top
  have hq : q ≠ ⊤ := by
    intro he
    have hbot : ringKrullDim (A ⧸ q) = ⊥ := by
      rw [he]
      exact ringKrullDim_eq_bot_of_subsingleton
    have hne := dim_cut Q g hg hgQ
    rw [hbot, WithBot.bot_add] at hne
    exact (not_le.mpr (WithBot.bot_lt_coe (0 : ℕ∞))) (hne ▸ ringKrullDim_nonneg_of_nontrivial (R := S ⧸ Q))
  obtain ⟨s, hs⟩ := ringKrullDim_quotient_eq_natCast q hq
  have hdim : ringKrullDim A = ((maximalIdeal A).spanFinrank : WithBot ℕ∞) :=
    IsRegularLocalRing.spanFinrank_maximalIdeal.symm
  rw [hr, hs, hdim] at hadd ⊢
  exact_mod_cast Nat.add_right_cancel (show r+s+1 = (maximalIdeal A).spanFinrank+1 by
    exact_mod_cast hadd)

end Serre
end

section
open IsLocalRing TensorProduct Ideal Pointwise
universe u
namespace Serre

/-- A defining regular sequence for a quotient. -/
def CutByRegular {S : Type u} [CommRing S] (P : Ideal S) : Prop :=
  ∃ z : List S, RingTheory.Sequence.IsRegular S z ∧ P = Ideal.ofList z

lemma KRegular.of_regular {S M : Type u} [CommRing S] [AddCommGroup M] [Module S M]
    {z : List S} (h : RingTheory.Sequence.IsRegular M z) : KRegular M z := by
  induction z generalizing M with
  | nil => trivial
  | cons x z ih =>
    obtain ⟨hx, hz⟩ := (RingTheory.Sequence.isRegular_cons_iff _ _ _).mp h
    have e : LinearMap.range (x • LinearMap.id (R := S) (M := M)) =
        x • (⊤ : Submodule S M) := by
      ext y
      simp [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨hx, ?_⟩
    rw [e]
    exact ih hz

lemma interMult_koszul {S M : Type u} [CommRing S] [AddCommGroup M] [Module S M]
    (z : List S) (h : KRegular S z) :
    intersectionMultiplicity S M (S ⧸ Ideal.ofList z) = koszulEuler S M z := by
  unfold intersectionMultiplicity koszulEuler
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (z.length+1))]
  · refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨e⟩ := tor_koszul z h M i
    rw [e.length_eq]
  · intro i hi
    simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_range] at hi ⊢
    by_contra hn
    have := kh_zero (M := M) z i (by omega)
    obtain ⟨e⟩ := tor_koszul z h M i
    have := e.toEquiv.subsingleton
    exact hi (by rw [e.length_eq, Module.length_eq_zero]; simp)

lemma radical_of_finite {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    (P Q : Ideal S) (hp : P ≠ ⊤) (hq : Q ≠ ⊤)
    (ht : IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q))) :
    (P ⊔ Q).radical = maximalIdeal S := by
  refine le_antisymm ?_ ?_
  · rw [(maximalIdeal.isMaximal S).isPrime.radical_le_iff]
    exact sup_le (le_maximalIdeal hp) (le_maximalIdeal hq)
  rw [Ideal.radical_eq_sInf, le_sInf_iff]
  intro r ⟨hle, hr⟩
  let x : PrimeSpectrum S := ⟨r, hr⟩
  have hP : x ∈ Module.support S (S ⧸ P) := by
    rw [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
    exact le_sup_left.trans hle
  have hQ : x ∈ Module.support S (S ⧸ Q) := by
    rw [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
    exact le_sup_right.trans hle
  have he : x = closedPoint S := support_subset_closedPoint_of_isFiniteLength ht
    (inter_subset_support_tensor ⟨hP,hQ⟩)
  exact (congrArg PrimeSpectrum.asIdeal he).ge

lemma dim_bound_list {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    (P : Ideal S) [P.IsPrime] (z : List S) (hz : ∀ x ∈ z, x ∈ maximalIdeal S)
    (ht : IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Ideal.ofList z))) :
    ringKrullDim (S ⧸ P) ≤ (z.length : WithBot ℕ∞) := by
  classical
  let A := S ⧸ P
  letI : IsLocalRing A := local_quot P
  let s := (z.map (Ideal.Quotient.mk P)).toFinset
  have hc : s.card ≤ z.length := (List.toFinset_card_le _).trans (by rw [List.length_map])
  have hi : (s : Set A) ⊆ ↑(Ring.jacobson A) := by
    rw [ringJacobson_eq_maximalIdeal A]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem _ (hz _ hx)
  have hd : ringKrullDim (A ⧸ Ideal.span (s : Set A)) ≤ 0 := by
    have he : Ideal.span (s : Set A) = (Ideal.ofList z).map (Ideal.Quotient.mk P) := by
      rw [Ideal.map_ofList, Ideal.ofList]
      congr 1
      ext y
      simp [s]
      rfl
    rw [he, ← Module.supportDim_quotient_eq_ringKrullDim,
      ← isFiniteLength_iff_supportDim_le_zero, ← Module.length_ne_top_iff,
      ← Module.length_eq_of_surjective (S := S) (R := A) Ideal.Quotient.mk_surjective]
    let e := ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot A
      (Ideal.ofList z)).restrictScalars S).toLinearEquiv
    exact Module.length_ne_top_iff.mpr (e.symm.isFiniteLength ht)
  refine (ringKrullDim_le_ringKrullDim_quotient_add_card s hi).trans ?_
  exact (add_le_add hd (show (s.card : WithBot ℕ∞) ≤ z.length by exact_mod_cast hc)).trans_eq
    (zero_add _)

lemma sign_of_cut {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    (P Q : Ideal S) [P.IsPrime] (hQ : Q ≠ ⊤)
    (ht : IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q))) (hc : CutByRegular Q) :
    PairSign P Q := by
  obtain ⟨z, hz, rfl⟩ := hc
  have hm : ∀ x ∈ z, x ∈ maximalIdeal S :=
    fun x hx => le_maximalIdeal hQ (Ideal.subset_span hx)
  have hd := dim_bound_list P z hm ht
  have hr := radical_of_finite P _ ‹P.IsPrime›.ne_top hQ ht
  have hs : (Module.annihilator S (S ⧸ P) ⊔ Ideal.ofList z).radical = maximalIdeal S := by
    rwa [Ideal.annihilator_quotient]
  obtain ⟨_, hzero, hpos⟩ := koszul_sign z hm (S ⧸ P) (.inl hs)
  rw [Module.supportDim_quotient_eq_ringKrullDim] at hzero hpos
  unfold PairSign
  rw [interMult_koszul z (KRegular.of_regular hz)]
  rcases eq_or_lt_of_le hd with he|hl
  · exact ⟨(hpos he).le, fun _ => hpos he⟩
  rw [hzero hl]
  refine ⟨le_rfl, fun hd' => False.elim ?_⟩
  rw [← ringKrullDim_add_length_eq_ringKrullDim_of_isRegular z hz, add_comm] at hd'
  obtain ⟨p,hp⟩ := ringKrullDim_quotient_eq_natCast P ‹P.IsPrime›.ne_top
  obtain ⟨q,hq⟩ := ringKrullDim_quotient_eq_natCast _ hQ
  rw [hp,hq] at hd'
  rw [hp] at hl
  have hr' : p < z.length := by exact_mod_cast hl
  have he' : q+p = q+z.length := by exact_mod_cast hd'
  omega

end Serre
end

section
open IsLocalRing TensorProduct
universe u
namespace Serre

def Core : Prop :=
  ∀ (S : Type u) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    Ramified S →
    ∀ P Q : Ideal S, ∀ [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      P ≤ maximalIdeal S ^ 2 → Q ≤ maximalIdeal S ^ 2 →
      (¬ P ≤ Q) → (¬ Q ≤ P) → (¬ CutByRegular P) → (¬ CutByRegular Q) →
        PairSign P Q

lemma perturb_parameter {S : Type u} [CommRing S] [IsLocalRing S] (P Q : Ideal S)
    [P.IsPrime] [Q.IsPrime] (hn : ¬P ≤ Q) (hp : ¬P ≤ maximalIdeal S ^ 2) :
    ∃ g : S, g ∈ P ∧ g ∉ maximalIdeal S ^ 2 ∧ g ∉ Q := by
  obtain ⟨x, hx, hx'⟩ := IsConcreteLE.not_le_iff_exists.mp hp
  by_cases h : x ∈ Q
  · obtain ⟨y, hy, hy'⟩ := IsConcreteLE.not_le_iff_exists.mp hn
    refine ⟨x+y^2, P.add_mem hx (Ideal.pow_mem_of_mem _ hy 2 (by decide)), ?_, ?_⟩
    · intro ha
      have hm : y ∈ maximalIdeal S := le_maximalIdeal ‹P.IsPrime›.ne_top hy
      have hsq := Ideal.pow_mem_pow hm 2
      exact hx' (by simpa only [add_sub_cancel_right] using (maximalIdeal S ^ 2).sub_mem ha hsq)
    · intro ha
      have hy2 : y^2 ∈ Q := by simpa using Q.sub_mem ha h
      exact hy' (‹Q.IsPrime›.mem_of_pow_mem _ hy2)
  · exact ⟨x, hx, hx', h⟩

lemma sign_if_different {S : Type u} [CommRing S] [IsRegularLocalRing S]
    [IsAdicComplete (maximalIdeal S) S] {d : ℕ}
    (hd : (maximalIdeal S).spanFinrank = d+1)
    (ih : ∀ (T : Type u) [CommRing T] [IsRegularLocalRing T] [IsAdicComplete (maximalIdeal T) T],
      (maximalIdeal T).spanFinrank = d → Strong T)
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (ht : IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)))
    (hn : ¬ P ≤ Q) (hm : ¬ P ≤ maximalIdeal S ^ 2) : PairSign P Q := by
  obtain ⟨g, h, h', hgQ⟩ := perturb_parameter P Q hn hm
  have hg : g ∈ maximalIdeal S := le_maximalIdeal ‹P.IsPrime›.ne_top h
  obtain ⟨hr, hd'⟩ := isRegularLocalRing_quotient_span_singleton hd hg h'
  have : IsAdicComplete (maximalIdeal (S ⧸ Ideal.span {g})) (S ⧸ Ideal.span {g}) :=
    complete_quotient _
  exact sign_of_parameter P Q ht g h hgQ (ih _ hd')

lemma sign_same_maximal {S : Type u} [CommRing S] [IsRegularLocalRing S] {d : ℕ}
    (hd : (maximalIdeal S).spanFinrank = d+1) :
    PairSign (maximalIdeal S) (maximalIdeal S) := by
  obtain ⟨g, hg, hg', hn⟩ := exists_param_of_isRegularLocalRing hd
  obtain ⟨hr, _⟩ := isRegularLocalRing_quotient_span_singleton hd hg hg'
  have hrad : (maximalIdeal S ⊔ maximalIdeal S).radical = maximalIdeal S := by
    rw [sup_idem, (maximalIdeal.isMaximal S).isPrime.radical]
  have hz := vanish_common_parameter S g hg hn hr _ _ hg hg hrad
  have hm : ringKrullDim (S ⧸ maximalIdeal S) = 0 := by
    change ringKrullDim (ResidueField S) = 0
    exact ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance
  unfold PairSign
  rw [hz,hm,zero_add, ← IsRegularLocalRing.spanFinrank_maximalIdeal, hd]
  exact ⟨le_rfl, fun he => False.elim (Nat.succ_ne_zero d (by exact_mod_cast he.symm))⟩

lemma sign_comparable {S : Type u} [CommRing S] [IsRegularLocalRing S]
    [IsAdicComplete (maximalIdeal S) S] {d : ℕ}
    (hd : (maximalIdeal S).spanFinrank = d+1)
    (ih : ∀ (T : Type u) [CommRing T] [IsRegularLocalRing T] [IsAdicComplete (maximalIdeal T) T],
      (maximalIdeal T).spanFinrank = d → Strong T)
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (ht : IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)))
    (hpq : Q ≤ P) : PairSign P Q := by
  have hr := radical_of_finite P Q ‹P.IsPrime›.ne_top ‹Q.IsPrime›.ne_top ht
  rw [sup_eq_left.mpr hpq, ‹P.IsPrime›.radical] at hr
  by_cases h : P ≤ Q
  · have eq := le_antisymm h hpq
    rw [← eq, hr]
    exact sign_same_maximal hd
  · exact sign_if_different hd ih P Q ht h (by rw [hr]; exact maximalIdeal_not_le_sq hd)

theorem strong_complete_aux (hc : Core.{u}) (d : ℕ) :
    ∀ (S : Type u) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
      (maximalIdeal S).spanFinrank = d → Strong S := by
  induction d with
  | zero =>
    intro S _ _ _ hd
    intro M N _ _ _ _ _ _ ht
    have hproj := hasFiniteProjRes_of_isRegularLocalRing S N
    rw [hd] at hproj
    have : Module.Projective S N := hproj.2
    have hz := tor_succ_subsingleton_of_projective (R := S) M N
    constructor
    · rcases subsingleton_or_nontrivial M with h | h
      · rw [interMult_eq_zero_of_subsingleton_left]
      rcases subsingleton_or_nontrivial N with h' | h'
      · rw [interMult_eq_zero_of_subsingleton_right]
      exact (tor_zero_pos M N ht hz).le
    · intro hd'
      obtain ⟨_, _⟩ := dimension_nontrivial M N hd'
      exact tor_zero_pos M N ht hz
  | succ d ih =>
    intro S _ _ _ hd
    by_cases h : (ringChar (ResidueField S) : S) = 0
    · exact equal_strong_of_cast_zero S h
    by_cases hr : (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2
    · apply strong_of_primeSign S biadditive
      intro P Q _ _ ht
      have ht' := (TensorProduct.comm S (S ⧸ P) (S ⧸ Q)).isFiniteLength ht
      by_cases hpq : P ≤ Q
      · exact (sign_comparable hd ih Q P ht' hpq).swap
      by_cases hqp : Q ≤ P
      · exact sign_comparable hd ih P Q ht hqp
      by_cases hp : P ≤ maximalIdeal S ^ 2
      · by_cases hq : Q ≤ maximalIdeal S ^ 2
        · by_cases cp : CutByRegular P
          · exact (sign_of_cut Q P ‹P.IsPrime›.ne_top ht' cp).swap
          by_cases cq : CutByRegular Q
          · exact sign_of_cut P Q ‹Q.IsPrime›.ne_top ht cq
          exact hc S ⟨h, hr⟩ P Q ht hp hq hpq hqp cp cq
        · exact (sign_if_different hd ih Q P ht' hqp hq).swap
      · exact sign_if_different hd ih P Q ht hpq hp
    · exact unramified_strong S hr

theorem reduce_to_core (hc : Core.{u}) (S : Type u) [CommRing S] [IsRegularLocalRing S] :
    Positive S :=
  reduction (fun T _ _ _ _ => (strong_complete_aux hc _ T rfl).positive) S

end Serre
end

section
/-
Hochster's theta pairing in two regular ambient rings.
The proof of Tor finiteness uses the degree induction behind Tor.lean
and the support computation of Additivity.lean (Apache-2.0 adaptations).
-/

open IsLocalRing TensorProduct CategoryTheory Function
universe u
namespace Serre

lemma tor_finite_at {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∀ (i : ℕ) (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N],
      Module.Finite R (torMod R M N i) := by
  intro i
  induction i with
  | zero =>
    intro N _ _ _
    exact Module.Finite.equiv (torZeroEquiv R M N).symm
  | succ k ih =>
    intro N _ _ _
    obtain ⟨n, f, hf⟩ := exists_finite_free_surj (R := R) N
    obtain ⟨δ, _, _, hp_ex⟩ := horseshoe_tor_les M (LinearMap.ker f).subtype f
      (LinearMap.ker f).injective_subtype hf (by simp)
    have : Subsingleton (torMod R M (Fin n → R) (k+1)) :=
      tor_succ_subsingleton_of_projective M _ k
    have hδ : Injective (δ k) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨z, hz⟩ := (hp_ex k x).mp hx
      rwa [Subsingleton.elim z 0, map_zero, eq_comm] at hz
    have _ : Module.Finite R (torMod R M (LinearMap.ker f) k) := ih _
    exact Module.Finite.of_injective (δ k) hδ

lemma tor_length_at
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (N A : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N]
    [AddCommGroup A] [Module R A] [Module.Finite R A]
    (hfin : IsFiniteLength R (N ⊗[R] A)) (i : ℕ) :
    Module.length R (torMod R N A i) ≠ ⊤ := by
  have _ : Module.Finite R (torMod R N A i) := tor_finite_at N i A
  have hs : Module.support R (torMod R N A i) ⊆ Module.support R (N ⊗[R] A) := by
    intro p hp
    refine inter_subset_support_tensor ⟨?_, ?_⟩
    · rw [Module.mem_support_iff_of_finite]
      intro r hr
      exact Module.annihilator_le_of_mem_support hp (Module.mem_annihilator.mpr
        (tor_smul_eq_zero_left N A (Module.mem_annihilator.mp hr) i))
    · rw [Module.mem_support_iff_of_finite]
      intro r hr
      exact Module.annihilator_le_of_mem_support hp (Module.mem_annihilator.mpr
        (tor_smul_eq_zero_right N A (Module.mem_annihilator.mp hr) i))
  rw [Module.length_ne_top_iff, isFiniteLength_iff_supportDim_le_zero]
  exact (Order.krullDim_le_of_strictMono (fun a => ⟨a.1, hs a.2⟩) (fun _ _ h => h)).trans (isFiniteLength_iff_supportDim_le_zero.mp hfin)

lemma one_tmul_surj {S R X : Type u} [CommRing S] [CommRing R] [Algebra S R]
    (hs : Surjective (algebraMap S R)) [AddCommGroup X] [Module S X] (u : R ⊗[S] X) :
    ∃ x : X, (1 : R) ⊗ₜ[S] x = u := by
  induction u using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul c z =>
    obtain ⟨a, rfl⟩ := hs c
    exact ⟨a • z, by rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]⟩
  | add u v hu hv =>
    obtain ⟨x,rfl⟩ := hu
    obtain ⟨y,rfl⟩ := hv
    exact ⟨x+y, TensorProduct.tmul_add _ _ _⟩

lemma one_tmul_zero {S R X : Type u} [CommRing S] [CommRing R] [Algebra S R]
    (hs : Surjective (algebraMap S R)) (g : S)
    (hg : RingHom.ker (algebraMap S R) = Ideal.span {g})
    [AddCommGroup X] [Module S X] (x : X) :
    (1 : R) ⊗ₜ[S] x = 0 ↔ ∃ y : X, g • y = x := by
  let a : S →ₗ[S] S := g • LinearMap.id
  let b := Algebra.linearMap S R
  have he : Function.Exact a b := by
    intro c
    change algebraMap S R c = 0 ↔ ∃ d, g*d=c
    rw [← RingHom.mem_ker, hg, Ideal.mem_span_singleton]
    exact ⟨fun ⟨d,h⟩ => ⟨d,h.symm⟩, fun ⟨d,h⟩ => ⟨d,h.symm⟩⟩
  have ht := rTensor_exact X he hs ((1:S) ⊗ₜ[S] x)
  rw [LinearMap.rTensor_tmul, show b 1 = 1 from map_one (algebraMap S R)] at ht
  rw [ht]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨z, rfl⟩ := (TensorProduct.lid S X).symm.surjective w
    change LinearMap.rTensor X a ((1:S) ⊗ₜ[S] z) = (1:S) ⊗ₜ[S] x at hw
    refine ⟨z, ?_⟩
    have hw' := congrArg (TensorProduct.lid S X) hw
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul,
      show a 1 = g from mul_one _] at hw'
    exact hw'
  · rintro ⟨y,rfl⟩
    exact ⟨(1:S) ⊗ₜ[S] y, by rw [LinearMap.rTensor_tmul, show a 1 = g from mul_one _,
      ← TensorProduct.smul_tmul, smul_eq_mul, mul_one]⟩

noncomputable def thetaAt (R : Type u) [CommRing R]
    (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ (n+3) * (Module.length R (torMod R M N (n+3))).toNat +
  (-1 : ℤ) ^ (n+2) * (Module.length R (torMod R M N (n+2))).toNat

lemma interMult_eq_theta (S : Type u) [CommRing S] [IsRegularLocalRing S] {R : Type u}
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra S R]
    (hs : Surjective (algebraMap S R)) (g : S) (hn : g ≠ 0)
    (hg : RingHom.ker (algebraMap S R) = Ideal.span {g})
    (M N : Type u) [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [Module.Finite S M] [Module.Finite R M] [AddCommGroup N] [Module S N] [Module R N]
    [IsScalarTower S R N] [Module.Finite S N] [Module.Finite R N]
    (ht : IsFiniteLength R (M ⊗[R] N)) (n : ℕ) (hd : (maximalIdeal S).spanFinrank ≤ n) :
    intersectionMultiplicity S M N = thetaAt R M N n := by
  have := isDomain_of_isRegularLocalRing S
  refine theta_common S g hn R hs (fun {_} _ _ => one_tmul_surj hs)
    (fun {_} _ _ => one_tmul_zero hs g hg) M N ?_ (tor_length_at M N ht) n hd
  intro x
  have hg0 : algebraMap S R g = 0 := by
    rw [← RingHom.mem_ker, hg]
    exact Ideal.subset_span rfl
  rw [← algebraMap_smul R, hg0, zero_smul]

end Serre
end

section
open IsLocalRing TensorProduct Function
universe u
namespace Serre

lemma length_tensor_restrict {S R M N : Type u} [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower S R N]
    (hs : Surjective (algebraMap S R)) :
    Module.length S (M ⊗[S] N) = Module.length R (M ⊗[R] N) := by
  let f : R ⊗[S] N →ₗ[R] N := liftBaseChange (LinearMap.id (R := S) (M := N))
  have hf (x : N) : f ((1:R) ⊗ₜ[S] x) = x := one_smul R x
  have hb : Bijective f := by
    constructor
    · intro u v huv
      obtain ⟨x,rfl⟩ := one_tmul_surj hs u
      obtain ⟨y,rfl⟩ := one_tmul_surj hs v
      rw [hf,hf] at huv
      rw [huv]
    · exact fun x => ⟨(1:R) ⊗ₜ[S] x,hf x⟩
  let e := LinearEquiv.ofBijective f hb
  rw [← (baseChangeTensorEquiv (M := M) (X := N) hs).length_eq,
    Module.length_eq_of_surjective hs]
  exact (AlgebraTensorModule.congr (LinearEquiv.refl R M) e).length_eq

lemma dim_restrict {S R M : Type u} [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [Module.Finite S M] [Module.Finite R M] (hs : Surjective (algebraMap S R)) :
    Module.supportDim S M = Module.supportDim R M := by
  let ψ := (Ideal.Quotient.mk (Module.annihilator R M)).comp (algebraMap S R)
  have hψ : Surjective ψ := Ideal.Quotient.mk_surjective.comp hs
  have he : Module.annihilator S M = RingHom.ker ψ := by
    ext x
    rw [RingHom.mem_ker,RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    simp only [Module.mem_annihilator, algebraMap_smul]
  rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator,
    Module.supportDim_eq_ringKrullDim_quotient_annihilator, he,
    ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hψ)]

lemma finite_restrict {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
    (hs : Surjective (algebraMap S R)) : Module.Finite S R :=
  Module.Finite.of_surjective (Algebra.linearMap S R) hs

def SignAt (S M N : Type u) [CommRing S] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] : Prop :=
  0 ≤ intersectionMultiplicity S M N ∧
  (Module.supportDim S M + Module.supportDim S N = ringKrullDim S →
    0 < intersectionMultiplicity S M N)

theorem sign_change_ambient (S T R : Type u) [CommRing S] [IsRegularLocalRing S]
    [CommRing T] [IsRegularLocalRing T] [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [Algebra S R] (hs : Surjective (algebraMap S R)) (g : S) (hn : g ≠ 0)
    (hg : RingHom.ker (algebraMap S R) = Ideal.span {g})
    (ψ : T →+* R) (ht : Surjective ψ) (k : T) (hk : k ≠ 0)
    (hj : RingHom.ker ψ = Ideal.span {k})
    (hd : ringKrullDim S = ringKrullDim T) (hT : Strong T)
    (M N : Type u) [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [Module.Finite S M] [AddCommGroup N] [Module S N] [Module R N]
    [IsScalarTower S R N] [Module.Finite S N]
    (hfin : IsFiniteLength S (M ⊗[S] N)) : SignAt S M N := by
  letI : Algebra T R := ψ.toAlgebra
  have ht' : Surjective (algebraMap T R) := ht
  have : Module.Finite T R := finite_restrict ht'
  have : Module.Finite R M := Module.Finite.of_restrictScalars_finite S R M
  have : Module.Finite R N := Module.Finite.of_restrictScalars_finite S R N
  letI : Module T M := Module.restrictScalars T R M
  letI : Module T N := Module.restrictScalars T R N
  have : IsScalarTower T R M := IsScalarTower.restrictScalars T R M
  have : IsScalarTower T R N := IsScalarTower.restrictScalars T R N
  have : Module.Finite T M := Module.Finite.trans (R := T) (A := R) (M := M)
  have : Module.Finite T N := Module.Finite.trans (R := T) (A := R) (M := N)
  have hf : IsFiniteLength R (M ⊗[R] N) := by
    rwa [← Module.length_ne_top_iff, ← length_tensor_restrict hs, Module.length_ne_top_iff]
  have hf' : IsFiniteLength T (M ⊗[T] N) := by
    rwa [← Module.length_ne_top_iff, length_tensor_restrict ht', Module.length_ne_top_iff]
  let n := max (maximalIdeal S).spanFinrank (maximalIdeal T).spanFinrank
  unfold SignAt
  rw [interMult_eq_theta S hs g hn hg M N hf n (le_max_left _ _),
    ← interMult_eq_theta T ht' k hk hj M N hf n (le_max_right _ _),
    dim_restrict (M := M) hs, dim_restrict (M := N) hs, hd,
    ← dim_restrict (M := M) ht', ← dim_restrict (M := N) ht']
  exact hT M N hf'

lemma module_on_quot {S : Type u} [CommRing S] (I : Ideal S)
    (M : Type u) [AddCommGroup M] [Module S M] (h : I ≤ Module.annihilator S M) :
    ∃ _ : Module (S ⧸ I) M, IsScalarTower S (S ⧸ I) M := by
  letI : Module (S ⧸ I) M :=
    Module.compHom M (Ideal.Quotient.lift I (Module.toAddMonoidEnd S M)
      (fun a ha => AddMonoidHom.ext fun m => Module.mem_annihilator.mp (h ha) m))
  refine ⟨inferInstance, ⟨?_⟩⟩
  intro s r m
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective r
  exact mul_smul s a m

theorem sign_via_hypersurface (S T : Type u) [CommRing S] [IsRegularLocalRing S]
    [CommRing T] [IsRegularLocalRing T] (g : S) (hn : g ≠ 0) (hm : g ∈ maximalIdeal S)
    (ψ : T →+* (S ⧸ Ideal.span {g})) (ht : Surjective ψ) (k : T) (hk : k ≠ 0)
    (hj : RingHom.ker ψ = Ideal.span {k})
    (hd : ringKrullDim S = ringKrullDim T) (hT : Strong T)
    (M N : Type u) [AddCommGroup M] [Module S M] [Module.Finite S M]
    [AddCommGroup N] [Module S N] [Module.Finite S N]
    (hfin : IsFiniteLength S (M ⊗[S] N)) (hM : g ∈ Module.annihilator S M)
    (hN : g ∈ Module.annihilator S N) : SignAt S M N := by
  let I := Ideal.span {g}
  have hI : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr hm)
  have : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : IsLocalRing (S ⧸ I) := local_quot I
  obtain ⟨_, _⟩ := module_on_quot I M ((Ideal.span_singleton_le_iff_mem _).mpr hM)
  obtain ⟨_, _⟩ := module_on_quot I N ((Ideal.span_singleton_le_iff_mem _).mpr hN)
  exact sign_change_ambient S T (S ⧸ I) Ideal.Quotient.mk_surjective g hn Ideal.mk_ker
    ψ ht k hk hj hd hT M N hfin

end Serre
end

section
/-
Cohen presentation in the ramified case. This extends the proof in CohenMap.lean
using the full cotangent basis, including one additional variable.
-/
open IsLocalRing Ideal Function
universe u
namespace Serre

lemma minimal_generators (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ∃ xs : Fin (maximalIdeal R).spanFinrank → R, maximalIdeal R = Ideal.span (Set.range xs) := by
  classical
  let m := maximalIdeal R
  obtain ⟨b,hb,hgen⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank m.fg_of_isNoetherianRing
  let e : b ≃ Fin m.spanFinrank := b.equivFin.trans (finCongr hb)
  let x (i : Fin m.spanFinrank) : R := (e.symm i).val
  have hx : Set.range x = (b : Set R) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact (e.symm i).property
    · intro h
      exact ⟨e ⟨z,h⟩, by simp [x]⟩
  exact ⟨x, by rw [hx]; exact hgen.symm⟩

lemma parameter_kernel {T R : Type u} [CommRing T] [IsRegularLocalRing T]
    [CommRing R] [IsRegularLocalRing R] (φ : T →+* R) (hs : Surjective φ)
    (h : T) (hm : h ∈ maximalIdeal T) (hne : h ∉ maximalIdeal T ^ 2)
    (hφ : φ h = 0)
    (hd : (maximalIdeal T).spanFinrank = (maximalIdeal R).spanFinrank+1) :
    RingHom.ker φ = Ideal.span {h} := by
  let I : Ideal T := Ideal.span {h}
  have hle : I ≤ RingHom.ker φ := (Ideal.span_singleton_le_iff_mem _).mpr hφ
  obtain ⟨hreg,hdi⟩ := isRegularLocalRing_quotient_span_singleton hd hm hne
  let π := Ideal.Quotient.lift I φ (fun _ hu => hle hu)
  have hs' : Surjective π := by
    intro x
    obtain ⟨y,rfl⟩ := hs x
    exact ⟨Ideal.Quotient.mk I y,rfl⟩
  have := isDomain_of_isRegularLocalRing (T ⧸ I)
  have hi : Injective π := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hc
    have hnt : RingHom.ker π ≠ ⊤ := by
      intro he
      have hm1 : 1 ∈ RingHom.ker π := he ▸ Submodule.mem_top
      exact one_ne_zero (by rwa [RingHom.mem_ker, map_one] at hm1)
    have hl := dim_drop_quot hc hnt
    have hdim : ringKrullDim (T ⧸ I) = ringKrullDim R := by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, hdi, IsRegularLocalRing.spanFinrank_maximalIdeal]
    rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hs'), hdim] at hl
    exact lt_irrefl _ hl
  refine le_antisymm ?_ hle
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hi
  rw [map_zero]
  exact hx

lemma parameter_lift {T R : Type u} [CommRing T] [IsRegularLocalRing T]
    [CommRing R] [IsRegularLocalRing R] (φ : T →+* R) (hs : Surjective φ)
    (p : ℕ) (hp : (p:T) ∈ maximalIdeal T) (hp' : (p:T) ∉ maximalIdeal T ^ 2)
    (hr : (p:R) ∈ maximalIdeal R ^ 2)
    (hd : (maximalIdeal T).spanFinrank = (maximalIdeal R).spanFinrank+1) :
    ∃ h : T, h ∈ maximalIdeal T ∧ h ∉ maximalIdeal T ^ 2 ∧ RingHom.ker φ = Ideal.span {h} := by
  have hmap : (maximalIdeal T ^ 2).map φ = maximalIdeal R ^ 2 := by
    rw [Ideal.map_pow,map_maximalIdeal_of_surjective φ hs]
  obtain ⟨f,hf,he⟩ := (Ideal.mem_map_iff_of_surjective φ hs).mp (hmap.symm ▸ hr)
  have hf' : f ∈ maximalIdeal T := (maximalIdeal.isMaximal T).isPrime.mem_of_pow_mem 1
    (by rw [pow_one]; exact (Ideal.pow_le_self (by decide : (2:ℕ) ≠ 0)) hf)
  have h : (p:T)-f ∈ maximalIdeal T := (maximalIdeal T).sub_mem hp hf'
  have hn : (p:T)-f ∉ maximalIdeal T ^ 2 := fun hu =>
    hp' (by simpa using (maximalIdeal T ^ 2).add_mem hu hf)
  exact ⟨_, h, hn, parameter_kernel φ hs _ h hn (by rw [map_sub,map_natCast,he,sub_self]) hd⟩

lemma iter_uniformizer (V : Type u) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (p : ℕ) (hp : maximalIdeal V = Ideal.span {(p:V)}) (d : ℕ) :
    (p:IterPS V d) ∈ maximalIdeal (IterPS V d) ∧
    (p:IterPS V d) ∉ maximalIdeal (IterPS V d) ^ 2 := by
  have hm : (p:V) ∈ maximalIdeal V := hp.symm ▸ Ideal.subset_span rfl
  constructor
  · rw [← map_natCast (iterC V d)]
    exact iterC_mem_max d hm
  intro h
  have hs : Surjective (iterConst V d) := fun x => ⟨iterC V d x, iterConst_C V d x⟩
  have h' := Ideal.mem_map_of_mem (iterConst V d) h
  rw [Ideal.map_pow,map_maximalIdeal_of_surjective _ hs,map_natCast] at h'
  have hd : (maximalIdeal V).spanFinrank = 0+1 := by
    have hdim := IsRegularLocalRing.spanFinrank_maximalIdeal (R := V)
    rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at hdim
    exact_mod_cast hdim
  apply maximalIdeal_not_le_sq hd
  exact hp.le.trans ((Ideal.span_singleton_le_iff_mem _).mpr h')

theorem ramified_presentation (R : Type u) [CommRing R] [IsRegularLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (hr : Ramified R) :
    let p := ringChar (ResidueField R)
    let d := (maximalIdeal R).spanFinrank
    ∃ (V : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V)
      (_ : IsAdicComplete (maximalIdeal V) V) (φ : IterPS V d →+* R) (h : IterPS V d),
      maximalIdeal V = Ideal.span {(p:V)} ∧ Surjective φ ∧
      h ∈ maximalIdeal (IterPS V d) ∧ h ∉ maximalIdeal (IterPS V d) ^ 2 ∧
      RingHom.ker φ = Ideal.span {h} := by
  classical
  intro p d
  let k := ResidueField R
  have hp : p ≠ 0 := fun he => hr.1 (by change (p:R) = 0; rw [he,Nat.cast_zero])
  have pr : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right hp
  have : Fact p.Prime := ⟨pr⟩
  have : CharP k p := ringChar.charP k
  have hm : (p:R) ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff,map_natCast]
    exact CharP.cast_eq_zero k p
  obtain ⟨B, hb, hb'⟩ := exists_pBasis k p
  let V : Type u := Cohen k p B
  have : IsDiscreteValuationRing V := cohen_max k p B hb hb'
  have : IsAdicComplete (maximalIdeal V) V := cohen_const_exists k p B hb hb'
  have hV : maximalIdeal V = Ideal.span {(p:V)} := cohen_complete k p B hb hb'
  obtain ⟨φ,hφ⟩ := z220 R p hm B hb hb'
  have hloc : ∀ c ∈ maximalIdeal V, φ c ∈ maximalIdeal R := by
    intro c hc
    rw [← residue_eq_zero_iff,hφ c,← RingHom.mem_ker,congr_map_sum k p B hb hb']
    exact hc
  obtain ⟨xs,hxs⟩ := minimal_generators R
  have hx : ∀ i, xs i ∈ maximalIdeal R := by
    intro i
    exact hxs.symm ▸ Ideal.subset_span ⟨i,rfl⟩
  obtain ⟨f,hc,hf,hl⟩ := iter_eval φ hloc d xs hx
  have hs : Surjective ((residue R).comp f) := by
    intro x
    obtain ⟨c,h'⟩ := cohenResidue_ker k p B hb hb' x
    exact ⟨iterC V d c, by rw [RingHom.comp_apply,hc,hφ,h']⟩
  have hs' := z221 f hl hs xs hxs (fun i => ⟨iterX V i,iterX_mem_max i,hf i⟩)
  have hd : (maximalIdeal (IterPS V d)).spanFinrank = d+1 := by
    have he := IsRegularLocalRing.spanFinrank_maximalIdeal (R := IterPS V d)
    rw [iter_regular_dim,IsDiscreteValuationRing.ringKrullDim_eq_one,add_comm] at he
    exact_mod_cast he
  obtain ⟨hm', hn⟩ := iter_uniformizer V p hV d
  obtain ⟨h, hh, hh', hk⟩ := parameter_lift f hs' p hm' hn hr.2 hd
  exact ⟨V,inferInstance,inferInstance,inferInstance,inferInstance,f,h,hV,hs',hh,hh',hk⟩

end Serre
end

section
open IsLocalRing TensorProduct Function
universe u
namespace Serre

/-- In a two-equation presentation either equation can be imposed first. -/
lemma exchange_relations {T S : Type u} [CommRing T] [IsLocalRing T]
    [CommRing S] [IsDomain S] (φ : T →+* S) (hs : Surjective φ)
    (h : T) (hh : h ∉ maximalIdeal T ^ 2) (hk : RingHom.ker φ = Ideal.span {h})
    (g : T) (hg : g ∈ maximalIdeal T) (hn : φ g ≠ 0) :
    ∃ (ψ : (T ⧸ Ideal.span {g}) →+* (S ⧸ Ideal.span {φ g})) (l : T ⧸ Ideal.span {g}),
      Surjective ψ ∧ l ≠ 0 ∧ RingHom.ker ψ = Ideal.span {l} := by
  let I := Ideal.span {g}
  let J := Ideal.span {φ g}
  have hle : I ≤ J.comap φ :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span rfl)
  let ψ := Ideal.quotientMap J φ hle
  let q := Ideal.Quotient.mk I
  refine ⟨ψ, q h, Ideal.quotientMap_surjective hs, ?_, ?_⟩
  · intro hh0
    obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hh0)
    have hhφ : φ h = 0 := by
      rw [← RingHom.mem_ker,hk]
      exact Ideal.subset_span rfl
    rw [hc,map_mul] at hhφ
    have hc' : c ∈ RingHom.ker φ := (mul_eq_zero.mp hhφ).resolve_left hn
    have hnt : RingHom.ker φ ≠ ⊤ := by
      intro he
      have h1 : 1 ∈ RingHom.ker φ := he ▸ Submodule.mem_top
      exact one_ne_zero (by rwa [RingHom.mem_ker,map_one] at h1)
    exact hh (by rw [hc,pow_two]; exact Ideal.mul_mem_mul hg (le_maximalIdeal hnt hc'))
  · have hhφ : φ h = 0 := by
      rw [← RingHom.mem_ker,hk]
      exact Ideal.subset_span rfl
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · intro x hx
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk J (φ x) = 0 at hx
      obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
      obtain ⟨y,rfl⟩ := hs c
      have hxy : x - g*y ∈ Ideal.span {h} := by
        rw [← hk, RingHom.mem_ker, map_sub, map_mul,hc,sub_self]
      obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp hxy
      have hq : q g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      have he := congrArg q hw
      rw [map_sub,map_mul,hq,zero_mul,sub_zero,map_mul] at he
      exact Ideal.mem_span_singleton.mpr ⟨_,he⟩
    · change Ideal.Quotient.mk J (φ h) = 0
      rw [hhφ,map_zero]

theorem sign_vertical {S : Type u} [CommRing S] [IsRegularLocalRing S]
    [IsAdicComplete (maximalIdeal S) S] (hr : Ramified S)
    (M N : Type u) [AddCommGroup M] [Module S M] [Module.Finite S M]
    [AddCommGroup N] [Module S N] [Module.Finite S N]
    (hfin : IsFiniteLength S (M ⊗[S] N))
    (hM : (ringChar (ResidueField S) : S) ∈ Module.annihilator S M)
    (hN : (ringChar (ResidueField S) : S) ∈ Module.annihilator S N) :
    SignAt S M N := by
  have := isDomain_of_isRegularLocalRing S
  let p := ringChar (ResidueField S)
  let d := (maximalIdeal S).spanFinrank
  obtain ⟨V,_,_,_,_,φ,h,hV,hs,_,hh,hk⟩ := ramified_presentation S hr
  let T := IterPS V d
  let I := Ideal.span {(p:T)}
  let C := T ⧸ I
  obtain ⟨hm,hp⟩ := iter_uniformizer V p hV d
  have hd : (maximalIdeal T).spanFinrank = d+1 := by
    have he := IsRegularLocalRing.spanFinrank_maximalIdeal (R := IterPS V d)
    rw [iter_regular_dim,IsDiscreteValuationRing.ringKrullDim_eq_one,add_comm] at he
    exact_mod_cast he
  obtain ⟨hreg, hdim⟩ := isRegularLocalRing_quotient_span_singleton hd hm hp
  have heq : ringKrullDim S = ringKrullDim C := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := C), hdim]
    exact IsRegularLocalRing.spanFinrank_maximalIdeal.symm
  have hI : (maximalIdeal V).map (iterC V d) = I := by
    rw [hV, Ideal.map_span, Set.image_singleton, map_natCast]
  have e : C ≃+* IterPS (ResidueField V) d :=
    (Ideal.quotEquivOfEq hI.symm).trans (iterQuotEquiv (maximalIdeal V) d)
  have hC : Strong C := strong_of_ringEquiv e.symm (field_series_strong _ d)
  have hpφ : φ (p:T) ≠ 0 := by rw [map_natCast]; exact hr.1
  have hpm : φ (p:T) ∈ maximalIdeal S := by
    exact (map_maximalIdeal_of_surjective φ hs).le (Ideal.mem_map_of_mem φ hm)
  obtain ⟨ψ,l,hψ,hl,hk'⟩ := exchange_relations φ hs h hh hk (p:T) hm hpφ
  exact sign_via_hypersurface S C (φ (p:T)) hpφ hpm ψ hψ l hl hk' heq hC M N hfin
    (by rw [map_natCast]; exact hM) (by rw [map_natCast]; exact hN)

theorem sign_vertical_pair {S : Type u} [CommRing S] [IsRegularLocalRing S]
    [IsAdicComplete (maximalIdeal S) S] (hr : Ramified S)
    (P Q : Ideal S) (ht : IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)))
    (hp : (ringChar (ResidueField S) : S) ∈ P)
    (hq : (ringChar (ResidueField S) : S) ∈ Q) : PairSign P Q := by
  have h₀ := sign_vertical hr (S ⧸ P) (S ⧸ Q) ht
    (by rwa [Ideal.annihilator_quotient]) (by rwa [Ideal.annihilator_quotient])
  unfold SignAt at h₀
  rw [Module.supportDim_quotient_eq_ringKrullDim, Module.supportDim_quotient_eq_ringKrullDim] at h₀
  exact h₀

end Serre

namespace Serre

/-- The remaining sign problem, with the left factor chosen horizontal. -/
def HorizontalCase : Prop :=
  ∀ (S : Type u) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    Ramified S →
    ∀ P Q : Ideal S, ∀ [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      P ≤ maximalIdeal S ^ 2 → Q ≤ maximalIdeal S ^ 2 →
      (¬ P ≤ Q) → (¬ Q ≤ P) → (¬ CutByRegular P) → (¬ CutByRegular Q) →
      (ringChar (ResidueField S) : S) ∉ P → PairSign P Q

theorem core_of_horizontal (h : HorizontalCase.{u}) : Core.{u} := by
  intro S _ _ _ hr P Q _ _ ht hp hq hpq hqp cp cq
  by_cases h₁ : (ringChar (ResidueField S) : S) ∈ P
  · by_cases h₂ : (ringChar (ResidueField S) : S) ∈ Q
    · exact sign_vertical_pair hr P Q ht h₁ h₂
    · exact (h S hr Q P ((TensorProduct.comm _ _ _).isFiniteLength ht)
        hq hp hqp hpq cq cp h₂).swap
  · exact h S hr P Q ht hp hq hpq hqp cp cq h₁

theorem reduce_to_horizontal (h : HorizontalCase.{u})
    (S : Type u) [CommRing S] [IsRegularLocalRing S] : Positive S :=
  reduce_to_core (core_of_horizontal h) S

end Serre
end

section
open IsLocalRing TensorProduct
universe u
namespace Serre

lemma trivial_of_injective_smul {S X : Type u} [CommRing S] [IsLocalRing S]
    [AddCommGroup X] [Module S X] (h : IsFiniteLength S X)
    (x : S) (hx : x ∈ maximalIdeal S) (f : X →ₗ[S] X) (hf : Function.Injective f)
    (he : ∀ y, f y = x • y) : Subsingleton X := by
  obtain ⟨hn, ha⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp h
  have hsur := IsArtinian.surjective_of_injective_endomorphism f hf
  have hle : (⊤ : Submodule S X) ≤ maximalIdeal S • (⊤ : Submodule S X) := by
    intro y _
    obtain ⟨z,rfl⟩ := hsur y
    rw [he]
    exact Submodule.smul_mem_smul hx Submodule.mem_top
  have h0 := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal S)
    (⊤ : Submodule S X) (IsNoetherian.noetherian _) hle
    (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal S) bot_ne_top).ge
  exact (subsingleton_iff_forall_eq 0).mpr fun a => by
    exact (show a ∈ (⊥ : Submodule S X) from h0 ▸ Submodule.mem_top)

lemma tor_shift_regular {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (M N : Type u) [AddCommGroup M] [Module S M] [Module.Finite S M]
    [AddCommGroup N] [Module S N] [Module.Finite S N]
    (ht : IsFiniteLength S (M ⊗[S] N)) (x : S) (hm : x ∈ maximalIdeal S)
    (hx : IsSMulRegular N x) (i : ℕ)
    (h : Subsingleton (torMod S M (N ⧸ LinearMap.range (x • LinearMap.id (R := S) (M := N)))
      (i+1))) : Subsingleton (torMod S M N i) := by
  let f := x • LinearMap.id (R := S) (M := N)
  obtain ⟨δ,hδ,_,_⟩ := horseshoe_tor_les M f (LinearMap.range f).mkQ hx
    (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _).symm
  have hinj : Function.Injective (torMap M f i) := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨z,rfl⟩ := (hδ i t).mp ht
    rw [Subsingleton.elim z 0,map_zero]
  exact trivial_of_injective_smul
    (Module.length_ne_top_iff.mp (tor_length_ne_top_of_isFiniteLength_tensor M N ht i))
    x hm _ hinj (torMap_smul M N x i)

lemma tor_peel {S : Type u} [CommRing S] [IsRegularLocalRing S]
    {M : Type u} [AddCommGroup M] [Module S M] [Module.Finite S M]
    (N : Type u) [AddCommGroup N] [Module S N] [Module.Finite S N]
    (ht : IsFiniteLength S (M ⊗[S] N)) (z : List S) (hr : KRegular N z)
    (hm : ∀ x ∈ z, x ∈ maximalIdeal S) (i : ℕ)
    (h : ∀ (L : Type u) [AddCommGroup L] [Module S L] [Module.Finite S L],
      IsFiniteLength S (M ⊗[S] L) → Subsingleton (torMod S M L (i+z.length))) :
    Subsingleton (torMod S M N i) := by
  induction z generalizing N i with
  | nil => exact h N ht
  | cons x z ih =>
    obtain ⟨hx, hz⟩ := hr
    let W := LinearMap.range (x • LinearMap.id (R := S) (M := N))
    have hf : IsFiniteLength S (M ⊗[S] (N ⧸ W)) :=
      ht.of_surjective (LinearMap.lTensor_surjective M W.mkQ_surjective)
    apply tor_shift_regular M N ht x (hm _ List.mem_cons_self) hx i
    exact ih (N ⧸ W) hf hz (fun y hy => hm _ (List.mem_cons_of_mem x hy)) (i+1)
      (fun L _ _ _ hL => by rw [show i+1+z.length = i+(x::z).length by simp; omega]; exact h L hL)

lemma tor_vanish_depth {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (M N : Type u) [AddCommGroup M] [Module S M] [Module.Finite S M]
    [AddCommGroup N] [Module S N] [Module.Finite S N]
    (ht : IsFiniteLength S (M ⊗[S] N)) (x y : List S)
    (hx : KRegular M x) (hy : KRegular N y)
    (hxm : ∀ t ∈ x, t ∈ maximalIdeal S) (hym : ∀ t ∈ y, t ∈ maximalIdeal S)
    (i : ℕ) (hi : (maximalIdeal S).spanFinrank < i+x.length+y.length) :
    Subsingleton (torMod S M N i) := by
  apply tor_peel N ht y hy hym i
  intro L _ _ _ hL
  obtain ⟨e⟩ := torSymm (R := S) (i+y.length) M L
  have : Subsingleton (torMod S L M (i+y.length)) := by
    apply tor_peel M ((TensorProduct.comm _ _ _).isFiniteLength hL) x hx hxm
    intro K _ _ _ _
    exact tor_subsingleton_of_hasFiniteProjRes L _ K
      (hasFiniteProjRes_of_isRegularLocalRing S K) _ (by omega)
  exact e.toEquiv.subsingleton

lemma positive_of_regular_sequences {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (M N : Type u) [AddCommGroup M] [Module S M] [Module.Finite S M]
    [AddCommGroup N] [Module S N] [Module.Finite S N]
    (ht : IsFiniteLength S (M ⊗[S] N)) (x y : List S)
    (hx : RingTheory.Sequence.IsRegular M x) (hy : RingTheory.Sequence.IsRegular N y)
    (hxm : ∀ t ∈ x, t ∈ maximalIdeal S) (hym : ∀ t ∈ y, t ∈ maximalIdeal S)
    (hd : (maximalIdeal S).spanFinrank ≤ x.length+y.length) :
    0 < intersectionMultiplicity S M N := by
  have := hx.nontrivial
  have := hy.nontrivial
  exact tor_zero_pos M N ht (fun i => tor_vanish_depth M N ht x y
    (KRegular.of_regular hx) (KRegular.of_regular hy) hxm hym (i+1) (by omega))

end Serre

namespace Serre
lemma sequence_of_depth {S M : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [AddCommGroup M] [Module S M] [Module.Finite S M] [Nontrivial M]
    {n : ℕ} (h : (n : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of S M)) :
    ∃ x : List S, RingTheory.Sequence.IsRegular M x ∧
      (∀ r ∈ x, r ∈ maximalIdeal S) ∧ n ≤ x.length := by
  cases n with
  | zero => exact ⟨[],RingTheory.Sequence.IsRegular.nil S M, by simp⟩
  | succ k =>
    by_contra h'
    rw [IsLocalRing.depth_eq_sSup_length_isRegular] at h
    have hd : ((k+1 : ℕ) : ℕ∞) ≤ k := by
      refine h.trans (sSup_le ?_)
      rintro _ ⟨rs,hreg,hm,rfl⟩
      exact_mod_cast Nat.le_of_lt_succ (lt_of_not_ge fun ge => h' ⟨rs,hreg,hm,ge⟩)
    exact Nat.not_succ_le_self k (by exact_mod_cast hd)

theorem positive_of_depth {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (M N : Type u) [AddCommGroup M] [Module S M] [Module.Finite S M] [Nontrivial M]
    [AddCommGroup N] [Module S N] [Module.Finite S N] [Nontrivial N]
    (ht : IsFiniteLength S (M ⊗[S] N))
    (hd : ((maximalIdeal S).spanFinrank : ℕ∞) ≤
      IsLocalRing.depth (ModuleCat.of S M) + IsLocalRing.depth (ModuleCat.of S N)) :
    0 < intersectionMultiplicity S M N := by
  let d := (maximalIdeal S).spanFinrank
  have cut : ∃ a b : ℕ, (a : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of S M) ∧
      (b : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of S N) ∧ d ≤ a+b := by
    cases he : IsLocalRing.depth (ModuleCat.of S M) with
    | top => exact ⟨d,0,le_top,by simp,by simp⟩
    | coe a =>
      cases hf : IsLocalRing.depth (ModuleCat.of S N) with
      | top => exact ⟨a,d,le_rfl,le_top,Nat.le_add_left _ _⟩
      | coe b =>
        rw [he,hf] at hd
        exact ⟨a,b,le_rfl,le_rfl,by exact_mod_cast hd⟩
  obtain ⟨a,b,ha,hb,hab⟩ := cut
  obtain ⟨x,hx,hxm,hxa⟩ := sequence_of_depth (M := M) ha
  obtain ⟨y,hy,hym,hyb⟩ := sequence_of_depth (M := N) hb
  exact positive_of_regular_sequences M N ht x y hx hy hxm hym (hab.trans (Nat.add_le_add hxa hyb))

end Serre
end

section
open IsLocalRing Ideal TensorProduct Function
universe u
namespace Serre

lemma rad_comap_sup {T R : Type u} [CommRing T] [CommRing R] [IsLocalRing T]
    [IsLocalRing R] (φ : T →+* R) (hs : Surjective φ)
    (P Q : Ideal R) (hpq : (P ⊔ Q).radical = maximalIdeal R) :
    (P.comap φ ⊔ Q.comap φ).radical = maximalIdeal T := by
  have he : P.comap φ ⊔ Q.comap φ = (P ⊔ Q).comap φ := by
    refine le_antisymm (sup_le (comap_mono le_sup_left) (comap_mono le_sup_right)) ?_
    intro x hx
    obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp (show φ x ∈ P ⊔ Q from hx)
    obtain ⟨c,rfl⟩ := hs a
    refine Submodule.mem_sup.mpr ⟨c,ha,x-c,?_,by abel⟩
    rw [mem_comap, map_sub, ← he, add_sub_cancel_left]
    exact hb
  rw [he, ← comap_radical, hpq]
  exact eq_maximalIdeal (comap_isMaximal_of_surjective φ hs)

lemma dim_comap {T R : Type u} [CommRing T] [CommRing R]
    (φ : T →+* R) (hs : Surjective φ) (P : Ideal R) :
    ringKrullDim (T ⧸ P.comap φ) = ringKrullDim (R ⧸ P) := by
  let ψ := (Ideal.Quotient.mk P).comp φ
  have he : P.comap φ = RingHom.ker ψ := by
    ext x
    rw [mem_comap, RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  rw [he, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective
    (show Surjective ψ from Ideal.Quotient.mk_surjective.comp hs))]

/-- The dimension bound for primes in a complete ramified regular local ring. -/
theorem ramified_dim_bound {R : Type u} [CommRing R] [IsRegularLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (h : Ramified R)
    (P Q : Ideal R) [P.IsPrime] [Q.IsPrime]
    (ht : IsFiniteLength R ((R ⧸ P) ⊗[R] (R ⧸ Q))) :
    ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) ≤ ringKrullDim R := by
  let d := (maximalIdeal R).spanFinrank
  obtain ⟨V,_,_,_,_,φ,g,hV,hs,hm,hn,hk⟩ := ramified_presentation R h
  let T := IterPS V d
  let p := P.comap φ
  let q := Q.comap φ
  have hr := radical_of_finite P Q ‹P.IsPrime›.ne_top ‹Q.IsPrime›.ne_top ht
  have hr' := rad_comap_sup φ hs P Q hr
  have hdvr := dvr_positivity _ hV d p q hr'
  let e : T ⧸ Ideal.span {g} ≃+* R := (quotEquivOfEq hk.symm).trans
    (RingHom.quotientKerEquivOfSurjective hs)
  have hg : φ g = 0 := by
    rw [← RingHom.mem_ker, hk]
    exact subset_span rfl
  have hz := vanish_common_parameter T g hm (fun he => hn (he ▸ Ideal.zero_mem _))
    (IsRegularLocalRing.of_ringEquiv e.symm) p q
    (by rw [mem_comap,hg]; exact P.zero_mem)
    (by rw [mem_comap,hg]; exact Q.zero_mem) hr'
  have hlt : ringKrullDim (T ⧸ p) + ringKrullDim (T ⧸ q) < ringKrullDim T :=
    lt_of_le_of_ne hdvr.1 (fun he => (ne_of_gt (hdvr.2 he)) hz)
  have hT : ringKrullDim T = ((d+1 : ℕ) : WithBot ℕ∞) := by
    rw [iter_regular_dim, IsDiscreteValuationRing.ringKrullDim_eq_one, add_comm]
    push_cast
    rfl
  obtain ⟨r,hr⟩ := ringKrullDim_quotient_eq_natCast P ‹P.IsPrime›.ne_top
  obtain ⟨s,hs'⟩ := ringKrullDim_quotient_eq_natCast Q ‹Q.IsPrime›.ne_top
  rw [dim_comap φ hs P,dim_comap φ hs Q,hr,hs',hT] at hlt
  rw [hr,hs',← IsRegularLocalRing.spanFinrank_maximalIdeal]
  exact_mod_cast Nat.le_of_lt_succ (show r+s < d+1 by exact_mod_cast hlt)

end Serre
end

section
open IsLocalRing Ideal TensorProduct Function
universe u
namespace Serre

variable {R : Type u} [CommRing R]

lemma dim_lt_of_lt_prime [IsNoetherianRing R] [IsLocalRing R]
    {P Q : Ideal R} [P.IsPrime] [Q.IsPrime] (h : P < Q) :
    ringKrullDim (R ⧸ Q) < ringKrullDim (R ⧸ P) := by
  letI : IsLocalRing (R ⧸ P) := local_quot _
  let q := Ideal.Quotient.mk P
  have hn : Q.map q ≠ ⊥ := fun e => h.not_ge (by
    have h' := (map_eq_bot_iff_le_ker q).mp e
    rwa [show RingHom.ker q = P from Ideal.mk_ker] at h')
  have : (Q.map q).IsPrime :=
    map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact h.le)
  have he := dim_drop_quot hn this.ne_top
  rwa [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE h.le)] at he

/-- A system of parameters on a prime quotient, with representatives in the ambient ring. -/
structure TestSequence [IsLocalRing R] (P : Ideal R) where
  xs : List R
  mem : ∀ x ∈ xs, x ∈ maximalIdeal R
  rad : (P ⊔ Ideal.ofList xs).radical = maximalIdeal R
  dim : ringKrullDim (R ⧸ P) = (xs.length : WithBot ℕ∞)

lemma exists_testSequence [IsNoetherianRing R] [IsLocalRing R]
    (P : Ideal R) [P.IsPrime] : Nonempty (TestSequence P) := by
  let q := Ideal.Quotient.mk P
  letI : IsLocalRing (R ⧸ P) := local_quot _
  have hs : Surjective q := Ideal.Quotient.mk_surjective
  obtain ⟨a,ha⟩ := ringKrullDim_quotient_eq_natCast P ‹P.IsPrime›.ne_top
  obtain ⟨z,hz,hr⟩ := exists_parameters a (R ⧸ P) ha
  choose f hf using fun i => hs (z i)
  let xs := List.ofFn f
  have hm : (maximalIdeal (R ⧸ P)).comap q = maximalIdeal R :=
    eq_maximalIdeal (comap_isMaximal_of_surjective q hs)
  refine ⟨xs,?_,?_,by simp [ha,xs]⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    rw [← hm, mem_comap,hf]
    exact hz _
  · have he : (Ideal.ofList xs).map q = Ideal.span (Set.range z) := by
      rw [ofList, map_span]
      congr 1
      ext y
      simp [xs, hf]
    rw [← hm, ← hr, ← he, comap_radical, comap_map_of_surjective q hs,
      ← RingHom.ker_eq_comap_bot, show RingHom.ker q = P from Ideal.mk_ker, sup_comm]

def Over (I : Ideal R) (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  I ≤ (Module.annihilator R M).radical

lemma Over.self (I : Ideal R) : Over I (R ⧸ I) := by
  unfold Over
  rw [Ideal.annihilator_quotient]
  exact le_radical

lemma Over.support {I : Ideal R} {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : Over I M) : Module.support R M ⊆ Module.support R (R ⧸ I) := by
  intro p hp
  rw [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
  rw [Module.mem_support_iff_of_finite] at hp
  exact h.trans (p.isPrime.radical_le_iff.mpr hp)

lemma Over.dim {I : Ideal R} {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : Over I M) : Module.supportDim R M ≤ ringKrullDim (R ⧸ I) := by
  rw [← Module.supportDim_quotient_eq_ringKrullDim]
  exact Order.krullDim_le_of_strictMono (fun a => ⟨a.1, h.support a.2⟩) (fun _ _ h => h)

lemma Over.finite [IsNoetherianRing R] {I : Ideal R} {M N : Type u}
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (h : Over I M) (ht : IsFiniteLength R ((R ⧸ I) ⊗[R] N)) :
    IsFiniteLength R (M ⊗[R] N) := by
  rw [isFiniteLength_iff_supportDim_le_zero] at ht ⊢
  have hs : Module.support R (M ⊗[R] N) ⊆ Module.support R ((R ⧸ I) ⊗[R] N) :=
    support_tensor_subset_inter.trans
      ((Set.inter_subset_inter_left _ h.support).trans inter_subset_support_tensor)
  exact (Order.krullDim_le_of_strictMono (fun a => ⟨a.1, hs a.2⟩) (fun _ _ h => h)).trans ht

lemma Over.quotient {P Q : Ideal R} [Q.IsPrime] : Over P (R ⧸ Q) ↔ P ≤ Q := by
  unfold Over
  rw [Ideal.annihilator_quotient, ‹Q.IsPrime›.radical]

lemma Over.mono {I : Ideal R} {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (h : Over I M)
    (e : Module.annihilator R M ≤ Module.annihilator R N) : Over I N :=
  h.trans (Ideal.radical_mono e)

lemma Over.of_injective {I : Ideal R} {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (h : Over I M) (f : N →ₗ[R] M) (hf : Injective f) :
    Over I N := h.mono (by
  intro a ha
  apply Module.mem_annihilator.mpr
  intro x
  apply hf
  rw [map_smul,map_zero]
  exact Module.mem_annihilator.mp ha _)

lemma Over.of_surjective {I : Ideal R} {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (h : Over I M) (f : M →ₗ[R] N) (hf : Surjective f) :
    Over I N := h.mono (by
  intro a ha
  apply Module.mem_annihilator.mpr
  intro x
  obtain ⟨y,rfl⟩ := hf x
  rw [← map_smul, Module.mem_annihilator.mp ha,map_zero])

variable [IsLocalRing R] [IsNoetherianRing R]

lemma TestSequence.sign {P : Ideal R} (t : TestSequence P)
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M] (h : Over P M) :
    (∀ k,IsFiniteLength R (KH R M t.xs k)) ∧
    (Module.supportDim R M < ringKrullDim (R ⧸ P) → koszulEuler R M t.xs = 0) ∧
    (Module.supportDim R M = ringKrullDim (R ⧸ P) → 0 < koszulEuler R M t.xs) := by
  rw [t.dim]
  apply koszul_sign t.xs t.mem M
  rcases subsingleton_or_nontrivial M with hs|hn
  · exact .inr hs
  left
  have ha : Module.annihilator R M ≠ ⊤ :=
    fun e => not_nontrivial_iff_subsingleton.mpr (Module.annihilator_eq_top_iff.mp e) hn
  refine le_antisymm ((maximalIdeal.isMaximal R).isPrime.radical_le_iff.mpr
    (sup_le (le_maximalIdeal ha) (Ideal.span_le.mpr fun x hx => t.mem x hx))) ?_
  rw [← t.rad,Ideal.radical_sup (Module.annihilator R M)]
  exact Ideal.radical_mono (sup_le_sup h le_radical)

lemma TestSequence.positive {P : Ideal R} (t : TestSequence P) :
    0 < koszulEuler R (R ⧸ P) t.xs :=
  (t.sign (Over.self P)).2.2 (Module.supportDim_quotient_eq_ringKrullDim _)

end Serre

namespace Serre

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {P : Ideal R} {M M' N : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup M'] [Module R M'] [Module.Finite R M']
    [AddCommGroup N] [Module R N] [Module.Finite R N]

lemma TestSequence.sub {P : Ideal R} (t : TestSequence P) [Subsingleton M] :
    koszulEuler R M t.xs = 0 := by
  have h : Over P M := by
    unfold Over
    rw [Module.annihilator_eq_top_iff.mpr inferInstance]
    exact le_top.trans le_radical
  apply (t.sign h).2.1
  rw [t.dim,Module.supportDim_eq_bot_of_subsingleton]
  exact WithBot.bot_lt_coe (t.xs.length : ℕ∞)

lemma TestSequence.congr (t : TestSequence P) (e : M ≃ₗ[R] M') (h : Over P M) :
    koszulEuler R M t.xs = koszulEuler R M' t.xs := by
  let Z := (⊥ : Submodule R M)
  have hz : LinearMap.range Z.subtype = LinearMap.ker e.toLinearMap := by
    rw [Submodule.range_subtype,LinearMap.ker_eq_bot.mpr e.injective]
  rw [koszul_additive Z.subtype e.toLinearMap Z.subtype_injective e.surjective hz t.xs
    (t.sign (h.of_injective Z.subtype Z.subtype_injective)).1 (t.sign h).1
    (t.sign (h.of_surjective e.toLinearMap e.surjective)).1, t.sub,zero_add]

end Serre
namespace Serre

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
    {P : Ideal R} [P.IsPrime]

/-- An intersection pairing vanishing on the proper closed subsets of a prime quotient
is determined by its value on that quotient and one parameter Euler characteristic. -/
theorem proportional (t : TestSequence P)
    (M N : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (ht : IsFiniteLength R ((R ⧸ P) ⊗[R] N)) (hm : Over P M)
    (hl : ∀ (J : Ideal R) [J.IsPrime], P < J →
      intersectionMultiplicity R (R ⧸ J) N = 0) :
    intersectionMultiplicity R M N * koszulEuler R (R ⧸ P) t.xs =
      koszulEuler R M t.xs * intersectionMultiplicity R (R ⧸ P) N := by
  refine prime_filtration_ind R M (fun L _ _ _ => Over P L →
    intersectionMultiplicity R L N * koszulEuler R (R ⧸ P) t.xs =
      koszulEuler R L t.xs * intersectionMultiplicity R (R ⧸ P) N) ?_ ?_ ?_ ?_ hm
  · intro L _ _ _ hs _
    rw [interMult_eq_zero_of_subsingleton_left,t.sub (M := L),zero_mul,zero_mul]
  · intro A B _ _ _ _ _ _ e hA hB
    have ha := hB.of_injective e.toLinearMap e.injective
    rw [← interMult_congr e (LinearEquiv.refl R N), ← t.congr e ha]
    exact hA ha
  · intro A B C _ _ _ _ _ _ _ _ _ f g hf hfg hg hA hC hB
    have ha := hB.of_injective f hf
    have hc := hB.of_surjective g hg
    rw [(biadditive R A B C N f g hf hfg hg (hB.finite ht)).1,
      koszul_additive f g hf hg hfg.linearMap_ker_eq.symm t.xs
        (t.sign ha).1 (t.sign hB).1 (t.sign hc).1, add_mul,
      (add_mul _ _ _),hA ha,hC hc]
  · intro J _ hJ
    rcases (Over.quotient.mp hJ).eq_or_lt with rfl|hj
    · exact mul_comm _ _
    have he := (t.sign hJ).2.1 (by
      rw [Module.supportDim_quotient_eq_ringKrullDim]
      exact dim_lt_of_lt_prime hj)
    rw [he,hl J hj,zero_mul,zero_mul]

end Serre
end

section
open IsLocalRing Ideal TensorProduct Function
universe u
namespace Serre

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
    {P Q : Ideal R} [P.IsPrime] [Q.IsPrime]

def LowerZero (P Q : Ideal R) : Prop :=
  ∀ (J K : Ideal R) [J.IsPrime] [K.IsPrime], P ≤ J → Q ≤ K → (P < J ∨ Q < K) →
    intersectionMultiplicity R (R ⧸ J) (R ⧸ K) = 0

lemma LowerZero.swap (h : LowerZero P Q) : LowerZero Q P := by
  intro J K _ _ h₁ h₂ he
  rw [interMult_comm]
  exact h K J h₂ h₁ he.symm

lemma finite_both {M N : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (ht : IsFiniteLength R ((R ⧸ P) ⊗[R] (R ⧸ Q))) (hm : Over P M) (hn : Over Q N) :
    IsFiniteLength R (M ⊗[R] N) :=
  (TensorProduct.comm R N M).isFiniteLength
    (hn.finite ((TensorProduct.comm R M _).isFiniteLength (hm.finite ht)))

lemma LowerZero.over_right (h : LowerZero P Q)
    (ht : IsFiniteLength R ((R ⧸ P) ⊗[R] (R ⧸ Q))) {J : Ideal R} [J.IsPrime] (hj : P < J)
    {N : Type u} [AddCommGroup N] [Module R N] [Module.Finite R N] (hn : Over Q N) :
    intersectionMultiplicity R (R ⧸ J) N = 0 := by
  have hJ : Over P (R ⧸ J) := Over.quotient.mpr hj.le
  refine prime_filtration_ind R N (fun L _ _ _ => Over Q L →
    intersectionMultiplicity R (R ⧸ J) L = 0) ?_ ?_ ?_ ?_ hn
  · intro L _ _ _ hs _
    exact interMult_eq_zero_of_subsingleton_right
  · intro A B _ _ _ _ _ _ e hA hB
    rw [← interMult_congr (LinearEquiv.refl R (R ⧸ J)) e]
    exact hA (hB.of_injective e.toLinearMap e.injective)
  · intro A B C _ _ _ _ _ _ _ _ _ f g hf hfg hg hA hC hB
    have hfin := (TensorProduct.comm R _ _).isFiniteLength (finite_both ht hJ hB)
    rw [(biadditive R A B C (R ⧸ J) f g hf hfg hg hfin).2,
      hA (hB.of_injective f hf), hC (hB.of_surjective g hg), add_zero]
  · intro K _ hK
    exact h J K hj.le (Over.quotient.mp hK) (.inl hj)

theorem proportional_both (t : TestSequence P) (s : TestSequence Q) (h : LowerZero P Q)
    (ht : IsFiniteLength R ((R ⧸ P) ⊗[R] (R ⧸ Q)))
    {M N : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hm : Over P M) (hn : Over Q N) :
    intersectionMultiplicity R M N *
        (koszulEuler R (R ⧸ P) t.xs * koszulEuler R (R ⧸ Q) s.xs) =
      koszulEuler R M t.xs * koszulEuler R N s.xs *
        intersectionMultiplicity R (R ⧸ P) (R ⧸ Q) := by
  have h1 := proportional t M N (finite_both ht (Over.self P) hn) hm
    (fun _ _ hj => h.over_right ht hj hn)
  have h2 := proportional s N (R ⧸ P) ((TensorProduct.comm _ _ _).isFiniteLength ht) hn
    (fun J _ hj => h.swap J P hj.le le_rfl (.inl hj))
  rw [interMult_comm (R := R) N, interMult_comm (R := R) (R ⧸ Q)] at h2
  rw [← mul_assoc,h1,mul_assoc,h2,mul_assoc]

/-- A formal difference of finite modules supported on V(P). -/
structure Cycle (P : Ideal R) where
  pos : ModuleCat.{u} R
  neg : ModuleCat.{u} R
  fp : Module.Finite R pos
  fn' : Module.Finite R neg
  hp : Over P pos
  hn : Over P neg

instance Cycle.instFp {R : Type u} [CommRing R] {J : Ideal R} (obj : Cycle J) : Module.Finite R obj.pos := obj.fp
instance Cycle.instFn' {R : Type u} [CommRing R] {J : Ideal R} (obj : Cycle J) : Module.Finite R obj.neg := obj.fn'

noncomputable def Cycle.value (c : Cycle P) (t : TestSequence P) : ℤ :=
  koszulEuler R c.pos t.xs - koszulEuler R c.neg t.xs

noncomputable def Cycle.pair (x : Cycle P) (y : Cycle Q) : ℤ :=
  (intersectionMultiplicity R x.pos y.pos -
    intersectionMultiplicity R x.neg y.pos) -
   (intersectionMultiplicity R x.pos y.neg -
    intersectionMultiplicity R x.neg y.neg)

theorem Cycle.formula (x : Cycle P) (y : Cycle Q)
    (t : TestSequence P) (s : TestSequence Q) (h : LowerZero P Q)
    (ht : IsFiniteLength R ((R ⧸ P) ⊗[R] (R ⧸ Q))) :
    x.pair y * (koszulEuler R (R ⧸ P) t.xs * koszulEuler R (R ⧸ Q) s.xs) =
      x.value t * y.value s * intersectionMultiplicity R (R ⧸ P) (R ⧸ Q) := by
  unfold Cycle.pair Cycle.value
  rw [sub_mul,sub_mul,sub_mul,proportional_both t s h ht x.hp y.hp,
    proportional_both t s h ht x.hn y.hp,proportional_both t s h ht x.hp y.hn,
    proportional_both t s h ht x.hn y.hn]
  ring

theorem sign_of_positive_cycle (x : Cycle P) (y : Cycle Q)
    (t : TestSequence P) (s : TestSequence Q) (h : LowerZero P Q)
    (ht : IsFiniteLength R ((R ⧸ P) ⊗[R] (R ⧸ Q)))
    (hx : 0 < x.value t) (hy : 0 < y.value s) (he : 0 < x.pair y) :
    0 < intersectionMultiplicity R (R ⧸ P) (R ⧸ Q) := by
  exact pos_of_mul_pos_right (by rw [← x.formula y t s h ht]
                                 exact mul_pos he (mul_pos t.positive s.positive))
    (mul_pos hx hy).le

/-- Having an operation which acts by different factors on the product and on its
two factors forces the underdimensional pairing to vanish. -/
theorem vanishing_of_scaling (x : Cycle P) (y : Cycle Q)
    (t : TestSequence P) (s : TestSequence Q) (h : LowerZero P Q)
    (ht : IsFiniteLength R ((R ⧸ P) ⊗[R] (R ⧸ Q)))
    (a b c : ℤ) (hne : a*b ≠ c)
    (hx : x.value t = a * koszulEuler R (R ⧸ P) t.xs)
    (hy : y.value s = b * koszulEuler R (R ⧸ Q) s.xs)
    (he : x.pair y = c * intersectionMultiplicity R (R ⧸ P) (R ⧸ Q)) :
    intersectionMultiplicity R (R ⧸ P) (R ⧸ Q) = 0 := by
  have h0 := x.formula y t s h ht
  rw [he,hx,hy] at h0
  have h' : (a*b-c) * (koszulEuler R (R ⧸ P) t.xs * koszulEuler R (R ⧸ Q) s.xs) *
      intersectionMultiplicity R (R ⧸ P) (R ⧸ Q) = 0 := by
    linear_combination -h0
  exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero (sub_ne_zero.mpr hne)
    (mul_pos t.positive s.positive).ne')

end Serre

namespace Serre
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]

def PrimeVanishing (R : Type u) [CommRing R] [IsRegularLocalRing R] : Prop :=
  ∀ (P Q : Ideal R) [P.IsPrime] [Q.IsPrime],
    IsFiniteLength R ((R ⧸ P) ⊗[R] (R ⧸ Q)) →
    ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) < ringKrullDim R →
    intersectionMultiplicity R (R ⧸ P) (R ⧸ Q) = 0

lemma dimSum_drop {P Q J K : Ideal R} [P.IsPrime] [Q.IsPrime] [J.IsPrime] [K.IsPrime]
    (hJ : P ≤ J) (hK : Q ≤ K) (hlt : P < J ∨ Q < K) :
    ringKrullDim (R ⧸ J) + ringKrullDim (R ⧸ K) <
      ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) := by
  obtain ⟨a,ha⟩ := ringKrullDim_quotient_eq_natCast P ‹P.IsPrime›.ne_top
  obtain ⟨b,hb⟩ := ringKrullDim_quotient_eq_natCast Q ‹Q.IsPrime›.ne_top
  obtain ⟨c,hc⟩ := ringKrullDim_quotient_eq_natCast J ‹J.IsPrime›.ne_top
  obtain ⟨d,hd⟩ := ringKrullDim_quotient_eq_natCast K ‹K.IsPrime›.ne_top
  have h₁ : c ≤ a := by
    have := (Over.quotient.mpr hJ).dim
    rw [Module.supportDim_quotient_eq_ringKrullDim,hc,ha] at this
    exact_mod_cast this
  have h₂ : d ≤ b := by
    have := (Over.quotient.mpr hK).dim
    rw [Module.supportDim_quotient_eq_ringKrullDim,hd,hb] at this
    exact_mod_cast this
  rw [ha,hb,hc,hd]
  suffices c+d < a+b by exact_mod_cast this
  rcases hlt with hj|hk
  · have h := dim_lt_of_lt_prime hj
    rw [hc,ha] at h
    exact Nat.add_lt_add_of_lt_of_le (by exact_mod_cast h) h₂
  · have h := dim_lt_of_lt_prime hk
    rw [hd,hb] at h
    exact Nat.add_lt_add_of_le_of_lt h₁ (by exact_mod_cast h)

lemma PrimeVanishing.lower (v : PrimeVanishing R)
    {P Q : Ideal R} [P.IsPrime] [Q.IsPrime]
    (ht : IsFiniteLength R ((R ⧸ P) ⊗[R] (R ⧸ Q)))
    (hd : ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) ≤ ringKrullDim R) :
    LowerZero P Q := by
  intro J K _ _ hJ hK hlt
  exact v J K (finite_both ht (Over.quotient.mpr hJ) (Over.quotient.mpr hK))
    ((dimSum_drop hJ hK hlt).trans_le hd)

theorem vanishing_induction
    (step : ∀ (P Q : Ideal R) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength R ((R ⧸ P) ⊗[R] (R ⧸ Q)) →
      ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) < ringKrullDim R →
      LowerZero P Q → intersectionMultiplicity R (R ⧸ P) (R ⧸ Q) = 0) :
    PrimeVanishing R := by
  suffices hh : ∀ (n : ℕ) (P Q : Ideal R) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength R ((R ⧸ P) ⊗[R] (R ⧸ Q)) →
      ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) = (n : WithBot ℕ∞) →
      (n : WithBot ℕ∞) < ringKrullDim R →
      intersectionMultiplicity R (R ⧸ P) (R ⧸ Q) = 0 by
    intro P Q _ _ ht hd
    obtain ⟨a,ha⟩ := ringKrullDim_quotient_eq_natCast P ‹P.IsPrime›.ne_top
    obtain ⟨b,hb⟩ := ringKrullDim_quotient_eq_natCast Q ‹Q.IsPrime›.ne_top
    rw [ha,hb,← Nat.cast_add] at hd
    exact hh (a+b) P Q ht (by rw [ha,hb,Nat.cast_add]) hd
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P Q _ _ ht he hd
    apply step P Q ht (he.trans_lt hd)
    intro J K _ _ hJ hK hlt
    obtain ⟨a,ha⟩ := ringKrullDim_quotient_eq_natCast J ‹J.IsPrime›.ne_top
    obtain ⟨b,hb⟩ := ringKrullDim_quotient_eq_natCast K ‹K.IsPrime›.ne_top
    have hl := dimSum_drop hJ hK hlt
    rw [ha,hb,← Nat.cast_add,he] at hl
    exact ih (a+b) (by exact_mod_cast hl) J K
      (finite_both ht (Over.quotient.mpr hJ) (Over.quotient.mpr hK))
      (by rw [ha,hb,Nat.cast_add]) (hl.trans hd)

end Serre

namespace Serre
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]

/-- Only the pairing on two prime resolutions and on parameter tests is required. -/
def AdamsScales (R : Type u) [CommRing R] [IsRegularLocalRing R] : Prop :=
  ∀ (P Q : Ideal R) [P.IsPrime] [Q.IsPrime],
    IsFiniteLength R ((R ⧸ P) ⊗[R] (R ⧸ Q)) →
    ∃ (t : TestSequence P) (s : TestSequence Q),
    let d := (maximalIdeal R).spanFinrank
    ∃ (l m : ℤ) (x : Cycle P) (y : Cycle Q), 1 < l ∧ m ≠ 0 ∧
      l ^ t.xs.length * x.value t = m * l ^ d * koszulEuler R (R ⧸ P) t.xs ∧
      l ^ s.xs.length * y.value s = m * l ^ d * koszulEuler R (R ⧸ Q) s.xs ∧
      x.pair y = m^2 * l ^ d * intersectionMultiplicity R (R ⧸ P) (R ⧸ Q)

theorem vanishing_of_AdamsScales (h : AdamsScales R) : PrimeVanishing R := by
  apply vanishing_induction
  intro P Q _ _ ht hd hv
  let d := (maximalIdeal R).spanFinrank
  obtain ⟨t,s,l,m,x,y,hl,hm,hx,hy,he⟩ := h P Q ht
  rw [t.dim,s.dim,← IsRegularLocalRing.spanFinrank_maximalIdeal] at hd
  have hlt : t.xs.length + s.xs.length < d := by exact_mod_cast hd
  have calcFactor (k : ℕ) (hk : k ≤ d) (u w : ℤ)
      (hw : l^k * u = m * l^d * w) : u = m * l^(d-k) * w := by
    apply mul_left_cancel₀ (pow_ne_zero k ((zero_lt_one.trans hl).ne'))
    rw [hw]
    calc
      _ = m * l^(k+(d-k)) * w := by rw [Nat.add_sub_of_le hk]
      _ = _ := by rw [pow_add]; ring
  refine vanishing_of_scaling x y t s hv ht _ _ _ ?_
    (calcFactor _ (by omega) _ _ hx) (calcFactor _ (by omega) _ _ hy) he
  rw [show m * l^(d-t.xs.length) * (m * l^(d-s.xs.length)) =
      m^2 * l^((d-t.xs.length)+(d-s.xs.length)) by rw [pow_add]; ring]
  exact fun h' => (ne_of_gt (pow_lt_pow_right₀ hl (show d < (d-t.xs.length)+(d-s.xs.length)
    by omega))) (mul_left_cancel₀ (pow_ne_zero 2 hm) h')

end Serre
end

section
open IsLocalRing Ideal TensorProduct Function Pointwise
universe u
namespace Serre

lemma nonminimal_maximal {D : Type u} [CommRing D] [IsLocalRing D]
    (hd : 0 < ringKrullDim D) {p : Ideal D} (hp : p ∈ minimalPrimes D) :
    ¬ maximalIdeal D ≤ p := by
  intro he
  have hall : ∀ I : Ideal D, I.IsPrime → I.IsMaximal := by
    intro I hi
    have hle := le_maximalIdeal hi.ne_top
    have hπ : p ≤ I := hp.2 ⟨hi,bot_le⟩ (hle.trans he)
    rw [le_antisymm hle (he.trans hπ)]
    infer_instance
  apply hd.not_ge
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun c => ?_
  by_cases hc : c.length = 0
  · simp [hc]
  let i : Fin (c.length+1) := ⟨1,by omega⟩
  have hlt : (c 0).asIdeal < (c i).asIdeal := c.strictMono (by simp [i,Fin.lt_def])
  rw [eq_maximalIdeal (hall _ (c 0).isPrime),eq_maximalIdeal (hall _ (c i).isPrime)] at hlt
  exact (lt_irrefl _ hlt).elim

lemma cut_dimension {D : Type u} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    {r : ℕ} (hd : ringKrullDim D = ((r+1:ℕ) : WithBot ℕ∞))
    {x : D} (hm : x ∈ maximalIdeal D) (hx : ∀ p ∈ minimalPrimes D, x ∉ p) :
    ringKrullDim (D ⧸ span {x}) = (r:WithBot ℕ∞) := by
  have ha : Module.annihilator D D = ⊥ := by
    ext y
    simp only [Module.mem_annihilator,Submodule.mem_bot]
    exact ⟨fun h => by simpa using h 1,fun h z => by simp [h]⟩
  have hx' : ∀ p ∈ (Module.annihilator D D).minimalPrimes, x ∉ p := ha.symm ▸ hx
  have h := Module.supportDim_quotSMulTop_succ_eq_of_notMem_minimalPrimes_of_mem_maximalIdeal
    (R := D) (M := D) hx' hm
  have hs : span {x} = (x • (⊤ : Ideal D)) := by
    ext y
    simp only [mem_span_singleton,Submodule.mem_smul_pointwise_iff_exists,Submodule.mem_top,
      true_and,smul_eq_mul,dvd_def]
    exact ⟨fun ⟨a,ha⟩ => ⟨a,ha.symm⟩,fun ⟨a,ha⟩ => ⟨a,ha.symm⟩⟩
  have he : Module.supportDim D (QuotSMulTop x D) = ringKrullDim (D ⧸ span {x}) := by
    rw [hs]
    exact Module.supportDim_quotient_eq_ringKrullDim _
  have hnt : span {x} ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal D).ne_top
    ((span_singleton_le_iff_mem _).mpr hm)
  obtain ⟨d,hdd⟩ := ringKrullDim_quotient_eq_natCast _ hnt
  rw [he,Module.supportDim_self_eq_ringKrullDim,hd,hdd] at h
  rw [hdd]
  exact_mod_cast Nat.succ.inj (show d+1=r+1 by exact_mod_cast h)

lemma choose_linear_test {R : Type u} [CommRing R] [IsRegularLocalRing R]
    {d r : ℕ} (hd : (maximalIdeal R).spanFinrank = d+1)
    (I : Ideal R) (hnt : I ≠ ⊤) (hi : ringKrullDim (R ⧸ I) = ((r+1:ℕ):WithBot ℕ∞)) :
    ∃ x : R, x ∈ maximalIdeal R ∧ x ∉ maximalIdeal R ^ 2 ∧
      ringKrullDim ((R ⧸ Ideal.span {x}) ⧸ I.map (Ideal.Quotient.mk (Ideal.span {x}))) =
        (r : WithBot ℕ∞) := by
  let D := R ⧸ I
  have : Nontrivial D := Ideal.Quotient.nontrivial_iff.mpr hnt
  have : IsLocalRing D := local_quot I
  let q := Ideal.Quotient.mk I
  let S : Set (Ideal R) := insert (maximalIdeal R ^ 2) (Ideal.comap q '' minimalPrimes D)
  have hs : S.Finite := ((Ideal.finite_minimalPrimes_of_isNoetherianRing D ⊥).image
    (Ideal.comap q)).insert _
  have hp : ∀ J ∈ S, J ≠ maximalIdeal R ^ 2 → J ≠ maximalIdeal R ^ 2 → J.IsPrime := by
    intro J hJ hn _
    obtain ⟨p,hp,rfl⟩ := (Set.mem_insert_iff.mp hJ).resolve_left hn
    have := hp.1.1
    exact Ideal.comap_isPrime _ _
  have h : ¬ (maximalIdeal R : Set R) ⊆ ⋃ J ∈ S, (J : Set R) := by
    intro hc
    obtain ⟨J,hJ,hj⟩ := (Ideal.subset_union_prime_finite hs _ _ hp).mp hc
    rcases hJ with rfl|⟨p,hp,rfl⟩
    · exact maximalIdeal_not_le_sq hd hj
    have hD : 0 < ringKrullDim D := by rw [hi]; exact_mod_cast Nat.zero_lt_succ r
    apply nonminimal_maximal hD hp
    rw [← map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective,map_le_iff_le_comap]
    exact hj
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp h
  refine ⟨x,hx,fun e => hx' (Set.mem_biUnion (Set.mem_insert _ _) e),?_⟩
  rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup _ I),sup_comm,
    ← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup I _),
    Ideal.map_span,Set.image_singleton]
  apply cut_dimension hi
  · rw [← map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem q hx
  · intro p hp he
    exact hx' (Set.mem_biUnion (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hp)) he)

end Serre

namespace Serre

lemma rad_zero_quot {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I : Ideal R) (hnt : I ≠ ⊤) (h : ringKrullDim (R ⧸ I) = 0) :
    I.radical = maximalIdeal R := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hnt
  have : IsLocalRing (R ⧸ I) := local_quot _
  obtain ⟨f,_,h0⟩ := exists_parameters 0 (R ⧸ I) (by simpa using h)
  rw [Set.range_eq_empty,Ideal.span_empty] at h0
  let q := Ideal.Quotient.mk I
  have hc : (maximalIdeal (R ⧸ I)).comap q = maximalIdeal R :=
    eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
  rw [← hc,← h0,comap_radical,← RingHom.ker_eq_comap_bot,show RingHom.ker q = I from Ideal.mk_ker]

theorem regular_test_aux (r : ℕ) :
    ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (I : Ideal R), I ≠ ⊤ → ringKrullDim (R ⧸ I) = (r:WithBot ℕ∞) →
    ∃ (t : TestSequence I), KRegular R t.xs ∧
      ((maximalIdeal R).spanFinrank = r → Ideal.ofList t.xs = maximalIdeal R) := by
  induction r with
  | zero =>
    intro R _ _ I hn hi
    have hr := rad_zero_quot I hn (by simpa using hi)
    refine ⟨⟨[],by simp,by simp [hr],hi⟩,trivial,fun he => ?_⟩
    exact ((Submodule.spanFinrank_eq_zero_iff_eq_bot
      (IsNoetherian.noetherian (maximalIdeal R))).mp he).trans Ideal.ofList_nil.symm |>.symm
  | succ r ih =>
    intro R _ _ I hn hi
    obtain ⟨d,hd⟩ : ∃ d, (maximalIdeal R).spanFinrank = d+1 := by
      have hl := ringKrullDim_quotient_le I
      rw [hi,← IsRegularLocalRing.spanFinrank_maximalIdeal] at hl
      have : r+1 ≤ (maximalIdeal R).spanFinrank := by exact_mod_cast hl
      exact ⟨(maximalIdeal R).spanFinrank-1,by omega⟩
    obtain ⟨x,hx,hx',he⟩ := choose_linear_test hd I hn hi
    let J := Ideal.span {x}
    let A := R ⧸ J
    let q := Ideal.Quotient.mk J
    have hs : Surjective q := Ideal.Quotient.mk_surjective
    obtain ⟨hreg,ha⟩ := isRegularLocalRing_quotient_span_singleton hd hx hx'
    have hm : (maximalIdeal A).comap q = maximalIdeal R :=
      eq_maximalIdeal (comap_isMaximal_of_surjective q hs)
    have hI : I.map q ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
      (map_le_iff_le_comap.mpr (by rw [hm]; exact le_maximalIdeal hn))
    obtain ⟨⟨zs,hz,hz',hz''⟩,hk,hgen⟩ := ih A _ hI he
    change KRegular A zs at hk
    change (maximalIdeal A).spanFinrank = r → ofList zs = maximalIdeal A at hgen
    obtain ⟨ys,rfl⟩ := (List.map_surjective_iff.mpr hs) zs
    have hm' : ∀ y ∈ ys, y ∈ maximalIdeal R := by
      intro y hy
      rw [← hm]
      exact hz _ (List.mem_map_of_mem hy)
    have hr : (I ⊔ ofList (x::ys)).radical = maximalIdeal R := by
      rw [← map_ofList,← Ideal.map_sup] at hz'
      rw [← hm,← hz',comap_radical,comap_map_of_surjective q hs,
        ← RingHom.ker_eq_comap_bot,show RingHom.ker q = J from Ideal.mk_ker,ofList_cons]
      dsimp only [J]
      rw [sup_assoc,sup_comm (ofList ys)]
    have hlen : (ys.map q).length = r := by
      rw [he] at hz''
      exact_mod_cast hz''.symm
    have hl : ringKrullDim (R ⧸ I) = ((x::ys).length : WithBot ℕ∞) := by
      rw [hi,List.length_cons,← hlen,List.length_map]
    refine ⟨⟨x::ys,fun y hy => ?_,hr,hl⟩,?_,?_⟩
    · rcases List.mem_cons.mp hy with rfl|hy
      · exact hx
      · exact hm' _ hy
    · have := isDomain_of_isRegularLocalRing R
      change KRegular R (x :: ys)
      have hn' : x ≠ 0 := fun h => hx' (h ▸ Ideal.zero_mem _)
      refine ⟨IsSMulRegular.of_ne_zero hn',?_⟩
      have hJ : LinearMap.range (x • LinearMap.id (R := R) (M := R)) = J := by
        ext a
        rw [mem_span_singleton]
        exact ⟨fun ⟨b,hb⟩ => ⟨b,hb.symm⟩,fun ⟨b,hb⟩ => ⟨b,hb.symm⟩⟩
      rw [hJ]
      exact KRegular_map ys A hk
    · intro hd'
      have he' := hgen (ha.trans (Nat.succ.inj (hd.symm.trans hd')))
      rw [← map_ofList] at he'
      change ofList (x::ys) = maximalIdeal R
      rw [← hm,← he',comap_map_of_surjective q hs,← RingHom.ker_eq_comap_bot,
        show RingHom.ker q = J from Ideal.mk_ker,ofList_cons,sup_comm]

lemma exists_regular_test {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (P : Ideal R) [P.IsPrime] : ∃ t : TestSequence P, KRegular R t.xs := by
  obtain ⟨r,hr⟩ := ringKrullDim_quotient_eq_natCast P ‹P.IsPrime›.ne_top
  obtain ⟨t,h,_⟩ := regular_test_aux r R P ‹P.IsPrime›.ne_top hr
  exact ⟨t,h⟩

theorem regular_generators (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    ∃ xs : List R, KRegular R xs ∧ Ideal.ofList xs = maximalIdeal R ∧
      xs.length = (maximalIdeal R).spanFinrank := by
  have he : ringKrullDim (R ⧸ (⊥ : Ideal R)) = ((maximalIdeal R).spanFinrank : WithBot ℕ∞) :=
    (ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)).trans
      IsRegularLocalRing.spanFinrank_maximalIdeal.symm
  obtain ⟨t,h,hg⟩ := regular_test_aux _ R ⊥ bot_ne_top he
  exact ⟨_,h,hg rfl,by exact_mod_cast t.dim.symm.trans he⟩
end Serre
end

end SerrePositiveModulesAux
