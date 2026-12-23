import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Ring.Equiv
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Topology.Constructions
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Neighborhoods
import Mathlib.Util.WithWeakNamespace
import Conjectures.Erdos.MerelMaximalWeil.M007
import Conjectures.Erdos.MerelMaximalWeil.M008
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M019
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M031
import Conjectures.Erdos.MerelMaximalWeil.M036
import Conjectures.Erdos.MerelMaximalWeil.M037
import Conjectures.Erdos.MerelMaximalWeil.M039
import Conjectures.Erdos.MerelMaximalWeil.M042

section Src_DotTwoChevalleyPort025

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace Ideal_exists_ne_zero_and_forall_isMaximal_radical_map_isPrime

universe u v w

namespace P2mGenIrredAff

open Ideal

theorem nilradical_isPrime_of_radicial {A D : Type*} [CommRing A] [Nontrivial A] [CommRing D]
  [IsDomain D]
    (j : D →+* A) (hj : Function.Injective j) (g : A)
    (hg : ∀ Q ∈ minimalPrimes A, g ∉ Q)
    (hrad : ∀ a : A, ∃ m M : ℕ, 0 < M ∧ (g ^ m * a) ^ M ∈ j.range) :
    (nilradical A).IsPrime := by
  have hmem : ∀ a : A, (∀ Q ∈ minimalPrimes A, a ∈ Q) → a ∈ nilradical A := by
    intro a ha
    rw [nilradical, Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hP0, hP⟩
    have := hP
    obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le hP0
    exact hQP (ha Q hQ)
  have hnil : ∀ (a : A) (m M : ℕ), 0 < M → (g ^ m * a) ^ M = 0 → a ∈ nilradical A := by
    intro a m M hM h0
    apply hmem
    intro Q hQ
    have : Q.IsPrime := hQ.1.1
    have h1 : g ^ m * a ∈ Q := Ideal.IsPrime.mem_of_pow_mem inferInstance M
      (by rw [h0]; exact zero_mem Q)
    rcases Ideal.IsPrime.mem_or_mem inferInstance h1 with h | h
    · exact absurd (Ideal.IsPrime.mem_of_pow_mem inferInstance m h) (hg Q hQ)
    · exact h
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : A) ∈ nilradical A := htop ▸ Submodule.mem_top
    rw [mem_nilradical] at h1
    obtain ⟨N, hN⟩ := h1
    rw [one_pow] at hN
    exact one_ne_zero hN
  · intro a b hab
    rw [mem_nilradical] at hab
    obtain ⟨N, hN⟩ := hab
    obtain ⟨m, M, hM, α, hα⟩ := hrad a
    obtain ⟨m', M', hM', β, hβ⟩ := hrad b
    have h1 : j ((α ^ M' * β ^ M) ^ N) = 0 := by
      rw [map_pow, map_mul, map_pow, map_pow, hα, hβ, ← pow_mul, ← pow_mul, mul_comm M' M,
        ← mul_pow, show (g ^ m * a) * (g ^ m' * b) = g ^ (m + m') * (a * b) by ring, mul_pow,
        mul_pow, ← pow_mul (a * b), mul_comm (M * M') N, pow_mul (a * b), hN,
        zero_pow (Nat.pos_iff_ne_zero.mp (Nat.mul_pos hM hM')), mul_zero]
    have h2 : (α ^ M' * β ^ M) ^ N = 0 := hj (by rw [h1, map_zero])
    have h3 : α ^ M' * β ^ M = 0 := pow_eq_zero_iff'.mp h2 |>.1
    rcases mul_eq_zero.mp h3 with h | h
    · left
      have hα0 : α = 0 := pow_eq_zero_iff'.mp h |>.1
      refine hnil a m M hM ?_
      rw [← hα, hα0, map_zero]
    · right
      have hβ0 : β = 0 := pow_eq_zero_iff'.mp h |>.1
      refine hnil b m' M' hM' ?_
      rw [← hβ, hβ0, map_zero]

section OptionEquiv

variable {R S : Type*} [CommRing R] [CommRing S] {σ : Type*}

lemma optionEquivLeft_symm_C (p : MvPolynomial σ R) :
    (MvPolynomial.optionEquivLeft R σ).symm (Polynomial.C p) = MvPolynomial.rename some p := by
  simp [MvPolynomial.optionEquivLeft]

lemma map_optionEquivLeft_symm (f : R →+* S) (F : Polynomial (MvPolynomial σ R)) :
    MvPolynomial.map f ((MvPolynomial.optionEquivLeft R σ).symm F) =
      (MvPolynomial.optionEquivLeft S σ).symm (F.map (MvPolynomial.map f)) := by
  have key : (MvPolynomial.map f).comp
      ((MvPolynomial.optionEquivLeft R σ).symm : Polynomial (MvPolynomial σ R) →+* MvPolynomial
        (Option σ) R) =
      ((MvPolynomial.optionEquivLeft S σ).symm : Polynomial (MvPolynomial σ S) →+* MvPolynomial
        (Option σ) S).comp
        (Polynomial.mapRingHom (MvPolynomial.map f)) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, Polynomial.coe_mapRingHom,
        Polynomial.map_C, optionEquivLeft_symm_C, MvPolynomial.map_rename]
    · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, Polynomial.coe_mapRingHom,
        Polynomial.map_X, MvPolynomial.optionEquivLeft_symm_X, MvPolynomial.map_X]
  exact congrArg (fun φ => φ F) key

lemma aeval_optionEquivLeft_symm {C : Type*} [CommRing C] [Algebra R C] {d : ℕ}
    (z : Fin d → C) (w : C) (F : Polynomial (MvPolynomial (Fin d) R)) :
    MvPolynomial.aeval (fun o : Option (Fin d) => o.elim w z) ((MvPolynomial.optionEquivLeft R (Fin
      d)).symm F) =
      F.eval₂ (MvPolynomial.aeval z : MvPolynomial (Fin d) R →ₐ[R] C).toRingHom w := by
  rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map, map_optionEquivLeft_symm,
    MvPolynomial.optionEquivLeft_elim_eval, AlgEquiv.apply_symm_apply, Polynomial.map_map,
    Polynomial.eval_map]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r
    change MvPolynomial.eval z (MvPolynomial.map (algebraMap R C) (MvPolynomial.C r)) =
      MvPolynomial.aeval z (MvPolynomial.C r)
    rw [MvPolynomial.map_C, MvPolynomial.eval_C, MvPolynomial.aeval_C]
  · intro i
    change MvPolynomial.eval z (MvPolynomial.map (algebraMap R C) (MvPolynomial.X i)) =
      MvPolynomial.aeval z (MvPolynomial.X i)
    rw [MvPolynomial.map_X, MvPolynomial.eval_X, MvPolynomial.aeval_X]

end OptionEquiv

section General

theorem ringKrullDim_le_of_isIntegral {B S : Type*} [CommRing B] [CommRing S] (f : B →+* S)
    (hf : f.IsIntegral) : ringKrullDim S ≤ ringKrullDim B := by
  let : Algebra B S := f.toAlgebra
  have : Algebra.IsIntegral B S := ⟨hf⟩
  change Order.krullDim (PrimeSpectrum S) ≤ Order.krullDim (PrimeSpectrum B)
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap B S)) ?_
  intro q1 q2 hlt
  rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
  obtain ⟨y, hy2, hy1⟩ := IsConcreteLE.exists_of_lt ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hlt)
  exact Ideal.under_lt_under_of_integral_mem_sdiff
    ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr hlt.le) ⟨hy2, hy1⟩
    (Algebra.IsIntegral.isIntegral y)

theorem radical_eq_comap_nilradical {C : Type*} [CommRing C] (I : Ideal C) :
    I.radical = (nilradical (C ⧸ I)).comap (Ideal.Quotient.mk I) := by
  ext x
  rw [Ideal.mem_comap, mem_nilradical, Ideal.mem_radical_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hn]⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_pow]; exact hn)⟩

theorem comap_mem_minimalPrimes {C : Type*} [CommRing C] (I : Ideal C) {Qb : Ideal (C ⧸ I)}
    (hQb : Qb ∈ minimalPrimes (C ⧸ I)) : Qb.comap (Ideal.Quotient.mk I) ∈ I.minimalPrimes := by
  have : Qb.IsPrime := hQb.1.1
  refine ⟨⟨Ideal.comap_isPrime _ Qb, ?_⟩, ?_⟩
  · intro x hx
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact zero_mem _
  · rintro P ⟨hP, hIP⟩ hle
    have := hP
    have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ P := by rwa [Ideal.mk_ker]
    have hPm : (P.map (Ideal.Quotient.mk I)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
    have h1 : P.map (Ideal.Quotient.mk I) ≤ Qb := by
      rw [← Ideal.map_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective Qb]
      exact Ideal.map_mono hle
    have h2 : Qb ≤ P.map (Ideal.Quotient.mk I) := hQb.2 ⟨hPm, bot_le⟩ h1
    intro x hx
    have h3 : x ∈ (P.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) := h2 hx
    rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      sup_eq_left.mpr hker] at h3

end General

section Main

variable (k : Type u) [Field k] {R : Type v} {C : Type w} [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] [CommRing C] [IsDomain C] [Algebra k C] [Algebra R C]
    [IsScalarTower k R C] [Algebra.FiniteType R C] [FaithfulSMul R C]

set_option synthInstance.maxHeartbeats 120000 in
theorem main
    (hgi : ∀ θ : FractionRing C,
      IsSeparable (IntermediateField.adjoin k (Set.range (algebraMap R (FractionRing C)))) θ →
      θ ∈ IntermediateField.adjoin k (Set.range (algebraMap R (FractionRing C)))) :
    ∃ r : R, r ≠ 0 ∧ ∀ n : Ideal R, n.IsMaximal → r ∉ n →
      n.map (algebraMap R C) = ⊤ ∨ (n.map (algebraMap R C)).radical.IsPrime := by
  classical
  obtain ⟨r₁, hr₁, d, z, w, F, g, hz, hFm, hFroot, hFirr, hg0, hrad, hint⟩ :=
    Algebra.exists_monic_irreducible_map_algebraicClosure_hypersurfaceModel_of_forall_isSeparable k
      hgi
  let G : MvPolynomial (Option (Fin d)) R := (MvPolynomial.optionEquivLeft R (Fin d)).symm F
  have hGirr : Irreducible (MvPolynomial.map (algebraMap R (AlgebraicClosure (FractionRing R))) G)
    := by
    change Irreducible (MvPolynomial.map _ ((MvPolynomial.optionEquivLeft R (Fin d)).symm F))
    rw [map_optionEquivLeft_symm]
    exact (MulEquiv.irreducible_iff
      (MvPolynomial.optionEquivLeft (AlgebraicClosure (FractionRing R)) (Fin
        d)).symm.toMulEquiv).mpr hFirr
  obtain ⟨c₂, hc₂, hBN⟩ :=
    MvPolynomial.exists_ne_zero_and_forall_irreducible_map_of_irreducible_map_algebraicClosure G
      hGirr
  obtain ⟨μ, hμ⟩ := MvPolynomial.ne_zero_iff.mp hg0
  refine ⟨r₁ * c₂ * g.coeff μ, mul_ne_zero (mul_ne_zero hr₁ hc₂) hμ, ?_⟩
  intro n hn hrn
  have := hn
  have hr₁n : r₁ ∉ n := fun h => hrn (n.mul_mem_right _ (n.mul_mem_right _ h))
  have hc₂n : c₂ ∉ n := fun h => hrn (n.mul_mem_right _ (n.mul_mem_left _ h))
  have hγn : g.coeff μ ∉ n := fun h => hrn (n.mul_mem_left _ h)
  by_cases htop : n.map (algebraMap R C) = ⊤
  · exact Or.inl htop
  right
  have hAnt : Nontrivial (C ⧸ n.map (algebraMap R C)) := Ideal.Quotient.nontrivial_iff.mpr htop
  let φ : R →+* n.ResidueField := algebraMap R n.ResidueField
  have hφ0 : ∀ x : R, φ x = 0 ↔ x ∈ n := fun x => Ideal.algebraMap_residueField_eq_zero
  let π : C →+* C ⧸ n.map (algebraMap R C) := Ideal.Quotient.mk (n.map (algebraMap R C))
  let πₐ : C →ₐ[R] C ⧸ n.map (algebraMap R C) := Ideal.Quotient.mkₐ R (n.map (algebraMap R C))
  have hππ : ∀ c, πₐ c = π c := fun _ => rfl
  have hπsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hi₁ : n ≤ RingHom.ker (π.comp (algebraMap R C)) := by
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ hx
  have hi₂ : n.primeCompl ≤ (IsUnit.submonoid (C ⧸ n.map (algebraMap R C))).comap (π.comp
    (algebraMap R C)) := by
    intro x hx
    obtain ⟨y, u, hu, hyx⟩ := hn.exists_inv hx
    change IsUnit (π (algebraMap R C x))
    refine isUnit_iff_exists_inv.mpr ⟨π (algebraMap R C y), ?_⟩
    rw [← map_mul, ← map_mul, mul_comm x y, show y * x = 1 - u
      by rw [← hyx]; ring, map_sub, map_one,
      map_sub, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hu), sub_zero]
  let i : n.ResidueField →+* C ⧸ n.map (algebraMap R C) := Ideal.ResidueField.lift n _ hi₁ hi₂
  have hiφ : ∀ x : R, i (φ x) = π (algebraMap R C x) := fun x => Ideal.ResidueField.lift_algebraMap
    n _ hi₁ hi₂ x
  have hiφ' : i.comp φ = π.comp (algebraMap R C) := RingHom.ext hiφ
  let zb : Fin d → C ⧸ n.map (algebraMap R C) := fun i => π (z i)
  let wb : C ⧸ n.map (algebraMap R C) := π w
  let ψ : MvPolynomial (Fin d) n.ResidueField →+* C ⧸ n.map (algebraMap R C) :=
    MvPolynomial.eval₂Hom i zb
  have hψC : ∀ y, ψ (MvPolynomial.C y) = i y := fun y => MvPolynomial.eval₂Hom_C i zb y
  have hψX : ∀ t, ψ (MvPolynomial.X t) = zb t := fun t => MvPolynomial.eval₂Hom_X' i zb t
  have hψmap : ∀ q : MvPolynomial (Fin d) R, ψ (MvPolynomial.map φ q) = π (MvPolynomial.aeval z q)
    := by
    intro q
    change MvPolynomial.eval₂Hom i zb (MvPolynomial.map φ q) = π (MvPolynomial.eval₂ (algebraMap R
      C) z q)
    rw [MvPolynomial.eval₂Hom_map_hom, hiφ', MvPolynomial.eval₂_comp_left]
    rfl
  have hGbirr : Irreducible (MvPolynomial.map φ G) := hBN n.ResidueField φ ((hφ0 c₂).not.mpr hc₂n)
  have hGbprime : Prime (MvPolynomial.map φ G) :=
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hGbirr)
  have hDprime : (Ideal.span {MvPolynomial.map φ G}).IsPrime :=
    (Ideal.span_singleton_prime hGbprime.ne_zero).mpr hGbprime
  have : IsDomain
      (MvPolynomial (Option (Fin d)) n.ResidueField ⧸ Ideal.span {MvPolynomial.map φ G}) :=
    Ideal.Quotient.isDomain _
  let j₀ : MvPolynomial (Option (Fin d)) n.ResidueField →+* C ⧸ n.map (algebraMap R C) :=
    MvPolynomial.eval₂Hom i fun o => o.elim wb zb
  have hj₀G : j₀ (MvPolynomial.map φ G) = 0 := by
    have h1 : j₀ (MvPolynomial.map φ G) =
        π (MvPolynomial.aeval (fun o : Option (Fin d) => o.elim w z) G) := by
      change MvPolynomial.eval₂Hom i _ (MvPolynomial.map φ G) =
        π (MvPolynomial.eval₂ (algebraMap R C) (fun o : Option (Fin d) => o.elim w z) G)
      rw [MvPolynomial.eval₂Hom_map_hom, hiφ', MvPolynomial.eval₂_comp_left]
      change MvPolynomial.eval₂ _ _ G = MvPolynomial.eval₂ _ _ G
      congr 1
      funext o
      cases o <;> rfl
    rw [h1, aeval_optionEquivLeft_symm, hFroot, map_zero]
  let j : (MvPolynomial (Option (Fin d)) n.ResidueField ⧸ Ideal.span {MvPolynomial.map φ G}) →+*
      C ⧸ n.map (algebraMap R C) :=
    Ideal.Quotient.lift _ j₀ (by
      intro a ha
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul, hj₀G, mul_zero])
  have hjmk : ∀ q, j (Ideal.Quotient.mk _ q) = j₀ q := fun q => rfl
  have hrangeA : ∀ a ∈ Algebra.adjoin R (Set.range z), π a ∈ ψ.range := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      exact ⟨MvPolynomial.X t, hψX t⟩
    | algebraMap x =>
      exact ⟨MvPolynomial.C (φ x), by rw [hψC, hiφ]⟩
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have hintA : ψ.IsIntegral := by
    intro ab
    obtain ⟨c, rfl⟩ := hπsurj ab
    obtain ⟨n₀, P, hPm, hP⟩ := hint c
    let P₂ : Polynomial (C ⧸ n.map (algebraMap R C)) :=
      P.map (π.comp (algebraMap (Algebra.adjoin R (Set.range z)) C))
    have hP₂m : P₂.Monic := hPm.map _
    have hP₂ : P₂.eval (π (r₁ ^ n₀ • c)) = 0 := by
      rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, hP, map_zero]
    have hlift : P₂ ∈ Polynomial.lifts ψ := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro t
      rw [Polynomial.coeff_map, RingHom.comp_apply]
      obtain ⟨s, hs⟩ := hrangeA _ (P.coeff t).2
      exact ⟨s, hs⟩
    obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hP₂m
    have hint1 : ψ.IsIntegralElem (π (r₁ ^ n₀ • c)) := by
      refine ⟨Q, hQm, ?_⟩
      rw [Polynomial.eval₂_eq_eval_map, hQ]
      exact hP₂
    have hu : φ r₁ ≠ 0 := (hφ0 r₁).not.mpr hr₁n
    have heq : π c = ψ (MvPolynomial.C ((φ r₁)⁻¹ ^ n₀)) * π (r₁ ^ n₀ • c) := by
      rw [hψC, Algebra.smul_def, map_mul, ← hiφ, map_pow, map_pow, map_pow, ← mul_assoc, ← mul_pow,
        ← map_mul, inv_mul_cancel₀ hu, map_one, one_pow, one_mul]
    rw [heq]
    exact RingHom.IsIntegralElem.mul ψ (RingHom.isIntegralElem_map ψ) hint1
  let θ₀ : MvPolynomial (Fin d) n.ResidueField →+* MvPolynomial (Option (Fin d)) n.ResidueField :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun t => MvPolynomial.X (some t)
  let θ : MvPolynomial (Fin d) n.ResidueField →+*
      (MvPolynomial (Option (Fin d)) n.ResidueField ⧸ Ideal.span {MvPolynomial.map φ G}) :=
    (Ideal.Quotient.mk _).comp θ₀
  have hθ₀ : θ₀ = (MvPolynomial.rename (R := n.ResidueField) (some : Fin d → Option (Fin
    d))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro y; simp [θ₀]
    · intro t; simp [θ₀, MvPolynomial.rename_X]
  have hjθ : j.comp θ = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro y
      change j (Ideal.Quotient.mk _ (θ₀ (MvPolynomial.C y))) = ψ (MvPolynomial.C y)
      rw [hjmk, hψC]
      simp [θ₀, j₀]
    · intro t
      change j (Ideal.Quotient.mk _ (θ₀ (MvPolynomial.X t))) = ψ (MvPolynomial.X t)
      rw [hjmk, hψX]
      simp [θ₀, j₀]
  have hθint : θ.IsIntegral := by
    have ht : θ.IsIntegralElem (Ideal.Quotient.mk (Ideal.span {MvPolynomial.map φ G})
      (MvPolynomial.X none)) := by
      refine ⟨F.map (MvPolynomial.map φ), hFm.map _, ?_⟩
      have h1 : (F.map (MvPolynomial.map φ)).eval₂ θ₀ (MvPolynomial.X none) = MvPolynomial.map φ G
        := by
        change _ = MvPolynomial.map φ ((MvPolynomial.optionEquivLeft R (Fin d)).symm F)
        rw [map_optionEquivLeft_symm, hθ₀]
        rfl
      have h2 := congrArg (Ideal.Quotient.mk (Ideal.span {MvPolynomial.map φ G})) h1
      rw [Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self
        _)] at h2
      exact h2
    intro x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction q using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk (Ideal.span {MvPolynomial.map φ G}) (MvPolynomial.C a) = θ
        (MvPolynomial.C a) := by
        change _ = Ideal.Quotient.mk _ (θ₀ (MvPolynomial.C a))
        simp [θ₀]
      rw [this]
      exact RingHom.isIntegralElem_map θ
    | add p q hp hq => rw [map_add]; exact RingHom.IsIntegralElem.add θ hp hq
    | mul_X p o hp =>
      rw [map_mul]
      refine RingHom.IsIntegralElem.mul θ hp ?_
      cases o with
      | none => exact ht
      | some t =>
        have : Ideal.Quotient.mk (Ideal.span {MvPolynomial.map φ G}) (MvPolynomial.X (some t)) =
            θ (MvPolynomial.X t) := by
          change _ = Ideal.Quotient.mk _ (θ₀ (MvPolynomial.X t))
          simp [θ₀]
        rw [this]
        exact RingHom.isIntegralElem_map θ
  have hinjQ : ∀ Qb ∈ minimalPrimes (C ⧸ n.map (algebraMap R C)),
      ∀ b : MvPolynomial (Fin d) n.ResidueField, Ideal.Quotient.mk Qb (ψ b) = 0 → b = 0 := by
    intro Qb hQb
    have hQbp : Qb.IsPrime := hQb.1.1
    have hQ : Qb.comap (Ideal.Quotient.mk (n.map (algebraMap R C))) ∈ (n.map (algebraMap R
      C)).minimalPrimes :=
      comap_mem_minimalPrimes _ hQb
    have hdimQ :=
      Ideal.natCast_le_ringKrullDim_quotient_of_mem_minimalPrimes_map_of_algebraicIndependent
      k z hz r₁ hr₁ hint n hr₁n _ hQ
    have hQbeq : Qb = (Qb.comap (Ideal.Quotient.mk (n.map (algebraMap R C)))).map
        (Ideal.Quotient.mk (n.map (algebraMap R C))) :=
      (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Qb).symm
    have hdimQb : (d : WithBot ℕ∞) ≤ ringKrullDim ((C ⧸ n.map (algebraMap R C)) ⧸ Qb) := by
      have e := (Ideal.quotEquivOfEq hQbeq).trans
        (DoubleQuot.quotQuotEquivQuotOfLE (comap_mem_minimalPrimes _ hQb).1.2)
      rw [ringKrullDim_eq_of_ringEquiv e]
      exact hdimQ
    let ψb : MvPolynomial (Fin d) n.ResidueField →+* (C ⧸ n.map (algebraMap R C)) ⧸ Qb :=
      (Ideal.Quotient.mk Qb).comp ψ
    have hψb : ∀ b, ψb b = Ideal.Quotient.mk Qb (ψ b) := fun _ => rfl
    have : IsDomain ((C ⧸ n.map (algebraMap R C)) ⧸ Qb) := Ideal.Quotient.isDomain Qb
    have hpprime : (RingHom.ker ψb).IsPrime := RingHom.ker_isPrime ψb
    have hψbint : ψb.IsIntegral :=
      RingHom.IsIntegral.trans ψ (Ideal.Quotient.mk Qb) hintA
        (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)
    have hlift_int : (RingHom.kerLift ψb).IsIntegral := by
      refine RingHom.IsIntegral.tower_top (Ideal.Quotient.mk (RingHom.ker ψb)) (RingHom.kerLift ψb)
        ?_
      have hc : (RingHom.kerLift ψb).comp (Ideal.Quotient.mk (RingHom.ker ψb)) = ψb :=
        RingHom.ext fun b => RingHom.kerLift_mk ψb b
      rw [hc]
      exact hψbint
    have hdim1 : ringKrullDim ((C ⧸ n.map (algebraMap R C)) ⧸ Qb) ≤
        ringKrullDim (MvPolynomial (Fin d) n.ResidueField ⧸ RingHom.ker ψb) :=
      ringKrullDim_le_of_isIntegral (RingHom.kerLift ψb) hlift_int
    have hDF := Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType n.ResidueField
      (RingHom.ker ψb)
    have hdimB : ringKrullDim (MvPolynomial (Fin d) n.ResidueField) = d := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
        ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      norm_cast
    rw [hdimB] at hDF
    have hht0 : (RingHom.ker ψb).height = 0 := by
      obtain ⟨hq, hhq⟩ : ∃ hq : ℕ, (RingHom.ker ψb).height = hq :=
        ⟨_, (ENat.natCast_toNat (Ideal.height_ne_top (Ideal.IsPrime.ne_top inferInstance))).symm⟩
      have hle : (d : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin d) n.ResidueField ⧸ RingHom.ker
        ψb) :=
        hdimQb.trans hdim1
      have hlt : ringKrullDim (MvPolynomial (Fin d) n.ResidueField ⧸ RingHom.ker ψb) ≤ d := by
        rw [← hdimB]; exact ringKrullDim_quotient_le _
      have heq : ringKrullDim (MvPolynomial (Fin d) n.ResidueField ⧸ RingHom.ker ψb) = d :=
        le_antisymm hlt hle
      rw [hhq, heq] at hDF
      have : hq + d = d := by exact_mod_cast hDF
      have : hq = 0 := by omega
      rw [hhq, this]; rfl
    have hker : RingHom.ker ψb = ⊥ := by
      have hmin := Ideal.height_eq_zero_iff.mp hht0
      rw [IsDomain.minimalPrimes_eq_singleton_bot] at hmin
      exact hmin
    intro b hb
    have : b ∈ RingHom.ker ψb := by rw [RingHom.mem_ker, hψb]; exact hb
    rwa [hker] at this
  obtain ⟨Q₀, hQ₀, -⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal (C ⧸ n.map (algebraMap R
    C))))
    (J := (Classical.arbitrary (MaximalSpectrum (C ⧸ n.map (algebraMap R C)))).asIdeal) bot_le
  have hψinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    exact hinjQ Q₀ hQ₀ b (by rw [hb, map_zero])
  let gb : C ⧸ n.map (algebraMap R C) := ψ (MvPolynomial.map φ g)
  have hgb : ∀ Qb ∈ minimalPrimes (C ⧸ n.map (algebraMap R C)), gb ∉ Qb := by
    intro Qb hQb hmem
    have h1 : MvPolynomial.map φ g = 0 := hinjQ Qb hQb _ (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
    have h2 : (MvPolynomial.map φ g).coeff μ = 0 :=
      by rw [h1, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    rw [MvPolynomial.coeff_map] at h2
    exact hγn ((hφ0 _).mp h2)
  have hjinj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    let : Algebra (MvPolynomial (Fin d) n.ResidueField)
        (MvPolynomial (Option (Fin d)) n.ResidueField ⧸ Ideal.span {MvPolynomial.map φ G}) :=
          θ.toAlgebra
    have hxint : IsIntegral (MvPolynomial (Fin d) n.ResidueField) x := hθint x
    have hne := Ideal.under_ne_bot_of_integral_mem (I := RingHom.ker j) hx0 ((RingHom.mem_ker).mpr
      hx) hxint
    apply hne
    rw [eq_bot_iff]
    intro b hb
    rw [Ideal.mem_comap, RingHom.mem_ker] at hb
    change j (θ b) = 0 at hb
    rw [← RingHom.comp_apply, hjθ] at hb
    exact (Submodule.mem_bot _).mpr (hψinj (by rw [hb, map_zero]))
  have hrangeJ : ∀ a ∈ Algebra.adjoin R (insert w (Set.range z)), π a ∈ j.range := by
    have hj₀r : ∀ q, j₀ q ∈ j.range := fun q => ⟨Ideal.Quotient.mk _ q, hjmk q⟩
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨t, rfl⟩
      · refine ⟨Ideal.Quotient.mk _ (MvPolynomial.X none), ?_⟩
        rw [hjmk]; exact MvPolynomial.eval₂Hom_X' _ _ _
      · refine ⟨Ideal.Quotient.mk _ (MvPolynomial.X (some t)), ?_⟩
        rw [hjmk]; exact MvPolynomial.eval₂Hom_X' _ _ _
    | algebraMap x =>
      refine ⟨Ideal.Quotient.mk _ (MvPolynomial.C (φ x)), ?_⟩
      rw [hjmk]
      change j₀ (MvPolynomial.C (φ x)) = π (algebraMap R C x)
      rw [MvPolynomial.eval₂Hom_C, hiφ]
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have hradA : ∀ a : C ⧸ n.map (algebraMap R C), ∃ m M : ℕ, 0 < M ∧ (gb ^ m * a) ^ M ∈ j.range := by
    intro a
    obtain ⟨c, rfl⟩ := hπsurj a
    obtain ⟨m, M, hM, hmem⟩ := hrad c
    refine ⟨m, M, hM, ?_⟩
    have h1 : gb = π (MvPolynomial.aeval z g) := hψmap g
    rw [h1, ← map_pow, ← map_mul, ← map_pow]
    exact hrangeJ _ hmem
  have hprime : (nilradical (C ⧸ n.map (algebraMap R C))).IsPrime :=
    nilradical_isPrime_of_radicial j hjinj gb hgb hradA
  rw [radical_eq_comap_nilradical]
  exact Ideal.comap_isPrime _ _

end Main

end P2mGenIrredAff

end Ideal_exists_ne_zero_and_forall_isMaximal_radical_map_isPrime
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.Ideal_exists_ne_zero_and_forall_isMaximal_radical_map_isPrime
universe u v w
theorem Ideal.exists_ne_zero_and_forall_isMaximal_radical_map_isPrime
    (k : Type u) [Field k] {R : Type v} {C : Type w} [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] [CommRing C] [IsDomain C] [Algebra k C] [Algebra R C]
    [IsScalarTower k R C] [Algebra.FiniteType R C] [FaithfulSMul R C]
    (hgi : ∀ θ : FractionRing C,
      IsSeparable (IntermediateField.adjoin k (Set.range (algebraMap R (FractionRing C)))) θ →
      θ ∈ IntermediateField.adjoin k (Set.range (algebraMap R (FractionRing C)))) :
    ∃ r : R, r ≠ 0 ∧ ∀ n : Ideal R, n.IsMaximal → r ∉ n →
      n.map (algebraMap R C) = ⊤ ∨ (n.map (algebraMap R C)).radical.IsPrime :=
  P2mGenIrredAff.main k hgi
end
end ProofImplementation

end Src_DotTwoChevalleyPort025

section Src_DotTwoNeronPort032

section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace NeronModelInfra

def stalkAlgebraMap {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (x : X) : R →+* X.presheaf.stalk x :=
  (X.presheaf.germ ⊤ x trivial).hom.comp
    (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)

theorem stalkAlgebraMap_apply {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (x : X) (r : R) :
    stalkAlgebraMap f x r =
      (X.presheaf.germ ⊤ x trivial).hom
        (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)) :=
  rfl

abbrev stalkAlgebra {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (x : X) : Algebra R (X.presheaf.stalk x) :=
  (stalkAlgebraMap f x).toAlgebra

abbrev pointAlgebra {X : Scheme.{u}} {R' : Type u} [CommRing R'] [IsLocalRing R']
    (a : Spec (CommRingCat.of R') ⟶ X) :
    Algebra (X.presheaf.stalk (a (IsLocalRing.closedPoint R'))) R' :=
  (Scheme.stalkClosedPointTo a).hom.toAlgebra

def smoothnessDefect {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    {R' : Type u} [CommRing R'] [IsLocalRing R'] (a : Spec (CommRingCat.of R') ⟶ X) : ℕ∞ :=
  letI : Algebra R (X.presheaf.stalk (a (IsLocalRing.closedPoint R'))) :=
    stalkAlgebra f (a (IsLocalRing.closedPoint R'))
  letI : Algebra (X.presheaf.stalk (a (IsLocalRing.closedPoint R'))) R' := pointAlgebra a
  Module.length R'
    (Submodule.torsion R'
      (R' ⊗[X.presheaf.stalk (a (IsLocalRing.closedPoint R'))]
        Ω[X.presheaf.stalk (a (IsLocalRing.closedPoint R'))⁄R]))

theorem smoothnessDefect_def {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R))
    {R' : Type u} [CommRing R'] [IsLocalRing R'] (a : Spec (CommRingCat.of R') ⟶ X) :
    smoothnessDefect f a =
      (letI : Algebra R (X.presheaf.stalk (a (IsLocalRing.closedPoint R'))) :=
        stalkAlgebra f (a (IsLocalRing.closedPoint R'))
      letI : Algebra (X.presheaf.stalk (a (IsLocalRing.closedPoint R'))) R' := pointAlgebra a
      Module.length R'
        (Submodule.torsion R'
          (R' ⊗[X.presheaf.stalk (a (IsLocalRing.closedPoint R'))]
            Ω[X.presheaf.stalk (a (IsLocalRing.closedPoint R'))⁄R]))) :=
  rfl

section Gate

variable (R : Type u) [CommRing R]

theorem stalkAlgebraMap_id (p : PrimeSpectrum R) :
    stalkAlgebraMap (𝟙 (Spec (CommRingCat.of R))) p = (StructureSheaf.toStalk R p).hom := by
  apply RingHom.ext
  intro r
  simp only [stalkAlgebraMap, Scheme.Hom.id_appTop, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_id, RingHom.id_apply, StructureSheaf.toStalk, Scheme.ΓSpecIso_inv]
  rfl

theorem smoothnessDefect_id {R' : Type u} [CommRing R'] [IsLocalRing R']
    (a : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R)) :
    smoothnessDefect (𝟙 (Spec (CommRingCat.of R))) a = 0 := by
  rw [smoothnessDefect_def]
  set p : PrimeSpectrum R := a (IsLocalRing.closedPoint R') with hp
  let iRB : Algebra R ((Spec (CommRingCat.of R)).presheaf.stalk p) :=
    stalkAlgebra (𝟙 (Spec (CommRingCat.of R))) p
  let : Algebra ((Spec (CommRingCat.of R)).presheaf.stalk p) R' := pointAlgebra a
  have hAlg : iRB = StructureSheaf.stalkAlgebra R p := by
    refine Algebra.algebra_ext _ _ fun r => ?_
    change stalkAlgebraMap (𝟙 (Spec (CommRingCat.of R))) p r = _
    rw [stalkAlgebraMap_id]
    rfl
  have hunr : @Algebra.FormallyUnramified R
      ((Spec (CommRingCat.of R)).presheaf.stalk p) _ _ iRB := by
    rw [hAlg]
    exact @Algebra.FormallyUnramified.of_isLocalization _ _ _ _ p.asIdeal.primeCompl _
      (StructureSheaf.IsLocalization.to_stalk R p)
  have : Subsingleton Ω[(Spec (CommRingCat.of R)).presheaf.stalk p⁄R] :=
    Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
  have : Subsingleton
      (R' ⊗[(Spec (CommRingCat.of R)).presheaf.stalk p]
        Ω[(Spec (CommRingCat.of R)).presheaf.stalk p⁄R]) :=
    inferInstance
  exact Module.length_eq_zero

end Gate

end NeronModelInfra

end

end

section

namespace SchemeTheory.LocalGeometry.SmoothnessDefect

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct NeronModelInfra

universe u

section SmoothLocus

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

theorem stalkMap_toStalk (x : X) (r : R) :
    (f.stalkMap x).hom ((StructureSheaf.toStalk R (f x)).hom r) = stalkAlgebraMap f x r := by
  rw [stalkAlgebraMap_apply]
  have h := Scheme.Hom.germ_stalkMap f ⊤ x trivial
  have h2 := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)) h
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  exact h2

theorem mem_smoothLocus_iff [LocallyOfFinitePresentation f] (x : X) :
    x ∈ f.smoothLocus ↔
      @Algebra.FormallySmooth R (X.presheaf.stalk x) _ _ (stalkAlgebra f x) := by
  rw [Scheme.Hom.mem_smoothLocus]
  let : Algebra R (X.presheaf.stalk x) := stalkAlgebra f x
  let iRL : Algebra R ((Spec (CommRingCat.of R)).presheaf.stalk (f x)) :=
    StructureSheaf.stalkAlgebra R (f x)
  have : (f x).asIdeal.IsPrime := (show PrimeSpectrum R from f x).isPrime
  have : IsLocalization.AtPrime ((Spec (CommRingCat.of R)).presheaf.stalk (f x)) (f x).asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R (f x)
  let : Algebra ((Spec (CommRingCat.of R)).presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    (f.stalkMap x).hom.toAlgebra
  have : IsScalarTower R ((Spec (CommRingCat.of R)).presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq fun r => (stalkMap_toStalk f x r).symm
  have : Algebra.FormallyEtale R ((Spec (CommRingCat.of R)).presheaf.stalk (f x)) :=
    Algebra.FormallyEtale.of_isLocalization (M := (f x).asIdeal.primeCompl)
  change Algebra.FormallySmooth ((Spec (CommRingCat.of R)).presheaf.stalk (f x))
    (X.presheaf.stalk x) ↔ _
  exact (Algebra.FormallySmooth.iff_restrictScalars (R := R)
    (A := (Spec (CommRingCat.of R)).presheaf.stalk (f x)) (B := X.presheaf.stalk x)).symm

theorem sectionsAlgebra_isScalarTower (V : X.Opens) (x : X) (hxV : x ∈ V) :
    let : Algebra R Γ(X, V) := f.sectionsAlgebra V
    let : Algebra R (X.presheaf.stalk x) := stalkAlgebra f x
    let : Algebra Γ(X, V) (X.presheaf.stalk x) :=
      X.presheaf.algebra_section_stalk (⟨x, hxV⟩ : V)
    IsScalarTower R Γ(X, V) (X.presheaf.stalk x) := by
  intro sectionsAlgebra stalkBaseAlgebra stalkSectionAlgebra
  refine IsScalarTower.of_algebraMap_eq fun r => ?_
  change stalkAlgebraMap f x r = (X.presheaf.germ V x hxV).hom
    ((f.appLE ⊤ V le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r))
  exact congrArg (fun α : Γ(X, ⊤) ⟶ X.presheaf.stalk x =>
    α.hom (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)))
      (X.presheaf.germ_res (homOfLE (show V ≤ (⊤ : X.Opens) from le_top)) x hxV).symm

theorem finiteType_sectionsAlgebra [LocallyOfFiniteType f] (V : X.Opens) (hV : IsAffineOpen V) :
    letI : Algebra R Γ(X, V) := f.sectionsAlgebra V
    Algebra.FiniteType R Γ(X, V) := by
  have h1 : (f.appLE ⊤ V le_top).hom.FiniteType :=
    f.finiteType_appLE (isAffineOpen_top _) hV le_top
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv.surjective
  exact h1.comp h2

end SmoothLocus

section Chart

variable {X : Scheme.{u}} {R' : Type u} [CommRing R'] [IsLocalRing R']
  (a : Spec (CommRingCat.of R') ⟶ X) {V : X.Opens} (hV : IsAffineOpen V)
  (hxV : a (IsLocalRing.closedPoint R') ∈ V)

noncomputable def pointHom : Γ(X, V) →+* R' :=
  (Scheme.stalkClosedPointTo a).hom.comp (X.presheaf.germ V _ hxV).hom

theorem eq_specMap_pointHom_comp_fromSpec :
    a = Spec.map (CommRingCat.ofHom (pointHom a hxV)) ≫ hV.fromSpec := by
  rw [pointHom, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, CommRingCat.ofHom_hom,
    CommRingCat.ofHom_hom]
  change a = Spec.map (Scheme.stalkClosedPointTo a) ≫ hV.fromSpecStalk hxV
  rw [IsAffineOpen.fromSpecStalk_eq_fromSpecStalk, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]

theorem primeIdealOf_apply (P : PrimeSpectrum R') (hP : a P ∈ V) :
    hV.primeIdealOf ⟨a P, hP⟩ = PrimeSpectrum.comap (pointHom a hxV) P := by
  apply hV.fromSpec.isOpenEmbedding.injective
  rw [IsAffineOpen.fromSpec_primeIdealOf]
  change a P = (Spec.map (CommRingCat.ofHom (pointHom a hxV)) ≫ hV.fromSpec) P
  rw [← eq_specMap_pointHom_comp_fromSpec]

end Chart

section Ranks

theorem finrank_tensor_eq_finrank_residueField_tensor
    {A : Type*} [CommRing A] (M : Type*) [AddCommGroup M] [Module A M]
    (p : Ideal A) [p.IsPrime] (F : Type*) [Field F] [Algebra A F]
    (hker : RingHom.ker (algebraMap A F) = p) :
    Module.finrank F (F ⊗[A] M) =
      Module.finrank p.ResidueField (p.ResidueField ⊗[A] M) := by
  have hinj : Function.Injective (Ideal.Quotient.lift p (algebraMap A F)
      (fun a ha => by rw [← RingHom.mem_ker, hker]; exact ha)) := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.lift_mk] at ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker ▸ ha)
  let g : p.ResidueField →+* F := IsFractionRing.lift (K := p.ResidueField) hinj
  let : Algebra p.ResidueField F := g.toAlgebra
  have : IsScalarTower A p.ResidueField F := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap A F a = g (algebraMap A p.ResidueField a)
    rw [← Ideal.algebraMap_quotient_residueField_mk (I := p)]
    change _ = IsFractionRing.lift hinj _
    rw [IsFractionRing.lift_algebraMap, Ideal.Quotient.lift_mk]
  have e : F ⊗[A] M ≃ₗ[F] F ⊗[p.ResidueField] (p.ResidueField ⊗[A] M) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A p.ResidueField F F M).symm
  rw [e.finrank_eq, Module.finrank_baseChange]

theorem finrank_tensor_kaehler_eq_of_free
    {R A B R' : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing R'] [Nontrivial R']
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [Algebra.FormallyEtale A B]
    [Algebra B R'] [Algebra A R'] [IsScalarTower A B R']
    [Module.Free R' (R' ⊗[B] Ω[B⁄R])]
    (F : Type u) [Field F] [Algebra R' F] [Algebra B F] [Algebra A F]
    [IsScalarTower B R' F] [IsScalarTower A B F] :
    Module.finrank F (F ⊗[A] Ω[A⁄R]) = Module.finrank R' (R' ⊗[B] Ω[B⁄R]) := by
  have eΩ : B ⊗[A] Ω[A⁄R] ≃ₗ[B] Ω[B⁄R] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B
  have e1 : F ⊗[R'] (R' ⊗[B] Ω[B⁄R]) ≃ₗ[F] F ⊗[B] Ω[B⁄R] :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange B R' F F Ω[B⁄R]
  have e2 : F ⊗[B] Ω[B⁄R] ≃ₗ[F] F ⊗[B] (B ⊗[A] Ω[A⁄R]) := eΩ.symm.baseChange B F _ _
  have e3 : F ⊗[B] (B ⊗[A] Ω[A⁄R]) ≃ₗ[F] F ⊗[A] Ω[A⁄R] :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange A B F F Ω[A⁄R]
  rw [← (e1 ≪≫ₗ e2 ≪≫ₗ e3).finrank_eq, Module.finrank_baseChange]

end Ranks

end SmoothnessDefect
end LocalGeometry
end SchemeTheory
section
open SchemeTheory SchemeTheory.LocalGeometry SchemeTheory.LocalGeometry.SmoothnessDefect
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct NeronModelInfra
universe u
theorem NeronModelInfra.smoothnessDefect_eq_zero_iff_apply_closedPoint_mem_smoothLocus
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]
    {R' : Type u} [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    (a : Spec (CommRingCat.of R') ⟶ X)
    (hgen : a (⊥ : PrimeSpectrum R') ∈ f.smoothLocus) :
    smoothnessDefect f a = 0 ↔ a (IsLocalRing.closedPoint R') ∈ f.smoothLocus := by
  set x : X := a (IsLocalRing.closedPoint R') with hx
  let iRS : Algebra R (X.presheaf.stalk x) := stalkAlgebra f x
  let iSR' : Algebra (X.presheaf.stalk x) R' := pointAlgebra a
  rw [smoothnessDefect_def, Module.length_eq_zero_iff, mem_smoothLocus_iff]
  change Subsingleton (Submodule.torsion R' (R' ⊗[X.presheaf.stalk x] Ω[X.presheaf.stalk x⁄R])) ↔
    Algebra.FormallySmooth R (X.presheaf.stalk x)
  constructor
  swap
  · intro hsm
    have : Module.Flat R' (R' ⊗[X.presheaf.stalk x] Ω[X.presheaf.stalk x⁄R]) := inferInstance
    have : Module.IsTorsionFree R' (R' ⊗[X.presheaf.stalk x] Ω[X.presheaf.stalk x⁄R]) :=
      inferInstance
    rw [(Submodule.isTorsionFree_iff_torsion_eq_bot).mp this]
    infer_instance
  · intro hδ
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    set y : X := a (⊥ : PrimeSpectrum R') with hy
    have hyx : y ⤳ x :=
      ((PrimeSpectrum.le_iff_specializes ⊥ (IsLocalRing.closedPoint R')).mp bot_le).map a.continuous
    have hyV : y ∈ V := hyx.mem_open V.2 hxV
    let iRA : Algebra R Γ(X, V) := f.sectionsAlgebra V
    let iAS : Algebra Γ(X, V) (X.presheaf.stalk x) :=
      X.presheaf.algebra_section_stalk (⟨x, hxV⟩ : V)
    have : IsScalarTower R Γ(X, V) (X.presheaf.stalk x) := sectionsAlgebra_isScalarTower f V x hxV
    have : Algebra.FiniteType R Γ(X, V) := finiteType_sectionsAlgebra f V hV
    let iAR' : Algebra Γ(X, V) R' :=
      ((algebraMap (X.presheaf.stalk x) R').comp
        (algebraMap Γ(X, V) (X.presheaf.stalk x))).toAlgebra
    have : IsScalarTower Γ(X, V) (X.presheaf.stalk x) R' :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    set p : Ideal Γ(X, V) := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal with hp
    set q : Ideal Γ(X, V) := (hV.primeIdealOf ⟨y, hyV⟩).asIdeal with hq
    have hp' : p = Ideal.comap (algebraMap Γ(X, V) R') (IsLocalRing.maximalIdeal R') := by
      change (hV.primeIdealOf ⟨a (IsLocalRing.closedPoint R'), hxV⟩).asIdeal = _
      rw [primeIdealOf_apply a hV hxV (IsLocalRing.closedPoint R') hxV]; rfl
    have hq' : q = RingHom.ker (algebraMap Γ(X, V) R') := by
      change (hV.primeIdealOf ⟨a (⊥ : PrimeSpectrum R'), hyV⟩).asIdeal = _
      rw [primeIdealOf_apply a hV hxV (⊥ : PrimeSpectrum R') hyV]; rfl
    have hqp : q ≤ p := by
      rw [hp', hq']
      exact fun b hb => by
        rw [RingHom.mem_ker] at hb
        change algebraMap Γ(X, V) R' b ∈ IsLocalRing.maximalIdeal R'
        rw [hb]
        exact Ideal.zero_mem _
    have : IsLocalization.AtPrime (X.presheaf.stalk x) p := hV.isLocalization_stalk ⟨x, hxV⟩
    have : Algebra.FormallyEtale Γ(X, V) (X.presheaf.stalk x) :=
      Algebra.FormallyEtale.of_isLocalization (M := p.primeCompl)
    have : Algebra.IsSmoothAt R q := by
      let iRSy : Algebra R (X.presheaf.stalk y) := stalkAlgebra f y
      let iASy : Algebra Γ(X, V) (X.presheaf.stalk y) :=
        X.presheaf.algebra_section_stalk (⟨y, hyV⟩ : V)
      have : IsScalarTower R Γ(X, V) (X.presheaf.stalk y) :=
        sectionsAlgebra_isScalarTower f V y hyV
      have : IsLocalization.AtPrime (X.presheaf.stalk y) q := hV.isLocalization_stalk ⟨y, hyV⟩
      have hsm : Algebra.FormallySmooth R (X.presheaf.stalk y) :=
        (mem_smoothLocus_iff f y).mp hgen
      exact Algebra.FormallySmooth.of_equiv
        ((IsLocalization.algEquiv q.primeCompl (X.presheaf.stalk y)
          (Localization.AtPrime q)).restrictScalars R)
    have : Module.Finite (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄R] :=
      Module.Finite.equiv (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R Γ(X, V) _)
    have : Module.IsTorsionFree R' (R' ⊗[X.presheaf.stalk x] Ω[X.presheaf.stalk x⁄R]) := by
      rw [Submodule.isTorsionFree_iff_torsion_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
      exact hδ
    have : Module.Free R' (R' ⊗[X.presheaf.stalk x] Ω[X.presheaf.stalk x⁄R]) :=
      Module.free_of_finite_type_torsion_free'
    have hrank : ∀ (F : Type u) [Field F] [Algebra R' F],
        Module.finrank F (letI : Algebra Γ(X, V) F :=
            ((algebraMap R' F).comp (algebraMap Γ(X, V) R')).toAlgebra
          F ⊗[Γ(X, V)] Ω[Γ(X, V)⁄R]) =
        Module.finrank R' (R' ⊗[X.presheaf.stalk x] Ω[X.presheaf.stalk x⁄R]) := by
      intro F _ _
      let : Algebra (X.presheaf.stalk x) F :=
        ((algebraMap R' F).comp (algebraMap (X.presheaf.stalk x) R')).toAlgebra
      let : Algebra Γ(X, V) F := ((algebraMap R' F).comp (algebraMap Γ(X, V) R')).toAlgebra
      have : IsScalarTower (X.presheaf.stalk x) R' F :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      have : IsScalarTower Γ(X, V) (X.presheaf.stalk x) F :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      exact finrank_tensor_kaehler_eq_of_free F
    have h₁ : Module.finrank p.ResidueField (p.ResidueField ⊗[Γ(X, V)] Ω[Γ(X, V)⁄R]) =
        Module.finrank R' (R' ⊗[X.presheaf.stalk x] Ω[X.presheaf.stalk x⁄R]) := by
      let : Algebra Γ(X, V) (IsLocalRing.ResidueField R') :=
        ((algebraMap R' (IsLocalRing.ResidueField R')).comp (algebraMap Γ(X, V) R')).toAlgebra
      have hker : RingHom.ker (algebraMap Γ(X, V) (IsLocalRing.ResidueField R')) = p := by
        have hres : RingHom.ker (algebraMap R' (IsLocalRing.ResidueField R')) =
            IsLocalRing.maximalIdeal R' := IsLocalRing.ker_residue (R := R')
        rw [RingHom.algebraMap_toAlgebra, hp', ← RingHom.comap_ker, hres]
      rw [← finrank_tensor_eq_finrank_residueField_tensor Ω[Γ(X, V)⁄R] p
        (IsLocalRing.ResidueField R') hker]
      exact hrank (IsLocalRing.ResidueField R')
    have h₂ : Module.finrank q.ResidueField (q.ResidueField ⊗[Γ(X, V)] Ω[Γ(X, V)⁄R]) =
        Module.finrank R' (R' ⊗[X.presheaf.stalk x] Ω[X.presheaf.stalk x⁄R]) := by
      let : Algebra Γ(X, V) (FractionRing R') :=
        ((algebraMap R' (FractionRing R')).comp (algebraMap Γ(X, V) R')).toAlgebra
      have hker : RingHom.ker (algebraMap Γ(X, V) (FractionRing R')) = q := by
        rw [RingHom.algebraMap_toAlgebra, hq', ← RingHom.comap_ker,
          (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R' (FractionRing R')),
          ← RingHom.ker_eq_comap_bot]
      rw [← finrank_tensor_eq_finrank_residueField_tensor Ω[Γ(X, V)⁄R] q (FractionRing R') hker]
      exact hrank (FractionRing R')
    have : Algebra.IsSmoothAt R p :=
      Algebra.isSmoothAt_of_le_of_finrank_tensorProduct_kaehlerDifferential_eq
        p q hqp (h₁.trans h₂.symm)
    exact Algebra.FormallySmooth.of_equiv
      ((IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
        (X.presheaf.stalk x)).restrictScalars R)
end
end

section

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace NeronModelInfra

section StalkAlgebra

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) (y : Y)

theorem ofHom_stalkAlgebraMap_eq :
    CommRingCat.ofHom (stalkAlgebraMap f y) =
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (Spec (CommRingCat.of R)).presheaf.germ ⊤ (f.base y) trivial) ≫ f.stalkMap y := by
  ext r
  exact (SchemeTheory.LocalGeometry.SmoothnessDefect.stalkMap_toStalk f y r).symm

theorem fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra :
    let : Algebra R (Y.presheaf.stalk y) := stalkAlgebra f y
    Y.fromSpecStalk y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y))) := by
  intro stalkBaseAlgebra
  change Y.fromSpecStalk y ≫ f = Spec.map (CommRingCat.ofHom (stalkAlgebraMap f y))
  rw [ofHom_stalkAlgebraMap_eq, Spec.map_comp, ← Scheme.SpecMap_stalkMap_fromSpecStalk f,
    Spec.fromSpecStalk_eq]

end StalkAlgebra

end NeronModelInfra
end
end

end Src_DotTwoNeronPort032

section Src_DotTwoNeronPort047

section

namespace AbelianVarieties
namespace NOSProofs
namespace IntegralSchemeImage
universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite

end IntegralSchemeImage
end NOSProofs
end AbelianVarieties
end

noncomputable section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.IntegralSchemeImage
universe u
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite
theorem AlgebraicGeometry.Scheme.Hom.isIntegral_image_and_isIso_stalkMap_toImage_genericPoint
    {X P : Scheme.{u}} [IsIntegral X] (f : X ⟶ P) [IsImmersion f] [QuasiCompact f] :
    ∃ (_ : IsIntegral f.image),
      f.toImage.base (genericPoint X) = genericPoint f.image ∧
      IsIso (f.toImage.stalkMap (genericPoint X)) := by
  have hirr : IrreducibleSpace ↥f.image := by
    rw [irreducibleSpace_def]
    have h1 : IsIrreducible (Set.range ⇑f.toImage) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ X).image _ f.toImage.continuous.continuousOn
    have h2 := h1.closure
    rwa [f.toImage.denseRange.closure_range] at h2
  have hcov : ∀ U : P.affineOpens, IsReduced (f.ker.subschemeCover.openCover.X U) := by
    intro U
    have hq0 :=
      isReduced_of_injective (RingHom.kerLift (f.app U).hom) (RingHom.kerLift_injective _)
    have hq := isReduced_of_injective (R := Γ(P, (U : P.Opens)) ⧸ f.ker.ideal U)
      (Ideal.quotEquivOfEq (f.ker_apply U)) (Ideal.quotEquivOfEq (f.ker_apply U)).injective
    change IsReduced (Spec (.of (Γ(P, (U : P.Opens)) ⧸ f.ker.ideal U)))
    infer_instance
  have hred : IsReduced f.image :=
    @IsReduced.of_openCover f.image f.ker.subschemeCover.openCover hcov
  have : IsIntegral f.image := isIntegral_of_irreducibleSpace_of_isReduced f.image
  exact ⟨this, genericPoint_eq_of_isOpenImmersion f.toImage, inferInstance⟩

end

section

namespace AbelianVarieties
namespace NOSProofs
namespace DVRStalkIsomorphisms
universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite

namespace G3s

theorem stalkSpecializes_injective {X : Scheme.{u}} [IsIntegral X] {x y : X} (h : x ⤳ y) :
    Function.Injective (X.presheaf.stalkSpecializes h) := by
  have hgx : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  have hcomp : X.presheaf.stalkSpecializes h ≫ X.presheaf.stalkSpecializes hgx
      = X.presheaf.stalkSpecializes (hgx.trans h) := TopCat.Presheaf.stalkSpecializes_comp _ _ _
  have hinj : Function.Injective (X.presheaf.stalkSpecializes (hgx.trans h)) := by
    have : (X.presheaf.stalkSpecializes (hgx.trans h)).hom
        = algebraMap (X.presheaf.stalk y) X.functionField := rfl
    rw [show (X.presheaf.stalkSpecializes (hgx.trans h) : _ → _) = algebraMap (X.presheaf.stalk y)
        X.functionField
      from rfl]
    exact IsFractionRing.injective _ _
  have hinj' : Function.Injective ((X.presheaf.stalkSpecializes hgx) ∘ (X.presheaf.stalkSpecializes
      h)) := by
    intro a b hab
    apply hinj
    rw [← hcomp]
    exact hab
  exact hinj'.of_comp

theorem exists_frac {G : Scheme.{u}} [IsIntegral G] (y z : G) (hy : y = genericPoint G) (h : y ⤳ z)
    (k : G.presheaf.stalk y) :
    ∃ r s : G.presheaf.stalk z, s ≠ 0 ∧ k * G.presheaf.stalkSpecializes h s =
        G.presheaf.stalkSpecializes h r := by
  subst hy
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors (G.presheaf.stalk z)) (S :=
      G.functionField) k
  refine ⟨r, s.1, nonZeroDivisors.ne_zero s.2, ?_⟩
  exact hrs

theorem main {Γ G : Scheme.{u}} [IsIntegral Γ] [IsIntegral G] (π : Γ ⟶ G)
    (hgen : π.base (genericPoint Γ) = genericPoint G)
    (hbir : IsIso (π.stalkMap (genericPoint Γ)))
    (γ : Γ) [IsDiscreteValuationRing (G.presheaf.stalk (π.base γ))] :
    IsIso (π.stalkMap γ) := by
  set R := G.presheaf.stalk (π.base γ) with hR
  set A := Γ.presheaf.stalk γ with hA
  let φ : R →+* A := (π.stalkMap γ).hom
  have hξγ : genericPoint Γ ⤳ γ := (genericPoint_spec Γ).specializes trivial
  let ι : A →+* Γ.functionField := (Γ.presheaf.stalkSpecializes hξγ).hom
  have hι : Function.Injective ι := stalkSpecializes_injective hξγ
  let sp : R →+* G.presheaf.stalk (π.base (genericPoint Γ)) :=
    (G.presheaf.stalkSpecializes (π.base.hom.map_specializes hξγ)).hom
  let ψ : G.presheaf.stalk (π.base (genericPoint Γ)) →+* Γ.functionField := (π.stalkMap
      (genericPoint Γ)).hom
  have hsq : ∀ r : R, ψ (sp r) = ι (φ r) := fun r =>
    Scheme.Hom.stalkSpecializes_stalkMap_apply π (genericPoint Γ) γ hξγ r
  have hψ : Function.Bijective ψ := ConcreteCategory.bijective_of_isIso (π.stalkMap (genericPoint
      Γ))
  have hsp : Function.Injective sp := stalkSpecializes_injective _
  have hinj : Function.Injective φ := by
    intro a b hab
    apply hsp; apply hψ.1
    rw [hsq, hsq, hab]
  have hfrac : ∀ a : A, ∃ r s : R, s ≠ 0 ∧ a * φ s = φ r := by
    intro a
    obtain ⟨k, hk⟩ := hψ.2 (ι a)
    obtain ⟨r, s, hs, hrs⟩ := exists_frac (π.base (genericPoint Γ)) (π.base γ) hgen
      (π.base.hom.map_specializes hξγ) k
    refine ⟨r, s, hs, hι ?_⟩
    rw [map_mul, ← hsq, ← hsq, ← hk]
    rw [← map_mul]
    exact congrArg ψ hrs
  have hsurj : Function.Surjective φ := by
    intro a
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    obtain ⟨r, s, hs, hrs⟩ := hfrac a
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs hϖ
    by_cases hr : r = 0
    · subst hr
      rw [map_zero] at hrs
      have hφs : φ ((u : R) * ϖ ^ n) ≠ 0 := fun h0 => hs (hinj (h0.trans (map_zero φ).symm))
      exact ⟨0, by rw [map_zero]; exact (mul_eq_zero.mp hrs).resolve_right hφs |>.symm⟩
    obtain ⟨m, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hϖ
    have hϖA : φ ϖ ≠ 0 := fun h0 => hϖ.ne_zero (hinj (h0.trans (map_zero φ).symm))
    rcases Nat.lt_or_ge m n with hmn | hnm
    · exfalso
      have h1 : (a * φ u * φ ϖ ^ (n - m - 1)) * φ ϖ * φ ϖ ^ m = φ v * φ ϖ ^ m := by
        have : n = (n - m - 1) + 1 + m := by omega
        rw [this] at hrs
        simp only [map_mul, map_pow, pow_add, pow_one] at hrs
        simpa only [mul_assoc] using hrs
      have h2 : (a * φ u * φ ϖ ^ (n - m - 1)) * φ ϖ = φ v := mul_right_cancel₀ (pow_ne_zero m hϖA)
          h1
      have hunit : IsUnit (φ ϖ) := by
        have hv : IsUnit (φ v) := (Units.isUnit v).map φ
        rw [← h2] at hv
        exact isUnit_of_mul_isUnit_right hv
      exact hϖ.not_isUnit ((isUnit_map_iff φ ϖ).mp hunit)
    · refine ⟨((u⁻¹ : Rˣ) : R) * v * ϖ ^ (m - n), ?_⟩
      have h1 : a * φ u * φ ϖ ^ n = φ v * φ ϖ ^ (m - n) * φ ϖ ^ n := by
        rw [mul_assoc (φ v), ← pow_add, Nat.sub_add_cancel hnm]
        simpa only [map_mul, map_pow, mul_assoc] using hrs
      have h2 : a * φ u = φ v * φ ϖ ^ (m - n) :=
        mul_right_cancel₀ (pow_ne_zero n hϖA) h1
      have hu : φ ((u⁻¹ : Rˣ) : R) * φ u = 1 := by rw [← map_mul, Units.inv_mul, map_one]
      calc φ (((u⁻¹ : Rˣ) : R) * v * ϖ ^ (m - n))
          = φ ((u⁻¹ : Rˣ) : R) * (φ v * φ ϖ ^ (m - n)) := by
            rw [map_mul, map_mul, map_pow, mul_assoc]
        _ = φ ((u⁻¹ : Rˣ) : R) * (a * φ u) := by rw [h2]
        _ = a * (φ ((u⁻¹ : Rˣ) : R) * φ u) := by ring
        _ = a := by rw [hu, mul_one]
  exact (ConcreteCategory.isIso_iff_bijective (π.stalkMap γ)).mpr ⟨hinj, hsurj⟩

end G3s

end DVRStalkIsomorphisms
end NOSProofs
end AbelianVarieties
end

noncomputable section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.DVRStalkIsomorphisms
universe u
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite
theorem AlgebraicGeometry.Scheme.Hom.isIso_stalkMap_of_isIso_stalkMap_genericPoint
    {Γ G : Scheme.{u}} [IsIntegral Γ] [IsIntegral G] (π : Γ ⟶ G)
    (hgen : π.base (genericPoint Γ) = genericPoint G)
    (hbir : IsIso (π.stalkMap (genericPoint Γ)))
    (γ : Γ)
    [IsDiscreteValuationRing (G.presheaf.stalk (π.base γ))] :
    IsIso (π.stalkMap γ) :=
  G3s.main π hgen hbir γ

end

section

namespace AbelianVarieties
namespace NOSProofs
namespace NormalSections
universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

theorem isIntegrallyClosed_of_subsingleton (R : Type u) [CommRing R] [Subsingleton R] :
    IsIntegrallyClosed R :=
  (isIntegrallyClosed_iff (FractionRing R)).mpr fun {_} _ => ⟨0, Subsingleton.elim _ _⟩

end NormalSections
end NOSProofs
end AbelianVarieties
end

noncomputable section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.NormalSections
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
theorem AlgebraicGeometry.IsIntegral.isIntegrallyClosed_sections_of_forall_isIntegrallyClosed_stalk {X : Scheme.{u}} [IsIntegral
    X]
    (h : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (U : X.Opens) (hU : IsAffineOpen U) :
    IsIntegrallyClosed Γ(X, U) := by
  by_cases hne : Nonempty U
  · have : Nonempty U := hne
    refine IsIntegrallyClosed.of_localization_maximal fun p _ hp => ?_
    let y : PrimeSpectrum Γ(X, U) := ⟨p, hp.isPrime⟩
    have hy : hU.fromSpec.base y ∈ U := by
      rw [← SetLike.mem_coe, ← hU.range_fromSpec]
      exact ⟨y, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x : U, hU.primeIdealOf x = y :=
      ⟨⟨hU.fromSpec.base y, hy⟩, hU.fromSpec.injective (by rw [hU.fromSpec_primeIdealOf])⟩
    have : IsLocalization.AtPrime (X.presheaf.stalk x.1) p := by
      have := hU.isLocalization_stalk x
      rw [hx] at this
      exact this
    have : IsIntegrallyClosed (X.presheaf.stalk x.1) := h x.1
    exact IsIntegrallyClosed.of_equiv
      (IsLocalization.algEquiv p.primeCompl (X.presheaf.stalk x.1) (Localization.AtPrime
          p)).toRingEquiv
  · have hU0 : U = ⊥ := by
      ext z
      simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
      exact fun hz => hne ⟨⟨z, hz⟩⟩
    subst hU0
    exact AbelianVarieties.NOSProofs.NormalSections.isIntegrallyClosed_of_subsingleton _

end

section

namespace AbelianVarieties
namespace NOSProofs
namespace SmoothNormality
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

end SmoothNormality
end NOSProofs
end AbelianVarieties
end

noncomputable section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.SmoothNormality
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
theorem AlgebraicGeometry.isIntegrallyClosed_sections_of_smooth_of_forall_isIntegrallyClosed_sections
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] [IsIntegral X] [IsIntegral Y]
    (hY : ∀ V : Y.Opens, IsAffineOpen V → IsIntegrallyClosed Γ(Y, V))
    (U : X.Opens) (hU : IsAffineOpen U) : IsIntegrallyClosed Γ(X, U) := by
  refine AlgebraicGeometry.IsIntegral.isIntegrallyClosed_sections_of_forall_isIntegrallyClosed_stalk
    (X := X) (fun x => ?_) U hU
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.base x)) isOpen_univ
  replace hV : IsAffineOpen (V : Y.Opens) := hV
  have : IsAffine (V : Scheme.{u}) := hV
  have hne : Nonempty (V : Scheme.{u}) := ⟨⟨f.base x, hxV⟩⟩
  have : IsIntegral (V : Scheme.{u}) := isIntegral_of_isOpenImmersion (Scheme.Opens.ι V)
  have : IsDomain Γ((V : Scheme.{u}), ⊤) := inferInstance
  have : IsIntegrallyClosed Γ((V : Scheme.{u}), ⊤) := by
    have : IsIntegrallyClosed Γ(Y, V) := hY V hV
    exact IsIntegrallyClosed.of_equiv (Scheme.Opens.topIso V).commRingCatIsoToRingEquiv.symm
  have : Smooth (f ∣_ V) := inferInstance
  have hx' : x ∈ f ⁻¹ᵁ V := hxV
  have h2 : IsIntegrallyClosed
      (((f ⁻¹ᵁ V : X.Opens) : Scheme.{u}).presheaf.stalk ⟨x, hx'⟩) :=
    (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk (f ∣_ V) ⟨x, hx'⟩).2
  have e2 : ((f ⁻¹ᵁ V : X.Opens) : Scheme.{u}).presheaf.stalk ⟨x, hx'⟩ ≅ X.presheaf.stalk x :=
    (f ⁻¹ᵁ V).stalkIso ⟨x, hx'⟩
  exact IsIntegrallyClosed.of_equiv e2.commRingCatIsoToRingEquiv

end

section

namespace AbelianVarieties
namespace NOSProofs
namespace BirationalOpenImmersions
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology Opposite

universe u

namespace P2mZmtBir534

section Algebra

theorem bijective_algebraMap_integralClosure {A C E K : Type*} [CommRing A] [CommRing C] [CommRing
    E]
    [Field K] [Algebra A C] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A]
    (φ : C →+* E) (hφ : Function.Injective φ) (ψ : E →+* K) (hψ : Function.Injective ψ)
    (hcomm : ∀ x : A, ψ (φ (algebraMap A C x)) = algebraMap A K x) :
    Function.Bijective (algebraMap A (integralClosure A C)) := by
  have hcomp : (ψ.comp φ).comp (algebraMap A C) = algebraMap A K := RingHom.ext hcomm
  constructor
  · intro x₁ x₂ h
    apply IsFractionRing.injective A K
    rw [← hcomm, ← hcomm]
    have h' : ((algebraMap A (integralClosure A C) x₁ : integralClosure A C) : C) =
        ((algebraMap A (integralClosure A C) x₂ : integralClosure A C) : C) := by rw [h]
    rw [Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap] at h'
    rw [h']
  · rintro ⟨c, hc⟩
    have hint : IsIntegral A (ψ (φ c)) := by
      obtain ⟨p, hp, hpc⟩ := hc
      refine ⟨p, hp, ?_⟩
      have h1 := congrArg (ψ.comp φ) hpc
      rw [Polynomial.hom_eval₂, hcomp, map_zero] at h1
      exact h1
    obtain ⟨a', ha'⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
    refine ⟨a', Subtype.ext ?_⟩
    rw [Subalgebra.coe_algebraMap]
    apply hφ
    apply hψ
    rw [hcomm, ha']

theorem exists_injective_of_away {A K L : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] [CommRing L] [Algebra A L] (a : A) (ha : a ≠ 0) [IsLocalization.Away a L] :
    ∃ ψ : L →+* K, Function.Injective ψ ∧ ∀ x, ψ (algebraMap A L x) = algebraMap A K x := by
  have hg : ∀ y : Submonoid.powers a, IsUnit (algebraMap A K y) := by
    rintro ⟨_, n, rfl⟩
    rw [isUnit_iff_ne_zero, map_pow]
    exact pow_ne_zero _ (fun h => ha ((IsFractionRing.to_map_eq_zero_iff (K := K)).mp h))
  refine ⟨IsLocalization.lift (M := Submonoid.powers a) hg, ?_, fun x => IsLocalization.lift_eq hg
      x⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers a) x
  simp only at hx ⊢
  rw [IsLocalization.lift_mk', mul_eq_zero] at hx
  rcases hx with hx | hx
  · rw [IsFractionRing.to_map_eq_zero_iff] at hx
    rw [hx, IsLocalization.mk'_zero]
  · exact absurd hx (Units.ne_zero _)

end Algebra

section Restrict

theorem map_injective_of_subset_closure {X : Scheme.{u}} [IsReduced X] {O O' : X.Opens} (h : O' ≤ O)
    (hd : (O : Set X) ⊆ closure (O' : Set X)) :
    Function.Injective (X.presheaf.map (homOfLE h).op) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h1 : X.basicOpen ((X.presheaf.map (homOfLE h).op) x) = O' ⊓ X.basicOpen x := X.basicOpen_res
      x _
  rw [hx, Scheme.basicOpen_zero] at h1
  have h2 : X.basicOpen x = ⊥ := by
    rw [eq_bot_iff]
    intro p hp
    have hpO : p ∈ (O : Set X) := X.basicOpen_le x hp
    have hcl := hd hpO
    rw [mem_closure_iff] at hcl
    obtain ⟨p', hp'1, hp'2⟩ := hcl _ (X.basicOpen x).isOpen hp
    have : p' ∈ (O' ⊓ X.basicOpen x : X.Opens) := ⟨hp'2, hp'1⟩
    rw [← h1] at this
    exact this
  exact (AlgebraicGeometry.basicOpen_eq_bot_iff x).mp h2

end Restrict

section SectionIso

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) (s : (V : Scheme.{u}) ⟶ X) (hs : s ≫ f = V.ι)

include hs in
theorem range_s_subset : Set.range s.base ⊆ Set.range (f ⁻¹ᵁ V).ι.base := by
  rintro _ ⟨v, rfl⟩
  rw [Scheme.Opens.range_ι]
  change f (s v) ∈ V
  rw [← Scheme.Hom.comp_apply, hs]
  exact (Scheme.Opens.range_ι V).le ⟨v, rfl⟩

def sL : (V : Scheme.{u}) ⟶ (f ⁻¹ᵁ V : Scheme.{u}) :=
  IsOpenImmersion.lift (f ⁻¹ᵁ V).ι s (range_s_subset f V s hs)

theorem sL_ι : sL f V s hs ≫ (f ⁻¹ᵁ V).ι = s := IsOpenImmersion.lift_fac _ _ _

theorem sL_ι_assoc {W : Scheme.{u}} (h : X ⟶ W) : sL f V s hs ≫ (f ⁻¹ᵁ V).ι ≫ h = s ≫ h := by
  simpa only [Category.assoc] using eq_whisker (sL_ι f V s hs) h

theorem sL_restrict : sL f V s hs ≫ (f ∣_ V) = 𝟙 _ := by
  rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, sL_ι_assoc, hs, Category.id_comp]

scoped instance isClosedImmersion_sL [IsSeparated f] : IsClosedImmersion (sL f V s hs) := by
  have : IsClosedImmersion (sL f V s hs ≫ (f ∣_ V)) := by rw [sL_restrict]; infer_instance
  exact IsClosedImmersion.of_comp (sL f V s hs) (f ∣_ V)

theorem denseRange_sL (hsd : DenseRange s.base) : DenseRange (sL f V s hs).base := by
  have hemb : IsOpenEmbedding (f ⁻¹ᵁ V).ι.base := (f ⁻¹ᵁ V).ι.isOpenEmbedding
  have h1 : Set.range (sL f V s hs).base = (f ⁻¹ᵁ V).ι.base ⁻¹' Set.range s.base := by
    ext p
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨v, ?_⟩
      rw [← Scheme.Hom.comp_apply, sL_ι]
    · rintro ⟨v, hv⟩
      refine ⟨v, hemb.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, sL_ι]
      exact hv
  rw [DenseRange, h1]
  exact hsd.preimage hemb.isOpenMap

theorem surjective_sL [IsSeparated f] (hsd : DenseRange s.base) : Surjective (sL f V s hs) := by
  refine ⟨fun p => ?_⟩
  have hcl : IsClosed (Set.range (sL f V s hs).base) := (sL f V s
      hs).isClosedEmbedding.isClosed_range
  have : p ∈ closure (Set.range (sL f V s hs).base) := denseRange_sL f V s hs hsd p
  rw [hcl.closure_eq] at this
  exact this

theorem isIso_sL [IsSeparated f] [IsReduced X] (hsd : DenseRange s.base) : IsIso (sL f V s hs) := by
  have : Surjective (sL f V s hs) := surjective_sL f V s hs hsd
  exact isIso_of_isClosedImmersion_of_surjective _

include hs in
theorem isIso_app_s [IsSeparated f] [IsReduced X] (hsd : DenseRange s.base) (O : X.Opens)
    (hO : O ≤ f ⁻¹ᵁ V) : IsIso (s.app O) := by
  have : IsIso (sL f V s hs) := isIso_sL f V s hs hsd
  have hO' : O ≤ (f ⁻¹ᵁ V).ι.opensRange := by rwa [Scheme.Opens.opensRange_ι]
  have : IsIso ((f ⁻¹ᵁ V).ι.app O) := Scheme.Hom.isIso_app _ O hO'
  rw [Scheme.Hom.congr_app (sL_ι f V s hs).symm O, Scheme.Hom.comp_app]
  have i1 : IsIso ((sL f V s hs).app ((f ⁻¹ᵁ V).ι ⁻¹ᵁ O)) := inferInstance
  have i2 : IsIso ((f ⁻¹ᵁ V).ι.app O ≫ (sL f V s hs).app ((f ⁻¹ᵁ V).ι ⁻¹ᵁ O)) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ this i1
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ i2 inferInstance

end SectionIso

section IntegralNbhd

variable {Y : Scheme.{u}} [IsLocallyNoetherian Y] (hY : ∀ y : Y, IsDomain (Y.presheaf.stalk y))

include hY in
theorem exists_affine_integral_nbhd (y : Y) (O : Y.Opens) (hy : y ∈ O) :
    ∃ W : Y.Opens, IsAffineOpen W ∧ y ∈ W ∧ W ≤ O ∧ IsIntegral (W : Scheme.{u}) := by
  have hopen : IsOpen (irreducibleComponent y) :=
    (AlgebraicGeometry.isOpen_irreducibleComponent_of_isDomain_stalk hY y).1
  obtain ⟨_, ⟨W, hW, rfl⟩, hyW, hWsub⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (show y ∈ irreducibleComponent y ∩ (O : Set Y) from ⟨mem_irreducibleComponent, hy⟩)
    (hopen.inter O.isOpen)
  refine ⟨W, hW, hyW, fun p hp => (hWsub hp).2, ?_⟩
  have : ∀ p : Y, IsReduced (Y.presheaf.stalk p) := fun p => inferInstance
  have : IsReduced Y := isReduced_of_isReduced_stalk Y
  have hirr : IsIrreducible ((W : Set Y)) :=
    ⟨⟨y, hyW⟩, isIrreducible_irreducibleComponent.isPreirreducible.open_subset W.isOpen
      (fun p hp => (hWsub hp).1)⟩
  have : IrreducibleSpace (W : Scheme.{u}) := isIrreducible_iff_irreducibleSpace.mp hirr
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end IntegralNbhd

section Local

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) (s : (V : Scheme.{u}) ⟶ X)

theorem preimage_subset_closure (W D : Y.Opens) (hDW : D ≤ W) (hD : (D : Set Y).Nonempty)
    (hW : IsIrreducible (W : Set Y)) (hs : s ≫ f = V.ι) (hsd : DenseRange s.base) :
    ((f ⁻¹ᵁ W : X.Opens) : Set X) ⊆ closure ((f ⁻¹ᵁ D : X.Opens) : Set X) := by
  intro x hx
  rw [mem_closure_iff]
  intro N hN hxN
  let N' : Set X := N ∩ (f ⁻¹ᵁ W : X.Opens)
  have hN' : IsOpen N' := hN.inter (f ⁻¹ᵁ W).isOpen
  obtain ⟨_, ⟨v, rfl⟩, hvN'⟩ : (Set.range s.base ∩ N').Nonempty := by
    rw [Set.inter_comm]; exact hsd.inter_open_nonempty N' hN' ⟨x, hxN, hx⟩
  let M : Set Y := V.ι.base '' (s.base ⁻¹' N')
  have hMopen : IsOpen M := V.ι.isOpenEmbedding.isOpenMap _ (hN'.preimage s.base.hom.continuous)
  have hMW : M ⊆ (W : Set Y) := by
    rintro _ ⟨v', hv', rfl⟩
    have : f (s v') ∈ W := hv'.2
    rwa [← Scheme.Hom.comp_apply, hs] at this
  have hMne : ((W : Set Y) ∩ M).Nonempty := ⟨V.ι v, hMW ⟨v, hvN', rfl⟩, ⟨v, hvN', rfl⟩⟩
  have hDne : ((W : Set Y) ∩ D).Nonempty := by
    obtain ⟨d, hd⟩ := hD; exact ⟨d, hDW hd, hd⟩
  obtain ⟨_, -, ⟨v', hv'N', rfl⟩, hv'D⟩ := hW.isPreirreducible M D hMopen D.isOpen hMne hDne
  refine ⟨s v', hv'N'.1, ?_⟩
  change f (s v') ∈ D
  rwa [← Scheme.Hom.comp_apply, hs]

variable (hs : s ≫ f = V.ι) (W : Y.Opens) (D : Y.Opens) (hDW : D ≤ W)

def phi : Γ(X, f ⁻¹ᵁ W) ⟶ Γ(V, V.ι ⁻¹ᵁ D) :=
  s.appLE (f ⁻¹ᵁ W) (V.ι ⁻¹ᵁ D) (by
    rw [← Scheme.Hom.comp_preimage, hs]
    exact V.ι.preimage_mono hDW)

theorem app_phi : f.app W ≫ phi f V s hs W D hDW = V.ι.appLE W (V.ι ⁻¹ᵁ D) (V.ι.preimage_mono hDW)
    := by
  rw [phi, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  simp only [Scheme.Hom.appLE, Scheme.Hom.congr_app hs W, Category.assoc, ← Functor.map_comp]
  rfl

omit hs in
theorem map_app : Y.presheaf.map (homOfLE hDW).op ≫ V.ι.app D =
    V.ι.appLE W (V.ι ⁻¹ᵁ D) (V.ι.preimage_mono hDW) := by
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE]

omit hs in
theorem isIso_ιapp (hDV : D ≤ V) : IsIso (V.ι.app D) :=
  Scheme.Hom.isIso_app _ D (by rwa [Scheme.Opens.opensRange_ι])

theorem phi_injective [IsSeparated f] [IsReduced X] (hsd : DenseRange s.base) (hDV : D ≤ V)
    (hd : ((f ⁻¹ᵁ W : X.Opens) : Set X) ⊆ closure ((f ⁻¹ᵁ D : X.Opens) : Set X)) :
    Function.Injective (phi f V s hs W D hDW) := by
  have hle : f ⁻¹ᵁ D ≤ f ⁻¹ᵁ W := f.preimage_mono hDW
  have h1 : phi f V s hs W D hDW = X.presheaf.map (homOfLE hle).op ≫ s.appLE (f ⁻¹ᵁ D) (V.ι ⁻¹ᵁ D)
      (by rw [← Scheme.Hom.comp_preimage, hs]) := by
    rw [phi, Scheme.Hom.map_appLE]
  have h2 : s.appLE (f ⁻¹ᵁ D) (V.ι ⁻¹ᵁ D) (by rw [← Scheme.Hom.comp_preimage, hs]) =
      s.app (f ⁻¹ᵁ D) ≫ (V : Scheme.{u}).presheaf.map (homOfLE (by rw [← Scheme.Hom.comp_preimage,
          hs])).op :=
    rfl
  have : IsIso (s.app (f ⁻¹ᵁ D)) := isIso_app_s f V s hs hsd _ (f.preimage_mono hDV)
  have : IsIso ((V : Scheme.{u}).presheaf.map
      (homOfLE (show V.ι ⁻¹ᵁ D ≤ s ⁻¹ᵁ f ⁻¹ᵁ D by rw [← Scheme.Hom.comp_preimage, hs])).op) := by
    have heq : V.ι ⁻¹ᵁ D = s ⁻¹ᵁ f ⁻¹ᵁ D := by rw [← Scheme.Hom.comp_preimage, hs]
    have : homOfLE heq.le = eqToHom heq :=
      Subsingleton.elim _ _
    rw [this, eqToHom_op]
    infer_instance
  have h3 : Function.Injective (s.appLE (f ⁻¹ᵁ D) (V.ι ⁻¹ᵁ D) (by rw [← Scheme.Hom.comp_preimage,
      hs])) := by
    rw [h2]
    exact (asIso (s.app (f ⁻¹ᵁ D) ≫ (V : Scheme.{u}).presheaf.map (homOfLE
        _).op)).commRingCatIsoToRingEquiv.injective
  rw [h1]
  exact h3.comp (map_injective_of_subset_closure hle hd)

end Local

section Main

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f] [QuasiCompact f] [IsReduced X]
variable (hY : ∀ y : Y, IsDomain (Y.presheaf.stalk y) ∧ IsIntegrallyClosed (Y.presheaf.stalk y))
variable (V : Y.Opens) (hV : Dense (V : Set Y))
variable (s : (V : Scheme.{u}) ⟶ X) (hs : s ≫ f = V.ι) (hsd : DenseRange s.base)

include hY hV hs hsd in
theorem isIso_fromNormalization_app (W : Y.Opens) (hW : IsAffineOpen W) [IsIntegral (W :
    Scheme.{u})]
    (hWne : ((W : Set Y)).Nonempty) : IsIso (f.fromNormalization.app W) := by
  have : IsAffine (W : Scheme.{u}) := hW
  have hst : ∀ x : (W : Scheme.{u}), IsIntegrallyClosed ((W : Scheme.{u}).presheaf.stalk x) := fun
      x =>
    @IsIntegrallyClosed.of_equiv _ _ _ _ (asIso (W.ι.stalkMap x)).commRingCatIsoToRingEquiv (hY _).2
  have hIC0 : IsIntegrallyClosed Γ(↑W, ⊤) :=
    AlgebraicGeometry.IsIntegral.isIntegrallyClosed_sections_of_forall_isIntegrallyClosed_stalk hst
        ⊤
      (isAffineOpen_top _)
  have hIC : IsIntegrallyClosed Γ(Y, W) :=
    @IsIntegrallyClosed.of_equiv _ _ _ _ W.topIso.commRingCatIsoToRingEquiv hIC0
  have hdom : IsDomain Γ(Y, W) := MulEquiv.isDomain Γ(↑W, ⊤)
      W.topIso.symm.commRingCatIsoToRingEquiv.toMulEquiv
  obtain ⟨y₀, hy₀W, hy₀V⟩ := hV.inter_open_nonempty _ W.isOpen hWne
  obtain ⟨a, haV, hy₀a⟩ := hW.exists_basicOpen_le ⟨y₀, hy₀V⟩ hy₀W
  have ha : a ≠ 0 := by
    rintro rfl
    rw [Scheme.basicOpen_zero] at hy₀a
    exact hy₀a
  set D := Y.basicOpen a with hD
  have hDW : D ≤ W := Y.basicOpen_le a
  have hWirr : IsIrreducible ((W : Set Y)) :=
    isIrreducible_iff_irreducibleSpace.mpr (by exact (inferInstance : IrreducibleSpace (W :
        Scheme.{u})))
  have hd := preimage_subset_closure f V s W D hDW ⟨y₀, hy₀a⟩ hWirr hs hsd
  let : Algebra Γ(Y, W) Γ(X, f ⁻¹ᵁ W) := (f.app W).hom.toAlgebra
  have hφ := phi_injective f V s hs W D hDW hsd haV hd
  have : IsLocalization.Away a Γ(Y, Y.basicOpen a) := hW.isLocalization_basicOpen a
  obtain ⟨ψ₀, hψ₀, hψ₀c⟩ := exists_injective_of_away (A := Γ(Y, W)) (K := FractionRing Γ(Y, W))
    (L := Γ(Y, Y.basicOpen a)) a ha
  have hιD : IsIso (V.ι.app D) := isIso_ιapp V D haV
  let ψ : Γ(V, V.ι ⁻¹ᵁ D) →+* FractionRing Γ(Y, W) := ψ₀.comp (inv (V.ι.app D)).hom
  have hψ : Function.Injective ψ :=
    hψ₀.comp (asIso (inv (V.ι.app D))).commRingCatIsoToRingEquiv.injective
  have hcomm : ∀ x : Γ(Y, W), ψ ((phi f V s hs W D hDW).hom (algebraMap Γ(Y, W) Γ(X, f ⁻¹ᵁ W) x)) =
      algebraMap Γ(Y, W) (FractionRing Γ(Y, W)) x := by
    intro x
    have h1 : (phi f V s hs W D hDW).hom (algebraMap Γ(Y, W) Γ(X, f ⁻¹ᵁ W) x) =
        (f.app W ≫ phi f V s hs W D hDW).hom x := rfl
    rw [h1, app_phi, ← map_app V W D hDW]
    change ψ₀ ((Y.presheaf.map (homOfLE hDW).op ≫ V.ι.app D ≫ inv (V.ι.app D)).hom x) = _
    rw [IsIso.hom_inv_id, Category.comp_id]
    exact hψ₀c x
  have hbij := bijective_algebraMap_integralClosure (phi f V s hs W D hDW).hom hφ ψ hψ hcomm
  rw [f.fromNormalization_app hW]
  have : IsIso (CommRingCat.ofHom (algebraMap ↑(Y.presheaf.obj (op W))
      ↥(integralClosure ↑Γ(Y, W) ↑Γ(X, f ⁻¹ᵁ W)))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ this inferInstance

include hY hV hs hsd in
theorem isIso_fromNormalization [IsLocallyNoetherian Y] : IsIso f.fromNormalization := by
  have hdom : ∀ y : Y, IsDomain (Y.presheaf.stalk y) := fun y => (hY y).1
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms Scheme.{u})
  intro y
  obtain ⟨W, hW, hyW, _, hWint⟩ := exists_affine_integral_nbhd hdom y ⊤ trivial
  refine ⟨W, hyW, (isIso_morphismRestrict_iff_isIso_app f.fromNormalization hW).mpr ?_⟩
  have : IsIntegral (W : Scheme.{u}) := hWint
  exact isIso_fromNormalization_app f hY V hV s hs hsd W hW ⟨y, hyW⟩

include hY hV hs hsd in
theorem isOpenImmersion [IsLocallyNoetherian Y] [LocallyQuasiFinite f] [LocallyOfFiniteType f] :
    IsOpenImmersion f := by
  have : IsIso f.fromNormalization := isIso_fromNormalization f hY V hV s hs hsd
  rw [← f.toNormalization_fromNormalization]
  infer_instance

end Main

end P2mZmtBir534

end
end BirationalOpenImmersions
end NOSProofs
end AbelianVarieties
end

noncomputable section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.BirationalOpenImmersions
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology Opposite
universe u
theorem AlgebraicGeometry.isOpenImmersion_of_locallyQuasiFinite_of_isIntegrallyClosed_stalk_of_denseRange
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyQuasiFinite f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    [IsReduced X] [IsLocallyNoetherian Y]
    (hY : ∀ y : Y, IsDomain (Y.presheaf.stalk y) ∧ IsIntegrallyClosed (Y.presheaf.stalk y))
    (V : Y.Opens) (hV : Dense (V : Set Y))
    (s : (V : Scheme.{u}) ⟶ X) (hs : s ≫ f = V.ι) (hsd : DenseRange s.base) :
    IsOpenImmersion f :=
  AbelianVarieties.NOSProofs.BirationalOpenImmersions.P2mZmtBir534.isOpenImmersion
    f hY V hV s hs hsd

end

end Src_DotTwoNeronPort047

section Src_DotTwoNeronPort066

section ProofImplementation

namespace AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
namespace RelativeGroupLaw_exists_isGreatest_opens_difference_extension_of_dense

universe u

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian

noncomputable section

export GoodReductionJacobian (schemeHomOverComp schemeHomOverComp_coe RelativeGroupLaw)
namespace GoodReductionJacobian


namespace RelativeGroupLaw

export RelativeGroupLaw (mul_inv_cancel one_natural mul_assoc mul_one
  one mul_natural inv one_mul inv_mul_cancel mul)

namespace WeilExtField
namespace DOM

open RelativeGroupLaw

theorem eq_on_inf_of_eq_on_dense {P A B : Scheme.{u}} (sP : P ⟶ B) (f : A ⟶ B) [IsSeparated f]
    [IsReduced P]
    (W₁ W₂ : P.Opens) (g₁ : ↑W₁ ⟶ A) (g₂ : ↑W₂ ⟶ A)
    (hg₁ : g₁ ≫ f = W₁.ι ≫ sP) (hg₂ : g₂ ≫ f = W₂.ι ≫ sP)
    (W₀ : P.Opens) (h₀ : W₀ ≤ W₁ ⊓ W₂)
    (hdense : ((W₁ ⊓ W₂ : P.Opens) : Set P) ⊆ closure (W₀ : Set P))
    (hagree : P.homOfLE (h₀.trans inf_le_left) ≫ g₁ = P.homOfLE (h₀.trans inf_le_right) ≫ g₂) :
    P.homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁) ≫ g₁ = P.homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂) ≫ g₂ := by
  have : IsReduced (↑(W₁ ⊓ W₂) : Scheme.{u}) := isReduced_of_isOpenImmersion (W₁ ⊓ W₂).ι
  have : IsDominant (P.homOfLE h₀) := by
    rw [isDominant_iff]
    have hrange : Set.range (P.homOfLE h₀).base = (Subtype.val : ↥(W₁ ⊓ W₂) → P) ⁻¹' (W₀ : Set P)
      := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        change ((P.homOfLE h₀).base x).1 ∈ (W₀ : Set P)
        erw [Scheme.homOfLE_apply]
        exact x.2
      · intro hy
        refine ⟨⟨y.1, hy⟩, ?_⟩
        apply Subtype.ext
        rw [Scheme.homOfLE_apply]
    intro y
    rw [hrange]
    have hcl : (Subtype.val ⁻¹' closure (W₀ : Set P) : Set ↥(W₁ ⊓ W₂)) =
        closure (Subtype.val ⁻¹' (W₀ : Set P)) :=
      (IsOpen.isOpenMap_subtype_val (W₁ ⊓ W₂).2).preimage_closure_eq_closure_preimage
        continuous_subtype_val _
    have hy : y ∈ closure (Subtype.val ⁻¹' (W₀ : Set P) : Set ↥(W₁ ⊓ W₂)) := by
      rw [← hcl]; exact hdense y.2
    exact hy
  have hfg : (P.homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁) ≫ g₁) ≫ f =
      (P.homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂) ≫ g₂) ≫ f := by
    rw [Category.assoc, hg₁, Category.assoc, hg₂, ← Category.assoc, Scheme.homOfLE_ι, ←
      Category.assoc,
      Scheme.homOfLE_ι]
  refine ext_of_isDominant_of_isSeparated f hfg (P.homOfLE h₀) ?_
  rw [← Category.assoc, Scheme.homOfLE_homOfLE, ← Category.assoc, Scheme.homOfLE_homOfLE]
  exact hagree

theorem pullback_fst_comp_eq_of_eq_on_inf {P A : Scheme.{u}} (U U' Z : P.Opens) (eU : U ≤ Z) (eU' :
  U' ≤ Z)
    (gU : ↑U ⟶ A) (gU' : ↑U' ⟶ A)
    (hUU' : P.homOfLE (inf_le_left : U ⊓ U' ≤ U) ≫ gU = P.homOfLE (inf_le_right : U ⊓ U' ≤ U') ≫
      gU') :
    pullback.fst (P.homOfLE eU) (P.homOfLE eU') ≫ gU = pullback.snd (P.homOfLE eU) (P.homOfLE eU')
      ≫ gU' := by
  set i := P.homOfLE eU
  set i' := P.homOfLE eU'
  have hcond : pullback.fst i i' ≫ U.ι = pullback.snd i i' ≫ U'.ι := by
    rw [← Scheme.homOfLE_ι P eU, ← Category.assoc, pullback.condition, Category.assoc,
      Scheme.homOfLE_ι]
  have hrange : Set.range (pullback.fst i i' ≫ U.ι).base ⊆ Set.range (U ⊓ U').ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    rw [SetLike.mem_coe, TopologicalSpace.Opens.mem_inf]
    constructor
    · rw [Scheme.Hom.comp_apply]; exact ((pullback.fst i i').base z).2
    · rw [hcond, Scheme.Hom.comp_apply]; exact ((pullback.snd i i').base z).2
  let ℓ := IsOpenImmersion.lift (U ⊓ U').ι (pullback.fst i i' ≫ U.ι) hrange
  have hℓ : ℓ ≫ (U ⊓ U').ι = pullback.fst i i' ≫ U.ι := IsOpenImmersion.lift_fac _ _ _
  have h1 : ℓ ≫ P.homOfLE (inf_le_left : U ⊓ U' ≤ U) = pullback.fst i i' := by
    rw [← cancel_mono U.ι, Category.assoc, Scheme.homOfLE_ι, hℓ]
  have h2 : ℓ ≫ P.homOfLE (inf_le_right : U ⊓ U' ≤ U') = pullback.snd i i' := by
    rw [← cancel_mono U'.ι, Category.assoc, Scheme.homOfLE_ι, hℓ, hcond]
  rw [← h1, ← h2, Category.assoc, Category.assoc, hUU']

theorem exists_glue_of_eq_on_dense {P A B : Scheme.{u}} (sP : P ⟶ B) (f : A ⟶ B) [IsSeparated f]
    [IsReduced P]
    (W₁ W₂ : P.Opens) (g₁ : ↑W₁ ⟶ A) (g₂ : ↑W₂ ⟶ A)
    (hg₁ : g₁ ≫ f = W₁.ι ≫ sP) (hg₂ : g₂ ≫ f = W₂.ι ≫ sP)
    (W₀ : P.Opens) (h₀ : W₀ ≤ W₁ ⊓ W₂)
    (hdense : ((W₁ ⊓ W₂ : P.Opens) : Set P) ⊆ closure (W₀ : Set P))
    (hagree : P.homOfLE (h₀.trans inf_le_left) ≫ g₁ = P.homOfLE (h₀.trans inf_le_right) ≫ g₂) :
    ∃ g : ↑(W₁ ⊔ W₂) ⟶ A, P.homOfLE le_sup_left ≫ g = g₁ ∧ P.homOfLE le_sup_right ≫ g = g₂ := by
  have hinf := eq_on_inf_of_eq_on_dense sP f W₁ W₂ g₁ g₂ hg₁ hg₂ W₀ h₀ hdense hagree
  have h₀' : W₀ ≤ W₂ ⊓ W₁ := h₀.trans (le_of_eq (inf_comm W₁ W₂))
  have hdense' : ((W₂ ⊓ W₁ : P.Opens) : Set P) ⊆ closure (W₀ : Set P) := by
    rw [inf_comm]; exact hdense
  have hinf' := eq_on_inf_of_eq_on_dense sP f W₂ W₁ g₂ g₁ hg₂ hg₁ W₀ h₀' hdense' hagree.symm
  have hle : ∀ b : Bool, cond b W₁ W₂ ≤ W₁ ⊔ W₂ := by
    intro b; cases b
    · exact le_sup_right
    · exact le_sup_left
  let 𝒰 : (↑(W₁ ⊔ W₂) : Scheme.{u}).OpenCover :=
    Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) Bool (fun b => (↑(cond b W₁ W₂) : Scheme.{u}))
      (fun b => P.homOfLE (hle b))
      (by
        rintro ⟨q, hq⟩
        rcases TopologicalSpace.Opens.mem_sup.mp hq with h | h
        · exact ⟨true, ⟨q, h⟩, Subtype.ext (Scheme.homOfLE_apply _ _)⟩
        · exact ⟨false, ⟨q, h⟩, Subtype.ext (Scheme.homOfLE_apply _ _)⟩)
      (fun b => inferInstance)
  let fs : ∀ b : Bool, (↑(cond b W₁ W₂) : Scheme.{u}) ⟶ A := fun b =>
    match b with
    | true => g₁
    | false => g₂
  have key : ∀ (b b' : Bool),
      pullback.fst (P.homOfLE (hle b)) (P.homOfLE (hle b')) ≫ fs b =
        pullback.snd (P.homOfLE (hle b)) (P.homOfLE (hle b')) ≫ fs b' := by
    intro b b'
    cases b <;> cases b'
    · exact pullback_fst_comp_eq_of_eq_on_inf W₂ W₂ _ _ _ g₂ g₂ rfl
    · exact pullback_fst_comp_eq_of_eq_on_inf W₂ W₁ _ _ _ g₂ g₁ hinf'
    · exact pullback_fst_comp_eq_of_eq_on_inf W₁ W₂ _ _ _ g₁ g₂ hinf
    · exact pullback_fst_comp_eq_of_eq_on_inf W₁ W₁ _ _ _ g₁ g₁ rfl
  refine ⟨Scheme.Cover.glueMorphisms 𝒰 fs key, ?_, ?_⟩
  · exact Scheme.Cover.ι_glueMorphisms 𝒰 fs key true
  · exact Scheme.Cover.ι_glueMorphisms 𝒰 fs key false

theorem inv_natural {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R)) (ψ : T' ⟶ T) (hψ : ψ ≫ t
      = t')
    (x : SchemeHomOver t f) :
    schemeHomOverComp ψ hψ (G.inv t x) = G.inv t' (schemeHomOverComp ψ hψ x) := by
  set y := schemeHomOverComp ψ hψ x
  set z := schemeHomOverComp ψ hψ (G.inv t x)
  have h : G.mul t' z y = G.one t' := by
    simp only [y, z, ← G.mul_natural, G.inv_mul_cancel, G.one_natural]
  calc z = G.mul t' z (G.one t') := (G.mul_one t' z).symm
    _ = G.mul t' z (G.mul t' y (G.inv t' y)) := by rw [G.mul_inv_cancel]
    _ = G.mul t' (G.mul t' z y) (G.inv t' y) := by rw [G.mul_assoc]
    _ = G.inv t' y := by rw [h, G.one_mul]

section Main
variable {R : Type u} [CommRing R] {T : Scheme.{u}}

def prodOpen (t : T ⟶ Spec (CommRingCat.of R)) (V : T.Opens) : (pullback t t).Opens :=
  (pullback.fst t t) ⁻¹ᵁ V ⊓ (pullback.snd t t) ⁻¹ᵁ V

theorem mem_prodOpen_iff (t : T ⟶ Spec (CommRingCat.of R)) (V : T.Opens) (p : ↑(pullback t t)) :
    p ∈ prodOpen t V ↔ (pullback.fst t t).base p ∈ V ∧ (pullback.snd t t).base p ∈ V := Iff.rfl

def prFst (t : T ⟶ Spec (CommRingCat.of R)) (V : T.Opens) : (prodOpen t V).toScheme ⟶ V.toScheme :=
  (pullback t t).homOfLE inf_le_left ≫ (pullback.fst t t ∣_ V)

def prSnd (t : T ⟶ Spec (CommRingCat.of R)) (V : T.Opens) : (prodOpen t V).toScheme ⟶ V.toScheme :=
  (pullback t t).homOfLE inf_le_right ≫ (pullback.snd t t ∣_ V)

theorem bD_ι (t : T ⟶ Spec (CommRingCat.of R)) (V : T.Opens) :
    prFst t V ≫ V.ι = (prodOpen t V).ι ≫ pullback.fst t t := by
  unfold prFst prodOpen
  rw [Category.assoc, morphismRestrict_ι (pullback.fst t t) V, ← Category.assoc,
    Scheme.homOfLE_ι]

theorem cD_ι (t : T ⟶ Spec (CommRingCat.of R)) (V : T.Opens) :
    prSnd t V ≫ V.ι = (prodOpen t V).ι ≫ pullback.snd t t := by
  unfold prSnd prodOpen
  rw [Category.assoc, morphismRestrict_ι (pullback.snd t t) V, ← Category.assoc,
    Scheme.homOfLE_ι]

variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

def pt₁ (t : T ⟶ Spec (CommRingCat.of R)) (V : T.Opens) (v : SchemeHomOver (V.ι ≫ t) f) :
    SchemeHomOver ((prodOpen t V).ι ≫ pullback.fst t t ≫ t) f :=
  ⟨prFst t V ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, bD_ι, Category.assoc]⟩

def pt₂ (t : T ⟶ Spec (CommRingCat.of R)) (V : T.Opens) (v : SchemeHomOver (V.ι ≫ t) f) :
    SchemeHomOver ((prodOpen t V).ι ≫ pullback.fst t t ≫ t) f :=
  ⟨prSnd t V ≫ v.1, by
    rw [Category.assoc, v.2, ← Category.assoc, cD_ι, Category.assoc, ← pullback.condition]⟩

def diffMap (G : RelativeGroupLaw R f) (t : T ⟶ Spec (CommRingCat.of R)) (V : T.Opens)
    (v : SchemeHomOver (V.ι ≫ t) f) : SchemeHomOver ((prodOpen t V).ι ≫ pullback.fst t t ≫ t) f :=
  G.mul _ (pt₁ t V v) (G.inv _ (pt₂ t V v))

theorem recovery_core (G : RelativeGroupLaw R f) (t : T ⟶ Spec (CommRingCat.of R)) (V : T.Opens)
    (v : SchemeHomOver (V.ι ≫ t) f)
    {S : Scheme.{u}} (g : S ⟶ Spec (CommRingCat.of R)) (x y z : SchemeHomOver g f)
    (a' : S ⟶ (prodOpen t V).toScheme) (b c : S ⟶ V.toScheme)
    (hg : g = a' ≫ (prodOpen t V).ι ≫ pullback.fst t t ≫ t)
    (hx : x.1 = a' ≫ (diffMap G t V v).1) (hy : y.1 = c ≫ v.1) (hz : z.1 = b ≫ v.1)
    (hb : a' ≫ prFst t V = b) (hc : a' ≫ prSnd t V = c) :
    G.mul g x y = z := by
  subst hg
  have ex : x = schemeHomOverComp a' rfl (diffMap G t V v) := Subtype.ext
    (by rw [schemeHomOverComp_coe, hx])
  have ey : y = schemeHomOverComp a' rfl (pt₂ t V v) := Subtype.ext (by
    rw [schemeHomOverComp_coe, hy]; change c ≫ v.1 = a' ≫ prSnd t V ≫ v.1; rw [← Category.assoc,
      hc])
  have ez : z = schemeHomOverComp a' rfl (pt₁ t V v) := Subtype.ext (by
    rw [schemeHomOverComp_coe, hz]; change b ≫ v.1 = a' ≫ prFst t V ≫ v.1; rw [← Category.assoc,
      hb])
  rw [ex, ey, ez]
  unfold diffMap
  rw [G.mul_natural, inv_natural, G.mul_assoc, G.inv_mul_cancel, G.mul_one]

end Main

section Main2
variable {k : Type u} [Field k] {T : Scheme.{u}}

theorem dense_prodOpen (t : T ⟶ Spec (CommRingCat.of k)) [UniversallyOpen t] (V : T.Opens)
    (hV : Dense (V : Set T)) :
    Dense ((prodOpen t V : (pullback t t).Opens) : Set ↑(pullback t t)) := by
  have h1 : IsOpenMap (pullback.fst t t).base := Scheme.Hom.isOpenMap (pullback.fst t t)
  have h2 : IsOpenMap (pullback.snd t t).base := Scheme.Hom.isOpenMap (pullback.snd t t)
  exact (hV.preimage h1).inter_of_isOpen_left (hV.preimage h2) ((pullback.fst t t) ⁻¹ᵁ V).2

theorem isReduced_pullback (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t] : IsReduced (pullback t t)
  :=
  AlgebraicGeometry.isReduced_of_smooth_of_field (pullback.fst t t ≫ t)

variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)}

omit [Field k] in
theorem isSeparated_of_isSeparated_over [CommRing k] (f : A ⟶ Spec (CommRingCat.of k)) [IsSeparated
  f] :
    A.IsSeparated := by
  constructor
  rw [← terminal.comp_from f]
  infer_instance
omit [Field k] in
theorem mem_opens_of_base {X : Scheme.{u}} (U : X.Opens) (y : ↑U) : U.ι.base y ∈ U := by
  have h : U.ι.base y ∈ Set.range U.ι.base := ⟨y, rfl⟩
  rwa [Scheme.Opens.range_ι] at h

theorem main (G : RelativeGroupLaw k f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (V : T.Opens) (hV : Dense (V : Set T))
    (v : SchemeHomOver (V.ι ≫ t) f) :
    ∃ (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f),
      (∀ p : ↑(pullback t t), (pullback.fst t t).base p ∈ V → (pullback.snd t t).base p ∈ V → p ∈
        W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc,
              Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc,
            Category.assoc]⟩) ∧
      (∀ (W' : (pullback t t).Opens) (d' : SchemeHomOver (W'.ι ≫ pullback.fst t t ≫ t) f)
        (W₀ : (pullback t t).Opens) (h₀ : W₀ ≤ W ⊓ W'),
        ((W' : Set ↑(pullback t t)) ⊆ closure (W₀ : Set ↑(pullback t t))) →
        (pullback t t).homOfLE (h₀.trans inf_le_left) ≫ d.1 =
          (pullback t t).homOfLE (h₀.trans inf_le_right) ≫ d'.1 →
        W' ≤ W ∧ ∀ (S : Scheme.{u}) (a' : S ⟶ ↑W') (a : S ⟶ ↑W), a' ≫ W'.ι = a ≫ W.ι →
          a' ≫ d'.1 = a ≫ d.1) := by
  have : IsReduced (pullback t t) := isReduced_pullback t
  have : A.IsSeparated := isSeparated_of_isSeparated_over f
  let : (pullback t t).Over (Spec (CommRingCat.of k)) := ⟨pullback.fst t t ≫ t⟩
  let : A.Over (Spec (CommRingCat.of k)) := ⟨f⟩
  have hDd : Dense ((prodOpen t V : (pullback t t).Opens) : Set ↑(pullback t t)) := dense_prodOpen
    t V hV
  let pΦ : (pullback t t).PartialMap A := ⟨prodOpen t V, hDd, (diffMap G t V v).1⟩
  have hpΦ : pΦ.IsOver (pullback.fst t t ≫ t) f := by
    rw [Scheme.PartialMap.isOver_iff, Scheme.PartialMap.compHom_hom]
    exact (diffMap G t V v).2
  let u := pΦ.toRationalMap
  have hu : u.IsOver (pullback.fst t t ≫ t) f := ⟨⟨pΦ, hpΦ, rfl⟩⟩
  let dW := u.toPartialMap
  have hdWover : dW.IsOver (pullback.fst t t ≫ t) f :=
    Scheme.PartialMap.isOver_toRationalMap_iff_of_isSeparated.mp
      (by rw [Scheme.RationalMap.toRationalMap_toPartialMap]; exact hu)
  have hdW : dW.hom ≫ f = dW.domain.ι ≫ pullback.fst t t ≫ t := by
    have h := Scheme.PartialMap.isOver_iff.mp hdWover
    rwa [Scheme.PartialMap.compHom_hom] at h
  have hDW : prodOpen t V ≤ u.domain := pΦ.le_domain_toRationalMap
  have hres : (pullback t t).homOfLE hDW ≫ dW.hom = (diffMap G t V v).1 := by
    have h := Scheme.PartialMap.toPartialMap_toRationalMap_restrict pΦ
    erw [Scheme.PartialMap.restrict_hom] at h
    exact h
  refine ⟨u.domain, ⟨dW.hom, hdW⟩, ?_, ?_, ?_⟩
  · intro p h1 h2
    exact hDW (show p ∈ prodOpen t V from ⟨h1, h2⟩)
  · intro S a b c hb hc
    have hrange : Set.range (a ≫ u.domain.ι).base ⊆ Set.range (prodOpen t V).ι.base := by
      rintro _ ⟨s, rfl⟩
      rw [Scheme.Opens.range_ι]
      change (a ≫ u.domain.ι).base s ∈ prodOpen t V
      rw [mem_prodOpen_iff]
      constructor
      · have e : (pullback.fst t t).base (u.domain.ι.base (a.base s)) = V.ι.base (b.base s) := by
          have e0 := congrArg (fun k => k.base s) hb
          simpa using e0
        change (pullback.fst t t).base (u.domain.ι.base (a.base s)) ∈ V
        rw [e]; exact mem_opens_of_base V _
      · have e : (pullback.snd t t).base (u.domain.ι.base (a.base s)) = V.ι.base (c.base s) := by
          have e0 := congrArg (fun k => k.base s) hc
          simpa using e0
        change (pullback.snd t t).base (u.domain.ι.base (a.base s)) ∈ V
        rw [e]; exact mem_opens_of_base V _
    let a' := IsOpenImmersion.lift (prodOpen t V).ι (a ≫ u.domain.ι) hrange
    have ha' : a' ≫ (prodOpen t V).ι = a ≫ u.domain.ι := IsOpenImmersion.lift_fac _ _ _
    have haa : a' ≫ (pullback t t).homOfLE hDW = a := by
      rw [← cancel_mono u.domain.ι, Category.assoc, Scheme.homOfLE_ι, ha']
    refine recovery_core G t V v _ _ _ _ a' b c ?_ ?_ rfl rfl ?_ ?_
    · rw [← Category.assoc a', ha', Category.assoc]
    · change a ≫ dW.hom = a' ≫ (diffMap G t V v).1
      calc
        a ≫ dW.hom = (a' ≫ (pullback t t).homOfLE hDW) ≫ dW.hom :=
          congrArg (fun z : S ⟶ ↑u.domain => z ≫ dW.hom) haa.symm
        _ = a' ≫ ((pullback t t).homOfLE hDW ≫ dW.hom) := Category.assoc _ _ _
        _ = a' ≫ (diffMap G t V v).1 :=
          congrArg (fun z : ↑(prodOpen t V) ⟶ A => a' ≫ z) hres
    · rw [← cancel_mono V.ι, Category.assoc, bD_ι, ← Category.assoc, ha', Category.assoc]
      exact hb
    · rw [← cancel_mono V.ι, Category.assoc, cD_ι, ← Category.assoc, ha', Category.assoc]
      exact hc
  · intro W' d' W₀ h₀ hcl hagree
    have hdense' : ((u.domain ⊓ W' : (pullback t t).Opens) : Set ↑(pullback t t)) ⊆ closure (W₀ :
      Set _) :=
      fun p hp => hcl hp.2
    obtain ⟨g, hg₁, hg₂⟩ := exists_glue_of_eq_on_dense
      (pullback.fst t t ≫ t) f u.domain W' dW.hom d'.1 hdW d'.2 W₀ h₀ hdense' hagree
    have hDsup : prodOpen t V ≤ u.domain ⊔ W' := hDW.trans le_sup_left
    let q : (pullback t t).PartialMap A := ⟨u.domain ⊔ W', hDd.mono (fun p hp => hDsup hp), g⟩
    have hq : q.toRationalMap = u := by
      rw [show u = pΦ.toRationalMap from rfl, Scheme.PartialMap.toRationalMap_eq_iff]
      refine ⟨prodOpen t V, hDd, hDsup, le_rfl, ?_⟩
      rw [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.restrict_hom]
      change (pullback t t).homOfLE hDsup ≫ g = (pullback t t).homOfLE le_rfl ≫ (diffMap G t V v).1
      rw [← hres, ← hg₁]
      simp only [← Category.assoc, Scheme.homOfLE_homOfLE]
    have hle : u.domain ⊔ W' ≤ u.domain := by
      have h := q.le_domain_toRationalMap
      rwa [hq] at h
    refine ⟨le_sup_right.trans hle, ?_⟩
    intro S a' a haa'
    have e : a' ≫ (pullback t t).homOfLE (le_sup_right : W' ≤ u.domain ⊔ W') =
        a ≫ (pullback t t).homOfLE (le_sup_left : u.domain ≤ u.domain ⊔ W') := by
      rw [← cancel_mono (u.domain ⊔ W').ι, Category.assoc, Scheme.homOfLE_ι, Category.assoc,
        Scheme.homOfLE_ι]
      exact haa'
    change a' ≫ d'.1 = a ≫ dW.hom
    rw [← hg₂, ← hg₁, ← Category.assoc, e, Category.assoc]

end Main2

end GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DOM

end

end RelativeGroupLaw_exists_isGreatest_opens_difference_extension_of_dense
end AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs

namespace GoodReductionJacobian

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
universe u

open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs in
open RelativeGroupLaw_exists_isGreatest_opens_difference_extension_of_dense in
open GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DOM in
theorem RelativeGroupLaw.exists_isGreatest_opens_difference_extension_of_dense
    (k : Type u) [Field k]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (V : T.Opens) (hV : Dense (V : Set T))
    (v : SchemeHomOver (V.ι ≫ t) f) :
    ∃ (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f),
      (∀ p : ↑(pullback t t), (pullback.fst t t).base p ∈ V → (pullback.snd t t).base p ∈ V → p ∈
        W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc,
              Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc,
            Category.assoc]⟩) ∧
      (∀ (W' : (pullback t t).Opens) (d' : SchemeHomOver (W'.ι ≫ pullback.fst t t ≫ t) f)
        (W₀ : (pullback t t).Opens) (h₀ : W₀ ≤ W ⊓ W'),
        ((W' : Set ↑(pullback t t)) ⊆ closure (W₀ : Set ↑(pullback t t))) →
        (pullback t t).homOfLE (h₀.trans inf_le_left) ≫ d.1 =
          (pullback t t).homOfLE (h₀.trans inf_le_right) ≫ d'.1 →
        W' ≤ W ∧ ∀ (S : Scheme.{u}) (a' : S ⟶ ↑W') (a : S ⟶ ↑W), a' ≫ W'.ι = a ≫ W.ι →
          a' ≫ d'.1 = a ≫ d.1) :=
  main G t V hV v

end GoodReductionJacobian
end ProofImplementation

end Src_DotTwoNeronPort066

section Src_DotTwoNeronPort136

universe u v w

open TensorProduct PrimeSpectrum

noncomputable section

namespace FaithfullyFlatFinitePresentation

open FaithfullyFlatFiniteType

section EndGame

variable {A' A B' : Type*} [CommRing A'] [CommRing A] [CommRing B'] [Algebra A' A] [Algebra A' B']

lemma ker_includeRight_le_map (h : Function.Surjective (algebraMap A' A)) :
    RingHom.ker (Algebra.TensorProduct.includeRight : B' →ₐ[A'] A ⊗[A'] B').toRingHom ≤
      (RingHom.ker (algebraMap A' A)).map (algebraMap A' B') := by
  intro b hb
  rw [RingHom.mem_ker] at hb
  change (1 : A) ⊗ₜ[A'] b = 0 at hb
  let g : A' →ₗ[A'] A := Algebra.linearMap A' A
  have hex := rTensor_exact B' (LinearMap.exact_subtype_ker_map g) h
  have h1 : (LinearMap.rTensor B' g) ((1 : A') ⊗ₜ b) = 0 := by
    rw [LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one]
    exact hb
  obtain ⟨y, hy⟩ := (hex ((1 : A') ⊗ₜ b)).mp h1
  have hlid : b = TensorProduct.lid A' B' ((LinearMap.rTensor B' (LinearMap.ker g).subtype) y) := by
    rw [hy, TensorProduct.lid_tmul, one_smul]
  rw [hlid]
  clear hlid hy h1 hb
  induction y using TensorProduct.inductionOn with
  | tmul q b' =>
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Submodule.subtype_apply, Algebra.smul_def]
    refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
    exact q.2
  | add x y hx hy => rw [map_add, map_add]; exact Ideal.add_mem _ hx hy

lemma exists_fg_le_of_le_map {S : Type*} [CommRing S] (φ : A' →+* S) (I : Ideal A') (N : Ideal S)
    (hN : N.FG) (h : N ≤ I.map φ) : ∃ I₀ : Ideal A', I₀ ≤ I ∧ I₀.FG ∧ N ≤ I₀.map φ := by
  classical
  obtain ⟨s, rfl⟩ := hN
  have key : ∀ x ∈ s, ∃ U : Finset A', (↑U : Set A') ⊆ I ∧
      x ∈ (Ideal.span (↑U : Set A')).map φ := by
    intro x hx
    have hx' : x ∈ Submodule.span S (φ '' (I : Set A')) := h (Ideal.subset_span hx)
    obtain ⟨T, hT, hxT⟩ := Submodule.mem_span_finite_of_mem_span hx'
    obtain ⟨U, hU, rfl⟩ := Finset.subset_set_image_iff.mp hT
    refine ⟨U, hU, ?_⟩
    rw [Ideal.map_span, ← Finset.coe_image]
    exact hxT
  choose U hUI hxU using key
  refine ⟨Ideal.span (↑(s.attach.biUnion fun x ↦ U x.1 x.2) : Set A'), ?_, ⟨_, rfl⟩, ?_⟩
  · refine Ideal.span_le.mpr fun a ha ↦ ?_
    simp only [Finset.coe_biUnion, Finset.mem_coe, Finset.mem_attach,
      Set.iUnion_true, Set.mem_iUnion] at ha
    obtain ⟨x, hx⟩ := ha
    exact hUI x.1 x.2 hx
  · refine Ideal.span_le.mpr fun x hx ↦ ?_
    refine Ideal.map_mono ?_ (hxU x hx)
    refine Ideal.span_mono fun a ha ↦ ?_
    simp only [Finset.coe_biUnion, Finset.mem_coe, Finset.mem_attach,
      Set.iUnion_true, Set.mem_iUnion]
    exact ⟨⟨x, hx⟩, ha⟩

variable (A B') in

def θ (J : Ideal A') (hJ : J ≤ RingHom.ker (algebraMap A' A)) :
    (A' ⧸ J) ⊗[A'] B' →ₐ[A'] A ⊗[A'] B' :=
  Algebra.TensorProduct.map
    (Ideal.Quotient.liftₐ J (Algebra.ofId A' A) fun a ha ↦ hJ (x := a) ha) (AlgHom.id A' B')

lemma θ_tmul (J : Ideal A') (hJ : J ≤ RingHom.ker (algebraMap A' A)) (a : A') (b : B') :
    θ A B' J hJ (Ideal.Quotient.mk J a ⊗ₜ b) = algebraMap A' A a ⊗ₜ b := by
  rw [θ, Algebra.TensorProduct.map_tmul]
  rfl

lemma θ_includeRight (J : Ideal A') (hJ : J ≤ RingHom.ker (algebraMap A' A)) (b : B') :
    θ A B' J hJ (Algebra.TensorProduct.includeRight b) = (1 : A) ⊗ₜ b := by
  rw [Algebra.TensorProduct.includeRight_apply, ← map_one (Ideal.Quotient.mk J), θ_tmul, map_one]

lemma θ_injective (J : Ideal A')
    (hJ : J ≤ RingHom.ker (algebraMap A' A))
    (hker : RingHom.ker (Algebra.TensorProduct.includeRight : B' →ₐ[A'] A ⊗[A'] B').toRingHom ≤
      J.map (algebraMap A' B')) :
    Function.Injective (θ A B' J hJ) := by
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨b, rfl⟩ := Algebra.TensorProduct.includeRight_surjective
    (S := A' ⧸ J) B' Ideal.Quotient.mk_surjective x
  rw [RingHom.mem_ker] at hx
  change θ A B' J hJ (Algebra.TensorProduct.includeRight b) = 0 at hx
  rw [θ_includeRight] at hx
  have hb : b ∈ J.map (algebraMap A' B') := hker (by
    rw [RingHom.mem_ker]; exact hx)
  have : J.map (algebraMap A' B') ≤
      RingHom.ker (Algebra.TensorProduct.includeRight : B' →ₐ[A'] (A' ⧸ J) ⊗[A'] B').toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change (1 : A' ⧸ J) ⊗ₜ[A'] (algebraMap A' B' a) = 0
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr ha, TensorProduct.zero_tmul]
  exact this hb

lemma θ_smul_eq_zero (J : Ideal A') (hJ : J ≤ RingHom.ker (algebraMap A' A)) (a : A')
    (ha : algebraMap A' A a = 0) (x : (A' ⧸ J) ⊗[A'] B') :
    θ A B' J hJ (Ideal.Quotient.mk J a • x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul c b =>
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [TensorProduct.smul_tmul', smul_eq_mul, ← map_mul, θ_tmul, map_mul, ha, zero_mul,
      TensorProduct.zero_tmul]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, add_zero]

theorem ker_fg_of_faithfullyFlat_baseChange (h : Function.Surjective (algebraMap A' A))
    [Module.Flat A' B'] [Algebra.FinitePresentation A' B']
    [Module.FaithfullyFlat A (A ⊗[A'] B')] [Algebra.FinitePresentation A' (A ⊗[A'] B')] :
    (RingHom.ker (algebraMap A' A)).FG := by
  classical
  set Q := RingHom.ker (algebraMap A' A) with hQdef
  have hkfg : (RingHom.ker
      (Algebra.TensorProduct.includeRight : B' →ₐ[A'] A ⊗[A'] B').toRingHom).FG :=
    Algebra.FinitePresentation.ker_fG_of_surjective
      _ (Algebra.TensorProduct.includeRight_surjective B' h)
  obtain ⟨J₁, hJ₁Q, hJ₁fg, hkerJ₁⟩ :=
    exists_fg_le_of_le_map (algebraMap A' B') Q _ hkfg (ker_includeRight_le_map h)
  obtain ⟨𝔞, h𝔞⟩ :=
    PrimeSpectrum.exists_ideal_range_comap_of_flat_of_finitePresentation (A₀ := A') (B₀ := B')
  have hland : ∀ 𝔭 : PrimeSpectrum A, comap (algebraMap A' A) 𝔭 ∈
      Set.range (comap (algebraMap A' B')) := by
    intro 𝔭
    obtain ⟨𝔔, h𝔔⟩ := comap_surjective_of_faithfullyFlat (A := A) (B := A ⊗[A'] B') 𝔭
    refine ⟨comap (Algebra.TensorProduct.includeRight : B' →ₐ[A'] A ⊗[A'] B').toRingHom 𝔔, ?_⟩
    apply PrimeSpectrum.ext
    rw [← h𝔔]
    simp only [comap_asIdeal, Ideal.comap_comap]
    congr 1
    ext b
    change (1 : A) ⊗ₜ[A'] (algebraMap A' B' b) = algebraMap A' A b ⊗ₜ[A'] (1 : B')
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
  have h𝔞A : 𝔞.map (algebraMap A' A) = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
    have hmem := hland ⟨𝔪, h𝔪.isPrime⟩
    rw [h𝔞] at hmem
    exact hmem (Ideal.map_le_iff_le_comap.mp hle)
  obtain ⟨a₀, ha₀𝔞, ha₀⟩ : ∃ a₀ ∈ 𝔞, algebraMap A' A a₀ = 1 :=
    (Ideal.mem_map_iff_of_surjective _ h).mp (h𝔞A ▸ Submodule.mem_top)
  set y := a₀ - 1 with hydef
  have hyQ : y ∈ Q := by rw [hQdef, RingHom.mem_ker, hydef, map_sub, ha₀, map_one, sub_self]
  set J : Ideal A' := J₁ ⊔ Ideal.span {y}
  have hJQ : J ≤ Q := sup_le hJ₁Q ((Ideal.span_singleton_le_iff_mem _).mpr hyQ)
  have hJfg : J.FG := Submodule.FG.sup hJ₁fg (Submodule.fg_span_singleton y)
  have : Module.FaithfullyFlat (A' ⧸ J) ((A' ⧸ J) ⊗[A'] B') := by
    refine Module.Flat.faithfullyFlat_baseChange_of_map_eq_top
      𝔞 (fun p hp ↦ (h𝔞 p).mpr hp) (A' ⧸ J) ?_
    rw [Ideal.eq_top_iff_one]
    have : Ideal.Quotient.mk J a₀ = 1 := by
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk J), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact le_sup_right (b := Ideal.span {y}) (Ideal.mem_span_singleton_self _)
    rw [← this]
    exact Ideal.mem_map_of_mem _ ha₀𝔞
  have hθ : Function.Injective (θ A B' J hJQ) :=
    θ_injective J hJQ (hkerJ₁.trans (Ideal.map_mono le_sup_left))
  let πJ : (A' ⧸ J) →ₐ[A'] A := Ideal.Quotient.liftₐ J (Algebra.ofId A' A) fun a ha ↦ hJQ ha
  let QJ : Ideal (A' ⧸ J) := RingHom.ker πJ.toRingHom
  have hQJ : Subsingleton (QJ ⊗[A' ⧸ J] ((A' ⧸ J) ⊗[A'] B')) := by
    refine ⟨fun z₁ z₂ ↦ ?_⟩
    have hinj : Function.Injective
        (LinearMap.rTensor ((A' ⧸ J) ⊗[A'] B') (Submodule.subtype QJ)) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
    have hzero : ∀ z : QJ ⊗[A' ⧸ J] ((A' ⧸ J) ⊗[A'] B'),
        (TensorProduct.lid _ _ (LinearMap.rTensor _ (Submodule.subtype QJ) z)) = 0 := by
      intro z
      apply hθ
      rw [map_zero (θ A B' J hJQ)]
      induction z using TensorProduct.inductionOn with
      | tmul q x =>
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (q : A' ⧸ J)
        have ha0 : algebraMap A' A a = 0 := by
          have := q.2
          rw [RingHom.mem_ker] at this
          rw [← ha] at this
          exact this
        rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, TensorProduct.lid_tmul, ← ha]
        exact θ_smul_eq_zero J hJQ a ha0 x
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_zero]
    apply hinj
    apply (TensorProduct.lid _ _).injective
    rw [hzero, hzero]
  have := hQJ
  have hQJ0 : Subsingleton QJ :=
    Module.FaithfullyFlat.rTensor_reflects_triviality (A' ⧸ J) ((A' ⧸ J) ⊗[A'] B') QJ
  have hQJ : Q ≤ J := by
    intro q hq
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hmem : Ideal.Quotient.mk J q ∈ QJ := by
      rw [RingHom.mem_ker]
      rw [hQdef, RingHom.mem_ker] at hq
      exact hq
    have := hQJ0.elim ⟨_, hmem⟩ ⟨0, QJ.zero_mem⟩
    exact congrArg Subtype.val this
  rw [le_antisymm hQJ hJQ] at *
  exact hJfg

end EndGame

section Assembly

theorem ker_fg_of_descent (P : Type*) (A : Type*) (B : Type*) [CommRing P] [CommRing A] [CommRing B]
    [Algebra P A] [Algebra A B] [Algebra P B] [IsScalarTower P A B]
    (hπ : Function.Surjective (algebraMap P A))
    [Module.FaithfullyFlat A B] [Algebra.FinitePresentation P B]
    (A₁ : Type*) [CommRing A₁] [Algebra A₁ A] (B₁ : Type*) [CommRing B₁] [Algebra A₁ B₁]
    [Module.Flat A₁ B₁] [Algebra.FinitePresentation A₁ B₁]
    (e : A ⊗[A₁] B₁ ≃ₐ[A] B)
    (R₁ : Type*) [CommRing R₁] [Algebra R₁ P] [Algebra R₁ A₁] [IsNoetherianRing R₁]
    (hρ : Function.Surjective (algebraMap R₁ A₁))
    (hcompat : ∀ r : R₁, algebraMap A₁ A (algebraMap R₁ A₁ r) =
      algebraMap P A (algebraMap R₁ P r)) :
    (RingHom.ker (algebraMap P A)).FG := by
  classical
  have hK₁ : (RingHom.ker (algebraMap R₁ A₁)).FG := IsNoetherian.noetherian _
  let I₁ : Ideal P := (RingHom.ker (algebraMap R₁ A₁)).map (algebraMap R₁ P)
  have hI₁fg : I₁.FG := hK₁.map _
  have hI₁ : I₁ ≤ RingHom.ker (algebraMap P A) := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [RingHom.mem_ker] at hr
    rw [Ideal.mem_comap, RingHom.mem_ker, ← hcompat, hr, map_zero]
  let A' := P ⧸ I₁
  have hkerσ : RingHom.ker (algebraMap R₁ A₁) ≤
      RingHom.ker ((Ideal.Quotient.mk I₁).comp (algebraMap R₁ P)) := by
    intro r hr
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ hr
  let σ : A₁ →+* A' := ((algebraMap R₁ A₁).liftOfSurjective hρ) ⟨_, hkerσ⟩
  have hσ : ∀ r : R₁, σ (algebraMap R₁ A₁ r) = Ideal.Quotient.mk I₁ (algebraMap R₁ P r) := fun r ↦
    RingHom.liftOfSurjective_comp_apply (algebraMap R₁ A₁) hρ ⟨_, hkerσ⟩ r
  let algA₁A' : Algebra A₁ A' := σ.toAlgebra
  let τ : A' →ₐ[P] A := Ideal.Quotient.liftₐ I₁ (Algebra.ofId P A) fun a ha ↦ hI₁ ha
  let algA'A : Algebra A' A := τ.toRingHom.toAlgebra
  have : IsScalarTower P A' A := IsScalarTower.of_algebraMap_eq fun p ↦ (τ.commutes p).symm
  have hτ : Function.Surjective (algebraMap A' A) := fun a ↦ by
    obtain ⟨p, rfl⟩ := hπ a
    exact ⟨Ideal.Quotient.mk I₁ p, τ.commutes p⟩
  have : IsScalarTower A₁ A' A := IsScalarTower.of_algebraMap_eq fun x ↦ by
    obtain ⟨r, rfl⟩ := hρ x
    change algebraMap A₁ A (algebraMap R₁ A₁ r) = τ (σ (algebraMap R₁ A₁ r))
    rw [hσ, hcompat]
    exact (τ.commutes (algebraMap R₁ P r)).symm
  let algA'B : Algebra A' B := ((algebraMap A B).comp (algebraMap A' A)).toAlgebra
  have : IsScalarTower A' A B := IsScalarTower.of_algebraMap_eq fun r ↦
    show algebraMap A' B r = algebraMap A B (algebraMap A' A r) from rfl
  have : IsScalarTower P A' B := IsScalarTower.of_algebraMap_eq fun p ↦ by
    change algebraMap P B p = algebraMap A B (algebraMap A' A (algebraMap P A' p))
    rw [← IsScalarTower.algebraMap_apply P A' A, ← IsScalarTower.algebraMap_apply P A B]
  have : Algebra.FinitePresentation A' B :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation P A' B
  let Ξ : A ⊗[A'] (A' ⊗[A₁] B₁) ≃ₐ[A] B :=
    (Algebra.TensorProduct.cancelBaseChange A₁ A' A A B₁).trans e
  have : Module.FaithfullyFlat A (A ⊗[A'] (A' ⊗[A₁] B₁)) :=
    Module.FaithfullyFlat.of_linearEquiv (R := A) (M := B) Ξ.toLinearEquiv
  let Ξ' : B ≃ₐ[A'] A ⊗[A'] (A' ⊗[A₁] B₁) := (Ξ.restrictScalars A').symm
  have : Algebra.FinitePresentation A' (A ⊗[A'] (A' ⊗[A₁] B₁)) :=
    Algebra.FinitePresentation.equiv (R := A') (A := B) (B := A ⊗[A'] (A' ⊗[A₁] B₁)) Ξ'
  have hQ : (RingHom.ker (algebraMap A' A)).FG :=
    ker_fg_of_faithfullyFlat_baseChange (A' := A') (A := A) (B' := A' ⊗[A₁] B₁) hτ
  have hker : RingHom.ker (algebraMap P A) =
      (RingHom.ker (algebraMap A' A)).comap (Ideal.Quotient.mk I₁) := by
    rw [RingHom.comap_ker, IsScalarTower.algebraMap_eq P A' A]; rfl
  rw [hker]
  refine Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective
    (f := Ideal.Quotient.mk I₁) ?_ ?_ Ideal.Quotient.mk_surjective
  · rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  · rw [inf_eq_right.mpr (Ideal.ker_le_comap _)]
    rwa [Ideal.mk_ker]

theorem ker_fg_of_model (P : Type*) (A : Type*) (B : Type*) [CommRing P] [CommRing A] [CommRing B]
    [Algebra P A] [Algebra A B] [Algebra P B] [IsScalarTower P A B]
    (hπ : Function.Surjective (algebraMap P A))
    [Module.FaithfullyFlat A B] [Algebra.FinitePresentation P B]
    (R₀ : Type*) [CommRing R₀] [Algebra R₀ P] [Algebra R₀ A]
    [IsScalarTower R₀ P A] [IsNoetherianRing R₀]
    (Bq : Type*) [CommRing Bq] [Algebra R₀ Bq] [Algebra.FinitePresentation R₀ Bq]
    (Φ : A ⊗[R₀] Bq ≃ₐ[A] B) :
    (RingHom.ker (algebraMap P A)).FG := by
  classical
  have : Module.Flat A (A ⊗[R₀] Bq) := Module.Flat.of_linearEquiv Φ.toLinearEquiv
  obtain ⟨A₁, hA₁fg, -, hA₁flat⟩ :=
    Module.Flat.exists_fg_subalgebra_flat_tensorProduct (R₀ := R₀) (R := A) (B₀ := Bq) ∅
  have := hA₁flat
  obtain ⟨s₁, hs₁⟩ := hA₁fg
  have hπ2 : ∀ a : A, ∃ p : P, algebraMap P A p = a := hπ
  choose ℓ hℓ using hπ2
  let R₁ : Subalgebra R₀ P := Algebra.adjoin R₀ (↑(s₁.image ℓ) : Set P)
  let πR₀ : P →ₐ[R₀] A := IsScalarTower.toAlgHom R₀ P A
  have hrange : (πR₀.comp R₁.val).range = A₁ := by
    rw [AlgHom.range_comp, Subalgebra.range_val, AlgHom.map_adjoin,
      ← hs₁, Finset.coe_image, ← Set.image_comp]
    congr 1
    have hright : πR₀ ∘ ℓ = id := funext hℓ
    rw [hright, Set.image_id]
  let ρ : R₁ →ₐ[R₀] A₁ := (πR₀.comp R₁.val).codRestrict A₁ fun r ↦ hrange.le ⟨r, rfl⟩
  have hρ : Function.Surjective ρ := by
    rintro ⟨a, ha⟩
    obtain ⟨r, hr⟩ := hrange.ge ha
    exact ⟨r, Subtype.ext hr⟩
  let algR₁A₁ : Algebra R₁ A₁ := ρ.toRingHom.toAlgebra
  have : Algebra.FiniteType R₀ R₁ := ⟨(Subalgebra.fg_top R₁).mpr (Subalgebra.fg_adjoin_finset _)⟩
  have : IsNoetherianRing R₁ := Algebra.FiniteType.isNoetherianRing R₀ R₁
  exact ker_fg_of_descent P A B hπ A₁ (A₁ ⊗[R₀] Bq)
    ((Algebra.TensorProduct.cancelBaseChange R₀ A₁ A A Bq).trans Φ) R₁ hρ fun r ↦
      show algebraMap A₁ A (algebraMap R₁ A₁ r) = algebraMap P A (algebraMap R₁ P r) from rfl

theorem ker_fg_of_lifts (P : Type*) (A : Type*) (B : Type*) [CommRing P] [CommRing A] [CommRing B]
    [Algebra P A] [Algebra A B] [Algebra P B] [IsScalarTower P A B]
    (hπ : Function.Surjective (algebraMap P A))
    [Module.FaithfullyFlat A B] [Algebra.FinitePresentation P B]
    (R₀ : Type*) [CommRing R₀] [Algebra R₀ P] [Algebra R₀ A]
    [IsScalarTower R₀ P A] [IsNoetherianRing R₀]
    {k : ℕ} (ψ : MvPolynomial (Fin k) A →ₐ[A] B) (hψ : Function.Surjective ψ)
    (tk : Finset (MvPolynomial (Fin k) A))
    (htk : Ideal.span (↑tk : Set (MvPolynomial (Fin k) A)) = RingHom.ker ψ)
    (g₀ : tk → MvPolynomial (Fin k) R₀) (hg₀ : ∀ g, MvPolynomial.map (algebraMap R₀ A) (g₀ g) = g) :
    (RingHom.ker (algebraMap P A)).FG := by
  classical
  let J₀ : Ideal (MvPolynomial (Fin k) R₀) := Ideal.span (Set.range g₀)
  have hJ : J₀.map (MvPolynomial.map (algebraMap R₀ A)) = RingHom.ker ψ := by
    rw [← htk]; exact map_span_range_lift tk g₀ hg₀
  have : Algebra.FinitePresentation R₀ (MvPolynomial (Fin k) R₀ ⧸ J₀) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range g₀))
  exact ker_fg_of_model P A B hπ R₀ (MvPolynomial (Fin k) R₀ ⧸ J₀) (modelEquiv J₀ ψ hψ hJ)

theorem ker_fg_of_surjective (P : Type*) (A : Type*) (B : Type*)
    [CommRing P] [CommRing A] [CommRing B]
    [Algebra P A] [Algebra A B] [Algebra P B] [IsScalarTower P A B]
    (hπ : Function.Surjective (algebraMap P A))
    [Module.FaithfullyFlat A B] [Algebra.FinitePresentation A B] [Algebra.FinitePresentation P B] :
    (RingHom.ker (algebraMap P A)).FG := by
  classical
  obtain ⟨k, ψ, hψ, hkerψ⟩ := (‹Algebra.FinitePresentation A B›).out
  obtain ⟨tk, htk⟩ := hkerψ
  have htk' : Ideal.span (↑tk : Set (MvPolynomial (Fin k) A)) = RingHom.ker ψ := htk
  choose gl hgl using fun g : tk ↦
    MvPolynomial.map_surjective (algebraMap P A) hπ (g : MvPolynomial (Fin k) A)
  let c : Finset P := Finset.univ.biUnion fun g : tk => (gl g).coeffs
  let R₀ : Subalgebra ℤ P := Algebra.adjoin ℤ (↑c : Set P)
  have : Algebra.FiniteType ℤ R₀ := ⟨(Subalgebra.fg_top R₀).mpr (Subalgebra.fg_adjoin_finset c)⟩
  have : IsNoetherianRing R₀ := Algebra.FiniteType.isNoetherianRing ℤ R₀
  have hcoef : ∀ g : tk, ((gl g).coeffs : Set P) ⊆ Set.range (algebraMap R₀ P) := by
    intro g a ha
    refine ⟨⟨a, Algebra.subset_adjoin ?_⟩, rfl⟩
    simp only [c, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Finset.mem_coe]
    exact ⟨g, ha⟩
  choose g₀ hg₀ using fun g : tk =>
    (MvPolynomial.mem_range_map_iff_coeffs_subset).mpr (hcoef g)
  have hg₀A : ∀ g : tk, MvPolynomial.map (algebraMap R₀ A) (g₀ g) = g := fun g ↦ by
    rw [IsScalarTower.algebraMap_eq R₀ P A, ← MvPolynomial.map_map, hg₀, hgl]
  exact ker_fg_of_lifts P A B hπ R₀ ψ hψ tk htk' g₀ hg₀A

theorem main (R : Type u) (A : Type v) (B : Type w) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Module.FaithfullyFlat A B] [Algebra.FinitePresentation A B] [Algebra.FinitePresentation R B] :
    Algebra.FinitePresentation R A := by
  classical
  have hft : Algebra.FiniteType R A :=
    Algebra.FiniteType.of_faithfullyFlat_of_finitePresentation R A B
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hft
  let algPA : Algebra (MvPolynomial (Fin n) R) A := π.toRingHom.toAlgebra
  have : IsScalarTower R (MvPolynomial (Fin n) R) A :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (π.commutes r).symm
  let algPB : Algebra (MvPolynomial (Fin n) R) B := ((algebraMap A B).comp π.toRingHom).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin n) R) A B := IsScalarTower.of_algebraMap_eq fun p ↦
    show algebraMap (MvPolynomial (Fin n) R) B p =
      algebraMap A B (algebraMap (MvPolynomial (Fin n) R) A p) from rfl
  have : IsScalarTower R (MvPolynomial (Fin n) R) B := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R B r = algebraMap A B (π (algebraMap R (MvPolynomial (Fin n) R) r))
    rw [π.commutes, ← IsScalarTower.algebraMap_apply]
  have : Algebra.FinitePresentation (MvPolynomial (Fin n) R) B :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R (MvPolynomial (Fin n) R) B
  have hπ' : Function.Surjective (Algebra.ofId (MvPolynomial (Fin n) R) A) := hπ
  have hI : (RingHom.ker (Algebra.ofId (MvPolynomial (Fin n) R) A)).FG :=
    ker_fg_of_surjective (MvPolynomial (Fin n) R) A B hπ
  have : Algebra.FinitePresentation (MvPolynomial (Fin n) R)
      (MvPolynomial (Fin n) R ⧸ RingHom.ker (Algebra.ofId (MvPolynomial (Fin n) R) A)) :=
    Algebra.FinitePresentation.quotient hI
  have : Algebra.FinitePresentation (MvPolynomial (Fin n) R) A :=
    Algebra.FinitePresentation.equiv (Ideal.quotientKerAlgEquivOfSurjective hπ')
  exact Algebra.FinitePresentation.trans (R := R) (A := MvPolynomial (Fin n) R) (B := A)

end Assembly

end FaithfullyFlatFinitePresentation

end

theorem Algebra.FinitePresentation.of_faithfullyFlat_of_finitePresentation
    (R : Type u) (A : Type v) (B : Type w) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Module.FaithfullyFlat A B] [Algebra.FinitePresentation A B] [Algebra.FinitePresentation R B] :
    Algebra.FinitePresentation R A :=
  FaithfullyFlatFinitePresentation.main R A B

end Src_DotTwoNeronPort136
