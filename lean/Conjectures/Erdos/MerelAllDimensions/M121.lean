import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M101
import Conjectures.Erdos.MerelAllDimensions.M120

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Shimura.GaloisOrbit.Families.VanishingFunction
section
open IntermediateField LaurentSeries MvPolynomial Module Ramification Size
open Set (range mem_range_self)
open scoped Finset UpperHalfPlane
variable {d e N L r s : ℕ} {σ : GrowthScale} {b : Fin d → ℕ}
namespace AffineBranch
variable {t : Fin d → ℂ} {E : IntermediateField (adjoin ℚ (range t)) ℂ} {φ : E →+* ℂ⸨X⸩} {f : E}
theorem exists_linearIndependent_isIntegralOfGrowth (independent : AlgebraicIndependent ℚ t) {u : E}
    {D g : ℕ} (degree : (minpoly (adjoin ℚ (range t)) u).natDegree = N)
    (growth : ∀ j ≤ N, IsIntegralOfGrowth g D t ((u : ℂ) ^ j)) : ∃ b : (Fin d → Fin D) × Fin N → E,
      LinearIndependent ℤ b ∧ ∀ i, IsIntegralOfGrowth g ((d + 1) * D) t (b i : ℂ) := by
  let x (i) : adjoin ℚ (range t) := ⟨t i, subset_adjoin _ _ (mem_range_self i)⟩
  let monomial (μ : Fin d → Fin D) : adjoin ℚ (range t) := ∏ i, x i ^ (μ i : ℕ)
  refine ⟨fun (μ, j) => monomial μ • u ^ (j : ℕ), ?_, fun ⟨μ, j⟩ => ?_⟩
  ·
    subst degree
    have free : AlgebraicIndependent ℤ x :=
      (independent.of_comp (x := x) (val _)).restrictScalars Int.cast_injective
    have exponents : Function.Injective fun μ : Fin d →
        Fin D => Finsupp.equivFunOnFinite.symm (Fin.val ∘ μ) :=
      Finsupp.equivFunOnFinite.symm.injective.comp Fin.val_injective.comp_left
    have monomials : LinearIndependent ℤ monomial := by
      simpa [monomial, Finsupp.prod_fintype, Function.comp_def] using
        (algebraicIndependent_iff_linearIndependent_monomials.1 free).comp _ exponents
    exact (linearIndependent_smul monomials (linearIndependent_pow u) :)
  · have power (i) : IsIntegralOfGrowth 0 D t (t i ^ (μ i : ℕ)) :=
      .mono ((IsIntegralOfGrowth.self t i).pow _) le_rfl (by simp)
    simpa [monomial, x, add_mul, IntermediateField.smul_def] using
      (IntegrallyDominates.prod (I := .univ) fun i _ => power i).mul (growth j j.is_lt.le)
theorem card_conditions_lt_card_unknowns {n D : ℕ} (hd : d ≤ σ.dim r) (hN : 0 < N) (hD : 0 < D)
    (few : n * σ (r + 10) ≤ N) :
    n * ((σ r + 1) * ((d + 2) * D * σ r) + 1) ^ d < N * D ^ d := by
  let u := (d + 2) * ((σ r + 1) * σ r) + 1
  have c_lt : u ^ d < σ (r + 10) := by
    unfold u
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.lt_size_succ_of_le_size); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have c_mul_lt : n * u ^ d < N := by
    generalize u ^ d = c at c_lt
    nlinarith only [few, c_lt, hN]
  have le : (σ r + 1) * ((d + 2) * D * σ r) + 1 ≤ u * D := by
    unfold u
    linarith only [hD]
  calc _ ≤ n * u ^ d * D ^ d := by grw [le, mul_pow, mul_assoc]
    _ < N * D ^ d := by gcongr
variable (independent : AlgebraicIndependent ℚ t) [FiniteDimensional (adjoin ℚ (range t)) E]
  (hd : d ≤ σ.dim s) (N_le : finrank (adjoin ℚ (range t)) E ≤ σ s)
include independent hd N_le
theorem IsPuiseuxBranch.mem_smallPolyRoots (hφ : IsPuiseuxBranch 1 b t φ)
    (hb : ∀ i, b i ≤ σ (s + 1)) (growth : IsIntegralOfGrowth (σ s) (σ s) t (f : ℂ)) :
    φ f ∈ smallPolyRoots (σ (s + 20)) (arcParameters (range t)) := by
  let t' (i) : E := ⟨t i, generator_mem_intermediateField E i⟩
  have in_ℂ : (f : ℂ) ∈ smallPolyRoots (σ (s + 10)) (range t) :=
    growth.mem_smallPolyRoots independent (by simpa using hd)
      ((natDegree_minpoly_le_finrank f.2).trans N_le)
  have root : φ f ∈ smallPolyRoots (σ (s + 10)) (range (φ ∘ t')) := by
    rwa [Set.range_comp, map_mem_smallPolyRoots_iff φ.injective,
      ← map_mem_smallPolyRoots_iff (algebraMap E ℂ).injective, ← Set.range_comp]
  have monomial (i) : φ (t' i) ∈ smallPolyValues (σ (s + 10)) (arcParameters (range t)) := by
    have small : HahnSeries.C (t i) * .single 1 1 ^ b i ∈
        smallPolyValues (σ (s + 10)) (arcParameters (range t)) := by
      (focus have := (hb i); open Size in ((try unfold smallPolysOver at *); (with_reducible apply mul_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; simp [*]; (with_reducible apply pow_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; simp [*]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
    simpa [t', hφ i, HahnSeries.single_mul_single, mul_comm] using small
  have over_t := mem_smallPolyRoots_of_subset_smallPolyValues root (Set.range_subset_iff.2 monomial)
  exact mem_smallPolyRoots_of_le over_t (by omega)
theorem IsPuiseuxBranch.coeff_mem_smallPolyRoots [NeZero e] (hφ : IsPuiseuxBranch e b t φ)
    (hb : ∀ i, b i ≤ σ s) (growth : IsIntegralOfGrowth (σ s) (σ s) t (f : ℂ)) {n : ℕ}
    (hn : n ≤ σ s) : (φ f).coeff (e * n) ∈ smallPolyRoots (σ (s + 66)) (range t) := by
  obtain ⟨k, k_le, m, _, ψ, index : e = k * m, branch, φ_eq⟩ := hφ.exists_substXPow_eq
  have coeff_eq : (φ f).coeff (e * n) = (ψ f).coeff (k * n : ℕ) := by
    rw [← coeff_substXPow m (ψ f), φ_eq]
    simp [index, mul_assoc, mul_left_comm]
  have exponent (j) : k * b j ≤ σ (s + 1) := by (focus have := (k_le.trans N_le); have := (hb j); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have series : ψ f ∈ smallPolyRoots (σ (s + 20)) (arcParameters (range t)) :=
    branch.mem_smallPolyRoots independent hd N_le exponent growth
  exact coeff_eq ▸ AffineBranch.coeff_mem_smallPolyRoots series
    (branch.zero_le_orderTop growth.isIntegral) (by (focus have := (k_le.trans N_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
omit independent hd in
theorem le_orderTop_derivative_mul {B : Finset (E →+* ℂ⸨X⸩)}
    (branch : ∀ φ ∈ B, IsPuiseuxBranch e b t φ) {u : E}
    (growth : IsIntegralOfGrowth (σ s) (σ s) t (u : ℂ)) (primitive : (adjoin ℚ (range t))⟮u⟯ = ⊤)
    {n : ℤ} (sums : ∀ k < #B, n ≤ (∑ φ ∈ B, φ (u ^ k * f)).orderTop) (hφ : φ ∈ B)
    {w : E} (hw : w = (minpoly (adjoin ℚ (range t)) u).derivative.aeval u) :
    n ≤ (φ (w * f)).orderTop := by
  let K := adjoin ℚ (range t)
  let χ := φ.comp (algebraMap K E)
  have series (ψ : B) (Q : Polynomial K) : (Q.map χ).eval (ψ.1 u) = ψ.1 (Q.aeval u) := by
    rw [Q.aeval_def, Q.hom_eval₂, Q.eval_map, (branch ψ ψ.2).comp_algebraMap_eq (branch φ hφ)]
  let P := (minpoly K u).map χ
  have root (ψ : B) : P.IsRoot (ψ.1 u) := by simp [P, series]
  have distinct : Function.Injective fun ψ : B ↦ ψ.1 u := fun ψ ψ' eq ↦
    Subtype.ext ((branch ψ ψ.2).eq_of_apply_eq (branch ψ' ψ'.2) primitive eq)
  have regular (ψ : B) {c : E} (integral : c.1 ∈ integralOver ℤ (range t)) : Valued.v (ψ.1 c) ≤ 1 :=
    (le_orderTop_iff_valuation_le (n := 0)).1 ((branch ψ ψ.2).zero_le_orderTop integral)
  have coeff_le (k) : Valued.v (P.coeff k) ≤ 1 := by
    rw [Polynomial.coeff_map, minpoly_eq]
    exact regular ⟨φ, hφ⟩ (c := algebraMap K E _)
      (growth.coeff_minpoly ((natDegree_minpoly_le_finrank u.2).trans N_le) k).isIntegral
  replace sums : ∀ k < Fintype.card B, Valued.v (∑ ψ : B, ψ.1 u ^ k * ψ.1 f) ≤ .exp (-n) := by
    simpa [le_orderTop_iff_valuation_le, ← B.sum_attach] using sums
  have term : Valued.v (P.derivative.eval (φ u) * φ f) ≤ .exp (-n) :=
    Valued.v.map_eval_derivative_mul_le (regular · growth.isIntegral) coeff_le distinct root sums
      ⟨φ, hφ⟩
  rwa [Polynomial.derivative_map, series ⟨φ, hφ⟩, ← hw, ← map_mul,
    ← le_orderTop_iff_valuation_le] at term
omit independent hd in
theorem isIntegralOfGrowth_derivative_minpoly (growth : IsIntegralOfGrowth (σ s) (σ s) t (f : ℂ)) :
    IsIntegralOfGrowth (σ (s + 6)) (σ (s + 6)) t
      ((minpoly (adjoin ℚ (range t)) f).derivative.aeval f : E) := by
  rw [minpoly_eq]
  set P := minpoly (adjoin ℚ (range t)) f.1
  have degree_le : P.natDegree ≤ σ s := (natDegree_minpoly_le_finrank f.2).trans N_le
  have lt : P.derivative.natDegree < σ s := by grind [P.natDegree_derivative_le, σ.one_le s]
  let term (k : Fin (σ s)) : ℂ := P.coeff (k + 1) * (k + 1 : ℕ) * f ^ (k : ℕ)
  have expand : (P.derivative.aeval f : E) = ∑ k, term k := by
    simp [term, Polynomial.aeval_eq_sum_range' lt, Finset.sum_range, P.coeff_derivative,
      IntermediateField.smul_def]
  have term_growth (k) : IsIntegralOfGrowth (σ (s + 5)) (σ (s + 5)) t (term k) :=
    have coeff := growth.coeff_minpoly degree_le (k + 1)
    have factor : IsIntegralOfGrowth (σ s) 0 t (k + 1 : ℕ) :=
      .natCast (GrowthScale.le_two_pow_of_le k.is_lt)
    .mono ((coeff.mul factor).mul (growth.pow k)) (by (focus have := (k.is_lt.le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))) (by (focus have := (k.is_lt.le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))))
  have sum : IsIntegralOfGrowth (σ (s + 5) + σ s) (σ (s + 5)) t (∑ k, term k) :=
    .sum (GrowthScale.le_two_pow_of_le (by simp)) fun k _ ↦ term_growth k
  rw [expand]
  exact sum.mono (by (focus (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
end AffineBranch
namespace UniformizedModel.PairChart.FamilyThroughPair
open AffineBranch
variable {Pt : Type} [TopologicalSpace Pt] {M : UniformizedModel Pt} {x : Bool → Pt}
  {X Z : ℕ} {C : M.PairChart x} {𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z}
  {R : C.FamilyThroughPair 𝓜} {𝔮 : R.GenericMember} {Λ Λ' : M.Cover}
  {le : 𝔮.functionField Λ ≤ 𝔮.functionField Λ'} {f : 𝔮.functionField Λ}
variable (le e b L f) in
noncomputable def truncatedSum : ℂ := ∑ i ∈ .range L, (∑ φ ∈ (gluingBranches le e b), φ f).coeff (e * i)
variable (e b le f) in
theorem zpow_mul_map_coeff_sum (τ : ℂ ≃+* ℂ) {μ : ℂ} (ne : μ ≠ 0)
    (keeps : weightedSMul b (μ ^ e) (τ ∘ 𝓜.t) = 𝓜.t) (n : ℤ) :
    μ ^ n * τ ((∑ φ ∈ (gluingBranches le e b), φ f).coeff n) = (∑ φ ∈ (gluingBranches le e b), φ f).coeff n := by
  lift μ to ℂˣ using ne.isUnit
  have maps : ∀ φ ∈ (gluingBranches le e b), (twist τ μ).comp φ ∈ (gluingBranches le e b) := by
    intro _ mem
    obtain ⟨φ, ⟨branch, glues⟩, rfl⟩ := mem_gluingBranches.1 mem
    exact mem_gluingBranches.2 ⟨_, ⟨branch.twist τ μ keeps, glues.twist τ μ⟩, rfl⟩
  have injective : Set.InjOn (twist τ μ).comp ((gluingBranches le e b) : Set (𝔮.functionField Λ →+* ℂ⸨X⸩)) :=
    fun _ _ _ _ ↦ (RingHom.cancel_left (RingHom.injective _)).1
  simp only [HahnSeries.coeff_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_nbij _ maps injective
    (Finset.surjOn_of_injOn_of_card_le _ maps injective le_rfl) fun _ _ ↦ by simp
variable [NeZero e]
theorem le_orderTop_sum_of_sum_coeff_eq_zero (integral : ↑f ∈ integralOver ℤ (range 𝓜.t))
    (zero : truncatedSum e L b le f = 0) : (e * L : ℤ) ≤ (∑ φ ∈ (gluingBranches le e b), φ f).orderTop := by
  have twists := zpow_mul_map_coeff_sum e b le f
  set S := ∑ φ ∈ (gluingBranches le e b), φ f
  have ht := 𝓜.algebraicIndependent
  obtain ⟨τ, scales : τ ∘ 𝓜.t = weightedSMul b (2 ^ e : ℂ) 𝓜.t⟩ :=
    ht.exists_algEquiv_comp_eq (by simpa using ht.weightedSMul b (c := (2 ^ e : ℚ)) (by positivity))
  let V (i : ℕ) := End.eigenspace τ.toLinearMap ((2 ^ e) ^ i)
  have eigenvector (i) : S.coeff (e * i) ∈ V i := by
    simpa [V, zpow_mul, inv_mul_eq_iff_eq_mul₀, Algebra.smul_def] using
      twists τ (μ := 2⁻¹) (by simp) (by simp [scales]) (e * i)
  have independent : iSupIndep V := (End.eigenspaces_iSupIndep _).comp
    (pow_right_injective₀ (by positivity) (one_lt_pow₀ one_lt_two (NeZero.ne e)).ne')
  replace zero : ∀ i ∈ Finset.range L, S.coeff (e * i) = 0 :=
    (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero V).1 independent _ _ (fun i _ ↦ eigenvector i) zero
  have regular : (0 : ℤ) ≤ S.orderTop := (HahnSeries.addVal ℤ ℂ).map_le_sum fun φ hφ ↦
    (isPuiseuxBranch_of_mem_gluingBranches hφ).zero_le_orderTop integral
  refine le_orderTop_iff.2 fun n lt ↦ by_contra fun ne ↦ ?_
  lift n to ℕ using le_of_le_orderTop regular ne
  have primitive := Complex.isPrimitiveRoot_exp e (NeZero.ne e)
  obtain ⟨i, rfl⟩ : e ∣ n := primitive.dvd_of_pow_eq_one n <| by
    simpa [mul_eq_right₀ ne] using
      twists (.refl ℂ) (primitive.ne_zero (NeZero.ne e)) (by simp [primitive.pow_eq_one]) n
  exact ne (by simpa using zero i (by simpa [NeZero.pos e] using lt))
theorem exists_mul_truncatedSum_mem_smallPolyValues (hb : ∀ i, b i ≤ σ s) (hd : d ≤ σ.dim s)
    (N_le : finrank 𝓜.baseField (𝔮.functionField Λ) ≤ σ s)
    {ν : Type} [Fintype ν] {f : ν → 𝔮.functionField Λ}
    (growth : ∀ i, IsIntegralOfGrowth (σ s) (σ s) 𝓜.t (f i : ℂ))
    (card_le : Fintype.card ν ≤ σ (s + 1))
    (L_le : L ≤ σ s) : ∃ β : MvPolynomial (Fin d) ℤ, aeval 𝓜.t β ≠ 0 ∧ ∀ i,
      aeval 𝓜.t β * truncatedSum e L b le (f i) ∈ smallPolyValues (σ (s + 93)) (range 𝓜.t) := by
  have few : #(gluingBranches le e b) ≤ σ s := N_le.trans' <|
    card_le_finrank_of_isPuiseuxBranch fun _ ↦ isPuiseuxBranch_of_mem_gluingBranches
  let a : ν × Fin L × (gluingBranches le e b) → ℂ := fun (i, n, φ) ↦ (φ.1 (f i)).coeff (e * n)
  have term : ∀ p, a p ∈ smallPolyRoots (σ (s + 66)) (range 𝓜.t) := fun (i, n, ⟨_, hφ⟩) ↦
    (isPuiseuxBranch_of_mem_gluingBranches hφ).coeff_mem_smallPolyRoots
      𝓜.algebraicIndependent hd N_le
      hb (growth i) (n.is_lt.le.trans L_le)
  obtain ⟨β, -, β_ne, clears :
      ∀ p ∈ _, IsIntegralOfGrowth (σ (s + 69) + 1) (σ (s + 69)) 𝓜.t (aeval 𝓜.t β * a p)⟩ :=
    exists_isIntegralOfGrowth_aeval_mul (I := .univ) (d := σ (s + 69)) (fun p _ ↦ term p)
      (by simpa using by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
  refine ⟨β, β_ne, fun i ↦ ?_⟩
  have fixed (n : ℤ) (τ : Gal(ℂ/𝓜.baseField)) :
      τ ((∑ φ ∈ (gluingBranches le e b), φ (f i)).coeff n) = (∑ φ ∈ (gluingBranches le e b), φ (f i)).coeff n := by
    have keeps : τ ∘ 𝓜.t = 𝓜.t := funext fun j ↦ τ.commutes ⟨_, subset_adjoin ℚ _ ⟨j, rfl⟩⟩
    simpa using zpow_mul_map_coeff_sum e b le (f i) τ (μ := 1) one_ne_zero (by simpa using keeps) n
  have rational : truncatedSum e L b le (f i) ∈ 𝓜.baseField := sum_mem fun n _ ↦
    Subtype.range_val.le (IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv (fixed (e * n)))
  have sum : IsIntegralOfGrowth (σ (s + 69) + 1 + σ s + σ s) (σ (s + 69)) 𝓜.t
      (aeval 𝓜.t β * truncatedSum e L b le (f i)) := by
    simp only [truncatedSum, HahnSeries.coeff_sum, Finset.sum_range, Finset.mul_sum]
    exact .sum (GrowthScale.le_two_pow_of_le (by simpa)) fun n _ ↦
      .sum (GrowthScale.le_two_pow_of_le few) fun φ hφ ↦ clears (i, n, ⟨φ, hφ⟩) (by simp)
  have β_mem : aeval 𝓜.t β ∈ 𝓜.baseField :=
    eval₂_mem (by simp) (Set.range_subset_iff.1 (subset_adjoin ℚ _))
  exact smallPolyValues_mono (by simpa using by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) subset_rfl
    (sum.mem_smallPolyValues 𝓜.algebraicIndependent (mul_mem β_mem rational))
variable (hb : ∀ i, b i ≤ σ r) (hX : X ≤ σ r)
include hb hX
theorem exists_denom_truncatedSum_isBigO :
    ∃ J : MvPolynomial (Fin d) ℤ, J ≠ 0 ∧ ∀ {f : 𝔮.functionField Λ} {g : ℕ},
      IsIntegralOfGrowth g L 𝓜.t (f : ℂ) →
        (fun τ : Gal(ℂ/ℚ) ↦ τ (aeval 𝓜.t J * truncatedSum e L b le f)) =O[⊤]
          fun τ ↦ (1 + ‖τ ∘ 𝓜.t‖) ^ ((σ r + 1) * L) := by
  obtain ⟨J, J_ne, J_small, dominates⟩ :=
    𝓜.disc.exists_norm_pow_le_norm_aeval 𝓜.disc_ne_zero (𝓜.isDiscriminant.polySizeLE.mono hX) hb
  refine ⟨J ^ L, pow_ne_zero L J_ne, fun {f g} growth ↦ ?_⟩
  simp only [truncatedSum, HahnSeries.coeff_sum, Finset.mul_sum, map_sum]
  refine .fun_sum fun i lt ↦ .fun_sum fun φ hφ ↦
    .of_bound (2 ^ g * (2 * 2 ^ σ r) ^ L) (.of_forall fun τ ↦ ?_)
  have value : τ (aeval 𝓜.t J) = aeval (τ ∘ 𝓜.t) J := (τ : ℂ →+* ℂ).map_aeval 𝓜.t J
  have value_ne : aeval (τ ∘ 𝓜.t) J ≠ 0 := value ▸ (map_ne_zero τ).2
    ((map_ne_zero_iff _ (𝓜.algebraicIndependent.restrictScalars Int.cast_injective)).2 J_ne)
  let c := J.dominanceRadius (σ r) (τ ∘ 𝓜.t)
  have c_pos : 0 < c := div_pos (norm_pos_iff.2 value_ne) (by positivity)
  have c_le : c ≤ 1 := J_small.dominanceRadius_le_one _
  let G := 2 * (2 ^ σ r * (1 + ‖τ ∘ 𝓜.t‖) ^ σ r)
  have ratio : ‖aeval (τ ∘ 𝓜.t) J‖ = G * c := (mul_div_cancel₀ _ (by positivity)).symm
  obtain ⟨μ, root⟩ := Complex.exists_units_pow_eq e (c := c) (mod_cast c_pos.ne')
  let y := weightedSMul b (c : ℂ) (τ ∘ 𝓜.t)
  have twisted : IsPuiseuxBranch e b y ((twist τ μ).comp φ) :=
    (isPuiseuxBranch_of_mem_gluingBranches hφ).twist τ μ (by simp [root, y])
  have misses (u : ℍ) : aeval (monomialDisc b y u) 𝓜.disc ≠ 0 := by
    let q := c * Function.Periodic.qParam 1 u
    have q_ne : q ≠ 0 := mul_ne_zero (mod_cast c_pos.ne') (Function.Periodic.qParam_ne_zero _)
    have inside : ‖q‖ ≤ c := by
      grw [norm_mul, Function.Periodic.norm_qParam_lt_one one_pos u.im_pos]
      simp [abs_of_pos c_pos]
    rw [monomialDisc, weightedSMul_weightedSMul, mul_comm, ← norm_pos_iff]
    exact (dominates (τ ∘ 𝓜.t) q inside).trans_lt' (by positivity)
  have cauchy : c ^ i * ‖τ ((φ f).coeff (e * i))‖ ≤ 2 ^ g * (1 + ‖y‖) ^ L := by
    simpa [zpow_mul, root, abs_of_pos c_pos] using norm_coeff_le twisted misses growth (e * i)
  have y_le : ‖y‖ ≤ ‖τ ∘ 𝓜.t‖ := norm_weightedSMul_le (by simpa [abs_of_pos c_pos])
  calc _ = G ^ L * (c ^ L * ‖τ ((φ f).coeff (e * i))‖) := by
        simp [value, ratio, mul_pow, mul_assoc]
    _ ≤ G ^ L * (2 ^ g * (1 + ‖τ ∘ 𝓜.t‖) ^ L) := by
        grw [pow_le_pow_of_le_one c_pos.le c_le (Finset.mem_range.1 lt).le, cauchy, y_le]
    _ = _ := by
        rw [Real.norm_of_nonneg (by positivity)]
        ring
variable (hd : d ≤ σ.dim r) (hr : r ≤ s)
include hd hr
theorem exists_small_combination_le_orderTop_sum
    (N_le : finrank 𝓜.baseField (𝔮.functionField Λ) ≤ σ s) (L_le : L ≤ σ s)
    {μ κ : Type} [Fintype μ] [Fintype κ] {f : μ → κ → 𝔮.functionField Λ}
    (growth : ∀ m k, IsIntegralOfGrowth (σ s) L 𝓜.t (f m k : ℂ)) (card_μ : Fintype.card μ ≤ σ s)
    (count : Fintype.card κ * ((σ r + 1) * L + 1) ^ d < Fintype.card μ) :
    ∃ z : μ → ℤ, z ≠ 0 ∧ (∀ m, (z m).natAbs ≤ 2 ^ σ (s + 95)) ∧
      ∀ k, (e * L : ℤ) ≤ (∑ φ ∈ (gluingBranches le e b), φ (∑ m, z m * f m k)).orderTop := by
  have card_κ : Fintype.card κ ≤ σ s :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans (count.le.trans card_μ)
  obtain ⟨β, β_ne, size⟩ := exists_mul_truncatedSum_mem_smallPolyValues (e := e) (le := le)
    (by exact fun i => GrowthScale.le_size_of_level_le (hb i) hr) (by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) N_le (fun p : μ × κ ↦ (growth p.1 p.2).mono le_rfl L_le)
    (by simpa using by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) L_le
  obtain ⟨J, J_ne, degree⟩ := exists_denom_truncatedSum_isBigO (e := e) (L := L) (le := le) hb hX
  obtain ⟨z, z_ne, cancel : ∀ k, ∑ m, z m * truncatedSum e L b le (f m k) = 0, z_le⟩ :=
    𝓜.algebraicIndependent.exists_small_int_relation J_ne β_ne
      (fun m k ↦ degree (growth m k)) (fun m k ↦ size (m, k)) (by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (by simpa)
  refine ⟨z, z_ne, z_le, fun k ↦ le_orderTop_sum_of_sum_coeff_eq_zero ?_ ?_⟩
  · push_cast
    exact sum_mem fun m _ ↦ mul_mem (intCast_mem _ _) (growth m k).isIntegral
  · simpa [truncatedSum, ← zsmul_eq_mul, Finset.smul_sum, Finset.sum_comm (s := .univ)] using
      cancel k
theorem exists_auxiliary (size : Λ.size ≤ σ s)
    (share : #(gluingBranches le e b) * σ (r + 10) ≤ finrank 𝓜.baseField (𝔮.functionField Λ)) :
    ∃ D > 0, ∃ f : 𝔮.functionField Λ, f ≠ 0 ∧ IsIntegralOfGrowth (σ (s + 159)) D 𝓜.t (f : ℂ) ∧
      ↑f ∈ smallPolyRoots (σ (s + 169)) (range 𝓜.t) ∧
        ∀ φ ∈ (gluingBranches le e b), (e * (D * σ r : ℕ) : ℤ) ≤ (φ f).orderTop := by
  obtain ⟨u, primitive, growth : IsIntegralOfGrowth (σ (s + 9)) (σ (s + 9)) 𝓜.t u.1⟩ :=
    𝔮.exists_primitive_element size (hX.trans (σ.mono hr))
  have N_le : finrank 𝓜.baseField (𝔮.functionField Λ) ≤ σ (s + 9) :=
    𝔮.finrank_functionField_le.trans (by (focus have := (hX.trans (σ.mono hr)); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega))))
  set N := finrank 𝓜.baseField (𝔮.functionField Λ)
  set D := σ (s + 15) with hD
  let L := (d + 2) * D * σ r
  have D_le := hD.le
  have d_le : d ≤ σ.dim s := GrowthScale.le_dim_of_level_le hd hr
  have branch : ∀ φ ∈ (gluingBranches le e b), IsPuiseuxBranch e b 𝓜.t φ := fun _ ↦ isPuiseuxBranch_of_mem_gluingBranches
  have few : #(gluingBranches le e b) ≤ σ (s + 9) := (card_le_finrank_of_isPuiseuxBranch branch).trans N_le
  have degree_u : (minpoly 𝓜.baseField u).natDegree = N :=
    (Field.primitive_element_iff_minpoly_natDegree_eq ..).1 primitive
  have power {j} (hj : j ≤ σ (s + 9)) : IsIntegralOfGrowth D D 𝓜.t (u ^ j) :=
    .mono (growth.pow j) (by (focus have := (hD.ge); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))) (by (focus have := (hD.ge); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))))
  obtain ⟨v, linearIndependent, hv : ∀ m, IsIntegralOfGrowth D ((d + 1) * D) 𝓜.t (v m : ℂ)⟩ :=
    exists_linearIndependent_isIntegralOfGrowth 𝓜.algebraicIndependent degree_u
      fun j hj ↦ power (hj.trans N_le)
  let μ := (Fin d → Fin D) × Fin N
  have monomials_le : Fintype.card μ ≤ σ (s + 54) := by
    simpa [μ] using by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)
  have product_growth (m) (k : Fin #(gluingBranches le e b)) :
      IsIntegralOfGrowth (σ (s + 59)) L 𝓜.t (u ^ (k : ℕ) * v m : 𝔮.functionField Λ) :=
    .mono ((power (k.is_lt.le.trans few)).mul (hv m))
      (by (focus (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (le_mul_of_le_of_one_le (by linarith) (σ.one_le _))
  have count : #(gluingBranches le e b) * ((σ r + 1) * L + 1) ^ d < N * D ^ d :=
    card_conditions_lt_card_unknowns hd finrank_pos (σ.one_le _) share
  obtain ⟨z, z_ne, z_le, vanish⟩ : ∃ z : μ → ℤ, z ≠ 0 ∧ (∀ m, (z m).natAbs ≤ 2 ^ σ (s + 154)) ∧
      ∀ k : Fin #(gluingBranches le e b), (e * L : ℤ) ≤ (∑ φ ∈ (gluingBranches le e b), φ (∑ m, z m * (u ^ (k : ℕ) * v m))).orderTop :=
    exists_small_combination_le_orderTop_sum (s := s + 59) hb hX hd (hr := by omega)
      (N_le := by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (L_le := by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) product_growth
      (card_μ := by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (count := by simpa [μ, mul_comm N] using count)
  let f := ∑ m, z m * v m
  have f_ne : f ≠ 0 := fun zero ↦
    z_ne (funext (Fintype.linearIndependent_iff.1 linearIndependent z (by simpa using zero)))
  have f_growth : IsIntegralOfGrowth (σ (s + 154) + D + σ (s + 54)) ((d + 1) * D) 𝓜.t f := by
    simpa [f] using IntegrallyDominates.sum (I := .univ)
      (GrowthScale.le_two_pow_of_le monomials_le) fun m _ ↦
      (IntegrallyDominates.intCast (z_le m)).mul (hv m)
  have sums (k) (hk : k < #(gluingBranches le e b)) : (e * L : ℤ) ≤ (∑ φ ∈ (gluingBranches le e b), φ (u ^ k * f)).orderTop := by
    simpa only [f, Finset.mul_sum, mul_left_comm (u ^ k)] using vanish ⟨k, hk⟩
  let w := (minpoly 𝓜.baseField u).derivative.aeval u
  have vanishes (φ) (hφ : φ ∈ (gluingBranches le e b)) : (e * L : ℤ) ≤ (φ (w * f)).orderTop :=
    le_orderTop_derivative_mul N_le branch growth primitive sums hφ rfl
  have w_ne : w ≠ 0 := (Algebra.IsSeparable.isSeparable _ u).aeval_derivative_ne_zero (by simp)
  have w_growth : IsIntegralOfGrowth D D 𝓜.t w := isIntegralOfGrowth_derivative_minpoly N_le growth
  have total : IsIntegralOfGrowth (σ (s + 159)) ((d + 2) * D) 𝓜.t (w * f :) :=
    .mono (w_growth.mul f_growth) (by (focus (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) (by linarith)
  have root : ↑(w * f) ∈ smallPolyRoots (σ (s + 169)) (range 𝓜.t) :=
    (total.mono le_rfl (by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))).mem_smallPolyRoots 𝓜.algebraicIndependent
      (by simpa using by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) ((natDegree_minpoly_le_finrank (w * f).2).trans (by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  exact ⟨(d + 2) * D, Nat.mul_pos (by omega) (σ.one_le _), w * f, mul_ne_zero w_ne f_ne, total,
    root, vanishes⟩
end UniformizedModel.PairChart.FamilyThroughPair
end

-- New.Shimura.GaloisOrbit.Families.DegeneratePlaces
section
open MvPolynomial NumberField Size Ramification Set AffineBranch LaurentSeries IntermediateField
open Pointwise
namespace UniformizedModel
variable {Pt : Type} [TopologicalSpace Pt] {M : UniformizedModel Pt}
  {σ : GrowthScale} {r t d X Z : ℕ} {k : IntermediateField ℚ ℂ} {w : ValuationSubring ℂ}
variable {x : Bool → Pt}
namespace PairChart
variable {C : M.PairChart x} {Λ Λ' : M.Cover}
variable (C w) in
structure IsDegenerateAt : Prop where
  inChart : InChart (M.θ (x false)) C.i₀ w
  exists_inertia : ∃ τ ∈ w.inertia (ℂ ≃+* ℂ), M.IsConjugate τ (x false) (x true)
  diagonal_iff : C.diagonal ↔ IsOffZeroLocus M.boundary (M.θ (x false)) w
theorem IsDegenerateAt.valuation_sub_lt_one (hw : C.IsDegenerateAt w) (o) :
    w.valuation (M.ratio C.i₀ (x true) o - M.ratio C.i₀ (x false) o) < 1 := by
  obtain ⟨τ, inertial, conjugate⟩ := hw.exists_inertia
  rw [← conjugate.comp_ratio]
  exact inertial _ (hw.inChart.2 o)
theorem IsDegenerateAt.integral (hw : C.IsDegenerateAt w) : ∀ i, C.affinePoint x i ∈ w
  | (_, none) => isIntegral_iff_forall_mem_valuationSubring.1 M.isIntegral_ζ _ (intCast_mem _)
  | (false, some i) => hw.inChart.2 i
  | (true, some i) => show M.ratio C.i₀ (x true) i ∈ w by
    have difference : M.ratio C.i₀ (x true) i - M.ratio C.i₀ (x false) i ∈ w :=
      w.mem_of_valuation_le_one _ (hw.valuation_sub_lt_one i).le
    simpa [ratio] using add_mem difference (hw.inChart.2 i)
namespace FamilyThroughPair
section Place
variable {𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z} {R : C.FamilyThroughPair 𝓜}
  {𝔮 : R.GenericMember} {e : ℕ} {p : ℕ} [Fact p.Prime] {v : PadicPlace p} {g : M.Γ}
  {b : Fin d → ℕ} {N : IntermediateField 𝓜.baseField ℂ}
theorem range_coverCoordinates_subset {A}
    (germs : IsRingOfGerms v.ring 𝓜.place.toSpecialization N A)
    (units : range 𝓜.ξ ⊆ A.unitsOrZero) (unit : v.ring.valuation (Λ.N : ℕ) = 1)
    (le : 𝔮.functionField Λ ≤ N) : range (R.coverCoordinates Λ 𝔮) ⊆ A :=
  have modulus : ((Λ.N : ℕ) : ℂ)⁻¹ ∈ A := (germs.natCast_mem unit).2
  have cover : IsUnramified A (range (R.coverCoordinates Λ 𝔮)) :=
    𝔮.isUnramified_coverCoordinates Λ (.of_subset fun _ ha ↦ (units ha).1)
      (fun i ↦ subset_integralOver (units ⟨i, rfl⟩).2) modulus
  germs.subset_of_isUnramified cover (adjoin_le_iff.1 le)
variable [NeZero e] [NumberField k] {β : PadicBranch v e 𝓜.place k b N}
  {c : (Bool × Option M.κ) ⊕ Bool × Λ.Index → N}
  (unit : v.ring.valuation (Λ.N : ℕ) = 1) (hw : C.IsDegenerateAt v.ring)
  (rational : ∀ i, C.affinePoint x i ∈ k)
  (value : ∀ i, 𝓜.place.toSpecialization (c i) = R.coverCoordinates Λ R.basePoint i)
include unit hw rational value
theorem exists_isConjugate_of_glues (summable : ∀ i, ↑(c i) ∈ β.summable)
    (regular : ∀ i, 0 ≤ (β.χ (c i)).orderTop) (glues : Λ.Glues e (β.χ ∘ c) g C.diagonal) :
    ∃ τ, Λ.IsConjugate τ (x false) (g • x C.diagonal) := by
  let π := (Λ.twist g).1
  let f (j a) := c (.inr (j, a))
  have f_value (j a) : Λ.value C.i₀ (x j) a = 𝓜.place.toSpecialization (f j a) :=
    R.point_base j ▸ (value (.inr (j, a))).symm
  cases diagonal : C.diagonal <;> rw [diagonal] at glues
  case true =>
    have congruent (a) :
        v.ring.valuation (Λ.value C.i₀ (x false) a - Λ.value C.i₀ (g • x true) a) < 1 := by
      let z := f false a - f true (π a)
      have vanishes : 1 ≤ (β.χ z).orderTop := by
        simpa [z] using!
          StartsWith.le_orderTop_sub (k := 1) ⟨regular _, glues a⟩ ⟨regular _, rfl⟩
      calc _ = v.ring.valuation (𝓜.place.toSpecialization z) := by
            simp [z, f, π, Λ.value_smul, f_value,
              𝓜.place.toSpecialization.map_sub (summable _).1 (summable _).1]
        _ ≤ v.ring.valuation β.s := by
            simpa using β.valuation_le (sub_mem (summable _) (summable _)) vanishes
        _ < 1 := β.valuation_mem_Ioo.2
    obtain ⟨τ, inertial, conjugate⟩ := hw.exists_inertia
    have close (a) :
        v.ring.valuation (τ.symm (Λ.value C.i₀ (g • x true) a) - Λ.value C.i₀ (x false) a) < 1 := by
      have value_mem : Λ.value C.i₀ (g • x true) a ∈ v.ring := by
        rw [Λ.value_smul, f_value, ← v.ring.valuation_le_one_iff]
        simpa using β.valuation_le (m := 0) (summable _) (regular _)
      simpa using Valuation.map_sub_lt _ (inv_mem inertial _ value_mem) (congruent a)
    have back := Λ.isConjugate_of_valuation_sub_lt_one (conjugate.smul g).symm (C.θ_ne_zero false)
      (hw.diagonal_iff.1 diagonal) unit close
    exact ⟨τ, back.symm⟩
  case false =>
    obtain ⟨ζ, hζ, glued⟩ : ∃ ζ : ℂˣ, ζ ^ e = 1 ∧
        ∀ a, rescale ζ (β.χ (f false (π a))) = β.χ (f false a) := glues
    obtain ⟨τ, acts⟩ := β.exists_inertia_sum_eq hζ
    have moves (a) : τ.1 (Λ.value C.i₀ (g • x false) a) = Λ.value C.i₀ (x false) a := by
      rw [Λ.value_smul, f_value, f_value, acts _ _ (summable _) (summable _) (glued a)]
    have ne := C.θ_ne_zero false
    have fixes : M.IsConjugate τ.1 (x false) (x false) :=
      isConjugate_of_map_ratio ne (τ.1.commutes ⟨_, rational (false, none)⟩)
        fun i ↦ τ.1.commutes ⟨_, rational (false, some i)⟩
    exact ⟨_, (Λ.isConjugate_of_map_value (fixes.symm.smul g).symm ne moves).symm⟩
theorem gluesConjugates_of_mem_summable (summable : ∀ i, ↑(c i) ∈ β.summable)
    (apart : range 𝓜.ξ ∪ (range 𝓜.ξ - range 𝓜.ξ) ⊆ β.summable.unitsOrZero)
    (c_eq : ∀ i, c i = R.coverCoordinates Λ 𝔮 i) : C.GluesConjugates e Λ (β.χ ∘ c) := by
  obtain ⟨units, differences⟩ := union_subset_iff.1 apart
  have ⟨chart, _, interior⟩ := hw
  let ξ (i) := c (.inl i)
  have ξ_eq (i) : ↑(ξ i) = R.coord 𝔮 i := c_eq (.inl i)
  have ξ_mem (i) : ↑(ξ i) ∈ range 𝓜.ξ := ⟨i, by rw [ξ_eq, 𝔮.coord_eq]⟩
  have ξ_value (i) : C.affinePoint x i = 𝓜.place.toSpecialization (ξ i) := by
    simp [ξ, value, coverCoordinates, coord, R.point_base]
  have constant (i) : 0 ≤ (β.χ (ξ i)).orderTop ∧
      ((β.χ (ξ i)).coeff 0 = 0 ↔ v.ring.valuation (C.affinePoint x i) < 1) := by
    rw [ξ_value]
    exact β.zero_le_orderTop_and_coeff_zero_eq_zero_iff (units (ξ_mem i))
      (ξ_value i ▸ hw.integral i)
  have regular (i) : 0 ≤ (β.χ (c i)).orderTop :=
    zero_le_orderTop_of_mem_integralOver (constant · |>.1)
      (by simpa only [ξ_eq, c_eq] using! (R.isIntegralOfGrowth_coverCoordinates Λ 𝔮 i).isIntegral)
  have meet (o) : (β.χ (ξ (true, some o))).coeff 0 = (β.χ (ξ (false, some o))).coeff 0 := by
    let z := ξ (true, some o) - ξ (false, some o)
    have close : v.ring.valuation (𝓜.place.toSpecialization z) < 1 := by
      rw [AddSubgroupClass.coe_sub, 𝓜.place.toSpecialization.map_sub (summable _).1 (summable _).1,
        ← ξ_value, ← ξ_value]
      exact hw.valuation_sub_lt_one o
    obtain ⟨-, zero_iff⟩ := β.zero_le_orderTop_and_coeff_zero_eq_zero_iff (c := z)
      (differences (sub_mem_sub (ξ_mem _) (ξ_mem _))) (v.ring.mem_of_valuation_le_one _ close.le)
    simpa [z, sub_eq_zero] using zero_iff.2 close
  have largest (o) : InChart (M.θ (x false)) o v.ring ↔ (β.χ (ξ (false, some o))).coeff 0 ≠ 0 :=
    chart.inChart_iff.trans (constant (false, some o)).2.not.symm
  exact
    { regular
      degenerates.eq := funext fun o ↦ (meet o).symm
      degenerates.diagonal_iff := by
        simpa only [IsOffZeroLocus, largest, inChart_univ] using! interior
      exists_isConjugate g glues :=
        exists_isConjugate_of_glues unit hw rational value summable regular glues }
omit value in
theorem valuation_le_of_le_orderTop_of_gluesConjugates {A}
    (germs : IsRingOfGerms v.ring 𝓜.place.toSpecialization N A) (sums : A ≤ β.summable)
    (base : range 𝓜.t ⊆ A) (apart : range 𝓜.ξ ∪ (range 𝓜.ξ - range 𝓜.ξ) ⊆ A.unitsOrZero)
    (le_N : 𝔮.functionField Λ ≤ N)
    (value : ∀ i, 𝓜.place.toSpecialization (R.coverCoordinates Λ 𝔮 i) =
      R.coverCoordinates Λ R.basePoint i)
    {f : 𝔮.functionField Λ} {m : ℕ}
    (vanishes : ∀ φ, IsPuiseuxBranch e b 𝓜.t φ → C.GluesConjugates e Λ (φ ∘ 𝔮.generator Λ) →
      (e * m : ℤ) ≤ (φ f).orderTop)
    (integral : ↑f ∈ integralOver ℤ (range 𝓜.t)) :
    v.ring.valuation (𝓜.place.toSpecialization f) ≤ uniformizerSize v k ^ m := by
  have generators : range (R.coverCoordinates Λ 𝔮) ⊆ A :=
    range_coverCoordinates_subset germs (subset_union_left.trans apart) unit le_N
  let i := IntermediateField.inclusion le_N
  let φ := β.χ.comp i.toRingHom
  have glues : C.GluesConjugates e Λ (φ ∘ 𝔮.generator Λ) :=
    gluesConjugates_of_mem_summable unit hw rational value
      (summable := fun j ↦ sums (generators ⟨j, rfl⟩))
      (apart := fun _ ha ↦ (apart ha).imp (sums ·) (sums ·)) (c_eq := fun _ ↦ rfl)
  let z := i f
  have order : (e * m : ℤ) ≤ (β.χ z).orderTop := vanishes φ (β.isPuiseuxBranch.comp i) glues
  have field : ↑z ∈ adjoin ℚ (A : Set ℂ) :=
    adjoin.mono _ _ _ (union_subset base generators) ((adjoin_adjoin_left ..).le f.2)
  have germ : ↑z ∈ A := germs.mem_of_mem_integralOver field
    (integralOver_le (base.trans subset_integralOver) integral)
  calc _ ≤ v.ring.valuation β.s ^ (e * m : ℤ) := β.valuation_le (sums germ) order
    _ = _ := by simp [zpow_mul, ← β.uniformizer.valuation_pow]
end Place
end FamilyThroughPair
open FamilyThroughPair
variable [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι] {L : M.LevelLattice ι}
  {b : ℕ} {H : ℝ} (𝓜 : SmallVarietyThrough (C.affinePoint x) d X (σ t)) (size : L.SizeLE b)
  (unlinked : ¬ L.HasGaloisDegeneration (x false) (σ t)) (top : σ t ≤ H)
  (rational : ∀ i, C.affinePoint x i ∈ k) (hd : d ≤ σ.dim r) (hX : X ≤ σ r)
include size unlinked top rational hd hX
theorem outsideFewPlaces_not_isDegenerateAt_of_hasOrders (ht : r + 253 + 5000 * b ^ 2 ≤ t)
    (below : ∀ i, 𝓜.image i ∈ k) (low : affineAbsLogHeight 𝓜.image ≤ σ r * H) {a : Fin d → ℕ}
    (ha : ∀ i, a i ≤ σ r) :
    OutsideFewPlaces (H / σ r) fun w ↦ w.v.RamificationLE k (σ r) → 𝓜.IsResolvedAt w.v.ring →
      (∀ i, HasOrder w.v k (𝓜.image i) (a i)) → ¬ C.IsDegenerateAt w.v.ring := by
  have large : b + (b + 2) * (b + 1) + 11 ≤ t := by nlinarith only [ht, size.pos]
  obtain ⟨R⟩ := nonempty_familyThroughPair 𝓜 size.toHasEquationsOfSize (σ.mono large)
  let u := r + 23 + 5000 * b ^ 2
  replace unlinked : ¬ L.HasGaloisDegeneration (x false) (σ u) :=
    fun link ↦ unlinked (link.mono (σ.mono (by omega)))
  obtain ⟨Λ, Λ', le, Λ_size : Λ.size ≤ σ (u + 50), N_le : (Λ'.N : ℕ) ≤ 2 ^ (b + b), few⟩ :=
    size.exists_card_gluingBranches_mul_le (R := R) hd hX le_rfl unlinked ha
  obtain ⟨𝔮, value⟩ := R.exists_toSpecialization_eq Λ'
  obtain ⟨N, e, _, le_N : 𝔮.functionField Λ' ≤ N, branches⟩ :=
    𝓜.exists_forall_isRingOfGerms (k := k) (𝔮.functionField Λ') a
  obtain ⟨D, D_pos, f, f_ne, f_growth : IsIntegralOfGrowth (σ (u + 209)) D 𝓜.t (f : ℂ),
      f_root : (f : ℂ) ∈ smallPolyRoots (σ (u + 219)) (range 𝓜.t),
      vanishes : ∀ φ ∈ gluingBranches (le 𝔮) e a,
        (e * (D * σ (r + 3) : ℕ) : ℤ) ≤ (φ f).orderTop⟩ :=
    exists_auxiliary (r := r + 3) (hb := fun i ↦ by (focus have := (ha i); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) (hX := by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (hd := by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
      (hr := by omega) Λ_size (few 𝔮 e)
  have value_ne : 𝓜.place.toSpecialization f ≠ 0 :=
    𝓜.toSpecialization_ne_zero (by simpa) f_root (by omega)
  have rare : OutsideFewPlaces (H / σ (r + 2)) fun w ↦ w.v.RamificationLE k (σ r) →
      uniformizerSize w.v k ^ (D * σ (r + 3)) < w.v.ring.valuation (𝓜.place.toSpecialization f) :=
    outsideFewPlaces_pow_lt_valuation below low value_ne top D_pos
      (𝓜.isIntegralOfGrowth_image (f_growth.mono (σ.mono (by omega)) le_rfl))
  have modulus_le : (Λ'.N : ℕ) ≤ 2 ^ σ u := by
    have exponent : b + b ≤ u := by grw [Nat.le_self_pow two_ne_zero b]; omega
    exact N_le.trans (Nat.pow_le_pow_right two_pos (exponent.trans σ.strictMono.le_apply))
  have prime : OutsideFewPlaces (H / σ (r + 2)) (·.v.ring.valuation (Λ'.N : ℕ) = 1) :=
    .valuation_natCast_eq_one top Λ'.N.pos modulus_le (levels := by omega)
  refine (rare.and_of_lt prime (by omega)).mono ?_
  rintro ⟨p, v⟩ ⟨not_divisible, unit⟩ ramification resolved orders hw
  obtain ⟨β, A, sums, germs, base, apart⟩ := branches resolved orders
  have divisible :
      v.ring.valuation (𝓜.place.toSpecialization f) ≤ uniformizerSize v k ^ (D * σ (r + 3)) :=
    valuation_le_of_le_orderTop_of_gluesConjugates unit hw rational germs sums base apart le_N value
      (f := IntermediateField.inclusion (le 𝔮) f)
      (fun φ branch glues ↦ vanishes _ (mem_gluingBranches.2 ⟨φ, ⟨branch, glues⟩, rfl⟩))
      f_growth.isIntegral
  exact divisible.not_gt (not_divisible ramification)
theorem outsideFewPlaces_not_isDegenerateAt_of_isResolvedAt (ht : r + 263 + 5000 * b ^ 2 ≤ t)
    (low : affineAbsLogHeight (C.affinePoint x) ≤ σ r * H) :
    OutsideFewPlaces (H / σ r) fun w ↦
      w.v.RamificationLE k (σ r) → 𝓜.IsResolvedAt w.v.ring → ¬ C.IsDegenerateAt w.v.ring := by
  have root (i) : 𝓜.image i ∈ smallPolyRoots (σ r) (range (C.affinePoint x)) :=
    𝓜.image_mem_smallPolyRoots hX (by omega) i
  let E := adjoin k (range 𝓜.image)
  obtain ⟨_, degree⟩ : FiniteDimensional k E ∧ Module.finrank k E ≤ σ (r + 1) :=
    finrank_adjoin_range_le (range_subset_iff.2 fun i ↦ ⟨⟨_, rational i⟩, rfl⟩) (by simpa) root
  let k' := E.restrictScalars ℚ
  have : NumberField k' := .of_module_finite k E
  have rational' (i) : C.affinePoint x i ∈ k' := E.algebraMap_mem ⟨_, rational i⟩
  have below (i) : 𝓜.image i ∈ k' := subset_adjoin k _ ⟨i, rfl⟩
  have one_le : 1 ≤ H := (σ.one_le_cast t).trans top
  have card_le : Fintype.card (Fin d) ≤ σ r := by simpa using by (focus (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)
  have height : affineAbsLogHeight 𝓜.image ≤ σ (r + 5) * H := calc
    _ ≤ σ (r + 2) * (affineAbsLogHeight (C.affinePoint x) + 1) :=
      affineAbsLogHeight_le_of_mem_smallPolyRoots card_le root fun i ↦
        k.isAlgebraic_of_finiteDimensional (rational i)
    _ ≤ σ (r + 2) * (σ r * H + H) := by grw [low, one_le]
    _ = σ (r + 2) * (σ r + 1) * H := by ring
    _ ≤ σ (r + 5) * H := mul_le_mul_of_nonneg_right (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact GrowthScale.one_le_cast _ _); positivity)) (by positivity)
  let B := Fin d → Fin (σ (r + 8))
  have ne (i) : 𝓜.image i ≠ 0 := 𝓜.toSpecialization_ne_zero (𝓜.algebraicIndependent.ne_zero i)
    (mem_smallPolyRoots_of_mem (mem_range_self i)) (q := 0) (by omega)
  have small_orders : OutsideFewPlaces (H / σ (r + 6)) fun w ↦ w.v.RamificationLE k' (σ (r + 5)) →
      (∀ i, 𝓜.image i ∈ w.v.ring) → ∃ a : B, ∀ i, HasOrder w.v k' (𝓜.image i) (a i) :=
    outsideFewPlaces_exists_hasOrders below height ne (by positivity) (by (focus (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  let P (a : B) (w : PadicPlace.WithPrime) := w.v.RamificationLE k' (σ (r + 10)) →
    𝓜.IsResolvedAt w.v.ring → (∀ i, HasOrder w.v k' (𝓜.image i) (a i)) →
      ¬ C.IsDegenerateAt w.v.ring
  have one_curve (a) : OutsideFewPlaces (H / σ (r + 10)) (P a) :=
    outsideFewPlaces_not_isDegenerateAt_of_hasOrders 𝓜 size unlinked top rational'
      (hd := by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (hX := by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) ht below
      (low := height.trans <| by
        gcongr
        (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
      fun i ↦ by (focus have := ((a i).2.le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have few : Fintype.card B ≤ σ (r + 9) := by simpa [B] using by (focus (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)
  have all_curves : OutsideFewPlaces (H / σ (r + 6)) (∀ a, P a ·) :=
    .forall_of_card_le one_curve (by positivity) few (levels := by omega)
  refine (small_orders.and_of_lt all_curves (by omega)).mono ?_
  rintro w ⟨exists_orders, not_degenerate⟩ ramification resolved
  have ramification' : w.v.RamificationLE k' (σ (r + 5)) :=
    ramification.of_finrank_mul_le (by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
  obtain ⟨a, orders⟩ := exists_orders ramification' resolved.1
  exact not_degenerate a (ramification'.mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))) resolved orders
end PairChart
end UniformizedModel
end

-- Lib.Hermitian.Siegel.Model
section
open Matrix MvPolynomial HermitianDatum NumberField
noncomputable section
namespace Siegel
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]
theorem theta_periodMatrix_mem_growthLE (x : ι ⊕ ι → ℝ) :
    (fun y => (periodMatrix y).theta x 0) ∈ (datum ι).growthLE (Fintype.card ι) := by
  have holomorphic : (datum ι).IsHolomorphic fun y => (periodMatrix y).theta x 0 := by
    refine .of_differentiableOn fun hs hβ => ?_
    simpa using! SiegelSpace.differentiableOn_weightedTheta 1 x hs
      (isHolomorphic_coord_periodMatrix.analyticOnNhd_comp hβ).differentiableOn
      (differentiableOn_const 0)
  have entry_le {y} (hy : y ∈ (datum ι).domain) (a b) :
      |(periodMatrix y).complexStructure a b| ≤ 2 * ‖y‖ := by
    simpa [complexStructure_periodMatrix hy] using norm_toMatrix_apply_le y a b
  exact mem_growthLE_of_le holomorphic _ fun y hy =>
    ((periodMatrix y).norm_theta_le_thetaMax x).trans
      ((periodMatrix y).thetaMax_le_mul_one_add_pow (c := 2) (norm_nonneg y) (entry_le hy))
omit [NeZero M] in
theorem map_thetaNullStabilizer_le_congruenceSubgroup {N : ℕ} (dvd : N ∣ 2 * M) :
    (thetaNullStabilizer ι M).map symplecticAut ≤ (datum ι).congruenceSubgroup N := by
  rintro _ ⟨γ, hγ, rfl⟩
  exact congruenceSubgroup_anti dvd
    (conjMatrix_map_eq_one (f := Int.castRingHom (ZMod (2 * M))) (SymplecticGroup.isUnit γ) hγ.1)
variable (large : largeThetaLevel (Fintype.card ι) ∣ M)
include large
theorem isBoundary_cuspSupports :
    IsBoundary (fun y => (periodMatrix y).thetaNull M) (datum ι).domain (cuspSupports ι M) := by
  rw [← isEmbedding_periodPoint.isInducing.isBoundary_comp_iff
    (Set.image_univ.trans range_periodPoint)]
  simpa [Function.comp_def] using isBoundary_thetaNull (four_dvd_of_largeThetaLevel_dvd large)
theorem isLocalEmbedding : ChartedSet.IsLocalEmbedding (datum ι).domain (datum ι).harishChandraCoord
    fun y => (periodMatrix y).thetaNull M := by
  refine .of_comp (π := periodPoint ∘ SiegelSpace.coord.invFun)
    (ψ := fun y => (periodMatrix y).coord) ?hθ isHolomorphic_coord_periodMatrix ?hπ ?inverse
    ?immersion
  case hθ => exact fun c => (theta_periodMatrix_mem_growthLE c.toReal).1
  case hπ => exact fun y _ => (analyticAt_periodPoint (periodMatrix y)).differentiableAt
  case inverse => exact fun y hy => by simp [periodPoint_periodMatrix hy]
  case immersion =>
    intro y _
    simpa [Function.comp_def] using (periodMatrix y).isProjectiveImmersionAt_thetaNull
      (four_dvd_of_largeThetaLevel_dvd large)
def model : (datum ι).Model where
  κ := ThetaChar ι M
  θ y := (periodMatrix y).thetaNull M
  Γ := (thetaNullStabilizer ι M).map symplecticAut
  le_congruenceSubgroup := map_thetaNullStabilizer_le_congruenceSubgroup <|
    ((dvd_pow (by decide : 3 ∣ 6) (by positivity)).trans large).mul_left 2
  finiteIndex := ⟨Nat.ne_of_gt (index_map_thetaNullStabilizer Size.absorbs_id
    (le_self_add.trans Size.𝒮.strictMono.le_apply)
    (le_add_self.trans Size.𝒮.strictMono.le_apply)).1⟩
  exists_mem_growthLE := ⟨_, fun c => theta_periodMatrix_mem_growthLE c.toReal⟩
  proportional_iff y hy y' hy' := by
    obtain ⟨⟨τ, rfl⟩, τ', rfl⟩ := range_periodPoint.ge hy, range_periodPoint.ge hy'
    simp only [periodMatrix_periodPoint, Subgroup.mem_map, exists_exists_and_eq_and,
      symplecticAut_smul_periodPoint, isEmbedding_periodPoint.injective.eq_iff, eq_comm (a := τ')]
    exact SiegelSpace.proportional_thetaNull_iff large
  isLocalEmbedding := isLocalEmbedding large
  exists_isSemiproperAt_off_hypersurface :=
    (isBoundary_cuspSupports large).exists_isSemiproperAt_off_hypersurface
end Siegel
end
end
