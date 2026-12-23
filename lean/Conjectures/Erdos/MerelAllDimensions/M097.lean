import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M095

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Ramification.Branch
alias Up0679_funext_iff := funext_iff
section
open UpperHalfPlane LaurentSeries Modular Filter Set IntermediateField MvPolynomial
open Function.Periodic (qParam qParam_ne_zero)
open scoped Manifold Topology Polynomial
namespace LaurentSeries
variable {R S : Type*} [CommRing R] [CommRing S]
theorem rotate_twist_eq_iff {σ : R ≃+* S} {μ : Sˣ} {ζ : Rˣ} {f g : R⸨X⸩} :
    rescale (Units.mapEquiv (σ : R ≃* S) ζ) (twist σ μ f) = twist σ μ g ↔ rescale ζ f = g := by
  simp [HahnSeries.ext_iff, Up0679_funext_iff, ← map_zpow, mul_left_comm (σ _), ← map_mul]
variable {e : ℕ} [NeZero e]
theorem exists_substXPow_eq {u : ℂ⸨X⸩} {ζ : ℂˣ} (primitive : IsPrimitiveRoot ζ e)
    (fixed : rescale ζ u = u) : ∃ g, substXPow e g = u := by
  have bounded : BddBelow (Function.support fun i : ℤ ↦ u.coeff (e * i)) :=
    ⟨u.order / e, fun i ne ↦ Int.ediv_le_of_le_mul (mod_cast NeZero.pos e)
      ((HahnSeries.order_le_of_coeff_ne_zero ne).trans_eq (mul_comm ..))⟩
  refine ⟨.ofSuppBddBelow _ bounded, ?_⟩
  ext j
  obtain zero | ne := eq_or_ne (u.coeff j) 0
  · simp +contextual [coeff_substXPow_eq_ite, Int.mul_ediv_cancel', zero]
  obtain ⟨i, rfl⟩ := (primitive.zpow_eq_one_iff_dvd j).1
    (Units.ext (by simpa [ne] using congr(($fixed).coeff j)))
  simp [coeff_substXPow]
end LaurentSeries
section Puncture
variable {e : ℕ} [NeZero e] {f : ℍ → ℂ} {φ : ℂ⸨X⸩}
theorem Modular.HasQExpansion.norm_coeff_le (hf : HasQExpansion e f φ) {M : ℝ} (le : ∀ τ, ‖f τ‖ ≤ M)
    (n : ℕ) : ‖φ.coeff n‖ ≤ M := by
  have limit : Tendsto (fun r : ℝ ↦ ‖φ.coeff n‖ * r ^ n) (𝓝[<] 1) (𝓝 ‖φ.coeff n‖) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto limit ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with r ⟨pos, lt⟩
  obtain ⟨w, eq⟩ := Complex.exists_qParam_eq (q := r) (Nat.cast_pos.2 (NeZero.pos e))
    (by simpa [abs_of_pos pos]) (mod_cast pos.ne')
  simpa [eq, abs_of_pos pos] using hf.norm_coeff_mul_le (w := w) (fun τ _ ↦ le τ) n
theorem Modular.exists_rescale_eq_iff_exists_vadd {ι : Type} {f f' : ι → ℍ → ℂ} {φ φ' : ι → ℂ⸨X⸩}
    (hf : ∀ a, HasQExpansion e (f a) (φ a)) (hf' : ∀ a, HasQExpansion e (f' a) (φ' a)) :
    (∃ ζ : ℂˣ, ζ ^ e = 1 ∧ ∀ a, rescale ζ (φ a) = φ' a) ↔
      ∃ n : ℕ, ∀ τ a, f a ((n : ℝ) +ᵥ τ) = f' a τ := by
  constructor
  · rintro ⟨ζ, root, eq⟩
    obtain ⟨n, -, ζ_eq⟩ := (Complex.mem_rootsOfUnity e ζ).1 root
    have turn : ζ = qParam e (n : ℝ) := by simp [← ζ_eq, qParam, mul_div_assoc]
    exact ⟨n, fun τ a ↦ congrFun (((hf a).vadd turn).eq (eq a ▸ hf' a)) τ⟩
  · rintro ⟨n, eq⟩
    refine ⟨.mk0 (qParam e (n : ℝ)) (qParam_ne_zero _), ?_,
      fun a ↦ ((hf a).vadd rfl).unique (funext (eq · a) ▸ hf' a)⟩
    ext
    simp [qParam, ← Complex.exp_nat_mul, mul_div_cancel₀, NeZero.ne, mul_comm _ (n : ℂ)]
theorem Modular.HasQExpansion.coeff_zero_eq_of_tendsto (hf : HasQExpansion e f φ) {c : ℂ}
    (limit : Tendsto f atImInfty (𝓝 c)) : φ.coeff 0 = c := by
  obtain ⟨ψ, hψ, regular⟩ := exists_hasQExpansion hf.mdifferentiable hf.vadd_eq (A := 0)
    (by simpa only [zpow_zero, one_mul] using! limit.isBigO_one ℝ)
  exact tendsto_nhds_unique (hf.tendsto_coeff_zero (hψ.unique hf ▸ regular)) limit
end Puncture
section
namespace AffineBranch
end AffineBranch
open AffineBranch
variable {ι : Type} {e : ℕ} {b : ι → ℕ} {t y : ι → ℂ} {E : IntermediateField (adjoin ℚ (Set.range t)) ℂ}
  {φ : E →+* ℂ⸨X⸩}
theorem AlgebraicIndependent.weightedSMul (hy : AlgebraicIndependent ℚ y) (b : ι → ℕ)
    {c : ℚ} (ne : c ≠ 0) : AlgebraicIndependent ℚ (weightedSMul b (c : ℂ) y) := by
  simpa using! hy.polynomial_aeval_of_transcendental (f := fun i ↦ .C (c ^ b i) * .X)
    fun i ↦ Polynomial.transcendental _ (by simp [ne]) (by simp [ne])
theorem AffineBranch.hasQExpansion_weightedSMul [NeZero e] (i : ι) :
    HasQExpansion e (fun τ ↦ weightedSMul b (qParam 1 τ) y i) (.single (e * b i : ℤ) (y i)) := by
  simpa [weightedSMul, mul_comm (y i)] using
    (hasQExpansion_substXPow_iff (one_mul e)).2 (hasQExpansion_single (b i) (y i))
variable (e b y φ) in
def AffineBranch.IsPuiseuxBranch : Prop :=
  ∀ i, φ ⟨t i, Ramification.generator_mem_intermediateField E i⟩ = .single (e * b i : ℤ) (y i)
theorem AffineBranch.zero_le_orderTop_of_mem_integralOver {κ : Type} {x : κ → E}
    (regular : ∀ i, 0 ≤ (φ (x i)).orderTop) {a : E}
    (integral : ↑a ∈ integralOver ℤ (Set.range fun i ↦ (x i : ℂ))) : 0 ≤ (φ a).orderTop := by
  let O := Valued.v.valuationSubring.comap φ
  have mem_iff (a : E) : a ∈ O ↔ 0 ≤ (φ a).orderTop :=
    (le_orderTop_iff_valuation_le (n := 0)).symm
  have mem (i) : x i ∈ O := (mem_iff _).2 (regular i)
  exact (mem_iff a).1 <| Ramification.integralOver_subset (range_subset_iff.2 mem) <|
    (isIntegral_adjoin_range_comp_iff (algebraMap E ℂ).toIntAlgHom Subtype.val_injective).1 integral
theorem AffineBranch.IsPuiseuxBranch.zero_le_orderTop (hφ : IsPuiseuxBranch e b y φ) {a : E}
    (integral : ↑a ∈ integralOver ℤ (Set.range t)) : 0 ≤ (φ a).orderTop :=
  zero_le_orderTop_of_mem_integralOver (x := fun i ↦ ⟨t i, _⟩)
    (fun i ↦ hφ i ▸ (startsWith_single ..).le_orderTop (by simp [mul_nonneg])) integral
theorem AffineBranch.IsPuiseuxBranch.comp (hφ : IsPuiseuxBranch e b y φ)
    {E' : IntermediateField (adjoin ℚ (Set.range t)) ℂ}
    (η : E' →ₐ[adjoin ℚ (Set.range t)] E) : IsPuiseuxBranch e b y (φ.comp η.toRingHom) :=
  fun i ↦ (congrArg φ (η.commutes ⟨t i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩)).trans (hφ i)
theorem AffineBranch.IsPuiseuxBranch.twist (hφ : IsPuiseuxBranch e b y φ) (σ : ℂ →+* ℂ) (μ : ℂˣ) {y' : ι → ℂ}
    (moves : weightedSMul b (μ ^ e : ℂ) (σ ∘ y) = y') :
    IsPuiseuxBranch e b y' ((twist σ μ).comp φ) :=
  fun i ↦ by simp [hφ i, ← moves, weightedSMul, zpow_mul]
theorem AffineBranch.IsPuiseuxBranch.comp_algebraMap_eq {ψ : E →+* ℂ⸨X⸩} (hφ : IsPuiseuxBranch e b y φ)
    (hψ : IsPuiseuxBranch e b y ψ) :
    φ.comp (algebraMap (adjoin ℚ (Set.range t)) E) = ψ.comp (algebraMap (adjoin ℚ (Set.range t)) E) :=
  have eq : (φ.comp (algebraMap (adjoin ℚ (Set.range t)) E)).toRatAlgHom =
      (ψ.comp (algebraMap _ E)).toRatAlgHom :=
    adjoin_algHom_ext ℚ <| by
      rintro _ ⟨i, rfl⟩
      exact (hφ i).trans (hψ i).symm
  congrArg AlgHom.toRingHom eq
theorem AffineBranch.IsPuiseuxBranch.eq_of_apply_eq {ψ : E →+* ℂ⸨X⸩} (hφ : IsPuiseuxBranch e b y φ)
    (hψ : IsPuiseuxBranch e b y ψ) {u : E} (primitive : (adjoin ℚ (Set.range t))⟮u⟯ = ⊤)
    (eq : φ u = ψ u) : φ = ψ :=
  RingHom.eq_of_eqOn_of_field_closure_eq_top congr(($primitive).toSubfield) <| eqOn_union.2
    ⟨forall_mem_range.2 (RingHom.congr_fun (hφ.comp_algebraMap_eq hψ)), by simpa⟩
theorem AffineBranch.finite_and_card_isPuiseuxBranch_le_finrank [FiniteDimensional (adjoin ℚ (Set.range t)) E] :
    Finite {φ : E →+* ℂ⸨X⸩ | IsPuiseuxBranch e b y φ} ∧
      Nat.card {φ : E →+* ℂ⸨X⸩ | IsPuiseuxBranch e b y φ} ≤ Module.finrank
      (adjoin ℚ (Set.range t)) E := by
  obtain _ | ⟨φ₀, hφ₀⟩ := isEmpty_or_nonempty {φ : E →+* ℂ⸨X⸩ | IsPuiseuxBranch e b y φ}
  · exact ⟨inferInstance, by simp⟩
  let K := adjoin ℚ (Set.range t)
  let := (φ₀.comp (algebraMap K E)).toAlgebra
  have := Module.Free.of_divisionRing K E
  let j (φ : {φ : E →+* ℂ⸨X⸩ | IsPuiseuxBranch e b y φ}) : E →ₐ[K] ℂ⸨X⸩ :=
    ⟨φ, RingHom.congr_fun (IsPuiseuxBranch.comp_algebraMap_eq φ.2 hφ₀)⟩
  have injective : Function.Injective j := fun _ _ eq ↦ Subtype.ext congr(($eq).toRingHom)
  exact ⟨.of_injective j injective,
    (Nat.card_le_card_of_injective j injective).trans (card_algHom_le_finrank ..)⟩
theorem AffineBranch.card_le_finrank_of_isPuiseuxBranch [FiniteDimensional (adjoin ℚ (Set.range t)) E]
    {B : Finset (E →+* ℂ⸨X⸩)} (branch : ∀ φ ∈ B, IsPuiseuxBranch e b y φ) :
    B.card ≤ Module.finrank (adjoin ℚ (Set.range t)) E := by
  obtain ⟨finite, card_le⟩ := finite_and_card_isPuiseuxBranch_le_finrank (E := E)
  simpa using (Nat.card_mono finite branch).trans card_le
variable (e) in
theorem Complex.exists_units_pow_eq [NeZero e] {c : ℂ} (ne : c ≠ 0) :
    ∃ μ : ℂˣ, (μ : ℂ) ^ e = c :=
  have ⟨μ, root⟩ := IsAlgClosed.exists_pow_nat_eq c (NeZero.pos e)
  ⟨.mk0 μ (ne_zero_pow (NeZero.ne e) (root.trans_ne ne)), root⟩
theorem AffineBranch.IsPuiseuxBranch.exists_substXPow_eq [NeZero e] [FiniteDimensional (adjoin ℚ (Set.range t)) E]
    (hφ : IsPuiseuxBranch e b y φ) :
    ∃ k ≤ Module.finrank (adjoin ℚ (Set.range t)) E, ∃ (n : ℕ) (_ : NeZero n) (ψ : E →+* ℂ⸨X⸩),
      e = k * n ∧ IsPuiseuxBranch 1 (k • b) y ψ ∧ ∀ a, substXPow n (ψ a) = φ a := by
  let Ω := {φ : E →+* ℂ⸨X⸩ | IsPuiseuxBranch e b y φ}
  obtain ⟨_, card_le⟩ : Finite Ω ∧ Nat.card Ω ≤ _ := finite_and_card_isPuiseuxBranch_le_finrank
  have rotated (ζ : rootsOfUnity e ℂ) (ψ : Ω) : (rescale ζ.1).toRingHom.comp ψ ∈ Ω :=
    ψ.2.twist (.id ℂ) ζ (by simp [(mem_rootsOfUnity' ..).1 ζ.2])
  let _ : MulAction (rootsOfUnity e ℂ) Ω :=
    { smul ζ ψ := ⟨_, rotated ζ ψ⟩
      one_smul ψ := by ext; simp [HSMul.hSMul]
      mul_smul ζ ζ' ψ := by ext; simp [HSMul.hSMul, mul_zpow, mul_assoc] }
  let H := MulAction.stabilizer (rootsOfUnity e ℂ) (⟨φ, hφ⟩ : Ω)
  obtain ⟨⟨ζ, fixes⟩, order⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  let n := Nat.card H
  have primitive : IsPrimitiveRoot ζ.1 n := by
    simpa [n, ← order] using IsPrimitiveRoot.orderOf ζ.1
  have eq : e = H.index * n := (H.index_mul_card.trans (Complex.card_rootsOfUnity e)).symm
  obtain ⟨ψ, hψ : ∀ a, substXPow n (ψ a) = φ a⟩ :=
    RingHom.exists_comp_eq_of_forall_mem_range (substXPow (R := ℂ) n).toRingHom.injective φ
      fun a ↦ LaurentSeries.exists_substXPow_eq primitive congr(($fixes).1 a)
  refine ⟨H.index, by grw [MulAction.index_stabilizer, ncard_le_card, card_le], n, inferInstance,
    ψ, eq, fun i ↦ (substXPow n).injective ?_, hψ⟩
  generalize H.index = k at eq
  simp [hψ, hφ i, eq, mul_assoc, mul_left_comm]
variable [Fintype ι]
theorem RingHom.exists_twist_extension {E : Type} [Field E] [Algebra E ℂ]
    (φ : E →+* ℂ⸨X⸩) (ht : AlgebraicIndependent ℚ t) (hy : AlgebraicIndependent ℚ y) :
    ∃ (σ : ℂ ≃+* ℂ) (ψ : adjoin E (algebraicClosure ℚ ℂ : Set ℂ) →+* ℂ⸨X⸩), σ ∘ t = y ∧
      (∀ a, ψ (algebraMap E _ a) = twist σ.toRingHom 1 (φ a)) ∧
      ∀ c : algebraicClosure ℚ ℂ, ψ ⟨c, subset_adjoin E _ c.2⟩ = .C c := by
  let k := algebraicClosure ℚ ℂ
  let F := adjoin E (k : Set ℂ)
  let C' := algebraMap k ℂ⸨X⸩
  let := φ.toAlgebra
  have splits (c : ℂ) : ((minpoly ℚ c).map (φ.comp (algebraMap ℚ E))).Splits := by
    rw [Subsingleton.elim (φ.comp _) (HahnSeries.C.comp (algebraMap ℚ ℂ)), ← Polynomial.map_map]
    exact (IsAlgClosed.splits _).map _
  obtain ⟨ψ⟩ : Nonempty (F →ₐ[E] ℂ⸨X⸩) := nonempty_algHom_adjoin_of_splits fun c hc ↦
    ⟨.tower_top (R := ℚ) hc, IsIntegral.minpoly_splits_tower_top' hc (splits c)⟩
  let i : k →+* F := (algebraMap k ℂ).codRestrict F fun c ↦ subset_adjoin E _ c.2
  obtain ⟨α, on_k : ∀ c, C' (α c) = ψ (i c)⟩ :=
    Normal.exists_algEquiv_comp_eq ℚ C' (ψ.toRingHom.comp i) (Subsingleton.elim ..)
  obtain ⟨β, undoes : ∀ c : k, β c = α.symm c⟩ :=
    k.exists_algEquiv_extend_of_isAlgebraic (k.val.comp α.symm.toAlgHom)
  obtain ⟨γ, moves⟩ : ∃ γ : Gal(ℂ/k), γ ∘ β ∘ t = y :=
    (ht.map' β.toAlgHom.injective).algebraicClosure.exists_algEquiv_comp_eq hy.algebraicClosure
  let σ := β.toRingEquiv.trans γ.toRingEquiv
  refine ⟨σ, (twist σ.toRingHom 1).comp ψ.toRingHom, moves,
    fun a ↦ congrArg (twist σ.toRingHom 1) (ψ.commutes a), fun c ↦ ?_⟩
  calc twist σ.toRingHom 1 (ψ (i c)) = .C (γ (β (α c))) := by
        simp [← on_k, C', σ, IsScalarTower.algebraMap_apply k ℂ ℂ⸨X⸩, algebraMap_eq_hahnSeriesC]
    _ = .C c := by simpa [undoes] using congrArg _ (γ.commutes c)
variable (E) in
omit [Fintype ι] in
theorem AffineBranch.exists_isPuiseuxBranch [FiniteDimensional (adjoin ℚ (Set.range t)) E]
    (independent : AlgebraicIndependent ℚ t) (b : ι → ℕ) :
    ∃ (e : ℕ) (_ : NeZero e) (φ : E →+* ℂ⸨X⸩), IsPuiseuxBranch e b t φ := by
  let m (i) : ℂ[X] := .monomial (b i) (t i)
  have free : AlgebraicIndependent ℚ m :=
    .of_comp ((Polynomial.aeval (1 : ℂ)).restrictScalars ℚ) (by simpa [m, Function.comp_def])
  let j : ℂ[X] →ₐ[ℂ] meromorphicGerms := Polynomial.aeval meromorphicGerms.param
  have injective : Function.Injective j :=
    transcendental_iff_injective.1 meromorphicGerms.transcendental_param
  obtain ⟨φ, value⟩ := (independent.specializesOver _).exists_algHom_adjoin
    ((free.map' (f := j.restrictScalars ℚ) injective).specializesOver t)
  obtain ⟨N, ψ, above⟩ := meromorphicGerms.exists_comp_algebraMap_eq_expand φ.toRingHom E
  refine ⟨N, inferInstance, meromorphicGerms.val.toRingHom.comp ψ, fun i ↦ ?_⟩
  calc _ = (meromorphicGerms.expand N (φ ⟨t i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩)).val :=
        congr(($above ⟨t i, _⟩).val)
    _ = _ := by
      simp [value, j, m, algebraMap_eq_hahnSeriesC, HahnSeries.single_mul_single, mul_comm]
end
end

-- Lib.Ramification.SmallDisc
section
open AffineBranch Complex Function.Periodic Set Size
open scoped UpperHalfPlane
variable {ι : Type} [Fintype ι] {σ : GrowthScale} {s g : ℕ} {b : ι → ℕ}
omit [Fintype ι] in
theorem Size.PolySizeLE.of_natAbs_coeff_le {P D : MvPolynomial ι ℤ} (small : PolySizeLE g D)
    (le : ∀ α, (P.coeff α).natAbs ≤ (D.coeff α).natAbs) : PolySizeLE g P := by
  have subset : P.support ⊆ D.support := fun α ↦ by grind
  refine ⟨(MvPolynomial.totalDegree_le_of_support_subset subset).trans small.1, ?_⟩
  grw [le, subset, small.2]
theorem Size.PolySizeLE.norm_aeval_weightedSMul_le {P : MvPolynomial ι ℤ} {m : ℕ}
    (small : PolySizeLE g P) (heavy : ∀ α ∈ P.support, m ≤ Finsupp.weight b α) (y : ι → ℂ) {q : ℂ}
    (hq : ‖q‖ ≤ 1) : ‖P.aeval (weightedSMul b q y)‖ ≤ ‖q‖ ^ m * (2 ^ g * (1 + ‖y‖) ^ g) := by
  have norm : (↑(∑ α ∈ P.support, (P.coeff α).natAbs) : ℝ) ≤ 2 ^ g := mod_cast small.2
  grw [← norm, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum, P.aeval_def, P.eval₂_eq]
  refine norm_sum_le_of_le _ fun α hα ↦ ?_
  calc _ = ‖q‖ ^ Finsupp.weight b α * ((P.coeff α).natAbs * ∏ i ∈ α.support, ‖y i‖ ^ α i) := by
        simp [weightedSMul, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
          mul_pow, Finset.prod_mul_distrib, pow_mul', mul_left_comm]
    _ ≤ ‖q‖ ^ m * ((P.coeff α).natAbs * (1 + ‖y‖) ^ α.sum fun _ n ↦ n) := by
        grw [pow_le_pow_of_le_one (norm_nonneg q) hq (heavy α hα), norm_le_pi_norm y,
          le_add_of_nonneg_left (a := ‖y‖) zero_le_one, Finset.prod_pow_eq_pow_sum, Finsupp.sum]
    _ ≤ _ := by
        gcongr
        · simp
        · exact (P.le_totalDegree hα).trans small.1
theorem Size.PolySizeLE.norm_aeval_le {J : MvPolynomial ι ℤ} (small : PolySizeLE g J)
    (y : ι → ℂ) : ‖J.aeval y‖ ≤ 2 ^ g * (1 + ‖y‖) ^ g := by
  simpa using small.norm_aeval_weightedSMul_le (b := 0) (m := 0) (by simp) y norm_one.le
noncomputable def MvPolynomial.dominanceRadius (J : MvPolynomial ι ℤ) (g : ℕ) (y : ι → ℂ) : ℝ :=
  ‖aeval y J‖ / (2 * (2 ^ g * (1 + ‖y‖) ^ g))
theorem Size.PolySizeLE.dominanceRadius_le_one {J : MvPolynomial ι ℤ} (small : PolySizeLE g J)
    (y : ι → ℂ) : J.dominanceRadius g y ≤ 1 :=
  div_le_one_of_le₀ ((small.norm_aeval_le y).trans
    (le_mul_of_one_le_left (by positivity) (by simp))) (by positivity)
theorem MvPolynomial.exists_norm_pow_le_norm_aeval {D : MvPolynomial ι ℤ} (ne : D ≠ 0)
    (small : PolySizeLE g D) (hb : ∀ i, b i ≤ g) :
    ∃ J ≠ 0, PolySizeLE g J ∧ ∀ (y : ι → ℂ) (q : ℂ), ‖q‖ ≤ J.dominanceRadius g y →
      ‖q‖ ^ (g ^ 2 + 1) ≤ ‖aeval (weightedSMul b q y) D‖ := by
  classical
  obtain ⟨μ, mem, least⟩ := D.support.exists_min_image (Finsupp.weight b) (by simpa)
  set n := Finsupp.weight b μ
  have n_le := calc n
    _ = ∑ i ∈ μ.support, μ i * b i := rfl
    _ ≤ (μ.sum fun _ m ↦ m) * g := by grw [hb, ← Finset.sum_mul, Finsupp.sum]
    _ ≤ g ^ 2 := by grw [le_totalDegree mem, small.1, sq]
  let J := weightedHomogeneousComponent b n D
  have J_small : PolySizeLE g J := small.weightedHomogeneousComponent n
  refine ⟨J, ne_zero_iff.2 ⟨μ, by simpa [J, coeff_weightedHomogeneousComponent, n] using mem⟩,
    J_small, fun y q inside ↦ ?_⟩
  have hq : ‖q‖ ≤ 1 := inside.trans (J_small.dominanceRadius_le_one y)
  let G : ℝ := 2 ^ g * (1 + ‖y‖) ^ g
  have main : aeval (weightedSMul b q y) J = q ^ n * aeval y J :=
    (weightedHomogeneousComponent_isWeightedHomogeneous n D).aeval_weightedSMul q y
  have heavy (α) (hα : α ∈ (D - J).support) : n + 1 ≤ Finsupp.weight b α := by
    rw [mem_support_iff, coeff_sub, coeff_weightedHomogeneousComponent] at hα
    grind
  have rest : PolySizeLE g (D - J) := small.of_natAbs_coeff_le fun α ↦ by
    rw [coeff_sub, coeff_weightedHomogeneousComponent]
    grind
  have tail : ‖aeval (weightedSMul b q y) (D - J)‖ ≤ ‖q‖ ^ (n + 1) * G :=
    rest.norm_aeval_weightedSMul_le heavy y hq
  calc ‖q‖ ^ (g ^ 2 + 1) ≤ ‖q‖ ^ (n + 1) := pow_le_pow_of_le_one (norm_nonneg q) hq (by omega)
    _ ≤ ‖q‖ ^ (n + 1) * G := le_mul_of_one_le_right (by positivity) (by bound)
    _ = ‖q‖ ^ n * (‖q‖ * (2 * G)) - ‖q‖ ^ (n + 1) * G := by ring
    _ ≤ ‖aeval (weightedSMul b q y) J‖ - ‖aeval (weightedSMul b q y) (D - J)‖ := by
        grw [main, norm_mul, norm_pow, tail, (le_div_iff₀ (by positivity)).1 inside]
    _ ≤ _ := (norm_sub_le_norm_add ..).trans_eq (by simp)
namespace AffineBranch
variable {y : ι → ℂ} {h : MvPolynomial ι ℤ}
variable (b y) in
noncomputable abbrev monomialDisc (u : ℂ) : ι → ℂ := weightedSMul b (qParam 1 u) y
theorem analyticAt_monomialDisc (u : ℂ) : AnalyticAt ℂ (monomialDisc b y) u :=
  .pi fun i ↦ ((differentiable_qParam.pow (b i)).mul_const (y i)).analyticAt u
theorem norm_weightedSMul_le {q : ℂ} (hq : ‖q‖ ≤ 1) : ‖weightedSMul b q y‖ ≤ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun i ↦ by
    grw [weightedSMul, norm_mul, norm_pow, hq, norm_le_pi_norm y i, one_pow, one_mul]
theorem exists_forall_exhaustion_le (small : PolySizeLE (σ s) h) (ne : h ≠ 0)
    (hb : ∀ i, b i ≤ σ s) : ∃ y, AlgebraicIndependent ℚ y ∧ ∀ u : ℍ,
      h.aeval (monomialDisc b y u) ≠ 0 ∧
        (u.im < 4 → h.exhaustion (monomialDisc b y u) ≤ 2 ^ σ (s + 20)) := by
  set g := σ s
  obtain ⟨J, J_ne, hJ, dominates⟩ : ∃ J ≠ 0, PolySizeLE g J ∧ ∀ y q, ‖q‖ ≤ J.dominanceRadius g y →
      ‖q‖ ^ (g ^ 2 + 1) ≤ ‖h.aeval (weightedSMul b q y)‖ :=
    h.exists_norm_pow_le_norm_aeval ne small hb
  obtain ⟨n, n_le, eval_ne⟩ : ∃ n : ι → ℕ, (∀ i, n i ≤ g) ∧ J.eval (fun i ↦ (n i : ℤ)) ≠ 0 := by
    simpa using J.exists_eval_add_natCast_ne_zero J_ne hJ.1 Nat.cast_injective.injOn 0
  let a (i) := Algebra.ofId ℤ ℂ (n i)
  have a_le : ‖a‖ ≤ g := (pi_norm_le_iff_of_nonneg (by positivity)).2 (by simpa [a])
  have one_le : 1 ≤ ‖J.aeval a‖ := by
    rw [← MvPolynomial.comp_aeval_apply]
    simpa using mod_cast Int.one_le_abs eval_ne
  have isOpen : IsOpen {y : ι → ℂ | ‖y‖ < g + 1 ∧ 1 / 2 < ‖J.aeval y‖} :=
    (isOpen_lt continuous_norm continuous_const).and (isOpen_lt continuous_const (ComplexPoint.continuous_aeval J).norm)
  obtain ⟨y, ⟨near, large⟩, generic⟩ := (dense_setOf_algebraicIndependent ℚ ι).inter_open_nonempty
    _ isOpen ⟨a, a_le.trans_lt (lt_add_one _), one_half_lt_one.trans_le one_le⟩
  let ρ : ℝ := 2 ^ σ (s + 6)
  have le_ρ : 2 * (2 * (2 ^ g * (1 + (g + 1)) ^ g)) ≤ ρ := by
    unfold ρ g
    exact_mod_cast (by (focus (with_reducible apply GrowthScale.mul_le_two_pow); apply GrowthScale.le_two_pow_of_le; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.mul_le_two_pow); apply GrowthScale.le_two_pow_of_le; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.mul_le_two_pow); (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)); (with_reducible apply GrowthScale.pow_le_two_pow); (with_reducible apply GrowthScale.add_le_two_pow); apply GrowthScale.le_two_pow_of_le; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.add_le_two_pow); apply GrowthScale.le_two_pow_of_le; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); apply GrowthScale.le_two_pow_of_le; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
  have inside : ρ⁻¹ ≤ J.dominanceRadius g y := by
    grw [MvPolynomial.dominanceRadius, ← large, near, div_div, one_div, le_ρ]
  have independent : AlgebraicIndependent ℚ (weightedSMul b (ρ : ℂ)⁻¹ y) := by
    simpa [ρ] using AlgebraicIndependent.weightedSMul generic b (c := (2 ^ σ (s + 6))⁻¹) (by simp)
  refine ⟨_, independent, fun u ↦ ?_⟩
  rw [monomialDisc, weightedSMul_weightedSMul, mul_comm]
  set q := (ρ : ℂ)⁻¹ * qParam 1 u
  let E := Real.exp (2 * Real.pi * u.im)
  have q_eq : ‖q‖ = (ρ * E)⁻¹ := by simp [q, ρ, E, norm_qParam, Real.exp_neg, mul_comm]
  have one_le_E : 1 ≤ E := Real.one_le_exp (by positivity [u.im_pos])
  have q_le : ‖q‖ ≤ J.dominanceRadius g y := by grw [q_eq, ← one_le_E, mul_one, inside]
  have le_value : ((ρ * E) ^ (g ^ 2 + 1))⁻¹ ≤ ‖h.aeval (weightedSMul b q y)‖ := by
    simpa only [q_eq, inv_pow] using dominates y q q_le
  refine ⟨norm_pos_iff.1 (le_value.trans_lt' (by positivity)), fun im_lt ↦ ?_⟩
  have E_le := calc E
    _ ≤ Real.exp 32 := Real.exp_le_exp.2 (by nlinarith [Real.pi_le_four, u.im_pos])
    _ ≤ ρ := Real.exp_le_two_pow (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; positivity))
  have point_le : ‖weightedSMul b q y‖ ≤ g + 1 :=
    (norm_weightedSMul_le (q_le.trans (hJ.dominanceRadius_le_one y))).trans near.le
  calc _ ≤ 2 + (g + 1) + (ρ * E) ^ (g ^ 2 + 1) := by
        grw [MvPolynomial.exhaustion, point_le, ← le_value, inv_inv]
    _ ≤ 2 + (g + 1) + (ρ * ρ) ^ (g ^ 2 + 1) := by grw [E_le]
    _ ≤ 2 ^ σ (s + 20) := by
      unfold ρ g
      exact_mod_cast (by (focus (with_reducible apply GrowthScale.add_le_two_pow); (with_reducible apply GrowthScale.add_le_two_pow); apply GrowthScale.le_two_pow_of_le; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.add_le_two_pow); apply GrowthScale.le_two_pow_of_le; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); apply GrowthScale.le_two_pow_of_le; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.pow_le_two_pow); (with_reducible apply GrowthScale.mul_le_two_pow); (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)); (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_dim_of_le_add_two (by omega); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))
end AffineBranch
end

-- Lib.Ramification.SmallSeries
section
open IntermediateField LaurentSeries Module Polynomial Ramification Size
open Set (range mem_range_self)
open scoped PowerSeries
variable {σ : GrowthScale} {g n s : ℕ}
theorem Derivation.iterate_mem_smallPolyRoots {K : Type} [Field K] [CharZero K]
    (D : Derivation ℤ K K) {S : Set K} {a : K} (stable : S.MapsTo D (smallPolyValues (σ s) S))
    (ha : a ∈ smallPolyRoots (σ s) S) (hn : n ≤ σ s) : D^[n] a ∈ smallPolyRoots (σ (s + 36)) S := by
  obtain ⟨p, hp, q, hq, unit, quotient : q * D a = p⟩ :=
    derivation_mem_smallFractions D ha stable
  let T := insert q⁻¹ (insert a S)
  have inv_mem : q⁻¹ ∈ T := .inl rfl
  have on_a : (insert a S).MapsTo D (smallPolyValues (σ (s + 5)) T) := by
    rintro c (rfl | hc)
    · rw [← inv_mul_cancel_left₀ unit.ne_zero (D c), quotient]
      (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply mul_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; assumption; (with_reducible apply mem_smallPolyValues_of_le_of_subset); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; grind))
    · (focus have := (stable hc); open Size in ((try unfold smallPolysOver at *); (with_reducible apply mem_smallPolyValues_of_le_of_subset); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; grind))
  have on_q : D q ∈ smallPolyValues (σ (s + 7)) T := smallPolyValues_mono (by (focus (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) subset_rfl <|
    derivation_mem_smallPolyValues_add D hq (Set.subset_insert ..) on_a
  have maps : T.MapsTo D (smallPolyValues (σ (s + 10)) T) := by
    rintro c (rfl | hc)
    · rw [D.leibniz_inv, smul_eq_mul]
      (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply mul_mem_smallPolyValues); (with_reducible apply neg_mem_smallPolyValues); (with_reducible apply pow_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; assumption; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
    · (focus have := (on_a hc); open Size in ((try unfold smallPolysOver at *); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have iterate : D^[n] a ∈ smallPolyValues (σ (s + 15)) T :=
    smallPolyValues_mono (by (focus (with_reducible apply GrowthScale.add_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) subset_rfl <| iterate_derivation_mem_smallPolyValues maps
      (mem_smallPolyValues_self le_rfl (by simp [T])) Nat.lt_two_pow_self.le
  have inverse : q⁻¹ ∈ smallPolyRoots (σ (s + 16)) (insert a S) := by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply inv_mem_smallPolyRoots); (with_reducible apply mem_smallPolyRoots_of_mem_smallPolyValues); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have over_a : D^[n] a ∈ smallPolyRoots (σ (s + 26)) (insert a S) :=
    mem_smallPolyRoots_insert_trans (mem_smallPolyRoots_of_mem_smallPolyValues iterate) inverse
  exact mem_smallPolyRoots_insert_trans over_a (by (focus open Size in ((with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
namespace AffineBranch
variable {Y : Set ℂ} {u : ℂ⸨X⸩}
instance : CharZero ℂ⸨X⸩ := charZero_of_injective_algebraMap (algebraMap ℂ _).injective
variable (Y) in
noncomputable abbrev arcParameters : Set ℂ⸨X⸩ := insert (.single 1 1) (HahnSeries.C '' Y)
theorem constantCoeff_mem_smallPolyRoots {f : ℂ⟦X⟧}
    (root : ↑f ∈ smallPolyRoots g (arcParameters Y)) :
    f.constantCoeff ∈ smallPolyRoots g Y := by
  let x : Option Unit → ℂ⟦X⟧ := (·.elim .X fun _ ↦ f)
  have relation : HasSmallRelation g (algebraMap ℂ ℂ⟦X⟧ '' Y) x := by
    rw [← hasSmallRelation_map_iff (HahnSeries.ofPowerSeries_injective (Γ := ℤ))]
    refine .of_mem_smallPolyRoots (i := some ()) (smallPolyRoots_mono le_rfl ?_ root)
    exact Set.insert_subset (.inr ⟨none, by simp [x]⟩) (by simp [Set.image_image])
  obtain ⟨W, hW, W_ne, zero⟩ := hasSmallRelation_iff_exists_aeval_eq_zero.1 relation
  obtain ⟨Q, small, ne, n, U, rfl : W = .X none ^ n * (.X none * U + Q.rename some)⟩ :=
    exists_eq_X_pow_mul hW W_ne
  have quotient : .X * U.aeval x + Q.aeval (fun _ ↦ f) = 0 := by
    simpa [x, MvPolynomial.aeval_rename, PowerSeries.X_ne_zero] using! zero
  refine mem_smallPolyRoots_iff_hasSmallRelation.2 ⟨Q, small, ne, ?_⟩
  simpa [MvPolynomial.map_aeval, PowerSeries.algebraMap_eq] using! congr(($quotient).constantCoeff)
theorem coeff_mem_smallPolyRoots (root : u ∈ smallPolyRoots (σ s) (arcParameters Y))
    (regular : 0 ≤ u.orderTop) {m : ℕ} (m_le : m ≤ σ s) :
    u.coeff m ∈ smallPolyRoots (σ (s + 46)) Y := by
  obtain ⟨f, rfl⟩ := exists_eq_coe regular
  let := Ring.toIntAlgebra ℂ⸨X⸩
  let D : Derivation ℤ ℂ⸨X⸩ ℂ⸨X⸩ := derivation.restrictScalars ℤ
  have derivative_root : D^[m] f ∈ smallPolyRoots (σ (s + 36)) (arcParameters Y) := by
    refine D.iterate_mem_smallPolyRoots ?_ root m_le
    rintro _ (rfl | ⟨c, -, rfl⟩) <;>
      simp [D, derivation, one_mem_smallPolyValues, zero_mem_smallPolyValues]
  have commutes : Function.Semiconj (HahnSeries.ofPowerSeries ℤ ℂ) PowerSeries.derivative D :=
    fun g ↦ (derivative_coe g).symm
  rw [← commutes.iterate_right] at derivative_root
  have factorial : (m.factorial : ℂ) ∈ smallPolyValues (σ (s + 35)) Y :=
    natCast_mem_smallPolyValues_of_le_two_pow (by (focus (with_reducible apply GrowthScale.factorial_le_two_pow); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  rw [coeff_coe_powerSeries]
  exact mem_smallPolyRoots_of_mul_eq (constantCoeff_mem_smallPolyRoots derivative_root)
    (mem_smallPolyRoots_of_mem_smallPolyValues factorial) (mod_cast m.factorial_ne_zero)
    (PowerSeries.constantCoeff_iterate_derivative f m).symm
end AffineBranch
end

-- Lib.Ramification.Jung
section
open Set Size IntermediateField MvPolynomial
open scoped Polynomial Pointwise
namespace Ramification
variable {n s : ℕ} {σ : GrowthScale} {W : ValuationSubring ℂ} {φ : ℂ → ℂ} {Θ : Set ℂ}
theorem exists_insert_aeval_subset_closure {h : MvPolynomial (Fin (n + 1)) ℤ}
    (small : PolySizeLE (σ s) h) (hn : n + 2 ≤ σ s) (t₀ : ℂ) (t : Fin n → ℂ) :
    ∃ Φ : Finset ℂ, 0 ∈ Φ ∧ Φ.card ≤ σ (s + 1) ∧ ↑Φ ⊆ smallPolyRoots (σ (s + 1)) (range t) ∧
      insert (aeval (Fin.cons t₀ t) h) (range (Fin.cons t₀ t)) ⊆
        Submonoid.closure (↑Φ ∪ (t₀ - ·) '' Φ) := by
  classical
  let P : ℂ[X] := aeval (Fin.cons .X (Polynomial.C ∘ t)) h
  have P_small : P ∈ smallPolyValues (σ s) (insert .X (Polynomial.C '' range t)) :=
    map_mem_smallPolyValues _ (by simp [mapsTo_range_iff, Fin.forall_fin_succ])
      (mem_smallPolyValues_range_X.2 small)
  let Φ := {0, P.leadingCoeff} ∪ P.roots.toFinset ∪ Finset.univ.image t
  have few : Φ.card ≤ σ (s + 1) := by
    grw [Finset.card_union_le, Finset.card_union_le, Finset.card_le_two, Finset.card_image_le,
      Finset.card_fin, Multiset.toFinset_card_le, P.card_roots',
      natDegree_le_of_mem_smallPolyValues P_small]
    linarith [GrowthScale.add_le hn le_rfl]
  have roots : ↑Φ ⊆ smallPolyRoots (σ (s + 1)) (range t) := by
    simp only [Φ, Finset.coe_union, union_subset_iff, Finset.coe_pair, pair_subset_iff]
    exact ⟨⟨⟨zero_mem_smallPolyRoots,
      mem_smallPolyRoots_of_mem_smallPolyValues (polynomial_coeff_mem_smallPolyValues P_small _)⟩,
      fun a ha ↦ ⟨P, by (focus open Size in ((with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)), by simpa using ha⟩⟩,
      fun a ha ↦ mem_smallPolyRoots_of_mem (by simpa using ha)⟩
  have value : aeval (Fin.cons t₀ t) h = P.eval t₀ := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_aeval, Fin.comp_cons]
    simp [Function.comp_def]
  refine ⟨Φ, by simp [Φ], few, roots, insert_subset ?_
    (.trans (by simp [Φ, insert_subset_iff, range_subset_iff]) Submonoid.subset_closure)⟩
  rw [value, (IsAlgClosed.splits P).eval_eq_prod_roots]
  refine mul_mem (Submonoid.subset_closure (by simp [Φ])) (multiset_prod_mem _
    (Multiset.forall_mem_map_iff.2 fun a root ↦ Submonoid.subset_closure (.inr ⟨a, ?_, rfl⟩)))
  simp [Φ, root, -Polynomial.mem_roots']
theorem cons_mem_smallPolyRoots (hn : n ≤ σ.dim s) {v t : Fin n → ℂ} {t₀ ρ : ℂ}
    (root : ρ ∈ smallPolyRoots (σ s) (range t))
    (change : range v ⊆ smallPolyRoots (σ s) (range t) ∧ range t ⊆ smallPolyRoots (σ s) (range v)) :
    range (Fin.cons (t₀ - ρ) v) ⊆ smallPolyRoots (σ (s + 21)) (range (Fin.cons t₀ t)) ∧
      range (Fin.cons t₀ t) ⊆ smallPolyRoots (σ (s + 21)) (range (Fin.cons (t₀ - ρ) v)) := by
  have raise {S : Set ℂ} (a) : smallPolyRoots (σ s) S ⊆ smallPolyRoots (σ (s + 21)) (insert a S) :=
    smallPolyRoots_mono (σ.mono le_self_add) (subset_insert ..)
  have difference : t₀ - ρ ∈ smallPolyRoots (σ (s + 21)) (insert t₀ (range t)) := by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply sub_mem_smallPolyRoots); refine mem_smallPolyRoots_of_mem ?_; simp [*]; (with_reducible apply mem_smallPolyRoots_of_le_of_subset); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; grind))
  have over_v : ρ ∈ smallPolyRoots (σ (s + 10)) (range v) :=
    mem_smallPolyRoots_trans (finite_range t) (by (focus (with_reducible refine (Set.ncard_range_le_card _).trans ?_); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) root change.2
  have sum : t₀ - ρ + ρ ∈ smallPolyRoots (σ (s + 21)) (insert (t₀ - ρ) (range v)) := add_mem_smallPolyRoots
    (mem_smallPolyRoots_of_mem (by simp)) (smallPolyRoots_mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) (subset_insert ..) over_v)
  simp only [Fin.range_cons, insert_subset_iff]
  exact ⟨⟨difference, change.1.trans (raise _)⟩, by simpa using sum, change.2.trans (raise _)⟩
variable (W φ Θ) in
def Resolves (v : Fin n → ℂ) (A : Set ℂ) : Prop :=
  ∀ ⦃C⦄, IsRingOfGerms W φ Θ C → range v ⊆ C.unitsOrZero → A ∪ (A - A) ⊆ C.unitsOrZero
theorem Resolves.mono {A Θ'} {v : Fin n → ℂ} (resolves : Resolves W φ Θ v A) (le : Θ ⊆ Θ') :
    Resolves W φ Θ' v A := fun _ germs ↦ resolves
  { germs with
    subset_of_isUnramified cover inside := germs.subset_of_isUnramified cover (inside.trans le) }
theorem IsRingOfGerms.subset_unitsOrZero_of_isDiscriminant {C : Subring ℂ}
    (germs : IsRingOfGerms W φ Θ C) {ι : Type} {ξ : ι → ℂ} {t : Fin n → ℂ} {h g}
    (disc : IsDiscriminant t ξ h g) (le : range ξ ⊆ Θ)
    (units : insert (aeval t h) (range t) ⊆ C.unitsOrZero) :
    range ξ ∪ (range ξ - range ξ) ⊆ C.unitsOrZero := by
  obtain ⟨⟨-, inverse⟩, coords⟩ := insert_subset_iff.1 units
  have base : coordinatesOff t h ⊆ C := insert_subset inverse fun _ ha ↦ (coords ha).1
  have mem (i) : ξ i ∈ C := germs.subset_of_isUnramified (disc.isUnramified base) le ⟨i, rfl⟩
  have unit {a} (ha : a ∈ C) (growth : IsIntegralOfGrowth g g t (aeval t h * a⁻¹)) :
      a ∈ C.unitsOrZero :=
    ⟨ha, germs.mem_of_mem_integralOver (inv_mem (subset_adjoin _ _ ha))
      (disc.mem_integralOver base growth)⟩
  rintro _ (⟨i, rfl⟩ | ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩)
  · exact unit (mem i) (disc.mul_inv i)
  · exact unit (sub_mem (mem i) (mem j)) (disc.sub i j 1 fun _ _ ↦ rfl)
variable (φ) in
structure IsResolvingAtlas (g : ℕ) (t : Fin n → ℂ) (A : Set ℂ) (m : ℕ) (𝒱 : Finset (Fin n → ℂ)) :
    Prop where
  mem_Ioc : m ∈ Ioc 0 (2 ^ g)
  card_le : 𝒱.card ≤ g
  small : ∀ v ∈ 𝒱, range v ⊆ smallPolyRoots g (range t) ∧ range t ⊆ smallPolyRoots g (range v)
  exists_resolves (W : ValuationSubring ℂ) (unit : W.valuation m = 1)
    (integral : ∀ i, φ (t i) ∈ W) :
    ∃ v ∈ 𝒱, (∀ i, φ (v i) ∈ W) ∧ Resolves W φ (smallPolyRoots g (range t)) v A
theorem exists_forall_resolves {ι : Type} [Fintype ι] {ξ : ι → ℂ} {t : Fin n → ℂ}
    (few : Fintype.card ι ≤ σ s) (small : range ξ ⊆ smallPolyRoots (σ s) (range t))
    (hn : n ≤ σ.dim s) :
    ∃ m 𝒱, IsResolvingAtlas φ (σ (s + 20 + 42 * n)) t (range ξ) m 𝒱 := by
  induction n generalizing s ι with
    obtain ⟨h, disc : IsDiscriminant t ξ h (σ (s + 20))⟩ :=
      exists_isDiscriminant few (range_subset_iff.1 small)
  | zero =>
    obtain ⟨m, rfl⟩ := C_surjective _ h
    have bound : m.natAbs ∈ Ioc 0 (2 ^ σ (s + 20)) :=
      ⟨by simpa using disc.ne, by simpa only [coeff_zero_C] using disc.polySizeLE.natAbs_coeff_le 0⟩
    refine ⟨m.natAbs, {t}, {
      mem_Ioc := bound
      card_le := σ.one_le _
      small := by simp [range_eq_empty]
      exists_resolves W prime integral := ⟨t, by simp, integral, fun C germs units ↦ ?_⟩ }⟩
    refine germs.subset_unitsOrZero_of_isDiscriminant disc (by (focus open Size in ((with_reducible apply subset_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) (insert_subset ?_ units)
    obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg <;>
      simpa [Subring.unitsOrZero] using germs.natCast_mem prime
  | succ n ih =>
    classical
    cases t using Fin.consCases with | cons t₀ t =>
    replace hn : n ≤ σ.dim s := n.le_succ.trans hn
    obtain ⟨Φ, zero_mem, Φ_few : Φ.card ≤ σ (s + 21), roots, products :
        insert (aeval (Fin.cons t₀ t) h) (range (Fin.cons t₀ t)) ⊆
          Submonoid.closure ((Φ : Set ℂ) ∪ (t₀ - ·) '' Φ)⟩ :=
      exists_insert_aeval_subset_closure disc.polySizeLE (by (focus (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl)) t₀ t
    obtain ⟨m, 𝒱, ⟨m_pos, m_le⟩, card_le, change, serves⟩ :=
      ih (ξ := ((↑) : Φ → ℂ)) (s := s + 21) (by simpa) (by simpa) (by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
    set r := s + 21 + 20 + 42 * n with r_eq
    rw [show s + 20 + 42 * (n + 1) = r + 21 by omega]
    replace roots : ↑Φ ⊆ smallPolyRoots (σ r) (range t) := fun a ha ↦ by (focus have := (roots ha); open Size in ((try unfold smallPolysOver at *); (with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ _ ∈ smallPolyRoots (GrowthScale.size _ t) _) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
    let 𝒱' : Finset (Fin (n + 1) → ℂ) := .image₂ (fun ρ v ↦ Fin.cons (t₀ - ρ) v) Φ 𝒱
    refine ⟨m, 𝒱', {
      mem_Ioc := ⟨m_pos, by (focus open Size in ((with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ _ ≤ 2 ^ GrowthScale.size _ t) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_two_pow_of_le_two_pow); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))⟩
      card_le := (Finset.card_image₂_le ..).trans (by (focus open Size in ((with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ _ ≤ GrowthScale.size _ t) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
      small := Finset.forall_mem_image₂.2 fun ρ hρ v hv ↦
        cons_mem_smallPolyRoots (by (focus open Size in ((with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ _ ≤ GrowthScale.dim _ t) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) (roots hρ) (change v hv)
      exists_resolves W prime integral := ?_ }⟩
    obtain ⟨v, hv, v_integral, resolves⟩ := serves W prime (integral ·.succ)
    obtain ⟨ρ, hρ, nearest⟩ :
        ∃ ρ ∈ Φ, ∀ a ∈ Φ, W.valuation (φ (t₀ - ρ)) ≤ W.valuation (φ (t₀ - a)) :=
      Φ.exists_min_image _ ⟨0, zero_mem⟩
    have first : φ (t₀ - ρ) ∈ W :=
      W.mem_of_valuation_le_one _ ((nearest 0 zero_mem).trans (by simpa using integral 0))
    refine ⟨Fin.cons (t₀ - ρ) v, Finset.mem_image₂_of_mem hρ hv, Fin.cases first v_integral,
      fun C germs units ↦ ?_⟩
    rw [Fin.range_cons, insert_subset_iff] at units
    have apart : ↑Φ ∪ (↑Φ - ↑Φ) ⊆ (C.unitsOrZero : Set ℂ) := by
      simpa using resolves.mono (smallPolyRoots_mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) (by simp)) germs units.2
    have factor (a) (ha : a ∈ Φ) : t₀ - a ∈ C.unitsOrZero := by
      simpa using
        germs.add_mem (apart (.inr (sub_mem_sub hρ ha))) units.1 (by simpa using nearest a ha)
    have generators : ↑Φ ∪ (t₀ - ·) '' Φ ⊆ (C.unitsOrZero : Set ℂ) :=
      union_subset (subset_union_left.trans apart) (image_subset_iff.2 factor)
    exact germs.subset_unitsOrZero_of_isDiscriminant disc (by (focus open Size in ((with_reducible apply subset_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
      (products.trans (Submonoid.closure_le.2 generators))
end Ramification
end
