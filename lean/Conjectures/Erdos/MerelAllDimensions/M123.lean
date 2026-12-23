import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M121
import Conjectures.Erdos.MerelAllDimensions.M122

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Shimura.GaloisOrbit.Families.Main
section
open MvPolynomial NumberField Size
namespace UniformizedModel
variable {Pt : Type} [TopologicalSpace Pt] {M : UniformizedModel Pt}
  {σ : GrowthScale} {b s d : ℕ} {k : IntermediateField ℚ ℂ} {H : ℝ} {x : Bool → Pt}
theorem IsConjugate.self_of_forall_not_isDegenerateAt {w : ValuationSubring ℂ} {τ p q}
    (carries : M.IsConjugate τ p q) (inertial : τ ∈ w.inertia (ℂ ≃+* ℂ))
    (off : ∀ C : M.PairChart (cond · q p), ¬ C.IsDegenerateAt w) :
    M.IsConjugate τ p p ∧ IsOffZeroLocus M.boundary (M.θ p) w := by
  classical
  by_contra fails
  let Interior := IsOffZeroLocus M.boundary (M.θ p) w
  have apart (interior : Interior) (γ : M.Γ) (eq : γ • q = p) : False :=
    have fixes : M.IsConjugate τ p p := by simpa only [eq] using carries.smul γ
    fails ⟨fixes, interior⟩
  obtain ⟨i₀, chart : InChart (M.θ p) i₀ w⟩ :=
    FunctionField.exists_inChart (M.ne_zero p) w
  let C : M.PairChart (cond · q p) :=
    { i₀
      diagonal := decide Interior
      θ_ne_zero := Bool.forall_bool.2 ⟨chart.1, carries.θ_ne_zero chart.1⟩
      smul_ne diagonal := apart (of_decide_eq_true diagonal) }
  exact off C
    { inChart := chart
      exists_inertia := ⟨τ, inertial, carries⟩
      diagonal_iff := decide_eq_true_iff }
namespace LevelLattice.SizeLE
open IntermediateField Module PadicPlace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : M.LevelLattice ι}
  (size : L.SizeLE b) (hb : b ≤ σ.dim s) (hσ : σ.DimAbsorbs (2 ^ ·)) (top : σ (s + 40) ≤ H)
include size hb hσ top
theorem outsideFewPlaces_not_isDegenerateAt [NumberField k]
    (unlinked : ¬ L.HasGaloisDegeneration (x false) (σ (s + 40))) (C : M.PairChart x)
    (hS : ∀ i, C.affinePoint x i ∈ k)
    (low : affineAbsLogHeight (C.affinePoint x) ≤ σ (s + 30) * H) :
    OutsideFewPlaces (H / σ (s + 30)) fun w ↦
      w.v.RamificationLE k (σ (s + 30)) → ¬ C.IsDegenerateAt w.v.ring := by
  set c := 5000 * b ^ 2 + 300 with c_eq
  let n := 2 * (b + 1)
  let t := (c + 42 * n + 82) * (n + 1)
  obtain ⟨υ, le_inner : ∀ r, σ (s + 30) ≤ υ r, inner_le : ∀ r ≤ σ.dim (s + 30), υ r ≤ σ (s + 40)⟩ :=
    hσ.exists_growthScale_between_levels (s + 30)
  have t_le : υ t ≤ σ (s + 40) := inner_le t (by unfold t n c; (focus (with_reducible apply GrowthScale.DimAbsorbs.mul_le_dim_add_two ‹_›); (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.DimAbsorbs.mul_le_dim_add_two ‹_›); (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.DimAbsorbs.pow_le_dim_add_three ‹_›); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.DimAbsorbs.mul_le_dim_add_two ‹_›); (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.DimAbsorbs.mul_le_dim_add_two ‹_›); exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.DimAbsorbs.mul_le_dim_add_two ‹_›); exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); exact GrowthScale.le_dim_of_le_add_two (by omega)))
  have last : υ t ≤ H := top.trans' (mod_cast t_le)
  have nonneg : 0 ≤ H := (υ t).cast_nonneg.trans last
  obtain ⟨r, lt : n < r, r_le : r + 30 + c ≤ t, d, d_le : d ≤ n,
      𝒮 : Finset (SmallVarietyThrough _ d (υ (r + 30)) (υ (r + 30 + c))), few : 𝒮.card ≤ υ r,
      resolved : OutsideFewPlaces (H / υ r) fun w ↦
        (∀ i, C.affinePoint x i ∈ w.v.ring) → ∃ 𝓜 ∈ 𝒮, 𝓜.IsResolvedAt w.v.ring⟩ :=
    exists_outsideFewPlaces_isResolvedAt (C.affinePoint x) size.card_pair_le le_rfl last
  have below : υ (r + 30 + c) ≤ σ (s + 40) := (υ.mono r_le).trans t_le
  have unlinked' : ¬ L.HasGaloisDegeneration (x false) (υ (r + 30 + c)) :=
    fun link ↦ unlinked (link.mono below)
  have d_le' : d ≤ υ.dim (r + 30) := υ.le_dim_of_le_add_two (by omega)
  have low' : affineAbsLogHeight (C.affinePoint x) ≤ υ (r + 30) * H := by grw [low, le_inner]
  have each (𝓜 : 𝒮) : OutsideFewPlaces (H / υ (r + 30)) fun w ↦ w.v.RamificationLE k (υ (r + 30)) →
      𝓜.1.IsResolvedAt w.v.ring → ¬ C.IsDegenerateAt w.v.ring :=
    C.outsideFewPlaces_not_isDegenerateAt_of_isResolvedAt 𝓜.1 size unlinked'
      (top := by grw [below, top]) hS d_le' le_rfl (ht := by omega) low'
  have all : OutsideFewPlaces (H / υ r) fun w ↦ ∀ 𝓜 : 𝒮, w.v.RamificationLE k (υ (r + 30)) →
      𝓜.1.IsResolvedAt w.v.ring → ¬ C.IsDegenerateAt w.v.ring :=
    .forall_of_card_le each nonneg (q := r) (by simpa) (levels := by omega)
  have mass : H / υ n ≤ H / σ (s + 30) :=
    div_le_div_of_nonneg_left nonneg (σ.cast_pos _) (mod_cast le_inner n)
  refine ((resolved.and_of_lt all lt).trans_le mass).mono
    fun w ⟨some_resolved, none_degenerate⟩ ramification degenerate ↦ ?_
  obtain ⟨𝓜, mem, resolved_at⟩ := some_resolved degenerate.integral
  exact none_degenerate ⟨𝓜, mem⟩ (ramification.mono (le_inner _)) resolved_at degenerate
section
variable {p : Pt} (low : absLogHeight (M.θ p) ≤ H)
  (unlinked : ¬ L.HasGaloisDegeneration p (σ (s + 40)))
  {K : IntermediateField ℚ ℂ} [NumberField K] (ζ_mem : M.ζ ∈ K)
  {E : IntermediateField K ℂ} [FiniteDimensional K E] (hp : HasRatiosIn E (M.θ p))
  (degree_le : finrank K E ≤ σ (s + 20))
include low unlinked ζ_mem hp degree_le
theorem outsideFewPlaces_not_isDegenerateAt_of_isConjugate {ρ : Gal(ℂ/K)} {q}
    (conjugate : M.IsConjugate ρ p q) (C : M.PairChart (cond · q p)) :
    OutsideFewPlaces (H / σ (s + 30)) fun w ↦
      K ≤ w.v.inertiaField → ¬ C.IsDegenerateAt w.v.ring := by
  let F := E ⊔ E.map ρ.toAlgHom
  have : FiniteDimensional K F := finiteDimensional_sup ..
  have F_le : finrank K F ≤ σ (s + 30) := by
    grw [finrank_sup_le, ← (E.equivMap _).toLinearEquiv.finrank_eq, degree_le]
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
  let k := F.restrictScalars ℚ
  have : NumberField k := .of_module_finite K F
  have ratios : HasRatiosIn k (M.θ p) := hp.mono (le_sup_left (a := E))
  have rational : ∀ c, C.affinePoint (cond · q p) c ∈ k
    | (_, none) => F.algebraMap_mem ⟨_, ζ_mem⟩
    | (false, some i) => ratios i C.i₀
    | (true, some i) => le_sup_right (a := E) ⟨_, hp i C.i₀, congrFun (conjugate.comp_ratio _) i⟩
  have height_le : ∀ c, absLogHeight₁ (C.affinePoint (cond · q p) c) ≤ H
    | (_, none) => calc
      absLogHeight₁ M.ζ ≤ 2 * b :=
        absLogHeight₁_le_of_mem_smallPolyRoots_empty size.ζ_mem_smallPolyRoots
      _ ≤ σ (s + 40) := by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity)
      _ ≤ H := top
    | (j, some i) => calc
      absLogHeight₁ (M.ratio C.i₀ (cond j q p) i) = absLogHeight₁ (M.ratio C.i₀ p i) := by
        cases j <;> simp [← conjugate.comp_ratio]
      _ ≤ absLogHeight (M.θ p) := ratios.absLogHeight₁_div_le ..
      _ ≤ H := low
  have pair_le : affineAbsLogHeight (C.affinePoint (cond · q p)) ≤ σ (s + 30) * H :=
    affineAbsLogHeight_le_mul (size.card_pair_le.trans (by (focus (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))) height_le
      ((absLogHeight_nonneg _).trans low)
  exact (size.outsideFewPlaces_not_isDegenerateAt hb hσ top unlinked C rational pair_le).mono
    fun w off unramified ↦
      off ((ramificationLE_one unramified).of_finrank_mul_le (by simpa using F_le))
theorem outsideFewPlaces_hasRatiosIn_inertiaField :
    OutsideFewPlaces (H / σ (s + 20)) fun w ↦ K ≤ w.v.inertiaField →
      HasRatiosIn w.v.inertiaField (M.θ p) ∧ IsOffZeroLocus M.boundary (M.θ p) w.v.ring := by
  choose ρ ρ_eq using fun φ : E →ₐ[K] ℂ ↦ exists_algEquiv_extend_of_isAlgebraic φ
  have fixes (φ) : ρ φ M.ζ = M.ζ := (ρ φ).commutes ⟨_, ζ_mem⟩
  choose q proportional using fun φ ↦ M.exists_proportional (ρ φ) (fixes φ) p
  have conjugate (φ) : M.IsConjugate (ρ φ) p (q φ) := ⟨fixes φ, proportional φ⟩
  let Chart := Σ φ, M.PairChart (cond · (q φ) p)
  have each (C : Chart) : OutsideFewPlaces (H / σ (s + 30)) fun w ↦
      K ≤ w.v.inertiaField → ¬ C.2.IsDegenerateAt w.v.ring :=
    size.outsideFewPlaces_not_isDegenerateAt_of_isConjugate hb hσ top low unlinked ζ_mem hp
      degree_le (conjugate C.1) C.2
  have injective : Function.Injective fun C : Chart ↦ (C.1, C.2.diagonal, some C.2.i₀) := by
    rintro ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ ⟨⟩
    rfl
  have := Fintype.ofInjective _ injective
  have card_le : Fintype.card Chart ≤ σ (s + 23) := by
    grw [Fintype.card_le_of_injective _ injective, Fintype.card_prod, AlgHom.card, degree_le,
      size.card_pair_le]
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))
  refine (OutsideFewPlaces.forall_of_card_le each ((Nat.cast_nonneg _).trans top) card_le
    (levels := by omega)).mono fun w off unramified ↦ ?_
  have fixed (τ : w.v.inertia) :
      M.IsConjugate τ p p ∧ IsOffZeroLocus M.boundary (M.θ p) w.v.ring := by
    let τ' : Gal(ℂ/K) := .ofRingEquiv (f := τ) fun a ↦ unramified a.2 τ
    let φ := τ'.toAlgHom.comp E.val
    obtain ⟨i₀, ne⟩ := Function.ne_iff.1 (M.ne_zero p)
    have image (i) : τ' (M.ratio i₀ p i) = M.ratio i₀ (q φ) i := calc
      _ = ρ φ (M.ratio i₀ p i) := (ρ_eq φ ⟨_, hp i i₀⟩).symm
      _ = _ := congrFun ((conjugate φ).comp_ratio i₀) i
    have moves : M.IsConjugate τ p (q φ) := isConjugate_of_map_ratio ne (unramified ζ_mem τ) image
    exact moves.self_of_forall_not_isDegenerateAt τ.2.mem_inertia (off ⟨φ, ·⟩ unramified)
  exact ⟨fun i i₀ τ ↦ congrFun ((fixed τ).1.comp_ratio i₀) i, (fixed 1).2⟩
end
omit hσ top
variable (szpiro : HasSzpiroBound M.θ b) [NumberField k] {y : Pt} (hy : HasRatiosIn k (M.θ y))
  (degree_le : finrank ℚ k ≤ σ s)
include szpiro hy degree_le
theorem height_le_or_hasGaloisDegeneration (hσ : σ.DimAbsorbs (2 ^ ·)) :
    absLogHeight (M.θ y) ≤ σ (s + 40) ∨ L.HasGaloisDegeneration y (σ (s + 40)) := by
  refine or_iff_not_imp_right.2 fun unlinked ↦ ?_
  let k₀ := sInf {F : IntermediateField ℚ ℂ | HasRatiosIn F (M.θ y)}
  have ratios : HasRatiosIn k₀ (M.θ y) := fun i j ↦ mem_sInf.2 fun _ hF ↦ hF i j
  have le : k₀ ≤ k := sInf_le hy
  have : NumberField k₀ := numberField_of_le le
  have d_le : finrank ℚ k₀ ≤ σ (s + 1) := (finrank_le_of_le_right le).trans (by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  let K := adjoin ℚ (({M.ζ} : Finset ℂ) : Set ℂ)
  have ζ_small : M.ζ ∈ smallPolyRoots (σ s) ∅ :=
    smallPolyRoots_mono (by (focus (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) subset_rfl size.ζ_mem_smallPolyRoots
  obtain ⟨_, K_le : finrank ℚ K ≤ σ (s + 1), discr_le : (discr K).natAbs ≤ 2 ^ σ (s + 10)⟩ :=
    exists_finrank_adjoin_le_and_discr_le (T := {M.ζ}) (size.pos.trans_le hb) (by simpa)
  let E := extendScalars (le_sup_left : K ≤ K ⊔ k)
  have : NumberField E := inferInstanceAs (NumberField (K ⊔ k :))
  have E_le : finrank K E ≤ σ (s + 20) :=
    (finrank_top_le_finrank_of_isScalarTower ℚ K E).trans ((finrank_sup_le K k).trans (by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  by_contra! large
  set h := absLogHeight (M.θ y)
  have relative : OutsideFewPlaces (h / σ (s + 20)) fun w ↦
      K ≤ w.v.inertiaField → k₀ ≤ w.v.inertiaField :=
    (size.outsideFewPlaces_hasRatiosIn_inertiaField hb hσ large.le le_rfl unlinked
      (subset_adjoin _ _ (by simp)) (E := E) (hy.mono (le_sup_right : k ≤ K ⊔ k)) E_le).mono
      fun _ fixes base ↦ sInf_le (fixes base).1
  have log_le : Real.log (discr K).natAbs ≤ σ (s + 10) := by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.log_natCast_le); (with_reducible apply GrowthScale.le_two_pow_of_le_two_pow); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have base : OutsideFewPlaces (h / σ (s + 20)) (K ≤ ·.v.inertiaField) :=
    (OutsideFewPlaces.le_inertiaField K).of_le_size log_le large.le (by omega)
  let B := h / σ (s + 12)
  have few : OutsideFewPlaces B (k₀ ≤ ·.v.inertiaField) :=
    (base.and_of_lt relative (by omega)).mono fun _ ⟨base, imp⟩ ↦ imp base
  have height_le : h ≤ b * degreeDiscrError k₀ b := szpiro k₀ y ratios
  have pos := σ.cast_pos (s + 12)
  have one_le : 1 ≤ B := (one_le_div pos).2 (by grw [← large, σ.mono (by omega : s + 12 ≤ s + 40)])
  have contradiction := calc
    h + 1 ≤ σ (s + 11) * (B + B) := by
      grw [height_le, few.mul_degreeDiscrError_le (by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) d_le, one_le]
    _ = 2 * σ (s + 11) * B := by ring
    _ ≤ σ (s + 12) * B := mul_le_mul_of_nonneg_right (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _))) few.nonneg
    _ = h := mul_div_cancel₀ h pos.ne'
  linarith
end LevelLattice.SizeLE
end UniformizedModel
end

-- New.Shimura.GaloisOrbit.Families.SubHodgeStructure
section
open Matrix Set Filter Topology Metric
noncomputable section
namespace UniformizedModel
variable {Pt ι : Type} [TopologicalSpace Pt] [Fintype ι] [DecidableEq ι] {M : UniformizedModel Pt}
variable (M ι) in
structure HodgeVariation extends M.LevelLattice ι where
  {n : ℕ}
  D : HermitianDatum n
  π : Pt ≃ₜ D.domain
  isHolomorphicMap {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → Pt} {Ω} :
    IsProjectivelyHolomorphicOn M.θ f Ω → D.IsHolomorphicMap ((↑) ∘ π ∘ f) Ω
  K : Pt → Matrix ι ι ℝ
  H : Pt → Matrix ι ι ℝ
  continuous_K : Continuous K
  continuous_H : Continuous H
  posDef p : (H p).PosDef
  equivariant g p : K (g • p) * (φ g).map (↑) = (φ g).map (↑) * K p
  invariant g p : (H (g • p)).gramCols (φ g) = H p
  isHodgeMetricAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → Pt} {Ω z} :
    D.IsHolomorphicMap ((↑) ∘ π ∘ f) Ω → z ∈ Ω → IsHodgeMetricAt 8 (K ∘ f) (H ∘ f) z
  isComparable {c p q} : D.HodgeNormsComparable c (π p) (π q) → IsComparable (c ^ 2) (H p) (H q)
open PairChart FamilyThroughPair Degeneration Size
variable {d X Z N T : ℕ} {x : Bool → Pt} {C : M.PairChart x}
  {𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z}
  {R : C.FamilyThroughPair 𝓜}
namespace HodgeVariation
theorem turn_ne_one (L : M.HodgeVariation ι) (𝔡 : R.Degeneration) (boundary : ¬ C.diagonal) :
    𝔡.turn ≠ 1 := fun one ↦ by
  have holomorphic := L.isHolomorphicMap ((R.point false).isHolomorphicOn 𝔡.isHolomorphicAt)
  obtain ⟨f, hf⟩ := holomorphic.exists_extendsOverPuncture
    (y := L.π ∘ R.point false ∘ 𝔡.branch) (by simp [𝔡.point_vadd_one, one])
  have back : Complex.ExtendsOverPuncture (L.π.symm ∘ f) (R.point false ∘ 𝔡.branch) := by
    simpa [← Function.comp_assoc] using hf.comp L.π.symm.continuous
  exact boundary ((𝔡.exists_extendsOverPuncture_iff false).1 ⟨_, back⟩)
variable (L : M.HodgeVariation ι)
theorem isLatticeMetric (framed : ∀ p, IsFarFromZeroLocus M.boundary (M.θ p) T →
    ∃ a ∈ L.frames, IsComparable N (L.H p) (gramCols 1 a.1)) :
    L.IsLatticeMetric L.H T N where
  continuous := L.continuous_H
  posDef := L.posDef
  invariant := L.invariant
  disc f := fun ⟨hf, chart⟩ ↦ by
    constructor
    ·
      have disc := L.isHolomorphicMap hf
      have slow (u hu) : IsComparable ((1 + ‖u‖) ^ 8) (L.H (f 0)) (L.H (f u)) :=
        (L.isComparable (disc.hodgeNormsComparable_exp hu)).mono (pow_mul _ 4 2).ge
      use L.K ∘ f, L.H ∘ f, fun _ ↦ L.isHodgeMetricAt disc, slow
      exact fun u _ ↦ .refl (L.posDef (f u)) (by bound)
    ·
      obtain ⟨B, hB, off⟩ := M.isOffZeroLocus (f 0)
      have far : IsFarFromZeroLocus M.boundary (M.θ (f 0)) T :=
        ⟨B, hB, fun j hj ↦ chart j (off j hj).1 0 (by simp)⟩
      exact framed (f 0) far
def hodgeLocalSystem (f : M.Lift R.toCover) : R.p.HodgeLocalSystem R.group ι where
  ρ := (L.ρ ℝ).comp f.monodromy
  K := L.K ∘ f
  H := L.H ∘ f
  k := _
  isHodgeMetricAt q _ := L.isHodgeMetricAt <| L.isHolomorphicMap <|
    f.isHolomorphicOn (R.p.isHolomorphicAt_sheet q)
  invariant γ q := by simpa [f.map_smul] using! L.invariant (f.monodromy γ) (f q)
  integral _ _ _ := ⟨_, rfl⟩
@[simp] theorem hodgeLocalSystem_ρ (f : M.Lift R.toCover) :
    (L.hodgeLocalSystem f).ρ = (L.ρ ℝ).comp f.monodromy := rfl
@[simp] theorem hodgeLocalSystem_K (f : M.Lift R.toCover) (x : R.p.Y) :
    (L.hodgeLocalSystem f).K x = L.K (f x) := rfl
theorem K_partner_sub_K_smul_sub_mem (𝔡 : R.Degeneration) (i q q') :
    L.K (𝔡.partner q) - L.K (𝔡.monodromyQuotient i • R.point false q) -
      (L.K (𝔡.partner q') - L.K (𝔡.monodromyQuotient i • R.point false q')) ∈
        𝔡.monodromyAlgebra (L.ρ ℝ) := by
  let S := L.hodgeLocalSystem ((R.point false).smul (𝔡.monodromyQuotient i))
  let S' := L.hodgeLocalSystem 𝔡.partner
  let V := Submodule.span ℝ (range fun δ ↦ S'.ρ δ * S.ρ δ⁻¹)
  have fixed_part : S'.K q - S'.K q' - (S.K q - S.K q') ∈ V := by
    simpa using S.K_mul_sub_mul_mem_span S' (A := ℝ) 1 q q'
  have V_le : V ≤ (𝔡.monodromyAlgebra (L.ρ ℝ)).toSubmodule :=
    𝔡.span_quotients_le (L.ρ ℝ) i
  rw [sub_sub_sub_comm]
  exact V_le fixed_part
theorem K_monodromyQuotient_smul_sub_mem (𝔡 : R.Degeneration) (boundary : ¬ C.diagonal) (i) :
    L.K (𝔡.monodromyQuotient i • x false) - L.K (x false) ∈ 𝔡.monodromyAlgebra (L.ρ ℝ) := by
  obtain ⟨k, γ⟩ := i
  let δ := γ * 𝔡.localMonodromy ^ k * γ⁻¹
  have own : 𝔡.partner = R.point false := 𝔡.partner_eq boundary
  have loop (q) : 𝔡.monodromyQuotient (k, γ) • R.point false q = R.point false (δ • q) := by
    rw [𝔡.monodromyQuotient_eq boundary, Lift.map_smul]
  let A := 𝔡.monodromyAlgebra (L.ρ ℝ)
  let F := L.hodgeLocalSystem (R.point false)
  have constant (q q') : F.K (δ • q) - F.K q - (F.K (δ • q') - F.K q') ∈ A := by
    have opposite : F.K q' - F.K (δ • q') - (F.K q - F.K (δ • q)) ∈ A := by
      simpa only [own, loop] using! L.K_partner_sub_K_smul_sub_mem 𝔡 (k, γ) q' q
    convert opposite using 1
    abel
  have equivariant (β q) : F.K (β • q) * F.ρ β = F.ρ β * F.K q := by
    simpa [F, Lift.map_smul] using L.equivariant ((R.point false).monodromy β) _
  have zero (q) : L.K (R.point false (δ • q)) - L.K (R.point false q) ∈ A :=
    F.K_smul_sub_mem (W := A.toSubmodule) equivariant constant q
  simpa only [← loop, R.point_base] using zero R.basePoint
theorem exists_K_sub_mem_and_lie_mem (𝔡 : R.Degeneration) :
    (∃ y' ≠ x false, L.K y' - L.K (x false) ∈ 𝔡.monodromyAlgebra (L.ρ ℝ)) ∧
      ∀ z ∈ 𝔡.monodromyAlgebra (L.ρ ℝ), ⁅L.K (x false), z⁆ ∈ 𝔡.monodromyAlgebra (L.ρ ℝ) := by
  let A := 𝔡.monodromyAlgebra (L.ρ ℝ)
  obtain ⟨ne, moved : ∀ i, L.K (𝔡.monodromyQuotient i • x false) - L.K (x false) ∈ A⟩ :=
    𝔡.exists_sub_mem_and_smul_sub_mem A.toSubmodule.isClosed_of_finiteDimensional L.continuous_K
      (constant := L.K_partner_sub_K_smul_sub_mem 𝔡) fun boundary ↦
        ⟨L.turn_ne_one 𝔡 boundary, L.K_monodromyQuotient_smul_sub_mem 𝔡 boundary⟩
  exact ⟨ne, fun z ↦ Algebra.lie_mem_adjoin (fun _ ↦ L.equivariant _ _) moved⟩
end HodgeVariation
end UniformizedModel
end
end

-- New.Shimura.SiegelVariety.Basic
section
open Matrix ProfiniteInt SiegelSpace Filter Topology
noncomputable section
namespace Siegel
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]
  (large : largeThetaLevel (Fintype.card ι) ∣ M)
abbrev thetaNullModel : UniformizedModel (SiegelSpace ι) where
  κ := ThetaChar ι M
  θ := (·.thetaNull M)
  boundary := cuspSupports ι M
  Γ := thetaNullStabilizer ι M
  ζ := thetaRootOfUnity M
  isUniformization := isUniformization_thetaNull large
  isBoundary := isBoundary_thetaNull (four_dvd_of_largeThetaLevel_dvd large)
  isIntegral_ζ := (isPrimitiveRoot_thetaRootOfUnity (M := M)).isIntegral (NeZero.pos _)
  exists_proportional _ fixed τ :=
    have ⟨τ', _, marking, congr⟩ := exists_isMarking_reduce_eq_one
      ((reduce_cyclotomic_eq_one_iff isPrimitiveRoot_thetaRootOfUnity).2 fixed) τ
    ⟨τ', (marking.proportional_thetaNull congr).symm⟩
theorem hasEquationsOfSize_thetaNullModel {σ : GrowthScale} {s} (hσ : σ.Absorbs id)
    (hι : Fintype.card ι ≤ σ s) (hM : M ≤ σ s) :
    (thetaNullModel large).HasEquationsOfSize (σ (s + 150)) where
  card_le := σ.le_size_of_level_le (card_thetaChar_le hσ hι hM) (by omega)
  ζ_mem_smallPolyRoots :=
    Size.mem_smallPolyRoots_of_le (thetaRootOfUnity_mem_smallPolyRoots hM) (by omega)
  isSmallConstructible :=
    isSmallConstructible_thetaNullCone (four_dvd_of_largeThetaLevel_dvd large) hσ hι hM
theorem exists_isMarking_of_isConjugate {σ τ τ'} (h : (thetaNullModel large).IsConjugate σ τ τ') :
    ∃ u, IsMarking σ τ τ' u ∧ u.map (reduce (2 * M)) = 1 ∧ u.map (reduce (2 * 4 ^ 2)) = 1 :=
  have ⟨u, marking, base⟩ := exists_isMarking_of_map_thetaNull large h.map_ζ h.proportional.symm
  ⟨u, marking, base, map_reduce_eq_one_of_dvd
    (mul_dvd_mul_left 2 (two_pow_dvd_of_largeThetaLevel_dvd large (e := 4) (by lia))) base⟩
def periodVariation : (thetaNullModel large).HodgeVariation (ι ⊕ ι) where
  φ := (Submonoid.subtype _).comp (thetaNullStabilizer ι M).subtype
  frames := ⊤
  exists_sublattice := ⟨1, by simp, fun γ ↦ by
    have four : 4 ∣ 2 * M := (four_dvd_of_largeThetaLevel_dvd large).mul_left 2
    simpa using! map_intCast_eq_one_of_dvd four γ.2.1⟩
  IsConjugateMod r _ σ τ τ' :=
    ∃ u, IsMarking σ τ τ' u ∧ u.map (reduce (2 * M)) = 1 ∧ u.map (reduce r) = 1
  D := datum ι
  π := isEmbedding_periodPoint.toHomeomorph.trans (.setCongr range_periodPoint)
  isHolomorphicMap hf := (isLocalEmbedding large).isHolomorphicMap
    { continuousAt z hz := (Homeomorph.continuous _).continuousAt.comp (hf.continuousAt z hz)
      exists_analyticAt := by simpa [Homeomorph.setCongr] using hf.exists_analyticAt }
  K τ := -τ.complexStructure
  H := polarizationForm
  map_eq_one {_ _ γ} h := by
    obtain ⟨u, marking, base, level⟩ := h (Classical.arbitrary _)
    obtain rfl := marking.eq_of_reduce_eq (isMarking_one_smul _ γ.1 :)
      (three_le_two_mul_of_largeThetaLevel_dvd large)
      (base.trans (map_reduce_thetaNullStabilizer γ.2).symm)
    simpa [Function.comp_def] using level
  continuous_K := continuous_complexStructure.neg
  continuous_H := continuous_const.matrix_mul continuous_complexStructure
  posDef := posDef_polarizationForm
  equivariant γ τ := by simpa using! τ.isComplexTorusHom_smul γ.1
  invariant γ τ := τ.polarizationForm_smul γ.1
  isHodgeMetricAt {_ _ _ τ Ω _} (hτ : (datum ι).IsHolomorphicMap (periodPoint ∘ τ) Ω) hz := by
    simpa [toMatrix_periodPoint, smul_smul] using! isPolarizedRep_toMatrix.isHodgeMetricAt hτ hz
  isComparable {c τ τ'}
      (near : (datum ι).HodgeNormsComparable c (periodPoint τ) (periodPoint τ')) := by
    simpa only [mul_toMatrix_periodPoint] using isPolarizedRep_toMatrix.isComparable near
def zeroSection : (thetaNullModel large).ThetaBundleSection ι Unit :=
  have four := four_dvd_of_largeThetaLevel_dvd large
  { τ τ := τ
    point _ := 1
    continuous_τ := continuous_id
    continuous_vector _ := continuous_const
    continuous_central _ := continuous_const
    isMonomialIn B hB := ⟨fun c _ ↦ c.2.raiseLevel M,
      fun τ ↦ ⟨1, by simp [bundleCoord_one, τ.thetaNull_raiseLevel four]⟩,
      by simpa using (hB 0).imp fun _ ↦ And.right⟩
    hasMonomialNulls := hasMonomialNulls_thetaNull four
    exists_isMarking h :=
      (exists_isMarking_of_isConjugate large h).imp fun _ ↦ .imp_right And.right }
theorem hasLevelCovers : (thetaNullModel large).HasLevelCovers
    (periodVariation large).IsConjugateMod (40 * (Fintype.card ι + 1) ^ 2) :=
  (zeroSection large).hasLevelCovers.imp fun _ _ _ _ _ h keeps ↦
    have ⟨u, marking, base, level⟩ := exists_isMarking_of_isConjugate large h
    ⟨u, marking, base, keeps.map_reduce_eq_one marking level⟩
end Siegel
end
end

-- New.Vojta.Inequality.Projective
section
open MvPolynomial NumberField Real Module LogTangent Size Matrix
namespace Vojta
variable {F κ ι : Type} [Field F] [NumberField F] [Fintype κ] [DecidableEq κ] [Fintype ι]
  {y : ι → F} {a : ι} {σ : GrowthScale} {s : ℕ}
variable (ha : y a = 1) {e : κ ↪ ι}
include ha
theorem LogJacobiansLE.canonicalClassHeightLE {S : Set F} {u : κ → ι × ι → F} {A : ℝ}
    (jacobians : LogJacobiansLE F (fun p ↦ y p.2 / y p.1) A u) (hA : 0 ≤ A)
    (tangent : ∀ b, u b ∈ relationTangentSpace (σ (s + 2)) (fun p ↦ y p.2 / y p.1) S)
    (dual : ∀ b i, u b (a, e i) = if b = i then 1 else 0) :
    CanonicalClassHeightLE y S (σ (s + 2)) A e := by
  obtain ⟨γ, finite, average_le, det_le⟩ := jacobians
  set q := fun p : ι × ι ↦ y p.2 / y p.1
  have q_eq : q ∘ (a, ·) = y := funext fun l ↦ by simp [q, ha]
  let v (b l) := u b (a, l)
  have keeps (b) : v b ∈ relationTangentSpace (σ (s + 2)) y S := by
    rw [← q_eq]
    exact comp_mem_relationTangentSpace (tangent b) _
  refine ⟨v, keeps, dual, ?_⟩
  let p (j : ι × ι) := y j.1 * y j.2
  let Δ (I : κ → ι × ι) := (of fun b i ↦ u b (I i) / q (I i)).det
  have minor_eq (I) : frameMinor y v I = (∏ i, p (I i)) * Δ I := by
    rw [← det_mul_row]
    exact congrArg det (Matrix.ext fun b i ↦ wedge_eq_mul_div ha (tangent b) (I i))
  let μ (w : Place F) := log (⨆ l, w.abs (y l))
  have local_le (w : Place F) (I) :
      w.abs (frameMinor y v I) ≤ exp (2 * Fintype.card κ * μ w + γ w) := by
    let δ := torusLocalHeight (q ∘ I) w
    have le : w.abs (Δ I) ≤ exp (γ w + δ) :=
      (det_le I w).le_of_abs_log_le (torusLocalHeight_nonneg _ w) (abs_log_le_torusLocalHeight _ w)
    have coord_le (l) : w.abs (y l) ≤ exp (μ w) := w.abs_le_exp_log_iSup y l
    calc w.abs (frameMinor y v I)
      _ ≤ w.abs (∏ i, p (I i)) * exp (δ + γ w) := by grw [minor_eq, map_mul, le, add_comm]
      _ = (∏ i, w.abs (p (I i)) * exp |log (w.abs (q (I i)))|) * exp (γ w) := by
          simp [δ, torusLocalHeight, exp_add, exp_sum, Finset.prod_mul_distrib, mul_assoc]
      _ ≤ (∏ _i : κ, exp (μ w) ^ 2) * exp (γ w) := by
          gcongr
          exact w.abs_mul_mul_exp_abs_log_div_le (coord_le _) (coord_le _)
      _ = _ := by simp [← exp_nat_mul, exp_add, mul_assoc, mul_left_comm]
  obtain zero | ne_zero := eq_or_ne (frameMinor y v) 0
  · rw [zero, absLogHeight_zero]
    positivity [absLogHeight_nonneg y]
  have hμ : Function.HasFiniteSupport (fun w => 2 * (Fintype.card κ : ℝ) * μ w) :=
    (Place.hasFiniteSupport_log_iSup_abs y).mul_right (fun _ => 2 * (Fintype.card κ : ℝ))
  grw [absLogHeight_le_placeAverage ne_zero local_le (hμ.add finite),
    placeAverage_add hμ finite, placeAverage_const_mul,
    ← absLogHeight_eq_placeAverage, average_le]
theorem canonicalClassHeightLE_of_not_hasSmallRelation (card_ι : Fintype.card ι ≤ 𝒮 s)
    {r : ℕ} (le : s + 44 ≤ r) {H : ℝ}
    (error : degreeDiscrError F (𝒮 r) ≤ H) (large : 𝒮 (r + 60) * H ≤ absLogHeight y)
    (root : ∀ l, y l ∈ smallPolyRoots (𝒮 s) (numbersOfHeightLE F H ∪ .range (y ∘ e)))
    (free : ¬ HasSmallRelation (𝒮 (s + 44)) (numbersOfHeightLE F (absLogHeight y / 𝒮 r)) (y ∘ e)) :
    CanonicalClassHeightLE y (numbersOfHeightLE F H) (𝒮 (s + 12))
      (2 * (absLogHeight y / 𝒮 (s + 12))) e := by
  let q (p : ι × ι) := y p.2 / y p.1
  let c := e.trans (.sectR a ι)
  rw [show y ∘ e = q ∘ c from funext (by simp [q, c, ha])] at root free
  set J := absLogHeight y / 𝒮 (s + 12)
  have nonneg := absLogHeight_nonneg y
  have heights (p) : absLogHeight₁ (q p) ≤ 𝒮 (s + 12) * absLogHeight y := by
    grw [← 𝒮.one_le_cast, one_mul, absLogHeight₁_div_le_absLogHeight]
  have ratio_root (p) :
      q p ∈ smallPolyRoots (𝒮 (s + 12)) (numbersOfHeightLE F H ∪ .range (q ∘ c)) := by
    (focus have := (root p.2); have := (root p.1); open Size in ((try unfold smallPolysOver at *); (with_reducible apply div_mem_smallPolyRoots); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  obtain ⟨u, ℓ, tangent : ∀ b, u b ∈ relationTangentSpace (𝒮 (s + 12)) q (numbersOfHeightLE F H),
      det_ne : (of fun b ↦ u b ∘ c).det ≠ 0, short : ∀ b, IsShort q (ℓ b) (u b),
      total : ∑ b, ℓ b ≤ J⟩ :=
    exists_isShort_det_ne_zero_of_not_hasSmallRelation absorbs_id (count := by (focus simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) le error
      large heights c free ratio_root
  have card_κ : Fintype.card κ ≤ 𝒮 s := (Fintype.card_le_of_embedding e).trans card_ι
  have square_le : (Fintype.card κ ^ 2 : ℝ) ≤ J := (le_div_iff₀ (𝒮.cast_pos _)).2 <| calc
    (Fintype.card κ ^ 2 * 𝒮 (s + 12) : ℝ) ≤ 𝒮 (s + 13) := by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _))
    _ ≤ 𝒮 (r + 60) * H := by
      grw [← error, ← one_le_degreeDiscrError, mul_one, 𝒮.mono (show s + 13 ≤ r + 60 by omega)]
    _ ≤ absLogHeight y := large
  have length_le : ∑ b, ℓ b + Fintype.card κ ^ 2 ≤ 2 * J := by linarith
  have jacobians : LogJacobiansLE F q (2 * J) u := by
    simpa using (isShortOver_self short).logJacobiansLE F (fun φ _ _ _ ↦ φ.commutes _) length_le
  obtain ⟨v, v_mem, dual, v_jacobians : LogJacobiansLE F q (2 * J) v⟩ :=
    jacobians.exists_dual tangent det_ne
  exact v_jacobians.canonicalClassHeightLE ha (by positivity) v_mem dual
end Vojta
end

-- New.Abelian.ThetaBound.Szpiro
section
open NumberField Set Size Vojta
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem Siegel.absLogHeight_thetaNull_le_degreeDiscrError {τ : SiegelSpace ι}
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (ratios : HasRatiosIn L (τ.thetaNull (largeThetaLevel (Fintype.card ι)))) :
    absLogHeight (τ.thetaNull (largeThetaLevel (Fintype.card ι))) ≤
      𝒮 (𝒮 ((Fintype.card ι) + 80)) * degreeDiscrError L (𝒮 (𝒮 ((Fintype.card ι) + 80))) := by
  set M := largeThetaLevel (Fintype.card ι)
  set u := 𝒮 ((Fintype.card ι) + 80)
  set b := 𝒮 u
  have g_le : (Fintype.card ι) ≤ 𝒮 (Fintype.card ι) := 𝒮.strictMono.le_apply
  have M_le : M ≤ 𝒮 ((Fintype.card ι) + 9) := largeThetaLevel_le_growthScale absorbs_id g_le
  obtain ⟨y, a, ha, above⟩ := ratios.exists_proportional (τ.thetaNull_ne_zero dvd_rfl)
  by_contra! high
  rw [above.absLogHeight_eq_of_comp] at high
  set h := absLogHeight y
  have error_pos : 0 < degreeDiscrError L b := one_pos.trans_le (one_le_degreeDiscrError ..)
  have pos : 0 < h := high.trans_le' (by positivity)
  let H (t) := h / 𝒮 (u - t)
  let S (t) := numbersOfHeightLE L (H t)
  have S_mono : Monotone S := fun _ _ le _ low ↦ low.trans <|
    div_le_div_of_nonneg_left pos.le (𝒮.cast_pos _) (mod_cast 𝒮.mono (Nat.sub_le_sub_left le u))
  obtain ⟨t, ⟨lower, upper⟩, m, e, -, root, free⟩ :=
    exists_comp_not_hasSmallRelation 𝒮.mono (𝒮.one_le ((Fintype.card ι) + 40)) S y 1330
      (Fintype.card (ThetaChar ι M)) (mono := S_mono)
  have card : Fintype.card (ThetaChar ι M) ≤ 𝒮 ((Fintype.card ι) + 40) :=
    card_thetaChar_le absorbs_id (by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have room : 2 * (t + 1330) ≤ u := by grw [upper]; (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.mul_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num))
  have raise {i} (le : i ≤ 𝒮 ((Fintype.card ι) + 40)) : i ≤ 𝒮 t := 𝒮.le_size_of_level_le le lower
  let r := u - (t + 1330)
  have le_b (i) : 𝒮 (u - i) ≤ b := 𝒮.mono (u.sub_le i)
  have error : degreeDiscrError L (𝒮 r) ≤ H t := by
    grw [le_div_iff₀' (𝒮.cast_pos _), mul_degreeDiscrError_mono (le_b _) (le_b _), high]
  have one_le : 1 ≤ H t := (one_le_degreeDiscrError ..).trans error
  have below {i} (le : i ≤ u - t) : 𝒮 i * H t ≤ h := by
    grw [𝒮.mono le, mul_div_cancel₀ _ (𝒮.cast_pos _).ne']
  let η := h / 𝒮 (t + 12)
  have vojta : CanonicalClassHeightLE y (S t) (𝒮 (t + 12)) (2 * η) e :=
    canonicalClassHeightLE_of_not_hasSmallRelation ha (raise card)
      (by omega) error (below (by omega))
      root (mt (·.mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) le_rfl) free)
  have arakelov : 5 * h ≤ 2 * (Fintype.card ι) * (2 * η) + 𝒮 (t + 981) * H t := by
    simpa using vojta.mul_absLogHeight_le (n := 0) dvd_rfl ⟨τ, trivial, above⟩ ha
      (raise (by (focus grind only [!Size.size_bounds_at_levels, !Size.dim_bounds_at_levels, !GrowthScale.dim_le_size]))) one_le subset_rfl root (mt (·.mono le_rfl (S_mono le_self_add)) free)
  replace g_le : (Fintype.card ι) ≤ 𝒮 t := raise (by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have first : 2 * (Fintype.card ι) * (2 * η) ≤ h := by
    grw [← mul_assoc, show (2 * (Fintype.card ι) * 2 : ℝ) ≤ 𝒮 (t + 12) by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.cast_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; positivity; (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; positivity),
      mul_div_cancel₀ _ (𝒮.cast_pos _).ne']
  have second : 𝒮 (t + 981) * H t ≤ h := below (by lia)
  have less : 5 * h ≤ 2 * h := by linarith
  linarith
end

-- New.Shimura.SiegelVariety.Bounds
section
open Matrix NumberField Module SiegelSpace
noncomputable section
namespace Siegel
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem exists_isComparable {σ : GrowthScale} {s : ℕ} (g_le : Fintype.card ι ≤ σ.dim s)
    {τ : SiegelSpace ι} (far : IsFarFromZeroLocus (cuspSupports ι (largeThetaLevel (Fintype.card ι))) (τ.thetaNull (largeThetaLevel (Fintype.card ι))) (σ s)) :
    ∃ a ∈ (⊤ : Subgroup (GL _ ℤ)), IsComparable (σ (s + 250)) τ.polarizationForm
      (gramCols 1 a.1) := by
  obtain ⟨δ, reduced⟩ := τ.exists_isReduced_smul
  have entry_le (i j) : |(δ • τ).complexStructure i j| ≤ σ (s + 30) :=
    (reduced.abs_complexStructure_le_of_isFarFromZeroLocus (four_dvd_largeThetaLevel _) g_le
      (by positivity) far i j).trans (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.add_le_cast); (with_reducible exact GrowthScale.one_le_cast _ _); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; positivity))
  let Q := (δ • τ).polarizationForm
  have le (i) : |Q i i| ≤ _ ∧ |Q⁻¹ i i| ≤ _ := abs_polarizationForm_apply_le entry_le i i
  have standard : IsComparable (σ (s + 250)) Q 1 :=
    (δ • τ).posDef_polarizationForm.isComparable_one_of_diag_le_of_inv_diag_le
      (fun i ↦ le_of_abs_le (le i).1) (fun i ↦ le_of_abs_le (le i).2) (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _))) (σ.one_le_cast _)
  exact ⟨(SymplecticGroup.isUnit δ).unit, trivial,
    standard.of_gramCols_eq (τ.polarizationForm_smul δ)⟩
theorem sizeLE_periodVariation :
    (periodVariation (dvd_refl (largeThetaLevel (Fintype.card ι)))).SizeLE (ack 5 (ack 5 (Fintype.card ι + 80))) := by
  let σ := Size.𝒮
  let s := Fintype.card ι + 9
  set b := ack 5 (ack 5 (Fintype.card ι + 80))
  have g_le : Fintype.card ι ≤ σ s := le_self_add.trans σ.strictMono.le_apply
  have hσ : σ.Absorbs id := Size.absorbs_id
  have level_le : (largeThetaLevel (Fintype.card ι)) ≤ σ s := largeThetaLevel_le_growthScale hσ σ.strictMono.le_apply
  have equations : (thetaNullModel (dvd_refl (largeThetaLevel (Fintype.card ι)))).HasEquationsOfSize (σ (s + 150)) :=
    hasEquationsOfSize_thetaNullModel _ hσ g_le level_le
  have size_le : σ (s + 150) ≤ b :=
    ack_mono_right 5 (le_trans (by omega) (Growth.add_le_ack_five _))
  have dim_le : Fintype.card ι ≤ b := size_le.trans' (by (focus open Size in ((with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ _ ≤ GrowthScale.size _ t) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  have rank_le : Fintype.card (ι ⊕ ι) ≤ b := size_le.trans' (by (focus open Size in ((with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ _ ≤ GrowthScale.size _ t) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  have covers_le : 40 * (Fintype.card ι + 1) ^ 2 ≤ b := size_le.trans' (by (focus open Size in ((with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ _ ≤ GrowthScale.size _ t) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; exact GrowthScale.le_dim_of_le_add_two (by omega))))
  refine
    { toHasEquationsOfSize := equations.mono size_le
      rank_le
      hasLevelCovers := (hasLevelCovers dvd_rfl).mono covers_le
      exists_isLatticeMetric σ' s' b_le := ?_ }
  exact ⟨_, (periodVariation (dvd_refl (largeThetaLevel (Fintype.card ι)))).isLatticeMetric fun _ ↦
    exists_isComparable (dim_le.trans b_le)⟩
theorem hasSzpiroBound :
    HasSzpiroBound (thetaNullModel (dvd_refl (largeThetaLevel (Fintype.card ι)))).θ (ack 5 (ack 5 (Fintype.card ι + 80))) :=
  fun _ _ _ ↦ absLogHeight_thetaNull_le_degreeDiscrError
end Siegel
end
end

-- New.Shimura.CMTorsion.Antilinear
section
open Matrix Module SiegelSpace ProfiniteInt
theorem le_of_ack_ack_le {m c g b : ℕ} (le : c ≤ g) (ack_le : ack m (ack m g) ≤ b) : c ≤ b := by
  grw [le, ← ack_le, ← lt_ack_right, ← lt_ack_right]
namespace Siegel
variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : SiegelSpace ι} {σ : GrowthScale} {s M : ℕ}
  [NeZero M] {large : largeThetaLevel (Fintype.card ι) ∣ M}
theorem commute_of_mem_galoisSpan {φ}
    (hφ : IsComplexTorusHom τ.complexStructure τ.complexStructure φ) {z}
    (mem : z ∈ (periodVariation large).galoisSpan τ) : Commute z φ := by
  let L := periodVariation large
  suffices ∀ (r : ℕ) [NeZero r] ⦃g γ⦄, L.IsConjugateMod r g τ (γ⁻¹ • τ) →
      (L.φ γ * φ).map ((↑) : ℤ → ZMod r) = (φ * L.φ γ).map (↑) from
    L.eq_of_mem_galoisSpan mem (F := .mulRight ℤ φ) (G := .mulLeft ℤ φ) this
  rintro r _ g γ ⟨u, marking : IsMarking g τ (γ⁻¹ • τ) u,
    base : u.map (reduce (2 * M)) = 1, level : u.map (reduce r) = 1⟩
  let v := (L.φ γ).map (↑) * u
  have v_marking : IsMarking g τ (γ • γ⁻¹ • τ) v := marking.trans (isMarking_one_smul _ γ.1)
  rw [smul_inv_smul] at v_marking
  have γ_level : ((L.φ γ).map (↑)).map (reduce (2 * M)) = 1 := map_reduce_thetaNullStabilizer γ.2
  have v_level : v.map (reduce (2 * M)) = 1 := by rw [Matrix.map_mul, γ_level, base, mul_one]
  have commute : v * φ.map (↑) = φ.map (↑) * v :=
    v_marking.commute_of_reduce_eq_one (three_le_two_mul_of_largeThetaLevel_dvd large) v_level hφ
  have v_mod : v.map (reduce r) = (L.φ γ).map (↑) := by simp [v, level, Function.comp_def]
  have reduced : (v * φ.map Int.cast).map (reduce r) = (φ.map Int.cast * v).map (reduce r) := by
    rw [commute]
  simpa [map_mul_intCast, v_mod, Function.comp_def] using reduced
theorem mul_mul_mem_centralizer {J z : Matrix ι ι ℝ} (sq : J * J = -1) {A : Set (Matrix ι ι ℝ)}
    (lie_mem : ∀ u ∈ A, u * J - J * u ∈ A) (hz : z ∈ Subalgebra.centralizer ℝ A) :
    J * z * J ∈ Subalgebra.centralizer ℝ A := by
  have derivation {w} (hw : w ∈ Subalgebra.centralizer ℝ A) :
      w * J - J * w ∈ Subalgebra.centralizer ℝ A := fun u hu ↦ by
    linear_combination (norm := noncomm_ring) hw u hu * J - J * hw u hu - hw _ (lie_mem u hu)
  have eq : J * z * J = -z - (2⁻¹ : ℝ) • ((z * J - J * z) * J - J * (z * J - J * z)) := by
    simp only [mul_sub, sub_mul, ← mul_assoc, mul_assoc z, sq, neg_one_mul, mul_neg_one]
    module
  rw [eq]
  exact sub_mem (neg_mem hz) (SMulMemClass.smul_mem _ (derivation (derivation hz)))
theorem exists_isAveragingRing_of_galoisDegeneration
    (card : Fintype.card ((ι ⊕ ι) × (ι ⊕ ι)) ≤ σ.dim s)
    (link : (periodVariation large).HasGaloisDegeneration τ (σ s)) :
    ∃ N ≤ σ (s + 10), ∃ C, τ.IsAveragingRing N C := by
  obtain ⟨𝔡, start, generators, spans⟩ := link
  set J := τ.complexStructure
  let L := periodVariation large
  let T := Set.range (L.φ ∘ 𝔡.monodromyQuotient)
  let A := 𝔡.monodromyAlgebra (L.ρ ℝ)
  obtain ⟨⟨τ', τ'_ne, u_mem⟩, lie_mem⟩ :
      (∃ τ' ≠ τ, J - τ'.complexStructure ∈ A) ∧ ∀ v ∈ A, v * J - J * v ∈ A := by
    simpa [start, L, periodVariation, Ring.lie_def, neg_add_eq_sub]
      using! L.exists_K_sub_mem_and_lie_mem 𝔡
  set u := J - τ'.complexStructure
  have J_mul_mem : J * u ∈ A := by
    have eq : J * u = (2⁻¹ : ℝ) • (u * u - (u * J - J * u)) := by
      simp only [u, J, mul_sub, sub_mul, complexStructure_mul_self]
      module
    rw [eq]
    exact A.smul_mem (sub_mem (mul_mem u_mem u_mem) (lie_mem u u_mem)) _
  let C := Subring.centralizer T
  have mem_C (k : Type) [Field k] [CharZero k] {z} :
      z ∈ C ↔ ∀ v ∈ 𝔡.monodromyAlgebra (L.ρ k), Commute v (z.map (↑)) := by
    rw [mem_centralizer_iff_forall_mem_adjoin k, ← Set.range_comp]
    rfl
  have commute {z} (hz : z ∈ C) : ∀ v ∈ A, Commute v (z.map (↑)) := (mem_C ℝ).1 hz
  have mem (e) (he : IsComplexTorusHom J J e) : e ∈ C :=
    Set.forall_mem_range.2 fun i ↦ commute_of_mem_galoisSpan he (spans i)
  have adjoint_mem (z) (hz : z ∈ C) : (SiegelSpace.symplecticAdjoint z) ∈ C :=
    Set.forall_mem_range.2 fun i ↦ commute_symplecticAdjoint (hz _ ⟨i, rfl⟩)
  have stable (z) (hz : z ∈ C) : J * z.map (↑) * J ∈ spanOver ℤ ℝ C :=
    mem_spanOver_centralizer <| Set.forall_mem_range.2 fun i ↦ mul_mul_mem_centralizer
      τ.complexStructure_mul_self lie_mem (commute hz) _ (Algebra.subset_adjoin ⟨i, rfl⟩)
  have regular := eq_zero_of_forall_trace_mul_eq_zero adjoint_mem stable
  obtain ⟨a, -, S, small, adjoin_eq⟩ := generators.exists_adjoin_eq
  have C_eq : Subring.centralizer S = C := Subring.ext fun z ↦ by
    rw [mem_centralizer_iff_forall_mem_adjoin ℚ, adjoin_eq, mem_C ℚ]
  obtain ⟨N, N_le, den⟩ := exists_hasTraceDenominator_centralizer card small (by rwa [C_eq])
  rw [C_eq] at den
  exact ⟨N, N_le, C, { den with
    le := mem
    stable
    exists_commute := ⟨u, sub_ne_zero.2 (complexStructure_injective.ne τ'_ne.symm),
      fun _ hw ↦ ⟨commute hw u u_mem, commute hw _ J_mul_mem⟩⟩ }⟩
theorem exists_isAveragingRing [Nonempty ι] (reduced : τ.IsReduced) (hσ : σ.DimAbsorbs (2 ^ ·))
    (ack_le : ack 5 (ack 5 (Fintype.card ι + 80)) ≤ σ.dim s)
    (index : (τ.levelStabilizer 1).index ∈ Set.Icc 1 (σ s)) :
    ∃ N ≤ σ (s + 123), ∃ C, τ.IsAveragingRing N C := by
  let M := largeThetaLevel (Fintype.card ι)
  have large : largeThetaLevel (Fintype.card ι) ∣ M := dvd_rfl
  have M_le : M ≤ σ.dim s := (largeThetaLevel_le_ack _).trans <|
    (ack_mono_right 5 ((lt_ack_right ..).le.trans' (by omega))).trans ack_le
  have card_le : Fintype.card ι ≤ σ.dim s := le_of_ack_ack_le (by omega) ack_le
  have few : (τ.levelStabilizer (2 * M ^ 2)).index ∈ Set.Icc 1 (σ (s + 13)) :=
    index_levelStabilizer_mem_Icc_size (r := 5) hσ card_le index (by (focus (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega)))
  let k := τ.fieldOfModuli (2 * M ^ 2)
  obtain ⟨_, degree_le⟩ : NumberField k ∧ Module.finrank ℚ k ≤ σ (s + 13) :=
    numberField_fixedPoints few
  obtain (height_le : NumberField.absLogHeight (τ.thetaNull M) ≤ σ (s + 53)) |
      (link : (periodVariation large).HasGaloisDegeneration τ (σ (s + 53))) :=
    sizeLE_periodVariation.height_le_or_hasGaloisDegeneration
      (σ.le_dim_of_level_le ack_le le_self_add) hasSzpiroBound hasRatiosIn_fieldOfModuli degree_le
      hσ
  ·
    have low : NumberField.absLogHeight (τ.thetaNull 4) ≤ σ (s + 53) :=
      (absLogHeight_thetaNull_four_le (k := k) hasRatiosIn_fieldOfModuli
        (four_dvd_of_largeThetaLevel_dvd large)).trans height_le
    obtain ⟨N, N_le, den⟩ := endomorphism_estimate reduced hσ (by (focus open Size in ((with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ _ ≤ GrowthScale.dim _ t) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
      (index_levelStabilizer_mem_Icc_size (r := 45) hσ card_le index (by (focus exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))) low
    exact ⟨N, N_le, _, { den with
      le := le_rfl
      stable := mul_mul_mem_spanOver_endomorphismRing
      exists_commute := ⟨1, one_ne_zero, fun _ hw ↦ ⟨.one_left _, by simpa using! hw⟩⟩ }⟩
  · obtain ⟨N, N_le, ring⟩ := exists_isAveragingRing_of_galoisDegeneration (by (focus simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.DimAbsorbs.mul_le_dim_add_two ‹_›); (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) link
    exact ⟨N, N_le.trans (σ.mono (by omega)), ring⟩
theorem exists_nsmul_eq_nsmul_of_isAntilinearMod {g : ℕ} (dim_le : Fintype.card ι ≤ g)
    (reduced : τ.IsReduced) (hσ : σ.DimAbsorbs (2 ^ ·)) (ack_le : ack 5 (ack 5 (g + 80)) ≤ σ.dim s)
    (index : (τ.levelStabilizer 1).index ∈ Set.Icc 1 (σ s)) {n φ}
    (hφ : IsAntilinearMod τ.complexStructure n φ) :
    ∃ m ∈ Set.Icc 1 (σ (s + 140 * g)), ∃ y, m • φ = n • y := by
  induction g using Nat.strong_induction_on generalizing ι s φ with | _ g ih => ?_
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact ⟨1, ⟨le_rfl, σ.one_le _⟩, 0, Subsingleton.elim ..⟩
  have ack_le' {c r} (le : c ≤ g + 80) : ack 5 (ack 5 c) ≤ σ.dim (s + r) :=
    σ.le_dim_of_level_le ((ack_mono_right 5 (ack_mono_right 5 le)).trans ack_le) le_self_add
  obtain ⟨N, N_le : N ≤ σ (s + 123), C, ring⟩ :=
    exists_isAveragingRing reduced hσ (ack_le' (r := 0) (by omega)) index
  obtain ⟨q, q_ne, hq : τ.IsProjection q N, y, outer : N ^ 2 • φ = q * φ * q + n • y⟩ :=
    ring.exists_isProjection hφ
  have card_le : Fintype.card ι ≤ σ.dim s := le_of_ack_ack_le (by omega) ack_le
  obtain ⟨d, W, π, reduced', factors : τ.IsPolarizedQuotient W π N, rfl : (SiegelSpace.symplecticAdjoint π) * π = q⟩ :=
    hq.exists_isPolarizedQuotient
  have lt : d < g := by simpa using (factors.card_lt q_ne).trans_le dim_le
  have := NeZero.of_pos hq.pos
  have level_le : τ.levelStabilizer (N * 4) ≤ W.levelStabilizer 4 :=
    factors.levelStabilizer_le (by decide)
  replace index : (τ.levelStabilizer (N * 4)).index ∈ Set.Icc 1 (σ (s + 133)) :=
    index_levelStabilizer_mem_Icc_size (r := 125) hσ card_le index (by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))
  obtain ⟨m, ⟨m_pos, m_le : m ≤ σ (s + 133 + 140 * d)⟩, y',
      inner : m • (π * φ * (SiegelSpace.symplecticAdjoint π)) = n • y'⟩ :=
    ih d lt (Fintype.card_fin d).le reduced' (ack_le' (by omega))
    (Subgroup.index_mem_Icc_of_le (level_le.trans (levelStabilizer_anti (one_dvd 4))) index)
    (hφ.mul_mul factors.hom factors.hom.symplecticAdjoint)
  have le : m * N ^ 2 ≤ σ (s + 133 + 140 * d + 5) := by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ _ ≤ GrowthScale.size _ t) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega)))
  refine ⟨m * N ^ 2, ⟨Nat.mul_pos m_pos (pow_pos hq.pos 2), le.trans (σ.mono (by omega))⟩,
    (SiegelSpace.symplecticAdjoint π) * y' * π + m • y, ?_⟩
  calc (m * N ^ 2) • φ = (SiegelSpace.symplecticAdjoint π) * m • (π * φ * (SiegelSpace.symplecticAdjoint π)) * π + m • n • y := by
        simp only [mul_smul, outer, smul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = _ := by rw [inner, Matrix.mul_smul, Matrix.smul_mul, smul_comm m, smul_add]
end Siegel
end

-- New.Shimura.CMTorsion.Gluing
section
open Matrix Module ProfiniteInt SiegelSpace
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}
theorem AddSubgroup.exists_basis_mul_eq_mul [NeZero n] (D : AddSubgroup (κ → ℤ))
    (multiple : ∀ a, n • a ∈ D) :
    ∃ δ : Matrix κ κ ℤ, δ.det ≠ 0 ∧ (∀ a ∈ D, ∃ b, δ *ᵥ b = a) ∧
      ∀ U U' : Matrix κ κ ProfiniteInt,
        (∀ a ∈ D, ∃ a' ∈ D, MulVecModEq n U a a' ∧ MulVecModEq n U' a a') →
          δ.map (↑) ∣ U' * δ.map (↑) ∧ ∃ W, U * δ.map (↑) = U' * δ.map (↑) + n • W := by
  obtain ⟨δ, range_eq⟩ := exists_range_mulVecLin_eq D.toIntSubmodule
  have dvd_iff {A} : δ ∣ A ↔ ∀ k, A.col k ∈ D := by
    simp only [dvd_def, exists_eq_mul_iff_forall_col_mem, range_eq]
    rfl
  have δ_dvd : δ ∣ n :=
    dvd_iff.2 fun k ↦ by simpa only [← nsmul_one] using! multiple ((1 : Matrix κ κ ℤ).col k)
  have det_ne : δ.det ≠ 0 := det_ne_zero_of_dvd_intCast (NeZero.ne (n : ℤ)) (mod_cast δ_dvd)
  refine ⟨δ, det_ne, range_eq.ge, fun U U' stable ↦ ?_⟩
  let e : Matrix κ κ ℤ →+* Matrix κ κ ProfiniteInt := (Int.castRingHom _).mapMatrix
  change e δ ∣ U' * e δ ∧ ∃ W, U * e δ = U' * e δ + n • W
  choose a mem image image' using fun k ↦ stable _ (dvd_iff.1 dvd_rfl k)
  let A := (of a)ᵀ
  have congruent {V} (image : ∀ k, MulVecModEq n V (δ.col k) (a k)) :
      ∃ C, V * e δ = e A + n • C := by
    refine map_reduce_eq_iff.1 (Matrix.ext fun i k ↦ ?_)
    simpa [e, A, Matrix.mul_apply, mulVec, dotProduct] using congrFun (image k) i
  obtain ⟨C, U_eq : U * e δ = e A + n • C⟩ := congruent image
  obtain ⟨C', U'_eq : U' * e δ = e A + n • C'⟩ := congruent image'
  rw [U_eq, U'_eq]
  refine ⟨?_, C - C', by module⟩
  have dvd_A : e δ ∣ e A := map_dvd e (dvd_iff.2 mem)
  have dvd_n : e δ ∣ n := by simpa using map_dvd e δ_dvd
  simpa using dvd_A.add (dvd_n.mul_right C')
variable {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {H : Subgroup (ℂ ≃+* ℂ)} {σ : GrowthScale}
  {s d : ℕ} (hE : IsRiemannForm j E) (hσ : σ.DimAbsorbs (2 ^ ·))
  (index : H.index ∈ Set.Icc 1 (σ s)) (ack_le : ack 5 (ack 5 (d + 80)) ≤ σ.dim s)
include hE hσ index ack_le
theorem IsRiemannForm.exists_nsmul_eq_nsmul_of_isAntilinearMod
    (card_le : 4 * Fintype.card κ ≤ d) (acts : ∀ g ∈ H, ∃ U, IsTorusMarking g j E j E U) {φ}
    (hφ : IsAntilinearMod j n φ) :
    ∃ N ∈ Set.Icc 1 (σ (s + 140 * d)), ∃ z, N • φ = n • z := by
  obtain ⟨Z⟩ := hE.nonempty_zarhinModel
  have fixes : H ≤ Z.periodMatrix.levelStabilizer 1 := fun g hg ↦ by
    obtain ⟨U, hU⟩ := acts g hg
    obtain ⟨v, hv, -⟩ := Z.exists_isMarking hU
    exact ⟨v, hv, Subsingleton.elim ..⟩
  obtain ⟨N, hN, y, eq : N • (Z.incl * φ * Z.proj) = n • y⟩ :=
    Siegel.exists_nsmul_eq_nsmul_of_isAntilinearMod (by simpa using card_le) Z.isReduced hσ ack_le
      (Subgroup.index_mem_Icc_of_le fixes index)
      (hφ.mul_mul Z.isComplexTorusHom_incl Z.isComplexTorusHom_proj)
  refine ⟨N, hN, Z.proj * y * Z.incl, ?_⟩
  simpa [← Matrix.mul_assoc, Matrix.mul_assoc _ Z.proj, Z.proj_mul_incl, -nsmul_eq_mul] using
    congr(Z.proj * $eq * Z.incl)
theorem IsRiemannForm.exists_exponent_le_of_conj_eq [NeZero n]
    (card_le : 8 * Fintype.card κ ≤ d) {D : AddSubgroup (κ → ℤ)}
    (multiple : ∀ a, n • a ∈ D) (real : ∀ g ∈ H, ∃ U U', IsTorusMarking g j E j E U ∧
      IsTorusMarking (starRingAut * g * starRingAut) j E j E U' ∧ ∀ a ∈ D, ∃ a' ∈ D,
        MulVecModEq n U a a' ∧ MulVecModEq n U' a a') :
    ∃ N ∈ Set.Icc 1 (σ (s + 140 * d)), ∀ a ∈ D, ∃ b, N • a = n • b := by
  obtain ⟨δ, det_ne, spans, stable⟩ := D.exists_basis_mul_eq_mul multiple
  let β : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ := .fromBlocks δ 0 δ n
  have β_ne : β.det ≠ 0 := by simp [β, det_ne, ← diagonal_natCast, NeZero.ne n]
  have injective := (bijective_mulVec_map_intCast β_ne).1
  let j₂ := Matrix.fromBlocks (-j) 0 0 j
  obtain ⟨j₁, hβ : IsComplexTorusHom j₁ j₂ β⟩ := exists_isComplexTorusHom_of_det_ne_zero j₂ β_ne
  let φ : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ := .fromBlocks 0 0 δ n
  let ψ : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ := .fromBlocks 0 0 δ 0
  have ⟨linear, antilinear⟩ :
      IsComplexTorusHom j₂ j₂ (.fromBlocks 0 0 0 n) ∧
        IsComplexTorusHom j₂ (-j₂) (.fromBlocks 0 0 n 0) := by
    simp [IsComplexTorusHom, j₂, fromBlocks_map, fromBlocks_multiply, fromBlocks_neg,
      Matrix.map_natCast,
      diagonal_natCast, Nat.cast_comm]
  have hφ : IsComplexTorusHom j₁ j₁ φ :=
    hβ.of_mul_left injective (by simpa [β, φ, fromBlocks_multiply] using linear.mul hβ)
  have hψ : IsComplexTorusHom j₁ (-j₁) ψ := hβ.neg_complexStructure.of_mul_left injective
    (by simpa [β, ψ, fromBlocks_multiply] using antilinear.mul hβ)
  have congruent : φ = ψ + n • .fromBlocks 0 0 0 1 := by
    simp [φ, ψ, fromBlocks_smul, fromBlocks_add]
  obtain ⟨N, hN, z, divides : N • φ = n • z⟩ := by
    refine ((hE.neg.fromBlocks hE).comap hβ injective).exists_nsmul_eq_nsmul_of_isAntilinearMod
      hσ index ack_le (by grind [Fintype.card_sum]) (fun g hg ↦ ?_)
      ⟨hφ, ψ, _, hψ, congruent⟩
    obtain ⟨U, U', hU, hU', agree⟩ := real g hg
    obtain ⟨⟨V, eq'⟩, W, eq⟩ := stable U U' agree
    refine ⟨.fromBlocks V 0 W U, (hU'.neg_of_conj.fromBlocks hU).comap hβ hβ ?_⟩
    simp [β, fromBlocks_map, fromBlocks_multiply, eq, eq', Matrix.map_natCast, diagonal_natCast,
      Nat.cast_comm]
  have block : N • δ = n • z.toBlocks₂₁ := congrArg toBlocks₂₁ divides
  refine ⟨N, hN, fun a mem ↦ ?_⟩
  obtain ⟨b, rfl⟩ := spans a mem
  exact ⟨z.toBlocks₂₁ *ᵥ b, by rw [← smul_mulVec, block, smul_mulVec]⟩
end
