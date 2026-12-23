import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M067

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Lift.DigitPoint.Basic
section
open NumberField Function Discrete CatZeroCone CatZeroCone.Ultralimit ModP
  DigitProfile Filter Topology
open scoped NNReal RealInnerProductSpace
noncomputable section
variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
namespace FiltrationCone
abbrev concat {κ κ' R : Type} (V : SampleSpace → κ → R) (U : SampleSpace → κ' → R) (o) :=
  Sum.elim (V o) (U o)
variable (A) {κ κ' β : Type} [Fintype κ] [Fintype κ']
  {a b : κ → DigitProfile} {c : κ' → DigitProfile} {V V' : SampleSpace → κ → 𝓞 F}
  {U : SampleSpace → κ' → 𝓞 F} {Z : SampleSpace → β} {ϱ : ℝ≥0}
variable {A} in
def digitPoint (a : κ → DigitProfile) (V : SampleSpace → κ → 𝓞 F) : A :=
  A.nearestLift (A.limitDigitFiltration a V)
instance : IsCentered (A.digitPoint a V) := ⟨Subtype.property _⟩
theorem smul_digitPoint (g : LocalPerm) : g • A.digitPoint a V = A.digitPoint a (g • V) := by
  let move (g : LocalPerm) (ξ : EntropyCone.centered A) : EntropyCone.centered A :=
    ⟨g • ξ.1, EntropyCone.smul_mem_centered g _ ξ.2⟩
  have onto : Surjective (move g) := fun ξ => ⟨move g⁻¹ ξ, by simp [move]⟩
  have embeds := A.isConeEmbedding_reduce_centered
  have nearest_smul (τ) : embeds.nearest (g • τ) = move g (embeds.nearest τ) :=
    embeds.nearest_map τ embeds (isometry_smul _ g) onto (reduce_smul g ·.1)
  rw [digitPoint, digitPoint, ← A.smul_limitDigitFiltration, nearestLift, nearestLift, nearest_smul]
theorem digitPoint_smul (t : ℝ≥0) : A.digitPoint (t • a) V = t • A.digitPoint a V := by
  rw [digitPoint, A.limitDigitFiltration_smul]
  exact congrArg Subtype.val (A.isConeEmbedding_reduce_centered.nearest_smul ..)
theorem digitPoint_zero : A.digitPoint 0 V = 0 := by
  rw [← zero_smul ℝ≥0 (0 : κ → DigitProfile), A.digitPoint_smul, zero_smul]
variable {A} in
theorem dependsOnVar_digitPoint : DependsOnVar (A.digitPoint a V) V := fun g hg => by
  rw [A.smul_digitPoint, hg]
variable {A} in
theorem dependsOnVar_digitPoint_comp {f : β → κ → 𝓞 F} : DependsOnVar (A.digitPoint a (f ∘ Z)) Z :=
  dependsOnVar_digitPoint.mono (.comp_left .rfl f)
theorem digitPoint_comp (e : κ' ↪ κ) (hV : DependsOnFinite V) (zero : ∀ i ∉ Set.range e, a i = 0) :
    A.digitPoint (a ∘ e) (V · ∘ e) = A.digitPoint a V := by
  simp only [digitPoint, A.limitDigitFiltration_comp e hV zero]
section Symmetries
theorem eventually_comap_linearMap_eq {T : (κ → 𝓞 F) →ₗ[𝓞 F] κ → 𝓞 F}
    (det_ne_zero : T.det ≠ 0) (graded : DependsOnHeavier T a a) :
    ∀ᶠ k in stageUltrafilter F, ∃ h, (A.digitFiltrationModP k a).comap (k.linearMap T) h =
      A.digitFiltrationModP k a := by
  filter_upwards [eventually_surjective_linearMap det_ne_zero] with k onto
  exact ⟨.of_surjective_addMonoidHom _ onto,
    CenteredFamily.IsSelfAbsorbing.comap_eq_self_of_leAlong
      (A.digitFiltrationModP_leAlong k graded) _⟩
variable (hV : DependsOnFinite V)
include hV
theorem digitPoint_linearMap {T : (κ → 𝓞 F) →ₗ[𝓞 F] κ → 𝓞 F}
    (det_ne_zero : T.det ≠ 0) (graded : DependsOnHeavier T a a) :
    A.digitPoint a (T ∘ V) = A.digitPoint a V := by
  rw [digitPoint, digitPoint,
    A.limitDigitFiltration_linearMap hV (A.eventually_comap_linearMap_eq det_ne_zero graded)]
variable {A} in
set_option maxHeartbeats 600000 in
theorem digitPoint_smul_right {r : 𝓞 F} (ne : r ≠ 0) :
    A.digitPoint a (r • V) = A.digitPoint a V := by
  let T : (κ → 𝓞 F) →ₗ[𝓞 F] κ → 𝓞 F := r • LinearMap.id
  have det : T.det ≠ 0 := by simp [T, ne]
  have graded : DependsOnHeavier T a a := by
    intro i j hij
    by_cases he : i = j
    · exact he ▸ le_rfl
    · exact (hij (by simp [T, Matrix.one_apply, he])).elim
  have act : r • V = T ∘ V := by
    funext o i
    rfl
  rw [act]
  exact A.digitPoint_linearMap (a := a) (V := V) (T := T) hV det graded
theorem dist_digitPoint_le_mul_sqrt_entropy (hV' : DependsOnFinite V') (le : a ≤ ϱ • 1) :
    dist (A.digitPoint a V) (A.digitPoint a V') ≤ 2 * ϱ * √(entropy (V - V')) := by
  obtain ⟨I, u, u', rfl, rfl⟩ := hV.exists_eq_comp_pattern_and hV'
  have hW := uniform_pattern I
  have limit (u) := A.represents_limitDigitFiltration a u hW
  rw [digitPoint, digitPoint]
  exact (dist_nearestLift_le ..).trans
    (le_of_tendsto' ((limit u).tendsto_dist (limit u')) (A.dist_restrict_apply_le hW le · u u'))
end Symmetries
theorem inner_limitDigitFiltration_le_inner_digitPoint (η) [IsCentered η] :
    ⟪A.limitDigitFiltration a V, A.reduce η⟫ ≤ ⟪A.digitPoint a V, η⟫ := by
  rw [digitPoint]
  exact A.isConeEmbedding_reduce_centered.inner_le_inner_nearest _ ⟨η, IsCentered.mem⟩
theorem inner_reduce_digitPoint :
    ⟪A.limitDigitFiltration a V, A.reduce (A.digitPoint a V)⟫ = ‖A.digitPoint a V‖ ^ 2 := by
  rw [digitPoint]
  exact A.isConeEmbedding_reduce_centered.inner_apply_nearest _
theorem norm_digitPoint_sq_le : ‖A.digitPoint a V‖ ^ 2 ≤ ‖A.limitDigitFiltration a V‖ ^ 2 := by
  rw [digitPoint]
  exact pow_le_pow_left₀ dist_nonneg (A.isConeEmbedding_reduce_centered.norm_nearest_le _) 2
section Bounds
variable (ha : IsCompactlySupported a)
include ha
theorem norm_digitPoint_le : ‖A.digitPoint a V‖ ≤ profileNorm a :=
  Real.le_sqrt_of_sq_le (A.norm_digitPoint_sq_le.trans (A.norm_limitDigitFiltration_sq_le ha))
variable (Z) in
theorem neg_profileMass_le_inner_oppositeInfo (hV : DependsOnFinite V) :
    -profileMass a ≤ ⟪A.limitDigitFiltration a V, A.reduce (oppositeInfo A Z)⟫ := by
  obtain ⟨J, u, rfl⟩ := hV.exists_eq_comp_pattern
  have o_lim : Represents (fun _ => oppositeInfo _ Z) (A.reduce (oppositeInfo A Z)) :=
    reduce_point _
  have τ_lim := A.represents_limitDigitFiltration a u (uniform_pattern J)
  refine ge_of_tendsto (τ_lim.tendsto_inner o_lim) ?_
  filter_upwards [A.eventually_inner_sum_eq ha 1] with k inner_eq
  have mass_eq : ⟪A.digitFiltrationModP k a, 1⟫ = profileMass a := by
    simpa only [SpectralMeasure.piFiltration_one_eq, profileInner_one_right] using inner_eq
  rw [← mass_eq]
  exact CenteredFamily.neg_le_inner_restrict (uniform_pattern J)
variable (Z) in
theorem neg_profileMass_le_inner_digitPoint (hV : DependsOnFinite V) :
    -profileMass a ≤ ⟪A.digitPoint a V, oppositeInfo A Z⟫ :=
  (A.neg_profileMass_le_inner_oppositeInfo Z ha hV).trans
    (A.inner_limitDigitFiltration_le_inner_digitPoint _)
end Bounds
theorem nearestLift_coneAdd_info (indep : Independent Z V) : letI f : A := ϱ • info _ Z
    A.nearestLift ((ConeAdd.coneAdd (A.limitDigitFiltration a V) (A.reduce f))) = (ConeAdd.coneAdd (A.digitPoint a V) f) := by
  set f : A := ϱ • info _ Z
  have hidden : ⟪f, A.digitPoint a V⟫ = ⟪A.reduce f, A.limitDigitFiltration a V⟫ := by
    rw [A.inner_limitDigitFiltration_info indep,
      indep.inner_eq_zero (dependsOnVar_info.nnreal_smul ϱ) dependsOnVar_digitPoint]
  rw [digitPoint] at hidden ⊢
  exact congrArg Subtype.val
    (A.isConeEmbedding_reduce_centered.nearest_coneAdd (y := ⟨f, IsCentered.mem⟩) hidden.le)
variable {A}
theorem hasFullNorm_and_reduce_eq (ha : IsCompactlySupported a) (hV : DependsOnFinite V)
    (long : profileInner a a ≤ ‖A.digitPoint a V‖ ^ 2) :
    A.HasFullNorm a V ∧ A.reduce (A.digitPoint a V) = A.limitDigitFiltration a V := by
  refine ⟨⟨ha, hV, by simpa using long.trans A.norm_digitPoint_sq_le⟩, ?_⟩
  have short : ‖A.limitDigitFiltration a V‖ ≤ ‖A.digitPoint a V‖ :=
    le_of_sq_le_sq ((A.norm_limitDigitFiltration_sq_le ha).trans long) dist_nonneg
  rw [digitPoint] at short ⊢
  exact A.isConeEmbedding_reduce_centered.apply_nearest_of_norm_le short
theorem HasFullNorm.profileInner_le_inner_of_eq_comp (full : A.HasFullNorm a V)
    (hU : DependsOnFinite U) (e : κ → κ') (weights : a = c ∘ e) (eq : V = (U · ∘ e)) :
    profileInner a a ≤ ⟪A.limitDigitFiltration c U, A.limitDigitFiltration a V⟫ := by
  subst weights eq
  have absorbs : A.AbsorbsTranslation (c ∘ e) (U · ∘ e) (A.limitDigitFiltration c U) :=
    (A.absorbsTranslation_limitDigitFiltration hU).of_forall_eq fun i _ => ⟨e i, rfl, rfl⟩
  grw [full.profileInner_le_inner absorbs, inner_comm]
theorem HasFullNorm.profileInner_le_inner_digitPoint (h : A.HasFullNorm a V) {b} {y : A}
    [IsCentered y] (absorbs : A.AbsorbsTranslation b V (A.reduce y)) :
    profileInner a b ≤ ⟪A.digitPoint a V, y⟫ :=
  (h.profileInner_le_inner absorbs).trans (A.inner_limitDigitFiltration_le_inner_digitPoint y)
theorem HasFullNorm.inner_digitPoint_info (h : A.HasFullNorm a V) {γ : Type} {Y : SampleSpace → γ}
    (hY : Uniform Y) (factors : V.FactorsThrough Y) :
    ⟪A.digitPoint a V, info _ Y⟫ = profileMass a := by
  have upper : ⟪A.digitPoint a V, info _ Y⟫ ≤ profileMass a := by
    linarith [hY.isOpposite_oppositeInfo.inner_add_inner_nonpos (A.digitPoint a V),
      A.neg_profileMass_le_inner_digitPoint Y h.isCompactlySupported h.dependsOnFinite]
  have absorbs : A.AbsorbsTranslation 1 V (A.reduce (info _ Y)) := by
    simpa using A.absorbsTranslation_info (ϱ := 1) hY.dependsOnFinite factors (by simp)
  exact upper.antisymm (h.profileInner_le_inner_digitPoint absorbs)
section Limits
variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {b : ι → κ → DigitProfile}
  {b' : κ → DigitProfile} (h : A.HasFullNorm a V) (le : ∀ n, b n ≤ a) (le' : b' ≤ a)
  (lim : ∀ᵐ μ, ∀ k i, Tendsto (b · k i μ) l (𝓝 (b' k i μ)))
include h le le' lim
theorem HasFullNorm.tendsto_limitDigitFiltration :
    Tendsto (fun n => A.limitDigitFiltration (b n) V) l (𝓝 (A.limitDigitFiltration b' V)) := by
  have mixed : Tendsto (fun n => profileInner (b n) b') l (𝓝 (profileInner b' b')) :=
    tendsto_profileInner h.isCompactlySupported le' le (fun _ => le') lim
      (by simp [tendsto_const_nhds])
  have squares : Tendsto (fun n => profileInner (b n) (b n)) l (𝓝 (profileInner b' b')) :=
    tendsto_profileInner h.isCompactlySupported le' le le lim lim
  have dist_eq (n) : dist (A.limitDigitFiltration (b n) V) (A.limitDigitFiltration b' V) =
      √(profileInner (b n) (b n) + profileInner b' b' - 2 * profileInner (b n) b') := by
    simp [← h.inner_limitDigitFiltration, le, le', inner_self, ← dist_sq_eq]
  simpa [tendsto_iff_dist_tendsto_zero (a := A.limitDigitFiltration b' V), dist_eq,
    two_mul (profileInner b' b')] using
    ((squares.add_const (profileInner b' b')).sub (mixed.const_mul 2)).sqrt
theorem HasFullNorm.tendsto_digitPoint :
    Tendsto (fun n => A.digitPoint (b n) V) l (𝓝 (A.digitPoint b' V)) := by
  have continuous : Continuous A.nearestLift :=
    (LipschitzWith.mk_one dist_nearestLift_le).continuous
  simpa only [digitPoint] using! (continuous.tendsto _).comp
    (h.tendsto_limitDigitFiltration le le' lim)
end Limits
end FiltrationCone
end
end

-- New.Lift.DigitPoint.ParabolicDegree
section
open NumberField Function Discrete CatZeroCone CatZeroCone.Ultralimit ModP
  DigitProfile ParabolicBundle Filter FiltrationCone
open scoped NNReal RealInnerProductSpace Topology
noncomputable section
variable {F : Type} [Field F] {κ ι : Type} [Fintype κ] [Fintype ι]
  {P : SpectralMeasure.PolynomialCoords κ} {n : ℕ} {a C : κ → DigitProfile}
  {W : SampleSpace → κ → 𝓞 F} {s : OnePoint (𝓞 F)} {b : ℝ}
namespace ModP.SpectralMeasure.PolynomialCoords
theorem residue_comp_chart [NumberField F] (k : Stage F) {α : Type} (w : α → κ → 𝓞 F) :
    k.residue ∘ P.chart s ∘ w = P.chart (s.map (k.2.toZModPow k.1)) ∘ k.residue ∘ w :=
  funext fun o => P.map_chart (w o) (k.2.toZModPow k.1) s
theorem exists_hasSmallGaps (compact : IsCompactlySupported a) :
    ∃ r > (0 : ℝ≥0), P.HasSmallGaps (r • a) :=
  let ⟨r, pos, le⟩ := exists_smul_le compact
  ⟨r, pos, fun _ j μ pos => le_add_of_nonneg_of_le (by positivity) (le _ j μ pos)⟩
theorem HasSmallGaps.forcesLocalParabolicDegree_smul {r : ℝ≥0} (small : P.HasSmallGaps (r • a)) :
    P.ForcesLocalParabolicDegree a (r • a) (r * profileNorm a ^ 2) := by
  simpa only [profileInner_smul_right, profileNorm_sq] using
    small.forcesLocalParabolicDegree (a := a)
theorem ForcesLocalParabolicDegree.mono {b'} (h : P.ForcesLocalParabolicDegree a C b)
    (le : b' ≤ b) :
    P.ForcesLocalParabolicDegree a C b' :=
  let ⟨C', D, split, small, rises, le'⟩ := h
  ⟨C', D, split, small, rises, le.trans le'⟩
end ModP.SpectralMeasure.PolynomialCoords
namespace FiltrationCone
open SpectralMeasure PolynomialCoords
variable [NumberField F] {A : FiltrationCone F} {y : A} {ε : ℝ≥0}
variable (P a W s y b) in
def IsLocalDegreeCondition (ε : ℝ≥0 := 0) : Prop :=
  ∃ C ξ, IsCompactlySupported C ∧ A.AbsorbsTranslation C (P.chart s ∘ W) ξ ∧
    P.ForcesLocalParabolicDegree a C (b + profileNorm a * dist (A.reduce y) ξ + ε * profileNorm C)
theorem IsLocalDegreeCondition.of_dist_le {y' b'} (h : IsLocalDegreeCondition P a W s b y ε)
    (le : b' + profileNorm a * dist y' y ≤ b) : IsLocalDegreeCondition P a W s b' y' ε := by
  obtain ⟨C, ξ, compact, absorbs, touches⟩ := h
  refine ⟨C, ξ, compact, absorbs, touches.mono ?_⟩
  grw [← le, dist_triangle _ (A.reduce y), A.isConeEmbedding_reduce.isometry.dist_eq, mul_add,
    ← add_assoc]
theorem isLocalDegreeCondition_smul (compact : IsCompactlySupported a)
    (hV : DependsOnFinite (P.chart s ∘ W)) {r : ℝ≥0} (small : P.HasSmallGaps (r • a))
    (le : b ≤ r * (⟪A.limitDigitFiltration a (P.chart s ∘ W), A.reduce y⟫ - ‖y‖ ^ 2 / 2 -
      ε * profileNorm a)) : IsLocalDegreeCondition P a W s b (r • y) ε := by
  set τ := A.limitDigitFiltration a (P.chart s ∘ W)
  have embeds := A.isConeEmbedding_reduce
  have absorbs : A.AbsorbsTranslation (r • a) (P.chart s ∘ W) (r • τ) :=
    (A.absorbsTranslation_limitDigitFiltration hV).smul r
  set N := profileNorm a
  let d := dist (A.reduce y) τ
  have near := calc 2 * N * d
    _ ≤ N ^ 2 + d ^ 2 := two_mul_le_add_sq ..
    _ ≤ N ^ 2 + (‖y‖ ^ 2 + N ^ 2 - 2 * ⟪τ, A.reduce y⟫) := by
        grw [dist_sq_eq, embeds.norm_map, inner_comm, A.norm_limitDigitFiltration_sq_le compact,
          profileNorm_sq]
  have pays := calc b + N * dist (A.reduce (r • y)) (r • τ) + ε * profileNorm (r • a)
    _ = b + N * (r * d) + ε * (r * N) := by rw [profileNorm_smul, embeds.map_smul, dist_smul_smul]
    _ ≤ r * (⟪τ, A.reduce y⟫ - ‖y‖ ^ 2 / 2 + N * d) := by linarith only [le]
    _ ≤ r * N ^ 2 := mul_le_mul_of_nonneg_left (by linarith only [near]) r.2
  exact ⟨r • a, r • τ, compact.smul r, absorbs,
    small.forcesLocalParabolicDegree_smul.mono pays⟩
variable {node : ι → OnePoint (𝓞 F)} {ν : ι ↪ OnePoint F} {u : 𝓞 F}
open CenteredFamily in
theorem exists_leAlong_hnFibreInUnit {k : Stage F} [NeZero k.1]
    (interlaced : P.IsChain Interlaced a) (ha : ∀ x, IsInRange k.2.p k.1.factorial k.1 (a x))
    {ν' : ι ↪ OnePoint (AlgebraicClosure (ZMod k.2.p))} (reduced : ∀ i, ν' i = (node i).map k.2.toResidue)
    {C b : ι → _} (touches : ∀ i, P.ForcesLocalParabolicDegree a (C i) (b i))
    (hC : ∀ i x, IsInRange k.2.p k.1.factorial k.1 (C i x))
    {Θ : Type} [Finite Θ] [Nonempty Θ] {w : Θ → κ → 𝓞 F}
    {z : ι → _} (absorbs : ∀ i,
      LeAlong (k.residue ∘ P.chart (node i) ∘ w) (A.digitFiltrationModP k (C i)) (z i)) (u : 𝓞 F) :
    ∃ m, LeAlong (k.residue ∘ P.chart u ∘ w) m
        (hnFibreInUnit k.1.factorial ν' z (k.2.toResidue u)) ∧
      ∑ i, b i - P.orbitDegreeBound a ≤ ⟪A.digitFiltrationModP k a, m⟫ ∧
        ‖m‖ ≤ ∑ i, profileNorm (C i) := by
  let ρ := OnePoint.map (k.2.toZModPow k.1)
  have point_eq (s) : (ρ s).map ZMod.cast = s.map k.2.toResidue := by
    cases s <;> simp [ρ, PadicIntPoint.cast_toZModPow]
  have nodes (i) : ν' i = (ρ (node i)).map ZMod.cast := by rw [reduced, point_eq]
  simp only [residue_comp_chart] at absorbs ⊢
  let S := A.spectralMeasure k
  let x (i) := P.taylorFlag S (C i) (ρ (node i))
  let g := hnFibreInUnit k.1.factorial ν' x (k.2.toResidue u)
  have flags (i) : LeAlong (k.residue ∘ w) (x i) (z i) :=
    .comap_left (absorbs i) (P.chart (ρ (node i))).toAddMonoidHom _ rfl
  have fibres : LeAlong (k.residue ∘ w) g (hnFibreInUnit k.1.factorial ν' z (k.2.toResidue u)) :=
    .smul (.fibre_hnFiltration _ _ fun i => (flags i).smul _) _
  have degree : ∑ i, b i - P.orbitDegreeBound a ≤ ⟪P.taylorFlag S a (ρ u), g⟫ := by
    simpa only [point_eq, OnePoint.map_some] using
      le_inner_taylorFlag_fibre_hnFiltration interlaced ha nodes touches hC (ρ u)
  have short : ‖g‖ ≤ ∑ i, profileNorm (C i) := by
    simpa [x, norm_piFiltration_eq (hC _)] using norm_hnFibreInUnit_le k.1.factorial ν' x _
  let c : (κ → _) →+ κ → _ := (P.chart (ρ u)).toAddMonoidHom
  have onto : IsBalanced c := .of_bijective (P.chart (ρ u)).bijective
  have larger : ⟪g, P.taylorFlag S a (ρ u)⟫ ≤ ⟪g.map c onto, A.digitFiltrationModP k a⟫ :=
    g.inner_comap_le_inner_map ..
  exact ⟨g.map c onto, fibres.map_left c onto, by grw [degree, inner_comm, larger, inner_comm],
    (IsConeEmbedding.norm_nearest_le ..).trans short⟩
variable (nodes : ∀ i, ν i = (node i).map (algebraMap _ F)) (off : ↑(u : F) ∉ Set.range ν)
  (interlaced : P.IsChain Interlaced a) {y : ι → A} {b : ι → ℝ}
  (loss : A.HasFullNorm a (P.chart u ∘ W) ε)
  (test : ∀ i, IsLocalDegreeCondition P a W (node i) (b i) (y i) ε)
include nodes off interlaced loss test
theorem le_inner_reduce_fibre_hnFiltration : ∑ i, b i - P.orbitDegreeBound a ≤
    ⟪A.limitDigitFiltration a (P.chart u ∘ W), A.reduce ((hnFiltration ν y).fibre (u : F))⟫ := by
  choose C ξ bounded absorbs touches using test
  have compact := loss.isCompactlySupported
  let δ := ∑ i, dist (A.reduce (y i)) (ξ i)
  let r := ∑ i, profileNorm (C i)
  let b' (i) := b i + profileNorm a * dist (A.reduce (y i)) (ξ i) + ε * profileNorm (C i)
  replace touches (i) : P.ForcesLocalParabolicDegree a (C i) (b' i) := touches i
  have sum_eq : ∑ i, b' i = ∑ i, b i + profileNorm a * δ + ε * r := by
    simp only [b', δ, r, Finset.sum_add_distrib, Finset.mul_sum]
  obtain ⟨I, families, reads : (P.chart u ∘ W ∘ ofPattern I) ∘ pattern I = P.chart u ∘ W⟩ :=
    ((eventually_all.2 absorbs).and loss.dependsOnFinite.eventually_comp_pattern).exists
  let w := W ∘ ofPattern I
  replace families (i) : ∃ z : ∀ _, CenteredFamily .., Represents (z · (pattern I)) (ξ i) ∧ ∀ k,
      LeAlong (k.residue ∘ P.chart (node i) ∘ w) (A.digitFiltrationModP k (C i)) (z k) := families i
  choose z limit z_absorbs using families
  have hT : Uniform (pattern I) := uniform_pattern I
  obtain ⟨ν', reduced⟩ := exists_reduced_markedPoints nodes
  set y' := (hnFiltration ν y).fibre (u : F)
  let z' (k : Stage F) := hnFibreInUnit k.1.factorial (ν' k) (z · k) (k.2.toResidue u)
  obtain ⟨ζ, limit', near⟩ : ∃ ζ, Represents (z' · (pattern I)) ζ ∧ dist (A.reduce y') ζ ≤ δ := by
    simpa only [z', CenteredFamily.nnreal_smul_apply,
      CenteredFamily.fibre_hnFiltration_apply _ _ _ hT] using!
      exists_dist_reduce_fibre_hnFiltration_le nodes reduced (b := u) rfl off y limit
  set d := P.orbitDegreeBound a
  have at_stages : ∀ᶠ k in stageUltrafilter F, ∃ m,
      LeAlong (k.residue ∘ P.chart u ∘ w) m (z' k) ∧
      ∑ i, b' i - d ≤ ⟪A.digitFiltrationModP k a, m⟫ ∧ ‖m‖ ≤ r := by
    filter_upwards [reduced, eventually_all.2 fun i => eventually_isInRange (bounded i),
      eventually_isInRange compact, eventually_le_depth F 1] with k reduced hC ha deep
    have : NeZero k.1 := .of_pos deep
    exact exists_leAlong_hnFibreInUnit interlaced ha reduced touches hC (z_absorbs · k) u
  set V := P.chart u ∘ W
  set τ := A.limitDigitFiltration a V
  have descent : ∑ i, b' i - d ≤ ⟪τ, ζ⟫ + ε * r :=
    loss.le_inner_limitDigitFiltration hT reads limit' at_stages
  have moved : ⟪τ, ζ⟫ ≤ ⟪τ, A.reduce y'⟫ + δ * profileNorm a := by
    grw [← A.norm_limitDigitFiltration_le compact]
    simpa only [inner_comm τ] using inner_le_inner_add_of_dist_le near τ
  linarith only [sum_eq, descent, moved]
end FiltrationCone
end
end

-- New.Lift.DigitPoint.Sheets
section
open Function NumberField
noncomputable section
namespace FiltrationCone
variable {κ : Type} (L : Type) [Field L] [NumberField L]
structure SplittingHoms (R κ : Type) [CommRing R] where
  hom : R →+* κ → 𝓞 L
  distinct : Injective fun k x => hom x k
  basis : Module.Basis κ ℤ R
variable {L}
namespace SplittingHoms
instance {R : Type} [CommRing R] : CoeFun (SplittingHoms L R κ) fun _ => R → κ → 𝓞 L :=
  ⟨fun C => C.hom⟩
variable (L) in
def intCoordinates (ι : Type) [Finite ι] : SplittingHoms L (ι → ℤ) ι where
  hom := (Int.castRingHom _).compLeft ι
  distinct i j eq := by
    classical
    simpa [Pi.single_apply, eq_comm] using congrFun eq (Pi.single i 1)
  basis := Pi.basisFun ℤ ι
variable (L) in
theorem exists_forall_smul_single_eq :
    ∃ u : 𝓞 L, ∀ {ι : Type} [DecidableEq ι] (k₀ k : ι × Gal(L/ℚ)),
      letI r : ι → 𝓞 L := Pi.single k₀.1 u
      k.2 • r k.1 = k₀.2 • r k₀.1 → k = k₀ := by
  obtain ⟨u, free, ne⟩ := exists_injective_smul (Set.finite_singleton (0 : L))
  refine ⟨u, fun (i, σ) (j, τ) same => ?_⟩
  obtain rfl : j = i := by_contra fun other =>
    ne (by simpa [other, smul_eq_zero_iff_eq] using same.symm)
  rw [free (by simpa using same : τ • u = σ • u)]
def conjugates (ω : Module.Basis Gal(L/ℚ) ℤ (𝓞 L)) (ι : Type) [Fintype ι] :
    SplittingHoms L (ι → 𝓞 L) (ι × Gal(L/ℚ)) where
  hom := .pi fun k => (MulSemiringAction.toRingHom _ _ k.2).comp (Pi.evalRingHom _ k.1)
  distinct k k₀ eq := by
    classical
    obtain ⟨u, alone⟩ := exists_forall_smul_single_eq L
    exact alone k₀ k (congrFun eq (Pi.single k₀.1 u))
  basis := (Pi.basis fun _ => ω).reindex (.sigmaEquivProd ..)
def prod {R : Type} [CommRing R] (S : SplittingHoms L R κ) : SplittingHoms L (R × R) (κ ⊕ κ) where
  hom := (RingEquiv.sumArrowEquivProdArrow ..).symm.toRingHom.comp (S.hom.prodMap S.hom)
  distinct := by
    rintro (k | k) (k' | k') eq
    · exact congrArg _ (S.distinct (funext fun x => congrFun eq (x, 0)))
    · simpa using congrFun eq (1, 0)
    · simpa using congrFun eq (1, 0)
    · exact congrArg _ (S.distinct (funext fun x => congrFun eq (0, x)))
  basis := S.basis.prod S.basis
variable {Λ : Type} [CommRing Λ] (C : SplittingHoms L Λ κ)
@[simp] theorem prod_apply (x : Λ × Λ) : C.prod x = Sum.elim (C x.1) (C x.2) := rfl
omit [NumberField L] in
theorem det_ne_zero [Fintype κ] [DecidableEq κ] :
    (Matrix.of fun k j => C (C.basis j) k).det ≠ 0 := by
  rw [Ne, ← Matrix.exists_vecMul_eq_zero_iff]
  rintro ⟨c, ne, rows⟩
  let χ (k) : Λ →+* 𝓞 L := (Pi.evalRingHom _ k).comp C.hom
  have relation : ∑ k, c k • (χ k).toIntAlgHom.toLinearMap = 0 :=
    C.basis.ext fun j => by simpa using! congrFun rows j
  have free : LinearIndependent (𝓞 L) fun k => (χ k).toIntAlgHom.toLinearMap :=
    (linearIndependent_algHom_toLinearMap ℤ Λ (𝓞 L)).comp _ fun _ _ eq => C.distinct congr(⇑$eq)
  exact ne (funext (Fintype.linearIndependent_iff.1 free c relation))
end SplittingHoms
end FiltrationCone
end
end

-- New.Lift.DigitPoint.Periods
section
open Set ModP ModP.DigitProfile MeasureTheory
open scoped NNReal
noncomputable section
namespace FiltrationCone
variable {σ : Type} {a c : σ → DigitProfile} {k : σ} {i j n p : ℕ} {q t μ : ℝ}
theorem eq_zero_of_isSupportedIn (inside : ∀ k, (a k).IsSupportedIn (window 0 t q)) : a = 0 := by
  funext k
  apply DigitProfile.ext
  intro j
  apply Profile.ext
  intro μ
  simp [(inside k).apply_eq_zero_of_le]
theorem exists_eq_add_smul_window (inside : ∀ k, (a k).IsSupportedIn (window (n + 1) t q)) :
    ∃ (c : _) (γ : σ → Profile),
      (∀ k, (c k).IsSupportedIn (window n t q)) ∧ a = c + γ • fun _ => window (n + 1) t q := by
  refine ⟨fun k => (a k).excessOver (a k n), (a · n), fun k => ?_, ?_⟩
  ·
    refine isSupportedIn_window_iff.2 fun j μ ne => ?_
    have lt : a k n μ < a k j μ := by simpa [tsub_eq_zero_iff_le] using ne
    have low : j < n := lt_of_not_ge fun le => lt.not_ge ((a k).antitone le μ)
    exact ⟨low, ((inside k).mem_box lt.ne_zero).2⟩
  · funext k
    apply DigitProfile.ext
    intro j
    apply Profile.ext
    intro μ
    show a k j μ = (a k j μ - a k n μ) + a k n μ * window (n + 1) t q j μ
    rw [window_apply]
    split_ifs with mem
    ·
      rw [mul_one, tsub_add_cancel_of_le ((a k).antitone (j.le_of_lt_succ mem.1) μ)]
    ·
      have zero : a k j μ = 0 := by_contra fun ne => mem ((inside k).mem_box ne)
      simp [zero]
def polygon (γ : ℕ → σ → Profile) (n : ℕ) (t q : ℝ) : σ → DigitProfile :=
  ∑ l ∈ .range n, γ l • fun _ => window (l + 1) t q
theorem smul_window_mono {γ δ : σ → Profile} (le : ∀ k, ∀ μ ∈ Ioc t q, γ k μ ≤ δ k μ) :
    γ • (fun _ : σ => window n t q) ≤ δ • fun _ => window n t q := fun k => le_def.2 fun j μ => by
  simp +contextual [window_apply, apply_ite, le, -mem_Ioc]
section Polygon
variable {γ δ : ℕ → σ → Profile}
theorem polygon_mono (le : ∀ l k, ∀ μ ∈ Ioc t q, γ l k μ ≤ δ l k μ) :
    polygon γ n t q ≤ polygon δ n t q :=
  Finset.sum_le_sum fun l _ => smul_window_mono (le l)
theorem polygon_apply :
    polygon γ n t q k j μ = if μ ∈ Ioc t q then ∑ l ∈ .Ico j n, γ l k μ else 0 := by
  have from_j : {l ∈ Finset.range n | j ≤ l} = .Ico j n := by grind
  by_cases mem : μ ∈ Ioc t q <;>
    simp [polygon, window_apply, mem, ← Finset.sum_filter, from_j, -mem_Ioc]
theorem isSupportedIn_polygon (k) : (polygon γ n t q k).IsSupportedIn (window n t q) :=
  isSupportedIn_sum (fun _ mem _ => isSupportedIn_smul_window (Finset.mem_range.1 mem) _) k
end Polygon
def stairs (p n : ℕ) (t : ℝ) : σ → DigitProfile :=
  polygon (fun _ _ => .ramp (p * t).toNNReal) n t (p * t)
theorem stairs_apply :
    stairs p n t k j μ = if μ ∈ Ioc t (p * t) then (n - j : ℕ) * μ.toNNReal else 0 := by
  simp +contextual [stairs, polygon_apply, Profile.ramp, Real.toNNReal_mono]
theorem isSupportedIn_of_le_stairs (le : a ≤ stairs p n t) (k) :
    (a k).IsSupportedIn (window n t (p * t)) :=
  (isSupportedIn_polygon k).of_le (le k)
theorem add_smul_window_le_stairs {γ : σ → Profile} (below : c ≤ stairs p n t)
    (le : ∀ k, ∀ μ > t, γ k μ ≤ μ) :
    c + γ • (fun _ => window (n + 1) t (p * t)) ≤ stairs p (n + 1) t := by
  let q := p * t
  let e := Profile.ramp q.toNNReal
  have slope (k μ) (mem : μ ∈ Ioc t q) : γ k μ ≤ e μ :=
    (NNReal.le_toNNReal_of_coe_le (le k μ mem.1)).trans (le_min le_rfl (Real.toNNReal_mono mem.2))
  rw [stairs, polygon, Finset.sum_range_succ]
  exact add_le_add below (smul_window_mono slope)
theorem polygon_le_stairs {γ : ℕ → σ → Profile} (le : ∀ l k, ∀ μ > t, γ l k μ ≤ μ) :
    polygon γ n t (p * t) ≤ stairs p n t := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Finset.sum_range_succ ..).trans_le (add_smul_window_le_stairs ih (le n))
theorem exists_interlaced_le_stairs (le : a ≤ stairs p (n + 1) t) : ∃ c ≤ stairs p n t,
    (∀ k, Interlaced (a k) (c k)) ∧ ∀ k j μ, a k j μ ≤ c k j μ + μ.toNNReal := by
  let e : σ → DigitProfile := stairs p n t
  have shift (k j μ) : a k (j + 1) μ ≤ e k j μ := by simpa [e, stairs_apply] using le k (j + 1) μ
  have step (k j μ) : a k j μ ≤ e k j μ + μ.toNNReal := by
    grw [le_def.1 (le k), stairs_apply, stairs_apply]
    split_ifs
    · grw [show n + 1 - j ≤ n - j + 1 by omega, Nat.cast_succ, add_one_mul]
    · simp
  have interlaced (k) : Interlaced (a k) (a k ⊓ e k) :=
    { le j μ := min_le_left ..
      succ_le j μ := le_min ((a k).antitone j.le_succ μ) (shift k j μ) }
  have gap (k j μ) : a k j μ ≤ min (a k j μ) (e k j μ) + μ.toNNReal := by
    simp [← min_add_add_right, step]
  exact ⟨a ⊓ e, fun k j μ => min_le_right .., interlaced, gap⟩
abbrev period (q t : ℝ) (i : ℕ) : Set ℝ := Ioc (q ^ i * t) (q * (q ^ i * t))
section Prime
variable (p) [Fact p.Prime]
theorem one_lt_cast_prime : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
theorem cast_prime_pow_pos (j : ℕ) : (0 : ℝ) < p ^ j := by positivity [one_lt_cast_prime p]
end Prime
def orbitExtension (φ : Equiv.Perm σ) (p : ℕ) (t : ℝ) : (σ → Profile) →ₗ[ℝ≥0] σ → Profile where
  toFun γ k := ⟨fun μ => if μ ≤ p * t then γ k μ else γ (φ k) (μ / p),
    .ite measurableSet_Iic (γ k).measurable
      ((γ (φ k)).measurable.comp (measurable_id.div_const (p : ℝ))),
    ((γ k).2.2.union ((γ (φ k)).2.2.mono (range_comp_subset_range (· / (p : ℝ)) _))).mono
      range_ite_subset⟩
  map_add' _ _ := funext fun _ => Profile.ext fun _ => (ite_add_ite ..).symm
  map_smul' _ _ := funext fun _ => Profile.ext fun _ => (mul_ite ..).symm
theorem orbitExtension_apply (φ : Equiv.Perm σ) (γ : σ → Profile) :
    orbitExtension φ p t γ k μ = if μ ≤ p * t then γ k μ else γ (φ k) (μ / p) := rfl
@[simp] theorem orbitExtension_one (φ : Equiv.Perm σ) : orbitExtension φ p t 1 = 1 := by
  funext k
  apply Profile.ext
  intro μ
  simp [orbitExtension_apply]
theorem orbitExtension_le_self [Fact p.Prime] {φ : Equiv.Perm σ} {γ : σ → Profile} (ht : 0 < t)
    (le : ∀ k, ∀ μ > t, γ k μ ≤ μ) (lt : t < μ) : orbitExtension φ p t γ k μ ≤ μ := by
  have one_lt := one_lt_cast_prime p
  rw [orbitExtension_apply]
  split_ifs with low
  · exact le k μ lt
  · calc γ (φ k) (μ / p) ≤ μ / p := le _ _ ((lt_div_iff₀' (by positivity)).2 (not_le.1 low))
      _ ≤ μ := div_le_self (ht.trans lt).le one_lt.le
def periodStack (p : ℕ) (t : ℝ) (n r : ℕ) : DigitProfile :=
  ofCount (∑ j ∈ .range r, (period p t (if j < n then 0 else 1)).indicator 1) (by measurability)
variable {γ : σ → Profile} {r : ℕ}
theorem interlaced_periodStack : Interlaced ((periodStack p t n) (r + 1)) ((periodStack p t n) r) :=
  interlaced_ofCount fun μ => by simpa [Finset.sum_range_succ] using! indicator_le_self _ 1 μ
theorem periodStack_self : (periodStack p t n) n = window n t (p * t) := by
  simp +contextual [periodStack, window_eq_ofCount, period, Finset.sum_congr rfl]
theorem monotone_smul_periodStack : Monotone fun r => γ • (fun _ : σ => periodStack p t n r) :=
  monotone_nat_of_le_succ fun _ _ j μ => mul_le_mul_right (interlaced_periodStack.le j μ) _
theorem interlaced_smul_periodStack {w} (k) :
    Interlaced ((γ • (fun _ : σ => periodStack p t n (r + 1)) + w) k) ((γ • (fun _ : σ => periodStack p t n r) + w) k) :=
  ⟨add_le_add_left (monotone_smul_periodStack r.le_succ k) _, fun j μ => add_le_add
    (mul_le_mul_right (interlaced_periodStack.succ_le j μ) _) ((w k).antitone j.le_succ μ)⟩
variable (n p t γ) in
theorem exists_period_of_smul_periodStack_ne (φ : Equiv.Perm σ) (r w) : ∃ i : ℕ, ∀ k j μ,
    (orbitExtension φ p t γ • (fun _ : σ => periodStack p t n (r + 1)) + w) k j μ ≠ (orbitExtension φ p t γ • (fun _ : σ => periodStack p t n r) + w) k j μ →
      μ ∈ period p t i ∧ γ ((φ ^ i) k) (μ / p ^ i) ≠ 0 := by
  let i := if r < n then 0 else 1
  refine ⟨i, fun k j μ ne => ?_⟩
  obtain ⟨differ, weight⟩ : (periodStack p t n) (r + 1) j μ ≠ (periodStack p t n) r j μ ∧ orbitExtension φ p t γ k μ ≠ 0 := by
    simpa using ne
  have mem : μ ∈ period p t i := by
    contrapose differ with off
    simp [periodStack, ofCount_apply, Finset.sum_range_succ, i, off, -mem_Ioc]
  refine ⟨mem, ?_⟩
  by_cases low : r < n
  ·
    have first : μ ≤ p * t := by simpa [i, low] using mem.2
    simpa [orbitExtension_apply, i, low, first] using weight
  ·
    have second : ¬μ ≤ p * t := by simpa [i, low] using mem.1
    simpa [orbitExtension_apply, i, low, second] using weight
variable [Fact p.Prime]
theorem isPeriodSum_periodStack (ht : 0 < t) (r) : IsPeriodSum p r ((periodStack p t n) r) := by
  simpa [periodStack] using
    IsPeriodSum.mk (.range r) Fact.out fun _ => mul_pos (cast_prime_pow_pos p _) ht
theorem periodStack_add_self (ht : 0 < t) : (periodStack p t n) (n + n) = window n t (p * (p * t)) := by
  have le {x : ℝ} (pos : 0 < x) : x ≤ p * x := le_mul_of_one_le_left pos.le (one_lt_cast_prime p).le
  simp +contextual [window_eq_ofCount, ← Ioc_union_Ioc_eq_Ioc (le ht) (le (ht.trans_le (le ht))),
    indicator_union_of_disjoint, periodStack, Finset.sum_range_add, Finset.sum_congr rfl,
    period, ← Pi.add_def]
end FiltrationCone
end
end

-- New.Lift.Pencil.Profiles
section
open NumberField Function Discrete CatZeroCone CatZeroCone.Ultralimit ModP
  DigitProfile ParabolicBundle Filter MeasureTheory
open scoped NNReal RealInnerProductSpace Topology
noncomputable section
variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F} {κ : Type} [Fintype κ]
  {a c : κ → DigitProfile}
namespace FiltrationCone
section TaylorCoords
omit [NumberField F]
export SpectralMeasure (linearPolynomialCoords)
abbrev taylorCoordsAt (s : OnePoint (𝓞 F)) : (κ ⊕ κ → 𝓞 F) ≃ₗ[𝓞 F] κ ⊕ κ → 𝓞 F :=
  (linearPolynomialCoords κ).chart s
abbrev line (s : OnePoint (𝓞 F)) : (κ ⊕ κ → 𝓞 F) →ₗ[𝓞 F] κ → 𝓞 F :=
  .funLeft _ _ .inl ∘ₗ (taylorCoordsAt s).toLinearMap
end TaylorCoords
variable (a c) in
structure IsPencilProfile : Prop where
  compact : IsCompactlySupported a
  interlaced : ∀ x, Interlaced (a x) (c x)
namespace IsPencilProfile
variable (h : IsPencilProfile a c)
include h
section
omit [Fintype κ]
theorem le : c ≤ a := fun x => (h.interlaced x).le
theorem compact_right : IsCompactlySupported c := h.compact.of_le h.le
theorem ne_zero {x i μ} (ne : a x i μ ≠ c x i μ) : a x i μ ≠ 0 :=
  (((h.interlaced x).le i μ).lt_of_ne' ne).ne_bot
theorem pos_of_ne {x i μ} (ne : a x i μ ≠ c x i μ) : 0 < μ :=
  let ⟨pos, inside⟩ := h.compact
  let ⟨_, lo_lt, _⟩ := (inside x).mem_box (h.ne_zero ne)
  pos.trans lo_lt
end
theorem isCompactlySupported : IsCompactlySupported (Sum.elim a c) :=
  h.compact.sumElim h.compact_right
def gapIntegral : (κ → DigitProfile) →ₗ[ℝ≥0] ℝ where
  toFun b := profileInner a b - profileInner c b
  map_add' b b' := by
    rw [profileInner_add_right h.compact, profileInner_add_right h.compact_right]
    ring
  map_smul' t b := by simp [profileInner_smul_right, NNReal.smul_def, mul_sub]
theorem gapIntegral_one : h.gapIntegral 1 = profileMass a - profileMass c := rfl
theorem gapIntegral_mono {b b' : κ → DigitProfile}
    (le : ∀ x i μ, a x i μ ≠ c x i μ → b x i μ ≤ b' x i μ) : h.gapIntegral b ≤ h.gapIntegral b' :=
  profileInner_sub_le_sub h.compact h.le le
abbrev gapWeight (t : ℝ≥0) : ℝ := h.gapIntegral fun _ => onAllDigits (.ramp t)
theorem mul_profileMass_le_add_gapWeight {t : ℝ≥0} (below : ∀ x i μ, a x i μ ≠ c x i μ → t ≤ μ) :
    t * profileMass a ≤ t * profileMass c + h.gapWeight t := by
  have le : h.gapIntegral (t • 1) ≤ h.gapWeight t := h.gapIntegral_mono fun x i μ ne => by
    simp [Profile.ramp, ← NNReal.coe_le_coe, below x i μ ne]
  rwa [map_smul, gapIntegral_one, smul_sub, sub_le_iff_le_add'] at le
theorem orbitDegreeBound_le_gapWeight {t : ℝ≥0}
    (above : ∀ x i μ, a x i μ ≠ c x i μ → μ ≤ t) :
    (linearPolynomialCoords κ).orbitDegreeBound (Sum.elim a c) ≤ h.gapWeight t := by
  obtain @⟨n, l, T, pos, inside⟩ := h.isCompactlySupported
  calc
    _ = h.gapWeight T.toNNReal := by
      rw [SpectralMeasure.PolynomialCoords.orbitDegreeBound_eq (ω := onAllDigits (.ramp _))
        fun x => (inside x).ramp_eq pos]
      simp [gapWeight, gapIntegral, profileInner, logInner_smul_right]
    _ ≤ h.gapWeight t := h.gapIntegral_mono fun x i μ ne => by
      simp [Profile.ramp, Real.toNNReal_le_iff_le_coe.2 (above x i μ ne)]
theorem forcesLocalParabolicDegree {e b : κ → DigitProfile}
    (gap : ∀ x i μ, a x i μ ≠ c x i μ → b x i μ ≤ e x i μ ∧ b x i μ ≤ μ) :
    (linearPolynomialCoords κ).ForcesLocalParabolicDegree (Sum.elim a c) (Sum.elim e 0)
      (profileInner c e + h.gapIntegral b) := by
  obtain ⟨t, bounded⟩ := exists_le_smul_one b
  let low (x) := e x ⊓ onAllDigits (.ramp t)
  let high (x) := (e x).excessOver (.ramp t)
  have split : e = low + high := funext fun x => (inf_add_excessOver ..).symm
  have small : (linearPolynomialCoords κ).HasSmallGaps (Sum.elim low 0) :=
    .linear fun x i μ pos => by simp [low, Profile.ramp, pos.le]
  have le (x i μ) (ne : a x i μ ≠ c x i μ) : b x i μ ≤ low x i μ := by
    simpa [low, Profile.ramp, gap x i μ ne, Real.le_toNNReal_iff_coe_le (h.pos_of_ne ne).le]
      using bounded x i μ
  have value := calc profileInner c e + h.gapIntegral b
    _ ≤ profileInner c e + (profileInner a low - profileInner c low) := add_le_add_right (h.gapIntegral_mono le) _
    _ = profileInner a low + profileInner c high := by
        rw [split, profileInner_add_right h.compact_right]
        ring
    _ = profileInner (Sum.elim a c) (Sum.elim low 0) +
        profileInner (Sum.elim a c) (Sum.elim 0 high) := by simp
  refine ⟨Sum.elim low 0, Sum.elim 0 high, ?_, small, .linear fun _ => zero_le, value⟩
  ext1 (x | x) <;> simp [split]
end IsPencilProfile
variable {t : ℝ≥0}
variable (a c t) in
def cutBelow (x : κ) : DigitProfile :=
  Profile.indicator 1 (Set.Ioi t) measurableSet_Ioi • a x +
    Profile.indicator 1 (Set.Iic t) measurableSet_Iic • c x
section Cut
omit [Fintype κ]
theorem cutBelow_apply (x i μ) : cutBelow a c t x i μ = if t < μ then a x i μ else c x i μ := by
  cases lt_or_ge (t : ℝ) μ <;> simp [cutBelow, *]
theorem lt_and_ne_of_cutBelow_ne {x i μ} (ne : cutBelow a c t x i μ ≠ c x i μ) :
    t < μ ∧ a x i μ ≠ c x i μ := by grind [cutBelow_apply]
theorem cutBelow_mem_Icc (le : c ≤ a) : cutBelow a c t ∈ Set.Icc c a := by
  constructor <;> intro x i μ <;> grind [cutBelow_apply, le x i μ]
end Cut
theorem HasFullNorm.tendsto_digitPoint_cutBelow {V} (h : A.HasFullNorm a V) (le : c ≤ a)
    (gap : ∀ x i μ, a x i μ ≠ c x i μ → t < μ) :
    Tendsto (fun s => A.digitPoint (cutBelow a c s) V) (𝓝[>] t) (𝓝 (A.digitPoint a V)) := by
  refine h.tendsto_digitPoint (fun _ => (cutBelow_mem_Icc le).2) le_rfl
    (.of_forall fun μ x i => ?_)
  obtain eq | ne := eq_or_ne (a x i μ) (c x i μ)
  · simp [cutBelow_apply, eq]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [NNReal.continuous_coe.continuousWithinAt.eventually_lt_const (gap x i μ ne)]
      with s lt using by simp [cutBelow_apply, lt]
end FiltrationCone
end
end

-- New.Lift.DigitPoint.SmallIntegers
section
open Function Discrete CatZeroCone ParabolicBundle Finset ModP CenteredFamily DigitProfile
  LatticeBox
open scoped NNReal RealInnerProductSpace
theorem Nat.mod_add_mul_div_add_le {x y q s e : ℕ} (hx : x ≤ (2 * q) ^ (e + 4))
    (hy : y ≤ q ^ (e + 3)) (hs : s < q ^ 2) (large : 2 + 2 ^ (e + 4) ≤ q) :
    x % q ^ 3 + s * (x / q ^ 3) + y ≤ q ^ (e + 4) := by
  have pos : 0 < q := large.trans_lt' (by positivity)
  have remainder : x % q ^ 3 ≤ q ^ (e + 3) := by
    grw [x.mod_lt (by positivity), ← Nat.le_add_left]
  have quotient : x / q ^ 3 ≤ 2 ^ (e + 4) * q ^ (e + 1) :=
    Nat.div_le_of_le_mul (hx.trans_eq (by ring))
  calc _ ≤ (2 + 2 ^ (e + 4)) * q ^ (e + 3) := by
        grw [remainder, quotient, hs, hy]
        exact le_of_eq (by ring)
    _ ≤ _ := by grw [large, ← pow_succ']
section
namespace FiltrationCone
end FiltrationCone
open FiltrationCone
open SpectralMeasure NumberField Filter
variable {F κ Θ : Type} [Field F] [NumberField F] {A : FiltrationCone F} {k : Stage F} [Fintype κ]
  [Finite Θ] [Nonempty Θ] {a c : κ → DigitProfile} {δ : ℝ}
theorem FiltrationCone.nearlyUniform_sumElim_iff {κ'} [Fintype κ'] {c : κ' → DigitProfile} {W : Θ → _} :
    (A.digitFiltrationModP k (Sum.elim a c)).NearlyUniform W δ ↔ ∀ y, LeAlong (W · ∘ .inl) (A.digitFiltrationModP k a) y →
    LeAlong (W · ∘ .inr) (A.digitFiltrationModP k c) y → ‖A.digitFiltrationModP k a‖ ^ 2 + ‖A.digitFiltrationModP k c‖ ^ 2 ≤ ‖y‖ ^ 2 + δ := by
  simp [NearlyUniform, piFiltration_leAlong_iff, ← inner_self (A.digitFiltrationModP k _), inner_piFiltration]
theorem ModP.CenteredFamily.NearlyUniform.comp_inl {W : Θ → _}
    (h : (A.digitFiltrationModP k (Sum.elim a c)).NearlyUniform W δ) :
    (A.digitFiltrationModP k a).NearlyUniform (W · ∘ .inl) δ := fun y absorbs => by
  let u := (A.digitFiltrationModP k c).joinAlong y (W · ∘ .inr)
  have short : ‖u‖ ^ 2 ≤ ‖A.digitFiltrationModP k c‖ ^ 2 + ‖y‖ ^ 2 := LeAlong.zero_left.dist_joinAlong_sq_le ..
  linarith [nearlyUniform_sumElim_iff.1 h u absorbs.joinAlong_right leAlong_joinAlong_left]
variable (A) in
theorem FiltrationCone.eventually_exists_nearlyUniform_shear (h : IsPencilProfile a c) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ k in stageUltrafilter F, ∀ {q : ℕ} [NeZero q], q ^ 2 ≤ k.2.p →
      ∀ {Θ} [Finite Θ] [Nonempty Θ] {W : Θ → _} {δ}, (A.digitFiltrationModP k (Sum.elim a c)).NearlyUniform (k.residue ∘ W) δ →
        ∀ b : 𝓞 F, ∃ i : Fin (q ^ 2),
          (A.digitFiltrationModP k (Sum.elim a c)).NearlyUniform (k.residue ∘ ((linearPolynomialCoords κ)).chart (.some (b - i)) ∘ W) (δ + d / q) := by
  classical
  obtain ⟨r, pos, gaps⟩ := ((linearPolynomialCoords κ)).exists_hasSmallGaps h.isCompactlySupported
  set e := ((linearPolynomialCoords κ)).orbitDegreeBound (Sum.elim a c)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (2 * √(2 * e / r) * profileNorm (Sum.elim a c))] with d cost
  filter_upwards [eventually_isInRange h.isCompactlySupported,
    A.eventually_norm_sum_eq h.isCompactlySupported, eventually_le_depth F 1]
    with k hA norm_eq deep q _ room Θ _ _ W δ uniform b
  obtain ⟨_, _⟩ : NeZero k.1 ∧ NeZero r := ⟨.of_pos deep, .of_pos pos⟩
  let p := k.2.p
  by_contra! none
  simp only [NearlyUniform, not_forall, not_le] at none
  choose z absorbs short using none
  obtain ⟨i₀, longest⟩ := Finite.exists_max (‖z ·‖)
  let ν : Fin (q ^ 2) ↪ OnePoint (AlgebraicClosure (ZMod p)) := ⟨fun i => k.2.toResidue (b - i), fun i i' eq =>
    Fin.ext (CharP.natCast_injOn_Iio (AlgebraicClosure (ZMod p)) p (i.2.trans_le room) (i'.2.trans_le room)
      (by simpa using eq))⟩
  let w := hnFibreInUnit k.1.factorial ν (r • z ·) (0 : (AlgebraicClosure (ZMod p)))
  let t := r * q ^ 2
  have scaled (i : Fin (q ^ 2)) :
      LeAlong (k.residue ∘ ((linearPolynomialCoords κ)).chart (.some (b - i)) ∘ W) (A.digitFiltrationModP k (r • (Sum.elim a c))) (r • z i) := by
    simpa only [piFiltration_smul] using (absorbs i).smul r
  obtain ⟨m, fibre, large, small⟩ : ∃ m, LeAlong (k.residue ∘ W) m w ∧
      t * ‖A.digitFiltrationModP k (Sum.elim a c)‖ ^ 2 - e ≤ ⟪A.digitFiltrationModP k (Sum.elim a c), m⟫ ∧ ‖m‖ ≤ t * ‖A.digitFiltrationModP k (Sum.elim a c)‖ := by
    simpa [w, t, comp_def, ((linearPolynomialCoords κ)).chart_zero, profileNorm_smul, ← norm_eq, mul_assoc,
      mul_left_comm] using exists_leAlong_hnFibreInUnit (ν' := ν) (.linear h.interlaced) hA
        (fun _ => rfl) (fun _ => gaps.forcesLocalParabolicDegree_smul)
        (fun _ x => (hA x).smul r) scaled 0
  have norm_w : ‖w‖ ≤ t * ‖z i₀‖ := calc
    _ ≤ ∑ i, ‖r • z i‖ := norm_hnFibreInUnit_le ..
    _ ≤ ∑ _ : Fin (q ^ 2), r * ‖z i₀‖ :=
        sum_le_sum fun i _ => by grw [CatZeroCone.norm_smul, longest]
    _ = _ := by simp [t, mul_assoc, mul_left_comm]
  have divide {X} [CatZeroCone X] {x : X} {ρ} (le : ‖x‖ ≤ t * ρ) : ‖t⁻¹ • x‖ ≤ ρ := by
    rwa [CatZeroCone.norm_smul, NNReal.coe_inv, inv_mul_le_iff₀ (mod_cast NeZero.pos t)]
  have near : dist (A.digitFiltrationModP k (Sum.elim a c)) (t⁻¹ • m) ≤ √(2 * e / t) :=
    Real.le_sqrt_of_sq_le (dist_inv_smul_sq_le (NeZero.pos t) le_rfl (divide small) large)
  have error : 2 * √(2 * e / t) * ‖A.digitFiltrationModP k (Sum.elim a c)‖ ≤ d / q := calc
    _ = 2 * √(2 * e / r) * profileNorm (Sum.elim a c) / q := by
        simp [t, norm_eq, ← div_div]
        ring
    _ ≤ _ := by grw [cost]
  refine (short i₀).not_ge ?_
  calc ‖A.digitFiltrationModP k (Sum.elim a c)‖ ^ 2 ≤ ‖t⁻¹ • w‖ ^ 2 + (δ + 2 * √(2 * e / t) * ‖A.digitFiltrationModP k (Sum.elim a c)‖) :=
        uniform.norm_sq_le_of_leAlong (fibre.smul _) near
    _ ≤ ‖z i₀‖ ^ 2 + (δ + d / q) := by
        grw [divide norm_w, error]
        exact CatZeroCone.norm_nonneg _
section FullNorm
variable {ε ε' η : ℝ≥0} {T : SampleSpace → Θ} {u : Θ → κ → 𝓞 F}
theorem FiltrationCone.hasFullNorm_of_nearlyUniform (compact : IsCompactlySupported a) (hT : Uniform T)
    (near : ∀ γ > 0, ∀ᶠ k in stageUltrafilter F,
      (A.digitFiltrationModP k a).NearlyUniform (k.residue ∘ u) (ε ^ 2 + γ)) : A.HasFullNorm a (u ∘ T) ε := by
  have loss (γ) (pos : γ > 0) :
      profileInner a a - ‖A.limitDigitFiltration a (u ∘ T)‖ ^ 2 ≤ ε ^ 2 + γ :=
    le_of_tendsto (A.tendsto_norm_sq_sub compact hT) <|
      (near γ pos).mono fun k hk => sub_le_iff_le_add'.2 (hk leAlong_joinAlong_left)
  exact ⟨compact, hT.dependsOnFinite.comp u, by linarith [le_of_forall_pos_le_add loss]⟩
theorem FiltrationCone.HasFullNorm.eventually_nearlyUniform (h : A.HasFullNorm a (u ∘ T) ε) (hT : Uniform T) {γ}
    (pos : 0 < γ) : ∀ᶠ k in stageUltrafilter F,
      (A.digitFiltrationModP k a).NearlyUniform (k.residue ∘ u) (2 * (ε * profileNorm a) + γ) := by
  obtain ⟨δ, δ_le, loss⟩ := h.exists_tendsto_sqrt_norm_sq_sub hT
  have limit : 2 * (δ * profileNorm a) < 2 * (ε * profileNorm a) + γ := by
    grw [δ_le]
    simpa
  filter_upwards [A.eventually_norm_sum_eq h.isCompactlySupported,
    ((loss.mul_const _).const_mul 2).eventually_le_const limit] with k norm_eq le
  exact nearlyUniform_restrictLoss.mono (by simpa only [restrictLoss, norm_eq] using le)
theorem FiltrationCone.HasFullNorm.sumElim {κ'} [Fintype κ'] {c : κ' → DigitProfile} {V V' U}
    (h : A.HasFullNorm a V ε) (h' : A.HasFullNorm c U ε') (indep : Independent V (pair V' U))
    (le : 2 * (ε * profileNorm a) + 2 * (ε' * profileNorm c) ≤ η ^ 2) :
    A.HasFullNorm (Sum.elim a c) (concat (V + V') U) η := by
  obtain ⟨_, _, T, K, f, G, joint, rfl, eq⟩ := indep
  obtain ⟨g, g', rfl, rfl⟩ : ∃ g g', V' = g ∘ K ∧ U = g' ∘ K :=
    ⟨Prod.fst ∘ G, Prod.snd ∘ G, congr(Prod.fst ∘ $eq), congr(Prod.snd ∘ $eq)⟩
  obtain ⟨_, _⟩ := And.intro joint.fst.finite joint.fst.nonempty
  obtain ⟨_, _⟩ := And.intro joint.snd.finite joint.snd.nonempty
  let w (t : _ × _) := Sum.elim (f t.1 + g t.2) (g' t.2)
  have compact : IsCompactlySupported (Sum.elim a c) :=
    h.isCompactlySupported.sumElim h'.isCompactlySupported
  refine hasFullNorm_of_nearlyUniform (u := w) compact joint fun γ pos => ?_
  filter_upwards [h.eventually_nearlyUniform joint.fst (half_pos pos),
    h'.eventually_nearlyUniform joint.snd (half_pos pos)] with k hV hU
  refine nearlyUniform_sumElim_iff.2 fun z first second => ?_
  grw [add_comm, hV.norm_sq_add_le (κ := k.residue ∘ g) hU second
    (first.congr (by simp [w, funext_iff])), ← le]
  exact le_of_eq (by ring)
end FullNorm
variable {a : Unit → DigitProfile} {j q L : ℕ} {l l' : ℝ}
variable (A k a L) in
def FiltrationCone.NearlyUniformBelow (δ : ℝ) : Prop :=
  ∃ (Θ : Type) (_ : Finite Θ) (_ : Nonempty Θ) (I : Θ → ℕ),
    (∀ t, I t ≤ L) ∧ (A.digitFiltrationModP k a).NearlyUniform (Nat.cast ∘ I) δ
theorem FiltrationCone.nearlyUniformBelow_of_pow_le (inside : ∀ x, (a x).IsSupportedIn (window j l l'))
    (le : k.2.p ^ j ≤ L) (nonneg : 0 ≤ δ) : A.NearlyUniformBelow k a L δ := by
  let p := k.2.p
  let I (t : Unit → ZMod (p ^ k.1)) := (t ()).val % p ^ j
  let Q (t : Unit → ZMod (p ^ k.1)) : ZMod (p ^ k.1) := ((t ()).val / p ^ j :)
  have division (t) : I t + p ^ j * Q t = t () := by
    rw [← (t ()).natCast_zmod_val, ← (t ()).val.mod_add_div (p ^ j)]
    simp [I, Q]
  let S := A.spectralMeasure k
  have high (i) : LeAlong (AddMonoidHom.mulLeft ((p : ZMod _) ^ j)) (S.filtration k.1 (a i)) 0 := by
    rw [← S.filtration_zero]
    exact S.filtration_leAlong_pow_mul fun i' _ μ =>
      ((inside i).apply_eq_zero_of_le (j.le_add_left i') μ).le
  refine ⟨_, inferInstance, inferInstance, I, fun _ => (Nat.mod_lt _ (NeZero.pos _)).le.trans le,
    fun z absorbs => ?_⟩
  have multiples : LeAlong (fun t _ => p ^ j * Q t) (A.digitFiltrationModP k a) z :=
    piFiltration_leAlong_iff.2 fun i => (high i).trans (f := Q) .zero_left
  have whole : A.digitFiltrationModP k a ≤ z := (absorbs.add multiples).congr fun t => funext fun _ => division t
  linarith [norm_sq_le whole]
variable (A) in
theorem FiltrationCone.exists_nearlyUniformBelow (pos : 0 < l)
    (inside : ∀ x, (a x).IsSupportedIn (window j l l')) : ∃ c : ℕ, ∀ᶠ k in stageUltrafilter F,
      ∀ q > c, A.NearlyUniformBelow k a (q ^ (4 * j)) (c / q) := by
  induction j generalizing a with
  | zero =>
    exact ⟨0, .of_forall fun _ _ _ => nearlyUniformBelow_of_pow_le inside le_rfl (by simp)⟩
  | succ j ih =>
  choose a' interlaced inside' using fun x => (inside x).exists_interlaced
  obtain ⟨c, lower⟩ := ih inside'
  have pencil : IsPencilProfile a a' := ⟨⟨pos, inside⟩, interlaced⟩
  obtain ⟨d, shear, lt_d⟩ := ((A.eventually_exists_nearlyUniform_shear pencil).and
    (eventually_gt_atTop (2 ^ (4 * j + 4)))).exists
  use 2 * (c + d)
  filter_upwards [lower, shear] with k lower shear q lt
  induction he : k.2.p - q using Nat.strong_induction_on generalizing q with | _ e claim
  have large : 2 + 2 ^ (4 * j + 4) ≤ q := by omega
  have one_lt : 1 < q := le_of_add_le_left large
  obtain few | room := lt_or_ge k.2.p (q ^ 2)
  · refine nearlyUniformBelow_of_pow_le inside ?_ (by positivity)
    grw [few, ← pow_mul, show 2 ≤ 4 by simp]
  have closer : k.2.p - 2 * q < e := by lia [lt_self_pow₀ one_lt one_lt_two]
  obtain ⟨Θ, _, _, I, I_le, hI⟩ := claim _ closer (2 * q) (by omega) rfl
  obtain ⟨Θ', _, _, T, T_le, hT⟩ := lower q (by omega)
  let Q (t) := I t / q ^ 3
  let W (t : Θ' × Θ) : Unit ⊕ Unit → 𝓞 F := Sum.elim (I t.2) (T t.1 - Q t.2)
  have pair : (A.digitFiltrationModP k (Sum.elim a a')).NearlyUniform (k.residue ∘ W)
      ((2 * (c + d) : ℕ) / (2 * q : ℕ) + c / q) :=
    nearlyUniform_sumElim_iff.2 fun _ first second => hT.norm_sq_add_le (κ := (-Q ·)) hI
      (first.congr (by simp [W, funext_iff]))
      (second.congr (by simp [W, funext_iff, sub_eq_add_neg]))
  have : NeZero q := .of_gt one_lt
  obtain ⟨s, sheared⟩ := shear room pair (q ^ 3)
  let I' (t : Θ' × Θ) := I t.2 % q ^ 3 + s * Q t.2 + (q ^ 3 - s) * T t.1
  have eq (t) : (I t.2 + (q ^ 3 - s) * (T t.1 - Q t.2) : ZMod (k.2.p ^ k.1)) = I' t := by
    have s_le : s ≤ q ^ 3 := by grw [s.2, Nat.le_succ 2]
    rw [← (I t.2).mod_add_div (q ^ 3)]
    push_cast [I', s_le]
    ring
  have small (t) : I' t ≤ q ^ (4 * j + 4) :=
    Nat.mod_add_mul_div_add_le (I_le _) (by grw [T_le, Nat.sub_le, pow_add, mul_comm]) s.2 large
  refine ⟨_, inferInstance, inferInstance, I', small, ?_⟩
  convert sheared.comp_inl using 1
  · simp [W, funext_iff, eq]
  ·
    push_cast
    ring
variable {R ι : Type} [CommRing R] [Algebra R (𝓞 F)] [Fintype ι] {ω : Module.Basis ι ℤ R}
theorem FiltrationCone.NearlyUniformBelow.nearlyUniform_boxRep (h : A.NearlyUniformBelow k a L δ) {ϱ : ℝ≥0}
    (bounded : a ≤ ϱ • 1) (one_le : ∀ i, |ω.repr 1 i| ≤ q) {M} [NeZero M] [NeZero q]
    (le : q ^ 4 * (L * q) ≤ M) : (A.digitFiltrationModP k a).NearlyUniform (k.residue ∘ (algebraMap R (Unit → 𝓞 F)) ∘ boxRep ω (q := M))
      (δ + 2 * (ϱ * (2 * √(Fintype.card ι) / q)) * ‖A.digitFiltrationModP k a‖) := by
  let π := (k.residue.comp (algebraMap R (Unit → 𝓞 F))).toAddMonoidHom
  obtain ⟨Θ, _, _, I, I_le, hI⟩ := h
  have small : CoordLE ω (I · • (1 : R)) (L * q) := fun t i => by
    grw [map_nsmul, Finsupp.smul_apply, abs_nsmul, one_le, I_le, nsmul_eq_mul, Nat.cast_mul]
  let W (t : Θ × (ι → ZMod M)) := boxRep ω t.2 + I t.1 • 1
  have hW : (A.digitFiltrationModP k a).NearlyUniform (π ∘ W) δ := by
    simpa [W, π, comp_def, add_comm] using hI.add (π ∘ boxRep ω (q := M))
  obtain ⟨T, E, joint⟩ := exists_uniform_pair Θ (ι → ZMod M)
  have fills : FillsBox ω M (L * q) (W ∘ pair T E) :=
    (fillsBox_boxRep ω joint.snd).add (joint.swap.independent.comp _ (I · • 1)) (small <| T ·)
  let Q := W - boxRep ω ∘ coordMod ω M ∘ W
  have entropy_le : √(entropy (Q ∘ pair T E)) ≤ 2 * √(Fintype.card ι) / q :=
    fills.sqrt_entropy_sub_boxRep_le (mod_cast NeZero.one_le) (mod_cast le)
  obtain ⟨z, absorbs, short⟩ :=
    exists_leAlong_norm_le (piFiltration_le_smul_one _ bounded) π Q joint
  grw [entropy_le] at short
  rw [map_comp_sub, ← comp_assoc π (boxRep ω)] at absorbs
  exact (hW.of_leAlong_sub absorbs short).of_comp (joint.isBalanced_of_comp fills.uniform)
variable (A ω) in
theorem FiltrationCone.eventually_hasFullNorm_boxRep (compact : IsCompactlySupported a) {b : ℕ}
    (hb : 1 < b) (N : ℕ) : ∀ᶠ i : ℕ in atTop, ∀ {M} [NeZero M] {E : SampleSpace → ι → ZMod M},
      Uniform E → b ^ i ≤ M → A.HasFullNorm a (((algebraMap R (Unit → 𝓞 F)) ∘ boxRep ω) ∘ E) ((i : ℝ≥0)⁻¹ ^ N) := by
  obtain @⟨j, l, l', pos, inside⟩ := id compact
  obtain ⟨c, below⟩ := A.exists_nearlyUniformBelow pos inside
  obtain ⟨ϱ, bounded⟩ := exists_le_smul_one a
  have ratio : ∀ᶠ i : ℕ in atTop, i ^ ((2 * N + 1) * (4 + (4 * j + 1))) ≤ b ^ i :=
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) _ (Nat.one_lt_cast.2 hb)).eventuallyLE.mono
      fun _ le => Nat.cast_le.1 (by simpa using le : (_ : ℝ) ≤ _)
  let C := c + 4 * ϱ * √(Fintype.card ι) * profileNorm a
  filter_upwards [eventually_gt_atTop c, ratio, tendsto_natCast_atTop_atTop.eventually_ge_atTop C,
    eventually_all.2 fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop |ω.repr 1 x|]
    with i large ratio (C_le : C ≤ i) one_le M _ E hE side
  let q := i ^ (2 * N + 1)
  have room : q ^ 4 * (q ^ (4 * j) * q) ≤ M := by
    grw [← side, ← ratio, ← pow_succ, ← pow_add, ← pow_mul]
  have le_q : i ≤ q := Nat.le_self_pow (by simp) i
  have lt : c < q := large.trans_le le_q
  have : NeZero q := .of_gt lt
  refine hasFullNorm_of_nearlyUniform compact hE fun γ pos => ?_
  filter_upwards [below, A.eventually_norm_sum_eq compact] with k below norm_eq
  refine ((below q lt).nearlyUniform_boxRep bounded (by grw [one_le ·, le_q]) room).mono ?_
  calc c / q + 2 * (ϱ * (2 * √(Fintype.card ι) / q)) * ‖A.digitFiltrationModP k a‖ = C / q := by
        rw [norm_eq]
        ring
    _ ≤ i / q := by gcongr
    _ = ((i : ℝ)⁻¹ ^ N) ^ 2 := by
        rw [Nat.cast_pow, pow_succ', div_mul_cancel_left₀ (mod_cast large.ne_bot)]
        simp [pow_mul']
    _ ≤ _ := by simp [pos.le]
end
end

-- New.Lift.Pencil.CheapestLifts
section
open NumberField Discrete CatZeroCone ModP DigitProfile ParabolicBundle Finset
open scoped NNReal RealInnerProductSpace House
namespace FiltrationCone
variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {P : SpectralMeasure.PolynomialCoords κ} {a : κ → DigitProfile} {W : SampleSpace → κ → 𝓞 F}
  {ε r t Λ χ R e : ℝ≥0} {N m n : ℕ} {d : ℝ} {T : List (OnePoint (𝓞 F))}
@[simp] theorem nnnorm_natCast (k : ℕ) : ‖(k : 𝓞 F)‖₊ = k := by simp [← NNReal.coe_inj, house]
section CheapestLift
variable {τ : A.LimitFiltrationModP} {x : A}
variable (χ Λ τ) in
noncomputable def cheapestLift : A :=
  gradientOn (EntropyCone.centered A) fun w => ⟪τ, A.reduce w⟫ - χ * (@lipschitzHeight _ _ _ _) Λ w
theorem inner_reduce_sub_le (w : A) : ⟪τ, A.reduce w⟫ - χ * (@lipschitzHeight _ _ _ _) Λ w ≤ ‖τ‖ * ‖w‖ := by
  grw [← lipschitzHeight_nonneg, mul_zero, sub_zero, inner_le_norm_mul_norm,
    A.isConeEmbedding_reduce.norm_map]
theorem isGradientOn_cheapestLift :
    IsGradientOn (EntropyCone.centered A) (fun w => ⟪τ, A.reduce w⟫ - χ * (@lipschitzHeight _ _ _ _) Λ w) (cheapestLift Λ χ τ) := by
  have embeds := A.isConeEmbedding_reduce
  have := embeds.isometry.continuous
  have hinner : Continuous fun w : A => ⟪τ, A.reduce w⟫ := by
    simp only [CatZeroCone.inner_def, CatZeroCone.norm_def]
    fun_prop
  refine EntropyCone.isSubcone_centered.isGradientOn_gradientOn
    (hinner.sub (continuous_const.mul (continuous_lipschitzHeight (T := 0)))) inner_reduce_sub_le
    (fun t w => ?homogeneous) fun w w' => ?superadditive
  case homogeneous =>
    simp only [embeds.map_smul, CatZeroCone.inner_smul_right, lipschitzHeight_smul]
    ring
  case superadditive =>
    grw [lipschitzHeight_coneAdd_le, embeds.map_coneAdd, ← inner_add_inner_le]
    exact le_of_eq (by ring)
instance : IsCentered (cheapestLift Λ χ τ) := ⟨isGradientOn_cheapestLift.mem⟩
theorem norm_cheapestLift_le : ‖(cheapestLift Λ χ τ)‖ ≤ ‖τ‖ :=
  isGradientOn_cheapestLift.norm_le (inner_reduce_sub_le (cheapestLift Λ χ τ)) (CatZeroCone.norm_nonneg τ)
theorem two_mul_lipschitzHeight_le (lifts : A.reduce x = τ) :
    2 * (χ * (@lipschitzHeight _ _ _ _) Λ x) ≤ ‖x‖ ^ 2 - ‖(cheapestLift Λ χ τ)‖ ^ 2 + (χ * Λ) ^ 2 := by
  have value : ‖(cheapestLift Λ χ τ)‖ ^ 2 ≤ ⟪x, (cheapestLift Λ χ τ)⟫ - χ * (@lipschitzHeight _ _ _ _) Λ (cheapestLift Λ χ τ) := by
    rw [← A.isConeEmbedding_reduce.map_inner, lifts]
    exact isGradientOn_cheapestLift.norm_sq_le
  have near : dist x (cheapestLift Λ χ τ) ^ 2 + 2 * (χ * (@lipschitzHeight _ _ _ _) Λ (cheapestLift Λ χ τ)) ≤ ‖x‖ ^ 2 - ‖(cheapestLift Λ χ τ)‖ ^ 2 := by linarith [dist_sq_eq x (cheapestLift Λ χ τ)]
  grw [← near, show (@lipschitzHeight _ _ _ _) Λ x ≤ (@lipschitzHeight _ _ _ _) Λ (cheapestLift Λ χ τ) + Λ * dist x (cheapestLift Λ χ τ) from lipschitzHeight_le_add_dist]
  linarith [two_mul_le_add_sq (χ * Λ : ℝ) (dist x (cheapestLift Λ χ τ))]
end CheapestLift
theorem cheapestLift_zero : cheapestLift Λ 0 (A.limitDigitFiltration a W) = A.digitPoint a W := by
  simp only [cheapestLift, NNReal.coe_zero, zero_mul, sub_zero]
  exact IsGradientOn.gradientOn_eq
    { mem := IsCentered.mem
      le_inner w mem := have := IsCentered.mk mem
        A.inner_limitDigitFiltration_le_inner_digitPoint w
      norm_sq_le := A.inner_reduce_digitPoint.ge }
variable (P a W ε Λ χ) in
structure IsPricedCondition (s : OnePoint (𝓞 F)) (z : A) (b : ℝ) : Prop where
  condition : IsLocalDegreeCondition P a W s (b + χ * lipschitzHeight Λ z) z ε
  centered : IsCentered z
variable (P a W ε Λ χ R e T) in
structure IsLightCondition (s : OnePoint (𝓞 F)) (z : A) (b : ℝ) : Prop
    extends IsPricedCondition P a W ε Λ χ s z (b - e) where
  mem : s ∈ T
  short : ‖z‖ ≤ R
theorem IsLightCondition.card_le_and_sum_norm_le {C : Type} [Fintype C] {s b : C → _} {z : C → A}
    (tests : ∀ w, IsLightCondition P a W ε Λ χ R e T (s w) (z w) (b w)) (apart : s.Injective)
    (few : T.length ≤ n) : (Fintype.card C : ℝ) ≤ n ∧ ∑ w, ‖z w‖ ≤ n * R := by
  classical
  have card_le : (Fintype.card C : ℝ) ≤ n := mod_cast (card_le_card_of_injOn s
    (fun w _ => by simpa using (tests w).mem) apart.injOn).trans (T.toFinset_card_le.trans few)
  exact ⟨card_le, by grw [(tests _).short, sum_const, card_univ, nsmul_eq_mul, card_le]⟩
theorem norm_smul_cheapestLift_le {u : 𝓞 F} (compact : IsCompactlySupported a) :
    ‖t • (cheapestLift Λ χ ((limitDigitFiltration A a (SpectralMeasure.PolynomialCoords.chart P (OnePoint.some u) ∘ W))))‖ ≤ t * (profileNorm a) := by
  grw [CatZeroCone.norm_smul, norm_cheapestLift_le, A.norm_limitDigitFiltration_le compact]
theorem isPricedCondition_smul_cheapestLift {u : 𝓞 F}
    (loss : A.HasFullNorm a (P.chart u ∘ W) ε) (gaps : P.HasSmallGaps (r • a)) :
    IsPricedCondition P a W ε Λ χ u ((r * t) • (cheapestLift Λ χ ((limitDigitFiltration A a (SpectralMeasure.PolynomialCoords.chart P (OnePoint.some u) ∘ W)))))
      (r * t * ‖(cheapestLift Λ χ ((limitDigitFiltration A a (SpectralMeasure.PolynomialCoords.chart P (OnePoint.some u) ∘ W))))‖ ^ 2 - r * ((t * (profileNorm a)) ^ 2 / 2 + ε * (profileNorm a))) := by
  have compact := loss.isCompactlySupported
  have value : ‖(cheapestLift Λ χ ((limitDigitFiltration A a (SpectralMeasure.PolynomialCoords.chart P (OnePoint.some u) ∘ W))))‖ ^ 2 ≤ ⟪(limitDigitFiltration A a (SpectralMeasure.PolynomialCoords.chart P u ∘ W)), A.reduce ((cheapestLift Λ χ ((limitDigitFiltration A a (SpectralMeasure.PolynomialCoords.chart P (OnePoint.some u) ∘ W)))))⟫ - χ * lipschitzHeight Λ ((cheapestLift Λ χ ((limitDigitFiltration A a (SpectralMeasure.PolynomialCoords.chart P (OnePoint.some u) ∘ W))))) :=
    isGradientOn_cheapestLift.norm_sq_le
  have short : ‖t • (cheapestLift Λ χ ((limitDigitFiltration A a (SpectralMeasure.PolynomialCoords.chart P (OnePoint.some u) ∘ W))))‖ ^ 2 ≤ (t * (profileNorm a)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (norm_smul_cheapestLift_le compact) 2
  refine ⟨?_, inferInstance⟩
  rw [lipschitzHeight_smul, mul_smul, NNReal.coe_mul]
  refine isLocalDegreeCondition_smul compact loss.dependsOnFinite gaps ?_
  rw [A.isConeEmbedding_reduce.map_smul, CatZeroCone.inner_smul_right]
  linear_combination (r * t : ℝ) * value + (r / 2 : ℝ) * short
variable (interlaced : P.IsChain Interlaced a)
include interlaced
theorem sum_sub_le_norm_mul_norm {ι : Type} [Fintype ι] {s b : ι → _} {x : ι → A} {u : 𝓞 F}
    {M : ℝ≥0} {k L : ℝ} (loss : A.HasFullNorm a (P.chart u ∘ W) ε)
    (tests : ∀ v, IsPricedCondition P a W ε Λ χ (s v) (x v) (b v))
    (apart : s.Injective) (off : ∀ v, s v ≠ u) (one_le : 1 ≤ M)
    (small : ∀ v : Option ι, ‖(v.elim (.some u) s).elim 0 id‖₊ ≤ M)
    (few : Fintype.card ι ≤ k) (total : ∑ v, ‖x v‖ ≤ L) :
    ∑ v, b v - P.orbitDegreeBound a - χ * (4 * (k + 1) ^ 2 * Real.log (2 * M) * L ^ 2) ≤
      ‖(cheapestLift Λ χ ((limitDigitFiltration A a (SpectralMeasure.PolynomialCoords.chart P (OnePoint.some u) ∘ W))))‖ * ‖hnFiltration (markedPointEmbedding apart) x‖ := by
  replace off := notMem_range_markedPointEmbedding apart off
  set h := hnFiltration (markedPointEmbedding apart) x
  let f := h.fibre (u : F)
  have degree : ∑ v, b v + χ * ∑ v, lipschitzHeight Λ (x v) - P.orbitDegreeBound a ≤
      ⟪(limitDigitFiltration A a (SpectralMeasure.PolynomialCoords.chart P u ∘ W)), A.reduce f⟫ := by
    rw [mul_sum, ← sum_add_distrib]
    exact le_inner_reduce_fibre_hnFiltration (fun _ => rfl) off interlaced loss
      (tests · |>.condition)
  have height : lipschitzHeight Λ f ≤
      ∑ v, lipschitzHeight Λ (x v) + 4 * (k + 1) ^ 2 * Real.log (2 * M) * L ^ 2 :=
    lipschitzHeight_fibre_hnFiltration_le (fun _ => rfl) off one_le small few total
  have centered (v) : IsCentered (x v) := (tests v).centered
  calc _ ≤ ⟪(limitDigitFiltration A a (SpectralMeasure.PolynomialCoords.chart P u ∘ W)), A.reduce f⟫ - χ * lipschitzHeight Λ f := by
        linear_combination degree + (χ : ℝ) * height
    _ ≤ ⟪(cheapestLift Λ χ ((limitDigitFiltration A a (SpectralMeasure.PolynomialCoords.chart P (OnePoint.some u) ∘ W)))), f⟫ := isGradientOn_cheapestLift.le_inner f (isCentered_fibre_hnFiltration off).mem
    _ ≤ ‖(cheapestLift Λ χ ((limitDigitFiltration A a (SpectralMeasure.PolynomialCoords.chart P (OnePoint.some u) ∘ W))))‖ * ‖h‖ := by
        grw [inner_le_norm_mul_norm, LimitBundleFiltration.norm_fibre_le]
        exact CatZeroCone.norm_nonneg _
theorem exists_meetsConditions (loss : ∀ u : 𝓞 F, A.HasFullNorm a (P.chart u ∘ W) ε)
    (gaps : P.HasSmallGaps (r • a)) (ne : r * t ≠ 0) [NeZero m] (lt : m < N)
    (few : T.length ≤ n) (near : ∀ s ∈ T, ‖s.elim 0 id‖₊ ≤ N)
    (le : P.orbitDegreeBound a + (m * (r * ((t * (profileNorm a)) ^ 2 / 2 + ε * (profileNorm a))) + n * e +
      (n * R) ^ 2 / (m * (r * t)) +
      χ * (4 * (m + n + 1) ^ 2 * Real.log (4 * N) * (m * (r * t * (profileNorm a)) + n * R) ^ 2)) ≤ d) :
    ∃ ξ : LimitBundleFiltration A, ξ.MeetsConditions (IsLightCondition P a W ε Λ χ R e T) d ∧
      (∀ o, ∃ u : 𝓞 F, dist ξ (.const o) ≤ dist ((cheapestLift Λ χ ((limitDigitFiltration A a (SpectralMeasure.PolynomialCoords.chart P (OnePoint.some u) ∘ W))))) o) ∧
      ∀ o b, (∀ u : 𝓞 F, b ≤ ⟪(cheapestLift Λ χ ((limitDigitFiltration A a (SpectralMeasure.PolynomialCoords.chart P (OnePoint.some u) ∘ W)))), o⟫) → b ≤ ⟪ξ, .const o⟫ := by
  let u (k : Fin (m + 1)) : 𝓞 F := (N + 1 + k : ℕ)
  have distinct : Function.Injective fun k => (u k : OnePoint (𝓞 F)) :=
    natCast_injective.comp ((add_right_injective _).comp Fin.val_injective)
  obtain ⟨j, least⟩ := Finite.exists_min fun k => ‖(cheapestLift Λ χ ((limitDigitFiltration A a (SpectralMeasure.PolynomialCoords.chart P (OnePoint.some (u k)) ∘ W))))‖
  let node (i : Fin m) := u (j.succAbove i)
  have nodes := distinct.comp (Fin.succAbove_right_injective (p := j))
  let ξ := meanHNFiltration (fun i => (cheapestLift Λ χ ((limitDigitFiltration A a (SpectralMeasure.PolynomialCoords.chart P (OnePoint.some (node i)) ∘ W))))) (markedPointEmbedding nodes) (r * t)
  have finite : ξ.HasFiniteDegree := ⟨_, (isGradientOn_hnFiltration ..).mem.degreeLE.smul _⟩
  refine ⟨ξ, ⟨finite, fun C _ s z b tests apart => ?meets⟩, fun o => ?dist,
    fun o b lower => le_inner_meanHNFiltration ne fun _ => lower _⟩
  case dist =>
    obtain ⟨i, farthest⟩ := Finite.exists_max fun i => dist ((cheapestLift Λ χ ((limitDigitFiltration A a (SpectralMeasure.PolynomialCoords.chart P (OnePoint.some (node i)) ∘ W))))) o
    exact ⟨node i, dist_meanHNFiltration_const_le ne farthest⟩
  let σ := Sum.elim (fun i => (node i : OnePoint (𝓞 F))) s
  have far (k w) : ↑(u k) ≠ s w := fun eq => by
    have absurd : N + 1 + k ≤ N := by simpa [← eq, u, -Nat.cast_add] using near _ (tests w).mem
    omega
  have all : σ.Injective := .sumElim nodes apart fun _ => far _
  have off : ∀ v, σ v ≠ u j :=
    Sum.forall.2 ⟨fun i => distinct.ne (j.succAbove_ne i), fun w => (far j w).symm⟩
  have small (k) : ‖u k‖₊ ≤ 2 * N := (nnnorm_natCast _).trans_le (mod_cast by omega)
  have small_σ : ∀ v, ‖(σ v).elim 0 id‖₊ ≤ 2 * N :=
    Sum.forall.2 ⟨fun _ => small _, fun w => (near _ (tests w).mem).trans (by simp [two_mul])⟩
  let x := Sum.elim (fun i => (r * t) • (cheapestLift Λ χ ((limitDigitFiltration A a (SpectralMeasure.PolynomialCoords.chart P (OnePoint.some (node i)) ∘ W))))) z
  set e' := r * ((t * (profileNorm a)) ^ 2 / 2 + ε * (profileNorm a))
  let β := Sum.elim (fun i => r * t * ‖(cheapestLift Λ χ ((limitDigitFiltration A a (SpectralMeasure.PolynomialCoords.chart P (OnePoint.some (node i)) ∘ W))))‖ ^ 2 - e') (b · - e)
  have conditions : ∀ v, IsPricedCondition P a W ε Λ χ (σ v) (x v) (β v) :=
    Sum.forall.2 ⟨fun _ => isPricedCondition_smul_cheapestLift (loss _) gaps, (tests · |>.1)⟩
  obtain ⟨card_le : (Fintype.card C : ℝ) ≤ n, light : ∑ w, ‖z w‖ ≤ n * R⟩ :=
    IsLightCondition.card_le_and_sum_norm_le tests apart few
  have values : ∑ i, r * t * ‖(cheapestLift Λ χ ((limitDigitFiltration A a (SpectralMeasure.PolynomialCoords.chart P (OnePoint.some (node i)) ∘ W))))‖ ^ 2 - m * e' + (∑ w, b w - n * e) ≤ ∑ v, β v := by
    grw [← card_le]
    simp [β]
  set L := m * (r * t * (profileNorm a)) + n * R
  have total : ∑ v, ‖x v‖ ≤ L := by
    unfold L
    grw [Fintype.sum_sum_type, ← light, ← nsmul_eq_mul, ← Fin.sum_const]
    exact add_le_add_left
      (sum_le_sum fun _ _ => norm_smul_cheapestLift_le (loss 0).isCompactlySupported) _
  set δ : ℝ := (n * R) ^ 2 / (m * (r * t))
  have long := calc ∑ i, r * t * ‖(cheapestLift Λ χ ((limitDigitFiltration A a (SpectralMeasure.PolynomialCoords.chart P (OnePoint.some (node i)) ∘ W))))‖ ^ 2 + (∑ w, b w - d + δ)
    _ ≤ ∑ v, β v - P.orbitDegreeBound a -
        χ * (4 * (m + n + 1) ^ 2 * Real.log (2 * (2 * N : ℝ≥0)) * L ^ 2) := by
        push_cast [show (2 * (2 * N) : ℝ) = 4 * N by ring]
        linarith only [le, values]
    _ ≤ ‖(cheapestLift Λ χ ((limitDigitFiltration A a (SpectralMeasure.PolynomialCoords.chart P (OnePoint.some (u j)) ∘ W))))‖ * ‖hnFiltration (markedPointEmbedding all) x‖ :=
        sum_sub_le_norm_mul_norm interlaced (loss _) conditions all off (mod_cast by omega)
          (Option.forall.2 ⟨small j, small_σ⟩) (by simpa using card_le) total
  calc ∑ w, b w - d
    _ ≤ ∑ w, b w - d + δ - (∑ w, ‖z w‖) ^ 2 / (Fintype.card (Fin m) * (r * t)) := by
        grw [Fintype.card_fin, light, add_sub_cancel_right]
        exact sum_nonneg fun _ _ => dist_nonneg
    _ ≤ parabolicDegree (markedPointEmbedding apart) z ξ :=
        le_parabolicDegree_meanHNFiltration (ν := markedPointEmbedding all) ne
          (fun _ => least _) long
end FiltrationCone
end

-- New.Lift.Pencil.Pairs
section
open NumberField Function Discrete CatZeroCone ModP DigitProfile ParabolicBundle
  MeasureTheory LimitBundleFiltration Filter
open scoped NNReal RealInnerProductSpace Topology
noncomputable section
namespace FiltrationCone.IsPencilProfile
variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {a c : κ → DigitProfile} {W : SampleSpace → κ ⊕ κ → 𝓞 F}
  {s : OnePoint (𝓞 F)} {y : A} {t ε : ℝ≥0} (ha : IsPencilProfile a c)
include ha
theorem isCondition_of_absorbsTranslation {e b : κ → DigitProfile}
    (compact : IsCompactlySupported e)
    (absorbs : A.AbsorbsTranslation e (line s ∘ W) (A.reduce y))
    (gap : ∀ x i μ, a x i μ ≠ c x i μ → b x i μ ≤ e x i μ ∧ b x i μ ≤ μ) {β}
    (le : β + ε * profileNorm e ≤ profileInner c e + ha.gapIntegral b) :
    IsLocalDegreeCondition (linearPolynomialCoords κ) (Sum.elim a c) W s β y ε := by
  let C := Sum.elim e (0 : κ → _)
  have top : A.AbsorbsTranslation C (taylorCoordsAt s ∘ W) (A.reduce y) :=
    absorbs.of_forall_eq (Sum.rec (fun x _ => ⟨x, rfl, rfl⟩) (by simp [C]))
  have value : (linearPolynomialCoords κ).ForcesLocalParabolicDegree (Sum.elim a c) C
      (profileInner c e + ha.gapIntegral b) := ha.forcesLocalParabolicDegree gap
  have norm_eq : profileNorm C = profileNorm e := by simp [C, profileNorm]
  exact ⟨C, _, compact.sumElim (compact.of_le zero_le), top, value.mono (by simpa [norm_eq])⟩
theorem isCondition_smul_of_eq_one {e : κ → DigitProfile}
    (compact : IsCompactlySupported e) (one : ∀ x, (a x).IsSupportedIn (e x))
    (absorbs : A.AbsorbsTranslation e (line s ∘ W) (A.reduce y)) {β}
    (le : β + t * (ε * profileNorm e) ≤ t * profileMass c + ha.gapWeight t) :
    IsLocalDegreeCondition (linearPolynomialCoords κ) (Sum.elim a c) W s β (t • y) ε := by
  have scaled : A.AbsorbsTranslation (t • e) (line s ∘ W) (A.reduce (t • y)) :=
    A.isConeEmbedding_reduce.map_smul .. ▸ absorbs.smul t
  let b := onAllDigits (.ramp t)
  have gap (x i μ) (ne : a x i μ ≠ c x i μ) : b i μ ≤ (t • e) x i μ ∧ b i μ ≤ μ := by
    simp [b, one x (ha.ne_zero ne), Profile.ramp, (ha.pos_of_ne ne).le]
  have mass_eq : profileInner c e = profileMass c :=
    profileInner_eq_profileMass fun x => (one x).of_le (ha.le x)
  refine ha.isCondition_of_absorbsTranslation (compact.smul t) scaled gap ?_
  rwa [profileNorm_smul, profileInner_smul_right, mass_eq, mul_left_comm]
end FiltrationCone.IsPencilProfile
end
end
