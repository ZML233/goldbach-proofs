import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M058
import Conjectures.Erdos.MerelAllDimensions.M066

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Lift.Pencil.Conditions
section
open FiltrationCone CatZeroCone NumberField Finset
open scoped NNReal RealInnerProductSpace
noncomputable section
variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F} {C : Type} [Fintype C]
  {c : C → ℝ} {z : C → A} {t : ℝ≥0} {b : ℝ} {u : 𝓞 F}
theorem FiltrationCone.natCast_injective :
    Function.Injective fun k : ℕ => ((k : 𝓞 F) : OnePoint (𝓞 F)) :=
  OnePoint.coe_injective.comp Nat.cast_injective
namespace ParabolicBundle.LimitBundleFiltration
structure MeetsConditions (ζ : LimitBundleFiltration A)
    (Test : OnePoint (𝓞 F) → A → ℝ → Prop) (d : ℝ) : Prop where
  finite : ζ.HasFiniteDegree
  sum_sub_le : ∀ ⦃C : Type⦄ [Fintype C] {s : C → OnePoint (𝓞 F)} {z : C → A} {c : C → ℝ},
    (∀ w, Test (s w) (z w) (c w)) → ∀ apart : s.Injective,
      ∑ w, c w - d ≤ parabolicDegree (markedPointEmbedding apart) z ζ
namespace MeetsConditions
variable {Test : OnePoint (𝓞 F) → A → ℝ → Prop} {d : ℝ} {ξ : LimitBundleFiltration A} {x y : A}
  (meets : ξ.MeetsConditions Test d)
include meets
theorem degree_le : ξ.degree ≤ d := by
  simpa [parabolicDegree] using
    meets.sum_sub_le (s := Empty.elim) (z := nofun) (c := nofun) nofun nofun
theorem sub_le {s} (test : Test s y b) :
    b - d ≤ localParabolicDegree (s.map (algebraMap _ F)) y ξ - ξ.degree := by
  simpa [parabolicDegree, -tsub_le_iff_right] using!
    meets.sum_sub_le (fun _ : Unit => test) (Function.injective_of_subsingleton _)
variable (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
theorem degreeLE_red_degree : (v.redBundleFiltration ξ).DegreeLE ξ.degree := by
  simpa [degreeLE_iff, parabolicDegree] using
    v.parabolicDegree_le_redBundleFiltration meets.finite (s := Empty.elim) nofun Empty.elim
theorem degreeLE_red : (v.redBundleFiltration ξ).DegreeLE d :=
  (meets.degreeLE_red_degree v).mono meets.degree_le
theorem add_sum_sub_le_of_condition_infty (hub : Test .infty y b)
    {s : C → 𝓞 F} (tests : ∀ w, Test (s w) (z w) (c w))
    (apart : Function.Injective fun w => v.toResidue (s w)) : letI ξ' := v.redBundleFiltration ξ
    b + ∑ w, c w - d ≤ ⟪ξ', const (v.red y)⟫ +
      ∑ w, localParabolicDegree (v.toResidue (s w)) (v.red (z w)) ξ' := by
  set ξ' := v.redBundleFiltration ξ
  let node : Option C → OnePoint (𝓞 F) := Option.map s
  have all : ∀ w, Test (node w) (w.elim y z) (w.elim b c) := Option.rec hub tests
  have all_apart : Function.Injective fun w => (node w).map v.toResidue := by
    simpa only [node, OnePoint.map, Option.map_map] using! Option.map_injective apart
  obtain ⟨finite, kept⟩ := v.parabolicDegree_le_redBundleFiltration meets.finite all_apart _
  have degree : b + ∑ w, c w - d ≤ localParabolicDegree .infty (v.red y) ξ' +
      ∑ w, localParabolicDegree (v.toResidue (s w)) (v.red (z w)) ξ' - ξ'.degree := by
    simpa only [parabolicDegree, Fintype.sum_option] using!
      (meets.sum_sub_le all (.of_comp all_apart)).trans kept
  linarith [finite.localParabolicDegree_le .infty (v.red y)]
variable {v} in
theorem le_localParabolicDegree {c c' d' : ℝ} {t' : ℝ≥0} (lt : t < t')
    (hub : Test .infty ((v.p * t) • y) (v.p * t * c + d'))
    {z : Fin v.p → A}
    (linear : ∀ w : Fin v.p, Test (w : 𝓞 F) (t' • z w) (t' * c'))
    (cap : ∀ w s, letI f := (v.redBundleFiltration ξ).fibre s
      ⟪f, v.red (z w)⟫ + ⟪f, v.red y⟫ ≤ c' + c) (test : Test u x b) :
    b ≤ localParabolicDegree (v.toResidue u) (v.red x) (v.redBundleFiltration ξ) +
      t' * (d - d') / (t' - t) := by
  let p := v.p
  set ξ' := v.redBundleFiltration ξ
  let g := ⟪ξ', const (v.red y)⟫
  have product : ⟪ξ', const (v.red ((p * t) • y))⟫ = p * t * g := by
    simp [g, v.red_smul, const_smul, CatZeroCone.inner_smul_right]
  have loses (w s) : localParabolicDegree s (v.red (t' • z w)) ξ' ≤ t' * (c' + c - g) := by
    have seen : g ≤ ⟪ξ'.fibre s, v.red y⟫ := inner_const_le_inner_fibre ..
    grw [localParabolicDegree_le_inner_fibre, IsDedekindDomain.HeightOneSpectrum.red_smul,
      CatZeroCone.inner_smul_right, ← cap w s, seen, add_sub_cancel_right]
  have balance : p * t * c + d' + p • (t' * c') - d ≤ p * t * g + p • (t' * (c' + c - g)) := by
    have apart : Function.Injective fun w : Fin p => v.toResidue w := fun w w' eq =>
      Fin.ext (CharP.natCast_injOn_Iio _ p w.2 w'.2 (by simpa only [map_natCast] using eq))
    grw [← Fin.sum_const, ← Fin.sum_const, ← sum_le_sum fun w _ => loses w _, ← product]
    exact meets.add_sum_sub_le_of_condition_infty v hub linear apart
  have excess : p * (g - c) * (t' - t) ≤ d - d' := by linear_combination balance
  set con := localParabolicDegree (v.toResidue u) (v.red x) ξ'
  have single : p * t * c + d' + b - d ≤ p * t * g + con := by
    simpa [← product, -tsub_le_iff_right] using! meets.add_sum_sub_le_of_condition_infty v hub
      (fun _ : Unit => test) (Function.injective_of_subsingleton _)
  have pos : (0 : ℝ) < t' - t := by simpa
  rw [← sub_le_iff_le_add', le_div_iff₀ pos]
  linear_combination (t' - t : ℝ) * single + (t : ℝ) * excess
variable {v} (good : d ≤ (v.redBundleFiltration ξ).degree) {s : OnePoint (𝓞 F)}
include good
theorem le_of_le_degree_red (test : Test s x b) :
    b ≤ localParabolicDegree (s.map (algebraMap _ F)) x ξ := by
  linarith [meets.sub_le test, (meets.degreeLE_red_degree v).degree_le]
theorem localParabolicDegree_le_red : localParabolicDegree (s.map (algebraMap _ F)) y ξ ≤
    localParabolicDegree (s.map v.toResidue) (v.red y) (v.redBundleFiltration ξ) := by
  set ξ' := v.redBundleFiltration ξ
  have kept : ∑ _ : Unit, localParabolicDegree (s.map (algebraMap _ F)) y ξ - ξ.degree ≤
      ∑ _ : Unit, localParabolicDegree (s.map v.toResidue) (v.red y) ξ' - ξ'.degree :=
    (v.parabolicDegree_le_redBundleFiltration meets.finite (s := fun _ => s)
      (Function.injective_of_subsingleton _) fun _ => y).2
  rw [Fintype.sum_unique, Fintype.sum_unique] at kept
  linarith [meets.degree_le, good]
end MeetsConditions
end ParabolicBundle.LimitBundleFiltration
end
end

-- New.Lift.DigitPoint.DigitFiltration
section
open NumberField Function Discrete CatZeroCone CatZeroCone.Ultralimit ModP
  DigitProfile Filter Topology
open scoped NNReal RealInnerProductSpace
noncomputable section
variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F} {κ κ' α β : Type}
  [Fintype κ] [Fintype κ'] {a b c : κ → DigitProfile}
  {d : κ' → DigitProfile} {V V' : SampleSpace → κ → 𝓞 F} {T : (κ → 𝓞 F) →ₗ[𝓞 F] κ' → 𝓞 F}
  {Z : SampleSpace → β} {ϱ ε : ℝ≥0} {ξ ξ' : A.LimitFiltrationModP} {Θ : Type} [Finite Θ]
  [Nonempty Θ] {u : Θ → κ → 𝓞 F} {W : SampleSpace → Θ}
section
namespace FiltrationCone
end FiltrationCone
open FiltrationCone
section Stage
abbrev FiltrationCone.Stage.residue (k : Stage F) : (κ → 𝓞 F) →+* κ → ZMod (k.2.p ^ k.1) :=
  (k.2.toZModPow k.1).compLeft κ
variable (A) (k : Stage F)
def FiltrationCone.spectralMeasure : SpectralMeasure (A.fibre k.2.ideal) k.1.factorial :=
  (exists_spectralMeasure ..).some
abbrev FiltrationCone.digitFiltrationModP (a : κ → DigitProfile) :
    CenteredFamily (A.fibre k.2.ideal).M.Filtration (κ → ZMod (k.2.p ^ k.1)) :=
  (A.spectralMeasure k).piFiltration k.1 a
open scoped Classical
variable (T) in
def FiltrationCone.Stage.linearMap : (κ → ZMod (k.2.p ^ k.1)) →+ κ' → ZMod (k.2.p ^ k.1) :=
  (T.toMatrix'.map (k.2.toZModPow k.1)).toLin'.toAddMonoidHom
omit [Fintype κ'] in
theorem FiltrationCone.residue_comp (V : α → κ → 𝓞 F) : k.residue ∘ T ∘ V = k.linearMap T ∘ k.residue ∘ V :=
  funext₂ fun o i => by simpa using! (k.2.toZModPow k.1).map_mulVec T.toMatrix' (V o) i
omit [Fintype κ'] in
theorem FiltrationCone.linearMap_toLin' [DecidableEq κ] (M : Matrix κ' κ (𝓞 F)) :
    ⇑(k.linearMap M.toLin') = (M.map (k.2.toZModPow k.1)).mulVec := by
  ext
  simp [Stage.linearMap, Matrix.mulVec, dotProduct, Pi.single_apply]
omit [Fintype κ'] in
theorem FiltrationCone.linearMap_funLeft (e : κ' → κ) : ⇑(k.linearMap (.funLeft _ _ e)) = (· ∘ e) := by
  ext
  simp [Stage.linearMap, Matrix.mulVec, dotProduct, Pi.single_apply]
theorem FiltrationCone.digitFiltrationModP_leAlong (graded : DependsOnHeavier T d a) :
    (A.digitFiltrationModP k d).LeAlong (k.linearMap T) (A.digitFiltrationModP k a) := by
  refine SpectralMeasure.piFiltration_leAlong _ fun i j ne => graded i j ?_
  rw [LinearMap.toMatrix'_toLin'] at ne
  exact ne_zero_of_map (f := k.2.toZModPow k.1) ne
end Stage
variable (F) in
theorem FiltrationCone.eventually_le_depth (n : ℕ) : ∀ᶠ k : Stage F in (FiltrationCone.stageUltrafilter F), n ≤ k.1 :=
  tendsto_fst_stageUltrafilter.eventually (Nat.hyperfilter_le_atTop (eventually_ge_atTop n))
theorem FiltrationCone.eventually_surjective_linearMap {g : (κ → 𝓞 F) →ₗ[𝓞 F] κ → 𝓞 F} (det : g.det ≠ 0) :
    ∀ᶠ k : Stage F in (FiltrationCone.stageUltrafilter F), Surjective (k.linearMap g) := by
  classical
  filter_upwards [eventually_isUnit det] with k unit
  have invertible : IsUnit (g.toMatrix'.map (k.2.toZModPow k.1)).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, LinearMap.det_toMatrix']
    exact unit.map (PadicInt.toZModPow k.1)
  exact Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 invertible)
variable (A)
omit [Fintype κ] in
theorem FiltrationCone.eventually_isInRange (ha : IsCompactlySupported a) :
    ∀ᶠ k : Stage F in (FiltrationCone.stageUltrafilter F), ∀ i, SpectralMeasure.IsInRange k.2.p k.1.factorial k.1 (a i) := by
  obtain @⟨n, lo, hi, pos, inside⟩ := ha
  filter_upwards [eventually_le_depth F n, eventually_le_prime (·.factorial * hi),
    (tendsto_factorial_stageUltrafilter.atTop_mul_const pos).eventually_ge_atTop 1]
    with k deep le_p one_le i
  have scale_pos : (0 : ℝ) < k.1.factorial := mod_cast k.1.factorial_pos
  exact (inside i).mono deep ((div_le_iff₀' scale_pos).2 one_le) ((le_div_iff₀' scale_pos).2 le_p)
theorem FiltrationCone.dist_restrict_apply_le (hW : Uniform W) (le : a ≤ ϱ • 1) (k : Stage F)
    (u u' : Θ → κ → 𝓞 F) :
    dist (((CenteredFamily.restrict (digitFiltrationModP A k a) (Stage.residue k ∘ u))) W) (((CenteredFamily.restrict (digitFiltrationModP A k a) (Stage.residue k ∘ u'))) W) ≤ 2 * ϱ * √(entropy ((u - u') ∘ W)) := by
  obtain ⟨y, absorbs, short⟩ := CenteredFamily.exists_leAlong_norm_le
    ((A.spectralMeasure k).piFiltration_le_smul_one le) k.residue (u - u') hW
  rw [map_comp_sub] at absorbs
  calc _ ≤ 2 * ‖y‖ := (CenteredFamily.dist_apply ..).trans_le absorbs.dist_restrict_restrict_le
    _ ≤ _ := by grw [short, mul_assoc]
open Classical in
variable (a V) in
def FiltrationCone.limitDigitFiltration : A.LimitFiltrationModP :=
  if h : DependsOnFinite V then ofFamily (FiltrationCone.stageUltrafilter F) fun k => ((CenteredFamily.restrict (digitFiltrationModP A k a) (Stage.residue k ∘ (V ∘ ofPattern h.choose)))) (pattern _)
  else 0
variable (a u) in
theorem FiltrationCone.represents_limitDigitFiltration (hW : Uniform W) :
    Represents (fun k => ((CenteredFamily.restrict (digitFiltrationModP A k a) (Stage.residue k ∘ u))) W) (A.limitDigitFiltration a (u ∘ W)) where
  bounded := by
    obtain ⟨ϱ, le⟩ := exists_le_smul_one a
    refine isBoundedUnder_of ⟨2 * ϱ * √(entropy (u ∘ W)), fun k => ?_⟩
    calc _ = dist (((CenteredFamily.restrict (digitFiltrationModP A k a) (Stage.residue k ∘ u))) W) (((CenteredFamily.restrict (digitFiltrationModP A k a) (Stage.residue k ∘ 0))) W) := by simp [norm_def]
      _ ≤ _ := by simpa using A.dist_restrict_apply_le hW le k u 0
  ofFamily_eq := by
    have hV := hW.dependsOnFinite.comp u
    have same : u ∘ W = ((u ∘ W) ∘ ofPattern hV.choose) ∘ pattern _ :=
      (comp_ofPattern_comp_pattern hV.choose_spec).symm
    rw [limitDigitFiltration, dite_eq_left hV]
    congr with k : 1
    exact CenteredFamily.restrict_apply_eq hW (uniform_pattern _) congr(k.residue ∘ $same)
theorem FiltrationCone.limitDigitFiltration_smul (t : ℝ≥0) :
    A.limitDigitFiltration (t • a) V = t • A.limitDigitFiltration a V := by
  by_cases hV : DependsOnFinite V
  ·
    obtain ⟨I, u, rfl⟩ := hV.exists_eq_comp_pattern
    have stage (k) : (CenteredFamily.restrict (digitFiltrationModP A k (t • a)) (Stage.residue k ∘ u)) = t • (CenteredFamily.restrict (digitFiltrationModP A k a) (Stage.residue k ∘ u)) := by
      rw [CenteredFamily.smul_joinAlong, smul_zero, ← SpectralMeasure.piFiltration_smul]
    have limit (a) := A.represents_limitDigitFiltration a u (uniform_pattern I)
    exact (limit (t • a)).unique ((limit a).smul t) (by simp [stage])
  · simp [limitDigitFiltration, hV]
@[simp] theorem FiltrationCone.limitDigitFiltration_zero : A.limitDigitFiltration 0 V = 0 := by
  rw [← zero_smul ℝ≥0 (0 : κ → DigitProfile), limitDigitFiltration_smul, zero_smul]
theorem FiltrationCone.smul_limitDigitFiltration (g : LocalPerm) :
    g • A.limitDigitFiltration a V = A.limitDigitFiltration a (g • V) := by
  by_cases hV : DependsOnFinite V
  · obtain ⟨I, u, rfl⟩ := hV.exists_eq_comp_pattern
    have hW := uniform_pattern I
    exact ((A.represents_limitDigitFiltration a u hW).group_smul g).unique
      (A.represents_limitDigitFiltration a u (hW.smul g))
      fun _ => CenteredFamily.smul_apply_eq_apply_smul _ g hW
  · have hgV : ¬DependsOnFinite (g • V) :=
      fun h => hV (by simpa only [inv_smul_smul] using h.smul g⁻¹)
    rw [limitDigitFiltration, limitDigitFiltration, dite_eq_right hV,
      dite_eq_right hgV, group_smul_zero]
theorem FiltrationCone.limitDigitFiltration_linearMap (hV : DependsOnFinite V)
    (same : ∀ᶠ k in (FiltrationCone.stageUltrafilter F), ∃ h, (A.digitFiltrationModP k d).comap (Stage.linearMap T k) h =
      A.digitFiltrationModP k a) :
    A.limitDigitFiltration d (T ∘ V) = A.limitDigitFiltration a V := by
  obtain ⟨I, u, rfl⟩ := hV.exists_eq_comp_pattern
  have hW := uniform_pattern I
  refine ((A.represents_limitDigitFiltration d (T ∘ u) hW).congr ?_).unique
    (A.represents_limitDigitFiltration a u hW) fun _ => rfl
  filter_upwards [same] with k ⟨_, eq⟩
  rw [← eq, CenteredFamily.restrict_comap, residue_comp]
theorem FiltrationCone.limitDigitFiltration_comp (e : κ' ↪ κ) (hV : DependsOnFinite V)
    (zero : ∀ i ∉ Set.range e, a i = 0) :
    A.limitDigitFiltration (a ∘ e) (V · ∘ e) = A.limitDigitFiltration a V := by
  refine A.limitDigitFiltration_linearMap (T := .funLeft _ _ e) hV (.of_forall fun k => ?_)
  rw [linearMap_funLeft]
  exact ⟨_, (A.spectralMeasure k).piFiltration_comp_comap e zero⟩
variable (a V) in
structure FiltrationCone.HasFullNorm (ε : ℝ≥0 := 0) : Prop where
  isCompactlySupported : IsCompactlySupported a
  dependsOnFinite : DependsOnFinite V
  le_norm_sq_add : profileInner a a ≤ ‖A.limitDigitFiltration a V‖ ^ 2 + ε ^ 2
theorem FiltrationCone.reduce_info (hZ : DependsOnFinite Z) :
    Represents (fun _ => info _ Z) (A.reduce (info _ Z)) := by
  obtain ⟨I, hI⟩ := id hZ
  let x : A.FiltrationsModP := fun _ => info _ Z
  let r := ‖info A Z‖
  have norm_eq (k) : ‖x k‖ = r :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ((norm_info_sq hZ).trans (norm_info_sq hZ).symm)
  let τ := ofFamily (FiltrationCone.stageUltrafilter F) x
  have limit : Represents x τ := ⟨isBoundedUnder_of ⟨r, (norm_eq · |>.le)⟩, rfl⟩
  have short : ‖τ‖ ≤ r := le_of_tendsto' limit.tendsto_norm (norm_eq · |>.le)
  have embeds := A.isConeEmbedding_reduce
  let y := embeds.nearest τ
  have on_Z : DependsOnVar y Z := .nearest embeds reduce_smul fun g hg =>
    (limit.group_smul g).unique limit fun _ => dependsOnVar_info g hg
  let f : A := EntropyCone.point _ (.block 1 I)
  have stage (k) : ⟪EntropyCone.point _ (.block 1 I), x k⟫ = r ^ 2 := by
    simp only [← norm_eq k, x, info_eq_condProj hI, inner_condProj_self]
  have seen := calc r ^ 2
    _ ≤ ⟪A.reduce f, τ⟫ := ge_of_tendsto' ((reduce_point _).tendsto_inner limit) (stage · |>.ge)
    _ ≤ ⟪f, y⟫ := by grw [inner_comm, embeds.inner_le_inner_nearest, inner_comm]
    _ ≤ ⟪condProj Z f, y⟫ := on_Z.inner_le_inner_condProj ..
    _ = ⟪info A Z, y⟫ := by rw [info_eq_condProj hI]
  have lift : info A Z = y :=
    eq_of_norm_le_of_sq_le_inner le_rfl ((embeds.norm_nearest_le τ).trans short) seen
  have long : ‖τ‖ ≤ ‖y‖ := lift ▸ short
  have unmoved : A.reduce y = τ := embeds.apply_nearest_of_norm_le long
  rwa [lift, unmoved]
theorem FiltrationCone.inner_limitDigitFiltration_info (indep : Independent Z V) :
    ⟪A.reduce (ϱ • info _ Z), A.limitDigitFiltration a V⟫ = 0 := by
  obtain ⟨_, _, E, W, f, u, joint, rfl, rfl⟩ := indep
  obtain ⟨_, _⟩ := And.intro joint.snd.finite joint.snd.nonempty
  have apart : Independent (f ∘ E) W := joint.independent.comp_left f
  have stage (k) : ⟪info _ (f ∘ E), ((CenteredFamily.restrict (digitFiltrationModP A k a) (Stage.residue k ∘ u))) W⟫ = 0 :=
    apart.inner_eq_zero dependsOnVar_info (CenteredFamily.dependsOnVar _ joint.snd)
  have limit : ⟪A.reduce (info _ (f ∘ E)), A.limitDigitFiltration a (u ∘ W)⟫ = 0 := by
    simpa [stage, eq_comm] using
      (A.reduce_info apart.left).tendsto_inner (A.represents_limitDigitFiltration a u joint.snd)
  rw [A.isConeEmbedding_reduce.map_smul, CatZeroCone.inner_smul_left, limit, mul_zero]
section Compact
variable (ha : IsCompactlySupported a)
include ha
theorem FiltrationCone.eventually_inner_sum_eq (b : κ → DigitProfile) :
    ∀ᶠ k in (FiltrationCone.stageUltrafilter F), ⟪A.digitFiltrationModP k a, A.digitFiltrationModP k b⟫ = profileInner a b :=
  (eventually_isInRange ha).mono fun _ => SpectralMeasure.inner_piFiltration_eq
theorem FiltrationCone.eventually_norm_sum_eq : ∀ᶠ k in (FiltrationCone.stageUltrafilter F), ‖A.digitFiltrationModP k a‖ = profileNorm a :=
  (eventually_isInRange ha).mono fun _ => SpectralMeasure.norm_piFiltration_eq
theorem FiltrationCone.tendsto_norm_sq_sub (hW : Uniform W) :
    Tendsto (fun k => ‖A.digitFiltrationModP k a‖ ^ 2 - ‖(CenteredFamily.restrict (digitFiltrationModP A k a) (Stage.residue k ∘ u))‖ ^ 2) (FiltrationCone.stageUltrafilter F)
      (𝓝 (profileInner a a - ‖A.limitDigitFiltration a (u ∘ W)‖ ^ 2)) := by
  refine (((A.represents_limitDigitFiltration a u hW).tendsto_norm.pow 2).const_sub _).congr' ?_
  filter_upwards [A.eventually_inner_sum_eq ha a] with k inner_eq
  rw [← inner_eq, inner_self, CenteredFamily.norm_apply]
theorem FiltrationCone.norm_limitDigitFiltration_le : ‖A.limitDigitFiltration a V‖ ≤ profileNorm a := by
  by_cases hV : DependsOnFinite V
  · obtain ⟨I, u, rfl⟩ := hV.exists_eq_comp_pattern
    refine le_of_tendsto (A.represents_limitDigitFiltration a u (uniform_pattern I)).tendsto_norm
      ((A.eventually_norm_sum_eq ha).mono fun k norm_eq => ?_)
    grw [CenteredFamily.norm_apply, CenteredFamily.norm_restrict_le, norm_eq]
  · simp [limitDigitFiltration, hV]
theorem FiltrationCone.norm_limitDigitFiltration_sq_le : ‖A.limitDigitFiltration a V‖ ^ 2 ≤ profileInner a a := by
  grw [A.norm_limitDigitFiltration_le ha, profileNorm_sq]
  exact CatZeroCone.norm_nonneg _
end Compact
variable {A} in
theorem FiltrationCone.HasFullNorm.exists_tendsto_sqrt_norm_sq_sub (h : A.HasFullNorm a (u ∘ W) ε)
    (hW : Uniform W) : ∃ δ ≤ (ε : ℝ),
      Tendsto (fun k => √(‖A.digitFiltrationModP k a‖ ^ 2 - ‖(CenteredFamily.restrict (digitFiltrationModP A k a) (Stage.residue k ∘ u))‖ ^ 2)) (FiltrationCone.stageUltrafilter F) (𝓝 δ) :=
  ⟨_, Real.sqrt_le_iff.2 ⟨ε.2, sub_le_iff_le_add'.2 h.le_norm_sq_add⟩,
    (A.tendsto_norm_sq_sub h.isCompactlySupported hW).sqrt⟩
variable {A} in
theorem FiltrationCone.HasFullNorm.le_inner_limitDigitFiltration (h : A.HasFullNorm a V ε) (hW : Uniform W)
    (eq : u ∘ W = V) {z : ∀ _, CenteredFamily ..} {γ r : ℝ} (limit : Represents (z · W) ξ)
    (absorbs : ∀ᶠ k in (FiltrationCone.stageUltrafilter F), ∃ m, LeAlong (k.residue ∘ u) m (z k) ∧
      γ ≤ ⟪A.digitFiltrationModP k a, m⟫ ∧ ‖m‖ ≤ r) :
    γ ≤ ⟪A.limitDigitFiltration a V, ξ⟫ + ε * r := by
  subst eq
  obtain ⟨δ, δ_le, loss⟩ := h.exists_tendsto_sqrt_norm_sq_sub hW
  have r_nonneg : 0 ≤ r :=
    absorbs.exists.elim fun _ ⟨_, _, _, short⟩ => (CatZeroCone.norm_nonneg _).trans short
  have stage : ∀ᶠ k in (FiltrationCone.stageUltrafilter F), γ ≤ ⟪((CenteredFamily.restrict (digitFiltrationModP A k a) (Stage.residue k ∘ u))) W, z k W⟫ +
      √(‖A.digitFiltrationModP k a‖ ^ 2 - ‖(CenteredFamily.restrict (digitFiltrationModP A k a) (Stage.residue k ∘ u))‖ ^ 2) * r := by
    filter_upwards [absorbs] with k ⟨m, le, large, short⟩
    grw [large, le.inner_le_inner_restrict, short, CenteredFamily.inner_apply]
  have inner := (A.represents_limitDigitFiltration a u hW).tendsto_inner limit
  calc γ ≤ ⟪A.limitDigitFiltration a (u ∘ W), ξ⟫ + δ * r :=
        ge_of_tendsto (inner.add (loss.mul_const r)) stage
    _ ≤ _ := by grw [δ_le]
variable (a V ξ) in
def FiltrationCone.AbsorbsTranslation : Prop :=
  ∀ᶠ I in atTop, ∃ z : ∀ _, CenteredFamily .., Represents (z · (pattern I)) ξ ∧
    ∀ k : Stage F, LeAlong (k.residue ∘ V ∘ ofPattern I) (A.digitFiltrationModP k a) (z k)
theorem FiltrationCone.absorbsTranslation_limitDigitFiltration (hV : DependsOnFinite V) :
    A.AbsorbsTranslation a V (A.limitDigitFiltration a V) := by
  filter_upwards [hV.eventually_comp_pattern] with I eq
  refine ⟨_, ?_, fun _ => CenteredFamily.leAlong_joinAlong_left (z := 0)⟩
  simpa only [eq] using A.represents_limitDigitFiltration a (V ∘ ofPattern I) (uniform_pattern I)
theorem FiltrationCone.absorbsTranslation_info (hZ : DependsOnFinite Z) (factors : V.FactorsThrough Z)
    (le : a ≤ ϱ • 1) :
    A.AbsorbsTranslation a V (A.reduce (ϱ • info _ Z)) := by
  obtain ⟨f, rfl⟩ := (factorsThrough_iff _).1 factors
  filter_upwards [hZ.eventually_comp_pattern] with I eq
  let ψ := Z ∘ ofPattern I
  refine ⟨fun _ => ϱ • infoComp _ ψ, ?_, fun k => CenteredFamily.leAlong_infoComp
    ((A.spectralMeasure k).piFiltration_le_smul_one le) (k.residue ∘ f) ψ⟩
  suffices Represents (fun _ => ϱ • info _ Z) (ϱ • A.reduce (info _ Z)) by
    simpa [infoComp_apply _ (uniform_pattern I), ψ, eq, A.isConeEmbedding_reduce.map_smul]
  exact (A.reduce_info hZ).smul ϱ
namespace FiltrationCone.AbsorbsTranslation
variable {A} (h : A.AbsorbsTranslation a V ξ)
include h
theorem smul (t : ℝ≥0) : A.AbsorbsTranslation (t • a) V (t • ξ) :=
  h.mono fun _ ⟨z, hz, le⟩ => ⟨(t • z ·), by simpa using hz.smul t,
    fun k => by simpa only [SpectralMeasure.piFiltration_smul] using (le k).smul t⟩
theorem coneAdd (h' : A.AbsorbsTranslation a V' ξ') : A.AbsorbsTranslation a (V + V') ((ConeAdd.coneAdd ξ ξ')) := by
  filter_upwards [h, h'] with I ⟨z, hz, le⟩ ⟨z', hz', le'⟩
  exact ⟨fun k => (ConeAdd.coneAdd (z k) (z' k)), by simpa using hz.coneAdd hz', fun k =>
    ((le k).add_coneAdd (le' k)).congr fun _ => (map_add ..).symm⟩
theorem of_forall_eq {W : SampleSpace → κ' → 𝓞 F}
    (among : ∀ j, d j ≠ 0 → ∃ i, d j = a i ∧ (W · j) = (V · i)) : A.AbsorbsTranslation d W ξ := by
  filter_upwards [h] with I ⟨z, hz, le⟩
  refine ⟨z, hz, fun k => (le k).piFiltration_of_forall_eq fun j ne => ?_⟩
  obtain ⟨i, weight, entry⟩ := among j ne
  exact ⟨i, weight, fun _ => congrArg (k.2.toZModPow k.1) (congrFun entry _).symm⟩
variable (T) in
theorem comp (graded : DependsOnHeavier T d a) : A.AbsorbsTranslation d (T ∘ V) ξ :=
  h.mono fun _ ⟨z, hz, le⟩ => ⟨z, hz, fun k => by
    simpa only [comp_assoc, residue_comp] using
      (A.digitFiltrationModP_leAlong k graded).trans (le k)⟩
theorem zero : A.AbsorbsTranslation d 0 ξ := h.comp 0 (by simp)
theorem of_le (le : b ≤ a) : A.AbsorbsTranslation b V ξ := h.comp .id (by simp [le _])
theorem neg : A.AbsorbsTranslation a (-V) ξ := (h.comp (d := a) (-.id) (by simp) :)
theorem profileInner_le_inner (ha : IsCompactlySupported a)
    (hb : A.HasFullNorm b V ε) :
    profileInner b a ≤ ⟪A.limitDigitFiltration b V, ξ⟫ + ε * profileNorm a := by
  obtain ⟨I, ⟨z, limit : Represents (z · (pattern I)) ξ, absorbs⟩,
      determined : (V ∘ ofPattern I) ∘ pattern I = V⟩ :=
    (h.and hb.dependsOnFinite.eventually_comp_pattern).exists
  refine hb.le_inner_limitDigitFiltration (uniform_pattern I) determined limit ?_
  filter_upwards [A.eventually_inner_sum_eq hb.isCompactlySupported a, A.eventually_norm_sum_eq ha]
    with k inner_eq norm_eq
  exact ⟨A.digitFiltrationModP k a, absorbs k, inner_eq.ge, norm_eq.le⟩
end FiltrationCone.AbsorbsTranslation
section Noise
variable {γ : Stage F → Type} {Y : ∀ k, SampleSpace → γ k} {x x' : A.FiltrationsModP}
  {η : A.LimitFiltrationModP}
variable (V) in
structure FiltrationCone.Noise where
  sites : Finset Site
  determines : V.FactorsThrough (pattern sites)
  residues (k : Stage F) : SampleSpace → κ → ZMod (k.2.p ^ k.1)
  uniform_pair (k : Stage F) : Uniform (pair (residues k) (pattern sites))
theorem Discrete.DependsOnFinite.nonempty_noise (hV : DependsOnFinite V) :
    Nonempty (Noise V) :=
  have ⟨I, hI⟩ := hV
  ⟨I, hI, _, fun _ => ((uniform_pattern I).exists_uniform_pair _).choose_spec⟩
variable (N : Noise V)
def FiltrationCone.Noise.uniformModel (k : Stage F) := N.residues k + k.residue ∘ V
omit [Fintype κ] in
theorem FiltrationCone.Noise.uniform_uniformModel (k : Stage F) : Uniform (N.uniformModel k) := by
  obtain ⟨I, hI, B, joint⟩ := N
  obtain ⟨u, rfl⟩ := (factorsThrough_iff _).1 hI
  exact ((joint k).shear (k.residue ∘ u)).fst
variable {A} (η Y) in
def FiltrationCone.projBesideNoise (ξ : A.LimitFiltrationModP) : A.LimitFiltrationModP :=
  ((ConeAdd.coneAdd η ξ)).map fun k => condProj (Y k)
theorem FiltrationCone.dist_projBesideNoise_le :
    dist (projBesideNoise Y η ξ) (projBesideNoise Y η ξ') ≤ dist ξ ξ' := by
  grw [projBesideNoise, projBesideNoise, dist_map_le (fun _ => lipschitzWith_condProj _)
    fun _ => (DependsOnVar.zero _).condProj_eq_self, dist_coneAdd_coneAdd_le]
  simp
variable {A} in
theorem FiltrationCone.represents_projBesideNoise (hη : Represents x' η) (hx : Represents x ξ) :
    Represents (fun k => condProj (Y k) ((ConeAdd.coneAdd (x' k) (x k)))) (projBesideNoise Y η ξ) :=
  (hη.coneAdd hx).map (fun _ => lipschitzWith_condProj _)
    fun _ => (DependsOnVar.zero _).condProj_eq_self
variable (a) in
structure FiltrationCone.ExchangedByNoise (x : A.FiltrationsModP) (ξ : A.LimitFiltrationModP) : Prop where
  forth : Represents x ((projBesideNoise (Noise.uniformModel N) (ofFamily (FiltrationCone.stageUltrafilter F) fun k => digitFiltrationModP A k a (Noise.residues N k))) ξ)
  back : projBesideNoise (fun _ => pattern N.sites) (ofFamily (FiltrationCone.stageUltrafilter F) fun k => digitFiltrationModP A k a (Noise.residues N k)) ((projBesideNoise (Noise.uniformModel N) (ofFamily (FiltrationCone.stageUltrafilter F) fun k => digitFiltrationModP A k a (Noise.residues N k))) ξ) = ξ
variable {A N}
namespace FiltrationCone.ExchangedByNoise
variable (h : A.ExchangedByNoise a N x ξ) (h' : A.ExchangedByNoise a N x' ξ')
include h h'
theorem dist_eq : dist ((projBesideNoise (Noise.uniformModel N) (ofFamily (FiltrationCone.stageUltrafilter F) fun k => digitFiltrationModP A k a (Noise.residues N k))) ξ) ((projBesideNoise (Noise.uniformModel N) (ofFamily (FiltrationCone.stageUltrafilter F) fun k => digitFiltrationModP A k a (Noise.residues N k))) ξ') = dist ξ ξ' :=
  le_antisymm A.dist_projBesideNoise_le
    ((congrArg₂ dist h.back h'.back).ge.trans A.dist_projBesideNoise_le)
theorem tendsto_dist : Tendsto (fun k => dist (x k) (x' k)) (FiltrationCone.stageUltrafilter F) (𝓝 (dist ξ ξ')) :=
  h.dist_eq h' ▸ h.forth.tendsto_dist h'.forth
theorem tendsto_inner (zero : A.ExchangedByNoise a N 0 0) :
    Tendsto (fun k => ⟪x k, x' k⟫) (FiltrationCone.stageUltrafilter F) (𝓝 ⟪ξ, ξ'⟫) := by
  simpa only [CatZeroCone.inner_def, CatZeroCone.norm_def] using!
    ((((h.tendsto_dist zero).pow 2).add ((h'.tendsto_dist zero).pow 2)).sub
      ((h.tendsto_dist h').pow 2)).div_const 2
end FiltrationCone.ExchangedByNoise
end Noise
variable {A}
namespace FiltrationCone.HasFullNorm
variable (h : A.HasFullNorm a V)
include h
theorem norm_limitDigitFiltration_sq : ‖A.limitDigitFiltration a V‖ ^ 2 = profileInner a a :=
  (A.norm_limitDigitFiltration_sq_le h.isCompactlySupported).antisymm
    (by simpa using h.le_norm_sq_add)
theorem profileInner_le_inner (absorbs : A.AbsorbsTranslation b V ξ) :
    profileInner a b ≤ ⟪A.limitDigitFiltration a V, ξ⟫ := by
  obtain @⟨n, lo, hi, pos, inside⟩ := h.isCompactlySupported
  obtain ⟨s, le⟩ := exists_le_smul_one b
  let c (k) := b k ⊓ s • window n lo hi
  have compact : IsCompactlySupported c :=
    ⟨pos, fun k => ((isSupportedIn_window ..).smul s).of_le fun _ _ => min_le_right ..⟩
  have cut : A.AbsorbsTranslation c V ξ := absorbs.of_le fun _ _ _ => min_le_left ..
  calc profileInner a b = profileInner a c :=
        profileInner_congr fun k j μ ne => by simpa [c, inside k ne] using le k j μ
    _ ≤ _ := by simpa using cut.profileInner_le_inner compact h
set_option maxHeartbeats 800000 in
theorem exchangedByNoise_limitDigitFiltration (N : Noise V)
    (onto : ∀ᶠ k in (FiltrationCone.stageUltrafilter F), Surjective (Stage.linearMap T k)) (graded : DependsOnHeavier T d a) :
    A.ExchangedByNoise a N (fun k => A.digitFiltrationModP k d (k.linearMap T ∘ N.uniformModel k))
      (A.limitDigitFiltration d (T ∘ V)) := by
  obtain ⟨I, hI, B, joint⟩ := N
  obtain ⟨u, rfl⟩ := (factorsThrough_iff _).1 hI
  set S := Noise.uniformModel ⟨I, hI, B, joint⟩
  let n (k) := A.digitFiltrationModP k a (B k)
  let e (k) := ((CenteredFamily.restrict (digitFiltrationModP A k d) (Stage.residue k ∘ (T ∘ u)))) (pattern I)
  let s (k) := A.digitFiltrationModP k d (k.linearMap T ∘ S k)
  let η := ofFamily (FiltrationCone.stageUltrafilter F) n
  set τ := A.limitDigitFiltration d (T ∘ u ∘ pattern I)
  have norms : ∀ᶠ k in (FiltrationCone.stageUltrafilter F), ‖A.digitFiltrationModP k a‖ = profileNorm a :=
    A.eventually_norm_sum_eq h.isCompactlySupported
  have hn : Represents n η := ⟨⟨_, by simpa [n] using norms.mono fun _ => Eq.le⟩, rfl⟩
  have he : Represents e τ := A.represents_limitDigitFiltration d _ (uniform_pattern I)
  let ε (k) := √(‖A.digitFiltrationModP k a‖ ^ 2 - ‖(CenteredFamily.restrict (digitFiltrationModP A k a) (Stage.residue k ∘ u))‖ ^ 2)
  let δ (k) := √(ε k * (ε k + 2 * profileNorm a))
  have exchange : ∀ᶠ k in (FiltrationCone.stageUltrafilter F), dist (condProj (S k) ((ConeAdd.coneAdd (n k) (e k)))) (s k) ≤ δ k ∧
      dist (condProj (pattern I) ((ConeAdd.coneAdd (n k) (s k)))) (e k) ≤ δ k := by
    filter_upwards [onto, norms] with k onto norm_eq
    have balanced := IsBalanced.of_surjective_addMonoidHom (k.linearMap T) onto
    let m := (A.digitFiltrationModP k d).comap _ balanced
    have below : m ≤ A.digitFiltrationModP k a :=
      (A.digitFiltrationModP_leAlong k graded).comap_left _ balanced rfl
    have at_S : m (S k) = s k := CenteredFamily.comap_apply _ _ _ (Noise.uniform_uniformModel _ k)
    have at_V : m.restrict (k.residue ∘ u) (pattern I) = e k := by
      simp only [m, e, CenteredFamily.restrict_comap, residue_comp]
    simp only [δ, ← at_S, ← at_V, ← norm_eq]
    have bound := ModP.CenteredFamily.LeAlong.dist_condProj_coneAdd_le
      (m := m) (v := A.digitFiltrationModP k a) (ψ := k.residue ∘ u)
      (B := B k) (T := pattern I) (joint k) below
    exact bound
  have loss : Tendsto ε (FiltrationCone.stageUltrafilter F) (𝓝 0) := by
    simpa [h.norm_limitDigitFiltration_sq] using
      (A.tendsto_norm_sq_sub (u := u) h.isCompactlySupported (uniform_pattern I)).sqrt
  have error : Tendsto δ (FiltrationCone.stageUltrafilter F) (𝓝 0) := by simpa using (loss.mul (loss.add_const _)).sqrt
  have forth : Represents s (projBesideNoise S η τ) :=
    (represents_projBesideNoise hn he).congr_dist (exchange.mono fun _ => And.left) error
  have back : Represents e (projBesideNoise (fun _ => pattern I) η (projBesideNoise S η τ)) :=
    (represents_projBesideNoise hn forth).congr_dist (exchange.mono fun _ => And.right) error
  exact ⟨forth, back.unique he fun _ => rfl⟩
theorem exchangedByNoise_zero (N : Noise V) : A.ExchangedByNoise a N 0 0 := by
  simpa [SpectralMeasure.piFiltration_zero] using! h.exchangedByNoise_limitDigitFiltration N
    (T := .id) (d := 0) (eventually_surjective_linearMap (by simp)) (by simp)
theorem inner_limitDigitFiltration_comp {e : κ' → κ} (he : Injective e) {b c} (le : b ≤ a ∘ e)
    (le' : c ≤ a ∘ e) : ⟪A.limitDigitFiltration b (V · ∘ e), A.limitDigitFiltration c (V · ∘ e)⟫ =
      profileInner b c := by
  obtain ⟨N⟩ := h.dependsOnFinite.nonempty_noise
  let T : (κ → 𝓞 F) →ₗ[𝓞 F] κ' → 𝓞 F := .funLeft _ _ e
  have onto (k : Stage F) : Surjective (k.linearMap T) :=
    linearMap_funLeft k e ▸ he.surjective_comp_right
  let x (d) (k) := A.digitFiltrationModP k d (k.linearMap T ∘ N.uniformModel k)
  let τ (d) := A.limitDigitFiltration d (T ∘ V)
  have exchange {d} (le : d ≤ a ∘ e) : A.ExchangedByNoise a N (x d) (τ d) :=
    h.exchangedByNoise_limitDigitFiltration N (.of_forall onto)
      (by simpa [T, Pi.single_apply] using! le)
  have limit : Tendsto (fun k => ⟪x b k, x c k⟫) (FiltrationCone.stageUltrafilter F) (𝓝 ⟪τ b, τ c⟫) :=
    (exchange le).tendsto_inner (exchange le') (h.exchangedByNoise_zero N)
  have gram : ∀ᶠ k in (FiltrationCone.stageUltrafilter F), ⟪x b k, x c k⟫ = profileInner b c := by
    simpa [x] using A.eventually_inner_sum_eq ((h.isCompactlySupported.comp e).of_le le) c
  exact tendsto_nhds_unique limit (tendsto_nhds_of_eventually_eq gram)
theorem inner_limitDigitFiltration (le : b ≤ a) (le' : c ≤ a) :
    ⟪A.limitDigitFiltration b V, A.limitDigitFiltration c V⟫ = profileInner b c :=
  h.inner_limitDigitFiltration_comp injective_id le le'
theorem comp_of_le {e : κ' → κ} (he : Injective e) (le : d ≤ a ∘ e) : A.HasFullNorm d (V · ∘ e) :=
  ⟨(h.isCompactlySupported.comp e).of_le le, h.dependsOnFinite.comp (· ∘ e),
    by simpa [inner_self] using (h.inner_limitDigitFiltration_comp he le le).ge⟩
theorem of_le (le : b ≤ a) : A.HasFullNorm b V := h.comp_of_le injective_id le
omit h in
theorem of_le_smul (h : A.HasFullNorm b V) {c : ℝ≥0} (le : ∀ k, a k ≤ c • b k) :
    A.HasFullNorm a V := by
  refine of_le (a := c • b) ⟨h.isCompactlySupported.smul c, h.dependsOnFinite, ?_⟩ le
  simp [limitDigitFiltration_smul, CatZeroCone.norm_smul, mul_pow, h.norm_limitDigitFiltration_sq,
    profileInner_smul_smul]
omit h in
theorem limitDigitFiltration_add (h : A.HasFullNorm (a + b) V) :
    A.limitDigitFiltration (a + b) V = (ConeAdd.coneAdd (A.limitDigitFiltration a V) (A.limitDigitFiltration b V)) := by
  have additive {c} (le : c ≤ a + b) :
      ⟪A.limitDigitFiltration c V, A.limitDigitFiltration (a + b) V⟫ =
        ⟪A.limitDigitFiltration c V, A.limitDigitFiltration a V⟫ +
          ⟪A.limitDigitFiltration c V, A.limitDigitFiltration b V⟫ := by
    simp [h.inner_limitDigitFiltration le,
      profileInner_add_right (h.isCompactlySupported.of_le le)]
  exact eq_coneAdd_of_inner_eq_add (additive le_rfl) (additive (by simp)) (additive (by simp))
end FiltrationCone.HasFullNorm
end
end
end
