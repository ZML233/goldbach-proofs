import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M017
import Conjectures.Erdos.MerelAllDimensions.M037

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Model.Gaussian.Model.ConditionalProjection
section
open Function Filter Topology Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace
namespace ModP
variable {X : Type*} [CatZeroCone X] [MulAction LocalPerm X] {α β γ : Type} {I J : Finset Site}
def DependsOnVar (y : X) (Z : SampleSpace → α) : Prop := ∀ g : LocalPerm, g • Z = Z → g • y = y
def IsFinitelySupported (y : X) : Prop := ∃ I, DependsOnVar y (pattern I)
section Fixed
omit [CatZeroCone X]
variable {Z : SampleSpace → α} {Z' : SampleSpace → β} {y : X} {g : LocalPerm}
theorem DependsOnVar.mono (h : DependsOnVar y Z) (hZ : Z.FactorsThrough Z') : DependsOnVar y Z' :=
  fun g hg => h g (smul_eq_self_of_factorsThrough hZ hg)
theorem DependsOnVar.pair_left (h : DependsOnVar y Z) (Z' : SampleSpace → β) :
    DependsOnVar y (pair Z Z') :=
  h.mono (factorsThrough_pair_left Z Z')
theorem DependsOnVar.pair_right (h : DependsOnVar y Z') (Z : SampleSpace → α) :
    DependsOnVar y (pair Z Z') :=
  h.mono (factorsThrough_pair_right Z Z')
theorem DependsOnVar.smul_eq_smul (h : DependsOnVar y Z) {g' : LocalPerm}
    (hg : g • Z = g' • Z) : g • y = g' • y := by
  have fixes : (g'⁻¹ * g) • Z = Z := by rw [mul_smul, hg, inv_smul_smul]
  rw [← inv_smul_eq_iff, ← mul_smul, h _ fixes]
theorem DependsOnVar.smul (h : DependsOnVar y Z) (g : LocalPerm) :
    DependsOnVar (g • y) (g • Z) := fun k hk =>
  (mul_smul k g y).symm.trans (h.smul_eq_smul hk)
theorem DependsOnVar.map {X' : Type*} [MulAction LocalPerm X'] {f : X → X'} (h : DependsOnVar y Z)
    (hsmul : ∀ (g : LocalPerm) x, f (g • x) = g • f x) : DependsOnVar (f y) Z :=
  fun g hg => by rw [← hsmul, h g hg]
theorem DependsOnVar.isFinitelySupported (h : DependsOnVar y Z) (hZ : DependsOnFinite Z) :
    IsFinitelySupported y := by
  obtain ⟨I, hI⟩ := hZ
  exact ⟨I, h.mono hI⟩
end Fixed
variable [IsIsometricSMul LocalPerm X] [SMulCommClass LocalPerm ℝ≥0 X]
  {Z : SampleSpace → α} {Z' : SampleSpace → β} {x y u : X} {g : LocalPerm}
theorem isSubcone_dependsOnVar (Z : SampleSpace → α) : IsSubcone {y : X | DependsOnVar y Z} where
  isClosed := by
    simp only [DependsOnVar, Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun _ =>
      isClosed_eq (isometry_smul X g).continuous continuous_id
  zero_mem g _ := group_smul_zero g
  smul_mem a x hx g hg := by rw [smul_comm, hx g hg]
  coneAdd_mem x hx y hy g hg := by rw [group_smul_coneAdd, hx g hg, hy g hg]
theorem DependsOnVar.zero (Z : SampleSpace → α) : DependsOnVar (0 : X) Z :=
  (isSubcone_dependsOnVar _).zero_mem
theorem DependsOnVar.nnreal_smul (h : DependsOnVar x Z) (c : ℝ≥0) : DependsOnVar (c • x) Z :=
  (isSubcone_dependsOnVar _).smul_mem c x h
theorem DependsOnVar.coneAdd (hx : DependsOnVar x Z) (hy : DependsOnVar y Z) :
    DependsOnVar ((ConeAdd.coneAdd x y)) Z :=
  (isSubcone_dependsOnVar _).coneAdd_mem x hx y hy
variable (Z u)
instance : CatZeroCone {y : X // DependsOnVar y Z} := (isSubcone_dependsOnVar Z).catZeroCone
theorem isConeEmbedding_val : IsConeEmbedding (Subtype.val : {y // DependsOnVar y Z} → X) :=
  ⟨fun _ _ => rfl⟩
noncomputable def condProj : X := (isConeEmbedding_val Z).nearest u
theorem dependsOnVar_condProj : DependsOnVar (condProj Z u) Z :=
  ((isConeEmbedding_val Z).nearest u).2
theorem inner_condProj_self : ⟪u, condProj Z u⟫ = ‖condProj Z u‖ ^ 2 :=
  (isConeEmbedding_val Z).inner_apply_nearest u
theorem dist_condProj_condProj_le (u' : X) : dist (condProj Z u) (condProj Z u') ≤ dist u u' :=
  (isConeEmbedding_val Z).dist_nearest_le u u'
theorem lipschitzWith_condProj : LipschitzWith 1 (condProj Z : X → X) :=
  .mk_one (dist_condProj_condProj_le Z)
variable {Z u}
namespace DependsOnVar
variable (h : DependsOnVar y Z)
include h
theorem condProj_eq_self : condProj Z y = y :=
  congrArg Subtype.val ((isConeEmbedding_val Z).nearest_apply ⟨y, h⟩)
theorem inner_le_inner_condProj (u : X) : ⟪u, y⟫ ≤ ⟪condProj Z u, y⟫ :=
  (isConeEmbedding_val Z).inner_le_inner_nearest u ⟨y, h⟩
theorem dist_condProj_sq_add_le (u : X) :
    dist u (condProj Z u) ^ 2 + dist (condProj Z u) y ^ 2 ≤ dist u y ^ 2 :=
  (isConeEmbedding_val Z).dist_sq_add_le u ⟨y, h⟩
theorem dist_condProj_le (u : X) : dist u (condProj Z u) ≤ dist u y :=
  (isConeEmbedding_val Z).dist_apply_nearest_le u ⟨y, h⟩
theorem eq_condProj_of_dist_le (near : dist u y ≤ dist u (condProj Z u)) : y = condProj Z u :=
  congrArg Subtype.val ((isConeEmbedding_val Z).eq_nearest_of_dist_le (y := ⟨y, h⟩) near)
theorem condProj_coneAdd (le : ⟪y, condProj Z u⟫ ≤ ⟪y, u⟫) :
    condProj Z ((ConeAdd.coneAdd u y)) = (ConeAdd.coneAdd (condProj Z u) y) :=
  congrArg Subtype.val ((isConeEmbedding_val Z).nearest_coneAdd (y := ⟨y, h⟩) le)
theorem condProj_coneAdd_of_inner_eq_neg {y'} (h' : DependsOnVar y' Z)
    (neg : ∀ w, ⟪w, y'⟫ = -⟪w, y⟫) : condProj Z ((ConeAdd.coneAdd u y)) = (ConeAdd.coneAdd (condProj Z u) y) :=
  h.condProj_coneAdd <| by simpa [neg, inner_comm y] using h'.inner_le_inner_condProj u
end DependsOnVar
theorem smul_condProj (g : LocalPerm) (Z : SampleSpace → α) (u : X) :
    g • condProj Z u = condProj (g • Z) (g • u) := by
  refine ((dependsOnVar_condProj Z u).smul g).eq_condProj_of_dist_le ?_
  set w := condProj (g • Z) (g • u)
  have back : DependsOnVar (g⁻¹ • w) Z := by
    simpa using (dependsOnVar_condProj (g • Z) _).smul g⁻¹
  rw [← smul_inv_smul g w, dist_smul, dist_smul]
  exact back.dist_condProj_le u
theorem condProj_eq_of_isGradientOn
    (h : IsGradientOn {w | DependsOnVar w Z} (⟪u, ·⟫) y) : condProj Z u = y :=
  h.unique ⟨dependsOnVar_condProj Z u, fun _ hw => DependsOnVar.inner_le_inner_condProj hw u,
    (inner_condProj_self Z u).ge⟩
theorem condProj_eq_of_condProj_condProj_eq (hZ : Z.FactorsThrough Z')
    (twice : condProj Z (condProj Z' u) = y) (full : ‖y‖ ^ 2 ≤ ⟪u, y⟫) : condProj Z u = y := by
  subst twice
  refine condProj_eq_of_isGradientOn
    ⟨dependsOnVar_condProj Z _, fun w (hw : DependsOnVar w Z) => ?_, full⟩
  exact ((hw.mono hZ).inner_le_inner_condProj u).trans (hw.inner_le_inner_condProj _)
theorem condProj_smul (hg : g • Z = Z) (u : X) : condProj Z (g • u) = condProj Z u := by
  rw [← dependsOnVar_condProj Z u g hg, smul_condProj, hg]
theorem condProj_mem {K : Set X} (convex : IsConvex K) (closed : IsClosed K)
    (stable : ∀ g : LocalPerm, g • Z = Z → ∀ w ∈ K, g • w ∈ K) (hy : y ∈ K) :
    condProj Z y ∈ K := by
  set p := condProj Z y
  obtain ⟨q, mem, nearest⟩ := convex.exists_nearest closed ⟨y, hy⟩ p
  have on_Z : DependsOnVar q Z := fun g hg => by
    have same : dist p (g • q) = dist p q := by
      rw [← dist_smul g p q, dependsOnVar_condProj Z y g hg]
    simpa [same, eq_comm] using nearest _ (stable g hg q mem)
  have nearer : dist q y ≤ dist p y :=
    le_of_sq_le_sq (by linarith [nearest y hy, sq_nonneg (dist p q)]) dist_nonneg
  have same : q = p := on_Z.eq_condProj_of_dist_le (by simpa only [dist_comm y] using nearer)
  rwa [← same]
section Embedding
variable {X' : Type*} [CatZeroCone X'] [MulAction LocalPerm X'] [IsIsometricSMul LocalPerm X']
  {f : X → X'} (hf : IsConeEmbedding f) (hsmul : ∀ (g : LocalPerm) x, f (g • x) = g • f x)
include hsmul
omit [IsIsometricSMul LocalPerm X] [SMulCommClass LocalPerm ℝ≥0 X] in
theorem DependsOnVar.nearest {p : X'} (hp : DependsOnVar p Z) : DependsOnVar (hf.nearest p) Z :=
  hp.map fun g p => hf.nearest_map p hf (isometry_smul _ g) (MulAction.surjective g) (hsmul g)
end Embedding
section Independent
variable {E : SampleSpace → γ}
variable (h : Independent Z' Z) (hEZ : E.FactorsThrough Z)
include h hEZ
open Ultralimit in
theorem DependsOnVar.le_inner_condProj (hu : DependsOnVar u (pair E Z')) {c : ℝ} (I)
    (far : ∀ σ : LocalPerm, σ • Z = Z → ∀ J, Disjoint I J →
      (σ • Z').FactorsThrough (pattern J) → c ≤ ⟪σ • u, y⟫) : c ≤ ⟪condProj E u, y⟫ := by
  choose σ fixes J apart off using h.symm.exists_fixing_factorsThrough
  have keeps (A) : σ A • E = E := smul_eq_self_of_factorsThrough hEZ (fixes A)
  have late {g : LocalPerm} (hg : g • E = E) : ∀ᶠ A in atTop, g • σ A • u = σ A • u := by
    filter_upwards [g.eventually_mem_localPermsOn] with A mem
    rw [← keeps A] at hg
    exact hu.smul (σ A) g (congrArg₂ pair hg (smul_eq_self_of_disjoint (off A) (apart A) mem))
  let 𝒰 : Ultrafilter (Finset Site) := .of atTop
  let v := ofFamily 𝒰 (σ · • u)
  have limit : Represents (σ · • u) v :=
    ⟨isBoundedUnder_of ⟨‖u‖, by simp [norm_group_smul]⟩, rfl⟩
  have limit_on_E : DependsOnVar v E := fun g hg =>
    ((limit.group_smul g).congr (Ultrafilter.of_le _ (late hg))).ofFamily_eq.symm
  have same {w} (hw : DependsOnVar w E) : dist u w = dist v (ofConst 𝒰 w) := by
    have stages (A) : dist (σ A • u) w = dist u w := by
      rw [← dist_smul (σ A) u, hw _ (keeps A)]
    simpa [stages] using limit.tendsto_dist (.const w)
  have j := isConeEmbedding_ofConst (𝒰 := 𝒰) (Z := X)
  have on_E : DependsOnVar (j.nearest v) E := limit_on_E.nearest j fun _ _ => ofConst_group_smul ..
  have projection : j.nearest v = condProj E u := on_E.eq_condProj_of_dist_le <| by
    grw [same on_E, same (dependsOnVar_condProj E u), j.dist_apply_nearest_le]
  have bound : ∀ᶠ A in atTop, c ≤ ⟪σ A • u, y⟫ := (eventually_ge_atTop I).mono fun A le =>
    far _ (fixes A) _ ((apart A).mono_left le) (off A)
  calc c ≤ ⟪v, ofConst 𝒰 y⟫ :=
        ge_of_tendsto (limit.tendsto_inner (.const y)) (Ultrafilter.of_le _ bound)
    _ ≤ _ := projection ▸ j.inner_le_inner_nearest v y
theorem DependsOnVar.inner_le_of_independent (hu : DependsOnVar u (pair E Z'))
    (hy : DependsOnVar y Z) :
    ⟪u, y⟫ ≤ ⟪condProj E u, y⟫ :=
  hu.le_inner_condProj h hEZ ∅ fun σ fixes _ _ _ => by
    rw [← inner_group_smul σ, hy σ fixes]
theorem condProj_eq_of_independent (hu : DependsOnVar u (pair E Z')) :
    condProj Z u = condProj E u :=
  condProj_eq_of_isGradientOn
    ⟨(dependsOnVar_condProj E u).mono hEZ, fun _ => hu.inner_le_of_independent h hEZ,
      (inner_condProj_self ..).ge⟩
theorem dist_condProj_sq_le_add {p q : X} (hp : DependsOnVar p Z)
    (hq : DependsOnVar q (pair E Z')) :
    dist y (condProj E y) ^ 2 ≤ dist y p ^ 2 + dist y q ^ 2 := by
  let r := condProj E q
  have diagonals : dist y r ^ 2 + dist q p ^ 2 ≤
      dist y p ^ 2 + dist y q ^ 2 + (dist q r ^ 2 + dist r p ^ 2) := by
    have sums := (sq_nonneg _).trans (dist_coneAdd_coneAdd_sq_le_add y r p q)
    simp only [inner_def, dist_comm p, dist_comm r q] at sums
    linarith
  have pythagoras : dist q r ^ 2 + dist r p ^ 2 ≤ dist q p ^ 2 := by
    simpa only [condProj_eq_of_independent h hEZ hq] using hp.dist_condProj_sq_add_le q
  calc _ ≤ dist y r ^ 2 := by grw [(dependsOnVar_condProj E q).dist_condProj_le y]
    _ ≤ _ := by linarith [diagonals, pythagoras]
theorem condProj_pair_eq_of_independent (hy : DependsOnVar y Z) :
    condProj (pair E Z') y = condProj E y := by
  have near : dist y (condProj E y) ≤ dist y (condProj (pair E Z') y) := by
    simpa [sq_le_sq₀] using dist_condProj_sq_le_add (y := y) h hEZ hy (dependsOnVar_condProj _ y)
  exact (((dependsOnVar_condProj E y).pair_left Z').eq_condProj_of_dist_le near).symm
end Independent
theorem dist_condProj_sq_le_sum {ι : Type} [Fintype ι] {β : ι → Type} {E : SampleSpace → γ}
    {R : SampleSpace → ∀ i, β i} (h : Uniform (pair E R)) {y : X} {p : ι → X}
    (hy : DependsOnVar y (pair E R))
    (hp : ∀ i, DependsOnVar (p i) (pair E fun ω (j : {j // j ≠ i}) => R ω j)) :
    dist y (condProj E y) ^ 2 ≤ ∑ i, dist y (p i) ^ 2 := by
  classical
  let W (s : Finset ι) := pair E fun ω (j : {j // j ∉ s}) => R ω j
  have forget (s : Finset ι) : dist y (condProj (W s) y) ^ 2 ≤ ∑ i ∈ s, dist y (p i) ^ 2 := by
    induction s using Finset.induction with
    | empty =>
      rw [(hy.mono (by simp +contextual [FactorsThrough, funext_iff, W])).condProj_eq_self]
      simp
    | insert i s hi ih =>
      have apart : Independent (R · i) (pair E fun ω (j : {j // j ≠ i}) => R ω j) :=
        (h.snd.splitAt i).independent_pair (h.independent.symm.comp_left (Equiv.piSplitAt i β))
      have split : (W s).FactorsThrough (pair (W (insert i s)) (R · i)) := fun _ _ => by
        simp only [W, Prod.mk.injEq, funext_iff, Subtype.forall]
        grind
      grw [Finset.sum_insert hi, ← ih]
      exact dist_condProj_sq_le_add apart (by simp +contextual [FactorsThrough, funext_iff, W])
        (hp i) ((dependsOnVar_condProj _ y).mono split)
  have on_E : DependsOnVar (condProj (W .univ) y) E :=
    (dependsOnVar_condProj _ y).mono (by simp +contextual [FactorsThrough, funext_iff, W])
  grw [on_E.dist_condProj_le y, forget]
end ModP
end

-- New.Model.Gaussian.Model.Basic
section
open Discrete Discrete.PartitionProfile
open scoped NNReal CatZeroCone
noncomputable section
variable (K : Type) [Field K]
structure GaussianModel where
  M : RankModule K
  action : Symmetry →* M.Hom M
  filtration : PartitionProfile → M.Filtration
  filtration_smul : ∀ (g : Symmetry) (x : PartitionProfile),
    filtration (g • x) = (filtration x).map (action g).subspaceHom
  filtration_nnreal_smul : ∀ (c : ℝ≥0) (x : PartitionProfile), filtration (c • x) = c • filtration x
  filtration_ofCoeffs_add ξ η : filtration (ofCoeffs (ξ + η)) =
    (ConeAdd.coneAdd (filtration (ofCoeffs ξ)) (filtration (ofCoeffs η)))
  norm_sq_eq : ‖filtration (block 1 {(2, 0)})‖ ^ 2 = Real.log 2
namespace GaussianModel
variable {K} (G : GaussianModel K)
abbrev steps : Set (G.M.Sub Unit) :=
  .range fun p : PartitionProfile × ℝ => (G.filtration p.1).step p.2
end GaussianModel
end
end

-- New.Model.Gaussian.Model.Laws
section
open Discrete Discrete.PartitionProfile ValuedModule RealFiltration
open scoped NNReal
noncomputable section
variable {K : Type} [Field K]
namespace GaussianModel
variable (G : GaussianModel K) {ι : Type} [Fintype ι]
instance : MulAction Symmetry (G.M.Sub ι) where
  smul g := (G.action g).app
  one_smul A := show (G.action 1).app A = A by simp
  mul_smul g h A := (have eqStep1 := map_mul G.action g h; congr((($eqStep1)).app A))
instance : MulAction Symmetry G.M.Filtration where
  smul g x := x.map (G.action g).subspaceHom
  one_smul x := ext fun a => one_smul Symmetry (x.step a)
  mul_smul g h x := ext fun a => mul_smul g h (x.step a)
instance : IsIsometricSMul Symmetry G.M.Filtration :=
  ⟨fun g => (isConeEmbedding_map _ (G.action g).app_inf).isometry⟩
instance : SMulCommClass Symmetry ℝ≥0 G.M.Filtration := ⟨fun _ => RealFiltration.map_smul _⟩
theorem dim_step_smul (g : LocalPerm) (x : G.M.Filtration) (a : ℝ) :
    G.M.dim ((g • x).step a) = G.M.dim (x.step a) :=
  (G.action _).dim_app _
variable {G} in
theorem smul_filtration (g : LocalPerm) (x : PartitionProfile) :
    g • G.filtration x = G.filtration (g • x) :=
  (G.filtration_smul _ x).symm
theorem filtration_zero : G.filtration 0 = 0 := by
  simpa only [zero_smul] using G.filtration_nnreal_smul 0 0
theorem steps_union_bot_top : G.steps ∪ {⊥, ⊤} = G.steps := by
  refine Set.union_eq_left.2 (Set.pair_subset ⟨(0, 1), ?_⟩ ⟨(0, 0), ?_⟩) <;>
    simp [filtration_zero, step_zero]
theorem smul_mem_steps (g : Symmetry) : ∀ U ∈ G.steps, g • U ∈ G.steps :=
  Set.forall_mem_range.2 fun ⟨x, b⟩ => ⟨(g • x, b), congrArg (·.step b) (G.filtration_smul g x)⟩
variable {G} in
theorem isDefinableFrom_smul {S : G.M.Sub ι} (g : LocalPerm)
    (hS : IsDefinableFrom G.steps S) : IsDefinableFrom G.steps (g • S) :=
  hS.app _ (G.smul_mem_steps _)
end GaussianModel
end
end

-- New.Model.Gaussian.Model.Rotation
section
open Discrete Discrete.PartitionProfile CatZeroCone ValuedModule ModP
open Symmetry (rotation)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace GaussianModel
variable {K : Type} [Field K] {G : GaussianModel K}
theorem symmetry_smul_filtration (φ : Symmetry) (x) :
    φ • G.filtration x = G.filtration (φ • x) :=
  (G.filtration_smul _ x).symm
structure IsSelfSimilar (x : ℝ≥0 → G.M.Filtration) : Prop where
  rotation_smul (a : UnitPair) c : rotation a • x c = (ConeAdd.coneAdd (Symmetry.copy 0 • x (a 0 * c)) (Symmetry.copy 1 • x (a 1 * c)))
  norm_sq_eq c : ‖x c‖ ^ 2 = c ^ 2 * ‖x 1‖ ^ 2
variable (G) in
theorem isSelfSimilar_ray (x) : IsSelfSimilar (· • G.filtration x) where
  rotation_smul a c := by
    obtain ⟨g, ξ, rfl⟩ := x.exists_eq
    obtain ⟨k, moved⟩ := exists_smul_rotate g
    have coeffs (b : UnitPair) (s : ℝ≥0) : rotation b • s • G.filtration (g • ofCoeffs ξ) =
        k • G.filtration (ofCoeffs (rotateCoeffs b (s • ξ))) := by
      rw [← G.filtration_nnreal_smul, symmetry_smul_filtration, nnreal_smul_smul_ofCoeffs, ← moved,
        rotate_ofCoeffs, smul_filtration]
    simp only [coeffs]
    simp [rotateCoeffs, G.filtration_ofCoeffs_add, group_smul_coneAdd, mul_smul]
  norm_sq_eq c := by simp [CatZeroCone.norm_smul, mul_pow]
theorem IsSelfSimilar.inner_copy_add_inner_copy_nonpos {x y : ℝ≥0 → G.M.Filtration}
    (hx : IsSelfSimilar x) (hy : IsSelfSimilar y) (scaled : ∀ c, ⟪x c, y c⟫ = c ^ 2 * ⟪x 1, y 1⟫) :
    ⟪Symmetry.copy 0 • x 1, Symmetry.copy 1 • y 1⟫ + ⟪Symmetry.copy 0 • y 1, Symmetry.copy 1 • x 1⟫ ≤ 0 := by
  obtain ⟨a, left, right⟩ := UnitPair.exists_mul_sqrt_eq 1 1
  have product : ⟪(ConeAdd.coneAdd (Symmetry.copy 0 • x 1) (Symmetry.copy 1 • x 1)), (ConeAdd.coneAdd (Symmetry.copy 0 • y 1) (Symmetry.copy 1 • y 1))⟫ = (1 + 1) * ⟪x 1, y 1⟫ := by
    have rotated := (inner_group_smul (rotation a) ..).trans (scaled (.sqrt (1 + 1)))
    simpa [hx.rotation_smul a, hy.rotation_smul a, left, right] using rotated
  have terms := (le_inner_coneAdd_coneAdd ..).trans_eq product
  rw [inner_group_smul, inner_group_smul, inner_comm (Symmetry.copy 1 • x 1)] at terms
  linarith
variable (G) in
theorem inner_copy_filtration (x y : PartitionProfile) :
    ⟪Symmetry.copy 0 • G.filtration x, Symmetry.copy 1 • G.filtration y⟫ = 0 := by
  let B (x y) := ⟪Symmetry.copy 0 • G.filtration x, Symmetry.copy 1 • G.filtration y⟫
  have symm (x y) : B x y = B y x := by
    obtain ⟨k, left, right⟩ : ∃ k : LocalPerm, k • Symmetry.copy 0 • x = Symmetry.copy 1 • x ∧ k • Symmetry.copy 1 • y = Symmetry.copy 0 • y :=
      (exists_smul_copy_eq_copy_rev ![x, y]).imp fun _ => Fin.forall_fin_two.1
    simp only [B, symmetry_smul_filtration]
    rw [← inner_group_smul k, smul_filtration, smul_filtration, left, right, inner_comm]
  have nonpos (x y) : B x y ≤ 0 := by
    have cross : B x y + B y x ≤ 0 := by
      simpa using (G.isSelfSimilar_ray x).inner_copy_add_inner_copy_nonpos (G.isSelfSimilar_ray y)
        (by simp [CatZeroCone.inner_smul_left, CatZeroCone.inner_smul_right, sq, mul_assoc])
    linarith [symm x y]
  have renamed (g g' : LocalPerm) (x y) : B (g • x) (g' • y) = B x y := by
    obtain ⟨k, moved⟩ := exists_smul_copy ![g, g']
    simpa only [B, symmetry_smul_filtration, smul_filtration, moved] using!
      inner_group_smul k (Symmetry.copy 0 • G.filtration x) (Symmetry.copy 1 • G.filtration y)
  obtain ⟨g, ξ, rfl⟩ := x.exists_eq
  obtain ⟨g', η, rfl⟩ := y.exists_eq
  have cancel : B (ofCoeffs ξ) (ofCoeffs (-η)) = -B (ofCoeffs ξ) (ofCoeffs η) := by
    simpa only [B, symmetry_smul_filtration, rotate_ofCoeffs, map_neg] using!
      (splits_map_neg (G.filtration <| ofCoeffs ·) G.filtration_ofCoeffs_add ..).inner_eq_neg
        (isOpposite_map_neg (G.filtration <| ofCoeffs ·) G.filtration_ofCoeffs_add _)
  linarith [renamed g g' (ofCoeffs ξ) (ofCoeffs η), nonpos (ofCoeffs ξ) (ofCoeffs η),
    nonpos (ofCoeffs ξ) (ofCoeffs (-η))]
end GaussianModel
end
end

-- New.Model.Adelic.Lattices.Defs
section
open NumberField IsDedekindDomain ValuedModule RankModule PlaceModule Matrix Finset
  Discrete.PartitionProfile
noncomputable section
variable {K : Type} [Field K] [NumberField K] {G : GaussianModel K}
structure LocalLattices (G : GaussianModel K) (𝔭 : HeightOneSpectrum (𝓞 K))
    extends place : PlaceModule (𝓞 (AlgebraicClosure K)), place.IntegralStructure (𝓞 K) G.M where
  pow_le_annihilator (e : ℕ) :
    𝔭.asIdeal ^ e ≤ (place.ballInterval e).annihilator.comap (algebraMap (𝓞 K) _)
  placeAction : Symmetry →* place.symmetries
  isEquivariant (g : Symmetry) :
    toIntegralStructure.IsEquivariant (G.action g) (place.rayAction (placeAction g))
theorem LocalLattices.pow_smul_mem_reesHom {𝔭} (L : LocalLattices G 𝔭)
    {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι (𝓞 K)}
    {S x z} (maps : t ∈ L.reesHom S x z) (u : 𝓞 K) (i : ℕ) :
    u ^ i • t ∈ L.reesHom S x (z.shift (-(i * divisor u 𝔭))) := by
  obtain ⟨e, order, mem⟩ := exists_divisor_eq u 𝔭
  have mem_pow : u ^ i ∈ 𝔭.asIdeal ^ (e * i) := by
    simpa only [pow_mul] using Ideal.pow_mem_pow mem i
  simpa [order, mul_comm] using L.smul_mem_reesHom maps (L.pow_le_annihilator _ mem_pow)
abbrev GlobalLattices (G : GaussianModel K) := ∀ 𝔭, LocalLattices G 𝔭
namespace GlobalLattices
variable (L : GlobalLattices G) {ι κ : Type} [Fintype ι] [Fintype κ]
def index (s : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) (t : Matrix κ ι (𝓞 K))
    (S : G.M.Sub ι) : ℝ :=
  ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * (L 𝔭).truncatedIndex t S n
variable {t : Matrix κ ι (𝓞 K)} {S : G.M.Sub ι}
theorem index_mono {s s' n} (subset : s ⊆ s') : L.index s n t S ≤ L.index s' n t S :=
  sum_le_sum_of_subset_of_nonneg subset fun 𝔭 _ _ =>
    mul_nonneg 𝔭.normalizedLogNorm_pos.le ((L 𝔭).truncatedIndex_nonneg ..)
omit [NumberField K] in
theorem truncatedIndex_app (𝔭) (g : Symmetry) :
    (L 𝔭).truncatedIndex t ((G.action g).app S) = (L 𝔭).truncatedIndex t S := funext fun n => by
  simp only [IntegralStructure.truncatedIndex, ← Hom.app_map, val_app,
    IntegralStructure.lattice_app ((L 𝔭).isEquivariant g)]
  rw [← app_ball ((L 𝔭).placeAction g), ← Hom.app_mapSup, val_app, app_ball]
theorem index_app (g : Symmetry) (s n) : L.index s n t ((G.action g).app S) = L.index s n t S := by
  simp only [index, truncatedIndex_app]
variable (s : Finset (HeightOneSpectrum (𝓞 K))) (y : RealFiltration (G.M.Sub ι))
  (x : HeightOneSpectrum (𝓞 K) → G.M.Filtration)
def pair : ℝ := ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * (L 𝔭).pairing.pair y ((x 𝔭).pow ι)
theorem pair_shift (c) :
    L.pair s (y.shift c) x = L.pair s y x + c * L.pair s (.indicator (⊤ : G.M.Sub ι)) x := by
  simp only [pair, FiltrationPairing.shift_left, mul_add, mul_sum, mul_left_comm c,
    sum_add_distrib]
theorem pair_indicator_shift_neg (c : _ → ℝ) (S : G.M.Sub ι) :
    L.pair s (.indicator S) (fun 𝔭 => (x 𝔭).shift (-c 𝔭)) =
      L.pair s (.indicator S) x - (∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * c 𝔭) * dim S := by
  simp [pair, Filtration.shift_pow, FiltrationPairing.shift_right,
    RealFiltration.mean_indicator, mul_sub, ← sub_eq_add_neg, sum_mul, mul_assoc]
end GlobalLattices
end
end

-- New.Model.Gaussian.LogVolume.Basic
section
open Matrix Finset ValuedModule Discrete
open scoped NNReal
noncomputable section
section
namespace Gaussian
end Gaussian
open Gaussian
variable {O ρ κ : Type} [CommRing O] [Fintype ρ] [Fintype κ]
instance : Preorder PartitionProfile where
  le := Eq
  le_refl := .refl
  le_trans _ _ _ := .trans
abbrev Matrix.bordered [DecidableEq ρ] (v : Matrix ρ κ O) : Matrix ρ (κ ⊕ ρ) O :=
  v.fromCols 1
theorem Matrix.bordered_mulVec_surjective [DecidableEq ρ] (v : Matrix ρ κ O) :
    v.bordered.mulVec.Surjective :=
  fun y => ⟨Sum.elim 0 y, by simp⟩
variable (f : LogVolume O Label)
def ValuedModule.LogVolume.pairLogVolume (p : Label) (r : ℝ) : ℝ :=
  f (1 : Matrix Unit Unit O).bordered (Sum.elim (fun _ => p) fun _ => (0, r))
def ValuedModule.LogVolume.HasOrderGE (a : O) (e : ℝ) : Prop :=
  f (a • 1 : Matrix Unit Unit O).bordered (Sum.elim 0 fun _ => (0, -e)) =
    f (1 : Matrix Unit Unit O) fun _ => (0, -e)
variable (O) in
structure Gaussian.ConvexLogVolume extends LogVolume O Label where
  one : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → Label),
    vol (1 : Matrix ι ι O) p = ∑ i, (p i).2
  invariant : ∀ (g : PartitionProfile.Symmetry) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ O}, v.mulVec.Surjective → ∀ p, vol v (g • p) = vol v p
  convexOn : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ O}, v.mulVec.Surjective →
    ∀ g : κ → LocalPerm, ConvexOn ℝ .univ (vol v <| frames g ·)
omit [Fintype κ] in
theorem Gaussian.frame_on_scalar_axis (g : κ → LocalPerm) (t c : ℝ) :
    frames g (t • (fun _ : κ => ((0 : Site →₀ ℝ), c))) = (fun _ => (0, t * c)) := by
  funext i
  change frame (g i) (t • (0 : Site →₀ ℝ), t * c) = _
  rw [smul_zero, frame_zero]
omit [Fintype κ] in
theorem Gaussian.frame_shift_constant (g : κ → LocalPerm) (a : κ → (Site →₀ ℝ) × ℝ) (c : ℝ) :
    c +ᵥ frames g a = frames g (a + (fun _ => (0, c))) := by
  funext i
  change c +ᵥ frame (g i) (a i) = frame (g i) ((a i).1 + 0, (a i).2 + c)
  rw [Label.vadd_def, add_zero]
  rfl
theorem Gaussian.ConvexLogVolume.vol_const_le (J : ConvexLogVolume O)
    {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) (b : ℝ) :
    J.vol v (fun _ => (0, b)) ≤ Fintype.card ρ * b := by
  classical
  have h : ((1 : Matrix ρ ρ O) * v).mulVec.Surjective := by rw [Matrix.one_mul]; exact hv
  have hk : ∀ x, (1 : Matrix ρ ρ O) *ᵥ v *ᵥ x = 0 → v *ᵥ x = 0 := by simp
  refine le_trans (J.toLogVolume.vol_le_of_ker_mul_le_ker (v := (1 : Matrix ρ ρ O)) (v' := v)
    (a := fun _ => (0, b)) (a' := fun _ => (0, b)) v .const h hv hk rfl) ?_
  rw [J.one]
  simp
omit [Fintype κ] in
theorem Gaussian.frames_line_raise {W : Type} [AddCommGroup W] [Module ℝ W] {f : (κ → W × ℝ) → ℝ} {c : ℝ}
    {v : κ → W × ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hl : ∀ t : ℝ, f (t • v) ≤ t * c) (a : κ → W × ℝ) :
    f (a + v) = f a + c :=
  ConvexOn.apply_add_eq_of_le_on_line (f := f) (v := v) (c := c) hf hl a
theorem Gaussian.ConvexLogVolume.raise (J : ConvexLogVolume O) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (p : κ → Label) (c : ℝ) : J.vol v (c +ᵥ p) = J.vol v p + Fintype.card ρ * c := by
  obtain ⟨g, a, rfl⟩ := exists_frames p
  rw [frame_shift_constant]
  let f : (κ → (Site →₀ ℝ) × ℝ) → ℝ := fun b => J.vol v (frames g b)
  let e : κ → (Site →₀ ℝ) × ℝ := fun i => (0, c)
  have hC : ConvexOn ℝ Set.univ f := J.convexOn hv g
  have hL (t : ℝ) : f (t • e) ≤ t * (Fintype.card ρ * c) := by
    change J.vol v (frames g (t • (fun _ : κ => ((0 : Site →₀ ℝ), c)))) ≤ _
    rw [frame_on_scalar_axis, mul_left_comm t]
    exact J.vol_const_le hv (t * c)
  exact frames_line_raise (v := e) (c := Fintype.card ρ * c) (f := f) hC hL a
variable (O) in
structure Gaussian.GaussianLogVolume extends ConvexLogVolume O where
  homogeneous : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ O}, v.mulVec.Surjective →
    ∀ c > (0 : ℝ≥0), ∀ p, vol v (c • p) = c * vol v p
  pairLogVolume_zero_le : ∀ g a, toLogVolume.pairLogVolume (frame g a) 0 ≤ laplace a
  le_pairLogVolume_sub : ∀ g ξ, siteVariance ξ = 12 →
    letI M := toLogVolume.pairLogVolume (frame g (ξ, 1))
    Real.exp (-5) ≤ M 0 - M (-5)
end
end
end

-- New.WittVanishing.JetDuality.Block
section
open MvPolynomial
noncomputable section
section
namespace WittJet
end WittJet
open WittJet
variable {ι : Type*} (p : ℕ) {K : Type*} [Field K] {n : ℕ}
def WittJet.blockDepth (β : WittIndex ι n) : ℕ := β.2 + 1
theorem WittJet.blockDepth_le (β : WittIndex ι n) : blockDepth β ≤ n := β.2.isLt
variable {p}
theorem WittJet.weight_nonneg (I : WittIndex ι n →₀ ℕ) : 0 ≤ I.weight (normalizedWeight p 1) := by
  rw [weight_normalizedWeight]
  positivity
variable [Fact p.Prime]
theorem WittJet.normalizedWeight_pos (v : WittIndex ι n) : 0 < normalizedWeight p 1 v := by
  simp [coordWeight, NeZero.pos p]
theorem WittJet.pow_mul_normalizedWeight (v : WittIndex ι n) :
    p ^ (v.2.rev : ℕ) * normalizedWeight p 1 v = 1 := by
  have depth_eq : n - 1 = v.2.rev + v.2 := by grind
  have p_ne : (p : ℝ) ≠ 0 := NeZero.ne _
  simp [coordWeight, depth_eq, pow_add, field, -Fin.val_rev]
variable (p) in
abbrev WittJet.lastPoint (β : WittIndex ι n) : ℕ := p ^ (β.2 : ℕ)
variable {β : WittIndex ι n} {I L : WittIndex ι n →₀ ℕ}
section
variable [DecidableEq ι] (β) (w : ι → WittVector p K) (s : K)
def WittJet.substitute : JetRing K ι n →ₐ[K] JetRing K ι n := aeval (Function.update X β (C s))
variable {β}
theorem WittJet.eval_lastPoint [CharP K p] {V} (hV : V ∈ supported K (Set.Iic β)) :
    eval K n (lastPoint p β : ι → WittVector p K) V =
      eval K n (0 : ι → WittVector p K) (substitute β 1 V) := by
  refine (AlgHom.eqOn_adjoin_iff (ψ := (eval K n 0).comp (substitute β 1))).2 ?_ hV
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨l, j, i, -⟩ : v ≤ β := hv
  obtain rfl | ne := eq_or_ne j i
  · simp [substitute, lastPoint, WittVector.coeff_p_pow]
  · simp [substitute, WittVector.coeff_p_pow_eq_zero, ne, Fin.val_inj]
theorem WittJet.substitute_mem_supported {T G} (hG : G ∈ supported K T) :
    substitute β s G ∈ supported K (T \ {β}) := by
  refine Algebra.adjoin_le (S := (supported K _).comap (substitute β s)) ?_ hG
  rintro _ ⟨v, hv, rfl⟩
  by_cases eq : v = β <;> simp [substitute, eq, hv, mem_supported]
omit [DecidableEq ι] in
theorem WittJet.notMem_vars_translate_X_sub : β ∉ ((translate (K := K) n w) (X β) - X β).vars := fun mem ↦ by
  obtain ⟨a, ha, hβ⟩ := (mem_vars_iff_mem_support β).1 mem
  have heavy : coordWeight p n 1 β ≤ monomialWeight p a :=
    Finsupp.le_weight_of_ne_zero' _ (Finsupp.mem_support_iff.1 hβ)
  have same : ((translate (K := K) n w) (X β)).coeff a = (X β).coeff a := by
    simp [coeff_translate, hasseDeriv_eq_C_of_le_monomialWeight (X_mem_weightLE β) heavy]
  simp [same] at ha
theorem WittJet.substitute_translate_monomial (top : ∀ v ∈ L.support, ¬β < v) :
    substitute β s ((translate (K := K) n w) (monomial L 1)) =
      ((translate (K := K) n w) (X β) - X β + C s) ^ L β * (translate (K := K) n w) (monomial (L.erase β) 1) := by
  have fixed {G} (free : β ∉ G.vars) : substitute β s G = G :=
    hom_congr_vars (f₁ := (substitute β s).toRingHom) (f₂ := .id _) (by ext; simp)
      (fun u hu _ ↦ by simp [substitute, ne_of_mem_of_not_mem hu free]) rfl
  have axis : substitute β s ((translate (K := K) n w) (X β)) = (translate (K := K) n w) (X β) - X β + C s := by
    rw [← fixed (notMem_vars_translate_X_sub w)]
    simp [substitute]
  have rest : (translate (K := K) n w) (monomial (L.erase β) 1) ∈ supported K (Set.Ici β)ᶜ := by
    refine translate_mem_supported (IsUpperSet.Ici β).compl (mem_supported.2 fun v hv le ↦ ?_) w
    obtain ⟨mem, ne⟩ : v ∈ L.support ∧ v ≠ β := by simpa [vars_monomial] using hv
    exact top v mem (ne.lt_of_le' le)
  conv_lhs => rw [← L.single_add_erase β, monomial_single_add]
  simp [axis, fixed fun mem ↦ mem_supported.1 rest mem Set.self_mem_Ici]
end
variable (p K) in
def WittJet.supportedWeightLE (T : Set (WittIndex ι n)) (c : ℝ) : Submodule K (JetRing K ι n) :=
  (supported K T).toSubmodule ⊓ weightLE K (normalizedWeight p 1) c
variable {T : Set (WittIndex ι n)} {c : ℝ} {G : JetRing K ι n}
omit [Fact p.Prime] in
theorem WittJet.mem_supportedWeightLE :
    G ∈ supportedWeightLE p K T c ↔ ∀ I ∈ G.support, ↑I.support ⊆ T ∧ (Finsupp.weight (normalizedWeight p (ι := ι) (n := n) 1)) I ≤ c := by
  simp [supportedWeightLE, mem_supported, mem_weightLE, Set.subset_def, mem_vars_iff_mem_support]
  grind
theorem WittJet.translate_mem_supportedWeightLE (lower : IsLowerSet T) (w : ι → WittVector p K)
    (hG : G ∈ supportedWeightLE p K T c) : translate n w G ∈ supportedWeightLE p K T c :=
  ⟨translate_mem_supported lower hG.1 w,
    translate_mem_weightLE_normalizedWeight zero_le_one w hG.2⟩
theorem WittJet.translate_monomial_mem_supportedWeightLE (w : ι → WittVector p K)
    (light : ↑I.support ⊆ Set.Iic β ∧ (Finsupp.weight (normalizedWeight p (ι := ι) (n := n) 1)) I ≤ c) :
    translate n w (monomial I (1 : K)) ∈ supportedWeightLE p K (Set.Iic β) c :=
  translate_mem_supportedWeightLE (.Iic β) w <| by
    classical simpa [mem_supportedWeightLE, support_monomial] using light
theorem Finsupp.weight_erase {σ : Type*} (w : σ → ℝ) (I : σ →₀ ℕ) (v) :
    (I.erase v).weight w = I.weight w - I v * w v := by
  rw [eq_sub_iff_add_eq', ← nsmul_eq_mul, ← Finsupp.weight_single, ← map_add, I.single_add_erase]
omit [Fact p.Prime] in
theorem WittJet.mul_normalizedWeight_le (I : WittIndex ι n →₀ ℕ) : I β * normalizedWeight p 1 β ≤ (Finsupp.weight (normalizedWeight p (ι := ι) (n := n) 1)) I := by
  simpa [Finsupp.weight_erase] using weight_nonneg (p := p) (I.erase β)
end
end
end

-- New.WittVanishing.Atlas.BoundedValuation
section
open MvPolynomial WittJet Valuation
open scoped NNReal
noncomputable section
namespace WittVanishing
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra (AlgebraicClosure (ZMod p)) S]
  {η η' : Type} (n k : ℕ)
variable (S) in
abbrev baseChange {A : Type} [CommRing A] (σ : A →+* WittVector p (AlgebraicClosure (ZMod p))) :
    A →+* WittVector p S :=
  (WittVector.map (algebraMap (AlgebraicClosure (ZMod p)) S)).comp σ
def valuesWeightLE (x : η → WittVector p S) (k : ℕ) : Submodule (AlgebraicClosure (ZMod p)) S :=
  (totalWeightLE p (AlgebraicClosure (ZMod p)) n k).map (eval (AlgebraicClosure (ZMod p)) _ x).toLinearMap
abbrev valuesDegreeLE (x : η → WittVector p S) : Submodule (AlgebraicClosure (ZMod p)) S :=
  valuesWeightLE n x (k * p ^ (n - 1))
variable {n k} {k' : ℕ} {x : η → WittVector p S} {G : S}
instance : SetLike.GradedMonoid (valuesWeightLE n x) := .map _
theorem valuesWeightLE_mono : Monotone (valuesWeightLE n x) :=
  fun _ _ le ↦ Submodule.map_mono (weightLE_mono le)
variable (n x) in
theorem isIsobaricBelow_valuesWeightLE (l) : (x l).IsIsobaricBelow (valuesWeightLE n x) n 1 :=
  fun j hj ↦ ⟨_, X_mem_weightLE (σ := WittIndex _ n) ⟨l, j, hj⟩, WittJet.eval_X ..⟩
theorem valuesWeightLE_le {M : Type} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    {𝒜 : M → Submodule (AlgebraicClosure (ZMod p)) S} [SetLike.GradedMonoid 𝒜] (mono : Monotone 𝒜) {c : M} (hc : 0 ≤ c)
    (hx : ∀ l, (x l).IsIsobaricBelow 𝒜 n c) : valuesWeightLE n x k ≤ 𝒜 (k • c) :=
  Submodule.map_le_iff_le_comap.2 fun _ ↦ eval_mem_nsmul_of_mem_totalWeightLE mono hc hx
theorem pow_mul_mem_of_mem_valuesWeightLE {𝒜 : ℝ → Submodule (AlgebraicClosure (ZMod p)) S} [SetLike.GradedMonoid 𝒜]
    {s : S} {c} (hs : s ∈ 𝒜 c) (hx : ∀ l, (.teichmuller p s * x l).IsIsobaricBelow 𝒜 n c)
    (hG : G ∈ valuesWeightLE n x k) : s ^ k * G ∈ 𝒜 (k * c) := by
  let ℬ (i : ℕ) := (𝒜 (i * c)).comap (LinearMap.mulLeft (AlgebraicClosure (ZMod p)) (s ^ i))
  have : SetLike.GradedMonoid ℬ :=
    { one_mem := by simp [ℬ, SetLike.one_mem_graded]
      mul_mem _ _ _ _ ha hb := by
        simpa [ℬ, pow_add, add_mul, mul_assoc, mul_left_comm] using
          SetLike.mul_mem_graded (A := 𝒜) ha hb }
  have mono : Monotone ℬ := monotone_nat_of_le_succ fun i a ha ↦ by
    simpa [ℬ, pow_succ', add_mul, add_comm, mul_assoc] using SetLike.mul_mem_graded hs ha
  have isobaric (l) : (x l).IsIsobaricBelow ℬ n 1 := fun j hj ↦ by
    simpa [ℬ, WittVector.coeff_teichmuller_mul] using hx l j hj
  simpa [ℬ] using valuesWeightLE_le mono zero_le_one isobaric hG
theorem valuesDegreeLE_mono (hk : k ≤ k') : valuesDegreeLE n k x ≤ valuesDegreeLE n k' x :=
  valuesWeightLE_mono (by gcongr)
theorem valuesWeightLE_comp_le (f : η' → η) :
    valuesWeightLE n (x ∘ f) k ≤ valuesWeightLE n x k := by
  simpa using! valuesWeightLE_le valuesWeightLE_mono zero_le_one
    fun l ↦ isIsobaricBelow_valuesWeightLE n x (f l)
theorem one_mem_valuesDegreeLE : 1 ∈ valuesDegreeLE n k x :=
  valuesWeightLE_mono bot_le (SetLike.one_mem_graded _)
theorem mul_mem_valuesDegreeLE {G' : S} (hG : G ∈ valuesDegreeLE n k x)
    (hG' : G' ∈ valuesDegreeLE n k' x) : G * G' ∈ valuesDegreeLE n (k + k') x := by
  simpa only [← add_mul] using SetLike.mul_mem_graded (A := valuesWeightLE n x) hG hG'
theorem ghostComponent_mem_valuesDegreeLE [CharP S p] (hn : 0 < n) (l) :
    WittVector.ghostComponent (n - 1) (x l) ∈ valuesDegreeLE n 1 x := by
  simpa [valuesDegreeLE] using (isIsobaricBelow_valuesWeightLE n x l).ghostComponent_mem hn (n - 1)
instance (v : Valuation S ℝ≥0) : v.IsTrivialOn (AlgebraicClosure (ZMod p)) where
  eq_one a ha := by_contra fun ne ↦
    (v.comap (algebraMap (AlgebraicClosure (ZMod p)) S)).transcendental_of_ne_one (ZMod p) a ha ne
      (Algebra.IsAlgebraic.isAlgebraic a)
variable (n) in
structure BoundedValuation (x : η → WittVector p S) where
  v : Valuation S ℝ≥0
  bound : ℝ≥0
  le : ∀ l, v.WittSizeLE (AlgebraicClosure (ZMod p)) n bound (x l)
namespace BoundedValuation
variable (V : BoundedValuation n x)
abbrev decayGE (k : ℕ) : Submodule (AlgebraicClosure (ZMod p)) S := V.v.ball (AlgebraicClosure (ZMod p)) (-(k * V.bound) * p ^ (n - 1))
theorem mem_ball {w : ℕ} (hG : G ∈ valuesWeightLE n x w) :
    G ∈ V.v.ball (AlgebraicClosure (ZMod p)) (w * V.bound) := by
  simpa using valuesWeightLE_le ball_mono V.bound.coe_nonneg V.le hG
end BoundedValuation
end WittVanishing
end
end

-- New.WittVanishing.JetElimination.Eliminant
section
open MvPolynomial
noncomputable section
namespace WittJet
variable {p : ℕ} {ι K : Type} [Field K] {n : ℕ} {S : Set (WittIndex ι n)}
  {F : JetRing K ι n} {γ c d : ℕ}
variable [Fact p.Prime]
section Wronskian
variable {s : Finset (WittIndex ι n →₀ ℕ)}
variable (p K s) in
def taylorRow (α : WittIndex ι n →₀ ℕ) : JetRing K ι n →ₗ[K] s → JetRing K ι n :=
  .pi fun β ↦ (lcoeff _ β.1).restrictScalars K ∘ₗ .mulRight K (monomial α 1) ∘ₗ ((translate (K := K) n (genericWittPoint p K n))).toLinearMap
theorem taylorRow_apply (α) (u : JetRing K ι n) (β : s) :
    taylorRow p K s α u β = if α ≤ β then hasseDeriv p K (β.1 - α) u else 0 := by
  simp [taylorRow, coeff_mul_monomial', hasseDeriv_eq_coeff_taylor]
theorem taylorRow_mul (α) (u g : JetRing K ι n) : taylorRow p K s α (u * g) =
    ∑ β ∈ ((translate (K := K) n (genericWittPoint p K n)) g).support, ((translate (K := K) n (genericWittPoint p K n)) g).coeff β • taylorRow p K s (β + α) u := by
  have expand : (translate (K := K) n (genericWittPoint p K n)) g * monomial α 1 = ∑ β ∈ ((translate (K := K) n (genericWittPoint p K n)) g).support, ((translate (K := K) n (genericWittPoint p K n)) g).coeff β • monomial (β + α) 1 := by
    conv_lhs => rw [((translate (K := K) n (genericWittPoint p K n)) g).as_sum, Finset.sum_mul]
    simp [smul_monomial, monomial_mul_monomial]
  ext δ : 1
  simp [taylorRow, mul_assoc, expand, Finset.mul_sum]
variable {u : JetRing K ι n} {α : WittIndex ι n →₀ ℕ}
  {M : Submodule (JetRing K ι n) (s → JetRing K ι n)}
theorem taylorRow_mul_mem {U : Submodule K _} (hF : F ∈ U * (totalWeightLE (ι := ι) p K n) c)
    (products : ∀ v ∈ U, ∀ β, monomialWeight p β ≤ c → taylorRow p K s (β + α) (v * u) ∈ M) :
    taylorRow p K s α (F * u) ∈ M := by
  refine Submodule.mul_induction_on hF (fun v hv g hg ↦ ?_) (by simp +contextual [add_mul, add_mem])
  rw [mul_right_comm, taylorRow_mul]
  refine sum_mem fun β hβ ↦ M.smul_mem _ (products v hv β ?_)
  exact mem_weightLE.1 (translate_mem_weightLE bot_le _ hg) β hβ
variable [DecidableEq ι]
theorem coeff_taylor_monomial {α β} (le : monomialWeight p α ≤ monomialWeight p β) :
    ((translate (K := K) n (genericWittPoint p K n)) (monomial α 1) : JetRing _ ι n).coeff β = if α = β then 1 else 0 := by
  simp [← hasseDeriv_eq_coeff_taylor, coeff_monomial, apply_ite C,
    hasseDeriv_eq_C_of_le_monomialWeight (monomial_mem_weightLE α (1 : K)) le]
theorem taylorRow_mul_monomial_sub_mem
    (lighter : ∀ β, monomialWeight p β < monomialWeight p α → taylorRow p K s β u ∈ M) :
    taylorRow p K s 0 (u * monomial α 1) - taylorRow p K s α u ∈ M := by
  let G := (translate (K := K) n (genericWittPoint p K n)) (monomial α 1)
  have leading : G.coeff α = 1 := by simp [G, coeff_taylor_monomial]
  have expand : taylorRow p K s 0 (u * monomial α 1) - taylorRow p K s α u =
      ∑ β ∈ G.support.erase α, G.coeff β • taylorRow p K s β u := by
    simp [Finset.sum_erase_eq_sub, leading, taylorRow_mul, G]
  refine expand ▸ sum_mem fun β hβ ↦ M.smul_mem _ (lighter β ?_)
  by_contra! le
  simp +contextual [G, coeff_taylor_monomial le, eq_comm] at hβ
variable (p) in
def wronskian (u : s → JetRing K ι n) : JetRing K ι n :=
  (Matrix.of fun k ↦ taylorRow p K s 0 (u k)).det
end Wronskian
variable [Finite ι]
variable (p S d) in
def exponentsOutside : Finset (WittIndex ι n →₀ ℕ) :=
  Set.Finite.toFinset (s := {β | monomialWeight p β ≤ d ∧ ∀ v ∈ S, β v = 0}) <|
    (Finsupp.finite_of_nat_weight_le _ coordWeight_one_ne_zero d).subset fun _ ↦ And.left
@[simp]
theorem mem_exponentsOutside {β} : β ∈ (exponentsOutside p S d) ↔ monomialWeight p β ≤ d ∧ ∀ v ∈ S, β v = 0 :=
  Set.Finite.mem_toFinset _
theorem mem_span_supported_monomial (hF : F ∈ (totalWeightLE (ι := ι) p K n) d) :
    F ∈ Submodule.span (supported K S) ((monomial · 1) '' (exponentsOutside p S d)) := by
  classical
  rw [F.as_sum]
  refine sum_mem fun a ha ↦ ?_
  let inner : supported K S := ⟨monomial (a.filter (· ∈ S)) (F.coeff a), by
    simp [mem_supported, vars_monomial (mem_support_iff.1 ha), Set.subset_def]⟩
  have split : monomial a (F.coeff a) = inner • monomial (a.filter (· ∉ S)) 1 := by
    simp [inner, Subalgebra.smul_def, monomial_mul_monomial]
  have weight_le := mem_weightLE.1 hF a ha
  rw [← a.filter_add_filter_not (· ∈ S), map_add] at weight_le
  exact split ▸ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, by simp +contextual [le_of_add_le_right weight_le], rfl⟩)
theorem taylorRow_smul (hS : IsLowerSet S) (hFS : F ∈ supported K S) (α) (u : JetRing K ι n) :
    taylorRow p K (exponentsOutside p S d) α (F * u) = F • taylorRow p K (exponentsOutside p S d) α u := by
  ext β : 1
  have outside : ∀ v ∈ S, β.1 v = 0 := (mem_exponentsOutside.1 β.2).2
  simp [taylorRow_apply,
    hasseDeriv_mul_of_mem_supported hS hFS (I := β.1 - α) (by simp +contextual [outside])]
theorem wronskian_mem_supported [DecidableEq ι] {u : (exponentsOutside p S d) → JetRing K ι n} (hS : IsLowerSet S)
    (hu : ∀ k, u k ∈ (totalWeightLE (ι := ι) p K n) d) : wronskian p u ∈ supported K S := by
  choose a ha using fun k ↦ (Submodule.mem_span_image_finset_iff_exists_fun _).1
    (mem_span_supported_monomial (hu k))
  let M := Matrix.of fun k : (exponentsOutside p S d) ↦ taylorRow p K (exponentsOutside p S d) 0 (monomial k.1 1)
  have factors : wronskian p u = ((supported K S).val.mapMatrix (.of a) * M).det := by
    refine congrArg Matrix.det (Matrix.ext fun k β ↦ ?_)
    simp [M, ← ha, Subalgebra.smul_def, Matrix.mul_apply, taylorRow_smul hS]
  have unitriangular : M.det = Matrix.det (1 : Matrix (exponentsOutside p S d) (exponentsOutside p S d) _) :=
    Matrix.blockTriangular_one.det_congr (b := fun β : (exponentsOutside p S d) ↦ OrderDual.toDual (monomialWeight p β.1))
      fun k β le ↦ by simp [M, taylorRow, coeff_taylor_monomial le, Matrix.one_apply]
  rw [factors, Matrix.det_mul, unitriangular, Matrix.det_one, mul_one, ← AlgHom.map_det]
  exact Subtype.prop _
variable {u : JetRing K ι n} {𝒟 : Set (Disc p ι K n)} {N L y : ℕ} {s : Finset (WittIndex ι n →₀ ℕ)}
structure AllowedRow (𝒟 : Set (Disc p ι K n)) (N d : ℕ) where
  y : ℕ
  u : JetRing K ι n
  α : WittIndex ι n →₀ ℕ
  mem : u ∈ smallOn 𝒟 (y, y / N)
  le : y + monomialWeight p α ≤ d
theorem exists_det_heavy_rows [DecidableEq ι] (hγ : 0 < γ) (hS : IsLowerSet S)
    (hFS : F ∈ supported K S) (hF₀ : F ≠ 0) (hF : F ∈ (smallOn 𝒟 ((γ : ℝ), (γ / N : ℝ))) * (totalWeightLE (ι := ι) p K n) c) :
    ∃ W : Matrix (exponentsOutside p S d) (exponentsOutside p S d) (JetRing K ι n), W.det ≠ 0 ∧ W.det ∈ supported K S ∧
      ∀ k, ∃ x : AllowedRow 𝒟 N d,
        W k = taylorRow p K (exponentsOutside p S d) x.α x.u ∧ d ≤ x.y + monomialWeight p x.α + (γ + c) := by
  let rows : Matrix (AllowedRow 𝒟 N d) (exponentsOutside p S d) _ := .of fun x ↦ taylorRow p K (exponentsOutside p S d) x.α x.u
  let cost (x : AllowedRow 𝒟 N d) : ℕ ×ₗ ℕ := toLex (d - x.y, monomialWeight p x.α)
  let start (β : (exponentsOutside p S d)) : AllowedRow 𝒟 N d :=
    { y := 0, u := 1, α := β
      mem := by simpa using! SetLike.one_mem_graded (smallOn 𝒟)
      le := by simpa using (mem_exponentsOutside.1 β.2).1 }
  have identity : rows.submatrix start id = 1 :=
    Matrix.ext fun k β ↦ by simp [rows, start, taylorRow, coeff_monomial, Matrix.one_apply]
  obtain ⟨r, best⟩ : ∃ r, MinimalFor (fun r ↦ (rows.submatrix r id).det ≠ 0) (cost ∘ ·) r :=
    exists_minimalFor_of_wellFoundedLT _ _ ⟨start, by simp [identity]⟩
  refine ⟨rows.submatrix r id, best.prop, ?_, fun j ↦ ⟨r j, rfl, ?_⟩⟩
  ·
    let P (k) := (r k).u * monomial (r k).α 1
    have eq : wronskian p P = (rows.submatrix r id).det := by
      refine Matrix.det_eq_of_sub_mem_span_cheaper best fun k ↦
        taylorRow_mul_monomial_sub_mem fun β lighter ↦ ?_
      let x : AllowedRow 𝒟 N d := { r k with α := β, le := by grw [lighter, (r k).le] }
      have cheaper : cost x < cost (r k) := Prod.Lex.right _ lighter
      exact Submodule.subset_span ⟨x, cheaper, rfl⟩
    have weight_le (k) : P k ∈ (totalWeightLE (ι := ι) p K n) d := weightLE_mono (r k).le <| SetLike.mul_mem_graded
      (mem_ball_weightValuation_natCast.1 (r k).mem.1) (monomial_mem_weightLE ..)
    exact eq ▸ wronskian_mem_supported hS weight_le
  ·
    by_contra! room
    have dependent : F • taylorRow p K (exponentsOutside p S d) (r j).α (r j).u ∈
        Submodule.span (JetRing K ι n) (rows '' {x | cost x < cost (r j)}) := by
      rw [← taylorRow_smul hS hFS]
      refine taylorRow_mul_mem hF fun v hv β light ↦ ?_
      let x : AllowedRow 𝒟 N d :=
        { y := γ + (r j).y, u := v * (r j).u, α := β + (r j).α
          mem := by simpa [add_div] using SetLike.mul_mem_graded hv (r j).mem
          le := by grind }
      have cheaper : cost x < cost (r j) := Prod.Lex.left _ _ (by lia)
      exact Submodule.subset_span ⟨x, cheaper, rfl⟩
    exact Matrix.smul_notMem_span_cheaper best hF₀ j dependent
omit [Finite ι] in
theorem taylorRow_mem_smallOn {α} (hN : 0 < N) (hu : u ∈ (smallOn 𝒟 ((y : ℝ), (y / N : ℝ)))) (hy : y ≤ d)
    (heavy : (N + 1) * L ≤ y + monomialWeight p α) (β : s) : taylorRow p K s α u β ∈
      smallOn 𝒟 (d, if monomialWeight p β.1 ≤ L then L / N else 0) := by
  rw [taylorRow_apply]
  refine ite_mem.2 ⟨fun α_le ↦ ?_, fun _ ↦ zero_mem _⟩
  obtain ⟨β, eq⟩ := exists_add_of_le α_le
  rw [eq, add_tsub_cancel_left, map_add]
  split_ifs with low
  ·
    have order_le : L + N * monomialWeight p β ≤ y := by
      linarith [Nat.mul_le_mul_left N low, Nat.le_mul_of_pos_left (monomialWeight p α) hN]
    refine hasseDeriv_mem_smallOn hu (mod_cast hy) ?_
    grw [← order_le]
    exact le_of_eq (by push_cast; field)
  · exact mem_smallOn_of_weight_le
      (hasseDeriv_mem_totalWeightLE (mem_ball_weightValuation_natCast.1 hu.1) (le_add_right hy))
theorem exists_eliminant (hN : 0 < N) (hγ : 0 < γ) (hS : IsLowerSet S) {t : ℕ}
    (ht : Sᶜ.ncard = t) (hFS : F ∈ supported K S) (hF₀ : F ≠ 0) (hF : F ∈ Ideal.span ((smallOn 𝒟 ((γ : ℝ), (γ / N : ℝ))))) :
    HasEliminant 𝒟 S ((N + 2) ^ (t + 2)) := by
  classical
  obtain ⟨c, hF⟩ : ∃ c, F ∈ (smallOn 𝒟 ((γ : ℝ), (γ / N : ℝ))) * (totalWeightLE (ι := ι) p K n) c := by
    obtain ⟨_, b, g, eq⟩ := Submodule.mem_span_set'.1 hF
    choose y hy using fun k ↦ exists_mem_weightLE (coordWeight p n (1 : ι → ℕ)) (b k)
    obtain ⟨c, le⟩ := Finite.exists_le y
    rw [← eq]
    exact ⟨c, sum_mem fun k _ ↦ Submodule.mul_mem_mul_rev (g k).2 (weightLE_mono (le k) (hy k))⟩
  let L := γ + c
  let d := (N + 2) * L
  let s := exponentsOutside p S d
  obtain ⟨W, ne, mem, rows⟩ := exists_det_heavy_rows (d := d) hγ hS hFS hF₀ hF
  let low := {β ∈ s | monomialWeight p β ≤ L}
  let η (β : WittIndex ι n →₀ ℕ) : ℝ := if monomialWeight p β ≤ L then L / N else 0
  have entry (k β : s) : W k β ∈ smallOn 𝒟 (d, η β) := by
    obtain ⟨x, row_eq, no_room⟩ := rows k
    have heavy : (N + 1) * L ≤ x.y + monomialWeight p x.α := by lia
    exact row_eq ▸ taylorRow_mem_smallOn hN x.mem (le_of_add_le_left x.le) heavy β
  have small : W.det ∈ smallOn 𝒟 (s.card * d, ∑ β : s, η β) := by
    simpa [← prod_mk_sum] using! Matrix.det_mem_graded_sum_add_sum (smallOn 𝒟)
      (r := 0) (c := fun β : s ↦ (d, η β)) (by simpa using entry)
  have sum_eq : ∑ β : s, η β = low.card * (L / N) := by
    simp [s.sum_attach η, η, Finset.sum_ite, low]
  have share : s.card ≤ (N + 2) ^ t * low.card :=
    ht ▸ Finsupp.card_le_pow_mul_card_weight_le (N + 1).succ_pos fun _ ↦ mem_exponentsOutside
  have low_pos : 0 < low.card := Finset.card_pos.2 ⟨0, by simp [low, s]⟩
  refine ⟨low.card * (L / N), by positivity, W.det, mem, ne, smallOn_mono ?_ sum_eq.ge small⟩
  calc (s.card * d : ℝ)
    _ ≤ (N + 2) ^ t * low.card * ((N + 2) * L) := mod_cast Nat.mul_le_mul_right d share
    _ = (N + 2) ^ (t + 2) * (low.card * (L / (N + 2))) := by field
    _ ≤ (N + 2) ^ (t + 2) * (low.card * (L / N)) := by gcongr; simp
end WittJet
end
end

-- Lib.WittJet.Expansion
section
open MvPolynomial WittVector Matrix Valuation
noncomputable section
namespace WittJet
variable {p : ℕ} [Fact p.Prime] {K S T ι κ μ : Type} [Field K] [CommRing S] [CommRing T] [Fintype κ]
  {n : ℕ} (x : ι → WittVector p S) (ν : Matrix ι κ (WittVector p S))
section Algebra
variable {R : Type} [CommRing R] [Algebra R S] {Q : JetRing R ι n}
def frameExpansion : JetRing R ι n →ₐ[R] JetRing S κ n :=
  pullback _ fun l ↦ C (x l) + ∑ k, C (ν l k) * X k
theorem frameExpansion_eq_eval (Q : JetRing R ι n) : frameExpansion x ν Q =
    eval R _ (WittVector.map C ∘ x + ν.map (WittVector.map C) *ᵥ genericWittPoint p S _) Q := by
  simp [frameExpansion, pullback, Pi.add_def, mulVec, dotProduct]
theorem frameExpansion_one [Fintype ι] [DecidableEq ι] :
    frameExpansion x 1 Q = translate _ x Q := by
  simp [frameExpansion, translate, Matrix.one_apply, apply_ite C]
variable [Algebra R T] [Algebra S T] [IsScalarTower R S T]
theorem eval_frameExpansion (z : κ → WittVector p T) :
    eval S _ z (frameExpansion x ν Q) = eval R _ ((WittVector.map (algebraMap S T)) ∘ x + ν.map (WittVector.map (algebraMap S T)) *ᵥ z) Q := by
  simp [frameExpansion, eval_pullback, Pi.add_def, mulVec, dotProduct]
theorem frameExpansion_frameExpansion [Fintype μ] (y : κ → WittVector p T)
    (ξ : Matrix κ μ (WittVector p T)) :
    frameExpansion y ξ (frameExpansion x ν Q) = frameExpansion ((WittVector.map (algebraMap S T)) ∘ x + ν.map (WittVector.map (algebraMap S T)) *ᵥ y)
    (ν.map (WittVector.map (algebraMap S T)) * ξ) Q := by
  rw [frameExpansion_eq_eval, eval_frameExpansion, frameExpansion_eq_eval]
  congr! 2
  ext1 l
  simp [mulVec_add, Matrix.map_mul, RingHom.map_mulVec, add_assoc]
  rfl
theorem map_frameExpansion (Q : JetRing R ι n) :
    map (algebraMap S T) (frameExpansion x ν Q) = frameExpansion ((WittVector.map (algebraMap S T)) ∘ x) (ν.map (WittVector.map (algebraMap S T))) Q := by
  rw [← eval_genericWittPoint (p := p), eval_frameExpansion, frameExpansion_eq_eval]
  rfl
variable {x ν}
theorem frameExpansion_mem_weightLE {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {ω : ι → M} {ω' : κ → M} {c : M} (hx : ∀ l, x l ≠ 0 → 0 ≤ ω l)
    (hν : ∀ l k, ν l k ≠ 0 → ω' k ≤ ω l) (hQ : Q ∈ weightLE R (coordWeight p _ ω) c) :
    frameExpansion x ν Q ∈ weightLE S (coordWeight p _ ω') c := by
  have term {l a α} (le : a ≠ 0 → α.weight ω' ≤ ω l) :
      monomial α a ∈ weightLE (WittVector p S) ω' (ω l) :=
    (monomial_mem_restrictSupport _).2 (or_iff_not_imp_right.2 le)
  refine pullback_mem_weightLE (fun l ↦ add_mem (term (hx l)) (sum_mem fun k _ ↦ ?_)) hQ
  rw [C_mul_X_eq_monomial]
  exact term (by simpa [Finsupp.weight_single] using hν l k)
theorem frameExpansion_mem_totalWeightLE {e : ℕ} (hQ : Q ∈ totalWeightLE p R _ e) :
    frameExpansion x ν Q ∈ totalWeightLE p S _ e :=
  frameExpansion_mem_weightLE (by simp) (by simp) hQ
end Algebra
variable {x ν} [Algebra K S] {v : Valuation S NNReal} [v.IsTrivialOn K] {e : ι → ℝ} {w' : κ → ℝ}
  {c : ℝ} {F : JetRing S ι n}
theorem coeff_frameExpansion_mem_ball {Q : JetRing K ι n}
    (hQ : Q ∈ weightLE K (coordWeight p _ e) c)
    (hν : ∀ l k, v.WittSizeLE K n (e l + w' k) (ν l k)) (I) :
    (frameExpansion 0 ν Q).coeff I ∈ v.ball K (c + I.weight (coordWeight p _ w')) := by
  suffices norm_le : frameExpansion 0 ν Q ∈ (v.polydiscNorm p n (-w')).ball K c by
    simpa [Finsupp.weight_apply, Finsupp.sum, coordWeight] using mem_ball_polydiscNorm.1 norm_le I
  rw [frameExpansion_eq_eval]
  refine eval_mem_of_isIsobaricBelow ball_mono (fun l ↦ ?_) hQ
  simpa using!
    wittSizeLE_dotProduct polydiscNorm_C wittSizeLE_genericWittPoint (by simpa using hν l)
theorem coeff_frameExpansion_mem {M : Type} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {𝒜 : M → Submodule K S} [SetLike.GradedMonoid 𝒜] (mono : Monotone 𝒜)
    {c : M} (hc : 0 ≤ c) {Q : JetRing K ι n} {k : ℕ} (hQ : Q ∈ totalWeightLE p K _ k)
    (hx : ∀ l, (x l).IsIsobaricBelow 𝒜 n c) (hν : ∀ l k, (ν l k).IsIsobaricBelow 𝒜 n c) (I) :
    (frameExpansion x ν Q).coeff I ∈ 𝒜 (k • c) := by
  classical
  let ℬ (c) := coeffsIn (WittIndex κ n) (𝒜 c)
  have : SetLike.GradedMonoid ℬ :=
    { one_mem := one_coeffsIn.2 (SetLike.one_mem_graded 𝒜)
      mul_mem _ _ f g hf hg I :=
        coeff_mul f g I ▸ sum_mem fun _ _ ↦ SetLike.mul_mem_graded (hf _) (hg _) }
  have const {a : WittVector p S} (ha : a.IsIsobaricBelow 𝒜 n c) :
      (a.map C).IsIsobaricBelow ℬ n c := fun j hj ↦ C_mem_coeffsIn.2 (ha j hj)
  have generic (k) : (genericWittPoint p S _ k).IsIsobaricBelow ℬ n 0 :=
    isIsobaricBelow_genericWittPoint (by simp [ℬ, X, SetLike.one_mem_graded])
  rw [frameExpansion_eq_eval]
  exact eval_mem_nsmul_of_mem_totalWeightLE (𝒜 := ℬ) (fun _ _ le _ hf I ↦ mono le (hf I)) hc
    (fun l ↦ (const (hx l)).add (.sum fun k _ ↦ by simpa using (const (hν l k)).mul (generic k)))
    hQ I
theorem hasSmallTerms_frameExpansion {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {ω : ι → M} {ω' : κ → M} {A : Set M} {r : ℝ} {k : ℕ}
    (small : v.HasSmallTerms K p ω A r F) (lower : IsLowerSet A) (hF : F ∈ totalWeightLE p S _ k)
    (hc : 0 ≤ c) (hx : ∀ l, v.WittSizeLE K n c (x l)) (hν : ∀ l a, v.WittSizeLE K n c (ν l a))
    (hx' : ∀ l, x l ≠ 0 → ω l ≤ 0) (hν' : ∀ l a, ν l a ≠ 0 → ω l ≤ ω' a) :
    v.HasSmallTerms K p ω' A (r + k * c) (frameExpansion x ν F) := fun I mem ↦ by
  rw [F.as_sum, map_sum, coeff_sum]
  refine sum_mem fun J hJ ↦ ?_
  let E := frameExpansion x ν (monomial J (1 : K))
  have term : frameExpansion x ν (monomial J (F.coeff J)) = C (F.coeff J) * E := by
    simp [E, frameExpansion_eq_eval, eval, aeval_monomial, -aeval_eq_bind₁]
  rw [term, coeff_C_mul]
  by_cases! occurs : I ∉ E.support
  · simp [notMem_support_iff.1 occurs]
  have cofactor_mem : E.coeff I ∈ v.ball K (k • c) := coeff_frameExpansion_mem ball_mono hc
    (weightLE_mono (hF hJ) (monomial_mem_weightLE J _)) hx hν I
  have lighter : J.weight (coordWeight p _ ω) ≤ I.weight (coordWeight p _ ω') :=
    frameExpansion_mem_weightLE (M := Mᵒᵈ) hx' hν' (monomial_mem_weightLE J _) occurs
  exact nsmul_eq_mul k c ▸ mul_mem_ball (small J (lower lighter mem)) cofactor_mem
end WittJet
end
end
