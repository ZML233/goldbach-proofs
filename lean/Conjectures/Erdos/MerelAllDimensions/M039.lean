import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M038

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.ModP.Family.EntropyCone
section
open Function Filter Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace
namespace ModP
class EntropyCone (X : Type*) [CatZeroCone X] extends MulAction LocalPerm X,
    IsIsometricSMul LocalPerm X, SMulCommClass LocalPerm ℝ≥0 X where
  point (X) : PartitionProfile → X
  smul_point (g : LocalPerm) x : g • point x = point (g • x)
  point_add ξ η : point (.ofCoeffs (ξ + η)) = (ConeAdd.coneAdd (point (.ofCoeffs ξ)) (point (.ofCoeffs η)))
  norm_point_sq : ‖point (.block 1 {(2, 0)})‖ ^ 2 = Real.log 2
  centered (X) : Set X
  isSubcone_centered : IsSubcone centered
  smul_mem_centered (g : LocalPerm) : ∀ x ∈ centered, g • x ∈ centered
  point_mem_centered x : point x ∈ centered
  centered_subset_closure :
    centered ⊆ closure {t | ∀ᶠ I in atTop, Splits (point (.block 1 I)) (point (.block (-1) I)) t}
  inner_eq_zero {α β : Type} {Z : SampleSpace → α} {Z' : SampleSpace → β} : Independent Z Z' →
    ∀ x ∈ centered, ∀ y ∈ centered, DependsOnVar x Z → DependsOnVar y Z' → ⟪x, y⟫ = 0
open EntropyCone
variable {X : Type*} [CatZeroCone X] [EntropyCone X] {α : Type} {Z : SampleSpace → α} {x y : X}
variable (x) in
class IsCentered : Prop where
  mem : x ∈ centered X
variable [hx : IsCentered x] [hy : IsCentered y]
instance : IsCentered (0 : X) := ⟨isSubcone_centered.zero_mem⟩
instance (z) : IsCentered (point X z) := ⟨point_mem_centered z⟩
instance (c : ℝ≥0) : IsCentered (c • x) := ⟨isSubcone_centered.smul_mem c x hx.mem⟩
instance (g : LocalPerm) : IsCentered (g • x) := ⟨smul_mem_centered g x hx.mem⟩
instance : IsCentered ((ConeAdd.coneAdd x y)) := ⟨isSubcone_centered.coneAdd_mem x hx.mem y hy.mem⟩
instance : IsCentered (condProj Z x) :=
  ⟨condProj_mem isSubcone_centered.isConvex isSubcone_centered.isClosed
    (fun g _ => smul_mem_centered g) hx.mem⟩
end ModP
namespace Discrete.Independent
open ModP
variable {X : Type*} [CatZeroCone X] [EntropyCone X] {α β γ : Type}
  {Z : SampleSpace → α} {Z' : SampleSpace → β} {x x' y y' w : X}
  [IsCentered x] [IsCentered x'] [IsCentered y] [IsCentered y']
  (h : Independent Z Z') (hx : DependsOnVar x Z)
include h hx
theorem inner_eq_zero (hy : DependsOnVar y Z') : ⟪x, y⟫ = 0 :=
  EntropyCone.inner_eq_zero h x IsCentered.mem y IsCentered.mem hx hy
theorem condProj_eq_zero : condProj Z' x = 0 := by
  simpa [inner_condProj_self] using h.inner_eq_zero hx (dependsOnVar_condProj Z' x)
theorem inner_nonpos (hw : DependsOnVar w Z') : ⟪x, w⟫ ≤ 0 := by
  simpa [h.condProj_eq_zero hx] using hw.inner_le_inner_condProj x
variable (hy : DependsOnVar y Z')
include hy
theorem condProj_coneAdd_eq_right : condProj Z' ((ConeAdd.coneAdd x y)) = y := by
  have zero := h.condProj_eq_zero hx
  rw [hy.condProj_coneAdd (by simp [zero, h.symm.inner_eq_zero hy hx]), zero, zero_coneAdd]
theorem inner_coneAdd_le (hw : DependsOnVar w Z') : ⟪(ConeAdd.coneAdd x y), w⟫ ≤ ⟪y, w⟫ := by
  grw [hw.inner_le_inner_condProj, h.condProj_coneAdd_eq_right hx hy]
theorem splits (hy' : DependsOnVar y' Z') : Splits x y y' := .of_le <| by
  simpa [inner_comm y', h.inner_eq_zero hx hy'] using h.inner_coneAdd_le hx hy hy'
theorem inner_coneAdd_left (hy' : DependsOnVar y' Z') : ⟪(ConeAdd.coneAdd x y), y'⟫ = ⟪y, y'⟫ := by
  simpa [Splits, inner_comm y', h.inner_eq_zero hx hy'] using h.splits hx hy hy'
theorem coneAdd_assoc (hy' : DependsOnVar y' Z') : (ConeAdd.coneAdd (ConeAdd.coneAdd x y) y') = (ConeAdd.coneAdd x ((ConeAdd.coneAdd y y'))) :=
  (h.splits hx hy hy').coneAdd_assoc
theorem coneAdd_right_comm (hx' : DependsOnVar x' Z) : (ConeAdd.coneAdd (ConeAdd.coneAdd x y) x') = (ConeAdd.coneAdd (ConeAdd.coneAdd x x') y) :=
  (h.symm.splits hy hx hx').symm.coneAdd_right_comm
theorem condProj_coneAdd {Y : SampleSpace → γ} (hY : Y.FactorsThrough Z') :
    condProj Y ((ConeAdd.coneAdd x y)) = condProj Y y :=
  condProj_eq_of_condProj_condProj_eq hY (by rw [h.condProj_coneAdd_eq_right hx hy]) <| by
    rw [h.inner_coneAdd_left hx hy ((dependsOnVar_condProj Y y).mono hY), inner_condProj_self]
variable (hx' : DependsOnVar x' Z) (hy' : DependsOnVar y' Z')
include hx' hy'
theorem splits_coneAdd : Splits ((ConeAdd.coneAdd x y)) x' y' := by
  rw [Splits, h.coneAdd_right_comm hx hy hx']
  simp [inner_comm y', h.inner_coneAdd_left, h.inner_eq_zero, hx.coneAdd, *]
theorem coneAdd_coneAdd_coneAdd_comm : (ConeAdd.coneAdd ((ConeAdd.coneAdd x y)) ((ConeAdd.coneAdd x' y'))) = (ConeAdd.coneAdd ((ConeAdd.coneAdd x x')) ((ConeAdd.coneAdd y y'))) := by
  rw [← (h.splits_coneAdd hx hy hx' hy').coneAdd_assoc,
    h.coneAdd_right_comm hx hy hx', h.coneAdd_assoc (hx.coneAdd hx') hy hy']
theorem inner_coneAdd_coneAdd : ⟪(ConeAdd.coneAdd x y), (ConeAdd.coneAdd x' y')⟫ = ⟪x, x'⟫ + ⟪y, y'⟫ := by
  rw [(h.splits_coneAdd hx hy hx' hy').rotate,
    h.inner_coneAdd_left hx hy hy', coneAdd_comm, h.symm.inner_coneAdd_left hy hx hx']
omit hx' hy'
variable {δ : Type} {Y : SampleSpace → γ} {Y' : SampleSpace → δ}
theorem condProj_pair_coneAdd_of_dependsOnVar (hY' : Y'.FactorsThrough Z') :
    condProj (pair Y' Z) ((ConeAdd.coneAdd y x)) = (ConeAdd.coneAdd (condProj Y' y) x) := by
  have forget : condProj (pair Y' Z) y = condProj Y' y := condProj_pair_eq_of_independent h hY' hy
  have unseen : ⟪x, condProj (pair Y' Z) y⟫ = ⟪x, y⟫ := by
    rw [forget, h.inner_eq_zero hx hy, h.inner_eq_zero hx ((dependsOnVar_condProj Y' y).mono hY')]
  rw [(hx.pair_right Y').condProj_coneAdd unseen.le, forget]
theorem condProj_pair_coneAdd (hY : Y.FactorsThrough Z) (hY' : Y'.FactorsThrough Z') :
    condProj (pair Y Y') ((ConeAdd.coneAdd x y)) = (ConeAdd.coneAdd (condProj Y x) (condProj Y' y)) := by
  let u := condProj Y x
  let v := condProj Y' y
  have hu := dependsOnVar_condProj Y x
  have hv := dependsOnVar_condProj Y' y
  have first : condProj (pair Y' Z) ((ConeAdd.coneAdd x y)) = (ConeAdd.coneAdd x v) := by
    rw [coneAdd_comm x, h.condProj_pair_coneAdd_of_dependsOnVar hx hy hY', coneAdd_comm]
  have second : condProj (pair Y Y') ((ConeAdd.coneAdd x v)) = (ConeAdd.coneAdd u v) :=
    (h.symm.mono hY' .rfl).condProj_pair_coneAdd_of_dependsOnVar hv hx hY
  refine condProj_eq_of_condProj_condProj_eq
    (fun _ _ eq => Prod.ext (hY (Prod.mk.inj eq).2) (Prod.mk.inj eq).1)
    (by rw [first, second]) (le_of_eq ?_)
  calc ‖(ConeAdd.coneAdd u v)‖ ^ 2
    _ = ⟪x, u⟫ + ⟪y, v⟫ := by
      simp [u, v, norm_coneAdd_sq, (h.mono hY hY').inner_eq_zero hu hv, inner_condProj_self]
    _ = ⟪(ConeAdd.coneAdd x y), (ConeAdd.coneAdd u v)⟫ := (h.inner_coneAdd_coneAdd hx hy (hu.mono hY) (hv.mono hY')).symm
end Discrete.Independent
end

-- New.ModP.Family.Info
section
open Function Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace
section
namespace ModP
end ModP
open ModP
open EntropyCone
variable {X : Type*} [CatZeroCone X] [EntropyCone X] {α β : Type} {Z : SampleSpace → α}
  {Z' : SampleSpace → β} {y : X} {I J : Finset Site} {g : LocalPerm}
theorem ModP.dependsOnVar_block : DependsOnVar ((point X (PartitionProfile.block 1 I))) (pattern I) := fun g hg => by
  rw [smul_point, PartitionProfile.smul_block_one hg]
theorem ModP.block_union (disjoint : Disjoint I J) : (point X (PartitionProfile.block 1 (I ∪ J))) = (ConeAdd.coneAdd (point X (PartitionProfile.block 1 I)) (point X (PartitionProfile.block 1 J))) := by
  rw [← point_add]
  exact congrArg (point X <| .ofCoeffs ·)
    (by ext; grind [Finsupp.add_apply, Finsupp.indicator_apply, Finset.disjoint_left])
variable (X Z) in
noncomputable def ModP.info : X :=
  condProj Z ((point X (PartitionProfile.block 1 (Classical.epsilon fun I => Z.FactorsThrough (pattern I)))))
theorem ModP.info_eq_condProj (hZ : Z.FactorsThrough (pattern I)) : info X Z = condProj Z ((point X (PartitionProfile.block 1 I))) := by
  have more {I} (J) (hZ : Z.FactorsThrough (pattern I)) :
      condProj Z ((point X (PartitionProfile.block 1 (J ∪ I)))) = condProj Z ((point X (PartitionProfile.block 1 I))) := by
    rw [← Finset.sdiff_union_self_eq_union, block_union Finset.sdiff_disjoint]
    exact (independent_pattern Finset.sdiff_disjoint).condProj_coneAdd dependsOnVar_block
      dependsOnVar_block hZ
  rw [info, ← more I (Classical.epsilon_spec (⟨I, hZ⟩ : DependsOnFinite Z)),
    Finset.union_comm, more _ hZ]
theorem ModP.info_pattern : info X (pattern I) = (point X (PartitionProfile.block 1 I)) :=
  (info_eq_condProj .rfl).trans dependsOnVar_block.condProj_eq_self
instance : IsCentered (info X Z) := inferInstanceAs (IsCentered (condProj ..))
theorem ModP.info_congr (same : Setoid.ker Z = Setoid.ker Z') : info X Z = info X Z' := by
  have blocks (I) : Z.FactorsThrough (pattern I) ↔ Z'.FactorsThrough (pattern I) :=
    ⟨fun hZ _ _ eq => same.le (hZ eq), fun hZ' _ _ eq => same.ge (hZ' eq)⟩
  have points (u : X) : condProj Z u = condProj Z' u :=
    ((dependsOnVar_condProj Z u).mono same.ge).eq_condProj_of_dist_le
      (((dependsOnVar_condProj Z' u).mono same.le).dist_condProj_le u)
  simp only [info, blocks, points]
theorem ModP.info_comp_of_injective {f : α → β} (hf : Injective f) : info X (f ∘ Z) = info X Z :=
  info_congr (Setoid.ext fun _ _ => hf.eq_iff)
theorem ModP.smul_info (g : LocalPerm) (hZ : DependsOnFinite Z) : g • info X Z = info X (g • Z) := by
  obtain ⟨I, hI, hg⟩ := (hZ.eventually_factorsThrough.and g.eventually_mem_localPermsOn).exists
  rw [info_eq_condProj hI, info_eq_condProj (factorsThrough_smul hg hI), smul_condProj, smul_point,
    PartitionProfile.smul_block hg]
theorem ModP.info_eq_point (reads : Setoid.ker Z = Setoid.ker (g • pattern I)) :
    info X Z = point X (g • .block 1 I) := by
  rw [info_congr reads, ← smul_info g (dependsOnFinite_pattern I), info_pattern, smul_point]
theorem ModP.dependsOnVar_info : DependsOnVar (info X Z) Z := dependsOnVar_condProj Z _
theorem ModP.info_pair (h : Independent Z Z') : info X (pair Z Z') = (ConeAdd.coneAdd (info X Z) (info X Z')) := by
  obtain ⟨I, hI⟩ := h.left
  obtain ⟨g, fixes, J, disjoint, hJ⟩ := h.exists_fixing_factorsThrough I
  rw [← fixes] at hI
  have both : (g • pair Z Z').FactorsThrough (pattern (I ∪ J)) :=
    fun _ _ eq => Prod.ext (hI.pattern_mono (by simp) eq) (hJ.pattern_mono (by simp) eq)
  apply MulAction.injective g
  simp only [group_smul_coneAdd, smul_info g, h.left, h.right, h.left.prodMk h.right]
  rw [info_eq_condProj hI, info_eq_condProj hJ, info_eq_condProj both, block_union disjoint]
  exact (independent_pattern disjoint).condProj_pair_coneAdd dependsOnVar_block dependsOnVar_block
    hI hJ
theorem Discrete.Independent.norm_info_pair_sq (h : Independent Z Z') :
    ‖info X (pair Z Z')‖ ^ 2 = ‖info X Z‖ ^ 2 + ‖info X Z'‖ ^ 2 := by
  simp [info_pair h, norm_coneAdd_sq, h.inner_eq_zero dependsOnVar_info dependsOnVar_info]
theorem ModP.info_const (const : ∀ ω ω', Z ω = Z ω') : info X Z = 0 :=
  ((dependsOnFinite_pattern _).independent_unit.mono .rfl fun _ _ _ => const ..).condProj_eq_zero
    dependsOnVar_block
theorem ModP.norm_sq_le_inner_info (hZ : DependsOnFinite Z) (h : Z'.FactorsThrough Z) :
    ‖info X Z'‖ ^ 2 ≤ ⟪info X Z, info X Z'⟫ := by
  obtain ⟨I, hI⟩ := hZ
  rw [info_eq_condProj hI, info_eq_condProj fun _ _ eq => h (hI eq), ← inner_condProj_self]
  exact ((dependsOnVar_condProj Z' _).mono h).inner_le_inner_condProj _
theorem ModP.dist_info_sq_le (hZ : DependsOnFinite Z) (h : Z'.FactorsThrough Z) :
    dist (info X Z) (info X Z') ^ 2 ≤ ‖info X Z‖ ^ 2 - ‖info X Z'‖ ^ 2 := by
  linarith [dist_sq_eq (info X Z) (info X Z'), norm_sq_le_inner_info (X := X) hZ h]
theorem ModP.info_add_comp_coneAdd_info [AddCommGroup β] {E : SampleSpace → β} (hE : Uniform E)
    (hEZ : Independent E Z)
    (κ : α → β) : (ConeAdd.coneAdd (info X (E + κ ∘ Z)) (info X Z)) = (ConeAdd.coneAdd (info X E) (info X Z)) := by
  rw [← info_pair (hE.add_comp_and_independent hEZ κ).2, ← info_pair hEZ]
  exact info_congr (Setoid.ext (by simp +contextual [pair]))
theorem ModP.inner_info_nonneg [IsCentered y] (hZ : Uniform Z) (hy : DependsOnVar y Z')
    (hZ' : DependsOnFinite Z') : 0 ≤ ⟪y, info X Z⟫ := by
  obtain ⟨_, _⟩ := And.intro hZ.finite hZ.nonempty
  obtain ⟨_⟩ := nonempty_commRing α
  let T := pair Z Z'
  have on_T : DependsOnVar y T := hy.pair_right Z
  obtain ⟨D, hD, fresh⟩ : ∃ D : SampleSpace → α, Uniform D ∧ Independent D T :=
    (hZ.dependsOnFinite.prodMk hZ').exists_uniform_independent α
  have fresh' : Independent (D + Z) T := (hD.add_comp_and_independent fresh Prod.fst).2
  have unseen {E : SampleSpace → α} (hE : Independent E T) : ⟪y, info X E⟫ = 0 :=
    hE.symm.inner_eq_zero on_T dependsOnVar_info
  have same : (ConeAdd.coneAdd (info X (Z + D)) (info X D)) = (ConeAdd.coneAdd (info X Z) (info X D)) :=
    info_add_comp_coneAdd_info hZ fresh.of_pair_left.symm id
  calc 0 = ⟪y, info X (D + Z)⟫ + ⟪y, info X D⟫ := by rw [unseen fresh, unseen fresh', add_zero]
    _ ≤ ⟪y, (ConeAdd.coneAdd (info X (D + Z)) (info X D))⟫ := inner_add_inner_le ..
    _ = ⟪(ConeAdd.coneAdd (info X D) (info X Z)), y⟫ := by rw [add_comm D, same, coneAdd_comm, inner_comm]
    _ = ⟪y, info X Z⟫ := by
        rw [fresh.inner_coneAdd_left dependsOnVar_info (dependsOnVar_info.pair_left _) on_T,
          inner_comm]
section Families
variable {σ : Type} {α : σ → Type} {Z : SampleSpace → ∀ i, α i} (h : Uniform Z)
include h
theorem ModP.info_tuple [Fintype σ] : info X Z = coneSum .univ fun i => info X (Z · i) := by
  trans info X fun ω (j : (Finset.univ : Finset σ)) => Z ω j
  · exact info_congr (Setoid.ext (by simp [funext_iff]))
  refine coneSum_induction_on (P := fun (t : Finset σ) u => info X (fun ω (j : t) => Z ω j) = u)
    _ ?_ ?_
  ·
    exact info_const fun _ _ => Subsingleton.elim ..
  ·
    rintro i - t hi _ rfl
    rw [← info_pair (h.independent_of_notMem hi)]
    exact info_congr (Setoid.ext (by simp [funext_iff, pair, or_imp, forall_and]))
end Families
end
end

-- New.ModP.Family.OppositeInfo
section
open Function Discrete CatZeroCone ModP
open scoped NNReal RealInnerProductSpace
variable {X : Type*} [CatZeroCone X] [EntropyCone X] {y : X}
  [IsCentered y] {α β : Type} {Z : SampleSpace → α} {A : SampleSpace → β}
namespace ModP
theorem block_neg_eq_coneAdd {I J} (disjoint : Disjoint J I) :
    (EntropyCone.point X (PartitionProfile.block (-1) I)) = (ConeAdd.coneAdd (info X (pattern J)) (EntropyCone.point X (PartitionProfile.block (-1) (J ∪ I)))) := by
  rw [info_pattern, ← EntropyCone.point_add]
  exact congrArg (EntropyCone.point X <| .ofCoeffs ·)
    (by ext; grind [Finsupp.add_apply, Finsupp.indicator_apply, Finset.disjoint_left])
theorem isOpposite_block (I) : IsOpposite (info X (pattern I)) ((EntropyCone.point X (PartitionProfile.block (-1) I))) := by
  rw [info_pattern, PartitionProfile.block_neg]
  exact isOpposite_map_neg (EntropyCone.point X <| .ofCoeffs ·) EntropyCone.point_add _
theorem DependsOnVar.neg_inner_info_le_inner_block (hy : DependsOnVar y Z) (hZ : DependsOnFinite Z)
    (I) :
    -⟪y, info X Z⟫ ≤ ⟪y, (EntropyCone.point X (PartitionProfile.block (-1) I))⟫ := by
  let f (K) := info X (pattern K)
  suffices y ∈ {t | -⟪t, (EntropyCone.point X (PartitionProfile.block (-1) I))⟫ ≤ ⟪y, info X Z⟫ + dist t y * ‖f I‖} by
    simpa [neg_le] using this
  refine closure_minimal (fun t large_split => ?_) (isClosed_le (continuous_id.coneInner continuous_const).neg (by fun_prop))
    (EntropyCone.centered_subset_closure IsCentered.mem)
  obtain ⟨L, le, known, split⟩ :
      ∃ L, I ⊆ L ∧ Z.FactorsThrough (pattern L) ∧ Splits (f L) ((EntropyCone.point X (PartitionProfile.block (-1) L))) t := by
    simpa only [f, info_pattern] using
      ((Filter.eventually_ge_atTop I).and (hZ.eventually_factorsThrough.and large_split)).exists
  obtain ⟨J, disjoint, rfl⟩ : ∃ J, Disjoint J I ∧ J ∪ I = L :=
    ⟨_, Finset.sdiff_disjoint, Finset.sdiff_union_of_subset le⟩
  have distance : dist (f (J ∪ I)) (f J) = ‖f I‖ := by
    simp only [f, info_pattern, block_union disjoint, dist_comm ((ConeAdd.coneAdd _ _)), dist_self_coneAdd]
  have superadditive : ⟪t, f J⟫ + ⟪t, (EntropyCone.point X (PartitionProfile.block (-1) (J ∪ I)))⟫ ≤ ⟪t, (EntropyCone.point X (PartitionProfile.block (-1) I))⟫ := by
    grw [block_neg_eq_coneAdd disjoint, inner_add_inner_le]
  have project : ⟪y, f (J ∪ I)⟫ ≤ ⟪y, info X Z⟫ := by
    grw [inner_comm, hy.inner_le_inner_condProj, info_eq_condProj known, ← info_pattern, inner_comm]
  calc -⟪t, (EntropyCone.point X (PartitionProfile.block (-1) I))⟫ ≤ ⟪t, f (J ∪ I)⟫ - ⟪t, f J⟫ := by
        linarith [split.inner_eq_neg (isOpposite_block _)]
    _ ≤ ⟪y, f (J ∪ I)⟫ - ⟪y, f J⟫ + dist t y * ‖f I‖ := by
        linarith [distance ▸ inner_sub_sub_add_le_dist_mul_dist t y _ (f J)]
    _ ≤ _ := by grw [project, ← inner_info_nonneg (uniform_pattern J) hy hZ, sub_zero]
theorem DependsOnVar.inner_block_nonneg {I J} (hy : DependsOnVar y (pattern J))
    (disjoint : Disjoint J I) : 0 ≤ ⟪y, (EntropyCone.point X (PartitionProfile.block (-1) I))⟫ := by
  grw [block_neg_eq_coneAdd disjoint, ← inner_add_inner_le,
    ← hy.neg_inner_info_le_inner_block (dependsOnFinite_pattern J), add_neg_cancel]
variable (X Z) in
noncomputable def oppositeInfo : X :=
  let (g, I) : LocalPerm × Finset Site :=
    Classical.epsilon fun (g, I) => Setoid.ker Z = Setoid.ker (g • pattern I)
  EntropyCone.point X (g • .block (-1) I)
instance : IsCentered (oppositeInfo X Z) := ⟨EntropyCone.point_mem_centered _⟩
variable (Z) in
theorem DependsOnVar.neg_inner_info_le (hy : DependsOnVar y A) (hA : DependsOnFinite A) :
    -⟪y, info X A⟫ ≤ ⟪y, oppositeInfo X Z⟫ := by
  obtain ⟨g, I, eq⟩ : ∃ (g : LocalPerm) (I : _), g • (EntropyCone.point X (PartitionProfile.block (-1) I)) = oppositeInfo X Z :=
    ⟨_, _, EntropyCone.smul_point ..⟩
  have moved : -⟪g⁻¹ • y, info X (g⁻¹ • A)⟫ ≤ ⟪g⁻¹ • y, (EntropyCone.point X (PartitionProfile.block (-1) I))⟫ :=
    (hy.smul _).neg_inner_info_le_inner_block (hA.smul _) I
  rwa [← smul_info _ hA, inner_group_smul, ← inner_group_smul g _ ((EntropyCone.point X (PartitionProfile.block (-1) I))), smul_inv_smul,
    eq] at moved
theorem DependsOnVar.inner_info_coneAdd_nonneg (hy : DependsOnVar y A) (hA : DependsOnFinite A) :
    0 ≤ ⟪y, (ConeAdd.coneAdd (info X A) (oppositeInfo X Z))⟫ := by
  grw [← inner_add_inner_le, ← hy.neg_inner_info_le Z hA, add_neg_cancel]
end ModP
namespace Discrete.Uniform
theorem isOpposite_oppositeInfo (hZ : Uniform Z) : IsOpposite (info X Z) (oppositeInfo X Z) := by
  unfold oppositeInfo
  split
  rename_i g I chosen
  have reads : Setoid.ker Z = .ker (g • pattern I) :=
    (chosen ▸ Classical.epsilon_spec (Prod.exists'.2 hZ.exists_ker_eq_ker_smul) :)
  rw [IsOpposite, info_congr reads, ← smul_info g (dependsOnFinite_pattern I),
    ← EntropyCone.smul_point, ← group_smul_coneAdd, isOpposite_block, group_smul_zero]
theorem inner_info_le (hZ : Uniform Z) (hy : DependsOnVar y A) (hA : DependsOnFinite A) :
    ⟪y, info X Z⟫ ≤ ⟪y, info X A⟫ := by
  linarith [hZ.isOpposite_oppositeInfo.inner_add_inner_nonpos y, hy.neg_inner_info_le Z hA]
theorem splits_oppositeInfo (hZ : Uniform Z) (hy : DependsOnVar y Z) :
    Splits (info X Z) (oppositeInfo X Z) y :=
  hZ.isOpposite_oppositeInfo.splits_of_nonneg
    (neg_le_iff_add_nonneg'.1 (hy.neg_inner_info_le Z hZ.dependsOnFinite))
theorem coneAdd_smul_info_coneAdd_smul_oppositeInfo (hZ : Uniform Z) (hy : DependsOnVar y Z)
    (θ : ℝ≥0) : (ConeAdd.coneAdd (ConeAdd.coneAdd y (θ • info X Z)) (θ • oppositeInfo X Z)) = y :=
  ((hZ.splits_oppositeInfo hy).smul_pair θ θ).coneAdd_coneAdd_eq_self
    (hZ.isOpposite_oppositeInfo.smul θ)
end Discrete.Uniform
end

-- New.ModP.Family.Basic
section
open Function Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace
noncomputable section
section
namespace ModP
end ModP
open ModP
variable {X : Type*} {Γ Δ Θ : Type} [Finite Γ] [Finite Δ] [Finite Θ] {α : Type}
section
variable (Γ) [Nonempty Γ]
def ModP.uniformVariable : SampleSpace → Γ :=
  ((DependsOnFinite.const ()).exists_uniform_independent Γ).choose
theorem ModP.uniform_uniformVariable : Uniform (uniformVariable Γ) :=
  ((DependsOnFinite.const ()).exists_uniform_independent Γ).choose_spec.1
variable (Δ) in
theorem ModP.exists_uniform_pair [Nonempty Δ] :
    ∃ (E : SampleSpace → Γ) (D : SampleSpace → Δ), Uniform (pair E D) :=
  ⟨_, _, uniform_uniformVariable (Γ × Δ)⟩
end
variable [CatZeroCone X] [EntropyCone X] [Nonempty Γ] [Nonempty Δ] [Nonempty Θ]
variable (X Γ) in
def ModP.CenteredFamily := {z : X // DependsOnVar z (uniformVariable Γ) ∧ z ∈ EntropyCone.centered X}
section
namespace ModP.CenteredFamily
end ModP.CenteredFamily
open ModP.CenteredFamily
variable {x y : CenteredFamily X Γ} {E : SampleSpace → Γ}
def ModP.CenteredFamily.toFun (x : CenteredFamily X Γ) (E : SampleSpace → Γ) : X :=
  invFun (fun g : LocalPerm => g • uniformVariable Γ) E • x.1
instance : CoeFun (CenteredFamily X Γ) fun _ => (SampleSpace → Γ) → X := ⟨toFun⟩
theorem ModP.CenteredFamily.apply_smul_uniformVariable (x : CenteredFamily X Γ) (g : LocalPerm) :
    x (g • uniformVariable Γ) = g • x.1 :=
  x.2.1.smul_eq_smul
    (invFun_eq (f := fun g : LocalPerm => g • uniformVariable Γ) ⟨g, rfl⟩)
theorem ModP.CenteredFamily.smul_apply_eq_apply_smul (x : CenteredFamily X Γ) (g : LocalPerm) (hE : Uniform E) :
    g • x E = x (g • E) := by
  obtain ⟨k, rfl⟩ := (uniform_uniformVariable Γ).exists_smul_eq hE
  rw [← mul_smul, apply_smul_uniformVariable, apply_smul_uniformVariable, mul_smul]
theorem ModP.CenteredFamily.dependsOnVar (x : CenteredFamily X Γ) (hE : Uniform E) : DependsOnVar (x E) E :=
  fun g hg => (x.smul_apply_eq_apply_smul g hE).trans (congrArg x hg)
instance : IsCentered (x E) := ⟨EntropyCone.smul_mem_centered _ _ x.2.2⟩
theorem ModP.CenteredFamily.isFinitelySupported (x : CenteredFamily X Γ) (hE : Uniform E) : IsFinitelySupported (x E) :=
  (x.dependsOnVar hE).isFinitelySupported hE.dependsOnFinite
theorem ModP.CenteredFamily.eq_of_apply_eq (E : SampleSpace → Γ) (h : x E = y E) : x = y :=
  Subtype.ext (MulAction.injective _ h)
theorem ModP.CenteredFamily.ext (h : ∀ E, Uniform E → x E = y E) :
    x = y := eq_of_apply_eq _ (h _ (uniform_uniformVariable Γ))
def ModP.CenteredFamily.mk (f : (SampleSpace → Γ) → X) (hf : ∀ (g : LocalPerm) {E}, Uniform E → g • f E = f (g • E))
    [∀ E, IsCentered (f E)] : CenteredFamily X Γ :=
  ⟨f (uniformVariable Γ), fun g hg => (hf g (uniform_uniformVariable Γ)).trans
    (congrArg f hg), IsCentered.mem⟩
theorem ModP.CenteredFamily.mk_apply {f : (SampleSpace → Γ) → X} {hf} [∀ E, IsCentered (f E)] (hE : Uniform E) :
    mk f hf E = f E := by
  obtain ⟨g, rfl⟩ := (uniform_uniformVariable Γ).exists_smul_eq hE
  exact (apply_smul_uniformVariable _ g).trans (hf g (uniform_uniformVariable Γ))
theorem ModP.CenteredFamily.exists_apply_eq_of_dependsOnVar (hE : Uniform E) {z : X} [IsCentered z]
    (hz : DependsOnVar z E) : ∃ x : CenteredFamily X Γ, x E = z := by
  obtain ⟨g, rfl⟩ := (uniform_uniformVariable Γ).exists_smul_eq hE
  exact ⟨⟨g⁻¹ • z, by simpa only [inv_smul_smul] using hz.smul g⁻¹, IsCentered.mem⟩,
    (apply_smul_uniformVariable _ g).trans (smul_inv_smul g z)⟩
def ModP.CenteredFamily.comap (x : CenteredFamily X Δ) (f : Γ → Δ) (hf : IsBalanced f) : CenteredFamily X Γ :=
  mk (fun E => x (f ∘ E)) fun g _ hE => x.smul_apply_eq_apply_smul g (hE.comp hf)
@[simp] theorem ModP.CenteredFamily.comap_apply (x : CenteredFamily X Δ) (f : Γ → Δ) (hf : IsBalanced f)
    (hE : Uniform E) :
    x.comap f hf E = x (f ∘ E) :=
  mk_apply hE
theorem ModP.CenteredFamily.comap_comap (x : CenteredFamily X Θ) {f : Γ → Δ} {g : Δ → Θ} (hf : IsBalanced f)
    (hg : IsBalanced g) : (x.comap g hg).comap f hf = x.comap (g ∘ f) (hg.comp hf) :=
  ext fun E hE => by simp only [comap_apply, hE, hE.comp hf, comp_assoc]
@[simp] theorem ModP.CenteredFamily.comap_id (x : CenteredFamily X Γ) (h : IsBalanced (id : Γ → Γ)) :
    x.comap id h = x :=
  ext fun _ => comap_apply _ _ _
instance : CatZeroCone (CenteredFamily X Γ) :=
  ((isSubcone_dependsOnVar (uniformVariable Γ)).inter EntropyCone.isSubcone_centered).catZeroCone
variable (X) in
def ModP.infoComp (ψ : Γ → α) : CenteredFamily X Γ :=
  mk (fun E => info X (ψ ∘ E)) fun g _ hE => smul_info g (hE.dependsOnFinite.comp ψ)
theorem ModP.infoComp_apply (ψ : Γ → α) (hE : Uniform E) : infoComp X ψ E = info X (ψ ∘ E) :=
  mk_apply hE
theorem ModP.infoComp_comp_of_injective {β : Type} {ψ : Γ → α} {f : α → β}
    (hf : Injective f) : infoComp X (f ∘ ψ) = infoComp X ψ := ext fun _ hE => by
  rw [infoComp_apply _ hE, infoComp_apply _ hE]
  exact info_comp_of_injective hf
instance : One (CenteredFamily X Γ) := ⟨infoComp X id⟩
@[simp] theorem ModP.CenteredFamily.one_apply (hE : Uniform E) :
    (1 : CenteredFamily X Γ) E = info X E := infoComp_apply id hE
variable (x y E)
theorem ModP.CenteredFamily.isConeEmbedding_apply :
    IsConeEmbedding fun x : CenteredFamily X Γ => x E := ⟨fun _ _ => inner_group_smul ..⟩
@[simp] theorem ModP.CenteredFamily.zero_apply : (0 : CenteredFamily X Γ) E = 0 := group_smul_zero _
@[simp] theorem ModP.CenteredFamily.nnreal_smul_apply (c : ℝ≥0) (x : CenteredFamily X Γ) (E : SampleSpace → Γ) :
    (c • x) E = c • x E :=
  smul_comm ..
@[simp] theorem ModP.CenteredFamily.dist_apply : dist (x E) (y E) = dist x y :=
  (isConeEmbedding_apply E).isometry.dist_eq x y
@[simp] theorem ModP.CenteredFamily.add_apply : ((ConeAdd.coneAdd x y)) E = (ConeAdd.coneAdd (x E) (y E)) := group_smul_coneAdd ..
theorem ModP.CenteredFamily.coneSum_apply {σ : Type} (s : Finset σ) (x : σ → CenteredFamily X Γ)
    (E : SampleSpace → Γ) : coneSum s x E = coneSum s (x · E) :=
  map_coneSum (f := fun z : CenteredFamily X Γ => z E) (zero_apply E) (add_apply · · E) s x
@[simp] theorem ModP.CenteredFamily.inner_apply : ⟪x E, y E⟫ = ⟪x, y⟫ := inner_group_smul ..
variable {E} in
theorem ModP.CenteredFamily.inner_apply_info (hE : Uniform E) : ⟪x E, info X E⟫ = ⟪x, 1⟫ := by
  rw [← one_apply hE, inner_apply]
@[simp] theorem ModP.CenteredFamily.norm_apply : ‖x E‖ = ‖x‖ := norm_group_smul ..
section Comap
variable (x y : CenteredFamily X Δ) (f : Γ → Δ) (hf : IsBalanced f)
@[simp] theorem ModP.CenteredFamily.comap_zero : (0 : CenteredFamily X Δ).comap f hf = 0 := ext (by simp +contextual)
@[simp] theorem ModP.CenteredFamily.comap_smul (c : ℝ≥0) : (c • x).comap f hf = c • x.comap f hf :=
  ext (by simp +contextual)
@[simp] theorem ModP.CenteredFamily.comap_add : ((ConeAdd.coneAdd x y)).comap f hf = (ConeAdd.coneAdd (x.comap f hf) (y.comap f hf)) :=
  ext (by simp +contextual)
@[simp] theorem ModP.CenteredFamily.inner_comap : ⟪x.comap f hf, y.comap f hf⟫ = ⟪x, y⟫ := by
  rw [← inner_apply _ _ (uniformVariable Γ), comap_apply _ _ _ (uniform_uniformVariable Γ),
    comap_apply _ _ _ (uniform_uniformVariable Γ),
    inner_apply]
theorem ModP.CenteredFamily.isConeEmbedding_comap : IsConeEmbedding fun z :
    CenteredFamily X Δ => z.comap f hf := ⟨fun _ _ => inner_comap ..⟩
@[simp] theorem ModP.CenteredFamily.norm_comap : ‖x.comap f hf‖ = ‖x‖ := (isConeEmbedding_comap f hf).norm_map x
@[simp] theorem ModP.CenteredFamily.dist_comap : dist (x.comap f hf) (y.comap f hf) = dist x y :=
  (isConeEmbedding_comap f hf).isometry.dist_eq x y
theorem ModP.CenteredFamily.continuous_comap : Continuous fun z : CenteredFamily X Δ => z.comap f hf :=
  (isConeEmbedding_comap f hf).isometry.continuous
theorem ModP.CenteredFamily.comap_surjective {f : Γ → Δ} (hf : Bijective f) :
    Surjective fun z : CenteredFamily X Δ => z.comap f (.of_bijective hf) := fun x => by
  obtain ⟨e, rfl⟩ : ∃ e : Γ ≃ Δ, e = f := ⟨.ofBijective f hf, rfl⟩
  exact ⟨x.comap e.symm (.of_bijective e.symm.bijective), by simp [comap_comap]⟩
theorem ModP.infoComp_comap {f : Γ → Δ} {ψ : Δ → α} (hf : IsBalanced f) :
    (infoComp X ψ).comap f hf = infoComp X (ψ ∘ f) :=
  ext fun E hE => by simp [hE, hE.comp hf, infoComp_apply, comp_assoc]
theorem ModP.one_comap {f : Γ → Δ} (hf : IsBalanced f) :
    (1 : CenteredFamily X Δ).comap f hf = infoComp X f :=
  infoComp_comap hf
theorem ModP.CenteredFamily.comap_one (bijective : Bijective f) :
    (1 : CenteredFamily X Δ).comap f (.of_bijective bijective) = 1 :=
  (one_comap _).trans (infoComp_comp_of_injective (ψ := id) bijective.injective)
@[simp] theorem ModP.inner_comap_one : ⟪x.comap f hf, 1⟫ = ⟪x, 1⟫ := by
  obtain ⟨E, hE⟩ : ∃ E, Uniform E := ⟨_, uniform_uniformVariable Γ⟩
  have hD := hE.comp hf
  have on_D : DependsOnVar (x (f ∘ E)) (f ∘ E) := x.dependsOnVar hD
  have on_E : DependsOnVar (x (f ∘ E)) E := on_D.mono (.comp_left .rfl f)
  rw [← inner_apply_info _ hE, comap_apply _ _ _ hE, ← x.inner_apply_info hD]
  exact (hE.inner_info_le on_D hD.dependsOnFinite).antisymm
    (hD.inner_info_le on_E hE.dependsOnFinite)
end Comap
variable {x y E}
theorem ModP.CenteredFamily.inner_apply_oppositeInfo (x : CenteredFamily X Γ) (hE : Uniform E) :
    ⟪x E, oppositeInfo X E⟫ = -⟪x, 1⟫ := by
  rw [(hE.splits_oppositeInfo (x.dependsOnVar hE)).inner_eq_neg hE.isOpposite_oppositeInfo,
    x.inner_apply_info hE]
theorem ModP.inner_one_eq_sum {ι : Type} {s : Finset ι} {x : ι → CenteredFamily X Γ}
    (above : ∀ D, Uniform D → ∀ u, ∑ i ∈ s, ⟪x i D, u⟫ ≤ ⟪y D, u⟫) :
    ⟪y, 1⟫ = ∑ i ∈ s, ⟪x i, 1⟫ := by
  have hD := uniform_uniformVariable Γ
  have negated : ∑ i ∈ s, -⟪x i, 1⟫ ≤ -⟪y, 1⟫ := by
    simpa only [inner_apply_oppositeInfo _ hD] using above _ hD (oppositeInfo X (uniformVariable Γ))
  refine le_antisymm (by simpa using negated) ?_
  simpa only [inner_apply_info _ hD] using above _ hD (info X (uniformVariable Γ))
theorem ModP.inner_coneAdd_one (x y : CenteredFamily X Γ) :
    ⟪(ConeAdd.coneAdd x y), 1⟫ = ⟪x, 1⟫ + ⟪y, 1⟫ := by
  simpa using inner_one_eq_sum (s := .univ) (x := ![x, y]) fun D _ u => by
    simpa [inner_comm _ u] using inner_add_inner_le u (x D) (y D)
theorem ModP.CenteredFamily.splits_smul_one (θ : ℝ≥0) (x y : CenteredFamily X Γ) : Splits x y (θ • 1) := by
  refine .smul ?_ θ
  simp only [Splits, inner_comm (1 : CenteredFamily X Γ), inner_coneAdd_one]
theorem ModP.CenteredFamily.inner_add_smul_one (x y : CenteredFamily X Γ) (θ : ℝ≥0) :
    ⟪x, (ConeAdd.coneAdd y (θ • 1))⟫ = ⟪x, y⟫ + θ * ⟪x, 1⟫ := by
  rw [(splits_smul_one θ x y).rotate, CatZeroCone.inner_smul_right]
theorem ModP.CenteredFamily.dist_add_smul_one (x y : CenteredFamily X Γ) (θ : ℝ≥0) :
    dist ((ConeAdd.coneAdd x (θ • 1))) ((ConeAdd.coneAdd y (θ • 1))) = dist x y :=
  (splits_smul_one θ x y).dist_coneAdd_coneAdd
section Map
variable (x y) (f : Γ → Δ) (hf : IsBalanced f)
def ModP.CenteredFamily.map : CenteredFamily X Δ := (isConeEmbedding_comap f hf).nearest x
theorem ModP.CenteredFamily.map_apply (hE : Uniform E) : x.map f hf (f ∘ E) = condProj (f ∘ E) (x E) := by
  obtain ⟨z, eq⟩ :=
    exists_apply_eq_of_dependsOnVar (hE.comp hf) (dependsOnVar_condProj (f ∘ E) (x E))
  have near (z' : CenteredFamily X Δ) : dist x (z.comap f hf) ≤ dist x (z'.comap f hf) := by
    simp only [← dist_apply x _ E, comap_apply _ _ _ hE, eq]
    exact (z'.dependsOnVar (hE.comp hf)).dist_condProj_le _
  rw [← eq, map, ← (isConeEmbedding_comap f hf).eq_nearest_of_dist_le (near _)]
theorem ModP.CenteredFamily.one_map {f : Γ → Δ} (hf : IsBalanced f) : (1 : CenteredFamily X Γ).map f hf = 1 :=
  (isConeEmbedding_comap f hf).nearest_eq_of_inner_eq fun z =>
    by rw [inner_comm, inner_comap_one, inner_comm]
@[simp] theorem ModP.CenteredFamily.map_id (h : IsBalanced (id : Γ → Γ)) : x.map id h = x :=
  (isConeEmbedding_comap id h).nearest_eq_of_inner_eq fun z => by rw [comap_id]
theorem ModP.CenteredFamily.map_smul (c : ℝ≥0) : (c • x).map f hf = c • x.map f hf :=
  (isConeEmbedding_comap f hf).nearest_smul c x
theorem ModP.CenteredFamily.dist_map_le : dist (x.map f hf) (y.map f hf) ≤ dist x y :=
  (isConeEmbedding_comap f hf).dist_nearest_le x y
theorem ModP.CenteredFamily.inner_comap_le_inner_map (z : CenteredFamily X Δ) : ⟪x, z.comap f hf⟫ ≤ ⟪x.map f hf, z⟫ :=
  (isConeEmbedding_comap f hf).inner_le_inner_nearest x z
variable {x f}
theorem ModP.CenteredFamily.map_comap_comm_of_bijective {Θ' : Type} [Finite Θ'] [Nonempty Θ'] {u : Θ → Γ} {u' : Θ' → Δ}
    {f' : Θ → Θ'} {hf' : IsBalanced f'} (hu : IsBalanced u) (hu' : Bijective u')
    (cover : f ∘ u = u' ∘ f') : (x.comap u hu).map f' hf' =
      (x.map f hf).comap u' (.of_bijective hu') :=
  (isConeEmbedding_comap f hf).nearest_map x (isConeEmbedding_comap f' hf')
    (isConeEmbedding_comap u hu).isometry (comap_surjective hu')
    fun _ => by simp only [comap_comap, cover]
theorem ModP.CenteredFamily.map_comp_comap {u : Θ → Γ} (hu : IsBalanced u) :
    (x.comap u hu).map (f ∘ u) (hf.comp hu) = x.map f hf :=
  (map_comap_comm_of_bijective hf hu bijective_id rfl).trans (comap_id ..)
end Map
def ModP.CenteredFamily.prod (x : CenteredFamily X Γ) (y : CenteredFamily X Δ) : CenteredFamily X (Γ × Δ) :=
  (ConeAdd.coneAdd (x.comap Prod.fst isBalanced_fst) (y.comap Prod.snd isBalanced_snd))
variable {x' y' : CenteredFamily X Δ} {D : SampleSpace → Δ}
theorem ModP.CenteredFamily.prod_pair (h : Uniform (pair E D)) : x.prod x' (pair E D) = (ConeAdd.coneAdd (x E) (x' D)) := by
  simp only [prod, add_apply, comap_apply, h]
  rfl
theorem ModP.CenteredFamily.smul_prod (c : ℝ≥0) (x : CenteredFamily X Γ) (y : CenteredFamily X Δ) :
    c • x.prod y = (c • x).prod (c • y) := by
  simp [prod, smul_coneAdd]
theorem ModP.CenteredFamily.one_prod_one : (1 : CenteredFamily X Γ).prod (1 : CenteredFamily X Δ) = 1 := by
  obtain ⟨E, D, h⟩ := exists_uniform_pair Γ Δ
  exact eq_of_apply_eq (pair E D) (by simp [prod_pair, h, h.fst, h.snd, info_pair h.independent])
theorem ModP.CenteredFamily.prod_smul_one (c : ℝ≥0) :
    (c • 1 : CenteredFamily X Γ).prod (c • 1 : CenteredFamily X Δ) = c • 1 := by
  rw [← smul_prod, one_prod_one]
theorem ModP.CenteredFamily.inner_coneSum_apply {σ : Type} [Fintype σ] {E : SampleSpace → σ → Γ} (hE : Uniform E)
    (x y : σ → CenteredFamily X Γ) :
    ⟪coneSum .univ fun i => x i (E · i), coneSum .univ fun i => y i (E · i)⟫ =
      ∑ i, ⟪x i, y i⟫ := by
  let On (t : Finset σ) (u : X) := IsCentered u ∧ DependsOnVar u fun ω (j : t) => E ω j
  have term (z : CenteredFamily X Γ) (i) : DependsOnVar (z (E · i)) (E · i) :=
    z.dependsOnVar (hE.apply i)
  have add (z : CenteredFamily X Γ) {i t u} (hi : i ∉ t) :
      On t u → On (t.cons i hi) ((ConeAdd.coneAdd (z (E · i)) u)) := by
    rintro ⟨_, hu⟩
    refine ⟨inferInstance, .coneAdd ((term z i).mono ?_) (hu.mono ?_)⟩ <;>
      simp +contextual [FactorsThrough, funext_iff]
  have orthogonal {i t u v} (hi : i ∉ t) : On t u → On t v →
      ⟪(ConeAdd.coneAdd (x i (E · i)) u), (ConeAdd.coneAdd (y i (E · i)) v)⟫ = ⟪x i, y i⟫ + ⟪u, v⟫ := by
    rintro ⟨_, hu⟩ ⟨_, hv⟩
    rw [(hE.independent_of_notMem hi).inner_coneAdd_coneAdd (term _ i) hu (term _ i) hv,
      inner_apply]
  refine And.left <| coneSum_induction_on₂
    (P := fun t u v => ⟪u, v⟫ = ∑ i ∈ t, ⟪x i, y i⟫ ∧ On t u ∧ On t v) .univ ?_ ?_
  · exact ⟨by simp, ⟨inferInstance, .zero _⟩, inferInstance, .zero _⟩
  · rintro i - t hi u v ⟨sum, hu, hv⟩
    refine ⟨?_, add (x i) hi hu, add (y i) hi hv⟩
    rw [orthogonal hi hu hv, sum, Finset.sum_cons]
theorem ModP.CenteredFamily.prod_add_prod : (ConeAdd.coneAdd (x.prod x') (y.prod y')) = ((ConeAdd.coneAdd x y)).prod ((ConeAdd.coneAdd x' y')) := by
  obtain ⟨E, D, h⟩ := exists_uniform_pair Γ Δ
  refine eq_of_apply_eq (pair E D) ?_
  simpa only [add_apply, prod_pair h] using h.independent.coneAdd_coneAdd_coneAdd_comm
    (x.dependsOnVar h.fst) (x'.dependsOnVar h.snd) (y.dependsOnVar h.fst) (y'.dependsOnVar h.snd)
@[simp] theorem ModP.CenteredFamily.inner_prod : ⟪x.prod x', y.prod y'⟫ = ⟪x, y⟫ + ⟪x', y'⟫ := by
  obtain ⟨E, D, h⟩ := exists_uniform_pair Γ Δ
  simpa only [← prod_pair h, inner_apply] using h.independent.inner_coneAdd_coneAdd
    (x.dependsOnVar h.fst) (x'.dependsOnVar h.snd) (y.dependsOnVar h.fst) (y'.dependsOnVar h.snd)
theorem ModP.CenteredFamily.inner_prod_le_of_add_smul_one_eq {u : CenteredFamily X (Γ × Δ)} {c c' : ℝ≥0}
    (agree : (ConeAdd.coneAdd u ((c • 1 : CenteredFamily X Γ).prod (c' • 1))) = ((ConeAdd.coneAdd y (c • 1))).prod ((ConeAdd.coneAdd y' (c' • 1)))) :
    ⟪x.prod x', u⟫ ≤ ⟪x, y⟫ + ⟪x', y'⟫ := by
  have paired :
      ⟪x.prod x', u⟫ + (c * ⟪x, 1⟫ + c' * ⟪x', 1⟫) ≤ ⟪x, (ConeAdd.coneAdd y (c • 1))⟫ + ⟪x', (ConeAdd.coneAdd y' (c' • 1))⟫ := by
    simpa only [agree, inner_prod, CatZeroCone.inner_smul_right] using
      inner_add_inner_le (x.prod x') u (.prod (c • 1) (c' • 1))
  linarith [inner_add_smul_one x y c, inner_add_smul_one x' y' c']
@[simp] theorem ModP.CenteredFamily.inner_prod_one : ⟪x.prod x', 1⟫ = ⟪x, 1⟫ + ⟪x', 1⟫ := by
  rw [← one_prod_one, inner_prod]
theorem ModP.CenteredFamily.norm_prod_sq : ‖x.prod x'‖ ^ 2 = ‖x‖ ^ 2 + ‖x'‖ ^ 2 := by
    simp only [← inner_self, inner_prod]
theorem ModP.CenteredFamily.dist_prod_sq : dist (x.prod x') (y.prod y') ^ 2 = dist x y ^ 2 + dist x' y' ^ 2 := by
  simp only [dist_sq_eq, norm_prod_sq, inner_prod]
  ring
theorem ModP.CenteredFamily.map_prod {Θ' : Type} [Finite Θ'] [Nonempty Θ'] {f : Γ → Δ} {w : CenteredFamily X Θ}
    {g : Θ → Θ'} (hf : IsBalanced f) (hg : IsBalanced g) :
    (x.prod w).map _ (hf.prodMap hg) = (x.map f hf).prod (w.map g hg) := by
  obtain ⟨E, C, h⟩ := exists_uniform_pair Γ Θ
  have h' : Uniform (pair (f ∘ E) (g ∘ C)) := h.comp (hf.prodMap hg)
  refine eq_of_apply_eq (pair (f ∘ E) (g ∘ C)) ((map_apply _ _ _ h).trans ?_)
  rw [prod_pair h, prod_pair h', map_apply _ _ _ h.fst, map_apply _ _ _ h.snd]
  exact h.independent.condProj_pair_coneAdd (x.dependsOnVar h.fst) (w.dependsOnVar h.snd)
    (.comp_left .rfl f) (.comp_left .rfl g)
@[simp] theorem ModP.CenteredFamily.map_fst_prod : (x.prod x').map Prod.fst isBalanced_fst = x :=
  (isConeEmbedding_comap _ _).nearest_eq_of_inner_eq fun z => by
    simpa [prod] using inner_prod (y := z) (y' := (0 : CenteredFamily X Δ))
theorem ModP.CenteredFamily.map_snd_prod : (x.prod x').map Prod.snd isBalanced_snd = x' :=
  (isConeEmbedding_comap _ _).nearest_eq_of_inner_eq fun z => by
    simpa [prod] using inner_prod (y := (0 : CenteredFamily X Γ)) (y' := z)
theorem ModP.CenteredFamily.inner_map_add_comap_one_le {π : Θ → Δ} {π' : Θ → Γ} (both : Bijective fun d => (π d, π' d))
    (hπ : IsBalanced π) (hπ' : IsBalanced π') (z : CenteredFamily X Θ) (x : CenteredFamily X Γ) :
    ⟪((ConeAdd.coneAdd z (x.comap π' hπ'))).map π hπ, 1⟫ ≤ ⟪z, 1⟫ := by
  obtain ⟨T, hT⟩ : ∃ T : SampleSpace → Θ, Uniform T := ⟨_, uniform_uniformVariable Θ⟩
  have hD := hT.comp hπ
  obtain ⟨I, hI⟩ := hD.dependsOnFinite
  let o := EntropyCone.point X (.block (-1) I)
  set u := (ConeAdd.coneAdd z (x.comap π' hπ'))
  have far (σ : LocalPerm) (J) (off : Disjoint I J)
      (known : (σ • (π' ∘ T)).FactorsThrough (pattern J)) : -⟪z, 1⟫ ≤ ⟪σ • u T, o⟫ := by
    rw [u.smul_apply_eq_apply_smul σ hT]
    let T' := σ • T
    have hT' : Uniform T' := hT.smul σ
    have first : -⟪z, 1⟫ ≤ ⟪z T', o⟫ := by
      rw [← inner_apply_info _ hT']
      exact (z.dependsOnVar hT').neg_inner_info_le_inner_block hT'.dependsOnFinite I
    have second : 0 ≤ ⟪x (π' ∘ T'), o⟫ :=
      ((x.dependsOnVar (hT'.comp hπ')).mono known).inner_block_nonneg off.symm
    calc -⟪z, 1⟫ ≤ ⟪z T', o⟫ + ⟪x (π' ∘ T'), o⟫ := by linarith
      _ ≤ ⟪u T', o⟫ := by simpa [u, hT', inner_comm _ o] using inner_add_inner_le ..
  have apart : Independent (π' ∘ T) (π ∘ T) := (hT.comp (.of_bijective both)).independent.symm
  have depends : DependsOnVar (u T) (pair (π ∘ T) (π' ∘ T)) :=
    (u.dependsOnVar hT).mono fun _ _ eq => both.1 eq
  have limit : -⟪z, 1⟫ ≤ ⟪condProj (π ∘ T) (u T), o⟫ :=
    depends.le_inner_condProj apart FactorsThrough.rfl I fun σ _ => far σ
  calc ⟪u.map π hπ, 1⟫ = ⟪condProj (π ∘ T) (u T), info X (π ∘ T)⟫ := by
        rw [← map_apply _ _ hπ hT, inner_apply_info _ hD]
    _ ≤ ⟪condProj (π ∘ T) (u T), info X (pattern I)⟫ :=
        hD.inner_info_le ((dependsOnVar_condProj _ _).mono hI) (dependsOnFinite_pattern I)
    _ ≤ -⟪condProj (π ∘ T) (u T), o⟫ :=
        le_neg_iff_add_nonpos_right.2 ((isOpposite_block I).inner_add_inner_nonpos _)
    _ ≤ ⟪z, 1⟫ := neg_le.1 limit
end
end
end
end

-- New.ModP.Family.Order
section
open Function Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace
namespace ModP
namespace CenteredFamily
variable {X : Type*} [CatZeroCone X] [EntropyCone X] {Γ Δ Θ α : Type}
  [Finite Γ] [Finite Δ] [Finite Θ] [AddCommGroup Γ]
  {x x' y y' z u : CenteredFamily X Γ} {ϱ : ℝ≥0} {δ δ' : ℝ}
section Nonempty
variable [Nonempty Δ] [Nonempty Θ]
def LeAlong (f : Δ → Γ) (x : CenteredFamily X Γ) (y : CenteredFamily X Δ) (δ : ℝ := 0) : Prop :=
  ∀ ⦃E D⦄, Uniform (pair E D) → dist ((ConeAdd.coneAdd (x (E + f ∘ D)) (y D))) ((ConeAdd.coneAdd (x E) (y D))) ≤ δ
instance : LE (CenteredFamily X Γ) := ⟨(LeAlong (AddMonoidHom.id Γ) · ·)⟩
section Along
variable {f f' : Δ → Γ} {y y' : CenteredFamily X Δ}
omit [Finite Γ] [Finite Δ] [Nonempty Δ] in
theorem isBalanced_shear (f : Δ → Γ) : IsBalanced fun q : Γ × Δ => (q.1 + f q.2, q.2) :=
  .of_bijective (bijective_shear f)
theorem shear_pair {E D} (h : Uniform (pair E D)) :
    ((ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x y) _ (ModP.CenteredFamily.isBalanced_shear f))) (pair E D) = (ConeAdd.coneAdd (x (E + f ∘ D)) (y D)) :=
  (comap_apply _ _ _ h).trans (prod_pair (h.shear f))
theorem leAlong_iff_dist : LeAlong f x y δ ↔ dist ((ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x y) _ (ModP.CenteredFamily.isBalanced_shear f))) (x.prod y) ≤ δ := by
  have eval {E D} (h : Uniform (pair E D)) :
      dist ((ConeAdd.coneAdd (x (E + f ∘ D)) (y D))) ((ConeAdd.coneAdd (x E) (y D))) = dist ((ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x y) _ (ModP.CenteredFamily.isBalanced_shear f))) (x.prod y) := by
    rw [← dist_apply _ _ (pair E D), shear_pair h, prod_pair h]
  obtain ⟨E, D, h⟩ := exists_uniform_pair Γ Δ
  exact ⟨fun le => (eval h).ge.trans (le h), fun le _ _ h => (eval h).le.trans le⟩
theorem leAlong_iff_comap_shear_prod_eq : LeAlong f x y ↔ (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x y) _ (ModP.CenteredFamily.isBalanced_shear f)) = x.prod y :=
  leAlong_iff_dist.trans dist_le_zero
theorem isClosed_leAlong {τ : Type*} [TopologicalSpace τ] {x : τ → CenteredFamily X Γ}
    {y : τ → CenteredFamily X Δ} (hx : Continuous x) (hy : Continuous y) :
    IsClosed {t | LeAlong f (x t) (y t)} := by
  simp only [leAlong_iff_comap_shear_prod_eq, prod]
  have ca : Continuous fun t => (x t).comap (Prod.fst : Γ × Δ → Γ) isBalanced_fst :=
    (continuous_comap _ isBalanced_fst).comp hx
  have cb : Continuous fun t => (y t).comap (Prod.snd : Γ × Δ → Δ) isBalanced_snd :=
    (continuous_comap _ isBalanced_snd).comp hy
  have cp := ca.coneAdd cb
  exact isClosed_eq ((continuous_comap _ (isBalanced_shear f)).comp cp) cp
namespace LeAlong
theorem eq (h : LeAlong f x y) {E D} (hED : Uniform (pair E D)) : (ConeAdd.coneAdd (x (E + f ∘ D)) (y D)) = (ConeAdd.coneAdd (x E) (y D)) :=
  dist_le_zero.1 (h hED)
theorem shear_eq (h : LeAlong (f - f') x y) : (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x y) _ (ModP.CenteredFamily.isBalanced_shear f)) = (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x y) _ (ModP.CenteredFamily.isBalanced_shear f')) := by
  conv_rhs => rw [← leAlong_iff_comap_shear_prod_eq.1 h]
  simp [comap_comap, comp_def]
theorem zero : LeAlong 0 x y := fun _ _ _ => by simp
theorem zero_left : LeAlong f 0 y := fun _ _ _ => by simp
theorem sub (h : LeAlong f x y) (h' : LeAlong f' x y) : LeAlong (f - f') x y := by
  have same : (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x y) _ (ModP.CenteredFamily.isBalanced_shear f)) = (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x y) _ (ModP.CenteredFamily.isBalanced_shear (f - f'))) := shear_eq (by rwa [sub_sub_cancel])
  rwa [leAlong_iff_comap_shear_prod_eq, ← same, ← leAlong_iff_comap_shear_prod_eq]
theorem neg (h : LeAlong f x y) : LeAlong (-f) x y := by simpa using zero.sub h
theorem add (h : LeAlong f x y) (h' : LeAlong f' x y) : LeAlong (f + f') x y := by
  simpa using h.sub h'.neg
theorem sum {σ : Type} [Fintype σ] {f : σ → Δ → Γ} (h : ∀ s, LeAlong (f s) x y) :
    LeAlong (∑ s, f s) x y :=
  Finset.sum_induction f (LeAlong · x y) (fun _ _ => add) zero fun s _ => h s
theorem zsmul (h : LeAlong f x y) (m : ℤ) : LeAlong (m • f) x y :=
  (AddSubgroup.ofSub {f | LeAlong f x y} ⟨0, zero⟩ fun _ hf _ hf' => add hf (neg hf')).zsmul_mem h m
section
variable {Γ' : Type} [Finite Γ'] [AddCommGroup Γ'] (h : LeAlong f x y δ)
include h
theorem nonneg : 0 ≤ δ := dist_nonneg.trans (leAlong_iff_dist.1 h)
theorem mono (le : δ ≤ δ') : LeAlong f x y δ' := fun _ _ hED => (h hED).trans le
theorem congr (eq : ∀ d, f d = f' d) : LeAlong f' x y δ := funext eq ▸ h
theorem smul_mul (c : ℝ≥0) : LeAlong f (c • x) (c • y) (c * δ) := fun E D hED => by
  simp only [nnreal_smul_apply, ← smul_coneAdd]
  grw [dist_smul_smul, h hED]
theorem comap {F : Θ → Γ'} {π' : Θ → Δ} (π : Γ' →+ Γ) (hπ : IsBalanced π) (hπ' : IsBalanced π')
    (comm : π ∘ F = f ∘ π') :
    LeAlong F (x.comap π hπ) (y.comap π' hπ') δ := fun E D hED => by
  rw [comap_apply _ _ _ (hED.shear F).fst, comap_apply _ _ _ hED.fst, comap_apply _ _ _ hED.snd,
    map_comp_add, ← comp_assoc, comm]
  exact h (hED.comp (hπ.prodMap hπ'))
theorem comap_right {π : Θ → Δ} (hπ : IsBalanced π) : LeAlong (f ∘ π) x (y.comap π hπ) δ := by
  simpa using h.comap (F := f ∘ π) (.id Γ) isBalanced_id hπ rfl
theorem comap_left {F : Δ → Γ'} (π : Γ' →+ Γ) (hπ : IsBalanced π) (comm : π ∘ F = f) :
    LeAlong F (x.comap π hπ) y δ := by
  simpa using h.comap π hπ isBalanced_id comm
theorem coneAdd (h' : LeAlong f x' y' δ') : LeAlong f ((ConeAdd.coneAdd x x')) ((ConeAdd.coneAdd y y')) (δ + δ') := by
  rw [leAlong_iff_dist] at *
  grw [← prod_add_prod, comap_add, dist_coneAdd_coneAdd_le, h, h']
theorem leAlong_coneAdd (h' : LeAlong f x' y') : LeAlong f ((ConeAdd.coneAdd x x')) ((ConeAdd.coneAdd y y')) δ := by
  simpa using h.coneAdd h'
theorem coneAdd_right (y' : CenteredFamily X Δ) : LeAlong f x ((ConeAdd.coneAdd y y')) δ := by
  simpa using h.coneAdd zero_left
theorem coneAdd_left (y' : CenteredFamily X Δ) : LeAlong f x ((ConeAdd.coneAdd y' y)) δ :=
  coneAdd_comm y y' ▸ h.coneAdd_right y'
theorem prod_fst {w : CenteredFamily X Θ} :
    LeAlong (f ∘ Prod.fst) x (y.prod w) δ := (h.comap_right _).coneAdd_right _
theorem prod_snd {w : CenteredFamily X Θ} :
    LeAlong (f ∘ Prod.snd) x (w.prod y) δ := (h.comap_right _).coneAdd_left _
theorem map {F : Θ → Γ'} {π' : Δ → Θ} (π : Γ →+ Γ') (hπ : IsBalanced π) (hπ' : IsBalanced π')
    (comm : F ∘ π' = π ∘ f) :
    LeAlong F (x.map π hπ) (y.map π' hπ') δ := by
  grw [leAlong_iff_dist, ← map_prod,
    ← map_comap_comm_of_bijective (hf' := hπ.prodMap hπ') _ (isBalanced_shear f)
    (bijective_shear F) (funext (by simpa using congrFun comm.symm)), dist_map_le,
    leAlong_iff_dist.1 h]
theorem map_left (π : Γ →+ Γ') (hπ : IsBalanced π) : LeAlong (π ∘ f) (x.map π hπ) y δ := by
  simpa using h.map π hπ isBalanced_id rfl
end
theorem map_right {f : Θ → Γ} {π : Δ → Θ} {hπ : IsBalanced π} (h : LeAlong (f ∘ π) x y δ) :
    LeAlong f x (y.map π hπ) δ := by
  simpa using h.map (.id Γ) isBalanced_id hπ rfl
theorem add_coneAdd (h : LeAlong f x y) (h' : LeAlong f' x y') : LeAlong (f + f') x ((ConeAdd.coneAdd y y')) :=
  (h.coneAdd_right y').add (h'.coneAdd_left y)
theorem coneSum_coneSum {σ : Type} {x : σ → CenteredFamily X Γ} {y : σ → CenteredFamily X Δ}
    (s : Finset σ) (h : ∀ i, LeAlong f (x i) (y i)) : LeAlong f (coneSum s x) (coneSum s y) :=
  coneSum_induction_on₂ (P := fun _ => (LeAlong f · ·)) s zero_left fun i _ _ _ _ _ =>
    (h i).leAlong_coneAdd
theorem smul (h : LeAlong f x y) (c : ℝ≥0) : LeAlong f (c • x) (c • y) := by
  simpa using h.smul_mul c
end LeAlong
end Along
theorem zero_le (x : CenteredFamily X Γ) : 0 ≤ x := .zero_left
theorem one_leAlong_infoComp (κ : α → Γ) (ζ : Θ → α) : LeAlong (κ ∘ ζ) 1 (infoComp X ζ) :=
  fun E D hED => by
    simpa [hED.fst, (hED.shear _).fst, infoComp_apply _ hED.snd] using!
      info_add_comp_coneAdd_info hED.fst (hED.independent.comp id ζ) κ
theorem one_le_one : (1 : CenteredFamily X Γ) ≤ 1 := one_leAlong_infoComp id id
theorem leAlong_const_mul_of_le {q : ℕ} [NeZero q] {x y : CenteredFamily X (ZMod q)} (h : x ≤ y)
    (c : ZMod q) :
    LeAlong (c * ·) x y := by
  simpa [Pi.smul_def] using h.zsmul c.val
theorem smul_mono {a b : ℝ≥0} (hab : a ≤ b) (h : x ≤ y) : a • x ≤ b • y := by
  obtain ⟨t, rfl⟩ := exists_add_of_le hab
  exact smul_coneAdd_smul a t y ▸ (h.smul a).coneAdd_right _
theorem coneAdd_le_coneAdd (h : x ≤ y) (h' : x' ≤ y') : (ConeAdd.coneAdd x x') ≤ (ConeAdd.coneAdd y y') :=
  h.leAlong_coneAdd h'
end Nonempty
variable [AddCommGroup Δ] [Nonempty Θ]
section Prod
variable {y : CenteredFamily X Δ} {w : CenteredFamily X Θ} {f : Θ → Γ} {g : Θ → Δ}
theorem LeAlong.prod_left (h : LeAlong f x w) (h' : LeAlong g y w) :
    LeAlong (fun d => (f d, g d)) (x.prod y) w := by
  have left : LeAlong (f ·, 0) (x.prod y) ((ConeAdd.coneAdd w 0)) :=
    (h.comap_left (.fst Γ Δ) _ rfl).leAlong_coneAdd (zero.comap_left (.snd Γ Δ) _ rfl)
  have right : LeAlong (0, g ·) (x.prod y) ((ConeAdd.coneAdd 0 w)) :=
    (zero.comap_left (.fst Γ Δ) _ rfl).leAlong_coneAdd (h'.comap_left (.snd Γ Δ) _ rfl)
  simp only [coneAdd_zero, zero_coneAdd] at left right
  exact (left.add right).congr (by simp)
omit [AddCommGroup Δ] in
theorem LeAlong.prod_right [Nonempty Δ] {y : CenteredFamily X Δ} {g : Δ → Γ} (h : LeAlong g x y)
    (h' : LeAlong f x w) :
    LeAlong (fun d => g d.1 + f d.2) x (y.prod w) :=
  h.prod_fst.add h'.prod_snd
theorem LeAlong.prod {Θ' : Type} [Finite Θ'] [Nonempty Θ'] {w' : CenteredFamily X Θ'} {g : Θ' → Δ}
    (h : LeAlong f x w) (h' : LeAlong g y w') : LeAlong (Prod.map f g) (x.prod y) (w.prod w') :=
  h.prod_fst.prod_left h'.prod_snd
end Prod
section
variable {y : CenteredFamily X Δ} {z : CenteredFamily X Θ} {g : Δ →+ Γ} {f : Θ → Δ}
abbrev shearHom (g : Δ →+ Γ) : Γ × Δ →+ Γ × Δ := ((AddMonoidHom.id Γ).coprod g).prod (.snd Γ Δ)
theorem LeAlong.shear_left {φ F} (h : LeAlong φ x z) (h' : LeAlong f y z)
    (comm : ∀ a, shearHom g (F a) = (φ a, f a) := by simp) : LeAlong F ((ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x y) _ (ModP.CenteredFamily.isBalanced_shear g))) z :=
  (h.prod_left h').comap_left (shearHom g) _ (funext comm)
theorem LeAlong.shear_right {ψ φ F} (h : LeAlong φ y x) (h' : LeAlong f y z)
    (comm : ∀ e d, φ (e + ψ d) + f d = F (e, d) := by simp) :
    LeAlong F y ((ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x z) _ (ModP.CenteredFamily.isBalanced_shear ψ))) :=
  ((h.prod_right h').comap_right _).congr fun _ => comm ..
variable (x y) in
noncomputable def meetAlong (g : Δ →+ Γ := by exact .id _) : CenteredFamily X Γ :=
  ((ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x y) _ (ModP.CenteredFamily.isBalanced_shear g))).map _ isBalanced_fst
theorem dist_meetAlong_sq_le (x x' : CenteredFamily X Γ) (y y' : CenteredFamily X Δ) :
    dist (x.meetAlong y g) (x'.meetAlong y' g) ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  grw [meetAlong, meetAlong, dist_map_le, dist_comap, dist_prod_sq]
theorem LeAlong.dist_meetAlong_le (h : LeAlong g x y δ) : dist (x.meetAlong y g) x ≤ δ :=
  calc _ = dist (x.meetAlong y g) ((x.prod y).map _ isBalanced_fst) := by rw [map_fst_prod]
    _ ≤ δ := (dist_map_le ..).trans (leAlong_iff_dist.1 h)
theorem LeAlong.meetAlong_eq (h : LeAlong g x y) : x.meetAlong y g = x :=
  dist_le_zero.1 h.dist_meetAlong_le
theorem LeAlong.meetAlong (h : LeAlong f y z) : LeAlong (g ∘ f) (x.meetAlong y g) z :=
  (zero.shear_left h.neg (F := fun a => (g (f a), -f a))).map_left (.fst Γ Δ) _
theorem LeAlong.trans (h : LeAlong g x y) (h' : LeAlong f y z) : LeAlong (g ∘ f) x z :=
  h.meetAlong_eq ▸ h'.meetAlong
end
omit [AddCommGroup Δ] in
theorem LeAlong.of_le_left {f : Θ → Γ} {w : CenteredFamily X Θ} (h : x ≤ y) :
    LeAlong f y w → LeAlong f x w :=
  LeAlong.trans (g := .id Γ) h
theorem le_trans (h : x ≤ y) : y ≤ z → x ≤ z := LeAlong.of_le_left h
theorem le_trans' (h : y ≤ z) : x ≤ y → x ≤ z := (le_trans · h)
theorem leAlong_infoComp (h : x ≤ ϱ • 1) (κ : α → Γ) (ζ : Θ → α) :
    LeAlong (κ ∘ ζ) x (ϱ • infoComp X ζ) :=
  .of_le_left h ((one_leAlong_infoComp κ ζ).smul ϱ)
theorem leAlong_smul_one (h : x ≤ ϱ • 1) (κ : Θ → Γ) : LeAlong κ x (ϱ • 1) :=
  leAlong_infoComp h κ id
section
variable {f : Θ → Γ} {y : CenteredFamily X Θ}
theorem LeAlong.dist_prod_comap_le (hu : LeAlong id u z δ) (hf : IsBalanced f) :
    dist ((ConeAdd.coneAdd (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod u 0) _ (ModP.CenteredFamily.isBalanced_shear f)) (z.prod 0))) (z.prod (u.comap f hf)) ≤ δ := by
  obtain ⟨E, D, hED⟩ := exists_uniform_pair Γ Θ
  have independent : Uniform (pair (f ∘ D) E) := (hED.comp (isBalanced_id.prodMap hf)).swap
  have absorbed : dist ((ConeAdd.coneAdd (u (f ∘ D + E)) (z E))) ((ConeAdd.coneAdd (u (f ∘ D)) (z E))) ≤ δ := hu independent
  rw [← dist_apply _ _ (pair E D)]
  simpa [shear_pair hED, prod_pair hED, hED.snd, add_comm E, coneAdd_comm (z E)] using absorbed
theorem LeAlong.inner_le_inner_comap (h : LeAlong f x y) (hu : u ≤ z) (hf : IsBalanced f) :
    ⟪u, x⟫ ≤ ⟪u.comap f hf, y⟫ := by
  have moved : (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x y) _ (ModP.CenteredFamily.isBalanced_shear f)) = x.prod y := leAlong_iff_comap_shear_prod_eq.1 h
  have absorbed : (ConeAdd.coneAdd (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod u 0) _ (ModP.CenteredFamily.isBalanced_shear f)) (z.prod 0)) = z.prod (u.comap f hf) :=
    dist_le_zero.1 (hu.dist_prod_comap_le hf)
  have paired := calc ⟪x, u⟫ + ⟪x, z⟫
    _ = ⟪(ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x y) _ (ModP.CenteredFamily.isBalanced_shear f)), (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod u 0) _ (ModP.CenteredFamily.isBalanced_shear f))⟫ + ⟪x.prod y, z.prod 0⟫ := by simp
    _ ≤ ⟪x.prod y, (ConeAdd.coneAdd (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod u 0) _ (ModP.CenteredFamily.isBalanced_shear f)) (z.prod 0))⟫ := by grw [moved, inner_add_inner_le]
    _ = ⟪x, z⟫ + ⟪y, u.comap f hf⟫ := by rw [absorbed, inner_prod]
  linarith [inner_comm u x, inner_comm y (u.comap f hf)]
end
theorem inner_le_inner_of_le (hu : u ≤ z) (le : x ≤ y) : ⟪u, x⟫ ≤ ⟪u, y⟫ := by
  simpa using le.inner_le_inner_comap hu isBalanced_id
theorem norm_sq_le_inner_of_le (le : x ≤ y) : ‖x‖ ^ 2 ≤ ⟪x, y⟫ :=
  inner_self x ▸ inner_le_inner_of_le le le
theorem norm_sq_le (le : x ≤ y) : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  linarith [norm_sq_le_inner_of_le le, two_mul_inner_le x y]
theorem meetAlong_zero : x.meetAlong (0 : CenteredFamily X Γ) = 0 := by
  have below : x.meetAlong 0 ≤ 0 := (zero_le 0).meetAlong
  simpa using norm_sq_le below
theorem LeAlong.norm_le (h : LeAlong id x y δ) : ‖x‖ ≤ ‖y‖ + δ := by
  set m := x.meetAlong y
  have near : dist m x ≤ δ := LeAlong.dist_meetAlong_le (g := .id Γ) h
  have short : dist m (x.meetAlong 0) ^ 2 ≤ ‖y‖ ^ 2 := by
    simpa [norm_def] using dist_meetAlong_sq_le (g := .id Γ) x x y 0
  rw [meetAlong_zero] at short
  calc ‖x‖ ≤ dist m x + dist m 0 := dist_triangle_left x 0 m
    _ ≤ ‖y‖ + δ := by linarith [le_of_sq_le_sq short (CatZeroCone.norm_nonneg y)]
namespace LeAlong
variable {p : CenteredFamily X Γ} {θ : ℝ≥0} (h : LeAlong id p (θ • 1) δ)
include h
theorem exchange (le : LeAlong id x y δ') : θ * ⟪x, (1 : CenteredFamily X Γ)⟫ + ⟪y, p⟫ ≤
    ⟪x, p⟫ + θ * ⟪y, (1 : CenteredFamily X Γ)⟫ + δ * ‖x.prod y‖ + δ' * ‖(θ • (1 : CenteredFamily X Γ)).prod p‖ := by
  set n := θ • (1 : CenteredFamily X Γ)
  let w := (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x y) _ (ModP.CenteredFamily.isBalanced_shear id))
  let v := (ConeAdd.coneAdd (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod p 0) _ (ModP.CenteredFamily.isBalanced_shear id)) (n.prod 0))
  have near : dist v (n.prod p) ≤ δ := by simpa using! h.dist_prod_comap_le isBalanced_id
  have on_pairs : (ConeAdd.coneAdd (p.prod n) (n.prod 0)) = (ConeAdd.coneAdd (p.prod 0) (θ • 1)) := by
    rw [← prod_smul_one θ, prod_add_prod, prod_add_prod, coneAdd_comm 0]
  have coordinates : Bijective fun q : Γ × Γ => (q.1 + q.2, q.1) := by
    simpa [comp_def, add_comm] using (bijective_shear (@id Γ)).comp Prod.swap_bijective
  have sum : (ConeAdd.coneAdd v (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod n 0) _ (ModP.CenteredFamily.isBalanced_shear id))) = (ConeAdd.coneAdd (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod p 0) _ (ModP.CenteredFamily.isBalanced_shear id)) (θ • 1)) := by
    simpa [v, CenteredFamily.prod, comap_comap, comp_def, comap_one _ coordinates] using
      congr(($on_pairs).comap _ (.of_bijective coordinates))
  have added := calc ⟪w, v⟫ + θ * ⟪x, (1 : CenteredFamily X Γ)⟫
    _ ≤ ⟪w, (ConeAdd.coneAdd (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod p 0) _ (ModP.CenteredFamily.isBalanced_shear id)) (θ • 1))⟫ := by
        grw [← sum, ← inner_add_inner_le, ← CatZeroCone.inner_smul_right]
        simp [w, n]
    _ = ⟪x, p⟫ + θ * (⟪x, (1 : CenteredFamily X Γ)⟫ + ⟪y, (1 : CenteredFamily X Γ)⟫) := by simp [w, inner_add_smul_one]
  calc _ = ⟪x.prod y, n.prod p⟫ := by rw [inner_prod, CatZeroCone.inner_smul_right]
    _ ≤ ⟪w, n.prod p⟫ + δ' * ‖n.prod p‖ := inner_le_inner_add_of_dist_le (leAlong_iff_dist.1 le) _
    _ ≤ ⟪w, v⟫ + δ * ‖x.prod y‖ + δ' * ‖n.prod p‖ := by
        grw [inner_comm, inner_le_inner_add_of_dist_le near, inner_comm, norm_comap]
    _ ≤ _ := by linarith
theorem inner_le_add (y : CenteredFamily X Γ) : ⟪y, p⟫ ≤ θ * ⟪y, (1 : CenteredFamily X Γ)⟫ + δ * ‖y‖ := by
  simpa [CenteredFamily.prod] using h.exchange (y := y) zero_left
omit h in
theorem inner_one_le (le : LeAlong id x y δ) : ⟪x, (1 : CenteredFamily X Γ)⟫ ≤ ⟪y, (1 : CenteredFamily X Γ)⟫ + δ * ‖(1 : CenteredFamily X Γ)‖ := by
  simpa [CenteredFamily.prod] using zero_left.exchange (θ := 1) le
theorem dist_sq_le (le : LeAlong id x p δ) :
    dist x p ^ 2 ≤ 2 * θ * (⟪p, (1 : CenteredFamily X Γ)⟫ - ⟪x, (1 : CenteredFamily X Γ)⟫) + 11 * (δ * (‖θ • (1 : CenteredFamily X Γ)‖ + δ)) := by
  set N := ‖θ • (1 : CenteredFamily X Γ)‖ + δ
  have nonneg := h.nonneg
  have δ_le : δ ≤ N := le_add_of_nonneg_left (CatZeroCone.norm_nonneg _)
  have p_le : ‖p‖ ≤ N := h.norm_le
  have shorter : ‖x‖ ^ 2 ≤ ‖p‖ ^ 2 + 3 * (δ * N) := by
    nlinarith [pow_le_pow_left₀ (CatZeroCone.norm_nonneg x) le.norm_le 2]
  have prod_le (u) : ‖u.prod p‖ ≤ ‖(u : CenteredFamily X Γ)‖ + N := by
    grw [CenteredFamily.prod, norm_coneAdd_le, norm_comap, norm_comap, p_le]
  have exchanged := calc θ * ⟪x, (1 : CenteredFamily X Γ)⟫ + ⟪p, p⟫ - (⟪x, p⟫ + θ * ⟪p, (1 : CenteredFamily X Γ)⟫)
    _ ≤ δ * (‖x.prod p‖ + ‖(θ • (1 : CenteredFamily X Γ)).prod p‖) := by linarith [h.exchange le]
    _ ≤ δ * (N + δ + N + (‖θ • (1 : CenteredFamily X Γ)‖ + N)) := by grw [prod_le, prod_le, le.norm_le, p_le]
    _ = 4 * (δ * N) := by ring
  linarith [dist_sq_eq x p, inner_self p]
omit h in
theorem norm_coneAdd_sq_le (h : LeAlong id ((ConeAdd.coneAdd x y)) (θ • 1) δ) :
    ‖(ConeAdd.coneAdd x y)‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * θ * ⟪y, 1⟫ + δ ^ 2 := by
  have product : ⟪x, y⟫ + ‖y‖ ^ 2 ≤ θ * ⟪y, 1⟫ + δ * ‖y‖ := by
    grw [← inner_self, inner_comm, inner_add_inner_le, h.inner_le_add]
  linarith [norm_coneAdd_sq x y, sq_nonneg (‖y‖ - δ)]
end LeAlong
end CenteredFamily
export CenteredFamily (LeAlong)
end ModP
end

-- New.ModP.Family.SubtractInfo
section
open Function Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace
namespace ModP.CenteredFamily
variable {X : Type*} [CatZeroCone X] [EntropyCone X] {Γ Δ : Type}
  [Finite Γ] [Finite Δ] [Nonempty Δ] {θ : ℝ≥0}
variable [AddCommGroup Γ] {x : CenteredFamily X Γ} {y : CenteredFamily X Δ} {f : Δ → Γ}
  {M : Type} [Finite M] [AddCommGroup M]
theorem LeAlong.of_add_smul_one {δ : ℝ} (h : LeAlong f ((ConeAdd.coneAdd x (θ • 1))) ((ConeAdd.coneAdd y (θ • 1))) δ) :
    LeAlong f x y δ := by
  rwa [leAlong_iff_dist, ← prod_add_prod, prod_smul_one, comap_add, comap_smul,
    comap_one _ (bijective_shear f),
    dist_add_smul_one, ← leAlong_iff_dist] at h
theorem LeAlong.prodMk {f' : Δ → M} (h : LeAlong f (θ • 1) y) (h' : LeAlong f' (θ • 1) y) :
    LeAlong (fun d => (f d, f' d)) (θ • 1) y := by
  simpa only [prod_smul_one] using! h.prod_left h'
section
variable (h : LeAlong f (θ • 1) y)
include h
theorem LeAlong.comap_perm_prod_eq (κ : Γ → Equiv.Perm M) :
    (CenteredFamily.prod (θ • 1) y).comap _
      (.of_bijective (Equiv.prodCongrLeft (κ ∘ f)).bijective) = .prod (θ • 1) y := by
  have reindex : Bijective fun p : (Γ → M) × Γ => (fun c => p.1 (c + p.2), p.2) :=
    (Equiv.prodCongrLeft fun a => (Equiv.addRight a).symm.arrowCongr (.refl M)).bijective
  let read (p : (Γ → M) × Γ) := p.1 (0 + p.2)
  have entry : IsBalanced read :=
    ((isBalanced_eval 0).comp isBalanced_fst).comp (.of_bijective reindex)
  let w := (θ • 1 : CenteredFamily X ((Γ → M) × Γ)).prod y
  have pushed : w.map _ (entry.prodMap isBalanced_id) = .prod (θ • 1) y := by
    rw [map_prod entry isBalanced_id, map_id, map_smul, one_map]
  let shift (g : Δ → Γ) (q : ((Γ → M) × Γ) × Δ) := (q.1 + (0, g q.2), q.2)
  have index {g} (h : LeAlong g (θ • 1) y) :
      w.comap (shift g) (isBalanced_shear (0, g ·)) = w :=
    leAlong_iff_comap_shear_prod_eq.1 ((zero (Γ := Γ → M)).prodMk h)
  let τ : Equiv.Perm ((Γ → M) × Γ) := .prodCongrLeft fun a => .piCongrRight (κ <| · - a)
  have permutes : IsBalanced τ := .of_bijective τ.bijective
  have table := calc w.comap _ (permutes.prodMap isBalanced_id)
    _ = (θ • (1 : CenteredFamily X _).comap τ permutes).prod y := by
      simp [w, CenteredFamily.prod, comap_comap, comp_def]
    _ = w := by rw [comap_one _ τ.bijective]
  let u := shift f ∘ Prod.map τ id ∘ shift (-f)
  have hu : IsBalanced u := (isBalanced_shear (0, f ·)).comp <|
    (permutes.prodMap isBalanced_id).comp (isBalanced_shear (0, (-f) ·))
  have fixed : w.comap u hu = w := by
    conv_rhs => rw [← index h.neg, ← table, ← index h, comap_comap, comap_comap]
  have cover : Prod.map read id ∘ u = Equiv.prodCongrLeft (κ ∘ f) ∘ Prod.map read id :=
    funext (by simp [read, u, shift, τ])
  rw [← pushed, ← map_comap_comm_of_bijective _ hu (Equiv.bijective _) cover, fixed]
theorem LeAlong.of_factorsThrough {ψ : Δ → M} (known : ψ.FactorsThrough f) :
    LeAlong ψ (θ • 1) y := by
  obtain ⟨κ, rfl⟩ := (factorsThrough_iff ψ).1 known
  exact leAlong_iff_comap_shear_prod_eq.2 (h.comap_perm_prod_eq (.addRight ∘ κ))
end
theorem LeAlong.coneAdd_smul_info_eq {y : CenteredFamily X Γ} (above : θ • 1 ≤ y)
    {A A' : SampleSpace → M} {D} (hA : Uniform (pair A D)) (hA' : Uniform (pair A' D))
    (known : A'.FactorsThrough (pair A D)) :
    (ConeAdd.coneAdd (y D) (θ • info X A')) = (ConeAdd.coneAdd (y D) (θ • info X A)) := by
  obtain ⟨ψ, rfl⟩ := (factorsThrough_iff _).1 known
  have onto : Surjective fun q => (ψ q, q.2) := .of_comp hA'.surjective
  have permutes (d) : Bijective (ψ ⟨·, d⟩) :=
    Finite.surjective_iff_bijective.1 fun a => by simpa using onto (a, d)
  let w : CenteredFamily X (M × Γ) := .prod (θ • 1) y
  have value {A} (hA : Uniform (pair A D)) : (ConeAdd.coneAdd (y D) (θ • info X A)) = w (pair A D) := by
    simp [w, prod_pair hA, hA.fst, coneAdd_comm]
  have invariant : w.comap (fun q => (ψ q, q.2)) _ = w :=
    above.comap_perm_prod_eq fun d => .ofBijective _ (permutes d)
  rw [value hA, value hA']
  exact (comap_apply _ _ _ hA).symm.trans congr($invariant _)
theorem exists_coneAdd_smul_one_eq {y : CenteredFamily X Γ} (above : θ • 1 ≤ y) :
    ∃ z, (ConeAdd.coneAdd z (θ • 1)) = y := by
  let n (L) := θ • info X (pattern L)
  let o (L) := θ • EntropyCone.point X (.block (-1) L)
  have opposite (L) : IsOpposite (o L) (n L) := (isOpposite_block L).symm.smul θ
  have splits {L} {v : X} [IsCentered v] (hv : DependsOnVar v (pattern L)) : Splits (o L) (n L) v :=
    ((isOpposite_block L).splits_of_nonneg <| neg_le_iff_add_nonneg'.1 <|
      hv.neg_inner_info_le_inner_block (dependsOnFinite_pattern L) L).symm.smul_pair θ θ
  obtain ⟨I, -, D, hD, word_eq : Setoid.ker D = .ker (pattern I)⟩ :=
    exists_uniform_ker_eq_ker_pattern Γ ∅
  have on_I : DependsOnVar (y D) (pattern I) := (y.dependsOnVar hD).mono word_eq.ge
  suffices DependsOnVar ((ConeAdd.coneAdd (y D) (o I))) D by
    obtain ⟨c, eq : c D = (ConeAdd.coneAdd (y D) (o I))⟩ := exists_apply_eq_of_dependsOnVar hD this
    have restored : (ConeAdd.coneAdd (ConeAdd.coneAdd (y D) (o I)) (n I)) = y D := (splits on_I).coneAdd_coneAdd_eq_self (opposite I)
    exact ⟨c, eq_of_apply_eq D (by simpa [eq, hD, info_congr word_eq] using restored)⟩
  intro g (fixes : g • D = D)
  obtain ⟨J, disjoint, hg⟩ : ∃ J, Disjoint J I ∧ g.1 ∈ localPermsOn (J ∪ I) :=
    have ⟨T, large⟩ := g.eventually_mem_localPermsOn.exists_forall_of_atTop
    ⟨T \ I, Finset.sdiff_disjoint, large _ (by simp)⟩
  have terms : Splits (y D) (n J) (o (J ∪ I)) := .of_isOpposite (opposite _)
    (splits (on_I.mono (.pattern_mono .rfl (by simp))))
    (splits ((dependsOnVar_info.nnreal_smul θ).mono (.pattern_mono .rfl (by simp))))
  have split : (ConeAdd.coneAdd (y D) (o I)) = (ConeAdd.coneAdd (ConeAdd.coneAdd (y D) (n J)) (o (J ∪ I))) := by
    rw [terms.coneAdd_assoc, ← smul_coneAdd, ← block_neg_eq_coneAdd disjoint]
  have fixed_block : g • o (J ∪ I) = o (J ∪ I) := by
    rw [smul_comm, EntropyCone.smul_point, PartitionProfile.smul_block hg]
  suffices g • ((ConeAdd.coneAdd (y D) (n J))) = (ConeAdd.coneAdd (y D) (n J)) by rw [split, group_smul_coneAdd, this, fixed_block]
  let A := pattern J
  have hA : Uniform (pair A D) :=
    ((independent_pattern disjoint).mono .rfl word_eq.ge).uniform_pair (uniform_pattern J) hD
  have whole : (pattern (J ∪ I)).FactorsThrough (pair A D) := fun ω ω' eq => by
    have same : pattern I ω = pattern I ω' := word_eq.le (congrArg Prod.snd eq)
    simp_all [A, funext_iff, pattern, or_imp]
  have known : (g • A).FactorsThrough (pair A D) := fun _ _ eq =>
    factorsThrough_smul hg (.pattern_mono .rfl (by simp)) (whole eq)
  have moved : Uniform (pair (g • A) D) := fixes ▸ hA.smul g
  calc g • ((ConeAdd.coneAdd (y D) (θ • info X A)))
    _ = (ConeAdd.coneAdd (y D) (θ • info X (g • A))) := by
      rw [group_smul_coneAdd, smul_apply_eq_apply_smul _ g hD, fixes, smul_comm,
        smul_info _ hA.fst.dependsOnFinite]
    _ = (ConeAdd.coneAdd (y D) (θ • info X A)) := above.coneAdd_smul_info_eq hA moved known
end ModP.CenteredFamily
end

-- New.ModP.Family.Lattice
section
open Function Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace ModP.CenteredFamily
variable {X : Type*} [CatZeroCone X] [EntropyCone X] {Γ Δ : Type}
  [Finite Γ] [Finite Δ] [AddCommGroup Γ] [AddCommGroup Δ]
  {p q u v x y : CenteredFamily X Γ} {w : CenteredFamily X Δ} {θ : ℝ≥0}
class IsSelfAbsorbing (x : CenteredFamily X Γ) : Prop where
  le_self : x ≤ x
  exists_le : ∃ ϱ : ℝ≥0, x ≤ ϱ • 1
instance isSelfAbsorbing_zero :
    (0 : CenteredFamily X Γ).IsSelfAbsorbing := ⟨zero_le _, 0, zero_le _⟩
instance isSelfAbsorbing_one : (1 : CenteredFamily X Γ).IsSelfAbsorbing :=
  ⟨one_le_one, 1, by simp [one_le_one]⟩
namespace IsSelfAbsorbing
variable [hx : x.IsSelfAbsorbing]
omit hx in
theorem of_le [hy : y.IsSelfAbsorbing] (self : x ≤ x) (le : x ≤ y) : x.IsSelfAbsorbing :=
  ⟨self, hy.exists_le.imp fun _ => le_trans le⟩
theorem le_coneAdd_self : x ≤ (ConeAdd.coneAdd y x) := hx.le_self.coneAdd_left y
instance smul (c : ℝ≥0) : (c • x).IsSelfAbsorbing :=
  ⟨hx.le_self.smul c, hx.exists_le.elim fun ϱ le => ⟨c * ϱ, by simpa only [mul_smul] using! le.smul c⟩⟩
instance add [hy : y.IsSelfAbsorbing] : ((ConeAdd.coneAdd x y)).IsSelfAbsorbing := by
  obtain ⟨⟨ϱ, le⟩, θ, le'⟩ := And.intro hx.exists_le hy.exists_le
  exact ⟨coneAdd_le_coneAdd hx.le_self hy.le_self, ϱ + θ, by
    simpa only [smul_coneAdd_smul] using coneAdd_le_coneAdd le le'⟩
instance comap (f : Δ →+ Γ) (hf : IsBalanced f) : (x.comap f hf).IsSelfAbsorbing :=
  ⟨hx.le_self.comap f hf hf rfl, hx.exists_le.imp fun _ le =>
    (leAlong_smul_one le f).comap_left f hf rfl⟩
instance map (f : Γ →+ Δ) (hf : IsBalanced f) : (x.map f hf).IsSelfAbsorbing :=
  ⟨hx.le_self.map f hf hf rfl, hx.exists_le.imp fun _ le => by
    simpa only [map_smul, one_map] using! le.map (F := id) f hf hf rfl⟩
instance prod [w.IsSelfAbsorbing] : (x.prod w).IsSelfAbsorbing :=
  add (hx := comap (.fst Γ Δ) _) (hy := comap (.snd Γ Δ) _)
instance shear [w.IsSelfAbsorbing] (g : Δ →+ Γ) : ((ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x w) _ (ModP.CenteredFamily.isBalanced_shear g))).IsSelfAbsorbing :=
  comap (shearHom g) _
instance meetAlong [w.IsSelfAbsorbing] (g : Δ →+ Γ) : (x.meetAlong w g).IsSelfAbsorbing :=
  map (.fst Γ Δ) _
theorem comap_eq_self_of_leAlong {f : Γ → Γ} (h : LeAlong f x x) (hf : IsBalanced f) :
    x.comap f hf = x :=
  eq_of_norm_le_of_sq_le_inner (norm_comap ..).le le_rfl
    (by grw [← h.inner_le_inner_comap hx.le_self hf, inner_self])
theorem inner_le_inner (le : p ≤ q) : ⟪x, p⟫ ≤ ⟪x, q⟫ := inner_le_inner_of_le le_self le
end IsSelfAbsorbing
open IsSelfAbsorbing
theorem eq_of_le_of_ge (le : x ≤ y) (ge : y ≤ x) : x = y :=
  eq_of_inner_self_le (inner_le_inner_of_le le le) (inner_le_inner_of_le ge ge)
theorem isSubcone_le_self : IsSubcone {u : CenteredFamily X Γ | u ≤ u} where
  isClosed := isClosed_leAlong continuous_id continuous_id
  zero_mem := zero_le _
  smul_mem c _ h := h.smul c
  coneAdd_mem _ h _ := h.leAlong_coneAdd
theorem smul_le_of_forall_lt (le : ∀ a < θ, a • u ≤ x) : θ • u ≤ x := by
  obtain rfl | pos := eq_zero_or_pos θ
  · simp [zero_le]
  have closed : IsClosed {a : ℝ≥0 | a • u ≤ x} := isClosed_leAlong (by fun_prop) continuous_const
  exact closed.closure_subset_iff.2 (show Set.Iio θ ⊆ _ from le) (isLUB_Iio.mem_closure ⟨0, pos⟩)
section Along
variable {Θ : Type} [Finite Θ] [AddCommGroup Θ] {v : CenteredFamily X Θ} {g : Δ →+ Γ}
theorem leAlong_meetAlong {f : Γ →+ Θ} (h : LeAlong f v x) (h' : LeAlong (f ∘ g) v w) :
    LeAlong f v (x.meetAlong w g) :=
  .map_right (h.shear_right h'.neg)
theorem meetAlong_le (h : x ≤ y) : x.meetAlong w g ≤ y :=
  (h.shear_left .zero (F := (·, 0))).map_left (.fst Γ Δ) _
theorem meetAlong_mono {w'} (h : x ≤ y) (h' : w ≤ w') : x.meetAlong w g ≤ y.meetAlong w' g :=
  leAlong_meetAlong (meetAlong_le h) h'.meetAlong
theorem meet_le_left [x.IsSelfAbsorbing] : x.meetAlong w g ≤ x := meetAlong_le le_self
theorem meet_le_right [w.IsSelfAbsorbing] : LeAlong g (x.meetAlong w g) w := le_self.meetAlong
theorem leAlong_of_meetAlong_eq [w.IsSelfAbsorbing] (eq : x.meetAlong w g = x) : LeAlong g x w :=
  eq ▸ meet_le_right
theorem leAlong_meetAlong_iff [x.IsSelfAbsorbing] [w.IsSelfAbsorbing] {f : Γ →+ Θ} :
    LeAlong f v (x.meetAlong w g) ↔ LeAlong f v x ∧ LeAlong (f ∘ g) v w :=
  ⟨fun h => ⟨h.trans meet_le_left, h.trans meet_le_right⟩,
    fun h => leAlong_meetAlong h.1 h.2⟩
variable (x g) in
abbrev kernel : CenteredFamily X Γ := x.meetAlong 0 g
theorem kernel_eq_comap_map [x.IsSelfAbsorbing] {π : Γ →+ Θ} (hπ : IsBalanced π)
    (exact : Exact g π) : x.kernel g = (x.map π hπ).comap π hπ := by
  obtain ⟨σ, lifts⟩ := hπ.surjective.hasRightInverse
  choose q eq using fun e => (exact (e - σ (π e))).1 (by simp [lifts _])
  set k := x.kernel g
  set m := (x.map π hπ).comap π hπ
  have unseen {y} : LeAlong (g ∘ q) k y := meet_le_right.trans .zero_left
  have lifted : LeAlong (σ ∘ π) k x := (meet_le_left.sub unseen).congr (by simp [eq])
  have le : k ≤ m := ((lifted.map_right.comap_right hπ).add unseen).congr (by simp [eq])
  have below : m ≤ x := (le_self.map_left π hπ).comap_left π hπ rfl
  exact eq_of_le_of_ge le
    (leAlong_meetAlong below (LeAlong.zero.comap_left π hπ exact.comp_eq_zero))
end Along
theorem le_of_dist_sq_add_le [y.IsSelfAbsorbing] {s} (le : x ≤ y)
    (nearest : dist x s ^ 2 + dist s (s.meetAlong y) ^ 2 ≤ dist x (s.meetAlong y) ^ 2) : s ≤ y := by
  have near : dist x (s.meetAlong y) ^ 2 ≤ dist x s ^ 2 := by
    simpa [le.meetAlong_eq] using dist_meetAlong_sq_le (g := .id Γ) x s y y
  exact leAlong_of_meetAlong_eq (by simpa [eq_comm] using nearest.trans near)
theorem exists_isGLB {S : Set (CenteredFamily X Γ)} (mem : y ∈ S)
    (self : ∀ v ∈ S, v.IsSelfAbsorbing) : ∃ x, x.IsSelfAbsorbing ∧ IsGLB S x := by
  let C := upperBounds (lowerBounds S)
  have closed : IsClosed C := by
    simpa only [C, upperBounds, Set.ofPred_forall] using!
      isClosed_biInter fun z _ => isClosed_leAlong (f := id) continuous_const continuous_id
  have convex : IsConvex C := fun u hu v hv a b sum z hz => by
    simpa [smul_coneAdd_smul, sum] using! ((hu hz).smul a).leAlong_coneAdd ((hv hz).smul b)
  obtain ⟨x, above, shortest⟩ := convex.exists_nearest closed ⟨y, fun _ hz => hz mem⟩ 0
  have below : x ∈ lowerBounds S := fun v hv =>
    have := self v hv
    have meet : x.meetAlong v ∈ C := fun _ hz => leAlong_meetAlong (above hz) (hz hv)
    le_of_dist_sq_add_le (zero_le v) (shortest _ meet)
  have le_self : x ≤ x := above below
  have := self y mem
  exact ⟨x, .of_le le_self (below mem), below, above⟩
theorem map_fst_coneAdd_prod_zero {u : CenteredFamily X (Γ × Δ)} [u.IsSelfAbsorbing]
    [x.IsSelfAbsorbing] : ((ConeAdd.coneAdd u (x.prod 0))).map _ isBalanced_fst = (ConeAdd.coneAdd (u.map _ isBalanced_fst) x) := by
  rw [prod, comap_zero, coneAdd_zero]
  exact (isConeEmbedding_comap _ isBalanced_fst).nearest_coneAdd
    ((le_self.map_left (.fst Γ Δ) _).inner_le_inner_comap le_self _)
theorem eq_prod_of_leAlong {u : CenteredFamily X (Γ × Δ)} [u.IsSelfAbsorbing]
    (below : LeAlong (0, ·) u w) (above : LeAlong Prod.snd w u) :
    u = (u.map _ isBalanced_fst).prod w := by
  have second : LeAlong (fun q => (0, q.2)) u u := below.trans (g := .inr Γ Δ) above
  have first : LeAlong (fun q => (q.1, 0)) u u := (le_self.sub second).congr (by simp)
  have marginal : LeAlong (·, 0) u (u.map _ isBalanced_fst) := .map_right first
  exact eq_of_le_of_ge ((marginal.prod_right below).congr (by simp))
    ((le_self.map_left (.fst Γ Δ) _).prod_left above)
section Join
variable {Θ : Type} [Finite Θ] [Nonempty Θ] {g : Δ →+ Γ}
  {z : CenteredFamily X Θ} {φ : Θ → Δ} {ψ : Θ → Γ}
variable (x z ψ) in
def joinAlong : CenteredFamily X Θ := ((ConeAdd.coneAdd (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x z) _ (ModP.CenteredFamily.isBalanced_shear ψ)) (x.prod 0))).map _ isBalanced_snd
variable (x ψ) in
abbrev restrict : CenteredFamily X Θ := x.joinAlong 0 ψ
theorem smul_joinAlong : θ • x.joinAlong z ψ = (θ • x).joinAlong (θ • z) ψ := by
  simp [joinAlong, ← map_smul, smul_coneAdd, ← comap_smul, smul_prod]
theorem LeAlong.dist_joinAlong_sq_le (v : CenteredFamily X Γ) (z : CenteredFamily X Θ) {m y}
    (le : LeAlong ψ m y) :
    dist (v.joinAlong z ψ) y ^ 2 ≤ dist v m ^ 2 + dist z y ^ 2 := by
  have value : ((ConeAdd.coneAdd (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod m y) _ (ModP.CenteredFamily.isBalanced_shear ψ)) (v.prod 0))).map _ isBalanced_snd = y := by
    rw [leAlong_iff_comap_shear_prod_eq.1 le, prod_add_prod, map_snd_prod, coneAdd_zero]
  nth_rw 1 [← value]
  grw [joinAlong, dist_map_le, dist_coneAdd_right_le, dist_comap, dist_prod_sq]
theorem LeAlong.dist_joinAlong_le (v : CenteredFamily X Γ) {m y} (le : LeAlong ψ m y) :
    dist (v.joinAlong y ψ) y ≤ dist v m :=
  le_of_sq_le_sq (by simpa using le.dist_joinAlong_sq_le v y) dist_nonneg
theorem norm_restrict_le : ‖x.restrict ψ‖ ≤ ‖x‖ := LeAlong.zero_left.dist_joinAlong_le x
theorem leAlong_joinAlong_left [x.IsSelfAbsorbing] : LeAlong ψ x (x.joinAlong z ψ) :=
  have sheared : LeAlong (fun q => q.1 + ψ q.2) x ((ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x z) _ (ModP.CenteredFamily.isBalanced_shear ψ))) := le_self.shear_right .zero
  .map_right ((sheared.add_coneAdd le_self.prod_fst.neg).congr (by simp))
theorem LeAlong.joinAlong_right (h : LeAlong φ w z) : LeAlong φ w (x.joinAlong z ψ) :=
  .map_right (.coneAdd_right (zero.shear_right h) _)
theorem shear_add_leAlong (left : LeAlong (g ∘ φ) x z) (right : LeAlong φ w z) :
    LeAlong (fun a => (0, φ a)) ((ConeAdd.coneAdd (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x w) _ (ModP.CenteredFamily.isBalanced_shear g)) (v.prod 0))) z := by
  have fixed : LeAlong (fun a => (0, φ a)) (v.prod 0) 0 := LeAlong.zero.prod_left .zero_left
  simpa using (left.shear_left right (g := g)).leAlong_coneAdd fixed
theorem joinAlong_leAlong (left : LeAlong (g ∘ φ) x z) (right : LeAlong φ w z) :
    LeAlong φ (x.joinAlong w g) z :=
  (shear_add_leAlong left right).map_left (.snd Γ Δ) _
variable [hx : x.IsSelfAbsorbing] [hw : w.IsSelfAbsorbing]
omit hx in
theorem le_joinAlong_right : w ≤ x.joinAlong w g := hw.le_self.joinAlong_right
theorem joinAlong_leAlong_iff :
    LeAlong φ (x.joinAlong w g) z ↔ LeAlong (g ∘ φ) x z ∧ LeAlong φ w z :=
  ⟨fun h => ⟨leAlong_joinAlong_left.trans h, .of_le_left le_joinAlong_right h⟩,
    fun h => joinAlong_leAlong h.1 h.2⟩
omit hw in
theorem restrict_leAlong_iff : LeAlong φ (x.restrict g) z ↔ LeAlong (g ∘ φ) x z :=
  joinAlong_leAlong_iff.trans (and_iff_left .zero_left)
omit hw in
theorem restrict_eq_comap (hg : IsBalanced g) : x.restrict g = x.comap g hg :=
  (eq_of_le_of_ge (leAlong_joinAlong_left.comap_left g hg rfl)
    (restrict_leAlong_iff.2 (le_self.comap_right hg))).symm
instance IsSelfAbsorbing.joinAlong : (x.joinAlong w g).IsSelfAbsorbing := .map (.snd Γ Δ) _
theorem shear_add_eq_meet_prod_join [v.IsSelfAbsorbing] (le : x ≤ v) :
    (ConeAdd.coneAdd (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x w) _ (ModP.CenteredFamily.isBalanced_shear g)) (v.prod 0)) = ((ConeAdd.coneAdd (meetAlong x w g) v)).prod ((joinAlong x w g)) := by
  set u := (ConeAdd.coneAdd (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x w) _ (ModP.CenteredFamily.isBalanced_shear g)) (v.prod 0))
  have first : u.map _ isBalanced_fst = (ConeAdd.coneAdd (meetAlong x w g) v) := map_fst_coneAdd_prod_zero
  have below : LeAlong (0, ·) u ((joinAlong x w g)) :=
    shear_add_leAlong leAlong_joinAlong_left le_joinAlong_right
  have smaller : (ConeAdd.coneAdd (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x w) _ (ModP.CenteredFamily.isBalanced_shear g)) (x.prod 0)) ≤ u := coneAdd_le_coneAdd le_self (le.prod (zero_le 0))
  exact first ▸ eq_prod_of_leAlong below (smaller.map_left (.snd Γ Δ) _)
variable (x w g) in
theorem norm_meetAlong_sq_add : ‖(meetAlong x w g)‖ ^ 2 + ‖(joinAlong x w g)‖ ^ 2 = ‖x‖ ^ 2 + ‖w‖ ^ 2 := by
  calc _ = dist (((ConeAdd.coneAdd (meetAlong x w g) x)).prod ((joinAlong x w g))) (x.prod 0) ^ 2 := by
        rw [dist_prod_sq, dist_coneAdd_self, ← norm_def]
    _ = _ := by
        rw [← shear_add_eq_meet_prod_join le_self, dist_coneAdd_self, norm_comap, norm_prod_sq]
variable (x w g) in
theorem mass_meetAlong_add_mass_joinAlong : ⟪(meetAlong x w g), 1⟫ + ⟪(joinAlong x w g), 1⟫ = ⟪x, 1⟫ + ⟪w, 1⟫ := by
  have split : ⟪((ConeAdd.coneAdd (meetAlong x w g) x)).prod ((joinAlong x w g)), 1⟫ = ⟪(ConeAdd.coneAdd (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x w) _ (ModP.CenteredFamily.isBalanced_shear g)) (x.prod 0)), 1⟫ := by
    rw [shear_add_eq_meet_prod_join le_self]
  simp only [inner_coneAdd_one, inner_comap_one, inner_prod_one,
    CatZeroCone.inner_zero_left] at split
  linarith
end Join
section Pairs
variable (z : CenteredFamily X (Γ × Δ))
abbrev im : CenteredFamily X Γ := z.restrict (AddMonoidHom.inl Γ Δ)
abbrev ker : CenteredFamily X Δ := z.map (AddMonoidHom.snd Γ Δ) isBalanced_snd
instance [z.IsSelfAbsorbing] : z.ker.IsSelfAbsorbing := .map ..
theorem kernel_inl [z.IsSelfAbsorbing] : z.kernel (.inl Γ Δ) = prod 0 z.ker := by
  simpa [prod] using! kernel_eq_comap_map (π := .snd Γ Δ) isBalanced_snd (Exact.inl_snd (R := ℤ))
end Pairs
variable [hx : x.IsSelfAbsorbing] [hy : y.IsSelfAbsorbing]
theorem inner_add_inner_le_inner_meet_add (left : x ≤ v) (right : y ≤ v) (le : p ≤ q)
    (self : q ≤ q) : ⟪p, x⟫ + ⟪q, y⟫ ≤ ⟪p, x.meetAlong y⟫ + ⟪q, v⟫ := by
  obtain ⟨ϱ, bounded : x ≤ ϱ • 1⟩ := hx.exists_le
  let ι := AddMonoidHom.id Γ
  have split : (ConeAdd.coneAdd (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x y) _ (ModP.CenteredFamily.isBalanced_shear ι)) (prod (ϱ • 1) 0)) = ((ConeAdd.coneAdd (x.meetAlong y) (ϱ • 1))).prod (x.joinAlong y ι) :=
    shear_add_eq_meet_prod_join bounded
  have fixed : (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod p q) _ (ModP.CenteredFamily.isBalanced_shear ι)) = p.prod q := leAlong_iff_comap_shear_prod_eq.1 le
  calc ⟪p, x⟫ + ⟪q, y⟫ = ⟪p.prod q, (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x y) _ (ModP.CenteredFamily.isBalanced_shear ι))⟫ := by rw [← fixed, inner_comap, inner_prod]
    _ ≤ ⟪p, x.meetAlong y⟫ + ⟪q, x.joinAlong y ι⟫ :=
        inner_prod_le_of_add_smul_one_eq (c' := 0) (by simpa using split)
    _ ≤ _ := by grw [inner_le_inner_of_le self (joinAlong_leAlong left right)]
theorem IsSelfAbsorbing.exchange (le : x ≤ y) (le' : p ≤ q) (self : q ≤ q) :
    ⟪p, y⟫ + ⟪q, x⟫ ≤ ⟪p, x⟫ + ⟪q, y⟫ := by
  grw [inner_add_inner_le_inner_meet_add le_self le le' self,
    inner_le_inner_of_le le' meet_le_right]
omit hx in
theorem IsSelfAbsorbing.eq_of_le_of_inner_one_le (le : x ≤ y) (mass : ⟪y, 1⟫ ≤ ⟪x, 1⟫) :
    x = y := by
  obtain ⟨ϱ, bounded⟩ := hy.exists_le
  have rigid := bounded.dist_sq_le le
  grw [mass] at rigid
  simpa using rigid
theorem le_of_inner_le (left : x ≤ v) (right : y ≤ v) (le : ⟪x, v⟫ ≤ ⟪x, y⟫) : x ≤ y := by
  have full : ⟪x, x⟫ ≤ ⟪x, x.meetAlong y⟫ := by
    linarith [inner_add_inner_le_inner_meet_add left right le_self hx.le_self]
  exact leAlong_of_meetAlong_eq (eq_of_inner_self_le (inner_le_inner meet_le_left) full)
end ModP.CenteredFamily
end
end

-- New.ModP.NearlyUniform.Extension
section
open Function Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace
namespace ModP.CenteredFamily
variable {X : Type*} [CatZeroCone X] [EntropyCone X] {Γ Δ Θ α : Type}
  [Finite Γ] [AddCommGroup Γ] [Finite Δ] [Finite Θ] [Nonempty Θ]
  {x m v : CenteredFamily X Γ} {y : CenteredFamily X Θ} {ψ ψ' : Θ → Γ} {B : SampleSpace → Γ}
  {T : SampleSpace → Θ} {Z : SampleSpace → α}
variable (v ψ) in
noncomputable abbrev restrictLoss : ℝ := √(‖v‖ ^ 2 - ‖v.restrict ψ‖ ^ 2)
variable (v) in
theorem LeAlong.inner_le_inner_restrict (le : LeAlong ψ m y) :
    ⟪v, m⟫ ≤ ⟪v.restrict ψ, y⟫ + v.restrictLoss ψ * ‖m‖ := by
  set e := v.restrict ψ
  have quadratic (t : ℝ≥0) :
      2 * (t * (⟪v, m⟫ - ⟪e, y⟫)) ≤ (t * ‖m‖) ^ 2 + v.restrictLoss ψ ^ 2 := by
    have ball : dist e (t • y) ^ 2 ≤ dist v (t • m) ^ 2 + ‖t • y‖ ^ 2 := by
      grw [(le.smul t).dist_joinAlong_sq_le, dist_comm 0, norm_def]
    rw [dist_sq_eq, dist_sq_eq, CatZeroCone.inner_smul_right, CatZeroCone.inner_smul_right,
      CatZeroCone.norm_smul t m] at ball
    grw [Real.sq_sqrt', ← le_max_left]
    linarith
  linarith [Real.le_mul_of_forall_two_mul_le_sq_add_sq (CatZeroCone.norm_nonneg _)
    (Real.sqrt_nonneg _) quadratic]
theorem restrict_apply (joint : Uniform (pair B T)) :
    x.restrict ψ T = condProj (ψ ∘ T) ((ConeAdd.coneAdd (x B) (x (B + ψ ∘ T)))) := by
  have first : DependsOnVar (x B) (pair (ψ ∘ T) B) := (x.dependsOnVar joint.fst).pair_right _
  have second : DependsOnVar (x (B + ψ ∘ T)) (pair (ψ ∘ T) B) :=
    (x.dependsOnVar (joint.shear ψ).fst).mono fun _ _ => congrArg fun q : Γ × Γ => q.2 + q.1
  calc x.restrict ψ T = condProj T (((ConeAdd.coneAdd (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x 0) _ (ModP.CenteredFamily.isBalanced_shear ψ)) (x.prod 0))) (pair B T)) :=
        map_apply _ _ isBalanced_snd joint
    _ = condProj T ((ConeAdd.coneAdd (x B) (x (B + ψ ∘ T)))) := by
        simp [prod_pair joint, shear_pair joint, coneAdd_comm]
    _ = _ :=
        condProj_eq_of_independent joint.independent (.comp_left .rfl ψ) (first.coneAdd second)
theorem restrict_apply_eq [Nonempty Δ] {φ : Δ → Γ} {T'} (hT : Uniform T) (hT' : Uniform T')
    (eq : ψ ∘ T = φ ∘ T') : x.restrict ψ T = x.restrict φ T' := by
  obtain ⟨B, hB, fresh⟩ :=
    (hT.dependsOnFinite.prodMk hT'.dependsOnFinite).exists_uniform_independent Γ
  rw [restrict_apply (fresh.of_pair_left.uniform_pair hB hT),
    restrict_apply (fresh.of_pair_right.uniform_pair hB hT'), eq]
theorem restrict_comap [AddCommGroup Δ] (x : CenteredFamily X Δ) (f : Γ →+ Δ) (hf : IsBalanced f) :
    (x.comap f hf).restrict ψ = x.restrict (f ∘ ψ) := by
  refine .trans ?_ (map_comp_comap isBalanced_snd (hf.prodMap isBalanced_id))
  simp only [joinAlong, prod, comap_add, comap_comap, comap_zero, comp_def, map_add]
  rfl
@[simp] theorem restrict_zero : x.restrict (0 : Θ → Γ) = 0 := by
  simpa using (LeAlong.zero (x := x) (y := 0)).dist_joinAlong_le x
theorem LeAlong.dist_restrict_restrict_le (le : LeAlong (ψ - ψ') x y) :
    dist (x.restrict ψ) (x.restrict ψ') ≤ 2 * ‖y‖ := by
  have same : x.joinAlong y ψ' = x.joinAlong y ψ := by
    rw [joinAlong, joinAlong, le.shear_eq]
  have near (φ) : dist (x.restrict φ) (x.joinAlong y φ) ≤ ‖y‖ := calc
    _ ≤ dist (x.prod 0) (x.prod y) := by
        grw [restrict, joinAlong, joinAlong, dist_map_le, dist_coneAdd_right_le, dist_comap]
    _ = ‖y‖ := by simp [CenteredFamily.prod, dist_self_coneAdd]
  grw [dist_triangle_right _ _ (x.joinAlong y ψ'), near, same, near, two_mul]
theorem neg_le_inner_restrict (hT : Uniform T) :
    -⟪x, 1⟫ ≤ ⟪x.restrict ψ T, oppositeInfo X Z⟫ := by
  set e := x.restrict ψ
  have forgets : e = ((ConeAdd.coneAdd (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x 0) _ (ModP.CenteredFamily.isBalanced_shear ψ)) (x.comap _ isBalanced_fst))).map _ isBalanced_snd := by
    simp [e, joinAlong, prod]
  have mass := calc ⟪e, 1⟫
    _ ≤ ⟪(ModP.CenteredFamily.comap (ModP.CenteredFamily.prod x 0) _ (ModP.CenteredFamily.isBalanced_shear ψ)), 1⟫ := forgets ▸ inner_map_add_comap_one_le Prod.swap_bijective ..
    _ = ⟪x, 1⟫ := by simp
  calc -⟪x, 1⟫ ≤ -⟪e T, info X T⟫ := by grw [e.inner_apply_info hT, mass]
    _ ≤ _ := (e.dependsOnVar hT).neg_inner_info_le Z hT.dependsOnFinite
variable (joint : Uniform (pair B T))
include joint
theorem norm_condProj_le_restrictLoss : ‖condProj (B + ψ ∘ T) (v B)‖ ≤ v.restrictLoss ψ := by
  set S := B + ψ ∘ T
  set p := condProj S (v B)
  have sheared : Uniform (pair S T) := joint.shear ψ
  have zero : condProj (ψ ∘ T) ((ConeAdd.coneAdd p (v S))) = 0 := (sheared.independent.comp id ψ).condProj_eq_zero
    ((dependsOnVar_condProj S (v B)).coneAdd (v.dependsOnVar sheared.fst))
  have far : ‖v.restrict ψ‖ ≤ dist (v B) p := by
    grw [← norm_apply _ T, restrict_apply joint, norm_def, ← zero,
      dist_condProj_condProj_le, dist_coneAdd_right_le]
  have pythagoras : dist (v B) p ^ 2 + ‖p‖ ^ 2 ≤ ‖v B‖ ^ 2 :=
    (DependsOnVar.zero S).dist_condProj_sq_add_le _
  refine Real.le_sqrt_of_sq_le ?_
  grw [le_sub_iff_add_le', far, pythagoras, norm_apply]
  exact CatZeroCone.norm_nonneg _
theorem LeAlong.dist_condProj_coneAdd_le [m.IsSelfAbsorbing] (le : LeAlong id m v) :
    let S := B + ψ ∘ T
    let s := m S
    let e := m.restrict ψ T
    let ε := v.restrictLoss ψ
    let δ := √(ε * (ε + 2 * ‖v‖))
    dist (condProj S ((ConeAdd.coneAdd (v B) e))) s ≤ δ ∧ dist (condProj T ((ConeAdd.coneAdd (v B) s))) e ≤ δ := by
  intro S s e ε δ
  have near : dist ((ConeAdd.coneAdd (v B) e)) (v B) ≤ ‖s‖ := by
    grw [dist_comm, dist_self_coneAdd, norm_apply, norm_apply, norm_restrict_le]
  have absorbs : LeAlong (fun t => t.1 + ψ t.2) m (v.prod (m.restrict ψ)) :=
    le.prod_right leAlong_joinAlong_left
  have hs : IsBalanced fun t : Γ × Θ => t.1 + ψ t.2 := isBalanced_fst.comp (isBalanced_shear ψ)
  have full := calc ‖s‖ ^ 2
    _ = ⟪m, m⟫ := by rw [norm_apply, inner_self]
    _ ≤ ⟪m.comap _ hs, v.prod (m.restrict ψ)⟫ :=
        absorbs.inner_le_inner_comap IsSelfAbsorbing.le_self hs
    _ = ⟪(ConeAdd.coneAdd (v B) e), s⟫ := by
        rw [← inner_apply _ _ (pair B T), comap_apply _ _ _ joint, prod_pair joint, inner_comm]
        rfl
  have faint : ‖condProj S (v B)‖ ≤ ε := norm_condProj_le_restrictLoss joint
  have on_S : DependsOnVar s S := m.dependsOnVar (joint.shear ψ).fst
  have s_le : ε * ‖s‖ ≤ ε * ‖v‖ := by
    gcongr
    simpa [s] using le.norm_le
  constructor <;> refine Real.le_sqrt_of_sq_le ?_
  ·
    set y := condProj S ((ConeAdd.coneAdd (v B) e))
    have paired : ‖s‖ ^ 2 ≤ ⟪y, s⟫ := full.trans (on_S.inner_le_inner_condProj _)
    have short := calc ‖y‖
      _ ≤ dist y (condProj S (v B)) + ‖condProj S (v B)‖ := dist_triangle ..
      _ ≤ ‖s‖ + ε := by grw [dist_condProj_condProj_le, near, faint]
    linarith [dist_sq_eq y s, pow_le_pow_left₀ (CatZeroCone.norm_nonneg y) short 2]
  ·
    have drop : condProj T ((ConeAdd.coneAdd (v B) e)) = e := joint.independent.condProj_coneAdd_eq_right
      (v.dependsOnVar joint.fst) (dependsOnVar _ joint.snd)
    have obtuse : ⟪v B, s⟫ ≤ ε * ‖s‖ := by
      grw [on_S.inner_le_inner_condProj, inner_le_norm_mul_norm, faint]
      exact CatZeroCone.norm_nonneg _
    calc dist (condProj T ((ConeAdd.coneAdd (v B) s))) e ^ 2
      _ ≤ dist ((ConeAdd.coneAdd (v B) e)) ((ConeAdd.coneAdd (v B) s)) ^ 2 := by
          gcongr
          simpa [drop, dist_comm] using dist_condProj_condProj_le T ((ConeAdd.coneAdd (v B) e)) ((ConeAdd.coneAdd (v B) s))
      _ ≤ ‖s‖ ^ 2 + ‖s‖ ^ 2 - 2 * (‖s‖ ^ 2 - ε * ‖s‖) := by
          grw [dist_coneAdd_sq_le, near, inner_comm s, inner_comm s, ← full, obtuse]
      _ ≤ ε * (ε + 2 * ‖v‖) := by linarith [mul_self_nonneg ε]
end ModP.CenteredFamily
end

-- New.ModP.NearlyUniform.Defs
section
open Function Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace
namespace ModP.CenteredFamily
variable {X : Type*} [CatZeroCone X] [EntropyCone X] {Γ Δ Θ Θ' : Type}
  [Finite Γ] [AddCommGroup Γ] [Finite Δ] [AddCommGroup Δ]
  [Finite Θ] [Nonempty Θ] [Finite Θ'] [Nonempty Θ'] {x v : CenteredFamily X Γ}
      {x' : CenteredFamily X Δ}
  {ψ ψ' : Θ → Γ} {y z : CenteredFamily X Θ} {δ δ' η : ℝ}
variable (v ψ δ) in
def NearlyUniform : Prop := ∀ ⦃z⦄, LeAlong ψ v z → ‖v‖ ^ 2 ≤ ‖z‖ ^ 2 + δ
theorem nearlyUniform_restrictLoss :
    v.NearlyUniform ψ (2 * (v.restrictLoss ψ * ‖v‖)) := fun z absorbs => by
  have absorption : ‖v‖ ^ 2 ≤ ⟪v.restrict ψ, z⟫ + v.restrictLoss ψ * ‖v‖ :=
    (inner_self v).ge.trans (absorbs.inner_le_inner_restrict v)
  have expansion : 2 * ⟪v.restrict ψ, z⟫ ≤ ‖v‖ ^ 2 + ‖z‖ ^ 2 := by
    grw [two_mul_inner_le, pow_le_pow_left₀ (CatZeroCone.norm_nonneg _) norm_restrict_le]
  linarith
namespace NearlyUniform
theorem of_comp {π : Θ' → Θ} (h : v.NearlyUniform (ψ ∘ π) δ) (hπ : IsBalanced π) :
    v.NearlyUniform ψ δ := fun _ le => by simpa using h (le.comap_right hπ)
variable (h : v.NearlyUniform ψ δ)
include h
theorem mono (le : δ ≤ δ') : v.NearlyUniform ψ δ' := fun _ hz => by grw [h hz, le]
variable [v.IsSelfAbsorbing]
theorem norm_sq_le_of_dist_le (absorbs : LeAlong ψ v z) (near : dist z y ≤ η) :
    ‖v‖ ^ 2 ≤ ‖y‖ ^ 2 + (δ + 2 * η * ‖v‖) := by
  obtain ⟨u, hu, le_z, le_v⟩ : ∃ u, LeAlong ψ v u ∧ ‖u‖ ≤ ‖z‖ ∧ ‖u‖ ≤ ‖v‖ :=
    (le_total ‖z‖ ‖v‖).elim (⟨z, absorbs, le_rfl, ·⟩) fun le =>
      ⟨_, leAlong_joinAlong_left, norm_restrict_le.trans le, norm_restrict_le⟩
  have le_y : ‖u‖ ≤ η + ‖y‖ := by grw [le_z, ← near, norm_def, norm_def, dist_triangle z y]
  nlinarith [h hu, CatZeroCone.norm_nonneg u, dist_nonneg.trans near, sq_nonneg (‖u‖ - ‖y‖)]
theorem norm_sq_le_of_leAlong (absorbs : LeAlong ψ x y) (near : dist v x ≤ η) :
    ‖v‖ ^ 2 ≤ ‖y‖ ^ 2 + (δ + 2 * η * ‖v‖) :=
  h.norm_sq_le_of_dist_le leAlong_joinAlong_left ((absorbs.dist_joinAlong_le v).trans near)
theorem of_leAlong_sub (absorbs : LeAlong (ψ - ψ') v z) (le : ‖z‖ ≤ η) :
    v.NearlyUniform ψ' (δ + 2 * η * ‖v‖) := fun y hy =>
  have sum : LeAlong ψ v ((ConeAdd.coneAdd z y)) := by simpa using absorbs.add_coneAdd hy
  h.norm_sq_le_of_dist_le sum (by rwa [dist_coneAdd_self])
variable {κ : Θ' → Γ} {y : CenteredFamily X (Θ × Θ')}
theorem norm_sq_le_dist_sq (absorbs : LeAlong (fun q => ψ q.1 + κ q.2) v y)
    (w : CenteredFamily X Θ') :
    ‖v‖ ^ 2 ≤ dist y (prod 0 w) ^ 2 + δ := by
  let f : CenteredFamily X (Θ × Θ') := prod 0 (v.restrict κ)
  have noise : LeAlong (κ ∘ Prod.snd) v f := leAlong_joinAlong_left.prod_snd
  have both : LeAlong (ψ ∘ Prod.fst) v ((ConeAdd.coneAdd y f)) := (absorbs.add_coneAdd noise.neg).congr (by simp)
  let z := ((ConeAdd.coneAdd y f)).map _ isBalanced_fst
  have short := calc ‖z‖
    _ = dist z (((ConeAdd.coneAdd (prod 0 w) f)).map _ isBalanced_fst) := by
        rw [prod_add_prod, map_fst_prod, coneAdd_zero, norm_def]
    _ ≤ dist y (prod 0 w) := by grw [dist_map_le, dist_coneAdd_right_le]
  calc ‖v‖ ^ 2 ≤ ‖z‖ ^ 2 + δ := h both.map_right
    _ ≤ _ := by grw [pow_le_pow_left₀ (CatZeroCone.norm_nonneg z) short]
theorem add (κ : Θ' → Γ) :
    v.NearlyUniform (fun q : Θ × Θ' => ψ q.1 + κ q.2) δ := fun _ absorbs => by
  simpa [prod, norm_def] using h.norm_sq_le_dist_sq absorbs 0
theorem norm_sq_add_le {φ : Θ' → Δ} (h' : x'.NearlyUniform φ δ')
    (first : LeAlong (φ ∘ Prod.snd) x' y) (second : LeAlong (fun q => ψ q.1 + κ q.2) v y) :
    ‖x'‖ ^ 2 + ‖v‖ ^ 2 ≤ ‖y‖ ^ 2 + (δ' + δ) := by
  let w := y.map _ isBalanced_snd
  have pythagoras : dist y (prod 0 w) ^ 2 + ‖w‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    simpa [prod, norm_def] using! (isConeEmbedding_comap _ isBalanced_snd).dist_sq_add_le y 0
  linarith [h' (z := w) first.map_right, h.norm_sq_le_dist_sq second w]
end NearlyUniform
end ModP.CenteredFamily
end

-- New.Model.Gaussian.Rank.Defs
section
open Matrix Filter Discrete Discrete.PartitionProfile Real
open scoped NNReal
noncomputable section
namespace Gaussian
structure GaussianRank (O : Type) [CommRing O] extends SylvesterRank O Label where
  convexOn_prod : ∀ {κ ι} [Fintype κ] [Fintype ι] (g : κ → LocalPerm) (g' : ι → LocalPerm) m,
    ConvexOn ℝ .univ fun z : _ × _ => rank (frames g z.1) (frames g' z.2) m
  rank_frame_one : ∀ g b a, rank (fun _ : Unit => frame g b) (fun _ : Unit => frame g a) 1 =
    laplace (a.1 - b.1, a.2 + b.2)
  rank_localPerm_smul : ∀ {κ ι} [Fintype κ] [Fintype ι] (g : LocalPerm) (b : κ → Label)
    (a : ι → Label) m, rank (g • b) (g • a) m = rank b a m
theorem GaussianRank.ext {O : Type} [CommRing O] {x y : GaussianRank O}
    (hp0 : x.toSylvesterRank = y.toSylvesterRank) : x = y := by
  cases x
  cases y
  cases hp0
  rfl
namespace GaussianRank
open Symmetry (rotation)
variable {O : Type} [CommRing O] (N : GaussianRank O)
def rotate (c : UnitPair) : GaussianRank O where
  rank b a := N.rank (rotation c • b) (rotation c • a)
  rank_mul_mul_le m _ _ hp hq := N.rank_mul_mul_le m
    (hp · · · |>.imp_left (congrArg (rotation c • ·)))
    (hq · · · |>.imp_left (congrArg (rotation c • ·)))
  rank_sum_le _ _ := N.rank_sum_le _ _
  sum_le_rank _ _ := N.sum_le_rank _ _
  convexOn_prod g g' m := by
    choose k hk using exists_map_rotate_frame
    let T := (rotateCoeffs c).prodMap (.id (M := ℝ))
    simpa only [Pi.smul_def, frames, hk] using!
      (N.convexOn_prod (k ∘ g) (k ∘ g') m).comp_linearMap (.prodMap (T.compLeft _) (T.compLeft _))
  rank_frame_one g b a := by
    obtain ⟨k, hk⟩ := exists_map_rotate_frame g
    simp [Pi.smul_def, hk, N.rank_frame_one, laplace, ← map_sub, siteVariance_rotateCoeffs]
  rank_localPerm_smul g b a m := by
    obtain ⟨k, hk⟩ := exists_smul_rotate g
    have moved (p : Label) : k • rotation c • p = rotation c • g • p := Prod.ext (hk ..) rfl
    simpa only [Pi.smul_def, moved] using
      N.rank_localPerm_smul k (rotation c • b) (rotation c • a) m
theorem rotate_comm (c d) : (N.rotate c).rotate d = (N.rotate d).rotate c := by
  apply GaussianRank.ext
  have eqRank : ∀ {B C : SylvesterRank O Label}, @B.rank = @C.rank → B = C := by
    intro B C heq
    cases B
    cases C
    cases heq
    rfl
  apply eqRank
  funext _ _ _ _ b a m
  obtain ⟨k, exchanged⟩ := exists_smul_rotate_rotate d c (Sum.elim b a · |>.1)
  have rows : k • rotation d • rotation c • b = rotation c • rotation d • b :=
    funext fun j => Prod.ext (exchanged (.inl j)) rfl
  have columns : k • rotation d • rotation c • a = rotation c • rotation d • a :=
    funext fun i => Prod.ext (exchanged (.inr i)) rfl
  simp only [rotate]
  rw [← rows, ← columns, N.rank_localPerm_smul]
variable {κ ι ι' : Type} [Fintype κ] [Fintype ι] [Fintype ι']
def dilationSlope (t : ℝ≥0) : ValuedModule.LogVolume O Label where
  vol ρ _ _ _ v p := (N.rank 0 (t • p) v - Fintype.card ρ) / t
  mul_mul_le l v θ p p' le card _ _ := (by
    have rank_le : N.rank 0 (t • p') (l * v * θ) ≤ N.rank 0 (t • p) v :=
      N.rank_mul_mul_le v .const fun k k' ne =>
        (le k k' ne).imp (congrArg (_ • ·)) (mul_le_mul_of_nonneg_left · t.2)
    exact div_le_div_of_nonneg_right (by grw [rank_le, card]) t.2); add_le {_ _ _ _ _ _ _ _ v} u v' p p' _ _ := by
    have le_rank : N.rank 0 (t • p) v + N.rank 0 (t • p') v' ≤
        N.rank 0 (t • Sum.elim p p') (fromBlocks v u 0 v') := by
      convert N.le_rank_triangular (u := u) .. <;> simp [funext_iff]
    simp only [← add_div, ← add_sub_add_comm]
    exact div_le_div_of_nonneg_right (by grw [le_rank, Fintype.card_sum, Nat.cast_add]) t.2
  fromBlocks_eq p p' := by
    simp only [← add_div, ← add_sub_add_comm, ← N.rank_fromBlocks_zero_zero]
    congr! <;> simp [funext_iff]
theorem convexOn (b : κ → Label) (g : ι → LocalPerm) (m : Matrix κ ι O) :
    ConvexOn ℝ .univ fun a => N.rank b (frames g a) m := by
  obtain ⟨g', b, rfl⟩ := exists_frames b
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a c ha hc sum
  have middle : a • (b, x) + c • (b, y) = (b, a • x + c • y) := by
    apply Prod.ext
    · change a • b + c • b = b
      simpa only [sum, one_smul] using (add_smul a c b).symm
    · rfl
  have h := (N.convexOn_prod g' g m).2 (Set.mem_univ (b, x)) (Set.mem_univ (b, y)) ha hc sum
  rw [middle] at h
  exact h
theorem rank_smul_le {θ : ℝ≥0} (le_one : θ ≤ 1) (b : κ → Label) (a : ι → Label)
    (a' : ι' → Label) (m) : N.rank b (Sum.elim a (θ • a')) m ≤
      (1 - θ) * N.rank b (Sum.elim a 0) m + θ * N.rank b (Sum.elim a a') m := by
  obtain ⟨g, z, rfl⟩ := exists_frames a
  obtain ⟨g', z', rfl⟩ := exists_frames a'
  have labels (w) : Sum.elim (frames g z) (frames g' w) = frames (Sum.elim g g') (Sum.elim z w) :=
    by simp [funext_iff]
  have mean : Sum.elim z (θ • z') = (1 - θ : ℝ) • Sum.elim z 0 + (θ : ℝ) • Sum.elim z z' := by
    simp [funext_iff, NNReal.smul_def]
    intro i
    simpa only [sub_add_cancel, one_smul] using
      (add_smul (1 - (θ : ℝ)) (θ : ℝ) (z i))
  have origin : 0 = frames g' 0 := by simp
  rw [← frames_smul, origin, labels, labels, labels, mean]
  exact (N.convexOn b _ m).2 trivial trivial (sub_nonneg.2 le_one) θ.2 (sub_add_cancel ..)
theorem rank_one [DecidableEq ι] (g : ι → LocalPerm) (β α) :
    N.rank (frames g β) (frames g α) (1 : Matrix ι ι O) =
      ∑ i, laplace ((α i).1 - (β i).1, (α i).2 + (β i).2) :=
  (N.toSylvesterRank.rank_one ..).trans (Finset.sum_congr rfl fun _ _ => N.rank_frame_one ..)
theorem rank_const_le (g b q) (m : Matrix κ ι O) : N.rank (frame g ∘ b) (fun _ => frame g q) m ≤
    ∑ k, laplace (q.1 - (b k).1, q.2 + (b k).2) := by
  classical
  simpa [← N.rank_one (fun _ => g) b fun _ => q] using!
    N.rank_mul_right_le (frame g ∘ b) (fun _ => frame g q) _ 1 m .const
end GaussianRank
end Gaussian
end
end
