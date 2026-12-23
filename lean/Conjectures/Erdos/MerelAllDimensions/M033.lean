import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.CatZero.Basic
section
abbrev sourceTypeUp0096.{u} {α : Sort u} (_ : α) : Sort u := α
open Set Filter Topology NNReal RealInnerProductSpace
theorem Real.le_mul_of_forall_two_mul_le_sq_add_sq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (le : ∀ t : ℝ≥0, 2 * (t * c) ≤ (t * a) ^ 2 + b ^ 2) : c ≤ a * b := by
  refine le_mul_of_forall_lt₀ fun a' ha' b' hb' => ?_
  obtain ⟨_, _⟩ : 0 < a' ∧ 0 < b' := ⟨ha.trans_lt ha', hb.trans_lt hb'⟩
  have optimal : 2 * (b' / a' * c) ≤ (b' / a' * a') ^ 2 + b' ^ 2 := calc
    _ ≤ (b' / a' * a) ^ 2 + b ^ 2 := le ⟨b' / a', by positivity⟩
    _ ≤ _ := by gcongr
  field_simp at optimal
  linarith
theorem Real.nonpos_of_forall_two_mul_le_sq_mul {c μ : ℝ}
    (le : ∀ t : ℝ≥0, 2 * (t * c) ≤ t ^ 2 * μ) : c ≤ 0 := by
  by_contra! pos
  obtain ⟨t, t_pos, small : μ * t < c⟩ := exists_pos_mul_lt pos μ
  have quadratic : 2 * (t * c) ≤ t ^ 2 * μ := le ⟨t, t_pos.le⟩
  nlinarith [mul_pos t_pos pos]
class ConeAdd (X : Type*) where
  coneAdd : X → X → X

class CatZeroCone (X : Type*) extends
    MetricSpace X, CompleteSpace X, Zero X, SMul ℝ≥0 X, Inner ℝ X, ConeAdd X where
  inner_eq : ∀ x y : X, ⟪x, y⟫ = (dist x 0 ^ 2 + dist y 0 ^ 2 - dist x y ^ 2) / 2
  inner_smul_left : ∀ (a : ℝ≥0) (x y : X), ⟪a • x, y⟫ = a * ⟪x, y⟫
  inner_add_inner_le : ∀ z x y : X, ⟪z, x⟫ + ⟪z, y⟫ ≤ ⟪z, (ConeAdd.coneAdd x y)⟫
  inner_coneAdd_self_le : ∀ x y : X, ⟪(ConeAdd.coneAdd x y), (ConeAdd.coneAdd x y)⟫ ≤ ⟪x, x⟫ + ⟪y, y⟫ + 2 * ⟪x, y⟫
instance (priority := 100) srcUp00961 : sourceTypeUp0096 (@CatZeroCone.toMetricSpace) := @CatZeroCone.toMetricSpace
instance (priority := 100) srcUp00962 : sourceTypeUp0096 (@CatZeroCone.toCompleteSpace) := @CatZeroCone.toCompleteSpace
instance (priority := 100) srcUp00963 : sourceTypeUp0096 (@CatZeroCone.toInner) := @CatZeroCone.toInner
section
namespace CatZeroCone
end CatZeroCone
open CatZeroCone
variable {X : Type*} [CatZeroCone X]
instance (priority := 100) CatZeroCone.toNorm : Norm X := ⟨fun x => dist x 0⟩
theorem CatZeroCone.norm_def (x : X) : ‖x‖ = dist x 0 := rfl
theorem CatZeroCone.norm_nonneg (x : X) : 0 ≤ ‖x‖ := dist_nonneg
@[simp] theorem CatZeroCone.norm_zero : ‖(0 : X)‖ = 0 := dist_self _
@[simp] theorem CatZeroCone.norm_eq_zero {x : X} : ‖x‖ = 0 ↔ x = 0 := dist_eq_zero
theorem CatZeroCone.inner_def (x y : X) : ⟪x, y⟫ = (‖x‖ ^ 2 + ‖y‖ ^ 2 - dist x y ^ 2) / 2 := inner_eq x y
theorem CatZeroCone.inner_comm (x y : X) : ⟪x, y⟫ = ⟪y, x⟫ := by
  simp only [inner_def, dist_comm, add_comm]
@[simp] theorem CatZeroCone.inner_zero_left (x : X) : ⟪(0 : X), x⟫ = 0 := by
  simp [inner_def, norm_def, dist_comm]
@[simp] theorem CatZeroCone.inner_zero_right (x : X) : ⟪x, (0 : X)⟫ = 0 := by
  rw [inner_comm, inner_zero_left]
theorem CatZeroCone.inner_self (x : X) : ⟪x, x⟫ = ‖x‖ ^ 2 := by
  simp [inner_def]
theorem CatZeroCone.dist_sq_eq (x y : X) : dist x y ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ := by
  rw [inner_def]
  ring
theorem CatZeroCone.two_mul_inner_le (x y : X) : 2 * ⟪x, y⟫ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  linarith [dist_sq_eq x y, sq_nonneg (dist x y)]
theorem CatZeroCone.eq_of_norm_sq_add_norm_sq_le_two_mul_inner {x y : X} (h : ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ 2 * ⟪x, y⟫) :
    x = y := by
  have dist_sq_nonpos : dist x y ^ 2 ≤ 0 := by linarith [dist_sq_eq x y]
  simpa using dist_sq_nonpos
theorem CatZeroCone.eq_of_inner_self_le {x y : X} (hx : ⟪x, x⟫ ≤ ⟪x, y⟫) (hy : ⟪y, y⟫ ≤ ⟪y, x⟫) : x = y :=
  eq_of_norm_sq_add_norm_sq_le_two_mul_inner <| by
    linarith [inner_self x, inner_self y, inner_comm x y]
theorem CatZeroCone.eq_of_norm_le_of_sq_le_inner {x y : X} {c : ℝ} (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c)
    (full : c ^ 2 ≤ ⟪x, y⟫) : x = y :=
  eq_of_norm_sq_add_norm_sq_le_two_mul_inner <| by
    linarith [pow_le_pow_left₀ (norm_nonneg x) hx 2, pow_le_pow_left₀ (norm_nonneg y) hy 2]
theorem CatZeroCone.ext_inner_right {x y : X} (h : ∀ z, ⟪x, z⟫ = ⟪y, z⟫) : x = y :=
  eq_of_inner_self_le (by rw [h, inner_comm]) (by rw [← h, inner_comm])
instance (priority := 100) : MulActionWithZero ℝ≥0 X where
  one_smul _ := ext_inner_right (by simp [CatZeroCone.inner_smul_left])
  mul_smul _ _ _ := ext_inner_right (by simp [CatZeroCone.inner_smul_left, mul_assoc])
  zero_smul _ := ext_inner_right (by simp [CatZeroCone.inner_smul_left])
  smul_zero _ := ext_inner_right (by simp [CatZeroCone.inner_smul_left])
theorem CatZeroCone.inner_smul_right (a : ℝ≥0) (x y : X) : ⟪x, a • y⟫ = a * ⟪x, y⟫ := by
  rw [inner_comm, inner_smul_left, inner_comm]
theorem CatZeroCone.inner_smul_smul (a b : ℝ≥0) (x y : X) : ⟪a • x, b • y⟫ = a * b * ⟪x, y⟫ := by
  rw [inner_smul_left, inner_smul_right, mul_assoc]
theorem CatZeroCone.dist_smul_smul (a : ℝ≥0) (x y : X) : dist (a • x) (a • y) = a * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow]
  simp only [dist_sq_eq, ← inner_self, inner_smul_smul]
  ring
theorem CatZeroCone.lipschitzWith_smul (a : ℝ≥0) : LipschitzWith a (a • · : X → X) :=
  .of_dist_le_mul fun x y => (dist_smul_smul a x y).le
theorem CatZeroCone.norm_smul (a : ℝ≥0) (x : X) : ‖a • x‖ = a * ‖x‖ := by
  simpa only [norm_def, smul_zero] using dist_smul_smul a x 0
instance : IsBoundedSMul ℝ≥0 X where
  dist_smul_pair' a x y := by simp [dist_smul_smul, NNReal.dist_eq]
  dist_pair_smul' a b x := le_of_eq <| by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq_eq, inner_smul_smul, inner_self, CatZeroCone.norm_smul,
      CatZeroCone.norm_smul, mul_pow (dist a b), NNReal.dist_eq, sq_abs, norm_def]
    ring
theorem Continuous.coneNorm {α : Type*} [TopologicalSpace α] {u : α → X}
    (hu : Continuous u) : Continuous fun a => ‖u a‖ :=
  hu.dist continuous_const
theorem Continuous.coneInner {α : Type*} [TopologicalSpace α] {u v : α → X}
    (hu : Continuous u) (hv : Continuous v) : Continuous fun a => ⟪u a, v a⟫ := by
  simp only [inner_def]
  exact (((hu.coneNorm.pow 2).add (hv.coneNorm.pow 2)).sub ((hu.dist hv).pow 2)).div_const 2
theorem Filter.Tendsto.coneInner {α : Type*} {l : Filter α} {u v : α → X} {x y : X}
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y)) :
    Tendsto (fun i => ⟪u i, v i⟫) l (𝓝 ⟪x, y⟫) :=
  ((continuous_fst.coneInner continuous_snd).tendsto (x, y)).comp (hu.prodMk_nhds hv)
section Action
variable {G : Type*} [Monoid G] [MulAction G X] [SMulCommClass G ℝ≥0 X]
theorem CatZeroCone.group_smul_zero (g : G) : g • (0 : X) = 0 := by
  simpa only [zero_smul] using smul_comm g (0 : ℝ≥0) (0 : X)
theorem CatZeroCone.norm_group_smul [IsIsometricSMul G X] (g : G) (x : X) : ‖g • x‖ = ‖x‖ := by
  simpa only [norm_def, group_smul_zero] using dist_smul g x 0
theorem CatZeroCone.inner_group_smul [IsIsometricSMul G X] (g : G) (x y : X) : ⟪g • x, g • y⟫ = ⟪x, y⟫ := by
  simp only [inner_def, norm_group_smul, dist_smul]
end Action
theorem CatZeroCone.le_inner_coneAdd_coneAdd (x y x' y' : X) :
    ⟪x, x'⟫ + ⟪x, y'⟫ + (⟪y, x'⟫ + ⟪y, y'⟫) ≤ ⟪(ConeAdd.coneAdd x y), (ConeAdd.coneAdd x' y')⟫ := by
  grw [inner_add_inner_le, inner_add_inner_le, inner_comm x, inner_comm y, inner_add_inner_le,
    inner_comm]
theorem CatZeroCone.norm_coneAdd_sq (x y : X) : ‖(ConeAdd.coneAdd x y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * ⟪x, y⟫ := by
  simp only [← inner_self]
  linarith [inner_coneAdd_self_le x y, le_inner_coneAdd_coneAdd x y x y, inner_comm x y]
theorem CatZeroCone.inner_self_coneAdd (x y : X) : ⟪x, (ConeAdd.coneAdd x y)⟫ = ‖x‖ ^ 2 + ⟪x, y⟫ := by
  have at_x := inner_add_inner_le x x y
  have at_y := inner_add_inner_le y x y
  have at_sum := inner_add_inner_le ((ConeAdd.coneAdd x y)) x y
  simp only [inner_self, norm_coneAdd_sq, inner_comm ((ConeAdd.coneAdd x y)), inner_comm y x] at at_x at_y at_sum
  linarith
theorem CatZeroCone.eq_coneAdd_of_norm_sq_add_le_inner {s x y : X}
    (le : ‖s‖ ^ 2 + (‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * ⟪x, y⟫) ≤ 2 * (⟪s, x⟫ + ⟪s, y⟫)) : s = (ConeAdd.coneAdd x y) :=
  eq_of_norm_sq_add_norm_sq_le_two_mul_inner (by grw [norm_coneAdd_sq, le, inner_add_inner_le])
theorem CatZeroCone.coneAdd_comm (x y : X) : (ConeAdd.coneAdd x y) = (ConeAdd.coneAdd y x) := eq_of_norm_sq_add_norm_sq_le_two_mul_inner <| by
  grw [← le_inner_coneAdd_coneAdd, norm_coneAdd_sq, norm_coneAdd_sq, inner_self, inner_self]
  linarith
theorem CatZeroCone.norm_coneAdd_sq_eq_inner_add_inner (x y : X) :
    ‖(ConeAdd.coneAdd x y)‖ ^ 2 = ⟪(ConeAdd.coneAdd x y), x⟫ + ⟪(ConeAdd.coneAdd x y), y⟫ := by
  rw [norm_coneAdd_sq, inner_comm _ x, inner_self_coneAdd, coneAdd_comm, inner_comm ((ConeAdd.coneAdd y x)),
    inner_self_coneAdd, inner_comm y]
  ring
theorem CatZeroCone.eq_coneAdd_of_inner_eq_add {s x y : X} (at_s : ⟪s, s⟫ = ⟪s, x⟫ + ⟪s, y⟫)
    (at_x : ⟪x, s⟫ = ⟪x, x⟫ + ⟪x, y⟫) (at_y : ⟪y, s⟫ = ⟪y, x⟫ + ⟪y, y⟫) : s = (ConeAdd.coneAdd x y) := by
  refine eq_coneAdd_of_norm_sq_add_le_inner ?_
  simp only [← inner_self]
  linarith [inner_comm s x, inner_comm s y, inner_comm x y]
theorem CatZeroCone.smul_coneAdd (a : ℝ≥0) (x y : X) :
    a • ((ConeAdd.coneAdd x y)) = (ConeAdd.coneAdd (a • x) (a • y)) := eq_coneAdd_of_norm_sq_add_le_inner <| by
  simp only [norm_smul, inner_smul_smul, ← mul_add, ← norm_coneAdd_sq_eq_inner_add_inner, mul_pow,
    norm_coneAdd_sq]
  exact le_of_eq (by ring)
theorem CatZeroCone.smul_coneAdd_smul (a b : ℝ≥0) (x : X) : (ConeAdd.coneAdd (a • x) (b • x)) = (a + b) • x :=
  .symm <| eq_coneAdd_of_norm_sq_add_le_inner <| by
    simp only [norm_smul, inner_smul_smul, inner_self, NNReal.coe_add]
    exact le_of_eq (by ring)
@[simp] theorem CatZeroCone.coneAdd_zero (x : X) : (ConeAdd.coneAdd x 0) = x := by
  simpa using smul_coneAdd_smul 1 0 x
@[simp] theorem CatZeroCone.zero_coneAdd (x : X) : (ConeAdd.coneAdd 0 x) = x := by
  rw [coneAdd_comm, coneAdd_zero]
theorem CatZeroCone.dist_coneAdd_coneAdd_sq_le_add (x y x' y' : X) : dist ((ConeAdd.coneAdd x y)) ((ConeAdd.coneAdd x' y')) ^ 2 ≤
    dist x x' ^ 2 + dist y y' ^ 2 + 2 * (⟪x, y⟫ - ⟪x', y⟫ - ⟪x, y'⟫ + ⟪x', y'⟫) := by
  simp only [dist_sq_eq, norm_coneAdd_sq]
  linarith [le_inner_coneAdd_coneAdd x y x' y', inner_comm y x']
theorem CatZeroCone.dist_coneAdd_right_le (x y z : X) : dist ((ConeAdd.coneAdd x z)) ((ConeAdd.coneAdd y z)) ≤ dist x y :=
  le_of_sq_le_sq (by simpa using dist_coneAdd_coneAdd_sq_le_add x z y z) dist_nonneg
theorem CatZeroCone.dist_coneAdd_coneAdd_le (x y x' y' : X) :
    dist ((ConeAdd.coneAdd x y)) ((ConeAdd.coneAdd x' y')) ≤ dist x x' + dist y y' := by
  grw [dist_triangle _ ((ConeAdd.coneAdd x' y)), dist_coneAdd_right_le, coneAdd_comm x', coneAdd_comm x',
    dist_coneAdd_right_le]
theorem CatZeroCone.norm_coneAdd_le (x y : X) : ‖(ConeAdd.coneAdd x y)‖ ≤ ‖x‖ + ‖y‖ := by
  simpa only [norm_def, coneAdd_zero] using dist_coneAdd_coneAdd_le x y 0 0
theorem Continuous.coneAdd {α : Type*} [TopologicalSpace α] {u v : α → X}
    (hu : Continuous u) (hv : Continuous v) : Continuous fun a => (ConeAdd.coneAdd (u a) (v a)) :=
  continuous_iff_continuousAt.2 fun a => tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_coneAdd_coneAdd_le ..)
      (Continuous.tendsto' (by fun_prop) a 0 (by simp))
theorem CatZeroCone.inner_sub_sub_add_le_dist_mul_dist (x x' y y' : X) :
    ⟪x, y⟫ - ⟪x', y⟫ - ⟪x, y'⟫ + ⟪x', y'⟫ ≤ dist x x' * dist y y' := by
  refine Real.le_mul_of_forall_two_mul_le_sq_add_sq dist_nonneg dist_nonneg fun t => ?_
  have expansion := (sq_nonneg _).trans (dist_coneAdd_coneAdd_sq_le_add (t • x) y' (t • x') y)
  simp only [dist_smul_smul, inner_smul_left, dist_comm y'] at expansion
  linarith
theorem CatZeroCone.inner_sub_inner_le (x y y' : X) : ⟪x, y⟫ - ⟪x, y'⟫ ≤ ‖x‖ * dist y y' := by
  simpa [norm_def] using inner_sub_sub_add_le_dist_mul_dist x 0 y y'
theorem CatZeroCone.inner_le_inner_add_of_dist_le {x y : X} {ε : ℝ} (h : dist x y ≤ ε) (u : X) :
    ⟪y, u⟫ ≤ ⟪x, u⟫ + ε * ‖u‖ := by
  have lipschitz := inner_sub_inner_le u y x
  rw [inner_comm u, inner_comm u, dist_comm] at lipschitz
  linarith [mul_le_mul_of_nonneg_left h (norm_nonneg u)]
theorem CatZeroCone.inner_le_norm_mul_norm (x y : X) : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := by
  simpa [norm_def] using inner_sub_inner_le x y 0
theorem CatZeroCone.dist_inv_smul_sq_le {x y : X} {t : ℝ≥0} (pos : 0 < t) {ρ e : ℝ} (hy : ‖y‖ ≤ ρ)
    (hx : ‖t⁻¹ • x‖ ≤ ρ) (le : t * ρ ^ 2 - e ≤ ⟪y, x⟫) : dist y (t⁻¹ • x) ^ 2 ≤ 2 * e / t := by
  grw [dist_sq_eq, inner_smul_right, hy, hx, ← le]
  · exact le_of_eq (by push_cast; field)
  all_goals exact norm_nonneg _
theorem CatZeroCone.dist_combination_sq_le {a b : ℝ≥0} (hab : a + b = 1) (z x y : X) :
    dist z ((ConeAdd.coneAdd (a • x) (b • y))) ^ 2 ≤ a * dist z x ^ 2 + b * dist z y ^ 2 - a * b * dist x y ^ 2 := by
  have superadditive := inner_add_inner_le z (a • x) (b • y)
  simp only [dist_sq_eq, norm_coneAdd_sq, norm_smul, inner_smul_smul, inner_smul_right _ z,
    show (a : ℝ) = 1 - b from eq_sub_of_add_eq (mod_cast hab)] at superadditive ⊢
  linarith
def CatZeroCone.IsConvex (K : Set X) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ≥0, a + b = 1 → (ConeAdd.coneAdd (a • x) (b • y)) ∈ K
end
end

-- Lib.CatZero.Associativity
section
open Set Filter Topology NNReal RealInnerProductSpace
namespace CatZeroCone
variable {X Y : Type*} [CatZeroCone X] [CatZeroCone Y]
theorem dist_self_coneAdd (x y : X) : dist x ((ConeAdd.coneAdd x y)) = ‖y‖ := by
  rw [← sq_eq_sq₀ dist_nonneg (norm_nonneg y), dist_sq_eq, norm_coneAdd_sq, inner_self_coneAdd]
  ring
theorem dist_coneAdd_self (x y : X) : dist ((ConeAdd.coneAdd x y)) y = ‖x‖ := by
  rw [dist_comm, coneAdd_comm, dist_self_coneAdd]
theorem dist_coneAdd_sq_le (w x y : X) :
    dist w ((ConeAdd.coneAdd x y)) ^ 2 ≤ dist w x ^ 2 + ‖y‖ ^ 2 - 2 * (⟪y, w⟫ - ⟪y, x⟫) := by
  rw [dist_sq_eq, dist_sq_eq, norm_coneAdd_sq, inner_comm y, inner_comm y]
  linarith [inner_add_inner_le w x y]
theorem eq_coneAdd_of_dist_le {w x y : X} (dist_le : dist w x ≤ ‖y‖)
    (gain : ⟪y, x⟫ + ‖y‖ ^ 2 ≤ ⟪y, w⟫) : w = (ConeAdd.coneAdd x y) := by
  have dist_sq_nonpos : dist w ((ConeAdd.coneAdd x y)) ^ 2 ≤ 0 := by
    grw [dist_coneAdd_sq_le, dist_le, ← gain]
    exact le_of_eq (by ring)
  simpa using dist_sq_nonpos
theorem eq_coneAdd_smul_of_dist_le {w x y : X} {s : ℝ≥0} (dist_le : dist w x ≤ s * ‖y‖)
    (gain : ⟪y, x⟫ + s * ‖y‖ ^ 2 ≤ ⟪y, w⟫) : w = (ConeAdd.coneAdd x (s • y)) := by
  refine eq_coneAdd_of_dist_le (by rwa [norm_smul]) ?_
  grw [inner_smul_left, inner_smul_left, norm_smul, ← gain]
  exact le_of_eq (by ring)
theorem eq_coneAdd_sum_smul {ι : Type*} [Fintype ι] {z : ι → Y} {n : Y} {h h' m : X} {a : ι → ℝ≥0}
    (norm_eq : ‖m‖ = ‖n‖) (dist_le : dist h' h ≤ ∑ i, dist ((ConeAdd.coneAdd (z i) (a i • n))) (z i))
    (before : ⟪h, m⟫ ≤ ∑ i, ⟪z i, n⟫) (after : ∑ i, ⟪(ConeAdd.coneAdd (z i) (a i • n)), n⟫ ≤ ⟪h', m⟫) :
    h' = (ConeAdd.coneAdd h ((∑ i, a i) • m)) := by
  simp only [dist_comm _ (z _), dist_self_coneAdd, norm_smul, ← Finset.sum_mul] at dist_le
  have gain (i) : ⟪z i, n⟫ + a i * ‖n‖ ^ 2 ≤ ⟪(ConeAdd.coneAdd (z i) (a i • n)), n⟫ := by
    grw [inner_comm _ n, inner_comm _ n, ← inner_add_inner_le, inner_smul_right, inner_self]
  have total : ⟪h, m⟫ + (∑ i, a i : ℝ) * ‖n‖ ^ 2 ≤ ⟪h', m⟫ := by
    grw [before, ← after, ← gain, Finset.sum_add_distrib, Finset.sum_mul]
  exact eq_coneAdd_smul_of_dist_le (by simpa [norm_eq] using dist_le)
    (by simpa [norm_eq, inner_comm m] using total)
section Splits
variable {x y z : X}
abbrev Splits (x y z : X) : Prop := ⟪z, (ConeAdd.coneAdd x y)⟫ = ⟪z, x⟫ + ⟪z, y⟫
theorem Splits.of_le (h : ⟪z, (ConeAdd.coneAdd x y)⟫ ≤ ⟪z, x⟫ + ⟪z, y⟫) : Splits x y z :=
  h.antisymm (inner_add_inner_le z x y)
theorem splits_left (x y : X) : Splits x y x := by
  rw [Splits, inner_self_coneAdd, inner_self]
theorem Splits.symm (h : Splits x y z) : Splits y x z := by
  rwa [Splits, coneAdd_comm, add_comm]
theorem Splits.smul (h : Splits x y z) (a : ℝ≥0) : Splits x y (a • z) := by
  simp only [Splits, inner_smul_left, h, mul_add]
theorem coneAdd_smul_coneAdd_coneAdd_smul (h : Splits x y z) (s t : ℝ≥0) :
    (ConeAdd.coneAdd ((ConeAdd.coneAdd x (s • z))) ((ConeAdd.coneAdd y (t • z)))) = (ConeAdd.coneAdd (ConeAdd.coneAdd x y) ((s + t) • z)) := by
  simpa using eq_coneAdd_sum_smul (z := ![x, y]) (a := ![s, t]) rfl
    (dist_le := by simpa using dist_coneAdd_coneAdd_le ..)
    (before := by simpa [inner_comm _ z] using h.le)
    (after := by simpa [inner_comm _ z] using inner_add_inner_le ..)
theorem inner_coneAdd_smul_coneAdd_smul (h : Splits x y z) (s t : ℝ≥0) :
    ⟪(ConeAdd.coneAdd x (s • z)), (ConeAdd.coneAdd y (t • z))⟫ = ⟪x, y⟫ + t * ⟪z, x⟫ + s * ⟪z, y⟫ + s * t * ‖z‖ ^ 2 := by
  have norms : ‖(ConeAdd.coneAdd ((ConeAdd.coneAdd x (s • z))) ((ConeAdd.coneAdd y (t • z))))‖ ^ 2 = ‖(ConeAdd.coneAdd (ConeAdd.coneAdd x y) ((s + t) • z))‖ ^ 2 := by
    rw [coneAdd_smul_coneAdd_coneAdd_smul h]
  simp only [norm_coneAdd_sq, norm_smul, inner_smul_right, inner_comm _ z, h,
    NNReal.coe_add] at norms
  linarith
theorem Splits.coneAdd_assoc (h : Splits x y z) : (ConeAdd.coneAdd (ConeAdd.coneAdd x y) z) = (ConeAdd.coneAdd x ((ConeAdd.coneAdd y z))) := by
  simpa using (coneAdd_smul_coneAdd_coneAdd_smul h 0 1).symm
theorem Splits.coneAdd_right_comm (h : Splits x y z) : (ConeAdd.coneAdd (ConeAdd.coneAdd x y) z) = (ConeAdd.coneAdd (ConeAdd.coneAdd x z) y) := by
  rw [coneAdd_comm x y, h.symm.coneAdd_assoc, coneAdd_comm]
theorem Splits.rotate (h : Splits x y z) : Splits y z x := by
  simpa [inner_comm z] using inner_coneAdd_smul_coneAdd_smul h 0 1
theorem Splits.smul_pair (h : Splits x y z) (a b : ℝ≥0) : Splits (a • x) (b • y) z :=
  ((h.rotate.smul a).rotate.smul b).rotate
theorem Splits.dist_coneAdd_coneAdd (h : Splits x y z) : dist ((ConeAdd.coneAdd x z)) ((ConeAdd.coneAdd y z)) = dist x y := by
  have product : ⟪(ConeAdd.coneAdd x z), (ConeAdd.coneAdd y z)⟫ = ⟪x, y⟫ + ⟪x, z⟫ + ⟪y, z⟫ + ‖z‖ ^ 2 := by
    simpa [inner_comm z] using inner_coneAdd_smul_coneAdd_smul h 1 1
  simp only [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, norm_coneAdd_sq, product]
  ring
end Splits
theorem coneAdd_smul_coneAdd_smul (x v : X) (s t : ℝ≥0) : (ConeAdd.coneAdd (ConeAdd.coneAdd x (s • v)) (t • v)) = (ConeAdd.coneAdd x ((s + t) • v)) := by
  simpa using coneAdd_smul_coneAdd_coneAdd_smul (x := x) (y := 0) (by simp [Splits]) s t
end CatZeroCone
end

-- Lib.CatZero.Opposite
section
open Set NNReal RealInnerProductSpace
namespace CatZeroCone
variable {X : Type*} [CatZeroCone X] {n n' x y z : X}
def IsOpposite (n n' : X) : Prop := (ConeAdd.coneAdd n n') = 0
theorem IsOpposite.symm (h : IsOpposite n n') : IsOpposite n' n := (coneAdd_comm n' n).trans h
theorem IsOpposite.norm_eq (h : IsOpposite n n') : ‖n'‖ = ‖n‖ :=
  calc ‖n'‖ = dist n ((ConeAdd.coneAdd n n')) := (dist_self_coneAdd n n').symm
    _ = ‖n‖ := by rw [h, norm_def]
theorem IsOpposite.smul (h : IsOpposite n n') (a : ℝ≥0) : IsOpposite (a • n) (a • n') := by
  rw [IsOpposite, ← smul_coneAdd, h, smul_zero]
theorem IsOpposite.inner_add_inner_nonpos (h : IsOpposite n n') (z : X) : ⟪z, n⟫ + ⟪z, n'⟫ ≤ 0 := by
  simpa only [show (ConeAdd.coneAdd n n') = 0 from h, inner_zero_right] using inner_add_inner_le z n n'
theorem IsOpposite.splits_of_nonneg (h : IsOpposite n n') (nonneg : 0 ≤ ⟪z, n⟫ + ⟪z, n'⟫) :
    Splits n n' z :=
  .of_le (by rwa [h, inner_zero_right])
theorem Splits.inner_eq_neg (hz : Splits n n' z) (h : IsOpposite n n') : ⟪z, n'⟫ = -⟪z, n⟫ := by
  rw [← add_eq_zero_iff_eq_neg', ← hz, h, inner_zero_right]
section Additive
variable {A : Type*} [AddGroup A] (f : A → X) (add : ∀ a b, f (a + b) = (ConeAdd.coneAdd (f a) (f b)))
include add
theorem isOpposite_map_neg (a : A) : IsOpposite (f a) (f (-a)) := by
  simpa [IsOpposite, ← add, norm_def, eq_comm] using dist_self_coneAdd (f 0) (f 0)
theorem splits_map_neg (a b : A) : Splits (f b) (f (-b)) (f a) := by
  have opposite := isOpposite_map_neg f add b
  have near : dist (f a) (f (-b)) ^ 2 ≤ ‖(ConeAdd.coneAdd (f a) (f b))‖ ^ 2 := by
    gcongr
    simpa [← add, norm_def] using dist_coneAdd_right_le (f (a + b)) 0 (f (-b))
  rw [dist_sq_eq, norm_coneAdd_sq, opposite.norm_eq] at near
  exact opposite.splits_of_nonneg (by linarith)
end Additive
namespace Splits
variable (h : IsOpposite n n')
include h
theorem of_isOpposite (hx : Splits n n' x) (hy : Splits n n' y) : Splits x y n := by
  have nonpos := h.inner_add_inner_nonpos ((ConeAdd.coneAdd x y))
  have at_x := hx.inner_eq_neg h
  have at_y := hy.inner_eq_neg h
  simp only [inner_comm _ n, inner_comm _ n'] at at_x at_y nonpos
  exact .of_le (by linarith [inner_add_inner_le n' x y])
theorem coneAdd (hx : Splits n n' x) (hy : Splits n n' y) : Splits n n' ((ConeAdd.coneAdd x y)) := by
  refine h.splits_of_nonneg ?_
  grw [inner_comm _ n, inner_comm _ n', ← inner_add_inner_le, ← inner_add_inner_le]
  simp only [inner_comm n, inner_comm n']
  linarith [hx.inner_eq_neg h, hy.inner_eq_neg h]
theorem coneAdd_coneAdd_eq_self (hx : Splits n n' x) : (ConeAdd.coneAdd (ConeAdd.coneAdd x n) n') = x := by
  rw [hx.rotate.rotate.coneAdd_assoc, h, coneAdd_zero]
theorem eq_of_isOpposite (hx : Splits n n' x) (opposite : IsOpposite n x) : n' = x := by
  rw [← hx.coneAdd_coneAdd_eq_self h, opposite.symm, zero_coneAdd]
theorem isOpposite_coneAdd (hx : Splits n n' x) (hy : Splits n n' y) (sum : (ConeAdd.coneAdd x y) = n) :
    IsOpposite x ((ConeAdd.coneAdd y n')) := by
  rw [IsOpposite, ← (hx.symm.of_isOpposite h.symm hy.symm).coneAdd_assoc, sum, h]
end Splits
end CatZeroCone
end

-- Lib.CatZero.Projection
section
open Set Filter Topology NNReal
namespace CatZeroCone.IsConvex
variable {X : Type*} [CatZeroCone X] {K : Set X} {φ : X → ℝ}
  (convex : IsConvex K) (closed : IsClosed K) (nonempty : K.Nonempty)
include convex closed nonempty
theorem exists_add_dist_sq_le (continuous : Continuous φ) (bounded : BddBelow (φ '' K))
    (strong : ∀ x y, ∀ a b : ℝ≥0, a + b = 1 →
      φ ((ConeAdd.coneAdd (a • x) (b • y))) ≤ a * φ x + b * φ y - a * b * dist x y ^ 2) :
    ∃ p ∈ K, ∀ y ∈ K, φ p + dist p y ^ 2 ≤ φ y := by
  let r := sInf (φ '' K)
  let e (x) := √(φ x - r)
  have least {x} (hx : x ∈ K) : r ≤ φ x := csInf_le bounded (mem_image_of_mem φ hx)
  have e_sq {x} (hx : x ∈ K) : e x ^ 2 = φ x - r := Real.sq_sqrt (sub_nonneg.2 (least hx))
  have near {x y} (hx : x ∈ K) (hy : y ∈ K) : dist x y ≤ e x + e y := by
    have cross : (dist x y ^ 2 - e x ^ 2 - e y ^ 2) / 2 ≤ e y * e x := by
      refine Real.le_mul_of_forall_two_mul_le_sq_add_sq (by positivity) (by positivity) fun t => ?_
      have sum : (1 + t)⁻¹ + t * (1 + t)⁻¹ = 1 := by field
      have between := (least (convex x hx y hy _ _ sum)).trans (strong x y _ _ sum)
      push_cast at between
      field_simp at between
      rw [mul_pow, e_sq hx, e_sq hy]
      linarith
    exact le_of_sq_le_sq (by linarith) (by positivity)
  obtain ⟨s, -, s_lim, values⟩ := exists_seq_tendsto_sInf (nonempty.image φ) bounded
  choose u u_mem u_eq using values
  have small : Tendsto (e ∘ u) atTop (𝓝 0) := by
    simpa [e, r, Function.comp_def, u_eq] using (s_lim.sub_const r).sqrt
  have cauchy : CauchySeq u := cauchySeq_iff_tendsto_dist_atTop_0.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun _ => near (u_mem _) (u_mem _))
      (by simpa [← prod_atTop_atTop_eq] using (small.comp tendsto_fst).add (small.comp tendsto_snd))
  obtain ⟨p, mem, lim⟩ := cauchySeq_tendsto_of_isComplete closed.isComplete u_mem cauchy
  have value : φ p = r := tendsto_nhds_unique (((continuous.tendsto p).comp lim).congr u_eq) s_lim
  refine ⟨p, mem, fun y hy => ?_⟩
  grw [near mem hy]
  simp [e_sq hy, e, value]
theorem exists_nearest (x : X) : ∃ p ∈ K, ∀ y ∈ K, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 :=
  convex.exists_add_dist_sq_le closed nonempty (by fun_prop)
    ⟨0, forall_mem_image.2 fun _ _ => sq_nonneg _⟩ fun y z _ _ sum =>
      dist_combination_sq_le sum x y z
end CatZeroCone.IsConvex
end

-- Lib.CatZero.Gradient
section
open Set
open scoped NNReal RealInnerProductSpace
namespace CatZeroCone
variable {X : Type*} [CatZeroCone X] {K : Set X} {f f' : X → ℝ} {b b' : X}
structure IsSubcone (K : Set X) : Prop where
  isClosed : IsClosed K
  zero_mem : (0 : X) ∈ K
  smul_mem : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K
  coneAdd_mem : ∀ x ∈ K, ∀ y ∈ K, (ConeAdd.coneAdd x y) ∈ K
abbrev IsSubcone.catZeroCone (h : IsSubcone K) : CatZeroCone K where
  toCompleteSpace := h.isClosed.completeSpace_coe
  zero := ⟨0, h.zero_mem⟩
  smul c x := ⟨c • x.1, h.smul_mem c _ x.2⟩
  inner x y := ⟪x.1, y.1⟫
  coneAdd x y := ⟨(ConeAdd.coneAdd x.1 y.1), h.coneAdd_mem _ x.2 _ y.2⟩
  inner_eq x y := inner_def x.1 y.1
  inner_smul_left a x y := inner_smul_left a x.1 y.1
  inner_add_inner_le z x y := inner_add_inner_le z.1 x.1 y.1
  inner_coneAdd_self_le x y := inner_coneAdd_self_le x.1 y.1
theorem IsSubcone.isConvex (h : IsSubcone K) : IsConvex K := fun x hx y hy a b _ =>
  h.coneAdd_mem _ (h.smul_mem a x hx) _ (h.smul_mem b y hy)
theorem isSubcone_univ : IsSubcone (univ : Set X) := by constructor <;> simp
theorem IsSubcone.inter {L : Set X} (h : IsSubcone K) (h' : IsSubcone L) : IsSubcone (K ∩ L) where
  isClosed := h.isClosed.inter h'.isClosed
  zero_mem := ⟨h.zero_mem, h'.zero_mem⟩
  smul_mem a x hx := ⟨h.smul_mem a x hx.1, h'.smul_mem a x hx.2⟩
  coneAdd_mem x hx y hy := ⟨h.coneAdd_mem x hx.1 y hy.1, h'.coneAdd_mem x hx.2 y hy.2⟩
structure IsGradientOn (K : Set X) (f : X → ℝ) (b : X) : Prop where
  mem : b ∈ K
  le_inner : ∀ z ∈ K, f z ≤ ⟪b, z⟫
  norm_sq_le : ‖b‖ ^ 2 ≤ f b
namespace IsGradientOn
variable (hb : IsGradientOn K f b)
include hb
theorem apply_self_eq_norm_sq : f b = ‖b‖ ^ 2 :=
  ((hb.le_inner b hb.mem).trans_eq (inner_self b)).antisymm hb.norm_sq_le
theorem dist_le_of_lipschitz_sub (hb' : IsGradientOn K f' b') {δ : ℝ}
    (lipschitz : f b - f' b - (f b' - f' b') ≤ δ * dist b b') (hδ : 0 ≤ δ) : dist b b' ≤ δ := by
  have sq_le : dist b b' ^ 2 ≤ δ * dist b b' := by
    linarith [dist_sq_eq b b', hb.norm_sq_le, hb'.norm_sq_le, hb.le_inner b' hb'.mem,
      hb'.le_inner b hb.mem, inner_comm b b']
  nlinarith only [sq_le, hδ]
theorem norm_le {C : ℝ} (le : f b ≤ C * ‖b‖) (nonneg : 0 ≤ C) : ‖b‖ ≤ C := by
  nlinarith only [hb.norm_sq_le.trans le, nonneg]
theorem eq_of_norm_le {z : X} (mem : z ∈ K) (short : ‖b‖ ≤ ‖z‖) (full : ‖z‖ ^ 2 ≤ f z) :
    b = z :=
  eq_of_norm_le_of_sq_le_inner short le_rfl (full.trans (hb.le_inner z mem))
theorem unique (hb' : IsGradientOn K f b') : b' = b :=
  dist_le_zero.1 (hb'.dist_le_of_lipschitz_sub hb (by simp) le_rfl)
end IsGradientOn
variable (K f) in
noncomputable def gradientOn : X := Classical.epsilon (IsGradientOn K f)
theorem IsGradientOn.gradientOn_eq (hb : IsGradientOn K f b) : gradientOn K f = b :=
  hb.unique (Classical.epsilon_spec ⟨b, hb⟩)
theorem IsSubcone.isGradientOn_gradientOn (hK : IsSubcone K) (continuous : Continuous f) {C : ℝ}
    (bound : ∀ x, f x ≤ C * ‖x‖) (smul : ∀ (t : ℝ≥0) x, f (t • x) = t * f x)
    (add : ∀ x y, f x + f y ≤ f ((ConeAdd.coneAdd x y))) : IsGradientOn K f (gradientOn K f) := by
  let φ (x : X) := ‖x‖ ^ 2 - 2 * f x
  have bounded : -C ^ 2 ∈ lowerBounds (φ '' K) := forall_mem_image.2 fun x _ => by
    linarith [bound x, two_mul_le_add_sq C ‖x‖]
  have strong (x y) (s t : ℝ≥0) (sum : s + t = 1) :
      φ ((ConeAdd.coneAdd (s • x) (t • y))) ≤ s * φ x + t * φ y - s * t * dist x y ^ 2 := by
    simp only [φ, norm_def, dist_comm _ (0 : X)]
    grw [dist_combination_sq_le sum, ← add, smul, smul]
    exact le_of_eq (by ring)
  obtain ⟨b, mem, least⟩ : ∃ b ∈ K, ∀ y ∈ K, φ b + dist b y ^ 2 ≤ φ y :=
    hK.isConvex.exists_add_dist_sq_le hK.isClosed ⟨0, hK.zero_mem⟩
      ((continuous_id.coneNorm.pow 2).sub (continuous_const.mul continuous)) ⟨_, bounded⟩ strong
  refine Classical.epsilon_spec ⟨b, mem, fun z hz => ?_, ?_⟩
  · have grows : φ b + ‖z‖ ^ 2 ≤ φ ((ConeAdd.coneAdd b z)) :=
      dist_self_coneAdd b z ▸ least _ (hK.coneAdd_mem b mem z hz)
    linarith [norm_coneAdd_sq b z, add b z]
  · have grows : φ b + ‖b‖ ^ 2 ≤ φ 0 := least 0 hK.zero_mem
    have zero : φ 0 = 0 := by simpa [φ] using smul 0 0
    linarith
end CatZeroCone
end

-- Lib.CatZero.FiniteSum
section
open Set Filter Topology NNReal RealInnerProductSpace
namespace CatZeroCone
variable {X : Type*} [CatZeroCone X] {ι : Type*} {s : Finset ι} {u : ι → X}
noncomputable def coneSum (s : Finset ι) (u : ι → X) : X :=
  (s.toList.map u).foldr ((ConeAdd.coneAdd · ·)) 0
@[simp] theorem coneSum_singleton (a : ι) (u : ι → X) : coneSum {a} u = u a := by
  simp [coneSum]
theorem coneSum_induction_on₂ {Y : Type*} [CatZeroCone Y] {w : ι → Y} {P : Finset ι → X → Y → Prop}
    (s : Finset ι) (zero : P ∅ 0 0)
    (step : ∀ i ∈ s, ∀ t (hi : i ∉ t) x y, P t x y → P (t.cons i hi) ((ConeAdd.coneAdd (u i) x)) ((ConeAdd.coneAdd (w i) y))) :
    P s (coneSum s u) (coneSum s w) := by
  have of_list (l : List ι) (nodup : l.Nodup) (mem : ∀ i ∈ l, i ∈ s) :
      P ⟨l, nodup⟩ ((l.map u).foldr ((ConeAdd.coneAdd · ·)) 0) ((l.map w).foldr ((ConeAdd.coneAdd · ·)) 0) := by
    induction l with
    | nil => exact zero
    | cons i l ih =>
      obtain ⟨hi, hl⟩ := List.forall_mem_cons.1 mem
      exact step i hi ⟨l, nodup.of_cons⟩ nodup.notMem _ _ (ih nodup.of_cons hl)
  simpa [coneSum] using of_list s.toList s.nodup_toList (by simp)
theorem coneSum_induction_on {P : Finset ι → X → Prop} (s : Finset ι) (zero : P ∅ 0)
    (step : ∀ i ∈ s, ∀ t (hi : i ∉ t) x, P t x → P (t.cons i hi) ((ConeAdd.coneAdd (u i) x))) :
    P s (coneSum s u) :=
  coneSum_induction_on₂ (w := u) (P := fun t x _ => P t x) s zero fun i hi t ht x _ =>
    step i hi t ht x
theorem coneSum_eq_single {a : ι} (ha : a ∈ s) (h : ∀ i ≠ a, u i = 0) : coneSum s u = u a := by
  classical
  refine (coneSum_induction_on (P := fun t x => x = if a ∈ t then u a else 0) s (by simp)
    ?_).trans (ite_eq_left ha)
  rintro i - t hi _ rfl
  obtain rfl | hia := eq_or_ne i a
  · simp [hi]
  · simp [h i hia, hia.symm]
theorem coneSum_single [Fintype ι] [DecidableEq ι] (i : ι) (x : X) :
    coneSum .univ (Pi.single i x) = x :=
  (coneSum_eq_single (Finset.mem_univ i) fun _ ne => by simp [ne]).trans (by simp)
theorem map_coneSum {Y : Type*} [CatZeroCone Y] {f : X → Y}
    (map_zero : f 0 = 0) (map_coneAdd : ∀ x y, f ((ConeAdd.coneAdd x y)) = (ConeAdd.coneAdd (f x) (f y))) (s : Finset ι) (u : ι → X) :
    f (coneSum s u) = coneSum s fun i => f (u i) :=
  coneSum_induction_on₂ (P := fun _ x y => f x = y) s map_zero fun _ _ _ _ _ _ ih => by
    rw [map_coneAdd, ih]
theorem sum_inner_le_inner_coneSum (z : X) (s : Finset ι) (u : ι → X) :
    ∑ i ∈ s, ⟪z, u i⟫ ≤ ⟪z, coneSum s u⟫ := by
  refine coneSum_induction_on (P := fun t x => ∑ i ∈ t, ⟪z, u i⟫ ≤ ⟪z, x⟫) s (by simp) ?_
  intro i _ t hi x ih
  grw [Finset.sum_cons, ih, inner_add_inner_le]
end CatZeroCone
end

-- Lib.CatZero.Embedding
section
open Set
open scoped NNReal RealInnerProductSpace
namespace CatZeroCone
variable {X Y Z : Type*} [CatZeroCone X] [CatZeroCone Y] [CatZeroCone Z]
structure IsNormPreservingContraction (f : X → Y) : Prop where
  map_norm x : ‖f x‖ = ‖x‖
  dist_le x y : dist (f x) (f y) ≤ dist x y
namespace IsNormPreservingContraction
variable {f : X → Y} (hf : IsNormPreservingContraction f) (x y : X)
include hf
theorem inner_le_inner_map : ⟪x, y⟫ ≤ ⟪f x, f y⟫ := by
  grw [inner_def (f x), hf.dist_le, hf.map_norm, hf.map_norm, inner_def]
theorem map_smul (c : ℝ≥0) (x : X) : f (c • x) = c • f x :=
  eq_of_norm_sq_add_norm_sq_le_two_mul_inner <| by
  grw [inner_smul_right, ← hf.inner_le_inner_map, inner_smul_left, inner_self, norm_smul,
    hf.map_norm, hf.map_norm, norm_smul]
  linarith
theorem dist_map_coneAdd_sq_le :
    dist (f ((ConeAdd.coneAdd x y))) ((ConeAdd.coneAdd (f x) (f y))) ^ 2 ≤ 2 * (⟪f x, f y⟫ - ⟪x, y⟫) := by
  have full : ‖(ConeAdd.coneAdd x y)‖ ^ 2 ≤ ⟪f ((ConeAdd.coneAdd x y)), (ConeAdd.coneAdd (f x) (f y))⟫ := by
    grw [norm_coneAdd_sq_eq_inner_add_inner, hf.inner_le_inner_map, hf.inner_le_inner_map _ y,
      inner_add_inner_le]
  simp only [dist_sq_eq, norm_coneAdd_sq, hf.map_norm] at full ⊢
  linarith
variable {x y} in
theorem map_coneAdd_of_inner_le (h : ⟪f x, f y⟫ ≤ ⟪x, y⟫) : f ((ConeAdd.coneAdd x y)) = (ConeAdd.coneAdd (f x) (f y)) := by
  have le := hf.dist_map_coneAdd_sq_le x y
  grw [h] at le
  simpa using le
end IsNormPreservingContraction
structure IsConeEmbedding (j : Y → X) : Prop where
  map_inner y y' : ⟪j y, j y'⟫ = ⟪y, y'⟫
namespace IsConeEmbedding
variable {j : Y → X} (hj : IsConeEmbedding j) (c : ℝ≥0) (x : X) (y y' : Y)
include hj
theorem isometry : Isometry j := .of_dist_eq fun y y' => by
  simp only [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, ← inner_self, hj.map_inner]
theorem norm_map : ‖j y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self, ← inner_self, hj.map_inner]
theorem isNormPreservingContraction :
    IsNormPreservingContraction j := ⟨hj.norm_map, (hj.isometry.dist_eq · · |>.le)⟩
theorem map_smul : j (c • y) = c • j y := hj.isNormPreservingContraction.map_smul c y
theorem map_zero : j 0 = 0 := by simpa using hj.norm_map 0
theorem map_coneAdd : j ((ConeAdd.coneAdd y y')) = (ConeAdd.coneAdd (j y) (j y')) :=
  hj.isNormPreservingContraction.map_coneAdd_of_inner_le (hj.map_inner ..).le
theorem isOpposite {n n' : Y} (h : IsOpposite n n') : IsOpposite (j n) (j n') := by
  rw [IsOpposite, ← hj.map_coneAdd, h, hj.map_zero]
theorem comp {i : Z → Y} (hi : IsConeEmbedding i) : IsConeEmbedding (j ∘ i) :=
  ⟨fun _ _ => (hj.map_inner ..).trans (hi.map_inner ..)⟩
theorem isSubcone_range : IsSubcone (range j) where
  isClosed := hj.isometry.isClosedEmbedding.isClosed_range
  zero_mem := ⟨0, hj.map_zero⟩
  smul_mem c := forall_mem_range.2 fun y => ⟨_, hj.map_smul c y⟩
  coneAdd_mem := forall_mem_range.2 fun y => forall_mem_range.2 fun y' => ⟨_, hj.map_coneAdd y y'⟩
noncomputable def nearest (_ : IsConeEmbedding j) (x : X) : Y := gradientOn univ (⟪x, j ·⟫)
theorem isGradientOn_nearest : IsGradientOn univ (⟪x, j ·⟫) (hj.nearest x) :=
  isSubcone_univ.isGradientOn_gradientOn (continuous_const.coneInner hj.isometry.continuous)
    (fun y => by grw [inner_le_norm_mul_norm, hj.norm_map])
    (fun _ _ => by rw [hj.map_smul, inner_smul_right])
    fun _ _ => by grw [hj.map_coneAdd, inner_add_inner_le]
theorem inner_le_inner_nearest : ⟪x, j y⟫ ≤ ⟪hj.nearest x, y⟫ :=
  (hj.isGradientOn_nearest x).le_inner y trivial
theorem inner_apply_nearest : ⟪x, j (hj.nearest x)⟫ = ‖hj.nearest x‖ ^ 2 :=
  (hj.isGradientOn_nearest x).apply_self_eq_norm_sq
variable {x y} in
theorem nearest_eq_of_inner_eq (eq : ∀ y', ⟪x, j y'⟫ = ⟪y, y'⟫) : hj.nearest x = y :=
  IsGradientOn.gradientOn_eq
    { mem := trivial
      le_inner y' _ := (eq y').le
      norm_sq_le := by rw [eq, inner_self] }
theorem nearest_apply : hj.nearest (j y) = y := hj.nearest_eq_of_inner_eq (hj.map_inner y)
theorem dist_sq_add_le :
    dist x (j (hj.nearest x)) ^ 2 + dist (hj.nearest x) y ^ 2 ≤ dist x (j y) ^ 2 := by
  simp only [dist_sq_eq, hj.norm_map, hj.inner_apply_nearest]
  linarith [hj.inner_le_inner_nearest x y]
theorem dist_apply_nearest_le : dist x (j (hj.nearest x)) ≤ dist x (j y) :=
  le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans (hj.dist_sq_add_le x y)) dist_nonneg
variable {x y} in
theorem eq_nearest_of_dist_le (near : dist x (j y) ≤ dist x (j (hj.nearest x))) :
    y = hj.nearest x := by
  have pythagoras := hj.dist_sq_add_le x y
  grw [near] at pythagoras
  simpa [eq_comm] using pythagoras
theorem dist_nearest_le (x' : X) : dist (hj.nearest x) (hj.nearest x') ≤ dist x x' := by
  refine (hj.isGradientOn_nearest x).dist_le_of_lipschitz_sub (hj.isGradientOn_nearest x') ?_
    dist_nonneg
  grw [← hj.isometry.dist_eq, ← inner_sub_sub_add_le_dist_mul_dist]
  exact le_of_eq (by ring)
theorem nearest_smul : hj.nearest (c • x) = c • hj.nearest x :=
  IsGradientOn.gradientOn_eq
    { mem := trivial
      le_inner y _ := by grw [inner_smul_left, inner_smul_left, hj.inner_le_inner_nearest]
      norm_sq_le := by
        rw [hj.map_smul, inner_smul_smul, hj.inner_apply_nearest, norm_smul, mul_pow, sq] }
theorem norm_nearest_le : ‖hj.nearest x‖ ≤ ‖x‖ := by
  have le := hj.dist_nearest_le x (j 0)
  rwa [hj.nearest_apply, hj.map_zero] at le
variable {x} in
theorem apply_nearest_of_norm_le (le : ‖x‖ ≤ ‖hj.nearest x‖) : j (hj.nearest x) = x :=
  (eq_of_norm_le_of_sq_le_inner le (hj.norm_map _).le (hj.inner_apply_nearest x).ge).symm
variable {x y} in
theorem nearest_coneAdd (le : ⟪y, hj.nearest x⟫ ≤ ⟪j y, x⟫) :
    hj.nearest ((ConeAdd.coneAdd x (j y))) = (ConeAdd.coneAdd (hj.nearest x) y) := by
  apply eq_coneAdd_of_dist_le
  · grw [hj.dist_nearest_le, dist_comm, dist_self_coneAdd, hj.norm_map]
  · calc ⟪y, hj.nearest x⟫ + ‖y‖ ^ 2 ≤ ⟪j y, (ConeAdd.coneAdd (j y) x)⟫ := by
          grw [le, inner_self_coneAdd, hj.norm_map, add_comm]
      _ ≤ ⟪y, hj.nearest ((ConeAdd.coneAdd x (j y)))⟫ := by
          grw [inner_comm, coneAdd_comm, hj.inner_le_inner_nearest, inner_comm]
theorem nearest_map {X' Y' : Type*} [CatZeroCone X'] [CatZeroCone Y'] {j' : Y' → X'}
    (hj' : IsConeEmbedding j') {f : X → X'} (hf : Isometry f) {g : Y → Y'} (hg : g.Surjective)
    (comm : ∀ y, j' (g y) = f (j y)) : hj'.nearest (f x) = g (hj.nearest x) := by
  obtain ⟨y, eq⟩ := hg (hj'.nearest (f x))
  refine (hj'.eq_nearest_of_dist_le ?_).symm
  simp only [← eq, comm, hf.dist_eq, hj.dist_apply_nearest_le]
end IsConeEmbedding
theorem group_smul_coneAdd {G : Type*} [Monoid G] [MulAction G X] [SMulCommClass G ℝ≥0 X]
    [IsIsometricSMul G X] (g : G) (x y : X) : g • ((ConeAdd.coneAdd x y)) = (ConeAdd.coneAdd (g • x) (g • y)) :=
  IsConeEmbedding.map_coneAdd ⟨inner_group_smul g⟩ x y
end CatZeroCone
end

-- Lib.CatZero.Flat
section
open Set
open scoped NNReal RealInnerProductSpace
namespace CatZeroCone
variable {X : Type*} [CatZeroCone X] {K : Set X}
variable (K) in
structure IsFlat : Prop where
  zero_mem : 0 ∈ K
  coneAdd_mem ⦃x y⦄ : x ∈ K → y ∈ K → (ConeAdd.coneAdd x y) ∈ K
  additive ⦃z x y⦄ : z ∈ K → x ∈ K → y ∈ K → Splits x y z
theorem IsFlat.adjoin (hK : IsFlat K) {z : X} (hz : ∀ x ∈ K, ∀ y ∈ K, Splits x y z) :
    IsFlat {(ConeAdd.coneAdd x (c • z)) | (x ∈ K) (c : ℝ≥0)} where
  zero_mem := ⟨0, hK.zero_mem, 0, by simp [zero_smul]⟩
  coneAdd_mem := by
    rintro _ _ ⟨x, hx, s, rfl⟩ ⟨y, hy, t, rfl⟩
    rw [coneAdd_smul_coneAdd_coneAdd_smul (hz x hx y hy)]
    exact ⟨_, hK.coneAdd_mem hx hy, _, rfl⟩
  additive := by
    rintro _ _ _ ⟨w, hw, r, rfl⟩ ⟨x, hx, s, rfl⟩ ⟨y, hy, t, rfl⟩
    simp only [Splits, coneAdd_smul_coneAdd_coneAdd_smul (hz x hx y hy),
      inner_coneAdd_smul_coneAdd_smul (hz w hw _ _), hx, hy, hK.coneAdd_mem, hK.additive hw hx hy,
      hz x hx y hy, NNReal.coe_add]
    ring
theorem IsFlat.insert_subset_adjoin (hK : IsFlat K) (z : X) :
    insert z K ⊆ {(ConeAdd.coneAdd x (c • z)) | (x ∈ K) (c : ℝ≥0)} :=
  insert_subset ⟨0, hK.zero_mem, 1, by simp⟩ fun x hx => ⟨x, hx, 0, by simp⟩
theorem IsFlat.exists_maximal (hK : IsFlat K) :
    ∃ M ⊇ K, IsFlat M ∧ ∀ z, z ∈ M ↔ ∀ x ∈ M, ∀ y ∈ M, Splits x y z := by
  obtain ⟨M, sub, max⟩ : ∃ M ⊇ K, Maximal IsFlat M := by
    refine zorn_subset_nonempty {M | IsFlat M}
      (fun c flat chain ne => ⟨⋃₀ c, ?_, fun _ => subset_sUnion_of_mem⟩) K hK
    refine ⟨ne.imp fun M hM => ⟨hM, (flat hM).zero_mem⟩, ?_, ?_⟩
    · rintro x y ⟨A, hA, hx⟩ ⟨B, hB, hy⟩
      obtain ⟨M, hM, subA, subB⟩ := chain.directedOn A hA B hB
      exact ⟨M, hM, (flat hM).coneAdd_mem (subA hx) (subB hy)⟩
    · rintro z x y ⟨A, hA, hz⟩ ⟨B, hB, hx⟩ ⟨C, hC, hy⟩
      obtain ⟨M, hM, subA, subB, subC⟩ := chain.exists3 hA hB hC
      exact (flat hM).additive (subA hz) (subB hx) (subC hy)
  have flat : IsFlat M := max.prop
  refine ⟨M, sub, flat, fun z => ⟨fun hz _ hx _ hy => flat.additive hz hx hy, fun hz => ?_⟩⟩
  obtain ⟨mem, larger⟩ := insert_subset_iff.1 (flat.insert_subset_adjoin z)
  exact max.eq_of_subset (flat.adjoin hz) larger ▸ mem
theorem isFlat_range {A : Type*} {P : A → X} (zero_mem : 0 ∈ range P) (add : A → A → A)
    (additive : ∀ a b c, ⟪P a, P (add b c)⟫ = ⟪P a, P b⟫ + ⟪P a, P c⟫) : IsFlat (range P) := by
  have sum (b c) : (ConeAdd.coneAdd (P b) (P c)) = P (add b c) :=
    (eq_coneAdd_of_inner_eq_add (additive ..) (additive ..) (additive ..)).symm
  exact ⟨zero_mem, by grind, by grind⟩
theorem Splits.exists_isFlat {x y z : X} (h : Splits x y z) :
    ∃ K, IsFlat K ∧ x ∈ K ∧ y ∈ K ∧ z ∈ K := by
  let R := range fun a : ℝ≥0 => a • x
  have on_ray (w) (a a' : ℝ≥0) : Splits (a • x) (a' • x) w := by
    simp [Splits, smul_coneAdd_smul, inner_smul_right, add_mul]
  have ray : IsFlat R := isFlat_range ⟨0, by simp⟩ (· + ·) (by simp [← smul_coneAdd_smul, on_ray])
  let K := {(ConeAdd.coneAdd r (b • y)) | (r ∈ R) (b : ℝ≥0)}
  have plane : IsFlat K := ray.adjoin (by simp [R, Splits, on_ray])
  have on_plane : ∀ u ∈ K, ∀ v ∈ K, Splits u v z := by
    rintro _ ⟨_, ⟨a, rfl⟩, b, rfl⟩ _ ⟨_, ⟨a', rfl⟩, b', rfl⟩
    simp only [Splits, coneAdd_smul_coneAdd_coneAdd_smul (on_ray ..), smul_coneAdd_smul,
      h.smul_pair, inner_smul_right, NNReal.coe_add]
    ring
  have mem : x ∈ R := ⟨1, by simp⟩
  have both : insert y R ⊆ K := ray.insert_subset_adjoin y
  exact ⟨_, plane.adjoin on_plane, by grind [plane.insert_subset_adjoin z]⟩
end CatZeroCone
end

-- Lib.Field.PrimeFieldClosure
section
open Filter IntermediateField
theorem OnePoint.eventually_map_pow_factorial_eq_self {p : ℕ} [Fact p.Prime] (s : OnePoint (AlgebraicClosure (ZMod p))) :
    ∀ᶠ n : ℕ in atTop, s.map (· ^ p ^ n.factorial) = s := by
  obtain _ | s := s
  · exact .of_forall fun _ => rfl
  have : Finite (ZMod p)⟮s⟯ := Module.finite_of_finite (ZMod p)
  obtain ⟨f, pos, periodic⟩ :=
    (frobenius (ZMod p)⟮s⟯ p).injective.mem_periodicPts (AdjoinSimple.gen (ZMod p) s)
  filter_upwards [eventually_ge_atTop f] with n le
  have fixed := (periodic.trans_dvd (Nat.dvd_factorial pos le)).eq
  rw [iterate_frobenius] at fixed
  exact congr(OnePoint.some ($fixed).1)
end

-- Lib.Polynomial.ProjectiveLine.PrimeFieldPoint
section
open OnePoint in
theorem OnePoint.sum_eq_apply_infty_add_sum {ι A : Type*} [Fintype ι] [AddCommMonoid A]
    (f : OnePoint ι → A) :
    ∑ v, f v = f ∞ + ∑ a : ι, f a :=
  Fintype.sum_option f
theorem OnePoint.card_eq {ι : Type*} [Fintype ι] : Fintype.card (OnePoint ι) = Fintype.card ι + 1 :=
  Fintype.card_option
namespace OnePoint
variable {p : ℕ} [Fact p.Prime]
variable (p) in
noncomputable def primeFieldPoint : OnePoint (ZMod p) ↪ OnePoint (AlgebraicClosure (ZMod p)) :=
  ⟨OnePoint.map (ZMod.castHom (dvd_refl p) _),
    Option.map_injective (ZMod.castHom (dvd_refl p) _).injective⟩
theorem map_pow_primeFieldPoint (f : ℕ) (s : OnePoint (ZMod p)) :
    (primeFieldPoint p s).map (· ^ p ^ f) = primeFieldPoint p s :=
  s.rec rfl fun a => congrArg OnePoint.some ((map_pow ..).symm.trans (by rw [ZMod.pow_card_pow]))
end OnePoint
end

-- New.WittVanishing.JetDuality.Moments
section
open Polynomial Finset
variable {K : Type*} [Field K] {k D c e : ℕ}
theorem Nat.le_of_cast_choose_ne_zero (ne : (c.choose e : K) ≠ 0) : e ≤ c :=
  le_of_not_gt fun lt => by simp [Nat.choose_eq_zero_of_lt lt] at ne
noncomputable def Finsupp.moment (c e : ℕ) : (K × K →₀ K) →ₗ[K] K[X] :=
  linearCombination K fun a => (X + C a.1) ^ c * (X + C a.2) ^ e
variable [Infinite K]
theorem Finsupp.hasseDeriv_moment (ν : K × K →₀ K) (c e j : ℕ) : hasseDeriv j (ν.moment c e) =
    ∑ i ∈ antidiagonal j, (e.choose i.1 * c.choose i.2 : K) • ν.moment (c - i.2) (e - i.1) := by
  have power (s : K) (n i) :
      hasseDeriv i ((X + C s) ^ n) = (n.choose i : K) • (X + C s) ^ (n - i) := by
    refine Polynomial.funext fun y => ?_
    have expansion : taylor y ((X + C s) ^ n) = (X + C (y + s)) ^ n := by simp [add_assoc]
    rw [← taylor_coeff, expansion, coeff_X_add_C_pow]
    simp [mul_comm]
  have dirac (s t : K) : hasseDeriv j ((X + C s) ^ c * (X + C t) ^ e) = ∑ i ∈ antidiagonal j,
      (e.choose i.1 * c.choose i.2 : K) • ((X + C s) ^ (c - i.2) * (X + C t) ^ (e - i.1)) := by
    simp [mul_comm ((X + C s) ^ _), hasseDeriv_mul, power, smul_smul, mul_comm (c.choose _ : K)]
  simp [moment, linearCombination_apply, Finsupp.sum, dirac, Finset.smul_sum,
    Finset.sum_comm (s := ν.support), smul_smul, mul_comm]
theorem exists_coeff_zero_moment_eq (b : ℕ → ℕ → K) (k : ℕ) :
    ∃ ν : K × K →₀ K, ∀ c ≤ k, ∀ e ≤ k, (ν.moment c e).coeff 0 = b c e := by
  let a (i : Fin (k + 1)) := Infinite.natEmbedding K i
  let V := Matrix.vandermonde a
  have distinct : a.Injective := (Infinite.natEmbedding K).injective.comp Fin.val_injective
  obtain ⟨W, inverse⟩ : ∃ W, W * V = 1 :=
    ⟨_, V.nonsing_inv_mul (Matrix.det_vandermonde_ne_zero_iff.2 distinct).isUnit⟩
  let N := W.transpose * .of (b · ·) * W
  have moments : V.transpose * N * V = .of (b · ·) := by
    simp [N, ← mul_assoc, ← Matrix.transpose_mul, mul_assoc _ W, inverse]
  refine ⟨∑ t, ∑ s, .single (a s, a t) (N s t), fun c hc e he => ?_⟩
  simpa [V, Finsupp.moment, Matrix.mul_apply, sum_mul, coeff_zero_eq_eval_zero, eval_finsetSum,
    mul_left_comm, mul_assoc] using congr($moments ⟨c, by lia⟩ ⟨e, by lia⟩)
omit [Infinite K]
variable (K k D) in
noncomputable def momentByParts (c e : ℕ) : K :=
  if e + D ≤ k then
    -(∑ i : Fin D, (e + D).choose i * c.choose (D - i) * momentByParts (c - (D - i)) (e + D - i)) /
      (e + D).choose D
  else 0 ^ c
termination_by k + 1 - e
theorem sum_momentByParts (mem : e ∈ Set.Icc D k) (unit : (e.choose D : K) ≠ 0) :
    ∑ i ∈ antidiagonal D, e.choose i.1 * c.choose i.2 * (momentByParts K k D) (c - i.2) (e - i.1) = 0 := by
  have last : e.choose D * (momentByParts K k D) c (e - D) =
      -∑ i : Fin D, e.choose i * c.choose (D - i) * (momentByParts K k D) (c - (D - i)) (e - i) := by
    rw [momentByParts, Nat.sub_add_cancel mem.1, ite_eq_left mem.2, mul_div_cancel₀ _ unit]
  simp [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range, last]
theorem lt_and_le_of_momentByParts_ne_zero (he : e ≤ k) (ne : (momentByParts K k D) c e ≠ 0) :
    k < c + e + D ∧ c + e ≤ k := by
  fun_induction (momentByParts K k D) c e with
  | case1 c e light ih =>
    obtain ⟨i, -, term⟩ := exists_ne_zero_of_sum_ne_zero (neg_ne_zero.1 (div_ne_zero_iff.1 ne).1)
    simp only [mul_ne_zero_iff] at term
    have same : c - (D - i) + (e + D - i) = c + e := by
      lia [Nat.le_of_cast_choose_ne_zero term.1.2]
    exact same ▸ ih i (by lia) term.2
  | case2 c e heavy =>
    obtain rfl : c = 0 := by simpa using ne
    lia
theorem exists_moment_eq_zero_pow [Infinite K] (unit : ∀ j ∈ Set.Icc D k, (j.choose D : K) ≠ 0) :
    ∃ ν : K × K →₀ K, ∀ c e : ℕ, c + D ≤ k → e ≤ k →
      (ν.moment c e ≠ 0 → k ≤ c + e + D ∧ c + e ≤ k + D) ∧
        (¬e + D ≤ k → (ν.moment c e).coeff 0 = 0 ^ c) := by
  obtain ⟨ν, value⟩ := exists_coeff_zero_moment_eq (momentByParts K k D) k
  have expansion {c e} (hc : c + D ≤ k) (he : e ≤ k) (j) : (ν.moment c e).coeff j =
      ∑ i ∈ antidiagonal j, e.choose i.1 * c.choose i.2 * (momentByParts K k D) (c - i.2) (e - i.1) := by
    simpa [hasseDeriv_coeff, value, he.trans, (le_self_add.trans hc).trans] using
      (have eqStep1 := ν.hasseDeriv_moment c e j; congr((($eqStep1)).coeff 0))
  have total {c e j} (hc : c + D ≤ k) (he : e ≤ k) (ne : (ν.moment c e).coeff j ≠ 0) :
      k + j < c + e + D ∧ c + e ≤ k + j := by
    obtain ⟨i, mem, term⟩ := exists_ne_zero_of_sum_ne_zero (expansion hc he j ▸ ne)
    simp only [mul_ne_zero_iff] at term
    have degree : c - i.2 + (e - i.1) + j = c + e := by
      lia [mem_antidiagonal.1 mem, term.1.imp Nat.le_of_cast_choose_ne_zero
        Nat.le_of_cast_choose_ne_zero]
    lia [lt_and_le_of_momentByParts_ne_zero (by lia) term.2]
  have parts {c e} (hc : c + D ≤ k) (he : e ≤ k) : (ν.moment c e).coeff D = 0 := by
    by_contra ne
    have le : D ≤ e := by lia [total hc he ne]
    exact ne (expansion hc he D ▸ sum_momentByParts ⟨le, he⟩ (unit e ⟨le, he⟩))
  refine ⟨ν, fun c e hc he => ⟨fun ne => ?_, fun heavy => ?_⟩⟩
  ·
    have derivative (j) : (D + j).choose D * (ν.moment c e).coeff (D + j) = 0 := by
      rw [Nat.choose_symm_add, ← hasseDeriv_coeff, ν.hasseDeriv_moment, finsetSum_coeff]
      exact sum_eq_zero fun i _ => smul_eq_zero_of_right _ (parts (by lia) (by lia))
    obtain ⟨j, ne⟩ : ∃ j, (ν.moment c e).coeff j ≠ 0 := ⟨_, leadingCoeff_ne_zero.2 ne⟩
    obtain ⟨lower, upper⟩ : k + j < c + e + D ∧ c + e ≤ k + j := total hc he ne
    have small : j < D := lt_of_not_ge fun le =>
      mul_ne_zero (unit j ⟨le, by lia⟩) ne (Nat.add_sub_cancel' le ▸ derivative (j - D))
    lia
  · rw [value c (by lia) e he, momentByParts, ite_eq_right heavy]
end
