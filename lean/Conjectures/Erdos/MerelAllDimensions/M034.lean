import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M001
import Conjectures.Erdos.MerelAllDimensions.M002
import Conjectures.Erdos.MerelAllDimensions.M004
import Conjectures.Erdos.MerelAllDimensions.M033

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.CatZero.Ultralimit
section
open Filter Topology
open scoped NNReal RealInnerProductSpace
namespace CatZeroCone
variable {I : Type*} (𝒰 : Ultrafilter I) (X Y : I → Type*) [∀ i, CatZeroCone (X i)]
    [∀ i, CatZeroCone (Y i)]
def BoundedFamily : Type _ := {x : ∀ i, X i // IsBoundedUnder (· ≤ ·) 𝒰 (‖x ·‖)}
variable {𝒰 X Y}
theorem isBoundedUnder_norm_zero : IsBoundedUnder (· ≤ ·) 𝒰 fun i => ‖(0 : X i)‖ :=
  isBoundedUnder_of ⟨0, fun _ => norm_zero.le⟩
theorem BoundedFamily.tendsto_limUnder_dist (x y : BoundedFamily 𝒰 X) :
    Tendsto (fun i => dist (x.1 i) (y.1 i)) 𝒰
      (𝓝 (limUnder (𝒰 : Filter I) fun i => dist (x.1 i) (y.1 i))) := by
  obtain ⟨C, bound : ∀ᶠ i in 𝒰, ‖x.1 i‖ + ‖y.1 i‖ ≤ C⟩ := isBoundedUnder_le_add x.2 y.2
  refine 𝒰.tendsto_limUnder_of_norm_le (M := C) (bound.mono fun i le => ?_)
  exact abs_dist.trans_le ((dist_triangle_right _ _ 0).trans le)
noncomputable instance : PseudoMetricSpace (BoundedFamily 𝒰 X) where
  dist x y := limUnder (𝒰 : Filter I) fun i => dist (x.1 i) (y.1 i)
  dist_self x := by
    simp only [dist_self]
    exact tendsto_const_nhds.limUnder_eq
  dist_comm x y := by simp only [dist_comm]
  dist_triangle x y z :=
    le_of_tendsto_of_tendsto' (x.tendsto_limUnder_dist z)
      ((x.tendsto_limUnder_dist y).add (y.tendsto_limUnder_dist z)) fun _ => dist_triangle _ _ _
variable (𝒰 X) in
def Ultralimit : Type _ := SeparationQuotient (BoundedFamily 𝒰 X)
abbrev Ultrapower (Z : Type*) [CatZeroCone Z] : Type _ := Ultralimit (hyperfilter ℕ) fun _ => Z
namespace Ultralimit
noncomputable instance : MetricSpace (Ultralimit 𝒰 X) :=
  inferInstanceAs (MetricSpace (SeparationQuotient (BoundedFamily 𝒰 X)))
noncomputable instance : Zero (Ultralimit 𝒰 X) :=
  ⟨SeparationQuotient.mk (X := BoundedFamily 𝒰 X) ⟨_, isBoundedUnder_norm_zero⟩⟩
open Classical in
variable (𝒰) in
noncomputable def ofFamily (x : ∀ i, X i) : Ultralimit 𝒰 X :=
  if h : IsBoundedUnder (· ≤ ·) 𝒰 (‖x ·‖) then SeparationQuotient.mk (X := BoundedFamily 𝒰 X) ⟨x, h⟩
  else 0
structure Represents (x : ∀ i, X i) (ξ : Ultralimit 𝒰 X) : Prop where
  bounded : IsBoundedUnder (· ≤ ·) 𝒰 (‖x ·‖)
  ofFamily_eq : ofFamily 𝒰 x = ξ
noncomputable def out (ξ : Ultralimit 𝒰 X) : ∀ i, X i := (Quotient.out ξ).1
theorem represents_out (ξ : Ultralimit 𝒰 X) : Represents ξ.out ξ :=
  ⟨(Quotient.out ξ).2, (dite_eq_left _).trans (Quotient.out_eq ξ)⟩
variable {x y : ∀ i, X i} {ξ η : Ultralimit 𝒰 X}
namespace Represents
theorem zero : Represents (fun i => (0 : X i)) (0 : Ultralimit 𝒰 X) :=
  ⟨isBoundedUnder_norm_zero, dite_eq_left _⟩
variable (hx : Represents x ξ)
include hx
theorem unique (hy : Represents y η) (eq : ∀ i, x i = y i) : ξ = η := by
  rw [← hx.ofFamily_eq, ← hy.ofFamily_eq, funext eq]
theorem tendsto_dist (hy : Represents y η) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist ξ η)) := by
  rw [hx.ofFamily_eq.symm.trans (dite_eq_left hx.bounded),
    hy.ofFamily_eq.symm.trans (dite_eq_left hy.bounded)]
  exact BoundedFamily.tendsto_limUnder_dist ⟨x, _⟩ ⟨y, _⟩
theorem dist_ofFamily_le {d : I → ℝ} {c : ℝ} (le : ∀ᶠ i in 𝒰, dist (x i) (y i) ≤ d i)
    (limit : Tendsto d 𝒰 (𝓝 c)) : Represents y (ofFamily 𝒰 y) ∧ dist ξ (ofFamily 𝒰 y) ≤ c :=
  have norm_le : ∀ᶠ i in 𝒰, ‖y i‖ ≤ d i + ‖x i‖ :=
    le.mono fun i le => (dist_triangle_left _ _ (x i)).trans (add_le_add_left le _)
  have hy : Represents y _ :=
    ⟨(isBoundedUnder_le_add limit.isBoundedUnder_le hx.bounded).mono_le norm_le, rfl⟩
  ⟨hy, le_of_tendsto_of_tendsto (hx.tendsto_dist hy) limit le⟩
theorem congr_dist {d : I → ℝ} (le : ∀ᶠ i in 𝒰, dist (x i) (y i) ≤ d i)
    (limit : Tendsto d 𝒰 (𝓝 0)) : Represents y ξ := by
  obtain ⟨hy, near⟩ := hx.dist_ofFamily_le le limit
  rwa [dist_le_zero.1 near]
theorem congr (eq : ∀ᶠ i in 𝒰, x i = y i) : Represents y ξ :=
  hx.congr_dist (eq.mono fun _ => dist_le_zero.2) tendsto_const_nhds
theorem exists_forall_dist_lt {ε : ℝ} (lt : dist ξ η < ε) :
    ∃ y, Represents y η ∧ ∀ i, dist (x i) (y i) < ε := by
  let y (i) := if dist (x i) (η.out i) < ε then η.out i else x i
  have agree : ∀ᶠ i in 𝒰, η.out i = y i :=
    ((hx.tendsto_dist η.represents_out).eventually_lt_const lt).mono (by simp +contextual [y])
  exact ⟨y, η.represents_out.congr agree, by grind [dist_self, dist_nonneg.trans_lt lt]⟩
theorem inv_smul_of_dist_smul_le {t : I → ℝ≥0} {C : ℝ}
    (large : Tendsto (fun i => (t i : ℝ)) 𝒰 atTop)
    (near : ∀ᶠ i in 𝒰, dist (t i • x i) (y i) ≤ C) : Represents (fun i => (t i)⁻¹ • y i) ξ := by
  refine hx.congr_dist ?_ (large.const_div_atTop C)
  filter_upwards [large.eventually_gt_atTop 0, near] with i pos near
  rwa [le_div_iff₀' pos, ← dist_smul_smul, smul_inv_smul₀ (mod_cast pos.ne')]
end Represents
theorem Represents.map₂ {f : ∀ {i}, X i → X i → Y i} {K : ℝ} (hx : Represents x ξ)
    (hy : Represents y η)
    (lipschitz : ∀ {i} (a a' b b' : X i), dist (f a b) (f a' b') ≤ K * (dist a a' + dist b b'))
    (map_zero : ∀ i, f 0 0 = (0 : Y i)) :
    Represents (fun i => f (x i) (y i)) (ofFamily 𝒰 fun i => f (ξ.out i) (η.out i)) := by
  have ⟨chosen, _⟩ := zero.dist_ofFamily_le (y := fun i => f (ξ.out i) (η.out i))
    (.of_forall fun i => by simpa only [map_zero] using lipschitz 0 (ξ.out i) 0 (η.out i))
    (((zero.tendsto_dist ξ.represents_out).add (zero.tendsto_dist η.represents_out)).const_mul K)
  have near : Tendsto (fun i => K * (dist (ξ.out i) (x i) + dist (η.out i) (y i))) 𝒰 (𝓝 0) := by
    simpa using
      ((ξ.represents_out.tendsto_dist hx).add (η.represents_out.tendsto_dist hy)).const_mul K
  exact chosen.congr_dist (.of_forall fun _ => lipschitz ..) near
noncomputable def map (f : ∀ i, X i → Y i) (ξ : Ultralimit 𝒰 X) : Ultralimit 𝒰 Y :=
  ofFamily 𝒰 fun i => f i (ξ.out i)
section Map
variable {f : ∀ i, X i → Y i} {K : ℝ≥0} (lipschitz : ∀ i, LipschitzWith K (f i))
  (map_zero : ∀ i, f i 0 = 0)
include lipschitz map_zero
theorem Represents.map (hx : Represents x ξ) : Represents (fun i => f i (x i)) (ξ.map f) :=
  hx.map₂ (f := fun a _ => f _ a) (K := K) hx
    (fun _ _ _ _ => by grw [(lipschitz _).dist_le_mul, ← le_add_of_nonneg_right dist_nonneg])
    map_zero
theorem dist_map_le (ξ η : Ultralimit 𝒰 X) : dist (ξ.map f) (η.map f) ≤ K * dist ξ η :=
  have image (ξ : Ultralimit 𝒰 X) := ξ.represents_out.map lipschitz map_zero
  le_of_tendsto_of_tendsto' ((image ξ).tendsto_dist (image η))
    ((ξ.represents_out.tendsto_dist η.represents_out).const_mul _)
    fun i => (lipschitz i).dist_le_mul ..
end Map
noncomputable instance {G : Type*} [∀ i, SMul G (X i)] : SMul G (Ultralimit 𝒰 X) :=
  ⟨fun g => map fun _ a => g • a⟩
theorem Represents.smul (hx : Represents x ξ) (c : ℝ≥0) : Represents (fun i => c • x i) (c • ξ) :=
  hx.map (fun _ => lipschitzWith_smul c) fun _ => smul_zero c
noncomputable instance : Inner ℝ (Ultralimit 𝒰 X) :=
  ⟨fun ξ η => (dist ξ 0 ^ 2 + dist η 0 ^ 2 - dist ξ η ^ 2) / 2⟩
theorem Represents.tendsto_inner (hx : Represents x ξ) (hy : Represents y η) :
    Tendsto (fun i => ⟪x i, y i⟫) 𝒰 (𝓝 ⟪ξ, η⟫) := by
  have norms := ((hx.tendsto_dist .zero).pow 2).add ((hy.tendsto_dist .zero).pow 2)
  simpa only [inner_def] using! (norms.sub ((hx.tendsto_dist hy).pow 2)).div_const 2
instance : CompleteSpace (Ultralimit 𝒰 X) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => 2 / 2 / 2 ^ n) (by simp)
    fun ξ fast => ?_
  choose next represents near using fun n (x : {x // Represents x (ξ n)}) =>
    x.2.exists_forall_dist_lt (fast n n (n + 1) le_rfl n.le_succ)
  let x (n : ℕ) : {x // Represents x (ξ n)} :=
    n.rec ⟨_, (ξ 0).represents_out⟩ fun n x => ⟨next n x, represents n x⟩
  have small (i n) : dist ((x n).1 i) ((x (n + 1)).1 i) ≤ 2 / 2 / 2 ^ n := (near n (x n) i).le
  choose y hy using fun i => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (small i))
  have close (n) : dist (ξ n) (ofFamily 𝒰 y) ≤ 2 / 2 ^ n :=
    ((x n).2.dist_ofFamily_le (.of_forall fun i =>
      dist_le_of_le_geometric_two_of_tendsto (small i) (hy i) n) tendsto_const_nhds).2
  exact ⟨_, tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) close <|
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)⟩
noncomputable instance : ConeAdd (Ultralimit 𝒰 X) :=
  ⟨fun ξ η => ofFamily 𝒰 fun i => (ConeAdd.coneAdd (ξ.out i) (η.out i))⟩
theorem Represents.coneAdd (hx : Represents x ξ) (hy : Represents y η) :
    Represents (fun i => (ConeAdd.coneAdd (x i) (y i))) ((ConeAdd.coneAdd ξ η)) :=
  hx.map₂ (K := 1) hy (by simp [dist_coneAdd_coneAdd_le]) fun _ => coneAdd_zero 0
noncomputable instance : CatZeroCone (Ultralimit 𝒰 X) :=
  have out (ξ : Ultralimit 𝒰 X) := ξ.represents_out
  have inner (ξ η) := (out ξ).tendsto_inner (out η)
  have sum (ξ η) := (out ξ).coneAdd (out η)
  { inner_eq _ _ := rfl
    inner_smul_left a ξ η := tendsto_nhds_unique
      ((((out ξ).smul a).tendsto_inner (out η)).congr fun _ => inner_smul_left ..)
        ((inner ξ η).const_mul _)
    inner_add_inner_le ζ ξ η := le_of_tendsto_of_tendsto' ((inner ζ ξ).add (inner ζ η))
      ((out ζ).tendsto_inner (sum ξ η)) fun _ => inner_add_inner_le ..
    inner_coneAdd_self_le ξ η := le_of_tendsto_of_tendsto' ((sum ξ η).tendsto_inner (sum ξ η))
      (((inner ξ ξ).add (inner η η)).add ((inner ξ η).const_mul 2))
      fun _ => inner_coneAdd_self_le .. }
theorem Represents.tendsto_norm (hx : Represents x ξ) : Tendsto (fun i => ‖x i‖) 𝒰 (𝓝 ‖ξ‖) :=
  hx.tendsto_dist .zero
theorem isClosed_setOf_exists_represents {n : I → ℕ} (large : Tendsto n 𝒰 atTop) {E : Type*}
    [PseudoMetricSpace E] {S : ∀ i, X i → E → Prop} :
    IsClosed {q : Ultralimit 𝒰 X × E | ∃ x a,
      Represents x q.1 ∧ Tendsto a 𝒰 (𝓝 q.2) ∧ ∀ i, S i (x i) (a i)} := by
  refine isClosed_of_closure_subset fun (ξ, e) mem_closure => ?_
  let δ (i) := Metric.infDist (ξ.out i, e) {q | S i q.1 q.2}
  have δ_null : Tendsto δ 𝒰 (𝓝 0) := by
    refine tendsto_order.2 ⟨fun _ neg => .of_forall fun _ => neg.trans_le Metric.infDist_nonneg,
      fun ε pos => ?_⟩
    obtain ⟨⟨η, e'⟩, ⟨x, a, hx, ha, mem⟩, near⟩ := Metric.mem_closure_iff.1 mem_closure ε pos
    have distances :
        Tendsto (fun i => dist (ξ.out i, e) (x i, a i)) 𝒰 (𝓝 (dist (ξ, e) (η, e'))) :=
      (ξ.represents_out.tendsto_dist hx).max (tendsto_const_nhds.dist ha)
    filter_upwards [distances.eventually_lt_const near] with i lt
    exact (Metric.infDist_le_dist_of_mem (mem i)).trans_lt lt
  obtain ⟨_, x₀, a₀, -, -, mem₀⟩ := closure_nonempty_iff.1 ⟨_, mem_closure⟩
  let d (i) := δ i + 1 / (n i + 1)
  have d_null : Tendsto d 𝒰 (𝓝 0) := by
    simpa [d] using δ_null.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp large)
  have near (i) : ∃ q ∈ {q : X i × E | S i q.1 q.2}, dist (ξ.out i, e) q < d i :=
    (Metric.infDist_lt_iff ⟨(x₀ i, a₀ i), mem₀ i⟩).1
      (lt_add_of_pos_right _ (n i).one_div_pos_of_nat)
  choose q mem near using near
  simp only [Prod.dist_eq, max_lt_iff] at near
  exact ⟨_, _, ξ.represents_out.congr_dist (.of_forall fun i => (near i).1.le) d_null,
    tendsto_const_nhds.congr_dist
      (squeeze_zero (fun _ => dist_nonneg) (fun i => (near i).2.le) d_null), mem⟩
section Action
variable {G : Type*} [Monoid G] [∀ i, MulAction G (X i)] [∀ i, IsIsometricSMul G (X i)]
  [∀ i, SMulCommClass G ℝ≥0 (X i)]
theorem Represents.group_smul (hx : Represents x ξ) (g : G) :
    Represents (fun i => g • x i) (g • ξ) :=
  hx.map (fun i => (isometry_smul (X i) g).lipschitzWith) fun _ => group_smul_zero g
noncomputable instance : MulAction G (Ultralimit 𝒰 X) where
  one_smul ξ := (ξ.represents_out.group_smul 1).unique ξ.represents_out fun _ => one_smul ..
  mul_smul g h ξ := (ξ.represents_out.group_smul _).unique
    ((ξ.represents_out.group_smul h).group_smul g) fun _ => mul_smul ..
instance : IsIsometricSMul G (Ultralimit 𝒰 X) where
  isometry_smul g := .of_dist_eq fun ξ η => tendsto_nhds_unique
    ((ξ.represents_out.group_smul g).tendsto_dist (η.represents_out.group_smul g))
    (by simpa only [dist_smul] using ξ.represents_out.tendsto_dist η.represents_out)
instance : SMulCommClass G ℝ≥0 (Ultralimit 𝒰 X) where
  smul_comm g c ξ := ((ξ.represents_out.smul c).group_smul g).unique
    ((ξ.represents_out.group_smul g).smul c) fun _ => smul_comm ..
end Action
section Const
variable {Z : Type*} [CatZeroCone Z] (a : Z)
variable (𝒰) in
noncomputable def ofConst : Ultralimit 𝒰 fun _ => Z := ofFamily 𝒰 fun _ => a
theorem Represents.const : Represents (fun _ => a) (ofConst 𝒰 a) :=
  ⟨isBoundedUnder_const, rfl⟩
theorem isConeEmbedding_ofConst : IsConeEmbedding (ofConst 𝒰 : Z → _) :=
  ⟨fun a b => tendsto_nhds_unique
    ((Represents.const a).tendsto_inner (.const b)) tendsto_const_nhds⟩
theorem ofConst_group_smul {G : Type*} [Monoid G] [MulAction G Z] [IsIsometricSMul G Z]
    [SMulCommClass G ℝ≥0 Z] (g : G) : ofConst 𝒰 (g • a) = g • ofConst 𝒰 a :=
  ((Represents.const a).group_smul g).ofFamily_eq
end Const
end Ultralimit
end CatZeroCone
end

-- New.Foundations.Filtration.BusemannPairing
section
open Filter Topology
open scoped NNReal RealInnerProductSpace
section
namespace CatZeroCone
end CatZeroCone
open CatZeroCone
variable {X Y : Type*} [CatZeroCone X] [CatZeroCone Y] {ν : ℝ}
variable (X ν) in
structure CatZeroCone.BusemannPairing where
  pair : X → X → ℝ
  weight_nonneg : 0 ≤ ν
  inner_le : ∀ y x, ν * ⟪y, x⟫ ≤ pair y x
  smul_left : ∀ (t : ℝ≥0) y x, pair (t • y) x = t * pair y x
  four_points : ∀ y y' x x', pair y x - pair y' x - (pair y x' - pair y' x') ≤
    ν * (dist y y' ^ 2 / 2) + (ν * ((‖x‖ ^ 2 + ‖x'‖ ^ 2) / 2) - pair x x')
section
namespace CatZeroCone.BusemannPairing
end CatZeroCone.BusemannPairing
open CatZeroCone.BusemannPairing
variable (P : BusemannPairing X ν) (y y' x w x' : X)
@[simp] theorem CatZeroCone.BusemannPairing.zero_left : P.pair 0 x = 0 := by simpa using P.smul_left 0 0 x
theorem CatZeroCone.BusemannPairing.pair_le_mul_sq_add_sq : P.pair y x ≤ ν * ((‖y‖ ^ 2 + ‖x‖ ^ 2) / 2) := by
  simpa using P.four_points 0 0 y x
theorem CatZeroCone.BusemannPairing.pair_self : P.pair x x = ν * ‖x‖ ^ 2 :=
  le_antisymm (by simpa using P.pair_le_mul_sq_add_sq x x) (inner_self x ▸ P.inner_le x x)
theorem CatZeroCone.BusemannPairing.zero_right : P.pair y 0 = 0 := by
  refine le_antisymm (Real.nonpos_of_forall_two_mul_le_sq_mul (μ := ν * ‖y‖ ^ 2) fun t => ?_)
    (by simpa using P.inner_le y 0)
  have young := P.pair_le_mul_sq_add_sq (t • y) 0
  rw [smul_left, norm_smul, norm_zero] at young
  linarith
noncomputable def CatZeroCone.BusemannPairing.defect : ℝ := ν * ((‖x‖ ^ 2 + ‖x'‖ ^ 2) / 2) - P.pair x x'
theorem CatZeroCone.BusemannPairing.defect_nonneg : 0 ≤ P.defect x x' := sub_nonneg.2 (P.pair_le_mul_sq_add_sq x x')
theorem CatZeroCone.BusemannPairing.defect_le_dist_sq : 2 * P.defect x x' ≤ ν * dist x x' ^ 2 := by
  grw [defect, ← P.inner_le, dist_sq_eq]
  linarith
theorem CatZeroCone.BusemannPairing.sub_sub_le_sqrt :
    P.pair y x - P.pair y' x - (P.pair y x' - P.pair y' x') ≤
      dist y y' * √(ν * (2 * P.defect x x')) := by
  rw [Real.sqrt_mul P.weight_nonneg, ← mul_assoc]
  refine Real.le_mul_of_forall_two_mul_le_sq_add_sq (by positivity) (by positivity) fun t => ?_
  have scaled : t * (P.pair y x - P.pair y' x - (P.pair y x' - P.pair y' x')) ≤
      ν * ((t * dist y y') ^ 2 / 2) + P.defect x x' := by
    simpa only [mul_sub, ← smul_left, ← dist_smul_smul] using! P.four_points ..
  simp only [mul_pow, Real.sq_sqrt, P.weight_nonneg, mul_nonneg zero_le_two (defect_nonneg ..)]
  linarith
theorem CatZeroCone.BusemannPairing.sub_sub_le : P.pair y x - P.pair y' x - (P.pair y x' - P.pair y' x') ≤
    dist y y' * (ν * dist x x') := by
  have weight_nonneg := P.weight_nonneg
  grw [sub_sub_le_sqrt, defect_le_dist_sq, ← mul_assoc ν, ← sq, ← mul_pow,
    Real.sqrt_sq (by positivity)]
theorem CatZeroCone.BusemannPairing.pair_sub_pair_le_mul_dist_left : P.pair y x - P.pair y' x ≤ ν * ‖x‖ * dist y y' := by
  simpa [zero_right, norm_def, mul_comm] using P.sub_sub_le y y' x 0
theorem CatZeroCone.BusemannPairing.pair_sub_pair_le_mul_dist_right : P.pair y x - P.pair y x' ≤ ‖y‖ * (ν * dist x x') := by
  simpa [norm_def] using P.sub_sub_le y 0 x x'
theorem CatZeroCone.BusemannPairing.abs_pair_sub_le : |P.pair y x - P.pair y' x'| ≤
    ν * ‖x‖ * dist y y' + ‖y'‖ * (ν * dist x x') := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [P.pair_sub_pair_le_mul_dist_left y y' x, P.pair_sub_pair_le_mul_dist_right y' x x']
  · rw [dist_comm, dist_comm x]
    linarith [P.pair_sub_pair_le_mul_dist_left y' y x, P.pair_sub_pair_le_mul_dist_right y' x' x]
theorem CatZeroCone.BusemannPairing.continuous_pair : Continuous (P.pair · x) :=
  (LipschitzWith.of_le_add_mul' (ν * ‖x‖) fun y y' => by
    linarith [P.pair_sub_pair_le_mul_dist_left y y' x]).continuous
theorem CatZeroCone.BusemannPairing.abs_pair_le : |P.pair y x| ≤ ν * ‖x‖ * ‖y‖ := by
  simpa [norm_def y] using P.abs_pair_sub_le y 0 x x
theorem CatZeroCone.BusemannPairing.pair_coneAdd_le : P.pair ((ConeAdd.coneAdd y x)) x ≤ P.pair x x + ν * (⟪y, x⟫ + ‖y‖ ^ 2 / 2) := by
  grw [pair_self, pair_le_mul_sq_add_sq, norm_coneAdd_sq]
  exact le_of_eq (by ring)
variable {w x x'}
theorem CatZeroCone.BusemannPairing.pair_eq_of_defect_nonpos (h : P.defect x x' ≤ 0) : P.pair y x = P.pair y x' := by
  simpa [h.antisymm (P.defect_nonneg ..), ← le_antisymm_iff] using
    And.intro (P.sub_sub_le_sqrt y 0 x x') (P.sub_sub_le_sqrt 0 y x x')
theorem CatZeroCone.mul_inner_le_of_lipschitz (nonneg : 0 ≤ ν) {A B : ℝ}
    (lipschitz : ∀ t : ℝ≥0, A - t * B ≤ dist w (t • y) * (ν * ‖w‖)) (gain : ν * ‖w‖ ^ 2 ≤ A) :
    ν * ⟪w, y⟫ ≤ B := by
  refine sub_nonpos.1 (Real.nonpos_of_forall_two_mul_le_sq_mul (μ := ν * ‖y‖ ^ 2) fun t => ?_)
  have mixed := calc 2 * (A - t * B)
    _ ≤ ν * (2 * dist w (t • y) * ‖w‖) := by linarith [lipschitz t]
    _ ≤ ν * (dist w (t • y) ^ 2 + ‖w‖ ^ 2) := by grw [two_mul_le_add_sq]
  rw [dist_sq_eq, norm_smul, inner_smul_right] at mixed
  linarith
theorem CatZeroCone.BusemannPairing.pair_add_inner_le_pair_coneAdd_of_pair_le (exact : P.pair w x ≤ ν * ⟪w, x⟫) :
    P.pair y x + ν * ⟪w, y⟫ ≤ P.pair y ((ConeAdd.coneAdd x w)) := by
  let increase (y) := P.pair y ((ConeAdd.coneAdd x w)) - P.pair y x
  have lipschitz (t : ℝ≥0) := calc increase w - t * increase y
    _ = increase w - increase (t • y) := by simp only [increase, smul_left, mul_sub]
    _ ≤ dist w (t • y) * (ν * ‖w‖) := by
        grw [sub_sub_sub_comm, P.sub_sub_le, dist_comm _ x, dist_self_coneAdd]
  have gain := calc ν * ‖w‖ ^ 2
    _ = ν * ⟪w, (ConeAdd.coneAdd x w)⟫ - ν * ⟪w, x⟫ := by simp [coneAdd_comm x, inner_self_coneAdd, mul_add]
    _ ≤ increase w := sub_le_sub (P.inner_le ..) exact
  exact le_sub_iff_add_le'.1 (mul_inner_le_of_lipschitz y P.weight_nonneg lipschitz gain)
def CatZeroCone.BusemannPairing.excess (y x : X) : ℝ := P.pair y x - ν * ⟪y, x⟫
noncomputable def CatZeroCone.BusemannPairing.ofPoint (Ξ : X) : BusemannPairing X 1 where
  pair y x := ⟪y, (ConeAdd.coneAdd Ξ x)⟫ - ⟪y, Ξ⟫
  weight_nonneg := zero_le_one
  inner_le y x := by linarith [inner_add_inner_le y Ξ x]
  smul_left t y x := by simp only [inner_smul_left, mul_sub]
  four_points y y' x x' := by
    have cosines : dist ((ConeAdd.coneAdd Ξ x)) ((ConeAdd.coneAdd Ξ x')) ^ 2 ≤ ‖x'‖ ^ 2 + ‖x‖ ^ 2 - 2 * (⟪x, (ConeAdd.coneAdd Ξ x')⟫ - ⟪x, Ξ⟫) := by
      grw [dist_comm, dist_coneAdd_sq_le, dist_comm, dist_self_coneAdd]
    linarith [inner_sub_sub_add_le_dist_mul_dist y y' ((ConeAdd.coneAdd Ξ x)) ((ConeAdd.coneAdd Ξ x')),
      two_mul_le_add_sq (dist y y') (dist ((ConeAdd.coneAdd Ξ x)) ((ConeAdd.coneAdd Ξ x')))]
def CatZeroCone.BusemannPairing.comap {f : Y → X} (hf : IsNormPreservingContraction f) : BusemannPairing Y ν :=
  have weight_nonneg := P.weight_nonneg
  { pair y x := P.pair (f y) (f x)
    weight_nonneg
    inner_le y x := by grw [hf.inner_le_inner_map, P.inner_le]
    smul_left t y x := by rw [hf.map_smul, P.smul_left]
    four_points y y' x x' := by grw [P.four_points, hf.dist_le, hf.map_norm, hf.map_norm] }
open Ultralimit
variable {I : Type*} {𝒰 : Ultrafilter I} {Z : I → Type*} [∀ i, CatZeroCone (Z i)]
  (Q : ∀ i, BusemannPairing (Z i) ν) {u v : ∀ i, Z i} {ξ η : Ultralimit 𝒰 Z}
private theorem CatZeroCone.BusemannPairing.tendsto_limUnder_pair (hv : Represents v η) (hu : Represents u ξ) :
    Tendsto (fun i => (Q i).pair (v i) (u i)) 𝒰
      (𝓝 (limUnder 𝒰 fun i => (Q i).pair (η.out i) (ξ.out i))) := by
  have hξ := ξ.represents_out
  have hη := η.represents_out
  have bound : Tendsto (fun i => ν * ‖ξ.out i‖ * ‖η.out i‖) 𝒰 (𝓝 (ν * ‖ξ‖ * ‖η‖)) :=
    (hξ.tendsto_norm.const_mul ν).mul hη.tendsto_norm
  have limit : Tendsto (fun i => (Q i).pair (η.out i) (ξ.out i)) 𝒰 _ :=
    𝒰.tendsto_limUnder_of_norm_le
    ((bound.eventually_le_const (lt_add_one _)).mono fun i => (abs_pair_le ..).trans)
  have error : Tendsto (fun i => ν * ‖ξ.out i‖ * dist (η.out i) (v i) +
      ‖v i‖ * (ν * dist (ξ.out i) (u i))) 𝒰 (𝓝 0) := by
    simpa using ((hξ.tendsto_norm.const_mul ν).mul (hη.tendsto_dist hv)).add
      (hv.tendsto_norm.mul ((hξ.tendsto_dist hu).const_mul ν))
  exact limit.congr_dist (squeeze_zero (fun _ => abs_nonneg _) (fun _ => abs_pair_sub_le ..) error)
variable (𝒰) in
noncomputable def CatZeroCone.BusemannPairing.ultralimit : BusemannPairing (Ultralimit 𝒰 Z) ν :=
  have pair (η ξ : Ultralimit 𝒰 Z) := tendsto_limUnder_pair Q η.represents_out ξ.represents_out
  have inner (η ξ : Ultralimit 𝒰 Z) := η.represents_out.tendsto_inner ξ.represents_out
  have norm_sq (ξ : Ultralimit 𝒰 Z) := ξ.represents_out.tendsto_norm.pow 2
  have dist_sq (ξ η : Ultralimit 𝒰 Z) := (ξ.represents_out.tendsto_dist η.represents_out).pow 2
  { pair η ξ := limUnder 𝒰 fun i => (Q i).pair (η.out i) (ξ.out i)
    weight_nonneg := (nonempty_of_neBot (𝒰 : Filter I)).elim (Q · |>.weight_nonneg)
    inner_le η ξ := by
      exact le_of_tendsto_of_tendsto' ((inner η ξ).const_mul ν) (pair η ξ)
        fun i => (Q i).inner_le ..
    smul_left t η ξ := by
      refine tendsto_nhds_unique
        (tendsto_limUnder_pair Q (η.represents_out.smul t) ξ.represents_out) ?_
      simpa only [smul_left] using (pair η ξ).const_mul (t : ℝ)
    four_points η η' ξ ξ' := by
      refine le_of_tendsto_of_tendsto' (b := 𝒰) ?_ ?_ fun i =>
        (Q i).four_points (η.out i) (η'.out i) (ξ.out i) (ξ'.out i)
      all_goals apply_rules (transparency := .reducible)
        [Tendsto.add, Tendsto.sub, Tendsto.const_mul, Tendsto.div_const] }
theorem CatZeroCone.BusemannPairing.tendsto_pair (hv : Represents v η) (hu : Represents u ξ) :
    Tendsto (fun i => (Q i).pair (v i) (u i)) 𝒰 (𝓝 ((ultralimit 𝒰 Q).pair η ξ)) :=
  tendsto_limUnder_pair Q hv hu
end
end
end

-- Lib.Analysis.RealVariable.FilterMean
section
open Topology
namespace Filter
variable {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {μ : (ι → ℝ) →ₗ[ℝ] ℝ}
variable (l μ) in
structure IsGeneralizedLimit : Prop where
  mem_Icc {f a b} : (∀ᶠ i in l, f i ∈ Set.Icc a b) → μ f ∈ Set.Icc a b
theorem Eventually.boundedAtFilter {a b} (mem : ∀ᶠ i in l, f i ∈ Set.Icc a b) :
    l.BoundedAtFilter f :=
  .of_bound (max |a| |b|) <| mem.mono fun _ ⟨lower, upper⟩ => by
    simpa using abs_le_max_abs_abs lower upper
theorem BoundedAtFilter.exists_abs_le (hf : l.BoundedAtFilter f) : ∃ B, ∀ᶠ i in l, |f i| ≤ B := by
  simpa using Asymptotics.isBigO_iff.1 hf
namespace IsGeneralizedLimit
variable (hμ : l.IsGeneralizedLimit μ)
include hμ
theorem apply_eq_of_tendsto {a} (h : Tendsto f l (𝓝 a)) : μ f = a := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  rw [← Metric.mem_closedBall, Real.closedBall_eq_Icc]
  exact hμ.mem_Icc (h.eventually (Icc_mem_nhds (sub_lt_self a hε) (lt_add_of_pos_right a hε)))
theorem map_const (a) : μ (fun _ => a) = a := hμ.apply_eq_of_tendsto tendsto_const_nhds
theorem le_apply {a} (hf : l.BoundedAtFilter f) (le : ∀ᶠ i in l, a ≤ f i) : a ≤ μ f :=
  have ⟨_, bound⟩ := hf.exists_abs_le
  (hμ.mem_Icc ((le.and bound).mono fun _ => .imp_right le_of_abs_le)).1
theorem mono (hf : l.BoundedAtFilter f) (hg : l.BoundedAtFilter g) (le : f ≤ᶠ[l] g) :
    μ f ≤ μ g := by
  simpa using hμ.le_apply (f := g - f) (hg.sub hf) (le.mono fun _ => sub_nonneg.2)
theorem convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : E → ι → ℝ}
    (bounded : ∀ a, l.BoundedAtFilter (s a)) (convex : ∀ i, ConvexOn ℝ .univ (s · i)) :
    ConvexOn ℝ .univ fun a => μ (s a) := by
  refine ⟨convex_univ, fun a _ b _ θ θ' hθ hθ' sum => ?_⟩
  rw [← map_smul, ← map_smul, ← map_add]
  exact hμ.mono (bounded _) (((bounded a).smul θ).add ((bounded b).smul θ'))
    (.of_forall fun i => (convex i).2 trivial trivial hθ hθ' sum)
end IsGeneralizedLimit
theorem exists_isGeneralizedLimit_eq (ν : (boundedFilterSubmodule ℝ (β := ℝ) l) →+ ℝ)
    (mem_Icc : ∀ f a b, (∀ᶠ i in l, f.1 i ∈ Set.Icc a b) → ν f ∈ Set.Icc a b) :
    ∃ μ, l.IsGeneralizedLimit μ ∧ (μ ·.1) = ν := by
  have homogeneous (t : ℝ) (f : (boundedFilterSubmodule ℝ (β := ℝ) l)) : ν (t • f) = t * ν f := by
    obtain ⟨B, hB⟩ := f.2.exists_abs_le
    let line : ℝ →+ ℝ := .mk' (ν <| · • f) (by simp [add_smul])
    have small (s : ℝ) : ∀ᶠ i in l, |s * f.1 i| ≤ B * |s| :=
      hB.mono fun i hi => by grw [abs_mul, hi, mul_comm]
    have continuous := AddMonoidHomClass.continuous_of_bound line B fun s =>
      abs_le.2 (mem_Icc _ _ _ ((small s).mono fun _ => abs_le.1))
    simpa [line] using map_real_smul line continuous t 1
  obtain ⟨μ, extension⟩ := ({ ν with map_smul' := homogeneous } : (boundedFilterSubmodule ℝ (β := ℝ) l) →ₗ[ℝ] ℝ).exists_extend
  have eq : (μ ·.1) = ν := funext fun f => congr($extension f)
  rw [← eq] at mem_Icc
  exact ⟨μ, ⟨fun mem => mem_Icc ⟨_, mem.boundedAtFilter⟩ _ _ mem⟩, eq⟩
theorem exists_isGeneralizedLimit_nonneg_invariant {A : Type*} {T : A → ι → ι}
    (comm : ∀ a a', (T a).Commute (T a')) (keeps : ∀ a, Tendsto (T a) l l)
    (C : AddSubmonoid (ι → ℝ)) (closed : ∀ a, ∀ c ∈ C, c ∘ T a ∈ C)
    {b : ℝ} (hC : ∀ c ∈ C, ∃ᶠ i in l, b ≤ c i) :
    ∃ μ, l.IsGeneralizedLimit μ ∧ (∀ c ∈ C, l.BoundedAtFilter c → 0 ≤ μ c) ∧
      ∀ a f, l.BoundedAtFilter f → μ (f ∘ T a) = μ f := by
  let R (f g : (boundedFilterSubmodule ℝ (β := ℝ) l)) (x : ℝ) := ∃ c ∈ C, ∀ᶠ i in l, g.1 i + c i ≤ f.1 i + x
  have of_le {f g : (boundedFilterSubmodule ℝ (β := ℝ) l)} {x} (le : ∀ᶠ i in l, g.1 i ≤ f.1 i + x) : R f g x :=
    ⟨0, zero_mem _, by simpa⟩
  have prices : IsPriceList R := by
    constructor
    case trans =>
      rintro f g h x y ⟨c, hc, le⟩ ⟨c', hc', le'⟩
      exact ⟨c + c', add_mem hc hc', (le.and le').mono fun i le => by simp; linarith⟩
    case add_right =>
      rintro f g x ⟨c, hc, le⟩ e
      exact ⟨c, hc, le.mono fun i le => by simp; linarith⟩
    case add_right_comm => exact fun _ _ _ => of_le (by simp [add_right_comm])
    case zero_add => exact fun _ => ⟨of_le (by simp), of_le (by simp)⟩
    case exists_price =>
      exact fun f g => (g - f).2.exists_abs_le.imp fun B hB =>
        of_le (hB.mono fun i hi => sub_le_iff_le_add'.1 (le_of_abs_le hi))
    case bddBelow =>
      refine ⟨b, fun x ⟨c, hc, le⟩ => ?_⟩
      obtain ⟨i, ge, le : 0 + c i ≤ 0 + x⟩ := ((hC c hc).and_eventually le).exists
      linarith
  let pull (a) (f : (boundedFilterSubmodule ℝ (β := ℝ) l)) : (boundedFilterSubmodule ℝ (β := ℝ) l) := ⟨f.1 ∘ T a, f.2.comp_tendsto (keeps a)⟩
  have kept (a) {f g x} : R f g x → R (pull a f) (pull a g) x :=
    fun ⟨c, hc, le⟩ => ⟨c ∘ T a, closed a c hc, (keeps a).eventually le⟩
  have commute (a a') : (pull a).Commute (pull a') :=
    fun f => Subtype.ext (congrArg (f.1 ∘ ·) (comm a' a).comp_eq)
  have maps (a) : ∀ ν ∈ additiveValues R, ν ∘ pull a ∈ additiveValues R :=
    fun ν hν => comp_mem_additiveValues hν rfl (fun _ _ => rfl) fun _ _ _ => kept a
  obtain ⟨ν, ⟨hν, additive⟩, fixed⟩ := prices.isCompact_additiveValues.exists_forall_comp_eq
    convex_additiveValues prices.additiveValues_nonempty commute maps
  have mem_Icc (f a b) (mem : ∀ᶠ i in l, f.1 i ∈ Set.Icc a b) : ν f ∈ Set.Icc a b := by
    constructor
    · simpa [hν.1] using hν.2 f 0 (-a) (of_le (mem.mono (by simp +contextual)))
    · simpa [hν.1] using hν.2 0 f b (of_le (mem.mono (by simp +contextual)))
  obtain ⟨μ, limit, rfl : _ = ν⟩ := exists_isGeneralizedLimit_eq (.mk' ν additive) mem_Icc
  refine ⟨μ, limit, fun c hc bounded => ?_, fun a f bounded => congrFun (fixed a) ⟨f, bounded⟩⟩
  simpa using hν.2 ⟨c, bounded⟩ 0 0 ⟨c, hc, by simp⟩
end Filter
end

-- Lib.CommAlg.TorsionReduction
section
open Finset IsLocalRing
namespace Ideal
variable {R : Type*} [CommRing R] (𝔞 : Ideal R) (ι : Type*) [Fintype ι]
def firstOrderAdditive : Subalgebra R (Finset ι → R) where
  carrier := {F | (∀ T, F T - F ∅ ∈ 𝔞) ∧ ∑ i, (F {i} - F ∅) - (F univ - F ∅) ∈ 𝔞 * 𝔞}
  algebraMap_mem' c := (by simp); add_mem' := fun ⟨const, additive⟩ ⟨const', additive'⟩ ↦ by
    simp only [Set.mem_ofPred, Pi.add_apply, add_sub_add_comm, sum_add_distrib]
    exact ⟨fun T ↦ add_mem (const T) (const' T), add_mem additive additive'⟩
  mul_mem' := fun {F G} ⟨const, additive⟩ ⟨const', additive'⟩ ↦ by
    refine ⟨fun T ↦ 𝔞.mul_sub_mul_mem (const T) (const' T), ?_⟩
    have leibniz (T) : F T * G T - F ∅ * G ∅ =
        F ∅ * (G T - G ∅) + G ∅ * (F T - F ∅) + (F T - F ∅) * (G T - G ∅) := by ring
    have small (T) : (F T - F ∅) * (G T - G ∅) ∈ 𝔞 * 𝔞 := mul_mem_mul (const T) (const' T)
    simp only [Pi.mul_apply, leibniz, sum_add_distrib, add_sub_add_comm, ← mul_sum, ← mul_sub]
    exact add_mem (add_mem (mul_mem_left _ _ additive') (mul_mem_left _ _ additive))
      (sub_mem ((𝔞 * 𝔞).sum_mem fun i _ ↦ small _) (small _))
theorem isLocalRing_firstOrderAdditive [IsLocalRing R] (le : 𝔞 ≤ maximalIdeal R) :
    IsLocalRing (𝔞.firstOrderAdditive ι) := by
  let A := 𝔞.firstOrderAdditive ι
  have : Algebra.IsIntegral A (Finset ι → R) := .tower_top R
  let eval := (Pi.evalRingHom _ ∅).comp A.val.toRingHom
  have : IsLocalHom eval := .mk fun x origin ↦ by
    refine .of_map (algebraMap A (Finset ι → R)) x (Pi.isUnit_iff.2 fun T ↦ ?_)
    by_contra nonunit
    exact ((maximalIdeal R).sub_mem_iff_right nonunit).1 (le (x.prop.left T)) origin
  exact eval.domain_isLocalRing
end Ideal
namespace Valuation
variable {K G κ I : Type} {Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) [Fintype κ]
def IsDefinedOver (A : Subalgebra v.valuationSubring (I → v.valuationSubring)) (f : I → (MulAction.orbitRel.Quotient Kˣ (κ → K))) : Prop :=
  ∃ s : κ → A, (∀ T, ⟦fun c ↦ ((s c).1 T : K)⟧ = f T) ∧ ∃ c, IsUnit (s c)
variable {v} {A : Subalgebra v.valuationSubring (I → v.valuationSubring)}
theorem isUnit_iff_apply [IsLocalRing A] (o : I) (x : A) : IsUnit x ↔ IsUnit (x.1 o) := by
  let eval := (Pi.evalRingHom _ o).comp A.val.toRingHom
  have : IsLocalHom eval := .of_surjective _ fun y ↦ ⟨algebraMap v.valuationSubring A y, rfl⟩
  exact (isUnit_map_iff eval x).symm
theorem isDefinedOver_iff [IsLocalRing A] (o : I) {f : I → κ → K} :
    v.IsDefinedOver A (⟦f ·⟧) ↔ ∃ (s : κ → A) (μ : I → K),
      (∀ T c, ((s c).1 T : K) = μ T * f T c) ∧ v (μ o) * maxValue v (f o) = 1 := by
  refine exists_congr fun s ↦ ?_
  let value (T c) : K := (s c).1 T
  have primitive : (∃ c, IsUnit (s c)) ↔ maxValue v (value o) = 1 := by
    have integral (c) : v (value o c) ≤ 1 := ((s c).1 o).2
    have unit (c) : IsUnit (s c) ↔ v (value o c) = 1 :=
      (isUnit_iff_apply o _).trans (valuationSubring.integers v).isUnit_iff_valuation_eq_one
    simp [unit, maxValue, le_antisymm_iff, integral, Finset.le_sup_iff, bot_eq_zero]
  constructor
  · intro ⟨represents, unit⟩
    choose μ _ (scaled : ∀ T, value T = μ T • f T) using
      fun T ↦ Units.mk_eq_mk_iff.1 (represents T)
    exact ⟨μ, fun T ↦ congrFun (scaled T), by rwa [← maxValue_smul, ← scaled, ← primitive]⟩
  · intro ⟨μ, entries, one⟩
    have scaled (T) : value T = μ T • f T := funext (entries T)
    obtain ⟨c, unit⟩ : ∃ c, IsUnit (s c) := by rwa [primitive, scaled, maxValue_smul]
    have ne (T) : μ T * f T c ≠ 0 := by
      simpa [← entries] using ((isUnit_iff_apply T _).1 unit).ne_zero
    exact ⟨fun T ↦ Units.mk_eq_mk_iff.2 ⟨_, left_ne_zero_of_mul (ne T), scaled T⟩, c, unit⟩
omit [Fintype κ] in
theorem IsDefinedOver.exists_apply_eq [IsLocalRing A] {f : I → (MulAction.orbitRel.Quotient Kˣ (κ → K))} (hf : v.IsDefinedOver A f) {j o}
    {w : κ → v.valuationSubring} (w_one : w j = 1) (hw : ⟦fun c ↦ (w c : K)⟧ = f o) (k) : ∃ F : A,
      ∀ (T) {z : κ → v.valuationSubring}, z j = 1 → ⟦fun c ↦ (z c : K)⟧ = f T → F.1 T = z k := by
  obtain ⟨s, represents, c, unit_c⟩ := hf
  have multiple_of {T} {z : κ → v.valuationSubring} (one : z j = 1) (hz : ⟦fun c ↦ (z c : K)⟧ = f T) (c) :
      (s c).1 T = (s j).1 T * z c := by
    obtain ⟨μ, -, scaled⟩ := Units.mk_eq_mk_iff.1 ((represents T).trans hz.symm)
    have entry (c) : ((s c).1 T : K) = μ * z c := congrFun scaled c
    exact Subtype.ext (by simp [entry, one])
  have unit_j : IsUnit (s j) := by
    rw [isUnit_iff_apply o] at unit_c ⊢
    exact isUnit_of_dvd_unit ⟨w c, multiple_of w_one hw c⟩ unit_c
  obtain ⟨F, quotient : s k = s j * F⟩ := unit_j.dvd
  exact ⟨F, fun T _ one hz ↦ ((isUnit_iff_apply T _).1 unit_j).mul_left_cancel
    (by simp [← multiple_of one hz, quotient])⟩
variable [Nonempty κ]
theorem SameReduction.eq_of_torsion [AddCommGroup G] {U : G → (MulAction.orbitRel.Quotient Kˣ (κ → K))} {g h : G} {x y : κ → K}
    (same : v.SameReduction x y) (hx : ⟦x⟧ = U g) (hy : ⟦y⟧ = U h)
    (sub : ∀ {I : Type} [Nonempty I] {A : Subalgebra v.valuationSubring (I → v.valuationSubring)} [IsLocalRing A] {f f' : I → G},
      v.IsDefinedOver A (U ∘ f) → v.IsDefinedOver A (U ∘ f') → v.IsDefinedOver A (U ∘ (f - f')))
    {n : ℕ} (unit : v n = 1) (period : U (g + n • (h - g)) = U g) : U h = U g := by
  classical
  obtain ⟨j, largest⟩ := exists_eq_maxValue v x
  have minor (c) : v (x j * y c - x c * y j) < v (x j * y j) := by
    simpa [largest, same.eq_maxValue largest] using sameReduction_iff_minor_lt.1 same j c
  have ⟨x_ne, y_ne⟩ : x j ≠ 0 ∧ y j ≠ 0 := by simpa using (minor j).ne_zero
  have close (c) : v (y c / y j - x c / x j) < 1 := by
    simpa [div_sub_div, div_lt_one₀, zero_lt_iff, mul_comm, x_ne, y_ne] using minor c
  let p (c) : v.valuationSubring := ⟨y c / y j, (eq_maxValue_iff y_ne).1 (same.eq_maxValue largest) c⟩
  let q (c) : v.valuationSubring := ⟨x c / x j, (eq_maxValue_iff x_ne).1 largest c⟩
  have ⟨p_one, q_one⟩ : p j = 1 ∧ q j = 1 := by simp [Subtype.ext_iff, p, q, x_ne, y_ne]
  have affine {z : κ → K} (ne : z j ≠ 0) : (⟦(z · / z j)⟧ : (MulAction.orbitRel.Quotient Kˣ (κ → K))) = ⟦z⟧ :=
    Units.mk_eq_mk_iff.2 (.div ne)
  have hp : ⟦fun c ↦ (p c : K)⟧ = U h := (affine y_ne).trans hy
  have hq : ⟦fun c ↦ (q c : K)⟧ = U g := (affine x_ne).trans hx
  let 𝔞 := Ideal.span (.range (p - q))
  have le_iff {𝔟} : 𝔞 ≤ 𝔟 ↔ ∀ c, p c - q c ∈ 𝔟 := Ideal.span_le.trans Set.range_subset_iff
  have proper : 𝔞 ≤ maximalIdeal v.valuationSubring :=
    le_iff.2 fun c ↦ v.mem_maximalIdeal_iff.2 (close c)
  suffices square : 𝔞 ≤ 𝔞 * 𝔞 by
    have zero : 𝔞 = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson 𝔞 𝔞
      (Submodule.fg_span (Set.finite_range _)) square (by rwa [ringJacobson_eq_maximalIdeal])
    have eq : p = q := funext fun c ↦ sub_eq_zero.1 (le_iff.1 zero.le c)
    rw [← hp, ← hq, eq]
  refine le_iff.2 fun k ↦ ?_
  let A := 𝔞.firstOrderAdditive (Fin n)
  have : IsLocalRing A := 𝔞.isLocalRing_firstOrderAdditive _ proper
  have constant : v.IsDefinedOver A (U ∘ fun _ ↦ g) :=
    ⟨fun c ↦ algebraMap v.valuationSubring A (q c), fun _ ↦ hq, j, by simp [q_one]⟩
  let Λ : AddSubgroup (Finset (Fin n) → G) := .ofSub {f | v.IsDefinedOver A (U ∘ f)}
    ⟨_, constant⟩ fun f hf f' hf' ↦ sub_eq_add_neg f f' ▸ sub hf hf'
  let jump (i : Fin n) (T : Finset (Fin n)) := if i ∈ T then h else g
  have jump_mem (i) : jump i ∈ Λ := by
    have additive (c) : (if i ∈ · then p c else q c) ∈ A :=
      ⟨by simp [ite_sub, apply_ite (· ∈ 𝔞), le_iff.1 le_rfl], by simp [ite_sub, -sum_sub_distrib]⟩
    refine ⟨fun c ↦ ⟨_, additive c⟩, fun T ↦ ?_, j, (isUnit_iff_apply ∅ _).2 (by simp [q_one])⟩
    by_cases hT : i ∈ T <;> simp [jump, hT, hp, hq]
  have mem : (g + #· • (h - g)) ∈ Λ := by
    convert Λ.add_mem constant
      (sum_mem fun i (_ : i ∈ univ) ↦ Λ.sub_mem (jump_mem i) constant) using 2
    simp [jump, ite_sub, -sum_sub_distrib, smul_sub]
  obtain ⟨F, values⟩ := IsDefinedOver.exists_apply_eq mem (o := ∅) q_one (by simpa) k
  have empty : F.1 ∅ = q k := values ∅ q_one (by simpa)
  have full : F.1 univ = q k := values univ q_one (by simpa [period])
  have edge (i) : F.1 {i} = p k := values {i} p_one (by simpa)
  have additive : n * (p k - q k) ∈ 𝔞 * 𝔞 := by
    simpa [empty, full, edge, mul_sub] using F.prop.right
  rwa [Ideal.unit_mul_mem_iff_mem _ ((valuationSubring.integers v).isUnit_of_one' unit)] at additive
end Valuation
end
