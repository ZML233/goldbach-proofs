import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M011
import Conjectures.Erdos.MerelAllDimensions.M036

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Foundations.Filtration.Split
section
open Filter Set MetricLattice CatZeroCone
open scoped RealInnerProductSpace
variable {L : Type*} [CompleteMetricLattice L] {x y z : RealFiltration L}
def Sublattice.IsDistributive {L : Type*} [Lattice L] (D : Sublattice L) : Prop :=
  ∀ A ∈ D, ∀ B ∈ D, ∀ C ∈ D, A ⊓ (B ⊔ C) = A ⊓ B ⊔ A ⊓ C
open RealFiltration in
theorem CatZeroCone.IsFlat.exists_isDistributive {K : Set (RealFiltration L)} (hK : IsFlat K) :
    ∃ D : Sublattice L, D.IsDistributive ∧ IsFlat {x : RealFiltration L | x.StepsIn D} ∧
      ∀ x ∈ K, x.StepsIn D := by
  obtain ⟨M, sub, flat, mem_iff⟩ := hK.exists_maximal
  have steps {x} : x ∈ M ↔ ∀ a, indicator (x.step a) ∈ M := by
    simp only [mem_iff x, mem_iff (indicator _), splits_iff_forall_step (x := x)]
    grind
  have sum (S T : L) : ((ConeAdd.coneAdd (indicator S) (indicator T))).step 1 = S ⊔ T ∧
      ((ConeAdd.coneAdd (indicator S) (indicator T))).step 2 = S ⊓ T := by
    norm_num [indicator_coneAdd_indicator, step_sup, step_smul two_ne_zero, step_indicator]
  let D : Sublattice L :=
    { carrier := {S | indicator S ∈ M}
      supClosed' S hS T hT := (sum S T).1 ▸ steps.1 (flat.coneAdd_mem hS hT) _
      infClosed' S hS T hT := (sum S T).2 ▸ steps.1 (flat.coneAdd_mem hS hT) _ }
  have eq : {x | x.StepsIn D} = M := Set.ext fun _ => steps.symm
  refine ⟨D, fun S hS T hT U hU => ?_, by rwa [eq], fun x hx => steps.1 (sub hx)⟩
  have law := inf_step_coneAdd_le (flat.additive hS hT hU) (1 / 2) (1 / 2)
  norm_num [sum, step_indicator] at law
  exact law.antisymm le_inf_sup
namespace RealFiltration
variable (L) in
structure Splitting where
  up : RealFiltration L
  down : RealFiltration L
  isOpposite : IsOpposite up down
theorem Splitting.ext  {x y : Splitting L}
    (hp0 : x.up = y.up) (hp1 : x.down = y.down) : x = y := by
  cases x
  cases y
  cases hp0
  cases hp1
  rfl
namespace Splitting
variable (n : Splitting L)
abbrev Splits (z : RealFiltration L) : Prop := CatZeroCone.Splits n.up n.down z
noncomputable def below (a : ℝ) : L := ⨆ b ∈ Ioi (-a), n.down.step b
theorem below_mono : Monotone n.below := fun _ _ le => biSup_mono (Ioi_subset_Ioi (neg_le_neg le))
theorem disjoint_step_below (a : ℝ) : Disjoint (n.up.step a) (n.below a) := by
  refine disjoint_iff_inf_le.2 <|
    le_of_tendsto (tendsto_const_nhds.inf_nhds (n.down.tendsto_step_nhdsGT (-a))) ?_
  filter_upwards [self_mem_nhdsWithin] with b (lt : -a < b)
  have le := n.up.step_inf_step_le_step_coneAdd n.down a b
  rwa [n.isOpposite, step_zero, ite_eq_right (by linarith)] at le
def shift (c : ℝ) : Splitting L where
  up := n.up.shift c
  down := n.down.shift (-c)
  isOpposite := by
    rw [IsOpposite, shift_coneAdd_shift, n.isOpposite, add_neg_cancel, shift_zero]
variable {n}
theorem shift_splits_iff {c : ℝ} : (n.shift c).Splits x ↔ n.Splits x := by
  simp [Splitting.Splits, CatZeroCone.Splits, shift, shift_coneAdd_shift,
    inner_shift, add_add_add_comm]
theorem Splits.step_le_inf_sup_inf (h : n.Splits z) (c a : ℝ) :
    z.step c ≤ z.step c ⊓ n.up.step a ⊔ z.step c ⊓ n.below a := by
  set S := z.step c
  have sum : (ConeAdd.coneAdd n.up n.down) = 0 := n.isOpposite
  have le (t) (lt : t < a) : S ≤ S ⊓ n.up.step t ⊔ S ⊓ n.below a :=
    calc S ≤ S ⊓ n.up.step t ⊔ S ⊓ n.down.step (-t) := by
          simpa [sum, step_zero] using
            inf_step_coneAdd_le (splits_iff_forall_step.1 h c) t (-t)
      _ ≤ _ := by grw [below, ← le_biSup n.down.step (show -t ∈ Ioi (-a) by simpa)]
  exact ge_of_tendsto ((tendsto_const_nhds.inf_nhds (n.up.continuousWithinAt_step a)).sup_nhds
    tendsto_const_nhds) (eventually_nhdsWithin_of_forall le)
theorem Splits.shift (h : n.Splits x) (c : ℝ) : n.Splits (x.shift c) :=
  splits_iff_forall_step.2 fun _ => splits_iff_forall_step.1 h _
end Splitting
end RealFiltration
end

-- New.Foundations.Filtration.FiltrationPairing
section
open Filter Topology RealFiltration CatZeroCone.Ultralimit CatZeroCone
open scoped NNReal RealInnerProductSpace
structure FiltrationPairing (L : Type*) [CompleteMetricLattice L] (ν : ℝ) extends
    BusemannPairing (RealFiltration L) ν where
  eq_lovasz : ∀ {y}, y.IsFinite → ∀ x, pair y x = y.lovasz fun T => pair (indicator T) x
  monotone_sub : ∀ {x x'}, x ≤ x' → Monotone fun y => pair y x' - pair y x
section
namespace FiltrationPairing
end FiltrationPairing
open FiltrationPairing
variable {L : Type*} [CompleteMetricLattice L] {ν : ℝ} (P : FiltrationPairing L ν)
    (x y : RealFiltration L)
  (c : ℝ)
@[simp] theorem FiltrationPairing.pair_indicator_bot : P.pair (indicator ⊥) x = 0 := P.zero_left x
theorem FiltrationPairing.shift_left : P.pair (y.shift c) x = P.pair y x + c * P.pair (indicator ⊤) x := by
  have continuous : Continuous (RealFiltration.shift (L := L) · c) := by
    simp only [← coneAdd_const]
    exact continuous_id.coneAdd continuous_const
  refine dense_isFinite.induction (fun y hy => ?_) (isClosed_eq
    ((P.continuous_pair x).comp continuous) ((P.continuous_pair x).add continuous_const)) y
  rw [P.eq_lovasz (hy.shift c), P.eq_lovasz hy, lovasz_shift _ (hy.integrable_sub _),
    pair_indicator_bot, sub_zero]
@[simp] theorem FiltrationPairing.pair_indicator_top : P.pair (indicator ⊤) x = ν * x.mean := by
  have le (c : ℝ) : ν * (c * x.mean) ≤ c * P.pair (indicator ⊤) x := by
    simpa [inner_comm (const c), inner_const_right] using
      (P.inner_le (const c) x).trans_eq (P.shift_left x 0 c)
  linarith [le 1, le (-1)]
theorem FiltrationPairing.shift_right : P.pair y (x.shift c) = P.pair y x + c * (ν * y.mean) := by
  have constant (x c) : P.pair (const c) x = ν * ⟪const c, x⟫ := by
    rw [inner_comm, inner_const_right, const, shift_left, P.zero_left, pair_indicator_top]
    ring
  have le (x c) : P.pair y x + ν * (c * y.mean) ≤ P.pair y (x.shift c) := by
    simpa only [coneAdd_const, inner_comm (const c), inner_const_right] using
      P.pair_add_inner_le_pair_coneAdd_of_pair_le y (constant x c).le
  have back := le (x.shift c) (-c)
  rw [x.shift_shift, add_neg_cancel, x.shift_zero] at back
  linarith [le x c]
noncomputable def FiltrationPairing.scale (e : ℝ≥0) {c ν' : ℝ} (hc : 0 ≤ c) (weight : ν' = c * e * ν) :
    FiltrationPairing L ν' where
  pair y x := c * P.pair y (e • x)
  weight_nonneg := weight ▸ by positivity [P.weight_nonneg]
  inner_le y x := by
    grw [← P.inner_le, CatZeroCone.inner_smul_right, weight, mul_left_comm ν, mul_assoc,
      mul_assoc]
  smul_left t y x := by rw [P.smul_left, mul_left_comm]
  four_points y y' x x' := by
    obtain rfl | pos := eq_zero_or_pos e
    · simp [BusemannPairing.zero_right, weight]
    have law := P.four_points (e • y) (e • y') (e • x) (e • x')
    simp only [P.smul_left, dist_smul_smul, CatZeroCone.norm_smul] at law
    refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 pos)
    rw [weight]
    linear_combination c * law
  eq_lovasz hy x := by simp only [lovasz_const_mul, ← P.eq_lovasz hy]
  monotone_sub le := by
    simpa only [mul_sub] using! (P.monotone_sub (smul_le_smul_of_le e le)).const_mul hc
section
variable {q : ℕ → ℝ≥0} (pos : ∀ i, 0 < q i)
noncomputable def FiltrationPairing.atScales : BusemannPairing (Ultrapower (RealFiltration L)) ν :=
  .ultralimit _ fun i =>
    (P.scale (q i) (inv_nonneg.2 (q i).2) (by simp [(pos i).ne'])).toBusemannPairing
theorem FiltrationPairing.tendsto_atScales {x y : ℕ → RealFiltration L} {ξ η} (hy : Represents y η)
    (hx : Represents x ξ) :
    Tendsto (fun i => P.pair (y i) (q i • x i) / q i) (hyperfilter ℕ)
      (𝓝 ((P.atScales pos).pair η ξ)) := by
  simpa only [div_eq_inv_mul] using! BusemannPairing.tendsto_pair _ hy hx
variable {P} in
theorem FiltrationPairing.atScales_mapUltralimit {L' : Type*} [CompleteMetricLattice L'] {P' : FiltrationPairing L' ν}
    {f : MetricLatticeHom L L'} (eq : ∀ y x, P'.pair (y.map f) (x.map f) = P.pair y x) (η ξ) :
    (P'.atScales pos).pair (f.mapUltralimit η) (f.mapUltralimit ξ) = (P.atScales pos).pair η ξ := by
  have out (ξ : Ultrapower (RealFiltration L)) := ξ.represents_out
  refine tendsto_nhds_unique (P'.tendsto_atScales pos (f.represents_mapUltralimit (out η))
    (f.represents_mapUltralimit (out ξ))) ?_
  simpa only [← RealFiltration.map_smul, eq] using P.tendsto_atScales pos (out η) (out ξ)
end
open Finset in
noncomputable def FiltrationPairing.sum {ι : Type*} (s : Finset ι) {μ : ι → ℝ} (P : ∀ i, FiltrationPairing L (μ i))
    (hν : ν = ∑ i ∈ s, μ i) : FiltrationPairing L ν where
  pair y x := ∑ i ∈ s, (P i).pair y x
  weight_nonneg := hν ▸ sum_nonneg fun i _ => (P i).weight_nonneg
  inner_le y x := by simpa only [hν, sum_mul] using sum_le_sum fun i _ => (P i).inner_le y x
  smul_left t y x := by simp only [BusemannPairing.smul_left, mul_sum]
  four_points y y' x x' := by
    simpa only [hν, ← sum_mul, ← mul_sum, sum_sub_distrib, sum_add_distrib] using
      sum_le_sum fun i _ => (P i).four_points y y' x x'
  eq_lovasz hy x :=
    (sum_congr rfl fun i _ => (P i).eq_lovasz hy x).trans (hy.lovasz_sum ..).symm
  monotone_sub le _ _ h := by
    simpa only [sum_sub_distrib] using! sum_le_sum fun i _ => (P i).monotone_sub le h
variable {L' : ℕ+ → Type*} [∀ n, CompleteMetricLattice (L' n)]
  (f : ∀ n, MetricLatticeHom L (L' n)) (Ξ : ∀ n, RealFiltration (L' n))
noncomputable def FiltrationPairing.ofTower : FiltrationPairing L 1 :=
  let Q (n) := (BusemannPairing.ofPoint (Ξ n)).comap (isNormPreservingContraction_map (f n))
  let P := (BusemannPairing.ultralimit (hyperfilter ℕ+) Q).comap
    isConeEmbedding_ofConst.isNormPreservingContraction
  have pair (y x) : Tendsto (Q · |>.pair y x) (hyperfilter ℕ+) (𝓝 (P.pair y x)) :=
    BusemannPairing.tendsto_pair _ (.const y) (.const x)
  { toBusemannPairing := P
    eq_lovasz {y} hy x := by
      have level (n) : (Q n).pair y x = lovasz (fun S => (Q n).pair (indicator S) x) y := by
        simpa only [lovasz_map, ← RealFiltration.map_indicator] using!
          inner_sub_inner_eq_lovasz (y.map (f n)) ((ConeAdd.coneAdd (Ξ n) (x.map (f n)))) (Ξ n)
      have limit := (hy.continuous_lovasz.tendsto _).comp
        (tendsto_pi_nhds.2 fun S => pair (indicator S) x)
      exact tendsto_nhds_unique ((pair y x).congr level) limit
    monotone_sub {x x'} le := by
      have level (n) : Monotone fun y => (Q n).pair y x' - (Q n).pair y x := by
        simpa only [Q, BusemannPairing.comap, BusemannPairing.ofPoint, sub_sub_sub_cancel_right]
          using! (monotone_inner_sub (coneAdd_mono le_rfl (map_mono _ le))).comp (map_mono _)
      exact monotone_of_frequently_monotone_of_tendsto (.of_forall level)
        fun _ => (pair ..).sub (pair ..) }
theorem FiltrationPairing.tendsto_ofTower :
    Tendsto (fun n => ⟪y.map (f n), (ConeAdd.coneAdd (Ξ n) (x.map (f n)))⟫ - ⟪y.map (f n), Ξ n⟫) (hyperfilter ℕ+)
      (𝓝 ((ofTower f Ξ).pair y x)) :=
  BusemannPairing.tendsto_pair _ (.const y) (.const x)
theorem PNat.tendsto_hyperfilter_atTop : Tendsto PNat.val (hyperfilter ℕ+) atTop := by
  simpa only [Nat.cofinite_eq_atTop] using
    PNat.coe_injective.tendsto_cofinite.mono_left hyperfilter_le_cofinite
variable {f} in
theorem FiltrationPairing.tendsto_ofTower_indicator {S} {A : ∀ n, L' n} {C : ℝ}
    (near : ∀ n : ℕ+, n * dist (f n S) (A n) ≤ C) :
    Tendsto (fun n => ⟪indicator (A n), (ConeAdd.coneAdd (Ξ n) (x.map (f n)))⟫ - ⟪indicator (A n), Ξ n⟫)
      (hyperfilter ℕ+) (𝓝 ((ofTower f Ξ).pair (indicator S) x)) := by
  let b (n y) := (BusemannPairing.ofPoint (Ξ n)).pair y (x.map (f n))
  have error (n : ℕ+) := calc |b n ((indicator S).map (f n)) - b n (indicator (A n))|
    _ ≤ ‖x‖ * √(dist (f n S) (A n)) := by
        grw [BusemannPairing.abs_pair_sub_le]
        simp [RealFiltration.norm_map, RealFiltration.map_indicator, dist_indicator_indicator]
    _ ≤ ‖x‖ * √(C / n) := by
        grw [(le_div_iff₀' (by simp)).2 (near n)]
        exact CatZeroCone.norm_nonneg x
  have small : Tendsto (fun n : ℕ => ‖x‖ * √(C / n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C).sqrt.const_mul ‖x‖
  exact (tendsto_ofTower ..).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) error (small.comp PNat.tendsto_hyperfilter_atTop))
end
end

-- New.Foundations.Filtration.QuotientVolume
section
open MetricLattice CompleteMetricLattice Discrete RealFiltration CatZeroCone
open scoped NNReal RealInnerProductSpace
namespace CatZeroCone.BusemannPairing
open IsSortingLattice
section
variable {X : Type*} [CatZeroCone X] {ν : ℝ} (P : BusemannPairing X ν)
variable [Lattice X] [IsSortingLattice X 2] {x y w z z' : X}
variable (w z) in
theorem sub_sub_inf_le_excess :
    P.pair w z - P.pair w (w ⊓ z) - (P.pair (w ⊓ z) z - P.pair (w ⊓ z) (w ⊓ z)) ≤ P.excess w z := by
  set m := w ⊓ z
  have right : dist m w ^ 2 + dist m z ^ 2 ≤ dist w z ^ 2 := by
    grw [dist_inf_le_dist_sup w z, dist_inf_sq_add_dist_sup_sq]
  have angle : ⟪w, z⟫ + ‖m‖ ^ 2 ≤ ⟪w, m⟫ + ⟪m, z⟫ := by
    simp only [dist_sq_eq, inner_comm m w] at right
    linarith
  rw [excess, pair_self]
  linarith [P.inner_le w m, P.inner_le m z, mul_le_mul_of_nonneg_left angle P.weight_nonneg]
theorem pair_sup_sub_pair_le (mono : ∀ {z z'}, z ≤ z' → Monotone fun y => P.pair y z' - P.pair y z)
    (le : x ≤ z') (sup_le : x ⊔ y ≤ w) (inf_le : w ⊓ z ≤ y) :
    P.pair (x ⊔ y) z - P.pair y z ≤ P.pair x z' - P.pair (x ⊓ y) z' + P.excess w z := by
  let m := w ⊓ z
  have lowered : P.pair (x ⊔ y) z - P.pair (x ⊔ y) m - (P.pair y z - P.pair y m) ≤ P.excess w z :=
    (sub_le_sub (mono inf_le_right sup_le) (mono inf_le_right inf_le)).trans
      (P.sub_sub_inf_le_excess w z)
  have norms : ‖x ⊓ y‖ ^ 2 + ‖x ⊔ y‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    simpa [norm_def] using sort x 0 y 0
  have compared := calc P.pair (x ⊔ y) m - P.pair y m
    _ ≤ P.pair (x ⊔ y) y - P.pair y y := by linarith [mono inf_le (le_sup_right : y ≤ x ⊔ y)]
    _ ≤ P.pair x x - P.pair (x ⊓ y) x := by
        grw [pair_self, pair_self, pair_le_mul_sq_add_sq, pair_le_mul_sq_add_sq]
        linarith [mul_le_mul_of_nonneg_left norms P.weight_nonneg]
    _ ≤ P.pair x z' - P.pair (x ⊓ y) z' := by linarith [mono le (inf_le_left : x ⊓ y ≤ x)]
  linarith only [lowered, compared]
end
open Ultralimit in
theorem mul_relVal_le_submodularGap {L : Type*} [CompleteMetricLattice L] {ν c c' : ℝ}
    (b : BusemannPairing (Ultrapower (RealFiltration L)) ν)
    (mono : ∀ {z z'}, z ≤ z' → Monotone fun y => b.pair y z' - b.pair y z)
    (shift : ∀ y z a, b.pair y (z.shift a) = b.pair y z + a * (ν * y.mean))
    {ξ η ω ζ ζ'} (le : ξ ≤ ζ'.shift c) (sup_le : ξ ⊔ η ≤ ω) (inf_le : ω ⊓ ζ.shift c' ≤ η) :
    (c' - c) * ν * relVal ξ η ≤ submodularGap (b.pair · ζ) ξ η + b.excess ω ζ +
      dist ξ (ξ ⊓ η) * √(ν * (2 * b.defect ζ' ζ)) := by
  have source : ξ.mean - (ξ ⊓ η).mean = relVal ξ η := rfl
  have target : (ξ ⊔ η).mean - η.mean = relVal ξ η := (relVal_eq_val_sup_sub ξ η).symm
  have quotients : b.pair (ξ ⊔ η) ζ - b.pair η ζ + c' * ν * relVal ξ η ≤
      b.pair ξ ζ' - b.pair (ξ ⊓ η) ζ' + c * ν * relVal ξ η + b.excess ω ζ := by
    have translated := b.pair_sup_sub_pair_le mono le sup_le inf_le
    simp only [excess, shift, Ultralimit.inner_shift] at translated ⊢
    linear_combination translated - c' * ν * target + c * ν * source
  unfold submodularGap
  linear_combination quotients + b.sub_sub_le_sqrt ξ (ξ ⊓ η) ζ' ζ
end CatZeroCone.BusemannPairing
namespace FiltrationPairing
open Ultralimit BusemannPairing
variable {L : Type*} [CompleteMetricLattice L] {ν : ℝ} (P : FiltrationPairing L ν)
  {q : ℕ → ℝ≥0} (pos : ∀ i, 0 < q i)
theorem atScales_monotone_sub {ζ ζ'} (le : ζ ≤ ζ') :
    Monotone fun ξ => (P.atScales pos).pair ξ ζ' - (P.atScales pos).pair ξ ζ := by
  intro ξ ξ' ξ_le
  obtain ⟨z, z', hz, hz', z_le⟩ := exists_represents_le le
  obtain ⟨x, x', hx, hx', x_le⟩ := exists_represents_le ξ_le
  exact le_of_tendsto_of_tendsto' ((tendsto_pair _ hx hz').sub (tendsto_pair _ hx hz))
    ((tendsto_pair _ hx' hz').sub (tendsto_pair _ hx' hz))
    fun i => monotone_sub _ (z_le i) (x_le i)
theorem atScales_shift_right (ξ ζ) (c : ℝ) : (P.atScales pos).pair ξ (ζ.shift c) =
    (P.atScales pos).pair ξ ζ + c * (ν * ξ.mean) :=
  have ⟨hx, hz⟩ := And.intro ξ.represents_out ζ.represents_out
  tendsto_nhds_unique (tendsto_pair _ hx (hz.shift c)) <| by
    simpa only [shift_right] using!
      (tendsto_pair _ hx hz).add ((hx.tendsto_mean.const_mul ν).const_mul c)
theorem atScales_shift_left (ξ ζ) (c : ℝ) : (P.atScales pos).pair (ξ.shift c) ζ =
    (P.atScales pos).pair ξ ζ + c * (ν * ζ.mean) :=
  have ⟨hx, hz⟩ := And.intro ξ.represents_out ζ.represents_out
  tendsto_nhds_unique (tendsto_pair _ (hx.shift c) hz) <| by
    simpa only [shift_left, pair_indicator_top] using!
      (tendsto_pair _ hx hz).add ((hz.tendsto_mean.const_mul ν).const_mul c)
end FiltrationPairing
end

-- New.Foundations.RankModule.GeneratedHom
section
open ValuedModule
namespace RankModule
variable {O K S T : Type} [CommRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] [CommRing S] {σ : O →+* S} {M : RankModule K} {N : RankModule S}
  {U : T → M.Sub Unit}
theorem exists_reduction {𝒰 : Set (M.Sub Unit)}
    (generated : ∀ ι [Fintype ι], Dense {A : M.Sub ι | IsDefinableFrom 𝒰 A})
    (among : 𝒰 ∪ {⊥, ⊤} ⊆ Set.range U) (V : T → N.Sub Unit)
    (dim_span_eq : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (v : Matrix κ ι O) (a : ι → T),
      dim ((Sub.box fun i => V (a i)).map (v.map σ)) =
        dim ((Sub.box fun i => U (a i)).map (v.mapAlgebraMap K))) :
    ∃ r : M.Reduction σ N, (∀ a, r.app (U a) = V a) ∧
      ∀ (f : T → T) {b : M.Hom M} {c : N.Hom N} (_moves_U : ∀ a, U (f a) = b.app (U a))
        (_moves_V : ∀ a, V (f a) = c.app (V a)), r.IsEquivariant b c := by
  let φ {ι : Type} [Fintype ι] (w : PPFormula O T ι) := w.eval (algebraMap O K) U
  let ψ {ι : Type} [Fintype ι] (w : PPFormula O T ι) := w.eval σ V
  have dim_eq {ι : Type} [Fintype ι] (w : PPFormula O T ι) : dim (ψ w) = dim (φ w) := by
    simp only [φ, ψ, PPFormula.eval, dim_map_infKer, ← Matrix.fromRows_map]
    exact congrArg₂ (· - ·) (dim_span_eq w.rows w.label) (dim_span_eq w.eqn w.label)
  have dense ι [Fintype ι] : DenseRange (φ (ι := ι)) :=
    (generated ι).mono fun _ => PPFormula.exists_eval_eq among
  obtain ⟨r, -, agree⟩ := exists_extension_of_denseRange (ψ := ψ) σ dense
    (PPFormula.eval_infComap · · · _ U) (PPFormula.eval_infComap · · · σ V)
    fun w w' => congrArg₂ (· - ·) (dim_eq w) (dim_eq w')
  have generator (a) : r.app (U a) = V a := by
    simpa [φ, ψ, PPFormula.eval_box] using agree (.box fun _ : Unit => a)
  refine ⟨r, generator, fun f b c hU hV ι _ A => ?_⟩
  have moves (w : PPFormula O T ι) :
      b.app (φ w) = φ (w.relabel f) ∧ c.app (ψ w) = ψ (w.relabel f) := by
    simp only [φ, ψ, Hom.app_eval, ← hU, ← hV]
    exact ⟨rfl, rfl⟩
  refine (dense ι).induction_on A (isClosed_eq
    (r.continuous_app.comp b.toReduction.continuous_app)
    (c.toReduction.continuous_app.comp r.continuous_app)) fun w => ?_
  simp only [moves w, agree]
end RankModule
end

-- New.Foundations.Place.GenericFibre
section
open Filter Topology ValuedModule RankModule MetricLattice
noncomputable section
namespace PlaceModule
variable {O : Type} [CommRing O] {P : PlaceModule O} {ι κ : Type} [Fintype ι] [Fintype κ]
variable (P) in
def rayModule : ValuedModule O where
  Obj ι _ := {A : ℕ → P.Sub ι // IsRay A}
  hom A B := ⨅ n, (A.1 n).hom (B.1 n)
  mapSup A t B := ⟨_, isRay_limitRay (.inl (A.2.mapSup_le_depthShift t B.2))⟩
  infComap A t B := ⟨_, isRay_limitRay (.inr (A.2.depthShift_le_infComap t B.2))⟩
  val {ι} _ A := val (A.1 1) + Fintype.card ι
  nonempty _ _ := ⟨⟨_, isRay_ball⟩⟩
  one_mem := by simp [Sub.one_mem_hom_iff_le]
  mul_mem hs ht := by
    simp only [Submodule.mem_iInf] at *
    exact fun n => P.mul_mem (hs n) (ht n)
  mem_mapSup {_ _ _ _ _ _ A B Y s t} := by
    have h := mem_hom_limitRay_iff (t := s) (A.2.mapSup_le_depthShift t B.2) (Y.2 · |>.le)
    rw [Y.2.limitRay_eq] at h
    simp only [Submodule.mem_iInf, ← forall_and]
    exact h.trans (forall_congr' fun n => P.mem_mapSup)
  mem_infComap {_ _ _ _ _ _ A B X s t} := by
    have h := mem_hom_limitRay_iff (t := s) (X.2 · |>.ge) (A.2.depthShift_le_infComap t B.2)
    rw [X.2.limitRay_eq] at h
    simp only [Submodule.mem_iInf, ← forall_and]
    exact h.trans (forall_congr' fun n => P.mem_infComap)
  modular A t B := by
    have rates := (A.2.tendsto_val_mapSup_div t B.2).add (A.2.tendsto_val_infComap_div t B.2)
    have law (m : ℕ) : val (A.1 m) / m + val (B.1 m) / m =
        val ((A.1 m).mapSup t (B.1 m)) / m + val ((A.1 m).infComap t (B.1 m)) / m := by
      rw [← add_div, ← add_div, val_mapSup_add_val_infComap]
    linarith [tendsto_nhds_unique rates ((A.2.tendsto_val_div.add B.2.tendsto_val_div).congr law)]
  eq_of_val_le {_ _ _ A B} le ge := Subtype.ext <| funext fun n => by
    refine eq_of_le_of_val_le (Sub.one_mem_hom_iff_le.1 ((Submodule.mem_iInf _).1 le n)) ?_
    grw [A.2.val_eq, B.2.val_eq, le_of_add_le_add_right ge]
variable {A A' : P.rayModule.Sub ι} {t : Matrix κ ι O} {B : P.rayModule.Sub κ}
theorem mem_hom_ray_iff : t ∈ A.hom B ↔ ∀ n, t ∈ (A.1 n).hom (B.1 n) :=
  Submodule.mem_iInf _
theorem ray_le_iff : A ≤ A' ↔ A.1 ≤ A'.1 := by
  classical simp only [← Sub.one_mem_hom_iff_le, mem_hom_ray_iff, Pi.le_def]
theorem isLax_ray (n : ℕ) : IsLax (.id O) fun {ι} _ (A : P.rayModule.Sub ι) => A.1 n :=
  ⟨fun _ _ _ maps => mem_hom_ray_iff.1 maps n⟩
variable (A t B)
theorem val_ray (n : ℕ) : val (A.1 n) = n * (val A - Fintype.card ι) :=
  (A.2.val_eq n).trans (congrArg _ (add_sub_cancel_right ..).symm)
instance : CompleteSpace (P.rayModule.Sub ι) := by
  refine completeSpace_of_monotone_or_antitone fun {u} monotone _ => ?_
  replace monotone : Monotone (u · |>.1) ∨ Antitone (u · |>.1) := by
    simpa only [Monotone, Antitone, ray_le_iff] using monotone
  obtain ⟨X, limit⟩ := exists_tendsto_of_mem_Icc monotone fun k => (u k).2.mem_Icc
  let A : P.rayModule.Sub ι :=
    ⟨X, isRay_of_tendsto limit fun q => limit.congr fun k => ((u k).2 q).symm⟩
  have comparable (k) : u k ≤ A ∨ A ≤ u k := by
    obtain mono | anti := monotone
    · exact .inl (ray_le_iff.2 (mono.ge_of_tendsto limit k))
    · exact .inr (ray_le_iff.2 (anti.le_of_tendsto limit k))
  have ranks : Tendsto (fun k => val (u k)) atTop (𝓝 (val A)) :=
    ((continuous_val.tendsto _).comp (tendsto_pi_nhds.1 limit 1)).add_const _
  exact ⟨A, (tendsto_iff_tendsto_val comparable).2 ranks⟩
variable (P) in
def genericFibre : RankModule O where
  toValuedModule := P.rayModule
  boundedOrder ι _ :=
    { bot := ⟨_, isRay_ball⟩
      top := ⟨_, isRay_const⟩
      bot_le A := ray_le_iff.2 (A.2.mem_Icc · |>.1)
      le_top A := ray_le_iff.2 (A.2.mem_Icc · |>.2) }
  valuation_bot ι _ := show val (P.ball (1 : ℕ) ι) + _ = 0 by simp [val_ball]
  val_top ι _ := show val (P.ball 0 ι) + _ = _ by simp [val_ball]
theorem tendsto_conditions_div (A : P.genericFibre.Sub ι) (t : Matrix κ ι O) :
    Tendsto (fun m : ℕ => (A.1 m).conditions t (P.ball m κ) / m) atTop (𝓝 (dim (A.map t))) := by
  simpa [Sub.conditions, val_ball, add_div, neg_div] using!
    (A.2.tendsto_val_mapSup_div t isRay_ball).sub
      (isRay_ball (P := P) (ι := κ)).tendsto_val_div
variable (P) in
def rayAction : P.symmetries →* P.genericFibre.Hom P.genericFibre where
  toFun g :=
    { app A := ⟨fun n => g.1.app (A.1 n), fun _ => funext fun n => by
        rw [depthShift, ← app_layer, A.2.layer_eq le_self_add]⟩
      app_infComap A t B := Subtype.ext <| .symm <| Tendsto.limUnder_eq <|
        tendsto_pi_nhds.2 fun n => by
          have limit := tendsto_limitRay (.inr (A.2.depthShift_le_infComap t B.2))
          simpa only [Function.comp_def, depthShift, app_layer, Hom.app_infComap] using!
            (g.1.continuous_app.tendsto _).comp (tendsto_pi_nhds.1 limit n)
      val_sub A B := (have eqStep1 := val_app g (A.1 1); have eqStep2 := val_app g (B.1 1); congr(($eqStep1) + _ - (($eqStep2) + _))) }
  map_one' := Hom.ext fun _ _ _ => Subtype.ext (by simp)
  map_mul' _ _ := Hom.ext fun _ _ _ => Subtype.ext (by simp)
end PlaceModule
end
end

-- New.Foundations.Place.IntegralStructure
section
open ValuedModule RankModule MetricLattice Matrix
variable {O K R : Type} [CommRing O] [CommRing K] [Algebra O K] [CommRing R] [Algebra O R]
  {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]
namespace PlaceModule
variable (O) in
structure IntegralStructure (P : PlaceModule R) (M : RankModule K) extends
  M.Reduction (algebraMap O R) P.genericFibre
namespace IntegralStructure
variable {P : PlaceModule R} {M : RankModule K} (L : P.IntegralStructure O M)
def lattice (S : M.Sub ι) : ℕ → P.Sub ι := (L.app S).1
theorem isRay (S : M.Sub ι) : IsRay (L.lattice S) := (L.app S).2
theorem val_lattice (S : M.Sub ι) (n : ℕ) : val (L.lattice S n) = n * (dim S - Fintype.card ι) :=
  L.dim_app S ▸ val_ray (L.app S) n
theorem isLax_lattice (n : ℕ) : IsLax (algebraMap O R) (L.lattice · n) :=
  ⟨fun t _ _ maps => mem_hom_ray_iff.1 (L.isLax.mem_hom t maps) n⟩
variable {L} in
theorem lattice_app {φ : M.Hom M} {g : P.symmetries}
    (equivariant : L.IsEquivariant φ (P.rayAction g)) (S : M.Sub ι) (n : ℕ) :
    L.lattice (φ.app S) n = g.1.app (L.lattice S n) := (have eqStep1 := equivariant S; congr((($eqStep1)).1 n))
theorem lattice_bot (n : ℕ) : L.lattice (⊥ : M.Sub ι) n = P.ball n ι := congr(($L.app_bot).1 n)
section Index
variable (t : Matrix κ ι O) (S : M.Sub ι)
noncomputable def truncatedIndex (n : ℕ) : ℝ :=
  val (L.lattice (S.map (t.mapAlgebraMap K)) n) - val
    ((L.lattice S n).mapSup (t.mapAlgebraMap R) (P.ball n κ))
noncomputable def index : ℝ := ⨆ n, L.truncatedIndex t S n
abbrev HasFiniteIndex : Prop := BddAbove (.range (L.truncatedIndex t S))
theorem mapSup_lattice_le (n : ℕ) : (L.lattice S n).mapSup (t.mapAlgebraMap R) (P.ball n κ) ≤
    L.lattice (S.map (t.mapAlgebraMap K)) n := by
  simpa only [lattice_bot] using! (L.isLax_lattice n).mapSup_le S t ⊥
theorem lattice_infKer_le (n : ℕ) : (lattice L (Sub.infKer S (Matrix.mapAlgebraMap K t)) n) ≤ (Sub.infComap (lattice L S n) (Matrix.mapAlgebraMap R t) (ball P (n : ℕ) κ)) := by
  simpa only [lattice_bot] using! (L.isLax_lattice n).le_infComap S t ⊥
theorem truncatedIndex_nonneg (n : ℕ) : 0 ≤ L.truncatedIndex t S n :=
  sub_nonneg.2 (val_mono (L.mapSup_lattice_le t S n))
variable {n k : ℕ}
theorem conditions_lattice (n : ℕ) : (L.lattice S n).conditions (t.mapAlgebraMap R) (P.ball n κ) =
    n * dim (S.map (t.mapAlgebraMap K)) - L.truncatedIndex t S n := by
  rw [Sub.conditions, truncatedIndex, val_lattice, val_ball, Int.cast_natCast]
  ring
theorem conditions_map_sub_mem_Icc {D} (deep : P.ball n ρ ≤ D) (u : Matrix ρ κ O) :
    (L.lattice (S.map (t.mapAlgebraMap K)) n).conditions (u.mapAlgebraMap R) D -
      (L.lattice S n).conditions ((u * t).mapAlgebraMap R) D ∈
        Set.Icc 0 (L.truncatedIndex t S n) := by
  simp only [Matrix.map_mul, Sub.conditions, ← Sub.mapSup_mapSup (mem_hom_of_le_ball le_rfl deep _)]
  exact Sub.conditions_sub_mem_Icc (L.mapSup_lattice_le t S n)
theorem truncatedIndex_eq_val_infComap_sub (n : ℕ) :
    L.truncatedIndex t S n = val (Sub.infComap (lattice L S n) (Matrix.mapAlgebraMap R t) (ball P (n : ℕ) κ)) - val (lattice L (Sub.infKer S (Matrix.mapAlgebraMap K t)) n) := by
  have count := L.conditions_lattice t S n
  rw [Sub.conditions_eq, val_lattice, ← dim_map_add_dim_infKer (t.mapAlgebraMap K) S] at count
  linear_combination count + L.val_lattice (S.infKer (t.mapAlgebraMap K)) n
theorem lattice_infKer_le_sup_ball (n k : ℕ) : (lattice L (Sub.infKer S (Matrix.mapAlgebraMap K t)) n) ≤ (Sub.infComap (lattice L S (n + k)) (Matrix.mapAlgebraMap R t) (ball P ((n + k) : ℕ) κ)) ⊔ P.ball n ι := calc
  _ = (lattice L (Sub.infKer S (Matrix.mapAlgebraMap K t)) (n + k)) ⊔ P.ball n ι := ((L.isRay _).sup_ball le_self_add).symm
  _ ≤ (Sub.infComap (lattice L S (n + k)) (Matrix.mapAlgebraMap R t) (ball P ((n + k) : ℕ) κ)) ⊔ P.ball n ι := sup_le_sup_right (L.lattice_infKer_le t S _) _
theorem truncatedIndex_add_sub : L.truncatedIndex t S (n + k) - L.truncatedIndex t S k =
    val ((Sub.infComap (lattice L S (n + k)) (Matrix.mapAlgebraMap R t) (ball P ((n + k) : ℕ) κ)) ⊔ P.ball n ι) - val (lattice L (Sub.infKer S (Matrix.mapAlgebraMap K t)) n) := by
  rw [(L.isRay S).val_infComap_sup_ball _ isRay_ball rfl]
  simp only [truncatedIndex_eq_val_infComap_sub, val_lattice, Nat.cast_add]
  ring
theorem truncatedIndex_mono : Monotone (L.truncatedIndex t S) := fun k m le => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' le
  rw [← sub_nonneg, truncatedIndex_add_sub, sub_nonneg]
  exact val_mono (L.lattice_infKer_le_sup_ball t S n k)
theorem conditions_infKer_sub_mem_Icc {d : ρ → ℕ} (le : ∀ j, d j ≤ n) (u : Matrix ρ ι O) :
    (n + k : ℕ) * dim (S.map (t.mapAlgebraMap K)) +
        (lattice L (Sub.infKer S (Matrix.mapAlgebraMap K t)) n).conditions (u.mapAlgebraMap R) (.box fun j => P.ball (d j) Unit) -
      (L.lattice S (n + k)).conditions ((t.fromRows u).mapAlgebraMap R)
        (.box fun j => P.ball (Sum.elim (fun _ => n + k) d j : ℕ) Unit) ∈
        Set.Icc (L.truncatedIndex t S k) (L.truncatedIndex t S (n + k)) := by
  set D : P.Sub ρ := .box fun j => P.ball (d j) Unit
  have split : .box (fun j => P.ball (Sum.elim (fun _ => n + k) d j : ℕ) Unit) =
      (P.ball (n + k : ℕ) κ).directSum D := by
    rw [ball_eq_box (ι := κ)]
    exact Sub.box_sum _
  set i := L.truncatedIndex t S
  let c (X : P.Sub ι) := X.conditions (u.mapAlgebraMap R) D
  have same : c ((Sub.infComap (lattice L S (n + k)) (Matrix.mapAlgebraMap R t) (ball P ((n + k) : ℕ) κ)) ⊔ P.ball n ι) = c (Sub.infComap (lattice L S (n + k)) (Matrix.mapAlgebraMap R t) (ball P ((n + k) : ℕ) κ)) := by
    simp only [c, Sub.conditions, sup_ball_mapSup _ _ (ball_le_box le), D]
  have near : c (Sub.infComap (lattice L S (n + k)) (Matrix.mapAlgebraMap R t) (ball P ((n + k) : ℕ) κ)) - c (lattice L (Sub.infKer S (Matrix.mapAlgebraMap K t)) n) ∈ Set.Icc 0 (i (n + k) - i k) := by
    rw [← same, truncatedIndex_add_sub]
    exact Sub.conditions_sub_mem_Icc (L.lattice_infKer_le_sup_ball t S n k)
  convert_to i (n + k) - (c (Sub.infComap (lattice L S (n + k)) (Matrix.mapAlgebraMap R t) (ball P ((n + k) : ℕ) κ)) - c (lattice L (Sub.infKer S (Matrix.mapAlgebraMap K t)) n)) ∈ _
  · simp only [split, fromRows_map, Sub.conditions_fromRows, conditions_lattice, c, i]
    ring
  exact ⟨le_sub_comm.1 near.2, sub_le_self _ near.1⟩
theorem truncatedIndex_map_le (u : Matrix ρ κ O) :
    L.truncatedIndex u (S.map (t.mapAlgebraMap K)) n ≤ L.truncatedIndex (u * t) S n := by
  simp only [truncatedIndex, Sub.map_map, Matrix.map_mul,
    ← Sub.mapSup_mapSup (mem_hom_of_le_ball (φ := n) le_rfl le_rfl _)]
  exact sub_le_sub_left (val_mono (Sub.mapSup_mono (L.mapSup_lattice_le t S n) le_rfl)) _
theorem truncatedIndex_infKer_le (u : Matrix ρ ι O) :
    L.truncatedIndex u (S.infKer (t.mapAlgebraMap K)) n ≤ L.truncatedIndex (t.fromRows u) S n := by
  have split : P.ball n (κ ⊕ ρ) = (P.ball n κ).directSum (P.ball n ρ) := Sub.box_sum _
  simp only [truncatedIndex_eq_val_infComap_sub, fromRows_map, split, Sub.infKer_fromRows,
    Sub.infComap_fromRows]
  exact sub_le_sub_right (val_mono (Sub.infComap_mono (L.lattice_infKer_le t S n) le_rfl)) _
end Index
end IntegralStructure
end PlaceModule
end

-- New.Foundations.RankModule.Subquotient
section
abbrev sourceTypeUp0856.{u} {α : Sort u} (_ : α) : Sort u := α
open MetricLattice
noncomputable section
namespace ValuedModule
variable {R S ι κ : Type} [CommRing R] [CommRing S] {N : ValuedModule R}
  [Fintype ι] [Fintype κ]
variable (N) in
structure Subquotient (n : ℕ) where
  carrier : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  isClosed : ∀ ι [Fintype ι], IsClosed (carrier ι)
  mapSup_infComap_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ carrier ι,
    ∀ B ∈ carrier κ, A.mapSup t B ∈ carrier κ ∧ A.infComap t B ∈ carrier ι
  [boundedOrder : ∀ ι [Fintype ι], BoundedOrder (carrier ι)]
  val_top : ∀ ι [Fintype ι], val (⊤ : carrier ι).1 - val (⊥ : carrier ι).1 = n * Fintype.card ι
instance srcUp08561 : sourceTypeUp0856 (@Subquotient.boundedOrder) := @Subquotient.boundedOrder
namespace Subquotient
variable {n : ℕ} (𝒲 : N.Subquotient n)
def annihilator : Ideal R :=
  ((⊤ : 𝒲.carrier Unit).1.hom (⊥ : 𝒲.carrier Unit).1).comap (LinearMap.toSpanSingleton R _ 1)
section Congr
variable {𝒲} {A : 𝒲.carrier ι} {B : 𝒲.carrier κ} {t t' : Matrix κ ι R}
theorem mem_hom_of_map_eq_zero (zero : t.map (Ideal.Quotient.mk 𝒲.annihilator) = 0) : t ∈ A.1.hom B.1 := by
  classical
  have row (ρ) : ρ ∈ A.1.hom (⊤ : 𝒲.carrier Unit).1 := by
    let image : 𝒲.carrier Unit := ⟨_, (𝒲.mapSup_infComap_mem ρ _ A.2 _ (⊥ : 𝒲.carrier Unit).2).1⟩
    exact (Sub.mapSup_le_iff.1 (le_top (a := image))).1
  have column (γ) : γ ∈ (⊥ : 𝒲.carrier Unit).1.hom B.1 := by
    let preimage : 𝒲.carrier Unit := ⟨_, (𝒲.mapSup_infComap_mem γ _ (⊥ : 𝒲.carrier Unit).2 _ B.2).2⟩
    exact (Sub.le_infComap_iff.1 (bot_le (a := preimage))).2
  rw [t.matrix_eq_sum_single]
  refine sum_mem fun j _ => sum_mem fun i _ => ?_
  simpa using N.mul_mem (column (.single j () 1))
    (N.mul_mem (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun₂ zero j i)) (row (.single () i 1)))
theorem mem_hom_congr (eq : t.map (Ideal.Quotient.mk 𝒲.annihilator) = t'.map (Ideal.Quotient.mk 𝒲.annihilator)) : t ∈ A.1.hom B.1 ↔ t' ∈ A.1.hom B.1 := by
  have difference : t - t' ∈ A.1.hom B.1 := mem_hom_of_map_eq_zero (by simp [Matrix.map_sub, eq])
  simpa using add_mem_cancel_left (y := t') difference
end Congr
variable [NeZero n] (ℓ : S →+* R ⧸ 𝒲.annihilator)
@[local simp] alias auxUp08562 := Function.comp_def
def valuedModule : ValuedModule S where
  Obj ι _ := 𝒲.carrier ι
  hom A B :=
    { carrier := {t | t.map (fun c => Quotient.out (ℓ c)) ∈ A.1.hom B.1}
      zero_mem' := (mem_hom_congr (by simp)).2 (zero_mem _), add_mem' hs ht := (mem_hom_congr (by ext; simp)).2 (add_mem hs ht)
      smul_mem' c _ ht := (mem_hom_congr (by ext; simp)).2 (Submodule.smul_mem _ ((fun c => Quotient.out (ℓ c)) c) ht) }
  mapSup A t B := ⟨_, (𝒲.mapSup_infComap_mem (t.map (fun c => Quotient.out (ℓ c))) _ A.2 _ B.2).1⟩
  infComap A t B := ⟨_, (𝒲.mapSup_infComap_mem (t.map (fun c => Quotient.out (ℓ c))) _ A.2 _ B.2).2⟩
  val {ι} _ A := (val A.1 - val (⊥ : 𝒲.carrier ι).1) / n
  nonempty _ _ := ⟨⊥⟩
  one_mem A := (mem_hom_congr (by simp)).2 (N.one_mem A.1)
  mul_mem hs ht := (mem_hom_congr (by simp)).2 (N.mul_mem hs ht)
  mem_mapSup := N.mem_mapSup.trans (and_congr_left' (mem_hom_congr (by simp)))
  mem_infComap := N.mem_infComap.trans (and_congr_right' (mem_hom_congr (by simp)))
  modular A t B := by linear_combination val_mapSup_add_val_infComap A.1 (t.map (fun c => Quotient.out (ℓ c))) B.1 / n
  eq_of_val_le le ge := Subtype.ext (N.eq_of_val_le ((mem_hom_congr (by simp)).1 le)
    (by simpa [div_le_div_iff_of_pos_right, NeZero.pos] using! ge))
section Inclusion
variable {𝒲 ℓ} {A A' : (𝒲.valuedModule ℓ).Sub ι} {B : (𝒲.valuedModule ℓ).Sub κ}
  {t : Matrix κ ι S} {t' : Matrix κ ι R}
theorem val_coe (A : (𝒲.valuedModule ℓ).Sub ι) : val A.1 = n * val A + val (⊥ : 𝒲.carrier ι).1 :=
  eq_add_of_sub_eq (mul_div_cancel₀ _ (NeZero.ne (n : ℝ))).symm
theorem val_sub (A A' : (𝒲.valuedModule ℓ).Sub ι) : val A - val A' = (val A.1 - val A'.1) / n := by
  simp [val_coe, ← mul_sub, NeZero.ne]
theorem mem_hom_iff (eq : t.map ℓ = t'.map (Ideal.Quotient.mk 𝒲.annihilator)) : t ∈ A.hom B ↔ t' ∈ A.1.hom B.1 :=
  mem_hom_congr (by simp [← eq])
theorem coe_le_coe : A.1 ≤ A'.1 ↔ A ≤ A' := by
  classical
  rw [← Sub.one_mem_hom_iff_le, ← Sub.one_mem_hom_iff_le, mem_hom_iff (t' := 1) (by simp)]
theorem coe_infComap (eq : t.map ℓ = t'.map (Ideal.Quotient.mk 𝒲.annihilator)) : (A.infComap t B).1 = A.1.infComap t' B.1 :=
  Sub.infComap_eq_of_sub_mem_hom (mem_hom_of_map_eq_zero (by simp [Matrix.map_sub, ← eq]))
theorem coe_mapSup (eq : t.map ℓ = t'.map (Ideal.Quotient.mk 𝒲.annihilator)) : (A.mapSup t B).1 = A.1.mapSup t' B.1 :=
  Sub.mapSup_eq_of_sub_mem_hom (mem_hom_of_map_eq_zero (by simp [Matrix.map_sub, ← eq]))
theorem relVal_coe (A A' : (𝒲.valuedModule ℓ).Sub ι) : relVal A.1 A'.1 = n * relVal A A' := by
  have inf : (A ⊓ A').1 = A.1 ⊓ A'.1 := coe_infComap (by simp)
  simp only [relVal, ← inf, val_coe]
  ring
theorem dist_coe (A A' : (𝒲.valuedModule ℓ).Sub ι) : dist A.1 A'.1 = n * dist A A' := by
  simp only [dist_eq_relVal_add_relVal, relVal_coe, mul_add]
theorem isUniformInducing_coe :
    IsUniformInducing fun A : (𝒲.valuedModule ℓ).Sub ι => A.1 :=
  Dilation.isUniformInducing (Dilation.mkOfDistEq _ ⟨n, NeZero.ne _, dist_coe⟩)
end Inclusion
def rankModule [∀ ι [Fintype ι], CompleteSpace (N.Sub ι)] : RankModule S where
  toValuedModule := 𝒲.valuedModule ℓ
  boundedOrder ι _ :=
    { bot := (⊥ : 𝒲.carrier ι)
      top := (⊤ : 𝒲.carrier ι)
      bot_le _ := coe_le_coe.1 (bot_le (α := 𝒲.carrier ι))
      le_top _ := coe_le_coe.1 (le_top (α := 𝒲.carrier ι)) }
  completeSpace ι _ :=
    isUniformInducing_coe.completeSpace (Subtype.range_val.symm ▸ (𝒲.isClosed ι).isComplete)
  valuation_bot _ _ := div_eq_zero_iff.2 (.inl (sub_self _))
  val_top ι _ := div_eq_of_eq_mul (NeZero.ne _) ((𝒲.val_top ι).trans (mul_comm ..))
def action {G : Type*} [Monoid G] (a : G →* N.Hom N)
    (keeps : ∀ g ι [Fintype ι], ∀ A ∈ 𝒲.carrier ι, (a g).app A ∈ 𝒲.carrier ι) :
    G →* (𝒲.valuedModule ℓ).Hom (𝒲.valuedModule ℓ) where
  toFun g :=
    { app A := ⟨_, keeps g _ _ A.2⟩
      app_infComap _ _ _ := Subtype.ext ((a g).app_infComap ..)
      val_sub A B := (val_sub ..).trans (by rw [Reduction.val_sub, val_sub]) }
  map_one' := Hom.ext fun _ _ _ => Subtype.ext (by simp)
  map_mul' _ _ := Hom.ext fun _ _ _ => Subtype.ext (by simp)
end Subquotient
end ValuedModule
end
end

-- New.Foundations.Place.Reduction
section
open Filter Topology ValuedModule RankModule MetricLattice RealFiltration
open Subquotient (coe_le_coe coe_mapSup mem_hom_iff)
open scoped ENNReal NNReal RealInnerProductSpace
namespace PlaceModule
variable {O K R k : Type} [CommRing O] [CommRing K] [Algebra O K] [CommRing R] [Algebra O R]
  [CommRing k] {ι κ : Type} [Fintype ι] [Fintype κ]
section Level
variable {P : PlaceModule R} (n : ℕ) [NeZero n]
variable (P) in
noncomputable def ballInterval : P.Subquotient n where
  carrier ι _ := Set.Icc (P.ball n ι) (P.ball 0 ι)
  isClosed _ _ := isClosed_Icc
  mapSup_infComap_mem t X hX Y hY := by
    have image : X.mapSup t Y ≤ P.ball 0 _ :=
      Sub.mapSup_le_iff.2 ⟨mem_hom_of_le_ball hX.2 le_rfl t, hY.2⟩
    exact ⟨⟨hY.1.trans (Sub.right_le_mapSup ..), image⟩,
      ball_le_infComap t hX.1 hY.1, (Sub.infComap_le_left ..).trans hX.2⟩
  boundedOrder ι _ :=
    have : Fact (P.ball n ι ≤ P.ball 0 ι) := ⟨ball_antitone n.cast_nonneg⟩
    inferInstance
  val_top := by simp [val_ball]
variable (O P) in
noncomputable def adicQuotient : RankModule O := (P.ballInterval n).rankModule (algebraMap O _)
variable {n}
variable (P) in
noncomputable def quotientAction (ℓ : k →+* _) : P.symmetries →*
    ((P.ballInterval n).rankModule ℓ).Hom ((P.ballInterval n).rankModule ℓ) :=
  (P.ballInterval n).action ℓ P.symmetries.subtype fun g ι _ A mem => by
    simpa only [app_ball] using! g.1.isLax.monotone.mapsTo_Icc mem
variable (O P n ι) in
noncomputable def adicFiltration : RealFiltration ((P.adicQuotient O n).Sub ι) :=
  .ofInt (m := -n) (n := 1)
    (s := fun k => ⟨P.ball (n - (-k).toNat : ℕ) ι,
      ball_antitone (by omega), ball_antitone (by omega)⟩)
    (fun _ _ _ => coe_le_coe.1 (ball_antitone (by omega)))
    (Subtype.ext (congrArg (P.ball · ι) (by omega)))
    (Subtype.ext (congrArg (P.ball · ι) (by omega)))
theorem coe_step_adicFiltration (a : ℝ) :
    ((P.adicFiltration O ι n).step a).1 = P.ball (n - (-⌈a⌉).toNat : ℕ) ι := rfl
noncomputable def meanAdicJump (n : ℕ) : ℝ := (n : ℝ)⁻¹ * ∑ j : Fin n, (j - n : ℝ)
theorem adicFiltration_eq_pow : P.adicFiltration O ι n =
    Filtration.pow (P.adicFiltration O Unit n) ι := by
  have lax : IsLax (M := (P.adicQuotient O n).toValuedModule) (algebraMap O R) (·.1) :=
    ⟨fun _ _ _ => (mem_hom_iff rfl).1⟩
  refine RealFiltration.ext fun a => Subtype.ext ?_
  calc _ = Sub.box fun _ : ι => ((P.adicFiltration O Unit n).step a).1 := by
        rw [coe_step_adicFiltration, ball_eq_box, coe_step_adicFiltration]
    _ = _ := (lax.map_box _).symm
variable (n) in
theorem map_step_adicFiltration_le {c : O} {e : ℕ}
    (mem : algebraMap O R c ∈ (P.ballInterval e).annihilator) [DecidableEq ι] (a : ℝ) :
    ((P.adicFiltration O ι n).step a).map (c • 1) ≤ (P.adicFiltration O ι n).step (a + e) := by
  let t := (c • 1 : Matrix ι ι O).mapAlgebraMap R
  have divisible : t ∈ (P.ball 0 ι).hom (P.ball e ι) := by
    refine (P.ballInterval e).mem_hom_of_map_eq_zero (A := ⊤) (B := ⊥) ?_
    simp [t, Matrix.smul_one_eq_diagonal, Ideal.Quotient.eq_zero_iff_mem.2 mem]
  have maps (s : ℤ) : t ∈ (P.ball (s + 0) ι).hom (P.ball (s + e) ι) := by
    rw [← twist_ball, ← twist_ball]
    exact (P.twist s).isLax.mem_hom t divisible
  let s : ℕ := n - (-⌈a⌉).toNat
  have deeper : P.ball (s + e) ι ≤ ((P.adicFiltration O ι n).step (a + e)).1 := by
    rw [coe_step_adicFiltration, Int.ceil_add_natCast]
    exact ball_antitone (by omega)
  exact Sub.map_le_iff_mem_hom.2 ((mem_hom_iff rfl).2 (Sub.hom_mono le_rfl deeper (maps s)))
theorem inner_indicator_adicFiltration (X : (P.adicQuotient O n).Sub ι) :
    ⟪indicator X, P.adicFiltration O ι n⟫ =
      -((n : ℝ)⁻¹ * ∑ k ∈ .range n, relVal X.1 (P.ball (n - k : ℕ) ι)) := by
  set Ξ := P.adicFiltration O ι n
  have ceil (a : ℝ) : Ξ.step ⌈a⌉ = Ξ.step a := Subtype.ext (by simp [Ξ, coe_step_adicFiltration])
  have bounds : Ξ ∈ Set.Icc (const (-n)) (const (0 : ℕ)) := ofInt_mem_Icc ..
  have step (k : ℕ) : (Ξ.step (-k)).1 = P.ball (n - k : ℕ) ι := by
    simp [Ξ, coe_step_adicFiltration, Int.ceil_neg]
  have total : ⟪indicator X, Ξ⟫ = -∑ k ∈ .range n, relVal X (Ξ.step (-k)) := by
    simp [inner_indicator_eq_sum ceil bounds, relVal]
  have length (k : ℕ) : relVal X.1 (P.ball (n - k : ℕ) ι) = n * relVal X (Ξ.step (-k)) :=
    step k ▸ Subquotient.relVal_coe X _
  simp [total, length, ← Finset.mul_sum, NeZero.ne]
theorem antitone_inner_indicator_adicFiltration :
    Antitone fun X : (P.adicQuotient O n).Sub ι => ⟪indicator X, P.adicFiltration O ι n⟫ :=
  fun X Y le => by
    simp only [inner_indicator_adicFiltration]
    gcongr
    exact relVal_mono (coe_le_coe.2 le) le_rfl
end Level
section Graded
variable {P : PlaceModule R} (ℓ : k →+* R ⧸ (P.ballInterval 1).annihilator) (j : ℕ) (X : P.Sub ι)
noncomputable def leadingTerms : ((P.ballInterval 1).rankModule ℓ).Sub ι :=
  ⟨layer j 1 X, layer_mem_Icc ..⟩
variable (O ι) (n : ℕ+)
noncomputable def graded : MetricLatticeHom ((P.adicQuotient O n).Sub ι)
    (Rescaled (((P.ballInterval 1).rankModule ℓ).Sub (Σ _ : Fin n, ι)) n) :=
  let gr (A : (P.adicQuotient O n).Sub ι) := Sub.pi (.refl _) fun j : Fin n => leadingTerms ℓ j A.1
  have length (A) : dim (gr A) = n * dim A := by
    have term (j : ℕ) : val (layer j 1 A.1) =
        (1 : ℕ) * dim (leadingTerms ℓ j A.1) + val (P.ball (1 : ℕ) ι) :=
      Subquotient.val_coe (leadingTerms ℓ j A.1)
    have degree : val A.1 = n * dim A + val (P.ball n ι) := Subquotient.val_coe A
    simpa [gr, dim_pi, Finset.sum_range, Finset.sum_add_distrib, term, degree, val_ball] using
      sum_val_layer n A.2
  { toFun := gr
    monotone' _ _ le := Sub.pi_mono fun j =>
      coe_le_coe.1 ((isLax_layer j 1).monotone (coe_le_coe.2 le))
    val_map A := (div_eq_iff (by simp)).2 ((length A).trans (mul_comm ..))
    map_top' := show gr ⊤ = ⊤ from eq_of_le_of_val_le le_top (by simp [length, dim_top]) }
theorem map_graded_adicFiltration : (P.adicFiltration O ι n).map (graded O ι ℓ n) =
    rescale n (Filtration.pi (.refl _) fun j : Fin n => const (j - n)) := by
  refine RealFiltration.ext fun a => congrArg (Sub.pi _) (funext fun j => Subtype.ext ?_)
  let m : ℕ := n - (-⌈a⌉).toNat
  have jump : a ≤ j - n ↔ m ≤ j := by
    rw [← Int.cast_natCast j, ← Int.cast_natCast n, ← Int.cast_sub, ← Int.ceil_le]
    omega
  calc layer j 1 (P.ball m ι) = P.ball (min (max 0 (-j.1 + m)) 1) ι := layer_ball ..
    _ = P.ball (if m ≤ j then 0 else 1) ι := congrArg (P.ball · ι) (by omega)
    _ = _ := by
      simp only [step_const, jump]
      split_ifs <;> rfl
end Graded
namespace IntegralStructure
variable {M : RankModule K} {P : PlaceModule R} (L : P.IntegralStructure O M) {σ : O →+* k}
variable (n : ℕ) [NeZero n]
section Scalars
variable {ℓ : k →+* R ⧸ (P.ballInterval n).annihilator} (above : ℓ.comp σ = algebraMap O _)
noncomputable def reductionAlong : M.Reduction σ ((P.ballInterval n).rankModule ℓ) :=
  let red {ι} [Fintype ι] (S : M.Sub ι) : ((P.ballInterval n).rankModule ℓ).Sub ι :=
    ⟨L.lattice S n, (L.isRay S).mem_Icc n⟩
  { app := red
    isLax := ⟨fun t S T maps => (mem_hom_iff (A := red S) (B := red T) congr(t.map $above)).2
      ((L.isLax_lattice n).mem_hom t maps)⟩
    val_sub S T := (Subquotient.val_sub (red S) (red T)).trans <| by
      simp [red, val_lattice, ← mul_sub, NeZero.ne] }
variable {L} in
theorem isEquivariant_reductionAlong {φ : M.Hom M} {g : P.symmetries}
    (equivariant : L.IsEquivariant φ (P.rayAction g)) :
    (L.reductionAlong n above).IsEquivariant φ (P.quotientAction ℓ g) :=
  fun S => Subtype.ext (lattice_app equivariant S n)
variable (t : Matrix κ ι O) (S : M.Sub ι)
theorem coe_map_reductionAlong : (((L.reductionAlong n above).app S).map (t.map σ)).1 =
    (L.lattice S n).mapSup (t.mapAlgebraMap R) (P.ball n κ) := coe_mapSup congr(t.map $above)
theorem mul_dist_map_eq_truncatedIndex : letI r := L.reductionAlong n above
    n * dist (r.app (S.map (t.mapAlgebraMap K))) ((r.app S).map (t.map σ)) =
      L.truncatedIndex t S n := by
  have lax := coe_le_coe.2 ((L.reductionAlong n above).map_app_le t S)
  rw [truncatedIndex, ← L.coe_map_reductionAlong n above, dist_comm]
  exact (Subquotient.dist_coe ..).symm.trans (dist_of_le lax)
end Scalars
noncomputable def reduction : M.Reduction (.id O) (P.adicQuotient O n) :=
  L.reductionAlong n rfl
theorem inner_indicator_map_reduction (t : Matrix κ ι O) (S : M.Sub ι) :
    ⟪indicator (((L.reduction n).app S).map t), P.adicFiltration O κ n⟫ =
      meanAdicJump n * dim (S.map (t.mapAlgebraMap K)) +
        (n : ℝ)⁻¹ * ∑ k ∈ .range n, L.truncatedIndex t S (n - k) := by
  let X := (L.lattice S n).mapSup (t.mapAlgebraMap R) (P.ball n κ)
  have image : (((L.reduction n).app S).map t).1 = X :=
    L.coe_map_reductionAlong (σ := .id O) n rfl ..
  have length (j : Fin n) : relVal X (P.ball (n - j : ℕ) κ) =
      -((j - n) * dim (S.map (t.mapAlgebraMap K)) + L.truncatedIndex t S (n - j)) := by
    rw [relVal_eq_val_sup_sub, (L.isRay S).mapSup_sup_ball _ isRay_ball (Nat.sub_le ..),
      ← Sub.conditions, conditions_lattice]
    push_cast [j.2.le]
    ring
  calc
    _ = -((n : ℝ)⁻¹ * ∑ j : Fin n, relVal X (P.ball (n - j : ℕ) κ)) := by
        rw [inner_indicator_adicFiltration, image, Finset.sum_range]
    _ = _ := by
        simp only [length, Finset.sum_neg_distrib, mul_neg, neg_neg, Finset.sum_add_distrib,
          ← Finset.sum_mul, mul_add, meanAdicJump, mul_assoc, Finset.sum_range]
theorem inner_map_adicFiltration (y : RealFiltration (M.Sub ι)) :
    ⟪y.map (L.reduction n).subspaceHom, P.adicFiltration O ι n⟫ = meanAdicJump n * y.mean := by
  classical
  have index (S k) : L.truncatedIndex (1 : Matrix ι ι O) S k = 0 := by
    simp [truncatedIndex, ((L.isRay S).mem_Icc k).1]
  have weight (S : M.Sub ι) : ⟪indicator ((L.reduction n).subspaceHom S),
      P.adicFiltration O ι n⟫ = meanAdicJump n * val S := by
    simpa [index] using! L.inner_indicator_map_reduction n (1 : Matrix ι ι O) S
  simp only [inner_eq_lovasz (y.map _), lovasz_map, weight, lovasz_const_mul, mean]
end IntegralStructure
end PlaceModule
end

-- New.Foundations.Place.Pairing
section
open Filter Topology Set MeasureTheory MetricLattice CatZeroCone RealFiltration
  ValuedModule RankModule FiltrationPairing
open scoped NNReal RealInnerProductSpace
namespace PlaceModule.IntegralStructure
variable {O K R ι κ : Type} [CommRing O] [CommRing K] [Algebra O K] [CommRing R] [Algebra O R]
    [Fintype ι] [Fintype κ]
  {M : RankModule K} {P : PlaceModule R} (L : P.IntegralStructure O M)
  (y x : RealFiltration (M.Sub ι))
section Level
noncomputable def reesFiltration (n : ℕ) [NeZero n] :
    RealFiltration ((P.adicQuotient O n).Sub ι) :=
  (ConeAdd.coneAdd (P.adicFiltration O ι n) (x.map (L.reduction n).subspaceHom))
theorem reesFiltration_shift (c : ℝ) (n : ℕ) [NeZero n] :
    L.reesFiltration (x.shift c) n = (L.reesFiltration x n).shift c := by
  rw [reesFiltration, map_shift, coneAdd_shift, reesFiltration]
variable (n : ℕ+) {k : Type} [CommRing k] {σ : O →+* k}
  {ℓ : k →+* R ⧸ (P.ballInterval 1).annihilator} (above : ℓ.comp σ = algebraMap O _)
theorem map_graded : (RealFiltration.map (graded O ι ℓ n)) (y.map (L.reduction n).subspaceHom) = (rescale n (Filtration.pi (J := Fin n) (Equiv.refl _) (fun _ => (RealFiltration.map (Reduction.subspaceHom (reductionAlong L 1 above))) y))) :=
  RealFiltration.ext fun _ => congrArg (Sub.pi _) <| funext fun j =>
    Subtype.ext ((L.isRay _).layer_eq j.2)
theorem inner_reesFiltration_sub_le : letI y' := y.map (L.reduction n).subspaceHom
    ⟪y', L.reesFiltration x n⟫ - ⟪y', (adicFiltration O ι P n)⟫ ≤ ⟪(RealFiltration.map (Reduction.subspaceHom (reductionAlong L 1 above))) y, (RealFiltration.map (Reduction.subspaceHom (reductionAlong L 1 above))) x⟫ := by
  let f := (L.reduction n).subspaceHom (ι := ι)
  have contracts := isNormPreservingContraction_map (graded O ι ℓ n)
  have graded_inner (v w) := calc ⟪(RealFiltration.map (graded O ι ℓ n)) (map f v), (ConeAdd.coneAdd ((RealFiltration.map (graded O ι ℓ n)) (adicFiltration O ι P n)) ((RealFiltration.map (graded O ι ℓ n)) (map f w)))⟫
    _ = (n : ℝ)⁻¹ * ∑ j : Fin n, ⟪(RealFiltration.map (Reduction.subspaceHom (reductionAlong L 1 above))) v, (ConeAdd.coneAdd (const (j - n)) ((RealFiltration.map (Reduction.subspaceHom (reductionAlong L 1 above))) w))⟫ := by
        rw [L.map_graded v n above, L.map_graded w n above, map_graded_adicFiltration,
          ← rescale_coneAdd, ← Filtration.pi_coneAdd, inner_rescale, Filtration.inner_pi]
    _ = (n : ℝ)⁻¹ * ∑ j : Fin n, (⟪(RealFiltration.map (Reduction.subspaceHom (reductionAlong L 1 above))) v, (RealFiltration.map (Reduction.subspaceHom (reductionAlong L 1 above))) w⟫ + (j - n) * v.mean) := by
        simp only [coneAdd_comm (const _), coneAdd_const, inner_shift, mean_map]
    _ = ⟪(RealFiltration.map (Reduction.subspaceHom (reductionAlong L 1 above))) v, (RealFiltration.map (Reduction.subspaceHom (reductionAlong L 1 above))) w⟫ + ⟪v.map f, (adicFiltration O ι P n)⟫ := by
        simp [f, inner_map_adicFiltration, meanAdicJump, Finset.sum_add_distrib, ← Finset.sum_mul,
          mul_add, mul_assoc]
  have preserved : ⟪(RealFiltration.map (graded O ι ℓ n)) (adicFiltration O ι P n), (RealFiltration.map (graded O ι ℓ n)) (x.map f)⟫ ≤ ⟪(adicFiltration O ι P n), x.map f⟫ := by
    simpa [RealFiltration.map_zero, coneAdd_zero, inner_comm] using (graded_inner x 0).le
  refine sub_le_iff_le_add.2 <| calc ⟪y.map f, (ConeAdd.coneAdd (adicFiltration O ι P n) (x.map f))⟫
    _ ≤ ⟪(RealFiltration.map (graded O ι ℓ n)) (y.map f), (RealFiltration.map (graded O ι ℓ n)) ((ConeAdd.coneAdd (adicFiltration O ι P n) (x.map f)))⟫ := contracts.inner_le_inner_map ..
    _ = ⟪(RealFiltration.map (Reduction.subspaceHom (reductionAlong L 1 above))) y, (RealFiltration.map (Reduction.subspaceHom (reductionAlong L 1 above))) x⟫ + ⟪y.map f, (adicFiltration O ι P n)⟫ := by
        rw [contracts.map_coneAdd_of_inner_le preserved, graded_inner]
end Level
noncomputable def pairing : FiltrationPairing (M.Sub ι) 1 :=
  .ofTower (L.reduction · |>.subspaceHom) (P.adicFiltration O ι ·)
variable {x}
theorem pairing_le_inner_reduction {k : Type} [CommRing k] {σ : O →+* k} {ℓ : k →+* _}
    (above : ℓ.comp σ = _)
    (y x : RealFiltration (M.Sub ι)) : letI r := (L.reductionAlong 1 above).subspaceHom
    L.pairing.pair y x ≤ ⟪y.map r, x.map r⟫ :=
  le_of_tendsto' (tendsto_ofTower ..) fun _ => L.inner_reesFiltration_sub_le y x _ above
theorem pairing_action {φ : M.Hom M} {g : P.symmetries}
    (equivariant : L.IsEquivariant φ (P.rayAction g)) (y x : M.Filtration) :
    L.pairing.pair (y.map φ.subspaceHom) (x.map φ.subspaceHom) = L.pairing.pair y x := by
  refine tendsto_nhds_unique ((tendsto_ofTower ..).congr fun n => ?_) (tendsto_ofTower ..)
  let ψ : (P.adicQuotient O n).Hom (P.adicQuotient O n) := P.quotientAction _ g
  let f := ψ.subspaceHom (ι := Unit)
  have fixed : (P.adicFiltration O Unit n).map f = P.adicFiltration O Unit n :=
    RealFiltration.ext fun _ => Subtype.ext (app_ball ..)
  have commutes : (L.reduction n).IsEquivariant φ ψ :=
    isEquivariant_reductionAlong n rfl equivariant
  have embeds := isConeEmbedding_map f ψ.app_inf
  simp only [f, Reduction.map_action _ commutes, ← embeds.map_inner (y.map _), embeds.map_coneAdd,
    fixed]
noncomputable def reesHom (S : M.Sub ι) (x z : M.Filtration) : Submodule O (Matrix κ ι O) :=
  ⨅ (n : ℕ+) (a : ℝ), ((L.reduction n).app S ⊓ (L.reesFiltration (x.pow ι) n).step a).hom
    ((L.reesFiltration (z.pow κ) n).step a)
section ReesHom
variable {t : Matrix κ ι O} {S : M.Sub ι} {x z : M.Filtration}
theorem mem_reesHom : t ∈ L.reesHom S x z ↔ ∀ (n : ℕ+) a, ∀ v ∈ (L.reduction n).app S,
    v ∈ (L.reesFiltration (x.pow ι) n).step a →
      t.onTuples v ∈ (L.reesFiltration (z.pow κ) n).step a := by
  simp [reesHom, Sub.mem_hom]
theorem mem_reesHom_self : t ∈ L.reesHom S x x := L.mem_reesHom.2 fun n a v _ => by
  have power (ι) [Fintype ι] : L.reesFiltration (x.pow ι) n =
      Filtration.pow (L.reesFiltration x n) ι := by
    rw [reesFiltration, adicFiltration_eq_pow, Reduction.map_pow, ← Filtration.pi_coneAdd]
    rfl
  rw [power, power]
  exact Sub.mem_hom.1 (Sub.mem_pow_hom_pow ..) v
theorem mem_reesHom_map_of_mul_eq_one {μ : Type} [Fintype μ] [DecidableEq ι] {r : Matrix κ μ O}
    {i : Matrix μ ι O} {g : Matrix ι μ O} (inverse : g * i = 1) (maps : r * i ∈ L.reesHom S x z) :
    r ∈ L.reesHom (S.map (i.mapAlgebraMap K)) x z := L.mem_reesHom.2 fun n a v hv depth => by
  have reduces {ρ} [Fintype ρ] (u : Matrix ρ μ O) :
      u.onTuples v ∈ (L.reduction n).app (S.map ((u * i).mapAlgebraMap K)) := by
    simpa [← Sub.map_map] using! (L.reduction n).map_app_le u _ (Sub.mem_map.2 ⟨v, hv, rfl⟩)
  have back : g.onTuples v ∈ (L.reduction n).app S := by simpa [inverse] using reduces g
  have same : r.onTuples v = (r * i * g).onTuples v := by
    simpa [Matrix.sub_mul, Matrix.mul_assoc, inverse, sub_eq_zero] using reduces (r - r * i * g)
  rw [same, Matrix.onTuples_mul]
  exact L.mem_reesHom.1 maps n a _ back (L.mem_reesHom.1 L.mem_reesHom_self n a v hv depth)
theorem smul_mem_reesHom (maps : t ∈ L.reesHom S x z) {a : O} {e : ℕ}
    (mem : algebraMap O R a ∈ (P.ballInterval e).annihilator) :
    a • t ∈ L.reesHom S x (z.shift (-e)) := L.mem_reesHom.2 fun n c v hv depth => by
  classical
  let Ξ := P.adicFiltration O κ n
  let w := (z.pow κ).map (L.reduction n).subspaceHom
  have raises (b : ℝ) : (Ξ.step b).map (a • 1) ≤ (Ξ.shift (-e)).step b := by
    simpa [step_shift] using map_step_adicFiltration_le n mem b
  have keeps (b : ℝ) : (w.step b).map (a • 1) ≤ w.step b :=
    Sub.map_le_iff_mem_hom.2 (Submodule.smul_mem _ a ((P.adicQuotient O n).one_mem _))
  have scalar : (((ConeAdd.coneAdd Ξ w)).step c).map (a • 1) ≤ ((ConeAdd.coneAdd (Ξ.shift (-e)) w)).step c :=
    map_step_coneAdd_le (fun _ _ => (Sub.gc_map_comap _).l_sup) raises keeps c
  rw [Filtration.shift_pow, reesFiltration_shift, reesFiltration, ← shift_coneAdd]
  exact scalar (Sub.mem_map.2 ⟨_, L.mem_reesHom.1 maps n c v hv depth, by simp⟩)
theorem mem_reesHom_of_map_le {t : Matrix Unit ι O} {α e : ℝ≥0} {c : ℝ}
    (le : S.map (t.mapAlgebraMap K) ≤ (e • x).step c) :
    t ∈ L.reesHom S (α • x) (((α + e) • x).shift (-c)) :=
    L.mem_reesHom.2 fun n a v hv depth => by
  let Ξ := L.reesFiltration (α • x) n
  let w := (e • x).map (L.reduction n).subspaceHom
  have reduced : t.onTuples v ∈ w.step c :=
    Sub.mem_hom.1 ((L.reduction n).isLax.mem_hom t (Sub.map_le_iff_mem_hom.1 le)) v hv
  have keeps : t.onTuples v ∈ Ξ.step a := by
    simpa only [Filtration.pow_unit] using
      L.mem_reesHom.1 (L.mem_reesHom_self (t := t)) n a v hv depth
  have target : L.reesFiltration ((α + e) • x) n = (ConeAdd.coneAdd Ξ w) := by
    simp [Ξ, w, reesFiltration, RealFiltration.map_smul, coneAdd_smul_coneAdd_smul]
  rw [Filtration.pow_unit, reesFiltration_shift, target, step_shift, sub_neg_eq_add]
  exact step_inf_step_le_step_coneAdd Ξ w a c (Sub.mem_inf.2 ⟨keeps, reduced⟩)
end ReesHom
section Index
section Image
variable {p : Matrix κ ι O} {A : M.Sub ι} (bounded : L.HasFiniteIndex p A)
include bounded
theorem tendsto_index : Tendsto (fun n : ℕ+ => (⟪RealFiltration.indicator (Sub.map p (Reduction.app (reduction L n) A)), adicFiltration O _ P n⟫) - meanAdicJump n * dim (Sub.map (Matrix.mapAlgebraMap K p) A))
    (hyperfilter ℕ+) (𝓝 (L.index p A)) := by
  let i (k) := L.truncatedIndex p A (k + 1)
  have limit : Tendsto i atTop (𝓝 (L.index p A)) :=
    (tendsto_atTop_ciSup (L.truncatedIndex_mono p A) bounded).comp (tendsto_add_atTop_nat 1)
  refine (limit.cesaro.comp PNat.tendsto_hyperfilter_atTop).congr fun n => ?_
  rw [inner_indicator_map_reduction, add_sub_cancel_left, Function.comp, ← Finset.sum_range_reflect]
  exact congrArg _ (Finset.sum_congr rfl fun k mem => congrArg (L.truncatedIndex p A) (by grind))
theorem mul_dist_le_index (n : ℕ+) : n * dist ((L.reduction n).app (Sub.map (Matrix.mapAlgebraMap K p) A)) (Sub.map p (Reduction.app (reduction L n) A)) ≤ L.index p A :=
  (L.mul_dist_map_eq_truncatedIndex (σ := .id O) n rfl p A).trans_le (le_ciSup bounded _)
theorem tendsto_pair_indicator_add_index (x) :
    Tendsto
      (fun n : ℕ+ => ⟪indicator (Sub.map p (Reduction.app (reduction L n) A)), L.reesFiltration x n⟫ - meanAdicJump n * dim (Sub.map (Matrix.mapAlgebraMap K p) A))
      (hyperfilter ℕ+) (𝓝 (L.pairing.pair (indicator (Sub.map (Matrix.mapAlgebraMap K p) A)) x + L.index p A)) := by
  refine .congr (fun n => sub_add_sub_cancel _ (⟪RealFiltration.indicator (Sub.map p (Reduction.app (reduction L n) A)), adicFiltration O _ P n⟫) _) ?_
  exact (tendsto_ofTower_indicator x _ (L.mul_dist_le_index bounded)).add
    (L.tendsto_index bounded)
end Image
theorem pair_indicator_add_index_le {μ ν : Type} [Fintype μ] [Fintype ν] {p : Matrix ι μ O} {A}
    {q : Matrix κ ν O} {B} {t : Matrix κ ι O} {x z : M.Filtration} :
    let j {ι μ : Type} [Fintype ι] [Fintype μ] (p : Matrix ι μ O) (A : M.Sub μ)
        (x : M.Filtration) :=
      L.pairing.pair (indicator (A.map (p.mapAlgebraMap K))) (x.pow ι) + L.index p A
    let r := (t * p).fromCols q
    let D := A.directSum B
    let Z := D.infKer (r.mapAlgebraMap K)
    t ∈ L.reesHom (A.map (p.mapAlgebraMap K)) x z → L.HasFiniteIndex p A → L.HasFiniteIndex q B →
      L.HasFiniteIndex (p.fromCols 0) Z → L.HasFiniteIndex r D →
    j p A x + j q B z ≤ j (p.fromCols 0) Z x + j r D z := by
  intro j r D Z maps hA hB hZ hD
  set u := p.fromCols (0 : Matrix ι ν O) with u_eq
  let N (n : ℕ+) := ((L.reduction n).app D).infKer r
  let C (n : ℕ+) := (N n).map u
  let E (n : ℕ+) := L.reesFiltration (x.pow ι) n
  let F (n : ℕ+) := L.reesFiltration (z.pow κ) n
  have supermodular (n : ℕ+) : ⟪indicator (Sub.map p (Reduction.app (reduction L n) A)), E n⟫ + ⟪indicator (Sub.map q (Reduction.app (reduction L n) B)), F n⟫ ≤
      ⟪indicator (C n), E n⟫ + ⟪indicator (Sub.map r (Reduction.app (reduction L n) D)), F n⟫ := by
    have sum : (L.reduction n).app D = ((L.reduction n).app A).directSum ((L.reduction n).app B) :=
      (L.reduction n).isLax.map_directSum A B
    have meet : C n = (Sub.map p (Reduction.app (reduction L n) A)).infComap t (Sub.map q (Reduction.app (reduction L n) B)) := by
      simp only [C, N, sum, r, u_eq, Sub.map_infKer_directSum]
    have join : (Sub.map r (Reduction.app (reduction L n) D)) = (Sub.map p (Reduction.app (reduction L n) A)).mapSup t (Sub.map q (Reduction.app (reduction L n) B)) := by
      simp only [sum, r, Sub.map_directSum_mul_fromCols]
    have inside : (Sub.map p (Reduction.app (reduction L n) A)) ≤ (L.reduction n).app (A.map (p.mapAlgebraMap K)) :=
      (L.reduction n).map_app_le p A
    simp only [reesHom, Submodule.mem_iInf] at maps
    have steps (a) : t ∈ ((Sub.map p (Reduction.app (reduction L n) A)) ⊓ (E n).step a).hom ((F n).step a) :=
      Sub.hom_mono (inf_le_inf_right _ inside) le_rfl (maps n a)
    rw [meet, join]
    exact inner_indicator_supermodular steps _
  have antitone (n : ℕ+) : (⟪RealFiltration.indicator (C n), adicFiltration O _ P n⟫) ≤ (⟪RealFiltration.indicator (Sub.map u (Reduction.app (reduction L n) Z)), adicFiltration O _ P n⟫) :=
    antitone_inner_indicator_adicFiltration (Sub.map_mono u ((L.reduction n).app_infKer_le r D))
  have excess (n : ℕ+) := calc n * dist (Sub.map u (Reduction.app (reduction L n) Z)) (C n)
    _ ≤ n * dist ((L.reduction n).app Z) (N n) := by grw [RankModule.dist_map_le]
    _ = n * dist ((L.reduction n).app (D.map (r.mapAlgebraMap K))) (Sub.map r (Reduction.app (reduction L n) D)) :=
        congrArg _ <| by
          simpa only [Reduction.app_bot] using! (L.reduction n).dist_app_infComap D r ⊥
    _ ≤ L.index r D := L.mul_dist_le_index hD n
  let U := Z.map (u.mapAlgebraMap K)
  have near (n : ℕ+) : n * dist ((L.reduction n).app U) (C n) ≤ L.index u Z + L.index r D := by
    grw [dist_triangle _ (Sub.map u (Reduction.app (reduction L n) Z)), mul_add, L.mul_dist_le_index hZ n, excess n]
  have cut : Tendsto (fun n => ⟪indicator (C n), E n⟫ - (⟪RealFiltration.indicator (C n), adicFiltration O _ P n⟫)) (hyperfilter ℕ+)
      (𝓝 (L.pairing.pair (indicator U) (x.pow ι))) := tendsto_ofTower_indicator _ _ near
  let S := A.map (p.mapAlgebraMap K)
  let T := B.map (q.mapAlgebraMap K)
  let V := D.map (r.mapAlgebraMap K)
  have meet : U = S.infComap (t.mapAlgebraMap K) T := by
    simp [S, T, U, Z, D, r, u_eq, Matrix.fromCols_map, Sub.map_infKer_directSum]
  have join : V = S.mapSup (t.mapAlgebraMap K) T := by
    simp [S, T, V, D, r, Matrix.fromCols_map, Sub.map_directSum_mul_fromCols]
  have rank : dim V + dim U = dim S + dim T := by rw [meet, join, val_mapSup_add_val_infComap]
  have left : Tendsto (fun n : ℕ+ => (⟪indicator (Sub.map p (Reduction.app (reduction L n) A)), E n⟫ - meanAdicJump n * dim S) +
      (⟪indicator (Sub.map q (Reduction.app (reduction L n) B)), F n⟫ - meanAdicJump n * dim T))
      (hyperfilter ℕ+) (𝓝 (j p A x + j q B z)) :=
    (L.tendsto_pair_indicator_add_index hA _).add (L.tendsto_pair_indicator_add_index hB _)
  have right : Tendsto (fun n : ℕ+ =>
      (⟪indicator (C n), E n⟫ - (⟪RealFiltration.indicator (C n), adicFiltration O _ P n⟫) + ((⟪RealFiltration.indicator (Sub.map u (Reduction.app (reduction L n) Z)), adicFiltration O _ P n⟫) - meanAdicJump n * dim U)) +
      (⟪indicator (Sub.map r (Reduction.app (reduction L n) D)), F n⟫ - meanAdicJump n * dim V))
      (hyperfilter ℕ+) (𝓝 (j u Z x + j r D z)) :=
    (cut.add (L.tendsto_index hZ)).add (L.tendsto_pair_indicator_add_index hD _)
  refine le_of_tendsto_of_tendsto' left right fun n => ?_
  linear_combination supermodular n + antitone n + meanAdicJump n * rank
end Index
end PlaceModule.IntegralStructure
end

-- New.Foundations.Filtration.Events
section
open Set MetricLattice CompleteMetricLattice CatZeroCone
open scoped NNReal RealInnerProductSpace
open Finset
theorem Sublattice.IsDistributive.relVal_le_sum {L T : Type*} [Lattice L] [ValuedLattice L]
    [Fintype T] {D : Sublattice L} (h : D.IsDistributive) {U : Set L} (finite : U.Finite)
    (sub : U ⊆ D) {A B : T → L} {V J : L} (hV : V ∈ D) (hJ : J ∈ D)
    (cover : ∀ V' ≤ V, ∀ J' ≥ J, ¬V' ≤ J' → (∀ X ∈ U, V' ≤ X ∨ X ≤ J') → ∃ t, V' ≤ A t ∧ B t ≤ J') :
    relVal V J ≤ ∑ t, relVal (V ⊓ A t) (J ⊔ B t) := by
  induction U, finite using Set.Finite.induction_on generalizing V J with
  | empty =>
    have nonneg (t) (_ : t ∈ Finset.univ) := relVal_nonneg (V ⊓ A t) (J ⊔ B t)
    by_cases le : V ≤ J
    · exact (relVal_of_le le).trans_le (sum_nonneg nonneg)
    obtain ⟨t, le, ge⟩ := cover V le_rfl J le_rfl le (by simp)
    grw [← single_le_sum nonneg (mem_univ t), inf_of_le_left le, sup_of_le_left ge]
  | @insert X U _ _ ih =>
    obtain ⟨hX, sub⟩ := Set.insert_subset_iff.1 sub
    have inside := ih sub (D.inf_mem hV hX) hJ (by grind [le_inf_iff])
    have outside := ih sub hV (D.sup_mem hX hJ) (by grind [sup_le_iff])
    have additive : relVal V J = relVal (V ⊓ X) J + relVal V (X ⊔ J) := by
      rw [relVal, relVal, relVal, h V hV X hX J hJ, inf_assoc, inf_inf_distrib_left V X]
      linarith [val_sup_add_val_inf (V ⊓ X) (V ⊓ J)]
    have parts (t) : relVal (V ⊓ X ⊓ A t) (J ⊔ B t) + relVal (V ⊓ A t) (X ⊔ J ⊔ B t) ≤
        relVal (V ⊓ A t) (J ⊔ B t) := by
      simp only [relVal, inf_right_comm V X, inf_assoc (V ⊓ A t), sup_assoc]
      linarith [val_inf_supermodular (V ⊓ A t) X (J ⊔ B t)]
    grw [additive, inside, outside, ← sum_add_distrib, parts]
namespace RealFiltration
variable {L ι : Type*} [CompleteMetricLattice L] {u : ι → RealFiltration L} {c : ι → ℝ}
    {s : Finset ι} {V J : L}
theorem le_step_coneSum (h : ∀ i, V ≤ (u i).step (c i)) : V ≤ (coneSum s u).step (∑ i ∈ s, c i) :=
  coneSum_induction_on (P := fun t x => V ≤ step x (∑ i ∈ t, c i)) s
    (by simp [step_zero]) fun i _ _ _ _ ih => by
    grw [sum_cons, ← step_inf_step_le_step_coneAdd, ← ih, ← h, inf_idem]
theorem step_coneSum_le (h : ∀ i, ∀ a > c i, (u i).step a ≤ J) :
    ∀ a > ∑ i ∈ s, c i, (coneSum s u).step a ≤ J := by
  refine coneSum_induction_on
    (P := fun t x => ∀ a > ∑ i ∈ t, c i, step x a ≤ J) s ?_ fun i _ t _ _ ih a lt => ?_
  · simp +contextual [step_zero, ← not_lt]
  · rw [sum_cons] at lt
    obtain ⟨b, low, high⟩ := exists_between (lt_sub_iff_add_lt.2 lt)
    grw [← add_sub_cancel b a, step_coneAdd_le_sup, h i b low, ih _ (lt_sub_comm.1 high), sup_idem]
variable [Fintype ι] {R : ℝ} (pos : 0 < R)
include pos
theorem relVal_iInf_step_le : relVal ⊤ (⨅ i, (u i).step (-R)) ≤ (∑ i, ‖u i‖ ^ 2) / R ^ 2 := by
  have chebyshev (i) : relVal ⊤ ((u i).step (-R)) * R ^ 2 ≤ ‖u i‖ ^ 2 := by
    simpa [tail_eq, relVal, pos.le] using (u i).tail_mul_sq_le (-R)
  grw [← inf_univ_eq_iInf, relVal_finset_inf_le_sum, le_div_iff₀ (by positivity), sum_mul,
    chebyshev]
theorem val_iSup_step_le : val (⨆ i, (u i).step R) ≤ (∑ i, ‖u i‖ ^ 2) / R ^ 2 := by
  grw [← sup_univ_eq_iSup, val_finset_sup_le_sum, le_div_iff₀ (by positivity), sum_mul]
  exact sum_le_sum fun i _ => by simpa [tail_eq, pos.not_ge] using (u i).tail_mul_sq_le R
theorem relVal_le_add_sum_of_cover [Nonempty ι] {D : Sublattice L} (distrib : D.IsDistributive)
    (mem : ∀ i, (u i).StepsIn D) {H : L} (hH : H ∈ D) {n : ℕ} {e : ℕ → ℝ} (first : e 0 = -R)
    (last : e n = R) {T : Type*} [Fintype T] {A B : T → L}
    (cover : ∀ (V J : L) (k : ι → Fin n) (_nonempty : ¬V ≤ J) (_fails : H ≤ J)
      (_above : ∀ i, V ≤ (u i).step (e (k i)))
      (_below : ∀ i, (u i).step (e (k i + 1)) ≤ J),
      ∃ t, V ≤ A t ∧ B t ≤ J) :
    relVal ⊤ H ≤ 2 * (∑ i, ‖u i‖ ^ 2) / R ^ 2 + ∑ t, relVal (A t) (B t) := by
  let V₀ := ⨅ i, (u i).step (-R)
  let J₀ := ⨆ i, (u i).step R
  let U := Set.range fun q : ι × Fin (n + 1) => (u q.1).step (e q.2)
  have covered (V) (le : V ≤ V₀) (J) (ge : J₀ ⊔ H ≤ J) (ne : ¬V ≤ J)
      (decided : ∀ X ∈ U, V ≤ X ∨ X ≤ J) : ∃ t, V ≤ A t ∧ B t ≤ J := by
    have interval (i) : ∃ k : Fin n, V ≤ (u i).step (e k) ∧ (u i).step (e (k + 1)) ≤ J := by
      by_contra! climb
      have all (k : Fin (n + 1)) : V ≤ (u i).step (e k) := by
        induction k using Fin.induction with
        | zero => exact first ▸ le_iInf_iff.1 le i
        | succ k ih => exact (decided _ ⟨(i, k.succ), rfl⟩).resolve_right (climb k ih)
      exact ne ((all (.last n)).trans (last ▸ iSup_le_iff.1 (le_sup_left.trans ge) i))
    choose k above below using interval
    exact cover V J k ne (le_sup_right.trans ge) above below
  have hV : V₀ ∈ D := D.infClosed.iInf_mem_of_nonempty fun _ => mem ..
  have hJ : J₀ ∈ D := D.supClosed.iSup_mem_of_nonempty fun _ => mem ..
  have union : relVal V₀ (J₀ ⊔ H) ≤ ∑ t, relVal (V₀ ⊓ A t) (J₀ ⊔ H ⊔ B t) :=
    distrib.relVal_le_sum U.toFinite (range_subset_iff.2 fun _ => mem ..) hV
      (D.sup_mem hJ hH) covered
  calc relVal ⊤ H ≤ relVal ⊤ V₀ + (relVal V₀ (J₀ ⊔ H) + val J₀) := by
        grw [relVal_triangle ⊤ V₀, relVal_le_relVal_sup_add_val V₀ H J₀]
    _ ≤ _ := by
        grw [relVal_iInf_step_le pos, val_iSup_step_le pos, union,
          relVal_mono inf_le_right le_sup_right]
        exact le_of_eq (by ring)
end RealFiltration
end

-- New.Foundations.RankModule.Levels
section
open ValuedModule
variable {R : Type} [CommRing R] {M : RankModule R}
def RankModule.stabilizer (𝒮 : Set M.Filtration) : Subalgebra R (Module.End R M.Carrier) where
  carrier := {u | ∀ x ∈ 𝒮, ∀ a, ∀ v ∈ (x.step a).toSubmodule, u v ∈ (x.step a).toSubmodule}
  mul_mem' h h' x hx a v hv := h x hx a _ (h' x hx a v hv); add_mem' h h' x hx a v hv := add_mem (h x hx a v hv) (h' x hx a v hv)
  algebraMap_mem' c _ _ _ _ hv := Submodule.smul_mem _ c hv
namespace RealFiltration.Splitting
open Submodule (projection_apply_mem sub_projection_mem projection_apply_of_mem_left
  projection_apply_of_mem_right)
variable (n : Splitting (M.Sub Unit)) {m : Splitting (M.Sub Unit)} (a : ℝ) {v : M.Carrier}
theorem isCompl_step_below : IsCompl (n.up.step a).toSubmodule (n.below a).toSubmodule := by
  have splits : n.Splits 0 := by simp [Splits, CatZeroCone.Splits]
  have spans : n.up.step a ⊔ n.below a = ⊤ := by
    simpa [step_zero] using splits.step_le_inf_sup_inf 0 a
  refine ⟨disjoint_iff.2 ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rw [← Sub.toSubmodule_inf, (n.disjoint_step_below a).eq_bot, Sub.toSubmodule_bot]
  · simp [← Sub.toSubmodule_sup, spans]
noncomputable def projection : Module.End R M.Carrier :=
  Submodule.projection _ _ (n.isCompl_step_below a)
theorem projection_mem : n.projection a ∈ M.stabilizer {x | n.Splits x} := fun x hx c v hv => by
  obtain ⟨u, hu, d, hd, rfl⟩ :=
    Submodule.mem_sup.1 ((Sub.toSubmodule_sup ..).le (hx.step_le_inf_sup_inf c a hv))
  have compl := n.isCompl_step_below a
  rw [map_add, projection, projection_apply_of_mem_left compl (Sub.mem_inf.1 hu).2,
    projection_apply_of_mem_right compl (Sub.mem_inf.1 hd).2, add_zero]
  exact (Sub.mem_inf.1 hu).1
variable (r : ℕ)
noncomputable def level (l : Fin (r + 1)) : Module.End R M.Carrier :=
  (if l = 0 then 1 else n.projection l) - if l = .last r then 0 else n.projection (l + 1)
variable {r} {k l : Fin (r + 1)}
theorem level_mem_stabilizer : n.level r l ∈ M.stabilizer {x | n.Splits x} :=
  sub_mem (ite_mem.2 ⟨fun _ => one_mem _, fun _ => n.projection_mem _⟩)
    (ite_mem.2 ⟨fun _ => zero_mem _, fun _ => n.projection_mem _⟩)
variable {n}
theorem level_apply_mem_step (hv : l = 0 → v ∈ (n.up.step 0).toSubmodule) :
    n.level r l v ∈ (n.up.step l).toSubmodule := by
  have above (a : ℝ) (le : l ≤ a) : n.projection a v ∈ (n.up.step l).toSubmodule :=
    n.up.antitone_step le (projection_apply_mem (n.isCompl_step_below a) v)
  refine sub_mem ?_ ?_ <;> split_ifs <;> simp_all
theorem step_le_ker_level (ne : l ≠ .last r) (above : l + 1 ≤ a) :
    (n.up.step a).toSubmodule ≤ (n.level r l).ker := fun v hv => by
  have fixed (b : ℝ) (le : b ≤ l + 1) : n.projection b v = v :=
    projection_apply_of_mem_left _ (n.up.antitone_step (le.trans above) hv)
  simp [level, ne, DFunLike.ite_apply, fixed]
theorem level_mul_level (up : m.up = n.up) (lt : k < l) : n.level r k * m.level r l = 0 :=
  LinearMap.ext fun _ => step_le_ker_level l (ne_top_of_lt lt) (mod_cast Nat.succ_le_of_lt lt) <|
    up ▸ level_apply_mem_step (absurd · (ne_bot_of_gt lt))
theorem level_apply_mem_below (ne : l ≠ .last r) :
    n.level r l v ∈ (n.below (l + 1)).toSubmodule := by
  have rest (a : ℝ) (le : a ≤ l + 1) : v - n.projection a v ∈ (n.below (l + 1)).toSubmodule :=
    n.below_mono le (sub_projection_mem (n.isCompl_step_below a) v)
  obtain rfl | pos := eq_or_ne l 0
  · simpa [level, ne] using rest _ le_rfl
  · simpa [level, ne, pos] using sub_mem (rest _ le_rfl) (rest l (by simp))
theorem below_le_ker_level (ne : l ≠ 0) (below : a ≤ l) :
    (n.below a).toSubmodule ≤ (n.level r l).ker := fun v hv => by
  have zero (b : ℝ) (le : l ≤ b) : n.projection b v = 0 :=
    projection_apply_of_mem_right _ (n.below_mono (below.trans le) hv)
  simp [level, ne, DFunLike.ite_apply, zero]
variable (n r) in
theorem completeOrthogonalIdempotents_level : CompleteOrthogonalIdempotents (n.level r) := by
  refine .iff_ortho_complete.2 ⟨fun k l ne => ?orthogonal, ?complete⟩
  case orthogonal =>
    obtain lt | lt := ne.lt_or_gt
    · exact level_mul_level rfl lt
    · exact LinearMap.ext fun _ => below_le_ker_level (l + 1) (ne_bot_of_gt lt)
        (mod_cast Nat.succ_le_of_lt lt) (level_apply_mem_below (ne_top_of_lt lt))
  case complete =>
    simp only [level, Finset.sum_sub_distrib]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp
variable (m n : Splitting (M.Sub Unit)) (r : ℕ) (τ : R)
noncomputable def torus : Module.End R M.Carrier := ∑ l : Fin _, τ ^ (l : ℕ) • n.level r l
noncomputable def transition : Module.End R M.Carrier :=
  ∑ k : Fin _, ∑ l : Fin _, τ ^ (k - l : ℕ) • (m.level r k * n.level r l)
variable {m n} (up : n.up = m.up)
include up
theorem transition_eq_torus_mul_torus (t : Rˣ) :
    m.transition n r t = m.torus r t * n.torus r (t⁻¹ : Rˣ) := by
  simp only [torus, transition, Finset.sum_mul_sum, smul_mul_smul_comm]
  congr! 2 with k _ l
  obtain lt | le := lt_or_ge k l
  ·
    simp [level_mul_level up lt]
  ·
    have scalar : t ^ (k - l : ℕ) = t ^ (k : ℕ) * t⁻¹ ^ (l : ℕ) := by rw [pow_sub t le, inv_pow]
    norm_cast
    rw [scalar]
theorem transition_mul_transition : m.transition n r τ * n.transition m r τ = 1 := by
  have hm := m.completeOrthogonalIdempotents_level r
  have hn := n.completeOrthogonalIdempotents_level r
  let path (k j l) := m.level r k * n.level r j * m.level r l
  have factor (k j l : Fin _) : τ ^ (k - j + (j - l) : ℕ) • path k j l =
      τ ^ (k - l : ℕ) • path k j l := by
    obtain lt | le := lt_or_ge k j
    · simp [path, level_mul_level up lt]
    obtain lt | le' := lt_or_ge j l
    · simp [path, mul_assoc, level_mul_level up.symm lt]
    · rw [Nat.sub_add_sub_cancel le le']
  calc _ = ∑ j : Fin _, ∑ l : Fin _, ∑ k : Fin _, τ ^ (k - j + (j - l) : ℕ) • path k j l := by
        simp [transition, path, Finset.sum_mul, Finset.mul_sum, mul_assoc, pow_add, smul_smul,
          ← mul_assoc (n.level r _), hn.mul_eq, Finset.smul_sum, mul_comm]
    _ = ∑ l : Fin _, ∑ k : Fin _, τ ^ (k - l : ℕ) • ∑ j, path k j l := by
        simp only [factor, Finset.smul_sum]
        exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
    _ = 1 := by simp [path, ← Finset.sum_mul, ← Finset.mul_sum, hn.complete, hm.mul_eq, hm.complete]
end RealFiltration.Splitting
end

-- Lib.NumberField.Prime.Large
section
open NumberField Polynomial
open scoped Nat
theorem Polynomial.infinite_setOf_prime_dvd_eval {f : ℤ[X]} (hf : f.natDegree ≠ 0) :
    {p : ℕ | p.Prime ∧ ∃ r, (p : ℤ) ∣ f.eval r}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  have finite (a : ℤ) : {r | (f ^ 2 - C a).IsRoot r}.Finite := finite_setOfPred_isRoot fun zero ↦ by
    simpa [-eq_intCast, hf] using congr(($zero).natDegree)
  obtain ⟨b, ne_zero⟩ : ∃ b, f.eval b ≠ 0 := by simpa using (finite 0).exists_notMem
  set a := f.eval b
  obtain ⟨m, ne⟩ : ∃ m, f.eval (b + a * N ! * m) ^ 2 ≠ a ^ 2 := by
    simpa [sub_eq_zero] using ((finite (a ^ 2)).preimage (f := (b + a * N ! * ·))
      fun _ _ _ _ ↦ by simp [ne_zero, N.factorial_ne_zero]).exists_notMem
  obtain ⟨k, hk⟩ := sub_dvd_eval_sub (b + a * N ! * m) b f
  have factor : f.eval (b + a * N ! * m) = a * (1 + N ! * (m * k)) := by linear_combination hk
  have ne_one : (1 + N ! * (m * k)).natAbs ≠ 1 := fun one ↦ ne <| by
    rw [factor, mul_pow, Int.isUnit_sq (Int.isUnit_iff_natAbs_eq.2 one), mul_one]
  obtain ⟨p, prime, dvd⟩ := Nat.exists_prime_and_dvd ne_one
  rw [← Int.natCast_dvd] at dvd
  refine ⟨p, ⟨prime, _, (dvd.mul_left a).trans factor.symm.dvd⟩, not_le.1 fun le ↦ ?_⟩
  have dvd_factorial : (p : ℤ) ∣ N ! := mod_cast prime.dvd_factorial.2 le
  exact prime.not_dvd_one (mod_cast (dvd_add_left (dvd_factorial.mul_right _)).1 dvd)
theorem Polynomial.Separable.infinite_setOf_padic_root {P : ℚ[X]} (separable : P.Separable)
    (hP : P.natDegree ≠ 0) :
    {p : ℕ | ∃ (_ : Fact p.Prime) (z : ℚ_[p]), aeval z P = 0}.Infinite := by
  obtain ⟨f, -, degree_eq, c, -, rfl⟩ := exists_isPrimitive_eq_C_mul separable.ne_zero
  replace separable := separable.of_mul_right
  rw [separable_def, derivative_map] at separable
  obtain ⟨δ, δ_ne, g, h, bezout⟩ := exists_mul_add_mul_eq_C_of_isCoprime separable
  refine ((infinite_setOf_prime_dvd_eval (degree_eq.trans_ne hP)).sdiff
    (Set.finite_le_nat δ.natAbs)).mono ?_
  rintro p ⟨⟨prime, r, dvd⟩, large⟩
  have simple : ¬ (p : ℤ) ∣ f.derivative.eval r := fun dvd' ↦ large <| by
    refine Int.natAbs_le_of_dvd_ne_zero (m := p) ?_ δ_ne
    rw [← eval_C (x := r) (a := δ), ← bezout, eval_add, eval_mul, eval_mul]
    exact (dvd.mul_left _).add (dvd'.mul_left _)
  have := Fact.mk prime
  obtain ⟨z, root⟩ := exists_padic_root dvd simple
  exact ⟨this, z, by rw [map_mul, aeval_map_algebraMap, root, mul_zero]⟩
theorem PadicIntPoint.exists_lt_p (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    ∃ v : PadicIntPoint F, N < v.p := by
  let B := Field.powerBasisOfFiniteOfSeparable ℚ F
  obtain ⟨p, ⟨_, z, root⟩, large⟩ :=
    ((Algebra.IsSeparable.isSeparable ℚ B.gen).infinite_setOf_padic_root
      (minpoly.natDegree_pos B.isIntegral_gen).ne').exists_gt N
  let e : F →ₐ[ℚ] ℚ_[p] := B.lift z root
  have integral (y : 𝓞 F) : ‖e y‖ ≤ 1 :=
    NormedField.valuation.le_one_of_isIntegral (y.isIntegral_coe.map (e.restrictScalars ℤ))
  obtain ⟨v, rfl⟩ :=
    exists_p_eq ((e.toRingHom.comp (algebraMap _ F)).codRestrict (PadicInt.subring p) integral)
  exact ⟨v, large⟩
instance (F : Type*) [Field F] [NumberField F] :
    (Filter.atTop.comap fun v : PadicIntPoint F ↦ v.p).NeBot :=
  (Filter.atTop_basis_Ioi.comap _).neBot_iff.2 fun _ ↦ PadicIntPoint.exists_lt_p F _
open IsDedekindDomain
noncomputable section
variable {F : Type} [Field F] [NumberField F]
namespace IsDedekindDomain.HeightOneSpectrum
variable (𝔭 : HeightOneSpectrum (𝓞 F))
def toResidue : 𝓞 F →+* (AlgebraicClosure (ZMod 𝔭.p)) :=
  letI := ZMod.algebra (𝓞 F ⧸ 𝔭.asIdeal) 𝔭.p
  (IsAlgClosed.lift (R := ZMod 𝔭.p)).toRingHom.comp (Ideal.Quotient.mk 𝔭.asIdeal)
theorem ker_toResidue : RingHom.ker 𝔭.toResidue = 𝔭.asIdeal :=
  letI := Ideal.Quotient.field 𝔭.asIdeal
  (RingHom.ker_comp_of_injective _ (RingHom.injective _)).trans Ideal.mk_ker
open Filter
omit [NumberField F] in
theorem comap_p_atTop_le : atTop.comap (p (K := F)) ≤ cofinite :=
  (comap_mono atTop_le_cofinite).trans (comap_cofinite_le _)
theorem tendsto_normalizedLogNorm : Tendsto (normalizedLogNorm (K := F)) cofinite atTop :=
  (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
    ((northcott_iff_tendsto _).1 inferInstance))).atTop_div_const (mod_cast Module.finrank_pos)
theorem eventually_eq_of_toResidue_eq (x y : 𝓞 F) :
    ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 F) in cofinite, 𝔭.toResidue x = 𝔭.toResidue y → x = y := by
  obtain rfl | ne := eq_or_ne x y
  · simp
  · simpa [← RingHom.sub_mem_ker_iff, ker_toResidue, ne] using eventually_notMem (sub_ne_zero.2 ne)
end IsDedekindDomain.HeightOneSpectrum
namespace PadicIntPoint
variable (v : PadicIntPoint F)
theorem cast_toZModPow {n : ℕ} [NeZero n] (s : 𝓞 F) : (v.toZModPow n s).cast = v.toResidue s := by
  have congr : s - (v.toZModPow n s).val ∈ v.asIdeal ^ n := by simp [← ker_toZModPow]
  rw [← ZMod.natCast_val, ← map_natCast v.toResidue, eq_comm, ← RingHom.sub_mem_ker_iff,
    v.ker_toResidue]
  exact Ideal.pow_le_self (NeZero.ne n) congr
end PadicIntPoint
end
end
