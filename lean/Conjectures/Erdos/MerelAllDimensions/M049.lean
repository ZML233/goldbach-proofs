import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M026
import Conjectures.Erdos.MerelAllDimensions.M038
import Conjectures.Erdos.MerelAllDimensions.M048

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Model.Gaussian.Rank.Edge
section
open Tensor Filter Topology Finset Discrete TopologicalSpace NumberField
noncomputable section
namespace Gaussian
variable {d d' : ℝ} {a b p : Plane}
variable (d a) in
def edge : NonemptyCompacts Plane :=
  .map (fun r : unitInterval => (1 - max d 0 * r) • a) (by fun_prop) ⊤
theorem mem_edge : p ∈ edge d a ↔ ∃ r ∈ Set.Icc 0 (max d 0), (1 - r) • a = p := by
  have scaled : Set.Icc 0 (max d 0) = (max d 0 * ·) '' Set.Icc 0 1 := by
    simp [Set.image_mul_left_Icc]
  simp [scaled, edge, ← SetLike.mem_coe]
theorem coe_edge (hd : 0 ≤ d) : ↑(edge d a) = segment ℝ a ((1 - d) • a) := by
  have path (r : ℝ) : (1 - d * r) • a = a + r • ((1 - d) • a - a) := by module
  simp [edge, hd, path, segment_eq_image', Set.ext_iff]
@[simp] theorem start_mem_edge : a ∈ edge d a := ⟨0, by simp⟩
@[simp] theorem edge_zero : edge 0 a = {a} := SetLike.ext (by simp [mem_edge, eq_comm])
theorem continuous_edge : Continuous fun x : ℝ × Plane => edge x.1 x.2 :=
  continuous_const.nonemptyCompacts_map' (by fun_prop)
theorem edge_mono (le : d ≤ d') : edge d a ≤ edge d' a := fun _ mem =>
  have ⟨r, _, eq⟩ := mem_edge.1 mem
  mem_edge.2 ⟨r, by grind, eq⟩
theorem exists_smul_add_smul_eq {θ θ' : ℝ} (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ') (add_eq : θ + θ' = 1)
    (hp : p ∈ edge (θ * d + θ' * d') a) :
    ∃ q ∈ edge d a, ∃ q' ∈ edge d' a, θ • q + θ' • q' = p := by
  obtain ⟨r, -, rfl⟩ : p ∈ edge (θ * max d 0 + θ' * max d' 0) a :=
    edge_mono (by grw [← le_max_left, ← le_max_left]) hp
  refine ⟨_, ⟨r, trivial, rfl⟩, _, ⟨r, trivial, rfl⟩, ?_⟩
  simp (disch := positivity) only [max_eq_left]
  linear_combination (norm := module) add_eq • a
end Gaussian
namespace Tensor.GeodesicFunctional
open Gaussian Functional
variable {K : Type} [Field K] [NumberField K] (F : GeodesicFunctional (𝓞 K))
  [F.IsHomogeneous] {s t : ℝ} {a b : Plane}
theorem ghzRateOn_insert_le {S} (ha : a ∈ S) (hb : b ∈ S) (c : Plane) :
    F.ghzRateOn (insert c S) ≤ F.ghzRateOn S + F.gromovProduct c a b := by
  have glued : F.ghzRateOn (insert c S) + F.ghzRateOn {a, b} ≤
      F.ghzRateOn S + F.ghzRateOn {c, a, b} := by
    grw [F.ghzRateOn_mono (T := S ⊔ {c, a, b}), F.ghzRateOn_submodular] <;>
      simp +contextual [IsConcreteLE.le_iff, ha, hb]
  rw [gromovProduct]
  linarith [F.two_mul_ghzRateOn_triangle_le c a b, F.ghzRateOn_pair a b, F.dist_comm b c]
theorem ghzRateOn_edge_sup_edge (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    F.ghzRateOn (edge t b ⊔ edge s a) =
      F.dist a b + F.gromovProduct 0 a b - F.gromovProduct 0 ((1 - s) • a) ((1 - t) • b) := by
  have length {s : ℝ} (hs : s ∈ Set.Icc 0 1) (a) :
      F.norm (a - (1 - s) • a) + F.norm ((1 - s) • a) = F.norm a := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (sub_nonneg.2 hs.2)]
    simp [sub_smul, sub_mul, map_smul_eq_mul, abs_of_nonneg hs.1]
  set Q := edge t b ⊔ edge s a
  set a' := (1 - s) • a
  set b' := (1 - t) • b
  have sides : ↑Q = segment ℝ b b' ∪ segment ℝ a a' := by simp [Q, a', b', coe_edge, hs.1, ht.1]
  have upper := calc F.ghzRateOn Q
    _ ≤ F.ghzRateOn {b', a', a, b} :=
        F.ghzRateOn_le_of_subset_convexHull (by simp [sides, segment_subset_convexHull])
    _ ≤ F.ghzRateOn {a', a, b} + F.gromovProduct b' a' b := by
        apply F.ghzRateOn_insert_le <;> simp
    _ ≤ F.dist a b + F.gromovProduct a' a b + _ := by
        grw [F.ghzRateOn_insert_le, F.ghzRateOn_pair] <;> simp
  have lower := calc F.norm a + F.norm b
    _ = F.ghzRateOn ({0, a} + {0, b}) := by
        simp [F.ghzRateOn_add, F.ghzRateOn_pair, F.dist_eq_norm_sub]
    _ ≤ F.ghzRateOn (insert (a + b) (insert 0 Q)) := F.ghzRateOn_mono <| by
        rintro _ ⟨_, rfl | rfl, _, rfl | rfl, rfl⟩ <;> simp [Q]
    _ ≤ F.ghzRateOn (insert 0 Q) + F.gromovProduct (a + b) a b := by
        apply F.ghzRateOn_insert_le <;> simp [Q]
    _ ≤ F.ghzRateOn Q + F.gromovProduct 0 a' b' + _ := by
        grw [F.ghzRateOn_insert_le] <;> simp [← SetLike.mem_coe, sides, right_mem_segment]
  simp [gromovProduct, F.dist_eq_norm_sub] at upper lower ⊢
  linarith [length hs a, length ht b, map_sub_rev F.norm a' b']
theorem ghzRateOn_edge_sup_edge_self (hs : s ∈ Set.Icc 0 1) :
    F.ghzRateOn (edge s b ⊔ edge s a) = F.dist a b + s * F.gromovProduct 0 a b := by
  simp only [F.ghzRateOn_edge_sup_edge hs hs, gromovProduct, F.dist_eq_norm_sub, sub_zero,
    ← smul_sub, map_smul_eq_mul, Real.norm_of_nonneg (sub_nonneg.2 hs.2)]
  ring
end Tensor.GeodesicFunctional
namespace Gaussian
open Real GeodesicFunctional
structure Stage where
  sites : Finset Site
  ε : ℝ
  count : ℕ
abbrev width (ε : ℝ) (M : ℕ) : ℝ := 2 / ε ^ 2 / √M
def rowStart : Plane := (0, 2⁻¹)
namespace Stage
variable (S : Stage)
def columnStart : Plane := -(width S.ε S.count, 2⁻¹)
abbrev fullEdge : Plane → NonemptyCompacts Plane := edge (2 * S.ε)
abbrev fullEdges : NonemptyCompacts Plane := S.fullEdge rowStart ⊔ S.fullEdge S.columnStart
abbrev edgeUntil (t : ℝ) : Plane → NonemptyCompacts Plane := edge (S.ε + S.ε ^ 2 * t)
abbrev edgesUntil (s t : ℝ) : NonemptyCompacts Plane :=
  S.edgeUntil s rowStart ⊔ S.edgeUntil t S.columnStart
end Stage
instance {α β} {l : Filter α} {m : Filter β} [l.NeBot] [m.NeBot] : (l.curry m).NeBot :=
  ⟨by simp [← empty_mem_iff_bot, mem_curry_iff]⟩
abbrev lateStages : Filter Stage :=
  (Ultrafilter.of ((atTop.curry ((𝓝[>] 0).curry atTop)).map ↿Stage.mk)).toFilter
theorem eventually_lateStages {P : Stage → Prop}
    (h : ∀ᶠ I in atTop, ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ M in atTop, P ⟨I, ε, M⟩) : ∀ᶠ S in lateStages, P S :=
  Ultrafilter.of_le _ (eventually_map.2 h)
theorem tendsto_sites : Tendsto Stage.sites lateStages atTop :=
  fun _ large => eventually_lateStages (by simpa only [eventually_const] using! large)
theorem tendsto_ε : Tendsto Stage.ε lateStages (𝓝[>] 0) :=
  fun _ small => eventually_lateStages (by simpa only [eventually_const] using! small)
theorem tendsto_lateStages {X : Type} [TopologicalSpace X] {f : Stage → X} {g : ℝ → X}
    (inner : ∀ I, ∀ᶠ ε in 𝓝[>] 0, Tendsto (f ⟨I, ε, ·⟩) atTop (𝓝 (g ε)))
    (outer : ContinuousAt g 0) : Tendsto f lateStages (𝓝 (g 0)) :=
  tendsto_nhds.2 fun _ hU mem => eventually_lateStages <| .of_forall fun I => by
    filter_upwards [inner I, outer.continuousWithinAt (hU.mem_nhds mem)]
      with ε inner mem using inner (hU.mem_nhds mem)
theorem eventually_mem_Ioo (t : ℝ) :
    ∀ᶠ ε in 𝓝[>] 0, ε + ε ^ 2 * t ∈ Set.Ioo 0 (2 * ε) ∧ 2 * ε < 1 := by
  have small (s : ℝ) : ∀ᶠ ε in 𝓝[>] 0, s * ε < 1 :=
    nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp))
  filter_upwards [self_mem_nhdsWithin, small t, small (-t), small 2]
    with ε (pos : 0 < ε) late early short using ⟨⟨by nlinarith, by nlinarith⟩, short⟩
variable {K : Type} [Field K] [NumberField K] (F : GeodesicFunctional (𝓞 K))
def Stage.netRate (S : Stage) (s t : ℝ) : ℝ :=
  let V (s t) := F.ghzRateOn (S.edgesUntil s t)
  S.count * (V s t - (V s s + V t t) / 2)
theorem tendsto_width (ε : ℝ) : Tendsto (width ε) atTop (𝓝 0) :=
  (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
set_option maxHeartbeats 950000 in
theorem tendsto_fullEdges :
    Tendsto (fun S => (S.fullEdge rowStart, S.fullEdge S.columnStart)) lateStages
      (𝓝 ({rowStart}, {-rowStart})) := by
  let f (ε φ : ℝ) := (edge (2 * ε) rowStart, edge (2 * ε) (-(φ, 2⁻¹)))
  have thin (ε) : Tendsto (fun M => f ε (width ε M)) atTop (𝓝 (f ε 0)) :=
    (Continuous.tendsto (show Continuous (f ε) from continuous_const.prodMk
      (continuous_edge.comp (show Continuous fun x : ℝ => (2 * ε, -(x, (2 : ℝ)⁻¹)) by fun_prop))) 0).comp (tendsto_width ε)
  have late : Tendsto (fun S => f S.ε (width S.ε S.count)) lateStages (𝓝 (f 0 0)) :=
    tendsto_lateStages (g := (f · 0)) (fun _ => .of_forall thin)
      (by
        have p : Continuous fun ε : ℝ => f ε 0 := by
          exact (continuous_edge.comp (show Continuous fun ε : ℝ => (2 * ε, rowStart) by fun_prop)).prodMk
            (continuous_edge.comp (show Continuous fun ε : ℝ => (2 * ε, -((0 : ℝ), (2 : ℝ)⁻¹)) by fun_prop))
        fun_prop)
  rwa [show f 0 0 = ({rowStart}, {-rowStart}) by simp [f, rowStart]] at late
variable [F.IsCurved]
theorem tendsto_mul_gromovProduct (ε : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun M : ℕ => M * F.gromovProduct 0 (s • -(width ε M, 2⁻¹)) (t • rowStart))
      atTop (𝓝 (4 * s * t / (s + t) / ε ^ 4)) := by
  let x := s * (2 / ε ^ 2)
  have excess {h} (hh : 0 < h) : Tendsto (fun M : ℕ => M * (F.norm (s * width ε M, h) - h))
      atTop (𝓝 (x ^ 2 / h)) := by
    have tall : Tendsto (fun M : ℕ => √M * h) atTop atTop :=
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const hh
    refine (((IsCurved.tendsto_mul_norm_sub (F := F) x).comp tall).div_const h).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M pos
    have magnified : F.norm (x, √M * h) = √M * F.norm (s * width ε M, h) := by
      rw [show x = √M * (s * width ε M) by simp [x, field]]
      simpa [abs_of_nonneg] using map_smul_eq_mul F.norm √M (s * width ε M, h)
    calc √M * h * (F.norm (x, √M * h) - √M * h) / h
      _ = √M * √M * (F.norm (s * width ε M, h) - h) := by rw [magnified]; field
      _ = _ := by rw [mul_self_sqrt M.cast_nonneg]
  have sides (φ) : F.gromovProduct 0 (s • -(φ, 2⁻¹)) (t • (0, 2⁻¹)) =
      (F.norm (s * φ, s / 2) + t / 2 - F.norm (s * φ, (t + s) / 2)) / 2 := by
    simp [Functional.gromovProduct, F.dist_eq_norm_sub, abs_of_pos ht, div_eq_mul_inv _ (2 : ℝ), add_mul, -Prod.neg_mk]
  convert ((excess (half_pos hs)).sub (excess (half_pos (add_pos ht hs)))).div_const 2 using 2
  · rw [rowStart, sides]
    ring
  · field
theorem tendsto_netRate [F.IsHomogeneous] (s t : ℝ) :
    Tendsto (·.netRate F s t) lateStages (𝓝 ((s - t) ^ 2 / 2)) := by
  let tip (ε t : ℝ) := 1 - (ε + ε ^ 2 * t)
  let g (ε) := (s - t) ^ 2 / (tip ε t + tip ε s)
  suffices inner : ∀ I, ∀ᶠ ε in 𝓝[>] 0,
      Tendsto (fun M => Stage.netRate F ⟨I, ε, M⟩ s t) atTop (𝓝 (g ε)) by
    rw [show (s - t) ^ 2 / 2 = g 0 by norm_num [g, tip]]
    exact tendsto_lateStages inner (by fun_prop (disch := simp [tip]))
  intro I
  filter_upwards [eventually_mem_Ioo s, eventually_mem_Ioo t] with ε row column
  let x := tip ε s
  let y := tip ε t
  have ⟨hε, hx, hy⟩ : 0 < ε ∧ 0 < x ∧ 0 < y := by grind
  let corner (x y : ℝ) (M : ℕ) := M * F.gromovProduct 0 (x • -(width ε M, 2⁻¹)) (y • rowStart)
  let limit (x y : ℝ) := 4 * x * y / (x + y) / ε ^ 4
  have converges {x y} (hx : 0 < x) (hy : 0 < y) : Tendsto (corner x y) atTop (𝓝 (limit x y)) :=
    tendsto_mul_gromovProduct F ε hx hy
  have rate (M) :
      Stage.netRate F ⟨I, ε, M⟩ s t = (corner x x M + corner y y M) / 2 - corner y x M := by
    simp (disch := grind) only [Stage.netRate, F.ghzRateOn_edge_sup_edge, Stage.columnStart]
    ring
  have square : g ε = (limit x x + limit y y) / 2 - limit y x :=
    calc (s - t) ^ 2 / (y + x) = (y - x) ^ 2 / (y + x) / ε ^ 4 := by
          rw [show y - x = ε ^ 2 * (s - t) by ring]
          field
      _ = _ := by
          simp only [limit, add_comm y x]
          field
  simpa only [rate, square] using
    (((converges hx hx).add (converges hy hy)).div_const 2).sub (converges hy hx)
end Gaussian
end
end

-- New.Model.Gaussian.Rank.MatrixLayout
section
open Filter Finset Tensor Matrix Real Discrete Discrete.PartitionProfile MulAction NumberField
open Fintype (card)
open scoped Classical NNReal
noncomputable section
section
namespace Gaussian
end Gaussian
open Gaussian
open Layout
variable {K O κ κ' ι ι' : Type} (S : Stage) (o : Plane)
abbrev Gaussian.Patterns : Type := Fin S.count → Pattern S.sites
def Gaussian.fullEdgeLayout (a : ι → Label) : Layout (ι × Patterns S) :=
  .on (S.fullEdge o) fun p => .refineFibers Prod.fst fun i =>
    ⨅ (t) (_ : p ∈ S.edgeUntil t o) (l), ((a i).1 t).comap ((fun ntIndexF2 => (ofPattern _ (ntIndexF2.2 l))))
@[simp] theorem Gaussian.fullEdgeLayout_support (a : ι → Label) :
    (fullEdgeLayout S o a).support = S.fullEdge o := rfl
section FullEdge
variable {S o} {a : ι → Label} {g : ι → LocalPerm} {p : Plane} {v w : ι × Patterns S}
theorem Gaussian.partitionAt_fullEdgeLayout :
    (fullEdgeLayout S o a).partitionAt p v w ↔ (p ∈ S.fullEdge o → v.1 = w.1 ∧
      ∀ t, p ∈ S.edgeUntil t o → ∀ l, (a v.1).1 t (ofPattern _ (v.2 l)) (ofPattern _ (w.2 l))) :=
  imp_congr_right fun _ => and_congr_right' (by simp only [Setoid.iInf_iff, Setoid.comap_rel])
theorem Gaussian.fullEdgeLayout_start : (fullEdgeLayout S o a).partitionAt o ≤ ⊥ := fun _ _ same =>
  have ⟨index, letter⟩ := partitionAt_fullEdgeLayout.1 same start_mem_edge
  Prod.ext index <| funext fun l => Function.LeftInverse.injective (pattern_updateFinset 0)
    (eq_of_forall _ (letter · start_mem_edge l))
theorem Gaussian.partitionAt_fullEdgeLayout_frames {a} :
    (fullEdgeLayout S o (frames g a)).partitionAt p v w ↔ (p ∈ S.fullEdge o → v.1 = w.1 ∧ ∀ l n,
      p ∈ S.edgeUntil ((a v.1).1 n) o → (g v.1).1.symm (ofPattern _ (v.2 l)) n = (g v.1).1.symm (ofPattern _ (w.2 l)) n) := by
  rw [partitionAt_fullEdgeLayout]
  refine imp_congr_right fun _ => and_congr_right' ⟨fun h l n mem => ?_, fun h t mem l => ?_⟩
  · exact ofCoeffs_iff.1 (h _ mem l) n le_rfl
  · exact ofCoeffs_iff.2 fun n later => h l n (edge_mono (by gcongr) mem)
theorem Gaussian.eventually_edgeUntil_le (ξ : Site →₀ ℝ) : ∀ᶠ S in lateStages, ∀ n,
    S.ε + S.ε ^ 2 * ξ n ∈ Set.Icc 0 1 ∧ ∀ o, S.edgeUntil (ξ n) o ≤ S.fullEdge o := by
  filter_upwards [ξ.finite_range.eventually_all.2 fun t _ =>
    tendsto_ε.eventually (eventually_mem_Ioo t)] with S fits n
  have ⟨⟨_, early⟩, _⟩ := fits _ ⟨n, rfl⟩
  exact ⟨by grind, fun o => edge_mono early.le⟩
variable (g) in
theorem Gaussian.eventually_mean_le [Finite ι] {θ θ' : ℝ} (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ')
    (add_eq : θ + θ' = 1) (a a') : ∀ᶠ S in lateStages, ∀ o,
      let L (a) := fullEdgeLayout S o (frames g a)
      (L a).mean (L a') θ θ' ≤ (L (θ • a + θ' • a')).partitionAt := by
  filter_upwards [eventually_all.2 fun i => eventually_edgeUntil_le (a i).1,
    eventually_all.2 fun i => eventually_edgeUntil_le (a' i).1]
    with S fits fits' o L p (i, x) (j, w) known
  have agree {Y : Type} (c : ι × Patterns S → Y) {q q'} (centre : θ • q + θ' • q' = p)
      (left : (L a).partitionAt q ≤ .ker c) (right : (L a').partitionAt q' ≤ .ker c) :
      c (i, x) = c (j, w) := mean_le centre left right known
  refine partitionAt_fullEdgeLayout_frames.2 fun hp : p ∈ S.fullEdge o => ?_
  have index (a) : (L a).partitionAt p ≤ .ker Prod.fst := fun _ _ same => (same hp).1
  obtain rfl : i = j := agree Prod.fst (Convex.combo_self add_eq p) (index a) (index a')
  refine ⟨rfl, fun l n (mem : p ∈ S.edgeUntil (θ * (a i).1 n + θ' * (a' i).1 n) o) => ?_⟩
  show (g i).1.symm (ofPattern _ (x l)) n = (g i).1.symm (ofPattern _ (w l)) n
  have affine (t t') : S.ε + S.ε ^ 2 * (θ * t + θ' * t') =
      θ * (S.ε + S.ε ^ 2 * t) + θ' * (S.ε + S.ε ^ 2 * t') := by linear_combination -S.ε * add_eq
  obtain ⟨q, hq, q', hq', centre⟩ : ∃ q ∈ S.edgeUntil ((a i).1 n) o,
      ∃ q' ∈ S.edgeUntil ((a' i).1 n) o, θ • q + θ' • q' = p :=
    exists_smul_add_smul_eq hθ hθ' add_eq (edge_mono (affine ..).le mem)
  let symbol (v : ι × Patterns S) := if v.1 = i then (g i).1.symm (ofPattern _ (v.2 l)) n else 0
  have knows {a q} (hq : q ∈ S.edgeUntil ((a i).1 n) o) (inside : q ∈ S.fullEdge o) :
      (L a).partitionAt q ≤ .ker symbol := by
    rintro ⟨k, y⟩ ⟨k', z⟩ same
    obtain ⟨rfl : k = k', symbols⟩ := partitionAt_fullEdgeLayout_frames.1 same inside
    show symbol (k, y) = symbol (k, z)
    obtain rfl | other := eq_or_ne k i
    · simpa [symbol] using symbols l n hq
    · simp [symbol, other]
  simpa [symbol] using
    agree symbol centre (knows hq ((fits i n).2 o hq)) (knows hq' ((fits' i n).2 o hq'))
end FullEdge
abbrev Gaussian.row {A : Type} (s : κ × ι × A) : κ × A := (s.1, s.2.2)
abbrev Gaussian.arrayLayout (b : κ → Label) (a : ι → Label) (B := rowStart) (A := S.columnStart) :
    Layout (κ × ι × Patterns S) :=
  ((fullEdgeLayout S B b).comap row).commonRefinement ((fullEdgeLayout S A a).comap Prod.snd)
section Bare
variable [ValuedSeminormedRing K] (F : GeodesicFunctional K) {S} [Fintype κ] [Fintype ι]
  {b : κ → Label} {a : ι → Label} {g : LocalPerm}
theorem Gaussian.size_arrayLayout_smul (hg : g.1 ∈ localPermsOn S.sites) (μ : κ → ι → K) :
    ((arrayLayout S (g • b) (g • a)).size F fun (k, i, _) => μ k i) =
      (arrayLayout S b a).size F fun (k, i, _) => μ k i := by
  obtain ⟨e, eq⟩ := inv_mem hg
  have he (w) : g.1⁻¹ (ofPattern _ w) = (ofPattern _ (e w)) := by
    simp [← eq, ofPattern, extendPerm_apply, pattern_updateFinset,
      Function.updateFinset_updateFinset_of_subset]
  let back : Equiv.Perm (κ × ι × Patterns S) :=
    .prodCongr (.refl κ) (.prodCongr (.refl ι) (.piCongrRight fun _ => e))
  have moved (y : Label) (t v w) : (g • y).1 t (ofPattern _ v) (ofPattern _ w) ↔ y.1 t (ofPattern _ (e v)) (ofPattern _ (e w)) :=
    calc _ ↔ y.1 t (g.1⁻¹ (ofPattern _ v)) (g.1⁻¹ (ofPattern _ w)) := .rfl
      _ ↔ _ := by rw [he, he]
  have known (p s s') : (arrayLayout S b a).partitionAt p (back s) (back s') ↔
      (arrayLayout S (g • b) (g • a)).partitionAt p s s' :=
    and_congr (by simp [partitionAt_fullEdgeLayout, back, ← moved])
      (by simp [partitionAt_fullEdgeLayout, back, ← moved])
  exact .symm (size_eq_of_injective _ back.injective (by simp) (fun _ => rfl)
    fun p s s' _ _ => known p s s')
variable (S) in
abbrev Gaussian.entrySize (y x : PartitionProfile) : ℝ :=
  (arrayLayout S (fun _ : Unit => (y, 0)) fun _ : Unit => (x, 0)).size F 1
variable (K g) in
theorem Gaussian.eventually_entrySize_eq (η ξ : Site →₀ ℝ) : ∀ᶠ S in lateStages, ∀ F : GeodesicFunctional K,
    entrySize S F (g • ofCoeffs η) (g • ofCoeffs ξ) =
      exp (S.count * ∑ n ∈ S.sites, F.ghzRateOn (S.edgesUntil (η n) (ξ n)) * log n.1) := by
  filter_upwards [tendsto_sites.eventually g.eventually_mem_localPermsOn,
    eventually_edgeUntil_le η, eventually_edgeUntil_le ξ] with S hg rows columns F
  have agree (v w : Pattern S.sites) (n) :
      (ofPattern _ v) n = (ofPattern _ w) n ↔ ∀ site : n ∈ S.sites, v ⟨n, site⟩ = w ⟨n, site⟩ := by
    simp +contextual [ofPattern, Function.updateFinset, dite_eq_iff']
  have sees {ζ o q v w} (inside : ∀ n o, S.edgeUntil (ζ n) o ≤ S.fullEdge o) :
      (fullEdgeLayout S o fun _ => (ofCoeffs ζ, 0)).partitionAt q ((), v) ((), w) ↔
        ∀ l (n : S.sites), q ∈ S.edgeUntil (ζ n) o → v l n = w l n := by
    calc _ ↔ (q ∈ S.fullEdge o → () = () ∧
            ∀ l n, q ∈ S.edgeUntil (ζ n) o → (ofPattern _ (v l)) n = (ofPattern _ (w l)) n) :=
          partitionAt_fullEdgeLayout_frames (g := 1) (a := fun _ => (ζ, 0))
      _ ↔ ∀ l n, q ∈ S.edgeUntil (ζ n) o → (ofPattern _ (v l)) n = (ofPattern _ (w l)) n :=
          ⟨fun h l n hq => (h (inside n o hq)).2 l n hq, fun h _ => ⟨rfl, h⟩⟩
      _ ↔ _ := by simp only [agree, Subtype.forall, forall_comm (α := q ∈ _)]
  let L (i : Fin S.count × S.sites) :=
    discreteOn (S.edgesUntil (η i.2) (ξ i.2)) (Discrete.Symbol i.2)
  let symbols : Unit × Unit × Patterns S ≃ ∀ i : Fin S.count × S.sites, Discrete.Symbol i.2 :=
    { toFun s i := s.2.2 i.1 i.2
      invFun v := ((), (), fun l n => v (l, n)) }
  have known (q s t) :
      (arrayLayout S (fun _ => (ofCoeffs η, 0)) fun _ => (ofCoeffs ξ, 0)).partitionAt q s t ↔
        ∀ i, (L i).partitionAt q (symbols s i) (symbols t i) := by
    obtain ⟨⟨_, _, v⟩, _, _, w⟩ := s, t
    calc _ ↔ _ := and_congr (sees fun n => (rows n).2) (sees fun n => (columns n).2)
      _ ↔ ∀ l (n : S.sites), q ∈ S.edgesUntil (η n) (ξ n) → v l n = w l n := by
          simp [or_imp, forall_and]
      _ ↔ _ := by simp [L, symbols]
  calc _ = entrySize S F (ofCoeffs η) (ofCoeffs ξ) := size_arrayLayout_smul F hg 1
    _ = ∏ i, (L i).size F 1 := by simpa using! size_eq_prod F L 1 symbols known
    _ = (∏ n : S.sites, exp (F.ghzRateOn (S.edgesUntil (η n) (ξ n)) * log n.1.1)) ^ S.count := by
        simp [L, size_discreteOn, Fintype.prod_prod_type]
    _ = _ := by rw [← sum_coe_sort S.sites, exp_nat_mul, exp_sum]
end Bare
variable [Field K] [NumberField K] [CommRing O] [Algebra (𝓞 K) O] (F : GeodesicFunctional (𝓞 K))
def Gaussian.logWeight (x : Label) : ℝ := x.2 - log (entrySize S F x.1 x.1) / 2
theorem Gaussian.eventually_logWeight_smul_add_smul [F.IsHomogeneous] {θ θ' : ℝ} (add_eq : θ + θ' = 1)
    (g a a') : ∀ᶠ S in lateStages, logWeight S F (frame g (θ • a + θ' • a')) =
      logWeight S F (frame g a) * θ + logWeight S F (frame g a') * θ' := by
  let V (S : Stage) (t) := F.dist S.columnStart rowStart +
    (S.ε + S.ε ^ 2 * t) * F.gromovProduct 0 S.columnStart rowStart
  have formula (a) : ∀ᶠ S in lateStages, logWeight S F (frame g a) =
      a.2 - S.count * (∑ n ∈ S.sites, V S (a.1 n) * log n.1) / 2 := by
    filter_upwards [eventually_entrySize_eq (𝓞 K) g a.1 a.1, eventually_edgeUntil_le a.1]
      with S entry fits
    simp only [logWeight, frame, entry F, log_exp, F.ghzRateOn_edge_sup_edge_self (fits _).1, V]
  filter_upwards [formula a, formula a', formula (θ • a + θ' • a')] with S left right mean
  obtain rfl := eq_sub_of_add_eq add_eq
  rw [left, right, mean]
  simp [V, add_mul, mul_add, mul_assoc, sum_add_distrib, ← mul_sum]
  ring
variable (σ : ValuedPoint O) (b : κ → Label) (a : ι → Label) (m : Matrix κ ι O)
structure Tensor.GeodesicFunctional.LocalFunctional extends Functional σ.Ω Plane where
  comap_ghz {n} (y : Fin (n + 1) → Plane) : toFunctional.comap y (.ghz Bool) = F.comap y (.ghz Bool)
  le (T : TensorClass (𝓞 K) Plane) : toFunctional (T.map (algebraMap (𝓞 K) σ.Ω)) ≤ F T
variable {F σ} in
def Tensor.GeodesicFunctional.LocalFunctional.functional (G : F.LocalFunctional σ) :
    GeodesicFunctional σ.Ω :=
  { G, F with dist_eq_norm_sub p q := (congrArg _ (G.comap_ghz _)).trans (F.dist_eq_norm_sub p q) }
variable {F σ} in
theorem Tensor.GeodesicFunctional.LocalFunctional.ghzRateOn_eq (G : F.LocalFunctional σ) :
    G.functional.ghzRateOn = F.ghzRateOn :=
  funext fun _ => iSup_congr fun _ => congrArg _ (G.comap_ghz _)
variable {σ} in
theorem Gaussian.size_realPower_smul {Θ : Type} [Fintype Θ] (L : Layout Θ) (G w) (μ : Θ → σ.Ω) :
    L.size G (σ.realPower w • μ) = exp w * L.size G μ := by
  have le (w μ) : L.size G (σ.realPower w • μ) ≤ exp w * L.size G μ := by
    grw [size_smul_le, σ.abv_realPower]
  refine (le w μ).antisymm ?_
  simpa [smul_smul, ← AddChar.map_add_eq_mul, exp_neg, le_inv_mul_iff₀ (exp_pos w)] using
    le (-w) (σ.realPower w • μ)
def Gaussian.arrayCoeff (s : κ × ι × Patterns S) : σ.Ω :=
  σ.realPower (logWeight S F (b s.1) + logWeight S F (a s.2.1)) * algebraMap O _ (m s.1 s.2.1)
def Matrix.RespectsLabelsAt (a : ι → Label) (b : κ → Label) : Prop :=
  ∀ k i, m k i ≠ 0 → (a i).1 = (b k).1 ∧ σ.val (m k i) * exp (a i).2 ≤ exp (b k).2
variable {F σ} [Fintype κ] [Fintype κ'] [Fintype ι] [Fintype ι'] (G : F.LocalFunctional σ)
def Gaussian.stageSize : ℝ := (arrayLayout S b a).size G.functional (arrayCoeff S F σ b a m)
variable {S b a}
theorem Gaussian.stageSize_nonneg : 0 ≤ stageSize S b a m G := size_nonneg ..
theorem Gaussian.stageSize_smul {g : LocalPerm} (hg : g.1 ∈ localPermsOn S.sites) :
    stageSize S (g • b) (g • a) m G = stageSize S b a m G := by
  have weight (x) : logWeight S F (g • x) = logWeight S F x :=
    congrArg (_ - log · / 2) (size_arrayLayout_smul F hg 1)
  have same : arrayCoeff S F σ (g • b) (g • a) m = arrayCoeff S F σ b a m := by
    simp [funext_iff, arrayCoeff, weight]
  rw [stageSize, same]
  exact size_arrayLayout_smul _ hg (arrayCoeff S F σ b a m ⟨·, ·, 0⟩)
theorem Gaussian.size_arrayLayout_mul_le {B A b'} {p : Matrix κ' κ O} (hp : pᵀ.RespectsLabelsAt σ b' b) :
    (arrayLayout S b' a B A).size G.functional (arrayCoeff S F σ b' a (p * m)) ≤
      (arrayLayout S b a B A).size G.functional (arrayCoeff S F σ b a m) *
        exp (F.ghzRateOn (S.fullEdge B) * log (card (κ × κ'))) := by
  set old := arrayLayout S b a B A
  set new := arrayLayout S b' a B A
  set μ := arrayCoeff S F σ b a m
  set μ' := arrayCoeff S F σ b' a (p * m)
  let X := discreteOn (S.fullEdge B) (κ × κ')
  let p' : κ × κ' → σ.Ω := fun (j, j') =>
    σ.realPower (logWeight S F (b' j') - logWeight S F (b j)) * algebraMap O _ (p j' j)
  have respects {j j'} (ne : p' (j, j') ≠ 0) := hp j j' (ne_zero_of_map (right_ne_zero_of_mul ne))
  have integral : ∀ e, abv σ.Ω (p' e) ≤ 1 := fun (j, j') => by
    by_cases zero : p' (j, j') = 0
    · simp [zero]
    obtain ⟨profile, shift⟩ := respects zero
    exact_mod_cast calc (abv σ.Ω (p' (j, j')) : ℝ)
      _ = σ.val (p j' j) * exp (b' j').2 / exp (b j).2 := by
          simp [p', logWeight, profile, exp_sub, field]
      _ ≤ 1 := (div_le_one (exp_pos _)).2 shift
  have contracted (j' s) : μ' (j', s) = ∑ j, μ (j, s) * p' (j, j') := by
    let w := logWeight S F
    calc _ = ∑ j, σ.realPower (w (b' j') + w (a s.1)) * algebraMap O _ (p j' j * m j s.1) := by
          simp [μ', arrayCoeff, Matrix.mul_apply, mul_sum, w]
      _ = ∑ j, σ.realPower ((w (b j) + w (a s.1)) + (w (b' j') - w (b j))) *
            algebraMap O _ (m j s.1 * p j' j) := by grind
      _ = _ := by
          simp only [μ, p', w, arrayCoeff, AddChar.map_add_eq_mul, map_mul, mul_mul_mul_comm]
  let ν : _ × κ × κ' → σ.Ω := fun (s, e) => if s.1 = e.1 then μ s * p' e else 0
  let forget : (κ × _) × κ × κ' → κ' × ι × Patterns S := fun (s, e) => (e.2, s.2)
  have sum : ∀ s, μ' s = ∑ x with forget x = s, ν x := fun (j', s) =>
    calc μ' (j', s) = ∑ j, ν ((j, s), (j, j')) := by simp [ν, contracted]
      _ = ∑ j, ∑ i, ν ((j, s), (i, j')) := by simp [ν]
      _ = _ := by
          simp [forget, sum_filter, Fintype.sum_prod_type (α₁ := κ),
            Fintype.sum_prod_type (α₂ := κ × κ'), ite_and]
  have finer (z) : ∀ x ∈ ν.support, ∀ y ∈ ν.support, (old.prod X).partitionAt z x y →
      new.partitionAt z (forget x) (forget y) := by
    rintro ⟨s, e⟩ ne ⟨s', e'⟩ - ⟨⟨rows, columns⟩, entry : z ∈ S.fullEdge B → e = e'⟩
    obtain ⟨same : s.1 = e.1, ne : μ s * p' e ≠ 0⟩ := ite_ne_right_iff.1 ne
    have profile : (b' e.2).1 = (b s.1).1 := same ▸ (respects (right_ne_zero_of_mul ne)).1
    refine ⟨partitionAt_fullEdgeLayout.2 fun hz => ⟨?index, ?patterns⟩, columns⟩
    case index => exact congrArg Prod.snd (entry hz)
    case patterns =>
      rw [profile]
      exact (partitionAt_fullEdgeLayout.1 rows hz).2
  have compare : (old.prod X).partitionAt B ≤ .ker fun (s, e) => s.1 = e.1 := by
    rintro ⟨s, e⟩ ⟨s', e'⟩ ⟨⟨rows, -⟩, entry⟩
    obtain ⟨same, rfl⟩ : s.1 = s'.1 ∧ e = e' := ⟨(rows start_mem_edge).1, entry start_mem_edge⟩
    exact congr($same = e.1)
  have small : X.size G.functional p' ≤ exp (F.ghzRateOn (S.fullEdge B) * log (card (κ × κ'))) :=
    G.ghzRateOn_eq ▸ size_le_exp _ X integral
  calc new.size G.functional μ'
    _ ≤ (old.prod X).size G.functional ν :=
        size_le_of_isSimulatedBy _ (.of_sum_fiber forget sum finer)
    _ ≤ (old.prod X).size G.functional ((Tensor.kron μ p')) := size_ite_le_of_le_ker _ compare
    _ = old.size G.functional μ * X.size G.functional p' := size_prod ..
    _ ≤ _ := mul_le_mul_of_nonneg_left small (size_nonneg ..)
theorem Gaussian.stageSize_mul_mul_le {b' a'} {p : Matrix κ' κ O} {q : Matrix ι ι' O}
    (hp : pᵀ.RespectsLabelsAt σ b' b) (hq : q.RespectsLabelsAt σ a' a) :
    stageSize S b' a' (p * m * q) G ≤ stageSize S b a m G *
      exp (F.ghzRateOn (S.fullEdge S.columnStart) * log (card (ι × ι'))) *
      exp (F.ghzRateOn (S.fullEdge rowStart) * log (card (κ × κ'))) := by
  have transpose {ι : Type} [Fintype ι] (a : ι → Label) (m) : stageSize S b a m G =
      (arrayLayout S a b S.columnStart rowStart).size G.functional (arrayCoeff S F σ a b mᵀ) :=
    size_eq_of_injective _ (f := fun (i, k, x) => (k, i, x)) (fun _ => by grind)
      (fun (k, i, x) _ => ⟨(i, k, x), rfl⟩) (by simp [arrayCoeff, add_comm])
      fun _ _ _ _ _ => and_comm
  have columns : stageSize S b a' (m * q) G ≤
      stageSize S b a m G * exp (F.ghzRateOn (S.fullEdge S.columnStart) * log (card (ι × ι'))) := by
    rw [transpose, transpose, transpose_mul]
    exact size_arrayLayout_mul_le _ G (p := qᵀ) hq
  grw [Matrix.mul_assoc, ← columns]
  exact size_arrayLayout_mul_le _ G hp
section Blocks
omit [Fintype κ] [Fintype ι]
variable {A : Type} {n : ℕ} (x : Fin n → κ × ι × A)
abbrev Gaussian.blockType : Set (Fin n → κ × A) × Set (Fin n → ι × A) :=
  (rearrangements (row ∘ x), rearrangements (Prod.snd ∘ x))
theorem Gaussian.blockType_smul (τ : Equiv.Perm (Fin n)) (x : Fin n → κ × ι × A) :
    blockType (τ • x) = blockType x :=
  Prod.ext (orbit_smul τ (row ∘ x)) (orbit_smul τ (Prod.snd ∘ x))
def Gaussian.Block : SubMulAction (Equiv.Perm (Fin n)) (Fin n → κ × ι × A) where
  carrier := {y | blockType y = blockType x}
  smul_mem' _ _ same := (blockType_smul ..).trans same
instance [Fintype A] : Fintype (Block x) := Subtype.fintype _
def Gaussian.blockCoeff (m : Matrix κ ι O) (y : Block x) : O := ∏ l, m (y.1 l).1 (y.1 l).2.1
variable {x}
def Gaussian.Block.row : Block x →[Equiv.Perm (Fin n)] rearrangements (row ∘ x) :=
  ⟨fun y => ⟨_, orbit_eq_iff.1 (congrArg Prod.fst y.2)⟩, fun _ _ => rfl⟩
def Gaussian.Block.column : Block x →[Equiv.Perm (Fin n)] rearrangements (Prod.snd ∘ x) :=
  ⟨fun y => ⟨_, orbit_eq_iff.1 (congrArg Prod.snd y.2)⟩, fun _ _ => rfl⟩
variable (b a) (x : Fin n → κ × ι × Patterns S)
abbrev Gaussian.blockLayout : Layout (Block x) := ((arrayLayout S b a).pow n).comap (·.1)
variable (F) in
abbrev Gaussian.blockWeight : ℝ := exp (∑ l, (logWeight S F (b (x l).1) + logWeight S F (a (x l).2.1)))
abbrev Gaussian.blockSize : ℝ :=
  blockWeight F b a x * (blockLayout b a x).size G.functional (algebraMap O σ.Ω ∘ blockCoeff x m)
variable {b a x}
theorem Gaussian.blockLayout_row : (blockLayout b a x).partitionAt rowStart ≤ .ker Block.row :=
  fun _ _ same => Subtype.ext (funext fun l => fullEdgeLayout_start (same l).1)
theorem Gaussian.blockLayout_column :
    (blockLayout b a x).partitionAt S.columnStart ≤ .ker Block.column :=
  fun _ _ same => Subtype.ext (funext fun l => fullEdgeLayout_start (same l).2)
end Blocks
variable {n : ℕ} (x : Fin n → κ × ι × Patterns S)
theorem Gaussian.blockSize_eq : blockSize b a m G x = ((arrayLayout S b a).pow n).size G.functional fun y =>
    if blockType y = blockType x then ∏ l, arrayCoeff S F σ b a m (y l) else 0 := by
  let w := logWeight S F
  have rows (y : Block x) : ∑ l, w (b (y.1 l).1) = ∑ l, w (b (x l).1) :=
    rearrangements.sum_comp (Block.row y) (w <| b ·.1)
  have columns (y : Block x) : ∑ l, w (a (y.1 l).2.1) = ∑ l, w (a (x l).2.1) :=
    rearrangements.sum_comp (Block.column y) (w <| a ·.1)
  have power (f : Fin n → ℝ) : ∏ l, σ.realPower (f l) = σ.realPower (∑ l, f l) :=
    (map_prod σ.realPower.toMonoidHom ..).symm
  rw [blockSize, ← size_realPower_smul]
  refine .symm (size_eq_of_injective _ Subtype.val_injective ?support ?coeff (by simp))
  case support => exact fun y ne => ⟨⟨y, (ite_ne_right_iff.1 ne).1⟩, rfl⟩
  case coeff =>
    intro y
    simp [show blockType y.1 = blockType x from y.2, arrayCoeff, blockCoeff, prod_mul_distrib,
      power, sum_add_distrib, w, rows y, columns y]
theorem Gaussian.blockSize_le_pow : blockSize b a m G x ≤ stageSize S b a m G ^ n := by
  simp only [blockSize_eq, Prod.ext_iff, ite_and]
  grw [size_ite_le_of_le_ker _ ?rows, size_ite_le_of_le_ker _ ?columns, size_pow, stageSize]
  case rows =>
    exact fun _ _ same => (have eqStep1 := funext fun l => fullEdgeLayout_start (same l).1; congr(rearrangements $eqStep1 = _))
  case columns =>
    exact fun _ _ same => (have eqStep1 := funext fun l => fullEdgeLayout_start (same l).2; congr(rearrangements $eqStep1 = _))
theorem Gaussian.stageSize_le_of_blockSize_le {z : ℝ} (hz : 0 ≤ z)
    (le : ∀ n (x : Fin n → κ × ι × Patterns S), blockSize b a m G x ≤ z ^ n) :
    stageSize S b a m G ≤ z :=
  size_le_of_types _ blockType blockType_smul hz (by simpa only [blockSize_eq] using le)
end
end
end

-- New.Model.Adelic.Lattices.BuiltFrom
section
abbrev sourceTypeUp0948.{u} {α : Sort u} (_ : α) : Sort u := α
open NumberField IsDedekindDomain ValuedModule RankModule PlaceModule Matrix Finset Filter
  MetricLattice Discrete
open Tensor (mass mass_nonneg)
open scoped House
noncomputable section
variable {K : Type} [Field K] {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]
structure GaussianModel.Definable (G : GaussianModel K) where
  {ι : Type}
  [fintype : Fintype ι]
  sub : G.M.Sub ι
  mem : IsDefinableFrom G.steps sub
namespace GaussianModel.Definable
instance srcUp09481 : sourceTypeUp0948 (@fintype) := @fintype
variable {G : GaussianModel K} (A B : G.Definable) (g : LocalPerm)
abbrev zero : G.Definable := ⟨(⊥ : G.M.Sub Empty), .bot⟩
abbrev directSum : G.Definable := ⟨_, A.mem.directSum B.mem⟩
abbrev infKer (p : Matrix κ A.ι (𝓞 K)) : G.Definable :=
  ⟨_, A.mem.infKer (p.mapAlgebraMap K)⟩
abbrev box (U : κ → G.steps) : G.Definable := ⟨.box (U ·), .box fun i => .of_mem (U i).2⟩
theorem mk_congr {S T : G.M.Sub ι} {hS hT} (eq : S = T) : mk S hS = mk T hT := by simp only [eq]
instance : MulAction LocalPerm G.Definable where
  smul g A := ⟨_, G.isDefinableFrom_smul g A.mem⟩
  one_smul A := mk_congr (one_smul _ A.sub)
  mul_smul g h A := mk_congr (mul_smul g h A.sub)
theorem smul_directSum : g • A.directSum B = (g • A).directSum (g • B) :=
  mk_congr ((G.action _).isLax.map_directSum ..)
theorem smul_infKer (p : Matrix κ A.ι (𝓞 K)) : g • A.infKer p = (g • A).infKer p :=
  mk_congr ((G.action _).app_infKer ..)
theorem smul_box (U : κ → G.steps) :
    g • box U = box fun i => ⟨_, G.smul_mem_steps (.ofLocalPerm g) _ (U i).2⟩ :=
  mk_congr ((G.action _).isLax.map_box _)
end GaussianModel.Definable
variable [NumberField K]
section
namespace GlobalLattices
end GlobalLattices
open GlobalLattices
variable {G : GaussianModel K} {L : GlobalLattices G} {A B : G.Definable} {x : ℝ}
variable (L) in
inductive GlobalLattices.Builds : G.Definable → G.Definable → ℝ → Prop
  | box {μ : Type} [Fintype μ] {B} (U : μ → G.steps) :
    Builds B (B.directSum (.box U)) (Fintype.card μ * Real.log 2)
  | infKer {ρ : Type} [Fintype ρ] {B} (p : Matrix ρ B.ι (𝓞 K)) (s n) :
    Builds B (B.infKer p) (p.hadamardSize - L.index s n p B.sub)
  | map {B C : G.Definable} (f : C.ι → B.ι) :
    C.sub = B.sub.map (selectionMatrix K f) → Builds B C 0
  | trans {A B C x y} : Builds A B x → Builds B C y → Builds A C (y + x)
@[local simp] alias GlobalLattices.auxUp09482 := Sub.ext_iff
@[local simp] alias GlobalLattices.auxUp09483 := Sum.forall_fun_iff_forall_elim
@[local simp] alias GlobalLattices.auxUp09484 := Sum.exists_fun_iff_exists_elim
@[local simp] alias GlobalLattices.auxUp09485 := Sub.mem_map_selectionMatrix
@[local simp] alias GlobalLattices.auxUp09486 := selectionMatrix_map
@[local simp] alias GlobalLattices.auxUp09487 := onTuples_mul
@[local simp] alias GlobalLattices.auxUp09488 := Sum.elim_eq_iff
open GaussianModel.Definable
theorem Matrix.hadamardSize_mul_selectionMatrix_le (p : Matrix ρ ι (𝓞 K)) (f : ι → κ) :
    (p * selectionMatrix (𝓞 K) f).hadamardSize ≤ p.hadamardSize := by
  have rows_le (i) : mass (selectionMatrix (𝓞 K) f i) ≤ 1 := by
    simp [mass, selectionMatrix, apply_ite, card_le_one]
  refine sum_le_sum fun j _ => Real.log_le_log (by grind [mass_nonneg]) ?_
  simpa [mass] using p.mass_mul_le rows_le j
omit [NumberField K] in
theorem GlobalLattices.infKer_fromCols_zero (p : Matrix ρ B.ι (𝓞 K)) (E) :
    (B.directSum E).infKer (p.fromCols 0) = (B.infKer p).directSum E :=
  mk_congr (by simp [fromCols_map, onTuples_fromCols, and_right_comm])
theorem GlobalLattices.price_fromCols_zero (p : Matrix ρ B.ι (𝓞 K)) (s n) (E : G.Definable) :
    (p.fromCols (0 : Matrix ρ E.ι _)).hadamardSize -
      L.index s n (p.fromCols 0) (B.directSum E).sub = p.hadamardSize - L.index s n p B.sub := by
  have size : (p.fromCols (0 : Matrix ρ E.ι _)).hadamardSize = p.hadamardSize := by
    simp [hadamardSize]
  have image {R} [CommRing R] {M : ValuedModule R} (X : M.Sub B.ι) (Y : M.Sub E.ι)
      (t : Matrix ρ B.ι R) (D) : (X.directSum Y).mapSup (t.fromCols 0) D = X.mapSup t D := by
    simpa [Sub.mem_mapSup, onTuples_fromCols, and_right_comm]
      using fun _ _ _ _ _ _ => ⟨0, zero_mem _⟩
  have at_prime (𝔭) : (L 𝔭).truncatedIndex (p.fromCols 0) (B.sub.directSum E.sub) n =
      (L 𝔭).truncatedIndex p B.sub n := by
    simp [IntegralStructure.truncatedIndex, ((L 𝔭).isLax_lattice n).map_directSum, Sub.map,
      fromCols_map, image]
  simp only [size, index, at_prime]
omit [NumberField K] in
theorem GlobalLattices.directSum_eq_map {C : G.Definable} {f : C.ι → B.ι}
    (eq : C.sub = B.sub.map (selectionMatrix K f)) (E : G.Definable) :
    (C.directSum E).sub = (B.directSum E).sub.map (selectionMatrix K (Sum.map f id)) := by
  simp [eq, Sum.elim_comp_map, and_right_comm (b := _ ∈ E.sub)]
omit [NumberField K] in
theorem GlobalLattices.zero_directSum_eq_map (B : G.Definable) :
    (zero.directSum B).sub = B.sub.map (selectionMatrix K (Sum.elim Empty.elim id)) := by
  simp [Sum.comp_elim, eq_iff_true_of_subsingleton]
namespace GlobalLattices.Builds
theorem swap {D E} : L.Builds ((B.directSum D).directSum E) ((B.directSum E).directSum D) 0 :=
  map (Sum.elim (Sum.map Sum.inl id) (Sum.inl ∘ Sum.inr))
    (by simp [Sum.comp_elim, Sum.elim_comp_map, ← Function.comp_assoc, and_right_comm])
theorem directSum (h : L.Builds A B x) (E) : L.Builds (A.directSum E) (B.directSum E) x := by
  induction h with
  | box U => simpa using (box U).trans swap
  | infKer p s n =>
    rw [← infKer_fromCols_zero, ← price_fromCols_zero p s n E]
    exact infKer ..
  | map f eq => exact map _ (directSum_eq_map eq E)
  | trans _ _ first second => exact first.trans second
theorem smul (h : L.Builds A B x) (g : LocalPerm) : L.Builds (g • A) (g • B) x := by
  induction h with
  | box U =>
    rw [smul_directSum, smul_box]
    exact box _
  | @infKer _ _ B p s n =>
    rw [smul_infKer, ← L.index_app (.ofLocalPerm g)]
    exact infKer (B := g • B) p s n
  | @map B C f eq =>
    exact map (B := g • B) (C := g • C) f ((congrArg (g • ·) eq).trans (Hom.app_map ..))
  | trans _ _ first second => exact first.trans second
end GlobalLattices.Builds
end
end
end

-- New.Model.Adelic.Pencil.FarPoint
section
open NumberField ParabolicBundle
noncomputable section
namespace DigitHeight
variable {K : Type} [Field K] [NumberField K] {t : 𝓞 K} {Q a k : ℕ}
variable (t Q a) in
abbrev markedPointModulus (v : Option (Fin k)) : 𝓞 K :=
  v.elim (a * Q : ℕ) fun j => t + ((j : ℕ) + 1) * Q
structure HasDominantDenominator (t : 𝓞 K) (Q : ℕ) : Prop where
  isCoprime : IsCoprime t Q
  pos : 0 < Q
  house_le : 2 * house (t : K) ≤ Q
namespace HasDominantDenominator
variable (far : HasDominantDenominator t Q)
include far
theorem le_norm (j : ℕ) (σ : K →+* ℂ) : Q / 2 ≤ ‖σ (t + (j + 1) * Q : 𝓞 K)‖ := by
  have re_eq : (σ (t + (j + 1) * Q : 𝓞 K)).re = (σ t).re + (j + 1) * Q := by simp
  grw [← Complex.re_le_norm, re_eq, ← j.cast_nonneg (α := ℝ)]
  linarith [neg_le_of_abs_le (σ t).abs_re_le_norm, norm_embedding_le_house (t : K) σ, far.house_le]
theorem add_mul_ne_zero (j : ℕ) : t + (j + 1) * Q ≠ 0 := fun zero =>
  (far.le_norm j (Classical.arbitrary _)).not_gt (by simpa [zero] using far.pos)
theorem le : house (t : K) ≤ Q := by linarith [far.house_le, house_nonneg (t : K)]
theorem notMem_range_negMarkedPoints :
    ((t / (Q : 𝓞 K) : K) : OnePoint K) ∉ Set.range (negMarkedPoints K k) := by
  rintro ⟨_ | i, eq⟩
  · simp [negMarkedPoints_apply] at eq
  · refine far.add_mul_ne_zero i (RingOfIntegers.coe_injective ?_)
    have t_eq : -((i : ℕ) + 1) * Q = (t : K) :=
      (eq_div_iff (mod_cast far.pos.ne')).1 (OnePoint.coe_injective eq)
    simp [← t_eq, -neg_add_rev]
theorem normalizedLogAbsNorm_mem_Icc (j : Fin k) :
    normalizedLogAbsNorm ((t + (j + 1) * Q :) : K) ∈ Set.Icc (Real.log Q - 1) (Real.log Q + k) := by
  have one_le : (1 : ℝ) ≤ Q := mod_cast far.pos
  have lower : Real.log (Q / 2) ≤ normalizedLogAbsNorm ((t + (j + 1) * Q :) : K) :=
    log_le_normalizedLogAbsNorm (by positivity) (far.le_norm j)
  have upper : normalizedLogAbsNorm ((t + (j + 1) * Q :) : K) ≤ Real.log (Q * (k + 1)) := by
    refine normalizedLogAbsNorm_le_log_of_house_le (by bound) ?_
    push_cast
    grw [house_add_le, far.le, ← Nat.cast_succ, house_nat_mul, j.2.nat_succ_le]
    all_goals simp [house, mul_add, add_comm, mul_comm]
  rw [Real.log_div (by positivity) two_ne_zero] at lower
  grw [Real.log_mul (by positivity) (by positivity),
    Real.log_le_sub_one_of_pos (x := k + 1) (by positivity)] at upper
  exact ⟨by linarith [Real.log_two_lt_d9], by linarith⟩
variable (dvd : ∃ m : ℕ, a ∣ Q ^ m)
include dvd
theorem pos_of_dvd : 0 < a := dvd.elim fun m => (Nat.pos_of_dvd_of_pos · (pow_pos far.pos m))
theorem span_eq_top (b : 𝓞 K) : Ideal.span {((a * Q : ℕ) : 𝓞 K), t + b * Q} = ⊤ := by
  obtain ⟨m, dvd⟩ := dvd
  have coprime : IsCoprime (Q : 𝓞 K) (t + b * Q) := far.isCoprime.symm.add_mul_right_right b
  have power : (a : 𝓞 K) ∣ Q ^ m := mod_cast Nat.cast_dvd_cast dvd
  rw [Ideal.span_insert, Ideal.sup_eq_top_iff_isCoprime, Nat.cast_mul]
  exact (coprime.pow_left.of_isCoprime_of_dvd_left power).mul_left coprime
theorem factorial_mem_span : Pairwise fun v w : Option (Fin k) =>
    (k.factorial : 𝓞 K) ∈ Ideal.span {markedPointModulus t Q a v, markedPointModulus t Q a w} := by
  rintro (_ | i) (_ | j) ne
  · exact absurd rfl ne
  · exact (far.span_eq_top dvd _).ge trivial
  · exact Set.pair_comm .. ▸ (far.span_eq_top dvd _).ge trivial
  obtain ⟨α, β, bezout⟩ := far.isCoprime
  obtain ⟨c, eq⟩ : (j - i : ℤ) ∣ k.factorial :=
    Int.dvd_natCast.2 (Nat.dvd_factorial (by grind) (by grind))
  replace eq : (k.factorial : 𝓞 K) = (j - i) * c := mod_cast congrArg (Int.cast (R := 𝓞 K)) eq
  refine Ideal.mem_span_pair.2 ⟨c * (α * (j + 1) - β), c * (β - α * (i + 1)), ?_⟩
  simp only [Option.elim_some]
  linear_combination (j - i) * c * bezout - eq
end HasDominantDenominator
end DigitHeight
end
end

-- New.Seed.Uncrossing.Network
section
open Finset Classical Tensor TensorClass
open Fintype (card)
namespace PlaneNet
open Circuit (IsCheckedOnPairs)
variable {K V V' D E X X' S : Type} [CommRing K] {w : ℕ} {m m' : Multiset (Sym2 V)}
abbrev mapEnds (f : V → V') : Multiset (Sym2 V) →+ Multiset (Sym2 V') :=
  Multiset.mapAddMonoidHom (.map f)
variable [DecidableEq V] {ends : E → Sym2 V}
def endsOf (m : Multiset (Sym2 V)) (e : m) : Sym2 V := e
theorem sum_endsOf (m : Multiset (Sym2 V)) : ∑ e, {endsOf m e} = m :=
  (congrArg Multiset.sum (m.map_univ ({·}))).trans m.sum_map_singleton
theorem sum_map_endsOf (f : V → V') (m : Multiset (Sym2 V)) :
    ∑ e, {(endsOf m e).map f} = mapEnds f m := by
  simpa using (have eqStep1 := sum_endsOf m; congr(mapEnds f ($eqStep1)))
def degree (v : V) : Multiset (Sym2 V) →+ ℕ := Multiset.countPAddMonoidHom (v ∈ ·)
@[simp] theorem degree_singleton (v : V) (e) : degree v {e} = if v ∈ e then 1 else 0 := by
  simp [degree, ← Multiset.cons_zero, Multiset.countP_cons]
def bitsAt (ends : E → Sym2 V) (v : V) (z : E → Bool) (e : E) : Bool := v ∈ ends e && z e
abbrev CodesBits (ends : E → Sym2 V) (see : V → (E → Bool) → S) : Prop :=
  ∀ v z z', see v z = see v z' ↔ ∀ e, v ∈ ends e → z e = z' e
theorem codesBits_bitsAt : CodesBits ends (bitsAt ends) := by
  simp only [CodesBits, funext_iff, bitsAt]
  grind
omit [DecidableEq V] in
theorem CodesBits.injective {see : V → (E → Bool) → S} (codes : CodesBits ends see) :
    Function.Injective fun z v => see v z :=
  fun _ _ eq => funext fun e => (codes ..).1 (congrFun eq _) e (Sym2.out_fst_mem _)
omit [DecidableEq V] in
theorem CodesBits.isCheckedOnPairs {see : V → (E → Bool) → S} (codes : CodesBits ends see) :
    IsCheckedOnPairs see := by
  intro view pairs
  choose z (own : ∀ v, view v = see v (z v)) _ using fun v => pairs v v
  simp only [own, codes] at pairs ⊢
  refine ⟨fun e => z (ends e).out.1 e, fun v e mem => ?_⟩
  obtain ⟨y, first, other⟩ := pairs (ends e).out.1 v
  exact (other e mem).trans (first e (Sym2.out_fst_mem _)).symm
theorem exists_state [Fintype S] (hS : 2 ^ w ≤ card S) {v : V} (few : degree v m ≤ w) :
    ∃ state : (m → Bool) → S, ∀ z z', state z = state z' ↔ ∀ e, v ∈ endsOf m e → z e = z' e := by
  obtain ⟨code⟩ : Nonempty (({e // v ∈ endsOf m e} → Bool) ↪ S) :=
    Function.Embedding.nonempty_of_card_le <| by
      grw [← hS, ← few, ← congrArg (degree v) (sum_endsOf m)]
      simp [Fintype.card_subtype]
  exact ⟨fun z => code (z ·), by simp [funext_iff]⟩
variable [Fintype V] [Fintype E] {Z : Type} [Fintype Z] {see : V → Z → S} {T : (V → X) → ℤ}
noncomputable def acceptedCount (see : V → Z → S) (test : V → X → S → Prop) (x : V → X) : ℤ :=
  #{z | ∀ v, test v (x v) (see v z)}
variable (m T) in
def IsNetwork : Prop := ∃ test, acceptedCount (bitsAt (endsOf m)) test = T
theorem IsNetwork.abs_le (h : IsNetwork m T) (x) : |T x| ≤ 2 ^ m.card := by
  obtain ⟨test, rfl⟩ := h
  simpa [acceptedCount] using mod_cast (card_le_univ _).trans_eq (by simp)
theorem IsNetwork.comp (h : IsNetwork m T) (f : V → X' → X) :
    IsNetwork m fun x => T fun v => f v (x v) := by
  obtain ⟨test, rfl⟩ := h
  exact ⟨fun v a => test v (f v a), rfl⟩
theorem isNetwork_ite (p : V → X → Prop) :
    IsNetwork m fun x => if ∀ v, p v (x v) then 1 else 0 := by
  refine ⟨fun v a y => p v a ∧ y = bitsAt (endsOf m) v ⊥, funext fun x => ?_⟩
  have only_false (z) : (∀ v, bitsAt (endsOf m) v z = bitsAt (endsOf m) v ⊥) ↔ z = ⊥ :=
    funext_iff.symm.trans codesBits_bitsAt.injective.eq_iff
  split_ifs with accepted <;> simp [acceptedCount, forall_and, only_false, filter_eq', accepted]
abbrev knowing {Y : V → Type} (view : ∀ v, S → Y v) : Partitions V S := fun v => .ker (view v)
variable (K) in
noncomputable def wires : Multiset (Sym2 V) →+ TensorClass K V :=
  Multiset.sumAddMonoidHom.comp
    (Multiset.mapAddMonoidHom (Sym2.lift ⟨(wire K · ·), wire_comm⟩))
omit [DecidableEq V] [Fintype V] in
@[simp] theorem wires_singleton (u v : V) : wires K {s(u, v)} = wire K u v := by simp [wires]
omit [DecidableEq V] in
theorem CodesBits.wires_eq [DecidableEq E] {see : V → (E → Bool) → S} (codes : CodesBits ends see)
    (hm : ∑ e, {ends e} = m) : wires K m = classOf (knowing see) 1 := by
  let bit (e : Sym2 V) : Partitions V Bool := .push ⊥ ((↑) : {v // v ∈ e} → V)
  have chord : ∀ e, wires K {e} = classOf (bit e) 1 := Sym2.ind fun u v =>
    (wires_singleton u v).trans (classOf_congr (.refl _) (by simp) (by simp [bit]))
  have knows (e v b b') : bit e v b b' ↔ (v ∈ e → b = b') := Partitions.push_val_apply
  have all : knowing see = .pi fun e => bit (ends e) :=
    Partitions.ext (by simp only [Setoid.ker_def, codes, Partitions.pi_apply, knows, implies_true])
  calc wires K m = ∑ e, classOf (bit (ends e)) 1 := by simp [← hm, chord]
    _ = classOf (knowing see) 1 := by simp [← classOf_pi, all, Pi.one_def]
theorem push_ghz_le_wires {n : ℕ} (c : Fin (n + 1) → V) :
    push c (ghz Bool) ≤ wires K (∑ i, {s(c i, c (i + 1))}) := by
  rw [codesBits_bitsAt.wires_eq rfl]
  refine IsSimulatedBy.of_injective (h := fun b _ => b) Function.const_injective (by simp)
    (fun z _ near => ?onto) fun _ b _ b' _ same => ?known
  case known =>
    exact Partitions.push_apply.2 fun i eq => (codesBits_bitsAt ..).1 same i (by simp [eq])
  have next (i : Fin n) : z i.castSucc = z i.succ := by
    obtain ⟨_, ⟨b, -, rfl⟩, seen⟩ := near (c i.succ)
    calc z i.castSucc = b := (codesBits_bitsAt ..).1 seen _ (by simp)
      _ = z i.succ := ((codesBits_bitsAt ..).1 seen _ (by simp)).symm
  exact ⟨z 0, funext (Fin.induction rfl fun i same => same.trans (next i))⟩
omit [DecidableEq V] in
theorem mem_images_iff_exists_test {A : Type} {row : V → A → X} {R : A → K} :
    R ∈ (classOf (knowing see) 1).images (knowing row) ↔
      ∃ test, (fun a => ↑(acceptedCount see test (row · a))) = R := by
  have boxes (B) : ((knowing row).prod (knowing see)).IsBox B ↔
      ∃ test : V → X → S → Prop, {p | ∀ v, test v (row v p.1) (see v p.2)} = B := by
    constructor
    · exact fun box => ⟨fun v a s => ∃ p ∈ B, a = row v p.1 ∧ s = see v p.2,
        Set.Subset.antisymm box fun p mem _ => ⟨p, mem, rfl, rfl⟩⟩
    · rintro ⟨test, rfl⟩ p near v
      obtain ⟨p', accepted, input, view⟩ := near v
      convert accepted v using 1
  have count (test : V → X → S → Prop) :
      fibreSum {p : A × Z | ∀ v, test v (row v p.1) (see v p.2)} (1 : Z → K) =
        fun a => ↑(acceptedCount see test (row · a)) := by
    simp [funext_iff, acceptedCount]
  simp [images_classOf, Tensor.images, boxes, count]
theorem mem_images_wires_iff {A : Type} {row : V → A → X} {R : A → K} :
    R ∈ (wires K m).images (knowing row) ↔
      ∃ T, IsNetwork m T ∧ (fun a => ↑(T (row · a))) = R := by
  simp [codesBits_bitsAt.wires_eq (sum_endsOf m), mem_images_iff_exists_test, IsNetwork]
theorem isNetwork_iff_mem_images :
    IsNetwork m T ↔ T ∈ (wires ℤ m).images (knowing Function.eval) := by
  simp [mem_images_wires_iff]
theorem isNetwork_iff {see : V → (E → Bool) → S} (codes : CodesBits ends see)
    (hm : ∑ e, {ends e} = m) : IsNetwork m T ↔ ∃ test, acceptedCount see test = T := by
  simp [isNetwork_iff_mem_images, codes.wires_eq hm, mem_images_iff_exists_test]
theorem isNetwork_acceptedCount (le : classOf (knowing see) 1 ≤ wires ℤ m) (test) :
    IsNetwork m (acceptedCount see test : (V → X) → ℤ) := by
  let τ : Partitions V (V → X) := knowing Function.eval
  have subset : (classOf (knowing see) 1).images τ ⊆ (wires ℤ m).images τ := by simpa using le id τ
  exact isNetwork_iff_mem_images.2 (subset (mem_images_iff_exists_test.2 ⟨test, rfl⟩))
theorem isNetwork_add_iff {see : V → _ → S} (codes : CodesBits (endsOf m') see) :
    IsNetwork (m + m') T ↔ ∃ U, IsNetwork m U ∧
      (fun x => ∑ z, U fun v => (x v, see v z)) = T := by
  have pairs : (knowing Function.eval).prod (knowing see) =
      knowing fun v (p : (V → X) × _) => (p.1 v, see v p.2) :=
    Partitions.ext (by simp [Setoid.ker_def])
  rw [isNetwork_iff_mem_images, map_add, codes.wires_eq (sum_endsOf m'), images_add, pairs]
  simp [mem_images_wires_iff]
variable [Fintype V'] [DecidableEq V'] {c : V' → V} {m₀ : Multiset (Sym2 V')}
theorem isNetwork_mapEnds_iff (hc : c.Injective) : IsNetwork (mapEnds c m₀) T ↔
    ∃ (outer : V → X → Prop) (U : _), IsNetwork m₀ U ∧
      (fun x => if ∀ v ∉ Set.range c, outer v (x v) then U (x ∘ c) else 0) = T := by
  let ends (e) := (endsOf m₀ e).map c
  have inside (i z) : bitsAt ends (c i) z = bitsAt (endsOf m₀) i z := by
    simp [funext_iff, bitsAt, ends, hc.eq_iff]
  have outside (v) (hv : v ∉ Set.range c) (z) : bitsAt ends v z = ⊥ := by
    simp_all [funext_iff, bitsAt, ends]
  have factor (test : V → X → _ → Prop) : acceptedCount (bitsAt ends) test = fun x =>
      if ∀ v ∉ Set.range c, test v (x v) ⊥ then
        acceptedCount (bitsAt (endsOf m₀)) (test ∘ c) (x ∘ c) else 0 := by
    ext x
    split_ifs with accepted
    · exact congrArg Nat.cast (congrArg card (filter_congr fun z _ => by grind))
    · simpa [acceptedCount] using by grind
  rw [isNetwork_iff (ends := ends) codesBits_bitsAt (sum_map_endsOf c m₀)]
  constructor
  · rintro ⟨test, rfl⟩
    exact ⟨(test · · ⊥), _, ⟨_, rfl⟩, (factor test).symm⟩
  · rintro ⟨outer, _, ⟨inner, rfl⟩, rfl⟩
    refine ⟨Function.extend c inner fun v a _ => outer v a, ?_⟩
    simp +contextual [factor, Function.extend_comp hc, Function.extend_apply']
theorem IsNetwork.exists_exchange (few : ∀ v, degree v m ≤ w) (hc : c.Injective)
    (h : IsNetwork (mapEnds c m₀ + m) T) :
    ∃ (Φ : ((V' → X × Fin (2 ^ w)) → ℤ) →+ (V → X) → ℤ) (U : _), IsNetwork m₀ U ∧ T = Φ U ∧
      ∀ m₁ Y, IsNetwork m₁ Y → IsNetwork (mapEnds c m₁ + m) (Φ Y) := by
  choose state (coded : CodesBits (endsOf m) state) using
    fun v => exists_state (Fintype.card_fin _).ge (few v)
  obtain ⟨_, placed, rfl⟩ := (isNetwork_add_iff coded).1 h
  obtain ⟨outer, U, network, rfl⟩ := (isNetwork_mapEnds_iff hc).1 placed
  let Φ (Y : (V' → X × Fin (2 ^ w)) → ℤ) (x : V → X) := ∑ z,
    if ∀ v ∉ Set.range c, outer v (x v, state v z) then Y fun i => (x (c i), state (c i) z) else 0
  have additive (Y Y') : Φ (Y + Y') = Φ Y + Φ Y' := by
    simp [Φ, funext_iff, ite_add_zero, sum_add_distrib]
  exact ⟨.mk' Φ additive, U, network, rfl, fun m₁ Y other => (isNetwork_add_iff coded).2
    ⟨_, (isNetwork_mapEnds_iff hc).2 ⟨outer, Y, other, rfl⟩, rfl⟩⟩
abbrev legInputs (P : ℕ) {q : ℕ} (x : Fin q → D) (v : Fin P) : Option D := (List.ofFn x)[v.1]?
def IsSmallNetwork (P n q : ℕ) (F : (Fin q → D) → ℤ) : Prop :=
  q ∈ Set.Ioc 0 P ∧ ∃ m, (∀ v, degree v m ≤ n) ∧ ∃ T, IsNetwork m T ∧ F = T ∘ legInputs P
theorem IsSmallNetwork.isPlanarCount [Fintype D] {P n q : ℕ}
    {F : (Fin q → D) → ℤ} (h : IsSmallNetwork P n q F) (hD : 2 ^ n ≤ card D) :
    IsPlanarCount ((2 * P + 1) ^ 2) q F := by
  obtain ⟨⟨hq, q_le⟩, m, few, _, network, rfl⟩ := h
  choose var (codes : CodesBits (endsOf m) var) using fun v => exists_state hD (few v)
  obtain ⟨test, rfl⟩ := (isNetwork_iff codes (sum_endsOf m)).1 network
  let test' (i : Fin q) (v : Fin P) (a d : D) :=
    if leg : v < q then i = ⟨v, leg⟩ → test v a d else test v none d
  have passes (x z v) : test v (legInputs P x v) (var v z) ↔ ∀ i, test' i v (x i) (var v z) := by
    have := Fin.pos_iff_nonempty.1 hq
    by_cases leg : v < q <;> simp [test', leg]
  simp only [acceptedCount, Function.comp_def, passes, forall_comm (α := Fin P)]
  convert (isPlanarCount_of_pairs hq codes.injective codes.isCheckedOnPairs test').mono ?_
  grw [Fintype.card_fin, q_le, two_mul]
end PlaneNet
end

-- New.ModP.ParabolicBundle.LimitBundleFiltration
section
open Filter Topology RankModule CatZeroCone CatZeroCone.Ultralimit MetricLatticeHom
open scoped NNReal RealInnerProductSpace
noncomputable section
section
namespace ParabolicBundle
end ParabolicBundle
open ParabolicBundle
variable {K : Type} [Field K] {M : RankModule K}
class ParabolicBundle.WeightCone (K : outParam Type) [Field K] (M : outParam (RankModule K)) (X : Type*)
    [CatZeroCone X] where
  scale (X) : ℕ → ℝ≥0
  scale_pos (X) (k : ℕ) : 0 < scale k
  tendsto_scale (X) : Tendsto scale atTop atTop
  toUltralimit : X → Ultrapower M.Filtration
  isConeEmbedding_toUltralimit (X) : IsConeEmbedding toUltralimit
abbrev ParabolicBundle.LimitBundleFiltration [Infinite K] (X : Type*) [CatZeroCone X]
    [WeightCone K M X] : Type 1 :=
  Ultrapower (BundleFiltration M)
variable {X : Type*} [CatZeroCone X] [WeightCone K M X]
namespace ParabolicBundle.WeightCone
abbrev comap {Y : Type*} [CatZeroCone Y] {j : Y → X} (hj : IsConeEmbedding j) :
    WeightCone K M Y :=
  ⟨scale X, scale_pos X, tendsto_scale X, toUltralimit ∘ j,
    (isConeEmbedding_toUltralimit X).comp hj⟩
theorem exists_isIntegralApproximation (z : X) :
    ∃ w R, RealFiltration.IsIntegralApproximation (scale X) (toUltralimit z) w R := by
  let ξ := toUltralimit z
  choose w R integer _ near using fun i => RealFiltration.StepsIn.exists_hasIntegerJumps
    (x := scale X i • ξ.out i) (𝒟 := .univ) Set.mem_univ trivial trivial
  have large : Tendsto (scale X · : ℕ → ℝ) (hyperfilter ℕ) atTop :=
    (NNReal.tendsto_coe_atTop.2 (tendsto_scale X)).mono_left Nat.hyperfilter_le_atTop
  exact ⟨w, R, integer, ξ.represents_out.inv_smul_of_dist_smul_le large (.of_forall near)⟩
end ParabolicBundle.WeightCone
open WeightCone
variable [Infinite K]
section
namespace ParabolicBundle.LimitBundleFiltration
end ParabolicBundle.LimitBundleFiltration
open ParabolicBundle.LimitBundleFiltration
variable (ξ η : LimitBundleFiltration X) (s : OnePoint K) (z z' : X) (φ : RationalMap K)
def ParabolicBundle.LimitBundleFiltration.const : LimitBundleFiltration X := mapUltralimit (Subbundle.const M) (toUltralimit z)
def ParabolicBundle.LimitBundleFiltration.pullback : LimitBundleFiltration X := mapUltralimit (Subbundle.pullback φ) ξ
def ParabolicBundle.LimitBundleFiltration.limitFibre : Ultrapower M.Filtration := mapUltralimit (Subbundle.fibre s) ξ
theorem ParabolicBundle.LimitBundleFiltration.inner_le_inner_limitFibre : ⟪ξ, η⟫ ≤ ⟪ξ.limitFibre s, η.limitFibre s⟫ :=
  (isNormPreservingContraction_mapUltralimit _).inner_le_inner_map ..
theorem ParabolicBundle.LimitBundleFiltration.limitFibre_const : (const z).limitFibre s = toUltralimit z :=
  (represents_mapUltralimit _ (represents_mapUltralimit _ (represents_out _))).unique
    (represents_out _) fun _ => RealFiltration.ext fun _ => Subbundle.fibre_const _
variable (X) in
theorem ParabolicBundle.LimitBundleFiltration.isConeEmbedding_const : IsConeEmbedding (const : X → LimitBundleFiltration X) where
  map_inner z z' := by
    rw [← (isConeEmbedding_toUltralimit X).map_inner z]
    refine ge_antisymm ((isNormPreservingContraction_mapUltralimit _).inner_le_inner_map ..) ?_
    grw [inner_le_inner_limitFibre _ _ .infty, limitFibre_const, limitFibre_const]
theorem ParabolicBundle.LimitBundleFiltration.const_smul (c : ℝ≥0) : const (c • z) = c • const z := (isConeEmbedding_const X).map_smul ..
theorem ParabolicBundle.LimitBundleFiltration.const_zero : const (0 : X) = 0 := (isConeEmbedding_const X).map_zero
theorem ParabolicBundle.LimitBundleFiltration.inner_const_const : ⟪const z, const z'⟫ = ⟪z, z'⟫ := (isConeEmbedding_const X).map_inner ..
theorem ParabolicBundle.LimitBundleFiltration.norm_const : ‖const z‖ = ‖z‖ := (isConeEmbedding_const X).norm_map z
theorem ParabolicBundle.LimitBundleFiltration.const_coneAdd : const ((ConeAdd.coneAdd z z')) = (ConeAdd.coneAdd (const z) (const z')) :=
  (isConeEmbedding_const X).map_coneAdd ..
theorem ParabolicBundle.LimitBundleFiltration.norm_pullback : ‖ξ.pullback φ‖ = ‖ξ‖ :=
  (isNormPreservingContraction_mapUltralimit _).map_norm _
theorem ParabolicBundle.LimitBundleFiltration.norm_limitFibre : ‖ξ.limitFibre s‖ = ‖ξ‖ :=
  (isNormPreservingContraction_mapUltralimit _).map_norm _
theorem ParabolicBundle.LimitBundleFiltration.limitFibre_pullback : (ξ.pullback φ).limitFibre s = ξ.limitFibre (φ s) :=
  mapUltralimit_mapUltralimit ξ fun _ => Subbundle.fibre_pullback _
theorem ParabolicBundle.LimitBundleFiltration.pullback_const : (const z).pullback φ = const z :=
  mapUltralimit_mapUltralimit _ fun _ => Subbundle.pullback_const φ
def ParabolicBundle.LimitBundleFiltration.fibre : X := (isConeEmbedding_toUltralimit X).nearest (ξ.limitFibre s)
variable {ξ s z} in
theorem ParabolicBundle.LimitBundleFiltration.fibre_eq_of_limitFibre_eq (h : ξ.limitFibre s = toUltralimit z) : ξ.fibre s = z := by
  rw [fibre, h, IsConeEmbedding.nearest_apply]
@[simp] theorem ParabolicBundle.LimitBundleFiltration.fibre_const : (const z).fibre s = z :=
  fibre_eq_of_limitFibre_eq (limitFibre_const s z)
theorem ParabolicBundle.LimitBundleFiltration.fibre_pullback : (ξ.pullback φ).fibre s = ξ.fibre (φ s) := by
  rw [fibre, limitFibre_pullback, fibre]
theorem ParabolicBundle.LimitBundleFiltration.dist_fibre_le : dist (ξ.fibre s) (η.fibre s) ≤ dist ξ η :=
  ((isConeEmbedding_toUltralimit X).dist_nearest_le ..).trans
    ((isNormPreservingContraction_mapUltralimit _).dist_le ..)
theorem ParabolicBundle.LimitBundleFiltration.continuous_fibre : Continuous fun ξ : LimitBundleFiltration X => ξ.fibre s :=
  (LipschitzWith.mk_one (dist_fibre_le · · s)).continuous
theorem Continuous.fibre {α : Type*} [TopologicalSpace α]
    {f : α → LimitBundleFiltration X} (hf : Continuous f) (s) : Continuous fun a => (f a).fibre s :=
  (continuous_fibre s).comp hf
theorem ParabolicBundle.LimitBundleFiltration.norm_fibre_le : ‖ξ.fibre s‖ ≤ ‖ξ‖ :=
  ((isConeEmbedding_toUltralimit X).norm_nearest_le _).trans_eq (ξ.norm_limitFibre s)
theorem ParabolicBundle.LimitBundleFiltration.fibre_smul (c : ℝ≥0) : fibre (c • ξ) s = c • ξ.fibre s := by
  simp only [fibre, limitFibre, (isNormPreservingContraction_mapUltralimit _).map_smul,
    IsConeEmbedding.nearest_smul]
theorem ParabolicBundle.LimitBundleFiltration.inner_limitFibre_le : ⟪ξ.limitFibre s, toUltralimit z⟫ ≤ ⟪ξ.fibre s, z⟫ :=
  (isConeEmbedding_toUltralimit X).inner_le_inner_nearest ..
variable {η s z} in
theorem ParabolicBundle.LimitBundleFiltration.inner_le_inner_fibre (h : η.limitFibre s = toUltralimit z) : ⟪ξ, η⟫ ≤ ⟪ξ.fibre s, z⟫ := by
  grw [inner_le_inner_limitFibre _ _ s, h, inner_limitFibre_le]
theorem ParabolicBundle.LimitBundleFiltration.inner_const_le_inner_fibre : ⟪ξ, const z⟫ ≤ ⟪ξ.fibre s, z⟫ :=
  ξ.inner_le_inner_fibre (limitFibre_const s z)
end
end
end
end

-- New.ModP.Plane.Polynomials
section
open Function Matrix ParabolicBundle Polynomial OnePoint
open MvPolynomial (bind₁ polar isHomogeneous_X_pow)
def ModP.linearFormThrough {K : Type} [Field K] (s : OnePoint K) (b a : K) : K × K :=
  s.elim (b, a) fun s => (a, b - s * a)
namespace MvPolynomial
variable {R ι : Type*} [CommRing R] {P : MvPolynomial ι R} {v w : ι → R} {j k : ℕ}
theorem polar_comm : polar v j (polar w k P) = polar w k (polar v j P) := by
  have zero (v) (P : MvPolynomial ι R) : polar v 0 P = P := by simp [polar, coeff_zero_onLine]
  have leibniz (v k i) (P : MvPolynomial ι R) :
      polar v (k + 1) (P * X i) = polar v (k + 1) P * X i + v i • polar v k P := by
    simp [polar, onLine, mul_add]
  induction P using induction_on generalizing j k with
  | C a => cases j <;> cases k <;> simp [polar, onLine]
  | add => simp [*]
  | mul_X P i ih => cases j <;> cases k <;> simp [zero, leibniz, ih, add_right_comm]
theorem IsHomogeneous.polar_eq_C (hP : P.IsHomogeneous k) : .polar v k P = C (eval v P) :=
  hP.coeff_onLine X v
end MvPolynomial
namespace ModP.Plane
section Incidence
variable (K : Type) [Field K]
abbrev Line := OnePoint K ⊕ K × K
abbrev Point := OnePoint (OnePoint K × K)
variable {K} (Q : Point K) (t : OnePoint K)
def Point.through : Line K :=
  match Q, t with
  | ∞, t => .inl t
  | .some (s, _), ∞ => .inl s
  | .some (s, b), .some a => .inr (linearFormThrough s b a)
def Point.position : OnePoint K := Q.elim ∞ fun Q => t.elim Q.2 fun _ => Q.1
theorem bijective_position_through :
    Bijective fun φ : Point K × OnePoint K => (φ.1.position φ.2, φ.1.through φ.2) := by
  simp +contextual [Bijective, Injective, Surjective, OnePoint.forall, OnePoint.exists,
    Point.through, Point.position, linearFormThrough, sub_eq_iff_eq_add]
theorem Point.injective_through : Injective Q.through := by
  revert Q
  simp +contextual [Injective, OnePoint.forall, Point.through, linearFormThrough]
theorem Point.eq_of_through_eq {Q Q' : Point K} {s s' t t' : OnePoint K} (ne : s ≠ t)
    (first : Q.through s = Q'.through s') (second : Q.through t = Q'.through t') : Q = Q' := by
  revert Q Q' s s' t t'
  simp +contextual [OnePoint.forall, Point.through, linearFormThrough]
  grind
theorem Point.exists_through_eq (l l' : Line K) :
    ∃ (Q : Point K) (s s' : OnePoint K), Q.through s = l ∧ Q.through s' = l' := by
  obtain s | ⟨a, b⟩ := l <;> obtain s' | ⟨a', b'⟩ := l'
  ·
    exact ⟨∞, s, s', rfl, rfl⟩
  iterate 2
    cases ‹OnePoint K› <;>
      simp [OnePoint.exists, through, linearFormThrough, sub_eq_iff_eq_add]
  obtain rfl | ne := eq_or_ne a a'
  ·
    exact ⟨.some (∞, a), b, b', rfl, rfl⟩
  ·
    let s := (b' - b) / (a - a')
    use .some (s, b + s * a), a, a'
    simp [through, linearFormThrough]
    grind
end Incidence
variable {K : Type} [Field K] {n d : ℕ} (s t : OnePoint K)
abbrev Exponent (n : ℕ) := Σ j : Fin (n + 1), Fin (n - j + 1)
variable (K) in
noncomputable def Exponent.monomial (m : Exponent n) : MvPolynomial (Fin 3) K :=
  .X 0 ^ (m.2 : ℕ) * .X 1 ^ (n - m.1 - m.2) * .X 2 ^ (m.1 : ℕ)
theorem Exponent.isHomogeneous_monomial (m : Exponent n) : (m.monomial K).IsHomogeneous n := by
  obtain ⟨j, i⟩ := m
  have degree : (monomial K ⟨j, i⟩).IsHomogeneous (i + (n - j - i) + j) :=
    ((isHomogeneous_X_pow ..).mul (isHomogeneous_X_pow ..)).mul (isHomogeneous_X_pow ..)
  convert degree
  omega
variable (K) in
structure Frame where
  line : Matrix (Fin 3) (Fin 2) K
  C : Fin 3 → K
variable {W : Type*} [AddCommGroup W] [Module K W] (G : Exponent n → W)
namespace Frame
variable (P : Frame K)
def lineAt : Fin 2 → Fin 3 → K := (P.line * (frame s).1)ᵀ
variable (n d) in
noncomputable def slice : Matrix (Fin (d + 1)) (Exponent n) K := coeffMatrix _ fun m =>
  bind₁ P.line.toMvPolynomial (polar P.C (n - d) (m.monomial K))
theorem moduleJet_slice (i j k : ℕ) (degree : i + j = d ∧ d + k = n) :
    moduleJet s ((P.slice n d).onTuples G) j = ∑ m, MvPolynomial.constantCoeff
      (polar (P.lineAt s 1) i (polar (P.lineAt s 0) j (polar P.C k (m.monomial K)))) • G m := by
  obtain ⟨rfl, rfl⟩ := degree
  let Φ (m : Exponent (i + j + k)) := polar P.C k (m.monomial K)
  have degree (m) : (Φ m).IsHomogeneous (j + i) :=
    .polar (by convert m.isHomogeneous_monomial using 1; omega)
  have isSection (m) : IsSection (i + j + 1) (bind₁ P.line.toMvPolynomial (Φ m)) :=
    ⟨_, by omega, (degree m).aeval _ P.line.toMvPolynomial_isHomogeneous⟩
  have jet (m) : jetAt (frame s) j (bind₁ P.line.toMvPolynomial (Φ m)) =
      (polar (P.lineAt s 0) j (Φ m)).eval (P.lineAt s 1) := by
    rw [jetAt_frame, localExpansion, expansion_bind₁]
    exact (MvPolynomial.aeval_polar _).symm
  rw [moduleJet, ← onTuples_mul, jetRow, slice, Nat.add_sub_cancel_left,
    formRows_mul_coeffMatrix _ isSection]
  simp only [onTuples_apply, of_apply, jet, (degree _).polar.polar_eq_C, Φ,
    MvPolynomial.constantCoeff_C]
end Frame
def Line.frame : Line K → Frame K :=
  Sum.elim (fun s => ⟨!![0, ParabolicBundle.frame s 0 1; 0, ParabolicBundle.frame s 1 1; 1, 0], ![ParabolicBundle.frame s 0 0, ParabolicBundle.frame s 1 0, 0]⟩)
    fun w => ⟨!![1, 0; 0, 1; w.1, w.2], ![0, 0, 1]⟩
def Point.frame (Q : Point K) : Frame K :=
  match Q with
  | ∞ => { line := !![1, 0; 0, 1; 0, 0], C := ![0, 0, 1] }
  | .some (.some s, c) => { line := !![0, 1; 0, 0; 1, 0], C := ![s, 1, c] }
  | .some (∞, c) => { line := !![0, 0; 0, 1; 1, 0], C := ![1, 0, c] }
theorem slice_origin (j : Fin (n + 1)) :
    (Point.frame ∞).slice n (n - j) = selectionMatrix K (⟨j, ·⟩) := by
  ext k ⟨j', i⟩
  let m := Exponent.monomial K ⟨j', i⟩
  have entry : (Point.frame ∞).slice n (n - j) k ⟨j', i⟩ =
      ((.C (X ^ i.1) * X ^ j'.1 : K[X][X]).coeff j).coeff k := calc
    _ = (expansion 1 (bind₁ !![1, 0; 0, 1; 0, 0].toMvPolynomial
          (polar ![0, 0, 1] (n - (n - j)) m))).coeff k := rfl
    _ = _ := by
        rw [expansion_bind₁, expansion, MvPolynomial.onLine, MvPolynomial.aeval_polar]
        simp [m, Exponent.monomial, Nat.sub_sub_self j.is_le]
  rw [entry, coeff_C_mul_X_pow]
  obtain rfl | ne := eq_or_ne j' j
  · simp [selectionMatrix, Fin.ext_iff, eq_comm]
  · simp [selectionMatrix, ne, Fin.val_ne_of_ne ne.symm]
theorem Point.frame_eq_lineAt : ∀ (Q : Point K) (t),
    let P := Q.frame
    let ℓ := (Q.through t).frame
    P.C = ℓ.lineAt (Q.position t) 1 ∧ P.lineAt t 1 = ℓ.lineAt (Q.position t) 0 ∧
      P.lineAt t 0 = ℓ.C := by
  simp [OnePoint.forall, through, position, frame, Line.frame, Frame.lineAt, val_frame, funext_iff,
    Fin.forall_fin_succ, linearFormThrough, mul_comm, -transpose_mul]
open Plane.Frame
noncomputable abbrev Line.jet (ℓ : Line K) (G : Exponent n → W) (j : ℕ) : Fin (n - j + 1) → W :=
  (ℓ.frame.slice n (n - j)).onTuples G
noncomputable abbrev Point.part (Q : Point K) (G : Exponent n → W) (d : ℕ) : Fin (d + 1) → W :=
  (Q.frame.slice n d).onTuples G
theorem jet_slice_point_eq_jet_slice_line (Q : Point K) (d i j : ℕ)
    (degree : i + j = d ∧ d ≤ n := by grind) :
    moduleJet t (Q.part G d) j = moduleJet (Q.position t) ((Q.through t).jet G j) i := by
  obtain ⟨point_eq, along_eq, across_eq⟩ := Q.frame_eq_lineAt t
  rw [moduleJet_slice _ _ _ i j (n - d) (by omega), moduleJet_slice _ _ _ (n - d) i j (by omega),
    ← point_eq, ← along_eq, ← across_eq]
  simp only [MvPolynomial.polar_comm (w := Q.frame.C)]
variable {G t} in
theorem Point.moduleJet_part_eq_zero {Q : Point K} {j k : ℕ}
    (across : ∀ j' < j, (Q.through t).jet G j' = 0) (orders : k < j ∧ k ≤ d ∧ d ≤ n) :
    moduleJet t (Q.part G d) k = 0 := by
  rw [jet_slice_point_eq_jet_slice_line t G Q d (d - k) k, across k orders.1]
  simp [moduleJet]
theorem moduleJet_jet_eq_of_axes {t t' : OnePoint K} (axes : s(t, t') = s(.some 0, ∞)) {i j : ℕ}
    (le : i + j ≤ n) :
    moduleJet (∞ : OnePoint K) (Line.jet (.inl t) G j) i =
      moduleJet (∞ : OnePoint K) (Line.jet (.inl t') G i) j := by
  have reverse (a b) (sum : a + b = i + j) :
      jetRow ((0 : K) : OnePoint K) (i + j + 1) a = jetRow ∞ (i + j + 1) b := by
    ext _ k
    simp [jetRow_apply, coeff_X_pow, show a = k ↔ b = i + j - k by omega]
  refine (jet_slice_point_eq_jet_slice_line t G ∞ (i + j) i j).symm.trans
    (.trans ?_ (jet_slice_point_eq_jet_slice_line t' G ∞ (i + j) j i))
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 axes <;>
    simp only [moduleJet, reverse i j rfl, reverse j i (add_comm ..)]
end ModP.Plane
end

-- New.ModP.ParabolicBundle.Reduction
section
open ParabolicBundle RankModule ValuedModule MetricLattice RealFiltration Subbundle
  BundleFiltration Filter Topology CatZeroCone
open scoped NNReal RealInnerProductSpace
noncomputable section
variable {O K k : Type} [CommRing O] [Field K] [Algebra O K] [Field k] {M : RankModule K}
  {σ : O →+* k} {N : RankModule k} (r : M.Reduction σ N)
namespace ValuedModule.Reduction
variable [Infinite K]
theorem app_le_comap_localParameter (x : Subbundle M) (s : OnePoint k) (e : ℕ) :
    r.app (x.sections e) ≤
      (r.app (x.sections (e + 1))).comap (mulLocalParameter s e) := by
  let T := (r.app (x.sections e)).hom (r.app (x.sections (e + 1)))
  have monomial (i t) (eq : localParameter t = (.X i : (MvPolynomial (Fin 2) K))) :
      mulMatrix (.X i) e (e + 1) ∈ T := by
    simpa [mulMatrix_map] using r.isLax.mem_hom (mulMatrix (.X i) e (e + 1))
      (by simp [mulMatrix_map, Sub.mem_hom, ← eq, ← x.isSaturatedAt_sections t e])
  have zero := monomial 0 (0 : K) (by simp [localParameter])
  have infty := monomial 1 .infty rfl
  suffices mulLocalParameter s e ∈ T from
    Sub.le_infComap_iff.2 ⟨le_top, this⟩
  cases s with
  | infty => exact infty
  | coe c =>
    convert T.sub_mem zero (T.smul_mem c infty)
    ext
    simp [mulMatrix, formMatrix, formRows, localParameter, sub_mul, MvPolynomial.C_mul']
variable [Infinite k]
theorem preservesRank_span_app : PreservesRank fun e (A : M.Sub (Fin e)) => span (r.app A) := by
  let c (x : Subbundle M) (e) := r.app (x.sections e)
  have grows (x) : Monotone fun e => span (c x e) := monotone_nat_of_le_succ fun e =>
    (span_map_localParameter .infty _).ge.trans
      (span_mono (Sub.map_le_iff_le_comap.2 (r.app_le_comap_localParameter x _ e)))
  refine {
    top_le := val_top_eq_one.le
    mono _ _ _ le := span_mono (r.isLax.monotone le)
    grows
    dim_le _ _ := (r.dim_app _).ge.trans dim_le_mul_val_span
    val_le x e := ?_ }
  have dim_values_le (s) : dim ((c x (e + 1)).valuesAt s) ≤ dim (c x (e + 1)) - dim (c x e) := by
    rw [dim_eq_dim_comap_add_dim_valuesAt s (c x (e + 1)), le_sub_iff_add_le, add_comm]
    exact add_le_add (dim_mono (r.app_le_comap_localParameter x s e)) le_rfl
  calc val (span (c x e))
    _ ≤ val (span (c x (e + 1))) := val_mono (grows x e.le_succ)
    _ ≤ dim (c x (e + 1)) - dim (c x e) := le_of_tendsto' (tendsto_val_span _) dim_values_le
    _ = val (span (x.sections (e + 1))) := by
        simp [c, r.dim_app, val_span_eq_dim_sub (.of_forall x.isSaturatedAt_sections)]
    _ ≤ val x := val_mono (x.span_sections_le _)
def subbundleHom : MetricLatticeHom (Subbundle M) (Subbundle N) := r.preservesRank_span_app.induced
theorem app_le_sections (x : Subbundle M) (e : ℕ) :
    r.app (x.sections e) ≤ (r.subbundleHom x).sections e :=
  (gc_span_sections e).le_u (r.preservesRank_span_app.le_induced (x.span_sections_le e))
theorem subbundleHom_const (S : M.Sub Unit) : r.subbundleHom (const M S) = const N (r.app S) :=
  (r.preservesRank_span_app.induced_const S).trans (congrArg span (r.app_pow ..))
theorem subbundleHom_mem {x : Subbundle M} (hx : x ∈ Subbundle.finiteDegree M) :
    r.subbundleHom x ∈ Subbundle.finiteDegree N :=
  BddAbove.range_mono _ (fun e => sub_le_sub (congrArg _ (r.subbundleHom.val_map x)).le
    ((r.dim_app _).ge.trans (dim_mono (r.app_le_sections x e)))) hx
variable {ξ : BundleFiltration M}
theorem hasFiniteDegreeSteps_map_subbundleHom (hξ : ξ.HasFiniteDegreeSteps) :
    HasFiniteDegreeSteps (ξ.map r.subbundleHom) :=
  ⟨hξ.isFinite.map _, fun a => r.subbundleHom_mem (hξ.stepsIn a)⟩
theorem parabolicDegree_le_parabolicDegree_map {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint K}
    {ν' : ι ↪ OnePoint k} {b : ι → OnePoint O} (hν : ∀ v, ν v = (b v).map (algebraMap O K))
    (hν' : ∀ v, ν' v = (b v).map σ) {z : ι → M.Filtration} {R : ι → ℕ}
    (hz : ∀ v, (z v).HasIntegerJumps (R v)) (hξ : ξ.HasFiniteDegreeSteps) :
    parabolicDegree ν z ξ ≤
      parabolicDegree ν' (z · |>.map r.subspaceHom) (ξ.map r.subbundleHom) := by
  set z' := (z · |>.map r.subspaceHom)
  have step (x) (hx : x ∈ finiteDegree M) :
      parabolicDegree ν z (indicator x) ≤ parabolicDegree ν' z' (indicator (r.subbundleHom x)) := by
    have reduces (e) : dim (x.sections e ⊓ parabolicSections ν z (R ·) e) ≤
        dim ((r.subbundleHom x).sections e ⊓ parabolicSections ν' z' (R ·) e) := by
      rw [← r.dim_app]
      exact dim_mono ((r.isLax.monotone.map_inf_le _ _).trans
        (inf_le_inf (r.app_le_sections x e) (r.app_parabolicSections_le hν hν')))
    have reduced := tendsto_sub_dim_inf_sections (ν := ν') (z := z') (fun v => (hz v).map _)
      (r.subbundleHom_mem hx)
    rw [r.subbundleHom.val_map] at reduced
    exact (sub_le_sub_iff_left _).1 <| le_of_tendsto_of_tendsto' reduced
      (tendsto_sub_dim_inf_sections hz hx) fun e => sub_le_sub_left (reduces e) _
  rw [parabolicDegree_eq_lovasz _ _ hξ.isFinite, parabolicDegree_eq_lovasz _ _ (hξ.isFinite.map _),
    lovasz_map]
  exact hξ.isFinite.lovasz_mono (by simp [parabolicDegree_indicator, BoundedOrderHom.map_bot'])
    (by simp [z', parabolicDegree_indicator, BoundedOrderHom.map_top', mean_map])
    fun a => step _ (hξ.stepsIn a)
end ValuedModule.Reduction
end
end
