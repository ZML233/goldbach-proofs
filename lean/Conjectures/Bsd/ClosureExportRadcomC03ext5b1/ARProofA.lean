import Conjectures.Goldbach.BsdClosureExportRadcomC03V2
import Conjectures.Bsd.ClosureExportRadcomC03ext5a

/-
C03 extension 5b1 (Flag proof stack): source HeckeWeil/AR proof files,
ShaFiniteness/Flags/Canon/* and Canonical (FrameFlags.has + FlagTheory instance).
Part of the genuine Flag stack; built over verified C03ext5a.
-/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped Topology unitInterval ENNReal NNReal BigOperators


section
open Filter WithTop
open scoped Topology
variable {α : Type*} {l : Filter α} {a : ℝ}
lemma Filter.Tendsto.wt {f : α → ℝ} (hf : Tendsto f l (𝓝 a)) :
    Tendsto (fun i => (f i : WithTop ℝ)) l (𝓝 (a : WithTop ℝ)) :=
  (WithTop.continuous_coe.tendsto a).comp hf
end
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Area formula metric compatibility. -/
structure AreaMetric (X : Type*) [ShiftLat X] [MetricSpace X] : Prop where
  integrable (x y : X) : IntegrableOn (call x y) (Ioi 0)
  dist_sq (x y : X) :
    dist x y ^ 2 = 2 * ((∫ t in Ioi 0, call x y t) + ∫ t in Ioi 0, call y x t)

variable {X : Type*} [ShiftLat X]

lemma call_cont (x y : X) : Continuous (call x y) :=
  LipschitzWith.continuous (K := ⟨rate X, rate_nonneg⟩) (.of_dist_le_mul
    fun s t => by rw [Real.dist_eq, Real.dist_eq]; exact call_slope x y s t)

lemma gap_inf_right_sum (a b c : X) :
    gap a (b ⊓ c) = gap a b + gap (a ⊓ b) c := by
  rw [gap_eq, gap_eq, gap_eq, inf_assoc]
  ring

lemma gap_sup_of_le (x y z : X) (h : y ≤ z) :
    gap (x ⊔ y) z = gap x z := by
  rw [gap_eq_sup, gap_eq_sup, sup_assoc, sup_eq_right.mpr h]

lemma gap_inf_of_le (x y z : X) (h : z ≤ y) :
    gap z (x ⊓ y) = gap z x := by
  rw [gap_eq, gap_eq, inf_left_comm, inf_eq_left.mpr h, inf_comm]

/-- Key identity for the diagonal equality. -/
lemma call_inf_sup (x y : X) {s : ℝ} (hs : 0 ≤ s) :
    call (x ⊓ y) (x ⊔ y) s = call x y s + call y x s := by
  have e : gap (x ⊔ y) (shift x s) = gap y (shift x s) := by
    rw [sup_comm]
    exact gap_sup_of_le _ _ _ (le_shift x hs)
  unfold call
  rw [shift_inf, gap_inf_right_sum, e]
  congr 1
  exact le_antisymm ((gap_mono_left inf_le_left _).trans_eq
    (gap_sup_of_le _ _ _ (le_shift y hs))) (gap_mono_left
      (le_inf le_sup_left (le_shift x hs)) _)

lemma call_lower (x y : X) {s : ℝ} (hs : 0 ≤ s) :
    call (x ⊓ y) y s = call x y s := by
  rw [call, shift_inf, gap_inf_of_le _ _ _ (le_shift y hs), call]

lemma call_upper (x y : X) {s : ℝ} (hs : 0 ≤ s) :
    call x (x ⊔ y) s = call x y s := by
  rw [sup_comm, call, gap_sup_of_le _ _ _ (le_shift x hs), call]

lemma call_of_le {x y : X} (h : x ≤ y) {s : ℝ} (hs : 0 ≤ s) :
    call y x s = 0 := gap_of_le (h.trans (le_shift y hs))

/-- Doubled area in one direction. -/
def callCost (x y : X) : ℝ := 2 * ∫ t in Ioi 0, call x y t

lemma callCost_nonneg (x y : X) : 0 ≤ callCost x y :=
  mul_nonneg (by norm_num) (integral_nonneg (call_nonneg _ _))

lemma callCost_ext {x y z w : X} (h : ∀ s, 0 ≤ s → call x y s = call z w s) :
    callCost x y = callCost z w :=
  congrArg (2 * ·) (setIntegral_congr_fun measurableSet_Ioi fun s hs => h s (le_of_lt hs))

lemma callCost_lower (x y : X) : callCost (x ⊓ y) y = callCost x y :=
  callCost_ext fun _ => call_lower x y

lemma callCost_upper (x y : X) : callCost x (x ⊔ y) = callCost x y :=
  callCost_ext fun _ => call_upper x y

lemma callCost_of_le {x y : X} (h : x ≤ y) : callCost y x = 0 := by
  have k : Set.EqOn (call y x) (fun _ => 0) (Ioi 0) := fun _ hs => call_of_le h (le_of_lt hs)
  rw [callCost, setIntegral_congr_fun measurableSet_Ioi k]
  simp

/-- Area finiteness. -/
def CallsIntegrable (X : Type*) [ShiftLat X] : Prop :=
  ∀ x y : X, IntegrableOn (call x y) (Ioi 0)

namespace CallsIntegrable

variable (H : CallsIntegrable X)
include H

lemma callCost_inf_sup (x y : X) :
    callCost (x ⊓ y) (x ⊔ y) = callCost x y + callCost y x := by
  unfold callCost
  rw [← mul_add, ← integral_add (H ..) (H ..)]
  exact congrArg (2 * ·) (setIntegral_congr_fun measurableSet_Ioi
    fun _ hs => call_inf_sup _ _ (le_of_lt hs))

lemma callCost_sort (x y z w : X) :
    callCost (x ⊓ y) (z ⊓ w) + callCost (x ⊔ y) (z ⊔ w) ≤ callCost x z + callCost y w := by
  unfold callCost
  rw [← mul_add, ← mul_add, ← integral_add (H ..) (H ..), ← integral_add (H ..) (H ..)]
  exact mul_le_mul_of_nonneg_left
    (integral_mono ((H ..).add (H ..)) ((H ..).add (H ..)) (call_sort _ _ _ _))
    (by norm_num)

lemma callCost_shift (x y : X) (s : ℝ) :
    callCost (shift x s) y = callCost x y - 2 * ∫ t in (0 : ℝ)..s, call x y t := by
  unfold callCost
  rw [← mul_sub]
  congr 1
  apply tendsto_nhds_unique_of_eventuallyEq
    (intervalIntegral_tendsto_integral_Ioi _ (H _ _) tendsto_id)
    ((intervalIntegral_tendsto_integral_Ioi _ (H _ _)
      (tendsto_atTop_add_const_left _ s tendsto_id)).sub_const _)
  filter_upwards with t
  simp only [call_shift_left, id_eq, intervalIntegral.integral_comp_add_left, add_zero]
  rw [eq_sub_iff_add_eq, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((call_cont ..).intervalIntegrable ..) ((call_cont ..).intervalIntegrable ..)

lemma callCost_tail (x y : X) :
    Tendsto (fun s => callCost (shift x s) y) atTop (𝓝 0) := by
  simp only [H.callCost_shift]
  unfold callCost
  simpa only [sub_self, id_eq] using
    ((intervalIntegral_tendsto_integral_Ioi _ (H x y) tendsto_id).const_mul 2).const_sub
      (2 * ∫ t in Ioi 0, call x y t)

end CallsIntegrable

lemma callCost_slide (x y : X) (s : ℝ) :
    callCost y (shift x s) = callCost (shift y (-s)) x :=
  callCost_ext fun t _ => by rw [call_shift_left, call_shift_right, sub_eq_add_neg, add_comm]

/-- Axial formula from integrating call parity. -/
lemma CallsIntegrable.callCost_sum_shift (H : CallsIntegrable X) (x y : X) (s : ℝ) :
    callCost (shift x s) y + callCost y (shift x s) =
      (callCost x y + callCost y x) + 2 * s * (len x - len y) + rate X * s ^ 2 := by
  have h : (∫ t in (0 : ℝ)..s, call x y t) -
      (∫ t in (0 : ℝ)..s, call y x (-t)) =
      ∫ t in (0 : ℝ)..s, len y - len x - rate X * t := by
    rw [← intervalIntegral.integral_sub ((call_cont ..).intervalIntegrable ..)
      ((show Continuous (fun t => call y x (-t)) from
        (call_cont ..).comp continuous_neg).intervalIntegrable ..)]
    simp only [call_sub_rev]
  rw [intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_symm 0 (-s),
    intervalIntegral.integral_sub, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul] at h
  · rw [callCost_slide, H.callCost_shift, H.callCost_shift]
    linarith
  · exact continuous_const.intervalIntegrable ..
  · exact (continuous_const.mul continuous_id).intervalIntegrable ..

variable [MetricSpace X]

namespace AreaMetric

lemma of_ennreal (H : ∀ x y : X, ENNReal.ofReal (dist x y ^ 2) =
    2 * ∫⁻ t in Ioi 0, ENNReal.ofReal (call x y t) + ENNReal.ofReal (call y x t)) :
    AreaMetric X := by
  have hm (x y : X) : Measurable (fun t => ENNReal.ofReal (call x y t)) :=
    (call_cont ..).measurable.ennreal_ofReal
  simp only [lintegral_add_left (hm ..)] at H
  have hp (x y : X) : 0 ≤ᵐ[volume.restrict (Ioi 0)] call x y :=
    .of_forall (call_nonneg _ _)
  have hi (x y : X) : IntegrableOn (call x y) (Ioi 0) :=
    ⟨(call_cont ..).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (hp ..)).mpr
      (lt_of_le_of_lt (le_self_add.trans ((le_mul_of_one_le_left' (by norm_num)).trans
        (H x y).ge)) ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, fun x y => ?_⟩
  apply (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (mul_nonneg (by norm_num)
    (add_nonneg (integral_nonneg_of_ae (hp ..)) (integral_nonneg_of_ae (hp ..))))).mp
  rw [H, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_add
      (integral_nonneg_of_ae (hp ..)) (integral_nonneg_of_ae (hp ..)),
    ofReal_integral_eq_lintegral_ofReal (hi ..) (hp ..),
    ofReal_integral_eq_lintegral_ofReal (hi ..) (hp ..)]

variable (H : AreaMetric X)
include H

lemma calls : CallsIntegrable X := H.integrable

lemma cost (x y : X) :
    dist x y ^ 2 = callCost x y + callCost y x :=
  (H.dist_sq x y).trans (mul_add ..)

lemma cost_of_le {x y : X} (h : x ≤ y) : dist x y ^ 2 = callCost x y := by
  rw [H.cost, callCost_of_le h, add_zero]

lemma sort (x y z w : X) :
    dist (x ⊓ y) (z ⊓ w) ^ 2 + dist (x ⊔ y) (z ⊔ w) ^ 2 ≤
      dist x z ^ 2 + dist y w ^ 2 := by
  simp only [H.cost]
  rw [add_add_add_comm, add_add_add_comm (callCost x z)]
  exact add_le_add (H.calls.callCost_sort ..) (H.calls.callCost_sort ..)

lemma diagonal (x y : X) : dist (x ⊓ y) (x ⊔ y) ^ 2 = dist x y ^ 2 := by
  rw [H.cost_of_le inf_le_sup, H.calls.callCost_inf_sup, H.cost]

lemma axial (x y : X) (s : ℝ) : dist (shift x s) y ^ 2 =
    dist x y ^ 2 + 2 * s * (len x - len y) + rate X * s ^ 2 := by
  rw [H.cost, H.calls.callCost_sum_shift, H.cost]

lemma dist_moved (x : X) (s : ℝ) :
    dist (shift x s) x = √(rate X) * |s| := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), H.axial, dist_self,
    mul_pow, Real.sq_sqrt rate_nonneg, sq_abs]
  ring

lemma len_bound (x y : X) : len x - len y ≤ √(rate X) * dist x y := by
  have h := pow_le_pow_left₀ dist_nonneg (dist_triangle (shift x 1) x y) 2
  rw [H.axial, H.dist_moved, abs_one, mul_one, mul_one, add_sq, Real.sq_sqrt rate_nonneg] at h
  linarith

lemma d1_bound (x y : X) : d1 x y ≤ √(rate X) * dist x y := by
  rw [d1_eq_sub, ← (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (H.diagonal x y), dist_comm]
  exact H.len_bound ..

lemma tendsto_ceiling (x y : X) :
    Tendsto (fun t => shift x t ⊓ y) atTop (𝓝 y) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (H.calls.callCost_tail x y).sqrt
  rw [Real.sqrt_zero] at h
  exact h.congr fun t => by
    rw [← callCost_lower, ← H.cost_of_le inf_le_right, Real.sqrt_sq dist_nonneg]

lemma tendsto_floor (x y : X) :
    Tendsto (fun t => y ⊔ shift x (-t)) atTop (𝓝 y) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (H.calls.callCost_tail y x).sqrt
  rw [Real.sqrt_zero] at h
  exact h.congr fun t => by
    rw [dist_comm, ← Real.sqrt_sq (dist_nonneg (x := y)), H.cost_of_le le_sup_left,
      callCost_upper, callCost_slide, neg_neg]

lemma dense : Dense {x : X | Capped x} := by
  intro x
  refine isClosed_closure.mem_of_tendsto (H.tendsto_ceiling 0 x) (.of_forall fun t => ?_)
  apply isClosed_closure.mem_of_tendsto (H.tendsto_floor 0 _)
  filter_upwards [eventually_ge_atTop (-t)] with s hs
  exact subset_closure ⟨-s, t, le_sup_right, sup_le inf_le_left
    (monotone_shift 0 (neg_le.mp hs))⟩

end AreaMetric

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter

/-- Constant-speed ray, ignoring arguments < 0. -/
def IsRay {X : Type*} [MetricSpace X] (p : ℝ → X) : Prop :=
  ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → dist (p s) (p t) = |s - t| * dist (p 0) (p 1)

def rayPair {X : Type*} [Cat X] (p : ℝ → X) (z : X) : ℝ :=
  limUnder atTop (fun (t : ℝ) => (size (p t) ^ 2 - dist (p t) z ^ 2) / (2 * t))

/-- Directions at infinity (with speed). -/
structure Tits (X : Type*) [Cat X] where
  path : ℝ → X
  isRay : IsRay path
  nonpos ⦃s⦄ : s ≤ 0 → path s = 0

instance {X : Type*} [Cat X] : CoeFun (Tits X) (fun _ => ℝ → X) := ⟨Tits.path⟩

/-- Ray motion for positive time from any starting point. -/
def flow {X : Type*} [Cat X] (D : Tits X) (x : X) (t : ℝ) : X :=
  letI : Nonempty X := ⟨x⟩
  limUnder atTop (fun s => chord x (D s) (Set.projIcc 0 1 zero_le_one (t / s)))

/-- Solar map: core metric properties (enough, e.g., for the charge limit). -/
structure IsSolar {X Y : Type*} [Cone X] [Cat Y] (R : X → Y) : Prop where
  size (x : X) : AR.size (R x) = AR.size x
  dist_le (x y : X) : dist (R x) (R y) ≤ dist x y

/-- A solar map commuting with scalar translations. -/
structure AxialSolar {X Y : Type*} [AxialCone X] [Axial Y] (R : X → Y) : Prop
    extends IsSolar R where
  shift (x : X) (t : ℝ) : R (AR.shift x t) = AR.shift (R x) t

/-- Specialization on the BT space.
For specialization on indicators see `AngleAPI`. -/
structure OrderedSolar {X Y : Type*} [BTCone X] [WBT Y] (R : X → Y) : Prop
    extends AxialSolar R where
  mono : Monotone R

def charge {X Y : Type*} [Cone X] [Cat Y] (R : X → Y) (x : X) : Y → ℝ :=
  rayPair (fun t => R (dil t x))

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open scoped unitInterval

/-- Geodesic convexity. -/
def GeoConvex {X : Type*} [Cat X] (g : X → WithTop ℝ) : Prop :=
  ∀ (x y : X) (t : I), g (chord x y t) ≤
    ↑(1 - (t : ℝ) : ℝ) * g x + ↑(t : ℝ) * g y

/-- Positive homogeneity, including value 0 at 0. -/
def ConeHomog {X : Type*} [Cone X] (g : X → WithTop ℝ) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x, g (dil t x) = ↑t * g x

/-- Submodularity. -/
def Submod {X : Type*} [Lattice X] (g : X → WithTop ℝ) : Prop :=
  ∀ x y : X, g (x ⊓ y) + g (x ⊔ y) ≤ g x + g y

/-- Cone cost. -/
structure ConeCost {X : Type*} [Cone X] (g : X → WithTop ℝ) : Prop where
  convex : GeoConvex g
  lsc : LowerSemicontinuous g
  homog : ConeHomog g

/-- Submodular cone cost with affine translation law. -/
structure BTCost {X : Type*} [BTCone X] (g : X → WithTop ℝ) : Prop extends ConeCost g where
  submod : Submod g
  shift : ∃ a : ℝ, ∀ x t, g (AR.shift x t) = g x + ↑(t * a : ℝ)

section
variable {X : Type*} [Cat X]

def objective (g : X → WithTop ℝ) (x : X) : WithTop ℝ :=
  g x + ↑(size x ^ 2 / 2 : ℝ)

/-- Harder--Narasimhan minimizer. -/
def IsHN (g : X → WithTop ℝ) (p : X) : Prop :=
  ∀ x, objective g p ≤ objective g x

/-- The minimizer (or zero if there isn't one). -/
def hn (g : X → WithTop ℝ) : X := by
  classical
  exact if h : ∃ p, IsHN g p then h.choose else 0

end

section
variable {ι : Type*} (ν : ι → ℝ)
  {X : Type*} [Cone X] {Y : ι → Type*} [∀ i, Cat (Y i)]
  (R : ∀ i, X → Y i) (h : X → WithTop ℝ)

def reward (s : Finset ι) (z : ∀ i, Y i) (f x : X) : ℝ :=
  pair x f + ∑ i ∈ s, ν i * charge (R i) x (z i)

/-- Augmented cost with generic reference f (can be zero). -/
def aug (s : Finset ι) (z : ∀ i, Y i) (f x : X) : WithTop ℝ :=
  h x + ↑(-reward ν R s z f x : ℝ)

end

/-- A height on an axial cone and its system of solar maps.
We allow places of weight zero for reuse with smaller weights.
One such package per register, including entropy registers. -/
structure GoodHeight {ι : Type*} (ν : ι → ℝ)
    {X : Type*} [AxialCone X] {Y : ι → Type*} [∀ i, Axial (Y i)]
    (R : ∀ i, X → Y i) (h : X → WithTop ℝ) : Prop where
  weights (i) : 0 ≤ ν i
  solar (i) : AxialSolar (R i)
  nonneg (x) : 0 ≤ h x
  anchor (t) : h (AR.anchor t) = 0
  homog : ConeHomog h
  lsc : LowerSemicontinuous h
  aug_convex (s z) : GeoConvex (aug ν R h s z 0)

/-- Adds submodularity and order preservation on rank registers. -/
structure Arithmetic {ι : Type*} (ν : ι → ℝ)
    {X : Type*} [BTCone X] {Y : ι → Type*} [∀ i, WBT (Y i)]
    (R : ∀ i, X → Y i) (h : X → WithTop ℝ) : Prop extends GoodHeight ν R h where
  mono (i) : Monotone (R i)
  aug_submod (s z) : Submod (aug ν R h s z 0)

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR.WT

open WithTop Filter
open scoped Topology

variable {x y : WithTop ℝ} {r a b : ℝ}

lemma exists_lower (x : WithTop ℝ) : ∃ a : ℝ, (a : WithTop ℝ) < x := by
  obtain ⟨c, hc⟩ := exists_lt x
  lift c to ℝ using hc.ne_top
  exact ⟨_, hc⟩

lemma between (h : x < y) : ∃ a : ℝ, x < a ∧ (a : WithTop ℝ) < y := by
  obtain ⟨c, hc, hy⟩ := exists_between h
  lift c to ℝ using hy.ne_top
  exact ⟨_, hc, hy⟩

lemma lower (h : ∀ a : ℝ, (a : WithTop ℝ) < x → (a : WithTop ℝ) ≤ y) : x ≤ y := by
  by_contra! bad
  obtain ⟨a, hy, hx⟩ := between bad
  exact hy.not_ge (h a hx)

lemma upper (h : ∀ a : ℝ, y < (a : WithTop ℝ) → x ≤ a) : x ≤ y := by
  by_contra! bad
  obtain ⟨a, hy, hx⟩ := between bad
  exact hx.not_ge (h a hy)

/-- Translation by a finite real. -/
lemma add_cancel (x : WithTop ℝ) (a : ℝ) : x + a + ↑(-a : ℝ) = x := by
  rw [add_assoc, ← coe_add, add_neg_cancel, coe_zero, add_zero]

lemma add_cancel' (x : WithTop ℝ) (a : ℝ) : x + ↑(-a : ℝ) + a = x := by
  rw [add_assoc, ← coe_add, neg_add_cancel, coe_zero, add_zero]

def translate (a : ℝ) : WithTop ℝ ≃o WithTop ℝ where
  toFun x := x + a
  invFun x := x + ↑(-a : ℝ)
  left_inv x := add_cancel x a
  right_inv x := add_cancel' x a
  map_rel_iff' := WithTop.add_le_add_iff_right coe_ne_top

lemma slide_le : x + a ≤ y ↔ x ≤ y + ↑(-a : ℝ) :=
  (translate a).le_symm_apply.symm

lemma le_slide : x ≤ y + a ↔ x + ↑(-a : ℝ) ≤ y :=
  (translate a).symm_apply_le.symm

lemma slide_lt : x + a < y ↔ x < y + ↑(-a : ℝ) :=
  (translate a).lt_symm_apply.symm

lemma lt_slide : x < y + a ↔ x + ↑(-a : ℝ) < y :=
  (translate a).symm_apply_lt.symm

lemma lower_add {z : WithTop ℝ} (h : ∀ a b : ℝ, (a : WithTop ℝ) < x →
    (b : WithTop ℝ) < y → ↑(a + b : ℝ) ≤ z) : x + y ≤ z := by
  have h' (a : ℝ) (ha : (a : WithTop ℝ) < x) : y + a ≤ z := slide_le.mpr (lower fun b hb =>
    slide_le.mp (by rw [add_comm, ← coe_add]; exact h a b ha hb))
  cases y with
  | top =>
    obtain ⟨a, ha⟩ := exists_lower x
    simpa using h' a ha
  | coe y =>
    exact slide_le.mpr (lower fun a ha => slide_le.mp (by rw [add_comm]; exact h' a ha))

lemma split {z : WithTop ℝ} (h : z < x + y) :
    ∃ a b : ℝ, (a : WithTop ℝ) < x ∧ (b : WithTop ℝ) < y ∧ z < ↑(a + b : ℝ) := by
  by_contra! bad
  exact h.not_ge (lower_add bad)

section
variable {α : Type*} {l : Filter α} {f g : α → WithTop ℝ}


lemma lift_tendsto (hf : Tendsto f l (𝓝 a)) :
    ∃ F : α → ℝ, Tendsto F l (𝓝 a) ∧ (fun i => (F i : WithTop ℝ)) =ᶠ[l] f :=
  ⟨_, (tendsto_untopD 0 coe_ne_top).comp hf, by
    filter_upwards [hf.eventually_lt_const (coe_lt_top _)] with i hi
    change ↑(untopD 0 (f i)) = f i
    generalize f i = z at *
    lift z to ℝ using hi.ne
    rfl⟩

lemma tendsto_add (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => f i + g i) l (𝓝 (x + y)) := by
  rcases eq_or_ne (x + y) ⊤ with h | h
  · rw [h, tendsto_nhds_top_iff]
    intro r
    obtain ⟨a, b, ha, hb, hr⟩ := split (show (r : WithTop ℝ) < x + y by rw [h]; exact coe_lt_top _)
    filter_upwards [hf.eventually_const_lt ha, hg.eventually_const_lt hb] with i hi hj
    exact hr.trans_le (add_le_add hi.le hj.le)
  lift x to ℝ using (WithTop.add_ne_top.mp h).1
  lift y to ℝ using (WithTop.add_ne_top.mp h).2
  obtain ⟨F, hF, eF⟩ := lift_tendsto hf
  obtain ⟨G, hG, eG⟩ := lift_tendsto hg
  exact (hF.add hG).wt.congr' (eF.add eG)
end

instance : ContinuousAdd (WithTop ℝ) where
  continuous_add := continuous_iff_continuousAt.mpr fun _ =>
    WT.tendsto_add continuousAt_fst continuousAt_snd

/-! ## Multiplication by scalars -/

lemma wt_mul_add (c : ℝ) (x y : WithTop ℝ) :
    ↑c * (x + y) = ↑c * x + ↑c * y := by
  rcases eq_or_ne (c : WithTop ℝ) 0 with h | h
  · simp [h]
  cases x <;> cases y
  · simp [WithTop.mul_top h]
  · simp [WithTop.mul_top h]
  · simp [WithTop.mul_top h]
  · rw [← coe_add, ← coe_mul, mul_add, coe_add, coe_mul, coe_mul]

def scaleHom (c : ℝ) : WithTop ℝ →+ WithTop ℝ where
  toFun x := ↑c * x
  map_zero' := mul_zero _
  map_add' := wt_mul_add c

lemma mul_sum {ι : Type*} (c : ℝ) (s : Finset ι) (f : ι → WithTop ℝ) :
    ↑c * ∑ i ∈ s, f i = ∑ i ∈ s, ↑c * f i :=
  map_sum (scaleHom c) f s

lemma mul_strict (h : 0 < r) : StrictMono (fun x : WithTop ℝ => ↑r * x) :=
  WithTop.mul_right_strictMono (coe_pos.mpr h) coe_ne_top

lemma mul_le (h : 0 ≤ r) (hxy : x ≤ y) : ↑r * x ≤ ↑r * y := by
  rcases h.eq_or_lt with h | h
  · simp [← h]
  · exact (mul_strict h).monotone hxy

lemma mul_nonneg (h : 0 ≤ r) (hx : 0 ≤ x) : 0 ≤ ↑r * x :=
  (mul_zero (r : WithTop ℝ)).symm.le.trans (mul_le h hx)

lemma mul_le_iff (h : 0 < r) : ↑r * x ≤ ↑r * y ↔ x ≤ y := (mul_strict h).le_iff_le

lemma inv_mul_cancel (h : r ≠ 0) (x : WithTop ℝ) : ↑(r⁻¹ : ℝ) * (↑r * x) = x := by
  rw [← mul_assoc, ← coe_mul, inv_mul_cancel₀ h, coe_one, one_mul]

lemma mul_inv_cancel (h : r ≠ 0) (x : WithTop ℝ) : ↑r * (↑(r⁻¹ : ℝ) * x) = x := by
  rw [← mul_assoc, ← coe_mul, mul_inv_cancel₀ h, coe_one, one_mul]

def scale (r : ℝ) (h : 0 < r) : WithTop ℝ ≃o WithTop ℝ where
  toFun x := ↑r * x
  invFun y := ((r⁻¹ : ℝ) : WithTop ℝ) * y
  left_inv := inv_mul_cancel h.ne'
  right_inv := mul_inv_cancel h.ne'
  map_rel_iff' := mul_le_iff h

lemma continuous_scale (h : 0 ≤ r) : Continuous (fun x : WithTop ℝ => ↑r * x) := by
  rcases h.eq_or_lt with h | h
  · simpa [← h] using (continuous_const (y := (0 : WithTop ℝ)))
  · exact (scale _ h).continuous



/-- Right scalar monotonicity on nonnegative reals. -/
lemma mul_le_right (hx : 0 ≤ x) (ha : 0 ≤ a) (h : a ≤ b) : ↑a * x ≤ ↑b * x := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  cases x with
  | top => rw [WithTop.mul_top (coe_pos.mpr (ha.trans_lt h)).ne']; exact le_top
  | coe x =>
    rw [← coe_mul, ← coe_mul, coe_le_coe]
    exact mul_le_mul_of_nonneg_right h.le (coe_nonneg.mp hx)

lemma wt_add_mul (ha : 0 ≤ a) (hb : 0 ≤ b) (x : WithTop ℝ) :
    ↑(a + b : ℝ) * x = ↑a * x + ↑b * x := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  cases x with
  | top =>
    rw [WithTop.mul_top (coe_pos.mpr (add_pos_of_pos_of_nonneg h hb)).ne',
      WithTop.mul_top (coe_pos.mpr h).ne', WithTop.top_add]
  | coe x => rw [← coe_mul, add_mul, coe_add, coe_mul, coe_mul]

lemma cast_nat_mul (n : ℕ) (x : WithTop ℝ) : ↑(n : ℝ) * x = n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, WT.wt_add_mul (by positivity) zero_le_one, ih,
      coe_one, one_mul, succ_nsmul]

end Conjectures.Bsd.SeedC03.HeckeWeil.AR.WT

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter
open scoped Topology unitInterval

variable {X : Type*} [Cat X] {f g : X → WithTop ℝ}

lemma GeoConvex.bound (hf : GeoConvex f) {x y : X} {a b : ℝ}
    (hx : f x ≤ a) (hy : f y ≤ b) (t : I) :
    f (chord x y t) ≤ ↑((1 - (t : ℝ)) * a + t * b : ℝ) := by
  rw [WithTop.coe_add, WithTop.coe_mul, WithTop.coe_mul]
  exact (hf x y t).trans (add_le_add (WT.mul_le (sub_nonneg.mpr t.property.2) hx)
    (WT.mul_le t.property.1 hy))

/-- Convexity by testing the real epigraph. -/
lemma GeoConvex.of_bound
    (h : ∀ {x y : X} {a b : ℝ}, f x ≤ a → f y ≤ b → ∀ t : I,
      f (chord x y t) ≤ ↑((1 - (t : ℝ)) * a + t * b : ℝ)) :
    GeoConvex f := by
  intro x y t
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rcases eq_or_ne t 1 with rfl | hs
  · simp
  cases hx : f x with
  | top =>
    rw [WithTop.mul_top (show (↑(1 - (t : ℝ) : ℝ) : WithTop ℝ) ≠ 0 by
      intro e
      exact hs (Subtype.ext (sub_eq_zero.mp (WithTop.coe_inj.mp e)).symm)), WithTop.top_add]
    exact le_top
  | coe a =>
    cases hy : f y with
    | top =>
      rw [WithTop.mul_top (by simpa using ht), WithTop.add_top]
      exact le_top
    | coe b =>
      rw [← WithTop.coe_mul, ← WithTop.coe_mul, ← WithTop.coe_add]
      exact h hx.le hy.le t

lemma geoConvex_coe {f : X → ℝ} : GeoConvex (fun x => ↑(f x)) ↔
    ∀ x y (t : I), f (chord x y t) ≤ (1 - (t : ℝ)) * f x + t * f y := by
  simp only [GeoConvex, ← WithTop.coe_mul, ← WithTop.coe_add, WithTop.coe_le_coe]

lemma GeoConvex.level (hf : GeoConvex f) (a : WithTop ℝ) :
    Geoconvex {x | f x ≤ a} := by
  intro x hx y hy t
  change f _ ≤ a
  cases a with
  | top => exact le_top
  | coe a =>
    exact (hf.bound hx hy t).trans (WithTop.coe_le_coe.mpr (by linarith))

lemma GeoConvex.add (hf : GeoConvex f) (hg : GeoConvex g) :
    GeoConvex (fun x => f x + g x) := by
  intro x y t
  rw [WT.wt_mul_add, WT.wt_mul_add, add_add_add_comm]
  exact add_le_add (hf ..) (hg ..)

lemma GeoConvex.mul (hf : GeoConvex f) {c : ℝ} (hc : 0 ≤ c) :
    GeoConvex (fun x => ↑c * f x) := by
  intro x y t
  apply (WT.mul_le hc (hf x y t)).trans
  rw [WT.wt_mul_add, mul_left_comm, mul_left_comm _ _ (f y)]

/-- 1-strong convexity. -/
def StrongCost (f : X → WithTop ℝ) : Prop :=
  ∀ ⦃x y : X⦄ ⦃a b : ℝ⦄, f x ≤ a → f y ≤ b → ∀ t : I,
    f (chord x y t) ≤ ↑((1 - (t : ℝ)) * a + t * b - (1 - (t : ℝ)) * t * dist x y ^ 2 / 2 : ℝ)

lemma GeoConvex.strong_add_dist (hf : GeoConvex f) (z : X) :
    StrongCost (fun x => f x + ↑(dist x z ^ 2 / 2 : ℝ)) := by
  intro x y a b hx hy t
  rw [WT.slide_le, ← WithTop.coe_add] at hx hy ⊢
  apply (hf.bound hx hy t).trans
  rw [WithTop.coe_le_coe, dist_comm x z, dist_comm y z, dist_comm _ z]
  linarith [cn x y t z]

lemma GeoConvex.strong_objective (hf : GeoConvex f) : StrongCost (objective f) :=
  hf.strong_add_dist 0

lemma lsc_objective (hf : LowerSemicontinuous f) : LowerSemicontinuous (objective f) :=
  hf.add (WithTop.continuous_coe.comp (continuous_size.pow 2 |>.div_const 2)).lowerSemicontinuous

namespace StrongCost

/-- Quadratic lower bound: apply strong convexity and let `t → 0+`. -/
lemma quad (hf : StrongCost f) {x : X} (hx : ∀ y, f x ≤ f y) (y : X) :
    f x + ↑(dist x y ^ 2 / 2 : ℝ) ≤ f y := by
  cases hb : f y with
  | top => exact le_top
  | coe b =>
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (((hx y).trans_eq hb).trans_lt
      (WithTop.coe_lt_top _)).ne
    rw [← ha, ← WithTop.coe_add, WithTop.coe_le_coe]
    have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have g : Tendsto (fun t : ℝ => a + (1 - t) * (dist x y ^ 2 / 2))
        (𝓝[>] 0) (𝓝 (a + dist x y ^ 2 / 2)) := by
      simpa using (((h.const_sub 1).mul_const (dist x y ^ 2 / 2)).const_add a)
    apply le_of_tendsto g
    filter_upwards [self_mem_nhdsWithin, h.eventually_lt_const zero_lt_one] with t ht ht'
    change 0 < t at ht
    have w := WithTop.coe_le_coe.mp ((ha.le.trans (hx _)).trans
      (hf ha.ge hb.le ⟨t, ht.le, ht'.le⟩))
    dsimp at w
    rw [← mul_le_mul_iff_right₀ ht]
    linarith

lemma unique (hf : StrongCost f) {x y : X} (hx : ∀ z, f x ≤ f z)
    (hy : f y ≤ f x) (hx' : f x ≠ ⊤) : x = y := by
  have h : (↑(dist x y ^ 2 / 2 : ℝ) : WithTop ℝ) ≤ 0 :=
    (WithTop.add_le_add_iff_left hx').mp (by rw [add_zero]; exact (hf.quad hx y).trans hy)
  have g := WithTop.coe_le_coe.mp (show _ ≤ (↑(0 : ℝ) : WithTop ℝ) from h)
  exact dist_le_zero.mp (by nlinarith)

/-- A local lower bound around a point of finite cost gives a global lower bound,
by strong convexity (test on chord from `x` to `y` with `t` on inverse distance scale). -/
lemma bounded (hf : StrongCost f) (hl : LowerSemicontinuous f) {x : X} {a : ℝ}
    (ha : f x = a) :
    ∃ c : ℝ, ∀ y, (c : WithTop ℝ) ≤ f y := by
  have h₀ : (↑(a - 1 : ℝ) : WithTop ℝ) < f x := ha.ge.trans_lt' (WithTop.coe_lt_coe.mpr
    (by linarith))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (hl x _ h₀)
  let k := r⁻¹
  have hk : 0 < k := inv_pos.mpr hr
  refine ⟨a - 2 - k ^ 2, fun y => ?_⟩
  cases hb : f y with
  | top => exact le_top
  | coe b =>
    let t := (2 + k * dist x y)⁻¹
    have hd := mul_nonneg hk.le (dist_nonneg (x := x) (y := y))
    have hp : 0 < 2 + k * dist x y := by linarith
    have ht : 0 < t := inv_pos.mpr hp
    have he : t * (2 + k * dist x y) = 1 := inv_mul_cancel₀ hp.ne'
    have ht' : t ≤ 1 / 2 := by nlinarith
    let u : I := ⟨t, ht.le, by linarith⟩
    have hm : dist (chord x y u) x < r := by
      rw [dist_chord_left, ← mul_lt_mul_iff_right₀ hk,
        show k * r = 1 from inv_mul_cancel₀ hr.ne']
      change k * (t * _) < _
      linarith
    have w := WithTop.coe_le_coe.mp ((h hm).le.trans (hf ha.le hb.le u))
    change a - 1 ≤ (1 - t) * a + t * b - (1 - t) * t * dist x y ^ 2 / 2 at w
    rw [WithTop.coe_le_coe, ← mul_le_mul_iff_right₀ ht]
    linarith [mul_le_mul_of_nonneg_right ht' (mul_nonneg ht.le (sq_nonneg (dist x y))),
      mul_nonneg ht.le (sq_nonneg (k - dist x y / 2))]

/-- Minimum attained (including for improper cost). -/
lemma exists_min (hf : StrongCost f) (hl : LowerSemicontinuous f) :
    ∃ x, ∀ y, f x ≤ f y := by
  let S := {a : ℝ | ∃ x, f x ≤ a}
  by_cases h : ∃ x, f x ≠ ⊤
  · obtain ⟨x, hx⟩ := h
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hx
    obtain ⟨c, hc⟩ := hf.bounded hl ha.symm
    have hb : BddBelow S := ⟨c, by
      rintro _ ⟨y, hy⟩
      exact WithTop.coe_le_coe.mp ((hc y).trans hy)⟩
    obtain ⟨u, _, hu, hu'⟩ := exists_seq_tendsto_sInf (S := S) ⟨a, x, ha.ge⟩ hb
    change ∀ n, ∃ x, f x ≤ ↑(u n) at hu'
    choose z hz using hu'
    have hc : CauchySeq z := by
      refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (hu.eventually_lt_const (lt_add_of_pos_right (sInf S)
          (show 0 < ε ^ 2 / 8 by positivity)))
      refine ⟨N, fun i hi j hj => ?_⟩
      have w := csInf_le hb (show _ ∈ S from ⟨_, hf (hz i) (hz j) halfTime⟩)
      rw [coe_halfTime] at w
      exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith [hN i hi, hN j hj])
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hc
    have he : f p ≤ ↑(sInf S) := hl.isClosed_epigraph.mem_of_tendsto
      (hp.prodMk_nhds hu.wt) (.of_forall hz)
    exact ⟨p, fun y => WT.upper fun b hy =>
      he.trans (WithTop.coe_le_coe.mpr (csInf_le hb ⟨y, hy.le⟩))⟩
  · push Not at h
    exact ⟨0, fun y => by rw [h y]; exact le_top⟩

end StrongCost

lemma GeoConvex.hn (hf : GeoConvex f) (hl : LowerSemicontinuous f) :
    IsHN f (hn f) := by
  have h : ∃ x, IsHN f x := hf.strong_objective.exists_min (lsc_objective hl)
  rw [AR.hn, dite_eq_left h]
  exact h.choose_spec

lemma IsHN.quad {p : X} (hp : IsHN f p) (hf : GeoConvex f) (x : X) :
    objective f p + ↑(dist p x ^ 2 / 2 : ℝ) ≤ objective f x :=
  hf.strong_objective.quad hp x

lemma IsHN.support_rel {p : X} (hp : IsHN f p) (hf : GeoConvex f) (x : X) :
    f p + ↑(size p ^ 2 - pair p x : ℝ) ≤ f x := by
  have h := hp.quad hf x
  rw [objective, objective, WT.le_slide, add_assoc, add_assoc, ← WithTop.coe_add,
    ← WithTop.coe_add, dist_sq_eq] at h
  convert h using 1
  congr 2
  ring

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT Filter
open scoped unitInterval Topology

lemma halfTime_induction (p : I → Prop) (closed : IsClosed {t | p t})
    (zero : p 0) (one : p 1)
    (half : ∀ a b, p a → p b → p (Set.Icc.convexComb a b halfTime))
    (t : I) : p t := by
  obtain ⟨a, ⟨pa, ha⟩, left⟩ :=
    (closed.inter (isClosed_Iic (a := t))).isCompact.exists_isGreatest
      ⟨0, zero, t.property.1⟩
  obtain ⟨b, ⟨pb, hb⟩, right⟩ :=
    (closed.inter (isClosed_Ici (a := t))).isCompact.exists_isLeast
      ⟨1, one, t.property.2⟩
  change a ≤ t at ha
  change t ≤ b at hb
  rcases ha.eq_or_lt with rfl | ha
  · exact pa
  have e : (a : ℝ) < b := ha.trans_le hb
  let m := Set.Icc.convexComb a b halfTime
  have em : (m : ℝ) = (1 - 1 / 2) * a + 1 / 2 * b := rfl
  rcases le_total m t with h | h
  · have : (m : ℝ) ≤ a := left (a := m) ⟨half a b pa pb, h⟩
    linarith
  · have : (b : ℝ) ≤ m := right (a := m) ⟨half a b pa pb, h⟩
    linarith

lemma GeoConvex.of_half {X : Type*} [Cat X] {f : X → WithTop ℝ}
    (lsc : LowerSemicontinuous f)
    (half : ∀ x y, let m := halfChord x y; f m + f m ≤ f x + f y) :
    GeoConvex f := by
  apply of_bound
  intro x y a b hx hy
  apply halfTime_induction
  · exact lsc.isClosed_epigraph.preimage
      (show Continuous (fun t : I => (chord x y t,
        (((1 - (t : ℝ)) * a + t * b : ℝ) : WithTop ℝ))) from
        Continuous.prodMk (continuous_chord continuous_const continuous_const continuous_id) (WithTop.continuous_coe.comp (by fun_prop)))
  · simpa using hx
  · simpa using hy
  · intro s t hs ht
    rw [chord_convexComb]
    apply (WT.mul_le_iff (show 0 < (1 + 1 : ℝ) by norm_num)).mp
    rw [WT.wt_add_mul zero_le_one zero_le_one, WithTop.coe_one, one_mul]
    refine ((half ..).trans (add_le_add hs ht)).trans ?_
    rw [← WithTop.coe_add, ← WithTop.coe_mul, WithTop.coe_le_coe,
      show (Set.Icc.convexComb s t halfTime : ℝ) = (1 - 1 / 2) * s + 1 / 2 * t from rfl]
    exact le_of_eq (by ring)

namespace Fold
section
variable {X : Type*} [ShiftLat X]

/-- One fold: shift by opposite amounts, sort. -/
def step (r : ℝ) (p : X × X) :=
  let u := shift p.1 r
  let v := shift p.2 (-r)
  (u ⊓ v, u ⊔ v)

/-- A finite schedule of folds, last fold first. -/
def run : List ℝ → X × X → X × X
  | [], p => p
  | r :: l, p => step r (run l p)

private def Width (p : X × X) (R : ℝ) : Prop :=
  p.1 ≤ p.2 ∧ p.2 ≤ shift p.1 R

private lemma halve {p : X × X} {R : ℝ} (hR : 0 ≤ R) (h : Width p R) :
    Width (step (R / 4) p) (R / 2) := by
  dsimp only [Width, step]
  refine ⟨inf_le_left.trans le_sup_left, ?_⟩
  rw [shift_inf]
  refine sup_le (le_inf (le_shift _ (by positivity)) ?_) (le_inf ?_ (le_shift _ (by positivity)))
  · rw [shift_shift]; exact shift_le_shift h.1 (by linarith)
  · refine (shift_le_shift h.2 le_rfl).trans ?_
    rw [shift_shift, shift_shift]
    exact shift_le_shift le_rfl (by linarith)

/-- On any metric space compatible in a weak sense (`bound`), we can bring the
pair together by folding. Also used for establishing curvature in `AreaCat`. -/
lemma thin [MetricSpace X] {x y : X} (hx : Capped x) (hy : Capped y)
    (bound : ∀ a b : X, ∀ r : ℝ, 0 ≤ r → a ≤ b → b ≤ shift a r →
      dist a b ≤ √(rate X) * r) :
    ∃ l : ℕ → List ℝ, Tendsto
      (fun n => dist (run (l n) (x, y)).1 (run (l n) (x, y)).2) atTop (𝓝 0) := by
  obtain ⟨a, ha, hx, hy⟩ := hx.common hy
  let R := a - (-a)
  have hR : 0 ≤ R := sub_nonneg.mpr (by linarith)
  have recu (n : ℕ) : ∃ l, Width (run l (x, y)) (R / 2 ^ n) := by
    induction n with
    | zero =>
      refine ⟨[0], ?_⟩
      simp only [run, step, shift_zero, neg_zero, pow_zero, div_one, Width]
      exact ⟨inf_le_sup, (hx.sup hy).le_shift (hx.inf hy)⟩
    | succ n ih =>
      obtain ⟨l, h⟩ := ih
      rw [pow_succ, ← div_div]
      exact ⟨_ :: l, halve (by positivity) h⟩
  choose l h using recu
  have t : Tendsto (fun n : ℕ => R / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have g := t.const_mul (√(rate X))
  rw [mul_zero] at g
  exact ⟨l, squeeze_zero (fun _ => dist_nonneg)
    (fun n => bound _ _ _ (by positivity) (h n).1 (h n).2) g⟩

end

variable {X : Type*} [WBT X]

lemma stable (l) (p q : X × X) :
    dist (run l p).1 (run l q).1 ^ 2 + dist (run l p).2 (run l q).2 ^ 2 ≤
    dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2 := by
  induction l with
  | nil => exact le_rfl
  | cons _ _ ih => exact (dist_sq_sort ..).trans (by simpa using ih)

lemma mid (l) (p : X × X) :
    halfChord (run l p).1 (run l p).2 = halfChord p.1 p.2 := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    dsimp only [run, step]
    rw [halfChord_sort, halfChord_eq, chord_shift, coe_halfTime,
      show (1 - 1 / 2) * r + 1 / 2 * (-r) = 0 by ring, shift_zero]
    exact ih

/-- Balanced pair of midpoints is accessible to arbitrary accuracy. -/
lemma limit {x y : X} (hx : Tight x) (hy : Tight y) :
    (halfChord x y, halfChord x y) ∈ closure (Set.range (fun l => run l (x, y))) := by
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  obtain ⟨u, hu, dx⟩ := Metric.mem_closure_iff.mp hx (ε / 4) (by positivity)
  obtain ⟨v, hv, dy⟩ := Metric.mem_closure_iff.mp hy (ε / 4) (by positivity)
  obtain ⟨l₀, tl⟩ := thin hu hv (fun a b r hr h k =>
    (dist_mono_left h k).trans_eq (by rw [dist_comm, dist_to_shift, abs_of_nonneg hr]))
  obtain ⟨n, dl⟩ := (tl.eventually_lt_const he).exists
  let l := l₀ n
  change dist (run l (u, v)).1 (run l (u, v)).2 < ε at dl
  let p := run l (x, y)
  let q := run l (u, v)
  have e : dist p.1 q.1 + dist p.2 q.2 < ε := by
    apply lt_of_pow_lt_pow_left₀ 2 he.le
    have h : dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2 < (ε / 4) ^ 2 + (ε / 4) ^ 2 :=
      (stable ..).trans_lt (add_lt_add (by gcongr) (by gcongr))
    linarith only [h, sq_nonneg ε, sq_nonneg (dist p.1 q.1 - dist p.2 q.2)]
  have d := dist_triangle4 p.1 q.1 q.2 p.2
  rw [dist_comm q.2 p.2] at d
  refine ⟨p, ⟨l, rfl⟩, ?_⟩
  rw [show halfChord x y = halfChord p.1 p.2 from (mid l (x, y)).symm, Prod.dist_eq]
  simp only [dist_halfChord_left, dist_halfChord_right, max_self]
  linarith only [e, d, (show dist q.1 q.2 < ε from dl)]

lemma cost {f : X → WithTop ℝ} (sub : Submod f)
    (move : ∀ x y r, f (shift x r) + f (shift y (-r)) = f x + f y)
    (l) (p : X × X) :
    f (run l p).1 + f (run l p).2 ≤ f p.1 + f p.2 := by
  induction l with
  | nil => exact le_rfl
  | cons _ _ ih => exact (sub ..).trans ((move ..).trans_le ih)

end Fold

/-- On a tight lattice, submodularity implies convexity, assuming
l.s.c. and shift compatibility. -/
theorem Submod.geoConvex {X : Type*} [BT X] {f : X → WithTop ℝ}
    (sub : Submod f) (lsc : LowerSemicontinuous f)
    (move : ∀ x y r, f (shift x r) + f (shift y (-r)) = f x + f y) :
    GeoConvex f := by
  have h : LowerSemicontinuous (fun p : X × X => f p.1 + f p.2) :=
    (lsc.comp continuous_fst).add (lsc.comp continuous_snd)
  apply GeoConvex.of_half lsc
  intro x y
  refine closure_minimal ?_ (h.isClosed_preimage (f x + f y))
    (Fold.limit (bt_tight x) (bt_tight y))
  rintro _ ⟨l, rfl⟩
  exact Fold.cost sub move l (x, y)

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT
open scoped Topology unitInterval

namespace CN

variable {X : Type*} [MetricSpace X]

/-- Right side of the CN inequality for weight `t` (as a function of test point `z`). -/
def penalty (x y : X) (t : I) (z : X) :=
  (1 - (t : ℝ)) * dist z x ^ 2 + t * dist z y ^ 2 - (1 - (t : ℝ)) * t * dist x y ^ 2

/-- Solution of the CN inequality. -/
def Sol (x y : X) (t : I) (a : X) : Prop := ∀ z, dist z a ^ 2 ≤ penalty x y t z
def Has (x y : X) (t : I) : Prop := ∃ a, Sol x y t a

/-- Upper bound on squared distance between solutions of two CN problems. -/
def mixed (x y : X) (t : I) (u v : X) (s : I) :=
  (1 - (s : ℝ)) * penalty x y t u + s * penalty x y t v - (1 - (s : ℝ)) * s * dist u v ^ 2

lemma mixed_self (x y : X) (t : I) : mixed x y t x y t = 0 := by
  unfold mixed penalty
  rw [dist_self, dist_self, dist_comm y]; ring

lemma mixed_sym (x y : X) (t : I) (u v : X) (s : I) :
    mixed x y t u v s = mixed u v s x y t := by
  unfold mixed penalty
  rw [dist_comm u x, dist_comm u y, dist_comm v x, dist_comm v y]
  ring

lemma mixed_mono {x y x' y' : X} {t t' : I}
    (h : penalty x y t ≤ penalty x' y' t') (u v : X) (s : I) :
    mixed x y t u v s ≤ mixed x' y' t' u v s :=
  sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr s.2.2))
    (mul_le_mul_of_nonneg_left (h _) s.2.1)) le_rfl

lemma mixed_half (x y u v : X) :
    dist x u ≤ √(4 * mixed x y halfTime u v halfTime + dist x y ^ 2 + dist u v ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  simp only [mixed, penalty, coe_halfTime, dist_comm x u]
  linarith [sq_nonneg (dist u y), sq_nonneg (dist v x), sq_nonneg (dist v y)]

lemma cn_penalty {ι : Type*} {l : Filter ι} {x y z : ι → X}
    {t : ι → I} {u v w : X} {s : I}
    (hx : Tendsto x l (𝓝 u)) (hy : Tendsto y l (𝓝 v)) (ht : Tendsto t l (𝓝 s))
    (hz : Tendsto z l (𝓝 w)) :
    Tendsto (fun i => penalty (x i) (y i) (t i) (z i)) l (𝓝 (penalty u v s w)) := by
  have h := (continuous_subtype_val.tendsto _).comp ht
  exact (((h.const_sub 1).mul ((hz.dist hx).pow 2)).add
    (h.mul ((hz.dist hy).pow 2))).sub (((h.const_sub 1).mul h).mul ((hx.dist hy).pow 2))

lemma penalty_diag (x z : X) : penalty x x halfTime z = dist z x ^ 2 := by
  rw [penalty, dist_self]; ring

variable {x y : X} {t : I}

/-- Produce a solution in the limit from approximate solutions of approximating
problems. Indeed `mixed` on the approximate solutions (pairs with distance tending
to zero) has asymptotic upper bound zero by comparison with `mixed` for the
approximating problems. Thus Cauchy. -/
lemma approx [CompleteSpace X] {u v p q : ℕ → X} {s : ℕ → I}
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) (hs : Tendsto s atTop (𝓝 t))
    (he : Tendsto (fun n => dist (p n) (q n)) atTop (𝓝 0))
    (h : ∀ n, penalty (p n) (q n) halfTime ≤ penalty (u n) (v n) (s n)) :
    Has x y t := by
  have hp : CauchySeq p := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    let l := (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)
    have i : Tendsto Prod.fst l atTop := tendsto_fst
    have j : Tendsto Prod.snd l atTop := tendsto_snd
    have r := (continuous_subtype_val.tendsto _).comp (hs.comp j)
    have g : Tendsto (fun n : ℕ × ℕ => mixed (u n.1) (v n.1) (s n.1)
        (u n.2) (v n.2) (s n.2)) l (𝓝 (mixed x y t x y t)) :=
      (((r.const_sub 1).mul (cn_penalty (hu.comp i) (hv.comp i) (hs.comp i) (hu.comp j))).add
        (r.mul (cn_penalty (hu.comp i) (hv.comp i) (hs.comp i) (hv.comp j)))).sub
        (((r.const_sub 1).mul r).mul (((hu.dist hv).comp j).pow 2))
    have k := (((g.const_mul 4).add ((he.comp i).pow 2)).add ((he.comp j).pow 2)).sqrt
    rw [mixed_self, mul_zero, zero_pow (by decide), zero_add, zero_add, Real.sqrt_zero] at k
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) k
    apply (mixed_half _ (q n.1) _ (q n.2)).trans
    apply Real.sqrt_le_sqrt (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left _ (by norm_num)) le_rfl) le_rfl)
    apply (mixed_mono (h n.1) ..).trans
    rw [mixed_sym, mixed_sym (u _)]
    exact mixed_mono (h n.2) ..
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hp
  refine ⟨a, fun z => ?_⟩
  rw [← penalty_diag]
  exact le_of_tendsto_of_tendsto'
    (cn_penalty ha (ha.congr_dist he) tendsto_const_nhds tendsto_const_nhds)
    (cn_penalty hu hv hs tendsto_const_nhds) fun n => h n z

lemma stable [CompleteSpace X] {ι : Type*} [TopologicalSpace ι]
    [FirstCountableTopology ι] {u v : ι → X} {s : ι → I}
    (hu : Continuous u) (hv : Continuous v) (hs : Continuous s) :
    IsClosed {i | Has (u i) (v i) (s i)} := by
  rw [isClosed_iff_frequently]
  intro i hi
  obtain ⟨f, hf, h⟩ := exists_seq_forall_of_frequently hi
  choose p hp using (show ∀ n, Has (u (f n)) (v (f n)) (s (f n)) from h)
  exact approx (p := p) (q := p) ((hu.tendsto _).comp hf) ((hv.tendsto _).comp hf)
    ((hs.tendsto _).comp hf) (by simp) fun n z => (penalty_diag ..).le.trans (hp n z)

lemma Sol.left {a : X} (ha : Sol x y t a) :
    dist x a = t * dist x y := by
  have h : dist x a ≤ t * dist x y := le_of_sq_le_sq (by
    apply (ha x).trans_eq; rw [penalty, dist_self]; ring)
    (mul_nonneg t.2.1 dist_nonneg)
  have k : dist y a ≤ (1 - (t : ℝ)) * dist x y := le_of_sq_le_sq (by
    apply (ha y).trans_eq; rw [penalty, dist_self, dist_comm]; ring)
    (mul_nonneg (sub_nonneg.mpr t.2.2) dist_nonneg)
  linarith [dist_triangle_right x y a]

/-- Midpoint solutions suffice: use stability and midpoint induction. -/
lemma of_mid [CompleteSpace X] (m : ∀ x y : X, Has x y halfTime) : Space X := by
  refine ⟨fun x y t => show Has x y t from halfTime_induction _ (stable
    continuous_const continuous_const continuous_id) ⟨x, fun _ => by simp [penalty]⟩
    ⟨y, fun _ => by simp [penalty]⟩ ?_ t⟩
  rintro s u ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨c, hc⟩ := m a b
  have h : (dist x a - dist x b) ^ 2 ≤ dist a b ^ 2 := by
    rw [← sq_abs]
    gcongr
    rw [dist_comm x a, dist_comm x b]
    exact abs_dist_sub_le ..
  rw [ha.left, hb.left] at h
  refine ⟨c, fun z => (hc z).trans ?_⟩
  have i := ha z
  have j := hb z
  simp only [penalty, Set.Icc.coe_convexComb, coe_halfTime, id_eq] at h i j ⊢
  linarith

end CN

namespace AreaMetric
open CN

variable {X : Type*} [ShiftLat X] [MetricSpace X]
    (H : AreaMetric X)

include H

lemma penalty_sort (x y : X) :
    penalty (x ⊓ y) (x ⊔ y) halfTime ≤ penalty x y halfTime := by
  intro z
  have h := H.sort z z x y
  rw [inf_idem, sup_idem] at h
  rw [penalty, penalty, coe_halfTime, H.diagonal]
  linarith

lemma penalty_shift (x y : X) (s : ℝ) :
    penalty (shift x s) (shift y (-s)) halfTime = penalty x y halfTime := by
  funext z
  rw [penalty, penalty, dist_comm z, dist_comm z (shift ..), dist_comm z x, dist_comm z y,
    H.axial, H.axial, H.axial, dist_comm x (shift ..), H.axial, len_shift, dist_comm y x,
    coe_halfTime]
  ring

lemma penalty_run (l) (p : X × X) :
    penalty (Fold.run l p).1 (Fold.run l p).2 halfTime ≤ penalty p.1 p.2 halfTime := by
  induction l with
  | nil => exact le_rfl
  | cons r _ ih => exact (H.penalty_sort _ _).trans ((H.penalty_shift _ _ r).trans_le ih)

lemma dist_chain_le {x y z : X} (h : x ≤ y) (g : y ≤ z) :
    dist x y ≤ dist x z := by
  have w := H.sort x y z y
  rw [inf_eq_left.mpr h, inf_eq_right.mpr g, dist_self] at w
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg]
  linarith [sq_nonneg (dist (x ⊔ y) (z ⊔ y))]

variable [CompleteSpace X]

private lemma bounded_mid {x y : X} (hx : Capped x) (hy : Capped y) :
    Has x y halfTime := by
  obtain ⟨l, e⟩ := Fold.thin hx hy (fun _ _ _ hr h k =>
    (H.dist_chain_le h k).trans_eq (by rw [dist_comm, H.dist_moved, abs_of_nonneg hr]))
  exact approx (p := fun n => (Fold.run (l n) (x, y)).1) (q := fun n => (Fold.run (l n) (x, y)).2)
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds e
    (fun n => H.penalty_run (l n) (x, y))

lemma comparison : Space X := by
  apply of_mid
  intro x y
  apply closure_minimal (t := {p : X × X | Has p.1 p.2 halfTime}) _
    (stable continuous_fst continuous_snd continuous_const) (H.dense.prod H.dense (x, y))
  exact fun _ h => H.bounded_mid h.1 h.2

/-- Complete area metric gives BT. -/
abbrev bt : BT X where
  toShiftLat := inferInstance
  comparison := H.comparison
  complete := inferInstance
  dist_sq_shift := H.axial
  dist_sq_sort := H.sort
  tight := H.dense

end AreaMetric

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- Closed distributive patch. -/
structure Panel {L : Type*} [RankLat L] (D : Set L) : Prop extends Patch D where
  closed : IsClosed D

lemma Patch.panel_closure {L : Type*} [RankLat L] {D : Set L}
    (h : Patch D) : Panel (closure D) where
  bot_mem := subset_closure h.bot_mem
  top_mem := subset_closure h.top_mem
  inf_mem {x y} hx hy := by
    have q : (x, y) ∈ closure (D ×ˢ D) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
    exact Set.MapsTo.closure (f := fun p : L × L => p.1 ⊓ p.2) (s := D ×ˢ D) (t := D) (fun _ p => h.inf_mem p.1 p.2)
      (continuous_fst.inf continuous_snd) q
  sup_mem {x y} hx hy := by
    have q : (x, y) ∈ closure (D ×ˢ D) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
    exact Set.MapsTo.closure (f := fun p : L × L => p.1 ⊔ p.2) (s := D ×ˢ D) (t := D) (fun _ p => h.sup_mem p.1 p.2)
      (continuous_fst.sup continuous_snd) q
  distrib {x y z} hx hy hz := by
    have q : (x, y, z) ∈ closure (D ×ˢ D ×ˢ D) := by
      rw [closure_prod_eq, closure_prod_eq]; exact ⟨hx, hy, hz⟩
    have hc : IsClosed {p : L × L × L | p.1 ⊓ (p.2.1 ⊔ p.2.2) =
        p.1 ⊓ p.2.1 ⊔ p.1 ⊓ p.2.2} := isClosed_eq (by fun_prop) (by fun_prop)
    exact closure_minimal (s := D ×ˢ D ×ˢ D) (fun _ p => h.distrib p.1 p.2.1 p.2.2) hc q
  closed := isClosed_closure

variable {X : Type*} [Flags X] [CutTheory X]

lemma MaxFlat.panel {S : Set X} (h : MaxFlat S) : Panel {U | ind U ∈ S} :=
  ⟨h.patch, h.closed.preimage continuous_ind⟩

lemma closed_supported {D : Set (Obj X)} (hd : IsClosed D) : IsClosed (supported D) := by
  apply isClosed_of_closure_subset
  intro x hx t
  have hf : ∃ᶠ u in 𝓝[≤] t, ContinuousAt (cut x) u := by
    intro k
    obtain ⟨l, hl, hs⟩ := mem_nhdsLE_iff_exists_Ioc_subset.mp k
    have e := ((countable_cut x).mono hs).measure_zero volume
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero, sub_nonpos] at e
    exact (not_le.mpr hl) e
  refine hd.mem_of_frequently_of_tendsto (hf.mono fun u hu => ?_) ((isFil_cut x).left t)
  exact hd.mem_of_frequently_of_tendsto
    ((mem_closure_iff_frequently.mp hx).mono fun y hy => hy u)
    ((continuousAt_cut hu).tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds))

namespace Panel
variable {D : Set (Obj X)} (d : Panel D) {x y : X}
include d
-- Uniform API under the cut calculus even though not every lemma needs it.

lemma ind_supported {U} (h : U ∈ D) : ind U ∈ supported D := by
  intro t
  rw [cut_ind]
  split_ifs
  · exact d.top_mem
  · exact h
  · exact d.bot_mem

lemma ind_mem_iff {U} : ind U ∈ supported D ↔ U ∈ D :=
  ⟨fun h => by simpa [cut_ind, not_le_of_gt (show (0 : ℝ) < 1 from zero_lt_one)] using h 1,
    d.ind_supported⟩

lemma zero_supported : (0 : X) ∈ supported D := by
  rw [← ind_bot]
  exact d.ind_supported d.bot_mem

lemma shift_supported (hx : x ∈ supported D) (s) : shift x s ∈ supported D :=
  fun _ => by rw [cut_shift]; exact hx _

lemma dil_supported (hx : x ∈ supported D) (s) : dil s x ∈ supported D := by
  rcases le_or_gt s 0 with h | h
  · rw [dil_nonpos h]; exact d.zero_supported
  exact fun _ => by rw [cut_dil h]; exact hx _

lemma inf_supported (hx : x ∈ supported D) (hy : y ∈ supported D) :
    x ⊓ y ∈ supported D :=
  fun _ => by rw [cut_inf]; exact d.inf_mem (hx _) (hy _)

lemma sup_supported (hx : x ∈ supported D) (hy : y ∈ supported D) :
    x ⊔ y ∈ supported D :=
  fun _ => by rw [cut_sup]; exact d.sup_mem (hx _) (hy _)

lemma cadd_supported (hx : x ∈ supported D) (hy : y ∈ supported D) :
    cadd x y ∈ supported D := by
  refine d.dil_supported (x := halfChord x y) ?_ 2
  have c := closed_supported d.closed
  refine (closure_minimal ?_ (c.prod c) (Fold.limit (bt_tight x) (bt_tight y))).1
  rintro _ ⟨l, rfl⟩
  induction l with
  | nil => exact ⟨hx, hy⟩
  | cons r l ih =>
    have p := d.shift_supported ih.1 r
    have q := d.shift_supported ih.2 (-r)
    exact ⟨d.inf_supported p q, d.sup_supported p q⟩

end Conjectures.Bsd.SeedC03.HeckeWeil.AR.Panel

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Stone

/-- Filters in L; allowing improper. -/
def World (L : Type*) [RankLat L] :=
  {f : L → Bool // f ⊤ = true ∧ ∀ x y, f (x ⊓ y) = (f x && f y)}

variable {L : Type*} [RankLat L]

instance : TopologicalSpace (World L) := inferInstanceAs (TopologicalSpace (Subtype _))

instance : CompactSpace (World L) := by
  change CompactSpace ({f : L → Bool | f ⊤ = true ∧ ∀ x y, f (x ⊓ y) = (f x && f y)} : Set (L → Bool))
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  change IsClosed ({f : L → Bool | f ⊤ = true} ∩ {f : L → Bool | ∀ x y, f (x ⊓ y) = (f x && f y)})
  apply IsClosed.inter (isClosed_eq (continuous_apply _) continuous_const)
  simp only [ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq (continuous_apply _) ?_
  exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 && p.2)).comp
    (((continuous_apply x) : Continuous (fun f : L → Bool => f x)).prodMk (continuous_apply y))

instance : T2Space (World L) := inferInstanceAs (T2Space (Subtype _))

instance : MeasurableSpace (World L) := borel _
instance : BorelSpace (World L) := ⟨rfl⟩

def holds (x : L) : Set (World L) := {f | f.1 x = true}

lemma clopen (x : L) : IsClopen (holds x) :=
  (isClopen_discrete (s := {true})).preimage
    ((continuous_apply x).comp continuous_subtype_val)

lemma meas (x : L) : MeasurableSet (holds x) := (clopen x).1.measurableSet

lemma holds_top : holds (⊤ : L) = univ :=
  eq_univ_of_forall fun f => f.2.1

lemma holds_inf (x y : L) : holds (x ⊓ y) = holds x ∩ holds y := by
  ext f
  simp [holds, f.2.2]

lemma mono_holds : Monotone (holds (L := L)) := fun x y h =>
  calc
    holds x = holds x ∩ holds y := by rw [← holds_inf, inf_eq_left.mpr h]
    _ ⊆ holds y := inter_subset_right

variable {D : Set L}

lemma split (d : Patch D) {a b x : L} (ha : a ∈ D) (hb : b ∈ D) (hx : x ∈ D) :
    gap (a ⊓ x) b + gap a (b ⊔ x) = gap a b := by
  rw [gap_eq, gap_eq, gap_eq, d.distrib ha hb hx]
  have e := len_val (a ⊓ b) (a ⊓ x)
  rw [inf_comm (a ⊓ b), ← inf_assoc, inf_eq_left.mpr inf_le_left] at e
  linarith

/-- On any list of coordinates we can realize their masses. Recursively
branch in each cell (a required true, b required false). -/
lemma finite_law (d : Patch D) (s : Finset D) {a b : L} (ha : a ∈ D) (hb : b ∈ D) :
    ∃ μ : FiniteMeasure (World L), ∀ u : D, (u ∈ s ∨ a ≤ u.val ∨ u.val ≤ b) →
      μ.toMeasure.real (holds u.val) = gap (u.val ⊓ a) b := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    let f : World L := ⟨fun x => decide (a ≤ x), by simp, by simp⟩
    refine ⟨⟨ENNReal.ofReal (gap a b) • Measure.dirac f, ⟨by simp⟩⟩, fun u hu => ?_⟩
    change (ENNReal.ofReal (gap a b) • Measure.dirac f).real _ = _
    by_cases h : a ≤ u.val
    · have k : f ∈ holds u.val := decide_eq_true h
      simp [Measure.real, k, gap_nonneg, inf_eq_right.mpr h]
    · have k : f ∉ holds u.val := fun q => h (of_decide_eq_true q)
      have g : u.val ≤ b := by simpa [h] using hu
      simp [Measure.real, k, gap_of_le (inf_le_left.trans g)]
  | @insert x s _ ih =>
    obtain ⟨μ, hμ⟩ := ih (d.inf_mem ha x.property) hb
    obtain ⟨ν, hν⟩ := ih ha (d.sup_mem hb x.property)
    refine ⟨μ + ν, fun u hu => ?_⟩
    rw [Finset.mem_insert] at hu
    change (μ.toMeasure + ν.toMeasure).real _ = _
    rw [measureReal_add_apply, hμ, hν, ← inf_assoc,
      split d (d.inf_mem u.property ha) hb x.property]
    · rcases hu with ((rfl | h) | h | h)
      · exact .inr (.inr le_sup_right)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (h.trans le_sup_left))
    · rcases hu with ((rfl | h) | h | h)
      · exact .inr (.inl inf_le_right)
      · exact .inl h
      · exact .inr (.inl (inf_le_left.trans h))
      · exact .inr (.inr h)

lemma continuous_mass (x : L) :
    Continuous (fun μ : FiniteMeasure (World L) => μ.toMeasure.real (holds x)) := by
  let f : C(World L, ℝ) := ⟨(holds x).indicator (fun _ => 1),
    (clopen x).continuous_indicator continuous_const⟩
  apply (FiniteMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact f)).congr
  intro μ
  change (∫ w, (holds x).indicator (fun _ => (1 : ℝ)) w ∂μ.toMeasure) = _
  simp [integral_indicator (meas x)]

/-- Stone model for any patch, via compactness. -/
lemma law (d : Patch D) :
    ∃ μ : FiniteMeasure (World L), ∀ x ∈ D, μ.toMeasure.real (holds x) = len x := by
  have kc := isCompact_setOfPred_finiteMeasure_eq_of_compactSpace (World L)
    ⟨total L, total_nonneg L⟩
  refine (kc.inter_iInter_nonempty
    (fun x : D => {μ | μ.toMeasure.real (holds x.1) = len x.1})
    (fun x => isClosed_eq (continuous_mass x.val) continuous_const) ?_).elim
    fun μ hm => ⟨μ, fun x hx => mem_iInter.mp hm.2 ⟨x, hx⟩⟩
  intro s
  obtain ⟨μ, h⟩ := finite_law d s d.top_mem d.bot_mem
  simp only [inf_top_eq, gap_eq, inf_bot_eq, len_bot, sub_zero] at h
  refine ⟨μ, ?_, mem_iInter₂.mpr fun x hx => h x (.inl hx)⟩
  apply Subtype.ext
  change μ.toMeasure.real univ = total L
  rw [← holds_top]
  exact h ⟨_, d.top_mem⟩ (.inr (.inl le_rfl))

/-- A representing measure on the compactum (at scale c). -/
structure Model (D : Set L) (μ : Measure (World L)) (c : ℝ) : Prop extends Patch D where
  nonneg : 0 ≤ c
  finite : IsFiniteMeasure μ
  seen {x} : x ∈ D → μ.real (holds x) = c * len x

lemma model (d : Patch D) {c : ℝ} (hc : 0 ≤ c) : ∃ μ, Model D μ c := by
  obtain ⟨μ, h⟩ := law d
  exact ⟨c.toNNReal • μ.toMeasure, d, hc, by infer_instance,
    fun hx => by simp [measureReal_nnreal_smul_apply, h _ hx, hc]⟩

variable {μ : Measure (World L)} {c : ℝ} (h : Model D μ c)
include h

lemma Model.ae_bot : ∀ᵐ w ∂μ, w ∉ holds ⊥ := by
  have := h.finite
  have g := h.seen h.bot_mem
  simp [ae_iff] at g ⊢
  simpa using congrArg ENNReal.ofReal g

lemma Model.ae_sup {x y : L} (hx : x ∈ D) (hy : y ∈ D) :
    holds (x ⊔ y) =ᵐ[μ] (holds x ∪ holds y : Set _) := by
  have := h.finite
  exact (ae_eq_of_subset_of_measure_ge
    (union_subset (mono_holds le_sup_left) (mono_holds le_sup_right))
    (by
      rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := μ) (s := _ ∪ _)]
      apply ENNReal.ofReal_le_ofReal
      have k := measureReal_union_add_inter (μ := μ) (s := holds x) (meas y)
      rw [← holds_inf, h.seen (h.inf_mem hx hy), h.seen hx, h.seen hy] at k
      rw [← mul_add, ← len_val] at k
      rw [h.seen (h.sup_mem hx hy)]
      linarith)
    ((meas x).union (meas y)).nullMeasurableSet (measure_ne_top μ _)).symm

end Conjectures.Bsd.SeedC03.HeckeWeil.AR.Stone

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

variable {X : Type*} [Flags X]

/-- Representation of a closed patch with compatible levels on the supported flags. -/
structure Tiles (D : Set (Obj X)) (μ : Measure (X → ℝ)) (c : ℝ) : Prop extends Panel D where
  finite : IsFiniteMeasure μ
  nonneg : 0 ≤ c
  mass {U} : U ∈ D → μ.real (seen U) = c * len U
  seen_cut {x} : x ∈ supported D → ∀ t, seen (cut x t) =ᵐ[μ] {ω | t ≤ ω x}
  seen_bot : seen (⊥ : Obj X) =ᵐ[μ] (∅ : Set _)
  seen_top : seen (⊤ : Obj X) =ᵐ[μ] univ
  seen_inf {U V} : U ∈ D → V ∈ D → seen (U ⊓ V) =ᵐ[μ] (seen U ∩ seen V : Set _)
  seen_sup {U V} : U ∈ D → V ∈ D → seen (U ⊔ V) =ᵐ[μ] (seen U ∪ seen V : Set _)

namespace Stone

def high (w : World (Obj X)) (x : X) : EReal :=
  ⨆ t : ℝ, ⨆ (_ : w ∈ holds (cut x t)), (t : EReal)

def score (w : World (Obj X)) (x : X) : ℝ := (high w x).toReal

lemma measurable_high (x : X) : Measurable (fun w => high w x) := by
  apply measurable_of_Ioi
  intro t
  refine IsOpen.measurableSet ?_
  simp only [preimage, mem_Ioi, high, lt_iSup_iff, exists_prop, Set.ofPred_exists]
  exact isOpen_iUnion fun _ => (clopen _).2.inter isOpen_const

lemma measurable_score : Measurable (score (X := X)) :=
  Measurable.of_eval fun x => (measurable_high x).ereal_toReal

lemma le_high {x : X} {t} {w} (hw : w ∈ holds (cut x t)) : (t : EReal) ≤ high w x :=
  le_iSup₂_of_le t hw le_rfl

lemma of_lt_high {x : X} {t : ℝ} {w} (hw : (t : EReal) < high w x) :
    w ∈ holds (cut x t) := by
  simp only [high, lt_iSup_iff] at hw
  obtain ⟨s, h, hs⟩ := hw
  exact mono_holds ((isFil_cut x).anti (EReal.coe_lt_coe_iff.mp hs).le) h

variable {D : Set (Obj X)} {ν : Measure (World (Obj X))} {c : ℝ} (h : Model D ν c) {x : X}
include h

lemma Model.tail (hx : x ∈ supported D) (t : ℝ) :
    holds (cut x t) =ᵐ[ν] {w | (t : EReal) ≤ high w x} := by
  have := h.finite
  refine ae_eq_of_subset_of_measure_ge (fun _ => le_high) ?_
    (meas _).nullMeasurableSet (measure_ne_top ν _)
  rw [← ofReal_measureReal, ← ofReal_measureReal (s := holds _), h.seen (hx t)]
  apply ENNReal.ofReal_le_ofReal
  apply ge_of_tendsto ((continuous_len.tendsto _).comp
    ((isFil_cut x).left t |>.mono Iio_subset_Iic_self) |>.const_mul c)
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Function.comp_apply, ← h.seen (hx s)]
  exact measureReal_mono fun w hw => of_lt_high ((EReal.coe_lt_coe_iff.mpr hs).trans_le hw)

variable [CutTheory X]

lemma Model.ae_lt_top (hx : x ∈ supported D) : ∀ᵐ w ∂ν, high w x ≠ ⊤ := by
  have := h.finite
  rw [ae_iff, ← ofReal_measureReal, ENNReal.ofReal_eq_zero]
  rw [← mul_zero c, ← len_bot (L := Obj X)]
  apply ge_of_tendsto (((continuous_len.tendsto _).comp (tendsto_cut_top x)).const_mul c)
  filter_upwards with t
  rw [Function.comp_apply, ← h.seen (hx t)]
  refine measureReal_mono ?_
  intro w hw
  exact of_lt_high (by rw [not_not.mp hw]; exact EReal.coe_lt_top _)

lemma Model.ae_gt_bot (hx : x ∈ supported D) : ∀ᵐ w ∂ν, high w x ≠ ⊥ := by
  have := h.finite
  suffices ({w | high w x ≠ ⊥} : Set _) =ᵐ[ν] univ from this.symm.mono
    fun w hw => hw.mp trivial
  refine ae_eq_of_subset_of_measure_ge (subset_univ _) ?_
    (measurable_high x (measurableSet_singleton _).compl |>.nullMeasurableSet)
    (measure_ne_top ν _)
  rw [← holds_top, ← ofReal_measureReal, ← ofReal_measureReal (s := {w | high w x ≠ ⊥}),
    h.seen h.top_mem]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_tendsto (((continuous_len.tendsto _).comp (tendsto_cut_bot x)).const_mul c)
  filter_upwards with t
  rw [Function.comp_apply, ← h.seen (hx t)]
  exact measureReal_mono fun w hw => ((EReal.bot_lt_coe _).trans_le (le_high hw)).ne'

lemma Model.iff_score (hx : x ∈ supported D) (t : ℝ) :
    holds (cut x t) =ᵐ[ν] {w | t ≤ score w x} := by
  refine (h.tail hx t).trans ?_
  filter_upwards [h.ae_gt_bot hx, h.ae_lt_top hx] with w bw tw

  rw [score, ← EReal.coe_le_coe_iff, EReal.coe_toReal tw bw]

omit [CutTheory X] in
lemma Model.preimage_seen (U : Obj X) : score ⁻¹' AR.seen U =ᵐ[ν] holds U := by
  classical
  filter_upwards [h.ae_bot] with w bw
  let t : ℝ := if _ : w ∈ holds U then 1 else 0
  have e : high w (ind U) = (t : EReal) := by
    apply le_antisymm
    · refine iSup₂_le fun s hs => EReal.coe_le_coe_iff.mpr ?_
      rw [cut_ind] at hs
      split_ifs at hs with h0 h1
      · exact h0.trans (by unfold t; split <;> norm_num)
      · simpa [t, hs] using h1
      · exact False.elim (bw hs)
    · apply le_high
      rw [cut_ind]
      unfold t
      split <;> norm_num [*, holds_top]
  change (score w (ind U) = 1) ↔ (w ∈ holds U)
  simp [score, e, t]

omit h [CutTheory X] in
lemma lift {A B : Set (X → ℝ)} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (g : score ⁻¹' A =ᵐ[ν] score ⁻¹' B) : A =ᵐ[ν.map score] B := by
  suffices ∀ᵐ ω ∂ν.map score, ω ∈ A ↔ ω ∈ B from this
  exact (ae_map_iff measurable_score.aemeasurable (ha.iff hb)).mpr g

lemma Model.tiles (d : Panel D) : Tiles D (ν.map score) c where
  toPanel := d
  finite := by have := h.finite; infer_instance
  nonneg := h.nonneg
  mass hu := by
    rw [map_measureReal_apply measurable_score (measurableSet_seen _),
      measureReal_congr (h.preimage_seen _), h.seen hu]
  seen_cut hx t := lift (measurableSet_seen _)
    (measurableSet_le measurable_const (measurable_pi_apply _))
    ((h.preimage_seen _).trans (h.iff_score hx t))
  seen_bot := lift (measurableSet_seen _) .empty <|
    (h.preimage_seen _).trans (h.ae_bot.mono fun w hw => by simp [hw])
  seen_top := lift (measurableSet_seen _) .univ <| (h.preimage_seen _).trans (by simp [holds_top])
  seen_inf _ _ :=
    lift (measurableSet_seen _) ((measurableSet_seen _).inter (measurableSet_seen _)) <|
    (h.preimage_seen _).trans (by
      rw [holds_inf, preimage_inter]
      exact ((h.preimage_seen _).inter (h.preimage_seen _)).symm)
  seen_sup hu hv :=
    lift (measurableSet_seen _) ((measurableSet_seen _).union (measurableSet_seen _)) <|
    (h.preimage_seen _).trans <| (h.ae_sup hu hv).trans (by
      rw [preimage_union]
      exact ((h.preimage_seen _).union (h.preimage_seen _)).symm)

end Stone

lemma Panel.tiles [CutTheory X] {D : Set (Obj X)} (d : Panel D) {c : ℝ} (hc : 0 ≤ c) :
    ∃ μ, Tiles D μ c := by
  obtain ⟨ν, h⟩ := Stone.model d.toPatch hc
  exact ⟨_, h.tiles d⟩

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Tiles

variable {X : Type*} [Flags X] [CutTheory X] {D : Set (Obj X)}
    {μ : Measure (X → ℝ)} {c : ℝ} (h : Tiles D μ c) {x y : X}
include h

lemma total : μ.real univ = c * rate X := by
  rw [← measureReal_congr h.seen_top, h.mass h.top_mem, ← total_obj (X := X)]
  rfl

omit [CutTheory X] in
lemma ae_eq (hx : x ∈ supported D) {f : (X → ℝ) → ℝ}
    (k : ∀ t : ℝ, seen (cut x t) =ᵐ[μ] {ω | t ≤ f ω}) :
    ∀ᵐ ω ∂μ, ω x = f ω := by
  have p : ∀ᵐ ω ∂μ, ∀ t : ℚ, (t : ℝ) ≤ ω x ↔ t ≤ f ω :=
    ae_all_iff.mpr fun t => ((h.seen_cut hx t).symm.trans (k t))
  filter_upwards [p] with ω hw
  apply le_antisymm
  · by_contra! ne
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn ne
    exact hq.not_ge ((hw q).mp hq'.le)
  · by_contra! ne
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn ne
    exact hq.not_ge ((hw q).mpr hq'.le)

lemma ae_zero : ∀ᵐ ω ∂μ, ω 0 = 0 := by
  apply h.ae_eq h.zero_supported
  intro t
  rw [cut_zero]
  split_ifs with ht
  · simpa [ht] using h.seen_top
  · simpa [ht] using h.seen_bot

lemma ae_shift (hx : x ∈ supported D) (s : ℝ) :
    ∀ᵐ ω ∂μ, ω (shift x s) = ω x + s := by
  apply h.ae_eq (h.shift_supported hx s)
  intro t
  rw [cut_shift]
  simpa only [sub_le_iff_le_add] using h.seen_cut hx (t - s)

lemma ae_anchor (s : ℝ) : ∀ᵐ ω ∂μ, ω (anchor s) = s := by
  filter_upwards [h.ae_shift h.zero_supported s, h.ae_zero] with ω hw h0
  simpa [anchor, h0] using hw

lemma ae_dil (hx : x ∈ supported D) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ ω ∂μ, ω (dil s x) = s * ω x := by
  rcases hs.eq_or_lt with rfl | hs
  · simpa using h.ae_zero
  apply h.ae_eq (h.dil_supported hx s)
  intro t
  rw [cut_dil hs]
  simpa only [div_le_iff₀' hs] using h.seen_cut hx (t / s)

lemma ae_inf (hx : x ∈ supported D) (hy : y ∈ supported D) :
    ∀ᵐ ω ∂μ, ω (x ⊓ y) = min (ω x) (ω y) := by
  apply h.ae_eq (h.inf_supported hx hy)
  intro t
  rw [cut_inf]
  refine (h.seen_inf (hx t) (hy t)).trans ?_
  simp only [le_min_iff]
  exact (h.seen_cut hx t).inter (h.seen_cut hy t)

lemma ae_sup (hx : x ∈ supported D) (hy : y ∈ supported D) :
    ∀ᵐ ω ∂μ, ω (x ⊔ y) = max (ω x) (ω y) := by
  apply h.ae_eq (h.sup_supported hx hy)
  intro t
  rw [cut_sup]
  refine (h.seen_sup (hx t) (hy t)).trans ?_
  simp only [le_max_iff]
  exact (h.seen_cut hx t).union (h.seen_cut hy t)

lemma ae_ind {U} (hu : U ∈ D) :
    ∀ᵐ ω ∂μ, ω (ind U) = 0 ∨ ω (ind U) = 1 := by
  classical
  have k : ∀ᵐ ω ∂μ, ω (ind U) = if ω ∈ seen U then 1 else 0 := by
    apply h.ae_eq (h.ind_supported hu)
    intro t
    filter_upwards [h.seen_bot, h.seen_top] with ω hb ht
    rw [cut_ind]

    have : ω ∉ seen (⊥ : Obj X) := by simpa using hb
    have : ω ∈ seen (⊤ : Obj X) := by simpa using ht
    split_ifs <;> grind
  filter_upwards [k] with ω hw
  split_ifs at hw <;> simp [hw]

variable [LawTheory X]

lemma map_eval (hx : x ∈ supported D) :
    μ.map (fun ω => ω x) = c.toNNReal • displ 0 x := by
  have := h.finite
  apply Measure.ext_of_Ici
  intro a
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := _ • _),
    measureReal_nnreal_smul_apply, Real.coe_toNNReal _ h.nonneg, tail_displ,
    map_measureReal_apply (measurable_pi_apply _) measurableSet_Ici]
  change ENNReal.ofReal (μ.real {ω | a ≤ ω x}) = _
  rw [← measureReal_congr (h.seen_cut hx a), h.mass (hx a)]

lemma lp (hx : x ∈ supported D) : MemLp (fun ω => ω x) 2 μ := by
  rw [memLp_two_iff_integrable_sq (measurable_pi_apply _).aestronglyMeasurable]
  have k : Integrable (fun t => t ^ 2) (μ.map (fun ω => ω x)) := by
    rw [h.map_eval hx]
    exact (displ_sq ..).smul_measure_nnreal
  exact k.comp_measurable (measurable_pi_apply _)

lemma integrable (hx : x ∈ supported D) : Integrable (fun ω => ω x) μ := by
  have := h.finite
  exact (h.lp hx).integrable (by norm_num)

lemma mean (hx : x ∈ supported D) : (∫ ω, ω x ∂μ) = c * len x := by
  have k := integral_map (μ := μ) (measurable_pi_apply x).aemeasurable
    (measurable_id'.aestronglyMeasurable)
  rw [h.map_eval hx, integral_smul_nnreal_measure, displ_mean] at k
  simpa [NNReal.smul_def, h.nonneg] using k.symm

variable [StrikeAPI]

lemma map_diff (hx : x ∈ supported D) (hy : y ∈ supported D) :
    μ.map (fun ω => ω y - ω x) = c.toNNReal • displ x y := by
  have := h.finite
  have k : Measurable (fun ω : X → ℝ => ω y - ω x) :=
    (measurable_pi_apply _).sub (measurable_pi_apply _)
  refine strike_ext ((integrable_map_measure measurable_id'.aestronglyMeasurable
    k.aemeasurable).mpr ((h.integrable hy).sub (h.integrable hx)))
    (displ_int x y).smul_measure_nnreal fun s => ?_
  rw [strike, strike, integral_map k.aemeasurable (by fun_prop), integral_smul_nnreal_measure,
    NNReal.smul_def, Real.coe_toNNReal _ h.nonneg, smul_eq_mul, ← strike, displ_call]
  have hw := h.shift_supported hx s
  have hz := h.inf_supported hy hw
  rw [call, gap_eq, mul_sub, ← h.mean hy, ← h.mean hz,
    ← integral_sub (h.integrable hy) (h.integrable hz)]
  apply integral_congr_ae
  filter_upwards [h.ae_inf hy hw, h.ae_shift hx s] with ω hi hs
  rw [hi, hs]
  grind

lemma second (hx : x ∈ supported D) (hy : y ∈ supported D) :
    (∫ ω, (ω y - ω x) ^ 2 ∂μ) = c * dist x y ^ 2 := by
  have k : Measurable (fun ω : X → ℝ => ω y - ω x) := by fun_prop
  have g := integral_map (μ := μ) k.aemeasurable
    (measurable_id'.pow_const 2).aestronglyMeasurable
  rw [h.map_diff hx hy, integral_smul_nnreal_measure, displ_area, area_bt] at g
  simpa [NNReal.smul_def, h.nonneg] using g.symm

lemma sq (hx : x ∈ supported D) :
    (∫ ω, ω x ^ 2 ∂μ) = c * size x ^ 2 := by
  rw [← dist_origin_left, ← h.second h.zero_supported hx]
  apply integral_congr_ae
  filter_upwards [h.ae_zero] with ω hw
  simp [hw]

omit [StrikeAPI] in
lemma integrable_mul (hx : x ∈ supported D) (hy : y ∈ supported D) :
    Integrable (fun ω => ω x * ω y) μ := (h.lp hx).integrable_mul (h.lp hy)

lemma integral_mul (hx : x ∈ supported D) (hy : y ∈ supported D) :
    (∫ ω, ω x * ω y ∂μ) = c * pair x y := by
  have e := h.second hx hy
  have ix := (h.lp hx).integrable_sq
  have iy := (h.lp hy).integrable_sq
  have ixy := (h.integrable_mul hx hy).const_mul 2
  erw [show (fun ω : X → ℝ => (ω y - ω x) ^ 2) =
      fun ω => (ω x ^ 2 + ω y ^ 2) - 2 * (ω x * ω y) from funext fun ω => by ring,
    integral_sub (ix.add iy) ixy, integral_add ix iy, integral_const_mul,
    h.sq hx, h.sq hy] at e
  rw [pair]
  linarith

set_option maxHeartbeats 800000 in
lemma ae_cadd (hx : x ∈ supported D) (hy : y ∈ supported D) :
    ∀ᵐ ω ∂μ, ω (cadd x y) = ω x + ω y := by
  let f (ω : X → ℝ) := ω (cadd x y) - (ω x + ω y)
  have hz := h.cadd_supported hx hy
  have k {w : X} (hw : w ∈ supported D) :
      (∫ ω, f ω * ω w ∂μ) = c * (pair (cadd x y) w - (pair x w + pair y w)) := by
    simp only [f, sub_mul, add_mul]
    erw [integral_sub (h.integrable_mul hz hw) ((h.integrable_mul hx hw).add
      (h.integrable_mul hy hw)), integral_add (h.integrable_mul hx hw) (h.integrable_mul hy hw),
      h.integral_mul hz hw, h.integral_mul hx hw, h.integral_mul hy hw]
    ring
  have pf : MemLp f 2 μ := (h.lp hz).sub ((h.lp hx).add (h.lp hy))
  have i {w : X} (hw : w ∈ supported D) : Integrable (fun ω => f ω * ω w) μ :=
    pf.integrable_mul (h.lp hw)
  have nz : (∫ ω, (f ω) ^ 2 ∂μ) = 0 := by
    have hfun : (fun ω => (f ω) ^ 2) =
        fun ω => f ω * ω (cadd x y) - (f ω * ω x + f ω * ω y) :=
      funext fun ω => by dsimp [f]; ring
    rw [hfun]
    rw [integral_sub (f := fun ω => f ω * ω (cadd x y))
      (g := fun ω => f ω * ω x + f ω * ω y) (i hz) ((i hx).add (i hy))]
    rw [integral_add (f := fun ω => f ω * ω x) (g := fun ω => f ω * ω y) (i hx) (i hy)]
    rw [k hx, k hy, k hz, pair_comm x (cadd x y), pair_comm y (cadd x y),
      pair_cadd_left, pair_cadd_right, pair_comm y x]
    simp only [pair_self, size_sq_cadd]
    ring
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun _ => sq_nonneg _) pf.integrable_sq).mp nz] with ω hw
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hw)

open scoped unitInterval

lemma ae_chord (hx : x ∈ supported D) (hy : y ∈ supported D) (s : I) :
    ∀ᵐ ω ∂μ, ω (chord x y s) = (1 - (s : ℝ)) * ω x + s * ω y := by
  rw [chord_eq_cadd]
  filter_upwards [h.ae_cadd (h.dil_supported hx (1 - s)) (h.dil_supported hy s),
    h.ae_dil hx (sub_nonneg.mpr s.2.2), h.ae_dil hy s.2.1] with ω a b c
  rw [a, b, c]

end Tiles

variable {X : Type*} [Flags X] [CutTheory X] [StrikeAPI] [LawTheory X]

lemma Panel.flat {D : Set (Obj X)} (d : Panel D) : ConeFlat (supported D) where
  zero_mem := d.zero_supported
  dil_mem := d.dil_supported
  cadd_mem := d.cadd_supported
  linear {x y z} hx hy hz := by
    obtain ⟨μ, h⟩ := d.tiles zero_le_one
    rw [← one_mul (pair (cadd x y) z), ← one_mul (pair x z), ← one_mul (pair y z),
      ← h.integral_mul (d.cadd_supported hx hy) hz, ← h.integral_mul hx hz,
      ← h.integral_mul hy hz, ← integral_add (h.integrable_mul hx hz) (h.integrable_mul hy hz)]
    apply integral_congr_ae
    filter_upwards [h.ae_cadd hx hy] with ω hw
    rw [hw, add_mul]

lemma MaxFlat.eq_supported {S : Set X} (h : MaxFlat S) : S = supported {U | ind U ∈ S} :=
  have k : S ⊆ supported {U | ind U ∈ S} := fun _ hx t => h.cut_mem hx t
  k.antisymm (h.2 h.panel.flat k)

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

open scoped symmDiff

namespace Tiles

variable {X : Type*} [Flags X] {D : Set (Obj X)}
    {μ : Measure (X → ℝ)} {c : ℝ} (h : Tiles D μ c)

/-- Event is represented by a patch object, mod null. -/
def Represents (_ : Tiles D μ c) (A : Set (X → ℝ)) : Prop :=
  ∃ U ∈ D, seen U =ᵐ[μ] A

include h

lemma empty : h.Represents ∅ := ⟨_, h.bot_mem, h.seen_bot⟩

lemma whole : h.Represents univ := ⟨_, h.top_mem, h.seen_top⟩

lemma union {A B} : h.Represents A → h.Represents B → h.Represents (A ∪ B)
  | ⟨_, hu, eu⟩, ⟨_, hv, ev⟩ => ⟨_, h.sup_mem hu hv, (h.seen_sup hu hv).trans (eu.union ev)⟩

lemma inter {A B} : h.Represents A → h.Represents B → h.Represents (A ∩ B)
  | ⟨_, hu, eu⟩, ⟨_, hv, ev⟩ => ⟨_, h.inf_mem hu hv, (h.seen_inf hu hv).trans (eu.inter ev)⟩

lemma delta {U V} (hu : U ∈ D) (hv : V ∈ D) :
    μ.real (seen U ∆ seen V) = c * dist U V := by
  have := h.finite
  have sub : seen U ∩ seen V ⊆ seen U ∪ seen V :=
    inter_subset_left.trans subset_union_left
  erw [symmDiff_eq_sup_sdiff_inf, measureReal_sdiff sub
    ((measurableSet_seen _).inter (measurableSet_seen _)),
    ← measureReal_congr (h.seen_sup hu hv), ← measureReal_congr (h.seen_inf hu hv),
    h.mass (h.sup_mem hu hv), h.mass (h.inf_mem hu hv), dist_eq_d1, d1_eq_sub, mul_sub]

lemma limit {A : Set (X → ℝ)} (ma : MeasurableSet A)
    (B : ℕ → Set (X → ℝ)) (r : ∀ n, h.Represents (B n))
    (lim : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∈ B n ↔ ω ∈ A) : h.Represents A := by
  have := h.finite
  choose U hu e using r
  let S n := seen (U n) ∆ A
  have ms n : MeasurableSet (S n) := (measurableSet_seen _).symmDiff ma
  have p : Tendsto (fun n => μ.real (S n)) atTop (𝓝 0) := by
    simp_rw [← integral_indicator_one (ms _)]
    rw [← integral_zero (α := X → ℝ) (μ := μ) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((measurable_const (a := (1 : ℝ))).indicator (ms n)).aestronglyMeasurable)
      (integrable_const _)
      (fun n => .of_forall fun ω => by by_cases g : ω ∈ S n <;> simp [g])
    filter_upwards [lim, ae_all_iff.mpr e] with ω k j
    refine tendsto_const_nhds.congr' (k.mono fun n hn => (indicator_of_notMem ?_ _).symm)
    have z : ω ∈ seen (U n) ↔ ω ∈ A := (j n).trans hn
    simp [S, mem_symmDiff, z]
  obtain ⟨V, hv, t⟩ : ∃ V ∈ D, Tendsto (fun n => c * dist V (U n)) atTop (𝓝 0) := by
    rcases h.nonneg.eq_or_lt with k | k
    · exact ⟨_, h.top_mem, by simp [← k]⟩
    have ca : CauchySeq U := by
      rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
      refine squeeze_zero (fun _ => dist_nonneg) ?_
        (show Tendsto (fun n : ℕ × ℕ => (μ.real (S n.1) + μ.real (S n.2)) / c) _ _ from ?_)
      · intro n
        rw [le_div_iff₀' k, ← h.delta (hu _) (hu _)]
        dsimp only [S]
        rw [symmDiff_comm (seen (U n.2))]
        exact measureReal_symmDiff_le _
      · simpa using ((p.comp tendsto_fst).add (p.comp tendsto_snd)).div_const c
    obtain ⟨V, t⟩ := cauchySeq_tendsto_of_complete ca
    exact ⟨V, h.closed.mem_of_tendsto t (.of_forall hu),
      by simpa using ((tendsto_const_nhds (x := V)).dist t).const_mul c⟩
  have z : μ.real (seen V ∆ A) ≤ 0 + 0 :=
    ge_of_tendsto' (t.add p) fun n => by
      rw [← h.delta hv (hu n)]
      exact measureReal_symmDiff_le _
  have zz : μ (seen V ∆ A) = 0 := by
    rw [← ofReal_measureReal, ENNReal.ofReal_eq_zero]
    simpa using z
  exact ⟨V, hv, by simpa using zz⟩

omit h in
/-- Events for which both the event itself and its complement are representable. -/
def sigma (h : Tiles D μ c) : MeasurableSpace (X → ℝ) where
  MeasurableSet' A := MeasurableSet A ∧ h.Represents A ∧ h.Represents Aᶜ
  measurableSet_empty := ⟨.empty, h.empty, by rw [compl_empty]; exact h.whole⟩
  measurableSet_compl A ha := ⟨ha.1.compl, ha.2.2, by rw [compl_compl]; exact ha.2.1⟩
  measurableSet_iUnion A ha := by
    have ma := MeasurableSet.iUnion fun i => (ha i).1
    let B (n : ℕ) := ⋃ i < n, A i
    have r n : h.Represents (B n) ∧ h.Represents (B n)ᶜ := by
      induction n with
      | zero => simpa [B] using And.intro h.empty h.whole
      | succ n ih =>
        rw [show B (n + 1) = B n ∪ A n by ext; simp [B, le_iff_lt_or_eq, or_and_right, exists_or],
          compl_union]
        exact ⟨h.union ih.1 (ha n).2.1, h.inter ih.2 (ha n).2.2⟩
    have l : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∈ B n ↔ ω ∈ ⋃ i, A i := by
      refine .of_forall fun ω => ?_
      simp only [B, mem_iUnion, exists_prop]
      by_cases p : ∃ i, ω ∈ A i
      · obtain ⟨i, hi⟩ := p
        filter_upwards [eventually_gt_atTop i] with n hn
        exact iff_of_true ⟨i, hn, hi⟩ ⟨i, hi⟩
      · push Not at p
        simp [p]
    exact ⟨ma, h.limit ma B (fun n => (r n).1) l,
      h.limit ma.compl _ (fun n => (r n).2)
        (l.mono fun _ he => he.mono fun _ hn => hn.not)⟩

variable [LawTheory X] [StrikeAPI] [CutTheory X]

/-- Coordinates with opposites have representable superlevel events *and* (by
taking increasing limits of superlevel events of the opposite) representable
complements. -/
lemma boolean_le : booleanEvents (supported D) ≤ h.sigma := by
  refine measurable_iff_comap_le.mp (@Measurable.of_eval _ _ _ h.sigma _ _ fun x => ?_)
  rcases x with ⟨x, hx, y, hy, e⟩
  apply measurable_of_Ici
  intro t
  have ma := measurableSet_le (measurable_const (a := t)) (measurable_pi_apply (X := fun _ => ℝ) x)
  obtain ⟨s, _, ls, ts⟩ := exists_seq_strictAnti_tendsto (-t)
  refine ⟨ma, ⟨_, hx t, h.seen_cut hx t⟩, h.limit ma.compl (fun n => {ω | s n ≤ ω y})
    (fun n => ⟨_, hy (s n), h.seen_cut hy (s n)⟩) ?_⟩
  filter_upwards [h.ae_cadd hx hy, h.ae_zero] with ω k z
  rw [e, z] at k
  change ∀ᶠ n in atTop, s n ≤ ω y ↔ ¬ t ≤ ω x
  rcases le_or_gt (ω y) (-t) with p | p
  · exact .of_forall fun n => iff_of_false (by linarith [ls n]) (not_not.mpr (by linarith))
  · exact (ts.eventually (ge_mem_nhds p)).mono fun n hn => iff_of_true hn (by linarith)

lemma law : ScoreLaw (supported D) μ c where
  finite := h.finite
  mass := h.total
  lp := h.lp
  integral := h.mean
  integral_mul := h.integral_mul
  map_eval := h.map_eval
  map_diff := h.map_diff
  ae_zero := h.ae_zero
  ae_anchor := h.ae_anchor
  ae_inf := h.ae_inf
  ae_sup := h.ae_sup
  ae_shift := h.ae_shift
  ae_dil := h.ae_dil
  ae_cadd := h.ae_cadd
  ae_chord := h.ae_chord
  seen_cut := h.seen_cut
  seen_bot := h.seen_bot
  seen_top := h.seen_top
  ae_ind hu := h.ae_ind (h.ind_mem_iff.mp hu)
  measure_seen hu := h.mass (h.ind_mem_iff.mp hu)
  seen_inf hu hv := h.seen_inf (h.ind_mem_iff.mp hu) (h.ind_mem_iff.mp hv)
  seen_sup hu hv := h.seen_sup (h.ind_mem_iff.mp hu) (h.ind_mem_iff.mp hv)
  boolean ha := by
    obtain ⟨U, hu, e⟩ := (h.boolean_le _ ha).2.1
    exact ⟨U, h.ind_supported hu, e⟩

end Tiles

lemma MaxFlat.law {X : Type*} [Flags X] [CutTheory X] [LawTheory X] [StrikeAPI]
    {S : Set X} (h : MaxFlat S) {c : ℝ} (hc : 0 ≤ c) : ∃ μ, ScoreLaw S μ c := by
  obtain ⟨μ, k⟩ := h.panel.tiles hc
  rw [h.eq_supported]
  exact ⟨μ, k.law⟩

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

variable {X : Type*} [Flags X] [CutTheory X]

lemma encode_chain {C : Set (Obj X)} (hc : IsChain (· ≤ ·) C) :
    ∃ x : X, ∀ U ∈ C, cut x (-len U) = U := by
  let D := insert ⊤ C
  have hd : IsChain (· ≤ ·) D := hc.insert fun _ _ _ => .inr le_top
  let S s := {U ∈ D | s ≤ -len U}
  let g s := ⨆ U : S s, U.val
  have ag : Antitone g :=
    fun s _ h => iSup_le fun U => le_iSup (fun V : S s => V.val) ⟨U, U.2.1, h.trans U.2.2⟩
  let f (t : ℝ) := ⨅ s : Iio t, g s.val
  have bound {s t} (h : s < t) : f t ≤ g s := iInf_le (fun a : Iio t => g a.val) ⟨s, h⟩
  have af : Antitone f := fun _ _ h => le_iInf fun s => bound (lt_of_lt_of_le s.2 h)
  have lower {t U} (hu : U ∈ D) (ht : t ≤ -len U) : U ≤ f t :=
    le_iInf fun s => le_iSup (fun V : S s.val => V.val) ⟨U, hu, le_trans (le_of_lt s.2) ht⟩
  have left t : ContinuousWithinAt f (Iic t) t := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have k : Tendsto (fun s : Iio t => g s.val) atTop (𝓝 (f t)) :=
      tendsto_atTop_iInf (fun _ _ h => ag h)
    obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp k ε he).exists
    filter_upwards [Ioc_mem_nhdsLE (show s.val < t from s.2)] with u hu
    rw [dist_comm, dist_rank_of_le (af hu.2)]
    rw [dist_comm, dist_rank_of_le (bound s.2)] at hs
    exact (sub_le_sub (len_mono (bound hu.1)) le_rfl).trans_lt hs
  have k : IsFil f := isFil_bounded f af left (-len (⊤ : Obj X)) 0
    (fun _ h => top_unique (lower (mem_insert _ _) h))
    (by
      intro t ht
      obtain ⟨s, h0, h⟩ := exists_between ht
      apply bot_unique
      refine (bound h).trans (iSup_le fun U => ?_)
      exact False.elim (h0.not_ge (U.2.2.trans (neg_nonpos.mpr (len_nonneg _)))))
  obtain ⟨x, e⟩ := exists_cut f k
  refine ⟨x, fun U hu => ?_⟩
  rw [e]
  refine (eq_of_len (lower (mem_insert_of_mem _ hu) le_rfl) ?_).symm
  by_contra! ne
  obtain ⟨s, h₁, h₂⟩ := exists_between (neg_lt_neg ne)
  have : Nonempty (S s) := ⟨⟨U, mem_insert_of_mem _ hu, h₂.le⟩⟩
  have : Std.Total (α := ↥(S s)) (· ≤ ·) := ⟨fun a b => hd.total a.2.1 b.2.1⟩
  have tg : Tendsto (fun U : S s => U.val) atTop (𝓝 (g s)) :=
    tendsto_atTop_iSup (fun _ _ h => h)
  exact h₁.not_ge ((ge_of_tendsto' tg.len.neg fun U => U.2.2).trans
    (neg_le_neg (len_mono (bound h₂))))

end Conjectures.Bsd.SeedC03.HeckeWeil.AR


section
open Filter WithTop
open scoped Topology
open Conjectures.Bsd.SeedC03.HeckeWeil.AR.WT
variable {r : ℝ} {x : WithTop ℝ}
lemma LowerSemicontinuous.wtMul {X : Type*} [TopologicalSpace X]
    {f : X → WithTop ℝ} (hf : LowerSemicontinuous f) (h : 0 ≤ r) :
    LowerSemicontinuous (fun x => ↑r * f x) :=
  (continuous_scale h).comp_lowerSemicontinuous hf (fun _ _ => mul_le h)
lemma Filter.Tendsto.wtMul {X : Type*} {l : Filter X}
    {f : X → WithTop ℝ} (hf : Tendsto f l (𝓝 x)) (h : 0 ≤ r) :
    Tendsto (fun i => ↑r * f i) l (𝓝 (↑r * x)) :=
  ((continuous_scale h).tendsto _).comp hf
end

section
open Filter
open scoped Topology unitInterval
open Conjectures.Bsd.SeedC03.HeckeWeil.AR.CN
variable {X : Type*} [MetricSpace X]
lemma Filter.Tendsto.cn_penalty {ι : Type*} {l : Filter ι} {x y z : ι → X}
    {t : ι → I} {u v w : X} {s : I}
    (hx : Tendsto x l (𝓝 u)) (hy : Tendsto y l (𝓝 v)) (ht : Tendsto t l (𝓝 s))
    (hz : Tendsto z l (𝓝 w)) :
    Tendsto (fun i => penalty (x i) (y i) (t i) (z i)) l (𝓝 (penalty u v s w)) := by
  have h := (continuous_subtype_val.tendsto _).comp ht
  exact (((h.const_sub 1).mul ((hz.dist hx).pow 2)).add
    (h.mul ((hz.dist hy).pow 2))).sub (((h.const_sub 1).mul h).mul ((hx.dist hy).pow 2))
end
