import Conjectures.Goldbach.BsdClosureExportRadcomC03V2
import Conjectures.Bsd.ClosureExportRadcomC03ext5a.CatBasic

/-
Flag interface layer: source HeckeWeil/AR (Shift, GeometryDefs, Flags, Present,
Polar, Cone, Axial, WBT, Flat, Call, CallLaw, Cut, CutLaw, Scores) and
ShaFiniteness/Flags/Basic.  LatticeDefs, Gap, Rank and SortMetric basics are
already exported by C03V2.  Part of the C03ext5a Flag interface export.
-/

noncomputable section

open Filter
open scoped Topology unitInterval ENNReal NNReal BigOperators

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

section
variable {X : Type*} [Axis X]

@[simp] lemma shift_zero_eq (x : X) : shift x 0 = x := shift_zero x
@[simp] lemma len_zero_eq : len (0 : X) = 0 := len_zero
@[simp] lemma anchor_zero : anchor 0 = (0 : X) := shift_zero _

lemma shift_origin (t : ℝ) : shift (0 : X) t = anchor t := rfl

lemma shift_add (x : X) (s t : ℝ) : shift x (s + t) = shift (shift x s) t :=
  (shift_shift ..).symm

lemma shift_anchor (s t : ℝ) : shift (anchor s : X) t = anchor (s + t) := shift_shift ..

@[simp] lemma len_anchor (t : ℝ) : len (anchor t : X) = rate X * t := by
  rw [anchor, len_shift, len_zero, zero_add]

@[simp] lemma shift_neg_shift (x : X) (s : ℝ) : shift (shift x (-s)) s = x := by
  rw [shift_shift, neg_add_cancel, shift_zero]

@[simp] lemma shift_shift_neg (x : X) (s : ℝ) : shift (shift x s) (-s) = x := by
  rw [shift_shift, add_neg_cancel, shift_zero]

lemma shift_right_comm (x : X) (s t : ℝ) : shift (shift x s) t = shift (shift x t) s := by
  rw [shift_shift, shift_shift, add_comm]

end

variable {X : Type*} [ShiftLat X] {x y : X} {s t a b : ℝ}

@[simp] lemma shift_le_shift_iff : shift x s ≤ shift y s ↔ x ≤ y :=
  ⟨fun h => by simpa using shift_mono (-s) h, fun h => shift_mono s h⟩

lemma shift_le_shift (h : x ≤ y) (hs : s ≤ t) : shift x s ≤ shift y t :=
  (shift_mono s h).trans (monotone_shift _ hs)

lemma shift_le_iff : shift x s ≤ y ↔ x ≤ shift y (-s) := by
  rw [← shift_le_shift_iff (s := -s), shift_shift_neg]

lemma le_shift_iff : x ≤ shift y s ↔ shift x (-s) ≤ y := by
  rw [← shift_le_shift_iff (s := -s), shift_shift_neg]

def shiftIso (s : ℝ) : X ≃o X where
  toFun x := shift x s
  invFun x := shift x (-s)
  left_inv _ := shift_shift_neg ..
  right_inv _ := shift_neg_shift ..
  map_rel_iff' := shift_le_shift_iff

@[simp] lemma shiftIso_apply (s : ℝ) (x : X) : shiftIso s x = shift x s := rfl
@[simp] lemma shiftIso_symm_apply (s : ℝ) (x : X) :
    (shiftIso s).symm x = shift x (-s) := rfl

lemma shift_inf (x y : X) (s : ℝ) : shift (x ⊓ y) s = shift x s ⊓ shift y s :=
  (shiftIso s).map_inf x y

lemma shift_sup (x y : X) (s : ℝ) : shift (x ⊔ y) s = shift x s ⊔ shift y s :=
  (shiftIso s).map_sup x y

lemma anchor_mono : Monotone (anchor : ℝ → X) := monotone_shift _

lemma le_shift (x : X) (hs : 0 ≤ s) : x ≤ shift x s := by
  simpa using monotone_shift x hs

lemma shift_le (x : X) (hs : s ≤ 0) : shift x s ≤ x := by
  simpa using monotone_shift x hs

lemma anchor_nonneg (hs : 0 ≤ s) : (0 : X) ≤ anchor s := le_shift _ hs
lemma anchor_nonpos (hs : s ≤ 0) : (anchor s : X) ≤ 0 := shift_le _ hs

@[simp] lemma gap_shift (x y : X) (s : ℝ) :
    gap (shift x s) (shift y s) = gap x y := by
  rw [gap_eq, ← shift_inf, len_shift, len_shift, add_sub_add_right_eq_sub, gap_eq]

@[simp] lemma d1_shift (x y : X) (s : ℝ) :
    d1 (shift x s) (shift y s) = d1 x y := by simp [d1]

lemma gap_shift_left (x y : X) (s : ℝ) :
    gap (shift x s) y = gap x (shift y (-s)) := by
  rw [← gap_shift _ _ (-s), shift_shift_neg]

lemma gap_shift_right (x y : X) (s : ℝ) :
    gap x (shift y s) = gap (shift x (-s)) y := by
  rw [← gap_shift _ _ (-s), shift_shift_neg]

lemma d1_shift_self (x : X) (s t : ℝ) :
    d1 (shift x s) (shift x t) = rate X * |s - t| := by
  rcases le_total s t with h | h
  · rw [d1_of_le (monotone_shift x h), len_shift, len_shift,
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [d1_of_ge (monotone_shift x h), len_shift, len_shift,
      abs_of_nonneg (sub_nonneg.mpr h)]
    ring

lemma InCap.capped (h : InCap a b x) : Capped x := ⟨a, b, h⟩

lemma InCap.mono (h : InCap a b x) (hs : s ≤ a) (ht : b ≤ t) : InCap s t x :=
  ⟨(anchor_mono hs).trans h.1, h.2.trans (anchor_mono ht)⟩

lemma InCap.inf (hx : InCap a b x) (hy : InCap a b y) : InCap a b (x ⊓ y) :=
  ⟨le_inf hx.1 hy.1, inf_le_left.trans hx.2⟩

lemma InCap.sup (hx : InCap a b x) (hy : InCap a b y) : InCap a b (x ⊔ y) :=
  ⟨hx.1.trans le_sup_left, sup_le hx.2 hy.2⟩

lemma InCap.shift (hx : InCap a b x) (s : ℝ) : InCap (a + s) (b + s) (shift x s) := by
  unfold InCap
  rw [← shift_anchor, ← shift_anchor, shift_le_shift_iff, shift_le_shift_iff]
  exact hx

@[simp] lemma capped_anchor (s : ℝ) : Capped (anchor s : X) := ⟨_, _, le_rfl, le_rfl⟩

@[simp] lemma capped_zero : Capped (0 : X) := by simpa using capped_anchor (X := X) 0

lemma Capped.cap (hx : Capped x) : ∃ a b, InCap a b x := hx

lemma Capped.of_between {z : X} (hx : Capped x) (hz : Capped z) (h : x ≤ y) (h' : y ≤ z) :
    Capped y := by
  obtain ⟨a, _, h₁, _⟩ := hx
  obtain ⟨_, b, _, h₂⟩ := hz
  exact ⟨a, b, h₁.trans h, h'.trans h₂⟩

open Filter in
lemma Capped.eventually (hx : Capped x) : ∀ᶠ t in atTop, InCap (-t) t x := by
  obtain ⟨a, b, h⟩ := hx.cap
  filter_upwards [eventually_ge_atTop (-a), eventually_ge_atTop b] with t ht ht'
  exact h.mono (neg_le.mp ht) ht'

open Filter in
lemma Capped.common (hx : Capped x) (hy : Capped y) :
    ∃ t : ℝ, 0 < t ∧ InCap (-t) t x ∧ InCap (-t) t y :=
  ((eventually_gt_atTop (0 : ℝ)).and (hx.eventually.and hy.eventually)).exists

lemma Capped.inf (hx : Capped x) (hy : Capped y) : Capped (x ⊓ y) := by
  obtain ⟨_, _, h, h'⟩ := hx.common hy
  exact (h.inf h').capped

lemma Capped.sup (hx : Capped x) (hy : Capped y) : Capped (x ⊔ y) := by
  obtain ⟨_, _, h, h'⟩ := hx.common hy
  exact (h.sup h').capped

lemma Capped.shift (hx : Capped x) (s : ℝ) : Capped (shift x s) := by
  obtain ⟨_, _, h⟩ := hx.cap
  exact (h.shift s).capped

lemma InCap.le_shift (hx : InCap a b x) (hy : InCap a b y) :
    x ≤ Conjectures.Bsd.SeedC03.HeckeWeil.AR.shift y (b - a) := by
  refine hx.2.trans ?_
  simpa [shift_anchor] using shift_mono (b - a) hy.1

lemma clip_mono (a b : ℝ) : Monotone (fun x : X => clip x a b) :=
  fun _ _ h => sup_le_sup (inf_le_inf h le_rfl) le_rfl

lemma anchor_le_clip (x : X) (a b : ℝ) : anchor a ≤ clip x a b := le_sup_right

lemma clip_le_anchor (x : X) (h : a ≤ b) : clip x a b ≤ anchor b :=
  sup_le inf_le_right (anchor_mono h)

lemma inCap_clip (x : X) (h : a ≤ b) : InCap a b (clip x a b) :=
  ⟨anchor_le_clip .., clip_le_anchor _ h⟩

lemma clip_of_le (x : X) (h : b ≤ a) : clip x a b = anchor a :=
  sup_eq_right.mpr (inf_le_right.trans (anchor_mono h))

@[simp] lemma capped_clip (x : X) (a b : ℝ) : Capped (clip x a b) := by
  rcases le_total a b with h | h
  · exact (inCap_clip _ h).capped
  · rw [clip_of_le _ h]; exact capped_anchor _

lemma InCap.clip_eq (h : InCap a b x) : clip x a b = x := by
  rw [clip, inf_eq_left.mpr h.2, sup_eq_left.mpr h.1]

lemma shift_clip (x : X) (a b s : ℝ) :
    shift (clip x a b) s = clip (shift x s) (a + s) (b + s) := by
  rw [clip, shift_sup, shift_inf, shift_anchor, shift_anchor, clip]

lemma gap_clip_le (x y : X) (a b : ℝ) : gap (clip x a b) (clip y a b) ≤ gap x y :=
  (gap_sup_right_le ..).trans (gap_inf_right_le ..)

lemma d1_clip_le (x y : X) (a b : ℝ) : d1 (clip x a b) (clip y a b) ≤ d1 x y :=
  (d1_sup_right_le ..).trans (d1_inf_right_le ..)

lemma len_clip (x : X) (h : a ≤ b) :
    len (clip x a b) = len (anchor a : X) + len (x ⊓ anchor b) - len (x ⊓ anchor a) := by
  have H := len_val (x ⊓ anchor b) (anchor a)
  rw [inf_assoc, inf_eq_right.mpr (anchor_mono h)] at H
  unfold clip
  linarith

variable [IsModularLattice X]

lemma clip_eq_inf (x : X) (h : a ≤ b) :
    clip x a b = (x ⊔ anchor a) ⊓ anchor b := by
  rw [sup_comm x, sup_inf_assoc_of_le _ (anchor_mono h), sup_comm, clip]

lemma clip_inf_anchor (x : X) (ha : a ≤ s) (hb : s ≤ b) :
    clip x a b ⊓ anchor s = clip x a s := by
  rw [clip_eq_inf _ (ha.trans hb), inf_assoc, inf_eq_right.mpr (anchor_mono hb), clip_eq_inf _ ha]

omit [IsModularLattice X] in
lemma clip_sup_anchor (x : X) (ha : a ≤ s) :
    clip x a b ⊔ anchor s = clip x s b := by
  rw [clip, sup_assoc, sup_eq_right.mpr (anchor_mono ha), clip]

lemma clip_clip (x : X) (ha : a ≤ s) (hb : t ≤ b) :
    clip (clip x a b) s t = clip x s t := by
  rcases le_total t s with h | h
  · rw [clip_of_le _ h, clip_of_le _ h]
  · rw [clip, clip_inf_anchor _ (ha.trans h) hb, clip_sup_anchor _ ha]

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT
open scoped unitInterval
export Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT (chord)

/-- Norm in a pointed metric space. -/
def size {X : Type*} [Dist X] [Zero X] (x : X) : ℝ := dist x 0

/-- Polarization. -/
def pair {X : Type*} [Dist X] [Zero X] (x y : X) : ℝ :=
  (size x ^ 2 + size y ^ 2 - dist x y ^ 2) / 2

/-- Complete pointed CAT(0) space. -/
class Cat (X : Type*) extends MetricSpace X, Zero X where
  comparison : Space X
  complete : CompleteSpace X

instance catComparison {X : Type*} [Cat X] : Space X := (inferInstance : Cat X).comparison
instance catComplete {X : Type*} [Cat X] : CompleteSpace X := (inferInstance : Cat X).complete

def halfChord {X : Type*} [MetricSpace X] [Space X] (x y : X) : X :=
  chord x y ⟨1 / 2, by constructor <;> norm_num⟩

class Dil (X : Type*) where
  dil : ℝ → X → X
export Dil (dil)

/-- CAT(0) cone via dilations; convention always sending negative factors to 0. -/
class Cone (X : Type*) extends Cat X, Dil X where
  dil_nonpos {t} (ht : t ≤ 0) (x : X) : dil t x = 0
  dil_one (x : X) : dil 1 x = x
  dil_mul {t s} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : X) : dil (t * s) x = dil t (dil s x)
  dist_dil {t} (ht : 0 ≤ t) (x y : X) : dist (dil t x) (dil t y) = t * dist x y
  dist_dil_self {t s} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : X) :
    dist (dil t x) (dil s x) = |t - s| * size x

namespace Cone
export Dil (dil)
end Cone
export Cone (dil_nonpos dil_one dil_mul dist_dil dist_dil_self)

/-- Cone vector sum. Not generally associative! -/
def cadd {X : Type*} [Cone X] (x y : X) : X := dil 2 (halfChord x y)

/-- With a designated axis, possibly degenerate (zero rate). -/
class Axial (X : Type*) extends Cat X, Axis X where
  dist_sq_shift (x y : X) (s : ℝ) :
    dist (shift x s) y ^ 2 = dist x y ^ 2 + 2 * s * (len x - len y) + rate * s ^ 2
export Axial (dist_sq_shift)

class AxialCone (X : Type*) extends Cone X, Axial X

class WBT (X : Type*) extends Axial X, ShiftLat X where
  dist_sq_sort (x y z w : X) :
    dist (x ⊓ y) (z ⊓ w) ^ 2 + dist (x ⊔ y) (z ⊔ w) ^ 2 ≤
    dist x z ^ 2 + dist y w ^ 2
export WBT (dist_sq_sort)

/-- Tight part, closure of points lying between anchors. -/
def tightSet (X : Type*) [WBT X] : Set X := closure {x | Capped x}
def Tight {X : Type*} [WBT X] (x : X) : Prop := x ∈ tightSet X

/-- Complete BT lattice. -/
class BT (X : Type*) extends WBT X where
  tight : ∀ x : X, Tight x

/-- Weak BT with cone structure. -/
class WBTCone (X : Type*) extends WBT X, AxialCone X where
  dil_mono (t : ℝ) : Monotone (dil t : X → X)
export WBTCone (dil_mono)

class BTCone (X : Type*) extends BT X, WBTCone X

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open MeasureTheory Filter Set
open scoped Topology

/-- Centered tail rank. -/
def tailLen {L : Type*} [RankLat L] (f : ℝ → L) (t : ℝ) : ℝ :=
  len (f t) - if t ≤ 0 then total L else 0

/-- Decreasing left continuous family with integrable second moment. -/
structure IsFil {L : Type*} [RankLat L] (f : ℝ → L) : Prop where
  anti : Antitone f
  left (t : ℝ) : ContinuousWithinAt f (Iic t) t
  tail : Integrable (fun t => (1 + |t|) * tailLen f t) volume

universe u

/-- Presentation as filtrations (with integrable second moment) on a rank lattice,
respecting length, order, zero, shifts and dilations. `ind` provides indicator flags,
i.e., scores 1 on the object and 0 otherwise. -/
class Flags (X : Type u) extends BTCone X where
  Obj : Type u
  [rankLat : RankLat Obj]
  cut : X → ℝ → Obj
  ind : Obj → X
  isFil_cut (x : X) : IsFil (cut x)
  exists_cut (f : ℝ → Obj) : IsFil f → ∃ x, cut x = f
  le_iff_cut {x y : X} : x ≤ y ↔ ∀ t, cut x t ≤ cut y t
  len_eq_cut (x : X) : len x = ∫ t, tailLen (cut x) t
  cut_zero (t : ℝ) : cut (0 : X) t = if t ≤ 0 then ⊤ else ⊥
  cut_shift (x : X) (s t : ℝ) : cut (shift x s) t = cut x (t - s)
  cut_dil {s : ℝ} (h : 0 < s) (x : X) (t : ℝ) : cut (dil s x) t = cut x (t / s)
  cut_ind (U : Obj) (t : ℝ) :
    cut (ind U) t = if t ≤ 0 then ⊤ else if t ≤ 1 then U else ⊥

instance flagsRankLat (X : Type u) [Flags X] : RankLat (Flags.Obj X) :=
  (inferInstance : Flags X).rankLat
export Flags (Obj cut ind isFil_cut exists_cut le_iff_cut len_eq_cut
  cut_zero cut_shift cut_dil cut_ind)

/-- Unique filtration with given levels, if any (0 otherwise). -/
def assemble (X : Type*) [Flags X] (f : ℝ → Obj X) : X := by
  classical
  exact if h : IsFil f then (exists_cut f h).choose else 0

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open MeasureTheory

universe u

/-- Proof part of `Flags`, given prospective object lattice, cuts and indicators. -/
structure ReadsCuts {X L : Type u} [BTCone X] [RankLat L]
    (cut : X → ℝ → L) (ind : L → X) : Prop where
  isFil_cut (x : X) : IsFil (cut x)
  exists_cut (f : ℝ → L) : IsFil f → ∃ x, cut x = f
  le_iff_cut {x y : X} : x ≤ y ↔ ∀ t, cut x t ≤ cut y t
  len_eq_cut (x : X) : len x = ∫ t, tailLen (cut x) t
  cut_zero (t : ℝ) : cut (0 : X) t = if t ≤ 0 then ⊤ else ⊥
  cut_shift (x : X) (s t : ℝ) : cut (shift x s) t = cut x (t - s)
  cut_dil {s : ℝ} (h : 0 < s) (x : X) (t : ℝ) : cut (dil s x) t = cut x (t / s)
  cut_ind (U : L) (t : ℝ) :
    cut (ind U) t = if t ≤ 0 then ⊤ else if t ≤ 1 then U else ⊥

abbrev ReadsCuts.toFlags {X L : Type u} [BTCone X] [RankLat L]
    {cuts : X → ℝ → L} {embed : L → X} (h : ReadsCuts cuts embed) : Flags X where
  Obj := L
  cut := cuts
  ind := embed
  isFil_cut := h.isFil_cut
  exists_cut := h.exists_cut
  le_iff_cut := h.le_iff_cut
  len_eq_cut := h.len_eq_cut
  cut_zero := h.cut_zero
  cut_shift := h.cut_shift
  cut_dil := h.cut_dil
  cut_ind := h.cut_ind

/-- Intrinsic condition for indicators (in particular they attain the upper
bound on squared norm in terms of length on the unit interval). -/
def IsInd {X : Type*} [BTCone X] (x : X) : Prop :=
  0 ≤ x ∧ x ≤ anchor 1 ∧ size x ^ 2 = len x

/-- Wrapped indicator subset (carries d1 as dist, not induced d2). -/
structure IndicatorObj (X : Type*) [BTCone X] where
  val : X
  good : IsInd val

/-- Every BT cone admits a flag presentation on its indicators. -/
class RecognitionAPI : Prop where
  recognize (X : Type u) [BTCone X] :
    ∃ (_ : RankLat (IndicatorObj X)) (c : X → ℝ → IndicatorObj X),
      ReadsCuts c IndicatorObj.val

instance [RecognitionAPI.{u}] (X : Type u) [BTCone X] : RankLat (IndicatorObj X) :=
  (RecognitionAPI.recognize X).choose

/-- To be used to build `Flags` instances on concrete types.
**Do not** locally mark this as a blanket instance. -/
abbrev recognized [RecognitionAPI.{u}] (X : Type u) [BTCone X] : Flags X :=
  (RecognitionAPI.recognize X).choose_spec.choose_spec.toFlags

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT
open scoped unitInterval Topology

export Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT (cn eq_chord chord_zero chord_one chord_same
  chord_symm dist_chord_left dist_chord_right dist_chord_time dist_chord_tip
  dist_chord_le chord_convexComb chord_chord_tip continuous_chord
  halfTime coe_halfTime symm_halfTime Geoconvex Projects cross cross_le abs_cross_le)

lemma tendsto_op {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (op : A → B → C) (h : Continuous (fun p : A × B => op p.1 p.2))
    {ι : Type*} {l : Filter ι} {f : ι → A} {g : ι → B} {a : A} {b : B}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => op (f i) (g i)) l (𝓝 (op a b)) :=
  (h.tendsto _).comp (hf.prodMk_nhds hg)

lemma continuous_op {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (op : A → B → C) (h : Continuous (fun p : A × B => op p.1 p.2))
    {ι : Type*} [TopologicalSpace ι] {f : ι → A} {g : ι → B}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => op (f i) (g i)) :=
  h.comp (hf.prodMk hg)

variable {X : Type*} [MetricSpace X]

section
variable [Zero X]

lemma dist_origin (x : X) : dist x 0 = size x := rfl
lemma dist_origin_left (x : X) : dist 0 x = size x := dist_comm ..

lemma size_nonneg (x : X) : 0 ≤ size x := dist_nonneg
lemma size_pos {x : X} : 0 < size x ↔ x ≠ 0 := dist_pos
@[simp] lemma size_zero : size (0 : X) = 0 := dist_self _
@[simp] lemma size_eq_zero {x : X} : size x = 0 ↔ x = 0 := dist_eq_zero

lemma size_triangle (x y : X) : size x ≤ dist x y + size y := dist_triangle ..
lemma abs_size_sub (x y : X) : |size x - size y| ≤ dist x y := abs_dist_sub_le ..
lemma dist_le_size_add (x y : X) : dist x y ≤ size x + size y := dist_triangle_right ..

lemma continuous_size : Continuous (size : X → ℝ) :=
  continuous_id.dist continuous_const



lemma pair_eq (x y : X) :
    pair x y = (size x ^ 2 + size y ^ 2 - dist x y ^ 2) / 2 := rfl

lemma dist_sq_eq (x y : X) :
    dist x y ^ 2 = size x ^ 2 + size y ^ 2 - 2 * pair x y := by
  rw [pair]; ring

lemma pair_comm (x y : X) : pair x y = pair y x := by
  rw [pair, pair, add_comm, dist_comm]

@[simp] lemma pair_self (x : X) : pair x x = size x ^ 2 := by
  rw [pair, dist_self]; ring

@[simp] lemma pair_zero_right (x : X) : pair x 0 = 0 := by
  rw [pair, size_zero, dist_origin]; ring

@[simp] lemma pair_zero_left (x : X) : pair 0 x = 0 := by rw [pair_comm, pair_zero_right]

lemma pair_le (x y : X) : pair x y ≤ size x * size y := by
  have h := sq_le_sq' (abs_le.mp (abs_size_sub x y)).1 (abs_le.mp (abs_size_sub x y)).2
  rw [pair]; linarith

lemma abs_pair_le (x y : X) : |pair x y| ≤ size x * size y := by
  refine abs_le.mpr ⟨?_, pair_le ..⟩
  have h := pow_le_pow_left₀ dist_nonneg (dist_le_size_add x y) 2
  rw [pair]; linarith

lemma eq_of_pair {x y : X} (hx : size x ^ 2 ≤ pair x y) (hy : size y ^ 2 ≤ pair x y) :
    x = y := by
  apply dist_le_zero.mp
  apply le_of_sq_le_sq _ le_rfl
  rw [dist_sq_eq]; linarith

lemma pair_ext {x y : X} (h : ∀ z, pair x z = pair y z) : x = y := by
  apply eq_of_pair
  · rw [pair_comm, ← h, pair_self]
  · rw [h, pair_self]

lemma continuous_pair : Continuous (fun p : X × X => pair p.1 p.2) := by
  unfold pair
  have h1 : Continuous (fun p : X × X => size p.1) := continuous_size.comp continuous_fst
  have h2 : Continuous (fun p : X × X => size p.2) := continuous_size.comp continuous_snd
  have hd : Continuous (fun p : X × X => dist p.1 p.2) := continuous_dist
  exact (((h1.pow 2).add (h2.pow 2)).sub (hd.pow 2)).div_const 2



lemma cross_eq (x y z w : X) :
    cross x y z w = pair x z + pair y w - pair y z - pair x w := by
  rw [cross]; simp only [pair]; ring

lemma pair_sub_eq (x y z : X) : pair x z - pair y z = cross x y z 0 := by
  rw [cross_eq]; simp

variable [Space X]

lemma four_point (x y z w : X) :
    pair x z + pair y w - pair y z - pair x w ≤ dist x y * dist z w := by
  rw [← cross_eq]
  exact cross_le ..

lemma abs_pair_sub_left (x y z : X) :
    |pair x z - pair y z| ≤ dist x y * size z := by
  rw [pair_sub_eq]
  exact abs_cross_le ..

lemma abs_pair_sub_right (x y z : X) :
    |pair x y - pair x z| ≤ size x * dist y z := by
  rw [pair_comm x, pair_comm x, mul_comm]
  exact abs_pair_sub_left ..

lemma size_chord_le (x y : X) (t : I) :
    size (chord x y t) ≤ (1 - (t : ℝ)) * size x + t * size y := by
  simpa only [chord_same, dist_origin] using dist_chord_le x y 0 0 t

lemma size_sq_chord_le (x y : X) (t : I) :
    size (chord x y t) ^ 2 ≤
      (1 - (t : ℝ)) * size x ^ 2 + t * size y ^ 2 -
      (1 - (t : ℝ)) * t * dist x y ^ 2 := by
  simpa only [dist_origin_left] using cn x y t 0

@[simp] lemma size_chord_origin (x : X) (t : I) :
    size (chord 0 x t) = t * size x := by
  rw [size, dist_chord_left, dist_origin_left]

lemma chord_origin_pair_le (x y : X) (t : I) :
    t * pair x y ≤ pair (chord 0 x t) y := by
  have h := cn 0 x t y
  rw [dist_comm y, dist_sq_eq, size_chord_origin, dist_origin, dist_comm y x,
    dist_sq_eq, dist_origin_left] at h
  linarith

end

variable [Space X]

lemma halfChord_eq (x y : X) : halfChord x y = chord x y halfTime := rfl

lemma halfChord_comm (x y : X) : halfChord x y = halfChord y x :=
  chord_halfTime_symm ..

@[simp] lemma halfChord_self (x : X) : halfChord x x = x := chord_same ..

@[simp] lemma dist_halfChord_left (x y : X) : dist (halfChord x y) x = dist x y / 2 := by
  rw [halfChord_eq, dist_chord_left, coe_halfTime]
  ring

@[simp] lemma dist_halfChord_right (x y : X) : dist (halfChord x y) y = dist x y / 2 := by
  rw [halfChord_comm, dist_halfChord_left, dist_comm]

lemma half_cn (x y z : X) : dist z (halfChord x y) ^ 2 ≤
    (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  rw [halfChord_eq]
  refine (cn ..).trans_eq ?_
  rw [coe_halfTime]
  ring

lemma dist_halfChord_le (x y z w : X) :
    dist (halfChord x y) (halfChord z w) ≤ (dist x z + dist y w) / 2 := by
  rw [halfChord_eq, halfChord_eq]
  refine (dist_chord_le ..).trans_eq ?_
  rw [coe_halfTime]
  ring

lemma continuous_halfChord : Continuous (fun p : X × X => halfChord p.1 p.2) :=
  continuous_chord continuous_fst continuous_snd continuous_const



end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter
open scoped Topology unitInterval

variable {X : Type*} [Cone X] {s t : ℝ}

@[simp] lemma dil_zero_left (x : X) : dil 0 x = 0 := dil_nonpos le_rfl x
@[simp] lemma dil_one_eq (x : X) : dil 1 x = x := dil_one x

lemma size_dil (ht : 0 ≤ t) (x : X) : size (dil t x) = t * size x := by
  simpa [abs_of_nonneg ht, dist_origin] using dist_dil_self ht (le_refl 0) x

@[simp] lemma dil_zero (t : ℝ) : dil t (0 : X) = 0 := by
  rcases le_total 0 t with h | h
  · rw [← size_eq_zero, size_dil h, size_zero, mul_zero]
  · exact dil_nonpos h _

@[simp] lemma dil_max_zero (t : ℝ) (x : X) : dil (max t 0) x = dil t x := by
  rcases le_total 0 t with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, dil_zero_left, dil_nonpos h]

lemma dil_dil (ht : 0 ≤ t) (hs : 0 ≤ s) (x : X) : dil t (dil s x) = dil (t * s) x :=
  (dil_mul ht hs x).symm

lemma dil_comm (t s : ℝ) (x : X) : dil t (dil s x) = dil s (dil t x) := by
  rw [← dil_max_zero t, ← dil_max_zero s, ← dil_max_zero s (dil t x),
    ← dil_max_zero t, dil_dil (le_max_right ..) (le_max_right ..),
    dil_dil (le_max_right ..) (le_max_right ..), mul_comm]

lemma inv_dil_dil (ht : 0 < t) (x : X) : dil t⁻¹ (dil t x) = x := by
  rw [dil_dil (inv_nonneg.mpr ht.le) ht.le, inv_mul_cancel₀ ht.ne', dil_one]

lemma dil_inv_dil (ht : 0 < t) (x : X) : dil t (dil t⁻¹ x) = x :=
  (dil_comm ..).trans (inv_dil_dil ht x)

lemma dil_injective (ht : 0 < t) : Function.Injective (dil t : X → X) :=
  Function.LeftInverse.injective (inv_dil_dil ht)

lemma dist_to_dil (ht : 0 ≤ t) (x : X) : dist (dil t x) x = |t - 1| * size x := by
  simpa using dist_dil_self ht zero_le_one x

lemma chord_zero_left (x : X) (t : I) : chord 0 x t = dil t x := by
  symm
  apply eq_chord
  · rw [dist_origin, size_dil t.2.1, dist_origin_left]
  · rw [dist_origin_left, dist_to_dil t.2.1, abs_of_nonpos (sub_nonpos.mpr t.2.2), neg_sub]

lemma chord_zero_right (x : X) (t : I) : chord x 0 t = dil (1 - (t : ℝ)) x := by
  rw [← chord_symm, chord_zero_left, unitInterval.coe_symm_eq]

lemma dil_chord (t : ℝ) (x y : X) (u : I) :
    dil t (chord x y u) = chord (dil t x) (dil t y) u := by
  rcases le_total t 0 with h | h
  · simp [dil_nonpos h]
  · apply eq_chord
    · rw [dist_dil h, dist_dil h, dist_chord_left, mul_left_comm]
    · rw [dist_dil h, dist_dil h, dist_chord_right, mul_left_comm]

lemma dist_dil_all (t : ℝ) (x y : X) :
    dist (dil t x) (dil t y) = max t 0 * dist x y := by
  simpa using dist_dil (le_max_right t 0) x y

lemma dist_dil_self_all (t s : ℝ) (x : X) :
    dist (dil t x) (dil s x) = |max t 0 - max s 0| * size x := by
  simpa using dist_dil_self (le_max_right t 0) (le_max_right s 0) x

lemma continuous_dil : Continuous (fun p : ℝ × X => dil p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let g (q : ℝ × X) := max q.1 0 * dist q.2 p.2 + |max q.1 0 - max p.1 0| * size p.2
  have gc : Continuous g := by
    unfold g
    have h1 : Continuous (fun q : ℝ × X => max q.1 0) := continuous_fst.max continuous_const
    have h2 : Continuous (fun q : ℝ × X => dist q.2 p.2) :=
      continuous_dist.comp (continuous_snd.prodMk continuous_const)
    have h3 : Continuous (fun q : ℝ × X => |max q.1 0 - max p.1 0|) :=
      ((continuous_fst.max continuous_const).sub continuous_const).abs
    exact (h1.mul h2).add (h3.mul continuous_const)
  have gp : g p = 0 := by simp [g]
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun q => dist_nonneg) (fun q => ?_)
    (show Tendsto g (𝓝 p) (𝓝 0) from gp ▸ gc.tendsto p)
  refine (dist_triangle (dil q.1 q.2) (dil q.1 p.2) (dil p.1 p.2)).trans_eq ?_
  rw [dist_dil_all, dist_dil_self_all]



lemma pair_dil (ht : 0 ≤ t) (x y : X) :
    pair (dil t x) (dil t y) = t ^ 2 * pair x y := by
  rw [pair, size_dil ht, size_dil ht, dist_dil ht, pair]
  ring

lemma pair_dil_left (ht : 0 ≤ t) (x y : X) : pair (dil t x) y = t * pair x y := by
  have small {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (a b : X) :
      pair (dil s a) b = s * pair a b := by
    have H (p q : X) : s * pair p q ≤ pair (dil s p) q := by
      simpa only [chord_zero_left] using chord_origin_pair_le p q ⟨s, hs.le, hs'⟩
    refine le_antisymm ?_ (H ..)
    have h := H b (dil s a)
    rw [pair_dil hs.le, pair_comm b, pair_comm b, sq, mul_assoc] at h
    exact le_of_mul_le_mul_left h hs
  rcases ht.eq_or_lt with h | h
  · subst t; simp
  rcases le_total t 1 with h' | h'
  · exact small h h' x y
  · have e := small (inv_pos.mpr h) (inv_le_one_of_one_le₀ h') (dil t x) y
    rw [inv_dil_dil h] at e
    rw [e, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]

lemma pair_dil_right (ht : 0 ≤ t) (x y : X) : pair x (dil t y) = t * pair x y := by
  rw [pair_comm, pair_dil_left ht, pair_comm]

/-- CN equality about the origin (test CN also against twice the chord point). -/
lemma size_sq_chord (x y : X) (t : I) :
    size (chord x y t) ^ 2 =
      (1 - (t : ℝ)) * size x ^ 2 + t * size y ^ 2 -
      (1 - (t : ℝ)) * t * dist x y ^ 2 := by
  refine (size_sq_chord_le ..).antisymm ?_
  have e (m z : X) :
      dist (dil 2 m) z ^ 2 = 2 * dist m z ^ 2 + 2 * size m ^ 2 - size z ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq, size_dil (by norm_num), pair_dil_left (by norm_num)]
    ring
  have h := cn x y t (dil 2 (chord x y t))
  rw [e, e, e, dist_self, dist_chord_left, dist_chord_right] at h
  linarith

lemma pair_chord_left (x y : X) (t : I) :
    pair (chord x y t) x = (1 - (t : ℝ)) * size x ^ 2 + t * pair x y := by
  rw [pair, dist_chord_left, size_sq_chord, pair]; ring

lemma pair_chord_right (x y : X) (t : I) :
    pair (chord x y t) y = (1 - (t : ℝ)) * pair x y + t * size y ^ 2 := by
  rw [pair, dist_chord_right, size_sq_chord, pair]; ring

lemma pair_chord (x y z : X) (t : I) :
    (1 - (t : ℝ)) * pair x z + t * pair y z ≤ pair (chord x y t) z := by
  have h := cn x y t z
  rw [dist_comm z, dist_comm z, dist_comm z] at h
  rw [pair, pair, pair, size_sq_chord]
  linarith

lemma cadd_eq (x y : X) : cadd x y = dil 2 (chord x y halfTime) := rfl

lemma cadd_comm (x y : X) : cadd x y = cadd y x := by rw [cadd, cadd, halfChord_comm]

@[simp] lemma cadd_zero (x : X) : cadd x 0 = x := by
  rw [cadd_eq, chord_zero_right, coe_halfTime, dil_dil (by norm_num) (by norm_num)]
  norm_num

@[simp] lemma zero_cadd (x : X) : cadd 0 x = x := by rw [cadd_comm, cadd_zero]

lemma cadd_self (x : X) : cadd x x = dil 2 x := by rw [cadd, halfChord_self]

lemma dil_cadd (t : ℝ) (x y : X) : dil t (cadd x y) = cadd (dil t x) (dil t y) := by
  rw [cadd_eq, cadd_eq, dil_comm, dil_chord]

lemma continuous_cadd : Continuous (fun p : X × X => cadd p.1 p.2) := by
  change Continuous (fun p : X × X => dil 2 (halfChord p.1 p.2))
  exact continuous_dil.comp ((continuous_const : Continuous fun _ : X × X => (2 : ℝ)).prodMk continuous_halfChord)



lemma dist_cadd_le (x y z w : X) :
    dist (cadd x y) (cadd z w) ≤ dist x z + dist y w := by
  rw [cadd, cadd, dist_dil (by norm_num)]
  linarith [dist_halfChord_le x y z w]

lemma size_sq_cadd (x y : X) :
    size (cadd x y) ^ 2 = size x ^ 2 + size y ^ 2 + 2 * pair x y := by
  rw [cadd_eq, size_dil (by norm_num), mul_pow, size_sq_chord, coe_halfTime, pair]
  ring

/-- Superadditivity; for the equality case see `Flat`. -/
lemma pair_cadd (x y z : X) : pair x z + pair y z ≤ pair (cadd x y) z := by
  have h := pair_chord x y z halfTime
  rw [coe_halfTime] at h
  rw [cadd_eq, pair_dil_left (by norm_num)]
  linarith

lemma pair_cadd_left (x y : X) :
    pair (cadd x y) x = size x ^ 2 + pair x y := by
  rw [cadd_eq, pair_dil_left (by norm_num), pair_chord_left, coe_halfTime]
  ring

lemma pair_cadd_right (x y : X) :
    pair (cadd x y) y = pair x y + size y ^ 2 := by
  rw [cadd_eq, pair_dil_left (by norm_num), pair_chord_right, coe_halfTime]
  ring

@[simp] lemma dist_cadd_left (x y : X) : dist (cadd x y) x = size y := by
  apply (sq_eq_sq₀ dist_nonneg (size_nonneg y)).mp
  rw [dist_sq_eq, size_sq_cadd, pair_cadd_left]
  ring

@[simp] lemma dist_cadd_right (x y : X) : dist (cadd x y) y = size x := by
  rw [cadd_comm, dist_cadd_left]

lemma size_cadd_le (x y : X) : size (cadd x y) ≤ size x + size y := by
  simpa using size_triangle (cadd x y) y

lemma eq_cadd {x y z : X}
    (h : size z ^ 2 + size x ^ 2 + size y ^ 2 + 2 * pair x y ≤
      2 * (pair x z + pair y z)) : z = cadd x y := by
  symm
  apply dist_le_zero.mp
  apply le_of_sq_le_sq _ le_rfl
  rw [dist_sq_eq, size_sq_cadd]
  linarith [pair_cadd x y z]

lemma chord_eq_cadd (x y : X) (t : I) :
    chord x y t = cadd (dil (1 - (t : ℝ)) x) (dil t y) := by
  have ht := unitInterval.nonneg t
  have hs := unitInterval.one_minus_nonneg t
  apply eq_cadd
  rw [size_sq_chord, size_dil hs, size_dil ht, pair_dil_left hs, pair_dil_right ht,
    pair_dil_left hs, pair_dil_left ht, pair_comm x (chord ..), pair_comm y,
    pair_chord_left, pair_chord_right, dist_sq_eq]
  exact le_of_eq (by ring)

lemma dil_add (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) :
    dil (s + t) x = cadd (dil s x) (dil t x) := by
  have h := add_nonneg hs ht
  apply eq_cadd
  rw [size_dil h, size_dil hs, size_dil ht, pair_dil_left hs, pair_dil_right ht,
    pair_dil_left hs, pair_dil_left ht, pair_dil_right h, pair_self]
  exact le_of_eq (by ring)

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter
open scoped Topology unitInterval

section
variable {X : Type*} [Axial X]

lemma size_sq_shift (x : X) (s : ℝ) :
    size (shift x s) ^ 2 = size x ^ 2 + 2 * s * len x + rate X * s ^ 2 := by
  rw [size, dist_sq_shift, len_zero, sub_zero, dist_origin]

lemma size_sq_anchor (t : ℝ) :
    size (anchor t : X) ^ 2 = rate X * t ^ 2 := by
  rw [anchor, size_sq_shift, size_zero, len_zero]
  ring

lemma pair_shift_left (x y : X) (s : ℝ) :
    pair (shift x s) y = pair x y + s * len y := by
  rw [pair, size_sq_shift, dist_sq_shift, pair]
  ring

lemma pair_shift_right (x y : X) (s : ℝ) :
    pair x (shift y s) = pair x y + s * len x := by
  rw [pair_comm, pair_shift_left, pair_comm]

@[simp] lemma pair_anchor (x : X) (s : ℝ) :
    pair x (anchor s) = s * len x := by
  rw [anchor, pair_shift_right, pair_zero_right, zero_add]

@[simp] lemma pair_anchor_left (s : ℝ) (x : X) :
    pair (anchor s) x = s * len x := by rw [pair_comm, pair_anchor]

lemma size_anchor (t : ℝ) :
    size (anchor t : X) = Real.sqrt (rate X) * |t| := by
  apply (sq_eq_sq₀ (size_nonneg _) (by positivity)).mp
  rw [size_sq_anchor, mul_pow, Real.sq_sqrt rate_nonneg, sq_abs]

lemma abs_len_sub (x y : X) :
    |len x - len y| ≤ Real.sqrt (rate X) * dist x y := by
  simpa [size_anchor] using abs_pair_sub_right (anchor 1) x y

lemma abs_len_le (x : X) :
    |len x| ≤ Real.sqrt (rate X) * size x := by
  simpa [dist_origin] using abs_len_sub x 0

lemma axialLen_lipschitz :
    LipschitzWith ⟨_, Real.sqrt_nonneg (rate X)⟩ (len : X → ℝ) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq]
    exact abs_len_sub x y

instance : ContinuousLen X := ⟨axialLen_lipschitz.continuous⟩

lemma dist_sq_shift_right (x y : X) (s : ℝ) :
    dist x (shift y s) ^ 2 = dist x y ^ 2 + 2 * s * (len y - len x) + rate X * s ^ 2 := by
  rw [dist_comm, dist_sq_shift, dist_comm]

lemma dist_sq_shift_both (x y : X) (s t : ℝ) :
    dist (shift x s) (shift y t) ^ 2 =
      dist x y ^ 2 + 2 * (s - t) * (len x - len y) + rate X * (s - t) ^ 2 := by
  rw [dist_sq_shift, dist_sq_shift_right, len_shift]
  ring

@[simp] lemma dist_shift (x y : X) (s : ℝ) :
    dist (shift x s) (shift y s) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp [dist_sq_shift_both]

lemma shift_isometry (s : ℝ) : Isometry (fun x : X => shift x s) :=
  Isometry.of_dist_eq fun x y => dist_shift x y s

lemma dist_shift_left (x y : X) (s : ℝ) : dist (shift x s) y = dist x (shift y (-s)) := by
  rw [← dist_shift _ _ (-s), shift_shift_neg]

lemma dist_shift_self (x : X) (s t : ℝ) :
    dist (shift x s) (shift x t) = Real.sqrt (rate X) * |s - t| := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [dist_sq_shift_both, dist_self, mul_pow, Real.sq_sqrt rate_nonneg, sq_abs]
  ring

lemma dist_to_shift (x : X) (s : ℝ) :
    dist (shift x s) x = Real.sqrt (rate X) * |s| := by
  simpa using dist_shift_self x s 0

lemma dist_anchor (s t : ℝ) :
    dist (anchor s : X) (anchor t) = Real.sqrt (rate X) * |s - t| :=
  dist_shift_self _ _ _

lemma lipschitz_shift :
    LipschitzWith (1 + ⟨_, Real.sqrt_nonneg (rate X)⟩)
      (fun p : X × ℝ => shift p.1 p.2) := by
  refine LipschitzWith.uncurry (f := shift) (fun s => (shift_isometry s).lipschitzWith) ?_
  exact fun x => .of_dist_le_mul fun s t => by rw [dist_shift_self, Real.dist_eq]; exact le_rfl

lemma continuous_shift :
    Continuous (fun p : X × ℝ => shift p.1 p.2) :=
  lipschitz_shift.continuous



lemma continuous_anchor : Continuous (anchor : ℝ → X) := by
  change Continuous (fun t : ℝ => shift (0 : X) t)
  exact continuous_shift.comp ((continuous_const : Continuous fun _ : ℝ => (0 : X)).prodMk continuous_id)

lemma slope_zero {m b : ℝ} (h : ∀ s : ℝ, s * m ≤ b) : m = 0 := by
  by_contra hm
  have := h ((b + 1) / m)
  rw [div_mul_cancel₀ _ hm] at this
  linarith

/-- Length is affine: test CN against every anchor to force a zero slope. -/
lemma len_chord (x y : X) (t : I) :
    len (chord x y t) = (1 - (t : ℝ)) * len x + t * len y := by
  apply Eq.symm
  apply sub_eq_zero.mp
  apply slope_zero (b :=
    (1 - (t : ℝ)) * size x ^ 2 + t * size y ^ 2 - (1 - (t : ℝ)) * t * dist x y ^ 2 -
      size (chord x y t) ^ 2)
  intro s
  have h := cn x y t (shift 0 (s / 2))
  simp only [dist_sq_shift, dist_origin_left, len_zero] at h
  linarith

lemma chord_shift (x y : X) (s t : ℝ) (u : I) :
    chord (shift x s) (shift y t) u =
      shift (chord x y u) ((1 - (u : ℝ)) * s + u * t) := by
  symm
  have h₁ := unitInterval.nonneg u
  have h₂ := unitInterval.one_minus_nonneg u
  apply eq_chord <;> apply le_of_sq_le_sq _ (by positivity) <;>
    rw [dist_sq_shift_both, len_chord, mul_pow, dist_sq_shift_both]
  · rw [dist_chord_left]; exact le_of_eq (by ring)
  · rw [dist_chord_right]; exact le_of_eq (by ring)

lemma shift_chord (x y : X) (t : I) (s : ℝ) :
    shift (chord x y t) s = chord (shift x s) (shift y s) t :=
  (shift_isometry s).map_chord x y t

lemma chord_anchor (s t : ℝ) (u : I) :
    chord (anchor s : X) (anchor t) u = anchor ((1 - (u : ℝ)) * s + u * t) := by
  simpa [anchor] using chord_shift (0 : X) 0 s t u

lemma len_halfChord (x y : X) :
    len (halfChord x y) = (len x + len y) / 2 := by
  rw [halfChord_eq, len_chord, coe_halfTime]
  ring

end

section
variable {X : Type*} [AxialCone X]

lemma len_dil {t : ℝ} (ht : 0 ≤ t) (x : X) : len (dil t x) = t * len x := by
  simpa using pair_dil_left ht x (anchor 1)

lemma dil_shift {t : ℝ} (ht : 0 ≤ t) (x : X) (s : ℝ) :
    dil t (shift x s) = shift (dil t x) (t * s) := by
  apply pair_ext
  intro z
  rw [pair_dil_left ht, pair_shift_left, pair_shift_left, pair_dil_left ht]
  ring

lemma dil_anchor {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    dil t (anchor s : X) = anchor (t * s) := by
  simp [anchor, dil_shift ht]

@[simp] lemma len_cadd (x y : X) : len (cadd x y) = len x + len y := by
  rw [cadd, len_dil (by norm_num), len_halfChord]
  ring

lemma cadd_shift (x y : X) (s t : ℝ) :
    cadd (shift x s) (shift y t) = shift (cadd x y) (s + t) := by
  rw [cadd_eq, chord_shift, dil_shift (by norm_num), cadd_eq, coe_halfTime]
  congr 1
  ring

lemma cadd_shift_left (x y : X) (s : ℝ) : cadd (shift x s) y = shift (cadd x y) s := by
  simpa using cadd_shift x y s 0

lemma cadd_shift_right (x y : X) (s : ℝ) : cadd x (shift y s) = shift (cadd x y) s := by
  simpa using cadd_shift x y 0 s

@[simp] lemma cadd_anchor (x : X) (s : ℝ) : cadd x (anchor s) = shift x s := by
  rw [anchor, cadd_shift_right, cadd_zero]

@[simp] lemma anchor_cadd (s : ℝ) (x : X) : cadd (anchor s) x = shift x s := by
  rw [cadd_comm, cadd_anchor]

end
end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Set Filter
open scoped Topology unitInterval

section
variable {X : Type*} [WBT X] {x y z w : X}

lemma dist_sq_cut (x y z : X) :
    dist (x ⊓ z) (y ⊓ z) ^ 2 + dist (x ⊔ z) (y ⊔ z) ^ 2 ≤ dist x y ^ 2 := by
  simpa using dist_sq_sort x z y z

instance : SortMetric X where
  dist_sq_chain {x y z} hx hy := by
    simpa only [inf_of_le_left hx, sup_of_le_right hx, inf_of_le_right hy, sup_of_le_left hy]
      using dist_sq_cut x z y
  dist_inf_right_le x y z :=
    le_of_sq_le_sq
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (dist_sq_cut x y z)) dist_nonneg
  dist_sup_right_le x y z :=
    le_of_sq_le_sq
      ((le_add_of_nonneg_left (sq_nonneg _)).trans (dist_sq_cut x y z)) dist_nonneg

instance : TopologicalLattice X := SortMetric.topo
instance : OrderClosedTopology X := SortMetric.closed
instance : SupConvergenceClass X := SortMetric.supConvergence
instance : InfConvergenceClass X := SortMetric.infConvergence

/-- Choice of joins and meets, if needed. -/
abbrev WBT.cond (X : Type*) [WBT X] : ConditionallyCompleteLattice X :=
  letI : Nonempty X := ⟨0⟩
  SortMetric.cond

lemma cross_nonneg (hx : x ≤ y) (hz : z ≤ w) : 0 ≤ cross x y z w := by
  have h := dist_sq_sort x y w z
  rw [inf_eq_left.mpr hx, sup_eq_right.mpr hx,
    inf_eq_right.mpr hz, sup_eq_left.mpr hz] at h
  unfold Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT.cross
  linarith

lemma pair_mono_diff (hx : x ≤ y) (hz : z ≤ w) :
    pair y z - pair x z ≤ pair y w - pair x w := by
  have h := cross_nonneg hx hz
  rw [cross_eq] at h
  linarith

lemma pair_mono_left (hx : x ≤ y) (hz : 0 ≤ z) : pair x z ≤ pair y z := by
  have h := pair_mono_diff hx hz
  simp only [pair_zero_right, sub_self, sub_nonneg] at h
  exact h

lemma pair_mono_right (hx : 0 ≤ x) (hy : y ≤ z) : pair x y ≤ pair x z := by
  rw [pair_comm, pair_comm x]
  exact pair_mono_left hy hx

lemma pair_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ pair x y := by
  simpa using pair_mono_left hx hy

lemma dist_inf_eq_sup (x y : X) : dist (x ⊓ y) x = dist y (x ⊔ y) := by
  apply le_antisymm
  · simpa using dist_inf_left_le x y (x ⊔ y)
  · simpa only [sup_eq_right.mpr (inf_le_right (a := x))] using dist_sup_right_le (x ⊓ y) x y

lemma dist_inf_eq_sup' (x y : X) : dist (x ⊓ y) y = dist x (x ⊔ y) := by
  rw [inf_comm, dist_inf_eq_sup, sup_comm]

/-- A pair and its sort form a rectangle (diagonals in the two orders).
We have equal opposite sides; squared diagonals at least sum of squared sides
(by sorting). So quadrilateral inequality must be exact. Use its proof by CN
to also get the common midpoint. -/
private lemma rectangle (x y : X) :
    dist x y ^ 2 = dist (x ⊓ y) x ^ 2 + dist x (x ⊔ y) ^ 2 ∧
    dist (x ⊓ y) (x ⊔ y) ^ 2 = dist x y ^ 2 ∧
    halfChord (x ⊓ y) (x ⊔ y) = halfChord x y := by
  have h := dist_sq_cut y x x
  rw [inf_comm, sup_comm, inf_idem, sup_idem, dist_comm (x ⊔ y), dist_comm y x] at h
  have h' := dist_sq_chain (show x ⊓ y ≤ x from inf_le_left)
    (show x ≤ x ⊔ y from le_sup_left)
  have p := half_cn x y (halfChord (x ⊓ y) (x ⊔ y))
  rw [dist_comm _ x, dist_comm _ y] at p
  have q := half_cn (x ⊓ y) (x ⊔ y) x
  have r := half_cn (x ⊓ y) (x ⊔ y) y
  rw [dist_comm x (x ⊓ y)] at q
  rw [dist_comm y (x ⊓ y), dist_inf_eq_sup', ← dist_inf_eq_sup] at r
  have n := sq_nonneg (dist (halfChord (x ⊓ y) (x ⊔ y)) (halfChord x y))
  refine ⟨?_, ?_, dist_le_zero.mp (le_of_sq_le_sq ?_ le_rfl)⟩ <;> linarith

lemma dist_sq_rectangle (x y : X) :
    dist x y ^ 2 = dist (x ⊓ y) x ^ 2 + dist x (x ⊔ y) ^ 2 :=
  (rectangle x y).1

lemma dist_inf_sup (x y : X) : dist (x ⊓ y) (x ⊔ y) = dist x y :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (rectangle x y).2.1

lemma halfChord_sort (x y : X) : halfChord (x ⊓ y) (x ⊔ y) = halfChord x y :=
  (rectangle x y).2.2

lemma d1_le (x y : X) : d1 x y ≤ Real.sqrt (rate X) * dist x y := by
  rw [d1_eq_sub, ← dist_inf_sup x y, dist_comm]
  exact (le_abs_self _).trans (abs_len_sub ..)

/-- Modularity even without strict length, via the metric. -/
instance : IsModularLattice X where
  sup_inf_le_assoc_of_le {x} y {z} hx := by
    let u := y ⊓ z
    let a := x ⊔ u
    let b := (x ⊔ y) ⊓ z
    have hu : u ≤ a := le_sup_right
    have ha : a ≤ b :=
      sup_le (le_inf le_sup_left hx) (inf_le_inf le_sup_right le_rfl)
    have ay : a ⊔ y = x ⊔ y := by simp [a, u, sup_assoc]
    have h : dist u b ≤ dist u a := calc
      _ ≤ dist y (x ⊔ y) := dist_inf_right_le ..
      _ = dist (u ⊔ y) (a ⊔ y) := by rw [ay, sup_eq_right.mpr (show u ≤ y from inf_le_left)]
      _ ≤ _ := dist_sup_right_le ..
    have e : a = b := by
      refine dist_le_zero.mp (le_of_sq_le_sq ?_ le_rfl)
      linarith [dist_sq_chain hu ha, pow_le_pow_left₀ dist_nonneg h 2]
    exact e.ge

/-! ## Chords -/

private lemma chord_eqn (x y : X) (t : I) :
    (1 - (t : ℝ)) * dist (chord x y t) x ^ 2 + t * dist (chord x y t) y ^ 2 =
    (1 - (t : ℝ)) * t * dist x y ^ 2 := by
  rw [dist_chord_left, dist_chord_right]
  ring

/-- Ordered pairs remain ordered under interpolation — fixed locus of a contraction. -/
lemma chord_mono (hx : x ≤ z) (hy : y ≤ w) (t : I) :
    chord x y t ≤ chord z w t := by
  let a := chord x y t
  let b := chord z w t
  have h := dist_sq_sort a b x z
  have k := dist_sq_sort a b y w
  rw [inf_eq_left.mpr hx, sup_eq_right.mpr hx] at h
  rw [inf_eq_left.mpr hy, sup_eq_right.mpr hy] at k
  have p := mul_le_mul_of_nonneg_left h (unitInterval.one_minus_nonneg t)
  have q := mul_le_mul_of_nonneg_left k (unitInterval.nonneg t)
  refine inf_eq_left.mp (dist_le_zero.mp (le_of_sq_le_sq ?_ le_rfl))
  linarith only [p, q, chord_eqn x y t, chord_eqn z w t,
    cn x y t (a ⊓ b), cn z w t (a ⊔ b), sq_nonneg (dist (a ⊔ b) (chord z w t))]

lemma geoconvex_Iic (x : X) : Geoconvex (Iic x) :=
  fun _ hy _ hz t => (chord_mono hy hz t).trans_eq (chord_same ..)

lemma geoconvex_Ici (x : X) : Geoconvex (Ici x) := by
  intro y hy z hz t
  change x ≤ _
  simpa using chord_mono hy hz t

lemma geoconvex_Icc (x y : X) : Geoconvex (Icc x y) :=
  fun _ hz _ hw t => ⟨geoconvex_Ici x hz.1 hw.1 t, geoconvex_Iic y hz.2 hw.2 t⟩

lemma projects_inf (x y : X) : Projects (Iic y) x (x ⊓ y) := by
  refine ⟨inf_le_right, ?_⟩
  intro z hz
  have h := dist_sq_cut x z y
  rw [inf_eq_left.mpr hz, sup_eq_right.mpr hz, dist_comm (x ⊔ y), ← dist_inf_eq_sup,
    dist_comm (x ⊓ y) x, add_comm] at h
  exact h

lemma projects_sup (x y : X) : Projects (Ici y) x (x ⊔ y) := by
  refine ⟨le_sup_right, ?_⟩
  intro z hz
  have h := dist_sq_cut x z y
  rw [inf_eq_right.mpr hz, sup_eq_left.mpr hz, dist_inf_eq_sup'] at h
  exact h

lemma InCap.chord {a b : ℝ} (hx : InCap a b x) (hy : InCap a b y) (t : I) :
    InCap a b (chord x y t) :=
  geoconvex_Icc _ _ hx hy t

lemma Capped.chord (hx : Capped x) (hy : Capped y) (t : I) :
    Capped (chord x y t) := by
  obtain ⟨_, _, h, k⟩ := hx.common hy
  exact (h.chord k t).capped

lemma dist_sq_le_of_le {s : ℝ} (h : x ≤ y) (hs : y ≤ shift x s) :
    dist x y ^ 2 ≤ s * (len y - len x) := by
  have p := dist_sq_chain h hs
  rw [dist_sq_shift_right, dist_sq_shift_right, dist_self, dist_comm y x] at p
  linarith

lemma dist_sq_cap {a b : ℝ} (hx : InCap a b x) (hy : InCap a b y) :
    dist x y ^ 2 ≤ (b - a) * d1 x y := by
  rw [d1_eq_sub, ← dist_inf_sup]
  exact dist_sq_le_of_le (inf_le_left.trans le_sup_left) ((hx.sup hy).le_shift (hx.inf hy))

/-! ## Tightness -/

lemma Capped.tight (h : Capped x) : Tight x := subset_closure h

@[simp] lemma tight_anchor (t : ℝ) : Tight (anchor t : X) :=
  (capped_anchor t).tight

@[simp] lemma tight_zero : Tight (0 : X) := capped_zero.tight

lemma isClosed_tight : IsClosed {x : X | Tight x} := isClosed_closure

lemma Tight.shift (hx : Tight x) (s : ℝ) : Tight (shift x s) := by
  refine map_mem_closure (f := fun x => Conjectures.Bsd.SeedC03.HeckeWeil.AR.shift x s)
    (continuous_shift.comp (continuous_id.prodMk continuous_const)) hx ?_
  exact fun x h => Capped.shift h s

lemma Tight.inf (hx : Tight x) (hy : Tight y) : Tight (x ⊓ y) := by
  refine map_mem_closure₂ (f := (· ⊓ ·)) ?_ hx hy ?_
  · exact continuous_fst.inf continuous_snd
  · exact fun _ h _ k => Capped.inf h k

lemma Tight.sup (hx : Tight x) (hy : Tight y) : Tight (x ⊔ y) := by
  refine map_mem_closure₂ (f := (· ⊔ ·)) ?_ hx hy ?_
  · exact continuous_fst.sup continuous_snd
  · exact fun _ h _ k => Capped.sup h k

lemma geoconvex_capped : Geoconvex {x : X | Capped x} :=
  fun _ h _ k t => Capped.chord h k t

lemma geoconvex_tight : Geoconvex {x : X | Tight x} := geoconvex_capped.closure

lemma Tight.chord (hx : Tight x) (hy : Tight y) (t : I) : Tight (chord x y t) :=
  geoconvex_tight hx hy t

lemma Tight.of_between (hx : Tight x) (hz : Tight z) (h : x ≤ y) (k : y ≤ z) : Tight y := by
  have h' : Tight (x ⊔ y ⊓ z) := by
    refine map_mem_closure₂ (f := fun a b => a ⊔ y ⊓ b) ?_ hx hz ?_
    · exact continuous_fst.sup (continuous_const.inf continuous_snd)
    · intro a ha b hb
      exact Capped.of_between ha (Capped.sup ha hb) le_sup_left (sup_le_sup le_rfl inf_le_right)
  rwa [inf_eq_left.mpr k, sup_eq_right.mpr h] at h'

lemma dist_clip_le (x y : X) (a b : ℝ) :
    dist (clip x a b) (clip y a b) ≤ dist x y :=
  (dist_sup_right_le ..).trans (dist_inf_right_le ..)

lemma continuous_clip :
    Continuous (fun p : X × ℝ × ℝ => clip p.1 p.2.1 p.2.2) := by
  unfold clip
  exact (continuous_fst.inf
      (continuous_anchor.comp (continuous_snd.comp continuous_snd))).sup
    (continuous_anchor.comp (continuous_fst.comp continuous_snd))



lemma Tight.tendsto_clip (hx : Tight x) :
    Tendsto (fun t => clip x (-t) t) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  filter_upwards [Capped.eventually hy] with t ht
  have d := dist_clip_le x y (-t) t
  rw [ht.clip_eq] at d
  linarith [dist_triangle_right (clip x (-t) t) x y]

lemma Tight.eq_of_d1 (hx : Tight x) (hy : Tight y) (h : d1 x y = 0) : x = y := by
  refine tendsto_nhds_unique hx.tendsto_clip (hy.tendsto_clip.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hab := (neg_nonpos.mpr ht).trans ht
  have g := dist_sq_cap (inCap_clip x hab) (inCap_clip y hab)
  have d : d1 (clip x (-t) t) (clip y (-t) t) = 0 :=
    le_antisymm ((d1_clip_le ..).trans_eq h) (d1_nonneg ..)
  rw [d, mul_zero] at g
  exact (dist_le_zero.mp (le_of_sq_le_sq (by simpa using g) le_rfl)).symm

lemma Tight.eq_of_len (hx : Tight x) (hy : Tight y) (h : x ≤ y) (k : len y ≤ len x) :
    x = y :=
  hx.eq_of_d1 hy ((d1_of_le h).trans (sub_eq_zero.mpr (k.antisymm (len_mono h))))

lemma Tight.le_of_gap (hx : Tight x) (hy : Tight y) (h : gap x y ≤ 0) : x ≤ y :=
  inf_eq_left.mp ((hx.inf hy).eq_of_len hx inf_le_left (sub_nonpos.mp h))

end

@[simp] lemma bt_tight {X : Type*} [BT X] (x : X) : Tight x := BT.tight x

instance {X : Type*} [BT X] : Strict X where
  strictMono_len := fun {x y} h =>
    lt_of_not_ge fun k => h.ne ((bt_tight x).eq_of_len (bt_tight y) h.le k)

/-! ## In a cone -/

section
variable {X : Type*} [WBTCone X] {s : ℝ} {x y z w : X}

def dilIso (hs : 0 < s) : X ≃o X where
  toFun := dil s
  invFun := dil s⁻¹
  left_inv := inv_dil_dil hs
  right_inv := dil_inv_dil hs
  map_rel_iff' := by
    intro x y
    exact ⟨fun h => by simpa [inv_dil_dil hs] using dil_mono s⁻¹ h,
      fun h => dil_mono s h⟩

lemma dil_le_dil_iff (hs : 0 < s) : dil s x ≤ dil s y ↔ x ≤ y :=
  (dilIso hs).le_iff_le

lemma dil_inf (s : ℝ) (x y : X) :
    dil s (x ⊓ y) = dil s x ⊓ dil s y := by
  rcases le_or_gt s 0 with h | h
  · simp [dil_nonpos h]
  · exact (dilIso h).map_inf ..

lemma dil_sup (s : ℝ) (x y : X) :
    dil s (x ⊔ y) = dil s x ⊔ dil s y := by
  rcases le_or_gt s 0 with h | h
  · simp [dil_nonpos h]
  · exact (dilIso h).map_sup ..

lemma dil_clip (hs : 0 ≤ s) (x : X) (a b : ℝ) :
    dil s (clip x a b) = clip (dil s x) (s * a) (s * b) := by
  simp [clip, dil_sup, dil_inf, dil_anchor hs]

lemma gap_dil (hs : 0 ≤ s) (x y : X) :
    gap (dil s x) (dil s y) = s * gap x y := by
  rw [gap_eq, gap_eq, ← dil_inf, len_dil hs, len_dil hs, mul_sub]

lemma d1_dil (hs : 0 ≤ s) (x y : X) :
    d1 (dil s x) (dil s y) = s * d1 x y := by
  simp [d1, gap_dil hs, mul_add]

lemma cadd_sort (x y : X) : cadd (x ⊓ y) (x ⊔ y) = cadd x y := by
  simp only [cadd, halfChord_sort]

lemma cadd_mono (hx : x ≤ z) (hy : y ≤ w) : cadd x y ≤ cadd z w :=
  dil_mono _ (chord_mono hx hy halfTime)

lemma InCap.dil {a b : ℝ} (hx : InCap a b x) (hs : 0 ≤ s) :
    InCap (s * a) (s * b) (dil s x) := by
  unfold InCap
  rw [← dil_anchor hs, ← dil_anchor hs]
  exact ⟨dil_mono s hx.1, dil_mono s hx.2⟩

lemma Capped.dil (hx : Capped x) (s : ℝ) : Capped (dil s x) := by
  rw [← dil_max_zero]
  obtain ⟨_, _, h⟩ := hx.cap
  exact (h.dil (le_max_right ..)).capped

lemma Tight.dil (hx : Tight x) (s : ℝ) : Tight (dil s x) := by
  refine map_mem_closure (f := Conjectures.Bsd.SeedC03.HeckeWeil.AR.dil s)
    (continuous_dil.comp (continuous_const.prodMk continuous_id)) hx ?_
  exact fun _ h => Capped.dil h s

lemma Capped.cadd (hx : Capped x) (hy : Capped y) : Capped (cadd x y) :=
  (hx.chord hy halfTime).dil 2

lemma Tight.cadd (hx : Tight x) (hy : Tight y) : Tight (cadd x y) :=
  (hx.chord hy halfTime).dil 2

/-- Squared norm satisfies the valuation identity. Compare squared norms of
midpoints using the rectangle law. -/
lemma size_sq_sort (x y : X) :
    size (x ⊓ y) ^ 2 + size (x ⊔ y) ^ 2 = size x ^ 2 + size y ^ 2 := by
  have h : chord (x ⊓ y) (x ⊔ y) halfTime = chord x y halfTime := halfChord_sort x y
  have k := congrArg (fun z => size z ^ 2) h
  rw [size_sq_chord, size_sq_chord, coe_halfTime, dist_inf_sup] at k
  linarith

lemma pair_supermod (x y z : X) :
    pair x z + pair y z ≤ pair (x ⊓ y) z + pair (x ⊔ y) z := by
  have h := dist_sq_sort x y z z
  rw [inf_idem, sup_idem] at h
  unfold pair
  linarith [size_sq_sort x y]

lemma cadd_of_disjoint (h : x ⊓ y = 0) : cadd x y = x ⊔ y := by
  rw [← cadd_sort, h, zero_cadd]

lemma pair_of_disjoint (h : x ⊓ y = 0) : pair x y = 0 := by
  have p := size_sq_sort x y
  rw [h, size_zero, ← cadd_of_disjoint h, size_sq_cadd] at p
  linarith

end
end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Set

/-- Equality in the basic concavity estimate. -/
def Rotates {X : Type*} [Cone X] (x y z : X) : Prop :=
  pair (cadd x y) z = pair x z + pair y z

/-- Cone-flat, not necessarily closed. -/
structure ConeFlat {X : Type*} [Cone X] (S : Set X) : Prop where
  zero_mem : 0 ∈ S
  dil_mem {x} : x ∈ S → ∀ t, dil t x ∈ S
  cadd_mem {x y} : x ∈ S → y ∈ S → cadd x y ∈ S
  linear {x y z} : x ∈ S → y ∈ S → z ∈ S → pair (cadd x y) z = pair x z + pair y z

def MaxFlat {X : Type*} [Cone X] (S : Set X) : Prop := Maximal ConeFlat S

/-- Combination set intended to give the positive hull in case of linear extension. -/
def coneJoin {X : Type*} [Cone X] (S : Set X) (z : X) : Set X :=
  {p | ∃ x ∈ S, ∃ t : ℝ, 0 ≤ t ∧ p = cadd x (dil t z)}

section
variable {X : Type*} [Cone X] {S : Set X} {x y z : X}

lemma Rotates.swap (h : Rotates x y z) : Rotates y x z := by
  rw [Rotates, cadd_comm, h, add_comm]

/-- Associativity: expand to bound squared distance. Key: when pairing
`(x+y)+z` with `x+(y+z)`, expand the first sum into three terms and then
retain `pair x (y+z)` when expanding the second. -/
lemma Rotates.assoc (h : Rotates x y z) :
    cadd (cadd x y) z = cadd x (cadd y z) := by
  symm
  apply eq_cadd
  rw [size_sq_cadd, size_sq_cadd, size_sq_cadd, h]
  have p := pair_cadd x (cadd y z) y
  have q := pair_cadd x (cadd y z) z
  rw [pair_cadd_left, pair_comm (cadd x _) y] at p
  rw [pair_cadd_right, pair_comm (cadd x _) z] at q
  have e := pair_cadd x y (cadd x (cadd y z))
  rw [pair_comm x, pair_cadd_left] at e
  linarith

/-- Rotation: compare squared norms after reassociating. -/
lemma Rotates.cycle (h : Rotates x y z) : Rotates y z x := by
  have e := congrArg (fun p => size p ^ 2) h.assoc
  rw [size_sq_cadd, size_sq_cadd, size_sq_cadd, size_sq_cadd, h] at e
  rw [Rotates, pair_comm _ x, pair_comm y x, pair_comm z x]
  linarith

lemma Rotates.dil (h : Rotates x y z) (t : ℝ) : Rotates x y (dil t z) := by
  rcases le_total t 0 with ht | ht
  · simp [Rotates, dil_nonpos ht]
  rw [Rotates, pair_dil_right ht, pair_dil_right ht, pair_dil_right ht, h, mul_add]

lemma rotates_self (x z : X) : Rotates x x z := by
  rw [Rotates, cadd_self, pair_dil_left (by norm_num)]
  ring

lemma rotates_dil (x z : X) (s t : ℝ) : Rotates (dil s x) (dil t x) z :=
  (((rotates_self x z).cycle.dil s).cycle.dil t).cycle

lemma move_cadd (h : Rotates x y z) : cadd (cadd x z) y = cadd (cadd x y) z := by
  rw [h.assoc, h.swap.cycle.assoc, cadd_comm z y]

lemma add_shear (h : Rotates x y z) (t : ℝ) : Rotates (cadd x (dil t z)) y z := by
  have r (w : X) : Rotates w (dil t z) z :=
    (((rotates_self z w).cycle.dil t).cycle)
  rw [Rotates, move_cadd (h.dil t), r, r, h]; ring

lemma pair_shear (h : Rotates x y z) (s t : ℝ) :
    pair (cadd x (dil s z)) (cadd y (dil t z)) =
    pair x y + pair (dil s z) y + pair x (dil t z) + pair (dil s z) (dil t z) := by
  rw [pair_comm, ((add_shear h s).dil t).cycle, pair_comm y,
    pair_comm (dil t z), (h.dil s).swap.cycle,
    (rotates_dil z x s t).cycle.cycle]
  ring

lemma sum_shear (h : Rotates x y z) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cadd (cadd x (dil s z)) (cadd y (dil t z)) = cadd (cadd x y) (dil (s + t) z) := by
  rw [← ((add_shear h s).dil t).assoc, move_cadd (h.dil s), dil_add hs ht,
    (rotates_dil z (cadd x y) s t).cycle.cycle.assoc]

lemma subset_coneJoin (S : Set X) (z : X) : S ⊆ coneJoin S z :=
  fun x hx => ⟨x, hx, 0, le_rfl, by simp⟩

lemma mem_coneJoin (h : (0 : X) ∈ S) (z : X) : z ∈ coneJoin S z :=
  ⟨0, h, 1, zero_le_one, by simp⟩

/-- Can enlarge a flat by any point whose pairing is linear on the flat. -/
lemma ConeFlat.extend (h : ConeFlat S) (hz : ∀ x ∈ S, ∀ y ∈ S, Rotates x y z) :
    ConeFlat (coneJoin S z) where
  zero_mem := subset_coneJoin _ _ h.zero_mem
  dil_mem := by
    rintro _ ⟨x, hx, s, hs, rfl⟩ t
    rcases le_total t 0 with ht | ht
    · rw [dil_nonpos ht]
      exact subset_coneJoin _ _ h.zero_mem
    exact ⟨_, h.dil_mem hx t, t * s, mul_nonneg ht hs, by rw [dil_cadd, dil_dil ht hs]⟩
  cadd_mem := by
    rintro _ _ ⟨x, hx, s, hs, rfl⟩ ⟨y, hy, t, ht, rfl⟩
    exact ⟨_, h.cadd_mem hx hy, s + t, add_nonneg hs ht, sum_shear (hz x hx y hy) hs ht⟩
  linear := by
    rintro _ _ _ ⟨x, hx, s, hs, rfl⟩ ⟨y, hy, t, ht, rfl⟩ ⟨w, hw, u, hu, rfl⟩
    rw [sum_shear (hz x hx y hy) hs ht,
      pair_shear (hz _ (h.cadd_mem hx hy) w hw),
      pair_shear (hz _ hx w hw), pair_shear (hz _ hy w hw),
      h.linear hx hy hw, (hz x hx y hy).dil u]
    simp only [pair_dil_left (add_nonneg hs ht), pair_dil_left hs, pair_dil_left ht]
    ring

lemma ConeFlat.rotates (h : ConeFlat S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    Rotates x y z := h.linear hx hy hz

lemma ConeFlat.geoconvex (h : ConeFlat S) : Geoconvex S := by
  intro x hx y hy t
  rw [chord_eq_cadd]
  exact h.cadd_mem (h.dil_mem hx _) (h.dil_mem hy _)

lemma ConeFlat.exists_max (h : ConeFlat S) : ∃ T, S ⊆ T ∧ MaxFlat T := by
  refine zorn_subset_nonempty {S : Set X | ConeFlat S} ?_ S h
  intro c hc hdir hne
  change ∀ ⦃S⦄, S ∈ c → ConeFlat S at hc
  refine ⟨⋃₀ c, ?_, fun S hS => subset_sUnion_of_mem hS⟩
  constructor
  · obtain ⟨T, hT⟩ := hne
    exact ⟨T, hT, (hc hT).zero_mem⟩
  · rintro x ⟨T, hT, hx⟩ t
    exact ⟨T, hT, (hc hT).dil_mem hx t⟩
  · rintro x y ⟨T, hT, hx⟩ ⟨U, hU, hy⟩
    obtain ⟨V, hV, i, j⟩ := hdir.directedOn T hT U hU
    exact ⟨V, hV, (hc hV).cadd_mem (i hx) (j hy)⟩
  · rintro x y z ⟨T, hT, hx⟩ ⟨U, hU, hy⟩ ⟨W, hW, hz⟩
    obtain ⟨V, hV, i, j⟩ := hdir.directedOn T hT U hU
    obtain ⟨_, h', k, l⟩ := hdir.directedOn V hV W hW
    exact (hc h').linear (k (i hx)) (k (j hy)) (l hz)

lemma MaxFlat.flat (h : MaxFlat S) : ConeFlat S := h.1

/-- Membership in a maximal flat by testing linearity. -/
lemma MaxFlat.mem (h : MaxFlat S) (hz : ∀ x ∈ S, ∀ y ∈ S, Rotates x y z) : z ∈ S :=
  h.2 (h.flat.extend hz) (subset_coneJoin ..) (mem_coneJoin h.flat.zero_mem z)

lemma MaxFlat.closed (h : MaxFlat S) : IsClosed S := by
  apply isClosed_of_closure_subset
  intro z hz
  refine h.mem fun x hx y hy => ?_
  exact isClosed_eq ((continuous_pair.comp (continuous_const.prodMk continuous_id)))
    (((continuous_pair.comp (continuous_const.prodMk continuous_id))).add ((continuous_pair.comp (continuous_const.prodMk continuous_id))))
    |>.closure_subset_iff.mpr (fun z' hz' => h.flat.linear hx hy hz') hz

lemma coneFlat_zero : ConeFlat ({0} : Set X) where
  zero_mem := rfl
  dil_mem := by rintro _ rfl; simp
  cadd_mem := by rintro _ _ rfl rfl; simp
  linear := by rintro _ _ _ rfl rfl rfl; simp

lemma coneFlat_ray (x : X) : ConeFlat (coneJoin {0} x) :=
  coneFlat_zero.extend (by rintro _ rfl _ rfl; exact rotates_self ..)

lemma coneFlat_pair (x y : X) : ConeFlat (coneJoin (coneJoin {0} x) y) := by
  apply (coneFlat_ray x).extend
  rintro _ ⟨_, rfl, s, _, rfl⟩ _ ⟨_, rfl, t, _, rfl⟩
  rw [zero_cadd, zero_cadd]
  exact rotates_dil ..

lemma exists_maxFlat_pair (x y : X) : ∃ S, MaxFlat S ∧ x ∈ S ∧ y ∈ S := by
  obtain ⟨S, h, hS⟩ := (coneFlat_pair x y).exists_max
  exact ⟨S, hS, h (subset_coneJoin _ _ (mem_coneJoin (S := {0}) rfl x)),
    h (mem_coneJoin (coneFlat_ray x).zero_mem y)⟩

section
variable {Y : Type*} [Cone Y] {f : X → Y} {c : ℝ}
  (hz : f 0 = 0) (hd : ∀ x y, dist (f x) (f y) = c * dist x y)

open scoped unitInterval

include hd in
lemma similarity_chord (x y : X) (t : I) :
    f (chord x y t) = chord (f x) (f y) t := by
  apply eq_chord
  · rw [hd, hd, dist_chord_left, mul_left_comm]
  · rw [hd, hd, dist_chord_right, mul_left_comm]

include hz hd

lemma similarity_size (x : X) : size (f x) = c * size x := by
  simpa [hz, dist_origin] using hd x 0

lemma similarity_pair (x y : X) : pair (f x) (f y) = c ^ 2 * pair x y := by
  rw [pair, similarity_size hz hd, similarity_size hz hd, hd, pair]
  ring

lemma similarity_dil (x : X) (t : ℝ) : f (dil t x) = dil t (f x) := by
  rcases le_or_gt t 0 with h | h
  · rw [dil_nonpos h, dil_nonpos h, hz]
  apply eq_of_pair
  · rw [pair_dil_right h.le, similarity_pair hz hd, pair_dil_left h.le, pair_self,
      similarity_size hz hd, size_dil h.le]
    exact le_of_eq (by ring)
  · rw [pair_dil_right h.le, similarity_pair hz hd, pair_dil_left h.le, pair_self,
      size_dil h.le, similarity_size hz hd]
    exact le_of_eq (by ring)

lemma similarity_cadd (x y : X) : f (cadd x y) = cadd (f x) (f y) := by
  rw [cadd_eq, similarity_dil hz hd, similarity_chord hd, cadd_eq]

lemma ConeFlat.image (h : ConeFlat S) : ConeFlat (f '' S) where
  zero_mem := ⟨0, h.zero_mem, hz⟩
  dil_mem := by
    rintro _ ⟨x, hx, rfl⟩ t
    exact ⟨_, h.dil_mem hx t, similarity_dil hz hd x t⟩
  cadd_mem := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, h.cadd_mem hx hy, similarity_cadd hz hd x y⟩
  linear := by
    rintro _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz', rfl⟩
    rw [← similarity_cadd hz hd, similarity_pair hz hd, similarity_pair hz hd,
      similarity_pair hz hd, h.linear hx hy hz', mul_add]

end

section
variable {B : Type*} [AxialCone B] {T : Set B}

lemma MaxFlat.anchor_mem (h : MaxFlat T) (t : ℝ) : anchor t ∈ T := by
  refine h.mem fun _ _ _ _ => ?_
  simp [Rotates, mul_add]

lemma MaxFlat.shift_mem (h : MaxFlat T) {w} (hw : w ∈ T) (t : ℝ) : shift w t ∈ T := by
  rw [← cadd_anchor]
  exact h.flat.cadd_mem hw (h.anchor_mem t)

end

end

/-! ## The lattice structure -/

variable {X : Type*} [WBTCone X] {S : Set X} {x y z : X}

lemma ConeFlat.pair_sort (h : ConeFlat S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    pair (x ⊓ y) z + pair (x ⊔ y) z = pair x z + pair y z := by
  refine le_antisymm ?_ (pair_supermod ..)
  rw [← h.linear hx hy hz, ← cadd_sort]
  exact pair_cadd ..

/-- By `pair_sort`, pairings with `x ⊓ y` and `x ⊔ y` on the flat have sum
linear on the flat. Thus each of them is already linear (by superadditivity). -/
lemma ConeFlat.roll_sort (h : ConeFlat S) (hx : x ∈ S) (hy : y ∈ S)
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) : Rotates a b (x ⊓ y) ∧ Rotates a b (x ⊔ y) := by
  have e {w} (hw : w ∈ S) :
      pair w (x ⊓ y) + pair w (x ⊔ y) = pair w x + pair w y := by
    rw [pair_comm w, pair_comm w, pair_comm w x, pair_comm w y]
    exact h.pair_sort hx hy hw
  have k := e (h.cadd_mem ha hb)
  rw [h.linear ha hb hx, h.linear ha hb hy] at k
  unfold Rotates
  constructor <;> linarith [e ha, e hb, pair_cadd a b (x ⊓ y), pair_cadd a b (x ⊔ y)]

lemma MaxFlat.inf_mem (h : MaxFlat S) (hx : x ∈ S) (hy : y ∈ S) : x ⊓ y ∈ S :=
  h.mem fun _ ha _ hb => (h.flat.roll_sort hx hy ha hb).1

lemma MaxFlat.sup_mem (h : MaxFlat S) (hx : x ∈ S) (hy : y ∈ S) : x ⊔ y ∈ S :=
  h.mem fun _ ha _ hb => (h.flat.roll_sort hx hy ha hb).2

lemma ConeFlat.cancel (h : ConeFlat S)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hi : x ⊓ z = y ⊓ z) (hs : x ⊔ z = y ⊔ z) : x = y := by
  have e {w} (hw : w ∈ S) : pair x w = pair y w := by
    apply add_right_cancel (b := pair z w)
    rw [← h.pair_sort hx hz hw, hi, hs, h.pair_sort hy hz hw]
  apply eq_of_pair
  · rw [pair_comm, ← e hx, pair_self]
  · rw [e hy, pair_self]

/-- Distributivity criterion, proved directly on a sublattice. -/
lemma distLaw_of_cancel {L : Type*} [Lattice L] [IsModularLattice L] (T : Set L)
    (hi : ∀ ⦃a b⦄, a ∈ T → b ∈ T → a ⊓ b ∈ T)
    (hs : ∀ ⦃a b⦄, a ∈ T → b ∈ T → a ⊔ b ∈ T)
    (hc : ∀ ⦃a b c⦄, a ∈ T → b ∈ T → c ∈ T → a ⊓ c = b ⊓ c → a ⊔ c = b ⊔ c → a = b)
    {a b c} (ha : a ∈ T) (hb : b ∈ T) (hz : c ∈ T) :
    a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c := by
  let u := a ⊓ (b ⊔ c)
  let m := b ⊓ c ⊔ u
  let v := u ⊓ c ⊔ b ⊓ (c ⊔ u)
  have hu : u ∈ T := hi ha (hs hb hz)
  have e : m = v := by
    apply hc (hs (hi hb hz) hu) (hs (hi hu hz) (hi hb (hs hz hu))) hz
    · rw [sup_inf_assoc_of_le _ inf_le_right,
        sup_inf_assoc_of_le _ (show u ⊓ c ≤ c from inf_le_right),
        inf_assoc b (c ⊔ u), inf_eq_right.mpr (show c ≤ c ⊔ u from le_sup_left), sup_comm]
    · have hbcu : c ⊔ u ≤ c ⊔ b := sup_le le_sup_left
        (by rw [sup_comm c b]; exact inf_le_right)
      rw [sup_comm _ c, ← sup_assoc, sup_eq_left.mpr (show b ⊓ c ≤ c from inf_le_right),
        sup_comm _ c, ← sup_assoc, sup_eq_left.mpr (show u ⊓ c ≤ c from inf_le_right),
        ← sup_inf_assoc_of_le _ (show c ≤ c ⊔ u from le_sup_left), inf_eq_right.mpr hbcu]
  refine le_antisymm ?_ (sup_le (inf_le_inf le_rfl le_sup_left)
    (inf_le_inf le_rfl le_sup_right))
  calc
    u ≤ (a ⊓ c ⊔ b) ⊓ a := by
      refine le_inf ((show u ≤ m from le_sup_right).trans ?_) inf_le_left
      rw [e]
      exact sup_le_sup (inf_le_inf inf_le_left le_rfl) inf_le_left
    _ = _ := by rw [sup_inf_assoc_of_le _ inf_le_left, inf_comm b, sup_comm]

lemma MaxFlat.distrib (h : MaxFlat S)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z :=
  distLaw_of_cancel S (fun _ _ => h.inf_mem) (fun _ _ => h.sup_mem)
    (fun _ _ _ => h.flat.cancel) hx hy hz

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter
open scoped unitInterval Topology

section
variable {X : Type*} [ShiftLat X]

lemma call_nonneg (x y : X) (s : ℝ) : 0 ≤ call x y s := gap_nonneg ..

@[simp] lemma call_zero (x y : X) : call x y 0 = gap y x := by rw [call, shift_zero]

lemma call_left (x y : X) (s : ℝ) : call x y s = gap (shift y (-s)) x :=
  gap_shift_right ..

lemma call_sub_rev (x y : X) (s : ℝ) :
    call x y s - call y x (-s) = len y - len x - rate X * s := by
  rw [call, call_left, neg_neg, gap_sub_rev, len_shift]
  ring

lemma call_triangle (x y z : X) (s t : ℝ) :
    call x z (s + t) ≤ call x y s + call y z t := by
  rw [call, shift_add, call, call, add_comm, ← gap_shift y _ t]
  exact gap_triangle ..

lemma call_shift_left (x y : X) (s t : ℝ) :
    call (shift x s) y t = call x y (s + t) := by rw [call, shift_shift, call]

lemma call_shift_right (x y : X) (s t : ℝ) :
    call x (shift y s) t = call x y (t - s) := by
  rw [call, gap_shift_left, shift_shift, call, sub_eq_add_neg]

@[simp] lemma call_shift (x y : X) (s t : ℝ) :
    call (shift x s) (shift y s) t = call x y t := by
  rw [call_shift_left, call_shift_right, add_sub_cancel_left]

lemma call_self_nonneg (x : X) {s : ℝ} (h : 0 ≤ s) : call x x s = 0 :=
  gap_of_le (le_shift x h)

lemma call_self (x : X) (s : ℝ) : call x x s = rate X * max (-s) 0 := by
  rcases le_total 0 s with h | h
  · rw [call_self_nonneg _ h, max_eq_right (neg_nonpos.mpr h), mul_zero]
  · rw [max_eq_left (neg_nonneg.mpr h), call, gap_of_ge (shift_le x h), len_shift]
    ring

lemma antitone_call (x y : X) : Antitone (call x y) :=
  fun _ _ h => gap_anti_right _ (monotone_shift x h)

lemma call_sort (x y z w : X) (s : ℝ) :
    call (x ⊓ y) (z ⊓ w) s + call (x ⊔ y) (z ⊔ w) s ≤ call x z s + call y w s := by
  rw [call, call, shift_inf, shift_sup]
  exact gap_sort ..

lemma gap_distance {L : Type*} [ValLat L] (x y z w : L) :
    |gap x y - gap z w| ≤ d1 x z + d1 y w := by
  unfold d1
  apply abs_le.mpr
  constructor
  · linarith [gap_triangle z x w, gap_triangle x y w, gap_nonneg x z, gap_nonneg w y]
  · linarith [gap_triangle x z y, gap_triangle z w y, gap_nonneg z x, gap_nonneg y w]

lemma call_distance (x y z w : X) (s : ℝ) :
    |call x y s - call z w s| ≤ d1 x z + d1 y w := by
  refine (gap_distance ..).trans_eq ?_
  rw [d1_shift, add_comm]

lemma call_slope (x y : X) (s t : ℝ) :
    |call x y s - call x y t| ≤ rate X * |s - t| := by
  refine (gap_distance ..).trans_eq ?_
  rw [d1_shift_self, d1_self, zero_add]

end

section
variable {X : Type*} [WBT X]

lemma continuous_call : Continuous (fun p : X × X × ℝ => call p.1 p.2.1 p.2.2) := by
  change Continuous (fun p : X × X × ℝ => gap p.2.1 (shift p.1 p.2.2))
  exact continuous_gap_comp (continuous_fst.comp continuous_snd)
    (continuous_shift.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))



lemma gap_chord_le (x y z w : X) (u : I) :
    gap (chord x y u) (chord z w u) ≤ (1 - (u : ℝ)) * gap x z + u * gap y w := by
  have h : chord (x ⊓ z) (y ⊓ w) u ≤ chord x y u ⊓ chord z w u :=
    le_inf (chord_mono inf_le_left inf_le_left u) (chord_mono inf_le_right inf_le_right u)
  rw [gap_eq]
  refine (sub_le_sub le_rfl (len_mono h)).trans_eq ?_
  rw [len_chord, len_chord, gap_eq, gap_eq]
  ring

lemma call_chord_le (x y z w : X) (u : I) (s t : ℝ) :
    call (chord x y u) (chord z w u) ((1 - (u : ℝ)) * s + u * t) ≤
    (1 - (u : ℝ)) * call x z s + u * call y w t := by
  rw [call, ← chord_shift]
  exact gap_chord_le ..

lemma call_chord (x y : X) (u : I) (s : ℝ) :
    call x (chord x y u) (u * s) = u * call x y s := by
  have h₁ := call_chord_le x x x y u 0 s
  have h₂ := call_chord_le x y y y u s 0
  simp only [chord_same, mul_zero, zero_add, add_zero, call_zero, gap_self] at h₁ h₂
  have h := call_triangle x (chord x y u) y (u * s) ((1 - u) * s)
  rw [show u * s + (1 - u) * s = s by ring] at h
  linarith

lemma call_chord' (x y : X) (u : I) (s : ℝ) :
    call (chord x y u) x (u * s) = u * call y x s := by
  have h := call_sub_rev x (chord x y u) (u * -s)
  have h' := call_sub_rev x y (-s)
  rw [call_chord, mul_neg, neg_neg, len_chord] at h
  rw [neg_neg] at h'
  linear_combination (u : ℝ) * h' - h

end

lemma call_dil {X : Type*} [WBTCone X] (x y : X) {u : ℝ} (hu : 0 ≤ u) (s : ℝ) :
    call (dil u x) (dil u y) (u * s) = u * call x y s := by
  rw [call, ← dil_shift hu, gap_dil hu, call]

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open MeasureTheory Set
open scoped ENNReal unitInterval

/-- Scalar transform with strike s. -/
def strike (μ : Measure ℝ) (s : ℝ) : ℝ :=
  ∫ t, max (t - s) 0 ∂μ

/-- Calls encode a distribution, via secant slopes testing tail probabilities.
For fixed mass and first moment, call dominance implies second moment increase
(strict for distinct distributions). -/
class StrikeAPI : Prop where
  strike_ext {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (hμ : Integrable (fun t => t) μ) (hν : Integrable (fun t => t) ν)
      (h : ∀ s, strike μ s = strike ν s) :
    μ = ν
  strike_secant {μ : Measure ℝ} [IsFiniteMeasure μ]
      (hμ : Integrable (fun t => t) μ) {s t : ℝ} (h : s < t) :
    (strike μ s - strike μ t) / (t - s) ∈ Icc (μ.real (Ici t)) (μ.real (Ioi s))
  strike_dominance {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (hμ : Integrable (fun t => t ^ 2) μ) (hν : Integrable (fun t => t ^ 2) ν)
      (h₀ : μ.real univ = ν.real univ) (h₁ : (∫ t, t ∂μ) = ∫ t, t ∂ν)
      (h : ∀ s, strike μ s ≤ strike ν s) :
    μ = ν ∨ (∫ t, t ^ 2 ∂μ) < ∫ t, t ^ 2 ∂ν

export StrikeAPI (strike_ext strike_secant strike_dominance)

section
variable {X : Type*} [WBT X]

/-- Displacement distribution (from `x` to `y`), specified by its calls. -/
def displ (x y : X) : Measure ℝ :=
  Classical.epsilon fun μ => IsFiniteMeasure μ ∧ Integrable (fun t => t) μ ∧
    ∀ s, call x y s = strike μ s

/-- Twice the total area of calls in both directions on positive strikes. -/
def area (x y : X) : ℝ :=
  2 * ∫ s in Ioi 0, call x y s + call y x s

end

/-- Displacement laws, including second moment defect criterion for tightness. -/
class LawTheory (X : Type*) [WBT X] : Prop where
  displ_finite (x y : X) : IsFiniteMeasure (displ x y)
  displ_mass (x y : X) : (displ x y).real univ = rate X
  displ_int (x y : X) : Integrable (fun t => t) (displ x y)
  displ_sq (x y : X) : Integrable (fun t => t ^ 2) (displ x y)
  displ_call (x y : X) (s : ℝ) : strike (displ x y) s = call x y s
  displ_mean (x y : X) : (∫ t, t ∂displ x y) = len y - len x
  displ_abs (x y : X) : (∫ t, |t| ∂displ x y) = d1 x y
  displ_area (x y : X) : (∫ t, t ^ 2 ∂displ x y) = area x y
  integrableOn_call (x y : X) (s : ℝ) : IntegrableOn (call x y) (Ioi s) volume
  area_le (x y : X) : area x y ≤ dist x y ^ 2
  area_eq_iff {x y : X} (hx : Tight x) : area x y = dist x y ^ 2 ↔ Tight y
  displ_self (x : X) : displ x x = ENNReal.ofReal (rate X) • Measure.dirac 0
  displ_rev (x y : X) : (displ x y).map (fun t => -t) = displ y x
  displ_shift_right (x y : X) (s : ℝ) : displ x (shift y s) = (displ x y).map (· + s)
  displ_chord (x y : X) (t : I) : displ x (chord x y t) = (displ x y).map ((t : ℝ) * ·)
  displ_le {x y : X} {s : ℝ} (h : y ≤ shift x s) : ∀ᵐ t ∂displ x y, t ≤ s
  displ_inf (x y : X) (s : ℝ) : displ x (y ⊓ shift x s) = (displ x y).map (min s)
  displ_sup (x y : X) (s : ℝ) : displ x (y ⊔ shift x s) = (displ x y).map (max s)

export LawTheory (displ_mass displ_int displ_sq displ_call displ_mean displ_abs displ_area
  integrableOn_call area_le area_eq_iff displ_self displ_rev displ_shift_right
  displ_chord displ_le displ_inf displ_sup)

instance lawDisplFinite {X : Type*} [WBT X] [LawTheory X] (x y : X) :
    IsFiniteMeasure (displ x y) :=
  LawTheory.displ_finite x y

universe u

/-- Displacement law theory on every WBT space. -/
class DisplAPI : Prop where
  laws (X : Type u) [WBT X] : LawTheory X

instance displAPI_laws (X : Type u) [WBT X] [DisplAPI.{u}] : LawTheory X :=
  DisplAPI.laws X

variable {X : Type*} [WBT X] [LawTheory X] {x y : X}

lemma area_eq (hx : Tight x) (hy : Tight y) : area x y = dist x y ^ 2 :=
  (area_eq_iff hx).mpr hy

lemma area_bt {B : Type*} [BT B] [LawTheory B] (x y : B) : area x y = dist x y ^ 2 :=
  area_eq (bt_tight _) (bt_tight _)

lemma displ_second (hx : Tight x) (hy : Tight y) :
    (∫ t, t ^ 2 ∂displ x y) = dist x y ^ 2 :=
  (displ_area ..).trans (area_eq hx hy)

lemma displ_unique [StrikeAPI] {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun t => t) μ) (h : ∀ s, call x y s = strike μ s) :
    displ x y = μ :=
  strike_ext (displ_int ..) hμ (fun s => (displ_call ..).trans (h s))

lemma tight_iff_second :
    Tight x ↔ (∫ t, t ^ 2 ∂displ 0 x) = size x ^ 2 := by
  rw [displ_area, ← dist_origin_left, area_eq_iff tight_zero]

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Set

variable {X : Type*} [Flags X] {x y : X} {U V : Obj X} {a b t : ℝ}

lemma cut_ext (h : ∀ t, cut x t = cut y t) : x = y :=
  le_antisymm (le_iff_cut.mpr fun t => (h t).le) (le_iff_cut.mpr fun t => (h t).ge)

lemma cut_mono (h : x ≤ y) (t : ℝ) : cut x t ≤ cut y t := le_iff_cut.mp h t

lemma antitone_cut (x : X) : Antitone (cut x) := (isFil_cut x).anti
lemma cut_left (x : X) (t : ℝ) : ContinuousWithinAt (cut x) (Iic t) t :=
  (isFil_cut x).left t

lemma cut_assemble {f : ℝ → Obj X} (hf : IsFil f) : cut (assemble X f) = f := by
  simp only [assemble, dite_eq_left hf]
  exact (exists_cut f hf).choose_spec

@[simp] lemma assemble_cut (x : X) : assemble X (cut x) = x :=
  cut_ext (congrFun (cut_assemble (isFil_cut x)))

lemma cut_anchor (a t : ℝ) :
    cut (anchor a : X) t = if t ≤ a then ⊤ else ⊥ := by
  simp [anchor, cut_shift, cut_zero]

lemma anchor_le_iff : anchor t ≤ x ↔ cut x t = ⊤ := by
  rw [le_iff_cut]
  constructor
  · intro h; simpa [cut_anchor] using h t
  · intro h s
    rw [cut_anchor]
    split
    · exact h.ge.trans (antitone_cut x ‹_›)
    · exact bot_le

lemma le_anchor_iff : x ≤ anchor a ↔ ∀ t, a < t → cut x t = ⊥ := by
  rw [le_iff_cut]
  constructor
  · intro h t ht
    simpa [cut_anchor, not_le.mpr ht] using h t
  · intro h t
    rw [cut_anchor]
    split
    · exact le_top
    · exact (h t (not_le.mp ‹_›)).le

lemma InCap.cut_top (hx : InCap a b x) (ht : t ≤ a) : cut x t = ⊤ :=
  anchor_le_iff.mp ((anchor_mono ht).trans hx.1)

lemma InCap.cut_bot (hx : InCap a b x) (ht : b < t) : cut x t = ⊥ :=
  le_anchor_iff.mp hx.2 _ ht

lemma cut_ind_of_mem (U : Obj X) (ht : 0 < t) (ht' : t ≤ 1) : cut (ind U) t = U := by
  rw [cut_ind, ite_eq_right (not_le.mpr ht), ite_eq_left ht']

@[simp] lemma cut_ind_one (U : Obj X) : cut (ind U) 1 = U :=
  cut_ind_of_mem _ zero_lt_one le_rfl

@[simp] lemma ind_le_ind_iff : ind U ≤ ind V ↔ U ≤ V := by
  constructor
  · intro h; simpa using cut_mono h 1
  · intro h
    rw [le_iff_cut]
    intro t
    rw [cut_ind, cut_ind]
    split_ifs <;> first | exact h | exact le_rfl

lemma ind_mono : Monotone (ind : Obj X → X) :=
  fun _ _ => ind_le_ind_iff.mpr

@[simp] lemma ind_inj : ind U = ind V ↔ U = V := by
  rw [le_antisymm_iff, ind_le_ind_iff, ind_le_ind_iff, ← le_antisymm_iff]

@[simp] lemma ind_bot : ind (⊥ : Obj X) = 0 := by
  apply cut_ext; intro t; simp [cut_ind, cut_zero]

@[simp] lemma ind_top : ind (⊤ : Obj X) = anchor 1 := by
  apply cut_ext; intro t
  rw [cut_ind, cut_anchor]
  rcases le_total t 0 with h | _
  · rw [ite_eq_left h, ite_eq_left (h.trans zero_le_one)]
  · split_ifs <;> first | rfl | exfalso; linarith

lemma ind_nonneg (U : Obj X) : 0 ≤ ind U := by
  rw [← ind_bot, ind_le_ind_iff]
  exact bot_le

lemma ind_le_one (U : Obj X) : ind U ≤ anchor 1 := by
  rw [← ind_top, ind_le_ind_iff]
  exact le_top

lemma inCap_ind (U : Obj X) : InCap 0 1 (ind U) :=
  ⟨by simpa using ind_nonneg U, ind_le_one U⟩

lemma cut_dil_ind (U : Obj X) (s t : ℝ) :
    cut (dil s (ind U)) t = if t ≤ 0 then ⊤ else if t ≤ s then U else ⊥ := by
  rcases le_or_gt s 0 with h | h
  · rw [dil_nonpos h, cut_zero]
    split
    · rfl
    · rw [ite_eq_right (fun k => (show ¬ t ≤ 0 from ‹_›) (k.trans h))]
  · simp [cut_dil h, cut_ind, div_le_iff₀ h]

lemma dil_ind_le (hs : 0 < a) (hx : 0 ≤ x) :
    dil a (ind U) ≤ x ↔ U ≤ cut x a := by
  constructor
  · intro h
    simpa [cut_dil_ind, not_le.mpr hs] using cut_mono h a
  · intro h
    rw [le_iff_cut]
    intro t
    rw [cut_dil_ind]
    split
    · exact (anchor_le_iff.mp ((anchor_nonpos ‹_›).trans hx)).ge
    split
    · exact h.trans (antitone_cut x ‹_›)
    · exact bot_le

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped Topology

/-- Cut calculus for any given flag presentation. In particular, lattice
compatibility, intrinsic indicators, displacement tails, and naturality via the
left zoom formula. -/
class CutTheory (X : Type*) [Flags X] : Prop where
  /- Sufficient condition to construct. -/
  isFil_bounded (f : ℝ → Obj X) (ha : Antitone f)
      (hl : ∀ t, ContinuousWithinAt f (Iic t) t)
      (l u : ℝ) (h₁ : ∀ t ≤ l, f t = ⊤) (h₂ : ∀ t, u < t → f t = ⊥) :
    IsFil f
  /- Regularity and convergence. -/
  countable_cut (x : X) : {t | ¬ ContinuousAt (cut x) t}.Countable
  measurable_cut (x : X) : StronglyMeasurable (cut x)
  tendsto_cut_top (x : X) : Tendsto (cut x) atTop (𝓝 ⊥)
  tendsto_cut_bot (x : X) : Tendsto (cut x) atBot (𝓝 ⊤)
  /- Continuity in the flag at continuity cuts. -/
  continuousAt_cut {x : X} {t : ℝ} (h : ContinuousAt (cut x) t) :
    ContinuousAt (fun p : X × ℝ => cut p.1 p.2) (x, t)
  /- Lattice. -/
  cut_inf (x y : X) (t : ℝ) : cut (x ⊓ y) t = cut x t ⊓ cut y t
  cut_sup (x y : X) (t : ℝ) : cut (x ⊔ y) t = cut x t ⊔ cut y t
  cut_clip (x : X) (a b t : ℝ) :
    cut (clip x a b) t = if t ≤ a then ⊤ else if t ≤ b then cut x t else ⊥
  ind_inf (U V : Obj X) : ind (U ⊓ V) = ind U ⊓ ind V
  ind_sup (U V : Obj X) : ind (U ⊔ V) = ind U ⊔ ind V

  /- Indicators. -/
  len_ind (U : Obj X) : len (ind U) = len U
  size_sq_ind (U : Obj X) : size (ind U) ^ 2 = len U
  pair_ind (U V : Obj X) : pair (ind U) (ind V) = len (U ⊓ V)
  dist_sq_ind (U V : Obj X) : dist (ind U) (ind V) ^ 2 = dist U V
  gap_ind (U V : Obj X) : gap (ind U) (ind V) = gap U V
  continuous_ind : Continuous (ind : Obj X → X)
  isInd_ind (U : Obj X) : IsInd (ind U)
  ind_cut_one {x : X} (hx : IsInd x) : ind (cut x 1) = x

  /- Integrals. -/
  total_obj : total (Obj X) = rate X
  tail_displ (x : X) (t : ℝ) : (displ 0 x).real (Ici t) = len (cut x t)
  integrable_tail (x : X) : Integrable (tailLen (cut x))
  integrable_gap_cut (x y : X) : Integrable (fun t => gap (cut x t) (cut y t))
  integral_gap_cut (x y : X) : (∫ t, gap (cut x t) (cut y t)) = gap x y
  integrable_dist_cut (x y : X) : Integrable (fun t => dist (cut x t) (cut y t))
  integral_dist_cut (x y : X) : (∫ t, dist (cut x t) (cut y t)) = d1 x y
  /-- Indicator recovery via left zoom, useful for naturality of cuts. -/
  tendsto_clip_cut (x : X) (t : ℝ) :
    Tendsto (fun r : ℝ => clip (shift (dil r x) (1 - r * t)) 0 1) atTop (𝓝 (ind (cut x t)))

export CutTheory (isFil_bounded countable_cut measurable_cut tendsto_cut_top tendsto_cut_bot
  continuousAt_cut cut_inf cut_sup cut_clip ind_inf ind_sup len_ind size_sq_ind
  pair_ind dist_sq_ind gap_ind continuous_ind isInd_ind ind_cut_one total_obj tail_displ
  integrable_tail integrable_gap_cut integral_gap_cut integrable_dist_cut
  integral_dist_cut tendsto_clip_cut)

@[simp] lemma cutTheory_len_ind {X : Type*} [Flags X] [CutTheory X] (U : Obj X) :
    len (ind U) = len U := CutTheory.len_ind U
@[simp] lemma cutTheory_size_sq_ind {X : Type*} [Flags X] [CutTheory X] (U : Obj X) :
    size (ind U) ^ 2 = len U := CutTheory.size_sq_ind U

universe u

/-- Cut calculus on all `Flags`. -/
class CutAPI : Prop where
  cuts (X : Type u) [Flags X] : CutTheory X
instance cutAPI_cuts (X : Type u) [Flags X] [CutAPI.{u}] : CutTheory X :=
  CutAPI.cuts X

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Set MeasureTheory Filter
open scoped unitInterval ENNReal

/-- A distributive sublattice of the rank lattice. -/
structure Patch {L : Type*} [RankLat L] (D : Set L) : Prop where
  bot_mem : ⊥ ∈ D
  top_mem : ⊤ ∈ D
  inf_mem {x y} : x ∈ D → y ∈ D → x ⊓ y ∈ D
  sup_mem {x y} : x ∈ D → y ∈ D → x ⊔ y ∈ D
  distrib {x y z} : x ∈ D → y ∈ D → z ∈ D →
    x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)

variable {X : Type*} [Flags X]

/-- Flags taking values in D. -/
def supported (D : Set (Obj X)) : Set X := {x | ∀ t, cut x t ∈ D}

section
variable [CutTheory X] {S : Set X} {x : X}

lemma MaxFlat.patch (h : MaxFlat S) : Patch {U | ind U ∈ S} where
  bot_mem := show ind (⊥ : Obj X) ∈ S from ind_bot (X := X) ▸ h.flat.zero_mem
  top_mem := show ind (⊤ : Obj X) ∈ S from ind_top (X := X) ▸ h.anchor_mem 1
  inf_mem hu hv := by
    simp only [mem_ofPred_eq, ind_inf]
    exact h.inf_mem hu hv
  sup_mem hu hv := by
    simp only [mem_ofPred_eq, ind_sup]
    exact h.sup_mem hu hv
  distrib hu hv hw := by
    apply ind_inj.mp
    simp only [ind_inf, ind_sup]
    exact h.distrib hu hv hw

lemma MaxFlat.cut_mem (h : MaxFlat S) (hx : x ∈ S) (t : ℝ) :
    ind (cut x t) ∈ S :=
  h.closed.mem_of_tendsto (tendsto_clip_cut x t) (.of_forall fun _ =>
    h.sup_mem (h.inf_mem (h.shift_mem (h.flat.dil_mem hx _) _) (h.anchor_mem _))
      (h.anchor_mem _))

end

/-- The event observed for object U (when its indicator belongs to the flat in use). -/
def seen (U : Obj X) : Set (X → ℝ) := {ω | ω (ind U) = 1}

lemma measurableSet_seen (U : Obj X) : MeasurableSet (seen U) :=
  by
    have h : Measurable (fun ω : X → ℝ => ω (ind U)) := measurable_pi_apply (ind U)
    exact h (measurableSet_singleton (1 : ℝ))

/-- Coordinates readable with complements within this flat. -/
def opposables (S : Set X) : Set X := {x ∈ S | ∃ y ∈ S, cadd x y = 0}

/-- Sigma algebra of observations of coordinates having opposites in the flat.
The `ScoreLaw.boolean` property says all these events can be represented, up to
null sets, by `seen` of objects in the patch. -/
abbrev booleanEvents (S : Set X) : MeasurableSpace (X → ℝ) :=
  MeasurableSpace.comap (fun ω (x : opposables S) => ω x) inferInstance

/-- Joint scores at scale c (length units by default, c=1). -/
structure ScoreLaw (S : Set X) (μ : Measure (X → ℝ)) (c : ℝ := 1) : Prop where
  finite : IsFiniteMeasure μ
  mass : μ.real univ = c * rate X
  /- Moments and laws -/
  lp {x} : x ∈ S → MemLp (fun ω => ω x) 2 μ
  integral {x} : x ∈ S → (∫ ω, ω x ∂μ) = c * len x
  integral_mul {x y} : x ∈ S → y ∈ S → (∫ ω, ω x * ω y ∂μ) = c * pair x y
  map_eval {x} : x ∈ S → μ.map (fun ω => ω x) = ENNReal.ofReal c • displ 0 x
  map_diff {x y} : x ∈ S → y ∈ S →
    μ.map (fun ω => ω y - ω x) = ENNReal.ofReal c • displ x y
  /- Arithmetic -/
  ae_zero : ∀ᵐ ω ∂μ, ω 0 = 0
  ae_anchor (t) : ∀ᵐ ω ∂μ, ω (anchor t) = t
  ae_inf {x y} : x ∈ S → y ∈ S → ∀ᵐ ω ∂μ, ω (x ⊓ y) = min (ω x) (ω y)
  ae_sup {x y} : x ∈ S → y ∈ S → ∀ᵐ ω ∂μ, ω (x ⊔ y) = max (ω x) (ω y)
  ae_shift {x} : x ∈ S → ∀ t, ∀ᵐ ω ∂μ, ω (shift x t) = ω x + t
  ae_dil {x} : x ∈ S → ∀ {t : ℝ}, 0 ≤ t → ∀ᵐ ω ∂μ, ω (dil t x) = t * ω x
  ae_cadd {x y} : x ∈ S → y ∈ S → ∀ᵐ ω ∂μ, ω (cadd x y) = ω x + ω y
  ae_chord {x y} : x ∈ S → y ∈ S → ∀ t : I,
    ∀ᵐ ω ∂μ, ω (chord x y t) = (1 - (t : ℝ)) * ω x + t * ω y
  ae_ind {U} : ind U ∈ S → ∀ᵐ ω ∂μ, ω (ind U) = 0 ∨ ω (ind U) = 1
  /- Events -/
  measure_seen {U} : ind U ∈ S → μ.real (seen U) = c * len U
  seen_cut {x} : x ∈ S → ∀ t, seen (cut x t) =ᵐ[μ] {ω | t ≤ ω x}
  seen_bot : seen (⊥ : Obj X) =ᵐ[μ] (∅ : Set _)
  seen_top : seen (⊤ : Obj X) =ᵐ[μ] univ
  seen_inf {U V} : ind U ∈ S → ind V ∈ S → seen (U ⊓ V) =ᵐ[μ] (seen U ∩ seen V : Set _)
  seen_sup {U V} : ind U ∈ S → ind V ∈ S → seen (U ⊔ V) =ᵐ[μ] (seen U ∪ seen V : Set _)
  boolean {A} : MeasurableSet[booleanEvents S] A → ∃ U, ind U ∈ S ∧ seen U =ᵐ[μ] A

/-- Layer integrand for evaluating a function of an object. -/
def layer {X : Type*} [Flags X] (g : Obj X → ℝ) (x : X) (t : ℝ) : ℝ :=
  g (cut x t) - if t ≤ 0 then g ⊤ else 0

/-- Joint score theorem and related compatibilities. -/
class ScoreTheory (X : Type*) [Flags X] : Prop where
  /-- Patch implies flat after metric closure. -/
  patch_flat {D : Set (Obj X)} : Patch D → ConeFlat (supported (closure D))
  /-- Maximal flats carry scores. -/
  scores_scale {S : Set X} : MaxFlat S → ∀ {c}, 0 ≤ c → ∃ μ, ScoreLaw S μ c
  /-- Arbitrary two chains fit a maximal flat. -/
  chains_flat {C D : Set (Obj X)} : IsChain (· ≤ ·) C → IsChain (· ≤ ·) D →
    ∃ S : Set X, MaxFlat S ∧ (∀ U ∈ C, ind U ∈ S) ∧ (∀ U ∈ D, ind U ∈ S)
  /-- Level formula for pairing. -/
  integrable_layer_pair (x y : X) :
    Integrable (layer (fun U => pair (ind U) y) x)
  integral_layer_pair (x y : X) :
    (∫ t, layer (fun U => pair (ind U) y) x t) = pair x y

export ScoreTheory (patch_flat scores_scale chains_flat integrable_layer_pair integral_layer_pair)

universe u
class ScoreAPI : Prop where
  scores (X : Type u) [Flags X] : ScoreTheory X
instance scoreAPI_scores (X : Type u) [Flags X] [ScoreAPI.{u}] : ScoreTheory X :=
  ScoreAPI.scores X

variable [ScoreTheory X] {S : Set X}

lemma MaxFlat.scores (h : MaxFlat S) : ∃ μ, ScoreLaw S μ :=
  scores_scale h zero_le_one

lemma MaxFlat.scores_prob (h : MaxFlat S) (hp : 0 < rate X) :
    ∃ μ, ScoreLaw S μ (rate X)⁻¹ ∧ IsProbabilityMeasure μ := by
  obtain ⟨μ, k⟩ := scores_scale h (inv_nonneg.mpr hp.le)
  have := k.finite
  have u : μ.real univ = 1 := k.mass.trans (inv_mul_cancel₀ hp.ne')
  exact ⟨μ, k, ⟨by simpa using congrArg ENNReal.ofReal u⟩⟩

lemma MaxFlat.of_cuts [CutTheory X] (h : MaxFlat S) {x : X}
    (hx : ∀ t, ind (cut x t) ∈ S) : x ∈ S := by
  exact h.2 (patch_flat h.patch) (fun _ hy t => subset_closure (h.cut_mem hy t))
    (show x ∈ supported _ from fun t => subset_closure (hx t))

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section

namespace Conjectures.Bsd.SeedC03.ShaFiniteness

open Conjectures.Bsd.SeedC03.HeckeWeil.AR
universe u

/-- Witness to existence of a geometry of flags on L. -/
structure HasFlags (L : Type u) [RankLat L] where
  X : Type u
  [cone : BTCone X]
  cut : X → ℝ → L
  ind : L → X
  reads : ReadsCuts cut ind

class FlagTheory : Prop extends CutAPI.{u}, DisplAPI.{u}, ScoreAPI.{u} where
  has (L : Type u) [RankLat L] : Nonempty (HasFlags L)

/-- Type-indexed synonym (delays universe instantiation). Usually it suffices to
assume `[FlagTheory.{u}]` in downstream proofs. -/
class FTh (X : Type u) : Prop where
  theory : FlagTheory.{u}

instance (X : Type u) [FlagTheory.{u}] : FTh X := ⟨inferInstance⟩

variable (L : Type u) [RankLat L] [FTh L]

theorem hasFlags_nonempty : Nonempty (HasFlags L) :=
  (FTh.theory L).has L

/-- The cone of flags on L. `Obj (F L)` is definitionally L. -/
def F : Type u := (hasFlags_nonempty L).some.X

instance : Flags (F L) := by
  letI : BTCone (hasFlags_nonempty L).some.X := (hasFlags_nonempty L).some.cone
  exact (hasFlags_nonempty L).some.reads.toFlags

lemma obj_F : Obj (F L) = L := rfl

lemma rate_F : rate (F L) = total L := by
  let := FTh.theory L
  exact (total_obj (X := F L)).symm

variable {L}

/-- Shorthand `ind (X := F L)`. -/
abbrev indic (U : L) : F L := ind U

end Conjectures.Bsd.SeedC03.ShaFiniteness

open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT

section
variable {L : Type*} [TopologicalSpace L] [Len L] [ContinuousLen L]
lemma Filter.Tendsto.len {ι : Type*} {l : Filter ι} {f : ι → L} {a : L}
    (hf : Tendsto f l (𝓝 a)) :
    Tendsto (fun i => len (f i)) l (𝓝 (len a)) :=
  tendsto_len hf
lemma Continuous.len {ι : Type*} [TopologicalSpace ι] {f : ι → L}
    (hf : Continuous f) : Continuous (fun i => len (f i)) :=
  continuous_len_comp hf
end

section
variable {L : Type*} [TopologicalSpace L] [ValLat L] [ContinuousLen L] [ContinuousInf L]
lemma Filter.Tendsto.gap {ι : Type*} {l : Filter ι} {f g : ι → L} {a b : L}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => gap (f i) (g i)) l (𝓝 (gap a b)) :=
  (continuous_gap.tendsto (a, b)).comp (hf.prodMk_nhds hg)
lemma Continuous.gap {ι : Type*} [TopologicalSpace ι] {f g : ι → L}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => gap (f i) (g i)) :=
  continuous_gap_comp hf hg
lemma Filter.Tendsto.d1 {ι : Type*} {l : Filter ι} {f g : ι → L} {a b : L}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => d1 (f i) (g i)) l (𝓝 (d1 a b)) :=
  (continuous_d1.tendsto (a, b)).comp (hf.prodMk_nhds hg)
lemma Continuous.d1 {ι : Type*} [TopologicalSpace ι] {f g : ι → L}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => d1 (f i) (g i)) :=
  continuous_d1_comp hf hg
end

section
variable {X : Type*} [MetricSpace X] [Zero X]
lemma Filter.Tendsto.size {ι : Type*} {l : Filter ι}
    {f : ι → X} {a : X}
    (hf : Tendsto f l (𝓝 a)) :
    Tendsto (fun i => size (f i)) l (𝓝 (size a)) :=
  (continuous_size.tendsto _).comp hf
end

section
variable {X : Type*} [MetricSpace X] [Zero X]
lemma Continuous.size {ι : Type*} [TopologicalSpace ι]
    {f : ι → X}
    (hf : Continuous f) :
    Continuous (fun i => size (f i)) :=
  continuous_size.comp hf
end

section
variable {X : Type*} [MetricSpace X] [Zero X]
lemma Filter.Tendsto.pair {ι : Type*} {l : Filter ι}
    {f : ι → X} {g : ι → X} {a : X} {b : X}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => pair (f i) (g i)) l (𝓝 (pair a b)) :=
  tendsto_op Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair continuous_pair hf hg
end

section
variable {X : Type*} [MetricSpace X] [Zero X]
lemma Continuous.pair {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {g : ι → X}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => pair (f i) (g i)) :=
  continuous_op Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair continuous_pair hf hg
end

section
variable {X : Type*} [MetricSpace X] [Space X]
lemma Filter.Tendsto.halfChord {ι : Type*} {l : Filter ι}
    {f : ι → X} {g : ι → X} {a : X} {b : X}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => halfChord (f i) (g i)) l (𝓝 (halfChord a b)) :=
  tendsto_op Conjectures.Bsd.SeedC03.HeckeWeil.AR.halfChord continuous_halfChord hf hg
end

section
variable {X : Type*} [MetricSpace X] [Space X]
lemma Continuous.halfChord {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {g : ι → X}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => halfChord (f i) (g i)) :=
  continuous_op Conjectures.Bsd.SeedC03.HeckeWeil.AR.halfChord continuous_halfChord hf hg
end

section
variable {X : Type*} [Cone X]
lemma Filter.Tendsto.dil {ι : Type*} {l : Filter ι}
    {f : ι → ℝ} {g : ι → X} {a : ℝ} {b : X}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => dil (f i) (g i)) l (𝓝 (dil a b)) :=
  tendsto_op Conjectures.Bsd.SeedC03.HeckeWeil.AR.dil continuous_dil hf hg
end

section
variable {X : Type*} [Cone X]
lemma Continuous.dil {ι : Type*} [TopologicalSpace ι]
    {f : ι → ℝ} {g : ι → X}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => dil (f i) (g i)) :=
  continuous_op Conjectures.Bsd.SeedC03.HeckeWeil.AR.dil continuous_dil hf hg
end

section
variable {X : Type*} [Cone X]
lemma Filter.Tendsto.cadd {ι : Type*} {l : Filter ι}
    {f : ι → X} {g : ι → X} {a : X} {b : X}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => cadd (f i) (g i)) l (𝓝 (cadd a b)) :=
  tendsto_op Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd continuous_cadd hf hg
end

section
variable {X : Type*} [Cone X]
lemma Continuous.cadd {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {g : ι → X}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => cadd (f i) (g i)) :=
  continuous_op Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd continuous_cadd hf hg
end

section
variable {X : Type*} [Axial X]
lemma Filter.Tendsto.shift {ι : Type*} {l : Filter ι}
    {f : ι → X} {g : ι → ℝ} {a : X} {b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => shift (f i) (g i)) l (𝓝 (shift a b)) :=
  tendsto_op Conjectures.Bsd.SeedC03.HeckeWeil.AR.shift continuous_shift hf hg
end

section
variable {X : Type*} [Axial X]
lemma Continuous.shift {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {g : ι → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => shift (f i) (g i)) :=
  continuous_op Conjectures.Bsd.SeedC03.HeckeWeil.AR.shift continuous_shift hf hg
end

section
variable {X : Type*} [WBT X]
lemma Filter.Tendsto.clip {ι : Type*} {l : Filter ι}
    {f : ι → X} {g : ι → ℝ} {h : ι → ℝ} {a : X} {b : ℝ} {c : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hh : Tendsto h l (𝓝 c)) :
    Tendsto (fun i => clip (f i) (g i) (h i)) l (𝓝 (clip a b c)) :=
  let hh := (continuous_clip.tendsto _).comp (hf.prodMk_nhds (hg.prodMk_nhds hh))
  hh
end

section
variable {X : Type*} [WBT X]
lemma Continuous.clip {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {g : ι → ℝ} {h : ι → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun i => clip (f i) (g i) (h i)) :=
  let hh := continuous_clip.comp (hf.prodMk (hg.prodMk hh))
  hh
end

section
variable {X : Type*} [WBT X]
lemma Filter.Tendsto.call {ι : Type*} {l : Filter ι}
    {f : ι → X} {g : ι → X} {h : ι → ℝ} {a : X} {b : X} {c : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hh : Tendsto h l (𝓝 c)) :
    Tendsto (fun i => call (f i) (g i) (h i)) l (𝓝 (call a b c)) :=
  let hh := (continuous_call.tendsto _).comp (hf.prodMk_nhds (hg.prodMk_nhds hh))
  hh
end

section
variable {X : Type*} [WBT X]
lemma Continuous.call {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {g : ι → X} {h : ι → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun i => call (f i) (g i) (h i)) :=
  let hh := continuous_call.comp (hf.prodMk (hg.prodMk hh))
  hh
end
