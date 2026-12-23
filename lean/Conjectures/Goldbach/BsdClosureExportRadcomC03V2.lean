import Mathlib

/-
C03 export repair V2: core definition closure plus fresh carrier.
Source snapshot: OAI/NumberTheory/BSD/RADCOM and HeckeWeil/AR.
Root namespaces: Conjectures.Bsd.SeedC03 (nested Sheet, Coh).
Carrier: source lemma tendsto_of_dense_antitone from C03/Slope/LawTopology.lean
(pointwise limit of antitone functions on a dense set).
Definitions are transcribed from source; see REPORT for mapping and gaps.
-/










































noncomputable section




noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR


class Len (L : Type*) where
  len : L → ℝ
export Len (len)


class ValLat (L : Type*) extends Lattice L, Len L where
  len_mono : Monotone (len : L → ℝ)
  len_val (x y : L) : len (x ⊓ y) + len (x ⊔ y) = len x + len y
export ValLat (len_mono len_val)


class Strict (L : Type*) [ValLat L] : Prop where
  strictMono_len : StrictMono (len : L → ℝ)
export Strict (strictMono_len)


structure Val (L : Type*) [Lattice L] where
  eval : L → ℝ
  mono : Monotone eval
  add (x y : L) : eval (x ⊓ y) + eval (x ⊔ y) = eval x + eval y

instance (L : Type*) [Lattice L] : CoeFun (Val L) (fun _ => L → ℝ) := ⟨Val.eval⟩

def lenVal (L : Type*) [ValLat L] : Val L := ⟨len, len_mono, len_val⟩

def gap {L : Type*} [ValLat L] (x y : L) : ℝ := len x - len (x ⊓ y)
def d1 {L : Type*} [ValLat L] (x y : L) : ℝ := gap x y + gap y x
def Val.gap {L : Type*} [Lattice L] (v : Val L) (x y : L) : ℝ := v x - v (x ⊓ y)


class RankLat (L : Type*) extends CompleteLattice L, ValLat L, MetricSpace L where
  len_bot : len (⊥ : L) = 0
  dist_eq_d1 (x y : L) : dist x y = d1 x y
  strict : Strict L
  complete : CompleteSpace L
instance rankLatStrict (L : Type*) [inst : RankLat L] : Strict L := inst.strict
instance rankLatComplete (L : Type*) [inst : RankLat L] : CompleteSpace L := inst.complete
export RankLat (len_bot dist_eq_d1)

def total (L : Type*) [RankLat L] : ℝ := len (⊤ : L)


class Shift (X : Type*) where
  shift : X → ℝ → X
  rate : ℝ
export Shift (shift rate)


class Axis (X : Type*) extends Len X, Zero X, Shift X where
  rate_nonneg : 0 ≤ rate
  shift_zero (x) : shift x 0 = x
  shift_shift (x) (s t : ℝ) : shift (shift x s) t = shift x (s + t)
  len_zero : len (0 : X) = 0
  len_shift (x) (s : ℝ) : len (shift x s) = len x + rate * s
namespace Axis
export Shift (shift rate)
end Axis
export Axis (rate_nonneg shift_zero shift_shift len_zero len_shift)


def anchor {X : Type*} [Axis X] (t : ℝ) : X := shift 0 t


class ShiftLat (X : Type*) extends ValLat X, Axis X where
  shift_mono (s : ℝ) : Monotone (fun x : X => shift x s)
  monotone_shift (x : X) : Monotone (shift x)
export ShiftLat (shift_mono monotone_shift)

section
variable {X : Type*} [ShiftLat X]


def Capped (x : X) : Prop := ∃ a b, anchor a ≤ x ∧ x ≤ anchor b


def clip (x : X) (a b : ℝ) : X := x ⊓ anchor b ⊔ anchor a

def InCap (a b : ℝ) (x : X) : Prop := anchor a ≤ x ∧ x ≤ anchor b

def call (x y : X) (s : ℝ) : ℝ := gap y (shift x s)

end

end Conjectures.Bsd.SeedC03.HeckeWeil.AR
















noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter Set
open scoped Topology


class SortMetric (L : Type*) [Lattice L] [MetricSpace L] : Prop where
  dist_sq_chain {x y z : L} : x ≤ y → y ≤ z →
    dist x y ^ 2 + dist y z ^ 2 ≤ dist x z ^ 2
  dist_inf_right_le (x y z : L) : dist (x ⊓ z) (y ⊓ z) ≤ dist x y
  dist_sup_right_le (x y z : L) : dist (x ⊔ z) (y ⊔ z) ≤ dist x y

export SortMetric (dist_sq_chain dist_inf_right_le dist_sup_right_le)

variable {L : Type*} [Lattice L] [MetricSpace L] [SortMetric L]

lemma dist_inf_left_le (x y z : L) : dist (x ⊓ y) (x ⊓ z) ≤ dist y z := by
  rw [inf_comm x, inf_comm x]
  exact dist_inf_right_le ..

lemma dist_inf_le (x y z w : L) : dist (x ⊓ y) (z ⊓ w) ≤ dist x z + dist y w :=
  (dist_triangle _ (z ⊓ y) _).trans (add_le_add (dist_inf_right_le ..) (dist_inf_left_le ..))

lemma lipschitz_inf : LipschitzWith 2 (Function.uncurry (fun x y : L => x ⊓ y)) := by
  rw [← one_add_one_eq_two]
  apply LipschitzWith.uncurry
  · exact fun z => .of_dist_le_mul fun x y => by simpa using dist_inf_right_le (L := L) x y z
  · exact fun z => .of_dist_le_mul fun x y => by simpa using dist_inf_left_le z x y

lemma dist_sup_left_le (x y z : L) : dist (x ⊔ y) (x ⊔ z) ≤ dist y z := by
  rw [sup_comm x, sup_comm x]
  exact dist_sup_right_le ..

lemma dist_sup_le (x y z w : L) : dist (x ⊔ y) (z ⊔ w) ≤ dist x z + dist y w :=
  (dist_triangle _ (z ⊔ y) _).trans (add_le_add (dist_sup_right_le ..) (dist_sup_left_le ..))

lemma lipschitz_sup : LipschitzWith 2 (Function.uncurry (fun x y : L => x ⊔ y)) := by
  rw [← one_add_one_eq_two]
  apply LipschitzWith.uncurry
  · exact fun z => .of_dist_le_mul fun x y => by simpa using dist_sup_right_le (L := L) x y z
  · exact fun z => .of_dist_le_mul fun x y => by simpa using dist_sup_left_le z x y

lemma dist_mono_left {x y z : L} (hx : x ≤ y) (hy : y ≤ z) : dist x y ≤ dist x z :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (dist_sq_chain hx hy))

lemma dist_mono_right {x y z : L} (hx : x ≤ y) (hy : y ≤ z) : dist y z ≤ dist x z :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    ((le_add_of_nonneg_left (sq_nonneg _)).trans (dist_sq_chain hx hy))

namespace SortMetric

lemma topo : TopologicalLattice L where
  continuous_inf := lipschitz_inf.continuous
  continuous_sup := lipschitz_sup.continuous

lemma closed : OrderClosedTopology L := by
  constructor
  simp_rw [← inf_eq_left]
  exact isClosed_eq lipschitz_inf.continuous continuous_fst

instance : SortMetric Lᵒᵈ where
  dist_sq_chain {x y z} hx hy := by
    rw [dist_comm x, dist_comm y z, dist_comm x, add_comm]
    exact dist_sq_chain (L := L) hy hx
  dist_inf_right_le := dist_sup_right_le (L := L)
  dist_sup_right_le := dist_inf_right_le (L := L)

lemma cauchy {ι : Type*} [Preorder ι] [NeBot (atTop : Filter ι)]
    {f : ι → L} (hf : Monotone f) (hb : BddAbove (range f)) : CauchySeq f := by
  obtain ⟨b, hb⟩ := hb
  have : Nonempty ι := nonempty_of_neBot atTop
  let g i := dist (f i) b ^ 2
  have lo (i) : sInf (range g) ≤ g i :=
    csInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact sq_nonneg _⟩ (mem_range_self _)
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := exists_lt_of_csInf_lt (range_nonempty g)
    (lt_add_of_pos_right _ (pow_pos (half_pos hε) 2))
  refine ⟨Metric.ball (f i) (ε / 2), mem_map.mpr ?_, ?_⟩
  · exact mem_of_superset (mem_atTop i) fun j hij => by
      rw [mem_preimage, Metric.mem_ball, dist_comm]
      apply (sq_lt_sq₀ dist_nonneg (half_pos hε).le).mp
      have d : dist (f i) (f j) ^ 2 + g j ≤ g i :=
        dist_sq_chain (hf hij) (hb (mem_range_self _))
      linarith [lo j]
  · intro x hx y hy
    exact dist_triangle_right x y (f i) |>.trans_lt (by
      simpa using add_lt_add (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hy))

variable [CompleteSpace L]

lemma supConvergence : SupConvergenceClass L := by
  constructor
  intro a s h
  rcases (atTop : Filter s).eq_or_neBot with hn | hn
  · simp [hn]
  have := closed (L := L)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (cauchy (f := Subtype.val (p := (· ∈ s))) (fun _ _ => id) (by simpa using h.bddAbove))
  have hx' : IsLUB s x := by
    constructor
    · exact fun y hy => ge_of_tendsto hx (eventually_ge_atTop (⟨y, hy⟩ : s))
    · exact fun y hy => le_of_tendsto' hx fun i => hy i.2
  rwa [h.unique hx']

lemma infConvergence : InfConvergenceClass L :=
  letI : CompleteSpace Lᵒᵈ := ‹CompleteSpace L›
  ⟨(supConvergence (L := Lᵒᵈ)).tendsto_coe_atTop_isLUB⟩

lemma exists_lub (s : Set L) (ne : s.Nonempty) (bd : BddAbove s) : ∃ x, IsLUB s x := by
  have := closed (L := L)
  let t := lowerBounds (upperBounds s)
  have st : s ⊆ t := fun _ hx _ hu => hu hx
  have : Nonempty t := (ne.mono st).to_subtype
  have : IsDirectedOrder t :=
    ⟨fun x y => ⟨⟨x.1 ⊔ y.1, fun u hu => sup_le (x.2 hu) (y.2 hu)⟩,
      show x.1 ≤ _ from le_sup_left, show y.1 ≤ _ from le_sup_right⟩⟩
  have hb : BddAbove (range (Subtype.val : t → L)) := by
    obtain ⟨b, h⟩ := bd
    exact ⟨b, by rintro _ ⟨x, rfl⟩; exact x.2 h⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (cauchy (f := (Subtype.val : t → L)) (fun _ _ => id) hb)
  refine ⟨x, ?_, ?_⟩
  · exact fun y hy => ge_of_tendsto hx (eventually_ge_atTop (⟨y, st hy⟩ : t))
  · exact fun y hy => le_of_tendsto' hx fun i => i.2 hy

lemma exists_glb (s : Set L) (ne : s.Nonempty) (bd : BddBelow s) : ∃ x, IsGLB s x :=
  letI : CompleteSpace Lᵒᵈ := ‹CompleteSpace L›
  exists_lub (L := Lᵒᵈ) s ne bd

open Classical in
abbrev cond [Nonempty L] : ConditionallyCompleteLattice L where
  toLattice := inferInstance
  sSup s := epsilon (IsLUB s)
  sInf s := epsilon (IsGLB s)
  isLUB_csSup s ne bd := epsilon_spec (exists_lub s ne bd)
  isGLB_csInf s ne bd := epsilon_spec (exists_glb s ne bd)

open Classical in
abbrev complete [BoundedOrder L] : CompleteLattice L where
  toLattice := inferInstance
  toBoundedOrder := inferInstance
  sSup s := epsilon (IsLUB s)
  sInf s := epsilon (IsGLB s)
  isLUB_sSup s := epsilon_spec (by
    rcases s.eq_empty_or_nonempty with h | h
    · subst s; exact ⟨_, isLUB_empty⟩
    · exact exists_lub s h (OrderTop.bddAbove _))
  isGLB_sInf s := epsilon_spec (by
    rcases s.eq_empty_or_nonempty with h | h
    · subst s; exact ⟨_, isGLB_empty⟩
    · exact exists_glb s h (OrderBot.bddBelow _))

end Conjectures.Bsd.SeedC03.HeckeWeil.AR.SortMetric




noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace Val

variable {L : Type*} [Lattice L] (v : Val L)

def d1 (x y : L) : ℝ := v.gap x y + v.gap y x

lemma gap_eq (x y : L) : v.gap x y = v x - v (x ⊓ y) := rfl

lemma gap_eq_sup (x y : L) : v.gap x y = v (x ⊔ y) - v y := by
  linarith [v.gap_eq x y, v.add x y]

lemma gap_nonneg (x y : L) : 0 ≤ v.gap x y :=
  sub_nonneg.mpr (v.mono inf_le_left)

lemma gap_of_le {x y : L} (h : x ≤ y) : v.gap x y = 0 := by
  rw [gap_eq, inf_eq_left.mpr h, sub_self]

lemma gap_of_ge {x y : L} (h : y ≤ x) : v.gap x y = v x - v y := by
  rw [gap_eq, inf_eq_right.mpr h]

@[simp] lemma gap_self (x : L) : v.gap x x = 0 := v.gap_of_le le_rfl

lemma gap_sub_rev (x y : L) : v.gap x y - v.gap y x = v x - v y := by
  rw [gap_eq, gap_eq, inf_comm]
  ring

lemma sub_le_gap (x y : L) : v x - v y ≤ v.gap x y := by
  rw [← v.gap_sub_rev]
  exact sub_le_self _ (v.gap_nonneg ..)

@[simp] lemma gap_inf (x y : L) : v.gap x (x ⊓ y) = v.gap x y :=
  v.gap_of_ge inf_le_left

@[simp] lemma gap_inf' (x y : L) : v.gap x (y ⊓ x) = v.gap x y := by
  rw [inf_comm, gap_inf]

@[simp] lemma gap_sup (x y : L) : v.gap (x ⊔ y) y = v.gap x y := by
  rw [gap_of_ge _ le_sup_right, gap_eq_sup]

@[simp] lemma gap_sup' (x y : L) : v.gap (y ⊔ x) y = v.gap x y := by
  rw [sup_comm, gap_sup]

lemma gap_mono_left {x y : L} (h : x ≤ y) (z : L) : v.gap x z ≤ v.gap y z := by
  rw [gap_eq_sup, gap_eq_sup]
  exact sub_le_sub (v.mono (sup_le_sup h le_rfl)) le_rfl

lemma gap_anti_right (x : L) {y z : L} (h : y ≤ z) : v.gap x z ≤ v.gap x y :=
  sub_le_sub le_rfl (v.mono (inf_le_inf_left x h))

lemma gap_mono {x y z w : L} (hx : x ≤ y) (hz : w ≤ z) : v.gap x z ≤ v.gap y w :=
  (v.gap_mono_left hx z).trans (v.gap_anti_right y hz)

lemma gap_triangle (x y z : L) : v.gap x z ≤ v.gap x y + v.gap y z := by
  calc
    _ ≤ v.gap x (x ⊓ y ⊓ z) := v.gap_anti_right _ inf_le_right
    _ = v.gap x y + v.gap (x ⊓ y) z := by
      rw [gap_of_ge _ (inf_le_left.trans inf_le_left), gap_eq, gap_eq]
      ring
    _ ≤ _ := add_le_add le_rfl (v.gap_mono_left inf_le_right _)

lemma gap_sort (x y z w : L) :
    v.gap (x ⊓ y) (z ⊓ w) + v.gap (x ⊔ y) (z ⊔ w) ≤ v.gap x z + v.gap y w := by
  calc
    _ ≤ v.gap (x ⊓ y) ((x ⊓ z) ⊓ (y ⊓ w)) + v.gap (x ⊔ y) ((x ⊓ z) ⊔ (y ⊓ w)) := add_le_add (v.gap_anti_right _ (inf_le_inf inf_le_right inf_le_right)) (v.gap_anti_right _ (sup_le_sup inf_le_right inf_le_right))
    _ = _ := by
      rw [gap_of_ge _ (inf_le_inf inf_le_left inf_le_left),
        gap_of_ge _ (sup_le_sup inf_le_left inf_le_left), gap_eq, gap_eq]
      linarith [v.add x y, v.add (x ⊓ z) (y ⊓ w)]

lemma gap_inf_le (x y z w : L) :
    v.gap (x ⊓ y) (z ⊓ w) ≤ v.gap x z + v.gap y w :=
  (le_add_of_nonneg_right (v.gap_nonneg ..)).trans (v.gap_sort ..)

lemma gap_sup_le (x y z w : L) :
    v.gap (x ⊔ y) (z ⊔ w) ≤ v.gap x z + v.gap y w :=
  (le_add_of_nonneg_left (v.gap_nonneg ..)).trans (v.gap_sort ..)

lemma d1_eq (x y : L) : v.d1 x y = v.gap x y + v.gap y x := rfl

lemma d1_eq_sub (x y : L) : v.d1 x y = v (x ⊔ y) - v (x ⊓ y) := by
  rw [d1_eq, gap_eq_sup, gap_eq, inf_comm]
  ring

lemma d1_nonneg (x y : L) : 0 ≤ v.d1 x y := add_nonneg (v.gap_nonneg ..) (v.gap_nonneg ..)

lemma d1_comm (x y : L) : v.d1 x y = v.d1 y x := add_comm ..

@[simp] lemma d1_self (x : L) : v.d1 x x = 0 := by simp [d1]

lemma d1_of_le {x y : L} (h : x ≤ y) : v.d1 x y = v y - v x := by
  rw [d1_eq, v.gap_of_le h, zero_add, v.gap_of_ge h]

lemma d1_of_ge {x y : L} (h : y ≤ x) : v.d1 x y = v x - v y :=
  (v.d1_comm ..).trans (v.d1_of_le h)

lemma gap_le_d1 (x y : L) : v.gap x y ≤ v.d1 x y :=
  le_add_of_nonneg_right (v.gap_nonneg ..)

lemma abs_sub_le_d1 (x y : L) : |v x - v y| ≤ v.d1 x y :=
  abs_sub_le_iff.mpr ⟨(v.sub_le_gap ..).trans (v.gap_le_d1 ..), by
    rw [d1_comm]
    exact (v.sub_le_gap ..).trans (v.gap_le_d1 ..)⟩

lemma d1_triangle (x y z : L) : v.d1 x z ≤ v.d1 x y + v.d1 y z := by
  unfold d1
  linarith [v.gap_triangle x y z, v.gap_triangle z y x]

lemma d1_sort (x y z w : L) :
    v.d1 (x ⊓ y) (z ⊓ w) + v.d1 (x ⊔ y) (z ⊔ w) ≤ v.d1 x z + v.d1 y w := by
  unfold d1
  linarith [v.gap_sort x y z w, v.gap_sort z w x y]

lemma d1_inf_le (x y z w : L) :
    v.d1 (x ⊓ y) (z ⊓ w) ≤ v.d1 x z + v.d1 y w :=
  (le_add_of_nonneg_right (v.d1_nonneg ..)).trans (v.d1_sort ..)

lemma d1_sup_le (x y z w : L) :
    v.d1 (x ⊔ y) (z ⊔ w) ≤ v.d1 x z + v.d1 y w :=
  (le_add_of_nonneg_left (v.d1_nonneg ..)).trans (v.d1_sort ..)

lemma gap_inf_right_le (x y z : L) :
    v.gap (x ⊓ z) (y ⊓ z) ≤ v.gap x y := by
  simpa using v.gap_inf_le x z y z

lemma gap_inf_left_le (x y z : L) :
    v.gap (x ⊓ y) (x ⊓ z) ≤ v.gap y z := by
  simpa using v.gap_inf_le x y x z

lemma gap_sup_right_le (x y z : L) :
    v.gap (x ⊔ z) (y ⊔ z) ≤ v.gap x y := by
  simpa using v.gap_sup_le x z y z

lemma gap_sup_left_le (x y z : L) :
    v.gap (x ⊔ y) (x ⊔ z) ≤ v.gap y z := by
  simpa using v.gap_sup_le x y x z

lemma d1_inf_right_le (x y z : L) :
    v.d1 (x ⊓ z) (y ⊓ z) ≤ v.d1 x y := by
  simpa using v.d1_inf_le x z y z

lemma d1_inf_left_le (x y z : L) :
    v.d1 (x ⊓ y) (x ⊓ z) ≤ v.d1 y z := by
  simpa using v.d1_inf_le x y x z

lemma d1_sup_right_le (x y z : L) :
    v.d1 (x ⊔ z) (y ⊔ z) ≤ v.d1 x y := by
  simpa using v.d1_sup_le x z y z

lemma d1_sup_left_le (x y z : L) :
    v.d1 (x ⊔ y) (x ⊔ z) ≤ v.d1 y z := by
  simpa using v.d1_sup_le x y x z

end Val

variable {L : Type*} [ValLat L]

lemma gap_eq (x y : L) : gap x y = len x - len (x ⊓ y) :=
  (lenVal L).gap_eq x y

lemma gap_eq_sup (x y : L) : gap x y = len (x ⊔ y) - len y :=
  (lenVal L).gap_eq_sup x y

lemma gap_nonneg (x y : L) : 0 ≤ gap x y :=
  (lenVal L).gap_nonneg x y

lemma gap_of_le {x y : L} (h : x ≤ y) : gap x y = 0 :=
  (lenVal L).gap_of_le h

lemma gap_of_ge {x y : L} (h : y ≤ x) : gap x y = len x - len y :=
  (lenVal L).gap_of_ge h

@[simp] lemma gap_self (x : L) : gap x x = 0 :=
  (lenVal L).gap_self x

lemma gap_sub_rev (x y : L) : gap x y - gap y x = len x - len y :=
  (lenVal L).gap_sub_rev x y

lemma sub_le_gap (x y : L) : len x - len y ≤ gap x y :=
  (lenVal L).sub_le_gap x y

@[simp] lemma gap_inf (x y : L) : gap x (x ⊓ y) = gap x y :=
  (lenVal L).gap_inf x y

@[simp] lemma gap_inf' (x y : L) : gap x (y ⊓ x) = gap x y :=
  (lenVal L).gap_inf' x y

@[simp] lemma gap_sup (x y : L) : gap (x ⊔ y) y = gap x y :=
  (lenVal L).gap_sup x y

@[simp] lemma gap_sup' (x y : L) : gap (y ⊔ x) y = gap x y :=
  (lenVal L).gap_sup' x y

lemma gap_mono_left {x y : L} (h : x ≤ y) (z : L) : gap x z ≤ gap y z :=
  (lenVal L).gap_mono_left h z

lemma gap_anti_right (x : L) {y z : L} (h : y ≤ z) : gap x z ≤ gap x y :=
  (lenVal L).gap_anti_right x h

lemma gap_mono {x y z w : L} (hx : x ≤ y) (hz : w ≤ z) : gap x z ≤ gap y w :=
  (lenVal L).gap_mono hx hz

lemma gap_triangle (x y z : L) : gap x z ≤ gap x y + gap y z :=
  (lenVal L).gap_triangle x y z

lemma gap_sort (x y z w : L) :
    gap (x ⊓ y) (z ⊓ w) + gap (x ⊔ y) (z ⊔ w) ≤ gap x z + gap y w :=
  (lenVal L).gap_sort x y z w

lemma gap_inf_le (x y z w : L) :
    gap (x ⊓ y) (z ⊓ w) ≤ gap x z + gap y w :=
  (lenVal L).gap_inf_le x y z w

lemma gap_sup_le (x y z w : L) :
    gap (x ⊔ y) (z ⊔ w) ≤ gap x z + gap y w :=
  (lenVal L).gap_sup_le x y z w

lemma d1_eq (x y : L) : d1 x y = gap x y + gap y x :=
  (lenVal L).d1_eq x y

lemma d1_eq_sub (x y : L) : d1 x y = len (x ⊔ y) - len (x ⊓ y) :=
  (lenVal L).d1_eq_sub x y

lemma d1_nonneg (x y : L) : 0 ≤ d1 x y :=
  (lenVal L).d1_nonneg x y

lemma d1_comm (x y : L) : d1 x y = d1 y x :=
  (lenVal L).d1_comm x y

@[simp] lemma d1_self (x : L) : d1 x x = 0 :=
  (lenVal L).d1_self x

lemma d1_of_le {x y : L} (h : x ≤ y) : d1 x y = len y - len x :=
  (lenVal L).d1_of_le h

lemma d1_of_ge {x y : L} (h : y ≤ x) : d1 x y = len x - len y :=
  (lenVal L).d1_of_ge h

lemma gap_le_d1 (x y : L) : gap x y ≤ d1 x y :=
  (lenVal L).gap_le_d1 x y

lemma abs_sub_le_d1 (x y : L) : |len x - len y| ≤ d1 x y :=
  (lenVal L).abs_sub_le_d1 x y

lemma d1_triangle (x y z : L) : d1 x z ≤ d1 x y + d1 y z :=
  (lenVal L).d1_triangle x y z

lemma d1_sort (x y z w : L) :
    d1 (x ⊓ y) (z ⊓ w) + d1 (x ⊔ y) (z ⊔ w) ≤ d1 x z + d1 y w :=
  (lenVal L).d1_sort x y z w

lemma d1_inf_le (x y z w : L) :
    d1 (x ⊓ y) (z ⊓ w) ≤ d1 x z + d1 y w :=
  (lenVal L).d1_inf_le x y z w

lemma d1_sup_le (x y z w : L) :
    d1 (x ⊔ y) (z ⊔ w) ≤ d1 x z + d1 y w :=
  (lenVal L).d1_sup_le x y z w

lemma gap_inf_right_le (x y z : L) :
    gap (x ⊓ z) (y ⊓ z) ≤ gap x y :=
  (lenVal L).gap_inf_right_le x y z

lemma gap_inf_left_le (x y z : L) :
    gap (x ⊓ y) (x ⊓ z) ≤ gap y z :=
  (lenVal L).gap_inf_left_le x y z

lemma gap_sup_right_le (x y z : L) :
    gap (x ⊔ z) (y ⊔ z) ≤ gap x y :=
  (lenVal L).gap_sup_right_le x y z

lemma gap_sup_left_le (x y z : L) :
    gap (x ⊔ y) (x ⊔ z) ≤ gap y z :=
  (lenVal L).gap_sup_left_le x y z

lemma d1_inf_right_le (x y z : L) :
    d1 (x ⊓ z) (y ⊓ z) ≤ d1 x y :=
  (lenVal L).d1_inf_right_le x y z

lemma d1_inf_left_le (x y z : L) :
    d1 (x ⊓ y) (x ⊓ z) ≤ d1 y z :=
  (lenVal L).d1_inf_left_le x y z

lemma d1_sup_right_le (x y z : L) :
    d1 (x ⊔ z) (y ⊔ z) ≤ d1 x y :=
  (lenVal L).d1_sup_right_le x y z

lemma d1_sup_left_le (x y z : L) :
    d1 (x ⊔ y) (x ⊔ z) ≤ d1 y z :=
  (lenVal L).d1_sup_left_le x y z

@[simp] lemma eval_lenVal (x : L) : lenVal L x = len x := rfl
@[simp] lemma gap_lenVal (x y : L) : (lenVal L).gap x y = gap x y := rfl
@[simp] lemma d1_lenVal (x y : L) : (lenVal L).d1 x y = d1 x y := rfl

variable [Strict L] {x y : L}

lemma eq_of_len {x y : L} (h : x ≤ y) (h' : len y ≤ len x) : x = y := by
  by_contra ne
  exact (strictMono_len (lt_of_le_of_ne h ne)).not_ge h'

lemma eq_of_len_eq (h : x ≤ y) (h' : len x = len y) : x = y :=
  eq_of_len h h'.ge

@[simp] lemma gap_eq_zero : gap x y = 0 ↔ x ≤ y :=
  ⟨fun h => inf_eq_left.mp (eq_of_len_eq inf_le_left (sub_eq_zero.mp h).symm), gap_of_le⟩

lemma le_of_gap (h : gap x y ≤ 0) : x ≤ y :=
  gap_eq_zero.mp (h.antisymm (gap_nonneg ..))

@[simp] lemma d1_eq_zero : d1 x y = 0 ↔ x = y := by
  rw [d1_eq, add_eq_zero_iff_of_nonneg (gap_nonneg ..) (gap_nonneg ..),
    gap_eq_zero, gap_eq_zero]
  exact le_antisymm_iff.symm

instance (priority := low) : IsModularLattice L where
  sup_inf_le_assoc_of_le {x} y {z} h := by
    refine (eq_of_len (sup_le (le_inf le_sup_left h)
      (inf_le_inf_right _ le_sup_right)) ?_).ge
    have : gap (x ⊓ z) (y ⊓ z) = gap x y := by
      rw [inf_eq_left.mpr h, gap_eq, gap_eq,
        ← inf_assoc, inf_eq_left.mpr (inf_le_left.trans h)]
    have hgap : gap ((x ⊔ y) ⊓ z) (y ⊓ z) ≤ gap x (y ⊓ z) := calc
      _ ≤ gap (x ⊔ y) y := gap_inf_right_le ..
      _ = _ := by rw [gap_sup, ← this, inf_eq_left.mpr h]
    rw [gap_of_ge (inf_le_inf_right _ le_sup_right), gap_eq_sup] at hgap
    exact sub_le_sub_iff_right _ |>.mp hgap

end Conjectures.Bsd.SeedC03.HeckeWeil.AR












noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Set Filter
open scoped Topology

section

class ContinuousLen (L : Type*) [TopologicalSpace L] [Len L] : Prop where
  continuous_len : Continuous (len : L → ℝ)

export ContinuousLen (continuous_len)

variable {L : Type*} [TopologicalSpace L]

section
variable [Len L] [ContinuousLen L]

lemma tendsto_len {ι : Type*} {l : Filter ι}
    {f : ι → L} {a : L}
    (hf : Tendsto f l (𝓝 a)) :
    Tendsto (fun i => len (f i)) l (𝓝 (len a)) :=
  (continuous_len.tendsto _).comp hf

lemma continuous_len_comp {ι : Type*} [TopologicalSpace ι]
    {f : ι → L}
    (hf : Continuous f) :
    Continuous (fun i => len (f i)) :=
  continuous_len.comp hf

end

variable [ValLat L] [ContinuousLen L] [ContinuousInf L]

lemma continuous_gap : Continuous (fun p : L × L => gap p.1 p.2) :=
  (continuous_len_comp continuous_fst).sub (continuous_len_comp (continuous_fst.inf continuous_snd))


lemma continuous_gap_comp {ι : Type*} [TopologicalSpace ι]
    {f : ι → L} {g : ι → L}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => gap (f i) (g i)) :=
  continuous_gap.comp (hf.prodMk hg)

lemma continuous_d1 : Continuous (fun p : L × L => d1 p.1 p.2) :=
  continuous_gap.add (continuous_gap_comp continuous_snd continuous_fst)


lemma continuous_d1_comp {ι : Type*} [TopologicalSpace ι]
    {f : ι → L} {g : ι → L}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => d1 (f i) (g i)) :=
  continuous_d1.comp (hf.prodMk hg)

end

section
variable (L : Type*) [ValLat L]


abbrev rankMetric [Strict L] : MetricSpace L where
  dist := d1
  dist_self := d1_self
  dist_comm := d1_comm
  dist_triangle := d1_triangle
  eq_of_dist_eq_zero := d1_eq_zero.mp

variable [MetricSpace L]

lemma rankSortMetric (h : ∀ x y : L, dist x y = d1 x y) : SortMetric L where
  dist_sq_chain {x y z} hx hy := by
    have htri : dist x z = dist x y + dist y z := by
      rw [h, h, h, d1_of_le (hx.trans hy), d1_of_le hx, d1_of_le hy]
      ring
    rw [htri]
    nlinarith [mul_nonneg (dist_nonneg (x := x) (y := y)) (dist_nonneg (x := y) (y := z))]
  dist_inf_right_le x y z := by simpa only [h] using d1_inf_right_le x y z
  dist_sup_right_le x y z := by simpa only [h] using d1_sup_right_le x y z


abbrev RankLat.of [BoundedOrder L] [CompleteSpace L] (bot : len (⊥ : L) = 0)
    (h : ∀ x y : L, dist x y = d1 x y) : RankLat L where
  toCompleteLattice := letI := rankSortMetric L h; SortMetric.complete
  len_mono := AR.len_mono
  len_val := AR.len_val
  toMetricSpace := inferInstance
  len_bot := bot
  dist_eq_d1 := h
  strict := ⟨fun {x y} hxy => by
    rw [← sub_pos, ← d1_of_le hxy.le, ← h]
    exact dist_pos.mpr hxy.ne⟩
  complete := inferInstance

end

variable {L : Type*} [RankLat L]

instance : SortMetric L := rankSortMetric L dist_eq_d1
instance : TopologicalLattice L := SortMetric.topo
instance : OrderClosedTopology L := SortMetric.closed
instance : SupConvergenceClass L := SortMetric.supConvergence
instance : InfConvergenceClass L := SortMetric.infConvergence

lemma rankLen_lipschitz : LipschitzWith 1 (len : L → ℝ) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa [dist_eq_d1, Real.dist_eq] using abs_sub_le_d1 x y

instance : ContinuousLen L := ⟨rankLen_lipschitz.continuous⟩

@[simp] lemma len_bot_eq : len (⊥ : L) = 0 := len_bot (L := L)

@[simp] lemma len_top : len (⊤ : L) = total L := rfl

lemma len_nonneg (x : L) : 0 ≤ len x := (len_bot (L := L)) ▸ len_mono (bot_le (a := x))

lemma len_le_total (x : L) : len x ≤ total L := len_mono le_top

lemma total_nonneg (L : Type*) [RankLat L] : 0 ≤ total L := len_nonneg _

lemma dist_le_total (x y : L) : dist x y ≤ total L := by
  rw [dist_eq_d1, d1_eq_sub]
  exact (sub_le_self _ (len_nonneg _)).trans (len_le_total _)

lemma len_eq_zero {x : L} : len x = 0 ↔ x = ⊥ := by
  rw [← len_bot (L := L)]
  exact ⟨fun h => (eq_of_len_eq bot_le h.symm).symm, congrArg _⟩

lemma len_eq_total {x : L} : len x = total L ↔ x = ⊤ :=
  ⟨fun h => eq_of_len_eq le_top h, congrArg _⟩

@[simp] lemma dist_bot (x : L) : dist x ⊥ = len x := by
  rw [dist_eq_d1, d1_of_ge bot_le, len_bot, sub_zero]

@[simp] lemma dist_top (x : L) : dist x ⊤ = total L - len x := by
  rw [dist_eq_d1, d1_of_le le_top, len_top]

lemma dist_rank_of_le {x y : L} (h : x ≤ y) : dist x y = len y - len x := by
  rw [dist_eq_d1, d1_of_le h]

end Conjectures.Bsd.SeedC03.HeckeWeil.AR



noncomputable section
namespace Conjectures.Bsd.SeedC03

structure Sheet where
  Ob : Type 1
  El : Type 1
  [grp : AddCommGroup El]
  
  adm : AddSubgroup El → Prop
  fiber : Ob → AddSubgroup El
  pr : Ob → (El →+ El)
  
  arrows : Ob → Ob → AddSubgroup (El →+ El)
  zero : Ob
  plus : Ob → Ob → Ob
  fst : Ob → Ob → (El →+ El)
  snd : Ob → Ob → (El →+ El)
  inl : Ob → Ob → (El →+ El)
  inr : Ob → Ob → (El →+ El)
  adm_bot : adm ⊥
  adm_inf {U V} : adm U → adm V → adm (U ⊓ V)
  adm_sup {U V} : adm U → adm V → adm (U ⊔ V)
  adm_fiber (X) : adm (fiber X)
  pr_mem (X x) : pr X x ∈ fiber X
  pr_self (X) {x} : x ∈ fiber X → pr X x = x
  pr_ne {X Y x} : X ≠ Y → x ∈ fiber Y → pr X x = 0
  adm_closed {U} : adm U → ∀ X, ∀ x ∈ U, pr X x ∈ U
  adm_finite {U} : adm U → ∃ s : Finset Ob, ∀ x ∈ U, ∑ X ∈ s, pr X x = x
  src_rule {X Y f} : f ∈ arrows X Y → ∀ x, f (pr X x) = f x
  tgt_rule {X Y f} : f ∈ arrows X Y → ∀ x, f x ∈ fiber Y
  adm_map {X Y f U} : f ∈ arrows X Y → adm U → adm (U.map f)
  adm_comap {X Y f V} :
    f ∈ arrows X Y → adm V → adm (fiber X ⊓ V.comap f)
  id_rule (X) : pr X ∈ arrows X X
  comp_rule {X Y Z f g} :
    f ∈ arrows X Y → g ∈ arrows Y Z → g.comp f ∈ arrows X Z
  fiber_zero : fiber zero = ⊥
  fst_rule (X Y) : fst X Y ∈ arrows (plus X Y) X
  snd_rule (X Y) : snd X Y ∈ arrows (plus X Y) Y
  inl_rule (X Y) : inl X Y ∈ arrows X (plus X Y)
  inr_rule (X Y) : inr X Y ∈ arrows Y (plus X Y)
  fst_pair (X Y x y) : fst X Y (inl X Y x + inr X Y y) = pr X x
  snd_pair (X Y x y) : snd X Y (inl X Y x + inr X Y y) = pr Y y
  pair_fst_snd (X Y z) :
    inl X Y (fst X Y z) + inr X Y (snd X Y z) = pr (plus X Y) z
  graph_rule (X Y) (f : El →+ El) :
    (∀ x, f (pr X x) = f x) →
    (∀ x, f x ∈ fiber Y) →
    adm ((fiber X).map (inl X Y + (inr X Y).comp f)) →
    f ∈ arrows X Y

instance sheetGrp (C : Sheet) : AddCommGroup C.El := C.grp

namespace Sheet
variable {C : Sheet}

def Ob.plus (X Y : C.Ob) : C.Ob := C.plus X Y

instance : Zero C.Ob := ⟨C.zero⟩

structure Cut (C : Sheet) where
  sg : AddSubgroup C.El
  adm : C.adm sg


class HasPlus (α : Type 1) where
  plus : α → α → α


instance : HasPlus C.Ob := ⟨Ob.plus⟩

def Ob.full (X : C.Ob) : C.Cut := ⟨_, C.adm_fiber X⟩

theorem Cut.sg_injective : Function.Injective (sg : C.Cut → _) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  cases h
  rfl

instance : Membership C.El C.Cut := ⟨fun U x => x ∈ U.sg⟩

instance : Lattice C.Cut where
  __ := PartialOrder.lift Cut.sg Cut.sg_injective
  le U V := ∀ ⦃x : C.El⦄, x ∈ U → x ∈ V
  inf U V := ⟨_, C.adm_inf U.adm V.adm⟩
  sup U V := ⟨_, C.adm_sup U.adm V.adm⟩
  inf_le_left U V := inf_le_left (a := U.sg) (b := V.sg)
  inf_le_right U V := inf_le_right (a := U.sg) (b := V.sg)
  le_inf U V W := @le_inf _ _ U.sg V.sg W.sg
  le_sup_left U V := le_sup_left (a := U.sg) (b := V.sg)
  le_sup_right U V := le_sup_right (a := U.sg) (b := V.sg)
  sup_le U V W := @sup_le _ _ U.sg V.sg W.sg

instance : OrderBot C.Cut where
  bot := ⟨_, C.adm_bot⟩
  bot_le U := bot_le (a := U.sg)

structure Arr (C : Sheet) where
  src : C.Ob
  tgt : C.Ob
  run : C.El →+ C.El
  good : run ∈ C.arrows src tgt

instance : CoeFun C.Arr (fun _ => C.El → C.El) := ⟨fun f => f.run⟩

structure Arr.On (f : C.Arr) (X Y : C.Ob) : Prop where
  src : f.src = X
  tgt : f.tgt = Y



def Arr.Par (f g : C.Arr) : Prop := Conjectures.Bsd.SeedC03.Sheet.Arr.On f g.src g.tgt

namespace Ob

def id (X : C.Ob) : C.Arr := ⟨X, X, _, C.id_rule X⟩
def zero (X Y : C.Ob) : C.Arr := ⟨X, Y, 0, AddSubgroup.zero_mem _⟩
def fst (X Y : C.Ob) : C.Arr := ⟨Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y, X, _, C.fst_rule X Y⟩
def snd (X Y : C.Ob) : C.Arr := ⟨Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y, Y, _, C.snd_rule X Y⟩
def inl (X Y : C.Ob) : C.Arr := ⟨X, Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y, _, C.inl_rule X Y⟩
def inr (X Y : C.Ob) : C.Arr := ⟨Y, Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y, _, C.inr_rule X Y⟩

end Ob

def Arr.comp (g f : C.Arr) : C.Arr where
  src := f.src
  tgt := g.tgt
  run := g.run.comp f.run
  good := by
    by_cases e : g.src = f.tgt
    · exact C.comp_rule f.good (Y := f.tgt) (by rw [← e]; exact g.good)
    suffices g.run.comp f.run = 0 by rw [this]; exact AddSubgroup.zero_mem _
    ext x
    change g.run (f.run x) = 0
    rw [← C.src_rule g.good (f.run x), C.pr_ne e (C.tgt_rule f.good x), map_zero]


instance : Neg C.Arr := ⟨fun f =>
  ⟨f.src, f.tgt, -f.run, AddSubgroup.neg_mem _ f.good⟩⟩

instance : Add C.Arr := ⟨fun f g =>
  ⟨f.src, f.tgt, _, (C.arrows _ _).add_mem f.good
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f.tgt.id (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f.src.id)).good⟩⟩

instance : Sub C.Arr := ⟨fun f g => f + -g⟩


def Arr.map (f : C.Arr) (U : C.Cut) : C.Cut :=
  ⟨_, C.adm_map f.good U.adm⟩


def Arr.comap (f : C.Arr) (U : C.Cut) : C.Cut :=
  ⟨_, C.adm_comap f.good U.adm⟩

def Arr.ker (f : C.Arr) : C.Cut := f.comap ⊥
def Arr.im (f : C.Arr) : C.Cut := f.map f.src.full

def Arr.Mono (f : C.Arr) : Prop := f.ker = ⊥
def Arr.Epi (f : C.Arr) : Prop := f.im = f.tgt.full
def Arr.Iso (f : C.Arr) : Prop := f.Mono ∧ f.Epi


structure Exact (f g : C.Arr) : Prop where
  mid : f.tgt = g.src
  eq : f.im = g.ker

structure ShortExact (f g : C.Arr) : Prop extends Exact f g where
  mono : f.Mono
  epi : g.Epi

def Arr.pair (f g : C.Arr) : C.Arr :=
  Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.tgt.inl g.tgt) f + Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.tgt.inr g.tgt) g

def Arr.copair (f g : C.Arr) : C.Arr :=
  Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (f.src.fst g.src) + Conjectures.Bsd.SeedC03.Sheet.Arr.comp g (f.src.snd g.src)

instance : HasPlus C.Arr :=
  ⟨fun f g => (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (f.src.fst g.src)).pair (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g (f.src.snd g.src))⟩

def Arr.graph (f : C.Arr) : C.Cut :=
  (f.src.id.pair f).im


def Ob.box (X Y : C.Ob) (U V : C.Cut) : C.Cut :=
  (X.inl Y).map U ⊔ (X.inr Y).map V


class Reg (C : Sheet) where
  incl (X : C.Ob) (U : C.Cut) (h : U ≤ X.full) : C.Arr
  incl_tgt (X U h) : (incl X U h).tgt = X
  incl_mono (X U h) : (incl X U h).Mono
  incl_im (X U h) : (incl X U h).im = U

class Coker (C : Sheet) where
  proj (X : C.Ob) (U : C.Cut) (h : U ≤ X.full) : C.Arr
  proj_src (X U h) : (proj X U h).src = X
  proj_epi (X U h) : (proj X U h).Epi
  proj_ker (X U h) : (proj X U h).ker = U

class Ab (C : Sheet) extends C.Reg, C.Coker

def Ob.incl [C.Reg] (X : C.Ob) (U : C.Cut) : C.Arr :=
  Reg.incl X (U ⊓ X.full) inf_le_right

def Ob.sub [C.Reg] (X : C.Ob) (U : C.Cut) : C.Ob :=
  (X.incl U).src

def Ob.proj [C.Coker] (X : C.Ob) (U : C.Cut) : C.Arr :=
  Coker.proj X (U ⊓ X.full) inf_le_right

def Ob.quot [C.Coker] (X : C.Ob) (U : C.Cut) : C.Ob :=
  (X.proj U).tgt


def Ob.cell [C.Ab] (X : C.Ob) (lo hi : C.Cut) : C.Ob :=
  (X.sub hi).quot ((X.incl hi).comap lo)


def Ob.cls [C.Ab] (X : C.Ob) (lo hi : C.Cut) : C.Arr :=
  (X.sub hi).proj ((X.incl hi).comap lo)

end Sheet
end Conjectures.Bsd.SeedC03



noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet}



class Tensor (C : Sheet) where
  [obMonoid : Monoid C.Ob]
  [arrMonoid : Monoid C.Arr]
  braid : C.Ob → C.Ob → C.Arr
  src_mul (f g : C.Arr) : (f*g).src = f.src * g.src
  tgt_mul (f g : C.Arr) : (f*g).tgt = f.tgt * g.tgt
  id_one : (1 : C.Ob).id = 1
  id_mul (X Y : C.Ob) : (X*Y).id = X.id * Y.id
  comp_mul_comp {f g h k : C.Arr} :
    g.tgt = f.src → k.tgt = h.src → (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g) * (Conjectures.Bsd.SeedC03.Sheet.Arr.comp h k) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f * h) (g * k)
  addMul {f g : C.Arr} (p : f.Par g) (h : C.Arr) :
    (f + g) * h = f * h + g * h
  braid_on (X Y) : Conjectures.Bsd.SeedC03.Sheet.Arr.On (braid X Y) (X*Y) (Y*X)
  braid_braid (X Y) : Conjectures.Bsd.SeedC03.Sheet.Arr.comp (braid X Y) (braid Y X) = (Y*X).id
  braid_nat (f g : C.Arr) :
    Conjectures.Bsd.SeedC03.Sheet.Arr.comp (braid f.tgt g.tgt) (f * g) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (g * f) (braid f.src g.src)
  braid_mul (X Y Z) :
    braid (X*Y) Z = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (braid X Z * Y.id) (X.id * braid Y Z)

instance tensorObMonoid (C : Sheet) [inst : C.Tensor] : Monoid C.Ob := inst.obMonoid
instance tensorArrMonoid (C : Sheet) [inst : C.Tensor] : Monoid C.Arr := inst.arrMonoid

theorem Tensor.add_mul {C : Sheet} [inst : C.Tensor] {f g : C.Arr} (p : f.Par g) (h : C.Arr) :
    (f + g) * h = f * h + g * h :=
  inst.addMul p h

section
variable [C.Tensor]

def Ob.swap (X Y : C.Ob) : C.Arr := Tensor.braid X Y


def Ob.Apart (X Y : C.Ob) : Prop := X.swap Y = (X*Y).id


def Ob.Flat (X : C.Ob) : Prop :=
  ∀ ⦃f g : C.Arr⦄, Exact f g → Exact (f * X.id) (g * X.id)
end


class RightExact (C : Sheet) [C.Tensor] : Prop where
  epi (X : C.Ob) ⦃f : C.Arr⦄ : f.Epi → (f * X.id).Epi
  exact (X : C.Ob) ⦃f g : C.Arr⦄ :
    Exact f g → g.Epi → Exact (f * X.id) (g * X.id)


class Biexact (C : Sheet) [C.Tensor] : Prop where
  flat (X : C.Ob) : X.Flat


class Rectangle (C : Sheet) [C.Tensor] where
  [cutMonoid : Monoid C.Cut]
  full_one : (1 : C.Ob).full = 1
  full_mul (X Y : C.Ob) : (X*Y).full = X.full * Y.full
  bot_mul (U : C.Cut) : ⊥ * U = ⊥
  mul_bot (U : C.Cut) : U * ⊥ = ⊥
  sup_mul (U V W : C.Cut) : (U ⊔ V)*W = U*W ⊔ V*W
  mul_sup (U V W : C.Cut) : U*(V ⊔ W) = U*V ⊔ U*W
  map_mul {f g : C.Arr} {U V : C.Cut} :
    U ≤ f.src.full → V ≤ g.src.full → (f*g).map (U*V) = f.map U * g.map V
  map_swap {X Y : C.Ob} {U V : C.Cut} :
    U ≤ X.full → V ≤ Y.full → (X.swap Y).map (U*V) = V*U

instance rectangleCutMonoid (C : Sheet) [C.Tensor] [inst : C.Rectangle] : Monoid C.Cut := inst.cutMonoid


class FlatRects (C : Sheet) [C.Tensor] [C.Rectangle] : Prop where
  inf_mul {X Y : C.Ob} {U V W : C.Cut} :
    U ≤ X.full → V ≤ X.full → W ≤ Y.full → (U ⊓ V)*W = U*W ⊓ V*W
  comap_mul {f : C.Arr} {Y : C.Ob} {U V : C.Cut} :
    U ≤ f.tgt.full → V ≤ Y.full →
      f.comap U * V = f.src.full * V ⊓ (f * Y.id).comap (U * V)


class PureRects (C : Sheet) [C.Tensor] [C.Rectangle] : Prop extends C.FlatRects where
  exchange {X Y : C.Ob} {U V : C.Cut} :
    U ≤ X.full → V ≤ Y.full → U * Y.full ⊓ X.full * V = U*V


class StrictZero (C : Sheet) [C.Ab] : Prop where
  eq_zero (X : C.Ob) : X.full = ⊥ → X = 0
  incl_full (X : C.Ob) : X.incl X.full = X.id
  proj_bot (X : C.Ob) : X.proj ⊥ = X.id


class Tag (C : Sheet) [C.Tensor] where
  tagged (X : C.Ob) (r : ℝ) : C.Ob
  enter (X : C.Ob) (r : ℝ) : C.Arr
  enter_on (X r) : Conjectures.Bsd.SeedC03.Sheet.Arr.On (enter X r) X (tagged X r)
  enter_iso (X r) : (enter X r).Iso
  apart (X Y : C.Ob) {r s : ℝ} : r ≠ s → (tagged X r).Apart (tagged Y s)

variable [C.Tensor] [C.Tag]

def Ob.tag (X : C.Ob) (r : ℝ) : C.Ob := Tag.tagged X r
def Ob.enter (X : C.Ob) (r : ℝ) : C.Arr := Tag.enter X r

end Conjectures.Bsd.SeedC03.Sheet



noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet

structure Shape (C : Sheet) [C.Ab] [C.Tensor] [C.Tag] where
  Lab : Type 1
  obj : Lab → C.Ob
  [monoid : Monoid Lab]
  zero : Lab
  plus : Lab → Lab → Lab
  tag : Lab → ℝ → Lab
  sub : Lab → C.Cut → Lab
  quot : Lab → C.Cut → Lab
  obj_one : obj 1 = 1
  obj_mul (a b) : obj (a*b) = obj a * obj b
  obj_zero : obj zero = 0
  obj_plus (a b) : obj (plus a b) = Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus (obj a) (obj b)
  obj_tag (a r) : obj (tag a r) = (obj a).tag r
  obj_sub (a u) : obj (sub a u) = (obj a).sub u
  obj_quot (a u) : obj (quot a u) = (obj a).quot u
  eq_zero (a) : obj a = 0 → a = zero
  commute_tag (a b) {r s : ℝ} : r ≠ s → Commute (tag a r) (tag b s)
  sub_inf (a u) : sub a (u ⊓ (obj a).full) = sub a u
  quot_inf (a u) : quot a (u ⊓ (obj a).full) = quot a u
  sub_full (a) : sub a (obj a).full = a
  quot_bot (a) : quot a ⊥ = a

instance shapeMonoid (C : Sheet) [C.Ab] [C.Tensor] [C.Tag] (S : C.Shape) : Monoid S.Lab := S.monoid

variable {C : Sheet} [C.Ab] [C.Tensor] [C.Tag]

structure Shape.IsSection (S : C.Shape) (l : C.Ob → S.Lab) : Prop where
  obj (X) : S.obj (l X) = X
  one : l 1 = 1
  mul (X Y) : l (X*Y) = l X * l Y
  zero : l 0 = S.zero
  plus (X Y) : l (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y) = S.plus (l X) (l Y)
  tag (X : C.Ob) (r) : l (X.tag r) = S.tag (l X) r
  sub (X : C.Ob) (u) : l (X.sub u) = S.sub (l X) u
  quot (X : C.Ob) (u) : l (X.quot u) = S.quot (l X) u

class FreeShape (C : Sheet) [C.Ab] [C.Tensor] [C.Tag] : Prop where
  split (S : C.Shape) : Function.Surjective S.obj → ∃ l, S.IsSection l

end Conjectures.Bsd.SeedC03.Sheet



noncomputable section

namespace Conjectures.Bsd.SeedC03.Sheet

structure Map (C D : Sheet) where
  Dom : C.Ob → Prop
  dom_zero : Dom 0
  dom_plus {X Y} : Dom X → Dom Y → Dom (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)
  dom_iso {f : C.Arr} : f.Iso → Dom f.src → Dom f.tgt
  ob : C.Ob → D.Ob
  arr : C.Arr → D.Arr
  src_arr (f) : (arr f).src = ob f.src
  tgt_arr (f) : (arr f).tgt = ob f.tgt
  arr_id' (X) : Dom X → arr X.id = (ob X).id
  arr_add' (f g : C.Arr) : f.Par g → Dom f.src → Dom f.tgt → arr (f + g) = arr f + arr g
  arr_comp' (g f : C.Arr) : f.tgt = g.src → Dom f.src → Dom f.tgt → Dom g.tgt →
    arr (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (arr g) (arr f)

namespace Map

variable {C D : Sheet} (F : C.Map D)


class Total : Prop where
  all (X) : F.Dom X



class ExactOn : Prop where
  short {f g} (h : ShortExact f g) :
    F.Dom f.src → F.Dom f.tgt → F.Dom g.tgt → ShortExact (F.arr f) (F.arr g)


class MidExact : Prop where
  mid {f g} (h : Exact f g) :
    F.Dom f.src → F.Dom f.tgt → F.Dom g.tgt → Exact (F.arr f) (F.arr g)




class PP where
  cut : C.Cut → D.Cut
  bot : cut ⊥ = ⊥
  sup (U V) : cut (U ⊔ V) = cut U ⊔ cut V
  full (X) : F.Dom X → cut X.full = (F.ob X).full
  inf (U V) {X} : F.Dom X → U ≤ X.full → V ≤ X.full → cut (U ⊓ V) = cut U ⊓ cut V
  map (f : C.Arr) (U) : F.Dom f.src → F.Dom f.tgt → U ≤ f.src.full →
    cut (f.map U) = (F.arr f).map (cut U)
  comap (f : C.Arr) (U) : F.Dom f.src → F.Dom f.tgt → U ≤ f.tgt.full →
    cut (f.comap U) = (F.arr f).comap (cut U)

def cut [F.PP] : C.Cut → D.Cut := PP.cut (F := F)



class StrictAdd : Prop where
  zero : F.ob 0 = 0
  fst (X Y) : F.Dom X → F.Dom Y → F.arr (X.fst Y) = (F.ob X).fst (F.ob Y)
  snd (X Y) : F.Dom X → F.Dom Y → F.arr (X.snd Y) = (F.ob X).snd (F.ob Y)


class ClosedSub : Prop where
  sub_closed {f : C.Arr} : f.Mono → F.Dom f.tgt → F.Dom f.src

class ClosedQuot : Prop where
  quot_closed {f : C.Arr} : f.Epi → F.Dom f.src → F.Dom f.tgt



class StrictSub [C.Reg] [D.Reg] [F.PP] : Prop where
  incl (X U) : F.Dom X → F.Dom (X.sub U) → U ≤ X.full →
    F.arr (X.incl U) = (F.ob X).incl (F.cut U)

class StrictQuot [C.Coker] [D.Coker] [F.PP] : Prop where
  proj (X U) : F.Dom X → F.Dom (X.quot U) → U ≤ X.full →
    F.arr (X.proj U) = (F.ob X).proj (F.cut U)


class Faithful : Prop where
  inj {f g : C.Arr} : f.Par g → F.Dom f.src → F.Dom f.tgt → F.arr f = F.arr g → f = g


class Full : Prop where
  surj (X Y) : F.Dom X → F.Dom Y → ∀ g : D.Arr, (Conjectures.Bsd.SeedC03.Sheet.Arr.On g (F.ob X) (F.ob Y)) →
    ∃ f, (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y) ∧ F.arr f = g


structure Link where
  src : C.Ob
  tgt : D.Ob
  dom : F.Dom src
  iso : D.Arr
  iso_on : Conjectures.Bsd.SeedC03.Sheet.Arr.On iso (F.ob src) tgt
  isIso : iso.Iso

def Link.cut {F : C.Map D} [F.PP] (l : F.Link) (U : C.Cut) : D.Cut :=
  l.iso.map (F.cut (U ⊓ l.src.full))


class EssSurj : Prop where
  ess_surj (Y : D.Ob) : ∃ l : F.Link, l.tgt = Y


class Reflects [F.PP] : Prop where
  le_of {X} : F.Dom X → ∀ {U V}, U ≤ X.full → V ≤ X.full →
    F.cut U ≤ F.cut V → U ≤ V


class CutSurj [F.PP] : Prop where
  cut_surj (X) : F.Dom X → ∀ V, V ≤ (F.ob X).full →
    ∃ U, U ≤ X.full ∧ F.cut U = V



class Embeds [F.PP] : Prop extends F.Reflects, F.CutSurj


class IsEquiv [F.PP] : Prop extends F.Embeds, F.EssSurj


structure Trans (G : C.Map D) where
  dom {X} : F.Dom X → G.Dom X
  app : C.Ob → D.Arr
  on (X) : Conjectures.Bsd.SeedC03.Sheet.Arr.On (app X) (F.ob X) (G.ob X)
  natural' (f : C.Arr) : F.Dom f.src → F.Dom f.tgt →
    Conjectures.Bsd.SeedC03.Sheet.Arr.comp (G.arr f) (app f.src) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (app f.tgt) (F.arr f)

variable {F} {G : C.Map D}


def Trans.IsIso (η : F.Trans G) : Prop :=
  ∀ X, F.Dom X → (η.app X).Iso


def Trans.Pres [F.PP] [G.PP] (η : F.Trans G) : Prop :=
  ∀ X, F.Dom X → ∀ U, U ≤ X.full → (η.app X).map (F.cut U) ≤ G.cut U

end Map

end Conjectures.Bsd.SeedC03.Sheet










noncomputable section

namespace Conjectures.Bsd.SeedC03.Sheet.Map

variable {C D : Sheet}



structure Splits [D.Tensor] {ι : Type 1} [Monoid ι]
    (Dom : ι → Prop) (ob : ι → D.Ob) where
  dom_one : Dom 1
  dom_mul {X Y} : Dom X → Dom Y → Dom (X * Y)
  unit : D.Arr
  split : ι → ι → D.Arr
  unit_on : Conjectures.Bsd.SeedC03.Sheet.Arr.On unit (ob 1) 1
  split_on (X Y) : Conjectures.Bsd.SeedC03.Sheet.Arr.On (split X Y) (ob (X * Y)) (ob X * ob Y)
  unit_iso : unit.Iso
  split_iso (X Y) : Dom X → Dom Y → (split X Y).Iso
  split_one_mul (X) : Dom X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp (unit * (ob X).id) (split 1 X) = (ob X).id
  split_mul_one (X) : Dom X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((ob X).id * unit) (split X 1) = (ob X).id
  split_assoc (X Y Z) : Dom X → Dom Y → Dom Z →
    Conjectures.Bsd.SeedC03.Sheet.Arr.comp (split X Y * (ob Z).id) (split (X * Y) Z) =
      Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((ob X).id * split Y Z) (split X (Y * Z))

variable [C.Tensor] [D.Tensor] (F : C.Map D)

class Sym extends Splits F.Dom F.ob where
  natural (f g : C.Arr) : F.Dom f.src → F.Dom f.tgt → F.Dom g.src → F.Dom g.tgt →
    Conjectures.Bsd.SeedC03.Sheet.Arr.comp (F.arr f * F.arr g) (split f.src g.src) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (split f.tgt g.tgt) (F.arr (f * g))
  swap (X Y) : F.Dom X → F.Dom Y →
    Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((F.ob X).swap (F.ob Y)) (split X Y) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (split Y X) (F.arr (X.swap Y))

def splits [F.Sym] : Splits F.Dom F.ob := Sym.toSplits
def unit [F.Sym] : D.Arr := F.splits.unit
def split [F.Sym] (X Y : C.Ob) : D.Arr := F.splits.split X Y



class Rect [C.Rectangle] [D.Rectangle] [F.Sym] [F.PP] : Prop where
  split_cut (X Y) : F.Dom X → F.Dom Y →
    ∀ U V, U ≤ X.full → V ≤ Y.full →
      (F.split X Y).map (F.cut (U * V)) = F.cut U * F.cut V

class StrictMul [F.Sym] : Prop where
  unit_one : F.unit = 1
  split_id (X Y) : F.Dom X → F.Dom Y → F.split X Y = (F.ob X * F.ob Y).id

class StrictTag [C.Tag] [D.Tag] : Prop where
  enter (X r) : F.Dom X → F.arr (X.enter r) = (F.ob X).enter r



class Strict [C.Ab] [D.Ab] [C.Tag] [D.Tag] [F.Sym] [F.PP] : Prop
  extends F.StrictAdd, F.StrictSub, F.StrictQuot, F.StrictMul, F.StrictTag

variable {F} {G : C.Map D}

structure Trans.Monoidal [F.Sym] [G.Sym] (η : F.Trans G) : Prop where
  unit : Conjectures.Bsd.SeedC03.Sheet.Arr.comp G.unit (η.app 1) = F.unit
  split (X Y) : F.Dom X → F.Dom Y →
    Conjectures.Bsd.SeedC03.Sheet.Arr.comp (G.split X Y) (η.app (X * Y)) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (η.app X * η.app Y) (F.split X Y)

end Conjectures.Bsd.SeedC03.Sheet.Map



noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter


structure Charge (C : Sheet) where
  eval : C.Cut → ℝ
  zero : eval ⊥ = 0
  val (U V) : eval (U ⊓ V) + eval (U ⊔ V) = eval U + eval V
  map (f : C.Arr) {U} (h : U ≤ f.src.full) :
    eval (f.map U) + eval (U ⊓ f.ker) = eval U

variable {C : Sheet}

instance : CoeFun C.Charge (fun _ => C.Cut → ℝ) := ⟨Charge.eval⟩

namespace Charge
variable (q : C.Charge)


def obj (X : C.Ob) : ℝ := q X.full

def arr (f : C.Arr) : ℝ := q f.im

def gap (U V : C.Cut) : ℝ := q U - q (U ⊓ V)

def d1 (U V : C.Cut) : ℝ := q.gap U V + q.gap V U

end Charge


class Length (C : Sheet) extends Charge C where
  mono : Monotone eval



instance (C : Sheet) : PartialOrder C.Cut := inferInstance

variable [C.Length]


abbrev Length.charge (C : Sheet) [C.Length] : C.Charge := Length.toCharge

instance : ValLat C.Cut where
  len := Length.charge C
  len_mono := Length.mono
  len_val := (Length.charge C).val


class Ranked (C : Sheet) [C.Length] : Prop where
  strict : StrictMono (len : C.Cut → ℝ)

instance [C.Ranked] : Strict C.Cut := ⟨Ranked.strict⟩

@[simp] theorem Cut.len_bot : len (⊥ : C.Cut) = 0 :=
  (Length.charge C).zero
theorem Cut.len_nonneg (U : C.Cut) : 0 ≤ len U :=
  len_bot (C := C) ▸ len_mono (bot_le (a := U))

instance : PseudoMetricSpace C.Cut where
  dist := d1
  dist_self := d1_self
  dist_comm := d1_comm
  dist_triangle := d1_triangle

theorem Cut.dist_eq (U V : C.Cut) : dist U V = d1 U V := rfl

instance [C.Ranked] : MetricSpace C.Cut where
  eq_of_dist_eq_zero := d1_eq_zero.mp

instance [C.Ranked] : SortMetric C.Cut := rankSortMetric _ Cut.dist_eq
instance [C.Ranked] : OrderClosedTopology C.Cut := SortMetric.closed

theorem Cut.len_lipschitz : LipschitzWith 1 (len : C.Cut → ℝ) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa [Cut.dist_eq, Real.dist_eq] using abs_sub_le_d1 x y

instance : ContinuousLen C.Cut := ⟨Cut.len_lipschitz.continuous⟩

instance : TopologicalLattice C.Cut where
  continuous_inf := by
    change Continuous (Function.uncurry (fun x y : C.Cut => x ⊓ y))
    apply LipschitzWith.continuous (K := 1 + 1)
    apply LipschitzWith.uncurry
    · exact fun z => .of_dist_le_mul fun x y => by
        simpa [Cut.dist_eq] using d1_inf_right_le x y z
    · exact fun z => .of_dist_le_mul fun x y => by
        simpa [Cut.dist_eq] using d1_inf_left_le z x y
  continuous_sup := by
    change Continuous (Function.uncurry (fun x y : C.Cut => x ⊔ y))
    apply LipschitzWith.continuous (K := 1 + 1)
    apply LipschitzWith.uncurry
    · exact fun z => .of_dist_le_mul fun x y => by
        simpa [Cut.dist_eq] using d1_sup_right_le x y z
    · exact fun z => .of_dist_le_mul fun x y => by
        simpa [Cut.dist_eq] using d1_sup_left_le z x y


class Complete (C : Sheet) [C.Length] : Prop extends Ranked C where
  complete (U : C.Cut) : CompleteSpace (Iic U)

instance (U : C.Cut) : ValLat (Iic U) where
  len x := len (x : C.Cut)
  len_mono _ _ h := len_mono h
  len_val x y := len_val (x : C.Cut) y

instance [C.Complete] (U : C.Cut) : RankLat (Iic U) :=
  let := Complete.complete U
  RankLat.of _ Cut.len_bot (fun _ _ => rfl)

instance (U V : C.Cut) : ValLat (Icc U V) where
  len x := len (x : C.Cut) - len U
  len_mono _ _ h := sub_le_sub (len_mono h) le_rfl
  len_val x y := by
    rw [sub_add_sub_comm, sub_add_sub_comm (len (x : C.Cut))]
    exact congrArg (· - _) (len_val (x : C.Cut) y)



instance : SupSet C.Cut := ⟨fun s => Classical.epsilon (IsLUB s)⟩


instance : InfSet C.Cut := ⟨fun s => Classical.epsilon (IsGLB s)⟩

namespace Cut
variable [C.Complete]

theorem isComplete_Iic (U : C.Cut) : IsComplete (Iic U) :=
  completeSpace_coe_iff_isComplete.mp (Complete.complete U)

theorem isComplete {s : Set C.Cut} (hb : BddAbove s) (hc : IsClosed s) :
    IsComplete s := by
  obtain ⟨U, hU⟩ := hb
  intro f hf hf'
  obtain ⟨x, -, hx⟩ := isComplete_Iic U f hf
    (hf'.trans (principal_mono.mpr (fun _ h => hU h)))
  have := hf.1
  exact ⟨x, hc.mem_of_tendsto (tendsto_id'.mpr hx) (le_principal_iff.mp hf'), hx⟩

theorem isComplete_Icc (U V : C.Cut) : IsComplete (Icc U V) :=
  isComplete bddAbove_Icc isClosed_Icc

private theorem supConv {L : Type*} [Lattice L] [MetricSpace L] [SortMetric L]
    (hc : ∀ a b : L, IsComplete (Icc a b)) : SupConvergenceClass L := by
  constructor
  intro a s h
  rcases (atTop : Filter s).eq_or_neBot with hn | hn
  · simp [hn]
  have := SortMetric.closed (L := L)
  obtain ⟨b⟩ := nonempty_of_neBot (atTop : Filter s)
  have c : CauchySeq (Subtype.val : s → L) :=
    SortMetric.cauchy (fun _ _ => id) (by simpa using h.bddAbove)
  obtain ⟨x, -, hx⟩ := hc b a _ c (le_principal_iff.mpr (mem_map.mpr
    (mem_of_superset (mem_atTop b) (fun y hy => ⟨hy, h.1 y.2⟩))))
  change Tendsto _ _ _ at hx
  have hx' : IsLUB s x := by
    constructor
    · exact fun y hy => ge_of_tendsto hx (eventually_ge_atTop (⟨y, hy⟩ : s))
    · exact fun y hy => le_of_tendsto' hx fun i => hy i.2
  rwa [h.unique hx']

instance : SupConvergenceClass C.Cut := supConv isComplete_Icc

instance : InfConvergenceClass C.Cut := by
  have hc (a b : C.Cutᵒᵈ) : IsComplete (Icc a b) := by
    have e : Icc a b = (Icc b.ofDual a.ofDual : Set C.Cut) :=
      Set.ext (fun _ => and_comm)
    rw [e]
    exact isComplete_Icc b.ofDual a.ofDual
  exact ⟨(supConv hc).tendsto_coe_atTop_isLUB⟩

theorem isLUB_sSup_bdd {s : Set C.Cut} (h : BddAbove s) :
    IsLUB s (sSup s) := by
  apply Classical.epsilon_spec
  obtain ⟨U, hU⟩ := h
  let g (x : s) : Iic U := ⟨x.val, hU x.2⟩
  refine ⟨(iSup g).val, ?_, ?_⟩
  · exact fun x hx => le_iSup g ⟨x, hx⟩
  · intro V hV
    apply le_trans _ (inf_le_left (b := U))
    change iSup g ≤ ⟨_, show V ⊓ U ≤ U from inf_le_right⟩
    apply iSup_le
    intro x
    exact le_inf (hV x.2) (hU x.2)

instance : ConditionallyCompleteLattice C.Cut where
  isLUB_csSup _ _ := isLUB_sSup_bdd
  isGLB_csInf s hs _ :=
    Classical.epsilon_spec <| by
      obtain ⟨x, hx⟩ := hs
      exact ⟨_, isLUB_lowerBounds.mp (isLUB_sSup_bdd ⟨x, fun _ h => h hx⟩)⟩

omit [C.Complete] in
lemma gap_Icc {U V : C.Cut} (x y : Icc U V) :
    gap x y = gap (x : C.Cut) y :=
  sub_sub_sub_cancel_right ..

instance (U V : C.Cut) [Fact (U ≤ V)] : RankLat (Icc U V) where
  len_bot := sub_self _
  dist_eq_d1 x y := by rw [Subtype.dist_eq, dist_eq, d1, d1, gap_Icc, gap_Icc]
  strict := ⟨fun _ _ h => sub_lt_sub_right (Ranked.strict h) _⟩
  complete := (isComplete_Icc U V).completeSpace_coe

end Cut


def Ob.rk (X : C.Ob) : ℝ := len X.full


instance : Len C.Arr := ⟨fun f => len f.im⟩

@[simp] theorem Ob.len_full (X : C.Ob) : len X.full = X.rk := rfl
@[simp] theorem Arr.len_im (f : C.Arr) : len f.im = len f := rfl

theorem Ob.rk_nonneg (X : C.Ob) : 0 ≤ X.rk := X.full.len_nonneg
theorem Arr.len_nonneg (f : C.Arr) : 0 ≤ len f := f.im.len_nonneg

theorem Arr.len_map_add (f : C.Arr) {U} (h : U ≤ f.src.full) :
    len (f.map U) + len (U ⊓ f.ker) = len U :=
  (Length.charge C).map f h

end Conjectures.Bsd.SeedC03.Sheet



noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR


class ProductLength (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] : Prop where
  len_one : len (1 : C.Cut) = 1
  len_mul {X Y : C.Ob} {U V : C.Cut} :
    U ≤ X.full → V ≤ Y.full → len (U * V) = len U * len V

end Conjectures.Bsd.SeedC03.Sheet











noncomputable section
open Set Filter Topology

namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet}

namespace Charge


def Strict (q : C.Charge) (U : C.Cut) : Prop :=
  StrictMonoOn q (Iic U)


structure CompleteOn (q : C.Charge) (U : C.Cut) : Prop where
  strict : q.Strict U
  complete (a : ℕ → C.Cut) :
    (∀ n, a n ≤ U) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, q.d1 (a i) (a j) < ε) →
    ∃ x ≤ U, Tendsto (fun i ↦ q.d1 (a i) x) atTop (𝓝 0)

end Charge

end Conjectures.Bsd.SeedC03.Sheet














noncomputable section

namespace Conjectures.Bsd.SeedC03.Sheet

universe u v


structure Center (C : Sheet) where
  app : C.Ob → C.Arr
  on (X) : Conjectures.Bsd.SeedC03.Sheet.Arr.On (app X) X X
  natural (f : C.Arr) : Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (app f.src) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (app f.tgt) f
  stable (X U) : U ≤ X.full → (app X).map U ≤ U

class Linear (C : Sheet) (K : Type u) [Field K] where
  scalar : K → C.Center
  add (X a b) : (scalar (a + b)).app X = (scalar a).app X + (scalar b).app X
  mul (X a b) : (scalar (a * b)).app X = Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((scalar a).app X) ((scalar b).app X)
  one (X) : (scalar 1).app X = X.id

variable {C D : Sheet} {K : Type u} [Field K]

def Ob.sca [C.Linear K] (X : C.Ob) (a : K) : C.Arr :=
  (Linear.scalar a).app X

instance [C.Linear K] : SMul K C.Arr :=
  ⟨fun a f => Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.tgt.sca a) f⟩

class Compatible (C : Sheet) (K : Type u) [Field K] [C.Tensor] [C.Linear K] : Prop where
  tensor (X Y : C.Ob) (a : K) : (X * Y).sca a = X.sca a * Y.id

class Map.Linear (F : C.Map D) (K : Type u) [Field K] [C.Linear K] [D.Linear K] : Prop where
  sca (X) : F.Dom X → ∀ a : K, F.arr (X.sca a) = (F.ob X).sca a


def Map.SemiLinear (F : C.Map D) {L : Type v} [Field L] [C.Linear K] [D.Linear L]
    (σ : K →+* L) : Prop :=
  ∀ X, F.Dom X → ∀ a : K, F.arr (X.sca a) = (F.ob X).sca (σ a)

end Conjectures.Bsd.SeedC03.Sheet












noncomputable section
namespace Conjectures.Bsd.SeedC03
open MeasureTheory Set
open scoped ENNReal NNReal

structure SLaw where
  μ : Measure ℝ
  [finite : IsFiniteMeasure μ]
  integrable : Integrable (fun x ↦ x) μ

instance slawFinite (a : SLaw) : IsFiniteMeasure a.μ := a.finite

namespace SLaw

lemma ext {a b : SLaw} (h : a.μ = b.μ) : a = b := by
  cases a; cases b; cases h; rfl

instance : Zero SLaw := ⟨⟨0, by simp⟩⟩
instance : Add SLaw :=
  ⟨fun a b ↦ ⟨a.μ + b.μ, a.integrable.add_measure b.integrable⟩⟩

def dirac (t : ℝ) : SLaw := ⟨Measure.dirac t, integrable_dirac (by simp)⟩

instance : One SLaw := ⟨dirac 0⟩
instance : Mul SLaw :=
  ⟨fun a b ↦ ⟨a.μ.conv b.μ, by
    unfold Measure.conv
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    exact (a.integrable.comp_fst _).add (b.integrable.comp_snd _)⟩⟩

instance : SMul ℝ≥0 SLaw :=
  ⟨fun c a ↦ ⟨c • a.μ, a.integrable.smul_measure ENNReal.coe_ne_top⟩⟩

@[simp] lemma μ_zero : (0 : SLaw).μ = 0 := rfl
@[simp] lemma μ_add (a b : SLaw) : (a + b).μ = a.μ + b.μ := rfl
@[simp] lemma μ_dirac (t) : (dirac t).μ = Measure.dirac t := rfl
@[simp] lemma μ_one : (1 : SLaw).μ = Measure.dirac 0 := rfl
@[simp] lemma μ_mul (a b : SLaw) : (a * b).μ = a.μ.conv b.μ := rfl
@[simp] lemma μ_smul (c : ℝ≥0) (a : SLaw) : (c • a).μ = c • a.μ := rfl

instance : CommSemiring SLaw :=
  { nsmul := nsmulRec
    , zero_add := fun a => ext (zero_add a.μ)
    , add_zero := fun a => ext (add_zero a.μ)
    , add_comm := fun a b => ext (add_comm a.μ b.μ)
    , add_assoc := fun a b c => ext (add_assoc a.μ b.μ c.μ)
    , one_mul := fun a => ext (Measure.dirac_zero_conv a.μ)
    , mul_one := fun a => ext (Measure.conv_dirac_zero a.μ)
    , mul_comm := fun a b => ext (Measure.conv_comm a.μ b.μ)
    , mul_assoc := fun a b c => ext (Measure.conv_assoc a.μ b.μ c.μ)
    , zero_mul := fun a => ext (Measure.zero_conv a.μ)
    , mul_zero := fun a => ext (Measure.conv_zero a.μ)
    , left_distrib := fun a b c => ext (Measure.conv_add a.μ b.μ c.μ)
    , right_distrib := fun a b c => ext (Measure.add_conv a.μ b.μ c.μ)
    }
instance : Module ℝ≥0 SLaw :=
  Function.Injective.module ℝ≥0 ⟨⟨μ, μ_zero⟩, μ_add⟩ (fun _ _ h ↦ ext h) μ_smul

instance : IsScalarTower ℝ≥0 SLaw SLaw where
  smul_assoc c a b := ext (Measure.conv_smul_left a.μ b.μ c)

instance : Inhabited SLaw := ⟨0⟩

def mass (a : SLaw) : ℝ := a.μ.real univ
def moment (a : SLaw) : ℝ := ∫ x, x ∂a.μ
def call (a : SLaw) (t : ℝ) : ℝ := ∫ x, max (x - t) 0 ∂a.μ
def put (a : SLaw) (t : ℝ) : ℝ := ∫ x, max (t - x) 0 ∂a.μ
def dev (a : SLaw) (t : ℝ) : ℝ := ∫ x, |x - t| ∂a.μ




def quant (a : SLaw) (r : ℝ) : ℝ :=
  if 0 < r ∧ r < a.mass then sSup {t | r ≤ a.μ.real (Ici t)} else 0

instance : TopologicalSpace SLaw :=
  TopologicalSpace.induced (fun a ↦ (a.call, a.put)) inferInstance


def scale (a : SLaw) (c : ℝ) : SLaw := c.toNNReal • a

def normalize (a : SLaw) : SLaw := a.scale a.mass⁻¹
def restrict (a : SLaw) (s : Set ℝ) : SLaw := ⟨a.μ.restrict s, a.integrable.restrict⟩

def map (a : SLaw) (f : ℝ → ℝ) (hf : Integrable f a.μ) : SLaw :=
  ⟨a.μ.map f, (integrable_map_measure (by fun_prop) hf.aemeasurable).2 hf⟩

def shift (a : SLaw) (t : ℝ) : SLaw := a * dirac t
def dilate (a : SLaw) (c : ℝ) : SLaw := a.map (c * ·) (a.integrable.const_mul c)
def reflect (a : SLaw) : SLaw := a.map (- ·) a.integrable.neg


def TailLE (a b : SLaw) : Prop :=
  ∀ t : ℝ, a.μ.real (Ici t) ≤ b.μ.real (Ici t)

def CallLE (a b : SLaw) : Prop := ∀ t, a.call t ≤ b.call t
def PutLE (a b : SLaw) : Prop := ∀ t, a.put t ≤ b.put t


def Lower (a : SLaw) (l : ℝ) : Prop := ∀ᵐ x ∂a.μ, l ≤ x

def Upper (a : SLaw) (u : ℝ) : Prop := ∀ᵐ x ∂a.μ, x ≤ u



def UI {ι : Type*} (a : ι → SLaw) (l : Filter ι) : Prop :=
  (∃ C, ∀ᶠ i in l, (a i).mass ≤ C) ∧
  ∀ ε : ℝ, 0 < ε → ∃ t, ∀ᶠ i in l, (a i).call t ≤ ε ∧ (a i).put (-t) ≤ ε

end SLaw
end Conjectures.Bsd.SeedC03



noncomputable section
namespace Conjectures.Bsd.SeedC03
open Set Conjectures.Bsd.SeedC03.HeckeWeil.AR

structure Deg (L : Type*) (V : Type*) where
  Reg : L → Prop
  deg : L → V

namespace Deg

variable {L M V : Type*}

section
variable (D : Deg L V)

def comap (g : M → L) : Deg M V where
  Reg x := D.Reg (g x)
  deg x := D.deg (g x)

def plus [Add V] (f : L → V) : Deg L V where
  Reg := D.Reg
  deg x := D.deg x + f x

def restrict (p : L → Prop) : Deg L V where
  Reg x := D.Reg x ∧ p x
  deg := D.deg

def map {W : Type*} (f : V → W) : Deg L W where
  Reg := D.Reg
  deg x := f (D.deg x)

def interval [Preorder L] [Sub V] (x y : L) : Deg (Icc x y) V where
  Reg z := D.Reg z
  deg z := D.deg z - D.deg x

def ofFun (f : L → V) : Deg L V where
  Reg _ := True
  deg := f

instance [Zero V] : Zero (Deg L V) := ⟨ofFun (fun _ ↦ 0)⟩

instance [Add V] : Add (Deg L V) :=
  ⟨fun D E ↦ ⟨fun x ↦ D.Reg x ∧ E.Reg x, fun x ↦ D.deg x + E.deg x⟩⟩

open Classical in
def edeg (x : L) : WithBot V := if D.Reg x then ↑(D.deg x) else ⊥

structure Same (E : Deg L V) : Prop where
  iff (x) : D.Reg x ↔ E.Reg x
  eq {x} : D.Reg x → D.deg x = E.deg x

structure Law [Max L] [Min L] [Bot L] [Add V] [Zero V] [LE V] : Prop where
  sup {x y} : D.Reg x → D.Reg y → D.Reg (x ⊔ y)
  inf {x y} : D.Reg x → D.Reg y → D.Reg (x ⊓ y)
  bot : D.Reg ⊥
  deg_bot : D.deg ⊥ = 0
  supermod {x y} : D.Reg x → D.Reg y →
    D.deg x + D.deg y ≤ D.deg (x ⊓ y) + D.deg (x ⊔ y)

end

variable (D : Deg L ℝ)

section
variable [Lattice L] [OrderBot L] [TopologicalSpace L]

structure Good : Prop extends D.Law where
  closed : IsClosed {p : L × ℝ | D.Reg p.1 ∧ p.2 ≤ D.deg p.1}
  bdd : ∃ C : ℝ, ∀ ⦃x⦄, D.Reg x → D.deg x ≤ C
  host : ∃ x, ∀ ⦃y⦄, D.Reg y → y ≤ x := by exact ⟨⊤, fun _ _ ↦ le_top⟩

structure FullOn (x : L) : Prop extends D.Good where
  top : D.Reg x
  le {y} : D.Reg y → y ≤ x := by intros; exact le_top

abbrev Full [OrderTop L] : Prop := D.FullOn ⊤

end

structure Increment [LE L] [Len L] (E : Deg L ℝ) (l u : ℝ) : Prop where
  iff (x) : D.Reg x ↔ E.Reg x
  lower {x y} : D.Reg x → D.Reg y → x ≤ y →
    l * (len y - len x) ≤ E.deg y - D.deg y - (E.deg x - D.deg x)
  upper {x y} : D.Reg x → D.Reg y → x ≤ y →
    E.deg y - D.deg y - (E.deg x - D.deg x) ≤ u * (len y - len x)

variable [Len L]

def shift (c : ℝ) : Deg L ℝ := D.plus fun x ↦ c * len x

def score (t : ℝ) (x : L) : ℝ := D.deg x - t * len x

def H (t : ℝ) : ℝ := sSup (D.score t '' {x | D.Reg x})

def Opt (t : ℝ) (x : L) : Prop := D.Reg x ∧ D.score t x = D.H t


def slope : SLaw := Classical.epsilon (fun σ ↦ σ.call = D.H)

variable [Nonempty L]


def hi (t : ℝ) : L :=
  Classical.epsilon (fun x ↦ D.Opt t x ∧ ∀ y, D.Opt t y → len y ≤ len x)


def lo (t : ℝ) : L :=
  Classical.epsilon (fun x ↦ D.Opt t x ∧ ∀ y, D.Opt t y → len x ≤ len y)

end Deg
end Conjectures.Bsd.SeedC03



noncomputable section
namespace Conjectures.Bsd.SeedC03
open Sheet




structure Coh.Over (G : Sheet) [G.Tensor] [G.Length] where
  C : Sheet
  [ab : C.Ab]
  [tensor : C.Tensor]
  [rightExact : C.RightExact]
  [rectangle : C.Rectangle]
  η : C.Map G
  [total : η.Total]
  [pp : η.PP]
  [sym : η.Sym]
  charge : C.Charge
  Bundle : C.Ob → Prop
  bundle_iff (A) : Bundle A ↔ ∀ ⦃U⦄, U ≤ A.full → η.cut U = ⊥ → U = ⊥
  pos (A) : (η.ob A).rk = 0 → A.full ≠ ⊥ → 0 < charge.obj A
  torsion (A : C.Ob) : ∃ U, U ≤ A.full ∧ η.cut U = ⊥ ∧ Bundle (A.quot U)
  cover (A) : ∃ p : C.Arr, p.tgt = A ∧ Bundle p.src ∧ p.Epi
  one : Bundle 1
  mul {A B} : Bundle A → Bundle B → Bundle (A * B)
  flat {A} : Bundle A → A.Flat
  d_mul {A} (h : Bundle A) (B) :
    charge.obj (A * B) = (η.ob A).rk * charge.obj B + charge.obj A * (η.ob B).rk


structure Coh where
  G : Sheet
  [gAb : G.Ab]
  [gTensor : G.Tensor]
  [gBiexact : G.Biexact]
  [gRectangle : G.Rectangle]
  [gStrictZero : G.StrictZero]
  [gTag : G.Tag]
  [gLength : G.Length]
  [gRanked : G.Ranked]
  [gProductLength : G.ProductLength]
  ov : Conjectures.Bsd.SeedC03.Coh.Over G

namespace Coh

instance (W : Coh) : W.G.Ab := W.gAb
instance (W : Coh) : W.G.Tensor := W.gTensor
instance (W : Coh) : W.G.Biexact := W.gBiexact
instance (W : Coh) : W.G.Rectangle := W.gRectangle
instance (W : Coh) : W.G.StrictZero := W.gStrictZero
instance (W : Coh) : W.G.Tag := W.gTag
instance (W : Coh) : W.G.Length := W.gLength
instance (W : Coh) : W.G.Ranked := W.gRanked
instance (W : Coh) : W.G.ProductLength := W.gProductLength

end Coh

def Coh.over (W : Coh) : @Coh.Over W.G W.gTensor W.gLength := W.ov

namespace Coh

abbrev Over.coh {G : Sheet} [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero]
    [G.Tag] [G.Length] [G.Ranked] [G.ProductLength]
    (O : Over G) : Coh := ⟨G, O⟩

variable (W : Coh)



def C : Sheet := W.over.C

instance : W.C.Ab := W.over.ab
instance : W.C.Tensor := W.over.tensor
instance : W.C.RightExact := W.over.rightExact
instance : W.C.Rectangle := W.over.rectangle


def η : W.C.Map W.G := W.over.η

instance : W.η.Total := W.over.total
instance : W.η.PP := W.over.pp
instance : W.η.Sym := W.over.sym

def charge : W.C.Charge := W.over.charge
def Bundle : W.C.Ob → Prop := W.over.Bundle

def d (A : W.C.Ob) : ℝ := W.charge A.full
def r (A : W.C.Ob) : ℝ := (W.η.ob A).rk


def Tor (A : W.C.Ob) : Prop := W.r A = 0

theorem bundle_iff (A) :
    W.Bundle A ↔ ∀ ⦃U⦄, U ≤ A.full → W.η.cut U = ⊥ → U = ⊥ :=
  W.over.bundle_iff A

theorem tor_pos {A} (h : W.Tor A) : A.full ≠ ⊥ → 0 < W.d A :=
  W.over.pos A h

theorem exists_torsion (A : W.C.Ob) :
    ∃ U, U ≤ A.full ∧ W.η.cut U = ⊥ ∧ W.Bundle (A.quot U) :=
  W.over.torsion A

theorem exists_cover (A) : ∃ p : W.C.Arr, p.tgt = A ∧ W.Bundle p.src ∧ p.Epi :=
  W.over.cover A

theorem bundle_one : W.Bundle 1 := W.over.one

theorem Bundle.mul {W : Coh} {A B} (hA : W.Bundle A) (hB : W.Bundle B) :
    W.Bundle (A * B) :=
  W.over.mul hA hB

theorem Bundle.flat {W : Coh} {A} (h : W.Bundle A) : A.Flat :=
  W.over.flat h

theorem d_mul {A} (hA : W.Bundle A) (B) :
    W.d (A * B) = W.r A * W.d B + W.d A * W.r B :=
  W.over.d_mul hA B


structure Saturated (A : W.C.Ob) (U : W.C.Cut) : Prop where
  le : U ≤ A.full
  bundle : W.Bundle (A.quot U)


def sat (A : W.C.Ob) (X : W.G.Cut) : W.C.Cut :=
  Classical.epsilon fun U => W.Saturated A U ∧ W.η.cut U = X


def pre (A : W.C.Ob) (X : W.G.Cut) : W.C.Ob := A.sub (W.sat A X)


def post (A : W.C.Ob) (X : W.G.Cut) : W.C.Ob := A.quot (W.sat A X)


def inc (A : W.C.Ob) (X : W.G.Cut) : W.C.Arr := A.incl (W.sat A X)


def proj (A : W.C.Ob) (X : W.G.Cut) : W.C.Arr := A.proj (W.sat A X)


structure Host (A : W.C.Ob) (X : W.G.Cut) : Prop where
  bundle : W.Bundle A
  le : X ≤ (W.η.ob A).full


structure Reg (A : W.C.Ob) (X : W.G.Cut) : Prop extends W.Host A X where
  lift : ∃ U, U ≤ A.full ∧ W.η.cut U = X


structure Visible (A : W.C.Ob) (X : W.G.Cut) : Prop extends W.Host A X where
  mem_closure : X ∈ closure {Y | W.Reg A Y}


def deg (A : W.C.Ob) (X : W.G.Cut) : ℝ := W.charge (W.sat A X)


structure Integral (A B : W.C.Ob) (g : W.G.Arr) : Prop where
  left : W.Bundle A
  right : W.Bundle B
  on : Conjectures.Bsd.SeedC03.Sheet.Arr.On g (W.η.ob A) (W.η.ob B)
  lift : ∃ f, (Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B) ∧ W.η.arr f = g

open Classical in

def lift (A B : W.C.Ob) (g : W.G.Arr) : W.C.Arr :=
  if h : W.Integral A B g then h.lift.choose else A.zero B


structure Below (A B : W.C.Ob) : Prop
    extends W.Integral A B (W.η.ob A).id


def incl (A B : W.C.Ob) : W.C.Arr := W.lift A B (W.η.ob A).id


structure Line (L : W.C.Ob) : Prop where
  bundle : W.Bundle L
  eta : W.η.ob L = 1


def transport (A : W.C.Ob) (g : W.G.Arr) : W.C.Ob :=
  have : Nonempty W.C.Ob := ⟨0⟩
  Classical.epsilon fun B => ∃ f, (Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B) ∧ f.Iso ∧ W.η.arr f = g


class Metric : Prop where
  complete : W.G.Complete
  closed {A} : W.Bundle A →
    IsClosed {p : W.G.Cut × ℝ | W.Reg A p.1 ∧ p.2 ≤ W.deg A p.1}
  bdd {A} : W.Bundle A → ∃ c, ∀ ⦃X⦄, W.Reg A X → W.deg A X ≤ c

instance (W : Coh) [inst : W.Metric] : W.G.Complete := inst.complete

class Dense : Prop where
  visible {A X} : W.Host A X → W.Visible A X

class TorComplete : Prop where
  completeOn {A} : W.Tor A → W.charge.CompleteOn A.full

class Strict where
  [tag : W.C.Tag]
  [zero : W.C.StrictZero]
  [strict : W.η.Strict]
  roof : W.C.Ob → W.C.Arr
  roof_tgt (A) : (roof A).tgt = A
  roof_src (A) : W.Bundle (roof A).src
  roof_epi (A) : (roof A).Epi
  roof_id {A} : W.Bundle A → roof A = A.id
  rename {p : W.C.Arr} {i : W.G.Arr} :
    p.Epi → W.Bundle p.src → i.Iso → i.src = W.η.ob p.tgt →
    ∃ f : W.C.Arr, f.src = p.tgt ∧ f.Iso ∧ W.η.arr f = i ∧
      (¬ W.Bundle p.tgt → Conjectures.Bsd.SeedC03.Sheet.Arr.comp f p = roof f.tgt)
  compare {f : W.C.Arr} :
    f.Iso → W.η.arr f = (W.η.ob f.src).id →
    (¬ W.Bundle f.src → Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (roof f.src) = roof f.tgt) →
    f = f.src.id
  roof_mul {A B} :
    ¬ W.Bundle (A * B) → roof (A * B) = roof A * roof B
  roof_plus (A B) : roof (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus A B) = Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus (roof A) (roof B)
  roof_tag (A r) :
    (roof (A.tag r)).src = (roof A).src.tag r ∧
      Conjectures.Bsd.SeedC03.Sheet.Arr.comp (roof (A.tag r)) ((roof A).src.enter r) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (A.enter r) (roof A)
  roof_quot {A : W.C.Ob} {U} :
    U ≤ A.full → ¬ W.Bundle (A.quot U) → roof (A.quot U) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (A.proj U) (roof A)
  roof_sub {A : W.C.Ob} {U} :
    U ≤ A.full → ¬ W.Bundle (A.sub U) →
    Conjectures.Bsd.SeedC03.Sheet.Arr.comp (A.incl U) (roof (A.sub U)) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (roof A) ((roof A).src.incl ((roof A).comap U))

instance (W : Coh) [inst : W.Strict] : W.C.Tag := inst.tag
instance (W : Coh) [inst : W.Strict] : W.C.StrictZero := inst.zero
instance (W : Coh) [inst : W.Strict] : W.η.Strict := inst.strict

def roof [W.Strict] : W.C.Ob → W.C.Arr := Strict.roof

end Coh
end Conjectures.Bsd.SeedC03





noncomputable section
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable (W : Coh)



def D (A : W.C.Ob) : Deg W.G.Cut ℝ := ⟨W.Reg A, W.deg A⟩

@[simp] lemma D_Reg (A : W.C.Ob) : (W.D A).Reg = W.Reg A := rfl
@[simp] lemma D_deg (A : W.C.Ob) : (W.D A).deg = W.deg A := rfl

def slope (A : W.C.Ob) : SLaw := (W.D A).slope


class TensorCompat : Prop where
  mul {A B} : W.Bundle A → W.Bundle B → W.slope (A*B) = W.slope A * W.slope B

lemma slope_mul [W.TensorCompat] {A B} (hA : W.Bundle A) (hB : W.Bundle B) :
    W.slope (A*B) = W.slope A * W.slope B :=
  TensorCompat.mul hA hB


structure Semi (A : W.C.Ob) (t : ℝ) : Prop where
  bundle : W.Bundle A
  eq : W.d A = t * W.r A
  le {X} : W.Reg A X → W.deg A X ≤ t * len X


def Neutral (A : W.C.Ob) : Prop := W.Semi A 0

variable {W} {A : W.C.Ob}

lemma Neutral.semi (h : W.Neutral A) : W.Semi A 0 := h

lemma Neutral.bundle (h : W.Neutral A) : W.Bundle A := h.semi.bundle

lemma Neutral.eq (h : W.Neutral A) : W.d A = 0 := h.semi.eq.trans (zero_mul _)

lemma Neutral.le (h : W.Neutral A) {X} (hx : W.Reg A X) : W.deg A X ≤ 0 :=
  (h.semi.le hx).trans (zero_mul _).le

lemma neutral_iff :
    W.Neutral A ↔
      W.Bundle A ∧ W.d A = 0 ∧ ∀ X, W.Reg A X → W.deg A X ≤ 0 :=
  ⟨fun h => ⟨h.bundle, h.eq, fun _ hx => h.le hx⟩,
   fun ⟨b, e, l⟩ => ⟨b, e.trans (zero_mul _).symm, fun hx => (l _ hx).trans (zero_mul _).ge⟩⟩

end Conjectures.Bsd.SeedC03.Coh














noncomputable section
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Filter Topology

variable (W : Coh)


structure Rational (A B : W.C.Ob) (g : W.G.Arr) : Prop where
  left : W.Bundle A
  right : W.Bundle B
  on : Conjectures.Bsd.SeedC03.Sheet.Arr.On g (W.η.ob A) (W.η.ob B)
  graph : W.Reg (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus A B) g.graph


def pole (A B : W.C.Ob) (g : W.G.Arr) : ℝ :=
  W.d A - W.deg (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus A B) g.graph


structure Comm (A B : W.C.Ob) : Prop
  extends W.Rational A B (W.η.ob A).id


def formGap (A B : W.C.Ob) : ℝ :=
  W.pole A B (W.η.ob A).id

def formDist (A B : W.C.Ob) : ℝ := W.formGap A B + W.formGap B A


def meet (A B : W.C.Ob) : W.C.Ob :=
  have : Nonempty W.C.Ob := ⟨A⟩
  Classical.epsilon fun C => W.Below C A ∧ W.Below C B ∧
    (∀ D, W.Below D A → W.Below D B → W.Below D C)


def join (A B : W.C.Ob) : W.C.Ob :=
  have : Nonempty W.C.Ob := ⟨A⟩
  Classical.epsilon fun C => W.Below A C ∧ W.Below B C ∧
    (∀ D, W.Below A D → W.Below B D → W.Below C D)


def domain (A B : W.C.Ob) (g : W.G.Arr) : W.C.Ob :=
  A.sub ((A.fst B).map (W.sat (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus A B) g.graph))


def band (A B : W.C.Ob) : W.C.Ob :=
  B.quot (W.incl A B).im

def bandProj (A B : W.C.Ob) : W.C.Arr := B.proj (W.incl A B).im


def bandCut (A B C : W.C.Ob) : W.C.Cut :=
  (W.bandProj A B).map (W.incl C B).im


def bandForm (A B : W.C.Ob) (U : W.C.Cut) : W.C.Ob :=
  B.sub ((W.bandProj A B).comap U)



class FormComplete : Prop where
  inc (f : ℕ → W.C.Ob) (c : ℝ) :
    (∀ n, W.Below (f n) (f (n+1))) → Tendsto (W.d ∘ f) atTop (𝓝 c) →
    ∃ A, (∀ n, W.Below (f n) A) ∧ W.d A = c
  dec (f : ℕ → W.C.Ob) (c : ℝ) :
    (∀ n, W.Below (f (n+1)) (f n)) → Tendsto (W.d ∘ f) atTop (𝓝 c) →
    ∃ A, (∀ n, W.Below A (f n)) ∧ W.d A = c

variable (V : Coh) [W.Strict] [V.Strict]


structure Map where
  c : W.C.Map V.C
  g : W.G.Map V.G
  [ct : c.Total]
  [cp : c.PP]
  [cs : c.Sym]
  [cs' : c.Strict]
  [gt : g.Total]
  [gp : g.PP]
  [gs : g.Sym]
  [gs' : g.Strict]
  eta_ob (A) : V.η.ob (c.ob A) = g.ob (W.η.ob A)
  eta_arr (f) : V.η.arr (c.arr f) = g.arr (W.η.arr f)
  rk (X) : (g.ob X).rk = X.rk
  d (A) : V.d (c.ob A) = W.d A
  bundle {A} : W.Bundle A → V.Bundle (c.ob A)
  roof (A) : c.arr (W.roof A) = V.roof (c.ob A)

namespace Map

instance {W V : Coh} [W.Strict] [V.Strict] (F : Map W V) : F.c.Total := F.ct
instance {W V : Coh} [W.Strict] [V.Strict] (F : Map W V) : F.c.PP := F.cp
instance {W V : Coh} [W.Strict] [V.Strict] (F : Map W V) : F.c.Sym := F.cs
instance {W V : Coh} [W.Strict] [V.Strict] (F : Map W V) : F.c.Strict := F.cs'
instance {W V : Coh} [W.Strict] [V.Strict] (F : Map W V) : F.g.Total := F.gt
instance {W V : Coh} [W.Strict] [V.Strict] (F : Map W V) : F.g.PP := F.gp
instance {W V : Coh} [W.Strict] [V.Strict] (F : Map W V) : F.g.Sym := F.gs
instance {W V : Coh} [W.Strict] [V.Strict] (F : Map W V) : F.g.Strict := F.gs'

variable {W V}


structure Over (F : Map W V) (g : W.G.Map V.G) [g.PP] : Prop where
  ob (X) : F.g.ob X = g.ob X
  arr (f) : F.g.arr f = g.arr f
  cut (U) : F.g.cut U = g.cut U

abbrev changeG (F : Map W V) (g : W.G.Map V.G)
    [g.Total] [g.PP] [g.Sym] [g.Strict]
    (h : F.Over g) : Map W V where
  c := F.c
  g := g
  eta_ob A := (F.eta_ob A).trans (h.ob _)
  eta_arr f := (F.eta_arr f).trans (h.arr _)
  rk X := by rw [← h.ob]; exact F.rk X
  d := F.d
  bundle := F.bundle
  roof := F.roof

end Map

end Conjectures.Bsd.SeedC03.Coh



noncomputable section
namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

structure Pens (ι : Type*) (L : Type*) where
  w : ι → ℝ
  tgt : ι → L

namespace Pens

variable {ι κ L M : Type*}

def empty : Pens Empty L := ⟨Empty.elim, Empty.elim⟩

def single (w : ℝ) (x : L) : Pens Unit L := ⟨fun _ ↦ w, fun _ ↦ x⟩

variable (p : Pens ι L)

def Nonneg : Prop := ∀ i, 0 ≤ p.w i

def map (f : L → M) : Pens ι M := ⟨p.w, f ∘ p.tgt⟩

def scale (c : ℝ) : Pens ι L := ⟨fun i ↦ c * p.w i, p.tgt⟩

def reindex (f : κ → ι) : Pens κ L := ⟨p.w ∘ f, p.tgt ∘ f⟩

def append (q : Pens κ L) : Pens (ι ⊕ κ) L :=
  ⟨Sum.elim p.w q.w, Sum.elim p.tgt q.tgt⟩

def push (w : ℝ) (x : L) : Pens (ι ⊕ Unit) L := p.append (single w x)


def mass [Fintype ι] : ℝ := ∑ i, p.w i

def loss [Fintype ι] [Min L] [Len L] (x : L) : ℝ :=
  ∑ i, p.w i * (len x - len (x ⊓ p.tgt i))

instance [TopologicalSpace L] : TopologicalSpace (Pens ι L) :=
  TopologicalSpace.induced (fun p ↦ (p.w, p.tgt)) inferInstance

end Pens

namespace Deg

variable {L ι : Type*} (D : Deg L ℝ)



structure Weak [Lattice L] [OrderBot L] [TopologicalSpace L] : Prop
    extends D.Law where
  usc : UpperSemicontinuousOn D.deg {x | D.Reg x}
  bdd : ∃ C : ℝ, ∀ ⦃x⦄, D.Reg x → D.deg x ≤ C
  host : ∃ h : L, ∀ ⦃x⦄, D.Reg x → x ≤ h

variable [Min L] [Len L]

section
variable [Fintype ι] (p : Pens ι L)

def penalize : Deg L ℝ where
  Reg := D.Reg
  deg x := D.deg x - p.loss x

def pObj (t : ℝ) (x : L) : ℝ := D.deg x + t * len x - p.loss x

def P (t : ℝ) : ℝ := (D.penalize p).H (-t)

def POpt (t : ℝ) (x : L) : Prop := D.Reg x ∧ D.pObj p t x = D.P p t

def PHi [Nonempty L] (t : ℝ) : L := (D.penalize p).hi (-t)

def PLo [Nonempty L] (t : ℝ) : L := (D.penalize p).lo (-t)

def clampedObj (t : ℝ) (a b : L) (R : ℝ) (x : L) : ℝ :=
  D.pObj ((p.push R a).push R b) (t + R) x - R * len a

def clamped (t : ℝ) (a b : L) (R : ℝ) : ℝ :=
  D.P ((p.push R a).push R b) (t + R) - R * len a

end

def pinCost (x : L) (t s : ℝ) : ℝ :=
  t * len x - D.P (.single (t + s) x) t

end Deg
end Conjectures.Bsd.SeedC03











noncomputable section
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet
variable (W V : Coh) [W.Strict] [V.Strict]


structure Strong extends W.Map V where
  P_fin {A} (h : W.Bundle A) {n : ℕ} (p : Pens (Fin n) W.G.Cut) (t : ℝ) :
    p.Nonneg → (∀ i, p.tgt i ≤ (W.η.ob A).full) →
    (V.D (c.ob A)).P (p.map g.cut) t = (W.D A).P p t

namespace Strong

abbrev changeG {W V : Coh} [W.Strict] [V.Strict] (F : Strong W V) (g : W.G.Map V.G)
    [g.Total] [g.PP] [g.Sym] [g.Strict]
    (h : F.toMap.Over g) : Strong W V where
  toMap := F.toMap.changeG g h
  P_fin {A} ha _ p t nn le :=
    show (V.D (F.c.ob A)).P (p.map g.cut) t = _ from by
      rw [← funext h.cut]
      exact F.P_fin ha p t nn le




structure Builder (g : W.G.Map V.G) [g.Total] [g.PP] [g.Sym] [g.Strict]
    (R : W.C.Ob → V.C.Ob → Prop) : Prop where
  rk (X) : (g.ob X).rk = X.rk
  bundle {A A'} : R A A' → W.Bundle A ∧ V.Bundle A'
  η {A A'} : R A A' → V.η.ob A' = g.ob (W.η.ob A)
  one : R 1 1
  mul {A A' B B'} : R A A' → R B B' → R (A * B) (A' * B')
  plus {A A' B B'} : R A A' → R B B' → R (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus A B) (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus A' B')
  ess {A} : W.Bundle A → ∃ B B' f, R B B' ∧ (Conjectures.Bsd.SeedC03.Sheet.Arr.On f B A) ∧ f.Iso
  P_fin {A A'} (h : R A A') {n : ℕ} (p : Pens (Fin n) W.G.Cut) (t : ℝ) :
    p.Nonneg → (∀ i, p.tgt i ≤ (W.η.ob A).full) →
    (V.D A').P (p.map g.cut) t = (W.D A).P p t



class BuildTheory : Prop where
  build {W V : Coh} [W.Strict] [V.Strict] [W.Metric] [V.Metric]
    {g : W.G.Map V.G} [g.Total] [g.PP] [g.Sym] [g.Strict] {R} :
    Builder W V g R → ∃ F : Strong W V, F.toMap.Over g ∧
      ∀ ⦃A A'⦄, R A A' → F.c.ob A = A'

end Strong
end Conjectures.Bsd.SeedC03.Coh
















namespace Conjectures.Bsd.SeedC03

open scoped Quaternion


structure QMat (ι κ : Type) where
  toMatrix : Matrix ι κ ℍ
  isFinite : ∃ s : Finset ι, ∃ t : Finset κ,
    ∀ ⦃i j⦄, toMatrix i j ≠ 0 → i ∈ s ∧ j ∈ t



abbrev QRow (ι : Type) := QMat Unit ι


abbrev QCol (ι : Type) := QMat ι Unit

namespace QMat

variable {ι κ γ : Type}

instance : CoeFun (QMat ι κ) (fun _ => ι → κ → ℍ) := ⟨fun A => A.toMatrix⟩

theorem toMatrix_injective :
    Function.Injective (toMatrix : QMat ι κ → Matrix ι κ ℍ) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl
  rfl

theorem ext {A B : QMat ι κ} (h : ∀ i j, A i j = B i j) : A = B :=
  toMatrix_injective (Matrix.ext h)


def Rows (A : QMat ι κ) (s : Finset ι) : Prop := ∀ ⦃i j⦄, A i j ≠ 0 → i ∈ s


def Cols (A : QMat ι κ) (t : Finset κ) : Prop := ∀ ⦃i j⦄, A i j ≠ 0 → j ∈ t


def On (A : QMat ι ι) (s : Finset ι) : Prop := A.Rows s ∧ A.Cols s

theorem exists_rows (A : QMat ι κ) : ∃ s, A.Rows s :=
  let ⟨s, _, h⟩ := A.isFinite; ⟨s, fun _ _ p => (h p).1⟩

theorem exists_cols (A : QMat ι κ) : ∃ t, A.Cols t :=
  let ⟨_, t, h⟩ := A.isFinite; ⟨t, fun _ _ p => (h p).2⟩

theorem exists_on (A : QMat ι ι) : ∃ s, A.On s := by
  classical
  obtain ⟨s, t, h⟩ := A.isFinite
  exact ⟨s ∪ t, fun _ _ p => Finset.mem_union_left _ (h p).1,
    fun _ _ p => Finset.mem_union_right _ (h p).2⟩

section Constructors

open scoped Classical


def of (f : ι → κ → ℍ)
    (h : ∃ s : Finset ι, ∃ t : Finset κ, ∀ ⦃i j⦄, f i j ≠ 0 → i ∈ s ∧ j ∈ t) :

    QMat ι κ := ⟨Matrix.of f, h⟩

@[simp] theorem of_apply (f : ι → κ → ℍ) (h) (i j) : of f h i j = f i j := rfl


def ofMatrix [Finite ι] [Finite κ] (M : Matrix ι κ ℍ) : QMat ι κ :=
  ⟨M, by
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    exact ⟨Finset.univ, Finset.univ, by simp⟩⟩

@[simp] theorem ofMatrix_toMatrix [Finite ι] [Finite κ] (A : QMat ι κ) :
    ofMatrix A.toMatrix = A := rfl

@[simp] theorem toMatrix_ofMatrix [Finite ι] [Finite κ] (M : Matrix ι κ ℍ) :
    (ofMatrix M).toMatrix = M := rfl

theorem ofMatrix_apply [Finite ι] [Finite κ] (M : Matrix ι κ ℍ) (i j) :
    ofMatrix M i j = M i j := rfl


def single (i : ι) (j : κ) (q : ℍ) : QMat ι κ :=
  of (fun k l => if k = i ∧ l = j then q else 0)
    ⟨{i}, {j}, by intro k l; split <;> simp_all⟩

theorem single_apply [DecidableEq ι] [DecidableEq κ]
    (i : ι) (j : κ) (q : ℍ) (k l) :
    single i j q k l = if k = i ∧ l = j then q else 0 := by
  unfold single; rw [of_apply]; split <;> rfl


def scalar (q : ℍ) : QMat Unit Unit := ofMatrix (Matrix.of fun _ _ => q)

@[simp] theorem scalar_apply (q : ℍ) (i j) : scalar q i j = q := rfl


def unitRow (i : ι) : QRow ι := single () i 1


def unitCol (i : ι) : QCol ι := single i () 1


def select [Finite ι] (f : ι → κ) : QMat ι κ :=
  of (fun i j => if f i = j then 1 else 0) (by
    let := Fintype.ofFinite ι
    refine ⟨Finset.univ, Finset.univ.image f, ?_⟩
    intro i j
    split
    · rintro -; subst j
      exact ⟨Finset.mem_univ _, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
    · simp)

theorem select_apply [Finite ι] [DecidableEq κ] (f : ι → κ) (i j) :
    select f i j = if f i = j then 1 else 0 := by
  unfold select; rw [of_apply]; split <;> rfl


def diagId (s : Finset ι) : QMat ι ι :=
  of (fun i j => if i ∈ s ∧ i = j then 1 else 0)
    ⟨s, s, by
      intro i j
      split
      · next h => rintro -; exact ⟨h.1, h.2 ▸ h.1⟩
      · simp⟩

theorem diagId_apply [DecidableEq ι] (s : Finset ι) (i j) :
    diagId s i j = if i ∈ s ∧ i = j then 1 else 0 := by
  unfold diagId; rw [of_apply]; split <;> rfl

end Constructors

section Module


def map (A : QMat ι κ) (f : ℍ → ℍ) (hf : f 0 = 0) : QMat ι κ :=
  of (fun i j => f (A i j)) <|
    let ⟨s, t, h⟩ := A.isFinite
    ⟨s, t, fun _ _ p => h fun hp => p ((congrArg f hp).trans hf)⟩

@[simp] theorem map_apply (A : QMat ι κ) (f : ℍ → ℍ) (hf) (i j) :
    A.map f hf i j = f (A i j) := rfl

instance : Zero (QMat ι κ) := ⟨of (fun _ _ => 0) ⟨∅, ∅, by simp⟩⟩

instance : Add (QMat ι κ) where
  add A B := of (fun i j => A i j + B i j) (by
    classical
    obtain ⟨s, t, h⟩ := A.isFinite
    obtain ⟨s', t', h'⟩ := B.isFinite
    refine ⟨s ∪ s', t ∪ t', ?_⟩
    intro i j p
    by_cases ha : A i j = 0
    · rw [ha, zero_add] at p
      exact ⟨Finset.mem_union_right _ (h' p).1, Finset.mem_union_right _ (h' p).2⟩

    · exact ⟨Finset.mem_union_left _ (h ha).1, Finset.mem_union_left _ (h ha).2⟩)

instance : Neg (QMat ι κ) := ⟨fun A => A.map Neg.neg neg_zero⟩

instance : SMul ℝ (QMat ι κ) := ⟨fun x A => A.map (x • ·) (smul_zero x)⟩

instance : SMul ℚ (QMat ι κ) := ⟨fun x A => A.map (x • ·) (smul_zero x)⟩

@[simp] theorem zero_apply (i : ι) (j : κ) : (0 : QMat ι κ) i j = 0 := rfl

@[simp] theorem add_apply (A B : QMat ι κ) (i j) : (A+B) i j = A i j + B i j := rfl

@[simp] theorem neg_apply (A : QMat ι κ) (i j) : (-A) i j = -A i j := rfl

@[simp] theorem smul_apply (x : ℝ) (A : QMat ι κ) (i j) :
    (x • A) i j = x • A i j := rfl

@[simp] theorem rat_smul_apply (x : ℚ) (A : QMat ι κ) (i j) :
    (x • A) i j = x • A i j := rfl

instance : AddCommGroup (QMat ι κ) :=
  { nsmul := fun n A => A.map (n • ·) (smul_zero n)
    , zsmul := fun n A => A.map (n • ·) (smul_zero n)
    , add_assoc := fun _ _ _ => ext fun _ _ => add_assoc _ _ _
    , add_comm := fun _ _ => ext fun _ _ => add_comm _ _
    , add_zero := fun _ => ext fun _ _ => add_zero _
    , zero_add := fun _ => ext fun _ _ => zero_add _
    , neg_add_cancel := fun _ => ext fun _ _ => neg_add_cancel _
    , nsmul_zero := fun _ => ext fun _ _ => zero_smul ℕ _
    , nsmul_succ := fun _ _ => ext fun _ _ => succ_nsmul _ _
    , zsmul_zero' := fun _ => ext fun _ _ => zero_smul ℤ _
    , zsmul_succ' := fun n A => ext fun i j => SubNegMonoid.zsmul_succ' n (A i j)
    , zsmul_neg' := fun n A => ext fun i j => SubNegMonoid.zsmul_neg' n (A i j)
    }
@[simp] theorem nsmul_apply (x : ℕ) (A : QMat ι κ) (i j) :
    (x • A) i j = x • A i j := rfl

@[simp] theorem zsmul_apply (x : ℤ) (A : QMat ι κ) (i j) :
    (x • A) i j = x • A i j := rfl

@[simp] theorem sub_apply (A B : QMat ι κ) (i j) : (A-B) i j = A i j - B i j := by
  simp only [sub_eq_add_neg, add_apply, neg_apply]

instance : Module ℝ (QMat ι κ) :=
  { smul_zero := fun r => ext fun _ _ => smul_zero r
    , smul_add := fun r A B => ext fun i j => smul_add r (A i j) (B i j)
    , one_smul := fun _ => ext fun _ _ => one_smul ℝ _
    , mul_smul := fun r s A => ext fun i j => mul_smul r s (A i j)
    , zero_smul := fun _ => ext fun _ _ => zero_smul ℝ _
    , add_smul := fun r s A => ext fun i j => add_smul r s (A i j)
    }
instance : Module ℚ (QMat ι κ) :=
  { smul_zero := fun r => ext fun _ _ => smul_zero r
    , smul_add := fun r A B => ext fun i j => smul_add r (A i j) (B i j)
    , one_smul := fun _ => ext fun _ _ => one_smul ℚ _
    , mul_smul := fun r s A => ext fun i j => mul_smul r s (A i j)
    , zero_smul := fun _ => ext fun _ _ => zero_smul ℚ _
    , add_smul := fun r s A => ext fun i j => add_smul r s (A i j)
    }
end Module


def mul (A : QMat ι κ) (B : QMat κ γ) : QMat ι γ :=
  of (fun i j => ∑ᶠ k, A i k * B k j) (by
    obtain ⟨s, hA⟩ := A.exists_rows
    obtain ⟨t, hB⟩ := B.exists_cols
    refine ⟨s, t, ?_⟩
    intro i j p
    obtain ⟨k, hk⟩ : ∃ k, A i k * B k j ≠ 0 := by
      by_contra! h
      exact p (by simp only [h, finsum_zero])
    exact ⟨hA (left_ne_zero_of_mul hk), hB (right_ne_zero_of_mul hk)⟩)



instance : HMul (QMat ι κ) (QMat κ γ) (QMat ι γ) := ⟨mul⟩
instance : Mul (QMat ι ι) := ⟨mul⟩

theorem mul_apply (A : QMat ι κ) (B : QMat κ γ) (i j) :
    (A * B) i j = ∑ᶠ k, A i k * B k j := rfl

instance [Finite ι] : One (QMat ι ι) := ⟨select id⟩

theorem one_apply [Finite ι] [DecidableEq ι] (i j : ι) :
    (1 : QMat ι ι) i j = if i = j then 1 else 0 :=
  select_apply (id : ι → ι) i j


def adj (A : QMat ι κ) : QMat κ ι :=

  of (fun i j => star (A j i)) <|
    let ⟨s, t, h⟩ := A.isFinite
    ⟨t, s, fun _ _ p => (h (star_ne_zero.mp p)).symm⟩

instance : Star (QMat ι ι) := ⟨adj⟩

@[simp] theorem star_eq_adj (A : QMat ι ι) : star A = A.adj := rfl

@[simp] theorem adj_apply (A : QMat ι κ) (i j) :
    A.adj i j = star (A j i) := rfl


def tr (A : QMat ι ι) : ℝ := ∑ᶠ i, (A i i).re



def EntriesIn (A : QMat ι κ) {S : Type} [SetLike S ℍ] (s : S) : Prop :=
  ∀ i j, A i j ∈ s

end QMat
end Conjectures.Bsd.SeedC03










open scoped Quaternion

namespace Conjectures.Bsd.SeedC03.QMat

variable {ι κ γ δ : Type}

instance : StarModule ℝ ℍ where
  star_smul r q := by rw [star_trivial r, Quaternion.star_smul]

section Support

variable {s : Finset ι} {t : Finset κ} {A B : QMat ι κ}

theorem Rows.eq_zero (h : A.Rows s) {i} (hi : i ∉ s) (j : κ) :
    A i j = 0 :=
  Classical.byContradiction fun p => hi (h p)

theorem Cols.eq_zero (h : A.Cols t) {j} (hj : j ∉ t) (i : ι) :
    A i j = 0 :=
  Classical.byContradiction fun p => hj (h p)

theorem Rows.mono (h : A.Rows s) {s'} (hs : s ⊆ s') : A.Rows s' :=
  fun _ _ p => hs (h p)

theorem Cols.mono (h : A.Cols t) {t'} (ht : t ⊆ t') : A.Cols t' :=
  fun _ _ p => ht (h p)

@[simp] theorem rows_univ [Fintype ι] (A : QMat ι κ) : A.Rows Finset.univ :=
  fun _ _ _ => Finset.mem_univ _

@[simp] theorem cols_univ [Fintype κ] (A : QMat ι κ) : A.Cols Finset.univ :=
  fun _ _ _ => Finset.mem_univ _

theorem Rows.add (hA : A.Rows s) (hB : B.Rows s) : (A+B).Rows s := by
  intro i j p
  by_contra hi
  rw [add_apply, hA.eq_zero hi, hB.eq_zero hi, add_zero] at p
  exact p rfl

theorem Rows.smul (hA : A.Rows s) (r : ℝ) : (r • A).Rows s := by
  intro i j p
  by_contra hi
  rw [smul_apply, hA.eq_zero hi, smul_zero] at p
  exact p rfl

theorem Rows.adj (hA : A.Rows s) : A.adj.Cols s :=
  fun _ _ p => hA (star_ne_zero.mp p)

theorem Cols.adj (hA : A.Cols t) : A.adj.Rows t :=
  fun _ _ p => hA (star_ne_zero.mp p)

end Support

section Adjoint

@[simp] theorem adj_adj (A : QMat ι κ) : A.adj.adj = A :=
  ext fun _ _ => star_star _

@[simp] theorem adj_eq_iff {A B : QMat ι κ} : A.adj = B.adj ↔ A = B := by
  exact ⟨fun h => by simpa only [adj_adj] using congrArg adj h, congrArg adj⟩

@[simp] theorem adj_zero : (0 : QMat ι κ).adj = 0 :=
  ext fun _ _ => star_zero ℍ

@[simp] theorem adj_neg (A : QMat ι κ) : (-A).adj = -A.adj :=
  ext fun i j => star_neg (A j i)

@[simp] theorem adj_add (A B : QMat ι κ) : (A+B).adj = A.adj + B.adj :=
  ext fun i j => star_add (A j i) (B j i)

@[simp] theorem adj_sub (A B : QMat ι κ) : (A-B).adj = A.adj - B.adj := by
  simp only [sub_eq_add_neg, adj_add, adj_neg]


@[simp] theorem adj_smul (r : ℝ) (A : QMat ι κ) : (r • A).adj = r • A.adj :=
  ext fun i j => by
    rw [adj_apply, smul_apply, smul_apply, star_smul, star_trivial, adj_apply]

@[simp] theorem adj_one [Finite ι] : (1 : QMat ι ι).adj = 1 := by
  classical
  refine ext fun i j => ?_
  rw [adj_apply, one_apply, one_apply, eq_comm (a := j)]
  split
  · exact star_one _
  · exact star_zero _

end Adjoint

section Mul

theorem mul_apply_of_rows (A : QMat ι κ) {B : QMat κ γ}
    {t} (hB : B.Rows t) (i j) :
    (A * B) i j = ∑ k ∈ t, A i k * B k j :=
  finsum_eq_sum_of_support_subset _ (fun _ p => hB (right_ne_zero_of_mul p))

theorem mul_apply_of_cols {A : QMat ι κ} {t} (hA : A.Cols t) (B : QMat κ γ)
    (i j) :
    (A * B) i j = ∑ k ∈ t, A i k * B k j :=
  finsum_eq_sum_of_support_subset _ (fun _ p => hA (left_ne_zero_of_mul p))

theorem mul_apply_fintype [Fintype κ] (A : QMat ι κ) (B : QMat κ γ) (i j) :
    (A * B) i j = ∑ k, A i k * B k j :=
  mul_apply_of_cols (cols_univ _) _ _ _

theorem Rows.mul {A : QMat ι κ} {s} (hA : A.Rows s) (B : QMat κ γ) :
    (A * B).Rows s := by
  intro i j p
  by_contra hi
  exact p (by simp [mul_apply, hA.eq_zero hi])

theorem Cols.mul {B : QMat κ γ} {t} (hB : B.Cols t) (A : QMat ι κ) :
    (A * B).Cols t := by
  intro i j p
  by_contra hj
  exact p (by simp [mul_apply, hB.eq_zero hj])

@[simp] theorem zero_mul (A : QMat κ γ) :
    (0 : QMat ι κ) * A = 0 :=
  ext fun _ _ => by simp [mul_apply]

@[simp] theorem mul_zero (A : QMat ι κ) :
    A * (0 : QMat κ γ) = 0 :=
  ext fun _ _ => by simp [mul_apply]

@[simp] theorem one_mul [Finite ι] (A : QMat ι κ) :
    (1 : QMat ι ι) * A = A := by
  classical
  let := Fintype.ofFinite ι
  exact ext fun _ _ => by simp [mul_apply_fintype, one_apply]

@[simp] theorem mul_one [Finite κ] (A : QMat ι κ) :
    A * (1 : QMat κ κ) = A := by
  classical
  let := Fintype.ofFinite κ
  exact ext fun _ _ => by simp [mul_apply_fintype, one_apply]

theorem quatMulAssoc (a b c : ℍ) : (a * b) * c = a * (b * c) := mul_assoc a b c
theorem quatMulAdd (a b c : ℍ) : a * (b + c) = a * b + a * c := mul_add a b c
theorem quatAddMul (a b c : ℍ) : (a + b) * c = a * c + b * c := add_mul a b c

theorem mul_assoc (A : QMat ι κ) (B : QMat κ γ) (C : QMat γ δ) :
    (A * B) * C = A * (B * C) := by
  obtain ⟨t, hA⟩ := A.exists_cols
  obtain ⟨u, hC⟩ := C.exists_rows
  refine ext fun i j => ?_
  simp_rw [mul_apply_of_rows _ hC, mul_apply_of_cols hA,
    mul_apply_of_rows _ hC, Finset.sum_mul, Finset.mul_sum, quatMulAssoc]
  rw [Finset.sum_comm]

theorem mul_add (A : QMat ι κ) (B C : QMat κ γ) :
    A * (B + C) = A * B + A * C := by
  obtain ⟨t, hA⟩ := A.exists_cols
  exact ext fun _ _ => by
    simp only [add_apply, mul_apply_of_cols hA, quatMulAdd, Finset.sum_add_distrib]

theorem add_mul (A B : QMat ι κ) (C : QMat κ γ) :
    (A + B) * C = A * C + B * C := by
  obtain ⟨t, hC⟩ := C.exists_rows
  exact ext fun _ _ => by
    simp only [add_apply, mul_apply_of_rows _ hC, quatAddMul, Finset.sum_add_distrib]

@[simp] theorem mul_smul (A : QMat ι κ) (r : ℝ) (B : QMat κ γ) :
    A * (r • B) = r • (A * B) := by
  obtain ⟨t, hA⟩ := A.exists_cols
  exact ext fun _ _ => by
    simp only [mul_apply_of_cols hA, smul_apply, Finset.smul_sum, mul_smul_comm]

@[simp] theorem smul_mul (r : ℝ) (A : QMat ι κ) (B : QMat κ γ) :
    (r • A) * B = r • (A * B) := by
  obtain ⟨t, hB⟩ := B.exists_rows
  exact ext fun _ _ => by
    simp only [mul_apply_of_rows _ hB, smul_apply, Finset.smul_sum, smul_mul_assoc]

@[simp] theorem neg_mul (A : QMat ι κ) (B : QMat κ γ) :
    (-A) * B = -(A * B) := by
  simpa only [neg_one_smul] using smul_mul (-1) A B

@[simp] theorem mul_neg (A : QMat ι κ) (B : QMat κ γ) :
    A * (-B) = -(A * B) := by
  simpa only [neg_one_smul] using mul_smul A (-1) B

theorem sub_mul (A B : QMat ι κ) (C : QMat κ γ) :
    (A-B) * C = A * C - B * C := by
  simp only [sub_eq_add_neg, add_mul, neg_mul]

theorem mul_sub (A : QMat ι κ) (B C : QMat κ γ) :
    A * (B-C) = A * B - A * C := by
  simp only [sub_eq_add_neg, mul_add, mul_neg]

@[simp] theorem adj_mul (A : QMat ι κ) (B : QMat κ γ) :
    (A * B).adj = B.adj * A.adj := by
  obtain ⟨t, hA⟩ := A.exists_cols
  refine ext fun i j => ?_
  rw [adj_apply, mul_apply_of_cols hA, mul_apply_of_rows _ hA.adj]
  simp only [adj_apply, star_sum, star_mul]

instance : NonUnitalRing (QMat ι ι) where
  mul_assoc := mul_assoc
  left_distrib := mul_add
  right_distrib := add_mul
  zero_mul := zero_mul
  mul_zero := mul_zero

instance : StarRing (QMat ι ι) where
  star_involutive := adj_adj
  star_add := adj_add
  star_mul := adj_mul

instance : StarModule ℝ (QMat ι ι) where
  star_smul r A := by rw [star_trivial r]; exact adj_smul r A

instance : IsScalarTower ℝ (QMat ι ι) (QMat ι ι) where
  smul_assoc := smul_mul

instance : SMulCommClass ℝ (QMat ι ι) (QMat ι ι) where
  smul_comm _ _ _ := (mul_smul _ _ _).symm

instance [Finite ι] : Ring (QMat ι ι) where
  one_mul := one_mul
  mul_one := mul_one

instance [Finite ι] : Algebra ℝ (QMat ι ι) :=
  Algebra.ofModule smul_mul (fun r A B => mul_smul A r B)

end Mul

section Trace

theorem tr_of_rows {A : QMat ι ι} {s} (hA : A.Rows s) :
    A.tr = ∑ i ∈ s, (A i i).re :=
  finsum_eq_sum_of_support_subset _ (by
    intro i p
    exact hA (i := i) (j := i) (fun h => p (congrArg (fun q : ℍ => q.re) h)))

theorem tr_of_cols {A : QMat ι ι} {s} (hA : A.Cols s) :
    A.tr = ∑ i ∈ s, (A i i).re :=
  finsum_eq_sum_of_support_subset _ (by
    intro i p
    exact hA (i := i) (j := i) (fun h => p (congrArg (fun q : ℍ => q.re) h)))

theorem tr_fintype [Fintype ι] (A : QMat ι ι) :
    A.tr = ∑ i, (A i i).re :=
  tr_of_rows (rows_univ _)

@[simp] theorem tr_zero : (0 : QMat ι ι).tr = 0 := by
  simp [tr]

@[simp] theorem tr_add (A B : QMat ι ι) : (A+B).tr = A.tr + B.tr := by
  classical
  obtain ⟨s, hA⟩ := A.exists_rows
  obtain ⟨t, hB⟩ := B.exists_rows
  have a : A.Rows (s ∪ t) := hA.mono Finset.subset_union_left
  have b : B.Rows (s ∪ t) := hB.mono Finset.subset_union_right
  rw [tr_of_rows a, tr_of_rows b, tr_of_rows (a.add b)]
  simp only [add_apply, Quaternion.re_add, Finset.sum_add_distrib]

@[simp] theorem tr_smul (r : ℝ) (A : QMat ι ι) : (r • A).tr = r * A.tr := by
  obtain ⟨s, hA⟩ := A.exists_rows
  rw [tr_of_rows (hA.smul r), tr_of_rows hA]
  simp only [smul_apply, Quaternion.re_smul, smul_eq_mul, Finset.mul_sum]

@[simp] theorem tr_neg (A : QMat ι ι) : (-A).tr = -A.tr := by
  simpa only [neg_one_smul, neg_one_mul] using tr_smul (-1) A

@[simp] theorem tr_sub (A B : QMat ι ι) : (A-B).tr = A.tr - B.tr := by
  simp only [sub_eq_add_neg, tr_add, tr_neg]

@[simp] theorem tr_adj (A : QMat ι ι) : A.adj.tr = A.tr := by
  simp [tr]

@[simp] theorem tr_scalar (q : ℍ) : (scalar q).tr = q.re := by
  simp [tr_fintype]

theorem re_sum {α : Type*} (s : Finset α) (f : α → ℍ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on <;> simp_all

theorem re_mul_comm (p q : ℍ) : (p * q).re = (q * p).re := by
  simp [mul_comm]

theorem tr_mul_comm (A : QMat ι κ) (B : QMat κ ι) : (A*B).tr = (B*A).tr := by
  obtain ⟨s, hA⟩ := A.exists_rows
  obtain ⟨t, hB⟩ := B.exists_rows
  rw [tr_of_rows (hA.mul _), tr_of_rows (hB.mul _)]
  simp_rw [mul_apply_of_rows _ hA, mul_apply_of_rows _ hB, re_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => re_mul_comm _ _))

theorem self_add_adj_unit (A : QMat Unit Unit) : A + A.adj = (2 * A.tr) • 1 := by
  refine ext ?_
  rintro ⟨⟩ ⟨⟩
  simp only [add_apply, adj_apply, smul_apply, one_apply, ite_true, tr_fintype]
  ext <;> simp [two_mul]

end Trace

end Conjectures.Bsd.SeedC03.QMat




namespace Conjectures.Bsd.SeedC03
open scoped Quaternion


structure HMat (ι : Type) where
  mat : QMat ι ι
  adj_mat : mat.adj = mat

@[simp] theorem HMat.mat_adj {ι : Type} (A : HMat ι) : A.mat.adj = A.mat := A.adj_mat

variable {ι κ : Type}


def QMat.rePart (M : QMat ι κ) : QMat ι κ :=
  M.map (fun q => (q.re : ℍ)) (by simp)

@[simp] theorem QMat.rePart_apply (M : QMat ι κ) (i j) :
    M.rePart i j = (M i j).re := rfl

namespace HMat


instance : CoeFun (HMat ι) (fun _ => ι → ι → ℍ) := ⟨fun A => A.mat⟩

theorem mat_injective : Function.Injective (mat : HMat ι → QMat ι ι) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl
  rfl

@[simp] theorem mat_inj {A B : HMat ι} : A.mat = B.mat ↔ A = B := mat_injective.eq_iff

theorem ext {A B : HMat ι} (h : A.mat = B.mat) : A = B := mat_injective h

theorem ext_apply {A B : HMat ι} (h : ∀ i j, A i j = B i j) : A = B :=
  ext (QMat.ext h)

theorem star_apply (A : HMat ι) (i j) : star (A i j) = A j i :=
  congrArg (fun M : QMat _ _ => M j i) A.adj_mat


def diagonal (A : HMat ι) (i : ι) : ℝ := (A i i).re

@[simp] theorem coe_diagonal (A : HMat ι) (i) : (A.diagonal i : ℍ) = A i i :=
  (Quaternion.star_eq_self.mp (A.star_apply i i)).symm


def On (A : HMat ι) (s : Finset ι) : Prop := A.mat.On s


def EntriesIn (A : HMat ι) {S : Type} [SetLike S ℍ] (s : S) : Prop :=
  A.mat.EntriesIn s


def rePart (A : HMat ι) : HMat ι := ⟨A.mat.rePart, by
  apply QMat.ext
  intro i j
  simp only [QMat.adj_apply, QMat.rePart_apply]
  rw [Quaternion.star_coe, ← A.star_apply j i]
  simp⟩

@[simp] theorem mat_rePart (A : HMat ι) : A.rePart.mat = A.mat.rePart := rfl

section Module

instance : Zero (HMat ι) := ⟨⟨0, QMat.adj_zero⟩⟩

instance : Add (HMat ι) := ⟨fun A B => ⟨A.mat + B.mat, by simp⟩⟩

instance : Neg (HMat ι) := ⟨fun A => ⟨-A.mat, by simp⟩⟩

instance : Sub (HMat ι) := ⟨fun A B => ⟨A.mat - B.mat, by simp⟩⟩

@[simp] theorem mat_zero : (0 : HMat ι).mat = 0 := rfl

@[simp] theorem mat_add (A B : HMat ι) : (A+B).mat = A.mat + B.mat := rfl

@[simp] theorem mat_neg (A : HMat ι) : (-A).mat = -A.mat := rfl

@[simp] theorem mat_sub (A B : HMat ι) : (A-B).mat = A.mat - B.mat := rfl

instance : SMul ℕ (HMat ι) :=
  ⟨fun x A => ⟨x • A.mat, by
    apply QMat.ext; intro i j
    rw [QMat.adj_apply, QMat.nsmul_apply, QMat.nsmul_apply, star_smul, star_apply]
    rfl⟩⟩

@[simp] theorem mat_nat_smul (x : ℕ) (A : HMat ι) : (x • A).mat = x • A.mat := rfl

instance : SMul ℤ (HMat ι) :=
  ⟨fun x A => ⟨x • A.mat, by
    apply QMat.ext; intro i j
    rw [QMat.adj_apply, QMat.zsmul_apply, QMat.zsmul_apply, star_smul, star_apply]
    rfl⟩⟩

@[simp] theorem mat_int_smul (x : ℤ) (A : HMat ι) : (x • A).mat = x • A.mat := rfl

instance : SMul ℚ (HMat ι) :=
  ⟨fun x A => ⟨x • A.mat, by apply QMat.ext; simp [star_apply]⟩⟩

@[simp] theorem mat_rat_smul (x : ℚ) (A : HMat ι) : (x • A).mat = x • A.mat := rfl

instance : SMul ℝ (HMat ι) :=
  ⟨fun x A => ⟨x • A.mat, by simp⟩⟩

@[simp] theorem mat_smul (x : ℝ) (A : HMat ι) : (x • A).mat = x • A.mat := rfl

instance : AddCommGroup (HMat ι) :=
  mat_injective.addCommGroup mat mat_zero mat_add mat_neg mat_sub
    (fun _ _ => mat_nat_smul ..) (fun _ _ => mat_int_smul ..)

def matAddHom : HMat ι →+ QMat ι ι := ⟨⟨mat, mat_zero⟩, mat_add⟩

instance : Module ℚ (HMat ι) :=
  Function.Injective.module ℚ matAddHom mat_injective mat_rat_smul

instance : Module ℝ (HMat ι) :=
  Function.Injective.module ℝ matAddHom mat_injective mat_smul

def matLinear : HMat ι →ₗ[ℝ] QMat ι ι where
  toFun := mat
  map_add' := mat_add
  map_smul' := mat_smul

@[simp] theorem matLinear_apply (A : HMat ι) : matLinear A = A.mat := rfl

@[simp] theorem mat_sum {γ : Type*} (s : Finset γ) (f : γ → HMat ι) :
    (∑ i ∈ s, f i).mat = ∑ i ∈ s, (f i).mat :=
  map_sum matAddHom _ _

end Module

section Diagonal

instance [Finite ι] : One (HMat ι) := ⟨⟨1, QMat.adj_one⟩⟩

@[simp] theorem mat_one [Finite ι] : (1 : HMat ι).mat = 1 := rfl


def diagId (s : Finset ι) : HMat ι := ⟨QMat.diagId s, by
  classical
  apply QMat.ext; intro i j
  rw [QMat.adj_apply, QMat.diagId_apply, QMat.diagId_apply]
  by_cases h : i = j
  · subst j; split <;> simp
  simp [h, Ne.symm h]⟩

@[simp] theorem mat_diagId (s : Finset ι) : (diagId s).mat = QMat.diagId s := rfl


def scalar (x : ℝ) : HMat Unit := ⟨QMat.scalar x, by apply QMat.ext; simp⟩

@[simp] theorem mat_scalar (x : ℝ) : (scalar x).mat = QMat.scalar x := rfl

end Diagonal
end HMat

open scoped Classical in

def QMat.diag [Finite ι] (d : ι → ℍ) : QMat ι ι :=
  .ofMatrix (Matrix.of (fun i j => if i = j then d i else 0))

theorem QMat.diag_apply [Finite ι] [DecidableEq ι] (d : ι → ℍ) (i j) :
    diag d i j = if i = j then d i else 0 := by
  unfold diag; rw [ofMatrix_apply, Matrix.of_apply]; split <;> rfl

namespace HMat


def diag [Finite ι] (d : ι → ℝ) : HMat ι :=
  ⟨QMat.diag (fun i => d i), by
    classical
    apply QMat.ext; intro i j
    rw [QMat.adj_apply, QMat.diag_apply, QMat.diag_apply]
    by_cases h : i = j
    · subst j; simp
    simp [h, Ne.symm h]⟩

@[simp] theorem mat_diag [Finite ι] (d : ι → ℝ) :
    (diag d).mat = QMat.diag (fun i => d i) := rfl


def pull (A : HMat ι) (M : QMat ι κ) : HMat κ :=
  ⟨M.adj * A.mat * M, by simp [QMat.mul_assoc]⟩

@[simp] theorem mat_pull (A : HMat ι) (M : QMat ι κ) :
    (A.pull M).mat = M.adj * A.mat * M := rfl


def push (A : HMat ι) (M : QMat κ ι) : HMat κ :=
  ⟨M * A.mat * M.adj, by simp [QMat.mul_assoc]⟩

@[simp] theorem mat_push (A : HMat ι) (M : QMat κ ι) :
    (A.push M).mat = M * A.mat * M.adj := rfl


def select (A : HMat ι) [Finite κ] (f : κ → ι) : HMat κ :=
  A.push (QMat.select f)

@[simp] theorem mat_select (A : HMat ι) [Finite κ] (f : κ → ι) :
    (A.select f).mat = QMat.select f * A.mat * (QMat.select f).adj := rfl


def restr (A : HMat ι) (s : Finset ι) : HMat s := A.select Subtype.val

end HMat


def QMat.herm (M : QMat ι ι) : HMat ι :=
  ⟨(2:ℝ)⁻¹ • (M + M.adj), by simp [add_comm]⟩

@[simp] theorem HMat.mat_herm (M : QMat ι ι) :
    M.herm.mat = (2:ℝ)⁻¹ • (M + M.adj) := rfl


def QMat.sq (M : QMat ι κ) : HMat κ := ⟨M.adj * M, by simp⟩


def QMat.cov (M : QMat ι κ) : HMat ι := ⟨M * M.adj, by simp⟩

namespace HMat

@[simp] theorem mat_sq (M : QMat ι κ) : M.sq.mat = M.adj * M := rfl

@[simp] theorem mat_cov (M : QMat ι κ) : M.cov.mat = M * M.adj := rfl


def tr (A : HMat ι) : ℝ := A.mat.tr


def quad (A : HMat ι) (x : QCol ι) : ℝ := (x.adj * A.mat * x).tr

@[simp] theorem zero_quad (x : QCol ι) : (0 : HMat ι).quad x = 0 := by simp [quad]

@[simp] theorem add_quad (A B : HMat ι) (x : QCol ι) :
    (A+B).quad x = A.quad x + B.quad x := by simp [quad, QMat.mul_add, QMat.add_mul]

@[simp] theorem neg_quad (A : HMat ι) (x : QCol ι) :
    (-A).quad x = -A.quad x := by simp [quad]

@[simp] theorem sub_quad (A B : HMat ι) (x : QCol ι) :
    (A-B).quad x = A.quad x - B.quad x := by simp [sub_eq_add_neg]

@[simp] theorem smul_quad (t : ℝ) (A : HMat ι) (x : QCol ι) :
    (t • A).quad x = t * A.quad x := by simp [quad]

@[simp] theorem quad_zero (A : HMat ι) : A.quad 0 = 0 := by simp [quad]


instance : Preorder (HMat ι) := Preorder.lift quad

variable {A B : HMat ι}

theorem le_iff : A ≤ B ↔ ∀ x, A.quad x ≤ B.quad x := Iff.rfl

theorem quad_le (h : A ≤ B) (x) : A.quad x ≤ B.quad x := h x

theorem nonneg_iff : 0 ≤ A ↔ ∀ x, 0 ≤ A.quad x := by simp [le_iff]

theorem quad_nonneg (h : 0 ≤ A) (x) : 0 ≤ A.quad x := nonneg_iff.mp h x

instance : IsOrderedAddMonoid (HMat ι) :=
  Function.Injective.isOrderedAddMonoid quad
    (fun A B => funext (add_quad A B)) Iff.rfl

instance : PosSMulMono ℝ (HMat ι) where
  smul_le_smul_of_nonneg_left t ht A B h x := by
    rw [smul_quad, smul_quad]
    exact mul_le_mul_of_nonneg_left (quad_le h x) ht


def PosDef (A : HMat ι) : Prop :=
  ∀ ⦃x⦄, x ≠ 0 → 0 < A.quad x

theorem PosDef.nonneg (h : A.PosDef) : 0 ≤ A := by
  refine nonneg_iff.mpr fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  exact (h hx).le


def PosDefOn (A : HMat ι) (s : Finset ι) : Prop :=
  ∀ ⦃x : QCol ι⦄, x.Rows s → x ≠ 0 → 0 < A.quad x

end HMat
end Conjectures.Bsd.SeedC03



namespace Conjectures.Bsd.SeedC03.Coh
open Sheet

variable (W : Coh)



class Trimmed : Prop where
  interval (X : W.G.Ob) :
    ∃ A lo hi f, W.Host A hi ∧ lo ≤ hi ∧
      (Conjectures.Bsd.SeedC03.Sheet.Arr.On f ((W.η.ob A).cell lo hi) X) ∧ f.Iso


class Scaled : Prop where
  exists_scale (t : ℝ) : 0 < t →
    ∃ A B f, W.Neutral A ∧ W.Neutral B ∧ W.r A = t ∧ (Conjectures.Bsd.SeedC03.Sheet.Arr.On f (A * B) 1) ∧ f.Iso

end Conjectures.Bsd.SeedC03.Coh


namespace Conjectures.Bsd.SeedC03


abbrev KB : Type := AlgebraicClosure ℚ


noncomputable instance : Algebra KB ℂ :=
  (IsAlgClosed.lift : KB →ₐ[ℚ] ℂ).toRingHom.toAlgebra

end Conjectures.Bsd.SeedC03


namespace Conjectures.Goldbach

theorem BsdClosureExportRadcomC03V2 :
    ∀ {ι : Type*} {l : Filter ι} {t : ℝ} {g : ι → ℝ → ℝ} {G : ℝ → ℝ} {s : Set ℝ},
      (∀ i, Antitone (g i)) →
      Dense s →
      ContinuousAt G t →
      (∀ r ∈ s, Filter.Tendsto (fun i => g i r) l (nhds (G r))) →
      Filter.Tendsto (fun i => g i t) l (nhds (G t)) := by
  intro ι l t g G s hg hs ht h
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨U, hU, ho, htU⟩ := mem_nhds_iff.mp (ht.eventually (eventually_gt_nhds hb))
    obtain ⟨x, hxS, hxU, hx⟩ := hs.exists_mem_open (ho.inter (isOpen_Ioi (a := t)))
      (((frequently_gt_nhds t).and_eventually (ho.eventually_mem htU)).mono
        (fun _ hx => ⟨hx.2, hx.1⟩) |>.exists)
    filter_upwards [(h x hxS).eventually (eventually_gt_nhds (hU hxU))] with i hi
    exact hi.trans_le (hg i (le_of_lt hx))
  · intro b hb
    obtain ⟨U, hU, ho, htU⟩ := mem_nhds_iff.mp (ht.eventually (eventually_lt_nhds hb))
    obtain ⟨x, hxS, hxU, hx⟩ := hs.exists_mem_open (ho.inter (isOpen_Iio (a := t)))
      (((frequently_lt_nhds t).and_eventually (ho.eventually_mem htU)).mono
        (fun _ hx => ⟨hx.2, hx.1⟩) |>.exists)
    filter_upwards [(h x hxS).eventually (eventually_lt_nhds (hU hxU))] with i hi
    exact (hg i (le_of_lt hx)).trans_lt hi

end Conjectures.Goldbach
