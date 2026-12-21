import Conjectures.Cuts.Refutef791760f0c49074db6c6cfb0.Labels

/- SPDX-License-Identifier: Apache-2.0

Finite-coordinate descriptions of a dense set of labels. The terminal value
of a truncated run is its actual supremum, also when this is never attained.
-/

open Set Filter Function
open scoped Classical
noncomputable section
namespace CellBound

abbrev VectorC := ℕ → Cut
abbrev Track := ℕ → Run
abbrev Code := (m : ℕ) × (Fin m → ℕ)

def sample (f : Track) (r : ℕ) : VectorC := fun i => (f i).val r
def endVector (f : Track) : VectorC := fun i => (f i).lim

def VConv (u : ℕ → VectorC) (v : VectorC) : Prop :=
  ∀ j, Cut.Conv (fun i => u i j) (v j)

def TConv (u : ℕ → Track) (v : Track) : Prop :=
  ∀ j, Run.Conv (fun i => u i j) (v j)

theorem TConv.sample {u : ℕ → Track} {v : Track} (h : TConv u v) (r : ℕ) :
    VConv (fun i => CellBound.sample (u i) r) (CellBound.sample v r) :=
  fun j => (h j).val r

theorem TConv.diag {u : ℕ → Track} {v : Track} (h : TConv u v)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    VConv (fun i => CellBound.sample (u i) (r i)) (endVector v) :=
  fun j => (h j).diag hr

def rise (v : VectorC) (i : ℕ) : ℕ → Cut
  | 0 => v (Nat.pair i 0)
  | k+1 => max (rise v i k) (v (Nat.pair i (k+1)))

theorem rise_mono (v : VectorC) (i : ℕ) : Monotone (rise v i) :=
  monotone_nat_of_le_succ fun n => by rw [rise]; exact le_max_left _ _

theorem VConv.rise {u : ℕ → VectorC} {v : VectorC} (h : VConv u v) (i k : ℕ) :
    Cut.Conv (fun n => CellBound.rise (u n) i k) (CellBound.rise v i k) := by
  induction k with
  | zero => exact h _
  | succ k ih => exact ih.max (h (Nat.pair i (k+1)))

def stair (v : VectorC) (i m : ℕ) : Run :=
  ⟨fun k => rise v i (min k m), fun _ _ h => rise_mono v i (min_le_min_right _ h)⟩

theorem stair_lim (v : VectorC) (i m : ℕ) : (stair v i m).lim = rise v i m := by
  apply le_antisymm
  · apply Cut.below
    intro b hb
    obtain ⟨k,hk⟩ := Run.mem_lim.mp hb
    exact Cut.incl (rise_mono v i (min_le_right k m)) hk
  · have h := (stair v i m).le_lim m
    change rise v i (min m m) ≤ _ at h
    rwa [min_self] at h

theorem VConv.stair {u : ℕ → VectorC} {v : VectorC} (h : VConv u v) (i m : ℕ) :
    Run.Conv (fun j => CellBound.stair (u j) i m) (CellBound.stair v i m) := by
  rintro (_|k)
  · simp only [Run.valAt, stair_lim]
    exact h.rise i m
  · exact h.rise i (min k m)

def render (d : Code) (v : VectorC) : Label where
  runs i := if i < d.1 then stair v i d.1 else Run.fixed Cut.zero
  nums i := if h : i < d.1 then d.2 ⟨i,h⟩ else 0

theorem VConv.render {u : ℕ → VectorC} {v : VectorC} (h : VConv u v) (d : Code) :
    Converges (fun n => CellBound.render d (u n)) (CellBound.render d v) := by
  refine ⟨fun i => ?_, fun _ => Eventually.of_forall fun _ => rfl⟩
  by_cases e : i < d.1
  · simp only [CellBound.render, ite_eq_left e]
    exact h.stair i d.1
  · simp only [CellBound.render, ite_eq_right e]
    exact Run.conv_const _

theorem jump_agree {u : ℕ → Track} {v : Track} (h : TConv u v)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    {S : Label → Prop} (hs : Steady S) (d : Code) :
    ∀ᶠ i in atTop, S (render d (sample (u i) (r i))) =
      S (render d (sample (u i) (r i+1))) := by
  have h1 := hs ((h.diag hr).render d)
  have h2 := hs ((h.diag ((tendsto_add_atTop_nat 1).comp hr)).render d)
  filter_upwards [h1,h2] with i a b using a.trans b.symm

def active (d : Code) : Finset ℕ :=
  ((Finset.range d.1) ×ˢ (Finset.range (d.1+1))).image fun p => Nat.pair p.1 p.2

def Sparse (d : Code) (v : VectorC) : Prop :=
  ∀ j, j ∉ active d → v j = Cut.zero

namespace Dense

def code (t : Label) (m : ℕ) : Code := ⟨m,fun j => t.nums j.val⟩

def vector (t : Label) (m : ℕ) : VectorC := fun j =>
  if j ∈ active (code t m) then
    if (Nat.unpair j).2 < m then (t.runs (Nat.unpair j).1).val (Nat.unpair j).2
    else (t.runs (Nat.unpair j).1).lim
  else Cut.zero

theorem sparse (t : Label) (m : ℕ) : Sparse (code t m) (vector t m) := by
  intro j hj
  rw [vector, ite_eq_right hj]

theorem vector_at (t : Label) {m i k : ℕ} (hi : i < m) (hk : k ≤ m) :
    vector t m (Nat.pair i k) =
      if k < m then (t.runs i).val k else (t.runs i).lim := by
  have hp : Nat.pair i k ∈ active (code t m) := by
    exact Finset.mem_image.mpr ⟨(i,k),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr (Nat.lt_succ_of_le hk)⟩,rfl⟩
  rw [vector, ite_eq_left hp, Nat.unpair_pair]

theorem rise_val (t : Label) {m i k : ℕ} (hi : i < m) (hk : k < m) :
    rise (vector t m) i k = (t.runs i).val k := by
  induction k with
  | zero => rw [rise, vector_at t hi hk.le, ite_eq_left hk]
  | succ k ih =>
    rw [rise, vector_at t hi hk.le, ite_eq_left hk, ih (lt_trans (Nat.lt_succ_self k) hk)]
    exact max_eq_right ((t.runs i).mono (Nat.le_succ k))

theorem rise_lim (t : Label) {m i : ℕ} (hi : i < m) :
    rise (vector t m) i m = (t.runs i).lim := by
  cases m with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ m =>
    rw [rise, vector_at t hi (le_refl _), ite_eq_right (lt_irrefl _),
      rise_val t hi (Nat.lt_succ_self m), max_eq_right ((t.runs i).le_lim m)]

theorem approximate (t : Label) :
    Converges (fun m => render (code t m) (vector t m)) t := by
  constructor
  · intro i k b
    cases k with
    | none =>
      filter_upwards [eventually_gt_atTop i] with m hm
      simp only [Run.valAt, render]
      rw [ite_eq_left (show i < (code t m).1 from hm), stair_lim]
      exact (show b ∈ rise (vector t m) i m ↔ b ∈ (t.runs i).lim by rw [rise_lim t hm])
    | some k =>
      filter_upwards [eventually_gt_atTop i, eventually_gt_atTop k] with m hm hk
      simp only [Run.valAt, render]
      rw [ite_eq_left (show i < (code t m).1 from hm)]
      change b ∈ rise (vector t m) i (min k m) ↔ _
      rw [min_eq_left hk.le, rise_val t hm hk]
  · intro i
    filter_upwards [eventually_gt_atTop i] with m hm
    simp only [render]
    rw [dite_eq_left (show i < (code t m).1 from hm)]
    rfl

end Dense

theorem dense {S : Label → Prop} (hs : Steady S) {t : Label} (ht : S t) :
    ∃ d v, Sparse d v ∧ S (render d v) := by
  obtain ⟨m,hm⟩ := (hs.eventually_true (Dense.approximate t) ht).exists
  exact ⟨_,_,Dense.sparse t m, hm⟩

end CellBound
