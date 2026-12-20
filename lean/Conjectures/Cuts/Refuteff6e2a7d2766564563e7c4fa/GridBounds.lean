import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.GridBatch
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Extract

/-!
Uniform position errors for all vertices of every binary column.
An origin of the packing is a physical coordinate. Only the assignment
of row numbers uses rounding.
-/

namespace GN06.GridBounds

open GN06.Reuse GN06.ReuseBridge GN06.ReuseRows GN06.Intersections
open GN06.Segments GN06.GridStep Finset

noncomputable section
open scoped Classical

variable {n d s : ℕ} (D : Diagram n d s) (K : Vec) (ω : Bits)

/-- Each active bit changes a coordinate of Hz by at most its stride. -/
theorem eval_bound {j : ℕ} (hj : j ≤ d) (u : ℕ) :
    (D.H.eval n (grid D.F K ω j).z u).natAbs ≤ mass K j := by
  induction j with
  | zero => simp [grid, eval_origin, mass]
  | succ j ih =>
    rw [grid, eval_move _ _ (D.edges_fit j hj), mass]
    apply (Int.natAbs_add_le _ _).trans
    apply Nat.add_le_add (ih (by omega))
    rw [Int.natAbs_mul]
    have h := Nat.mul_le_mul_left (pick (K j) (ω j)).natAbs (D.dir_le_one j u)
    rw [Nat.mul_one] at h
    exact h.trans (by cases ω j <;> simp [pick])

variable {x y : Vec} {r : ℕ}

/-- The slope at an arbitrary vertex differs from the origin label
by two coordinate errors, two accumulated strides and at most one. -/
theorem slope_bound (hxy : ∀ i < n, (x i - y i).natAbs ≤ r)
    {j : ℕ} (hj : j < d) (u : ℕ) :
    (D.H.label n x (grid D.F K ω j) (D.F j) + D.H.entry u (D.F j).v -
      D.H.entry u (D.F j).u - D.H.label n y origin (D.F j)).natAbs ≤
        2*r + 2*mass K j + 1 := by
  have h₁ := hxy _ (D.edges_fit j hj).src
  have h₂ := hxy _ (D.edges_fit j hj).dst
  have h₃ := eval_bound D K ω hj.le (D.F j).u
  have h₄ := eval_bound D K ω hj.le (D.F j).v
  have h₅ := D.dir_le_one j u
  unfold Diagram.dir at h₅
  simp only [Form.label, eval_origin]
  omega

theorem step_cost (m w r : ℕ) :
    m*(2*r+m) + w*(2*r+2*m+1) ≤ (m+w)*(2*r+(m+w)) := by
  have hw : w ≤ w * w := by
    by_cases h : w = 0
    · simp [h]
    exact Nat.le_mul_of_pos_right _ (by omega)
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm _ 2, Nat.mul_comm w m]
  omega

/-- The exact nominal steps use the labels of the base anchor y. -/
def Matches (D : Diagram n d s) (K y : Vec) (Δ : ℕ → ℕ) : Prop :=
  ∀ i < d, (Δ i : ℤ) = K i * D.H.label n y origin (D.F i)

variable {D K} {Δ : ℕ → ℕ}

theorem step_error (hm : Matches D K y Δ) (hxy : ∀ i < n, (x i - y i).natAbs ≤ r)
    {j : ℕ} (hj : j < d) (u : ℕ) :
    (pick (K j) (ω j) *
        (D.H.label n x (grid D.F K ω j) (D.F j) + D.H.entry u (D.F j).v -
          D.H.entry u (D.F j).u) - ↑(if ω j then Δ j else 0)).natAbs ≤
      (K j).natAbs * (2*r+2*mass K j+1) := by
  have hh := slope_bound D K ω hxy hj u
  cases hw : ω j with
  | false => simp [pick]
  | true =>
    simp only [pick, ↓reduceIte, hm j hj, ← Int.mul_sub, Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ hh

theorem offset_succ (Δ : ℕ → ℕ) (j : ℕ) (ω : Bits) :
    Packing.offset Δ (j+1) ω = Packing.offset Δ j ω + if ω j then Δ j else 0 := by
  rw [Packing.offset, Packing.offset, sum_range_succ]

/-- The full displacement error is bounded by m(2r+m), where m is
the sum of the absolute strides up to the initial segment being considered. -/
theorem drift (hm : Matches D K y Δ) (hxy : ∀ i < n, (x i - y i).natAbs ≤ r)
    (A : ℤ) {u j : ℕ} (hu : u < n) (hj : j ≤ d) :
    (D.H.position n x A (grid D.F K ω j) u -
      (A + x u + (Packing.offset Δ j ω : ℤ))).natAbs ≤
        mass K j * (2*r + mass K j) := by
  induction j with
  | zero =>
    simp only [grid, position_origin x A D.H hu, Packing.offset, range_zero, sum_empty,
      Int.natCast_zero, Int.add_zero, Int.sub_self, Int.natAbs_zero, Nat.zero_le]
  | succ j ih =>
    have h₀ := ih (by omega)
    have h₁ := step_error ω hm hxy hj u
    rw [grid, position_move x A _ _ (D.edges_fit j hj) hu, offset_succ, Int.natCast_add, mass]
    apply Nat.le_trans _ (step_cost (mass K j) (K j).natAbs r)
    apply Nat.le_trans _ (Nat.add_le_add h₀ h₁)
    have heq (a b c d : ℤ) : a+b-(c+d) = a-c+(b-d) := by omega
    rw [← Int.add_assoc, heq]
    exact Int.natAbs_add_le _ _

/-! Specialization to the grid selected from a fine box. -/

variable {S : Segment} {k j : ℕ} {G : GridStep.Grid S s}

theorem matches_steps (h : G.Good k) :
    Matches (diagram S s) G.C.weights (extendZero G.base) G.steps := by
  intro i hi
  have hp := h.positive _ h.anchor _ ((diagram S s).valid i hi)
  rw [Grid.steps, Grid.nominal, Chain.weights, Int.natCast_mul, Int.toNat_of_nonneg hp.le]

def error (B : AnchorBox s) : ℕ :=
  let D := strideMax B.Q B.M B.R (bits s)
  4 * D * (B.M * B.fine + D)

theorem error_bound (m r D : ℕ) (hm : m ≤ 2*D) :
    m*(2*r+m) ≤ 4*D*(r+D) := by
  apply (Nat.mul_le_mul hm (Nat.add_le_add_left hm (2*r))).trans_eq
  rw [← Nat.mul_add, ← Nat.mul_assoc, Nat.mul_right_comm 2 D 2]

variable {B : AnchorBox s} {C : B.ChainFor S} {T : B.Cell C}
  {base x₀ : Fin (dimension s) → ℤ} {a : ℕ} {A : ℤ}

theorem cell_close (hB : B.Ready S k) (hy : base ∈ T.points) (hx : x₀ ∈ T.points) :
    ∀ u < dimension s, (extendZero x₀ u - extendZero base u).natAbs ≤ B.M * B.fine := by
  intro u hu
  have hh := box_distance hB.m (T.inside hx) (T.inside hy) ⟨u,hu⟩
  simpa only [extendZero,hu,↓reduceDIte] using hh.le

/-- Uniform position control at each vertex, with no condition on the
chosen word. It includes the two vertices at each end of the column. -/
theorem cell_drift (hB : B.Ready S k) (hy : base ∈ T.points) (hx : x₀ ∈ T.points)
    (A : ℤ) {u : ℕ} (hu : u < dimension s) :
    (vertices (diagram S s) C.weights (extendZero x₀) A ω u -
      (A + extendZero x₀ u + (Packing.offset (B.grid C base).steps (bits s) ω : ℤ))).natAbs ≤
        error B := by
  have hg := hB.good (T := T) hy
  have hm := (GridBatch.mass_bound C (by have := hB.q; omega) (bits s) le_rfl).trans
    (Nat.mul_le_mul_left 2 (C.stride _ le_rfl).2.2)
  have hd := drift ω (matches_steps hg) (cell_close hB hy hx) A hu le_rfl
  exact hd.trans (error_bound _ _ _ ((Nat.le_succ _).trans hm))

/-- The physical origins are measured before conversion to row numbers. -/
theorem pool_bounds (h : G.Good k) (ha : a ∈ G.positions k) (hω : ω ∈ words (bits s)) :
    (2^s+3)*(2*scale k) ≤ a + Packing.offset G.steps (bits s) ω ∧
    a + Packing.offset G.steps (bits s) ω + 2*((2^s+3)*(2*scale k)) ≤
      copies k * (2*scale k) := by
  have hb : 0 < 2^s := Nat.pow_pos (by decide)
  have hw : 0 < 2*scale k := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  apply Packing.pool_room hw hb h.long_steps _ ha hω
  apply Nat.le_trans _ h.tail
  have hh := Nat.le_mul_of_pos_left
    (2*Packing.width (2*scale k) (2^s) G.steps 0 +
      Packing.width (2*scale k) (2^s) G.steps (bits s)) (by omega : 0 < 100*2^s)
  exact (Nat.le_add_right _ _).trans hh

/-- Crude location of the zero column, relative to the physical origin
a in the packing. A full additional step on either side is allowed. -/
def Start (s k a : ℕ) (A : ℤ) (x : Fin (dimension s) → ℤ) : Prop :=
  ∀ u < dimension s, (a : ℤ) - ↑(2*scale k) ≤ A + extendZero x u ∧
    A + extendZero x u ≤ a + (↑((2^s+2)*(2*scale k)) : ℤ)

/-- It suffices to center the anchor coordinates and the chosen
translation separately about the same initial coordinate. -/
theorem start_of_center {c : ℤ} (hA : (A + c - a).natAbs ≤ scale k)
    (hx : ∀ u < dimension s, - (scale k : ℤ) ≤ extendZero x₀ u - c ∧
      extendZero x₀ u - c ≤ (↑((2*2^s+1)*scale k) : ℤ)) :
    Start s k a A x₀ := by
  intro u hu
  have h := hx u hu
  rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at h
  rw [Nat.add_mul, Nat.mul_left_comm (2^s) 2]
  omega

theorem room_bound {b X m F e a v : ℕ} {z t : ℤ} (hX : 0 < X)
    (he : e ≤ X) (hF : F ≤ X) (hl : (b+3)*(2*X) ≤ a+v)
    (hh : a+v + 2*((b+3)*(2*X)) ≤ m*(2*X))
    (hz : (z - (t+v)).natAbs ≤ e)
    (ht : (a : ℤ) - ↑(2*X) ≤ t ∧ t ≤ a + (↑((b+2)*(2*X)) : ℤ)) :
    1 ≤ z ∧ z + (F : ℤ) ≤ (↑(m*(2*X)) : ℤ) := by
  rw [Nat.add_mul] at hl hh ht
  omega

theorem span {R : ℕ} (hR : 4*copies k ≤ R) :
    copies k * (2*scale k) ≤ R*(scale k / 2 + 1) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ hR)
  rw [Nat.mul_comm 4, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem vertices_in_range {R : ℕ} (hB : B.Ready S k) (hy : base ∈ T.points)
    (hx : x₀ ∈ T.points) (ha : a ∈ (B.grid C base).positions k)
    (he : error B ≤ scale k) (hj : Layout.bound j ≤ scale k)
    (hR : 4*copies k ≤ R) (hstart : Start s k a A x₀)
    (hω : ω ∈ words (bits s)) {u : ℕ} (hu : u < dimension s) :
    let z := vertices (diagram S s) C.weights (extendZero x₀) A ω u
    1 ≤ z ∧ z + (Layout.bound j : ℤ) ≤ (↑(R*(scale k / 2 + 1)) : ℤ) := by
  have hg := hB.good (T := T) hy
  obtain ⟨hl,hh⟩ := pool_bounds ω hg ha hω
  have hdr := cell_drift ω hB hy hx A hu
  have hr := room_bound (Nat.pow_pos (by decide)) he hj hl hh hdr (hstart u hu)
  exact ⟨hr.1,hr.2.trans (Int.ofNat_le.mpr (span hR))⟩

/-- Frame parameters follow from the same packing allowance as the
spacing of the columns. -/
theorem cell_frame (C : B.ChainFor S) (hB : B.Ready S k) (hm : 1 < B.M)
    (hq : B.fine ≤ scale k / 2 + 1) :
    GridBatch.Frame s C.weights B.M B.fine (scale k / 2 + 1) := by
  have hb : 0 < 2^s := Nat.pow_pos (by decide)
  have h₁ := Nat.le_mul_of_pos_right (300*2^s) (by omega : 0 < 2^s+3)
  have h₂ : 2 ≤ 300 * 2^s * (2^s+3) := by omega
  exact GridBatch.Frame.of_scale C hB.spos hB.q hm
    ((Nat.mul_le_mul_right _ h₂).trans hB.enough) hq

/-- Assemble the one-site supply using only the size of the filtered
pools, the initial placement, and membership in the chosen fine cell. -/
theorem cell_supply {κ : Type*} {b₀ R δ L H : ℕ} {J : Finset κ}
    {shift : κ → ℤ} {pool : κ → Finset (Fin (dimension s) → ℤ)}
    (hs : S.Fits b₀ j) (hB : B.Ready S k) (hy : base ∈ T.points)
    (ha : a ∈ (B.grid C base).positions k)
    (he : error B ≤ scale k) (hj : Layout.bound j ≤ scale k) (hR : 4*copies k ≤ R)
    (hp : ∀ i ∈ J, pool i ⊆ T.points)
    (hstart : ∀ i ∈ J, ∀ x ∈ pool i, Start s k a (shift i) x)
    (hcount : J.card * (GridBatch.budget s R δ L H * B.fine^(dimension s)) <
      B.fine * ∑ i ∈ J, (pool i).card) :
    GridBatch.Supply S s C.weights B.M B.fine R (scale k / 2 + 1) δ L H J shift pool := by
  apply GridBatch.Supply.of_chain C hs (Nat.succ_pos _) hB.primes _
    ⟨T.base, fun i hi => (hp i hi).trans T.inside⟩
    (fun i hi => (hp i hi).trans T.subset) _ hcount
  · intro _ _ p h
    have hv := h.2.2.1
    exact ⟨h.1,by omega⟩
  · exact fun i hi x hx w hw _ hu =>
      vertices_in_range w hB hy (hp i hi hx) ha he hj hR (hstart i hi x hx) hw hu

/-! A second way to verify the positions, requiring a location only
for the very first vertex. We use the full slack in the packing. -/

variable {b₀ : ℕ}

def level (u : ℕ) : ℕ := 2*(u/6) + if u % 6 < 2 then 0 else 1

theorem level_le {u : ℕ} (hu : u < dimension s) : level u ≤ 2*2^s := by
  unfold dimension at hu
  unfold level
  split <;> omega

/-- Every noninitial vertex is reached from the preceding layer by
one of the actual oriented edges of the diagram. -/
theorem predecessor (S : Segment) {u : ℕ} (hu : u < dimension s) (hl : 2 ≤ u) :
    ∃ e ∈ (diagram S s).edges, e.v = u ∧ e.u < u ∧ level u = level e.u + 1 := by
  unfold dimension at hu
  by_cases h : u % 6 < 2
  · let i := 16*(u/6-1) + 8 + u % 6
    have hi : i < 16*2^s := by unfold i; omega
    have hmod : ¬ i % 16 < 8 := by unfold i; omega
    refine ⟨_,mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩,?_⟩
    simp only [Standard.edge, hmod, ↓reduceIte, level, h]
    unfold i
    split <;> omega
  · let i := 16*(u/6) + 2*(u % 6-2)
    have hi : i < 16*2^s := by unfold i; omega
    have hmod : i % 16 < 8 := by unfold i; omega
    refine ⟨_,mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩,?_⟩
    simp only [Standard.edge, hmod, ↓reduceIte, level, h]
    unfold i
    split <;> omega

theorem anchor_label (hB : B.Ready S k) (hx : x₀ ∈ T.points)
    {e : Reuse.Edge} (he : e ∈ (diagram S s).edges) :
    let p := extendZero x₀ e.v - extendZero x₀ e.u + (e.c-e.h)
    (scale k : ℤ) < 2*p ∧ p ≤ ↑(2*scale k) := by
  have hx' : x₀ ∈ B.W := C.subset le_rfl (T.subset hx)
  have h := ((hB.primes _ hx').1 e he).2.2
  simp only [Form.label, eval_origin, Edge.delta] at h
  dsimp only
  omega

theorem target_offset (hs : S.Fits b₀ j) {e : Reuse.Edge} (he : e ∈ (diagram S s).edges) :
    0 ≤ e.c ∧ e.c ≤ (Layout.bound j : ℤ) := by
  have hc := GridClash.center_cases he
  obtain ⟨_,_,h₀,h₁,h₂,_,_,hlast,_,hlayers,_⟩ := hs
  have hm : S.output₂+1 ∈ S.block.last := by rw [hlast]; simp [pair]
  simp only [Obstruction.Block.last, Obstruction.Block.layer, le_refl, dite_true] at hm
  have hb : S.output₂ + 1 ≤ Layout.bound j := (hlayers _ _ hm).2.2
  omega

theorem anchor_step (hs : S.Fits b₀ j) (hB : B.Ready S k) (hx : x₀ ∈ T.points)
    (hj : 2*(Layout.bound j+1) ≤ scale k) {e : Reuse.Edge} (he : e ∈ (diagram S s).edges) :
    extendZero x₀ e.u ≤ extendZero x₀ e.v ∧
    extendZero x₀ e.v ≤ extendZero x₀ e.u + (↑(2*scale k + Layout.bound j) : ℤ) := by
  have h₁ := anchor_label hB hx he
  have h₂ := target_offset hs he
  have h₃ := GridBatch.offset_bound hs _ ((GridClash.standard_ports hs s).present _ he)
  dsimp only [GridClash.source] at h₃
  dsimp only at h₁
  omega

/-- The first pair is controlled by just one translation, since both
vertices are connected to the same center with the same offset. -/
theorem first_pair (hB : B.Ready S k) (hx : x₀ ∈ T.points)
    (h₀ : (A + extendZero x₀ 0 - a).natAbs ≤ scale k) {u : ℕ} (hu : u < 2) :
    (A + extendZero x₀ u - a).natAbs ≤ 3*scale k := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
  · omega
  have hb : 0 < 2^s := Nat.pow_pos (by decide)
  have he (i : ℕ) (hi : i < 2) :
      Standard.edge (exits S) (entries S) i ∈ (diagram S s).edges :=
    mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩
  have h₁ := anchor_label hB hx (he 0 (by decide))
  have h₂ := anchor_label hB hx (he 1 (by decide))
  change (scale k : ℤ) < 2 * (extendZero x₀ 2 - extendZero x₀ 0 + (0-exits S 0)) ∧
    extendZero x₀ 2 - extendZero x₀ 0 + (0-exits S 0) ≤ ↑(2*scale k) at h₁
  change (scale k : ℤ) < 2 * (extendZero x₀ 2 - extendZero x₀ 1 + (0-exits S 0)) ∧
    extendZero x₀ 2 - extendZero x₀ 1 + (0-exits S 0) ≤ ↑(2*scale k) at h₂
  omega

theorem level_shift (hs : S.Fits b₀ j) (hB : B.Ready S k) (hx : x₀ ∈ T.points)
    (hj : 2*(Layout.bound j+1) ≤ scale k)
    (h₀ : (A + extendZero x₀ 0 - a).natAbs ≤ scale k) {u : ℕ} (hu : u < dimension s) :
    (a : ℤ) - ↑(3*scale k) ≤ A + extendZero x₀ u ∧
    A + extendZero x₀ u ≤ a + (↑(3*scale k) : ℤ) + ↑(level u * (2*scale k + Layout.bound j)) := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases hlo : u < 2
    · have := first_pair hB hx h₀ hlo
      omega
    obtain ⟨e,he,hv,hl,hd⟩ := predecessor S hu (by omega)
    have hpred := ih e.u hl (hl.trans hu)
    have hstep := anchor_step hs hB hx hj he
    rw [hv] at hstep
    rw [hd,Nat.succ_mul (level e.u) _]
    omega

theorem room_for_first {b X m F e a v : ℕ} {z t : ℤ}
    (he : e ≤ X) (hF : 2*b*(F+1) ≤ X) (hl : (b+3)*(2*X) ≤ a+v)
    (hh : a+v + 2*((b+3)*(2*X)) ≤ m*(2*X))
    (hz : (z - (t+v)).natAbs ≤ e)
    (ht : (a : ℤ) - ↑(3*X) ≤ t ∧ t ≤ a + (↑(3*X) : ℤ) + ↑(2*b*(2*X+F)))
    (hb : 0 < b) :
    1 ≤ z ∧ z + (F : ℤ) ≤ (↑(m*(2*X)) : ℤ) := by
  have h₁ := (Nat.le_mul_of_pos_left (F+1) (by omega : 0 < 2*b)).trans hF
  rw [Nat.add_mul] at hl hh
  rw [Nat.mul_add, Nat.mul_assoc 2 b, Nat.mul_assoc 2 b F] at ht
  rw [Nat.mul_add, Nat.mul_assoc 2 b F] at hF
  omega

/-- The vertex bound from a single condition on the first vertex of
the zero column. The original segment is small relative to the new
scale, even when its span is accumulated over the entire column. -/
theorem first_in_range {R : ℕ} (hs : S.Fits b₀ j) (hB : B.Ready S k) (hy : base ∈ T.points)
    (hx : x₀ ∈ T.points) (ha : a ∈ (B.grid C base).positions k)
    (he : error B ≤ scale k) (hj : 2*2^s*(Layout.bound j+1) ≤ scale k)
    (hR : 4*copies k ≤ R) (h₀ : (A + extendZero x₀ 0 - a).natAbs ≤ scale k)
    (hω : ω ∈ words (bits s)) {u : ℕ} (hu : u < dimension s) :
    let z := vertices (diagram S s) C.weights (extendZero x₀) A ω u
    1 ≤ z ∧ z + (Layout.bound j : ℤ) ≤ (↑(R*(scale k / 2 + 1)) : ℤ) := by
  have hg := hB.good (T := T) hy
  obtain ⟨hl,hh⟩ := pool_bounds ω hg ha hω
  have hdr := cell_drift ω hB hy hx A hu
  have hb : 0 < 2^s := Nat.pow_pos (by decide)
  have hj' := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 2 hb)).trans hj
  obtain ⟨ht₁,ht₂⟩ := level_shift hs hB hx hj' h₀ hu
  have ht := ht₂.trans (Int.add_le_add_left
    (Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (level_le hu))) _)
  have hr := room_for_first he hj hl hh hdr ⟨ht₁,ht⟩ hb
  exact ⟨hr.1,hr.2.trans (Int.ofNat_le.mpr (span hR))⟩

theorem first_supply {κ : Type*} {R δ L H : ℕ} {J : Finset κ}
    {shift : κ → ℤ} {pool : κ → Finset (Fin (dimension s) → ℤ)}
    (hs : S.Fits b₀ j) (hB : B.Ready S k) (hy : base ∈ T.points)
    (ha : a ∈ (B.grid C base).positions k)
    (he : error B ≤ scale k) (hj : 2*2^s*(Layout.bound j+1) ≤ scale k) (hR : 4*copies k ≤ R)
    (hp : ∀ i ∈ J, pool i ⊆ T.points)
    (h₀ : ∀ i ∈ J, ∀ x ∈ pool i, (shift i + extendZero x 0 - a).natAbs ≤ scale k)
    (hcount : J.card * (GridBatch.budget s R δ L H * B.fine^(dimension s)) <
      B.fine * ∑ i ∈ J, (pool i).card) :
    GridBatch.Supply S s C.weights B.M B.fine R (scale k / 2 + 1) δ L H J shift pool := by
  apply GridBatch.Supply.of_chain C hs (Nat.succ_pos _) hB.primes _
    ⟨T.base, fun i hi => (hp i hi).trans T.inside⟩
    (fun i hi => (hp i hi).trans T.subset) _ hcount
  · intro _ _ p h
    have hv := h.2.2.1
    exact ⟨h.1,by omega⟩
  · exact fun i hi x hx w hw _ hu =>
      first_in_range w hs hB hy (hp i hi hx) ha he hj hR (h₀ i hi x hx) hw hu

/-! Explicit sufficient bounds in the scale parameters. -/

theorem old_span (hj : 5 ≤ j) (hs : s ≤ j) :
    2*2^s*(Layout.bound j+1) ≤ scale (advance j) := by
  have hp : 32 ≤ copies j :=
    (by decide : 32 ≤ 2^5).trans (Nat.pow_le_pow_right (by decide) hj)
  have hq := Nat.mul_le_mul_left j hp
  have hg : 3*j ≤ advance j := by
    unfold advance cost
    omega
  have hb : Layout.bound j + 1 ≤ 2^7 * 2^(8*j) := by
    rw [Layout.bound, scale, ← Nat.pow_mul, show 4*j*2 = 8*j by omega,
      show (2:ℕ)^7 = 128 by decide]
    have := (Nat.pow_pos (n := 8*j) (by decide : 0 < 2))
    omega
  calc
    _ ≤ 2*2^s*(2^7 * 2^(8*j)) := Nat.mul_le_mul_left _ hb
    _ = 2^(1+s+7+8*j) := by
      simp only [Nat.pow_add, Nat.pow_one]
      ac_rfl
    _ ≤ scale (advance j) := Nat.pow_le_pow_right (by decide) (by omega)

/-- A convenient sufficient condition on the fine-box side length.
The error estimate itself holds without this restriction. -/
def Narrow (B : AnchorBox s) (k : ℕ) : Prop :=
  8 * strideMax B.Q B.M B.R (bits s) * (B.M * B.fine) ≤ scale k

theorem stride_room (hB : B.Ready S k) :
    4 * strideMax B.Q B.M B.R (bits s) ≤ copies k := by
  have hb : 0 < 2^s := Nat.pow_pos (by decide)
  have hh := Nat.le_mul_of_pos_right (300*2^s) (by omega : 0 < 2^s+3)
  exact (Nat.mul_le_mul_right _ (by omega : 4 ≤ 300*2^s*(2^s+3))).trans hB.enough

theorem Narrow.error_le (hw : Narrow B k) (hB : B.Ready S k) : error B ≤ scale k := by
  let D := strideMax B.Q B.M B.R (bits s)
  have hsq : 4*D * (4*D) ≤ scale k := by
    apply (Nat.mul_le_mul (stride_room hB) (stride_room hB)).trans
    rw [← Nat.pow_two, scale, Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_right (show 0 < copies k from Nat.pow_pos (by decide)) (by decide)
  rw [show 4*D * (4*D) = 16*(D*D) by
    rw [show (16:ℕ) = 4*4 by decide]; ac_rfl] at hsq
  change 8*D*(B.M * B.fine) ≤ scale k at hw
  rw [Nat.mul_assoc 8] at hw
  change 4*D*(B.M*B.fine+D) ≤ scale k
  rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
  omega

theorem Narrow.radius (hw : Narrow B k) (C : B.ChainFor S) :
    B.M * B.fine ≤ scale k / 2 := by
  have hd := (C.stride (bits s) le_rfl).2
  have hd' : 0 < strideMax B.Q B.M B.R (bits s) := hd.1.trans_le hd.2
  have hh := (Nat.mul_le_mul_right _ (by omega :
    2 ≤ 8 * strideMax B.Q B.M B.R (bits s))).trans hw
  omega

theorem Narrow.frame (hw : Narrow B k) (C : B.ChainFor S) (hB : B.Ready S k)
    (hm : 1 < B.M) : GridBatch.Frame s C.weights B.M B.fine (scale k / 2 + 1) := by
  have hh := (Nat.le_mul_of_pos_left _ hB.m).trans (hw.radius C)
  exact cell_frame C hB hm (Nat.le_succ_of_le hh)

theorem Narrow.first (hw : Narrow B k) (hB : B.Ready S k)
    (hy : base ∈ T.points) (hx : x₀ ∈ T.points)
    (h₀ : (A + extendZero base 0 - a).natAbs ≤ scale k / 2) :
    (A + extendZero x₀ 0 - a).natAbs ≤ scale k := by
  have hh := (cell_close hB hy hx 0 (by unfold dimension; omega)).trans (hw.radius C)
  omega

/-- A single interval for the shifts of a site suffices for all its
surviving anchors, with no vertex-by-vertex assumptions. -/
theorem supply_at_advance {κ : Type*} {R δ L H : ℕ} {J : Finset κ}
    {shift : κ → ℤ} {pool : κ → Finset (Fin (dimension s) → ℤ)}
    (hs : S.Fits b₀ j) (hj : 5 ≤ j) (hsj : s ≤ j)
    (hB : B.Ready S (advance j)) (hw : Narrow B (advance j)) (hy : base ∈ T.points)
    (ha : a ∈ (B.grid C base).positions (advance j))
    (hR : 4*copies (advance j) ≤ R) (hp : ∀ i ∈ J, pool i ⊆ T.points)
    (h₀ : ∀ i ∈ J, (shift i + extendZero base 0 - a).natAbs ≤ scale (advance j) / 2)
    (hcount : J.card * (GridBatch.budget s R δ L H * B.fine^(dimension s)) <
      B.fine * ∑ i ∈ J, (pool i).card) :
    GridBatch.Supply S s C.weights B.M B.fine R (scale (advance j) / 2 + 1) δ L H J shift pool :=
  first_supply hs hB hy ha (hw.error_le hB) (old_span hj hsj) hR hp
    (fun i hi _ hx => hw.first hB hy (hp i hi hx) (h₀ i hi)) hcount

theorem range_at_advance {R : ℕ}
    (hs : S.Fits b₀ j) (hj : 5 ≤ j) (hsj : s ≤ j)
    (hB : B.Ready S (advance j)) (hw : Narrow B (advance j)) (hy : base ∈ T.points)
    (hx : x₀ ∈ T.points) (ha : a ∈ (B.grid C base).positions (advance j))
    (hR : 4*copies (advance j) ≤ R)
    (h₀ : (A + extendZero base 0 - a).natAbs ≤ scale (advance j) / 2)
    (hω : ω ∈ words (bits s)) {u : ℕ} (hu : u < dimension s) :
    let z := vertices (diagram S s) C.weights (extendZero x₀) A ω u
    1 ≤ z ∧ z + (Layout.bound j : ℤ) ≤ (↑(R*(scale (advance j) / 2 + 1)) : ℤ) :=
  first_in_range ω hs hB hy hx ha (hw.error_le hB) (old_span hj hsj) hR
    (hw.first hB hy hx h₀) hω hu


end

end GN06.GridBounds
