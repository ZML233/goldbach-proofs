import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ReuseBridge
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Populate

/-!
The concrete two-row joints attached to a quadratic grid. The middle
centers and copied shifts come from the actual integer positions.
-/

namespace GN06.ReuseRows

open GN06.Segments GN06.Obstruction GN06.Reuse GN06.ReuseBridge
open Finset

noncomputable section
open scoped Classical

/-- Boolean true is the first center and the positive neighboring sign. -/
def index (a : Bool) : ℕ := if a then 0 else 1

def slot (t : Row.Slot) : ℕ := 2 * index t.1 + index t.2

def code (i : Row.Edge) : ℕ := 2 * slot i.2 + index i.1

def exits (S : Segment) (t : ℕ) : ℤ :=
  neighbor (if t < 2 then S.output₁ else S.output₂) (decide (t % 2 = 0))

def entries (S : Segment) (t : ℕ) : ℤ :=
  if t < 2 then S.input₁ else S.input₂

def firstEdge (S : Segment) (j : ℕ) (i : Row.Edge) : Reuse.Edge :=
  Standard.edge (exits S) (entries S) (16*j + code i)

def lastEdge (S : Segment) (j : ℕ) (i : Row.Edge) : Reuse.Edge :=
  Standard.edge (exits S) (entries S) (16*j + 8 + code i)

theorem index_lt (b : Bool) : index b < 2 := by cases b <;> decide

theorem slot_lt (t : Row.Slot) : slot t < 4 := by
  unfold slot
  have := index_lt t.1
  have := index_lt t.2
  omega

theorem code_lt (i : Row.Edge) : code i < 8 := by
  unfold code
  have := slot_lt i.2
  have := index_lt i.1
  omega

theorem code_surj {a : ℕ} (ha : a < 8) : ∃ i : Row.Edge, code i = a := by
  refine ⟨(decide (a % 2 = 0), decide (a < 4), decide (a % 4 < 2)), ?_⟩
  simp only [code, slot, index, decide_eq_true_eq]
  split <;> split <;> split <;> omega

theorem exits_slot (S : Segment) (t : Row.Slot) :
    exits S (slot t) = ↑(neighbor (Row.pick S.output₁ S.output₂ t.1) t.2) := by
  rcases t with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem entries_slot (S : Segment) (t : Row.Slot) :
    entries S (slot t) = ↑(Row.pick S.input₁ S.input₂ t.1) := by
  rcases t with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem firstEdge_eq (S : Segment) (j : ℕ) (i : Row.Edge) :
    firstEdge S j i =
      ⟨6*j + index i.1, 6*j + 2 + slot i.2,
        ↑(neighbor (Row.pick S.output₁ S.output₂ i.2.1) i.2.2), 0⟩ := by
  have h := code_lt i
  have hidx := index_lt i.1
  have hslot := slot_lt i.2
  have hs : code i = 2 * slot i.2 + index i.1 := rfl
  have h₁ : (16*j + code i) % 16 < 8 := by omega
  have h₂ : (16*j + code i) / 16 = j := by omega
  have h₃ : (16*j + code i) % 2 = index i.1 := by omega
  have h₄ : (16*j + code i) / 2 % 4 = slot i.2 := by omega
  simp only [firstEdge, Standard.edge, h₁, h₂, h₃, h₄, ↓reduceIte, exits_slot]

theorem lastEdge_eq (S : Segment) (j : ℕ) (i : Row.Edge) :
    lastEdge S j i =
      ⟨6*j + 2 + slot i.2, 6*(j+1) + index i.1,
        if i.1 then 1 else -1, ↑(Row.pick S.input₁ S.input₂ i.2.1)⟩ := by
  have h := code_lt i
  have hidx := index_lt i.1
  have hslot := slot_lt i.2
  have hs : code i = 2 * slot i.2 + index i.1 := rfl
  have h₁ : ¬ (16*j + 8 + code i) % 16 < 8 := by omega
  have h₂ : (16*j + 8 + code i) / 16 = j := by omega
  have h₃ : (16*j + 8 + code i) % 2 = index i.1 := by omega
  have h₄ : (16*j + 8 + code i) / 2 % 4 = slot i.2 := by omega
  have hflag : index i.1 = 0 ↔ i.1 = true := by cases i.1 <;> decide
  simp only [lastEdge, Standard.edge, h₁, h₂, h₃, h₄, hflag, ↓reduceIte, entries_slot]

def copied (z : Vec) (j : ℕ) : Row :=
  Row.copied (z (6*j)).toNat (z (6*j+1)).toNat

def mids (z : Vec) (j : ℕ) (t : Row.Slot) : ℕ :=
  (z (6*j + 2 + slot t)).toNat

def Interior (b : ℕ) (z : Vec) : Prop :=
  ∀ u < 6*b+2, 1 ≤ z u

def raw (z : Vec) (e : Reuse.Edge) : ℕ × ℕ :=
  ((z e.u + e.h).toNat, (z e.v + e.c - (z e.u + e.h)).toNat)

theorem pick_pos (z : Vec) (j : ℕ) (a : Bool) :
    Row.pick (z (6*j)).toNat (z (6*j+1)).toNat a =
      (z (6*j + index a)).toNat := by
  cases a <;> rfl

theorem signed_neighbor (z : ℤ) (hz : 1 ≤ z) (a : Bool) :
    (neighbor z.toNat a : ℤ) = z + if a then 1 else -1 := by
  cases a <;> simp only [neighbor, Bool.false_eq_true, ↓reduceIte] <;> omega

variable {b j : ℕ} {z : Vec} (S : Segment)

theorem first_positions (hz : Interior b z) (hj : j < b) (i : Row.Edge) :
    (Row.source S (copied z j) i : ℤ) = z (firstEdge S j i).u + (firstEdge S j i).h ∧
    (Row.center (mids z j) i : ℤ) = z (firstEdge S j i).v + (firstEdge S j i).c := by
  have ha := index_lt i.1
  have ht := slot_lt i.2
  have hA := hz (6*j + index i.1) (by omega)
  have hC := hz (6*j + 2 + slot i.2) (by omega)
  simp only [Row.source, copied, pick_pos, Row.center, mids, firstEdge_eq]
  omega

theorem last_positions (hz : Interior b z) (hj : j < b) (i : Row.Edge) :
    (Row.middle (mids z j) i : ℤ) = z (lastEdge S j i).u + (lastEdge S j i).h ∧
    (Row.target S (copied z (j+1)) i : ℤ) =
      z (lastEdge S j i).v + (lastEdge S j i).c := by
  have ha := index_lt i.1
  have ht := slot_lt i.2
  have hA := hz (6*(j+1) + index i.1) (by omega)
  have hC := hz (6*j + 2 + slot i.2) (by omega)
  simp only [Row.target, copied, pick_pos, Row.middle, mids, lastEdge_eq,
    signed_neighbor _ hC]
  exact ⟨trivial, by omega⟩

theorem first_pair (hz : Interior b z) (hj : j < b) (i : Row.Edge) :
    raw z (firstEdge S j i) =
      (Row.source S (copied z j) i, Row.center (mids z j) i - Row.source S (copied z j) i) := by
  obtain ⟨hu,hv⟩ := first_positions S hz hj i
  rw [raw, ← hu, ← hv]
  exact Prod.ext (by simp) (by dsimp only; omega)

theorem last_pair (hz : Interior b z) (hj : j < b) (i : Row.Edge) :
    raw z (lastEdge S j i) =
      (Row.middle (mids z j) i, Row.target S (copied z (j+1)) i - Row.middle (mids z j) i) := by
  obtain ⟨hu,hv⟩ := last_positions S hz hj i
  rw [raw, ← hu, ← hv]
  exact Prod.ext (by simp) (by dsimp only; omega)

theorem incidences_eq (hz : Interior b z) (hj : j < b) :
    Row.incidences S (copied z j) (copied z (j+1)) (mids z j) =
      (univ.image fun i => raw z (firstEdge S j i)) ∪
      (univ.image fun i => raw z (lastEdge S j i)) := by
  simp only [Row.incidences, first_pair S hz hj, last_pair S hz hj]

/-- Each column contains precisely the 16b directed edge incidences. -/
theorem collected_eq (hz : Interior b z) :
    Row.collected S (copied z) (mids z) (range b) =
      (range (16*b)).image (fun a => raw z (Standard.edge (exits S) (entries S) a)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    have hj' := mem_range.mp hj
    rw [incidences_eq S hz hj'] at hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      have hi := code_lt i
      exact mem_image.mpr ⟨16*j+code i,mem_range.mpr (by omega),rfl⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      have hi := code_lt i
      exact mem_image.mpr ⟨16*j+8+code i,mem_range.mpr (by omega),rfl⟩
  · intro hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have ha' := mem_range.mp ha
    have hj : a / 16 < b := by omega
    obtain ⟨i,hi⟩ := code_surj (Nat.mod_lt a (by decide : 0 < 8))
    refine mem_biUnion.mpr ⟨a/16, mem_range.mpr hj, ?_⟩
    rw [incidences_eq S hz hj]
    by_cases hh : a % 16 < 8
    · refine mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,?_⟩)
      rw [firstEdge, show 16*(a/16)+code i = a by omega]
    · refine mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,?_⟩)
      rw [lastEdge, show 16*(a/16)+8+code i = a by omega]

/-- The actual position vector of a column of the quadratic grid. -/
def vertices {n d s : ℕ} (D : Diagram n d s) (K θ : Vec) (A : ℤ) (ω : Bits) : Vec :=
  D.H.position n θ A (grid D.F K ω d)

theorem raw_eq_incidence {n d s : ℕ} {D : Diagram n d s} {e : Reuse.Edge}
    (K θ : Vec) (A : ℤ) (ω : Bits) (he : e ∈ D.edges) :
    raw (vertices D K θ A ω) e = D.incidence K θ A e ω := by
  unfold raw vertices Diagram.incidence Diagram.src Diagram.primeLabel
  rw [label_eq_gap θ A _ (layered_fits (D.layered e he))]

abbrev diagram (s : ℕ) := Standard.diagram (exits S) (entries S) s

abbrev dimension (s : ℕ) := 6 * 2^s + 2
abbrev bits (s : ℕ) := s * (16 * 2^s)

variable {s : ℕ} {K θ : Vec} {A : ℤ} {ω : Bits}

theorem column_eq (hz : Interior (2^s) (vertices (diagram S s) K θ A ω)) :
    Row.collected S (copied (vertices (diagram S s) K θ A ω))
      (mids (vertices (diagram S s) K θ A ω)) (range (2^s)) =
      (diagram S s).edges.image (fun e => (diagram S s).incidence K θ A e ω) := by
  rw [collected_eq S hz]
  change _ = ((range (16 * 2^s)).image (Standard.edge (exits S) (entries S))).image _
  rw [image_image]
  apply image_congr
  intro a ha
  exact raw_eq_incidence (D := diagram S s) K θ A ω (mem_image.mpr ⟨a,ha,rfl⟩)

theorem source_nonnegative (hz : Interior (2^s) (vertices (diagram S s) K θ A ω))
    {e : Reuse.Edge} (he : e ∈ (diagram S s).edges) :
    0 ≤ (diagram S s).src K θ A e ω := by
  have h₁ := hz e.u ((diagram S s).layered e he).1
  have h₂ : -1 ≤ e.h := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    unfold Standard.edge
    dsimp only
    split
    · simp only [exits]
      omega
    · dsimp only
      split <;> decide
  change 0 ≤ vertices (diagram S s) K θ A ω e.u + e.h
  omega

theorem grid_eq (hz : ∀ ω ∈ words (bits s),
    Interior (2^s) (vertices (diagram S s) K θ A ω)) :
    ((words (bits s)).biUnion fun ω =>
      Row.collected S (copied (vertices (diagram S s) K θ A ω))
        (mids (vertices (diagram S s) K θ A ω)) (range (2^s))) =
    (diagram S s).inner K θ A := by
  ext x
  constructor
  · intro hx
    obtain ⟨ω,hω,hx⟩ := mem_biUnion.mp hx
    rw [column_eq S (hz ω hω)] at hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨e,he,mem_image.mpr ⟨ω,hω,rfl⟩⟩
  · intro hx
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    obtain ⟨ω,hω,rfl⟩ := mem_image.mp hx
    refine mem_biUnion.mpr ⟨ω,hω,?_⟩
    rw [column_eq S (hz ω hω)]
    exact mem_image.mpr ⟨e,he,rfl⟩

variable {ι : Type*} (rows : ℕ → Row) (C : ℕ → Row.Slot → ℕ)

/-- A local column starts at the global row number t. -/
def interval (t b : ℕ) : Finset ℕ := (range b).image (fun j => t+j)

theorem translated_eq {t : ℕ}
    (hr : ∀ j ≤ b, rows (t+j) = copied z j) (hc : ∀ j < b, C (t+j) = mids z j) :
    Row.collected S rows C (interval t b) = Row.collected S (copied z) (mids z) (range b) := by
  unfold Row.collected interval
  rw [image_biUnion]
  apply biUnion_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [Nat.add_assoc, hr j (by omega), hr (j+1) (by omega), hc j hj']

theorem collected_union (I : Finset ι) (J : ι → Finset ℕ) :
    Row.collected S rows C (I.biUnion J) =
      I.biUnion (fun i => Row.collected S rows C (J i)) := by
  ext x
  simp only [Row.collected, mem_biUnion]
  constructor
  · rintro ⟨j,⟨i,hi,hj⟩,hx⟩
    exact ⟨i,hi,j,hj,hx⟩
  · rintro ⟨i,hi,j,hj,hx⟩
    exact ⟨j,⟨i,hi,hj⟩,hx⟩

def covered (I : Finset ι) (t : ι → Bits → ℕ) (s : ℕ) : Finset ℕ :=
  I.biUnion fun a => (words (bits s)).biUnion fun ω => interval (t a ω) (2^s)

def Placed (K : Vec) (I : Finset ι) (t : ι → Bits → ℕ)
    (X : ι → Fin (dimension s) → ℤ) (B : ι → ℤ) : Prop :=
  ∀ a ∈ I, ∀ ω ∈ words (bits s),
    let v := vertices (diagram S s) K (Intersections.extendZero (X a)) (B a) ω
    Interior (2^s) v ∧
      (∀ j ≤ 2^s, rows (t a ω + j) = copied v j) ∧
      (∀ j < 2^s, C (t a ω + j) = mids v j)

variable {I : Finset ι} {t : ι → Bits → ℕ} {X : ι → Fin (dimension s) → ℤ} {B : ι → ℤ}

theorem collected_batch (hp : Placed S rows C K I t X B) :
    Row.collected S rows C (covered I t s) = (diagram S s).batch K I X B := by
  unfold covered Diagram.batch
  rw [collected_union]
  apply biUnion_congr rfl
  intro a ha
  rw [collected_union]
  rw [← grid_eq S (s := s) (K := K) (θ := Intersections.extendZero (X a)) (A := B a)
    (fun ω hω => (hp a ha ω hω).1)]
  apply biUnion_congr rfl
  intro ω hω
  exact translated_eq S rows C (hp a ha ω hω).2.1 (hp a ha ω hω).2.2

variable {V Q M R : ℕ} {W : Finset (Fin (dimension s) → ℤ)}
variable (chain : (diagram S s).GridChain W V Q M R)

theorem bits_pos (hs : 0 < s) : 0 < bits s :=
  Nat.mul_pos hs (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))

/-- Repeated labels in the actual joint positions required by Row.Populate. -/
theorem placed_repeated (hs : 0 < s) (hQ : 2 ≤ Q)
    (ha : (diagram S s).PositiveAnchors W)
    (hx : ∀ a ∈ I, X a ∈ chain.front (bits s))
    (hp : Placed S rows C chain.weights I t X B) :
    Row.Repeated (Row.collected S rows C (covered I t s)) (2^s) := by
  rw [collected_batch S rows C hp]
  exact Diagram.batch_repeated chain (bits_pos hs) hQ ha I X B hx
    (fun a h₁ _ he ω hω => source_nonnegative S (hp a h₁ ω hω).1 he)

/-! Agreement of the source residues on each prime fiber. -/

def Coherent (E : Layout.Edges) : Prop :=
  ∀ a ∈ E, ∀ b ∈ E, b.2 = a.2 → b.1 ≡ a.1 [MOD a.2]

def DistinctAcross (J : Finset ι) (E : ι → Layout.Edges) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
    Disjoint ((E i).image Prod.snd) ((E j).image Prod.snd)

theorem coherent_union {J : Finset ι} {E : ι → Layout.Edges}
    (hd : DistinctAcross J E) (hE : ∀ i ∈ J, Coherent (E i)) :
    Coherent (J.biUnion E) := by
  intro a ha b hb heq
  obtain ⟨i,hi,hai⟩ := mem_biUnion.mp ha
  obtain ⟨j,hj,hbj⟩ := mem_biUnion.mp hb
  by_cases hij : i = j
  · subst j
    exact hE i hi a hai b hbj heq
  · exact False.elim ((Finset.disjoint_left.mp (hd i hi j hj hij))
      (mem_image_of_mem Prod.snd hai) (mem_image.mpr ⟨b,hbj,heq⟩))

def Isolated (S : Segment) (K : Vec) (I : Finset ι)
    (X : ι → Fin (dimension s) → ℤ) (B : ι → ℤ) : Prop :=
  (∀ a ∈ I, DistinctAcross (diagram S s).edges
    ((diagram S s).row K (Intersections.extendZero (X a)) (B a))) ∧
  DistinctAcross I
    (fun a => (diagram S s).inner K (Intersections.extendZero (X a)) (B a))

theorem placed_coherent (hs : 0 < s) (hQ : 2 ≤ Q)
    (ha : (diagram S s).PositiveAnchors W)
    (hx : ∀ a ∈ I, X a ∈ chain.front (bits s))
    (hp : Placed S rows C chain.weights I t X B)
    (hd : Isolated S chain.weights I X B) :
    Coherent (Row.collected S rows C (covered I t s)) := by
  rw [collected_batch S rows C hp]
  apply coherent_union hd.2
  intro a hai
  apply coherent_union (hd.1 a hai)
  intro e he x hx' y hy' heq
  have hpos := Diagram.chain_positive chain ha (hx a hai) (A := B a)
    (fun _ het ω hω => source_nonnegative S (hp a hai ω hω).1 het)
  have hm := Diagram.row_congruent (Diagram.chain_spacious chain (bits_pos hs) hQ)
    hpos he hy' hx' heq
  rw [heq] at hm
  exact hm

theorem coherent_complete {J : Finset ℕ} {m : ℕ}
    (hi : Coherent (Row.collected S rows C J))
    (ho : Set.InjOn Prod.snd (↑(Row.collected S rows C (range m \ J)) : Set (ℕ × ℕ)))
    (hsep : Disjoint ((Row.collected S rows C J).image Prod.snd)
      ((Row.collected S rows C (range m \ J)).image Prod.snd)) :
    Coherent (Row.collected S rows C (range m)) := by
  have hsplit (a) (ha : a ∈ Row.collected S rows C (range m)) :
      a ∈ Row.collected S rows C J ∨ a ∈ Row.collected S rows C (range m \ J) := by
    obtain ⟨j,hj,ha⟩ := mem_biUnion.mp ha
    by_cases h : j ∈ J
    · exact Or.inl (mem_biUnion.mpr ⟨j,h,ha⟩)
    · exact Or.inr (mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨hj,h⟩,ha⟩)
  intro a ha b hb heq
  rcases hsplit a ha with hai | hao <;> rcases hsplit b hb with hbi | hbo
  · exact hi a hai b hbi heq
  · exact False.elim (Finset.disjoint_left.mp hsep
      (mem_image_of_mem Prod.snd hai) (mem_image.mpr ⟨b,hbo,heq⟩))
  · exact False.elim (Finset.disjoint_left.mp hsep
      (mem_image_of_mem Prod.snd hbi) (mem_image.mpr ⟨a,hao,heq.symm⟩))
  · have he := ho hbo hao heq
    rw [he]

theorem source_iff {E : Layout.Edges} (hc : Coherent E)
    (hno : ∀ a ∈ E, ∀ b ∈ E, b.2 ≠ a.2 → ¬ b.1 ≡ a.1 [MOD a.2]) :
    ∀ a ∈ E, ∀ b ∈ E, b.1 ≡ a.1 [MOD a.2] ↔ b.2 = a.2 := by
  intro a ha b hb
  exact ⟨fun h => Classical.byContradiction fun hn => hno a ha b hb hn h, hc a ha b hb⟩

/-! Counting the occupied joints and the old rows. -/

/-- All starts are positive, and even the final endpoint of a column
precedes the initial endpoint of the next column. -/
structure Spaced (I : Finset ι) (t : ι → Bits → ℕ) (s m : ℕ) : Prop where
  inside : ∀ a ∈ I, ∀ ω ∈ words (bits s), 0 < t a ω ∧ t a ω + 2^s < m
  apart : ∀ a ∈ I, ∀ ω ∈ words (bits s), ∀ a' ∈ I, ∀ ω' ∈ words (bits s),
    a ≠ a' ∨ ω ≠ ω' → t a ω + 2^s < t a' ω' ∨ t a' ω' + 2^s < t a ω

def windows (I : Finset ι) (t : ι → Bits → ℕ) (s w : ℕ) : Finset ℕ :=
  I.biUnion fun a => (words (bits s)).biUnion fun ω => interval (t a ω) w

/-- The sum Row.total counts row j+1 at index j. -/
def active (I : Finset ι) (t : ι → Bits → ℕ) (s : ℕ) : Finset ℕ :=
  windows I (fun a ω => t a ω - 1) s (2^s+1)

theorem interval_card (t w : ℕ) : (interval t w).card = w := by
  unfold interval
  rw [card_image_of_injOn, card_range]
  exact fun _ _ _ _ h => Nat.add_left_cancel h

theorem interval_disjoint {t t' w : ℕ} (h : t+w ≤ t' ∨ t'+w ≤ t) :
    Disjoint (interval t w) (interval t' w) := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  obtain ⟨i',hi',he⟩ := mem_image.mp hj'
  have := mem_range.mp hi
  have := mem_range.mp hi'
  omega

theorem windows_card {s w : ℕ}
    (hd : ∀ a ∈ I, ∀ ω ∈ words (bits s), ∀ a' ∈ I, ∀ ω' ∈ words (bits s),
      a ≠ a' ∨ ω ≠ ω' → t a ω + w ≤ t a' ω' ∨ t a' ω' + w ≤ t a ω) :
    (windows I t s w).card = w * (I.card * 2^bits s) := by
  let J := fun a => (words (bits s)).biUnion fun ω => interval (t a ω) w
  have hj (a) (ha : a ∈ I) : (J a).card = 2^bits s * w := by
    unfold J
    rw [card_biUnion]
    · rw [sum_const_nat (m := w) (by intro ω _; exact interval_card _ _), card_words]
    · intro ω hω ω' hω' hne
      exact interval_disjoint (hd a ha ω hω a ha ω' hω' (Or.inr hne))
  have hpair : (↑I : Set ι).PairwiseDisjoint J := by
    intro a ha a' ha' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro j hj' hj''
    obtain ⟨ω,hω,h⟩ := mem_biUnion.mp hj'
    obtain ⟨ω',hω',h'⟩ := mem_biUnion.mp hj''
    exact Finset.disjoint_left.mp
      (interval_disjoint (hd a ha ω hω a' ha' ω' hω' (Or.inl hne))) h h'
  change (I.biUnion J).card = _
  rw [card_biUnion hpair, sum_const_nat hj]
  ac_rfl

theorem windows_subset {s w m : ℕ}
    (hi : ∀ a ∈ I, ∀ ω ∈ words (bits s), t a ω + w ≤ m) :
    windows I t s w ⊆ range m := by
  intro j hj
  obtain ⟨a,ha,hj⟩ := mem_biUnion.mp hj
  obtain ⟨ω,hω,hj⟩ := mem_biUnion.mp hj
  obtain ⟨i,hi',rfl⟩ := mem_image.mp hj
  have := mem_range.mp hi'
  have := hi a ha ω hω
  exact mem_range.mpr (by omega)

variable {m : ℕ}

theorem covered_count (hg : Spaced I t s m) :
    covered I t s ⊆ range m ∧ (covered I t s).card = 2^s * (I.card * 2^bits s) := by
  constructor
  · exact windows_subset (t := t) (s := s) (w := 2^s) fun a ha ω hω =>
      (hg.inside a ha ω hω).2.le
  · apply windows_card (t := t) (s := s) (w := 2^s)
    intro a ha ω hω a' ha' ω' hω' hne
    have := hg.apart a ha ω hω a' ha' ω' hω' hne
    omega

theorem active_count (hg : Spaced I t s m) :
    active I t s ⊆ range m ∧ (active I t s).card = (2^s+1) * (I.card * 2^bits s) := by
  unfold active
  constructor
  · apply windows_subset
    intro a ha ω hω
    have := hg.inside a ha ω hω
    omega
  · apply windows_card
    intro a ha ω hω a' ha' ω' hω' hne
    have := hg.inside a ha ω hω
    have := hg.inside a' ha' ω' hω'
    have := hg.apart a ha ω hω a' ha' ω' hω' hne
    omega

def OutsideFree (rows : ℕ → Row) (I : Finset ι) (t : ι → Bits → ℕ) (s m : ℕ) : Prop :=
  ∀ j < m, j ∉ active I t s → ∃ u v, rows (j+1) = Row.free u v

theorem rows_total (hg : Spaced I t s m) (hp : Placed S rows C K I t X B)
    (hfree : OutsideFree rows I t s m) :
    Row.total rows m = (2^s+1) * (I.card * 2^bits s) := by
  obtain ⟨hsub,hcard⟩ := active_count hg
  have hz (j) (hj : j ∈ range m) (hn : j ∉ active I t s) : Row.count (rows (j+1)) = 0 := by
    obtain ⟨u,v,h⟩ := hfree j (mem_range.mp hj) hn
    rw [h]
    rfl
  unfold Row.total
  rw [← sum_subset hsub hz]
  have hone (j) (hj : j ∈ active I t s) : Row.count (rows (j+1)) = 1 := by
    obtain ⟨a,ha,hj⟩ := mem_biUnion.mp hj
    obtain ⟨ω,hω,hj⟩ := mem_biUnion.mp hj
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
    have hl' : l < 2^s+1 := mem_range.mp hl
    have ht := (hg.inside a ha ω hω).1
    rw [show t a ω - 1 + l + 1 = t a ω + l by omega,
        (hp a ha ω hω).2.1 l (by omega)]
    rfl
  rw [sum_const_nat hone, Nat.mul_one, hcard]

/-- The counted fields of Row.Populate, including the spare labels in
the ordinary joints. The lower bound on G is left to geometric packing. -/
theorem populate_counts (hs : 0 < s) (hQ : 2 ≤ Q)
    (ha : (diagram S s).PositiveAnchors W)
    (hx : ∀ a ∈ I, X a ∈ chain.front (bits s))
    (hp : Placed S rows C chain.weights I t X B)
    (hg : Spaced I t s m) (hfree : OutsideFree rows I t s m) :
    let G := I.card * 2^bits s
    let J := covered I t s
    Row.total rows m = (2^s+1)*G ∧ J ⊆ range m ∧ J.card = 2^s*G ∧
      Row.Repeated (Row.collected S rows C J) (2^s) :=
  ⟨rows_total S rows C hg hp hfree, (covered_count hg).1, (covered_count hg).2,
    placed_repeated S rows C chain hs hQ ha hx hp⟩


end

end GN06.ReuseRows
