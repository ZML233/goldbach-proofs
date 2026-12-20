import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Reduction

/-! A row is either a pair of free centers or two shifted copies of the
input segment. Four intermediate centers suffice between adjacent rows.
The result constructs the entire layered block from numerical edge data. -/

namespace GN06.Segments

open GN06.Obstruction

inductive Row
  | free (c d : ℕ)
  | copied (u v : ℕ)

namespace Row

abbrev Slot := Bool × Bool
abbrev Edge := Bool × Slot

def pick (a b : ℕ) (s : Bool) : ℕ := if s then a else b

def count : Row → ℕ
  | free _ _ => 0
  | copied _ _ => 1

def body (S : Segment) (u v : ℕ) : Block S.length :=
  (S.block.shift u).parallel (S.block.shift v)

def front (S : Segment) : Row → Finset ℕ
  | free a b => pair a b
  | copied u v => (body S u v).first

def back (S : Segment) : Row → Finset ℕ
  | free a b => pair a b
  | copied u v => (body S u v).last

/-- Duplicating a free source in the copy index uses only four distinct
sources and gives both kinds of rows the same finite index type. -/
def source (S : Segment) (R : Row) (e : Edge) : ℕ :=
  match R with
  | free a b => neighbor (pick a b e.2.1) e.2.2
  | copied u v => pick u v e.1 + neighbor (pick S.output₁ S.output₂ e.2.1) e.2.2

def target (S : Segment) (R : Row) (e : Edge) : ℕ :=
  match R with
  | free a b => pick a b e.1
  | copied u v => pick u v e.1 + pick S.input₁ S.input₂ e.2.1

def center (C : Slot → ℕ) (e : Edge) : ℕ := C e.2
def middle (C : Slot → ℕ) (e : Edge) : ℕ := neighbor (C e.2) e.1

def Ready (S : Segment) (P : Layout) (b k K : ℕ) : Row → Prop
  | free _ _ => True
  | copied u v => P.Aligned S b k K u ∧ P.Aligned S b k K v

def Joint (S : Segment) (P : Layout) (b K : ℕ) (L R : Row) (C : Slot → ℕ) : Prop :=
  (∀ i, source S L i < center C i ∧
    P.Link b K (source S L i) (center C i - source S L i)) ∧
  (∀ i, middle C i < target S R i ∧
    P.Link b K (middle C i) (target S R i - middle C i))

variable {b k K n a x y : ℕ} {S : Segment} {P : Layout} {L R : Row} {C : Slot → ℕ}

theorem mem_pair :
    a ∈ pair x y ↔ ∃ i j, neighbor (pick x y i) j = a := by
  simp [pair, neighbor, pick, eq_comm]
  tauto

theorem mem_two :
    a ∈ ((pair x y).image (b + ·) ∪ (pair x y).image (k + ·)) ↔
    ∃ i j t, pick b k i + neighbor (pick x y j) t = a := by
  simp only [Finset.mem_union, Finset.mem_image, mem_pair]
  constructor
  · rintro (⟨w, ⟨j,t,rfl⟩, rfl⟩ | ⟨w, ⟨j,t,rfl⟩, rfl⟩)
    · exact ⟨true, j, t, rfl⟩
    · exact ⟨false, j, t, rfl⟩
  · rintro ⟨i,j,t,rfl⟩
    cases i
    · exact Or.inr ⟨_,⟨j,t,rfl⟩,rfl⟩
    · exact Or.inl ⟨_,⟨j,t,rfl⟩,rfl⟩

theorem back_iff (hs : S.Fits b k) :
    a ∈ back S L ↔ ∃ e, source S L e = a := by
  obtain ⟨_,_,_,_,_,_,_,hz,_⟩ := hs
  cases L with
  | free u v =>
    rw [back,mem_pair]
    exact ⟨fun ⟨j,t,h⟩ => ⟨(true,j,t),h⟩,fun ⟨e,h⟩ => ⟨e.2.1,e.2.2,h⟩⟩
  | copied u v =>
    unfold Block.last at hz
    rw [back,body,Block.last,Block.layer_parallel,Block.layer_shift,Block.layer_shift,hz,mem_two]
    exact ⟨fun ⟨i,j,t,h⟩ => ⟨(i,j,t),h⟩,fun ⟨e,h⟩ => ⟨e.1,e.2.1,e.2.2,h⟩⟩

theorem front_iff (hs : S.Fits b k) :
    a ∈ front S R ↔ ∃ e t, neighbor (target S R e) t = a := by
  obtain ⟨_,hpos,hgap,_,_,_,hf,_⟩ := hs
  cases R with
  | free u v =>
    rw [front,mem_pair]
    exact ⟨fun ⟨j,t,h⟩ => ⟨(j,true,true),t,h⟩,fun ⟨e,t,h⟩ => ⟨e.1,t,h⟩⟩
  | copied u v =>
    unfold Block.first at hf
    rw [front,body,Block.first,Block.layer_parallel,Block.layer_shift,Block.layer_shift,hf,mem_two]
    have shift (i j t r : Bool) :
        neighbor (target S (copied u v) (i,j,r)) t =
        pick u v i + neighbor (pick S.input₁ S.input₂ j) t := by
      have hp : 0 < pick S.input₁ S.input₂ j := by
        cases j <;> simp only [pick,Bool.false_eq_true,ite_false,ite_true] <;> omega
      cases t <;> simp only [target,neighbor,Bool.false_eq_true,ite_false,ite_true] <;> omega
    constructor
    · rintro ⟨i,j,t,h⟩
      exact ⟨(i,j,true),t,(shift i j t true).trans h⟩
    · rintro ⟨⟨i,j,r⟩,t,h⟩
      exact ⟨i,j,t,(shift i j t r).symm.trans h⟩

theorem links_built {f g : Edge → ℕ}
    (h : ∀ i, P.Link b K (f i) (g i - f i)) :
    P.Built S b k K (Block.links f g) 0 1 := by
  refine Layout.Built.link ?_ (Block.fits_links.mpr h)
  exact Finset.card_image_le.trans (by simp [Fintype.card_prod,Edge,Slot])

def bridge (S : Segment) (L R : Row) (C : Slot → ℕ) : Block 2 :=
  (Block.links (source S L) (center C)).chain
    (Block.links (middle C) (target S R))

theorem Joint.built (h : Joint S P b K L R C) :
    P.Built S b k K (bridge S L R C) 0 2 := by
  exact Layout.Built.join (links_built (fun i => (h.1 i).2)) (links_built (fun i => (h.2 i).2))
    (Block.links_join (fun i => (h.1 i).1) (fun i t => ⟨(t,i.2), rfl⟩))

theorem first_bridge (hs : S.Fits b k) : (bridge S L R C).first = back S L := by
  rw [bridge,Block.first_chain (by decide)]
  ext a
  rw [Block.mem_links_first,back_iff hs]

theorem Joint.last (h : Joint S P b K L R C) (hs : S.Fits b k) :
    (bridge S L R C).last = front S R := by
  rw [bridge,Block.last_chain]
  ext a
  rw [Block.mem_links_last (fun i => (h.2 i).1),front_iff hs]


/-- One joint and, when present, both old copies in the row on its right. -/
theorem Joint.insert (h : Joint S P b K L R C) (hs : S.Fits b k)
    (hr : Ready S P b k K R) :
    ∃ (d : ℕ) (B : Block d), 0 < d ∧ P.Built S b k K B (count R) 2 ∧
      B.first = back S L ∧ B.last = back S R := by
  cases R with
  | free a c =>
    exact ⟨2, bridge S L (free a c) C, by decide, h.built, first_bridge hs, h.last hs⟩
  | copied u v =>
    have hx : P.Built S b k K (body S u v) 1 0 := Layout.Built.row hr.1 hr.2
    have hz : (bridge S L (copied u v) C).last = (body S u v).first := h.last hs
    exact ⟨2 + S.length, _, by omega, h.built.join hx hz.subset,
      (Block.first_chain (by decide)).trans (first_bridge hs), Block.last_chain _ _⟩

def total (rows : ℕ → Row) (m : ℕ) : ℕ :=
  ∑ t ∈ Finset.range m, count (rows (t+1))

def Route (S : Segment) (P : Layout) (b k K m : ℕ) (rows : ℕ → Row)
    (C : ℕ → Slot → ℕ) : Prop :=
  ∀ t < m, Joint S P b K (rows t) (rows (t+1)) (C t) ∧
    Ready S P b k K (rows (t+1))

variable {m G k₀ k₁ A : ℕ} {rows : ℕ → Row} {centers : ℕ → Slot → ℕ}

/-- Assemble any nonempty interval of joints. The length of every
branch through a row is independent of the copy selected. -/
theorem Route.build (h : Route S P b k K m rows centers) (hs : S.Fits b k) (hm : 0 < m) :
    ∃ (d : ℕ) (B : Block d), 0 < d ∧ P.Built S b k K B (total rows m) (2*m) ∧
      B.first = back S (rows 0) ∧ B.last = back S (rows m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    obtain ⟨hj,hr⟩ := h m (by omega)
    obtain ⟨d,B,hd,hb,hf,hz⟩ := hj.insert hs hr
    cases Nat.eq_zero_or_pos m with
    | inl hm =>
      subst m
      simpa [total] using
        (show ∃ (d : ℕ) (B : Block d), 0 < d ∧ P.Built S b k K B (count (rows 1)) 2 ∧
          B.first = back S (rows 0) ∧ B.last = back S (rows 1) from ⟨d,B,hd,hb,hf,hz⟩)
    | inr hp =>
      obtain ⟨e,D,he,hw,hwf,hwz⟩ := ih (fun t ht => h t (by omega)) hp
      rw [total, Finset.sum_range_succ, Nat.mul_succ]
      refine ⟨e+d,D.chain B,by omega,hw.join hb (hwz.trans hf.symm).subset,?_,?_⟩
      · exact (Block.first_chain he).trans hwf
      · exact (Block.last_chain D B).trans hz

/-- All inputs to the one-scale step are now numerical centers,
translations, single-prime divisibilities and counts. -/
def Arrange (b k₀ : ℕ) : Prop :=
  ∀ k ≥ k₀, ∀ S : Segment, S.Fits b k →
    ∃ (P : Layout) (G : ℕ) (rows : ℕ → Row) (centers : ℕ → Slot → ℕ),
      let K := advance k
      P.Local b k K ∧ rows 0 = free P.start₁ P.start₂ ∧
      rows (copies K) = free P.stop₁ P.stop₂ ∧
      Route S P b k K (copies K) rows centers ∧
      total rows (copies K) = (b+1)*G ∧ Nonempty (Ledger P b G (copies K))

theorem Arrange.place (h : Arrange b k₀) : Layout.Place b k₀ := by
  intro k hk S hs
  obtain ⟨P,G,r,c,hl,h0,hm,hr,hn,hg⟩ := h k hk S hs
  obtain ⟨d,B,_,hb,hf,hz⟩ := hr.build hs (copies_pos _)
  rw [h0] at hf
  rw [hm] at hz
  rw [hn] at hb
  exact ⟨P,G,d,B,hl,hb,hf,hz,hg⟩

theorem refute_of_arrange_finish (hb : 2^32 ≤ b) (ha : Arrange b k₀)
    (ht : Finish b k₁ A) : ¬ Frozen :=
  refute_of_place_finish hb ha.place ht

end Row
end GN06.Segments
