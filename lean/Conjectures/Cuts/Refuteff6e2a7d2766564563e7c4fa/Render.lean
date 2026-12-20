import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ReuseRows

/-! Assemble all copied rows and joint centers on disjoint columns.
A column of width b uses b+1 rows, but only b internal joints.
The supplied functions are indexed by actual row and joint numbers. -/

namespace GN06.ReuseRows

open Finset GN06.Segments GN06.Reuse GN06.ReuseBridge

noncomputable section
open scoped Classical

variable {ι : Type*} {I : Finset ι} {t : ι → Bits → ℕ} {s m w j : ℕ}
  {a : ι} {ω : Bits}

theorem mem_windows_iff :
    j ∈ windows I t s w ↔ ∃ a ∈ I, ∃ ω ∈ words (bits s), ∃ d < w, t a ω + d = j := by
  simp only [windows, mem_biUnion, interval, mem_image, mem_range]

theorem Spaced.row_bounds (hg : Spaced I t s m)
    (hj : j ∈ windows I t s (2^s+1)) : 0 < j ∧ j < m := by
  obtain ⟨a,ha,ω,hω,d,hd,rfl⟩ := mem_windows_iff.mp hj
  have := hg.inside a ha ω hω
  omega

/-- The offset in the definition of active is exactly the shift by one
in the definition of Row.total. -/
theorem Spaced.mem_active_iff (hg : Spaced I t s m) :
    j ∈ active I t s ↔ j+1 ∈ windows I t s (2^s+1) := by
  unfold active
  rw [mem_windows_iff, mem_windows_iff]
  constructor
  · rintro ⟨a,ha,ω,hω,d,hd,rfl⟩
    have := (hg.inside a ha ω hω).1
    exact ⟨a,ha,ω,hω,d,hd,by omega⟩
  · rintro ⟨a,ha,ω,hω,d,hd,he⟩
    have := (hg.inside a ha ω hω).1
    exact ⟨a,ha,ω,hω,d,hd,by omega⟩

/-- No two local coordinates, even on the closed row windows, can
write different values at the same global index. -/
theorem Spaced.unique {a' : ι} {ω' : Bits} {d d' : ℕ}
    (hg : Spaced I t s m) (ha : a ∈ I) (hω : ω ∈ words (bits s)) (hd : d ≤ 2^s)
    (ha' : a' ∈ I) (hω' : ω' ∈ words (bits s)) (hd' : d' ≤ 2^s)
    (he : t a ω + d = t a' ω' + d') :
    (a,ω,d) = (a',ω',d') := by
  by_cases h : a ≠ a' ∨ ω ≠ ω'
  · have := hg.apart a ha ω hω a' ha' ω' hω' h
    omega
  have ea : a = a' := by_contra fun hn => h (Or.inl hn)
  have ew : ω = ω' := by_contra fun hn => h (Or.inr hn)
  subst a' ω'
  rw [Nat.add_left_cancel he]

theorem Spaced.before_first (hg : Spaced I t s m)
    (ha : a ∈ I) (hω : ω ∈ words (bits s)) :
    t a ω - 1 ∈ range m \ covered I t s := by
  have hi := hg.inside a ha ω hω
  refine mem_sdiff.mpr ⟨mem_range.mpr ((Nat.sub_le _ _).trans_lt
    ((Nat.le_add_right _ _).trans_lt hi.2)),?_⟩
  intro hj
  obtain ⟨a',ha',ω',hω',d,hd,he⟩ := mem_windows_iff.mp
    (show t a ω - 1 ∈ windows I t s (2^s) from hj)
  have hu := hg.unique ha hω (Nat.zero_le _) ha' hω' (Nat.succ_le_of_lt hd)
    (by omega)
  have : 0 = d + 1 := congrArg (fun p => p.2.2) hu
  omega

theorem Spaced.after_last (hg : Spaced I t s m)
    (ha : a ∈ I) (hω : ω ∈ words (bits s)) :
    t a ω + 2^s ∈ range m \ covered I t s := by
  refine mem_sdiff.mpr ⟨mem_range.mpr (hg.inside a ha ω hω).2,?_⟩
  intro hj
  obtain ⟨a',ha',ω',hω',d,hd,he⟩ := mem_windows_iff.mp
    (show t a ω + 2^s ∈ windows I t s (2^s) from hj)
  have hu := hg.unique ha hω le_rfl ha' hω' hd.le he.symm
  have : 2^s = d := congrArg (fun p => p.2.2) hu
  omega

private theorem address (hj : j ∈ windows I t s w) :
    ∃ p : ι × Bits × ℕ, p.1 ∈ I ∧ p.2.1 ∈ words (bits s) ∧
      p.2.2 < w ∧ t p.1 p.2.1 + p.2.2 = j := by
  obtain ⟨a,ha,ω,hω,d,hd,he⟩ := mem_windows_iff.mp hj
  exact ⟨(a,ω,d),ha,hω,hd,he⟩

variable {α : Type*}

private def overlay (I : Finset ι) (t : ι → Bits → ℕ) (s w : ℕ)
    (f : ι × Bits × ℕ → α) (g : ℕ → α) (j : ℕ) : α :=
  if h : j ∈ windows I t s w then f (address h).choose else g j

private theorem overlay_on {d : ℕ} (hg : Spaced I t s m) (hw : w ≤ 2^s+1)
    (f : ι × Bits × ℕ → α) (g : ℕ → α)
    (ha : a ∈ I) (hω : ω ∈ words (bits s)) (hd : d < w) :
    overlay I t s w f g (t a ω+d) = f (a,ω,d) := by
  have hm : t a ω+d ∈ windows I t s w :=
    mem_windows_iff.mpr ⟨a,ha,ω,hω,d,hd,rfl⟩
  rw [overlay, dite_eq_left hm]
  apply congrArg f
  obtain ⟨ha',hω',hd',he⟩ := (address hm).choose_spec
  exact hg.unique ha' hω' (Nat.le_of_lt_succ (lt_of_lt_of_le hd' hw))
    ha hω (Nat.le_of_lt_succ (lt_of_lt_of_le hd hw)) he

private theorem overlay_off (f : ι × Bits × ℕ → α) (g : ℕ → α)
    (hj : j ∉ windows I t s w) :
    overlay I t s w f g j = g j := by
  rw [overlay, dite_eq_right hj]

variable (S : Segment) (K : Vec) (I : Finset ι) (t : ι → Bits → ℕ)
  (X : ι → Fin (dimension s) → ℤ) (B : ι → ℤ)
  (u v : ℕ → ℕ) (C₀ : ℕ → Row.Slot → ℕ)

/-- Use both endpoint rows of each copy column. -/
def renderRows : ℕ → Row :=
  overlay I t s (2^s+1)
    (fun p => copied (vertices (diagram S s) K (Intersections.extendZero (X p.1))
      (B p.1) p.2.1) p.2.2)
    (fun j => Row.free (u j) (v j))

/-- The joint after the last row of each column is ordinary. -/
def renderCenters : ℕ → Row.Slot → ℕ :=
  overlay I t s (2^s)
    (fun p => mids (vertices (diagram S s) K (Intersections.extendZero (X p.1))
      (B p.1) p.2.1) p.2.2)
    C₀

/-- The local input needed to place the integer coordinates into rows. -/
def AllInterior (S : Segment) (K : Vec) (I : Finset ι)
    (X : ι → Fin (dimension s) → ℤ) (B : ι → ℤ) : Prop :=
  ∀ a ∈ I, ∀ ω ∈ words (bits s),
    Interior (2^s) (vertices (diagram S s) K (Intersections.extendZero (X a)) (B a) ω)

/-- A placed array with every ordinary entry fixed by its supplied data. -/
structure Rendered (r : ℕ → Row) (C : ℕ → Row.Slot → ℕ) : Prop where
  placed : Placed S r C K I t X B
  off : ∀ j ∉ windows I t s (2^s+1), r j = Row.free (u j) (v j)
  centers : ∀ j ∉ covered I t s, C j = C₀ j

variable {S K I t X B u v C₀} {r : ℕ → Row} {C : ℕ → Row.Slot → ℕ}

theorem Spaced.rendered (hg : Spaced I t s m) (hz : AllInterior S K I X B)
    (u v : ℕ → ℕ) (C₀ : ℕ → Row.Slot → ℕ) :
    Rendered S K I t X B u v C₀ (renderRows S K I t X B u v)
      (renderCenters S K I t X B C₀) := by
  constructor
  · intro a ha ω hω
    refine ⟨hz a ha ω hω,?_,?_⟩
    · intro d hd
      unfold renderRows
      exact overlay_on hg le_rfl _ _ ha hω (Nat.lt_succ_of_le hd)
    · intro d hd
      unfold renderCenters
      exact overlay_on hg (Nat.le_succ _) _ _ ha hω hd
  · intro j hj
    exact overlay_off _ _ hj
  · intro j hj
    exact overlay_off (w := 2^s) (I := I) (t := t) (s := s) _ _ hj

namespace Rendered

variable (h : Rendered S K I t X B u v C₀ r C) (hg : Spaced I t s m)

include h hg

theorem first : r 0 = Row.free (u 0) (v 0) :=
  h.off _ (fun hj => (Nat.lt_irrefl 0) (hg.row_bounds hj).1)

theorem last : r m = Row.free (u m) (v m) :=
  h.off _ (fun hj => (Nat.lt_irrefl m) (hg.row_bounds hj).2)

theorem outside (j : ℕ) (hj : j ∉ active I t s) :
    r (j+1) = Row.free (u (j+1)) (v (j+1)) :=
  h.off _ (fun he => hj (hg.mem_active_iff.mpr he))

theorem free : OutsideFree r I t s m :=
  fun j _ hj => ⟨_,_,h.outside hg j hj⟩

end Rendered

/-- Both displacements at every local row must satisfy the original
alignment conditions. This includes each column's final row. -/
def AllAligned (S : Segment) (K : Vec) (I : Finset ι)
    (X : ι → Fin (dimension s) → ℤ) (B : ι → ℤ) (P : Layout) (b k k' : ℕ) : Prop :=
  ∀ a ∈ I, ∀ ω ∈ words (bits s),
    let z := vertices (diagram S s) K (Intersections.extendZero (X a)) (B a) ω
    ∀ d ≤ 2^s, P.Aligned S b k k' (z (6*d)).toNat ∧
      P.Aligned S b k k' (z (6*d+1)).toNat

/-- This equivalence applies to any placed array with free exterior. -/
theorem Spaced.ready_iff (hg : Spaced I t s m) (hp : Placed S r C K I t X B)
    (hf : OutsideFree r I t s m) (P : Layout) (b k k' : ℕ) :
    (∀ j < m, Row.Ready S P b k k' (r (j+1))) ↔ AllAligned S K I X B P b k k' := by
  constructor
  · intro h a ha ω hω
    dsimp only
    intro d hd
    have := hg.inside a ha ω hω
    have hrow := h (t a ω + d - 1) (by omega)
    rw [show t a ω + d - 1 + 1 = t a ω + d by omega,
      (hp a ha ω hω).2.1 d hd] at hrow
    exact hrow
  · intro h j hj
    by_cases hm : j ∈ active I t s
    · obtain ⟨a,ha,ω,hω,d,hd,he⟩ := mem_windows_iff.mp (hg.mem_active_iff.mp hm)
      have hd' := Nat.le_of_lt_succ hd
      rw [← he, (hp a ha ω hω).2.1 d hd']
      exact h a ha ω hω d hd'
    · obtain ⟨u,v,he⟩ := hf j hj hm
      rw [he]
      trivial

/-- An existential form with the fields used in the one-scale assembly. -/
theorem Spaced.render (hg : Spaced I t s m) (hz : AllInterior S K I X B)
    (u v : ℕ → ℕ) (C₀ : ℕ → Row.Slot → ℕ) :
    ∃ (r : ℕ → Row) (C : ℕ → Row.Slot → ℕ),
      Placed S r C K I t X B ∧ OutsideFree r I t s m ∧
      r 0 = Row.free (u 0) (v 0) ∧ r m = Row.free (u m) (v m) ∧
      (∀ j ∉ active I t s, r (j+1) = Row.free (u (j+1)) (v (j+1))) ∧
      (∀ j ∉ covered I t s, C j = C₀ j) ∧
      ∀ P b k k', (∀ j < m, Row.Ready S P b k k' (r (j+1))) ↔
        AllAligned S K I X B P b k k' := by
  have h := hg.rendered hz u v C₀
  exact ⟨_,_,h.placed,h.free hg,h.first hg,h.last hg,h.outside hg,h.centers,
    hg.ready_iff h.placed (h.free hg)⟩

namespace Rendered

variable (h : Rendered S K I t X B u v C₀ r C)

include h

/-- At an ordinary joint the preceding row is either free or the
last row of one of the columns. -/
theorem left (hj : j ∉ covered I t s) :
    r j = Row.free (u j) (v j) ∨
      ∃ a ∈ I, ∃ ω ∈ words (bits s), j = t a ω + 2^s ∧
        r j = copied (vertices (diagram S s) K (Intersections.extendZero (X a)) (B a) ω)
          (2^s) := by
  by_cases hm : j ∈ windows I t s (2^s+1)
  · obtain ⟨a,ha,ω,hω,d,hd,rfl⟩ := mem_windows_iff.mp hm
    have hn : ¬ d < 2^s := fun hl =>
      hj (mem_windows_iff.mpr ⟨a,ha,ω,hω,d,hl,rfl⟩)
    have he : d = 2^s := by omega
    subst d
    exact Or.inr ⟨a,ha,ω,hω,rfl,(h.placed a ha ω hω).2.1 _ le_rfl⟩
  · exact Or.inl (h.off j hm)

/-- At an ordinary joint the following row is either free or the
first row of one of the columns. -/
theorem right (hj : j ∉ covered I t s) :
    r (j+1) = Row.free (u (j+1)) (v (j+1)) ∨
      ∃ a ∈ I, ∃ ω ∈ words (bits s), j+1 = t a ω ∧
        r (j+1) = copied (vertices (diagram S s) K (Intersections.extendZero (X a)) (B a) ω)
          0 := by
  by_cases hm : j+1 ∈ windows I t s (2^s+1)
  · obtain ⟨a,ha,ω,hω,d,hd,he⟩ := mem_windows_iff.mp hm
    cases d with
    | zero =>
      refine Or.inr ⟨a,ha,ω,hω,he.symm,?_⟩
      rw [← he]
      exact (h.placed a ha ω hω).2.1 0 (Nat.zero_le _)
    | succ d =>
      exact False.elim (hj (mem_windows_iff.mpr
        ⟨a,ha,ω,hω,d,Nat.lt_of_succ_lt_succ hd,Nat.succ.inj he⟩))
  · exact Or.inl (h.off (j+1) hm)

/-- Specifying ordinary centers after choosing rows does not change
any of the internal grid edges. -/
theorem ordinary_eq (m : ℕ) :
    Row.collected S r C (range m \ covered I t s) =
      Row.collected S r C₀ (range m \ covered I t s) := by
  unfold Row.collected
  apply biUnion_congr rfl
  intro j hj
  rw [h.centers j (mem_sdiff.mp hj).2]

theorem collected_eq (hg : Spaced I t s m) :
    Row.collected S r C (range m) = (diagram S s).batch K I X B ∪
      Row.collected S r C₀ (range m \ covered I t s) := by
  rw [← collected_batch S r C h.placed, ← h.ordinary_eq m]
  ext e
  simp only [Row.collected, mem_biUnion, mem_union, mem_sdiff]
  constructor
  · rintro ⟨j,hj,he⟩
    by_cases hm : j ∈ covered I t s
    · exact Or.inl ⟨j,hm,he⟩
    · exact Or.inr ⟨j,⟨hj,hm⟩,he⟩
  · rintro (⟨j,hj,he⟩ | ⟨j,⟨hj,_⟩,he⟩)
    · exact ⟨j,(covered_count hg).1 hj,he⟩
    · exact ⟨j,hj,he⟩

end Rendered

/-- Every internal source is strictly positive as soon as the first
half-step labels are positive. In particular, a middle center cannot
be one, even though Interior itself only asks for a lower bound of one. -/
theorem Placed.source_pos (hp : Placed S r C K I t X B)
    (hlabel : ∀ e ∈ Row.collected S r C (covered I t s), 0 < e.2)
    (e : ℕ × ℕ) (he : e ∈ Row.collected S r C (covered I t s)) :
    0 < e.1 := by
  obtain ⟨j,hj,he⟩ := mem_biUnion.mp he
  have hsrc (i : Row.Edge) : 0 < Row.source S (r j) i := by
    obtain ⟨a,ha,ω,hω,d,hd,heq⟩ := mem_windows_iff.mp
      (show j ∈ windows I t s (2^s) from hj)
    rw [← heq, (hp a ha ω hω).2.1 d hd.le, copied, Row.source, pick_pos]
    have hi := index_lt i.1
    have hz := (hp a ha ω hω).1 (6*d + index i.1) (by omega)
    omega
  rcases mem_union.mp he with he | he
  · obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact hsrc i
  · obtain ⟨i,_,rfl⟩ := mem_image.mp he
    have hgap : 0 < Row.center (C j) i - Row.source S (r j) i :=
      hlabel (Row.source S (r j) i,Row.center (C j) i - Row.source S (r j) i)
        (mem_biUnion.mpr ⟨j,hj,mem_union_left _ (mem_image_of_mem _ (mem_univ i))⟩)
    have := hsrc i
    change 0 < Row.middle (C j) i
    unfold Row.center at hgap
    unfold Row.middle Obstruction.neighbor
    split <;> omega

end
end GN06.ReuseRows
