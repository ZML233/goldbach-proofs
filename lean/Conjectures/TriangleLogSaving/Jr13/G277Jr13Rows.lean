import Conjectures.TriangleLogSaving.Je09.Base

/- The original board and its rank theorem are reused from JE09,
   goldbach-proofs commit cf84d48d5d1f055a50680fc29f5047e97f87b230. -/

namespace JR13

open Finset

structure Attachment where
  parentRow : ℕ
  childRow : ℕ
  left : Fin 8
  right : Fin 8
  distinct : left ≠ right

def attachments : List Attachment :=
  [⟨130, 1124, 0, 1, by decide⟩,
   ⟨19, 1125, 0, 2, by decide⟩,
   ⟨103, 1126, 0, 6, by decide⟩,
   ⟨117, 1127, 1, 2, by decide⟩,
   ⟨7, 1128, 1, 7, by decide⟩,
   ⟨8, 713, 2, 5, by decide⟩,
   ⟨17, 1129, 3, 4, by decide⟩,
   ⟨72, 1130, 3, 5, by decide⟩,
   ⟨129, 1092, 3, 6, by decide⟩,
   ⟨87, 1131, 4, 5, by decide⟩,
   ⟨30, 793, 4, 7, by decide⟩,
   ⟨116, 1052, 6, 7, by decide⟩]

def attachmentAt (r : ℕ) : Option Attachment :=
  attachments.find? fun a => r == a.parentRow || r == a.childRow

def attach (i : Fin 8) : ℕ := 1120 + i.val

lemma attach_injective : Function.Injective attach := by
  intro i j h
  apply Fin.ext
  unfold attach at h
  omega

def localPair (r : ℕ) : Finset (Fin 8) :=
  match attachmentAt r with
  | none => ∅
  | some a => {a.left, a.right}

def tilePart (r : ℕ) : Finset ℕ := (localPair r).image attach
def tilePoints : Finset ℕ := (univ : Finset (Fin 8)).image attach

def baseSlice (r : ℕ) : Finset ℕ := (TLS09.R r).filter fun x => x < 1120

def basePart (r : ℕ) : Finset ℕ :=
  if r < 1124 then baseSlice r else ∅

def singletonRows : Finset ℕ := {62, 119, 134, 1061, 1107, 1132}

def singletonPart (r : ℕ) : Finset ℕ :=
  if r ∈ singletonRows then {1128} else ∅

def row (r : ℕ) : Finset ℕ := basePart r ∪ (tilePart r ∪ singletonPart r)

def parent (r : ℕ) : ℕ :=
  if r < 1124 then TLS09.par r
  else if r = 1132 then TLS09.par 1130
  else (attachmentAt r).elim 0 Attachment.parentRow

lemma mem_tilePoints {x : ℕ} (hx : x ∈ tilePoints) : 1120 ≤ x ∧ x < 1128 := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  unfold attach
  have hi := i.isLt
  omega

lemma tilePart_subset (r : ℕ) : tilePart r ⊆ tilePoints :=
  image_subset_image (subset_univ _)

lemma tilePoints_card : tilePoints.card = 8 := by
  simp [tilePoints, card_image_of_injective _ attach_injective]

lemma mem_tilePoints_iff {x : ℕ} : x ∈ tilePoints ↔ 1120 ≤ x ∧ x < 1128 := by
  refine ⟨mem_tilePoints,?_⟩
  rintro ⟨hl, hu⟩
  let i : Fin 8 := ⟨x - 1120, by omega⟩
  exact mem_image.mpr ⟨i, mem_univ _, by change 1120 + (x - 1120) = x; omega⟩

lemma mem_basePart {r x : ℕ} (hx : x ∈ basePart r) : x < 1120 := by
  by_cases hr : r < 1124
  · have hb : x ∈ baseSlice r := by simpa [basePart, hr] using hx
    exact (mem_filter.mp hb).2
  · simp [basePart, hr] at hx

lemma mem_singletonPart {r x : ℕ} (hx : x ∈ singletonPart r) : x = 1128 := by
  by_cases hr : r ∈ singletonRows
  · simpa [singletonPart, hr] using hx
  · simp [singletonPart, hr] at hx

lemma tile_projection (r : ℕ) : row r ∩ tilePoints = tilePart r := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨hr, ht⟩ := mem_inter.mp hx
    have hb := mem_tilePoints ht
    rcases mem_union.mp hr with h | h
    · exact False.elim ((Nat.not_lt_of_ge hb.1) (mem_basePart h))
    rcases mem_union.mp h with h | h
    · exact h
    · exact False.elim (hb.2.ne (mem_singletonPart h))
  · intro x hx
    exact mem_inter.mpr ⟨mem_union_right _ (mem_union_left _ hx), tilePart_subset r hx⟩

lemma tile_projection_even (r : ℕ) : Even (row r ∩ tilePoints).card := by
  rw [tile_projection, tilePart, card_image_of_injective _ attach_injective]
  unfold localPair
  split
  · simp
  · rename_i a _
    rw [card_pair a.distinct]
    decide

lemma base_mem_row_iff {r x : ℕ} (hr : r < 1124) (hx : x < 1120) :
    x ∈ row r ↔ x ∈ TLS09.R r := by
  constructor
  · intro hm
    rcases mem_union.mp hm with h | h
    · simpa [basePart, baseSlice, hr, hx] using h
    rcases mem_union.mp h with h | h
    · exact (hx.not_ge (mem_tilePoints (tilePart_subset r h)).1).elim
    · have he := mem_singletonPart h
      omega
  · intro hm
    exact mem_union_left _ (by simp [basePart, baseSlice, hr, hx, hm])

private theorem added_parent_counts :
    ∀ x : Fin 9,
      ((range 140).filter fun r => (1120 + x.val) ∈ tilePart r ∪ singletonPart r).card = 3 := by
  decide +kernel

lemma parent_counts {x : ℕ} (hx : x < 1129) :
    ((range 140).filter fun r => x ∈ row r).card = 3 := by
  by_cases hb : x < 1120
  · have eq : ((range 140).filter fun r => x ∈ row r) = TLS09.parents x := by
      ext r
      simp only [mem_filter, mem_range, TLS09.parents]
      constructor
      · rintro ⟨hr,hm⟩
        have hR := (base_mem_row_iff (by omega) hb).mp hm
        exact ⟨(TLS09.row_col (TLS09.parent_valid hr) hR).2,hr⟩
      · rintro ⟨hm,hr⟩
        have hD : x ∈ TLS09.D := mem_range.mpr (by omega : x < 1127)
        exact ⟨hr,(base_mem_row_iff (by omega) hb).mpr (TLS09.col_row hD hm).2⟩
    have ho : x ∈ TLS09.D := mem_range.mpr (by omega : x < 1127)
    rw [eq, TLS09.parent_three ho]
  · let i : Fin 9 := ⟨x - 1120, by omega⟩
    have he : 1120 + i.val = x := by
      change 1120 + (x - 1120) = x
      omega
    have eq : ((range 140).filter fun r => x ∈ row r) =
        (range 140).filter (fun r => x ∈ tilePart r ∪ singletonPart r) := by
      apply Finset.ext
      intro r
      constructor
      · intro h
        obtain ⟨hr,hm⟩ := Finset.mem_filter.mp h
        change x ∈ basePart r ∪ (tilePart r ∪ singletonPart r) at hm
        exact Finset.mem_filter.mpr
          ⟨hr,(mem_union.mp hm).resolve_left (fun hh => hb (mem_basePart hh))⟩
      · intro h
        obtain ⟨hr,hm⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨hr,mem_union_right _ hm⟩
    rw [eq, ← he, added_parent_counts]

lemma row_1124 : row 1124 = {1120, 1121} := by decide +kernel
lemma row_1125 : row 1125 = {1120, 1122} := by decide +kernel
lemma row_1126 : row 1126 = {1120, 1126} := by decide +kernel
lemma row_1127 : row 1127 = {1121, 1122} := by decide +kernel
lemma row_1128 : row 1128 = {1121, 1127} := by decide +kernel
lemma row_1129 : row 1129 = {1123, 1124} := by decide +kernel
lemma row_1130 : row 1130 = {1123, 1125} := by decide +kernel
lemma row_1131 : row 1131 = {1124, 1125} := by decide +kernel
lemma row_1132 : row 1132 = {1128} := by decide +kernel

lemma new_rows_nonempty (i : Fin 9) : (row (1124 + i.val)).Nonempty := by
  have h : ∀ j : Fin 9, (row (1124 + j.val)).Nonempty := by decide +kernel
  exact h i

lemma new_rows_injective : Function.Injective (fun i : Fin 9 => row (1124 + i.val)) := by
  decide +kernel

lemma extra_row_support {r x : ℕ} (h4 : 1124 ≤ r) (hr : r < 1133)
    (hx : x ∈ row r) :
    (r < 1132 ∧ 1120 ≤ x ∧ x < 1128) ∨ (r = 1132 ∧ x = 1128) := by
  by_cases he : r = 1132
  · right
    exact ⟨he, by simpa [he, row_1132] using hx⟩
  have hr' : r < 1132 := by omega
  have hb : basePart r = ∅ := by simp [basePart, Nat.not_lt_of_ge h4]
  have hs : r ∉ singletonRows := by
    simp only [singletonRows, mem_insert, mem_singleton]
    omega
  have ht : x ∈ tilePart r := by simpa [row, hb, singletonPart, hs] using hx
  exact Or.inl ⟨hr', mem_tilePoints (tilePart_subset r ht)⟩

end JR13
