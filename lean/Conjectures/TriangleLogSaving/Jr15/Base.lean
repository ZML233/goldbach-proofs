import Conjectures.TriangleLogSaving.Jr15.BasePoints

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset

lemma row_info {r : ℕ} (hr : r ∈ I) : rowOK r := row_cert (mem_range.mp hr)
lemma point_info {x : ℕ} (hx : x ∈ D) : pointOK x := point_cert (mem_range.mp hx)

lemma row_mem {r x : ℕ} : x ∈ R r ↔ x ∈ rows r := List.mem_toFinset
lemma col_mem {r x : ℕ} : r ∈ C x ↔ r ∈ cols x := List.mem_toFinset

lemma row_col {x r : ℕ} (hr : r ∈ I) (h : x ∈ R r) : x ∈ D ∧ r ∈ C x :=
  ⟨mem_range.mpr ((row_info hr).1 _ (row_mem.mp h)).1,
    (cbit x r).mp ((row_info hr).1 _ (row_mem.mp h)).2.1⟩

lemma col_row {x r : ℕ} (hx : x ∈ D) (h : r ∈ C x) : r ∈ I ∧ x ∈ R r :=
  ⟨mem_range.mpr ((point_info hx).1 _ (col_mem.mp h)).1,
    (bit r x).mp ((point_info hx).1 _ (col_mem.mp h)).2⟩

lemma row_entry {x r : ℕ} (hr : r ∈ I) (h : x ∈ R r) : entry x r :=
  ((row_info hr).1 _ (row_mem.mp h)).2.2

lemma row_point {r : ℕ} (hr : r ∈ I) : ∃ x ∈ R r, r < 2956 → x < 2952 := by
  obtain ⟨x,hx,h⟩ := (row_info hr).2.1
  exact ⟨x,row_mem.mpr hx,h⟩

lemma col_subset {x : ℕ} (hx : x ∈ D) : C x ⊆ I := fun _ h => (col_row hx h).1
lemma row_subset {r : ℕ} (hr : r ∈ I) : R r ⊆ D := fun _ h => (row_col hr h).1
lemma par_lt {r : ℕ} (hr : r ∈ I) : par r < 287 := (row_info hr).2.2.1.1

lemma up_valid {r : ℕ} (hr : r ∈ I) : up r ∈ I := mem_range.mpr (row_info hr).2.2.1.2.1
lemma up_up {r : ℕ} (hr : r ∈ I) : up (up r) = par r := (row_info hr).2.2.1.2.2.1
lemma par_up {r : ℕ} (hr : r ∈ I) : par (up r) = par r := (row_info hr).2.2.1.2.2.2.1
lemma up_lt {r : ℕ} (hr : r ∈ I) (h : 287 ≤ r) : up r < r := (row_info hr).2.2.1.2.2.2.2 h

lemma up_sup {r : ℕ} (hr : r ∈ I) : R r ⊆ R (up r) := by
  intro x hx
  have h := (row_info hr).2.2.2.1.1
  rw [← bit] at hx ⊢
  rw [← h,Nat.testBit_and,Bool.and_eq_true] at hx
  exact hx.2

lemma up_ssub {r : ℕ} (hr : r ∈ I) (h : 287 ≤ r) : R r ⊂ R (up r) := by
  refine (up_sup hr).ssubset_of_ne ?_
  intro he
  refine (row_info hr).2.2.2.1.2 h (Nat.eq_of_testBit_eq fun x => ?_)
  rw [Bool.eq_iff_iff,bit,bit,he]

lemma up_in {x r : ℕ} (hx : x ∈ D) (hr : r ∈ C x) : up r ∈ C x := by
  obtain ⟨h1,h2⟩ := col_row hx hr
  exact (row_col (up_valid h1) (up_sup h1 h2)).2

lemma par_in {x r : ℕ} (hx : x ∈ D) (hr : r ∈ C x) : par r ∈ parents x := by
  refine mem_filter.mpr ⟨?_,par_lt (col_subset hx hr)⟩
  rw [← up_up (col_subset hx hr)]
  exact up_in hx (up_in hx hr)

lemma parent_sup {r : ℕ} (hr : r ∈ I) : R r ⊆ R (par r) := by
  rw [← up_up hr]
  exact (up_sup hr).trans (up_sup (up_valid hr))

lemma parent_three {x : ℕ} (hx : x ∈ D) : (parents x).card = 3 :=
  (point_info hx).2.1

lemma nested_col {x r t : ℕ} (hx : x ∈ D) (hr : r ∈ C x) (ht : t ∈ C x)
    (he : par r = par t) : r = t ∨ up r = t ∨ par r = t ∨ up t = r ∨ par t = r :=
  (point_info hx).2.2.1 _ (col_mem.mp hr) _ (col_mem.mp ht) he

lemma nested_rows {x r t : ℕ} (hx : x ∈ D) (hr : r ∈ C x) (ht : t ∈ C x)
    (he : par r = par t) : R r ⊆ R t ∨ R t ⊆ R r := by
  have h1 := col_subset hx hr
  have h2 := col_subset hx ht
  rcases nested_col hx hr ht he with h|h|h|h|h
  · exact .inl (h ▸ Subset.rfl)
  · exact .inl (h ▸ up_sup h1)
  · exact .inl (h ▸ parent_sup h1)
  · exact .inr (h ▸ up_sup h2)
  · exact .inr (h ▸ parent_sup h2)

lemma color_rule {x p q : ℕ} (hx : x ∈ D) (hp : p ∈ parents x)
    (hq : q ∈ parents x) (hne : p ≠ q) :
    shade p ≠ shade q ∧ (shade p + 3) % 7 ≠ shade q := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  obtain ⟨h3,h4⟩ := mem_filter.mp hq
  exact (point_info hx).2.2.2 p (col_mem.mp h1) h2 q (col_mem.mp h3) h4 hne

lemma paired_low : ∀ (lo : ℕ) (l : List ℕ), paired lo l = true → ∀ x ∈ l, lo ≤ x
  | _, [] => by simp
  | _, [_] => by simp [paired]
  | lo, a :: b :: t => by
    intro h x hx
    simp only [paired,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at h
    obtain ⟨⟨⟨h1,h2⟩,-⟩,h4⟩ := h
    rcases List.mem_cons.mp hx with rfl|hx
    · exact h1
    rcases List.mem_cons.mp hx with rfl|hx
    · omega
    · have := paired_low (b+1) t h4 x hx
      omega

lemma paired_nodup : ∀ (lo : ℕ) (l : List ℕ), paired lo l = true → l.Nodup
  | _, [] => by simp
  | _, [_] => by simp
  | lo, a :: b :: t => by
    intro h
    simp only [paired,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at h
    obtain ⟨⟨⟨-,h2⟩,-⟩,h4⟩ := h
    have hl := paired_low (b+1) t h4
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,paired_nodup (b+1) t h4⟩⟩
    · intro hm
      rcases List.mem_cons.mp hm with hm|hm
      · omega
      · have := hl a hm
        omega
    · intro hm
      have := hl b hm
      omega

lemma paired_even (j : ℕ) : ∀ (lo : ℕ) (l : List ℕ), paired lo l = true →
    Even (l.filter (fun x => x / 6 = j)).length
  | _, [] => by simp
  | _, [_] => by simp [paired]
  | lo, a :: b :: t => by
    intro h
    simp only [paired,Bool.and_eq_true,Nat.beq_eq] at h
    have ih := paired_even j (b+1) t h.2
    by_cases hj : b / 6 = j
    · simpa [List.filter_cons,h.1.2,hj,add_assoc,Nat.even_add] using ih
    · simpa [List.filter_cons,h.1.2,hj] using ih

lemma rows_nodup {r : ℕ} (hr : r ∈ I) : (rows r).Nodup :=
  paired_nodup 0 _ (row_info hr).2.2.2.2

lemma block_even {r : ℕ} (hr : r ∈ I) (j : ℕ) :
    Even ((R r).filter (fun x => x / 6 = j)).card := by
  have h := paired_even j 0 _ (row_info hr).2.2.2.2
  have e : (R r).filter (fun x => x / 6 = j) =
      ((rows r).filter (fun x => x / 6 = j)).toFinset := by
    ext x
    simp [R]
  rw [e,List.toFinset_card_of_nodup ((rows_nodup hr).filter _)]
  exact h

end TLS09.J15
