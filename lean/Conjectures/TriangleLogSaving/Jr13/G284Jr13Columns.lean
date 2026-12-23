import Conjectures.TriangleLogSaving.Jr13.G277Jr13Chain

namespace JR13
open Finset

lemma legacy_col_bound {x r : ℕ} (hx : x < 1120) (hr : r ∈ TLS09.C x) :
    r < 1124 := by
  have hD : x ∈ TLS09.D := mem_range.mpr (by omega : x < 1127)
  obtain ⟨hI,hm⟩ := TLS09.col_row hD hr
  have h := ((TLS09.row_info hI).1 x hm).2.2
  by_contra! he
  exact hx.not_ge (h.1 he)

lemma legacy_col {x : ℕ} (hx : x < 1120) : localReaders x = TLS09.C x := by
  have hD : x ∈ TLS09.D := mem_range.mpr (by omega : x < 1127)
  ext r
  simp only [localReaders,mem_filter,mem_range]
  constructor
  · rintro ⟨hr,hm⟩
    by_cases hb : r < 1124
    · have hI : r ∈ TLS09.I := mem_range.mpr (by omega : r < 1131)
      exact (TLS09.row_col hI ((base_mem_row_iff hb hx).mp hm)).2
    · rcases extra_row_support (by omega) hr hm with ⟨_,h,_⟩ | ⟨_,h⟩ <;> omega
  · intro hr
    have hb := legacy_col_bound hx hr
    exact ⟨by omega,(base_mem_row_iff hb hx).mpr (TLS09.col_row hD hr).2⟩

def extraReaders : Finset ℕ :=
  (attachments.flatMap fun a => [a.parentRow,a.childRow]).toFinset ∪ singletonRows

private lemma extra_bound : ∀ r ∈ extraReaders, r < 1133 := by
  decide +kernel

lemma extra_readers_eq {x : ℕ} (hx : 1120 ≤ x) :
    localReaders x = extraReaders.filter (fun r => x ∈ row r) := by
  symm
  apply Finset.ext
  intro r
  constructor
  · intro h
    obtain ⟨hr,hm⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (extra_bound r hr),hm⟩
  · intro h
    obtain ⟨_,hm⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨?_,hm⟩
    rcases mem_union.mp hm with hb | rest
    · exact (hx.not_gt (mem_basePart hb)).elim
    rcases mem_union.mp rest with ht | hs
    · apply mem_union_left
      apply List.mem_toFinset.mpr
      cases he : attachmentAt r with
      | none => simp [tilePart,localPair,he] at ht
      | some a =>
        unfold attachmentAt at he
        refine List.mem_flatMap.mpr ⟨a,List.mem_of_find?_eq_some he,?_⟩
        have hp := List.find?_some he
        simpa only [List.mem_cons,List.not_mem_nil,or_false,Bool.or_eq_true,beq_iff_eq] using hp
    · apply mem_union_right
      by_contra hn
      simp [singletonPart,hn] at hs

end JR13
