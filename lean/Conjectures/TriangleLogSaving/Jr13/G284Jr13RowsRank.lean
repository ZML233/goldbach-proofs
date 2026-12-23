import Conjectures.TriangleLogSaving.Jr13.G277Jr13Rows
import Conjectures.TriangleLogSaving.Je09.Rank

namespace JR13
open Finset

theorem local_rank (d : ℕ → ℝ)
    (h : ∀ r : ℕ, 4 ≤ r → r < 1133 → (∑ x ∈ row r, d x) = 0) :
    ∀ x : ℕ, x < 1129 → d x = 0 := by
  have h01 : d 1120 + d 1121 = 0 := by
    simpa [row_1124, sum_pair (by decide : (1120 : ℕ) ≠ 1121)] using
      h 1124 (by decide) (by decide)
  have h02 : d 1120 + d 1122 = 0 := by
    simpa [row_1125, sum_pair (by decide : (1120 : ℕ) ≠ 1122)] using
      h 1125 (by decide) (by decide)
  have h06 : d 1120 + d 1126 = 0 := by
    simpa [row_1126, sum_pair (by decide : (1120 : ℕ) ≠ 1126)] using
      h 1126 (by decide) (by decide)
  have h12 : d 1121 + d 1122 = 0 := by
    simpa [row_1127, sum_pair (by decide : (1121 : ℕ) ≠ 1122)] using
      h 1127 (by decide) (by decide)
  have h17 : d 1121 + d 1127 = 0 := by
    simpa [row_1128, sum_pair (by decide : (1121 : ℕ) ≠ 1127)] using
      h 1128 (by decide) (by decide)
  have h34 : d 1123 + d 1124 = 0 := by
    simpa [row_1129, sum_pair (by decide : (1123 : ℕ) ≠ 1124)] using
      h 1129 (by decide) (by decide)
  have h35 : d 1123 + d 1125 = 0 := by
    simpa [row_1130, sum_pair (by decide : (1123 : ℕ) ≠ 1125)] using
      h 1130 (by decide) (by decide)
  have h45 : d 1124 + d 1125 = 0 := by
    simpa [row_1131, sum_pair (by decide : (1124 : ℕ) ≠ 1125)] using
      h 1131 (by decide) (by decide)
  have hs : d 1128 = 0 := by
    simpa [row_1132] using h 1132 (by decide) (by decide)
  have extra (x : ℕ) (hx : 1120 ≤ x) (hy : x < 1129) : d x = 0 := by
    interval_cases x <;> linarith
  have oldSum (r : ℕ) (hr : r < 1124) (h4 : 4 ≤ r) :
      (∑ x ∈ baseSlice r, d x) = 0 := by
    have hsub : baseSlice r ⊆ row r := by
      intro x hx
      exact mem_union_left _ (by simpa [basePart, hr] using hx)
    refine (sum_subset hsub (fun x hx hnx => ?_)).trans (h r h4 (by omega))
    rcases mem_union.mp hx with hx | hx
    · exact (hnx (by simpa [basePart, hr] using hx)).elim
    rcases mem_union.mp hx with hx | hx
    · have hh := mem_tilePoints (tilePart_subset r hx)
      exact extra x hh.1 (by omega)
    · rw [mem_singletonPart hx]
      exact hs
  let dBase : ℕ → ℝ := fun x => if x < 1120 then d x else 0
  have oldZero := TLS09.local_rank dBase (by
    intro r hr h4
    change (∑ x ∈ TLS09.R r, if x < 1120 then d x else 0) = 0
    rw [← sum_filter]
    change (∑ x ∈ baseSlice r, d x) = 0
    by_cases hp : r < 1124
    · exact oldSum r hp h4
    · apply sum_eq_zero
      intro x hx
      obtain ⟨hxrow, hxlt⟩ := mem_filter.mp hx
      have he := ((TLS09.row_info hr).1 x hxrow).2.2
      exact (hxlt.not_ge (he.1 (by omega))).elim)
  intro x hx
  by_cases hb : x < 1120
  · have hmem : x ∈ TLS09.D := mem_range.mpr (by omega : x < 1127)
    simpa [dBase, hb] using oldZero x hmem
  · exact extra x (Nat.le_of_not_gt hb) hx

end JR13
