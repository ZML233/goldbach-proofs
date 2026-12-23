import Conjectures.Bsd.ClosureExportRadcomC03ext4
import Conjectures.Bsd.ClosureExportRadcomC03ext3
import Conjectures.Bsd.ClosureExportRadcomC03ext2
import Conjectures.Bsd.ClosureExportRadcomC03ext5a
import Conjectures.Bsd.ClosureExportRadcomC03ext5b1.ARProofA
import Conjectures.Bsd.ClosureExportRadcomC03ext5b1.ARProofB
import Conjectures.Bsd.ClosureExportRadcomC03ext5b1.Canon

/-
BSD desk C03 extension 5b1 export: the Flag proof stack.  Source HeckeWeil/AR
proof files (Area..ScoreProof), ShaFiniteness/Flags/Canon/{First,Full,Moment,Cone}
and Canonical; yields FrameFlags.has and the global FlagTheory instance.
Built over verified C03ext5a / C03ext4 / C03ext3 / C03ext2 / C03V2 modules.
Carrier: source private lemma thin from C04/Horizontal/JetFinish.lean.
-/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology ENNReal

namespace Conjectures.Bsd

theorem ClosureExportRadcomC03ext5b1 {ι : Type*} [Fintype ι] {b : ι → ℝ} {z : ℝ}
    (hz : 0 < z) (hb : z ≤ ∑ i, max (b i) 0) :
    ∃ c : ι → ℝ, (∀ i, c i ≤ b i) ∧ ∑ i, max (c i) 0 = z := by
  let s := ∑ i, max (b i) 0
  have hs : 0 < s := hz.trans_le hb
  have ha := (div_pos hz hs).le
  refine ⟨fun i => min (b i) (z / s * max (b i) 0), fun i => min_le_left .., ?_⟩
  calc
    _ = ∑ i, z / s * max (b i) 0 := Finset.sum_congr rfl fun i _ => by
      rw [max_min_distrib_right, max_eq_left (mul_nonneg ha (le_max_right ..)),
        min_eq_right (mul_le_of_le_one_left (le_max_right ..) ((div_le_one hs).mpr hb))]
    _ = z := by rw [← Finset.mul_sum]; exact div_mul_cancel₀ _ hs.ne'

end Conjectures.Bsd
