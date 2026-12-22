import Conjectures.Goldbach.ZwsAllSpectral.Finite01
import Conjectures.Goldbach.ZwsAllSpectral.PartD08
import Conjectures.Goldbach.ZwsAllSpectral.PartD03
import Conjectures.Goldbach.ZwsAllSpectral.PartD07
import Conjectures.Goldbach.ZwsAllSpectral.High102P23

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- LoghatPositiveFinal -/
section
namespace ChenLoghat
open Real ChenMiddle
theorem side21Light (N : ℕ) (he : Even N) (hl : 21 ≤ log N) (hu : log N ≤ 46) :
    (N:ℝ)/(13800 * log N ^ 2) < (count N:ℝ) := by
  rcases le_total (log N) 22 with h22|h22
  · exact of74 (by linarith only [hl]) (effective22 N he hl h22)
  rcases le_total (log N) 23 with h23|h23
  · exact of74 (by linarith only [hl]) (effective23 N he h22 h23)
  rcases le_total (log N) 24 with h24|h24
  · exact of74 (by linarith only [hl]) (effective24 N he h23 h24)
  rcases le_total (log N) 25 with h25|h25
  · exact of74 (by linarith only [hl]) (effective25 N he h24 h25)
  rcases le_total (log N) 26 with h26|h26
  · exact of74 (by linarith only [hl]) (effective26 N he h25 h26)
  rcases le_total (log N) 27 with h27|h27
  · exact of74 (by linarith only [hl]) (effective27 N he h26 h27)
  rcases le_total (log N) 28 with h28|h28
  · exact of74 (by linarith only [hl]) (effective28 N he h27 h28)
  rcases le_total (log N) 29 with h29|h29
  · exact effectiveLight29 N he h28 h29
  rcases le_total (log N) 30 with h30|h30
  · exact effectiveLight30 N he h29 h30
  rcases le_total (log N) 31 with h31|h31
  · exact effectiveLight31 N he h30 h31
  rcases le_total (log N) 32 with h32|h32
  · exact effectiveLight32 N he h31 h32
  rcases le_total (log N) 33 with h33|h33
  · exact effectiveLight33 N he h32 h33
  rcases le_total (log N) 34 with h34|h34
  · exact effectiveLight34 N he h33 h34
  rcases le_total (log N) 35 with h35|h35
  · exact effectiveLight35 N he h34 h35
  exact of74 (by linarith only [hl]) (effective46top N he (by linarith only [h35]) hu)
theorem side62 (N : ℕ) (he : Even N) (hl : 62 ≤ log N) :
    (N:ℝ)/(74 * log N ^ 2) < (count N:ℝ) := by
  rcases le_total (log N) 102 with hu|hu
  · exact deep102 N he hl hu
  exact SignedReflection.Reciprocal.S09.RiseCell.effective_102 N he hu
theorem above21 (N : ℕ) (he : Even N) (hl : 21 < log N) : 0 < count N := by
  have h : (0:ℝ) < count N := by
    rcases le_total (log N) 46 with h46|h46
    · exact lt_of_le_of_lt (by positivity) (side21Light N he hl.le h46)
    rcases le_total (log N) 56 with h56|h56
    · exact lt_of_le_of_lt (by positivity) (weak56top N he h46 h56)
    rcases le_total (log N) 62 with h62|h62
    · exact lt_of_le_of_lt (by positivity) (deep62 N he h56 h62)
    exact lt_of_le_of_lt (by positivity) (side62 N he h62)
  exact_mod_cast h
theorem middle_all : AllSpectral := ChenEarly.all_iff_above.mpr above21
theorem middle_positive : Positive := ChenEarly.positive_iff_above.mpr above21
end ChenLoghat
end
