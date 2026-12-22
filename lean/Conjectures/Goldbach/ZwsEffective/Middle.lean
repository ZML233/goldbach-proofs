import Conjectures.Goldbach.ZwsEffective.Recover74
import Conjectures.Goldbach.ZwsEffective.Arc147
import Conjectures.Goldbach.ZwsEffective.Arc153
import Conjectures.Goldbach.ZwsEffective.Arc159
import Conjectures.Goldbach.ZwsEffective.Arc164
import Conjectures.Goldbach.ZwsEffective.Arc168
import Conjectures.Goldbach.ZwsEffective.Arc172
import Conjectures.Goldbach.ZwsEffective.Arc176
import Conjectures.Goldbach.ZwsEffective.Initial
import Conjectures.Goldbach.ZwsAllSpectral.LoghatPositiveFinal

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- LoghatMidUnion -/
section
namespace ChenLoghat
open Second.Frames.Window.Deep Real
theorem middle71 (N : ℕ) (he : Even N) (hl : 46 ≤ log N) (hu : log N ≤ 62) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h147 : 2944 ≤ 64 * log N := by linarith only [hl]
  rcases le_total (64 * log N) 2952 with h148|h148
  · exact Case147.effective N he h147 h148
  rcases le_total (64 * log N) 2960 with h149|h149
  · exact Case148.effective N he h148 h149
  rcases le_total (64 * log N) 2976 with h150|h150
  · exact Case149.effective N he h149 h150
  rcases le_total (64 * log N) 2992 with h151|h151
  · exact Case150.effective N he h150 h151
  rcases le_total (64 * log N) 3008 with h152|h152
  · exact Case151.effective N he h151 h152
  rcases le_total (64 * log N) 3024 with h153|h153
  · exact Case152.effective N he h152 h153
  rcases le_total (64 * log N) 3040 with h154|h154
  · exact Case153.effective N he h153 h154
  rcases le_total (64 * log N) 3056 with h155|h155
  · exact Case154.effective N he h154 h155
  rcases le_total (64 * log N) 3072 with h156|h156
  · exact Case155.effective N he h155 h156
  rcases le_total (64 * log N) 3088 with h157|h157
  · exact Case156.effective N he h156 h157
  rcases le_total (64 * log N) 3104 with h158|h158
  · exact Case157.effective N he h157 h158
  rcases le_total (64 * log N) 3120 with h159|h159
  · exact Case158.effective N he h158 h159
  rcases le_total (64 * log N) 3136 with h160|h160
  · exact Case159.effective N he h159 h160
  rcases le_total (64 * log N) 3152 with h161|h161
  · exact Case160.effective N he h160 h161
  rcases le_total (64 * log N) 3168 with h162|h162
  · exact Case161.effective N he h161 h162
  rcases le_total (64 * log N) 3200 with h163|h163
  · exact Case162.effective N he h162 h163
  rcases le_total (64 * log N) 3232 with h164|h164
  · exact Case163.effective N he h163 h164
  rcases le_total (64 * log N) 3264 with h165|h165
  · exact Case164.effective N he h164 h165
  rcases le_total (64 * log N) 3296 with h166|h166
  · exact Case165.effective N he h165 h166
  rcases le_total (64 * log N) 3328 with h167|h167
  · exact Case166.effective N he h166 h167
  rcases le_total (64 * log N) 3392 with h168|h168
  · exact Case167.effective N he h167 h168
  rcases le_total (64 * log N) 3456 with h169|h169
  · exact Case168.effective N he h168 h169
  rcases le_total (64 * log N) 3520 with h170|h170
  · exact Case169.effective N he h169 h170
  rcases le_total (64 * log N) 3584 with h171|h171
  · exact Case170.effective N he h170 h171
  rcases le_total (64 * log N) 3648 with h172|h172
  · exact Case171.effective N he h171 h172
  rcases le_total (64 * log N) 3712 with h173|h173
  · exact Case172.effective N he h172 h173
  rcases le_total (64 * log N) 3776 with h174|h174
  · exact Case173.effective N he h173 h174
  rcases le_total (64 * log N) 3840 with h175|h175
  · exact Case174.effective N he h174 h175
  rcases le_total (64 * log N) 3904 with h176|h176
  · exact Case175.effective N he h175 h176
  exact Case176.effective N he h176 (by linarith only [hu])
theorem middle74 (N : ℕ) (he : Even N) (hl : 46 ≤ log N) (hu : log N ≤ 62) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hp : 0 < log N := by linarith only [hl]
  refine lt_of_le_of_lt ?_ (middle71 N he hl hu)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
end ChenLoghat
end

/- LoghatMidFinal -/
section
namespace ChenLoghat
open Real ChenMiddle
theorem middle_effective (N : ℕ) (hN : 100000 < N) (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (count N:ℝ) := by
  rcases le_total (log N) 21 with h21|h21
  · exact ChenQuant.effective_of_log hN h21 he
  rcases le_total (log N) 46 with h46|h46
  · exact side21 N he h21 h46
  rcases le_total (log N) 62 with h62|h62
  · exact middle74 N he h46 h62
  exact side62 N he h62
end ChenLoghat
end
