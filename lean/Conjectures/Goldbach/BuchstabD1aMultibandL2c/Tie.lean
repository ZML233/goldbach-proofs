import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Partition6
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.IntegerBound
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Contract
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenPricePoly

section
namespace L2cNat

def totals : Totals :=
  ⟨139126328705815835232000000000000000000000000000,
   186284517330124725723000000000000000000000000000,
   68689689753156887890000000000000000000000000000,
   108389552797298516555000000000000000000000000000,
   60306560813206747336880587046290000000000000000,
   80524518138825755047033280930709961100000000000,
   28712549667800452069447035873106489600000000000,
   32671711245175619075967939973600000000000000000,
   105437013096772372879971300331831858300000000000,
   30776053540180963877215282804074221600000000000,
   26329837508583512986652531432271412337103650204,
   36778731023442231786499678848424626211704734783,
   17422326859889153566118483712627997542599373472,
   60168781365798257698793684099428248495492373251⟩

theorem certificate : Book totals :=
  ⟨cellA, cellB, cellC, cellD, cellAA, cellAB, cellAC, cellAD, cellBB, cellBC, cellAAA, cellAAB, cellAAC, cellABB, by decide +kernel⟩

end L2cNat
end

section
noncomputable section
namespace L2cAlt
open L2cCurve WangSieve.Certificate Filter

theorem estimates_of_delay {A : ℝ} {tm tp : ℝ → ℝ} (h : DelayData A tm tp)
    (hA : 0 < A) (hp : ∀ s, 1 < s → s ≤ 3 → s*(1+tp s) = A) :
    L2cNat.Estimates A tm tp := by
  refine ⟨slopes_of_delay h hp,hA,log_mid,ChenMass.Price.log_ratio_upper,?_,?_⟩
  · intro k hk hu
    change 4/(A*(7/100)) * (1+upperTail A tp ((k:ℝ)/100000/(7/100))) ≤ _
    rw [show (k:ℝ)/100000/(7/100) = k/7000 by ring]
    exact upper_price_grid h hA hk hu
  intro k hk hu
  change _ ≤ 4/(A*(7/100)) * (1-tm ((k:ℝ)/100000/(7/100)))
  rw [show (k:ℝ)/100000/(7/100) = k/7000 by ring]
  exact rate_lower h hA hk hu

theorem priced : Target := by
  intro Q A tm tp h hA hp inp ε he
  rw [show (-11.4999:ℝ) = -(↑(114999:ℕ):ℝ)/10000 by norm_num]
  exact L2cNat.certificate.bound inp (estimates_of_delay h hA hp) L2cNat.certificate.passed he

theorem priced_strong {Q : ℕ → Box → ℝ} {A : ℝ} {tm tp : ℝ → ℝ}
    (h : DelayData A tm tp) (hA : 0 < A) (hp : ∀ s, 1 < s → s ≤ 3 → s*(1+tp s) = A)
    (inp : CellInput Q A tm tp) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → -11.4994 - ε ≤ signedRows (Q N) := by
  rw [show (-11.4994:ℝ) = -(↑(114994:ℕ):ℝ)/10000 by norm_num]
  exact L2cNat.certificate.bound inp (estimates_of_delay h hA hp) (r:=114994)
    (by decide +kernel) he

end L2cAlt
end
end
