import Conjectures.Goldbach.RoughOddPositiveTailCap.Propagation
import Conjectures.Goldbach.RoughOddPositiveTailCap.Chambers
import Conjectures.Goldbach.RoughOddPositiveTailCap.Weighted
import Conjectures.Goldbach.RoughOddPositiveTailCap.Gamma1
import Conjectures.Goldbach.RoughOddPositiveTailCap.Gamma2
import Conjectures.Goldbach.RoughOddPositiveTailCap.Gamma3
import Conjectures.Goldbach.RoughOddPositiveTailCap.Sine1
import Conjectures.Goldbach.RoughOddPositiveTailCap.Sine2
import Conjectures.Goldbach.RoughOddPositiveTailCap.Sine3
import Conjectures.Goldbach.RoughOddPositiveTailCap.Sine4
import Conjectures.Goldbach.RoughOddPositiveTailCap.Sine5
import Conjectures.Goldbach.RoughOddPositiveTailCap.Sine6

/-! # Assembly of all scalar bounds -/

section OGCompletePart

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace OTail.OC

theorem certP8 (law : LocalLaw) (ends : EndLaw) :
    Cert false 8 (num 199270398163911496366433151886266399104274273) := by
  have h0 := start_ok (q:=false) (k:=8) (a:=OGP0.src) (xs:=OGP0.x8)
    (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := segment_ok law OGP0.step8 h0
  have h2 := segment_ok law OGP1.step8 h1
  have h3 := segment_ok law OGP2.step8 h2
  exact finish_ok ends (a:=OGP2.dst) (xs:=OGP2.y8) (by decide) (by decide +kernel)
    (by intro _; decide +kernel) (by decide +kernel) h3

theorem certH8 (law : LocalLaw) (ends : EndLaw) :
    Cert true 8 (num 79499192415347935025493550367375777731800326245829) := by
  have h0 := start_ok (q:=true) (k:=8) (a:=OGH0.src) (xs:=OGH0.x8)
    (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := segment_ok law OGH0.step8 h0
  have h2 := segment_ok law OGH1.step8 h1
  have h3 := segment_ok law OGH2.step8 h2
  have h4 := segment_ok law OGH3.step8 h3
  have h5 := segment_ok law OGH4.step8 h4
  have h6 := segment_ok law OGH5.step8 h5
  exact finish_ok ends (a:=OGH5.dst) (xs:=OGH5.y8) (by decide) (by decide +kernel)
    (by intro h; contradiction) (by decide +kernel) h6

theorem head8 (law : LocalLaw) (ends : EndLaw) :
    (∫ y, absolute 8 y) ≤ (180463023:ℝ)/10^10 := by
  refine (chamber weighted 8 (by decide) (by decide +kernel) _ _
    (certP8 law ends) (certH8 law ends)).trans ?_
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (div_le_iff₀ (by positivity : (0:ℝ) < 480*π)).mpr ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (show (3.14159:ℝ) ≤ π by linarith [Real.pi_gt_d6])
      (by norm_num : (0:ℝ) ≤ 480)) (sq_nonneg _))
  norm_num [num,scale]

theorem certP10 (law : LocalLaw) (ends : EndLaw) :
    Cert false 10 (num 19598501353381756116357748328832439715861348) := by
  have h0 := start_ok (q:=false) (k:=10) (a:=OGP0.src) (xs:=OGP0.x10)
    (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := segment_ok law OGP0.step10 h0
  have h2 := segment_ok law OGP1.step10 h1
  have h3 := segment_ok law OGP2.step10 h2
  exact finish_ok ends (a:=OGP2.dst) (xs:=OGP2.y10) (by decide) (by decide +kernel)
    (by intro _; decide +kernel) (by decide +kernel) h3

theorem certH10 (law : LocalLaw) (ends : EndLaw) :
    Cert true 10 (num 77509445318936265240472746965252737611143457236699) := by
  have h0 := start_ok (q:=true) (k:=10) (a:=OGH0.src) (xs:=OGH0.x10)
    (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := segment_ok law OGH0.step10 h0
  have h2 := segment_ok law OGH1.step10 h1
  have h3 := segment_ok law OGH2.step10 h2
  have h4 := segment_ok law OGH3.step10 h3
  have h5 := segment_ok law OGH4.step10 h4
  have h6 := segment_ok law OGH5.step10 h5
  exact finish_ok ends (a:=OGH5.dst) (xs:=OGH5.y10) (by decide) (by decide +kernel)
    (by intro h; contradiction) (by decide +kernel) h6

theorem head10 (law : LocalLaw) (ends : EndLaw) :
    (∫ y, absolute 10 y) ≤ (55882294:ℝ)/10^10 := by
  refine (chamber weighted 10 (by decide) (by decide +kernel) _ _
    (certP10 law ends) (certH10 law ends)).trans ?_
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (div_le_iff₀ (by positivity : (0:ℝ) < 480*π)).mpr ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (show (3.14159:ℝ) ≤ π by linarith [Real.pi_gt_d6])
      (by norm_num : (0:ℝ) ≤ 480)) (sq_nonneg _))
  norm_num [num,scale]

theorem certP12 (law : LocalLaw) (ends : EndLaw) :
    Cert false 12 (num 2097156804269674964394202260056607103796174) := by
  have h0 := start_ok (q:=false) (k:=12) (a:=OGP0.src) (xs:=OGP0.x12)
    (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := segment_ok law OGP0.step12 h0
  have h2 := segment_ok law OGP1.step12 h1
  have h3 := segment_ok law OGP2.step12 h2
  exact finish_ok ends (a:=OGP2.dst) (xs:=OGP2.y12) (by decide) (by decide +kernel)
    (by intro _; decide +kernel) (by decide +kernel) h3

theorem certH12 (law : LocalLaw) (ends : EndLaw) :
    Cert true 12 (num 72906522920035142170614092522721057974049044882983) := by
  have h0 := start_ok (q:=true) (k:=12) (a:=OGH0.src) (xs:=OGH0.x12)
    (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := segment_ok law OGH0.step12 h0
  have h2 := segment_ok law OGH1.step12 h1
  have h3 := segment_ok law OGH2.step12 h2
  have h4 := segment_ok law OGH3.step12 h3
  have h5 := segment_ok law OGH4.step12 h4
  have h6 := segment_ok law OGH5.step12 h5
  exact finish_ok ends (a:=OGH5.dst) (xs:=OGH5.y12) (by decide) (by decide +kernel)
    (by intro h; contradiction) (by decide +kernel) h6

theorem head12 (law : LocalLaw) (ends : EndLaw) :
    (∫ y, absolute 12 y) ≤ (17728996:ℝ)/10^10 := by
  refine (chamber weighted 12 (by decide) (by decide +kernel) _ _
    (certP12 law ends) (certH12 law ends)).trans ?_
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (div_le_iff₀ (by positivity : (0:ℝ) < 480*π)).mpr ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (show (3.14159:ℝ) ≤ π by linarith [Real.pi_gt_d6])
      (by norm_num : (0:ℝ) ≤ 480)) (sq_nonneg _))
  norm_num [num,scale]

theorem certP14 (law : LocalLaw) (ends : EndLaw) :
    Cert false 14 (num 233469933528984652890237618913330644277702) := by
  have h0 := start_ok (q:=false) (k:=14) (a:=OGP0.src) (xs:=OGP0.x14)
    (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := segment_ok law OGP0.step14 h0
  have h2 := segment_ok law OGP1.step14 h1
  have h3 := segment_ok law OGP2.step14 h2
  exact finish_ok ends (a:=OGP2.dst) (xs:=OGP2.y14) (by decide) (by decide +kernel)
    (by intro _; decide +kernel) (by decide +kernel) h3

theorem certH14 (law : LocalLaw) (ends : EndLaw) :
    Cert true 14 (num 68772363178471525286721615072808323950959852347751) := by
  have h0 := start_ok (q:=true) (k:=14) (a:=OGH0.src) (xs:=OGH0.x14)
    (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := segment_ok law OGH0.step14 h0
  have h2 := segment_ok law OGH1.step14 h1
  have h3 := segment_ok law OGH2.step14 h2
  have h4 := segment_ok law OGH3.step14 h3
  have h5 := segment_ok law OGH4.step14 h4
  have h6 := segment_ok law OGH5.step14 h5
  exact finish_ok ends (a:=OGH5.dst) (xs:=OGH5.y14) (by decide) (by decide +kernel)
    (by intro h; contradiction) (by decide +kernel) h6

theorem head14 (law : LocalLaw) (ends : EndLaw) :
    (∫ y, absolute 14 y) ≤ (5745237:ℝ)/10^10 := by
  refine (chamber weighted 14 (by decide) (by decide +kernel) _ _
    (certP14 law ends) (certH14 law ends)).trans ?_
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (div_le_iff₀ (by positivity : (0:ℝ) < 480*π)).mpr ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (show (3.14159:ℝ) ≤ π by linarith [Real.pi_gt_d6])
      (by norm_num : (0:ℝ) ≤ 480)) (sq_nonneg _))
  norm_num [num,scale]

theorem certP16 (law : LocalLaw) (ends : EndLaw) :
    Cert false 16 (num 26512234775488529861179999629289258593217) := by
  have h0 := start_ok (q:=false) (k:=16) (a:=OGP0.src) (xs:=OGP0.x16)
    (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := segment_ok law OGP0.step16 h0
  have h2 := segment_ok law OGP1.step16 h1
  have h3 := segment_ok law OGP2.step16 h2
  exact finish_ok ends (a:=OGP2.dst) (xs:=OGP2.y16) (by decide) (by decide +kernel)
    (by intro _; decide +kernel) (by decide +kernel) h3

theorem certH16 (law : LocalLaw) (ends : EndLaw) :
    Cert true 16 (num 66404044456723486482867559591288085966588789301744) := by
  have h0 := start_ok (q:=true) (k:=16) (a:=OGH0.src) (xs:=OGH0.x16)
    (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := segment_ok law OGH0.step16 h0
  have h2 := segment_ok law OGH1.step16 h1
  have h3 := segment_ok law OGH2.step16 h2
  have h4 := segment_ok law OGH3.step16 h3
  have h5 := segment_ok law OGH4.step16 h4
  have h6 := segment_ok law OGH5.step16 h5
  exact finish_ok ends (a:=OGH5.dst) (xs:=OGH5.y16) (by decide) (by decide +kernel)
    (by intro h; contradiction) (by decide +kernel) h6

theorem head16 (law : LocalLaw) (ends : EndLaw) :
    (∫ y, absolute 16 y) ≤ (1902418:ℝ)/10^10 := by
  refine (chamber weighted 16 (by decide) (by decide +kernel) _ _
    (certP16 law ends) (certH16 law ends)).trans ?_
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (div_le_iff₀ (by positivity : (0:ℝ) < 480*π)).mpr ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (show (3.14159:ℝ) ≤ π by linarith [Real.pi_gt_d6])
      (by norm_num : (0:ℝ) ≤ 480)) (sq_nonneg _))
  norm_num [num,scale]

theorem certP18 (law : LocalLaw) (ends : EndLaw) :
    Cert false 18 (num 3041839460675626953036315106285783253524) := by
  have h0 := start_ok (q:=false) (k:=18) (a:=OGP0.src) (xs:=OGP0.x18)
    (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := segment_ok law OGP0.step18 h0
  have h2 := segment_ok law OGP1.step18 h1
  have h3 := segment_ok law OGP2.step18 h2
  exact finish_ok ends (a:=OGP2.dst) (xs:=OGP2.y18) (by decide) (by decide +kernel)
    (by intro _; decide +kernel) (by decide +kernel) h3

theorem certH18 (law : LocalLaw) (ends : EndLaw) :
    Cert true 18 (num 70189135352415238493306832082375144475238710181720) := by
  have h0 := start_ok (q:=true) (k:=18) (a:=OGH0.src) (xs:=OGH0.x18)
    (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := segment_ok law OGH0.step18 h0
  have h2 := segment_ok law OGH1.step18 h1
  have h3 := segment_ok law OGH2.step18 h2
  have h4 := segment_ok law OGH3.step18 h3
  have h5 := segment_ok law OGH4.step18 h4
  have h6 := segment_ok law OGH5.step18 h5
  exact finish_ok ends (a:=OGH5.dst) (xs:=OGH5.y18) (by decide) (by decide +kernel)
    (by intro h; contradiction) (by decide +kernel) h6

theorem head18 (law : LocalLaw) (ends : EndLaw) :
    (∫ y, absolute 18 y) ≤ (662505:ℝ)/10^10 := by
  refine (chamber weighted 18 (by decide) (by decide +kernel) _ _
    (certP18 law ends) (certH18 law ends)).trans ?_
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (div_le_iff₀ (by positivity : (0:ℝ) < 480*π)).mpr ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (show (3.14159:ℝ) ≤ π by linarith [Real.pi_gt_d6])
      (by norm_num : (0:ℝ) ≤ 480)) (sq_nonneg _))
  norm_num [num,scale]

theorem certP20 (law : LocalLaw) (ends : EndLaw) :
    Cert false 20 (num 350891566974098193785918387429303676587) := by
  have h0 := start_ok (q:=false) (k:=20) (a:=OGP0.src) (xs:=OGP0.x20)
    (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := segment_ok law OGP0.step20 h0
  have h2 := segment_ok law OGP1.step20 h1
  have h3 := segment_ok law OGP2.step20 h2
  exact finish_ok ends (a:=OGP2.dst) (xs:=OGP2.y20) (by decide) (by decide +kernel)
    (by intro _; decide +kernel) (by decide +kernel) h3

theorem certH20 (law : LocalLaw) (ends : EndLaw) :
    Cert true 20 (num 98024361777660493163736882916308149611549948342766) := by
  have h0 := start_ok (q:=true) (k:=20) (a:=OGH0.src) (xs:=OGH0.x20)
    (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := segment_ok law OGH0.step20 h0
  have h2 := segment_ok law OGH1.step20 h1
  have h3 := segment_ok law OGH2.step20 h2
  have h4 := segment_ok law OGH3.step20 h3
  have h5 := segment_ok law OGH4.step20 h4
  have h6 := segment_ok law OGH5.step20 h5
  exact finish_ok ends (a:=OGH5.dst) (xs:=OGH5.y20) (by decide) (by decide +kernel)
    (by intro h; contradiction) (by decide +kernel) h6

theorem head20 (law : LocalLaw) (ends : EndLaw) :
    (∫ y, absolute 20 y) ≤ (265913:ℝ)/10^10 := by
  refine (chamber weighted 20 (by decide) (by decide +kernel) _ _
    (certP20 law ends) (certH20 law ends)).trans ?_
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (div_le_iff₀ (by positivity : (0:ℝ) < 480*π)).mpr ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (show (3.14159:ℝ) ≤ π by linarith [Real.pi_gt_d6])
      (by norm_num : (0:ℝ) ≤ 480)) (sq_nonneg _))
  norm_num [num,scale]

theorem certP22 (law : LocalLaw) (ends : EndLaw) :
    Cert false 22 (num 40588987040094720509518657017588551436) := by
  have h0 := start_ok (q:=false) (k:=22) (a:=OGP0.src) (xs:=OGP0.x22)
    (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := segment_ok law OGP0.step22 h0
  have h2 := segment_ok law OGP1.step22 h1
  have h3 := segment_ok law OGP2.step22 h2
  exact finish_ok ends (a:=OGP2.dst) (xs:=OGP2.y22) (by decide) (by decide +kernel)
    (by intro _; decide +kernel) (by decide +kernel) h3

theorem certH22 (law : LocalLaw) (ends : EndLaw) :
    Cert true 22 (num 218686353644011645709238254663355099985012545145258) := by
  have h0 := start_ok (q:=true) (k:=22) (a:=OGH0.src) (xs:=OGH0.x22)
    (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := segment_ok law OGH0.step22 h0
  have h2 := segment_ok law OGH1.step22 h1
  have h3 := segment_ok law OGH2.step22 h2
  have h4 := segment_ok law OGH3.step22 h3
  have h5 := segment_ok law OGH4.step22 h4
  have h6 := segment_ok law OGH5.step22 h5
  exact finish_ok ends (a:=OGH5.dst) (xs:=OGH5.y22) (by decide) (by decide +kernel)
    (by intro h; contradiction) (by decide +kernel) h6

theorem head22 (law : LocalLaw) (ends : EndLaw) :
    (∫ y, absolute 22 y) ≤ (135083:ℝ)/10^10 := by
  refine (chamber weighted 22 (by decide) (by decide +kernel) _ _
    (certP22 law ends) (certH22 law ends)).trans ?_
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (div_le_iff₀ (by positivity : (0:ℝ) < 480*π)).mpr ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (show (3.14159:ℝ) ≤ π by linarith [Real.pi_gt_d6])
      (by norm_num : (0:ℝ) ≤ 480)) (sq_nonneg _))
  norm_num [num,scale]

theorem certP24 (law : LocalLaw) (ends : EndLaw) :
    Cert false 24 (num 4701193616843463534129175580773958718) := by
  have h0 := start_ok (q:=false) (k:=24) (a:=OGP0.src) (xs:=OGP0.x24)
    (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := segment_ok law OGP0.step24 h0
  have h2 := segment_ok law OGP1.step24 h1
  have h3 := segment_ok law OGP2.step24 h2
  exact finish_ok ends (a:=OGP2.dst) (xs:=OGP2.y24) (by decide) (by decide +kernel)
    (by intro _; decide +kernel) (by decide +kernel) h3

theorem certH24 (law : LocalLaw) (ends : EndLaw) :
    Cert true 24 (num 691919921363180798870940493212067336271832990022198) := by
  have h0 := start_ok (q:=true) (k:=24) (a:=OGH0.src) (xs:=OGH0.x24)
    (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := segment_ok law OGH0.step24 h0
  have h2 := segment_ok law OGH1.step24 h1
  have h3 := segment_ok law OGH2.step24 h2
  have h4 := segment_ok law OGH3.step24 h3
  have h5 := segment_ok law OGH4.step24 h4
  have h6 := segment_ok law OGH5.step24 h5
  exact finish_ok ends (a:=OGH5.dst) (xs:=OGH5.y24) (by decide) (by decide +kernel)
    (by intro h; contradiction) (by decide +kernel) h6

theorem head24 (law : LocalLaw) (ends : EndLaw) :
    (∫ y, absolute 24 y) ≤ (81775:ℝ)/10^10 := by
  refine (chamber weighted 24 (by decide) (by decide +kernel) _ _
    (certP24 law ends) (certH24 law ends)).trans ?_
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (div_le_iff₀ (by positivity : (0:ℝ) < 480*π)).mpr ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (show (3.14159:ℝ) ≤ π by linarith [Real.pi_gt_d6])
      (by norm_num : (0:ℝ) ≤ 480)) (sq_nonneg _))
  norm_num [num,scale]

theorem head_total (law : LocalLaw) (ends : EndLaw) :
    (∑ j ∈ Finset.range 9, ∫ y, absolute (2*j+8) y) ≤ 0.02635 := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add, Nat.reduceMul,Nat.reduceAdd]
  linarith only [head8 law ends, head10 law ends, head12 law ends, head14 law ends, head16 law ends, head18 law ends, head20 law ends, head22 law ends, head24 law ends]

end OTail.OC
end

end OGCompletePart
