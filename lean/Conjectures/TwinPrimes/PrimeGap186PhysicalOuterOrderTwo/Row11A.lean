import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row11Bank
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.AngleTable
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.OuterRate

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.SourceCertificate.AngleSum
open Physical186.Coarse PackedNat

namespace Outer186OrderTwo.Row11
noncomputable section

def chFirst (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k = 1 then 35498 else if k = 2 then 30037 else 65535

def chActive (k : ℕ) : ℕ :=
  if k = 0 then 28738 else 30104

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp0 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224 28738 (revResize lanes lanes ((28738 : ℕ).log2 + 1) 28738 (pc3.val >>> (lanes * 0)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn0 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224 28738 (revResize lanes lanes ((28738 : ℕ).log2 + 1) 28738 (pc3.val >>> (lanes * 0)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp1 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224 30104 (revResize lanes lanes ((30104 : ℕ).log2 + 1) 30104 (pc2.val >>> (lanes * 35498)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn1 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224 30104 (revResize lanes lanes ((30104 : ℕ).log2 + 1) 30104 (pc2.val >>> (lanes * 35498)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp2 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224 30104 (revResize lanes lanes ((30104 : ℕ).log2 + 1) 30104 (pc1.val >>> (lanes * 30037)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn2 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224 30104 (revResize lanes lanes ((30104 : ℕ).log2 + 1) 30104 (pc1.val >>> (lanes * 30037)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp3 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224 30104 (revResize lanes lanes ((30104 : ℕ).log2 + 1) 30104 (pc0.val >>> (lanes * 65535)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn3 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224 30104 (revResize lanes lanes ((30104 : ℕ).log2 + 1) 30104 (pc0.val >>> (lanes * 65535)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def allM0 : {v : ℕ // v = (1 <<< (224 * 28738)) - 1} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def allM1 : {v : ℕ // v = (1 <<< (224 * 30104)) - 1} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

noncomputable def dUpFun (k : ℕ) : ℕ :=
  if k = 0 then dUp0.val else if k = 1 then dUp1.val else if k = 2 then dUp2.val else dUp3.val

noncomputable def dDnFun (k : ℕ) : ℕ :=
  if k = 0 then dDn0.val else if k = 1 then dDn1.val else if k = 2 then dDn2.val else dDn3.val

noncomputable def allMFun (k : ℕ) : ℕ :=
  if k = 0 then allM0.val else allM1.val

noncomputable def faceRate : Rate :=
  Outer186OrderTwo.RateCore.fastRate224 32 Outer186OrderTwo.Angle.angTbl m chFirst chActive dUpFun dDnFun allMFun
    (fun idx => DickmanNat.up (strideSum (AngleSum.keys 0 (4 * idx)) * 2 ^ 194 * (10 ^ 10 * N * RankData.rawScale)) (2 ^ 268))


theorem faceRate_sound :
    faceRate.Sound m 164
      (fun y r => 10 ^ 10 * price (combined (pData.outerRadial (physicalSourceRadialMask 0 11 40)) 0) y r) := by
  refine Outer186OrderTwo.RateCore.fastPalmRate224_sound Outer186OrderTwo.Face.faceTbl_eq
    Outer186OrderTwo.Angle.angTbl_eq setup (by decide +kernel) corrFun_eq ?_ ?_ ?_ ?_
  · intro k hk
    interval_cases k <;> decide +kernel
  · intro k hk
    interval_cases k
    · exact dUp0.property
    · exact dUp1.property
    · exact dUp2.property
    · exact dUp3.property
  · intro k hk
    interval_cases k
    · exact dDn0.property
    · exact dDn1.property
    · exact dDn2.property
    · exact dDn3.property
  · intro k hk
    interval_cases k
    · exact allM0.property
    · exact allM1.property
    · exact allM1.property
    · exact allM1.property

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def rootSlice : { _u : Unit // rateSlice cache (Rate.ofPack m (group (binaryRoot 0))) (st.val - 1) 212 53 xRoot.2 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f0 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 0 4 88450708300658886299631447866361968819968659807327935910452110849604050169893666448310993230137691772220582379730763776 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f1 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 4 4 (-1255111641084212216792609898391684799216080184637880996335405102676095661011482761278458561335208742829771272046510080) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f2 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 8 4 120497368603976329765449306354169494543358402578842512699545389963751261959892871884756418290550501623690192327016448 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f3 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 12 4 (-261344967009747350184368032484737701522556510923394645887445556496191871369765346197662434563606436398462137865863168) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f4 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 16 4 187535076494786870821344892668085130171998952751770461751599394166453426526350413516169431916648635459265016293752832 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f5 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 20 4 (-134509966253778097848987054638167988902500883906650019702036865946245911753142183527412659166618316399687514791608320) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f6 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 24 4 37926701753073550452532201327549725793240656878119278615875930201414809562523236896801685330198721199333206638198784 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f7 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 28 4 178849355107466739472250503982449664897910171815885436420060232160958653270021070647898813309371502872137955404677120 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f8 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 32 4 12269638331289037251436324775864665092406140882103812954843632076899793601319052190435460186272764463017872609771520 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f9 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 36 4 (-310840449406478263757105009554233112300531491233109335871393849239467380540394268565997522312988870079270267517927424) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f10 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 40 4 115303667065077842429278374391176760321873184413455799135939654590148755100185512748865565484644591807307143511539712 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f11 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 44 4 (-95479234313235285848956278818850497077738432814213290831188076829323010782044166300816905465923381771864312146558976) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f12 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 48 4 93135052033500301622564858634438613286876555541854584585097065536966315492516590179755572307357944290016876776390656 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f13 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 52 4 546018350472140809773794185987887201704163146828054862995275775278132212696610060958619382627235247840543163899969536 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f14 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 56 4 31422594774324393000875165139241717790937156277782436924754941195239437286502390379064029150259527472284044101614043136 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f15 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 60 4 261383627190825814250202889829633849658178593894758506000867129251415421954032337370838420441927028320760204228198137856 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f16 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 64 4 (-385152550688878503289271324815008854650828233268352810011154433017597105377206562798292877042259512407963465164659884032) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f17 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 68 4 (-45546896606800205978745482853552209561879013788974807031437335745925130608734492790628138343399869863951272767406473216) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f18 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 72 4 (-363157607687513126081587581409808175997143184525273990274358347680339930518578483501144580246706545698651126270695309312) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f19 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 76 4 (-1015191136934096988537473572066773158396467033700489080742295016901357560655692414192696554815177232509345669039750381568) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f20 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 80 4 1040354259561705128635824636825642340699466591744759835587529270276297507460017136593906322125157003741332236238925594624 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f21 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 84 4 (-516039701540303909064463624592120272762480819698605186432839921155929871343184172558166372834762334165303131570264080384) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f22 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 88 4 1319509531019146127365815862023496562777296725123708301545265057629669862502704960760362289889440204470562355635826982912 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f23 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 92 4 (-328155342663913815870222595462929273850774483466558519252099528822967526533482904519844229192676343052195749655673307136) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f24 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 96 4 425941022599322846513032396758440738456917332658427473664693807722093184700774005243616474121197895251246271863575281664 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f25 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 100 4 758729678378186881996242639535151546051982956576742046392649383569770464005597419677972067843662937249693290327923752960 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f26 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 104 2 979441289512948147597921129908755213558781425408737127725983043064972618809033993290531386665250481127764294997821620224 = true } :=
  ⟨(), by decide +kernel⟩

theorem faceSliceA : rateSlice cache faceRate (st.val - 1) 0 106 2251223724167405537104938611060765939750749092752164108468540927857732823244429469486982185238658865870529121228259590144 = true :=
  rateSlice.total (rateSlice.join (rateSlice.join (rateSlice.join (rateSlice.join f0.property (rateSlice.join f1.property f2.property)) (rateSlice.join f3.property (rateSlice.join f4.property f5.property))) (rateSlice.join (rateSlice.join f6.property (rateSlice.join f7.property f8.property)) (rateSlice.join (rateSlice.join f9.property f10.property) (rateSlice.join f11.property f12.property)))) (rateSlice.join (rateSlice.join (rateSlice.join f13.property (rateSlice.join f14.property f15.property)) (rateSlice.join (rateSlice.join f16.property f17.property) (rateSlice.join f18.property f19.property))) (rateSlice.join (rateSlice.join f20.property (rateSlice.join f21.property f22.property)) (rateSlice.join (rateSlice.join f23.property f24.property) (rateSlice.join f25.property f26.property))))) rfl (by decide)

end
end Outer186OrderTwo.Row11
