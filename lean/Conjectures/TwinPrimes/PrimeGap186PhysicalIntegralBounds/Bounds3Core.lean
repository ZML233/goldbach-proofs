import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R03
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.PriceTables
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.JetData
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R18Core
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R26
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R34Core

/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors. PrimeGaps186
61340d0b74163003b32756bb16e91d9209a5e330
Physical186 proofs and data by yiffyi
d03234d8a7495217b2e3fccba57e0a33779c804a
ea08ef071faebd2412afb4c9b7c6276974c8a92d
c4660c14445e965d4c92c365c41b98148fcaaa55
febd98c09fd93f4ecaf817ccebae23cc2c7b8d8f
5317bfccf4075c14ed128254de25344daefed9b4
1863941bce5870af51bad59cdd9cef7590358eb3

Certified prices and their integral bounds for rows 3, 18, 26, 34.
-/


namespace Outer186.R03
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7618 59 128 (fun j => if j=0 then 9753 else 0) Lines0U128.read (saved factors [
  ⟨(0,0,95639),source0⟩,
  ⟨(1,9753,85886),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 13 6442 (radiusData >>> (lanes*89197))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := keptPrice 0 3 89197 95639 radFactor.val central0

def rr := Rate.ofPack 7618 (group rootPack)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank := evaluateBank 7618 inputs face.1.gates
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache : Cache 7618 bank outs := Cursor.terminalCache (m:=7618) (load:=inputs) face.1 outs terminal

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def rootTicket : PLift (rateSlice cache rr shape 106 53 root.2 = true) := by
  refine ⟨?_⟩
  exact Tick.total
    (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 272 106 6 (10791981) from by decide +kernel)
      (show Tick cache rr shape 272 112 6 (-40757923) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 272 118 6 (37712188) from by decide +kernel)
      (show Tick cache rr shape 272 124 6 (8206318) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 272 130 6 (-16118945) from by decide +kernel)
      (show Tick cache rr shape 272 136 6 (-2418099) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 272 142 6 (-596331) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 272 148 6 (-386557) from by decide +kernel)
      (show Tick cache rr shape 272 154 5 (3710715) from by decide +kernel)))))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def faceTicket : PLift (rateSlice cache rate shape 0 106 face.2 = true) := by
  refine ⟨?_⟩
  exact Tick.total
    (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 0 1 (25561029619133898344) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 318 1 1 (12084542616902535252) from by decide +kernel)
      (show Tick cache rate shape 318 2 1 (3006281754401696789) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 318 3 1 (85356306573987275785) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 318 4 1 (8234267372025009353) from by decide +kernel)
      (show Tick cache rate shape 318 5 1 (-11124212136381235388) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 6 1 (-88204407022490758131) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 318 7 1 (-43024428315671292885) from by decide +kernel)
      (show Tick cache rate shape 318 8 1 (217522553790771758709) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 9 1 (-489367345006746151795) from by decide +kernel)
      (show Tick cache rate shape 318 10 1 (49714228399488358032) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 318 11 1 (169583416993424175418) from by decide +kernel)
      (show Tick cache rate shape 318 12 1 (-21011907270702839842) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 13 1 (-263471457978420167208) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 318 14 1 (-1780364108882534857) from by decide +kernel)
      (show Tick cache rate shape 318 15 1 (-543038375773788029338) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 318 16 1 (-330832863476464775995) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 318 17 1 (500590513031270901305) from by decide +kernel)
      (show Tick cache rate shape 318 18 1 (318744048914993780594) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 19 1 (263657075559066329338) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 318 20 1 (591355621379176767999) from by decide +kernel)
      (show Tick cache rate shape 318 21 1 (-488177380661827568144) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 22 1 (267016724790004904621) from by decide +kernel)
      (show Tick cache rate shape 318 23 1 (796503377696646222386) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 318 24 1 (-79896724694666104310) from by decide +kernel)
      (show Tick cache rate shape 318 25 1 (-468192238229630259905) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 26 1 (-191846296429792480705) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 318 27 1 (-2907224991064807050) from by decide +kernel)
      (show Tick cache rate shape 318 28 1 (106368778186964485660) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 318 29 1 (411761689867642012905) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 318 30 1 (-212876786265961753934) from by decide +kernel)
      (show Tick cache rate shape 318 31 1 (-619319817931755653650) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 32 1 (383784538345587140529) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 318 33 1 (720690412014496405233) from by decide +kernel)
      (show Tick cache rate shape 318 34 1 (363018917376370364004) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 35 1 (-348088884327151344850) from by decide +kernel)
      (show Tick cache rate shape 318 36 1 (245910864593925416395) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 318 37 1 (-342112389346236927394) from by decide +kernel)
      (show Tick cache rate shape 318 38 1 (-301655952009412263564) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 39 1 (-914812508323394844630) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 318 40 1 (813125705583365797147) from by decide +kernel)
      (show Tick cache rate shape 318 41 1 (264800089770396859039) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 42 1 (-175409060888263862788) from by decide +kernel)
      (show Tick cache rate shape 318 43 1 (-1015628104326816333861) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 318 44 1 (-972412238536277162523) from by decide +kernel)
      (show Tick cache rate shape 318 45 1 (244992755890827569886) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 46 1 (217303639296123335778) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 318 47 1 (104998524893214240938) from by decide +kernel)
      (show Tick cache rate shape 318 48 1 (517961564744238419726) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 49 1 (-157689997604121785174) from by decide +kernel)
      (show Tick cache rate shape 318 50 1 (755383054953772832458) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 318 51 1 (-385448111491004256664) from by decide +kernel)
      (show Tick cache rate shape 318 52 1 (61921376552621475568) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 53 1 (11980103039700796804) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 318 54 1 (7886355890810266328) from by decide +kernel)
      (show Tick cache rate shape 318 55 1 (138425607708556219393) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 318 56 1 (46416826351479179391) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 318 57 1 (-59002200519555550560) from by decide +kernel)
      (show Tick cache rate shape 318 58 1 (-116036053451825068926) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 59 1 (239528720603236635507) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 318 60 1 (-451231372003435896296) from by decide +kernel)
      (show Tick cache rate shape 318 61 1 (-593769051862467178764) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 62 1 (75016469014216121905) from by decide +kernel)
      (show Tick cache rate shape 318 63 1 (266100185547368043526) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 318 64 1 (-309902043844842162415) from by decide +kernel)
      (show Tick cache rate shape 318 65 1 (839694079239587502620) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 66 1 (-191203655754900015782) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 318 67 1 (17674300797600374038) from by decide +kernel)
      (show Tick cache rate shape 318 68 1 (558321659136009837490) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 318 69 1 (350615566576519227422) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 318 70 1 (719540675256695932443) from by decide +kernel)
      (show Tick cache rate shape 318 71 1 (414262728381173625184) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 72 1 (-218213783614044593739) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 318 73 1 (33215243057906132902) from by decide +kernel)
      (show Tick cache rate shape 318 74 1 (-405138947567610098734) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 75 1 (-446387852952655634715) from by decide +kernel)
      (show Tick cache rate shape 318 76 1 (-311125684533323773177) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 318 77 1 (-342840115052276902990) from by decide +kernel)
      (show Tick cache rate shape 318 78 1 (-409447660977915105058) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 79 1 (-788230960712412600236) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 318 80 1 (215203050140521190213) from by decide +kernel)
      (show Tick cache rate shape 318 81 1 (411563450327654551939) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 318 82 1 (825395974406456933056) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 318 83 1 (-1074483144776936942027) from by decide +kernel)
      (show Tick cache rate shape 318 84 1 (248296010982660317813) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 85 1 (-529550094935956346366) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 318 86 1 (106604448249480230180) from by decide +kernel)
      (show Tick cache rate shape 318 87 1 (10595206789080814831) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 88 1 (387652593959347279090) from by decide +kernel)
      (show Tick cache rate shape 318 89 1 (267194424968057893471) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 318 90 1 (99915451642714731775) from by decide +kernel)
      (show Tick cache rate shape 318 91 1 (-314802197594538005915) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 92 1 (503091902399513844933) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 318 93 1 (-149022754251608823518) from by decide +kernel)
      (show Tick cache rate shape 318 94 1 (-814775086610752891365) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 95 1 (944240536044405240306) from by decide +kernel)
      (show Tick cache rate shape 318 96 1 (-190601034248937759558) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 318 97 1 (-7082431736048597017) from by decide +kernel)
      (show Tick cache rate shape 318 98 1 (448716709871938783247) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 99 1 (-1080683042260802229231) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 318 100 1 (229393178706236284039) from by decide +kernel)
      (show Tick cache rate shape 318 101 1 (-11048470010587703985) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 318 102 1 (765011383499925814585) from by decide +kernel)
      (show Tick cache rate shape 318 103 1 (-371341262504542336897) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 318 104 1 (5668958175835801285) from by decide +kernel)
      (show Tick cache rate shape 318 105 1 (59114833352918797119) from by decide +kernel))))))))
    (by decide +kernel) (by decide +kernel)

theorem step5Eq : step5.val = Low.state qq.val 5 := by
  rw [step5.property,Low.base_eq qq.val,Low.steps_eq]

theorem step10Eq : step10.val = Low.state qq.val 10 := by
  rw [step10.property,step5Eq,Low.steps_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side0Eq : side0.val = DualInput.data 9753 11705 49152 26943616562177828650960331728800148810936497592514037231292339061923 0 := by
  rw [side0.property,tilted.property,tailE.property,step10Eq,qq.property]
  exact Low.finish_eq 9753 11705 49152 26943616562177828650960331728800148810936497592514037231292339061923 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 9753 11705 49152 26943616562177828650960331728800148810936497592514037231292339061923 1 := by
  rw [side1.property,tilted.property,tailE.property,step10Eq,qq.property]
  exact Low.finish_eq 9753 11705 49152 26943616562177828650960331728800148810936497592514037231292339061923 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 9753 11705 49152 26943616562177828650960331728800148810936497592514037231292339061923 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 0 3 :=
  (DualInput.spec (b := 0) (q := 3) (a := 9753) (c := 11705) (t := 49152) (z := 26943616562177828650960331728800148810936497592514037231292339061923)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 0 3 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 0) (q := 3) (a := 9753) (c := 11705) (t := 49152) (z := 26943616562177828650960331728800148810936497592514037231292339061923)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 0 3 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 0 3 40) radiusData := by
  rw [radiusEq]
  exact lowTable (setup.rad40 (by decide))

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem corrEq (k : ℕ) (hk : k≤fam.channels) : corr k = priceCorr (pairCorr radiusData (fam.raw k)) := by
  change k≤1 at hk
  interval_cases k
  · exact corr0.property
  · exact corr1.property

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rateOk : rate.Sound 7618 164
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 0 3 40))) 0) y r) := by
  rw [rate,saved_eq, Lines0U128.read_eq]
  exact jet_rate bounded radialOk corrEq 0 (rounding_ok (by decide +kernel))

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows0Eq : rows0.val = allJet fam atomData 0 := by
  rw [rows0.property,profile0.property]
  exact jet_orders (k:=0) (first:=0) (stop:=95639) bounded 12 (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows1Eq : rows1.val = allJet fam atomData 1 := by
  rw [rows1.property,profile1.property]
  exact jet_orders (k:=1) (first:=9753) (stop:=95639) bounded 12 (by decide +kernel)

theorem storageEq : storage = leanAtom fam ⟨atomData,[],[]⟩ := by
  rw [storage,rows0Eq,rows1Eq,allJet_eq,leanAtom_eq]
theorem inputsEq : inputs = starting 7618 atomData storage := by
  rw [inputs,buffered_eq,source,start_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem dimOk : Graph.packedDimensions face.1 = some shape ∧
    Pages.check face.1 95639 = true ∧ Pages.check root.1 95639 = true :=
  Graph.stamp_double face.1 rootUses 95639 dims (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem faceSchedule : Schedule (endRadial 0 3) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 0 3) [1] (jetTarget 40) [root] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=root.1) (t:=Graph.T00.root)
    dimOk.2.2 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_root

theorem compiled : bank = directBank 7618 (leanAtom fam face.1) face.1 := by
  rw [bank,inputsEq,storageEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootPackEq : rootPack = batchLow 0 3 := by
  unfold rootPack
  rw [kept_eq 0 3 89197 95639 radFactor.val central0 central0_eq]
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7618 (group (batchLow 0 3))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 0 3).1/Imin ≤ (3056104728:ℝ)/10^18 := by
  refine low_root_coarse (xs:=[root]) (limit:=3056104728) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
  intro x hx
  rw [List.mem_singleton] at hx
  subst x
  rw [← familyEq,← batchLow_eq]
  exact rateSlice.jetAt (x:=root) paidRoot
    (rhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide) (by decide))
    le_rfl dimOk.1 (by decide +kernel) compiled (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paid : rateSlice cache rate shape 0 106 face.2 = true := faceTicket.down

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem faceResult : (outerAmounts 0 3).2/Imin ≤ (915663654:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=915663654) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R03


namespace Outer186.R18
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7782 61 156 (fun _ => 0) (linesOf table 1 156) (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,6,98258),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 4 8 (radiusData >>> (lanes*98256))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := lowPrice 1 1 98256 98264 radFactor.val

def rr := Rate.ofPack 7782 (group rootPack)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank := evaluateBank 7782 inputs face.1.gates
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache : Cache 7782 bank outs := Cursor.terminalCache (m:=7782) (load:=inputs) face.1 outs terminal

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def rootTicket : PLift (rateSlice cache rr shape 106 53 root.2 = true) := by
  refine ⟨?_⟩
  exact Tick.total
    (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 252 106 6 (3) from by decide +kernel)
      (show Tick cache rr shape 252 112 6 (1) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 252 118 6 (5) from by decide +kernel)
      (show Tick cache rr shape 252 124 6 (4) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 252 130 6 (4) from by decide +kernel)
      (show Tick cache rr shape 252 136 6 (2) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 252 142 6 (2) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 252 148 6 (3) from by decide +kernel)
      (show Tick cache rr shape 252 154 5 (5) from by decide +kernel)))))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def faceTicket : PLift (rateSlice cache rate shape 0 106 face.2 = true) := by
  refine ⟨?_⟩
  exact Tick.total
    (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 0 1 (51758110732208221) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 1 1 (1041777254683886) from by decide +kernel)
      (show Tick cache rate shape 298 2 1 (75491144514590) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 298 3 1 (238547159736684) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 4 1 (5671227643613) from by decide +kernel)
      (show Tick cache rate shape 298 5 1 (4088510354522) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 6 1 (3816137985078) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 7 1 (383387900449) from by decide +kernel)
      (show Tick cache rate shape 298 8 1 (195804575146) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 9 1 (36101876157) from by decide +kernel)
      (show Tick cache rate shape 298 10 1 (13418319034) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 298 11 1 (815622006251) from by decide +kernel)
      (show Tick cache rate shape 298 12 1 (20317610221977) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 13 1 (53795069472029) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 14 1 (265153621053748) from by decide +kernel)
      (show Tick cache rate shape 298 15 1 (39615117377) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 298 16 1 (295811211874) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 17 1 (1961332824106) from by decide +kernel)
      (show Tick cache rate shape 298 18 1 (1624799724595) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 19 1 (14050603152) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 20 1 (274772166250) from by decide +kernel)
      (show Tick cache rate shape 298 21 1 (1716329684044) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 22 1 (12868627322002) from by decide +kernel)
      (show Tick cache rate shape 298 23 1 (68943341535) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 298 24 1 (176197886339) from by decide +kernel)
      (show Tick cache rate shape 298 25 1 (2568610315556) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 26 1 (32686295278) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 27 1 (220905563315) from by decide +kernel)
      (show Tick cache rate shape 298 28 1 (178364754605) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 298 29 1 (-6873422101) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 30 1 (-29034196013) from by decide +kernel)
      (show Tick cache rate shape 298 31 1 (-30634739301) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 32 1 (43815083105) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 33 1 (216844848188) from by decide +kernel)
      (show Tick cache rate shape 298 34 1 (1170792452504) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 35 1 (90676670590) from by decide +kernel)
      (show Tick cache rate shape 298 36 1 (506317670120) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 298 37 1 (-1287890289) from by decide +kernel)
      (show Tick cache rate shape 298 38 1 (-367781801) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 39 1 (143439902828) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 40 1 (871293592180) from by decide +kernel)
      (show Tick cache rate shape 298 41 1 (3434002301) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 42 1 (16902133815) from by decide +kernel)
      (show Tick cache rate shape 298 43 1 (14538067708) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 298 44 1 (106065242837) from by decide +kernel)
      (show Tick cache rate shape 298 45 1 (34287671488) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 46 1 (160056436302) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 47 1 (34860940548) from by decide +kernel)
      (show Tick cache rate shape 298 48 1 (51778073279) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 49 1 (1305528589) from by decide +kernel)
      (show Tick cache rate shape 298 50 1 (172122461819) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 298 51 1 (18264445271) from by decide +kernel)
      (show Tick cache rate shape 298 52 1 (30526659731) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 53 1 (1990833047884267872) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 54 1 (40055454871528720) from by decide +kernel)
      (show Tick cache rate shape 298 55 1 (9169915733716037) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 298 56 1 (156987772307501) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 57 1 (146543033763617) from by decide +kernel)
      (show Tick cache rate shape 298 58 1 (14623994346066) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 59 1 (3841897143524) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 60 1 (1291122720032) from by decide +kernel)
      (show Tick cache rate shape 298 61 1 (1426386386446) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 62 1 (511545960850) from by decide +kernel)
      (show Tick cache rate shape 298 63 1 (444896814061) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 298 64 1 (11349371823629) from by decide +kernel)
      (show Tick cache rate shape 298 65 1 (2641728494399) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 66 1 (1251444257987) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 67 1 (31333731227406) from by decide +kernel)
      (show Tick cache rate shape 298 68 1 (10541089895577) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 298 69 1 (-265977034396) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 70 1 (75296056057684) from by decide +kernel)
      (show Tick cache rate shape 298 71 1 (1677711818114) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 72 1 (6765162563222) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 73 1 (8476060234986) from by decide +kernel)
      (show Tick cache rate shape 298 74 1 (2067059192683932) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 75 1 (65891023719609) from by decide +kernel)
      (show Tick cache rate shape 298 76 1 (3476188345096) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 298 77 1 (-51617970696) from by decide +kernel)
      (show Tick cache rate shape 298 78 1 (-1112579385278) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 79 1 (5503188502831) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 80 1 (131631876570) from by decide +kernel)
      (show Tick cache rate shape 298 81 1 (62373030011750) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 298 82 1 (8318803428154) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 83 1 (558662919893) from by decide +kernel)
      (show Tick cache rate shape 298 84 1 (1314720567497) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 85 1 (98629543313941) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 86 1 (6844163531683) from by decide +kernel)
      (show Tick cache rate shape 298 87 1 (10189398845601234) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 88 1 (494255582389244) from by decide +kernel)
      (show Tick cache rate shape 298 89 1 (19430670109214) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 298 90 1 (1334484058738) from by decide +kernel)
      (show Tick cache rate shape 298 91 1 (-13881898971) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 92 1 (1985584232315) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 93 1 (50049115653) from by decide +kernel)
      (show Tick cache rate shape 298 94 1 (-1173762940089) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 95 1 (33440000291377) from by decide +kernel)
      (show Tick cache rate shape 298 96 1 (649097890527) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 298 97 1 (2901317174163573) from by decide +kernel)
      (show Tick cache rate shape 298 98 1 (44939763915522) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 99 1 (4072824385354) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 100 1 (6140384827922) from by decide +kernel)
      (show Tick cache rate shape 298 101 1 (780438904960091) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 102 1 (6602928364814) from by decide +kernel)
      (show Tick cache rate shape 298 103 1 (700884559262) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 298 104 1 (217830348571563) from by decide +kernel)
      (show Tick cache rate shape 298 105 1 (1170617877399) from by decide +kernel))))))))
    (by decide +kernel) (by decide +kernel)

theorem step5Eq : step5.val = Low.state qq.val 5 := by
  rw [step5.property,Low.base_eq qq.val,Low.steps_eq]

theorem step10Eq : step10.val = Low.state qq.val 10 := by
  rw [step10.property,step5Eq,Low.steps_eq]

theorem step15Eq : step15.val = Low.state qq.val 15 := by
  rw [step15.property,step10Eq,Low.steps_eq]

theorem step20Eq : step20.val = Low.state qq.val 20 := by
  rw [step20.property,step15Eq,Low.steps_eq]

theorem step25Eq : step25.val = Low.state qq.val 25 := by
  rw [step25.property,step20Eq,Low.steps_eq]

theorem step30Eq : step30.val = Low.state qq.val 30 := by
  rw [step30.property,step25Eq,Low.steps_eq]

theorem step32Eq : step32.val = Low.state qq.val 32 := by
  rw [step32.property,step30Eq,Low.steps_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side0Eq : side0.val = DualInput.data 6 13 46580 15501575595862007216392706782757189579685370212652776045816321351361 0 := by
  rw [side0.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 6 13 46580 15501575595862007216392706782757189579685370212652776045816321351361 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 6 13 46580 15501575595862007216392706782757189579685370212652776045816321351361 1 := by
  rw [side1.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 6 13 46580 15501575595862007216392706782757189579685370212652776045816321351361 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 6 13 46580 15501575595862007216392706782757189579685370212652776045816321351361 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 1 1 :=
  (DualInput.spec (b := 1) (q := 1) (a := 6) (c := 13) (t := 46580) (z := 15501575595862007216392706782757189579685370212652776045816321351361)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 1 1 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 1) (q := 1) (a := 6) (c := 13) (t := 46580) (z := 15501575595862007216392706782757189579685370212652776045816321351361)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 1 1 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 1 1 40) radiusData := by
  rw [radiusEq]
  exact lowTable (setup.rad40 (by decide))

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem corrEq (k : ℕ) (hk : k≤fam.channels) : corr k = priceCorr (pairCorr radiusData (fam.raw k)) := by
  change k≤1 at hk
  interval_cases k
  · exact corr0.property
  · exact corr1.property

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rateOk : rate.Sound 7782 164
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 1 1 40))) 1) y r) := by
  rw [rate,saved_eq]
  exact jet_rate bounded radialOk corrEq 1 (rounding_ok (by decide +kernel))

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows0Eq : rows0.val = allJet fam atomData 0 := by
  rw [rows0.property,profile0.property]
  exact jet_orders (k:=0) (first:=0) (stop:=98264) bounded 12 (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows1Eq : rows1.val = allJet fam atomData 1 := by
  rw [rows1.property,profile1.property]
  exact jet_orders (k:=1) (first:=6) (stop:=98264) bounded 12 (by decide +kernel)

theorem storageEq : storage = leanAtom fam ⟨atomData,[],[]⟩ := by
  rw [storage,rows0Eq,rows1Eq,allJet_eq,leanAtom_eq]
theorem inputsEq : inputs = starting 7782 atomData storage := by
  rw [inputs,buffered_eq,source,start_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem dimOk : Graph.packedDimensions face.1 = some shape ∧
    Pages.check face.1 98264 = true ∧ Pages.check root.1 98264 = true :=
  Graph.stamp_double face.1 rootUses 98264 dims (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem faceSchedule : Schedule (endRadial 1 1) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 1 1) [1] (jetTarget 40) [root] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=root.1) (t:=Graph.T00.root)
    dimOk.2.2 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_root

theorem compiled : bank = directBank 7782 (leanAtom fam face.1) face.1 := by
  rw [bank,inputsEq,storageEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootPackEq : rootPack = batchLow 1 1 := by
  unfold rootPack
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7782 (group (batchLow 1 1))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 1 1).1/Imin ≤ (1:ℝ)/10^18 := by
  refine low_root_coarse (xs:=[root]) (limit:=1) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
  intro x hx
  rw [List.mem_singleton] at hx
  subst x
  rw [← familyEq,← batchLow_eq]
  exact rateSlice.jetAt (x:=root) paidRoot
    (rhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide) (by decide))
    le_rfl dimOk.1 (by decide +kernel) compiled (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paid : rateSlice cache rate shape 0 106 face.2 = true := faceTicket.down

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem faceResult : (outerAmounts 1 1).2/Imin ≤ (821:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=821) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R18


namespace Outer186.R26
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7782 55 160 (fun _ => 0) (linesOf table 1 160) (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,940,97324),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 11 1270 (radiusData >>> (lanes*96994))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := lowPrice 1 9 96994 98264 radFactor.val

def rr := Rate.ofPack 7782 (group rootPack)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank := evaluateBank 7782 inputs face.1.gates
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache : Cache 7782 bank outs := Cursor.terminalCache (m:=7782) (load:=inputs) face.1 outs terminal

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def rootTicket : PLift (rateSlice cache rr shape 106 53 root.2 = true) := by
  refine ⟨?_⟩
  exact Tick.total
    (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 252 106 6 (22) from by decide +kernel)
      (show Tick cache rr shape 252 112 6 (-149) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 252 118 6 (159) from by decide +kernel)
      (show Tick cache rr shape 252 124 6 (50) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 252 130 6 (0) from by decide +kernel)
      (show Tick cache rr shape 252 136 6 (-78) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 252 142 6 (-14) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 252 148 6 (-6) from by decide +kernel)
      (show Tick cache rr shape 252 154 5 (45) from by decide +kernel)))))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def faceTicket : PLift (rateSlice cache rate shape 0 106 face.2 = true) := by
  refine ⟨?_⟩
  exact Tick.total
    (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 0 1 (1914145088484200161) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 1 1 (62797077877478375) from by decide +kernel)
      (show Tick cache rate shape 302 2 1 (9023863375562917) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 302 3 1 (22866450853776914) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 4 1 (1607135958599313) from by decide +kernel)
      (show Tick cache rate shape 302 5 1 (1757875126392972) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 6 1 (1580294013475080) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 7 1 (267079214103005) from by decide +kernel)
      (show Tick cache rate shape 302 8 1 (135279004499460) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 9 1 (53466497042096) from by decide +kernel)
      (show Tick cache rate shape 302 10 1 (14554347321126) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 11 1 (217851112832171) from by decide +kernel)
      (show Tick cache rate shape 302 12 1 (5626192203571155) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 13 1 (8781771340110225) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 14 1 (37551766334148750) from by decide +kernel)
      (show Tick cache rate shape 302 15 1 (56518066510735) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 302 16 1 (304280617742979) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 17 1 (1099357321041063) from by decide +kernel)
      (show Tick cache rate shape 302 18 1 (1034783281554397) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 19 1 (40348766035033) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 20 1 (315601335603510) from by decide +kernel)
      (show Tick cache rate shape 302 21 1 (1011900614162460) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 22 1 (4094370602792599) from by decide +kernel)
      (show Tick cache rate shape 302 23 1 (119293630535701) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 24 1 (118123551260159) from by decide +kernel)
      (show Tick cache rate shape 302 25 1 (1100664040558094) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 26 1 (55723693035136) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 27 1 (266473899862197) from by decide +kernel)
      (show Tick cache rate shape 302 28 1 (205028155963272) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 302 29 1 (15916831000058) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 30 1 (4449968716308) from by decide +kernel)
      (show Tick cache rate shape 302 31 1 (-4857590109667) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 32 1 (97850541013605) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 33 1 (270476173105336) from by decide +kernel)
      (show Tick cache rate shape 302 34 1 (831273359610800) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 35 1 (141936196533259) from by decide +kernel)
      (show Tick cache rate shape 302 36 1 (470761114721554) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 37 1 (-6822299599918) from by decide +kernel)
      (show Tick cache rate shape 302 38 1 (-3348298577299) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 39 1 (175663774139052) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 40 1 (683166483689730) from by decide +kernel)
      (show Tick cache rate shape 302 41 1 (12978750394947) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 42 1 (10891671032882) from by decide +kernel)
      (show Tick cache rate shape 302 43 1 (12297486816524) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 44 1 (73357891107143) from by decide +kernel)
      (show Tick cache rate shape 302 45 1 (85769483767654) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 46 1 (228469137051629) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 47 1 (86288964911665) from by decide +kernel)
      (show Tick cache rate shape 302 48 1 (115890652527012) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 49 1 (-541237970572) from by decide +kernel)
      (show Tick cache rate shape 302 50 1 (246412723460898) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 51 1 (19301452983078) from by decide +kernel)
      (show Tick cache rate shape 302 52 1 (79523223605868) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 53 1 (24267665964551099975) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 54 1 (776357248649629617) from by decide +kernel)
      (show Tick cache rate shape 302 55 1 (272876111416418794) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 302 56 1 (19162170014822813) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 57 1 (17192450770320417) from by decide +kernel)
      (show Tick cache rate shape 302 58 1 (2812428154972932) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 59 1 (1325801425987762) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 60 1 (561732957869425) from by decide +kernel)
      (show Tick cache rate shape 302 61 1 (595204860508256) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 62 1 (135373072015370) from by decide +kernel)
      (show Tick cache rate shape 302 63 1 (366664473709216) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 64 1 (3142685345746946) from by decide +kernel)
      (show Tick cache rate shape 302 65 1 (1136371374107683) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 66 1 (565696372275599) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 67 1 (2428520385981247) from by decide +kernel)
      (show Tick cache rate shape 302 68 1 (3178946789481139) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 302 69 1 (117617575070935) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 70 1 (11713657177489949) from by decide +kernel)
      (show Tick cache rate shape 302 71 1 (933865846476896) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 72 1 (1248597466354196) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 73 1 (2709798782115820) from by decide +kernel)
      (show Tick cache rate shape 302 74 1 (101862680770660631) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 75 1 (10799590855956802) from by decide +kernel)
      (show Tick cache rate shape 302 76 1 (1440785199311620) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 77 1 (-46164958270266) from by decide +kernel)
      (show Tick cache rate shape 302 78 1 (35824778931982) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 79 1 (1834826992984160) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 80 1 (104575988217773) from by decide +kernel)
      (show Tick cache rate shape 302 81 1 (11000930622759555) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 302 82 1 (2707504792501737) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 83 1 (180055794335986) from by decide +kernel)
      (show Tick cache rate shape 302 84 1 (814496880645854) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 85 1 (12033348255883707) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 86 1 (2082006181897070) from by decide +kernel)
      (show Tick cache rate shape 302 87 1 (439457805181923395) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 88 1 (45361884138468562) from by decide +kernel)
      (show Tick cache rate shape 302 89 1 (4853601539345536) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 90 1 (827851449607075) from by decide +kernel)
      (show Tick cache rate shape 302 91 1 (-19081093635769) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 92 1 (1103382377069364) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 93 1 (5509017242660) from by decide +kernel)
      (show Tick cache rate shape 302 94 1 (-40211170427754) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 95 1 (7114199852848232) from by decide +kernel)
      (show Tick cache rate shape 302 96 1 (122829660831018) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 97 1 (106819748767243785) from by decide +kernel)
      (show Tick cache rate shape 302 98 1 (8735858516682278) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 99 1 (817518117615150) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 100 1 (2284648608487428) from by decide +kernel)
      (show Tick cache rate shape 302 101 1 (62878573109911783) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 102 1 (2438032271189601) from by decide +kernel)
      (show Tick cache rate shape 302 103 1 (220679475557143) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 104 1 (18008658556352226) from by decide +kernel)
      (show Tick cache rate shape 302 105 1 (761942826974293) from by decide +kernel))))))))
    (by decide +kernel) (by decide +kernel)

theorem step5Eq : step5.val = Low.state qq.val 5 := by
  rw [step5.property,Low.base_eq qq.val,Low.steps_eq]

theorem step10Eq : step10.val = Low.state qq.val 10 := by
  rw [step10.property,step5Eq,Low.steps_eq]

theorem step15Eq : step15.val = Low.state qq.val 15 := by
  rw [step15.property,step10Eq,Low.steps_eq]

theorem step20Eq : step20.val = Low.state qq.val 20 := by
  rw [step20.property,step15Eq,Low.steps_eq]

theorem step25Eq : step25.val = Low.state qq.val 25 := by
  rw [step25.property,step20Eq,Low.steps_eq]

theorem step30Eq : step30.val = Low.state qq.val 30 := by
  rw [step30.property,step25Eq,Low.steps_eq]

theorem step32Eq : step32.val = Low.state qq.val 32 := by
  rw [step32.property,step30Eq,Low.steps_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side0Eq : side0.val = DualInput.data 940 1412 46580 26826445500112872966209830145837775183332042200124020160378019310279 0 := by
  rw [side0.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 940 1412 46580 26826445500112872966209830145837775183332042200124020160378019310279 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 940 1412 46580 26826445500112872966209830145837775183332042200124020160378019310279 1 := by
  rw [side1.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 940 1412 46580 26826445500112872966209830145837775183332042200124020160378019310279 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 940 1412 46580 26826445500112872966209830145837775183332042200124020160378019310279 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 1 9 :=
  (DualInput.spec (b := 1) (q := 9) (a := 940) (c := 1412) (t := 46580) (z := 26826445500112872966209830145837775183332042200124020160378019310279)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 1 9 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 1) (q := 9) (a := 940) (c := 1412) (t := 46580) (z := 26826445500112872966209830145837775183332042200124020160378019310279)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 1 9 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 1 9 40) radiusData := by
  rw [radiusEq]
  exact lowTable (setup.rad40 (by decide))

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem corrEq (k : ℕ) (hk : k≤fam.channels) : corr k = priceCorr (pairCorr radiusData (fam.raw k)) := by
  change k≤1 at hk
  interval_cases k
  · exact corr0.property
  · exact corr1.property

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rateOk : rate.Sound 7782 164
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 1 9 40))) 1) y r) := by
  rw [rate,saved_eq]
  exact jet_rate bounded radialOk corrEq 1 (rounding_ok (by decide +kernel))

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows0Eq : rows0.val = allJet fam atomData 0 := by
  rw [rows0.property,profile0.property]
  exact jet_orders (k:=0) (first:=0) (stop:=98264) bounded 12 (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows1Eq : rows1.val = allJet fam atomData 1 := by
  rw [rows1.property,profile1.property]
  exact jet_orders (k:=1) (first:=940) (stop:=98264) bounded 12 (by decide +kernel)

theorem storageEq : storage = leanAtom fam ⟨atomData,[],[]⟩ := by
  rw [storage,rows0Eq,rows1Eq,allJet_eq,leanAtom_eq]
theorem inputsEq : inputs = starting 7782 atomData storage := by
  rw [inputs,buffered_eq,source,start_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem dimOk : Graph.packedDimensions face.1 = some shape ∧
    Pages.check face.1 98264 = true ∧ Pages.check root.1 98264 = true :=
  Graph.stamp_double face.1 rootUses 98264 dims (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem faceSchedule : Schedule (endRadial 1 9) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 1 9) [1] (jetTarget 40) [root] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=root.1) (t:=Graph.T00.root)
    dimOk.2.2 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_root

theorem compiled : bank = directBank 7782 (leanAtom fam face.1) face.1 := by
  rw [bank,inputsEq,storageEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootPackEq : rootPack = batchLow 1 9 := by
  unfold rootPack
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7782 (group (batchLow 1 9))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 1 9).1/Imin ≤ (1:ℝ)/10^18 := by
  refine low_root_coarse (xs:=[root]) (limit:=1) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
  intro x hx
  rw [List.mem_singleton] at hx
  subst x
  rw [← familyEq,← batchLow_eq]
  exact rateSlice.jetAt (x:=root) paidRoot
    (rhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide) (by decide))
    le_rfl dimOk.1 (by decide +kernel) compiled (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paid : rateSlice cache rate shape 0 106 face.2 = true := faceTicket.down

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem faceResult : (outerAmounts 1 9).2/Imin ≤ (11427:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=11427) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R26


namespace Outer186.R34
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7782 52 128 (fun j => if j=0 then 9753 else 0) Lines1U128.read (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,9753,88511),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 12 2665 (radiusData >>> (lanes*95599))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := keptPrice 1 17 95599 98264 radFactor.val central1

def rr := Rate.ofPack 7782 (group rootPack)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank := evaluateBank 7782 inputs face.1.gates
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache : Cache 7782 bank outs := Cursor.terminalCache (m:=7782) (load:=inputs) face.1 outs terminal

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def rootTicket : PLift (rateSlice cache rr shape 106 53 root.2 = true) := by
  refine ⟨?_⟩
  exact Tick.total
    (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 280 106 6 (3084217) from by decide +kernel)
      (show Tick cache rr shape 280 112 6 (-23363751) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 280 118 6 (26076578) from by decide +kernel)
      (show Tick cache rr shape 280 124 6 (4986249) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 280 130 6 (-4524931) from by decide +kernel)
      (show Tick cache rr shape 280 136 6 (-9100076) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 280 142 6 (-1182319) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 280 148 6 (-1495708) from by decide +kernel)
      (show Tick cache rr shape 280 154 5 (5584262) from by decide +kernel)))))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def faceTicket : PLift (rateSlice cache rate shape 0 106 face.2 = true) := by
  refine ⟨?_⟩
  exact Tick.total
    (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 0 1 (23720615224971372614) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 1 1 (10046285564039893487) from by decide +kernel)
      (show Tick cache rate shape 324 2 1 (1086706008248380852) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 324 3 1 (92939239202407038115) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 4 1 (7467934250447868815) from by decide +kernel)
      (show Tick cache rate shape 324 5 1 (-7126602431222254735) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 6 1 (-97917299526869575251) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 7 1 (-36530342335756851326) from by decide +kernel)
      (show Tick cache rate shape 324 8 1 (230070467408464615542) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 9 1 (-530336453885815302412) from by decide +kernel)
      (show Tick cache rate shape 324 10 1 (50242991002276903268) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 11 1 (181536753869481660757) from by decide +kernel)
      (show Tick cache rate shape 324 12 1 (-17770911842749994562) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 13 1 (-286336353263995718245) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 14 1 (233322806609975139) from by decide +kernel)
      (show Tick cache rate shape 324 15 1 (-563780700356503015076) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 324 16 1 (-350895538380168461993) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 17 1 (521132944092625489668) from by decide +kernel)
      (show Tick cache rate shape 324 18 1 (335875671960968919878) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 19 1 (274276200450894834780) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 20 1 (635757522235658328313) from by decide +kernel)
      (show Tick cache rate shape 324 21 1 (-518868085138096646664) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 22 1 (282889327565756128419) from by decide +kernel)
      (show Tick cache rate shape 324 23 1 (833112406471983053958) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 24 1 (-73452940278420591344) from by decide +kernel)
      (show Tick cache rate shape 324 25 1 (-492966636966147737406) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 26 1 (-199441680861425692218) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 27 1 (-8655940680161063913) from by decide +kernel)
      (show Tick cache rate shape 324 28 1 (111734258149458761300) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 324 29 1 (436206828764006702993) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 30 1 (-214698817551805345426) from by decide +kernel)
      (show Tick cache rate shape 324 31 1 (-647286227703444773546) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 32 1 (398669304983703869246) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 33 1 (746271509950717300525) from by decide +kernel)
      (show Tick cache rate shape 324 34 1 (375947675391260355913) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 35 1 (-367049314589240534150) from by decide +kernel)
      (show Tick cache rate shape 324 36 1 (255746706940606087352) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 37 1 (-354293592575796834793) from by decide +kernel)
      (show Tick cache rate shape 324 38 1 (-311137820253798266052) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 39 1 (-969902980862243989086) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 40 1 (848759920851180331646) from by decide +kernel)
      (show Tick cache rate shape 324 41 1 (281585767310103587586) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 42 1 (-180957012042500225133) from by decide +kernel)
      (show Tick cache rate shape 324 43 1 (-1051552672505428344917) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 44 1 (-1006427030464488712123) from by decide +kernel)
      (show Tick cache rate shape 324 45 1 (249428067061635029239) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 46 1 (221602611455907599252) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 47 1 (107679973773975638393) from by decide +kernel)
      (show Tick cache rate shape 324 48 1 (534574801537762101014) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 49 1 (-159320510199351121528) from by decide +kernel)
      (show Tick cache rate shape 324 50 1 (782595938287304758003) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 51 1 (-394859385008098356657) from by decide +kernel)
      (show Tick cache rate shape 324 52 1 (62212720239400081815) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 53 1 (11222741786688427643) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 54 1 (4692130412832093869) from by decide +kernel)
      (show Tick cache rate shape 324 55 1 (137539347459029791680) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 324 56 1 (64177846674943385555) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 57 1 (-25552099319607973738) from by decide +kernel)
      (show Tick cache rate shape 324 58 1 (-135617873804236312361) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 59 1 (236574272090854793530) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 60 1 (-415896001439823794484) from by decide +kernel)
      (show Tick cache rate shape 324 61 1 (-592827860345963047953) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 62 1 (44182079624733664631) from by decide +kernel)
      (show Tick cache rate shape 324 63 1 (252972817021605670901) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 64 1 (-265025630253777597773) from by decide +kernel)
      (show Tick cache rate shape 324 65 1 (824015252108705963805) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 66 1 (-179057141024686117298) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 67 1 (-56518766208260385527) from by decide +kernel)
      (show Tick cache rate shape 324 68 1 (531933694618438458683) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 324 69 1 (287042597410166511286) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 70 1 (773266755241822003901) from by decide +kernel)
      (show Tick cache rate shape 324 71 1 (425937711828704569212) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 72 1 (-265390766193775875853) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 73 1 (45734306852934870189) from by decide +kernel)
      (show Tick cache rate shape 324 74 1 (-414025468587787556906) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 75 1 (-387321272791041777951) from by decide +kernel)
      (show Tick cache rate shape 324 76 1 (-269547868299123447842) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 77 1 (-338744734143430031918) from by decide +kernel)
      (show Tick cache rate shape 324 78 1 (-492752439250897191605) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 79 1 (-704189481039789051201) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 80 1 (183216602330933144994) from by decide +kernel)
      (show Tick cache rate shape 324 81 1 (413587981570210469603) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 324 82 1 (850983624310537292661) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 83 1 (-1075864076730355912526) from by decide +kernel)
      (show Tick cache rate shape 324 84 1 (241035478785588939064) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 85 1 (-521312356857373879824) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 86 1 (99846080026313977573) from by decide +kernel)
      (show Tick cache rate shape 324 87 1 (14152863300375501490) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 88 1 (405148441035631636191) from by decide +kernel)
      (show Tick cache rate shape 324 89 1 (263815529043149817725) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 90 1 (95954405079142665863) from by decide +kernel)
      (show Tick cache rate shape 324 91 1 (-310977546661144111231) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 92 1 (481700199321287529991) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 93 1 (-140999676025035691083) from by decide +kernel)
      (show Tick cache rate shape 324 94 1 (-846170453872375351759) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 95 1 (953755934323365173974) from by decide +kernel)
      (show Tick cache rate shape 324 96 1 (-185368784925722542762) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 97 1 (-10179537107415269734) from by decide +kernel)
      (show Tick cache rate shape 324 98 1 (464392549652357363849) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 99 1 (-1087967118311181117369) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 100 1 (222994088610207981317) from by decide +kernel)
      (show Tick cache rate shape 324 101 1 (-7265671427029613665) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 102 1 (748748892533637895318) from by decide +kernel)
      (show Tick cache rate shape 324 103 1 (-350504076209637937101) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 104 1 (5005304646362207939) from by decide +kernel)
      (show Tick cache rate shape 324 105 1 (55456594627425630389) from by decide +kernel))))))))
    (by decide +kernel) (by decide +kernel)

theorem step5Eq : step5.val = Low.state qq.val 5 := by
  rw [step5.property,Low.base_eq qq.val,Low.steps_eq]

theorem step10Eq : step10.val = Low.state qq.val 10 := by
  rw [step10.property,step5Eq,Low.steps_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side0Eq : side0.val = DualInput.data 9753 11705 46580 26943616562177828650960331728800148810936497592514037231292339061923 0 := by
  rw [side0.property,tilted.property,tailE.property,step10Eq,qq.property]
  exact Low.finish_eq 9753 11705 46580 26943616562177828650960331728800148810936497592514037231292339061923 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 9753 11705 46580 26943616562177828650960331728800148810936497592514037231292339061923 1 := by
  rw [side1.property,tilted.property,tailE.property,step10Eq,qq.property]
  exact Low.finish_eq 9753 11705 46580 26943616562177828650960331728800148810936497592514037231292339061923 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 9753 11705 46580 26943616562177828650960331728800148810936497592514037231292339061923 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 1 17 :=
  (DualInput.spec (b := 1) (q := 17) (a := 9753) (c := 11705) (t := 46580) (z := 26943616562177828650960331728800148810936497592514037231292339061923)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 1 17 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 1) (q := 17) (a := 9753) (c := 11705) (t := 46580) (z := 26943616562177828650960331728800148810936497592514037231292339061923)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 1 17 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 1 17 40) radiusData := by
  rw [radiusEq]
  exact lowTable (setup.rad40 (by decide))

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem corrEq (k : ℕ) (hk : k≤fam.channels) : corr k = priceCorr (pairCorr radiusData (fam.raw k)) := by
  change k≤1 at hk
  interval_cases k
  · exact corr0.property
  · exact corr1.property

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rateOk : rate.Sound 7782 164
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 1 17 40))) 1) y r) := by
  rw [rate,saved_eq, Lines1U128.read_eq]
  exact jet_rate bounded radialOk corrEq 1 (rounding_ok (by decide +kernel))

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows0Eq : rows0.val = allJet fam atomData 0 := by
  rw [rows0.property,profile0.property]
  exact jet_orders (k:=0) (first:=0) (stop:=98264) bounded 12 (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows1Eq : rows1.val = allJet fam atomData 1 := by
  rw [rows1.property,profile1.property]
  exact jet_orders (k:=1) (first:=9753) (stop:=98264) bounded 12 (by decide +kernel)

theorem storageEq : storage = leanAtom fam ⟨atomData,[],[]⟩ := by
  rw [storage,rows0Eq,rows1Eq,allJet_eq,leanAtom_eq]
theorem inputsEq : inputs = starting 7782 atomData storage := by
  rw [inputs,buffered_eq,source,start_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem dimOk : Graph.packedDimensions face.1 = some shape ∧
    Pages.check face.1 98264 = true ∧ Pages.check root.1 98264 = true :=
  Graph.stamp_double face.1 rootUses 98264 dims (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem faceSchedule : Schedule (endRadial 1 17) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 1 17) [1] (jetTarget 40) [root] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=root.1) (t:=Graph.T00.root)
    dimOk.2.2 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_root

theorem compiled : bank = directBank 7782 (leanAtom fam face.1) face.1 := by
  rw [bank,inputsEq,storageEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootPackEq : rootPack = batchLow 1 17 := by
  unfold rootPack
  rw [kept_eq 1 17 95599 98264 radFactor.val central1 central1_eq]
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7782 (group (batchLow 1 17))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 1 17).1/Imin ≤ (352112119115:ℝ)/10^18 := by
  refine low_root_coarse (xs:=[root]) (limit:=352112119115) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
  intro x hx
  rw [List.mem_singleton] at hx
  subst x
  rw [← familyEq,← batchLow_eq]
  exact rateSlice.jetAt (x:=root) paidRoot
    (rhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide) (by decide))
    le_rfl dimOk.1 (by decide +kernel) compiled (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paid : rateSlice cache rate shape 0 106 face.2 = true := faceTicket.down

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem faceResult : (outerAmounts 1 17).2/Imin ≤ (57993623042:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=57993623042) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R34
