import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R06
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.PriceTables
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.JetData
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R21
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R29
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R37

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

Certified prices and their integral bounds for rows 6, 21, 29, 37.
-/


namespace Outer186.R06
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7618 56 128 (fun j => if j=0 then 16854 else 0) Lines0U128.read (saved factors [
  ⟨(0,0,95639),source0⟩,
  ⟨(1,16854,78785),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 13 6442 (radiusData >>> (lanes*89197))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := keptPrice 0 6 89197 95639 radFactor.val central0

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
      (show Tick cache rr shape 282 106 6 (11550539) from by decide +kernel)
      (show Tick cache rr shape 282 112 6 (-39569182) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 282 118 6 (33793555) from by decide +kernel)
      (show Tick cache rr shape 282 124 6 (11284393) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 282 130 6 (-17259842) from by decide +kernel)
      (show Tick cache rr shape 282 136 6 (-2001157) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 282 142 6 (-1080419) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 282 148 6 (85840) from by decide +kernel)
      (show Tick cache rr shape 282 154 5 (3319179) from by decide +kernel)))))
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
      (show Tick cache rate shape 328 0 1 (42210269427397666517) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 1 1 (16793268117601571296) from by decide +kernel)
      (show Tick cache rate shape 328 2 1 (-9848119838416094988) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 328 3 1 (74116309856051332876) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 4 1 (192390981146528353) from by decide +kernel)
      (show Tick cache rate shape 328 5 1 (45109108610672563093) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 6 1 (27914076054965427753) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 7 1 (-99438660382539756332) from by decide +kernel)
      (show Tick cache rate shape 328 8 1 (98399928243100995217) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 9 1 (-148365553499779388336) from by decide +kernel)
      (show Tick cache rate shape 328 10 1 (-11072363398425181184) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 11 1 (-103164147971662995529) from by decide +kernel)
      (show Tick cache rate shape 328 12 1 (3859261744315010408) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 13 1 (-247606954963733903538) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 14 1 (8284779654949712393) from by decide +kernel)
      (show Tick cache rate shape 328 15 1 (-254132898326791293376) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 328 16 1 (-111616718185887517899) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 17 1 (489133006325755594069) from by decide +kernel)
      (show Tick cache rate shape 328 18 1 (246098082369098359869) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 19 1 (111875249169107620039) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 20 1 (267488896096656946674) from by decide +kernel)
      (show Tick cache rate shape 328 21 1 (-167548130913435606584) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 22 1 (259427034165449086122) from by decide +kernel)
      (show Tick cache rate shape 328 23 1 (383430245303057743304) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 24 1 (-198134016812436854296) from by decide +kernel)
      (show Tick cache rate shape 328 25 1 (-309643559228055527594) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 26 1 (-92052116038745523862) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 27 1 (45586706363573037601) from by decide +kernel)
      (show Tick cache rate shape 328 28 1 (67570985858513862570) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 328 29 1 (102615495330559883573) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 30 1 (-325441653597551070014) from by decide +kernel)
      (show Tick cache rate shape 328 31 1 (-531957926174645636288) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 32 1 (174448830393940712990) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 33 1 (426842637573963617210) from by decide +kernel)
      (show Tick cache rate shape 328 34 1 (281319293411145214766) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 35 1 (-133608639551531423349) from by decide +kernel)
      (show Tick cache rate shape 328 36 1 (142623040150060180964) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 37 1 (-138016535107995932411) from by decide +kernel)
      (show Tick cache rate shape 328 38 1 (-154437705721626424632) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 39 1 (-289551454138150394807) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 40 1 (565394929846471209708) from by decide +kernel)
      (show Tick cache rate shape 328 41 1 (74249325456288687380) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 42 1 (-126641825647910869661) from by decide +kernel)
      (show Tick cache rate shape 328 43 1 (-496738862471560825135) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 44 1 (-606480123316006497060) from by decide +kernel)
      (show Tick cache rate shape 328 45 1 (120125200483026266883) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 46 1 (140007398701463277680) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 47 1 (38734758396589447368) from by decide +kernel)
      (show Tick cache rate shape 328 48 1 (222824701809017190228) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 49 1 (-61379858691764738036) from by decide +kernel)
      (show Tick cache rate shape 328 50 1 (378621889288019517288) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 51 1 (-186212612312709313405) from by decide +kernel)
      (show Tick cache rate shape 328 52 1 (26709122833115261926) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 53 1 (1834812435363567929) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 54 1 (-9688618201192626284) from by decide +kernel)
      (show Tick cache rate shape 328 55 1 (144059676596140731775) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 328 56 1 (21687115867180484857) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 57 1 (-28558379323523973653) from by decide +kernel)
      (show Tick cache rate shape 328 58 1 (-51369887401490575410) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 59 1 (93040678544580996746) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 60 1 (-191443687894707866216) from by decide +kernel)
      (show Tick cache rate shape 328 61 1 (-214559005851586434312) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 62 1 (-47025171419623645692) from by decide +kernel)
      (show Tick cache rate shape 328 63 1 (84619135350968671937) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 64 1 (-110596863012752169342) from by decide +kernel)
      (show Tick cache rate shape 328 65 1 (352747288562974361582) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 66 1 (-67326297240606549314) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 67 1 (66721029839143869050) from by decide +kernel)
      (show Tick cache rate shape 328 68 1 (341301827161558684679) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 328 69 1 (62050238502480905916) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 70 1 (433618396696457756003) from by decide +kernel)
      (show Tick cache rate shape 328 71 1 (162179781194499871280) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 72 1 (-107249054218006597936) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 73 1 (8174473431857092547) from by decide +kernel)
      (show Tick cache rate shape 328 74 1 (-361769300563432885175) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 75 1 (-264887896975913101887) from by decide +kernel)
      (show Tick cache rate shape 328 76 1 (-111267654117751987092) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 77 1 (-111758608502411321383) from by decide +kernel)
      (show Tick cache rate shape 328 78 1 (-253374245322439224280) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 79 1 (-355549117956189513492) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 80 1 (89232308778611422158) from by decide +kernel)
      (show Tick cache rate shape 328 81 1 (317360002899207720205) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 328 82 1 (394902616250587729355) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 83 1 (-433886232441828213610) from by decide +kernel)
      (show Tick cache rate shape 328 84 1 (83002362816654433385) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 85 1 (-382492264669087505035) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 86 1 (72983774720133676706) from by decide +kernel)
      (show Tick cache rate shape 328 87 1 (17090727165896680664) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 88 1 (281041182577436653311) from by decide +kernel)
      (show Tick cache rate shape 328 89 1 (129563921798714798808) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 90 1 (32325708580708400101) from by decide +kernel)
      (show Tick cache rate shape 328 91 1 (-131964456776860291471) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 92 1 (184461676380194565593) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 93 1 (-48422780694607563210) from by decide +kernel)
      (show Tick cache rate shape 328 94 1 (-531625275050717485329) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 95 1 (558912646988727015211) from by decide +kernel)
      (show Tick cache rate shape 328 96 1 (-99318778903927971254) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 97 1 (-11362482460236303855) from by decide +kernel)
      (show Tick cache rate shape 328 98 1 (264816211898989168630) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 99 1 (-563979410948340420282) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 100 1 (102197959131186550477) from by decide +kernel)
      (show Tick cache rate shape 328 101 1 (-557942945896027948) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 102 1 (351818348895956644741) from by decide +kernel)
      (show Tick cache rate shape 328 103 1 (-145397213101124643897) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 104 1 (3043217749810999513) from by decide +kernel)
      (show Tick cache rate shape 328 105 1 (19978687658502294587) from by decide +kernel))))))))
    (by decide +kernel) (by decide +kernel)

theorem step5Eq : step5.val = Low.state qq.val 5 := by
  rw [step5.property,Low.base_eq qq.val,Low.steps_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side0Eq : side0.val = DualInput.data 16854 20226 49152 26950491189901335549046833735682125504995518903771508741645630785534 0 := by
  rw [side0.property,tilted.property,tailE.property,step5Eq,qq.property]
  exact Low.finish_eq 16854 20226 49152 26950491189901335549046833735682125504995518903771508741645630785534 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 16854 20226 49152 26950491189901335549046833735682125504995518903771508741645630785534 1 := by
  rw [side1.property,tilted.property,tailE.property,step5Eq,qq.property]
  exact Low.finish_eq 16854 20226 49152 26950491189901335549046833735682125504995518903771508741645630785534 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 16854 20226 49152 26950491189901335549046833735682125504995518903771508741645630785534 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 0 6 :=
  (DualInput.spec (b := 0) (q := 6) (a := 16854) (c := 20226) (t := 49152) (z := 26950491189901335549046833735682125504995518903771508741645630785534)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 0 6 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 0) (q := 6) (a := 16854) (c := 20226) (t := 49152) (z := 26950491189901335549046833735682125504995518903771508741645630785534)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 0 6 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 0 6 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 0 6 40))) 0) y r) := by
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
  exact jet_orders (k:=1) (first:=16854) (stop:=95639) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 0 6) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 0 6) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 0 6 := by
  unfold rootPack
  rw [kept_eq 0 6 89197 95639 radFactor.val central0 central0_eq]
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7618 (group (batchLow 0 6))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 0 6).1/Imin ≤ (2682803914309:ℝ)/10^18 := by
  refine low_root_coarse (xs:=[root]) (limit:=2682803914309) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 0 6).2/Imin ≤ (980771899210:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=980771899210) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R06


namespace Outer186.R21
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7782 58 170 (fun _ => 0) (linesOf table 1 170) (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,50,98214),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 7 98 (radiusData >>> (lanes*98166))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := lowPrice 1 4 98166 98264 radFactor.val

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
      (show Tick cache rate shape 300 0 1 (12610994780189111) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 300 1 1 (267296791848632) from by decide +kernel)
      (show Tick cache rate shape 300 2 1 (20544821700247) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 300 3 1 (63197407599763) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 300 4 1 (1674425528450) from by decide +kernel)
      (show Tick cache rate shape 300 5 1 (1259108445058) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 300 6 1 (1162757039052) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 300 7 1 (130660298252) from by decide +kernel)
      (show Tick cache rate shape 300 8 1 (253289097546) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 300 9 1 (17531618943) from by decide +kernel)
      (show Tick cache rate shape 300 10 1 (979675933) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 300 11 1 (239651600644) from by decide +kernel)
      (show Tick cache rate shape 300 12 1 (5954122851985) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 300 13 1 (15057187839917) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 300 14 1 (73334194332793) from by decide +kernel)
      (show Tick cache rate shape 300 15 1 (20672842400) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 300 16 1 (99768728191) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 300 17 1 (604803636070) from by decide +kernel)
      (show Tick cache rate shape 300 18 1 (515771506521) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 300 19 1 (9662536223) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 300 20 1 (91645570704) from by decide +kernel)
      (show Tick cache rate shape 300 21 1 (544527287555) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 300 22 1 (3821117253335) from by decide +kernel)
      (show Tick cache rate shape 300 23 1 (21304353164) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 300 24 1 (60775454229) from by decide +kernel)
      (show Tick cache rate shape 300 25 1 (794148150142) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 300 26 1 (11938374664) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 300 27 1 (75028702528) from by decide +kernel)
      (show Tick cache rate shape 300 28 1 (59671695977) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 300 29 1 (320654856) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 300 30 1 (745562584) from by decide +kernel)
      (show Tick cache rate shape 300 31 1 (74975104) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 300 32 1 (14578441727) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 300 33 1 (68820655353) from by decide +kernel)
      (show Tick cache rate shape 300 34 1 (373718244920) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 300 35 1 (32287220743) from by decide +kernel)
      (show Tick cache rate shape 300 36 1 (166659270132) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 300 37 1 (231846999) from by decide +kernel)
      (show Tick cache rate shape 300 38 1 (385559523) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 300 39 1 (48682049597) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 300 40 1 (276427999125) from by decide +kernel)
      (show Tick cache rate shape 300 41 1 (1251718161) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 300 42 1 (5723874589) from by decide +kernel)
      (show Tick cache rate shape 300 43 1 (8900672032) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 300 44 1 (40769770802) from by decide +kernel)
      (show Tick cache rate shape 300 45 1 (12004707468) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 300 46 1 (55019852050) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 300 47 1 (12757949070) from by decide +kernel)
      (show Tick cache rate shape 300 48 1 (18085971102) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 300 49 1 (537273113) from by decide +kernel)
      (show Tick cache rate shape 300 50 1 (57108892738) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 300 51 1 (6777499336) from by decide +kernel)
      (show Tick cache rate shape 300 52 1 (11167900764) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 300 53 1 (440940286943512153) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 300 54 1 (9317826939711575) from by decide +kernel)
      (show Tick cache rate shape 300 55 1 (2198854430316471) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 300 56 1 (43420869967787) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 300 57 1 (40120744814539) from by decide +kernel)
      (show Tick cache rate shape 300 58 1 (4317971873471) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 300 59 1 (1753459017366) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 300 60 1 (422453930089) from by decide +kernel)
      (show Tick cache rate shape 300 61 1 (530508691786) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 300 62 1 (28791522532) from by decide +kernel)
      (show Tick cache rate shape 300 63 1 (153184883047) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 300 64 1 (3418931057315) from by decide +kernel)
      (show Tick cache rate shape 300 65 1 (724820684520) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 300 66 1 (403786504335) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 300 67 1 (8296966325184) from by decide +kernel)
      (show Tick cache rate shape 300 68 1 (3139657511629) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 300 69 1 (6605445213) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 300 70 1 (20829638789327) from by decide +kernel)
      (show Tick cache rate shape 300 71 1 (493487866464) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 300 72 1 (2092532024636) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 300 73 1 (2572409889042) from by decide +kernel)
      (show Tick cache rate shape 300 74 1 (522176936204813) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 300 75 1 (18748304439195) from by decide +kernel)
      (show Tick cache rate shape 300 76 1 (1100431606255) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 300 77 1 (3466757538) from by decide +kernel)
      (show Tick cache rate shape 300 78 1 (26145396850) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 300 79 1 (1667137523954) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 300 80 1 (42785047195) from by decide +kernel)
      (show Tick cache rate shape 300 81 1 (17753785202171) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 300 82 1 (2358785262606) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 300 83 1 (304858446237) from by decide +kernel)
      (show Tick cache rate shape 300 84 1 (409694738590) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 300 85 1 (27386882019311) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 300 86 1 (2046878620619) from by decide +kernel)
      (show Tick cache rate shape 300 87 1 (2545200579137506) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 300 88 1 (132048700017545) from by decide +kernel)
      (show Tick cache rate shape 300 89 1 (5722774097607) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 300 90 1 (431108469776) from by decide +kernel)
      (show Tick cache rate shape 300 91 1 (13310306837) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 300 92 1 (617869456400) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 300 93 1 (18256710661) from by decide +kernel)
      (show Tick cache rate shape 300 94 1 (2589636942) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 300 95 1 (9501573120268) from by decide +kernel)
      (show Tick cache rate shape 300 96 1 (197258205736) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 300 97 1 (713665533082019) from by decide +kernel)
      (show Tick cache rate shape 300 98 1 (12853575803992) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 300 99 1 (1401777099630) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 300 100 1 (1884461651270) from by decide +kernel)
      (show Tick cache rate shape 300 101 1 (205932729891998) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 300 102 1 (1956344248382) from by decide +kernel)
      (show Tick cache rate shape 300 103 1 (232206068195) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 300 104 1 (57889793011778) from by decide +kernel)
      (show Tick cache rate shape 300 105 1 (381186709189) from by decide +kernel))))))))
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
theorem side0Eq : side0.val = DualInput.data 50 102 46580 25157934167387202399698048988316497649632034123039722407905740776462 0 := by
  rw [side0.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 50 102 46580 25157934167387202399698048988316497649632034123039722407905740776462 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 50 102 46580 25157934167387202399698048988316497649632034123039722407905740776462 1 := by
  rw [side1.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 50 102 46580 25157934167387202399698048988316497649632034123039722407905740776462 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 50 102 46580 25157934167387202399698048988316497649632034123039722407905740776462 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 1 4 :=
  (DualInput.spec (b := 1) (q := 4) (a := 50) (c := 102) (t := 46580) (z := 25157934167387202399698048988316497649632034123039722407905740776462)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 1 4 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 1) (q := 4) (a := 50) (c := 102) (t := 46580) (z := 25157934167387202399698048988316497649632034123039722407905740776462)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 1 4 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 1 4 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 1 4 40))) 1) y r) := by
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
  exact jet_orders (k:=1) (first:=50) (stop:=98264) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 1 4) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 1 4) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 1 4 := by
  unfold rootPack
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7782 (group (batchLow 1 4))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 1 4).1/Imin ≤ (1:ℝ)/10^18 := by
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
theorem faceResult : (outerAmounts 1 4).2/Imin ≤ (3334:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=3334) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R21


namespace Outer186.R29
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7782 53 135 (fun _ => 0) (linesOf table 1 135) (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,3175,95089),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 12 2665 (radiusData >>> (lanes*95599))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := keptPrice 1 12 95599 98264 radFactor.val central1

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
      (show Tick cache rr shape 265 106 6 (1325095) from by decide +kernel)
      (show Tick cache rr shape 265 112 6 (-10509055) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 265 118 6 (11360836) from by decide +kernel)
      (show Tick cache rr shape 265 124 6 (2669152) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 265 130 6 (-1375959) from by decide +kernel)
      (show Tick cache rr shape 265 136 6 (-4695245) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 265 142 6 (-714605) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 265 148 6 (-697314) from by decide +kernel)
      (show Tick cache rr shape 265 154 5 (2679522) from by decide +kernel)))))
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
      (show Tick cache rate shape 308 0 1 (8327098655676388776) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 308 1 1 (4129509867074862086) from by decide +kernel)
      (show Tick cache rate shape 308 2 1 (527984774836118953) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 308 3 1 (62318445246475426683) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 308 4 1 (6022371914874993374) from by decide +kernel)
      (show Tick cache rate shape 308 5 1 (-3779131648341987238) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 308 6 1 (-74672426161727252346) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 308 7 1 (-7922928668188472864) from by decide +kernel)
      (show Tick cache rate shape 308 8 1 (229750187190514833632) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 308 9 1 (-543176016376098934582) from by decide +kernel)
      (show Tick cache rate shape 308 10 1 (25398480448246700144) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 308 11 1 (130842944532595998267) from by decide +kernel)
      (show Tick cache rate shape 308 12 1 (-14045582120343555560) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 308 13 1 (-185790805341182583608) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 308 14 1 (2062300837832331037) from by decide +kernel)
      (show Tick cache rate shape 308 15 1 (-535313416391166720724) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 308 16 1 (-334516935349230293353) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 308 17 1 (359152969981310473059) from by decide +kernel)
      (show Tick cache rate shape 308 18 1 (220834729150111969140) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 308 19 1 (290809374640725725507) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 308 20 1 (592664996388158096708) from by decide +kernel)
      (show Tick cache rate shape 308 21 1 (-395456869276805756975) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 308 22 1 (184805580609532824525) from by decide +kernel)
      (show Tick cache rate shape 308 23 1 (761987224180509814420) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 308 24 1 (-8861362470958348804) from by decide +kernel)
      (show Tick cache rate shape 308 25 1 (-332199375255915728043) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 308 26 1 (-216468439066967916683) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 308 27 1 (-23666800232898227688) from by decide +kernel)
      (show Tick cache rate shape 308 28 1 (82545089017564761186) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 308 29 1 (489614211442405568304) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 308 30 1 (-90324536782305134021) from by decide +kernel)
      (show Tick cache rate shape 308 31 1 (-425124661422739570712) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 308 32 1 (345428476404870143439) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 308 33 1 (561538699690933492670) from by decide +kernel)
      (show Tick cache rate shape 308 34 1 (252470480515653143943) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 308 35 1 (-404608383079180527288) from by decide +kernel)
      (show Tick cache rate shape 308 36 1 (196160010174431716803) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 308 37 1 (-343002499470239593119) from by decide +kernel)
      (show Tick cache rate shape 308 38 1 (-256180173060731464101) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 308 39 1 (-927858481404376969091) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 308 40 1 (585369045866637406005) from by decide +kernel)
      (show Tick cache rate shape 308 41 1 (314023064292257419997) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 308 42 1 (-140656784261432461815) from by decide +kernel)
      (show Tick cache rate shape 308 43 1 (-903115390249916349772) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 308 44 1 (-737234164482311358708) from by decide +kernel)
      (show Tick cache rate shape 308 45 1 (251115747649342870907) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 308 46 1 (187504159370348754979) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 308 47 1 (113366748606070949634) from by decide +kernel)
      (show Tick cache rate shape 308 48 1 (511806476287117013174) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 308 49 1 (-174682448417615410899) from by decide +kernel)
      (show Tick cache rate shape 308 50 1 (655781209610358682538) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 308 51 1 (-390524338326723052345) from by decide +kernel)
      (show Tick cache rate shape 308 52 1 (70310010092003849427) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 308 53 1 (23087148187786495748) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 308 54 1 (2647961616562600106) from by decide +kernel)
      (show Tick cache rate shape 308 55 1 (235537493329918271298) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 308 56 1 (67715986540539278921) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 308 57 1 (-84337979640240180885) from by decide +kernel)
      (show Tick cache rate shape 308 58 1 (-139032187043312510122) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 308 59 1 (495534707555998261076) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 308 60 1 (-1028144690613660363225) from by decide +kernel)
      (show Tick cache rate shape 308 61 1 (-1149100422539472718079) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 308 62 1 (7343547393166871609) from by decide +kernel)
      (show Tick cache rate shape 308 63 1 (554816247711849756935) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 308 64 1 (-608847530199534831788) from by decide +kernel)
      (show Tick cache rate shape 308 65 1 (1619119750939857126143) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 308 66 1 (-400644733013460894287) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 308 67 1 (65855002242597094896) from by decide +kernel)
      (show Tick cache rate shape 308 68 1 (1202226283458295347980) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 308 69 1 (775992269258335555924) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 308 70 1 (1199912382827911959890) from by decide +kernel)
      (show Tick cache rate shape 308 71 1 (768355528601064081740) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 308 72 1 (-272153975823014350244) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 308 73 1 (19883650055874980829) from by decide +kernel)
      (show Tick cache rate shape 308 74 1 (-666659722194792005302) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 308 75 1 (-799005199553052672564) from by decide +kernel)
      (show Tick cache rate shape 308 76 1 (-678775987111730828500) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 308 77 1 (-678268652983148172984) from by decide +kernel)
      (show Tick cache rate shape 308 78 1 (-603491648676964571448) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 308 79 1 (-1661334302218957933779) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 308 80 1 (501789729632161366960) from by decide +kernel)
      (show Tick cache rate shape 308 81 1 (671873204383343931097) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 308 82 1 (1410620055949469565108) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 308 83 1 (-1955303909427341095068) from by decide +kernel)
      (show Tick cache rate shape 308 84 1 (484439075608796176327) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 308 85 1 (-886556069365230055359) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 308 86 1 (187467135150858098667) from by decide +kernel)
      (show Tick cache rate shape 308 87 1 (23782454894212147882) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 308 88 1 (627638638502607170208) from by decide +kernel)
      (show Tick cache rate shape 308 89 1 (465521711471028460875) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 308 90 1 (207538282020925584235) from by decide +kernel)
      (show Tick cache rate shape 308 91 1 (-565463456079987189372) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 308 92 1 (981928001047606500030) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 308 93 1 (-310368278509009331868) from by decide +kernel)
      (show Tick cache rate shape 308 94 1 (-1309260457083814979603) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 308 95 1 (1549180686391700021632) from by decide +kernel)
      (show Tick cache rate shape 308 96 1 (-325849611325553027578) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 308 97 1 (-14741267941956757677) from by decide +kernel)
      (show Tick cache rate shape 308 98 1 (721525380922592707421) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 308 99 1 (-1807569100558447443413) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 308 100 1 (404781412607647007899) from by decide +kernel)
      (show Tick cache rate shape 308 101 1 (-16791050202413721164) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 308 102 1 (1383388320717278606772) from by decide +kernel)
      (show Tick cache rate shape 308 103 1 (-727549080069728172150) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 308 104 1 (10586498041683177063) from by decide +kernel)
      (show Tick cache rate shape 308 105 1 (122834555772457390980) from by decide +kernel))))))))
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

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side0Eq : side0.val = DualInput.data 3175 4704 46580 26919855324033127134439199557631013364432928785038131643842424894721 0 := by
  rw [side0.property,tilted.property,tailE.property,step30Eq,qq.property]
  exact Low.finish_eq 3175 4704 46580 26919855324033127134439199557631013364432928785038131643842424894721 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 3175 4704 46580 26919855324033127134439199557631013364432928785038131643842424894721 1 := by
  rw [side1.property,tilted.property,tailE.property,step30Eq,qq.property]
  exact Low.finish_eq 3175 4704 46580 26919855324033127134439199557631013364432928785038131643842424894721 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 3175 4704 46580 26919855324033127134439199557631013364432928785038131643842424894721 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 1 12 :=
  (DualInput.spec (b := 1) (q := 12) (a := 3175) (c := 4704) (t := 46580) (z := 26919855324033127134439199557631013364432928785038131643842424894721)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 1 12 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 1) (q := 12) (a := 3175) (c := 4704) (t := 46580) (z := 26919855324033127134439199557631013364432928785038131643842424894721)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 1 12 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 1 12 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 1 12 40))) 1) y r) := by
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
  exact jet_orders (k:=1) (first:=3175) (stop:=98264) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 1 12) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 1 12) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 1 12 := by
  unfold rootPack
  rw [kept_eq 1 12 95599 98264 radFactor.val central1 central1_eq]
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7782 (group (batchLow 1 12))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 1 12).1/Imin ≤ (7065761:ℝ)/10^18 := by
  refine low_root_coarse (xs:=[root]) (limit:=7065761) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 1 12).2/Imin ≤ (1054524:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=1054524) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R29


namespace Outer186.R37
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7782 51 128 (fun j => if j=0 then 16854 else 0) Lines1U128.read (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,16854,81410),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 12 2665 (radiusData >>> (lanes*95599))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := keptPrice 1 20 95599 98264 radFactor.val central1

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
      (show Tick cache rr shape 285 106 6 (5201272) from by decide +kernel)
      (show Tick cache rr shape 285 112 6 (-39054868) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 285 118 6 (44138255) from by decide +kernel)
      (show Tick cache rr shape 285 124 6 (7648142) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 285 130 6 (-8230152) from by decide +kernel)
      (show Tick cache rr shape 285 136 6 (-14575084) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 285 142 6 (-1912212) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 285 148 6 (-2473930) from by decide +kernel)
      (show Tick cache rr shape 285 154 5 (9341593) from by decide +kernel)))))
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
      (show Tick cache rate shape 330 0 1 (27924309085957312781) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 1 1 (9121911613288764666) from by decide +kernel)
      (show Tick cache rate shape 330 2 1 (-7315107747399221256) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 3 1 (79782401507801947796) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 4 1 (826572751970341504) from by decide +kernel)
      (show Tick cache rate shape 330 5 1 (9043435577340411361) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 6 1 (-19112300272461067211) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 7 1 (-49484704652651415810) from by decide +kernel)
      (show Tick cache rate shape 330 8 1 (107085897667352972634) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 9 1 (-226701068904567755010) from by decide +kernel)
      (show Tick cache rate shape 330 10 1 (5298527733248666452) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 11 1 (45468312121985458096) from by decide +kernel)
      (show Tick cache rate shape 330 12 1 (2498405468972857685) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 13 1 (-241156291688876993351) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 14 1 (6577653059541362329) from by decide +kernel)
      (show Tick cache rate shape 330 15 1 (-277058660718815036813) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 16 1 (-144738309607616372834) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 17 1 (400950074762444878346) from by decide +kernel)
      (show Tick cache rate shape 330 18 1 (241076424481103849086) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 19 1 (137308769123907685047) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 20 1 (277438985621270552363) from by decide +kernel)
      (show Tick cache rate shape 330 21 1 (-278274260610993866873) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 22 1 (227621550611996291734) from by decide +kernel)
      (show Tick cache rate shape 330 23 1 (415209421467887416542) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 24 1 (-124664079408161017630) from by decide +kernel)
      (show Tick cache rate shape 330 25 1 (-325083209681861744593) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 26 1 (-98725260162950308174) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 27 1 (46507801017397631993) from by decide +kernel)
      (show Tick cache rate shape 330 28 1 (68199123289315863736) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 29 1 (171376566316390138625) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 30 1 (-220848163113654425628) from by decide +kernel)
      (show Tick cache rate shape 330 31 1 (-474314410218698496606) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 32 1 (200410630942312736241) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 33 1 (437771906684421485326) from by decide +kernel)
      (show Tick cache rate shape 330 34 1 (255302558192903835869) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 35 1 (-135593256407055875088) from by decide +kernel)
      (show Tick cache rate shape 330 36 1 (175898423913100962626) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 37 1 (-186801310937311016005) from by decide +kernel)
      (show Tick cache rate shape 330 38 1 (-197240019138510241922) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 39 1 (-413524574249049476210) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 40 1 (557994223932126887585) from by decide +kernel)
      (show Tick cache rate shape 330 41 1 (82503256719153400344) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 42 1 (-129374566548534066317) from by decide +kernel)
      (show Tick cache rate shape 330 43 1 (-549875197153595591695) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 44 1 (-608943158590360517790) from by decide +kernel)
      (show Tick cache rate shape 330 45 1 (139500843091072522534) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 46 1 (147678747237836623532) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 47 1 (51704575910431667468) from by decide +kernel)
      (show Tick cache rate shape 330 48 1 (278399387252102351629) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 49 1 (-79411151191746851041) from by decide +kernel)
      (show Tick cache rate shape 330 50 1 (411808249540406440085) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 51 1 (-206505658366977652485) from by decide +kernel)
      (show Tick cache rate shape 330 52 1 (32325695562185746835) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 53 1 (1680474011829871836) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 54 1 (-5018860228799795096) from by decide +kernel)
      (show Tick cache rate shape 330 55 1 (94989530937578363637) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 56 1 (43189448538662114278) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 57 1 (12390576661584175611) from by decide +kernel)
      (show Tick cache rate shape 330 58 1 (-89599287195919121436) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 59 1 (80922483622227482987) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 60 1 (-100067451117453685053) from by decide +kernel)
      (show Tick cache rate shape 330 61 1 (-208313289396323745677) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 62 1 (-11486157425372353192) from by decide +kernel)
      (show Tick cache rate shape 330 63 1 (69772166342869127387) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 64 1 (-74963580424259985127) from by decide +kernel)
      (show Tick cache rate shape 330 65 1 (302519880838405815295) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 66 1 (-54911311778272273846) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 67 1 (-67697611319947981255) from by decide +kernel)
      (show Tick cache rate shape 330 68 1 (216960158743506422057) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 69 1 (30452287865823631199) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 70 1 (412962980577269900224) from by decide +kernel)
      (show Tick cache rate shape 330 71 1 (151850869542725122410) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 72 1 (-158529526935761582280) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 73 1 (25732993023695171788) from by decide +kernel)
      (show Tick cache rate shape 330 74 1 (-258859412745051417802) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 75 1 (-132898947559910143157) from by decide +kernel)
      (show Tick cache rate shape 330 76 1 (-76103017370408732769) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 77 1 (-90557892091454445549) from by decide +kernel)
      (show Tick cache rate shape 330 78 1 (-293208606233396426639) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 79 1 (-203813049284525295227) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 80 1 (47038609568166391578) from by decide +kernel)
      (show Tick cache rate shape 330 81 1 (238677053765220851616) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 82 1 (364220353103857208309) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 83 1 (-395824511149663345509) from by decide +kernel)
      (show Tick cache rate shape 330 84 1 (73087306514983651115) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 85 1 (-278851464452222130096) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 86 1 (50433690616377363747) from by decide +kernel)
      (show Tick cache rate shape 330 87 1 (12521715857146529368) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 88 1 (231858352755619168152) from by decide +kernel)
      (show Tick cache rate shape 330 89 1 (99140316675740673785) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 90 1 (24014296746844207262) from by decide +kernel)
      (show Tick cache rate shape 330 91 1 (-105096857555245002547) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 92 1 (144909770113980682595) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 93 1 (-38285184943807506189) from by decide +kernel)
      (show Tick cache rate shape 330 94 1 (-457178386354280235939) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 95 1 (465249214455447653879) from by decide +kernel)
      (show Tick cache rate shape 330 96 1 (-81055795475414373184) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 97 1 (-8461874613273275402) from by decide +kernel)
      (show Tick cache rate shape 330 98 1 (236869720715220135118) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 99 1 (-492508037831021640317) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 100 1 (87854007856278196078) from by decide +kernel)
      (show Tick cache rate shape 330 101 1 (-2885035189459438221) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 102 1 (295010108329740134691) from by decide +kernel)
      (show Tick cache rate shape 330 103 1 (-117593480154670747652) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 104 1 (3097613139292236868) from by decide +kernel)
      (show Tick cache rate shape 330 105 1 (17070261203810557206) from by decide +kernel))))))))
    (by decide +kernel) (by decide +kernel)

theorem step5Eq : step5.val = Low.state qq.val 5 := by
  rw [step5.property,Low.base_eq qq.val,Low.steps_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side0Eq : side0.val = DualInput.data 16854 18258 46580 26949345296816997826729770953277919741452970728733746502652080568539 0 := by
  rw [side0.property,tilted.property,tailE.property,step5Eq,qq.property]
  exact Low.finish_eq 16854 18258 46580 26949345296816997826729770953277919741452970728733746502652080568539 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 16854 18258 46580 26949345296816997826729770953277919741452970728733746502652080568539 1 := by
  rw [side1.property,tilted.property,tailE.property,step5Eq,qq.property]
  exact Low.finish_eq 16854 18258 46580 26949345296816997826729770953277919741452970728733746502652080568539 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 16854 18258 46580 26949345296816997826729770953277919741452970728733746502652080568539 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 1 20 :=
  (DualInput.spec (b := 1) (q := 20) (a := 16854) (c := 18258) (t := 46580) (z := 26949345296816997826729770953277919741452970728733746502652080568539)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 1 20 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 1) (q := 20) (a := 16854) (c := 18258) (t := 46580) (z := 26949345296816997826729770953277919741452970728733746502652080568539)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 1 20 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 1 20 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 1 20 40))) 1) y r) := by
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
  exact jet_orders (k:=1) (first:=16854) (stop:=98264) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 1 20) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 1 20) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 1 20 := by
  unfold rootPack
  rw [kept_eq 1 20 95599 98264 radFactor.val central1 central1_eq]
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7782 (group (batchLow 1 20))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 1 20).1/Imin ≤ (14498518468563:ℝ)/10^18 := by
  refine low_root_coarse (xs:=[root]) (limit:=14498518468563) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 1 20).2/Imin ≤ (2872865686933:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=2872865686933) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R37
