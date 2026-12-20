import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R01Core
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.PriceTables
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R09Core
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.JetData
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R24Core
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R32Core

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

Certified prices and their integral bounds for rows 1, 9, 24, 32.
-/


namespace Outer186.R01
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7618 63 135 (fun _ => 0) (linesOf table 0 135) (saved factors [
  ⟨(0,0,95639),source0⟩,
  ⟨(1,3497,92142),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 11 2032 (radiusData >>> (lanes*93607))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := lowPrice 0 1 93607 95639 radFactor.val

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
      (show Tick cache rr shape 252 106 6 (6412503) from by decide +kernel)
      (show Tick cache rr shape 252 112 6 (-28510155) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 252 118 6 (29193779) from by decide +kernel)
      (show Tick cache rr shape 252 124 6 (3005673) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 252 130 6 (-9633507) from by decide +kernel)
      (show Tick cache rr shape 252 136 6 (-2653127) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 252 142 6 (-174596) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 252 148 6 (-639812) from by decide +kernel)
      (show Tick cache rr shape 252 154 5 (3111625) from by decide +kernel)))))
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
      (show Tick cache rate shape 298 0 1 (5567012411052397866) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 1 1 (3533109578294178631) from by decide +kernel)
      (show Tick cache rate shape 298 2 1 (1906850677855662088) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 298 3 1 (34369366382766261112) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 4 1 (4562308657995970040) from by decide +kernel)
      (show Tick cache rate shape 298 5 1 (-9571330187183376216) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 6 1 (-55746736068292676138) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 7 1 (4768141020531472522) from by decide +kernel)
      (show Tick cache rate shape 298 8 1 (156498151525682293980) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 9 1 (-383049060444935841470) from by decide +kernel)
      (show Tick cache rate shape 298 10 1 (16610325081528993252) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 298 11 1 (106944871097162366414) from by decide +kernel)
      (show Tick cache rate shape 298 12 1 (-11491058358663463232) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 13 1 (-104569540612812208907) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 14 1 (-285197051775771063) from by decide +kernel)
      (show Tick cache rate shape 298 15 1 (-364652915731418037633) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 298 16 1 (-237798085199122706251) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 17 1 (210166057439469846924) from by decide +kernel)
      (show Tick cache rate shape 298 18 1 (135120742571051844134) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 19 1 (205033714790209187899) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 20 1 (416883497243935583605) from by decide +kernel)
      (show Tick cache rate shape 298 21 1 (-273231857936832864433) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 22 1 (107456729132395933905) from by decide +kernel)
      (show Tick cache rate shape 298 23 1 (523068651736980277077) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 298 24 1 (16292782632395881583) from by decide +kernel)
      (show Tick cache rate shape 298 25 1 (-212729669395409724324) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 26 1 (-154699527911137257019) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 27 1 (-23119546671347700158) from by decide +kernel)
      (show Tick cache rate shape 298 28 1 (55800556935214659695) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 298 29 1 (356697021659182905372) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 30 1 (-27220867126814005566) from by decide +kernel)
      (show Tick cache rate shape 298 31 1 (-258583678433802264579) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 32 1 (232612840033178625943) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 33 1 (366143219675695985628) from by decide +kernel)
      (show Tick cache rate shape 298 34 1 (158379951395697574080) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 35 1 (-295916933140417520541) from by decide +kernel)
      (show Tick cache rate shape 298 36 1 (129797501501346443087) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 298 37 1 (-238593516249615688746) from by decide +kernel)
      (show Tick cache rate shape 298 38 1 (-173653721539743343745) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 39 1 (-666516872278408037699) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 40 1 (375699162449969047301) from by decide +kernel)
      (show Tick cache rate shape 298 41 1 (232941209476436831879) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 42 1 (-94432279277067519185) from by decide +kernel)
      (show Tick cache rate shape 298 43 1 (-615431292336224810251) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 298 44 1 (-486470755022475983300) from by decide +kernel)
      (show Tick cache rate shape 298 45 1 (177047188267831759152) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 46 1 (128888915733660375711) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 47 1 (80908071451511515418) from by decide +kernel)
      (show Tick cache rate shape 298 48 1 (361603026099140671988) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 49 1 (-126299149464216012941) from by decide +kernel)
      (show Tick cache rate shape 298 50 1 (452823387604225663020) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 298 51 1 (-279716984606970970541) from by decide +kernel)
      (show Tick cache rate shape 298 52 1 (51319729252162920645) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 53 1 (14215477188075487499) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 54 1 (5885900904144792334) from by decide +kernel)
      (show Tick cache rate shape 298 55 1 (126924119972874601392) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 298 56 1 (15097280753177648786) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 57 1 (-85777673338473684209) from by decide +kernel)
      (show Tick cache rate shape 298 58 1 (-59081058751042189762) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 59 1 (320762846737974375960) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 60 1 (-699893391751466704187) from by decide +kernel)
      (show Tick cache rate shape 298 61 1 (-743710389042739826079) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 62 1 (24045684233087878337) from by decide +kernel)
      (show Tick cache rate shape 298 63 1 (375312976521256829799) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 298 64 1 (-428344983547180744005) from by decide +kernel)
      (show Tick cache rate shape 298 65 1 (1055607557843335741114) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 66 1 (-274622540822609901083) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 67 1 (124523874241859280686) from by decide +kernel)
      (show Tick cache rate shape 298 68 1 (801981513634090635034) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 298 69 1 (564757573317108732629) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 70 1 (666875350031667749066) from by decide +kernel)
      (show Tick cache rate shape 298 71 1 (490748736836785964975) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 72 1 (-110800256824732468420) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 73 1 (-5545076805542413459) from by decide +kernel)
      (show Tick cache rate shape 298 74 1 (-362539310955107263940) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 75 1 (-548812312243306624035) from by decide +kernel)
      (show Tick cache rate shape 298 76 1 (-486089970763910412168) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 298 77 1 (-450405753942460817761) from by decide +kernel)
      (show Tick cache rate shape 298 78 1 (-285023093655017255336) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 79 1 (-1159331046057184653590) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 80 1 (366212630511315615990) from by decide +kernel)
      (show Tick cache rate shape 298 81 1 (389946620902491628840) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 298 82 1 (869367984457129517593) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 83 1 (-1263462361674221959262) from by decide +kernel)
      (show Tick cache rate shape 298 84 1 (325441568461169520696) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 85 1 (-539777971327341717871) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 86 1 (121598812929102300347) from by decide +kernel)
      (show Tick cache rate shape 298 87 1 (8185413672622276888) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 88 1 (346926262895955649601) from by decide +kernel)
      (show Tick cache rate shape 298 89 1 (293132582580353403671) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 298 90 1 (141739014233873235020) from by decide +kernel)
      (show Tick cache rate shape 298 91 1 (-364412489023411961789) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 92 1 (662890426447268316224) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 93 1 (-214495071244825735526) from by decide +kernel)
      (show Tick cache rate shape 298 94 1 (-752515233924229066109) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 95 1 (940487158696460100310) from by decide +kernel)
      (show Tick cache rate shape 298 96 1 (-207552186486852481674) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 298 97 1 (-3904671013523634833) from by decide +kernel)
      (show Tick cache rate shape 298 98 1 (427037695312997299075) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 99 1 (-1126654521724082104293) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 298 100 1 (263714456707015954935) from by decide +kernel)
      (show Tick cache rate shape 298 101 1 (-16274680921305673622) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 298 102 1 (905331636777493838124) from by decide +kernel)
      (show Tick cache rate shape 298 103 1 (-497320408899985608260) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 298 104 1 (7845067939123081888) from by decide +kernel)
      (show Tick cache rate shape 298 105 1 (85457131259388573494) from by decide +kernel))))))))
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

theorem step28Eq : step28.val = Low.state qq.val 28 := by
  rw [step28.property,step25Eq,Low.steps_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side0Eq : side0.val = DualInput.data 3497 4704 49152 26919855324033127134439199557631013364432928785038131643842424894721 0 := by
  rw [side0.property,tilted.property,tailE.property,step28Eq,qq.property]
  exact Low.finish_eq 3497 4704 49152 26919855324033127134439199557631013364432928785038131643842424894721 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 3497 4704 49152 26919855324033127134439199557631013364432928785038131643842424894721 1 := by
  rw [side1.property,tilted.property,tailE.property,step28Eq,qq.property]
  exact Low.finish_eq 3497 4704 49152 26919855324033127134439199557631013364432928785038131643842424894721 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 3497 4704 49152 26919855324033127134439199557631013364432928785038131643842424894721 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 0 1 :=
  (DualInput.spec (b := 0) (q := 1) (a := 3497) (c := 4704) (t := 49152) (z := 26919855324033127134439199557631013364432928785038131643842424894721)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 0 1 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 0) (q := 1) (a := 3497) (c := 4704) (t := 49152) (z := 26919855324033127134439199557631013364432928785038131643842424894721)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 0 1 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 0 1 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 0 1 40))) 0) y r) := by
  rw [rate,saved_eq]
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
  exact jet_orders (k:=1) (first:=3497) (stop:=95639) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 0 1) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 0 1) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 0 1 := by
  unfold rootPack
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7618 (group (batchLow 0 1))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 0 1).1/Imin ≤ (2285:ℝ)/10^18 := by
  refine low_root_coarse (xs:=[root]) (limit:=2285) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 0 1).2/Imin ≤ (577:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=577) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R01


namespace Outer186.R09
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7618 51 112 (fun j => if j=0 then 24270 else 0) Lines0U112.read (saved factors [
  ⟨(0,0,95639),source0⟩,
  ⟨(1,24270,71369),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 13 6442 (radiusData >>> (lanes*89197))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := keptPrice 0 9 89197 95639 radFactor.val central0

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
      (show Tick cache rr shape 263 106 6 (3254247999686) from by decide +kernel)
      (show Tick cache rr shape 263 112 6 (-11067154771431) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 263 118 6 (9375883980845) from by decide +kernel)
      (show Tick cache rr shape 263 124 6 (3418682639231) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 263 130 6 (-5064402858248) from by decide +kernel)
      (show Tick cache rr shape 263 136 6 (-553139737008) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 263 142 6 (-331643092129) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 263 148 6 (43752293675) from by decide +kernel)
      (show Tick cache rr shape 263 154 5 (952885382392) from by decide +kernel)))))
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
      (show Tick cache rate shape 327 0 1 (52385310383506295918) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 1 1 (22485865533048636956) from by decide +kernel)
      (show Tick cache rate shape 327 2 1 (-21803631405128632791) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 327 3 1 (38517646070378710972) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 4 1 (117228876151604742) from by decide +kernel)
      (show Tick cache rate shape 327 5 1 (145429317611961542213) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 6 1 (37859143584910719440) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 7 1 (-156775448811208040126) from by decide +kernel)
      (show Tick cache rate shape 327 8 1 (59149071838010475220) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 9 1 (42171778636431675544) from by decide +kernel)
      (show Tick cache rate shape 327 10 1 (121069631639777133372) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 11 1 (-399619109630146500863) from by decide +kernel)
      (show Tick cache rate shape 327 12 1 (14698771311931224774) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 13 1 (-232377360496656394045) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 14 1 (18834808817012453312) from by decide +kernel)
      (show Tick cache rate shape 327 15 1 (-170244656691656746027) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 327 16 1 (-23959742413259135785) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 17 1 (519817432857392572675) from by decide +kernel)
      (show Tick cache rate shape 327 18 1 (223926280532243840977) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 19 1 (12657538248633927394) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 20 1 (39361688134485419438) from by decide +kernel)
      (show Tick cache rate shape 327 21 1 (105541421745508897384) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 22 1 (283931231892356579579) from by decide +kernel)
      (show Tick cache rate shape 327 23 1 (215995493674528273021) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 24 1 (-291066632873464744417) from by decide +kernel)
      (show Tick cache rate shape 327 25 1 (-189951563087662877134) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 26 1 (-10200215229780047105) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 27 1 (11413998822461411783) from by decide +kernel)
      (show Tick cache rate shape 327 28 1 (8032284220589838082) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 327 29 1 (-68574583903525263769) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 30 1 (-469161492938102947867) from by decide +kernel)
      (show Tick cache rate shape 327 31 1 (-566212679078084610167) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 32 1 (123602290088115646079) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 33 1 (365689015815946847621) from by decide +kernel)
      (show Tick cache rate shape 327 34 1 (288460035323463158120) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 35 1 (-10095057072420897692) from by decide +kernel)
      (show Tick cache rate shape 327 36 1 (19213086269016569061) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 37 1 (-16630232483364618743) from by decide +kernel)
      (show Tick cache rate shape 327 38 1 (-20300623805275959582) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 39 1 (78401542485776989122) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 40 1 (450994761634183577298) from by decide +kernel)
      (show Tick cache rate shape 327 41 1 (-339493596090507750) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 42 1 (-18389739622820072720) from by decide +kernel)
      (show Tick cache rate shape 327 43 1 (-310596795701054145372) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 44 1 (-468653588500423882969) from by decide +kernel)
      (show Tick cache rate shape 327 45 1 (13991289669605968211) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 46 1 (19637138095121364917) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 47 1 (2694857764073463136) from by decide +kernel)
      (show Tick cache rate shape 327 48 1 (23331452276886459702) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 49 1 (-3055331028524905464) from by decide +kernel)
      (show Tick cache rate shape 327 50 1 (198405788487723260922) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 51 1 (-19333172887235688879) from by decide +kernel)
      (show Tick cache rate shape 327 52 1 (1531553462441793744) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 53 1 (1336834036288082915) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 54 1 (-23053555713456661621) from by decide +kernel)
      (show Tick cache rate shape 327 55 1 (141930851542751184358) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 327 56 1 (62280864142138761822) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 57 1 (-125435683023067713446) from by decide +kernel)
      (show Tick cache rate shape 327 58 1 (-8213527213870719198) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 59 1 (102032940872843129683) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 60 1 (-284874363533663213395) from by decide +kernel)
      (show Tick cache rate shape 327 61 1 (-228156912396135928936) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 62 1 (109264419836648326913) from by decide +kernel)
      (show Tick cache rate shape 327 63 1 (113216535016446956279) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 64 1 (-193883343253968775047) from by decide +kernel)
      (show Tick cache rate shape 327 65 1 (390275399921025341706) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 66 1 (-76614663833738109734) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 67 1 (118721720623653105983) from by decide +kernel)
      (show Tick cache rate shape 327 68 1 (312995532115089237528) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 327 69 1 (184491957168872386850) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 70 1 (408844188001010066472) from by decide +kernel)
      (show Tick cache rate shape 327 71 1 (169880755939472371726) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 72 1 (-61262073347962257898) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 73 1 (2216757537629675097) from by decide +kernel)
      (show Tick cache rate shape 327 74 1 (-441797139749097228848) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 75 1 (-406514074202349534409) from by decide +kernel)
      (show Tick cache rate shape 327 76 1 (-132282117926422290465) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 77 1 (-157975838592789001197) from by decide +kernel)
      (show Tick cache rate shape 327 78 1 (-150100744854231386833) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 79 1 (-488528824745633043617) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 80 1 (106049055588571873201) from by decide +kernel)
      (show Tick cache rate shape 327 81 1 (374653699342014914994) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 327 82 1 (416766380326935952970) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 83 1 (-478354747011433805076) from by decide +kernel)
      (show Tick cache rate shape 327 84 1 (98569365917833112644) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 85 1 (-432290971724083512770) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 86 1 (69419050289476618909) from by decide +kernel)
      (show Tick cache rate shape 327 87 1 (34582292817381501980) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 88 1 (335868861407665036063) from by decide +kernel)
      (show Tick cache rate shape 327 89 1 (170543147356189729041) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 90 1 (43539934135087502806) from by decide +kernel)
      (show Tick cache rate shape 327 91 1 (-177390028722694133300) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 92 1 (237221048375162472069) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 93 1 (-58567073073553001533) from by decide +kernel)
      (show Tick cache rate shape 327 94 1 (-608877720227435490432) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 95 1 (640579267807813764838) from by decide +kernel)
      (show Tick cache rate shape 327 96 1 (-103120301891232090237) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 97 1 (-28640827924756750982) from by decide +kernel)
      (show Tick cache rate shape 327 98 1 (287026918939278886066) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 99 1 (-620010470735217395117) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 100 1 (108489402493519391728) from by decide +kernel)
      (show Tick cache rate shape 327 101 1 (23332451212497102794) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 102 1 (386221535730108585572) from by decide +kernel)
      (show Tick cache rate shape 327 103 1 (-157748386654861451592) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 104 1 (-1444829302667024942) from by decide +kernel)
      (show Tick cache rate shape 327 105 1 (20733797461678119151) from by decide +kernel))))))))
    (by decide +kernel) (by decide +kernel)

theorem step4Eq : step4.val = Low.state qq.val 4 := by
  rw [step4.property,Low.base_eq qq.val,Low.steps_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side0Eq : side0.val = DualInput.data 24270 24576 49152 26952210120885367582621529489771504069355814104216955353070305863789 0 := by
  rw [side0.property,tilted.property,tailE.property,step4Eq,qq.property]
  exact Low.finish_eq 24270 24576 49152 26952210120885367582621529489771504069355814104216955353070305863789 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 24270 24576 49152 26952210120885367582621529489771504069355814104216955353070305863789 1 := by
  rw [side1.property,tilted.property,tailE.property,step4Eq,qq.property]
  exact Low.finish_eq 24270 24576 49152 26952210120885367582621529489771504069355814104216955353070305863789 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 24270 24576 49152 26952210120885367582621529489771504069355814104216955353070305863789 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 0 9 :=
  (DualInput.spec (b := 0) (q := 9) (a := 24270) (c := 24576) (t := 49152) (z := 26952210120885367582621529489771504069355814104216955353070305863789)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 0 9 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 0) (q := 9) (a := 24270) (c := 24576) (t := 49152) (z := 26952210120885367582621529489771504069355814104216955353070305863789)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 0 9 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 0 9 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 0 9 40))) 0) y r) := by
  rw [rate,saved_eq, Lines0U112.read_eq]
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
  exact jet_orders (k:=1) (first:=24270) (stop:=95639) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 0 9) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 0 9) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 0 9 := by
  unfold rootPack
  rw [kept_eq 0 9 89197 95639 radFactor.val central0 central0_eq]
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7618 (group (batchLow 0 9))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 0 9).1/Imin ≤ (1211995036896:ℝ)/10^18 := by
  refine low_root_coarse (xs:=[root]) (limit:=1211995036896) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 0 9).2/Imin ≤ (489032601185:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=489032601185) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R09


namespace Outer186.R24
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7782 55 158 (fun _ => 0) (linesOf table 1 158) (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,404,97860),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 10 650 (radiusData >>> (lanes*97614))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := lowPrice 1 7 97614 98264 radFactor.val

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
      (show Tick cache rr shape 252 106 6 (4) from by decide +kernel)
      (show Tick cache rr shape 252 112 6 (-8) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 252 118 6 (14) from by decide +kernel)
      (show Tick cache rr shape 252 124 6 (4) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 252 130 6 (3) from by decide +kernel)
      (show Tick cache rr shape 252 136 6 (-3) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 252 142 6 (2) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 252 148 6 (3) from by decide +kernel)
      (show Tick cache rr shape 252 154 5 (7) from by decide +kernel)))))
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
      (show Tick cache rate shape 303 0 1 (48146901364605873) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 1 1 (1308330308925026) from by decide +kernel)
      (show Tick cache rate shape 303 2 1 (139529945871854) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 303 3 1 (379881568437733) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 4 1 (17330834873924) from by decide +kernel)
      (show Tick cache rate shape 303 5 1 (15996118253714) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 6 1 (14290513328694) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 7 1 (1971638060224) from by decide +kernel)
      (show Tick cache rate shape 303 8 1 (935526099903) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 9 1 (269176915252) from by decide +kernel)
      (show Tick cache rate shape 303 10 1 (105882799438) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 303 11 1 (2403713382911) from by decide +kernel)
      (show Tick cache rate shape 303 12 1 (60342473889609) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 13 1 (118802742154711) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 14 1 (539683371004917) from by decide +kernel)
      (show Tick cache rate shape 303 15 1 (297870910776) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 303 16 1 (1900117474298) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 17 1 (8849509939734) from by decide +kernel)
      (show Tick cache rate shape 303 18 1 (8025445684929) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 19 1 (169114393622) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 20 1 (1907183710543) from by decide +kernel)
      (show Tick cache rate shape 303 21 1 (7961627405358) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 22 1 (41542905242740) from by decide +kernel)
      (show Tick cache rate shape 303 23 1 (627532698231) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 303 24 1 (895291212357) from by decide +kernel)
      (show Tick cache rate shape 303 25 1 (10038049882715) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 26 1 (289371338062) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 27 1 (1582188805600) from by decide +kernel)
      (show Tick cache rate shape 303 28 1 (1236630777111) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 303 29 1 (59108493682) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 30 1 (-32367319140) from by decide +kernel)
      (show Tick cache rate shape 303 31 1 (-95925430971) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 32 1 (459795049043) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 33 1 (1600286294176) from by decide +kernel)
      (show Tick cache rate shape 303 34 1 (6118019549386) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 35 1 (755387039377) from by decide +kernel)
      (show Tick cache rate shape 303 36 1 (3111408506328) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 303 37 1 (-26934986278) from by decide +kernel)
      (show Tick cache rate shape 303 38 1 (-21702521544) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 39 1 (1010872838342) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 40 1 (4860493333680) from by decide +kernel)
      (show Tick cache rate shape 303 41 1 (55463337760) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 42 1 (76948202048) from by decide +kernel)
      (show Tick cache rate shape 303 43 1 (70480537977) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 303 44 1 (526288341314) from by decide +kernel)
      (show Tick cache rate shape 303 45 1 (378937808534) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 46 1 (1274101391165) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 47 1 (384928210397) from by decide +kernel)
      (show Tick cache rate shape 303 48 1 (548714565117) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 49 1 (2947323413) from by decide +kernel)
      (show Tick cache rate shape 303 50 1 (1381371162267) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 303 51 1 (124050356084) from by decide +kernel)
      (show Tick cache rate shape 303 52 1 (347198313889) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 53 1 (944569898700129667) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 54 1 (25235011245163462) from by decide +kernel)
      (show Tick cache rate shape 303 55 1 (7201377614343900) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 303 56 1 (286633453008373) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 57 1 (256321771001968) from by decide +kernel)
      (show Tick cache rate shape 303 58 1 (34620409450639) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 59 1 (12659478827921) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 60 1 (4627879486425) from by decide +kernel)
      (show Tick cache rate shape 303 61 1 (5161308282778) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 62 1 (1686914698197) from by decide +kernel)
      (show Tick cache rate shape 303 63 1 (2644745166715) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 303 64 1 (33015220114509) from by decide +kernel)
      (show Tick cache rate shape 303 65 1 (10399676253450) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 66 1 (4954027129274) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 67 1 (43795765255727) from by decide +kernel)
      (show Tick cache rate shape 303 68 1 (32720591420013) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 303 69 1 (828719447239) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 70 1 (156554306811951) from by decide +kernel)
      (show Tick cache rate shape 303 71 1 (7615253369986) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 72 1 (15841872842500) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 73 1 (27230339509196) from by decide +kernel)
      (show Tick cache rate shape 303 74 1 (2207380462913551) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 75 1 (141041579066814) from by decide +kernel)
      (show Tick cache rate shape 303 76 1 (12955337158919) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 303 77 1 (-366535097158) from by decide +kernel)
      (show Tick cache rate shape 303 78 1 (-525333636801) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 79 1 (17597105763320) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 80 1 (851919327973) from by decide +kernel)
      (show Tick cache rate shape 303 81 1 (141658428630828) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 303 82 1 (27248563502021) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 83 1 (1522058580860) from by decide +kernel)
      (show Tick cache rate shape 303 84 1 (6278135146286) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 85 1 (179983627447608) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 86 1 (21259912618453) from by decide +kernel)
      (show Tick cache rate shape 303 87 1 (10085344795657459) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 88 1 (752486459110123) from by decide +kernel)
      (show Tick cache rate shape 303 89 1 (53984969352246) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 303 90 1 (6411661824533) from by decide +kernel)
      (show Tick cache rate shape 303 91 1 (-281385742982) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 92 1 (9098528097297) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 93 1 (87893339094) from by decide +kernel)
      (show Tick cache rate shape 303 94 1 (-1502335275295) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 95 1 (84740411009980) from by decide +kernel)
      (show Tick cache rate shape 303 96 1 (1416823030962) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 303 97 1 (2622817061924972) from by decide +kernel)
      (show Tick cache rate shape 303 98 1 (107329061565160) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 99 1 (9586005692044) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 100 1 (21720517699959) from by decide +kernel)
      (show Tick cache rate shape 303 101 1 (1098850988002134) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 102 1 (23407452508004) from by decide +kernel)
      (show Tick cache rate shape 303 103 1 (2228249225831) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 303 104 1 (315500180127009) from by decide +kernel)
      (show Tick cache rate shape 303 105 1 (5780875431406) from by decide +kernel))))))))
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
theorem side0Eq : side0.val = DualInput.data 404 810 46580 26727676979382576373516082687387006490032174273751034041470599492326 0 := by
  rw [side0.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 404 810 46580 26727676979382576373516082687387006490032174273751034041470599492326 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 404 810 46580 26727676979382576373516082687387006490032174273751034041470599492326 1 := by
  rw [side1.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 404 810 46580 26727676979382576373516082687387006490032174273751034041470599492326 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 404 810 46580 26727676979382576373516082687387006490032174273751034041470599492326 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 1 7 :=
  (DualInput.spec (b := 1) (q := 7) (a := 404) (c := 810) (t := 46580) (z := 26727676979382576373516082687387006490032174273751034041470599492326)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 1 7 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 1) (q := 7) (a := 404) (c := 810) (t := 46580) (z := 26727676979382576373516082687387006490032174273751034041470599492326)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 1 7 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 1 7 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 1 7 40))) 1) y r) := by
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
  exact jet_orders (k:=1) (first:=404) (stop:=98264) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 1 7) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 1 7) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 1 7 := by
  unfold rootPack
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7782 (group (batchLow 1 7))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 1 7).1/Imin ≤ (1:ℝ)/10^18 := by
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
theorem faceResult : (outerAmounts 1 7).2/Imin ≤ (18815:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=18815) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R24


namespace Outer186.R32
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7782 52 128 (fun j => if j=0 then 6773 else 0) Lines1U128.read (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,6773,91491),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 12 2665 (radiusData >>> (lanes*95599))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := keptPrice 1 15 95599 98264 radFactor.val central1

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
      (show Tick cache rr shape 274 106 6 (1589047) from by decide +kernel)
      (show Tick cache rr shape 274 112 6 (-12303024) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 274 118 6 (13601490) from by decide +kernel)
      (show Tick cache rr shape 274 124 6 (2875443) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 274 130 6 (-2174029) from by decide +kernel)
      (show Tick cache rr shape 274 136 6 (-5082594) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 274 142 6 (-669529) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 274 148 6 (-813920) from by decide +kernel)
      (show Tick cache rr shape 274 154 5 (3015872) from by decide +kernel)))))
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
      (show Tick cache rate shape 317 0 1 (17947014451058921620) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 317 1 1 (9773143228655507305) from by decide +kernel)
      (show Tick cache rate shape 317 2 1 (4728109129721854273) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 317 3 1 (85251987244937822885) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 317 4 1 (10251601607945528484) from by decide +kernel)
      (show Tick cache rate shape 317 5 1 (-20206177836122358507) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 317 6 1 (-142663731485018774479) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 317 7 1 (-7148122389789632893) from by decide +kernel)
      (show Tick cache rate shape 317 8 1 (335731950521774265025) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 317 9 1 (-813367933051593967654) from by decide +kernel)
      (show Tick cache rate shape 317 10 1 (80428033121538078690) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 317 11 1 (266666113023024952639) from by decide +kernel)
      (show Tick cache rate shape 317 12 1 (-26351740814869253082) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 317 13 1 (-270819458431886217920) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 317 14 1 (-1802438125786647135) from by decide +kernel)
      (show Tick cache rate shape 317 15 1 (-805363866819096003543) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 317 16 1 (-537415102619992058884) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 317 17 1 (531039079296372572326) from by decide +kernel)
      (show Tick cache rate shape 317 18 1 (347743744311463732603) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 317 19 1 (427633346777304307645) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 317 20 1 (902385811381768267518) from by decide +kernel)
      (show Tick cache rate shape 317 21 1 (-676698904420760191200) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 317 22 1 (278350129064222636331) from by decide +kernel)
      (show Tick cache rate shape 317 23 1 (1169902370509518234626) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 317 24 1 (4176038350596806809) from by decide +kernel)
      (show Tick cache rate shape 317 25 1 (-546847795437938392706) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 317 26 1 (-316915498041686184964) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 317 27 1 (-38871497192228165616) from by decide +kernel)
      (show Tick cache rate shape 317 28 1 (137788626142651745755) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 317 29 1 (758246955820123685793) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 317 30 1 (-108653638485835959383) from by decide +kernel)
      (show Tick cache rate shape 317 31 1 (-670030267081042388464) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 317 32 1 (533352843729096472700) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 317 33 1 (898238418215737422622) from by decide +kernel)
      (show Tick cache rate shape 317 34 1 (406770822340593567316) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 317 35 1 (-611105804701851191844) from by decide +kernel)
      (show Tick cache rate shape 317 36 1 (318628386591337025915) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 317 37 1 (-517973809288155862118) from by decide +kernel)
      (show Tick cache rate shape 317 38 1 (-409618910288458117482) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 317 39 1 (-1471216510117628542430) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 317 40 1 (961756570972321450103) from by decide +kernel)
      (show Tick cache rate shape 317 41 1 (473243971733319741686) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 317 42 1 (-229445926506265719517) from by decide +kernel)
      (show Tick cache rate shape 317 43 1 (-1421131929345987252485) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 317 44 1 (-1208452293740616196366) from by decide +kernel)
      (show Tick cache rate shape 317 45 1 (375673456098193624935) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 317 46 1 (298833876358675481001) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 317 47 1 (167555517283916628272) from by decide +kernel)
      (show Tick cache rate shape 317 48 1 (789741005948079843741) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 317 49 1 (-255941553257789050185) from by decide +kernel)
      (show Tick cache rate shape 317 50 1 (1054661586082768055301) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 317 51 1 (-598322903397049062450) from by decide +kernel)
      (show Tick cache rate shape 317 52 1 (102309562090674787931) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 317 53 1 (19210552431268300666) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 317 54 1 (7729001960842631126) from by decide +kernel)
      (show Tick cache rate shape 317 55 1 (179842820295556678937) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 317 56 1 (48754344045266249540) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 317 57 1 (-95548049511382931015) from by decide +kernel)
      (show Tick cache rate shape 317 58 1 (-130870786944163684532) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 317 59 1 (411555072898207406728) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 317 60 1 (-835450562008508418010) from by decide +kernel)
      (show Tick cache rate shape 317 61 1 (-988653393206910553864) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 317 62 1 (55775629625957667261) from by decide +kernel)
      (show Tick cache rate shape 317 63 1 (461609730350333681992) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 317 64 1 (-521031749763409049205) from by decide +kernel)
      (show Tick cache rate shape 317 65 1 (1390637172170996162608) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 317 66 1 (-331948054989620491889) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 317 67 1 (85333111881149169060) from by decide +kernel)
      (show Tick cache rate shape 317 68 1 (995661398183233187139) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 317 69 1 (640799365869923712986) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 317 70 1 (1019176932010741520446) from by decide +kernel)
      (show Tick cache rate shape 317 71 1 (681473940879734316540) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 317 72 1 (-250498555388490030486) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 317 73 1 (21644959193490976740) from by decide +kernel)
      (show Tick cache rate shape 317 74 1 (-540147746294741488118) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 317 75 1 (-704566220695596628323) from by decide +kernel)
      (show Tick cache rate shape 317 76 1 (-561778529625557005936) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 317 77 1 (-583463335332336712144) from by decide +kernel)
      (show Tick cache rate shape 317 78 1 (-539436281455515425078) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 317 79 1 (-1406979713420287719442) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 317 80 1 (412551657412958399961) from by decide +kernel)
      (show Tick cache rate shape 317 81 1 (570814390138310420940) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 317 82 1 (1262165658437214215255) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 317 83 1 (-1730759602312782046144) from by decide +kernel)
      (show Tick cache rate shape 317 84 1 (414493822829856554545) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 317 85 1 (-771096963883300443348) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 317 86 1 (162668624776261204525) from by decide +kernel)
      (show Tick cache rate shape 317 87 1 (13930514014952908334) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 317 88 1 (527040891859211363188) from by decide +kernel)
      (show Tick cache rate shape 317 89 1 (406841059528210165501) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 317 90 1 (175319267100726427449) from by decide +kernel)
      (show Tick cache rate shape 317 91 1 (-495661939012025092883) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 317 92 1 (845768794070513885107) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 317 93 1 (-260836418910077836270) from by decide +kernel)
      (show Tick cache rate shape 317 94 1 (-1138382519057195840257) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 317 95 1 (1376194748227966817962) from by decide +kernel)
      (show Tick cache rate shape 317 96 1 (-285066357012470567356) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 317 97 1 (-9229878715945938371) from by decide +kernel)
      (show Tick cache rate shape 317 98 1 (641717941354482314590) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 317 99 1 (-1620160783117198734762) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 317 100 1 (354081075246292276438) from by decide +kernel)
      (show Tick cache rate shape 317 101 1 (-15844338092529205829) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 317 102 1 (1224710725048786899269) from by decide +kernel)
      (show Tick cache rate shape 317 103 1 (-623763397847104828638) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 317 104 1 (9143119567047838402) from by decide +kernel)
      (show Tick cache rate shape 317 105 1 (103053594711547241369) from by decide +kernel))))))))
    (by decide +kernel) (by decide +kernel)

theorem step5Eq : step5.val = Low.state qq.val 5 := by
  rw [step5.property,Low.base_eq qq.val,Low.steps_eq]

theorem step10Eq : step10.val = Low.state qq.val 10 := by
  rw [step10.property,step5Eq,Low.steps_eq]

theorem step14Eq : step14.val = Low.state qq.val 14 := by
  rw [step14.property,step10Eq,Low.steps_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side0Eq : side0.val = DualInput.data 6773 8129 46580 26936457356353055876699078907140654847742843435035669172063993654947 0 := by
  rw [side0.property,tilted.property,tailE.property,step14Eq,qq.property]
  exact Low.finish_eq 6773 8129 46580 26936457356353055876699078907140654847742843435035669172063993654947 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 6773 8129 46580 26936457356353055876699078907140654847742843435035669172063993654947 1 := by
  rw [side1.property,tilted.property,tailE.property,step14Eq,qq.property]
  exact Low.finish_eq 6773 8129 46580 26936457356353055876699078907140654847742843435035669172063993654947 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 6773 8129 46580 26936457356353055876699078907140654847742843435035669172063993654947 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 1 15 :=
  (DualInput.spec (b := 1) (q := 15) (a := 6773) (c := 8129) (t := 46580) (z := 26936457356353055876699078907140654847742843435035669172063993654947)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 1 15 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 1) (q := 15) (a := 6773) (c := 8129) (t := 46580) (z := 26936457356353055876699078907140654847742843435035669172063993654947)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 1 15 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 1 15 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 1 15 40))) 1) y r) := by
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
  exact jet_orders (k:=1) (first:=6773) (stop:=98264) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 1 15) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 1 15) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 1 15 := by
  unfold rootPack
  rw [kept_eq 1 15 95599 98264 radFactor.val central1 central1_eq]
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7782 (group (batchLow 1 15))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 1 15).1/Imin ≤ (3305952377:ℝ)/10^18 := by
  refine low_root_coarse (xs:=[root]) (limit:=3305952377) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 1 15).2/Imin ≤ (490372043:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=490372043) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R32
