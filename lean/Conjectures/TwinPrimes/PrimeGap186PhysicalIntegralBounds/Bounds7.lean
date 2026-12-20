import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R07Core
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.PriceTables
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.JetData
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R71Bound
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R30
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R38Proof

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

Certified prices and their integral bounds for rows 7, 22, 30, 38.
-/


namespace Outer186.R07
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7618 55 128 (fun j => if j=0 then 20225 else 0) Lines0U128.read (saved factors [
  ⟨(0,0,95639),source0⟩,
  ⟨(1,20225,75414),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 13 6442 (radiusData >>> (lanes*89197))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := keptPrice 0 7 89197 95639 radFactor.val central0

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
      (show Tick cache rr shape 280 106 6 (63795916) from by decide +kernel)
      (show Tick cache rr shape 280 112 6 (-217150774) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 280 118 6 (184311197) from by decide +kernel)
      (show Tick cache rr shape 280 124 6 (65374250) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 280 130 6 (-97664530) from by decide +kernel)
      (show Tick cache rr shape 280 136 6 (-10867845) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 280 142 6 (-6479943) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 280 148 6 (840245) from by decide +kernel)
      (show Tick cache rr shape 280 154 5 (18453306) from by decide +kernel)))))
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
      (show Tick cache rate shape 329 0 1 (31162220395529136213) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 1 1 (15076601466036546862) from by decide +kernel)
      (show Tick cache rate shape 329 2 1 (-9341301019040584756) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 329 3 1 (25337978757175730761) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 4 1 (10397600779003651) from by decide +kernel)
      (show Tick cache rate shape 329 5 1 (64532637441429596038) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 6 1 (48994230385649134182) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 7 1 (-88267568720193459773) from by decide +kernel)
      (show Tick cache rate shape 329 8 1 (44731149844839908353) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 9 1 (-14049930451935114530) from by decide +kernel)
      (show Tick cache rate shape 329 10 1 (-1925085573391583936) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 11 1 (-205961949800300396489) from by decide +kernel)
      (show Tick cache rate shape 329 12 1 (4929527389154527659) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 13 1 (-125716819440025357411) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 14 1 (7562941134012053972) from by decide +kernel)
      (show Tick cache rate shape 329 15 1 (-120664722259386553966) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 329 16 1 (-19761697089240078414) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 17 1 (325438510945813370545) from by decide +kernel)
      (show Tick cache rate shape 329 18 1 (126695351458968355772) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 19 1 (33572527338353570907) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 20 1 (102434369068478918461) from by decide +kernel)
      (show Tick cache rate shape 329 21 1 (30545577718100352900) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 22 1 (161697313439676832309) from by decide +kernel)
      (show Tick cache rate shape 329 23 1 (171677528303462406391) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 24 1 (-167990318918051305539) from by decide +kernel)
      (show Tick cache rate shape 329 25 1 (-131509754172028170676) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 26 1 (-32394889358423675857) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 27 1 (18970229443303401208) from by decide +kernel)
      (show Tick cache rate shape 329 28 1 (22395278513704654269) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 329 29 1 (-13927241960745104897) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 30 1 (-273779724272842784598) from by decide +kernel)
      (show Tick cache rate shape 329 31 1 (-329566499517497181378) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 32 1 (84527187156599961856) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 33 1 (231624094000353012663) from by decide +kernel)
      (show Tick cache rate shape 329 34 1 (172206965862845110249) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 35 1 (-45193287146020100327) from by decide +kernel)
      (show Tick cache rate shape 329 36 1 (39674248419625073410) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 37 1 (-39350341675451526649) from by decide +kernel)
      (show Tick cache rate shape 329 38 1 (-43461069259996768851) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 39 1 (-32365883778764380865) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 40 1 (292946067053168295837) from by decide +kernel)
      (show Tick cache rate shape 329 41 1 (23211208349902048013) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 42 1 (-45178267948865649480) from by decide +kernel)
      (show Tick cache rate shape 329 43 1 (-230778918708906155687) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 44 1 (-313578177872066274821) from by decide +kernel)
      (show Tick cache rate shape 329 45 1 (41075792617492324881) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 46 1 (49958160266728445067) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 47 1 (11681776252522100092) from by decide +kernel)
      (show Tick cache rate shape 329 48 1 (66965609560802449587) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 49 1 (-19148948724922533654) from by decide +kernel)
      (show Tick cache rate shape 329 50 1 (166325701635623173101) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 51 1 (-64725171088810829123) from by decide +kernel)
      (show Tick cache rate shape 329 52 1 (8888505629005268882) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 53 1 (1041981800977967729) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 54 1 (-12849167178456962055) from by decide +kernel)
      (show Tick cache rate shape 329 55 1 (102517982193442126089) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 329 56 1 (11829574996436407791) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 57 1 (-61336523390501006403) from by decide +kernel)
      (show Tick cache rate shape 329 58 1 (826266986951476943) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 59 1 (59680849607462454963) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 60 1 (-174250275349217062627) from by decide +kernel)
      (show Tick cache rate shape 329 61 1 (-128026978975376159157) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 62 1 (-877128398187210148) from by decide +kernel)
      (show Tick cache rate shape 329 63 1 (65703529001303601358) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 64 1 (-104075447741876306791) from by decide +kernel)
      (show Tick cache rate shape 329 65 1 (232081044489853838743) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 66 1 (-49765552461004642453) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 67 1 (122397209047686475209) from by decide +kernel)
      (show Tick cache rate shape 329 68 1 (240505682988715831719) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 329 69 1 (93486480085668026417) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 70 1 (235256953896586937339) from by decide +kernel)
      (show Tick cache rate shape 329 71 1 (95130085179165479254) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 72 1 (-18965501500232765135) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 73 1 (-2398923175495386917) from by decide +kernel)
      (show Tick cache rate shape 329 74 1 (-270193795288319072158) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 75 1 (-255287382123294476989) from by decide +kernel)
      (show Tick cache rate shape 329 76 1 (-91986317365397528807) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 77 1 (-86844103267461157029) from by decide +kernel)
      (show Tick cache rate shape 329 78 1 (-80241103392222410965) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 79 1 (-315769301106611521102) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 80 1 (76889115821664993084) from by decide +kernel)
      (show Tick cache rate shape 329 81 1 (226032412413591960456) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 329 82 1 (233068779298183696697) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 83 1 (-272948589266446141688) from by decide +kernel)
      (show Tick cache rate shape 329 84 1 (60394064484880646786) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 85 1 (-273463003799111743172) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 86 1 (52092453573529251155) from by decide +kernel)
      (show Tick cache rate shape 329 87 1 (17549604975467933113) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 88 1 (189608138673602962608) from by decide +kernel)
      (show Tick cache rate shape 329 89 1 (100905609748255693412) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 90 1 (26359365892556132669) from by decide +kernel)
      (show Tick cache rate shape 329 91 1 (-101847935546783967467) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 92 1 (143391671457805032650) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 93 1 (-38115304958070220993) from by decide +kernel)
      (show Tick cache rate shape 329 94 1 (-339537914370920866509) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 95 1 (371138230486304299972) from by decide +kernel)
      (show Tick cache rate shape 329 96 1 (-69687626185403763944) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 97 1 (-12722608692873468509) from by decide +kernel)
      (show Tick cache rate shape 329 98 1 (159747453683253223238) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 99 1 (-357621343249519837836) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 100 1 (71156021841148897409) from by decide +kernel)
      (show Tick cache rate shape 329 101 1 (7203274523609677300) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 102 1 (235530323280030292315) from by decide +kernel)
      (show Tick cache rate shape 329 103 1 (-106423729073850612118) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 104 1 (448643496039889864) from by decide +kernel)
      (show Tick cache rate shape 329 105 1 (14603292934915756068) from by decide +kernel))))))))
    (by decide +kernel) (by decide +kernel)

theorem step4Eq : step4.val = Low.state qq.val 4 := by
  rw [step4.property,Low.base_eq qq.val,Low.steps_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side0Eq : side0.val = DualInput.data 20225 22248 49152 26951350641689382855711078148839291359816925646286352650073250296598 0 := by
  rw [side0.property,tilted.property,tailE.property,step4Eq,qq.property]
  exact Low.finish_eq 20225 22248 49152 26951350641689382855711078148839291359816925646286352650073250296598 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 20225 22248 49152 26951350641689382855711078148839291359816925646286352650073250296598 1 := by
  rw [side1.property,tilted.property,tailE.property,step4Eq,qq.property]
  exact Low.finish_eq 20225 22248 49152 26951350641689382855711078148839291359816925646286352650073250296598 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 20225 22248 49152 26951350641689382855711078148839291359816925646286352650073250296598 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 0 7 :=
  (DualInput.spec (b := 0) (q := 7) (a := 20225) (c := 22248) (t := 49152) (z := 26951350641689382855711078148839291359816925646286352650073250296598)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 0 7 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 0) (q := 7) (a := 20225) (c := 22248) (t := 49152) (z := 26951350641689382855711078148839291359816925646286352650073250296598)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 0 7 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 0 7 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 0 7 40))) 0) y r) := by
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
  exact jet_orders (k:=1) (first:=20225) (stop:=95639) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 0 7) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 0 7) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 0 7 := by
  unfold rootPack
  rw [kept_eq 0 7 89197 95639 radFactor.val central0 central0_eq]
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7618 (group (batchLow 0 7))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 0 7).1/Imin ≤ (3338737765461:ℝ)/10^18 := by
  refine low_root_coarse (xs:=[root]) (limit:=3338737765461) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 0 7).2/Imin ≤ (1286194297547:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=1286194297547) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R07


namespace Outer186.R22
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7782 57 175 (fun _ => 0) (linesOf table 1 175) (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,101,98163),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 8 158 (radiusData >>> (lanes*98106))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := lowPrice 1 5 98106 98264 radFactor.val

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
      (show Tick cache rate shape 301 0 1 (868530968642906632) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 301 1 1 (19387367886216279) from by decide +kernel)
      (show Tick cache rate shape 301 2 1 (1585418586575704) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 301 3 1 (4749328342288018) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 301 4 1 (140467717853478) from by decide +kernel)
      (show Tick cache rate shape 301 5 1 (110168858729334) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 301 6 1 (100684590504232) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 301 7 1 (11393714006636) from by decide +kernel)
      (show Tick cache rate shape 301 8 1 (3011154694602) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 301 9 1 (1210908686103) from by decide +kernel)
      (show Tick cache rate shape 301 10 1 (94139048207) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 301 11 1 (19793566941771) from by decide +kernel)
      (show Tick cache rate shape 301 12 1 (496231620513176) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 301 13 1 (1196170260721048) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 301 14 1 (5751334898516906) from by decide +kernel)
      (show Tick cache rate shape 301 15 1 (1495397878683) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 301 16 1 (9500932998915) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 301 17 1 (54159789827779) from by decide +kernel)
      (show Tick cache rate shape 301 18 1 (46937961140195) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 301 19 1 (423221689980) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 301 20 1 (8765162084061) from by decide +kernel)
      (show Tick cache rate shape 301 21 1 (48998545650066) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 301 22 1 (323013204567874) from by decide +kernel)
      (show Tick cache rate shape 301 23 1 (2106484587354) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 301 24 1 (5487009290723) from by decide +kernel)
      (show Tick cache rate shape 301 25 1 (69473947007247) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 301 26 1 (1191900918081) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 301 27 1 (7260732754366) from by decide +kernel)
      (show Tick cache rate shape 301 28 1 (5725829089827) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 301 29 1 (15933974265) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 301 30 1 (63246593642) from by decide +kernel)
      (show Tick cache rate shape 301 31 1 (6252507521) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 301 32 1 (1488070973598) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 301 33 1 (6695812864336) from by decide +kernel)
      (show Tick cache rate shape 301 34 1 (34280273014712) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 301 35 1 (3212193857824) from by decide +kernel)
      (show Tick cache rate shape 301 36 1 (15692772265609) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 301 37 1 (8408117531) from by decide +kernel)
      (show Tick cache rate shape 301 38 1 (36879040749) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 301 39 1 (4795238335216) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 301 40 1 (25633419884043) from by decide +kernel)
      (show Tick cache rate shape 301 41 1 (121417039154) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 301 42 1 (524791750360) from by decide +kernel)
      (show Tick cache rate shape 301 43 1 (868996792621) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 301 44 1 (3753604638925) from by decide +kernel)
      (show Tick cache rate shape 301 45 1 (1248736169805) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 301 46 1 (5411572180392) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 301 47 1 (1309950211062) from by decide +kernel)
      (show Tick cache rate shape 301 48 1 (1851689526349) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 301 49 1 (53969539911) from by decide +kernel)
      (show Tick cache rate shape 301 50 1 (5609789568301) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 301 51 1 (666995407337) from by decide +kernel)
      (show Tick cache rate shape 301 52 1 (1167069979209) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 301 53 1 (27394081652331870811) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 301 54 1 (607997851651922029) from by decide +kernel)
      (show Tick cache rate shape 301 55 1 (148346532512271660) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 301 56 1 (3382333318661492) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 301 57 1 (3094371412302123) from by decide +kernel)
      (show Tick cache rate shape 301 58 1 (348046210679301) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 301 59 1 (85056087365111) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 301 60 1 (36351013726871) from by decide +kernel)
      (show Tick cache rate shape 301 61 1 (45056789864848) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 301 62 1 (2802858725284) from by decide +kernel)
      (show Tick cache rate shape 301 63 1 (12537406886537) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 301 64 1 (288797950327852) from by decide +kernel)
      (show Tick cache rate shape 301 65 1 (63731349044141) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 301 66 1 (35998087431987) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 301 67 1 (612241854032683) from by decide +kernel)
      (show Tick cache rate shape 301 68 1 (266340746737629) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 301 69 1 (502391423287) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 301 70 1 (1658187826668178) from by decide +kernel)
      (show Tick cache rate shape 301 71 1 (44835671724953) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 301 72 1 (167930410655276) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 301 73 1 (220376088735469) from by decide +kernel)
      (show Tick cache rate shape 301 74 1 (37126386223291575) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 301 75 1 (1499343866953902) from by decide +kernel)
      (show Tick cache rate shape 301 76 1 (97134017294037) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 301 77 1 (259430962572) from by decide +kernel)
      (show Tick cache rate shape 301 78 1 (2023866923067) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 301 79 1 (145224911391938) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 301 80 1 (3682078871201) from by decide +kernel)
      (show Tick cache rate shape 301 81 1 (1435624084251717) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 301 82 1 (203102721253831) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 301 83 1 (26344342185184) from by decide +kernel)
      (show Tick cache rate shape 301 84 1 (37580518821342) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 301 85 1 (2132861035919238) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 301 86 1 (173914445478593) from by decide +kernel)
      (show Tick cache rate shape 301 87 1 (178795186878368505) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 301 88 1 (9955642562750394) from by decide +kernel)
      (show Tick cache rate shape 301 89 1 (477715899682596) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 301 90 1 (39434959838981) from by decide +kernel)
      (show Tick cache rate shape 301 91 1 (1149368228194) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 301 92 1 (55829814891652) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 301 93 1 (1629261129739) from by decide +kernel)
      (show Tick cache rate shape 301 94 1 (192963278822) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 301 95 1 (781836496306193) from by decide +kernel)
      (show Tick cache rate shape 301 96 1 (16083753001787) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 301 97 1 (49369741996643502) from by decide +kernel)
      (show Tick cache rate shape 301 98 1 (1046813016294077) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 301 99 1 (114566903862436) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 301 100 1 (163919016085509) from by decide +kernel)
      (show Tick cache rate shape 301 101 1 (15319358817275679) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 301 102 1 (169975389152085) from by decide +kernel)
      (show Tick cache rate shape 301 103 1 (20216943766843) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 301 104 1 (4333637337912491) from by decide +kernel)
      (show Tick cache rate shape 301 105 1 (35112647078901) from by decide +kernel))))))))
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
theorem side0Eq : side0.val = DualInput.data 101 203 46580 26043359295767622102681321266778070646051748639524538702606423470929 0 := by
  rw [side0.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 101 203 46580 26043359295767622102681321266778070646051748639524538702606423470929 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 101 203 46580 26043359295767622102681321266778070646051748639524538702606423470929 1 := by
  rw [side1.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 101 203 46580 26043359295767622102681321266778070646051748639524538702606423470929 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 101 203 46580 26043359295767622102681321266778070646051748639524538702606423470929 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 1 5 :=
  (DualInput.spec (b := 1) (q := 5) (a := 101) (c := 203) (t := 46580) (z := 26043359295767622102681321266778070646051748639524538702606423470929)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 1 5 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 1) (q := 5) (a := 101) (c := 203) (t := 46580) (z := 26043359295767622102681321266778070646051748639524538702606423470929)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 1 5 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 1 5 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 1 5 40))) 1) y r) := by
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
  exact jet_orders (k:=1) (first:=101) (stop:=98264) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 1 5) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 1 5) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 1 5 := by
  unfold rootPack
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7782 (group (batchLow 1 5))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 1 5).1/Imin ≤ (1:ℝ)/10^18 := by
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
theorem faceResult : (outerAmounts 1 5).2/Imin ≤ (5753:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=5753) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R22


namespace Outer186.R30
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7782 53 128 (fun _ => 0) Lines1U128.read (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,4703,93561),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 12 2665 (radiusData >>> (lanes*95599))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := keptPrice 1 13 95599 98264 radFactor.val central1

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
      (show Tick cache rr shape 267 106 6 (958864) from by decide +kernel)
      (show Tick cache rr shape 267 112 6 (-7629699) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 267 118 6 (8333145) from by decide +kernel)
      (show Tick cache rr shape 267 124 6 (1962583) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 267 130 6 (-1173533) from by decide +kernel)
      (show Tick cache rr shape 267 136 6 (-3377434) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 267 142 6 (-463484) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 267 148 6 (-523400) from by decide +kernel)
      (show Tick cache rr shape 267 154 5 (1939850) from by decide +kernel)))))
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
      (show Tick cache rate shape 310 0 1 (8048649525491246611) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 1 1 (4878760966951246482) from by decide +kernel)
      (show Tick cache rate shape 310 2 1 (3129501128679546388) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 310 3 1 (46225981545252673955) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 4 1 (6642975401652375642) from by decide +kernel)
      (show Tick cache rate shape 310 5 1 (-14277716786082858140) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 6 1 (-90948158916153587936) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 7 1 (7311912936513187322) from by decide +kernel)
      (show Tick cache rate shape 310 8 1 (233803864944077846484) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 9 1 (-572652384187790767779) from by decide +kernel)
      (show Tick cache rate shape 310 10 1 (46895833854325165059) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 310 11 1 (168184275055759735012) from by decide +kernel)
      (show Tick cache rate shape 310 12 1 (-16798200418294398987) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 13 1 (-147157780351108966326) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 14 1 (-918773505921534062) from by decide +kernel)
      (show Tick cache rate shape 310 15 1 (-553938533356090594589) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 310 16 1 (-366121835762854311685) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 17 1 (302581359807743216779) from by decide +kernel)
      (show Tick cache rate shape 310 18 1 (196401175152570056199) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 19 1 (309282272345158520410) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 20 1 (612106494138551310297) from by decide +kernel)
      (show Tick cache rate shape 310 21 1 (-421171407337315762052) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 22 1 (154076841324332656258) from by decide +kernel)
      (show Tick cache rate shape 310 23 1 (790201388470010903692) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 310 24 1 (28500456725928369904) from by decide +kernel)
      (show Tick cache rate shape 310 25 1 (-317652275964372929883) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 26 1 (-231473790158932808935) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 27 1 (-34902048003032896084) from by decide +kernel)
      (show Tick cache rate shape 310 28 1 (84428872797380594506) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 310 29 1 (553085130638977958471) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 30 1 (-27046378002892114404) from by decide +kernel)
      (show Tick cache rate shape 310 31 1 (-379256868881685855344) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 32 1 (355504820024257034279) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 33 1 (555508995409247043925) from by decide +kernel)
      (show Tick cache rate shape 310 34 1 (235658181544189895998) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 35 1 (-447032059809418144046) from by decide +kernel)
      (show Tick cache rate shape 310 36 1 (198049956782736190853) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 310 37 1 (-364138389617615260907) from by decide +kernel)
      (show Tick cache rate shape 310 38 1 (-265367241905438596203) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 39 1 (-1012482263480463330134) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 40 1 (567032016995839191707) from by decide +kernel)
      (show Tick cache rate shape 310 41 1 (349487268156155605324) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 42 1 (-143503265676194964244) from by decide +kernel)
      (show Tick cache rate shape 310 43 1 (-941492851561128744453) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 310 44 1 (-739031504415028929630) from by decide +kernel)
      (show Tick cache rate shape 310 45 1 (268107818273030772602) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 46 1 (195654751064798603037) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 47 1 (122274190801082357772) from by decide +kernel)
      (show Tick cache rate shape 310 48 1 (550176074408055486081) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 49 1 (-189572223100925951862) from by decide +kernel)
      (show Tick cache rate shape 310 50 1 (690338279405980079238) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 310 51 1 (-422273001779137316933) from by decide +kernel)
      (show Tick cache rate shape 310 52 1 (76483283290226382973) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 53 1 (15040007890440002128) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 54 1 (6280056549500477540) from by decide +kernel)
      (show Tick cache rate shape 310 55 1 (135016558220309195883) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 310 56 1 (22208681447408480579) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 57 1 (-106425514662335562770) from by decide +kernel)
      (show Tick cache rate shape 310 58 1 (-75078793055539773937) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 59 1 (375624177250351839750) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 60 1 (-806808755840172151114) from by decide +kernel)
      (show Tick cache rate shape 310 61 1 (-884111291543383502256) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 62 1 (57579352024339509978) from by decide +kernel)
      (show Tick cache rate shape 310 63 1 (437118704291196424556) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 310 64 1 (-504456456432946167182) from by decide +kernel)
      (show Tick cache rate shape 310 65 1 (1242362733088820407261) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 66 1 (-317141430402765433821) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 67 1 (138175265532735653759) from by decide +kernel)
      (show Tick cache rate shape 310 68 1 (912756138899211802629) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 310 69 1 (666324458993354776364) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 70 1 (771463763069479733302) from by decide +kernel)
      (show Tick cache rate shape 310 71 1 (588218190792688254379) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 72 1 (-136412715733250915593) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 73 1 (-4361670824833249762) from by decide +kernel)
      (show Tick cache rate shape 310 74 1 (-404161226538626291872) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 75 1 (-638412213830527336593) from by decide +kernel)
      (show Tick cache rate shape 310 76 1 (-561438386676937468809) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 310 77 1 (-531196791370308352250) from by decide +kernel)
      (show Tick cache rate shape 310 78 1 (-338109709075967645568) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 79 1 (-1348431948205510821270) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 80 1 (420133269262422363351) from by decide +kernel)
      (show Tick cache rate shape 310 81 1 (444262152091574012816) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 310 82 1 (1034331112572893120452) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 83 1 (-1504683892582395181434) from by decide +kernel)
      (show Tick cache rate shape 310 84 1 (380379742810264619422) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 85 1 (-623643548082879220536) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 86 1 (139759181807480399383) from by decide +kernel)
      (show Tick cache rate shape 310 87 1 (8603334644303177080) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 88 1 (395673658000568580775) from by decide +kernel)
      (show Tick cache rate shape 310 89 1 (342806838442372943443) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 310 90 1 (165331359936203091600) from by decide +kernel)
      (show Tick cache rate shape 310 91 1 (-427830730650761366093) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 92 1 (776061751610487569444) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 93 1 (-248785317640856096513) from by decide +kernel)
      (show Tick cache rate shape 310 94 1 (-872503295724412566596) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 95 1 (1104622945194751787610) from by decide +kernel)
      (show Tick cache rate shape 310 96 1 (-240996606077198735372) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 310 97 1 (-4456256094950496088) from by decide +kernel)
      (show Tick cache rate shape 310 98 1 (500655784037104266028) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 99 1 (-1331755884515251891149) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 100 1 (306962375681175225791) from by decide +kernel)
      (show Tick cache rate shape 310 101 1 (-17404690193224083455) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 102 1 (1068905568163627219248) from by decide +kernel)
      (show Tick cache rate shape 310 103 1 (-577644626963440967696) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 310 104 1 (8697774436822575075) from by decide +kernel)
      (show Tick cache rate shape 310 105 1 (98749142418535876501) from by decide +kernel))))))))
    (by decide +kernel) (by decide +kernel)

theorem step5Eq : step5.val = Low.state qq.val 5 := by
  rw [step5.property,Low.base_eq qq.val,Low.steps_eq]

theorem step10Eq : step10.val = Low.state qq.val 10 := by
  rw [step10.property,step5Eq,Low.steps_eq]

theorem step15Eq : step15.val = Low.state qq.val 15 := by
  rw [step15.property,step10Eq,Low.steps_eq]

theorem step20Eq : step20.val = Low.state qq.val 20 := by
  rw [step20.property,step15Eq,Low.steps_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side0Eq : side0.val = DualInput.data 4703 5645 46580 26926437663910879010814119994463849485797136261755923260700878414078 0 := by
  rw [side0.property,tilted.property,tailE.property,step20Eq,qq.property]
  exact Low.finish_eq 4703 5645 46580 26926437663910879010814119994463849485797136261755923260700878414078 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 4703 5645 46580 26926437663910879010814119994463849485797136261755923260700878414078 1 := by
  rw [side1.property,tilted.property,tailE.property,step20Eq,qq.property]
  exact Low.finish_eq 4703 5645 46580 26926437663910879010814119994463849485797136261755923260700878414078 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 4703 5645 46580 26926437663910879010814119994463849485797136261755923260700878414078 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 1 13 :=
  (DualInput.spec (b := 1) (q := 13) (a := 4703) (c := 5645) (t := 46580) (z := 26926437663910879010814119994463849485797136261755923260700878414078)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 1 13 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 1) (q := 13) (a := 4703) (c := 5645) (t := 46580) (z := 26926437663910879010814119994463849485797136261755923260700878414078)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 1 13 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 1 13 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 1 13 40))) 1) y r) := by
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
  exact jet_orders (k:=1) (first:=4703) (stop:=98264) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 1 13) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 1 13) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 1 13 := by
  unfold rootPack
  rw [kept_eq 1 13 95599 98264 radFactor.val central1 central1_eq]
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7782 (group (batchLow 1 13))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 1 13).1/Imin ≤ (17914115:ℝ)/10^18 := by
  refine low_root_coarse (xs:=[root]) (limit:=17914115) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 1 13).2/Imin ≤ (2503735:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=2503735) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R30


namespace Outer186.R38
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7782 51 112 (fun j => if j=0 then 18257 else 0) Lines1U112.read (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,18257,80007),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 12 2665 (radiusData >>> (lanes*95599))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := keptPrice 1 21 95599 98264 radFactor.val central1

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
      (show Tick cache rr shape 267 106 6 (2869674831192) from by decide +kernel)
      (show Tick cache rr shape 267 112 6 (-21532759815476) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 267 118 6 (24414407194095) from by decide +kernel)
      (show Tick cache rr shape 267 124 6 (4134687439953) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 267 130 6 (-4619039445340) from by decide +kernel)
      (show Tick cache rr shape 267 136 6 (-7980859437474) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 267 142 6 (-1058990030046) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 267 148 6 (-1370120905940) from by decide +kernel)
      (show Tick cache rr shape 267 154 5 (5185331148152) from by decide +kernel)))))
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
      (show Tick cache rate shape 331 0 1 (29931655443739121786) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 1 1 (13246503828808691879) from by decide +kernel)
      (show Tick cache rate shape 331 2 1 (-7545534409186422595) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 3 1 (68558526443366465853) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 4 1 (-267228276417159392) from by decide +kernel)
      (show Tick cache rate shape 331 5 1 (17155195961519899477) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 6 1 (15647286499476564399) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 7 1 (-60069730651961556406) from by decide +kernel)
      (show Tick cache rate shape 331 8 1 (90583005556415279375) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 9 1 (-176837970561296977539) from by decide +kernel)
      (show Tick cache rate shape 331 10 1 (-26940375863395794278) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 11 1 (-20060484719184008484) from by decide +kernel)
      (show Tick cache rate shape 331 12 1 (4061438028302865240) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 13 1 (-213302711362528273532) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 14 1 (6035594258329979821) from by decide +kernel)
      (show Tick cache rate shape 331 15 1 (-234685212975824795040) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 16 1 (-107023856635428201835) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 17 1 (397152888536960897333) from by decide +kernel)
      (show Tick cache rate shape 331 18 1 (210874507637178781219) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 19 1 (118401349932594568066) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 20 1 (243973503965284998891) from by decide +kernel)
      (show Tick cache rate shape 331 21 1 (-204838417367159312749) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 22 1 (214515008217366042809) from by decide +kernel)
      (show Tick cache rate shape 331 23 1 (354872873266469511183) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 24 1 (-144153081082444526010) from by decide +kernel)
      (show Tick cache rate shape 331 25 1 (-281226280126021666848) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 26 1 (-89708207535632123976) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 27 1 (52595887107810296959) from by decide +kernel)
      (show Tick cache rate shape 331 28 1 (62506333028297737612) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 29 1 (128199560612975827830) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 30 1 (-240336128131621849318) from by decide +kernel)
      (show Tick cache rate shape 331 31 1 (-441113444945672736887) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 32 1 (166886071270155710541) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 33 1 (382155501143598408233) from by decide +kernel)
      (show Tick cache rate shape 331 34 1 (234473879790826431924) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 35 1 (-117402541025152395566) from by decide +kernel)
      (show Tick cache rate shape 331 36 1 (155663707862218850770) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 37 1 (-156942908172073765881) from by decide +kernel)
      (show Tick cache rate shape 331 38 1 (-171370034736640817415) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 39 1 (-321211501125753528752) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 40 1 (499654025962616796035) from by decide +kernel)
      (show Tick cache rate shape 331 41 1 (64151638670110625943) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 42 1 (-124307357083306265874) from by decide +kernel)
      (show Tick cache rate shape 331 43 1 (-468732944477699652112) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 44 1 (-538354841662610854361) from by decide +kernel)
      (show Tick cache rate shape 331 45 1 (125204770233057119135) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 46 1 (139280631639775809612) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 47 1 (43422113548485021161) from by decide +kernel)
      (show Tick cache rate shape 331 48 1 (238359254402524023421) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 49 1 (-67957216716054631469) from by decide +kernel)
      (show Tick cache rate shape 331 50 1 (353803744796125343433) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 51 1 (-185353319306484587400) from by decide +kernel)
      (show Tick cache rate shape 331 52 1 (28469257677825955702) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 53 1 (1351540579594376197) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 54 1 (-10532431506526073161) from by decide +kernel)
      (show Tick cache rate shape 331 55 1 (106361293075512635704) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 56 1 (39370748671930573281) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 57 1 (-11597901480885601381) from by decide +kernel)
      (show Tick cache rate shape 331 58 1 (-69081617398713362732) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 59 1 (71546337998939257549) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 60 1 (-109749288051357627819) from by decide +kernel)
      (show Tick cache rate shape 331 61 1 (-176511500044753617772) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 62 1 (50300234643585126) from by decide +kernel)
      (show Tick cache rate shape 331 63 1 (64522271752004680867) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 64 1 (-84113678315655718308) from by decide +kernel)
      (show Tick cache rate shape 331 65 1 (273293092581810770999) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 66 1 (-52860948745106222228) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 67 1 (-13920125458938959522) from by decide +kernel)
      (show Tick cache rate shape 331 68 1 (218778784034073350534) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 69 1 (46010431387872345191) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 70 1 (367927043879944975279) from by decide +kernel)
      (show Tick cache rate shape 331 71 1 (124981484212724807855) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 72 1 (-123251294281663910491) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 73 1 (18293640337171199200) from by decide +kernel)
      (show Tick cache rate shape 331 74 1 (-283338760009719486072) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 75 1 (-172027401990032293635) from by decide +kernel)
      (show Tick cache rate shape 331 76 1 (-83864316945667469029) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 77 1 (-79322839374637824572) from by decide +kernel)
      (show Tick cache rate shape 331 78 1 (-230615333760899166988) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 79 1 (-224191138204703002573) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 80 1 (55411008378227947386) from by decide +kernel)
      (show Tick cache rate shape 331 81 1 (245290421465413367757) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 82 1 (315448262542255910290) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 83 1 (-343511819351445820903) from by decide +kernel)
      (show Tick cache rate shape 331 84 1 (66530181301817244110) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 85 1 (-285524076357185160071) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 86 1 (53365626531661911690) from by decide +kernel)
      (show Tick cache rate shape 331 87 1 (16860095986030610859) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 88 1 (228906538746065771258) from by decide +kernel)
      (show Tick cache rate shape 331 89 1 (97693246885264923815) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 90 1 (22616965712218650080) from by decide +kernel)
      (show Tick cache rate shape 331 91 1 (-98298803985989990858) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 92 1 (136386371553823643443) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 93 1 (-36231165203180301622) from by decide +kernel)
      (show Tick cache rate shape 331 94 1 (-431608190541725352167) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 95 1 (442110476672800079620) from by decide +kernel)
      (show Tick cache rate shape 331 96 1 (-80287966012372338195) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 97 1 (-11875124764144465607) from by decide +kernel)
      (show Tick cache rate shape 331 98 1 (215158650675514192726) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 99 1 (-449035885150206902910) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 100 1 (83675845176758707917) from by decide +kernel)
      (show Tick cache rate shape 331 101 1 (3103569642811678797) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 102 1 (270553753573329486019) from by decide +kernel)
      (show Tick cache rate shape 331 103 1 (-112983161701962530804) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 104 1 (1534384296831020261) from by decide +kernel)
      (show Tick cache rate shape 331 105 1 (16009386967144774373) from by decide +kernel))))))))
    (by decide +kernel) (by decide +kernel)

theorem step5Eq : step5.val = Low.state qq.val 5 := by
  rw [step5.property,Low.base_eq qq.val,Low.steps_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side0Eq : side0.val = DualInput.data 18257 19660 46580 26950204712062488142294363650965831515342106728265329824389620816988 0 := by
  rw [side0.property,tilted.property,tailE.property,step5Eq,qq.property]
  exact Low.finish_eq 18257 19660 46580 26950204712062488142294363650965831515342106728265329824389620816988 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 18257 19660 46580 26950204712062488142294363650965831515342106728265329824389620816988 1 := by
  rw [side1.property,tilted.property,tailE.property,step5Eq,qq.property]
  exact Low.finish_eq 18257 19660 46580 26950204712062488142294363650965831515342106728265329824389620816988 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 18257 19660 46580 26950204712062488142294363650965831515342106728265329824389620816988 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 1 21 :=
  (DualInput.spec (b := 1) (q := 21) (a := 18257) (c := 19660) (t := 46580) (z := 26950204712062488142294363650965831515342106728265329824389620816988)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 1 21 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 1) (q := 21) (a := 18257) (c := 19660) (t := 46580) (z := 26950204712062488142294363650965831515342106728265329824389620816988)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 1 21 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 1 21 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 1 21 40))) 1) y r) := by
  rw [rate,saved_eq, Lines1U112.read_eq]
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
  exact jet_orders (k:=1) (first:=18257) (stop:=98264) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 1 21) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 1 21) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 1 21 := by
  unfold rootPack
  rw [kept_eq 1 21 95599 98264 radFactor.val central1 central1_eq]
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7782 (group (batchLow 1 21))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 1 21).1/Imin ≤ (28197429960534:ℝ)/10^18 := by
  refine low_root_coarse (xs:=[root]) (limit:=28197429960534) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 1 21).2/Imin ≤ (5897287451435:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=5897287451435) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R38
