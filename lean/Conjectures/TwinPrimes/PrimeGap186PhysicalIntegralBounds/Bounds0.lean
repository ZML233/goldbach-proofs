import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R00
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.PriceTables
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R08
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.JetData
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R23Core
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R31Bound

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

Certified prices and their integral bounds for rows 0, 8, 23, 31.
-/


namespace Outer186.R00
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7618 66 135 (fun _ => 0) (linesOf table 0 135) (saved factors [
  ⟨(0,0,95639),source0⟩,
  ⟨(1,2331,93308),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 10 720 (radiusData >>> (lanes*94919))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := lowPrice 0 0 94919 95639 radFactor.val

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
      (show Tick cache rr shape 252 106 6 (26229) from by decide +kernel)
      (show Tick cache rr shape 252 112 6 (-123470) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 252 118 6 (129440) from by decide +kernel)
      (show Tick cache rr shape 252 124 6 (10583) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 252 130 6 (-38586) from by decide +kernel)
      (show Tick cache rr shape 252 136 6 (-14181) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 252 142 6 (-971) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 252 148 6 (-3130) from by decide +kernel)
      (show Tick cache rr shape 252 154 5 (14627) from by decide +kernel)))))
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
      (show Tick cache rate shape 292 0 1 (1004025819686977309) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 292 1 1 (506016825458144819) from by decide +kernel)
      (show Tick cache rate shape 292 2 1 (41894055166268587) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 292 3 1 (7940850995354258203) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 292 4 1 (747041705100810118) from by decide +kernel)
      (show Tick cache rate shape 292 5 1 (-529434898032644914) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 292 6 1 (-8272208402202062556) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 292 7 1 (-747710734057778164) from by decide +kernel)
      (show Tick cache rate shape 292 8 1 (27976532729090513358) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 292 9 1 (-66264764598037825700) from by decide +kernel)
      (show Tick cache rate shape 292 10 1 (932990940284696208) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 292 11 1 (15067905403245230008) from by decide +kernel)
      (show Tick cache rate shape 292 12 1 (-1747415278925385815) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 292 13 1 (-22901187102686641688) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 292 14 1 (308719402585739852) from by decide +kernel)
      (show Tick cache rate shape 292 15 1 (-64166290794802038987) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 292 16 1 (-39718078257720827556) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 292 17 1 (43696242640454338468) from by decide +kernel)
      (show Tick cache rate shape 292 18 1 (26748097935379072366) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 292 19 1 (35347809455487014785) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 292 20 1 (72946911914568922442) from by decide +kernel)
      (show Tick cache rate shape 292 21 1 (-46392600337677012663) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 292 22 1 (22515886767207044821) from by decide +kernel)
      (show Tick cache rate shape 292 23 1 (91592037120722336301) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 292 24 1 (-972754360102882816) from by decide +kernel)
      (show Tick cache rate shape 292 25 1 (-39578565885313086049) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 292 26 1 (-26531130153923415722) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 292 27 1 (-3010491168916288833) from by decide +kernel)
      (show Tick cache rate shape 292 28 1 (9819501512817143685) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 292 29 1 (58212919496121411328) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 292 30 1 (-11312374875978577680) from by decide +kernel)
      (show Tick cache rate shape 292 31 1 (-51107900099387170150) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 292 32 1 (41008343684246656689) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 292 33 1 (66482812892678237742) from by decide +kernel)
      (show Tick cache rate shape 292 34 1 (30124255782793492785) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 292 35 1 (-49210442594219158651) from by decide +kernel)
      (show Tick cache rate shape 292 36 1 (23180185964706989718) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 292 37 1 (-41085285396975976776) from by decide +kernel)
      (show Tick cache rate shape 292 38 1 (-30383644501900513650) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 292 39 1 (-111369899155023703756) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 292 40 1 (69244110404264588256) from by decide +kernel)
      (show Tick cache rate shape 292 41 1 (38471062989853205904) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 292 42 1 (-16699740801752110520) from by decide +kernel)
      (show Tick cache rate shape 292 43 1 (-107137817986821312125) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 292 44 1 (-87160053149468768222) from by decide +kernel)
      (show Tick cache rate shape 292 45 1 (30340737669715540497) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 292 46 1 (22399031920285990026) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 292 47 1 (13746144426469827292) from by decide +kernel)
      (show Tick cache rate shape 292 48 1 (61425323541297654243) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 292 49 1 (-21343683249326883933) from by decide +kernel)
      (show Tick cache rate shape 292 50 1 (77939249256519706966) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 292 51 1 (-47260659583086690603) from by decide +kernel)
      (show Tick cache rate shape 292 52 1 (8651360775054740899) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 292 53 1 (3876948139159425664) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 292 54 1 (630515444081223353) from by decide +kernel)
      (show Tick cache rate shape 292 55 1 (39292880779696128193) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 292 56 1 (8728174583030481619) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 292 57 1 (-14588957580244812643) from by decide +kernel)
      (show Tick cache rate shape 292 58 1 (-19638292930008991071) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 292 59 1 (82778857878449334184) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 292 60 1 (-176311539777737341814) from by decide +kernel)
      (show Tick cache rate shape 292 61 1 (-189558613108338348647) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 292 62 1 (-2451285848184502437) from by decide +kernel)
      (show Tick cache rate shape 292 63 1 (94544055344221165378) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 292 64 1 (-103276474219604836549) from by decide +kernel)
      (show Tick cache rate shape 292 65 1 (268884465464540296052) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 292 66 1 (-69051124893625262559) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 292 67 1 (16575896158542456082) from by decide +kernel)
      (show Tick cache rate shape 292 68 1 (205653914012035942997) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 292 69 1 (134207986591901257018) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 292 70 1 (191151807099482496910) from by decide +kernel)
      (show Tick cache rate shape 292 71 1 (125152528512379922279) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 292 72 1 (-38624402687724756298) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 292 73 1 (1231592632711547311) from by decide +kernel)
      (show Tick cache rate shape 292 74 1 (-107930027657528202211) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 292 75 1 (-133828519885831309466) from by decide +kernel)
      (show Tick cache rate shape 292 76 1 (-118623071287072845743) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 292 77 1 (-113499005049362271465) from by decide +kernel)
      (show Tick cache rate shape 292 78 1 (-90449730872144894379) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 292 79 1 (-284262930159107855526) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 292 80 1 (88951452698855052215) from by decide +kernel)
      (show Tick cache rate shape 292 81 1 (108830123797786602165) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 292 82 1 (226953687572482819381) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 292 83 1 (-320465332698001253286) from by decide +kernel)
      (show Tick cache rate shape 292 84 1 (81945848032197287806) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 292 85 1 (-143988202913971287167) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 292 86 1 (31202600069830634664) from by decide +kernel)
      (show Tick cache rate shape 292 87 1 (3736087415938767392) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 292 88 1 (100548369141722704560) from by decide +kernel)
      (show Tick cache rate shape 292 89 1 (76095527253267413017) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 292 90 1 (35425031753324526837) from by decide +kernel)
      (show Tick cache rate shape 292 91 1 (-93211799284485367279) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 292 92 1 (165770661934403354297) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 292 93 1 (-53496585871187206889) from by decide +kernel)
      (show Tick cache rate shape 292 94 1 (-209337449019195900718) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 292 95 1 (249121531374393529857) from by decide +kernel)
      (show Tick cache rate shape 292 96 1 (-53704155857278815846) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 292 97 1 (-2120774713956905075) from by decide +kernel)
      (show Tick cache rate shape 292 98 1 (115460671275764480117) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 292 99 1 (-292409275245095564910) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 292 100 1 (67368873487385683212) from by decide +kernel)
      (show Tick cache rate shape 292 101 1 (-3399206751981197671) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 292 102 1 (228517897988712261981) from by decide +kernel)
      (show Tick cache rate shape 292 103 1 (-124184017198633892331) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 292 104 1 (1900104755855140953) from by decide +kernel)
      (show Tick cache rate shape 292 105 1 (21307648995009297991) from by decide +kernel))))))))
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
theorem side0Eq : side0.val = DualInput.data 2331 3498 49152 26905837443390461403645167590230389255510502018474657845950059570447 0 := by
  rw [side0.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 2331 3498 49152 26905837443390461403645167590230389255510502018474657845950059570447 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 2331 3498 49152 26905837443390461403645167590230389255510502018474657845950059570447 1 := by
  rw [side1.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 2331 3498 49152 26905837443390461403645167590230389255510502018474657845950059570447 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 2331 3498 49152 26905837443390461403645167590230389255510502018474657845950059570447 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 0 0 :=
  (DualInput.spec (b := 0) (q := 0) (a := 2331) (c := 3498) (t := 49152) (z := 26905837443390461403645167590230389255510502018474657845950059570447)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 0 0 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 0) (q := 0) (a := 2331) (c := 3498) (t := 49152) (z := 26905837443390461403645167590230389255510502018474657845950059570447)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 0 0 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 0 0 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 0 0 40))) 0) y r) := by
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
  exact jet_orders (k:=1) (first:=2331) (stop:=95639) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 0 0) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 0 0) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 0 0 := by
  unfold rootPack
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7618 (group (batchLow 0 0))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 0 0).1/Imin ≤ (11:ℝ)/10^18 := by
  refine low_root_coarse (xs:=[root]) (limit:=11) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 0 0).2/Imin ≤ (10:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=10) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R00


namespace Outer186.R08
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7618 55 128 (fun j => if j=0 then 22247 else 0) Lines0U128.read (saved factors [
  ⟨(0,0,95639),source0⟩,
  ⟨(1,22247,73392),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 13 6442 (radiusData >>> (lanes*89197))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := keptPrice 0 8 89197 95639 radFactor.val central0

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
      (show Tick cache rr shape 283 106 6 (18025240) from by decide +kernel)
      (show Tick cache rr shape 283 112 6 (-60994670) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 283 118 6 (51497683) from by decide +kernel)
      (show Tick cache rr shape 283 124 6 (18812242) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 283 130 6 (-27734112) from by decide +kernel)
      (show Tick cache rr shape 283 136 6 (-3035776) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 283 142 6 (-1881082) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 283 148 6 (284299) from by decide +kernel)
      (show Tick cache rr shape 283 154 5 (5192484) from by decide +kernel)))))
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
      (show Tick cache rate shape 330 0 1 (36213257953631903985) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 1 1 (17064700555587024766) from by decide +kernel)
      (show Tick cache rate shape 330 2 1 (-14501844147579714502) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 3 1 (27144782900025626284) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 4 1 (44481010162318186) from by decide +kernel)
      (show Tick cache rate shape 330 5 1 (98209469426843302011) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 6 1 (43479667610632660090) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 7 1 (-110283862213737006572) from by decide +kernel)
      (show Tick cache rate shape 330 8 1 (41782082501027881571) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 9 1 (25353514666876150427) from by decide +kernel)
      (show Tick cache rate shape 330 10 1 (50894143787731658255) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 11 1 (-287206676348771134927) from by decide +kernel)
      (show Tick cache rate shape 330 12 1 (9092027072682620947) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 13 1 (-156402006649707737342) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 14 1 (12485346457824950980) from by decide +kernel)
      (show Tick cache rate shape 330 15 1 (-118425750666564676046) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 16 1 (-9639149110412332342) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 17 1 (371561376710059513360) from by decide +kernel)
      (show Tick cache rate shape 330 18 1 (150865761667206252296) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 19 1 (13981853920839299774) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 20 1 (50072831631320824733) from by decide +kernel)
      (show Tick cache rate shape 330 21 1 (80949515947075321576) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 22 1 (196391881372262984210) from by decide +kernel)
      (show Tick cache rate shape 330 23 1 (155031117737416155720) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 24 1 (-206392486542204104387) from by decide +kernel)
      (show Tick cache rate shape 330 25 1 (-130950936729663348586) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 26 1 (-14144946933808890925) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 27 1 (12424676037285598079) from by decide +kernel)
      (show Tick cache rate shape 330 28 1 (10023601494309114145) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 29 1 (-49436843799114222062) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 30 1 (-333556504106194073703) from by decide +kernel)
      (show Tick cache rate shape 330 31 1 (-390718225802767036873) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 32 1 (85400213773546142377) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 33 1 (251560660958107495127) from by decide +kernel)
      (show Tick cache rate shape 330 34 1 (199161070623024843827) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 35 1 (-16261551805730197281) from by decide +kernel)
      (show Tick cache rate shape 330 36 1 (18013822012883916714) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 37 1 (-16906835281378705611) from by decide +kernel)
      (show Tick cache rate shape 330 38 1 (-19477510337985813867) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 39 1 (45545758821171249667) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 40 1 (312913420537855156647) from by decide +kernel)
      (show Tick cache rate shape 330 41 1 (4810171887831830552) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 42 1 (-22332698777138929297) from by decide +kernel)
      (show Tick cache rate shape 330 43 1 (-219225224105485057968) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 44 1 (-326722946818626102663) from by decide +kernel)
      (show Tick cache rate shape 330 45 1 (18451797434965785633) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 46 1 (24334644529236714752) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 47 1 (4140351974724517452) from by decide +kernel)
      (show Tick cache rate shape 330 48 1 (27146902146624132081) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 49 1 (-6366446826005327147) from by decide +kernel)
      (show Tick cache rate shape 330 50 1 (144938039053230298602) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 51 1 (-27709766614352937651) from by decide +kernel)
      (show Tick cache rate shape 330 52 1 (3179507749762050684) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 53 1 (1098163075405365447) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 54 1 (-17049783170031407092) from by decide +kernel)
      (show Tick cache rate shape 330 55 1 (108260581097085631330) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 56 1 (35511146046675699069) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 57 1 (-80703851411036794839) from by decide +kernel)
      (show Tick cache rate shape 330 58 1 (-353789299278046893) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 59 1 (69316800065909412213) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 60 1 (-202601321490469087697) from by decide +kernel)
      (show Tick cache rate shape 330 61 1 (-151176525320566931106) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 62 1 (42986624146472723704) from by decide +kernel)
      (show Tick cache rate shape 330 63 1 (77983405949468153794) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 64 1 (-127443330490931039884) from by decide +kernel)
      (show Tick cache rate shape 330 65 1 (267350700759068144418) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 66 1 (-54926894291385804665) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 67 1 (102458822047537624812) from by decide +kernel)
      (show Tick cache rate shape 330 68 1 (242134323998786101783) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 69 1 (120553861819587959966) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 70 1 (281584728357618191589) from by decide +kernel)
      (show Tick cache rate shape 330 71 1 (113280601013909169973) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 72 1 (-33147067043840743833) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 73 1 (344221131474275130) from by decide +kernel)
      (show Tick cache rate shape 330 74 1 (-318141127127211868789) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 75 1 (-289039682106969611811) from by decide +kernel)
      (show Tick cache rate shape 330 76 1 (-96216612699621627770) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 77 1 (-107638397069182230929) from by decide +kernel)
      (show Tick cache rate shape 330 78 1 (-98572783604157715453) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 79 1 (-351625790676626845502) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 80 1 (79261682109806007085) from by decide +kernel)
      (show Tick cache rate shape 330 81 1 (265458014845903955561) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 82 1 (279183353040098019709) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 83 1 (-322066825624273178184) from by decide +kernel)
      (show Tick cache rate shape 330 84 1 (69545619133114036692) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 85 1 (-308915127754594411411) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 86 1 (52701855004267612688) from by decide +kernel)
      (show Tick cache rate shape 330 87 1 (24580723198231182218) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 88 1 (233697262732609894752) from by decide +kernel)
      (show Tick cache rate shape 330 89 1 (119444803128247612328) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 90 1 (30799138671017638239) from by decide +kernel)
      (show Tick cache rate shape 330 91 1 (-122813882809926617521) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 92 1 (166480790779051560678) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 93 1 (-42522299424234942985) from by decide +kernel)
      (show Tick cache rate shape 330 94 1 (-416849970199265643181) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 95 1 (440361697669221682527) from by decide +kernel)
      (show Tick cache rate shape 330 96 1 (-75413057738328406933) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 97 1 (-19409448128821125685) from by decide +kernel)
      (show Tick cache rate shape 330 98 1 (194139103862751718756) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 99 1 (-421849392344342083416) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 100 1 (78365330111644979958) from by decide +kernel)
      (show Tick cache rate shape 330 101 1 (14584365419720639969) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 102 1 (267913099375490071340) from by decide +kernel)
      (show Tick cache rate shape 330 103 1 (-115050464792531674164) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 104 1 (-637561379452262150) from by decide +kernel)
      (show Tick cache rate shape 330 105 1 (15462064223242369362) from by decide +kernel))))))))
    (by decide +kernel) (by decide +kernel)

theorem step4Eq : step4.val = Low.state qq.val 4 := by
  rw [step4.property,Low.base_eq qq.val,Low.steps_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side0Eq : side0.val = DualInput.data 22247 24271 49152 26951923624774659007792663864188465100202029602862955679252613275604 0 := by
  rw [side0.property,tilted.property,tailE.property,step4Eq,qq.property]
  exact Low.finish_eq 22247 24271 49152 26951923624774659007792663864188465100202029602862955679252613275604 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 22247 24271 49152 26951923624774659007792663864188465100202029602862955679252613275604 1 := by
  rw [side1.property,tilted.property,tailE.property,step4Eq,qq.property]
  exact Low.finish_eq 22247 24271 49152 26951923624774659007792663864188465100202029602862955679252613275604 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 22247 24271 49152 26951923624774659007792663864188465100202029602862955679252613275604 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 0 8 :=
  (DualInput.spec (b := 0) (q := 8) (a := 22247) (c := 24271) (t := 49152) (z := 26951923624774659007792663864188465100202029602862955679252613275604)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 0 8 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 0) (q := 8) (a := 22247) (c := 24271) (t := 49152) (z := 26951923624774659007792663864188465100202029602862955679252613275604)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 0 8 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 0 8 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 0 8 40))) 0) y r) := by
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
  exact jet_orders (k:=1) (first:=22247) (stop:=95639) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 0 8) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 0 8) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 0 8 := by
  unfold rootPack
  rw [kept_eq 0 8 89197 95639 radFactor.val central0 central0_eq]
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7618 (group (batchLow 0 8))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 0 8).1/Imin ≤ (7260461043003:ℝ)/10^18 := by
  refine low_root_coarse (xs:=[root]) (limit:=7260461043003) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 0 8).2/Imin ≤ (2875471614189:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=2875471614189) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R08


namespace Outer186.R23
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7782 56 155 (fun _ => 0) (linesOf table 1 155) (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,202,98062),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 8 253 (radiusData >>> (lanes*98011))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := lowPrice 1 6 98011 98264 radFactor.val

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
      (show Tick cache rate shape 302 0 1 (20294083471697) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 1 1 (492261242025) from by decide +kernel)
      (show Tick cache rate shape 302 2 1 (44760383578) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 302 3 1 (128638636627) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 4 1 (4554690956) from by decide +kernel)
      (show Tick cache rate shape 302 5 1 (3812784883) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 6 1 (3543038201) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 7 1 (6143882986) from by decide +kernel)
      (show Tick cache rate shape 302 8 1 (225343119686) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 9 1 (5811680560) from by decide +kernel)
      (show Tick cache rate shape 302 10 1 (166689190) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 11 1 (562096385) from by decide +kernel)
      (show Tick cache rate shape 302 12 1 (15954200989) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 13 1 (35358563630) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 14 1 (166698287147) from by decide +kernel)
      (show Tick cache rate shape 302 15 1 (5781415691) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 302 16 1 (522500868) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 17 1 (2190482722) from by decide +kernel)
      (show Tick cache rate shape 302 18 1 (1834992675) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 19 1 (5809953488) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 20 1 (538361714) from by decide +kernel)
      (show Tick cache rate shape 302 21 1 (1739662980) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 22 1 (10711168073) from by decide +kernel)
      (show Tick cache rate shape 302 23 1 (319777089) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 24 1 (109755613) from by decide +kernel)
      (show Tick cache rate shape 302 25 1 (2315750081) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 26 1 (189963684) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 27 1 (311198482) from by decide +kernel)
      (show Tick cache rate shape 302 28 1 (242604284) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 302 29 1 (111355240) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 30 1 (-180763337) from by decide +kernel)
      (show Tick cache rate shape 302 31 1 (-199562210) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 32 1 (256360679) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 33 1 (403048516) from by decide +kernel)
      (show Tick cache rate shape 302 34 1 (1367608884) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 35 1 (279516676) from by decide +kernel)
      (show Tick cache rate shape 302 36 1 (641842696) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 37 1 (124287031) from by decide +kernel)
      (show Tick cache rate shape 302 38 1 (-13907944) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 39 1 (194787379) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 40 1 (1143918393) from by decide +kernel)
      (show Tick cache rate shape 302 41 1 (10107008) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 42 1 (8620723) from by decide +kernel)
      (show Tick cache rate shape 302 43 1 (-67641322) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 44 1 (-12846311) from by decide +kernel)
      (show Tick cache rate shape 302 45 1 (79009757) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 46 1 (244650976) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 47 1 (212018112) from by decide +kernel)
      (show Tick cache rate shape 302 48 1 (115998688) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 49 1 (270162) from by decide +kernel)
      (show Tick cache rate shape 302 50 1 (302642268) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 51 1 (7032378) from by decide +kernel)
      (show Tick cache rate shape 302 52 1 (55957074) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 53 1 (532886676203883) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 54 1 (12793541148285) from by decide +kernel)
      (show Tick cache rate shape 302 55 1 (3315072796755) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 302 56 1 (95101274599) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 57 1 (85413465675) from by decide +kernel)
      (show Tick cache rate shape 302 58 1 (27483582520) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 59 1 (701825881121) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 60 1 (19247888979) from by decide +kernel)
      (show Tick cache rate shape 302 61 1 (18531339214) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 62 1 (852458102) from by decide +kernel)
      (show Tick cache rate shape 302 63 1 (19071247455) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 64 1 (9718859170) from by decide +kernel)
      (show Tick cache rate shape 302 65 1 (4504810934) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 66 1 (1515518018) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 67 1 (14111665669) from by decide +kernel)
      (show Tick cache rate shape 302 68 1 (9936914432) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 302 69 1 (-462287995) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 70 1 (54030722990) from by decide +kernel)
      (show Tick cache rate shape 302 71 1 (3030419822) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 72 1 (2722499444) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 73 1 (7515020623) from by decide +kernel)
      (show Tick cache rate shape 302 74 1 (900769348976) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 75 1 (43192649820) from by decide +kernel)
      (show Tick cache rate shape 302 76 1 (3710155672) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 77 1 (-55586573) from by decide +kernel)
      (show Tick cache rate shape 302 78 1 (-4402235930) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 79 1 (4777299779) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 80 1 (137145551) from by decide +kernel)
      (show Tick cache rate shape 302 81 1 (45318611991) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 302 82 1 (9591371828) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 83 1 (-1551820161) from by decide +kernel)
      (show Tick cache rate shape 302 84 1 (1793494775) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 85 1 (57953541088) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 86 1 (5904817697) from by decide +kernel)
      (show Tick cache rate shape 302 87 1 (4259301170246) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 88 1 (269000236654) from by decide +kernel)
      (show Tick cache rate shape 302 89 1 (15628067385) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 90 1 (2004897144) from by decide +kernel)
      (show Tick cache rate shape 302 91 1 (-375117026) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 92 1 (2658745808) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 93 1 (-58133690) from by decide +kernel)
      (show Tick cache rate shape 302 94 1 (-4704187526) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 95 1 (27948545638) from by decide +kernel)
      (show Tick cache rate shape 302 96 1 (241637357) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 97 1 (1147297979607) from by decide +kernel)
      (show Tick cache rate shape 302 98 1 (33658314656) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 99 1 (-70602116) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 100 1 (5919034837) from by decide +kernel)
      (show Tick cache rate shape 302 101 1 (402086339979) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 102 1 (7243204317) from by decide +kernel)
      (show Tick cache rate shape 302 103 1 (214929258) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 104 1 (114694598156) from by decide +kernel)
      (show Tick cache rate shape 302 105 1 (1336672822) from by decide +kernel))))))))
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
theorem side0Eq : side0.val = DualInput.data 202 405 46580 26497690043612045712445915494092552237749846343546168083138347344323 0 := by
  rw [side0.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 202 405 46580 26497690043612045712445915494092552237749846343546168083138347344323 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 202 405 46580 26497690043612045712445915494092552237749846343546168083138347344323 1 := by
  rw [side1.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 202 405 46580 26497690043612045712445915494092552237749846343546168083138347344323 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 202 405 46580 26497690043612045712445915494092552237749846343546168083138347344323 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 1 6 :=
  (DualInput.spec (b := 1) (q := 6) (a := 202) (c := 405) (t := 46580) (z := 26497690043612045712445915494092552237749846343546168083138347344323)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 1 6 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 1) (q := 6) (a := 202) (c := 405) (t := 46580) (z := 26497690043612045712445915494092552237749846343546168083138347344323)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 1 6 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 1 6 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 1 6 40))) 1) y r) := by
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
  exact jet_orders (k:=1) (first:=202) (stop:=98264) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 1 6) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 1 6) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 1 6 := by
  unfold rootPack
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7782 (group (batchLow 1 6))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 1 6).1/Imin ≤ (1:ℝ)/10^18 := by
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
theorem faceResult : (outerAmounts 1 6).2/Imin ≤ (10303:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=10303) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R23


namespace Outer186.R31
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7782 52 128 (fun j => if j=0 then 5644 else 0) Lines1U128.read (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,5644,92620),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 12 2665 (radiusData >>> (lanes*95599))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := keptPrice 1 14 95599 98264 radFactor.val central1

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
      (show Tick cache rr shape 270 106 6 (1864781) from by decide +kernel)
      (show Tick cache rr shape 270 112 6 (-14629681) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 270 118 6 (16082216) from by decide +kernel)
      (show Tick cache rr shape 270 124 6 (3585273) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 270 130 6 (-2428560) from by decide +kernel)
      (show Tick cache rr shape 270 136 6 (-6249982) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 270 142 6 (-837882) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 270 148 6 (-985236) from by decide +kernel)
      (show Tick cache rr shape 270 154 5 (3647882) from by decide +kernel)))))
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
      (show Tick cache rate shape 313 0 1 (18109092138109696626) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 313 1 1 (10555423587294836554) from by decide +kernel)
      (show Tick cache rate shape 313 2 1 (6156984702855147591) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 313 3 1 (94520071457120434229) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 313 4 1 (12774015733750871485) from by decide +kernel)
      (show Tick cache rate shape 313 5 1 (-26280457789017724254) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 313 6 1 (-179194909839717824439) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 313 7 1 (2167883432601569276) from by decide +kernel)
      (show Tick cache rate shape 313 8 1 (432554406259200590980) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 313 9 1 (-1052674351644379809581) from by decide +kernel)
      (show Tick cache rate shape 313 10 1 (107636388503404972218) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 313 11 1 (328314317517919197123) from by decide +kernel)
      (show Tick cache rate shape 313 12 1 (-32674044738771572182) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 313 13 1 (-301913755062188153100) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 313 14 1 (-2163895105067638968) from by decide +kernel)
      (show Tick cache rate shape 313 15 1 (-1034359823254507200475) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 313 16 1 (-691639632556331613001) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 313 17 1 (608014416176153183043) from by decide +kernel)
      (show Tick cache rate shape 313 18 1 (397924867074940877781) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 313 19 1 (564966284778894124140) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 313 20 1 (1138684471928816686395) from by decide +kernel)
      (show Tick cache rate shape 313 21 1 (-824931291909924629090) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 313 22 1 (314041308943567287884) from by decide +kernel)
      (show Tick cache rate shape 313 23 1 (1485049012235104402013) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 313 24 1 (34307345489030180919) from by decide +kernel)
      (show Tick cache rate shape 313 25 1 (-637065619306133739470) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 313 26 1 (-420551862545211469871) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 313 27 1 (-58954126861425529376) from by decide +kernel)
      (show Tick cache rate shape 313 28 1 (165827576791716486490) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 313 29 1 (1016194746366584657204) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 313 30 1 (-79149568813151785956) from by decide +kernel)
      (show Tick cache rate shape 313 31 1 (-767310293803385204831) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 313 32 1 (671068246670292894476) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 313 33 1 (1083950040482271371572) from by decide +kernel)
      (show Tick cache rate shape 313 34 1 (472619267799189868427) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 313 35 1 (-815737233028518914311) from by decide +kernel)
      (show Tick cache rate shape 313 36 1 (386336155606694439527) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 313 37 1 (-672461880756373954577) from by decide +kernel)
      (show Tick cache rate shape 313 38 1 (-508409951737722916745) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 313 39 1 (-1890489583612094747140) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 313 40 1 (1130951062405250096467) from by decide +kernel)
      (show Tick cache rate shape 313 41 1 (633231811540563746367) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 313 42 1 (-279413578195591283690) from by decide +kernel)
      (show Tick cache rate shape 313 43 1 (-1786931353575080520909) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 313 44 1 (-1451898954662552502568) from by decide +kernel)
      (show Tick cache rate shape 313 45 1 (492447267919243834490) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 313 46 1 (373452680439572161024) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 313 47 1 (222312048704373758905) from by decide +kernel)
      (show Tick cache rate shape 313 48 1 (1022262420656917065746) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 313 49 1 (-342613485143703948832) from by decide +kernel)
      (show Tick cache rate shape 313 50 1 (1317403402891983651291) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 313 51 1 (-779974784538346129879) from by decide +kernel)
      (show Tick cache rate shape 313 52 1 (137617919874603426690) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 313 53 1 (26126224098584078472) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 313 54 1 (10801141365125334506) from by decide +kernel)
      (show Tick cache rate shape 313 55 1 (235557503720339605689) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 313 56 1 (49277737771067436030) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 313 57 1 (-160213510142213741399) from by decide +kernel)
      (show Tick cache rate shape 313 58 1 (-149852764814298298595) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 313 59 1 (601588359640405405727) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 313 60 1 (-1262721672487947429013) from by decide +kernel)
      (show Tick cache rate shape 313 61 1 (-1428567164690503792298) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 313 62 1 (90489027579923384009) from by decide +kernel)
      (show Tick cache rate shape 313 63 1 (688475896240562463222) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 313 64 1 (-790695056460537163088) from by decide +kernel)
      (show Tick cache rate shape 313 65 1 (2009199762493641026190) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 313 66 1 (-497423275946073362473) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 313 67 1 (186349352942277629664) from by decide +kernel)
      (show Tick cache rate shape 313 68 1 (1460113888945644142096) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 313 69 1 (1012327187622318964569) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 313 70 1 (1342053862520155711659) from by decide +kernel)
      (show Tick cache rate shape 313 71 1 (965407480957327625439) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 313 72 1 (-279438766260703003661) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 313 73 1 (9034497001342662252) from by decide +kernel)
      (show Tick cache rate shape 313 74 1 (-706885264360787321513) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 313 75 1 (-1030840134269701065401) from by decide +kernel)
      (show Tick cache rate shape 313 76 1 (-865536431467918507991) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 313 77 1 (-850873764687916599822) from by decide +kernel)
      (show Tick cache rate shape 313 78 1 (-644132951963164803598) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 313 79 1 (-2118979569892486353052) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 313 80 1 (642693650250087175942) from by decide +kernel)
      (show Tick cache rate shape 313 81 1 (764419733865002954938) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 313 82 1 (1738480983973216836659) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 313 83 1 (-2462149214343011689031) from by decide +kernel)
      (show Tick cache rate shape 313 84 1 (606794781865750843263) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 313 85 1 (-1055815522880777611445) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 313 86 1 (230318180446848024468) from by decide +kernel)
      (show Tick cache rate shape 313 87 1 (16190767825297077473) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 313 88 1 (691049957466244355390) from by decide +kernel)
      (show Tick cache rate shape 313 89 1 (569116137101166493191) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 313 90 1 (260739960027293970856) from by decide +kernel)
      (show Tick cache rate shape 313 91 1 (-702279062702704568501) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 313 92 1 (1239462572788323187270) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 313 93 1 (-390315898400001133578) from by decide +kernel)
      (show Tick cache rate shape 313 94 1 (-1510971569307431175331) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 313 95 1 (1875029628159638375482) from by decide +kernel)
      (show Tick cache rate shape 313 96 1 (-399291493194260775679) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 313 97 1 (-9607761718096241635) from by decide +kernel)
      (show Tick cache rate shape 313 98 1 (860383881938456079264) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 313 99 1 (-2235994839179270652971) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 313 100 1 (502573084380881277897) from by decide +kernel)
      (show Tick cache rate shape 313 101 1 (-26048239542855554643) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 313 102 1 (1746710270678756548778) from by decide +kernel)
      (show Tick cache rate shape 313 103 1 (-918451158901780255395) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 313 104 1 (13741924046759105603) from by decide +kernel)
      (show Tick cache rate shape 313 105 1 (154577863069699878034) from by decide +kernel))))))))
    (by decide +kernel) (by decide +kernel)

theorem step5Eq : step5.val = Low.state qq.val 5 := by
  rw [step5.property,Low.base_eq qq.val,Low.steps_eq]

theorem step10Eq : step10.val = Low.state qq.val 10 := by
  rw [step10.property,step5Eq,Low.steps_eq]

theorem step15Eq : step15.val = Low.state qq.val 15 := by
  rw [step15.property,step10Eq,Low.steps_eq]

theorem step17Eq : step17.val = Low.state qq.val 17 := by
  rw [step17.property,step15Eq,Low.steps_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side0Eq : side0.val = DualInput.data 5644 6774 46580 26931876462972121387285230394661282265632166597191852832372668045610 0 := by
  rw [side0.property,tilted.property,tailE.property,step17Eq,qq.property]
  exact Low.finish_eq 5644 6774 46580 26931876462972121387285230394661282265632166597191852832372668045610 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 5644 6774 46580 26931876462972121387285230394661282265632166597191852832372668045610 1 := by
  rw [side1.property,tilted.property,tailE.property,step17Eq,qq.property]
  exact Low.finish_eq 5644 6774 46580 26931876462972121387285230394661282265632166597191852832372668045610 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 5644 6774 46580 26931876462972121387285230394661282265632166597191852832372668045610 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 1 14 :=
  (DualInput.spec (b := 1) (q := 14) (a := 5644) (c := 6774) (t := 46580) (z := 26931876462972121387285230394661282265632166597191852832372668045610)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 1 14 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 1) (q := 14) (a := 5644) (c := 6774) (t := 46580) (z := 26931876462972121387285230394661282265632166597191852832372668045610)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 1 14 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 1 14 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 1 14 40))) 1) y r) := by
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
  exact jet_orders (k:=1) (first:=5644) (stop:=98264) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 1 14) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 1 14) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 1 14 := by
  unfold rootPack
  rw [kept_eq 1 14 95599 98264 radFactor.val central1 central1_eq]
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7782 (group (batchLow 1 14))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 1 14).1/Imin ≤ (260216687:ℝ)/10^18 := by
  refine low_root_coarse (xs:=[root]) (limit:=260216687) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 1 14).2/Imin ≤ (37159538:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=37159538) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R31
