import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R04
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.PriceTables
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.JetData
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R19
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R27
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R35Core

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

Certified prices and their integral bounds for rows 4, 19, 27, 35.
-/


namespace Outer186.R04
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7618 58 128 (fun j => if j=0 then 11704 else 0) Lines0U128.read (saved factors [
  ⟨(0,0,95639),source0⟩,
  ⟨(1,11704,83935),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 13 6442 (radiusData >>> (lanes*89197))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := keptPrice 0 4 89197 95639 radFactor.val central0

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
      (show Tick cache rr shape 276 106 6 (8775165) from by decide +kernel)
      (show Tick cache rr shape 276 112 6 (-31910380) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 276 118 6 (28683775) from by decide +kernel)
      (show Tick cache rr shape 276 124 6 (7264779) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 276 130 6 (-12956790) from by decide +kernel)
      (show Tick cache rr shape 276 136 6 (-1770598) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 276 142 6 (-589996) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 276 148 6 (-177931) from by decide +kernel)
      (show Tick cache rr shape 276 154 5 (2793023) from by decide +kernel)))))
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
      (show Tick cache rate shape 322 0 1 (24415698107698510824) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 322 1 1 (9842809669248349561) from by decide +kernel)
      (show Tick cache rate shape 322 2 1 (-634683192939819195) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 322 3 1 (74871233640048463540) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 322 4 1 (5143951475352135785) from by decide +kernel)
      (show Tick cache rate shape 322 5 1 (457072921323096676) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 322 6 1 (-49015759604365350214) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 322 7 1 (-50214014768145090235) from by decide +kernel)
      (show Tick cache rate shape 322 8 1 (140309841173087930550) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 322 9 1 (-293395590203452486579) from by decide +kernel)
      (show Tick cache rate shape 322 10 1 (33845803371321307308) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 322 11 1 (87470039920182310980) from by decide +kernel)
      (show Tick cache rate shape 322 12 1 (-11412730593876342743) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 322 13 1 (-227314484294379110549) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 322 14 1 (932488497952992929) from by decide +kernel)
      (show Tick cache rate shape 322 15 1 (-359253184705048546307) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 322 16 1 (-201532416575451407967) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 322 17 1 (411104945016666974890) from by decide +kernel)
      (show Tick cache rate shape 322 18 1 (256274286028055083214) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 322 19 1 (165789517374923825834) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 322 20 1 (366051336024752733822) from by decide +kernel)
      (show Tick cache rate shape 322 21 1 (-326899359727832995929) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 322 22 1 (224486060039160509624) from by decide +kernel)
      (show Tick cache rate shape 322 23 1 (526474357218491905535) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 322 24 1 (-102514263481314243236) from by decide +kernel)
      (show Tick cache rate shape 322 25 1 (-356370965167318703995) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 322 26 1 (-118687748920472986908) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 322 27 1 (18163120098629985521) from by decide +kernel)
      (show Tick cache rate shape 322 28 1 (74596937241912703268) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 322 29 1 (230247177480749337521) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 322 30 1 (-215599596217179994191) from by decide +kernel)
      (show Tick cache rate shape 322 31 1 (-500062845250752578835) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 322 32 1 (259049725042564838037) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 322 33 1 (523908179929583516477) from by decide +kernel)
      (show Tick cache rate shape 322 34 1 (283494357922693601454) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 322 35 1 (-195107616779547473727) from by decide +kernel)
      (show Tick cache rate shape 322 36 1 (178985307492021674249) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 322 37 1 (-221451287168006202458) from by decide +kernel)
      (show Tick cache rate shape 322 38 1 (-211787182904427737524) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 322 39 1 (-553176485641178637865) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 322 40 1 (615521413817946951620) from by decide +kernel)
      (show Tick cache rate shape 322 41 1 (141167554072782666740) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 322 42 1 (-127112443392235215215) from by decide +kernel)
      (show Tick cache rate shape 322 43 1 (-687524007568981678541) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 322 44 1 (-709294781816840301966) from by decide +kernel)
      (show Tick cache rate shape 322 45 1 (159578699479910954679) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 322 46 1 (152436368809210200719) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 322 47 1 (65130434493595963006) from by decide +kernel)
      (show Tick cache rate shape 322 48 1 (333375720636445673527) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 322 49 1 (-99145684622496586351) from by decide +kernel)
      (show Tick cache rate shape 322 50 1 (510067394751920084826) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 322 51 1 (-245971679644193250163) from by decide +kernel)
      (show Tick cache rate shape 322 52 1 (39493957357015185248) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 322 53 1 (6095706360543840423) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 322 54 1 (4475364458840325043) from by decide +kernel)
      (show Tick cache rate shape 322 55 1 (104976373146016231641) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 322 56 1 (43487654352811289356) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 322 57 1 (-23462515191156297197) from by decide +kernel)
      (show Tick cache rate shape 322 58 1 (-95039292865954041740) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 322 59 1 (146355976904231139013) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 322 60 1 (-248016863548427429812) from by decide +kernel)
      (show Tick cache rate shape 322 61 1 (-368679747184269524317) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 322 62 1 (45901291079946533611) from by decide +kernel)
      (show Tick cache rate shape 322 63 1 (153611401493669403617) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 322 64 1 (-175275849667131861555) from by decide +kernel)
      (show Tick cache rate shape 322 65 1 (517889267196761146675) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 322 66 1 (-109256892658372043019) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 322 67 1 (-33897714161083346002) from by decide +kernel)
      (show Tick cache rate shape 322 68 1 (326832229666600143328) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 322 69 1 (172932557119906411212) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 322 70 1 (520334832573514469117) from by decide +kernel)
      (show Tick cache rate shape 322 71 1 (263490709952685977893) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 322 72 1 (-180343849559344321653) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 322 73 1 (32617397938777535841) from by decide +kernel)
      (show Tick cache rate shape 322 74 1 (-300010094750864691202) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 322 75 1 (-261082319993360440190) from by decide +kernel)
      (show Tick cache rate shape 322 76 1 (-161584552471756780799) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 322 77 1 (-204015390737341248020) from by decide +kernel)
      (show Tick cache rate shape 322 78 1 (-329289722396576323996) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 322 79 1 (-429906887630638527298) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 322 80 1 (104441407289249625870) from by decide +kernel)
      (show Tick cache rate shape 322 81 1 (296369622098035444520) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 322 82 1 (552694821250379967993) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 322 83 1 (-677056930661217150300) from by decide +kernel)
      (show Tick cache rate shape 322 84 1 (146889825232984212302) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 322 85 1 (-362218606407627827593) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 322 86 1 (67195306800864686282) from by decide +kernel)
      (show Tick cache rate shape 322 87 1 (9122853844537372299) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 322 88 1 (285346464136254344273) from by decide +kernel)
      (show Tick cache rate shape 322 89 1 (171298054291691036255) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 322 90 1 (55933862059337715001) from by decide +kernel)
      (show Tick cache rate shape 322 91 1 (-197183835625789389984) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 322 92 1 (293163382635867645134) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 322 93 1 (-82035113514852568632) from by decide +kernel)
      (show Tick cache rate shape 322 94 1 (-586815197393688387434) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 322 95 1 (645758121913082253219) from by decide +kernel)
      (show Tick cache rate shape 322 96 1 (-122225818876128806378) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 322 97 1 (-5980527372796535686) from by decide +kernel)
      (show Tick cache rate shape 322 98 1 (316677045246851186570) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 322 99 1 (-722215054395828172845) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 322 100 1 (143748677596388768933) from by decide +kernel)
      (show Tick cache rate shape 322 101 1 (-8626793530999884660) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 322 102 1 (477402041103517440407) from by decide +kernel)
      (show Tick cache rate shape 322 103 1 (-213946620148242201288) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 322 104 1 (4346391154899946729) from by decide +kernel)
      (show Tick cache rate shape 322 105 1 (32508168663205338060) from by decide +kernel))))))))
    (by decide +kernel) (by decide +kernel)

theorem step5Eq : step5.val = Low.state qq.val 5 := by
  rw [step5.property,Low.base_eq qq.val,Low.steps_eq]

theorem step8Eq : step8.val = Low.state qq.val 8 := by
  rw [step8.property,step5Eq,Low.steps_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side0Eq : side0.val = DualInput.data 11704 14046 49152 26946480777258607248791843090508637002922846800658534585267699256967 0 := by
  rw [side0.property,tilted.property,tailE.property,step8Eq,qq.property]
  exact Low.finish_eq 11704 14046 49152 26946480777258607248791843090508637002922846800658534585267699256967 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 11704 14046 49152 26946480777258607248791843090508637002922846800658534585267699256967 1 := by
  rw [side1.property,tilted.property,tailE.property,step8Eq,qq.property]
  exact Low.finish_eq 11704 14046 49152 26946480777258607248791843090508637002922846800658534585267699256967 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 11704 14046 49152 26946480777258607248791843090508637002922846800658534585267699256967 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 0 4 :=
  (DualInput.spec (b := 0) (q := 4) (a := 11704) (c := 14046) (t := 49152) (z := 26946480777258607248791843090508637002922846800658534585267699256967)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 0 4 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 0) (q := 4) (a := 11704) (c := 14046) (t := 49152) (z := 26946480777258607248791843090508637002922846800658534585267699256967)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 0 4 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 0 4 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 0 4 40))) 0) y r) := by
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
  exact jet_orders (k:=1) (first:=11704) (stop:=95639) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 0 4) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 0 4) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 0 4 := by
  unfold rootPack
  rw [kept_eq 0 4 89197 95639 radFactor.val central0 central0_eq]
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7618 (group (batchLow 0 4))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 0 4).1/Imin ≤ (37877639997:ℝ)/10^18 := by
  refine low_root_coarse (xs:=[root]) (limit:=37877639997) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 0 4).2/Imin ≤ (12045112668:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=12045112668) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R04


namespace Outer186.R19
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7782 60 170 (fun _ => 0) (linesOf table 1 170) (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,12,98252),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 5 23 (radiusData >>> (lanes*98241))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := lowPrice 1 2 98241 98264 radFactor.val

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
      (show Tick cache rate shape 299 0 1 (1247896667359395201) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 1 1 (25310618149681827) from by decide +kernel)
      (show Tick cache rate shape 299 2 1 (1849860780779830) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 299 3 1 (5822020283878432) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 4 1 (140641887139864) from by decide +kernel)
      (show Tick cache rate shape 299 5 1 (102059938838450) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 6 1 (95242275453075) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 7 1 (9797948076550) from by decide +kernel)
      (show Tick cache rate shape 299 8 1 (2166327626238) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 9 1 (838041344433) from by decide +kernel)
      (show Tick cache rate shape 299 10 1 (54290531283) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 11 1 (20412521188562) from by decide +kernel)
      (show Tick cache rate shape 299 12 1 (503278066436093) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 13 1 (1323868363849003) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 14 1 (6512985324638653) from by decide +kernel)
      (show Tick cache rate shape 299 15 1 (1083231539562) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 299 16 1 (7522112379925) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 17 1 (48148063925122) from by decide +kernel)
      (show Tick cache rate shape 299 18 1 (40459105495067) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 19 1 (268301594505) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 20 1 (6882665422074) from by decide +kernel)
      (show Tick cache rate shape 299 21 1 (43169706660982) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 22 1 (319173024467526) from by decide +kernel)
      (show Tick cache rate shape 299 23 1 (1541362983835) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 24 1 (4801212868283) from by decide +kernel)
      (show Tick cache rate shape 299 25 1 (64403288949967) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 26 1 (846932723694) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 27 1 (5593226658202) from by decide +kernel)
      (show Tick cache rate shape 299 28 1 (4485609883677) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 299 29 1 (13616912504) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 30 1 (61527930658) from by decide +kernel)
      (show Tick cache rate shape 299 31 1 (6316380946) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 32 1 (1019752606232) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 33 1 (5106700742460) from by decide +kernel)
      (show Tick cache rate shape 299 34 1 (29142670661680) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 35 1 (2331870026637) from by decide +kernel)
      (show Tick cache rate shape 299 36 1 (12713643215898) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 37 1 (6281210257) from by decide +kernel)
      (show Tick cache rate shape 299 38 1 (28858708742) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 39 1 (3574157598835) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 40 1 (21357247587824) from by decide +kernel)
      (show Tick cache rate shape 299 41 1 (92648480720) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 42 1 (446820659340) from by decide +kernel)
      (show Tick cache rate shape 299 43 1 (657586516162) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 44 1 (3166803254106) from by decide +kernel)
      (show Tick cache rate shape 299 45 1 (841281654074) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 46 1 (4044519956699) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 47 1 (885466229558) from by decide +kernel)
      (show Tick cache rate shape 299 48 1 (1284543675028) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 49 1 (38336032111) from by decide +kernel)
      (show Tick cache rate shape 299 50 1 (4202924181871) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 51 1 (497725692284) from by decide +kernel)
      (show Tick cache rate shape 299 52 1 (779972291301) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 53 1 (47342831835202309996) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 54 1 (959491194881794466) from by decide +kernel)
      (show Tick cache rate shape 299 55 1 (220606584885778821) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 299 56 1 (3858524787798676) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 57 1 (3601498441685303) from by decide +kernel)
      (show Tick cache rate shape 299 58 1 (370135332811495) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 59 1 (78037616769642) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 60 1 (31515430958260) from by decide +kernel)
      (show Tick cache rate shape 299 61 1 (40778496748919) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 62 1 (2042241346196) from by decide +kernel)
      (show Tick cache rate shape 299 63 1 (10018075652022) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 64 1 (284032393031668) from by decide +kernel)
      (show Tick cache rate shape 299 65 1 (58166113589797) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 66 1 (31950835184578) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 67 1 (772511066087602) from by decide +kernel)
      (show Tick cache rate shape 299 68 1 (259876078053133) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 299 69 1 (514832739260) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 70 1 (1819754656754622) from by decide +kernel)
      (show Tick cache rate shape 299 71 1 (38459666424168) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 72 1 (181449523920032) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 73 1 (211157640882198) from by decide +kernel)
      (show Tick cache rate shape 299 74 1 (50122031869362107) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 75 1 (1631477703364683) from by decide +kernel)
      (show Tick cache rate shape 299 76 1 (87989453061888) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 77 1 (235840881133) from by decide +kernel)
      (show Tick cache rate shape 299 78 1 (2338708949298) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 79 1 (134892980879293) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 80 1 (3497294796607) from by decide +kernel)
      (show Tick cache rate shape 299 81 1 (1528935632565984) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 299 82 1 (192774000738666) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 83 1 (24820817171729) from by decide +kernel)
      (show Tick cache rate shape 299 84 1 (31725072453579) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 85 1 (2434886264371091) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 86 1 (169364221425755) from by decide +kernel)
      (show Tick cache rate shape 299 87 1 (246630185265158290) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 88 1 (12073410006811352) from by decide +kernel)
      (show Tick cache rate shape 299 89 1 (480151208286797) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 90 1 (33390985662551) from by decide +kernel)
      (show Tick cache rate shape 299 91 1 (1094181464524) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 92 1 (48451931189827) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 93 1 (1446245017151) from by decide +kernel)
      (show Tick cache rate shape 299 94 1 (238966099356) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 95 1 (806790275203329) from by decide +kernel)
      (show Tick cache rate shape 299 96 1 (16890781136279) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 97 1 (70065009720755620) from by decide +kernel)
      (show Tick cache rate shape 299 98 1 (1101063198675684) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 99 1 (119636354809416) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 100 1 (152647988666969) from by decide +kernel)
      (show Tick cache rate shape 299 101 1 (19041611217470447) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 102 1 (158633686240261) from by decide +kernel)
      (show Tick cache rate shape 299 103 1 (18786610969664) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 104 1 (5320610952352402) from by decide +kernel)
      (show Tick cache rate shape 299 105 1 (29412117070098) from by decide +kernel))))))))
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
theorem side0Eq : side0.val = DualInput.data 12 26 46580 20443132130895295238437878605078720904543523850242846269957934398764 0 := by
  rw [side0.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 12 26 46580 20443132130895295238437878605078720904543523850242846269957934398764 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 12 26 46580 20443132130895295238437878605078720904543523850242846269957934398764 1 := by
  rw [side1.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 12 26 46580 20443132130895295238437878605078720904543523850242846269957934398764 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 12 26 46580 20443132130895295238437878605078720904543523850242846269957934398764 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 1 2 :=
  (DualInput.spec (b := 1) (q := 2) (a := 12) (c := 26) (t := 46580) (z := 20443132130895295238437878605078720904543523850242846269957934398764)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 1 2 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 1) (q := 2) (a := 12) (c := 26) (t := 46580) (z := 20443132130895295238437878605078720904543523850242846269957934398764)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 1 2 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 1 2 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 1 2 40))) 1) y r) := by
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
  exact jet_orders (k:=1) (first:=12) (stop:=98264) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 1 2) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 1 2) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 1 2 := by
  unfold rootPack
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7782 (group (batchLow 1 2))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 1 2).1/Imin ≤ (1:ℝ)/10^18 := by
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
theorem faceResult : (outerAmounts 1 2).2/Imin ≤ (1392:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=1392) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R19


namespace Outer186.R27
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7782 54 148 (fun _ => 0) (linesOf table 1 148) (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,1411,96853),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 11 1665 (radiusData >>> (lanes*96599))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := lowPrice 1 10 96599 98264 radFactor.val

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
      (show Tick cache rr shape 252 106 6 (18161) from by decide +kernel)
      (show Tick cache rr shape 252 112 6 (-152292) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 252 118 6 (158564) from by decide +kernel)
      (show Tick cache rr shape 252 124 6 (45751) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 252 130 6 (-8846) from by decide +kernel)
      (show Tick cache rr shape 252 136 6 (-78306) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 252 142 6 (-14101) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 252 148 6 (-10517) from by decide +kernel)
      (show Tick cache rr shape 252 154 5 (42370) from by decide +kernel)))))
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
      (show Tick cache rate shape 302 0 1 (337526633790483691) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 1 1 (12400357271003725) from by decide +kernel)
      (show Tick cache rate shape 302 2 1 (1952244821603721) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 302 3 1 (9821939831648414) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 4 1 (696708090121012) from by decide +kernel)
      (show Tick cache rate shape 302 5 1 (1959867887846508) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 6 1 (-1797468961530656) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 7 1 (-1956900772423562) from by decide +kernel)
      (show Tick cache rate shape 302 8 1 (12823001422885869) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 9 1 (-28248881369163276) from by decide +kernel)
      (show Tick cache rate shape 302 10 1 (-819461333552152) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 11 1 (2815783835825614) from by decide +kernel)
      (show Tick cache rate shape 302 12 1 (716695221455903) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 13 1 (-12526387838103157) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 14 1 (7929650612780727) from by decide +kernel)
      (show Tick cache rate shape 302 15 1 (-28925403272147329) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 302 16 1 (-15994128236194657) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 17 1 (26201264295006073) from by decide +kernel)
      (show Tick cache rate shape 302 18 1 (15097518679639475) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 19 1 (15105100892658367) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 20 1 (31771155644011823) from by decide +kernel)
      (show Tick cache rate shape 302 21 1 (-19189208150275392) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 22 1 (14237475820359821) from by decide +kernel)
      (show Tick cache rate shape 302 23 1 (40845168656453753) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 24 1 (-4025378881446785) from by decide +kernel)
      (show Tick cache rate shape 302 25 1 (-19585640069461668) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 26 1 (-11111348733120319) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 27 1 (-263078673347950) from by decide +kernel)
      (show Tick cache rate shape 302 28 1 (4512140846125930) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 302 29 1 (22584424226113628) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 30 1 (-10931020670603994) from by decide +kernel)
      (show Tick cache rate shape 302 31 1 (-28159171468791658) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 32 1 (18704722725336589) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 33 1 (32191866104057940) from by decide +kernel)
      (show Tick cache rate shape 302 34 1 (15857258401619242) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 35 1 (-19429342087924071) from by decide +kernel)
      (show Tick cache rate shape 302 36 1 (10974422843820965) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 37 1 (-17746485437851561) from by decide +kernel)
      (show Tick cache rate shape 302 38 1 (-13669791108838142) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 39 1 (-45022149074515773) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 40 1 (34611937941012915) from by decide +kernel)
      (show Tick cache rate shape 302 41 1 (14890208101432105) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 42 1 (-7649066807265715) from by decide +kernel)
      (show Tick cache rate shape 302 43 1 (-47823366411335420) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 44 1 (-41215990525663922) from by decide +kernel)
      (show Tick cache rate shape 302 45 1 (12926499185304014) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 46 1 (9972836947778730) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 47 1 (5737625160700147) from by decide +kernel)
      (show Tick cache rate shape 302 48 1 (25874142589316635) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 49 1 (-8729268015805989) from by decide +kernel)
      (show Tick cache rate shape 302 50 1 (34084545830634450) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 51 1 (-19527739761020200) from by decide +kernel)
      (show Tick cache rate shape 302 52 1 (3523276281720912) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 53 1 (3289238330557830150) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 54 1 (115430019971500609) from by decide +kernel)
      (show Tick cache rate shape 302 55 1 (79964687326413968) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 302 56 1 (21803446964382577) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 57 1 (4093427527450362) from by decide +kernel)
      (show Tick cache rate shape 302 58 1 (-21829651794236262) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 59 1 (64416768510765745) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 60 1 (-129545700823439845) from by decide +kernel)
      (show Tick cache rate shape 302 61 1 (-145148199363415578) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 62 1 (-14540759569365747) from by decide +kernel)
      (show Tick cache rate shape 302 63 1 (69874116733930366) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 64 1 (-68425298033234162) from by decide +kernel)
      (show Tick cache rate shape 302 65 1 (204820960151676088) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 66 1 (-50365590715463476) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 67 1 (-12687324644881099) from by decide +kernel)
      (show Tick cache rate shape 302 68 1 (156345417011260713) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 302 69 1 (88042498757222525) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 70 1 (178881659728697923) from by decide +kernel)
      (show Tick cache rate shape 302 71 1 (96952780582690748) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 72 1 (-45331044239923804) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 73 1 (5731569645003177) from by decide +kernel)
      (show Tick cache rate shape 302 74 1 (-86188741293571912) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 75 1 (-89019118821954281) from by decide +kernel)
      (show Tick cache rate shape 302 76 1 (-80883058163429552) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 77 1 (-84959156394576268) from by decide +kernel)
      (show Tick cache rate shape 302 78 1 (-96653848760685972) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 79 1 (-198538413648232362) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 80 1 (60084977686568480) from by decide +kernel)
      (show Tick cache rate shape 302 81 1 (98176639167864999) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 302 82 1 (182696846360921173) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 83 1 (-244147876644551678) from by decide +kernel)
      (show Tick cache rate shape 302 84 1 (60962361432338412) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 85 1 (-115770172614028665) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 86 1 (24185562291780345) from by decide +kernel)
      (show Tick cache rate shape 302 87 1 (70971351883471470) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 88 1 (99545702517490769) from by decide +kernel)
      (show Tick cache rate shape 302 89 1 (60556488925281956) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 90 1 (26017446692195349) from by decide +kernel)
      (show Tick cache rate shape 302 91 1 (-71382963139718617) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 92 1 (121642370488472961) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 93 1 (-38687308157802584) from by decide +kernel)
      (show Tick cache rate shape 302 94 1 (-183475055994543177) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 95 1 (204880062239983471) from by decide +kernel)
      (show Tick cache rate shape 302 96 1 (-41519983034385996) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 97 1 (16328638951239934) from by decide +kernel)
      (show Tick cache rate shape 302 98 1 (98697768424147991) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 99 1 (-231062117861839157) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 302 100 1 (51601313775645633) from by decide +kernel)
      (show Tick cache rate shape 302 101 1 (8990430750840962) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 302 102 1 (171946510218201146) from by decide +kernel)
      (show Tick cache rate shape 302 103 1 (-90020188109086678) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 302 104 1 (4674503612425047) from by decide +kernel)
      (show Tick cache rate shape 302 105 1 (15487416771186594) from by decide +kernel))))))))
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
theorem side0Eq : side0.val = DualInput.data 1411 2117 46580 26870681852819722922471307977033623859432680183424114509099091549243 0 := by
  rw [side0.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 1411 2117 46580 26870681852819722922471307977033623859432680183424114509099091549243 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 1411 2117 46580 26870681852819722922471307977033623859432680183424114509099091549243 1 := by
  rw [side1.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 1411 2117 46580 26870681852819722922471307977033623859432680183424114509099091549243 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 1411 2117 46580 26870681852819722922471307977033623859432680183424114509099091549243 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 1 10 :=
  (DualInput.spec (b := 1) (q := 10) (a := 1411) (c := 2117) (t := 46580) (z := 26870681852819722922471307977033623859432680183424114509099091549243)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 1 10 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 1) (q := 10) (a := 1411) (c := 2117) (t := 46580) (z := 26870681852819722922471307977033623859432680183424114509099091549243)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 1 10 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 1 10 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 1 10 40))) 1) y r) := by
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
  exact jet_orders (k:=1) (first:=1411) (stop:=98264) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 1 10) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 1 10) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 1 10 := by
  unfold rootPack
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7782 (group (batchLow 1 10))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 1 10).1/Imin ≤ (16:ℝ)/10^18 := by
  refine low_root_coarse (xs:=[root]) (limit:=16) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 1 10).2/Imin ≤ (16011:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=16011) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R27


namespace Outer186.R35
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7782 52 128 (fun j => if j=0 then 11704 else 0) Lines1U128.read (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,11704,86560),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 12 2665 (radiusData >>> (lanes*95599))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := keptPrice 1 18 95599 98264 radFactor.val central1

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
      (show Tick cache rr shape 283 106 6 (3584172) from by decide +kernel)
      (show Tick cache rr shape 283 112 6 (-26931383) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 283 118 6 (30183498) from by decide +kernel)
      (show Tick cache rr shape 283 124 6 (5496987) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 283 130 6 (-5383862) from by decide +kernel)
      (show Tick cache rr shape 283 136 6 (-10231553) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 283 142 6 (-1337914) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 283 148 6 (-1697324) from by decide +kernel)
      (show Tick cache rr shape 283 154 5 (6386247) from by decide +kernel)))))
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
      (show Tick cache rate shape 327 0 1 (31747007323884916788) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 1 1 (11353666097766801532) from by decide +kernel)
      (show Tick cache rate shape 327 2 1 (-2627047061088051321) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 327 3 1 (112846616541821890207) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 4 1 (6690784919322216805) from by decide +kernel)
      (show Tick cache rate shape 327 5 1 (2674617265842667985) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 6 1 (-73767703032165692932) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 7 1 (-59620699953907976739) from by decide +kernel)
      (show Tick cache rate shape 327 8 1 (203181429848473439558) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 9 1 (-442343484665913389115) from by decide +kernel)
      (show Tick cache rate shape 327 10 1 (27306237158748241662) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 11 1 (133404223821451753626) from by decide +kernel)
      (show Tick cache rate shape 327 12 1 (-13071835150233358256) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 13 1 (-339128582975130223591) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 14 1 (3161458672867738168) from by decide +kernel)
      (show Tick cache rate shape 327 15 1 (-509576207427249532061) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 327 16 1 (-279972269825240153495) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 17 1 (593393415357064841891) from by decide +kernel)
      (show Tick cache rate shape 327 18 1 (373086457338405308294) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 19 1 (232987429675381947183) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 20 1 (558492791636101541185) from by decide +kernel)
      (show Tick cache rate shape 327 21 1 (-472264028482082551848) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 22 1 (327366664620910506495) from by decide +kernel)
      (show Tick cache rate shape 327 23 1 (755193487807464789205) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 24 1 (-137868544425199056129) from by decide +kernel)
      (show Tick cache rate shape 327 25 1 (-518592608170025312797) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 26 1 (-165874311887733702282) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 27 1 (13438227249901042907) from by decide +kernel)
      (show Tick cache rate shape 327 28 1 (107602156308579418027) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 327 29 1 (316004004320847364094) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 30 1 (-316928092084548361256) from by decide +kernel)
      (show Tick cache rate shape 327 31 1 (-722779848243533790240) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 32 1 (377242381013753899116) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 33 1 (754810035633414729773) from by decide +kernel)
      (show Tick cache rate shape 327 34 1 (407356994657633036791) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 35 1 (-278920855744380390278) from by decide +kernel)
      (show Tick cache rate shape 327 36 1 (252739811654883337014) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 37 1 (-320344684733380884677) from by decide +kernel)
      (show Tick cache rate shape 327 38 1 (-298976486668006908329) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 39 1 (-805636166304796750557) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 40 1 (885814905838592379071) from by decide +kernel)
      (show Tick cache rate shape 327 41 1 (211995752935988071192) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 42 1 (-175583096171563774818) from by decide +kernel)
      (show Tick cache rate shape 327 43 1 (-985258987396040629846) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 44 1 (-1013977189403373427241) from by decide +kernel)
      (show Tick cache rate shape 327 45 1 (223098694534146982462) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 46 1 (209122244811536741922) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 47 1 (94791396685509896722) from by decide +kernel)
      (show Tick cache rate shape 327 48 1 (473521625621062983720) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 49 1 (-139088070776174604856) from by decide +kernel)
      (show Tick cache rate shape 327 50 1 (729356699039389816031) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 51 1 (-343612446616655450989) from by decide +kernel)
      (show Tick cache rate shape 327 52 1 (53389133341077118696) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 53 1 (8163409052133541647) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 54 1 (3383856454608124603) from by decide +kernel)
      (show Tick cache rate shape 327 55 1 (142004475342782031133) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 327 56 1 (78891142808785338149) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 57 1 (5312907024064840690) from by decide +kernel)
      (show Tick cache rate shape 327 58 1 (-156818189455629237241) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 59 1 (196639354607163104428) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 60 1 (-294610897625019944193) from by decide +kernel)
      (show Tick cache rate shape 327 61 1 (-508187431940381855831) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 62 1 (39293261164984992895) from by decide +kernel)
      (show Tick cache rate shape 327 63 1 (200174130118355685943) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 64 1 (-193111542893344572336) from by decide +kernel)
      (show Tick cache rate shape 327 65 1 (695055865267029093808) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 66 1 (-139079139729674344163) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 67 1 (-130999949030462850033) from by decide +kernel)
      (show Tick cache rate shape 327 68 1 (404176755471938049412) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 327 69 1 (175311439445502961315) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 70 1 (777309135076928363016) from by decide +kernel)
      (show Tick cache rate shape 327 71 1 (374232787681151732941) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 72 1 (-307059599232987704007) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 73 1 (64520004416807323358) from by decide +kernel)
      (show Tick cache rate shape 327 74 1 (-420115640181956165105) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 75 1 (-295908051939027079334) from by decide +kernel)
      (show Tick cache rate shape 327 76 1 (-177175312487090686766) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 77 1 (-279852264638558558369) from by decide +kernel)
      (show Tick cache rate shape 327 78 1 (-543877062281883270110) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 79 1 (-493505516094215705751) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 80 1 (104732066348391174112) from by decide +kernel)
      (show Tick cache rate shape 327 81 1 (409365039724880127885) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 327 82 1 (789650476306970905044) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 83 1 (-937729568302202499962) from by decide +kernel)
      (show Tick cache rate shape 327 84 1 (199568008854343879525) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 85 1 (-488901194692138708880) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 86 1 (85497344153592582495) from by decide +kernel)
      (show Tick cache rate shape 327 87 1 (16026446295458540243) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 88 1 (412103635729152341782) from by decide +kernel)
      (show Tick cache rate shape 327 89 1 (236301379842816572767) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 90 1 (74195273531638891728) from by decide +kernel)
      (show Tick cache rate shape 327 91 1 (-272256027150942659682) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 92 1 (386547754535952042890) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 93 1 (-107784191469041663567) from by decide +kernel)
      (show Tick cache rate shape 327 94 1 (-843434491947950436137) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 95 1 (902427248452763892762) from by decide +kernel)
      (show Tick cache rate shape 327 96 1 (-166447452973597205137) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 97 1 (-11209874528914596166) from by decide +kernel)
      (show Tick cache rate shape 327 98 1 (454147574612297672338) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 99 1 (-1006713670800216688481) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 100 1 (196098386585852147827) from by decide +kernel)
      (show Tick cache rate shape 327 101 1 (-8408344845024458640) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 102 1 (641912922737524440884) from by decide +kernel)
      (show Tick cache rate shape 327 103 1 (-277338978801461730888) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 104 1 (5331359396354330955) from by decide +kernel)
      (show Tick cache rate shape 327 105 1 (42358441092425986951) from by decide +kernel))))))))
    (by decide +kernel) (by decide +kernel)

theorem step5Eq : step5.val = Low.state qq.val 5 := by
  rw [step5.property,Low.base_eq qq.val,Low.steps_eq]

theorem step8Eq : step8.val = Low.state qq.val 8 := by
  rw [step8.property,step5Eq,Low.steps_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side0Eq : side0.val = DualInput.data 11704 14046 46580 26946480777258607248791843090508637002922846800658534585267699256967 0 := by
  rw [side0.property,tilted.property,tailE.property,step8Eq,qq.property]
  exact Low.finish_eq 11704 14046 46580 26946480777258607248791843090508637002922846800658534585267699256967 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 11704 14046 46580 26946480777258607248791843090508637002922846800658534585267699256967 1 := by
  rw [side1.property,tilted.property,tailE.property,step8Eq,qq.property]
  exact Low.finish_eq 11704 14046 46580 26946480777258607248791843090508637002922846800658534585267699256967 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 11704 14046 46580 26946480777258607248791843090508637002922846800658534585267699256967 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 1 18 :=
  (DualInput.spec (b := 1) (q := 18) (a := 11704) (c := 14046) (t := 46580) (z := 26946480777258607248791843090508637002922846800658534585267699256967)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 1 18 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 1) (q := 18) (a := 11704) (c := 14046) (t := 46580) (z := 26946480777258607248791843090508637002922846800658534585267699256967)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 1 18 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 1 18 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 1 18 40))) 1) y r) := by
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
  exact jet_orders (k:=1) (first:=11704) (stop:=98264) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 1 18) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 1 18) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 1 18 := by
  unfold rootPack
  rw [kept_eq 1 18 95599 98264 radFactor.val central1 central1_eq]
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7782 (group (batchLow 1 18))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 1 18).1/Imin ≤ (3006707964277:ℝ)/10^18 := by
  refine low_root_coarse (xs:=[root]) (limit:=3006707964277) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 1 18).2/Imin ≤ (529135146833:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=529135146833) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R35
