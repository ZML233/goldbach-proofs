import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R02Table
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.PriceTables
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.JetData
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R17
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R25Core
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R33Values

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

Certified prices and their integral bounds for rows 2, 17, 25, 33.
-/


namespace Outer186.R02
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7618 55 128 (fun _ => 0) Lines0U128.read (saved factors [
  ⟨(0,0,95639),source0⟩,
  ⟨(1,4703,90936),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 13 6442 (radiusData >>> (lanes*89197))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := keptPrice 0 2 89197 95639 radFactor.val central0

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
      (show Tick cache rr shape 265 106 6 (4062536) from by decide +kernel)
      (show Tick cache rr shape 265 112 6 (-17419744) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 265 118 6 (17520143) from by decide +kernel)
      (show Tick cache rr shape 265 124 6 (2157359) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 265 130 6 (-6156033) from by decide +kernel)
      (show Tick cache rr shape 265 136 6 (-1442400) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 265 142 6 (-117089) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 265 148 6 (-350891) from by decide +kernel)
      (show Tick cache rr shape 265 154 5 (1814766) from by decide +kernel)))))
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
      (show Tick cache rate shape 310 0 1 (11506646270062051938) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 1 1 (7689951782131743727) from by decide +kernel)
      (show Tick cache rate shape 310 2 1 (6167218138139675537) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 310 3 1 (55489407950432397577) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 4 1 (9817944414167041206) from by decide +kernel)
      (show Tick cache rate shape 310 5 1 (-28822690696808340857) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 6 1 (-115762737518405165966) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 7 1 (24977676934770479176) from by decide +kernel)
      (show Tick cache rate shape 310 8 1 (307627004363292330766) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 9 1 (-777170619091484703199) from by decide +kernel)
      (show Tick cache rate shape 310 10 1 (27691639148526182268) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 310 11 1 (240353223445157969293) from by decide +kernel)
      (show Tick cache rate shape 310 12 1 (-25869986650270417046) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 13 1 (-175669044513233942279) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 14 1 (-3040597151584050417) from by decide +kernel)
      (show Tick cache rate shape 310 15 1 (-721987863717232807078) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 310 16 1 (-483787296170385442194) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 17 1 (371431533475148623069) from by decide +kernel)
      (show Tick cache rate shape 310 18 1 (247891052358450132626) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 19 1 (413152054661797378796) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 20 1 (849678701642799838205) from by decide +kernel)
      (show Tick cache rate shape 310 21 1 (-555225127017114963876) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 22 1 (188282493310644567673) from by decide +kernel)
      (show Tick cache rate shape 310 23 1 (1045250518309498504129) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 310 24 1 (64787393116512358596) from by decide +kernel)
      (show Tick cache rate shape 310 25 1 (-409611290033241558822) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 26 1 (-313601233041456442255) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 27 1 (-54953330058336703147) from by decide +kernel)
      (show Tick cache rate shape 310 28 1 (111976070131253049475) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 310 29 1 (737444865904704482115) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 30 1 (-8342196339009637067) from by decide +kernel)
      (show Tick cache rate shape 310 31 1 (-474865026795595024923) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 32 1 (463048089187922548517) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 33 1 (714830164662499093721) from by decide +kernel)
      (show Tick cache rate shape 310 34 1 (299330364066171747730) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 35 1 (-610830896180360394137) from by decide +kernel)
      (show Tick cache rate shape 310 36 1 (257169996258128777112) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 310 37 1 (-483097174755390698412) from by decide +kernel)
      (show Tick cache rate shape 310 38 1 (-348943887990002621251) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 39 1 (-1382422185247209536137) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 40 1 (726379452152050925199) from by decide +kernel)
      (show Tick cache rate shape 310 41 1 (486176876871882029930) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 42 1 (-188486262688569905066) from by decide +kernel)
      (show Tick cache rate shape 310 43 1 (-1234343147554836777863) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 310 44 1 (-959289457353016482145) from by decide +kernel)
      (show Tick cache rate shape 310 45 1 (359204767289598956634) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 46 1 (260148650723892901510) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 47 1 (165343579735156745259) from by decide +kernel)
      (show Tick cache rate shape 310 48 1 (739725811552387167803) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 49 1 (-259065430837060713832) from by decide +kernel)
      (show Tick cache rate shape 310 50 1 (919244848882796456073) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 310 51 1 (-575174004178818226240) from by decide +kernel)
      (show Tick cache rate shape 310 52 1 (105542867169689673653) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 53 1 (14433415160379844605) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 54 1 (8453820254551839371) from by decide +kernel)
      (show Tick cache rate shape 310 55 1 (135095341381436350027) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 310 56 1 (4123086569318731677) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 57 1 (-127469696320219598363) from by decide +kernel)
      (show Tick cache rate shape 310 58 1 (-53376242544461417845) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 59 1 (418335023828657479263) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 60 1 (-936006803531773239957) from by decide +kernel)
      (show Tick cache rate shape 310 61 1 (-976297344181145946621) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 62 1 (45998316169200062894) from by decide +kernel)
      (show Tick cache rate shape 310 63 1 (505798669136830705047) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 310 64 1 (-577951345535401471620) from by decide +kernel)
      (show Tick cache rate shape 310 65 1 (1380569644199752265492) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 66 1 (-372335158514988038186) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 67 1 (203599222035269024914) from by decide +kernel)
      (show Tick cache rate shape 310 68 1 (1053194970598135316525) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 310 69 1 (793276949047226469995) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 70 1 (765320728473965743707) from by decide +kernel)
      (show Tick cache rate shape 310 71 1 (641530826629006542889) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 72 1 (-91941876392047656342) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 73 1 (-21554148282155727373) from by decide +kernel)
      (show Tick cache rate shape 310 74 1 (-398084936006597230168) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 75 1 (-715969362876677943307) from by decide +kernel)
      (show Tick cache rate shape 310 76 1 (-674640742785126099067) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 310 77 1 (-604930712018099270963) from by decide +kernel)
      (show Tick cache rate shape 310 78 1 (-284373346123831500141) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 79 1 (-1574861215405523516342) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 80 1 (513782837240664273472) from by decide +kernel)
      (show Tick cache rate shape 310 81 1 (452154039254572694320) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 310 82 1 (1090891004844495256633) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 83 1 (-1652991202801111258633) from by decide +kernel)
      (show Tick cache rate shape 310 84 1 (439417965932876305860) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 85 1 (-651573262304827719289) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 86 1 (153432050552661428819) from by decide +kernel)
      (show Tick cache rate shape 310 87 1 (5829806063356867100) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 88 1 (391155807904855533271) from by decide +kernel)
      (show Tick cache rate shape 310 89 1 (370179927715449718543) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 310 90 1 (194239109840047035994) from by decide +kernel)
      (show Tick cache rate shape 310 91 1 (-471532107838264030233) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 92 1 (893145426369878772867) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 93 1 (-296002116761483245896) from by decide +kernel)
      (show Tick cache rate shape 310 94 1 (-878609875022079037196) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 95 1 (1149450819968912500036) from by decide +kernel)
      (show Tick cache rate shape 310 96 1 (-263186443851814885529) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 310 97 1 (-1324613701323958288) from by decide +kernel)
      (show Tick cache rate shape 310 98 1 (512277379751559455490) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 99 1 (-1413537673179053875338) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 310 100 1 (342741169177598405980) from by decide +kernel)
      (show Tick cache rate shape 310 101 1 (-23516927079445883619) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 310 102 1 (1185865278281220233830) from by decide +kernel)
      (show Tick cache rate shape 310 103 1 (-674635557333559869155) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 310 104 1 (10487878256401072902) from by decide +kernel)
      (show Tick cache rate shape 310 105 1 (118448455446217313039) from by decide +kernel))))))))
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
theorem side0Eq : side0.val = DualInput.data 4703 9754 49152 26925579006572934854001402008640944036836582326459448063047762496570 0 := by
  rw [side0.property,tilted.property,tailE.property,step20Eq,qq.property]
  exact Low.finish_eq 4703 9754 49152 26925579006572934854001402008640944036836582326459448063047762496570 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 4703 9754 49152 26925579006572934854001402008640944036836582326459448063047762496570 1 := by
  rw [side1.property,tilted.property,tailE.property,step20Eq,qq.property]
  exact Low.finish_eq 4703 9754 49152 26925579006572934854001402008640944036836582326459448063047762496570 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 4703 9754 49152 26925579006572934854001402008640944036836582326459448063047762496570 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 0 2 :=
  (DualInput.spec (b := 0) (q := 2) (a := 4703) (c := 9754) (t := 49152) (z := 26925579006572934854001402008640944036836582326459448063047762496570)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 0 2 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 0) (q := 2) (a := 4703) (c := 9754) (t := 49152) (z := 26925579006572934854001402008640944036836582326459448063047762496570)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 0 2 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 0 2 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 0 2 40))) 0) y r) := by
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
  exact jet_orders (k:=1) (first:=4703) (stop:=95639) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 0 2) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 0 2) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 0 2 := by
  unfold rootPack
  rw [kept_eq 0 2 89197 95639 radFactor.val central0 central0_eq]
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7618 (group (batchLow 0 2))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 0 2).1/Imin ≤ (11432060:ℝ)/10^18 := by
  refine low_root_coarse (xs:=[root]) (limit:=11432060) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 0 2).2/Imin ≤ (2670744:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=2670744) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R02


namespace Outer186.R17
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7782 62 135 (fun _ => 0) (linesOf table 1 135) (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,3,98261),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 3 5 (radiusData >>> (lanes*98259))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := lowPrice 1 0 98259 98264 radFactor.val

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
      (show Tick cache rr shape 257 106 6 (200) from by decide +kernel)
      (show Tick cache rr shape 257 112 6 (-2618) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 257 118 6 (2977) from by decide +kernel)
      (show Tick cache rr shape 257 124 6 (86) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 257 130 6 (564) from by decide +kernel)
      (show Tick cache rr shape 257 136 6 (-1274) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 257 142 6 (-542) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 257 148 6 (-78) from by decide +kernel)
      (show Tick cache rr shape 257 154 5 (723) from by decide +kernel)))))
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
      (show Tick cache rate shape 299 0 1 (3159808146818777) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 1 1 (-4145885442785672) from by decide +kernel)
      (show Tick cache rate shape 299 2 1 (-1628969665406766) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 299 3 1 (4639071963733332) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 4 1 (-56433531973164) from by decide +kernel)
      (show Tick cache rate shape 299 5 1 (3639014692261071) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 6 1 (17486855143206638) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 7 1 (-1641175074421952) from by decide +kernel)
      (show Tick cache rate shape 299 8 1 (346108433244807) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 9 1 (-16262181534835) from by decide +kernel)
      (show Tick cache rate shape 299 10 1 (-15308171283613436) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 11 1 (-23111710492028083) from by decide +kernel)
      (show Tick cache rate shape 299 12 1 (627416231394685) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 13 1 (-9867620834844188) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 14 1 (3991738917179789) from by decide +kernel)
      (show Tick cache rate shape 299 15 1 (-617771162490560) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 299 16 1 (4692342511204886) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 17 1 (16508129057249910) from by decide +kernel)
      (show Tick cache rate shape 299 18 1 (4126788778156888) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 19 1 (139752643627494) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 20 1 (3357355746235280) from by decide +kernel)
      (show Tick cache rate shape 299 21 1 (9076506221944424) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 22 1 (10793002305950599) from by decide +kernel)
      (show Tick cache rate shape 299 23 1 (1082153690239404) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 24 1 (-5862040946153272) from by decide +kernel)
      (show Tick cache rate shape 299 25 1 (-2495795697346418) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 26 1 (-143259382776718) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 27 1 (1415801831737348) from by decide +kernel)
      (show Tick cache rate shape 299 28 1 (146547018838443) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 299 29 1 (-3583567950674059) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 30 1 (-11792986536337944) from by decide +kernel)
      (show Tick cache rate shape 299 31 1 (-12672686296288579) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 32 1 (979488107583218) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 33 1 (3775427168215739) from by decide +kernel)
      (show Tick cache rate shape 299 34 1 (4322447367839650) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 35 1 (1363403081076902) from by decide +kernel)
      (show Tick cache rate shape 299 36 1 (1453168715137468) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 37 1 (-681989279700211) from by decide +kernel)
      (show Tick cache rate shape 299 38 1 (-1200956576646916) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 39 1 (2425545829588722) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 40 1 (5764144555525861) from by decide +kernel)
      (show Tick cache rate shape 299 41 1 (-830099228006946) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 42 1 (-1016295145831445) from by decide +kernel)
      (show Tick cache rate shape 299 43 1 (-1961553344933286) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 44 1 (-4242565950030167) from by decide +kernel)
      (show Tick cache rate shape 299 45 1 (465258785911799) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 46 1 (856637461935100) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 47 1 (143971872354029) from by decide +kernel)
      (show Tick cache rate shape 299 48 1 (620294298119805) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 49 1 (-190561723281289) from by decide +kernel)
      (show Tick cache rate shape 299 50 1 (1242163012651917) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 51 1 (-485588532464464) from by decide +kernel)
      (show Tick cache rate shape 299 52 1 (74412863117225) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 53 1 (122328183346498434) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 54 1 (-160397886827772206) from by decide +kernel)
      (show Tick cache rate shape 299 55 1 (179354221900602591) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 299 56 1 (140634171095280994) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 57 1 (676444957421678809) from by decide +kernel)
      (show Tick cache rate shape 299 58 1 (-63426246217562422) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 59 1 (13369506197578046) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 60 1 (-626854610626720) from by decide +kernel)
      (show Tick cache rate shape 299 61 1 (-23857903915381968) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 62 1 (-592096540773467834) from by decide +kernel)
      (show Tick cache rate shape 299 63 1 (5395754416964566) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 64 1 (181460826189173244) from by decide +kernel)
      (show Tick cache rate shape 299 65 1 (41801728007562633) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 66 1 (-5533567856685587) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 67 1 (-893904046059705675) from by decide +kernel)
      (show Tick cache rate shape 299 68 1 (129813964576345997) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 299 69 1 (-138551463593706229) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 70 1 (638330567529512826) from by decide +kernel)
      (show Tick cache rate shape 299 71 1 (37849840096184823) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 72 1 (-226635277134173258) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 73 1 (54736282465736733) from by decide +kernel)
      (show Tick cache rate shape 299 74 1 (-381475270592812592) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 75 1 (351068670501335654) from by decide +kernel)
      (show Tick cache rate shape 299 76 1 (52716709848582148) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 77 1 (-26355702181914964) from by decide +kernel)
      (show Tick cache rate shape 299 78 1 (-455968590307209173) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 79 1 (93790920075465684) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 80 1 (-32092337876407818) from by decide +kernel)
      (show Tick cache rate shape 299 81 1 (159492216578471431) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 299 82 1 (145921884062948915) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 83 1 (-75790916325895392) from by decide +kernel)
      (show Tick cache rate shape 299 84 1 (17979002134733234) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 85 1 (-96444062483511253) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 86 1 (5659450550767043) from by decide +kernel)
      (show Tick cache rate shape 299 87 1 (154417962816176838) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 88 1 (417370292734644630) from by decide +kernel)
      (show Tick cache rate shape 299 89 1 (56177385944086094) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 90 1 (5563664443130246) from by decide +kernel)
      (show Tick cache rate shape 299 91 1 (-46421651317664575) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 92 1 (23967968378763882) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 93 1 (-7363666733912205) from by decide +kernel)
      (show Tick cache rate shape 299 94 1 (-489981366204351128) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 95 1 (222803216292103450) from by decide +kernel)
      (show Tick cache rate shape 299 96 1 (-39286557155275321) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 97 1 (-63003476351410303) from by decide +kernel)
      (show Tick cache rate shape 299 98 1 (167101219794876508) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 99 1 (-163966641422903411) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 100 1 (33110631530123885) from by decide +kernel)
      (show Tick cache rate shape 299 101 1 (24262184147742076) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 102 1 (47993210614082754) from by decide +kernel)
      (show Tick cache rate shape 299 103 1 (-18763404779731526) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 104 1 (-2182504133074475) from by decide +kernel)
      (show Tick cache rate shape 299 105 1 (2875337950297626) from by decide +kernel))))))))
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
theorem side0Eq : side0.val = DualInput.data 3 7 46580 8913179574164988630671119583286441905144239702929285006228560268402 0 := by
  rw [side0.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 3 7 46580 8913179574164988630671119583286441905144239702929285006228560268402 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 3 7 46580 8913179574164988630671119583286441905144239702929285006228560268402 1 := by
  rw [side1.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 3 7 46580 8913179574164988630671119583286441905144239702929285006228560268402 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 3 7 46580 8913179574164988630671119583286441905144239702929285006228560268402 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 1 0 :=
  (DualInput.spec (b := 1) (q := 0) (a := 3) (c := 7) (t := 46580) (z := 8913179574164988630671119583286441905144239702929285006228560268402)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 1 0 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 1) (q := 0) (a := 3) (c := 7) (t := 46580) (z := 8913179574164988630671119583286441905144239702929285006228560268402)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 1 0 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 1 0 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 1 0 40))) 1) y r) := by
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
  exact jet_orders (k:=1) (first:=3) (stop:=98264) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 1 0) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 1 0) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 1 0 := by
  unfold rootPack
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7782 (group (batchLow 1 0))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 1 0).1/Imin ≤ (27:ℝ)/10^18 := by
  refine low_root_coarse (xs:=[root]) (limit:=27) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 1 0).2/Imin ≤ (1426:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=1426) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R17


namespace Outer186.R25
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7782 55 175 (fun _ => 0) (linesOf table 1 175) (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,809,97455),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 10 650 (radiusData >>> (lanes*97614))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := lowPrice 1 8 97614 98264 radFactor.val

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
      (show Tick cache rate shape 299 0 1 (4223633053255346595) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 1 1 (139481996299302604) from by decide +kernel)
      (show Tick cache rate shape 299 2 1 (20090879706403137) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 299 3 1 (51120219438988175) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 4 1 (3595168129003289) from by decide +kernel)
      (show Tick cache rate shape 299 5 1 (3974673516201178) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 6 1 (3586232260636605) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 7 1 (603236694103760) from by decide +kernel)
      (show Tick cache rate shape 299 8 1 (299470983901384) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 9 1 (157734804794769) from by decide +kernel)
      (show Tick cache rate shape 299 10 1 (23745131677093) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 11 1 (470958932954064) from by decide +kernel)
      (show Tick cache rate shape 299 12 1 (12585610539260783) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 13 1 (19641487894353317) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 14 1 (83656900981724409) from by decide +kernel)
      (show Tick cache rate shape 299 15 1 (159984718621436) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 299 16 1 (717140935591831) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 17 1 (2475530850600002) from by decide +kernel)
      (show Tick cache rate shape 299 18 1 (2330878118977469) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 19 1 (76878233761121) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 20 1 (685924237599322) from by decide +kernel)
      (show Tick cache rate shape 299 21 1 (2315569329049038) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 22 1 (9186073742146487) from by decide +kernel)
      (show Tick cache rate shape 299 23 1 (229023839666716) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 24 1 (258807231275730) from by decide +kernel)
      (show Tick cache rate shape 299 25 1 (2487632675240421) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 26 1 (138410395172832) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 27 1 (608614613751650) from by decide +kernel)
      (show Tick cache rate shape 299 28 1 (460820827074932) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 299 29 1 (1520050522749) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 30 1 (2510903279303) from by decide +kernel)
      (show Tick cache rate shape 299 31 1 (155972876556) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 32 1 (206424155392170) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 33 1 (585301169618365) from by decide +kernel)
      (show Tick cache rate shape 299 34 1 (1866735540214415) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 35 1 (347454283874564) from by decide +kernel)
      (show Tick cache rate shape 299 36 1 (1055285390365041) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 37 1 (1488177189703) from by decide +kernel)
      (show Tick cache rate shape 299 38 1 (5525437991726) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 39 1 (456799702522192) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 40 1 (1513745168257896) from by decide +kernel)
      (show Tick cache rate shape 299 41 1 (11522825316952) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 42 1 (31242972103189) from by decide +kernel)
      (show Tick cache rate shape 299 43 1 (76326666227053) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 44 1 (203264147704028) from by decide +kernel)
      (show Tick cache rate shape 299 45 1 (184491276264546) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 46 1 (509748988682191) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 47 1 (191888434566944) from by decide +kernel)
      (show Tick cache rate shape 299 48 1 (237934606857900) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 49 1 (7027213660993) from by decide +kernel)
      (show Tick cache rate shape 299 50 1 (525207763516372) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 51 1 (62741958129738) from by decide +kernel)
      (show Tick cache rate shape 299 52 1 (178612711907982) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 53 1 (61577667882463734239) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 54 1 (1989878963412886577) from by decide +kernel)
      (show Tick cache rate shape 299 55 1 (707774733987309552) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 299 56 1 (51059625659336815) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 57 1 (45963301453146151) from by decide +kernel)
      (show Tick cache rate shape 299 58 1 (7544123313031750) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 59 1 (3522903298886162) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 60 1 (1854582045327977) from by decide +kernel)
      (show Tick cache rate shape 299 61 1 (1905688700419130) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 62 1 (268006157564668) from by decide +kernel)
      (show Tick cache rate shape 299 63 1 (882623329774093) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 64 1 (8750050494943539) from by decide +kernel)
      (show Tick cache rate shape 299 65 1 (2723161110938973) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 66 1 (1642396522521433) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 67 1 (6218186054741990) from by decide +kernel)
      (show Tick cache rate shape 299 68 1 (8351498580358735) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 299 69 1 (19695510713298) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 70 1 (31241247879788243) from by decide +kernel)
      (show Tick cache rate shape 299 71 1 (2415358225724650) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 72 1 (3271480884157904) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 73 1 (7379791678254168) from by decide +kernel)
      (show Tick cache rate shape 299 74 1 (265734748746467989) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 75 1 (29172109098774716) from by decide +kernel)
      (show Tick cache rate shape 299 76 1 (4139034147843310) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 77 1 (17958522407109) from by decide +kernel)
      (show Tick cache rate shape 299 78 1 (36797702099300) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 79 1 (5491939096041400) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 80 1 (137035010001498) from by decide +kernel)
      (show Tick cache rate shape 299 81 1 (29368263936373345) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 299 82 1 (7075499900569168) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 83 1 (922895836240039) from by decide +kernel)
      (show Tick cache rate shape 299 84 1 (2148692196756544) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 85 1 (32024032540875305) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 86 1 (5600822589983002) from by decide +kernel)
      (show Tick cache rate shape 299 87 1 (1140709001442811908) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 88 1 (119692165414132561) from by decide +kernel)
      (show Tick cache rate shape 299 89 1 (12986803966231947) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 90 1 (2236968126082106) from by decide +kernel)
      (show Tick cache rate shape 299 91 1 (65946985464822) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 92 1 (2801661845982743) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 93 1 (81820138642720) from by decide +kernel)
      (show Tick cache rate shape 299 94 1 (2053124132635) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 95 1 (18812307712108928) from by decide +kernel)
      (show Tick cache rate shape 299 96 1 (389164116668321) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 97 1 (276527853235326006) from by decide +kernel)
      (show Tick cache rate shape 299 98 1 (23313212032401287) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 99 1 (2542960714062320) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 100 1 (6130889946403828) from by decide +kernel)
      (show Tick cache rate shape 299 101 1 (165223734534193142) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 102 1 (6320504840456513) from by decide +kernel)
      (show Tick cache rate shape 299 103 1 (756202001547947) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 104 1 (47296591600292426) from by decide +kernel)
      (show Tick cache rate shape 299 105 1 (2075885314370123) from by decide +kernel))))))))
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
theorem side0Eq : side0.val = DualInput.data 809 941 46580 26760085252213126038363131088031072111664728868191948037574697801411 0 := by
  rw [side0.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 809 941 46580 26760085252213126038363131088031072111664728868191948037574697801411 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 809 941 46580 26760085252213126038363131088031072111664728868191948037574697801411 1 := by
  rw [side1.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 809 941 46580 26760085252213126038363131088031072111664728868191948037574697801411 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 809 941 46580 26760085252213126038363131088031072111664728868191948037574697801411 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 1 8 :=
  (DualInput.spec (b := 1) (q := 8) (a := 809) (c := 941) (t := 46580) (z := 26760085252213126038363131088031072111664728868191948037574697801411)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 1 8 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 1) (q := 8) (a := 809) (c := 941) (t := 46580) (z := 26760085252213126038363131088031072111664728868191948037574697801411)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 1 8 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 1 8 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 1 8 40))) 1) y r) := by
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
  exact jet_orders (k:=1) (first:=809) (stop:=98264) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 1 8) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 1 8) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 1 8 := by
  unfold rootPack
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7782 (group (batchLow 1 8))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 1 8).1/Imin ≤ (1:ℝ)/10^18 := by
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
theorem faceResult : (outerAmounts 1 8).2/Imin ≤ (2089:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=2089) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R25


namespace Outer186.R33
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7782 52 128 (fun j => if j=0 then 8128 else 0) Lines1U128.read (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,8128,90136),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 12 2665 (radiusData >>> (lanes*95599))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := keptPrice 1 16 95599 98264 radFactor.val central1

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
      (show Tick cache rr shape 276 106 6 (4931979) from by decide +kernel)
      (show Tick cache rr shape 276 112 6 (-37701221) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 276 118 6 (41891146) from by decide +kernel)
      (show Tick cache rr shape 276 124 6 (8386778) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 276 130 6 (-7011386) from by decide +kernel)
      (show Tick cache rr shape 276 136 6 (-15072638) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 276 142 6 (-1968119) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 276 148 6 (-2447632) from by decide +kernel)
      (show Tick cache rr shape 276 154 5 (9102661) from by decide +kernel)))))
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
      (show Tick cache rate shape 321 0 1 (16225546954391016902) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 321 1 1 (7954465771562365734) from by decide +kernel)
      (show Tick cache rate shape 321 2 1 (2538701794485137442) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 321 3 1 (70230264365689945137) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 321 4 1 (7001524478259220934) from by decide +kernel)
      (show Tick cache rate shape 321 5 1 (-11289533437538191699) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 321 6 1 (-95165095710889641385) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 321 7 1 (-16940381799774962746) from by decide +kernel)
      (show Tick cache rate shape 321 8 1 (222173746267756365334) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 321 9 1 (-528889066037057414232) from by decide +kernel)
      (show Tick cache rate shape 321 10 1 (49493308119395331209) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 321 11 1 (179517837552455684479) from by decide +kernel)
      (show Tick cache rate shape 321 12 1 (-17729836964429991531) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 321 13 1 (-220076083614356609103) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 321 14 1 (-838036097331134101) from by decide +kernel)
      (show Tick cache rate shape 321 15 1 (-536693659180574663681) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 321 16 1 (-350072909237975556335) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 321 17 1 (416396200146873831448) from by decide +kernel)
      (show Tick cache rate shape 321 18 1 (270760607157425993228) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 321 19 1 (273864620795646924609) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 321 20 1 (609128329642701409897) from by decide +kernel)
      (show Tick cache rate shape 321 21 1 (-474931038291924128326) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 321 22 1 (222015797572839819223) from by decide +kernel)
      (show Tick cache rate shape 321 23 1 (788099997779834801247) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 321 24 1 (-26770474119997058329) from by decide +kernel)
      (show Tick cache rate shape 321 25 1 (-412679470008249011910) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 321 26 1 (-201501758009737508818) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 321 27 1 (-18196052621871313990) from by decide +kernel)
      (show Tick cache rate shape 321 28 1 (99084623233840493816) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 321 29 1 (465832236966251021490) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 321 30 1 (-128749289162227960611) from by decide +kernel)
      (show Tick cache rate shape 321 31 1 (-521593513719465776817) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 321 32 1 (366355427504400223634) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 321 33 1 (650137297872669728669) from by decide +kernel)
      (show Tick cache rate shape 321 34 1 (309953577849857757050) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 321 35 1 (-381937841831386593413) from by decide +kernel)
      (show Tick cache rate shape 321 36 1 (227506465568287951468) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 321 37 1 (-340460184806387268147) from by decide +kernel)
      (show Tick cache rate shape 321 38 1 (-284181561936402341380) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 321 39 1 (-961957429082109353119) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 321 40 1 (717774711795561444170) from by decide +kernel)
      (show Tick cache rate shape 321 41 1 (294571174601562994854) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 321 42 1 (-162679705149999708054) from by decide +kernel)
      (show Tick cache rate shape 321 43 1 (-972368276210831621233) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 321 44 1 (-876404900298298377039) from by decide +kernel)
      (show Tick cache rate shape 321 45 1 (243504074793018294083) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 321 46 1 (205196653741703670143) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 321 47 1 (106775448611077297055) from by decide +kernel)
      (show Tick cache rate shape 321 48 1 (518341198672864187870) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 321 49 1 (-160954532784257743474) from by decide +kernel)
      (show Tick cache rate shape 321 50 1 (724251604864270636506) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 321 51 1 (-388501926991508619953) from by decide +kernel)
      (show Tick cache rate shape 321 52 1 (63876559865579976115) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 321 53 1 (12097074070002727805) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 321 54 1 (4708457137940322456) from by decide +kernel)
      (show Tick cache rate shape 321 55 1 (124584474366818893894) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 321 56 1 (45041224629445508329) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 321 57 1 (-43641584166252857167) from by decide +kernel)
      (show Tick cache rate shape 321 58 1 (-105409284084453529807) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 321 59 1 (246416413880793332059) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 321 60 1 (-472571213562151681735) from by decide +kernel)
      (show Tick cache rate shape 321 61 1 (-602661087667335084331) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 321 62 1 (33678186360863393021) from by decide +kernel)
      (show Tick cache rate shape 321 63 1 (269884143358163012775) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 321 64 1 (-295058852194704728476) from by decide +kernel)
      (show Tick cache rate shape 321 65 1 (845394646697489390620) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 321 66 1 (-192802378056802524005) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 321 67 1 (6057802513304801960) from by decide +kernel)
      (show Tick cache rate shape 321 68 1 (585105008720664119300) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 321 69 1 (342988986562201059584) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 321 70 1 (699678096284454477066) from by decide +kernel)
      (show Tick cache rate shape 321 71 1 (424788204116721671901) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 321 72 1 (-205131670564135876603) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 321 73 1 (27467372252677986744) from by decide +kernel)
      (show Tick cache rate shape 321 74 1 (-374028635570260414920) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 321 75 1 (-416894622854955440271) from by decide +kernel)
      (show Tick cache rate shape 321 76 1 (-311767703137746662501) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 321 77 1 (-350918284526627329097) from by decide +kernel)
      (show Tick cache rate shape 321 78 1 (-409135405452646901174) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 321 79 1 (-799501799904656404433) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 321 80 1 (223422126817300017879) from by decide +kernel)
      (show Tick cache rate shape 321 81 1 (383183814513602189029) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 321 82 1 (816230852481188463285) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 321 83 1 (-1075241739791533445955) from by decide +kernel)
      (show Tick cache rate shape 321 84 1 (248932248493288665218) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 321 85 1 (-501299421055101486052) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 321 86 1 (101217265754785403096) from by decide +kernel)
      (show Tick cache rate shape 321 87 1 (11305087556397631422) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 321 88 1 (364243200992471864265) from by decide +kernel)
      (show Tick cache rate shape 321 89 1 (258320801402666371198) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 321 90 1 (102675664487747390732) from by decide +kernel)
      (show Tick cache rate shape 321 91 1 (-309617879092470972705) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 321 92 1 (505187573913075284566) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 321 93 1 (-151739881695486439896) from by decide +kernel)
      (show Tick cache rate shape 321 94 1 (-773065369610047393255) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 321 95 1 (902878419484157231329) from by decide +kernel)
      (show Tick cache rate shape 321 96 1 (-181118154596318463284) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 321 97 1 (-8024653088534507349) from by decide +kernel)
      (show Tick cache rate shape 321 98 1 (429795791952501729724) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 321 99 1 (-1045818742688379974215) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 321 100 1 (221312373097994755625) from by decide +kernel)
      (show Tick cache rate shape 321 101 1 (-7932161053398594375) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 321 102 1 (756855512531128228307) from by decide +kernel)
      (show Tick cache rate shape 321 103 1 (-370479594428212196049) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 321 104 1 (5229343485599295317) from by decide +kernel)
      (show Tick cache rate shape 321 105 1 (59812117270120830296) from by decide +kernel))))))))
    (by decide +kernel) (by decide +kernel)

theorem step5Eq : step5.val = Low.state qq.val 5 := by
  rw [step5.property,Low.base_eq qq.val,Low.steps_eq]

theorem step10Eq : step10.val = Low.state qq.val 10 := by
  rw [step10.property,step5Eq,Low.steps_eq]

theorem step12Eq : step12.val = Low.state qq.val 12 := by
  rw [step12.property,step10Eq,Low.steps_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side0Eq : side0.val = DualInput.data 8128 9754 46580 26940466277221987988496524560332540392890825404535467532981581760331 0 := by
  rw [side0.property,tilted.property,tailE.property,step12Eq,qq.property]
  exact Low.finish_eq 8128 9754 46580 26940466277221987988496524560332540392890825404535467532981581760331 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 8128 9754 46580 26940466277221987988496524560332540392890825404535467532981581760331 1 := by
  rw [side1.property,tilted.property,tailE.property,step12Eq,qq.property]
  exact Low.finish_eq 8128 9754 46580 26940466277221987988496524560332540392890825404535467532981581760331 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 8128 9754 46580 26940466277221987988496524560332540392890825404535467532981581760331 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 1 16 :=
  (DualInput.spec (b := 1) (q := 16) (a := 8128) (c := 9754) (t := 46580) (z := 26940466277221987988496524560332540392890825404535467532981581760331)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 1 16 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 1) (q := 16) (a := 8128) (c := 9754) (t := 46580) (z := 26940466277221987988496524560332540392890825404535467532981581760331)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 1 16 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 1 16 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 1 16 40))) 1) y r) := by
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
  exact jet_orders (k:=1) (first:=8128) (stop:=98264) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 1 16) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 1 16) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 1 16 := by
  unfold rootPack
  rw [kept_eq 1 16 95599 98264 radFactor.val central1 central1_eq]
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7782 (group (batchLow 1 16))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 1 16).1/Imin ≤ (38054077523:ℝ)/10^18 := by
  refine low_root_coarse (xs:=[root]) (limit:=38054077523) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 1 16).2/Imin ≤ (5937779759:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=5937779759) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R33
