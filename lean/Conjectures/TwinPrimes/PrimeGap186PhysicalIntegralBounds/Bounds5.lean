import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R05Proof
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.PriceTables
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.JetData
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R20Proof
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R28Proof
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R36Core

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

Certified prices and their integral bounds for rows 5, 20, 28, 36.
-/


namespace Outer186.R05
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7618 57 128 (fun j => if j=0 then 14045 else 0) Lines0U128.read (saved factors [
  ⟨(0,0,95639),source0⟩,
  ⟨(1,14045,81594),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 13 6442 (radiusData >>> (lanes*89197))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := keptPrice 0 5 89197 95639 radFactor.val central0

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
      (show Tick cache rr shape 279 106 6 (9380450) from by decide +kernel)
      (show Tick cache rr shape 279 112 6 (-32987131) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 279 118 6 (28836774) from by decide +kernel)
      (show Tick cache rr shape 279 124 6 (8468345) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 279 130 6 (-13851756) from by decide +kernel)
      (show Tick cache rr shape 279 136 6 (-1736422) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 279 142 6 (-752972) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 279 148 6 (-51703) from by decide +kernel)
      (show Tick cache rr shape 279 154 5 (2804695) from by decide +kernel)))))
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
      (show Tick cache rate shape 325 0 1 (30503128681583209623) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 1 1 (10617337056939563422) from by decide +kernel)
      (show Tick cache rate shape 325 2 1 (-4711156273251965477) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 325 3 1 (79601280449623374515) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 4 1 (2767233777233834773) from by decide +kernel)
      (show Tick cache rate shape 325 5 1 (10837630559326547393) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 6 1 (-25367185680011554149) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 7 1 (-63461302308723003722) from by decide +kernel)
      (show Tick cache rate shape 325 8 1 (118963929677163123726) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 9 1 (-233051049187148255588) from by decide +kernel)
      (show Tick cache rate shape 325 10 1 (22433524799892652903) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 11 1 (41155979304812845365) from by decide +kernel)
      (show Tick cache rate shape 325 12 1 (-3830772431487032751) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 13 1 (-242818802253893710045) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 14 1 (4337499349717566278) from by decide +kernel)
      (show Tick cache rate shape 325 15 1 (-308370410057778041462) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 325 16 1 (-166240908879016369554) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 17 1 (425590967875799391132) from by decide +kernel)
      (show Tick cache rate shape 325 18 1 (254837138342206702105) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 19 1 (144006534401027958723) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 20 1 (304026417312371747138) from by decide +kernel)
      (show Tick cache rate shape 325 21 1 (-284776310571525933695) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 22 1 (235840589914402965817) from by decide +kernel)
      (show Tick cache rate shape 325 23 1 (456208535280643956839) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 24 1 (-132544508243823632552) from by decide +kernel)
      (show Tick cache rate shape 325 25 1 (-342317628411410820369) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 26 1 (-105533149820363809597) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 27 1 (38980088210828818624) from by decide +kernel)
      (show Tick cache rate shape 325 28 1 (71580693370174514525) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 325 29 1 (183001741766827753896) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 30 1 (-239352405168639810066) from by decide +kernel)
      (show Tick cache rate shape 325 31 1 (-503443473794520156074) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 32 1 (218966006832924264293) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 33 1 (475618954967446859989) from by decide +kernel)
      (show Tick cache rate shape 325 34 1 (275880378617283882345) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 35 1 (-155967361900366980791) from by decide +kernel)
      (show Tick cache rate shape 325 36 1 (173773458538942598783) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 37 1 (-189115196241110775033) from by decide +kernel)
      (show Tick cache rate shape 325 38 1 (-197396879126249795218) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 39 1 (-443611775227521099561) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 40 1 (592034079127492403856) from by decide +kernel)
      (show Tick cache rate shape 325 41 1 (98788493657365023289) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 42 1 (-130490687037892200916) from by decide +kernel)
      (show Tick cache rate shape 325 43 1 (-597747602967080251050) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 44 1 (-658414773235170368117) from by decide +kernel)
      (show Tick cache rate shape 325 45 1 (143157686872292034363) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 46 1 (150867827053575401640) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 47 1 (52353455986792968951) from by decide +kernel)
      (show Tick cache rate shape 325 48 1 (288653419405993419948) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 49 1 (-81433580952437979307) from by decide +kernel)
      (show Tick cache rate shape 325 50 1 (447922107133483623871) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 51 1 (-218369763205057368089) from by decide +kernel)
      (show Tick cache rate shape 325 52 1 (33935260810235779649) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 53 1 (3168572484053892488) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 54 1 (1245413037657287350) from by decide +kernel)
      (show Tick cache rate shape 325 55 1 (108256478019551890123) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 325 56 1 (38313034955034059627) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 57 1 (-7194989156821899669) from by decide +kernel)
      (show Tick cache rate shape 325 58 1 (-87699164087083326642) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 59 1 (109727599444686517052) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 60 1 (-167942357714774265149) from by decide +kernel)
      (show Tick cache rate shape 325 61 1 (-275944842058976933199) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 62 1 (5705686739210427046) from by decide +kernel)
      (show Tick cache rate shape 325 63 1 (100826067000082333992) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 64 1 (-116184344558033735072) from by decide +kernel)
      (show Tick cache rate shape 325 65 1 (394504559580252411681) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 66 1 (-72728424200567450665) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 67 1 (-39826906871908727406) from by decide +kernel)
      (show Tick cache rate shape 325 68 1 (272286041043389411794) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 325 69 1 (77564224915108331344) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 70 1 (466013606613428324589) from by decide +kernel)
      (show Tick cache rate shape 325 71 1 (204398127168302200657) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 72 1 (-163818669502680826514) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 73 1 (24970654277548281877) from by decide +kernel)
      (show Tick cache rate shape 325 74 1 (-289603572993079329277) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 75 1 (-192815248651389286732) from by decide +kernel)
      (show Tick cache rate shape 325 76 1 (-100664561339670630300) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 77 1 (-137387465985368046212) from by decide +kernel)
      (show Tick cache rate shape 325 78 1 (-318605601541800264100) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 79 1 (-299017693396803545787) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 80 1 (66504877770806096092) from by decide +kernel)
      (show Tick cache rate shape 325 81 1 (277267522404904145822) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 325 82 1 (455877978013799620773) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 83 1 (-517108373402559727722) from by decide +kernel)
      (show Tick cache rate shape 325 84 1 (97789726195917838619) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 85 1 (-328262375771802604471) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 86 1 (57389889304856263749) from by decide +kernel)
      (show Tick cache rate shape 325 87 1 (9430646939826991400) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 88 1 (263090473455343322392) from by decide +kernel)
      (show Tick cache rate shape 325 89 1 (128646592187227950031) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 90 1 (35176328209882707466) from by decide +kernel)
      (show Tick cache rate shape 325 91 1 (-143025359893975244468) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 92 1 (199497361300682184967) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 93 1 (-51002061556203228072) from by decide +kernel)
      (show Tick cache rate shape 325 94 1 (-529672612218298993988) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 95 1 (554537801136115958425) from by decide +kernel)
      (show Tick cache rate shape 325 96 1 (-93984799289827434588) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 97 1 (-5978178105816238017) from by decide +kernel)
      (show Tick cache rate shape 325 98 1 (279379679055917355194) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 99 1 (-600807756112018470200) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 100 1 (105758154716097806557) from by decide +kernel)
      (show Tick cache rate shape 325 101 1 (-8508221421525428630) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 102 1 (372358495470418555267) from by decide +kernel)
      (show Tick cache rate shape 325 103 1 (-147486807203063727030) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 104 1 (4669892032393678740) from by decide +kernel)
      (show Tick cache rate shape 325 105 1 (20749121236622003590) from by decide +kernel))))))))
    (by decide +kernel) (by decide +kernel)

theorem step5Eq : step5.val = Low.state qq.val 5 := by
  rw [step5.property,Low.base_eq qq.val,Low.steps_eq]

theorem step6Eq : step6.val = Low.state qq.val 6 := by
  rw [step6.property,step5Eq,Low.steps_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side0Eq : side0.val = DualInput.data 14045 16855 49152 26948485908977405613697811207842689181856452982028709557942594219296 0 := by
  rw [side0.property,tilted.property,tailE.property,step6Eq,qq.property]
  exact Low.finish_eq 14045 16855 49152 26948485908977405613697811207842689181856452982028709557942594219296 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 14045 16855 49152 26948485908977405613697811207842689181856452982028709557942594219296 1 := by
  rw [side1.property,tilted.property,tailE.property,step6Eq,qq.property]
  exact Low.finish_eq 14045 16855 49152 26948485908977405613697811207842689181856452982028709557942594219296 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 14045 16855 49152 26948485908977405613697811207842689181856452982028709557942594219296 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 0 5 :=
  (DualInput.spec (b := 0) (q := 5) (a := 14045) (c := 16855) (t := 49152) (z := 26948485908977405613697811207842689181856452982028709557942594219296)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 0 5 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 0) (q := 5) (a := 14045) (c := 16855) (t := 49152) (z := 26948485908977405613697811207842689181856452982028709557942594219296)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 0 5 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 0 5 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 0 5 40))) 0) y r) := by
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
  exact jet_orders (k:=1) (first:=14045) (stop:=95639) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 0 5) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 0 5) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 0 5 := by
  unfold rootPack
  rw [kept_eq 0 5 89197 95639 radFactor.val central0 central0_eq]
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7618 (group (batchLow 0 5))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 0 5).1/Imin ≤ (300901046806:ℝ)/10^18 := by
  refine low_root_coarse (xs:=[root]) (limit:=300901046806) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 0 5).2/Imin ≤ (102336788484:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=102336788484) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R05


namespace Outer186.R20
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7782 59 165 (fun _ => 0) (linesOf table 1 165) (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,25,98239),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 6 38 (radiusData >>> (lanes*98226))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := lowPrice 1 3 98226 98264 radFactor.val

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
      (show Tick cache rate shape 299 0 1 (779659876086523) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 1 1 (16066935703436) from by decide +kernel)
      (show Tick cache rate shape 299 2 1 (1195535396217) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 299 3 1 (3731589551195) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 4 1 (93190644014) from by decide +kernel)
      (show Tick cache rate shape 299 5 1 (68502851788) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 6 1 (63814382890) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 7 1 (12425501711) from by decide +kernel)
      (show Tick cache rate shape 299 8 1 (226629792970) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 9 1 (6362008982) from by decide +kernel)
      (show Tick cache rate shape 299 10 1 (187423156) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 11 1 (13460193188) from by decide +kernel)
      (show Tick cache rate shape 299 12 1 (332692525723) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 13 1 (862898952514) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 14 1 (4230176166116) from by decide +kernel)
      (show Tick cache rate shape 299 15 1 (6528970762) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 299 16 1 (5326242849) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 17 1 (32524173901) from by decide +kernel)
      (show Tick cache rate shape 299 18 1 (27476469765) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 19 1 (5963864908) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 20 1 (4892632381) from by decide +kernel)
      (show Tick cache rate shape 299 21 1 (29205546977) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 22 1 (211891176678) from by decide +kernel)
      (show Tick cache rate shape 299 23 1 (1222895908) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 24 1 (3255846409) from by decide +kernel)
      (show Tick cache rate shape 299 25 1 (43215944754) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 26 1 (741683228) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 27 1 (3872082851) from by decide +kernel)
      (show Tick cache rate shape 299 28 1 (3092739448) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 299 29 1 (157319048) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 30 1 (44771236) from by decide +kernel)
      (show Tick cache rate shape 299 31 1 (4275942) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 32 1 (867054633) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 33 1 (3541582121) from by decide +kernel)
      (show Tick cache rate shape 299 34 1 (19831923031) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 35 1 (1776576209) from by decide +kernel)
      (show Tick cache rate shape 299 36 1 (8724080496) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 37 1 (152338134) from by decide +kernel)
      (show Tick cache rate shape 299 38 1 (23620247) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 39 1 (2489266349) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 40 1 (14582599466) from by decide +kernel)
      (show Tick cache rate shape 299 41 1 (67985533) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 42 1 (304032005) from by decide +kernel)
      (show Tick cache rate shape 299 43 1 (459949307) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 44 1 (2158303494) from by decide +kernel)
      (show Tick cache rate shape 299 45 1 (598712728) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 46 1 (2811644251) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 47 1 (773792625) from by decide +kernel)
      (show Tick cache rate shape 299 48 1 (907863716) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 49 1 (30654960) from by decide +kernel)
      (show Tick cache rate shape 299 50 1 (2920572374) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 51 1 (346211067) from by decide +kernel)
      (show Tick cache rate shape 299 52 1 (552396467) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 53 1 (28769422904529793) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 54 1 (591953149641204) from by decide +kernel)
      (show Tick cache rate shape 299 55 1 (137356639600502) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 299 56 1 (2510056791749) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 57 1 (2334422482929) from by decide +kernel)
      (show Tick cache rate shape 299 58 1 (265519005250) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 59 1 (893913099426) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 60 1 (43468140196) from by decide +kernel)
      (show Tick cache rate shape 299 61 1 (49563393247) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 62 1 (2008922656) from by decide +kernel)
      (show Tick cache rate shape 299 63 1 (28909315670) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 64 1 (189852404013) from by decide +kernel)
      (show Tick cache rate shape 299 65 1 (39819368428) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 66 1 (22238782882) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 67 1 (494102238683) from by decide +kernel)
      (show Tick cache rate shape 299 68 1 (173987850681) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 299 69 1 (918937617) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 70 1 (1190926024287) from by decide +kernel)
      (show Tick cache rate shape 299 71 1 (26797339189) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 72 1 (119091346907) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 73 1 (141353861430) from by decide +kernel)
      (show Tick cache rate shape 299 74 1 (31709776494407) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 75 1 (1069239529055) from by decide +kernel)
      (show Tick cache rate shape 299 76 1 (60021946816) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 77 1 (733603221) from by decide +kernel)
      (show Tick cache rate shape 299 78 1 (1532889531) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 79 1 (90775297075) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 80 1 (2359968597) from by decide +kernel)
      (show Tick cache rate shape 299 81 1 (1005915846136) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 299 82 1 (129256527111) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 83 1 (16676002204) from by decide +kernel)
      (show Tick cache rate shape 299 84 1 (21703780734) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 85 1 (1583602908342) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 86 1 (113026453215) from by decide +kernel)
      (show Tick cache rate shape 299 87 1 (155510508039681) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 88 1 (7772836322512) from by decide +kernel)
      (show Tick cache rate shape 299 89 1 (318876706409) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 90 1 (23390331828) from by decide +kernel)
      (show Tick cache rate shape 299 91 1 (745580384) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 92 1 (32989792276) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 93 1 (995131933) from by decide +kernel)
      (show Tick cache rate shape 299 94 1 (153734350) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 95 1 (533481801845) from by decide +kernel)
      (show Tick cache rate shape 299 96 1 (11134654693) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 97 1 (43969905889665) from by decide +kernel)
      (show Tick cache rate shape 299 98 1 (725747136945) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 99 1 (78966003846) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 299 100 1 (102671701348) from by decide +kernel)
      (show Tick cache rate shape 299 101 1 (12209396226424) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 299 102 1 (106658998131) from by decide +kernel)
      (show Tick cache rate shape 299 103 1 (12641730438) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 299 104 1 (3419238923776) from by decide +kernel)
      (show Tick cache rate shape 299 105 1 (20133995324) from by decide +kernel))))))))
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
theorem side0Eq : side0.val = DualInput.data 25 51 46580 23476368829088675640109891781470505931104314942900186361882475229849 0 := by
  rw [side0.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 25 51 46580 23476368829088675640109891781470505931104314942900186361882475229849 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 25 51 46580 23476368829088675640109891781470505931104314942900186361882475229849 1 := by
  rw [side1.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 25 51 46580 23476368829088675640109891781470505931104314942900186361882475229849 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 25 51 46580 23476368829088675640109891781470505931104314942900186361882475229849 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 1 3 :=
  (DualInput.spec (b := 1) (q := 3) (a := 25) (c := 51) (t := 46580) (z := 23476368829088675640109891781470505931104314942900186361882475229849)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 1 3 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 1) (q := 3) (a := 25) (c := 51) (t := 46580) (z := 23476368829088675640109891781470505931104314942900186361882475229849)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 1 3 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 1 3 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 1 3 40))) 1) y r) := by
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
  exact jet_orders (k:=1) (first:=25) (stop:=98264) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 1 3) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 1 3) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 1 3 := by
  unfold rootPack
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7782 (group (batchLow 1 3))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 1 3).1/Imin ≤ (1:ℝ)/10^18 := by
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
theorem faceResult : (outerAmounts 1 3).2/Imin ≤ (1765:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=1765) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R20


namespace Outer186.R28
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7782 53 141 (fun _ => 0) (linesOf table 1 141) (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,2116,96148),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 12 2665 (radiusData >>> (lanes*95599))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := keptPrice 1 11 95599 98264 radFactor.val central1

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
      (show Tick cache rr shape 258 106 6 (299387) from by decide +kernel)
      (show Tick cache rr shape 258 112 6 (-2448464) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 258 118 6 (2600119) from by decide +kernel)
      (show Tick cache rr shape 258 124 6 (683876) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 258 130 6 (-235601) from by decide +kernel)
      (show Tick cache rr shape 258 136 6 (-1180749) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 258 142 6 (-194386) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 258 148 6 (-167310) from by decide +kernel)
      (show Tick cache rr shape 258 154 5 (654158) from by decide +kernel)))))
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
      (show Tick cache rate shape 303 0 1 (1361133356921236526) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 1 1 (178791465380427715) from by decide +kernel)
      (show Tick cache rate shape 303 2 1 (-52969118737207507) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 303 3 1 (3178638219063542976) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 4 1 (249418971506490092) from by decide +kernel)
      (show Tick cache rate shape 303 5 1 (190250718953371964) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 6 1 (-2758182009845444843) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 7 1 (-636496938580314365) from by decide +kernel)
      (show Tick cache rate shape 303 8 1 (10310558997858112887) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 9 1 (-23880418275242573296) from by decide +kernel)
      (show Tick cache rate shape 303 10 1 (419844729790668949) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 303 11 1 (4535965495122488145) from by decide +kernel)
      (show Tick cache rate shape 303 12 1 (-528030729954856166) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 13 1 (-9100756370631451913) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 14 1 (222226656381721620) from by decide +kernel)
      (show Tick cache rate shape 303 15 1 (-23611913118186538958) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 303 16 1 (-14177404190042241239) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 17 1 (17123070610257705874) from by decide +kernel)
      (show Tick cache rate shape 303 18 1 (10182929666673285597) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 19 1 (12772670689595333768) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 20 1 (26057813028336656366) from by decide +kernel)
      (show Tick cache rate shape 303 21 1 (-16568867791100591209) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 22 1 (8825619258107160213) from by decide +kernel)
      (show Tick cache rate shape 303 23 1 (33395253709335707761) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 303 24 1 (-1148433757250733590) from by decide +kernel)
      (show Tick cache rate shape 303 25 1 (-14726463262419294405) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 26 1 (-9498872213434397532) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 27 1 (-849911767098168758) from by decide +kernel)
      (show Tick cache rate shape 303 28 1 (3549764840544589980) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 303 29 1 (20701784091986166843) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 30 1 (-5286613549060866833) from by decide +kernel)
      (show Tick cache rate shape 303 31 1 (-19560287637901075517) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 32 1 (15121421318888359860) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 33 1 (24725573667545843643) from by decide +kernel)
      (show Tick cache rate shape 303 34 1 (11348496506231207906) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 35 1 (-17343923807002183238) from by decide +kernel)
      (show Tick cache rate shape 303 36 1 (8542684257908276886) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 303 37 1 (-14927564918197901961) from by decide +kernel)
      (show Tick cache rate shape 303 38 1 (-11082415796021028539) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 39 1 (-39453078506006838708) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 40 1 (25825876408003838320) from by decide +kernel)
      (show Tick cache rate shape 303 41 1 (13431602590277312586) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 42 1 (-6091228220338753423) from by decide +kernel)
      (show Tick cache rate shape 303 43 1 (-39149978351271283741) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 303 44 1 (-32096996967360221044) from by decide +kernel)
      (show Tick cache rate shape 303 45 1 (10929138373109910636) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 46 1 (8092679989847512514) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 47 1 (4927530859048555028) from by decide +kernel)
      (show Tick cache rate shape 303 48 1 (22022529299842718050) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 49 1 (-7591269855459554878) from by decide +kernel)
      (show Tick cache rate shape 303 50 1 (28145171516226270547) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 303 51 1 (-16794157061612243681) from by decide +kernel)
      (show Tick cache rate shape 303 52 1 (3058822153325219736) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 53 1 (9131895797548778717) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 54 1 (316365993229372977) from by decide +kernel)
      (show Tick cache rate shape 303 55 1 (16795064595106479075) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 303 56 1 (5319889925746243207) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 57 1 (-3805056562614955169) from by decide +kernel)
      (show Tick cache rate shape 303 58 1 (-9170343874619516048) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 59 1 (33570165963962548094) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 60 1 (-69925311679953345696) from by decide +kernel)
      (show Tick cache rate shape 303 61 1 (-76743721888291966193) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 62 1 (-2314458297127110343) from by decide +kernel)
      (show Tick cache rate shape 303 63 1 (37532372479862821057) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 303 64 1 (-39877859418111093821) from by decide +kernel)
      (show Tick cache rate shape 303 65 1 (108053302728733720947) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 66 1 (-27199094337610034456) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 67 1 (1574069037777297809) from by decide +kernel)
      (show Tick cache rate shape 303 68 1 (81530047713513136386) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 303 69 1 (51826277867634203330) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 70 1 (81600969934109735561) from by decide +kernel)
      (show Tick cache rate shape 303 71 1 (50846197351379265950) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 72 1 (-18362251144678782533) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 73 1 (1335760565936723918) from by decide +kernel)
      (show Tick cache rate shape 303 74 1 (-46070132403444848304) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 75 1 (-51360152529887485433) from by decide +kernel)
      (show Tick cache rate shape 303 76 1 (-45722252157438503894) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 303 77 1 (-45419655132588757150) from by decide +kernel)
      (show Tick cache rate shape 303 78 1 (-41031829103248327842) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 79 1 (-110698007837691894554) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 80 1 (34005737216686668516) from by decide +kernel)
      (show Tick cache rate shape 303 81 1 (45175812498138185136) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 303 82 1 (92844327969916235418) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 83 1 (-129103718751030346055) from by decide +kernel)
      (show Tick cache rate shape 303 84 1 (32542165715950649166) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 85 1 (-58631344493536248279) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 86 1 (12344706260361817009) from by decide +kernel)
      (show Tick cache rate shape 303 87 1 (2066017767411592045) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 88 1 (42820937854052373622) from by decide +kernel)
      (show Tick cache rate shape 303 89 1 (30769471140843391109) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 303 90 1 (14011078458007557167) from by decide +kernel)
      (show Tick cache rate shape 303 91 1 (-37406015998728119171) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 92 1 (65525663619875493168) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 93 1 (-21022995128527006704) from by decide +kernel)
      (show Tick cache rate shape 303 94 1 (-87595757005992220857) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 95 1 (101970909116675454031) from by decide +kernel)
      (show Tick cache rate shape 303 96 1 (-21536435378060492211) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 303 97 1 (-1118775450252262826) from by decide +kernel)
      (show Tick cache rate shape 303 98 1 (47714606994804500253) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 99 1 (-118537563653668959855) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 303 100 1 (26825362975241296743) from by decide +kernel)
      (show Tick cache rate shape 303 101 1 (-972257037722031968) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 303 102 1 (91160341729325076488) from by decide +kernel)
      (show Tick cache rate shape 303 103 1 (-48728567120421412925) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 303 104 1 (702692166231320108) from by decide +kernel)
      (show Tick cache rate shape 303 105 1 (8340822786571577906) from by decide +kernel))))))))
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
theorem side0Eq : side0.val = DualInput.data 2116 3176 46580 26900403902818929208152207562036440864994539202127210630564844236703 0 := by
  rw [side0.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 2116 3176 46580 26900403902818929208152207562036440864994539202127210630564844236703 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 2116 3176 46580 26900403902818929208152207562036440864994539202127210630564844236703 1 := by
  rw [side1.property,tilted.property,tailE.property,step32Eq,qq.property]
  exact Low.finish_eq 2116 3176 46580 26900403902818929208152207562036440864994539202127210630564844236703 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 2116 3176 46580 26900403902818929208152207562036440864994539202127210630564844236703 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 1 11 :=
  (DualInput.spec (b := 1) (q := 11) (a := 2116) (c := 3176) (t := 46580) (z := 26900403902818929208152207562036440864994539202127210630564844236703)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 1 11 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 1) (q := 11) (a := 2116) (c := 3176) (t := 46580) (z := 26900403902818929208152207562036440864994539202127210630564844236703)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 1 11 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 1 11 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 1 11 40))) 1) y r) := by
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
  exact jet_orders (k:=1) (first:=2116) (stop:=98264) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 1 11) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 1 11) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 1 11 := by
  unfold rootPack
  rw [kept_eq 1 11 95599 98264 radFactor.val central1 central1_eq]
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7782 (group (batchLow 1 11))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 1 11).1/Imin ≤ (14362:ℝ)/10^18 := by
  refine low_root_coarse (xs:=[root]) (limit:=14362) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 1 11).2/Imin ≤ (24579:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=24579) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R28


namespace Outer186.R36
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T00 (faceUses rootUses)

def rate := costs 7782 51 128 (fun j => if j=0 then 14045 else 0) Lines1U128.read (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,14045,84219),source1⟩])

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def radFactor : {v : ℕ // v = revResize lanes lanes 12 2665 (radiusData >>> (lanes*95599))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def rootPack := keptPrice 1 19 95599 98264 radFactor.val central1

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
      (show Tick cache rr shape 285 106 6 (6269660) from by decide +kernel)
      (show Tick cache rr shape 285 112 6 (-46957303) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 285 118 6 (52828006) from by decide +kernel)
      (show Tick cache rr shape 285 124 6 (9284244) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 285 130 6 (-9607915) from by decide +kernel)
      (show Tick cache rr shape 285 136 6 (-17574922) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 285 142 6 (-2316765) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 285 148 6 (-2936684) from by decide +kernel)
      (show Tick cache rr shape 285 154 5 (11122491) from by decide +kernel)))))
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
      (show Tick cache rate shape 330 0 1 (31094755097850875192) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 1 1 (9600056414358483714) from by decide +kernel)
      (show Tick cache rate shape 330 2 1 (-6451769767701734039) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 3 1 (102916631212221163076) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 4 1 (3820392343202157202) from by decide +kernel)
      (show Tick cache rate shape 330 5 1 (9790247625485647315) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 6 1 (-40441020643430382305) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 7 1 (-61414870792217873511) from by decide +kernel)
      (show Tick cache rate shape 330 8 1 (144571906965905834568) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 9 1 (-299824889387766851315) from by decide +kernel)
      (show Tick cache rate shape 330 10 1 (16039777026636438748) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 11 1 (71735572104821153310) from by decide +kernel)
      (show Tick cache rate shape 330 12 1 (-3963840583143481565) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 13 1 (-306083332867097502818) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 14 1 (6403374296760615533) from by decide +kernel)
      (show Tick cache rate shape 330 15 1 (-372884585361564824518) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 16 1 (-187121614584953194798) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 17 1 (511284824533955991220) from by decide +kernel)
      (show Tick cache rate shape 330 18 1 (316981072112927780949) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 19 1 (168903110398312555687) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 20 1 (376687273937360328326) from by decide +kernel)
      (show Tick cache rate shape 330 21 1 (-352617046485244916989) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 22 1 (289070700387480096099) from by decide +kernel)
      (show Tick cache rate shape 330 23 1 (551690754118127673888) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 24 1 (-149496334899223834935) from by decide +kernel)
      (show Tick cache rate shape 330 25 1 (-423104771524466790002) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 26 1 (-117861147939142556081) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 27 1 (37774676871197704738) from by decide +kernel)
      (show Tick cache rate shape 330 28 1 (82531245616727496872) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 29 1 (202461264532289407986) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 30 1 (-297454705804978130826) from by decide +kernel)
      (show Tick cache rate shape 330 31 1 (-615840682345177737138) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 32 1 (279069623058314933828) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 33 1 (592329019128380482529) from by decide +kernel)
      (show Tick cache rate shape 330 34 1 (337110591083069578232) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 35 1 (-170853392710354707505) from by decide +kernel)
      (show Tick cache rate shape 330 36 1 (209105228787840835563) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 37 1 (-237899675904768079115) from by decide +kernel)
      (show Tick cache rate shape 330 38 1 (-240058147456841406773) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 39 1 (-546454904066597304825) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 40 1 (721598187353197966261) from by decide +kernel)
      (show Tick cache rate shape 330 41 1 (119707439296481271213) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 42 1 (-144722111509122522413) from by decide +kernel)
      (show Tick cache rate shape 330 43 1 (-736125657356237515751) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 44 1 (-801071132406543701016) from by decide +kernel)
      (show Tick cache rate shape 330 45 1 (168174347007344263347) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 46 1 (168486061884840724784) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 47 1 (67520498567632095425) from by decide +kernel)
      (show Tick cache rate shape 330 48 1 (349509357750786963118) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 49 1 (-101891824245221828859) from by decide +kernel)
      (show Tick cache rate shape 330 50 1 (544205411066728550105) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 51 1 (-252032867670061998044) from by decide +kernel)
      (show Tick cache rate shape 330 52 1 (40263594201509831188) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 53 1 (3689837035636254026) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 54 1 (-1338958416965119266) from by decide +kernel)
      (show Tick cache rate shape 330 55 1 (115185925447854246591) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 56 1 (65564434558125582611) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 57 1 (23476849474777823667) from by decide +kernel)
      (show Tick cache rate shape 330 58 1 (-129467094165811876275) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 59 1 (126379445840387538435) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 60 1 (-158030021146427573361) from by decide +kernel)
      (show Tick cache rate shape 330 61 1 (-332889763926583688545) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 62 1 (6076344675753216107) from by decide +kernel)
      (show Tick cache rate shape 330 63 1 (117733393199086768618) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 64 1 (-108545909150971039677) from by decide +kernel)
      (show Tick cache rate shape 330 65 1 (457172251702812335098) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 66 1 (-83123290042239347284) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 67 1 (-131168477007816094089) from by decide +kernel)
      (show Tick cache rate shape 330 68 1 (269303045496867832412) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 69 1 (64783457237407664828) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 70 1 (591774735346759185924) from by decide +kernel)
      (show Tick cache rate shape 330 71 1 (248644336606579014817) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 72 1 (-243632089933005830747) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 73 1 (50397284864366629010) from by decide +kernel)
      (show Tick cache rate shape 330 74 1 (-329718820717031579701) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 75 1 (-172593108693268476977) from by decide +kernel)
      (show Tick cache rate shape 330 76 1 (-93818569635551307494) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 77 1 (-166588948375273629243) from by decide +kernel)
      (show Tick cache rate shape 330 78 1 (-436244470227386189900) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 79 1 (-281067398862200527151) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 80 1 (49758877588004105246) from by decide +kernel)
      (show Tick cache rate shape 330 81 1 (315482597255291287985) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 82 1 (556767806630177807354) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 83 1 (-622673269843243045268) from by decide +kernel)
      (show Tick cache rate shape 330 84 1 (121648614427716712601) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 85 1 (-365722908337520924576) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 86 1 (61193797202097700574) from by decide +kernel)
      (show Tick cache rate shape 330 87 1 (14280321981836144099) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 88 1 (318067164512575602672) from by decide +kernel)
      (show Tick cache rate shape 330 89 1 (155045391958609060871) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 90 1 (41537323999988130764) from by decide +kernel)
      (show Tick cache rate shape 330 91 1 (-174307507997757361256) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 92 1 (233822008109091897588) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 93 1 (-61697554524314271103) from by decide +kernel)
      (show Tick cache rate shape 330 94 1 (-641537821828558757716) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 95 1 (657768686166161115633) from by decide +kernel)
      (show Tick cache rate shape 330 96 1 (-113983870258056632858) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 97 1 (-9594376170747717825) from by decide +kernel)
      (show Tick cache rate shape 330 98 1 (339766472303171493882) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 99 1 (-718199890576988592475) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 100 1 (130583468731418374062) from by decide +kernel)
      (show Tick cache rate shape 330 101 1 (-7143919104698023138) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 102 1 (433219929863446687315) from by decide +kernel)
      (show Tick cache rate shape 330 103 1 (-172279932034763920026) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 104 1 (4847298464902415054) from by decide +kernel)
      (show Tick cache rate shape 330 105 1 (25482067505646498127) from by decide +kernel))))))))
    (by decide +kernel) (by decide +kernel)

theorem step5Eq : step5.val = Low.state qq.val 5 := by
  rw [step5.property,Low.base_eq qq.val,Low.steps_eq]

theorem step6Eq : step6.val = Low.state qq.val 6 := by
  rw [step6.property,step5Eq,Low.steps_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side0Eq : side0.val = DualInput.data 14045 16855 46580 26948485908977405613697811207842689181856452982028709557942594219296 0 := by
  rw [side0.property,tilted.property,tailE.property,step6Eq,qq.property]
  exact Low.finish_eq 14045 16855 46580 26948485908977405613697811207842689181856452982028709557942594219296 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 14045 16855 46580 26948485908977405613697811207842689181856452982028709557942594219296 1 := by
  rw [side1.property,tilted.property,tailE.property,step6Eq,qq.property]
  exact Low.finish_eq 14045 16855 46580 26948485908977405613697811207842689181856452982028709557942594219296 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 14045 16855 46580 26948485908977405613697811207842689181856452982028709557942594219296 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 1 19 :=
  (DualInput.spec (b := 1) (q := 19) (a := 14045) (c := 16855) (t := 46580) (z := 26948485908977405613697811207842689181856452982028709557942594219296)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 1 19 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 1) (q := 19) (a := 14045) (c := 16855) (t := 46580) (z := 26948485908977405613697811207842689181856452982028709557942594219296)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem radiusEq : radiusData = radialInput 1 19 40 := certify.down.2.2

theorem radialOk : RadialTable (lowW 1 19 40) radiusData := by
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
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (lowW 1 19 40))) 1) y r) := by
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
  exact jet_orders (k:=1) (first:=14045) (stop:=98264) bounded 12 (by decide +kernel)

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
theorem faceSchedule : Schedule (endRadial 1 19) [0,1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T00.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants codeWord Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (endRadial 1 19) [1] (jetTarget 40) [root] := by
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
theorem rootPackEq : rootPack = batchLow 1 19 := by
  unfold rootPack
  rw [kept_eq 1 19 95599 98264 radFactor.val central1 central1_eq]
  apply lowPrice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad40 (by decide))
  rw [radFactor.property,radiusEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7782 (group (batchLow 1 19))) shape 106 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, rootPackEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 1 19).1/Imin ≤ (19352692647427:ℝ)/10^18 := by
  refine low_root_coarse (xs:=[root]) (limit:=19352692647427) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 1 19).2/Imin ≤ (3611707956032:ℝ)/10^18 := by
  refine AngleSum.rate_low_outer (x:=face) (limit:=3611707956032) setup (by decide) faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T00.faceUses) (ys:=Graph.T00.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R36
