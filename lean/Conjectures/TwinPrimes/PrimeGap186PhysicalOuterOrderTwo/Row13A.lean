import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row13Bank
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.AngleTable
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.OuterRate

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.SourceCertificate.AngleSum
open Physical186.Coarse PackedNat

namespace Outer186OrderTwo.Row13
noncomputable section

def chFirst (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k = 1 then 40960 else if k = 2 then 27306 else 68266

def chActive (k : ℕ) : ℕ :=
  if k = 0 then 26007 else 27373

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp0 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224Fine 26007 (revResize lanes lanes ((26007 : ℕ).log2 + 1) 26007 (pc3.val >>> (lanes * 0)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn0 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224Fine 26007 (revResize lanes lanes ((26007 : ℕ).log2 + 1) 26007 (pc3.val >>> (lanes * 0)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp1 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224Fine 27373 (revResize lanes lanes ((27373 : ℕ).log2 + 1) 27373 (pc2.val >>> (lanes * 40960)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn1 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224Fine 27373 (revResize lanes lanes ((27373 : ℕ).log2 + 1) 27373 (pc2.val >>> (lanes * 40960)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp2 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224Fine 27373 (revResize lanes lanes ((27373 : ℕ).log2 + 1) 27373 (pc1.val >>> (lanes * 27306)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn2 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224Fine 27373 (revResize lanes lanes ((27373 : ℕ).log2 + 1) 27373 (pc1.val >>> (lanes * 27306)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp3 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224Fine 27373 (revResize lanes lanes ((27373 : ℕ).log2 + 1) 27373 (pc0.val >>> (lanes * 68266)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn3 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224Fine 27373 (revResize lanes lanes ((27373 : ℕ).log2 + 1) 27373 (pc0.val >>> (lanes * 68266)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def allM0 : {v : ℕ // v = (1 <<< (224 * 26007)) - 1} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def allM1 : {v : ℕ // v = (1 <<< (224 * 27373)) - 1} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

noncomputable def dUpFun (k : ℕ) : ℕ :=
  if k = 0 then dUp0.val else if k = 1 then dUp1.val else if k = 2 then dUp2.val else dUp3.val

noncomputable def dDnFun (k : ℕ) : ℕ :=
  if k = 0 then dDn0.val else if k = 1 then dDn1.val else if k = 2 then dDn2.val else dDn3.val

noncomputable def allMFun (k : ℕ) : ℕ :=
  if k = 0 then allM0.val else allM1.val

noncomputable def faceRate : Rate :=
  Outer186OrderTwo.RateCore.fastRate224 47 Outer186OrderTwo.Angle.angTbl m chFirst chActive dUpFun dDnFun allMFun
    (fun idx => DickmanNat.up (strideSum (AngleSum.keys 0 (4 * idx)) * 2 ^ 194 * (10 ^ 10 * N * RankData.rawScale)) (2 ^ 253))


theorem faceRate_sound :
    faceRate.Sound m 164
      (fun y r => 10 ^ 10 * price (combined (pData.outerRadial (physicalSourceRadialMask 0 13 40)) 0) y r) := by
  refine Outer186OrderTwo.RateCore.fastPalmRate224Fine_sound Outer186OrderTwo.Face.faceTbl_eq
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
noncomputable def f0 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 0 4 18740165312296555891512963514668110323801819979743968893701410162373512500841185101121789587029086790467103378194300928 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f1 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 4 4 (-105876598723071662245857721524940817245531066587228793992476468435368011770696780359397994558617549703595458490793984) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f2 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 8 4 (-14732047506263081512341976934407563704816981582918824360675258213925788943824508457368404970285668244883325115695104) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f3 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 12 4 20134569059217657179498856457071258227199872992552673484031660758867356894637489338256013718297792522413766550224896 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f4 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 16 4 12614771254566165493142187396640916061958894989493106601538899930507562506641917418267376245479280031948444008448000 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f5 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 20 4 (-21933318690188504102340000411926166077053434008331264700180601251118401569676725344095898471157244943088386909929472) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f6 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 24 4 15526367048653375992477474894081886224541114202497380446253159431945078317217314988770493124419188717404418125856768 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f7 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 28 4 15026868696720373458643113393128208508226992042354371737131547624920105985110488032435357572345669156140737976336384 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f8 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 32 4 1894378233759185544563574715798455064394955530395381347397220120577523655778096951275557603179033255211444956299264 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f9 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 36 4 (-26535047490013159562570394018730289925016952467527245153171331852593320825378279334714965998920845359434876906897408) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f10 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 40 4 9618084535097107896918164888319655012889572360113687417100955947873306811624644749451764996640815744467116947931136 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f11 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 44 4 (-9007664460784365366521640571128023615078592509711621315281361526327219886041698358929761509804843203154854723715072) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f12 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 48 4 7830186926057244571407810456873303144003562512535803230773489348863293820731725874815095056595411911762744956682240 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f13 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 52 4 49277246071186621044200554937624170618379854264945716035825346109611795655117895107996011626274260172058249819848704 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f14 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 56 4 2827909239860985559247082111525430225650880614520999904160712099902596908196011129462795817421750409861220023589142528 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f15 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 60 4 40394284900127507670663640318885693767930344110611263335211792383720041329275582324559705072075729945101928492286607360 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f16 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 64 4 (-83767900877850021684763831111478916469730512801041423454733377916712242066329843852559657217047392603277075634653757440) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f17 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 68 4 4157796121720802505995642996704448203642998672460657780564975372320256950636625349690809453324901278756399614663852032 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f18 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 72 4 (-132207703978155951585058924304764400804204301062764378537522782961706423748884544300735316328358331034329630663380041728) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f19 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 76 4 (-250633995878467444817935938254626231000446799462218797443945793281435456701884808623947921534446063988621593761196015616) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f20 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 80 4 161138556583843110595974375183812527487900759719559515677702008121858806205280699639961417601485637432390118543777071104 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f21 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 84 4 (-96095679862485828661993561462706190887226494083138426077798991755291560553406326677469737058844617695210475247678521344) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f22 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 88 4 352792603612187910458957987176664005549697893850757864379166599168738449436956166039524767066769581692942570684134981632 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f23 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 92 4 (-139364589594087511845004894932343129711752909388160687237394349634566961554550026549993256587298642793823490945125974016) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f24 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 96 4 315214528360326077105139710178577671363148126666502751594731102939570516731233819178759240086836611906346686554145030144 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f25 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 100 4 234359199408238391970111336193888743793565638021765884789699809685224146938063623398192229732889115969712637817198215168 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f26 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 104 2 196135303214317700312864612443021589295631826917713178432937437542714177814139113848560032786914615569274876008540930048 = true } :=
  ⟨(), by decide +kernel⟩

theorem faceSliceA : rateSlice cache faceRate (st.val - 1) 0 106 623644314356827220434101420055507756129903369548051542407258819184703693470218517585733659123186428179648524885690417152 = true :=
  rateSlice.total (rateSlice.join (rateSlice.join (rateSlice.join (rateSlice.join f0.property (rateSlice.join f1.property f2.property)) (rateSlice.join f3.property (rateSlice.join f4.property f5.property))) (rateSlice.join (rateSlice.join f6.property (rateSlice.join f7.property f8.property)) (rateSlice.join (rateSlice.join f9.property f10.property) (rateSlice.join f11.property f12.property)))) (rateSlice.join (rateSlice.join (rateSlice.join f13.property (rateSlice.join f14.property f15.property)) (rateSlice.join (rateSlice.join f16.property f17.property) (rateSlice.join f18.property f19.property))) (rateSlice.join (rateSlice.join f20.property (rateSlice.join f21.property f22.property)) (rateSlice.join (rateSlice.join f23.property f24.property) (rateSlice.join f25.property f26.property))))) rfl (by decide)

end
end Outer186OrderTwo.Row13
