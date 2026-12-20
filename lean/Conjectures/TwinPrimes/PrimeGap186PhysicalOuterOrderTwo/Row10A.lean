import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row10Bank
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.AngleTable
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.OuterRate

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.SourceCertificate.AngleSum
open Physical186.Coarse PackedNat

namespace Outer186OrderTwo.Row10
noncomputable section

def chFirst (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k = 1 then 32768 else if k = 2 then 31402 else 64170

def chActive (k : ℕ) : ℕ :=
  if k = 0 then 30103 else 31469

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp0 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224 30103 (revResize lanes lanes ((30103 : ℕ).log2 + 1) 30103 (pc3.val >>> (lanes * 0)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn0 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224 30103 (revResize lanes lanes ((30103 : ℕ).log2 + 1) 30103 (pc3.val >>> (lanes * 0)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp1 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224 31469 (revResize lanes lanes ((31469 : ℕ).log2 + 1) 31469 (pc2.val >>> (lanes * 32768)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn1 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224 31469 (revResize lanes lanes ((31469 : ℕ).log2 + 1) 31469 (pc2.val >>> (lanes * 32768)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp2 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224 31469 (revResize lanes lanes ((31469 : ℕ).log2 + 1) 31469 (pc1.val >>> (lanes * 31402)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn2 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224 31469 (revResize lanes lanes ((31469 : ℕ).log2 + 1) 31469 (pc1.val >>> (lanes * 31402)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp3 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224 31469 (revResize lanes lanes ((31469 : ℕ).log2 + 1) 31469 (pc0.val >>> (lanes * 64170)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn3 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224 31469 (revResize lanes lanes ((31469 : ℕ).log2 + 1) 31469 (pc0.val >>> (lanes * 64170)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def allM0 : {v : ℕ // v = (1 <<< (224 * 30103)) - 1} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def allM1 : {v : ℕ // v = (1 <<< (224 * 31469)) - 1} := by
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
      (fun y r => 10 ^ 10 * price (combined (pData.outerRadial (physicalSourceRadialMask 0 10 40)) 0) y r) := by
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
noncomputable def f0 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 0 4 173423528813920427165001752116135535435033572382797260759680002378053535553957209530801650377789593262256206028969345024 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f1 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 4 4 (-3652654663108230156685079066931549020960637399700595236129218879753833146508008226858725232542426968937081952792477696) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f2 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 8 4 645660633698336793850140348651930244082884902445068387740218900635800889911768506290647428258669103380594115947266048 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f3 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 12 4 (-1214964096383454484564777357649850646830464410401557562353564651298960073213553356395020950053484918653742102796566528) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f4 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 16 4 590875781753474800173506731014936207584942366198769760763220950449786779381029352688757223660107913577541381300158464 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f5 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 20 4 (-277633165815180289584832972600833383556690768013168209321672957749977652097068633911284167510223940047506398538366976) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f6 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 24 4 (-37024091908956636722759112842455228776538739763140704738801144555535071439884935405282843968699288294056926916902912) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f7 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 28 4 543421487548664382530073673062331168551927352537116366544544106372144982370903397219133801757534628674006927468920832 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f8 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 32 4 25476748768778144630031587848797047794902238611786549857268802249035756308306852829283554542316775365243889009033216 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f9 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 36 4 (-940141212704265750321839808750809360253085224300308924431423295253131610009981326020175757502318918610768941243432960) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f10 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 40 4 353212234222856354030398692939699029445660597523718285479079977926228440131808770129717818836663367750050690910650368 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f11 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 44 4 (-276072653782587802679724037027598754255529903451312088749345871728506367103861596674707857887212165826383149076054016) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f12 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 48 4 283767523483819807147480629690847049737583594151564214059336819200091546444633838140176866749720433376121980784214016 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f13 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 52 4 1268538151841543790847432071292931951578623811743935610543306913498682993331581632383449859232699173477981654985211904 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f14 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 56 4 81203047175750676145397529968793338984434623742303305173837657831702198882811139849584376934233754044722334512835461120 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f15 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 60 4 487710549265090591697152735299076746244417472911275426523199839097316705996569939877314935346559370638034521303000547328 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f16 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 64 4 (-617508527917481969596831601200916538847195421943457935463491335158470029891910767857041516760514010818332742418329239552) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f17 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 68 4 (-109992259832472048769084205401931606210685878923088547460854003313146898971362638151658302305510750871727867474615468032) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f18 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 72 4 (-487377322171425888973771883248069970417208079422396413438306115490155380782458544823254350791336068701737441125239619584) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f19 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 76 4 (-1535811928528890620509739635496400411891911892546198004699659140764248566793949238678229381607769307991918640947385073664) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f20 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 80 4 1775498215175517228444560794902097826274723909522593631414897493820812422587500544039852331191146611086224191330405318656 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f21 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 84 4 (-883325602772643812108758903770634160376385338459645583045506834738076898526791091383839228233268613126752525252162486272) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f22 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 88 4 2008833040964135616907746610696737277504251276560909533081002550461915544731252276503560410252956606767561107740490203136 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f23 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 92 4 (-336279838108609700518668755192082160358037904059661662927840977375104269386395499583959044186588063478174627891184140288) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f24 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 96 4 203171437992930345494084957773896098650776822667917738978123309138497698634774477564578244626494813449315575704550637568 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f25 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 100 4 1032062704289554038902483650123777952066706824563216288055841175986382854775345492151271578302665298566374900940788465664 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f26 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 104 2 1724382060395631952472545006486603026176717657367382038882760482867529912879608045007050643284373931087225267159677534208 = true } :=
  ⟨(), by decide +kernel⟩

theorem faceSliceA : rateSlice cache faceRate (st.val - 1) 0 106 3513301567418621635704768104435781329539781222781528952282947054413000657156459018320448316174806509108302260780843139072 = true :=
  rateSlice.total (rateSlice.join (rateSlice.join (rateSlice.join (rateSlice.join f0.property (rateSlice.join f1.property f2.property)) (rateSlice.join f3.property (rateSlice.join f4.property f5.property))) (rateSlice.join (rateSlice.join f6.property (rateSlice.join f7.property f8.property)) (rateSlice.join (rateSlice.join f9.property f10.property) (rateSlice.join f11.property f12.property)))) (rateSlice.join (rateSlice.join (rateSlice.join f13.property (rateSlice.join f14.property f15.property)) (rateSlice.join (rateSlice.join f16.property f17.property) (rateSlice.join f18.property f19.property))) (rateSlice.join (rateSlice.join f20.property (rateSlice.join f21.property f22.property)) (rateSlice.join (rateSlice.join f23.property f24.property) (rateSlice.join f25.property f26.property))))) rfl (by decide)

end
end Outer186OrderTwo.Row10
