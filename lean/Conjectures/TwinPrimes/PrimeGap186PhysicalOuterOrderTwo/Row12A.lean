import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row12Bank
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.AngleTable
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.OuterRate

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.SourceCertificate.AngleSum
open Physical186.Coarse PackedNat

namespace Outer186OrderTwo.Row12
noncomputable section

def chFirst (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k = 1 then 38229 else if k = 2 then 28672 else 66901

def chActive (k : ℕ) : ℕ :=
  if k = 0 then 27373 else 28738

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp0 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224 27373 (revResize lanes lanes ((27373 : ℕ).log2 + 1) 27373 (pc3.val >>> (lanes * 0)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn0 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224 27373 (revResize lanes lanes ((27373 : ℕ).log2 + 1) 27373 (pc3.val >>> (lanes * 0)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp1 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224 28738 (revResize lanes lanes ((28738 : ℕ).log2 + 1) 28738 (pc2.val >>> (lanes * 38229)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn1 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224 28738 (revResize lanes lanes ((28738 : ℕ).log2 + 1) 28738 (pc2.val >>> (lanes * 38229)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp2 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224 28738 (revResize lanes lanes ((28738 : ℕ).log2 + 1) 28738 (pc1.val >>> (lanes * 28672)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn2 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224 28738 (revResize lanes lanes ((28738 : ℕ).log2 + 1) 28738 (pc1.val >>> (lanes * 28672)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp3 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224 28738 (revResize lanes lanes ((28738 : ℕ).log2 + 1) 28738 (pc0.val >>> (lanes * 66901)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn3 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224 28738 (revResize lanes lanes ((28738 : ℕ).log2 + 1) 28738 (pc0.val >>> (lanes * 66901)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def allM0 : {v : ℕ // v = (1 <<< (224 * 27373)) - 1} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def allM1 : {v : ℕ // v = (1 <<< (224 * 28738)) - 1} := by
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
      (fun y r => 10 ^ 10 * price (combined (pData.outerRadial (physicalSourceRadialMask 0 12 40)) 0) y r) := by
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
noncomputable def f0 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 0 4 41849028466169770168098451616161563763347243062553787984626308377052796623785010060715625378168919022362921064130936832 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f1 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 4 4 (-388949628557255479619715446059963629090558649705589198990729465482059099586190319356303151966615698255602487396401152) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f2 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 8 4 (-714716737884404315067636575019757012277737430310611093904262286345225892294792926725358794900020405122821194252288) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f3 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 12 4 (-18792386644113892154833853762164878879249708355099663782963004250585910062162490609133022725828828126749090822225920) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f4 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 16 4 52893437928195660541138298151828993218181902579465779995236710829608815267482453773533085275812377752747762801180672 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f5 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 20 4 (-57285402082775013680808067280411052907797710502487799563459331853910197428667849680628373071438172128237509826052096) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f6 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 24 4 30616491421619261808601833397041803860055150981379675206532930457444948020262091862392650064749852909291783573209088 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f7 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 28 4 54183294126242024358629604011255962338893547764562161910671034041253892624974488529216583010246693534227116133974016 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f8 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 32 4 5122322952729973167497950309578424077984494722963183747217168327717444199667703823544751216107740965173785211699200 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f9 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 36 4 (-94782874229360222717488420602051429157430920713056303083294903405869779361198904271531092197545690015477614140981248) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f10 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 40 4 34742291157338241693377014892709570526973731050411783954281795150516551175145230515747839353242872990239083909349376 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f11 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 44 4 (-30545597299114804978859787490811191461124418558148113304108258327207890941670635068362199219558417733455454270390272) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f12 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 48 4 28189151997741431910776548252234254037894848136754623623122026179819145396380809440724219248572413172557913580896256 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f13 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 52 4 183278346447817474039026881958152246314479847433832839743783087824212995981375117492144540041999647783353072278831104 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f14 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 56 4 9527892543026671987863455518041561862520130576169640216935939398477490176666251544093088784574710297244050684137963520 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f15 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 60 4 112138517761605683713434367075375260493525773774929278626994249767479924648882928506021336374113262693392530483047301120 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f16 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 64 4 (-190004434390080561948788332019513047640740754947362872002463271482498416978907284562693237065574652750402287542487482368) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f17 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 68 4 (-10518338037008356807201785609531663685744471643051891100077637657232680306678718055075135216337519428568374271050514432) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f18 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 72 4 (-224812474046043932005916251837501301486782229296074010145847038570613697233333443192422839875618348484082006892279234560) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f19 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 76 4 (-530275966553079606749403881213835446604342173747623342826997968160938879017929369388086852577823155257322950645528920064) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f20 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 80 4 451685802468890314695054126165205495085406529905771884889293504343954502789491866448402610970824940844083262308592123904 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f21 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 84 4 (-234511368297371623548734062226087367680332935410838533820298470862733392946499514896703944002803281861524274051356295168) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f22 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 88 4 708510998806883851806373163444791982752709892754865995331871142131401819170278921062080205880965309286546991927844143104 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f23 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 92 4 (-233860767415647599114893299558201194876970846266897083435290238500694583742561534460171695829491462943128275356454223872) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f24 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 96 4 422004932952025817434121559850893728459771124775175547885260838329452484041365472086575241550630130504915963359258476544 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f25 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 100 4 440982734783390434388726233238834366926461526133928783642365250864216684041284466585760852106997820907070451378328436736 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f26 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 104 2 459044838017500200422989099159166155294496936558896026634024489504035967266279325681311927651319177461445178219135238144 = true } :=
  ⟨(), by decide +kernel⟩

theorem faceSliceA : rateSlice cache faceRate (st.val - 1) 0 106 1221559351790742244691775118523002471979191770607847890238759483008564614221517480323331804600180695064476126205156786176 = true :=
  rateSlice.total (rateSlice.join (rateSlice.join (rateSlice.join (rateSlice.join f0.property (rateSlice.join f1.property f2.property)) (rateSlice.join f3.property (rateSlice.join f4.property f5.property))) (rateSlice.join (rateSlice.join f6.property (rateSlice.join f7.property f8.property)) (rateSlice.join (rateSlice.join f9.property f10.property) (rateSlice.join f11.property f12.property)))) (rateSlice.join (rateSlice.join (rateSlice.join f13.property (rateSlice.join f14.property f15.property)) (rateSlice.join (rateSlice.join f16.property f17.property) (rateSlice.join f18.property f19.property))) (rateSlice.join (rateSlice.join f20.property (rateSlice.join f21.property f22.property)) (rateSlice.join (rateSlice.join f23.property f24.property) (rateSlice.join f25.property f26.property))))) rfl (by decide)

end
end Outer186OrderTwo.Row12
