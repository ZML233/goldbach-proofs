import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row16Bank
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.FaceTable
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.OuterRate

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.SourceCertificate.AngleSum
open Physical186.Coarse PackedNat

namespace Outer186OrderTwo.Row16
noncomputable section

def chFirst (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k = 1 then 24576 else if k = 2 then 49152 else 73728

def chActive (_ : ℕ) : ℕ := 21911

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dfT0 : {v : ℕ // v = dirFactor corr3.val 0 21911 true} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dfF0 : {v : ℕ // v = dirFactor corr3.val 0 21911 false} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dfT1 : {v : ℕ // v = dirFactor corr2.val 24576 21911 true} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dfF1 : {v : ℕ // v = dirFactor corr2.val 24576 21911 false} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dfT2 : {v : ℕ // v = dirFactor corr1.val 49152 21911 true} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dfF2 : {v : ℕ // v = dirFactor corr1.val 49152 21911 false} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dfT3 : {v : ℕ // v = dirFactor corr0.val 73728 21911 true} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dfF3 : {v : ℕ // v = dirFactor corr0.val 73728 21911 false} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def repAdd0 : {v : ℕ // v = signRepeat lanes 21911 * (2 ^ 120 - 1)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def mask0 : {v : ℕ // v = signRepeat lanes 21911 * ((1 <<< lanes) - (1 <<< 120))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

noncomputable def dfTFun (k : ℕ) : ℕ :=
  if k = 0 then dfT0.val else if k = 1 then dfT1.val else if k = 2 then dfT2.val else dfT3.val

noncomputable def dfFFun (k : ℕ) : ℕ :=
  if k = 0 then dfF0.val else if k = 1 then dfF1.val else if k = 2 then dfF2.val else dfF3.val

noncomputable def repAddFun (_ : ℕ) : ℕ := repAdd0.val
noncomputable def maskFun (_ : ℕ) : ℕ := mask0.val

noncomputable def faceRate : Rate :=
  Outer186OrderTwo.RateCore.fastJetRate Outer186OrderTwo.Face.faceTbl m chFirst chActive dfTFun dfFFun repAddFun maskFun

theorem faceRate_sound :
    faceRate.Sound m 164
      (fun y r => 10 ^ 10 * price (combined (erasedV (jetDensity fam (physicalSourceRadialMask 0 16 40))) 0) y r) := by
  refine Outer186OrderTwo.RateCore.fastJetRate_sound Outer186OrderTwo.Face.faceTbl_eq
    (high_bounded 0 setup.he) (highTable setup.hq setup.nonlow)
    (mask_supported 0 16 40 le_rfl) corrFun_eq ?_ ?_ ?_ ?_ ?_
  · intro k hk
    interval_cases k <;> decide +kernel
  · intro k hk
    interval_cases k
    · exact dfT0.property
    · exact dfT1.property
    · exact dfT2.property
    · exact dfT3.property
  · intro k hk
    interval_cases k
    · exact dfF0.property
    · exact dfF1.property
    · exact dfF2.property
    · exact dfF3.property
  · intro _ _
    exact repAdd0.property
  · intro _ _
    exact mask0.property

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def rootSlice : { _u : Unit // rateSlice cache (Rate.ofPack m (group (binaryRoot 0))) (st.val - 1) 212 53 xRoot.2 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f0 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 0 8 7181153330249572990124378604499385371807269817307455150104510164825676442983066576040908737753716508605132209454929 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f1 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 8 8 24326518203292099639651115401816874713756498106321631526739078508582515085875453296170698646561344052162287990158602 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f2 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 16 8 (-22987741579351161874491032028061112471547392148817588914726246611238855395216742387618392210303026237911488805844255) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f3 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 24 8 (-19574387435406559697858727365155991210855273643192241267001846279437937664205585466340478002282645271523845404850499) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f4 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 32 8 (-260750543847728567000671574192235362965809542980104167936783262912399309191633671087903188855994406677904519037747907) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f5 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 40 8 (-327035538508051142995286762767974029896539225239568048173906582420071632745379435281354530225957023835514317454276192) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f6 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 48 8 (-60368845668164376489940707644593301443049824018525845297231223410916391658238660183751541629790745884898983325580334) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f7 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 56 8 323949852851962454955742987805618145981352306434478814472765510779336214530392553759292654104929828526325800383115197 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f8 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 64 8 705056134962646788464391557422540876749828131382704041691001917978221881306774271513898630048395059320841459697009663 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f9 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 72 8 497439630145498999328935025398692751867026317711134863588455489069816658911920902851319653410610356342873767967247661 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f10 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 80 8 254766413432035493367524134187478483115866907584115958549841971017869371261259310771977369447715604796357306385681781 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f11 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 88 8 (-120092968791208424782971220669788817271158266476123172173281340672603403616584838481108578251405682679859518254277044) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f12 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 96 8 (-314713114881983783644387277977081612458850946489239137552967613220800629775825587914106724426027636032314739544665221) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f13 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 104 8 (-557428279885488659387714882546178546232638100661202456201747434639049186270753697691334666867993973428300217578802656) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f14 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 112 8 (-730660118560303066015741497331031555249432079949236315969120893806879175237143187046840039417207462502398614235668868) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f15 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 120 8 425199657425688190740910674695484955019504634719445162689340288038304977728164075931108123585174961578705659504192842 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f16 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 128 8 (-251206949188592031192742472944643113423883651339000705185476363561395817922755924665473223000992736728767385320114580) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f17 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 136 8 (-46161526303334780440439998531925639613387927453063373736456296430640652738240354053668903920704278339721823745698269) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f18 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 144 8 69046222440086922122547075603745326273485626094987948261661911678198399031909394625822960411036679653103183362579549 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f19 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 152 8 177012096057453169111724141949970877432369488550762075923854179458414970621639351461843289052328069223404706845417201 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f20 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 160 8 (-66015960078767170643348357845469955828932731056144293140308479348494617174934437618583343960192561020466471545148659) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f21 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 168 8 229727675001155543009564862708737842695632004621979246633872549816748299751555702138063395198468951633686882170574739 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f22 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 176 8 150664449072945606008193340756597161827183662969379541239340222052933118249649157449447058646400135681610353721127855 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f23 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 184 8 22694349112837339829718631425002945808646250792592249271028639311805609311445868848518598830968612854636396061618203 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f24 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 192 8 (-314924254085988619511547865666924613306742119841797510596745825761143691276344124543765176569562612118886756459989950) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f25 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 200 8 152794327316190990395832240550133379494059598498581846271728478848558873638529063491222698971245991646679071591943911 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f26 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 208 4 60833020106024669818165261109258536633235611265974920098554823634776034620247727701819437841992554765824526621732074 = true } :=
  ⟨(), by decide +kernel⟩

theorem faceSlice : rateSlice cache faceRate (st.val - 1) 0 212 xFace.2 = true :=
  rateSlice.total (rateSlice.join (rateSlice.join (rateSlice.join (rateSlice.join f0.property (rateSlice.join f1.property f2.property)) (rateSlice.join f3.property (rateSlice.join f4.property f5.property))) (rateSlice.join (rateSlice.join f6.property (rateSlice.join f7.property f8.property)) (rateSlice.join (rateSlice.join f9.property f10.property) (rateSlice.join f11.property f12.property)))) (rateSlice.join (rateSlice.join (rateSlice.join f13.property (rateSlice.join f14.property f15.property)) (rateSlice.join (rateSlice.join f16.property f17.property) (rateSlice.join f18.property f19.property))) (rateSlice.join (rateSlice.join f20.property (rateSlice.join f21.property f22.property)) (rateSlice.join (rateSlice.join f23.property f24.property) (rateSlice.join f25.property f26.property))))) rfl (by decide)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootCost : checkJetQuote (highFamily 0) (group (binaryRoot 0)) xRoot = true :=
  rateSlice.jetAt rootSlice.property (rhs_of_outs (by decide) (by decide)) le_rfl shape_eq rfl bank_eq (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem faceCert :
    Symbols.Certified ((highFamily 0).views N) (rankMaskEnd 0)
      (fun y r => 10 ^ 10 * price (combined (erasedV (jetDensity (highFamily 0) (physicalSourceRadialMask 0 16 40))) 0) y r)
      164 xFace :=
  rateSlice.jet faceSlice (lhs_of_outs (by decide)) le_rfl shape_eq bank_eq (by decide +kernel)
    (high_bounded 0 setup.he) setup.hn faceRate_sound

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem result :
    (outerAmounts 0 16).1 / Imin ≤ (631278927 : ℝ) / 10 ^ 18 ∧
    (outerAmounts 0 16).2 / Imin ≤ (133008010 : ℝ) / 10 ^ 18 := by
  refine ⟨?_, ?_⟩
  · refine high_root_coarse (xs := [xRoot]) (limit := 631278927) setup (by decide +kernel) fitsRoot ?_ (by decide +kernel)
    exact List.forall_mem_singleton.mpr rootCost
  · exact rate_high_outer setup fitsFace faceCert (by decide +kernel)

end
end Outer186OrderTwo.Row16
