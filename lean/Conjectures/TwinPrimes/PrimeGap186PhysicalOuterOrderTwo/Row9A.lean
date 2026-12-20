import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row9Bank
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.AngleTable
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.OuterRate

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.SourceCertificate.AngleSum
open Physical186.Coarse PackedNat

namespace Outer186OrderTwo.Row9
noncomputable section

def chFirst (k : ℕ) : ℕ :=
  if k = 0 then 0 else 24270

def chActive (_ : ℕ) : ℕ := 71369

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp0 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224 71369 (dirFactor corr1.val 0 71369 true)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn0 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224 71369 (dirFactor corr1.val 0 71369 false)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp1 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224 71369 (dirFactor corr0.val 24270 71369 true)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn1 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224 71369 (dirFactor corr0.val 24270 71369 false)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def allM0 : {v : ℕ // v = (1 <<< (224 * 71369)) - 1} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

noncomputable def dUpFun (k : ℕ) : ℕ :=
  if k = 0 then dUp0.val else dUp1.val

noncomputable def dDnFun (k : ℕ) : ℕ :=
  if k = 0 then dDn0.val else dDn1.val

noncomputable def allMFun (_ : ℕ) : ℕ := allM0.val

noncomputable def faceRate : Rate :=
  Outer186OrderTwo.RateCore.fastRate224 16 Outer186OrderTwo.Angle.angTbl m chFirst chActive dUpFun dDnFun allMFun
    (fun idx => strideSum (AngleSum.keys 0 (4 * idx)) * 2 ^ 176)


theorem faceRate_sound :
    faceRate.Sound m 164
      (fun y r => 10 ^ 10 * price (combined (erasedV (jetDensity fam (lowW 0 9 40))) 0) y r) := by
  have hb : fam.Bounded := by rw [eqFam]; exact low_bounded setup.hk setup.he
  refine Outer186OrderTwo.RateCore.fastJetRate224_sound Outer186OrderTwo.Face.faceTbl_eq
    Outer186OrderTwo.Angle.angTbl_eq hb (lowTable (setup.rad40 (by decide)))
    (low_supported 0 9 40 (setup.rad40 (by decide)) le_rfl) corrFun_eq ?_ ?_ ?_ ?_
  · intro k hk
    interval_cases k <;> decide +kernel
  · intro k hk
    interval_cases k
    · exact dUp0.property
    · exact dUp1.property
    · exact dUp1.property
    · exact dUp1.property
  · intro k hk
    interval_cases k
    · exact dDn0.property
    · exact dDn1.property
    · exact dDn1.property
    · exact dDn1.property
  · intro _ _
    exact allM0.property

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def rootSlice : { _u : Unit // rateSlice cache (Rate.ofPack m (group (lowRoot 0 9))) (st.val - 1) 106 53 xRoot.2 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f0 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 0 2 20470254221099474645876693916107259719372295720995352939571241861577612720398477728942612411583830671998224433403658240 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f1 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 2 2 4569717586269836717441357946326028339244177044184853693812756406529940335871662258817863824672723191147362704091512832 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f2 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 4 2 39793348661965601785348950420770738476934239975301122116569481044202340184033929506166178157520625344321779760441065472 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f3 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 6 2 (-32512471849342948528243749118504410033893649695830187601882715163089829985174815530396391635785672174897819267452895232) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f4 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 8 2 27701762954481704033563830555090549182297072923455265384700661230038773201827008419723633276301673975547331255633707008 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f5 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 10 2 (-76157193452797569363200331481643065559008179843487729502337563350614833971036234173713311099406574623836562845039853568) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f6 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 12 2 (-59514706495523973051560620951921112093557728635491156826444486003940195368627583792270579526695941915645920122459127808) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f7 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 14 2 (-41396412437957608228843807772565014325600138650705821483535115602782140531875441558854966636200296128500655761668440064) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f8 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 16 2 135570636601644369143445687024820743729071307957496860404348312593490172129154546806682636340736536251980341621599240192 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f9 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 18 2 64683516137547025352972256875269710150377107959685883474555299600200855677048642709905644585961388609213639021314441216 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f10 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 20 2 39617429013540498993837038765225544670372209093555523423359879766393504682396519425804887560578048464761792688973414400 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f11 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 22 2 136683136604316990524149650593305362801892751113997299345621866536044466738328150142829278650593100181740893769289433088 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f12 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 24 2 (-131513424718725964271255098920290501818673797400497793827276401207557601320379531131939227615160188130781712681508274176) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f13 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 26 2 331856130352619277111223147927387595075245935340536384033410241016046527277743315488073222120427353823798070289104896 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f14 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 28 2 (-16552648607692028798816518155190513086576476550962548951181081134587487027065306959922840039761143789482041861145100288) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f15 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 30 2 (-283077863520503882524901736705233071492293521208929645733648312273779126351862758442446976684463146241265747993571622912) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f16 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 32 2 133775345433585755922204576664069103554573871249646201444844679959821662752295213479216251293440181215961601572291477504 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f17 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 34 2 76106750054224292716686241317767058642369137525255336821637183308127973889529105511791749559880665779249119403446370304 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f18 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 36 2 706168601834196263327308810785104149293862624718483383426016593260614533208817182933532618551197193302067377355096064 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f19 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 38 2 15885159561810374218226132440040076842166634073102051024032897769240202614051585695352281769873891587697836124996108288 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f20 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 40 2 123212007705449551263095104894695072574783619672896138789081929830140851330363724037789401427547384615816905479954628608 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f21 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 42 2 (-89947004728874773797021051202768889147029904159812257267145452868545717338963420984010646153182661404730568557151125504) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f22 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 44 2 (-124307555331152372482897803660012657861787174964028388141928705036986590361506435275245747528034632778803205953118273536) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f23 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 46 2 6105709266109262250719376991472771554588860375342339677370110959325007772657411135525159484916429123397003678723342336 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f24 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 48 2 5543620112033314748662008833049426415930392964919452488891471200027538551515005238543113811454269376634625864335622144 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f25 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 50 2 48959588532619363812529551255762298187579738294871817044728245484650269488211029645379841022020403534024898220082069504 = true } :=
  ⟨(), by decide +kernel⟩

theorem faceSliceA : rateSlice cache faceRate (st.val - 1) 0 52 24736726036313110622456272484355001167501953395018988505205611742204310871677044392091452099062519282674986003105579008 = true :=
  rateSlice.total (rateSlice.join (rateSlice.join (rateSlice.join (rateSlice.join f0.property (rateSlice.join f1.property f2.property)) (rateSlice.join f3.property (rateSlice.join f4.property f5.property))) (rateSlice.join (rateSlice.join f6.property (rateSlice.join f7.property f8.property)) (rateSlice.join (rateSlice.join f9.property f10.property) (rateSlice.join f11.property f12.property)))) (rateSlice.join (rateSlice.join (rateSlice.join f13.property (rateSlice.join f14.property f15.property)) (rateSlice.join f16.property (rateSlice.join f17.property f18.property))) (rateSlice.join (rateSlice.join f19.property (rateSlice.join f20.property f21.property)) (rateSlice.join (rateSlice.join f22.property f23.property) (rateSlice.join f24.property f25.property))))) rfl (by decide)

end
end Outer186OrderTwo.Row9
