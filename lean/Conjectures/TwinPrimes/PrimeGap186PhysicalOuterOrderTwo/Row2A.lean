import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row2Bank
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.AngleTable
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.OuterRate

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.SourceCertificate.AngleSum
open Physical186.Coarse PackedNat

namespace Outer186OrderTwo.Row2
noncomputable section

def chFirst (k : ℕ) : ℕ :=
  if k = 0 then 0 else 4703

def chActive (_ : ℕ) : ℕ := 90936

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp0 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224 90936 (dirFactor corr1.val 0 90936 true)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn0 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224 90936 (dirFactor corr1.val 0 90936 false)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp1 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224 90936 (dirFactor corr0.val 4703 90936 true)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn1 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224 90936 (dirFactor corr0.val 4703 90936 false)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def allM0 : {v : ℕ // v = (1 <<< (224 * 90936)) - 1} := by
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
      (fun y r => 10 ^ 10 * price (combined (erasedV (jetDensity fam (lowW 0 2 40))) 0) y r) := by
  have hb : fam.Bounded := by rw [eqFam]; exact low_bounded setup.hk setup.he
  refine Outer186OrderTwo.RateCore.fastJetRate224_sound Outer186OrderTwo.Face.faceTbl_eq
    Outer186OrderTwo.Angle.angTbl_eq hb (lowTable (setup.rad40 (by decide)))
    (low_supported 0 2 40 (setup.rad40 (by decide)) le_rfl) corrFun_eq ?_ ?_ ?_ ?_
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
noncomputable def rootSlice : { _u : Unit // rateSlice cache (Rate.ofPack m (group (lowRoot 0 2))) (st.val - 1) 106 53 xRoot.2 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f0 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 0 2 40041958885908009224553763792049874254571175762422727192345328837891031000481306565759917680216112517468511010816 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f1 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 2 2 128611051313550439746109807725029681704707886259308438207724054199182098790153676035166542542858998327264566837248 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f2 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 4 2 (-39642482128874753391371515329875663856182463030047534190538517442551605472093240845569465347743080165367294722048) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f3 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 6 2 (-189370815547891079917810101887739859557214796870787049826535701397067619556647208188711591710999527229914387316736) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f4 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 8 2 (-979432690035785173771214719354636980417452945026358577877231514129894775541914347789861205935025729788186067992576) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f5 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 10 2 559121433213714391304847436028565431432442197536524203404565486784496423391456019565635184256298155696773910233088 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f6 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 12 2 (-420395287520572429845944475842644794525853431597868620095692548508191804774353961951128288457322561388879519154176) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f7 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 14 2 (-1512354911320381683760420866097765059179934810302177168771985284300915386270812544375206222881704278734755269181440) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f8 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 16 2 (-234365678455141372362847475686768880812740050920617886786034353877509340496452407644462363209405115252941059522560) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f9 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 18 2 1378886232385733200326782843300896898234892046428416362703944865826066162731820474323838370194201342027667542638592 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f10 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 20 2 614208023362110695827402663785133936922523395568119323487911162300994179018535173569257727678241250112508920856576 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f11 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 22 2 2573057144922538795772395671020588423942336817966607084449583479374191972592275677413504558601508855346994417238016 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f12 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 24 2 (-719276735276775248036920453086593796950071904032776904966190687897200491397224097097890750932611865489238602547200) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f13 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 26 2 (-768777118803625439635140449382957815906126284840871229903413643159432488353765286122073166566169621615879078805504) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f14 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 28 2 1771828228123973630259554418514333143485654813817754338015359678075199049735336013862359810102927116553248648986624 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f15 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 30 2 (-1007933952688078458257833880840923825384194674149662393219953853944926862258404173063892833856138021131987965706240) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f16 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 32 2 2456965507123920812699320837117573643708800603041342520125483739942553161877103869179089542872485634659763699580928 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f17 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 34 2 (-649766699246616658683712559398404462329357972299072236805846469556584530039553848006394102163596238981776453664768) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f18 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 36 2 (-471267114719216129800386456231696821017463571420640154958854254750579569695487116313417557985238737620051391676416) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f19 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 38 2 (-3611499499997177486277475800873013534977859381967586336260980326067839822161938145027807009237444273158690917318656) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f20 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 40 2 2529301364609710788012220309098209542238936409751787761055474783421059962890369152581645235148953970109651540246528 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f21 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 42 2 (-2967915210756426328048310126418335574037052055843451657422254289438089137646245770624918330932808310972123627651072) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f22 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 44 2 (-1251731562023386444310715743998581809440432873722382966162018376217619632542765239716012948146592048945378006925312) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f23 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 46 2 887544811879211532437201213804167175676797677133241062247043346965727793796959819741592771012416098475885983694848 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f24 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 48 2 1002621427035413859281918767350454241491393831566927748564415065845396583142256791205642785575900223434045924573184 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f25 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 50 2 717705920744825503906114338228181346984278372479049766030336699669041956699124968901382511025661044470934239444992 = true } :=
  ⟨(), by decide +kernel⟩

theorem faceSliceA : rateSlice cache faceRate (st.val - 1) 0 52 (-163836654919337027301682554664755538314601988712799381763342129446602690541784443822470880671130608742961736843264) = true :=
  rateSlice.total (rateSlice.join (rateSlice.join (rateSlice.join (rateSlice.join f0.property (rateSlice.join f1.property f2.property)) (rateSlice.join f3.property (rateSlice.join f4.property f5.property))) (rateSlice.join (rateSlice.join f6.property (rateSlice.join f7.property f8.property)) (rateSlice.join (rateSlice.join f9.property f10.property) (rateSlice.join f11.property f12.property)))) (rateSlice.join (rateSlice.join (rateSlice.join f13.property (rateSlice.join f14.property f15.property)) (rateSlice.join f16.property (rateSlice.join f17.property f18.property))) (rateSlice.join (rateSlice.join f19.property (rateSlice.join f20.property f21.property)) (rateSlice.join (rateSlice.join f22.property f23.property) (rateSlice.join f24.property f25.property))))) rfl (by decide)

end
end Outer186OrderTwo.Row2
