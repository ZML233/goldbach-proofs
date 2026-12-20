import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row3Bank
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.AngleTable
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.OuterRate

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.SourceCertificate.AngleSum
open Physical186.Coarse PackedNat

namespace Outer186OrderTwo.Row3
noncomputable section

def chFirst (k : ℕ) : ℕ :=
  if k = 0 then 0 else 9753

def chActive (_ : ℕ) : ℕ := 85886

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp0 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224 85886 (dirFactor corr1.val 0 85886 true)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn0 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224 85886 (dirFactor corr1.val 0 85886 false)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp1 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224 85886 (dirFactor corr0.val 9753 85886 true)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn1 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224 85886 (dirFactor corr0.val 9753 85886 false)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def allM0 : {v : ℕ // v = (1 <<< (224 * 85886)) - 1} := by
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
      (fun y r => 10 ^ 10 * price (combined (erasedV (jetDensity fam (lowW 0 3 40))) 0) y r) := by
  have hb : fam.Bounded := by rw [eqFam]; exact low_bounded setup.hk setup.he
  refine Outer186OrderTwo.RateCore.fastJetRate224_sound Outer186OrderTwo.Face.faceTbl_eq
    Outer186OrderTwo.Angle.angTbl_eq hb (lowTable (setup.rad40 (by decide)))
    (low_supported 0 3 40 (setup.rad40 (by decide)) le_rfl) corrFun_eq ?_ ?_ ?_ ?_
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
noncomputable def rootSlice : { _u : Unit // rateSlice cache (Rate.ofPack m (group (lowRoot 0 3))) (st.val - 1) 106 53 xRoot.2 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f0 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 0 2 20102357429255960442213548220192745822770816117088776659753975255967670828714280362366519658374485700306181390598144 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f1 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 2 2 47185323277500570009463074975875418002357825079155529849344209270923911240479935420294117494338762965225247325814784 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f2 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 4 2 (-1543224279367638045212052696739691008827391439621142423575449311280589346308200236344739395171091339839255747756032) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f3 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 6 2 (-70075773468139393155477906220626243558132395700958487014122958880954564219507287523276163471356908994722924484100096) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f4 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 8 2 (-145164237624825311339803447831767842392012213345803562555149118536184207390764497128818690448157151031523115068817408) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f5 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 10 2 117104230738924563371186325909195378165272079124145561108350696807595118229265082762450128498230039543496276105494528 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f6 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 12 2 (-151913200596783667141826125369051715104061681403381307890171662105478258030567590249995280798048481761017551636135936) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f7 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 14 2 (-290931453840578710683860245559383530495928322661299601941164821799404450542997067810314825008334923541709312208404480) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f8 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 16 2 90650034051487153488584084920929044657548742508894087177564066776296970576360796403432109584822114800880793159729152 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f9 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 18 2 311000311379743450403228719523028368541008341042352530946891226155408420532082357826890712826751012951124866385313792 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f10 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 20 2 55096845534633826962478278609775181053953452874663055210355907653634130677979171670568144531554833524630835469221888 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f11 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 22 2 567916286330811825458497533435333697112493596731978193948368348682323141810801717880541993356072133431612835828334592 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f12 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 24 2 (-292677730864460741784180413326006748974689277285819755183050882909678449645683422355584392759934436434833969879449600) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f13 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 26 2 (-103997749453135785633809478134156777178742561723162373554255345058826554625448304979458748219907315838109688268849152) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f14 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 28 2 276679990150966501992458889145585356299445021672053787475556235191161776785793145964883402670610453372476992430014464 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f15 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 30 2 (-444390290473506492264346176098373368341628497448409518852400686396659813369335207503889839187980926595962725969428480) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f16 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 32 2 589786043659391810984078333908322948710135912628706140803478823093287220352874319700373255331206619846561142065332224 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f17 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 34 2 7972588752150899305999113276931835751841525949336383304016508931868402268349299655403501794955152210430509551976448 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f18 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 36 2 (-51371302732314346179625397148939074494433099553263435378058960903738337347437995457195671098984015084295523529654272) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f19 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 38 2 (-649590215518835814292196984156677613870521039973343509588041308271989005289544858051282108961376324261632766442995712) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f20 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 40 2 575608880632397499596582430998969116427306290193363177224542751342937305976652228742348215389868019055736289891450880 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f21 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 42 2 (-636009986381546884537410296258519339270057806259331030493797006837555672186746957813819923793918691260349896233844736) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f22 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 44 2 (-388439646445661445287135741934344456612682710661875765127236978476084608042034578064300707639334306540888926361485312) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f23 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 46 2 172108310889783139936082206347174218950966362259708452197148138461370837582073023740465737811995852149016310218489856 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f24 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 48 2 192383849059232827587155720671668705002357842781363299480774840346693808245316979550986741751176829583025818325483520 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f25 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 50 2 197544060610939719611288331305012462979229076986879768745544275672219232284142056725974846512815718099074341008310272 = true } :=
  ⟨(), by decide +kernel⟩

theorem faceSliceA : rateSlice cache faceRate (st.val - 1) 0 52 (-4965699181936481195587673486591923825030111506580745869335175846146562645491570767301663569732545451287216675356672) = true :=
  rateSlice.total (rateSlice.join (rateSlice.join (rateSlice.join (rateSlice.join f0.property (rateSlice.join f1.property f2.property)) (rateSlice.join f3.property (rateSlice.join f4.property f5.property))) (rateSlice.join (rateSlice.join f6.property (rateSlice.join f7.property f8.property)) (rateSlice.join (rateSlice.join f9.property f10.property) (rateSlice.join f11.property f12.property)))) (rateSlice.join (rateSlice.join (rateSlice.join f13.property (rateSlice.join f14.property f15.property)) (rateSlice.join f16.property (rateSlice.join f17.property f18.property))) (rateSlice.join (rateSlice.join f19.property (rateSlice.join f20.property f21.property)) (rateSlice.join (rateSlice.join f22.property f23.property) (rateSlice.join f24.property f25.property))))) rfl (by decide)

end
end Outer186OrderTwo.Row3
