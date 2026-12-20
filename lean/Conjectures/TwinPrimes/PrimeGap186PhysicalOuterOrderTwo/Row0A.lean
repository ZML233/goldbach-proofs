import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row0Bank
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.AngleTable
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.OuterRate

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.SourceCertificate.AngleSum
open Physical186.Coarse PackedNat

namespace Outer186OrderTwo.Row0
noncomputable section

def chFirst (k : ℕ) : ℕ :=
  if k = 0 then 0 else 2331

def chActive (_ : ℕ) : ℕ := 93308

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp0 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224 93308 (dirFactor corr1.val 0 93308 true)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn0 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224 93308 (dirFactor corr1.val 0 93308 false)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp1 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224 93308 (dirFactor corr0.val 2331 93308 true)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn1 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224 93308 (dirFactor corr0.val 2331 93308 false)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def allM0 : {v : ℕ // v = (1 <<< (224 * 93308)) - 1} := by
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
      (fun y r => 10 ^ 10 * price (combined (erasedV (jetDensity fam (lowW 0 0 40))) 0) y r) := by
  have hb : fam.Bounded := by rw [eqFam]; exact low_bounded setup.hk setup.he
  refine Outer186OrderTwo.RateCore.fastJetRate224_sound Outer186OrderTwo.Face.faceTbl_eq
    Outer186OrderTwo.Angle.angTbl_eq hb (lowTable (setup.rad40 (by decide)))
    (low_supported 0 0 40 (setup.rad40 (by decide)) le_rfl) corrFun_eq ?_ ?_ ?_ ?_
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
noncomputable def rootSlice : { _u : Unit // rateSlice cache (Rate.ofPack m (group (lowRoot 0 0))) (st.val - 1) 106 53 xRoot.2 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f0 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 0 2 11894565391989927156833600909168197371632125205295634807342433740591137566530788283734466159756107701026816 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f1 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 2 2 63516530671911872726954881284457129859040844968063157727971550403050494459348875241571282425804172336037888 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f2 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 4 2 1730763689842841251465190093541545848187594313469853017971722770656519258312224440131295604113467458453504 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f3 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 6 2 (-71773223440579042972045711768231321754949776581558486555794587656167959135107274640773607144577718753951744) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f4 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 8 2 (-304666079310167049951181606288519712347427766448341908015495296770550733585859650875103456520218362400210944) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f5 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 10 2 127321608865930835709269085334384283472435841169171587729801308902068471160591921793705965346769680019226624 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f6 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 12 2 (-196134528667950210214424894412042690620543212639822409368163198328721903618013339720201811006241427727319040) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f7 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 14 2 (-508129222851053308685871489448876943570061305130266392109983908521224648012317809730494890463076334195179520) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f8 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 16 2 31654799893032686867795312478565933928748255331762669122319643477275009297780632465144248476736445342547968 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f9 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 18 2 494107447604454913420883153456929678275765465278116217165236928497775707585635813310190611984483572122648576 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f10 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 20 2 211297086651691619977027335094670227442915059643275283591913086123251099818870737683173220887089102672887808 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f11 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 22 2 907976008152491597970751023465764652682258672819518733592257086285387813536246880928158926905076098160132096 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f12 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 24 2 (-322674045010061189566821551787817857529755536480749041440508524181452373311565835196029709894603316316340224) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f13 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 26 2 (-235067800751393052999226252570709164710769630413586541433017468090374537919084155419278189096485837640564736) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f14 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 28 2 541345551174170667578815286140109284644943724638840719896815947808355486177280016927786712271527181423738880 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f15 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 30 2 (-496689061704804270419839309856112758472324817214178981951922796865176356447432114528679649083920765234970624) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f16 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 32 2 855325554619353730455279520805197376714818835392825798999309267414751936562361375255475221393668666279591936 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f17 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 34 2 (-151872170393260905729663790615811340178279352720785184123330363146329318301120992771482420424673263687303168) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f18 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 36 2 (-142474015413962936400737862961472250325167969510218773384483600770337578118765812117052580574110820337713152) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f19 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 38 2 (-1127957358563134206515904379611610266120224183437506403606702176659325063840036567656921541200835101377691648) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f20 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 40 2 857108035168123036651631053664469797423749238565862772037480144765164001586948089185526479677126519489036288 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f21 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 42 2 (-985396795218467131266814248251962079201892760029417366245057295507716370281643493128545360261336912843767808) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f22 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 44 2 (-452121113232030314760543869718427090787593869396363883567563960365987171975677055392255647202965609785589760) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f23 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 46 2 287613336918637512597299621266985395932736997277092406226157105586610598117398204316728025626604832441761792 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f24 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 48 2 318936467540166752278679691582214194516001922413117856044867749428193274506136143359773368453042967739891712 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f25 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 50 2 244114762045588041413141268406682225906367795039532365386794919468816892032501448207639485573889624878612480 = true } :=
  ⟨(), by decide +kernel⟩

theorem faceSliceA : rateSlice cache faceRate (st.val - 1) 0 52 (-41012896169477583427248943308453551599387807946850316455784282191415572880680949778079552087357032235008000) = true :=
  rateSlice.total (rateSlice.join (rateSlice.join (rateSlice.join (rateSlice.join f0.property (rateSlice.join f1.property f2.property)) (rateSlice.join f3.property (rateSlice.join f4.property f5.property))) (rateSlice.join (rateSlice.join f6.property (rateSlice.join f7.property f8.property)) (rateSlice.join (rateSlice.join f9.property f10.property) (rateSlice.join f11.property f12.property)))) (rateSlice.join (rateSlice.join (rateSlice.join f13.property (rateSlice.join f14.property f15.property)) (rateSlice.join f16.property (rateSlice.join f17.property f18.property))) (rateSlice.join (rateSlice.join f19.property (rateSlice.join f20.property f21.property)) (rateSlice.join (rateSlice.join f22.property f23.property) (rateSlice.join f24.property f25.property))))) rfl (by decide)

end
end Outer186OrderTwo.Row0
