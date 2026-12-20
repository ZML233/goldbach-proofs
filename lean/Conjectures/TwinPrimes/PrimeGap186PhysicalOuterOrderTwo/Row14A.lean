import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row14Bank
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.AngleTable
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.OuterRate

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.SourceCertificate.AngleSum
open Physical186.Coarse PackedNat

namespace Outer186OrderTwo.Row14
noncomputable section

def chFirst (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k = 1 then 43690 else if k = 2 then 25941 else 69631

def chActive (k : ℕ) : ℕ :=
  if k = 0 then 24642 else 26008

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp0 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224Fine 24642 (revResize lanes lanes ((24642 : ℕ).log2 + 1) 24642 (pc3.val >>> (lanes * 0)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn0 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224Fine 24642 (revResize lanes lanes ((24642 : ℕ).log2 + 1) 24642 (pc3.val >>> (lanes * 0)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp1 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224Fine 26008 (revResize lanes lanes ((26008 : ℕ).log2 + 1) 26008 (pc2.val >>> (lanes * 43690)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn1 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224Fine 26008 (revResize lanes lanes ((26008 : ℕ).log2 + 1) 26008 (pc2.val >>> (lanes * 43690)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp2 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224Fine 26008 (revResize lanes lanes ((26008 : ℕ).log2 + 1) 26008 (pc1.val >>> (lanes * 25941)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn2 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224Fine 26008 (revResize lanes lanes ((26008 : ℕ).log2 + 1) 26008 (pc1.val >>> (lanes * 25941)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp3 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224Fine 26008 (revResize lanes lanes ((26008 : ℕ).log2 + 1) 26008 (pc0.val >>> (lanes * 69631)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn3 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224Fine 26008 (revResize lanes lanes ((26008 : ℕ).log2 + 1) 26008 (pc0.val >>> (lanes * 69631)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def allM0 : {v : ℕ // v = (1 <<< (224 * 24642)) - 1} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def allM1 : {v : ℕ // v = (1 <<< (224 * 26008)) - 1} := by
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
      (fun y r => 10 ^ 10 * price (combined (pData.outerRadial (physicalSourceRadialMask 0 14 40)) 0) y r) := by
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
noncomputable def f0 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 0 4 7875018490369004051530471219526663695016593318135689758946474538209544012229849012264062798241372852903390313432743936 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f1 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 4 4 (-23828381461496306036766115331472550965957154583163775469566027152881925395817140406835226709992891235768189323313152) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f2 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 8 4 (-8950559045689163019193925640924238063223949747823381397233528929015074601183517406199378578703706987977126157746176) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f3 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 12 4 14848352136986513475512279437279228089156549267608066656705674030604415860946532468796241280685740250886657460404224 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f4 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 16 4 2216389268764993792020268547835387183429627694259900597935438672260542357303188612326771266343352553183056259710976 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f5 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 20 4 (-7536094782535007422187314936128647219383332824892141448263856761215594103394276016068388179836627181525254371540992) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f6 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 24 4 6295517229343334869209296974026896887797348504126514378667597790589393486292246399298482473287088771937470387322880 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f7 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 28 4 3766405089027872853930409301028516755411389814826634520329933907507900171576355470626619173844273831415342153334784 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f8 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 32 4 620129680827971520891194239994760622216452312086411173627763507624793581346379457721455842748365845764786937135104 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f9 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 36 4 (-6743296494350309277540374219643154651822292108270006148476584904730517756464449584669279728930762085497204090339328) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f10 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 40 4 2419109408958773711208059269222075433647456716041389437244514395379195406869994987635852375517454833792398559019008 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f11 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 44 4 (-2421035397978101720712018414180579098199726110851281085720372557040125186613342089028525533591725000472553800597504) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f12 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 48 4 1973133398468123136520290458576106335078399939392563519104158610291662042881106356740501907095236853443878797180928 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f13 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 52 4 13715552627815228319009547808287876759065714651624387423322078346560139201870435304639341690924215124434531897049088 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f14 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 56 4 1011109266511293827627630492535479348373334339023003695905840416833212418040409397860676457996293328479627451224293376 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f15 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 60 4 11249188673602124502967412472569828705699092208800438241794416278948452588321340348117135333326713449147839370592518144 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f16 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 64 4 (-32604528482582783421600486658848866225989115780242270630849681416327642803159737289830539570181062916804061244069773312) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f17 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 68 4 6797039088167154490768057421496049857164206692715090707800002992640409192891478898486897729283208300360710917392957440 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f18 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 72 4 (-70731438117017080897935807293998544510245336206447178872793356533969872634972264716020120547605792388320464201681207296) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f19 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 76 4 (-107006978162571062194116827030926268109059241046663862420397418928045076439906485129202664236578942958382163737656164352) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f20 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 80 4 43127508101961838971710183602531136192065869669519846663273800535944370657718310633990691424878410442590426221844103168 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f21 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 84 4 (-35744036891021369972754316650960093399228813518157187281286475438143734065551245964760375964214866744316683488497500160) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f22 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 88 4 161320720849364677461013543162336588850820214576236743492938935885787338098608158241938747257710151336490591161084280832 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f23 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 92 4 (-71598035254472490453617871329161700838828922929496090623432730816140059388532182934566768195702157974509893979268448256) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f24 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 96 4 191243848316388815718334616192792924568620107329634332336258803328730000054988154409694707723447319885161047477408759808 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f25 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 100 4 112093093178613010553877409519875023131700852650315531257854704831338674011872146047296478539972965000081441653233025024 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f26 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 104 2 75994033470804306653613199044381545774142391675423954782473214986779003120285908498874519839672107747292403588814340096 = true } :=
  ⟨(), by decide +kernel⟩

theorem faceSliceA : rateSlice cache faceRate (st.val - 1) 0 106 293022917749775583215619115761643668718318449462323006390644207451540553627899452967698433057525109375747829298561548288 = true :=
  rateSlice.total (rateSlice.join (rateSlice.join (rateSlice.join (rateSlice.join f0.property (rateSlice.join f1.property f2.property)) (rateSlice.join f3.property (rateSlice.join f4.property f5.property))) (rateSlice.join (rateSlice.join f6.property (rateSlice.join f7.property f8.property)) (rateSlice.join (rateSlice.join f9.property f10.property) (rateSlice.join f11.property f12.property)))) (rateSlice.join (rateSlice.join (rateSlice.join f13.property (rateSlice.join f14.property f15.property)) (rateSlice.join (rateSlice.join f16.property f17.property) (rateSlice.join f18.property f19.property))) (rateSlice.join (rateSlice.join f20.property (rateSlice.join f21.property f22.property)) (rateSlice.join (rateSlice.join f23.property f24.property) (rateSlice.join f25.property f26.property))))) rfl (by decide)

end
end Outer186OrderTwo.Row14
