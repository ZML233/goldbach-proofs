import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row8Bank
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.AngleTable
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.OuterRate

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.SourceCertificate.AngleSum
open Physical186.Coarse PackedNat

namespace Outer186OrderTwo.Row8
noncomputable section

def chFirst (k : ℕ) : ℕ :=
  if k = 0 then 0 else 22247

def chActive (_ : ℕ) : ℕ := 73392

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp0 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224 73392 (dirFactor corr1.val 0 73392 true)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn0 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224 73392 (dirFactor corr1.val 0 73392 false)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dUp1 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirUp224 73392 (dirFactor corr0.val 22247 73392 true)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def dDn1 : {v : ℕ // v = Outer186OrderTwo.RateCore.quantDirDn224 73392 (dirFactor corr0.val 22247 73392 false)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def allM0 : {v : ℕ // v = (1 <<< (224 * 73392)) - 1} := by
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
      (fun y r => 10 ^ 10 * price (combined (erasedV (jetDensity fam (lowW 0 8 40))) 0) y r) := by
  have hb : fam.Bounded := by rw [eqFam]; exact low_bounded setup.hk setup.he
  refine Outer186OrderTwo.RateCore.fastJetRate224_sound Outer186OrderTwo.Face.faceTbl_eq
    Outer186OrderTwo.Angle.angTbl_eq hb (lowTable (setup.rad40 (by decide)))
    (low_supported 0 8 40 (setup.rad40 (by decide)) le_rfl) corrFun_eq ?_ ?_ ?_ ?_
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
noncomputable def rootSlice : { _u : Unit // rateSlice cache (Rate.ofPack m (group (lowRoot 0 8))) (st.val - 1) 106 53 xRoot.2 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f0 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 0 2 116531128558200176775857170852481701150612724001037264758258518743620560698982966183155626717882135457472358273289027584 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f1 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 2 2 27653251234267984170834627497377808345013817211043724161211626404232128850961750497910049820783981574639897727490588672 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f2 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 4 2 214906020378198546067169640556798232921831045003760145634604820458050014240590477579808405744892061373207876144717627392 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f3 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 6 2 (-146117523501330693825842986156157136391357968002069157840568338935201899521731188127622415155100464623394553678933262336) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f4 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 8 2 146842383522395101602770961370830873933310284493743208362904736963321995075807107192350702667041056793148664894298521600 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f5 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 10 2 (-516874759074106603141216318756098823950557177110466836421486040077011060425008787637719059787406627203104510146605219840) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f6 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 12 2 (-322203869046906615463119256148093466818493068730712094825833623280239013489343455712138175900920827869858552909953761280) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f7 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 14 2 (-231718258469844005141136319502404021699839651188522048810938561505277259306892563940202710286636624220615692516151263232) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f8 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 16 2 791614654236684638075635027349281005824035699633985935063200975483360184360985751345344526306278878491537959302958415872 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f9 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 18 2 360563064770857246716809548453213188979939855326861492537424077591934124550482779079776797262387263004801807106093088768 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f10 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 20 2 286578724328436226177994965615416724443890080164849284175353850986649597047549608235123202721596934878409228147289489408 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f11 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 22 2 768650207688154043039391885753495534406663631310409481015865412220949937476478313442765572431950631368483972310590554112 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f12 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 24 2 (-737854647948451629642367686247520963450022216596478612663572238954395273430833203813153727833919467674328935716330930176) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f13 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 26 2 (-3762663836534193238694960692200013490877043354650776208981456085223217360064327967527623160609153390112429565854875648) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f14 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 28 2 (-86206643137905126723288306885634709184902128904689039144364743572351704646453193992740985769470694643779462923991121920) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f15 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 30 2 (-1584170428792460039756286724786302035700460900489193289338142144240772074096134979794182964872424678427073663904432259072) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f16 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 32 2 737017917411325433452849030592664272984765038435223597068169352478631636032443952994140658096105315903160005145812533248 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f17 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 34 2 400047104773743226116408133067798241314223366537588554802605219365348177208363424719688405468881454487106742570146856960 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f18 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 36 2 2421257391123193391976468156685959931522215532647368946564300933516978963538009215629025931026517582334375721802137600 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f19 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 38 2 57017795276606451259686949108611582458428313431696516955487498163009875045337353154770761716621533214724910785948024832 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f20 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 40 2 694941157488070328440750951760527829085197350913239334652595425017569363439604942610278752256539756117629169403040890880 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f21 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 42 2 (-528347742055344606224051401493440430220908944106555537973255681127606204097775710714100579637364204985314976334000160768) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f22 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 44 2 (-674266295056434368536856824234796161056951266444820020544589341024402727415753243170125458685473481362890171272136753152) = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f23 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 46 2 62281956675682949993323527989181659169518136635200335515486924684112154345165402913058833817018925125849424056813617152 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f24 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 48 2 45452065926343098249448636022299508977286940753929317780228306081637110448130306041297309981776948841554013622737305600 = true } :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
noncomputable def f25 : { _u : Unit // rateSlice cache faceRate (st.val - 1) 50 2 256407623777801216177958982633002456672785860364413940067997211818928916502336242779875039698988113460289709357932740608 = true } :=
  ⟨(), by decide +kernel⟩

theorem faceSliceA : rateSlice cache faceRate (st.val - 1) 0 52 137403482518571978016005721877018818634653994821472087726226088592392320496767733115459969550445283273877165602571812864 = true :=
  rateSlice.total (rateSlice.join (rateSlice.join (rateSlice.join (rateSlice.join f0.property (rateSlice.join f1.property f2.property)) (rateSlice.join f3.property (rateSlice.join f4.property f5.property))) (rateSlice.join (rateSlice.join f6.property (rateSlice.join f7.property f8.property)) (rateSlice.join (rateSlice.join f9.property f10.property) (rateSlice.join f11.property f12.property)))) (rateSlice.join (rateSlice.join (rateSlice.join f13.property (rateSlice.join f14.property f15.property)) (rateSlice.join f16.property (rateSlice.join f17.property f18.property))) (rateSlice.join (rateSlice.join f19.property (rateSlice.join f20.property f21.property)) (rateSlice.join (rateSlice.join f22.property f23.property) (rateSlice.join f24.property f25.property))))) rfl (by decide)

end
end Outer186OrderTwo.Row8
