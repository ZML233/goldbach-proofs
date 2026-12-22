import Mathlib
import Conjectures.TriangleLogSaving.By13
import Conjectures.TriangleLogSaving.Jx15

/- We reuse our three-partition rank and rectangle certificates from By13
and the clipped compactness argument of Jx15. For a zero-sum invisible
direction each complete active partition splits the mass over two cells.
Only one complete small partition can do so. The four colour sums are
explicit linear combinations of the small cell sums. Three possible
configurations remain, namely one active partition, two with vanishing
colour sums, and two with a colour split. In the last case the measured
half of the damaged partition has to meet both cells of the complete
split in two distinct points. This reduces the required minors to local
incidences. The checks below use the supplied tape and integer identities.
-/
noncomputable section
open Finset PhaseRows
namespace StableDesign

/- The four colour indicators expressed in the row space of the first
three partitions, in units of 1/5849122. Each signed numerator uses
30 bits in offset binary. We certify the identities pointwise. -/
def coeffs : ℕ → ℕ
  | 0 => 118711565371379778326485160407605641085462088487447246147136658486316534240114365623818514942699727401622595988132750699567182169057025467438393242220725930101781411061070357683874206140297064960769175104073460585468444057251821070143709664034094328968522993575854381567323035844448894643525736524959723751043041241297711955795841508282818431278692590496133372799481489760022083968724254611734663946425126005690850970438978995362652201457427558922752086225492530547473106776707518290799520773275808500220666843173852656458280455507029384517308224572735673387036538603053263123515283756264770022247762987323364108290844156187579932905116009391654214484926442169916566217768302462208720774966510299552654499128875123578501719692524335816603921588703074706647178649354850577066699458949547506358854025629076410281760866926440960429924102692490204991357202820813548116201251165129930694835435696939155242605102277441595917384995021051152873615100693912513636405173536801006096314657893620156487688852861932632726209484940744280295666249432972987494595643350093073670413223427638976137599183284765427200947933907645322525663222622030128690086531915857915108013769433141558059881865625366285717186078742282935173240483628342192507235039596979694624336862407976154108415070097763617833090229497895671445143413036571840708845564909003310276295194542625227234904935860419794186331914252874291502056124476643786240152793810387153117568978660769490446001436764369273766147874115654258489302081058642866916069011289940414529696192393120486668484756289519570787549002679775490
  | 1 => 108125615253695961380845616780206383343023219164253650898898262158115187584772671163352126988413918714907151191961007193292399166835640836251794447996904061593765221039250372223802506539029803258628183637652989285362825495404808032063104085206175419358478190075959835787087594300388182665918979762665134242487708597936329886811346685255036554352875510705547553050327352107427195435749534683641863504205596675935686958479597456290413025370112064697450560692691410333566972908486599364389048815569785035669705054888635245076981404684324025438144139018696161357295142900140547796919193636059080365456660038431012758396760678292777682392287816349875051741345028980988271964065968586966299825656094188103721236763166759316936389839405011905622448683957285946906554131643696731108114343460440943074411050919398958596873234957942880050351148674798041905109064745398222637621061576603202834324638905476062863759883751154280295997274089864683105653889962396789395251222149064726307223083562562816821698754232907281638392929748009840361582273717725180196598531123360179462514690295191103483734302087940843447063902587877915785283995593335837346999214901376769728479026706716265839432958029324081406440921660322247909102259895778214226268469625802557687238141872107532129990652235216289882058873900215567399504895664175619445718175491530779775255861450540114576442892621907775018534640631204605179377008648147528818507878532455571633637436866781379093627645781666108910998482657479043434577592301304712959938833020082457734293020975799775596317700652109767983713090998735296
  | 2 => 88430891813111670399106331948511416579034346212621185913054562762255987176064829539923706639393566253003720238197950447609762502409872890655607343746329892437144064567659550627827256613345811463964747626227441374328381895188207504529815991428934919909596064934490482536303317774737283331472084984169806114872023518674656446650646133843946544976013264564613323479520713886339805453400311708125507110573094933068696407903881658029704773964824376574444478176425963849213384634164114462474621258836840267868782149419479008710869475014020882138657232392450260990491712212304558794497548136162324273383533487489429109629944790283606234151888823126440392120326595784555593346051565974792404128931949357000153391305174814998186640952154227134501153102591362750712066522490179742681475732807619083645295037657749838750560589357365067671268014969636000802088452044262619922761512768767779417966669646011267328013004704610349154925333786752353719335372694168463448778548636890237703522195223166512030268425078057424958949097115620414643685980728756917816756504952229591311021353554896878501739248064678633205788958091382931293824339362116686955679078843299722422914118152488840751309519205996251588807350071951255357596184749534991202337755158030391239525888140267787858115314771960115434286356748112808660807946455991385992565130211089142399180307153496747738678770021992984459468680351934111187489461575797196915168379496081905320953070723712847027732569534246474927549914852506475904456795721815346992330404173852617436695870349682473555070087746023160021933218034972363
  | _ => 129249338544082500967058057836193266462009052713390332622652811103615490073423018267983908624360372761996922841528047030038966542478404534398317622943145465849804453850125531776939702671266385607169101634906053775435557165859652386571006603317932110497634788858996536894325120124656859914911732307279432411602113501705084142157249415678614781236575310729364669193800610962572145041954882991070650992259545621516662284368865490067946244761349525595834744172176659109543507179606914827811422225048088901467227195590178705488349871021484713668514084110430602367819408298089078102739103492963048053184450530951258004172677127819207403483894547488468945670705674261308822235717978493891626785246620613927702379178746012813713158435898682675081476491363437853434791977111619456974427488068755406856616014570459932389664244400947489890689036184027773415822503946066614619480269757860020992596340874406195341414766621553931558635709353957571036532214416442408956341968620855569410657223187126068862462072710870516902743165723695138390734496559287068962095798571505508359257044092240768558209956957945130226699525405321953997404013031546385651741171283264363462840759545350807914431260096937898889961029433933988483855968752870817412004897865164648587614306196270070394425325457148683459926952197231242345018987732806951547551503887881987070711260497003950515981579134235238757069061296268556265753857664655972489656780924885231094060486766050503412764093474434173102167241080866397520783476632803706713237025809874756984210384230962399345381176950817111655683363554461299

def W (u i : ℕ) : ℤ := (((coeffs u >>> (30*i)) % 1073741824 : ℕ) : ℤ) - 536870912

def lo (p : ℕ) : ℕ := if p = 0 then 0 else if p = 1 then 57 else 115
def hi (p : ℕ) : ℕ := if p = 0 then 57 else if p = 1 then 115 else 173
def labels (p : ℕ) := List.range' (lo p) (hi p - lo p)
def gap (u i j : ℕ) := W u i - W u j
def numer (i j : ℕ) := gap 0 i j + 3 * gap 2 i j
def denom (i j : ℕ) := gap 1 i j
def code (a b : ℤ) : ℤ := (a*b*4503599627370496)/(b*b)
def key (r : ℕ × ℕ) := code (numer r.1 r.2) (denom r.1 r.2)
def pairsFor (p : ℕ) := (labels p).flatMap fun j =>
  (List.range' (lo p) (j-lo p)).map fun i => (i,j)

abbrev I := Fin 171
abbrev P := Fin 3
def D : Finset ℕ := range 171
def tape : ℕ := 28909130065363589940378769380178242605963801500926375613279547741418311631938536238484260256027709690487399551283567147631629599043244397044646018938410129130422655221269790849745482387284177593992302011068400732346266456358572011624251469484379390577978019585792297794639172766306851433070970475199572450327100560581036369836931443663009823367666850489308542227658522616775960384338823771191503617273436925122836687897686165554685600295902662276055705833424102417353514153707000572002419421512369303731723071612667607976469312121512504160129159566222391732301699881804105496446245435927708787532072497141480383066235272006951654883818677244287573591876463442064544908689820725566321042813635790525023862872384984365209477469437552654082761542477326312394415300299280180614928859466523451196042438867661999573601358591046384559313589118685010791612177482690644788289325223573316624396764286956961629049078217186946810653386496001580964013947879229216984358693247100468101063043582858396585539198682652298622385859279541183047032969598932969369527645500652730495078761210960920143389025359258407414598973709643983404715123951543338266742966989763628411500861998516474815607682134607238429772363992932177672668267064324983964187801249230449871069150028
def palette : ℕ := 7922698951187365427906264538397875280285811307519989030984959713236994608607843884172669261073012799720
def cell (i : ℕ) := D.filter fun x =>
  ∃ j ∈ range 3, (tape / 2^(24*i + 8*j)) % 256 = x+1
def group (j : ℕ) := D.filter fun x => (palette / 2^(2*x)) % 4 = j
def H := (range 173).image cell ∪ (range 4).image group
def col (x : I) := (palette / 2^(2*x.val)) % 4
def recd (x : I) := table.get ⟨x.val,by rw [show table.length = 171 by decide +kernel];exact x.isLt⟩
def A (p : P) (x : I) := if p = 0 then (recd x).a else if p = 1 then (recd x).b else (recd x).c
def zone (p : P) (i : ℕ) := lo p ≤ i ∧ i < hi p

lemma inTable (x : I) : recd x ∈ table := List.get_mem _ _
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma uniqueQ : Function.Injective (fun x => (recd x).q) := by
  unfold Function.Injective
  decide +kernel
lemma validZone (p : P) (x : I) : zone p (A p x) := by
  have h := List.all_eq_true.mp validCells _ (inTable x)
  simp only [locOK,Bool.and_eq_true, decide_eq_true_eq] at h
  fin_cases p <;> simp [zone,A,lo,hi] <;> omega

lemma goodPairs (p q : P) (ne : p ≠ q) : clean (A p) (A q) := by
  have ab := rect_clean validAB recd inTable uniqueQ
  have bc := rect_clean validBC recd inTable uniqueQ
  have ca := rect_clean validCA recd inTable uniqueQ
  fin_cases p <;> fin_cases q <;>
    first | exact (ne rfl).elim | exact ab | exact bc | exact ca |
      exact ab.rev | exact bc.rev | exact ca.rev

lemma rank {d : I → ℝ} (h : ∀ p j, fiber (A p) d j = 0) : d = 0 :=
  full_rank validRank recd inTable uniqueQ d (h 0) (h 1) (h 2)

lemma listZone {p : P} {i : ℕ} : i ∈ labels p ↔ zone p i := by
  simp only [labels,List.mem_range',zone,one_mul]
  constructor
  · rintro ⟨k,h,rfl⟩; omega
  · intro h;exact ⟨i-lo p, by omega,by omega⟩

lemma small {p : P} {i : ℕ} (h : zone p i) : i < 173 := by
  unfold zone hi at h
  split_ifs at h <;> omega

lemma inPairs {p : P} {i j : ℕ} (hi' : zone p i) (hj' : zone p j) (lt : i < j) :
    (i,j) ∈ pairsFor p := by
  refine List.mem_flatMap.mpr ⟨j,listZone.mpr hj',List.mem_map.mpr ⟨i,?_,rfl⟩⟩
  simp only [List.mem_range',one_mul]
  unfold zone at hi'
  exact ⟨i-lo p, by omega,by omega⟩

lemma apart {p q : P} {i : ℕ} (hi' : zone p i) (hj' : zone q i) : p = q := by
  fin_cases p <;> fin_cases q <;> simp [zone,lo,hi] at * <;> omega

lemma indexed (i : ℕ) (h : i < 173) : ∃ p, zone p i := by
  by_cases hi' : i < 57
  · exact ⟨0, by simp [zone,lo,hi,hi']⟩
  by_cases hj' : i < 115
  · exact ⟨1, by simp [zone,lo,hi,hj'];omega⟩
  exact ⟨2, by simp [zone,lo,hi,h];omega⟩

def byte (n i j : ℕ) := (n / 2^(24*i+8*j)) % 256
def pt (a : ℕ) := if 0 < a ∧ a ≤ 171 then ({a-1} : Finset ℕ) else ∅
def row (i : ℕ) := pt (byte tape i 0) ∪ pt (byte tape i 1) ∪ pt (byte tape i 2)


lemma mempt (x a : ℕ) : x ∈ pt a ↔ x < 171 ∧ a = x+1 := by
  unfold pt
  split <;> simp <;> omega

lemma roweq (i : ℕ) : row i = cell i := by
  ext x
  have hr : range 3 = ({0,1,2} : Finset ℕ) := by decide
  simp only [cell,mem_filter, D, mem_range, hr, mem_insert, mem_singleton, row, mem_union, mempt,
    byte, exists_eq_or_imp, exists_eq_left]
  aesop


set_option maxHeartbeats 6400000 in
set_option maxRecDepth 4096 in
lemma count : H.card = 177 := by
  have h : cell = row := funext fun i => (roweq i).symm
  unfold H
  rw [h]
  decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 4096 in
lemma exactLabels : ∀ p : P, (labels p).all (fun i =>
    decide (∀ x : I, x.val ∈ row i ↔ A p x = i)) = true := by decide +kernel

lemma actualCell {p : P} {i : ℕ} (hi' : zone p i) (x : I) :
    x.val ∈ cell i ↔ A p x = i := by
  rw [← roweq]
  exact of_decide_eq_true (List.all_eq_true.mp (exactLabels p) i (listZone.mpr hi')) x

lemma actualGroup (i : ℕ) (x : I) : x.val ∈ group i ↔ col x = i := by
  exact mem_filter.trans (and_iff_right (mem_range.mpr x.isLt))

def cut (i : ℕ) := if i < 173 then cell i else group (i-173)

lemma cuts : (range 177).image cut = H := by
  ext U
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rw [mem_range] at hi
    unfold cut
    split
    · exact mem_union_left _ (mem_image_of_mem cell (mem_range.mpr (by omega)))
    · exact mem_union_right _ (mem_image_of_mem group (mem_range.mpr (by omega)))
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      rw [mem_range] at hi
      exact mem_image.mpr ⟨i,mem_range.mpr (by omega),ite_eq_left hi⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rw [mem_range] at hi
    exact mem_image.mpr ⟨173+i,mem_range.mpr (by omega),by simp [cut]⟩

lemma other {e i : ℕ} (he : e < 177) (hi' : i < 177) (hne : i ≠ e) :
    cut i ∈ H.erase (cut e) := by
  rw [← cuts]
  have hin : Set.InjOn cut ↑(range 177) :=
    card_image_iff.mp (by rw [cuts,count,card_range])
  exact mem_erase.mpr ⟨fun h => hne (hin (mem_range.mpr hi') (mem_range.mpr he) h),
    mem_image_of_mem cut (mem_range.mpr hi')⟩

def cutDet (u v i j k l : ℕ) :=
  gap u i j * gap v k l - gap v i j * gap u k l

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
lemma line : ∀ u ∈ range 4, ∀ x : I,
    W u (A 0 x) + W u (A 1 x) + W u (A 2 x) = if col x = u then 5849122 else 0 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
lemma monoCheck : ∀ p : P, (pairsFor p).all (fun ij =>
    (List.range 4).all fun u => W u ij.1 != W u ij.2) = true := by decide +kernel

lemma nz {p : P} {i j u : ℕ} (hi' : zone p i) (hj' : zone p j) (ne : i ≠ j) (hu : u < 4) :
    gap u i j ≠ 0 := by
  have lt (a b : ℕ) (ha : zone p a) (hb : zone p b) (h : a < b) :
      W u a ≠ W u b := by
    have t := List.all_eq_true.mp (monoCheck p) _ (inPairs ha hb h)
    exact bne_iff_ne.mp (List.all_eq_true.mp t u (List.mem_range.mpr hu))
  apply sub_ne_zero.mpr
  rcases lt_or_gt_of_ne ne with h|h
  · exact lt _ _ hi' hj' h
  exact (lt _ _ hj' hi' h).symm

lemma sameKey {a b c d : ℤ} (hb : b ≠ 0) (hd : d ≠ 0) (h : a*d = c*b) :
    code a b = code c d := by
  unfold code
  rw [← Int.mul_ediv_mul_of_pos _ _ (mul_self_pos.mpr hd),
      ← Int.mul_ediv_mul_of_pos (c*d*_) _ (mul_self_pos.mpr hb)]
  congr 1
  · linear_combination 4503599627370496 * b * d * h
  · ring

def N (u i : ℕ) := (coeffs u >>> (30*i)) % 1073741824
def tri (u v i j k : ℕ) :=
  N u i * N v j + N u j * N v k + N u k * N v i !=
  N u j * N v i + N u k * N v j + N u i * N v k
def ok3 (p u v : ℕ) : Bool :=
  (pairsFor p).all fun ij =>
    (List.range' (lo p) (ij.1-lo p)).all fun h =>
      tri u v h ij.1 ij.2

set_option maxHeartbeats 12800000 in
set_option maxRecDepth 4096 in
lemma sorted0 : ∀ u ∈ range 4, ∀ v ∈ range 4, u < v → ok3 0 u v = true := by decide +kernel

set_option maxHeartbeats 12800000 in
set_option maxRecDepth 4096 in
lemma sorted1 : ∀ u ∈ range 4, ∀ v ∈ range 4, u < v → ok3 1 u v = true := by decide +kernel

set_option maxHeartbeats 12800000 in
set_option maxRecDepth 4096 in
lemma sorted2 : ∀ u ∈ range 4, ∀ v ∈ range 4, u < v → ok3 2 u v = true := by decide +kernel

lemma tripleTable (p : P) {u v : ℕ} (hv : v < 4) (hu : u < v) : ok3 p u v = true := by
  fin_cases p
  · exact sorted0 _ (mem_range.mpr (hu.trans hv)) _ (mem_range.mpr hv) hu
  · exact sorted1 _ (mem_range.mpr (hu.trans hv)) _ (mem_range.mpr hv) hu
  · exact sorted2 _ (mem_range.mpr (hu.trans hv)) _ (mem_range.mpr hv) hu

lemma straight {p : P} {u v i j k : ℕ} (hu : u < v) (hv : v < 4)
    (a : zone p i) (b : zone p j) (c : zone p k)
    (ab : i < j) (bc : j < k) : cutDet u v i j j k ≠ 0 := by
  have oi := List.all_eq_true.mp (tripleTable p hv hu) (j,k) (inPairs b c bc)
  have lt : i ∈ List.range' (lo p) (j-lo p) := by
    unfold zone at a
    exact List.mem_range'.mpr ⟨i-lo p, by omega, by simp; omega⟩
  have h : tri u v i j k = true := List.all_eq_true.mp oi i lt
  unfold tri at h
  intro bad
  apply (bne_iff_ne.mp h)
  apply Int.ofNat_injective
  simp only [Int.ofNat_eq_coe,Nat.cast_add,Nat.cast_mul]
  simp only [cutDet,gap,W] at bad
  unfold N
  linear_combination bad

lemma noThree {p : P} {u v i j k : ℕ} (hu : u < v) (hv : v < 4)
    (a : zone p i) (b : zone p j) (c : zone p k)
    (ab : i ≠ j) (bc : j ≠ k) (ac : i ≠ k) : cutDet u v i j j k ≠ 0 := by
  intro h
  simp only [cutDet,gap] at h
  have disj : i < j ∧ j < k ∨ i < k ∧ k < j ∨ j < i ∧ i < k ∨ j < k ∧ k < i ∨ k < i ∧ i < j ∨ k < j ∧ j < i := by omega
  rcases disj with h'|h'|h'|h'|h'|h'
  · apply straight hu hv a b c h'.1 h'.2;exact h
  · apply straight hu hv a c b h'.1 h'.2;unfold cutDet gap;linear_combination -h
  · apply straight hu hv b a c h'.1 h'.2;unfold cutDet gap;linear_combination -h
  · apply straight hu hv b c a h'.1 h'.2;unfold cutDet gap;linear_combination h
  · apply straight hu hv c a b h'.1 h'.2;unfold cutDet gap;linear_combination h
  · apply straight hu hv c b a h'.1 h'.2;unfold cutDet gap;linear_combination -h

def asPt (x : ℕ) : I := ⟨x % 171,Nat.mod_lt _ (by decide)⟩
def avoid (x y : I) := (range 4).filter fun u => col x ≠ u ∧ col y ≠ u

def crossAt (p q : P) (k : ℕ) (x y : I) := decide (
  ∀ u ∈ avoid x y, ∀ v ∈ avoid x y, u < v →
    (labels q).all (fun l => k == l ||
      cutDet u v (A p x) (A p y) k l != 0) = true)

def crossAtRow (p q : P) (k : ℕ) := decide (∀ x ∈ row k, ∀ y ∈ row k, x < y →
    crossAt p q k (asPt x) (asPt y) = true)

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 4096 in
lemma crossCheck : ∀ p q : P, p ≠ q → (labels q).all (crossAtRow p q) = true := by
  decide +kernel

lemma crossDet {p q : P} {u v k l : ℕ} (ne : p ≠ q) (a : zone q k) (b : zone q l)
    (d : k ≠ l) {x y : I} (h : x ≠ y) (hx : A q x = k) (hy : A q y = k)
    (hu : u ∈ avoid x y) (hv : v ∈ avoid x y) (lt : u < v) :
    cutDet u v (A p x) (A p y) k l ≠ 0 := by
  have rowM (t : I) (ht : A q t = k) : t.val ∈ row k := by
    rw [roweq,actualCell a]
    exact ht
  have r := of_decide_eq_true (List.all_eq_true.mp (crossCheck p q ne) k (listZone.mpr a))
  have ca (x y : I) (hx : A q x = k) (hy : A q y = k) (hxy : x.val < y.val)
      (hu : u ∈ avoid x y) (hv : v ∈ avoid x y) :
      cutDet u v (A p x) (A p y) k l ≠ 0 := by
    have hr : crossAt p q k x y = true := by
      have eq (t : I) : asPt t.val = t := Fin.ext (Nat.mod_eq_of_lt t.isLt)
      simpa only [eq] using r _ (rowM x hx) _ (rowM y hy) hxy
    have ht := List.all_eq_true.mp (of_decide_eq_true hr u hu v hv lt) l (listZone.mpr b)
    simpa [d] using ht
  rcases lt_or_gt_of_ne h with h|h
  · exact ca x y hx hy h hu hv
  · have e : avoid x y = avoid y x := by simp [avoid,and_comm]
    rw [e] at hu hv
    have hh := ca y x hy hx h hu hv
    intro bad
    apply hh
    unfold cutDet gap at *
    linear_combination -bad

/- This two-level lookup identifies the partition from an integer
slope code. All 4902 inputs are checked below. -/
def offsets : ℕ := 17799799156225097680478066292330528981094196218517266626997593614666356663332894309220845128053581909303726600338675898068766813564866373654177503858387263281367345588466736262353091597066137832187613761381203036061072413109018478013395469612434787421105026775886510585760737532534920873291171240929123431594255929977370921525240185954188441918258907574947715615672670679006764765988671668584270819040954303453321587574228369926083278619332453873061509969921502283758558071845186203407114946081826558690659178020045952584515399227479870868271132674664542086485102361055877664791725359851700216212515742107770409840611216605132944315509179996623188816489903987567011361039798499727031441326285321681370325915633738184263195303432176727281149150488052899047403481086234971170645960782935516656990046667935877949765735670660222168428084639790088181301618447930816837122666693803548278251694514245860204274237853371850150242627047152892762822282192982766938910376243128310992826782086879811598600786643893640447570562827420082105267511792806630214877559575678823819605564824347792684208023308642369007389724486547209249080310654816332576132673248218980394626955000450298229877480414543561937882081180250373334892665695062090606148838651790272292934004076415536136801040354956600453038491983499167244675768262351415312785898120110663126909115007087864935209617913488570109048411003216172102616194037432323990234978372545783065630864312135058135097954444378601156854689107999422046770539044398085131266593382223764921482888624387640918260632337261009565006380792499952669286127471354255778893155228680129768493498951322727811251494430933048316393713688814511513973916864692377749012437882399640584807799087063538142281410784417938554988500256848004458947802876478173662227220557824871159926709421425742043119296791072642985151573826818848020184700094256775312652552109861198627580746787226829212686793331037412347950701616428346524089602208508926466943570789354243123750076654254440668112617779923651000731876248120658001622053444210626889401598062464084859055401650881231493575408907179121354844335778420099334351896638471078278959046756595802451247278784425799556567760260629493843705251046945179954737996627193710034108200706939690433182778572830038694668115165299323719564330286104283828392146017764574827738300416
def bins : ℕ := 18404892231848862629855484173705647984975117737529219611987370226234172149451564036664268188020661215283766482149176964802387119782334077425738209310618405350485488773654837037671604225137594478591929592248473960816593358697330256959185806660459787743362960001374811557292963334658995171468094111592949503482683836809600750327818263414114360238874660731798868386049436969184518944949364617785396723911988255357012249081123994407703528345185081115103154728547180014859312098681131890314298783071392627408656995769312335406153895185923261752511545021728835823177509514115652306473499979472567365283742094491619988256580584094836298202651493468931432625618051341187300222519281903162644357477911755557501305692482528149110976014327273248468857468693694760525674065905155268069276454487849734704527208412731531988092985012866776736285761261923535476297961492014055741817640754827483231844569300554051753055532141142191132059757323428502277507144932308447118787467860808552847327119118277767784236981513545832792168728320378003008609759920943752887350580758227891811499048406745086304513851639784108146699116450965955966722776028759657609431753125696464384875532204532529343842459032093743879035707891030582603517889106050219674353261696342186369391658240077659962466153211487623853325767532280588872701611603286424546237419559840183862764164855946128164057488328363977637734865475824969288286934356309396926843531173115947483855375662090647804735777976656931508692307631138261417300831696070419167286487749376590665586188013317568237162816544098731190989522509924262784722106614943595740221671610605737810382979522279013950575073045298492088889992181425245113449882594311606883431095435043854900361458438781903062514617826291771476581353318223403761016142469755365964688454763977465739119739540597064519814131057732104282854027288188113954416807540903431137166233027745910204713093026303199265176621367163347456400369841674987588676310959567124928931352096388975897279414036286431973704148851404468907458944666809579173307567499859577396093892285650574268807035637188627095723806739483404302997086065886541812165806353099040326553435515486209432226156914109998669339745456531878954553240800893969469524943116600057062524208349349381363767827524607129488313978361908273620447245521047205869287839941958987660565787923727229635907633207484576971902218596686633956054012053586898773904301918149179338724185313557446904398315438308521473930131232894970898121028285140030868528350855842881155843253073565067252542630607465145295345618801698896032788324622032576030196241883423296030047054952480583544798344488985101114988801438678143010338298918290371563859184737740695461303414138371099296918248977453702505805607343274630534709468081792415894922734334590487764431502479137566775431114159187706576776068283853906082358808706246470905975173343382943364179681918674245997336274757855104021577965712523917702269526826845065395156718885150979329198570153690413667496661530259750370567399735846901731421175660598145141715766862002920046410235483341986305576609174234046536828728566180779606249512705519921615877218089130723397705370891303498833558184870369248939256043658791464546071691387681013680466221553015773731855106728
def bucket (k : ℤ) :=
  let t := (k % 8193024).toNat
  let off := (offsets >>> (5 * (t % 1536))) % 32
  (bins >>> (2 * ((t / 1536 + off) % 5334))) % 4

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
lemma checked : ∀ p : Fin 3, (pairsFor p.val).all (fun ij => bucket (key ij) == p.val) = true := by
  decide +kernel

lemma partKey {p : P} {i j : ℕ} (a : zone p i) (b : zone p j) (n : i ≠ j) :
    bucket (key (i,j)) = p.val := by
  have eq (r s : ℕ) (ha : zone p r) (hb : zone p s) (hne : r < s) :
      bucket (key (r,s)) = p.val :=
    beq_iff_eq.mp (List.all_eq_true.mp (checked p) _ (inPairs ha hb hne))
  rcases lt_or_gt_of_ne n with h|h
  · exact eq _ _ a b h
  have e : key (i,j) = key (j,i) := by
    apply sameKey (nz a b n (by decide : 1 < 4)) (nz b a n.symm (by decide : 1 < 4))
    simp only [numer,denom,gap]
    ring
  exact (congrArg bucket e).trans (eq _ _ b a h)

lemma skew {p q : P} {i j k l : ℕ}
    (a : zone p i) (b : zone p j) (c : zone q k) (d : zone q l)
    (n : i ≠ j) (o : k ≠ l) (h : p ≠ q) :
    numer i j * denom k l - denom i j * numer k l ≠ 0 := by
  intro he
  have e : key (i,j) = key (k,l) := by
    refine sameKey (nz a b n (by decide : 1 < 4)) (nz c d o (by decide : 1 < 4)) ?_
    simpa only [mul_comm (denom i j)] using sub_eq_zero.mp he
  exact h (Fin.ext ((partKey a b n).symm.trans ((congrArg bucket e).trans (partKey c d o))))

abbrev Vec := I → ℝ
def mom (f : I → ℕ) (z : Vec) (u : ℕ) : ℝ := ∑ x, (W u (f x) : ℝ) * z x
def flat (f : I → ℕ) (z : Vec) := ∀ i, fiber f z i = 0

lemma flatMom {f : I → ℕ} {z : Vec} (h : flat f z) (u : ℕ) : mom f z u = 0 :=
  fiber_function z f h (fun i => (W u i:ℝ))

lemma ident (z : Vec) (u : ℕ) (hu : u < 4) :
    (∑ p : P, mom (A p) z u) = 5849122 * fiber col z u := by
  rw [Fin.sum_univ_three]
  unfold mom fiber
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_congr rfl ?_
  intro x _
  rw [← add_mul,← add_mul]
  have eq := congrArg (Int.cast : ℤ → ℝ) (line u (mem_range.mpr hu) x)
  by_cases ha : col x = u
  · simp [ha] at eq ⊢
    exact Or.inl eq
  · simp [ha] at eq ⊢
    simp [eq]



variable {f : I → ℕ} {z m : Vec} {p q : P} {i j k l u v e : ℕ}

lemma foldZero (w : ℕ → ℝ) (h : ∀ t, fiber f z t ≠ 0 → w t = 0) :
    ∑ x, w (f x) * z x = 0 := by
  rw [← sum_fiberwise_of_maps_to (s:=univ) (t:=univ.image f) (g:=f)
    (fun x _ => mem_image_of_mem f (mem_univ x))]
  refine sum_eq_zero ?_
  intro t _
  calc
    _ = w t * fiber f z t := by
      unfold fiber
      rw [← sum_filter,mul_sum]
      exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    _ = 0 := by by_cases he : fiber f z t = 0; rw [he,mul_zero]; rw [h t he,zero_mul]

lemma second (hz : ∑ x, z x = 0) (ha : active f z) (i : ℕ) :
    ∃ t, fiber f z t ≠ 0 ∧ t ≠ i := by
  by_contra! h
  have h0 := foldZero (f:=f) (z:=z) (fun t => if t = i then 0 else 1)
    (fun t ht => ite_eq_left (h t ht))
  have he : ∑ x, (if f x = i then (0:ℝ) else 1) * z x =
      (∑ x, z x) - fiber f z i := by
    unfold fiber
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by split <;> simp
  obtain ⟨k,hk⟩ := ha
  rw [h k hk] at hk
  exact hk (by linarith)

lemma momentThree (hz : ∑ x, z x = 0) (ne : i ≠ k)
    (h : ∀ t, fiber f z t ≠ 0 → t = i ∨ t = j ∨ t = k) (u : ℕ) :
    mom f z u = (gap u i j : ℝ) * fiber f z i + (gap u j k : ℝ) * (-fiber f z k) := by
  let g := fun t => (W u t:ℝ) - W u j -
    (if t = i then (gap u i j:ℝ) else 0) + (if t = k then (gap u j k:ℝ) else 0)
  have he : ∑ x, g (f x) * z x = 0 := by
    refine foldZero g ?_
    intro t ht
    rcases h t ht with rfl|rfl|rfl
    · simp [g,ne,gap]
    · by_cases hi : t = i <;> by_cases hk : t = k <;> simp [g,hi,hk,gap] <;> grind
    · simp [g,ne.symm,gap]
  simp only [g,add_mul,sub_mul,ite_mul,zero_mul,sum_add_distrib,sum_sub_distrib,
    ← mul_ite_zero,← mul_sum,hz,mul_zero] at he
  unfold mom fiber
  linarith

lemma momentPair (hz : ∑ x, z x = 0)
    (h : ∀ t, fiber f z t ≠ 0 → t = i ∨ t = j) (u : ℕ) :
    mom f z u = (gap u i j : ℝ) * fiber f z i := by
  by_cases ne : i = j
  · have hf : flat f z := by
      by_contra hn
      obtain ⟨t,ht,ht'⟩ := second hz (show active f z from by exact not_forall.mp hn) j
      exact ht' (by rcases h t ht with hj|hj <;> simp [*])
    simp [flatMom hf u,hf i]
  simpa [gap] using momentThree (i:=i) (j:=j) (k:=j) hz ne
    (fun t ht => (h t ht).imp_right fun h' => .inl h') u

structure Mass (m : Vec) : Prop where
  pos : ∀ i, 0 ≤ m i
  large : 3 ≤ (univ.filter fun x => 0 < m x).card
  total : ∑ x, m x = 1

def half (f : I → ℕ) (m : Vec) (t : ℕ) := 2 * fiber f m t = ∑ x, m x

lemma supports (hf : fiber f z i ≠ 0) : ∃ x, f x = i ∧ z x ≠ 0 := by
  by_contra! h
  apply hf
  exact sum_eq_zero fun x _ => by split <;> simp [*]

lemma realized (hm : Mass m) (ha : half f m i) :
    ∃ x, 0 < m x ∧ f x = i := by
  unfold half at ha
  rw [hm.total] at ha
  obtain ⟨x,hx,hz⟩ := supports (f:=f) (z:=m) (i:=i) (by linarith)
  exact ⟨x,lt_of_le_of_ne (hm.pos _) (Ne.symm hz),hx⟩

lemma inZone (h : fiber (A p) z i ≠ 0) : zone p i := by
  obtain ⟨x,rfl,_⟩ := supports h
  exact validZone p x

lemma cover (hm : Mass m) (hi' : half f m i) (hj' : half f m j) (hij : i ≠ j)
    (x : I) (hx : 0 < m x) : f x = i ∨ f x = j := by
  have he : ∑ y, ((if f y = i then m y else 0) + (if f y = j then m y else 0)) =
      ∑ y, m y := by rw [sum_add_distrib];unfold half fiber at hi' hj';linarith
  have hh := (sum_eq_sum_iff_of_le ?_).mp he x (mem_univ x)
  · by_contra! h
    simp [h.1,h.2] at hh
    linarith
  · intro y _
    have := hm.pos y
    split_ifs <;> grind

lemma split2 (hm : Mass m) (hi' : half f m i) (hj' : half f m j) (hij : i ≠ j) :
    splitMass f m := by
  have h := cover hm hi' hj' hij
  refine ⟨i,j,hij,h,?_⟩
  intro x hx
  rcases h x hx with H'|H'
  · rw [H']; exact hi'
  · rw [H']; exact hj'

lemma otherHalf (hm : Mass m) (hi' : half f m i) (hj' : half f m j) (hij : i ≠ j)
    (hk : half f m k) : k = i ∨ k = j := by
  obtain ⟨x,hx,rfl⟩ := realized hm hk
  exact cover hm hi' hj' hij x hx

lemma colorClean (p : P) : ∀ x y : I, A p x = A p y → col x = col y → x = y := by
  have h : ∀ i ∈ range 173, ∀ x ∈ row i, ∀ y ∈ row i,
      (palette / 2^(2*x)) % 4 = (palette / 2^(2*y)) % 4 → x = y := by decide +kernel
  intro x y he he'
  have hx := validZone p x
  apply Fin.ext
  apply h _ (mem_range.mpr (small hx)) x.val _ y.val _ he'
  · rw [roweq,actualCell hx]
  · rw [roweq,actualCell hx]
    exact he.symm

set_option maxRecDepth 4096 in
lemma notLone (hm : Mass m) (hA : splitMass (A p) m) (hC : splitMass col m)
    (x : I) (hx : 0 < m x) : 2 * m x ≠ ∑ y, m y := by
  intro h
  have single (f : I → ℕ) (hs : splitMass f m) (y : I) (hy : 0 < m y)
      (hne : y ≠ x) : f y ≠ f x := by
    intro he
    have lt : m x < fiber f m (f x) := by
      have hh : ∑ t : I, (if x = t then m t else 0) = m x := by simp
      rw [← hh]
      unfold fiber
      refine sum_lt_sum (s:=univ) (f:=fun t => if x = t then m t else 0) (g:=fun t => if f t = f x then m t else 0) ?_ ?_
      · intro t _
        have := hm.pos t
        split_ifs <;> grind
      · exact ⟨y,mem_univ _,by simp [hne.symm, he,hy]⟩
    obtain ⟨_,_,_,_,hf⟩ := hs
    linarith [hf x hx]
  have collapse (f : I → ℕ) (hs : splitMass f m) (y z : I)
      (hy : 0 < m y) (hz : 0 < m z) (ny : y ≠ x) (nz' : z ≠ x) : f y = f z := by
    have e := single f hs y hy ny
    have e' := single f hs z hz nz'
    obtain ⟨a,b,_,hc,_⟩ := hs
    have := hc x hx
    have := hc y hy
    have := hc z hz
    grind
  let T := univ.filter fun i => 0 < m i
  have less : (T.erase x).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨ny,hy⟩ := mem_erase.mp hy
    obtain ⟨nz',hz⟩ := mem_erase.mp hz
    have h1 := (mem_filter.mp hy).2
    have h2 := (mem_filter.mp hz).2
    exact colorClean p _ _ (collapse _ hA _ _ h1 h2 ny nz') (collapse _ hC _ _ h1 h2 ny nz')
  rw [card_erase_of_mem (show x ∈ T from mem_filter.mpr ⟨mem_univ _,hx⟩)] at less
  have : 3 ≤ T.card := hm.large
  omega

lemma crossing (hm : Mass m) (hA : splitMass (A p) m) (hC : splitMass col m)
    (hk : half (A q) m k) :
    ∃ x y, x ≠ y ∧ 0 < m x ∧ 0 < m y ∧ A q x = k ∧ A q y = k := by
  obtain ⟨x,hx,he⟩ := realized hm hk
  by_contra! bad
  have e : fiber (A q) m k = m x := by
    unfold fiber
    rw [sum_eq_single_of_mem x (mem_univ _),ite_eq_left he]
    intro y _ hne
    split
    · rename_i h
      exact le_antisymm (le_of_not_gt (fun hy => bad x y hne.symm hx hy he h)) (hm.pos _)
    · rfl
  apply notLone hm hA hC x hx
  rw [← e]
  exact hk

lemma spare4 {a b : ℕ} (ha : a < 4) (hb : b < 4) :
    ∃ u v : ℕ, u < v ∧ v < 4 ∧ a ≠ u ∧ b ≠ u ∧ a ≠ v ∧ b ≠ v := by
  have h : ∀ a ∈ range 4, ∀ b ∈ range 4, ∃ u ∈ range 4, ∃ v ∈ range 4,
      u < v ∧ a ≠ u ∧ b ≠ u ∧ a ≠ v ∧ b ≠ v := by decide
  obtain ⟨u,_,v,hv,lt,h'⟩ := h a (mem_range.mpr ha) b (mem_range.mpr hb)
  exact ⟨u,v,lt,mem_range.mp hv,h'⟩

lemma freeColors (hm : Mass m) (hs : measured col z m) (hz : ∑ x, z x = 0)
    (ha : active col z) :
    ∃ u v : ℕ, u < v ∧ v < 4 ∧ fiber col z u = 0 ∧ fiber col z v = 0 ∧
    ∀ x y, 0 < m x → 0 < m y → u ∈ avoid x y ∧ v ∈ avoid x y := by
  obtain ⟨a,b,hab,hc,_⟩ := split_two hm.pos hz hs ha
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj,ne⟩ := second hz (show active col z from ⟨i,hi⟩) i
  have bound (k : ℕ) (hk : fiber col z k ≠ 0) : k < 4 := by
    obtain ⟨x,rfl,_⟩ := supports hk
    exact Nat.mod_lt _ (by decide)
  obtain ⟨u,v,lt,hv,h1,h2,h3,h4⟩ := spare4 (bound i hi) (bound j hj)
  have nul (t : ℕ) (h1 : i ≠ t) (h2 : j ≠ t) : fiber col z t = 0 := by
    by_contra h
    exact (otherHalf hm (hs _ hi) (hs _ hj) ne.symm (hs _ h)).elim
      (Ne.symm h1) (Ne.symm h2)
  refine ⟨u,v,lt,hv,nul _ h1 h2,nul _ h3 h4,?_⟩
  intro x y hx hy
  have h := cover hm (hs _ hi) (hs _ hj) ne.symm
  have hux := h x hx
  have huy := h y hy
  simp only [avoid,mem_filter,mem_range]
  grind

lemma twoColors (hm : Mass m) (hs : measured col z m) (hz : ∑ x, z x = 0) :
    ∃ u v : ℕ, u < v ∧ v < 4 ∧ fiber col z u = 0 ∧ fiber col z v = 0 := by
  by_cases h : active col z
  · obtain ⟨u,v,lt,hv,ha,hb,_⟩ := freeColors hm hs hz h
    exact ⟨u,v,lt,hv,ha,hb⟩
  have he : flat col z := fun i => Classical.byContradiction fun t => h ⟨i,t⟩
  exact ⟨0,1, by decide, by decide, he 0,he 1⟩

lemma oneColor (hm : Mass m)
    (hs : ∀ u, 173 + u ≠ e → fiber col z u ≠ 0 → half col m u) :
    ∃ u, u < 4 ∧ fiber col z u = 0 := by
  by_contra! bad
  have triple (a b c : ℕ) (ha : a < 4) (hb : b < 4) (hc : c < 4)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ea : 173+a ≠ e)
      (eb : 173+b ≠ e) (ec : 173+c ≠ e) : False :=
    (otherHalf hm (hs _ ea (bad a ha)) (hs _ eb (bad b hb)) hab
      (hs _ ec (bad c hc))).elim hac.symm hbc.symm
  by_cases h0 : e = 173
  · exact triple 1 2 3 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h1 : e = 174
  · apply triple 0 2 3 <;> omega
  by_cases h2 : e = 175
  · apply triple 0 1 3 <;> omega
  apply triple 0 1 2 <;> omega

lemma solve {a b c d : ℤ} {r s : ℝ} (h : a*d - c*b ≠ 0)
    (h1 : (a:ℝ)*r + (b:ℝ)*s = 0) (h2 : (c:ℝ)*r + (d:ℝ)*s = 0) : r = 0 := by
  have hd : (a:ℝ)*d - (c:ℝ)*b ≠ 0 := by exact_mod_cast h
  refine (mul_eq_zero.mp (show ((a:ℝ)*d - (c:ℝ)*b) * r = 0 by
    linear_combination (d:ℝ)*h1 - (b:ℝ)*h2)).resolve_left hd

lemma single {u : ℕ} (hu : u < 4) (h0 : fiber col z u = 0)
    (rest : ∀ q, q ≠ p → flat (A q) z) : mom (A p) z u = 0 := by
  have h := ident z u hu
  rw [sum_eq_single_of_mem p (mem_univ p) (fun q _ h => flatMom (rest q h) _),h0,mul_zero] at h
  exact h

lemma combine (ne : p ≠ q) (rest : ∀ t, t ≠ p → t ≠ q → flat (A t) z)
    (u : ℕ) (hu : u < 4) (h0 : fiber col z u = 0) :
    mom (A p) z u + mom (A q) z u = 0 := by
  have h := ident z u hu
  rw [h0,mul_zero,← sum_subset (subset_univ ({p,q} : Finset P))
      (by intro x _ hx; simp at hx; exact flatMom (rest _ hx.1 hx.2) _),
    sum_pair ne] at h
  exact h

def Read (e : ℕ) (m z : Vec) :=
  (∀ p : P, ∀ i, i ≠ e → fiber (A p) z i ≠ 0 → half (A p) m i) ∧
  (∀ i, 173+i ≠ e → fiber col z i ≠ 0 → half col m i)

lemma Read.full (h : Read e m z) (he : ¬ zone p e) : measured (A p) z m := by
  intro i hi'
  exact h.1 p i (by rintro rfl; exact he (inZone hi')) hi'

lemma Read.colors (h : Read e m z) (he : zone p e) : measured col z m := by
  intro i hi'
  have lt := small he
  exact h.2 i (by omega) hi'

lemma oneActive (h : Read e m z) (hm : Mass m) (hz : ∑ x, z x = 0)
    (ha : active (A p) z) (rest : ∀ q, q ≠ p → flat (A q) z) : False := by
  obtain ⟨i,hi',ei⟩ := second hz ha e
  obtain ⟨j,hj',ij⟩ := second hz ha i
  by_cases t : ∃ k, fiber (A p) z k ≠ 0 ∧ k ≠ i ∧ k ≠ j
  · obtain ⟨k,hk,ik,jk⟩ := t
    have triple (v : ℕ) (hv : fiber (A p) z v ≠ 0) (vi : v ≠ i) (vj : v ≠ j)
        (ve : v ≠ e) (je : j ≠ e) : False :=
      (otherHalf hm (h.1 _ _ ei hi') (h.1 _ _ je hj') ij.symm (h.1 _ _ ve hv)).elim vi vj
    have be : j = e ∨ k = e := by
      by_contra! ht
      exact triple _ hk ik jk ht.2 ht.1
    have cover3 (r) (hr : fiber (A p) z r ≠ 0) : r = i ∨ r = j ∨ r = k := by
      by_cases hi : r = i
      · exact .inl hi
      by_cases hn : r = e
      · grind
      rcases be with rfl|rfl
      · have := otherHalf hm (h.1 _ _ ei hi') (h.1 _ _ jk hk) ik.symm (h.1 _ _ hn hr)
        grind
      · have := otherHalf hm (h.1 _ _ ei hi') (h.1 _ _ jk.symm hj') ij.symm (h.1 _ _ hn hr)
        grind
    have he : zone p e := by rcases be with rfl|rfl; exact inZone hj';exact inZone hk
    obtain ⟨u,v,lt,hv,hu0,hv0⟩ := twoColors hm (h.colors he) hz
    have eq (u : ℕ) (hu : u < 4) (h0 : fiber col z u = 0) :=
      (momentThree hz ik.symm cover3 u).symm.trans (single hu h0 rest)
    exact hi' (solve (noThree lt hv (inZone hi') (inZone hj') (inZone hk)
      ij.symm jk.symm ik.symm) (eq u (lt.trans hv) hu0) (eq v hv hv0))
  · obtain ⟨u,hu,h0⟩ := oneColor hm h.2
    have eq := single hu h0 rest
    rw [momentPair (i:=i) (j:=j) hz (fun r hr => by by_contra! bad; exact t ⟨r,hr,bad⟩)] at eq
    have nd : (gap u i j:ℝ) ≠ 0 := by exact_mod_cast nz (inZone hi') (inZone hj') ij.symm hu
    exact hi' ((mul_eq_zero.mp eq).resolve_left nd)

lemma twoActive (h : Read e m z) (hm : Mass m) (hz : ∑ x, z x = 0)
    (ha : active (A p) z) (hb : active (A q) z) (ne : p ≠ q) (he : ¬ zone p e) : False := by
  have hs := h.full he
  have sp := split_two hm.pos hz hs ha
  have only (r : P) (nr : p ≠ r) (hr : active (A r) z) : zone r e := by
    by_contra he'
    exact disallow (goodPairs p r nr) sp hm.pos hm.large (split_two hm.pos hz (h.full he') hr)
  have eq' := only q ne hb
  have rest (r : P) (hp : r ≠ p) (hq : r ≠ q) : flat (A r) z := by
    intro j
    by_contra hj
    exact hq (apart (only _ hp.symm ⟨j,hj⟩) eq')
  obtain ⟨i,hi'⟩ := ha
  obtain ⟨j,hj',ji⟩ := second hz (show active (A p) z from ⟨i,hi'⟩) i
  obtain ⟨k,hk,ke⟩ := second hz hb e
  have hiA := inZone hi'
  have hjA := inZone hj'
  have hkA := inZone hk
  have hiM : half (A p) m i := hs i hi'
  have hjM : half (A p) m j := hs j hj'
  have hkM := h.1 _ _ ke hk
  have cp := momentPair (f:=A p) (i:=i) (j:=j) hz
    (fun r hr => otherHalf hm hiM hjM ji.symm (hs _ hr))
  have cq := momentPair (f:=A q) (i:=k) (j:=e) hz (by
    intro r hr
    by_contra! hh
    exact disallow (goodPairs p q ne) sp hm.pos hm.large
      (split2 hm hkM (h.1 _ _ hh.2 hr) hh.1.symm))
  have lin (u) (hu : u < 4) (hz' : fiber col z u = 0) :
      (gap u i j : ℝ) * fiber (A p) z i + (gap u k e : ℝ) * fiber (A q) z k = 0 := by
    rw [←cp,←cq]
    exact combine ne rest u hu hz'
  by_cases act : active col z
  · have cm := h.colors eq'
    obtain ⟨u,v,lt,hv,hu0,hv0,avoid'⟩ := freeColors hm cm hz act
    obtain ⟨x,y,xy,hx,hy,ax,ay⟩ := crossing hm sp (split_two hm.pos hz cm act) hkM
    have axy : A p x ≠ A p y := fun heq => xy ((goodPairs p q ne).1 _ _ heq (ax.trans ay.symm))
    have c := cover hm hiM hjM ji.symm
    have det (x y : I) (hxy : x ≠ y) (hx : 0 < m x) (hy : 0 < m y)
        (ax : A q x = k) (ay : A q y = k) (ix : A p x = i) (jy : A p y = j) :
        cutDet u v i j k e ≠ 0 := by
      obtain ⟨a,b⟩ := avoid' x y hx hy
      rw [← ix,← jy]
      exact crossDet ne hkA eq' ke hxy ax ay a b lt
    have nd : cutDet u v i j k e ≠ 0 := by
      rcases c x hx with xi|xi <;> rcases c y hy with yj|yj
      · exact (axy (xi.trans yj.symm)).elim
      · exact det _ _ xy hx hy ax ay xi yj
      · exact det _ _ xy.symm hy hx ay ax yj xi
      · exact (axy (xi.trans yj.symm)).elim
    exact hi' (solve nd (lin u (lt.trans hv) hu0) (lin v hv hv0))
  · have hf : flat col z := fun i => Classical.byContradiction fun t => act ⟨i,t⟩
    apply hi'
    refine solve (skew hiA hjA hkA eq' ji.symm ke ne) ?_ (lin 1 (by decide) (hf 1))
    unfold numer
    push_cast
    linear_combination lin 0 (by decide) (hf 0) + 3 * lin 2 (by decide) (hf 2)

lemma regular (h : Read e m z) (hm : Mass m) (hz : ∑ x, z x = 0) : z = 0 := by
  apply rank
  intro p i
  by_contra hi'
  have ha : active (A p) z := ⟨i,hi'⟩
  apply oneActive h hm hz ha
  intro q hn j
  by_contra hj
  have hb : active (A q) z := ⟨j,hj⟩
  by_cases he : zone p e
  · exact twoActive h hm hz hb ha hn (fun eq' => hn (apart eq' he))
  · exact twoActive h hm hz ha hb hn.symm he

def lift (v : ℕ → ℝ) (x : I) := v x.val

lemma convertSum (v : ℕ → ℝ) : ∑ x ∈ D, v x = ∑ x, lift v x :=
  (Fin.sum_univ_eq_sum_range v 171).symm

lemma extract {p : ℕ → ℝ} (hp : StableCuts.good D p) (hs : StableCuts.mass D p = 1) :
    Mass (lift p) := by
  refine ⟨fun i => hp.1 _ (mem_range.mpr i.isLt),?_,(convertSum p).symm.trans hs⟩
  have inc : D.filter (fun x => 0 < p x) ⊆
      (univ.filter (fun x : I => 0 < lift p x)).image Fin.val := by
    intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨⟨x,mem_range.mp hx⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  exact hp.2.trans ((card_le_card inc).trans card_image_le)

lemma readFiber {V : Finset ℕ} {t : ℕ} (ht : ∀ x : I, x.val ∈ V ↔ f x = t)
    (v : ℕ → ℝ) :
    StableCuts.L D V v = (∑ x, lift v x) - 2 * fiber f (lift v) t := by
  change (∑ x ∈ D, if x ∈ V then -v x else v x) = _
  unfold fiber
  rw [convertSum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  dsimp only [lift]
  simp only [ht]
  split <;> ring

lemma strong : StableCuts.Reg D H := by
  intro E hE p z hp hp' hz hk
  rw [← cuts] at hE
  obtain ⟨e,he,rfl⟩ := mem_image.mp hE
  rw [mem_range] at he
  have h0 := (convertSum z).symm.trans (show (∑ i ∈ D, z i) = 0 from hz)
  have read (f : I → ℕ) (t j : ℕ) (hj : j < 177) (hne : j ≠ e)
      (hcell : ∀ x : I, x.val ∈ cut j ↔ f x = t) (ht : fiber f (lift z) t ≠ 0) :
      half f (lift p) t := by
    have eq := hk (cut j) (other he hj hne)
    rw [readFiber hcell p,readFiber hcell z,h0] at eq
    unfold half
    exact (sub_eq_zero.mp (Classical.byContradiction fun bad =>
      ht (by linarith [eq bad]))).symm
  have hread : Read e (lift p) (lift z) := by
    constructor
    · intro a i ne hn
      have hi' := inZone hn
      refine read _ _ i (by have := small hi'; omega) ne ?_ hn
      simpa only [cut,ite_eq_left (small hi')] using actualCell hi'
    · intro i ne hn
      have hi' : i < 4 := by
        obtain ⟨x,rfl,_⟩ := supports hn
        exact Nat.mod_lt _ (by decide)
      refine read col i (173+i) (by omega) ne ?_ hn
      simpa [cut] using actualGroup i
  intro i hi'
  exact congrFun (regular hread (extract hp hp') h0) (⟨i,mem_range.mp hi'⟩ : I)

end StableDesign
end

open StableDesign

theorem Conjectures.TriangleLogSaving.Jx07 : (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let normed := fun (D : Finset ℕ) (a : ℝ) (w : ℕ → ℝ) =>
  good D w ∧ (∑ x ∈ D, w x) = 1 ∧ 3 ≤ (D.filter fun x => a ≤ w x).card
let stable := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) (a r : ℝ) =>
  ∀ w v : ℕ → ℝ, normed D a w → normed D a v →
    ∃ U ∈ H, r * (∑ x ∈ D, |w x-v x|) ≤ |sq D U w - sq D U v|
let D := Finset.range 171
let tape : ℕ := 28909130065363589940378769380178242605963801500926375613279547741418311631938536238484260256027709690487399551283567147631629599043244397044646018938410129130422655221269790849745482387284177593992302011068400732346266456358572011624251469484379390577978019585792297794639172766306851433070970475199572450327100560581036369836931443663009823367666850489308542227658522616775960384338823771191503617273436925122836687897686165554685600295902662276055705833424102417353514153707000572002419421512369303731723071612667607976469312121512504160129159566222391732301699881804105496446245435927708787532072497141480383066235272006951654883818677244287573591876463442064544908689820725566321042813635790525023862872384984365209477469437552654082761542477326312394415300299280180614928859466523451196042438867661999573601358591046384559313589118685010791612177482690644788289325223573316624396764286956961629049078217186946810653386496001580964013947879229216984358693247100468101063043582858396585539198682652298622385859279541183047032969598932969369527645500652730495078761210960920143389025359258407414598973709643983404715123951543338266742966989763628411500861998516474815607682134607238429772363992932177672668267064324983964187801249230449871069150028
let cell := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 3, (tape / 2^(24*i + 8*j)) % 256 = x+1
let base := (Finset.range 173).image cell
let palette : ℕ := 7922698951187365427906264538397875280285811307519989030984959713236994608607843884172669261073012799720
let group := fun j : ℕ => D.filter fun x => (palette / 2^(2*x)) % 4 = j
let H := base ∪ (Finset.range 4).image group
H.card = 177 ∧ ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, 0 < a → a ≤ 1/6 →
  ∀ E ∈ H, stable D (H.erase E) a (c*a)) := by
  classical
  refine ⟨count,?_⟩
  obtain ⟨c,hc,hl⟩ := StableCuts.allLower (fun E hE => StableCuts.regular strong (E:=E) hE)
  refine ⟨c,hc,?_⟩
  intro a ha _ E hE w v hw hv
  rw [mul_assoc, mul_comm a]
  exact StableCuts.usable (D:=D) (H:=H) (hl E hE) (w:=w) (v:=v) (a:=a) (b:=a) hw hv hE
    (by rw [count]; decide) le_rfl (fun _ => ha) (fun h => Bool.noConfusion h)
