import Mathlib

/- A cyclic five-slot construction. The point set omits labels 0, 1, 2
   and 70. For each slot we give one row of a scaled inverse sign matrix.
   Simultaneous translation supplies all other rows. In particular the
   inverse row for 70 has no zero entry, so the missing measurement can
   always be recovered. The seed positions lie in three consecutive
   residue classes modulo 7, which rules out balancing four parent rows. -/

section
noncomputable section
namespace JX
open Finset
def seeds : ℕ → Finset (ℕ × ℕ)
  | 0 => {(0,0),(22,2),(23,1)}
  | 1 => {(0,2),(15,3),(16,4)}
  | 2 => {(0,4),(1,3),(9,4)}
  | 3 => {(0,3),(29,4),(2,3)}
  | _ => {(0,3),(15,1),(30,4)}
def D : Finset ℕ := range 175 \ {0,1,2,70}
def hit (x r : ℕ) : Prop :=
  ∃ e ∈ seeds (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)
instance (x r : ℕ) : Decidable (hit x r) := by unfold hit;infer_instance
def row (r : ℕ) := D.filter fun x => hit x r
def H := (range 175).image row
def col (x : ℕ) := (range 175).filter fun r => hit x r
lemma Dsub : D ⊆ range 175 := sdiff_subset
lemma mem_col (x r : ℕ) : r ∈ col x ↔ r < 175 ∧ hit x r := by simp [col]
lemma mem_row (x r : ℕ) : x ∈ row r ↔ x ∈ D ∧ hit x r := by simp [row]
end JX
end
end

section
namespace JX.Triples
open Finset

def rot (k x : ℕ) := 35*(x/35) + (x+k) % 35

lemma rot_mod (k x : ℕ) : rot k x % 35 = (x+k) % 35 := by
  rw [rot, Nat.mul_add_mod, Nat.mod_mod]

lemma rot_div (k x : ℕ) : rot k x / 35 = x/35 := by
  rw [rot, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), add_zero]

lemma rot_small (k x : ℕ) : rot k x < 175 ↔ x < 175 := by
  have := rot_div k x
  omega

lemma rot_inj (k : ℕ) : Function.Injective (rot k) := by
  intro x y he
  have hd := congrArg (· / 35) he
  have hm := congrArg (· % 35) he
  simp only [rot_div] at hd
  simp only [rot_mod] at hm
  have h : x % 35 = y % 35 := Nat.ModEq.add_right_cancel' k hm
  omega

lemma rot_surj (k : ℕ) : Function.Surjective (rot k) := by
  intro y
  let t := 35-k % 35
  refine ⟨rot t y,?_⟩
  have h := rot_div k (rot t y)
  rw [rot_div t y] at h
  have he := rot_mod k (rot t y)
  have ht : (t+k) % 35 = 0 := by unfold t; omega
  rw [← Nat.mod_add_mod, rot_mod t y, Nat.mod_add_mod, Nat.add_assoc,
    ← Nat.add_mod_mod, ht, add_zero] at he
  omega

lemma hit_rot (k x r : ℕ) : hit (rot k x) (rot k r) ↔ hit x r := by
  unfold hit
  simp only [rot_div,rot_mod,Nat.add_mod_mod,← Nat.add_assoc]
  refine exists_congr fun e => and_congr_right fun _ => and_congr_left fun _ => ?_
  exact ⟨Nat.ModEq.add_right_cancel' k, Nat.ModEq.add_right k⟩

lemma col_rot (k x : ℕ) : col (rot k x) = (col x).image (rot k) := by
  ext r
  obtain ⟨s,rfl⟩ := rot_surj k r
  rw [mem_col, rot_small, hit_rot, ← mem_col, mem_image]
  exact ⟨fun h => ⟨s,h,rfl⟩,fun ⟨x,hx,he⟩ => (rot_inj k he) ▸ hx⟩

def roots : ℕ → Finset ℕ
  | 0 => {0,22,23,58,92}
  | 1 => {0,15,16,70,120,156}
  | 2 => {0,1,9,106,140,149}
  | 3 => {0,2,29,105,107,169}
  | _ => {0,15,30,50,105,170}

lemma root_ok (i : ℕ) (hi : i < 5) : col (35*i) = roots i := by
  ext r
  interval_cases i <;> norm_num [mem_col, hit, seeds, roots] <;> omega

def tiny (x : ℕ) := (roots (x/35)).image (rot (x % 35))

lemma tiny_eq {x : ℕ} (hx : x < 175) : tiny x = col x := by
  have he : rot (x % 35) (35*(x/35)) = x := by
    unfold rot
    rw [Nat.mul_div_cancel_left _ (by decide), Nat.mul_add_mod, Nat.mod_mod, Nat.div_add_mod]
  rw [tiny, ← root_ok _ (by omega), ← col_rot, he]

end JX.Triples
end

section
namespace JX.Triples
open Finset

def near : Finset ℕ := {42,57,92,148}

set_option maxHeartbeats 800000 in
lemma finite0 : ∀ y ∈ range 175, 0 ≠ y →
    (roots 0 ∩ tiny y).card ≤ 2 ∧ ((roots 0 ∩ tiny y).card = 2 → y ∈ near) := by
  decide +kernel

lemma weak : ∀ y ∈ near, ∀ z ∈ near, 1 ≤ (tiny y ∩ tiny z).card := by
  decide +kernel

set_option maxHeartbeats 2500000 in
lemma finite_other : ∀ i ∈ Icc 1 4, (roots i).card = 6 ∧
    ∀ y ∈ range 175, 35*i ≠ y → (roots i ∩ tiny y).card ≤ 2 := by
  decide +kernel

lemma root_sep (i y z : ℕ) (hi : i < 5) (hy : y < 175) (hz : z < 175)
    (hiy : 35*i ≠ y) (hiz : 35*i ≠ z) :
    (col (35*i) ∩ col y).card + (col (35*i) ∩ col z).card + 2 ≤
      (col (35*i)).card + (col y ∩ col z).card := by
  rw [root_ok i hi, ← tiny_eq hy, ← tiny_eq hz]
  by_cases hi0 : i = 0
  · subst i
    have hc : (roots 0).card = 5 := by decide
    obtain ⟨a,b⟩ := finite0 y (mem_range.mpr hy) hiy
    obtain ⟨c,d⟩ := finite0 z (mem_range.mpr hz) hiz
    by_cases h : (roots 0 ∩ tiny y).card = 2 ∧ (roots 0 ∩ tiny z).card = 2
    · have := weak y (b h.1) z (d h.2)
      omega
    · omega
  · obtain ⟨hc,h⟩ := finite_other i (mem_Icc.mpr ⟨by omega,by omega⟩)
    have a := h y (mem_range.mpr hy) hiy
    have b := h z (mem_range.mpr hz) hiz
    omega

lemma intersect_rot (k x y : ℕ) :
    (col (rot k x) ∩ col (rot k y)).card = (col x ∩ col y).card := by
  rw [col_rot, col_rot, ← image_inter _ _ (rot_inj k), card_image_of_injective _ (rot_inj k)]

lemma sep {x y z : ℕ} (hx : x < 175) (hy : y < 175) (hz : z < 175)
    (hxy : x ≠ y) (hxz : x ≠ z) :
    (col x ∩ col y).card + (col x ∩ col z).card + 2 ≤
      (col x).card + (col y ∩ col z).card := by
  let k := 35 - x % 35
  have he : rot k x = 35*(x/35) := by unfold rot k; omega
  have hxy' : 35*(x/35) ≠ rot k y := he ▸ (rot_inj k).ne hxy
  have hxz' : 35*(x/35) ≠ rot k z := he ▸ (rot_inj k).ne hxz
  have h := root_sep (x/35) (rot k y) (rot k z) (by omega)
    ((rot_small k y).mpr hy) ((rot_small k z).mpr hz) hxy' hxz'
  rw [← he, intersect_rot, intersect_rot, intersect_rot, col_rot,
    card_image_of_injective _ (rot_inj k)] at h
  exact h

end JX.Triples
end

section
namespace JX
open Finset

private lemma sep_bound (a b c : Finset ℕ)
    (h : (a ∩ b).card + (a ∩ c).card + 2 ≤ a.card + (b ∩ c).card) :
    2 ≤ ((a \ (b ∪ c)) ∪ ((b ∩ c) \ a)).card := by
  have hd : Disjoint (a \ (b ∪ c)) ((b ∩ c) \ a) := by
    rw [disjoint_left]
    exact fun i hi hi' => (mem_sdiff.mp hi').2 (mem_sdiff.mp hi).1
  rw [card_union_of_disjoint hd]
  have h1 := card_sdiff_add_card_inter a (b ∪ c)
  have h2 := card_sdiff_add_card_inter (b ∩ c) a
  have h3 := card_union_add_card_inter (a ∩ b) (a ∩ c)
  rw [inter_union_distrib_left] at h1
  have he : a ∩ b ∩ (a ∩ c) = b ∩ c ∩ a := by
    ext i; simp only [mem_inter]; tauto
  rw [he] at h3
  omega

private lemma split_bit (r x y z : Prop) :
    (r ∧ (x ↔ ¬y) ∧ (x ↔ ¬z)) ↔
    (((r ∧ x) ∧ ¬((r ∧ y) ∨ (r ∧ z))) ∨ (((r ∧ y) ∧ (r ∧ z)) ∧ ¬(r ∧ x))) := by
  tauto

theorem test_three (hinj : Set.InjOn row (↑(Finset.range 175) : Set ℕ)) :
    ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card := by
  intro x hx y hy z hz hxy hxz _
  rw [H, filter_image, card_image_of_injOn (hinj.mono (by
    intro r hr
    exact (mem_filter.mp hr).1))]
  have he : ((range 175).filter fun r =>
      (x ∈ row r ↔ y ∉ row r) ∧ (x ∈ row r ↔ z ∉ row r)) =
      (col x \ (col y ∪ col z)) ∪ ((col y ∩ col z) \ col x) := by
    ext r
    simp only [mem_filter, mem_range, mem_row, mem_union, mem_sdiff, mem_inter,
      mem_col, hx, hy, hz, true_and]
    exact split_bit _ _ _ _
  rw [he]
  exact sep_bound _ _ _ (Triples.sep (mem_range.mp (Dsub hx)) (mem_range.mp (Dsub hy))
    (mem_range.mp (Dsub hz)) hxy hxz)

end JX
end

section
noncomputable section
namespace JX
open Finset
def cells (x : ℕ) := (seeds (x / 35)).biUnion (fun e =>
  let t := (e.1 + x % 35) % 35
  ({t,t + 35*e.2} : Finset ℕ))
lemma seed_size (n : ℕ) {e : ℕ × ℕ} (he : e ∈ seeds n) : e.2 < 5 := by
  unfold seeds at he
  split at he <;> simp at he <;> rcases he with h|h|h <;> rw [h] <;> decide
lemma col_eq_cells (x : ℕ) : col x = cells x := by
  ext r
  rw [mem_col,cells,mem_biUnion]
  simp only [mem_insert,mem_singleton,hit]
  constructor
  · rintro ⟨hr,e,he,heq,h⟩
    refine ⟨e,he,?_⟩
    omega
  · rintro ⟨e,he,h⟩
    have := seed_size _ he
    exact ⟨by omega,e,he,by omega,by omega⟩

def rot (u x : ℕ) := 35 * (x / 35) + (x % 35 + u) % 35
lemma rot_lt {x : ℕ} (h : x < 175) (u : ℕ) : rot u x < 175 := by unfold rot;omega
lemma rot_inj (u : ℕ) : Function.Injective (rot u) := by
  intro x y he; unfold rot at he;omega
lemma rot_range (u : ℕ) : (range 175).image (rot u) = range 175 := by
  refine eq_of_subset_of_card_le (image_subset_iff.mpr fun x hx =>
    mem_range.mpr (rot_lt (mem_range.mp hx) _)) ?_
  rw [card_image_of_injective _ (rot_inj u)]
lemma rot_hit (u x r : ℕ) : hit (rot u x) (rot u r) ↔ hit x r := by
  have h : rot u x / 35 = x / 35 := by unfold rot;omega
  unfold hit
  rw [h]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  unfold rot;omega
lemma rot_col (u x : ℕ) : (col x).image (rot u) = col (rot u x) := by
  ext r
  rw [mem_image,mem_col]
  constructor
  · rintro ⟨s,hs,rfl⟩
    rw [mem_col] at hs
    exact ⟨rot_lt hs.1 _,(rot_hit _ _ _).mpr hs.2⟩
  · rintro ⟨hr,h⟩
    have : r ∈ (range 175).image (rot u) := by rw [rot_range];exact mem_range.mpr hr
    obtain ⟨s,hs,rfl⟩ := mem_image.mp this
    exact ⟨s,(mem_col ..).mpr ⟨mem_range.mp hs,(rot_hit _ _ _).mp h⟩,rfl⟩
end JX
end
end

section
noncomputable section
namespace JX
open Finset
/- Five rows of an integer multiple of the inverse sign matrix.
   Coefficients are stored in base 2^28 with bias 2^27, starting with
   the least significant digit. The identities below verify them exactly. -/
def packed : ℕ → ℕ
  | 0 => 55712001285960557821289917431525302727794469231378624236312665227605110498479533071383076554929689608553425930056590137885380563458298339050742610665433879042933913568468751532072940054532730275982051777076720672397114799143207079697075058278549859832798662528854342341817815318105035385512004624013980885406055054554040389402880246956325114016997874581504983751929241065879242535174351799528454400839622344873425248840093214970886000798986231909215873114129980372764972463621624543551051989582726363679070799547587439473821300798057904904497217923167433938991944053173429858533928633049477859816865549429423226695213296771828820819230500201161168574892476984761850081592922963238207617425614551825613982831816379123424464299275072011059242304636969271116334482679472764732290445198653738804331608549175853872619422206519155356393838197412617824335937819235718989294152972417582854954488567286877211762919092972889787536096065047372427197494538253437869127026984758600302309275503839027408917739981379632981101080061572531354024774812492485549759322252750486612565758938930446280788850716791523325234634480227304565628937031343715331988990979849482628308748030793369728727583818259636640553489358299512031119037688932385504131039395062370839240845061692694149406015081603935161271704655164350040433447710592784090502773651755789045870035828210899928021214000983609671690221655580537836450289482483391695323989711744232701832227674600676397605890218772622985260543240111652832
  | 1 => 55712001285960557821289917431525302727794469231378624236312665227605110498479533071383076554929689608553425930056590137885380563458298339050742610665433879042933913568468751532072940042650460117346141507236441718167982180440214237599442040209154267390796472674093946235989581067002235270716085645567029057915480249750248154582348952328579705399914995790728235932690858418501976199578834759550655697041449702688742679688112124313632174163289860220766898482054728405441115937584129050191956452783062225634077747731327496029662358601902698824366444624799761334501357216340475520768651236382702879023485418992837530347993315601821470093110437895384435236947335099789333849686472367615679453405481379391127273999101168357263943269137589025209763169344717443778762799268322412457680680419800296463619551679646135283385762323287653406211723258403126316913988797380836348861012178166752608535831806684379613671863178940019115414738169707720569759394192647384690811579006291037121798749582385139322243402285747136867723789325907512415875721164166616478088129460747332346767508085298751630145079497284233035758423425096343097782216459201509413614960374069639423302204722752354057286612950837997364223696575289142808197952379065271003973272207777077829382744781097524999927653717671366456612577403152415379639742119575353530937444998434147526753846572430939815516199307379576410075433875193452828802901145487606935344531928888953563271742248525663950834883887039308157769343785018327044
  | 2 => 98520417160238061038553228462278209641544025886868411629604589788766335904799009008658397289952177344673003153589191470208653503383090786369898929793277948131112041842405596691049904572184190952362767587586846444853426288971562101915425544553772633383968024419550311736857628163975082411386423311896142752305246487874324589736095981697760173050395670435296141067169578876575386945703818452728612316013019491074588196046710094939795681660146637426139902037160143683694142785118527015542825493183978543454079038207030106567903744641325282051532736781608966510979047067919010182372398808178787644941013664656343686787581074012383202091277626914042867077211373810867781844350937655081708777068164556164082519391199907728048789158339695907343242810987315737379712760660584838783967236953384046801255359246000101829009923279434905936393724966719337554730346233018084839479646985373280126980726825118998492377957739953182964060329325136027745428299833855598430644087973619109896589061614740003315190027121064035809848194341469524879729372822421638247878823154773622172203126216646749163371808224867637404286850458842003872884148335284642797909715582332519707273629088867884485117310396225597636685125018465310569856478962788095651969311559073785190884021900506867198679702233744497687934287956323432584376100650727347056541742960390788315953869646982556628157818996317761172539204114015124934790613496129733377885042463896649999273649117281304414173599296999366175054479448162477701
  | 3 => 75260036181310309246068013960265546040743879794591286106739231507861434922568856630504162937538497584084288319455949833827538770775526721038481395652248864874542844034144051203217522303578687073766489518200398720015351028213148031268900694525793335141474675591048649590057125795401666613360979440130857590181062337570444652137772799637087675814928632487311740931692821619679982804930603526936790453079995989461466510831020391980455123552812927727567797427167673344516503951316575379957708239787731318483203064459308880673655946095812367778260054871610893220232589492525694092980296645063845654475077464942762469757486037258978661348597192861133134596505742698939014843099137375299619197580518243156209070320513945717060420505853066053854333191376856730523124082496659162983643768308900677394880384431600547236712357350292277207683102063252812587392779801890855593323879968165963273669229773362203574003981291005359192545116701174939102792652091233378149669115202139294243594275554724404716339327734760820359980419700091660545895451647418633539962157005841279653257932222739680933053447016352431469814057296960110897282411870569602865125589139691758983960728222890542978180961093818420679935209410451158828696688518372271471735241493245320772320584647565217720330116133832291409872251868814240127017670585635594244961360548207455547582567776538168367529681563832035833892444772963418159726104883520060089799064245284835234586435795790740619380412095788120067528293532899443156
  | _ => 55712001285960557821289917431525302727794469231378624236312665227485255066180574902312327846573067983529600030431176161458190208938617612161129545070786948800612953320606979159540682460859279548817742941129130380201970953599997359646738947446887627574286646683940520949252802846843225558072618438280793181575293374892482287030113663210956632321530902247497284524580532446880122985584088777094497282632427788258344211516372624922045059062082065243673971908673752911916897041095814333126983992585457119673644864315144913667223371472008508571970329325400456182248764013556652616975140679239420603310545335946953832443242665223057643124731617159156560245420045830392296754521515898362260679767939549217029238522423014243346185752248542087531721298400525090012248560447926560014137981012076179955542503992579818632574110920527322096768905136011407750820075763469304427196623073834338971660458627992308536253226133130859048274380632717145482929953247143368834753516872318779637154927979227497450929119920547786409261368737154631401414896394522400726024679815704620195350458516012863499335368916424294191186071274723837970683111857827463964175040632260802757979840695680639832503852078648752240205848680069951789210018742327877724412350907745570591096476571592029808164988239057177397806384944006514122071694020317006872931105835170768171123960946038782109972005584026328081064204634945163673927522870739101919017671706964066457134509659263170794143650149535698005579527230167449604

def wt (i r : ℕ) : ℤ := (((packed i / 2^(28*r)) % 268435456 : ℕ) : ℤ) - 134217728
def scale (i : ℕ) : ℤ := if i = 2 ∨ i = 3 then 217063898 else 58
def mass (i : ℕ) : ℤ := if i = 2 ∨ i = 3 then -52394734 else if i = 0 then -18 else 24
def cert (i x : ℕ) : Prop :=
  mass i - 2 * (∑ r ∈ cells x, wt i r) = if x = 35*i then scale i else 0
instance (i x : ℕ) : Decidable (cert i x) := by unfold cert;infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma sum_wt : ∀ i : Fin 5, (∑ r ∈ range 175, wt i r) = mass i := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma identity_wt : ∀ i : Fin 5, ∀ x : Fin 175, cert i x := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma dense : ∀ r : Fin 175, wt 2 r.val ≠ 0 := by decide +kernel

def dual (j r : ℕ) := wt (j / 35) (rot (35 - j % 35) r)
lemma dual_sum {j : ℕ} (hj : j < 175) : (∑ r ∈ range 175, dual j r) = mass (j/35) := by
  let u := 35 - j % 35
  have h := sum_image (s := range 175) (f := wt (j/35)) (rot_inj u).injOn
  rw [rot_range] at h
  exact h.symm.trans (sum_wt ⟨j / 35,by omega⟩)

lemma dual_id {j x : ℕ} (hj : j < 175) (hx : x < 175) :
    (∑ r ∈ range 175, dual j r) - 2 * (∑ r ∈ col x, dual j r) =
      if x = j then scale (j / 35) else 0 := by
  let u := 35 - j % 35
  have h := sum_image (s := col x) (f := wt (j/35)) (rot_inj u).injOn
  rw [rot_col,col_eq_cells] at h
  have hj' : rot u j = 35 * (j/35) := by unfold u rot;omega
  have hc := identity_wt ⟨j / 35,by omega⟩ ⟨rot u x,rot_lt hx u⟩
  simp only [cert, ← hj', (rot_inj u).eq_iff] at hc
  rw [dual_sum hj, show (∑ r ∈ col x, dual j r) = ∑ r ∈ cells (rot u x), wt (j/35) r from h.symm]
  exact hc
end JX
end
end

section
noncomputable section
namespace JX
open Finset

def readD (d : ℕ → ℝ) (r : ℕ) := ∑ x ∈ D, if x ∈ row r then -d x else d x

lemma one_coord {j x : ℕ} (hj : j < 175) (hx : x ∈ D) (a : ℝ) :
    (∑ r ∈ range 175, (dual j r : ℝ) * (if x ∈ row r then -a else a)) =
      if x = j then (scale (j / 35) : ℝ) * a else 0 := by
  have hid : (∑ r ∈ range 175, (dual j r : ℝ)) - 2 * (∑ r ∈ col x, (dual j r : ℝ)) =
      if x = j then (scale (j / 35) : ℝ) else 0 := by
    exact_mod_cast dual_id hj (mem_range.mp (Dsub hx))
  have h (r : ℕ) : (dual j r : ℝ) * (if x ∈ row r then -a else a) =
      ((dual j r : ℝ) - 2 * (if hit x r then (dual j r : ℝ) else 0)) * a := by
    simp only [mem_row,hx,true_and]
    split <;> ring
  simp_rw [h]
  rw [← sum_mul,sum_sub_distrib,← mul_sum,← sum_filter]
  change ((∑ r ∈ range 175, (dual j r : ℝ)) - 2 * (∑ r ∈ col x, (dual j r : ℝ))) * a = _
  rw [hid,ite_mul,zero_mul]

lemma use_dual {j : ℕ} (hj : j < 175) (d : ℕ → ℝ) :
    (∑ r ∈ range 175, (dual j r : ℝ) * readD d r) =
      if j ∈ D then (scale (j/35) : ℝ) * d j else 0 := by
  simp only [readD,mul_sum]
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun x hx => one_coord hj hx (d x)) ?_
  rw [sum_ite_eq']

lemma unpuncture {e : ℕ} (he : e < 175) (d : ℕ → ℝ)
    (hd : ∀ r < 175, r ≠ e → readD d r = 0) : ∀ r < 175, readD d r = 0 := by
  have hz := use_dual (by decide : 70 < 175) d
  rw [ite_eq_right (by decide +kernel : 70 ∉ D),sum_eq_single_of_mem e (mem_range.mpr he)
    (fun r hr hr' => by rw [hd r (mem_range.mp hr) hr',mul_zero])] at hz
  have hn : (dual 70 e : ℝ) ≠ 0 := by
    exact_mod_cast dense ⟨rot (35 - 70 % 35) e,rot_lt he _⟩
  intro r hr
  rcases eq_or_ne r e with rfl | h
  · exact (mul_eq_zero.mp hz).resolve_left hn
  · exact hd r hr h

theorem rank_cut (hinj : Set.InjOn row (↑(range 175) : Set ℕ)) :
    ∀ E ∈ H, ∀ d : ℕ → ℝ, (∀ U ∈ H.erase E,
      (∑ x ∈ D, if x ∈ U then -d x else d x) = 0) → ∀ x ∈ D, d x = 0 := by
  intro E hE d hd x hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp hE
  have h0 : ∀ r < 175, readD d r = 0 := by
    refine unpuncture (mem_range.mp he) d ?_
    intro r hr hr'
    exact hd _ (mem_erase.mpr ⟨fun h => hr' (hinj (mem_range.mpr hr) he h),
      mem_image_of_mem row (mem_range.mpr hr)⟩)
  have h := use_dual (mem_range.mp (Dsub hx)) d
  rw [ite_eq_left hx,sum_eq_zero (fun r hr => by rw [h0 r (mem_range.mp hr),mul_zero])] at h
  have hp : (scale (x/35) : ℝ) ≠ 0 := by unfold scale;split <;> norm_num
  exact (mul_eq_zero.mp h.symm).resolve_left hp
end JX
end
end

section
namespace JX
open Finset

def p1 (r t : ℕ) : Prop :=
  (t % 35 = r % 35 ∧ (r/35 = 0 ∨ r/35 = 2)) ∨
  ((15+t) % 35 = r % 35 ∧ (r/35 = 0 ∨ r/35 = 3)) ∨
  ((16+t) % 35 = r % 35 ∧ (r/35 = 0 ∨ r/35 = 4))

def p4 (r t : ℕ) : Prop :=
  (t % 35 = r % 35 ∧ (r/35 = 0 ∨ r/35 = 3)) ∨
  ((15+t) % 35 = r % 35 ∧ (r/35 = 0 ∨ r/35 = 1)) ∨
  ((30+t) % 35 = r % 35 ∧ (r/35 = 0 ∨ r/35 = 4))

lemma probe1 (r t : ℕ) : 35+t % 35 ∈ row r ↔ p1 r t := by
  have hx : 35+t % 35 ∈ D := by simp [D]; omega
  rw [mem_row,and_iff_right hx,hit,
    show (35+t % 35)/35 = 1 by omega,show (35+t % 35) % 35 = t % 35 by omega]
  simp [seeds,p1,Nat.add_mod_mod,eq_comm]

lemma probe4 (r t : ℕ) : 140+t % 35 ∈ row r ↔ p4 r t := by
  have hx : 140+t % 35 ∈ D := by simp [D]; omega
  rw [mem_row,and_iff_right hx,hit,
    show (140+t % 35)/35 = 4 by omega,show (140+t % 35) % 35 = t % 35 by omega]
  simp [seeds,p4,Nat.add_mod_mod,eq_comm]

lemma occ1 {r : ℕ} (h : r < 175) : (∃ t, p1 r t) ↔ r/35 ≠ 1 := by
  constructor
  · rintro ⟨t,hp⟩
    unfold p1 at hp
    omega
  · intro h1
    by_cases h3 : r/35 = 3
    · exact ⟨r+20,Or.inr (Or.inl ⟨by omega,Or.inr h3⟩)⟩
    by_cases h4 : r/35 = 4
    · exact ⟨r+19,Or.inr (Or.inr ⟨by omega,Or.inr h4⟩)⟩
    exact ⟨r,Or.inl ⟨rfl,by omega⟩⟩

lemma occ4 {r : ℕ} (h : r < 175) : (∃ t, p4 r t) ↔ r/35 ≠ 2 := by
  constructor
  · rintro ⟨t,hp⟩
    unfold p4 at hp
    omega
  · intro h2
    by_cases h1 : r/35 = 1
    · exact ⟨r+20,Or.inr (Or.inl ⟨by omega,Or.inr h1⟩)⟩
    by_cases h4 : r/35 = 4
    · exact ⟨r+5,Or.inr (Or.inr ⟨by omega,Or.inr h4⟩)⟩
    exact ⟨r,Or.inl ⟨rfl,by omega⟩⟩

lemma zero_code {r s : ℕ} (hr : r/35 = 0) (he : ∀ t, p1 r t ↔ p1 s t) : r=s := by
  have h1 := (he r).mp (Or.inl ⟨rfl,Or.inl hr⟩)
  have h2 := (he (r+20)).mp (Or.inr (Or.inl ⟨by omega,Or.inl hr⟩))
  unfold p1 at h1 h2
  omega
end JX
end

section
namespace JX
open Finset

private lemma row_inj {r s : ℕ} (hr : r < 175) (hs : s < 175) (e : row r = row s) : r=s := by
  have h1 (t : ℕ) : p1 r t ↔ p1 s t := by rw [← probe1,← probe1,e]
  have h4 (t : ℕ) : p4 r t ↔ p4 s t := by rw [← probe4,← probe4,e]
  by_cases r0 : r/35 = 0
  · exact zero_code r0 h1
  by_cases s0 : s/35 = 0
  · exact (zero_code s0 (fun t => (h1 t).symm)).symm
  have hq1 : r/35 ≠ 1 ↔ s/35 ≠ 1 :=
    (occ1 hr).symm.trans ((exists_congr h1).trans (occ1 hs))
  have hq2 : r/35 ≠ 2 ↔ s/35 ≠ 2 :=
    (occ4 hr).symm.trans ((exists_congr h4).trans (occ4 hs))
  by_cases r1 : r/35 = 1
  · have h := (h4 (r+20)).mp (Or.inr (Or.inl ⟨by omega,Or.inr r1⟩))
    unfold p4 at h
    omega
  by_cases r2 : r/35 = 2
  · have h := (h1 r).mp (Or.inl ⟨rfl,Or.inr r2⟩)
    unfold p1 at h
    omega
  by_cases r3 : r/35 = 3
  · have h := (h1 (r+20)).mp (Or.inr (Or.inl ⟨by omega,Or.inr r3⟩))
    have g := (h4 r).mp (Or.inl ⟨rfl,Or.inr r3⟩)
    unfold p1 at h
    unfold p4 at g
    omega
  · have r4 : r/35 = 4 := by omega
    have h := (h1 (r+19)).mp (Or.inr (Or.inr ⟨by omega,Or.inr r4⟩))
    have g := (h4 (r+5)).mp (Or.inr (Or.inr ⟨by omega,Or.inr r4⟩))
    unfold p1 at h
    unfold p4 at g
    omega

theorem shape : Set.InjOn row (↑(Finset.range 175) : Set ℕ) ∧ ∅ ∉ H := by
  constructor
  · intro r hr s hs e
    exact row_inj (mem_range.mp hr) (mem_range.mp hs) e
  · intro h
    obtain ⟨r,hr,he⟩ := mem_image.mp h
    by_cases h1 : r/35 = 1
    · obtain ⟨t,ht⟩ := (occ4 (mem_range.mp hr)).mpr (by omega)
      have hm := (probe4 r t).mpr ht
      rw [he] at hm
      exact notMem_empty _ hm
    · obtain ⟨t,ht⟩ := (occ1 (mem_range.mp hr)).mpr h1
      have hm := (probe1 r t).mpr ht
      rw [he] at hm
      exact notMem_empty _ hm
end JX
end

section
namespace JX
open Finset

private lemma trace_seed (r : ℕ) :
    (hit 35 r → r % 35 = 0 ∨ r % 35 = 15 ∨ r % 35 = 16) ∧
    (hit 38 r → r % 35 = 3 ∨ r % 35 = 18 ∨ r % 35 = 19) ∧
    (hit 41 r → r % 35 = 6 ∨ r % 35 = 21 ∨ r % 35 = 22) := by
  norm_num [hit,seeds]
  grind

lemma gap_pair (i j : ℕ) : ∃ x ∈ D, x ∉ row i ∪ row j := by
  have hi := trace_seed i
  have hj := trace_seed j
  by_contra! he
  have h1 := he 35 (by decide)
  have h2 := he 38 (by decide)
  have h3 := he 41 (by decide)
  simp only [mem_union,mem_row] at h1 h2 h3
  grind

lemma pair_meet {m : ℕ → ℝ} (hm : ∀ x ∈ D, 0 < m x) {i j : ℕ}
    (hi : 2 * (∑ x ∈ row i, m x) = ∑ x ∈ D, m x)
    (hj : 2 * (∑ x ∈ row j, m x) = ∑ x ∈ D, m x) :
    ∃ x, hit x i ∧ hit x j := by
  have h : ¬Disjoint (row i) (row j) := by
    intro hd
    obtain ⟨z,hz,hz'⟩ := gap_pair i j
    have hs : row i ∪ row j ⊆ D :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have hp : 0 < ∑ x ∈ D \ (row i ∪ row j), m x :=
      sum_pos (fun x hx => hm x (mem_sdiff.mp hx).1) ⟨z,mem_sdiff.mpr ⟨hz,hz'⟩⟩
    have hu := sum_sdiff (f:=m) hs
    rw [sum_union hd] at hu
    linarith
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
  exact ⟨x, (mem_row x i |>.mp hx).2, (mem_row x j |>.mp hy).2⟩

end JX
end

section
namespace JX
open Finset

private lemma seed_mod7 (k : ℕ) :
    ∀ a ∈ seeds k, ∀ b ∈ seeds k,
      a.1 % 7 ≤ 2 ∧ b.1 % 7 ≤ 2 ∧ (a.1 % 7 = b.1 % 7 → a.1 = b.1) := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | n+4 => change ∀ a ∈ seeds 4, ∀ b ∈ seeds 4, _; decide

lemma overlap_mod7 {i j x : ℕ} (hi : i < 35) (hj : j < 35)
    (hx : hit x i) (hy : hit x j) :
    (i % 7 = j % 7 → i = j) ∧ (i+3) % 7 ≠ j % 7 := by
  obtain ⟨a,ha,h1,_⟩ := hx
  obtain ⟨b,hb,h2,_⟩ := hy
  rw [Nat.mod_eq_of_lt hi] at h1
  rw [Nat.mod_eq_of_lt hj] at h2
  obtain ⟨h3,h4,h5⟩ := seed_mod7 _ a ha b hb
  have e1 : (a.1 % 7 + x % 7) % 7 = i % 7 := by
    rw [← h1, Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 35),
      Nat.add_mod a.1 (x % 35), Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 35)]
  have e2 : (b.1 % 7 + x % 7) % 7 = j % 7 := by
    rw [← h2, Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 35),
      Nat.add_mod b.1 (x % 35), Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 35)]
  constructor
  · intro he
    have h6 : a.1 % 7 = b.1 % 7 := by omega
    rw [← h1,← h2,h5 h6]
  · omega

end JX
end

section
namespace JX
open Finset

-- Half-mass parent rows must pairwise overlap. The residues of their indices
-- and the same residues translated by three would be disjoint sets of size four.
theorem nofour : ¬ ∃ W ∈ (Finset.range 35).powerset, W.card = 4 ∧
    ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
      ∀ i ∈ W, 2 * (∑ x ∈ row i, m x) = ∑ x ∈ D, m x := by
  rintro ⟨W,hW,h4,m,hm,h⟩
  have hlt (i : ℕ) (hi : i ∈ W) : i < 35 := mem_range.mp (mem_powerset.mp hW hi)
  have hor (i : ℕ) (hi : i ∈ W) (j : ℕ) (hj : j ∈ W) :
      (i % 7 = j % 7 → i = j) ∧ (i+3) % 7 ≠ j % 7 := by
    obtain ⟨x,hx,hy⟩ := pair_meet hm (h i hi) (h j hj)
    exact overlap_mod7 (hlt i hi) (hlt j hj) hx hy
  let P := W.image fun i => (i+3) % 7
  let Q := W.image fun i => i % 7
  have hp : P.card = W.card := by
    apply card_image_of_injOn
    intro i hi j hj hij
    change (i+3) % 7 = (j+3) % 7 at hij
    exact (hor i hi j hj).1 (by omega)
  have hq : Q.card = W.card :=
    card_image_of_injOn fun i hi j hj => (hor i hi j hj).1
  have hd : Disjoint P Q := by
    rw [disjoint_left]
    intro y h1 h2
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h1
    obtain ⟨j,hj,he⟩ := mem_image.mp h2
    exact (hor i hi j hj).2 he.symm
  have hs : P ∪ Q ⊆ range 7 := by
    intro y hy
    rcases mem_union.mp hy with hy|hy
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (Nat.mod_lt _ (by decide))
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (Nat.mod_lt _ (by decide))
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd,hp,hq,h4,card_range] at hc
  omega

end JX
end

section
open Finset
theorem Conjectures.TriangleLogSaving.Jx05 : (open scoped Classical in
let test3 := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card
let G := Finset.range 35
let slots := Finset.range 5
∃ seeds : ℕ → Finset (ℕ × ℕ), ∃ D : Finset ℕ,
  (∀ i ∈ slots, (seeds i).card = 3 ∧ (seeds i).image Prod.fst ⊆ G ∧
    ((seeds i).image Prod.fst).card = 3 ∧ (seeds i).image Prod.snd ⊆ slots ∧
    (i = 0 → (seeds i).image Prod.snd = {0,1,2}) ∧
    (i ≠ 0 → 0 ∉ (seeds i).image Prod.snd)) ∧
  D ⊆ Finset.range 175 ∧ D.card = 171 ∧
  let row := fun r : ℕ => D.filter fun x =>
    ∃ e ∈ seeds (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)
  let H := (Finset.range 175).image row
  H.card = 175 ∧ ∅ ∉ H ∧ test3 D H ∧
  (∀ E ∈ H, ∀ d : ℕ → ℝ, (∀ U ∈ H.erase E,
    (∑ x ∈ D, if x ∈ U then -d x else d x) = 0) → ∀ x ∈ D, d x = 0) ∧
  ¬ ∃ W ∈ G.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
    ∀ i ∈ W, 2 * (∑ x ∈ row i, m x) = ∑ x ∈ D, m x) := by
  classical
  intro test3 G slots
  refine ⟨JX.seeds,JX.D,?_,JX.Dsub,by decide +kernel,?_⟩
  · unfold G slots
    decide +kernel
  intro row H
  obtain ⟨hi,hn⟩ := JX.shape
  have he : row = JX.row := by
    ext r x
    simp [row,JX.row,JX.hit]
  have he' : H = JX.H := by unfold H;rw [he];rfl
  rw [he',he]
  refine ⟨?_,hn,JX.test_three hi,JX.rank_cut hi,JX.nofour⟩
  rw [JX.H,card_image_of_injOn hi,card_range]
end
