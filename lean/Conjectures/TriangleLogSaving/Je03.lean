import Mathlib
import Conjectures.TriangleLogSaving.By13

/- Use the three partitions certified in By13 by carl-joseph-lee.
   The difference d and sum m of the signals polarize each observation.
   If the totals differ, nonzero surviving base readings concentrate on
   a triangle of pairwise intersecting cells. Four linear identities for
   the colours exclude every such triangle, even with one free erasure.
   For equal totals the rectangle-free projections prevent a split in
   an intact base partition. A single inactive colour then distinguishes
   the only two cells that could still carry a nonzero difference. -/

section
noncomputable section
namespace JC
open Finset PhaseRows

abbrev Pt := Fin 171
def D := range 171
def rel : ℕ := 1947006162945369443858205634890126033527866820221024
def tape : ℕ := 28909130065363589940378769380178242605963801500926375613279547741418311631938536238484260256027709690487399551283567147631629599043244397044646018938410129130422655221269790849745482387284177593992302011068400732346266456358572011624251469484379390577978019585792297794639172766306851433070970475199572450327100560581036369836931443663009823367666850489308542227658522616775960384338823771191503617273436925122836687897686165554685600295902662276055705833424102417353514153707000572002419421512369303731723071612667607976469312121512504160129159566222391732301699881804105496446245435927708787532072497141480383066235272006951654883818677244287573591876463442064544908689820725566321042813635790525023862872384984365209477469437552654082761542477326312394415300299280180614928859466523451196042438867661999573601358591046384559313589118685010791612177482690644788289325223573316624396764286956961629049078217186946810653386496001580964013947879229216984358693247100468101063043582858396585539198682652298622385859279541183047032969598932969369527645500652730495078761210960920143389025359258407414598973709643983404715123951543338266742966989763628411500861998516474815607682134607238429772363992932177672668267064324983964187801249230449871069150028
def palette : ℕ := 7922698951187365427906264538397875280285811307519989030984959713236994608607843884172669261073012799720
def data0 : ℕ := 554333729536910374896651600424781244722433089083981353231628301768414130389751506012522280723595481399385099687541315575605902945079423501850345861047572190401195684638552541743081821725449950210227123814684107466518783509597620821975160106576104748871975725622990464943935581454490809452653439406858902510321096348275027446542112595760514364699785678742981412437545297480086439343092889535014033632172892231703
def data1 : ℕ := 2677825699184636312830309663694159282016903522626748947453677891714546819048798970657914654656068150455326166671279658203037801463985838890531043097508121402231449579214783981913907480928550123471665097555689403941362981340991227310371281604504257688355331050231441384489379638677699956098158404011797331175873489420743906360025501870571719046320700465583201364042545154500996223903944667743866476855251915262543
def data2 : ℕ := 3610529778537563418326653020366433184053531240193007990489055197736946330108897070775406286210916975609787815942217640743517895865354918313150623855581411000820431989070678211915051179313630060267497832826749367259073313821325383842250002652023944380931088322609836628291193599463776126445805675539692779686283612232625534659088018724570425359512493735391113443977054653482187420430974359224598451201465946309531
def S := D.filter fun x => (rel / 2^x) % 2 = 1
def cell (i : ℕ) := D.filter fun x =>
  ∃ j ∈ range 3, (tape / 2^(24*i + 8*j)) % 256 = x+1
def group (i : ℕ) := D.filter fun x => (palette / 2^(2*x)) % 4 = i
def base := (range 173).image cell
def H := base ∪ (range 4).image group
def row (r : ℕ) := if r < 173 then cell r else group (r-173)
def block (g : ℕ) : Finset ℕ :=
  if g = 0 then range 57 else if g = 1 then Ico 57 115 else if g = 2 then Ico 115 173 else Ico 173 177
def grp (r : ℕ) := if r < 57 then 0 else if r < 115 then 1 else if r < 173 then 2 else 3
def line (g : ℕ) (x : Pt) : ℕ :=
  if g = 0 then data0 / 2^(8*x.val) % 256 else
  if g = 1 then data1 / 2^(8*x.val) % 256 else
  if g = 2 then data2 / 2^(8*x.val) % 256 else
  173 + palette / 2^(2*x.val) % 4
def tot (d : Pt → ℝ) := ∑ i, d i
def reading (d : Pt → ℝ) (r : ℕ) := tot d - 2 * fiber (line (grp r)) d r
def agree (e : ℕ) (d m : Pt → ℝ) : Prop :=
  ∀ r < 177, r ≠ e → reading d r = 0 ∨ reading m r = 0
def pos (d m : Pt → ℝ) : Prop :=
  (∀ i, 0 ≤ m i) ∧ (∀ i, d i ≠ 0 → 0 < m i) ∧ 3 ≤ (univ.filter (fun i => 0 < m i)).card
lemma line_mem (g : ℕ) (x : Pt) : line g x ∈ block g := by
  have : ∀ g : Fin 4, ∀ x : Pt, line g x ∈ block g := by decide +kernel
  by_cases h : g < 4
  · exact this ⟨g,h⟩ x
  simp only [line,block,ite_eq_right (show g ≠ 0 by omega),ite_eq_right (show g ≠ 1 by omega),
    ite_eq_right (show g ≠ 2 by omega),mem_Ico]; omega
lemma block_iff {g r : ℕ} (hg : g < 4) : r ∈ block g ↔ r < 177 ∧ grp r = g := by
  unfold block grp
  split_ifs <;> simp only [mem_range,mem_Ico] <;> omega
lemma grp_lt (r : ℕ) : grp r < 4 := by unfold grp;split_ifs <;> omega
end JC
end
end

section
noncomputable section
namespace JC
open Finset PhaseRows

/- Linear forms expressing each colour sum in terms of the 173 base sums.
   Each coefficient uses 29 bits with a fixed bias, least significant first. -/
def colourData (z : ℕ) : ℕ :=
  if z = 173 then 10581092497159606259303376007611082772677584052291684813216845802589707584360751331597218339969397342908051398005018320335736757868268685237201750907539201919438540244837498512758232696331930474372121446612607769051932087422967879788383452391532187940732018265268216200044521077768184187387281989620337474431750839990963352592120968123081383474752765878535609482212311117140476515693114293705654843881303947754325564617233202773237633733117084203083776660035749039430628458437468606319829848609900183827061854019034521153114792873738590600622381862748576350304092267990458415989308169779404465942282980815123319714241807298620093055577814478887709851224863487222711023048642397340392431906593335977630249389322527368669340740612938787657539236150784115307634741407740339845831317813619523184705971410712132931047837201687925894760613245289973136498435520453460229161846870544592591804349568752240542041005261904832481539863955474704140699831198536752033100664262541714054620651825465561039591291086697521746165793250866548535593947342175070454030144249659595720647748342774792480535682717946795466116480530315959316069777267058530505093533555819970743375942497440238589630173288086285400006160409871732497952623969098473130481622106687763967396455605511610442086260834213115653251543036725573369188559039106585464062938243126452139375481581379734694154739151431940404328022037255717324242856203033071178137522748814273516425590645725246909102921436589825279618666845153125588709577269310897640420999177818976534 else
  if z = 174 then 9974164037338319890989770802424161327590899380013823478327905366589637067653343346603037125491722368101981754458644520376382827459022899693174872403999207162340712438527512466509976241618922615647993764690566113891201776423478066294037949129591622796036116456334996788850593299265785385571634256607433605154372854415637929081818735350528057315246454983175789738610748193071187900192603675945130604303379756788412411836671728502763116823066062016529942694041593804050860830058454793125222177465427228271947295828239518387450781051497951816376284809432335863620867523746203497607272003921909893029717350520948069531979450147540537153931601609567272850850027081739239707194899280378255763134560518212284287359991897015727823117370310946144940230561225371240644865014435137056439557516962346439316374640239743727947785592077669204721805491962170966481175002837854673744697624471718395844068836471477090449639053432240984769207649736472413374128009717126205100768386688720749554316495742212930261104467642215693904313200205532569291172854453458758968479993082976912516176191520226039385674325572041240380262144813772449056731725446466770927497705053921347211047525277932313509773335297573578497112850917070669153238219853154775341514088432891645179603933277250411271639407912656895334038902509201119610212077521173905152579335494169895998765801412590241056763047008736333490318902758189360347979400806472562692949588519232080097654061755303668289180951668643014136155336052417618400553562414830599056682878843704236 else
  if z = 175 then 6181311863841571944318261599944827877111065882990975116601223736960227439035706608974272690878567305993646569765424497102146192031800953703812521589018764785461274152096988075420601548273088719701451553416568282087425083042642634256737222668568688241611277275891559335465627392340433074187278331391909734954307840090771251588210165720625356851974097766373505560280831084262761670712144384431533243154533296171697796005192280447949375401525847053708378130435103877762286436050422364212875930069290680902185050593538152593141544573034009606919068214690748080400203691510263282229507411715287141490316962855921356210127441644212334271014551661145091574752737479344820601838966777634683994260599779735769291261841177379393729635055951151642728208175683924815469621051938354075429467833132254615101605900287129260346726654972653159874257189589108213090788514799903105589121387511056469908354308484852688214286500118092264012575970612780712653939796723305171982008403155254960343554861906992477781527917810471169715424582251582150438180245413038840084689173838924043768015839328235085748041804223475956778065417456017912657607047698872859965452493762990450603933804796358435545344393378049506729853360623806972435634606560117705000596114990733024041458904857998112470021016134277708965565564479738030821336316492809792551714029950247434619045037788601498891791968161460046326629430475482599231412218079073764808782212695110170538361836014916679010203346140048753590011796135927847682122410669221259902824968289347312 else
  10290407437944388737547552295147498575604251888673346380051592604504210640225444782177791947322879591731124933332808247439625156482854211323057659726175018345114370384354662778935884319811682161719171401413771349071756545080996859755608138792000071530287130060438905535426436554608653200868078404345281773828273216448422697636058178202239087471299878323534493829260848664825972161733842529233348660963278416109461343259360448113015939998335290728257285507637316119969827410738034826583336336175069597166625717545543255705468889488497399151014568615791976919345214452699604385962891802582023983993621133641124841011680653614752782672654344427757107339175860423052878264927020644136034305835412980731239434347621309305802356107539221127634675215577518243221649847517535559179137413671875541282800514911772079024137408300326730815356247231557959141868678509763130220005061207540381720348748780815169130347860004853131206176808655880419829580707242075973604635891832305940430063387249464506974747828525532598045787981547618420119438210949804193493366269643719341047955030255485163150816940545118956642137457950565318607870052007654300660999894461675438332617046549083095111473151824476809326603944010302840575293914837756939034046997448660165593848323586802068995450952803503755887859830675165718101769425625526004844606100157352021194403929547567855332386245376673942038990585126937323554175316130131483027407517181893817572537813773241916007151340987446057814834786515580381865553799977491190132586062351697892464

def coeff (z r : ℕ) : ℤ := (((colourData z / 2^(29*r)) % 536870912 : ℕ) : ℤ) - 268435456
def denom : ℤ := 5849122
def csum (z : ℕ) : ℤ :=
  if z = 173 then 57968680 else if z = 174 then 141229130 else if z = 175 then 47580052 else 86622092

def mainTerm (a b c z : ℕ) : ℤ :=
  55 * coeff z a + 56 * coeff z b + 56 * coeff z c - csum z + denom
def sel (a b c e : ℕ) := if e < 57 then a else if e < 115 then b else c
def delta (a b c e z : ℕ) : ℤ := coeff z e - coeff z (sel a b c e)

def abc (j g : ℕ) : ℕ :=
  if h : j < 171 then line g ⟨j,h⟩ else if j = 171 then
    if g = 0 then 18 else if g = 1 then 105 else 118
  else if g = 0 then 52 else if g = 1 then 102 else 147

lemma recover_col : ∀ z ∈ block 3, ∀ x : Pt,
    coeff z (line 0 x) + coeff z (line 1 x) + coeff z (line 2 x) =
      if line 3 x = z then denom else 0 := by decide +kernel

set_option maxRecDepth 10000 in
lemma recover_sum : ∀ z ∈ block 3, (∑ r ∈ range 173, coeff z r) = csum z := by
  decide +kernel

def checks (a b c e z : ℕ) :=
  decide (mainTerm a b c z * delta a b c e (z+1) ≠ mainTerm a b c (z+1) * delta a b c e z)

def checkrow (j : ℕ) :=
  let a := abc j 0
  let b := abc j 1
  let c := abc j 2
  (List.range 173).all fun e =>
    e == sel a b c e || (checks a b c e 173 && checks a b c e 175)

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 10000 in
lemma verify_rows : (List.range 173).all checkrow = true := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma nonzero_main : ∀ j ∈ range 173, ∀ z ∈ block 3,
    mainTerm (abc j 0) (abc j 1) (abc j 2) z ≠ 0 := by decide +kernel
end JC
end
end

section
noncomputable section
namespace JC
open Finset PhaseRows

lemma base_split (f : ℕ → ℝ) : ∑ r ∈ range 173, f r =
    (∑ r ∈ block 0, f r) + (∑ r ∈ block 1, f r) + ∑ r ∈ block 2, f r := by
  have h : range 173 = (block 0 ∪ block 1) ∪ block 2 := by
    ext r;simp [block];omega
  have h1 : Disjoint (block 0) (block 1) := by
    rw [disjoint_left];simp [block];omega
  have h2 : Disjoint (block 0 ∪ block 1) (block 2) := by
    rw [disjoint_left];simp [block];omega
  rw [h,sum_union h2,sum_union h1]

lemma sum_reading (d : Pt → ℝ) {g : ℕ} (hg : g < 4) :
    (∑ r ∈ block g, reading d r) = ((block g).card - 2 : ℝ) * tot d := by
  have hh : ∑ r ∈ block g, fiber (line g) d r = tot d := by
    simp only [fiber,← sum_filter,tot]
    exact sum_fiberwise_of_maps_to (g := line g) (fun x _ => line_mem g x) d
  have he : ∑ r ∈ block g, reading d r = ∑ r ∈ block g, (tot d - 2 * fiber (line g) d r) := by
    refine sum_congr rfl fun r hr => ?_
    rw [reading,((block_iff hg).mp hr).2]
  rw [he,sum_sub_distrib,← mul_sum,hh,sum_const,nsmul_eq_mul,sub_mul]

lemma fiber_weight (d : Pt → ℝ) {g : ℕ} (hg : g < 4) (w : ℕ → ℝ) :
    ∑ r ∈ block g, w r * fiber (line (grp r)) d r = ∑ x, w (line g x) * d x := by
  rw [← sum_fiberwise_of_maps_to (g:=line g) (t:=block g) (fun x _ => line_mem g x)]
  refine sum_congr rfl fun r hr => ?_
  rw [((block_iff hg).mp hr).2,fiber,← sum_filter,mul_sum]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

lemma coeff_identity (d : Pt → ℝ) {z : ℕ} (hz : z ∈ block 3) :
    ∑ r ∈ range 173, (coeff z r : ℝ) * reading d r =
      ((csum z : ℝ) - denom)*tot d + (denom : ℝ)*reading d z := by
  have hs : ∑ r ∈ range 173, (coeff z r : ℝ) = (csum z : ℝ) := by
    exact_mod_cast recover_sum z hz
  have hr : ∑ r ∈ range 173, (coeff z r : ℝ) * fiber (line (grp r)) d r =
      (denom : ℝ) * fiber (line 3) d z := by
    rw [base_split,fiber_weight _ (by decide : 0 < 4),fiber_weight _ (by decide : 1 < 4),
        fiber_weight _ (by decide : 2 < 4),← sum_add_distrib,← sum_add_distrib,fiber,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have hc : (coeff z (line 0 x) : ℝ) + coeff z (line 1 x) + coeff z (line 2 x) =
        if line 3 x = z then (denom : ℝ) else 0 := by exact_mod_cast recover_col z hz x
    rw [← add_mul,← add_mul,hc]
    split <;> ring
  have hu (r : ℕ) : (coeff z r : ℝ)*reading d r =
      coeff z r * tot d - 2*((coeff z r : ℝ)*fiber (line (grp r)) d r) := by unfold reading;ring
  simp_rw [hu]
  rw [sum_sub_distrib,← sum_mul,hs,← mul_sum,hr,reading,((block_iff (by decide : 3 < 4)).mp hz).2]
  ring
end JC
end
end

section
noncomputable section
namespace JC
open Finset

lemma shift_one {a e g : ℕ} (d : Pt → ℝ) (z : ℕ) (hg : g < 4)
    (hs : ∀ r ∈ block g, r ≠ e → r ≠ a → reading d r = 0) :
    (∑ r ∈ block g, (coeff z r : ℝ) * reading d r) =
    (coeff z a : ℝ) * (((block g).card : ℝ) - 2) * tot d +
      (if e ∈ block g then ((coeff z e : ℝ) - coeff z a) * reading d e else 0) := by
  have h (r : ℕ) (hr : r ∈ block g) : (coeff z r : ℝ) * reading d r =
      (coeff z a : ℝ) * reading d r +
        (if e = r then ((coeff z e : ℝ) - coeff z a)*reading d e else 0) := by
    by_cases he : e = r
    · rw [ite_eq_left he,he];ring
    rw [ite_eq_right he,add_zero]
    by_cases hx : r = a
    · rw [hx]
    · rw [hs r hr (Ne.symm he) hx,mul_zero,mul_zero]
  rw [sum_congr rfl h,sum_add_distrib,← mul_sum,sum_reading d hg,sum_ite_eq,mul_assoc]

lemma shift_all {a b c e : ℕ} (d : Pt → ℝ) (ha : a ∈ block 0)
    (hb : b ∈ block 1) (hc : c ∈ block 2)
    (hs : ∀ r < 173, r ≠ e → r ≠ a → r ≠ b → r ≠ c → reading d r = 0)
    {z : ℕ} (hz : z ∈ block 3) (hr : reading d z = 0) :
    (mainTerm a b c z : ℝ)*tot d + (delta a b c e z : ℝ) *
      (if e < 173 then reading d e else 0) = 0 := by
  have h := coeff_identity d hz
  simp [block] at ha hb hc
  have h0 : ∀ r ∈ block 0, r ≠ e → r ≠ a → reading d r = 0 := by
    intro r h0 h1 h2; simp [block] at h0; exact hs _ (by omega) h1 h2 (by omega) (by omega)
  have h1 : ∀ r ∈ block 1, r ≠ e → r ≠ b → reading d r = 0 := by
    intro r h0 h1 h2; simp [block] at h0; exact hs _ (by omega) h1 (by omega) h2 (by omega)
  have h2 : ∀ r ∈ block 2, r ≠ e → r ≠ c → reading d r = 0 := by
    intro r h0 h1 h2; simp [block] at h0; exact hs _ (by omega) h1 (by omega) (by omega) h2
  rw [base_split,shift_one d z (by decide : 0 < 4) h0,shift_one d z (by decide : 1 < 4) h1,
      shift_one d z (by decide : 2 < 4) h2,hr] at h
  norm_num [block] at h
  unfold mainTerm delta sel
  push_cast
  rcases lt_or_ge e 57 with he|he
  · simp [he,show ¬57 ≤ e by omega,show ¬115 ≤ e by omega,show e < 173 by omega] at h ⊢
    linear_combination h
  rcases lt_or_ge e 115 with he'|he'
  · simp [he,he',show ¬e < 57 by omega,show ¬115 ≤ e by omega,show e < 173 by omega] at h ⊢
    linear_combination h
  rcases lt_or_ge e 173 with hf|hf
  · simp [he',hf,show ¬e < 57 by omega,show ¬e < 115 by omega] at h ⊢
    linear_combination h
  · simp [show ¬e < 57 by omega,show ¬e < 115 by omega,show ¬e < 173 by omega] at h ⊢
    rw [← mul_eq_zero]
    linear_combination h
end JC
end
end

section
namespace JC
open Finset

def token (r j : ℕ) := tape / 2^(24*r + 8*j) % 256
def decodePt (v : ℕ) : Pt := ⟨(v-1) % 171,Nat.mod_lt _ (by decide)⟩
def short (r : ℕ) := (((range 3).image (token r)).erase 0).image Nat.pred

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma data_to_line : ∀ r : Fin 173, ∀ j : Fin 3,
    token r j ≠ 0 → token r j ≤ 171 ∧ line (grp r) (decodePt (token r j)) = r := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma line_to_data : ∀ x : Pt, ∀ g : Fin 3, ∃ j : Fin 3, token (line g x) j = x.val + 1 := by
  decide +kernel

def markerA (r : ℕ) : Pt :=
  if r < 173 then decodePt (token r 0) else if r = 173 then 0 else if r = 174 then 10
    else if r = 175 then 1 else 3
def markerB (r : ℕ) : Pt :=
  if r < 173 then decodePt (token r 1) else if r = 173 then 4 else if r = 174 then 12
    else if r = 175 then 2 else 6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma markers : ∀ r : Fin 177, line (grp r) (markerA r) = r ∧ line (grp r) (markerB r) = r ∧
    ∀ g : Fin 4, line g (markerA r) = line g (markerB r) → line g (markerA r) = r := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma short_even : ∀ i : Fin 173, ((short i).filter (fun x => (rel / 2^x) % 2 = 1)).card % 2 = 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma group_even : ∀ i : Fin 4, ((group i).filter (fun x => (rel / 2^x) % 2 = 1)).card % 2 = 0 := by
  decide +kernel

end JC
end

section
noncomputable section
namespace JC
open Finset

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
lemma columns_injective : ∀ z ∈ block 3, ∀ g ∈ range 3,
    ((block g).image (coeff z)).card = (block g).card := by decide +kernel

def other (x : Pt) (g : ℕ) (i : Fin 3) : Pt := decodePt (token (line g x) i)

lemma match_other (x y : Pt) (g : ℕ) (hg : g < 3) (he : line g x = line g y) :
    ∃ i : Fin 3, other x g i = y := by
  obtain ⟨i,hi⟩ := line_to_data y ⟨g,hg⟩
  change token (line g y) i = y.val+1 at hi
  refine ⟨i,?_⟩
  unfold other;rw [he,hi]
  apply Fin.ext; simp [decodePt,Nat.mod_eq_of_lt y.isLt]

set_option maxHeartbeats 8000000 in
lemma triples_checked : ∀ x : Pt, ∀ i j : Fin 3,
    let y := other x 0 i
    let z := other x 1 j
    line 0 x = line 0 y → line 1 x = line 1 z → line 2 y = line 2 z →
    line 2 y = line 2 x ∨
    (line 0 x = 18 ∧ line 1 x = 105 ∧ line 2 y = 118) ∨
    (line 0 x = 52 ∧ line 1 x = 102 ∧ line 2 y = 147) := by decide +kernel

lemma list_triples {a b c : ℕ}
    (hab : ∃ x, line 0 x = a ∧ line 1 x = b)
    (hac : ∃ x, line 0 x = a ∧ line 2 x = c)
    (hbc : ∃ x, line 1 x = b ∧ line 2 x = c) :
    ∃ t ∈ range 173, a = abc t 0 ∧ b = abc t 1 ∧ c = abc t 2 := by
  obtain ⟨x,rfl,rfl⟩ := hab
  obtain ⟨y,h0,rfl⟩ := hac
  obtain ⟨z,h1,h2⟩ := hbc
  obtain ⟨i,rfl⟩ := match_other x y 0 (by decide) h0.symm
  obtain ⟨j,rfl⟩ := match_other x z 1 (by decide) h1.symm
  rcases triples_checked x i j h0.symm h1.symm h2.symm with h|h|h
  · refine ⟨x.val,mem_range.mpr (by omega),?_⟩
    simp [abc,x.isLt,h]
  · exact ⟨171,by decide,h⟩
  · exact ⟨172,by decide,h⟩
end JC
end
end

section
noncomputable section
namespace JC
open PhaseRows Finset
namespace Conc

def hot (e : ℕ) (d : Pt → ℝ) (g r : ℕ) :=
  r ∈ block g ∧ r ≠ e ∧ reading d r ≠ 0

variable {e : ℕ} {d m : Pt → ℝ}

lemma hot.half {g r : ℕ} (h : hot e d g r) (hg : g < 4) (ha : agree e d m) :
    2 * fiber (line g) m r = tot m := by
  obtain ⟨hr,hgr⟩ := (block_iff hg).mp h.1
  have hz := (ha r hr h.2.1).resolve_left h.2.2
  rw [reading,hgr] at hz
  exact (sub_eq_zero.mp hz).symm

lemma full {g : ℕ} (hg : g < 4) (hge : grp e ≠ g) (ht : tot d ≠ 0) :
    ∃ r, hot e d g r := by
  by_contra hn
  have h0 (r : ℕ) (hr : r ∈ block g) : 2 * fiber (line g) d r = tot d := by
    have hgr := ((block_iff hg).mp hr).2
    have hne : r ≠ e := by intro h; exact hge (h ▸ hgr)
    have hz : reading d r = 0 := by
      by_contra h
      exact hn ⟨r,hr,hne,h⟩
    rw [reading,hgr] at hz
    exact (sub_eq_zero.mp hz).symm
  have hsum : (∑ r ∈ block g, fiber (line g) d r) = tot d := by
    simp only [fiber,← sum_filter,tot]
    exact sum_fiberwise_of_maps_to (g:=line g) (fun x _ => line_mem g x) d
  have heq := sum_congr (s₁:=block g) rfl h0
  rw [← mul_sum,hsum,sum_const,nsmul_eq_mul] at heq
  have hc : 2 < (block g).card := by interval_cases g <;> decide
  have hc' : (2:ℝ) < (block g).card := by exact_mod_cast hc
  exact hc'.ne (mul_right_cancel₀ ht heq)

def supp (m : Pt → ℝ) := univ.filter fun x => 0 < m x

set_option maxRecDepth 6000 in
lemma cover (hp : pos d m) (ha : agree e d m) (ht : tot d ≠ 0) {g : ℕ} (hg : g < 4) :
    block g ⊆ insert e ((supp m).image (line g)) := by
  have hmp : 0 < tot m := by
    unfold tot
    have hne : ∃ x, d x ≠ 0 := by
      by_contra! h
      exact ht (sum_eq_zero fun x _ => h x)
    let x := hne.choose
    have hx := hne.choose_spec
    exact sum_pos' (f:=m) (s:=univ) (fun x _ => hp.1 x) ⟨x,mem_univ _,hp.2.1 x hx⟩
  intro r hr
  by_cases hre : r = e
  · exact mem_insert.mpr (Or.inl hre)
  refine mem_insert.mpr (Or.inr ?_)
  obtain ⟨hr',hgr⟩ := (block_iff hg).mp hr
  by_contra h
  have hzero (x : Pt) (hx : line g x = r) : ¬ 0 < m x :=
    fun hxp => h (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hxp⟩,hx⟩)
  rcases ha r hr' hre with h1 | h2
  · have hz : fiber (line g) d r = 0 := by
      refine sum_eq_zero fun x _ => ?_
      split
      · rename_i hx
        exact Classical.byContradiction fun hd => hzero x hx (hp.2.1 x hd)
      · rfl
    rw [reading,hgr,hz,mul_zero,sub_zero] at h1
    exact ht h1
  · have hz : fiber (line g) m r = 0 := by
      refine sum_eq_zero fun x _ => ?_
      split
      · rename_i hx
        exact le_antisymm (le_of_not_gt (hzero x hx)) (hp.1 x)
      · rfl
    rw [reading,hgr,hz,mul_zero,sub_zero] at h2
    exact hmp.ne' h2

lemma cover_pair {g h a b : ℕ} (hp : pos d m) (ha : agree e d m)
    (hg : g < 4) (hh : h < 4) (hu : hot e d g a) (hv : hot e d h b)
    (hn : ¬ ∃ x, line g x = a ∧ line h x = b) :
    ∀ x ∈ supp m, line g x = a ∨ line h x = b := by
  have heq : ∑ x, ((if line g x = a then m x else 0) +
      (if line h x = b then m x else 0)) = ∑ x, m x := by
    rw [sum_add_distrib]
    change fiber (line g) m a + fiber (line h) m b = tot m
    linarith [hu.half hg ha,hv.half hh ha]
  intro x hx
  have hxp := (mem_filter.mp hx).2
  have h0 := (sum_eq_sum_iff_of_le ?_).mp heq x (mem_univ _)
  · by_contra! hc
    simp [hc.1,hc.2] at h0
    linarith
  · intro y _
    have hnd : ¬(line g y = a ∧ line h y = b) := fun h => hn ⟨y,h⟩
    have hy := hp.1 y
    split_ifs <;> grind

end Conc
end JC
end
end

section
namespace JC.Conc
open Finset

variable {e : ℕ} {d m : Pt → ℝ}

lemma base_hit {g r : ℕ} {x : Pt} (hg : g < 3) (h : line g x = r) :
    x.val + 1 ∈ (range 3).image (token r) := by
  obtain ⟨j,hj⟩ := line_to_data x ⟨g,hg⟩
  change token (line g x) j = x.val + 1 at hj
  rw [h] at hj
  exact mem_image.mpr ⟨j,mem_range.mpr j.isLt,hj⟩

lemma meet (hp : pos d m) (ha : agree e d m) (ht : tot d ≠ 0)
    {g h a b : ℕ} (hg : g < 3) (hh : h < 3) (hu : hot e d g a) (hv : hot e d h b) :
    ∃ x, line g x = a ∧ line h x = b := by
  by_contra hn
  have hc := cover_pair hp ha (by omega) (by omega) hu hv hn
  let R := fun r : ℕ => (range 3).image (token r)
  have hcard : (supp m).card ≤ (R a ∪ R b).card := by
    apply card_le_card_of_injOn (fun x : Pt => x.val+1)
    · intro x hx
      exact mem_union.mpr ((hc x hx).imp (base_hit hg) (base_hit hh))
    · intro x _ y _ hxy
      exact Fin.ext (Nat.add_right_cancel hxy)
  have hR (r : ℕ) : (R r).card ≤ 3 := card_image_le.trans (card_range _).le
  have hlow := card_le_card (cover hp ha ht (show 0 < 4 by decide))
  have hh1 := card_insert_le e ((supp m).image (line 0))
  have hh2 : ((supp m).image (line 0)).card ≤ (supp m).card := card_image_le
  rw [show (block 0).card = 57 by decide] at hlow
  have hhigh := hcard.trans ((card_union_le (R a) (R b)).trans (add_le_add (hR a) (hR b)))
  omega

lemma unique (hp : pos d m) (ha : agree e d m) (ht : tot d ≠ 0) {g a b : ℕ}
    (hg : g < 4) (hu : hot e d g a) (hv : hot e d g b) : a = b := by
  by_cases hg3 : g < 3
  · obtain ⟨x,hx,hy⟩ := meet hp ha ht hg3 hg3 hu hv
    exact hx.symm.trans hy
  have h3 : g = 3 := by omega
  subst g
  by_contra hn
  have hc := cover_pair hp ha hg hg hu hv (by
    rintro ⟨x,hx,hy⟩
    exact hn (hx.symm.trans hy))
  have hs : ((supp m).image (line 3)) ⊆ ({a,b} : Finset ℕ) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    simpa only [mem_insert,mem_singleton] using hc x hx
  have hlow := card_le_card (cover hp ha ht hg)
  have hh1 := card_insert_le e ((supp m).image (line 3))
  have hh2 := card_le_card hs
  rw [show (block 3).card = 4 by decide] at hlow
  rw [show ({a,b}:Finset ℕ).card = 2 by simp [hn]] at hh2
  omega

end JC.Conc
end

section
namespace JC
open Finset

namespace Conc
variable {e : ℕ} {d m : Pt → ℝ}

def rep (e : ℕ) (d : Pt → ℝ) (g a : ℕ) :=
  a ∈ block g ∧ ∀ r, hot e d g r → r = a

lemma of_hot (hp : pos d m) (ha : agree e d m) (ht : tot d ≠ 0) {g a : ℕ}
    (hg : g < 4) (hu : hot e d g a) : rep e d g a :=
  ⟨hu.1,fun _ hv => unique hp ha ht hg hv hu⟩

lemma of_missing {g : ℕ} (h : ¬ ∃ r, hot e d g r) (x : Pt) : rep e d g (line g x) :=
  ⟨line_mem _ _, fun r hr => (h ⟨r,hr⟩).elim⟩

lemma representatives (hp : pos d m) (ha : agree e d m) (ht : tot d ≠ 0) :
    ∃ a b c : ℕ, rep e d 0 a ∧ rep e d 1 b ∧ rep e d 2 c ∧
      (∃ x, line 0 x = a ∧ line 1 x = b) ∧
      (∃ x, line 0 x = a ∧ line 2 x = c) ∧
      (∃ x, line 1 x = b ∧ line 2 x = c) := by
  by_cases h0 : ∃ a, hot e d 0 a
  · obtain ⟨a,ha0⟩ := h0
    have h0' := of_hot hp ha ht (by decide) ha0
    by_cases h1 : ∃ b, hot e d 1 b
    · obtain ⟨b,hb1⟩ := h1
      have h1' := of_hot hp ha ht (by decide) hb1
      have h01 := meet hp ha ht (by decide) (by decide) ha0 hb1
      by_cases h2 : ∃ c, hot e d 2 c
      · obtain ⟨c,hc2⟩ := h2
        exact ⟨a,b,c,h0',h1',of_hot hp ha ht (by decide) hc2,h01,
          meet hp ha ht (by decide) (by decide) ha0 hc2,
          meet hp ha ht (by decide) (by decide) hb1 hc2⟩
      · obtain ⟨x,hx,hy⟩ := h01
        exact ⟨a,b,line 2 x,h0',h1',of_missing h2 x,
          ⟨x,hx,hy⟩,⟨x,hx,rfl⟩,⟨x,hy,rfl⟩⟩
    · have hg1 : grp e = 1 := by
        by_contra hg
        exact h1 (full (by decide) hg ht)
      obtain ⟨c,hc2⟩ := full (show 2 < 4 by decide) (by omega : grp e ≠ 2) ht
      obtain ⟨x,hx,hy⟩ := meet hp ha ht (by decide) (by decide) ha0 hc2
      exact ⟨a,line 1 x,c,h0',of_missing h1 x,of_hot hp ha ht (by decide) hc2,
        ⟨x,hx,rfl⟩,⟨x,hx,hy⟩,⟨x,rfl,hy⟩⟩
  · have hg0 : grp e = 0 := by
      by_contra hg
      exact h0 (full (by decide) hg ht)
    obtain ⟨b,hb1⟩ := full (show 1 < 4 by decide) (by omega : grp e ≠ 1) ht
    obtain ⟨c,hc2⟩ := full (show 2 < 4 by decide) (by omega : grp e ≠ 2) ht
    obtain ⟨x,hx,hy⟩ := meet hp ha ht (by decide) (by decide) hb1 hc2
    exact ⟨line 0 x,b,c,of_missing h0 x,of_hot hp ha ht (by decide) hb1,
      of_hot hp ha ht (by decide) hc2,⟨x,rfl,hx⟩,⟨x,rfl,hy⟩,⟨x,hx,hy⟩⟩

lemma colour_rep (hp : pos d m) (ha : agree e d m) (ht : tot d ≠ 0) :
    ∃ i, rep e d 3 i := by
  by_cases h : ∃ i, hot e d 3 i
  · obtain ⟨i,hi⟩ := h
    exact ⟨i,of_hot hp ha ht (by decide) hi⟩
  · exact ⟨_,of_missing h 0⟩

end Conc

open Conc

theorem concentrate (e : ℕ) (_he : e < 177) (d m : Pt → ℝ) (hp : pos d m)
    (ha : agree e d m) (ht : tot d ≠ 0) :
    ∃ a b c : ℕ, a ∈ block 0 ∧ b ∈ block 1 ∧ c ∈ block 2 ∧
      (∃ x, line 0 x = a ∧ line 1 x = b) ∧
      (∃ x, line 0 x = a ∧ line 2 x = c) ∧
      (∃ x, line 1 x = b ∧ line 2 x = c) ∧
      (∀ r < 173, r ≠ e → r ≠ a → r ≠ b → r ≠ c → reading d r = 0) ∧
      (∃ i ∈ block 3, ∀ r ∈ block 3, r ≠ e → r ≠ i → reading d r = 0) := by
  obtain ⟨a,b,c,h0,h1,h2,h01,h02,h12⟩ := representatives hp ha ht
  obtain ⟨i,hi⟩ := colour_rep hp ha ht
  refine ⟨a,b,c,h0.1,h1.1,h2.1,h01,h02,h12,?_,i,hi.1,?_⟩
  · intro r hr hre hra hrb hrc
    by_contra hn
    have hgr : grp r < 3 := by unfold grp; split_ifs <;> omega
    have hhot : hot e d (grp r) r := ⟨(block_iff (grp_lt r)).mpr ⟨by omega,rfl⟩,hre,hn⟩
    interval_cases h : grp r
    · exact hra (h0.2 r hhot)
    · exact hrb (h1.2 r hhot)
    · exact hrc (h2.2 r hhot)
  · intro r hr hre hri
    by_contra hn
    exact hri (hi.2 r ⟨hr,hre,hn⟩)
end JC
end

section
noncomputable section
namespace JC
open Finset

lemma two_forms {p q u v : ℤ} {t b : ℝ} (ht : t ≠ 0)
    (h1 : (p:ℝ)*t + u*b = 0) (h2 : (q:ℝ)*t + v*b = 0)
    (hne : p*v ≠ q*u) : False := by
  have hz : ((p:ℝ)*v - q*u)*t = 0 := by linear_combination (v:ℝ)*h1 - (u:ℝ)*h2
  have := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right ht)
  exact hne (by exact_mod_cast this)

lemma missing_color {e i : ℕ} : ∃ z ∈ block 3, z ≠ e ∧ z ≠ i := by
  by_cases h : 173 ≠ e ∧ 173 ≠ i
  · exact ⟨173,by decide,h⟩
  by_cases h' : 174 ≠ e ∧ 174 ≠ i
  · exact ⟨174,by decide,h'⟩
  exact ⟨175,by decide,by omega⟩

lemma equal_total (e : ℕ) (he : e < 177) (d m : Pt → ℝ) (hp : pos d m) (ha : agree e d m) :
    tot d = 0 := by
  by_contra ht
  obtain ⟨a,b,c,h0,h1,h2,h01,h02,h12,hs,i,_,hi⟩ := concentrate e he d m hp ha ht
  obtain ⟨j,hj,rfl,rfl,rfl⟩ := list_triples h01 h02 h12
  have eq (z : ℕ) (hz : z ∈ block 3) (he' : z ≠ e) (hi' : z ≠ i) :=
    shift_all d h0 h1 h2 hs hz (hi z hz he' hi')
  have he' : e < 173 := by
    by_contra h
    obtain ⟨z,hz,hze,hzi⟩ := missing_color (e:=e) (i:=i)
    have hh := eq z hz hze hzi
    rw [ite_eq_right h,mul_zero,add_zero] at hh
    exact nonzero_main j hj z hz (by exact_mod_cast (mul_eq_zero.mp hh).resolve_right ht)
  have hne : e ≠ sel (abc j 0) (abc j 1) (abc j 2) e := by
    intro hh
    obtain ⟨z,hz,hze,hzi⟩ := missing_color (e:=e) (i:=i)
    have hx := eq z hz hze hzi
    rw [delta,← hh,sub_self,Int.cast_zero,zero_mul,add_zero] at hx
    exact nonzero_main j hj z hz (by exact_mod_cast (mul_eq_zero.mp hx).resolve_right ht)
  have hv := List.all_eq_true.mp verify_rows j (List.mem_range.mpr (mem_range.mp hj))
  have hv' := List.all_eq_true.mp hv e (List.mem_range.mpr he')
  simp only [Bool.or_eq_true,beq_iff_eq,hne,false_or,Bool.and_eq_true,checks,
    decide_eq_true_eq] at hv'
  by_cases hl : 173 ≠ i ∧ 174 ≠ i
  · exact two_forms ht (eq 173 (by decide) (by omega) hl.1)
      (eq 174 (by decide) (by omega) hl.2) hv'.1
  exact two_forms ht (eq 175 (by decide) (by omega) (by omega))
      (eq 176 (by decide) (by omega) (by omega)) hv'.2
end JC
end
end

section
noncomputable section
namespace JC
open Finset PhaseRows
namespace Atlas

private lemma rows_len : table.length = 171 := by decide +kernel
def code (x : Pt) := table[x.val]'(by rw [rows_len]; exact x.isLt)

lemma code_mem (x : Pt) : code x ∈ table := List.getElem_mem _

set_option maxRecDepth 4096 in
lemma code_inj : Function.Injective fun x => (code x).q := by
  have h : StrictMono fun x : Pt => (code x).q := by
    apply Fin.strictMono_iff_lt_succ.mpr
    decide +kernel
  exact h.injective

set_option maxRecDepth 4096 in
lemma code_lines : line 0 = Row.a ∘ code ∧ line 1 = Row.b ∘ code ∧ line 2 = Row.c ∘ code := by
  have h : ∀ x : Pt, line 0 x = (code x).a ∧ line 1 x = (code x).b ∧ line 2 x = (code x).c := by
    decide +kernel
  exact ⟨funext fun x => (h x).1, funext fun x => (h x).2.1, funext fun x => (h x).2.2⟩

lemma lines_clean {g h : ℕ} (hg : g < 3) (hh : h < 3) (hne : g ≠ h) :
    clean (line g) (line h) := by
  obtain ⟨ha,hb,hc⟩ := code_lines
  have ab := rect_clean validAB code code_mem code_inj
  have bc := rect_clean validBC code code_mem code_inj
  have ca := rect_clean validCA code code_mem code_inj
  rw [← ha, ← hb] at ab
  rw [← hb, ← hc] at bc
  rw [← hc, ← ha] at ca
  interval_cases g <;> interval_cases h <;> first
    | exact ab
    | exact bc
    | exact ca
    | exact ab.rev
    | exact bc.rev
    | exact ca.rev
    | omega
end Atlas
open Atlas

theorem base_rank (d : Pt → ℝ) (h : ∀ g < 3, ¬ PhaseRows.active (line g) d) : d = 0 := by
  have he (g : ℕ) (hg : g < 3) (j : ℕ) : fiber (line g) d j = 0 :=
    Classical.byContradiction fun ht => h g hg ⟨j,ht⟩
  obtain ⟨ha,hb,hc⟩ := code_lines
  apply full_rank validRank code code_mem code_inj d
  · rw [← ha]; exact he 0 (by decide)
  · rw [← hb]; exact he 1 (by decide)
  · rw [← hc]; exact he 2 (by decide)
end JC
end
end

section
noncomputable section
namespace JC.Atlas
open Finset PhaseRows

private def lookup (b c : ℕ) : ℕ :=
  12039021877677382677121727156939532026379434673711532027281349010733361102118794103197277730099392506595104399805840493064761622684836530305484532499802387158426373243424332666141787893232804677139077759700793269447209510916475728960055559438611578947688835709970033859947866276273898604997829078351974200213144090539813413303960145553230770776365153700858048073566743443256958404534683814727011143039347823449854970929863396047065765127717143405042771356437758208046385669059233171273560307390833230516462906455042454052187277033296278395169547543982883955350193545178716549603624868985613890617804329200385244393019374045011186887131432839612374748371349676497432978383409990009916697674330001498116353340358641868909654350631400535853415256538527480207756326080600155355593372483659300077079022150114191927276716853400538682295650633057566022807893187176075117389514296426779710850260487532962328425289267850273004799922522476868752826876455278091270661573050686628810112695278440978397569183471819271538879469764570569182569791630199563464945319676910682707586781299167210807808341780544853786801315894463813182102049013875563464999365165785606893439664531919165597213413075150280667361351356160323325974493844124039082267375763761040740559911449211646431007397179799473417655386812631209061048232225489611762521016757262552698766863559561638474050377244760438709565031310386316766700234838617363351953016318182918279894801646688792800887768739916567255634115508724091181451575106193778607273944818437164284671523850914668802070325191382358686839437695523612412528656330960179092255724046823668576341020721725879682689306477713288576666607023441466702999768924235 / 2^(8*(4*b+c-173)) % 256

private lemma lookup_ok : ∀ g : Fin 3, ∀ x : Pt,
    lookup (line g.val x) (line 3 x) = x.val := by decide +kernel

lemma color_inj {g : ℕ} (hg : g < 3) (x y : Pt)
    (h : line g x = line g y) (hc : line 3 x = line 3 y) : x = y := by
  apply Fin.ext
  exact (lookup_ok ⟨g,hg⟩ x).symm.trans ((congrArg₂ lookup h hc).trans (lookup_ok ⟨g,hg⟩ y))

lemma measured_all {g e : ℕ} {d m : Pt → ℝ} (ha : agree e d m) (ht : tot d = 0)
    (hg : g < 4) (hne : g ≠ grp e) : measured (line g) d m := by
  intro j hj
  have hm : j ∈ block g := by
    by_contra h
    apply hj
    unfold fiber
    refine sum_eq_zero fun i _ => ?_
    exact ite_eq_right (fun he : line g i = j => h (he ▸ line_mem g i))
  obtain ⟨hlt,hg'⟩ := (block_iff hg).mp hm
  have hh := ha j hlt (fun he => hne (he ▸ hg'.symm))
  rw [reading, ht, reading, hg'] at hh
  rcases hh with hh|hh
  · exact (hj (by linarith)).elim
  · exact (sub_eq_zero.mp hh).symm

lemma split_cover {A : Pt → ℕ} {m : Pt → ℝ} (h : splitMass A m)
    {x y : Pt} (hx : 0 < m x) (hy : 0 < m y) (hne : A x ≠ A y)
    (z : Pt) (hz : 0 < m z) : A z = A x ∨ A z = A y := by
  obtain ⟨a,b,_,hc,_⟩ := h
  have := hc x hx
  have := hc y hy
  have := hc z hz
  grind

lemma two_point {A B : Pt → ℕ} {d m : Pt → ℝ}
    (hab : clean A B) (hp : pos d m) (hs : splitMass A m)
    (ha : active A d) (hb : ¬active B d) :
    ∃ x y : Pt, d x ≠ 0 ∧ d y ≠ 0 ∧ x ≠ y ∧ B x = B y ∧
      ∀ z, d z ≠ 0 → z=x ∨ z=y := by
  obtain ⟨x,hx⟩ : ∃ x, d x ≠ 0 := by
    by_contra! h0
    obtain ⟨j,hj⟩ := ha
    exact hj (by simp [fiber,h0])
  obtain ⟨y,hy,hxy,bxy⟩ := partner hb x hx
  have axy : A x ≠ A y := fun he => hxy (hab.1 _ _ he bxy)
  have cov (z) (hz : d z ≠ 0) :=
    split_cover hs (hp.2.1 _ hx) (hp.2.1 _ hy) axy z (hp.2.1 z hz)
  refine ⟨x,y,hx,hy,hxy,bxy,?_⟩
  intro z hz
  obtain ⟨w,hw,hzw,bzw⟩ := partner hb z hz
  have azw : A z ≠ A w := fun he => hzw (hab.1 _ _ he bzw)
  rcases cov z hz with hzx | hzy
  · have hwy := (cov w hw).resolve_left (fun hwx => azw (hzx.trans hwx.symm))
    have hxz := (hab.2 x z y w hzx.symm hwy.symm bxy bzw).resolve_left axy
    exact .inl (hab.1 _ _ hzx hxz.symm)
  · have hwx := (cov w hw).resolve_right (fun hwy => azw (hzy.trans hwy.symm))
    have hyz := (hab.2 y z x w hzy.symm hwx.symm bxy.symm bzw).resolve_left axy.symm
    exact .inr (hab.1 _ _ hzy hyz.symm)

end JC.Atlas
end
end

section
noncomputable section
namespace JC.Atlas
open Finset PhaseRows

lemma one_fiber (A : Pt → ℕ) (d : Pt → ℝ) (x : Pt)
    (h : ∀ z, d z ≠ 0 → A z = A x → z = x) : fiber A d (A x) = d x := by
  unfold fiber
  rw [sum_eq_single_of_mem x (mem_univ _),ite_eq_left rfl]
  intro z _ hzx
  split
  · rename_i hz
    exact Classical.byContradiction (fun h0 => hzx (h z h0 hz))
  · rfl

lemma two_fiber (A : Pt → ℕ) (d : Pt → ℝ) {x y : Pt}
    (h : ∀ z, d z ≠ 0 → z=x ∨ z=y) (hne : A x ≠ A y) :
    fiber A d (A x) = d x := by
  apply one_fiber
  intro z hz he
  exact (h z hz).resolve_right fun e => hne (he.symm.trans (congrArg A e))

lemma apart {A : Pt → ℕ} {d m : Pt → ℝ} (hp : pos d m)
    (sa : splitMass A m) {x y : Pt} (hx : 0 < m x) (hy : 0 < m y)
    (hne : A x ≠ A y) (hh : 2 * m x = tot m)
    (z : Pt) (hz : 0 < m z) (hzx : z ≠ x) : A z = A y := by
  apply (split_cover sa hx hy hne z hz).resolve_left
  intro he
  obtain ⟨_,_,_,_,hbal⟩ := sa
  have heq : (∑ i, if i = x then m i else 0) = ∑ i, if A i = A x then m i else 0 := by
    simp only [sum_ite_eq',mem_univ,ite_true]
    change m x = fiber A m (A x)
    unfold tot at hh
    linarith [hbal x hx]
  have hl : ∀ i ∈ (univ : Finset Pt), (if i = x then m i else 0) ≤
      (if A i = A x then m i else 0) := by
    intro i _
    by_cases hi : i=x
    · simp [hi]
    · rw [ite_eq_right hi]; split
      · exact hp.1 i
      · exact le_rfl
  have h := (sum_eq_sum_iff_of_le hl).mp heq z (mem_univ _)
  rw [ite_eq_right hzx, ite_eq_left he] at h
  exact hz.ne h

lemma no_half {A U : Pt → ℕ} {d m : Pt → ℝ} (hp : pos d m)
    (sa : splitMass A m) (su : splitMass U m)
    (inj : ∀ i j, A i = A j → U i = U j → i = j)
    {x y : Pt} (hx : 0 < m x) (hy : 0 < m y)
    (ha : A x ≠ A y) (hu : U x ≠ U y) (hh : 2 * m x = tot m) : False := by
  have hs : univ.filter (fun z => 0 < m z) ⊆ ({x,y} : Finset Pt) := by
    intro z hz
    have hz' := (mem_filter.mp hz).2
    by_cases he : z=x
    · exact mem_insert.mpr (.inl he)
    · have hy' := inj z y (apart hp sa hx hy ha hh z hz' he)
        (apart hp su hx hy hu hh z hz' he)
      simp [hy']
  have hi := hp.2.2.trans (card_le_card hs)
  have hc : ({x,y} : Finset Pt).card = 2 := by
    simp [show x ≠ y from fun h => ha (congrArg A h)]
  omega

end JC.Atlas
end
end

section
noncomputable section
namespace JC
open Finset PhaseRows
namespace Atlas

private lemma survive {e g c : ℕ} {d m : Pt → ℝ} (hp : pos d m)
    (ha : agree e d m) (ht : tot d = 0) (hg : g < 3) (hc : c < 3)
    (hgc : g ≠ c) (sa : splitMass (line g) m) (su : splitMass (line 3) m)
    {x y : Pt} (hx : d x ≠ 0) (hy : d y ≠ 0)
    (hax : line g x ≠ line g y) (hux : line 3 x ≠ line 3 y)
    (hcx : line c x ≠ line c y) (hpair : ∀ z, d z ≠ 0 → z=x ∨ z=y)
    (hne : line c x ≠ e) : False := by
  have hmx := hp.2.1 x hx
  have hmy := hp.2.1 y hy
  have hd := two_fiber (line c) d hpair hcx
  have hm : fiber (line c) m (line c x) = m x := by
    apply one_fiber
    intro z hz he
    have hz' := (hp.1 z).lt_of_ne (Ne.symm hz)
    rcases split_cover sa hmx hmy hax z hz' with hxz|hyz
    · exact (lines_clean hg hc hgc).1 z x hxz he
    rcases split_cover su hmx hmy hux z hz' with hxz|huz
    · exact color_inj hc z x he hxz
    have he' := color_inj hg z y hyz huz
    exact (hcx (he.symm.trans (congrArg (line c) he'))).elim
  obtain ⟨hr,hr'⟩ := (block_iff (show c < 4 by omega)).mp (line_mem c x)
  have h := ha (line c x) hr hne
  rw [reading, reading, ht, hr', hd, hm] at h
  apply no_half hp sa su (color_inj hg) hmx hmy hax hux
  rcases h with h|h
  · exact (hx (by linarith)).elim
  · exact (sub_eq_zero.mp h).symm

private lemma arrange {g f : ℕ} (hg : g < 3) (hne : g ≠ f) :
    ∃ b c : ℕ, b < 3 ∧ c < 3 ∧ g ≠ b ∧ g ≠ c ∧ b ≠ c ∧ b ≠ f := by
  interval_cases g
  · by_cases h : f = 1
    · exact ⟨2,1,by omega⟩
    · exact ⟨1,2,by omega⟩
  · by_cases h : f = 0
    · exact ⟨2,0,by omega⟩
    · exact ⟨0,2,by omega⟩
  · by_cases h : f = 0
    · exact ⟨1,0,by omega⟩
    · exact ⟨0,1,by omega⟩

end Atlas
open Atlas

theorem no_split (e : ℕ) (_he : e < 177) (d m : Pt → ℝ) (hp : pos d m)
    (ha : agree e d m) (ht : tot d = 0) (g : ℕ) (hg : g < 3) (hne : g ≠ grp e) :
    ¬ PhaseRows.active (line g) d := by
  intro hact
  obtain ⟨b,c,hb,hc,hgb,hgc,hbc,hbe⟩ := arrange hg hne
  have sab := lines_clean hg hb hgb
  have sa := split_two hp.1 ht (measured_all ha ht (by omega) hne) hact
  have ib : ¬active (line b) d :=
    fun h => disallow sab sa hp.1 hp.2.2 (split_two hp.1 ht (measured_all ha ht (by omega) hbe) h)
  by_cases hce : c = grp e
  · obtain ⟨x,y,hx,hy,hxy,bxy,hpair⟩ := two_point sab hp sa hact ib
    have hax : line g x ≠ line g y := fun h => hxy (sab.1 x y h bxy)
    have hux : line 3 x ≠ line 3 y := fun h => hxy (color_inj hb x y bxy h)
    have hcx : line c x ≠ line c y :=
      fun h => hxy ((lines_clean hb hc hbc).1 x y bxy h)
    have iu : active (line 3) d := ⟨line 3 x, by rw [two_fiber (line 3) d hpair hux]; exact hx⟩
    have su := split_two hp.1 ht (measured_all ha ht (by decide) (by omega : 3 ≠ grp e)) iu
    by_cases he : line c x = e
    · exact survive hp ha ht hg hc hgc sa su hy hx hax.symm hux.symm hcx.symm
        (fun z hz => (hpair z hz).symm) (fun h => hcx (he.trans h.symm))
    · exact survive hp ha ht hg hc hgc sa su hx hy hax hux hcx hpair he
  · obtain ⟨j,hj⟩ := hact
    exact hj (all_zero sab (lines_clean hg hc hgc) (lines_clean hb hc hbc)
      hp.1 hp.2.1 hp.2.2 ht (measured_all ha ht (by omega) hne)
      (measured_all ha ht (by omega) hbe) (measured_all ha ht (by omega) hce) j)

end JC
end
end

section
noncomputable section
namespace JC.Z
open PhaseRows Finset Conc

variable {e g : ℕ} {d m : Pt → ℝ}

lemma support (hp : pos d m) (ha : agree e d m) (ht : tot d = 0)
    (hg : g < 4) (he : e ∈ block g) :
    ∃ a ∈ block g, ∃ b ∈ block g, ∀ r ∈ block g, reading d r ≠ 0 → r=a ∨ r=b := by
  by_cases hh : ∃ a, hot e d g a
  · obtain ⟨a,ha'⟩ := hh
    by_cases hn : ∃ b, hot e d g b ∧ a ≠ b
    · obtain ⟨b,hb,hab⟩ := hn
      have hc := cover_pair hp ha hg hg ha' hb (by
        rintro ⟨x,hx,hy⟩
        exact hab (hx.symm.trans hy))
      refine ⟨a,ha'.1,b,hb.1,?_⟩
      intro r hr hd
      by_contra hu
      apply hd
      rw [reading,ht,((block_iff hg).mp hr).2]
      have hz : fiber (line g) d r = 0 := by
        refine sum_eq_zero fun x _ => ?_
        split
        · rename_i hx
          by_contra hdx
          have hy := hc x (mem_filter.mpr ⟨mem_univ _,hp.2.1 x hdx⟩)
          rw [hx] at hy
          exact hu hy
        · rfl
      rw [hz,mul_zero,sub_zero]
    · refine ⟨a,ha'.1,e,he,?_⟩
      intro r hr hd
      by_cases hre : r=e
      · exact Or.inr hre
      exact Or.inl (by by_contra h;exact hn ⟨r,⟨hr,hre,hd⟩,Ne.symm h⟩)
  · refine ⟨e,he,e,he,?_⟩
    intro r hr hd
    exact Or.inl (by by_contra h;exact hh ⟨r,hr,h,hd⟩)

set_option maxRecDepth 6000 in
lemma color_zero (hp : pos d m) (ha : agree e d m) (hg : grp e < 3) :
    ∃ z ∈ block 3, reading d z = 0 := by
  have hpos : 0 < tot m := by
    have hp' : 0 < (supp m).card := lt_of_lt_of_le (by decide : 0 < 3) hp.2.2
    obtain ⟨x,hx⟩ := card_pos.mp hp'
    exact sum_pos' (s:=univ) (f:=m) (fun y _ => hp.1 y)
      ⟨x,mem_univ _,(mem_filter.mp hx).2⟩
  by_contra! h
  have hsum : (∑ r ∈ block 3, reading m r) = 0 := by
    refine sum_eq_zero fun r hr => ?_
    obtain ⟨hi,hg'⟩ := (block_iff (by decide : 3 < 4)).mp hr
    have hre : r ≠ e := by intro he;subst r;omega
    exact (ha r hi hre).resolve_left (h r hr)
  rw [sum_reading _ (by decide : 3 < 4),show (block 3).card = 4 by decide] at hsum
  norm_num at hsum
  linarith
end JC.Z
end
end

section
noncomputable section
namespace JC.Z
open PhaseRows Finset

private lemma eliminate {s : Finset ℕ} (f w : ℕ → ℝ)
    (hu : (∑ r ∈ s, f r) = 0) (hv : (∑ r ∈ s, w r * f r) = 0)
    (hi : Set.InjOn w (↑s : Set ℕ)) {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s)
    (h : ∀ r ∈ s, f r ≠ 0 → r = a ∨ r = b) : f a = 0 := by
  by_cases he : a=b
  · subst b
    rw [sum_eq_single_of_mem a ha] at hu
    · exact hu
    · intro i hh hne
      by_contra hn
      exact hne ((h i hh hn).elim id id)
  have hw : (∑ r ∈ s, (w r - w b) * f r) = 0 := by
    simp only [sub_mul,sum_sub_distrib,← mul_sum,hv,hu,mul_zero,sub_zero]
  rw [sum_eq_single_of_mem a ha] at hw
  · have hn : w a ≠ w b := fun h => he (hi ha hb h)
    exact (mul_eq_zero.mp hw).resolve_left (sub_ne_zero.mpr hn)
  · intro i hh hne
    by_cases hn : f i = 0
    · rw [hn,mul_zero]
    · rw [(h i hh hn).resolve_left hne,sub_self,zero_mul]

lemma base_concentrated {e z g : ℕ} {d : Pt → ℝ} (hz : z ∈ block 3)
    (hzero : reading d z = 0) (hg : g < 3) (he : g = grp e) (ht : tot d = 0)
    (hoff : ∀ j < 3, j ≠ grp e → ¬ active (line j) d) :
    (∑ r ∈ block g, (coeff z r : ℝ) * reading d r) = 0 := by
  have hs : block g ⊆ range 173 := by
    intro r hr
    obtain ⟨_,hr'⟩ := (block_iff (by omega : g < 4)).mp hr
    rw [mem_range]
    unfold grp at hr'
    split_ifs at hr' <;> omega
  have hh := coeff_identity d hz
  rw [ht,hzero,mul_zero,mul_zero,add_zero] at hh
  refine Eq.trans (sum_subset hs ?_) hh
  intro r hr hn
  have hr' := mem_range.mp hr
  have hj : grp r < 3 := by unfold grp; split_ifs <;> omega
  have hne : grp r ≠ grp e := by
    intro h
    apply hn
    exact (block_iff (by omega : g < 4)).mpr ⟨by omega,h.trans he.symm⟩
  have hf : fiber (line (grp r)) d r = 0 := by
    by_contra h
    exact hoff _ hj hne ⟨r,h⟩
  rw [reading,hf,ht,mul_zero,sub_zero,mul_zero]

lemma zero_block {e g : ℕ} {d m : Pt → ℝ} (he : e < 177) (hp : pos d m) (ha : agree e d m)
    (ht : tot d = 0) (hoff : ∀ j < 3, j ≠ grp e → ¬ active (line j) d)
    (hg : g < 3) (hge : g = grp e) : ∀ r ∈ block g, reading d r = 0 := by
  have hg' : g < 4 := by omega
  have hem := (block_iff hg').mpr (show e < 177 ∧ grp e = g from ⟨he,hge.symm⟩)
  obtain ⟨z,hz,hzero⟩ := color_zero hp ha (hge ▸ hg)
  obtain ⟨a,ha',b,hb,hcover⟩ := support hp ha ht hg' hem
  have h0 := sum_reading d hg'
  rw [ht,mul_zero] at h0
  have h1 := base_concentrated hz hzero hg hge ht hoff
  have hi : Set.InjOn (fun r => (coeff z r : ℝ)) (↑(block g) : Set ℕ) := by
    have hh := card_image_iff.mp (columns_injective z hz g (mem_range.mpr hg))
    intro i hi j hj h
    change (coeff z i : ℝ) = (coeff z j : ℝ) at h
    exact hh hi hj (by exact_mod_cast h)
  have h {s t : ℕ} := eliminate (a:=s) (b:=t) (reading d) (fun r => (coeff z r : ℝ)) h0 h1 hi
  intro r hr
  by_contra hn
  rcases hcover r hr hn with h'|h'
  · rw [h'] at hn
    exact hn (h ha' hb hcover)
  · rw [h'] at hn
    exact hn (h hb ha' (fun i hi hh => (hcover i hi hh).symm))
end JC.Z
end
end

section
namespace JC
open Finset PhaseRows

theorem zero_case (e : ℕ) (he : e < 177) (d m : Pt → ℝ) (hp : pos d m)
    (ha : agree e d m) (ht : tot d = 0)
    (hoff : ∀ g < 3, g ≠ grp e → ¬ PhaseRows.active (line g) d) :
    ∀ g < 3, ¬ PhaseRows.active (line g) d := by
  intro g hg
  by_cases h : g = grp e
  · rintro ⟨r,hr⟩
    by_cases hm : r ∈ block g
    · have hz := Z.zero_block he hp ha ht hoff hg h r hm
      rw [reading,ht,((block_iff (by omega : g < 4)).mp hm).2] at hz
      exact hr (by linarith)
    · apply hr
      refine sum_eq_zero fun x _ => ?_
      exact ite_eq_right (by intro hx; exact hm (hx ▸ line_mem g x))
  · exact hoff g hg h
end JC
end

section
namespace JC
open Finset

lemma mem_cell_data {r x : ℕ} : x ∈ cell r ↔ x < 171 ∧ ∃ j ∈ range 3, token r j = x+1 := by
  simp only [cell,D,mem_filter,mem_range,token]

lemma cell_short {r : ℕ} (hr : r < 173) : cell r = short r := by
  ext x
  rw [mem_cell_data]
  constructor
  · rintro ⟨_,j,hj,h⟩
    have hmem := mem_image_of_mem (token r) hj
    rw [h] at hmem
    exact mem_image.mpr ⟨x+1,mem_erase.mpr ⟨by omega,hmem⟩,rfl⟩
  · intro h
    obtain ⟨v,hv,hx⟩ := mem_image.mp h
    obtain ⟨hn,hv'⟩ := mem_erase.mp hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv'
    have h : token r j ≤ 171 := (data_to_line ⟨r,hr⟩ ⟨j,mem_range.mp hj⟩ hn).1
    rw [Nat.pred_eq_sub_one] at hx
    exact ⟨by omega,j,hj,by omega⟩

lemma row_mem {r : ℕ} (hr : r < 177) (x : Pt) :
    x.val ∈ row r ↔ line (grp r) x = r := by
  unfold row
  split
  · rename_i h
    rw [mem_cell_data]
    constructor
    · rintro ⟨_,j,hj,ht⟩
      have hk : line (grp r) (decodePt (token r j)) = r :=
        (data_to_line ⟨r,h⟩ ⟨j,mem_range.mp hj⟩ (show token r j ≠ 0 by omega)).2
      have he : decodePt (token r j) = x := by
        apply Fin.ext
        simp only [decodePt,ht,Nat.add_sub_cancel,Nat.mod_eq_of_lt x.isLt]
      rwa [he] at hk
    · intro he
      have hg : grp r < 3 := by unfold grp;split_ifs <;> omega
      obtain ⟨j,hj⟩ := line_to_data x ⟨grp r,hg⟩
      change token (line (grp r) x) j = x.val+1 at hj
      rw [he] at hj
      exact ⟨x.isLt,j,mem_range.mpr j.isLt,hj⟩
  · rename_i h
    have hg : grp r = 3 := by unfold grp;split_ifs <;> omega
    simp only [group,D,mem_filter,mem_range,x.isLt,true_and,hg,line]
    norm_num
    omega

lemma row_injective : Set.InjOn row (↑(range 177) : Set ℕ) := by
  intro r hr s hs e
  have hr' := mem_range.mp hr
  have hs' := mem_range.mp hs
  obtain ⟨ha,hb,hu⟩ := markers ⟨r,hr'⟩
  have a := (row_mem hr' (markerA r)).mpr ha
  have b := (row_mem hr' (markerB r)).mpr hb
  rw [e,row_mem hs'] at a b
  have he : line (grp s) (markerA r) = r := hu ⟨grp s,grp_lt _⟩ (a.trans b.symm)
  exact he.symm.trans a

lemma H_image : H = (range 177).image row := by
  ext U
  simp only [H,base,mem_union,mem_image,mem_range]
  constructor
  · rintro (⟨r,h,rfl⟩|⟨j,h,rfl⟩)
    · exact ⟨r,by omega,by rw [row,ite_eq_left h]⟩
    · exact ⟨173+j,by omega,by rw [row,ite_eq_right (by omega),Nat.add_sub_cancel_left]⟩
  · rintro ⟨r,h,rfl⟩
    by_cases hr : r < 173
    · exact Or.inl ⟨r,hr,by rw [row,ite_eq_left hr]⟩
    · exact Or.inr ⟨r-173,by omega,by rw [row,ite_eq_right hr]⟩

theorem family_size : base.card = 173 ∧ H.card = 177 := by
  have e : base = (range 173).image row := by
    exact image_congr fun r hr => by rw [row,ite_eq_left (mem_range.mp hr)]
  rw [e,H_image,card_image_of_injOn (row_injective.mono
    (show (↑(range 173) : Set ℕ) ⊆ ↑(range 177) from
      fun _ h => range_mono (by decide) h)),card_image_of_injOn row_injective,card_range,card_range]
  trivial

lemma rel_filter {U : Finset ℕ} (hU : U ⊆ D) :
    U ∩ S = U.filter (fun x => (rel / 2^x) % 2 = 1) := by
  ext x
  simp only [mem_inter,S,mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hU h.1,h.2⟩⟩

theorem family_even (U : Finset ℕ) (hU : U ∈ H) : Even (U ∩ S).card := by
  rw [Nat.even_iff]
  rcases mem_union.mp hU with h|h
  · obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    rw [rel_filter (show cell r ⊆ D from filter_subset _ _),cell_short (mem_range.mp hr)]
    exact short_even ⟨r,mem_range.mp hr⟩
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    rw [rel_filter (show group j ⊆ D from filter_subset _ _)]
    exact group_even ⟨j,mem_range.mp hj⟩
end JC
end

section
noncomputable section
namespace JC
open Finset PhaseRows

def balance (U : Finset ℕ) (w : ℕ → ℝ) := ∑ x ∈ D, if x ∈ U then -w x else w x

lemma reading_eq {r : ℕ} (hr : r < 177) (w : ℕ → ℝ) :
    reading (fun i => w i.val) r = balance (row r) w := by
  unfold reading tot fiber balance D
  rw [← Fin.sum_univ_eq_sum_range (fun i => if i ∈ row r then -w i else w i),
    mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [row_mem hr]
  split <;> ring

lemma reading_orth {r : ℕ} (hr : r < 177) (w v : ℕ → ℝ)
    (h : balance (row r) w ^ 2 = balance (row r) v ^ 2) :
    reading (fun i => w i.val - v i.val) r = 0 ∨
      reading (fun i => w i.val + v i.val) r = 0 := by
  rw [reading_eq hr (fun i => w i - v i),reading_eq hr (fun i => w i + v i)]
  have hm : balance (row r) (fun i => w i - v i) =
      balance (row r) w - balance (row r) v := by
    unfold balance
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    split <;> ring
  have hp : balance (row r) (fun i => w i + v i) =
      balance (row r) w + balance (row r) v := by
    unfold balance
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split <;> ring
  rw [hm,hp,← mul_eq_zero]
  linarith only [h]

lemma polar_pos (w v : ℕ → ℝ) (hw : ∀ i ∈ D, 0 ≤ w i) (hv : ∀ i ∈ D, 0 ≤ v i)
    (hc : 3 ≤ (D.filter fun x => 0 < w x).card) :
    pos (fun i => w i.val - v i.val) (fun i => w i.val + v i.val) := by
  have hi (i : Pt) : i.val ∈ D := mem_range.mpr i.isLt
  refine ⟨fun i => add_nonneg (hw _ (hi i)) (hv _ (hi i)),?_,?_⟩
  · intro i hn
    have h1 := hw _ (hi i)
    have h2 := hv _ (hi i)
    by_contra! h
    exact hn (by linarith)
  · rw [← card_image_of_injective _ (Fin.val_injective (n := 171))]
    apply hc.trans
    apply card_le_card
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    refine mem_image.mpr ⟨⟨x,mem_range.mp hx⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    exact add_pos_of_pos_of_nonneg hp (hv _ hx)

theorem recover (sound : ∀ e : ℕ, e < 177 → ∀ d m : Pt → ℝ, pos d m → agree e d m → d = 0)
    (E : Finset ℕ) (he : E ∈ H) (w v : ℕ → ℝ)
    (hw : (∀ i ∈ D, 0 ≤ w i) ∧ 3 ≤ (D.filter fun i => 0 < w i).card)
    (hv : (∀ i ∈ D, 0 ≤ v i) ∧ 3 ≤ (D.filter fun i => 0 < v i).card)
    (hs : ∀ U ∈ H.erase E, balance U w ^ 2 = balance U v ^ 2)
    (i : ℕ) (hi : i ∈ D) : w i = v i := by
  rw [H_image] at he
  obtain ⟨e,hie,heq⟩ := mem_image.mp he
  have he' : e < 177 := mem_range.mp hie
  subst E
  have hp := polar_pos w v hw.1 hv.1 hw.2
  have ha : agree e (fun j => w j.val - v j.val) (fun j => w j.val + v j.val) := by
    intro r hr hn
    have hr' := mem_range.mpr hr
    have hne : row r ≠ row e := fun h => hn (@row_injective r hr' e hie h)
    have hm : row r ∈ H := by rw [H_image];exact mem_image_of_mem row hr'
    exact reading_orth hr w v (hs _ (mem_erase.mpr ⟨hne,hm⟩))
  have hd := sound e he' (fun j => w j.val - v j.val) (fun j => w j.val + v j.val) hp ha
  exact sub_eq_zero.mp (congrFun hd ⟨i,mem_range.mp hi⟩)
end JC
end
end

section
namespace JC
theorem sound (e : ℕ) (he : e < 177) (d m : Pt → ℝ) (hp : pos d m) (ha : agree e d m) : d = 0 := by
  have ht := equal_total e he d m hp ha
  exact base_rank d (zero_case e he d m hp ha ht (no_split e he d m hp ha ht))
end JC

theorem Conjectures.TriangleLogSaving.Je03 : (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
let D := Finset.range 171
let rel : ℕ := 1947006162945369443858205634890126033527866820221024
let S := D.filter fun x => (rel / 2^x) % 2 = 1
let tape : ℕ := 28909130065363589940378769380178242605963801500926375613279547741418311631938536238484260256027709690487399551283567147631629599043244397044646018938410129130422655221269790849745482387284177593992302011068400732346266456358572011624251469484379390577978019585792297794639172766306851433070970475199572450327100560581036369836931443663009823367666850489308542227658522616775960384338823771191503617273436925122836687897686165554685600295902662276055705833424102417353514153707000572002419421512369303731723071612667607976469312121512504160129159566222391732301699881804105496446245435927708787532072497141480383066235272006951654883818677244287573591876463442064544908689820725566321042813635790525023862872384984365209477469437552654082761542477326312394415300299280180614928859466523451196042438867661999573601358591046384559313589118685010791612177482690644788289325223573316624396764286956961629049078217186946810653386496001580964013947879229216984358693247100468101063043582858396585539198682652298622385859279541183047032969598932969369527645500652730495078761210960920143389025359258407414598973709643983404715123951543338266742966989763628411500861998516474815607682134607238429772363992932177672668267064324983964187801249230449871069150028
let cell := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 3, (tape / 2^(24*i + 8*j)) % 256 = x+1
let base := (Finset.range 173).image cell
let palette : ℕ := 7922698951187365427906264538397875280285811307519989030984959713236994608607843884172669261073012799720
let group := fun j : ℕ => D.filter fun x => (palette / 2^(2*x)) % 4 = j
let H := base ∪ (Finset.range 4).image group
base.card = 173 ∧ H.card = 177 ∧
  (∀ U ∈ H, Even (U ∩ S).card) ∧
  robust D H) := by
  exact ⟨JC.family_size.1, JC.family_size.2, JC.family_even, JC.recover JC.sound⟩
end
