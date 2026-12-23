import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Incidence conventions, table and elementary bridge lemmas adapted from
-- alkaid910, goldbach-proofs, Conjectures.TriangleLogSaving.Jz02.
-- Only the support count Jy01 and shape theorem Jz01 are needed as premises.
namespace JgFour
open Finset
section
def uRows : List ℕ := [187077920311414651300675864837756664961116250570819,
  374155840622829302682481368090120011618021506285702,
  748311679851862030456798789833077039574837366882572,
  1496623359703724060994727218080760760845463738909208,
  2993246719406767556606575451917741318909751900242992,
  5986493438814896243978908872323043043381854955636832,
  11972986877629792487308780637329232633197397870121152,
  23945973755259584975915635489292172173527419822547328,
  1461859853939703041090326483164751009764670980864,
  2923719707879406082180652966329502019529341961728,
  5847439415758770625986437654037975795088050162688,
  11694878831517624328722611865318008078117367846912,
  23389757663035207078505536245892238685087010664448,
  46779515326070497233760809049026533858115288850432,
  93559030652140994467521618098053067716230577700864,
  187118059910485414026879289850123743391938561277952,
  374236119820970828134888218114854168479666127699968,
  748472239641941656269776436229708336959332255399936,
  1496944479283883312539552872459416673918664510799872,
  2993888958567766624430068637601979894271016980447232,
  5987777917135533250158211489837666695674658043199488,
  11975555834271066500275858160468030050501455943565312,
  23951111668542133000551716320936060101002911887130624,
  11737686419035752313251989770940605960748800147456,
  23475372837390939892662102614954462706634063872000,
  46950745676142967714633090805141395599024566829056,
  93901491351605453772174041240598098471126864756736,
  187802982704572037012031836335049695371980802359296,
  375605965409144074024063672670099390743961604718592,
  751211930818288148048127345339018189867205798133761,
  1502423861636576296096254690678036379734411596267522,
  3004847723273152592192509381356072759468823192535044,
  6009695446546305184385018762712145518937646385070088,
  12019390893092610368770037525424291037875292770140176,
  24038781786185220737499510231642459326523374089273377,
  2199023255616,
  4398046511232,
  8796093022464,
  17592186044928,
  35184372089856,
  70368744179712,
  140737488359424,
  281474976718848,
  562949953437696,
  1125899906875392,
  2251799813750784,
  4503599627501568,
  9007199255003136,
  18014398510006272,
  36028797020012544,
  72057594040025088,
  144115188080050176,
  288230376160100352,
  576460752320200704,
  1152921504640401408,
  2305843009280802816,
  4611686018561605632,
  9223372037123211264,
  18446744074246422528,
  36893488148492845056,
  73786976296985690112,
  147573952593971380224,
  295147905187942760448,
  590295810375885520896,
  34359738369,
  68719476738,
  137438953476,
  274877906952,
  549755813904,
  1099511627808,
  2361183241434822606850,
  4722366482869645213700,
  9444732965739290427400,
  18889465931478580854800,
  37778931862957161709600,
  75557863725914323419200,
  151115727451828646838400,
  302231454903657293676800,
  604462909807314587353600,
  1208925819614629174707200,
  2417851639229258349414400,
  4835703278458516698828800,
  9671406556917033397657600,
  19342813113834066795315200,
  38685626227668133590630400,
  77371252455336267181260800,
  154742504910672534362521600,
  309485009821345068725043200,
  618970019642690137450086400,
  1237940039285380274900172800,
  2475880078570760549800345600,
  4951760157141521099600691200,
  9903520314283042199201382400,
  19807040628566084398402764800,
  39614081257132168796805529600,
  79228162514264337593611059200,
  158456325028528675187222118400,
  316912650057057350374444236800,
  633825300114114700748888473600,
  1267650600228229401497776947200,
  2535301200456458802995553894400,
  5070602400912917605991107788800,
  10141204801825835211982215577600,
  20282409603651670423964431155200,
  1180591620717411303425,
  187077918917575541096646781838371906111784691433472,
  374155837835151082193293563676743812223569382866944,
  748311674276505589478423181007505232406616171610112,
  1496623348553011179037976000429617146509021348364288,
  2993246697106022358075952000859234293018042696728576,
  5986493394212044716151904001718468586036085393457152,
  11972986788424089431654770896120083718505858745761792,
  23945973576848178864607616006873874344144341573828608,
  1461503031127480425051361646569092243608173543424,
  2923006062254960850102723293138184487216347086848,
  5846012124509921700205446586276368974432694173696,
  11692024249019843400410893172552737948865388347392,
  23384048498039645221882098860361698426583051665408,
  46768096996079373520513934277965453341107370852352,
  93536193992158747041027868555930906682214741704704,
  187072387984317494082055737111861813364429483409408,
  374144775968634988164111474223723626728858966818816,
  748289551937269976328222948447447253457717933637632,
  1496579103874539952656445896894894506915435867275264,
  2993158207749079905312891793789789013830871734550528,
  5986316415498159810625783587579578027661743469101056,
  11972632830996319621251567175157975463702803886637056,
  23945265661992639242503134350315950927405607773274112,
  45673320048236216088048530722258766140572434432,
  91346640096472432176097061444517532281144868864,
  182693280192944864352194122889035064562289737728,
  365386559705324994862511318851320914261043052544,
  730773120771779457408776491556140258249158950912,
  1461546241543558914817552983112280516498317901824,
  2923092483087117829635105966224561032996635803648,
  5846184966174235659270211932449122065993271607296,
  11692369932348471318540423864898244131986543214592,
  23384739864696942637080847729796488263973086429184,
  46769479729393885274161695459592976527946172858368,
  93538959458787770548323390919185953055892345716736,
  1393839110204029082997023575605697713274880,
  2787678220489187804408653832907184431693824,
  5575356440978375608816127074193685811822592,
  11150712881956751217632254148387371623645184,
  22300745198530623451020728093993567669714944,
  44602851527827004870529016593549486494580736,
  89205703055654009741058033187098972989161472,
  178411406111308019482116066374197945978322944,
  356822812222616038964232132748395891956645888,
  713645624445232077928464265496791783913291776,
  1427291248848925780988649909965339597192822784,
  2854582497780928311713857061987167135653167104,
  5709164995561856623427714123974334271306334208,
  11418329991123713246855428247948668542612668416,
  22836659982247426493710856495897337085225336832,
  45671926167919944823475367009402633647856549888,
  91343852335839970776589148625486963084718243840,
  182687704671679941553178297250973926169436487680,
  365375409343359883106356594501947852338872975360,
  730750818686719117175605872150442138365704798208,
  1461501637373439532425426378007791409355491901440,
  2923003274746879024286033549892833591533892534272,
  5846006549493758048572067099785667183067785068544,
  11692013098987516097144134199571334366135570137088,
  23384026197294467460446391472215919517407603851264,
  46768052395950022850201668519664309220571646787584,
  93536104791900128777153073596570674929084561096704,
  187072209583800257554306147193141349858169122193408,
  374144419167600515108612294386282699716338244386816,
  748288838335201030217224588772565399432676488773632,
  1496577676670402060434449177545130798865352977547264,
  2993155353340804120868898355090261597730705955094528,
  5986310706681608241737796710180523195461411910189056,
  11972621413363216483475593420361046390922823820378112,
  23945242826726432966951186840722092781845647640756224]
def uD := range 175 \ ({105,109,115,129} : Finset ℕ)
def uOK (x : ℕ) := decide (x < 175) && x != 105 && x != 109 && x != 115 && x != 129
def uM (r : ℕ) := uRows[r]?.getD 0
def uSet (z : ℕ) := (range 179).filter fun x => z.testBit x = true
def uRow (r : ℕ) := uSet (uM r)
def uHit (x r a b : ℕ) :=
  (a + x % 35) % 35 == r % 35 && (r / 35 == 0 || b == r / 35)
def uTest (x r : ℕ) :=
  let h := uHit x r
  if x / 35 = 0 then h 0 0 || h 29 1 || h 34 2 else
  if x / 35 = 1 then h 29 1 || h 21 3 || h 2 4 else
  if x / 35 = 2 then h 34 2 || h 21 4 || h 12 3 else
  if x / 35 = 3 then h 0 4 || h 15 4 || h 2 3 else h 0 4 || h 8 3 || h 23 3

def uCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, r => uCount n r + (r.testBit n).toNat

def uNon (m : ℕ) : Bool := m % 2^179 != 0
def uDiff (m n : ℕ) := m ^^^ (m &&& n)
def uLayout (x : ℕ) : Bool :=
  (List.range 175).all (fun r => (uM r).testBit x == (uOK x && uTest x r))
open scoped Classical
structure Check1 : Prop where
  site : (List.range 179).all uLayout = true
abbrev Pt := Finset ℕ
abbrev Fam := Finset Pt

variable {x y z a b c i j k r : ℕ} {A B C U V S : Pt} {F : Fam}

lemma uDim : uD.card = 171 := by decide +kernel
lemma uOKD : x ∈ uD ↔ x < 179 ∧ uOK x = true := by
  simp only [uD,mem_sdiff,mem_range,mem_insert,mem_singleton,uOK,Bool.and_eq_true,
    decide_eq_true_eq,bne_iff_ne]
  omega
lemma uSetMem : x ∈ uSet z ↔ x < 179 ∧ z.testBit x = true := by simp [uSet]
lemma uHas : uNon z = true ↔ (uSet z).Nonempty := by
  simp only [uNon,bne_iff_ne]
  constructor
  · intro n
    obtain ⟨x,hx⟩ := Nat.exists_testBit_of_ne_zero n
    rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq] at hx
    exact ⟨x,uSetMem.mpr hx⟩
  rintro ⟨i,hi⟩ eq
  obtain ⟨lt,t⟩ := uSetMem.mp hi
  have : (z % 2^179).testBit i = true := by rw [Nat.testBit_mod_two_pow];simp [lt,t]
  rw [eq] at this
  simp at this
lemma uBlank : uNon z = false ↔ uSet z = ∅ := by
  rw [← Bool.not_eq_true,uHas,not_nonempty_iff_eq_empty]
lemma uAnd (a b : ℕ) : uSet (a &&& b) = uSet a ∩ uSet b := by
  ext i
  simp [uSetMem,Nat.testBit_and,and_assoc,and_left_comm,and_comm]
lemma uOr (a b : ℕ) : uSet (a ||| b) = uSet a ∪ uSet b := by
  ext i
  simp only [uSetMem,Nat.testBit_or,Bool.or_eq_true,mem_union]
  tauto
lemma uMinus (a b : ℕ) : uSet (uDiff a b) = uSet a \ uSet b := by
  ext i
  simp only [uSetMem,uDiff,Nat.testBit_xor,Nat.testBit_and,mem_sdiff]
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp
lemma uSingle (h : x < 179) : uSet (2^x) = {x} := by
  ext i
  simp only [uSetMem,Nat.testBit_two_pow,decide_eq_true_eq,mem_singleton]
  exact ⟨fun a => a.2.symm,by rintro rfl;exact ⟨h,rfl⟩⟩
lemma uCountCard (n z : ℕ) :
    ((range n).filter fun x => z.testBit x = true).card = uCount n z := by
  induction n with
  | zero => simp [uCount]
  | succ n ih =>
    rw [range_add_one,filter_insert,uCount]
    have hn : n ∉ (range n).filter fun x => z.testBit x = true := by simp
    cases he : z.testBit n <;> simp [hn,ih]

lemma uRaw (h : Check1) (r x : ℕ) (ri : r < 175) (xi : x < 179) :
    (uM r).testBit x = (uOK x && uTest x r) := by
  have e := List.all_eq_true.mp h.site x (List.mem_range.mpr xi)
  exact beq_iff_eq.mp (List.all_eq_true.mp e r (List.mem_range.mpr ri))

lemma uSub (h : Check1) (r : ℕ) (ri : r < 175) : uRow r ⊆ uD := by
  intro x hx
  obtain ⟨lt,t⟩ := uSetMem.mp hx
  rw [uRaw h r x ri lt,Bool.and_eq_true] at t
  exact uOKD.mpr ⟨lt,t.1⟩

lemma uFiltered {p : ℕ → Prop} {d : DecidablePred p} :
    x ∈ @Finset.filter ℕ p d A ↔ x ∈ A ∧ p x := @Finset.mem_filter _ p d _ _

lemma uSeedsEq (h : Check1) (r : ℕ) (ri : r < 175) :
    let seeds : ℕ → Finset (ℕ × ℕ) := fun i =>
      if i = 0 then {(0,0),(29,1),(34,2)} else
      if i = 1 then {(29,1),(21,3),(2,4)} else
      if i = 2 then {(34,2),(21,4),(12,3)} else
      if i = 3 then {(0,4),(15,4),(2,3)} else {(0,4),(8,3),(23,3)}
    let D := Finset.range 175 \ {105,109,115,129}
    let row := fun r : ℕ => D.filter fun x =>
      ∃ e ∈ seeds (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)
    row r = uRow r := by
  intro seeds D row
  ext x
  unfold row
  rw [uFiltered,show D = uD from rfl,uOKD,uRow,uSetMem]
  by_cases xi : x < 179
  · rw [uRaw h r x ri xi]
    simp only [xi,true_and,Bool.and_eq_true]
    apply and_congr_right
    intro _
    unfold seeds uTest
    split_ifs <;>
      simp only [exists_mem_insert,mem_singleton,exists_eq_left,uHit,Bool.or_eq_true,
        Bool.and_eq_true,beq_iff_eq,or_assoc]
  simp [xi]
def gMask : ℕ := 47890485652058346216736525926717457416212556854329343
def gOld := (range 175).image uRow
end
section
open scoped Classical
variable {x y z i j k a b v w l r s n m d e : ℕ} {V U A B S I : Pt} {K F : Fam}
abbrev CT := ℕ × ℕ × ℕ
abbrev cSep (V : Pt) (t : CT) : Prop :=
  (t.1 ∈ V ↔ t.2.1 ∉ V) ∧ (t.1 ∈ V ↔ t.2.2 ∉ V)
def cHit (v : ℕ) (t : CT) : Bool :=
  (v.testBit t.1 != v.testBit t.2.1) && (v.testBit t.1 != v.testBit t.2.2)
def cGood (t : CT) :=
  uOK t.1 && uOK t.2.1 && uOK t.2.2 && (t.1 != t.2.1) &&
    (t.1 != t.2.2) && (t.2.1 != t.2.2)
variable {T : List CT} {t : CT} {L : List ℕ}

lemma cPoints (h : cGood t = true) :
    t.1 ∈ uD ∧ t.2.1 ∈ uD ∧ t.2.2 ∈ uD ∧
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  simp only [cGood,Bool.and_eq_true,bne_iff_ne] at h
  have g {i : ℕ} (q : uOK i = true) : i ∈ uD := by
    refine uOKD.mpr ⟨?_,q⟩
    simp only [uOK,Bool.and_eq_true,decide_eq_true_eq] at q
    omega
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,x⟩,y⟩,z⟩ := h
  exact ⟨g a,g b,g c,x,y,z⟩
lemma cSepHit (h : cGood t = true) (v : ℕ) :
    cSep (uSet v) t ↔ cHit v t = true := by
  obtain ⟨a,b,c,_⟩ := cPoints h
  simp only [cSep,uSetMem,(uOKD.mp a).1,(uOKD.mp b).1,(uOKD.mp c).1,true_and,
    cHit,Bool.and_eq_true,bne_iff_ne]
  cases v.testBit t.1 <;> cases v.testBit t.2.1 <;> cases v.testBit t.2.2 <;> simp
def cL (b : ℕ) := (Ico 35 175).filter fun j => b.testBit j = false
def cFamily (b : ℕ) := (range 35 ∪ cL b).image uRow
def cAllowed (b : ℕ) (V : Pt) :=
  (∃ r ∈ range 7, ∃ I ∈ (range 35).powerset, (∀ i ∈ I, i % 7 = r) ∧
    V = I.biUnion uRow) ∨
  (∃ i ∈ range 35, ∃ j ∈ range 35, i ≠ j ∧ V ⊆ uRow i ∩ uRow j) ∨
  (∃ i ∈ range 35, V ⊆ uRow i ∧ ∀ j ∈ cL b, j % 35 = i →
    Disjoint V (uRow j) ∨ V ⊆ uRow j ∨ uRow j ⊆ V)
def cKeep (b i : ℕ) := decide (i < 35) || !b.testBit i
def cTest (K : Fam) :=
  ∀ x ∈ uD, ∀ y ∈ uD, ∀ z ∈ uD, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (K.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card

lemma cKeepOK :
    i ∈ range 35 ∪ cL b ↔ i < 175 ∧ cKeep b i = true := by
  simp only [cKeep,cL,mem_union,mem_range,mem_filter,mem_Ico,Bool.or_eq_true,
    decide_eq_true_eq,Bool.not_eq_true']
  cases b.testBit i <;> simp <;> omega
def cOldBad (S : Pt) := gOld.filter fun U => Odd (U ∩ S).card
def cOldFix (S : Pt) := gOld \ cOldBad S
def cOk (s b : ℕ) :=
  decide (s < 2^179) && !uNon (uDiff s gMask) && (uCount 179 s == 80) &&
    (uCount 175 b == 7) && ((List.range 35).all fun i => !b.testBit i) &&
    ((List.range 175).all fun i =>
      (uCount 179 (uM i &&& s) % 2 == 1) == b.testBit i)

lemma cValid (md : uSet gMask = uD) (nd : gOld.card = 175)
    (h : cOk s b = true) :
    s < 2^179 ∧ uSet s ∈ uD.powersetCard 80 ∧
    (cOldBad (uSet s)).card = 7 ∧ cOldFix (uSet s) = cFamily b := by
  simp only [cOk,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',uBlank,
    List.all_eq_true,List.mem_range,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨a,b1⟩,sz⟩,ct⟩,p⟩,q⟩ := h
  have sub : uSet s ⊆ uD := by
    rwa [uMinus,md,sdiff_eq_empty_iff_subset] at b1
  have inj : Set.InjOn uRow ↑(range 175) := by
    apply card_image_iff.mp
    rw [card_range]
    exact nd
  have od (i : ℕ) (e : i < 175) :
      Odd (uRow i ∩ uSet s).card ↔ b.testBit i = true := by
    rw [uRow,← uAnd,Nat.odd_iff,← q i e,beq_iff_eq]
    exact (congrArg (fun m => m % 2 = 1) (uCountCard 179 _)).to_iff
  refine ⟨a,mem_powersetCard.mpr ⟨sub,(uCountCard _ _).trans sz⟩,?_,?_⟩
  · unfold cOldBad gOld
    rw [filter_image,card_image_of_injOn (inj.mono (filter_subset _ _))]
    have f := filter_congr (s:=range 175) (fun i hi => od i (mem_range.mp hi))
    rw [f,uCountCard,ct]
  ext U
  constructor
  · intro hu
    obtain ⟨hu,n⟩ := mem_sdiff.mp hu
    obtain ⟨i,m,rfl⟩ := mem_image.mp hu
    apply mem_image_of_mem
    refine cKeepOK.mpr ⟨mem_range.mp m,?_⟩
    have z : b.testBit i ≠ true :=
      fun k => n (mem_filter.mpr ⟨mem_image_of_mem _ m,(od i (mem_range.mp m)).mpr k⟩)
    simp [cKeep,z]
  intro hu
  obtain ⟨i,m,rfl⟩ := mem_image.mp hu
  obtain ⟨l,k⟩ := cKeepOK.mp m
  have f : b.testBit i = false := by
    simp only [cKeep,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at k
    exact k.elim (p i) id
  exact mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_range.mpr l),fun z =>
    Bool.false_ne_true (f.symm.trans ((od i l).mp (mem_filter.mp z).2))⟩

def cAll : List (ℕ × ℕ) := [(37373519868779767957318002218601644600910383409135753, 2476041007970563225913655296), (35344587272526901775543911082185167567481944160862306, 365375409332725730818571808564097484404471889920), (29647108776370478801266806964643502401441345658421762, 21267668295434360245468048735923601408), (42839433113822171203742645990392843395167239660898306, 730751515563738915798344952320132798707715276800), (44803781142019786399865156155947277675078165329348610, 696898287456620371641399813346278233866240), (44054591826859596904179252784514843385986885003313164, 20282409603690944064910052556800), (45870690388172684943334251107609349718518613179401496, 1267690815901206526869475688448), (7466603486611317928619530678471649462613501566615688, 1238091265696674520401707008), (35672237587185650195505919785980556479739684333978640, 374144419156753682361079231540160716350610223398912), (38893435900344661700296186410259609322176873792547392, 332309534559332323038837024179093504), (22912320834843553963590659913996925381145388416059904, 311903156683369442418098176), (35636935418278908031175588015397974745461986727067648, 21867321024579923718048086753280), (35908115420880079263667293582882296982800850370691072, 10889035746540633231796344355216326393856)]
def cNums := (cAll.map Prod.fst).toFinset
def cSups := cNums.image uSet
def cBest := (uD.powersetCard 80).filter fun S => (cOldBad S).card = 7
lemma cFull (md : uSet gMask = uD) (nd : gOld.card = 175)
    (h : ∀ p ∈ cAll, cOk p.1 p.2 = true) (j : cBest.card = 13) :
    cSups = cBest := by
  have e {n : ℕ} (m : n ∈ cNums) : n < 2^179 ∧ uSet n ∈ cBest := by
    obtain ⟨⟨s,b⟩,hs,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    have g := h _ hs
    obtain ⟨a,b,c,_⟩ := cValid md nd g
    exact ⟨a,mem_filter.mpr ⟨b,c⟩⟩
  have f : Set.InjOn uSet (↑cNums : Set ℕ) := by
    intro i hi k hk a
    apply Nat.eq_of_testBit_eq
    intro x
    by_cases hx : x < 179
    · have u := Finset.ext_iff.mp a x
      simp only [uSetMem,hx,true_and] at u
      exact Bool.eq_iff_iff.mpr u
    have u := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (not_lt.mp hx)
    rw [Nat.testBit_lt_two_pow ((e hi).1.trans_le u),Nat.testBit_lt_two_pow ((e hk).1.trans_le u)]
  apply eq_of_subset_of_card_le
  · intro S a
    obtain ⟨n,m,rfl⟩ := mem_image.mp a
    exact (e m).2
  rw [cSups,card_image_iff.mpr f,j]
  decide +kernel
def cNo (K : Fam) :=
  ¬ ∃ W ∈ K.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ uD, 0 < m x) ∧
    ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ uD, m x
noncomputable def cRaw : ℕ → Pt :=
  let seeds : ℕ → Finset (ℕ × ℕ) := fun i =>
    if i = 0 then {(0,0),(29,1),(34,2)} else
    if i = 1 then {(29,1),(21,3),(2,4)} else
    if i = 2 then {(34,2),(21,4),(12,3)} else
    if i = 3 then {(0,4),(15,4),(2,3)} else {(0,4),(8,3),(23,3)}
  let D := Finset.range 175 \ {105,109,115,129}
  let row := fun r : ℕ => D.filter fun x =>
    ∃ e ∈ seeds (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)
  row
lemma cCorrect (h : Check1) (a : i < 175) : cRaw i = uRow i :=
  uSeedsEq h i a
lemma cNum (h : Check1) (j : (open scoped Classical in
let seeds : ℕ → Finset (ℕ × ℕ) := fun i =>
  if i = 0 then {(0,0),(29,1),(34,2)} else
  if i = 1 then {(29,1),(21,3),(2,4)} else
  if i = 2 then {(34,2),(21,4),(12,3)} else
  if i = 3 then {(0,4),(15,4),(2,3)} else {(0,4),(8,3),(23,3)}
let D := Finset.range 175 \ {105,109,115,129}
let row := fun r : ℕ => D.filter fun x =>
  ∃ e ∈ seeds (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)
let H := (Finset.range 175).image row
let bad := fun S : Finset ℕ => H.filter fun U => Odd (U ∩ S).card
let C := D.powersetCard 80
(∀ S ∈ C, 7 ≤ (bad S).card) ∧ (C.filter fun S => (bad S).card = 7).card = 13)) : cBest.card = 13 := by
  have e : gOld = (range 175).image cRaw :=
    image_congr fun i hi => (cCorrect h (mem_range.mp hi)).symm
  unfold cBest cOldBad
  rw [e]
  exact j.2
lemma cCover (h : Check1) (jz : (open scoped Classical in
let noFour := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ¬ ∃ W ∈ H.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
    ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ D, m x
let seeds : ℕ → Finset (ℕ × ℕ) := fun i =>
  if i = 0 then {(0,0),(29,1),(34,2)} else
  if i = 1 then {(29,1),(21,3),(2,4)} else
  if i = 2 then {(34,2),(21,4),(12,3)} else
  if i = 3 then {(0,4),(15,4),(2,3)} else {(0,4),(8,3),(23,3)}
let D := Finset.range 175 \ {105,109,115,129}
let row := fun r : ℕ => D.filter fun x =>
  ∃ e ∈ seeds (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)
let P := Finset.range 35
let C := Finset.Ico 35 175
∀ L ∈ C.powerset, ∀ U ∈ D.powerset,
  noFour D (((P ∪ L).image row) ∪ {U}) →
  ∃ V : Finset ℕ, (V = U ∨ V = D \ U) ∧
    ((∃ r ∈ Finset.range 7, ∃ I ∈ P.powerset,
        (∀ i ∈ I, i % 7 = r) ∧ V = I.biUnion row) ∨
     (∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ V ⊆ row i ∩ row j) ∨
     (∃ i ∈ P, V ⊆ row i ∧ ∀ j ∈ L, j % 35 = i →
        Disjoint V (row j) ∨ V ⊆ row j ∨ row j ⊆ V)))) :
    ∀ b, ∀ U ∈ uD.powerset, cNo (insert U (cFamily b)) →
      ∃ V, (V = U ∨ V = uD \ U) ∧ cAllowed b V := by
  intro b U u n
  have eq : (range 35 ∪ cL b).image cRaw = cFamily b :=
    image_congr fun i hi => cCorrect h (cKeepOK.mp hi).1
  have aux : cNo (((range 35 ∪ cL b).image cRaw) ∪ {U}) := by
    rw [eq,union_comm,singleton_union]
    exact n
  have z := jz (cL b) (mem_powerset.mpr (filter_subset _ _)) U u aux
  obtain ⟨V,hV,x⟩ := z
  refine ⟨V,hV,?_⟩
  have p (i : ℕ) (hi : i ∈ range 35) : cRaw i = uRow i :=
    cCorrect h (lt_trans (mem_range.mp hi) (by decide))
  rcases x with ⟨r,hr,I,hI,f,y⟩|⟨i,hi,j,hj,ne,l⟩|⟨i,hi,l,a⟩
  · refine .inl ⟨r,hr,I,hI,f,?_⟩
    have e : I.biUnion cRaw = I.biUnion uRow := by
      ext k
      simp only [mem_biUnion]
      exact exists_congr fun i => and_congr_right fun m => by
        rw [p i (mem_powerset.mp hI m)]
    exact y.trans e
  · refine .inr (.inl ⟨i,hi,j,hj,ne,?_⟩)
    rw [← p i hi,← p j hj]
    exact l
  refine .inr (.inr ⟨i,hi,by rw [← p i hi];exact l,?_⟩)
  intro j m v
  rw [← cCorrect h (mem_Ico.mp (mem_filter.mp m).1).2]
  exact a j m v
end

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 4096 in
theorem sites : Check1 := ⟨by decide +kernel⟩
theorem maskEq : uSet gMask = uD := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem distinctMasks :
    (List.range 175).all (fun i => (List.range 175).all fun j =>
      i == j || uNon (uM i ^^^ uM j)) = true := by decide +kernel
theorem oldCard : gOld.card = 175 := by
  have inj : Set.InjOn uRow ↑(range 175) := by
    intro i hi j hj eq
    have e := List.all_eq_true.mp (List.all_eq_true.mp distinctMasks i
      (List.mem_range.mpr (mem_range.mp hi))) j (List.mem_range.mpr (mem_range.mp hj))
    simp only [Bool.or_eq_true,beq_iff_eq,uHas] at e
    rcases e with e|⟨k,hk⟩
    · exact e
    have t : k ∈ uSet (uM i) ↔ k ∈ uSet (uM j) := Finset.ext_iff.mp eq k
    obtain ⟨a,v⟩ := uSetMem.mp hk
    simp only [uSetMem,a,true_and] at t
    rw [Nat.testBit_xor] at v
    cases h : (uM i).testBit k <;> cases g : (uM j).testBit k <;> simp [h,g] at t v
  rw [gOld,card_image_iff.mpr inj,card_range]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
theorem ok0 : cOk 37373519868779767957318002218601644600910383409135753 2476041007970563225913655296 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
theorem ok1 : cOk 35344587272526901775543911082185167567481944160862306 365375409332725730818571808564097484404471889920 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
theorem ok2 : cOk 29647108776370478801266806964643502401441345658421762 21267668295434360245468048735923601408 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
theorem ok3 : cOk 42839433113822171203742645990392843395167239660898306 730751515563738915798344952320132798707715276800 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
theorem ok4 : cOk 44803781142019786399865156155947277675078165329348610 696898287456620371641399813346278233866240 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
theorem ok5 : cOk 44054591826859596904179252784514843385986885003313164 20282409603690944064910052556800 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
theorem ok6 : cOk 45870690388172684943334251107609349718518613179401496 1267690815901206526869475688448 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
theorem ok7 : cOk 7466603486611317928619530678471649462613501566615688 1238091265696674520401707008 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
theorem ok8 : cOk 35672237587185650195505919785980556479739684333978640 374144419156753682361079231540160716350610223398912 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
theorem ok9 : cOk 38893435900344661700296186410259609322176873792547392 332309534559332323038837024179093504 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
theorem ok10 : cOk 22912320834843553963590659913996925381145388416059904 311903156683369442418098176 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
theorem ok11 : cOk 35636935418278908031175588015397974745461986727067648 21867321024579923718048086753280 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
theorem ok12 : cOk 35908115420880079263667293582882296982800850370691072 10889035746540633231796344355216326393856 = true := by decide +kernel
lemma okAll : ∀ p ∈ cAll, cOk p.1 p.2 = true := by
  apply List.all_eq_true.mp
  simp only [cAll,List.all_cons,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,ok12,List.all_nil,Bool.and_self]

end JgFour
