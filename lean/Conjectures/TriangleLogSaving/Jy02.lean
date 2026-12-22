import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Range
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq

open Finset


/- Each group consists of one parent, four children, and one
   residual point in the parent. Its number of odd rows detects
   that point. Counting pairs and long rows gives a protected
   pair whose opposite is also protected when odd. The argument
   then uses one four-row obstruction and two triples. It never
   enumerates eighty-element subsets or assumes an equality list.
   Fixed incidence and witness tables are checked by the kernel. -/

private def uRows : List ℕ := [
  187077920311414651300675864837756664961116250570819,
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

private def uD := range 175 \ ({105,109,115,129} : Finset ℕ)
private def uOK (x : ℕ) := x != 105 && x != 109 && x != 115 && x != 129
private def uM (r : ℕ) := uRows[r]?.getD 0
private def uSet (z : ℕ) := (range 175).filter fun x => z.testBit x = true
private def uRow (r : ℕ) := uSet (uM r)
private def uHit (x r a b : ℕ) :=
  (a + x % 35) % 35 == r % 35 && (r / 35 == 0 || b == r / 35)
private def uTest (x r : ℕ) :=
  let h := uHit x r
  if x / 35 = 0 then h 0 0 || h 29 1 || h 34 2 else
  if x / 35 = 1 then h 29 1 || h 21 3 || h 2 4 else
  if x / 35 = 2 then h 34 2 || h 21 4 || h 12 3 else
  if x / 35 = 3 then h 0 4 || h 15 4 || h 2 3 else h 0 4 || h 8 3 || h 23 3

private def uCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, r => uCount n r + (r.testBit n).toNat

private def uNon (m : ℕ) : Bool := m % 2^175 != 0
private def uDiff (m n : ℕ) := m ^^^ (m &&& n)
private def uLayout (x : ℕ) : Bool :=
  (List.range 175).all (fun r => (uM r).testBit x == (uOK x && uTest x r))
private def uBasics (r : ℕ) : Bool :=
  decide (uCount 175 (uM r) ≤ 15) && !uNon (uDiff (uM r) (uM (r % 35)))
open scoped Classical
private structure Check1 : Prop where
  site : (List.range 175).all uLayout = true
  count : (List.range 175).all uBasics = true

private abbrev Pt := Finset ℕ
private abbrev Fam := Finset Pt

variable {x y z a b c i j k r : ℕ} {A B C U V S : Pt} {F : Fam}

private lemma uDim : uD.card = 171 := by decide +kernel
private lemma uOKD : x ∈ uD ↔ x < 175 ∧ uOK x = true := by
  simp [uD,uOK, and_assoc]
private lemma uSetMem : x ∈ uSet z ↔ x < 175 ∧ z.testBit x = true := by simp [uSet]
private lemma uHas : uNon z = true ↔ (uSet z).Nonempty := by
  simp only [uNon,bne_iff_ne]
  constructor
  · intro n
    obtain ⟨x,hx⟩ := Nat.exists_testBit_of_ne_zero n
    rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq] at hx
    exact ⟨x,uSetMem.mpr hx⟩
  rintro ⟨i,hi⟩ eq
  obtain ⟨lt,t⟩ := uSetMem.mp hi
  have : (z % 2^175).testBit i = true := by rw [Nat.testBit_mod_two_pow];simp [lt,t]
  rw [eq] at this
  simp at this
private lemma uBlank : uNon z = false ↔ uSet z = ∅ := by
  rw [← Bool.not_eq_true,uHas,not_nonempty_iff_eq_empty]
private lemma uAnd (a b : ℕ) : uSet (a &&& b) = uSet a ∩ uSet b := by
  ext i
  simp [uSetMem,Nat.testBit_and,and_assoc,and_left_comm,and_comm]
private lemma uOr (a b : ℕ) : uSet (a ||| b) = uSet a ∪ uSet b := by
  ext i
  simp only [uSetMem,Nat.testBit_or,Bool.or_eq_true,mem_union]
  tauto
private lemma uMinus (a b : ℕ) : uSet (uDiff a b) = uSet a \ uSet b := by
  ext i
  simp only [uSetMem,uDiff,Nat.testBit_xor,Nat.testBit_and,mem_sdiff]
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp
private lemma uSingle (h : x < 175) : uSet (2^x) = {x} := by
  ext i
  simp only [uSetMem,Nat.testBit_two_pow,decide_eq_true_eq,mem_singleton]
  exact ⟨fun a => a.2.symm,by rintro rfl;exact ⟨h,rfl⟩⟩
private lemma uCountCard (n z : ℕ) :
    ((range n).filter fun x => z.testBit x = true).card = uCount n z := by
  induction n with
  | zero => simp [uCount]
  | succ n ih =>
    rw [range_add_one,filter_insert,uCount]
    have hn : n ∉ (range n).filter fun x => z.testBit x = true := by simp
    cases he : z.testBit n <;> simp [hn,ih]

private lemma uSize (h : Check1) (r : ℕ) (hr : r < 175) :
    (uRow r).card ≤ 15 ∧ uRow r ⊆ uRow (r % 35) := by
  have e := List.all_eq_true.mp h.count r (List.mem_range.mpr hr)
  rw [uBasics,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',uBlank,uMinus,sdiff_eq_empty_iff_subset] at e
  exact ⟨(uCountCard _ _).trans_le e.1,e.2⟩

private lemma uRaw (h : Check1) (r x : ℕ) (ri : r < 175) (xi : x < 175) :
    (uM r).testBit x = (uOK x && uTest x r) := by
  have e := List.all_eq_true.mp h.site x (List.mem_range.mpr xi)
  exact beq_iff_eq.mp (List.all_eq_true.mp e r (List.mem_range.mpr ri))

private lemma uSub (h : Check1) (r : ℕ) (ri : r < 175) : uRow r ⊆ uD := by
  intro x hx
  obtain ⟨lt,t⟩ := uSetMem.mp hx
  rw [uRaw h r x ri lt,Bool.and_eq_true] at t
  exact uOKD.mpr ⟨lt,t.1⟩

private lemma uFiltered {p : ℕ → Prop} {d : DecidablePred p} :
    x ∈ @Finset.filter ℕ p d A ↔ x ∈ A ∧ p x := @Finset.mem_filter _ p d _ _

private lemma uSeedsEq (h : Check1) (r : ℕ) (ri : r < 175) :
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
  by_cases xi : x < 175
  · rw [uRaw h r x ri xi]
    simp only [xi,true_and,Bool.and_eq_true]
    apply and_congr_right
    intro _
    unfold seeds uTest
    split_ifs <;>
      simp only [exists_mem_insert,mem_singleton,exists_eq_left,uHit,Bool.or_eq_true,
        Bool.and_eq_true,beq_iff_eq,or_assoc]
  simp [xi]

private def yAll := range 175
private def yFirst := range 35
private def yShort := Ico 35 105
private def yLong := Ico 105 175
private def yRoot (r : ℕ) := r % 35
private def yGrp (i : ℕ) := yAll.filter fun r => yRoot r = i
private def yCol (x : ℕ) := yAll.filter fun j => (uM j).testBit x = true
private def yZ (r : ℕ) := (r + if r < 70 then 6 else 1) % 35
private def yW (r : ℕ) := yZ r + if r < 70 then 35 else 70
private def yNext (r : ℕ) := if r < 70 then 70 + (yZ r + 34) % 35 else 35 + (yZ r + 29) % 35
private def yX (r : ℕ) := (r + if r < 70 then 1 else 6) % 35
private def yPair (x : ℕ) := if x < 70 then 35 + (x+29) % 35 else
  if x < 105 then 70 + (x+34) % 35 else 140 + x % 35
private def yB (x : ℕ) := if x < 70 then 105+(x+21) % 35 else if x < 105 then 105+(x+12) % 35
  else if x < 140 then 140+(x+15) % 35 else 105+(x+8) % 35
private def yC (x : ℕ) := if x < 70 then 140+(x+2) % 35 else if x < 105 then 140+(x+21) % 35
  else if x < 140 then 105+(x+2) % 35 else 105+(x+23) % 35

private def yInc (x : ℕ) : Bool :=
  let c := yCol x
  !uOK x ||
  (decide ((c ∩ yShort).card = if x < 35 then 2 else if x < 105 then 1 else 0) &&
   decide ((c ∩ yLong).card = if x < 35 then 0 else if x < 105 then 2 else 3) &&
   (List.range 35).all fun i =>
     decide ((c.filter fun r => yRoot r = i).card % 2 = if x = i then 1 else 0))
private def yStructure (r : ℕ) : Bool :=
  ((List.range 175).all fun i => (i == r || uNon (uDiff (uM i) (uM r)) ||
    uNon (uDiff (uM r) (uM i)))) &&
  (if 105 ≤ r then decide (((uRow r).filter fun x => 105 ≤ x).card ≤ 3)
   else if 35 ≤ r then
    (uM r == (2^yZ r ||| 2^yW r)) && decide (yNext r ∈ yShort) &&
    (yNext (yNext r) == r) && yZ (yNext r) == yZ r && (yW r != yW (yNext r))
   else true)

private structure YFacts : Prop extends Check1 where
  inc : (List.range 175).all yInc = true
  layout : (List.range 175).all yStructure = true

variable {E : Pt} {f : Pt → ℕ} {m d e l t p q u v w o : ℕ}

private lemma yColI (xl : x < 175) :
    r ∈ yCol x ↔ r < 175 ∧ x ∈ uRow r := by
  simp [yCol,yAll,uRow,uSetMem,xl]
private lemma yColR (xl : x < 175) (rj : r < 175) :
    r ∈ yCol x ↔ x ∈ uRow r := by rw [yColI xl,and_iff_right rj]

private lemma yIncidence (h : YFacts) (hx : x ∈ uD) :
    (yCol x ∩ yShort).card = (if x < 35 then 2 else if x < 105 then 1 else 0) ∧
    (yCol x ∩ yLong).card = (if x < 35 then 0 else if x < 105 then 2 else 3) ∧
    ∀ i < 35, ((yCol x).filter fun r => yRoot r = i).card % 2 =
      if x = i then 1 else 0 := by
  obtain ⟨lt,ok⟩ := uOKD.mp hx
  have a := List.all_eq_true.mp h.inc x (List.mem_range.mpr lt)
  simp only [yInc,ok,Bool.not_true,Bool.false_or,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    decide_eq_true_eq] at a
  exact ⟨a.1.1,a.1.2,a.2⟩

private lemma yInj (h : YFacts) : Set.InjOn uRow (↑yAll : Set ℕ) := by
  intro i hi r hr e
  have a := List.all_eq_true.mp h.layout r (List.mem_range.mpr (mem_range.mp hr))
  simp only [yStructure,Bool.and_eq_true] at a
  have z := List.all_eq_true.mp a.1 i (List.mem_range.mpr (mem_range.mp hi))
  change uSet (uM i) = uSet (uM r) at e
  simpa only [Bool.or_eq_true,beq_iff_eq,uHas,uMinus,e,sdiff_self,bot_eq_empty,Finset.not_nonempty_empty,or_false] using z

private lemma yLongCap (h : YFacts) (hr : r ∈ yLong) :
    ((uRow r).filter fun x => 105 ≤ x).card ≤ 3 := by
  obtain ⟨lo,lt⟩ := mem_Ico.mp hr
  have a := List.all_eq_true.mp h.layout r (List.mem_range.mpr lt)
  simp only [yStructure,lo,ite_true,Bool.and_eq_true,decide_eq_true_eq] at a
  exact a.2

private lemma yShortRange (_hr : r ∈ yShort) :
    yZ r < 35 ∧ 35 ≤ yW r ∧ yW r < 105 ∧ yZ r ≠ yW r := by
  have z : yZ r < 35 := Nat.mod_lt _ (by decide)
  unfold yW
  split <;> omega

private lemma yPairData (h : YFacts) (hr : r ∈ yShort) :
    uRow r = {yZ r, yW r} ∧ yNext r ∈ yShort ∧ yNext (yNext r) = r ∧
    yZ (yNext r) = yZ r ∧ yW r ≠ yW (yNext r) := by
  obtain ⟨lo,lt⟩ := mem_Ico.mp hr
  obtain ⟨z,_,w,_⟩ := yShortRange hr
  have a := List.all_eq_true.mp h.layout r (List.mem_range.mpr (show r < 175 by omega))
  simp only [yStructure,lo,not_le.mpr lt,ite_false,ite_true,Bool.and_eq_true,beq_iff_eq,
    bne_iff_ne,decide_eq_true_eq] at a
  obtain ⟨⟨⟨⟨eq,g⟩,e⟩,f⟩,n⟩ := a.2
  refine ⟨?_,g,e,f,n⟩
  rw [uRow,eq,uOr,uSingle (show yZ r < 175 by omega),uSingle (show yW r < 175 by omega)]
  simp

private def yBad (S : Pt) := yAll.filter fun r => Odd (uRow r ∩ S).card
private def yN (E : Pt) (i : ℕ) := (E.filter fun r => yRoot r = i).card
private def ySmall (S : Pt) := S.filter fun x => x < 35
private def yMid (S : Pt) := S.filter fun x => 35 ≤ x ∧ x < 105
private def yTail (S : Pt) := S.filter fun x => 105 ≤ x

private lemma yDecomp (S : Pt) :
    (ySmall S).card + (yMid S).card + (yTail S).card = S.card := by
  unfold ySmall yMid yTail
  rw [card_filter,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
  conv => rhs; rw [card_eq_sum_ones]
  exact sum_congr rfl fun i _ => by split_ifs <;> omega

private lemma yCardI (A B : Pt) :
    (A ∩ B).card = ∑ x ∈ B, if x ∈ A then 1 else 0 := by
  rw [← card_filter,filter_mem_eq_inter,inter_comm]

private lemma yReverse (sa : S ⊆ uD) (la : A ⊆ yAll) :
    (∑ r ∈ A, (uRow r ∩ S).card) = ∑ x ∈ S, (yCol x ∩ A).card := by
  simp only [yCardI]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => sum_congr rfl fun i hi => ?_
  simp only [yColR (uOKD.mp (sa hx)).1 (mem_range.mp (la hi))]

private lemma yPer (_sa : S ⊆ uD) (la : A ⊆ yAll) :
    (yBad S ∩ A).card = ∑ r ∈ A, (uRow r ∩ S).card % 2 := by
  rw [yCardI]
  apply sum_congr rfl
  intro i hi
  simp only [yBad,mem_filter,la hi,true_and,Nat.odd_iff]
  split <;> omega

private lemma yNMod (h : YFacts) (sa : S ⊆ uD) (ii : i ∈ yFirst) :
    yN (yBad S) i % 2 = if i ∈ S then 1 else 0 := by
  have g : yGrp i ⊆ yAll := filter_subset _ _
  have eq : yN (yBad S) i = (yBad S ∩ yGrp i).card := by
    unfold yN
    congr 1
    ext r
    simp only [yBad,yGrp,mem_inter,mem_filter]
    tauto
  rw [eq,yPer sa g,← sum_nat_mod,yReverse sa g,sum_nat_mod]
  have aux (x : ℕ) (hx : x ∈ S) :
      (yCol x ∩ yGrp i).card % 2 = if x = i then 1 else 0 := by
    rw [show yCol x ∩ yGrp i = (yCol x).filter (fun r => yRoot r = i) from by
      ext r
      simp only [yCol,yGrp,mem_filter,mem_inter]
      tauto]
    exact (yIncidence h (sa hx)).2.2 i (mem_range.mp ii)
  rw [sum_congr rfl aux]
  simp only [sum_ite_eq']
  split <;> decide

private lemma yNSum (E : Pt) : (∑ i ∈ yFirst, yN E i) = E.card := by
  have f (r : ℕ) (_ : r ∈ E) : yRoot r ∈ yFirst :=
    mem_range.mpr (Nat.mod_lt _ (by decide))
  simpa [yN] using sum_fiberwise_of_maps_to f (fun _ => (1:ℕ))

private lemma yNTotal (h : YFacts) (sa : S ⊆ uD) :
    (∑ i ∈ yFirst, yN (yBad S) i % 2) = (ySmall S).card := by
  rw [sum_congr rfl (fun i hi => yNMod h sa hi),← card_filter]
  congr 1
  ext i
  simp [ySmall,yFirst,and_comm]

private lemma yRangeA (r : ℕ) : r ∈ yShort → r ∈ yAll := by
  intro hr
  exact mem_range.mpr (lt_trans (mem_Ico.mp hr).2 (by decide))
private lemma yRangeB (r : ℕ) : r ∈ yLong → r ∈ yAll := (fun a => mem_range.mpr (mem_Ico.mp a).2)

private lemma yShortSum (h : YFacts) (sa : S ⊆ uD) :
    (∑ r ∈ yShort, (uRow r ∩ S).card) = 2 * (ySmall S).card + (yMid S).card := by
  rw [yReverse sa (fun _ => yRangeA _)]
  unfold ySmall yMid
  rw [card_filter,card_filter,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [(yIncidence h (sa hx)).1]
  split_ifs <;> omega

private lemma yLongM (h : YFacts) (sa : S ⊆ uD) :
    (∑ r ∈ yLong, (uRow r ∩ yMid S).card) = 2 * (yMid S).card := by
  rw [yReverse (S := yMid S) (Subset.trans (filter_subset _ _) sa) (fun _ => yRangeB _)]
  rw [sum_const_nat (m := 2),mul_comm]
  intro x hx
  rw [(yIncidence h (sa (mem_filter.mp hx).1)).2.1]
  obtain ⟨lo,hi⟩ := (mem_filter.mp hx).2
  simp [hi,not_lt.mpr lo]

private lemma yLongT (h : YFacts) (sa : S ⊆ uD) :
    (∑ r ∈ yLong, (uRow r ∩ yTail S).card) = 3 * (yTail S).card := by
  rw [yReverse (S := yTail S) (Subset.trans (filter_subset _ _) sa) (fun _ => yRangeB _)]
  rw [sum_const_nat (m := 3),mul_comm]
  intro x hx
  rw [(yIncidence h (sa (mem_filter.mp hx).1)).2.1]
  have lo : 105 ≤ x := (mem_filter.mp hx).2
  split_ifs <;> omega

private lemma yLongBound (h : YFacts) (sa : S ⊆ uD) :
    3 * (yTail S).card ≤ 140 + 2 * (yMid S).card + (yBad S ∩ yLong).card := by
  have n : (∑ _ ∈ yLong, (2 : ℕ)) = 140 := by decide +kernel
  rw [← yLongT h sa, ← yLongM h sa, ← n, yPer sa (fun _ => yRangeB _),
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  have z : (ySmall (uRow r ∩ S)).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨sx,l⟩ := mem_filter.mp hx
    obtain ⟨xr,xs⟩ := mem_inter.mp sx
    have hc := (yIncidence h (sa xs)).2.1
    rw [ite_eq_left l,card_eq_zero] at hc
    have w : r ∈ yCol x ∩ yLong := mem_inter.mpr
      ⟨(yColR (uOKD.mp (sa xs)).1 (mem_range.mp (yRangeB _ hr))).mpr xr,hr⟩
    rw [hc] at w
    exact notMem_empty _ w
  have cap : (uRow r ∩ yTail S).card ≤ 3 := by
    refine le_trans (card_le_card ?_) (yLongCap h hr)
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨a,(mem_filter.mp b).2⟩
  have a := yDecomp (uRow r ∩ S)
  rw [z,show yMid (uRow r ∩ S) = uRow r ∩ yMid S from by ext;simp [yMid,and_assoc],
    show yTail (uRow r ∩ S) = uRow r ∩ yTail S from by ext;simp [yTail,and_assoc]] at a
  omega

private def yLost (S : Pt) := (yBad S ∩ yShort).filter fun r => yZ r ∈ S

private lemma yLoss (h : YFacts) (sa : S ⊆ uD) :
    (yMid S).card + 2 * (yLost S).card = 2 * (ySmall S).card + (yBad S ∩ yShort).card := by
  have s : (∑ r ∈ yShort, (uRow r ∩ ySmall S).card) = 2 * (ySmall S).card := by
    rw [yReverse (S := ySmall S) (Subset.trans (filter_subset _ _) sa) (fun _ => yRangeA _)]
    rw [sum_const_nat (m := 2),mul_comm]
    intro x hx
    rw [(yIncidence h (sa (mem_filter.mp hx).1)).1,ite_eq_left (mem_filter.mp hx).2]
  have f : yLost S = yShort.filter (fun r => Odd (uRow r ∩ S).card ∧ yZ r ∈ S) := by
    ext r
    simp only [yLost,yBad,mem_filter,mem_inter]
    exact ⟨fun a => ⟨a.1.2,a.1.1.2,a.2⟩, fun a => ⟨⟨⟨yRangeA _ a.1,a.2.1⟩,a.1⟩,a.2.2⟩⟩
  have aux : (∑ r ∈ yShort, (uRow r ∩ S).card) + 2 * (yLost S).card =
      2 * (∑ r ∈ yShort, (uRow r ∩ ySmall S).card) + (yBad S ∩ yShort).card := by
    rw [f,card_filter, yPer sa (fun _ => yRangeA _),mul_sum,mul_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro r hr
    obtain ⟨z,w,_,ne⟩ := yShortRange hr
    rw [(yPairData h hr).1]
    have p (A : Pt) : (({yZ r,yW r} : Pt) ∩ A).card =
        (if yZ r ∈ A then 1 else 0) + (if yW r ∈ A then 1 else 0) := by
      rw [inter_comm,yCardI,sum_insert (by simpa using ne),sum_singleton]
    rw [p,p]
    by_cases hz : yZ r ∈ S <;> by_cases hw : yW r ∈ S <;>
      simp [hz,hw,ySmall,z,not_lt.mpr w,Nat.odd_iff]
  rw [s,yShortSum h sa] at aux
  omega

private lemma yBounds (h : YFacts) (sa : S ⊆ uD) (sc : S.card = 80) (ec : (yBad S).card = 7) :
    ((ySmall S).card = 7 ∧ (yLost S).card < (yBad S ∩ yShort).card) ∨
    ((ySmall S).card = 5 ∧ yBad S ⊆ yShort ∧ yLost S = ∅) := by
  have l := yLongBound h sa
  have b := yLoss h sa
  have k := yDecomp S
  have n := yNTotal h sa
  have w := yNSum (yBad S)
  have p := sum_nat_mod yFirst 2 (yN (yBad S))
  have le : (∑ i ∈ yFirst, yN (yBad S) i % 2) ≤ ∑ i ∈ yFirst, yN (yBad S) i :=
    sum_le_sum fun _ _ => Nat.mod_le _ _
  have g : (yBad S ∩ yShort).card + (yBad S ∩ yLong).card ≤ (yBad S).card := by
    have d : Disjoint (yBad S ∩ yShort) (yBad S ∩ yLong) := by
      apply disjoint_left.mpr
      intro r a b
      exact not_le.mpr (mem_Ico.mp (mem_inter.mp a).2).2 (mem_Ico.mp (mem_inter.mp b).2).1
    rw [← card_union_of_disjoint d]
    exact card_le_card (union_subset inter_subset_left inter_subset_left)
  by_cases e : (ySmall S).card = 7
  · exact Or.inl ⟨e,by omega⟩
  refine Or.inr ⟨by omega,?_,card_eq_zero.mp (by omega)⟩
  have eq : yBad S ∩ yShort = yBad S := eq_of_subset_of_card_le inter_subset_left (by omega)
  exact inter_eq_left.mp eq

private def yIso (E : Pt) (r : ℕ) := ∀ j ∈ E, yRoot j = yRoot r → j = r
private def yApart (E : Pt) := ∀ r ∈ E, yIso E r
private def yRule (E : Pt) := yApart E ∨ E ⊆ yShort
private def yClean (S : Pt) := (yBad S).filter fun r => yRoot r ∈ S
private def yFit (S : Pt) (r : ℕ) :=
  r ∈ yShort ∧ r ∈ yBad S ∧ yZ r ∉ S ∧ yIso (yBad S) r

private lemma yCleanBound (h : YFacts) (sa : S ⊆ uD) :
    ySmall S ⊆ (yClean S).image yRoot := by
  intro i hi
  obtain ⟨si,lt⟩ := mem_filter.mp hi
  have n := yNMod h sa (show i ∈ yFirst from mem_range.mpr lt)
  rw [ite_eq_left si] at n
  unfold yN at n
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((yBad S).filter fun r => yRoot r = i).card by omega)
  obtain ⟨kb,eq⟩ := mem_filter.mp hk
  exact mem_image.mpr ⟨k,mem_filter.mpr ⟨kb,eq.symm ▸ si⟩,eq⟩

private lemma yCleanIso (h : YFacts) (sa : S ⊆ uD) (short : yBad S ⊆ yShort)
    (hr : r ∈ yClean S) : yIso (yBad S) r := by
  obtain ⟨rb,rs⟩ := mem_filter.mp hr
  have gi : yRoot r < 35 := Nat.mod_lt _ (by decide)
  have n := yNMod h sa (show yRoot r ∈ yFirst from mem_range.mpr gi)
  rw [ite_eq_left rs] at n
  have le : yN (yBad S) (yRoot r) ≤ 2 := by
    have sub : ((yBad S).filter fun j => yRoot j = yRoot r) ⊆
        {35+yRoot r,70+yRoot r} := by
      intro j hj
      obtain ⟨a,b⟩ := mem_filter.mp hj
      obtain ⟨l,u⟩ := mem_Ico.mp (short a)
      simp only [mem_insert,mem_singleton]
      unfold yRoot at b ⊢
      omega
    exact (card_le_card sub).trans (by simp)
  unfold yN at n le
  intro j a b
  exact card_le_one.mp (by omega : ((yBad S).filter (fun k => yRoot k = yRoot r)).card ≤ 1)
    j (mem_filter.mpr ⟨a,b⟩) r (mem_filter.mpr ⟨rb,rfl⟩)

private lemma ySelect (h : YFacts) (sa : S ⊆ uD) (sc : S.card = 80) (ec : (yBad S).card = 7) :
    yRule (yBad S) ∧ ∃ r, yFit S r ∧ (yNext r ∈ yBad S → yIso (yBad S) (yNext r)) := by
  have sub : yClean S ⊆ yBad S := filter_subset _ _
  have low := card_le_card (yCleanBound h sa)
  rcases yBounds h sa sc ec with a|a
  · have ss : (yClean S).image yRoot ⊆ (yBad S).image yRoot := image_mono yRoot sub
    have eq : ((yBad S).image yRoot).card = (yBad S).card := by
      have le := card_le_card ss
      exact le_antisymm card_image_le (by omega)
    have sep : yApart (yBad S) :=
      fun r hr j hj e => card_image_iff.mp eq hj hr e
    obtain ⟨r,rs,nd⟩ := exists_mem_notMem_of_card_lt_card a.2
    obtain ⟨rb,hq⟩ := mem_inter.mp rs
    exact ⟨Or.inl sep,r,⟨hq,rb,fun x => nd (mem_filter.mpr ⟨rs,x⟩),sep _ rb⟩,sep _⟩
  obtain ⟨s5,sh,loss⟩ := a
  refine ⟨Or.inr sh,?_⟩
  have pick : ∃ r ∈ yClean S, yNext r ∉ yBad S \ yClean S := by
    by_contra! bad
    have ss : (yClean S).image yNext ⊆ yBad S \ yClean S := by
      intro k hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      exact bad _ hi
    have inj : Set.InjOn yNext (↑(yClean S) : Set ℕ) := by
      intro i hi j hj e
      have p := (yPairData h (sh (sub hi))).2.2.1
      have q := (yPairData h (sh (sub hj))).2.2.1
      rw [e,q] at p
      exact p.symm
    have le := card_le_card ss
    rw [card_image_of_injOn inj,card_sdiff_of_subset sub] at le
    have g : ((yClean S).image yRoot).card ≤ (yClean S).card := card_image_le
    omega
  obtain ⟨r,hr,no⟩ := pick
  have iso := fun j (hj : j ∈ yClean S) => yCleanIso h sa sh hj
  have rs := sh (sub hr)
  refine ⟨r,⟨rs,sub hr,?_,iso _ hr⟩,?_⟩
  · intro z
    have m : r ∈ yLost S := mem_filter.mpr ⟨mem_inter.mpr ⟨sub hr,rs⟩,z⟩
    rw [loss] at m
    exact notMem_empty _ m
  intro n
  exact iso _ (by by_contra w; exact no (mem_sdiff.mpr ⟨n,w⟩))

private def yFamily (J : ℕ → Pt) := yAll.image J
private def yToggle (A : Pt) (x : ℕ) := (A \ {x}) ∪ ({x} \ A)
private def ySep (x y z : ℕ) (A : Pt) :=
  (x ∈ A ↔ y ∉ A) ∧ (x ∈ A ↔ z ∉ A)
private def yNo (F : Fam) :=
  ¬ ∃ W ∈ F.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ uD, 0 < m x) ∧
    ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ uD, m x

private structure YCtx (S : Pt) (J : ℕ → Pt) : Prop extends YFacts where
  sub : S ⊆ uD
  rule : yRule (yBad S)
  old : ∀ r ∈ yAll, r ∉ yBad S → J r = uRow r
  flip : ∀ r ∈ yBad S, ∃ t ∈ S, J r = yToggle (uRow r) t
  test : ∀ x ∈ uD, ∀ y ∈ uD, ∀ z ∈ uD, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ ((yFamily J).filter (ySep x y z)).card
  no : yNo (yFamily J)

variable {J : ℕ → Pt}

private lemma yPar (r : ℕ) : yRoot r ∈ yAll :=
  mem_range.mpr ((Nat.mod_lt r (by decide : 0 < 35)).trans (by decide))
private lemma yAllB (hr : r ∈ yBad S) : r ∈ yAll := (mem_filter.mp hr).1
private lemma yGain (h : YCtx S J) (ha : j ∈ yAll) (oj : x ∉ uRow j) (nj : x ∈ J j) :
    j ∈ yBad S ∧ x ∈ S ∧ J j = insert x (uRow j) := by
  have e : j ∈ yBad S := by
    by_contra n
    rw [h.old j ha n] at nj
    contradiction
  obtain ⟨v,vs,rj⟩ := h.flip _ e
  rw [rj] at nj
  simp only [yToggle,mem_union,mem_sdiff,mem_singleton,oj,not_false_eq_true,false_and,
    and_true,false_or] at nj
  subst v
  exact ⟨e,vs,rj.trans (by ext z; by_cases eq : z = x <;> simp [eq,yToggle,oj])⟩

private lemma yOutside (h : YCtx S J) (ha : j ∈ yAll) (ns : x ∉ S) :
    x ∈ J j ↔ x ∈ uRow j := by
  by_cases b : j ∈ yBad S
  · obtain ⟨t,ts,q⟩ := h.flip _ b
    have ne : x ≠ t := by rintro rfl; contradiction
    simp [q,yToggle,ne]
  rw [h.old _ ha b]

private lemma yEach (h : YCtx S J) (ha : j ∈ yAll) :
    J j ⊆ uD ∧ (J j).card ≤ 16 := by
  have a := uSub h.toCheck1 _ (mem_range.mp ha)
  have b := (uSize h.toCheck1 _ (mem_range.mp ha)).1
  by_cases n : j ∈ yBad S
  · obtain ⟨t,ts,q⟩ := h.flip _ n
    have p : J j ⊆ insert t (uRow j) := by
      rw [q]
      intro i hi
      simp only [yToggle,mem_union,mem_sdiff,mem_singleton,mem_insert] at hi ⊢
      tauto
    exact ⟨p.trans (insert_subset_iff.mpr ⟨h.sub ts,a⟩),
      (card_le_card p).trans ((card_insert_le t _).trans (by omega))⟩
  rw [h.old _ ha n]
  exact ⟨a,by omega⟩

private lemma yFam (ha : j ∈ yAll) : J j ∈ yFamily J := mem_image_of_mem J ha
private lemma ySpan (h : YCtx S J) (a : A ∈ yFamily J) : A ⊆ uD ∧ A.card ≤ 16 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp a
  exact yEach h hi

private lemma yTrip (h : YCtx S J) (dx : x ∈ uD) (dy : y ∈ uD) (dz : z ∈ uD)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (r : ℕ)
    (f : ∀ j ∈ yAll, ySep x y z (J j) → j = r) : False := by
  have sub : (yFamily J).filter (ySep x y z) ⊆ {J r} := by
    intro U hU
    obtain ⟨u,p⟩ := mem_filter.mp hU
    obtain ⟨i,hi,rfl⟩ := mem_image.mp u
    exact mem_singleton.mpr (congrArg J (f i hi p))
  have le := (h.test _ dx _ dy _ dz xy xz yz).trans (card_le_card sub)
  simp at le

private lemma yTwo (h : YCtx S J) (i : ℕ) (_hi : i ∈ yAll) (l : 35 ≤ i) :
    i ∉ yBad S ∨ yRoot i ∉ yBad S := by
  by_cases b : i ∈ yBad S
  · right
    intro v
    have lo : yRoot i < 35 := Nat.mod_lt _ (by decide)
    rcases h.rule with a|a
    · have eq := a i b _ v (show yRoot (yRoot i) = yRoot i from Nat.mod_eq_of_lt lo)
      omega
    exact not_le.mpr lo (mem_Ico.mp (a v)).1
  exact Or.inl b
private lemma yStay (h : YCtx S J) (iso : yIso (yBad S) r) (hr : r ∈ yShort) :
    J (yRoot r) = uRow (yRoot r) := by
  refine h.old _ (yPar _) ?_
  intro b
  have lo : yRoot r < 35 := Nat.mod_lt _ (by decide)
  have e := iso _ b (Nat.mod_eq_of_lt lo)
  exact not_le.mpr lo (e.symm ▸ (mem_Ico.mp hr).1)

private lemma jySep (D : Finset ℕ) (W : Finset (Finset ℕ))
    (hn : ¬ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
      ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ D, m x) :
    ∃ c : Finset ℕ → ℝ, (∃ U ∈ W, c U ≠ 0) ∧
      ∀ x ∈ D, ∑ U ∈ W, (if x ∈ U then c U else -c U) ≤ 0 := by
  classical
  let L : ↥W → (ℕ → ℝ) →ₗ[ℝ] ℝ := fun U => {
    toFun := fun m => 2 * (∑ x ∈ U.val, m x) - ∑ x ∈ D, m x
    map_add' := by intros; simp only [Pi.add_apply, sum_add_distrib]; ring
    map_smul' := by
      intros
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, RingHom.id_apply]
      ring }
  let K := ⨅ U, (L U).ker
  let P := {m : ℕ → ℝ | ∀ x ∈ D, 0 < m x}
  have hp : Convex ℝ P := by
    rw [convex_iff_forall_pos]
    intro a ha b hb r s hr hs _ x hx
    exact add_pos (mul_pos hr (ha x hx)) (mul_pos hs (hb x hx))
  have ho : IsOpen P := by
    have he : P = ⋂ x ∈ D, {m : ℕ → ℝ | 0 < m x} := by ext; simp [P]
    rw [he]
    exact isOpen_biInter_finset fun x _ => isOpen_lt continuous_const (continuous_apply x)
  have hd : Disjoint P (K : Set (ℕ → ℝ)) := by
    apply Set.disjoint_left.mpr
    intro m hm hk
    apply hn
    refine ⟨m, hm, fun U hU => sub_eq_zero.mp ?_⟩
    exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hk ⟨U,hU⟩)
  obtain ⟨f, u, hneg, hker⟩ := geometric_hahn_banach_open hp ho K.convex hd
  have hu : u ≤ 0 := by simpa using hker 0 K.zero_mem
  have hvan : K ≤ f.toLinearMap.ker := by
    intro m hm
    change f m = 0
    by_contra hne
    have h := hker _ (K.smul_mem ((u - 1) / f m) hm)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h
    linarith
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (mem_span_of_iInf_ker_le_ker (L := L) hvan)
  let c := fun U => if h : U ∈ W then a ⟨U,h⟩ else 0
  have hrepr (m : ℕ → ℝ) :
      f m = ∑ U ∈ W, c U * (2 * (∑ x ∈ U, m x) - ∑ x ∈ D, m x) := by
    change f.toLinearMap m = _
    rw [← ha, LinearMap.sum_apply, ← sum_attach W]
    exact sum_congr rfl fun U _ => by simp [c, L]
  let v : ℕ → ℝ := fun _ => 1
  have hv := (hneg v (fun _ _ => one_pos)).trans_le hu
  refine ⟨c, ?_, ?_⟩
  · by_contra! h
    rw [hrepr, sum_eq_zero (fun U hU => by rw [h U hU, zero_mul])] at hv
    exact lt_irrefl _ hv
  intro x hx
  let e : ℕ → ℝ := fun y => if y = x then 1 else 0
  have hle : f e ≤ 0 := by
    by_contra! ht
    let r := -f v / f e
    have hr : 0 < r := div_pos (neg_pos.mpr hv) ht
    have hmem : v + r • e ∈ P := by
      intro y _
      change 0 < 1 + r * (if y = x then (1:ℝ) else 0)
      exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hr.le (by split <;> simp))
    have hl := (hneg _ hmem).trans_le hu
    rw [map_add, map_smul, smul_eq_mul, show r * f e = -f v from
      div_mul_cancel₀ _ ht.ne', add_neg_cancel] at hl
    exact lt_irrefl _ hl
  rw [hrepr] at hle
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hle
  intro U _
  by_cases h : x ∈ U <;> simp [e, h, hx, sum_ite_eq']; ring


-- A local obstruction. Three private points force three nonpositive
-- multipliers. The fourth row sticks out of each of the other three.
private def yPrivate (A B C V : Pt) :=
  (∃ y ∈ A, y ∉ B ∧ y ∉ C ∧ y ∉ V) ∧ ¬ V ⊆ A

private lemma yDualCore {a b c d : ℝ} (e : a+b+c+d = 0)
    (u : a ≤ 0) (v : b ≤ 0) (w : c ≤ 0)
    (m : (-a) + (if x ∈ B then b else -b) + (if x ∈ C then c else -c) + d ≤ 0) : a = 0 := by
  split_ifs at m <;> linarith

private lemma yBlock (h : YCtx S J)
    (fa : A ∈ yFamily J) (fb : B ∈ yFamily J) (fc : C ∈ yFamily J) (fv : V ∈ yFamily J)
    (xa : x ∈ A) (xb : x ∈ B) (xc : x ∈ C) (xv : x ∈ V)
    (p : yPrivate A B C V) (q : yPrivate B C A V) (r : yPrivate C A B V) : False := by
  obtain ⟨sa,na⟩ := ySpan h fa
  obtain ⟨sb,nb⟩ := ySpan h fb
  obtain ⟨sc,nc⟩ := ySpan h fc
  obtain ⟨sv,nv⟩ := ySpan h fv
  obtain ⟨⟨a,aa,ab,ac,av⟩,an⟩ := p
  obtain ⟨⟨b,bb,bc,ba,bv⟩,bn⟩ := q
  obtain ⟨⟨c,cc,ca,cb,cv⟩,cn⟩ := r
  have nab : A ≠ B := fun e => ab (e ▸ aa)
  have nac : A ≠ C := fun e => ac (e ▸ aa)
  have nav : A ≠ V := fun e => av (e ▸ aa)
  have nbc : B ≠ C := fun e => bc (e ▸ bb)
  have nbv : B ≠ V := fun e => bv (e ▸ bb)
  have ncv : C ≠ V := fun e => cv (e ▸ cc)
  let T := ({A,B,C,V} : Fam)
  have sub : T ⊆ yFamily J := by simp [T,insert_subset_iff,fa,fb,fc,fv]
  have card : T.card = 4 := by simp [T,nab,nac,nav,nbc,nbv,ncv]
  obtain ⟨d,⟨P,j,n⟩,hh⟩ := jySep uD T (fun k => h.no ⟨T,mem_powerset.mpr sub,card,k⟩)
  have point (i : ℕ) (di : i ∈ uD) :
      (if i ∈ A then d A else -d A) + (if i ∈ B then d B else -d B) +
      (if i ∈ C then d C else -d C) + (if i ∈ V then d V else -d V) ≤ 0 := by
    have z := hh i di
    simpa only [T,sum_insert,mem_insert,mem_singleton,nab,nac,nav,nbc,nbv,ncv,or_self,
      not_false_eq_true,sum_singleton,add_assoc] using z
  have lt : (A ∪ B ∪ C ∪ V).card < uD.card := by
    have t1 := card_union_le A B
    have t2 := card_union_le (A ∪ B) C
    have t3 := card_union_le (A ∪ B ∪ C) V
    have t4 := uDim
    omega
  obtain ⟨y,dy,ny⟩ := exists_mem_notMem_of_card_lt_card lt
  simp only [mem_union,not_or] at ny
  have a1 := point x (sa xa)
  have a2 := point y dy
  have a3 := point a (sa aa)
  have a4 := point b (sb bb)
  have a5 := point c (sc cc)
  simp only [xa,xb,xc,xv,ny.1.1.1,ny.1.1.2,ny.1.2,ny.2,aa,ab,ac,av,bb,bc,ba,bv,cc,ca,cb,cv,
    ite_true,ite_false] at a1 a2 a3 a4 a5
  have e : d A + d B + d C + d V = 0 := by linarith only [a1,a2]
  have u : d A ≤ 0 := by linarith only [e,a3]
  have v : d B ≤ 0 := by linarith only [e,a4]
  have w : d C ≤ 0 := by linarith only [e,a5]
  obtain ⟨i,iv,ia⟩ := not_subset.mp an
  obtain ⟨k,kv,kb⟩ := not_subset.mp bn
  obtain ⟨l,lv,lc⟩ := not_subset.mp cn
  have u1 := point i (sv iv)
  have u2 := point k (sv kv)
  have u3 := point l (sv lv)
  simp only [iv,ia,kv,kb,lv,lc,ite_true,ite_false] at u1 u2 u3
  have z1 := yDualCore e u v w u1
  have z2 : d B = 0 := by split_ifs at u2 <;> linarith only [u2,e,u,v,w]
  have z3 : d C = 0 := by split_ifs at u3 <;> linarith only [u3,e,u,v,w]
  have z4 : d V = 0 := by linarith only [e,z1,z2,z3]
  simp only [T,mem_insert,mem_singleton] at j
  apply n
  rcases j with nj|nj|nj|nj
  · rw [nj,z1]
  · rw [nj,z2]
  · rw [nj,z3]
  · rw [nj,z4]

-- For each representative we only need a lower and an upper set.
private abbrev YMask := ℕ × ℕ
private def ySame (m : ℕ) : YMask := (m,m)
private def yExact (i : ℕ) := ySame (uM i)
private def yBand (i : ℕ) : YMask := (uM i, uM (yRoot i))
private def yArm (i j : ℕ) : YMask :=
  if yRoot i = yRoot j then yExact i else yBand i
private def yAdd (r x : ℕ) := uM r ||| 2^x
private def yOutsideMask (a b c : YMask) (u : ℕ) : Bool :=
  uNon (uDiff a.1 (b.2 ||| c.2 ||| u)) && uNon (uDiff u a.2)
private def yBlocked (a b c : YMask) (u : ℕ) : Bool :=
  yOutsideMask a b c u && yOutsideMask b c a u && yOutsideMask c a b u

private def yChild (x j : ℕ) :=
  decide (35 ≤ j) && decide (j < 175) && (uM j).testBit x
private def yDeep (x j : ℕ) := decide (105 ≤ j) && yChild x j
private def yAlways (x j : ℕ) :=
  yBlocked (yArm (yPair x) j) (yArm (yB x) j) (yArm (yC x) j) (yAdd j x)
private def yStrong (x j : ℕ) :=
  yBlocked (yExact (yRoot (yPair x))) (yArm (yB x) j) (yArm (yC x) j) (yAdd j x)
private def yClos (x j : ℕ) :=
  (uM j).testBit x ||
    (((decide (x < 105) && (uM j).testBit (x % 35)) || yAlways x j) &&
      (decide (105 ≤ x) || yRoot j == yRoot (yPair x) || yStrong x j))
private def yGainCert (x : ℕ) :=
  !uOK x || decide (x < 35) ||
    (yChild x (yPair x) && yDeep x (yB x) && yDeep x (yC x) &&
     (decide (x < 105) || decide (105 ≤ yPair x)) &&
     (List.range 175).all (yClos x))

private def yCross (r t : ℕ) :=
  !uOK t || (uM r).testBit t || t == yRoot r || t == yX r ||
    (if (uM (yRoot r)).testBit t then
      decide (35 ≤ t) && !(uM r).testBit (t % 35)
    else yBlocked (yExact (yRoot r)) (yBand (yB (yW r))) (yBand (yC (yW r))) (yAdd r t))

private def yLeft (t : ℕ) := 35 + (t+29) % 35
private def yRight (t : ℕ) := 70 + (t+34) % 35
private def yTogether (r t j : ℕ) :=
  !(uM j).testBit (yW (yNext r)) || (uM j).testBit (yZ r) ||
  (!(uM j).testBit t && yBlocked (yArm (yLeft t) r) (yArm (yRight t) r)
      (ySame (yAdd r t)) (yAdd j t))
private def yLast (r t : ℕ) :=
  decide (t < 35) && (uM (yRoot r)).testBit t && yChild t (yLeft t) && yChild t (yRight t) &&
  (List.range 175).all (yTogether r t)
private def yAtShort (r : ℕ) :=
  !decide (r ∈ yShort) ||
  (yPair (yW r) == r && (List.range 175).all (yCross r) &&
    yLast r (yRoot r) && yLast r (yX r) &&
    decide (yCol (yZ r) ⊆ {yZ r,yRoot r,r,yRoot (yNext r),yNext r}) &&
    decide (yCol (yW r) ⊆ {yRoot r,r,yRoot (yB (yW r)),yB (yW r),yRoot (yC (yW r)),yC (yW r)}))

private def yRep (J : ℕ → Pt) (x : ℕ) (a : YMask) :=
  ∃ A ∈ yFamily J, x ∈ A ∧ uSet a.1 ⊆ A ∧ A ⊆ uSet a.2

private lemma yReal {a b c : YMask} (pa : uSet a.1 ⊆ A) (qa : A ⊆ uSet a.2)
    (qb : B ⊆ uSet b.2) (qc : C ⊆ uSet c.2) (yes : yOutsideMask a b c u = true) :
    yPrivate A B C (uSet u) := by
  simp only [yOutsideMask,Bool.and_eq_true,uHas,uMinus,uOr] at yes
  obtain ⟨⟨i,hi⟩,⟨k,hk⟩⟩ := yes
  simp only [mem_sdiff,mem_union,not_or] at hi hk
  exact ⟨⟨i,pa hi.1,fun w => hi.2.1.1 (qb w),fun w => hi.2.1.2 (qc w),hi.2.2⟩,
    fun w => hk.2 (qa (w hk.1))⟩

private lemma yElim (h : YCtx S J) {a b c : YMask} (ra : yRep J x a) (rb : yRep J x b)
    (rc : yRep J x c) (fv : uSet u ∈ yFamily J) (xv : x ∈ uSet u)
    (e : yBlocked a b c u = true) : False := by
  obtain ⟨A,fa,xa,pa,qa⟩ := ra
  obtain ⟨B,fb,xb,pb,qb⟩ := rb
  obtain ⟨C,fc,xc,pc,qc⟩ := rc
  simp only [yBlocked,Bool.and_eq_true] at e
  exact yBlock h fa fb fc fv xa xb xc xv (yReal pa qa qb qc e.1.1)
    (yReal pb qb qc qa e.1.2) (yReal pc qc qa qb e.2)

private lemma yRefl (fv : uSet u ∈ yFamily J) (xv : x ∈ uSet u) : yRep J x (ySame u) :=
  ⟨_,fv,xv,Subset.rfl,Subset.rfl⟩

private lemma yUnion (r : ℕ) (hx : x ∈ uD) : uSet (yAdd r x) = insert x (uRow r) := by
  rw [yAdd,uOr,uSingle (uOKD.mp hx).1,union_singleton,uRow]
private lemma yInserted (a : j ∈ yAll) (dx : x ∈ uD) (e : J j = insert x (uRow j)) :
    uSet (yAdd j x) ∈ yFamily J ∧ x ∈ uSet (yAdd j x) := by
  rw [yUnion j dx]
  exact ⟨e ▸ yFam a,mem_insert_self _ _⟩

private lemma yChildI (h : YFacts) (dx : x ∈ uD) (ch : yChild x i = true) :
    35 ≤ i ∧ i ∈ yAll ∧ x ∈ uRow i ∧ uRow i ⊆ uRow (yRoot i) := by
  simp only [yChild,Bool.and_eq_true,decide_eq_true_eq] at ch
  exact ⟨ch.1.1,mem_range.mpr ch.1.2,uSetMem.mpr ⟨(uOKD.mp dx).1,ch.2⟩,
    (uSize h.toCheck1 i ch.1.2).2⟩

private lemma yBands (h : YCtx S J) (dx : x ∈ uD) (ch : yChild x i = true) :
    yRep J x (yBand i) := by
  obtain ⟨a,b,c,d⟩ := yChildI h.toYFacts dx ch
  rcases yTwo h i b a with n|n
  · have f := yFam (J:=J) b
    rw [h.old _ b n] at f
    exact ⟨_,f,c,Subset.rfl,d⟩
  have f := yFam (J:=J) (yPar i)
  rw [h.old _ (yPar _) n] at f
  exact ⟨_,f,d c,d,Subset.rfl⟩

private lemma yArms (h : YCtx S J) (dx : x ∈ uD) (ch : yChild x i = true)
    (ne : i ≠ j) (jb : j ∈ yBad S)
    (ok : yIso (yBad S) j ∨ 105 ≤ i) : yRep J x (yArm i j) := by
  unfold yArm
  split
  · rename_i e
    obtain ⟨_,a,p,_⟩ := yChildI h.toYFacts dx ch
    have f := yFam (J:=J) a
    have n : i ∉ yBad S := by
      intro ib
      rcases ok with alt|alt
      · exact ne (alt i ib e)
      rcases h.rule with rule|rule
      · exact ne (rule _ jb i ib e)
      exact not_le.mpr (mem_Ico.mp (rule ib)).2 alt
    rw [h.old _ a n] at f
    exact yRefl f p
  exact yBands h dx ch

private lemma yNe (h : YFacts) (dx : x ∈ uD) (ch : yChild x i = true)
    (nj : x ∉ uRow j) : i ≠ j := fun e => nj (e ▸ (yChildI h dx ch).2.2.1)

private structure YGrid : Prop where
  gains : (List.range 175).all yGainCert = true
  rows : (List.range 175).all yAtShort = true

private structure YPos (x : ℕ) : Prop where
  a : yChild x (yPair x) = true
  b : yChild x (yB x) = true
  c : yChild x (yC x) = true
  ba : 105 ≤ yB x
  ca : 105 ≤ yC x
  aa : x < 105 ∨ 105 ≤ yPair x
  test : ∀ j < 175, yClos x j = true

private structure YPlace (r : ℕ) : Prop where
  w : yPair (yW r) = r
  cross : ∀ t < 175, yCross r t = true
  l : yLast r (yRoot r) = true
  v : yLast r (yX r) = true
  zcol : yCol (yZ r) ⊆ {yZ r,yRoot r,r,yRoot (yNext r),yNext r}
  wcol : yCol (yW r) ⊆ {yRoot r,r,yRoot (yB (yW r)),yB (yW r),yRoot (yC (yW r)),yC (yW r)}

private lemma yPosition (g : YGrid) (dx : x ∈ uD) (lo : 35 ≤ x) : YPos x := by
  obtain ⟨lt,ok⟩ := uOKD.mp dx
  have a := List.all_eq_true.mp g.gains x (List.mem_range.mpr lt)
  simp only [yGainCert,ok,Bool.not_true,Bool.or_eq_true,Bool.false_eq_true,false_or,
    decide_eq_true_eq,not_lt.mpr lo,Bool.and_eq_true,yDeep,List.all_eq_true,List.mem_range] at a
  exact ⟨a.1.1.1.1,a.1.1.1.2.2,a.1.1.2.2,a.1.1.1.2.1,a.1.1.2.1,a.1.2,a.2⟩

private lemma yPlace (g : YGrid) (hr : r ∈ yShort) : YPlace r := by
  have a := List.all_eq_true.mp g.rows r (List.mem_range.mpr (mem_range.mp (yRangeA _ hr)))
  simp only [yAtShort,hr,decide_true,Bool.not_true,Bool.false_or,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq,List.all_eq_true,List.mem_range] at a
  exact ⟨a.1.1.1.1.1,a.1.1.1.1.2,a.1.1.1.2,a.1.1.2,a.1.2,a.2⟩

private lemma yAtW (h : YFacts) (hr : r ∈ yShort) : yW r ∈ uD ∧ yZ r ∈ uD := by
  have a := uSub h.toCheck1 r (mem_range.mp (yRangeA _ hr))
  rw [(yPairData h hr).1] at a
  exact ⟨a (by simp),a (by simp)⟩

private lemma yTestGain (p : YPos x) (dj : j ∈ yAll) (dx : x ∈ uD) (nx : x ∉ uRow j) :
    ((x < 105 ∧ x % 35 ∈ uRow j) ∨ yAlways x j = true) ∧
    ((105 ≤ x ∨ yRoot j = yRoot (yPair x)) ∨ yStrong x j = true) := by
  have l := (uOKD.mp dx).1
  have k : x % 35 < 175 := (Nat.mod_lt _ (by decide : 0 < 35)).trans (by decide)
  have m := p.test j (mem_range.mp dj)
  simp only [uRow,uSetMem,l,true_and] at nx
  simp only [yClos,Bool.or_eq_true,nx,Bool.false_eq_true,false_or,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at m
  simpa only [uRow,uSetMem,k,true_and] using m

-- No new membership in a tail column. In a middle column a gain
-- must already contain the corresponding point from the first layer.
private lemma yPrevent (h : YCtx S J) (g : YGrid) (dx : x ∈ uD) (lo : 35 ≤ x)
    (dj : j ∈ yAll) (nx : x ∉ uRow j) (jx : x ∈ J j)
    (ok : yIso (yBad S) j ∨ 105 ≤ x) : x < 105 ∧ x % 35 ∈ uRow j := by
  have p := yPosition g dx lo
  obtain ⟨jb,_,add⟩ := yGain h dj nx jx
  obtain ⟨f,m⟩ := yInserted dj dx add
  refine (yTestGain p dj dx nx).1.resolve_right fun y => ?_
  have a : yIso (yBad S) j ∨ 105 ≤ yPair x :=
    ok.imp_right fun l => p.aa.resolve_left (not_lt.mpr l)
  exact yElim h
    (yArms h dx p.a (yNe h.toYFacts dx p.a nx) jb a)
    (yArms h dx p.b (yNe h.toYFacts dx p.b nx) jb (Or.inr p.ba))
    (yArms h dx p.c (yNe h.toYFacts dx p.c nx) jb (Or.inr p.ca)) f m y

private lemma yRetain (h : YCtx S J) (g : YGrid) (fit : yFit S r)
    (dj : j ∈ yAll) (wj : yW r ∈ J j) : yW r ∈ uRow j := by
  obtain ⟨hr,rb,_,iso⟩ := fit
  have dx := (yAtW h.toYFacts hr).1
  have range := yShortRange hr
  have p := yPosition g dx range.2.1
  have rh := yPlace g hr
  by_contra nx
  obtain ⟨jb,_,add⟩ := yGain h dj nx wj
  obtain ⟨f,m⟩ := yInserted dj dx add
  have jp : yRoot j ≠ yRoot (yPair (yW r)) := by
    rw [rh.w]
    intro a
    have eq := iso j jb a
    rw [eq,(yPairData h.toYFacts hr).1] at nx
    exact nx (by simp)
  have y := (yTestGain p dj dx nx).2.resolve_left (not_or.mpr ⟨not_le.mpr range.2.2.1,jp⟩)
  have rp : yRep J (yW r) (yExact (yRoot (yPair (yW r)))) := by
    have a := yFam (J:=J) (yPar r)
    rw [yStay h iso hr] at a
    rw [rh.w]
    have n := (uSize h.toCheck1 _ (mem_range.mp (yRangeA _ hr))).2
    exact yRefl a (n (by rw [(yPairData h.toYFacts hr).1];simp))
  exact yElim h rp
    (yArms h dx p.b (yNe h.toYFacts dx p.b nx) jb (Or.inr p.ba))
    (yArms h dx p.c (yNe h.toYFacts dx p.c nx) jb (Or.inr p.ca)) f m y

private def yTable : List (ℕ × ℕ × ℕ × ℕ) := [
  (130,144,113,133),
  (131,145,114,134),
  (132,146,135,150),
  (133,147,116,136),
  (134,148,117,137),
  (135,149,118,138),
  (136,150,119,139),
  (137,151,120,155),
  (138,152,106,121),
  (139,153,107,122),
  (154,169,108,123),
  (106,155,124,159),
  (107,156,110,125),
  (108,157,111,126),
  (158,173,112,127),
  (110,159,113,128),
  (111,140,114,164),
  (112,141,130,165),
  (113,142,116,131),
  (114,143,117,132),
  (144,164,118,133),
  (116,145,119,134),
  (117,146,120,135),
  (118,147,121,136),
  (119,148,122,137),
  (120,149,123,138),
  (121,150,124,139),
  (122,151,125,140),
  (123,152,106,126),
  (124,153,107,127),
  (125,154,108,128),
  (126,140,144,88),
  (127,141,110,130),
  (128,142,111,131),
  (143,158,112,132),
  (116,145,112,127),
  (117,146,113,128),
  (118,147,114,164),
  (119,148,130,165),
  (120,149,116,131),
  (121,150,117,132),
  (122,151,118,133),
  (123,152,119,134),
  (124,153,120,135),
  (125,154,121,136),
  (126,140,122,137),
  (127,141,123,138),
  (128,142,124,139),
  (143,158,125,140),
  (130,144,106,126),
  (131,145,107,127),
  (132,146,108,128),
  (133,147,144,37),
  (134,148,110,130),
  (135,149,111,131),
  (136,150,112,132),
  (137,151,113,133),
  (138,152,114,134),
  (139,153,135,150),
  (154,169,116,136),
  (106,155,117,137),
  (107,156,118,138),
  (108,157,119,139),
  (158,173,120,155),
  (110,159,106,121),
  (111,140,107,122),
  (112,141,108,123),
  (113,142,124,159),
  (114,143,110,125),
  (144,164,111,126)]

private def yList (r : ℕ) := yTable[r - 35]?.getD (0,0,0,0)
private def yApt (i w y z : ℕ) :=
  decide (105 ≤ y) && decide (35 ≤ z) && (y != z) && (y != w) && (z != w) &&
   decide (y ∈ uRow i) && decide (z ∈ uRow i)
private def ySeparate (y z : ℕ) :=
  (y != z) && decide (yCol y ∩ yCol z = ∅) &&
    (decide (105 ≤ z) || decide (yCol y ∩ yCol (z % 35) = ∅))
private def yFind (r : ℕ) :=
  let p := yList r
  let a := p.1
  let b := p.2.1
  let c := p.2.2.1
  let d := p.2.2.2
  !decide (r ∈ yShort) ||
    (yApt (yB (yW r)) (yW r) a b && decide (105 ≤ b) &&
    yApt (yC (yW r)) (yW r) c d &&
    ySeparate a c && ySeparate a d && ySeparate b c && ySeparate b d)

private def yHeld (J : ℕ → Pt) (i x : ℕ) := x ∈ J i ∧ x ∈ J (yRoot i)
private lemma yKeep (h : YCtx S J) (hi : i ∈ yAll) (xy : x ≠ y) (ix : x ∈ uRow i)
    (iy : y ∈ uRow i) (nx : x ∉ J i) : y ∈ J i ∧ i ∈ yBad S := by
  have b : i ∈ yBad S := by
    by_contra p
    rw [h.old _ hi p] at nx
    contradiction
  obtain ⟨t,_,e⟩ := h.flip _ b
  have tx : x = t := by
    by_contra n
    rw [e] at nx
    exact nx (mem_union_left _ (mem_sdiff.mpr ⟨ix,fun w => n (mem_singleton.mp w)⟩))
  rw [e,← tx]
  exact ⟨mem_union_left _ (mem_sdiff.mpr ⟨iy,fun w => xy (mem_singleton.mp w).symm⟩),b⟩

private lemma yFindTwo (h : YCtx S J) (hi : i ∈ yLong)
    (a : yApt i w x y = true) :
    ∃ z, (z = x ∨ z = y) ∧ z ∈ uD ∧ z ≠ w ∧ yHeld J i z ∧
        35 ≤ z ∧ (105 ≤ z ∨ yApart (yBad S)) := by
  simp only [yApt,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at a
  obtain ⟨⟨⟨⟨⟨⟨lx,ly⟩,xy⟩,xw⟩,yw⟩,ix⟩,iy⟩ := a
  have all := yRangeB _ hi
  have lo := (mem_Ico.mp hi).1
  have sub := (uSize h.toCheck1 i (mem_range.mp all)).2
  have dom := uSub h.toCheck1 i (mem_range.mp all)
  by_cases n : yHeld J i x
  · exact ⟨x,Or.inl rfl,dom ix,xw,n,by omega,Or.inl lx⟩
  refine ⟨y,Or.inr rfl,dom iy,yw,?_,ly,Or.inr ?_⟩
  · have q := yTwo h i all (by omega)
    unfold yHeld at n
    rcases not_and_or.mp n with e|e
    · obtain ⟨j,b⟩ := yKeep h all xy ix iy e
      exact ⟨j,by rw [h.old _ (yPar i) (q.resolve_left (not_not.mpr b))];exact sub iy⟩
    obtain ⟨j,b⟩ := yKeep h (yPar i) xy (sub ix) (sub iy) e
    exact ⟨by rw [h.old _ all (q.resolve_right (not_not.mpr b))];exact iy,j⟩
  rcases h.rule with a|a
  · exact a
  exfalso
  have np : yRoot i ∉ yBad S := fun k =>
    not_le.mpr (Nat.mod_lt i (by decide : 0 < 35)) (mem_Ico.mp (a k)).1
  have ni : i ∉ yBad S := fun k => not_le.mpr (mem_Ico.mp (a k)).2 lo
  exact n ⟨by rw [h.old i all ni];exact ix,by rw [h.old _ (yPar i) np];exact sub ix⟩

private lemma yDisjoint (h : YCtx S J) (g : YGrid) (dy : y ∈ uD) (dv : v ∈ uD)
    (hy : 105 ≤ y) (hv : 35 ≤ v) (safe : 105 ≤ v ∨ yApart (yBad S))
    (cert : ySeparate y v = true) :
    y ≠ v ∧ ∀ j ∈ yAll, y ∈ J j → v ∉ J j := by
  simp only [ySeparate,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at cert
  obtain ⟨⟨ne,eq⟩,alt⟩ := cert
  refine ⟨ne,?_⟩
  intro j dj yj vj
  have oy : y ∈ uRow j := by
    by_contra no
    exact not_lt.mpr hy (yPrevent h g dy (by omega) dj no yj (Or.inr hy)).1
  have cy := (yColR (uOKD.mp dy).1 (mem_range.mp dj)).mpr oy
  have nv : v ∉ uRow j := by
    intro ov
    have p := mem_inter.mpr ⟨cy,(yColR (uOKD.mp dv).1 (mem_range.mp dj)).mpr ov⟩
    rw [eq] at p
    exact notMem_empty _ p
  have b := (yGain h dj nv vj).1
  obtain ⟨lt,oj⟩ := yPrevent h g dv hv dj nv vj (safe.symm.imp_left fun a => a j b)
  have l : v % 35 < 175 := lt_trans (Nat.mod_lt _ (by decide : 0 < 35)) (by decide)
  have p := mem_inter.mpr ⟨cy,(yColR l (mem_range.mp dj)).mpr oj⟩
  rw [alt.resolve_left (not_le.mpr lt)] at p
  exact notMem_empty _ p

private lemma yDeepMem (h : YFacts) (dx : x ∈ uD) (a : 105 ≤ i) (b : yChild x i = true) :
    i ∈ yLong :=
  mem_Ico.mpr ⟨a,mem_range.mp (yChildI h dx b).2.1⟩

private def yChoices := (List.range 175).all yFind = true

private lemma yTwoWitness (h : YCtx S J) (g : YGrid) (t : yChoices) (hr : r ∈ yShort) :
    ∃ y v, y ∈ uD ∧ v ∈ uD ∧ yW r ≠ y ∧ yW r ≠ v ∧ y ≠ v ∧
      yHeld J (yB (yW r)) y ∧ yHeld J (yC (yW r)) v ∧
      ∀ j ∈ yAll, y ∈ J j → v ∉ J j := by
  have dx := (yAtW h.toYFacts hr).1
  have p := yPosition g dx (yShortRange hr).2.1
  have k := List.all_eq_true.mp t r (List.mem_range.mpr (mem_range.mp (yRangeA _ hr)))
  simp only [yFind,hr,decide_true,Bool.not_true,Bool.false_or,Bool.and_eq_true,
    decide_eq_true_eq] at k
  obtain ⟨⟨⟨⟨⟨⟨a,l⟩,b⟩,k1⟩,k2⟩,k3⟩,k4⟩ := k
  obtain ⟨y,hy,dy,ny,by1,_,_⟩ := yFindTwo h (yDeepMem h.toYFacts dx p.ba p.b) a
  obtain ⟨v,hv,dv,nv,by2,lv,ok⟩ := yFindTwo h (yDeepMem h.toYFacts dx p.ca p.c) b
  have ly : 105 ≤ y := by
    rcases hy with e|e
    · rw [e]
      simp only [yApt,Bool.and_eq_true,decide_eq_true_eq] at a
      exact a.1.1.1.1.1.1
    rw [e]
    exact l
  have c : ySeparate y v = true := by
    rcases hy with e|e <;> rcases hv with f|f <;> rw [e,f]
    · exact k1
    · exact k2
    · exact k3
    · exact k4
  have e := yDisjoint h g dy dv ly lv ok c
  exact ⟨y,v,dy,dv,ny.symm,nv.symm,e.1,by1,by2,e.2⟩

-- Removing the middle endpoint of a pair leaves only one row
-- separating it from two suitably chosen points in the other groups.
private lemma yMustKeep (h : YCtx S J) (g : YGrid) (t : yChoices) (fit : yFit S r) :
    yW r ∈ J r := by
  have hr := fit.1
  obtain ⟨y,v,dy,dv,xy,xv,yv,hy,hv,sep⟩ := yTwoWitness h g t hr
  have dx := (yAtW h.toYFacts hr).1
  by_contra loss
  refine yTrip h dx dy dv xy xv yv (yRoot r) ?_
  intro j dj s
  have wx : yW r ∈ J j := by
    by_contra n
    have yy : y ∈ J j := by by_contra e;exact n (s.1.mpr e)
    exact n (s.2.mpr (sep j dj yy))
  have ny := s.1.mp wx
  have nv := s.2.mp wx
  have a := yRetain h g fit dj wx
  have l := (yPlace g hr).wcol ((yColR (uOKD.mp dx).1 (mem_range.mp dj)).mpr a)
  simp only [mem_insert,mem_singleton] at l
  rcases l with e|e|e|e|e|e
  · exact e
  · rw [e] at wx
    exact False.elim (loss wx)
  · rw [e] at ny
    exact False.elim (ny hy.2)
  · rw [e] at ny
    exact False.elim (ny hy.1)
  · rw [e] at nv
    exact False.elim (nv hv.2)
  rw [e] at nv
  exact False.elim (nv hv.1)

private lemma yMustAdd (h : YCtx S J) (g : YGrid) (t : yChoices) (fit : yFit S r) :
    ∃ x ∈ uD, x ∉ uRow r ∧ J r = insert x (uRow r) := by
  obtain ⟨x,dx,e⟩ := h.flip r fit.2.1
  have ne : x ≠ yZ r := fun eq => fit.2.2.1 (eq ▸ dx)
  have nw : x ≠ yW r := by
    intro eq
    have k := yMustKeep h g t fit
    rw [e,eq,(yPairData h.toYFacts fit.1).1] at k
    simp [yToggle] at k
  have n : x ∉ uRow r := by rw [(yPairData h.toYFacts fit.1).1];simp [ne,nw]
  have a : x ∈ J r := by rw [e];simp [yToggle,n]
  exact ⟨x,h.sub dx,n,(yGain h (yAllB fit.2.1) n a).2.2⟩

private lemma yOtherEnd (h : YCtx S J) (g : YGrid) (t : yChoices) (fit : yFit S r)
    (other : yNext r ∈ yBad S → yIso (yBad S) (yNext r)) :
    yW (yNext r) ∈ J (yNext r) ∧ yW (yNext r) ∈ J (yRoot (yNext r)) ∧
    ∀ j ∈ yAll, yW (yNext r) ∈ J j → yW (yNext r) ∈ uRow j := by
  have hr := (yPairData h.toYFacts fit.1).2.1
  have eq := (yPairData h.toYFacts hr).1
  have zo := (yPairData h.toYFacts fit.1).2.2.2.1
  have wz := (yShortRange hr).2.2.2
  have wzr : yW (yNext r) ∈ uRow (yNext r) := by rw [eq];simp
  have wp := (uSize h.toCheck1 _ (mem_range.mp (yRangeA _ hr))).2 wzr
  by_cases b : yNext r ∈ yBad S
  · have k : yFit S (yNext r) := ⟨hr,b,by rw [zo];exact fit.2.2.1,other b⟩
    exact ⟨yMustKeep h g t k,by rw [yStay h (other b) hr];exact wp,fun _ => yRetain h g k⟩
  have no : yW (yNext r) ∉ S := by
    intro ws
    have z : yZ (yNext r) ∉ S := by rw [zo];exact fit.2.2.1
    apply b
    apply mem_filter.mpr
    refine ⟨yRangeA _ hr,?_⟩
    have e : uRow (yNext r) ∩ S = {yW (yNext r)} := by
      rw [eq]
      ext i
      by_cases iy : i = yZ (yNext r)
      · simp [iy,z,wz]
      by_cases iw : i = yW (yNext r) <;> simp [iw,ws,iy]
    rw [e,card_singleton]
    exact odd_one
  exact ⟨(yOutside h (yRangeA _ hr) no).mpr wzr,(yOutside h (yPar _) no).mpr wp,
    fun _ dj => (yOutside h dj no).mp⟩

private lemma yAddedSite (h : YCtx S J) (g : YGrid) (fit : yFit S r) (dx : x ∈ uD)
    (nx : x ∉ uRow r) (add : J r = insert x (uRow r)) : yLast r x = true := by
  obtain ⟨hr,rb,_,iso⟩ := fit
  have d := yPlace g hr
  have dw := (yAtW h.toYFacts hr).1
  have p := yPosition g dw (yShortRange hr).2.1
  obtain ⟨lt,ok⟩ := uOKD.mp dx
  have k := d.cross x lt
  simp only [uRow,uSetMem,lt,true_and] at nx
  simp only [yCross,ok,Bool.not_true,Bool.or_eq_true,Bool.false_eq_true,false_or,
    nx,beq_iff_eq] at k
  rcases k with (e|e)|c
  · rw [e];exact d.l
  · rw [e];exact d.v
  split at c
  · simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at c
    have xy : x ∉ uRow r := by simpa only [uRow,uSetMem,lt,true_and]
    have w := yPrevent h g dx c.1 (yAllB rb) xy (by rw [add];simp) (Or.inl iso)
    exact False.elim (Bool.eq_false_iff.mp c.2 (uSetMem.mp w.2).2)
  have a := yFam (J:=J) (yPar r)
  rw [yStay h iso hr] at a
  have wr : yW r ∈ uRow r := by rw [(yPairData h.toYFacts hr).1];simp
  have wp : yW r ∈ uRow (yRoot r) := (uSize h.toCheck1 _ (mem_range.mp (yRangeA _ hr))).2 wr
  have m : yW r ∈ uSet (yAdd r x) := by rw [yUnion _ dx];exact mem_insert_of_mem wr
  exact False.elim (yElim h (yRefl a wp) (yBands h dw p.b) (yBands h dw p.c)
    (yInserted (yAllB rb) dx add).1 m c)

private lemma yNoJoin (h : YCtx S J) (fit : yFit S r) (dx : x ∈ uD) (nx : x ∉ uRow r)
    (add : J r = insert x (uRow r)) (l : yLast r x = true)
    (dj : j ∈ yAll) (oj : yW (yNext r) ∈ uRow j) (zj : yZ r ∉ uRow j)
    (xj : x ∈ J j) : False := by
  simp only [yLast,Bool.and_eq_true,List.all_eq_true,List.mem_range] at l
  have p := l.1.1.2
  have q := l.1.2
  have a := l.2 j (mem_range.mp dj)
  have zl := (yShortRange fit.1).1
  have no : ¬ (uM j).testBit (yZ r) = true :=
    fun k => zj (uSetMem.mpr ⟨by omega,k⟩)
  simp only [yTogether,(uSetMem.mp oj).2,Bool.not_true,Bool.false_or,
    no,Bool.and_eq_true,Bool.not_eq_true'] at a
  have nj : x ∉ uRow j := fun w => Bool.eq_false_iff.mp a.1 (uSetMem.mp w).2
  have aa := yInserted (yAllB fit.2.1) dx add
  have bb := yInserted dj dx (yGain h dj nj xj).2.2
  exact yElim h
    (yArms h dx p (yNe h.toYFacts dx p nx) fit.2.1 (Or.inl fit.2.2.2))
    (yArms h dx q (yNe h.toYFacts dx q nx) fit.2.1 (Or.inl fit.2.2.2))
    (yRefl aa.1 aa.2) bb.1 bb.2 a.2

-- The added point must now share the parent of the pair. The
-- opposite pair supplies a triple with at most one separator.
private lemma yConflict (h : YCtx S J) (g : YGrid) (t : yChoices) (fit : yFit S r)
    (other : yNext r ∈ yBad S → yIso (yBad S) (yNext r)) : False := by
  have hr := fit.1
  have iso := fit.2.2.2
  have nr := fit.2.2.1
  have p := yPlace g hr
  have dz := (yAtW h.toYFacts hr).2
  have rs := (yPairData h.toYFacts hr).2.1
  have do1 := (yAtW h.toYFacts rs).1
  obtain ⟨x,dx,nx,add⟩ := yMustAdd h g t fit
  obtain ⟨or1,or2,old⟩ := yOtherEnd h g t fit other
  have l := yAddedSite h g fit dx nx add
  have a := l
  simp only [yLast,Bool.and_eq_true,decide_eq_true_eq] at a
  have root : x ∈ J (yRoot r) := by
    rw [yStay h iso hr]
    exact uSetMem.mpr ⟨(uOKD.mp dx).1,a.1.1.1.2⟩
  have lt := (yShortRange hr).1
  have ow := (yShortRange rs).2.1
  have xlt := a.1.1.1.1
  have zx : yZ r ≠ x := fun e => nx (by rw [← e,(yPairData h.toYFacts hr).1];simp)
  refine yTrip h dz do1 dx (by omega) zx (by omega) (yZ r) ?_
  intro j dj sj
  have zj : yZ r ∈ J j := by
    by_contra n
    have oj : yW (yNext r) ∈ J j := by by_contra b;exact n (sj.1.mpr b)
    have xj : x ∈ J j := by by_contra b;exact n (sj.2.mpr b)
    exact yNoJoin h fit dx nx add l dj (old _ dj oj) (fun q => n ((yOutside h dj nr).mpr q)) xj
  have no := sj.1.mp zj
  have nt := sj.2.mp zj
  have c := p.zcol ((yColR (uOKD.mp dz).1 (mem_range.mp dj)).mpr ((yOutside h dj nr).mp zj))
  simp only [mem_insert,mem_singleton] at c
  rcases c with e|e|e|e|e
  · exact e
  · rw [e] at nt
    exact False.elim (nt root)
  · rw [e,add] at nt
    exact False.elim (nt (mem_insert_self _ _))
  · rw [e] at no
    exact False.elim (no or2)
  rw [e] at no
  exact False.elim (no or1)

private def yJ (S : Pt) (f : Pt → ℕ) (r : ℕ) :=
  if r ∈ yBad S then yToggle (uRow r) (f (uRow r)) else uRow r

private lemma yReindex (S : Pt) (f : Pt → ℕ) :
    (yAll.image uRow \ (yBad S).image uRow) ∪
      ((yBad S).image uRow).image (fun U => yToggle U (f U)) = yFamily (yJ S f) := by
  ext V
  constructor
  · intro hv
    rcases mem_union.mp hv with a|a
    · obtain ⟨b,n⟩ := mem_sdiff.mp a
      obtain ⟨j,dj,rfl⟩ := mem_image.mp b
      have nj : j ∉ yBad S := fun m => n (mem_image_of_mem _ m)
      exact mem_image.mpr ⟨j,dj,by simp [yJ,nj]⟩
    obtain ⟨U,hU,rfl⟩ := mem_image.mp a
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hU
    exact mem_image.mpr ⟨j,yAllB hj,by simp [yJ,hj]⟩
  intro hv
  obtain ⟨j,dj,rfl⟩ := mem_image.mp hv
  by_cases b : j ∈ yBad S
  · exact mem_union_right _ (mem_image.mpr ⟨uRow j,mem_image_of_mem _ b,by simp [yJ,b]⟩)
  have n : uRow j ∉ (yBad S).image uRow := by
    intro w
    obtain ⟨i,hi,e⟩ := mem_image.mp w
    have q := (mem_filter.mp hi).2
    rw [e] at q
    exact b (mem_filter.mpr ⟨dj,q⟩)
  apply mem_union_left
  simp only [yJ,b,ite_false]
  exact mem_sdiff.mpr ⟨mem_image_of_mem _ dj,n⟩

private lemma yFinal (h : YFacts) (g : YGrid) (t : yChoices)
    (sa : S ⊆ uD) (sc : S.card = 80) (ec : ((yBad S).image uRow).card = 7)
    (ff : ∀ U ∈ (yBad S).image uRow, f U ∈ S)
    (tt : ∀ x ∈ uD, ∀ y ∈ uD, ∀ z ∈ uD, x ≠ y → x ≠ z → y ≠ z →
      2 ≤ ((yFamily (yJ S f)).filter (ySep x y z)).card)
    (no : yNo (yFamily (yJ S f))) : False := by
  rw [card_image_of_injOn ((yInj h).mono (show (↑(yBad S) : Set ℕ) ⊆ ↑yAll from
    fun _ hr => yAllB hr))] at ec
  obtain ⟨rule,r,fit,other⟩ := ySelect h sa sc ec
  have ctx : YCtx S (yJ S f) :=
    ⟨h,sa,rule,fun i _ k => by simp [yJ,k],
      fun i k => ⟨f (uRow i),ff _ (mem_image_of_mem _ k),by simp [yJ,k]⟩,tt,no⟩
  exact yConflict ctx g t fit other

set_option maxHeartbeats 10000000 in
private theorem yT0 : (List.range 175).all uLayout = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem yT1 : (List.range 175).all uBasics = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem yT2 : (List.range 175).all yInc = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem yT3 : (List.range 175).all yStructure = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem yT4 : (List.range 175).all yGainCert = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem yT5 : (List.range 175).all yAtShort = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem yT6 : (List.range 175).all yFind = true := by decide +kernel

theorem Conjectures.TriangleLogSaving.Jy02 : (open scoped Classical in
let test3 := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card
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
let H := (Finset.range 175).image row
let bad := fun S : Finset ℕ => H.filter fun U => Odd (U ∩ S).card
∀ S ∈ D.powersetCard 80, (bad S).card = 7 →
  ∀ f : Finset ℕ → ℕ, (∀ U ∈ bad S, f U ∈ S) →
    let H' := (H \ bad S) ∪ (bad S).image (fun U => (U \ {f U}) ∪ ({f U} \ U))
    H'.card = 175 → ¬ (test3 D H' ∧ noFour D H')) := by
  have h : YFacts := ⟨⟨yT0,yT1⟩,yT2,yT3⟩
  have g : YGrid := ⟨yT4,yT5⟩
  have t : yChoices := yT6
  intro test3 noFour seeds D row H bad S hs ec f ff F _ both
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
  have rows : H = yAll.image uRow :=
    image_congr fun r hr => uSeedsEq h.toCheck1 _ (mem_range.mp hr)
  have b : bad S = (yBad S).image uRow := by
    unfold bad
    rw [rows,filter_image]
    rfl
  have fam : F = yFamily (yJ S f) := by
    unfold F
    rw [b,rows]
    exact yReindex S f
  rw [fam] at both
  rw [b] at ec ff
  refine yFinal h g t sub sz ec ff ?_ both.2
  intro x dx y dy z dz xy xz yz
  have a := both.1 x dx y dy z dz xy xz yz
  have e : ((yFamily (yJ S f)).filter (ySep x y z)) =
      (yFamily (yJ S f)).filter (fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)) := by
    apply Finset.ext
    intro A
    rw [mem_filter,mem_filter]
    rfl
  rw [e]
  exact a

