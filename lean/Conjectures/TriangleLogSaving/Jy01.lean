import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Sort

open Finset

/- Odd rows of the JE01 configuration.
   The incidence estimates in the first part are shared with JY02.
   Step 1 reduces the possibilities to six or seven occupied groups.
   Step 2 uses a verified dual table on the full five layers and restores
   the restriction to the given domain at the end.
   Step 3 normalizes each set of groups by minimizing its translated sum.
   Step 4 enumerates the allowed choices within those groups in blocks.
   Each 72-bit digit represents the last two layers for one such choice.
   The estimates for the digits, the test for large enough cardinality,
   and the soundness of the final short list are proved below.
   Step 5 checks the finite blocks and the thirteen witnesses. -/

section

private def uRows : List ℕ := [
  187077920311414651300675864837756664961116250570819,374155840622829302682481368090120011618021506285702,748311679851862030456798789833077039574837366882572,1496623359703724060994727218080760760845463738909208,2993246719406767556606575451917741318909751900242992,5986493438814896243978908872323043043381854955636832,11972986877629792487308780637329232633197397870121152,23945973755259584975915635489292172173527419822547328,1461859853939703041090326483164751009764670980864,2923719707879406082180652966329502019529341961728,5847439415758770625986437654037975795088050162688,11694878831517624328722611865318008078117367846912,23389757663035207078505536245892238685087010664448,46779515326070497233760809049026533858115288850432,93559030652140994467521618098053067716230577700864,187118059910485414026879289850123743391938561277952,374236119820970828134888218114854168479666127699968,748472239641941656269776436229708336959332255399936,1496944479283883312539552872459416673918664510799872,2993888958567766624430068637601979894271016980447232,5987777917135533250158211489837666695674658043199488,11975555834271066500275858160468030050501455943565312,23951111668542133000551716320936060101002911887130624,11737686419035752313251989770940605960748800147456,23475372837390939892662102614954462706634063872000,46950745676142967714633090805141395599024566829056,93901491351605453772174041240598098471126864756736,187802982704572037012031836335049695371980802359296,375605965409144074024063672670099390743961604718592,751211930818288148048127345339018189867205798133761,1502423861636576296096254690678036379734411596267522,3004847723273152592192509381356072759468823192535044,6009695446546305184385018762712145518937646385070088,12019390893092610368770037525424291037875292770140176,24038781786185220737499510231642459326523374089273377,2199023255616,4398046511232,8796093022464,17592186044928,35184372089856,70368744179712,140737488359424,281474976718848,562949953437696,1125899906875392,2251799813750784,4503599627501568,9007199255003136,18014398510006272,36028797020012544,72057594040025088,144115188080050176,288230376160100352,576460752320200704,1152921504640401408,2305843009280802816,4611686018561605632,9223372037123211264,18446744074246422528,36893488148492845056,73786976296985690112,147573952593971380224,295147905187942760448,590295810375885520896,34359738369,68719476738,137438953476,274877906952,549755813904,1099511627808,2361183241434822606850,4722366482869645213700,9444732965739290427400,18889465931478580854800,37778931862957161709600,75557863725914323419200,151115727451828646838400,302231454903657293676800,604462909807314587353600,1208925819614629174707200,2417851639229258349414400,4835703278458516698828800,9671406556917033397657600,19342813113834066795315200,38685626227668133590630400,77371252455336267181260800,154742504910672534362521600,309485009821345068725043200,618970019642690137450086400,1237940039285380274900172800,2475880078570760549800345600,4951760157141521099600691200,9903520314283042199201382400,19807040628566084398402764800,39614081257132168796805529600,79228162514264337593611059200,158456325028528675187222118400,316912650057057350374444236800,633825300114114700748888473600,1267650600228229401497776947200,2535301200456458802995553894400,5070602400912917605991107788800,10141204801825835211982215577600,20282409603651670423964431155200,1180591620717411303425,187077918917575541096646781838371906111784691433472,374155837835151082193293563676743812223569382866944,748311674276505589478423181007505232406616171610112,1496623348553011179037976000429617146509021348364288,2993246697106022358075952000859234293018042696728576,5986493394212044716151904001718468586036085393457152,11972986788424089431654770896120083718505858745761792,23945973576848178864607616006873874344144341573828608,1461503031127480425051361646569092243608173543424,2923006062254960850102723293138184487216347086848,5846012124509921700205446586276368974432694173696,11692024249019843400410893172552737948865388347392,23384048498039645221882098860361698426583051665408,46768096996079373520513934277965453341107370852352,93536193992158747041027868555930906682214741704704,187072387984317494082055737111861813364429483409408,374144775968634988164111474223723626728858966818816,748289551937269976328222948447447253457717933637632,1496579103874539952656445896894894506915435867275264,2993158207749079905312891793789789013830871734550528,5986316415498159810625783587579578027661743469101056,11972632830996319621251567175157975463702803886637056,23945265661992639242503134350315950927405607773274112,45673320048236216088048530722258766140572434432,91346640096472432176097061444517532281144868864,182693280192944864352194122889035064562289737728,365386559705324994862511318851320914261043052544,730773120771779457408776491556140258249158950912,1461546241543558914817552983112280516498317901824,2923092483087117829635105966224561032996635803648,5846184966174235659270211932449122065993271607296,11692369932348471318540423864898244131986543214592,23384739864696942637080847729796488263973086429184,46769479729393885274161695459592976527946172858368,93538959458787770548323390919185953055892345716736,1393839110204029082997023575605697713274880,2787678220489187804408653832907184431693824,5575356440978375608816127074193685811822592,11150712881956751217632254148387371623645184,22300745198530623451020728093993567669714944,44602851527827004870529016593549486494580736,89205703055654009741058033187098972989161472,178411406111308019482116066374197945978322944,356822812222616038964232132748395891956645888,713645624445232077928464265496791783913291776,1427291248848925780988649909965339597192822784,2854582497780928311713857061987167135653167104,5709164995561856623427714123974334271306334208,11418329991123713246855428247948668542612668416,22836659982247426493710856495897337085225336832,45671926167919944823475367009402633647856549888,91343852335839970776589148625486963084718243840,182687704671679941553178297250973926169436487680,365375409343359883106356594501947852338872975360,730750818686719117175605872150442138365704798208,1461501637373439532425426378007791409355491901440,2923003274746879024286033549892833591533892534272,5846006549493758048572067099785667183067785068544,11692013098987516097144134199571334366135570137088,23384026197294467460446391472215919517407603851264,46768052395950022850201668519664309220571646787584,93536104791900128777153073596570674929084561096704,187072209583800257554306147193141349858169122193408,374144419167600515108612294386282699716338244386816,748288838335201030217224588772565399432676488773632,1496577676670402060434449177545130798865352977547264,2993155353340804120868898355090261597730705955094528,5986310706681608241737796710180523195461411910189056,11972621413363216483475593420361046390922823820378112,23945242826726432966951186840722092781845647640756224]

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

end

private def bUn : List Nat := [
  21784604162177635459160273939032514479058861768572929,43569208324355270918320547878065028958117723537145858,39247930996651515012983315976890199268997744008626180,30605376341244003202308852174540539890757784951586824,13320267030428979580959924569841221134277866837508112,26640534059464162587052250012543763217363105583464480,5390582466869298350446720245847667787488508101263424,10781164932344800126025841364556656523784388110975104,21562329864689600252051682729113313047568776221950208,43124659729379200504103365458226626095137552443900416,38358833808093170759416550264352072594230029913687040,28827181965521111270042919876602965592414984853260288,9763878280376992291295659101104751588784894732406784,19527756559360188007723719075070824126377161373261824,39055513117326579440579839023002969201561694654971904,30220540583987928632369497393904758807078314335830016,12550595517310627015948814135708338018111553697546240,25101191034621254031897628271416676036223107395092480,2311896418577277815005075890732172476401139816071168,4623792837154555630010151781464344952802279632142336,9247585672915314685152704435790010854411931172732928,18495171345830629370305408871580021708823862345465856,36990342690267462165743218616021364366455096599379968,26090199729869694082696256579941549136865118224646144,4289913809074157916602332507781918677685161475178496,8579827616754519258337065888425158304177694858805248,17159655232115241941806532649711637557162761626058752,34319310462836687308745466172284596063132895160565760,20748135273614347793833152565329333479028087255465984,41496270547228695587666305130658666958056174510931968,35102055442398364351674830482077475268874645956198400,22313625232737701879691881184915091890511588846731264,44627250465475403759383762369830183781023177693462528,41364015278891780695109744960420508914808652321259520,34837544907118331141429309268739838233572229668405248,7415311543276736281595774247499623467186107721973761,14830623086553472563191548494999246934372215443947522,29661246173106945126383096989998493868744430887895044,11432006694154863429108414200757129090251158710124552,22864013388309726858216828401514258180502317420249104,45728026775225657141566057675889837309812006748946464,43565567898392287459474335572539815972386310432227392,39240650146119344670158490492978452348727545890340992,30590814640179662516659201206717046050217388715016448,13291143628300298209660622634194233453197074364367360,26582287255206799844453646141249787855201520637182976,5274088859748369440117111630398396114357966300252160,10548177719496738880234223260796792228715932600504320,21096355437599681185600847394454905406239237109456896,42192710873805565796334095661771131761285846127362048,36494936096945901343878010671441083926526617280610304,25099386543226572438965840690780988257008159587106816,2308287435787914629141500729460796917971244200099840,4616574871575829258283001458921593835942488400199680,9233149743151658516566002917843187671884976800399360,18466299484909520458264406708547696292577325509246976,36932598969819040916528813417095392585154651018493952,25974712287579055009399847054950926523071598971322368,4058938924492879770009513457800673450098122968530944,8117877848985759540019026915601346900196245937061888,16235755696577722505170454704064014749199863782572032,32471511391761648435473310280989350447207099473592320,17052537132858066622156439909877521298369123973070848,34105074264322336669445280692616363545545619854589952,20319662877979443090100380733130366903425481683501056,40639325754565089605333162339122054755658335275450368,33388165857071152387008544899004250864078967485235200,18885846062083277950359310018768643080920231904804864,37771692124166555900718620037537286161840463809609728,27652898597667881552647059422973392727635852645105664,47524570953390456492399481916934629832036929108967425,47158656254721886161141184054629401016836155152269314,46426826857384745498624588330018943386434607238873092,44963168062710464173591396880798028125631511412080648,42035850474755698098392613109494876655217947850047504,36181215298846165947995045566888573714390820725981216,24471944947027101647199910481675967832736566477848640,1053404243388973045609640311250756069428057981583488,2106808486777946091219280622501512138856115963166976,4213616972162095607570962117864345226519603834782208,8427233944324191215141924235728690453039207669564416,16854467888648382430283848471457380906078415339128832,33708935777296764860567696942914761812156830678257664,19527385902534502897477614106589664977075958290849792,39054771805069005794955228213179329954151916581699584,30219057958078984766252676647118801261066130097733632,12547630265492739283715172642136422926087185221353472,25095260530985478567430345284272845852174370442706944,2300035411305726886070509916444512108303665911300096,4600070821217657197273420705750345165414703731048448,9200141641041517819679242284362011279636779370545152,18400283280689239064490885441585343508080930649538560,36800566559984681554114171756032007964969233207525376,25710647469304132859438162859962836333893391440936960,3530809286549238895218545940685814020549079816208384,7061618573098477790437091881371628041098159632416768,14123237146196955580874183762743256082196319264833536,28246474292393911161748367525486512164392638529667072,8602462932728795499838955271733165681547573993668608,17204925864063794424810311416327652311902519895785472,34409851728127588849620622832655304623805039791570944,20929217804196150875583465886070750600372376517476352,41858435608392301751166931772141501200744753034952704,35826385564725576678676083765043143754251803004239872,23762285477392126533653822931640306112038725851545600,24924460737620202158758032579243384301726078041325569,1958435823181377493858285379246909956214453016985602,3916871646362754987716570758493819912428906033971204,7833743292725509975433141516987639824857812067942408,15667486585451019950866283033975279649715624135884816,31334973169508243326864966940811880248238620180217888,14779460688351256404939753229522580900432165386321984,29558921375308716235011907331906482749671702681092224,11227357098558405646366034884573106852105702296518912,22454714197116811292732069769146213704211404593037824,44909428392839826010596540411153748357230181094523904,41928371133620625197535301043067638067222659123382272,35966256615182223571412822306895417487207615181099008,24042027579699216894035463961689655378370155388084224,193569508733203539280747271278131160695235802054656,387139016072610503693895415417583270197843512557568,774278032145221007387790830835166540395687025115136,1548556064290442014775581661670333080791374050230272,3097112128580884029551163323340666161582748100460544,6194224257161768059102326646681332323165496200921088,12388448512929739543337054166223985595138364310290432,24776897024465682511806509205309292139084100529029120,1663308396872338199955238631378725630930497992392704,3326616793744676399910477262757451261860995984785408,6653233587489352799820954525514902523721991969570816,13306467173584909024774309923891125996251355847589888,26612934347169818049548619847782251992502711695179776,5335383043674405850307059043463324388960348416245760,10670766085955015125746518959787969726728068740939776,21341532171910030251493037919575939453456137481879552,42683064342426263928118476712013199855719646872207360,37475643034187297607446772771925220115394218770300928,27060800417709364966103364891749260634743362566488064,6231115184753499683416549131397341673441650158862336,12462230369506999366833098262794683346883300317724672,30220481591759206479405122912879095997039017117876225,12550477532853182710020065173657012398032959261638658,25100955065706365420040130347314024796065918523277316,2311424479353704016422480915388190944894133980889096,4622848957313611457977362703637702838595639870226448,9245697914627222915954725407275405677191279740452896,18491395829254445831909450814550811354382559480905792,36982791658508891663818901629101622708765118961811584,26075097664958756503980023478963386770292534857957632,4259709679252282759169866305825593944539994741801472,8519419357110768943472133484512508837887361392051200,17038838714221537886944266969025017675774722784102400,34077677428443075773888533938050035351549445568204800,20264869204827124724119288096860212055861188070744064,40529738409654249448238576193720424111722376141488128,33168991167249472072819372608200989576207049217310720,18447496682439917321980965437162120505176395368955904,36894993364879834643961930874324241010352790737911808,25899501079094439039133681096547302424660506501709824,3908516506129851254609582413854746202083309937754112,7817033012259702509219164827709492404166619875508224,15634066024519405018438329655418984808333239751016448,31268132049038810036876659310837969616666479502032896,14645778447412389824963137969574759637287884029952000,29291556893430983075058676812010840223383139968352256,10692628134802939326459573844781821799528576871038976,21385256269605878652919147689563643599057153742077952,42770512539211757305838295379127287198114307484155904,37650539427758284362886410106153394800183539994198016,27410593203457541902115040433066930953129376922730496,6930700756249853555439900214032682310213678871347200,13861401512499707110879800428065364620427357742694400,27722803024999414221759600856130729240854715485388800,7555120397939801619861421933021599834471727905112064,15110240795879603239722843866043199668943455810224128]

private def bFull (g t : Nat) : Nat :=
  if t = 5 then (bUn[g+35]?.getD 0 ^^^ bUn[g+70]?.getD 0)
  else bUn[g+35*t]?.getD 0

private def bRad (a : Nat) : Nat := if a = 4 then 4 else if a = 2 then 2 else 1
private def bRep (n : Nat) := (2^(72*n)-1)/(2^72-1)
private def bDbl (n x : Nat) := x ||| (x <<< (72*n))
private def bCopy (r n x : Nat) := if r = 4 then bDbl (n+n) (bDbl n x)
  else if r = 2 then bDbl n x else x

-- States 0,1 prescribe the parity of the number of parent rows.
-- State 2 uses single children. State 3 still needs one pair of
-- short children, state 4 only singles of that kind. State 5 is dead.
private def fNext (m : Nat) := if m = 0 then 1 else if m = 1 then 0 else if m = 3 then 4 else 5
private def fMark (m : Nat) := if m = 3 then 5 else 0
private def fRad (m : Nat) := if m ≤ 2 then 4 else 2
private def fEnd (m : Nat) := m = 0 ∨ m = 2 ∨ m = 4
private def fCode : Nat → List Nat → Prop
 | m,[] => fEnd m
 | m,t :: ts => (t = fMark m ∧ fCode (fNext m) ts) ∨
     (1 ≤ t ∧ t ≤ fRad m) ∧ fCode m ts
private def fLen : Nat → Nat → Nat
 | 0,m => if m == 0 || m == 2 || m == 4 then 1 else 0
 | n+1,m => fLen n (fNext m) + fRad m * fLen n m

private abbrev fMat := Nat → Nat → Nat
private def fJoin (n : Nat) (x y : fMat) (i t : Nat) :=
  x i t ||| (y i t <<< (72*n))
private def fCons (a n : Nat) (x : fMat) : fMat
 | 0,t => if bRad a = 1 then if a = t then bRep n else 0
          else if 1 ≤ t ∧ t ≤ bRad a then bRep n <<< (72*((t-1)*n)) else 0
 | i+1,t => bCopy (bRad a) n (x i t)
private def fBuild : Nat → Nat → fMat
 | 0,_ => fun _ _ => 0
 | n+1,m =>
   let h := fNext m
   fJoin (fLen n h) (fCons (fMark m) (fLen n h) (fBuild n h))
     (fCons (fRad m) (fLen n m) (fBuild n m))

private def fCount (k : Nat) := if k = 7 then fLen 7 0 else fLen 6 2 + fLen 6 3
private def bMask (k : Nat) : fMat :=
  if k = 7 then fBuild 7 0 else fJoin (fLen 6 2) (fBuild 6 2) (fBuild 6 3)
private def bGroup (k i g : Nat) :=
    bMask k i 0 * (bFull g 0 >>> 105) ||| bMask k i 1 * (bFull g 1 >>> 105)
  ||| bMask k i 2 * (bFull g 2 >>> 105) ||| bMask k i 3 * (bFull g 3 >>> 105)
  ||| bMask k i 4 * (bFull g 4 >>> 105) ||| bMask k i 5 * (bFull g 5 >>> 105)

private def bFew (k i : Nat) := bMask k i 1 + bMask k i 2 + bMask k i 5 * 2
private def bBias (k : Nat) : Nat :=
  (List.range k).foldr (fun i y => bFew k i + y) 0
private def bPage (k : Nat) := bRep (fCount k)

private def bFuse (k s m x : Nat) :=
  let a := bPage k * m
  (x &&& a) + ((x >>> s) &&& a)
private def bA (k x : Nat) := bFuse k 1 ((2^72-1)/3) x
private def bB (k x : Nat) := bFuse k 2 ((2^72-1)/5) x
private def bC (k x : Nat) := bFuse k 4 ((2^72-1)/17) x
private def bD (k x : Nat) := (x * ((2^72-1)/255)) &&& (bPage k * (255*2^64))
private def bFlag (k w x : Nat) :=
  let cnt := bD k (bC k (bB k (bA k x)))
  (cnt + ((bPage k * (128-w) + bBias k) <<< 64)) &&& (bPage k * (128*2^64))

private def bRun : Nat → Nat → Nat → List Nat → Nat
 | _,_,s,[] => s
 | k,i,s,g :: gs => bRun k (i+1) (s ^^^ bGroup k i g) gs
private def bPack (k i : Nat) (gs : List Nat) := bRun k i 0 gs

private def bAns : List Nat := [
  37373519868779767957318002218601644600910383409135753,35344587272526901775543911082185167567481944160862306,29647108776370478801266806964643502401441345658421762,42839433113822171203742645990392843395167239660898306,44803781142019786399865156155947277675078165329348610,44054591826859596904179252784514843385986885003313164,45870690388172684943334251107609349718518613179401496,7466603486611317928619530678471649462613501566615688,35672237587185650195505919785980556479739684333978640,38893435900344661700296186410259609322176873792547392,22912320834843553963590659913996925381145388416059904,35636935418278908031175588015397974745461986727067648,35908115420880079263667293582882296982800850370691072]

private def bSpin (p x : Nat) :=
 ((x <<< p) &&& ((((2^175 - 1)/(2^35 - 1)) * ((2^35 - 1) - (2^p - 1)))))
 ||| ((x >>> (35-p)) &&& (((2^175 - 1)/(2^35 - 1)) * (2^p - 1)))
private def bRm : Nat := 2^105 + 2^109 + 2^115 + 2^129
private def bGet (k j i : Nat) :=
  if (bMask k i 0).testBit (72*j) then 0 else
  if (bMask k i 1).testBit (72*j) then 1 else
  if (bMask k i 2).testBit (72*j) then 2 else
  if (bMask k i 3).testBit (72*j) then 3 else
  if (bMask k i 4).testBit (72*j) then 4 else 5
private def bSingle : Nat → Nat → Nat → List Nat → Nat
 | _,_,_,[] => 0
 | k,j,i,g :: gs => bFull g (bGet k j i) ^^^ bSingle k j (i+1) gs
private def bLead : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,x => if (x >>> 2^n) = 0 then bLead n x else 2^n + bLead n (x >>> 2^n)
private def bThreshold (k : Nat) := if k = 7 then 59 else 62

-- The completed design also has an involution with multiplier six.
private def eG (a : Bool) (g : Nat) := if a then (6*g) % 35 else g
private def eT (a : Bool) (t : Nat) := if a then
  if t = 1 then 2 else if t = 2 then 1 else if t = 3 then 4 else if t = 4 then 3 else t
  else t
private def eX (a : Bool) (x : Nat) := if a then
  if x < 35 then (6*x) % 35 else
  if x < 70 then 70+(6*x) % 35 else
  if x < 105 then 35+(6*x) % 35 else
  if x < 140 then 140+(6*x+12) % 35 else 105+(6*x+33) % 35
  else x
private def eV (a : Bool) (z : Nat) (L : List Nat) :=
  L.foldr (fun i m => if z.testBit (eX a i) then 2^i ||| m else m) 0
private def eZ (a : Bool) (z : Nat) := eV a z (List.range 175)
private def eGood (k y : Nat) := (y &&& bRm) != 0 || (k == 7 && bAns.contains y)
private def eFinal (k z : Nat) : Bool :=
  uCount 175 z != 80 || (List.range 35).all fun p =>
    let y := bSpin p z
    eGood k (eZ false y) && eGood k (eZ true y)
private def eAudit (k : Nat) (gs : List Nat) : Nat → Nat → Bool
 | 0, x => x == 0
 | r+1, x => x == 0 ||
   (eFinal k (bSingle k ((bLead 22 x) / 72) 0 gs) && eAudit k gs r (x ^^^ (1 <<< (bLead 22 x))))

private def ePass (k : Nat) (gs : List Nat) :=
  eAudit k gs 14 (bFlag k (bThreshold k) (bPack k 0 gs))
private def eTerm (k : Nat) (gs : List Nat) :=
  (k == 7 && decide (3 < gs.sum % 7)) || ePass k gs

private def eSweep (k : Nat) : Nat → Nat → List Nat → Bool
 | 0,_,xs => eTerm k xs
 | n+1,lo,xs =>
   (List.range (35*(k-(n+1))/k+1)).all fun i => i < lo ||
     eSweep k n (i+1) (xs ++ [i])
private def eSeg (k n : Nat) (xs : List Nat) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → eSweep k n (i+1) (xs ++ [i]) = true
private def eBool (k n : Nat) (xs : List Nat) (lo hi : Nat) : Bool :=
  (List.range hi).all fun i => i < lo || eSweep k n (i+1) (xs ++ [i])
private lemma eChunk {k n : Nat} {xs : List Nat} {lo hi : Nat}
    (h : eBool k n xs lo hi = true) : eSeg k n xs lo hi := by
  intro i ha hb
  have e := List.all_eq_true.mp h i (List.mem_range.mpr hb)
  simpa only [Bool.or_eq_true,decide_eq_true_eq,not_lt.mpr ha,false_or] using e
private lemma eJoin {k n : Nat} {xs : List Nat} {lo mid hi : Nat}
    (l : eSeg k n xs lo mid) (r : eSeg k n xs mid hi) : eSeg k n xs lo hi :=
  fun i ha hb => if h : i < mid then l i ha h else r i (not_lt.mp h) hb
private lemma eOne {k n : Nat} {xs : List Nat} {i : Nat}
    (h : eSweep k n (i+1) (xs ++ [i]) = true) : eSeg k n xs i (i+1) := by
  intro j ha hb
  obtain rfl : i = j := by omega
  exact h
private lemma eLift {k n lo : Nat} {xs : List Nat}
    (h : eSeg k n xs lo (35*(k-(n+1))/k+1)) : eSweep k (n+1) lo xs = true := by
  rw [eSweep,List.all_eq_true]
  intro i hi
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  exact (lt_or_ge i lo).imp_right (fun z => h i z (List.mem_range.mp hi))

-- Arithmetic of fixed-width digits. All estimates are proved before the
-- block tests are used, including the absence of carries between digits.
private def bAt (w i x : Nat) := (x >>> (w*i)) % 2^w

private lemma bAtDiv (w i x : Nat) : bAt w i x = x / (2^w)^i % (2^w) := by
  rw [bAt,Nat.shiftRight_eq_div_pow,pow_mul]

private lemma bAtBit (w i x j : Nat) :
    (bAt w i x).testBit j = (decide (j < w) && x.testBit (w*i+j)) := by
  rw [bAt,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

private lemma bAtLt (w i x : Nat) : bAt w i x < 2^w :=
  Nat.mod_lt _ (by positivity)
private lemma bAtZero (w i : Nat) : bAt w i 0 = 0 := by simp [bAt]
private lemma bAtAnd (w i x y : Nat) :
    bAt w i (x &&& y) = bAt w i x &&& bAt w i y := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [bAtBit,Nat.testBit_and]
  cases h : decide (j < w) <;> simp
private lemma bAtXor (w i x y : Nat) :
    bAt w i (x ^^^ y) = bAt w i x ^^^ bAt w i y := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [bAtBit,Nat.testBit_xor]
  cases h : decide (j < w) <;> simp
private lemma bAtOr (w i x y : Nat) :
    bAt w i (x ||| y) = bAt w i x ||| bAt w i y := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [bAtBit,Nat.testBit_or]
  cases h : decide (j < w) <;> simp

private lemma bAtShift (w i x n : Nat) (h : n ≤ i) :
    bAt w i (x <<< (w*n)) = bAt w (i-n) x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [bAtBit,bAtBit,Nat.testBit_shiftLeft]
  have b := Nat.mul_le_mul_left w h
  rw [Nat.mul_sub_left_distrib,show w*i+j-w*n = w*i-w*n+j by omega,
    decide_eq_true (by omega : w*i+j ≥ w*n),Bool.true_and]

private lemma bAtShift0 (w i x n : Nat) (h : i < n) :
    bAt w i (x <<< (w*n)) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [bAtBit,Nat.testBit_shiftLeft]
  have b := Nat.mul_le_mul_left w h
  rw [Nat.mul_succ] at b
  by_cases f : j < w
  · simp [show ¬w*i+j ≥ w*n by omega]
  simp [f]

private lemma bAddAt {w i x y : Nat}
    (hh : ∀ j ≤ i, bAt w j x + bAt w j y < 2^w) :
    bAt w i (x+y) = bAt w i x + bAt w i y := by
  have a (j) (hj : j ≤ i) : x % (2^w)^j + y % (2^w)^j < (2^w)^j := by
    induction j with
    | zero => simp [Nat.mod_one]
    | succ j ih =>
      specialize ih (by omega)
      have k := hh j (by omega)
      rw [bAtDiv,bAtDiv] at k
      rw [Nat.mod_pow_succ,Nat.mod_pow_succ, pow_succ]
      have u := Nat.mul_le_mul_left ((2^w)^j) k
      rw [Nat.mul_succ, Nat.mul_add] at u
      omega
  have k := hh i le_rfl
  rw [bAtDiv,bAtDiv] at k
  rw [bAtDiv,bAtDiv,bAtDiv,Nat.add_div_eq_of_add_mod_lt (a i le_rfl),
    Nat.add_mod, Nat.mod_eq_of_lt k]

private lemma bMulAt {w i x y : Nat}
    (hh : ∀ j ≤ i, bAt w j x * y < 2^w) :
    bAt w i (x*y) = bAt w i x * y := by
  have a (j) (hj : j ≤ i) : x % (2^w)^j * y < (2^w)^j := by
    induction j with
    | zero => simp [Nat.mod_one]
    | succ j ih =>
      specialize ih (by omega)
      have k := hh j (by omega)
      rw [bAtDiv] at k
      rw [Nat.mod_pow_succ,add_mul,mul_assoc,pow_succ]
      have u := Nat.mul_le_mul_left ((2^w)^j) k
      rw [Nat.mul_succ] at u
      omega
  have k := hh i le_rfl
  rw [bAtDiv] at k
  let d := (2^w)^i
  have e : x * y / d = x / d * y := by
    have z : x*y = (x % d + d*(x/d))*y := congrArg (· * y) (Nat.mod_add_div x d).symm
    rw [z, add_mul,mul_assoc,Nat.add_mul_div_left _ _ (show 0 < d by unfold d; positivity),
      Nat.div_eq_of_lt (a i le_rfl),zero_add]
  rw [bAtDiv,bAtDiv,e,Nat.mul_mod,Nat.mul_mod_mod]
  exact Nat.mod_eq_of_lt k

private lemma bRepRec (n : Nat) :
    bRep (n+1) = 1 + 2^72 * bRep n := by
  have h : ∀ m : Nat, (2^72-1)*bRep m + 1 = 2^(72*m) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      have hpos : 0 < (2:Nat)^72 - 1 := by decide
      have t : 2^(72*(m+1)) - 1 = (2^72-1) * (1+2^72*bRep m) := by
        rw [Nat.mul_succ,pow_add,← ih]
        omega
      have v : bRep (m+1) = 1+2^72*bRep m := Nat.div_eq_of_eq_mul_right hpos t
      rw [v,Nat.mul_succ,pow_add,← ih]
      omega
  apply Nat.div_eq_of_eq_mul_right (by decide)
  rw [Nat.mul_succ,pow_add,← h n]
  omega
private lemma bRepAt (n i : Nat) : bAt 72 i (bRep n) = if i < n then 1 else 0 := by
  induction n generalizing i with
  | zero => rw [show bRep 0 = 0 by decide,bAtZero,ite_eq_right (by omega)]
  | succ n ih =>
    rw [bRepRec]
    cases i with
    | zero =>
      rw [bAtDiv,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by decide : 1 < (2:Nat)^72),ite_eq_left (by omega)]
    | succ i =>
      rw [bAtDiv,pow_succ' ((2:Nat)^72) i,← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide : 0 < (2:Nat)^72),
        Nat.div_eq_of_lt (by decide : 1 < (2:Nat)^72), zero_add,
        ← bAtDiv,ih]
      simp
private lemma bTile (n i c : Nat) (hc : c < 2^72) (hi : i < n) :
    bAt 72 i (bRep n * c) = c := by
  rw [bMulAt,bRepAt,ite_eq_left hi,one_mul]
  intro j hj
  rw [bRepAt,ite_eq_left (by omega),one_mul]
  exact hc

private lemma bAtSmall {w i x n : Nat} (h : x < 2^(w*n)) (hi : n ≤ i) : bAt w i x = 0 := by
  have l : x < 2^(w*i) := h.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w hi))
  rw [bAt,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt l,Nat.zero_mod]
private lemma bAtOfBits {w i x : Nat} (f : ∀ j < w, x.testBit (w*i+j) = false) :
    bAt w i x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [bAtBit]
  by_cases h : j < w
  · simp [f j h]
  simp [h]
private lemma bAtTrunc (w i x : Nat) (h : i < 9) :
    bAt 8 (9*w+i) x = bAt 8 i (bAt 72 w x) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [bAtBit,bAtBit,bAtBit,show 8*(9*w+i)+j = 72*w+(8*i+j) by omega]
  by_cases z : j < 8
  · simp [show 8*i+j < 72 by omega]
  simp [z]

private def bShortBits (n x : Nat) :=
  ∀ j, bAt 72 j x ≤ 1 ∧ (n ≤ j → bAt 72 j x = 0)
private lemma bBitsNone (n : Nat) : bShortBits n 0 := by
  intro j
  simp [bAtZero]
private lemma bBitsUnit (n : Nat) : bShortBits n (bRep n) := by
  intro j
  rw [bRepAt]
  split <;> omega

private lemma bAppendR {n x : Nat} (h : bShortBits n x)
    (y j : Nat) (hj : n ≤ j) :
    bAt 72 j (x ||| (y <<< (72*n))) = bAt 72 (j-n) y := by
  rw [bAtOr,(h j).2 hj,bAtShift _ _ _ _ hj,Nat.zero_or]
private lemma bAppendL (n x y j : Nat) (hj : j < n) :
    bAt 72 j (x ||| (y <<< (72*n))) = bAt 72 j x := by
  rw [bAtOr,bAtShift0 _ _ _ _ hj,Nat.or_zero]
private lemma bBitsJoin {n x m y : Nat} (l : bShortBits n x) (r : bShortBits m y) :
    bShortBits (n+m) (x ||| (y <<< (72*n))) := by
  intro j
  rcases lt_or_ge j n with hj|hj
  · rw [bAppendL _ _ _ _ hj]
    exact ⟨(l j).1,by omega⟩
  rw [bAppendR l _ _ hj]
  exact ⟨(r (j-n)).1,fun z => (r (j-n)).2 (by omega)⟩
private lemma bBitsDbl {n x : Nat} (h : bShortBits n x) :
    bShortBits (n+n) (bDbl n x) := bBitsJoin h h
private lemma bBitsCopy {n x : Nat} (h : bShortBits n x) (a : Nat) :
    bShortBits (bRad a * n) (bCopy (bRad a) n x) := by
  unfold bRad bCopy
  split
  · simpa only [show 4*n = n+n+(n+n) by omega,ite_true] using bBitsDbl (bBitsDbl h)
  split
  · simpa [two_mul] using bBitsDbl h
  simpa using h

private def fBits (n : Nat) (x : fMat) := ∀ i t, bShortBits n (x i t)
private lemma fBitsCons {n : Nat} {x : fMat} (h : fBits n x) (a : Nat) :
    fBits (bRad a * n) (fCons a n x) := by
  intro i t
  cases i with
  | succ i => rw [fCons]; exact bBitsCopy (h i t) _
  | zero =>
    rw [fCons]
    split
    next e =>
      rw [e,one_mul]
      split
      · exact bBitsUnit _
      exact bBitsNone _
    split
    next he =>
      have v : (t-1)*n + n ≤ bRad a * n := by
        rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel he.1]
        exact Nat.mul_le_mul_right _ he.2
      intro j
      rcases lt_or_ge j ((t-1)*n) with e|e
      · rw [bAtShift0 _ _ _ _ e]
        simp
      rw [bAtShift _ _ _ _ e,bRepAt]
      split <;> omega
    exact bBitsNone _

private lemma fJoinBits {n m : Nat} {x y : fMat} (h : fBits n x) (g : fBits m y) :
    fBits (n+m) (fJoin n x y) := fun i t => bBitsJoin (h i t) (g i t)
private lemma fS (m : Nat) : bRad (fMark m) = 1 := by
  unfold fMark; split <;> decide
private lemma fR (m : Nat) : bRad (fRad m) = fRad m ∧ 2 ≤ fRad m := by
  unfold fRad; split <;> decide

private lemma fConsS {n : Nat} {x : fMat} (h : fBits n x) (m : Nat) :
    fBits n (fCons (fMark m) n x) := by
  simpa only [fS,one_mul] using fBitsCons h (fMark m)
private lemma fBuildBits (n m : Nat) : fBits (fLen n m) (fBuild n m) := by
  induction n generalizing m with
  | zero => exact fun _ _ => bBitsNone _
  | succ n ih =>
    rw [fLen,fBuild]
    apply fJoinBits (fConsS (ih _) m)
    simpa only [(fR m).1] using fBitsCons (ih m) (fRad m)
private lemma fMaskBits (k : Nat) : fBits (fCount k) (bMask k) := by
  unfold fCount bMask
  split
  · exact fBuildBits _ _
  exact fJoinBits (fBuildBits _ _) (fBuildBits _ _)

private lemma bDblLo {n x j : Nat} (hj : j < n) :
    bAt 72 j (bDbl n x) = bAt 72 j x := bAppendL _ _ _ _ hj
private lemma bDblHi {n x j : Nat} (h : bShortBits n x) :
    bAt 72 (n+j) (bDbl n x) = bAt 72 j x := by
  rw [bDbl,bAppendR h _ _ (by omega),Nat.add_sub_cancel_left]

private lemma bCopySlot {n x j l : Nat} (h : bShortBits n x) (hj : j < n)
    (a : Nat) (hl : l < bRad a) :
    bAt 72 (l*n+j) (bCopy (bRad a) n x) = bAt 72 j x := by
  have d := bBitsDbl h
  unfold bRad at hl ⊢
  unfold bCopy
  split
  next ha =>
    simp only [ha,ite_true] at hl
    simp only [ite_true]
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl|rfl|rfl|rfl
    · rw [zero_mul,zero_add,bDblLo (by omega),bDblLo hj]
    · rw [one_mul,bDblLo (by omega),bDblHi h]
    · rw [two_mul,bDblHi d,bDblLo hj]
    rw [show 3*n+j=n+n+(n+j) by omega,bDblHi d,bDblHi h]
  next ha =>
    simp only [ha,ite_false] at hl
    split
    next hb =>
      simp only [hb,ite_true] at hl
      simp
      rcases (show l = 0 ∨ l = 1 by omega) with rfl|rfl
      · rw [zero_mul,zero_add,bDblLo hj]
      rw [one_mul,bDblHi h]
    next hb =>
      simp only [hb,ite_false] at hl
      simp [show l = 0 by omega]

private def bMatchT (a t : Nat) :=
  if bRad a = 1 then a = t else 1 ≤ t ∧ t ≤ bRad a
private def bAgrees (f : Nat → Nat → Nat) (j : Nat) (ts : List Nat) :=
  ∀ (i : Nat) (t : Nat), ts[i]? = some t → ∀ u,
    bAt 72 j (f i u) = if u = t then 1 else 0

private lemma bFirstSlot {a t n j : Nat} (h : bMatchT a t) (hj : j < n) :
    ∃ l < bRad a, ∀ u, bAt 72 (l*n+j)
        (if bRad a = 1 then if a = u then bRep n else 0
         else if 1 ≤ u ∧ u ≤ bRad a then bRep n <<< (72 * ((u-1)*n)) else 0)
        = if u = t then 1 else 0 := by
  unfold bMatchT at h
  by_cases eq : bRad a = 1
  · rw [ite_eq_left eq] at h
    subst t
    refine ⟨0,by omega,fun u => ?_⟩
    by_cases k : a = u
    · subst u
      simp [eq,bRepAt,hj]
    simp [eq,k,Ne.symm k,bAtZero]
  rw [ite_eq_right eq] at h
  refine ⟨t-1,by omega,fun u => ?_⟩
  rw [ite_eq_right eq]
  split
  next hu =>
    rcases lt_trichotomy u t with l|l|l
    · have le : (u-1)*n+n ≤ (t-1)*n := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      rw [bAtShift _ _ _ _ (by omega),bRepAt,ite_eq_right (by omega),ite_eq_right l.ne]
    · subst u
      rw [bAtShift _ _ _ _ (by omega), Nat.add_sub_cancel_left,bRepAt,ite_eq_left hj,ite_eq_left rfl]
    have le : (t-1)*n+n ≤ (u-1)*n := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [bAtShift0 _ _ _ _ (by omega),ite_eq_right l.ne']
  next hu => rw [bAtZero,ite_eq_right (by omega)]

private def fPick (n : Nat) (x : fMat) (ts : List Nat) :=
  ∃ j < n, bAgrees x j ts
private lemma fLeft {n w : Nat} {x y : fMat} {ts : List Nat} (h : fPick n x ts) :
    fPick (n+w) (fJoin n x y) ts := by
  obtain ⟨j,hj,a⟩ := h
  refine ⟨j,by omega,?_⟩
  intro i t ht u
  rw [fJoin,bAppendL _ _ _ _ hj]
  exact a i t ht u
private lemma fRight {n w : Nat} {x y : fMat} {ts : List Nat} (l : fBits n x)
    (h : fPick w y ts) : fPick (n+w) (fJoin n x y) ts := by
  obtain ⟨j,hj,a⟩ := h
  refine ⟨n+j,by omega,?_⟩
  intro i t ht u
  rw [fJoin,bAppendR (l i u) _ _ (by omega),Nat.add_sub_cancel_left]
  exact a i t ht u

private lemma fStep {a t n : Nat} {ts : List Nat} {x : fMat}
    (h : bMatchT a t) (v : fBits n x) (ih : fPick n x ts) :
    fPick (bRad a * n) (fCons a n x) (t :: ts) := by
  obtain ⟨j,hj,slot⟩ := ih
  obtain ⟨l,hl,e⟩ := bFirstSlot h hj
  refine ⟨l*n + j,?_,?_⟩
  · have z := Nat.mul_le_mul_right n hl
    rw [Nat.succ_mul] at z
    omega
  intro i w hw u
  cases i with
  | zero =>
    have eq : t = w := by simpa using hw
    subst w
    rw [fCons]
    exact e u
  | succ i =>
    rw [fCons,bCopySlot (v i u) hj a hl]
    exact slot i w (by simpa using hw) u

private lemma fCodeSlot (m : Nat) (ts : List Nat) (h : fCode m ts) :
    fPick (fLen ts.length m) (fBuild ts.length m) ts := by
  induction ts generalizing m with
  | nil =>
    refine ⟨0,?_,by intro i v u; simp at u⟩
    rw [fCode,fEnd] at h
    rcases h with rfl|rfl|rfl <;> decide
  | cons t ts ih =>
    rw [List.length_cons,fLen,fBuild]
    rw [fCode] at h
    rcases h with ⟨e,q⟩|⟨a,q⟩
    · apply fLeft
      have ok : bMatchT (fMark m) t := by rw [bMatchT,fS,ite_eq_left rfl];exact e.symm
      simpa only [fS,one_mul] using fStep ok (fBuildBits _ _) (ih (fNext m) q)
    apply fRight (fConsS (fBuildBits _ _) m)
    have ok : bMatchT (fRad m) t := by
      have r := fR m
      rw [bMatchT,r.1,ite_eq_right (by omega)]
      exact a
    simpa only [(fR m).1] using fStep ok (fBuildBits _ _) (ih m q)

private def bWt (t : Nat) := if t = 1 ∨ t = 2 then 1 else if t = 5 then 2 else 0
private lemma bMaskBound (k i t j : Nat) : bAt 72 j (bMask k i t) ≤ 1 :=
  (fMaskBits k i t j).1

private lemma bFewAt (k i j : Nat) :
    bAt 72 j (bFew k i) =
    bAt 72 j (bMask k i 1) + bAt 72 j (bMask k i 2) + bAt 72 j (bMask k i 5)*2 := by
  have e (l) : bAt 72 l (bMask k i 1 + bMask k i 2) =
      bAt 72 l (bMask k i 1) + bAt 72 l (bMask k i 2) := by
    refine bAddAt (fun p _ => ?_)
    have a := bMaskBound k i 1 p
    have b := bMaskBound k i 2 p
    omega
  have f (l) : bAt 72 l (bMask k i 5 * 2) = bAt 72 l (bMask k i 5)*2 := by
    refine bMulAt fun p _ => ?_
    have c := bMaskBound k i 5 p
    omega
  rw [bFew,bAddAt,e,f]
  intro p _
  rw [e,f]
  have a := bMaskBound k i 1 p
  have b := bMaskBound k i 2 p
  have c := bMaskBound k i 5 p
  omega
private lemma bFewLe (k i j : Nat) : bAt 72 j (bFew k i) ≤ 4 := by
  rw [bFewAt]
  have a := bMaskBound k i 1 j
  have b := bMaskBound k i 2 j
  have c := bMaskBound k i 5 j
  omega
private lemma bManyAt (k : Nat) (is : List Nat) (h : is.length ≤ 7) (j : Nat) :
    bAt 72 j (is.foldr (fun i y => bFew k i + y) 0) =
       (is.map fun i => bAt 72 j (bFew k i)).sum ∧
    bAt 72 j (is.foldr (fun i y => bFew k i + y) 0) ≤ 4 * is.length := by
  induction is generalizing j with
  | nil => simp [bAtZero]
  | cons i l ih =>
    rw [List.length_cons] at h
    have l7 : l.length ≤ 7 := by omega
    rw [List.foldr_cons,List.map_cons,List.sum_cons,List.length_cons,bAddAt]
    · have f := bFewLe k i j
      specialize ih l7 j
      omega
    intro t _
    have f := bFewLe k i t
    specialize ih l7 t
    omega

private lemma bBiasBound {k : Nat} (hk : k ≤ 7) (j : Nat) : bAt 72 j (bBias k) ≤ 28 := by
  have h := (bManyAt k (List.range k) (by simpa using hk) j).2
  rw [List.length_range] at h
  exact h.trans (by omega)
private lemma bBiasEq {k j : Nat} {ts : List Nat} (hk : k ≤ 7)
    (hlen : ts.length = k) (a : bAgrees (bMask k) j ts) :
    bAt 72 j (bBias k) = (ts.map bWt).sum := by
  rw [bBias,(bManyAt k (List.range k) (by simpa using hk) j).1]
  apply congrArg List.sum
  apply List.ext_getElem (by simp [hlen])
  intro i hi hi'
  have u : i < ts.length := by simpa using hi'
  have v := a i ts[i] (List.getElem?_eq_getElem u)
  rw [List.getElem_map,List.getElem_map,List.getElem_range,bFewAt,v,v,v,bWt]
  split_ifs <;> omega
private lemma bGetEq {k j i t : Nat} {ts : List Nat}
    (a : bAgrees (bMask k) j ts) (f : ts[i]? = some t) (l : t ≤ 5) :
    bGet k j i = t := by
  have v (u : Nat) : (bMask k i u).testBit (72*j) = decide (u=t) := by
    have r := bAtBit 72 j (bMask k i u) 0
    rw [a i t f u] at r
    by_cases h : u = t
    · simpa [h] using r.symm
    simpa [h] using r.symm
  simp only [bGet,v,decide_eq_true_eq]
  split_ifs <;> omega
private lemma bSmallU {g t : Nat} (hg : g < 35) (ht : t ≤ 5) :
    bFull g t < 2^175 := by
  have e : (List.range 35).all (fun u => (List.range 6).all fun v =>
    decide (bFull u v < 2^175)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp e g (List.mem_range.mpr hg)) t (List.mem_range.mpr (by omega)))

private lemma bGroupAt {k j i t g : Nat} {ts : List Nat} (hg : g < 35)
    (a : bAgrees (bMask k) j ts) (f : ts[i]? = some t) (l : t ≤ 5) :
    bAt 72 j (bGroup k i g) = bFull g t >>> 105 := by
  have e (u : Nat) (hu : u ≤ 5) :
      bAt 72 j (bMask k i u * (bFull g u >>> 105)) =
        (if u = t then bFull g u >>> 105 else 0) := by
    rw [bMulAt,a i t f u]
    · split <;> simp
    intro p _
    have v := bMaskBound k i u p
    have z := bSmallU hg hu
    rw [Nat.shiftRight_eq_div_pow]
    have y : bFull g u / 2^105 < 2^72 := by omega
    rcases (show bAt 72 p (bMask k i u) = 0 ∨ bAt 72 p (bMask k i u) = 1 by omega) with z|z
    · rw [z,zero_mul];decide
    rw [z,one_mul];exact y
  rw [bGroup,bAtOr,bAtOr,bAtOr,bAtOr,bAtOr, e 0 (by decide),e 1 (by decide),
    e 2 (by decide),e 3 (by decide),e 4 (by decide),e 5 (by decide)]
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl <;> simp

private def bVec : List Nat → List Nat → Nat
 | g :: gs,t :: ts => bFull g t ^^^ bVec gs ts
 | _,_ => 0
private lemma bDownXor (x y w : Nat) :
    (x ^^^ y) >>> w = ((x >>> w) ^^^ (y >>> w)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_shiftRight,Nat.testBit_xor]
private lemma bRunAt {k j : Nat} {all : List Nat}
    (matchAll : bAgrees (bMask k) j all)
    (gs ts : List Nat) (i s : Nat)
    (h : ∀ u ∈ gs, u < 35)
    (l : ∀ t ∈ ts, t ≤ 5)
    (sz : gs.length = ts.length)
    (ind : ∀ r v, ts[r]? = some v → all[i+r]? = some v) :
    bAt 72 j (bRun k i s gs) = (bAt 72 j s ^^^ (bVec gs ts >>> 105)) ∧
    bSingle k j i gs = bVec gs ts := by
  induction gs generalizing ts i s with
  | nil =>
    have e : ts = [] := List.length_eq_zero_iff.mp sz.symm
    subst ts
    simp [bRun,bSingle,bVec]
  | cons g gs ih =>
    cases ts with
    | nil => simp at sz
    | cons t ts =>
      have ht : all[i]? = some t := ind 0 t (by simp)
      have t5 := l t (by simp)
      have g35 := h g (by simp)
      have lo (r v : Nat) (hv : ts[r]? = some v) : all[i+1+r]? = some v := by
        rw [show i+1+r=i+(r+1) by omega]
        exact ind _ _ (by simpa using hv)
      have e := ih ts (i+1) (s ^^^ bGroup k i g)
        (fun u hu => h u (by simp [hu])) (fun v hv => l v (by simp [hv]))
        (by simpa using sz) lo
      rw [bRun,bSingle,bVec,e.1,e.2,bGetEq matchAll ht t5,bAtXor,bGroupAt g35 matchAll ht t5,
        bDownXor,Nat.xor_assoc]
      exact ⟨rfl,rfl⟩

private lemma bPackAt {k j : Nat} {gs ts : List Nat}
    (a : bAgrees (bMask k) j ts) (h : ∀ u ∈ gs, u < 35)
    (l : ∀ t ∈ ts, t ≤ 5) (sz : gs.length = ts.length) :
    bAt 72 j (bPack k 0 gs) = bVec gs ts >>> 105 ∧ bSingle k j 0 gs = bVec gs ts := by
  have v := bRunAt a gs ts 0 0 h l sz (by simp)
  rw [bAtZero,Nat.zero_xor] at v
  exact v

private def bByte (s a x : Nat) := (x &&& a) + ((x >>> s) &&& a)

private lemma bByteTr (s a i x : Nat) (h : s ≤ 8) (l : a < 2^(8-s)) :
    (bAt 8 i (x >>> s) &&& a) = ((bAt 8 i x >>> s) &&& a) := by
  apply Nat.eq_of_testBit_eq
  intro p
  rw [Nat.testBit_and,Nat.testBit_and]
  by_cases e : p < 8-s
  · rw [bAtBit,Nat.testBit_shiftRight,Nat.testBit_shiftRight,bAtBit]
    rw [show s + (8*i+p)=8*i+(s+p) by omega]
    simp [show p<8 by omega,show s+p<8 by omega]
  have v : a.testBit p = false := Nat.testBit_lt_two_pow
    (l.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp e)))
  simp [v]
private lemma bByteMask {k m a i : Nat}
    (l : m < 2^72)
    (s : (List.range 9).all (fun r => bAt 8 r m == a) = true)
    (hi : i < 9*fCount k) : bAt 8 i (bPage k * m) = a := by
  have h : i % 9 < 9 := by omega
  have z := bAtTrunc (i/9) (i % 9) (bPage k*m) h
  rw [Nat.div_add_mod,bPage,bTile _ _ m l (by omega)] at z
  exact z.trans (beq_iff_eq.mp (List.all_eq_true.mp s _ (List.mem_range.mpr h)))

private lemma bByteFuse {k m a s i : Nat} (x : Nat) (hs : s ≤ 8)
    (bs : a < 2^(8-s)) (ba : a < 128) (l : m < 2^72)
    (ms : (List.range 9).all (fun r => bAt 8 r m == a) = true)
    (hi : i < 9*fCount k) :
    bAt 8 i (bFuse k s m x) = bByte s a (bAt 8 i x) := by
  have u (p z : Nat) (hp : p ≤ i) :
      bAt 8 p (z &&& (bPage k * m)) = bAt 8 p z &&& a := by
    rw [bAtAnd,bByteMask l ms (hp.trans_lt hi)]
  unfold bFuse
  dsimp only
  rw [bAddAt,u _ _ le_rfl,u _ _ le_rfl,bByteTr s a i x hs bs,bByte]
  intro r hr
  rw [u _ _ hr,u _ _ hr]
  exact (Nat.add_lt_add (Nat.and_le_right.trans_lt ba) (Nat.and_le_right.trans_lt ba)).trans_le
    (by decide)
private lemma bByteAll (k i x : Nat) (hi : i < 9*fCount k) :
    bAt 8 i (bC k (bB k (bA k x))) = uCount 8 (bAt 8 i x) := by
  have h : (List.range 256).all (fun p =>
      bByte 4 15 (bByte 2 51 (bByte 1 85 p)) == uCount 8 p) = true := by decide +kernel
  have hh := List.all_eq_true.mp h (bAt 8 i x) (List.mem_range.mpr (bAtLt 8 i x))
  rw [bC,bB,bA,bByteFuse (a:=15) _ (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) hi,
    bByteFuse (a:=51) _ (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) hi,
    bByteFuse (a:=85) _ (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) hi]
  exact beq_iff_eq.mp hh

private lemma bCountLe (n z : Nat) : uCount n z ≤ n := by
  rw [← uCountCard]
  exact (card_filter_le _ _).trans (card_range _).le

private lemma bCountSum (m n z : Nat) :
    uCount (m+n) z = uCount m z + uCount n (z >>> m) := by
  induction n with
  | zero => simp [uCount]
  | succ n ih =>
    rw [← Nat.add_assoc,uCount,uCount,ih,Nat.testBit_shiftRight,Nat.add_assoc]

private lemma bCountLow (n z : Nat) : uCount n (z % 2^n) = uCount n z := by
  rw [← uCountCard,← uCountCard]
  congr 1
  apply filter_congr
  intro p hp
  simp [Nat.testBit_mod_two_pow,mem_range.mp hp]
private lemma bCountGroup (n z : Nat) :
    uCount (8*n) z = ∑ p ∈ range n, uCount 8 (bAt 8 p z) := by
  induction n with
  | zero => simp [uCount]
  | succ n ih =>
    rw [Nat.mul_succ,bCountSum,ih,sum_range_succ,bAt,bCountLow]

private def bHorner : Nat → Nat → Nat
 | 0, _ => 0
 | m+1, x => x + (bHorner m x <<< 8)

private lemma bHornerEq (x : Nat) : bHorner 9 x = x * ((2^72-1)/255) := by
  simp only [bHorner,Nat.shiftLeft_eq]
  norm_num
  ring
private lemma bHornerBound (x m i : Nat)
    (h : ∀ j ≤ i, bAt 8 j x ≤ 8) (l : m ≤ 9) :
    bAt 8 i (bHorner m x) ≤ m*8 ∧
    bAt 8 i (bHorner m x) =
       ∑ j ∈ range m, if j ≤ i then bAt 8 (i-j) x else 0 := by
  induction m generalizing i with
  | zero => simp [bHorner,bAtZero]
  | succ m ih =>
    have m9 : m ≤ 9 := by omega
    have q (r : Nat) (hr : r ≤ i) :
        bAt 8 r (bHorner m x <<< 8) ≤ m*8 := by
      cases r with
      | zero =>
        have e := bAtShift0 8 0 (bHorner m x) 1 (by decide)
        simp only [Nat.mul_one] at e
        rw [e]
        omega
      | succ r =>
        have e := bAtShift 8 (r+1) (bHorner m x) 1 (by omega)
        simp only [Nat.mul_one,Nat.add_sub_cancel] at e
        rw [e]
        exact (ih r (fun j hj => h j (by omega)) m9).1
    rw [bHorner,bAddAt]
    · refine ⟨?_,?_⟩
      · have v := q i le_rfl
        have u := h i le_rfl
        omega
      rw [sum_range_succ',ite_eq_left (Nat.zero_le i),Nat.sub_zero,add_comm]
      congr 1
      cases i with
      | zero =>
        have e := bAtShift0 8 0 (bHorner m x) 1 (by decide)
        simpa using e
      | succ i =>
        have e := bAtShift 8 (i+1) (bHorner m x) 1 (by omega)
        simp only [Nat.mul_one,Nat.add_sub_cancel] at e
        rw [e,(ih i (fun j hj => h j (by omega)) m9).2]
        apply sum_congr rfl
        intro j _
        simp
    intro r hr
    have a := q r hr
    have b := h r hr
    omega

private lemma bTopMask (x i : Nat) :
    bAt 72 i x &&& (255*2^64) = bAt 8 (9*i+8) x * 2^64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,bAtBit,← Nat.shiftLeft_eq,← Nat.shiftLeft_eq,Nat.testBit_shiftLeft,
    Nat.testBit_shiftLeft,bAtBit,show (255:Nat) = 2^8-1 by decide,Nat.testBit_two_pow_sub_one]
  by_cases h : j ≥ 64
  · by_cases h' : j < 72
    · have eq : 8*(9*i+8)+(j-64) = 72*i+j := by omega
      simp [h,h',eq,show j-64 < 8 by omega]
    simp [h,h',show ¬j-64<8 by omega]
  simp [h]

private lemma bTopCount (k x i : Nat) (hi : i < fCount k) :
    bAt 72 i (bD k (bC k (bB k (bA k x)))) = uCount 72 (bAt 72 i x) * 2^64 := by
  let v := bC k (bB k (bA k x))
  have h : ∀ j ≤ 9*i+8, bAt 8 j v ≤ 8 := by
    intro j hj
    unfold v
    rw [bByteAll _ _ _ (by omega)]
    exact bCountLe _ _
  have l := (bHornerBound v 9 (9*i+8) h le_rfl).2
  change bAt 72 i (bD k v) = _
  unfold bD
  rw [bAtAnd,bPage,bTile _ _ _ (by decide) hi,bTopMask,← bHornerEq,l]
  congr 1
  rw [show 72 = 8 * 9 by decide, bCountGroup]
  refine sum_bij' (fun p _ => 8-p) (fun q _ => 8-q) ?_ ?_ ?_ ?_ ?_
  · intro a _; exact mem_range.mpr (by omega)
  · intro a _; exact mem_range.mpr (by omega)
  · intro a ha; have := mem_range.mp ha;omega
  · intro a ha; have := mem_range.mp ha;omega
  intro j hj
  have z := mem_range.mp hj
  rw [ite_eq_left (by omega),show 9*i+8-j = 9*i+(8-j) by omega]
  unfold v
  rw [bByteAll _ _ _ (by omega), bAtTrunc _ _ _ (by omega)]

private lemma bAmountAt {k j w : Nat} (h : j < fCount k) (hk : k ≤ 7) :
    bAt 72 j ((bPage k * (128-w) + bBias k) <<< 64) =
      (128 - w + bAt 72 j (bBias k)) * 2^64 := by
  have s (p : Nat) (hp : p ≤ j) :
      bAt 72 p (bPage k * (128-w) + bBias k) = 128-w + bAt 72 p (bBias k) := by
    rw [bAddAt,bPage,bTile _ _ _ (by omega) (by omega)]
    intro i hi
    rw [bPage,bTile _ _ _ (by omega) (by omega)]
    have e := bBiasBound hk i
    omega
  rw [Nat.shiftLeft_eq,bMulAt,s _ le_rfl]
  intro i hi
  rw [s i hi]
  have e := bBiasBound hk i
  omega
private lemma bScoreAt {k j w : Nat} (x : Nat) (h : j < fCount k) (hk : k ≤ 7) :
    bAt 72 j (bD k (bC k (bB k (bA k x))) + ((bPage k * (128-w) + bBias k) <<< 64)) =
      (uCount 72 (bAt 72 j x) + (128 - w + bAt 72 j (bBias k))) * 2^64 := by
  rw [bAddAt,bTopCount _ _ _ h,bAmountAt h hk,← add_mul]
  intro i hi
  rw [bTopCount _ _ _ (hi.trans_lt h),bAmountAt (hi.trans_lt h) hk]
  have a := bCountLe 72 (bAt 72 i x)
  have e := bBiasBound hk i
  omega

private lemma bFlagHit {k j w : Nat} (x : Nat) (h : j < fCount k) (hk : k ≤ 7)
    (t : w ≤ uCount 72 (bAt 72 j x) + bAt 72 j (bBias k)) :
    (bFlag k w x).testBit (72*j+71) = true := by
  have c := bAtBit 72 j (bFlag k w x) 71
  rw [decide_eq_true (by decide : 71 < 72),Bool.true_and] at c
  have qi : Nat.testBit (128 * 2^64) 71 = true := by decide
  rw [← c,bFlag,bAtAnd,bScoreAt _ h hk,bPage,bTile _ _ _ (by decide) h,
    Nat.testBit_and,qi,Bool.and_true]
  rw [← Nat.shiftLeft_eq,Nat.testBit_shiftLeft,decide_eq_true (by decide : 71 ≥ 64),
    Bool.true_and,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  have a := bCountLe 72 (bAt 72 j x)
  have e := bBiasBound hk j
  omega

private lemma eAuditSound (k : Nat) (gs : List Nat) (r x i : Nat)
    (h : eAudit k gs r x = true) (e : x.testBit i = true) :
    eFinal k (bSingle k (i / 72) 0 gs) = true := by
  induction r generalizing x with
  | zero =>
    rw [eAudit,beq_iff_eq] at h
    simp [h] at e
  | succ t ih =>
    rw [eAudit,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at h
    rcases h with h|h
    · simp [h] at e
    by_cases z : bLead 22 x = i
    · rw [← z]
      exact h.1
    refine ih _ h.2 ?_
    rw [Nat.testBit_xor,e,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
    simp [z]

private lemma eImp {k : Nat} {gs ts : List Nat}
    (hk : k ≤ 7) (hs : gs.length = k) (ht : ts.length = k)
    (hg : ∀ u ∈ gs, u < 35) (hl : ∀ t ∈ ts, t ≤ 5)
    (matchT : fPick (fCount k) (bMask k) ts)
    (s : bThreshold k ≤ uCount 72 (bVec gs ts >>> 105) + (ts.map bWt).sum)
    (ch : ePass k gs = true) : eFinal k (bVec gs ts) = true := by
  obtain ⟨j,hj,ok⟩ := matchT
  obtain ⟨a,b⟩ := bPackAt (k:=k) ok hg hl (hs.trans ht.symm)
  rw [← a,← bBiasEq hk ht ok] at s
  have fl := bFlagHit _ hj hk s
  have o := eAuditSound _ _ _ _ _ ch fl
  rw [show (72*j+71)/72=j by omega,b] at o
  exact o

-- A dual table for the incidence pattern. Row r contributes the mask
-- bUn[r]. For each point we verify the corresponding row combination,
-- so every recovered membership bit is justified by the original rows.
private def bV (r : Nat) := bUn[r]?.getD 0
private def bBit (x i : Nat) := (x.testBit i).toNat
private def bX (f : Nat → Nat) : List Nat → Nat
 | [] => 0
 | r :: rs => f r ^^^ bX f rs
private def bLin (x r : Nat) := if (bV r).testBit x then uM r else 0
private def bDual (x : Nat) := bX (bLin x) (List.range 175)
private def bOkD (x : Nat) := bDual x == (if uOK x then 2^x else 0)
private def bOkP (x : Nat) :=
  !uOK x || decide ((yCol x ∩ yFirst).card = 3)
private def bR (x : Nat) := yAll.filter fun r => (bV r).testBit x

private lemma bBitXor (x y i : Nat) : bBit (x ^^^ y) i = (bBit x i + bBit y i) % 2 := by
  simp only [bBit,Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> decide
private lemma bXBits (f : Nat → Nat) (is : List Nat) (x : Nat) :
    bBit (bX f is) x = (is.map (fun i => bBit (f i) x)).sum % 2 := by
  induction is with
  | nil => simp [bBit,bX]
  | cons r rs ih =>
    rw [bX,bBitXor,ih,Nat.add_mod_mod,List.map_cons,List.sum_cons]

private lemma bDualPoint (d : (List.range 175).all bOkD = true)
    {x y : Nat} (hx : x < 175) (hy : y ∈ uD) :
    (yCol y ∩ bR x).card % 2 = if y = x then 1 else 0 := by
  have v := List.all_eq_true.mp d x (List.mem_range.mpr hx)
  rw [bOkD,beq_iff_eq,bDual] at v
  have w := bXBits (bLin x) (List.range 175) y
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,v] at w
  have ep : (yCol y ∩ bR x).card = ∑ i ∈ range 175, bBit (bLin x i) y := by
    rw [yCardI,bR,sum_filter]
    apply sum_congr rfl
    intro i hi
    simp only [yColR (uOKD.mp hy).1 (mem_range.mp hi),uRow,uSetMem,
      and_iff_right (uOKD.mp hy).1]
    unfold bLin bBit
    cases a : (bV i).testBit x <;> cases b : (uM i).testBit y <;> simp [b]
  rw [ep,← w]
  by_cases a : y = x
  · subst y
    simp [bBit,(uOKD.mp hy).2]
  split <;> simp [bBit,Ne.symm a]

private lemma bRecover (d : (List.range 175).all bOkD = true)
    {S : Pt} (sa : S ⊆ uD) {x : Nat} (hx : x < 175) :
    (∑ r ∈ yBad S, bBit (bV r) x) % 2 = if x ∈ S then 1 else 0 := by
  have sub : bR x ⊆ yAll := filter_subset _ _
  have e : (∑ r ∈ yBad S, bBit (bV r) x) = (yBad S ∩ bR x).card := by
    rw [inter_comm,yCardI]
    refine sum_congr rfl fun i hi => ?_
    simp only [bR,mem_filter,(mem_filter.mp hi).1,true_and,bBit]
    cases (bV i).testBit x <;> simp
  rw [e,yPer sa sub,← sum_nat_mod,yReverse sa sub,sum_nat_mod,
    sum_congr rfl (fun i hi => bDualPoint d hx (sa hi))]
  simp only [sum_ite_eq']
  split <;> decide

private lemma bParents (p : (List.range 175).all bOkP = true)
    {S : Pt} (sa : S ⊆ uD) (sc : S.card = 80) :
    (yBad S ∩ yFirst).card % 2 = 0 := by
  have sub : yFirst ⊆ yAll := by
    intro i hi
    exact mem_range.mpr ((mem_range.mp hi).trans (by decide))
  have aux (x : Nat) (hx : x ∈ S) : (yCol x ∩ yFirst).card = 3 := by
    obtain ⟨r,v⟩ := uOKD.mp (sa hx)
    have h := List.all_eq_true.mp p x (List.mem_range.mpr r)
    simpa [bOkP,v] using h
  rw [yPer sa sub,← sum_nat_mod,yReverse sa sub,sum_const_nat aux,sc]

-- Translation always acts on the five complete layers before the four
-- forbidden points are removed. There is no symmetry assumption on uD.
private def bFront (p i : Nat) := if i % 35 + p < 35 then i+p else i+p-35
private def bBack (p i : Nat) := if p ≤ i % 35 then i-p else 35-p+i
private def bUpper (p : Nat) := ((2^175-1)/(2^35-1)) * ((2^35-1) - (2^p-1))
private def bLower (p : Nat) := ((2^175-1)/(2^35-1)) * (2^p-1)
private def bMaskCheck (p : Nat) :=
  (List.range 175).all fun i =>
    ((bUpper p).testBit i == decide (p ≤ i % 35)) &&
    ((bLower p).testBit i == decide (i % 35 < p))
private def bSpinCheck (p : Nat) :=
  (List.range 35).all fun g => (List.range 6).all fun t =>
    bSpin p (bFull g t) == bFull ((g+p) % 35) t
private structure bRotData : Prop where
  mask : (List.range 35).all bMaskCheck = true
  spin : (List.range 35).all bSpinCheck = true

private lemma bGoBack {p i : Nat} (hp : p < 35) : bBack p (bFront p i) = i := by
  unfold bBack bFront
  split_ifs <;> omega
private lemma bGoFront {p i : Nat} (hp : p < 35) : bFront p (bBack p i) = i := by
  unfold bBack bFront
  split_ifs <;> omega
private lemma bBackLayer {p i : Nat} (hp : p < 35) :
    bBack p i / 35 = i / 35 := by
  unfold bBack
  split <;> omega
private lemma bFrontLayer {p i : Nat} (hp : p < 35) :
    bFront p i / 35 = i / 35 := by
  unfold bFront
  split <;> omega

private lemma bSpinBit (h : bRotData) {p i : Nat} (hp : p < 35) (hi : i < 175) (x : Nat) :
    (bSpin p x).testBit i = x.testBit (bBack p i) := by
  have e := List.all_eq_true.mp
    (List.all_eq_true.mp h.mask p (List.mem_range.mpr hp)) i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true,beq_iff_eq] at e
  change ((x <<< p) &&& bUpper p ||| (x >>> (35-p)) &&& bLower p).testBit i = _
  rw [Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,e.1,e.2,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  by_cases q : p ≤ i % 35
  · simp [bBack,q,not_lt.mpr q,show i≥p by omega]
  simp [bBack,q,lt_of_not_ge q]

private lemma bEqui (h : bRotData) {p i g t : Nat} (hp : p < 35) (hi : i < 175)
    (hg : g < 35) (ht : t ≤ 5) :
    bBit (bFull g t) (bBack p i) = bBit (bFull ((g+p) % 35) t) i := by
  have e := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h.spin p (List.mem_range.mpr hp)) g (List.mem_range.mpr hg)) t
    (List.mem_range.mpr (by omega))
  rw [beq_iff_eq] at e
  rw [bBit,bBit,← e,bSpinBit h hp hi]

private lemma bSpinCount (h : bRotData) {p : Nat} (hp : p < 35) (x n : Nat)
    (hn : n = 0 ∨ n = 105) :
    ((uSet (bSpin p x)).filter fun i => n ≤ i).card =
    ((uSet x).filter fun i => n ≤ i).card := by
  apply card_bij' (fun i _ => bBack p i) (fun i _ => bFront p i)
  · intro i hi
    obtain ⟨a,v⟩ := mem_filter.mp hi
    obtain ⟨w,b⟩ := uSetMem.mp a
    rw [bSpinBit h hp w] at b
    have l := bBackLayer (i:=i) hp
    exact mem_filter.mpr ⟨uSetMem.mpr ⟨by omega,b⟩,by omega⟩
  · intro i hi
    obtain ⟨a,v⟩ := mem_filter.mp hi
    obtain ⟨w,b⟩ := uSetMem.mp a
    have l := bFrontLayer (i:=i) hp
    have lt : bFront p i < 175 := by omega
    refine mem_filter.mpr ⟨uSetMem.mpr ⟨lt,?_⟩,by omega⟩
    rw [bSpinBit h hp lt,bGoBack hp,b]
  · intro i _; exact bGoFront hp
  intro i _; exact bGoBack hp

private lemma bSpinSize (h : bRotData) {p : Nat} (hp : p < 35) (x : Nat) :
    (uSet (bSpin p x)).card = uCount 175 x := by
  have q := bSpinCount h hp x 0 (Or.inl rfl)
  simpa [uSet,uCountCard] using q
private lemma bSpinTail (h : bRotData) {p : Nat} (hp : p < 35) (x : Nat) :
    (yTail (uSet (bSpin p x))).card ≤ uCount 72 (x >>> 105) := by
  change ((uSet _).filter _).card ≤ _
  rw [bSpinCount h hp x 105 (Or.inr rfl),← uCountCard]
  apply card_le_card_of_injOn (fun i => i-105)
  · intro i hi
    obtain ⟨a,v⟩ := mem_filter.mp hi
    obtain ⟨w,b⟩ := uSetMem.mp a
    change i-105 ∈ _
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    rw [Nat.testBit_shiftRight,Nat.add_sub_of_le v,b]
  intro i hi j hj eq
  have a := (mem_filter.mp hi).2
  have b := (mem_filter.mp hj).2
  dsimp at eq
  omega

private lemma bNoDel {y : Nat} (h : uSet y ⊆ uD) : y &&& bRm = 0 := by
  have z : uSet bRm = ({105,109,115,129} : Pt) := by decide +kernel
  have a : uSet (y &&& bRm) = ∅ := by
    rw [uAnd,z]
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact (mem_sdiff.mp (h (mem_inter.mp hi).1)).2 (mem_inter.mp hi).2
  have t := uBlank.mpr a
  have r : y &&& bRm < 2^175 := Nat.and_le_right.trans_lt (by decide : bRm < 2^175)
  rw [uNon,Nat.mod_eq_of_lt r] at t
  simpa using t

-- Counting the occupied groups. A tag from zero through four records one
-- odd row in that group. Tag five records the two short rows together.
private def bRoots (E : Pt) := E.image yRoot
private def bFiber (E : Pt) (i : Nat) := E.filter fun r => yRoot r = i
private def bType (E : Pt) (i : Nat) :=
  if h : (bFiber E i).card = 1 then
    (bFiber E i).min' (card_pos.mp (by omega)) / 35
  else 5
private def bBlk (g t : Nat) : Pt := if t = 5 then {g+35,g+70} else {g+35*t}
private def bLocal (E : Pt) := ∀ g ∈ bRoots E,
  bType E g ≤ 5 ∧ bFiber E g = bBlk g (bType E g)

private lemma bRootL {E : Pt} {g : Nat} (h : g ∈ bRoots E) : g < 35 := by
  obtain ⟨r,_,rfl⟩ := mem_image.mp h
  exact Nat.mod_lt _ (by decide)
private lemma bFiberNe {E : Pt} {g : Nat} (h : g ∈ bRoots E) :
    (bFiber E g).Nonempty := by
  obtain ⟨r,a,b⟩ := mem_image.mp h
  exact ⟨r,mem_filter.mpr ⟨a,b⟩⟩

private lemma bLocalOf {E : Pt} (sub : E ⊆ yAll) (rule : yRule E) : bLocal E := by
  intro g hg
  have n := bFiberNe hg
  by_cases z : (bFiber E g).card = 1
  · obtain ⟨r,e⟩ := card_eq_one.mp z
    have m : r ∈ bFiber E g := by simp [e]
    obtain ⟨a,f⟩ := mem_filter.mp m
    have h := mem_range.mp (sub a)
    have b : bType E g = r/35 := by simp [bType,e]
    unfold yRoot at f
    rw [b,e,bBlk,ite_eq_right (by omega)]
    exact ⟨by omega,by rw [show g+35*(r/35)=r by omega]⟩
  have two : 2 ≤ (bFiber E g).card := by
    have := card_pos.mpr n
    omega
  rcases rule with sep | short
  · have le : (bFiber E g).card ≤ 1 := by
      apply card_le_one.mpr
      intro r hr j hj
      obtain ⟨a,p⟩ := mem_filter.mp hr
      obtain ⟨b,q⟩ := mem_filter.mp hj
      exact sep j b r a (p.trans q.symm)
    omega
  rw [bType,dite_eq_right z,bBlk,ite_eq_left rfl]
  refine ⟨le_rfl,eq_of_subset_of_card_le ?_ ?_⟩
  · intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    obtain ⟨l,r⟩ := mem_Ico.mp (short a)
    unfold yRoot at b
    simp only [mem_insert,mem_singleton]
    omega
  simpa using two
private lemma bGroupSum {E : Pt} (lc : bLocal E) (f : Nat → Nat) :
    (∑ i ∈ E, f i) =
      ∑ g ∈ bRoots E, if bType E g = 5 then f (g+35) + f (g+70) else f (g+35*bType E g) := by
  rw [← sum_fiberwise_of_maps_to (show ∀ i ∈ E, yRoot i ∈ bRoots E from
    fun _ hi => mem_image_of_mem yRoot hi) f]
  refine sum_congr rfl fun g hg => ?_
  change (∑ i ∈ bFiber E g, f i) = _
  rw [(lc g hg).2,bBlk]
  split <;> simp
private def bInd (t v : Nat) : Nat := if t = v then 1 else 0
private lemma bGroupCounts {E : Pt} (lc : bLocal E) :
    E.card = (bRoots E).card + ∑ g ∈ bRoots E, bInd (bType E g) 5 ∧
    (E ∩ yFirst).card = ∑ g ∈ bRoots E, bInd (bType E g) 0 ∧
    (E ∩ yShort).card = ∑ g ∈ bRoots E, bWt (bType E g) := by
  refine ⟨?_,?_,?_⟩
  · rw [card_eq_sum_ones,bGroupSum lc,card_eq_sum_ones,← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    simp only [bInd]
    split <;> simp
  · rw [inter_comm,yCardI,bGroupSum lc]
    apply sum_congr rfl
    intro g hg
    have hg' := bRootL hg
    simp only [bInd,yFirst,mem_range]
    split_ifs <;> omega
  rw [inter_comm,yCardI,bGroupSum lc]
  apply sum_congr rfl
  intro g hg
  have hg' := bRootL hg
  simp only [bWt,yShort,mem_Ico]
  split_ifs <;> omega
private lemma bGroupBits {E : Pt} (lc : bLocal E) (x : Nat) :
    (∑ g ∈ bRoots E, bBit (bFull g (bType E g)) x) % 2 =
      (∑ r ∈ E, bBit (bV r) x) % 2 := by
  rw [bGroupSum lc,sum_nat_mod (bRoots E) 2,sum_nat_mod (bRoots E) 2
    (fun g => if bType E g = 5 then bBit (bV (g+35)) x + bBit (bV (g+70)) x
      else bBit (bV (g+35*bType E g)) x)]
  congr 1
  refine sum_congr rfl fun g _ => ?_
  unfold bFull bV
  split
  · rw [bBitXor,Nat.mod_mod]
  rfl

private lemma bTotal {S : Pt} (h : YFacts) (sa : S ⊆ uD)
    (sc : S.card = 80) (le : (yBad S).card ≤ 7)
    (par : (yBad S ∩ yFirst).card % 2 = 0) :
    ((yBad S).card = 7 ∧ (ySmall S).card = 7) ∨
    ((yBad S).card = 6 ∧ (ySmall S).card = 6 ∧ (yBad S ∩ yFirst).card = 0) ∨
    ((yBad S).card = 7 ∧ (ySmall S).card = 5 ∧ yBad S ⊆ yShort) := by
  by_cases e : (yBad S).card = 7
  · rcases yBounds h sa sc e with a|a
    · exact Or.inl ⟨e,a.1⟩
    exact Or.inr (Or.inr ⟨e,a.1,a.2.1⟩)
  have l := yLongBound h sa
  have b := yLoss h sa
  have k := yDecomp S
  have n := yNTotal h sa
  have w := yNSum (yBad S)
  have f : (∑ i ∈ yFirst, yN (yBad S) i % 2) ≤ ∑ i ∈ yFirst, yN (yBad S) i :=
    sum_le_sum fun _ _ => Nat.mod_le _ _
  have t : (yBad S ∩ yFirst).card + (yBad S ∩ yShort).card + (yBad S ∩ yLong).card =
      (yBad S).card := by
    rw [inter_comm _ yFirst,inter_comm _ yShort,inter_comm _ yLong,
      yCardI,yCardI,yCardI,← sum_add_distrib,← sum_add_distrib,card_eq_sum_ones]
    apply sum_congr rfl
    intro r hr
    have := mem_range.mp (mem_filter.mp hr).1
    simp only [yFirst,yShort,yLong,mem_range,mem_Ico]
    split_ifs <;> omega
  omega

private lemma bApart {S : Pt} (h : YFacts) (sa : S ⊆ uD)
    (e : (ySmall S).card = (yBad S).card) :
    (bRoots (yBad S)).card = (yBad S).card ∧ yApart (yBad S) := by
  have sub : yClean S ⊆ yBad S := filter_subset _ _
  have low := card_le_card (yCleanBound h sa)
  have q := card_le_card (image_mono yRoot sub)
  have eq : ((yBad S).image yRoot).card = (yBad S).card :=
    le_antisymm card_image_le (by omega)
  exact ⟨eq,fun r hr j hj f => card_image_iff.mp eq hj hr f⟩

private lemma bDouble {S : Pt} (h : YFacts) (sa : S ⊆ uD)
    (ec : (yBad S).card = 7) (sm : (ySmall S).card = 5)
    (short : yBad S ⊆ yShort) :
    (bRoots (yBad S)).card = 6 := by
  have aux (g : Nat) (_hg : g ∈ yFirst) :
      (yN (yBad S) g % 2) + yN (yBad S) g =
        2 * (if g ∈ bRoots (yBad S) then 1 else 0) := by
    have lo : yN (yBad S) g ≤ 2 := by
      have sub : bFiber (yBad S) g ⊆ {g+35,g+70} := by
        intro i hi
        obtain ⟨a,f⟩ := mem_filter.mp hi
        obtain ⟨l,r⟩ := mem_Ico.mp (short a)
        unfold yRoot at f
        simp only [mem_insert,mem_singleton]
        omega
      exact (card_le_card sub).trans (by simp)
    split
    next a =>
      have q : 0 < yN (yBad S) g := card_pos.mpr (bFiberNe a)
      omega
    next a =>
      have q : ¬ 0 < yN (yBad S) g := by
        intro n
        obtain ⟨r,hr⟩ := card_pos.mp n
        exact a (mem_image.mpr ⟨r,mem_filter.mp hr⟩)
      omega
  have v := sum_congr (s₁:=yFirst) rfl aux
  have sub : bRoots (yBad S) ⊆ yFirst := fun _ hg => mem_range.mpr (bRootL hg)
  rw [sum_add_distrib,yNTotal h sa,yNSum,← mul_sum,← card_filter,
    filter_mem_eq_inter,inter_eq_right.mpr sub] at v
  omega

private def bShape (E : Pt) :=
  let X := bRoots E
  let f := bType E
  (X.card = 7 ∧ (∀ g ∈ X, f g ≤ 4) ∧
    (∑ g ∈ X, bInd (f g) 0) % 2 = 0) ∨
  (X.card = 6 ∧ ∀ g ∈ X, 1 ≤ f g ∧ f g ≤ 4) ∨
  (X.card = 6 ∧ (∀ g ∈ X, f g = 5 ∨ f g = 1 ∨ f g = 2) ∧
    (∑ g ∈ X, bInd (f g) 5) = 1)

private lemma bNoTag {X : Pt} {f : Nat → Nat} {t : Nat}
    (h : (∑ g ∈ X, bInd (f g) t) = 0) {g : Nat} (hg : g ∈ X) : f g ≠ t := by
  intro e
  have v := (sum_eq_zero_iff_of_nonneg (s:=X)
    (fun i _ => Nat.zero_le (bInd (f i) t))).mp h g hg
  simp [bInd,e] at v

private lemma bReady (h : YFacts) (p : (List.range 175).all bOkP = true)
    {S : Pt} (sa : S ⊆ uD) (sc : S.card = 80) (le : (yBad S).card ≤ 7) :
    bLocal (yBad S) ∧ bShape (yBad S) ∧
      bThreshold (bRoots (yBad S)).card ≤ (yTail S).card +
        ∑ g ∈ bRoots (yBad S), bWt (bType (yBad S) g) := by
  have par := bParents p sa sc
  have tot := bTotal h sa sc le par
  have loss := yLoss h sa
  have de := yDecomp S
  have sub : yBad S ⊆ yAll := filter_subset _ _
  have rule : yRule (yBad S) := by
    rcases tot with a|a|a
    · exact Or.inl (bApart h sa (by omega)).2
    · exact Or.inl (bApart h sa (by omega)).2
    exact Or.inr a.2.2
  have lc := bLocalOf sub rule
  have co := bGroupCounts lc
  have small (e : (yBad S).card = (bRoots (yBad S)).card) :
      ∀ g ∈ bRoots (yBad S), bType (yBad S) g ≤ 4 := by
    have z : (∑ g ∈ bRoots (yBad S), bInd (bType (yBad S) g) 5) = 0 := by omega
    intro g hg
    have := bNoTag z hg
    have l := (lc g hg).1
    omega
  refine ⟨lc,?_⟩
  unfold bShape
  dsimp only
  rw [← co.2.2]
  rcases tot with a|a|a
  · have v := (bApart h sa (by omega)).1
    refine ⟨Or.inl ⟨by omega,small v.symm,by omega⟩,?_⟩
    rw [bThreshold,ite_eq_left (by omega)]
    omega
  · have v := (bApart h sa (by omega)).1
    refine ⟨Or.inr (Or.inl ⟨by omega,?_⟩),?_⟩
    · intro g hg
      have z : (∑ x ∈ bRoots (yBad S), bInd (bType (yBad S) x) 0) = 0 := by omega
      exact ⟨Nat.one_le_iff_ne_zero.mpr (bNoTag z hg),small v.symm g hg⟩
    rw [bThreshold,ite_eq_right (by omega)]
    omega
  have v := bDouble h sa a.1 a.2.1 a.2.2
  refine ⟨Or.inr (Or.inr ⟨v,?_,by omega⟩),?_⟩
  · intro g hg
    by_cases ht : bType (yBad S) g = 5
    · exact Or.inl ht
    have u := (lc g hg).2
    rw [bBlk,ite_eq_right ht] at u
    have r : g+35*bType (yBad S) g ∈ bFiber (yBad S) g := by rw [u];simp
    obtain ⟨lo,hi⟩ := mem_Ico.mp (a.2.2 (mem_filter.mp r).1)
    have := bRootL hg
    omega
  rw [bThreshold,ite_eq_right (by omega)]
  omega

private lemma fParity (ts : List Nat) (m : Nat) (a : ∀ t ∈ ts, t ≤ 4)
    (p : (ts.map fun z => bInd z 0).sum % 2 = m) : fCode m ts := by
  induction ts generalizing m with
  | nil => subst m; simp [fCode,fEnd]
  | cons t ts ih =>
    have l := a t (by simp)
    have lt := Nat.mod_lt ((ts.map fun z => bInd z 0).sum) (by decide : 0 < 2)
    have lo := fun u hu => a u (List.mem_cons_of_mem t hu)
    rw [List.map_cons,List.sum_cons] at p
    unfold bInd at p lt
    rw [fCode]
    by_cases q : t = 0
    · simp only [q,ite_true] at p
      left
      refine ⟨by unfold fMark;split <;> omega,ih _ lo ?_⟩
      unfold bInd fNext
      split_ifs <;> omega
    simp only [ite_eq_right q,zero_add] at p
    exact Or.inr ⟨⟨by omega,by unfold fRad;split <;> omega⟩,ih _ lo p⟩

private lemma bPat7 (ts : List Nat) (l : ts.length = 7) (a : ∀ t ∈ ts, t ≤ 4)
    (p : (ts.map fun z => bInd z 0).sum % 2 = 0) :
    fPick (fCount 7) (bMask 7) ts := by
  have v := fCodeSlot _ _ (fParity ts 0 a p)
  rw [l] at v
  exact v

private lemma bPat6 (ts : List Nat) (l : ts.length = 6) (a : ∀ t ∈ ts, 1 ≤ t ∧ t ≤ 4) :
    fPick (fCount 6) (bMask 6) ts := by
  have h : fCode 2 ts := by
    clear l
    induction ts with
    | nil => exact Or.inr (Or.inl rfl)
    | cons t ts ih =>
      rw [fCode]
      exact Or.inr ⟨a t (by simp),ih fun u hu => a u (List.mem_cons_of_mem t hu)⟩
  have v := fCodeSlot _ _ h
  rw [l] at v
  exact fLeft v

private lemma fPaired (ts : List Nat) (m : Nat)
    (a : ∀ t ∈ ts, t = 5 ∨ t = 1 ∨ t = 2)
    (lo : 3 ≤ m) (p : (ts.map fun z => bInd z 5).sum + m = 4) : fCode m ts := by
  induction ts generalizing m with
  | nil =>
    simp at p
    subst m
    exact Or.inr (Or.inr rfl)
  | cons t ts ih =>
    have l := a t (by simp)
    have tail := fun u hu => a u (List.mem_cons_of_mem t hu)
    rw [List.map_cons,List.sum_cons] at p
    unfold bInd at p
    rw [fCode]
    by_cases e : t = 5
    · simp only [e,ite_true] at p
      have : m = 3 := by omega
      subst m
      refine Or.inl ⟨e,ih 4 tail (by decide) ?_⟩
      unfold bInd
      omega
    simp only [ite_eq_right e,zero_add] at p
    exact Or.inr ⟨⟨by omega,by unfold fRad;split <;> omega⟩,ih _ tail lo p⟩

private lemma bPatD (ts : List Nat) (l : ts.length = 6)
    (a : ∀ t ∈ ts, t = 5 ∨ t = 1 ∨ t = 2)
    (p : (ts.map fun z => bInd z 5).sum = 1) :
    fPick (fCount 6) (bMask 6) ts := by
  have v := fCodeSlot _ _ (fPaired ts 3 a (by decide) (by rw [p]))
  rw [l] at v
  exact fRight (fBuildBits 6 2) v

-- Minimize the sum of the translated representatives. Moving the
-- origin to a point a adds 35 for each point preceding a and subtracts
-- a from each representative. This gives the bound used by eSweep.
private def bSub (p i : Nat) := (i+35-p) % 35
private def bSlide (X : Pt) (p : Nat) := X.image (bSub p)
private lemma bSubLt (p i : Nat) : bSub p i < 35 := Nat.mod_lt _ (by decide)
private lemma bSubInv {p i : Nat} (hp : p < 35) (hi : i < 35) :
    (bSub p i + p) % 35 = i := by unfold bSub;omega
private lemma bSubInj {X : Pt} (s : X ⊆ yFirst) {p : Nat} (hp : p < 35) :
    Set.InjOn (bSub p) X := by
  intro i hi j hj e
  rw [← bSubInv hp (mem_range.mp (s hi)),← bSubInv hp (mem_range.mp (s hj)),e]
private lemma bSlideLe (X : Pt) (p : Nat) {g : Nat} (hg : g ∈ bSlide X p) :
    g < 35 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hg
  exact bSubLt p i
private lemma bSlideBack {X : Pt} (s : X ⊆ yFirst) {p g : Nat} (hp : p < 35)
    (hg : g ∈ bSlide X p) : (g+p) % 35 ∈ X := by
  obtain ⟨i,h,rfl⟩ := mem_image.mp hg
  rw [bSubInv hp (mem_range.mp (s h))]
  exact h
private lemma bSlideSum {X : Pt} (s : X ⊆ yFirst) {p : Nat} (hp : p < 35)
    (f : Nat → Nat) : (∑ g ∈ bSlide X p, f ((g+p) % 35)) = ∑ i ∈ X, f i := by
  rw [bSlide,sum_image (bSubInj s hp)]
  exact sum_congr rfl fun i hi => by rw [bSubInv hp (mem_range.mp (s hi))]
private lemma bChoose {X : Pt} (s : X ⊆ yFirst) :
    ∃ p < 35, ∀ a ∈ bSlide X p,
      a * X.card ≤ 35 * ((bSlide X p).filter (· < a)).card := by
  obtain ⟨p,hp,h⟩ := exists_min_image (range 35)
    (fun q => ∑ i ∈ X, bSub q i) ⟨0,mem_range.mpr (by decide)⟩
  replace hp := mem_range.mp hp
  refine ⟨p,hp,?_⟩
  intro a ha
  have al := bSlideLe X p ha
  have eq : (∑ g ∈ bSlide X p, bSub a g) = ∑ i ∈ X, bSub ((a+p) % 35) i := by
    rw [bSlide,sum_image (bSubInj s hp)]
    apply sum_congr rfl
    intro i hi
    have il := mem_range.mp (s hi)
    unfold bSub
    omega
  have eq' : (∑ g ∈ bSlide X p, g) = ∑ i ∈ X, bSub p i :=
    sum_image (f:=fun g => g) (bSubInj s hp)
  have c : (bSlide X p).card = X.card := card_image_iff.mpr (bSubInj s hp)
  have step (g : Nat) (hg : g ∈ bSlide X p) :
      bSub a g + a = g + 35 * (if g < a then 1 else 0) := by
    have gl := bSlideLe X p hg
    unfold bSub
    split <;> omega
  have sum := sum_congr (s₁:=bSlide X p) rfl step
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← card_filter,
    sum_const,nsmul_eq_mul,c,eq,eq',Nat.cast_id,mul_comm X.card] at sum
  have low : (∑ i ∈ X, bSub p i) ≤ ∑ i ∈ X, bSub ((a+p) % 35) i :=
    h _ (mem_range.mpr (Nat.mod_lt _ (by decide)))
  omega

private def bList (X : Pt) (p : Nat) := (bSlide X p).sort (· ≤ ·)
private lemma bListed {X : Pt} {p : Nat} (s : X ⊆ yFirst) (hp : p < 35) :
    (bList X p).length = X.card := by
  rw [bList,length_sort,bSlide,card_image_iff.mpr (bSubInj s hp)]

private lemma eSweepSound {k : Nat} (hk : 0 < k)
    (pre xs : List Nat) (lo : Nat) (hxs : xs.length ≤ k)
    (gt : ∀ a ∈ xs, lo ≤ a) (ord : xs.Pairwise (· < ·))
    (bd : ∀ a ∈ xs, a * k ≤ 35 * ((k-xs.length) + (xs.toFinset.filter (· < a)).card))
    (test : eSweep k xs.length lo pre = true) :
    eTerm k (pre ++ xs) = true := by
  induction xs generalizing pre lo with
  | nil => simpa [eSweep] using test
  | cons x xs ih =>
    obtain ⟨low,rest⟩ := List.pairwise_cons.mp ord
    have z : ((x::xs).toFinset.filter (· < x)) = ∅ := by
      apply filter_false_of_mem
      intro v hv
      rcases List.mem_cons.mp (List.mem_toFinset.mp hv) with rfl|a
      · exact lt_irrefl _
      exact not_lt.mpr (low v a).le
    have e := bd x (by simp)
    rw [z,card_empty,Nat.add_zero,List.length_cons] at e
    have l := (Nat.le_div_iff_mul_le hk).mpr e
    rw [List.length_cons,eSweep,List.all_eq_true] at test
    have a := test x (List.mem_range.mpr (Nat.lt_succ_of_le l))
    have u := gt x (by simp)
    rw [Bool.or_eq_true,decide_eq_true_eq] at a
    have v := a.resolve_left (not_lt.mpr u)
    rw [List.length_cons] at hxs
    suffices eTerm k ((pre ++ [x]) ++ xs) = true by simpa using this
    refine ih _ _ (by omega) low rest ?_ v
    intro y hy
    have q := bd y (List.mem_cons_of_mem _ hy)
    have ne : x ∉ xs.toFinset.filter (· < y) := by
      intro hx
      exact lt_irrefl _ (low x (List.mem_toFinset.mp (mem_filter.mp hx).1))
    rw [List.length_cons,List.toFinset_cons,filter_insert,ite_eq_left (low y hy),
      card_insert_of_notMem ne] at q
    omega
private lemma eNorm {X : Pt} (s : X ⊆ yFirst) (hk : 0 < X.card)
    (test : eSweep X.card X.card 0 [] = true) :
    ∃ p < 35, eTerm X.card (bList X p) = true := by
  obtain ⟨p,hp,q⟩ := bChoose s
  have l := bListed s hp
  refine ⟨p,hp,eSweepSound hk [] (bList X p) 0 l.le (fun _ _ => Nat.zero_le _) (sortedLT_sort _).pairwise ?_ ?_⟩
  · intro a ha
    rw [l,Nat.sub_self,zero_add,bList,sort_toFinset]
    exact q a ((mem_sort (s := bSlide X p) (· ≤ ·)).mp ha)
  rw [l]
  exact test

private def fWindow (p : Nat → Bool) (lo : Nat) :=
  (List.range 25).all (fun i => p (i+lo)) = true
private lemma fWindows {p : Nat → Bool}
    (h : fWindow p 0 ∧ fWindow p 25 ∧ fWindow p 50 ∧ fWindow p 75 ∧
      fWindow p 100 ∧ fWindow p 125 ∧ fWindow p 150) :
    (List.range 175).all p = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have lt := List.mem_range.mp hj
  have m (s : Nat) (v : fWindow p s) (a : s ≤ j) (b : j < s+25) : p j = true := by
    have k : (fun i => p (i+s)) (j-s) = true :=
      List.all_eq_true.mp v _ (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel a] using k
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  by_cases u : j < 25
  · exact m _ a (by omega) u
  by_cases v : j < 50
  · exact m _ b (by omega) v
  by_cases w : j < 75
  · exact m _ c (by omega) w
  by_cases x : j < 100
  · exact m _ d (by omega) x
  by_cases y : j < 125
  · exact m _ e (by omega) y
  by_cases z : j < 150
  · exact m _ f (by omega) z
  exact m _ g (by omega) lt

private def eData (x : Nat) : Bool :=
  let i := eX true x
  decide (i < 175) && (eX true i == x) && (decide (105 ≤ x) == decide (105 ≤ i)) &&
    ((List.range 35).all fun g => (List.range 6).all fun t =>
      (bFull (eG true g) (eT true t)).testBit i == (bFull g t).testBit x)
set_option maxHeartbeats 12000000 in
private lemma eChecked : (List.range 175).all eData = true := by
  apply fWindows
  unfold fWindow
  repeat' apply And.intro
  all_goals decide +kernel

private lemma eEq (a : Bool) {x : Nat} (h : x < 175) :
    eX a x < 175 ∧ eX a (eX a x) = x ∧ (105 ≤ x ↔ 105 ≤ eX a x) ∧
    ∀ g < 35, ∀ t < 6,
      bBit (bFull (eG a g) (eT a t)) (eX a x) = bBit (bFull g t) x := by
  cases a
  · simp [eX,eT,eG,h]
  have k := List.all_eq_true.mp eChecked x (List.mem_range.mpr h)
  simp only [eData,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,decide_eq_decide,
    List.all_eq_true,List.mem_range] at k
  exact ⟨k.1.1.1,k.1.1.2,k.1.2,fun g r t z => congrArg Bool.toNat (k.2 g r t z)⟩
private lemma eOn (a : Bool) (z i : Nat) (h : i < 175) :
    (eZ a z).testBit i = z.testBit (eX a i) := by
  suffices ∀ L, (eV a z L).testBit i = (decide (i ∈ L) && z.testBit (eX a i)) by
    simpa [eZ,h] using this (List.range 175)
  intro L
  induction L with
  | nil => simp [eV]
  | cons j L ih =>
    change (if z.testBit (eX a j) then 2^j ||| eV a z L else eV a z L).testBit i = _
    by_cases e : i = j
    · subst j; cases q : z.testBit (eX a i) <;>
        simp [q,Nat.testBit_or,ih]
    cases q : z.testBit (eX a j) <;> simp [Nat.testBit_or,ih,e,Ne.symm e]
private lemma ePres (a : Bool) (z n : Nat) (h : n = 0 ∨ n = 105) :
    ((uSet (eZ a z)).filter fun x => n ≤ x).card =
    ((uSet z).filter fun x => n ≤ x).card := by
  apply card_bij' (fun i _ => eX a i) (fun i _ => eX a i)
  · intro i hi
    simp only [mem_filter,uSetMem] at hi ⊢
    obtain ⟨l,_,t,_⟩ := eEq a hi.1.1
    exact ⟨⟨l,(eOn a z i hi.1.1).symm.trans hi.1.2⟩,by omega⟩
  · intro i hi
    simp only [mem_filter,uSetMem] at hi ⊢
    obtain ⟨l,r,t,_⟩ := eEq a hi.1.1
    exact ⟨⟨l,by rw [eOn a z _ l,r,hi.1.2]⟩,by omega⟩
  · intro i u;exact (eEq a (uSetMem.mp (mem_filter.mp u).1).1).2.1
  intro i u;exact (eEq a (uSetMem.mp (mem_filter.mp u).1).1).2.1
private lemma bSortedSum (X : Pt) (p : Nat) (f : Nat → Nat) :
    ((bList X p).map f).sum = ∑ i ∈ bSlide X p, f i := by
  rw [bList,← List.sum_toFinset _ (sort_nodup _ _), sort_toFinset]

private def eRoots (a : Bool) (E : Pt) := (bRoots E).image (eG a)
private lemma eInv (a : Bool) (g : Nat) (l : g < 35) :
    eG a g < 35 ∧ eG a (eG a g) = g := by
  cases a <;> simp [eG,l]
  omega
private lemma eSub (a : Bool) (E : Pt) : eRoots a E ⊆ yFirst := by
  intro i u
  obtain ⟨g,hg,rfl⟩ := mem_image.mp u
  exact mem_range.mpr (eInv a g (bRootL hg)).1
private lemma eInj (a : Bool) (E : Pt) : Set.InjOn (eG a) ↑(bRoots E) := by
  intro i hi j hj e
  rw [← (eInv a i (bRootL hi)).2,← (eInv a j (bRootL hj)).2,e]
private lemma eLen (a : Bool) (E : Pt) : (eRoots a E).card = (bRoots E).card :=
  card_image_iff.mpr (eInj _ _)

private lemma ePick (E : Pt) : ∃ a, (∑ i ∈ eRoots a E, i) % 7 ≤ 3 := by
  by_cases h : (∑ i ∈ bRoots E, i) % 7 ≤ 3
  · exact ⟨false,by rw [eRoots,sum_image (eInj _ _)];exact h⟩
  refine ⟨true,?_⟩
  have y : (∑ i ∈ bRoots E, eG true i) % 7 = (6 * ∑ i ∈ bRoots E, i) % 7 := by
    rw [mul_sum,sum_nat_mod,sum_nat_mod _ 7 (fun i => 6*i)]
    congr 1
    apply sum_congr rfl
    intro i _
    simp [eG,Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 35)]
  rw [eRoots,sum_image (eInj _ _),y,Nat.mul_mod]
  let n := ∑ i ∈ bRoots E, i
  rcases (show n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 by unfold n; omega) with u|u|u <;>
    change 6 % 7*(n % 7) % 7 ≤ 3 <;> rw [u] <;> decide

private lemma eRem {X : Pt} (s : X ⊆ yFirst) {p : Nat} (hp : p < 35)
    (h : (∑ i ∈ X, i) % 7 ≤ 3) (sz : X.card = 7) : (bList X p).sum % 7 ≤ 3 := by
  have y : (∑ i ∈ X, bSub p i) % 7 = (∑ i ∈ X, (i + (35-p))) % 7 := by
    rw [sum_nat_mod,sum_nat_mod X 7 (fun i => i + (35-p))]
    congr 1
    apply sum_congr rfl
    intro i _
    unfold bSub
    omega
  have z := bSortedSum X p id
  rw [List.map_id,bSlide,sum_image (bSubInj s hp)] at z
  simp only [id] at z
  rw [z,y,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,sz]
  omega
private def eTags (a : Bool) (E : Pt) (p : Nat) :=
  (bList (eRoots a E) p).map fun g => eT a (bType E (eG a ((g+p) % 35)))
private lemma eTagsLen (a : Bool) (E : Pt) {p : Nat} (hp : p < 35) :
    (eTags a E p).length = (bRoots E).card := by
  rw [eTags,List.length_map,bListed (eSub a E) hp,eLen]
private lemma eTagMem {a : Bool} {E : Pt} {p t : Nat} (hp : p < 35) (ht : t ∈ eTags a E p) :
    ∃ g ∈ bRoots E, eT a (bType E g) = t := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  refine ⟨eG a ((i+p) % 35),?_,rfl⟩
  obtain ⟨g,hg,f⟩ := mem_image.mp (bSlideBack (eSub a E) hp
    ((mem_sort (· ≤ ·)).mp hi))
  rw [← f,(eInv a g (bRootL hg)).2]
  exact hg
private lemma eTagSum (a : Bool) (E : Pt) {p : Nat} (hp : p < 35) (f : Nat → Nat)
    (inv : ∀ t, f (eT a t) = f t) :
    ((eTags a E p).map f).sum = ∑ g ∈ bRoots E, f (bType E g) := by
  rw [eTags,List.map_map,bSortedSum]
  refine (bSlideSum (eSub a E) hp (fun i => f (eT a (bType E (eG a i))))).trans ?_
  rw [eRoots,sum_image (eInj _ _)]
  exact sum_congr rfl fun i h => by rw [(eInv a i (bRootL h)).2,inv]

private lemma ePat {a : Bool} {E : Pt} {p : Nat} (hp : p < 35) (sh : bShape E) :
    fPick (fCount (bRoots E).card) (bMask (bRoots E).card) (eTags a E p) := by
  have e := eTagsLen a E hp
  rcases sh with ⟨n,low,ev⟩|⟨n,short⟩|⟨n,doub,one⟩
  · rw [n]
    apply bPat7 _ (e.trans n)
    · intro t ht
      obtain ⟨g,hg,rfl⟩ := eTagMem hp ht
      have l := low g hg
      unfold eT
      split_ifs <;> omega
    rw [eTagSum a E hp _ (by intro t;unfold eT bInd;split_ifs <;> omega)]
    exact ev
  · rw [n]
    apply bPat6 _ (e.trans n)
    intro t ht
    obtain ⟨g,hg,rfl⟩ := eTagMem hp ht
    have l := short g hg
    unfold eT
    split_ifs <;> omega
  rw [n]
  apply bPatD _ (e.trans n)
  · intro t ht
    obtain ⟨g,hg,rfl⟩ := eTagMem hp ht
    have l := doub g hg
    unfold eT
    split_ifs <;> omega
  rw [eTagSum a E hp _ (by intro t;unfold eT bInd;split_ifs <;> omega)]
  exact one
private lemma bVecFun (gs : List Nat) (f : Nat → Nat) :
    bVec gs (gs.map f) = bX (fun i => bFull i (f i)) gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => rw [List.map_cons,bVec,bX,ih]

private def eSol (a : Bool) (E : Pt) (p : Nat) :=
  bVec (bList (eRoots a E) p) (eTags a E p)
private lemma eBack (a : Bool) (h : bRotData) {p x : Nat} (hp : p < 35) (hx : x < 175)
    {E : Pt} (lc : bLocal E) :
    bBit (eSol a E p) (bBack p (eX a x)) =
      (∑ g ∈ bRoots E, bBit (bFull g (bType E g)) x) % 2 := by
  rw [eSol,eTags,bVecFun,bXBits,bSortedSum]
  rw [← show (∑ g ∈ eRoots a E, bBit (bFull g (eT a (bType E (eG a g)))) (eX a x)) =
      (∑ g ∈ bRoots E, bBit (bFull g (bType E g)) x) from by
    rw [eRoots,sum_image (eInj _ _)]
    apply sum_congr rfl
    intro g hg
    rw [(eInv a g (bRootL hg)).2]
    exact (eEq a hx).2.2.2 _ (bRootL hg) _ (Nat.lt_succ_of_le (lc g hg).1)]
  rw [← bSlideSum (eSub a E) hp
    (fun g => bBit (bFull g (eT a (bType E (eG a g)))) (eX a x))]
  congr 1
  apply sum_congr rfl
  intro i hi
  apply bEqui h hp (eEq a hx).1 (bSlideLe _ _ hi)
  obtain ⟨g,hg,f⟩ := mem_image.mp (bSlideBack (eSub a E) hp hi)
  rw [← f,(eInv a g (bRootL hg)).2]
  have l := (lc _ hg).1
  unfold eT
  split_ifs <;> omega
private lemma eOrig (a : Bool) (d : (List.range 175).all bOkD = true) (h : bRotData)
    {S : Pt} (sa : S ⊆ uD) (lc : bLocal (yBad S))
    {p : Nat} (hp : p < 35) :
    S = uSet (eZ a (bSpin p (eSol a (yBad S) p))) := by
  ext i
  rw [uSetMem]
  by_cases e : i < 175
  · rw [and_iff_right e,eOn a _ _ e,bSpinBit h hp (eEq a e).1,← Bool.toNat_eq_one]
    change i ∈ S ↔ bBit (eSol _ _ _) _ = 1
    rw [eBack a h hp e lc,bGroupBits lc,bRecover d sa e]
    split <;> simp_all only [zero_ne_one]
  exact iff_of_false (fun v => e (uOKD.mp (sa v)).1) (fun v => e v.1)
private lemma eEnd (a : Bool) (h : bRotData) {p k z : Nat} (hp : p < 35)
    (sub : uSet (eZ a (bSpin p z)) ⊆ uD)
    (sc : (uSet (eZ a (bSpin p z))).card = 80)
    (v : eFinal k z = true) : k = 7 ∧ eZ a (bSpin p z) ∈ bAns := by
  have sz := ePres a (bSpin p z) 0 (.inl rfl)
  simp only [Nat.zero_le,filter_true] at sz
  rw [sz,bSpinSize h hp] at sc
  simp only [eFinal,sc,bne_self_eq_false,Bool.false_or] at v
  have e := List.all_eq_true.mp v p (List.mem_range.mpr hp)
  have g : eGood k (eZ a (bSpin p z)) = true := by
    rw [Bool.and_eq_true] at e
    cases a
    · exact e.1
    exact e.2
  simpa [eGood,bNoDel sub] using g

private structure bChecked : Prop where
  data : YFacts
  dual : (List.range 175).all bOkD = true
  parent : (List.range 175).all bOkP = true
  rot : bRotData
  six : eSweep 6 6 0 [] = true
  seven : eSweep 7 7 0 [] = true

private lemma bClassify (h : bChecked) {S : Pt} (sa : S ⊆ uD) (sc : S.card = 80)
    (le : (yBad S).card ≤ 7) :
    (yBad S).card = 7 ∧ ∃ z ∈ bAns, S = uSet z := by
  obtain ⟨lc,shape,bound⟩ := bReady h.data h.parent sa sc le
  let E := yBad S
  let k := (bRoots E).card
  have options : k = 6 ∨ k = 7 := by
    rcases shape with a|a|a
    · exact Or.inr a.1
    · exact Or.inl a.1
    exact Or.inl a.1
  have tests : eSweep k k 0 [] = true := by
    rcases options with e|e
    · rw [e];exact h.six
    rw [e];exact h.seven
  obtain ⟨a,r⟩ := ePick E
  have size : (eRoots a E).card = k := eLen a E
  obtain ⟨p,hp,v⟩ := eNorm (eSub a E) (by omega) (by rw [size];exact tests)
  rw [eTerm,size,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at v
  have pass := v.resolve_left (fun z => not_lt.mpr
    (eRem (eSub a E) hp r (size.trans z.1)) z.2)
  have gl (g : Nat) (hg : g ∈ bList (eRoots a E) p) : g < 35 :=
    bSlideLe _ _ ((mem_sort (· ≤ ·)).mp hg)
  have types (t : Nat) (ht : t ∈ eTags a E p) : t ≤ 5 := by
    obtain ⟨g,hg,rfl⟩ := eTagMem hp ht
    have l := (lc g hg).1
    unfold eT
    split_ifs <;> omega
  have o := eOrig a h.dual h.rot sa lc hp
  have htail : (yTail S).card ≤ uCount 72 (eSol a E p >>> 105) := by
    rw [o]
    unfold yTail
    rw [ePres _ _ _ (.inr rfl)]
    exact bSpinTail h.rot hp _
  have score : bThreshold k ≤ uCount 72 (eSol a E p >>> 105)
      + ((eTags a E p).map bWt).sum := by
    rw [eTagSum a E hp _ (by intro t;unfold eT bWt;split_ifs <;> omega)]
    exact bound.trans (Nat.add_le_add_right htail _)
  have gate := eImp (k:=k) (by omega) ((bListed (eSub a E) hp).trans size) (eTagsLen a E hp)
    gl types (ePat hp shape) score pass
  have so : uSet (eZ a (bSpin p (eSol a E p))) = S := o.symm
  have e := eEnd a (z:=eSol a E p) h.rot hp (by rw [so];exact sa)
    ((congrArg Finset.card so).trans sc) gate
  have r : k ≤ (yBad S).card := card_image_le
  have u : k = 7 := e.1
  exact ⟨by omega,_,e.2,o⟩

private def bOddAt (z r : Nat) := uCount 175 (uM r &&& z) % 2 == 1
private def bValid (z : Nat) :=
  decide (z < 2^175) && (z &&& bRm == 0) && (uCount 175 z == 80) &&
    ((List.range 175).filter (bOddAt z)).length == 7
private def bFamily : Fam := bAns.toFinset.image uSet

private lemma bBadCard (z : Nat) :
    (yBad (uSet z)).card = ((List.range 175).filter (bOddAt z)).length := by
  have v : yBad (uSet z) = ((List.range 175).filter (bOddAt z)).toFinset := by
    rw [List.toFinset_filter,List.toFinset_range]
    refine filter_congr fun r _ => ?_
    rw [Nat.odd_iff,uRow,← uAnd,uSet,uCountCard,bOddAt,beq_iff_eq]
  rw [v,List.toFinset_card_of_nodup (List.nodup_range.filter _)]
private lemma bFromValid {z : Nat} (hz : bValid z = true) :
    z < 2^175 ∧ uSet z ⊆ uD ∧ (uSet z).card = 80 ∧ (yBad (uSet z)).card = 7 := by
  simp only [bValid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hz
  refine ⟨hz.1.1.1,?_,(uCountCard 175 z).trans hz.1.2,(bBadCard z).trans hz.2⟩
  have h : uSet bRm = ({105,109,115,129} : Pt) := by decide +kernel
  intro i hi
  refine mem_sdiff.mpr ⟨(mem_filter.mp hi).1,?_⟩
  intro a
  have u : i ∈ uSet z ∩ uSet bRm := mem_inter.mpr ⟨hi,h.symm ▸ a⟩
  rw [← uAnd,hz.1.1.2] at u
  simp [uSet] at u
private lemma bSizeFamily (v : bAns.all bValid = true) : bFamily.card = 13 := by
  have f : Set.InjOn uSet (↑bAns.toFinset : Set Nat) := by
    intro i hi j hj e
    have g {n : Nat} (h : n ∈ bAns.toFinset) : n < 2^175 :=
      (bFromValid (List.all_eq_true.mp v n (List.mem_toFinset.mp h))).1
    apply Nat.eq_of_testBit_eq
    intro x
    by_cases hx : x < 175
    · have h := Finset.ext_iff.mp e x
      simp only [uSetMem,hx,true_and] at h
      cases a : i.testBit x <;> cases b : j.testBit x <;> simp [a,b] at h ⊢
    have u := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (not_lt.mp hx)
    rw [Nat.testBit_lt_two_pow ((g hi).trans_le u),Nat.testBit_lt_two_pow ((g hj).trans_le u)]
  rw [bFamily,card_image_iff.mpr f]
  decide +kernel
private lemma bCases (v : bAns.all bValid = true) (h : bChecked) :
    ((uD.powersetCard 80).filter fun S => (yBad S).card = 7) = bFamily := by
  ext S
  rw [mem_filter,mem_powersetCard,bFamily,mem_image]
  constructor
  · rintro ⟨⟨sub,n⟩,e⟩
    obtain ⟨z,hz,rfl⟩ := (bClassify h sub n e.le).2
    exact ⟨z,List.mem_toFinset.mpr hz,rfl⟩
  rintro ⟨z,hz,rfl⟩
  obtain ⟨_,a,b,c⟩ := bFromValid (List.all_eq_true.mp v z (List.mem_toFinset.mp hz))
  exact ⟨⟨a,b⟩,c⟩

set_option maxHeartbeats 10000000 in
private theorem yT0 : (List.range 175).all uLayout = true := by
  apply fWindows
  unfold fWindow
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 10000000 in
private theorem yT1 : (List.range 175).all uBasics = true := by
  apply fWindows
  unfold fWindow
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 10000000 in
private theorem yT2 : (List.range 175).all yInc = true := by
  apply fWindows
  unfold fWindow
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 10000000 in
private theorem yT3 : (List.range 175).all yStructure = true := by
  apply fWindows
  unfold fWindow
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 8000000 in
private theorem bDualOK : (List.range 175).all bOkD = true := by
  apply fWindows
  unfold fWindow
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 8000000 in
private theorem bParentOK : (List.range 175).all bOkP = true := by
  apply fWindows
  unfold fWindow
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 8000000 in
private theorem bMaskOK : (List.range 35).all bMaskCheck = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem bSpinOK : (List.range 35).all bSpinCheck = true := by decide +kernel
private theorem bRT : bRotData := ⟨bMaskOK,bSpinOK⟩

set_option maxHeartbeats 9000000 in
private theorem bListOK : bAns.all bValid = true := by
  simp only [bAns,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

-- Every cut in a schedule splits an interval. A zero cuts the next
-- level instead. The terminal interval always ends at the true bound.
private def fHi (k n : Nat) := 35*(k-(n+1))/k+1
private def fPart (k : Nat) (xs : List Nat) : Nat → List Nat → Prop
 | lo,[] => eBool k 2 xs lo (fHi k 2) = true
 | lo,0 :: ms => eBool k 1 (xs++[lo]) (lo+1) 13 = true ∧
     eBool k 1 (xs++[lo]) 13 (fHi k 1) = true ∧ fPart k xs (lo+1) ms
 | lo,(m+1) :: ms => eBool k 2 xs lo (m+1) = true ∧ fPart k xs (m+1) ms
private lemma fPartOk {k lo : Nat} {xs : List Nat} (ms : List Nat)
    (h : fPart k xs lo ms) : eSeg k 2 xs lo (fHi k 2) := by
  induction ms generalizing lo with
  | nil => exact eChunk h
  | cons m ms ih =>
    cases m with
    | zero =>
      rw [fPart] at h
      exact eJoin (eOne (eLift (eJoin (eChunk h.1) (eChunk h.2.1)))) (ih h.2.2)
    | succ i =>
      rw [fPart] at h
      exact eJoin (eChunk h.1) (ih h.2)

private def fSheets (k : Nat) (xs : List Nat) : Nat → List (List Nat) → Prop
 | lo,[] => fHi k 3 ≤ lo
 | lo,ms::s => fPart k (xs++[lo]) (lo+1) ms ∧ fSheets k xs (lo+1) s

private lemma fSheetsOk {k lo : Nat} {xs : List Nat} (s : List (List Nat))
    (h : fSheets k xs lo s) : eSweep k 4 lo xs = true := by
  apply eLift
  change eSeg k 3 xs lo (fHi k 3)
  induction s generalizing lo with
  | nil =>
    rw [fSheets] at h
    intro i hi hl
    omega
  | cons m s ih =>
    rw [fSheets] at h
    exact eJoin (eOne (eLift (fPartOk _ h.1))) (ih h.2)

private def fP6 : List (List Nat) := [[6,10],[7,12],[9,17],[10],[12],[14],[17],[],[],[]]
private def fP7 : List (List Nat) := [[0,0,0,0,0,10,11,12,13,14,16,19],[0,0,0,0,10,11,12,13,14,16,19],[0,0,0,10,11,12,13,14,16,19],[0,0,10,11,12,13,14,16,19],[0,10,11,12,13,14,16,19],[10,11,12,13,14,16,19],[11,12,13,14,16,19],[12,13,14,16,19],[13,14,16,19],[14,16,19],[16,19],[17],[19]]
private def fQ6 (i : Nat) := fSheets 6 [0,i] (i+1) (fP6.drop (i-1))
private def fQ7 (i j : Nat) := fSheets 7 [0,i,j] (j+1) (fP7.drop (j-2))
private lemma fU6 {i : Nat} (h : fQ6 i) : eSweep 6 4 (i+1) [0,i] = true :=
  fSheetsOk (fP6.drop (i-1)) h
private lemma fU7 {i j : Nat} (h : fQ7 i j) : eSweep 7 4 (j+1) [0,i,j] = true :=
  fSheetsOk (fP7.drop (j-2)) h

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK1x0 : fQ6 1 := by
  simp only [fQ6,fP6,Nat.reduceSub,Nat.reduceAdd,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK2x0 : fQ6 2 := by
  simp only [fQ6,fP6,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK3x0 : fQ6 3 := by
  simp only [fQ6,fP6,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK4x0 : fQ6 4 := by
  simp only [fQ6,fP6,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK5x0 : fQ6 5 := by
  simp only [fQ6,fP6,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel
private theorem bAll6 : eSweep 6 6 0 [] = true :=
  eLift (eOne (xs := []) (i := 0) (eLift (eJoin (eOne (xs := [0]) (i := 1) (fU6 fK1x0)) (eJoin (eOne (xs := [0]) (i := 2) (fU6 fK2x0)) (eJoin (eOne (xs := [0]) (i := 3) (fU6 fK3x0)) (eJoin (eOne (xs := [0]) (i := 4) (fU6 fK4x0)) (eOne (xs := [0]) (i := 5) (fU6 fK5x0))))))))

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK1x2 : fQ7 1 2 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK1x3 : fQ7 1 3 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK1x4 : fQ7 1 4 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK1x5 : fQ7 1 5 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK1x6 : fQ7 1 6 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK1x7 : fQ7 1 7 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK1x8 : fQ7 1 8 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK1x9 : fQ7 1 9 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK1x10 : fQ7 1 10 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel
private theorem fH1 : eSweep 7 5 2 [0,1] = true :=
  eLift (eJoin (eOne (xs := [0,1]) (i := 2) (fU7 fK1x2)) (eJoin (eOne (xs := [0,1]) (i := 3) (fU7 fK1x3)) (eJoin (eOne (xs := [0,1]) (i := 4) (fU7 fK1x4)) (eJoin (eOne (xs := [0,1]) (i := 5) (fU7 fK1x5)) (eJoin (eOne (xs := [0,1]) (i := 6) (fU7 fK1x6)) (eJoin (eOne (xs := [0,1]) (i := 7) (fU7 fK1x7)) (eJoin (eOne (xs := [0,1]) (i := 8) (fU7 fK1x8)) (eJoin (eOne (xs := [0,1]) (i := 9) (fU7 fK1x9)) (eOne (xs := [0,1]) (i := 10) (fU7 fK1x10))))))))))

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK2x3 : fQ7 2 3 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK2x4 : fQ7 2 4 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK2x5 : fQ7 2 5 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK2x6 : fQ7 2 6 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK2x7 : fQ7 2 7 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK2x8 : fQ7 2 8 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK2x9 : fQ7 2 9 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK2x10 : fQ7 2 10 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel
private theorem fH2 : eSweep 7 5 3 [0,2] = true :=
  eLift (eJoin (eOne (xs := [0,2]) (i := 3) (fU7 fK2x3)) (eJoin (eOne (xs := [0,2]) (i := 4) (fU7 fK2x4)) (eJoin (eOne (xs := [0,2]) (i := 5) (fU7 fK2x5)) (eJoin (eOne (xs := [0,2]) (i := 6) (fU7 fK2x6)) (eJoin (eOne (xs := [0,2]) (i := 7) (fU7 fK2x7)) (eJoin (eOne (xs := [0,2]) (i := 8) (fU7 fK2x8)) (eJoin (eOne (xs := [0,2]) (i := 9) (fU7 fK2x9)) (eOne (xs := [0,2]) (i := 10) (fU7 fK2x10)))))))))

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK3x4 : fQ7 3 4 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK3x5 : fQ7 3 5 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK3x6 : fQ7 3 6 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK3x7 : fQ7 3 7 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK3x8 : fQ7 3 8 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK3x9 : fQ7 3 9 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK3x10 : fQ7 3 10 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel
private theorem fH3 : eSweep 7 5 4 [0,3] = true :=
  eLift (eJoin (eOne (xs := [0,3]) (i := 4) (fU7 fK3x4)) (eJoin (eOne (xs := [0,3]) (i := 5) (fU7 fK3x5)) (eJoin (eOne (xs := [0,3]) (i := 6) (fU7 fK3x6)) (eJoin (eOne (xs := [0,3]) (i := 7) (fU7 fK3x7)) (eJoin (eOne (xs := [0,3]) (i := 8) (fU7 fK3x8)) (eJoin (eOne (xs := [0,3]) (i := 9) (fU7 fK3x9)) (eOne (xs := [0,3]) (i := 10) (fU7 fK3x10))))))))

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK4x5 : fQ7 4 5 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK4x6 : fQ7 4 6 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK4x7 : fQ7 4 7 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK4x8 : fQ7 4 8 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK4x9 : fQ7 4 9 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK4x10 : fQ7 4 10 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel
private theorem fH4 : eSweep 7 5 5 [0,4] = true :=
  eLift (eJoin (eOne (xs := [0,4]) (i := 5) (fU7 fK4x5)) (eJoin (eOne (xs := [0,4]) (i := 6) (fU7 fK4x6)) (eJoin (eOne (xs := [0,4]) (i := 7) (fU7 fK4x7)) (eJoin (eOne (xs := [0,4]) (i := 8) (fU7 fK4x8)) (eJoin (eOne (xs := [0,4]) (i := 9) (fU7 fK4x9)) (eOne (xs := [0,4]) (i := 10) (fU7 fK4x10)))))))

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK5x6 : fQ7 5 6 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK5x7 : fQ7 5 7 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK5x8 : fQ7 5 8 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK5x9 : fQ7 5 9 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 78000000 in
set_option maxRecDepth 4096 in
private theorem fK5x10 : fQ7 5 10 := by
  simp only [fQ7,fP7,Nat.reduceSub,Nat.reduceAdd,List.drop_succ_cons,List.drop_zero,fSheets,fPart]
  repeat' apply And.intro
  all_goals decide +kernel
private theorem fH5 : eSweep 7 5 6 [0,5] = true :=
  eLift (eJoin (eOne (xs := [0,5]) (i := 6) (fU7 fK5x6)) (eJoin (eOne (xs := [0,5]) (i := 7) (fU7 fK5x7)) (eJoin (eOne (xs := [0,5]) (i := 8) (fU7 fK5x8)) (eJoin (eOne (xs := [0,5]) (i := 9) (fU7 fK5x9)) (eOne (xs := [0,5]) (i := 10) (fU7 fK5x10))))))
private theorem bAll7 : eSweep 7 7 0 [] = true :=
  eLift (eOne (xs := []) (i := 0) (eLift (eJoin (eOne (xs := [0]) (i := 1) fH1) (eJoin (eOne (xs := [0]) (i := 2) fH2) (eJoin (eOne (xs := [0]) (i := 3) fH3) (eJoin (eOne (xs := [0]) (i := 4) fH4) (eOne (xs := [0]) (i := 5) fH5)))))))

theorem Conjectures.TriangleLogSaving.Jy01 : (open scoped Classical in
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
(∀ S ∈ C, 7 ≤ (bad S).card) ∧ (C.filter fun S => (bad S).card = 7).card = 13) := by
  have h : bChecked :=
    ⟨⟨⟨yT0,yT1⟩,yT2,yT3⟩,bDualOK,bParentOK,bRT,bAll6,bAll7⟩
  intro seeds D row H bad C
  have eq : H = yAll.image uRow :=
    image_congr fun r hr => uSeedsEq h.data.toCheck1 r (mem_range.mp hr)
  have bc (S : Pt) : (bad S).card = (yBad S).card := by
    have q : bad S = (yBad S).image uRow := by
      unfold bad
      rw [eq,filter_image]
      rfl
    rw [q]
    apply card_image_iff.mpr
    intro x hx y hy e
    exact yInj h.data (mem_filter.mp hx).1 (mem_filter.mp hy).1 e
  constructor
  · intro S hs
    obtain ⟨sa,sc⟩ := mem_powersetCard.mp hs
    rw [bc]
    by_contra l
    exact l (bClassify h sa sc (le_of_not_ge l)).1.ge
  have ef : (C.filter fun S => (bad S).card = 7) = bFamily := by
    rw [← bCases bListOK h]
    exact filter_congr fun S _ => by rw [bc]
  rw [ef,bSizeFamily bListOK]
