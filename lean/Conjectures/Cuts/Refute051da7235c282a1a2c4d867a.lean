import Conjectures.TriangleLogSaving.Jz08
import Conjectures.TriangleLogSaving.Jy01
import Conjectures.TriangleLogSaving.Jz01

open Finset
section
private def uRows : List ℕ := [187077920311414651300675864837756664961116250570819,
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
private def uOK (x : ℕ) := decide (x < 175) && x != 105 && x != 109 && x != 115 && x != 129
private def uM (r : ℕ) := uRows[r]?.getD 0
private def uSet (z : ℕ) := (range 179).filter fun x => z.testBit x = true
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

private def uNon (m : ℕ) : Bool := m % 2^179 != 0
private def uDiff (m n : ℕ) := m ^^^ (m &&& n)
private def uLayout (x : ℕ) : Bool :=
  (List.range 175).all (fun r => (uM r).testBit x == (uOK x && uTest x r))
open scoped Classical
private structure Check1 : Prop where
  site : (List.range 179).all uLayout = true
private abbrev Pt := Finset ℕ
private abbrev Fam := Finset Pt

variable {x y z a b c i j k r : ℕ} {A B C U V S : Pt} {F : Fam}

private lemma uDim : uD.card = 171 := by decide +kernel
private lemma uOKD : x ∈ uD ↔ x < 179 ∧ uOK x = true := by
  simp only [uD,mem_sdiff,mem_range,mem_insert,mem_singleton,uOK,Bool.and_eq_true,
    decide_eq_true_eq,bne_iff_ne]
  omega
private lemma uSetMem : x ∈ uSet z ↔ x < 179 ∧ z.testBit x = true := by simp [uSet]
private lemma uHas : uNon z = true ↔ (uSet z).Nonempty := by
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
private lemma uSingle (h : x < 179) : uSet (2^x) = {x} := by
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

private lemma uRaw (h : Check1) (r x : ℕ) (ri : r < 175) (xi : x < 179) :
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

private def zBit (b : ℕ) := b &&& (b-1)
variable {d e m n p q r s t l o : ℕ} {D W E : Pt}

private lemma zTrunc (n : ℕ) : uSet (n % 2^179) = uSet n := by
  ext i
  simp only [uSetMem,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,and_self_left]
private lemma zPos (l : n < 2^179) : n ≠ 0 ↔ 1 ≤ (uSet n).card := by
  have h := (uHas (z:=n))
  rw [uNon,Nat.mod_eq_of_lt l,bne_iff_ne,← card_pos] at h
  exact h

private lemma zNotLost (lo : i < j) (bit : n.testBit i = true) :
    (n-1).testBit j = n.testBit j := by
  have e : n % 2^j ≠ 0 := by
    intro eq
    have q := Nat.testBit_mod_two_pow n j i
    simp [eq,bit,lo] at q
  have a := Nat.div_add_mod n (2^j)
  have b : (n-1) / 2^j = n / 2^j := by
    apply le_antisymm (Nat.div_le_div_right (Nat.sub_le _ _))
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,b]

private lemma zDec (l : n < 2^179) : (uSet (zBit n)).card = (uSet n).card - 1 := by
  have sub : uSet (zBit n) ⊆ uSet n := by rw [zBit,uAnd];exact inter_subset_left
  by_cases zero : n = 0
  · simp [zero,zBit,uSet]
  have lt : zBit n < n := lt_of_le_of_lt Nat.and_le_right (by omega)
  have neq : uSet (zBit n) ≠ uSet n := by
    intro f
    apply lt.ne
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases ii : i < 179
    · have k := Finset.ext_iff.mp f i
      simpa [uSetMem,ii] using k
    have t : n < 2^i := l.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp ii))
    rw [Nat.testBit_lt_two_pow t,Nat.testBit_lt_two_pow (lt.trans t)]
  have a := card_lt_card (show uSet (zBit n) ⊂ uSet n from
    ⟨sub,fun h => neq (Subset.antisymm sub h)⟩)
  have small : (uSet n \ uSet (zBit n)).card ≤ 1 := by
    have f : ∀ i ∈ uSet n \ uSet (zBit n), ∀ j ∈ uSet n \ uSet (zBit n), ¬ i < j := by
      intro i hi j hj ij
      obtain ⟨it,ib⟩ := uSetMem.mp (mem_sdiff.mp hi).1
      obtain ⟨jt,jb⟩ := uSetMem.mp (mem_sdiff.mp hj).1
      apply (mem_sdiff.mp hj).2
      exact uSetMem.mpr ⟨jt,by rw [zBit,Nat.testBit_and,zNotLost ij ib,jb];rfl⟩
    exact card_le_one.mpr fun i hi j hj =>
      le_antisymm (not_lt.mp (f j hj i hi)) (not_lt.mp (f i hi j hj))
  rw [card_sdiff_of_subset sub] at small
  omega

private def gMask : ℕ := 47890485652058346216736525926717457416212556854329343
private def gOld := (range 175).image uRow
private noncomputable def cRaw : ℕ → Pt :=
  let seeds : ℕ → Finset (ℕ × ℕ) := fun i =>
    if i = 0 then {(0,0),(29,1),(34,2)} else
    if i = 1 then {(29,1),(21,3),(2,4)} else
    if i = 2 then {(34,2),(21,4),(12,3)} else
    if i = 3 then {(0,4),(15,4),(2,3)} else {(0,4),(8,3),(23,3)}
  let D := Finset.range 175 \ {105,109,115,129}
  let row := fun r : ℕ => D.filter fun x =>
    ∃ e ∈ seeds (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)
  row
private lemma cCorrect (h : Check1) (a : i < 175) : cRaw i = uRow i :=
  uSeedsEq h i a
private def dDiff (i j : ℕ) := i == j || uNon (uM i ^^^ uM j)
private def dRow (i : ℕ) := (List.range 175).all (dDiff i)
private lemma dOldSize (ok : (List.range 175).all dRow = true) : gOld.card = 175 := by
  have inj : Set.InjOn uRow ↑(range 175) := by
    intro i a j b e
    have x := List.all_eq_true.mp ok i (List.mem_range.mpr (mem_range.mp a))
    have h := List.all_eq_true.mp x j (List.mem_range.mpr (mem_range.mp b))
    simp only [dDiff,Bool.or_eq_true,beq_iff_eq,uHas] at h
    refine h.resolve_right ?_
    rintro ⟨k,d⟩
    have p := Finset.ext_iff.mp e k
    have y := uSetMem.mp d
    simp only [uRow,uSetMem,y.1,true_and] at p
    rw [Nat.testBit_xor,Bool.eq_iff_iff.mpr p] at y
    simp at y
  rw [gOld,card_image_of_injOn inj,card_range]
set_option maxHeartbeats 10000000 in
private theorem dRows : (List.range 175).all dRow = true := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem dSite : Check1 := ⟨by decide +kernel⟩
end
section
open scoped Classical
variable {x y z i j k a b v w l r s n m d e : ℕ} {V U A B S I : Pt} {K F : Fam}
private abbrev CT := ℕ × ℕ × ℕ × ℕ
private abbrev cSep (V : Pt) (t : CT) : Prop :=
  (t.1 ∈ V ↔ t.2.1 ∉ V) ∧ (t.2.2.1 ∈ V ↔ t.2.2.2 ∈ V)
private def cHit (v : ℕ) (t : CT) : Bool :=
  (v.testBit t.1 != v.testBit t.2.1) && (v.testBit t.2.2.1 == v.testBit t.2.2.2)
private def cMay (v : ℕ) (t : CT) := v.testBit t.1 || v.testBit t.2.1
private def cScore (V : Pt) (T : List CT) :=
  (T.filter fun t => decide (cSep V t)).length
private def cGood (t : CT) :=
  uOK t.1 && uOK t.2.1 && uOK t.2.2.1 && uOK t.2.2.2 && (t.1 != t.2.1) &&
    (t.1 != t.2.2.1) && (t.2.1 != t.2.2.1)

variable {T : List CT} {t : CT} {L : List ℕ}

private lemma cPoints (h : cGood t = true) :
    t.1 ∈ uD ∧ t.2.1 ∈ uD ∧ t.2.2.1 ∈ uD ∧ t.2.2.2 ∈ uD ∧
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 := by
  simp only [cGood,Bool.and_eq_true,bne_iff_ne] at h
  have g {i : ℕ} (q : uOK i = true) : i ∈ uD := by
    refine uOKD.mpr ⟨?_,q⟩
    simp only [uOK,Bool.and_eq_true,decide_eq_true_eq] at q
    omega
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,x⟩,y⟩,z⟩ := h
  exact ⟨g a,g b,g c,g d,x,y,z⟩

private lemma cSepHit (h : cGood t = true) (v : ℕ) :
    cSep (uSet v) t ↔ cHit v t = true := by
  obtain ⟨a,b,c,d,_⟩ := cPoints h
  simp only [cSep,uSetMem,(uOKD.mp a).1,(uOKD.mp b).1,(uOKD.mp c).1,(uOKD.mp d).1,
    true_and,cHit,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
  cases v.testBit t.1 <;> cases v.testBit t.2.1 <;>
    cases v.testBit t.2.2.1 <;> cases v.testBit t.2.2.2 <;> simp
private lemma cEqScore (h : ∀ t ∈ T, cGood t = true) (v : ℕ) :
    cScore (uSet v) T = (T.filter (cHit v)).length := by
  unfold cScore
  congr 1
  apply List.filter_congr
  intro t ht
  simp [cSepHit (h t ht) v]

private lemma dMono (V : Pt) (v : ℕ) (T : List CT) (sub : V ⊆ uSet v) :
    cScore V T ≤ (T.filter (cMay v)).length := by
  induction T with
  | nil => simp [cScore]
  | cons t T ih =>
    unfold cScore at *
    have a : cSep V t → cMay v t = true := by
      intro e
      by_cases m : t.1 ∈ V
      · simp [cMay,(uSetMem.mp (sub m)).2]
      have g : t.2.1 ∈ V := by by_contra f;exact m (e.1.mpr f)
      simp [cMay,(uSetMem.mp (sub g)).2]
    by_cases e : cSep V t
    · rw [List.filter_cons,List.filter_cons]
      simp only [decide_eq_true e,a e,ite_true,List.length_cons]
      omega
    rw [List.filter_cons,List.filter_cons]
    cases l : cMay v t <;> simp only [decide_eq_false e,Bool.false_eq_true,ite_false,ite_true,List.length_cons] <;> omega

private def dReq (K : Fam) :=
  ∀ x ∈ uD, ∀ y ∈ uD, ∀ z ∈ uD, ∀ w ∈ uD, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (K.filter fun U => cSep U (x,y,z,w)).card
private def cL (b : ℕ) := (Ico 35 175).filter fun j => b.testBit j = false
private def cFamily (b : ℕ) := (range 35 ∪ cL b).image uRow

-- A redundant row vanishes on every difference with zero total and
-- zero sum on each retained row. This property is invariant by reversal.
private def dDead (F : Fam) (V : Pt) :=
  ∀ d : ℕ → ℝ, (∑ x ∈ uD, d x) = 0 → (∀ U ∈ F, (∑ x ∈ U, d x) = 0) →
    (∑ x ∈ V, d x) = 0
private lemma dComplement (u : U ⊆ uD) : dDead F (uD \ U) ↔ dDead F U := by
  unfold dDead
  constructor
  · intro h d s e
    have f := sum_sdiff u (f:=d)
    rw [s,h d s e,zero_add] at f
    exact f
  intro h d s e
  have f := sum_sdiff u (f:=d)
  rw [s,h d s e,add_zero] at f
  exact f

private def dMask (I : List ℕ) := I.foldr (fun j m => uM j ||| m) 0
private def dOK (b i : ℕ) := decide (i < 175) && (decide (i < 35) || !b.testBit i)
private def dClean (b : ℕ) : List ℕ → Bool
  | [] => true
  | i::I => dOK b i && !uNon (uM i &&& dMask I) && dClean b I

private lemma dRet (h : dOK b i = true) : uRow i ∈ cFamily b := by
  apply mem_image_of_mem
  simp only [dOK,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true'] at h
  simp only [cL,mem_union,mem_range,mem_filter,mem_Ico]
  by_cases p : i < 35
  · exact .inl p
  exact .inr ⟨⟨not_lt.mp p,h.1⟩,h.2.resolve_left p⟩

private lemma dCleanDead (h : dClean b L = true) : dDead (cFamily b) (uSet (dMask L)) := by
  intro d s f
  induction L with
  | nil => simp [dMask,uSet]
  | cons i L ih =>
    simp only [dClean,Bool.and_eq_true,Bool.not_eq_true',uBlank,uAnd] at h
    have dis : Disjoint (uSet (uM i)) (uSet (dMask L)) :=
      disjoint_iff_inter_eq_empty.mpr h.1.2
    change (∑ x ∈ uSet (uM i ||| dMask L), d x) = 0
    rw [uOr,sum_union dis,ih h.2,add_zero]
    exact f _ (dRet h.1.1)

private abbrev DZ := ℕ × ℕ × List ℕ
private def dEntry (b : ℕ) (z : DZ) :=
  let i := z.2.1
  let t := dMask z.2.2
  dClean b z.2.2 && (if i = 175 then z.1 == t else
    dOK b i && !uNon (uDiff t (uM i)) && (z.1 == uDiff (uM i) t))

private lemma dEntrySound {z : DZ} (h : dEntry b z = true) :
    dDead (cFamily b) (uSet z.1) := by
  obtain ⟨v,i,L⟩ := z
  simp only [dEntry,Bool.and_eq_true] at h
  obtain ⟨h,c⟩ := h
  have a := dCleanDead h
  by_cases e : i = 175
  · rw [ite_eq_left e,beq_iff_eq] at c
    rw [c]
    exact a
  simp only [e,ite_false,Bool.and_eq_true,Bool.not_eq_true',uBlank,
    uMinus,sdiff_eq_empty_iff_subset,beq_iff_eq] at c
  rw [c.2,uMinus]
  intro d s f
  have p := sum_sdiff c.1.2 (f:=d)
  rw [a d s f,add_zero] at p
  exact p.trans (f _ (dRet c.1.1))
private def dBank : List DZ := [
  (4,2,[37,72,107,142]),
  (16,4,[39,74,109,144]),
  (64,6,[41,76,111,146]),
  (256,8,[43,78,113,148]),
  (4194304,22,[57,92,127,162]),
  (8388608,23,[58,93,128,163]),
  (139586437124,31,[101,136,171]),
  (558345748496,33,[103,138,173]),
  (2199023255617,0,[70,105,140]),
  (8796093022468,2,[72,107,142]),
  (35184372089872,4,[74,109,144]),
  (140737488359488,6,[76,111,146]),
  (562949953437952,8,[78,113,148]),
  (288230376160231424,17,[87,122,157]),
  (9223372037127405568,22,[92,127,162]),
  (18446744074254811136,23,[93,128,163]),
  (2361183243633845862467,0,[105,140]),
  (9444732965739290427404,2,[37,107,142]),
  (9444732974535383449868,2,[107,142]),
  (18889465931478580854808,3,[38,108,143]),
  (18889465949070766899736,3,[108,143]),
  (37778931862957161709616,4,[39,109,144]),
  (37778931898141533799472,4,[109,144]),
  (151115727451828646838464,6,[41,111,146]),
  (151115727592566135197888,6,[111,146]),
  (302231454903657293676928,7,[42,112,147]),
  (302231455185132270395776,7,[112,147]),
  (604462909807314587353856,8,[43,113,148]),
  (604462910370264540791552,8,[113,148]),
  (309485010109575444885274624,17,[122,157]),
  (4951760157141521099602788352,21,[56,126,161]),
  (4951760161753207118164393984,21,[126,161]),
  (9903520314283042199205576704,22,[57,127,162]),
  (9903520323506414236328787968,22,[127,162]),
  (19807040628566084398411153408,23,[58,128,163]),
  (19807040647012828472657575936,23,[128,163]),
  (5070602400912917606130694225924,31,[136,171]),
  (20282409603651670424522776903696,33,[138,173]),
  (1393839110204029082997023575607896736530497,0,[70,105]),
  (1393839110204029082999384758849331559137347,0,[105]),
  (5575356440978375608816127074193685811822596,2,[37,72,107]),
  (5575356440978375608816127074202481904845060,2,[72,107]),
  (5575356440978375608825571807159425102249996,2,[37,107]),
  (5575356440978375608825571807168221195272460,2,[107]),
  (22300745198530623451020728093993567669714960,4,[39,74,109]),
  (22300745198530623451020728094028752041804816,4,[74,109]),
  (22300745198530623451058507025856524831424560,4,[39,109]),
  (22300745198530623451058507025891709203514416,4,[109]),
  (89205703055654009741058033187098972989161536,6,[41,76,111]),
  (89205703055654009741058033187239710477520960,6,[76,111]),
  (89205703055654009741209148914550801635999936,6,[41,111]),
  (89205703055654009741209148914691539124359360,6,[111]),
  (45673320048236216088048530722258766140580823040,23,[58,93,163]),
  (45673320048236216088048530740705510214827245568,23,[93,163]),
  (45673320048236216107855571350824850538983587840,23,[58,163]),
  (45673320048236216107855571369271594613230010368,23,[163]),
  (182687704671679941553178297251262156545596719104,17,[87,122]),
  (182687704671679941553487782261083501614321762304,17,[122]),
  (1461503031127480425051361646569092243608173543680,8,[43,78,148]),
  (1461503031127480425051361646569092806558126981376,8,[78,148]),
  (1461503031127480425051362251032002050922760897280,8,[43,148]),
  (1461503031127480425051362251032002613872714334976,8,[148]),
  (11692013098987516097144134199571334366135578525696,23,[58,93,128]),
  (11692013098987516097144134199589781110209824948224,23,[93,128]),
  (11692013098987516097163941240199900450533981290496,23,[58,128]),
  (11692013098987516097163941240218347194608227713024,23,[128]),
  (11737686419035752313232182730293593132276150960128,23,[58,93]),
  (11737686419035752313232182730312039876350397382656,23,[93]),
  (11737686419035752313251989770922159216674553724928,23,[58]),
  (11737686419035752313251989770940605960748800147456,23,[]),
  (46769479729393885274161695459592976528504518606864,33,[103,173]),
  (46769479729393885294444105063244646952468949762064,33,[173]),
  (187077918917575541096646781838371906113983714689089,0,[70,140]),
  (187077918917575541096646781840733089355418537295939,0,[140]),
  (187077920311414651300675864835395481719681427963969,0,[70]),
  (188579919764425117067969616333288494401703232258816,175,[8,15]),
  (748289551937269976328222948447447541688094093869056,17,[87,157]),
  (748289551937269976328223257932457363033162818912256,17,[157]),
  (748472239641941656269776126744698515614263530356736,17,[87]),
  (760049366270897782770050779604017645535586167030028,175,[2,23]),
  (1125471519380712264673867660914260710074032836544268,175,[2,9,16]),
  (1496623348553011179037976000448506612440499929219096,3,[38,143]),
  (1496623348553011179037976000448506612458092115264024,3,[143]),
  (1514161548055612048409506680448976985695160396414978,175,[23,30]),
  (1879583701165426530313323561759220050233607065929218,175,[9,16,30]),
  (2627895381017288560770122351592297089808444432811790,175,[2,9,16,30]),
  (2993155353340804120868898355090261597730845541531652,31,[101,136]),
  (2993155353340804120873968957491174515336836649320452,31,[136]),
  (2993246697106022358075952000859234293018042696728592,4,[39,74,144]),
  (2993246697106022358075952000859234293053227068818448,4,[74,144]),
  (2993246697106022358075952000897013224880999858438192,4,[39,144]),
  (2993246697106022358075952000897013224916184230528048,4,[144]),
  (2993246719406767556606575451879962387011610366443536,4,[39,74]),
  (2993246719406767556606575451879962387046794738533392,4,[74]),
  (2993246719406767556606575451917741318874567528153136,4,[39]),
  (2993246719406767556606575451917741318909751900242992,4,[]),
  (3753319962915094248462285817585781096428155447934980,175,[17,31]),
  (3776795335752485188354947920200735559134789511806980,175,[17,24,31]),
  (11972632830996319621251572126918132605223903489425408,21,[56,161]),
  (11972632830996319621251572126918137216909922051031040,21,[161]),
  (11972986788424089431654770896120083718505858745761856,6,[41,76,146]),
  (11972986788424089431654770896120083718646596234121280,6,[76,146]),
  (11972986788424089431654770896271199445957687392600256,6,[41,146]),
  (11972986788424089431654770896271199446098424880959680,6,[146]),
  (11972986877629792487308780637178116905604831734923328,6,[41,76]),
  (11972986877629792487308780637178116905745569223282752,6,[76]),
  (11972986877629792487308780637329232633056660381761728,6,[41]),
  (11972986877629792487308780637329232633197397870121152,6,[]),
  (12019766392955862984542541446378259167055513158971584,175,[6,13]),
  (17960764794765325737466992127166899328872055913320640,175,[6,20]),
  (18007544310091396234700752936215925862730171202171072,175,[6,13,20]),
  (23945265661992639242503134350315950927405607777468416,22,[57,92,162]),
  (23945265661992639242503134350315960150777644900679680,22,[92,162]),
  (23945265661992639242503144253836265210447806978850816,22,[57,162]),
  (23945265661992639242503144253836274433819844102062080,22,[162]),
  (23945973576848178864607616007176105799047998867505536,7,[42,147]),
  (23945973576848178864607616007176105799329473844224384,7,[147]),
  (24133051675570999627216311354129928838488536073118147,175,[0,7]),
  (24226610706223140621683832972227981906204766650819011,175,[0,7,14]),
  (25076479439983250451282325034365198302488139191550087,175,[1,22,29]),
  (36108607509842066127492169514597958888989992016683459,175,[0,7,21]),
  (36202166540494207121959691132696011956706222594384323,175,[0,7,14,21])]
private def cStep (n : ℕ) := zBit (n % 2^179)
private lemma cSub (n : ℕ) : uSet (cStep n) ⊆ uSet n := by
  rw [cStep,zBit,uAnd,zTrunc]
  exact inter_subset_left
private lemma cDec (n : ℕ) : (uSet (cStep n)).card = (uSet n).card - 1 := by
  rw [cStep,zDec (Nat.mod_lt _ (by positivity)),zTrunc]

private def cOdd : ℕ → ℕ → Bool
  | 0, _ => false
  | d+1, n => uNon n && (!uNon (cStep n) || cOdd d (cStep (cStep n)))

private lemma cOddOk (h : cOdd d n = true) : (uSet n).card % 2 = 1 := by
  induction d generalizing n with
  | zero => simp [cOdd] at h
  | succ d ih =>
    rw [cOdd,Bool.and_eq_true,uHas,← card_pos,Bool.or_eq_true,Bool.not_eq_true',uBlank] at h
    obtain ⟨a,b|b⟩ := h
    · have t := cDec n
      rw [b,card_empty] at t
      omega
    have z := ih b
    rw [cDec,cDec] at z
    omega

private structure DP where
  b : ℕ
  cap : ℕ
  fee : ℕ
  plain : List CT
  marked : List CT
private def DP.items (p : DP) := p.plain ++ p.marked
private noncomputable def dCost (p : DP) (V : Pt) :=
  cScore V p.items + if dDead (cFamily p.b) V then 0 else p.fee
private def dPass (p : DP) (V : Pt) :=
  dCost p V ≤ p.cap ∧ (dCost p V = p.cap → cScore V p.marked % 2 = 0)
private def dOKData (p : DP) :=
  (∀ t ∈ p.items, cGood t = true) ∧ p.fee ≤ p.cap ∧
    (p.fee = 0 ∨ ∀ z ∈ dBank, dEntry p.b z = true)
private def dTest (p : DP) (v m : ℕ) :=
  decide (m ≤ p.cap) && ((m != p.cap) || ((p.marked.filter (cHit v)).length % 2 == 0))
private def cRoom (v : ℕ) (p : DP) :=
  let l := (p.items.filter (cMay v)).length + p.fee
  decide (l ≤ p.cap) && (decide (l < p.cap) || p.marked.isEmpty)
private def cSaf (s : ℕ) (p : DP) (v : ℕ) :=
  let u := (p.items.filter (cHit v)).length
  dTest p v (u + p.fee) || cOdd 8 (v &&& s) ||
    (dTest p v u && dBank.any fun z => z.1 == v)
variable {P : DP}

private lemma dLimit (P : DP) (V : Pt) :
    dCost P V ≤ cScore V P.items + P.fee := by
  unfold dCost
  split <;> omega
private lemma cRoomOk (h : cRoom v P = true) (sub : V ⊆ uSet v) : dPass P V := by
  simp only [cRoom,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,
    List.isEmpty_iff] at h
  have le := (dLimit P V).trans (Nat.add_le_add_right (dMono V v P.items sub) _)
  refine ⟨le.trans h.1,?_⟩
  intro e
  have m : P.marked = [] := h.2.resolve_left (by omega)
  simp [m,cScore]

private lemma dTestOk (g : dOKData P) (h : dTest P v n = true)
    (le : dCost P (uSet v) ≤ n) : dPass P (uSet v) := by
  simp only [dTest,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,
    bne_iff_ne,beq_iff_eq] at h
  refine ⟨le.trans h.1,?_⟩
  intro x
  rw [cEqScore (T:=P.marked) (fun t a => g.1 t (List.mem_append.mpr (Or.inr a)))]
  exact h.2.resolve_left (by omega)

private lemma cSafeOk (h : cSaf s P v = true) (g : dOKData P)
    (ev : Even (uSet v ∩ uSet s).card) : dPass P (uSet v) := by
  simp only [cSaf,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at h
  rw [← cEqScore g.1] at h
  rcases h with (h|h)|⟨h,z,hz,eq⟩
  · exact dTestOk g h (dLimit _ _)
  · have a := cOddOk h
    rw [uAnd,Nat.even_iff.mp ev] at a
    contradiction
  apply dTestOk g h
  unfold dCost
  rcases g.2.2 with a|a
  · simp [a]
  have b := dEntrySound (a z hz)
  rw [eq] at b
  simp [b]

private lemma dEmpty (_g : dOKData P) : dPass P ∅ := by
  have e (T : List CT) : cScore ∅ T = 0 := by simp [cScore,cSep]
  have z : dDead (cFamily P.b) ∅ := by intro d a f;simp
  simp [dPass,dCost,e,z]
-- All subsets of a short residual row.  At each step the difference
-- between the old and new masks has cardinality at most one.
private def cFree (s : ℕ) (P : DP) : ℕ → ℕ → ℕ → Bool
  | 0, n, a => !uNon n && cSaf s P a
  | d+1, n, a => if uNon n then
      let m := cStep n
      cFree s P d m a && cFree s P d m (a ||| uDiff n m)
    else cSaf s P a

private lemma cFreeOk (h : cFree s P d n a = true) (g : dOKData P)
    (ev : Even (V ∩ uSet s).card) (lo : uSet a ⊆ V)
    (hi : V ⊆ uSet a ∪ uSet n) : dPass P V := by
  induction d generalizing n a with
  | zero =>
    simp only [cFree,Bool.and_eq_true,Bool.not_eq_true',uBlank] at h
    rw [h.1,union_empty] at hi
    have e := Subset.antisymm hi lo
    rw [e] at ev ⊢
    exact cSafeOk h.2 g ev
  | succ d ih =>
    rw [cFree] at h
    by_cases f : uNon n = true
    · simp only [f,ite_true,Bool.and_eq_true] at h
      by_cases sub : V ⊆ uSet a ∪ uSet (cStep n)
      · exact ih h.1 lo sub
      obtain ⟨x,hx,no⟩ := not_subset.mp sub
      simp only [mem_union,not_or] at no
      have r : x ∈ uSet n := (mem_union.mp (hi hx)).resolve_left no.1
      have b : (uSet n \ uSet (cStep n)).card ≤ 1 := by
        rw [card_sdiff_of_subset (cSub n),cDec]
        omega
      have xmem : x ∈ uSet n \ uSet (cStep n) := mem_sdiff.mpr ⟨r,no.2⟩
      apply ih h.2
      · rw [uOr,uMinus]
        apply union_subset lo
        intro y hy
        rw [card_le_one.mp b _ hy _ xmem]
        exact hx
      rw [uOr,uMinus]
      intro y hy
      have t := hi hy
      simp only [mem_union,mem_sdiff] at t ⊢
      tauto
    simp only [f] at h
    have e := uBlank.mp (Bool.eq_false_iff.mpr f)
    rw [e,union_empty] at hi
    rw [Subset.antisymm hi lo] at ev ⊢
    exact cSafeOk h g ev
-- The members of the list may be used in full, or omitted.
private def cAny (s : ℕ) (P : DP) (n : ℕ) : List ℕ → ℕ → Bool
  | [], a => cFree s P 6 n a
  | i::L, a => cAny s P n L a && cAny s P n L (a ||| uM i)

private lemma cAnyOk (h : cAny s P n L a = true) (g : dOKData P)
    (ev : Even (V ∩ uSet s).card) (lo : uSet a ⊆ V)
    (hi : ∀ x ∈ V, x ∈ uSet a ∨ x ∈ uSet n ∨ ∃ i ∈ L, uRow i ⊆ V ∧ x ∈ uRow i) :
    dPass P V := by
  induction L generalizing a with
  | nil =>
    apply cFreeOk (d:=6) (n:=n) (a:=a) h g ev lo
    simpa only [subset_iff,mem_union,List.not_mem_nil,false_and,exists_false,or_false] using hi
  | cons i L ih =>
    simp only [cAny,Bool.and_eq_true] at h
    by_cases sub : uRow i ⊆ V
    · apply ih h.2
      · rw [uOr]
        exact union_subset lo sub
      intro x hx
      rw [uOr,mem_union]
      rcases hi x hx with t|t|⟨j,q,r,t⟩
      · exact .inl (.inl t)
      · exact .inr (.inl t)
      rcases List.mem_cons.mp q with rfl|q
      · exact .inl (.inr t)
      exact .inr (.inr ⟨j,q,r,t⟩)
    apply ih h.1 lo
    intro x hx
    rcases hi x hx with t|t|⟨j,q,r,t⟩
    · exact .inl t
    · exact .inr (.inl t)
    rcases List.mem_cons.mp q with rfl|q
    · exact False.elim (sub r)
    exact .inr (.inr ⟨j,q,r,t⟩)

private def cSmall (s : ℕ) (P : DP) (v : ℕ) :=
  !uNon v || cRoom v P || cFree s P 6 v 0

private lemma cZero : uSet 0 = ∅ := by simp [uSet]
private lemma cSmallOk (h : cSmall s P v = true) (g : dOKData P)
    (ev : Even (V ∩ uSet s).card) (sub : V ⊆ uSet v) : dPass P V := by
  simp only [cSmall,Bool.or_eq_true,Bool.not_eq_true',uBlank] at h
  rcases h with (a|a)|a
  · have e : V = ∅ := Subset.antisymm (a ▸ sub) (empty_subset _)
    rw [e]
    exact dEmpty g
  · exact cRoomOk a sub
  apply cFreeOk a g ev
  · rw [cZero];exact empty_subset _
  exact sub.trans subset_union_right
private def cRest (i : ℕ) (L : List ℕ) :=
  uDiff (uM i) (L.foldr (fun j m => uM j ||| m) 0)
private def cKids (b i : ℕ) := (List.range 175).filter fun j =>
  decide (35 ≤ j) && (j % 35 == i) && !b.testBit j
private def cPart (s b : ℕ) (P : DP) (i : ℕ) :=
  let L := cKids b i
  cRoom (uM i) P || ((L.all fun j => cSmall s P (uM j)) &&
    cAny s P (cRest i L) L 0)
private def cClass (s b : ℕ) (P : DP) :=
  ((List.range 7).all fun r =>
    cAny s P 0 ((List.range 35).filter fun j => j % 7 == r) 0) &&
  ((List.range 35).all fun i =>
    (List.range 35).all fun j => i == j || cSmall s P (uM i &&& uM j)) &&
  ((List.range 35).all (cPart s b P))

private def cAllowed (b : ℕ) (V : Pt) :=
  (∃ r ∈ range 7, ∃ I ∈ (range 35).powerset, (∀ i ∈ I, i % 7 = r) ∧
    V = I.biUnion uRow) ∨
  (∃ i ∈ range 35, ∃ j ∈ range 35, i ≠ j ∧ V ⊆ uRow i ∩ uRow j) ∨
  (∃ i ∈ range 35, V ⊆ uRow i ∧ ∀ j ∈ cL b, j % 35 = i →
    Disjoint V (uRow j) ∨ V ⊆ uRow j ∨ uRow j ⊆ V)

private lemma cKid : j ∈ cKids b i ↔ j ∈ cL b ∧ j % 35 = i := by
  simp only [cKids,List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,Bool.not_eq_true',cL,mem_filter,mem_Ico]
  tauto
private lemma cOrMem (L : List ℕ) :
    x ∈ uSet (L.foldr (fun j m => uM j ||| m) 0) ↔ ∃ j ∈ L, x ∈ uRow j := by
  induction L with
  | nil => simp [cZero]
  | cons i L ih =>
    rw [List.foldr_cons,uOr,mem_union,ih]
    simp [uRow]
private lemma cPartOk (h : cPart s b P i = true) (g : dOKData P)
    (ev : Even (V ∩ uSet s).card) (sub : V ⊆ uRow i)
    (lam : ∀ j ∈ cL b, j % 35 = i →
      Disjoint V (uRow j) ∨ V ⊆ uRow j ∨ uRow j ⊆ V) :
    dPass P V := by
  simp only [cPart,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true] at h
  rcases h with a|⟨a,f⟩
  · exact cRoomOk a sub
  by_cases m : ∃ j ∈ cKids b i, V ⊆ uRow j
  · obtain ⟨j,hj,r⟩ := m
    exact cSmallOk (a j hj) g ev r
  apply cAnyOk f g ev (by rw [cZero];exact empty_subset _)
  intro x hx
  right
  rw [cRest,uMinus,mem_sdiff,cOrMem]
  by_cases l : ∃ j ∈ cKids b i, x ∈ uRow j
  · obtain ⟨j,hj,q⟩ := l
    obtain ⟨p,e⟩ := cKid.mp hj
    rcases lam j p e with z|z|z
    · exact False.elim (disjoint_left.mp z hx q)
    · exact False.elim (m ⟨j,hj,z⟩)
    exact .inr ⟨j,hj,z,q⟩
  exact .inl ⟨sub hx,l⟩

private lemma cClassOk (h : cClass s b P = true) (g : dOKData P)
    (ev : Even (V ∩ uSet s).card) (a : cAllowed b V) :
    dPass P V := by
  simp only [cClass,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,beq_iff_eq] at h
  rcases a with ⟨r,hr,I,hI,e,rfl⟩|⟨i,hi,j,hj,m,f⟩|⟨i,hi,j,l⟩
  · apply cAnyOk (h.1.1 r (mem_range.mp hr)) g ev (by rw [cZero];exact empty_subset _)
    intro x hx
    obtain ⟨i,hi,u⟩ := mem_biUnion.mp hx
    refine .inr (.inr ⟨i,?_,?_,u⟩)
    · exact List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp (mem_powerset.mp hI hi)),
        beq_iff_eq.mpr (e i hi)⟩
    exact fun y hy => mem_biUnion.mpr ⟨i,hi,hy⟩
  · apply cSmallOk ((h.1.2 i (mem_range.mp hi) j (mem_range.mp hj)).resolve_left m) g ev
    rw [uAnd]
    exact f
  exact cPartOk (h.2 i (mem_range.mp hi)) g ev j l
private lemma cFlip (ss : uSet s ⊆ uD) (size : (uSet s).card = 80)
    (g : ∀ t ∈ T, cGood t = true) (ev : Even (U ∩ uSet s).card) :
    Even ((uD \ U) ∩ uSet s).card ∧ cScore U T = cScore (uD \ U) T := by
  constructor
  · have e : (uD \ U) ∩ uSet s = uSet s \ (U ∩ uSet s) := by
      ext i
      simp only [mem_sdiff,mem_inter]
      have p : i ∈ uSet s → i ∈ uD := fun h => ss h
      tauto
    rw [e,card_sdiff_of_subset inter_subset_right,size,Nat.even_iff]
    rw [Nat.even_iff] at ev
    omega
  unfold cScore
  congr 1
  apply List.filter_congr
  intro t ht
  obtain ⟨x,y,z,w,_⟩ := cPoints (g t ht)
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  simp only [cSep,mem_sdiff,x,y,z,w,true_and]
  tauto

private lemma cUse (h : cClass s P.b P = true) (g : dOKData P)
    (ss : uSet s ⊆ uD) (size : (uSet s).card = 80)
    (sub : U ⊆ uD) (ev : Even (U ∩ uSet s).card)
    (a : ∃ V, (V = U ∨ V = uD \ U) ∧ cAllowed P.b V) :
    dPass P U := by
  obtain ⟨V,c|c,e⟩ := a
  · exact cClassOk h g ev (c ▸ e)
  obtain ⟨d,f⟩ := cFlip ss size g.1 ev
  have e2 := (cFlip (T:=P.marked) ss size
    (fun t u => g.1 t (List.mem_append.mpr (.inr u))) ev).2
  have ok := cClassOk h g d (c ▸ e)
  unfold dPass dCost at ok ⊢
  rw [dComplement sub,← f,← e2] at ok
  exact ok
private def cKeep (b i : ℕ) := decide (i < 35) || !b.testBit i
private def cWeak (b : ℕ) (t : CT) :=
  decide (((List.range 175).filter fun i => cKeep b i && cHit (uM i) t).length ≤ 1)
private lemma cKeepOK :
    i ∈ range 35 ∪ cL b ↔ i < 175 ∧ cKeep b i = true := by
  simp only [cKeep,cL,mem_union,mem_range,mem_filter,mem_Ico,Bool.or_eq_true,
    decide_eq_true_eq,Bool.not_eq_true']
  cases b.testBit i <;> simp <;> omega
private lemma cDeficit (h : cWeak b t = true) (g : cGood t = true) :
    ((cFamily b).filter fun U => cSep U t).card ≤ 1 := by
  let R := (List.range 175).filter fun i => cKeep b i && cHit (uM i) t
  have size : R.length ≤ 1 := of_decide_eq_true h
  refine le_trans (card_le_card (t := R.toFinset.image uRow) ?_)
    (card_image_le.trans ((List.toFinset_card_le R).trans size))
  intro U hu
  obtain ⟨m,q⟩ := mem_filter.mp hu
  obtain ⟨i,u,rfl⟩ := mem_image.mp m
  obtain ⟨l,k⟩ := cKeepOK.mp u
  apply mem_image_of_mem
  simp only [R,List.mem_toFinset,List.mem_filter,List.mem_range,Bool.and_eq_true]
  exact ⟨l,k,(cSepHit g _).mp q⟩

private lemma cRequired (h : cWeak b t = true) (g : cGood t = true) (k : dReq K) :
    ∃ U ∈ K \ cFamily b, cSep U t := by
  obtain ⟨x,y,z,w,m,n,p⟩ := cPoints g
  have r : 2 ≤ (K.filter fun U => cSep U t).card := k _ x _ y _ z _ w m n p
  by_contra u
  have le : (K.filter fun U => cSep U t) ⊆ (cFamily b).filter fun U => cSep U t := by
    intro U hu
    obtain ⟨s,f⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨?_,f⟩
    by_contra a
    exact u ⟨U,mem_sdiff.mpr ⟨s,a⟩,f⟩
  exact (by decide : ¬ (2:ℕ) ≤ 1) (r.trans ((card_le_card le).trans (cDeficit h g)))

private lemma cScoreCons (U : Pt) (t : CT) (T : List CT) :
    cScore U (t::T) = (if cSep U t then 1 else 0) + cScore U T := by
  unfold cScore
  rw [List.filter_cons]
  by_cases h : cSep U t
  · rw [decide_eq_true h,ite_eq_left rfl,ite_eq_left h,List.length_cons,Nat.add_comm]
  rw [decide_eq_false h,ite_eq_right (by decide),ite_eq_right h,zero_add]

private lemma cCount (h : ∀ t ∈ T, ∃ U ∈ F, cSep U t) :
    T.length ≤ ∑ U ∈ F, cScore U T := by
  induction T with
  | nil => simp
  | cons t T ih =>
    obtain ⟨U,m,z⟩ := h t (by simp)
    have p : 1 ≤ (F.filter fun V => cSep V t).card :=
      card_pos.mpr ⟨U,mem_filter.mpr ⟨m,z⟩⟩
    have w := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [cScoreCons,sum_add_distrib,List.length_cons]
    rw [card_filter] at p
    omega

-- The odd rows and the separation requirements for this support.
private def cOldBad (S : Pt) := gOld.filter fun U => Odd (U ∩ S).card
private def cOldFix (S : Pt) := gOld \ cOldBad S
private def cOk (s b : ℕ) :=
  decide (s < 2^179) && !uNon (uDiff s gMask) && (uCount 179 s == 80) &&
    (uCount 175 b == 7) && ((List.range 35).all fun i => !b.testBit i) &&
    ((List.range 175).all fun i =>
      (uCount 179 (uM i &&& s) % 2 == 1) == b.testBit i)

private def dVerify (p : ℕ × DP) :=
  let s := p.1
  let z := p.2
  cOk s z.b && z.items.all cGood && decide (z.fee ≤ z.cap) &&
    (z.fee == 0 || dBank.all (dEntry z.b)) &&
    z.items.all (cWeak z.b) && cClass s z.b z &&
    (decide (11*z.cap < z.items.length + 5*z.fee) ||
      (11*z.cap == z.items.length && (z.marked.length % 2 == 1)))
private def dP0 : ℕ × DP :=
  (37373519868779767957318002218601644600910383409135753,⟨2476041007970563225913655296,10,3,
    [(39,66,131,66),(39,66,131,66),(39,66,131,66),(39,66,131,66),(39,66,131,66),(39,66,131,66),(39,66,131,66),(4,9,150,9),(4,104,108,104),(58,74,119,58),(58,74,119,58),(2,72,121,72),(41,113,144,113),(41,113,144,113),(41,113,144,113),(41,113,144,113),(41,113,144,113),(41,113,144,113),(41,113,144,113),(37,45,155,45),(37,45,155,45),(6,76,140,76),(4,52,66,52),(74,87,165,87),(74,87,165,87),(74,87,165,87),(74,87,165,87),(74,87,165,87),(62,78,91,62),(62,78,91,62),(62,78,91,62),(62,78,91,62),(17,23,93,17),(17,23,93,17),(17,23,93,17),(17,23,93,17),(17,23,93,17),(8,43,113,132),(58,74,161,74),(58,74,161,74),(58,74,161,74),(58,74,161,74),(58,74,161,74),(2,72,154,163),(41,92,70,41),(41,92,70,41),(41,92,70,41),(41,92,70,41),(41,92,70,41),(41,92,70,41),(41,92,70,41),(58,102,165,102),(58,102,165,102),(69,78,169,69),(69,78,169,69),(69,78,169,69),(37,81,144,81),(37,81,144,81),(37,81,144,81),(37,81,144,81),(37,81,144,81),(0,6,76,0),(0,6,76,0),(0,6,76,0),(0,6,76,0),(0,6,76,0),(22,57,127,111),(7,8,43,7),(7,8,43,7),(7,8,43,7),(7,8,43,7),(7,8,43,7),(2,31,72,31),(2,31,72,31),(2,31,72,31),(2,31,72,31),(2,31,72,31),(3,4,39,3),(3,4,39,3),(3,4,39,3),(3,4,39,3),(3,4,39,3),(22,57,62,57),(6,49,76,49),(2,72,102,72),(8,43,48,43),(23,88,93,88),(1,6,76,1),(22,35,57,35),(23,93,101,93),(8,43,56,43),(23,93,120,93),(21,22,57,21),(21,22,57,21),(21,22,57,21),(21,22,57,21),(21,22,57,21)],
    []⟩)
private def dP1 : ℕ × DP :=
  (35344587272526901775543911082185167567481944160862306,⟨365375409332725730818571808564097484404471889920,2,0,
    [(38,46,127,46),(108,157,18,128),(7,77,126,77),(69,123,150,69),(5,11,81,5),(32,102,161,32),(47,98,173,98),(47,98,173,98),(42,93,145,93),(46,135,145,135),(28,34,104,28),(28,34,104,28),(38,130,156,130),(69,126,152,126),(30,31,66,30),(30,31,66,30),(1,7,77,1),(42,69,172,42),(3,32,73,32),(3,32,73,32),(11,81,89,81),(6,12,82,6),(6,12,82,6),(79,101,157,79),(79,101,157,79)],
    []⟩)
private def dP2 : ℕ × DP :=
  (29647108776370478801266806964643502401441345658421762,⟨21267668295434360245468048735923601408,2,0,
    [(122,172,69,157),(116,151,19,166),(80,171,97,80),(42,50,160,50),(50,58,168,58),(53,97,153,53),(91,132,165,132),(91,132,165,132),(15,85,134,85),(97,116,171,116),(2,31,72,31),(2,31,72,31),(61,70,92,61),(61,70,92,61),(37,140,171,140),(37,45,81,45),(26,27,62,26),(26,27,62,26),(1,7,77,1),(1,7,77,1),(42,93,160,93),(9,15,85,9),(0,34,35,34),(0,34,35,34)],
    []⟩)
private def dP3 : ℕ × DP :=
  (42839433113822171203742645990392843395167239660898306,⟨730751515563738915798344952320132798707715276800,4,0,
    [(21,27,97,21),(21,27,97,21),(21,27,97,21),(21,27,97,21),(110,159,130,104),(62,134,153,134),(62,134,153,134),(62,134,153,134),(62,134,153,134),(44,52,103,44),(44,52,103,44),(137,172,5,152),(137,172,5,152),(52,151,155,151),(17,87,95,87),(33,103,68,59),(33,103,68,59),(131,166,139,131),(131,166,139,131),(136,151,34,171),(136,151,34,171),(84,97,107,84),(84,97,107,84),(84,97,107,84),(124,153,19,139),(80,102,123,80),(80,102,123,80),(80,102,123,80),(80,102,123,80),(42,69,134,69),(42,69,134,69),(42,69,134,69),(42,69,134,69),(1,7,77,1),(1,7,77,1),(1,7,77,1),(1,7,77,1),(11,17,87,11),(11,17,87,11),(11,17,87,11),(31,32,67,31),(31,32,67,31),(31,32,67,31),(31,32,67,31),(97,107,153,107)],
    []⟩)
private def dP4 : ℕ × DP :=
  (44803781142019786399865156155947277675078165329348610,⟨696898287456620371641399813346278233866240,1,0,
    [(137,172,54,152),(79,92,137,79),(26,32,102,26),(11,12,47,11),(19,20,55,19),(1,7,77,1),(21,22,57,21),(102,158,161,158),(38,82,66,38),(42,93,160,93),(39,90,164,39),(59,67,174,59)],
    []⟩)
private def dP5 : ℕ × DP :=
  (44054591826859596904179252784514843385986885003313164,⟨20282409603690944064910052556800,1,0,
    [(36,44,80,44),(2,8,78,2),(0,34,35,34),(21,27,97,21),(26,32,102,26),(1,30,71,30),(44,133,151,133),(57,160,164,160),(62,134,145,134),(67,170,174,170),(54,70,144,54),(43,87,150,87)],
    []⟩)
private def dP6 : ℕ × DP :=
  (45870690388172684943334251107609349718518613179401496,⟨1267690815901206526869475688448,1,0,
    [(3,9,79,3),(4,5,40,4),(18,24,94,18),(79,101,173,101),(57,101,107,57),(44,88,95,88),(15,16,51,15),(10,11,46,10),(59,75,149,59),(86,142,145,142),(81,122,155,122),(59,103,116,103)],
    []⟩)
private def dP7 : ℕ × DP :=
  (7466603486611317928619530678471649462613501566615688,⟨1238091265696674520401707008,2,0,
    [(40,91,136,40),(1,30,71,30),(7,8,43,7),(78,100,152,100),(56,110,155,110),(44,52,133,52),(56,100,113,100),(15,21,91,15),(15,21,91,15),(37,81,144,81),(37,81,144,81),(1,71,153,162),(3,9,79,3),(3,9,79,3),(16,22,92,16),(2,31,72,31),(2,31,72,31),(47,91,78,47),(8,43,147,43),(57,140,156,140),(22,92,100,92),(36,128,154,128),(36,44,136,36)],
    []⟩)
private def dP8 : ℕ × DP :=
  (35672237587185650195505919785980556479739684333978640,⟨374144419156753682361079231540160716350610223398912,2,0,
    [(133,162,28,113),(123,173,35,158),(54,172,81,54),(117,152,20,167),(118,167,28,138),(81,103,140,103),(86,107,131,107),(86,107,131,107),(33,68,138,122),(17,18,53,17),(17,18,53,17),(10,11,46,10),(10,11,46,10),(37,88,147,37),(75,97,120,97),(90,103,142,90),(65,81,126,65),(15,16,51,15),(15,16,51,15),(65,168,139,65),(65,168,139,65),(32,33,68,32),(4,5,40,4),(75,88,162,75),(5,37,40,37)],
    []⟩)
private def dP9 : ℕ × DP :=
  (38893435900344661700296186410259609322176873792547392,⟨332309534559332323038837024179093504,6,0,
    [(89,102,110,102),(84,116,95,84),(84,116,95,84),(84,116,95,84),(110,145,13,160),(110,145,13,160),(110,145,13,160),(74,165,91,74),(74,165,91,74),(74,165,91,74),(47,136,154,136),(47,136,154,136),(47,136,154,136),(47,139,165,139),(47,139,165,139),(47,139,165,139),(36,125,170,125),(36,125,170,125),(36,125,170,125),(36,125,170,125),(36,125,170,125),(36,125,170,125),(58,102,108,58),(58,102,108,58),(42,50,157,42),(42,50,157,42),(42,50,157,42),(42,50,157,42),(42,50,157,42),(42,50,157,42),(31,32,67,31),(31,32,67,31),(31,32,67,31),(31,32,67,31),(18,19,54,18),(18,19,54,18),(18,19,54,18),(18,19,54,18),(89,102,145,102),(38,82,104,38),(38,82,104,38),(6,12,82,6),(6,12,82,6),(6,12,82,6),(6,12,82,6),(6,12,82,6),(6,12,82,6),(9,15,85,9),(9,15,85,9),(9,15,85,9),(9,15,85,9),(9,15,85,9),(9,15,85,9),(38,82,66,38),(38,82,66,38),(38,82,66,38),(38,82,66,38)],
    [(58,102,89,58),(45,89,130,45),(32,67,134,67),(89,110,163,110),(58,102,108,58),(18,19,54,18),(45,89,145,45),(32,45,67,45),(19,54,108,70)]⟩)
private def dP10 : ℕ × DP :=
  (22912320834843553963590659913996925381145388416059904,⟨311903156683369442418098176,1,0,
    [(9,15,85,9),(18,19,54,18),(14,20,90,14),(11,12,47,11),(4,33,74,33),(21,27,97,21),(16,22,92,16),(66,82,156,66),(50,139,157,139),(39,90,157,90),(89,121,145,121),(55,99,112,99)],
    []⟩)
private def dP11 : ℕ × DP :=
  (35636935418278908031175588015397974745461986727067648,⟨21867321024579923718048086753280,1,0,
    [(28,29,64,28),(30,31,66,30),(18,19,54,18),(15,16,51,15),(26,32,102,26),(67,76,124,76),(0,34,35,34),(89,130,148,130),(68,140,171,140),(57,101,107,57),(70,144,161,144),(86,127,145,127)],
    []⟩)
private def dP12 : ℕ × DP :=
  (35908115420880079263667293582882296982800850370691072,⟨10889035746540633231796344355216326393856,1,0,
    [(130,145,41,165),(19,25,95,19),(1,30,71,30),(21,27,97,21),(0,70,134,70),(18,24,94,18),(59,103,116,103),(32,33,68,32),(36,143,174,143),(62,145,169,145),(60,143,167,143),(52,103,142,52)],
    []⟩)
private def dAll := [dP0,dP1,dP2,dP3,dP4,dP5,dP6,dP7,dP8,dP9,dP10,dP11,dP12]
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 4096 in
private theorem dPr0 : dVerify dP0 = true := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 4096 in
private theorem dPr1 : dVerify dP1 = true := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 4096 in
private theorem dPr2 : dVerify dP2 = true := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 4096 in
private theorem dPr3 : dVerify dP3 = true := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 4096 in
private theorem dPr4 : dVerify dP4 = true := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 4096 in
private theorem dPr5 : dVerify dP5 = true := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 4096 in
private theorem dPr6 : dVerify dP6 = true := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 4096 in
private theorem dPr7 : dVerify dP7 = true := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 4096 in
private theorem dPr8 : dVerify dP8 = true := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 4096 in
private theorem dPr9 : dVerify dP9 = true := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 4096 in
private theorem dPr10 : dVerify dP10 = true := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 4096 in
private theorem dPr11 : dVerify dP11 = true := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 4096 in
private theorem dPr12 : dVerify dP12 = true := by decide +kernel
private lemma dTrue : ∀ p ∈ dAll, dVerify p = true := by
  apply List.all_eq_true.mp
  simp only [dAll,List.all_cons,dPr0,dPr1,dPr2,dPr3,dPr4,dPr5,dPr6,dPr7,dPr8,dPr9,dPr10,dPr11,dPr12,List.all_nil,Bool.and_self]
private def dRank (F K : Fam) :=
  5 ≤ ((K \ F).filter fun U => ¬ dDead F U).card

private lemma dScAppend (U : Pt) (T L : List CT) :
    cScore U (T ++ L) = cScore U T + cScore U L := by
  simp only [cScore,List.filter_append,List.length_append]

private lemma dFail (P : DP) (K : Fam) (c : (K \ cFamily P.b).card = 11)
    (k : dReq K) (r : dRank (cFamily P.b) K) (g : dOKData P)
    (a : ∀ t ∈ P.items, cWeak P.b t = true)
    (w : 11*P.cap < P.items.length + 5*P.fee ∨
      11*P.cap = P.items.length ∧ P.marked.length % 2 = 1)
    (high : ∀ U ∈ K \ cFamily P.b, dPass P U) : False := by
  let F := K \ cFamily P.b
  have lo (T : List CT) (incl : ∀ t ∈ T, t ∈ P.items) :
      T.length ≤ ∑ U ∈ F, cScore U T :=
    cCount fun t ht => cRequired (a t (incl t ht)) (g.1 t (incl t ht)) k
  have hi (U : Pt) (u : U ∈ F) : dCost P U ≤ P.cap := (high U u).1
  have b : (∑ _U ∈ F, P.cap) = 11*P.cap := by
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,show F.card = 11 from c]
  have top := (sum_le_sum hi).trans_eq b
  have need : P.items.length + 5*P.fee ≤ ∑ U ∈ F, dCost P U := by
    unfold dCost
    rw [sum_add_distrib]
    apply Nat.add_le_add (lo _ fun _ h => h)
    unfold dRank at r
    have p := Nat.mul_le_mul_right P.fee r
    have l : (∑ U ∈ F, if dDead (cFamily P.b) U then 0 else P.fee) =
        ((K \ cFamily P.b).filter fun U => ¬ dDead (cFamily P.b) U).card * P.fee := by
      calc
        _ = ∑ _ ∈ (F.filter fun U => ¬ dDead (cFamily P.b) U), P.fee := by
          rw [sum_filter]
          simp only [ite_not]
        _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
    rw [l]
    exact p
  rcases w with l|⟨eq,o⟩
  · exact not_lt.mpr (need.trans top) l
  have ev : (∑ U ∈ F, cScore U P.marked) % 2 = 0 := by
    rw [sum_nat_mod]
    have g0 : (∑ U ∈ F, cScore U P.marked % 2) = 0 := by
      apply sum_eq_zero
      intro U u
      apply (high U u).2
      by_contra f
      have v := sum_lt_sum hi ⟨U,u,lt_of_le_of_ne (hi U u) f⟩
      rw [b] at v
      omega
    rw [g0]
  have mn := lo P.marked (fun t a => List.mem_append.mpr (.inr a))
  have pn := lo P.plain (fun t a => List.mem_append.mpr (.inl a))
  have last : (∑ U ∈ F, cScore U P.items) ≤ 11*P.cap := by
    apply le_trans _ top
    apply sum_le_sum
    intro U _
    exact Nat.le_add_right _ _
  rw [DP.items,List.length_append] at eq
  simp only [DP.items,dScAppend,sum_add_distrib] at last
  omega
-- All parents occur among the retained rows. Every point belongs to
-- exactly three of them. Consequently vanishing readings force total zero.
private def dThree (x : ℕ) := !uOK x ||
  (((List.range 35).filter fun i => (uM i).testBit x).length == 3)
set_option maxHeartbeats 2000000 in
private theorem dInc : (List.range 175).all dThree = true := by decide +kernel

private lemma dThreeCard (x : ℕ) (a : x ∈ uD) :
    ((range 35).filter fun i => x ∈ uRow i).card = 3 := by
  have h := List.all_eq_true.mp dInc x (List.mem_range.mpr (mem_range.mp (mem_sdiff.mp a).1))
  obtain ⟨l,z⟩ := uOKD.mp a
  simp only [dThree,z,Bool.not_true,Bool.false_or,beq_iff_eq] at h
  have f : ((range 35).filter fun i => x ∈ uRow i) =
      ((List.range 35).filter fun i => (uM i).testBit x).toFinset := by
    rw [List.toFinset_filter,List.toFinset_range]
    exact filter_congr fun i _ => by simp only [uRow,uSetMem,l,true_and]
  rw [f,List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  exact h

private lemma dTotal (d : ℕ → ℝ) :
    (∑ i ∈ range 35, ∑ x ∈ uD ∩ uRow i, d x) = 3 * ∑ x ∈ uD, d x := by
  simp_rw [← sum_ite_mem]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun x a => ?_
  rw [← sum_filter,sum_const,dThreeCard x a]
  norm_num [nsmul_eq_mul]
open BalancedCuts

private def dGood (w : Signal) :=
  (∀ x ∈ uD, 0 ≤ w x) ∧ 3 ≤ (uD.filter fun x => 0 < w x).card
private def dRob (K : Fam) :=
  ∀ E ∈ K, ∀ w v : Signal, dGood w → dGood v →
    (∀ U ∈ K.erase E, read uD U w ^ 2 = read uD U v ^ 2) → ∀ i ∈ uD, w i = v i
private lemma dStrict (h : dRob K) : Strict uD K := by
  have p (w : Signal) (f : ∀ x ∈ uD, 0 < w x) : dGood w := by
    refine ⟨fun x hx => (f x hx).le,?_⟩
    rw [filter_true_of_mem f,uDim]
    decide
  exact fun E e w v pos => h E e w v (p w fun i a => (pos i a).1)
    (p v fun i a => (pos i a).2)

-- Exchange weights at x and y.  A row can detect the exchange only
-- when it separates x and y and keeps z and w on the same side.
private noncomputable def dMass (x y z w : ℕ) (a b : ℝ) : Signal :=
  unitAt x a + unitAt y b + (unitAt z 2 + unitAt w 2)
private lemma dPositive {w : ℕ} (hx : x ∈ uD) (hy : y ∈ uD) (hz : z ∈ uD)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    dGood (dMass x y z w a b) := by
  have pp (i : ℕ) (r : ℝ) (h : 0 < r) : 0 < unitAt i r i := by simpa [unitAt] using h
  have nn (j i : ℕ) (r : ℝ) (h : 0 < r) : 0 ≤ unitAt j r i := by
    unfold unitAt;split <;> linarith
  have ne (i : ℕ) : 0 ≤ unitAt z 2 i + unitAt w 2 i := by
    unfold unitAt
    split_ifs <;> norm_num
  constructor
  · exact fun i _ => add_nonneg (add_nonneg (nn _ _ _ ha) (nn _ _ _ hb)) (ne i)
  have t : ({x,y,z} : Pt).card = 3 := by simp [xy,xz,yz]
  rw [← t]
  apply card_le_card
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · refine mem_filter.mpr ⟨hx,add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (pp i a ha) (nn _ _ _ hb)) (ne _)⟩
  · refine mem_filter.mpr ⟨hy,add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (nn _ _ _ ha) (pp i b hb)) (ne _)⟩
  refine mem_filter.mpr ⟨hz,add_pos_of_nonneg_of_pos
    (add_nonneg (nn _ _ _ ha) (nn _ _ _ hb)) (add_pos_of_pos_of_nonneg (pp i 2 (by norm_num))
      (nn _ _ _ (by norm_num)))⟩

private lemma dRobReq (ne : K.Nonempty) (h : dRob K) : dReq K := by
  intro x hx y hy z hz w hw xy xz yz
  let R := K.filter fun U => cSep U (x,y,z,w)
  by_contra! low
  have l : R.card ≤ 1 := Nat.le_of_lt_succ low
  obtain ⟨E,e,m⟩ : ∃ E ∈ K, ∀ U ∈ K.erase E, ¬ cSep U (x,y,z,w) := by
    by_cases p : R.Nonempty
    · obtain ⟨E,q⟩ := p
      exact ⟨E,(mem_filter.mp q).1,fun U a f => (mem_erase.mp a).1
        (card_le_one.mp l U (mem_filter.mpr ⟨(mem_erase.mp a).2,f⟩) E q)⟩
    obtain ⟨E,q⟩ := ne
    exact ⟨E,q,fun U a f => p ⟨U,mem_filter.mpr ⟨(mem_erase.mp a).2,f⟩⟩⟩
  have g : ∀ U ∈ K.erase E, read uD U (dMass x y z w 3 1) ^ 2 =
      read uD U (dMass x y z w 1 3) ^ 2 := by
    intro U a
    have b := m U a
    simp only [dMass,read_add,pulse hx,pulse hy,pulse hz,pulse hw]
    by_cases f : x ∈ U <;> by_cases i : y ∈ U <;> by_cases j : z ∈ U <;>
      by_cases k : w ∈ U <;> norm_num [f,i,j,k,cSep] at b <;> norm_num [f,i,j,k]
  have o := h E e _ _ (dPositive hx hy hz xy xz yz (by norm_num) (by norm_num))
    (dPositive hx hy hz xy xz yz (by norm_num) (by norm_num)) g x hx
  simp only [dMass,Pi.add_apply,unitAt,xy,ite_true,ite_false,add_left_inj] at o
  norm_num at o
open BalancedCuts

private lemma dFixedZero (dom : cFamily b ⊆ uD.powerset)
    (d : Signal) (h : ∀ U ∈ cFamily b, read uD U d = 0) :
    (∑ x ∈ uD, d x) = 0 ∧ ∀ U ∈ cFamily b, (∑ x ∈ U, d x) = 0 := by
  have ef (i : ℕ) (hi : i ∈ range 35) :
      2 * (∑ x ∈ uD ∩ uRow i, d x) = ∑ x ∈ uD, d x :=
    (zero_iff d).mp (h _ (mem_image_of_mem _ (mem_union.mpr (.inl hi))))
  have p := sum_congr (s₁:=range 35) rfl ef
  rw [← mul_sum,dTotal,sum_const,card_range,nsmul_eq_mul] at p
  norm_num at p
  have z : (∑ x ∈ uD, d x) = 0 := by linarith
  refine ⟨z,?_⟩
  intro U u
  have a := (zero_iff d).mp (h _ u)
  rw [inter_eq_right.mpr (mem_powerset.mp (dom u)),z] at a
  linarith

private noncomputable def dNew (F K : Fam) := (K \ F).filter fun U => ¬ dDead F U

private lemma dIndependent (h : Strict uD K) (dom : K ⊆ uD.powerset)
    (f : cFamily b ⊆ K) (c : (cFamily b).card = 168)
    {E : Pt} (e : E ∈ K) {W : Fam} (m : Mass uD W) :
    3 ≤ ((dNew (cFamily b) K).erase E \ W).card := by
  by_contra! low
  let N := (dNew (cFamily b) K).erase E \ W
  have l : (cFamily b ∪ N).card < uD.card := by
    have t : N.card < 3 := low
    rw [uDim]
    exact lt_of_le_of_lt (card_union_le _ _) (by omega)
  obtain ⟨d,⟨x,hx,nz⟩,hd⟩ := null_read l
  obtain ⟨z,y⟩ := dFixedZero (f.trans dom) d
    (fun U u => hd U (mem_union.mpr (.inl u)))
  obtain ⟨a,pos,bal⟩ := m
  apply nz
  refine perturb pos bal (h E e) d ?_ x hx
  intro U hu
  obtain ⟨r,t⟩ := mem_sdiff.mp hu
  obtain ⟨g,v⟩ := mem_erase.mp r
  by_cases u : U ∈ cFamily b
  · exact hd U (mem_union.mpr (.inl u))
  by_cases d0 : dDead (cFamily b) U
  · rw [zero_iff,inter_eq_right.mpr (mem_powerset.mp (dom v)),d0 d z y,z,mul_zero]
  exact hd U (mem_union.mpr (.inr (mem_sdiff.mpr ⟨mem_erase.mpr
    ⟨g,mem_filter.mpr ⟨mem_sdiff.mpr ⟨v,u⟩,d0⟩⟩,t⟩)))

private lemma dRankOk (h : Strict uD K) (dom : K ⊆ uD.powerset)
    (f : cFamily b ⊆ K) (c : (cFamily b).card = 168) :
    dRank (cFamily b) K := by
  let N := dNew (cFamily b) K
  have sub : N ⊆ K := (filter_subset _ _).trans sdiff_subset
  have m0 : Mass uD ∅ := ⟨fun _ => 1,fun _ _ => by norm_num,by simp⟩
  have ne : K.Nonempty := (card_pos.mp (show 0 < (cFamily b).card by omega)).mono f
  obtain ⟨J,hJ⟩ := ne
  have a : 3 ≤ N.card := by
    have v := dIndependent h dom f c hJ m0
    rw [sdiff_empty] at v
    exact v.trans (card_le_card (erase_subset _ _))
  obtain ⟨E,e⟩ := card_pos.mp (show 0 < N.card by omega)
  have y := card_erase_of_mem e
  obtain ⟨V,v⟩ := card_pos.mp (show 0 < (N.erase E).card by omega)
  have z := mem_of_mem_erase v
  have d0 : ¬dDead (cFamily b) V := (mem_filter.mp z).2
  have vs := mem_powerset.mp (dom (sub z))
  have split : Split uD V := by
    rw [Split,inter_eq_right.mpr vs]
    constructor
    · by_contra u
      exact d0 (by intro d _ _;rw [not_nonempty_iff_eq_empty.mp u,sum_empty])
    by_contra u
    have eq := Subset.antisymm vs (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp u))
    exact d0 (by intro d l _;rw [eq,l])
  have m : Mass uD {V} := by
    apply threeMass (by simp)
    · simpa using split
    simp
  have t : 3 ≤ ((N.erase E) \ {V}).card := dIndependent h dom f c (sub e) m
  rw [sdiff_singleton_eq_erase,card_erase_of_mem v] at t
  change 5 ≤ N.card
  omega
private lemma cValid (md : uSet gMask = uD) (nd : gOld.card = 175)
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
private def cNums := (dAll.map Prod.fst).toFinset
private def cSups := cNums.image uSet
private def cBest := (uD.powersetCard 80).filter fun S => (cOldBad S).card = 7

private lemma cFind (h : ∀ p ∈ dAll, dVerify p = true) (m : n ∈ cNums) :
    ∃ P : DP, cOk n P.b = true ∧ dOKData P ∧
      (∀ t ∈ P.items, cWeak P.b t = true) ∧ cClass n P.b P = true ∧
      (11*P.cap < P.items.length + 5*P.fee ∨
        11*P.cap = P.items.length ∧ P.marked.length % 2 = 1) := by
  obtain ⟨⟨s,P⟩,a,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  have z := h _ a
  simp only [dVerify,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,beq_iff_eq,
    decide_eq_true_eq] at z
  obtain ⟨⟨⟨⟨⟨⟨u,g⟩,l⟩,b⟩,e⟩,f⟩,t⟩ := z
  exact ⟨P,u,⟨g,l,b⟩,e,f,t⟩
private lemma cFull (md : uSet gMask = uD) (nd : gOld.card = 175)
    (h : ∀ p ∈ dAll, dVerify p = true) (j : cBest.card = 13) :
    cSups = cBest := by
  have e {n : ℕ} (m : n ∈ cNums) :
      n < 2^179 ∧ uSet n ∈ cBest := by
    obtain ⟨_,g,_⟩ := cFind h m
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
private def cNo (K : Fam) :=
  ¬ ∃ W ∈ K.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ uD, 0 < m x) ∧
    ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ uD, m x
private lemma dFew (f : F ⊆ K) (nf : cNo K) : ∀ U ∈ K \ F, cNo (insert U F) := by
  rintro U hu ⟨W,w,g⟩
  have a : insert U F ⊆ K := insert_subset (mem_sdiff.mp hu).1 f
  exact nf ⟨W,mem_powerset.mpr ((mem_powerset.mp w).trans a),g⟩

private lemma cNum (h : Check1) (j : (open scoped Classical in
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
private lemma cCover (h : Check1) (jz : (open scoped Classical in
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
private lemma dFinish (md : uSet gMask = uD) (nd : gOld.card = 175)
    (tab : ∀ p ∈ dAll, dVerify p = true) (jy : cBest.card = 13)
    (jz : ∀ b, ∀ U ∈ uD.powerset, cNo (insert U (cFamily b)) →
      ∃ V, (V = U ∨ V = uD \ U) ∧ cAllowed b V)
    (hs : S ∈ uD.powersetCard 80) (hc : (cOldBad S).card = 7)
    (hk : K ⊆ uD.powerset) (sub : cOldFix S ⊆ K)
    (he : ∀ U ∈ K, Even (U ∩ S).card) (card : K.card = 179)
    (hf : cNo K) (rob : dRob K) : False := by
  have hS : S ∈ cSups := (cFull md nd tab jy).symm ▸
    (show S ∈ cBest from mem_filter.mpr ⟨hs,hc⟩)
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hS
  obtain ⟨P,q,g,w,a,v⟩ := cFind tab hn
  obtain ⟨_,_,_,eq⟩ := cValid md nd q
  have size : (cFamily P.b).card = 168 := by
    rw [← eq,cOldFix,card_sdiff_of_subset (show cOldBad (uSet n) ⊆ gOld from filter_subset _ _),
      nd,hc]
  rw [eq] at sub
  have c : (K \ cFamily P.b).card = 11 := by rw [card_sdiff_of_subset sub,card,size]
  apply dFail P K c (dRobReq (card_pos.mp (by omega)) rob)
    (dRankOk (dStrict rob) hk sub size) g w v
  intro U hu
  obtain ⟨s,z⟩ := mem_powersetCard.mp hs
  have u := (mem_sdiff.mp hu).1
  exact cUse a g s z (mem_powerset.mp (hk u)) (he U u)
    (jz P.b U (hk u) (dFew sub hf U hu))
end

theorem Conjectures.Cuts.Refute051da7235c282a1a2c4d867a : ¬ (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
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
let fixed := fun S : Finset ℕ => H \ bad S
let fits := fun (S : Finset ℕ) (K : Finset (Finset ℕ)) =>
  S ∈ D.powersetCard 80 ∧ (bad S).card = 7 ∧ K ⊆ D.powerset ∧
  fixed S ⊆ K ∧ (∀ U ∈ K, Even (U ∩ S).card)
∃ S K, fits S K ∧ K.card = 179 ∧ noFour D K ∧ robust D K) := by
  rintro ⟨S,K,h,r,p,q⟩
  have eq : gOld = (range 175).image cRaw :=
    image_congr fun i hi => (cCorrect dSite (mem_range.mp hi)).symm
  refine dFinish (S:=S) (K:=K) (by decide +kernel) (dOldSize dRows) dTrue
    (cNum dSite Conjectures.TriangleLogSaving.Jy01)
    (cCover dSite Conjectures.TriangleLogSaving.Jz01)
    h.1 ?_ h.2.2.1 ?_ h.2.2.2.2 r p q
  · unfold cOldBad
    rw [eq]
    exact h.2.1
  unfold cOldFix cOldBad
  rw [eq]
  exact h.2.2.2.1
