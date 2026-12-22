import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset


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

private def uI (x : ℕ) :=
  ((if x / 35 = 0 then 0 else if x / 35 = 1 then 29 else if x / 35 = 2 then 34 else 0) + x % 35) % 35
private def uJ (x : ℕ) :=
  ((if x / 35 = 0 then 29 else if x / 35 = 1 then 21 else if x / 35 = 2 then 21 else
    if x / 35 = 3 then 15 else 8) + x % 35) % 35
private def uK (x : ℕ) :=
  ((if x / 35 = 0 then 34 else if x / 35 = 1 then 2 else if x / 35 = 2 then 12 else
    if x / 35 = 3 then 2 else 23) + x % 35) % 35

private def uCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, r => uCount n r + (r.testBit n).toNat

private def uNon (m : ℕ) : Bool := m % 2^175 != 0
private def uDiff (m n : ℕ) := m ^^^ (m &&& n)
private def uMay (a b c : ℕ) : Bool := !uNon (uDiff (b &&& c) a)
private def uSeed (a b c : ℕ) := uDiff (b ||| c) a ||| (b &&& c)
private def uPart (a b c : ℕ) : Bool := uNon (uDiff a (b ||| c))
private def uCh (x i r : ℕ) (b c : ℕ) : Bool :=
  (r % 35 != i || !(uM r).testBit x) ||
    (!uNon (uDiff (uM r &&& b) (2^x)) && !uNon (uDiff (uM r &&& c) (2^x)))
private def uLayout (x : ℕ) : Bool :=
  let i := uI x
  let j := uJ x
  let k := uK x
  let a := uM i
  let b := uM j
  let c := uM k
  (List.range 175).all (fun r => (uM r).testBit x == (uOK x && uTest x r)) &&
  (!uOK x || ((List.range 35).all (fun r => (uM r).testBit x == (r == i || r == j || r == k)) &&
    uPart a b c && uPart b c a && uPart c a b &&
    (List.range 175).all fun r => decide (r < 35) ||
      (uCh x i r b c && uCh x j r c a && uCh x k r a b)))
private def uBasics (r : ℕ) : Bool :=
  decide (uCount 175 (uM r) ≤ 15) && !uNon (uDiff (uM r) (uM (r % 35)))

-- A seed forces a vertex if every possible monochromatic pattern
-- through the vertex hits the seed, with a witness outside its parents.
private def uBlocks (z a b c : ℕ) : Bool := !uMay a b c || uNon (z &&& uSeed a b c)
private def uForce (z x : ℕ) : Bool :=
  let a := uM (uI x)
  let b := uM (uJ x)
  let c := uM (uK x)
  uOK x && (z.testBit x || (uNon (uDiff z (a ||| b ||| c)) &&
    uNon (z &&& a) && uNon (z &&& b) && uNon (z &&& c) &&
    uBlocks z a b c && uBlocks z b c a && uBlocks z c a b))
private def uFat (z : ℕ) := decide (86 ≤ ((List.range 175).filter (uForce z)).length)
private def uBig (a b c : ℕ) := !uMay a b c || uFat (uSeed a b c)
private def uLocal (x : ℕ) :=
  let a := uM (uI x)
  let b := uM (uJ x)
  let c := uM (uK x)
  !uOK x || (uBig a b c && uBig b c a && uBig c a b)
private def uClose (i j : ℕ) :=
  i % 7 != j % 7 && (i+3) % 7 != j % 7 && (j+3) % 7 != i % 7
private def uNear (i j : ℕ) := !(decide (i < j) && uClose i j) || uFat (uM i ||| uM j)
private def uEither (i j k : ℕ) := uClose i k || uClose j k
private def uFar (i j : ℕ) :=
  !(decide (i < j) && i % 7 != j % 7 && !uClose i j) ||
  (List.range 175).any fun x =>
    uForce (uM i ||| uM j) x && uEither i j (uI x) && uEither i j (uJ x) && uEither i j (uK x)

open scoped Classical
private structure Check1 : Prop where
  site : (List.range 175).all uLayout = true
  count : (List.range 175).all uBasics = true
  far : (List.range 35).all (fun i => (List.range 35).all (uFar i)) = true
  big : (List.range 175).all uLocal = true
  near : (List.range 35).all (fun i => (List.range 35).all (uNear i)) = true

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

private lemma uPow : uMay a b c = true ↔ uSet b ∩ uSet c ⊆ uSet a := by
  rw [uMay,Bool.not_eq_true',uBlank,uMinus,uAnd,sdiff_eq_empty_iff_subset]
private def uPetal (A B C : Pt) := ((B ∪ C) \ A) ∪ (B ∩ C)
private lemma uPetalEq (a b c : ℕ) :
    uSet (uSeed a b c) = uPetal (uSet a) (uSet b) (uSet c) := by
  rw [uSeed,uOr,uMinus,uOr,uAnd,uPetal]

private lemma uSize (h : Check1) (r : ℕ) (hr : r < 175) :
    (uRow r).card ≤ 15 ∧ uRow r ⊆ uRow (r % 35) := by
  have e := List.all_eq_true.mp h.count r (List.mem_range.mpr hr)
  rw [uBasics,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',uBlank,uMinus,sdiff_eq_empty_iff_subset] at e
  exact ⟨(uCountCard _ _).trans_le e.1,e.2⟩

private lemma uRaw (h : Check1) (r x : ℕ) (ri : r < 175) (xi : x < 175) :
    (uM r).testBit x = (uOK x && uTest x r) := by
  have e := List.all_eq_true.mp h.site x (List.mem_range.mpr xi)
  simp only [uLayout,Bool.and_eq_true] at e
  exact beq_iff_eq.mp (List.all_eq_true.mp e.1 r (List.mem_range.mpr ri))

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

private def uOwn (A B C : Pt) := ∃ y ∈ A, y ∉ B ∧ y ∉ C

private lemma uPoint (part : uPart a b c = true) : uOwn (uSet a) (uSet b) (uSet c) := by
  rw [uPart,uHas,uMinus,uOr] at part
  obtain ⟨i,hi⟩ := part
  simpa only [uOwn,mem_sdiff,mem_union,not_or] using (show ∃ i, i ∈ uSet a \ (uSet b ∪ uSet c) from ⟨i,hi⟩)

private structure UStar (x : ℕ) (A B C : Pt) : Prop where
  a : x ∈ A
  b : x ∈ B
  c : x ∈ C
  ea : uOwn A B C
  eb : uOwn B C A
  ec : uOwn C A B

private lemma UStar.next (t : UStar x A B C) : UStar x B C A :=
  ⟨t.b,t.c,t.a,t.eb,t.ec,t.ea⟩
private lemma UStar.ne (t : UStar x A B C) : A ≠ B := by
  obtain ⟨y,ya,nb,_⟩ := t.ea
  rintro rfl; contradiction

private def uStem (x i j k : ℕ) :=
  ∀ r : ℕ, 35 ≤ r → r < 175 → r % 35 = i → x ∈ uRow r →
    uRow r ∩ uRow j ⊆ {x} ∧ uRow r ∩ uRow k ⊆ {x}

private structure USite (x i j k : ℕ) : Prop where
  d : x ∈ uD
  i35 : i < 35
  j35 : j < 35
  k35 : k < 35
  inc : ∀ r < 35, x ∈ uRow r ↔ r = i ∨ r = j ∨ r = k
  star : UStar x (uRow i) (uRow j) (uRow k)
  ci : uStem x i j k
  cj : uStem x j k i
  ck : uStem x k i j

private lemma USite.next (s : USite x i j k) : USite x j k i := by
  refine ⟨s.d,s.j35,s.k35,s.i35,?_,s.star.next,s.cj,s.ck,s.ci⟩
  intro r h
  rw [s.inc r h]
  tauto

private lemma uChildren (xi : x < 175) (h : ∀ r < 175, 35 ≤ r → uCh x i r (uM j) (uM k) = true) :
    uStem x i j k := by
  intro r lo hi ri xr
  have a := h r hi lo
  have b := (uSetMem.mp xr).2
  simp only [uCh,ri,b,bne_self_eq_false,Bool.not_true,Bool.false_or,Bool.and_eq_true,
    Bool.not_eq_true',uBlank,uMinus,uAnd,uSingle xi,sdiff_eq_empty_iff_subset] at a
  exact a

private lemma uLocation (h : Check1) (dx : x ∈ uD) : USite x (uI x) (uJ x) (uK x) := by
  obtain ⟨lt,ok⟩ := uOKD.mp dx
  have l := List.all_eq_true.mp h.site x (List.mem_range.mpr lt)
  simp only [uLayout,ok,Bool.not_true,Bool.false_or,Bool.and_eq_true,List.all_eq_true,List.mem_range] at l
  obtain ⟨_,⟨⟨⟨⟨map,pa⟩,pb⟩,pc⟩,ch⟩⟩ := l
  have inc (r : ℕ) (ri : r < 35) : x ∈ uRow r ↔ r = uI x ∨ r = uJ x ∨ r = uK x := by
    rw [uRow,uSetMem,beq_iff_eq.mp (map r ri)]
    simp only [lt,true_and,Bool.or_eq_true,beq_iff_eq,or_assoc]
  have child (r : ℕ) (ri : r < 175) (lo : 35 ≤ r) := by
    have t := ch r ri
    simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at t
    exact t.resolve_left (not_lt.mpr lo)
  have hi : uI x < 35 := Nat.mod_lt _ (by decide)
  have hj : uJ x < 35 := Nat.mod_lt _ (by decide)
  have hk : uK x < 35 := Nat.mod_lt _ (by decide)
  exact ⟨dx,hi,hj,hk,inc,⟨(inc _ hi).mpr (Or.inl rfl),(inc _ hj).mpr (Or.inr (Or.inl rfl)),
    (inc _ hk).mpr (Or.inr (Or.inr rfl)),uPoint pa,uPoint pb,uPoint pc⟩,
    uChildren lt (fun r a b => (child r a b).1.1),uChildren lt (fun r a b => (child r a b).1.2),
    uChildren lt (fun r a b => (child r a b).2)⟩

private def uContain (A B C U : Pt) :=
  B ∩ C ⊆ A ∧ uPetal A B C ⊆ U

private def uFork (A B C U : Pt) :=
  uContain A B C U ∨ uContain B C A U ∨ uContain C A B U

private def uNo (H : Fam) :=
  ¬ ∃ W ∈ H.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ uD, 0 < m x) ∧
    ∀ V ∈ W, 2 * (∑ x ∈ V, m x) = ∑ x ∈ uD, m x

private def uScore (A B C U : Pt) (a b c d : ℝ) :=
  ∀ i ∈ uD, (if i ∈ A then a else 0) + (if i ∈ B then b else 0) +
    (if i ∈ C then c else 0) + (if i ∈ U then d else 0) ≤ 0

private lemma uScore.next {a b c d : ℝ} (f : uScore A B C U a b c d) :
    uScore B C A U b c a d := fun i h => by
  have := f i h
  linarith only [this]

private structure UBase (A B C U : Pt) : Prop where
  a : A ⊆ uD
  b : B ⊆ uD
  c : C ⊆ uD
  u : U ⊆ uD
  au : ¬ A ⊆ U
  bu : ¬ B ⊆ U
  cu : ¬ C ⊆ U
  ua : ¬ U ⊆ A
  ub : ¬ U ⊆ B
  uc : ¬ U ⊆ C

private lemma UBase.next (s : UBase A B C U) : UBase B C A U :=
  ⟨s.b,s.c,s.a,s.u,s.bu,s.cu,s.au,s.ub,s.uc,s.ua⟩

section
variable {α β γ δ : ℝ}

private lemma uNonpos (p : UBase A B C U) (t : UStar x A B C)
    (f : uScore A B C U α β γ δ) (h : 0 ≤ δ) : α ≤ 0 := by
  obtain ⟨i,hi,b,c⟩ := t.ea
  have a := f i (p.a hi)
  simp only [hi,b,c,ite_true,ite_false,add_zero] at a
  split at a <;> linarith only [a,h]

private lemma uFrom (p : UBase A B C U) (f : uScore A B C U α β γ δ)
    (e : α + β + γ + δ = 0) (b : β ≤ 0) (c : γ ≤ 0) : δ ≥ 0 ∧ α ≥ 0 := by
  constructor
  · obtain ⟨i,hi,n⟩ := not_subset.mp p.au
    have a := f i (p.a hi)
    simp only [hi,n,ite_true,ite_false] at a
    split_ifs at a <;> linarith only [e,b,c,a]
  obtain ⟨i,hi,n⟩ := not_subset.mp p.ua
  have a := f i (p.u hi)
  simp only [hi,n,ite_true,ite_false] at a
  split_ifs at a <;> linarith only [e,b,c,a]

private lemma uPositive (p : UBase A B C U) (f : uScore A B C U α β γ δ)
    (e : α + β + γ + δ = 0) (b : 0 < β) (c : 0 < γ) (d : δ < 0) :
    uContain A B C U := by
  obtain ⟨i,ai,ni⟩ := not_subset.mp p.bu
  have a := f i (p.b ai)
  simp only [ai,ni,ite_true,ite_false] at a
  have an : α < 0 := by split_ifs at a <;> linarith only [a,b,c]
  have pair {j : ℕ} (jb : j ∈ B) (jc : j ∈ C) : j ∈ A ∧ j ∈ U := by
    have z := f j (p.b jb)
    simp only [jb,jc,ite_true] at z
    constructor
    · by_contra h
      simp only [h,ite_false] at z
      split_ifs at z <;> linarith only [z,e,d,an]
    by_contra h
    simp only [h,ite_false] at z
    split_ifs at z <;> linarith only [z,e,d,an]
  refine ⟨fun j hj => (pair (mem_inter.mp hj).1 (mem_inter.mp hj).2).1,?_⟩
  intro j hj
  rcases mem_union.mp hj with l|r
  · obtain ⟨m,nj⟩ := mem_sdiff.mp l
    have z := f j (union_subset p.b p.c m)
    by_contra h
    simp only [nj,h,ite_false] at z
    rcases mem_union.mp m with m|m <;> simp only [m,ite_true] at z <;>
      split_ifs at z <;> linarith only [b,c,z]
  exact (pair (mem_inter.mp r).1 (mem_inter.mp r).2).2

private lemma uSignCase (p : UBase A B C U) (t : UStar x A B C)
    (f : uScore A B C U α β γ δ) (e : α + β + γ + δ = 0)
    (n : ¬ (α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0)) : uFork A B C U := by
  have e1 : β + γ + α + δ = 0 := by linarith only [e]
  have e2 : γ + α + β + δ = 0 := by linarith only [e]
  have d : δ < 0 := by
    by_contra! hd
    have a := uNonpos p t f hd
    have b := uNonpos p.next t.next f.next hd
    have c := uNonpos p.next.next t.next.next f.next.next hd
    have a' := (uFrom p f e b c).2
    have b' := (uFrom p.next f.next e1 c a).2
    have c' := (uFrom p.next.next f.next.next e2 a b).2
    exact n ⟨le_antisymm a a', le_antisymm b b', le_antisymm c c', by linarith⟩
  by_cases a : 0 < α
  · by_cases b : 0 < β
    · exact Or.inr (Or.inr (uPositive p.next.next f.next.next e2 a b d))
    have c : 0 < γ := by
      by_contra! c
      exact d.not_ge (uFrom p f e (le_of_not_gt b) c).1
    exact Or.inr (Or.inl (uPositive p.next f.next e1 c a d))
  have b : 0 < β := by
    by_contra! b
    exact d.not_ge (uFrom p.next.next f.next.next e2 (le_of_not_gt a) b).1
  have c : 0 < γ := by
    by_contra! c
    exact d.not_ge (uFrom p.next f.next e1 c (le_of_not_gt a)).1
  exact Or.inl (uPositive p f e b c d)
end

-- A coefficient vector obtained from separation has zero sum, since the
-- centre and a point outside all four give opposite inequalities.
private lemma uLocalRule (p : UBase A B C U) (t : UStar x A B C)
    (na : uNo (insert U F)) (af : A ∈ F) (bf : B ∈ F) (cf : C ∈ F)
    (xu : x ∈ U) (out : ∃ y ∈ uD, y ∉ (A ∪ B ∪ C) ∧ y ∉ U) : uFork A B C U := by
  have ab := t.ne
  have bc := t.next.ne
  have ac := t.next.next.ne.symm
  have au : A ≠ U := fun h => p.au (le_of_eq h)
  have bu : B ≠ U := fun h => p.bu (le_of_eq h)
  have cu : C ≠ U := fun h => p.cu (le_of_eq h)
  let T := ({A,B,C,U} : Fam)
  have sub : T ⊆ insert U F := by simp [T,insert_subset_iff,af,bf,cf]
  have card : T.card = 4 := by simp [T,ab,ac,bc,au,bu,cu]
  obtain ⟨d,⟨J,j,n⟩,h⟩ := jySep uD T (fun k => na ⟨T,mem_powerset.mpr sub,card,k⟩)
  have point (i : ℕ) (di : i ∈ uD) :
      (if i ∈ A then d A else -d A) + (if i ∈ B then d B else -d B) +
      (if i ∈ C then d C else -d C) + (if i ∈ U then d U else -d U) ≤ 0 := by
    have z := h i di
    simpa only [T,sum_insert,mem_insert,mem_singleton,ab,ac,bc,au,bu,cu,or_self,
      not_false_eq_true,sum_singleton,add_assoc] using z
  obtain ⟨y,dy,ny,nu⟩ := out
  simp only [mem_union,not_or] at ny
  have r := point x (p.u xu)
  have b := point y dy
  simp only [t.a,t.b,t.c,xu,ite_true] at r
  simp only [ny.1.1,ny.1.2,ny.2,nu,ite_false] at b
  have e : d A + d B + d C + d U = 0 := by linarith only [r,b]
  apply uSignCase p t (α := d A) (β := d B) (γ := d C) (δ := d U) _ e
  · rintro ⟨ha,hb,hc,hu⟩
    simp only [T,mem_insert,mem_singleton] at j
    rcases j with rfl|rfl|rfl|rfl <;> contradiction
  intro i di
  have k (X : Pt) : (if i ∈ X then d X else -d X) =
      2 * (if i ∈ X then d X else 0) - d X := by split <;> ring
  have l := point i di
  simp only [k] at l
  linarith only [e,l]

-- A row may be replaced by its complement provided the replaced row
-- is not simultaneously present among the other rows.
private lemma uReverse (un : U ∉ F) (ud : U ⊆ uD) (n : uNo (insert U F)) :
    uNo (insert (uD \ U) F) := by
  rintro ⟨T,ht,c,m,p,f⟩
  have h := mem_powerset.mp ht
  by_cases present : uD \ U ∈ T
  · let G := T.erase (uD \ U)
    have sub : G ⊆ F := fun _ e => (mem_insert.mp (h (mem_erase.mp e).2)).resolve_left (mem_erase.mp e).1
    have nu : U ∉ G := fun e => un (sub e)
    have size : (insert U G).card = 4 := by
      rw [card_insert_of_notMem nu]
      unfold G
      rw [card_erase_of_mem present,c]
    apply n
    refine ⟨insert U G,mem_powerset.mpr (insert_subset_insert U sub),size,m,p,?_⟩
    intro A ha
    rcases mem_insert.mp ha with rfl|e
    · linarith only [sum_sdiff ud (f := m),f _ present]
    exact f _ (mem_erase.mp e).2
  have s : T ⊆ F := fun i hi => (mem_insert.mp (h hi)).resolve_left
    fun a => present (a ▸ hi)
  exact n ⟨T,mem_powerset.mpr (s.trans (subset_insert _ _)),c,m,p,f⟩

private lemma uOuter (a : A.card ≤ 15) (b : B.card ≤ 15) (c : C.card ≤ 15)
    (small : S.card ≤ 85) : ∃ y ∈ uD, y ∉ A ∪ B ∪ C ∧ y ∉ S := by
  have r := card_union_le A B
  have t := card_union_le (A ∪ B) C
  have u := card_union_le (A ∪ B ∪ C) S
  obtain ⟨i,h,n⟩ := exists_mem_notMem_of_card_lt_card
    (show (A ∪ B ∪ C ∪ S).card < uD.card by rw [uDim]; omega)
  exact ⟨i,h,by simpa only [mem_union,not_or] using n⟩

private def uWide (U : Pt) := ∀ i < 35, ¬ U ⊆ uRow i
private def uHasParents (F : Fam) := ∀ i < 35, uRow i ∈ F

private lemma uCover (h : Check1) (p : uHasParents F) (no : uNo (insert U F))
    (sub : U ⊆ uD) (wide : uWide U) (ux : x ∈ U) (s : USite x i j k)
    (outside : ∃ y ∈ uD, y ∉ uRow i ∪ uRow j ∪ uRow k ∧ y ∉ U) :
    uRow i ⊆ U ∨ uRow j ⊆ U ∨ uRow k ⊆ U ∨ uFork (uRow i) (uRow j) (uRow k) U := by
  by_cases a : uRow i ⊆ U
  · exact Or.inl a
  by_cases b : uRow j ⊆ U
  · exact Or.inr (Or.inl b)
  by_cases c : uRow k ⊆ U
  · exact Or.inr (Or.inr (Or.inl c))
  refine Or.inr (Or.inr (Or.inr ?_))
  exact uLocalRule ⟨uSub h i (s.i35.trans (by decide)),uSub h j (s.j35.trans (by decide)),
    uSub h k (s.k35.trans (by decide)),sub,a,b,c,wide i s.i35,wide j s.j35,wide k s.k35⟩
    s.star no (p i s.i35) (p j s.j35) (p k s.k35) ux outside

private structure UCtx (S : Pt) (F : Fam) : Prop where
  cert : Check1
  p : uHasParents F
  sd : S ⊆ uD
  small : S.card ≤ 85
  wide : uWide S
  no : uNo (insert S F)
  rev : uNo (insert (uD \ S) F)

private lemma uBlocked (hz : uSet z ⊆ S) (bl : uBlocks z a b c = true)
    (f : uContain (uSet a) (uSet b) (uSet c) (uD \ S)) : False := by
  have may := uPow.mpr f.1
  simp only [uBlocks,may,Bool.not_true,Bool.false_or,uHas,uAnd,uPetalEq] at bl
  obtain ⟨i,hi⟩ := bl
  obtain ⟨zi,fi⟩ := mem_inter.mp hi
  exact (mem_sdiff.mp (f.2 fi)).2 (hz zi)

namespace UCtx
variable (t : UCtx S F)
include t

private lemma force (ss : uSet z ⊆ S) (lt : x < 175) (f : uForce z x = true) : x ∈ S := by
  simp only [uForce,Bool.and_eq_true,Bool.or_eq_true,uHas,uMinus,uOr,uAnd] at f
  obtain ⟨ok,xz|⟨⟨⟨⟨⟨⟨g,a⟩,b⟩,c⟩,d⟩,e⟩,l⟩⟩ := f
  · exact ss (uSetMem.mpr ⟨lt,xz⟩)
  have dx := uOKD.mpr ⟨lt,ok⟩
  have s := uLocation t.cert dx
  have wide : uWide (uD \ S) := by
    intro i hi sub
    have upper := (card_le_card sub).trans (uSize t.cert i (hi.trans (by decide))).1
    have sz := card_sdiff_add_card_eq_card t.sd
    have sm := t.small
    rw [uDim] at sz
    omega
  by_contra n
  obtain ⟨y,hy⟩ := g
  obtain ⟨zy,ny⟩ := mem_sdiff.mp hy
  have out : ∃ y ∈ uD, y ∉ uRow (uI x) ∪ uRow (uJ x) ∪ uRow (uK x) ∧ y ∉ uD \ S :=
    ⟨y,t.sd (ss zy),ny,fun yp => (mem_sdiff.mp yp).2 (ss zy)⟩
  have bar {A : Pt} (n : (uSet z ∩ A).Nonempty) (sub : A ⊆ uD \ S) : False := by
    obtain ⟨i,hi⟩ := n
    obtain ⟨zi,ai⟩ := mem_inter.mp hi
    exact (mem_sdiff.mp (sub ai)).2 (ss zi)
  rcases uCover t.cert t.p t.rev sdiff_subset wide (mem_sdiff.mpr ⟨dx,n⟩) s out with
    ha|hb|hc|hd|he|hf
  · exact bar a ha
  · exact bar b hb
  · exact bar c hc
  · exact uBlocked ss d hd
  · exact uBlocked ss e he
  exact uBlocked ss l hf

private lemma fat (ss : uSet z ⊆ S) (h : uFat z = true) : False := by
  have sub : ((List.range 175).filter (uForce z)).toFinset ⊆ S := by
    intro x hx
    obtain ⟨lt,f⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
    exact t.force ss (List.mem_range.mp lt) f
  have sz := (card_le_card sub).trans t.small
  rw [List.toFinset_card_of_nodup (List.nodup_range.filter _)] at sz
  rw [uFat,decide_eq_true_eq] at h
  omega

private lemma big (bl : uBig a b c = true)
    (f : uContain (uSet a) (uSet b) (uSet c) S) : False := by
  have may := uPow.mpr f.1
  simp only [uBig,may,Bool.not_true,Bool.false_or] at bl
  exact t.fat (by rw [uPetalEq]; exact f.2) bl

private lemma one (hx : x ∈ S) :
    uRow (uI x) ⊆ S ∨ uRow (uJ x) ⊆ S ∨ uRow (uK x) ⊆ S := by
  have dx := t.sd hx
  have s := uLocation t.cert dx
  obtain ⟨lt,ok⟩ := uOKD.mp dx
  have l := List.all_eq_true.mp t.cert.big x (List.mem_range.mpr lt)
  simp only [uLocal,ok,Bool.not_true,Bool.false_or,Bool.and_eq_true] at l
  have out := uOuter (uSize t.cert _ (s.i35.trans (by decide))).1
    (uSize t.cert _ (s.j35.trans (by decide))).1 (uSize t.cert _ (s.k35.trans (by decide))).1 t.small
  rcases uCover t.cert t.p t.no t.sd t.wide hx s out with a|b|c|d|e|f
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr c)
  · exact (t.big l.1.1 d).elim
  · exact (t.big l.1.2 e).elim
  exact (t.big l.2 f).elim
end UCtx

private def uResult (L S : Pt) :=
  (∃ r ∈ range 7, ∃ I ∈ (range 35).powerset,
      (∀ i ∈ I, i % 7 = r) ∧ S = I.biUnion uRow) ∨
  (∃ i ∈ range 35, ∃ j ∈ range 35, i ≠ j ∧ S ⊆ uRow i ∩ uRow j) ∨
  (∃ i ∈ range 35, S ⊆ uRow i ∧ ∀ j ∈ L, j % 35 = i →
      Disjoint S (uRow j) ∨ S ⊆ uRow j ∨ uRow j ⊆ S)

namespace UCtx
variable (t : UCtx S F)
include t

private lemma close (hi : i < 35) (hj : j < 35) (si : uRow i ⊆ S) (sj : uRow j ⊆ S)
    (h : uClose i j = true) : False := by
  have ord {i j : ℕ} (hi : i < 35) (hj : j < 35) (si : uRow i ⊆ S) (sj : uRow j ⊆ S)
      (h : uClose i j = true) (lt : i < j) : False := by
    have e := List.all_eq_true.mp (List.all_eq_true.mp t.cert.near i (List.mem_range.mpr hi))
      j (List.mem_range.mpr hj)
    simp only [uNear,lt,decide_true,h,Bool.true_and,Bool.not_true,Bool.false_or] at e
    exact t.fat (by rw [uOr];exact union_subset si sj) e
  rcases lt_trichotomy i j with l|l|l
  · exact ord hi hj si sj h l
  · simp [uClose,l] at h
  apply ord hj hi sj si _ l
  simpa only [uClose,Bool.and_eq_true,bne_iff_ne,ne_comm (a := i % 7) (b := j % 7),
    and_assoc,and_left_comm,and_comm] using h

private lemma residue (hi : i < 35) (hj : j < 35) (si : uRow i ⊆ S) (sj : uRow j ⊆ S) :
    i % 7 = j % 7 := by
  have ord {i j : ℕ} (hi : i < 35) (hj : j < 35) (si : uRow i ⊆ S) (sj : uRow j ⊆ S)
      (lt : i < j) : i % 7 = j % 7 := by
    by_contra n
    have f : uClose i j = false := Bool.eq_false_iff.mpr (t.close hi hj si sj)
    have e := List.all_eq_true.mp (List.all_eq_true.mp t.cert.far i (List.mem_range.mpr hi))
      j (List.mem_range.mpr hj)
    have a : (i % 7 != j % 7) = true := bne_iff_ne.mpr n
    simp only [uFar,lt,decide_true,a,f,Bool.true_and,Bool.not_false,Bool.not_true,
      Bool.false_or,List.any_eq_true,List.mem_range,Bool.and_eq_true] at e
    obtain ⟨x,hx,⟨⟨b,l⟩,m⟩,r⟩ := e
    have xs := t.force (by rw [uOr];exact union_subset si sj) hx b
    have s := uLocation t.cert (t.sd xs)
    have no {k : ℕ} (hk : k < 35) (hs : uRow k ⊆ S) (cl : uEither i j k = true) : False :=
      (Bool.or_eq_true_iff.mp cl).elim (t.close hi hk si hs) (t.close hj hk sj hs)
    rcases t.one xs with z|z|z
    · exact no s.i35 z l
    · exact no s.j35 z m
    exact no s.k35 z r
  rcases lt_trichotomy i j with l|l|l
  · exact ord hi hj si sj l
  · rw [l]
  exact (ord hj hi sj si l).symm

private lemma result (L : Pt) : uResult L S := by
  let I := (range 35).filter fun i => uRow i ⊆ S
  have e : I.biUnion uRow = S := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi,xi⟩ := mem_biUnion.mp h
      exact (mem_filter.mp hi).2 xi
    intro hx
    have s := uLocation t.cert (t.sd hx)
    have m {i : ℕ} (h : i < 35) (xi : x ∈ uRow i) (l : uRow i ⊆ S) :
        x ∈ I.biUnion uRow := mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr h,l⟩,xi⟩
    rcases t.one hx with l|l|l
    · exact m s.i35 s.star.a l
    · exact m s.j35 s.star.b l
    exact m s.k35 s.star.c l
  have hi : I ∈ (range 35).powerset := mem_powerset.mpr (filter_subset _ _)
  left
  by_cases p : I.Nonempty
  · obtain ⟨i,h⟩ := p
    obtain ⟨ri,si⟩ := mem_filter.mp h
    refine ⟨i % 7,mem_range.mpr (Nat.mod_lt _ (by decide)),I,hi,?_,e.symm⟩
    intro j hj
    obtain ⟨rj,sj⟩ := mem_filter.mp hj
    exact t.residue (mem_range.mp rj) (mem_range.mp ri) sj si
  exact ⟨0,by simp,I,hi,fun i h => (p ⟨i,h⟩).elim,e.symm⟩
end UCtx

private lemma uChild (h : Check1) (p : uHasParents F) (no : uNo (insert S F))
    (small : S.card ≤ 85) (s : USite x i j k) (si : S ⊆ uRow i)
    (un : ∀ a < 35, i ≠ a → ¬ S ⊆ uRow a)
    (lo : 35 ≤ r) (hi : r < 175) (eq : r % 35 = i) (rf : uRow r ∈ F)
    (xs : x ∈ S) (xr : x ∈ uRow r) (sr : ¬ S ⊆ uRow r) (rs : ¬ uRow r ⊆ S) : False := by
  have rd := uSub h r hi
  have id := uSub h i (s.i35.trans (by decide))
  have jd := uSub h j (s.j35.trans (by decide))
  have kd := uSub h k (s.k35.trans (by decide))
  have ri := (uSize h r hi).2
  rw [eq] at ri
  obtain ⟨y,yr,ys⟩ := not_subset.mp rs
  have yx : y ≠ x := by rintro rfl;contradiction
  obtain ⟨cj,ck⟩ := s.ci r lo hi eq xr
  have yj : y ∉ uRow j := fun a => yx (mem_singleton.mp (cj (mem_inter.mpr ⟨yr,a⟩)))
  have yk : y ∉ uRow k := fun a => yx (mem_singleton.mp (ck (mem_inter.mpr ⟨yr,a⟩)))
  obtain ⟨b,bj,bk,bi⟩ := s.star.eb
  obtain ⟨c,ck',ci,cj'⟩ := s.star.ec
  have br : b ∉ uRow r := fun v => bi (ri v)
  have cr : c ∉ uRow r := fun v => ci (ri v)
  have tj : b ∉ S := fun v => bi (si v)
  have tk : c ∉ S := fun v => ci (si v)
  have star : UStar x (uRow r) (uRow j) (uRow k) :=
    ⟨xr,s.star.b,s.star.c,⟨y,yr,yj,yk⟩,⟨b,bj,bk,br⟩,⟨c,ck',cr,cj'⟩⟩
  have base : UBase (uRow r) (uRow j) (uRow k) S :=
    ⟨rd,jd,kd,si.trans id,rs,fun l => tj (l bj),fun l => tk (l ck'),sr,
      un j s.j35 (fun e => s.star.ne (congrArg uRow e)),
      un k s.k35 (fun e => s.star.next.next.ne.symm (congrArg uRow e))⟩
  have out := uOuter (uSize h r hi).1 (uSize h j (s.j35.trans (by decide))).1
    (uSize h k (s.k35.trans (by decide))).1 small
  rcases uLocalRule base star no rf (p j s.j35) (p k s.k35) xs out with a|a|a
  · exact tj (a.2 (mem_union_left _ (mem_sdiff.mpr ⟨mem_union_left _ bj,br⟩)))
  · exact tk (a.2 (mem_union_left _ (mem_sdiff.mpr ⟨mem_union_left _ ck',cj'⟩)))
  exact tj (a.2 (mem_union_left _ (mem_sdiff.mpr ⟨mem_union_right _ bj,bk⟩)))

private lemma uNested (h : Check1) (p : uHasParents F) (no : uNo (insert S F))
    (small : S.card ≤ 85) (i : ℕ) (hi35 : i < 35) (si : S ⊆ uRow i)
    (un : ∀ a < 35, i ≠ a → ¬ S ⊆ uRow a)
    (lo : 35 ≤ r) (hi : r < 175) (eq : r % 35 = i) (rf : uRow r ∈ F) :
    Disjoint S (uRow r) ∨ S ⊆ uRow r ∨ uRow r ⊆ S := by
  by_contra! bad
  obtain ⟨x,xs,xr⟩ := not_disjoint_iff.mp bad.1
  have s := uLocation h (uSub h r hi xr)
  rcases (s.inc i hi35).mp (si xs) with e|e|e
  · rw [e] at si un eq
    exact uChild h p no small s si un lo hi eq rf xs xr bad.2.1 bad.2.2
  · rw [e] at si un eq
    exact uChild h p no small s.next si un lo hi eq rf xs xr bad.2.1 bad.2.2
  rw [e] at si un eq
  exact uChild h p no small s.next.next si un lo hi eq rf xs xr bad.2.1 bad.2.2

private def uFamily (L : Pt) := (range 35 ∪ L).image uRow

private lemma uTiny (h : Check1) (L : Pt) (l : L ⊆ Ico 35 175) (us : U ∈ uFamily L) :
    ∃ i < 35, U ⊆ uRow i := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp us
  rcases mem_union.mp hr with a|a
  · exact ⟨r,mem_range.mp a,Subset.rfl⟩
  exact ⟨r % 35,Nat.mod_lt _ (by decide),(uSize h r (mem_Ico.mp (l a)).2).2⟩

private lemma uClass (h : Check1) (L : Pt) (l : L ⊆ Ico 35 175)
    (sd : S ⊆ uD) (small : S.card ≤ 85) (no : uNo (insert S (uFamily L))) : uResult L S := by
  have p : uHasParents (uFamily L) :=
    fun i hi => mem_image_of_mem _ (mem_union_left _ (mem_range.mpr hi))
  by_cases wide : uWide S
  · have off : S ∉ uFamily L := by
      intro q
      obtain ⟨i,hi,si⟩ := uTiny h L l q
      exact wide i hi si
    exact UCtx.result ⟨h,p,sd,small,wide,no,uReverse off sd no⟩ L
  unfold uWide at wide
  push Not at wide
  obtain ⟨i,hi,si⟩ := wide
  right
  by_cases un : ∀ a < 35, i ≠ a → ¬ S ⊆ uRow a
  · right
    refine ⟨i,mem_range.mpr hi,si,?_⟩
    intro r hr eq
    obtain ⟨lo,up⟩ := mem_Ico.mp (l hr)
    exact uNested h p no small i hi si un lo up eq (mem_image_of_mem _ (mem_union_right _ hr))
  push Not at un
  obtain ⟨a,ha,n,sa⟩ := un
  exact Or.inl ⟨i,mem_range.mpr hi,a,mem_range.mpr ha,n,subset_inter si sa⟩

private lemma uChoose (h : Check1) (L : Pt) (l : L ⊆ Ico 35 175)
    (ud : U ⊆ uD) (no : uNo (insert U (uFamily L))) :
    ∃ S : Pt, (S = U ∨ S = uD \ U) ∧ uResult L S := by
  by_cases sm : U.card ≤ 85
  · exact ⟨U,Or.inl rfl,uClass h L l ud sm no⟩
  have small : (uD \ U).card ≤ 85 := by rw [card_sdiff_of_subset ud,uDim];omega
  have off : U ∉ uFamily L := by
    intro q
    obtain ⟨i,hi,si⟩ := uTiny h L l q
    have := (card_le_card si).trans (uSize h i (hi.trans (by decide))).1
    omega
  exact ⟨uD \ U,Or.inr rfl,uClass h L l sdiff_subset small (uReverse off ud no)⟩

set_option maxHeartbeats 10000000 in
private theorem uCheck0 : (List.range 175).all uLayout = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem uCheck1 : (List.range 175).all uBasics = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem uCheck2 : (List.range 35).all (fun i => (List.range 35).all (uFar i)) = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem uCheck3 : (List.range 175).all uLocal = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem uCheck4 : (List.range 35).all (fun i => (List.range 35).all (uNear i)) = true := by decide +kernel

theorem Conjectures.TriangleLogSaving.Jz01 : (open scoped Classical in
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
        Disjoint V (row j) ∨ V ⊆ row j ∨ row j ⊆ V))) := by
  intro noFour seeds D row P C L l U u no
  have h : Check1 := ⟨uCheck0,uCheck1,uCheck2,uCheck3,uCheck4⟩
  have ls : L ⊆ Ico 35 175 := mem_powerset.mp l
  have eq (r : ℕ) (ri : r < 175) : row r = uRow r := uSeedsEq h r ri
  have fam : (P ∪ L).image row = uFamily L := by
    apply image_congr
    intro r hr
    rcases mem_union.mp hr with a|a
    · exact eq r ((mem_range.mp a).trans (by decide))
    exact eq r (mem_Ico.mp (ls a)).2
  rw [fam,union_singleton] at no
  obtain ⟨V,v,d⟩ := uChoose h L ls (mem_powerset.mp u) no
  refine ⟨V,v,?_⟩
  rcases d with a|b|c
  · obtain ⟨r,hr,I,hi,all,e⟩ := a
    refine Or.inl ⟨r,hr,I,hi,all,e.trans ?_⟩
    apply biUnion_congr rfl
    intro i ii
    exact (eq i ((mem_range.mp (mem_powerset.mp hi ii)).trans (by decide))).symm
  · obtain ⟨i,hi,j,hj,n,sub⟩ := b
    refine Or.inr (Or.inl ⟨i,hi,j,hj,n,?_⟩)
    rw [eq i ((mem_range.mp hi).trans (by decide)),eq j ((mem_range.mp hj).trans (by decide))]
    exact sub
  obtain ⟨i,hi,sub,all⟩ := c
  refine Or.inr (Or.inr ⟨i,hi,?_,?_⟩)
  · rw [eq i ((mem_range.mp hi).trans (by decide))]
    exact sub
  intro j hj ji
  rw [eq j (mem_Ico.mp (ls hj)).2]
  exact all j hj ji

