import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Totient

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Transfer.GlobalResolvent -/
section
noncomputable section
namespace SpectralChen.Resolvent

open MeasureTheory Set Real

def start (b : Bool) : ℕ := if b then 64 else 32

def shift (b : Bool) (i : ℕ) : ℕ := max (start (!b)) (i - 32)

def lead (b : Bool) (i : ℕ) : ℕ := if b then 0 else 96 - i

def x (i : ℕ) : ℝ := i / 32

def r : ℝ := 32/33

theorem r_pos : 0 < r := by norm_num [r]

theorem x_mono : Monotone x := by
  intro a b h
  unfold x
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem forcing (i : ℕ) :
    0.01 * exp (-2 * x i) ≤ r ^ i / 100 := by
  have h : exp (-(1/32)) ≤ r := by
    rw [exp_neg, ← one_div]
    exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/32+1)
      (add_one_le_exp (1/32))).trans (by norm_num [r])
  have h' : exp (-2 * x i) ≤ r ^ i := by
    apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le h i)
    rw [← exp_nat_mul, exp_le_exp]
    unfold x
    linarith [Nat.cast_nonneg (α := ℝ) i]
  linarith only [h']

def tail (f : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in Ioi s, f t

structure Readings (F : Bool → ℝ → ℝ) : Prop where
  decreasing : ∀ b, AntitoneOn (F b) (Ici (x (start b)))
  integrable : ∀ b, IntegrableOn (F b) (Ioi (x (start b)))
  compact : ∃ R : ℝ, ∀ b s, R ≤ s → F b s = 0
  pos : ∀ s : ℝ, 1 ≤ s → F false s ≤
    0.01 * exp (-2*s) + (max (3-s) 0 + tail (F true) (max 2 (s-1))) / s
  neg : ∀ s : ℝ, 2 ≤ s → F true s ≤
    0.01 * exp (-2*s) + tail (F false) (s-1) / s

variable {F : Bool → ℝ → ℝ}

theorem Readings.grid (h : Readings F) {b : Bool} {i : ℕ} (hi : start b ≤ i) :
    F b (x i) ≤ r ^ i / 100 +
      ((lead b i : ℝ) + 32 * tail (F (!b)) (x (shift b i))) / i := by
  have hi' : 32 ≤ i := by cases b <;> simp [start] at hi <;> omega
  have hx : x (i - 32) = x i - 1 := by
    unfold x
    rw [Nat.cast_sub hi']
    norm_num
    ring
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have h32 : (32:ℝ) ≤ i := by exact_mod_cast hi'
  cases b
  · refine (h.pos _ (show 1 ≤ x i by unfold x; linarith)).trans
      (add_le_add (forcing i) ?_)
    have hj : x (shift false i) = max 2 (x i - 1) := by
      unfold shift
      rw [x_mono.map_max, hx]
      norm_num [x,start]
    have hl : (lead false i : ℝ) = 32 * max (3-x i) 0 := by
      simp only [lead, Bool.false_eq_true, ↓reduceIte]
      norm_num [x]
      rcases le_total (i : ℝ) 96 with h | h
      · rw [max_eq_left (by linarith),Nat.cast_sub (show i ≤ 96 by exact_mod_cast h)]
        norm_num
        ring
      · rw [max_eq_right (by linarith),Nat.sub_eq_zero_of_le (show 96 ≤ i by exact_mod_cast h)]
        norm_num
    rw [hj,hl,Bool.not_false]
    unfold x
    apply le_of_eq
    field_simp
  · have h64 : (64:ℝ) ≤ i := by exact_mod_cast (show 64 ≤ i from hi)
    refine (h.neg _ (show 2 ≤ x i by unfold x; linarith)).trans
      (add_le_add (forcing i) ?_)
    have hj : shift true i = i-32 := by
      simp [shift,start]
      change 64 ≤ i at hi
      omega
    rw [hj,hx]
    simp only [lead, ↓reduceIte, Nat.cast_zero, zero_add, Bool.not_true]
    unfold x
    apply le_of_eq
    field_simp

def weight (A : Bool → ℕ → ℝ) (b : Bool) (i : ℕ) : ℝ :=
  A b i - A b (i+1)

structure Majorant (A : Bool → ℕ → ℝ) : Prop where
  nonneg : ∀ b i, 0 ≤ A b i
  step : ∀ b i, start b ≤ i → r ^ i / 100 +
    ((lead b i : ℝ) + A (!b) (shift b i)) / i ≤ weight A b i

variable {A : Bool → ℕ → ℝ}

theorem Majorant.positive (a : Majorant A) {b : Bool} {i : ℕ} (hi : start b ≤ i) :
    0 < weight A b i := by
  have := r_pos
  have := a.nonneg (!b) (shift b i)
  exact lt_of_lt_of_le (by positivity) (a.step b i hi)

theorem Readings.integral_bound (h : Readings F) (a : Majorant A)
    {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ b i, start b ≤ i → F b (x i) ≤ M * weight A b i)
    {b : Bool} {i : ℕ} (hi : start b ≤ i) :
    32 * tail (F b) (x i) ≤ M * A b i := by
  obtain ⟨R,hR⟩ := h.compact
  obtain ⟨n,hn⟩ := exists_nat_gt (32*R)
  obtain ⟨N,hnN,hiN⟩ : ∃ N, n ≤ N ∧ i ≤ N := ⟨max n i, le_max_left _ _,le_max_right _ _⟩
  induction hiN using Nat.decreasingInduction with
  | self =>
    have ht : R ≤ x N := by
      have h' : (n:ℝ) ≤ N := by exact_mod_cast (show n ≤ N from hnN)
      unfold x
      linarith
    unfold tail
    rw [setIntegral_eq_zero_of_forall_eq_zero (fun s hs => hR b s
      (ht.trans (le_of_lt hs))),mul_zero]
    exact mul_nonneg hm (a.nonneg _ _)
  | of_succ i _ ih =>
    have hx : x i ≤ x (i+1) := x_mono (Nat.le_succ i)
    have hf := (h.integrable b).mono_set (Ioi_subset_Ioi (x_mono hi))
    have hg := hf.mono_set (show Ioc (x i) (x (i+1)) ⊆ Ioi (x i) from fun _ ht => ht.1)
    have hcell : (∫ t in Ioc (x i) (x (i+1)), F b t) ≤
        (1 / 32) * (M * weight A b i) := by
      have hle := setIntegral_mono_on hg
        (integrableOn_const (C := M * weight A b i) measure_Ioc_lt_top.ne)
        measurableSet_Ioc (fun t ht =>
          (h.decreasing b (x_mono hi) ((x_mono hi).trans ht.1.le) ht.1.le).trans (hb b i hi))
      rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hx),
        smul_eq_mul, show x (i+1) - x i = 1 / 32 by unfold x; push_cast; ring] at hle
      exact hle
    have hu : Ioc (x i) (x (i+1)) ∪ Ioi (x (i+1)) = Ioi (x i) := by
      rw [Ioc_union_Ioi (le_max_right _ _),min_eq_left hx]
    have ih' := ih (hi.trans (Nat.le_succ i))
    unfold tail at *
    rw [← hu,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hg
      (hf.mono_set (Ioi_subset_Ioi hx))]
    unfold weight at hcell
    linarith only [hcell,ih']

theorem Readings.strict (h : Readings F) (a : Majorant A)
    {M : ℝ} (hm : 1 < M)
    (hb : ∀ b i, start b ≤ i → F b (x i) ≤ M * weight A b i)
    {b : Bool} {i : ℕ} (hi : start b ≤ i) :
    F b (x i) < M * weight A b i := by
  have hm0 : 0 ≤ M := by linarith
  have hi0 : (0:ℝ) < i := by
    exact_mod_cast (show 0 < i by cases b <;> simp [start] at hi <;> omega)
  have ht := h.integral_bound a hm0 hb (show start (!b) ≤ shift b i from le_max_left _ _)
  have hl : (lead b i : ℝ) ≤ M * lead b i :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) hm.le
  have hr := r_pos
  refine lt_of_le_of_lt (h.grid hi) (lt_of_lt_of_le ?_
    (mul_le_mul_of_nonneg_left (a.step b i hi) hm0))
  rw [mul_add,← mul_div_assoc M (_ + _),mul_add M]
  exact add_lt_add_of_lt_of_le (lt_mul_of_one_lt_left (by positivity) hm)
    (div_le_div_of_nonneg_right (add_le_add hl ht) hi0.le)

theorem Readings.bound (h : Readings F) (a : Majorant A)
    {b : Bool} {i : ℕ} (hi : start b ≤ i) : F b (x i) ≤ weight A b i := by
  obtain ⟨R,hR⟩ := h.compact
  obtain ⟨n,hn⟩ := exists_nat_gt (32*R)
  let S := (Finset.univ ×ˢ Finset.range (max n i + 1)).filter
    (fun p : Bool × ℕ => start p.1 ≤ p.2)
  let ratio (p : Bool × ℕ) := F p.1 (x p.2) / weight A p.1 p.2
  have hmem : (b,i) ∈ S := by simp [S,hi]
  obtain ⟨⟨c,j⟩,hp,hmax⟩ := S.exists_max_image ratio ⟨_,hmem⟩
  have hj : start c ≤ j := (Finset.mem_filter.mp hp).2
  let M := ratio (c,j)
  have hbi : F b (x i) ≤ M * weight A b i :=
    (div_le_iff₀ (a.positive hi)).mp (hmax _ hmem)
  by_cases hm : M ≤ 1
  · exact hbi.trans (mul_le_of_le_one_left (a.positive hi).le hm)
  have hm1 := lt_of_not_ge hm
  have hall : ∀ d k, start d ≤ k → F d (x k) ≤ M * weight A d k := by
    intro d k hk
    by_cases hkn : k ≤ max n i
    · apply (div_le_iff₀ (a.positive hk)).mp
      exact hmax (d,k) (by simp [S,hk]; omega)
    · have hl : (n : ℝ) ≤ k := by exact_mod_cast (show n ≤ k by omega)
      rw [hR d _ (by unfold x; linarith)]
      exact mul_nonneg (by linarith) (a.positive hk).le
  have hlt := h.strict a hm1 hall hj
  exact False.elim ((lt_irrefl M) ((div_lt_iff₀ (a.positive hj)).mpr hlt))

end SpectralChen.Resolvent

end
end

/- SpectralChen.Transfer.GlobalResolventPoints -/
section
namespace SpectralChen.Resolvent

def points (b : Bool) (i : Nat) : Nat :=
  if b then
    ([19393940,18806245,18236359,17683742,17147871,16628238,16124352,15635736,
      15161925,14702473,14256944,13824915,13405978,12999737,12605805,12223811,
      11853393,11494199,11145890,10808136,10480616,10163022,9855052,9556414,
      9266825,8986013,8713709,8449657,8193607,7945316,7704549,7471078,
      7244681,7025146,6812262,6605830,6405654,6211543,6023314,5840790,
      5663796,5492166,5325737,5164351,5007855,4856102,4708948,4566252,
      4427881,4293703,4163590,4037421,3915075,3796436,3681393,3569836,
      3461659,3356760,3255040,3156402,3060754,2968004,2878064,0,
      1066202406,1009293769,955776988,905403641,857948070,813204839,770986530,731121821,
      693453811,657838544,624143720,592247552,562037758,533410665,506270416,480528256,
      456101905,432914987,410896520,389980466,370105311,351213698,333252091,316170472,
      299922061,284463071,269752476,255751806,242424957,229738019,217659116,206158261,
      195207226,184779418,174849767,165394622,156391657,147819784,139659072,131890671,
      124496742,117460396,110765632,104397285,98340972,92583044,87110545,81911171,
      76973225,72285593,67837699,63619483,59621365,55834223,52249367,48858511,
      45653757,42627569,39772757,37082457,34550113,32169465,29934526,27839577,
      25879148,24048004,22346388,20764848,19294673,17927827,16656892,15475019,
      14375874,13353599,12402773,11518374,10695750,9930587,9218885,8556931,
      7941276,7368721,6836288,6341212,5880922,5453024,5055292,4685655,
      4342182,4023077,3726665,3451388,3195791,2958519,2738310,2533986,
      2344448,2168672,2005703,1854650,1714681,1585020,1464945,1353780,
      1250895,1155704,1067658,986246,910992,841452,777211,717883,
      663108,612550,565899,522862,483169] : List Nat)[i]?.getD 0
  else
    ([19393940,18806245,18236359,17683742,17147871,16628238,16124352,15635736,
      15161925,14702473,14256944,13824915,13405978,12999737,12605805,12223811,
      11853393,11494199,11145890,10808136,10480616,10163022,9855052,9556414,
      9266825,8986013,8713709,8449657,8193607,7945316,7704549,0,
      2631492314,2521447093,2417871859,2320212234,2227975429,2140721921,2058058446,1979632067,
      1905125135,1834250984,1766750245,1702387670,1640949393,1582240555,1526083232,1472314645,
      1420785571,1371358966,1323908749,1278318720,1234481618,1192298272,1151676857,1112532221,
      1074785293,1038362549,1003195534,969220430,936377674,904611606,873870156,844104556,
      815269089,787320847,760219521,733927209,708408235,683628993,659557796,636164738,
      613421576,591301616,569779601,548831625,528435036,508568361,489211225,470344286,
      451949168,434008401,416505368,399424252,382749989,366468222,350565264,335028055,
      319844129,305001579,290489029,276295601,262410889,248824938,235528212,222511579,
      209766286,196601443,184286129,172760339,161968953,151861267,142390581,133513828,
      125191243,117386070,110064301,103194433,96747258,90695669,85014490,79680312,
      74671357,69967345,65549378,61399833,57502261,53841306,50402614,47172766,
      44139206,41290181,38614680,36102385,33743621,31529311,29450937,27500497,
      25670477,23953812,22343859,20834372,19419471,18093621,16851610,15688528,
      14599747,13580908,12627895,11736831,10904055,10126112,9399742,8721865,
      8089573,7500120,6950909,6439487,5963534,5520860,5109390,4727164,
      4372328,4043127,3737900,3455079,3193176,2950784,2726572,2519280,
      2327715,2150747,1987308,1836352,1696918,1568121,1449147,1339242,
      1237715,1143926,1057287,977252,903321,835029,771948,713683,
      659869,610168,564268,521881,482739] : List Nat)[i]?.getD 0

end SpectralChen.Resolvent
end

/- SpectralChen.Transfer.GlobalResolventCheck -/
section
namespace SpectralChen.Resolvent

def coeff (b : Bool) (i : ℕ) : ℕ :=
  if 256 ≤ i then 640000000 else if b then
    ([640000000,640000000,640000000,640000000,640000000,640000000,640000000,640000000,
      640000000,640000000,640000000,640000000,640000000,640000000,640000000,640000000,
      640000000,640000000,640000000,640000000,640000000,640000000,640000000,640000000,
      640000000,640000000,640000000,640000000,640000000,640000000,640000000,640000000,
      640000000,640000000,640000000,640000000,640000000,640000000,640000000,640000000,
      640000000,640000000,640000000,640000000,640000000,640000000,640000000,640000000,
      640000000,640000000,640000000,640000000,640000000,640000000,640000000,640000000,
      640000000,640000000,640000000,640000000,640000000,640000000,640000000,640000000,
      143949142627,140568080561,137268836991,134046723125,130897448107,127817082092,124802023710,121848971304,
      118954897416,116117026096,113332812648,110599925512,107916230004,105279773685,102688773157,100141602123,
      97636780546,95172964790,92748938624,90363604984,88015978416,85705178110,83430421463,81191018109,
      78986364358,76815937998,74679293411,72576056968,70505922663,68468647952,66464049770,64492000695,
      62552425233,60645296199,58770631174,56928489016,55118966400,53342194373,51598334906,49887577417,
      48210135260,46566242154,44956148536,43380117826,41838422588,40331340565,38859150577,37422128267,
      36020541672,34654646613,33324681877,32030864180,30773382895,29552394520,28368016878,27220323023,
      26109334832,25035016272,23997266313,22995911469,22030697943,21101283362,20207228066,19347985933,
      18522894720,17731165883,16971873857,16243649074,15545195423,14875284950,14232753006,13616493814,
      13025456409,12458640908,11915095084,11393911220,10894223204,10415203860,9956062478,9516042537,
      9094419599,8690499366,8303615872,7933129820,7578427035,7238917032,6914031687,6603224010,
      6305967000,6021752590,5750090662,5490508142,5242548152,5005769233,4779744618,4564061565,
      4358320735,4162135622,3975132023,3796947550,3627231181,3465642846,3311853048,3165542513,
      3026401870,2894131360,2768440566,2649048172,2535681738,2428077499,2325980180,2229142831,
      2137326671,2050300952,1967842830,1889737250,1815776836,1745761793,1679499807,1616805958,
      1557502626,1501419404,1448393006,1398267172,1350892568,1306126676,1263833680,1223884334,
      1186155816,1150531570,1116901122,1085159879,1055208900,1026954566,1000308277,975186167,
      951508837,929201110,908191795,888413474,869802297,852297791,835842683,820382732,
      805866571,792245559,779473642,767507224,756305040,745828042,736039288,726903840,
      718388664,710462539,703095968,696261097,689931634,684082776,678691139,673734690,
      669192684,665045602,661275097,657863935,654795946,652055975,649629833,647504252,
      645666845,644106062,642811155,641772137,640979749,640425426,640101267,640000000,
      640000000,640000000,640000000,640000000,640000000,640000000,640000000,640000000,
      640000000,640000000,640000000,640000000,640000000,640000000,640000000,640000000,
      640000000,640000000,640000000,640000000,640000000,640000000,640000000,640000000,
      640000000,640000000,640000000,640000000,640000000,640000000,640000000,640000000,
      640000000,640000000,640000000,640000000,640000000,640000000,640000000,640000000,
      640000000,640000000,640000000,640000000,640000000,640000000,640000000,640000000] : List ℕ)[i]?.getD 640000000
  else
    ([640000000,640000000,640000000,640000000,640000000,640000000,640000000,640000000,
      640000000,640000000,640000000,640000000,640000000,640000000,640000000,640000000,
      640000000,640000000,640000000,640000000,640000000,640000000,640000000,640000000,
      640000000,640000000,640000000,640000000,640000000,640000000,640000000,640000000,
      182428186911,180864448835,179338114134,177843842782,176376721678,174932215515,173506124731,172094549423,
      170693858281,169300661804,167911789155,166524268146,165135307920,163742283970,162342725187,160934302696,
      159514820250,158082206013,156634505572,155169876047,153686581194,152182987396,150657560472,149108863229,
      147535553700,145936384016,144310199878,142655940581,140972639570,139259425502,137515523785,135740258591,
      133933055322,132093443513,130221060182,128315653605,126377087523,124405345778,122400537380,120362902007,
      118292815948,116190798486,114057518737,111893802954,109700642301,107479201115,105230825664,102957053423,
      100659622873,98340483851,96001808460,93646002562,91275717880,88893864714,86503625318,84108467936,
      81712161543,79318791309,76932774809,74558879018,72202238115,69868372129,67563206462,65293092322,
      63064828100,60885681738,58777338313,56736870882,54761547527,52848815004,50996284001,49201715815,
      47463010276,45778194778,44145414293,42562922261,41029072257,39542310359,38101168138,36704256216,
      35350258323,34037925818,32766072619,31533570508,30339344778,29182370185,28061667190,26976298451,
      25925365554,24908005965,23923390175,22970719034,22049221252,21158151062,20296786026,19464424981,
      18660386114,17884005157,17134633695,16411637588,15714395488,15042297464,14394743715,13771143379,
      13170913432,12593477671,12038265789,11504712529,10992256927,10500341638,10028412349,9575917276,
      9142306748,8727032883,8329549352,7949311239,7585774996,7238398497,6906641202,6589964418,
      6287831685,5999709269,5725066785,5463377945,5214121444,4976781987,4750851467,4535830299,
      4331228922,4136569472,3951387646,3775234756,3607684996,3448334023,3296797642,3152710595,
      3015725438,2885511500,2761753919,2644152748,2532422123,2426289488,2325494879,2229790251,
      2138938854,2052714649,1970901763,1893293983,1819694277,1749914349,1683774222,1621101846,
      1561732733,1505509609,1452282091,1401906382,1354244985,1309166430,1266545022,1226260596,
      1188198291,1152248336,1118305842,1086270611,1056046951,1027543499,1000673058,975352435,
      951502289,929046988,907914467,888036096,869346552,851783693,835288442,819804667,
      805279075,791661101,778902802,766958758,755785969,745343763,735593696,726499464,
      718026812,710143443,702818936,696024657,689733680,683920704,678561974,673635205,
      669119507,664995311,661244298,657849332,654794395,652064523,649645748,647525043,
      645690273,644130145,642834164,641792593,640996411,640437278,640107501,640000000,
      640000000,640000000,640000000,640000000,640000000,640000000,640000000,640000000,
      640000000,640000000,640000000,640000000,640000000,640000000,640000000,640000000,
      640000000,640000000,640000000,640000000,640000000,640000000,640000000,640000000,
      640000000,640000000,640000000,640000000,640000000,640000000,640000000,640000000,
      640000000,640000000,640000000,640000000,640000000,640000000,640000000,640000000,
      640000000,640000000,640000000,640000000,640000000,640000000,640000000,640000000] : List ℕ)[i]?.getD 640000000

def check (b : Bool) (i : ℕ) : Bool :=
  let j := shift b i
  decide (i < start b) ||
    (decide (
      (10000000*i*33 + 32*i*coeff b (i+1))*32^i*33^j +
      (1000000000*lead b i*33^j + coeff (!b) j*32^j)*33^i*33 ≤
      33*i*coeff b i*32^i*33^j) &&
    (decide (180 < i) ||
      decide (33*coeff b i*32^i ≤ points b i*33^i*33 + 32*coeff b (i+1)*32^i)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem all_pos : (List.range 288).all (check false) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem all_neg : (List.range 288).all (check true) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked (b : Bool) (i : ℕ) (hi : i < 288) : check b i = true := by
  cases b
  · exact List.all_eq_true.mp all_pos i (List.mem_range.mpr hi)
  · exact List.all_eq_true.mp all_neg i (List.mem_range.mpr hi)

end SpectralChen.Resolvent
end

/- SpectralChen.Transfer.GlobalResolventData -/
section
noncomputable section
namespace SpectralChen.Resolvent

def cumulative (b : Bool) (i : ℕ) : ℝ :=
  coeff b i * r ^ i / 1000000000

private theorem step_cast {i u v w d j : ℕ} (hi : 0 < i)
    (h : (10000000*i*33 + 32*i*v)*32^i*33^j +
      (1000000000*d*33^j + w*32^j)*33^i*33 ≤ 33*i*u*32^i*33^j) :
    r ^ i / 100 + ((d : ℝ) + w*r^j/1000000000) / i ≤
      u*r^i/1000000000 - v*r^(i+1)/1000000000 := by
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  have h' : (10000000*(i:ℝ)*33 + 32*i*v)*32^i*33^j +
      (1000000000*(d:ℝ)*33^j + w*32^j)*33^i*33 ≤ 33*(i:ℝ)*u*32^i*33^j := by
    exact_mod_cast h
  unfold r
  rw [pow_succ,div_pow,div_pow]
  field_simp
  linarith only [h']

private theorem point_cast {i u v p : ℕ}
    (h : 33*u*32^i ≤ p*33^i*33 + 32*v*32^i) :
    u*r^i/1000000000 - v*r^(i+1)/1000000000 ≤ (p:ℝ)/1000000000 := by
  have h' : 33*(u:ℝ)*32^i ≤ (p:ℝ)*33^i*33 + 32*(v:ℝ)*32^i := by
    exact_mod_cast h
  unfold r
  rw [pow_succ,div_pow]
  field_simp
  linarith only [h']

private theorem geometric_tail (b : Bool) (i : ℕ) (hi : 288 ≤ i) :
    r ^ i / 100 + ((lead b i : ℝ) + cumulative (!b) (shift b i)) / i ≤
      weight cumulative b i := by
  have hj : shift b i = i-32 := by
    unfold shift
    cases b <;> simp [start] <;> omega
  have hd : lead b i = 0 := by cases b <;> simp [lead]; omega
  have ht (c : Bool) (k : ℕ) (hk : 256 ≤ k) :
      cumulative c k = 0.64 * r ^ k := by
    unfold cumulative
    rw [show coeff c k = 640000000 from ite_eq_left hk]
    push_cast
    ring
  have hratio : r ^ (i-32) ≤ 3 * r ^ i := by
    have hr : 1 ≤ 3 * r ^ 32 := by norm_num [r]
    have hr' := mul_le_mul_of_nonneg_left hr (pow_nonneg r_pos.le (i-32))
    rw [mul_one,mul_left_comm,←pow_add,Nat.sub_add_cancel (show 32 ≤ i by omega)] at hr'
    exact hr'
  rw [weight,hd,hj,ht _ i (by omega),ht _ (i+1) (by omega),ht _ (i-32) (by omega),
    Nat.cast_zero,zero_add,pow_succ]
  have hr : 0 ≤ r ^ i := pow_nonneg r_pos.le _
  have hi' : (288:ℝ) ≤ i := by exact_mod_cast hi
  have hdiv : 0.64 * r ^ (i-32) / (i:ℝ) ≤ 0.64 * (3 * r ^ i) / 288 :=
    div_le_div₀ (by positivity) (by linarith only [hratio]) (by norm_num) hi'
  rw [show r ^ i * r = r ^ i * (32 / 33) from rfl]
  linarith only [hr,hdiv]

theorem cumulative_majorant : Majorant cumulative where
  nonneg := by
    intro b i
    have := r_pos
    unfold cumulative
    positivity
  step := by
    intro b i hi
    by_cases h : i < 288
    · have hc := checked b i h
      simp only [check,decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true] at hc
      exact step_cast (by cases b <;> simp [start] at hi <;> omega)
        ((hc.resolve_left (not_lt_of_ge hi)).1)
    · exact geometric_tail _ _ (not_lt.mp h)

theorem Readings.at_grid {F : Bool → ℝ → ℝ} (h : Readings F) {b : Bool} {i : ℕ}
    (hi : start b ≤ i) (hi' : i ≤ 180) {s : ℝ} (hs : x i ≤ s) :
    F b s ≤ (points b i : ℝ)/1000000000 := by
  have hc := checked b i (by omega)
  simp only [check,decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true] at hc
  refine (h.decreasing b (x_mono hi) ((x_mono hi).trans hs) hs).trans
    ((h.bound cumulative_majorant hi).trans ?_)
  exact point_cast (((hc.resolve_left (not_lt_of_ge hi)).2).resolve_left (not_lt_of_ge hi'))

end SpectralChen.Resolvent

end
end

/- SpectralChen.Transfer.GlobalResolventStates -/
section
noncomputable section
namespace SpectralChen.Resolvent
open MeasureTheory Real Set

abbrev States := Finset (ℝ × ℝ)

def signed (b : Bool) (e : ℝ) := if b then -e else e

def values (S : States) (b : Bool) (s : ℝ) : Finset ℝ :=
  insert 0 ((S.filter fun p => s ≤ p.1).image fun p => signed b p.2)

def envelope (S : States) (b : Bool) (s : ℝ) : ℝ :=
  (values S b s).sup' ⟨0, Finset.mem_insert_self _ _⟩ id

variable {S : States} {b : Bool} {s t e y : ℝ}

theorem envelope_nonneg (S : States) (b : Bool) (s : ℝ) : 0 ≤ envelope S b s :=
  Finset.le_sup' id (Finset.mem_insert_self _ _)

theorem le_envelope (he : (t,e) ∈ S) (hs : s ≤ t) :
    signed b e ≤ envelope S b s := by
  apply Finset.le_sup' (b := signed b e) id
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(t,e),Finset.mem_filter.mpr ⟨he,hs⟩,rfl⟩)

theorem envelope_le (hy : 0 ≤ y)
    (h : ∀ t e, (t,e) ∈ S → s ≤ t → signed b e ≤ y) : envelope S b s ≤ y := by
  apply (Finset.sup'_le_iff _ _).mpr
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hy
  obtain ⟨⟨t,e⟩,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hp,ht⟩ := Finset.mem_filter.mp hp
  exact h t e hp ht

theorem envelope_decreasing (S : States) (b : Bool) : Antitone (envelope S b) := by
  intro s t hst
  exact envelope_le (envelope_nonneg _ _ _) fun _ _ he ht => le_envelope he (hst.trans ht)

theorem envelope_compact (S : States) : ∃ R : ℝ, ∀ b s, R ≤ s → envelope S b s = 0 := by
  obtain ⟨R,hR⟩ := (S.image Prod.fst).bddAbove
  refine ⟨R+1,fun b s hs => le_antisymm (envelope_le le_rfl ?_) (envelope_nonneg _ _ _)⟩
  intro t e he hst
  have ht : t ≤ R := hR (Finset.mem_image.mpr ⟨(t,e),he,rfl⟩)
  linarith

theorem envelope_integrable (S : States) (b : Bool) (s : ℝ) :
    IntegrableOn (envelope S b) (Ioi s) := by
  obtain ⟨R,hR⟩ := envelope_compact S
  have h₁ : IntegrableOn (envelope S b) (Icc s R) :=
    AntitoneOn.integrableOn_isCompact isCompact_Icc ((envelope_decreasing S b).antitoneOn _)
  have h₂ : IntegrableOn (envelope S b) (Ioi R) :=
    integrableOn_zero.congr_fun (fun t ht => (hR b t (le_of_lt ht)).symm) measurableSet_Ioi
  apply (h₁.union h₂).mono_set
  intro t ht
  rcases le_or_gt t R with h | h
  · exact Or.inl ⟨le_of_lt ht,h⟩
  · exact Or.inr h

def remaining (S : States) (b : Bool) (l s : ℝ) : ℝ :=
  max (l-s) 0 + tail (envelope S b) (max l s - 1)

theorem remaining_nonneg (S : States) (b : Bool) (l s : ℝ) :
    0 ≤ remaining S b l s := add_nonneg (le_max_right _ _) (setIntegral_nonneg measurableSet_Ioi
    (fun _ _ => envelope_nonneg _ _ _))

theorem remaining_step {l c : ℝ} (hst : s ≤ t)
    (hcap : s < l → c ≤ 1) (hshift : l ≤ t → c ≤ envelope S b (t-1)) :
    remaining S b l t + (t-s)*c ≤ remaining S b l s := by
  unfold remaining
  rcases lt_or_ge t l with ht | ht
  · rw [max_eq_left ht.le, max_eq_left (hst.trans ht.le),
      max_eq_left (sub_nonneg.mpr ht.le), max_eq_left (sub_nonneg.mpr (hst.trans ht.le))]
    linarith only [mul_le_mul_of_nonneg_left (hcap (hst.trans_lt ht)) (sub_nonneg.mpr hst)]
  have hlt : max l s - 1 ≤ t - 1 := sub_le_sub (max_le ht hst) le_rfl
  have hf := envelope_integrable S b (max l s - 1)
  have hg := hf.mono_set (show Ioc (max l s - 1) (t - 1) ⊆ Ioi (max l s - 1) from
    fun _ hx => hx.1)
  have hpart := setIntegral_mono_on
    (integrableOn_const (C := c) measure_Ioc_lt_top.ne) hg measurableSet_Ioc
    (fun u hu => (hshift ht).trans (envelope_decreasing S b hu.2))
  rw [setIntegral_const,volume_real_Ioc,max_eq_left (sub_nonneg.mpr hlt),smul_eq_mul] at hpart
  have hu : Ioc (max l s - 1) (t-1) ∪ Ioi (t-1) = Ioi (max l s - 1) := by
    rw [Ioc_union_Ioi (le_max_right _ _),min_eq_left hlt]
  rw [max_eq_right ht, max_eq_right (sub_nonpos.mpr ht)]
  unfold tail
  rw [← hu,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hg
    (hf.mono_set (Ioi_subset_Ioi hlt))]
  rcases lt_or_ge s l with hs | hs
  · rw [max_eq_left hs.le] at *
    rw [max_eq_left (sub_nonneg.mpr hs.le)]
    linarith only [hpart, mul_le_mul_of_nonneg_left (hcap hs) (sub_nonneg.mpr hs.le)]
  · rw [max_eq_right hs] at *
    rw [max_eq_right (sub_nonpos.mpr hs)]
    linarith only [hpart]

def cutoff (b : Bool) : ℝ := if b then 2 else 3

def base (s : ℝ) : ℝ := 0.01 * exp (-2*s)

def budget (S : States) (b : Bool) (s : ℝ) : ℝ :=
  s * base s + remaining S (!b) (cutoff b) s

theorem base_weight (hs : 1 ≤ s) (hst : s ≤ t) : t * base t ≤ s * base s := by
  have h : t ≤ s * exp (-2*s - (-2*t)) := by
    have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (-2*s - (-2*t)))
      (show 0 ≤ s by linarith)
    nlinarith only [h1,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hst),hst]
  rw [exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _)] at h
  unfold base
  linarith only [h]

def LocalSteps (S : States) : Prop :=
  ∀ s e, (s,e) ∈ S → 1 ≤ s →
    |e| ≤ base s ∨
      ∃ t a u c ρ : ℝ, (t,a) ∈ S ∧ s < t ∧ t-1 ≤ u ∧
        (c = 0 ∨ (u,c) ∈ S) ∧ -c ≤ 1 ∧ 0 ≤ ρ ∧
        (1+ρ)*(s*e) = t*a - (t-s)*c

private theorem cost_step (hs : x (start b) ≤ s) (hst : s ≤ t)
    {u c : ℝ} (hu : t-1 ≤ u) (hc : c = 0 ∨ (u,c) ∈ S) (hcap : -c ≤ 1) :
    budget S b t + (t-s)*signed (!b) c ≤ budget S b s := by
  have hbase : 1 ≤ s := by cases b <;> norm_num [x,start] at hs <;> linarith
  have h1 : s < cutoff b → signed (!b) c ≤ 1 := by
    cases b <;> norm_num [signed,cutoff,x,start] at * <;> intros <;> linarith
  have h2 : cutoff b ≤ t → signed (!b) c ≤ envelope S (!b) (t-1) := by
    intro _
    rcases hc with rfl | hc
    · simpa [signed] using envelope_nonneg S (!b) (t-1)
    · exact le_envelope hc hu
  unfold budget
  rw [add_assoc]
  exact add_le_add (base_weight hbase hst) (remaining_step hst h1 h2)

theorem LocalSteps.weighted (h : LocalSteps S) (he : (s,e) ∈ S)
    (hs : x (start b) ≤ s) : s * signed b e ≤ budget S b s := by
  classical
  let bad := S.filter fun p => x (start b) ≤ p.1 ∧ budget S b p.1 < p.1 * signed b p.2
  by_contra! hbad
  obtain ⟨⟨v,w⟩,hp,hm⟩ := bad.exists_max_image Prod.fst
    ⟨(s,e),Finset.mem_filter.mpr ⟨he,hs,hbad⟩⟩
  obtain ⟨hp,hv,hw⟩ := Finset.mem_filter.mp hp
  change x (start b) ≤ v at hv
  change budget S b v < v * signed b w at hw
  have hv1 : 1 ≤ v := by cases b <;> norm_num [x,start] at hv <;> linarith
  have hv0 : 0 ≤ v := by linarith
  have hrem := remaining_nonneg S (!b) (cutoff b) v
  rcases h v w hp hv1 with hw' | ⟨t,a,u,c,ρ,ha,ht,hu,hc,hcap,hρ,heq⟩
  · have hy : signed b w ≤ base v := by
      cases b <;> simp [signed] <;> linarith [abs_le.mp hw']
    exact (not_le.mpr hw) ((mul_le_mul_of_nonneg_left hy hv0).trans
      (le_add_of_nonneg_right hrem))
  have hold : t * signed b a ≤ budget S b t := by
    by_contra! hno
    exact (not_le.mpr ht) (hm (t,a) (Finset.mem_filter.mpr ⟨ha,hv.trans ht.le,hno⟩))
  have hpos : 0 ≤ v * signed b w :=
    le_trans (add_nonneg (mul_nonneg hv0 (show 0 ≤ base v by unfold base; positivity)) hrem) hw.le
  have hsign : (1+ρ)*(v*signed b w) = t*signed b a + (t-v)*signed (!b) c := by
    cases b <;> simp [signed] <;> linarith only [heq]
  have hcst := cost_step hv ht.le hu hc hcap
  linarith only [hw,hold,hsign,hcst,mul_nonneg hρ hpos]

theorem LocalSteps.envelope_bound (h : LocalSteps S) (hs : x (start b) ≤ s) :
    envelope S b s ≤ base s + remaining S (!b) (cutoff b) s / s := by
  have hs0 : 0 < s := by cases b <;> norm_num [x,start] at hs <;> linarith
  have hrem := remaining_nonneg S (!b) (cutoff b) s
  have hb : 0 ≤ base s := by unfold base; positivity
  apply envelope_le (add_nonneg hb (div_nonneg hrem hs0.le))
  intro t e he hst
  have hm : budget S b t ≤ budget S b s := by
    have hm' := cost_step (S := S) hs hst (u := t-1) le_rfl (c := 0) (Or.inl rfl)
      (by norm_num)
    simpa [signed] using hm'
  have hw := (h.weighted he (hs.trans hst)).trans hm
  rw [← mul_div_cancel_right₀ (base s) hs0.ne',← add_div,le_div_iff₀ hs0]
  by_cases hy : 0 ≤ signed b e
  · unfold budget at hw
    linarith only [hw,mul_le_mul_of_nonneg_left hst hy]
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hy) hs0.le)
      (add_nonneg (mul_nonneg hb hs0.le) hrem)

theorem LocalSteps.readings (h : LocalSteps S) : Readings (envelope S) where
  decreasing := fun b => (envelope_decreasing S b).antitoneOn _
  integrable := fun b => envelope_integrable S b _
  compact := envelope_compact S
  pos := by
    intro s hs
    have hx : x (start false) ≤ s := by norm_num [x,start]; exact hs
    have he : max 3 s - 1 = max 2 (s-1) := by
      rcases le_total s 3 with h | h
      · rw [max_eq_left h,max_eq_left (by linarith)]
        norm_num
      · rw [max_eq_right h,max_eq_right (by linarith)]
    simpa [base,remaining,cutoff,he] using h.envelope_bound hx
  neg := by
    intro s hs
    have hx : x (start true) ≤ s := by norm_num [x,start]; exact hs
    simpa [base,remaining,cutoff,max_eq_right hs,max_eq_right (sub_nonpos.mpr hs)]
      using h.envelope_bound hx

theorem LocalSteps.at_grid (h : LocalSteps S) (he : (s,e) ∈ S)
    {i : ℕ} (hi : start b ≤ i) (hi' : i ≤ 180) (hs : x i ≤ s) :
    signed b e ≤ (points b i : ℝ) / 1000000000 :=
  (le_envelope he le_rfl).trans (h.readings.at_grid hi hi' hs)

def state (key T v E : ℝ) : ℝ × ℝ :=
  (T / (key / v), E / (1.005 * v))

def Coordinates (key : ℝ) (S : States) : Prop := 0 < key ∧
  ∀ s e, (s,e) ∈ S → 1 ≤ s →
    |e| ≤ base s ∨
    ∃ T v g ρ p E A C : ℝ, 0 < v ∧ 0 < g ∧ g < 1 ∧ 0 ≤ ρ ∧
      (s,e) = state key T ((1-g)*v) E ∧ state key T v A ∈ S ∧
      (C = 0 ∨ state key (T-log p) v C ∈ S) ∧
      log p ≤ key / v ∧ -C ≤ 1.005*v ∧ (1+ρ)*E = A - g*C

theorem Coordinates.localSteps {key : ℝ} (h : Coordinates key S) : LocalSteps S := by
  intro s e he hs
  have hk := h.1
  rcases h.2 s e he hs with hb |
    ⟨T,v,g,ρ,p,E,A,C,hv,hg,hg',hρ,hstate,hA,hC,hlog,hcap,heq⟩
  · exact Or.inl hb
  right
  unfold state at *
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hstate
  have hV : 0 < 1-g := sub_pos.mpr hg'
  have hv' : 0 < key / v := by positivity
  have hT := (div_pos_iff_of_pos_right (by positivity : 0 < key / ((1-g)*v))).mp
    (lt_of_lt_of_le zero_lt_one hs)
  refine ⟨T / (key / v), A / (1.005 * v), (T-log p) / (key / v), C / (1.005 * v),
    ρ, hA, ?_, ?_, ?_, ?_, hρ, ?_⟩
  · apply div_lt_div_of_pos_left hT hv'
    apply div_lt_div_of_pos_left hk (by positivity)
    nlinarith only [mul_pos hg hv]
  · rw [sub_div]
    exact sub_le_sub_left ((div_le_one hv').mpr hlog) _
  · exact hC.imp (fun h0 => by rw [h0,zero_div]) id
  · rw [←neg_div]
    exact (div_le_one (by positivity)).mpr hcap
  · field_simp
    linarith only [heq]

theorem Coordinates.readings {key : ℝ} (h : Coordinates key S) : Readings (envelope S) :=
  h.localSteps.readings

end SpectralChen.Resolvent

end
end

/- SpectralChen.Transfer.GlobalResolventPrices -/
section
noncomputable section
namespace SpectralChen.Resolvent.Prices
open Finset

def num (j : ℕ) : ℕ := 17088 + 733*j

def edge (j : ℕ) : ℝ := (num j : ℝ) / 192000

theorem edge_left : edge 0 = 0.089 := by norm_num [edge,num]
theorem edge_right : edge 64 = 1/3 := by norm_num [edge,num]

theorem edge_pos (j : ℕ) : 0 < edge j := by unfold edge num; positivity

theorem edge_mono : StrictMono edge := by
  intro i j hij
  exact div_lt_div_of_pos_right (by exact_mod_cast (show num i < num j by unfold num; omega))
    (by norm_num)

def root (u : ℝ) : ℝ := (0.496-u)/(1.005*0.089)
def reflected : ℝ := 0.485/(0.19*1.005)

def idx (j : ℕ) : ℕ := 3200*(95232-num (j+1))/1717344

def cost (j : ℕ) : ℕ :=
  (200000000000 + 201*points false (idx j)) *
    (733000000000000+num j) / (400000000000000*num j) + 1

def test (j : ℕ) : Bool := decide
    (32 ≤ idx j ∧ idx j ≤ 180 ∧
      1717344*idx j + 3200*num (j+1) ≤ 3200*95232 ∧
      (200000000000+201*points false (idx j)) * (733000000000000+num j)
        ≤ cost j * (400000000000000*num j))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem certificate :
    (List.range 64).all test = true ∧
    ((List.range 64).map cost).sum = 797726086 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem sum_cost : ∑ j ∈ range 64, (cost j:ℝ)/1000000000 = 0.797726086 := by
  have e (k : ℕ) : ∑ j ∈ range k, cost j = ((List.range k).map cost).sum := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih, List.range_succ]; simp
  rw [← sum_div, ← Nat.cast_sum, e, certificate.2]
  norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem test_result (j : ℕ) (hj : j < 64) :
    32 ≤ idx j ∧ idx j ≤ 180 ∧ x (idx j) ≤ root (edge (j+1)) ∧
    (1+1.005*((points false (idx j):ℝ)/1000000000)) *
        (733/(num j:ℝ) + 1/1000000000000) / 2 ≤ (cost j:ℝ)/1000000000 := by
  have h := List.all_eq_true.mp certificate.1 j (List.mem_range.mpr hj)
  simp only [test,decide_eq_true_eq] at h
  obtain ⟨ha,hb,hc,hd⟩ := h
  refine ⟨ha,hb,?_,?_⟩
  · have hi : 1717344*(idx j:ℝ)+3200*num (j+1) ≤ 3200*95232 := by exact_mod_cast hc
    unfold root edge x
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith only [hi]
  · have hi : (200000000000+201*(points false (idx j):ℝ)) *
        (733000000000000+num j) ≤ (cost j:ℝ) * (400000000000000*num j) := by
      exact_mod_cast hd
    have hn : (0:ℝ) < num j := by unfold num; positivity
    field_simp
    linarith only [hi]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem log_ratio (j : ℕ) :
    Real.log (edge (j+1) / edge j) ≤ 733 / (num j:ℝ) := by
  apply (Real.log_le_sub_one_of_pos (div_pos (edge_pos _) (edge_pos _))).trans
  have hn : (0:ℝ) < num j := by unfold num; positivity
  have hn' : (num (j+1):ℝ) = num j + 733 := by unfold num; push_cast; ring
  unfold edge
  rw [hn']
  field_simp
  linarith

variable {F : Bool → ℝ → ℝ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem unmarked_bound (h : Readings F) :
    1.005 * F true (root 0) ≤ 0.000615613 := by
  have hp : points true 177 = 612550 := by decide +kernel
  have h' := h.at_grid (b:=true) (i:=177) (s:=root 0) (by decide)
    (by decide) (by norm_num [x,root])
  rw [hp] at h'
  norm_num at h'
  linarith only [h']

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem reflected_bound (h : Readings F) :
    0.134 * (1 + 1.005 * F false reflected) ≤ 0.192448 := by
  have hp : points false 81 = 434008401 := by decide +kernel
  have h' := h.at_grid (b:=false) (i:=81) (s:=reflected) (by decide)
    (by decide) (by norm_num [x,reflected])
  rw [hp] at h'
  norm_num at h'
  linarith only [h']

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem marked_bin (h : Readings F) {j : ℕ} (hj : j < 64) {w : ℝ} (hw : 0 ≤ w)
    (hw' : w ≤ Real.log (edge (j+1) / edge j) + 1/1000000000000) :
    (1+1.005*F false (root (edge (j+1)))) * w / 2 ≤ (cost j:ℝ)/1000000000 := by
  obtain ⟨ha,hb,hc,hd⟩ := test_result j hj
  have hq := h.at_grid (b:=false) ha hb hc
  apply le_trans _ hd
  refine div_le_div_of_nonneg_right (mul_le_mul ?_ ?_ hw (by positivity)) (by norm_num)
  · linarith only [hq]
  · exact hw'.trans (add_le_add_left (log_ratio j) _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem marked_bound (h : Readings F) (w : ℕ → ℝ)
    (hw : ∀ j < 64, 0 ≤ w j)
    (hw' : ∀ j < 64, w j ≤ Real.log (edge (j+1) / edge j) + 1/1000000000000) :
    ∑ j ∈ range 64, (1+1.005*F false (root (edge (j+1)))) * w j / 2 ≤ 0.797726086 := by
  rw [← sum_cost]
  exact sum_le_sum fun j hj =>
    marked_bin h (mem_range.mp hj) (hw j (mem_range.mp hj)) (hw' j (mem_range.mp hj))

end SpectralChen.Resolvent.Prices
end
end

/- SpectralChen.Samples.GlobalSignedStep -/
section
noncomputable section
namespace SpectralChen.SignedStep

section Measurement
variable {Ω : Type*} (hit : ℕ → Ω → ℝ) (g lam : ℕ → ℝ)

def reading (n p : ℕ) (u : Ω) : ℝ :=
  (1 + g p * lam n) * hit p u - g p * lam n

theorem on_hit {n p : ℕ} {u : Ω} (h : hit p u = 1) :
    reading hit g lam n p u = 1 := by simp [reading, h]

theorem on_miss {n p : ℕ} {u : Ω} (h : hit p u = 0) :
    reading hit g lam n p u = -(g p * lam n) := by simp [reading, h]

def packet (n : ℕ) (A : List ℕ) (u : Ω) : ℝ :=
  match A with
  | [] => 1
  | p :: tail => reading hit g lam n p u * packet (n+1) tail u

theorem packet_append (n : ℕ) (A : List ℕ) (p : ℕ) (u : Ω) :
    packet hit g lam n (A ++ [p]) u =
      packet hit g lam n A u * reading hit g lam (n + A.length) p u := by
  induction A generalizing n with
  | nil => simp [packet]
  | cons q A ih =>
    simp only [List.cons_append, packet, List.length_cons, ih]
    rw [show n + 1 + A.length = n + (A.length + 1) by omega, mul_assoc]

def measure (Δ : (Ω → ℝ) →ₗ[ℝ] ℝ) (s : ℝ) (B : Ω → ℝ) (A : List ℕ) : ℝ :=
  s * Δ (fun u => B u * packet hit g lam 1 A u)

def extend (B : Ω → ℝ) (p : ℕ) (u : Ω) : ℝ := B u * (1 - hit p u)

variable (Δ : (Ω → ℝ) →ₗ[ℝ] ℝ) (s : ℝ) (B : Ω → ℝ) (A : List ℕ) (p : ℕ)

theorem recurrence (hg : g p ≠ 0) :
    (1 + g p * lam (1 + A.length)) * measure hit g lam Δ s (extend hit B p) A =
      measure hit g lam Δ s B A -
        g p * measure hit g lam Δ (s / g p) B (A ++ [p]) := by
  have hfun :
      (1 + g p * lam (1 + A.length)) •
        (fun u => extend hit B p u * packet hit g lam 1 A u) =
      (fun u => B u * packet hit g lam 1 A u) -
        (fun u => B u * packet hit g lam 1 (A ++ [p]) u) := by
    funext u
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, packet_append, extend, reading]
    ring
  have h := congrArg Δ hfun
  rw [map_smul, smul_eq_mul, map_sub] at h
  unfold measure
  rw [mul_left_comm, h, mul_sub, ← mul_assoc (g p), mul_div_cancel₀ _ hg]

theorem inactive (hp : ∀ u, hit p u = 0) :
    measure hit g lam Δ s (extend hit B p) A = measure hit g lam Δ s B A := by
  have h : extend hit B p = B := by funext u; simp [extend, hp]
  rw [h]

end Measurement

theorem normalize {old child next g v ρ : ℝ} (hg : g < 1) (hv : 0 < v)
    (h : (1+ρ)*next = old - g*child) :
    (1+ρ)*(next / ((1-g)*v)) =
      old/v + g/(1-g)*(old/v - child/v) := by
  have h₁ := (sub_pos.mpr hg).ne'
  rw [← mul_div_assoc, h]
  field_simp
  ring

theorem prime_mass (p : ℝ) (hp : 2 < p) :
    (1/(p-1)) / (1 - 1/(p-1)) = 1/(p-2) := by
  have h₁ : p-1 ≠ 0 := by linarith
  have h₂ : p-2 ≠ 0 := by linarith
  have h₃ : 1 - 1/(p-1) ≠ 0 := (sub_pos.mpr
    ((div_lt_one (by linarith : 0 < p-1)).mpr (by linarith))).ne'
  apply (div_eq_div_iff h₃ h₂).mpr
  field_simp
  ring

abbrev Bounds := ℕ → ℝ × ℝ

def Valid (cap : ℝ) (P : Bounds) : Prop :=
  ∀ k, 0 ≤ (P k).1 ∧ 0 ≤ (P k).2 ∧ (P k).2 ≤ cap

def Encloses (P : ℝ × ℝ) (a : ℝ) : Prop := a ≤ P.1 ∧ -a ≤ P.2

def bump (x a b : ℝ) := a + x * (a + b)

def step (cap x : ℝ) (j : ℕ) (P : Bounds) : Bounds := fun k =>
  if j ≤ k then
    (bump x (P k).1 (P (k-j)).2, min cap (bump x (P k).2 (P (k-j)).1))
  else (bump x (P k).1 cap, cap)

variable {cap x y a b c d ρ old child next : ℝ} {j k : ℕ} {P Q : Bounds}

private theorem bump_inc (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ bump x a b := le_add_of_nonneg_right (mul_nonneg hx (add_nonneg ha hb))

private theorem bump_order (hx : 0 ≤ x) (hac : a ≤ c) (hbd : b ≤ d) :
    bump x a b ≤ bump x c d := add_le_add hac (mul_le_mul_of_nonneg_left (add_le_add hac hbd) hx)

private theorem upper (hx : 0 ≤ x) (hr : 0 ≤ ρ)
    (heq : (1+ρ)*next = old + x*(old-child))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ho : old ≤ a) (hc : -child ≤ b) :
    next ≤ bump x a b := by
  have h := bump_order hx ho hc
  by_contra! hlt
  have hn := ha.trans ((bump_inc hx ha hb).trans hlt.le)
  unfold bump at *
  linarith only [h, heq, hlt, mul_nonneg hr hn]

theorem propagate (hp : Valid cap P) (hx : 0 ≤ x) (hr : 0 ≤ ρ)
    (heq : (1+ρ)*next = old + x*(old-child))
    (ho : Encloses (P k) old)
    (hc : if j ≤ k then Encloses (P (k-j)) child else -child ≤ cap)
    (hcap : -next ≤ cap) : Encloses (step cap x j P k) next := by
  unfold step
  split
  · rename_i h
    rw [ite_eq_left h] at hc
    refine ⟨upper hx hr heq (hp k).1 (hp (k-j)).2.1 ho.1 hc.2, le_min hcap ?_⟩
    exact upper (old := -old) (child := -child) hx hr (by linarith only [heq])
      (hp k).2.1 (hp (k-j)).1 ho.2 (by simpa using hc.1)
  · rename_i h
    rw [ite_eq_right h] at hc
    exact ⟨upper hx hr heq (hp k).1 ((hp k).2.1.trans (hp k).2.2) ho.1 hc, hcap⟩

theorem propagate_inactive (hp : Valid cap P) (hx : 0 ≤ x)
    (ho : Encloses (P k) old) (heq : next = (1+x)*old) (hcap : -next ≤ cap) :
    Encloses (step cap x j P k) next := by
  refine propagate (child := 0) (ρ := 0) hp hx le_rfl (by rw [heq]; ring) ho ?_ hcap
  split
  · exact ⟨(hp _).1, by rw [neg_zero]; exact (hp _).2.1⟩
  · rw [neg_zero]
    exact (hp k).2.1.trans (hp k).2.2

theorem inflation (hp : Valid cap P) (hx : 0 ≤ x) : P ≤ step cap x j P := by
  intro k
  unfold step
  split
  · exact ⟨bump_inc hx (hp k).1 (hp (k-j)).2.1,
      le_min (hp k).2.2 (bump_inc hx (hp k).2.1 (hp (k-j)).1)⟩
  · exact ⟨bump_inc hx (hp k).1 ((hp k).2.1.trans (hp k).2.2), (hp k).2.2⟩

theorem valid_step (hp : Valid cap P) (hx : 0 ≤ x) : Valid cap (step cap x j P) := by
  intro k
  have h := inflation (j := j) hp hx k
  refine ⟨(hp k).1.trans h.1, (hp k).2.1.trans h.2, ?_⟩
  unfold step
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem step_mono (hx : 0 ≤ x) (h : P ≤ Q) : step cap x j P ≤ step cap x j Q := by
  intro k
  unfold step
  split
  · exact ⟨bump_order hx (h k).1 (h (k-j)).2,
      min_le_min le_rfl (bump_order hx (h k).2 (h (k-j)).1)⟩
  · exact ⟨bump_order hx (h k).1 le_rfl, le_rfl⟩

private theorem bump_mass (h : x ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    bump x a b ≤ bump y a b := add_le_add le_rfl (mul_le_mul_of_nonneg_right h (add_nonneg ha hb))

theorem mass_mono (hp : Valid cap P) (h : x ≤ y) : step cap x j P ≤ step cap y j P := by
  intro k
  unfold step
  split
  · exact ⟨bump_mass h (hp k).1 (hp (k-j)).2.1,
      min_le_min le_rfl (bump_mass h (hp k).2.1 (hp (k-j)).1)⟩
  · exact ⟨bump_mass h (hp k).1 ((hp k).2.1.trans (hp k).2.2), le_rfl⟩

private theorem indices (hp : Valid cap P) (ha : Antitone P) (hx : 0 ≤ x)
    {i l : ℕ} (hij : i ≤ j) (hkl : k ≤ l) :
    step cap x i P l ≤ step cap x j P k := by
  have h := ha hkl
  unfold step
  by_cases hj : j ≤ k
  · rw [ite_eq_left (hij.trans (hj.trans hkl)), ite_eq_left hj]
    have hd := ha (show k-j ≤ l-i by omega)
    exact ⟨bump_order hx h.1 hd.2, min_le_min le_rfl (bump_order hx h.2 hd.1)⟩
  rw [ite_eq_right hj]
  split
  · exact ⟨bump_order hx h.1 (hp _).2.2, min_le_left _ _⟩
  · exact ⟨bump_order hx h.1 le_rfl, le_rfl⟩

theorem capacity_antitone (hp : Valid cap P) (ha : Antitone P) (hx : 0 ≤ x) :
    Antitone (step cap x j P) :=
  fun _ _ h => indices hp ha hx le_rfl h

theorem shift_mono (hp : Valid cap P) (ha : Antitone P) (hx : 0 ≤ x)
    {i : ℕ} (hij : i ≤ j) : step cap x i P ≤ step cap x j P :=
  fun _ => indices hp ha hx hij le_rfl

private theorem split_upper (hy : 0 ≤ y) (h : bump x a b ≤ c)
    (hac : a ≤ c) (hbd : b ≤ d) : bump (x+y) a b ≤ bump y c d := by
  have hz := mul_le_mul_of_nonneg_left (add_le_add hac hbd) hy
  unfold bump at *
  linarith only [h, hz]

private theorem split_lower (hy : 0 ≤ y) (h : min cap (bump x a b) ≤ c)
    (hac : a ≤ c) (hbd : b ≤ d) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    min cap (bump (x+y) a b) ≤ min cap (bump y c d) := by
  refine le_min (min_le_left _ _) ?_
  rcases le_total cap (bump x a b) with h₁ | h₁
  · rw [min_eq_left h₁] at h
    exact (min_le_left _ _).trans (h.trans (bump_inc hy hc hd))
  · rw [min_eq_right h₁] at h
    exact (min_le_right _ _).trans (split_upper hy h hac hbd)

theorem split_step (hp : Valid cap P) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    step cap (x+y) j P ≤ step cap y j (step cap x j P) := by
  intro k
  let R := step cap x j P
  have hi : P ≤ R := inflation hp hx
  have hv : Valid cap R := valid_step hp hx
  change step cap (x+y) j P k ≤ step cap y j R k
  unfold step
  split
  · rename_i h
    have hr : R k = (bump x (P k).1 (P (k-j)).2, min cap (bump x (P k).2 (P (k-j)).1)) :=
      ite_eq_left h
    refine ⟨split_upper hy ?_ (hi k).1 (hi (k-j)).2,
      split_lower hy ?_ (hi k).2 (hi (k-j)).1 (hv k).2.1 (hv (k-j)).1⟩
    · rw [hr]
    · rw [hr]
  · rename_i h
    have hr : R k = (bump x (P k).1 cap, cap) := ite_eq_right h
    exact ⟨split_upper hy (by rw [hr]) (hi k).1 le_rfl, le_rfl⟩

theorem measured_step {Ω : Type*} (hit : ℕ → Ω → ℝ) (g lam : ℕ → ℝ)
    (Δ : (Ω → ℝ) →ₗ[ℝ] ℝ) (s : ℝ) (B : Ω → ℝ) (A : List ℕ) (p : ℕ)
    {v : ℝ} (hv : 0 < v) (hg : 0 < g p) (hg' : g p < 1) (hl : 0 ≤ lam (1 + A.length))
    (hp : Valid cap P) (ho : Encloses (P k) (measure hit g lam Δ s B A / v))
    (hc : if j ≤ k then Encloses (P (k-j))
            (measure hit g lam Δ (s / g p) B (A ++ [p]) / v)
          else -(measure hit g lam Δ (s / g p) B (A ++ [p]) / v) ≤ cap)
    (hcap : -(measure hit g lam Δ s (extend hit B p) A / ((1-g p)*v)) ≤ cap) :
    Encloses (step cap (g p/(1-g p)) j P k)
      (measure hit g lam Δ s (extend hit B p) A / ((1-g p)*v)) :=
  propagate hp (div_nonneg hg.le (sub_nonneg.mpr hg'.le)) (mul_nonneg hg.le hl)
    (normalize hg' hv (recurrence hit g lam Δ s B A p hg.ne')) ho hc hcap

theorem capacity_shift {m p h t : ℝ} (hm : 0 < m) (hp : 0 < p)
    (hj : Real.log p ≤ j*h) (hk : k*h ≤ t - Real.log m) (hjk : j ≤ k) :
    ((k-j : ℕ) : ℝ)*h ≤ t - Real.log (m*p) := by
  rw [Nat.cast_sub hjk, Real.log_mul hm.ne' hp.ne']
  linarith only [hj, hk]

end SpectralChen.SignedStep
end
end

/- SpectralChen.Transfer.GlobalResolventSample -/
section
noncomputable section
namespace SpectralChen.Resolvent
open Real
open SpectralChen.SignedStep

abbrev Outcome := ℕ → ℝ
abbrev Average := (Outcome → ℝ) →ₗ[ℝ] ℝ

def residue (N n p : ℕ) : ℝ := if n  %  p = N  %  p then 1 else 0

def weightedRows {α : Type*} (N : ℕ) (rows : Finset α) (n : α → ℕ)
    (w : α → ℝ) : Average where
  toFun f := ∑ a ∈ rows, w a * f (residue N (n a))
  map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c f
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _

def g (p : ℕ) : ℝ := 1 / (p - 1 : ℝ)

def hit (N p : ℕ) (ω : Outcome) : ℝ := if p ∣ N then 0 else ω p

def prefixMask (N : ℕ) : List ℕ → Outcome → ℝ
  | [] => fun _ => 1
  | p::I => extend (hit N) (prefixMask N I) p

def v : List ℕ → ℝ
  | [] => 1
  | p::I => (1-g p)*v I

def seven : List ℕ := [19,17,13,11,7,5,3]

theorem v_seven : v seven = 935/4096 := by norm_num [seven,v,g]

theorem g_pos {p : ℕ} (hp : 3 ≤ p) : 0 < g p ∧ g p < 1 := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  unfold g
  exact ⟨div_pos one_pos (by linarith),(div_lt_one (by linarith : (0:ℝ) < p-1)).mpr
    (by linarith)⟩

theorem v_pos {I : List ℕ} (hi : ∀ p ∈ I, 3 ≤ p) : 0 < v (I ++ seven) := by
  induction I with
  | nil => rw [List.nil_append,v_seven]; norm_num
  | cons p I ih =>
    rw [List.cons_append,v]
    exact mul_pos (sub_pos.mpr (g_pos (hi p (List.mem_cons_self ..))).2)
      (ih fun q hq => hi q (List.mem_cons_of_mem _ hq))

structure Sample where
  N : ℕ
  Q : ℕ
  reflected : Bool
  key : ℝ
  C : ℝ
  μ : Average
  μ₀ : Average
  primes : List ℕ

namespace Sample
variable (D : Sample)

def L := log D.N

def M : ℝ := if D.reflected then 0.2814 else 1

def lam (j : ℕ) : ℝ := 1 / (2^j * 1000 * D.L^2)

def radius : ℝ := (if D.reflected then 0.19 else 0.089) * D.L

def horizon : ℝ := (if D.reflected then 0.485 else 0.496) * D.L

def logProduct (A : List ℕ) := log D.Q + (A.map (fun p => log p)).sum

def time (A : List ℕ) := D.horizon - D.logProduct A

def factor (A : List ℕ) : ℝ :=
  (D.Q.totient : ℝ) / (D.C * D.M) * (A.map (fun p => (p:ℝ)-1)).prod

def E (I A : List ℕ) :=
  SignedStep.measure (hit D.N) g D.lam (D.μ - D.μ₀) (D.factor A)
    (prefixMask D.N (I ++ seven)) A

def node (I A : List ℕ) := state D.key (D.time A) (v (I ++ seven)) (D.E I A)

theorem time_append (A : List ℕ) (p : ℕ) :
    D.time (A ++ [p]) = D.time A - log p := by simp [time,logProduct]; ring

theorem factor_append (A : List ℕ) (p : ℕ) :
    D.factor (A ++ [p]) = D.factor A / g p := by
  simp [factor,g,mul_assoc]

theorem transition (I A : List ℕ) (p : ℕ) (hp : 3 ≤ p) :
    (1+g p * D.lam (1+A.length)) * D.E (p::I) A =
      D.E I A - g p * D.E I (A ++ [p]) := by
  simp only [E,List.cons_append,prefixMask,factor_append]
  exact recurrence _ _ _ _ _ _ _ _ (g_pos hp).1.ne'

theorem forced (I A : List ℕ) (p : ℕ) (hp : p ∣ D.N) :
    D.E (p::I) A = D.E I A := by
  simp only [E,List.cons_append,prefixMask]
  exact inactive _ _ _ _ _ _ _ _ (fun _ => ite_eq_left hp)

structure Estimates : Prop where
  positive : 0 < D.key
  odd : ∀ p ∈ D.primes, 3 ≤ p
  scale : ∀ (J : List ℕ) (p : ℕ) (I : List ℕ), D.primes = J ++ p :: I →
    log p ≤ D.key / v (I ++ seven) ∧ log p ≤ D.radius
  lattice : ∀ J I A, D.primes = J ++ I → A.Sublist J → (∀ p ∈ A, ¬ p ∣ D.N) →
    D.logProduct A ≤ D.horizon + D.radius → -D.E I A ≤ 1.005 * v (I ++ seven)
  spectrum : ∀ A, A.Sublist D.primes → (∀ p ∈ A, ¬ p ∣ D.N) →
    1 ≤ (D.node [] A).1 → |(D.node [] A).2| ≤ base (D.node [] A).1

def tree (D : Sample) : List ℕ → List ℕ → States
  | [], A => {D.node [] A}
  | p::I, A => insert (D.node (p::I) A) (tree D I A ∪
      if p ∣ D.N then ∅ else tree D I (A ++ [p]))

theorem node_mem (I A : List ℕ) : D.node I A ∈ D.tree I A := by
  cases I <;> simp only [tree] <;> simp

end Sample

theorem Coordinates.inherit_step {S T : States} {key : ℝ} (h : Coordinates key S) (hst : S ⊆ T)
    {s e : ℝ} (he : (s,e) ∈ S) (hs : 1 ≤ s) :
    |e| ≤ base s ∨
    ∃ t v g ρ p E A C : ℝ, 0 < v ∧ 0 < g ∧ g < 1 ∧ 0 ≤ ρ ∧
      (s,e) = state key t ((1-g)*v) E ∧ state key t v A ∈ T ∧
      (C = 0 ∨ state key (t-log p) v C ∈ T) ∧
      log p ≤ key / v ∧ -C ≤ 1.005*v ∧ (1+ρ)*E = A - g*C := by
  rcases h.2 s e he hs with hb | ⟨t,v,g,ρ,p,E,A,C,hv,hg,hg',hρ,h1,h2,h3,h4⟩
  · exact Or.inl hb
  exact Or.inr ⟨t,v,g,ρ,p,E,A,C,hv,hg,hg',hρ,h1,hst h2,h3.imp id (fun h => hst h),h4⟩

namespace Sample
variable {D : Sample}

theorem Estimates.coordinates (h : Estimates D) (I J A : List ℕ)
    (hIJ : D.primes = J ++ I) (hA : A.Sublist J) (ha : ∀ p ∈ A, ¬ p ∣ D.N) :
    Coordinates D.key (D.tree I A) := by
  induction I generalizing J A with
  | nil =>
    refine ⟨h.positive, ?_⟩
    intro s e he hs
    have hn : (s,e) = D.node [] A := by simpa [tree] using he
    have hsub : A.Sublist D.primes := by simpa [hIJ] using hA
    have hspec := h.spectrum A hsub ha
    rw [← hn] at hspec
    exact Or.inl (hspec hs)
  | cons p I ih =>
    have hij : D.primes = (J ++ [p]) ++ I := by simp [hIJ]
    have hp := h.odd p (by simp [hIJ])
    have hv : 0 < v (I ++ seven) := v_pos fun q hq => h.odd q
      (by simp [hij,hq])
    have hg := g_pos hp
    have hf := h.scale J p I hIJ
    have hA' := hA.append_right [p]
    have hi : D.tree I A ⊆ D.tree (p::I) A := by
      intro w hw
      rw [tree]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)
    have hc (hnd : ¬p ∣ D.N) : D.tree I (A ++ [p]) ⊆ D.tree (p::I) A := by
      intro w hw
      rw [tree,ite_eq_right hnd]
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)
    have ha' (hnd : ¬p ∣ D.N) : ∀ q ∈ A ++ [p], ¬ q ∣ D.N := by
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact ha q hq
      · simpa only [List.mem_singleton.mp hq] using hnd
    refine ⟨h.positive, ?_⟩
    intro s e he hs
    rw [tree,Finset.mem_insert,Finset.mem_union] at he
    rcases he with hn | ho | hu
    · have hm := hi (D.node_mem I A)
      have hstate : (s,e) = state D.key (D.time A) ((1-g p)*v (I ++ seven))
          (D.E (p::I) A) := hn
      right
      by_cases hd : p ∣ D.N
      · refine ⟨D.time A,v (I ++ seven),g p,0,p,D.E (p::I) A,D.E I A,0,hv,hg.1,hg.2,
          le_rfl,hstate,hm,Or.inl rfl,hf.1,?_,?_⟩
        · rw [neg_zero]; positivity
        · simp [D.forced I A p hd]
      have htime : 0 < D.time A := by
        have hst := congrArg Prod.fst hstate
        change s = D.time A / (D.key / ((1-g p)*v (I ++ seven))) at hst
        rw [hst] at hs
        have hk := h.positive
        have hV := sub_pos.mpr hg.2
        exact (div_pos_iff_of_pos_right (by positivity)).mp (lt_of_lt_of_le zero_lt_one hs)
      have hl : D.logProduct (A ++ [p]) ≤ D.horizon + D.radius := by
        have ht := D.time_append A p
        unfold time at *
        linarith only [ht,htime,hf.2]
      have hcap := h.lattice _ _ _ hij hA' (ha' hd) hl
      have hρ : 0 ≤ g p * D.lam (1 + A.length) := by
        apply mul_nonneg hg.1.le
        unfold lam
        positivity
      refine ⟨D.time A,v (I ++ seven),g p,g p * D.lam (1+A.length),p,
        D.E (p::I) A,D.E I A,D.E I (A ++ [p]),hv,hg.1,hg.2,hρ,hstate,hm,
        Or.inr ?_,hf.1,hcap,D.transition I A p hp⟩
      rw [← D.time_append]
      exact hc hd (D.node_mem I (A ++ [p]))
    · have hsub := hA.trans (List.sublist_append_left J [p])
      exact (ih _ _ hij hsub ha).inherit_step hi ho hs
    · split at hu
      · simp at hu
      · rename_i hd
        exact (ih _ _ hij hA' (ha' hd)).inherit_step (hc hd) hu hs

theorem Estimates.readings (h : Estimates D) :
    Readings (envelope (D.tree D.primes [])) :=
  (h.coordinates D.primes [] [] (by simp) (by simp) (by simp)).readings

theorem Estimates.root (h : Estimates D) {b : Bool} {i : ℕ}
    (hi : start b ≤ i) (hi' : i ≤ 180) (hs : x i ≤ (D.node D.primes []).1) :
    signed b (D.node D.primes []).2 ≤ (points b i : ℝ) / 1000000000 :=
  (le_envelope (D.node_mem D.primes []) le_rfl).trans (h.readings.at_grid hi hi' hs)

end Sample
end SpectralChen.Resolvent

end
end
