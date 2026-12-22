import Conjectures.Goldbach.ZwsAllSpectral.PartA01
import Conjectures.Goldbach.ZwsAllSpectral.PartB01

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- LoghatPriceTable -/
section
namespace ChenLoghat.Prices
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 90000 in
def primes : List Term := [
  ⟨11,2,944976,1000000000,143633000320⟩,
  ⟨13,2,978386,833333334,149757721520⟩,
  ⟨17,2,1032039,625000000,159593389480⟩,
  ⟨19,2,1054284,555555556,163671342880⟩,
  ⟨23,2,1092495,454545455,170676183400⟩,
  ⟨29,2,1138856,357142858,179175081920⟩,
  ⟨31,2,1152194,333333334,181620204080⟩,
  ⟨37,2,1187580,277777778,188107165600⟩,
  ⟨41,2,1208111,250000000,191870908520⟩,
  ⟨43,2,1217637,238095239,193617214840⟩,
  ⟨47,2,1235426,217391305,196878294320⟩,
  ⟨53,2,1259455,192307693,201283290600⟩,
  ⟨59,2,1280904,172413794,205215321280⟩,
  ⟨61,2,1287571,166666667,206437515720⟩,
  ⟨67,2,1306335,151515152,209877332200⟩,
  ⟨71,2,1317933,142857143,212003477560⟩,
  ⟨73,2,1323488,138888889,213021820160⟩,
  ⟨79,2,1339286,128205129,215917909520⟩,
  ⟨83,2,1349165,121951220,217728927800⟩,
  ⟨89,2,1363124,113636364,220287891680⟩,
  ⟨97,2,1380339,104166667,223443745480⟩,
  ⟨101,2,1388421,100000000,224925337720⟩,
  ⟨103,2,1392342,98039216,225644135440⟩,
  ⟨107,2,1399962,94339623,227041033840⟩,
  ⟨109,2,1403666,92592593,227720051120⟩,
  ⟨113,2,1410874,89285715,229041421680⟩,
  ⟨127,2,1434234,79365080,233323776880⟩,
  ⟨131,2,1440436,76923077,234460727520⟩,
  ⟨137,1,1254802,88235295,120258181584⟩,
  ⟨139,1,1257700,86956522,120576938400⟩,
  ⟨149,1,1271595,81081082,122105277240⟩,
  ⟨151,1,1274261,80000000,122398515912⟩,
  ⟨157,1,1282055,76923077,123255793560⟩,
  ⟨163,1,1289556,74074075,124080843552⟩,
  ⟨167,1,1294404,72289157,124614084768⟩,
  ⟨173,1,1301464,69767442,125390628288⟩,
  ⟨179,1,1308283,67415731,126140663736⟩,
  ⟨181,1,1310505,66666667,126385065960⟩,
  ⟨191,1,1321260,63157895,127568029920⟩,
  ⟨193,1,1323344,62500000,127797253248⟩,
  ⟨197,1,1327446,61224490,128248440432⟩,
  ⟨199,1,1329466,60606061,128470624272⟩,
  ⟨211,1,1341177,57142858,129758740584⟩,
  ⟨223,1,1352240,54054055,130975582080⟩,
  ⟨227,1,1355796,53097346,131366713632⟩,
  ⟨229,1,1357550,52631579,131559639600⟩,
  ⟨233,1,1361013,51724138,131940541896⟩,
  ⟨239,1,1366098,50420169,132499851216⟩,
  ⟨241,1,1367765,50000000,132683207880⟩,
  ⟨251,1,1375896,48000000,133577552832⟩,
  ⟨257,1,1380621,46875000,134097265032⟩,
  ⟨263,1,1385236,45801527,134604878112⟩,
  ⟨269,1,1389748,44776120,135101162016⟩,
  ⟨271,1,1391229,44444445,135264060168⟩,
  ⟨277,1,1395609,43478261,135745825128⟩,
  ⟨281,1,1398476,42857143,136061172192⟩,
  ⟨283,1,1399895,42553192,136217250840⟩,
  ⟨293,1,1406840,41095891,136981145280⟩,
  ⟨307,1,1416175,39215687,138007920600⟩,
  ⟨311,1,1418764,38709678,138292689888⟩,
  ⟨313,1,1420046,38461539,138433699632⟩,
  ⟨317,1,1422586,37974684,138713079312⟩,
  ⟨331,1,1431229,36363637,139663740168⟩,
  ⟨337,1,1434822,35714286,140058941424⟩,
  ⟨347,1,1440670,34682081,140702174640⟩,
  ⟨349,1,1441820,34482759,140828665440⟩,
  ⟨353,1,1444099,34090910,141079337208⟩,
  ⟨359,1,1447470,33519554,141450120240⟩,
  ⟨367,1,1451878,32786886,141934964976⟩,
  ⟨373,1,1455121,32258065,142291669032⟩,
  ⟨379,1,1458313,31746032,142642763496⟩,
  ⟨383,1,1460413,31413613,142873746696⟩,
  ⟨389,1,1463521,30927836,143215601832⟩,
  ⟨397,1,1467593,30303031,143663489256⟩,
  ⟨401,1,1469598,30000000,143884023216⟩,
  ⟨409,1,1473549,29411765,144318601608⟩,
  ⟨419,1,1478380,28708134,144849972960⟩,
  ⟨421,1,1479332,28571429,144954685344⟩,
  ⟨431,1,1484027,27906977,145471097784⟩,
  ⟨433,1,1484953,27777778,145572950376⟩,
  ⟨439,1,1487705,27397261,145875648360⟩,
  ⟨443,1,1489519,27149322,146075173848⟩,
  ⟨449,1,1492210,26785715,146371162320⟩,
  ⟨457,1,1495742,26315790,146759654064⟩,
  ⟨461,1,1497485,26086957,146951370120⟩,
  ⟨463,1,1498351,25974026,147046623192⟩,
  ⟨467,1,1500071,25751073,147235809432⟩,
  ⟨479,1,1505146,25104603,147794018832⟩,
  ⟨487,1,1508458,24691359,148158312336⟩,
  ⟨491,1,1510094,24489796,148338259248⟩,
  ⟨499,1,1513327,24096386,148693863384⟩,
  ⟨503,1,1514924,23904383,148869520608⟩,
  ⟨509,0,1356351,31496063,87618506128⟩,
  ⟨521,0,1361012,30769231,87960287936⟩,
  ⟨523,0,1361778,30651341,88016457184⟩,
  ⟨541,0,1368546,29629630,88512741088⟩,
  ⟨547,0,1370751,29304030,88674429328⟩,
  ⟨557,0,1374375,28776979,88940170000⟩,
  ⟨563,0,1376518,28469751,89097311904⟩,
  ⟨569,0,1378638,28169015,89252767264⟩,
  ⟨571,0,1379340,28070176,89304243520⟩,
  ⟨577,0,1381430,27777778,89457499040⟩,
  ⟨587,0,1384867,27303755,89709527376⟩,
  ⟨593,0,1386901,27027028,89858676528⟩,
  ⟨599,0,1388914,26755853,90006285792⟩,
  ⟨601,0,1389581,26666667,90055195568⟩,
  ⟨607,0,1391567,26402641,90200824976⟩,
  ⟨613,0,1393535,26143791,90345134480⟩,
  ⟨617,0,1394836,25974026,90440534208⟩,
  ⟨619,0,1395483,25889968,90487977424⟩,
  ⟨631,0,1399323,25396826,90769556944⟩,
  ⟨641,0,1402468,25000000,91000173504⟩,
  ⟨643,0,1403091,24922119,91045856848⟩,
  ⟨647,0,1404331,24767802,91136783568⟩,
  ⟨653,0,1406177,24539878,91272147056⟩,
  ⟨659,0,1408006,24316110,91406263968⟩,
  ⟨661,0,1408612,24242425,91450700736⟩,
  ⟨673,0,1412211,23809524,91714608208⟩,
  ⟨677,0,1413396,23668640,91801501888⟩,
  ⟨683,0,1415161,23460411,91930925808⟩,
  ⟨691,0,1417490,23188406,92101706720⟩,
  ⟨701,0,1420363,22857143,92312378064⟩,
  ⟨709,0,1422633,22598871,92478832624⟩,
  ⟨719,0,1425434,22284123,92684224352⟩,
  ⟨727,0,1427647,22038568,92846499216⟩,
  ⟨733,0,1429291,21857924,92967050448⟩,
  ⟨739,0,1430921,21680217,93086575088⟩,
  ⟨743,0,1432001,21563343,93165769328⟩,
  ⟨751,0,1434143,21333334,93322837904⟩,
  ⟨757,0,1435734,21164022,93439502752⟩,
  ⟨761,0,1436788,21052632,93516790464⟩,
  ⟨769,0,1438880,20833334,93670192640⟩,
  ⟨773,0,1439918,20725389,93746307104⟩,
  ⟨787,0,1443507,20356235,94009481296⟩,
  ⟨797,0,1446033,20100503,94194707824⟩,
  ⟨809,0,1449022,19801981,94413885216⟩,
  ⟨811,0,1449515,19753087,94450035920⟩,
  ⟨821,0,1451966,19512196,94629762848⟩,
  ⟨823,0,1452453,19464721,94665473584⟩,
  ⟨827,0,1453423,19370461,94736601744⟩,
  ⟨829,0,1453906,19323672,94772019168⟩,
  ⟨839,0,1456304,19093079,94947859712⟩,
  ⟨853,0,1459614,18779343,95190575392⟩,
  ⟨857,0,1460549,18691589,95259137072⟩,
  ⟨859,0,1461016,18648019,95293381248⟩,
  ⟨863,0,1461945,18561485,95361502960⟩,
  ⟨877,0,1465163,18264841,95597472464⟩,
  ⟨881,0,1466073,18181819,95664200944⟩,
  ⟨883,0,1466527,18140590,95697491856⟩,
  ⟨887,0,1467431,18058691,95763780368⟩,
  ⟨907,0,1471890,17660045,96090749920⟩]
private theorem combine_all_checks {α : Type} {xs : List α} {p : α → Bool}
    (n : ℕ) (a : (xs.take n).all p = true) (b : (xs.drop n).all p = true) :
    xs.all p = true := by
  have h : (xs.take n ++ xs.drop n).all p = true := by rw [List.all_append, a, b]; decide
  rw [List.take_append_drop] at h
  exact h
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 90000 in
private theorem price_table_affine0 : (primes.take 19).all (fun t => t.valid false) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 90000 in
private theorem price_table_affine1 : ((primes.drop 19).take 19).all (fun t => t.valid false) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 90000 in
private theorem price_table_affine2 : (((primes.drop 19).drop 19).take 19).all (fun t => t.valid false) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 90000 in
private theorem price_table_affine3 : ((((primes.drop 19).drop 19).drop 19).take 19).all (fun t => t.valid false) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 90000 in
private theorem price_table_affine4 : (((((primes.drop 19).drop 19).drop 19).drop 19).take 19).all (fun t => t.valid false) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 90000 in
private theorem price_table_affine5 : ((((((primes.drop 19).drop 19).drop 19).drop 19).drop 19).take 19).all (fun t => t.valid false) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 90000 in
private theorem price_table_affine6 : (((((((primes.drop 19).drop 19).drop 19).drop 19).drop 19).drop 19).take 19).all (fun t => t.valid false) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 90000 in
private theorem price_table_affine7 : (((((((primes.drop 19).drop 19).drop 19).drop 19).drop 19).drop 19).drop 19).all (fun t => t.valid false) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 90000 in
private theorem price_table_affine : primes.all (fun t => t.valid false) = true := by
  refine combine_all_checks 19 price_table_affine0 ?_
  refine combine_all_checks 19 price_table_affine1 ?_
  refine combine_all_checks 19 price_table_affine2 ?_
  refine combine_all_checks 19 price_table_affine3 ?_
  refine combine_all_checks 19 price_table_affine4 ?_
  refine combine_all_checks 19 price_table_affine5 ?_
  refine combine_all_checks 19 price_table_affine6 ?_
  exact price_table_affine7
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 90000 in
private theorem price_table_cover0 : ((List.range 910).take 115).all (covers primes) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 90000 in
private theorem price_table_cover1 : (((List.range 910).drop 115).take 115).all (covers primes) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 90000 in
private theorem price_table_cover2 : ((((List.range 910).drop 115).drop 115).take 115).all (covers primes) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 90000 in
private theorem price_table_cover3 : (((((List.range 910).drop 115).drop 115).drop 115).take 115).all (covers primes) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 90000 in
private theorem price_table_cover4 : ((((((List.range 910).drop 115).drop 115).drop 115).drop 115).take 115).all (covers primes) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 90000 in
private theorem price_table_cover5 : (((((((List.range 910).drop 115).drop 115).drop 115).drop 115).drop 115).take 115).all (covers primes) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 90000 in
private theorem price_table_cover6 : ((((((((List.range 910).drop 115).drop 115).drop 115).drop 115).drop 115).drop 115).take 115).all (covers primes) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 90000 in
private theorem price_table_cover7 : ((((((((List.range 910).drop 115).drop 115).drop 115).drop 115).drop 115).drop 115).drop 115).all (covers primes) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 90000 in
private theorem price_table_cover : (List.range 910).all (covers primes) = true := by
  refine combine_all_checks 115 price_table_cover0 ?_
  refine combine_all_checks 115 price_table_cover1 ?_
  refine combine_all_checks 115 price_table_cover2 ?_
  refine combine_all_checks 115 price_table_cover3 ?_
  refine combine_all_checks 115 price_table_cover4 ?_
  refine combine_all_checks 115 price_table_cover5 ?_
  refine combine_all_checks 115 price_table_cover6 ?_
  exact price_table_cover7
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 90000 in
theorem primes_ok : check primes false 910 11392292252 19864316377824 = true := by
  rw [check, price_table_affine, price_table_cover]
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 90000 in
def squares : List Term := [
  ⟨11,2,1424555,90909091,231549422600⟩,
  ⟨13,1,1296785,76923077,124875975720⟩,
  ⟨17,1,1404091,44117648,136678777272⟩,
  ⟨19,1,1448581,35087720,141572321352⟩,
  ⟨23,0,1364059,31620554,88183718352⟩,
  ⟨29,0,1456780,19704434,94982763840⟩,
  ⟨31,0,1483457,17204302,96938934896⟩,
  ⟨37,0,1554229,12012013,102128504112⟩,
  ⟨41,0,1595291,9756098,105139498448⟩,
  ⟨43,0,1614342,8859358,106536470176⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 90000 in
theorem squares_ok : check squares true 47 346194295 1228586386768 = true := by
  decide +kernel
end ChenLoghat.Prices
end

/- LoghatOrdinary -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
variable {i : ℕ}
namespace Prices
variable {r : Term} {b : Bool} {A D R : ℕ} {xs : List Term}
set_option maxHeartbeats 1200000 in
def Y₀ := exp (109/16)
set_option maxHeartbeats 1200000 in
def debit (N : ℕ) :=
  (∑ q ∈ band N Z₀ Y₀, hS N Z₀ q)/2 +
  (∑ q ∈ band N Z₀ Y₀, hS N Z₀ (sq q))/2 +
  ∑ q ∈ outer N Y₀, hS N Z₀ (sq q)
set_option maxHeartbeats 1200000 in
lemma range_upper : Y₀ < 910 := by
  have h := Mark.log_lower (x:=(910:ℝ)^2) (by norm_num) 629
  rw [Real.log_pow,show (2:ℝ)^629=((2:ℝ)^17)^37 by rw [←pow_mul]] at h
  norm_num at h
  rw [Y₀,← lt_log_iff_exp_lt (by norm_num)]
  linarith only [h]
set_option maxHeartbeats 1200000 in
lemma band_prices (hq : q ∈ band N Z₀ Y₀) : q.Prime ∧ 11 ≤ q ∧ q < 910 := by
  obtain ⟨h,hb⟩ := mem_filter.mp hq
  obtain ⟨_,hp,hl⟩ := mem_filter.mp h
  have h₁ : 10 < q := by exact_mod_cast (cut_size.1.trans_lt hl)
  exact ⟨hp,h₁,by exact_mod_cast hb.trans_lt range_upper⟩
set_option maxHeartbeats 1200000 in
theorem ordinary (hn : 4 ≤ N) (he : Even N) (hl : 21 ≤ log N) (hu : log N ≤ 22) :
    debit N ≤ B .first N Z₀ * (0.6022 + rho N * 1055) := by
  let s := band N Z₀ Y₀
  have h₁ := paid (s:=s) hn hl primes_ok fun _ h => band_prices h
  have h₂ := paid (s:=s.filter (fun q => q < 47)) hn hl squares_ok (by
    intro q hq
    obtain ⟨h,hu⟩ := mem_filter.mp hq
    exact ⟨(band_prices h).1,(band_prices h).2.1,hu⟩)
  have h₃ := large_squares (y:=Y₀) he hl hu (exp_le_exp.mpr (by norm_num))
  change (∑ q ∈ s, hS N Z₀ q) ≤ amount N 11392292252 19864316377824 at h₁
  change (∑ q ∈ s.filter (fun q => q < 47), hS N Z₀ (sq q)) ≤
    amount N 346194295 1228586386768 at h₂
  change (∑ q ∈ s.filter (fun q => 47 ≤ q), hS N Z₀ (sq q))/2 +
      (∑ q ∈ outer N Y₀, hS N Z₀ (sq q)) ≤ 0.0152*B .first N Z₀ at h₃
  have h₄ := sum_filter_add_sum_filter_not s (fun q => q < 47) (fun q => hS N Z₀ (sq q))
  simp only [not_lt] at h₄
  unfold debit
  unfold amount at h₁ h₂
  have h₅ := (B_pos hn .first Z₀).le
  have h₆ := mul_nonneg h₅ (show 0 ≤ rho N by unfold rho; positivity)
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]
end Prices
end ChenLoghat
end
end
