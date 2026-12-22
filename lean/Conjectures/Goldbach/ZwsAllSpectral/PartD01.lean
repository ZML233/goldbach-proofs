import Conjectures.Goldbach.ZwsAllSpectral.SpanPos
import Conjectures.Goldbach.ZwsAllSpectral.SpanNeg
import Conjectures.Goldbach.ZwsAllSpectral.PartC12
import Conjectures.Goldbach.ZwsAllSpectral.PartB07
import Conjectures.Goldbach.ZwsAllSpectral.PartC11
import Conjectures.Goldbach.ZwsAllSpectral.PartC03
import Conjectures.Goldbach.ZwsAllSpectral.PartB03
import Conjectures.Goldbach.ZwsAllSpectral.PartC02

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Wide47AP73 -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance
def boxPlan73 : Plan := ⟨97,fun
  | 0 => ⟨31089604297,28496731299,1⟩
  | 1 => ⟨17617442436,120636162494,293271596145⟩
  | 2 => ⟨16365222263,191086414869,592287457035⟩
  | 3 => ⟨23317203223,42745096948,23388473424⟩
  | 4 => ⟨16062962221,216100212341,779217454139⟩
  | 5 => ⟨15115700840,339526679774,1450673261045⟩
  | 6 => ⟨14354653235,498158483996,2367539705763⟩
  | 7 => ⟨13790859748,694937048979,3572484260569⟩
  | 8 => ⟨13385731754,932015820893,5109060699482⟩
  | 9 => ⟨13035370868,1207356132068,6949324907884⟩
  | 10 => ⟨12764993466,1523653315472,9150879571527⟩
  | 11 => ⟨12537846306,1880162921415,11705042983844⟩
  | 12 => ⟨12335394965,2276240170475,14598948647092⟩
  | 13 => ⟨12162617035,2712979127359,17862963440462⟩
  | 14 => ⟨19431002686,71241828245,108282554014⟩
  | 15 => ⟨11923104879,3318073621507,24703370233391⟩
  | 16 => ⟨11708721087,4000542311347,30493182078459⟩
  | 17 => ⟨11527197215,4752113803053,37013160549719⟩
  | 18 => ⟨11370894315,5572934874103,44278936241996⟩
  | 19 => ⟨11225385132,6461225486121,52234232709078⟩
  | 20 => ⟨11098010877,7419080927007,60959370628459⟩
  | 21 => ⟨10982120994,8445756009431,70431678332300⟩
  | 22 => ⟨10873305633,9540553827583,80624914922504⟩
  | 23 => ⟨10776320621,10705244711855,91618055042929⟩
  | 24 => ⟨10687104578,11939152769498,103385984779888⟩
  | 25 => ⟨10606664213,13243088660764,115972037031029⟩
  | 26 => ⟨10338091888,21898039119847,219689702078646⟩
  | 27 => ⟨10192979563,36605722235000,416929498305066⟩
  | 28 => ⟨10118339536,62002504139470,798005486136583⟩
  | 29 => ⟨10072173467,105045423792596,1513126452369768⟩
  | 30 => ⟨10045303860,178287728298522,2856690891247540⟩
  | _ => ⟨10029722637,302646744526179,5368380579284259⟩⟩
def choice47a : ℕ := Box.sequence [(6,29),(66,28),(78,27),(75,26),(49,25),(10,24),(9,23),(11,22),(8,21),(10,20),(13,19),(10,18),(15,17),(16,16),(6,15),(12,13),(16,12),(14,11),(18,10),(25,9),(19,8),(32,7),(33,6),(29,5),(22,4),(33,2),(46,1),(46,14)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box47a : SpanBill boxPlan73 292 1019 32 choice47a 14557851013 2155200564374552482 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
def choice48a : ℕ := Box.sequence [(36,29),(66,28),(79,27),(74,26),(49,25),(10,24),(9,23),(11,22),(8,21),(11,20),(13,19),(9,18),(15,17),(17,16),(6,15),(11,13),(16,12),(14,11),(19,10),(25,9),(18,8),(33,7),(32,6),(30,5),(22,4),(33,2),(45,1),(43,14)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box48a : SpanBill boxPlan73 292 1046 32 choice48a 14744839236 3420726317993466065 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
def choice49a : ℕ := Box.sequence [(67,29),(66,28),(78,27),(75,26),(49,25),(10,24),(8,23),(12,22),(8,21),(10,20),(13,19),(10,18),(15,17),(16,16),(6,15),(11,13),(17,12),(13,11),(19,10),(25,9),(19,8),(32,7),(33,6),(29,5),(22,4),(33,2),(46,1),(44,14)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box49a : SpanBill boxPlan73 292 1078 32 choice49a 15017132880 5507288673788529914 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
def choice50a : ℕ := Box.sequence [(27,30),(70,29),(66,28),(79,27),(74,26),(49,25),(10,24),(9,23),(11,22),(8,21),(10,20),(14,19),(9,18),(15,17),(17,16),(6,15),(11,13),(16,12),(14,11),(18,10),(25,9),(19,8),(33,7),(32,6),(30,5),(22,4),(33,2),(45,1),(46,14)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box50a : SpanBill boxPlan73 292 1110 32 choice50a 15254641406 8841921767164367051 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
def choice51a : ℕ := Box.sequence [(50,30),(70,29),(66,28),(79,27),(74,26),(49,25),(10,24),(9,23),(11,22),(8,21),(10,20),(13,19),(10,18),(15,17),(17,16),(6,15),(11,13),(16,12),(14,11),(18,10),(25,9),(19,8),(33,7),(32,6),(30,5),(22,4),(33,2),(45,1),(39,14)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box51a : SpanBill boxPlan73 292 1126 32 choice51a 15288177512 12266330603881103919 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
def choice51b : ℕ := Box.sequence [(65,30),(71,29),(66,28),(78,27),(74,26),(49,25),(10,24),(9,23),(11,22),(8,21),(11,20),(13,19),(9,18),(15,17),(17,16),(6,15),(11,13),(16,12),(14,11),(19,10),(25,9),(18,8),(33,7),(32,6),(30,5),(22,4),(33,2),(46,1),(39,14)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box51b : SpanBill boxPlan73 292 1142 32 choice51b 15405549300 15537541204060367900 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
def choice52a : ℕ := Box.sequence [(10,31),(71,30),(70,29),(66,28),(79,27),(74,26),(48,25),(10,24),(9,23),(11,22),(8,21),(11,20),(13,19),(10,18),(15,17),(16,16),(7,15),(10,13),(16,12),(14,11),(19,10),(25,9),(18,8),(33,7),(33,6),(29,5),(23,4),(32,2),(46,1),(40,14)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box52a : SpanBill boxPlan73 292 1158 32 choice52a 15521155239 19684642690863279319 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
def choice52b : ℕ := Box.sequence [(26,31),(70,30),(70,29),(66,28),(79,27),(74,26),(49,25),(10,24),(9,23),(11,22),(8,21),(10,20),(13,19),(10,18),(15,17),(16,16),(7,15),(10,13),(17,12),(13,11),(19,10),(25,9),(19,8),(32,7),(33,6),(30,5),(22,4),(32,2),(46,1),(39,14)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box52b : SpanBill boxPlan73 292 1172 30 choice52b 15618922861 24843356168815609649 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
end ChenLoghat.Wide.Allowance
end
end

/- Wide47AP79 -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance
def boxPlan79 : Plan := ⟨149,fun
  | 0 => ⟨19247020699,131794766755,320396783507⟩
  | 1 => ⟨17878972660,208761526867,647071014741⟩
  | 2 => ⟨17029839394,312277495242,1134487098166⟩
  | 3 => ⟨25473997984,46698933103,25550010576⟩
  | 4 => ⟨17548754167,236089050682,851291663496⟩
  | 5 => ⟨16513872999,370932220013,1584855792424⟩
  | 6 => ⟨15682430010,544237149523,2586530553363⟩
  | 7 => ⟨15066486750,759217339029,3902930074617⟩
  | 8 => ⟨14623885225,1018225424174,5581636767373⟩
  | 9 => ⟨14241116656,1319034164598,7592121742186⟩
  | 10 => ⟨13945729884,1664588206190,9997315818272⟩
  | 11 => ⟨13697572066,2054074239148,12787734248536⟩
  | 12 => ⟨13476394380,2486787843240,15949320409872⟩
  | 13 => ⟨13287634836,2963924281976,19515250057188⟩
  | 14 => ⟨21228331654,77831555171,118296624186⟩
  | 15 => ⟨13025968284,3624988809164,26988380826129⟩
  | 16 => ⟨12791754419,4370584490718,33313738711348⟩
  | 17 => ⟨12593439951,5191674845393,40436802178387⟩
  | 18 => ⟨12422679344,6088420227290,48374647620899⟩
  | 19 => ⟨12263710853,7058875948037,57065793133714⟩
  | 20 => ⟨12124554733,8105331105482,66597988896688⟩
  | 21 => ⟨11997945268,9226971583954,76946466157956⟩
  | 22 => ⟨11879064703,10423036015248,88082556788719⟩
  | 23 => ⟨11773108770,11695458481783,100092540429772⟩
  | 24 => ⟨11675640421,13043500572078,112948980180535⟩
  | 25 => ⟨11587759483,14468047930843,126699217145203⟩
  | 26 => ⟨11509714780,15969834057821,141389636178780⟩
  | 27 => ⟨11437003150,17547584163800,156957928606330⟩
  | 28 => ⟨11367798447,19200744959681,173374546719882⟩
  | 29 => ⟨11303168646,20930019144932,190681664638880⟩
  | 30 => ⟨11241590021,22734858073545,208848233099765⟩
  | 31 => ⟨11183965620,24615939319719,227917027769345⟩
  | 32 => ⟨11134248205,26576049075585,248077674018190⟩
  | 33 => ⟨11087356548,28612549322238,269160661301795⟩
  | 34 => ⟨11043734338,30725960580260,291206651028578⟩
  | 35 => ⟨11001875426,32915404557818,314152251016187⟩
  | 36 => ⟨19105498488,140096799306,380886649927⟩
  | 37 => ⟨10820419525,41530269548788,437432221858193⟩
  | 38 => ⟨10760510758,44948168676878,476815492549490⟩
  | 39 => ⟨10703611729,48503515949708,518019957988103⟩
  | 40 => ⟨10650303579,52197226972343,561118230148748⟩
  | 41 => ⟨10598785994,56027773003220,605998086720550⟩
  | 42 => ⟨10369679980,96746727818206,1177534452353091⟩
  | 43 => ⟨10245643321,170013703658875,2321564011182295⟩
  | 44 => ⟨10164259499,300006679846979,4558267015664006⟩
  | 45 => ⟨10113812188,532918740150411,8965063264512683⟩
  | 46 => ⟨10082633252,952215809148150,17670662622965967⟩
  | _ => ⟨10059635072,1699766968378974,34547882653009941⟩⟩
def choice53a : ℕ := Box.sequence [(54,45),(69,44),(65,43),(78,42),(60,41),(4,40),(7,39),(6,38),(4,37),(4,35),(5,34),(7,33),(6,32),(12,31),(6,30),(6,29),(7,28),(6,27),(8,26),(11,25),(10,24),(9,23),(11,22),(8,21),(10,20),(14,19),(9,18),(15,17),(17,16),(6,15),(11,13),(16,12),(14,11),(18,10),(25,9),(19,8),(33,7),(32,6),(30,5),(22,4),(33,1),(45,0),(2,14)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box53a : SpanBill boxPlan79 316 1150 30 choice53a 14973903433 33362197436381318252 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
def choice53b : ℕ := Box.sequence [(69,45),(69,44),(66,43),(77,42),(60,41),(5,40),(6,39),(6,38),(4,37),(4,35),(5,34),(7,33),(6,32),(12,31),(7,30),(6,29),(7,28),(6,27),(7,26),(11,25),(10,24),(9,23),(11,22),(8,21),(11,20),(13,19),(9,18),(15,17),(17,16),(7,15),(10,13),(16,12),(14,11),(19,10),(25,9),(18,8),(33,7),(32,6),(30,5),(23,4),(32,1),(43,0)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box53b : SpanBill boxPlan79 316 1161 30 choice53b 15000850315 41493621269812654812 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
def choice54a : ℕ := Box.sequence [(14,46),(70,45),(70,44),(65,43),(78,42),(59,41),(5,40),(6,39),(6,38),(4,37),(4,35),(5,34),(7,33),(6,32),(12,31),(7,30),(6,29),(7,28),(6,27),(8,26),(10,25),(10,24),(9,23),(12,22),(8,21),(10,20),(13,19),(10,18),(15,17),(16,16),(7,15),(10,13),(16,12),(14,11),(19,10),(25,9),(19,8),(32,7),(33,6),(29,5),(23,4),(32,1),(44,0)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box54a : SpanBill boxPlan79 316 1177 30 choice54a 15110372874 52622049712705104331 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
def choice54b : ℕ := Box.sequence [(30,46),(70,45),(69,44),(65,43),(78,42),(60,41),(4,40),(7,39),(6,38),(4,37),(4,35),(5,34),(6,33),(7,32),(12,31),(6,30),(6,29),(7,28),(6,27),(8,26),(11,25),(10,24),(9,23),(11,22),(8,21),(10,20),(13,19),(10,18),(15,17),(17,16),(7,15),(10,13),(16,12),(14,11),(18,10),(25,9),(19,8),(33,7),(32,6),(30,5),(22,4),(33,1),(38,0)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box54b : SpanBill boxPlan79 316 1187 28 choice54b 15134753256 65723503919927715162 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
def choice55a : ℕ := Box.sequence [(45,46),(70,45),(70,44),(65,43),(78,42),(59,41),(5,40),(6,39),(6,38),(4,37),(4,35),(5,34),(7,33),(6,32),(12,31),(7,30),(5,29),(8,28),(6,27),(7,26),(11,25),(10,24),(9,23),(11,22),(8,21),(11,20),(13,19),(9,18),(15,17),(17,16),(7,15),(10,13),(16,12),(14,11),(18,10),(26,9),(18,8),(33,7),(32,6),(30,5),(23,4),(32,1),(39,0)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box55a : SpanBill boxPlan79 316 1203 28 choice55a 15243628323 83275654744518428563 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
def choice55b : ℕ := Box.sequence [(2,47),(58,46),(71,45),(69,44),(65,43),(78,42),(59,41),(5,40),(6,39),(6,38),(4,37),(4,35),(5,34),(7,33),(6,32),(12,31),(7,30),(6,29),(7,28),(6,27),(8,26),(10,25),(10,24),(9,23),(12,22),(8,21),(10,20),(13,19),(10,18),(15,17),(16,16),(7,15),(10,13),(16,12),(14,11),(19,10),(25,9),(19,8),(32,7),(33,6),(29,5),(23,4),(32,1),(40,0)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box55b : SpanBill boxPlan79 316 1219 28 choice55b 15352028370 105416522031483569423 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
def choice56a : ℕ := Box.sequence [(17,47),(59,46),(70,45),(69,44),(65,43),(78,42),(60,41),(4,40),(7,39),(6,38),(4,37),(4,35),(4,34),(7,33),(7,32),(11,31),(7,30),(6,29),(7,28),(6,27),(8,26),(11,25),(10,24),(9,23),(11,22),(8,21),(10,20),(13,19),(10,18),(15,17),(17,16),(7,15),(10,13),(16,12),(14,11),(18,10),(25,9),(19,8),(33,7),(32,6),(30,5),(23,4),(31,1),(41,0)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box56a : SpanBill boxPlan79 316 1235 28 choice56a 15456274091 133978401916243236982 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
def choice56b : ℕ := Box.sequence [(33,47),(58,46),(70,45),(70,44),(65,43),(78,42),(59,41),(5,40),(6,39),(6,38),(4,37),(4,35),(5,34),(7,33),(6,32),(12,31),(7,30),(5,29),(8,28),(6,27),(7,26),(11,25),(10,24),(9,23),(11,22),(8,21),(11,20),(13,19),(9,18),(15,17),(17,16),(7,15),(10,13),(16,12),(14,11),(18,10),(26,9),(18,8),(33,7),(32,6),(30,5),(23,4),(32,1),(41,0)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box56b : SpanBill boxPlan79 316 1251 28 choice56b 15560941053 169925873464053429366 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
end ChenLoghat.Wide.Allowance
end
end

/- LoghatWheel73 -/
section
noncomputable section
namespace ChenLoghat.Wide
open Real Finset SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent.Finite (log_bound)
open Allowance.MenuProof
open Second.Frames (exp_lt_integer)
variable {N : ℕ}
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
def z73 := exp (73/16)
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
def sieve73 : List ℕ := [89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3]
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem z73_range : 95 ≤ z73 ∧ z73 < 96 := by
  have a := log_bound (a:=73) (b:=16) (x:=95) (by decide) (by decide) (by decide +kernel)
  have b := exp_lt_integer (a:=73) (b:=16) (n:=96) (by decide) (by decide +kernel)
  norm_num at a b
  constructor
  · exact (log_le_iff_le_exp (by norm_num : (0:ℝ)<95)).mp (by linarith only [a])
  unfold z73
  norm_num
  exact b
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem frame73 : Cover z73 sieve73 :=
  from_test (cut:=96) (by norm_num; exact z73_range.1) z73_range.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem density73 (N : ℕ) : 160825462827/1000000000000 ≤ V N z73 := by
  have h := Allowance.MenuProof.density frame73 N (u:=(160825462827:ℚ)/1000000000000) (by decide +kernel)
  push_cast at h
  exact h
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem below73 (hl : 37 ≤ log N) : z73 ≤ exp (log N/8) :=
  exp_le_exp.mpr (by linarith only [hl])
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem gross73 (he : Even N) (hl : 37 ≤ log N) :
    B .first N z73 * (999502/1000000 - rho N * 976594) ≤ hS N z73 1 := by
  exact Allowance.MenuProof.gross (G:=999502) (R:=976594) (I:=[19, 17, 13, 11, 7, 5, 3]) (J:=[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23]) frame73 rfl
    (by unfold Allowance.MenuProof.covers Allowance.MenuProof.valid; decide +kernel) he
    (by linarith only [hl]) (below73 hl)
namespace Allowance
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem good73 : Good boxPlan73 z73 := by
  refine ⟨by decide,(by change z73 < (97:ℝ); linarith only [z73_range.2]),?_⟩
  intro i
  match i with
  | 0 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 0) (I:=[3]) (J:=[]) (K:=[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5]) (k:=0)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 1 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 1) (I:=[3]) (J:=[11, 7, 5]) (K:=[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 2 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 2) (I:=[3]) (J:=[13, 11, 7, 5]) (K:=[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 3 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 3) (I:=[5, 3]) (J:=[]) (K:=[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]) (k:=0)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 4 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 4) (I:=[5, 3]) (J:=[13, 11, 7]) (K:=[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 5 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 5) (I:=[5, 3]) (J:=[17, 13, 11, 7]) (K:=[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 6 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 6) (I:=[5, 3]) (J:=[19, 17, 13, 11, 7]) (K:=[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 7 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 7) (I:=[5, 3]) (J:=[23, 19, 17, 13, 11, 7]) (K:=[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 8 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 8) (I:=[5, 3]) (J:=[29, 23, 19, 17, 13, 11, 7]) (K:=[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 9 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 9) (I:=[5, 3]) (J:=[31, 29, 23, 19, 17, 13, 11, 7]) (K:=[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 10 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 10) (I:=[5, 3]) (J:=[37, 31, 29, 23, 19, 17, 13, 11, 7]) (K:=[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 11 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 11) (I:=[5, 3]) (J:=[41, 37, 31, 29, 23, 19, 17, 13, 11, 7]) (K:=[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 12 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 12) (I:=[5, 3]) (J:=[43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]) (K:=[89, 83, 79, 73, 71, 67, 61, 59, 53, 47]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 13 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 13) (I:=[5, 3]) (J:=[47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]) (K:=[89, 83, 79, 73, 71, 67, 61, 59, 53]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 14 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 14) (I:=[7, 5, 3]) (J:=[]) (K:=[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (k:=0)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 15 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 15) (I:=[7, 5, 3]) (J:=[43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[89, 83, 79, 73, 71, 67, 61, 59, 53, 47]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 16 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 16) (I:=[7, 5, 3]) (J:=[47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[89, 83, 79, 73, 71, 67, 61, 59, 53]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 17 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 17) (I:=[7, 5, 3]) (J:=[53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[89, 83, 79, 73, 71, 67, 61, 59]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 18 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 18) (I:=[7, 5, 3]) (J:=[59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[89, 83, 79, 73, 71, 67, 61]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 19 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 19) (I:=[7, 5, 3]) (J:=[61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[89, 83, 79, 73, 71, 67]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 20 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 20) (I:=[7, 5, 3]) (J:=[67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[89, 83, 79, 73, 71]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 21 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 21) (I:=[7, 5, 3]) (J:=[71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[89, 83, 79, 73]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 22 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 22) (I:=[7, 5, 3]) (J:=[73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[89, 83, 79]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 23 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 23) (I:=[7, 5, 3]) (J:=[79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[89, 83]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 24 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 24) (I:=[7, 5, 3]) (J:=[83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[89]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 25 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 25) (I:=[7, 5, 3]) (J:=[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 26 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 26) (I:=[11, 7, 5, 3]) (J:=[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]) (K:=[]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 27 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 27) (I:=[13, 11, 7, 5, 3]) (J:=[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17]) (K:=[]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 28 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 28) (I:=[17, 13, 11, 7, 5, 3]) (J:=[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19]) (K:=[]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 29 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 29) (I:=[19, 17, 13, 11, 7, 5, 3]) (J:=[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23]) (K:=[]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 30 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 30) (I:=[23, 19, 17, 13, 11, 7, 5, 3]) (J:=[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29]) (K:=[]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | j+31 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan73.menu 31) (I:=[29, 23, 19, 17, 13, 11, 7, 5, 3]) (J:=[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31]) (K:=[]) (k:=2)
      frame73 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
end Allowance
end ChenLoghat.Wide
end
end

/- LoghatWheel79 -/
section
noncomputable section
namespace ChenLoghat.Wide
open Real Finset SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent.Finite (log_bound)
open Allowance.MenuProof
open Second.Frames (exp_lt_integer)
variable {N : ℕ}
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
def z79 := exp (79/16)
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
def sieve79 : List ℕ := [139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3]
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem z79_range : 139 ≤ z79 ∧ z79 < 140 := by
  have a := log_bound (a:=79) (b:=16) (x:=139) (by decide) (by decide) (by decide +kernel)
  have b := exp_lt_integer (a:=79) (b:=16) (n:=140) (by decide) (by decide +kernel)
  norm_num at a b
  constructor
  · exact (log_le_iff_le_exp (by norm_num : (0:ℝ)<139)).mp (by linarith only [a])
  unfold z79
  norm_num
  exact b
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem frame79 : Cover z79 sieve79 :=
  from_test (cut:=140) (by norm_num; exact z79_range.1) z79_range.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem density79 (N : ℕ) : 147208930556/1000000000000 ≤ V N z79 := by
  have h := Allowance.MenuProof.density frame79 N (u:=(147208930556:ℚ)/1000000000000) (by decide +kernel)
  push_cast at h
  exact h
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem below79 (hl : 40 ≤ log N) : z79 ≤ exp (log N/8) :=
  exp_le_exp.mpr (by linarith only [hl])
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem gross79 (he : Even N) (hl : 40 ≤ log N) :
    B .first N z79 * (999368/1000000 - rho N * 16934768) ≤ hS N z79 1 := by
  exact Allowance.MenuProof.gross (G:=999368) (R:=16934768) (I:=[29, 23, 19, 17, 13, 11, 7, 5, 3]) (J:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31]) frame79 rfl
    (by unfold Allowance.MenuProof.covers Allowance.MenuProof.valid; decide +kernel) he
    (by linarith only [hl]) (below79 hl)
namespace Allowance
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem good79 : Good boxPlan79 z79 := by
  refine ⟨by decide,(by change z79 < (149:ℝ); linarith only [z79_range.2]),?_⟩
  intro i
  match i with
  | 0 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 0) (I:=[3]) (J:=[11, 7, 5]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 1 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 1) (I:=[3]) (J:=[13, 11, 7, 5]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 2 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 2) (I:=[3]) (J:=[17, 13, 11, 7, 5]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 3 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 3) (I:=[5, 3]) (J:=[]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]) (k:=0)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 4 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 4) (I:=[5, 3]) (J:=[13, 11, 7]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 5 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 5) (I:=[5, 3]) (J:=[17, 13, 11, 7]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 6 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 6) (I:=[5, 3]) (J:=[19, 17, 13, 11, 7]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 7 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 7) (I:=[5, 3]) (J:=[23, 19, 17, 13, 11, 7]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 8 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 8) (I:=[5, 3]) (J:=[29, 23, 19, 17, 13, 11, 7]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 9 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 9) (I:=[5, 3]) (J:=[31, 29, 23, 19, 17, 13, 11, 7]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 10 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 10) (I:=[5, 3]) (J:=[37, 31, 29, 23, 19, 17, 13, 11, 7]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 11 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 11) (I:=[5, 3]) (J:=[41, 37, 31, 29, 23, 19, 17, 13, 11, 7]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 12 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 12) (I:=[5, 3]) (J:=[43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 13 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 13) (I:=[5, 3]) (J:=[47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 14 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 14) (I:=[7, 5, 3]) (J:=[]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (k:=0)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 15 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 15) (I:=[7, 5, 3]) (J:=[43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 16 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 16) (I:=[7, 5, 3]) (J:=[47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 17 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 17) (I:=[7, 5, 3]) (J:=[53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 18 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 18) (I:=[7, 5, 3]) (J:=[59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 19 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 19) (I:=[7, 5, 3]) (J:=[61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 20 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 20) (I:=[7, 5, 3]) (J:=[67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 21 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 21) (I:=[7, 5, 3]) (J:=[71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 22 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 22) (I:=[7, 5, 3]) (J:=[73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 23 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 23) (I:=[7, 5, 3]) (J:=[79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 24 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 24) (I:=[7, 5, 3]) (J:=[83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 25 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 25) (I:=[7, 5, 3]) (J:=[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 26 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 26) (I:=[7, 5, 3]) (J:=[97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 27 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 27) (I:=[7, 5, 3]) (J:=[101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[139, 137, 131, 127, 113, 109, 107, 103]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 28 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 28) (I:=[7, 5, 3]) (J:=[103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[139, 137, 131, 127, 113, 109, 107]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 29 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 29) (I:=[7, 5, 3]) (J:=[107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[139, 137, 131, 127, 113, 109]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 30 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 30) (I:=[7, 5, 3]) (J:=[109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[139, 137, 131, 127, 113]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 31 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 31) (I:=[7, 5, 3]) (J:=[113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[139, 137, 131, 127]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 32 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 32) (I:=[7, 5, 3]) (J:=[127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[139, 137, 131]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 33 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 33) (I:=[7, 5, 3]) (J:=[131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[139, 137]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 34 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 34) (I:=[7, 5, 3]) (J:=[137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[139]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 35 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 35) (I:=[7, 5, 3]) (J:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 36 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 36) (I:=[11, 7, 5, 3]) (J:=[]) (K:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]) (k:=0)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 37 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 37) (I:=[11, 7, 5, 3]) (J:=[113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]) (K:=[139, 137, 131, 127]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 38 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 38) (I:=[11, 7, 5, 3]) (J:=[127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]) (K:=[139, 137, 131]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 39 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 39) (I:=[11, 7, 5, 3]) (J:=[131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]) (K:=[139, 137]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 40 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 40) (I:=[11, 7, 5, 3]) (J:=[137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]) (K:=[139]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 41 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 41) (I:=[11, 7, 5, 3]) (J:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]) (K:=[]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 42 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 42) (I:=[13, 11, 7, 5, 3]) (J:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17]) (K:=[]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 43 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 43) (I:=[17, 13, 11, 7, 5, 3]) (J:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19]) (K:=[]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 44 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 44) (I:=[19, 17, 13, 11, 7, 5, 3]) (J:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23]) (K:=[]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 45 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 45) (I:=[23, 19, 17, 13, 11, 7, 5, 3]) (J:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29]) (K:=[]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 46 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 46) (I:=[29, 23, 19, 17, 13, 11, 7, 5, 3]) (J:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31]) (K:=[]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | j+47 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan79.menu 47) (I:=[31, 29, 23, 19, 17, 13, 11, 7, 5, 3]) (J:=[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37]) (K:=[]) (k:=2)
      frame79 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
end Allowance
end ChenLoghat.Wide
end
end

/- LoghatBoundsSq73 -/
section
namespace ChenLoghat.Wide.Allowance
open SquareList
private def log73 : ℕ := 0xf63a87b1bb3d8d97ec699f63127b14ebd89abec4a3f6249fb10ffd881bec3daf61cbfb0d97d8689ec2dff610b7b0817d83c7ec1a0f60b77b0427d8149ec01ef5ff5fafee7d7eebebf43f5f90fafc43d7cafebd5af5ea4faf3d3d7985ebcb1f5e3f7aee03d76bfebb4ef5d967aead7d7505eba60f5d177ae723d72a3eb92ff5c8f7ae3f3d7171eb863f5c297ae07fd6ec9eb6fef5b197ad6ebd6aa9eb4ccf5a2a7aceebd6597eb2baf5929fac6e7d630beb152f588f7ac327d60a1eb02ef580efabedbd5ec1eaec5f56fbfab573d5a51ead17f567a7ab2bfd584beabf1f55d67aac8bd5575eaa41f54d2faa4f7d5215ea8b3f5436faa12fd5073ea817f53d7fa9e77d4e8dea735f5380fa9b7bd4d55ea664f53077a957fd4a11ea4f7f522d7a909bd4735ea320f51767a886bd43cdea18ef50befa8523d401be9fd8f4fdafa7c1bd3dc5e9eaef4f347a7727d3ae3e9d60f4e7b7a7307d393de9c58f4e007a6fbbd3773e9b4ff4d7bfa6963d3425e99eef4ceefa653fd327de9909f4bd37a5e57d2ee3e96d2f4b4e7a5a2fd2c65e9580f4a947a521fd28ede940bf49be7a4d1fd2623e92caf48fa7a4627d22a7e90faf4847fa41f7d1fb9e8fa6f47327a3903d1ba9e8d8cf46b47a355fd1a67e8d21f465afa3127d174fe8a63f451ffa2677d1261e891ef447d7a2313d108be8821f43f5fa1dffd0edbe86dcf43657a1977d0c4fe85f0f42e67a157fd09e5e84e0f42557a1217d080de83abf41bafa0cfbd057fe822df40c4fa054bd0215e8065f3fe0f9fd4fcfdf1e7eaff3f4579f907cfbcbe7dd3f3e9779f427cf913e7c64f3dfb79eddbcf67fe7ae3f3d5679e8f7cf457e79cff3ca779e37fcf073e77ddf3bb779dbffceddbe75d8f3ad9f9d683cea87e7531f3a6a79d30bce8cbe741bf39f1f9cefbce759e72a8f393879c977ce471e71b6f38c8f9c567ce28de7121f3874f9c19fcde55e6ea7f371bf9b7ffcdbb5e6da2f36abf9b4c7cda3fe6c06f35e779ac97cd5ffe6aedf3563f9a6b7cd2ebe692af342df99e7bccecde6708f332f79992fccc4be65daf32bdf9950bcca15e64bef3242f9917fcc76be6331f317c798a1bcc36be617cf30b4f9817fcc027e5fedf2fed797ed3cbf43e5f42f2f4b797a0fcbbafe5db1f2e9ff973cbcb927e5c46f2dcd796dd3cb6c3e5b01f2d5a7969efcb3c3e5995f2c0af96007caea9e56baf2b53f958d3cabf5e55d3f2ae0795667caa4de54b2f2a4f7950fbca76fe5343f294a7946ffca359e5138f284ef940a3c9fdde4ecaf272af9390bc9c11e4da6f2698f932f3c9953e4bbff25cc792e13c9471e4a24f24e17923fbc91afe4889f242779209fc8ec5e4700f2376f91b17c8d15e464ff2300f9171bc8b3de449ef221e790e2bc8677e42c5f2113f9084fc8339e40eaf201c78fff3c7fabe3f5ef1f7378fb4fc7d57e3e20f1ef278f6a7c7b03e3d45f1e84f8f24bc77bfe3b8ff1d8bf8ebbfc7479e3a00f1cf678e623c71f9e38d4f1c6078e123c7019e37a8f1bca78dc6fc6d47e363ff1af778d6cbc69abe34c1f19f278ce9fc66afe32f2f196f78c803c6387e314af187cf8c15fc5f95e2fa1f17b2f8bd43c5dafe2e5df16fc78b69fc5a83e2d2df1663f8b22bc577fe29adf14b878a4cfc5149e2867f1414f89ebfc4ee3e270bf137bf89a43c4b35e255df1271789293c48cde2429f120a788f5fc4733e2332f117a788a8bc44f3e2264f111df8889fc43fbe216df1078f88323c4115e2076f101c787a6bc3c13e1da2f0ea7f8734fc385be1beef0dcdf86ccfc356fe1a78f0cfdf866f7c3351e197ff0c427861c3c2f69e1775f0b67785ae7c2bfbe1499f0a2d785117c280de13dcf098ff84a33c249be1190f08b378444bc2055e0febf07abf83b67c1b63e0d9cf06b8f83573c19bbe0ba0f059b782987c11c7e08a3f043c7820e7c0f47e06f9f0352781993c0bc9e0563f0291f8128fc0871e03b8f01b1780bdfc03ebe011ff000ef7ff73bff63dfe6eefef677f75fbfa55dfd15efe74f7f14bbf7cddfb64efd4677e983bf43fdf9c9efccef7e573bf237df883efc00f7df57bee23df6baefb47f7d7dbbeae7df4f0efa2177d0b3be801df3bfef99e77cc9bbe4c3df1ddef8d8f7c673be1addf0aaef83477c09fbdfcbdef61ef784f7ba6fbdc2fded3bef67cf7b22bbd8e9dec48ef60377afc3bd5fbdeaa4ef51077a5bfbd2b1de8eaef469f7a29fbd123de75aef3287798e7bcbefde5caef2c3f7940bbc9d9de423ef1d9f78dc7bc6b5de2ebef16a778a47bc417de19bef06977812fbbf8bddfafeef9f77797bbbb55ddd94eeea8777167bb7a3ddbbbeeda5776bc3bb477dd9f8eec7477634bbb095dd7d9eebe17759bbbac83dd5a2eea98775467ba8c7dd44deea04774f6fba61ddd285ee8d0f744bfba14bdd061ee825774017b9f83dcf7cee7a7773a03b9c77dcdb2ee694773447b98b3dcbfdee5e7f72ee3b9715dcb45ee53b77286bb934ddc94aee482f722ffb9123dc7c1ee3be771d97b8bb7dc50aee257770ebbb872fdc368ee16ef70b17b8501dc1c5ee0b47701a3b7f89dbf7eedf84f6fab3b7ccbdbdaaede48f6f12bb7809dbba6eddbbf6ed83b7633dbaa4edce876e627b7287db92bedc3776de0fb6e79db6f5edb6376d9ffb6b55db592eda8276d2f7b691ddb42fed971f6c953b6479db1f5ed8b376c127b5e55daefbed735f6b893b5b29dac5ded616f6af97b579bdaaf6ed53376a8dbb53ddda9d6ed48af6a3f7b50dbda7dced3d676990fb4bf5da5b2ed2a8f69427b485fda3b6ed13df688cbb43d3da1b9ed04af681f7b4099d9fa2ecfacf67c43b3dbfd9e96ece94767257b3899d9c34ecdd0f66c9fb35bbd9a32eccaaf65ff7b2f67d9707ecb6b7657e3b2bc1d9596ecaa676508fb27e5d93d9ec9d4764683b230fd90f3ec816763f27b1efdd8f34ec781763953b1c45d8e09ec6ebf636fbb1b1bd8c61ec58ef62b4bb14abd8974ec4ad762313b0f61d8700ec367761a0fb0c6fd85ecec2aaf614f3b09e1d84beec1edf60853b0393d8163ec08c760333b0101d804debfcdf5fd3fafe07d7e6bebef675f74bafb41d7d86ebea9f5ec8faf5e1d7a8aebd2bf5e82baf2e3d7957ebc9275e42faf0e3d77f1ebbabf5dc2faec49d760aebab875d3bfae913d7408eb9aa75ca17ae3a3d719deb84df5c137ae001d6f7eeb78bf5bb8fadc8fd6d92eb67b75b1d3ad819d6bbeeb5c575abbbad5a9d6a52eb4b3f5a537ad195d687ceb417759f17ace85d6728eb352f5995facc79d65eeeb2dcf59337ac8c9d6416eb1c9758a97ac4afd6208eb0a7f582c7ac025d5f8eeafba757c97abd41d5de7eaecc75744fab953d5c5aeae12f56e17ab637d59f7eac9e75641faaeefd56bceab0df5572faab2dd552beaa52f55153aa5f1d52a7ea938f5481baa2ffd5164ea846f54087a9effd4f4aea77cf53a37a9b69d4cf7ea660f53157a983fd4bb2ea5b0f52c3fa957dd4a88ea51b75272ba92f1d4942ea441f51eaba8dd7d4647ea308f51547a89ffd44c9ea256f5116fa85b9d42c1ea0a0750497a81ddd409bea0407500bba7fb7d3fa4e9f71f4f81fa7a8dd3cbbe9de1f4ec77a7603d3a76e9d11f4e6d3a72fbd390ee9c6b74e20fa6fb9d37c1e9b6374d653a6a81d347de9a22f4d0a7a665bd32a2e98fd74c157a6073d2fe5e975874b7afa5abdd2c44e9605f4ad1ba55e3d2ab8e953274a19ba4e95d2711e937af4999fa4b41d254ae9225749047a4621d22f4e9132f48923a4137d2062e8f5a747a5fa3c0fd1d94e8e9f747413a39d1d1be5e8dd5f46e3ba36a9d1a8be8cc3f463dba31b3d179be8b93f45a5ba2c45d151ce8a71745317a28ddd132ee896b744ae7a244fd120ae88adf44487a2207d10c9e8838f44153a1f85d0e9de86d974356ba19cbd0c8de85d0f42d27a14f7d09e8e848cf420b7a0ebdd06cae82fdf41527a0969d043ee81f2f40e2fa0665d029ee80ba7404e3a01bfd002ce800773fc7f9fc9bcfcaae7e4673f0cb9f7edcfb24e7d7473e8cf9f3b3cf870e7bfbf3dd839edcfcf632e7acdf3d5f39e76dcf379e798f73cb0f9e495cf20de78c9f3c55b9e04dcefcae7789f3bae39dcf7cee1fe762a73adfb9d645ceac6e754473a4639d1f3ce8bce744ef39e239ce95ce6eee7348f3985b9cb73ce500e71f4f38eaf9c719ce32fe71797389db9c431ce1dae6fd5f37bc39bc6bcddd8e6edc7373f79b8c3cdbe4e6da3f368bb9b3a1cd8f4e6c5af35e6b9ae3bcd67fe6b10f3568f9a90fcd3c9e69b5734c339a55bcd26de68a87343c79a1a3cd033e67ba733c5799d6dcce36e669bf33363998f1ccc58e65ccf32be799533cca19e64dcf3256799233cc899e641cf31ce398db1cc5f7e62db7313d7988e9cc434e61d9f30c4b984a1cc230e60f7f3012b98013cbf26e5f62f2f58397939cbc1ae5decf2ed5f975ebcba52e5d18f2e63b972dbcb8a9e5bd1f2dc8396d7dcb48fe5a3772d0b796753cb346e58dd72c55f9622bcb0f4e5848f2c13f95d85caea1e569a72b3439595fcac6de555e72a9eb95259ca8c8e5410f2a00394eb1ca6f4e5315f2982b94b4bca541e527ef2904b9475dca349e5150f2854394219c9f77e4f89727bc393d5bc9e47e4ee072756b939e9c9c29e4de1f26dff936bbc991be4c27f25e0b92ec1c964ee4b16725607929f1c94b4e49aef24707921e5c90ade47aaf23c4391d51c8e1ee461d72305f91535c8a0fe447cf2224791051c8806e43cef21b3390d0dc8529e4271f211eb9070bc82b3e40f0f205df90191c7fd2e3f5c71fa578fa23c7c83e3e1ef1ef4f8f5fdc7a2ae3cce71e4cb8f0bbc7816e3bd5f1dc778edadc7506e39f4f1ca0f8e479c7218e38b2f1c5078e11dc6f4ae3739f1b93f8dc0fc6c9ee361971afab8d623c6aede351c71a8538d2bfc67f5e3320f1962f8ca3dc648ce320ff18bef8c4d3c61b2e30c7717e378be3fc5e43e2f0f7176c38b915c5c1be2dfb716e238b633c5a61e2cf9715e8b8add3c5655e2acdf151378a691c52d8e294771487b8a27dc5118e27e4713df789c0fc4dbce26a5f1336b897f3c4b62e258bf1283f8933dc492de247171212f88d57c4613e2200710f6b88555c41c6e20d07102ef87ff9c3ef1e1f5270f9fb87c63c3cb2e1e3370f0ff8744bc398ce1bf270dbf386bddc3579e1a9670d41786889c33a9e1973f0cb03863afc309fe183c70c0af85f1fc2f1ae1752f0b95b859a1c2be5e154270a66385295c28ace141b709fa384e95c2685e132ef0979f84869c2396e11a3f08b4384551c21bae107a708333840abc1e9fe0f3bf0712383843c1978e0c7ff05e5b82debc162ce0b0270562f82891c13cfe095a70498f822e1c107de082a703f6b81dcdc0e6ce070df0349f81959c0c09e058a702b0f81491c0952e0494f01ee380e7bc06ebe03387015e780aa1c038be017370085f803ddc00a3dffd56ffcbb7fc6bbfe0bdfec7eff4f37f97fbfbc5dfd50efdec77eebbbf6b5dfb1befd4f37e8d3bf343df9626fc71f7e293bf0cadf83aefc12f7dcf5bee4fdf6fd6fb7437d9f9becd1df6296fadf77d5fdbea7edf4aa6fa3537cdfbbe67ddf3296f97f77c9a1be47bdf1e7ef89337c2ebbe149df079ef7d137bbd5bddbedee5d6f70e37b669bdab1ded2def65577b1a7bd824deb8fef5b1f7ac89bd512dea5d6f50df7a559bd228de890ef3c4379cbfbcd82de67f6f334b79791bca65de51cef2783792b7bc92ede35fef1a4b78c1bbc501de210ef0dbb78629bc28eddff66efd9777b47bbd49dde8deef03377655bbafdddd3aeee64f772cbbb855ddbfd6ed8cf76bb1bb43edd9c3eecbfb764e9bb219dd8c86ec1f375fe7baf69dd758eeb89f75b97bad13dd65beeaffb756e9baa02dd4bbeea18775067ba7d6dd348ee96a774af5ba406dd1a5ee898b7411dba030dd000ee7c5f73d15b9dcedce5a6e664f7320bb97badcbadee58ff72c1fb9581dca916e496372451b913adc83d6e3faf71df9b8cbcdc5ce6e2c3371375b895adc4956e232770eefb8716dc342ee12837081fb83aedc1beee0a2b704b3b8166dbfd7edfa2b6fb8db7d64dbe68ededeb6f257b7898dbc026ddc376ec8fb75e5dbad9edd47f6e7ebb72fddb9346dc4336ddd1b6e53db710edb2476d343b6873db420ed9c4f6cd5db6616db2a6ed90776c70bb61bddb0ac6d84976c17fb6027daf61ed76476b8bfb5bc5dad966d63176b0bdb555adaa93ed53036a715b5220da8dc6d447769f65b4f4ada73d6d384b69aedb4ca5da61eed28cf6932db492dda3aaed179768af9b4440da2066d0db76859fb4265da0946d03cf67fd7b3fb6d9f8becfab367bb1b3d39d9e4cecee3f67573b39afd9cbcece367670ddb368cd9b2b6cd6d7667a3b3222d98c0ecbe6b65a21b2b27d95786ca4f36520db27f5d9356ec99db64ac9b23e4d9055ec801763f2fb1ef1d8f0a6c73ff638b3b1c21d8dd96c68b76330db1870d8b3d6c566b62665b12fad8928ec4403620afb0db2d864bec2d136136db0945d83f86c1c3360cc3b050ad824c6c0fb36060fb025bd80d7ec04f360121b0057d7f9bebfbfb5f739afaeed7d3debe64f5ef85af665d7b15ebd5f35e99daf2fad79086bc66f5e2c3af0ebd77506bb5eb5da7faec18d75eeeba8175d395ae703d73466b93af5c785ae30fd7169eb86a35c2d9ae041d6fc6eb78975bbd3add35d6daa6b64d35af93ad6d7d6a5aeb50ef5a70bad348d6948eb45835a247ad0a9d67416b3637593e7ac8bfd63e3eb1d3358a3fac4e1d611aeb05eb57d1babd93d5e2d6aee7b575c3aba25d5cf36ae4a756fddab731d5b1a6ad5db56971ab3fad595eeac9fb56201aafc2d5781eabb0f55c07aad44d56026aa70f55185aa841d53c06a99fb54bfbaa5bdd515aea85c353fd5a9ee6d4ed06a757f53833a9b13d4cc56a610b53001a96b8d4af96a54b3526bda9298d490a6a453752089a8deed46b4ea2b3b5140ba865bd42426a0bbf504d1a7fc4d3f7c69f3674f92ba7b40d3d7e69e8c34f34fa78dad3c4b69df234ee7fa75a4d3a6b69cf0f4e5e9a7226d3866e9bee34de5da6b1dd352669a81b4d2f7a66c0d32f76992434c6efa62ead310be980ab4bd93a5e82d2efae976bb4ba41a5c4cd2e02e967374aaafa53f1d296969490f4a2d7a5093d2674e93167496ffa4b37d24c26923cb49155a461ad22c46914ff488c9a413ed203169006347f0ba3ea8d1e7768f29347821a3b32d1d0568e4b34709ba376ed198868c9ef460dda2ef7d167468b01b45649a28c7d143de89e5f44ba1a223dd10d2e885634417fa1e0dd0e20686c3343315a1855d0bdd68566f42965a106fd07c2e83a6b41b5fa0d60d05c4e82a7741401a0739d02fee810874034ba0155cffe3e7fddf3fd0f9fde7cfe7be7f01b3f3a99f933cfc71e7dd433ecbb9f51acfa13e7ce173e6699f14dcf7db67bb073d90b9ea9acf4d1e7a0233c6659e0eecf0246779533bc039dd07cee306770333b6cb9d777ceb13e74cbf3a50d9d188ce89a6738e3398739ca38ce49c671e2f38d159c588ce2996710c3387079c32dce03d66f5b7378d19bb63cdd0366dd2f36c899b435cd9eee6beef35e159aeb1cd70066b3db355119a8cacd438e695333487f9a331cd13ee685bf33c8799de9ccde4e666a33312f99561cc9cc664a133222b98f48cc77666347b30f5f9863acc291660d3f305e39811ccc05f65fe932fb9d97d6fcbdcbe5ece72f2bf97900cbbf265d8232e31d96e2ecb6e765b43b2d4d596948cb443e5a09b2ca3b962d4cb0d7e585372be0595ddccad646566832b27d954fcca9e9654dbb2a48795118ca828653fb329b2994942ca2a7e5121328445941bdca045e4feff27eb393e26c9ead64e6fb2704593754c9a4064c9eb2642593142c9734e4b17f257ed92846c93856498df246a792141c906be47e6723607919c2c8c40645b4f2297191308c89186443af21be790d19c865664287b20d6390567c820ee40993202339003bc7f77e3ef971f3718f948c7b8ce3d1df1e80f8f1d4c7840e3c0431dd7b8eddac76b4e3acc71d3b98e72fc72b2e381d71c0038df1bc6f53e377031b7e18d84ec69df63497b19d638ce3bc654463284718f7f8c748c623e630e371817d8c046c5f6ee2f7b3179058bb18c5cd6e2e4cf165178afacc5798e2b8ef15b818a872c53416296271472f8a221c4f996278e31397f899cbc4ca6e26143123bb88ddec46af622b7310ba38844cc41a4e200f30fd6987ba2c3ccae1e23b0e9e3873e9c38eb61bcf70dd6f86763c336ee195230c767862a4c2f76e16eef0b21f856e9c2aa6614ebf0a1f784ed0c24f561234b08e5d844fcc21aae108ef07cb9839eac1cade0e0f706d2183600c195160bf43057b582ab7c143860965704a0782224c1035e07f5f03d6181c60c0d51e065e7031cb817bbc0afde050eb023c5810b6c080fe034b70121180577c0222e00786ffa277fc78bfc6c5fc89afe0a37efb4bf6ee5fb28afd4557e713bf0bd5f6546fb01d7d628be9cfdf3f32f9bc37cc99be40cdf18a6f88717c052bdf2edef43ef76317ba70bdc8fdedc9af650b7b088bd799deb4cef59117aa87bd1905e89caf3cc179d04bcd7c5e63aaf2c59794cbbca0dde3a4af179578a65bc4d9de105ef028b77f26bbede5dd4b6edd6576bccbb414dd9dbaecbf1763c6bb1855d7496eb8d1757f4baa1cdd4de6ea3f375139ba65add29c2e8d497414bb9eba5cf2bee71a57367eb99b0dcc746e621372f78b968edca7dae4f2f71ed4b8f03dc5e5ae2d8f70f76b86815c2a32e0b3370173b804fdbfbd2dfc3d6fc72b7cf75bd022dda796e9d0b7253db8152db6376da3bb6c3ddb5766d9bcb6cb39b64465b176ed84856bdbdb5e6adadd76d65916b1dcb58025a9372d47db6a20cb4f9cda56f6d21e768e10b468cda28ced108568749b422eda09a6cf7116798eb3acb59ce62cdf3166c95b3548d99e26cc2e165d58b2b955943bec9b9b64bb5b2554592236c8eff64234b1de758e25ac6f056355ab1882d8b70ac572762a7ab1424d88242c35ff610e1b062bd823aec0af95f1b8af716d7b3fabcbb55e375af121577f6abb8775db05aebb05753beba76d5c89fae13256eb66b6e1b5b5c8ad8fad6b876b57175a3c6acf47566a76b2d5159003ac554560fa6b051d5737aab7a855ac86acb0756146aae81d568a6ab175555dcaa4685511aea85e553b8ca9d07d4ca4ea5c1b52c89a9276548d92a3d8f51bb0a892bd4367ea0e9550282a7ed953e9e29de274ea24a7296d387669b64d4d2b2a65eed321b696e034b37aa58da52b89a9432749df2a4e105261e2917174822da4024d1f2028f53347106a378c518dae8b31d44b88a23bdd0fd3e87663434faa164e50a1928440d41b9aa097ad020127fe4d3f3ec9f569cf8fbe7be9d3d13f9e770cf1ef27810d3bbad9dc9f4eb3da73bed39b6e9cb2cce3aaa70dcf3844d9be37cdd1f66ce2335ee69ae14cd4f826970533d5a99a5e4c693662e9f3051a97debcbd66a5d1f32e29596ad2cb074a576352b7b895874ca8c765313529184943624a0c9a4e19f26d1792d1c492b26485e92330c91373c87ad242479205918fa2cc79cba3bc8f1d9c98e178c6d3a23264b189398c21bc5e86a2ab4713a8289a7bc4a71223151112df8809fc3bce21b9870bd0085b3ec28a8212a3308e3f8402dc1549204ecb01f81807bdc01d5dfbaa8fd4a67dd01be79bdf16fef6e327a7e03d1559e1e1ef03bd770603b2219cda8ce511e72153389389c2b22df5ff
private def sqMenu47a : ℕ := 0xc30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30ce38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e0410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410820820820820820820820820820820820820820820820820820820820820821041041041041041041041041041041041041451451451451451451451451451451451451451451861861861861861861861861861861861861871c71c71c71c71c71c71c71c71c720820820820820824924924924924928a28a28a28b2cb2cc30c30c30d34d3cf4104104514514924d3515556597
private def sqMenu48a : ℕ := 0x30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c338e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e0410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410820820820820820820820820820820820820820820820820820820820820820820820820820820820821041041041041041041041041041041041041041041051451451451451451451451451451451451451451451451451461861861861861861861861861861861861861861861871c71c71c71c71c71c71c71c71c71c71c71c71c820820820820824924924924924924924924a28a28a28a28a2cb2cb2cb30c30c30d34d34f3d04104104514514924934d3514555596618619659
private def sqMenu49a : ℕ := 0x30c30030c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c338e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e3810410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410420820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820821041041041041041041041041041041041041041041041041041041041051451451451451451451451451451451451451451451451451451451451451861861861861861861861861861861861861861861861861861861871c71c71c71c71c71c71c71c71c71c71c71c71c71c720820820820820820820820924924924924924924924924a28a28a28a28a28a28b2cb2cb2cb30c30c30c30c34d34f3cf4104104104514514524924934d35145555565965d7618659659659659
private def sqMenu50a : ℕ := 0x30c00000000030c30000000c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30ce0ce38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e0410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820841041041041041041041041041041041041041041041041041041041041041041041451451451451451451451451451451451451451451451451451451451451451451451451451461861861861861861861861861861861861861861861861861861861861861861861c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c720820820820820820820820820824924924924924924924924924924924a28a28a28a28a28a28a28b2cb2cb2cb30c30c30c30c30c34d34d34d3cf3d04104104104114514514924924d34d34d45145555565975d761861965965965965969a69a69a
private def sqMenu51a : ℕ := 0x30c30000000c30c30c30000030c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30ce38e38e0ce38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e0410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410420820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820821041041041041041041041041041041041041041041041041041041041041041041041041041041041451451451451451451451451451451451451451451451451451451451451451451451451451451451451451861861861861861861861861861861861861861861861861861861861861861861861861861861861c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c820820820820820820820820820820820924924924924924924924924924924924928a28a28a28a28a28a28a28b2cb2cb2cb2cb2cb2cc30c30c30c30c30d34d34d34f3cf3d04104104104104514514514524924924d34d35145145555565965975d75d865965965965965965969a69a69a69a69a
private def sqMenu51b : ℕ := 0x30c30c30c30000000000000000c30c30c30c30c30c30000000030c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30ce0ce38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e0413813810410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820840821041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451861861861861861861861861861861861861861861861861861861861861861861861861861861861861861c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c820820820820820820820820820820820924924924924924924924924924924924924924924a28a28a28a28a28a28a28a28a2cb2cb2cb2cb2cc30c30c30c30c30c30c30c34d34d34d34f3d04104104104104114514514514514924924934d34d34d45145155565965965d75d861865965965965965965965a69a69a69a69a69a69a
private def sqMenu52a : ℕ := 0xc30c30c30c30c30c30c30c30000000000030c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c33830c30c33830c338e0ce38e38338e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e0410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410420820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820840841021041041041041041041041041041041041041041041041041041041041041041041041041041041041041041051451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c820820820820820820820820820820820820924924924924924924924924924924924924924924924928a28a28a28a28a28a28a28a28b2cb2cb2cb2cb2cb2cb30c30c30c30c30c30c34d34d34d34d34d3cf3cf3d04104104104104514514514514524924924924d34d34d35145145155555965965d75d861861965965965965965965965969a69a69a69a69a69a69a69b
private def sqMenu52b : ℕ := 0xc30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30ce3830c30ce38e0c30ce38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e3813810410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410420820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820840820841041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041051451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451451861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861871c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c820820820820820820820820820820820820820824924924924924924924924924924924924924924924924924928a28a28a28a28a28a28a28a28a28a28b2cb2cb2cb2cb2cb2cb30c30c30c30c30c30c30c30d34d34d34d3cf3cf3cf4104104104104104104104514514514514924924934d34d34d34d35145145155555565965965d75d861861965965965965965965965969a69a69a69a69a69a69a69a69b6db6db
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 65536 in
private theorem funds73 :
    know boxPlan73.first (roster 97 24000) log73 = true ∧
    SquareList.paid boxPlan73 97 24000 log73 sqMenu47a = (24012719,5762228559300681) ∧
    SquareList.paid boxPlan73 97 24000 log73 sqMenu48a = (23171770,8009243854199907) ∧
    SquareList.paid boxPlan73 97 24000 log73 sqMenu49a = (22524000,10862464686625407) ∧
    SquareList.paid boxPlan73 97 24000 log73 sqMenu50a = (21872087,15631893247100676) ∧
    SquareList.paid boxPlan73 97 24000 log73 sqMenu51a = (21522314,19641670579547310) ∧
    SquareList.paid boxPlan73 97 24000 log73 sqMenu51b = (21323124,22738794550684117) ∧
    SquareList.paid boxPlan73 97 24000 log73 sqMenu52a = (21134192,26498703907128305) ∧
    SquareList.paid boxPlan73 97 24000 log73 sqMenu52b = (20910206,32192014423913730) := by decide +kernel
theorem squares47a : FarSpan boxPlan73 true 97 24000 24012719 5762228559300681 :=
  SquareList.priced (logs:=log73) (codes:=sqMenu47a) (by decide) (by decide) funds73.1 funds73.2.1
theorem squares48a : FarSpan boxPlan73 true 97 24000 23171770 8009243854199907 :=
  SquareList.priced (logs:=log73) (codes:=sqMenu48a) (by decide) (by decide) funds73.1 funds73.2.2.1
theorem squares49a : FarSpan boxPlan73 true 97 24000 22524000 10862464686625407 :=
  SquareList.priced (logs:=log73) (codes:=sqMenu49a) (by decide) (by decide) funds73.1 funds73.2.2.2.1
theorem squares50a : FarSpan boxPlan73 true 97 24000 21872087 15631893247100676 :=
  SquareList.priced (logs:=log73) (codes:=sqMenu50a) (by decide) (by decide) funds73.1 funds73.2.2.2.2.1
theorem squares51a : FarSpan boxPlan73 true 97 24000 21522314 19641670579547310 :=
  SquareList.priced (logs:=log73) (codes:=sqMenu51a) (by decide) (by decide) funds73.1 funds73.2.2.2.2.2.1
theorem squares51b : FarSpan boxPlan73 true 97 24000 21323124 22738794550684117 :=
  SquareList.priced (logs:=log73) (codes:=sqMenu51b) (by decide) (by decide) funds73.1 funds73.2.2.2.2.2.2.1
theorem squares52a : FarSpan boxPlan73 true 97 24000 21134192 26498703907128305 :=
  SquareList.priced (logs:=log73) (codes:=sqMenu52a) (by decide) (by decide) funds73.1 funds73.2.2.2.2.2.2.2.1
theorem squares52b : FarSpan boxPlan73 true 97 24000 20910206 32192014423913730 :=
  SquareList.priced (logs:=log73) (codes:=sqMenu52b) (by decide) (by decide) funds73.1 funds73.2.2.2.2.2.2.2.2
end ChenLoghat.Wide.Allowance
end

/- Wide47Billing -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam.Sheet
open Real Finset ChenLoghat ChenLoghat.WindowWide SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Targets
variable {x : Sheet} {k d : ℕ}
def qFar (x : Sheet) := x.farQ.fast x.n
def rFar (x : Sheet) := x.farR.fast x.n
def rrFar (x : Sheet) := top (x.rFar (x.rFar x.L)) (x.rFar (x.rFar x.H))
def rqFar (x : Sheet) := top (x.rFar (x.qFar x.L)) (x.rFar (x.qFar x.H))
def quoteFar (x : Sheet) (k : ℕ) := x.qFar x.rrFar k + 3*x.rFar x.rqFar k
def FarReady (x : Sheet) :=
  x.farQ.Ready x.n x.L ∧ x.farQ.Ready x.n x.H ∧ x.farR.Ready x.n x.L ∧ x.farR.Ready x.n x.H ∧
  x.farR.Ready x.n (x.qFar x.L) ∧ x.farR.Ready x.n (x.qFar x.H) ∧
  x.farR.Ready x.n (x.rFar x.L) ∧ x.farR.Ready x.n (x.rFar x.H) ∧
  x.farQ.Ready x.n x.rrFar ∧ x.farR.Ready x.n x.rqFar
theorem quoteFar_eq (h : x.FarReady) (hk : k<x.n) :
    budget x.farQ x.farR x.L x.H k = x.quoteFar k := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := h
  have xl : Align x.n x.L x.L := Align.same _ _
  have xu : Align x.n x.H x.H := Align.same _ _
  have hq : Align x.n
      (x.farQ.run (fun t => max (x.farR.run (x.farR.run x.L) t) (x.farR.run (x.farR.run x.H) t)))
      (x.qFar x.rrFar) :=
    ((((xl.run c).run g).sup ((xu.run d).run h)).run i)
  have hr : Align x.n
      (x.farR.run (fun t => max (x.farR.run (x.farQ.run x.L) t) (x.farR.run (x.farQ.run x.H) t)))
      (x.rFar x.rqFar) :=
    ((((xl.run a).run e).sup ((xu.run b).run f)).run j)
  exact congrArg₂ Nat.add (hq k hk) (congrArg (3 * ·) (hr k hk))
def FarPrices (x : Sheet) := ∀ i : Fin (x.hi-x.lo+1),
    3*(x.lo+i.val)*x.quoteFar (x.lo+i.val-x.a-x.u-x.u)*1000000 ≤ 8*64*E^4*x.due i.val
structure VerifiedTail (x : Sheet) : Prop where
  legal : x.Broad
  fees : x.FarReady
  pays : x.FarPrices
theorem VerifiedTail.pay (h : x.VerifiedTail) (hd : x.lo ≤ d) (hd' : d ≤ x.hi) :
    3*d*budget x.farQ x.farR x.L x.H (d-x.a-x.u-x.u)*1000000 ≤ 8*64*E^4*x.due (d-x.lo) := by
  have hp := h.pays ⟨d-x.lo,by omega⟩
  simp only [show x.lo+(d-x.lo)=d by omega] at hp
  rw [quoteFar_eq h.fees (by unfold n;omega)]
  exact hp
variable {N v : ℕ}
theorem VerifiedTail.primary (h : x.VerifiedTail) (hv : Checked x.C x.low x.high v)
    (g : GRH) (hN : 0 < N) (c : Cell) (hc : Follows x c)
    (hd : x.lo ≤ d) (hd' : d ≤ x.hi) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N ((x.z:ℝ)/16) ((x.k:ℝ)/64),
      μ q = if q ≤ x.U then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N ((x.z:ℝ)/16) ((x.k:ℝ)/64),
      μ q * Blend.flow1 c q (fun m => WindowWide.kernel c.b ((m:ℝ)/N))) ≤
      (x.due (d-x.lo):ℝ)/1000000 := by
  have hbc : c.b ≤ (x.C:ℝ) := by
    have h' := hd'.trans h.legal.2.2.2.2
    have h₁ : (d:ℝ) ≤ 64*x.C := by exact_mod_cast h'
    linarith
  refine normalized E_pos c.bpos.le hb ?_ (h.pay hd hd')
  rw [tri_eq (x:=x) N c μ hμ]
  exact hv.total hN c.bpos hbc (bound_q g h.legal N) (bound_r g h.legal hc)
    (above_q x N) (above_r hc) h.fees.1.1 h.fees.2.1.1 hi hl
end SignedReflection.Reciprocal.Micro.Joint.Beam.Sheet
end
end

/- Wide47Bills73 -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
def sheet47a : Sheet :=
  ⟨73,1026,987,32,233,2945,3008,56,lo56,hi56,
    0x3ad980003ab7b0003a95e0003a7410003a5240003a3080003a0eb00039ed000039cb400039a990003987e00039663000394490003922f0003901500038dfb00038be2000389c9000387b000038598000383800003816800037f5000037d3900037b220003790b000376f5000374df000372c9000370b400036e9e00036c8a00036a75000368610003664d00036439000362250003601200035e0000035bed000359db000357c9000355b7000353a60003519500034f8400034d7400034b64000349540003474500034536000343270003411800033f0a00033cfc00033aee000338e1000336d4000334c8000332bb000330af00032ea400032c9800032a8d⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 190000000 in
theorem certified47a : sheet47a.VerifiedTail := by
  constructor
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.FarReady Grid.Ready
    decide +kernel
  · unfold Sheet.FarPrices
    decide +kernel
def sheet48a : Sheet :=
  ⟨73,1026,1014,32,233,3009,3072,56,lo56,hi56,
    0x3a2e40003a0d200039ec000039caf00039a9e0003988d0003967c0003946c0003925c0003904c00038e3d00038c2e00038a1f0003881000038602000383f4000381e600037fd800037dcb00037bbe000379b2000377a5000375990003738d0003718200036f7600036d6b00036b61000369560003674c00036542000363390003613000035f2700035d1e00035b150003590d00035706000354fe000352f7000350f000034ee900034ce300034add000348d7000346d2000344cd000342c8000340c300033ebf00033cbb00033ab7000338b4000336b1000334ae000332ac000330aa00032ea800032ca600032aa5000328a4000326a4000324a4000322a4⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 190000000 in
theorem certified48a : sheet48a.VerifiedTail := by
  constructor
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.FarReady Grid.Ready
    decide +kernel
  · unfold Sheet.FarPrices
    decide +kernel
def sheet49a : Sheet :=
  ⟨73,1026,1046,32,397,3073,3136,56,lo56,hi56,
    0x382ae000380ac00037ea900037ca700037aa5000378a4000376a2000374a1000372a0000370a000036ea000036ca000036aa0000368a1000366a1000364a3000362a4000360a600035ea800035caa00035aac000358af000356b2000354b6000352b9000350bd00034ec100034cc600034acb000348d0000346d5000344db000342e1000340e700033eed00033cf400033afb000339030003370a000335120003331a0003312300032f2c00032d3500032b3e00032948000327520003255c000323670003217200031f7d00031d8800031b94000319a0000317ad000315b9000313c7000311d400030fe100030def00030bfe00030a0c0003081b0003062a⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 190000000 in
theorem certified49a : sheet49a.VerifiedTail := by
  constructor
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.FarReady Grid.Ready
    decide +kernel
  · unfold Sheet.FarPrices
    decide +kernel
def sheet50a : Sheet :=
  ⟨73,1026,1078,32,397,3137,3200,56,lo56,hi56,
    0x3691d00036728000365330003633e0003614a00035f5600035d6200035b6e0003597b0003578800035595000353a3000351b000034fbe00034dcd00034bdb000349ea000347f90003460900034418000342280003403800033e4900033c5a00033a6b0003387c0003368e000334a0000332b2000330c400032ed700032cea00032afd0003291100032725000325390003234d0003216200031f7700031d8c00031ba2000319b8000317ce000315e4000313fb000312120003102900030e4100030c5900030a710003088a000306a2000304bc000302d5000300ef0002ff090002fd230002fb3d0002f9580002f7740002f58f0002f3ab0002f1c70002efe3⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 190000000 in
theorem certified50a : sheet50a.VerifiedTail := by
  constructor
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.FarReady Grid.Ready
    decide +kernel
  · unfold Sheet.FarPrices
    decide +kernel
def sheet51a : Sheet :=
  ⟨73,1026,1094,32,677,3201,3232,56,lo56,hi56,
    0x35d8b00035b9c000359ae000357bf000355d1000353e3000351f50003500800034e1b00034c2e00034a4100034855000346690003447d00034292000340a700033ebc00033cd100033ae6000338fc00033712000335290003333f0003315600032f6e00032d8500032b9d000329b5000327cd000325e6000323ff00032218⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 190000000 in
theorem certified51a : sheet51a.VerifiedTail := by
  constructor
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.FarReady Grid.Ready
    decide +kernel
  · unfold Sheet.FarPrices
    decide +kernel
def sheet51b : Sheet :=
  ⟨73,1026,1110,32,677,3233,3264,56,lo56,hi56,
    0x351a100034fb800034dd000034be800034a0000034818000346310003444a000342630003407c00033e9600033cb000033aca000338e5000337000003351b000333360003315200032f6d00032d8a00032ba6000329c3000327e0000325fd0003241a000322380003205600031e7400031c9300031ab2000318d1000316f0⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 190000000 in
theorem certified51b : sheet51b.VerifiedTail := by
  constructor
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.FarReady Grid.Ready
    decide +kernel
  · unfold Sheet.FarPrices
    decide +kernel
def sheet52a : Sheet :=
  ⟨73,1026,1126,32,677,3265,3296,56,lo56,hi56,
    0x3460a00034427000342450003406300033e8100033ca000033abf000338de000336fd0003351c0003333c0003315c00032f7d00032d9d00032bbe000329e0000328010003262300032445000322670003208a00031eac00031ccf00031af3000319160003173a0003155e00031383000311a800030fcd00030df200030c17⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 190000000 in
theorem certified52a : sheet52a.VerifiedTail := by
  constructor
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.FarReady Grid.Ready
    decide +kernel
  · unfold Sheet.FarPrices
    decide +kernel
def sheet52b : Sheet :=
  ⟨73,1026,1142,30,677,3297,3328,56,lo56,hi56,
    0x33f2400033d4700033b690003398d000337b0000335d4000333f70003321c0003304000032e6500032c8a00032aaf000328d4000326fa00032520000323460003216d00031f9400031dbb00031be200031a0a000318310003165a00031482000312ab000310d400030efd00030d2600030b500003097a000307a4000305cf⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 190000000 in
theorem certified52b : sheet52b.VerifiedTail := by
  constructor
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.FarReady Grid.Ready
    decide +kernel
  · unfold Sheet.FarPrices
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
end

/- Wide47Bills79 -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
def sheet53a : Sheet :=
  ⟨79,1120,1120,30,499,3329,3360,56,lo56,hi56,
    0x37f5200037d7200037b92000379b3000377d3000375f400037416000372370003705900036e7b00036c9d00036ac0000368e300036706000365290003634d0003617100035f9500035db900035bde00035a03000358280003564e000354740003529a000350c000034ee700034d0e00034b350003495d00034785000345ad⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 190000000 in
theorem certified53a : sheet53a.VerifiedTail := by
  constructor
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.FarReady Grid.Ready
    decide +kernel
  · unfold Sheet.FarPrices
    decide +kernel
def sheet53b : Sheet :=
  ⟨79,1120,1131,30,499,3361,3392,56,lo56,hi56,
    0x3899b000387bc000385de00038400000382230003804500037e6800037c8b00037aaf000378d2000376f60003751a0003733e0003716300036f8800036dad00036bd2000369f80003681e000366440003646a00036291000360b800035edf00035d0700035b2f000359570003577f000355a7000353d0000351f900035023⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 190000000 in
theorem certified53b : sheet53b.VerifiedTail := by
  constructor
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.FarReady Grid.Ready
    decide +kernel
  · unfold Sheet.FarPrices
    decide +kernel
def sheet54a : Sheet :=
  ⟨79,1120,1147,30,499,3393,3424,56,lo56,hi56,
    0x37d7d00037ba5000379cd000377f50003761d000374460003726e0003709700036ec000036cea00036b140003693e0003676800036592000363bd000361e80003601300035e3f00035c6a00035a97000358c3000356ef0003551c000353490003517700034fa400034dd200034c0000034a2f0003485d0003468c000344bb⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 190000000 in
theorem certified54a : sheet54a.VerifiedTail := by
  constructor
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.FarReady Grid.Ready
    decide +kernel
  · unfold Sheet.FarPrices
    decide +kernel
def sheet54b : Sheet :=
  ⟨79,1120,1159,28,499,3425,3456,56,lo56,hi56,
    0x383310003815c00037f8700037db300037bdf00037a0b000378380003766400037491000372be000370ec00036f1900036d4700036b75000369a3000367d2000366000003642f0003625f0003608e00035ebe00035cee00035b1e0003594f0003577f000355b0000353e2000352130003504500034e7700034ca900034adc⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 190000000 in
theorem certified54b : sheet54b.VerifiedTail := by
  constructor
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.FarReady Grid.Ready
    decide +kernel
  · unfold Sheet.FarPrices
    decide +kernel
def sheet55a : Sheet :=
  ⟨79,1120,1175,28,971,3457,3488,56,lo56,hi56,
    0x3776500037596000373c7000371f90003702a00036e5c00036c8e00036ac1000368f300036726000365590003638c000361c000035ff300035e2700035c5b00035a90000358c4000356f90003552e000353640003519900034fcf00034e0500034c3c00034a72000348a9000346e0000345180003434f0003418700033fbf⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 190000000 in
theorem certified55a : sheet55a.VerifiedTail := by
  constructor
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.FarReady Grid.Ready
    decide +kernel
  · unfold Sheet.FarPrices
    decide +kernel
def sheet55b : Sheet :=
  ⟨79,1120,1191,28,971,3489,3520,56,lo56,hi56,
    0x36be800036a1f000368550003668c000364c3000362fb0003613200035f6a00035da200035bda00035a130003584c00035684000354be000352f70003513100034f6b00034da500034bdf00034a1a0003485500034690000344cb000343070003414300033f7f00033dbb00033bf800033a3400033872000336af000334ec⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 190000000 in
theorem certified55b : sheet55b.VerifiedTail := by
  constructor
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.FarReady Grid.Ready
    decide +kernel
  · unfold Sheet.FarPrices
    decide +kernel
def sheet56a : Sheet :=
  ⟨79,1120,1207,28,971,3521,3552,56,lo56,hi56,
    0x360b600035ef200035d2e00035b6a000359a6000357e3000356200003545d0003529b000350d800034f1600034d5400034b93000349d1000348100003464f0003448e000342ce0003410e00033f4e00033d8e00033bce00033a0f0003385000033691000334d3000333140003315600032f9900032ddb00032c1e00032a61⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 190000000 in
theorem certified56a : sheet56a.VerifiedTail := by
  constructor
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.FarReady Grid.Ready
    decide +kernel
  · unfold Sheet.FarPrices
    decide +kernel
def sheet56b : Sheet :=
  ⟨79,1120,1223,28,971,3553,3584,56,lo56,hi56,
    0x355cc0003540d0003524e0003509000034ed100034d1300034b5600034998000347db0003461e00034461000342a4000340e800033f2c00033d7000033bb4000339f80003383d00033682000334c70003330d0003315300032f9800032ddf00032c2500032a6c000328b3000326fa0003254100032389000321d100032019⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 190000000 in
theorem certified56b : sheet56b.VerifiedTail := by
  constructor
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.FarReady Grid.Ready
    decide +kernel
  · unfold Sheet.FarPrices
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
end

/- LoghatDeepFirm -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open Second.Early ShortBesselRow
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board} {r : ShortBesselRow}
open Bounds Bounds.Band
open ChenLoghat (inactiveMark rho)
open ChenLoghat.Blend (flow1 charge shortPrimes ramp)
open SignedReflection.Targets (GRH)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Checked)
open SpectralChen.Intervals.Fourier (mass spacing)
namespace Stage
variable {j : Stage} {u : Budget}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
structure Verified (j : Stage) : Prop where
  exactMask : j.b.Exact
  split : j.fit
  cost : j.balanced
  prices : j.b.x.VerifiedTail
  beam : ∃ n : ℕ, Checked j.b.x.C j.b.x.low j.b.x.high n
  kernel : ∀ c : Cell, GRH → c.Y = j.b.y → c.h = j.b.h → c.hi ≤ j.b.peak → c.Y ≤ c.U →
    ∀ d : ℕ, c.T5 d (j.b.r.H:ℝ) (j.b.r.C:ℝ)
  mass_le : GRH → ∀ N : ℕ, SpectralChen.Intervals.Fourier.mass (shortPrimes N j.b.Z j.b.stop) ≤ (j.b.r.S:ℝ)
  spacing_le : GRH → ∀ N : ℕ, spacing (shortPrimes N j.b.Z j.b.stop) ⌊exp j.b.stop⌋₊ ≤
    (j.b.r.T:ℝ)*exp j.b.stop
namespace Verified
variable (a : j.Verified) (x : j.b.Step N d)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem main_estimate (g : GRH) :
    j.b.gain * ((a.exactMask.board x.pane).L N (fun _ => 1)/((N:ℝ)/6)) ≤ j.b.price d := by
  rw [a.exactMask.principal_eq]
  obtain ⟨k,hk⟩ := a.beam
  have hn := x.size
  exact a.prices.primary hk g (by omega) x.pane x.follows x.start x.stop le_rfl x.hi x.lo
    (adjust j.b.P) (fun _ hq => a.exactMask.adjust_eq (N:=N) (c:=x.pane) hq)
include a in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma location : j.b.stop = (j.b.r.endLog:ℝ) := by
  unfold Band.stop ShortBesselRow.endLog
  rw [a.cost.2.1]
  push_cast
  rfl
include a
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem short_bound (g : GRH) (hp : 2*j.b.due N d ≤ v j.b.outside) :
    (∑ q ∈ shortPrimes N j.b.Z j.b.stop,
      flow1 x.pane q (bill (a.exactMask.board x.pane) N j.e.S j.outer q)) ≤
      B .first N (exp j.b.Z) * (j.b.due N d + inactiveMark N j.b.outside.toFinset/2) := by
  let w := a.exactMask.board x.pane
  have hn : 0 < N := by have := x.size; omega
  have h₂ : 2 ≤ w.z := le_trans (by norm_num : (2:ℝ) ≤ 11) a.exactMask.q_upper
  have hs := controls a.split a.exactMask x
  have hf := j.e.known_shelf (c:=w) (r:=j.b.r) (a:=log N) (N:=N) a.cost.1 hn h₂ (le_refl _)
    (a.kernel x.pane g rfl rfl x.central.1 x.central.2) (a.mass_le g N) (a.spacing_le g N)
  have he : w.endpoint = (j.b.r.endLog:ℝ) := a.location
  have hb : w.b ≤ (j.b.x.hi:ℝ)/64 := div_le_div_of_nonneg_right x.ceiling (by norm_num)
  have hM : 0 ≤ j.b.price d := by unfold price; positivity
  have hcost := funded (a:=w) (j:=j) (N:=N) (M:=j.b.price d) a.exactMask a.cost hM hs he hb hf
    (a.main_estimate x g)
  have hnd : (j.inner++j.e.base).Nodup := by rw [a.split.1]; exact a.exactMask.nodup
  exact Bounds.calibrated (a:=w) (N:=N) (K:=j.e.base) (I:=j.inner) (D:=j.b.outside) (E:=j.b.due N d)
    (U:=j.b.x.U) (cap:=j.b.gain) (by have := x.size; omega) hs hnd (frame a.split a.exactMask) hp hcost
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem direct (g : GRH) (hc : u.check j.b = true)
    (ht : (j.b.x.hi:ℝ)/64 - 0.287 - 2*((j.b.x.u:ℝ)/64) ≤ j.b.stop) :
    charge N (exp j.b.Z) (ramp x.pane) ≤ B .first N (exp j.b.Z) *
      (u.reflected j.b N d + inactiveMark N j.b.outside.toFinset/2) := by
  have hs := controls a.split a.exactMask x
  have hr := x.region ht
  have hx := hr.local_bound
    (K:=bill (a.exactMask.board x.pane) N j.e.S j.outer)
    (fun q _ n => hs.bill_nonneg q n)
    (fun _ ht _ hq _ hr' _ hs' => hs.covers hr.upper ht hq hr' hs')
  refine (hx.trans (a.short_bound x g (u.under x hc))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (B_pos (le_trans (by decide) x.size) _ _).le
  exact add_le_add (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ u.high d/1000000000)) le_rfl
end Verified
end Stage
end Second.Frames.Window.Deep
end
end

/- Wide47Cuts -/
section
noncomputable section
namespace ChenLoghat.WindowWide
open Real SpectralChen.Intervals.Fourier SignedReflection.Targets
set_option maxRecDepth 65536 in
set_option maxHeartbeats 75000000 in
theorem arc1026 : Space.Arc.TailBill 73 1026 1245294 157509 := by
  apply Wide.Allowance.SpanMemo.arc
  unfold Wide.Allowance.SpanMemo.tail
  decide +kernel
theorem short47_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (73/16) (1026/64)) ≤ 1.245294 := by
  have h := (arc1026.apply g N).1
  norm_num at h ⊢
  exact h
theorem short47_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (73/16) (1026/64)) ⌊exp (1026/64)⌋₊ ≤
    0.157509 * exp (1026/64) := by
  have h := (arc1026.apply g N).2
  norm_num at h ⊢
  exact h
theorem short47_ceiling : exp (1026/64) ≤ 9168186 := by
  have h := Second.Frames.exp_lt_integer (a:=1026) (b:=64) (n:=9168186)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 65536 in
set_option maxHeartbeats 75000000 in
theorem arc1120 : Space.Arc.TailBill 79 1120 1247599 143132 := by
  apply Wide.Allowance.SpanMemo.arc
  unfold Wide.Allowance.SpanMemo.tail
  decide +kernel
theorem short53_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (79/16) (1120/64)) ≤ 1.247599 := by
  have h := (arc1120.apply g N).1
  norm_num at h ⊢
  exact h
theorem short53_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (79/16) (1120/64)) ⌊exp (1120/64)⌋₊ ≤
    0.143132 * exp (1120/64) := by
  have h := (arc1120.apply g N).2
  norm_num at h ⊢
  exact h
theorem short53_ceiling : exp (1120/64) ≤ 39824785 := by
  have h := Second.Frames.exp_lt_integer (a:=1120) (b:=64) (n:=39824785)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
end ChenLoghat.WindowWide
end
end

/- LoghatBoundsPanel47a -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.WindowWide
open ChenLoghat.Wide
namespace Case47a
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet47a
  r := ⟨1026,9168186,1245294000,157509000,287270000,878420000,
    #[1048166071246, 1406276096573, 1524623368726, 1676468526039, 1730934060790, 1877898821726, 2029645794027, 2084111268858, 2148016319545, 2202553706263, 2354891628279, 2499191327185, 2553761092840, 2706077887999, 2824575650183, 3174686868429],
    #[1146292004039, 2088772680037, 2435726917183, 2915862455861, 3098397810432, 3708557093182, 4297145375989, 4518514936082, 4794387338759, 5029033588534, 5719426664537, 6501287649957, 6774585971309, 7572573326787, 8231949068830, 10409277320033]⟩
  inside := [89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]
  outside := [233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97]
  top := 96
  first := 97
  coeff := 88944
  error := 26239295
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (96:ℝ)-1 ≤ z73
    norm_num
    exact z73_range.1
  change exp (73/16) < (96:ℝ)
  exact z73_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2945)
  · exact (by decide : 700 ≤ 987)
  · exact (by decide : 0 < 32)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet47a]
set_option maxHeartbeats 2250000 in
def family : Deep.Family where
  base := [13, 11, 7, 5, 3]
  levels := [3, 15, 21, 33, 39, 105, 165, 195, 231, 273, 429, 1155, 1365, 2145, 3003, 15015]
  three := by decide
  primes := by decide +kernel
set_option maxHeartbeats 2250000 in
def stage : Deep.Stage := ⟨panel,family,[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17]⟩
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem fit : stage.fit := by decide +kernel
set_option maxHeartbeats 285000000 in
set_option maxRecDepth 65536 in
theorem balance : stage.balanced := by
  apply Deep.fast_checked
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : stage.Verified := by
  refine ⟨exact_panel,fit,balance,certified47a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1019/64 := by rw [hy]; norm_num [stage,Band.y,panel,sheet47a]
    have h₂ : c.h = 32/64 := by rw [hh]; norm_num [stage,Band.h,panel,sheet47a]
    have h₃ : c.hi ≤ 27.228625 := hv.trans (by
      norm_num [stage,Band.peak,Band.aux,Band.Z,Band.h,panel,sheet47a])
    have h₄ := c.wide_T5_47a g h₁ h₂ h₃ hc d
    norm_num [stage,panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short47_mass g N
    norm_num [stage,panel,sheet47a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short47_spacing g N
  norm_num [stage,panel,sheet47a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case47a
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel48a -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.WindowWide
open ChenLoghat.Wide
namespace Case48a
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet48a
  r := ⟨1026,9168186,1245294000,157509000,283920000,869890000,
    #[1037637077348, 1391562145760, 1508532329622, 1658611365255, 1712443395955, 1857686881019, 2007668242619, 2061499983056, 2124660194298, 2178562832160, 2329126824233, 2471739857794, 2525674307652, 2676217117836, 2793334104794, 3139362504251],
    #[1123232572540, 2045055060908, 2384371155583, 2853895595127, 3032385426674, 3628867735846, 4204328780185, 4420752164402, 4690445217225, 4919837512766, 5594743405671, 6358942653664, 6626090810515, 7406095840517, 8050585989936, 10178602476978]⟩
  inside := [89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]
  outside := [233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97]
  top := 96
  first := 97
  coeff := 88944
  error := 26193248
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (96:ℝ)-1 ≤ z73
    norm_num
    exact z73_range.1
  change exp (73/16) < (96:ℝ)
  exact z73_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3009)
  · exact (by decide : 700 ≤ 1014)
  · exact (by decide : 0 < 32)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet48a]
set_option maxHeartbeats 2250000 in
def family : Deep.Family where
  base := [13, 11, 7, 5, 3]
  levels := [3, 15, 21, 33, 39, 105, 165, 195, 231, 273, 429, 1155, 1365, 2145, 3003, 15015]
  three := by decide
  primes := by decide +kernel
set_option maxHeartbeats 2250000 in
def stage : Deep.Stage := ⟨panel,family,[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17]⟩
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem fit : stage.fit := by decide +kernel
set_option maxHeartbeats 285000000 in
set_option maxRecDepth 65536 in
theorem balance : stage.balanced := by
  apply Deep.fast_checked
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : stage.Verified := by
  refine ⟨exact_panel,fit,balance,certified48a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1046/64 := by rw [hy]; norm_num [stage,Band.y,panel,sheet48a]
    have h₂ : c.h = 32/64 := by rw [hh]; norm_num [stage,Band.h,panel,sheet48a]
    have h₃ : c.hi ≤ 27.806750 := hv.trans (by
      norm_num [stage,Band.peak,Band.aux,Band.Z,Band.h,panel,sheet48a])
    have h₄ := c.wide_T5_48a g h₁ h₂ h₃ hc d
    norm_num [stage,panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short47_mass g N
    norm_num [stage,panel,sheet48a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short47_spacing g N
  norm_num [stage,panel,sheet48a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case48a
end Second.Frames.Window.Bounds
end
end
