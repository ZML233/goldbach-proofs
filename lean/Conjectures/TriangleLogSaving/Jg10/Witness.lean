import Conjectures.TriangleLogSaving.Jg10.Screen

namespace Jg10
open Finset
open Puncture (I)

set_option maxHeartbeats 2000000 in
def wTable : List (List ℤ) :=
  [
  [-70,84,84,-98,-199,230,-663,213,112,213,128,-216,-216,-114,-639,-114,-1224,112,677,653,677,-184,333,198,-319,-56,1261,-1247,70,-319,198,70,-42,-1247,607,-593,-926,-593,940,940,56,-1422,2485,-183,-2471,1436,1436,197,56,-70,197,84,-1266,1280,870,-856,1280,-2471,129,-115,-115,-856,127,-523,84,1380,-113,-1366,-113,-70,1224,537,-1366,84,-286,-1210,84,-56,300,300,537,70,-1210,-389,70,-56,-801,403,815,-534,70,815,731,403,68,70,-717,561,-42,-876,665,-717,120,-895,-1357,56,-152,1922,56,-533,-84,393,-459,98,1205,98,-70,186,1137,-1120,84,-553,-721,-2338,84,294,-84,98,410,98,-56,-759,-229,333,70,-393,1097,473,70,-56,70,834,651,-606,920,541,-2467,70,577,-1155,593,1169,1157,-647,1169,-564,-2,83,508,2179,377,-296,450,-56,878,-793,70,-586,-1466,70,422],
  [150,-180,-180,210,-1789,1139,2014,1759,-240,1759,-1066,-1169,-1169,1036,1439,1036,-1469,-240,-2044,-1469,-2044,1186,-600,-1216,570,120,-1349,1319,-150,570,-1216,-150,90,1319,-1894,1864,-73,1864,43,43,-120,-2274,1722,877,-1752,2244,2244,-907,-120,150,-907,-180,-157,127,193,-223,127,-1752,-279,249,249,-223,-757,1844,-180,2364,727,-2394,727,150,247,-1874,-2394,-180,-1019,-277,-180,120,989,989,-1874,-150,-277,720,-150,120,-2116,-750,2086,-481,-150,2086,2266,-750,-1390,-150,-2296,1228,90,255,-687,-2296,583,4226,1945,-120,808,3891,-120,-1400,180,1700,-764,-210,-1229,-210,150,-2637,-1314,2393,-180,2009,-2197,-531,-180,421,180,-210,-2284,-210,120,466,1689,1034,-150,1327,395,-543,-150,120,-150,-3412,-2780,638,2167,-1229,-2448,-150,-76,90,-831,-120,1029,226,-120,-587,725,1635,707,4002,-2472,-2431,661,120,364,1769,-150,1449,-1429,-150,548],
  [-596,606,-378,-70,748,273,-951,-738,80,-738,-6,-263,-263,16,-393,16,403,80,961,403,961,-34,227,44,-217,-40,363,-353,50,-217,44,50,-30,-353,911,-901,-385,-901,395,395,40,-35,1098,-485,-1088,45,45,495,40,-50,495,60,-301,311,345,-335,311,-1088,186,-176,-176,-335,445,-1138,60,5,-435,5,-435,-50,271,1148,5,60,-313,-261,60,-40,323,323,1148,50,-261,-267,50,-40,216,277,-206,429,50,-206,-610,277,323,50,620,293,-30,-213,1081,620,97,-1652,-862,40,-915,167,40,250,-60,-350,-260,70,323,70,-50,1209,403,-858,60,-1001,541,-1318,60,-527,-60,70,1732,70,-40,-751,-1101,170,50,-635,102,1486,50,-40,50,545,845,-519,379,-115,-113,50,621,-30,-72,40,548,-671,40,-1208,703,-643,1168,250,864,-700,-489,-40,-47,-65,50,44,-865,50,485],
  [0,0,0,0,1,-6,7,-1,0,-1,11,6,6,-11,-4,-11,4,0,-7,4,-7,-1,-7,1,7,0,-14,14,0,7,1,0,0,14,-7,7,0,7,0,0,0,4,-3,-1,3,-4,-4,1,0,0,1,0,1,-1,0,0,-1,3,-1,1,1,0,1,3,0,-4,-1,4,-1,0,-1,-3,4,0,6,1,0,0,-6,-6,-3,0,1,7,0,0,1,-7,-1,-4,0,-1,-9,-7,-10,0,9,4,0,8,6,9,5,-9,-3,0,-2,-11,0,1,0,-1,-1,0,-14,0,0,5,-9,9,0,2,3,-7,0,3,0,0,7,0,0,-2,0,1,0,-1,1,3,0,0,0,-3,4,-8,-9,4,18,0,2,0,-5,0,-9,8,0,3,-3,5,-3,-11,-7,1,4,0,-14,-4,0,7,13,0,7],
  [-448,448,448,0,-253,55,-142,253,0,253,27,-55,-55,-27,-107,-27,107,0,142,107,142,-27,398,27,-398,0,107,-107,0,-398,27,0,0,-107,142,-142,69,-142,-69,-69,0,-227,305,42,-305,227,227,-42,0,0,-42,0,-490,490,-69,69,490,-305,253,-253,-253,69,-42,-305,0,227,42,-227,42,0,490,305,-227,0,-55,-438,0,0,55,55,305,0,-490,-398,0,-298,-143,398,143,-235,298,143,143,398,-387,298,-143,367,0,-395,-133,-143,-216,469,233,0,-153,-42,0,27,0,-27,57,0,107,0,0,-576,188,-393,0,-223,-332,23,0,854,0,0,-485,0,0,-97,-433,-355,0,42,179,-601,0,0,0,338,169,-249,-134,555,-529,0,97,0,123,0,-305,-97,0,477,-26,234,-477,523,439,207,235,0,969,-555,0,-467,-10,0,222],
  [-506,506,506,0,-325,116,-183,325,0,325,-46,-116,-116,46,-55,46,55,0,183,55,183,46,238,-46,-238,0,55,-55,0,-238,-46,0,0,-55,183,-183,-101,-183,101,101,0,-281,562,-55,-562,281,281,55,0,0,55,0,-451,451,101,-101,451,-562,325,-325,-325,-101,55,-562,0,281,-55,-281,-55,0,451,562,-281,0,-116,-512,0,0,116,116,562,0,-451,-238,0,0,-242,238,242,-306,0,242,242,238,-334,0,-242,346,0,-508,50,-242,70,404,188,0,-236,353,0,-46,0,46,234,0,55,0,0,-459,364,-241,0,-492,-218,-282,0,471,0,0,-305,0,0,-61,-366,-383,0,-55,131,-295,0,0,0,125,137,-238,-9,561,-815,0,61,0,105,0,-264,-61,0,280,-44,396,-280,610,422,-5,306,-149,700,-561,149,-137,-292,149,284],
  [0,0,0,0,2,-9,-23,-2,0,-2,18,9,9,-18,3,-18,-3,0,23,-3,23,14,-7,-14,7,0,-3,3,0,7,-14,0,0,3,-21,21,-7,21,7,7,0,7,2,-1,-2,-7,-7,1,0,0,1,0,1,-1,7,-7,-1,-2,-2,2,2,-7,1,-2,0,-7,-1,7,-1,0,-1,2,7,0,9,1,0,0,-9,-9,2,0,1,7,0,0,4,-7,-4,-9,0,-4,-4,-7,-13,0,4,33,0,-21,31,4,9,-32,-32,0,-3,-1,0,-6,0,6,-18,0,-3,0,0,35,-15,4,0,-11,1,-40,0,-9,0,0,38,0,0,-37,-27,18,0,-1,2,36,0,0,0,5,-3,3,29,-3,33,0,37,0,-34,0,-4,39,0,-12,-5,-9,12,-8,2,-8,9,0,-39,3,0,22,-27,0,11],
  [0,0,0,0,2,-1,-3,-2,0,-2,-2,1,1,2,-1,2,1,0,3,1,3,6,-5,-6,-1,0,1,-1,0,7,-6,0,2,-1,3,-3,-3,-3,3,3,-2,1,8,-1,-8,-1,-1,1,-2,0,1,0,1,-1,3,-3,-1,-8,-2,2,2,-3,1,-8,0,-1,-1,1,-1,0,-1,8,1,0,1,1,0,0,-1,-1,8,0,1,5,0,0,4,-5,-4,1,0,-4,-4,-5,1,0,4,3,0,-1,9,4,-3,-12,-4,0,-3,5,0,-2,0,2,-4,0,3,0,0,11,1,-2,0,-3,3,-12,0,-11,0,0,14,0,0,-1,-1,4,0,-1,0,16,0,-2,2,3,1,5,-1,1,-3,2,1,0,-6,0,0,3,0,-8,1,-1,8,-2,6,-10,-1,0,-9,-1,0,12,-5,0,1],
  [0,0,0,0,1,-1,-2,-1,0,-1,-1,1,1,1,-1,1,1,0,0,1,2,3,2,-3,-2,0,1,-1,0,-2,-3,0,0,-1,2,-2,3,-2,-3,-3,0,1,-1,2,1,-1,-1,-2,0,0,-2,0,0,0,-3,3,0,1,-1,1,1,3,-2,1,0,-1,2,1,2,0,0,-1,1,0,1,0,0,0,-1,-1,-1,0,0,-2,0,-4,3,2,-3,1,4,-3,-3,2,-1,4,3,1,0,-1,1,3,-6,-3,1,0,1,-4,0,1,0,-1,-5,0,1,0,0,2,-2,-3,0,3,0,1,0,2,0,0,1,0,0,-3,-3,1,0,2,1,1,0,0,0,4,1,3,0,1,5,0,3,2,-1,-2,-1,-1,-2,1,2,-4,-1,-5,3,3,-1,0,1,-1,0,-1,2,0,0],
  [-318,318,318,0,-193,-75,80,193,0,193,107,75,75,-107,35,-107,-35,0,-80,-35,-80,-107,-114,-187,114,0,-35,35,0,114,107,0,0,35,-80,80,-53,80,53,53,0,-75,31,-44,-31,75,75,44,0,0,44,0,20,-20,53,-53,-20,-31,193,-193,-193,-53,44,-31,0,75,-44,-75,-44,0,274,31,-75,0,75,-274,0,0,-75,-75,31,0,-274,114,0,0,-85,-114,85,-181,0,85,85,-114,-245,0,-85,195,40,-113,53,-85,32,279,167,-40,-169,136,-40,-49,0,49,137,0,-35,0,0,-244,124,137,0,-79,-62,-79,0,194,0,0,-137,0,0,79,-19,-137,0,-4,-67,-61,0,0,0,-62,27,35,-52,283,-357,0,-39,0,79,0,-233,39,0,327,-118,308,-327,329,47,53,181,0,107,-283,0,51,-138,0,152],
  [10,-10,-10,0,11,-30,32,-11,0,-11,33,30,30,-33,14,-33,-14,0,-32,-14,-32,-33,-26,33,26,0,-14,14,0,26,33,0,0,14,-32,32,18,32,-18,-18,0,19,-66,2,66,-19,-19,-2,0,0,-2,0,8,-8,-18,18,-8,66,-11,11,11,18,-2,66,0,-19,2,19,2,0,-8,-66,19,0,30,8,0,0,-30,-30,-66,0,8,-23,0,0,15,23,-15,6,0,-15,-15,23,0,0,15,-20,16,43,-18,15,3,43,8,-16,1,-73,-16,0,0,0,-4,0,-14,0,0,-29,-19,45,0,37,-15,37,0,58,0,0,-45,0,0,12,12,4,0,18,-17,-44,0,0,0,-15,1,-35,-11,-24,63,0,4,0,12,0,-5,-4,0,23,-8,-14,-23,-35,-40,31,43,0,-16,24,0,-58,33,0,2],
  [1090,-1308,-1308,1526,-1329,4797,10110,1111,-1744,1111,-13241,9111,-35819,13023,581,13023,-799,4824,-10328,-799,-10328,14113,-4340,-14331,4122,22346,73,-291,-22564,4122,-14331,-22564,654,-291,-9238,9020,-8533,9020,8315,8315,-872,-3801,6649,-4724,-6867,3583,3583,4506,-872,1090,4506,-1308,9956,-10174,9405,-9623,-10174,-6867,2419,-2637,-2637,-9623,5596,-5777,-1308,4455,-5814,-4673,-5814,1090,-9302,5559,-4673,-1308,-10493,9084,-1308,872,10275,10275,5559,-1090,9084,5212,-1090,872,-14913,-5430,14695,2629,-1090,14695,16003,-5430,7075,-1090,-16221,-1971,654,8999,6179,-16221,26066,4931,8185,-872,-779,33044,-872,-7079,1308,9259,895,-1526,945,-1526,1090,-3260,2522,23735,-1308,7879,-1832,3065,-1308,-24120,1308,-1526,-4673,-1526,872,26115,9015,1067,-1090,-1454,-23227,28015,-1090,872,-1090,-34228,303,3395,12328,-20529,-17781,-1090,-1807,654,-6241,-872,-8333,2897,-872,-22723,4216,14968,23595,22545,-11599,-47957,-1321,872,-19603,24453,-1090,20533,-21092,-1090,10718],
  [1210,-1452,-1452,1694,2351,24065,1130,-2593,-1936,-2593,-26961,955,-73687,26719,-1223,26719,981,-1936,-1372,981,-1372,27929,-7680,-28171,7438,30410,1949,-2191,-30652,7438,-28171,-30652,726,-2191,-162,-80,-18993,-80,18751,18751,-968,-11149,36937,-5696,-30611,10907,10907,5454,-968,-5358,5454,5116,11504,-11746,19961,-20203,-11746,-37179,-1141,899,899,-20203,6664,-35969,5116,11875,-6906,-12117,-6906,1210,-10778,35727,-12117,-1452,-23097,10536,-1452,968,22855,22855,35727,-1210,10536,8648,-1210,968,-25985,-8890,25743,16657,-1210,25743,27195,-8890,17495,-1210,-27437,6489,726,3723,26503,-27437,50598,-16309,2729,-968,-5143,69552,-968,-10359,1452,12779,1807,-1694,2917,-1694,1210,16296,11326,29391,-1452,-8005,708,-12415,-1452,-59284,1452,-1694,17439,-1694,968,32967,1451,371,-1210,-8634,-32563,71863,-1210,968,-1210,-52488,3771,8047,19500,-33093,-32513,-1210,-379,726,-16057,-968,-4701,1589,-968,-58155,15436,18996,59123,45665,-12183,-98821,-15205,968,-44719,30881,-1210,45661,-52488,-1210,19882]
  ]

def wVal (m : Fin 13) (x : ℕ) : ℤ := (wTable.getD m.val []).getD x 0

def wTot (m : Fin 13) : ℤ := ((List.range 171).map (wVal m)).sum

def wScore (m : Fin 13) (i : ℕ) : ℤ :=
  wTot m - 2 * ((rows i).map (wVal m)).sum

def excData : List (ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ) :=
  [
  (0, 42, 23, [42], 21, 0),
  (109, 139, 164, [109,139], 27, 0),
  (109, 141, 157, [109], 33, 0),
  (112, 18, 20, [112], 108, 4),
  (118, 14, 86, [118,86], 8, 0),
  (118, 14, 86, [118,86], 114, 0),
  (121, 152, 164, [121,164], 110, 4),
  (38, 39, 26, [38], 18, 4),
  (8, 18, 172, [172], 30, 4),
  (128, 14, 25, [128], 46, 0),
  (128, 14, 25, [128], 153, 0),
  (9, 28, 29, [28,29], 35, 0),
  (9, 28, 29, [28,29], 56, 0)
  ]

def checkOne (m : Fin 13) : Bool :=
  let (i, j, k, U, e, x0) := excData.getD m.val (0, 0, 0, [], 0, 0)
  let used := [i, j, k] ++ U.map label
  (i < 175) && (j < 175) && (k < 175) &&
  (label i < label j) && (label j < label k) &&
  ((rb i &&& rb j) != 0) && ((rb i &&& rb k) != 0) && ((rb j &&& rb k) != 0) &&
  (U.all fun a => (a == i || a == j || a == k) && (28 ≤ a)) &&
  (e < 175) && decide (e ∉ used) &&
  (x0 < 171) && (wVal m x0 != 0) &&
  ((List.range 175).all fun a => decide (a = e) || decide (a ∈ used) || decide (wScore m a = 0)) &&
  (U.all fun a => wScore m a == wScore m (label a))

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 16384 in
lemma checkOne_ok : ∀ m : Fin 13, checkOne m = true := by decide +kernel

lemma wScore_eq (m : Fin 13) {i : ℕ} (hi : i ∈ I) :
    (wScore m i : ℝ) = score (fun x => (wVal m x : ℝ)) i := by
  have hD : (wTot m : ℝ) = ∑ x ∈ D, (wVal m x : ℝ) := by
    unfold wTot D
    rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
    simp; rfl
  have hR : (((rows i).map (wVal m)).sum : ℝ) = ∑ x ∈ R i, (wVal m x : ℝ) := by
    rw [← tab hi, List.sum_toFinset _ (rows_nodup_aux ⟨i, mem_range.mp hi⟩)]
    simp; rfl
  unfold wScore score
  rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, hD, hR]

lemma exc_fail_of_fin (m : Fin 13) (C : Finset ℕ)
    (hC : ∀ x ∈ C, (∃ a ∈ (excData.getD m.val (0,0,0,[],0,0)).2.2.2.1.toFinset,
      x ∈ jgRow (jgP a) \ jgRow a) → wVal m x = 0) :
    let d := excData.getD m.val (0, 0, 0, [], 0, 0)
    jgFail C (d.1, d.2.1, d.2.2.1, d.2.2.2.1.toFinset, d.2.2.2.2.1) := by
  have hc := checkOne_ok m
  unfold checkOne at hc
  dsimp only at hc ⊢
  set d := excData.getD m.val (0, 0, 0, [], 0, 0)
  rcases d with ⟨i, j, k, U, e, x0⟩
  dsimp only at hc hC ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, List.mem_append, List.mem_cons, List.not_mem_nil, List.mem_map,
    or_false, not_or] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hi, hj⟩, hk⟩, hij⟩, hjk⟩, hrb1⟩, hrb2⟩, hrb3⟩, hU⟩, he⟩, henot⟩, hx0⟩, hwnz⟩, hzs⟩, heqs⟩
  have hiI : i ∈ I := mem_range.mpr hi
  have hjI : j ∈ I := mem_range.mpr hj
  have hkI : k ∈ I := mem_range.mpr hk
  have heI : e ∈ I := mem_range.mpr he
  have hRsub : ({i, j, k} : Finset ℕ) ⊆ I := by
    intro a ha; simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have hUsub : U.toFinset ⊆ {i, j, k} := by
    intro a ha
    have h1 := (hU a (List.mem_toFinset.mp ha)).1
    simp only [mem_insert, mem_singleton]
    tauto
  have hU28 : ∀ a ∈ U.toFinset, 28 ≤ a := fun a ha => (hU a (List.mem_toFinset.mp ha)).2
  have htouch : ∀ u ∈ ({i, j, k} : Finset ℕ), ∀ v ∈ ({i, j, k} : Finset ℕ),
      u ≠ v → (jgRow u ∩ jgRow v).Nonempty := by
    have mk : ∀ {a b : ℕ}, a ∈ I → b ∈ I → rb a &&& rb b ≠ 0 → (jgRow a ∩ jgRow b).Nonempty := by
      intro a b ha hb hnz
      obtain ⟨x, hx⟩ := Nat.exists_testBit_of_ne_zero hnz
      rw [Nat.testBit_and, Bool.and_eq_true, bit ha, bit hb] at hx
      exact ⟨x, mem_inter.mpr ⟨(jgRow_eq ha).symm ▸ hx.1, (jgRow_eq hb).symm ▸ hx.2⟩⟩
    intro u hu v hv huv
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact mk hiI hjI hrb1
    · exact mk hiI hkI hrb2
    · rw [inter_comm]; exact mk hiI hjI hrb1
    · exact (huv rfl).elim
    · exact mk hjI hkI hrb3
    · rw [inter_comm]; exact mk hiI hkI hrb2
    · rw [inter_comm]; exact mk hjI hkI hrb3
    · exact (huv rfl).elim
  have hused_mem : ∀ a, a ∈ ({i, j, k} : Finset ℕ) ∪ U.toFinset.image jgP ↔
      (a = i ∨ a = j ∨ a = k) ∨ ∃ u ∈ U, label u = a := by
    intro a
    simp only [mem_union, mem_insert, mem_singleton, mem_image, List.mem_toFinset]
    constructor
    · rintro (h | ⟨u, hu, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨u, hu, (jgP_eq (hRsub (hUsub (List.mem_toFinset.mpr hu)))).symm⟩
    · rintro (h | ⟨u, hu, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨u, hu, jgP_eq (hRsub (hUsub (List.mem_toFinset.mpr hu)))⟩
  refine ⟨hRsub, by rwa [jgP_eq hiI, jgP_eq hjI], by rwa [jgP_eq hjI, jgP_eq hkI],
    htouch, hUsub, hU28, mem_sdiff.mpr ⟨heI, ?_⟩,
    fun x => (wVal m x : ℝ), ⟨x0, mem_range.mpr hx0, by dsimp only; exact_mod_cast hwnz⟩, ?_, ?_, ?_⟩
  · rw [hused_mem]
    intro h
    rcases h with (h | h | h) | ⟨u, hu, hlu⟩
    · exact henot.1.1 h
    · exact henot.1.2.1 h
    · exact henot.1.2.2 h
    · exact henot.2 ⟨u, hu, hlu⟩
  · intro a ha
    rw [mem_sdiff, mem_insert] at ha
    have haI := ha.1
    rw [jgVal_eq haI, ← wScore_eq m haI]
    have hz := hzs a (mem_range.mp haI)
    have hna : a ≠ e ∧ ¬ ((a = i ∨ a = j ∨ a = k) ∨ ∃ u ∈ U, label u = a) := by
      rw [← hused_mem]
      exact not_or.mp ha.2
    rcases hz with (h1 | h2) | h3
    · exact (hna.1 h1).elim
    · exact (hna.2 (by tauto)).elim
    · exact_mod_cast h3
  · intro a ha
    have haI : a ∈ I := hRsub (hUsub ha)
    rw [jgVal_eq haI, jgP_eq haI, jgVal_eq (parent_in haI),
      ← wScore_eq m haI, ← wScore_eq m (parent_in haI)]
    exact_mod_cast heqs a (List.mem_toFinset.mp ha)
  · intro x hx hmask
    dsimp only
    exact_mod_cast hC x hx hmask

lemma witness_fail {t : ℕ × ℕ × ℕ × Finset ℕ × ℕ} (ht : t ∈ excSet) : jgFail ∅ t := by
  have hmem : t ∈ excList := List.mem_toFinset.mp ht
  simp only [excList, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exc_fail_of_fin ⟨0, by decide⟩ ∅ (by simp)
  · exact exc_fail_of_fin ⟨1, by decide⟩ ∅ (by simp)
  · exact exc_fail_of_fin ⟨2, by decide⟩ ∅ (by simp)
  · exact exc_fail_of_fin ⟨3, by decide⟩ ∅ (by simp)
  · exact exc_fail_of_fin ⟨4, by decide⟩ ∅ (by simp)
  · exact exc_fail_of_fin ⟨5, by decide⟩ ∅ (by simp)
  · exact exc_fail_of_fin ⟨6, by decide⟩ ∅ (by simp)
  · exact exc_fail_of_fin ⟨7, by decide⟩ ∅ (by simp)
  · exact exc_fail_of_fin ⟨8, by decide⟩ ∅ (by simp)
  · exact exc_fail_of_fin ⟨9, by decide⟩ ∅ (by simp)
  · exact exc_fail_of_fin ⟨10, by decide⟩ ∅ (by simp)
  · exact exc_fail_of_fin ⟨11, by decide⟩ ∅ (by simp)
  · exact exc_fail_of_fin ⟨12, by decide⟩ ∅ (by simp)

def repBool (m : Fin 13) (x : ℕ) : Bool :=
  ((excData.getD m.val (0, 0, 0, [], 0, 0)).2.2.2.1.any fun a =>
    (rb (label a)).testBit x && !(rb a).testBit x) && (wVal m x != 0)

lemma hit_rep (m : Fin 13) {C : Finset ℕ} (hC : jgFixes C) :
    ∃ x ∈ C, x < 171 ∧ repBool m x = true := by
  by_contra hno
  push Not at hno
  have hf := exc_fail_of_fin m C (fun x hx hmask => by
    by_contra hwnz
    have hxD : x ∈ D := hC.1 hx
    rcases hmask with ⟨a, ha, hdiff⟩
    have haL : a ∈ (excData.getD m.val (0, 0, 0, [], 0, 0)).2.2.2.1 := List.mem_toFinset.mp ha
    have haI : a ∈ I := by
      have : ∀ k : Fin 13, ∀ b ∈ (excData.getD k.val (0, 0, 0, [], 0, 0)).2.2.2.1, b < 175 := by decide +kernel
      exact mem_range.mpr (this m a haL)
    rw [mem_sdiff, jgP_eq haI, jgRow_eq (parent_in haI), jgRow_eq haI, mem_R, mem_R] at hdiff
    have hr : repBool m x = true := by
      unfold repBool
      simp only [Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq]
      refine ⟨⟨a, haL, hdiff.1.2, ?_⟩, hwnz⟩
      cases hb : (rb a).testBit x
      · rfl
      · exact (hdiff.2 ⟨hxD, hb⟩).elim
    exact hno x hx (mem_range.mp hxD) hr)
  exact hC.2 _ hf

lemma rep_disj_bool :
    ∀ x : Fin 171,
      ((!(repBool 2 x.val && repBool 3 x.val) &&
        !(repBool 2 x.val && repBool 7 x.val) &&
        !(repBool 2 x.val && repBool 9 x.val) &&
        !(repBool 3 x.val && repBool 7 x.val) &&
        !(repBool 3 x.val && repBool 9 x.val) &&
        !(repBool 7 x.val && repBool 9 x.val)) = true) := by decide +kernel

lemma lower_bound (C : Finset ℕ) (hC : jgFixes C) : 4 ≤ C.card := by
  obtain ⟨x2, hx2C, hx2D, hx2⟩ := hit_rep 2 hC
  obtain ⟨x3, hx3C, hx3D, hx3⟩ := hit_rep 3 hC
  obtain ⟨x7, hx7C, hx7D, hx7⟩ := hit_rep 7 hC
  obtain ⟨x9, hx9C, hx9D, hx9⟩ := hit_rep 9 hC
  have h23 : x2 ≠ x3 := fun h => by
    subst h; have := rep_disj_bool ⟨x2, hx2D⟩; simp [hx2, hx3] at this
  have h27 : x2 ≠ x7 := fun h => by
    subst h; have := rep_disj_bool ⟨x2, hx2D⟩; simp [hx2, hx7] at this
  have h29 : x2 ≠ x9 := fun h => by
    subst h; have := rep_disj_bool ⟨x2, hx2D⟩; simp [hx2, hx9] at this
  have h37 : x3 ≠ x7 := fun h => by
    subst h; have := rep_disj_bool ⟨x3, hx3D⟩; simp [hx3, hx7] at this
  have h39 : x3 ≠ x9 := fun h => by
    subst h; have := rep_disj_bool ⟨x3, hx3D⟩; simp [hx3, hx9] at this
  have h79 : x7 ≠ x9 := fun h => by
    subst h; have := rep_disj_bool ⟨x7, hx7D⟩; simp [hx7, hx9] at this
  have hsub : ({x2, x3, x7, x9} : Finset ℕ) ⊆ C := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({x2, x3, x7, x9} : Finset ℕ).card = 4 := by
    rw [card_insert_of_notMem (by simp [h23, h27, h29]),
        card_insert_of_notMem (by simp [h37, h39]),
        card_insert_of_notMem (by simp [h79]), card_singleton]
  calc 4 = ({x2, x3, x7, x9} : Finset ℕ).card := hcard.symm
    _ ≤ C.card := card_le_card hsub

end Jg10
