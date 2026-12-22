import Mathlib

namespace Jy04Aux

def TAPE : ℕ := 28909130065363589940378769380178242605963801500926375613279547741418311631938536238484260256027709690487399551283567147631629599043244397044646018938410129130422655221269790849745482387284177593992302011068400732346266456358572011624251469484379390577978019585792297794639172766306851433070970475199572450327100560581036369836931443663009823367666850489308542227658522616775960384338823771191503617273436925122836687897686165554685600295902662276055705833424102417353514153707000572002419421512369303731723071612667607976469312121512504160129159566222391732301699881804105496446245435927708787532072497141480383066235272006951654883818677244287573591876463442064544908689820725566321042813635790525023862872384984365209477469437552654082761542477326312394415300299280180614928859466523451196042438867661999573601358591046384559313589118685010791612177482690644788289325223573316624396764286956961629049078217186946810653386496001580964013947879229216984358693247100468101063043582858396585539198682652298622385859279541183047032969598932969369527645500652730495078761210960920143389025359258407414598973709643983404715123951543338266742966989763628411500861998516474815607682134607238429772363992932177672668267064324983964187801249230449871069150028

def BL : List (List ℕ) :=
  [[76,123,128],
  [45,93,111],
  [81,135,159],
  [49,70,148],
  [6,23,102],
  [89,139,153],
  [125,132,166],
  [66,147,170],
  [19,100,113],
  [25,30,78],
  [56,59,158],
  [98,150,165],
  [7,87,101],
  [32,62,144],
  [77,127,155],
  [68,112,136],
  [21,110,163],
  [29,85,91],
  [8,97,114],
  [34,84,162],
  [96,99,167],
  [12,54,60],
  [14,42,171],
  [1,4,52],
  [2,35,51],
  [5,63,73],
  [13,69,168],
  [126,133,134],
  [3,137,160],
  [105,116,124],
  [75,149,152],
  [22,46,48],
  [106,146,154],
  [71,115,161],
  [40,50,90],
  [24,118,143],
  [53,119,141],
  [31,65,151],
  [79,107,130],
  [9,109,164],
  [20,41,80],
  [10,44,122],
  [55,88,129],
  [28,64,142],
  [27,83,92],
  [38,47,156],
  [16,61,74],
  [18,67,157],
  [82,86,117],
  [37,95,140],
  [36,121,169],
  [11,39,103],
  [15,72,145],
  [26,58,120],
  [57,94,131],
  [17,108,138],
  [33,43,104],
  [92,153,0],
  [26,116,0],
  [98,166,0],
  [14,78,168],
  [49,127,141],
  [62,126,161],
  [40,109,154],
  [23,50,94],
  [9,65,140],
  [27,101,155],
  [37,67,81],
  [114,128,167],
  [83,129,143],
  [54,79,151],
  [55,130,149],
  [29,64,93],
  [18,48,88],
  [2,42,165],
  [13,39,91],
  [41,45,120],
  [35,53,74],
  [87,112,164],
  [1,57,136],
  [5,24,32],
  [16,73,123],
  [144,159,169],
  [46,148,163],
  [25,34,60],
  [66,71,104],
  [38,59,146],
  [77,117,152],
  [3,10,156],
  [4,90,147],
  [33,58,137],
  [47,63,110],
  [95,105,142],
  [11,12,76],
  [21,111,145],
  [99,135,139],
  [30,86,108],
  [7,118,150],
  [44,102,132],
  [75,121,133],
  [43,80,103],
  [17,69,124],
  [28,72,119],
  [70,138,162],
  [20,115,125],
  [22,97,170],
  [31,100,171],
  [8,82,160],
  [85,89,113],
  [6,61,158],
  [36,51,52],
  [56,107,131],
  [15,96,122],
  [19,106,157],
  [68,84,134],
  [153,161,0],
  [43,112,0],
  [3,50,0],
  [8,22,164],
  [58,109,159],
  [6,82,133],
  [18,128,170],
  [23,46,168],
  [7,12,31],
  [120,157,166],
  [65,103,145],
  [14,86,151],
  [71,95,162],
  [27,108,113],
  [41,52,131],
  [4,26,114],
  [2,68,73],
  [30,62,81],
  [10,72,135],
  [88,107,160],
  [76,80,134],
  [47,125,165],
  [24,35,149],
  [55,124,158],
  [34,100,167],
  [53,126,140],
  [13,63,138],
  [92,99,102],
  [90,104,171],
  [9,77,121],
  [91,122,143],
  [20,61,142],
  [15,59,119],
  [36,38,74],
  [70,96,116],
  [39,84,156],
  [42,101,130],
  [69,118,141],
  [66,150,163],
  [78,132,154],
  [1,60,105],
  [54,85,123],
  [16,21,40],
  [79,117,147],
  [56,83,89],
  [32,33,111],
  [25,28,45],
  [29,49,152],
  [64,137,148],
  [44,97,146],
  [129,136,144],
  [48,106,169],
  [37,75,139],
  [17,94,110],
  [57,67,127],
  [5,19,115],
  [11,93,155],
  [51,87,98]]

def bt (i j : ℕ) : ℕ := (BL.getD i []).getD j 0

def CL : List (List ℕ) :=
  [[75,122,127],
  [44,92,110],
  [80,134,158],
  [48,69,147],
  [5,22,101],
  [88,138,152],
  [124,131,165],
  [65,146,169],
  [18,99,112],
  [24,29,77],
  [55,58,157],
  [97,149,164],
  [6,86,100],
  [31,61,143],
  [76,126,154],
  [67,111,135],
  [20,109,162],
  [28,84,90],
  [7,96,113],
  [33,83,161],
  [95,98,166],
  [11,53,59],
  [13,41,170],
  [0,3,51],
  [1,34,50],
  [4,62,72],
  [12,68,167],
  [125,132,133],
  [2,136,159],
  [104,115,123],
  [74,148,151],
  [21,45,47],
  [105,145,153],
  [70,114,160],
  [39,49,89],
  [23,117,142],
  [52,118,140],
  [30,64,150],
  [78,106,129],
  [8,108,163],
  [19,40,79],
  [9,43,121],
  [54,87,128],
  [27,63,141],
  [26,82,91],
  [37,46,155],
  [15,60,73],
  [17,66,156],
  [81,85,116],
  [36,94,139],
  [35,120,168],
  [10,38,102],
  [14,71,144],
  [25,57,119],
  [56,93,130],
  [16,107,137],
  [32,42,103],
  [91,152],
  [25,115],
  [97,165],
  [13,77,167],
  [48,126,140],
  [61,125,160],
  [39,108,153],
  [22,49,93],
  [8,64,139],
  [26,100,154],
  [36,66,80],
  [113,127,166],
  [82,128,142],
  [53,78,150],
  [54,129,148],
  [28,63,92],
  [17,47,87],
  [1,41,164],
  [12,38,90],
  [40,44,119],
  [34,52,73],
  [86,111,163],
  [0,56,135],
  [4,23,31],
  [15,72,122],
  [143,158,168],
  [45,147,162],
  [24,33,59],
  [65,70,103],
  [37,58,145],
  [76,116,151],
  [2,9,155],
  [3,89,146],
  [32,57,136],
  [46,62,109],
  [94,104,141],
  [10,11,75],
  [20,110,144],
  [98,134,138],
  [29,85,107],
  [6,117,149],
  [43,101,131],
  [74,120,132],
  [42,79,102],
  [16,68,123],
  [27,71,118],
  [69,137,161],
  [19,114,124],
  [21,96,169],
  [30,99,170],
  [7,81,159],
  [84,88,112],
  [5,60,157],
  [35,50,51],
  [55,106,130],
  [14,95,121],
  [18,105,156],
  [67,83,133],
  [152,160],
  [42,111],
  [2,49],
  [7,21,163],
  [57,108,158],
  [5,81,132],
  [17,127,169],
  [22,45,167],
  [6,11,30],
  [119,156,165],
  [64,102,144],
  [13,85,150],
  [70,94,161],
  [26,107,112],
  [40,51,130],
  [3,25,113],
  [1,67,72],
  [29,61,80],
  [9,71,134],
  [87,106,159],
  [75,79,133],
  [46,124,164],
  [23,34,148],
  [54,123,157],
  [33,99,166],
  [52,125,139],
  [12,62,137],
  [91,98,101],
  [89,103,170],
  [8,76,120],
  [90,121,142],
  [19,60,141],
  [14,58,118],
  [35,37,73],
  [69,95,115],
  [38,83,155],
  [41,100,129],
  [68,117,140],
  [65,149,162],
  [77,131,153],
  [0,59,104],
  [53,84,122],
  [15,20,39],
  [78,116,146],
  [55,82,88],
  [31,32,110],
  [24,27,44],
  [28,48,151],
  [63,136,147],
  [43,96,145],
  [128,135,143],
  [47,105,168],
  [36,74,138],
  [16,93,109],
  [56,66,126],
  [4,18,114],
  [10,92,154],
  [50,86,97]]

def C (i : ℕ) : Finset ℕ := (CL.getD i []).toFinset

def CO : List (List ℕ) :=
  [[23,79,155],
  [24,74,131],
  [28,88,117],
  [23,89,130],
  [25,80,170],
  [4,109,120],
  [12,97,123],
  [18,107,118],
  [39,65,144],
  [41,88,133],
  [51,93,171],
  [21,93,123],
  [26,75,141],
  [22,60,126],
  [52,112,147],
  [46,81,157],
  [55,101,168],
  [47,73,121],
  [8,113,170],
  [40,104,146],
  [16,94,157],
  [31,105,118],
  [4,64,122],
  [35,80,137],
  [9,84,161],
  [53,58,130],
  [44,66,128],
  [43,102,161],
  [17,72,162],
  [9,96,132],
  [37,106,123],
  [13,80,160],
  [56,90,160],
  [19,84,139],
  [24,77,137],
  [50,110,148],
  [49,67,167],
  [45,86,148],
  [51,75,150],
  [34,63,157],
  [40,76,129],
  [22,74,151],
  [56,100,116],
  [41,98,164],
  [1,76,161],
  [31,83,122],
  [45,91,136],
  [31,73,166],
  [3,61,162],
  [34,64,117],
  [24,110,172],
  [23,110,129],
  [36,77,140],
  [21,70,156],
  [42,71,138],
  [10,111,159],
  [54,79,169],
  [53,90,119],
  [10,86,147],
  [21,84,155],
  [46,109,146],
  [13,62,132],
  [25,91,141],
  [43,72,163],
  [37,65,125],
  [7,85,153],
  [47,67,169],
  [15,114,131],
  [26,101,152],
  [3,103,149],
  [33,85,127],
  [52,102,133],
  [25,81,131],
  [46,77,148],
  [30,99,167],
  [0,93,135],
  [14,87,144],
  [9,60,154],
  [38,70,158],
  [40,100,135],
  [2,67,132],
  [48,107,120],
  [44,69,159],
  [19,114,150],
  [17,108,156],
  [48,96,126],
  [12,78,172],
  [42,73,134],
  [5,108,159],
  [34,89,143],
  [17,75,145],
  [44,57,142],
  [1,72,171],
  [54,64,168],
  [49,92,127],
  [20,112,149],
  [18,105,164],
  [11,59,172],
  [20,95,142],
  [8,106,139],
  [12,66,151],
  [4,98,142],
  [51,100,125],
  [56,85,143],
  [29,92,155],
  [32,113,166],
  [38,111,134],
  [55,96,128],
  [39,63,119],
  [16,91,168],
  [1,94,160],
  [15,78,116],
  [8,108,128],
  [18,68,130],
  [33,104,170],
  [29,58,149],
  [48,87,158],
  [35,97,152],
  [36,102,147],
  [53,76,124],
  [50,99,144],
  [41,112,145],
  [0,81,156],
  [29,101,138],
  [6,104,136],
  [27,62,140],
  [14,61,169],
  [0,68,121],
  [42,69,165],
  [38,71,151],
  [54,111,129],
  [6,98,154],
  [27,99,120],
  [27,114,135],
  [2,95,133],
  [15,79,165],
  [28,90,163],
  [55,103,141],
  [5,95,167],
  [49,65,140],
  [36,61,152],
  [43,92,146],
  [35,69,145],
  [13,82,165],
  [52,94,125],
  [32,86,164],
  [7,89,158],
  [3,83,163],
  [30,71,137],
  [11,97,153],
  [37,70,126],
  [30,87,162],
  [5,57,115],
  [32,63,154],
  [14,66,171],
  [45,88,150],
  [47,113,124],
  [10,109,138],
  [2,82,119],
  [28,107,134],
  [33,62,115],
  [19,103,127],
  [16,83,153],
  [39,78,118],
  [11,74,136],
  [6,59,124],
  [20,68,139],
  [26,60,122],
  [50,82,166],
  [7,105,121],
  [22,106,143]]

def c (x k : ℕ) : ℕ := (CO.getD x []).getD k 0

def adjB (u v : ℕ) : Bool :=
  decide (c u 0 = c v 0 ∨ c u 0 = c v 1 ∨ c u 0 = c v 2 ∨
          c u 1 = c v 0 ∨ c u 1 = c v 1 ∨ c u 1 = c v 2 ∨
          c u 2 = c v 0 ∨ c u 2 = c v 1 ∨ c u 2 = c v 2)

def needP (x i j : ℕ) : ℕ :=
  ∑ u ∈ C i, ∑ v ∈ C j, if u ≠ x ∧ v ≠ x ∧ adjB u v = false then 1 else 0

def need (x : ℕ) : ℕ :=
  needP x (c x 0) (c x 1) + needP x (c x 0) (c x 2) + needP x (c x 1) (c x 2)

theorem hbyte : ∀ i < 173, ∀ j < 3, TAPE / 2 ^ (24 * i + 8 * j) % 256 = bt i j := by
  decide +kernel

theorem hbtA : ∀ i < 173, ∀ j < 3, bt i j = 0 ∨ bt i j - 1 ∈ CL.getD i [] := by
  decide +kernel

theorem hbtB : ∀ i < 173, ∀ y ∈ CL.getD i [], ∃ j < 3, bt i j = y + 1 := by
  decide +kernel

theorem hmemC : ∀ i < 173, ∀ x < 171, ((∃ j < 3, bt i j = x + 1) ↔ x ∈ C i) := by
  intro i hi x _
  rw [C, List.mem_toFinset]
  constructor
  · rintro ⟨j, hj, h⟩
    rcases hbtA i hi j hj with h0 | h0
    · omega
    · rw [h] at h0
      simpa using h0
  · intro hx
    exact hbtB i hi x hx

theorem hCsub : ∀ i < 173, ∀ y ∈ C i, y < 171 := by decide +kernel

theorem hCcard : ∀ i < 173, (C i).card = 2 ∨ (C i).card = 3 := by decide +kernel

theorem hcof : ∀ i < 173, ∀ y ∈ C i, i = c y 0 ∨ i = c y 1 ∨ i = c y 2 := by decide +kernel

theorem hin : ∀ x < 171, x ∈ C (c x 0) ∧ x ∈ C (c x 1) ∧ x ∈ C (c x 2) ∧
    c x 0 < 173 ∧ c x 1 < 173 ∧ c x 2 < 173 ∧
    c x 0 ≠ c x 1 ∧ c x 0 ≠ c x 2 ∧ c x 1 ≠ c x 2 := by decide +kernel

theorem hlin : ∀ x < 171, (∀ y ∈ C (c x 0), y ∈ C (c x 1) → y = x) ∧
    (∀ y ∈ C (c x 0), y ∈ C (c x 2) → y = x) ∧
    (∀ y ∈ C (c x 1), y ∈ C (c x 2) → y = x) := by
  decide +kernel

theorem hneed : ∑ x ∈ Finset.range 171, need x = 1999 := by decide +kernel

theorem hqsum : ∑ i ∈ Finset.range 173, 2 * (C i).card = 1026 := by decide +kernel

end Jy04Aux

namespace Jy04Aux

def oppS (S E : Finset ℕ) (x : ℕ) : ℕ := ∑ u ∈ S, if u ≠ x ∧ (u ∈ E ↔ x ∉ E) then 1 else 0

def opp (E : Finset ℕ) (x i : ℕ) : ℕ := oppS (C i) E x

def e2 (E : Finset ℕ) (x : ℕ) : ℕ :=
  opp E x (c x 0) * opp E x (c x 1) + opp E x (c x 0) * opp E x (c x 2) +
    opp E x (c x 1) * opp E x (c x 2)

def fq (a : ℕ) : ℕ := a ^ 2 + 2 * (if a = 0 then 1 else 0)

def dl (a b d : ℕ) : ℕ :=
  if a = 0 ∨ b = 0 ∨ d = 0 then 0 else 2 + 2 * (a * b + a * d + b * d) - (a ^ 2 + b ^ 2 + d ^ 2)

def del (E : Finset ℕ) (x : ℕ) : ℕ := dl (opp E x (c x 0)) (opp E x (c x 1)) (opp E x (c x 2))

theorem iff_swap_not {p q : Prop} (h : p ↔ ¬ q) : q ↔ ¬ p := by tauto

theorem pt_ineq : ∀ a ≤ 2, ∀ b ≤ 2, ∀ d ≤ 2,
    2 * (a * b + a * d + b * d) + 2 ≤ fq a + fq b + fq d + dl a b d := by
  decide

theorem dl_bd : ∀ a ≤ 2, ∀ b ≤ 2, ∀ d ≤ 2,
    dl a b d ≤ 14 ∧ dl a b d ≤ 2 + 7 * a ∧ dl a b d ≤ 2 + 7 * b ∧ dl a b d ≤ 2 + 7 * d := by
  decide

theorem dl_zero (a b d : ℕ) (h : a = 0 ∨ b = 0 ∨ d = 0) : dl a b d = 0 := by
  simp [dl, h]

theorem oppS_le (S E : Finset ℕ) (x : ℕ) (hx : x ∈ S) : oppS S E x ≤ S.card - 1 := by
  unfold oppS
  rw [← Finset.add_sum_erase S _ hx]
  simp only [ne_eq, not_true_eq_false, false_and, ite_false, zero_add]
  calc (∑ u ∈ S.erase x, if ¬u = x ∧ (u ∈ E ↔ x ∉ E) then 1 else 0)
      ≤ ∑ u ∈ S.erase x, 1 := Finset.sum_le_sum (fun u _ => by split_ifs <;> simp)
    _ = (S.erase x).card := by simp
    _ = S.card - 1 := Finset.card_erase_of_mem hx

theorem opp_le (E : Finset ℕ) (x i : ℕ) (hi : i < 173) (hx : x ∈ C i) : opp E x i ≤ 2 := by
  have h1 := oppS_le (C i) E x hx
  have h2 := hCcard i hi
  unfold opp
  omega

theorem oppS_pos {S E : Finset ℕ} {x : ℕ} (h : oppS S E x ≠ 0) :
    ∃ u ∈ S, u ≠ x ∧ (u ∈ E ↔ x ∉ E) := by
  unfold oppS at h
  obtain ⟨u, hu, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨u, hu, ?_⟩
  by_contra hc
  exact hne (ite_eq_right hc)

theorem cell_bd (S E : Finset ℕ) (hS : S.card = 2 ∨ S.card = 3) :
    ∑ x ∈ S, fq (oppS S E x) ≤ 2 * S.card ∧ ∑ x ∈ S, (2 + 7 * oppS S E x) ≤ 34 := by
  rcases hS with h | h
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 h
    rw [h]
    by_cases hp : p ∈ E <;> by_cases hq : q ∈ E <;>
      simp [oppS, fq, Finset.sum_pair hpq, hpq, Ne.symm hpq, hp, hq]
  · obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.1 h
    rw [h]
    have hp : p ∉ ({q, r} : Finset ℕ) := by simp [hpq, hpr]
    have hq : q ∉ ({r} : Finset ℕ) := by simp [hqr]
    simp only [oppS, fq, Finset.sum_insert hp, Finset.sum_insert hq, Finset.sum_singleton]
    by_cases hpE : p ∈ E <;> by_cases hqE : q ∈ E <;> by_cases hrE : r ∈ E <;>
      simp [hpq, hpr, hqr, Ne.symm hpq, Ne.symm hpr, Ne.symm hqr, hpE, hqE, hrE]

theorem regroup (g : ℕ → ℕ → ℕ) :
    ∑ x ∈ Finset.range 171, (g x (c x 0) + g x (c x 1) + g x (c x 2)) =
      ∑ i ∈ Finset.range 173, ∑ x ∈ C i, g x i := by
  have h1 : ∀ i ∈ Finset.range 173, ∑ x ∈ C i, g x i =
      ∑ x ∈ Finset.range 171, if x ∈ C i then g x i else 0 := by
    intro i hi
    rw [Finset.sum_ite_mem]
    congr 1
    ext y
    simp only [Finset.mem_inter, Finset.mem_range]
    constructor
    · intro hy; exact ⟨hCsub i (Finset.mem_range.1 hi) y hy, hy⟩
    · exact fun h => h.2
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mem_range] at hx
  obtain ⟨h0, h1', h2, l0, l1, l2, n01, n02, n12⟩ := hin x hx
  rw [← Finset.sum_filter]
  have hf : (Finset.range 173).filter (fun i => x ∈ C i) = {c x 0, c x 1, c x 2} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hxi⟩; exact hcof i hi x hxi
    · rintro (rfl | rfl | rfl)
      · exact ⟨l0, h0⟩
      · exact ⟨l1, h1'⟩
      · exact ⟨l2, h2⟩
  rw [hf, Finset.sum_insert (by simp [n01, n02]), Finset.sum_insert (by simp [n12]),
    Finset.sum_singleton, add_assoc]

theorem core (E : Finset ℕ) :
    2 * (∑ x ∈ Finset.range 171, e2 E x) + 342 ≤ 1026 + ∑ x ∈ Finset.range 171, del E x := by
  have hpt : ∀ x ∈ Finset.range 171, 2 * e2 E x + 2 ≤
      (fq (opp E x (c x 0)) + fq (opp E x (c x 1)) + fq (opp E x (c x 2))) + del E x := by
    intro x hx
    rw [Finset.mem_range] at hx
    obtain ⟨h0, h1, h2, l0, l1, l2, -⟩ := hin x hx
    exact pt_ineq _ (opp_le E x _ l0 h0) _ (opp_le E x _ l1 h1) _ (opp_le E x _ l2 h2)
  have hcell : ∀ i ∈ Finset.range 173, ∑ x ∈ C i, fq (opp E x i) ≤ 2 * (C i).card := by
    intro i hi
    exact (cell_bd (C i) E (hCcard i (Finset.mem_range.1 hi))).1
  have hreg := regroup (fun x i => fq (opp E x i))
  have hsum := Finset.sum_le_sum hcell
  rw [hqsum] at hsum
  calc 2 * (∑ x ∈ Finset.range 171, e2 E x) + 342
        = ∑ x ∈ Finset.range 171, (2 * e2 E x + 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    _ ≤ ∑ x ∈ Finset.range 171,
          ((fq (opp E x (c x 0)) + fq (opp E x (c x 1)) + fq (opp E x (c x 2))) + del E x) :=
          Finset.sum_le_sum hpt
    _ = (∑ i ∈ Finset.range 173, ∑ x ∈ C i, fq (opp E x i)) +
          ∑ x ∈ Finset.range 171, del E x := by
          rw [Finset.sum_add_distrib, hreg]
    _ ≤ 1026 + ∑ x ∈ Finset.range 171, del E x := by omega

theorem three_in (x : ℕ) (hx : x < 171) (S : Finset ℕ)
    (h0 : ∃ u ∈ C (c x 0), u ≠ x ∧ u ∈ S) (h1 : ∃ u ∈ C (c x 1), u ≠ x ∧ u ∈ S)
    (h2 : ∃ u ∈ C (c x 2), u ≠ x ∧ u ∈ S) : 3 ≤ S.card := by
  obtain ⟨L01, L02, L12⟩ := hlin x hx
  obtain ⟨u0, hu0, hu0x, hu0S⟩ := h0
  obtain ⟨u1, hu1, hu1x, hu1S⟩ := h1
  obtain ⟨u2, hu2, hu2x, hu2S⟩ := h2
  have n01 : u0 ≠ u1 := fun h => hu0x (L01 u0 hu0 (by rw [h]; exact hu1))
  have n02 : u0 ≠ u2 := fun h => hu0x (L02 u0 hu0 (by rw [h]; exact hu2))
  have n12 : u1 ≠ u2 := fun h => hu1x (L12 u1 hu1 (by rw [h]; exact hu2))
  have hsub : ({u0, u1, u2} : Finset ℕ) ⊆ S := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have hc : ({u0, u1, u2} : Finset ℕ).card = 3 :=
    Finset.card_eq_three.2 ⟨u0, u1, u2, n01, n02, n12, rfl⟩
  exact hc ▸ Finset.card_le_card hsub

theorem caseA (E S : Finset ℕ) (hS : S.card ≤ 2)
    (hcond : ∀ x < 171, x ∉ S → ∀ u, u ≠ x → (u ∈ E ↔ x ∉ E) → u < 171 → u ∈ S) :
    ∑ x ∈ Finset.range 171, del E x ≤ 28 := by
  have hpt : ∀ x ∈ Finset.range 171, del E x ≤ 14 * (if x ∈ S then 1 else 0) := by
    intro x hx
    rw [Finset.mem_range] at hx
    obtain ⟨h0, h1, h2, l0, l1, l2, -⟩ := hin x hx
    have bd := dl_bd _ (opp_le E x _ l0 h0) _ (opp_le E x _ l1 h1) _ (opp_le E x _ l2 h2)
    by_cases hxS : x ∈ S
    · simp only [hxS, ite_true, mul_one]
      exact bd.1
    · simp only [hxS, ite_false, mul_zero, Nat.le_zero]
      apply dl_zero
      by_contra hne0
      have hne : opp E x (c x 0) ≠ 0 ∧ opp E x (c x 1) ≠ 0 ∧ opp E x (c x 2) ≠ 0 := by omega
      have wit : ∀ i, i < 173 → opp E x i ≠ 0 → ∃ u ∈ C i, u ≠ x ∧ u ∈ S := by
        intro i hi hne'
        obtain ⟨u, hu, hux, huE⟩ := oppS_pos hne'
        exact ⟨u, hu, hux, hcond x hx hxS u hux huE (hCsub i hi u hu)⟩
      have := three_in x hx S (wit _ l0 hne.1) (wit _ l1 hne.2.1) (wit _ l2 hne.2.2)
      omega
  calc ∑ x ∈ Finset.range 171, del E x
        ≤ ∑ x ∈ Finset.range 171, 14 * (if x ∈ S then 1 else 0) := Finset.sum_le_sum hpt
    _ = 14 * ((Finset.range 171).filter (fun x => x ∈ S)).card := by
          rw [← Finset.mul_sum, Finset.sum_boole]; simp
    _ ≤ 14 * S.card := by
          have : (Finset.range 171).filter (fun x => x ∈ S) ⊆ S := fun y hy =>
            (Finset.mem_filter.1 hy).2
          have := Finset.card_le_card this
          omega
    _ ≤ 28 := by omega

theorem caseB (E : Finset ℕ) (H : Finset (Finset ℕ))
    (hR : ((Finset.range 173).filter (fun i => C i ∉ H)).card ≤ 3)
    (hint : ∀ x < 171, C (c x 0) ∈ H → C (c x 1) ∈ H → C (c x 2) ∈ H →
      opp E x (c x 0) = 0 ∨ opp E x (c x 1) = 0 ∨ opp E x (c x 2) = 0) :
    ∑ x ∈ Finset.range 171, del E x ≤ 102 := by
  let g : ℕ → ℕ → ℕ := fun x i => if C i ∉ H then 2 + 7 * opp E x i else 0
  have hpt : ∀ x ∈ Finset.range 171, del E x ≤ g x (c x 0) + g x (c x 1) + g x (c x 2) := by
    intro x hx
    rw [Finset.mem_range] at hx
    obtain ⟨h0, h1, h2, l0, l1, l2, -⟩ := hin x hx
    have bd := dl_bd _ (opp_le E x _ l0 h0) _ (opp_le E x _ l1 h1) _ (opp_le E x _ l2 h2)
    by_cases hall : C (c x 0) ∈ H ∧ C (c x 1) ∈ H ∧ C (c x 2) ∈ H
    · rw [show del E x = 0 from dl_zero _ _ _ (hint x hx hall.1 hall.2.1 hall.2.2)]
      exact Nat.zero_le _
    · have : C (c x 0) ∉ H ∨ C (c x 1) ∉ H ∨ C (c x 2) ∉ H := by tauto
      unfold del
      rcases this with k | k | k
      · have e : g x (c x 0) = 2 + 7 * opp E x (c x 0) := ite_eq_left k
        have := bd.2.1; omega
      · have e : g x (c x 1) = 2 + 7 * opp E x (c x 1) := ite_eq_left k
        have := bd.2.2.1; omega
      · have e : g x (c x 2) = 2 + 7 * opp E x (c x 2) := ite_eq_left k
        have := bd.2.2.2; omega
  have hcell : ∀ i ∈ Finset.range 173, ∑ x ∈ C i, g x i ≤ if C i ∉ H then 34 else 0 := by
    intro i hi
    by_cases h : C i ∉ H
    · have e : ∀ x, g x i = 2 + 7 * oppS (C i) E x := fun x => ite_eq_left h
      simp only [e, h]
      exact (cell_bd (C i) E (hCcard i (Finset.mem_range.1 hi))).2
    · have e : ∀ x, g x i = 0 := fun x => ite_eq_right h
      simp [e]
  calc ∑ x ∈ Finset.range 171, del E x
        ≤ ∑ x ∈ Finset.range 171, (g x (c x 0) + g x (c x 1) + g x (c x 2)) :=
          Finset.sum_le_sum hpt
    _ = ∑ i ∈ Finset.range 173, ∑ x ∈ C i, g x i := regroup g
    _ ≤ ∑ i ∈ Finset.range 173, if C i ∉ H then 34 else 0 := Finset.sum_le_sum hcell
    _ = 34 * ((Finset.range 173).filter (fun i => C i ∉ H)).card := by
          rw [← Finset.sum_filter]; simp [mul_comm]
    _ ≤ 102 := by omega

theorem need_le (X : Finset (Finset ℕ)) (x : ℕ) (hx : x < 171)
    (key : ∀ u v a b t : ℕ, u ∈ C a → v ∈ C b → x ∈ C a → x ∈ C b →
      (∀ i < 173, x ∈ C i → i = a ∨ i = b ∨ i = t) → a < 173 → b < 173 → u ≠ x → v ≠ x →
      adjB u v = false → ∃ E ∈ X, (u ∈ E ↔ x ∉ E) ∧ (v ∈ E ↔ x ∉ E)) :
    need x ≤ ∑ E ∈ X, e2 E x := by
  obtain ⟨h0, h1, h2, l0, l1, l2, n01, n02, n12⟩ := hin x hx
  have hP : ∀ a b t, x ∈ C a → x ∈ C b → (∀ i < 173, x ∈ C i → i = a ∨ i = b ∨ i = t) →
      a < 173 → b < 173 → needP x a b ≤ ∑ E ∈ X, opp E x a * opp E x b := by
    intro a b t ha hb hcx la lb
    have hrhs : ∑ E ∈ X, opp E x a * opp E x b =
        ∑ u ∈ C a, ∑ v ∈ C b, ∑ E ∈ X, (if u ≠ x ∧ (u ∈ E ↔ x ∉ E) then 1 else 0) *
          (if v ≠ x ∧ (v ∈ E ↔ x ∉ E) then 1 else 0) := by
      simp only [opp, oppS, Finset.sum_mul_sum]
      rw [Finset.sum_comm (s := X) (t := C a)]
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_comm
    rw [hrhs]
    unfold needP
    apply Finset.sum_le_sum
    intro u hu
    apply Finset.sum_le_sum
    intro v hv
    split_ifs with hc
    · obtain ⟨hux, hvx, hadj⟩ := hc
      obtain ⟨E, hE, he1, he2⟩ := key u v a b t hu hv ha hb hcx la lb hux hvx hadj
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun E => (if u ≠ x ∧ (u ∈ E ↔ x ∉ E) then 1 else 0) *
          (if v ≠ x ∧ (v ∈ E ↔ x ∉ E) then 1 else 0)) (fun _ _ => Nat.zero_le _) hE)
      simp [hux, hvx, he1, he2]
    · exact Nat.zero_le _
  have hc : ∀ i < 173, x ∈ C i → i = c x 0 ∨ i = c x 1 ∨ i = c x 2 :=
    fun i hi hxi => hcof i hi x hxi
  have e01 := hP (c x 0) (c x 1) (c x 2) h0 h1 hc l0 l1
  have e02 := hP (c x 0) (c x 2) (c x 1) h0 h2
    (fun i hi hxi => by rcases hc i hi hxi with h | h | h <;> simp [h]) l0 l2
  have e12 := hP (c x 1) (c x 2) (c x 0) h1 h2
    (fun i hi hxi => by rcases hc i hi hxi with h | h | h <;> simp [h]) l1 l2
  unfold need e2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  omega

end Jy04Aux

namespace Jy04Aux

theorem balance_exists (D P1 P2 P3 E : Finset ℕ) (x : ℕ)
    (h1D : P1 ⊆ D) (h2D : P2 ⊆ D) (h3D : P3 ⊆ D) (hxD : x ∈ D)
    (hx1 : x ∉ P1) (hx2 : x ∉ P2) (hx3 : x ∉ P3)
    (d12 : Disjoint P1 P2) (d13 : Disjoint P1 P3) (d23 : Disjoint P2 P3)
    (c1 : P1.card ≤ 2) (c2 : P2.card ≤ 2) (c3 : P3.card ≤ 2)
    (hxE : x ∈ E) (hE3 : 3 ≤ E.card)
    (n1 : ¬ P1 ⊆ E) (n2 : ¬ P2 ⊆ E) (n3 : ¬ P3 ⊆ E) :
    ∃ m : ℕ → ℝ, (∀ y ∈ D, 0 < m y) ∧
      2 * (∑ y ∈ insert x P1, m y) = ∑ y ∈ D, m y ∧
      2 * (∑ y ∈ insert x P2, m y) = ∑ y ∈ D, m y ∧
      2 * (∑ y ∈ insert x P3, m y) = ∑ y ∈ D, m y ∧
      2 * (∑ y ∈ E, m y) = ∑ y ∈ D, m y := by
  set T := E.erase x with hT
  have hTc : T.card + 1 = E.card := Finset.card_erase_add_one hxE
  have hT2 : (2 : ℝ) ≤ T.card := by exact_mod_cast (show 2 ≤ T.card by omega)
  have hTpos : (0 : ℝ) < T.card := by linarith
  set cc : ℝ := 6 / T.card with hcc
  have hcc_pos : 0 < cc := by positivity
  have hcc_le : cc ≤ 3 := by rw [hcc, div_le_iff₀ hTpos]; linarith
  have hccT : (T.card : ℝ) * cc = 6 := by rw [hcc]; field_simp
  have pet : ∀ P : Finset ℕ, P.card ≤ 2 → ¬ P ⊆ E → (P ∩ T).card ≤ 1 ∧ 1 ≤ (P \ T).card := by
    intro P hP hn
    have hsplit := Finset.card_sdiff_add_card_inter P T
    have hne : (P \ T).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub; apply hn; intro y hy; exact Finset.mem_of_mem_erase (hsub hy)
    have := hne.card_pos
    constructor <;> omega
  obtain ⟨a1, b1⟩ := pet P1 c1 n1
  obtain ⟨a2, b2⟩ := pet P2 c2 n2
  obtain ⟨a3, b3⟩ := pet P3 c3 n3
  set w : Finset ℕ → ℝ := fun P => (6 - cc * (P ∩ T).card) / (P \ T).card with hw
  have wpos : ∀ P : Finset ℕ, (P ∩ T).card ≤ 1 → 1 ≤ (P \ T).card → 0 < w P := by
    intro P h1 h2
    apply div_pos
    · have hk : ((P ∩ T).card : ℝ) ≤ 1 := by exact_mod_cast h1
      have hk0 : (0 : ℝ) ≤ (P ∩ T).card := by positivity
      nlinarith
    · have : (1 : ℝ) ≤ (P \ T).card := by exact_mod_cast h2
      linarith
  have wsum : ∀ P : Finset ℕ, 1 ≤ (P \ T).card →
      ((P ∩ T).card : ℝ) * cc + ((P \ T).card : ℝ) * w P = 6 := by
    intro P h2
    have : ((P \ T).card : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ (P \ T).card := by exact_mod_cast h2
      linarith
    simp only [hw]
    field_simp
    ring
  set R := D \ insert x (P1 ∪ P2 ∪ P3) with hR
  set ρ : ℝ := ∑ y ∈ R, (if y ∈ T then cc else 1) with hρ
  have hρ0 : 0 ≤ ρ := Finset.sum_nonneg (fun y _ => by split_ifs <;> linarith)
  set m : ℕ → ℝ := fun y => if y = x then 6 + ρ else if y ∈ T then cc else
      if y ∈ P1 then w P1 else if y ∈ P2 then w P2 else if y ∈ P3 then w P3 else 1 with hm
  have sP : ∀ P : Finset ℕ, x ∉ P → 1 ≤ (P \ T).card → (∀ y ∈ P \ T, m y = w P) →
      ∑ y ∈ P, m y = 6 := by
    intro P hxP h2 hmw
    rw [← Finset.sum_inter_add_sum_sdiff P T]
    have e1 : ∑ y ∈ P ∩ T, m y = ∑ y ∈ P ∩ T, cc := by
      apply Finset.sum_congr rfl
      intro y hy
      have hyT := (Finset.mem_inter.1 hy).2
      have hyx : y ≠ x := fun h => hxP (h ▸ (Finset.mem_inter.1 hy).1)
      simp only [hm, hyx, hyT, ite_true, ite_false]
    rw [e1, Finset.sum_congr rfl hmw, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
      nsmul_eq_mul]
    exact wsum P h2
  have s1 : ∑ y ∈ P1, m y = 6 := sP P1 hx1 b1 (fun y hy => by
      obtain ⟨hy1, hyT⟩ := Finset.mem_sdiff.1 hy
      have hyx : y ≠ x := fun h => hx1 (h ▸ hy1)
      simp only [hm, hyx, hyT, hy1, ite_true, ite_false])
  have s2 : ∑ y ∈ P2, m y = 6 := sP P2 hx2 b2 (fun y hy => by
      obtain ⟨hy2, hyT⟩ := Finset.mem_sdiff.1 hy
      have hyx : y ≠ x := fun h => hx2 (h ▸ hy2)
      have hy1 : y ∉ P1 := Finset.disjoint_right.1 d12 hy2
      simp only [hm, hyx, hyT, hy1, hy2, ite_true, ite_false])
  have s3 : ∑ y ∈ P3, m y = 6 := sP P3 hx3 b3 (fun y hy => by
      obtain ⟨hy3, hyT⟩ := Finset.mem_sdiff.1 hy
      have hyx : y ≠ x := fun h => hx3 (h ▸ hy3)
      have hy1 : y ∉ P1 := Finset.disjoint_right.1 d13 hy3
      have hy2 : y ∉ P2 := Finset.disjoint_right.1 d23 hy3
      simp only [hm, hyx, hyT, hy1, hy2, hy3, ite_true, ite_false])
  have hmx : m x = 6 + ρ := by simp [hm]
  have sA : ∀ P : Finset ℕ, x ∉ P → ∑ y ∈ P, m y = 6 → ∑ y ∈ insert x P, m y = 12 + ρ := by
    intro P hxP hs
    rw [Finset.sum_insert hxP, hs, hmx]
    ring
  have hsub : insert x (P1 ∪ P2 ∪ P3) ⊆ D := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_union] at hy
    rcases hy with rfl | (h | h) | h
    · exact hxD
    · exact h1D h
    · exact h2D h
    · exact h3D h
  have sD : ∑ y ∈ D, m y = 24 + 2 * ρ := by
    rw [← Finset.sum_sdiff hsub]
    have eR : ∑ y ∈ R, m y = ρ := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [hR, Finset.mem_sdiff] at hy
      have h' : y ≠ x ∧ y ∉ P1 ∧ y ∉ P2 ∧ y ∉ P3 := by
        simp only [Finset.mem_insert, Finset.mem_union] at hy
        tauto
      simp only [hm, h'.1, h'.2.1, h'.2.2.1, h'.2.2.2, ite_false]
    have hx123 : x ∉ P1 ∪ P2 ∪ P3 := by simp [hx1, hx2, hx3]
    rw [eR, Finset.sum_insert hx123,
      Finset.sum_union (Finset.disjoint_union_left.2 ⟨d13, d23⟩), Finset.sum_union d12,
      s1, s2, s3, hmx]
    ring
  have sE : ∑ y ∈ E, m y = 12 + ρ := by
    rw [← Finset.add_sum_erase E m hxE, hmx]
    have : ∑ y ∈ E.erase x, m y = ∑ y ∈ T, cc := by
      apply Finset.sum_congr rfl
      intro y hy
      have hyx : y ≠ x := Finset.ne_of_mem_erase hy
      have hyT : y ∈ T := hy
      simp only [hm, hyx, hyT, ite_true, ite_false]
    rw [this, Finset.sum_const, nsmul_eq_mul, hccT]
    ring
  refine ⟨m, ?_, ?_, ?_, ?_, ?_⟩
  · intro y _
    simp only [hm]
    split_ifs
    · linarith
    · exact hcc_pos
    · exact wpos _ a1 b1
    · exact wpos _ a2 b2
    · exact wpos _ a3 b3
    · exact one_pos
  · rw [sA P1 hx1 s1, sD]; ring
  · rw [sA P2 hx2 s2, sD]; ring
  · rw [sA P3 hx3 s3, sD]; ring
  · rw [sE, sD]; ring

end Jy04Aux

namespace Jy04Aux

set_option maxHeartbeats 1000000 in
theorem main_aux (H : Finset (Finset ℕ)) (hHsub : ∀ U ∈ H, U ⊆ Finset.range 171)
    (hX : (H.filter (fun U => U ∉ (Finset.range 173).image C)).card ≤ 5)
    (hR : ((Finset.range 173).filter (fun i => C i ∉ H)).card ≤ 3)
    (ht3 : ∀ x < 171, ∀ y < 171, ∀ z < 171, x ≠ y → x ≠ z → y ≠ z →
      ∃ U₁ ∈ H, ∃ U₂ ∈ H, U₁ ≠ U₂ ∧ ((x ∈ U₁ ↔ y ∉ U₁) ∧ (x ∈ U₁ ↔ z ∉ U₁)) ∧
        ((x ∈ U₂ ↔ y ∉ U₂) ∧ (x ∈ U₂ ↔ z ∉ U₂)))
    (hnf : ¬ ∃ W ∈ H.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ Finset.range 171, 0 < m x) ∧
      ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ Finset.range 171, m x) : False := by
  set B := (Finset.range 173).image C with hB
  set X := H.filter (fun U => U ∉ B) with hXdef
  have memX : ∀ U, U ∈ X ↔ U ∈ H ∧ U ∉ B := fun U => Finset.mem_filter
  have key : ∀ x, x < 171 → ∀ u v a b t : ℕ, u ∈ C a → v ∈ C b → x ∈ C a → x ∈ C b →
      (∀ i < 173, x ∈ C i → i = a ∨ i = b ∨ i = t) → a < 173 → b < 173 → u ≠ x → v ≠ x →
      adjB u v = false → ∃ E ∈ X, (u ∈ E ↔ x ∉ E) ∧ (v ∈ E ↔ x ∉ E) := by
    intro x hx u v a b t hu hv hxa hxb hcx la lb hux hvx hadj
    have hu171 := hCsub a la u hu
    have hv171 := hCsub b lb v hv
    have huv : u ≠ v := by
      rintro rfl
      simp [adjB] at hadj
    obtain ⟨U₁, hU₁, U₂, hU₂, hne, s1, s2⟩ :=
      ht3 x hx u hu171 v hv171 (Ne.symm hux) (Ne.symm hvx) huv
    have hbase_sep : ∀ U, U ∈ B → ((x ∈ U ↔ u ∉ U) ∧ (x ∈ U ↔ v ∉ U)) → U = C t := by
      intro U hUB hs
      rw [hB, Finset.mem_image] at hUB
      obtain ⟨i, hi, rfl⟩ := hUB
      rw [Finset.mem_range] at hi
      by_cases hxi : x ∈ C i
      · rcases hcx i hi hxi with rfl | rfl | rfl
        · exact absurd hu (hs.1.1 hxi)
        · exact absurd hv (hs.2.1 hxi)
        · rfl
      · have hui : u ∈ C i := by
          by_contra h
          exact hxi (hs.1.2 h)
        have hvi : v ∈ C i := by
          by_contra h
          exact hxi (hs.2.2 h)
        exfalso
        have k1 := hcof i hi u hui
        have k2 := hcof i hi v hvi
        simp only [adjB, decide_eq_false_iff_not] at hadj
        rcases k1 with k1 | k1 | k1 <;> rcases k2 with k2 | k2 | k2 <;> omega
    by_cases h1 : U₁ ∈ B
    · by_cases h2 : U₂ ∈ B
      · exact absurd ((hbase_sep U₁ h1 s1).trans (hbase_sep U₂ h2 s2).symm) hne
      · exact ⟨U₂, (memX U₂).2 ⟨hU₂, h2⟩, iff_swap_not s2.1, iff_swap_not s2.2⟩
    · exact ⟨U₁, (memX U₁).2 ⟨hU₁, h1⟩, iff_swap_not s1.1, iff_swap_not s1.2⟩
  have hneedle : ∀ x ∈ Finset.range 171, need x ≤ ∑ E ∈ X, e2 E x := by
    intro x hx
    exact need_le X x (Finset.mem_range.1 hx) (key x (Finset.mem_range.1 hx))
  have h1999 : 1999 ≤ ∑ E ∈ X, ∑ x ∈ Finset.range 171, e2 E x := by
    rw [Finset.sum_comm, ← hneed]
    exact Finset.sum_le_sum hneedle
  have hσ : ∀ E ∈ X, ∑ x ∈ Finset.range 171, e2 E x ≤ 393 := by
    intro E hE
    obtain ⟨hEH, hEB⟩ := (memX E).1 hE
    have hED := hHsub E hEH
    have hc := core E
    have hdel : ∑ x ∈ Finset.range 171, del E x ≤ 102 := by
      by_cases hs1 : E.card ≤ 2
      · have := caseA E E hs1 (fun x _ hxS u _ huE _ => huE.2 hxS)
        omega
      by_cases hs2 : (Finset.range 171 \ E).card ≤ 2
      · have := caseA E (Finset.range 171 \ E) hs2 (fun x hx hxS u _ huE hu => by
          have hxE : x ∈ E := by
            by_contra h
            exact hxS (Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hx, h⟩)
          exact Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hu, fun h => (huE.1 h) hxE⟩)
        omega
      replace hs1 : 3 ≤ E.card := by omega
      replace hs2 : 3 ≤ (Finset.range 171 \ E).card := by omega
      apply caseB E H hR
      intro x hx k0 k1 k2
      by_contra hne0
      have hne : opp E x (c x 0) ≠ 0 ∧ opp E x (c x 1) ≠ 0 ∧ opp E x (c x 2) ≠ 0 := by omega
      obtain ⟨h0, h1, h2, l0, l1, l2, -⟩ := hin x hx
      obtain ⟨L01, L02, L12⟩ := hlin x hx
      obtain ⟨u0, hu0, hu0x, hu0E⟩ := oppS_pos hne.1
      obtain ⟨u1, hu1, hu1x, hu1E⟩ := oppS_pos hne.2.1
      obtain ⟨u2, hu2, hu2x, hu2E⟩ := oppS_pos hne.2.2
      have sub : ∀ i, i < 173 → (C i).erase x ⊆ Finset.range 171 := fun i hi y hy =>
        Finset.mem_range.2 (hCsub i hi y (Finset.mem_of_mem_erase hy))
      have cardle : ∀ i, i < 173 → x ∈ C i → ((C i).erase x).card ≤ 2 := by
        intro i hi hxi
        rw [Finset.card_erase_of_mem hxi]
        rcases hCcard i hi with h | h <;> omega
      have dj : ∀ i j, (∀ y ∈ C i, y ∈ C j → y = x) →
          Disjoint ((C i).erase x) ((C j).erase x) := by
        intro i j h
        rw [Finset.disjoint_left]
        intro y hy hy'
        exact Finset.ne_of_mem_erase hy
          (h y (Finset.mem_of_mem_erase hy) (Finset.mem_of_mem_erase hy'))
      have nsub : ∀ (i u : ℕ) (E' : Finset ℕ), u ∈ C i → u ≠ x → u ∉ E' →
          ¬ (C i).erase x ⊆ E' := fun i u E' hu hux hu' hs =>
        hu' (hs (Finset.mem_erase.2 ⟨hux, hu⟩))
      have main_bal : ∀ E' : Finset ℕ, x ∈ E' → 3 ≤ E'.card →
          u0 ∉ E' → u1 ∉ E' → u2 ∉ E' →
          ∃ m : ℕ → ℝ, (∀ y ∈ Finset.range 171, 0 < m y) ∧
            2 * (∑ y ∈ C (c x 0), m y) = ∑ y ∈ Finset.range 171, m y ∧
            2 * (∑ y ∈ C (c x 1), m y) = ∑ y ∈ Finset.range 171, m y ∧
            2 * (∑ y ∈ C (c x 2), m y) = ∑ y ∈ Finset.range 171, m y ∧
            2 * (∑ y ∈ E', m y) = ∑ y ∈ Finset.range 171, m y := by
        intro E' hxE' hE'3 nu0 nu1 nu2
        obtain ⟨m, hpos, q0, q1, q2, q3⟩ := balance_exists (Finset.range 171)
          ((C (c x 0)).erase x) ((C (c x 1)).erase x) ((C (c x 2)).erase x) E' x
          (sub _ l0) (sub _ l1) (sub _ l2) (Finset.mem_range.2 hx)
          (Finset.notMem_erase x _) (Finset.notMem_erase x _) (Finset.notMem_erase x _)
          (dj _ _ L01) (dj _ _ L02) (dj _ _ L12)
          (cardle _ l0 h0) (cardle _ l1 h1) (cardle _ l2 h2) hxE' hE'3
          (nsub _ _ _ hu0 hu0x nu0) (nsub _ _ _ hu1 hu1x nu1) (nsub _ _ _ hu2 hu2x nu2)
        rw [Finset.insert_erase h0] at q0
        rw [Finset.insert_erase h1] at q1
        rw [Finset.insert_erase h2] at q2
        exact ⟨m, hpos, q0, q1, q2, q3⟩
      obtain ⟨m, hpos, q0, q1, q2, qE⟩ : ∃ m : ℕ → ℝ, (∀ y ∈ Finset.range 171, 0 < m y) ∧
          2 * (∑ y ∈ C (c x 0), m y) = ∑ y ∈ Finset.range 171, m y ∧
          2 * (∑ y ∈ C (c x 1), m y) = ∑ y ∈ Finset.range 171, m y ∧
          2 * (∑ y ∈ C (c x 2), m y) = ∑ y ∈ Finset.range 171, m y ∧
          2 * (∑ y ∈ E, m y) = ∑ y ∈ Finset.range 171, m y := by
        by_cases hxE : x ∈ E
        · exact main_bal E hxE hs1 (fun h => (hu0E.1 h) hxE) (fun h => (hu1E.1 h) hxE)
            (fun h => (hu2E.1 h) hxE)
        · have nin : ∀ u, (u ∈ E ↔ x ∉ E) → u ∉ Finset.range 171 \ E := fun u hu h =>
            (Finset.mem_sdiff.1 h).2 (hu.2 hxE)
          obtain ⟨m, hpos, q0, q1, q2, q3⟩ := main_bal (Finset.range 171 \ E)
            (Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hx, hxE⟩) hs2
            (nin u0 hu0E) (nin u1 hu1E) (nin u2 hu2E)
          refine ⟨m, hpos, q0, q1, q2, ?_⟩
          have := Finset.sum_sdiff hED (f := m)
          linarith
      have hEne : ∀ k, k < 173 → C k ≠ E := fun k hk h =>
        hEB (h ▸ Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩)
      have cne : ∀ i j, i < 173 → (∀ y ∈ C i, y ∈ C j → y = x) → C i ≠ C j := by
        intro i j hi h heq
        have hsub : C i ⊆ {x} := fun y hy =>
          Finset.mem_singleton.2 (h y hy (heq ▸ hy))
        have := Finset.card_le_card hsub
        rw [Finset.card_singleton] at this
        rcases hCcard i hi with h' | h' <;> omega
      have m01 := cne _ _ l0 L01
      have m02 := cne _ _ l0 L02
      have m12 := cne _ _ l1 L12
      have mE0 := hEne _ l0
      have mE1 := hEne _ l1
      have mE2 := hEne _ l2
      apply hnf
      refine ⟨{C (c x 0), C (c x 1), C (c x 2), E}, ?_, ?_, m, hpos, ?_⟩
      · rw [Finset.mem_powerset]
        intro U hU
        simp only [Finset.mem_insert, Finset.mem_singleton] at hU
        rcases hU with rfl | rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [m01, m02, mE0]),
          Finset.card_insert_of_notMem (by simp [m12, mE1]), Finset.card_pair mE2]
      · intro U hU
        simp only [Finset.mem_insert, Finset.mem_singleton] at hU
        rcases hU with rfl | rfl | rfl | rfl <;> assumption
    omega
  have hsum := Finset.sum_le_sum hσ
  rw [Finset.sum_const, smul_eq_mul] at hsum
  omega

end Jy04Aux

theorem Conjectures.TriangleLogSaving.Jy04 : (open scoped Classical in
let test3 := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card
let noFour := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ¬ ∃ W ∈ H.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
    ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ D, m x
let D := Finset.range 171
let tape : ℕ := 28909130065363589940378769380178242605963801500926375613279547741418311631938536238484260256027709690487399551283567147631629599043244397044646018938410129130422655221269790849745482387284177593992302011068400732346266456358572011624251469484379390577978019585792297794639172766306851433070970475199572450327100560581036369836931443663009823367666850489308542227658522616775960384338823771191503617273436925122836687897686165554685600295902662276055705833424102417353514153707000572002419421512369303731723071612667607976469312121512504160129159566222391732301699881804105496446245435927708787532072497141480383066235272006951654883818677244287573591876463442064544908689820725566321042813635790525023862872384984365209477469437552654082761542477326312394415300299280180614928859466523451196042438867661999573601358591046384559313589118685010791612177482690644788289325223573316624396764286956961629049078217186946810653386496001580964013947879229216984358693247100468101063043582858396585539198682652298622385859279541183047032969598932969369527645500652730495078761210960920143389025359258407414598973709643983404715123951543338266742966989763628411500861998516474815607682134607238429772363992932177672668267064324983964187801249230449871069150028
let cell := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 3, (tape / 2^(24*i + 8*j)) % 256 = x+1
let base := (Finset.range 173).image cell
∀ H : Finset (Finset ℕ), H ⊆ D.powerset → H.card = 175 →
  170 ≤ (H ∩ base).card → ¬ (test3 D H ∧ noFour D H)) := by
  intro test3 noFour D tape cell base H hHsub hcard hret hTN
  obtain ⟨ht3, hnf⟩ := hTN
  have hD : D = Finset.range 171 := rfl
  have htape : tape = Jy04Aux.TAPE := rfl
  have hcell : ∀ i < 173, cell i = Jy04Aux.C i := by
    intro i hi
    ext x
    simp only [cell, Finset.mem_filter, hD, htape, Finset.mem_range]
    constructor
    · rintro ⟨hx, j, hj, hb⟩
      rw [Jy04Aux.hbyte i hi j hj] at hb
      exact (Jy04Aux.hmemC i hi x hx).1 ⟨j, hj, hb⟩
    · intro hx
      have hx' := Jy04Aux.hCsub i hi x hx
      obtain ⟨j, hj, hb⟩ := (Jy04Aux.hmemC i hi x hx').2 hx
      exact ⟨hx', j, hj, by rw [Jy04Aux.hbyte i hi j hj]; exact hb⟩
  have hbase : base = (Finset.range 173).image Jy04Aux.C := by
    show (Finset.range 173).image cell = _
    exact Finset.image_congr (fun i hi => hcell i (Finset.mem_range.1 hi))
  apply Jy04Aux.main_aux H
  · intro U hU
    exact Finset.mem_powerset.1 (hHsub hU)
  · have h1 : (H.filter (fun U => U ∈ (Finset.range 173).image Jy04Aux.C)).card +
        (H.filter (fun U => U ∉ (Finset.range 173).image Jy04Aux.C)).card = H.card :=
      Finset.card_filter_add_card_filter_not _
    have h2 : (H ∩ base).card ≤
        (H.filter (fun U => U ∈ (Finset.range 173).image Jy04Aux.C)).card := by
      apply Finset.card_le_card
      intro U hU
      rw [Finset.mem_inter, hbase] at hU
      exact Finset.mem_filter.2 hU
    omega
  · have h1 : H ∩ base ⊆
        ((Finset.range 173).filter (fun i => Jy04Aux.C i ∈ H)).image Jy04Aux.C := by
      intro U hU
      rw [Finset.mem_inter, hbase, Finset.mem_image] at hU
      obtain ⟨hUH, i, hi, rfl⟩ := hU
      exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨hi, hUH⟩, rfl⟩
    have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
    have h3 : ((Finset.range 173).filter (fun i => Jy04Aux.C i ∈ H)).card +
        ((Finset.range 173).filter (fun i => Jy04Aux.C i ∉ H)).card = (Finset.range 173).card :=
      Finset.card_filter_add_card_filter_not _
    rw [Finset.card_range] at h3
    omega
  · intro x hx y hy z hz hxy hxz hyz
    have h := ht3 x (show x ∈ Finset.range 171 from Finset.mem_range.2 hx)
      y (show y ∈ Finset.range 171 from Finset.mem_range.2 hy)
      z (show z ∈ Finset.range 171 from Finset.mem_range.2 hz) hxy hxz hyz
    obtain ⟨U₁, hU₁, U₂, hU₂, hne⟩ := Finset.one_lt_card.1 h
    rw [Finset.mem_filter] at hU₁ hU₂
    exact ⟨U₁, hU₁.1, U₂, hU₂.1, hne, hU₁.2, hU₂.2⟩
  · exact hnf
