import Conjectures.Oeis.A160324Goal1.Windows

-- SPDX-License-Identifier: Apache-2.0

section
namespace Polygonal456.Sieve.Second


def params : Spec := ⟨5000000000000000000000000,6000000,34,50,162,3,22,8,71835⟩
def curve : Curve := [
   ⟨49021,28981⟩,⟨73131,29875⟩,⟨109098,30797⟩,⟨162755,31685⟩,
   ⟨242802,33058⟩,⟨296559,33841⟩,⟨362218,34489⟩,⟨442414,35316⟩,
   ⟨540365,36232⟩,⟨660004,37221⟩,⟨806130,38226⟩,⟨984610,39171⟩,
   ⟨1202605,40235⟩,⟨1468865,41482⟩,⟨1794075,42730⟩,⟨2191288,44017⟩,
   ⟨2676446,45156⟩,⟨3269018,46190⟩,⟨3992787,47726⟩,⟨4876801,49279⟩,
   ⟨5956539,51062⟩,⟨7275332,53001⟩,⟨8886111,55224⟩,⟨10853520,57698⟩,
   ⟨13256520,60253⟩,⟨16191550,62511⟩,⟨19776403,65156⟩,⟨24154953,68264⟩,
   ⟨29502926,71524⟩,⟨36034956,75147⟩,⟨44013194,79341⟩,⟨53757836,84532⟩,
   ⟨65659970,90756⟩,⟨80197268,97793⟩,⟨97953164,103791⟩,⟨119640265,111162⟩,
   ⟨146128949,120432⟩]
def rows : List Band := [
   ⟨26,49021,28981,0,0,1285,1014144,117234,1002180,0⟩,
   ⟨39,73131,29875,0,0,1118,448689,105583,974293,0⟩,
   ⟨58,109098,30797,0,0,994,236445,95405,932321,0⟩,
   ⟨87,162755,31685,0,0,897,135128,86082,874849,0⟩,
   ⟨130,242802,33058,0,0,816,76860,77784,805751,0⟩,
   ⟨163,296559,33841,0,0,748,40096,73478,762826,0⟩,
   ⟨173,296559,33841,1430,2034678,715,25122,72386,751172,38401152⟩,
   ⟨183,362218,34489,1413,1875349,707,21719,71371,740064,31995043⟩,
   ⟨194,362218,34489,1398,1745164,699,18397,70331,728411,25976406⟩,
   ⟨206,362218,34489,1382,1616237,691,15150,69278,716334,20541957⟩,
   ⟨218,362218,34489,1367,1504011,684,12369,68300,704870,16144015⟩,
   ⟨231,442414,35316,1352,1399546,676,9256,67314,693077,13552768⟩,
   ⟨245,442414,35316,1338,1308565,669,6585,66327,681037,10529378⟩,
   ⟨260,442414,35316,1324,1223453,662,3962,65345,668833,7972095⟩,
   ⟨276,540365,36232,1310,1143823,655,1384,64373,656534,6627920⟩,
   ⟨293,540365,36232,1296,1069314,648,0,63415,644208,4734047⟩,
   ⟨311,540365,36232,1282,999589,641,0,62474,631906,3154819⟩,
   ⟨330,660004,37221,1269,938853,635,0,61551,619661,2547909⟩,
   ⟨350,660004,37221,1256,881734,628,0,60650,607541,1479983⟩,
   ⟨371,660004,37221,1243,828011,622,0,59770,595552,595313⟩,
   ⟨393,660004,37221,1231,781256,616,0,58913,583738,0⟩,
   ⟨417,806130,38226,1219,737063,610,0,58045,571641,0⟩,
   ⟨442,806130,38226,1207,695288,604,0,57204,559798,0⟩,
   ⟨469,806130,38226,1196,659002,598,0,56360,547801,0⟩,
   ⟨497,984610,39171,1184,621486,592,0,55548,536158,0⟩,
   ⟨527,984610,39171,1173,588892,587,0,54738,524452,0⟩,
   ⟨559,984610,39171,1162,557924,581,0,53936,512778,0⟩,
   ⟨593,1202605,40235,1151,528498,576,0,53144,501175,0⟩,
   ⟨629,1202605,40235,1141,503017,571,0,52366,489712,0⟩,
   ⟨667,1202605,40235,1130,476315,565,0,51602,478397,0⟩,
   ⟨707,1202605,40235,1120,453188,560,0,50855,467287,0⟩,
   ⟨750,1468865,41482,1110,431100,555,0,50109,456149,0⟩,
   ⟨795,1468865,41482,1100,410003,550,0,49383,445277,0⟩,
   ⟨843,1468865,41482,1091,391824,546,0,48664,434484,0⟩,
   ⟨894,1794075,42730,1081,372482,541,0,47954,423806,0⟩,
   ⟨948,1794075,42730,1072,355811,536,0,47255,413280,0⟩,
   ⟨1005,1794075,42730,1063,339807,532,0,46570,402958,0⟩,
   ⟨1066,1794075,42730,1054,324442,527,0,45888,392680,0⟩,
   ⟨1131,2191288,44017,1045,309690,523,0,45213,382512,0⟩,
   ⟨1200,2191288,44017,1036,295522,518,0,44548,372504,0⟩,
   ⟨1273,2191288,44017,1027,281916,514,0,43895,362693,0⟩,
   ⟨1350,2676446,45156,1019,270272,510,0,43255,353096,0⟩,
   ⟨1432,2676446,45156,1010,257660,505,0,42621,343613,0⟩,
   ⟨1519,2676446,45156,1002,246864,501,0,41997,334309,0⟩,
   ⟨1611,3269018,46190,994,236445,497,0,41384,325200,0⟩,
   ⟨1709,3269018,46190,986,226386,493,0,40777,316217,0⟩,
   ⟨1813,3269018,46190,978,216675,489,0,40179,307407,0⟩,
   ⟨1923,3269018,46190,971,208452,486,0,39591,298786,0⟩,
   ⟨2040,3992787,47726,963,199356,482,0,39010,290314,0⟩,
   ⟨2164,3992787,47726,956,191653,478,0,38439,282037,0⟩,
   ⟨2295,3992787,47726,948,183130,474,0,37878,273954,0⟩,
   ⟨2434,4876801,49279,941,175909,471,0,37325,266040,0⟩,
   ⟨2581,4876801,49279,934,168902,467,0,36781,258309,0⟩,
   ⟨2737,4876801,49279,927,162101,464,0,36246,250762,0⟩,
   ⟨2903,4876801,49279,920,155500,460,0,35716,243344,0⟩,
   ⟨3079,5956539,51062,913,149090,457,0,35194,236097,0⟩,
   ⟨3266,5956539,51062,907,143745,454,0,34679,229009,0⟩,
   ⟨3464,5956539,51062,900,137676,450,0,34172,222094,0⟩,
   ⟨3674,7275332,53001,894,132612,447,0,33673,215350,0⟩,
   ⟨3897,7275332,53001,887,126862,444,0,33180,208752,0⟩,
   ⟨4133,7275332,53001,881,122064,441,0,32696,202339,0⟩,
   ⟨4383,8886111,55224,875,117382,438,0,32219,196084,0⟩,
   ⟨4649,8886111,55224,869,112813,435,0,31748,189972,0⟩,
   ⟨4931,8886111,55224,863,108353,432,0,31284,184018,0⟩,
   ⟨5230,8886111,55224,857,104000,429,0,30827,178219,0⟩,
   ⟨5547,10853520,57698,851,99750,426,0,30377,172576,0⟩,
   ⟨5883,10853520,57698,845,95601,423,0,29933,167073,0⟩,
   ⟨6239,10853520,57698,839,91548,420,0,29497,161735,0⟩,
   ⟨6617,13256520,60253,834,88243,417,0,29066,156524,0⟩,
   ⟨7018,13256520,60253,828,84360,414,0,28641,151452,0⟩,
   ⟨7443,13256520,60253,822,80567,411,0,28223,146527,0⟩,
   ⟨7894,13256520,60253,817,77472,409,0,27811,141738,0⟩,
   ⟨8372,16191550,62511,812,74435,406,0,27405,137082,0⟩,
   ⟨8879,16191550,62511,806,70865,403,0,27006,132570,0⟩,
   ⟨9417,16191550,62511,801,67952,401,0,26611,128165,0⟩,
   ⟨9988,19776403,65156,796,65091,398,0,26222,123890,0⟩,
   ⟨10593,19776403,65156,791,62283,396,0,25840,119753,0⟩,
   ⟨11235,19776403,65156,786,59526,393,0,25462,115720,0⟩,
   ⟨11916,24154953,68264,781,56818,391,0,25090,111810,0⟩,
   ⟨12638,24154953,68264,776,54159,388,0,24724,108022,0⟩,
   ⟨13404,24154953,68264,771,51546,386,0,24363,104344,0⟩,
   ⟨14216,24154953,68264,767,49489,384,0,24007,100774,0⟩,
   ⟨15077,29502926,71524,762,46957,381,0,23657,97320,0⟩,
   ⟨15990,29502926,71524,757,44469,379,0,23312,93971,0⟩,
   ⟨16959,29502926,71524,753,42509,377,0,22971,90714,0⟩,
   ⟨17987,36034956,75147,748,40096,374,0,22636,87568,0⟩,
   ⟨19077,36034956,75147,744,38194,372,0,22305,84512,0⟩,
   ⟨20233,36034956,75147,739,35852,370,0,21980,81562,0⟩,
   ⟨21459,36034956,75147,735,34006,368,0,21659,78698,0⟩,
   ⟨22759,44013194,79341,730,31732,365,0,21343,75928,0⟩,
   ⟨24138,44013194,79341,726,29939,363,0,21031,73241,0⟩,
   ⟨25600,44013194,79341,722,28168,361,0,20724,70644,0⟩,
   ⟨27151,53757836,84532,718,26419,359,0,20421,68127,0⟩,
   ⟨28796,53757836,84532,714,24692,357,0,20123,65697,0⟩,
   ⟨30541,53757836,84532,709,22562,355,0,19829,63342,0⟩,
   ⟨32391,65659970,90756,705,20881,353,0,19540,61071,0⟩,
   ⟨34354,65659970,90756,701,19220,351,0,19255,58873,0⟩,
   ⟨36435,65659970,90756,697,17578,349,0,18974,56746,0⟩,
   ⟨38643,65659970,90756,694,16359,347,0,18697,54690,0⟩,
   ⟨40984,80197268,97793,690,14750,345,0,18424,52702,0⟩,
   ⟨43467,80197268,97793,686,13158,343,0,18155,50780,0⟩,
   ⟨46101,80197268,97793,682,11585,341,0,17890,48925,0⟩,
   ⟨48894,97953164,103791,678,10028,339,0,17629,47133,0⟩,
   ⟨51856,97953164,103791,675,8871,338,0,17371,45396,0⟩,
   ⟨54998,97953164,103791,671,7343,336,0,17118,43728,0⟩,
   ⟨58330,97953164,103791,667,5831,334,0,16868,42112,0⟩,
   ⟨61864,119640265,111162,664,4706,332,0,16621,40547,0⟩,
   ⟨65612,119640265,111162,660,3221,330,0,16379,39046,0⟩,
   ⟨69587,119640265,111162,657,2116,329,0,16140,37593,0⟩,
   ⟨71835,146128949,120432,653,655,327,0,16012,36828,0⟩]

set_option maxRecDepth 32000 in
lemma checked : passes params curve 17 rows = true := by decide +kernel

set_option maxRecDepth 32000 in
lemma counted : residual 17 rows ≤ 425903939 := by decide +kernel

set_option maxRecDepth 32000 in
lemma rates : checkedCurve params.j curve = true := by decide +kernel

theorem certified : Certified params 13104 :=
  make_certificate (W:=25793) (T:=3) (A:=2334) (n:=651) (by decide +kernel)
    rates checked counted (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Polygonal456.Sieve.Second
end

section
/-! Keep track of the four small primes dividing the discriminant.
They influence both the point count and the pair estimate. -/

noncomputable section
namespace Polygonal456.Compare
open Real Sieve Ideals Finset

def credit4 (a b c d : Bool) : ℚ :=
  ((if a then 18292 else 0) + (if b then 13525 else 0) + (if c then 8856 else 0) +
    (if d then 7540 else 0))/100000

def factor4 (a b c d : Bool) : ℚ :=
  ((if d then 145 else 170)*((if c then 101 else 122)*
    ((if b then 37 else 50)*((if a then 17 else 26)*1)))) / (170*(122*(50*(26*1))))

def Corner (N : ℕ) (t f : ℚ) :=
  (t:ℝ) ≤ ∑ p ∈ small.toFinset,gain N p ∧ (f:ℝ) = discount N small

variable {N n : ℕ} {z : Spec} {t f : ℚ}

lemma common_bit {p : ℕ} (hp : p.Prime) (hl : 5 ≤ p) {w : ℚ}
    (h : w ≤ raw p/8713509707750570526720000 - 52/(100*(p:ℚ)^2)) :
    (if p ∣ N then (w:ℝ) else 0) ≤ gain N p := by
  split
  next hd => exact small_gain hp hl hd h
  exact gain_nonneg _ _

lemma factor_bit (N p : ℕ) :
    ((if decide (p ∣ N) then (lowerWeight p:ℚ) else upperWeight p):ℝ) = multiplier N p := by
  simp [Sieve.multiplier]

lemma realized (N : ℕ) : ∃ a b c d, Corner N (credit4 a b c d) (factor4 a b c d) := by
  refine ⟨decide (5 ∣ N),decide (7 ∣ N),decide (11 ∣ N),decide (13 ∣ N),?_,?_⟩
  · have h₅ := common_bit (N:=N) (p:=5) (w:=18292/100000) (by decide) (by decide) (by decide +kernel)
    have h₇ := common_bit (N:=N) (p:=7) (w:=13525/100000) (by decide) (by decide) (by decide +kernel)
    have h₁ := common_bit (N:=N) (p:=11) (w:=8856/100000) (by decide) (by decide) (by decide +kernel)
    have h₃ := common_bit (N:=N) (p:=13) (w:=7540/100000) (by decide) (by decide) (by decide +kernel)
    simp [credit4,small,sum_insert,apply_ite (Rat.cast (K:=ℝ)),add_div,ite_div] at h₅ h₇ h₁ h₃ ⊢
    linarith only [h₅,h₇,h₁,h₃]
  · have ha := factor_bit N 5
    have hb := factor_bit N 7
    have hc := factor_bit N 11
    have hd := factor_bit N 13
    norm_num [lowerWeight,upperWeight] at ha hb hc hd
    simp only [discount,small,scale,peak,Nat.cast_mul,Nat.cast_one,← ha,← hb,← hc,← hd]
    norm_num [factor4,lowerWeight,upperWeight,max_def,apply_ite (Rat.cast (K:=ℝ))]

lemma Corner.supply4 (h : Corner (6*n+1) t f) (hs : Squarefree (6*n+1)) (z : Spec) :
    Ideals.supply ((6*n+1:ℕ):ℝ) * √((6*n+1:ℕ):ℝ) * exp (t + z.credit (6*n+1)) ≤
      (points n).card := by
  have hd : Disjoint small.toFinset z.pool := by
    simp [small,Spec.pool,primes,Finset.disjoint_left]
  have ht := effective_saved hs (small.toFinset ∪ z.pool)
  rw [sum_union hd] at ht
  have hp := Ideals.supply_pos (by positivity : (0:ℝ) < ((6*n+1:ℕ):ℝ))
  apply le_trans _ ht
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (add_le_add h.1 le_rfl)) (by positivity)

end Polygonal456.Compare
end
end

section
/-! A tangent to the exponential reduces the comparison, for every
value of the prime sum, to a negative discriminant test. -/

noncomputable section
namespace Polygonal456.Compare
open Real Sieve Ideals Finset

def taylor (x : ℚ) : ℚ := 1+x*(1+x*(1+x*(1+x*(1+x/5)/4)/3)/2)

abbrev beats (a f u k b t d : ℚ) :=
  0 ≤ t+u ∧ (a*d*f+k/taylor (t+u))^2 < 4*(a*d)*(k*(1-u)-b)

abbrev wins (a f u : ℚ) (K D : ℕ) :=
  ∀ i j l m : Bool, beats a f u K (D/1000) (credit4 i j l m) (factor4 i j l m)

variable {N K D : ℕ} {a f u k b t d : ℚ} {s q : ℝ}

lemma taylor_bounds (x : ℚ) (hx : 0 ≤ x) :
    0 < (taylor x:ℝ) ∧ (taylor x:ℝ) ≤ exp (x:ℝ) := by
  have hx' : (0:ℝ) ≤ x := by exact_mod_cast hx
  unfold taylor
  push_cast
  refine ⟨by positivity,le_trans (le_of_eq ?_) (Real.sum_le_exp_of_nonneg hx' 6)⟩
  norm_num [sum_range_succ,Nat.factorial]
  ring

lemma tangent (hu : 0 ≤ t+u) (hs : exp ((t:ℝ)+s) ≤ q) :
    s+1-(u:ℝ) ≤ q/(taylor (t+u):ℝ) := by
  obtain ⟨he,he'⟩ := taylor_bounds _ hu
  have h := Real.add_one_le_exp (t+s-((↑(t+u):ℝ)))
  rw [exp_sub] at h
  apply le_trans _ (h.trans (div_le_div₀ ((exp_pos _).le.trans hs) hs he he'))
  push_cast
  exact le_of_eq (by ring)

lemma quadratic {A F U B K E : ℝ} (ha : 0 < A) (hk : 0 ≤ K)
    (h : (A*F+K/E)^2 < 4*A*(K*(1-U)-B)) (ht : s+1-U ≤ q/E) :
    B + K*s < A*(q^2-F*q) := by
  have hv := mul_le_mul_of_nonneg_left ht hk
  rw [show K*(q/E) = q*(K/E) by ring] at hv
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 4*A)
  linarith only [h,sq_nonneg (2*A*q-(A*F+K/E)),mul_le_mul_of_nonneg_left hv ha.le]

lemma wins.strict (h : wins a f u K D) (ha : 0 < a)
    (hh : exp ((∑ p ∈ small.toFinset,gain N p) + s) ≤ q) :
    (D:ℝ)/1000 + K*s < a*discount N small*(q^2-f*q) := by
  obtain ⟨i,j,l,m,h₁,h₂⟩ := realized N
  have hp := (discount_range N small).1
  have hu : (0:ℝ) < a := by exact_mod_cast ha
  obtain ⟨hu',hd⟩ := h i j l m
  have hd' := (Rat.cast_lt (K:=ℝ)).mpr hd
  push_cast at hd'
  rw [h₂] at hd'
  apply quadratic (mul_pos hu hp) (Nat.cast_nonneg K) hd'
  exact tangent hu' ((exp_le_exp.mpr (add_le_add h₁ le_rfl)).trans hh)

end Polygonal456.Compare
end
end

section
/-! Numerical comparison on an interval. The bounds on the number
of points and the growth factor are checked by raising to positive
integer powers. -/

noncomputable section
namespace Polygonal456.Compare
open Real Sieve Ideals Finset Sky

structure Fit (z : Spec) (D k r C : ℕ) (N : ℝ) (s b g : ℝ) (a f u : ℚ) : Prop where
  xsize : 24*3^k*(z.X:ℝ) ≤ N*radius r^2
  slo : 0 < s
  shi : s^224*N ≤ (471/1250)^224
  blo : 0 < b
  bhi : b^2 ≤ N
  glo : 1 ≤ g
  ghi : (N^2*radius r^2)^3 ≤ (6*3^k*(z.H:ℝ))^3*g^22
  alo : 0 < a
  ahi : (a:ℝ)*C*(g*ratio) ≤ 3*3^k*s^2
  flo : 0 < f
  fhi : 4*(C:ℝ) ≤ (f:ℝ)*s*radius r^2*b
  score : wins a f u z.K D

def Ready (z : Spec) (D k r C : ℕ) (N : ℝ) :=
  ∃ s b g a f u, Fit z D k r C N s b g a f u

abbrev test (z : Spec) (D k r C l h : ℕ) (s b g a f u : ℚ) :=
  24*3^k*(z.X:ℚ) ≤ (l:ℚ)*(r/1000:ℚ)^2 ∧
  0 < s ∧ s^224*h ≤ (471/1250)^224 ∧
  0 < b ∧ b^2 ≤ l ∧
  1 ≤ g ∧ ((h:ℚ)^2*(r/1000:ℚ)^2)^3 ≤ (6*3^k*(z.H:ℚ))^3*g^22 ∧
  0 < a ∧ a*C*(g*(923/1000)) ≤ 3*3^k*s^2 ∧
  0 < f ∧ 4*(C:ℚ) ≤ f*s*(r/1000:ℚ)^2*b ∧ wins a f u z.K D

variable {z : Spec} {D k r C l h : ℕ} {N : ℝ} {s b g a f u : ℚ}

lemma ready_of_test (ht : test z D k r C l h s b g a f u) (hl : (l:ℝ) ≤ N) (hh : N ≤ h) :
    Ready z D k r C N := by
  obtain ⟨hx,hs,hs',hb,hb',hg,hg',ha,ha',hf,hf',hw⟩ := ht
  have hp : 0 ≤ N := (Nat.cast_nonneg l).trans hl
  refine ⟨s,b,g,a,f,u,?_,?_,?_,?_,?_,?_,?_,ha,?_,hf,?_,hw⟩
  · have hi := Rat.cast_le (K:=ℝ) |>.mpr hx
    push_cast at hi
    exact hi.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
  · exact_mod_cast hs
  · have hi := Rat.cast_le (K:=ℝ) |>.mpr hs'
    push_cast at hi
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans hi
  · exact_mod_cast hb
  · have hi := Rat.cast_le (K:=ℝ) |>.mpr hb'
    push_cast at hi
    exact hi.trans hl
  · exact_mod_cast hg
  · have hi := Rat.cast_le (K:=ℝ) |>.mpr hg'
    push_cast at hi
    unfold radius
    exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hp hh 2) (sq_nonneg _)) 3).trans hi
  · have hi := Rat.cast_le (K:=ℝ) |>.mpr ha'
    push_cast at hi
    exact hi
  · have hi := Rat.cast_le (K:=ℝ) |>.mpr hf'
    push_cast at hi
    exact hi

end Polygonal456.Compare
end
end

section
/-! The discriminant tests imply a strict lower bound on the number
of close pairs required by the angular constraint. -/

noncomputable section
namespace Polygonal456.Compare
open Real Sieve Ideals Finset Sky

variable {z : Spec} {D k r C N n : ℕ} {s b g : ℝ} {a f u : ℚ}

lemma power_supply {x : ℝ} (hx : 0 < x) (h : s^224*x ≤ (471/1250)^224) :
    s ≤ Ideals.supply x := by
  apply le_of_pow_le_pow_left₀ (by decide : (224:ℕ) ≠ 0) (Ideals.supply_pos hx).le
  rw [Ideals.supply,mul_pow,← rpow_mul_natCast hx.le,
    show -(1/224:ℝ)*↑(224:ℕ) = -1 by norm_num,rpow_neg_one,← div_eq_mul_inv,le_div_iff₀ hx]
  exact h

lemma credit_sum (z : Spec) (N : ℕ) : 0 ≤ z.credit N := sum_nonneg fun _ _ => gain_nonneg _ _

lemma full_supply (hs : Squarefree (6*n+1)) (z : Spec) :
    Ideals.supply ((6*n+1:ℕ):ℝ) * √((6*n+1:ℕ):ℝ) *
      exp ((∑ p ∈ small.toFinset,gain (6*n+1) p) + z.credit (6*n+1)) ≤ (points n).card := by
  have hd : Disjoint small.toFinset z.pool := by
    simp [small,Spec.pool,primes,Finset.disjoint_left]
  have ht := effective_saved hs (small.toFinset ∪ z.pool)
  rwa [sum_union hd] at ht

lemma amplified {A F d q B P : ℝ} (hc : 0 < C) (hg : 0 < g) (hd : 0 < d) (ha : 0 < A)
    (hb : 0 ≤ B) (hp : A*C*g ≤ P) (h : B < A*d*(q^2-F*q)) :
    C*(g*B/d) < P*(q^2-F*q) := by
  have hq := pos_of_mul_pos_right (hb.trans_lt h) (mul_pos ha hd).le
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hp hq.le)
  rw [← mul_div_assoc,div_lt_iff₀ hd]
  linarith only [mul_lt_mul_of_pos_left h (show 0 < (C:ℝ)*g by positivity)]

def priceBound (z : Spec) (D N : ℕ) (g : ℝ) :=
  g * ratio * (D/1000 + z.K*z.credit N) / discount N small

lemma Fit.surplus (h : Fit z D k r C ((6*n+1:ℕ):ℝ) s b g a f u)
    (hs : Squarefree (6*n+1)) (hc : 0 < C) :
    ∃ q : ℝ, 0 < q ∧ (↑(points n).card:ℝ) = q*s*√((6*n+1:ℕ):ℝ) ∧
      C*priceBound z D (6*n+1) g < (3*3^k*s^2)*(q^2-f*q) := by
  have hv := h.slo
  have hn : 0 < ((6*n+1:ℕ):ℝ) := by positivity
  let q := (↑(points n).card:ℝ)/(s*√((6*n+1:ℕ):ℝ))
  have hh : exp ((∑ p ∈ small.toFinset,gain (6*n+1) p) + z.credit (6*n+1)) ≤ q := by
    rw [show q = _ from rfl,le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (power_supply hn h.shi) (by positivity)) (by positivity)).trans (full_supply hs z)
  refine ⟨q,(exp_pos _).trans_le hh,?_,?_⟩
  · rw [mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact amplified hc (mul_pos (zero_lt_one.trans_le h.glo) ratio_pos) (discount_range _ _).1
    (Rat.cast_pos.mpr h.alo) (add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (credit_sum _ _)))
    h.ahi (h.score.strict h.alo hh)

end Polygonal456.Compare
end
end

section
/-! Relating the growth parameter to the extent of the sample. -/

noncomputable section
namespace Polygonal456.Compare
open Real Sieve Ideals Sky

variable {z : Spec} {D k r C N m : ℕ} {s b g : ℝ} {a f u : ℚ}

def limit (z : Spec) (g : ℝ) := z.L + 22*log g/3

lemma exact_growth (hz : z.u = 3) (hv : z.v = 22) (hg : 1 ≤ g) :
    growth z.L z.ρ (limit z g) = g := by
  rw [growth,Spec.ρ,hz,hv,limit]
  convert exp_log (zero_lt_one.trans_le hg) using 1
  push_cast
  congr 1
  ring

lemma upper_limit (hz : z.Valid) (hg : 1 ≤ g) :
    exp (limit z g)^3 = (z.H:ℝ)^3*g^22 := by
  have hp : (0:ℝ) < z.H := by exact_mod_cast (zero_lt_one.trans hz.1)
  rw [limit,Spec.L,exp_add,exp_log hp,mul_pow,← exp_nat_mul]
  rw [show (↑(3:ℕ):ℝ)*(22*log g/3)=↑(22:ℕ)*log g by push_cast;ring,
    exp_nat_mul,exp_log (zero_lt_one.trans_le hg)]

def extent (r k : ℕ) (x : ℝ) := x*radius r^2/(24*3^k)

lemma Fit.cap_limit (h : Fit z D k r C N s b g a f u) (hz : z.Valid)
    : log (N*(4*extent r k N):ℝ) ≤ limit z g := by
  have hh : 0 < (N:ℝ) := (pow_pos h.blo 2).trans_le h.bhi
  have hx : 0 < extent r k N := by
    have he : (z.X:ℝ) ≤ extent r k N := by
      rw [extent,le_div_iff₀ (by positivity),mul_comm];exact h.xsize
    exact hz.Xpos he
  rw [← exp_le_exp,exp_log (by positivity : (0:ℝ) < N*(4*extent r k N))]
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (exp_pos _).le
  rw [upper_limit hz h.glo]
  apply le_of_mul_le_mul_left _ (show 0 < ((6:ℝ)*3^k)^3 by positivity)
  rw [← mul_pow,show ((6:ℝ)*3^k)^3*((z.H:ℝ)^3*g^22) = (6*3^k*(z.H:ℝ))^3*g^22 by ring]
  apply le_trans _ h.ghi
  apply pow_le_pow_left₀ (by positivity)
  unfold extent
  exact le_of_eq (by field_simp;ring)

lemma Fit.payment (h : Fit z D k r C N s b g a f u)
    (hz : Certified z D) (hu : z.u = 3) (hv : z.v = 22)
    (hs : Squarefree N) (hN : Limited N z.T)
    (hm : (m:ℝ) ≤ 4*extent r k N) (hm' : (6*3^k)*m < N) :
    Budget N (6*3^k) m (extent r k N) (priceBound z D N g) := by
  have hx : (z.X:ℝ) ≤ extent r k N := by
    rw [extent,le_div_iff₀ (by positivity),mul_comm];exact h.xsize
  have hu' : z.L ≤ limit z g := by
    rw [limit];linarith only [log_nonneg h.glo]
  have hb := hz.eval hs hN hx hu' (h.cap_limit hz.valid) hm' hm
  rw [exact_growth hu hv h.glo] at hb
  exact hb

end Polygonal456.Compare
end
end

section
/-! Choose the length of the sample by rounding down four times
its total mass. -/

noncomputable section
namespace Polygonal456.Compare
open Real Sieve Ideals Sky Caps

variable {z : Spec} {D k r C n : ℕ} {s b g X δ : ℝ} {a f u : ℚ}

lemma radius_range (hr : 0 < r) (hr' : r ≤ 100) :
    0 < radius r^2 ∧ radius r^2 ≤ 1/100 := by
  have h : radius r ≤ 1/10 := by
    unfold radius;linarith [show (r:ℝ) ≤ 100 by exact_mod_cast hr']
  have hp : 0 < radius r := by unfold radius;positivity
  exact ⟨by positivity,(pow_le_pow_left₀ hp.le h 2).trans (by norm_num)⟩

lemma cut_range (hr : 0 < r) (hr' : r ≤ 100) :
    0 < cut r ∧ cut r < 1 ∧ 1 < 2*(cut r)^2 := by
  obtain ⟨hl,hu⟩ := radius_range hr hr'
  have h : 99/100 ≤ cut r := by unfold cut;linarith
  exact ⟨by linarith,by unfold cut;linarith,by nlinarith⟩

lemma adjust (hr : 0 < r) (hr' : r ≤ 100) (hx : 1 ≤ X)
    (hd : 0 < δ) (he : X = (1-cut r)/δ) :
    δ*(⌊4*X⌋₊:ℝ) < 1 ∧ 2*(1-(cut r)^2) < δ*((⌊4*X⌋₊:ℝ)+1) ∧ X < ⌊4*X⌋₊ := by
  have hv : 0 ≤ 4*X := by linarith
  have h := Nat.floor_le hv
  have h' := Nat.lt_floor_add_one (4*X)
  obtain ⟨hl,hu⟩ := radius_range hr hr'
  have hc : δ*X = 1-cut r := by rw [he,mul_div_cancel₀ _ hd.ne']
  refine ⟨?_,?_,by linarith⟩
  · unfold cut at hc
    linarith only [hc,hu,mul_le_mul_of_nonneg_left h hd.le]
  · linarith only [hc,sq_nonneg (1-cut r),mul_lt_mul_of_pos_left h' hd]

lemma extent_eq (n r k : ℕ) :
    extent r k ((6*n+1:ℕ):ℝ) = (1-cut r)/Caps.spacing n k := by
  rw [extent,cut,Caps.spacing]
  push_cast
  field_simp
  ring

lemma Fit.balance (h : Fit z D k r C ((6*n+1:ℕ):ℝ) s b g a f u)
    (hz : Certified z D) (hu : z.u = 3) (hv : z.v = 22)
    (hs : Squarefree (6*n+1)) (hN : Limited (6*n+1) z.T)
    (hr : 0 < r) (hr' : r ≤ 100) (ht : Restricted n k (cut r) C) :
    ((points n).card:ℝ)^2*(radius r^2/4) ≤
      C * ((points n).card + 2*priceBound z D (6*n+1) g*extent r k ((6*n+1:ℕ):ℝ)) := by
  have hx : (z.X:ℝ) ≤ extent r k ((6*n+1:ℕ):ℝ) := by
    rw [extent,le_div_iff₀ (by positivity),mul_comm];exact h.xsize
  have hx' : 1 ≤ extent r k ((6*n+1:ℕ):ℝ) :=
    le_trans (by exact_mod_cast hz.valid.2.1) hx
  let X := extent r k ((6*n+1:ℕ):ℝ)
  let m := ⌊4*X⌋₊
  have he := extent_eq n r k
  have hd : 0 < Caps.spacing n k := by unfold Caps.spacing;positivity
  obtain ⟨h₁,h₂,h₃⟩ := adjust hr hr' hx' hd he
  have hl : 6*3^k*m < 6*n+1 := by
    rw [Caps.spacing,div_mul_eq_mul_div,div_lt_one (by positivity)] at h₁
    have hi : 12*3^k*m < 6*n+1 := by exact_mod_cast h₁
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 6 ≤ 12))) hi
  have hm : (m:ℝ) ≤ 4*X := Nat.floor_le (by unfold X;linarith)
  have hb := h.payment hz hu hv hs hN hm hl
  obtain ⟨ha,hc,hz'⟩ := cut_range hr hr'
  rw [he,show radius r^2/4 = (1-cut r)/2 by unfold cut;ring]
  exact spread hs ht ha hc hz' rfl h₁ h₂ (he.symm.trans_lt h₃) hx' he hb

end Polygonal456.Compare
end
end

section
/-! Increasing the word length by six multiplies the available
capacity by at most 118. The comparison remains strict when the
norm is multiplied by 15360. -/

noncomputable section
namespace Polygonal456.Compare
open Real Sieve Ideals Sky

variable {z : Spec} {D k r C : ℕ} {N : ℝ}

lemma Ready.step (h : Ready z D k r C N) :
    Ready z D (k+6) r (C*118) (15360*N) := by
  obtain ⟨s,b,g,a,f,u,H⟩ := h
  have hs := H.slo
  have hb := H.blo
  have hg := H.glo
  have hn := (sq_nonneg _).trans H.bhi
  have hf := H.fhi
  have hw := H.score
  refine ⟨957/1000*s,619/5*b,565/100*g,a,f,u,?_,by positivity,?_,by positivity,?_,
    by linarith only [hg],?_,H.alo,?_,H.flo,?_,hw⟩
  · rw [pow_add]
    linarith only [H.xsize,show 0 ≤ N*radius r^2 by positivity]
  · have h : (957/1000:ℝ)^224*15360 ≤ 1 := by
      have hh := (Rat.cast_le (K:=ℝ)).mpr (show (957/1000:ℚ)^224*15360 ≤ 1 by decide +kernel)
      push_cast at hh
      exact hh
    calc
      _ = ((957/1000)^224*15360)*(s^224*N) := by rw [mul_pow];ring
      _ ≤ s^224*N := mul_le_of_le_one_left (by positivity) h
      _ ≤ _ := H.shi
  · rw [mul_pow]
    linarith only [H.bhi,hn]
  · have hh : ((15360:ℝ)^2)^3 ≤ ((3:ℝ)^6)^3*(565/100)^22 := by norm_num
    calc
      _ = ((15360:ℝ)^2)^3 * (N^2*radius r^2)^3 := by ring
      _ ≤ ((3:ℝ)^6)^3*(565/100)^22*((6*3^k*(z.H:ℝ))^3*g^22) :=
        mul_le_mul hh H.ghi (by positivity) (by positivity)
      _ = _ := by rw [pow_add];ring
  · push_cast
    rw [pow_add]
    linarith only [H.ahi,show 0 ≤ 3^k*s^2 by positivity]
  · push_cast
    linarith only [hf,Nat.cast_nonneg (α:=ℝ) C]

lemma Ready.iterate (h : Ready z D k r C N) (i : ℕ) :
    Ready z D (k+6*i) r (C*118^i) (15360^i*N) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,pow_succ,← mul_assoc,pow_succ',mul_assoc (15360:ℝ)]
    exact ih.step

end Polygonal456.Compare
end
end

section
/-! Incompatibility of the point lower bound and the packing upper
bound under the hypothesis of confinement. -/

noncomputable section
namespace Polygonal456.Compare
open Real Sieve Ideals Sky Caps

variable {z : Spec} {D k r C n : ℕ} {s b N P q F A x B : ℝ}

lemma inconsistent (hn : 0 < N) (hp : 0 < P) (hq : 0 < q) (hs : 0 < s)
    (hx : 0 < x) (hb : b^2 ≤ N) (hf : 0 < F) (hl : 4*A ≤ F*s*x*b)
    (hu : A*B < (3*P*s^2)*(q^2-F*q))
    (h : (q*s*√N)^2*(x/4) ≤ A * (q*s*√N + 2*B*(N*x/(24*P)))) : False := by
  have hi : 4*A ≤ F*s*x*√N :=
    hl.trans (mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le hb) (by positivity))
  have hv := mul_le_mul_of_nonneg_right hi (show 0 ≤ q*s*√N by positivity)
  rw [show F*s*x*√N*(q*s*√N) = F*q*s^2*x*N by
    rw [← Real.sq_sqrt hn.le,Real.sqrt_sq (Real.sqrt_nonneg N)];ring] at hv
  rw [mul_pow _ (√N),sq_sqrt hn.le] at h
  have hd := mul_lt_mul_of_pos_right hu (show 0 < N*x by positivity)
  have he := mul_le_mul_of_nonneg_left h hp.le
  rw [show P*(A*(q*s*√N+2*B*(N*x/(24*P)))) =
    P*A*q*s*√N + A*B*N*x/12 by field_simp;ring] at he
  linarith only [mul_le_mul_of_nonneg_left hv hp.le,hd,he]

lemma Ready.conflict (h : Ready z D k r C ((6*n+1:ℕ):ℝ))
    (hz : Certified z D) (hu : z.u = 3) (hv : z.v = 22)
    (hs : Squarefree (6*n+1)) (hN : Limited (6*n+1) z.T)
    (hr : 0 < r) (hr' : r ≤ 100) (hc : 0 < C) (ht : Restricted n k (cut r) C) : False := by
  obtain ⟨s,b,g,a,f,u,H⟩ := h
  obtain ⟨q,hq,he,hh⟩ := H.surplus hs hc
  have h' := H.balance hz hu hv hs hN hr hr' ht
  rw [he,extent] at h'
  exact inconsistent (by positivity) (by positivity) hq H.slo (radius_range hr hr').1
    H.bhi (Rat.cast_pos.mpr H.flo) H.fhi hh h'

def Available (N : ℝ) (r k C : ℕ) :=
  ∃ (z : Spec) (D : ℕ), Certified z D ∧ z.u = 3 ∧ z.v = 22 ∧ z.T = 162 ∧ Ready z D k r C N

def Geometric (r k C : ℕ) :=
  ∃ i j, k = i+j ∧ ∀ n, ¬Has n → Quota n i j (cut r) C

lemma of_mean {i j m : ℕ} (h : Mean m r i j C) : Geometric r (i+j) C :=
  ⟨i,j,rfl,fun _ hn => h.quota hn⟩

lemma Geometric.iterate (h : Geometric r k C) (hw : Width r 6 118) (i : ℕ) :
    Geometric r (k+6*i) (C*118^i) := by
  obtain ⟨l,j,rfl,H⟩ := h
  refine ⟨l,j+6*i,Nat.add_assoc ..,?_⟩
  intro n hn
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using (H n hn).extend (hw n hn) i

def Region (r : ℕ) (N : ℝ) := ∃ k C, 0 < C ∧ Geometric r k C ∧ Available N r k C

lemma Region.iterate (h : Region r N) (hw : Width r 6 118) (i : ℕ) :
    Region r (15360^i*N) := by
  obtain ⟨k,C,hc,hg,z,D,hz,hu,hv,ht,hr⟩ := h
  exact ⟨_,_,by positivity,hg.iterate hw i,z,D,hz,hu,hv,ht,hr.iterate i⟩

lemma Region.result (h : Region r ((6*n+1:ℕ):ℝ)) (hr : 0 < r) (hr' : r ≤ 100)
    (hs : Squarefree (6*n+1)) (hN : Limited (6*n+1) 162) : Has n := by
  by_contra hn
  obtain ⟨k,C,hc,⟨i,j,rfl,hg⟩,z,D,hz,hu,hv,ht,h⟩ := h
  rw [← ht] at hN
  exact h.conflict hz hu hv hs hN hr hr' hc ((hg n hn).restricted (by positivity))

end Polygonal456.Compare
end
end

section
namespace Polygonal456.Compare
open Sieve

lemma window0 {N : ℝ} (hl : 202000000000000 ≤ N) (hh : N ≤ 374000000000000) :
    Ready First.params 6811 10 55 1500 N := by
  have h0_0 : test First.params 6811 10 55 1500 202000000000000 237280000000000
    (325039/1000000) 14212670 (1002497/1000000) (13484309/1000000) (429354/1000000) (170/1000) := by decide +kernel
  rcases le_total N (237280000000000:ℝ) with he|h
  · exact ready_of_test h0_0 (by exact_mod_cast hl) (by exact_mod_cast he)
  have h0_1 : test First.params 6811 10 55 1500 237280000000000 275730000000000
    (324821/1000000) 15403895 (1044411/1000000) (12925805/1000000) (396417/1000000) (181/1000) := by decide +kernel
  rcases le_total N (275730000000000:ℝ) with he|h
  · exact ready_of_test h0_1 (by exact_mod_cast h) (by exact_mod_cast he)
  have h0_2 : test First.params 6811 10 55 1500 275730000000000 311810000000000
    (324642/1000000) 16605119 (1080032/1000000) (12485721/1000000) (367942/1000000) (191/1000) := by decide +kernel
  rcases le_total N (311810000000000:ℝ) with he|h
  · exact ready_of_test h0_2 (by exact_mod_cast h) (by exact_mod_cast he)
  have h0_3 : test First.params 6811 10 55 1500 311810000000000 341290000000000
    (324512/1000000) 17658142 (1106972/1000000) (12172106/1000000) (346139/1000000) (197/1000) := by decide +kernel
  rcases le_total N (341290000000000:ℝ) with he|h
  · exact ready_of_test h0_3 (by exact_mod_cast h) (by exact_mod_cast he)
  have h0_4 : test First.params 6811 10 55 1500 341290000000000 362800000000000
    (324423/1000000) 18474035 (1125578/1000000) (11964333/1000000) (330943/1000000) (204/1000) := by decide +kernel
  rcases le_total N (362800000000000:ℝ) with he|h
  · exact ready_of_test h0_4 (by exact_mod_cast h) (by exact_mod_cast he)
  have h0_5 : test First.params 6811 10 55 1500 362800000000000 374000000000000
    (324379/1000000) 19047309 (1134951/1000000) (11862307/1000000) (321026/1000000) (220/1000) := by decide +kernel
  exact ready_of_test h0_5 (by exact_mod_cast h) (by exact_mod_cast hh)

lemma window1 {N : ℝ} (hl : 374000000000000 ≤ N) (hh : N ≤ 1122000000000000) :
    Ready First.params 6811 11 70 3684 N := by
  have h1_0 : test First.params 6811 11 70 3684 374000000000000 506420000000000
    (323940/1000000) 19339079 (1133394/1000000) (14470448/1000000) (480047/1000000) (150/1000) := by decide +kernel
  rcases le_total N (506420000000000:ℝ) with he|h
  · exact ready_of_test h1_0 (by exact_mod_cast hl) (by exact_mod_cast he)
  have h1_1 : test First.params 6811 11 70 3684 506420000000000 701380000000000
    (323470/1000000) 22503777 (1238671/1000000) (13202183/1000000) (413138/1000000) (175/1000) := by decide +kernel
  rcases le_total N (701380000000000:ℝ) with he|h
  · exact ready_of_test h1_1 (by exact_mod_cast h) (by exact_mod_cast he)
  have h1_2 : test First.params 6811 11 70 3684 701380000000000 915700000000000
    (323085/1000000) 26483579 (1332103/1000000) (12246994/1000000) (351472/1000000) (196/1000) := by decide +kernel
  rcases le_total N (915700000000000:ℝ) with he|h
  · exact ready_of_test h1_2 (by exact_mod_cast h) (by exact_mod_cast he)
  have h1_3 : test First.params 6811 11 70 3684 915700000000000 1068380000000000
    (322863/1000000) 30260535 (1389322/1000000) (11726472/1000000) (307815/1000000) (223/1000) := by decide +kernel
  rcases le_total N (1068380000000000:ℝ) with he|h
  · exact ready_of_test h1_3 (by exact_mod_cast h) (by exact_mod_cast he)
  have h1_4 : test First.params 6811 11 70 3684 1068380000000000 1122000000000000
    (322792/1000000) 32686082 (1408001/1000000) (11565816/1000000) (285035/1000000) (235/1000) := by decide +kernel
  exact ready_of_test h1_4 (by exact_mod_cast h) (by exact_mod_cast hh)

lemma window2 {N : ℝ} (hl : 1122000000000000 ≤ N) (hh : N ≤ 7500000000000000) :
    Ready First.params 6811 12 70 7240 N := by
  have h2_0 : test First.params 6811 12 70 7240 1122000000000000 2626780000000000
    (321569/1000000) 33496268 (1528604/1000000) (16139474/1000000) (548697/1000000) (119/1000) := by decide +kernel
  rcases le_total N (2626780000000000:ℝ) with he|h
  · exact ready_of_test h2_0 (by exact_mod_cast hl) (by exact_mod_cast he)
  have h2_1 : test First.params 6811 12 70 7240 2626780000000000 6752200000000000
    (320216/1000000) 51252121 (1977511/1000000) (12370954/1000000) (360121/1000000) (193/1000) := by decide +kernel
  rcases le_total N (6752200000000000:ℝ) with he|h
  · exact ready_of_test h2_1 (by exact_mod_cast h) (by exact_mod_cast he)
  have h2_2 : test First.params 6811 12 70 7240 6752200000000000 7500000000000000
    (320066/1000000) 82171771 (2034978/1000000) (12010342/1000000) (224720/1000000) (243/1000) := by decide +kernel
  exact ready_of_test h2_2 (by exact_mod_cast h) (by exact_mod_cast hh)

lemma window3 {N : ℝ} (hl : 7500000000000000 ≤ N) (hh : N ≤ 57000000000000000) :
    Ready First.params 6811 12 38 5067 N := by
  have h3_0 : test First.params 6811 12 38 5067 7500000000000000 21276710000000000
    (318579/1000000) 86602540 (2289306/1000000) (15113120/1000000) (508741/1000000) (138/1000) := by decide +kernel
  rcases le_total N (21276710000000000:ℝ) with he|h
  · exact ready_of_test h3_0 (by exact_mod_cast hl) (by exact_mod_cast he)
  have h3_1 : test First.params 6811 12 38 5067 21276710000000000 53084460000000000
    (317282/1000000) 145865383 (2937607/1000000) (11682098/1000000) (303282/1000000) (224/1000) := by decide +kernel
  rcases le_total N (53084460000000000:ℝ) with he|h
  · exact ready_of_test h3_1 (by exact_mod_cast h) (by exact_mod_cast he)
  have h3_2 : test First.params 6811 12 38 5067 53084460000000000 57000000000000000
    (317181/1000000) 230400651 (2995181/1000000) (11450249/1000000) (192068/1000000) (253/1000) := by decide +kernel
  exact ready_of_test h3_2 (by exact_mod_cast h) (by exact_mod_cast hh)

lemma window4 {N : ℝ} (hl : 57000000000000000 ≤ N) (hh : N ≤ 670000000000000000) :
    Ready Second.params 13104 12 38 5067 N := by
  have h4_0 : test Second.params 13104 12 38 5067 57000000000000000 670000000000000000
    (313711/1000000) 238746727 (1657404/1000000) (20242065/1000000) (187403/1000000) (210/1000) := by decide +kernel
  exact ready_of_test h4_0 (by exact_mod_cast hl) (by exact_mod_cast hh)

lemma window5 {N : ℝ} (hl : 670000000000000000 ≤ N) (hh : N ≤ 1480000000000000000) :
    Ready Second.params 13104 13 38 15201 N := by
  have h5_0 : test Second.params 13104 13 38 15201 670000000000000000 1463990100000000000
    (312618/1000000) 818535277 (1765823/1000000) (18867071/1000000) (164556/1000000) (216/1000) := by decide +kernel
  rcases le_total N (1463990100000000000:ℝ) with he|h
  · exact ready_of_test h5_0 (by exact_mod_cast hl) (by exact_mod_cast he)
  have h5_1 : test Second.params 13104 13 38 15201 1463990100000000000 1480000000000000000
    (312603/1000000) 1209954585 (1771069/1000000) (18809381/1000000) (111328/1000000) (223/1000) := by decide +kernel
  exact ready_of_test h5_1 (by exact_mod_cast h) (by exact_mod_cast hh)

lemma window6 {N : ℝ} (hl : 1480000000000000000 ≤ N) (hh : N ≤ 11000000000000000000) :
    Ready Second.params 13104 15 38 84960 N := by
  have h6_0 : test Second.params 13104 15 38 84960 1480000000000000000 2675266720000000000
    (311778/1000000) 1216552506 (1542521/1000000) (34592640/1000000) (620485/1000000) (19/1000) := by decide +kernel
  rcases le_total N (2675266720000000000:ℝ) with he|h
  · exact ready_of_test h6_0 (by exact_mod_cast hl) (by exact_mod_cast he)
  have h6_1 : test Second.params 13104 15 38 84960 2675266720000000000 7850970380000000000
    (310283/1000000) 1635624260 (2068933/1000000) (25544264/1000000) (463731/1000000) (106/1000) := by decide +kernel
  rcases le_total N (7850970380000000000:ℝ) with he|h
  · exact ready_of_test h6_1 (by exact_mod_cast h) (by exact_mod_cast he)
  have h6_2 : test Second.params 13104 15 38 84960 7850970380000000000 11000000000000000000
    (309816/1000000) 2801958311 (2268259/1000000) (23229449/1000000) (271108/1000000) (179/1000) := by decide +kernel
  exact ready_of_test h6_2 (by exact_mod_cast h) (by exact_mod_cast hh)

lemma window7 {N : ℝ} (hl : 11000000000000000000 ≤ N) (hh : N ≤ 115200000000000000000) :
    Ready Second.params 13104 16 38 162840 N := by
  have h7_0 : test Second.params 13104 16 38 162840 11000000000000000000 73375705480000000000
    (307202/1000000) 3316624790 (3276434/1000000) (24748289/1000000) (442725/1000000) (115/1000) := by decide +kernel
  rcases le_total N (73375705480000000000:ℝ) with he|h
  · exact ready_of_test h7_0 (by exact_mod_cast hl) (by exact_mod_cast he)
  have h7_1 : test Second.params 13104 16 38 162840 73375705480000000000 115200000000000000000
    (306584/1000000) 8565962028 (3705346/1000000) (21795595/1000000) (171763/1000000) (210/1000) := by decide +kernel
  exact ready_of_test h7_1 (by exact_mod_cast h) (by exact_mod_cast hh)

end Polygonal456.Compare
end

section
/-! All norms from the finite cutoff onwards, when no small
unramified prime splits. -/

noncomputable section
namespace Polygonal456
open Real Sieve Ideals Sky Caps
namespace Compare

variable {k C r : ℕ} {N : ℝ}

lemma first (hg : Geometric r k C) (hc : 0 < C)
    (h : Ready First.params 6811 k r C N) : Region r N :=
  ⟨k,C,hc,hg,_,_,First.certified,rfl,rfl,rfl,h⟩

lemma second (hg : Geometric r k C) (hc : 0 < C)
    (h : Ready Second.params 13104 k r C N) : Region r N :=
  ⟨k,C,hc,hg,_,_,Second.certified,rfl,rfl,rfl,h⟩

lemma plus_one (hg : Geometric r k C) : Geometric r (k+1) (C*3) := by
  classical
  obtain ⟨i,j,rfl,h⟩ := hg
  refine ⟨i,j+1,Nat.add_assoc ..,?_⟩
  intro n hn
  have hu : Uniform n 1 3 (cut r) := by
    intro s u _
    apply le_trans (Finset.card_filter_le _ _)
    decide +kernel
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using (h n hn).grow hu

lemma starting (hl : 7500000000000000 ≤ N) (hh : N ≤ 115200000000000000000) :
    Region 38 N := by
  rcases le_total N 57000000000000000 with h|h
  · exact first (of_mean SkyC.mean12) (by decide) (window3 hl h)
  rcases le_total N 670000000000000000 with h'|h'
  · exact second (of_mean SkyC.mean12) (by decide) (window4 h h')
  rcases le_total N 1480000000000000000 with h|h
  · exact second (plus_one (of_mean SkyC.mean12)) (by decide) (window5 h' h)
  rcases le_total N 11000000000000000000 with h'|h'
  · exact second ((of_mean SkyC.mean9).iterate SkyC.width 1) (by decide) (window6 h h')
  exact second ((of_mean SkyC.mean10).iterate SkyC.width 1) (by decide) (window7 h' hh)

lemma beyond (hl : 7500000000000000 ≤ N) : Region 38 N := by
  obtain ⟨i,hi,hh⟩ := exists_nat_pow_near
    ((one_le_div (by norm_num)).mpr hl) (by norm_num : (1:ℝ) < 15360)
  rw [le_div_iff₀ (by norm_num)] at hi
  rw [div_lt_iff₀ (by norm_num),pow_succ] at hh
  have h₁ : 7500000000000000 ≤ N/15360^i := by
    rw [le_div_iff₀ (by positivity),mul_comm];exact hi
  have h₂ : N/15360^i ≤ 115200000000000000000 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hh]
  have hx := (starting h₁ h₂).iterate SkyC.width i
  rwa [mul_div_cancel₀ _ (by positivity : (15360:ℝ)^i ≠ 0)] at hx

end Compare
open Compare

theorem above_cutoff {n : ℕ} (hs : Squarefree (6*n+1)) (hl : 202000000000000 ≤ 6*n+1)
    (hN : Limited (6*n+1) 162) : Has n := by
  have hi : (202000000000000:ℝ) ≤ ((6*n+1:ℕ):ℝ) := by exact_mod_cast hl
  rcases le_total ((6*n+1:ℕ):ℝ) 374000000000000 with h|h
  · exact (first (of_mean SkyA.mean10) (by decide) (window0 hi h)).result (by decide)
      (by decide) hs hN
  rcases le_total ((6*n+1:ℕ):ℝ) 1122000000000000 with h'|h'
  · exact (first (of_mean SkyB.mean11) (by decide) (window1 h h')).result (by decide)
      (by decide) hs hN
  rcases le_total ((6*n+1:ℕ):ℝ) 7500000000000000 with h|h
  · exact (first (of_mean SkyB.mean12) (by decide) (window2 h' h)).result (by decide)
      (by decide) hs hN
  exact (beyond h).result (by decide) (by decide) hs hN

end Polygonal456
end
end

section
namespace Polygonal456.PlaneTest.Packet
open Wire

def list151 : List Packet := [
  ⟨⟨⟨151,5,27,0x7f8a3d405f2b4f888b894e9129627856b7c605879b692de2b864c7d6257337a24526063611b93788a295b36be19a299e776d283e7c7e29643c57826b2b282ab1928a786266775a26a723d741f4b62557c787a5c8f07907a797be49062298a5b384a34a725b87158b31bf8b5d89756c658c5f5c5e1b967f32879b3916235799e8169665e7c89320b8d818549303331b195875d7fa67939fe6b23d922e45c2558a7f1d3c942a117d7e7c4e975d873296b83dfb789b692e1eb864c8887287f41945b858684e494327f5d9b3939e48925b91338951bf8480135b29260f828183e480217988273879dc7119b71128ad1bf867987511a7c747b787ae48188802119b8f1e262207922b4b622b852196001e1c00232022e4828088791fb771c6aa1a78411c5022b87887c6336934e8a898be4837921801b36ca1c7725b910c8951bf9371135a430a077370724e7d3d978c5b3915dd5799e7ed6a9a67c91975a5b5302679596941b7f8c713d56b83e05789b66d5e247e4c923d840d0e4b7c3f3c3eb17e718c9766793a026b23d6e11ca4255908c4d17660f038e8d8fe47c973d715b393a1c8925b6f0c86b1bf8c90613a89351a929193e4781a817b1b36c9e47725b6f3386b1bf8e814860115a0d838082e4797b901a19b8f21e622076e14c4a22b8d1a4e3d073492181b19e47a907b811fb7723aaa1a77c2e4b022b8f7b474d315e23797a78e47b811a9027387a247119b8f2d8531bf787c771d35622f7e7d7fe48c86278f1b37b9cc5925b872a8b31bf7a2795524b3a95252624e48d8f7c861fb951da6e1a7700a48c22b79868058400d73848785e48e7c8f2719b7121e9e2079214cb622b7b8f6c9321393b8d8e8ce48f27867c273789dc8f19b8f128531bf979191345536629390921b8a66468396b7c5fb879b66d61e47e4c9546680e4f7212444745b189839166a67759daa723d8c20c4a2559666042e9031506467654e8b9183469b36bde7a299e88d2e7c67c9483846a8f898e818280e4884666919b3849cca725b792a84d1bf80840a903b2c7a868587e4848e139427378a248f19b712d8ad1bf82131996127b53111210e48594848e1fb952266e1a79035c7422b818e18666a1b4a8c8f8de48684941319b711e29e2076e2b44a22b83942e2158186a969597e487138e841b37ba345925b791584d1bf686433236154636665674e5855066c273915fd939b66ed3aa65a46a065d591e03600407054e596c64551b395def7ea2e94f3ea05ec69553e0d6632455754564e5a646c061fb83dc3b49e67edbe405ec6b6c9149878e146e6d6f4e5b06556419b7c62d87a8e86cf2945a45c58054d7681445a595b1b648b6139273765df5d9b6735eeb3da45e6102454b4a7e6360621b6539588b19b92df15a9b68b65aa1e7c5d8b646d353339898a881b665839611b36eddda899e8156a65e7c5f3903873267403b383a1b67618b581fb676175da2e8f4e671da4585c5c551969015e5d5f1b68074f7427389e21a29b673612b3da45a4f4f666166484d4e4c1b69745c071fb9a60b879e69576e83dec590706097925050506041b6a5c744f1b37f5cbaba2e7566641dec5b747b398917587675771b6b4f075c19b83e2d78a8e794f26bda4745b835b739561595a581b6c4a016319b7c5d387a8e7970e6bda476017d488578250300021b6d635b4a1b395e117ea2e6b4c25fdec754a30767f276f484b491b6e5b63011fb83e3db49e681642bfdec77630e780d4c106162601b6f014a5b27391603939b6916c659da460432b09828a704142401b705e7d771fb6edd14ea2e7b68aadda4627d21685b4f6e7f7c7e1b7177435e1b3945e75d99e7752e83e7c615e59630956935c5f5d1b7243777d19b6d60fa59b68b5a6a1e7c637723625e5d577576741b737d5e432736edfd6c9b69153a59da46468376c2577346a696b4e5c72962f2736ee036c9b66eec6a65a46696354c687f839497954e5d2f68721b3946195d99e88ed27c67c6572847f216b297073714e5e682f9619b6d5f1a59b674e5a5e67c672f383573763d2d2e2c4e5f9672681fb6ee2f4ea2e84d76525a470363a694e1e5a3437354e6093656f1fb675e95da2e70f1a8e5a472652a463249846764664e616f369319b92e0f5a9b674da65e67c7193638b105b649192904e62366f651b36ee23a899e7ee969a67c736f63487105246d6e6c4e63659336273766215d9b68ce124c5a46c6b3f8e2a905d696a684e7403537319b83dd378a8e86f0e945a46e5369324b5f865152504e75736b031fb9a5f5879e66ac927c5ec6d03595f0c59590102004e766b73531b37f635aba2e8ad9abe5ec6f7329761d6c287172704e7753036b27389ddfa29b68cdee4c5a44b47445c9364224546444e52755141a437de377296e80f3e705bc49512a7e0f4565535052e451414775a73909f45f25b751b8a127f4a7530884123197774761b534741519fb7c5c34b9e6815bebfdec48417d06084d77434042b150517547a0793a2ab31dd8426caa1954f5a0d66737a0b585b591b55563e3a5fb65df5789e69549283dec4d3e0d385696173c3f3d4e573a5a56643796357b96e7af4a825bc4e56568760011c545755e4565a3a3e6736f9f4a125b8b1b85f27f4c3a617c147d0e383b39b1543e565a60799a12a71dd8e2fc8c195536e5c082d97666c6f6d4e4a3149359fb65e0b789e66af6e7c5ec51495894238c324b484ae449356e31a736fa0ca125b75248a127f52310b946937543330321b4b6e3549a43795cb7b96e854b67ddbc50354d6e690068373436b14849316ea07999eea71dd7210474195572b2e058f4689292a281b4d4e692e6437ddc97296e7f4c28fdbc556985361c79726b686a4e4f2e2b4e5fb7c63d4b9e67ee42405ec564e2c1366925e4c4f4de44e2b2e6967390a0c5f25b8b2485f27f542e8f051e6e152c2f2db14c694e2b607939d6b31dd7c194561952b5733762e15425556541b3e0f7e2ca43826378d96e7f73e8fdbc297e099258284b7c7f7db13d2c570fa678a9da5923d7420cb62552a0f345a6875560d0e0c4e3f572c7ea2b86dc74e9e678da6be61c282c761961732c2e2d2fe43c7e0f57a4390a28a719b832c09b18f2f67483c0f1f2d6566644e395412285fb915d1b1a2e84e8a525a42d12235d8847091013111b3b2867546738cde578a768d6ea65e642e540393901116565557b13a6728126076ca2a4d1dd7c26c561952c28305e3170272a292be4381254676436f9d85919b831409b18f330908005916040b080a4e4589523462b675f18d9e694caa6a61c31520f273c0b365053511b4734098964386e358496e8574a7ddbc328980281c60378b888ab1460934526676ca029523d9211c5c25530344872183031363537e44452890964393a20a119b892f08918f3719770c5180211b181a1b42705030a737c62799a767755ea7e6435500e6f080482525153b141301970a0766a12591dd722fc74195367086813171807271734e431930509fb98e17a2a2e70ce68e5a434306068112e35323133e440507019a436c9e05f19b891108918f3b221d113c3d4d2023214e2d4c5f3c6737c5d999a7688ea258664395f9579793e7f5d5e5c1b2f3c224c5fb98de9a2a2e8f71a71da43a4c84941a38874e4d4fb12e223c5f607669ee591dd8e1048c195383c5a937c63853e3d3fe42c5f4c226436ca205f19b772f07718f3f0e133e581a710c0f0d1b2a4d9238a2b6760f8d9e66b75695e1c3d9222521a4e75909391b129380e4da676c9fe9523d6e2e4a42553e4d7252693c7d4f4c4e4e2b0e3892a4386dcb8496e7acb6825bc3c382d912c1d3c3a393be428924d0ea43939e0a119b771107718f43607e2a8a83266261631b362548449fb9162fb1a2e7b576adda4414872886e09384a494bb135446025a076c9d64d1dd84194aa19542252c3d1243132724264e37604448a738ce1b78a7672d169a66440440b2055447b464547e434482560a436fa285919b7d2c06518f474b4581160c97494a484e31950b40643825c98d96e80cc2705bc450b59187f0e91090a081b33404b9562b86e394e9e68765a41e1c4695568964611f979496b1324b400b6678aa265923d8c1f44a2554440888c755846424143e4300b954b643909d8a719b7d1406518f138273028f4069808381e4212d23145fb6b1da921a7900a47422b11230e7c542f8f212220b12314822d6078623c741718536871201122d1f1c066a6d2f2c2e1b228214236737361b87a768d51665e6410141026195c961615174e20232d8264395e17ae9b680e4e945741b265e163f8455242725b1268d371ca077a23c8c1717b3688f2011937796a0157023536341b251c268da7383dd966a76776a2a7e641a8d806e243b1d8f8c8ee427261c379fb891c6561a77c11cb022b181c3c198e081e1e1d1f4e24378d26a439760dab9b686e8a82574160d741b3c29430f0c0ee416021020a2b9222aa423772104aa1cb14106d4f86205f1211134e15200d02a436a5e9519b680db29457417026875672130000301b1170d2010a67892289226171110ad2311520702a5e518d2221231b1410020da4368e0d549b67968a7dd7423114611651979131012b1113b85156077a1c48c1718509871201218528837d8733878486e41315113b5fb8923a561a7842e45022b223b7d3b56551b393a384e1211158567383e2766a7688d5e5866420157f471e06781714161b10853b11643975f3ab9b6795767dd741d054b6a30526c070406b11d180a24667891d8922618f2f0532311f0a810b1f413f080b09e41f24051862b921d6a42378e2fc561cb1c1896219048471a191b4e1e05240a64368df3549b686d76825741e24003e6874082625271b1c0a18056436a617519b67f64e6bd74277a0039462d0c787b79e41a1b421e9fb6b226921a77035c8c22b25423e36907e064043414e191e7a1ba73735e587a7672eea9a664261b158f169141191a18b11b7a1e42a07861c4741717b0988f201241e8c564c680a1c1f1d1b18421b7aa4395de9ae9b67f5b26bd740b457f7b8e8f884744461b091f330862b795c7b19e6875a641e1c0933380236502a3132304e0b08451f62b98e0f729e694f566a61c0a1f2b497586811d1e1ce40a45083362b6e22a5c2378e104561cb08087c8826132b0a090bb108331f45697802008017179200951710f2a825007533e282b294e0e3f160ca2b79639b19e678e5abe61c0d162d1c79108b141715e40d0c2a3fa2b6e1d65c237722fcaa1cb0e3f59261d422e3d3e3c1b0f2a0c16a2b98df1729e66b4aa95e1c0c0c100a3c14200e0d0fb10c163f2aa978020080171872006b171036d3712788b946f6c6e4e011776045b380dcb54a2e8ae66be5ec0176498c4212187477751b03046d175b36a5ef81a2e6b73e5fdec0217351b316d5c151614b1026d0476667771d86e261712f0ad23100046e5e223f3a060507e40076176d56b801f6802978023c8016b075910405188765b585a1b066a1d009b380e3554a2e7559a41dec051d091010228a1f1c1eb10500596aa67772286e2618f11053231066a0e961c6f51686b694e0759001d9b36a61181a2e94cc2a05ec04008d243a8d4c020103e4041d6a5996b8020a80297801c48016b⟩, [⟨1,0x44405400501445551154040505040401040044⟩,⟨2,0x33312011322223003020320222120221030231⟩,⟨4,0xf0d0f0d070f0a030b0308000d0f0d0f06050e⟩,⟨8,0x1200fe008700f10059005900b3001f0020⟩,⟨16,0xff00007f860000ae36000036950000a9fe⟩,⟨32,0xfffedfef00000000d3bfbfcb⟩,⟨64,0x7d5fe7⟩,⟨128,0xcba8be⟩,⟨64,0x8c524105206ce5d6⟩,⟨32,0xbf68e887000000000baeb8ea⟩,⟨16,0x200000b1b50000ae9d000034b50000ed44⟩,⟨8,0x300cc0058001f00850086001800e10022⟩,⟨4,0x200020a02050e040c070f02000200090a07⟩,⟨2,0x33312011322223003020320222120221030231⟩,⟨1,0x44405400501445551154040505040401040044⟩], [⟨1,0x54555545555555554545455454455445545454⟩,⟨2,0x33333333333333333333333333333333333333⟩,⟨4,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f⟩,⟨8,0xff00f000f0000f00ff000000ff00ff00ff⟩,⟨16,0xff0000ff0f00000fff0000f0ff0000ffff⟩,⟨32,0xffffffff00000000f0ff0fff⟩,⟨64,0xffffff⟩,⟨128,0xf00f00⟩,⟨64,0xf00f00000ffffff⟩,⟨32,0xffffff000000000f0ff0fff⟩,⟨16,0xff00000f0000000fff0000f0000000ffff⟩,⟨8,0xf000f0000f00ff000000ff000000ff⟩,⟨4,0xf0f0f0f000f0f0000⟩,⟨2,0x12010020000000002121211212211221121212⟩,⟨1,0x1000010000000001010100101100110010101⟩],
    (fun | .Z => [⟨1,0x55555555555555555555555555555555555555⟩,⟨2,0x33333333333333333333333333333333333333⟩] | .U => [⟨1,0x55555555555555555555555555555555555555⟩] | .W => [⟨2,0x33333333333333333333333333333333333333⟩])⟩,[⟨1,0x44444444444444444444444444444444444444⟩,⟨2,0x33333333333333333333333333333333333333⟩,⟨4,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f⟩,⟨8,0xff000f00f000f0000f00ff00f000ff00ff⟩,⟨16,0xff0000ffff0000f0ff0000f0ff00000ff0⟩,⟨32,0xffffffff00000000ff0ff0ff⟩,⟨64,0xffffff⟩,⟨128,0xf00f⟩,⟨64,0xf00f0000ffffff⟩,⟨32,0xf0ffff0f000000000f00f0ff⟩,⟨16,0xf0000f00f000000f00000f0ff00000ff0⟩,⟨8,0xf0000f00f000f0000f000000f0000000ff⟩,⟨4,0xf0f0f0f00000000000000000000000f000000⟩,⟨2,0x11212212222222221111111111111121111111⟩,⟨1,0x44444444444444444444444444444414144444⟩],4,24,0⟩]

set_option maxRecDepth 65535 in
theorem good151 : Good list151 := by
  unfold Good
  decide +kernel

end Polygonal456.PlaneTest.Packet
end

section
namespace Polygonal456.PlaneTest.Packet
open Wire

def list79 : List Packet := [
  ⟨⟨⟨79,4,33,0x3f4a05181b150d484b49e4451247385b37d202861bf861f4922433d4706131a1b13454644b147384a125bf7a20c8c1b97f248832493e122e174b26051013111b464a384762b7f61b93a2e7b5a69be1c3c3841004c0f2b3a393b4e4447124a5fb83e1f96a2e7ed8e9a5ec473d41053014483f3c3eb13d0a4f405bf861f4741b97f1b883249454f252b4708204d4e4ce43f403d0a5b3832027a1bf7a1f46e243460a003b084504080b094e3e3d404f62b89e0f7ea2e76d5e8e61c4440430d1d4b094241431b3c4f0a3d5fb8b61387a2e7754683dec4b4e2c293947474c4f4db14e3f15339bf8620c741b9812487d249491537343c1c3e1714161b4d334e3fa2b89df17ea2e896a271e1c4a3f203a411f493d3e3ce44f4e33159b3831fe7a1bf8620c922434833110d220a1a3132304e4c153f4e9fb8b5ed87a2e88eba7c5ec30033c033f3e010102004e341f394824380def729e676dd6a05ec323914440931073b383a4e3548031f1e38b5f1699fe86e5a94634311f2347441d241d1e1c4e360348391fb765e9999e682db26a63433483f001a0e2c4a494b4e37391f031fb74e1378a2e88d467c5ec4f452912093f3f474446e44a4b0d379b37d1fe861bf7a20c6e2434d0d03353246430f0c0e4e4937454ba2b7f5e593a2e84e5a6461c4e4b2c28042c30494a48b14b45370d9bf7a1f48c1b9811b87d2494c37341f4205183536341b480d4b459fb83de196a2e8167265dec34020e042325120003011b3042264c24379607819e6756669bdec36260f134b122f2427251b314c02421fb8ce0d6c9e68768a77e34354203252539394043411b32024c261e374df1969fe7965a6be34374c02331c20354e4d4f1b332642021fb7c61f69a2e8158e65dec383c45022832363e3d3f4e403219051fb7c5e169a2e7ee729a5ec3a1909341f37141b181a4e41053c321fb8cdf36c9e678d768863439322a451b38283033314e423c05191e374e0f969fe86da6946343b05253c4a1e1d0704064e4319323c243795f9819e68ad9a645ec40442d182a160f4645471b382335071fb74ded78a2e776ba83dec42350b28020b373734361b390744231e38b60f699fe795a66be3441232f1a352b422122201b3a4407351fb76617999e67d64e95e3443074022013d0c0506041b3b35234424380e11729e68962a5fdec28014243383a0b030002e4280f162c2438620a8c1ef761c49e1e32a164a3801021f141715e4292c010f1fb8d9f87d2138b2c083207290f0d323427260d0e0ce42a012c161fb7e9e09b2137f2305f2072b2c4a1c25403d2e2d2fe42b160f011e38021e8024f8014c801e32c2b083a314c31292a28e42c1309061e3801e28024f802b4801e32e094d062a09080b080ae42d062b131fb8da087d213751407d2072d13014640231e111210e42e2b06091fb7ea209b213811d0a12072f060820273506040705e42f09132b243861f68c1ef8a23c621e31b1e4c310d112d1c1f1d1b21223a0b5b37de05849fe8b5e2a1e04193a4530362d4d383b394e230b1e225fb7360d939e678e8a886341a2238334d073b202321e4221e0b3a62b75a0c952137924895237180b381b0d4119090a08b1203a221e5bf81a128f225881dc9e1dd1f3125363710293330324e261b250e9fb89e17669e682e4e6a6341d252449040d0a272426e4250e311ba2b8aa0c6b213872486b2371e1b23393a0602191a181b27310e259b3825fb7b9fe8b61ea1e041c0e1e42344a380c0f0db124251b319bf879fa832258a26c981dd23413a0f202e454340421b191a27115fb89de9669e67d5b295e34212743063829342526244e1b11411a5b3826057b9fe74de25e604221a4e34103441181b19e41a41112762b8a9f46b213791b8952372011212d310c46131012b118271a415bf87a068322576194681dd27210a174a194e2320224e1e361d179b37ddfb849fe74e1e5e604251d3a372d44031f1c1ee41d172136a2b759f495213871b86b23726363d4b2e241b3437351b1f21171d9fb735f3939e68757677e34241725071f3c15151614b11c1d36219bf819ee8f22578224621dd0b1839252713161a191bb111462e0c5bf7e9ee71225882249e1dd092e11172f17332c2f2de4130c18465fb729f883213752c07d2070a46043037184f4447454e12180c2e62b765f181a2e76ea28e61c080c1d2436364b0e0d0f1b102e46185b380df97ea468562a8fdbc0f29041c4e4e172b282ae4161c4d089fb81a20652137f1d05f2070d4d1a3a193b3a4f4c4e4e1508291ca2b80e1b6ca2e84da66461c0e1c08482604271e1d1fb11729084d9bf78a067d2258a194981dd0c0804324001230a090b1b144d1c299b37f60781a46855d68fdbc132d474117334c2f2c2ee4093e20145fb819e06521381230a12071120152f070040222123b10b142d3e5bf789fa7d2257626c681dd123e3410364f223c3f3d1b0a2d142062b80de56ca2e7b65a9be1c101405483f301c1615174e08203e2d5b37f5f981a467ae2a705bc17242e0c0c2f32262527b10e2a49109bf7ea1271225781dc621dd15493d1d0622444b484a1b0d10242aa2b7660f81a2e8955e71e1c162a193c0c482a282b29e40f2410499fb72a08832138b1408320714101540202a4a1211134e0c492a249b380e077ea467add6705bc033020390f42253231334e02342800a437f6118d9e676e2aa05ec012836431428212a292be401003034a437a1f6741ef7623c9e1e30234340c1f4d3c3635371b03300028a4386df97e9e67559a9bdec00000242294911020103b100283430a4f80200801b97b2008f1b907430005021a004142401b052f3b046437f5ef8d9e6895d65fdec053b0f2438212e393a384e0704432f64386e077e9e68ae66645ec062f35014843102d2e2ce40643043b6437a20a741ef8a1c4621e3040422100e030e060507b1043b2f4364f80200801b985200711b9⟩, [⟨1,0x54510415500104154154⟩,⟨2,0x33330131002301102233⟩,⟨4,0xf06030502030c0f0708⟩,⟨8,0xff0089007500db00bf⟩,⟨16,0xbff70000887e⟩,⟨32,0x3ef3⟩,⟨64,0xe79c⟩,⟨32,0xc5778d79⟩,⟨16,0xdfbf00004b55⟩,⟨8,0x2100b80014008200bc⟩,⟨4,0x406040b070c02030a07⟩,⟨2,0x33230230110022021133⟩,⟨1,0x1045140115545415501⟩], [⟨1,0x55454555555454545445⟩,⟨2,0x33333333333333333333⟩,⟨4,0xf0f00000f0f0f0f0f0f⟩,⟨8,0xff00ff00ff00ff00ff⟩,⟨16,0xffff0000ffff⟩,⟨32,0xffff⟩,⟨64,0xf0f0⟩,⟨32,0xffff⟩,⟨16,0xffff0000ffff⟩,⟨8,0xf000f000ff00ff00ff⟩,⟨4,0xf0f0000000000000000⟩,⟨2,0x11202000001212121221⟩,⟨1,0x101000000101010110⟩],
    (fun | .Z => [⟨1,0x55555555555555555555⟩,⟨2,0x33333333333333333333⟩] | .U => [⟨1,0x55555555555555555555⟩] | .W => [⟨2,0x33333333333333333333⟩])⟩,[⟨1,0x44444444444444444444⟩,⟨2,0x33333333333333333333⟩,⟨4,0xf0f00000f0f0f0f0f0f⟩,⟨8,0xff000000ff000000ff⟩,⟨16,0xffff000000ff⟩,⟨32,0xffff⟩,⟨64,0xf00f⟩,⟨32,0xff00ffff⟩,⟨16,0xffff00000000⟩,⟨8,0xff00ff000000ff⟩,⟨4,0xf0f000000000000⟩,⟨2,0x11121222221111111111⟩,⟨1,0x44444444444444444444⟩],4,22,0⟩,
  ⟨⟨⟨83,1,9,0x4d2f183a4b06422d2e2c4b52503151229765ed8da3e7a6967f6384f31280204293c3330321e53512f5022986e196ca3e7fd8e6ee384c5020351c022f5251531e502f513124177e0990a2677e3698e384e51022113454d5350524b5131502f241886096fa26886366763852364150293c1b3437354b4d3b4c4e22986de76ca3e8067291638504c4140191c124e4d4f1e4c4e363b241885f76fa2677dca98e38533b02392b5025393a381e4f364e4c229766138da3e85d6a80e38514e20013b41354c4f4d4b4e4c3b3624177df790a26885ca67638462628505213002427251e4a091d132298ce01849f68beae6edf0441d034f0807401f1c1e4b4b1326092298261d999f67a606a35f047090f1f0047020b080a4b4826131d1e1886197ba3e78546735f0451324253d30291112101e491d09261e17dde190a3e7be9668df04912332b392d491013111e450b212a1e1885e77ba3e87eba8cdf04b211e09013f342320224b442a120b2298cdff849f674552915f0480b4029393650090a084b47122a211e17de1f90a3e8456a975f04a2a0e22023b2a282b291e46210b12229825e3999f685dfa5cdf03f3d140218253b3f3c3e4b3d163f0a5b17ddf7849ae805ca7f6503d3f174b3753093d3e3c4b3f0a3d165b1826097b9ae806367f6503e1651234d004c141715e13e3d0a3f61d84a1e892477b14c8f2113c0a4600384a14080b09e13c3f163d61d892189222378170981ed43423c512f01464043411e424319119b17de09849ae7fe3680e504119134f27162d1b181ae141114243a1d849e289247852b47121142433e4a4f31214142401e434211199b1825f77b9ae7fdca80e504011390b23524f131012e140194342a1d891e89222388290681ed2f4d52264743444f4c4e4b36172b0da2989e1372a3e7a56a7f6382d2b211116370f292a28b4350d4d17a297a21a681d58323c651cf2e1749283b03151516144b374d0d2b9e18561d99a26825be9d5d82c0d3b030d1a1e0f0c0eb4342b174d9e1759ec65211841e8981c3331a371328203a181b191e39224f065e18cdf58aa2689eae86dd8314f4737290c454d4e4c1e3b061a22629795e793a3e7fe726ee38322204440f4c10202321b43a1a064f6297420a741d57729c891cf30064639404603040705b4384f221a5e1729fc6b211881888c1c33715035215141c1714164b2e52250e9e18ce0b8aa2676552795d83525114e0a0f11272426b42d0e1552a29741f6741d589164771cf36522d050f0b3d5053514b2f150e25a297961993a3e8058e91638340e3c39271d480c0f0db42c2552159e172a046b21178278741c33b5325232351075152501e311f1b0562989ded72a3e85e9680e38391b1a183e0427191a181e3305531f5e1855e399a267de4262dd83a1f0a36173e471d1e1cb43253051b6297a1e6681d57d1c49b1cf38053f01022a0a070406b4301b1f535e175a14652117c218681c31f3a383f1e210b383b39b422234420a298621a981d57d23c9b1cf1d442b2027442c4645474b21203a23a297dde3669f67a5faa35f01e230f10114852212220b4233a2044a41879f471211761b89e2231c2023024e051d2221234b2044233aa417f615819ae7e67e855c0231e03183a2e0e1c1f1db41e324b1ca4178a0c8f211762489e223214b2d453a0e1a494a484b1d1c1e32a29736017b9f6746ae915f022323c15144d43303331b41f1e1c4ba298c1f68c1d577164891cf201c2d3d3209131e1d1f4b1c4b321ea4180deb7e9ae7e582855c02729032a4c17172b282ab429463528641789f48f2118a1b8622232535232b242222373436b42b2829466298c20a8c1d58929c771cf26460f191a3d2b4447451e2a292835629735ff7b9f68bd526edf024282b060d12372a292b1e2835462964180e157e9ae81e7e7adc02b2d384e2d0d052f2c2eb4254a2724629861e6981d5831c4651cf29273f28293804252624b427242d4a64187a0c712118a248622232a4a0a03372830484b491e262d24276297de1d669f685e065cdf028241a284e334e2625271e24274a2d6417f5eb819ae81d827adc0172e2530304f082c2f2d4b153e37185e17ade366a26826429d5d815373c231126383536344b17182e3e5e1735f575a26766ae795d8163e2d490018013c3f3de1162e183761d7b9e2772477b2b48f211141811273615191a191be114373e2e5bd801ec8025380278801bd1b3903490c23233b383a1e1a3341149e17ae1d66a267ddbe62dd81941464047103e434042e119143933a1d7ba1e772478514c712111a3304001e39183132301e1b3914419e17360b75a2689d5286dd818144723154033161517e1184133399bd802148025380188801bd0b48370c21244b4a494b4b093c47075e1825e16fa3e84696975f009473b4b024e204546444b0b07483c5e177de784a3e786ba735f00a3c494b0b320d3e3d3fe10a48074761d771e86e22378290981ed080721161b3516050604e108473c485bd789f6712477f23c831b104005246143a32020103e10438300821d8da069b1e77d1dc891b10630393c012726323133b4050800381e18da0495211882788c1c305383e3035111f3a393bb4060008301e18a9ec9b2117c1e8681c307081318430a360a090be1073038001bd87a0a8f2477f1c4831b113453c13442b314744461e1249400c9e18261f6fa3e7bd6a68df0114046371c2c0c424143e1110c4549a1d772186e22388170681ed1249511b4542244b484a1e13450c409e177e1984a3e87d468cdf0100c1712511b060e0d0fe1104049459bd78a0a71247811c47d1b10c101446092f4a121113e10c2c34031bd879f68f2478123c7d1b10e340e41210853363537b40d03102c1e18d9fc9521178188741c30d2c4022321f282e2d2fb40e1003341e18aa149b21184218981c30f031e4e461e2e010200e10f342c1021d8d9fa9b1e783224771b1000433212f3439060507e10002010f21d729fa651e77d224891b1020124223a4951030002b4010f04021b184a00771b1802008025301020f1a4e193f000301b402040f011b17ba00891b18020080253030f03510a4b410d0e0ce10301020421d72a06651e7831dc771b1⟩, [⟨1,0x501551050445011001551⟩,⟨2,0x331232031320203220113⟩,⟨4,0xc0d0b08030d070d0702⟩,⟨8,0xfe00f100b9003c00af⟩,⟨16,0xf000077970000855d⟩,⟨32,0x5aabf⟩,⟨64,0xbffe3⟩,⟨32,0xeae83aab⟩,⟨16,0xe0000127200005509⟩,⟨8,0x960089006300cc0077⟩,⟨4,0x4000200010705010c08⟩,⟨2,0x321032031300003220112⟩,⟨1,0x401551050445011001551⟩], [⟨1,0x555554454544555455455⟩,⟨2,0x333333333333333333333⟩,⟨4,0xf0f000f0000000f0f0f⟩,⟨8,0xff000f00ff000f00ff⟩,⟨16,0xf0000ffff00000fff⟩,⟨32,0xfffff⟩,⟨64,0xf000⟩,⟨32,0xf00fffff⟩,⟨16,0xf0000ff0f00000f0f⟩,⟨8,0xff000000f0000000f0⟩,⟨4,0xf0f000f0000000f0f0f⟩,⟨2,0x303012212122111210200⟩,⟨1,0x50501101011000100100⟩],
    (fun | .Z => [⟨1,0x555555555555555555555⟩,⟨2,0x333333333333333333333⟩] | .U => [⟨1,0x555555555555555555555⟩] | .W => [⟨2,0x333333333333333333333⟩])⟩,[⟨1,0x444444444444444444444⟩,⟨2,0x333333333333333333333⟩,⟨4,0xf000f0f000f0f000000⟩,⟨8,0xff00f000ff00ff00f0⟩,⟨16,0xf0000ffff0000fff0⟩,⟨32,0xfffff⟩,⟨64,0xf00⟩,⟨32,0xffff⟩,⟨16,0xff0f0000f0f0⟩,⟨8,0xf00f000ff000f0000⟩,⟨4,0xf000f0000000f000000⟩,⟨2,0x122111111111111112122⟩,⟨1,0x111144444444444444444⟩],4,54,0⟩]

set_option maxRecDepth 65535 in
theorem good79 : Good list79 := by
  unfold Good
  decide +kernel

end Polygonal456.PlaneTest.Packet
end

