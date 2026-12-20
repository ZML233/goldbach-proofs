import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Integrals

/-!
Directed polynomial enclosures of the Suzuki sieve functions on [2,8].
The argument uses the delay identities in S1 Integrals. All coefficients,
rounding bounds and one-sided differential inequalities are checked here.
-/

section

/- The integer part of a direction-sensitive delay-equation certificate.
   The coefficients appear in ascending order in the variable k+1-s. -/
namespace L2cCurve

def scale : Int := 1000000000000000

def add : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b) :: add p q

def times (c : Int) (p : List Int) := p.map (fun x => c*x)

def slope : List Int → List Int
  | [] => []
  | _::p => add p (0 :: slope p)

def residual (k : Nat) (p q : List Int) :=
  let r := slope p
  add (add (0::r) (times (-(k:Int)) r)) (times (-1) q)

def mag : List Int → Int
  | [] => 0
  | a::p => a.natAbs + mag p

def positive (p : List Int) : Bool := decide (mag p.tail ≤ p.headD 0)

def check (dir : Int) (k : Nat) (p anchor other : List Int) : Bool :=
  decide (p.sum = anchor.headD 0) && positive (times dir (residual k p other))

end L2cCurve

end

section

namespace L2cCurve
def pU1 : List Int := [1000000000000000]
def mU1 : List Int := []
def pU2 : List Int := [1000000000000000]
def mU2 : List Int := [693147219576213, -500000029802406, -125000007450601, -41666669150200, -15625000931325, -6250000372530, -2604166821887, -1116071495094, -488281279104, -217013901824, -97656255821, -44389207191, -20345053296, -9390024598, -4359654278, -2034505330, -953674373, -448787940, -211927638, -100386776, -47683719, -22706533, -10837209, -5183013, -2483527]
theorem mU2_ok : check (1) 2 mU2 mU1 pU1 = true := by decide +kernel
def pU3 : List Int := [1147220688363608, -231049075951695, 44825158975119, 23850036155649, 9434731468096, 3557595120247, 1335443109654, 505563118086, 193958888404, 75553792087, 29899934354, 12019866647, 4905770564, 2031135899, 852256935, 362027808, 155519218, 67489840, 29557689, 13052036, 5806258, 2600141, 1171356, 530537, 241463]
theorem pU3_ok : check (1) 3 pU3 pU2 mU2 = true := by decide +kernel
def mU3 : List Int := [1098612327685870, -333333333334616, -55555555555769, -12345679012393, -3086419753098, -823045267493, -228623685415, -65321052976, -19051973785, -5645029270, -1693508781, -513184479, -156806369, -48248114, -14933940, -4646115, -1451911, -455501, -143398, -45284, -14340, -4552, -1448, -462, -148]
theorem mU3_ok : check (1) 3 mU3 mU2 pU2 = true := by decide +kernel
def pU4 : List Int := [1406091656124183, -274653081921722, 7335031426612, 5852134867416, 1868880225915, 528097032838, 144313767987, 39089510476, 10592113322, 2883024454, 789806234, 217990253, 60647443, 17011071, 4810572, 1371366, 394009, 114060, 33257, 9763, 2885, 858, 256, 77, 23]
theorem pU4_ok : check (1) 4 pU4 pU3 mU3 = true := by decide +kernel
def mU4 : List Int := [1401180748312722, -286805172226103, -6969512034301, -4897015253643, -2408817619786, -953500097362, -346878983627, -122025607551, -42491949092, -14830402254, -5225685309, -1867199715, -678313823, -250875701, -94509286, -36256449, -14154290, -5617468, -2263705, -925058, -382852, -160277, -67795, -28944, -12461]
theorem mU4_ok : check (1) 4 mU4 mU3 pU3 = true := by decide +kernel
def pU5 : List Int := [1684556448197970, -280236149667321, 656902255878, 552221103070, 327683928143, 148782133294, 56580358794, 19610318183, 6482445871, 2096700357, 674014109, 217560480, 71006083, 23544413, 7956472, 2745332, 967955, 348724, 128286, 48135, 18396, 7150, 2822, 1129, 458]
theorem pU5_ok : check (1) 5 pU5 pU4 mU4 = true := by decide +kernel
def mU5 : List Int := [1684201736331028, -281218331224925, -656524930320, -576538752483, -379087556243, -135409218035, -40171437434, -11009782645, -2903949725, -751638025, -192955334, -49442901, -12697703, -3277229, -851644, -223115, -58976, -15737, -4240, -1153, -317, -88, -25, -7, -2]
theorem mU5_ok : check (1) 5 mU5 mU4 pU4 = true := by decide +kernel
def pU6 : List Int := [1965118046393576, -280700289388593, 43170153028, 41270290910, 29181234384, 16527083126, 6056795380, 1821719279, 495037867, 127115790, 31594669, 7710637, 1864721, 449671, 108607, 26357, 6442, 1589, 396, 100, 25, 6, 2, 1]
theorem pU6_ok : check (1) 6 pU6 pU5 mU5 = true := by decide +kernel
def mU6 : List Int := [1965098406771409, -280759408033196, -43604863823, -41339554640, -28176656958, -14679685199, -6171682202, -2228820286, -733584587, -228724492, -69253680, -20705317, -6184986, -1861871, -568437, -176829, -56227, -18310, -6111, -2090, -732, -262, -96, -36, -14]
theorem mU6_ok : check (1) 6 mU6 mU5 pU5 = true := by decide +kernel
def pU7 : List Int := [2245838417739793, -280728343824567, 2218872045, 2287743234, 1721528012, 1001793400, 468777433, 183354016, 62719614, 19608595, 5788598, 1651164, 462716, 128984, 36109, 10228, 2949, 869, 263, 82, 26, 9, 3, 1]
theorem pU7_ok : check (1) 7 pU7 pU6 mU6 = true := by decide +kernel
def mU7 : List Int := [2245837551494008, -280731149484855, -2204292590, -2265654200, -1716687625, -1029942425, -516114173, -186805723, -55881417, -14953797, -3738571, -895849, -209107, -48066, -10965, -2496, -570, -131, -30, -7, -2]
theorem mU7_ok : check (1) 7 mU7 mU6 pU6 = true := by decide +kernel
def pL1 : List Int := [1000000000000000]
def mL1 : List Int := []
def pL2 : List Int := [1000000000000000]
def mL2 : List Int := [693147136946400, -499999970197593, -124999992549398, -41666664183133, -15624999068675, -6249999627470, -2604166511446, -1116071362048, -488281220896, -217013875954, -97656244179, -44389201900, -20345050871, -9390023479, -4359653758, -2034505087, -953674260, -448787887, -211927613, -100386764, -47683713, -22706530, -10837207, -5183012, -2483527]
theorem mL2_ok : check (-1) 2 mL2 mL1 pL1 = true := by decide +kernel
def pL3 : List Int := [1147220664099893, -231049042889169, 44825154551404, 23850033516912, 9434730394489, 3557594709775, 1335442954241, 505563058900, 193958865598, 75553783173, 29899930817, 12019865223, 4905769982, 2031135658, 852256834, 362027765, 155519199, 67489832, 29557686, 13052034, 5806257, 2600141, 1171356, 530537, 241463]
theorem pL3_ok : check (-1) 3 pL3 pL2 mL2 = true := by decide +kernel
def mL3 : List Int := [1098612245052934, -333333333332051, -55555555555342, -12345679012298, -3086419753074, -823045267486, -228623685413, -65321052975, -19051973784, -5645029269, -1693508781, -513184479, -156806369, -48248114, -14933940, -4646115, -1451911, -455501, -143398, -45284, -14340, -4552, -1448, -462, -148]
theorem mL3_ok : check (-1) 3 mL3 mL2 pL2 = true := by decide +kernel
def pL4 : List Int := [1406091608088294, -274653061262968, 7335034008635, 5852135297718, 1868880306591, 528097048972, 144313771348, 39089511196, 10592113480, 2883024490, 789806242, 217990255, 60647443, 17011071, 4810572, 1371366, 394009, 114060, 33257, 9763, 2885, 858, 256, 77, 23]
theorem pL4_ok : check (-1) 4 pL4 pL3 mL3 = true := by decide +kernel
def mL4 : List Int := [1401180662609429, -286805165889774, -6969515375076, -4897015441796, -2408817490144, -953500017753, -346878949939, -122025594781, -42491944449, -14830400589, -5225684712, -1867199499, -678313744, -250875671, -94509275, -36256445, -14154288, -5617468, -2263705, -925058, -382852, -160277, -67795, -28944, -12461]
theorem mL4_ok : check (-1) 4 mL4 mL3 pL3 = true := by decide +kernel
def pL5 : List Int := [1684556381497921, -280236132517107, 656903337267, 552221469974, 327683992586, 148782138420, 56580356995, 19610316912, 6482445329, 2096700157, 674014040, 217560457, 71006075, 23544410, 7956471, 2745332, 967955, 348724, 128286, 48135, 18396, 7150, 2822, 1129, 458]
theorem pL5_ok : check (-1) 5 pL5 pL4 mL4 = true := by decide +kernel
def mL5 : List Int := [1684201642532464, -281218321617573, -656526035460, -576539071970, -379087625681, -135409232373, -40171440361, -11009783243, -2903949847, -751638050, -192955339, -49442902, -12697703, -3277229, -851644, -223115, -58976, -15737, -4240, -1153, -317, -88, -25, -7, -2]
theorem mL5_ok : check (-1) 5 mL5 mL4 pL4 = true := by decide +kernel
def pL6 : List Int := [1965117963405356, -280700273755320, 43170655188, 41270408102, 29181262345, 16527089169, 6056796617, 1821719525, 495037915, 127115799, 31594671, 7710637, 1864721, 449671, 108607, 26357, 6442, 1589, 396, 100, 25, 6, 2, 1]
theorem pL6_ok : check (-1) 6 pL6 pL5 mL5 = true := by decide +kernel
def mL6 : List Int := [1965098302511434, -280759396916125, -43605366585, -41339670580, -28176686738, -14679691318, -6171683195, -2228820385, -733584575, -228724480, -69253675, -20705315, -6184985, -1861870, -568437, -176829, -56227, -18310, -6111, -2090, -732, -262, -96, -36, -14]
theorem mL6_ok : check (-1) 6 mL6 mL5 pL5 = true := by decide +kernel
def pL7 : List Int := [2245838319525839, -280728328930127, 2219141857, 2287792871, 1721537471, 1001795332, 468777809, 183354083, 62719624, 19608596, 5788598, 1651164, 462716, 128984, 36109, 10228, 2949, 869, 263, 82, 26, 9, 3, 1]
theorem pL7_ok : check (-1) 7 pL7 pL6 mL6 = true := by decide +kernel
def mL7 : List Int := [2245837435709742, -280731137629278, -2204562426, -2265703811, -1716697126, -1029944310, -516114541, -186805793, -55881430, -14953799, -3738571, -895849, -209107, -48066, -10965, -2496, -570, -131, -30, -7, -2]
theorem mL7_ok : check (-1) 7 mL7 mL6 pL6 = true := by decide +kernel
end L2cCurve

end

section

namespace L2cCurve

def upp : Nat → List Int
  | 3 => pU3
  | 4 => pU4
  | 5 => pU5
  | 6 => pU6
  | 7 => pU7
  | _ => pU2

def low : Nat → List Int
  | 2 => mL2
  | 3 => mL3
  | 4 => mL4
  | 5 => mL5
  | 6 => mL6
  | 7 => mL7
  | _ => mL1

def horner (a b : Int) : List Int → Int × Int
  | [] => (0,1)
  | c::p =>
    let v := horner a b p
    (c * (b*v.2) + a*v.1,b*v.2)

def seg (n : Nat) := min 7 (n / 7000)

def arg (n : Nat) : Int := (seg n + 1 : Nat) * (7000:Int) - n

def cell (n : Nat) (p : List Int) : Int × Int :=
  let v := horner (arg n) 7000 p
  (v.1,25*n*v.2)

def roundUp (v : Int × Int) := (-((-v.1)/v.2)).toNat
def roundDown (v : Int × Int) := (v.1 / v.2).toNat

def rate (n : Nat) (upper : Bool) : Nat :=
  if upper then
    if n < 21000 then roundUp (40000000000000,n)
    else roundUp (cell n (upp (seg n)))
  else
    if n < 14000 then 0
    else roundDown (cell n (low (seg n)))

end L2cCurve

end

section

namespace L2cCurve

theorem up_bound {v : Int × Int} (h : 0 < v.2) : v.1 ≤ (roundUp v:Int) * v.2 := by
  have hd := Int.ediv_mul_le (-v.1) (show v.2 ≠ 0 by omega)
  have ht : -(-v.1 / v.2) ≤ (roundUp v:Int) := by
    rw [roundUp]
    omega
  have hq := Int.mul_le_mul_of_nonneg_right ht (show 0 ≤ v.2 by omega)
  rw [Int.neg_mul] at hq
  omega

theorem down_bound {v : Int × Int} (h : 0 < v.2) (hp : roundDown v ≠ 0) :
    (roundDown v:Int) * v.2 ≤ v.1 := by
  rw [roundDown] at hp ⊢
  rw [Int.toNat_of_nonneg (by omega)]
  exact Int.ediv_mul_le _ (by omega)

theorem seg_bound {n : Nat} (h : n ≤ 56000) :
    seg n ≤ 7 ∧ seg n * 7000 ≤ n ∧ n ≤ (seg n + 1) * 7000 := by
  rw [seg]
  omega

theorem seg_lower {k n : Nat} (hk : k ≤ 7) (h : k * 7000 ≤ n) : k ≤ seg n := by
  rw [seg]
  omega

theorem root_49875 : rate 49875 false = 1604164507 := by decide +kernel
theorem root_49880 : rate 49880 false = 1604164519 := by decide +kernel

end L2cCurve

end

section

/- The integer residual certifies both directions.  For direction -1
   the order reverses in every interval, including the anchor. -/
noncomputable section
namespace L2cCurve
open MeasureTheory

def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a::p, x => (a:ℝ) + x * ev p x

theorem ev_add (p q : List ℤ) (x : ℝ) : ev (add p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [add,ev]
  | cons a p ih =>
    cases q with
    | nil => simp [add,ev]
    | cons b q =>
      simp only [add,ev,Int.cast_add,ih]
      ring

theorem ev_times (a : ℤ) (p : List ℤ) (x : ℝ) : ev (times a p) x = a * ev p x := by
  induction p with
  | nil => simp [times,ev]
  | cons b p ih =>
    change (↑(a*b):ℝ) + x * ev (times a p) x = a * ((b:ℝ) + x * ev p x)
    rw [Int.cast_mul,ih]
    ring

theorem ev_one (p : List ℤ) : ev p 1 = (p.sum:ℝ) := by
  induction p with
  | nil => simp [ev]
  | cons a p ih => simp [ev,ih]

theorem ev_zero (p : List ℤ) : ev p 0 = (p.headD 0:ℝ) := by
  cases p <;> simp [ev]

theorem ev_abs (p : List ℤ) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    |ev p x| ≤ (mag p:ℝ) := by
  induction p with
  | nil => simp [ev,mag]
  | cons a p ih =>
    rw [ev,mag,Int.cast_add,Int.natCast_natAbs,Int.cast_abs]
    refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_of_nonneg hx]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans ih

theorem ev_pos {p : List ℤ} (hc : positive p = true)
    {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : 0 ≤ ev p x := by
  cases p with
  | nil => exact le_rfl
  | cons a p =>
    have h : (mag p:ℝ) ≤ a := Int.cast_le.mpr (of_decide_eq_true hc)
    have hb := (ev_abs p hx hu).trans h
    have ht : |x * ev p x| ≤ a := by
      rw [abs_mul,abs_of_nonneg hx]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hb
    rw [ev]
    linarith only [(abs_le.mp ht).1]

theorem ev_residual {p q : List ℤ} {dir : ℤ} {k : ℕ}
    (hc : positive (times dir (residual k p q)) = true)
    {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    (dir:ℝ) * ev q x ≤ ((k:ℝ)-x) * ((dir:ℝ) * -ev (slope p) x) := by
  have h := ev_pos hc hx hu
  simp only [residual,ev_times,ev_add,ev,Int.cast_zero,Int.cast_neg,Int.cast_natCast,
    Int.cast_one] at h
  linarith only [h]

theorem ev_slope (p : List ℤ) (x : ℝ) : HasDerivAt (ev p) (ev (slope p) x) x := by
  induction p with
  | nil => simpa only [ev,slope] using (hasDerivAt_const x (0:ℝ))
  | cons a p ih =>
    have h := ((hasDerivAt_id' x).mul ih).const_add (a:ℝ)
    rw [slope,ev_add,ev,Int.cast_zero,zero_add]
    simpa only [one_mul,Pi.mul_apply,ev] using h

theorem ev_continuous (p : List ℤ) : Continuous (ev p) :=
  continuous_iff_continuousAt.mpr fun x => (ev_slope p x).continuousAt

theorem ev_deriv (p : List ℤ) (k t : ℝ) :
    HasDerivAt (fun x => ev p (k+1-x)) (-ev (slope p) (k+1-t)) t := by
  have h := (ev_slope p (k+1-t)).comp t ((hasDerivAt_id' t).const_sub (k+1))
  simpa only [Function.comp_def,mul_neg_one] using h

def Covers (dir : ℤ) (k : ℕ) (p : List ℤ) (g : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, k ≤ s → s ≤ k+1 → (dir:ℝ) * g s ≤ (dir:ℝ) * ev p (k+1-s)

def Rule (k : ℕ) (g other : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, k ≤ s → s ≤ k+1 →
    IntervalIntegrable (fun t => other (t-1) / (t-1)) volume k s ∧
    g s - g k = ∫ t in (k:ℝ)..s, other (t-1) / (t-1)

variable {dir : ℤ} {k : ℕ} {p q old : List ℤ} {g other : ℝ → ℝ}

theorem covers_endpoint (h : Covers dir k p g) :
    (dir:ℝ) * g ((k:ℝ)+1) ≤ dir * ev p 0 := by
  simpa only [sub_self] using h _ (le_add_of_nonneg_right zero_le_one) le_rfl

theorem lift_curve (hr : Rule (k+1) g other) (hk : 1 ≤ k)
    (hstart : (dir:ℝ) * g ((k:ℝ)+1) ≤ dir * ev old 0)
    (hp : Covers dir k q other) (hc : check dir (k+1) p old q = true) :
    Covers dir (k+1) p g := by
  rw [check,Bool.and_eq_true] at hc
  obtain ⟨hsum,hpos⟩ := hc
  have ha : p.sum = old.headD 0 := of_decide_eq_true hsum
  intro s hs ht
  obtain ⟨hi,hg⟩ := hr s hs ht
  let r : ℝ := ((k+1:ℕ):ℝ)
  have he : r = (k:ℝ)+1 := by simp [r]
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hpoly : IntervalIntegrable (fun t => -ev (slope p) (r+1-t)) volume r s :=
    ((ev_continuous (slope p)).comp (continuous_const.sub continuous_id')).neg.intervalIntegrable _ _
  have hbound :
      (∫ t in r..s, (dir:ℝ) * (other (t-1) / (t-1))) ≤
      (∫ t in r..s, (dir:ℝ) * -ev (slope p) (r+1-t)) := by
    apply intervalIntegral.integral_mono_on hs (hi.const_mul (dir:ℝ)) (hpoly.const_mul (dir:ℝ))
    intro t hmem
    have htl : r ≤ t := hmem.1
    have htu : t ≤ r+1 := hmem.2.trans ht
    have htp : 0 < t-1 := by linarith
    have h₁ := hp (t-1) (by linarith) (by linarith)
    have h₂ := ev_residual hpos (x:=r+1-t) (by linarith) (by linarith)
    rw [show (k:ℝ)+1-(t-1) = r+1-t by linarith] at h₁
    rw [show ((k+1:ℕ):ℝ) - (r+1-t) = t-1 by dsimp [r]; ring] at h₂
    rw [← mul_div_assoc,div_le_iff₀ htp,mul_comm _ (t-1)]
    exact h₁.trans h₂
  have hfinal := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => ev_deriv p r t) hpoly
  change g s - g r = _ at hg
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hfinal,← hg,
    show r+1-r = 1 by ring,ev_one,ha,← ev_zero] at hbound
  rw [← he] at hstart
  change (dir:ℝ) * g s ≤ dir * ev p (r+1-s)
  linarith only [hstart,hbound]

end L2cCurve
end

end

section

/- The imported delay identities determine the two normalized functions.
   The normalization cancels the Euler constant in the final price. -/
noncomputable section
namespace L2cCurve
open MeasureTheory WangSieve.Certificate

def hi (A : ℝ) (tp : ℝ → ℝ) (s : ℝ) :=
  if s ≤ 3 then (scale:ℝ) else scale / A * (s * (1 + tp s))

def lo (A : ℝ) (tm : ℝ → ℝ) (s : ℝ) :=
  scale / A * (s * (1 - tm s))

structure DelayBounds (P m : ℝ → ℝ) : Prop where
  first : ∀ t : ℝ, t ≤ 3 → P t = (scale:ℝ)
  second : m 2 = 0
  up : ∀ k : ℕ, 3 ≤ k → Rule k P m
  down : ∀ k : ℕ, 2 ≤ k → Rule k m P

variable {A : ℝ} {tp tm : ℝ → ℝ} {k : ℕ}

theorem hi_eq (h : DelayData A tm tp) (hA : 0 < A) {s : ℝ} (hs : 3 ≤ s) :
    hi A tp s = scale / A * (s * (1 + tp s)) := by
  rw [hi]
  split
  · rename_i hle
    have he := le_antisymm hle hs
    subst s
    rw [show (3:ℝ)*(1+tp 3)=A by linarith only [h.plus_three],div_mul_cancel₀ _ hA.ne']
  · rfl

theorem lo_eq (h : DelayData A tm tp) (hA : 0 < A) {s : ℝ} (hs : 2 ≤ s) (ht : s ≤ 4) :
    lo A tm s = (scale:ℝ) * Real.log (s-1) := by
  rw [lo,h.minus_first s hs ht,← mul_assoc,div_mul_cancel₀ _ hA.ne']

private theorem interval_transfer {a b u : ℝ} {f g : ℝ → ℝ}
    (h : IntervalIntegrable f volume a b)
    (hfg : Set.EqOn f g (Set.uIcc a b)) (hu : u = ∫ t in a..b, f t) :
    IntervalIntegrable g volume a b ∧ u = ∫ t in a..b, g t := by
  refine ⟨?_, hu.trans (intervalIntegral.integral_congr hfg)⟩
  exact IntervalIntegrable.congr (hfg.mono Set.uIoc_subset_uIcc) h

theorem rule_up (h : DelayData A tm tp) (hA : 0 < A) (hk : 3 ≤ k) :
    Rule k (hi A tp) (lo A tm) := by
  intro s hs _
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hint : IntervalIntegrable (fun t => tm (t-1)) volume k s := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hs]
    intro x hx y _ hxy
    exact h.minus_antitone (by linarith only [hk',hx.1]) (by linarith only [hxy])
  have ht := (intervalIntegrable_const (c:=(1:ℝ)) |>.sub hint).const_mul ((scale:ℝ)/A)
  apply interval_transfer ht
  · rw [Set.uIcc_of_le hs]
    intro t hmem
    have hp : t-1 ≠ 0 := by linarith only [hk',hmem.1]
    dsimp [lo]
    rw [eq_div_iff hp]
    ring
  · rw [hi_eq h hA (hk'.trans hs),hi_eq h hA hk',
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub intervalIntegrable_const hint,
        intervalIntegral.integral_const,smul_eq_mul]
    have hd := h.plus_diff hk' hs
    linear_combination ((scale:ℝ)/A) * hd

theorem rule_down_small (h : DelayData A tm tp) (hA : 0 < A) (hk : 2 ≤ k) (hu : k ≤ 3) :
    Rule k (lo A tm) (hi A tp) := by
  intro s hs ht
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hu' : (k:ℝ) ≤ 3 := by exact_mod_cast hu
  have hp : ∀ t ∈ Set.uIcc (k:ℝ) s, t-1 ≠ 0 := by
    rw [Set.uIcc_of_le hs]
    exact fun t hm => by linarith only [hk',hm.1]
  have hint : IntervalIntegrable (fun t => (scale:ℝ) / (t-1)) volume k s := by
    exact (continuousOn_const.div (continuousOn_id.sub continuousOn_const) hp).intervalIntegrable
  apply interval_transfer hint
  · rw [Set.uIcc_of_le hs]
    intro t hm
    dsimp [hi]
    rw [ite_eq_left (by linarith only [hm.2,ht,hu'] : t-1 ≤ 3)]
  · rw [lo_eq h hA (hk'.trans hs) (by linarith),lo_eq h hA hk' (by linarith)]
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun t => (scale:ℝ)*Real.log (t-1)) _ hint
    intro t hm
    have hlog := ((hasDerivAt_id' t).sub_const 1).log (hp t hm)
    simpa only [one_div,div_eq_mul_inv,one_mul] using hlog.const_mul (scale:ℝ)

theorem rule_down_large (h : DelayData A tm tp) (hA : 0 < A) (hk : 4 ≤ k) :
    Rule k (lo A tm) (hi A tp) := by
  intro s hs _
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hint : IntervalIntegrable (fun t => tp (t-1)) volume k s := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hs]
    intro x hx y _ hxy
    exact h.plus_antitone (by linarith only [hk',hx.1]) (by linarith only [hxy])
  have ht := (intervalIntegrable_const (c:=(1:ℝ)) |>.add hint).const_mul ((scale:ℝ)/A)
  apply interval_transfer ht
  · rw [Set.uIcc_of_le hs]
    intro t hmem
    have hp : t-1 ≠ 0 := by linarith only [hk',hmem.1]
    dsimp
    rw [hi_eq h hA (by linarith only [hk',hmem.1]),eq_div_iff hp]
    ring
  · rw [lo,lo,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const hint,
        intervalIntegral.integral_const,smul_eq_mul]
    have hd := h.minus_diff (show (2:ℝ) ≤ k by linarith) hs
    linear_combination - ((scale:ℝ)/A) * hd

theorem system (h : DelayData A tm tp) (hA : 0 < A) : DelayBounds (hi A tp) (lo A tm) := by
  refine ⟨fun _ ht => ite_eq_left ht,?_,fun _ hk => rule_up h hA hk,?_⟩
  · rw [lo_eq h hA le_rfl (by norm_num)]
    norm_num
  · intro j hk
    by_cases hj : j ≤ 3
    · exact rule_down_small h hA hk hj
    · exact rule_down_large h hA (by omega)

end L2cCurve
end

end

section

noncomputable section
namespace L2cCurve
variable {P m : ℝ → ℝ} (h : DelayBounds P m)
include h
theorem pU1_cov : Covers (1) 1 pU1 P := by
  intro t hl hu
  rw [h.first _ (by norm_num at hu; linarith)]
  simp [pU1,ev,scale]
theorem pU2_cov : Covers (1) 2 pU2 P := by
  intro t hl hu
  rw [h.first _ (by norm_num at hu; linarith)]
  simp [pU2,ev,scale]
theorem mU2_cov : Covers (1) 2 mU2 m := 
  lift_curve (h.down 2 (by decide)) (k:=1) (by decide)
    (by norm_num [mU1,ev,h.second])
    (pU1_cov h) mU2_ok
theorem pU3_cov : Covers (1) 3 pU3 P := 
  lift_curve (h.up 3 (by decide)) (k:=2) (by decide)
    (covers_endpoint (pU2_cov h))
    (mU2_cov h) pU3_ok
theorem mU3_cov : Covers (1) 3 mU3 m := 
  lift_curve (h.down 3 (by decide)) (k:=2) (by decide)
    (covers_endpoint (mU2_cov h))
    (pU2_cov h) mU3_ok
theorem pU4_cov : Covers (1) 4 pU4 P := 
  lift_curve (h.up 4 (by decide)) (k:=3) (by decide)
    (covers_endpoint (pU3_cov h))
    (mU3_cov h) pU4_ok
theorem mU4_cov : Covers (1) 4 mU4 m := 
  lift_curve (h.down 4 (by decide)) (k:=3) (by decide)
    (covers_endpoint (mU3_cov h))
    (pU3_cov h) mU4_ok
theorem pU5_cov : Covers (1) 5 pU5 P := 
  lift_curve (h.up 5 (by decide)) (k:=4) (by decide)
    (covers_endpoint (pU4_cov h))
    (mU4_cov h) pU5_ok
theorem mU5_cov : Covers (1) 5 mU5 m := 
  lift_curve (h.down 5 (by decide)) (k:=4) (by decide)
    (covers_endpoint (mU4_cov h))
    (pU4_cov h) mU5_ok
theorem pU6_cov : Covers (1) 6 pU6 P := 
  lift_curve (h.up 6 (by decide)) (k:=5) (by decide)
    (covers_endpoint (pU5_cov h))
    (mU5_cov h) pU6_ok
theorem mU6_cov : Covers (1) 6 mU6 m := 
  lift_curve (h.down 6 (by decide)) (k:=5) (by decide)
    (covers_endpoint (mU5_cov h))
    (pU5_cov h) mU6_ok
theorem pU7_cov : Covers (1) 7 pU7 P := 
  lift_curve (h.up 7 (by decide)) (k:=6) (by decide)
    (covers_endpoint (pU6_cov h))
    (mU6_cov h) pU7_ok
theorem mU7_cov : Covers (1) 7 mU7 m := 
  lift_curve (h.down 7 (by decide)) (k:=6) (by decide)
    (covers_endpoint (mU6_cov h))
    (pU6_cov h) mU7_ok
theorem pL1_cov : Covers (-1) 1 pL1 P := by
  intro t hl hu
  rw [h.first _ (by norm_num at hu; linarith)]
  simp [pL1,ev,scale]
theorem pL2_cov : Covers (-1) 2 pL2 P := by
  intro t hl hu
  rw [h.first _ (by norm_num at hu; linarith)]
  simp [pL2,ev,scale]
theorem mL2_cov : Covers (-1) 2 mL2 m := 
  lift_curve (h.down 2 (by decide)) (k:=1) (by decide)
    (by norm_num [mL1,ev,h.second])
    (pL1_cov h) mL2_ok
theorem pL3_cov : Covers (-1) 3 pL3 P := 
  lift_curve (h.up 3 (by decide)) (k:=2) (by decide)
    (covers_endpoint (pL2_cov h))
    (mL2_cov h) pL3_ok
theorem mL3_cov : Covers (-1) 3 mL3 m := 
  lift_curve (h.down 3 (by decide)) (k:=2) (by decide)
    (covers_endpoint (mL2_cov h))
    (pL2_cov h) mL3_ok
theorem pL4_cov : Covers (-1) 4 pL4 P := 
  lift_curve (h.up 4 (by decide)) (k:=3) (by decide)
    (covers_endpoint (pL3_cov h))
    (mL3_cov h) pL4_ok
theorem mL4_cov : Covers (-1) 4 mL4 m := 
  lift_curve (h.down 4 (by decide)) (k:=3) (by decide)
    (covers_endpoint (mL3_cov h))
    (pL3_cov h) mL4_ok
theorem pL5_cov : Covers (-1) 5 pL5 P := 
  lift_curve (h.up 5 (by decide)) (k:=4) (by decide)
    (covers_endpoint (pL4_cov h))
    (mL4_cov h) pL5_ok
theorem mL5_cov : Covers (-1) 5 mL5 m := 
  lift_curve (h.down 5 (by decide)) (k:=4) (by decide)
    (covers_endpoint (mL4_cov h))
    (pL4_cov h) mL5_ok
theorem pL6_cov : Covers (-1) 6 pL6 P := 
  lift_curve (h.up 6 (by decide)) (k:=5) (by decide)
    (covers_endpoint (pL5_cov h))
    (mL5_cov h) pL6_ok
theorem mL6_cov : Covers (-1) 6 mL6 m := 
  lift_curve (h.down 6 (by decide)) (k:=5) (by decide)
    (covers_endpoint (mL5_cov h))
    (pL5_cov h) mL6_ok
theorem pL7_cov : Covers (-1) 7 pL7 P := 
  lift_curve (h.up 7 (by decide)) (k:=6) (by decide)
    (covers_endpoint (pL6_cov h))
    (mL6_cov h) pL7_ok
theorem mL7_cov : Covers (-1) 7 mL7 m := 
  lift_curve (h.down 7 (by decide)) (k:=6) (by decide)
    (covers_endpoint (mL6_cov h))
    (pL6_cov h) mL7_ok
theorem upper_cover {k : ℕ} (hk : 1 ≤ k) (hu : k ≤ 7) : Covers 1 k (upp k) P := by
  have : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pU1_cov h
  · exact pU2_cov h
  · exact pU3_cov h
  · exact pU4_cov h
  · exact pU5_cov h
  · exact pU6_cov h
  · exact pU7_cov h

theorem lower_cover {k : ℕ} (hk : 2 ≤ k) (hu : k ≤ 7) : Covers (-1) k (low k) m := by
  have : k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl
  · exact mL2_cov h
  · exact mL3_cov h
  · exact mL4_cov h
  · exact mL5_cov h
  · exact mL6_cov h
  · exact mL7_cov h

theorem upper_bound {k : ℕ} (hk : 1 ≤ k) (hu : k ≤ 7) {t : ℝ}
    (hl : k ≤ t) (ht : t ≤ k+1) : P t ≤ ev (upp k) (k+1-t) := by
  simpa only [Int.cast_one,one_mul] using upper_cover h hk hu t hl ht

theorem lower_bound {k : ℕ} (hk : 2 ≤ k) (hu : k ≤ 7) {t : ℝ}
    (hl : k ≤ t) (ht : t ≤ k+1) : ev (low k) (k+1-t) ≤ m t := by
  simpa only [Int.cast_neg,Int.cast_one,neg_one_mul,neg_le_neg_iff]
    using lower_cover h hk hu t hl ht

end L2cCurve
end

end

section

/- Rational evaluation and conversion to physical prices. -/
noncomputable section
namespace L2cCurve
open WangSieve.Certificate

theorem horner_value (a b : ℤ) (hb : 0 < b) (p : List ℤ) :
    0 < (horner a b p).2 ∧
      ev p ((a:ℝ)/b) = ((horner a b p).1:ℝ)/(horner a b p).2 := by
  induction p with
  | nil => simp [ev,horner]
  | cons c p ih =>
    simp only [horner,ev,Int.cast_add,Int.cast_mul]
    refine ⟨mul_pos hb ih.1,?_⟩
    rw [ih.2]
    have hp : (0:ℝ) < (horner a b p).2 := by exact_mod_cast ih.1
    have hbp : (0:ℝ) < b := by exact_mod_cast hb
    field_simp

def price (z s value : ℝ) := 4 * value / ((scale:ℝ) * z * s)

theorem scale_pos : (0:ℝ) < scale := by norm_num [scale]

theorem price_mono {z s a b : ℝ} (hz : 0 < z) (hs : 0 < s) (h : a ≤ b) :
    price z s a ≤ price z s b := by
  have hd := scale_pos
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) (by positivity)

variable {A z s : ℝ} {tm tp : ℝ → ℝ} {k : ℕ}

theorem price_exact (hA : 0 < A) (hz : 0 < z) (hs : 0 < s) (u : ℝ) :
    price z s ((scale:ℝ)/A * (s*u)) = (4/(A*z))*u := by
  have hd := scale_pos
  rw [price]
  field_simp

theorem cost_upper (h : DelayData A tm tp) (hA : 0 < A) (hz : 0 < z)
    (hk : 3 ≤ k) (hu : k ≤ 7) (hl : k ≤ s) (ht : s ≤ k+1) :
    (4/(A*z)) * (1+tp s) ≤ price z s (ev (upp k) (k+1-s)) := by
  have hs : 3 ≤ s := (show (3:ℝ) ≤ k by exact_mod_cast hk).trans hl
  have hp : 0 < s := by linarith
  have hb := upper_bound (system h hA) (by omega : 1 ≤ k) hu hl ht
  rw [hi_eq h hA hs] at hb
  rw [← price_exact hA hz hp]
  exact price_mono hz hp hb

theorem cost_lower (h : DelayData A tm tp) (hA : 0 < A) (hz : 0 < z)
    (hk : 2 ≤ k) (hu : k ≤ 7) (hl : k ≤ s) (ht : s ≤ k+1) :
    price z s (ev (low k) (k+1-s)) ≤ (4/(A*z)) * (1-tm s) := by
  have hs : 2 ≤ s := (show (2:ℝ) ≤ k by exact_mod_cast hk).trans hl
  have hp : 0 < s := by linarith
  have hb := lower_bound (system h hA) hk hu hl ht
  rw [← price_exact hA hz hp]
  exact price_mono hz hp hb

end L2cCurve
end

end

section

/- The exponent gap is n/100000.  The integer bound is scaled by 10^8. -/
noncomputable section
namespace L2cCurve
open WangSieve.Certificate

variable {n : ℕ} {v : ℤ × ℤ} {A : ℝ} {tp tm : ℝ → ℝ}

theorem up_real (h : 0 < v.2) : (v.1:ℝ)/v.2 ≤ (roundUp v:ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast h : (0:ℝ) < v.2)]
  exact_mod_cast up_bound h

theorem down_real (h : 0 < v.2) (hp : roundDown v ≠ 0) :
    (roundDown v:ℝ) ≤ (v.1:ℝ)/v.2 := by
  rw [le_div_iff₀ (by exact_mod_cast h : (0:ℝ) < v.2)]
  exact_mod_cast down_bound h hp

theorem segment (hu : n ≤ 56000) :
    seg n ≤ 7 ∧ (seg n:ℝ) ≤ n/7000 ∧ (n:ℝ)/7000 ≤ seg n+1 := by
  obtain ⟨hb,hl,hr⟩ := seg_bound hu
  refine ⟨hb,?_,?_⟩
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 7000)]
    exact_mod_cast hl
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 7000)]
    exact_mod_cast hr

theorem cell_formula (hn : 0 < n) (p : List ℤ) :
    0 < (cell n p).2 ∧
    price (7/100) ((n:ℝ)/7000) (ev p ((seg n:ℝ)+1-n/7000)) =
      ((cell n p).1:ℝ)/(cell n p).2/100000000 := by
  obtain ⟨hp,hq⟩ := horner_value (arg n) 7000 (by decide) p
  refine ⟨mul_pos (by positivity) hp,?_⟩
  have hr : (0:ℝ) < (horner (arg n) 7000 p).2 := by exact_mod_cast hp
  have ha : ((arg n):ℝ)/((7000:ℤ):ℝ) = (seg n:ℝ)+1-n/7000 := by
    unfold arg
    push_cast
    ring
  rw [price,← ha,hq]
  simp only [cell,scale,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
  field_simp
  ring

theorem rate_short (hn : 0 < n) (hu : n < 21000) :
    (4:ℝ) / (n/100000) ≤ (rate n true:ℝ)/100000000 := by
  have hv := up_real (v:=((40000000000000:ℤ),(n:ℤ))) (by
    change (0:ℤ) < n
    exact_mod_cast hn)
  change ((40000000000000:ℤ):ℝ) / ((n:ℤ):ℝ) ≤ _ at hv
  rw [Int.cast_natCast,Int.cast_ofNat] at hv
  rw [rate,ite_eq_left rfl,ite_eq_left hu]
  refine le_trans ?_ (div_le_div_of_nonneg_right hv (by norm_num : (0:ℝ) ≤ 100000000))
  field_simp
  norm_num

theorem rate_upper (h : DelayData A tm tp) (hA : 0 < A)
    (hl : 21000 ≤ n) (hu : n ≤ 56000) :
    (4/(A*(7/100))) * (1+tp ((n:ℝ)/7000)) ≤ (rate n true:ℝ)/100000000 := by
  obtain ⟨hk,hlo,hhi⟩ := segment hu
  obtain ⟨hp,hv⟩ := cell_formula (by omega : 0 < n) (upp (seg n))
  have ht := cost_upper h hA (by norm_num : (0:ℝ) < 7/100)
    (seg_lower (by decide : 3 ≤ (7:ℕ)) hl) hk hlo hhi
  rw [rate,ite_eq_left rfl,ite_eq_right (not_lt.mpr hl)]
  exact ht.trans (hv.le.trans (div_le_div_of_nonneg_right (up_real hp) (by norm_num)))

theorem rate_lower (h : DelayData A tm tp) (hA : 0 < A)
    (hl : 14000 ≤ n) (hu : n ≤ 56000) :
    (rate n false:ℝ)/100000000 ≤ (4/(A*(7/100))) * (1-tm ((n:ℝ)/7000)) := by
  obtain ⟨hk,hlo,hhi⟩ := segment hu
  obtain ⟨hp,hv⟩ := cell_formula (by omega : 0 < n) (low (seg n))
  have ht := cost_lower h hA (by norm_num : (0:ℝ) < 7/100)
    (seg_lower (by decide : 2 ≤ (7:ℕ)) hl) hk hlo hhi
  rw [rate,ite_eq_right (by decide : ¬ false = true),ite_eq_right (not_lt.mpr hl)]
  by_cases he : roundDown (cell n (low (seg n))) = 0
  · rw [he,Nat.cast_zero,zero_div]
    have h2 := h.minus_first 2 le_rfl (by norm_num)
    norm_num at h2
    have hm := h.minus_antitone (x:=2) (y:=(n:ℝ)/7000) le_rfl
      (by rw [le_div_iff₀ (by norm_num : (0:ℝ) < 7000)]; norm_num; exact_mod_cast hl)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (by linarith only [hm,h2]))
  · exact (div_le_div_of_nonneg_right (down_real hp he) (by norm_num)).trans (hv.ge.trans ht)

theorem root_cost (h : DelayData A tm tp) (hA : 0 < A) :
    (16041645:ℝ)/1000000 < (4/(A*(7/100))) * (1-tm (57/8)) := by
  have hr := rate_lower h hA (by decide : 14000 ≤ (49875:ℕ)) (by decide)
  rw [root_49875,show ((49875:ℕ):ℝ)/7000 = 57/8 by norm_num] at hr
  exact lt_of_lt_of_le (by norm_num) hr

end L2cCurve
end

end

section

noncomputable section
namespace L2cCurve
open MeasureTheory WangSieve.Certificate

variable {A x y : ℝ} {tp tm : ℝ → ℝ}

def extend (A : ℝ) (tp : ℝ → ℝ) (x : ℝ) := if x ≤ 3 then A/x-1 else tp x

theorem extend_eq (hp : ∀ s, 1 < s → s ≤ 3 → s*(1+tp s) = A)
    {x : ℝ} (hx : 1 < x) : extend A tp x = tp x := by
  rw [extend]
  split
  · rename_i h
    rw [← hp x hx h,mul_div_cancel_left₀ _ (by linarith : x ≠ 0)]
    ring
  · rfl

private theorem div_compare {a b : ℝ} (h : 0 ≤ A) (ha : 1 ≤ a) (hab : a ≤ b) :
    A/b-1 ≤ A/a-1 := by
  linarith only [div_le_div_of_nonneg_left h (show 0 < a by linarith) hab]

theorem extend_anti (h : DelayData A tm tp) (hp : ∀ s, 1 < s → s ≤ 3 → s*(1+tp s) = A)
    {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    extend A tp b ≤ extend A tp a := by
  by_cases hb : b ≤ 3
  · rw [extend,extend,ite_eq_left hb,ite_eq_left (hab.trans hb)]
    exact div_compare h.amp ha hab
  have hb' : 3 ≤ b := by linarith
  rw [extend_eq hp (by linarith : 1 < b)]
  by_cases hx : 3 ≤ a
  · rw [extend_eq hp (by linarith : 1 < a)]
    exact h.plus_antitone hx hab
  refine (h.plus_antitone le_rfl hb').trans ?_
  rw [← extend_eq hp (by norm_num : (1:ℝ) < 3),extend,extend,ite_eq_left le_rfl,
      ite_eq_left (by linarith : a ≤ 3)]
  exact div_compare h.amp ha (by linarith)

private theorem compare_endpoints {f : ℝ → ℝ} (hxy : x ≤ y)
    (ha : AntitoneOn f (Set.Icc x y)) :
    (y-x)*f y ≤ (∫ t in x..y, f t) ∧ (∫ t in x..y, f t) ≤ (y-x)*f x := by
  have hi : IntervalIntegrable f volume x y :=
    AntitoneOn.intervalIntegrable (by rw [Set.uIcc_of_le hxy]; exact ha)
  have hl := intervalIntegral.integral_mono_on hxy
    (intervalIntegrable_const (c:=f y)) hi (fun t ht => ha ht ⟨hxy,le_rfl⟩ ht.2)
  have hh := intervalIntegral.integral_mono_on hxy hi
    (intervalIntegrable_const (c:=f x)) (fun t ht => ha ⟨le_rfl,hxy⟩ ht ht.1)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hl hh
  exact ⟨hl,hh⟩

private theorem minus_aux (h : DelayData A tm tp) (hp : ∀ s, 1 < s → s ≤ 3 → s*(1+tp s) = A)
    (hx : 2 ≤ x) (hxy : x ≤ y) :
    (y-x)*extend A tp (y-1) ≤ x*tm x-y*tm y ∧
      x*tm x-y*tm y ≤ (y-x)*extend A tp (x-1) := by
  have hi : AntitoneOn (fun t => extend A tp (t-1)) (Set.Icc x y) :=
    fun _ hu _ _ huv => extend_anti h hp (by linarith only [hu.1,hx]) (by linarith)
  have he : x*tm x-y*tm y = ∫ t in x..y, extend A tp (t-1) := by
    rw [← neg_sub, h.minus_diff hx hxy,neg_neg]
    apply intervalIntegral.integral_congr_Ioo_of_le hxy
    intro t ht
    exact (extend_eq hp (by linarith only [ht.1,hx] : 1 < t-1)).symm
  rw [he]
  exact compare_endpoints hxy hi

theorem minus_left (h : DelayData A tm tp) (hp : ∀ s, 1 < s → s ≤ 3 → s*(1+tp s) = A)
    (hx : 2 ≤ x) (hxy : x ≤ y) :
    (y-x)*tp (y-1) ≤ x*tm x-y*tm y := by
  rcases hxy.eq_or_lt with he|hlt
  · subst y
    simp
  have ht := (minus_aux h hp hx hxy).1
  rwa [extend_eq hp (by linarith : 1 < y-1)] at ht

theorem minus_right (h : DelayData A tm tp) (hp : ∀ s, 1 < s → s ≤ 3 → s*(1+tp s) = A)
    (hx : 2 < x) (hxy : x ≤ y) :
    x*tm x-y*tm y ≤ (y-x)*tp (x-1) := by
  have ht := (minus_aux h hp hx.le hxy).2
  rwa [extend_eq hp (by linarith : 1 < x-1)] at ht

theorem plus_both (h : DelayData A tm tp) (hx : 3 ≤ x) (hxy : x ≤ y) :
    (y-x)*tm (y-1) ≤ x*tp x-y*tp y ∧ x*tp x-y*tp y ≤ (y-x)*tm (x-1) := by
  have hi : AntitoneOn (fun t => tm (t-1)) (Set.Icc x y) :=
    fun _ hu _ _ huv => h.minus_antitone (by linarith only [hu.1,hx]) (by linarith)
  rw [← neg_sub (y*tp y) (x*tp x), h.plus_diff hx hxy,neg_neg]
  exact compare_endpoints hxy hi

end L2cCurve
end

end

section

/- A row n represents a gap n/100000.  If the upper-sieve gap is too
   short, sift only to its half.  This changes no first-zone price. -/
noncomputable section
namespace L2cCurve
open WangSieve.Certificate

def cut (n : ℕ) := min (7/100:ℝ) ((n:ℝ)/200000)
def param (n : ℕ) := max (2:ℝ) ((n:ℝ)/7000)
def gap (n : ℕ) := (n:ℝ)/100000
def fee (n : ℕ) (u : Bool) := (rate n u:ℝ)/100000000

def Valid (n : ℕ) (u : Bool) : Prop :=
  n ≤ 56000 ∧ (if u then 0 < n else 14000 ≤ n)

def Along (u : Bool) (x y : ℝ) : Prop := if u then x ≤ y else y ≤ x

def changed (u : Bool) (x e : ℝ) : ℝ := if u then x + e else x - e

variable {n : ℕ} {u : Bool} {A : ℝ} {tp tm : ℝ → ℝ}

theorem Valid.pos (hv : Valid n u) : 0 < n := by
  have hl := hv.2
  split at hl <;> omega

theorem Valid.bounds (hv : Valid n u) :
    0 < cut n ∧ cut n ≤ 7/100 ∧ 2 ≤ param n ∧ param n ≤ 8 := by
  have hn := hv.pos
  have hh : (n:ℝ) ≤ 56000 := by exact_mod_cast hv.1
  refine ⟨lt_min (by norm_num) (by positivity),min_le_left _ _,le_max_left _ _,?_⟩
  exact max_le (by norm_num) (by linarith)

theorem row_full (hn : 14000 ≤ n) : cut n = 7/100 ∧ param n = n/7000 := by
  have h : (14000:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨min_eq_left (by linarith),max_eq_right (by linarith)⟩

theorem cut_param (n : ℕ) : cut n * param n = gap n := by
  by_cases hn : 14000 ≤ n
  · rw [(row_full hn).1,(row_full hn).2,gap]
    ring
  have hr : (n:ℝ) ≤ 14000 := by exact_mod_cast (show n ≤ 14000 by omega)
  rw [cut,param,min_eq_right (by linarith),max_eq_left (by linarith),gap]
  ring

theorem table_high (h : DelayData A tm tp) (hA : 0 < A)
    (hp : ∀ s, 1 < s → s ≤ 3 → s*(1+tp s) = A)
    (hv : Valid n true) :
    (4 / (A * cut n)) * (1 + tp (param n)) ≤ fee n true := by
  by_cases hn : 21000 ≤ n
  · obtain ⟨hc,hs⟩ := row_full (by omega : 14000 ≤ n)
    rw [hc,hs]
    exact rate_upper h hA hn hv.1
  obtain ⟨hc,_,hs,_⟩ := hv.bounds
  have hl : (n:ℝ) ≤ 21000 := by exact_mod_cast (show n ≤ 21000 by omega)
  have ht : param n ≤ 3 := max_le (by norm_num) (by linarith)
  have hsp : 0 < param n := by linarith
  have he := hp (param n) (by linarith) ht
  have ht' : 1 + tp (param n) = A / param n :=
    (eq_div_iff hsp.ne').mpr ((mul_comm ..).trans he)
  refine le_trans ?_ (rate_short hv.pos (by omega))
  change _ ≤ 4 / gap n
  rw [ht',← cut_param]
  field_simp
  exact le_rfl

theorem table_low (h : DelayData A tm tp) (hA : 0 < A) (hv : Valid n false) :
    fee n false ≤ (4 / (A * cut n)) * (1 - tm (param n)) := by
  have hn : 14000 ≤ n := hv.2
  rw [(row_full hn).1,(row_full hn).2]
  exact rate_lower h hA hn hv.1

theorem adjust_loss {d r f x t e : ℝ}
    (hd : 0 < d) (hr : 0 ≤ r)
    (hcost : Along u (d*f) t)
    (hraw : Along u x (r * changed u f (e/d))) :
    Along u (d*x) (changed u t e * r) := by
  have he : d * (e/d) = e := mul_div_cancel₀ _ hd.ne'
  cases u <;> simp only [Along,changed,Bool.false_eq_true,ite_true,ite_false] at *
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hraw hd.le)
    rw [mul_left_comm, mul_sub, he, mul_comm _ r]
    exact mul_le_mul_of_nonneg_left (by linarith only [hcost]) hr
  · refine le_trans (mul_le_mul_of_nonneg_left hraw hd.le) ?_
    rw [mul_left_comm, mul_add, he, mul_comm _ r]
    exact mul_le_mul_of_nonneg_left (by linarith only [hcost]) hr

end L2cCurve
end

end

section

/- Uniformity in the actual level matters when it varies with the marked
   primes.  Each of the finitely many price rows supplies its own threshold.
   The same final threshold then works for all rows, both parities, all
   presieve cutoffs and all larger levels. -/
noncomputable section
namespace L2cCurve
open Filter Finset

structure Engine where
  band : ℝ → ℝ → ℕ → Finset ℕ
  proper : Finset ℕ → Prop
  density : Finset ℕ → ℝ
  limit : ℝ → ℝ
  factor : Bool → ℝ → ℝ
  main : ℕ → Finset ℕ → Bool → ℝ
  proper_band : ∀ η z N, proper (band η z N)
  density_nonneg : ∀ η z N, 0 ≤ density (band η z N)
  limit_pos : ∀ z, 0 < z → 0 < limit z
  law : ∀ u s, 2 ≤ s → s ≤ 8 → ∀ e : ℝ, 0 < e →
    ∀ᶠ D : ℕ in atTop, ∀ P : Finset ℕ, proper P →
      (∀ p ∈ P, p < ⌈(D:ℝ)^(1/s)⌉₊) →
      Along u (main D P u) (density P * changed u (factor u s) e)
  cutoff : ∀ {a s b : ℝ}, 0 ≤ a → 0 < s → a*s < b →
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ, ∀ p ∈ band η a N,
      p < ⌈(⌊(N:ℝ)^b⌋₊:ℝ)^(1/s)⌉₊
  tendsto : ∀ {a : ℝ}, 0 < a → Tendsto (fun N : ℕ => ⌊(N:ℝ)^a⌋₊) atTop atTop
  prices : ∀ n u, Valid n u →
    Along u (limit (cut n) * factor u (param n)) (fee n u)

namespace Engine
variable (E : Engine) {n : ℕ} {u : Bool} {δ e : ℝ}

def raw (N : ℕ) (η θ : ℝ) (n : ℕ) (u : Bool) :=
  E.main ⌊(N:ℝ)^θ⌋₊ (E.band η (cut n) N) u

def Claim (δ e : ℝ) (N n : ℕ) (u : Bool) :=
  ∀ η θ : ℝ, gap n + δ ≤ θ →
    Along u (E.limit (cut n) * E.raw N η θ n u)
      (changed u (fee n u) e * E.density (E.band η (cut n) N))

theorem generic {z s g t : ℝ} (hd : 0 < δ) (he : 0 < e)
    (hc : 0 < z) (hs : 2 ≤ s) (hs' : s ≤ 8) (hzs : z*s = g)
    (hcost : Along u (E.limit z * E.factor u s) t) :
    ∀ᶠ N : ℕ in atTop, ∀ η θ : ℝ, g + δ ≤ θ →
      Along u (E.limit z * E.main ⌊(N:ℝ)^θ⌋₊ (E.band η z N) u)
        (changed u t e * E.density (E.band η z N)) := by
  have hl := E.limit_pos _ hc
  have hsp : 0 < s := by linarith
  obtain ⟨D₀,hD⟩ := eventually_atTop.mp
    (E.law u s hs hs' _ (div_pos he hl))
  have hg : z*s < g + δ := by rw [hzs]; linarith
  have hb : 0 < g + δ := (mul_pos hc hsp).trans hg
  filter_upwards [E.cutoff hc.le hsp hg,(E.tendsto hb).eventually_ge_atTop D₀,
    eventually_ge_atTop 1] with N hp hD' hn
  intro η θ hθ
  have hle : ⌊(N:ℝ)^(g + δ)⌋₊ ≤ ⌊(N:ℝ)^θ⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hθ)
  apply adjust_loss hl (E.density_nonneg _ _ _) hcost
  apply hD _ (hD'.trans hle) _ (E.proper_band _ _ _)
  intro p hpm
  exact (hp η p hpm).trans_le (Nat.ceil_mono
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) (by positivity)))

theorem fixed (hd : 0 < δ) (he : 0 < e) (hv : Valid n u) :
    ∀ᶠ N : ℕ in atTop, E.Claim δ e N n u := by
  obtain ⟨hc,_,hs,hs'⟩ := hv.bounds
  exact E.generic hd he hc hs hs' (cut_param n) (E.prices n u hv)

theorem rows (hd : 0 < δ) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ n u, Valid n u → E.Claim δ e N n u := by
  have hf : ∀ᶠ N : ℕ in atTop, ∀ n ∈ range 56001, ∀ u : Bool,
      Valid n u → E.Claim δ e N n u := by
    refine (eventually_all_finset _).mpr fun n _ => ?_
    apply eventually_all.mpr
    intro u
    by_cases hv : Valid n u
    · exact (E.fixed hd he hv).mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ h => False.elim (hv h)
  filter_upwards [hf] with N ht n u hv
  exact ht n (mem_range.mpr (Nat.lt_succ_of_le hv.1)) u hv

end Engine
end L2cCurve
end

end
