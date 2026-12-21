import Conjectures.TwinPrimes.F3bgcSignedSieveAndGoldbachApprox.Model

/-
SPDX-License-Identifier: Apache-2.0
Finite polynomial enclosures for the degree sums.
-/
namespace Paired.Digits
open Finset
open scoped Classical
abbrev Row := List ℤ
abbrev Table := List (List Row)

def scale : ℤ := 100000000000000
def delta : ℕ := 10000

def plus : Row → Row → Row
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::plus p q

def times (a : ℤ) : Row → Row
  | [] => []
  | b::p => (a*b)::times a p

def opp : Row → Row
  | [] => []
  | a::p => (-a)::opp p

def sub (p q : Row) := plus p (opp q)

def lin (a : ℤ) (p : Row) := plus (times a p) (0::p)

def diff : ℕ → Row → Row
  | _, [] => []
  | k, b::p => ((k:ℤ)*b)::diff (k+1) p

def deriv (p : Row) := diff 1 p.tail

def mag : Row → ℕ
  | [] => 0
  | a::p => a.natAbs + mag p

def left : Row → ℤ
  | [] => 0
  | a::p => a - left p

def right : Row → ℤ
  | [] => 0
  | a::p => a + right p

def get (T : Table) (i j : ℕ) : Row := (T[i]?.getD [])[j-1]?.getD []

def offset (i : ℕ) : ℤ := 2*i+1

def test (T : Table) (i j : ℕ) : Bool :=
  let p := get T i j
  decide (p.length ≤ 20) &&
  decide (mag p ≤ 100000000000000) &&
  decide (mag (deriv p) ≤ 100000000000000) &&
  if j=1 then decide (mag (sub (lin (offset i) p) [12*scale]) ≤ delta)
  else if i<12 then decide (p = [])
  else decide (left p = right (get T (i-1) j)) &&
    decide (mag (sub (deriv (lin (offset i) p)) (get T (i-6) (j-1))) ≤ delta)

def passed (T : Table) (i : ℕ) := (List.range 17).all (fun j => test T i (j+1))
def block (T : Table) (b n : ℕ) := (List.range n).all (fun k => passed T (b+k))

def flip : Bool → Row → Row
  | _, [] => []
  | b, a :: p => (if b then -a else a)::flip (!b) p

def mult : Row → Row → Row
  | [], _ => []
  | a :: p, q => plus (times a q) (0::mult p q)

def integral : ℕ → Row → Row
  | _, [] => []
  | k, a::p => (a/k)::integral (k+1) p

def primitive (p : Row) : Row := 0::integral 1 p

def pair (T : Table) (k l N i : ℕ) := mult (get T i k) (flip false (get T (N-1-i) l))

def cell (T : Table) (k l N i : ℕ) (half : Bool) :=
  let p := primitive (pair T k l N i)
  if i < 12 then 0 else (if half then 0 else right p) - left p

def credit (T : Table) (k l N H : ℕ) :=
  ((List.range (H/2)).map (fun i => cell T k l N i false)).sum +
  if H % 2 = 0 then 0 else cell T k l N (H/2) true

noncomputable section
variable {x y u v : ℝ} {i j k l m n D N H : ℕ} {p q : Row} {T : Table}

def ev : Row → ℝ → ℝ
  | [], _ => 0
  | a::p, x => a + x * ev p x

theorem ev_zero : ev [] x = 0 := rfl

theorem ev_left (p : Row) : ev p (-1) = (left p:ℝ) := by
  induction p with
  | nil => simp [ev,left]
  | cons a p ih => simp [ev,left,ih,sub_eq_add_neg]

theorem ev_right (p : Row) : ev p 1 = (right p:ℝ) := by
  induction p with
  | nil => simp [ev,right]
  | cons a p ih => simp [ev,right,ih]

theorem ev_plus (p q : Row) (x : ℝ) : ev (plus p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [ev,plus]
  | cons a p ih =>
    cases q with
    | nil => simp [ev,plus]
    | cons b q => rw [plus,ev,ev,ev,ih,Int.cast_add];ring

theorem ev_opp (p : Row) (x : ℝ) : ev (opp p) x = -ev p x := by
  induction p with
  | nil => simp [ev,opp]
  | cons a p ih => rw [opp,ev,ev,ih,Int.cast_neg];ring

theorem ev_sub (p q : Row) (x : ℝ) : ev (sub p q) x = ev p x - ev q x := by
  rw [sub,ev_plus,ev_opp,sub_eq_add_neg]

theorem ev_times (a : ℤ) (p : Row) (x : ℝ) : ev (times a p) x = a*ev p x := by
  induction p with
  | nil => simp [ev,times]
  | cons b p ih => rw [times,ev,ev,ih,Int.cast_mul];ring

theorem ev_lin (a : ℤ) (p : Row) (x : ℝ) : ev (lin a p) x = (a+x)*ev p x := by
  rw [lin,ev_plus,ev_times,ev,Int.cast_zero];ring

theorem ev_flip (p : Row) (b : Bool) (x : ℝ) :
    ev (flip b p) x = if b then -ev p (-x) else ev p (-x) := by
  induction p generalizing b with
  | nil => cases b <;> simp [flip,ev]
  | cons a p ih => cases b <;> simp [flip,ev,ih]; ring

theorem ev_mult (p q : Row) (x : ℝ) : ev (mult p q) x = ev p x*ev q x := by
  induction p with
  | nil => simp [mult,ev]
  | cons a p ih => rw [mult,ev_plus,ev_times,ev,ev,ih,Int.cast_zero];ring

theorem ev_diff (p : Row) (x : ℝ) (k : ℕ) :
    ev (diff k p) x = k*ev p x + x*ev (deriv p) x := by
  induction p generalizing k with
  | nil => simp [diff,ev,deriv]
  | cons a p ih =>
    rw [deriv,List.tail_cons,diff,ev,ev,ih,ih,Int.cast_mul,Int.cast_natCast,Nat.cast_add,Nat.cast_one]
    ring

theorem ev_deriv (p : Row) (x : ℝ) : HasDerivAt (ev p) (ev (deriv p) x) x := by
  induction p with
  | nil => simpa [ev,diff,deriv] using hasDerivAt_const x (0:ℝ)
  | cons a p ih =>
    change HasDerivAt (fun t => (a:ℝ)+t*ev p t) (ev (diff 1 p) x) x
    rw [ev_diff,Nat.cast_one]
    exact ((hasDerivAt_id' x).mul ih).const_add _

theorem ev_bound (p : Row) (hx : |x| ≤ 1) : |ev p x| ≤ mag p := by
  induction p with
  | nil => simp [ev,mag]
  | cons a p ih =>
    rw [ev,mag,Nat.cast_add,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans ih

theorem ev_between (p : Row) (h : x < y) :
    ∃ t, x < t ∧ t < y ∧ ev p y - ev p x = ev (deriv p) t * (y-x) := by
  have hc : Continuous (ev p) := continuous_iff_continuousAt.mpr fun x => (ev_deriv p x).continuousAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _ _ h hc.continuousOn fun t _ => ev_deriv p t
  exact ⟨t,ht.1,ht.2,((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm⟩

theorem ev_gap (p : Row) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (h : x ≤ y) :
    |ev p y - ev p x| ≤ mag (deriv p)*(y-x) := by
  rcases h.eq_or_lt with rfl|h
  · simp
  obtain ⟨t,ha,hb,ht⟩ := ev_between p h
  rw [ht,abs_mul,abs_of_nonneg (sub_nonneg.mpr h.le)]
  exact mul_le_mul_of_nonneg_right (ev_bound _ (abs_le.mpr
    ⟨(abs_le.mp hx).1.trans ha.le,hb.le.trans (abs_le.mp hy).2⟩)) (sub_nonneg.mpr h.le)

theorem len_times (a : ℤ) (p : Row) : (times a p).length = p.length := by
  induction p <;> simp_all [times]

theorem len_plus (p q : Row) : (plus p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [plus]
  | cons a p ih =>
    cases q <;> simp [plus,ih]

theorem len_mult (p q : Row) : (mult p q).length ≤ p.length + q.length := by
  induction p with
  | nil => simp [mult]
  | cons a p ih => rw [mult,len_plus,len_times,List.length_cons,List.length_cons];omega

theorem len_flip (p : Row) (b : Bool) : (flip b p).length = p.length := by
  induction p generalizing b with
  | nil => rfl
  | cons a p ih => rw [flip,List.length_cons,List.length_cons,ih]

theorem remainder (a : ℤ) (hk : 0 < k) : ((k:ℤ)*(a/k) + -a).natAbs ≤ k := by
  have h₀ : (0:ℤ) < k := by exact_mod_cast hk
  have h := Int.emod_add_mul_ediv a (k:ℤ)
  rw [show (k:ℤ)*(a/k) + -a = -(a % k) by omega,Int.natAbs_neg]
  have hs := Int.natAbs_of_nonneg (Int.emod_nonneg a h₀.ne')
  have h₁ := Int.emod_lt_of_pos a h₀
  omega

theorem integral_error (p : Row) (hk : 0 < k) :
    mag (sub (diff k (integral k p)) p) ≤ (k+p.length)*p.length := by
  induction p generalizing k with
  | nil => rfl
  | cons a p ih =>
    rw [integral,diff,sub,opp,plus,mag,List.length_cons]
    have h := ih (show 0 < k+1 by omega)
    rw [sub] at h
    exact (Nat.add_le_add (remainder _ hk) h).trans (by nlinarith)

theorem primitive_error (hp : p.length ≤ 40) (hx : |x| ≤ 1) :
    |ev (deriv (primitive p)) x - ev p x| ≤ 2000 := by
  rw [← ev_sub]
  refine (ev_bound _ hx).trans ?_
  have hh : mag (sub (deriv (primitive p)) p) ≤ (1+p.length)*p.length :=
    integral_error p (by decide : 0 < 1)
  exact_mod_cast hh.trans (by nlinarith : (1+p.length)*p.length ≤ 2000)

def Q : ℝ := 100000000000000
theorem qpos : 0 < Q := by unfold Q; norm_num
def error : ℝ := 1/1000000000
theorem epos : 0 < error := by unfold error; norm_num
def big (D : ℕ) := 100000000000000 ≤ D
theorem big.pos (hd : big D) : 0 < D := by unfold big at hd; omega
theorem big.real (hd : big D) : Q ≤ D := by unfold Q; exact_mod_cast hd
theorem big.step (hd : big D) : 2/(D:ℝ) ≤ error/10 := by
  refine (div_le_div_of_nonneg_left (by norm_num) qpos hd.real).trans ?_
  norm_num [Q,error]

def Valid (T : Table) :=
  ∀ i j, 6 ≤ i → i ≤ 101 → 1 ≤ j → j ≤ 17 → test T i j = true

theorem block_bound {b n : ℕ} (hb : block T b n = true)
    (hi : b ≤ i) (hn : i < b+n) (hj : 1 ≤ j) (hj' : j ≤ 17) : test T i j = true := by
  simp only [block,passed,List.all_eq_true,List.mem_range] at hb
  simpa only [Nat.add_sub_of_le hi,Nat.sub_add_cancel hj] using
    hb (i-b) (by omega) (j-1) (by omega)

theorem test_basic (ht : test T i j = true) :
    (get T i j).length ≤ 20 ∧ (mag (get T i j):ℝ) ≤ Q ∧ (mag (deriv (get T i j)):ℝ) ≤ Q := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ht
  exact ⟨ht.1.1.1,by unfold Q;exact_mod_cast ht.1.1.2,by unfold Q;exact_mod_cast ht.1.2⟩

theorem test_one (ht : test T i 1 = true) :
    mag (sub (lin (offset i) (get T i 1)) [12*scale]) ≤ delta := by
  simp only [test,Bool.and_eq_true,ite_true,decide_eq_true_eq] at ht
  exact ht.2

theorem test_low (ht : test T i j = true) (hj : 1 < j) (hi : i < 12) :
    get T i j = [] := by
  simp only [test,Bool.and_eq_true,ite_eq_right hj.ne',ite_eq_left hi,decide_eq_true_eq] at ht
  exact ht.2

theorem test_high (ht : test T i j = true) (hj : 1 < j) (hi : 12 ≤ i) :
    left (get T i j) = right (get T (i-1) j) ∧
    mag (sub (deriv (lin (offset i) (get T i j))) (get T (i-6) (j-1))) ≤ delta := by
  simp only [test,Bool.and_eq_true,ite_eq_right hj.ne',ite_eq_right (not_lt.mpr hi),
    decide_eq_true_eq] at ht
  exact ht.2

def approx (T : Table) (i j : ℕ) (x : ℝ) := ev (get T i j) x / Q

theorem distance (ht : test T i j = true) (hx : |x| ≤ 1) : |approx T i j x| ≤ 1 := by
  rw [approx,abs_div,abs_of_pos qpos,div_le_iff₀ qpos,one_mul]
  exact (ev_bound _ hx).trans (test_basic ht).2.1

theorem gap (ht : test T i j = true) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hxy : x ≤ y) :
    |approx T i j y - approx T i j x| ≤ y-x := by
  rw [approx,approx,div_sub_div_same,abs_div,abs_of_pos qpos,div_le_iff₀ qpos,mul_comm (y-x)]
  exact (ev_gap _ hx hy hxy).trans
    (mul_le_mul_of_nonneg_right (test_basic ht).2.2 (sub_nonneg.mpr hxy))

theorem gap_abs (ht : test T i j = true) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |approx T i j y - approx T i j x| ≤ |y-x| := by
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)];exact gap ht hx hy h
  rw [abs_sub_comm,abs_sub_comm y,abs_of_nonneg (sub_nonneg.mpr h)]
  exact gap ht hy hx h

theorem match_prev (ht : test T i j = true) (hj : 1 < j) (hi : 12 ≤ i) :
    approx T i j (-1) = approx T (i-1) j 1 := by
  rw [approx,approx,ev_left,ev_right,(test_high ht hj hi).1]

def wide (T : Table) (i j : ℕ) (x : ℝ) :=
  ev (lin (offset i) (get T i j)) x/(12*Q)

theorem wide_eq (T : Table) (i j : ℕ) (x : ℝ) :
    wide T i j x = (2*i+1+x)/12 * approx T i j x := by
  rw [wide,approx,ev_lin,offset]
  push_cast;ring

theorem primary (ht : test T i 1 = true) (hx : |x| ≤ 1) :
    |wide T i 1 x - 1| ≤ error := by
  have he := (ev_bound _ hx).trans (Nat.cast_le (α := ℝ) |>.mpr (test_one ht))
  rw [ev_sub,ev,ev] at he
  norm_num [delta,scale] at he
  unfold wide Q error
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2])

theorem advance (ht : test T i j = true) (hj : 1 < j) (hi : 12 ≤ i)
    (hu : test T (i-6) (j-1) = true)
    (hd : big D) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (he : y-x = 2/D) :
    |(6*D:ℝ) * (wide T i j y - wide T i j x) - approx T (i-6) (j-1) x| ≤ error := by
  have hp : (0:ℝ) < D := qpos.trans_le hd.real
  have hxy : x < y := by linarith [show (0:ℝ) < 2/D by positivity]
  let p := lin (offset i) (get T i j)
  obtain ⟨t,h₁,h₂,hs⟩ := ev_between p hxy
  have htm : |t| ≤ 1 := abs_le.mpr ⟨(abs_le.mp hx).1.trans h₁.le,h₂.le.trans (abs_le.mp hy).2⟩
  have hbound : |ev (deriv p) t / Q - approx T (i-6) (j-1) t| ≤ error/10 := by
    rw [approx,div_sub_div_same,abs_div,abs_of_pos qpos,div_le_iff₀ qpos,← ev_sub]
    refine (ev_bound _ htm).trans ((Nat.cast_le.mpr (test_high ht hj hi).2).trans ?_)
    norm_num [delta,error,Q]
  have heq : (6*D:ℝ) * (wide T i j y - wide T i j x) = ev (deriv p) t / Q := by
    unfold wide;rw [div_sub_div_same,hs,he];field_simp;ring
  rw [heq]
  refine (abs_sub_le _ (approx T (i-6) (j-1) t) _).trans ?_
  linarith [gap hu hx htm h₁.le,hd.step,epos]

def arg (D r : ℕ) := 2*(r:ℝ)/D - 1
variable {r z : ℕ}

theorem arg_zero (D : ℕ) : arg D 0 = -1 := by simp [arg]
theorem arg_end (hd : big D) : arg D D = 1 := by
  unfold arg; rw [mul_div_cancel_right₀ _ (by exact_mod_cast hd.pos.ne')];norm_num

theorem arg_le (hd : big D) (hr : r ≤ D) : |arg D r| ≤ 1 := by
  have hp : (0:ℝ)<D := qpos.trans_le hd.real
  have hh : 2*(r:ℝ)/D ≤ 2 := (div_le_iff₀ hp).mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) (by norm_num))
  exact abs_le.mpr (by unfold arg;constructor <;> linarith [show (0:ℝ)≤2*r/D by positivity])

theorem arg_succ (D r : ℕ) : arg D (r+1) - arg D r = 2/(D:ℝ) := by
  unfold arg;push_cast;ring

theorem arg_opp (hd : big D) (hr : r ≤ D) : arg D (D-r) = -arg D r := by
  have hp : (0:ℝ)<D := qpos.trans_le hd.real
  unfold arg;rw [Nat.cast_sub hr];field_simp;ring

theorem arg_mid (hd : big D) (he : D % 2 = 0) : arg D (D/2) = 0 := by
  have hp : (0:ℝ)<D := qpos.trans_le hd.real
  rw [arg,← Nat.cast_ofNat (n := 2),← Nat.cast_mul,show 2*(D/2)=D by omega,div_self hp.ne',sub_self]

theorem grid_wide (hd : big D) (T : Table) (i j r : ℕ) :
    wide T i j (arg D r) = ((i*D+r:ℕ):ℝ)/((6*D:ℕ):ℝ)*approx T i j (arg D r) := by
  have hp : (0:ℝ)<D := qpos.trans_le hd.real
  rw [wide_eq]
  congr 1
  unfold arg;push_cast;field_simp;ring

def Near (T : Table) (D i j r : ℕ) :=
  |((i*D+r:ℕ):ℝ)*shellMass (6*D) j (i*D+r) - wide T i j (arg D r)| ≤
    ((i*D+r:ℕ):ℝ)/((6*D:ℕ):ℝ)*(j*error)

def Close (T : Table) (D i j r : ℕ) :=
  |((6*D:ℕ):ℝ)*shellMass (6*D) j (i*D+r) - approx T i j (arg D r)| ≤ j*error

theorem close_iff (hd : big D) (hi : 6 ≤ i) : Close T D i j r ↔ Near T D i j r := by
  have h₀ := hd.pos
  have hi₀ : 0 < i := by omega
  have hm : (0:ℝ)<((i*D+r:ℕ):ℝ)/((6*D:ℕ):ℝ) := by positivity
  rw [Close,Near,grid_wide hd,← mul_le_mul_iff_right₀ hm,← abs_of_pos hm,← abs_mul,
    abs_of_pos hm,mul_sub,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

theorem initial (ht : test T i 1 = true) (hd : big D) (hr : r ≤ D) (hm : 6*D < i*D+r) :
    Near T D i 1 r := by
  have h₀ := hd.pos
  have hm' : 0 < i*D+r := Nat.zero_lt_of_lt hm
  have h₁ : 1 ≤ ((i*D+r:ℕ):ℝ)/((6*D:ℕ):ℝ) := (one_le_div (by positivity)).mpr
    (Nat.cast_le.mpr hm.le)
  rw [Near,shell_one,ite_eq_left hm,mul_one_div,div_self (by positivity),abs_sub_comm,Nat.cast_one,one_mul]
  exact (primary ht (arg_le hd hr)).trans (le_mul_of_one_le_left epos.le h₁)

theorem below (ht : test T i j = true) (hj : 1 < j) (hi : i < 12)
    (hd : big D) (hr : r ≤ D) : Near T D i j r := by
  have h₀ := hd.pos
  have hm : i*D+r < (6*D+1)*j := by
    have := Nat.mul_le_mul_right D (show i ≤ 11 by omega)
    have := Nat.mul_le_mul_left (6*D+1) (show 2 ≤ j by omega)
    omega
  have := epos
  rw [Near,shell_empty hm,grid_wide hd,approx,test_low ht hj hi,ev_zero,zero_div,mul_zero,mul_zero,
    sub_zero,abs_zero]
  positivity

theorem start_near (hT : Valid T) (hj : 1 < j) (hj' : j ≤ 17)
    (hd : big D) (hr : r ≤ 1) : Near T D 12 j r := by
  have h₀ := hd.pos
  have hm : 12*D+r < (6*D+1)*j := by
    have := Nat.mul_le_mul_left (6*D+1) (show 2 ≤ j by omega)
    omega
  have ht := hT 12 j (by decide) (by decide) (by omega) hj'
  have he : approx T 12 j (-1) = 0 := by
    rw [match_prev ht hj (by decide),approx,test_low (hT 11 j (by decide) (by decide)
      (by omega) hj') hj (by decide),ev_zero,zero_div]
  rw [← close_iff hd (by decide),Close,shell_empty hm,mul_zero,← he]
  have hs := gap_abs ht (arg_le hd (show r ≤ D by omega)) (by norm_num : |(-1:ℝ)| ≤ 1)
  refine hs.trans ?_
  have hc : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  apply le_trans _ (le_mul_of_one_le_left epos.le hc)
  rcases show r=0 ∨ r=1 by omega with rfl|rfl
  · rw [arg_zero,sub_self,abs_zero];exact epos.le
  rw [abs_sub_comm,← arg_zero D,arg_succ,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2/D)]
  linarith [hd.step,epos]

theorem shift_shell (hm : z ≤ m) (hj : 1 < j) :
    ((m+1:ℕ):ℝ)*shellMass z j (m+1) =
      (m:ℝ)*shellMass z j m + shellMass z (j-1) (m-z) := by
  conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ j by omega),shell_recur]
  conv_rhs =>
    lhs
    rw [← Nat.sub_add_cancel (show 1 ≤ j by omega),shell_recur]
  rw [show m+1-z=m-z+1 by omega,sum_range_succ]

theorem combine_step {u₀ u₁ v₀ v₁ a b : ℝ} (hz : 0 < z) (hj : 1 < j)
    (hprev : |(z:ℝ)*a-b| ≤ ((j-1:ℕ):ℝ)*error)
    (hlin : u₁ = u₀ + a) (hstep : |(z:ℝ)*(v₁-v₀)-b| ≤ error)
    (h₀ : |u₀-v₀| ≤ m/(z:ℝ)*(j*error)) :
    |u₁-v₁| ≤ ((m+1:ℕ):ℝ)/(z:ℝ)*(j*error) := by
  have he : |a-(v₁-v₀)| ≤ 1/(z:ℝ)*(j*error) := by
    rw [← mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<z),← mul_assoc,mul_one_div,
      div_self (by positivity),one_mul,← abs_of_pos (by positivity : (0:ℝ)<z),
      ← abs_mul,mul_sub]
    refine (abs_sub_le _ b _).trans ?_
    rw [abs_sub_comm b]
    rw [Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one] at hprev
    linarith
  rw [hlin,show u₀+a-v₁=u₀-v₀+(a-(v₁-v₀)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add h₀ he).trans_eq (by push_cast;ring))

theorem next_near (hT : Valid T) (hd : big D) (hi : 12 ≤ i) (hi' : i ≤ 101)
    (hj : 1 < j) (hj' : j ≤ 17) (hr : r < D)
    (hprev : Close T D (i-6) (j-1) r) (h₀ : Near T D i j r) :
    Near T D i j (r+1) := by
  have hm : 6*D ≤ i*D+r := by have := Nat.mul_le_mul_right D hi;omega
  have hs := advance (hT i j (by omega) hi' (by omega) hj') hj hi
    (hT (i-6) (j-1) (by omega) (by omega) (by omega) (by omega)) hd (arg_le hd hr.le)
    (arg_le hd hr) (arg_succ D r)
  rw [← Nat.cast_ofNat (n := 6),← Nat.cast_mul] at hs
  have hp := shift_shell hm hj
  rw [show i*D+r-6*D=(i-6)*D+r by rw [Nat.sub_mul];have := Nat.mul_le_mul_right D hi;omega] at hp
  have hd₀ := hd.pos
  unfold Near
  rw [← Nat.add_assoc]
  exact combine_step (m := i*D+r) (by positivity : 0 < 6*D) hj hprev hp hs h₀

def Accurate (T : Table) (D j : ℕ) :=
  ∀ i r, 6 ≤ i → i ≤ 101 → r ≤ D → 6*D < i*D+r → Close T D i j r

theorem extend (hT : Valid T) (hd : big D) (hj : 1 < j) (hj' : j ≤ 17)
    (hprev : Accurate T D (j-1)) (hi : 12 ≤ i) (hi' : i ≤ 101)
    (hr : r ≤ D) : Near T D i j r := by
  induction i, hi using Nat.le_induction generalizing r with
  | base =>
    induction r with
    | zero => exact start_near hT hj hj' hd (by decide)
    | succ r ih =>
      by_cases h : r=0
      · exact start_near hT hj hj' hd (by omega)
      exact next_near hT hd le_rfl hi' hj hj' hr
        (hprev _ _ le_rfl (by decide) (by omega) (by norm_num;omega)) (ih (by omega))
  | succ i hi ih =>
    induction r with
    | zero =>
      have hh := ih (by omega) le_rfl
      rw [Near,grid_wide hd,arg_end hd] at hh
      rw [Near,grid_wide hd,arg_zero,match_prev (hT _ j (by omega) hi' (by omega) hj') hj
        (by omega),Nat.add_sub_cancel,Nat.add_zero,Nat.add_mul,one_mul]
      exact hh
    | succ r ihr =>
      have hm : 6*D < (i+1-6)*D+r := by
        have := Nat.mul_le_mul_right D (by omega : 7 ≤ i+1-6)
        have := hd.pos;omega
      exact next_near hT hd (by omega) hi' hj hj' hr
        (hprev _ _ (by omega) (by omega) (by omega) hm) (ihr (by omega))

theorem accurate (hT : Valid T) (hd : big D) (hj : 1 ≤ j) (hj' : j ≤ 17) :
    Accurate T D j := by
  induction j, hj using Nat.le_induction with
  | base =>
    intro i r hi hi' hr hm
    exact (close_iff hd hi).mpr (initial (hT i 1 hi hi' le_rfl (by decide)) hd hr hm)
  | succ j hj ih =>
    intro i r hi hi' hr hm
    rw [close_iff hd hi]
    rcases lt_or_ge i 12 with hi₀|hi₀
    · exact below (hT i _ hi hi' (by omega) hj') (by omega) hi₀ hd hr
    exact extend hT hd (by omega) hj' (by rw [Nat.add_sub_cancel];exact ih (by omega)) hi₀ hi' hr

def anchor (T : Table) (N j : ℕ) : ℤ := N*right (get T (N-1) j)

theorem endpoint (hT : Valid T) (hd : big D) (hj : 1 ≤ j) (hj' : j ≤ 17)
    (hN : 7 ≤ N) (hN' : N ≤ 102) :
    |((N*D:ℕ):ℝ)*shellMass (6*D) j (N*D) - (anchor T N j:ℝ)/(6*Q)| ≤ 300*error := by
  have hm : 6*D < (N-1)*D+D := by
    have := Nat.mul_le_mul_right D (show 6 ≤ N-1 by omega)
    have := hd.pos;omega
  have ha := accurate hT hd hj hj' (N-1) D (by omega) (by omega) le_rfl hm
  have hn : (N-1)*D+D=N*D := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  unfold Close at ha
  rw [hn,arg_end hd,approx,ev_right] at ha
  have he : (N:ℝ)/6 * (((6*D:ℕ):ℝ)*shellMass (6*D) j (N*D) -
       (right (get T (N-1) j):ℝ)/Q) =
      ((N*D:ℕ):ℝ)*shellMass (6*D) j (N*D) - (anchor T N j:ℝ)/(6*Q) := by
    unfold anchor;push_cast;ring
  rw [← he,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤N/6)]
  refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ epos.le
  have hv : (N:ℝ) ≤ 102 := by exact_mod_cast hN'
  have hjv : (j:ℝ) ≤ 17 := by exact_mod_cast hj'
  nlinarith

def combo (z k l n d : ℕ) := shellMass z k d * shellMass z l (n-d)
def area (T : Table) (k l N i : ℕ) (x : ℝ) :=
  ev (primitive (pair T k l N i)) x / (12*Q*Q)

theorem combo_nn (z k l n d : ℕ) : 0 ≤ combo z k l n d :=
  mul_nonneg (shell_nonneg _ _ _) (shell_nonneg _ _ _)

theorem poly_pair (ht : test T i k = true) (hu : test T (N-1-i) l = true) (hx : |x| ≤ 1) :
    |ev (deriv (primitive (pair T k l N i))) x / (Q*Q)
      - approx T i k x * approx T (N-1-i) l (-x)| ≤ error := by
  have hlen : (pair T k l N i).length ≤ 40 := by
    refine (len_mult _ _).trans ?_
    rw [len_flip];exact Nat.add_le_add (test_basic ht).1 (test_basic hu).1
  have he : ev (pair T k l N i) x / (Q*Q) =
      approx T i k x * approx T (N-1-i) l (-x) := by
    rw [pair,ev_mult,ev_flip,approx,approx,div_mul_div_comm];rfl
  have hp := mul_pos qpos qpos
  rw [← he,div_sub_div_same,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact (primitive_error hlen hx).trans (by norm_num [Q,error])

theorem area_step (hd : big D) (he : y-x = 2/(D:ℝ)) (T : Table) (k l N i : ℕ) :
    ∃ t, x < t ∧ t < y ∧
    ((6*D:ℕ):ℝ) * (area T k l N i y - area T k l N i x) =
      ev (deriv (primitive (pair T k l N i))) t / (Q*Q) := by
  have hp : (0:ℝ) < D := qpos.trans_le hd.real
  have hxy : x < y := by linarith [show (0:ℝ) < 2/D by positivity]
  obtain ⟨t,ha,hb,ht⟩ := ev_between (primitive (pair T k l N i)) hxy
  refine ⟨t,ha,hb,?_⟩
  rw [area,area,div_sub_div_same,ht,he]
  push_cast;field_simp;ring

theorem sample (hT : Valid T) (hd : big D) (hi : 6 ≤ i) (hi' : i ≤ 101)
    (hj : 1 ≤ j) (hj' : j ≤ 17) (hr : r ≤ D) (hm : 6*D < i*D+r)
    (hx : |x| ≤ 1) (he : |x-arg D r| ≤ 2/D) :
    |((6*D:ℕ):ℝ)*shellMass (6*D) j (i*D+r) - approx T i j x| ≤ 18*error := by
  have hs := accurate hT hd hj hj' i r hi hi' hr hm
  unfold Close at hs
  refine (abs_sub_le _ (approx T i j (arg D r)) _).trans ?_
  rw [abs_sub_comm (approx _ _ _ _)]
  have ha := (gap_abs (hT i j hi hi' hj hj') (arg_le hd hr) hx).trans (he.trans hd.step)
  have hb : (j:ℝ)*error ≤ 17*error := mul_le_mul_of_nonneg_right (by exact_mod_cast hj') epos.le
  linarith [epos]

theorem combine {a b c d : ℝ} (ha : |a-c| ≤ 18*error) (hb : |b-d| ≤ 18*error)
    (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    |a*b-c*d| ≤ 54*error := by
  have h : |b| ≤ 2 := by
    have ht := abs_sub_le b d 0
    simp only [sub_zero] at ht
    have : 18*error ≤ 1 := by norm_num [error]
    linarith
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have he := mul_le_mul ha h (abs_nonneg _) (mul_nonneg (by norm_num) epos.le)
  have he' := mul_le_mul hc hb (abs_nonneg _) zero_le_one
  linarith

theorem sample_step (hT : Valid T) (hd : big D) (hi : 12 ≤ i) (hi' : i ≤ 34)
    (hN : i+8 ≤ N) (hN' : N ≤ 102) (hk : 2 ≤ k) (hk' : k ≤ 17) (hl : 1 ≤ l)
    (hl' : l ≤ 17) (hr : r < D) :
    |((6*D:ℕ):ℝ)^2 * combo (6*D) k l (N*D) (i*D+r) -
      ((6*D:ℕ):ℝ) * (area T k l N i (arg D (r+1)) - area T k l N i (arg D r))| ≤ 60*error := by
  obtain ⟨t,h₁,h₂,ht⟩ := area_step hd (arg_succ D r) T k l N i
  have ht₀ := arg_le hd hr.le
  have ht₁ := arg_le hd hr
  have tm : |t| ≤ 1 := abs_le.mpr ⟨(abs_le.mp ht₀).1.trans h₁.le,h₂.le.trans (abs_le.mp ht₁).2⟩
  have tm' : |-t| ≤ 1 := by rwa [abs_neg]
  have td : |t-arg D r| ≤ 2/D := by rw [abs_of_pos (sub_pos.mpr h₁),← arg_succ D r];linarith
  have hd' := hd.pos
  have hm : 6*D < i*D+r := by have := Nat.mul_le_mul_right D hi;omega
  have hm' : 6*D < (N-1-i)*D+(D-r) := by
    have := Nat.mul_le_mul_right D (show 7 ≤ N-1-i by omega);omega
  have hs := sample hT hd (by omega : 6 ≤ i) (by omega) (by omega) hk' hr.le hm tm td
  have hs' := sample hT hd (by omega : 6 ≤ N-1-i) (by omega) hl hl' (by omega) hm' tm'
    (by rw [arg_opp hd hr.le,neg_sub_neg,abs_sub_comm];exact td)
  have hdif : N*D-(i*D+r) = (N-1-i)*D+(D-r) := by
    rw [Nat.sub_mul,Nat.sub_mul,one_mul]
    have := Nat.mul_le_mul_right D hN
    rw [Nat.add_mul] at this
    omega
  have ha := hT i k (by omega) (by omega) (by omega) hk'
  have hb := hT (N-1-i) l (by omega) (by omega) hl hl'
  rw [ht,combo,hdif,sq,mul_mul_mul_comm]
  refine (abs_sub_le _ (approx T i k t * approx T (N-1-i) l (-t)) _).trans ?_
  rw [abs_sub_comm (_ * approx _ _ _ _)]
  linarith [combine hs hs' (distance ha tm) (distance hb tm'),poly_pair ha hb tm,epos]

def span (D : ℕ) (half : Bool) := if half then D/2 else D
def cellSum (D k l N i : ℕ) (half : Bool) :=
  ∑ r ∈ range (span D half), combo (6*D) k l (N*D) (i*D+r)

theorem area_equal (hd : big D) (he : D % 2 = 0) (hi : 12 ≤ i)
    (T : Table) (k l N : ℕ) (b : Bool) :
    area T k l N i (arg D (span D b)) - area T k l N i (arg D 0) =
      (cell T k l N i b:ℝ)/(12*Q*Q) := by
  rw [area,area,arg_zero,ev_left,div_sub_div_same,cell,ite_eq_right (not_lt.mpr hi)]
  cases b
  · rw [show span D false = D by rfl,arg_end hd,ev_right]
    simp
  rw [show span D true = D/2 by rfl,arg_mid hd he]
  simp [primitive,ev]

theorem sum_error {a b : ℕ → ℝ} (hs : ∀ r < n, |a r - b r| ≤ u) :
    |(∑ r ∈ range n, a r) - ∑ r ∈ range n, b r| ≤ n*u := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ u (fun r hr =>
    hs r (mem_range.mp hr))).trans_eq (by rw [card_range,nsmul_eq_mul]))

theorem cell_bound (hT : Valid T) (hd : big D) (he : D % 2 = 0) (hi' : i ≤ 34)
    (hN : i+8 ≤ N) (hN' : N ≤ 102) (hk : 2 ≤ k) (hk' : k ≤ 17) (hl : 1 ≤ l)
    (hl' : l ≤ 17) (b : Bool) :
    |((6*D:ℕ):ℝ)*cellSum D k l N i b - (cell T k l N i b:ℝ)/(12*Q*Q)| ≤ 10*error := by
  have h₀ := hd.pos
  have hb : span D b ≤ D := by unfold span;split <;> omega
  by_cases hi : i < 12
  · have hz (r : ℕ) (hr : r ∈ range (span D b)) :
        combo (6*D) k l (N*D) (i*D+r) = 0 := by
      have hm : i*D+r < (6*D+1)*k := by
        have := mem_range.mp hr
        have := Nat.mul_le_mul_right D (by omega : i ≤ 11)
        have := Nat.mul_le_mul_left (6*D+1) hk
        omega
      rw [combo,shell_empty hm,zero_mul]
    have := epos
    simp only [cellSum,sum_eq_zero hz,cell,ite_eq_left hi,Int.cast_zero,mul_zero,zero_div,sub_self,abs_zero]
    positivity
  have hi := not_lt.mp hi
  let f := fun r => area T k l N i (arg D r)
  let Z := ((6*D:ℕ):ℝ)
  have hs := sum_error (n := span D b) (u := 60*error)
    (a := fun r => Z^2*combo (6*D) k l (N*D) (i*D+r))
    (b := fun r => Z*(f (r+1)-f r))
    fun r hr => sample_step hT hd hi hi' hN hN' hk hk' hl hl' (hr.trans_le hb)
  rw [← mul_sum,← mul_sum,sum_range_sub] at hs
  unfold f at hs
  rw [area_equal hd he hi,sq,mul_assoc,← mul_sub,abs_mul,abs_of_pos (by unfold Z;positivity : 0<Z)] at hs
  apply le_of_mul_le_mul_left _ (by unfold Z;positivity : 0<Z)
  refine hs.trans ?_
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (by linarith [epos] : (0:ℝ) ≤ 60*error)).trans_eq ?_
  unfold Z;push_cast;ring

theorem cells_sum (a D k l N : ℕ) :
    (∑ i ∈ range a, cellSum D k l N i false) =
      ∑ d ∈ range (a*D), combo (6*D) k l (N*D) d := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ,ih,Nat.succ_mul a D,sum_range_add]
    rfl

theorem full_bound (hT : Valid T) (hd : big D) (he : D % 2 = 0) (ha : i ≤ 34)
    (hN : i+8 ≤ N) (hN' : N ≤ 102) (hk : 2 ≤ k) (hk' : k ≤ 17) (hl : 1 ≤ l)
    (hl' : l ≤ 17) :
    |((6*D:ℕ):ℝ)*(∑ d ∈ range (i*D), combo (6*D) k l (N*D) d)
      - (↑(((List.range i).map fun x => cell T k l N x false).sum):ℝ)/(12*Q*Q)| ≤ 340*error := by
  have hs := sum_error (n := i) (u := 10*error)
    (a := fun r => ((6*D:ℕ):ℝ)*cellSum D k l N r false)
    (b := fun r => (cell T k l N r false:ℝ)/(12*Q*Q))
    fun r hr => cell_bound hT hd he (by omega) (by omega) hN' hk hk' hl hl' false
  rw [← mul_sum,cells_sum,← sum_div,← Int.cast_sum] at hs
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  refine hs.trans ?_
  have hj : (i:ℝ) ≤ 34 := by exact_mod_cast ha
  nlinarith [epos]

def cut (D H : ℕ) := H*(D/2)

theorem half_bound (hT : Valid T) (hd : big D) (he : D % 2 = 0) (ha : H ≤ 68)
    (hN : H/2+8 ≤ N) (hN' : N ≤ 102) (hk : 2 ≤ k) (hk' : k ≤ 17) (hl : 1 ≤ l)
    (hl' : l ≤ 17) :
    |((6*D:ℕ):ℝ)*(∑ d ∈ range (cut D H), combo (6*D) k l (N*D) d)
      - (credit T k l N H:ℝ)/(12*Q*Q)| ≤ 350*error := by
  have hp := full_bound hT hd he (by omega) hN hN' hk hk' hl hl'
  have he' : cut D H = (H/2)*D + H % 2*(D/2) := by
    rw [cut]
    conv_lhs => rw [show H=H/2*2+H % 2 by omega,add_mul,mul_assoc,show 2*(D/2)=D by omega]
  rw [credit,he']
  split
  next h =>
    simp only [h,zero_mul,add_zero]
    exact hp.trans (by linarith [epos])
  next h =>
    rw [show H % 2=1 by omega,one_mul,sum_range_add,mul_add,Int.cast_add,add_div,add_sub_add_comm]
    refine (abs_add_le _ _).trans ?_
    exact (add_le_add hp (cell_bound hT hd he (by omega) hN hN' hk hk' hl hl' true)).trans_eq (by ring)

def integralMark (z k l m h : ℕ) : ℝ :=
  (m:ℝ) * ∑ d ∈ range h, combo z k l m d

def tableMark (T : Table) (k l N H : ℕ) : ℤ := N*credit T k l N H

theorem finite_mark (hT : Valid T) (hd : big D) (he : D % 2 = 0) (ha : H ≤ 68)
    (hN : H/2+8 ≤ N) (hN' : N ≤ 102) (hk : 2 ≤ k) (hk' : k ≤ 17) (hl : 1 ≤ l)
    (hl' : l ≤ 17) :
    |integralMark (6*D) k l (N*D) (cut D H) -
      (tableMark T k l N H:ℝ)/(72*Q*Q)| ≤ 6000*error := by
  have hh := half_bound hT hd he ha hN hN' hk hk' hl hl'
  rw [integralMark,tableMark,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  have eq (r s : ℝ) : (N:ℝ)*D*r - (N:ℝ)*s/(72*Q*Q) =
      (N:ℝ)/6 * (((6*D:ℕ):ℝ)*r-s/(12*Q*Q)) := by push_cast;ring
  rw [eq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6)]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  have ht : (N:ℝ) ≤ 102 := by exact_mod_cast hN'
  nlinarith [epos]


def band (a b : ℤ) (c d : ℕ) := decide (-b ≤ a*d - b*c ∧ a*d-b*c ≤ b)

theorem band_bound {a b : ℤ} {c d : ℕ} (hb : band a b c d) (hp : 0 < b)
    (hd : 0 < d) : |(a:ℝ)/b - (c:ℝ)/d| ≤ 1/d := by
  unfold band at hb
  obtain ⟨hl,hu⟩ := of_decide_eq_true hb
  have hl' : -(b:ℝ) ≤ a*d-b*c := by exact_mod_cast hl
  have hu' : (a:ℝ)*d-b*c ≤ b := by exact_mod_cast hu
  have hp' : (0:ℝ)<b := by exact_mod_cast hp
  rw [abs_le]
  constructor <;> field_simp <;> linarith

end
end Paired.Digits

namespace Paired
open Finset Digits
noncomputable section

def moment (z j m : ℕ) := (m:ℝ) * shellMass z j m
def edge (z k l m h : ℕ) := Digits.integralMark z k l m h

namespace Digits
variable {N j k l H D c : ℕ} {T : Table}

theorem certify_value (hT : Valid T) (hd : big D) (hj : 1 ≤ j) (hj' : j ≤ 17)
    (hN : 7 ≤ N) (hN' : N ≤ 102)
    (hb : band (anchor T N j) (6*scale) c 10000000) :
    |moment (6*D) j (N*D) - (c:ℝ)/10000000| ≤ 0.0000004 := by
  have hh := band_bound hb (by decide) (by decide)
  simp only [Int.cast_mul,Int.cast_ofNat,Nat.cast_ofNat,scale] at hh
  change |(anchor T N j:ℝ)/(6*Q) - (c:ℝ)/10000000| ≤ 1/10000000 at hh
  unfold moment
  refine (abs_sub_le _ _ _).trans ((add_le_add (endpoint hT hd hj hj' hN hN') hh).trans ?_)
  norm_num [error]

theorem certify_mark (hT : Valid T) (hd : big D) (he : D % 2 = 0) (ha : H ≤ 68)
    (hN : H/2+8 ≤ N) (hN' : N ≤ 102) (hk : 2 ≤ k) (hk' : k ≤ 17) (hl : 1 ≤ l)
    (hl' : l ≤ 17) (hb : band (tableMark T k l N H) (72*scale*scale) c 1000000) :
    |edge (6*D) k l (N*D) (cut D H) - (c:ℝ)/1000000| ≤ 0.000007 := by
  have hh := band_bound hb (by decide) (by decide)
  simp only [Int.cast_mul,Int.cast_ofNat,Nat.cast_ofNat,scale] at hh
  change |(tableMark T k l N H:ℝ)/(72*Q*Q) - (c:ℝ)/1000000| ≤ 1/1000000 at hh
  unfold edge
  refine (abs_sub_le _ _ _).trans ((add_le_add
    (finite_mark hT hd he ha hN hN' hk hk' hl hl') hh).trans ?_)
  norm_num [error]
