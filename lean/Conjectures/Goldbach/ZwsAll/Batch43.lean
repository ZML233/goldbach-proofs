import Conjectures.Goldbach.ZwsAll.Batch28
import Conjectures.Goldbach.ZwsAll.Batch16
import Conjectures.Goldbach.ZwsAll.Batch38
import Conjectures.Goldbach.ZwsAll.Batch42
import Conjectures.Goldbach.ZwsAll.Batch29
import Conjectures.Goldbach.ZwsAll.Batch20

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Prime.GlobalMicroMod -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic
open Real Finset
open SpectralChen.Resolvent (prob prob_cons prob_range v g_pos g)
open SpectralChen.Resolvent.Finite.Micro (reference_value primeReference)
variable {N d q t u : ℕ} {z b v₀ : ℝ} {P : List ℕ}

set_option maxHeartbeats 1200000 in
def classes (N : ℕ) := if 3 ∣ N then 2 else 1

set_option maxHeartbeats 1200000 in
theorem local_factor (N : ℕ) (hd : P.Nodup) (ho : ∀ p ∈ P, 3 ≤ p) (ht : 3 ∈ P) :
    classes N * v P ≤ prob N P := by
  induction P with
  | nil => simp at ht
  | cons p P ih =>
    have hP := (List.nodup_cons.mp hd).2
    have hp : ∀ p ∈ P, 3 ≤ p := fun x h => ho _ (List.mem_cons_of_mem _ h)
    have h := prob_range (N:=N) hP hp
    rw [prob_cons hd,v]
    rcases List.mem_cons.mp ht with h₀|h₀
    · subst p
      by_cases h₃ : 3 ∣ N
      · norm_num [classes,g,h₃]
        linarith only [h.1]
      · norm_num [classes,g,h₃]
        linarith only [h.1]
    · have hu := ih hP hp h₀
      have hgp := g_pos (ho p List.mem_cons_self)
      rw [mul_left_comm]
      apply (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hgp.2.le)).trans
      apply mul_le_mul_of_nonneg_right _ (h.2.2.le.trans h.1)
      split
      · exact sub_le_self _ hgp.1.le
      · exact le_rfl

set_option maxHeartbeats 1200000 in
theorem density_factor (N : ℕ) (hz : 3 ≤ z) (hd : P.Nodup)
    (hc : ∀ p, p ∈ P ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z) (hv : v₀ ≤ v P) :
    classes N * v₀ ≤ V N z := by
  have he : prob N P = V N z := by
    have h := reference_value (N:=N) (q:=1) hd hc
    simpa [primeReference,prob] using h
  rw [←he]
  apply (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)).trans
  apply local_factor _ hd (fun p h => ((hc p).mp h).2.1)
  exact (hc _).mpr ⟨by decide,le_rfl,by simpa using hz⟩

set_option maxHeartbeats 1200000 in
private theorem indivisible (hz : 3 ≤ z) (ht : t ∈ rows .first N z) :
    ¬ 2 ∣ N-t ∧ ¬ 3 ∣ N-t ∧ ¬ 3 ∣ t := by
  obtain ⟨hl,hp,_,h53,_,hh⟩ := mem_rows.mp ht
  have hsmall (p : ℕ) (hpr : p.Prime) (hle : p ≤ 3) : ¬ p ∣ N-t := by
    intro h
    have he := hh p (hpr.mem_primeFactors h (by omega))
    exact he.not_ge ((show (p:ℝ) ≤ 3 by exact_mod_cast hle).trans hz)
  exact ⟨hsmall 2 (by decide) (by decide),hsmall 3 (by decide) le_rfl,
    fun h => by have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
                have := h53 rfl
                omega⟩

set_option maxHeartbeats 1200000 in
def addr (N x : ℕ) := if 3 ∣ N then x/3 else x/6

set_option maxHeartbeats 1200000 in
private theorem unique_address {x y : ℕ}
    (hx : ¬ 2 ∣ x) (hx' : ¬ 3 ∣ x) (hy : ¬ 2 ∣ y) (hy' : ¬ 3 ∣ y)
    (hx₃ : ¬3 ∣ d*x) (hy₃ : ¬3 ∣ d*y) (ht : ¬3 ∣ t) (hu : ¬3 ∣ u)
    (hxN : t+d*x=N) (hyN : u+d*y=N) (h : addr N x = addr N y) : x=y := by
  have hxx : x % 6=1 ∨ x % 6=5 := by omega
  have hyy : y % 6=1 ∨ y % 6=5 := by omega
  unfold addr at h
  by_cases h₃ : 3 ∣ N
  · rw [ite_eq_left h₃,ite_eq_left h₃] at h
    omega
  rw [ite_eq_right h₃,ite_eq_right h₃] at h
  have hh : (d*x) % 3 = (d*y) % 3 := by omega
  have hn : ¬3 ∣ d := fun hd => hx₃ (dvd_mul_of_dvd_left hd x)
  rw [Nat.mul_mod, Nat.mul_mod d y] at hh
  have hu' : d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases hu' with hu'|hu' <;> rw [hu'] at hh <;> omega

set_option maxHeartbeats 1200000 in
theorem mod_six_cap (N : ℕ) (hz : 3 ≤ z) (hd : 0 < d) :
    S .first N z d ≤ ((classes N:ℝ)*((N:ℝ)/d/6 + 1))*(log N/4) := by
  let s := (rows .first N z).filter (fun t => d ∣ N-t)
  have ht (t : ℕ) (h : t ∈ s) : ¬ 2 ∣ (N-t)/d ∧ ¬ 3 ∣ (N-t)/d ∧
      ¬ 3 ∣ d*((N-t)/d) ∧ ¬ 3 ∣ t ∧ t+d*((N-t)/d)=N := by
    obtain ⟨hr,hu⟩ := mem_filter.mp h
    have he := Nat.mul_div_cancel' hu
    obtain ⟨h₂,h₃,h₄⟩ := indivisible hz hr
    rw [he]
    exact ⟨fun he' => h₂ (he ▸ dvd_mul_of_dvd_right he' d),
      fun he' => h₃ (he ▸ dvd_mul_of_dvd_right he' d),
      h₃,h₄,Nat.add_sub_of_le (mem_rows.mp hr).1.le⟩
  have hc : s.card ≤ classes N * (N/d/6+1) := by
    rw [←card_range (classes N * (N/d/6+1))]
    refine card_le_card_of_injOn (fun t => addr N ((N-t)/d)) ?_ ?_
    · intro t h
      have hu := Nat.div_le_div_right (Nat.sub_le N t) (c:=d)
      apply mem_range.mpr
      change addr N ((N-t)/d) < classes N * (N/d/6+1)
      unfold classes addr
      split <;> omega
    · intro t h u h' e
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ht t h
      obtain ⟨hu₁,hu₂,hu₃,hu₄,hu₅⟩ := ht u h'
      have he := unique_address h₁ h₂ hu₁ hu₂ h₃ hu₃ h₄ hu₄ h₅ hu₅ e
      rw [he] at h₅
      omega
  have hc' : (s.card:ℝ) ≤ (classes N:ℝ)*((N:ℝ)/d/6+1) := by
    apply (Nat.cast_le.mpr hc).trans
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply add_le_add _ le_rfl
    exact (Nat.cast_div_le (α:=ℝ)).trans (by
      rw [Nat.cast_ofNat]
      exact div_le_div_of_nonneg_right Nat.cast_div_le (by norm_num))
  unfold S
  rw [← sum_filter]
  calc
    _ ≤ ∑ _t ∈ s, log N/4 := sum_le_sum fun t h => weight_first_cap (mem_filter.mp h).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc' (div_nonneg (log_natCast_nonneg _) (by norm_num))

set_option maxHeartbeats 1200000 in
theorem square_mod_six (hn : 4 ≤ N) (hz : 3 ≤ z) (hp : q.Prime)
    (hv : (classes N:ℝ) * v₀ ≤ V N z) (h₀ : 0 < v₀)
    (hb : log N ≤ b) :
    S .first N z (q^2) ≤
      B .first N z * (b/(4*v₀)) / ((q:ℝ)*((q:ℝ)-1)) + 2 * (log N/4) := by
  have hq : 1 < (q:ℝ) := by exact_mod_cast hp.one_lt
  have hq₀ : 0 < (q:ℝ) := by linarith
  have hq₁ : 0 < (q:ℝ)-1 := by linarith
  have hl := log_natCast_nonneg N
  have hc : (classes N:ℝ) ≤ 2 := by unfold classes; split <;> norm_num
  have hh : 0 ≤ b := hl.trans hb
  apply (mod_six_cap N hz (pow_pos hp.pos 2)).trans
  rw [Nat.cast_pow,mul_add,mul_one,add_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_right hc (by positivity))
  apply le_trans _ (div_le_div_of_nonneg_left
    (mul_nonneg (B_pos hn .first z).le (by positivity)) (by positivity)
    (show (q:ℝ)*((q:ℝ)-1) ≤ (q:ℝ)^2 by nlinarith))
  have h' := mul_le_mul hb hv (by positivity) hh
  change _ ≤ ((N:ℝ)*V N z/6) * _ / _
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α:=ℝ) N),h']

end SpectralChen.Intervals.Rows.Quadratic
end
end

/- Chen.Intervals.S03.S03Bounds -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Row
open SpectralChen.Lanes
open SpectralChen.Resolvent.Finite (prec lower vNum vDen inverse_bound ratio)
open SpectralChen.Resolvent.Finite.Micro (segment_ok Table)
open SpectralChen.Intervals.Rows.Ordered.Grid (up_le)
open SpectralChen.Intervals.Rows (V B B_pos)
open SpectralChen.Intervals.Rows.Quadratic (classes density_factor)
open Real SignedReflection.Targets

variable {r : Row} {x d N : ℕ}
set_option maxHeartbeats 1800000 in
def Z (r : Row) := (r.iz:ℝ)/16
set_option maxHeartbeats 1800000 in
def Y (r : Row) := (r.iy:ℝ)/16
set_option maxHeartbeats 1800000 in
def T (r : Row) := (r.cut:ℝ)/32
set_option maxHeartbeats 1800000 in
def base (r : Row) := SpectralChen.Resolvent.v r.plain.primes
set_option maxHeartbeats 1800000 in
def expense (r : Row) := val r.R * (36*val r.root + 1.1*val r.tail)
set_option maxHeartbeats 1800000 in
def refund (r : Row) := (r.m:ℝ)/10000000000

set_option maxHeartbeats 1800000 in
structure Conditions (r : Row) : Prop where
  low : 8400 ≤ r.lo
  high : r.hi ≤ 17200
  start : 40 ≤ r.iz
  stop : r.iz ≤ 69
  exactHi : 25 ∣ r.hi
  pair : 50*(r.iy+r.iz) ≤ r.lo
  cover : r.hi ≤ 25*(r.iz+3*r.iy)
  width : r.j ≤ r.k
  threshold : 200 ≤ r.cut
  inside : r.i ≤ 2*r.cut
  fits : r.k < r.plain.n
  fits' : r.k < r.tagged.n
  root_pos : 0 < lower r.lo 800
  tail_pos : 0 < lower r.cut 32
  plain_ok : r.plain.check = true
  tag_ok : r.tagged.check = true
  balance : r.balance = true

set_option maxHeartbeats 1800000 in
theorem decode (h : r.paid = true) : Conditions r := by
  simp only [paid,shape,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩,u⟩,v⟩,w⟩ := h
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,u,v,w⟩

set_option maxHeartbeats 1800000 in
theorem small_exp (hd : 0 < d) (hh : 0 < lower x d) :
    exp (-((x:ℝ)/d)) ≤ val (smallExp x d) := by
  have h := SpectralChen.Intervals.Rows.Ordered.Grid.up_le (SpectralChen.Lanes.S*prec) (lower x d) hh
  rw [div_le_iff₀ (by positivity)] at h
  rw [val,le_div_iff₀ SpectralChen.Lanes.positive,mul_comm]
  apply inverse_bound hd
  rw [smallExp]
  exact_mod_cast h

set_option maxHeartbeats 1800000 in
theorem Z_eq (r : Row) : r.Z = (r.i:ℝ)/64 := by unfold Z i; push_cast; ring
set_option maxHeartbeats 1800000 in
theorem Y_eq (r : Row) : r.Y = (r.j:ℝ)/64 := by unfold Y j; push_cast; ring
set_option maxHeartbeats 1800000 in
theorem cut_eq (r : Row) : 2*r.cut = min 832 r.j := by
  unfold cut j
  omega

set_option maxHeartbeats 1800000 in
theorem T_eq (r : Row) : r.T = (↑(min 832 r.j):ℝ)/64 := by
  rw [←cut_eq,T,Nat.cast_mul]; push_cast;ring

set_option maxHeartbeats 1800000 in
theorem T_le (r : Row) : r.T ≤ r.Y := by
  rw [r.T_eq,r.Y_eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) (by norm_num)

namespace Conditions
variable (h : Conditions r)
include h

set_option maxHeartbeats 1800000 in
theorem budget :
    val r.D + (units r.full + units r.twice)/2 + r.expense + r.refund ≤ 0.999 := by
  have hb := h.balance
  unfold Row.balance at hb
  have hv := of_decide_eq_true hb
  unfold cost at hv
  have hh : (1000:ℝ)*((10*r.D*SpectralChen.Lanes.S + 5*((r.full:ℝ)+r.twice) + r.R*(360*r.root+11*r.tail))*
    10000000000 + 10*r.m*(SpectralChen.Lanes.S:ℝ)^2) ≤ 999*10*10000000000*(SpectralChen.Lanes.S:ℝ)^2 := by exact_mod_cast hv
  have hs := SpectralChen.Lanes.positive
  unfold expense refund val units
  field_simp
  linarith only [hh]

set_option maxHeartbeats 1800000 in
theorem base_min : 3 ≤ 21 * r.base := (segment_ok h.start h.stop).2.2.2.2

set_option maxHeartbeats 1800000 in
theorem base_pos : 0 < r.base := by linarith only [h.base_min]

set_option maxHeartbeats 1800000 in
theorem expZ : 12 ≤ exp r.Z := (segment_ok h.start h.stop).1

set_option maxHeartbeats 1800000 in
theorem density (N : ℕ) : classes N * r.base ≤ V N (exp r.Z) := by
  obtain ⟨h₁,_,hd,he,_⟩ := segment_ok h.start h.stop
  exact density_factor N (by linarith only [h.expZ]) hd he le_rfl

set_option maxHeartbeats 1800000 in
theorem rate (N : ℕ) : r.base ≤ V N (exp r.Z) := by
  have hh : 1 ≤ (classes N:ℝ) := by unfold classes; split <;> norm_num
  exact (le_mul_of_one_le_left h.base_pos.le hh).trans (h.density N)

set_option maxHeartbeats 1800000 in
theorem price : (r.hi:ℝ)/400/(4*r.base) ≤ val r.R := by
  obtain ⟨_,_,_,hc,_⟩ := segment_ok h.start h.stop
  obtain ⟨hn,hd,he⟩ := ratio (I:=r.plain.primes) (fun p hp => ((hc p).mp hp).2.1)
  have hu := SpectralChen.Intervals.Rows.Ordered.Grid.up_le
    (SpectralChen.Lanes.S*r.hi*vDen r.plain.primes) (1600*vNum r.plain.primes) (by positivity)
  have hs := SpectralChen.Lanes.positive
  rw [base,he,R,val,le_div_iff₀ hs]
  apply le_trans _ hu
  push_cast
  field_simp
  exact le_of_eq (by ring)

omit h in
set_option maxHeartbeats 1800000 in
theorem timing (ha : r.lo/400 ≤ log N) :
    (r.k:ℝ)*(1/(64:ℝ)) ≤ log N/2 := by
  have hh : (r.k:ℝ)*25 ≤ r.lo*2 := by exact_mod_cast Nat.div_mul_le_self (r.lo*2) 25
  linarith only [ha,hh]

set_option maxHeartbeats 1800000 in
theorem root_price (ha : r.lo/400 ≤ log N) (hn : 0 < N) : 1/√N ≤ val r.root := by
  have he := small_exp (by decide : 0 < 800) h.root_pos
  rw [Nat.cast_ofNat] at he
  rw [← exp_log (show 0 < √N by positivity),one_div,←exp_neg,log_sqrt (Nat.cast_nonneg _)]
  exact (exp_le_exp.mpr (by linarith only [ha] : -(log N/2) ≤ -((r.lo:ℝ)/800))).trans he

set_option maxHeartbeats 1800000 in
theorem tail_price : exp (-r.T) ≤ val r.tail := by
  have he := small_exp (by decide : 0 < 32) h.tail_pos
  rw [Nat.cast_ofNat] at he
  exact he

end Conditions

end SignedReflection.Reciprocal.Micro.Row
end
end

/- Chen.Intervals.S03.S03Reading -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Row
open SpectralChen.Lanes
open SpectralChen.Resolvent.Finite.Micro (plain_reading marked_reading Table)
open SpectralChen.Intervals.Rows (V B B_pos band outer)
open SpectralChen.Intervals.Rows.Quadratic (starred activeBand unmarked_all marked_total
  square_mod_six marked_le_star bound_active_card)
open SpectralChen.Resolvent.Finite.Corrections (inactive_square)
open Real Finset SignedReflection.Targets
variable {r : Row} {N q b l : ℕ} {y : ℝ}

set_option maxHeartbeats 1700000 in
structure Scene (r : Row) (N : ℕ) : Prop extends Conditions r where
  hn : 4 ≤ N
  he : Even N
  ha : r.lo/400 ≤ log N
  hb : log N ≤ r.hi/400

namespace Scene
variable (h : Scene r N)
include h

set_option maxHeartbeats 1700000 in
theorem log_bounds : 21 ≤ log N ∧ log N ≤ 43 := by
  have hv : (8400:ℝ) ≤ r.lo := by exact_mod_cast h.low
  have ht : (r.hi:ℝ) ≤ 17200 := by exact_mod_cast h.high
  constructor <;> linarith only [hv,ht,h.ha,h.hb]

set_option maxHeartbeats 1700000 in
theorem minimum (G : GRH) :
    B .first N (exp r.Z) * (1-val r.D) ≤
      SpectralChen.Intervals.Rows.S .first N (exp r.Z) 1 + (√N+56)*(log N/4) := by
  have hi := plain_reading G h.hn h.he h.log_bounds.1 h.log_bounds.2 h.start h.stop
    h.exactHi h.hb h.plain_ok (Conditions.timing h.ha)
  change B .first N (exp r.Z) *
    (1-(view r.plain.n 1.001 r.plain.initial r.k).2) ≤ starred N (exp r.Z) 1 at hi
  rw [view_at _ _ h.fits] at hi
  rw [D,fetch_lane]
  exact le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (min_le_right _ _) _) (B_pos h.hn _ _).le)
    (hi.trans (unmarked_all (by have := h.hn;omega)))

set_option maxHeartbeats 1700000 in
theorem tagged_at (G : GRH) (hp : b.Prime) (hz : exp r.Z < (b:ℝ)) (hQ : q=b ∨ q=b^2)
    (hc : N.Coprime q) (ht : log q ≤ l*(1/(64:ℝ))) (hle : l ≤ r.k) :
    starred N (exp r.Z) q ≤ B .first N (exp r.Z) * val (Fine.read r.X r.k l) / q.totient := by
  have ht' : (↑(r.k-l:ℕ):ℝ)*(1/(64:ℝ)) ≤ log N/2-log q := by
    rw [Nat.cast_sub hle]
    linarith only [ht,Conditions.timing h.ha]
  have hi := marked_reading G h.hn h.he h.log_bounds.1 h.log_bounds.2 h.start h.stop h.exactHi
    h.hb hp hz hQ hc h.tag_ok ht'
  change starred N (exp r.Z) q ≤ B .first N (exp r.Z) *
    (1+(view r.tagged.n 1.001 r.tagged.initial (r.k-l)).1)/q.totient at hi
  rw [view_at _ _ ((Nat.sub_le _ _).trans_lt h.fits')] at hi
  rw [Fine.val_read,fetch_lane]
  exact hi

set_option maxHeartbeats 1700000 in
theorem inside' : 96 ≤ r.i ∧ r.i ≤ min 832 r.j := by
  constructor
  · unfold i; have := h.start; omega
  · rw [←cut_eq]; exact h.inside

set_option maxHeartbeats 1700000 in
theorem fee_mono : Monotone (fun l => val (Fine.read r.X r.k l)) := by
  intro x y hxy
  have hh := (Table.antitone h.tag_ok (by norm_num : (0:ℝ) ≤ 1.001)
    (Nat.sub_le_sub_left hxy r.k)).1
  rw [view_at _ _ ((Nat.sub_le _ y).trans_lt h.fits'),
    view_at _ _ ((Nat.sub_le _ x).trans_lt h.fits')] at hh
  simp only [Fine.val_read,fetch_lane]
  exact add_le_add le_rfl hh

set_option maxHeartbeats 1700000 in
theorem pr (G : GRH) :
    (∑ q ∈ band N (exp r.Z) (exp r.Y), SpectralChen.Intervals.Rows.S .first N (exp r.Z) q) ≤
      B .first N (exp r.Z) * units r.full + (exp r.Y+1)*((exp r.Z+1)*(log N/4)) := by
  apply (marked_total N (exp_pos _).le (exp_pos _).le).trans
  apply add_le_add _ le_rfl
  have hs : ∀ q ∈ activeBand N (exp r.Z) (exp r.Y), q.Prime ∧
      exp ((r.i:ℝ)/64) < (q:ℝ) ∧ (q:ℝ) ≤ exp ((r.j:ℝ)/64) := by
    intro q hq
    obtain ⟨hh,hu⟩ := mem_filter.mp (mem_filter.mp hq).1
    obtain ⟨_,hp,hl⟩ := mem_filter.mp hh
    rw [←Z_eq,←Y_eq];exact ⟨hp,hl,hu⟩
  have hv := Fine.pr_total G h.inside'.1 h.inside'.2 hs h.fee_mono
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (B_pos h.hn .first (exp r.Z)).le)
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  obtain ⟨hp,hz,hy⟩ := hs q hq
  have hc := (hp.coprime_iff_not_dvd.mpr (mem_filter.mp hq).2).symm
  have hq' : shift 64 q ≤ r.j := (shift_le (by decide : 0 < 64) hp.pos).mpr
    (by rw [Nat.cast_ofNat];exact hy)
  rw [←Z_eq] at hz
  have hh := h.tagged_at G hp hz (Or.inl rfl) hc
    (by rw [←show (↑(64:ℕ):ℝ)=64 by norm_num];exact shift_time (by decide) _) (hq'.trans h.width)
  rw [Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one] at hh
  rw [←mul_div_assoc]
  exact hh

set_option maxHeartbeats 1700000 in
theorem sq (G : GRH) (hq : q ∈ activeBand N (exp r.Z) y) :
    SpectralChen.Intervals.Rows.S .first N (exp r.Z) (q^2) ≤
    B .first N (exp r.Z)*val (Fine.sqRead r.X r.k r.R (shift 64 q)) /
      ((q:ℝ)*((q:ℝ)-1)) + (exp r.Z+1)*(log N/4) := by
  obtain ⟨hm,hc⟩ := mem_filter.mp hq
  obtain ⟨_,hp,hz⟩ := mem_filter.mp (mem_filter.mp hm).1
  have hv := h.toConditions.expZ
  have hb := (B_pos h.hn .first (exp r.Z)).le
  have hd : 0 ≤ (q:ℝ)*((q:ℝ)-1) := mul_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.mpr (by exact_mod_cast hp.one_lt.le))
  have ht := square_mod_six h.hn (by linarith only [hv]) hp (h.toConditions.density N)
    h.toConditions.base_pos h.hb
  have he := ht.trans (add_le_add
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.toConditions.price hb) hd)
    (mul_le_mul_of_nonneg_right (by linarith only [hv] : (2:ℝ) ≤ exp r.Z+1)
      (div_nonneg (log_natCast_nonneg _) (by norm_num))))
  unfold Fine.sqRead
  split
  · rename_i hk
    have hc' := ((hp.coprime_iff_not_dvd.mpr hc).symm.pow_right 2)
    have ht' := h.tagged_at G hp hz (Or.inr rfl) hc' (by
      have hh := shift_time (by decide : 0 < 64) q
      rw [Nat.cast_ofNat] at hh
      rw [Nat.cast_pow,log_pow,Nat.cast_mul,Nat.cast_ofNat]
      linarith only [hh]) hk
    rw [show (2:ℕ)=1+1 by decide,Nat.totient_prime_pow_succ hp,pow_one,
      Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_one] at ht'
    rcases le_total (Fine.read r.X r.k (2 * shift 64 q)) r.R with h₁|h₁
    · rw [min_eq_left h₁]
      apply (marked_le_star N _ _).trans
      exact add_le_add ht' (mul_le_mul_of_nonneg_right
        (by push_cast; exact add_le_add (Nat.floor_le (exp_pos _).le) le_rfl)
        (div_nonneg (log_natCast_nonneg _) (by norm_num)))
    rw [min_eq_right h₁]
    exact he
  exact he

end Scene

end SignedReflection.Reciprocal.Micro.Row
end
end

/- Chen.Intervals.S03.S03Debit -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Row
open SpectralChen.Lanes
open SpectralChen.Intervals.Rows (V B B_pos band outer debit)
open SpectralChen.Intervals.Rows.Quadratic (activeBand bound_active_card)
open SpectralChen.Resolvent.Finite.Corrections (inactive_square half_debit)
open SpectralChen.Resolvent.Finite.Middle (outside inner_price)
open Real Finset SignedReflection.Targets
variable {r : Row} {N : ℕ}
namespace Scene
variable (h : Scene r N)
include h

set_option maxHeartbeats 2000000 in
theorem square_sum (G : GRH) :
    (∑ q ∈ band N (exp r.Z) (exp r.T), SpectralChen.Intervals.Rows.S .first N (exp r.Z) (q^2)) ≤
      B .first N (exp r.Z)*units r.twice + (exp r.T+1)*((exp r.Z+1)*(log N/4)) := by
  have he : ∑ q ∈ band N (exp r.Z) (exp r.T), SpectralChen.Intervals.Rows.S .first N (exp r.Z) (q^2) =
      ∑ q ∈ activeBand N (exp r.Z) (exp r.T), SpectralChen.Intervals.Rows.S .first N (exp r.Z) (q^2) := by
    unfold activeBand
    rw [sum_filter]
    apply sum_congr rfl
    intro q hq
    split
    · rfl
    · exact inactive_square hq (by tauto)
  rw [he]
  apply le_trans (sum_le_sum (fun q hq => h.sq G hq))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_right (bound_active_card _ _ (exp_pos _).le)
    (mul_nonneg (by positivity) (div_nonneg (log_natCast_nonneg _) (by norm_num))))
  have hs : ∀ q ∈ activeBand N (exp r.Z) (exp r.T), q.Prime ∧
      exp ((r.i:ℝ)/64) < (q:ℝ) ∧ (q:ℝ) ≤ exp ((↑(min 832 r.j):ℝ)/64) := by
    intro q hq
    obtain ⟨hh,hu⟩ := mem_filter.mp (mem_filter.mp hq).1
    obtain ⟨_,hp,hl⟩ := mem_filter.mp hh
    rw [←Z_eq,←T_eq]
    exact ⟨hp,hl,hu⟩
  have hh := Fine.sq_total (X:=r.X) (k:=r.k) (R:=r.R) h.inside'.1 h.inside'.2 hs
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (B_pos h.hn .first (exp r.Z)).le)
  simp only [mul_sum,←mul_div_assoc]
  exact le_rfl

set_option maxHeartbeats 2000000 in
theorem lengths : r.Z ≤ r.T ∧ r.Y + r.Z ≤ log N / 2 ∧ 0 ≤ r.Z := by
  have hp : (50:ℝ)*(r.iy+r.iz) ≤ r.lo := by exact_mod_cast h.pair
  refine ⟨?_,?_,by unfold Z; positivity⟩
  · rw [Z_eq,T_eq]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h.inside'.2) (by norm_num)
  · unfold Z Y;linarith only [hp,h.ha]

set_option maxHeartbeats 2000000 in
theorem endpoints :
    (√N+56)*(log N/4) + (exp r.Y+1)*((exp r.Z+1)*(log N/4)) ≤
        B .first N (exp r.Z) * (val r.R * (36*val r.root)) := by
  have h0 : 0 < N := by have := h.hn;omega
  have hN : 0 < (N:ℝ) := by positivity
  have hL := log_natCast_nonneg N
  have hS : 0 < √N := by positivity
  have hs : 56 ≤ √N := by
    rw [←log_le_log_iff (by norm_num) hS,log_sqrt hN.le]
    have hu := pow_le_pow_left₀ (by norm_num) (show 2 ≤ exp 1 by linarith only [exp_one_gt_d9]) 6
    rw [←exp_nat_mul] at hu
    norm_num at hu
    have hh : log 56 ≤ 6 := (log_le_iff_le_exp (by norm_num)).mpr (by linarith)
    linarith only [hh,h.log_bounds.1]
  have hz := h.toConditions.expZ
  have hy := exp_le_exp.mpr (h.lengths.1.trans r.T_le)
  have hprod : exp r.Y * exp r.Z ≤ √N := by
    rw [←exp_add,←log_le_log_iff (by positivity) hS,log_exp,log_sqrt hN.le]
    exact h.lengths.2.1
  have hc : (exp r.Y+1)*(exp r.Z+1) ≤ 4*√N := by
    have ht := mul_le_mul (show exp r.Y + 1 ≤ 2*exp r.Y by linarith)
      (show exp r.Z+1 ≤ 2*exp r.Z by linarith) (by positivity) (by positivity)
    linarith only [ht,hprod]
  have hv : r.base ≤ V N (exp r.Z) := h.toConditions.rate _
  have hv' := h.toConditions.base_pos
  have hcoef : log N ≤ 4*V N (exp r.Z)*val r.R := by
    have h₁ := h.toConditions.price
    rw [div_le_iff₀ (by positivity)] at h₁
    linarith only [h.hb,h₁,mul_le_mul_of_nonneg_left hv (val_nonneg r.R)]
  have hu := h.toConditions.root_price h.ha h0
  rw [div_le_iff₀ hS] at hu
  have hu' := mul_le_mul_of_nonneg_left hu hS.le
  rw [←mul_assoc, mul_comm (√N) (val _),mul_assoc,mul_self_sqrt hN.le,mul_one] at hu'
  have h_aux := mul_le_mul hcoef hu' hS.le (hL.trans hcoef)
  change _ ≤ ((N:ℝ)*V N (exp r.Z)/6) * _
  linarith only [h_aux,mul_le_mul_of_nonneg_right hs hL,mul_le_mul_of_nonneg_right hc hL]

set_option maxHeartbeats 2000000 in
theorem tail :
    1.5 * (r.hi/400) / r.base * (0.18 * exp (-r.T)) ≤ val r.R * (1.1*val r.tail) := by
  have hv := h.toConditions.base_pos
  have hh : 1.5 * (r.hi/400) / r.base ≤ 6*val r.R := by
    have he := h.toConditions.price
    rw [div_le_iff₀ (by positivity)] at he
    rw [div_le_iff₀ hv]
    linarith only [he]
  have hm := mul_le_mul hh (mul_le_mul_of_nonneg_left h.toConditions.tail_price
    (by norm_num : (0:ℝ) ≤ 0.18)) (by positivity) (mul_nonneg (by norm_num) (val_nonneg _))
  linarith only [hm,mul_nonneg (val_nonneg r.R) (val_nonneg r.tail)]

set_option maxHeartbeats 2000000 in
theorem cost_bound (G : GRH) :
    debit .first N (exp r.Z) (exp r.Y) + (√N+56)*(log N/4) ≤
    B .first N (exp r.Z)*((units r.full + units r.twice)/2 + r.expense) := by
  have hD := half_debit N (exp_le_exp.mpr h.lengths.1) (exp_le_exp.mpr r.T_le)
  have hpr := h.pr G
  have hsq := h.square_sum G
  have hT : r.T ≤ r.hi/400 := by
    linarith only [r.T_le,h.lengths.2.1,h.lengths.2.2,h.log_bounds.1,h.hb]
  have hf := inner_price G h.threshold rfl hT
  have hV := h.toConditions.rate N
  have h_aux := SpectralChen.Resolvent.Finite.Middle.outside h.hn h.hb hf (by positivity) h.toConditions.base_pos hV
  have hcost := h_aux.trans (mul_le_mul_of_nonneg_left h.tail (B_pos h.hn _ _).le)
  have htail := mul_le_mul_of_nonneg_right (add_le_add (exp_le_exp.mpr r.T_le) (le_refl 1))
    (mul_nonneg (by positivity : 0 ≤ exp r.Z + 1) (div_nonneg (log_natCast_nonneg N)
      (by norm_num : (0:ℝ) ≤ 4)))
  unfold expense
  unfold T at hD hsq htail
  linarith only [h.endpoints,htail,hpr,hsq,hD,hcost]

end Scene

end SignedReflection.Reciprocal.Micro.Row
end
end

/- SpectralChen.Reflection.GlobalOrderedEarlyMark -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Early
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SignedReflection.Targets Real Finset
open SpectralChen.Resolvent.Finite.Micro (Uniform weights)
open scoped Classical
variable {N q b : ℕ} {z c : ℝ} {J I : List ℕ}

set_option maxHeartbeats 2400000 in
structure Premise (N : ℕ) : Prop where
  hn : 4 ≤ N
  even : Even N
  hl : 14 ≤ log N
  hu : log N ≤ 21

set_option maxHeartbeats 2400000 in
theorem Premise.pos (h : Premise N) : 0 < N := (by decide : 0 < 4).trans_le h.hn

set_option maxHeartbeats 2400000 in
theorem Premise.root (h : Premise N) : 1090 ≤ √N := by
  have ht := log_bound (a:=14) (b:=2) (x:=1090) (by decide) (by decide) (by decide +kernel)
  norm_num at ht
  have := h.pos
  rw [← log_le_log_iff (by norm_num) (by positivity),log_sqrt (Nat.cast_nonneg _)]
  linarith only [h.hl,ht]

set_option maxHeartbeats 2400000 in
theorem Premise.main (h : Premise N) (G : GRH) :
    B .first N Z * (1-rate 1 P 0.558 (√N)) ≤ starred N Z 1 := by
  have u := plain G h.hl h.hu Z_bounds.2 h.pos
  have hr := reading h.pos Nat.one_pos (List.Subset.refl P) (by simp) nodup
    (by norm_num [P]; linarith only [h.root]) u
  rw [←equal h.even (Nat.coprime_one_right _) (dvd_refl _),probP,Nat.totient_one,
    Nat.cast_one,div_one] at hr
  have hv := mul_le_mul_of_nonneg_right (density N) (rate_pos (I:=P) u)
  rw [←vP] at hv
  unfold B
  linarith only [(abs_le.mp hr).1,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) N)]

set_option maxHeartbeats 2400000 in
def price (q : ℕ) (I : List ℕ) (R : ℝ) :=
    v I / (5/16) * (1/(q.totient:ℝ)+rate q I (-0.205) R)

set_option maxHeartbeats 2400000 in
theorem Premise.hit (h : Premise N) (G : GRH)
    (hp : b.Prime) (hb : 11 ≤ b) (he : q=b ∨ q=b^2)
    (hi : P = J ++ I) (hm : ((q*I.prod:ℕ):ℝ) ≤ √N) :
    S .first N Z q ≤ B .first N Z * price q I (√N) := by
  have hq : 0 < q := by rcases he with rfl|rfl <;> positivity
  have hsub : I ⊆ P := by rw [hi]; exact List.subset_append_right _ _
  have hd := nodup
  have ho := odd
  rw [hi] at hd ho
  have hid := (List.nodup_append.mp hd).2.1
  have hv := (prob_range (N:=N) hid (fun p hp => odd p (hsub hp))).2.2
  by_cases hc : N.Coprime q
  · have hu := marked G h.hl h.hu Z_bounds.2 hp hb he hc
    have hs : ∀ p ∈ P, q.Coprime p := by
      intro p h'
      have hx := (cover p).mp h'
      have ht : p < b := by exact_mod_cast hx.2.2.trans_lt (Z_bounds.2.trans_le (show 11 ≤ (b:ℝ) by exact_mod_cast hb))
      have h' := hp.coprime_iff_not_dvd.mpr
        (show ¬b ∣ p from fun hh => ht.not_ge (Nat.le_of_dvd hx.1.pos hh))
      rcases he with he|he <;> rw [he]
      · exact h'
      exact h'.pow_left 2
    have hh := reading h.pos hq hsub hs hid hm hu
    apply (marked_short N q (by linarith only [Z_bounds.2] : Z ≤ 53)).trans
    rw [equal h.even hc (show b ∣ q by rcases he with rfl|rfl; exact dvd_refl _; exact dvd_pow_self _ (by decide))]
    apply (mono hsub).trans
    refine (sub_le_iff_le_add'.mp (abs_le.mp hh).2).trans ?_
    have ht := prob_prefix (N:=N) hd ho
    rw [← hi,probP,vP] at ht
    have hvel := mul_le_mul_of_nonneg_right (density N)
      (mul_nonneg hv.le (rate_pos (I:=I) hu))
    have hφ : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
    unfold B price
    field_simp
    linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) N),
      mul_le_mul_of_nonneg_left hvel (show 0 ≤ (N:ℝ)*q.totient by positivity),ht,
      mul_le_mul_of_nonneg_left hvel hφ.le]
  have hn : S .first N Z q = 0 := by
    apply sum_eq_zero
    intro t ht
    apply ite_eq_right
    intro hq'
    have ht' := mem_rows.mp ht
    have hn' : (N-t).Coprime N := by
      exact (Nat.coprime_self_sub_left ht'.1.le).mpr ht'.2.2.1
    exact hc (hn'.of_dvd_left hq').symm
  rw [hn]
  apply mul_nonneg (B_pos h.hn .first Z).le
  have hh : 1 ≤ log q := by
    have h₁ : b ≤ q := by
      rcases he with he|he <;> rw [he]
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ hp.pos
    rw [←exp_le_exp,exp_log (by positivity)]
    have : (11:ℝ) ≤ q := by exact_mod_cast hb.trans h₁
    linarith only [this,exp_one_lt_d9]
  have hh' : 0 ≤ eta*(log q + log I.prod/2)+ -0.205 := by
    unfold eta
    linarith only [hh,log_natCast_nonneg I.prod]
  unfold price rate
  positivity

end SpectralChen.Resolvent.Finite.Early
end
end

/- SpectralChen.Reflection.GlobalOrderedEarlyStage -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Early
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SignedReflection.Targets Real Finset
open SpectralChen.Resolvent.Finite.Micro (Uniform weights)
open scoped Classical
variable {N q b : ℕ} {z c : ℝ} {J I : List ℕ}

open SpectralChen.Intervals.Rows.Ordered.Grid (up up_le)
variable {r φ x y d e : ℕ}

set_option maxHeartbeats 2400000 in
def spectral (r x y : ℕ) := up (6 * (50*(2*x+y) - 791300000000)) (386*r)
set_option maxHeartbeats 2400000 in
def offer (r φ x y d e : ℕ) := up (d*(up U φ + e*spectral r x y)) 5
set_option maxHeartbeats 2400000 in
def menu (r q φ x : ℕ) :=
    let a := offer r φ x 0 16 1
    let b := if q*3 ≤ r then min a (offer r φ x 10986122887 8 2) else a
    let c := if q*15 ≤ r then min b (offer r φ x 27080502012 6 4) else b
    if q*105 ≤ r then min c (offer r φ x 46539603502 5 8) else c

set_option maxHeartbeats 2400000 in
theorem scale_nonneg (x : ℕ) : 0 ≤ scale x := by unfold scale; positivity
set_option maxHeartbeats 2400000 in
theorem scale_add (x y : ℕ) : scale (x+y) = scale x + scale y := by
  rw [scale,Nat.cast_add,add_div]; rfl
set_option maxHeartbeats 2400000 in
theorem scale_min (x y : ℕ) : scale (min x y) = min (scale x) (scale y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h,min_eq_left (show scale x ≤ scale y from
      div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))]
  rw [min_eq_right h,min_eq_right (show scale y ≤ scale x from
    div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))]

set_option maxHeartbeats 2400000 in
theorem spec_bound (hr : 0 < r) (hR : (r:ℝ) ≤ √N)
    (hx : log q ≤ scale x) (hy : log I.prod ≤ scale y) :
    6/√N * (eta*(log q+log I.prod/2) + -0.205) ≤ scale (spectral r x y) := by
  have hR' := (Nat.cast_pos.mpr hr : 0 < (r:ℝ)).trans_le hR
  rw [div_mul_eq_mul_div,div_le_iff₀ hR']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hR (scale_nonneg _))
  have hsub : (50:ℝ)*(2*x+y)-791300000000 ≤ (↑(50*(2*x+y)-791300000000:ℕ):ℝ) := by
    have h : 50*(2*x+y) ≤ 50*(2*x+y)-791300000000+791300000000 := by omega
    replace h := (Nat.cast_le (α:=ℝ)).mpr h
    push_cast at h
    linarith only [h]
  have hu := up_le (6 * (50*(2*x+y) - 791300000000)) (386*r) (by positivity)
  rw [div_le_iff₀ (by positivity)] at hu
  push_cast at hu
  unfold scale U at hx hy ⊢
  unfold eta spectral
  linarith only [hu,hsub,hx,hy]

set_option maxHeartbeats 2400000 in
theorem price_bound (hr : 0 < r) (hR : (r:ℝ) ≤ √N)
    (hx : log q ≤ scale x) (hy : log I.prod ≤ scale y)
    (hd : v I = (d:ℝ)/16) (he : (2:ℝ)^I.length = e)
    (hφ : φ = q.totient) (hq : 0 < q) :
    price q I (√N) ≤ scale (offer r φ x y d e) := by
  subst φ
  have ht := Nat.totient_pos.mpr hq
  have hi : 1/(q.totient:ℝ) ≤ scale (up U q.totient) := by
    have := up_le U q.totient ht
    rw [scale,le_div_iff₀ (by unfold U; positivity)]
    rw [div_mul_eq_mul_div,one_mul]
    exact this
  have hs := spec_bound hr hR hx hy
  rw [price,rate,hd,he]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add hi
    (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg e))) (by positivity)) ?_
  have hu := up_le (d*(up U q.totient + e*spectral r x y)) 5 (by decide)
  push_cast at hu
  unfold scale offer
  rw [le_div_iff₀ (by unfold U; positivity)]
  refine le_trans ?_ hu
  have : 0 < (U:ℝ) := by unfold U; positivity
  apply le_of_eq
  field_simp

end SpectralChen.Resolvent.Finite.Early

noncomputable section
namespace SpectralChen.Resolvent.Finite.Early
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SignedReflection.Targets Real Finset
open SpectralChen.Resolvent.Finite.Micro (Uniform weights)
open scoped Classical
variable {N q b : ℕ} {z c : ℝ} {J I : List ℕ}

open SpectralChen.Intervals.Rows.Ordered.Grid (up up_le)
variable {r φ x y d e p : ℕ}

set_option maxHeartbeats 2400000 in
theorem Premise.menu_le (h : Premise N) (G : GRH)
    (hp : p.Prime) (hb : 11 ≤ p) (he : q=p ∨ q=p^2)
    (hr : 0 < r) (hR : (r:ℝ) ≤ √N) (hq : q ≤ r) (hx : log q ≤ scale x)
    (hφ : φ = q.totient) :
    S .first N Z q ≤ B .first N Z * scale (menu r q φ x) := by
  have hpos : 0 < q := by rcases he with rfl|rfl <;> positivity
  have apply_offer (I J : List ℕ) (y d e : ℕ) (hi : P=J++I)
      (hv : v I = (d:ℝ)/16) (he' : (2:ℝ)^I.length = e)
      (hy : log I.prod ≤ scale y) (hm : q*I.prod ≤ r) :
      S .first N Z q ≤ B .first N Z * scale (offer r φ x y d e) :=
    (h.hit G hp hb he hi ((Nat.cast_le.mpr hm).trans hR)).trans
      (mul_le_mul_of_nonneg_left (price_bound hr hR hx hy hv he' hφ hpos)
        (B_pos h.hn .first Z).le)
  have choose (a y d e t : ℕ) (ha : S .first N Z q ≤ B .first N Z * scale a)
      (hb : q*t ≤ r → S .first N Z q ≤ B .first N Z * scale (offer r φ x y d e)) :
      S .first N Z q ≤ B .first N Z *
      scale (if q*t ≤ r then min a (offer r φ x y d e) else a) := by
    split
    · rename_i hh
      rcases min_choice a (offer r φ x y d e) with hl|hl
      · rwa [hl]
      rw [hl]
      exact hb hh
    exact ha
  unfold menu
  apply choose
  · apply choose
    · apply choose
      · exact apply_offer [] P _ _ _ rfl (by norm_num [v]) (by norm_num)
          (by norm_num [scale]) (by simpa)
      · intro ht
        exact apply_offer [3] [7,5] _ _ _ rfl (by norm_num [P,v,g]) (by norm_num [P])
          (log_bound (x:=3) (a:=10986122887) (b:=U) (by decide) (by decide) (by decide +kernel)) ht
    · intro ht
      exact apply_offer [5,3] [7] _ _ _ rfl (by norm_num [P,v,g]) (by norm_num [P])
        (log_bound (x:=15) (a:=27080502012) (b:=U) (by decide) (by decide) (by decide +kernel)) ht
  · intro ht
    exact apply_offer P [] _ _ _ rfl (by norm_num [P,v,g]) (by norm_num [P])
      (log_bound (x:=105) (a:=46539603502) (b:=U) (by decide) (by decide) (by decide +kernel)) ht

set_option maxHeartbeats 2400000 in
def cut (a φ : ℕ) := up (U*a) (20*φ)
set_option maxHeartbeats 2400000 in
def squareFee (a r p : ℕ) :=
    let φ := p*(p-1)
    let C := cut a φ
    if p^2 ≤ r then min C (menu r (p^2) φ (2*l p)) else C

set_option maxHeartbeats 2400000 in
theorem Premise.prime_hit (h : Premise N) (G : GRH)
    (hp : p.Prime) (hb : 11 ≤ p) (ht : p ∈ basis)
    (hr : 0 < r) (hR : (r:ℝ) ≤ √N) (hq : p ≤ r) :
    S .first N Z p ≤ B .first N Z * scale (menu r p (p-1) (l p)) :=
  h.menu_le G hp hb (.inl rfl) hr hR hq (upper hp ht) (Nat.totient_prime hp).symm

set_option maxHeartbeats 2400000 in
theorem Premise.square_hit (h : Premise N) (G : GRH)
    (hp : p.Prime) (hb : 11 ≤ p) (ht : p ∈ basis)
    (hr : 0 < r) (hR : (r:ℝ) ≤ √N) (ha : log N ≤ (b:ℝ)/16) :
    S .first N Z (p^2) ≤ B .first N Z * scale (squareFee b r p) + 2*(log N/4) := by
  have hz : 3 ≤ Z := by linarith only [Z_bounds.1]
  have hV := density_factor N hz nodup cover vP.ge
  have hc : S .first N Z (p^2) ≤ B .first N Z * scale (cut b (p*(p-1))) + 2*(log N/4) := by
    apply (square_mod_six h.hn hz hp hV (by norm_num) ha).trans
    rw [mul_div_assoc]
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (B_pos h.hn .first Z).le
    have hu := up_le (U*b) (20*(p*(p-1))) (Nat.mul_pos (by decide) (Nat.mul_pos hp.pos (by omega)))
    rw [scale,cut,le_div_iff₀ (by unfold U; positivity)]
    apply le_trans _ hu
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_one,Nat.cast_ofNat]
    have h₀ : 0 < (p:ℝ) := by positivity
    have h₁ : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
    exact le_of_eq (by field_simp; ring)
  unfold squareFee
  dsimp only
  split
  · rename_i he
    rcases min_choice (cut b (p*(p-1))) (menu r (p^2) (p*(p-1)) (2*l p)) with hm|hm
    · rwa [hm]
    rw [hm]
    apply le_add_of_le_of_nonneg _ (mul_nonneg (by norm_num) (div_nonneg (log_natCast_nonneg N) (by norm_num)))
    refine h.menu_le G hp hb (.inr rfl) hr hR he ?_ ?_
    · rw [Nat.cast_pow,log_pow,scale,Nat.cast_mul]
      have := upper hp ht
      unfold scale at this
      push_cast
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left this (by norm_num)
    rw [Nat.totient_prime_pow_succ hp 1,pow_one]
  exact hc

end SpectralChen.Resolvent.Finite.Early

noncomputable section
namespace SpectralChen.Resolvent.Finite.Early
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SignedReflection.Targets Real Finset
open SpectralChen.Resolvent.Finite.Micro (Uniform weights)
open scoped Classical
variable {N : ℕ}

open SpectralChen.Intervals.Rows.Ordered.Grid (up up_le)
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
structure Row where
  a : ℕ
  iy : ℕ
  r : ℕ
  H : ℕ
  y : ℕ
  t : ℕ
  c : ℕ
  o : ℕ
  x : ℕ

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
def Row.b (w : Row) := w.a+1
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
def Row.A (w : Row) := up (56*U) w.r
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
def Row.tail (w : Row) := if 1500 < w.H then up (U*w.b) 30000 else 0
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
def Row.powers (w : Row) := up (U*(3*w.c+55)*w.b*3) (10*w.r*w.r)
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
def Row.first (w : Row) (p : ℕ) :=
  if p ≤ w.y then menu w.r p (p-1) (l p) else 0
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
def Row.second (w : Row) (p : ℕ) :=
  squareFee w.b w.r p * (if p ≤ w.y then 1 else 2)
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
def Row.pi (w : Row) := (basis.filter (fun p => p ≤ w.H)).length + 4 + (w.H-1500)
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
def Row.expLo (a : ℕ) := squares 72 (prec - a*(2^83))
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
def Row.valid (w : Row) := decide (
    224 ≤ w.a ∧ w.b ≤ 336 ∧ 0 < w.r ∧ 11 ≤ w.y ∧ w.y ≤ w.r ∧ w.y ≤ 1500 ∧
    w.r*prec ≤ lower w.a 32 ∧ prec < (w.H+1)*Row.expLo w.b ∧
    w.y*prec ≤ lower (2*w.iy) 32 ∧ prec < (w.y+1)*Row.expLo (2*w.iy) ∧
    w.b ≤ 3*w.iy ∧ 2*w.iy ≤ 4000 ∧ w.c=w.pi ∧ w.o=(basis.map w.first).sum ∧ w.x=(basis.map w.second).sum ∧
    2*(w.A + w.powers + w.tail + w.t + 40000000) + w.o + w.x ≤ 2*U)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
structure Tested (w : Row) : Prop where
  ha : 224 ≤ w.a
  hb : w.b ≤ 336
  hr : 0 < w.r
  hy : 11 ≤ w.y
  hyr : w.y ≤ w.r
  hym : w.y ≤ 1500
  hl : w.r*prec ≤ lower w.a 32
  hu : prec < (w.H+1)*Row.expLo w.b
  hyl : w.y*prec ≤ lower (2*w.iy) 32
  hyu : prec < (w.y+1)*Row.expLo (2*w.iy)
  h3 : w.b ≤ 3*w.iy
  hmax : 2*w.iy ≤ 4000
  hc : w.c = w.pi
  ho : w.o = (basis.map w.first).sum
  hx : w.x = (basis.map w.second).sum
  total : 2*(w.A + w.powers + w.tail + w.t + 40000000) + w.o + w.x ≤ 2*U

variable {w : Row}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
theorem tested (h : w.valid = true) : Tested w := by
  rw [Row.valid,decide_eq_true_eq] at h
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p⟩ := h
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
lemma exp_upper {i j : ℕ} (hi : i ≤ 4000) (h : prec < (j+1)*Row.expLo i) :
    exp (i/32) < (j:ℝ)+1 := by
  let z := -((i:ℝ)/(32*2^72))
  have hp : 0 < (prec:ℝ) := prec_pos
  have he : (↑(prec - i*(2^83):ℕ):ℝ) ≤ prec * exp z := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp z) hp.le)
    rw [Nat.cast_sub (by unfold prec;omega)]
    unfold prec z
    push_cast
    exact le_of_eq (by ring)
  have hh := squares_le 72 he
  rw [show z*2^72 = -(i/32:ℝ) by unfold z; ring,exp_neg] at hh
  have ht : (prec:ℝ) < ((j:ℝ)+1)*Row.expLo i := by exact_mod_cast h
  apply lt_of_mul_lt_mul_left _ hp.le
  field_simp at hh
  unfold Row.expLo at ht
  linarith only [mul_lt_mul_of_pos_right ht (exp_pos (i/32:ℝ)),
     mul_le_mul_of_nonneg_left hh (show 0 ≤ (j:ℝ)+1 by positivity)]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
structure InRow (N : ℕ) (w : Row) : Prop extends Tested w where
  even : Even N
  low : w.a/16 ≤ log N
  top : log N ≤ w.b/16

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
theorem InRow.premise (h : InRow N w) : Premise N := by
  have hl : 14 ≤ log N := by linarith only [h.low,(show (224:ℝ) ≤ w.a by exact_mod_cast h.ha)]
  have hu : log N ≤ 21 := by linarith only [h.top,(show (w.b:ℝ) ≤ 336 by exact_mod_cast h.hb)]
  have hn : 0 < N := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,log_zero] at hl
    norm_num at hl
  have he := add_one_le_exp (log N)
  rw [exp_log (by positivity)] at he
  exact ⟨by exact_mod_cast (show (4:ℝ) ≤ N by linarith only [hl,he]),h.even,hl,hu⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
theorem InRow.root (h : InRow N w) : (w.r:ℝ) ≤ √N := by
  have hr := h.hr
  have hn := h.premise.pos
  rw [← log_le_log_iff (by positivity) (by positivity),log_sqrt (Nat.cast_nonneg _)]
  have ht := log_bound hr (by decide : 0 < 32) h.hl
  push_cast at ht
  linarith only [ht,h.low]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
theorem InRow.upper (h : InRow N w) : ⌊√N⌋₊ ≤ w.H := by
  have hu := exp_upper (h.hb.trans (by decide)) h.hu
  have hn := h.premise.pos
  rw [←Nat.lt_succ_iff,Nat.floor_lt (sqrt_nonneg _),Nat.cast_succ]
  apply lt_of_le_of_lt _ hu
  rw [← log_le_log_iff (by positivity) (by positivity),log_sqrt (Nat.cast_nonneg _),log_exp]
  linarith only [h.top]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
theorem Tested.Y (h : Tested w) : (w.y:ℝ) ≤ exp (w.iy/16) ∧ exp (w.iy/16) < (w.y:ℝ)+1 := by
  have hpos : 0 < w.y := by have := h.hy;omega
  have hu := h.hmax
  have ht := log_bound hpos (by decide : 0 < 32) h.hyl
  have hd := exp_upper hu h.hyu
  push_cast at ht hd
  exact ⟨(log_le_iff_le_exp (by positivity)).mp (by linarith only [ht]),
    by rwa [show (w.iy:ℝ)/16 = 2*w.iy/32 by ring]⟩

end SpectralChen.Resolvent.Finite.Early
end
end
end
end

/- SpectralChen.Reflection.GlobalOrderedEarlyEstimate -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Early
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SignedReflection.Targets Real Finset
open SpectralChen.Resolvent.Finite.Micro (Uniform weights)
open scoped Classical
variable {N q b : ℕ} {z c : ℝ} {J I : List ℕ}

variable {w : Row} {p : ℕ} {s : Finset ℕ}

set_option maxHeartbeats 2400000 in
theorem Tested.at_y (h : Tested w) : (p:ℝ) ≤ exp (w.iy/16) ↔ p ≤ w.y := by
  refine ⟨fun ht => ?_, fun ht => (Nat.cast_le.mpr ht).trans h.Y.1⟩
  exact Nat.lt_succ_iff.mp (by exact_mod_cast ht.trans_lt h.Y.2 : p < w.y+1)

set_option maxHeartbeats 2400000 in
theorem sum_price (f : ℕ → ℕ) (hs : s ⊆ basis.toFinset) :
    ∑ p ∈ s, scale (f p) ≤ scale (basis.map f).sum := by
  apply (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => scale_nonneg (f i))).trans
  unfold scale
  rw [←sum_div,←Nat.cast_sum,List.sum_toFinset _ listed.1]

set_option maxHeartbeats 2400000 in
theorem pi_bound (T : List ℕ) (n H : ℕ) (h : n ≤ H)
    (hc : ∀ p : ℕ, p.Prime → 11 ≤ p → p ≤ 1500 → p ∈ T) :
    shortPrimes n ≤ (T.filter (fun p => p ≤ H)).length + 4 + (H-1500) := by
  let a : Finset ℕ := {2,3,5,7}
  let b := (T.filter (fun p => p ≤ H)).toFinset
  let c := Ioc 1500 H
  have hs : (range (n+1)).filter Nat.Prime ⊆ b ∪ a ∪ c := by
    intro p hp
    obtain ⟨hm,hp⟩ := mem_filter.mp hp
    have hh := (Nat.lt_succ_iff.mp (mem_range.mp hm)).trans h
    by_cases ht : 1500 < p
    · exact mem_union_right _ (mem_Ioc.mpr ⟨ht,hh⟩)
    apply mem_union_left
    by_cases hl : 11 ≤ p
    · exact mem_union_left _ (List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨hc p hp hl (by omega),decide_eq_true hh⟩))
    apply mem_union_right
    exact (show ∀ x : Fin 11, x.val.Prime → x.val ∈ a by decide) ⟨p,by omega⟩ hp
  unfold shortPrimes
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  apply Nat.add_le_add
  · exact (card_union_le _ _).trans (Nat.add_le_add (List.toFinset_card_le _) (by decide))
  simp [c]

set_option maxHeartbeats 2400000 in
theorem InRow.pi (h : InRow N w) : shortPrimes ⌊√N⌋₊ ≤ w.c := by
  rw [h.hc]
  exact pi_bound basis _ _ h.upper (fun _ => listed_prime)

set_option maxHeartbeats 2400000 in
theorem InRow.primes (h : InRow N w) (G : GRH) :
    ∑ p ∈ band N Z (exp (w.iy/16)), S .first N Z p ≤ B .first N Z * scale w.o := by
  have fact (p : ℕ) (hp : p ∈ band N Z (exp (w.iy/16))) :
      p.Prime ∧ 11 ≤ p ∧ p ≤ w.y ∧ p ∈ basis := by
    obtain ⟨hp,hy⟩ := mem_filter.mp hp
    obtain ⟨-,hp,hz⟩ := mem_filter.mp hp
    have hl : 11 ≤ p := by exact_mod_cast (show (10:ℝ)<p from Z_bounds.1.trans_lt hz)
    have ht := h.at_y.mp hy
    exact ⟨hp,hl,ht,listed_prime hp hl (ht.trans h.hym)⟩
  rw [h.ho]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sum_price w.first (s:=band N Z (exp (w.iy/16))) (fun p hp =>
      List.mem_toFinset.mpr (fact p hp).2.2.2)) (B_pos h.premise.hn .first Z).le)
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp,hl,hy,ht⟩ := fact p hp
  rw [Row.first,ite_eq_left hy]
  exact h.premise.prime_hit G hp hl ht h.hr h.root (hy.trans h.hyr)

set_option maxHeartbeats 2400000 in
def validSquares (N : ℕ) := (outer N Z).filter (fun q => q ≤ ⌊√N⌋₊)
set_option maxHeartbeats 2400000 in
def mult (w : Row) (p : ℕ) : ℕ := if p ≤ w.y then 1 else 2

set_option maxHeartbeats 2400000 in
theorem square_split (h : Tested w) (N : ℕ) :
    (∑ p ∈ band N Z (exp (w.iy/16)), S .first N Z (p^2)) +
    2*(∑ p ∈ outer N (exp (w.iy/16)), S .first N Z (p^2)) =
    ∑ p ∈ validSquares N, mult w p * S .first N Z (p^2) := by
  have he := Corrections.split_outer N
    (show Z ≤ exp (w.iy/16) from le_trans (Z_bounds.2.le.trans
      (show 11 ≤ (w.y:ℝ) by exact_mod_cast h.hy)) h.Y.1)
    (fun p => S .first N Z (p^2))
  rw [show ∑ p ∈ band N Z (exp (w.iy/16)), S .first N Z (p^2) =
        ∑ p ∈ outer N Z, if p ≤ w.y then S .first N Z (p^2) else 0 by
        simp only [SpectralChen.Intervals.Rows.band,sum_filter,h.at_y]] at he ⊢
  let f p := S .first N Z (p^2)
  suffices ht : (∑ p ∈ validSquares N, mult w p * f p) =
      2*(∑ p ∈ outer N Z, f p) - ∑ p ∈ outer N Z, if p ≤ w.y then f p else 0 by
    unfold f at ht
    linarith only [ht,he]
  rw [validSquares,sum_filter,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p ≤ ⌊√N⌋₊
  · rw [ite_eq_left hp]
    by_cases hy : p ≤ w.y <;> simp [mult,hy] <;> ring
  have hv : √N < (p:ℝ) := (Nat.floor_lt (sqrt_nonneg _)).mp (lt_of_not_ge hp)
  have hz : N < p^2 := by
    exact_mod_cast (show (N:ℝ) < (p:ℝ)^2 from
      by nlinarith only [hv,sqrt_nonneg (N:ℝ),sq_sqrt (Nat.cast_nonneg N)])
  have hf : f p = 0 := by
    refine sum_eq_zero fun t ht => ite_eq_right ?_
    intro hd
    have hh := (mem_rows.mp ht).1
    exact hz.not_ge ((Nat.le_of_dvd (by omega : 0 < N-t) hd).trans (Nat.sub_le _ _))
  simp [hf]

end SpectralChen.Resolvent.Finite.Early

noncomputable section
namespace SpectralChen.Resolvent.Finite.Early
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SignedReflection.Targets Real Finset
open SpectralChen.Resolvent.Finite.Micro (Uniform weights)
open scoped Classical
variable {N q b : ℕ} {z c : ℝ} {J I : List ℕ}

open SpectralChen.Intervals.Rows.Ordered.Grid (up up_le)
variable {w : Row} {p : ℕ}

set_option maxHeartbeats 2400000 in
theorem InRow.size (h : InRow N w) : (validSquares N).card ≤ w.c := by
  apply le_trans _ h.pi
  apply card_le_card
  intro p hp
  obtain ⟨hp,hh⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),(mem_filter.mp hp).2.1⟩

set_option maxHeartbeats 2400000 in
def outerFee (w : Row) (p : ℕ) := if 1500 < p then
  (w.b:ℝ)/20 * (1/((p:ℝ)-1)-1/(p:ℝ)) else 0

set_option maxHeartbeats 2400000 in
theorem InRow.large (h : InRow N w) :
    (∑ p ∈ validSquares N, outerFee w p) ≤ scale w.tail := by
  unfold outerFee
  rw [← sum_filter,← mul_sum]
  have hu : ∀ p ∈ (validSquares N).filter (fun p => 1500 < p),
      1500 ≤ (p:ℝ)-1 ∧ (p:ℝ) ≤ w.H := by
    intro p hp
    obtain ⟨hp,ha⟩ := mem_filter.mp hp
    exact ⟨le_sub_iff_add_le.mpr (by exact_mod_cast ha),Nat.cast_le.mpr ((mem_filter.mp hp).2.trans h.upper)⟩
  rw [Row.tail]
  split
  · rename_i hh
    have hr := SignedReflection.Reciprocal.reciprocal_tail (by norm_num : (0:ℝ) < 1500)
      (show 1500 ≤ (w.H:ℝ) by exact_mod_cast hh.le) _ hu
    apply le_trans (mul_le_mul_of_nonneg_left (hr.trans (sub_le_self _ (by positivity))) (by positivity))
    have he := up_le (U*w.b) 30000 (by decide)
    push_cast at he
    rw [scale,le_div_iff₀ (by unfold U; positivity)]
    exact le_trans (le_of_eq (by ring)) he
  · rename_i hh
    rw [sum_eq_zero,mul_zero]
    · exact scale_nonneg _
    intro p hp
    have ht := (mem_filter.mp (mem_filter.mp hp).1).2.trans h.upper
    have hh' := (mem_filter.mp hp).2
    omega

set_option maxHeartbeats 2400000 in
def smallFee (w : Row) (p : ℕ) := if p ≤ 1500 then scale (w.second p) else 0

set_option maxHeartbeats 2400000 in
theorem InRow.small (h : InRow N w) :
    (∑ p ∈ validSquares N, smallFee w p) ≤ scale w.x := by
  unfold smallFee
  rw [← sum_filter,h.hx]
  apply sum_price
  intro p hp
  obtain ⟨hp,hh⟩ := mem_filter.mp hp
  obtain ⟨-,hpr,hz⟩ := mem_filter.mp (mem_filter.mp hp).1
  have hl : 11 ≤ p := by exact_mod_cast (show (10:ℝ)<p from Z_bounds.1.trans_lt hz)
  exact List.mem_toFinset.mpr (listed_prime hpr hl hh)

set_option maxHeartbeats 2400000 in
theorem InRow.one_square (h : InRow N w) (G : GRH) (hp : p ∈ validSquares N) :
    mult w p * S .first N Z (p^2) ≤
    B .first N Z * (smallFee w p + 2*outerFee w p) + log N := by
  obtain ⟨-,hpr,hz⟩ := mem_filter.mp (mem_filter.mp hp).1
  have hl : 11 ≤ p := by exact_mod_cast (show (10:ℝ)<p from Z_bounds.1.trans_lt hz)
  have ht := log_natCast_nonneg N
  rcases le_or_gt p 1500 with hu|hu
  · have hh := h.premise.square_hit G hpr hl (listed_prime hpr hl hu) h.hr h.root h.top
    rw [smallFee,ite_eq_left hu,outerFee,ite_eq_right (not_lt.mpr hu),mul_zero,add_zero]
    unfold mult Row.second
    split
    · simp only [Nat.cast_one,mul_one,one_mul]
      linarith only [hh,ht]
    · rw [Nat.cast_ofNat,show squareFee w.b w.r p * 2 =
          squareFee w.b w.r p + squareFee w.b w.r p by omega,scale_add]
      linarith only [hh]
  · have hz : 3 ≤ Z := by linarith only [Z_bounds.1]
    have hV := density_factor N hz nodup cover vP.ge
    have hh := square_mod_six h.premise.hn hz hpr hV (by norm_num) h.top
    have hy : w.y < p := h.hym.trans_lt hu
    rw [smallFee,ite_eq_right hu.not_ge,outerFee,ite_eq_left hu,zero_add,mult,ite_eq_right hy.not_ge,Nat.cast_ofNat]
    have hv : (1:ℝ)<p := by exact_mod_cast hpr.one_lt
    have hv₁ : 0 < (p:ℝ)-1 := by linarith
    have hv₂ : 0 < (p:ℝ) := by linarith
    rw [show 1/((p:ℝ)-1)-1/(p:ℝ) = 1/((p:ℝ)*(p-1)) by field_simp;ring]
    rw [div_eq_mul_one_div (B _ _ _ * _)] at hh
    convert mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2) using 1
    ring

set_option maxHeartbeats 2400000 in
theorem InRow.squares (h : InRow N w) (G : GRH) :
    (∑ p ∈ validSquares N, mult w p * S .first N Z (p^2)) ≤
      B .first N Z * (scale w.x + 2*scale w.tail) + w.c*log N := by
  apply (sum_le_sum fun p hp => h.one_square G hp).trans
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add h.small (mul_le_mul_of_nonneg_left h.large (by norm_num))) (B_pos h.premise.hn .first Z).le)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.size) (log_natCast_nonneg N))

end SpectralChen.Resolvent.Finite.Early

noncomputable section
namespace SpectralChen.Resolvent.Finite.Early
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SignedReflection.Targets Real Finset
open SpectralChen.Resolvent.Finite.Micro (Uniform weights)
open scoped Classical
variable {N q b : ℕ} {z c : ℝ} {J I : List ℕ}

open SpectralChen.Intervals.Rows.Ordered.Grid (up up_le)
variable {w : Row}

set_option maxHeartbeats 2400000 in
theorem InRow.leading (h : InRow N w) : rate 1 P 0.558 (√N) ≤ scale w.A := by
  have hl := log_bound (a:=466) (b:=100) (x:=105) (by decide) (by decide) (by decide +kernel)
  have hr := h.hr
  have hu := up_le (56*U) w.r h.hr
  have hv : 56/(w.r:ℝ) ≤ scale w.A := by
    rw [scale,Row.A,le_div_iff₀ (by unfold U; positivity),div_mul_eq_mul_div]
    push_cast at hu
    exact hu
  refine le_trans ?_ ((div_le_div_of_nonneg_left (by norm_num) (by positivity) h.root).trans hv)
  have hs := h.premise.pos
  norm_num [rate,P,eta] at hl ⊢
  field_simp
  linarith only [hl]

set_option maxHeartbeats 2400000 in
theorem InRow.loss (h : InRow N w) :
    ((shortPrimes ⌊√N⌋₊:ℝ)+55)*(log N/4) + w.c * log N / 2 ≤
    B .first N Z * scale w.powers := by
  have hr := h.hr
  have hc : (shortPrimes ⌊√N⌋₊:ℝ) ≤ w.c := Nat.cast_le.mpr h.pi
  have ht : ((shortPrimes ⌊√N⌋₊:ℝ)+55)*(log N/4) + w.c * log N / 2 ≤
      (3*w.c+55)*(w.b:ℝ)/64 := by
    linarith only [mul_le_mul_of_nonneg_right hc (log_natCast_nonneg N),
      mul_le_mul_of_nonneg_left h.top (show 0 ≤ 3*(w.c:ℝ)+55 by positivity)]
  have hu := up_le (U*(3*w.c+55)*w.b*3) (10*w.r*w.r) (by positivity)
  rw [div_le_iff₀ (by positivity)] at hu
  push_cast at hu
  have hk : (w.r:ℝ)^2 ≤ N := by
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h.root 2).trans_eq (sq_sqrt (Nat.cast_nonneg _))
  have hm : (w.r:ℝ)^2 * (5/16) / 6 ≤ B .first N Z :=
    div_le_div_of_nonneg_right (mul_le_mul hk (density N) (by norm_num) (by positivity)) (by norm_num)
  apply ht.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hm (scale_nonneg _))
  unfold scale Row.powers
  have : 0 < (U:ℝ) := by unfold U; positivity
  rw [←mul_div_assoc,le_div_iff₀ this]
  linarith only [hu]

set_option maxHeartbeats 2400000 in
theorem Tested.allowance (h : Tested w) :
    scale w.A + scale w.powers + scale w.tail + scale w.t +
    (scale w.o + scale w.x)/2 + 0.004 ≤ 1 := by
  have hs := (Nat.cast_le (α:=ℝ)).mpr h.total
  unfold scale
  unfold U at hs ⊢
  push_cast at hs ⊢
  linarith only [hs]

set_option maxHeartbeats 2400000 in
theorem InRow.remaining (h : InRow N w) (G : GRH) :
    B .first N Z * (scale w.t + 0.004) ≤
      S .first N Z 1 - SpectralChen.Intervals.Rows.debit .first N Z (exp (w.iy/16)) := by
  have h₁ := (h.premise.main G).trans (unmarked_short h.premise.pos)
  have h₂ := h.primes G
  have h₃ := h.squares G
  rw [←square_split h.toTested] at h₃
  have hB := (B_pos h.premise.hn .first Z).le
  simp only [SpectralChen.Intervals.Rows.debit,SpectralChen.Intervals.Rows.sq]
  linarith only [h₁,h₂,h₃,h.loss,mul_le_mul_of_nonneg_left h.leading hB,
    mul_le_mul_of_nonneg_left h.toTested.allowance hB]

set_option maxHeartbeats 2400000 in
theorem InRow.success (h : InRow N w) (G : GRH)
    (ht : tripleWeight .first N Z (exp (w.iy/16)) ≤ B .first N Z * scale w.t) :
    B .first N Z * 0.004 ≤ representationWeight .first N Z := by
  have hy : (11:ℝ) ≤ exp (w.iy/16) := (show (11:ℝ) ≤ w.y by exact_mod_cast h.hy).trans h.toTested.Y.1
  have hb : (w.b:ℝ) ≤ 3*w.iy := by exact_mod_cast h.h3
  have hcut := cutoffs_of_log (u:=38/16) (v:=w.iy/16) h.premise.hn
    (by norm_num) (by linarith only [h.top,hb,h.premise.hl]) (by linarith only [h.top,hb])
  have hs := comparison (w:=.first) hcut
  change S .first N Z 1 - SpectralChen.Intervals.Rows.debit .first N Z (exp (w.iy/16)) -
    correction .first N Z (exp (w.iy/16)) ≤ representationWeight .first N Z at hs
  simp [correction] at hs
  linarith only [h.remaining G,hs,ht]

end SpectralChen.Resolvent.Finite.Early
end
end
end
end
