import Conjectures.Goldbach.ZwsAllSpectral.PartB05
import Conjectures.Goldbach.ZwsAllSpectral.PartC11
import Conjectures.Goldbach.ZwsAllSpectral.PartB04
import Conjectures.Goldbach.ZwsAllSpectral.PartB16
import Conjectures.Goldbach.ZwsAllSpectral.Blend01
import Conjectures.Goldbach.ZwsAllSpectral.Reflect39
import Conjectures.Goldbach.ZwsAllSpectral.PartB06
import Conjectures.Goldbach.ZwsAllSpectral.PartB07
import Conjectures.Goldbach.ZwsAllSpectral.PartC01
import Conjectures.Goldbach.ZwsAllSpectral.Common01
import Conjectures.Goldbach.ZwsAllSpectral.PartB17
import Conjectures.Goldbach.ZwsAllSpectral.PartC02
import Conjectures.Goldbach.ZwsAllSpectral.PartC04
import Conjectures.Goldbach.ZwsAllSpectral.PartC03

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- LoghatBoundsBand -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho)
open ChenLoghat.Blend (flow1)
open Second.Early ShortBesselRow
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
set_option maxHeartbeats 2250000 in
def fixed : List ℕ := [11,7,5,3]
set_option maxHeartbeats 2250000 in
lemma fixed_eq : fixed.toFinset = shortBase := by decide +kernel
set_option maxHeartbeats 2250000 in
structure Band where
  x : Sheet
  r : ShortBesselRow
  inside : List ℕ
  outside : List ℕ
  top : ℕ
  first : ℕ
  coeff : ℕ
  error : ℕ
namespace Band
set_option maxHeartbeats 2250000 in
def P (b : Band) := b.outside ++ b.inside
set_option maxHeartbeats 2250000 in
def Z (b : Band) : ℝ := (b.x.z:ℝ)/16
set_option maxHeartbeats 2250000 in
def stop (b : Band) : ℝ := (b.x.k:ℝ)/64
set_option maxHeartbeats 2250000 in
def gainQ (b : Band) : ℚ := ((b.first:ℚ)-1)/((b.first:ℚ)-2)
set_option maxHeartbeats 2250000 in
def gain (b : Band) : ℝ := (b.gainQ:ℝ)
set_option maxHeartbeats 2250000 in
def value (b : Band) (N : ℕ) (M : ℝ) :=
  ((b.coeff:ℝ)/100000)*M + (b.error:ℝ) * rho N
set_option maxHeartbeats 2250000 in
def price (b : Band) (d : ℕ) : ℝ := (b.x.due (d-b.x.lo):ℝ)/1000000
set_option maxHeartbeats 2250000 in
def due (b : Band) (N d : ℕ) := b.value N (b.price d)
set_option maxHeartbeats 2250000 in
def vQ : List ℕ → ℚ
  | [] => 1
  | p::s => (1-RatFee.gQ p)*vQ s
set_option maxHeartbeats 2250000 in
def mask (b : Band) : Prop :=
  12 ≤ b.top ∧ b.top ≤ b.first ∧ b.first ≤ b.x.U ∧
  b.x.U ≤ 10000 ∧ b.P.Nodup ∧ (b.inside++fixed).Nodup ∧
  (∀ p ∈ b.P, p.Prime ∧ 11 < p ∧ p ≤ b.x.U) ∧
  (∀ p ∈ b.outside, b.top ≤ p) ∧
  (∀ p ∈ b.inside++fixed, p < b.top) ∧
  (∀ i : Fin (b.x.U+1), i.val.Prime →
    (11 < i.val → i.val ∈ b.P) ∧
    (3 ≤ i.val → i.val < b.top → i.val ∈ b.inside++fixed) ∧
    (b.top ≤ i.val → b.first ≤ i.val))
set_option maxHeartbeats 2250000 in
def balanced (b : Band) : Prop :=
  b.r.good ∧ b.r.tick = b.x.k ∧ RatFee.sigma b.P ≤ 1 ∧
    0 ≤ RatFee.total b.P b.r.cost ∧
    RatFee.principal b.P ≤ vQ b.inside * ((b.coeff:ℚ)/100000) ∧
    b.gainQ * ((3*((b.x.hi:ℚ)/64)/2) * (1/6) * 2.42) * RatFee.total b.P b.r.cost ≤
      vQ b.inside * b.error
set_option maxHeartbeats 2250000 in
structure Exact (b : Band) : Prop where
  min : 12 ≤ b.top
  start : b.top ≤ b.first
  stop : b.first ≤ b.x.U
  max : b.x.U ≤ 10000
  unique : b.P.Nodup
  nodup : (b.inside++fixed).Nodup
  primes : ∀ p ∈ b.P, p.Prime ∧ 11 < p ∧ p ≤ b.x.U
  extras : ∀ p ∈ b.outside, b.top ≤ p
  initial : ∀ p ∈ b.inside++fixed, p < b.top
  all : ∀ i : Fin (b.x.U+1), i.val.Prime →
    (11 < i.val → i.val ∈ b.P) ∧
    (3 ≤ i.val → i.val < b.top → i.val ∈ b.inside++fixed) ∧
    (b.top ≤ i.val → b.first ≤ i.val)
  lower : (b.top:ℝ)-1 ≤ exp b.Z
  upper : exp b.Z < b.top
variable {b : Band}
set_option maxHeartbeats 2250000 in
lemma exact_of (h : b.mask) (hl : (b.top:ℝ)-1 ≤ exp b.Z) (hu : exp b.Z < b.top) :
    b.Exact := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := h
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,hl,hu⟩
set_option maxHeartbeats 2250000 in
lemma v_cast (P : List ℕ) : (vQ P:ℝ) = v P := by
  induction P with
  | nil => simp [vQ,v]
  | cons p s ih =>
    rw [vQ,Rat.cast_mul,ih,v]
    simp [RatFee.gQ,g]
set_option maxHeartbeats 2250000 in
lemma Exact.q_upper (h : b.Exact) : 11 ≤ exp b.Z := by
  have ht : (12:ℝ) ≤ b.top := by exact_mod_cast h.min
  linarith only [h.lower,ht]
set_option maxHeartbeats 2250000 in
lemma Exact.q_lower (h : b.Exact) (hp : exp b.Z < p) : b.top ≤ p := by
  have hl : (b.top:ℝ) < (p:ℝ)+1 := by linarith only [hp,h.lower]
  exact Nat.le_of_lt_succ (by exact_mod_cast hl)
set_option maxHeartbeats 2250000 in
lemma Exact.three (h : b.Exact) : ∀ p ∈ b.P, 3 ≤ p := by
  intro p hp
  have := h.primes _ hp
  omega
set_option maxHeartbeats 2250000 in
lemma Exact.to_frame (h : b.Exact) (p : ℕ) :
    p ∈ b.inside++fixed ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp b.Z := by
  constructor
  · intro hp
    have ht : p < b.top := h.initial p hp
    have hv : (p:ℝ) + 1 ≤ b.top := by exact_mod_cast ht
    have hu : (p:ℝ) ≤ exp b.Z := by linarith only [hv,h.lower]
    rcases List.mem_append.mp hp with hj|hj
    · have hm := h.primes p (List.mem_append_right b.outside hj)
      exact ⟨hm.1,by omega,hu⟩
    have hm := List.mem_toFinset.mpr hj
    rw [fixed_eq] at hm
    exact ⟨shortBase_primes _ hm,shortBase_three _ hm,hu⟩
  rintro ⟨hp,hl,hu⟩
  have ht : p < b.top := by exact_mod_cast hu.trans_lt h.upper
  have hi := h.start
  have ho := h.stop
  exact (h.all ⟨p,by omega⟩ hp).2.1 hl ht
set_option maxHeartbeats 2250000 in
lemma Exact.positive (h : b.Exact) : 1 ≤ b.gain := by
  have hi : (12:ℝ) ≤ b.first := by exact_mod_cast h.min.trans h.start
  unfold gain gainQ
  push_cast
  rw [le_div_iff₀ (by linarith only [hi])]
  linarith
end Band
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsBoard -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho)
open ChenLoghat.Blend (flow1)
open Second.Early ShortBesselRow
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {P I K J D : List ℕ} {z : ℝ}
namespace Band
variable {b : Band}
set_option maxHeartbeats 2250000 in
def Exact.board (e : b.Exact) (c : Cell) : Board where
  window := c
  origin := b.Z
  endpoint := b.stop
  gain := fun p => Min.min 1 (adjust b.P p / b.gain)
  valid q := ⟨le_min zero_le_one
    (div_nonneg (zero_le_one.trans (adjust_at_least e.three q)) (zero_le_one.trans e.positive)),min_le_left _ _⟩
namespace Exact
variable (e : b.Exact)
set_option maxHeartbeats 2250000 in
lemma adjust_eq (hp : q ∈ (e.board c).short N) :
    adjust b.P q = if q ≤ b.x.U then ((q:ℝ)-1)/((q:ℝ)-2) else 1 := by
  have ht := e.q_lower (show exp b.Z < q from (mem_filter.mp (mem_filter.mp hp).1).2.2)
  have hq := (e.board c).short_prime N q hp
  have he : q ∈ b.P ↔ q ≤ b.x.U := by
    refine ⟨fun h => (e.primes _ h).2.2,fun h => ?_⟩
    exact (e.all ⟨q,by omega⟩ hq).1 (lt_of_lt_of_le (show 11 < b.top from e.min) ht)
  simp only [adjust,he]
set_option maxHeartbeats 2250000 in
lemma normalize (hp : q ∈ (e.board c).short N) :
    b.gain * (e.board c).gain q = adjust b.P q := by
  have ht := e.q_lower (show exp b.Z < q from (mem_filter.mp (mem_filter.mp hp).1).2.2)
  have hq := (e.board c).short_prime N q hp
  have hi : b.first ≤ q := by
    by_cases hx : q ≤ b.x.U
    · exact (e.all ⟨q,by omega⟩ hq).2.2 ht
    exact e.stop.trans (le_of_not_ge hx)
  have hg : 0 < b.gain := lt_of_lt_of_le zero_lt_one e.positive
  have hu : adjust b.P q ≤ b.gain := by
    refine adjust_bound e.three e.positive fun _ => ?_
    have h₁ : (b.first:ℝ) ≤ q := by exact_mod_cast hi
    have h₂ : (12:ℝ) ≤ b.first := by exact_mod_cast e.min.trans e.start
    unfold gain gainQ
    push_cast
    have h₃ : 0 < (b.first:ℝ)-2 := by linarith only [h₂]
    rw [div_sub_one h₃.ne',div_mul_eq_mul_div,le_div_iff₀ h₃]
    linarith only [h₁]
  change b.gain*Min.min 1 (adjust b.P q/b.gain) = _
  rw [min_eq_right ((div_le_one hg).mpr hu),mul_div_cancel₀ _ hg.ne']
set_option maxHeartbeats 2250000 in
theorem setup (hN : 4*b.x.U ≤ N) (hc : (b.x.U:ℝ) ≤ exp (c.Y-c.h)) :
    Setup (e.board c) N fixed.toFinset b.P b.x.U b.gain := by
  refine ⟨e.unique,?_,?_,hc,hN,e.positive,fun _ hq => e.normalize hq⟩
  · intro p hp
    obtain ⟨a,ha,hb⟩ := e.primes p hp
    refine ⟨a,by omega,hb,?_⟩
    simp only [fixed,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false]
    omega
  · intro p hp
    have hm := (e.to_frame p).mp (List.mem_append_right _ (List.mem_toFinset.mp hp))
    exact ⟨hm.1,hm.2.1,(e.initial p (List.mem_append_right _ (List.mem_toFinset.mp hp))).le.trans
      (e.start.trans e.stop),hm.2.2⟩
open ChenLoghat.WindowWide (kernel)
open ChenLoghat.Blend (shadow)
set_option maxHeartbeats 2250000 in
theorem principal_eq (c : Cell) (N : ℕ) :
    b.gain*((e.board c).L N (fun _ => 1)/((N:ℝ)/6)) =
    1.5*c.b/N * (∑ q ∈ (e.board c).short N,
      adjust b.P q * flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) := by
  rw [Board.expand,sum_div,mul_sum,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← e.normalize hp]
  change b.gain*((e.board c).gain p * flow1 c p (shadow c N (fun _ => 1))/((N:ℝ)/6)) = _
  simp only [ChenLoghat.Blend.flow1,ChenLoghat.Blend.shadow,mul_one,mul_sum,sum_div]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring
end Exact
end Band
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsFund -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho)
open ChenLoghat.Blend (flow1)
open Second.Early ShortBesselRow
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {P I K J D : List ℕ} {z : ℝ}
open ChenLoghat.Wide.Mixed (main)
namespace Band
variable {b : Band} {a : Board} {M : ℝ}
set_option maxHeartbeats 2250000 in
theorem running (e : b.Exact) (f : b.balanced)
    (h : Setup a N shortBase b.P b.x.U b.gain) (hn : 0 < N)
    (he : a.endpoint = (b.r.endLog:ℝ)) (hb : a.b ≤ (b.x.hi:ℝ)/64) :
    b.gain * tariff b.P (expense a (log N) (b.r.H:ℝ) (b.r.S:ℝ) (b.r.T:ℝ)
        (shortBlockMoment b.r 2) (shortBlockMoment b.r 4)) ≤
      v b.inside * ((b.error:ℝ) * rho N) := by
  obtain ⟨hr,_,hs,hnn,_,hh⟩ := f
  have hs' : σ b.P ≤ 1 := by rw [← RatFee.sigma_cast]; exact_mod_cast hs
  have h₁ := bound_expense hr he e.unique e.three hs' (log N)
  have hL : exp (-(log N)/2) = rho N/6 := by
    rw [neg_div,exp_neg,exp_half,exp_log (by positivity),rho]
    ring
  rw [hL,← RatFee.total_cast] at h₁
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hh
  rw [Rat.cast_mul,Rat.cast_mul,← gain,Rat.cast_mul (vQ b.inside),v_cast] at h₂
  norm_num at h₂
  have hpos : 0 ≤ rho N := by unfold rho; positivity
  have hg := zero_le_one.trans h.positive
  have hnn' : 0 ≤ (RatFee.total b.P b.r.cost:ℝ) := by exact_mod_cast hnn
  refine (mul_le_mul_of_nonneg_left h₁ hg).trans ?_
  have h₃ := mul_le_mul_of_nonneg_right h₂ hpos
  have h₄ := mul_le_mul_of_nonneg_right hb
    (show (0:ℝ) ≤ b.gain * rho N * (RatFee.total b.P b.r.cost:ℝ) by positivity)
  linarith only [h₃,h₄]
set_option maxHeartbeats 2250000 in
theorem funded (e : b.Exact) (f : b.balanced) (hm : 0 ≤ M)
    (h : Setup a N shortBase b.P b.x.U b.gain)
    (he : a.endpoint = (b.r.endLog:ℝ)) (hb : a.b ≤ (b.x.hi:ℝ)/64)
    (x : Shelf a N shortBase (log N) (b.r.C:ℝ) (b.r.H:ℝ)
      (b.r.S:ℝ) (b.r.T:ℝ) (shortBlockMoment b.r 2) (shortBlockMoment b.r 4))
    (hp : b.gain*(a.L N (fun _ => 1)/((N:ℝ)/6)) ≤ M) :
    b.gain * eval a N shortBase (fun n => markup N n b.P) ≤ v b.inside * b.value N M := by
  have hs : σ b.P ≤ 1 := by rw [← RatFee.sigma_cast]; exact_mod_cast f.2.2.1
  apply x.paid h (le_trans (by decide) (e.min.trans (e.start.trans e.stop))) hs hp
  have h₁ := running e f h x.npos he hb
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr f.2.2.2.2.1
  rw [RatFee.principal_cast,Rat.cast_mul,v_cast] at h₂
  push_cast at h₂
  unfold value
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hm]
end Band
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsScale -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {P I K J D : List ℕ} {z : ℝ}
open SpectralChen.Resolvent
open ChenLoghat.Wide.Mixed (prob_mul)
set_option maxHeartbeats 2250000 in
theorem unscale (N : ℕ) (J : List ℕ) (hd : (I++K).Nodup)
    (hm : ∀ p, p ∈ I++K ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z) :
    baseAlpha K.toFinset N * v I * retain N J = V N z * retain N (J++I) := by
  obtain ⟨hi,hk,_⟩ := List.nodup_append.mp hd
  have hK : ∀ p ∈ K, p.Prime :=
    fun p hp => ((hm p).mp (List.mem_append_right I hp)).1
  have hr : retain N (J++I) = retain N J * retain N I := by simp [retain]
  have hf : prob N (I++K) = V N z := by
    have h₀ := Finite.Micro.reference_value (N:=N) (q:=1) hd hm
    simpa [Finite.Micro.primeReference,prob] using h₀
  rw [alpha_prob N hk hK,← hf,prob_mul _ hd,hr,← prob_retain N hi]
  ring
variable {a : Board} {U : ℕ} {cap E : ℝ}
set_option maxHeartbeats 2250000 in
theorem calibrated (hn : 4 ≤ N) (h : Setup a N K.toFinset (D++I) U cap)
    (hi : (I++K).Nodup)
    (hf : ∀ p, p ∈ I++K ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ a.z) (he : 2*E ≤ v D)
    (hx : cap * eval a N K.toFinset (fun n => markup N n (D++I)) ≤ v I * E) :
    (∑ q ∈ a.short N, flow1 a.window q (bill a N K.toFinset (D++I) q)) ≤
      B .first N a.z * (E + inactiveMark N D.toFinset / 2) := by
  have hd := (List.nodup_append.mp h.unique).1
  have hD : ∀ p ∈ D, 3 ≤ p := fun p hp => h.three p (List.mem_append_left I hp)
  have hDI := retain_pos N h.three
  have h₁ := retain_pos N hD
  have hα := alpha_pos N (s:=K.toFinset) (fun _ hp => (h.base _ hp).2.1)
  have h₂ := unscale N D hi hf
  have h₃ : baseAlpha K.toFinset N * ((N:ℝ)/6) / retain N (D++I) * (v I * E) =
      B .first N a.z * (E / retain N D) := by
    rw [B]
    field_simp
    linear_combination E*h₂
  rw [h.sum_bill (by omega),mul_left_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (extra N hd hD he) (B_pos hn _ _).le)
  exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq h₃
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsRational -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance.MenuProof
open Real Finset SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (g v)
open Second.Frames.Window.RatFee (gQ sigma sigma_cast)
open Second.Frames.Window.Bounds.Band (vQ v_cast)
open Second.Early (shortLog)
open Mixed (main alpha beta poly disc rate)
variable {I J K P : List ℕ} {z : ℝ} {k m N p : ℕ} {t : Line}
open SpectralChen.Resolvent.Finite (prec lower log_bound)
set_option maxHeartbeats 2500000 in
def topLog : ℕ → ℕ
  | 3 => 1098612288670
  | 5 => 1609437912436
  | 7 => 1945910149057
  | 11 => 2397895272800
  | 13 => 2564949357463
  | 15 => 2708050201104
  | 17 => 2833213344058
  | 19 => 2944438979168
  | 23 => 3135494215931
  | 29 => 3367295829988
  | 31 => 3433987204487
  | 37 => 3610917912646
  | 41 => 3713572066706
  | 43 => 3761200115695
  | 47 => 3850147601712
  | 53 => 3970291913554
  | 59 => 4077537443907
  | 61 => 4110873864175
  | 67 => 4204692619392
  | 71 => 4262679877043
  | 73 => 4290459441150
  | 79 => 4369447852469
  | 83 => 4418840607798
  | 89 => 4488636369734
  | 97 => 4574710978505
  | 101 => 4615120516843
  | 103 => 4634728988231
  | 105 => 4653960350159
  | 107 => 4672828834463
  | 109 => 4691347882231
  | 113 => 4727387818714
  | 127 => 4844187086460
  | 131 => 4875197323203
  | 137 => 4919980925830
  | 139 => 4934473933132
  | 1155 => 7051855622957
  | 15015 => 9616804980419
  | 255255 => 12450018324475
  | 4849845 => 15394457303642
  | 111546435 => 18529951519571
  | 3234846615 => 21897247349557
  | 100280245065 => 25331234554042
  | _ => 0
set_option maxHeartbeats 2500000 in
def edge (p : ℕ) : ℚ :=
  if p*prec ≤ lower (topLog p) 1000000000000 then (topLog p:ℚ)/1000000000000 else shortLog p
set_option maxHeartbeats 2500000 in
def core : ℕ → List ℕ → ℚ
  | _, [] => 1
  | 0, _::_ => 1
  | k+1, p::s => core (k+1) s - gQ p * core k s
set_option maxHeartbeats 2500000 in
def ampl : ℕ → List ℕ → ℚ
  | _, [] => 1
  | 0, _::_ => 1
  | k+1, p::s => ampl (k+1) s - (2*gQ p-1)*ampl k s
set_option maxHeartbeats 2500000 in
def shift : ℕ → List ℕ → ℚ
  | _, [] => 0
  | 0, _::_ => 0
  | k+1, p::s => shift (k+1) s - (2*gQ p-1)*shift k s + (1-gQ p)*edge p*ampl k s
set_option maxHeartbeats 2500000 in
lemma read_log (h : 0 < p) : log p ≤ (edge p:ℝ) := by
  unfold edge
  split
  · rename_i hp
    push_cast
    have ht := log_bound (x:=p) (a:=topLog p) (b:=1000000000000) h (by decide) hp
    push_cast at ht
    exact ht
  unfold shortLog
  push_cast
  exact Second.Frames.middleLog_read h
set_option maxHeartbeats 2500000 in
lemma g_upper (hp : 3 ≤ p) : 2*g p ≤ 1 := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  rw [g,←mul_div_assoc,div_le_iff₀ (by linarith only [h] : 0 < (p:ℝ)-1)]
  linarith only [h]
set_option maxHeartbeats 2500000 in
lemma basic (k : ℕ) (J : List ℕ) (hj : ∀ p ∈ J, 3 ≤ p) :
    main k J = (core k J:ℝ) ∧ alpha k J = (ampl k J:ℝ) ∧
    0 ≤ alpha k J ∧ beta k J ≤ (shift k J:ℝ) := by
  induction J generalizing k with
  | nil => simp [Mixed.main,core,alpha,ampl,beta,shift,poly,disc]
  | cons p J ih =>
    cases k with
    | zero => simp [Mixed.main,core,alpha,ampl,beta,shift]
    | succ k =>
      have hm : ∀ p ∈ J, 3 ≤ p := fun q hq => hj q (List.mem_cons_of_mem _ hq)
      obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (k+1) hm
      obtain ⟨h₅,h₆,h₇,h₈⟩ := ih k hm
      have hp := hj p (List.mem_cons_self ..)
      have ha := g_upper hp
      have hg : (gQ p:ℝ) = g p := by simp [gQ,g]
      simp only [core,ampl,shift]
      push_cast
      rw [hg,←h₁,←h₂,←h₅,←h₆]
      refine ⟨rfl,rfl,sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ha) h₇).trans h₃),?_⟩
      have h₀ : beta (k+1) (p::J) = beta (k+1) J - (2*g p-1)*beta k J +
          (1-g p)*log p*alpha k J := by
        simp only [beta,alpha,List.map_cons,disc,List.map_map,Function.comp_def]
      rw [h₀]
      exact add_le_add (sub_le_sub h₄ (mul_le_mul_of_nonpos_left h₈ (sub_nonpos.mpr ha)))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (read_log (by omega : 0 < p))
          (by linarith only [ha])) h₇)
end ChenLoghat.Wide.Allowance.MenuProof
end
end

/- LoghatBoundsStep -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {P I K J D : List ℕ} {z : ℝ}
open SpectralChen.Resolvent.Finite (log_bound)
open ChenLoghat.Blend (Region)
namespace Band
set_option maxHeartbeats 2250000 in
def y (b : Band) := ((b.x.u+b.x.h:ℕ):ℝ)/64
set_option maxHeartbeats 2250000 in
def h (b : Band) := (b.x.h:ℝ)/64
set_option maxHeartbeats 2250000 in
def aux (b : Band) := b.Z - b.h + 0.287
set_option maxHeartbeats 2250000 in
def peak (b : Band) := (b.x.hi:ℝ)/64 - b.aux - (b.x.u:ℝ)/64
set_option maxHeartbeats 2250000 in
structure Regular (b : Band) : Prop where
  size : 2241 ≤ b.x.lo
  loc : 700 ≤ b.x.u
  width : 0 < b.x.h
  start : b.aux ≤ b.y
  center : 2*b.y+b.aux ≤ (b.x.lo:ℝ)/64
  cutoff : b.Z ≤ (b.x.u:ℝ)/64
  final : (b.x.hi:ℝ)/64 - 0.287 ≤ b.Z+3*((b.x.u:ℝ)/64)
set_option maxHeartbeats 2250000 in
structure Step (b : Band) (N d : ℕ) : Prop where
  ok : b.Regular
  start : b.x.lo ≤ d
  stop : d ≤ b.x.hi
  lo : (d:ℝ) ≤ 64*log N + 1
  hi : 64*log N ≤ d
variable {b : Band}
namespace Step
variable (x : b.Step N d)
include x
set_option maxHeartbeats 2250000 in
lemma floor : (b.x.lo:ℝ) ≤ d := by exact_mod_cast x.start
set_option maxHeartbeats 2250000 in
lemma ceiling : (d:ℝ) ≤ b.x.hi := by exact_mod_cast x.stop
set_option maxHeartbeats 2250000 in
lemma lower : 35 ≤ log N := by
  have h : (2241:ℝ) ≤ d := by exact_mod_cast x.ok.size.trans x.start
  linarith only [h,x.lo]
set_option maxHeartbeats 2250000 in
lemma size : 40000 ≤ N := by
  have h₀ : N ≠ 0 := by
    intro he
    have hh := x.lower
    rw [he,Nat.cast_zero,log_zero] at hh
    norm_num at hh
  have h := log_bound (a:=11) (b:=1) (x:=40000) (by decide) (by decide) (by decide +kernel)
  norm_num at h
  have he : (40000:ℝ) ≤ N := (log_le_log_iff (by norm_num) (by positivity)).mp (by
    linarith only [h,x.lower])
  exact_mod_cast he
set_option maxHeartbeats 2250000 in
def pane (x : b.Step N d) : Cell where
  Z := b.aux
  Y := b.y
  b := (d:ℝ)/64
  h := b.h
  hpos := by have := x.ok.width; unfold h; positivity
  bmin := by
    have h : (2241:ℝ) ≤ d := by exact_mod_cast x.ok.size.trans x.start
    linarith
  zy := x.ok.start
set_option maxHeartbeats 2250000 in
lemma follows : b.x.Follows x.pane := ⟨rfl,rfl⟩
set_option maxHeartbeats 2250000 in
lemma low : x.pane.Y-x.pane.h = (b.x.u:ℝ)/64 := by
  change b.y-b.h=_
  unfold y h
  push_cast
  ring
set_option maxHeartbeats 2250000 in
lemma central : x.pane.hi ≤ b.peak ∧ x.pane.Y ≤ x.pane.U := by
  simp only [Cell.hi,Cell.U,pane,peak]
  have h₀ : b.y - b.h = (b.x.u:ℝ)/64 := x.low
  constructor <;> linarith only [x.floor,x.ceiling,h₀,x.ok.center]
set_option maxHeartbeats 2250000 in
lemma region {t : ℝ} (hv : (b.x.hi:ℝ)/64 - 0.287 - 2*((b.x.u:ℝ)/64) ≤ t) :
    Region x.pane N b.Z t := by
  refine ⟨?_,le_rfl,?_,?_⟩
  · change log N ≤ (d:ℝ)/64
    linarith only [x.hi]
  · rw [x.low]
    change (d:ℝ)/64 - _ - _ ≤ _
    linarith only [hv,x.ceiling]
  rw [x.low]
  positivity
set_option maxHeartbeats 2250000 in
lemma controls (e : b.Exact) :
    Setup (e.board x.pane) N fixed.toFinset b.P b.x.U b.gain := by
  have hu := e.max
  apply e.setup (by have := x.size;omega)
  rw [x.low]
  have h := log_bound (a:=10) (b:=1) (x:=10000) (by decide) (by decide) (by decide +kernel)
  norm_num at h
  have he : (10000:ℝ) ≤ exp ((b.x.u:ℝ)/64) := by
    have h₁ : (700:ℝ) ≤ b.x.u := by exact_mod_cast x.ok.loc
    rw [←log_le_iff_le_exp (by norm_num)]
    linarith only [h,h₁]
  exact le_trans (by exact_mod_cast hu) he
set_option maxHeartbeats 2250000 in
lemma cutoff (e : b.Exact) :
    1 ≤ exp b.Z ∧ exp b.Z ≤ exp (x.pane.Y-x.pane.h) ∧
    3*(N:ℝ)/4 ≤ exp b.Z * exp (x.pane.Y-x.pane.h)^3 := by
  rw [x.low]
  have hn : 0 < N := by have := x.size; omega
  refine ⟨by linarith only [e.q_upper],exp_le_exp.mpr x.ok.cutoff,?_⟩
  rw [←exp_nat_mul,←exp_add,←log_le_iff_le_exp (by positivity),
    log_div (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  push_cast
  linarith only [log_three_lt_d9,log_two_gt_d9,x.ok.final,x.hi,x.ceiling]
end Step
end Band
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsFirm -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SpectralChen.Intervals.Fourier (mass spacing)
open SignedReflection.Targets (GRH)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Checked)
open ChenLoghat.Blend (shortPrimes)
namespace Band
variable {b : Band}
set_option maxHeartbeats 2250000 in
structure Certified (b : Band) : Prop where
  exactMask : b.Exact
  cost : b.balanced
  prices : b.x.Certified
  beam : ∃ n : ℕ, Checked b.x.C b.x.low b.x.high n
  kernel : ∀ c : Cell, GRH → c.Y = b.y → c.h = b.h → c.hi ≤ b.peak → c.Y ≤ c.U →
    ∀ d : ℕ, c.T5 d (b.r.H:ℝ) (b.r.C:ℝ)
  mass_le : ∀ N : ℕ, SpectralChen.Intervals.Fourier.mass (shortPrimes N b.Z b.stop) ≤ (b.r.S:ℝ)
  spacing_le : ∀ N : ℕ, spacing (shortPrimes N b.Z b.stop) ⌊exp b.stop⌋₊ ≤
    (b.r.T:ℝ)*exp b.stop
namespace Step
variable (x : b.Step N d) (a : b.Certified)
set_option maxHeartbeats 2250000 in
theorem main_estimate (g : GRH) :
    b.gain * ((a.exactMask.board x.pane).L N (fun _ => 1)/((N:ℝ)/6)) ≤ b.price d := by
  rw [a.exactMask.principal_eq]
  obtain ⟨j,hj⟩ := a.beam
  have hn := x.size
  exact a.prices.primary hj g (by omega) x.pane x.follows x.start x.stop le_rfl x.hi x.lo
    (adjust b.P) (fun _ hq => a.exactMask.adjust_eq (N:=N) (c:=x.pane) hq)
include a in
set_option maxHeartbeats 2250000 in
lemma location : b.stop = (b.r.endLog:ℝ) := by
  unfold Band.stop ShortBesselRow.endLog
  rw [a.cost.2.1]
  push_cast
  rfl
set_option maxHeartbeats 650000 in
theorem short_bound (g : GRH) (hp : 2*b.due N d ≤ v b.outside) :
    (∑ q ∈ shortPrimes N b.Z b.stop,
      flow1 x.pane q (bill (a.exactMask.board x.pane) N fixed.toFinset b.P q)) ≤
      B .first N (exp b.Z) * (b.due N d + inactiveMark N b.outside.toFinset/2) := by
  let w := a.exactMask.board x.pane
  have hn : 0 < N := by have := x.size;omega
  have h₂ : 2 ≤ w.z := le_trans (by norm_num : (2:ℝ) ≤ 11) a.exactMask.q_upper
  have hs := x.controls a.exactMask
  have hf := known_shelf (c:=w) (r:=b.r) (a:=log N) (N:=N) a.cost.1 hn h₂ (le_refl _)
    (a.kernel x.pane g rfl rfl x.central.1 x.central.2) (a.mass_le N) (a.spacing_le N)
  have he : w.endpoint = (b.r.endLog:ℝ) := location a
  have hb : w.b ≤ (b.x.hi:ℝ)/64 := div_le_div_of_nonneg_right x.ceiling (by norm_num)
  have hM : 0 ≤ b.price d := by unfold price; positivity
  have hcost := funded (a:=w) (b:=b) (N:=N) (M:=b.price d) a.exactMask a.cost hM (by rw [fixed_eq] at hs;exact hs)
    he hb hf (x.main_estimate a g)
  rw [←fixed_eq] at hcost
  exact calibrated (a:=w) (N:=N) (K:=fixed) (I:=b.inside) (D:=b.outside) (E:=b.due N d)
    (U:=b.x.U) (cap:=b.gain) (by have := x.size; omega) hs a.exactMask.nodup a.exactMask.to_frame hp hcost
end Step
end Band
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsBudget -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SpectralChen.Resolvent.Finite (lower inverse_bound prec)
namespace Band
variable {b : Band}
set_option maxHeartbeats 2250000 in
structure Budget where
  high : ℕ → ℕ
  reserve : ℕ
  cash : ℕ
namespace Budget
variable {u : Budget}
set_option maxHeartbeats 2250000 in
def pay (u : Budget) (b : Band) (d : ℕ) :=
  b.coeff * b.x.due (d-b.x.lo) + 100 * u.high d
set_option maxHeartbeats 2250000 in
def size (u : Budget) (b : Band) :=
  (b.error+u.reserve) * 600000000000
set_option maxHeartbeats 2250000 in
def check (u : Budget) (b : Band) :=
  decide (2*((u.cash:ℚ)/100000000000) ≤ vQ b.outside) &&
    (List.range' b.x.lo (b.x.hi+1-b.x.lo)).all (fun d =>
      decide (u.pay b d ≤ u.cash ∧
        u.size b * prec ≤ (u.cash-u.pay b d)*lower (d-1) 128))
set_option maxHeartbeats 2250000 in
def reflected (u : Budget) (b : Band) (N d : ℕ) :=
  b.due N d + (u.high d:ℝ)/1000000000
set_option maxHeartbeats 2250000 in
theorem bound (x : b.Step N d) (hc : u.check b = true) :
    u.reserve * rho N + u.reflected b N d ≤ (u.cash:ℝ)/100000000000 := by
  rw [check,Bool.and_eq_true] at hc
  have hd := x.start
  have hu := x.stop
  have hm : d ∈ List.range' b.x.lo (b.x.hi+1-b.x.lo) := by simp; omega
  have h := List.all_eq_true.mp hc.2 d hm
  rw [decide_eq_true_eq] at h
  have h₁ := inverse_bound (a:=d-1) (b:=128) (by decide) h.2
  have he : exp (-(log N/2)) ≤ exp (-((↑(d-1:ℕ):ℝ)/128)) := by
    apply exp_le_exp.mpr
    have := x.ok.size
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    linarith only [x.lo]
  have hn := x.size
  rw [exp_neg,exp_half,exp_log (by positivity)] at he
  rw [Nat.cast_sub h.1] at h₁
  have h₂ := mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ u.size b)
  unfold pay size at h₁
  unfold size at h₂
  push_cast at h₁ h₂
  unfold reflected due value price
  rw [rho,div_eq_mul_inv]
  linarith only [h₁,h₂]
set_option maxHeartbeats 2250000 in
theorem under (x : b.Step N d) (hc : u.check b = true) :
    2*b.due N d ≤ v b.outside := by
  have h := bound x hc
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  have h₀ := (Rat.cast_le (K:=ℝ)).mpr hc.1
  rw [v_cast] at h₀
  push_cast at h₀
  have ha : 0 ≤ (u.reserve:ℝ)*rho N := by unfold rho; positivity
  unfold reflected at h
  linarith only [h,h₀,ha,Nat.cast_nonneg (α:=ℝ) (u.high d)]
end Budget
end Band
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPayment -/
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
open ChenLoghat.Rough (Amount)
open ChenLoghat.Wide.Allowance (Plan Good)
open ChenLoghat.Wide.Ticks (Ticket width)
open SpectralChen.Resolvent.Finite (prec)
open ChenLoghat.Blend (ramp debit ramp_gate debit_bound)
namespace Band
namespace Step
variable {b : Band} (x : b.Step N d) (e : b.Exact)
include e in
set_option maxHeartbeats 2250000 in
lemma begin_at (hq : q ∈ outer N (exp b.Z)) : b.first ≤ q := by
  obtain ⟨_,hp,hl⟩ := mem_filter.mp hq
  have h := e.q_lower hl
  by_cases hc : q ≤ b.x.U
  · exact (e.all ⟨q,by omega⟩ hp).2.2 h
  exact e.stop.trans (not_le.mp hc).le
include x e in
set_option maxHeartbeats 2250000 in
lemma marks : b.outside.toFinset ⊆ outer N (exp b.Z) ∧
    ∀ q ∈ b.outside.toFinset, log q ≤ x.pane.Y-x.pane.h := by
  have h : ∀ q ∈ b.outside.toFinset, q.Prime ∧ q ≤ b.x.U ∧ b.top ≤ q := by
    intro q hq
    have hh := List.mem_toFinset.mp hq
    obtain ⟨hp,_,hu⟩ := e.primes _ (List.mem_append_left b.inside hh)
    exact ⟨hp,hu,e.extras q hh⟩
  constructor
  · intro q hq
    obtain ⟨hp,hu,ht⟩ := h q hq
    have := e.max
    have := x.size
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp,e.upper.trans_le (Nat.cast_le.mpr ht)⟩
  intro q hq
  obtain ⟨hp,hu,_⟩ := h q hq
  have hq₀ := hp.pos
  exact (log_le_iff_le_exp (by positivity : 0 < (q:ℝ))).mpr
    ((Nat.cast_le.mpr hu).trans (x.controls e).cut)
variable {A D Y H T aq dq ia id' Q : ℕ} {w : Plan} {τ a r : ℝ}
include e in
set_option maxHeartbeats 2250000 in
theorem ordinary (F : Good w (exp b.Z)) (hz : exp b.Z ≤ exp (log N/8))
    (f : Ticket w Y H b.first T A D)
    (s : ChenLoghat.Wide.Allowance.FarSpan w true b.first Q ia id')
    (ht : prec < T * negLower Y 64)
    (hy : x.pane.Y = (Y:ℝ)/64) (hh : x.pane.h = (H:ℝ)/64)
    (hA : A ≤ width H * aq) (hD : D ≤ width H * dq)
    (h₃ : Amount N Q (exp b.Z) (exp (x.pane.Y-x.pane.h)) ≤ τ*B .first N (exp b.Z))
    (ha : ((aq:ℝ)+ia)/20000000000 + τ ≤ a)
    (hr : ((dq:ℝ)+id')/20000000000 ≤ r) :
    debit N (exp b.Z) (ramp x.pane) + B .first N (exp b.Z) * inactiveMark N b.outside.toFinset/2 ≤
      B .first N (exp b.Z) * (a + rho N * r) := by
  let Z := exp b.Z
  let y := exp (x.pane.Y-x.pane.h)
  let S := band N Z y
  have hl : 30 ≤ log N := by linarith only [x.lower]
  have hn : 4 ≤ N := le_trans (by decide) x.size
  have h₀ := debit_bound (ramp_gate x.pane (by rw [x.low]; positivity)) (x.cutoff e).2.1 N
  have hm := x.marks e
  have h₁ := f.bound F hn hl hz hy hh ht (fun _ h => begin_at e h)
    b.outside.toFinset hm.1 hm.2 hA hD
  have h₂ := s F hl hz (S.filter (fun q => q < Q)) (by
    intro q hq
    obtain ⟨h,hu⟩ := mem_filter.mp hq
    have h' := (mem_filter.mp h).1
    exact ⟨(mem_filter.mp h').2.1,begin_at e h',hu⟩)
  change (∑ q ∈ S.filter (fun q => q < Q), hS N Z (sq q)) ≤
    ChenLoghat.Wide.Allowance.bill N Z ia id' at h₂
  change (∑ q ∈ S.filter (fun q => Q ≤ q), hS N Z (sq q))/2 +
      (∑ q ∈ outer N y, hS N Z (sq q)) ≤ τ*B .first N Z at h₃
  have h₄ := sum_filter_add_sum_filter_not S (fun q => q < Q) (fun q => hS N Z (sq q))
  simp only [not_lt] at h₄
  unfold ChenLoghat.Wide.Allowance.bill at h₁ h₂
  have hb := (B_pos hn .first Z).le
  have hρ := mul_nonneg hb (show 0 ≤ rho N by unfold rho; positivity)
  linarith only [h₀,h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_left ha hb,mul_le_mul_of_nonneg_left hr hρ]
end Step
end Band
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsFinish -/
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
open ChenLoghat.Blend (debit ramp charge of_net ramp_gate)
namespace Band
variable {b : Band} {u : Budget}
namespace Step
variable (x : b.Step N d)
set_option maxHeartbeats 2250000 in
theorem combined (e : b.Exact) (hc : u.check b = true)
    {A D G R δ κ f : ℝ}
    (hg : B .first N (exp b.Z) * (G - rho N * R) ≤ hS N (exp b.Z) 1)
    (ho : debit N (exp b.Z) (ramp x.pane) + B .first N (exp b.Z) * inactiveMark N b.outside.toFinset/2 ≤
      B .first N (exp b.Z) * (A + rho N * D))
    (hr : charge N (exp b.Z) (ramp x.pane) ≤ B .first N (exp b.Z) *
      (u.reflected b N d + inactiveMark N b.outside.toFinset/2))
    (hf : f ≤ V N (exp b.Z))
    (hR : D + R ≤ u.reserve) (hG : (u.cash:ℝ)/100000000000 + A + δ ≤ G)
    (hk : 0 ≤ κ) (hd : 0 ≤ δ)
    (hmax : (log N - 0.836) * 0.6964 ≤ κ*log N)
    (hmin : 6*κ < 74*log N*(δ*f)) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hn : 4 ≤ N := le_trans (by decide) x.size
  have gate := ramp_gate x.pane (by rw [x.low]; positivity)
  apply of_net (δ:=δ) (κ:=κ) gate (by omega) (by linarith only [x.lower]) hk hmax
    (x.cutoff e) _ hd hf hmin
  have hb := (B_pos hn .first (exp b.Z)).le
  have hρ : 0 ≤ rho N := by unfold rho; positivity
  have h₁ := mul_le_mul_of_nonneg_left (u.bound x hc) hb
  have h₂ := mul_le_mul_of_nonneg_left hG hb
  have h₃ := mul_le_mul_of_nonneg_left hR (mul_nonneg hb hρ)
  linarith only [hg,ho,hr,h₁,h₂,h₃]
include x in
set_option maxHeartbeats 2250000 in
theorem logs {l r : ℝ} (hl : l*64+1 ≤ b.x.lo) (hu : (b.x.hi:ℝ) ≤ r*64) :
    l ≤ log N ∧ log N ≤ r := by
  constructor
  · linarith only [hl,x.floor,x.lo]
  linarith only [hu,x.ceiling,x.hi]
end Step
set_option maxHeartbeats 2250000 in
theorem choose (h : b.Regular) (hs : b.x.lo ≤ b.x.hi)
    (hl : (b.x.lo:ℝ) ≤ 64*log N + 1) (hu : 64*log N ≤ b.x.hi) : ∃ d, b.Step N d := by
  let d := max b.x.lo ⌈64*log N⌉₊
  have h₁ : (2241:ℝ) ≤ b.x.lo := by exact_mod_cast h.size
  refine ⟨d,h,le_max_left _ _,max_le hs (Nat.ceil_le.mpr hu),?_,?_⟩
  · unfold d
    rw [Nat.cast_max]
    exact max_le hl (Nat.ceil_lt_add_one (by linarith only [h₁,hl] : 0 ≤ 64*log N)).le
  exact (Nat.le_ceil (64*log N)).trans (Nat.cast_le.mpr (le_max_right _ _))
end Band
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsCharge -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open ChenLoghat.Blend (charge shortPrimes moment ramp wing)
open SignedReflection.Targets (GRH)
namespace Band
namespace Step
variable {b : Band} {u : Budget} (x : b.Step N d)
variable (a : b.Certified)
include a
set_option maxHeartbeats 2250000 in
theorem charged (g : GRH) (hc : u.check b = true) {t : ℝ}
    (hw : b.stop ≤ t)
    (ht : (b.x.hi:ℝ)/64 - 0.287 - 2*((b.x.u:ℝ)/64) ≤ t)
    (hhigh : ChenLoghat.Blend.moment x.pane N (wing N b.Z b.stop t) (SignedReflection.Reciprocal.Micro.test N) ≤
      (u.high d:ℝ)/1000000000 * B .first N (exp b.Z)) :
    charge N (exp b.Z) (ramp x.pane) ≤ B .first N (exp b.Z) *
      (u.reflected b N d + inactiveMark N b.outside.toFinset/2) := by
  have hs := x.controls a.exactMask
  have hr := x.region ht
  have hx := hr.local_split
    (K:=bill (a.exactMask.board x.pane) N fixed.toFinset b.P)
    hw (fun q _ n => hs.bill_nonneg q n)
    (fun _ ht _ hq _ hr' _ hs' => hs.covers hr.upper ht hq hr' hs')
    (ChenLoghat.Blend.high35_target (le_trans (by decide) x.size) _)
  have h₁ := x.short_bound a g (u.under x hc)
  refine hx.trans ((add_le_add h₁ hhigh).trans_eq ?_)
  unfold Budget.reflected
  ring
set_option maxHeartbeats 2250000 in
theorem direct (g : GRH) (hc : u.check b = true)
    (ht : (b.x.hi:ℝ)/64 - 0.287 - 2*((b.x.u:ℝ)/64) ≤ b.stop) :
    charge N (exp b.Z) (ramp x.pane) ≤ B .first N (exp b.Z) *
      (u.reflected b N d + inactiveMark N b.outside.toFinset/2) := by
  have hs := x.controls a.exactMask
  have hr := x.region ht
  have hx := hr.local_bound
    (K:=bill (a.exactMask.board x.pane) N fixed.toFinset b.P)
    (fun q _ n => hs.bill_nonneg q n)
    (fun _ ht _ hq _ hr' _ hs' => hs.covers hr.upper ht hq hr' hs')
  refine (hx.trans (x.short_bound a g (u.under x hc))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (B_pos (le_trans (by decide) x.size) _ _).le
  exact add_le_add (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ u.high d/1000000000)) le_rfl
end Step
end Band
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel36b -/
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
namespace Case36b
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet36b
  r := ⟨632,19439,1052986000,261080000,303590000,909370000,
    #[1088979218354, 1467531969924, 1592568466524, 1752988008565, 1965926217253, 2126249281688, 2251324242266, 2622450727931],
    #[1239002108875, 2277473745833, 2660159689964, 3190228099133, 4067769072294, 4718979841247, 5269545917445, 7161999303737]⟩
  inside := [23, 19, 17, 13]
  outside := [43, 41, 37, 31, 29]
  top := 28
  first := 29
  coeff := 87045
  error := 137713
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · unfold Band.mask
    decide +kernel
  · change (28:ℝ)-1 ≤ exp (53/16)
    norm_num
    exact z53_range.1
  change exp (53/16) < (28:ℝ)
  exact z53_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2268)
  · exact (by decide : 700 ≤ 752)
  · exact (by decide : 0 < 42)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet36b]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  unfold Band.balanced
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified36b,⟨_,checked36⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 794/64 := by rw [hy]; norm_num [Band.y,panel,sheet36b]
    have h₂ : c.h = 42/64 := by rw [hh]; norm_num [Band.h,panel,sheet36b]
    have h₃ : c.hi ≤ 21.30675 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet36b])
    have h₄ := c.wide_T5_36b g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short35_mass N
    norm_num [panel,sheet36b,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short35_spacing N
  norm_num [panel,sheet36b,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case36b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel36a -/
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
namespace Case36a
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet36a
  r := ⟨632,19439,1052986000,261080000,304120000,911520000,
    #[1091436144973, 1470646841135, 1595902657889, 1756603825518, 1969911851905, 2130516149973, 2255810073378, 2627584440831],
    #[1244547324360, 2287068314775, 2671234556779, 3203338747269, 4084177634561, 4737847023053, 5290479135112, 7189958961899]⟩
  inside := [23, 19, 17, 13]
  outside := [41, 37, 31, 29]
  top := 28
  first := 29
  coeff := 88985
  error := 111352
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · unfold Band.mask
    decide +kernel
  · change (28:ℝ)-1 ≤ exp (53/16)
    norm_num
    exact z53_range.1
  change exp (53/16) < (28:ℝ)
  exact z53_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2241)
  · exact (by decide : 700 ≤ 738)
  · exact (by decide : 0 < 44)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet36a]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  unfold Band.balanced
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified36a,⟨_,checked36⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 782/64 := by rw [hy]; norm_num [Band.y,panel,sheet36a]
    have h₂ : c.h = 44/64 := by rw [hh]; norm_num [Band.h,panel,sheet36a]
    have h₃ : c.hi ≤ 20.978625 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet36a])
    have h₄ := c.wide_T5_36a g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short35_mass N
    norm_num [panel,sheet36a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short35_spacing N
  norm_num [panel,sheet36a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case36a
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose36b -/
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
open SignedReflection.Reciprocal.Micro.Joint.Stretch
open ChenLoghat.Wide
open ChenLoghat.Blend (ramp)
namespace Case36b
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun d => For36b.toll (d-2268),651245,27971612020⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 35 ≤ log N ∧ log N ≤ 36 :=
  x.logs (by change (35:ℝ)*64+1 ≤ 2268; norm_num)
    (by change (2304:ℝ) ≤ 36*64; norm_num)
set_option maxHeartbeats 2250000 in
lemma base : x.pane.Y = 794/64 ∧ x.pane.h = 42/64 := by
  change panel.y = _ ∧ panel.h = _
  norm_num [Band.y,Band.h,panel,sheet36b]
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z53 (ramp x.pane) + B .first N z53 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z53 * (7130158798/10000000000 + rho N * (6502235045385886/10000000000)) := by
  have hl := logs x
  have ht := (base x).2
  have hy := (base x).1
  have h₃ := ChenLoghat.Rough.price1021_36 (z:=z53) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z53_range.2
  exact x.ordinary (aq:=14142970035) (dq:=12874598881567459) exact_panel Allowance.good34
    (below53 (by linarith only [hl.1])) Ticks.Rates36b.ledger_ok Ticks.Rates36b.squares
    (by decide +kernel) hy ht (by decide +kernel) (by decide +kernel) h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z53 (ramp x.pane) ≤ B .first N z53 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  have hb : x.pane.b ≤ 36 := by
    change (d:ℝ)/64 ≤ 36
    have ht : (d:ℝ) ≤ 2304 := x.ceiling
    linarith only [ht]
  apply x.charged complete ChenTent.lines checked (t:=100)
    (by change (632:ℝ)/64 ≤ 100; norm_num)
    (by change (2304:ℝ)/64 - _ - 2*((752:ℝ)/64) ≤ _; norm_num)
  exact For36b.high_cell (c:=x.pane) (Z:=53/16) (v:=100) (le_trans (by decide) x.size)
    x.hi x.lo x.start x.stop le_rfl (base x).1 (base x).2 hb
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross53 he (by linarith only [hl.1])
  refine x.combined (κ:=6804/10000) (δ:=7250/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density53 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (651245:ℝ)
    norm_num
  · change (27971612020:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · linarith only [hl.2]
  linarith only [hl.1]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2268:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2304) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case36b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose36a -/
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
open SignedReflection.Reciprocal.Micro.Joint.Stretch
open ChenLoghat.Wide
open ChenLoghat.Blend (ramp)
namespace Case36a
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun d => For36a.toll (d-2241),525464,28551687150⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 35 ≤ log N ∧ log N ≤ 36 :=
  x.logs (by change (35:ℝ)*64+1 ≤ 2241; norm_num)
    (by change (2267:ℝ) ≤ 36*64; norm_num)
set_option maxHeartbeats 2250000 in
lemma base : x.pane.Y = 782/64 ∧ x.pane.h = 44/64 := by
  change panel.y = _ ∧ panel.h = _
  norm_num [Band.y,Band.h,panel,sheet36a]
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z53 (ramp x.pane) + B .first N z53 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z53 * (7072151285/10000000000 + rho N * (5244422579226564/10000000000)) := by
  have hl := logs x
  have ht := (base x).2
  have hy := (base x).1
  have h₃ := ChenLoghat.Rough.price1021_36 (z:=z53) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z53_range.2
  exact x.ordinary (aq:=14025105527) (dq:=10374187155544547) exact_panel Allowance.good34
    (below53 (by linarith only [hl.1])) Ticks.Rates36a.ledger_ok Ticks.Rates36a.squares
    (by decide +kernel) hy ht (by decide +kernel) (by decide +kernel) h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z53 (ramp x.pane) ≤ B .first N z53 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  have hb : x.pane.b ≤ 36 := by
    change (d:ℝ)/64 ≤ 36
    have ht : (d:ℝ) ≤ 2267 := x.ceiling
    linarith only [ht]
  apply x.charged complete ChenTent.lines checked (t:=100)
    (by change (632:ℝ)/64 ≤ 100; norm_num)
    (by change (2267:ℝ)/64 - _ - 2*((738:ℝ)/64) ≤ _; norm_num)
  exact For36a.high_cell (c:=x.pane) (Z:=53/16) (v:=100) (le_trans (by decide) x.size)
    x.hi x.lo x.start x.stop le_rfl (base x).1 (base x).2 hb
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross53 he (by linarith only [hl.1])
  refine x.combined (κ:=6804/10000) (δ:=7250/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density53 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (525464:ℝ)
    norm_num
  · change (28551687150:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · linarith only [hl.2]
  linarith only [hl.1]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2241:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2267) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case36a
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel37b -/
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
namespace Case37b
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet37b
  r := ⟨632,19439,1052986000,261080000,296810000,894070000,
    #[1069609246147, 1439681854721, 1561935108475, 1718785958461, 1926951553612, 2083706106476, 2205993212710, 2568831211921],
    #[1194864971581, 2191123562213, 2558150058688, 3066401128093, 3907193876074, 4531232443172, 5058716219415, 6871176247367]⟩
  inside := [23, 19, 17, 13]
  outside := [59, 53, 47, 43, 41, 37, 31, 29]
  top := 28
  first := 29
  coeff := 82625
  error := 235637
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · unfold Band.mask
    decide +kernel
  · change (28:ℝ)-1 ≤ exp (53/16)
    norm_num
    exact z53_range.1
  change exp (53/16) < (28:ℝ)
  exact z53_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2337)
  · exact (by decide : 700 ≤ 780)
  · exact (by decide : 0 < 42)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet37b]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  unfold Band.balanced
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified37b,⟨_,checked37⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 822/64 := by rw [hy]; norm_num [Band.y,panel,sheet37b]
    have h₂ : c.h = 42/64 := by rw [hh]; norm_num [Band.h,panel,sheet37b]
    have h₃ : c.hi ≤ 21.869250 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet37b])
    have h₄ := c.wide_T5_37b g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short35_mass N
    norm_num [panel,sheet37b,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short35_spacing N
  norm_num [panel,sheet37b,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case37b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel37a -/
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
namespace Case37a
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet37a
  r := ⟨632,19439,1052986000,261080000,301730000,905910000,
    #[1084393952903, 1460616458717, 1584890773008, 1744333357512, 1955959739189, 2115305600435, 2239616553558, 2608469180356],
    #[1228396701353, 2255747975501, 2634291565337, 3158567847808, 4026250255404, 4670187159038, 5214556600406, 7085430600538]⟩
  inside := [23, 19, 17, 13]
  outside := [53, 47, 43, 41, 37, 31, 29]
  top := 28
  first := 29
  coeff := 83886
  error := 202252
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · unfold Band.mask
    decide +kernel
  · change (28:ℝ)-1 ≤ exp (53/16)
    norm_num
    exact z53_range.1
  change exp (53/16) < (28:ℝ)
  exact z53_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2305)
  · exact (by decide : 700 ≤ 764)
  · exact (by decide : 0 < 42)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet37a]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  unfold Band.balanced
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified37a,⟨_,checked37⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 806/64 := by rw [hy]; norm_num [Band.y,panel,sheet37a]
    have h₂ : c.h = 42/64 := by rw [hh]; norm_num [Band.h,panel,sheet37a]
    have h₃ : c.hi ≤ 21.619250 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet37a])
    have h₄ := c.wide_T5_37a g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short35_mass N
    norm_num [panel,sheet37a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short35_spacing N
  norm_num [panel,sheet37a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case37a
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel38b -/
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
namespace Case38b
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet38b
  r := ⟨672,36316,1114383000,250470000,296970000,896830000,
    #[1072437309090, 1442697589999, 1565020880924, 1721962572801, 1930232613819, 2087077070936, 2209432546252, 2572466030274],
    #[1200987101405, 2199982228419, 2567969973730, 3077494573222, 3920108650532, 4545543612671, 5074157977983, 6890206348604]⟩
  inside := [23, 19, 17, 13]
  outside := [71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29]
  top := 28
  first := 29
  coeff := 79448
  error := 407330
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · unfold Band.mask
    decide +kernel
  · change (28:ℝ)-1 ≤ exp (53/16)
    norm_num
    exact z53_range.1
  change exp (53/16) < (28:ℝ)
  exact z53_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2401)
  · exact (by decide : 700 ≤ 802)
  · exact (by decide : 0 < 40)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet38b]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  unfold Band.balanced
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified38b,⟨_,checked38⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 842/64 := by rw [hy]; norm_num [Band.y,panel,sheet38b]
    have h₂ : c.h = 40/64 := by rw [hh]; norm_num [Band.h,panel,sheet38b]
    have h₃ : c.hi ≤ 22.494250 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet38b])
    have h₄ := c.wide_T5_38b g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short38_mass N
    norm_num [panel,sheet38b,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short38_spacing N
  norm_num [panel,sheet38b,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case38b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel38a -/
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
namespace Case38a
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet38a
  r := ⟨672,36316,1114383000,250470000,299860000,901420000,
    #[1078784583537, 1452669574095, 1576175743846, 1734633291761, 1944944256481, 2103305237616, 2226846977057, 2593413557498],
    #[1215618850026, 2231103868644, 2605251698385, 3123411160291, 3980827670718, 4617168136655, 5155090900298, 7003661200908]⟩
  inside := [23, 19, 17, 13]
  outside := [61, 59, 53, 47, 43, 41, 37, 31, 29]
  top := 28
  first := 29
  coeff := 81443
  error := 308978
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · unfold Band.mask
    decide +kernel
  · change (28:ℝ)-1 ≤ exp (53/16)
    norm_num
    exact z53_range.1
  change exp (53/16) < (28:ℝ)
  exact z53_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2369)
  · exact (by decide : 700 ≤ 789)
  · exact (by decide : 0 < 40)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet38a]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  unfold Band.balanced
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified38a,⟨_,checked38⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 829/64 := by rw [hy]; norm_num [Band.y,panel,sheet38a]
    have h₂ : c.h = 40/64 := by rw [hh]; norm_num [Band.h,panel,sheet38a]
    have h₃ : c.hi ≤ 22.197375 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet38a])
    have h₄ := c.wide_T5_38a g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short38_mass N
    norm_num [panel,sheet38a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short38_spacing N
  norm_num [panel,sheet38a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case38a
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsBox -/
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
open ChenLoghat.Rough (Amount)
open ChenLoghat.Wide.Allowance (Plan Good)
open ChenLoghat.Blend (ramp debit ramp_gate debit_bound)
namespace Band
namespace Step
variable {b : Band} (x : b.Step N d) (e : b.Exact)
variable {aq dq ia id' Q : ℕ} {w : Plan} {τ a r : ℝ}
include e in
set_option maxHeartbeats 2250000 in
theorem boxed (F : Good w (exp b.Z)) (hz : exp b.Z ≤ exp (log N/8))
    (f : (∑ p ∈ outer N (exp b.Z), (1-ramp x.pane p)*hS N (exp b.Z) p) +
      B .first N (exp b.Z) * inactiveMark N b.outside.toFinset ≤
      ChenLoghat.Wide.Allowance.bill N (exp b.Z) aq dq)
    (s : ChenLoghat.Wide.Allowance.FarSpan w true b.first Q ia id')
    (h₃ : Amount N Q (exp b.Z) (exp (x.pane.Y-x.pane.h)) ≤ τ*B .first N (exp b.Z))
    (ha : ((aq:ℝ)+ia)/20000000000 + τ ≤ a)
    (hr : ((dq:ℝ)+id')/20000000000 ≤ r) :
    debit N (exp b.Z) (ramp x.pane) + B .first N (exp b.Z) * inactiveMark N b.outside.toFinset/2 ≤
      B .first N (exp b.Z) * (a + rho N * r) := by
  let Z := exp b.Z
  let y := exp (x.pane.Y-x.pane.h)
  let S := band N Z y
  have hl : 30 ≤ log N := by linarith only [x.lower]
  have hn : 4 ≤ N := le_trans (by decide) x.size
  have h₀ := debit_bound (ramp_gate x.pane (by rw [x.low]; positivity)) (x.cutoff e).2.1 N
  have h₁ := f
  have h₂ := s F hl hz (S.filter (fun q => q < Q)) (by
    intro q hq
    obtain ⟨h,hu⟩ := mem_filter.mp hq
    have h' := (mem_filter.mp h).1
    exact ⟨(mem_filter.mp h').2.1,begin_at e h',hu⟩)
  change (∑ q ∈ S.filter (fun q => q < Q), hS N Z (sq q)) ≤
    ChenLoghat.Wide.Allowance.bill N Z ia id' at h₂
  change (∑ q ∈ S.filter (fun q => Q ≤ q), hS N Z (sq q))/2 +
      (∑ q ∈ outer N y, hS N Z (sq q)) ≤ τ*B .first N Z at h₃
  have h₄ := sum_filter_add_sum_filter_not S (fun q => q < Q) (fun q => hS N Z (sq q))
  simp only [not_lt] at h₄
  unfold ChenLoghat.Wide.Allowance.bill at h₁ h₂
  have hb := (B_pos hn .first Z).le
  have hρ := mul_nonneg hb (show 0 ≤ rho N by unfold rho; positivity)
  linarith only [h₀,h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_left ha hb,mul_le_mul_of_nonneg_left hr hρ]
end Step
end Band
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPrice -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance.MenuProof
open Real Finset SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (g v)
open Second.Frames.Window.RatFee (gQ sigma sigma_cast)
open Second.Frames.Window.Bounds.Band (vQ v_cast)
open Second.Early (shortLog)
open Mixed (main alpha beta poly disc rate)
variable {I J K P : List ℕ} {z : ℝ} {k m N p : ℕ} {t : Line}
set_option maxHeartbeats 2500000 in
def coeff (P I J : List ℕ) (k : ℕ) : ℚ :=
  vQ I/vQ P * 2^I.length * ampl k J * 0.4583
set_option maxHeartbeats 2500000 in
def constQ (P I J : List ℕ) (k : ℕ) (c : ℚ) : ℚ :=
  vQ I/vQ P * 2^I.length * (ampl k J * (0.4583*(edge I.prod/2) + c) +
    0.4583*shift k J)
set_option maxHeartbeats 2500000 in
def valid (P I J : List ℕ) : Prop :=
  (∀ p ∈ J, 3 ≤ p) ∧ 0 < I.prod ∧ 0 ≤ vQ I/vQ P ∧ sigma J ≤ 1
set_option maxHeartbeats 2500000 in
lemma sum_ok (hf : valid P I J) : (J.map g).sum ≤ 1 := by
  have h := (Rat.cast_le (K:=ℝ)).mpr hf.2.2.2
  rw [sigma_cast,Rat.cast_one] at h
  exact h
set_option maxHeartbeats 2500000 in
theorem pay_rate (hf : valid P I J) (k m : ℕ) (c : ℚ) :
    v I/v P * Mixed.rate I J k m c ≤ (coeff P I J k:ℝ) * log m + (constQ P I J k c:ℝ) := by
  obtain ⟨_,h₂,h₃,h₄⟩ := basic k J hf.1
  have h₁ : 0 ≤ v I/v P := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hf.2.2.1
    rw [Rat.cast_zero,Rat.cast_div,v_cast,v_cast] at h
    exact h
  have h₅ := mul_le_mul_of_nonneg_left (read_log hf.2.1) h₃
  have h₆ : 0 ≤ v I/v P * 2^I.length := by positivity
  unfold Mixed.rate coeff constQ
  push_cast at h₅ ⊢
  rw [v_cast,v_cast,←h₂]
  linarith only [mul_le_mul_of_nonneg_left h₄ h₆,mul_le_mul_of_nonneg_left h₅ h₆]
set_option maxHeartbeats 2500000 in
def accepts (P I J : List ℕ) (k : ℕ) (t : Line) : Prop :=
  valid P I J ∧ vQ I/vQ P * core k J ≤ (t.base:ℚ)/10000000000 ∧
    coeff P I J k ≤ (t.slope:ℚ)/10000000000 ∧
    constQ P I J k (-0.37) ≤ (t.cost:ℚ)/10000000000
set_option maxHeartbeats 2500000 in
lemma accepted (f : accepts P I J k t) : Fits t P I J k := by
  obtain ⟨hf,ha,hs,hc⟩ := f
  constructor
  · have h := (Rat.cast_le (K:=ℝ)).mpr ha
    rw [Rat.cast_mul,Rat.cast_div,v_cast,v_cast,←(basic k J hf.1).1] at h
    push_cast at h
    exact h
  intro m
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hs
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hc
  have h := pay_rate hf k m (-0.37)
  push_cast at h h₁ h₂
  linarith only [h,h₂,mul_le_mul_of_nonneg_right h₁ (log_natCast_nonneg m)]
end ChenLoghat.Wide.Allowance.MenuProof
end
end

/- LoghatBoundsGross -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance.MenuProof
open Real Finset SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (g v)
open Second.Frames.Window.RatFee (gQ sigma sigma_cast)
open Second.Frames.Window.Bounds.Band (vQ v_cast)
open Second.Early (shortLog)
open Mixed (main alpha beta poly disc rate)
variable {I J K P : List ℕ} {z : ℝ} {k m N p : ℕ} {t : Line}
set_option maxHeartbeats 2500000 in
theorem line (F : Cover z P) (hf : accepts P I J k t) (hk : k=0 ∨ k=2)
    (hi : P = K ++ (J ++ I)) : t.pays z :=
  (accepted hf).broader hk F hi (sum_ok hf.1)
set_option maxHeartbeats 2500000 in
def covers (P I J : List ℕ) (G R : ℕ) : Prop :=
  valid P I J ∧ (G:ℚ)/1000000 ≤ vQ I/vQ P * core 3 J ∧
    constQ P I J 3 0.074 + vQ I/vQ P * (0.5/vQ I) ≤ (R:ℚ)
set_option maxHeartbeats 2500000 in
theorem gross {G R : ℕ} (F : Cover z P) (hi : P = J ++ I)
    (hc : covers P I J G R) (he : Even N) (hl : 21 ≤ log N) (hz : z ≤ exp (log N/8)) :
    B .first N z * ((G:ℝ)/1000000 - rho N * (R:ℝ)) ≤ hS N z 1 := by
  obtain ⟨hf,ha,hc⟩ := hc
  have h := Mixed.broad_plain (k:=3) (by decide) F hi (sum_ok hf) he hl hz
  refine le_trans ?_ h
  rw [mul_assoc (B .first N z)]
  refine mul_le_mul_of_nonneg_left ?_ (B_pos (le_trans (by decide) (start_size hl)) _ _).le
  rw [mul_sub,mul_left_comm (v _ / _) (rho N)]
  apply sub_le_sub
  · have hv := (Rat.cast_le (K:=ℝ)).mpr ha
    rw [Rat.cast_mul,Rat.cast_div (vQ I),v_cast,v_cast,←(basic 3 J hf.1).1] at hv
    push_cast at hv
    exact hv
  apply mul_le_mul_of_nonneg_left _ (by unfold rho; positivity)
  have hp := pay_rate hf 3 1 0.074
  have hb := (Rat.cast_le (K:=ℝ)).mpr hc
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_div,v_cast,v_cast] at hb
  push_cast at hp hb
  rw [Real.log_one,mul_zero,zero_add] at hp
  rw [mul_add]
  exact le_trans (add_le_add hp le_rfl) hb
set_option maxHeartbeats 2500000 in
theorem from_test {cut : ℕ} (hl : (cut:ℝ)-1 ≤ z) (hu : z < cut)
    (hd : P.Nodup) (h₀ : ∀ p ∈ P, p < cut)
    (ha : ∀ i : Fin cut, i.val ∈ P ↔ i.val.Prime ∧ 3 ≤ i.val) :
    Cover z P := by
  refine ⟨hd,fun p => ?_⟩
  by_cases hp : p < cut
  · have hp' : (p:ℝ) ≤ z := by
      have hh : (p:ℝ)+1 ≤ cut := by exact_mod_cast (show p+1 ≤ cut from hp)
      linarith only [hl,hh]
    exact (ha ⟨p,hp⟩).trans (by simp only [hp',and_true])
  have hh : z < (p:ℝ) := hu.trans_le (Nat.cast_le.mpr (not_lt.mp hp))
  exact iff_of_false (fun h => hp (h₀ p h)) (fun h => hh.not_ge h.2.2)
set_option maxHeartbeats 2500000 in
theorem density (F : Cover z P) (N : ℕ) {u : ℚ} (hu : u ≤ vQ P) :
    (u:ℝ) ≤ V N z := by
  refine le_trans ?_ (F.minimal N)
  rw [←v_cast]
  exact (Rat.cast_le (K:=ℝ)).mpr hu
end ChenLoghat.Wide.Allowance.MenuProof
end
end

/- LoghatDeepCore -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open Second.Early ShortBesselRow
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board} {r : ShortBesselRow}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def divisorCount (t : Finset ℕ) := ∏ p ∈ t, (p-1:ℕ)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma count_eq (h : ∀ p∈s,p.Prime) : divisorCount s = (level s).totient := by
  rw [card_level h]
  exact prod_congr rfl fun p hp => (Nat.totient_prime (h p hp)).symm
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def sample (r : ShortBesselRow) (s : Finset ℕ) (k : ℕ) : ℚ :=
  ∑ t ∈ (univ : Finset s).powerset,
    (supportMultiplicity t:ℚ) * (r.C+r.H*shortLog (level (blockPrimes t)))^k
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem sample_read (r : ShortBesselRow) (h : ∀ p∈s,p.Prime) (k : ℕ) :
    (∑ ψ : DirichletCharacter ℂ (level s), ((r.C:ℝ)+(r.H:ℝ)*log (ψ.conductor:ℝ))^k) ≤
      (sample r s k:ℝ) := by
  have hC : 0 ≤ (r.C:ℝ) := by unfold C; push_cast; positivity
  have hH : 0 ≤ (r.H:ℝ) := by unfold H; push_cast; positivity
  refine (baseMoment_support (s:=s) hC hH h k).trans ?_
  unfold sample
  rw [Rat.cast_sum]
  refine sum_le_sum fun t _ => ?_
  push_cast
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (add_nonneg hC (mul_nonneg hH (log_natCast_nonneg _))) ?_ k) (by positivity)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (short_log_read (level_pos fun p hp => h p (blockPrimes_subset _ hp))) hH)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
structure Family where
  base : List ℕ
  levels : List ℕ
  three : 3 ∈ base
  primes : ∀ p ∈ base, p.Prime ∧ 3 ≤ p
namespace Family
variable (e : Family)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
abbrev S (e : Family) : Finset ℕ := e.base.toFinset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def root (e : Family) : e.S := ⟨3,List.mem_toFinset.mpr e.three⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def blocks (e : Family) := (univ : Finset e.S).powerset.filter fun t => e.root ∈ t
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def idx (t : Finset e.S) : ℕ := e.levels.idxOf (level (blockPrimes t))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def data (r : ShortBesselRow) (k : ℕ) (t : Finset e.S) : ℚ :=
  (↑(((if k = 2 then r.e2 else r.e4)[e.idx t]?).getD 0):ℚ)/shortScale
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def reads (r : ShortBesselRow) : Prop :=
  (2*r.H ≤ r.C ∧ SpectralChen.Resolvent.Finite.prec < r.horizon * negLower r.tick 64) ∧
  ∀ t∈e.blocks, 2*r.H ≤ e.data r 2 t ∧ (e.data r 2 t)^2 ≤ e.data r 4 t ∧
    sample r (blockPrimes t) 2 ≤ divisorCount (blockPrimes t)*(e.data r 2 t)^2 ∧
    sample r (blockPrimes t) 4 ≤ divisorCount (blockPrimes t)*(e.data r 4 t)^2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma inside (t : Finset e.S) : ∀ p ∈ blockPrimes t, p.Prime :=
  fun _ h => (e.primes _ (List.mem_toFinset.mp (blockPrimes_subset _ h))).1
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def value (r : ShortBesselRow) (k : ℕ) (t : Finset e.S) : ℝ :=
  if e.root ∈ t then (e.data r k t:ℝ)
  else ((r.C:ℝ)+(r.H:ℝ)*log (level e.S))^(k/2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma point (t : Finset e.S) (h : e.root ∈ t) : t ∈ e.blocks :=
  mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),h⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma level_pos' : 0 < level e.S :=
  level_pos fun p hp => (e.primes p (List.mem_toFinset.mp hp)).1
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma floor (h : e.reads r) (t : Finset e.S) : 2*(r.H:ℝ) ≤ e.value r 2 t := by
  unfold value
  split
  · rename_i hp
    exact_mod_cast (h.2 t (e.point t hp)).1
  rw [show 2/2 = 1 from rfl,pow_one]
  have hn : 0 ≤ (r.H:ℝ) := by unfold H; push_cast; positivity
  exact le_add_of_le_of_nonneg (by exact_mod_cast h.1.1)
    (mul_nonneg hn (log_natCast_nonneg _))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma positive (k : ℕ) (t : Finset e.S) : 0 ≤ e.value r k t := by
  unfold value
  split
  · unfold data
    push_cast
    positivity
  have hH : 0 ≤ (r.H:ℝ) := by unfold H; push_cast; positivity
  exact pow_nonneg (add_nonneg (by unfold C; push_cast; positivity)
    (mul_nonneg hH (log_natCast_nonneg _))) _
end Family
end Second.Frames.Window.Deep
end
end

/- LoghatDeepFinish -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
variable {I J : List ℕ} {c y : ℝ}
namespace Blend
variable {G : ℕ → ℝ}
set_option maxHeartbeats 1200000 in
theorem variable_net {a : ℝ} (ha : 0 < a) (g : Gate G y) {δ v κ : ℝ} (hn : 0 < N) (hl : 2 ≤ log N) (hk : 0 ≤ κ)
    (hmax : (log N - 0.836) * 0.6964 ≤ κ*log N)
    (hc : 1 ≤ z ∧ z ≤ y ∧ 3*(N:ℝ)/4 ≤ z*y^3)
    (hnet : δ * B .first N z ≤ hS N z 1 - debit N z G - charge N z G)
    (hd : 0 ≤ δ) (hv : v ≤ V N z)
    (hcost : 6*κ < a*log N*(δ*v)) :
    (N:ℝ)/(a*log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hL : 0 < log N := by linarith only [hl]
  have h := hnet.trans (net_count g hl hk hmax hc)
  rw [B] at h
  have hp : (0:ℝ) < N := by positivity
  rw [div_lt_iff₀ (by positivity)]
  by_contra! hfalse
  linarith only [mul_le_mul_of_nonneg_right hfalse hk, mul_lt_mul_of_pos_right hcost hp,
    mul_le_mul_of_nonneg_right h (mul_nonneg ha.le hL.le),
    mul_le_mul_of_nonneg_right hv (mul_nonneg ha.le (mul_nonneg (mul_nonneg hp.le hL.le) hd))]
end Blend
end ChenLoghat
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
open ChenLoghat.Blend (debit ramp charge variable_net ramp_gate)
namespace Band
variable {b : Band} {u : Budget}
namespace Step
variable (x : b.Step N d)
set_option maxHeartbeats 2250000 in
theorem combined_at {a : ℝ} (ha : 0 < a) (e : b.Exact) (hc : u.check b = true)
    {A D G R δ κ f : ℝ}
    (hg : B .first N (exp b.Z) * (G - rho N * R) ≤ hS N (exp b.Z) 1)
    (ho : debit N (exp b.Z) (ramp x.pane) + B .first N (exp b.Z) * inactiveMark N b.outside.toFinset/2 ≤
      B .first N (exp b.Z) * (A + rho N * D))
    (hr : charge N (exp b.Z) (ramp x.pane) ≤ B .first N (exp b.Z) *
      (u.reflected b N d + inactiveMark N b.outside.toFinset/2))
    (hf : f ≤ V N (exp b.Z))
    (hR : D + R ≤ u.reserve) (hG : (u.cash:ℝ)/100000000000 + A + δ ≤ G)
    (hk : 0 ≤ κ) (hd : 0 ≤ δ)
    (hmax : (log N - 0.836) * 0.6964 ≤ κ*log N)
    (hmin : 6*κ < a*log N*(δ*f)) :
    (N:ℝ)/(a * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hn : 4 ≤ N := le_trans (by decide) x.size
  have gate := ramp_gate x.pane (by rw [x.low]; positivity)
  apply variable_net (δ:=δ) (κ:=κ) ha gate (by omega) (by linarith only [x.lower]) hk hmax
    (x.cutoff e) _ hd hf hmin
  have hb := (B_pos hn .first (exp b.Z)).le
  have hρ : 0 ≤ rho N := by unfold rho; positivity
  have h₁ := mul_le_mul_of_nonneg_left (u.bound x hc) hb
  have h₂ := mul_le_mul_of_nonneg_left hG hb
  have h₃ := mul_le_mul_of_nonneg_left hR (mul_nonneg hb hρ)
  linarith only [hg,ho,hr,h₁,h₂,h₃]
end Step
end Band
end Second.Frames.Window.Bounds
end
end

/- LoghatDeepClipped -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open Second.Early ShortBesselRow
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board} {r : ShortBesselRow}
open Bounds (Band fixed)
namespace Clipped
open ChenLoghat.Dyn (Atom atomBand atomBand_iff atomBand_nodup)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def listing (a b : ℕ) : List ℕ := ((atomBand a b).map Atom.p).reverse
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma listed {a b : ℕ} (hb : b ≤ 524288) :
    p ∈ listing a b ↔ a < p ∧ 3 ≤ p ∧ p.Prime ∧ p ≤ b := by
  rw [listing,List.mem_reverse,atomBand_iff hb]
  tauto
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma listed_unique (a b : ℕ) : (listing a b).Nodup :=
  List.nodup_reverse.mpr (atomBand_nodup a b)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def test (b : Band) : Prop :=
  12 ≤ b.top ∧ b.top ≤ b.first ∧ b.first ≤ b.x.U ∧ b.x.U ≤ 10000 ∧
  b.P = listing 11 b.x.U ∧ b.inside ++ fixed = listing 2 (b.top-1) ∧
  (∀ p ∈ b.outside,b.top ≤ p) ∧
  (∀ i : Fin (b.first-b.top), ¬ (b.top+i.val).Prime)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
instance (b : Band) : Decidable (test b) := by unfold test; infer_instance
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma correct {b : Band} (h : test b) : b.mask := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh⟩ := h
  have hu : b.x.U ≤ 524288 := by omega
  have ht : b.top-1 ≤ 524288 := by omega
  refine ⟨ha,hb,hc,hd,he.symm ▸ listed_unique _ _,hf.symm ▸ listed_unique _ _,?_,hg,?_,?_⟩
  · intro p hp
    rw [he,listed hu] at hp
    exact ⟨hp.2.2.1,hp.1,hp.2.2.2⟩
  · intro p hp
    rw [hf,listed ht] at hp
    omega
  intro i hp
  rw [he,hf,listed hu,listed ht]
  refine ⟨fun h => ⟨h,by omega,hp,by omega⟩,fun h hu => ⟨by omega,h,hp,by omega⟩,?_⟩
  intro hl
  by_contra! hn
  have h₀ := hh ⟨i.val-b.top,by omega⟩
  exact h₀ (by simpa only [Nat.add_sub_of_le hl] using hp)
end Clipped
end Second.Frames.Window.Deep
end
end

/- LoghatDeepMean -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open Second.Early ShortBesselRow
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board} {r : ShortBesselRow}
namespace Family
variable (e : Family)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem second_read (h : e.reads r) (k : ℕ) (hp : k=2 ∨ k=4) (t : Finset e.S) :
    (∑ ψ : DirichletCharacter ℂ (level (blockPrimes t)),
        ((r.C:ℝ)+(r.H:ℝ)*log (ψ.conductor:ℝ))^k) ≤
      ((level (blockPrimes t)).totient:ℝ)*(e.value r k t)^2 := by
  unfold value
  split
  · rename_i h₃
    have hr := h.2 t (e.point t h₃)
    refine (sample_read r (e.inside t) k).trans ?_
    rw [← count_eq (e.inside t)]
    rcases hp with rfl|rfl
    · exact_mod_cast hr.2.2.1
    · exact_mod_cast hr.2.2.2
  have hB : 0 ≤ (r.C:ℝ) := by unfold C; push_cast; positivity
  have hJ : 0 ≤ (r.H:ℝ) := by unfold H; push_cast; positivity
  have hk := level_pos (e.inside t)
  have hlev := Nat.le_of_dvd e.level_pos' (block_level_dvd t)
  have hsum : (∑ ψ : DirichletCharacter ℂ (level (blockPrimes t)),
        ((r.C:ℝ)+(r.H:ℝ)*log (ψ.conductor:ℝ))^k) ≤
      (∑ _ψ : DirichletCharacter ℂ (level (blockPrimes t)),
        ((r.C:ℝ)+(r.H:ℝ)*log (level e.S))^k) := by
    refine sum_le_sum fun ψ _ => ?_
    have hc := Nat.pos_of_dvd_of_pos ψ.conductor_dvd_level hk
    have hcl := (Nat.le_of_dvd hk ψ.conductor_dvd_level).trans hlev
    have hlog := log_le_log (by exact_mod_cast hc) (by exact_mod_cast hcl :
      (ψ.conductor:ℝ) ≤ level e.S)
    exact pow_le_pow_left₀ (add_nonneg hB (mul_nonneg hJ (log_natCast_nonneg _)))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog hJ)) _
  refine hsum.trans_eq ?_
  let : NeZero (level (blockPrimes t)) := ⟨hk.ne'⟩
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,← pow_mul]
  rw [show k / 2 * 2 = k from by omega]
open SpectralChen.Intervals.Fourier (mass spacing)
variable {a : ℝ}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem known_shelf (hr : e.reads r) (hn : 0 < N) (hz : 2 ≤ c.z) (ha : a ≤ log N)
    (hc : ∀ d, c.T5 d (r.H:ℝ) (r.C:ℝ))
    (hm : mass (c.short N) ≤ (r.S:ℝ))
    (hs : spacing (c.short N) c.Q ≤ (r.T:ℝ)*exp c.endpoint) :
    Shelf c N e.S a (r.C:ℝ) (r.H:ℝ) (r.S:ℝ) (r.T:ℝ)
      (e.value r 2) (e.value r 4) := by
  refine ⟨hn,hz,ha,?_,?_,?_,?_,e.floor hr,e.positive 4,
    e.second_read hr 2 (Or.inl rfl),e.second_read hr 4 (Or.inr rfl),
    hc,hm,hs⟩
  all_goals
    simp only [C,H,ShortBesselRow.S,T]
    push_cast
    positivity
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def coeff (t : Finset e.S) : ℚ :=
  (∏ p∈t,1/((p.val:ℚ)-2)) * (∏ p∈(univ\t),((p.val:ℚ)-3)/((p.val:ℚ)-2))*
    divisorCount (blockPrimes t)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem coeff_eq (t : Finset e.S) : (e.coeff t:ℝ) =
    blockWeight t*((level (blockPrimes t)).totient:ℝ) := by
  unfold coeff blockWeight
  rw [count_eq (e.inside t)]
  push_cast
  rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem omitted (t : Finset e.S) (h : e.root ∉ t) : blockWeight t = 0 := by
  unfold blockWeight
  have hp : e.root ∈ (univ\t) := mem_sdiff.mpr ⟨mem_univ _,h⟩
  rw [prod_eq_zero hp (by norm_num [root]),mul_zero]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem coeff_nonneg (t : Finset e.S) : 0 ≤ (e.coeff t:ℝ) := by
  unfold coeff
  push_cast
  have hp : ∀ p : e.S, (3:ℝ) ≤ p.val := fun p => by
    exact_mod_cast (e.primes p.val (List.mem_toFinset.mp p.property)).2
  refine mul_nonneg (mul_nonneg (prod_nonneg fun p _ => ?_) (prod_nonneg fun p _ => ?_)) (by positivity)
  · exact div_nonneg one_pos.le (by linarith [hp p])
  exact div_nonneg (sub_nonneg.mpr (hp p)) (by linarith [hp p])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem wave_read (hr : e.reads r) : exp (r.endLog:ℝ) ≤ (r.wave:ℝ) := by
  unfold endLog wave
  push_cast
  exact (exp_lt_integer (by decide : 0 < 64) hr.1.2).le
end Family
end Second.Frames.Window.Deep
end
end

/- LoghatDeepCost -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open Second.Early ShortBesselRow
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board} {r : ShortBesselRow}
namespace Family
variable (e : Family)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def price (r : ShortBesselRow) (t : Finset e.S) : Vec :=
  rate r.H (e.data r 2 t) (e.data r 4 t)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def mainTerm (r : ShortBesselRow) (t : Finset e.S) : Vec :=
  scale (e.coeff t * shortRootUp r.S) (e.price r t)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def smallTerm (r : ShortBesselRow) (t : Finset e.S) : Vec :=
  scale (e.coeff t * shortRootUp (r.T*r.wave) * leg (level (blockPrimes t))) (e.price r t)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def X (r : ShortBesselRow) : Vec := ∑ t ∈ e.blocks, e.mainTerm r t
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def Y (r : ShortBesselRow) : Vec := ∑ t ∈ e.blocks, e.smallTerm r t
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem amount_sum (r : ShortBesselRow) (L R : ℚ) :
    amount (e.X r) (e.Y r) L R =
      ∑ t ∈ e.blocks, amount (e.mainTerm r t) (e.smallTerm r t) L R := by
  unfold amount X Y
  rw [sum_dot,sum_dot,Rat.cast_sum,Rat.cast_sum,sum_add_distrib]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem component {L R : ℚ} (hr : e.reads r) (t : Finset e.S) (ht : t ∈ e.blocks)
    (hL : log l ≤ (L:ℝ)) (hR : √(1/(l:ℝ)) ≤ (R:ℝ)) :
    blockWeight t*((level (blockPrimes t)).totient:ℝ)*
      √((r.S:ℝ)+(r.T:ℝ)*exp (r.endLog:ℝ)/((level (blockPrimes t):ℝ)*l))*
      middleP (r.H:ℝ) (e.value r 2 t) (e.value r 4 t) (log l) ≤
        amount (e.mainTerm r t) (e.smallTerm r t) L R := by
  have h₃ := (mem_filter.mp ht).2
  have hJ : 0 ≤ (r.H:ℝ) := by unfold H; push_cast; positivity
  have h2 : 0 ≤ (e.data r 2 t:ℝ) := by
    have hv := e.positive (r:=r) 2 t
    simpa only [value,ite_eq_left h₃] using hv
  have hP := middleP_nonneg (R₄:=(e.data r 4 t:ℝ)) hJ h2 (log_natCast_nonneg l)
  have hp := rate_read hJ h2 (hr.2 t ht).2.1 hL
  have hu := root_read (e.wave_read hr) (level (blockPrimes t)) hR
  have hc := e.coeff_nonneg t
  rw [← e.coeff_eq]
  simp only [value,ite_eq_left h₃,mainTerm,smallTerm,price,← factor_eq]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hu hc) hp hP
    (mul_nonneg hc ((sqrt_nonneg _).trans hu))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem estimate {L R : ℚ} (hr : e.reads r)
    (hL : log l ≤ (L:ℝ)) (hR : √(1/(l:ℝ)) ≤ (R:ℝ)) :
    rawBlockCost (r.H:ℝ) (r.S:ℝ) (r.T:ℝ) (r.endLog:ℝ) (e.value r 2) (e.value r 4) l ≤
      amount (e.X r) (e.Y r) L R := by
  rw [e.amount_sum]
  unfold rawBlockCost
  rw [← sum_filter_add_sum_filter_not (s:=(univ : Finset e.S).powerset) (p:=fun t => e.root ∈ t)]
  refine add_le_of_le_of_nonpos (sum_le_sum fun t ht => e.component hr t ht hL hR) ?_
  exact le_of_eq (sum_eq_zero fun t ht => by
    rw [e.omitted t (mem_filter.mp ht).2]
    simp)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def fare (r : ShortBesselRow) (P : List ℕ) : ℚ := invoice (e.X r) (e.Y r) P
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem total_price (hr : e.reads r) (hd : P.Nodup) (h3 : ∀ p ∈ P, 3 ≤ p)
    (hs : σ P ≤ 1) :
    tariff P (rawBlockCost (r.H:ℝ) (r.S:ℝ) (r.T:ℝ) (r.endLog:ℝ)
      (e.value r 2) (e.value r 4)) ≤ (e.fare r P:ℝ) := by
  have pos : ∀ p ∈ P, 0 < p := fun p hp => lt_of_lt_of_le (by decide) (h3 p hp)
  have h : log (1:ℕ) ≤ ((0:ℚ):ℝ) := by simp
  have he := e.estimate hr h (R:=1) (by simp)
  rw [fare,invoice_read,tariff]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left he (main_nonneg2 h3)) ?_)
    (pairs_mono hd fun p hp q hq _ => e.estimate hr ?_ (leg_prod p q))
  · unfold lin
    exact List.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
      (e.estimate hr (short_log_read (pos p hp)) (leg_read p))
      (add_nonneg (sub_nonneg.mpr hs) (g_pos (h3 p hp)).1.le)
  rw [Nat.cast_mul,log_mul (by exact_mod_cast (pos p hp).ne') (by exact_mod_cast (pos q hq).ne'),
    Rat.cast_add]
  exact add_le_add (short_log_read (pos p hp)) (short_log_read (pos q hq))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem bound_expense (hr : e.reads r) (hc : c.endpoint = (r.endLog:ℝ))
    (hd : P.Nodup) (h3 : ∀ p ∈ P, 3 ≤ p) (hs : σ P ≤ 1) (a : ℝ) :
    tariff P (expense c a (r.H:ℝ) (r.S:ℝ) (r.T:ℝ)
        (e.value r 2) (e.value r 4)) ≤
      ((3*c.b/2)*exp (-a/2)*2.42) * (e.fare r P:ℝ) := by
  have hb := c.bpos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (e.total_price hr hd h3 hs) (by positivity))
  rw [← tariff_scale]
  refine tariff_mono hd h3 hs fun d _ => ?_
  rw [expense,hc,rawBlock_eq,← mul_assoc]
end Family
end Second.Frames.Window.Deep
end
end

/- LoghatDeepBoard -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open Second.Early ShortBesselRow
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board} {r : ShortBesselRow}
open Bounds
open Bounds.Band
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
structure Stage where
  b : Band
  e : Family
  inner : List ℕ
namespace Stage
variable {j : Stage}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def outer (j : Stage) := j.b.outside ++ j.inner
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def fit (j : Stage) : Prop :=
  j.inner ++ j.e.base = j.b.inside ++ fixed ∧
  (∀ p ∈ j.inner,p ∈ j.b.inside) ∧
  j.outer.Nodup ∧ ∀ p ∈ j.outer, p ∉ j.e.base
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
instance (j : Stage) : Decidable j.fit := by unfold fit; infer_instance
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma agree (m : j.fit) (h : j.b.Exact) (h₁ : j.b.top ≤ q) :
    adjust j.b.P q = adjust j.outer q := by
  have h₂ : q ∈ j.b.P ↔ q ∈ j.outer := by
    have hh : q ∉ j.b.inside := fun hp => (not_lt.mpr h₁)
      (h.initial _ (List.mem_append_left _ hp))
    have hf : q ∉ j.inner := fun hp => hh (m.2.1 _ hp)
    simp [P,outer,hh,hf]
  simp only [adjust,h₂]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma frame (m : j.fit) (h : j.b.Exact) :
    ∀ p, p ∈ j.inner++j.e.base ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp j.b.Z := by
  rw [m.1]
  exact h.to_frame
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem controls (m : j.fit) (h : j.b.Exact) (x : j.b.Step N d) :
    Setup (h.board x.pane) N j.e.S j.outer j.b.x.U j.b.gain := by
  have w := x.controls h
  refine ⟨m.2.2.1,?_,?_,w.cut,w.limit,w.positive,?_⟩
  · intro p hp
    have hmem : p ∈ j.b.P := by
      rcases List.mem_append.mp hp with h₁|h₁
      · exact List.mem_append_left _ h₁
      exact List.mem_append_right _ (m.2.1 _ h₁)
    obtain ⟨a,b,c,_⟩ := w.primes p hmem
    exact ⟨a,b,c,fun h₁ => m.2.2.2 p hp (List.mem_toFinset.mp h₁)⟩
  · intro p hp
    have hm : p ∈ j.b.inside++fixed := m.1 ▸
      (List.mem_append_right j.inner (List.mem_toFinset.mp hp))
    obtain ⟨h₁,h₂,h₃⟩ := (h.to_frame p).mp hm
    exact ⟨h₁,h₂,(h.initial _ hm).le.trans (h.start.trans h.stop),h₃⟩
  intro q hq
  rw [w.repr _ hq]
  exact agree m h (h.q_lower (show exp j.b.Z < q from (mem_filter.mp (mem_filter.mp hq).1).2.2))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def balanced (j : Stage) : Prop :=
  j.e.reads j.b.r ∧ j.b.r.tick = j.b.x.k ∧ RatFee.sigma j.outer ≤ 1 ∧
    0 ≤ j.e.fare j.b.r j.outer ∧
    RatFee.principal j.outer ≤ vQ j.inner * ((j.b.coeff:ℚ)/100000) ∧
    j.b.gainQ * ((3*((j.b.x.hi:ℚ)/64)/2) * (1/6) * 2.42) * j.e.fare j.b.r j.outer ≤
      vQ j.inner * j.b.error
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
instance (e : Family) (r : ShortBesselRow) : Decidable (e.reads r) := by
  unfold Family.reads
  infer_instance
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
instance (j : Stage) : Decidable j.balanced := by unfold balanced; infer_instance
end Stage
end Second.Frames.Window.Deep
end
end

/- LoghatDeepFund -/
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
namespace Stage
variable {j : Stage} {a : Board} {M : ℝ}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem running (f : j.balanced)
    (h : Setup a N j.e.S j.outer j.b.x.U j.b.gain) (hn : 0 < N)
    (he : a.endpoint = (j.b.r.endLog:ℝ)) (hb : a.b ≤ (j.b.x.hi:ℝ)/64) :
    j.b.gain * tariff j.outer (expense a (log N) (j.b.r.H:ℝ) (j.b.r.S:ℝ) (j.b.r.T:ℝ)
        (j.e.value j.b.r 2) (j.e.value j.b.r 4)) ≤
      v j.inner * ((j.b.error:ℝ) * rho N) := by
  obtain ⟨hr,_,hs,hnn,_,hh⟩ := f
  have hs' : σ j.outer ≤ 1 := by rw [← RatFee.sigma_cast]; exact_mod_cast hs
  have h₁ := j.e.bound_expense hr he h.unique h.three hs' (log N)
  have hL : exp (-(log N)/2) = rho N/6 := by
    rw [neg_div,exp_neg,exp_half,exp_log (by positivity),rho]
    ring
  rw [hL] at h₁
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hh
  rw [Rat.cast_mul,Rat.cast_mul,← gain,Rat.cast_mul (vQ j.inner),v_cast] at h₂
  norm_num at h₂
  have hpos : 0 ≤ rho N := by unfold rho; positivity
  have hg := zero_le_one.trans h.positive
  have hnn' : 0 ≤ (j.e.fare j.b.r j.outer:ℝ) := by exact_mod_cast hnn
  refine (mul_le_mul_of_nonneg_left h₁ hg).trans ?_
  have h₃ := mul_le_mul_of_nonneg_right h₂ hpos
  have h₄ := mul_le_mul_of_nonneg_right hb
    (show (0:ℝ) ≤ j.b.gain * rho N * (j.e.fare j.b.r j.outer:ℝ) by positivity)
  linarith only [h₃,h₄]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem funded (e : j.b.Exact) (f : j.balanced) (hm : 0 ≤ M)
    (h : Setup a N j.e.S j.outer j.b.x.U j.b.gain)
    (he : a.endpoint = (j.b.r.endLog:ℝ)) (hb : a.b ≤ (j.b.x.hi:ℝ)/64)
    (x : Shelf a N j.e.S (log N) (j.b.r.C:ℝ) (j.b.r.H:ℝ)
      (j.b.r.S:ℝ) (j.b.r.T:ℝ) (j.e.value j.b.r 2) (j.e.value j.b.r 4))
    (hp : j.b.gain*(a.L N (fun _ => 1)/((N:ℝ)/6)) ≤ M) :
    j.b.gain * eval a N j.e.S (fun n => markup N n j.outer) ≤ v j.inner * j.b.value N M := by
  have hs : σ j.outer ≤ 1 := by rw [← RatFee.sigma_cast]; exact_mod_cast f.2.2.1
  apply x.paid h (le_trans (by decide) (e.min.trans (e.start.trans e.stop))) hs hp
  have h₁ := running f h x.npos he hb
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr f.2.2.2.2.1
  rw [RatFee.principal_cast,Rat.cast_mul,v_cast] at h₂
  push_cast at h₂
  unfold Band.value
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hm]
end Stage
end Second.Frames.Window.Deep
end
end

/- LoghatDeepFast -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open Second.Early ShortBesselRow
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board} {r : ShortBesselRow}
open RatFee (principal sigma gQ)
open Bounds.Band (vQ)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
structure Sums where
  amount : ℚ
  weight : ℚ
  total : Vec
  extra : Vec
  cross : Vec
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def Sums.accum (f : ℕ → Vec) (p : ℕ) (s : Sums) : Sums :=
  ⟨gQ p + s.amount, s.weight - gQ p * (1-s.amount),
    f p + s.total, scale (gQ p) (f p) + s.extra, join (f p) s.total + s.cross⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def tabulate (f : ℕ → Vec) : List ℕ → Sums
  | [] => ⟨0,1,0,0,0⟩
  | p::P => (tabulate f P).accum f p
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def Sums.due (s : Sums) : Vec :=
  scale s.weight (pt 1 0) + (scale (1-s.amount) s.total + s.extra) + s.cross
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem tabulate_eq (f : ℕ → Vec) (P : List ℕ) :
    tabulate f P = ⟨sigma P,principal P,(P.map f).sum,
      (P.map fun p => scale (gQ p) (f p)).sum,pairsVec f P⟩ := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    rw [tabulate,ih,Sums.accum,principal,pairsVec]
    simp only [RatFee.sigma,List.map_cons,List.sum_cons]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma adjust_sum (f : ℕ → Vec) (u : ℚ) (P : List ℕ) :
    scale u (P.map f).sum + (P.map fun p => scale (gQ p) (f p)).sum =
      (P.map fun p => scale (u + gQ p) (f p)).sum := by
  induction P with
  | nil => simp [scale]
  | cons p P ih =>
    simp only [List.map_cons,List.sum_cons,←ih]
    ext <;> simp [scale] <;> ring
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem due_eq (f : ℕ → Vec) (P : List ℕ) : (tabulate f P).due = allVec f P := by
  rw [tabulate_eq,Sums.due,allVec]
  dsimp only
  rw [adjust_sum]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def fastFare (j : Stage) :=
  dot (j.e.X j.b.r) (tabulate (single false) j.outer).due +
    dot (j.e.Y j.b.r) (tabulate (single true) j.outer).due
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def fastBalance (j : Stage) : Prop :=
  j.e.reads j.b.r ∧ j.b.r.tick = j.b.x.k ∧ (tabulate (single false) j.outer).amount ≤ 1 ∧
    0 ≤ fastFare j ∧
    (tabulate (single false) j.outer).weight ≤ vQ j.inner * ((j.b.coeff:ℚ)/100000) ∧
    j.b.gainQ * ((3*((j.b.x.hi:ℚ)/64)/2) * (1/6) * 2.42) * fastFare j ≤
      vQ j.inner * j.b.error
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
instance (j : Stage) : Decidable (fastBalance j) := by unfold fastBalance; infer_instance
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem fast_checked (j : Stage) (h : fastBalance j) : j.balanced := by
  unfold fastBalance fastFare at h
  simp only [due_eq] at h
  simp only [tabulate_eq] at h
  exact h
end Second.Frames.Window.Deep
end
end

/- LoghatWingFor37b -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Stretch.For37b
open Rates37
open Real ChenLoghat.Blend SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
local instance panel : Panel 159 :=
  ⟨Beam.sheet37b, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def roof : ℕ := 0x1756661c7c7e5c70000000171e5e26f1c4481000000016e6338f49c7ed8000000016ade7ee50be1e3000000016757a69f7cf4160000000163ceafe9fdadb60000000160439457562b01000000015cb64e5402feda000000015926e1666dd0e50000000155953fc4494f93000000015201693220fca1000000014e6b736d1545dc000000014ad35b127c0cec0000000147390a17f2fb8b00000001439c8b7a5619a1000000013ffdd5c699fa9a000000013c5ceb9e515a210000000138b9d56a0239f8000000013514863b697aec00000001316cfeb0f98faf000000012dc3610fd94e7b000000012a17ab9484e01c000000012669c9896d95260000000122b9b8d8363d38000000011f0788affae2c4000000011b534748d73c6000000001179cf14e95a6bd0000000113e496b6bbc8dd00000001102a39dc05b01d000000010c6ddd98de35320000000108af96671ef5190000000104ef655c1f79e100000001012d7d2840cf8000000000fd69d19ea11bba00000000f9a4538a44d55900000000f5dd0115e37f9000000000f213fcd5e9a86500000000ee494cc95f848300000000ea7d19d42f717400000000e6af76be09175f00000000e2e05b75877dbb00000000df0fef8dc9819700000000db3e71b84a978100000000d76bc4510789b000000000d397fe0ffd1d0b00000000cfc3586a42821c00000000cbedd96dc8141a00000000c817c47f00e27600000000c44140385c840f00000000c06a733ceb603200000000bc93a9783a5b9d00000000b8bcf5e99548ed00000000b4e69e253d1bd200000000b110dc49854ba600000000ad3bf2b86be07d00000000a96817a058c0e800000000a595a1d34d787000000000a1c4dcee19ae5f000000009df625bf708d77000000009a29c8055c2a9c000000009660250f169a4e00000000929998fa85a03b000000008ed6884436e660000000008b17392cdd36f300000000875c304175d5370000000083a5de78bcaf73000000007ff4ade20fce38000000007c4920c4a5502b0000000078a3b73a13a202000000007504ff0ff2bb6d00000000716d73d4248adc000000006ddda6b129168d000000006a5614380c03d70000000066d75b1bfa7f3f000000006361fb799902be000000005ff68d2bcc2d68000000005c958a66d41d2b00000000593f7a42e6c1ed0000000055f4e844a44ab60000000052b669cc312519000000004f8479ea6fdf34000000004c5fa5071408a50000000049486aa0e387be00000000463f4902bef2f2000000004344bda394455b0000000040593b6e4a5525000000003d7d43515306ad000000003ab132cc68e8310000000037f576fdeac16000000000354a64a0ed70620000000032b05a3b7803d8000000003027a27684ffe5000000002db085e468f2ef000000002b4b663097e39f0000000028f874a5968f010000000026b7ef9d87f6c100000000248a268073bab600000000226f1a7f843dc0000000002066f122e77634000000001e71c34207dadb000000001c8f8bcb7d3707000000001ac05737cbbab600000000190417ce59cd1800000000175ab4da3848fb0000000015c41184bf8dc200000000143ff5cfb1bf2f0000000012ce3b0c14382400000000116e9646b11f4f000000001020c4824176dd000000000ee4758bbbc829000000000db94745d07282000000000c9ed087b52ec3000000000b94a2c9290139000000000a9a54e25338110000000009af5fe8a260cf0000000008d34b3fe5c8e90000000008058f0fca37500000000007459f10be809b000000000692ef3c0ac0c80000000005ecf73ea46db900000000055332525f596c0000000004c515bf9691520000000004421690bf96d50000000003c9aa30b2fe8300000000035b4a3dc873520000000002f6702d555d3100000000029a9e121cc24700000000024747b50ac6db0000000001fbe7aa4fa2150000000001b8055cf23b5b00000000017b207eafd301000000000144be80b39d000000000001146f6d37c0550000000000e9beb80569840000000000c43c29b19b3d0000000000a37ed0f6f5ae0000000000871a3363369e00000000006ea578ec023e000000000059c058865b250000000000480aa8b79bdc00000000003928f336685f00000000002cc69c537f7800000000002294c826ae5900000000001a494bcdfea7000000000013a032c91dff00000000000e5b0124d75e00000000000a4117097483000000000007205f8ff96e000000000004cbf00c7c530000000000031bf13ede0e000000000001ed086e335b00000000000120ac0ca5580000000000009d64508bad0000000000004e20eefae400000000000022350c86f80000000000000c987836b40000000000000380339341000000000000008db4b1520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def toll (i : ℕ) := lane32 0x8a85330087f420008568be0082e31300806325007de8fa007b74970079060300769d4500743a610071dd5f006f8644006d3517006ae9de0068a49e0066655f00642c270061f8fb005fcbe2005da4e3005b84040059694b005754bd0055466300533e4000513c5d004f40c0004d4b6d004b5c6c004973c3004791770045b58f i
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem paid : ∀ i : Fin 32, billed roof (2337+i.val) (toll i.val) := by
  unfold billed
  decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem auditA : ∀ t : Fin 35, covers Rates37.fee roof t.val = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem auditB : ∀ t : Fin 35, covers Rates37.fee roof (t.val+35) = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem auditC : ∀ t : Fin 35, covers Rates37.fee roof (t.val+70) = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem accepted : Sieve Rates37.fee (159+18) roof :=
  combine (by decide +kernel) (by decide +kernel) auditA auditB auditC
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem high_cell {c : Cell} {Z v : ℝ} {d N : ℕ} (hn : 28 ≤ N) (hlo : 64*log N ≤ d)
    (hhi : (d:ℝ) ≤ 64*log N+1) (hd₀ : 2337 ≤ d) (hd : d ≤ 2368) (hz : Z ≤ 53/16)
    (hy : c.Y = 822/64) (ht : c.h = 42/64) (hb : c.b ≤ 37) :
    moment c N (wing N Z (632/64) v) (SignedReflection.Reciprocal.Micro.test N) ≤
      ((toll (d-2337):ℝ)/1000000000) * B .first N (exp Z) := by
  have hpf : Profile c := by
    constructor
    · constructor
      · change c.Y = ((780+42:ℕ):ℝ)/64
        norm_num [hy]
      · change c.h = ((42:ℕ):ℝ)/64
        norm_num [ht]
    change c.b ≤ ((37:ℕ):ℝ)
    simpa using hb
  have hm := paid ⟨d-2337, by omega⟩
  dsimp only at hm
  rw [Nat.add_sub_of_le hd₀] at hm
  have gg : Control c d Rates37.fee Rates37.coeff roof := ⟨hd,hpf,accepted,Rates37.verified⟩
  exact pay gg ⟨by linarith,hlo,by omega⟩ hhi hz hm
end SignedReflection.Reciprocal.Micro.Joint.Stretch.For37b
end
end

/- LoghatBoundsClose37b -/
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
open SignedReflection.Reciprocal.Micro.Joint.Stretch
open ChenLoghat.Wide
open ChenLoghat.Blend (ramp)
namespace Case37b
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun d => For37b.toll (d-2337),1028666,26695368520⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 36 ≤ log N ∧ log N ≤ 37 :=
  x.logs (by change (36:ℝ)*64+1 ≤ 2337; norm_num)
    (by change (2368:ℝ) ≤ 37*64; norm_num)
set_option maxHeartbeats 2250000 in
lemma base : x.pane.Y = 822/64 ∧ x.pane.h = 42/64 := by
  change panel.y = _ ∧ panel.h = _
  norm_num [Band.y,Band.h,panel,sheet37b]
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z53 (ramp x.pane) + B .first N z53 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z53 * (7259283148/10000000000 + rho N * (10276443624897268/10000000000)) := by
  have hl := logs x
  have ht := (base x).2
  have hy := (base x).1
  have h₃ := ChenLoghat.Rough.price1021_37 (z:=z53) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z53_range.2
  exact x.ordinary (aq:=14403626093) (dq:=20386407887345987) exact_panel Allowance.good34
    (below53 (by linarith only [hl.1])) Ticks.Rates37b.ledger_ok Ticks.Rates37b.squares
    (by decide +kernel) hy ht (by decide +kernel) (by decide +kernel) h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z53 (ramp x.pane) ≤ B .first N z53 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  have hb : x.pane.b ≤ 37 := by
    change (d:ℝ)/64 ≤ 37
    have ht : (d:ℝ) ≤ 2368 := x.ceiling
    linarith only [ht]
  apply x.charged complete ChenTent.lines checked (t:=100)
    (by change (632:ℝ)/64 ≤ 100; norm_num)
    (by change (2368:ℝ)/64 - _ - 2*((780:ℝ)/64) ≤ _; norm_num)
  exact For37b.high_cell (c:=x.pane) (Z:=53/16) (v:=100) (le_trans (by decide) x.size)
    x.hi x.lo x.start x.stop le_rfl (base x).1 (base x).2 hb
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross53 he (by linarith only [hl.1])
  refine x.combined (κ:=6808/10000) (δ:=7100/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density53 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (1028666:ℝ)
    norm_num
  · change (26695368520:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · linarith only [hl.2]
  linarith only [hl.1]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2337:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2368) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case37b
end Second.Frames.Window.Bounds
end
end

/- LoghatWingFor37a -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Stretch.For37a
open Rates37
open Real ChenLoghat.Blend SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
local instance panel : Panel 159 :=
  ⟨Beam.sheet37a, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def roof : ℕ := 0x183dfe60a23711000000001803e988c0160e0000000017c9af68f4fd1730000000178f50fc1f1558700000001754cf116ef18500000000171a27e510834f2000000016df5debfe9bf80000000016a47024dd06108000000016695cff1f7cf0d0000000162e261144a787d000000015f2ca5c2c1c1a9000000015b7496c09fdbc80000000157ba4e308701620000000153fdc539939e3e00000001503ee19ad5c196000000014c7dc24bfb65040000000148ba4fd8d03b1b0000000144f48a3d0abfcd00000001412c77830475ec000000013d621fe674bfb80000000139957d04ea8c9c0000000135c68b530df1960000000131f56bb54d085c000000012e2202408ffa03000000012a4c69f06fb18b000000012674a37323f1c400000001229ab923539467000000011ebe961dcbffdd000000011ae03fd7ecead70000000116fff7720a12ed00000001131d7c0bebb626000000010f38cbac9dc5f5000000010b5219a1bde29500000001076974c6a4bba200000001037ee228e7804200000000ff9287d27642f200000000fba4813f7a70f600000000f7b4c37128501900000000f3c378fc732baf00000000efd095deb0432600000000ebdc1f8147034100000000e7e6569297f68f00000000e3ef595cb2312f00000000dff7355d158ce100000000dbfe0c88f5f39b00000000d80406edee7a9e00000000d4093244722a7400000000d00dbb2c4dab5100000000cc11c4cebe6c9b00000000c8157c7d3b27fb00000000c4190df78a393800000000c01cb71abc76c300000000bc20b4303b6f1100000000b82540ef9e164300000000b42a9ba5530fce00000000b031093778258000000000ac38da235e478100000000a8423d2a9f9b3200000000a44d94f471d32400000000a05b26c72147f3000000009c6b734527256e00000000987ed10e2efe6c0000000094959950979d270000000090b07d830e22ab000000008ccfe143ffea980000000088f403213da8a800000000851d78031b7e6500000000814cc9ff8eb86e000000007d82668676b7cb0000000079beeb3a6cf7a6000000007602dc9b52dfd500000000724edd083efe2d000000006ea39f0dda1dab000000006b0190cc836bd800000000676927e8285b820000000063daee06d66cd50000000060579d7496dc5c000000005cdfc72eb130f5000000005973cfcdc3eb1f00000000561451456aca6a0000000052c1dfc775c835000000004f7cf811cf41aa000000004c462c5202008c00000000491e0148c029fd000000004604e9eb9f0c0d0000000042fb59dcb3540d000000004001b2a5b03adb000000003d187a88d4bbb8000000003a40287a0a7ca0000000003779137d76cd460000000034c3aa9d3a7c5300000000322041389a62c2000000002f8f2c24d62a6a000000002d10b7275c3d1a000000002aa535d339cc4400000000284ceb0d0ed269000000002607f61df6c04e0000000023d68c9296794f0000000021b8c53bc3d7a8000000001faee73890ce02000000001db8e7df6f1b9e000000001bd6abd23cbe40000000001a0825e8d1162100000000184d42969e0f780000000016a5f0459c674700000000151201973fae770000000013913986ccc9590000000012234d3cbaad670000000010c7eda6c7939a000000000f7ec5e2ce6d54000000000e477c8ccf6054000000000d219603e73673000000000c0c994b72be6c000000000b0812ac0f2fb4000000000a137bbf788c5300000000092e5910b9b7fc0000000008581dd9f09ea10000000007903adf3940b00000000006d6264df275a5000000000629501257d26f0000000005892b55b3e4240000000004f526014d484b00000000046cb356d28bc60000000003ef44e36a5e6700000000037c4e48ad8ba200000000031342f84bdd480000000002b39862370af500000000025cc74046ee1000000000020e4f76f2b7e70000000001c7a81d16eae3000000000188544042602c00000000014fd46bbab22f00000000011dae279a2d620000000000f164c589bdcd0000000000ca817eab0a9b0000000000a892063f40e300000000008b2711151b08000000000071d4b9d9850100000000005c35d44695b9000000000049e755840ecb00000000003a88fc00da7c00000000002dc2f1c3417e00000000002343530c651b00000000001abd4c83456d000000000013ea9a240d3200000000000e89bb52eb4300000000000a5ed455eac4000000000007345e98f4e7000000000004d9e14846c0000000000003258d238273000000000001f3a3e6bb37000000000001253ce4df1b000000000000a0942d4845000000000000505c136b9f000000000000238809e8480000000000000d18fb01d6000000000000039db222bb000000000000009079626e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def toll (i : ℕ) := lane32 0x8ffe25008d53a3008aaf08008810580085779b0082e4d700805812007dd152007b509e0078d5fd007661740073f30a00718ac5006f28ad006cccc7006a771b006827ad0065de8600639bab00615f24005f28f6005cf928005acfc20058acc80056904300547a3900526aaf005061ac004e5f38004c6357004a6e1200487f6e i
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem paid : ∀ i : Fin 32, billed roof (2305+i.val) (toll i.val) := by
  unfold billed
  decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem auditA : ∀ t : Fin 35, covers Rates37.fee roof t.val = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem auditB : ∀ t : Fin 35, covers Rates37.fee roof (t.val+35) = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem auditC : ∀ t : Fin 35, covers Rates37.fee roof (t.val+70) = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem accepted : Sieve Rates37.fee (159+18) roof :=
  combine (by decide +kernel) (by decide +kernel) auditA auditB auditC
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem high_cell {c : Cell} {Z v : ℝ} {d N : ℕ} (hn : 28 ≤ N) (hlo : 64*log N ≤ d)
    (hhi : (d:ℝ) ≤ 64*log N+1) (hd₀ : 2305 ≤ d) (hd : d ≤ 2336) (hz : Z ≤ 53/16)
    (hy : c.Y = 806/64) (ht : c.h = 42/64) (hb : c.b ≤ 37) :
    moment c N (wing N Z (632/64) v) (SignedReflection.Reciprocal.Micro.test N) ≤
      ((toll (d-2305):ℝ)/1000000000) * B .first N (exp Z) := by
  have hpf : Profile c := by
    constructor
    · constructor
      · change c.Y = ((764+42:ℕ):ℝ)/64
        norm_num [hy]
      · change c.h = ((42:ℕ):ℝ)/64
        norm_num [ht]
    change c.b ≤ ((37:ℕ):ℝ)
    simpa using hb
  have hm := paid ⟨d-2305, by omega⟩
  dsimp only at hm
  rw [Nat.add_sub_of_le hd₀] at hm
  have gg : Control c d Rates37.fee Rates37.coeff roof := ⟨hd,hpf,accepted,Rates37.verified⟩
  exact pay gg ⟨by linarith,hlo,by omega⟩ hhi hz hm
end SignedReflection.Reciprocal.Micro.Joint.Stretch.For37a
end
end

/- Shared square roster and logarithm bounds -/
section
namespace ChenLoghat.Wide.Allowance.SquareList
open Prices (Term modulus phi)
open ChenLoghat.Dyn (atomBand atomBand_iff Atom)
open SpectralChen.Resolvent.Finite (prec lower)

def roster (L H : ℕ) : List ℕ := (atomBand (L-1) (H-1)).map Atom.p
def know (a : ℕ) : List ℕ → ℕ → Bool
  | [],_ => true
  | p::ps,logs => decide (2 ≤ p ∧ a ≤ p ∧ p < 3000000 ∧
      p^2 * prec ≤ lower (logs % 2097152) 100000) && know a ps (logs >>> 21)
def paid (w : Plan) (L H logs codes : ℕ) : ℕ × ℕ :=
  let xs := build w (roster L H) logs codes
  ((xs.map Term.a).sum,(xs.map Term.b).sum)
lemma roof {m d : ℕ} (hd : 0 < d) : m ≤ (m+(d-1))/d*d := by
  have ht := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((m+(d-1))/d))
  rw [Nat.succ_mul] at ht
  omega
lemma valid {w : Plan} {ps : List ℕ} {logs codes : ℕ}
    (h : know w.first ps logs = true) :
    (build w ps logs codes).all (farValid w true) = true := by
  induction ps generalizing logs codes with
  | nil => rfl
  | cons p ps ih =>
    rw [know,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hp,ha,hb,hl⟩,h⟩ := h
    rw [build,List.all_cons,Bool.and_eq_true]
    refine ⟨?_,ih h⟩
    rw [farValid,decide_eq_true_eq]
    refine ⟨ha,hb,?_,hl,?_⟩
    · exact roof (Nat.mul_pos (show 0<p by omega) (show 0<p-1 by omega))
    · rw [Nat.add_mul]
      exact Nat.add_le_add_right (roof (by decide : 0 < 100000)) _
theorem priced {w : Plan} {L H logs codes a d : ℕ}
    (hL : 3 ≤ L) (hH : H ≤ 524288)
    (h : know w.first (roster L H) logs = true)
    (g : paid w L H logs codes = (a,d)) : FarSpan w true L H a d := by
  unfold paid at g
  rw [Prod.mk.injEq] at g
  obtain ⟨rfl,rfl⟩ := g
  intro N z F hn hz s hc
  apply farCollect F hn hz (List.all_eq_true.mp (valid h)) (fun q h => (hc q h).1)
  intro q hq
  obtain ⟨hp,hl,hu⟩ := hc q hq
  rw [indices,roster,atomBand_iff (by omega)]
  exact ⟨hp,by omega,by omega,by omega⟩
end ChenLoghat.Wide.Allowance.SquareList

end
