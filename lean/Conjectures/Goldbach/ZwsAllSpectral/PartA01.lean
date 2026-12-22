import Conjectures.Goldbach.ZwsAllSpectral.Seed
import Conjectures.Goldbach.ZwsAllSpectral.Blend01
import Mathlib
import Conjectures.Goldbach.ZwsAllSpectral.Common01

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- LoghatEnvelope -/
section
noncomputable section
namespace ChenLoghat
open Real
lemma log_envelope {x : ℝ} (h : 1 ≤ x) : log x ≤ (x-1)/√x := by
  have hp : 0 < x := zero_lt_one.trans_le h
  have hs := Real.self_le_sinh_iff.mpr (div_nonneg (Real.log_nonneg h) (by norm_num : (0:ℝ) ≤ 2))
  rw [Real.sinh_eq,Real.exp_neg,Real.exp_half,Real.exp_log hp] at hs
  have hu : 0 < √x := sqrt_pos.mpr hp
  apply le_trans (show log x ≤ √x - (√x)⁻¹ by linarith only [hs])
  apply le_of_eq
  rw [eq_div_iff hu.ne',sub_mul,inv_mul_cancel₀ hu.ne',mul_self_sqrt hp.le]
lemma hat_left {x : ℝ} (hx : shape x ≠ 0) :
    hat (log x - log xi) ≤ log (4*x) / a := by
  have hl := (shape_support hx).1
  have h := hat_pos_of_ne (x:=log x-log xi) (fun ht => hx (by simp [shape,ht]))
  rw [hat,max_eq_right (sub_nonneg.mpr ((div_le_one a_pos).mpr h.le)),
    log_mul (by norm_num) (by linarith),log_xi]
  rw [show 1 - |log x - (a-log 4)| / a = (a-|log x-(a-log 4)|)/a by rw [sub_div,div_self a_pos.ne'], div_le_div_iff_of_pos_right a_pos]
  linarith only [neg_le_abs (log x-(a-log 4))]
lemma hat_right {x : ℝ} (hx : shape x ≠ 0) :
    hat (log x - log xi) ≤ log ((3/4)/x) / a := by
  have hl := (shape_support hx).1
  have h := hat_pos_of_ne (x:=log x-log xi) (fun ht => hx (by simp [shape,ht]))
  rw [hat,max_eq_right (sub_nonneg.mpr ((div_le_one a_pos).mpr h.le)),
    log_div (by norm_num) (by linarith),log_div (by norm_num) (by norm_num),log_xi]
  rw [show 1 - |log x - (a-log 4)| / a = (a-|log x-(a-log 4)|)/a by rw [sub_div,div_self a_pos.ne'], div_le_div_iff_of_pos_right a_pos]
  linarith only [le_abs_self (log x-(a-log 4)),show log 3 = 2*a by unfold a;ring]
lemma left_shape {x : ℝ} (hx : shape x ≠ 0) :
    shape x * x ≤ 1.669*(x-1/4) := by
  have hl := (shape_support hx).1
  have hp : 0 < x := by linarith
  have ht := log_envelope (show 1 ≤ 4*x by linarith)
  have hs := scale_pos
  have ha := a_pos
  have hu : √(4*x) = 2*√x := by rw [sqrt_mul (by norm_num),show √(4:ℝ) = 2 by norm_num]
  calc
    shape x * x ≤ scale/√x * (((4*x-1)/√(4*x))/a) * x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((hat_left hx).trans (div_le_div_of_nonneg_right ht ha.le)) (by positivity)) hp.le
    _ = scale / a * (2*(x-1/4)) := by
      rw [hu]
      have hr := sqrt_pos.mpr hp
      field_simp
      rw [sq_sqrt hp.le]
      ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right ratio_le (sub_nonneg.mpr hl.le),hl]
lemma right_shape {x : ℝ} (hx : shape x ≠ 0) :
    shape x * x ≤ 0.965*(3/4-x) := by
  have hl := shape_support hx
  have hp : 0 < x := by linarith only [hl.1]
  have ht := log_envelope ((one_le_div hp).mpr hl.2.le)
  have hs := scale_pos
  have ha := a_pos
  have hu : √((3/4)/x) = √(3/4)/√x := sqrt_div (by norm_num) _
  have hq : 0.866 ≤ √(3/4) := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  calc
    shape x * x ≤ scale/√x * ((((3/4)/x-1)/√((3/4)/x))/a) * x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((hat_right hx).trans (div_le_div_of_nonneg_right ht ha.le)) (by positivity)) hp.le
    _ = scale / a / √(3/4) * (3/4-x) := by
      rw [hu]
      have hr := sqrt_pos.mpr hp
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (by positivity)).mpr (by linarith only [hq,ratio_le])) (sub_nonneg.mpr hl.2.le)
lemma shape_max (x : ℝ) : shape x ≤ 0.71 := by
  by_cases hz : shape x = 0
  · rw [hz]; norm_num
  have hp : 0 < x := by linarith only [(shape_support hz).1]
  apply le_of_mul_le_mul_right _ hp
  rcases le_total x 0.4335 with hx|hx
  · linarith only [hx,left_shape hz]
  · linarith only [hx,right_shape hz]
end ChenLoghat
end
end

/- LoghatLayers -/
section
noncomputable section
namespace ChenLoghat.Square
open Finset
def delta : ℝ := 0.71/12
def bandLo (k : ℕ) : ℝ := (1.669/4)/(1.669-k*delta)
def bandHi (k : ℕ) : ℝ := (0.965*3/4)/(0.965+k*delta)
lemma delta_pos : 0 < delta := by norm_num [delta]
lemma band_span (k : ℕ) (hk : k < 12) : bandLo k ≤ bandHi k := by
  have hm : (k:ℝ) ≤ 11 := by exact_mod_cast (show k ≤ 11 by omega)
  have hl := Nat.cast_nonneg (α:=ℝ) k
  unfold bandLo bandHi delta
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  linarith
lemma span_sum : (∑ k ∈ range 12, (bandHi k - bandLo k)*delta) ≤ 0.183 := by
  norm_num [sum_range_succ,bandHi,bandLo,delta]
lemma level (x : ℝ) (k : ℕ) (hk : k < 12) (h : k*delta < shape x) :
    bandLo k ≤ x ∧ x ≤ bandHi k := by
  have ht := delta_pos
  have hn : shape x ≠ 0 := (lt_of_le_of_lt (by positivity) h).ne'
  have hp : 0 < x := by linarith only [(shape_support hn).1]
  have hm : (k:ℝ) ≤ 11 := by exact_mod_cast (show k ≤ 11 by omega)
  have hh : 0 < 1.669-k*delta := by unfold delta; linarith
  have hs := mul_le_mul_of_nonneg_right h.le hp.le
  rw [bandLo,bandHi, div_le_iff₀ hh, le_div_iff₀ (by positivity)]
  constructor
  · linarith only [left_shape hn,hs]
  · linarith only [right_shape hn,hs]
lemma layers (t : ℝ) (n : ℕ) (h : t ≤ n*delta) :
    t ≤ ∑ k ∈ range n, if (k:ℝ)*delta < t then delta else 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    by_cases hn : t ≤ n*delta
    · rw [sum_range_succ,ite_eq_right (not_lt.mpr hn),add_zero]
      exact ih hn
    · have he (k : ℕ) (hk : k ∈ range (n+1)) : (k:ℝ)*delta < t := by
        have hu : (k:ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hk))
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu delta_pos.le) (not_le.mp hn)
      have hs : (∑ k ∈ range (n+1), if (k:ℝ)*delta < t then delta else 0) =
          ∑ _k ∈ range (n+1), delta :=
        sum_congr rfl (fun k hk => ite_eq_left (he k hk))
      rw [hs,sum_const,card_range,nsmul_eq_mul]
      exact h
lemma shape_layers (x : ℝ) :
    shape x ≤ ∑ k ∈ range 12, if (k:ℝ)*delta < shape x then delta else 0 :=
  layers (shape x) 12 (by norm_num [delta]; linarith only [shape_max x])
end ChenLoghat.Square
end
end

/- LoghatPacking -/
section
noncomputable section
namespace ChenLoghat.Square
open Finset Real
def Spaced (s : Finset ℕ) (d : ℕ) :=
  ∀ p ∈ s, ∀ q ∈ s, p < q → d ≤ q-p
lemma spaced_sub {s t : Finset ℕ} {d : ℕ} (h : Spaced s d) (hs : t ⊆ s) : Spaced t d :=
  fun p hp q hq => h p (hs hp) q (hs hq)
lemma packing (s : Finset ℕ) (d : ℕ) {lo hi : ℝ} (hs : Spaced s d)
    (hv : ∀ p ∈ s, lo ≤ (p:ℝ) ∧ (p:ℝ) ≤ hi) (hl : lo ≤ hi) :
    (s.card:ℝ)*d ≤ hi-lo+d := by
  induction s using Finset.strongInductionOn generalizing lo with
  | _ s ih =>
    by_cases h : s.Nonempty
    · let p := s.min' h
      have hp : p ∈ s := s.min'_mem h
      let t := s.erase p
      have hc : s.card = t.card+1 := (Finset.card_erase_add_one hp).symm
      have ht : t ⊆ s := erase_subset p s
      have hw (q : ℕ) (hq : q ∈ t) : (p:ℝ)+d ≤ q ∧ (q:ℝ) ≤ hi := by
        have hm : p < q := lt_of_le_of_ne (s.min'_le q (ht hq)) (Ne.symm (mem_erase.mp hq).1)
        have hh := hs p hp q (ht hq) hm
        exact ⟨by exact_mod_cast (show p + d ≤ q by omega),(hv q (ht hq)).2⟩
      rw [hc,Nat.cast_add,Nat.cast_one]
      by_cases hn : t.Nonempty
      · obtain ⟨q,hq⟩ := hn
        have hb := ih t (erase_ssubset hp) (spaced_sub hs ht) hw ((hw q hq).1.trans (hw q hq).2)
        linarith only [hb,(hv p hp).1]
      · rw [not_nonempty_iff_eq_empty.mp hn, card_empty,Nat.cast_zero]
        linarith only [hl]
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
      linarith only [hl,Nat.cast_nonneg (α:=ℝ) d]
lemma scaled_layer {s : Finset ℕ} {d N : ℕ} (hs : Spaced s d) (hn : 0 < N)
    {k : ℕ} (hk : k ∈ range 12) :
    (∑ p ∈ s, if (k:ℝ)*delta < shape ((p:ℝ)/N) then delta else 0)*d ≤
      (bandHi k-bandLo k)*delta*N + delta*d := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  let t := s.filter (fun p : ℕ => (k:ℝ)*delta < shape ((p:ℝ)/N))
  have h (p : ℕ) (hp : p ∈ t) : bandLo k*N ≤ (p:ℝ) ∧ (p:ℝ) ≤ bandHi k*N := by
    have hl := level _ k (mem_range.mp hk) (mem_filter.mp hp).2
    exact ⟨(le_div_iff₀ hn').mp hl.1,(div_le_iff₀ hn').mp hl.2⟩
  have htv : bandLo k*N ≤ bandHi k*N := mul_le_mul_of_nonneg_right (band_span k (mem_range.mp hk)) hn'.le
  have hq := packing t d (spaced_sub hs (filter_subset _ _)) h htv
  change (t.card:ℝ)*delta*d ≤ _
  linarith only [mul_le_mul_of_nonneg_left hq delta_pos.le]
lemma shape_packed {s : Finset ℕ} {d N : ℕ} (hs : Spaced s d) (hn : 0 < N) :
    (∑ p ∈ s, shape ((p:ℝ)/N))*d ≤ 0.183*N + 0.71*d := by
  have ht := sum_le_sum (s:=s) (fun p _ => shape_layers ((p:ℝ)/N))
  rw [sum_comm] at ht
  apply (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg d)).trans
  rw [sum_mul]
  apply (sum_le_sum fun k hk => scaled_layer hs hn hk).trans
  rw [sum_add_distrib,←sum_mul,sum_const,card_range,nsmul_eq_mul]
  have he : ((12:ℕ):ℝ)*delta=0.71 := by norm_num [delta]
  rw [←mul_assoc,he]
  exact add_le_add (mul_le_mul_of_nonneg_right span_sum (Nat.cast_nonneg N)) le_rfl
lemma weighted_packed {s : Finset ℕ} {d N : ℕ} (hs : Spaced s d) (hn : 0 < N)
    (hd : 0 < d) (hlt : ∀ p ∈ s, 0 < p ∧ p ≤ N) (hu : log N ≤ 22) :
    (∑ p ∈ s, weight N p) ≤ 22*(0.183*N/d+0.71) := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have he : (∑ p ∈ s, shape ((p:ℝ)/N)) ≤ 0.183*N/d+0.71 := by
    have hv := shape_packed hs hn
    refine ((le_div_iff₀ hp).mpr hv).trans ?_
    rw [add_div,mul_div_cancel_right₀ _ hp.ne']
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 22))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp'
  have hv := hlt p hp'
  exact mul_le_mul_of_nonneg_right ((log_le_log (by exact_mod_cast hv.1)
    (by exact_mod_cast hv.2)).trans hu) (shape_nonneg _)
end ChenLoghat.Square
end
end

/- LoghatRoughLayers -/
section
noncomputable section
namespace ChenLoghat.Rough
open Finset
def delta : ℝ := 0.70/100
def bandLo (k : ℕ) : ℝ := (1.669/4)/(1.669-k*delta)
def bandHi (k : ℕ) : ℝ := (0.965*3/4)/(0.965+k*delta)
lemma delta_pos : 0 < delta := by norm_num [delta]
lemma band_span (k : ℕ) (hk : k < 100) : bandLo k ≤ bandHi k := by
  have hm : (k:ℝ) ≤ 99 := by exact_mod_cast (show k ≤ 99 by omega)
  have hl := Nat.cast_nonneg (α:=ℝ) k
  unfold bandLo bandHi delta
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 3000 in
lemma span_sum : (∑ k ∈ range 100, (bandHi k - bandLo k)*delta) ≤ 0.17 := by
  norm_num [sum_range_succ,bandHi,bandLo,delta]
lemma level (x : ℝ) (k : ℕ) (hk : k < 100) (h : k*delta < shape x) :
    bandLo k ≤ x ∧ x ≤ bandHi k := by
  have ht := delta_pos
  have hn : shape x ≠ 0 := (lt_of_le_of_lt (by positivity) h).ne'
  have hp : 0 < x := by linarith only [(shape_support hn).1]
  have hm : (k:ℝ) ≤ 99 := by exact_mod_cast (show k ≤ 99 by omega)
  have hh : 0 < 1.669-k*delta := by unfold delta; linarith
  have hs := mul_le_mul_of_nonneg_right h.le hp.le
  rw [bandLo,bandHi, div_le_iff₀ hh, le_div_iff₀ (by positivity)]
  constructor
  · linarith only [left_shape hn,hs]
  · linarith only [right_shape hn,hs]
lemma layers (t : ℝ) (n : ℕ) (h : t ≤ n*delta) :
    t ≤ ∑ k ∈ range n, if (k:ℝ)*delta < t then delta else 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    by_cases hn : t ≤ n*delta
    · rw [sum_range_succ,ite_eq_right (not_lt.mpr hn),add_zero]
      exact ih hn
    · have he (k : ℕ) (hk : k ∈ range (n+1)) : (k:ℝ)*delta < t := by
        have hu : (k:ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hk))
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu delta_pos.le) (not_le.mp hn)
      have hs : (∑ k ∈ range (n+1), if (k:ℝ)*delta < t then delta else 0) =
          ∑ _k ∈ range (n+1), delta :=
        sum_congr rfl (fun k hk => ite_eq_left (he k hk))
      rw [hs,sum_const,card_range,nsmul_eq_mul]
      exact h
lemma shape_layers (x : ℝ) :
    shape x ≤ ∑ k ∈ range 100, if (k:ℝ)*delta < shape x then delta else 0 :=
  layers (shape x) 100 (by norm_num [delta]; linarith only [shape_le_697 x])
end ChenLoghat.Rough
end
end

/- LoghatBill -/
section
namespace ChenLoghat.Square
def wheel : ℕ := 13082761331670030
def wPeriod (q : ℕ) := if q < 900 then 210 else if q < 3367 then 30 else 6
def wDen (q : ℕ) := if q < 900 then 35 else if q < 3367 then 25 else 15
def wNum (q : ℕ) := if q < 587 then 4 else 8
def charge (b q : ℕ) :=
  132 * wNum q * (183000000000*b + 7100*wPeriod q*q^2) / (wDen q*b*q^2) + 1
def billed (b q : ℕ) :=
  if 47 ≤ q ∧ q.gcd wheel = 1 then charge b q else 0
def little (b t : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => little b t n + billed b (t+n)
def pages (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pages b n + little b (n*1000) 1000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem table13 : pages 13 45 = 15081780638 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem table20 : pages 20 60 = 14742713119 := by decide +kernel
lemma read_little (b t n : ℕ) :
    (∑ i ∈ Finset.range n, billed b (t+i)) = little b t n := by
  induction n with
  | zero => simp [little]
  | succ n ih => rw [Finset.sum_range_succ,ih,little]
lemma read_pages (b n : ℕ) :
    (∑ i ∈ Finset.range (n*1000), billed b i) = pages b n := by
  induction n with
  | zero => simp [pages]
  | succ n ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,read_little,pages]
lemma bill_ok {b n : ℕ} (h : (b=13 ∧ n=45) ∨ (b=20 ∧ n=60)) :
    (∑ i ∈ Finset.range (n*1000), billed b i) ≤ 15200000000 := by
  rw [read_pages]
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [table13]
    decide
  · rw [table20]
    decide
end ChenLoghat.Square
end

/- LoghatWheel -/
section
noncomputable section
namespace ChenLoghat.Square
open Real Finset
variable {N q b : ℕ}
lemma period_cases (q : ℕ) : wPeriod q = 6 ∨ wPeriod q = 30 ∨ wPeriod q = 210 := by
  unfold wPeriod
  split_ifs <;> simp
lemma wDen_pos (q : ℕ) : 0 < wDen q := by unfold wDen; split_ifs <;> decide
lemma wheel_prime (hq : q.Prime) (hb : 47 ≤ q) : q.Coprime wheel := by
  have hd (x : ℕ) (hx : 0 < x) (hh : x < 47) : q.Coprime x :=
    hq.coprime_iff_not_dvd.mpr (fun ht => (Nat.le_of_dvd hx ht).not_gt (hh.trans_le hb))
  rw [show wheel = 2*3*5*7*11*13*17*19*23*29*31*37*41*43 by decide]
  simp only [Nat.coprime_mul_iff_right]
  repeat' first | exact hd _ (by decide) (by decide) | constructor
lemma wheel_period (hq : q.Prime) (hb : 47 ≤ q) : (wPeriod q).Coprime (q^2) := by
  have hm : wPeriod q ∣ wheel := by
    rcases period_cases q with h|h|h <;> rw [h] <;> decide
  exact ((wheel_prime hq hb).of_dvd_right hm).symm.pow_right 2
lemma charge_ge (hq : 0 < q) (hb : 0 < b) :
    132 * (wNum q:ℝ) *
      (183000000000*b + 7100*(wPeriod q:ℝ)*q^2) ≤
      (charge b q:ℝ) * (wDen q*b*(q:ℝ)^2) := by
  let A := 132*wNum q*(183000000000*b + 7100*wPeriod q*q^2)
  let D := wDen q*b*q^2
  have hd : 0 < D := Nat.mul_pos (Nat.mul_pos (wDen_pos _) hb) (pow_pos hq _)
  have h : A < charge b q * D :=
    (Nat.div_lt_iff_lt_mul hd).mp (show A/D < A/D+1 by omega)
  dsimp [A,D] at h
  exact_mod_cast h.le
lemma charged (hq : q.Prime) (hw : 47 ≤ q) (hb : 0 < b)
    (hn : 100000000*b ≤ N) :
    132 * (wNum q:ℝ) / wDen q *
      (0.183 / (q:ℝ)^2 + 0.71*wPeriod q/N) ≤ (billed b q:ℝ)/1000000000000 := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have hd : 0 < (wDen q:ℝ) := by exact_mod_cast wDen_pos q
  have hu : 100000000*(b:ℝ) ≤ N := by exact_mod_cast hn
  have he := div_le_div_of_nonneg_left
    (show 0 ≤ 0.71*(wPeriod q:ℝ) by positivity)
    (show (0:ℝ)<100000000*b by positivity) hu
  rw [billed,ite_eq_left (And.intro hw (wheel_prime hq hw).gcd_eq_one)]
  apply (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) he)
    (show 0 ≤ 132 * (wNum q:ℝ) / wDen q by positivity)).trans
  field_simp
  linarith only [charge_ge hq.pos hb]
lemma bill_total {n : ℕ} (h : (b=13 ∧ n=45) ∨ (b=20 ∧ n=60)) :
    (∑ i ∈ range (n*1000), (billed b i:ℝ)/1000000000000) ≤ 0.0152 := by
  rw [←sum_div, div_le_iff₀ (by norm_num)]
  norm_num
  exact_mod_cast bill_ok h
end ChenLoghat.Square
end
end

/- LoghatProgression -/
section
noncomputable section
namespace ChenLoghat.Square
open SpectralChen.Intervals.Rows
open Real Finset
variable {q d N m : ℕ} {z : ℝ}
lemma residue_spaced (h : m.Coprime d) (r : ℕ) :
    Spaced (((rows .first N z).filter (fun p => d ∣ N-p)).filter (fun p => p % m = r)) (m*d) := by
  intro p hp q hq hpq
  obtain ⟨hp',hp₀⟩ := mem_filter.mp hp
  obtain ⟨hq',hq₀⟩ := mem_filter.mp hq
  obtain ⟨hp',hp₁⟩ := mem_filter.mp hp'
  obtain ⟨hq',hq₁⟩ := mem_filter.mp hq'
  have hm : p ≡ q [MOD m] := hp₀.trans hq₀.symm
  have hd : p ≡ q [MOD d] := ((Nat.modEq_iff_dvd' (mem_rows.mp hp').1.le).mpr hp₁).trans
    ((Nat.modEq_iff_dvd' (mem_rows.mp hq').1.le).mpr hq₁).symm
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt hpq) (h.mul_dvd_of_dvd_of_dvd hm.dvd' hd.dvd')
lemma bound_class {U : Finset ℕ} (hcov : ∀ p ∈ rows .first N z, p % m ∈ U)
    (hc : m.Coprime d) (hm : 0 < m) (hd : 0 < d) (hn : 0 < N) (hu : log N ≤ 22) :
    hS N z d ≤ (U.card:ℝ)*(22*(0.183*N/(m*d:ℕ)+0.71)) := by
  let S := (rows .first N z).filter (fun p => d ∣ N-p)
  have ht (p : ℕ) (hp : p ∈ S) : p % m ∈ U := hcov p (mem_filter.mp hp).1
  rw [hS,←sum_filter,←sum_fiberwise_of_maps_to (g:=fun p : ℕ => p % m) ht]
  have hw (r : ℕ) (_ : r ∈ U) :
      (∑ p ∈ S.filter (fun p => p % m = r), weight N p) ≤ 22*(0.183*N/(m*d:ℕ)+0.71) := by
    refine weighted_packed (residue_spaced hc r) hn (Nat.mul_pos hm hd) ?_ hu
    intro p hp
    have hh := mem_rows.mp (mem_filter.mp (mem_filter.mp hp).1).1
    exact ⟨hh.2.1.pos,hh.1.le⟩
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hw
def mulCharge (q : ℕ) : ℝ := if q < 587 then 1/2 else 1
lemma mulCharge_nonneg (q : ℕ) : 0 ≤ mulCharge q := by unfold mulCharge; split <;> norm_num
lemma bill_from_count {U : Finset ℕ} {b : ℕ} (hq : q.Prime) (hw : 47 ≤ q)
    (hb : 0 < b) (hn : 100000000*b ≤ N) (hu : log N ≤ 22)
    (hcov : ∀ p ∈ rows .first N z, p % wPeriod q ∈ U)
    (hcard : mulCharge q * (U.card:ℝ) ≤
      V N z * (wPeriod q:ℝ) * ((wNum q:ℝ)/wDen q)) :
    mulCharge q * hS N z (sq q) ≤ B .first N z * ((billed b q:ℝ)/1000000000000) := by
  have hp : 0 < N := by omega
  have hm : 0 < wPeriod q := by rcases period_cases q with h|h|h <;> omega
  have hc := bound_class hcov (wheel_period hq hw) hm (pow_pos hq.pos 2) hp hu
  have hv := V_pos N z
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hp
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have hd := wDen_pos q
  have he := mul_le_mul_of_nonneg_left hc (mulCharge_nonneg q)
  rw [←mul_assoc] at he
  apply (he.trans (mul_le_mul_of_nonneg_right hcard (by positivity))).trans
  rw [B]
  apply le_trans _ (mul_le_mul_of_nonneg_left (charged hq hw hb hn) (by positivity))
  exact le_of_eq (by push_cast;field_simp;ring)
end ChenLoghat.Square
end
end

/- LoghatRanges -/
section
noncomputable section
namespace ChenLoghat.Square
open Real Finset SpectralChen.Intervals.Rows
variable {N q n b : ℕ} {z y : ℝ}
lemma floor_y : 586 ≤ exp (102/16) := by
  have hh : (586:ℝ)^8 ≤ (exp (102/16))^8 := by
    rw [← Real.exp_nat_mul,show (↑(8:ℕ):ℝ)*(102/16) = (↑(51:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7182)
      (by linarith only [exp_one_gt_d9]) 51)
    norm_num
  exact le_of_not_gt (fun h => hh.not_gt (pow_lt_pow_left₀ h (exp_pos _).le (by decide)))
lemma corridor (hl : 21 ≤ log N) (hu : log N ≤ 22) :
    1300000000 ≤ N ∧ N ≤ 3600000000 := by
  have hn : 0 < (N:ℝ) := by
    have ht : N ≠ 0 := fun he => by norm_num [he] at hl
    positivity
  rw [le_log_iff_exp_le hn] at hl
  rw [log_le_iff_le_exp hn] at hu
  rw [show (21:ℝ) = (↑(21:ℕ):ℝ)*1 by norm_num,exp_nat_mul] at hl
  rw [show (22:ℝ) = (↑(22:ℕ):ℝ)*1 by norm_num,exp_nat_mul] at hu
  constructor
  · have hs : (1300000000:ℝ) ≤ (N:ℝ) := le_trans (by norm_num : (1300000000:ℝ) ≤ 2.718^21)
      ((pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9] : (2.718:ℝ)≤exp 1) 21).trans hl)
    exact_mod_cast hs
  · have hs : (N:ℝ) ≤ 3600000000 := hu.trans
      ((pow_le_pow_left₀ (exp_pos 1).le (by linarith only [exp_one_lt_d9] : exp 1≤(2.7183:ℝ)) 22).trans
        (by norm_num))
    exact_mod_cast hs
lemma choose_bill (hl : 21 ≤ log N) (hu : log N ≤ 22) :
    ∃ b n : ℕ, ((b=13 ∧ n=45) ∨ (b=20 ∧ n=60)) ∧
      0 < b ∧ 100000000*b ≤ N ∧ N ≤ (n*1000)^2 := by
  obtain ⟨h1,h2⟩ := corridor hl hu
  by_cases he : N < 2000000000
  · exact ⟨13,45,Or.inl ⟨rfl,rfl⟩,by decide,h1,he.le.trans (by decide)⟩
  · exact ⟨20,60,Or.inr ⟨rfl,rfl⟩,by decide,le_of_not_gt he,h2⟩
lemma above (h : N ≤ q^2) : hS N z (sq q) = 0 := by
  apply sum_eq_zero
  intro p hp
  obtain ⟨ht,hr,_⟩ := mem_rows.mp hp
  have hm := hr.pos
  rw [ite_eq_right]
  intro hd
  have hv : q^2 ≤ N-p := Nat.le_of_dvd (Nat.sub_pos_of_lt ht) hd
  omega
lemma global_bill {s : Finset ℕ}
    (ht : (b=13 ∧ n=45) ∨ (b=20 ∧ n=60)) (hn : 4 ≤ N) (hN : N ≤ (n*1000)^2)
    (hbill : ∀ q ∈ s, mulCharge q*hS N z (sq q) ≤ B .first N z * ((billed b q:ℝ)/1000000000000)) :
    (∑ q ∈ s, mulCharge q*hS N z (sq q)) ≤ 0.0152*B .first N z := by
  let T := s.filter (fun q : ℕ => q < n*1000)
  have sub : T ⊆ s := filter_subset _ _
  have sub' : T ⊆ range (n*1000) := fun _ h => mem_range.mpr (mem_filter.mp h).2
  have he (q : ℕ) (hq : q ∈ s) (hr : q ∉ T) : mulCharge q*hS N z (sq q) = 0 := by
    have hh : n*1000 ≤ q := not_lt.mp (fun h => hr (mem_filter.mpr ⟨hq,h⟩))
    rw [above (hN.trans (Nat.pow_le_pow_left hh 2)),mul_zero]
  have hb := B_pos hn .first z
  rw [← sum_subset sub he]
  refine (sum_le_sum (fun q hq => hbill q (sub hq))).trans ?_
  apply (sum_le_sum_of_subset_of_nonneg sub' (fun q _ _ => by positivity)).trans
  rw [←mul_sum,mul_comm (0.0152:ℝ)]
  exact mul_le_mul_of_nonneg_left (bill_total ht) hb.le
lemma combine_squares (hy : exp (102/16) ≤ y) :
    (∑ q ∈ (band N (exp (38/16)) y).filter (fun q => 47 ≤ q),
      hS N (exp (38/16)) (sq q))/2 +
      (∑ q ∈ outer N y, hS N (exp (38/16)) (sq q)) ≤
    ∑ q ∈ (outer N (exp (38/16))).filter (fun q => 47 ≤ q),
      mulCharge q * hS N (exp (38/16)) (sq q) := by
  let D := (outer N (exp (38/16))).filter (fun q => 47 ≤ q)
  have h586 := floor_y.trans hy
  have h₁ : (band N (exp (38/16)) y).filter (fun q => 47 ≤ q) =
      D.filter (fun q : ℕ => (q:ℝ) ≤ y) := by
    ext q
    simp only [D,band,mem_filter]
    tauto
  have hg (q : ℕ) (h : y < q) : 587 ≤ q := by
    have hv : 586 < q := by exact_mod_cast (h586.trans_lt h)
    omega
  have h₂ : outer N y = D.filter (fun q : ℕ => ¬ (q:ℝ) ≤ y) := by
    ext q
    simp only [D,outer,mem_filter,not_le]
    constructor
    · rintro ⟨hr,hp,hlt⟩
      exact ⟨⟨⟨hr,hp,lt_of_le_of_lt ((exp_le_exp.mpr (by norm_num : (38:ℝ)/16 ≤ 102/16)).trans hy) hlt⟩,
        by have := hg q hlt; omega⟩,hlt⟩
    · exact fun h => ⟨h.1.1.1,h.1.1.2.1,h.2⟩
  rw [h₁,h₂,← sum_filter_add_sum_filter_not D (fun q : ℕ => (q:ℝ) ≤ y), sum_div]
  apply add_le_add
  · refine sum_le_sum (fun q _ => ?_)
    have hs := hS_nonneg N (exp (38/16)) (sq q)
    unfold mulCharge
    split <;> linarith
  · refine sum_le_sum (fun q hq => ?_)
    have hh := hg q (not_le.mp (mem_filter.mp hq).2)
    rw [mulCharge,ite_eq_right (not_lt.mpr hh),one_mul]
end ChenLoghat.Square
end
end

/- LoghatRoughHits -/
section
noncomputable section
namespace ChenLoghat.Rough
open Finset
variable {p d n r : ℕ}
def hit (r p : ℕ) : ℝ := if r ∣ p then 1 else 0
def hits (r p d n : ℕ) := ∑ k ∈ range n, hit r (p+d*k)
lemma hit_nn (r p : ℕ) : 0 ≤ hit r p := by unfold hit; split <;> norm_num
lemma block (hr : 0 < r) (h : r.Coprime d) (p : ℕ) : hits r p d r = 1 := by
  let f := fun k => (p+d*k) % r
  have hj : Set.InjOn f (range r) := by
    intro i hi j hj he
    have hh : p+d*i ≡ p+d*j [MOD r] := he
    have hm := Nat.ModEq.cancel_left_of_coprime h.gcd_eq_one (hh.add_left_cancel' p)
    exact hm.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have hs : (range r).image f = range r := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injOn hj).ge
    intro k hk
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.mod_lt _ hr)
  obtain ⟨t,ht,he⟩ := mem_image.mp (show 0 ∈ (range r).image f by rw [hs]; exact mem_range.mpr hr)
  unfold hits
  rw [sum_eq_single_of_mem t ht,hit,ite_eq_left (Nat.dvd_of_mod_eq_zero he)]
  intro i hi hi'
  exact ite_eq_right (fun hh => hi' (hj hi ht ((Nat.mod_eq_zero_of_dvd hh).trans he.symm)))
lemma hit_bounds (hr : 0 < r) (h : r.Coprime d) (p n : ℕ) :
    (n:ℝ)/r - 1 ≤ hits r p d n ∧ hits r p d n ≤ (n:ℝ)/r + 1 := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    rcases lt_or_ge n r with hn | hn
    · have hl := sum_nonneg (s:=range n) (fun k _ => hit_nn r (p+d*k))
      have hu : hits r p d n ≤ 1 := by
        rw [←block hr h p]
        exact sum_le_sum_of_subset_of_nonneg (range_mono hn.le) (fun i _ _ => hit_nn r _)
      refine ⟨le_trans (sub_nonpos.mpr ?_) hl,hu.trans (le_add_of_nonneg_left (by positivity))⟩
      exact (div_le_one hr').mpr (by exact_mod_cast hn.le)
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
      have recu := ih m (by omega) (p+d*r)
      have he : hits r p d (r+m) = 1 + hits r (p+d*r) d m := by
        unfold hits
        rw [sum_range_add]
        have hb := block hr h p
        unfold hits at hb
        rw [hb]
        simp only [mul_add,add_assoc]
      rw [he,Nat.cast_add,add_div,div_self hr'.ne']
      constructor <;> linarith only [recu.1,recu.2]
end ChenLoghat.Rough
end
end

/- LoghatRoughSieve -/
section
noncomputable section
namespace ChenLoghat.Rough
open Finset
variable {P : Finset ℕ} {p d n : ℕ}
def count (P : Finset ℕ) (p : ℕ) := ∑ r ∈ P, hit r p
def pairs (P : Finset ℕ) (p : ℕ) :=
  ∑ r ∈ P, ∑ s ∈ P.erase r, hit (r*s) p
def cover (P : Finset ℕ) (p : ℕ) := 1 - count P p + pairs P p/2
def first (P : Finset ℕ) := ∑ r ∈ P, (1:ℝ)/r
def second (P : Finset ℕ) := ∑ r ∈ P, ∑ s ∈ P.erase r, (1:ℝ)/(r*s:ℕ)
def ratio (P : Finset ℕ) := 1 - first P + second P/2
def loss (P : Finset ℕ) : ℝ := P.card + (P.card:ℝ)*(P.card-1:ℕ)/2
lemma pair_coprime (hpr : ∀ r ∈ P, Nat.Prime r) {r s : ℕ} (hr : r ∈ P) (hs : s ∈ P.erase r) :
    r.Coprime s := by
  obtain ⟨hne,hm⟩ := mem_erase.mp hs
  apply (hpr r hr).coprime_iff_not_dvd.mpr
  intro hd
  exact ((Nat.dvd_prime (hpr s hm)).mp hd).elim (hpr r hr).ne_one (Ne.symm hne)
lemma pair_count (hpr : ∀ r ∈ P, Nat.Prime r) (p : ℕ) :
    pairs P p = count P p * (count P p - 1) := by
  rw [pairs, count, sum_mul]
  refine sum_congr rfl (fun r hr => ?_)
  have hh (s : ℕ) (hs : s ∈ P.erase r) : hit (r*s) p = hit r p * hit s p := by
    unfold hit
    have hd : r*s ∣ p ↔ r ∣ p ∧ s ∣ p := by
      exact ⟨fun h => ⟨(dvd_mul_right r s).trans h,(dvd_mul_left s r).trans h⟩,
        fun h => (pair_coprime hpr hr hs).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    by_cases hr' : r ∣ p <;> by_cases hs' : s ∣ p <;> simp [hd,hr',hs']
  rw [sum_congr rfl hh, ←mul_sum, sum_erase_eq_sub hr]
  by_cases h : r ∣ p <;> simp only [hit,h,ite_true,ite_false,zero_mul]
lemma cover_nonneg (hpr : ∀ r ∈ P, Nat.Prime r) (p : ℕ) : 0 ≤ cover P p := by
  have hc : count P p = ((P.filter (fun r => r ∣ p)).card:ℝ) := by
    rw [count]
    simp only [hit,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [cover,pair_count hpr,hc]
  generalize (P.filter (fun r => r ∣ p)).card = k
  rcases le_or_gt 2 k with hk | hk
  · have hh : (2:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  · interval_cases k <;> norm_num
lemma cover_one (hpr : ∀ r ∈ P, Nat.Prime r) (hp : ∀ r ∈ P, ¬ r ∣ p) :
    cover P p = 1 := by
  have hh : count P p = 0 := sum_eq_zero fun r hr => ite_eq_right (hp r hr)
  rw [cover,pair_count hpr,hh]
  norm_num
lemma singles_total (hpr : ∀ r ∈ P, Nat.Prime r) (hco : ∀ r ∈ P, Nat.Coprime r d) (p n : ℕ) :
    n*first P - P.card ≤ ∑ k ∈ range n, count P (p+d*k) := by
  unfold first count
  rw [sum_comm (s:=range n),mul_sum]
  have h := sum_le_sum (s:=P) (fun r hr => (hit_bounds (hpr r hr).pos (hco r hr) p n).1)
  simpa only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_div_assoc,hits] using h
lemma pairs_total (hpr : ∀ r ∈ P, Nat.Prime r) (hco : ∀ r ∈ P, Nat.Coprime r d) (p n : ℕ) :
    (∑ k ∈ range n, pairs P (p+d*k)) ≤ n*second P + (P.card:ℝ)*(P.card-1:ℕ) := by
  unfold pairs second
  rw [sum_comm,mul_sum,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum (fun r hr => ?_)
  rw [sum_comm,mul_sum]
  have h := sum_le_sum (s:=P.erase r) (fun s hs => (hit_bounds
    (Nat.mul_pos (hpr r hr).pos (hpr s (mem_erase.mp hs).2).pos)
    (Nat.Coprime.mul_left (hco r hr) (hco s (mem_erase.mp hs).2)) p n).2)
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,←mul_div_assoc,hits,card_erase_of_mem hr] using h
lemma cover_total (hpr : ∀ r ∈ P, Nat.Prime r) (hco : ∀ r ∈ P, Nat.Coprime r d) (p n : ℕ) :
    (∑ k ∈ range n, cover P (p+d*k)) ≤ n*ratio P + loss P := by
  unfold cover ratio loss
  rw [sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,←sum_div]
  linarith only [singles_total hpr hco p n,pairs_total hpr hco p n]
end ChenLoghat.Rough
end
end

/- LoghatRoughSpace -/
section
noncomputable section
namespace ChenLoghat.Rough
open Finset
variable {P S : Finset ℕ} {p d n : ℕ} {A B : ℝ}
structure Tariff (P : Finset ℕ) (d : ℕ) (A B : ℝ) : Prop where
  primes : ∀ r ∈ P, Nat.Prime r
  coprime : ∀ r ∈ P, Nat.Coprime r d
  ratio_le : ratio P ≤ A
  loss_le : loss P + 1 ≤ B
  nonneg : 0 ≤ A
  at_most : A ≤ 1
  base : 0 ≤ B
def Rows (P S : Finset ℕ) (d : ℕ) : Prop :=
  (∀ p ∈ S, ∀ r ∈ P, ¬ r ∣ p) ∧ (∀ p ∈ S, ∀ q ∈ S, p ≡ q [MOD d])
lemma rows_sub {T : Finset ℕ} (hr : Rows P S d) (ht : T ⊆ S) : Rows P T d :=
  ⟨fun p hp => hr.1 p (ht hp),fun p hp q hq => hr.2 p (ht hp) q (ht hq)⟩
lemma index_coverage (hp : p ∈ S) (hlo : ∀ q ∈ S, p ≤ q) (hhi : ∀ q ∈ S, q ≤ n)
    (hs : Rows P S d) : S ⊆ (range ((n-p)/d+1)).image (fun k => p+d*k) := by
  intro q hq
  have hh := hlo q hq
  have hd := (Nat.modEq_iff_dvd' hh).mp (hs.2 p hp q hq)
  refine mem_image.mpr ⟨(q-p)/d,mem_range.mpr ?_,?_⟩
  · exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right (hhi q hq) p))
  · rw [Nat.mul_div_cancel' hd,Nat.add_sub_of_le hh]
lemma card_bound (hp : p ∈ S) (hlo : ∀ q ∈ S, p ≤ q) (hhi : ∀ q ∈ S, q ≤ n)
    (ht : Tariff P d A B) (hd : 0 < d) (hs : Rows P S d) :
    (S.card:ℝ) ≤ ((n-p)/d:ℕ)*A+B := by
  let T := range ((n-p)/d+1)
  let f := fun k => p+d*k
  have hi : Set.InjOn f T := by
    intro i _ j _ hh
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hh)
  have he : (S.card:ℝ) = ∑ q ∈ S, cover P q := by
    rw [sum_congr rfl (fun q hq => cover_one ht.primes (hs.1 q hq)),sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg (index_coverage hp hlo hhi hs)
    (fun q _ _ => cover_nonneg ht.primes q)).trans ?_
  rw [sum_image hi]
  refine (cover_total ht.primes ht.coprime p _).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  have hn := Nat.cast_nonneg (α:=ℝ) ((n-p)/d)
  nlinarith only [ht.loss_le,ht.at_most,ht.ratio_le,hn]
lemma span_bound {lo hi : ℝ} (ht : Tariff P d A B) (hd : 0 < d) (hs : Rows P S d)
    (hl : lo ≤ hi) (he : ∀ q ∈ S, lo ≤ (q:ℝ) ∧ (q:ℝ) ≤ hi) :
    (S.card:ℝ)*d ≤ (hi-lo)*A+B*d := by
  by_cases hh : S.Nonempty
  · let p := S.min' hh
    let q := S.max' hh
    have hp : p ∈ S := S.min'_mem hh
    have hq : q ∈ S := S.max'_mem hh
    have hm : p ≤ q := S.min'_le q hq
    have hc := card_bound (n:=q) hp (fun _ h => S.min'_le _ h) (fun _ h => S.le_max' _ h) ht hd hs
    have hu : (((q-p)/d:ℕ):ℝ)*d ≤ ((q-p:ℕ):ℝ) := by exact_mod_cast Nat.div_mul_le_self (q-p) d
    rw [Nat.cast_sub hm] at hu
    have hv : (((q-p)/d:ℕ):ℝ)*d ≤ hi-lo := by linarith only [hu,(he p hp).1,(he q hq).2]
    have hv' := mul_le_mul_of_nonneg_right hv ht.nonneg
    have hc' := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg d)
    linarith only [hv',hc']
  · rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero,zero_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hl) ht.nonneg) (mul_nonneg ht.base (Nat.cast_nonneg _))
end ChenLoghat.Rough
end
end

/- LoghatRoughPacking -/
section
noncomputable section
namespace ChenLoghat.Rough
open Finset Real
variable {P S : Finset ℕ} {d N : ℕ} {A B H : ℝ}
lemma layer_span (ht : Tariff P d A B) (hd : 0 < d) (hs : Rows P S d) (hn : 0 < N)
    {k : ℕ} (hk : k ∈ range 100) :
    (∑ p ∈ S, if (k:ℝ)*delta < shape ((p:ℝ)/N) then delta else 0)*d ≤
      (bandHi k-bandLo k)*delta*(N*A) + delta*(B*d) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  let t := S.filter (fun p : ℕ => (k:ℝ)*delta < shape ((p:ℝ)/N))
  have h (p : ℕ) (hp : p ∈ t) : bandLo k*N ≤ (p:ℝ) ∧ (p:ℝ) ≤ bandHi k*N := by
    have hl := level _ k (mem_range.mp hk) (mem_filter.mp hp).2
    exact ⟨(le_div_iff₀ hn').mp hl.1,(div_le_iff₀ hn').mp hl.2⟩
  have htv : bandLo k*N ≤ bandHi k*N := mul_le_mul_of_nonneg_right (band_span k (mem_range.mp hk)) hn'.le
  have hq := span_bound ht hd (rows_sub hs (filter_subset _ _)) htv h
  change (t.card:ℝ)*delta*d ≤ _
  linarith only [mul_le_mul_of_nonneg_left hq delta_pos.le]
lemma shape_span (ht : Tariff P d A B) (hd : 0 < d) (hs : Rows P S d) (hn : 0 < N) :
    (∑ p ∈ S, shape ((p:ℝ)/N))*d ≤ 0.17*(N*A) + 0.70*(B*d) := by
  have hw := sum_le_sum (s:=S) (fun p _ => shape_layers ((p:ℝ)/N))
  rw [sum_comm] at hw
  apply (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg d)).trans
  rw [sum_mul]
  apply (sum_le_sum fun k hk => layer_span ht hd hs hn hk).trans
  rw [sum_add_distrib,←sum_mul,sum_const,card_range,nsmul_eq_mul,←mul_assoc ((100:ℕ):ℝ)]
  have he : ((100:ℕ):ℝ)*delta = 0.70 := by norm_num [delta]
  rw [he]
  exact add_le_add (mul_le_mul_of_nonneg_right span_sum (mul_nonneg (Nat.cast_nonneg _) ht.nonneg)) le_rfl
lemma weighted_span (ht : Tariff P d A B) (hd : 0 < d) (hs : Rows P S d) (hn : 0 < N)
    (hlt : ∀ p ∈ S, 0 < p ∧ p ≤ N) (hu : log N ≤ H) :
    (∑ p ∈ S, weight N p) ≤ H*(0.17*(N*A)/d+0.70*B) := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have he : (∑ p ∈ S, shape ((p:ℝ)/N)) ≤ 0.17*(N*A)/d+0.70*B := by
    have hv := shape_span ht hd hs hn
    refine ((le_div_iff₀ hp).mpr hv).trans ?_
    rw [add_div,←mul_assoc (0.70:ℝ),mul_div_cancel_right₀ _ hp.ne']
  apply le_trans _ (mul_le_mul_of_nonneg_left he ((log_natCast_nonneg N).trans hu))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp'
  have hv := hlt p hp'
  exact mul_le_mul_of_nonneg_right ((log_le_log (by exact_mod_cast hv.1)
    (by exact_mod_cast hv.2)).trans hu) (shape_nonneg _)
end ChenLoghat.Rough
end
end

/- LoghatCRT -/
section
noncomputable section
namespace ChenLoghat.Square
open Real Finset SpectralChen.Intervals.Rows
def density (m : ℕ) : ℝ := if m = 6 then 8/15 else if m = 30 then 8/25 else 8/35
def allowed (N p : ℕ) : Finset ℕ := ((range p).erase 0).erase (N % p)
def combine (m q : ℕ) (s t : Finset ℕ) :=
  (range (m*q)).filter (fun n => n % m ∈ s ∧ n % q ∈ t)
def six (N : ℕ) := combine 2 3 (allowed N 2) (allowed N 3)
def thirty (N : ℕ) := combine 6 5 (six N) (allowed N 5)
def twoTen (N : ℕ) := combine 30 7 (thirty N) (allowed N 7)
def residues (N m : ℕ) : Finset ℕ :=
  if m = 6 then six N else if m = 30 then thirty N else twoTen N
variable {N m p q : ℕ} {s t : Finset ℕ}
lemma combine_lt {n : ℕ} (h : n ∈ combine m q s t) : n < m*q :=
  mem_range.mp (mem_filter.mp h).1
lemma residue_lt {r : ℕ} (hm : m=6 ∨ m=30 ∨ m=210) (hr : r ∈ residues N m) : r < m := by
  rcases hm with rfl|rfl|rfl
  · exact combine_lt (m:=2) (q:=3) (s:=allowed N 2) (t:=allowed N 3) hr
  · exact combine_lt (m:=6) (q:=5) (s:=six N) (t:=allowed N 5) hr
  · exact combine_lt (m:=30) (q:=7) (s:=thirty N) (t:=allowed N 7) hr
lemma combine_bound (hc : m.Coprime q) (s t : Finset ℕ) :
    (combine m q s t).card ≤ s.card*t.card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun n => (n % m, n % q)) ?_ ?_
  · intro n hn
    exact mem_product.mpr (mem_filter.mp hn).2
  intro i hi j hj h
  exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp (Prod.mk.inj h)).eq_of_lt_of_lt
    (combine_lt hi) (combine_lt hj)
lemma allowed_card (N : ℕ) (hq : 0 < q) :
    (allowed N q).card = if q ∣ N then q-1 else q-2 := by
  have hh : ((range q).erase 0).card = q-1 := by
    rw [card_erase_of_mem (mem_range.mpr hq),card_range]
  unfold allowed
  by_cases hd : q ∣ N
  · rw [ite_eq_left hd,Nat.mod_eq_zero_of_dvd hd,erase_idem,hh]
  · have he : N % q ≠ 0 := mt Nat.dvd_of_mod_eq_zero hd
    rw [ite_eq_right hd,card_erase_of_mem
      (mem_erase.mpr ⟨he,mem_range.mpr (Nat.mod_lt N hq)⟩),hh]
    omega
lemma combine_mem (hm : 0 < m) (hq : 0 < q) (ha : p % m ∈ s) (hb : p % q ∈ t) :
    p % (m*q) ∈ combine m q s t := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m q),Nat.mod_mod_of_dvd _ (dvd_mul_left q m)]
  exact ⟨ha,hb⟩
lemma allowed_row (hp : p ∈ rows .first N (exp (38/16)))
    (hq : q.Prime) (hl : q ≤ 7) : p % q ∈ allowed N q := by
  obtain ⟨hlt,hpr,_,hb,_,hs⟩ := mem_rows.mp hp
  have hpp : 53 < p := hb rfl
  have hn : p % q ≠ 0 := by
    intro he
    obtain h|h := (Nat.dvd_prime hpr).mp (Nat.dvd_of_mod_eq_zero he)
    · exact hq.ne_one h
    · omega
  have hu : p % q ≠ N % q := by
    intro he
    have hd := (Nat.modEq_iff_dvd' hlt.le).mp he
    have hr := hs q (Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩)
    have hh : (q:ℝ) ≤ 7 := by exact_mod_cast hl
    exact (not_lt_of_ge (hh.trans ((by norm_num : (7:ℝ) ≤ 10).trans cut_size.1))) hr
  exact mem_erase.mpr ⟨hu,mem_erase.mpr ⟨hn,mem_range.mpr (Nat.mod_lt _ hq.pos)⟩⟩
lemma residue_row (hm : m=6 ∨ m=30 ∨ m=210) (hp : p ∈ rows .first N (exp (38/16))) :
    p % m ∈ residues N m := by
  have h6 : p % 6 ∈ six N :=
    combine_mem (m:=2) (q:=3) (by decide) (by decide)
      (allowed_row hp (by decide) (by decide)) (allowed_row hp (by decide) (by decide))
  have h30 : p % 30 ∈ thirty N :=
    combine_mem (m:=6) (q:=5) (by decide) (by decide)
      h6 (allowed_row hp (by decide) (by decide))
  have h210 : p % 210 ∈ twoTen N :=
    combine_mem (m:=30) (q:=7) (by decide) (by decide)
      h30 (allowed_row hp (by decide) (by decide))
  rcases hm with rfl|rfl|rfl
  · exact h6
  · exact h30
  · exact h210
end ChenLoghat.Square
end
end

/- LoghatResidues -/
section
noncomputable section
namespace ChenLoghat.Square
open Real Finset SpectralChen.Intervals.Rows SpectralChen.Resolvent
private lemma small_counts (N : ℕ) :
    (six N).card ≤ (allowed N 3).card ∧
    (thirty N).card ≤ (allowed N 3).card * (allowed N 5).card ∧
    (twoTen N).card ≤ (allowed N 3).card * (allowed N 5).card * (allowed N 7).card := by
  have hv : (allowed N 2).card ≤ 1 := by
    rw [allowed_card N (by decide)]
    split <;> decide
  have h6 : (six N).card ≤ (allowed N 3).card := by
    apply (combine_bound (m:=2) (q:=3) (by decide) _ _).trans
    simpa only [one_mul] using Nat.mul_le_mul_right (allowed N 3).card hv
  have h30 : (thirty N).card ≤ (allowed N 3).card * (allowed N 5).card :=
    (combine_bound (m:=6) (q:=5) (by decide) _ _).trans (Nat.mul_le_mul_right _ h6)
  exact ⟨h6,h30,(combine_bound (m:=30) (q:=7) (by decide) _ _).trans (Nat.mul_le_mul_right _ h30)⟩
private lemma v_eq (N : ℕ) :
    V N (exp (38/16)) =
      (if 7 ∣ N then 1 else 5/6) * (if 5 ∣ N then 1 else 3/4) *
        (if 3 ∣ N then 1 else 1/2) := by
  have h0 : prob N [] = 1 := by
    rfl
  change V N Z₀ = _
  rw [← prob_full,mask_eq,prob_cons (by decide),prob_cons (by decide),prob_cons (by decide),h0]
  norm_num [g]
lemma residue_count (N : ℕ) {m : ℕ} (hm : m=6 ∨ m=30 ∨ m=210) :
    ((residues N m).card : ℝ) ≤ V N (exp (38/16)) * m * density m := by
  obtain ⟨h6,h30,h210⟩ := small_counts N
  rw [v_eq]
  rcases hm with rfl|rfl|rfl
  · refine le_trans (Nat.cast_le (α:=ℝ) |>.mpr h6) ?_
    rw [allowed_card N (by decide)]
    split_ifs <;> norm_num [density]
  · refine le_trans (Nat.cast_le (α:=ℝ) |>.mpr h30) ?_
    rw [allowed_card N (by decide),allowed_card N (by decide)]
    split_ifs <;> norm_num [density]
  · refine le_trans (Nat.cast_le (α:=ℝ) |>.mpr h210) ?_
    rw [allowed_card N (by decide),allowed_card N (by decide),allowed_card N (by decide)]
    split_ifs <;> norm_num [density]
end ChenLoghat.Square
end
end

/- LoghatSquares -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open Real Finset
namespace Square
variable {N q b : ℕ}
lemma density_wheel (q : ℕ) :
    mulCharge q * density (wPeriod q) = (wNum q:ℝ)/wDen q := by
  by_cases h₁ : q < 587
  · have h₂ : q < 900 := by omega
    norm_num [density,wPeriod,wNum,wDen,mulCharge,h₁,h₂]
  by_cases h₂ : q < 900
  · norm_num [density,wPeriod,wNum,wDen,mulCharge,h₁,h₂]
  by_cases h₃ : q < 3367 <;> norm_num [density,wPeriod,wNum,wDen,mulCharge,h₁,h₂,h₃]
lemma apply_bill (hq : q.Prime) (hw : 47 ≤ q)
    (hb : 0 < b) (hn : 100000000*b ≤ N) (hu : log N ≤ 22) :
    mulCharge q*hS N (exp (38/16)) (sq q) ≤
      B .first N (exp (38/16)) * ((billed b q:ℝ)/1000000000000) := by
  have hm := period_cases q
  apply bill_from_count hq hw hb hn hu (U:=residues N (wPeriod q))
    (fun _ hp => residue_row hm hp)
  refine (mul_le_mul_of_nonneg_left (residue_count N hm) (mulCharge_nonneg q)).trans ?_
  rw [←density_wheel]
  exact le_of_eq (by ring)
end Square
open Square
theorem large_squares {N : ℕ} {y : ℝ} (_he : Even N) (hl : 21 ≤ log N)
    (hu : log N ≤ 22) (hy : exp (102/16) ≤ y) :
    (∑ q ∈ (band N (exp (38/16)) y).filter (fun q => 47 ≤ q), hS N (exp (38/16)) (sq q))/2 +
      (∑ q ∈ outer N y, hS N (exp (38/16)) (sq q)) ≤ 0.0152*B .first N (exp (38/16)) := by
  obtain ⟨b,n,ht,hb,hn,hN⟩ := choose_bill hl hu
  refine (combine_squares hy).trans (global_bill ht (by omega) hN ?_)
  intro q hq
  obtain ⟨hD,hw⟩ := mem_filter.mp hq
  exact apply_bill (mem_filter.mp hD).2.1 hw hb hn hu
end ChenLoghat
end
end

/- LoghatRoughTiers -/
section
namespace ChenLoghat.Rough
open Finset
inductive Mode where
  | ten | four | one | bare | thirty | six
namespace Mode
def period : Mode → ℕ
  | .six => 6 | .thirty => 30 | _ => 210
def den : Mode → ℕ
  | .six => 15 | .thirty => 25 | _ => 35
def rate : Mode → ℕ
  | .ten => 631 | .four => 750 | .one => 910 | _ => 1000
def err : Mode → ℕ
  | .ten => 56 | .four => 11 | .one => 2 | _ => 1
def primes : Mode → Finset ℕ
  | .ten => {11,13,17,19,23,29,31,37,41,43}
  | .four => {11,13,17,19}
  | .one => {11}
  | _ => ∅
variable (t : Mode)
lemma period_choices : t.period=6 ∨ t.period=30 ∨ t.period=210 := by cases t <;> decide
lemma period_pos : 0 < t.period := by cases t <;> decide
lemma den_pos : 0 < t.den := by cases t <;> decide
lemma dens : Square.density t.period = (8:ℝ)/t.den := by
  cases t <;> norm_num [Square.density,period,den]
lemma prime_bounds : ∀ r ∈ t.primes, Nat.Prime r ∧ r ≤ 43 ∧ Nat.Coprime r t.period := by
  cases t <;> decide
set_option maxHeartbeats 3000000 in
lemma ratio_le : ratio t.primes ≤ (t.rate:ℝ)/1000 := by
  cases t <;> norm_num [primes,rate,ratio,first,second,sum_insert,Finset.erase_insert,
    Finset.erase_insert_of_ne]
lemma loss_le : loss t.primes + 1 ≤ (t.err:ℝ) := by
  cases t <;> norm_num [primes,err,loss]
lemma tariff {q : ℕ} (hp : q.Prime) (hq : 47 ≤ q) :
    Tariff t.primes (t.period*q^2) ((t.rate:ℝ)/1000) t.err := by
  refine ⟨fun r hr => (t.prime_bounds r hr).1,?_,t.ratio_le,t.loss_le,by positivity,?_,by positivity⟩
  · intro r hr
    obtain ⟨hp',hl,hc⟩ := t.prime_bounds r hr
    have hg : q.Coprime r := hp.coprime_iff_not_dvd.mpr (fun hd => by
      have := Nat.le_of_dvd hp'.pos hd
      omega)
    exact Nat.Coprime.mul_right hc (hg.symm.pow_right _)
  · cases t <;> norm_num [rate]
lemma square_coprime {q : ℕ} (hp : q.Prime) (hq : 47 ≤ q) :
    t.period.Coprime (q^2) := by
  have hd : t.period ∣ Square.wheel := by cases t <;> decide
  exact ((Square.wheel_prime hp hq).of_dvd_right hd).symm.pow_right 2
end Mode
end ChenLoghat.Rough
end

/- LoghatRoughTail -/
section
noncomputable section
namespace ChenLoghat.Rough
open Real Finset
lemma reciprocal (S : Finset ℕ) (h : Square.Spaced S 210) {m : ℕ}
    (hm : 210 < m) (hs : ∀ p ∈ S, m ≤ p) :
    ∑ p ∈ S, (1:ℝ)/(p:ℝ)^2 ≤ 1/(210*((m:ℝ)-210)) := by
  induction S using Finset.strongInductionOn generalizing m with
  | _ S ih =>
    have hm' : (210:ℝ) < m := by exact_mod_cast hm
    have hd : 0 < (m:ℝ)-210 := sub_pos.mpr hm'
    by_cases he : S.Nonempty
    · let p := S.min' he
      have hp : p ∈ S := S.min'_mem _
      have hp' : (m:ℝ) ≤ p := by exact_mod_cast hs p hp
      have pp : (210:ℝ) < p := lt_of_lt_of_le hm' hp'
      have hg (q : ℕ) (hq : q ∈ S.erase p) : p+210 ≤ q := by
        have hq' := (mem_erase.mp hq).2
        have hh : p < q := lt_of_le_of_ne (S.min'_le q hq') (Ne.symm (mem_erase.mp hq).1)
        have := h p hp q hq' hh
        omega
      have hb := ih (S.erase p) (erase_ssubset hp) (Square.spaced_sub h (erase_subset _ _))
        (by have := hs p hp; omega : 210 < p+210) hg
      rw [Nat.cast_add, Nat.cast_ofNat, add_sub_cancel_right] at hb
      rw [←add_sum_erase _ _ hp]
      refine (add_le_add (le_refl _) hb).trans ?_
      have hp'' : 0 < (p:ℝ) := by linarith only [pp]
      have hd' : 0 < (p:ℝ)-210 := sub_pos.mpr pp
      apply le_trans _ (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 210*(m-210:ℝ))
        (mul_le_mul_of_nonneg_left (show (m:ℝ)-210 ≤ p-210 by linarith only [hp']) (by norm_num)))
      field_simp
      nlinarith
    · rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
      positivity
def R : Finset ℕ := (range 210).filter (fun r => r.Coprime 210)
lemma R_card : R.card = 48 := by decide +kernel
lemma R_mem {q : ℕ} (hp : q.Prime) (hq : 47 ≤ q) : q % 210 ∈ R := by
  have hd : 210 ∣ Square.wheel := by decide
  have hh := (Square.wheel_prime hp hq).of_dvd_right hd
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
  unfold Nat.Coprime at *
  rw [←Nat.gcd_rec,Nat.gcd_comm]
  exact hh
lemma split_space (S : Finset ℕ) (r : ℕ) :
    Square.Spaced (S.filter (fun q => q % 210=r)) 210 := by
  intro p hp q hq ht
  have hh : p ≡ q [MOD 210] := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt ht) hh.dvd'
lemma reciprocals (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ 12000 ≤ p) :
    (∑ p ∈ S, (1:ℝ)/(p:ℝ)^2) ≤ 48/(210*(12000-210)) := by
  have hm (p : ℕ) (hp : p ∈ S) : p % 210 ∈ R := R_mem (hs p hp).1 (by have := (hs p hp).2; omega)
  rw [←sum_fiberwise_of_maps_to hm]
  have hh (r : ℕ) (_ : r ∈ R) := reciprocal _ (split_space S r) (by decide : 210 < 12000)
    (fun p hp => (hs p (mem_filter.mp hp).1).2)
  simpa only [sum_const,R_card,nsmul_eq_mul,Nat.cast_ofNat,mul_one_div] using sum_le_sum hh
lemma prime_count (S : Finset ℕ) {X : ℝ} (hx : 0 ≤ X)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ 12000 ≤ p ∧ (p:ℝ) ≤ X) :
    (S.card:ℝ) ≤ 48*(X/210+1) := by
  have hm (p : ℕ) (hp : p ∈ S) : p % 210 ∈ R := R_mem (hs p hp).1 (by have := (hs p hp).2.1; omega)
  have hc : (S.card:ℝ) = ∑ _p ∈ S, (1:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one]
  rw [hc,←sum_fiberwise_of_maps_to hm]
  have hh (r : ℕ) (_ : r ∈ R) : (∑ _p ∈ S.filter (fun p => p % 210=r), (1:ℝ)) ≤ X/210+1 := by
    have hv := Square.packing _ _ (split_space S r)
      (fun p hp => ⟨Nat.cast_nonneg _,(hs p (mem_filter.mp hp).1).2.2⟩) hx
    rw [sum_const,nsmul_eq_mul,mul_one]
    norm_num only [Nat.cast_ofNat] at hv
    linarith only [hv]
  simpa only [sum_const,R_card,nsmul_eq_mul,Nat.cast_ofNat] using sum_le_sum hh
end ChenLoghat.Rough
end
end

/- LoghatRoughCut -/
section
noncomputable section
namespace ChenLoghat.Rough
open Real Finset SpectralChen.Intervals.Rows
variable {N q : ℕ} {y : ℝ}
lemma stronger : (exp (38/16)) ≤ (exp (40/16)) := exp_le_exp.mpr (by norm_num)
lemma cut40 : 12 ≤ (exp (40/16)) ∧ (exp (40/16)) < 13 := by
  have hr : (exp (40/16))^2 = (exp 1)^5 := by
    rw [pow_two,←Real.exp_add,←Real.exp_nat_mul]
    norm_num
  have hl : (12:ℝ)^2 ≤ (exp (40/16))^2 := by
    rw [hr]
    apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (by linarith only [exp_one_gt_d9]) 5)
    norm_num
  have hu : (exp (40/16))^2 < (13:ℝ)^2 := by
    rw [hr]
    exact (pow_le_pow_left₀ (exp_pos 1).le (by linarith only [exp_one_lt_d9] :
      exp 1 ≤ (2.719:ℝ)) 5).trans_lt (by norm_num)
  constructor <;> nlinarith only [hl,hu,exp_pos (40/16)]
lemma V40 (N : ℕ) : 9/10 * V N (exp (38/16)) ≤ V N (exp (40/16)) := by
  have h38 : ⌊(exp (38/16))⌋₊ = 10 := (Nat.floor_eq_iff (exp_pos _).le).mpr (by have h := cut_size; unfold Z₀ at h; norm_num at h ⊢; exact h)
  have h40 : ⌊(exp (40/16))⌋₊ = 12 := (Nat.floor_eq_iff (exp_pos _).le).mpr (by have h := cut40; norm_num at h ⊢; exact h)
  have hv := V_pos N (exp (38/16))
  have he : V N (exp (40/16)) = V N (exp (38/16)) * (if 11 ∣ N then 1 else 9/10) := by
    rw [V,V,h38,h40,prod_filter,prod_filter]
    rw [prod_range_succ]
    rw [show (12:ℕ) = 11+1 from rfl,prod_range_succ]
    by_cases h : 11 ∣ N <;> norm_num [h]
  rw [he]
  split <;> linarith
lemma B40 (N : ℕ) : 9/10 * B .first N (exp (38/16)) ≤ B .first N (exp (40/16)) := by
  rw [B,B]
  linarith only [mul_le_mul_of_nonneg_left (V40 N) (Nat.cast_nonneg (α:=ℝ) N)]
lemma rows40 (N : ℕ) : rows .first N (exp (40/16)) ⊆ rows .first N (exp (38/16)) := by
  intro p hp
  obtain ⟨hlt,hp,hc,hr,he,hh⟩ := mem_rows.mp hp
  exact mem_rows.mpr ⟨hlt,hp,hc,hr,he,fun r h => stronger.trans_lt (hh r h)⟩
lemma sum40 (N q : ℕ) : hS N (exp (40/16)) q ≤ hS N (exp (38/16)) q := by
  exact sum_le_sum_of_subset_of_nonneg (rows40 N)
    (fun p _ _ => by split; exact ChenLoghat.weight_nonneg N p; exact le_rfl)
lemma band40 (N : ℕ) (y : ℝ) : band N (exp (40/16)) y ⊆ band N (exp (38/16)) y := by
  intro p hp
  obtain ⟨ht,hu⟩ := mem_filter.mp hp
  obtain ⟨hr,hpr,hl⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hr,hpr,stronger.trans_lt hl⟩,hu⟩
lemma both40 (N : ℕ) (y : ℝ) :
    (∑ q ∈ (band N (exp (40/16)) y).filter (fun q => 47 ≤ q), hS N (exp (40/16)) (sq q))/2 +
      (∑ q ∈ outer N y, hS N (exp (40/16)) (sq q)) ≤
    (∑ q ∈ (band N (exp (38/16)) y).filter (fun q => 47 ≤ q), hS N (exp (38/16)) (sq q))/2 +
      (∑ q ∈ outer N y, hS N (exp (38/16)) (sq q)) := by
  refine add_le_add (div_le_div_of_nonneg_right ?_ (by norm_num)) (sum_le_sum (fun q _ => sum40 N _))
  refine (sum_le_sum (fun q _ => sum40 N _)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (band40 N y))
    (fun q _ _ => hS_nonneg N (exp (38/16)) _)
end ChenLoghat.Rough
end
end

/- LoghatRoughBound -/
section
noncomputable section
namespace ChenLoghat.Rough
open SpectralChen.Intervals.Rows
open Real Finset
variable {q N : ℕ} {H : ℝ}
def uprice (t : Mode) (N q : ℕ) (H : ℝ) :=
  6 * H * 8 / t.den * (0.17 * (t.rate / 1000 : ℝ) / (q:ℝ)^2 + 0.70*t.err*t.period/N)
lemma inner_rows (t : Mode) (hp : q.Prime) (hq : 47 ≤ q) (N r : ℕ) :
    Rows t.primes (((rows .first N (exp (38/16))).filter (fun p => sq q ∣ N-p)).filter
      (fun p => p % t.period = r)) (t.period*q^2) := by
  constructor
  · intro p h s hs
    obtain ⟨_,hpr,_,hb,_⟩ := mem_rows.mp (mem_filter.mp (mem_filter.mp h).1).1
    have hl := hb rfl
    obtain ⟨hsp,hb',_⟩ := t.prime_bounds s hs
    intro hd
    obtain h1|h1 := (Nat.dvd_prime hpr).mp hd
    · exact hsp.ne_one h1
    · omega
  · intro p h p' h'
    obtain ⟨ht,he⟩ := mem_filter.mp h
    obtain ⟨ht',he'⟩ := mem_filter.mp h'
    obtain ⟨hm,hd⟩ := mem_filter.mp ht
    obtain ⟨hm',hd'⟩ := mem_filter.mp ht'
    have ha : p ≡ p' [MOD t.period] := he.trans he'.symm
    have hb : p ≡ p' [MOD q^2] :=
      ((Nat.modEq_iff_dvd' (mem_rows.mp hm).1.le).mpr hd).trans
        ((Nat.modEq_iff_dvd' (mem_rows.mp hm').1.le).mpr hd').symm
    exact (Nat.modEq_and_modEq_iff_modEq_mul (t.square_coprime hp hq)).mp ⟨ha,hb⟩
lemma class_bound (t : Mode) (hp : q.Prime) (hq : 47 ≤ q) (hn : 0 < N) (hu : log N ≤ H) :
    hS N (exp (38/16)) (sq q) ≤ ((Square.residues N t.period).card:ℝ)*
      (H*(0.17*(N*(t.rate/1000:ℝ))/(t.period*q^2:ℕ)+0.70*t.err)) := by
  let S := (rows .first N (exp (38/16))).filter (fun p => sq q ∣ N-p)
  have ht (p : ℕ) (h : p ∈ S) : p % t.period ∈ Square.residues N t.period :=
    Square.residue_row t.period_choices (mem_filter.mp h).1
  rw [hS,←sum_filter,←sum_fiberwise_of_maps_to (g:=fun p : ℕ => p % t.period) ht]
  have hw (r : ℕ) (_ : r ∈ Square.residues N t.period) :
      (∑ p ∈ S.filter (fun p => p % t.period = r), weight N p) ≤
      H*(0.17*(N*(t.rate/1000:ℝ))/(t.period*q^2:ℕ)+0.70*t.err) := by
    refine weighted_span (t.tariff hp hq) (Nat.mul_pos t.period_pos (pow_pos hp.pos 2))
      (inner_rows t hp hq N r) hn ?_ hu
    intro p h
    have hh := mem_rows.mp (mem_filter.mp (mem_filter.mp h).1).1
    exact ⟨hh.2.1.pos,hh.1.le⟩
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hw
lemma upper (t : Mode) (hp : q.Prime) (hq : 47 ≤ q) (hn : 0 < N) (hu : log N ≤ H) :
    hS N (exp (38/16)) (sq q) ≤ B .first N (exp (38/16)) * uprice t N q H := by
  have hv := Square.residue_count N t.period_choices
  rw [t.dens] at hv
  have hh : 0 ≤ H := (log_natCast_nonneg N).trans hu
  refine (class_bound t hp hq hn hu).trans ((mul_le_mul_of_nonneg_right hv (by positivity)).trans ?_)
  have hm := t.period_pos
  have hd := t.den_pos
  have hq' := hp.pos
  rw [B,uprice]
  exact le_of_eq (by push_cast;field_simp)
end ChenLoghat.Rough
end
end

/- LoghatRoughTables -/
section
namespace ChenLoghat.Rough
structure Zone where
  H : ℕ
  b : ℕ
  s : ℕ
  k1 : ℕ
  k2 : ℕ
  k3 : ℕ
  k4 : ℕ
  k5 : ℕ
def a22 : Zone := ⟨23,35,59000,105,265,600,1420,5320⟩
def a23 : Zone := ⟨25,97,98000,170,445,1000,2360,8860⟩
def a25 : Zone := ⟨27,720,268000,475,1215,2735,6460,12000⟩
def a27 : Zone := ⟨30,5300,728000,1270,3300,7420,12000,12000⟩
namespace Zone
def mode (a : Zone) (q : ℕ) : Mode :=
  if q < a.k1 then .ten else if q < a.k2 then .four else if q < a.k3 then .one
  else if q < a.k4 then .bare else if q < a.k5 then .thirty else .six
def charge (a : Zone) (q : ℕ) : ℕ :=
  let t := a.mode q
  6*a.H*Square.wNum q*(170000000*t.rate*a.b+7000*t.err*t.period*q^2) /
    (t.den*a.b*q^2) + 1
def billed (a : Zone) (q : ℕ) :=
  if 47 ≤ q ∧ q.gcd Square.wheel = 1 then a.charge q else 0
def little (a : Zone) (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => little a t n + a.billed (t+n)
def pages (a : Zone) : ℕ → ℕ
  | 0 => 0
  | n+1 => pages a n + little a (n*1000) 1000
lemma read_little (a : Zone) (t n : ℕ) :
    (∑ i ∈ Finset.range n, a.billed (t+i)) = little a t n := by
  induction n with
  | zero => simp [little]
  | succ n ih => rw [Finset.sum_range_succ,ih,little]
lemma read_pages (a : Zone) (n : ℕ) :
    (∑ i ∈ Finset.range (n*1000), a.billed i) = pages a n := by
  induction n with
  | zero => simp [pages]
  | succ n ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,read_little,pages]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem table22 : a22.pages 12 = 10158360243 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem table23 : a23.pages 12 = 10023406283 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem table25 : a25.pages 12 = 9729036632 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem table27 : a27.pages 12 = 10330773561 := by decide +kernel
end Zone
end ChenLoghat.Rough
end

/- LoghatRoughBeyond -/
section
noncomputable section
namespace ChenLoghat.Rough.Zone
open Real Finset SpectralChen.Intervals.Rows
def tail (a : Zone) : ℝ :=
  6*a.H*8/15 * (0.17*(48/(210*(12000-210))) +
    4.2 * (48/(210*a.s) + 48/(a.s:ℝ)^2))
variable {a : Zone} {N : ℕ}
lemma count_over_N {S : Finset ℕ} (hs : 0 < a.s) (hn : a.s^2 ≤ N)
    (hh : ∀ q ∈ S, Nat.Prime q ∧ 12000 ≤ q ∧ q^2 < N) :
    (S.card:ℝ)/N ≤ 48/(210*a.s)+48/(a.s:ℝ)^2 := by
  have hs' : 0 < (a.s:ℝ) := by exact_mod_cast hs
  have hn' : (a.s:ℝ)^2 ≤ N := by exact_mod_cast hn
  have hn₀ : 0 < (N:ℝ) := (sq_pos_of_pos hs').trans_le hn'
  have hd : 0 < √N := Real.sqrt_pos.mpr hn₀
  have hg : (a.s:ℝ) ≤ √N := (le_sqrt hs'.le hn₀.le).mpr hn'
  have hm := prime_count S (sqrt_nonneg (N:ℝ))
    (fun p hp => ⟨(hh p hp).1,(hh p hp).2.1,
      (le_sqrt (Nat.cast_nonneg _) hn₀.le).mpr (by exact_mod_cast (hh p hp).2.2.le)⟩)
  refine (div_le_div_of_nonneg_right hm hn₀.le).trans ?_
  have he : 48*(√N/210+1)/N = 48/(210*√N)+48/(N:ℝ) := by
    field_simp
    nlinarith only [sq_sqrt hn₀.le]
  rw [he]
  exact add_le_add (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left hg (by norm_num))) (div_le_div_of_nonneg_left (by norm_num)
      (by positivity) hn')
lemma tail_prices {S : Finset ℕ} (hs : 0 < a.s) (hn : a.s^2 ≤ N)
    (hh : ∀ q ∈ S, Nat.Prime q ∧ 12000 ≤ q ∧ q^2 < N) :
    (∑ q ∈ S, uprice .six N q a.H) ≤ a.tail := by
  have he (q : ℕ) : uprice .six N q a.H =
      6*a.H*8/15 * (0.17*(1/(q:ℝ)^2)+4.2*(1/(N:ℝ))) := by
    norm_num only [uprice,Mode.period,Mode.den,Mode.rate,Mode.err,Nat.cast_ofNat]
    ring
  rw [sum_congr rfl (fun q _ => he q),←mul_sum,sum_add_distrib,←mul_sum,
      sum_const,nsmul_eq_mul,tail]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add (mul_le_mul_of_nonneg_left (reciprocals S
    (fun p hp => ⟨(hh p hp).1,(hh p hp).2.1⟩)) (by norm_num)) ?_
  rw [mul_left_comm, mul_one_div]
  exact mul_le_mul_of_nonneg_left (count_over_N hs hn hh) (by norm_num)
lemma tail_bill {S : Finset ℕ} (hs : 0 < a.s) (hn : a.s^2 ≤ N)
    (h4 : 4 ≤ N) (hu : log N ≤ a.H)
    (hh : ∀ q ∈ S, Nat.Prime q ∧ 12000 ≤ q) :
    (∑ q ∈ S, Square.mulCharge q*hS N (exp (38/16)) (sq q)) ≤ B .first N (exp (38/16)) * a.tail := by
  let T := S.filter (fun q => q^2 < N)
  have ht (q : ℕ) (hq : q ∈ T) : Nat.Prime q ∧ 12000 ≤ q ∧ q^2 < N := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hq
    exact ⟨(hh q h1).1,(hh q h1).2,h2⟩
  have hz (q : ℕ) (hq : q ∈ S) (he : q ∉ T) :
      Square.mulCharge q * hS N (exp (38/16)) (sq q) = 0 := by
    have hl : N ≤ q^2 := not_lt.mp (fun h => he (mem_filter.mpr ⟨hq,h⟩))
    rw [Square.above hl,mul_zero]
  rw [←sum_subset (filter_subset _ S) hz]
  have he (q : ℕ) (hq : q ∈ T) : Square.mulCharge q*hS N (exp (38/16)) (sq q) ≤
      B .first N (exp (38/16)) * uprice .six N q a.H := by
    obtain ⟨hp,hb,_⟩ := ht q hq
    rw [Square.mulCharge,ite_eq_right (by omega : ¬q<587),one_mul]
    exact upper .six hp (by omega) (by omega) hu
  refine (sum_le_sum he).trans ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (tail_prices hs hn ht) (B_pos h4 .first (exp (38/16))).le
end ChenLoghat.Rough.Zone
end
end

/- LoghatRoughReceipt -/
section
noncomputable section
namespace ChenLoghat.Rough.Zone
open Real Finset SpectralChen.Intervals.Rows
variable {a : Zone} {N q : ℕ}
lemma charge_ge (hp : 0 < q) (hb : 0 < a.b) :
    6*(a.H:ℝ)*Square.wNum q *
      (170000000*(a.mode q).rate*a.b+7000*(a.mode q).err*(a.mode q).period*(q:ℝ)^2) ≤
    (a.charge q:ℝ)*((a.mode q).den*a.b*(q:ℝ)^2) := by
  let t := a.mode q
  let x := 6*a.H*Square.wNum q*(170000000*t.rate*a.b+7000*t.err*t.period*q^2)
  let d := t.den*a.b*q^2
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos t.den_pos hb) (pow_pos hp _)
  have h : x < a.charge q * d :=
    (Nat.div_lt_iff_lt_mul hd).mp (show x/d < x/d+1 by omega)
  dsimp [x,d,t] at h
  exact_mod_cast h.le
lemma w_charge (q : ℕ) : Square.mulCharge q * 8 = (Square.wNum q:ℝ) := by
  unfold Square.mulCharge Square.wNum
  split <;> norm_num
lemma price_le (hp : q.Prime) (hq : 47 ≤ q) (hb : 0 < a.b) (hn : 100000000*a.b ≤ N) :
    Square.mulCharge q*uprice (a.mode q) N q a.H ≤ (a.billed q:ℝ)/1000000000000 := by
  have hb' : 0 < (a.b:ℝ) := by exact_mod_cast hb
  have hp' : 0 < (q:ℝ) := by exact_mod_cast hp.pos
  have hd := (a.mode q).den_pos
  have hl : 100000000*(a.b:ℝ) ≤ N := by exact_mod_cast hn
  have hu := div_le_div_of_nonneg_left
    (show 0 ≤ 0.70*((a.mode q).err:ℝ)*(a.mode q).period by positivity)
    (show (0:ℝ)<100000000*a.b by positivity) hl
  rw [billed,ite_eq_left (And.intro hq (Square.wheel_prime hp hq).gcd_eq_one),uprice,
    ←mul_assoc,←mul_div_assoc,←mul_assoc,mul_comm (Square.mulCharge q),mul_assoc,w_charge]
  apply (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hu)
    (show 0 ≤ 6*(a.H:ℝ)*Square.wNum q/(a.mode q).den by positivity)).trans
  field_simp
  linarith only [charge_ge hp.pos hb]
lemma partial_bill {S : Finset ℕ} (hb : 0 < a.b) (hn : 100000000*a.b ≤ N)
    (hu : log N ≤ a.H) (hs : ∀ q ∈ S, Nat.Prime q ∧ 47 ≤ q ∧ q < 12000) :
    (∑ q ∈ S, Square.mulCharge q * hS N (exp (38/16)) (sq q)) ≤ B .first N (exp (38/16)) * ((a.pages 12:ℝ)/1000000000000) := by
  have hr : S ⊆ range (12*1000) := fun q h => mem_range.mpr (hs q h).2.2
  have hh (q : ℕ) (h : q ∈ S) : Square.mulCharge q * hS N (exp (38/16)) (sq q) ≤
      B .first N (exp (38/16)) * ((a.billed q:ℝ)/1000000000000) := by
    obtain ⟨hp,hq,_⟩ := hs q h
    apply (mul_le_mul_of_nonneg_left (upper (a.mode q) hp hq (by omega) hu)
      (Square.mulCharge_nonneg q)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (price_le hp hq hb hn) (B_pos (by omega) .first (exp (38/16))).le
  have hv := B_pos (N:=N) (by omega) .first (exp (38/16))
  refine (sum_le_sum hh).trans ?_
  apply (sum_le_sum_of_subset_of_nonneg hr (fun q _ _ => by positivity)).trans
  rw [←mul_sum,←sum_div,←Nat.cast_sum,read_pages]
end ChenLoghat.Rough.Zone
end
end

/- LoghatRoughZones -/
section
noncomputable section
namespace ChenLoghat.Rough
open Real Finset SpectralChen.Intervals.Rows
variable {a : Zone} {N : ℕ}
def Zone.cost (a : Zone) : ℝ := (a.pages 12:ℝ)/1000000000000 + a.tail
lemma aggregate (hb : 0 < a.b) (hs : 0 < a.s) (hr : a.s^2 ≤ 100000000*a.b)
    (hn : 100000000*a.b ≤ N) (hu : log N ≤ a.H) :
    (∑ q ∈ (outer N (exp (38/16))).filter (fun q => 47 ≤ q), Square.mulCharge q * hS N (exp (38/16)) (sq q)) ≤
      B .first N (exp (38/16)) * a.cost := by
  let T := (outer N (exp (38/16))).filter (fun q => 47 ≤ q)
  have hw (q : ℕ) (h : q ∈ T) : Nat.Prime q ∧ 47 ≤ q :=
    ⟨(mem_filter.mp (mem_filter.mp h).1).2.1,(mem_filter.mp h).2⟩
  rw [←sum_filter_add_sum_filter_not T (fun q => q < 12000),Zone.cost,mul_add]
  refine add_le_add (Zone.partial_bill hb hn hu ?_) (Zone.tail_bill hs (hr.trans hn) (by omega) hu ?_)
  · intro q h
    obtain ⟨ht,hl⟩ := mem_filter.mp h
    exact ⟨(hw q ht).1,(hw q ht).2,hl⟩
  · intro q h
    obtain ⟨ht,hl⟩ := mem_filter.mp h
    exact ⟨(hw q ht).1,not_lt.mp hl⟩
lemma below {l : ℕ} (hl : (l:ℝ) ≤ log N) (hp : 0 < l)
    (h : 100000000*(a.b:ℝ) ≤ (2.71828:ℝ)^l) : 100000000*a.b ≤ N := by
  have hn : 0 < (N:ℝ) := by
    have hz : N ≠ 0 := fun he => by rw [he,Nat.cast_zero,log_zero] at hl; exact (Nat.cast_pos.mpr hp).not_ge hl
    positivity
  rw [le_log_iff_exp_le hn,←mul_one (l:ℝ),exp_nat_mul] at hl
  have ht := h.trans ((pow_le_pow_left₀ (by norm_num)
    (by linarith only [exp_one_gt_d9] : (2.71828:ℝ) ≤ exp 1) l).trans hl)
  exact_mod_cast ht
lemma choose (hl : 22 ≤ log N) (hu : log N ≤ 30) :
    ∃ a : Zone, 0 < a.b ∧ 0 < a.s ∧ a.s^2 ≤ 100000000*a.b ∧
      100000000*a.b ≤ N ∧ log N ≤ a.H ∧ a.cost ≤ 0.0117 := by
  by_cases h23 : log N ≤ 23
  · refine ⟨a22,by decide,by decide,by decide,below (l:=22) (by norm_num; exact hl)
      (by decide) (by norm_num [a22]),by norm_num [a22]; exact h23,?_⟩
    rw [Zone.cost,Zone.table22]
    norm_num [Zone.tail,a22]
  by_cases h25 : log N ≤ 25
  · refine ⟨a23,by decide,by decide,by decide,below (l:=23) (by norm_num; linarith)
      (by decide) (by norm_num [a23]),by norm_num [a23]; exact h25,?_⟩
    rw [Zone.cost,Zone.table23]
    norm_num [Zone.tail,a23]
  by_cases h27 : log N ≤ 27
  · refine ⟨a25,by decide,by decide,by decide,below (l:=25) (by norm_num; linarith)
      (by decide) (by norm_num [a25]),by norm_num [a25]; exact h27,?_⟩
    rw [Zone.cost,Zone.table25]
    norm_num [Zone.tail,a25]
  refine ⟨a27,by decide,by decide,by decide,below (l:=27) (by norm_num; linarith)
    (by decide) (by norm_num [a27]),by norm_num [a27]; exact hu,?_⟩
  rw [Zone.cost,Zone.table27]
  norm_num [Zone.tail,a27]
end ChenLoghat.Rough
end
end

/- LoghatRough -/
section
noncomputable section
namespace ChenLoghat
open Real Finset SpectralChen.Intervals.Rows
theorem large_squares38 {N : ℕ} {y : ℝ} (_he : Even N) (hl : 22 ≤ log N)
    (hu : log N ≤ 30) (hy : exp (102/16) ≤ y) :
    (∑ q ∈ (band N (exp (38/16)) y).filter (fun q => 47 ≤ q), hS N (exp (38/16)) (sq q))/2 +
      (∑ q ∈ outer N y, hS N (exp (38/16)) (sq q)) ≤ 0.0117*B .first N (exp (38/16)) := by
  obtain ⟨a,hb,hs,hr,hn,hH,hc⟩ := Rough.choose hl hu
  refine (Square.combine_squares hy).trans ((Rough.aggregate hb hs hr hn hH).trans ?_)
  rw [mul_comm (0.0117:ℝ)]
  exact mul_le_mul_of_nonneg_left hc (B_pos (by omega) .first _).le
theorem large_squares40 {N : ℕ} {y : ℝ} (he : Even N) (hl : 22 ≤ log N)
    (hu : log N ≤ 30) (hy : exp (102/16) ≤ y) :
    (∑ q ∈ (band N (exp (40/16)) y).filter (fun q => 47 ≤ q), hS N (exp (40/16)) (sq q))/2 +
      (∑ q ∈ outer N y, hS N (exp (40/16)) (sq q)) ≤ 0.013*B .first N (exp (40/16)) := by
  refine (Rough.both40 N y).trans ((large_squares38 he hl hu hy).trans ?_)
  linarith only [Rough.B40 N]
end ChenLoghat
end
end

/- LoghatSuffix -/
section
noncomputable section
namespace ChenLoghat.Rough
open Real Finset SpectralChen.Intervals.Rows
variable {N Q : ℕ} {y : ℝ} {a : Zone}
def Zone.after (a : Zone) (Q : ℕ) : ℝ := a.cost - (a.little 0 Q:ℝ)/1000000000000
lemma first_cost (a : Zone) (Q : ℕ) :
    (∑ q ∈ range Q, (a.billed q:ℝ)/1000000000000) = (a.little 0 Q:ℝ)/1000000000000 := by
  rw [←sum_div,←Nat.cast_sum]
  simp only [←Zone.read_little,zero_add]
lemma suffix {S : Finset ℕ} (h : ∀ q ∈ S, Q ≤ q ∧ q < 12000) (hQ : Q ≤ 12000) (a : Zone) :
    (∑ q ∈ S, (a.billed q:ℝ)/1000000000000) ≤
      (a.pages 12:ℝ)/1000000000000 - (a.little 0 Q:ℝ)/1000000000000 := by
  have hd : Disjoint S (range Q) :=
    disjoint_left.mpr (fun q hq hr => (h q hq).1.not_gt (mem_range.mp hr))
  have hh : S ∪ range Q ⊆ range (12*1000) := by
    intro q hq
    obtain hs|hs := mem_union.mp hq
    · exact mem_range.mpr (h q hs).2
    · exact mem_range.mpr ((mem_range.mp hs).trans_le hQ)
  rw [le_sub_iff_add_le,←first_cost,←sum_union hd]
  apply (sum_le_sum_of_subset_of_nonneg hh (fun q _ _ => by positivity)).trans
  rw [←sum_div,←Nat.cast_sum,Zone.read_pages]
lemma suffix_bill {S : Finset ℕ} (hb : 0 < a.b) (hn : 100000000*a.b ≤ N)
    (hu : log N ≤ a.H) (hl : 47 ≤ Q) (hr : Q ≤ 12000)
    (hs : ∀ q ∈ S, Nat.Prime q ∧ Q ≤ q ∧ q < 12000) :
    (∑ q ∈ S, Square.mulCharge q * hS N (exp (38/16)) (sq q)) ≤ B .first N (exp (38/16)) *
      ((a.pages 12:ℝ)/1000000000000 - (a.little 0 Q:ℝ)/1000000000000) := by
  have hh (q : ℕ) (h : q ∈ S) : Square.mulCharge q * hS N (exp (38/16)) (sq q) ≤
      B .first N (exp (38/16)) * ((a.billed q:ℝ)/1000000000000) := by
    obtain ⟨hp,hq,_⟩ := hs q h
    apply (mul_le_mul_of_nonneg_left (upper (a.mode q) hp (hl.trans hq) (by omega) hu)
      (Square.mulCharge_nonneg q)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (Zone.price_le hp (hl.trans hq) hb hn) (B_pos (by omega) .first (exp (38/16))).le
  refine (sum_le_sum hh).trans ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (suffix (fun q h => (hs q h).2) hr a) (B_pos (by omega) .first (exp (38/16))).le
lemma subtotal (hb : 0 < a.b) (hs : 0 < a.s) (hr : a.s^2 ≤ 100000000*a.b)
    (hn : 100000000*a.b ≤ N) (hu : log N ≤ a.H) (hQ : 47 ≤ Q) (hQ' : Q ≤ 12000) :
    (∑ q ∈ (outer N (exp (38/16))).filter (fun q => Q ≤ q), Square.mulCharge q * hS N (exp (38/16)) (sq q)) ≤
      B .first N (exp (38/16)) * a.after Q := by
  let T := (outer N (exp (38/16))).filter (fun q => Q ≤ q)
  have hw (q : ℕ) (h : q ∈ T) : Nat.Prime q ∧ Q ≤ q :=
    ⟨(mem_filter.mp (mem_filter.mp h).1).2.1,(mem_filter.mp h).2⟩
  have hc : a.after Q = ((a.pages 12:ℝ)/1000000000000 - (a.little 0 Q:ℝ)/1000000000000) + a.tail := by
    unfold Zone.after Zone.cost
    ring
  rw [←sum_filter_add_sum_filter_not T (fun q => q < 12000),hc,mul_add]
  refine add_le_add (suffix_bill hb hn hu hQ hQ' ?_) (Zone.tail_bill hs (hr.trans hn) (by omega) hu ?_)
  · intro q h
    obtain ⟨ht,hl⟩ := mem_filter.mp h
    exact ⟨(hw q ht).1,(hw q ht).2,hl⟩
  · intro q h
    obtain ⟨ht,hl⟩ := mem_filter.mp h
    exact ⟨(hw q ht).1,not_lt.mp hl⟩
end ChenLoghat.Rough
end
end

/- LoghatFactor -/
section
noncomputable section
namespace ChenLoghat.Rough
open Real Finset SpectralChen.Intervals.Rows
variable {N r L : ℕ} {z : ℝ}
def baseFactor (N : ℕ) (z : ℝ) (p : ℕ) : ℝ :=
  if p.Prime ∧ 3 ≤ p ∧ ¬p ∣ N ∧ (p:ℝ) ≤ z then 1-1/((p:ℝ)-1) else 1
def lowerFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ 11 ≤ p then 1-1/((p:ℝ)-1) else 1
def floorRate (L : ℕ) := ∏ p ∈ range L, lowerFactor p
lemma factorization (hz : 0 ≤ z) (hu : z < (L:ℝ)) (N : ℕ) :
    V N z = ∏ p ∈ range L, baseFactor N z p := by
  have hm : ⌊z⌋₊ < L := (Nat.floor_lt hz).mpr hu
  have hk (p : ℕ) (hp : p ∈ range (⌊z⌋₊+1)) : (p:ℝ) ≤ z :=
    (Nat.le_floor_iff hz).mp (Nat.le_of_lt_succ (mem_range.mp hp))
  rw [V,prod_filter,←prod_subset (range_mono (Nat.succ_le_of_lt hm)) (f:=baseFactor N z)]
  · apply prod_congr rfl
    intro p hp
    simp [baseFactor,hk p hp]
  · intro p _ hp
    have hn : ¬(p:ℝ) ≤ z :=
      fun h => hp (mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff hz).mpr h)))
    simp [baseFactor,hn]
lemma coeff_pos (hr : 3 ≤ r) : 0 < 1-1/((r:ℝ)-1) := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  exact sub_pos.mpr ((div_lt_one (by linarith : 0 < (r:ℝ)-1)).mpr (by linarith))
lemma lower_factor_pos (r : ℕ) : 0 < lowerFactor r := by
  rw [lowerFactor]
  split
  · rename_i h
    exact coeff_pos (by omega)
  · norm_num
lemma base_pos (r N : ℕ) : 0 < baseFactor N (exp (38/16)) r := by
  rw [baseFactor]
  split
  · rename_i h
    exact coeff_pos h.2.1
  · norm_num
lemma comparison (N r : ℕ) (hz : (exp (38/16)) ≤ z) : baseFactor N (exp (38/16)) r * lowerFactor r ≤ baseFactor N z r := by
  rcases lt_or_ge r 11 with h | h
  · have hr : (r:ℝ) ≤ 10 := by exact_mod_cast (show r ≤ 10 by omega)
    have hl : (r:ℝ) ≤ (exp (38/16)) := hr.trans cut_size.1
    simp [baseFactor,lowerFactor,hl,hl.trans hz,h.not_ge]
  · have hr : (11:ℝ) ≤ r := by exact_mod_cast h
    have hl : ¬(r:ℝ) ≤ (exp (38/16)) := (lt_of_lt_of_le cut_size.2 hr).not_ge
    have hu : 3 ≤ r := by omega
    by_cases hp : r.Prime
    · simp only [baseFactor,hl,and_false,ite_false,one_mul,lowerFactor,hp,h,hu,and_self,ite_true]
      split
      · exact le_rfl
      · exact sub_le_self _ (div_nonneg zero_le_one (by linarith only [hr]))
    · simp [baseFactor,lowerFactor,hp]
lemma B_transfer (hz : (exp (38/16)) ≤ z) (hu : z < (L:ℝ)) (N : ℕ) :
    B .first N (exp (38/16)) * floorRate L ≤ B .first N z := by
  have hv : V N (exp (38/16)) * floorRate L ≤ V N z := by
    rw [factorization (exp_pos _).le (hz.trans_lt hu),factorization ((exp_pos _).le.trans hz) hu,
      floorRate,←prod_mul_distrib]
    exact prod_le_prod₀ (fun r _ => mul_nonneg (base_pos r N).le (lower_factor_pos r).le)
      (fun r _ => comparison N r hz)
  rw [B,B]
  linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) N)]
lemma upper_exp {j L : ℕ} (hb : (2.7183:ℝ)^j < (L:ℝ)^16) :
    exp ((j:ℝ)/16) < (L:ℝ) := by
  have he : exp ((j:ℝ)/16)^16 ≤ (2.7183:ℝ)^j := by
    rw [←exp_nat_mul,show ((16:ℕ):ℝ)*((j:ℝ)/16) = j*1 by norm_num;ring,exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [exp_one_lt_d9]) _
  exact lt_of_not_ge (fun hf => (he.trans_lt hb).not_ge (pow_le_pow_left₀ (by positivity) hf 16))
end ChenLoghat.Rough
end
end

/- LoghatAmount -/
section
noncomputable section
namespace ChenLoghat.Rough
open Real Finset SpectralChen.Intervals.Rows
variable {N Q : ℕ} {z y : ℝ}
lemma combine_ge (hQ : Q ≤ 587) (hy : exp (102/16) ≤ y) :
    (∑ q ∈ (band N (exp (38/16)) y).filter (fun q => Q ≤ q),
      hS N (exp (38/16)) (sq q))/2 +
      (∑ q ∈ outer N y, hS N (exp (38/16)) (sq q)) ≤
    ∑ q ∈ (outer N (exp (38/16))).filter (fun q => Q ≤ q),
      Square.mulCharge q * hS N (exp (38/16)) (sq q) := by
  let D := (outer N (exp (38/16))).filter (fun q => Q ≤ q)
  have h586 := Square.floor_y.trans hy
  have h₁ : (band N (exp (38/16)) y).filter (fun q => Q ≤ q) =
      D.filter (fun q : ℕ => (q:ℝ) ≤ y) := by
    ext q
    simp only [D,band,mem_filter]
    tauto
  have hg (q : ℕ) (h : y < q) : 587 ≤ q := by
    have hv : 586 < q := by exact_mod_cast (h586.trans_lt h)
    omega
  have h₂ : outer N y = D.filter (fun q : ℕ => ¬ (q:ℝ) ≤ y) := by
    ext q
    simp only [D,outer,mem_filter,not_le]
    constructor
    · rintro ⟨hr,hp,hlt⟩
      exact ⟨⟨⟨hr,hp,lt_of_le_of_lt ((exp_le_exp.mpr (by norm_num : (38:ℝ)/16 ≤ 102/16)).trans hy) hlt⟩,
        by have := hg q hlt; omega⟩,hlt⟩
    · exact fun h => ⟨h.1.1.1,h.1.1.2.1,h.2⟩
  rw [h₁,h₂,← sum_filter_add_sum_filter_not D (fun q : ℕ => (q:ℝ) ≤ y), sum_div]
  apply add_le_add
  · refine sum_le_sum (fun q _ => ?_)
    have hs := hS_nonneg N (exp (38/16)) (sq q)
    unfold Square.mulCharge
    split <;> linarith
  · refine sum_le_sum (fun q hq => ?_)
    have hh := hg q (not_le.mp (mem_filter.mp hq).2)
    rw [Square.mulCharge,ite_eq_right (not_lt.mpr hh),one_mul]
def Amount (N Q : ℕ) (z y : ℝ) :=
    (∑ q ∈ (band N z y).filter (fun q => Q ≤ q), hS N z (sq q))/2 +
      (∑ q ∈ outer N y, hS N z (sq q))
lemma rows_ge (hz : (exp (38/16)) ≤ z) (N : ℕ) : rows .first N z ⊆ rows .first N (exp (38/16)) := by
  intro p hp
  obtain ⟨hlt,hp,hc,hr,he,hh⟩ := mem_rows.mp hp
  exact mem_rows.mpr ⟨hlt,hp,hc,hr,he,fun r h => hz.trans_lt (hh r h)⟩
lemma sum_ge (hz : (exp (38/16)) ≤ z) (N q : ℕ) : hS N z q ≤ hS N (exp (38/16)) q := by
  exact sum_le_sum_of_subset_of_nonneg (rows_ge hz N)
    (fun p _ _ => by split; exact ChenLoghat.weight_nonneg N p; exact le_rfl)
lemma band_ge (hz : (exp (38/16)) ≤ z) (N : ℕ) (y : ℝ) : band N z y ⊆ band N (exp (38/16)) y := by
  intro p hp
  obtain ⟨ht,hu⟩ := mem_filter.mp hp
  obtain ⟨hr,hpr,hl⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hr,hpr,hz.trans_lt hl⟩,hu⟩
lemma both_ge (hz : (exp (38/16)) ≤ z) (N Q : ℕ) (y : ℝ) :
    (∑ q ∈ (band N z y).filter (fun q => Q ≤ q), hS N z (sq q))/2 +
      (∑ q ∈ outer N y, hS N z (sq q)) ≤
    (∑ q ∈ (band N (exp (38/16)) y).filter (fun q => Q ≤ q), hS N (exp (38/16)) (sq q))/2 +
      (∑ q ∈ outer N y, hS N (exp (38/16)) (sq q)) := by
  refine add_le_add (div_le_div_of_nonneg_right ?_ (by norm_num)) (sum_le_sum (fun q _ => sum_ge hz N _))
  refine (sum_le_sum (fun q _ => sum_ge hz N _)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (band_ge hz N y))
    (fun q _ _ => hS_nonneg N (exp (38/16)) _)
lemma amount_lowered {a : Zone} (hb : 0 < a.b) (hs : 0 < a.s) (hr : a.s^2 ≤ 100000000*a.b)
    (hn : 100000000*a.b ≤ N) (hu : log N ≤ a.H)
    (hQ : 47 ≤ Q) (hQ' : Q ≤ 587) (hz : (exp (38/16)) ≤ z) (hy : exp (102/16) ≤ y) :
    Amount N Q z y ≤ B .first N (exp (38/16)) * a.after Q := by
  exact (both_ge hz N Q y).trans ((combine_ge hQ' hy).trans
    (subtotal hb hs hr hn hu hQ (by omega)))
end ChenLoghat.Rough
end
end

/- LoghatRates -/
section
noncomputable section
namespace ChenLoghat.Rough
open Real Finset SpectralChen.Intervals.Rows
variable {N Q L : ℕ} {z y c : ℝ} {a : Zone}
theorem apply_rate (hh : Amount N Q z y ≤ B .first N (exp (38/16)) * a.after Q)
    (hz : (exp (38/16)) ≤ z) (hu : z < L) (hn : 4 ≤ N)
    (hc : 0 ≤ c) (hk : a.after Q ≤ c * floorRate L) :
    Amount N Q z y ≤ c * B .first N z := by
  refine hh.trans ((mul_le_mul_of_nonneg_left hk (B_pos hn .first (exp (38/16))).le).trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (B_transfer hz hu N) hc
theorem scale_amount (hb : 0 < a.b) (hs : 0 < a.s) (hr : a.s^2 ≤ 100000000*a.b)
    (hn : 100000000*a.b ≤ N) (hu : log N ≤ a.H)
    (hl : 47 ≤ Q) (hr' : Q ≤ 587) (hz : (exp (38/16)) ≤ z) (hy : exp (102/16) ≤ y)
    (hx : z < L) (hc : 0 ≤ c) (hk : a.after Q ≤ c * floorRate L) :
    Amount N Q z y ≤ c * B .first N z :=
  apply_rate (amount_lowered hb hs hr hn hu hl hr' hz hy) hz hx (by omega) hc hk
theorem all_three (hl : 23 ≤ log N) (hu : log N ≤ 30)
    (hQ : 47 ≤ Q) (hQ' : Q ≤ 587) (hz : (exp (38/16)) ≤ z) (hy : exp (102/16) ≤ y)
    (hx : z < L) (hc : 0 ≤ c)
    (h23 : a23.after Q ≤ c * floorRate L)
    (h25 : a25.after Q ≤ c * floorRate L)
    (h27 : a27.after Q ≤ c * floorRate L) :
    Amount N Q z y ≤ c * B .first N z := by
  by_cases h₁ : log N ≤ 25
  · exact scale_amount (a:=a23) (by decide) (by decide) (by decide)
      (below (l:=23) (by norm_num; exact hl) (by decide) (by norm_num [a23]))
      (by norm_num [a23]; exact h₁) hQ hQ' hz hy hx hc h23
  by_cases h₂ : log N ≤ 27
  · exact scale_amount (a:=a25) (by decide) (by decide) (by decide)
      (below (l:=25) (by norm_num; linarith) (by decide) (by norm_num [a25]))
      (by norm_num [a25]; exact h₂) hQ hQ' hz hy hx hc h25
  exact scale_amount (a:=a27) (by decide) (by decide) (by decide)
    (below (l:=27) (by norm_num; linarith) (by decide) (by norm_num [a27]))
    (by norm_num [a27]; exact hu) hQ hQ' hz hy hx hc h27
end ChenLoghat.Rough
end
end

/- LoghatCheap -/
section
noncomputable section
namespace ChenLoghat.Rough
open Real Finset SpectralChen.Intervals.Rows
def PriceAfter (Q : ℕ) (x : ℝ) := a23.after Q ≤ x ∧ a25.after Q ≤ x ∧ a27.after Q ≤ x
theorem cheap {N Q L : ℕ} {z y c x : ℝ} (h : PriceAfter Q x) (hl : 23 ≤ log N) (hu : log N ≤ 30)
    (hQ : 47 ≤ Q) (hQ' : Q ≤ 587) (hz : exp (38/16) ≤ z) (hy : exp (102/16) ≤ y)
    (hx : z < L) (hc : 0 ≤ c) (hk : x ≤ c * floorRate L) :
    Amount N Q z y ≤ c * B .first N z :=
  all_three hl hu hQ hQ' hz hy hx hc (h.1.trans hk) (h.2.1.trans hk) (h.2.2.trans hk)
lemma cheap47 : PriceAfter 47 (11072421/1000000000) := by
  have p23 : a23.little 0 47 = 0 := by decide +kernel
  have p25 : a25.little 0 47 = 0 := by decide +kernel
  have p27 : a27.little 0 47 = 0 := by decide +kernel
  simp only [PriceAfter,Zone.after,Zone.cost,p23,p25,p27,Zone.table23,Zone.table25,Zone.table27]
  norm_num [Zone.tail,a23,a25,a27]
lemma cheap61 : PriceAfter 61 (9013389/1000000000) := by
  have p23 : a23.little 0 61 = 2059032665 := by decide +kernel
  have p25 : a25.little 0 61 = 2182968689 := by decide +kernel
  have p27 : a27.little 0 61 = 2419423316 := by decide +kernel
  simp only [PriceAfter,Zone.after,Zone.cost,p23,p25,p27,Zone.table23,Zone.table25,Zone.table27]
  norm_num [Zone.tail,a23,a25,a27]
lemma cheap97 : PriceAfter 97 (6504091/1000000000) := by
  have p23 : a23.little 0 97 = 4568330427 := by decide +kernel
  have p25 : a25.little 0 97 = 4797841562 := by decide +kernel
  have p27 : a27.little 0 97 = 5310610239 := by decide +kernel
  simp only [PriceAfter,Zone.after,Zone.cost,p23,p25,p27,Zone.table23,Zone.table25,Zone.table27]
  norm_num [Zone.tail,a23,a25,a27]
lemma floor40 : floorRate 13 = 9/10 := by
  norm_num [floorRate,lowerFactor,prod_range_succ]
lemma cut40_upper : exp (40/16) < (13:ℝ) := by
  simpa only [Nat.cast_ofNat] using upper_exp (j:=40) (L:=13) (by norm_num)
lemma floor42 : floorRate 14 = 99/120 := by
  norm_num [floorRate,lowerFactor,prod_range_succ]
lemma cut42_upper : exp (42/16) < (14:ℝ) := by
  simpa only [Nat.cast_ofNat] using upper_exp (j:=42) (L:=14) (by norm_num)
lemma floor46 : floorRate 18 = 1485/1920 := by
  norm_num [floorRate,lowerFactor,prod_range_succ]
lemma cut46_upper : exp (46/16) < (18:ℝ) := by
  simpa only [Nat.cast_ofNat] using upper_exp (j:=46) (L:=18) (by norm_num)
lemma floor48 : floorRate 21 = 25245/34560 := by
  norm_num [floorRate,lowerFactor,prod_range_succ]
lemma cut48_upper : exp (48/16) < (21:ℝ) := by
  simpa only [Nat.cast_ofNat] using upper_exp (j:=48) (L:=21) (by norm_num)
lemma floor51 : floorRate 25 = 530145/760320 := by
  norm_num [floorRate,lowerFactor,prod_range_succ]
lemma cut51_upper : exp (51/16) < (25:ℝ) := by
  simpa only [Nat.cast_ofNat] using upper_exp (j:=51) (L:=25) (by norm_num)
lemma floor53 : floorRate 28 = 530145/760320 := by
  norm_num [floorRate,lowerFactor,prod_range_succ]
lemma cut53_upper : exp (53/16) < (28:ℝ) := by
  simpa only [Nat.cast_ofNat] using upper_exp (j:=53) (L:=28) (by norm_num)
lemma floor55 : floorRate 32 = 415103535/638668800 := by
  norm_num [floorRate,lowerFactor,prod_range_succ]
lemma cut55_upper : exp (55/16) < (32:ℝ) := by
  simpa only [Nat.cast_ofNat] using upper_exp (j:=55) (L:=32) (by norm_num)
lemma floor57 : floorRate 36 = 415103535/638668800 := by
  norm_num [floorRate,lowerFactor,prod_range_succ]
lemma cut57_upper : exp (57/16) < (36:ℝ) := by
  simpa only [Nat.cast_ofNat] using upper_exp (j:=57) (L:=36) (by norm_num)
end ChenLoghat.Rough
end
end

/- LoghatRoughSplit -/
section
noncomputable section
namespace ChenLoghat.Rough
open Real Finset SpectralChen.Intervals.Rows
variable {N Q Y : ℕ} {y : ℝ}
def chargeAt (Y q : ℕ) : ℝ := if q < Y then 1/2 else 1
lemma combine_cut (hY : 587 ≤ Y) (hQ : Q ≤ Y) (hy : (Y:ℝ) ≤ y+1) :
    (∑ q ∈ (band N (exp (38/16)) y).filter (fun q => Q ≤ q),
      hS N (exp (38/16)) (sq q))/2 +
      (∑ q ∈ outer N y, hS N (exp (38/16)) (sq q)) ≤
    ∑ q ∈ (outer N (exp (38/16))).filter (fun q => Q ≤ q),
      chargeAt Y q * hS N (exp (38/16)) (sq q) := by
  let D := (outer N (exp (38/16))).filter (fun q => Q ≤ q)
  have hY' : (587:ℝ) ≤ Y := by exact_mod_cast hY
  have h₁ : (band N (exp (38/16)) y).filter (fun q => Q ≤ q) =
      D.filter (fun q : ℕ => (q:ℝ) ≤ y) := by
    ext q
    simp only [D,band,mem_filter]
    tauto
  have hg (q : ℕ) (h : y < q) : Y ≤ q := by
    have hv : Y < q+1 := by exact_mod_cast (show (Y:ℝ) < q+1 by linarith only [hy,h])
    omega
  have h₂ : outer N y = D.filter (fun q : ℕ => ¬ (q:ℝ) ≤ y) := by
    ext q
    simp only [D,outer,mem_filter,not_le]
    constructor
    · rintro ⟨hr,hp,hlt⟩
      exact ⟨⟨⟨hr,hp,lt_of_le_of_lt (show exp (38/16) ≤ y from (show exp (38/16) ≤ 11 from cut_size.2.le).trans (by linarith only [hy,hY'])) hlt⟩,
        by have := hg q hlt; omega⟩,hlt⟩
    · exact fun h => ⟨h.1.1.1,h.1.1.2.1,h.2⟩
  rw [h₁,h₂,← sum_filter_add_sum_filter_not D (fun q : ℕ => (q:ℝ) ≤ y), sum_div]
  apply add_le_add
  · refine sum_le_sum (fun q _ => ?_)
    have hs := hS_nonneg N (exp (38/16)) (sq q)
    unfold chargeAt
    split <;> linarith
  · refine sum_le_sum (fun q hq => ?_)
    have hh := hg q (not_le.mp (mem_filter.mp hq).2)
    rw [chargeAt,ite_eq_right (not_lt.mpr hh),one_mul]
def pool (N Q : ℕ) := (outer N (exp (38/16))).filter (fun q => Q ≤ q)
def work (N q : ℕ) := Square.mulCharge q * hS N (exp (38/16)) (sq q)
def topline (N Q : ℕ) := ∑ q ∈ pool N Q, work N q
def gapline (N Q : ℕ) :=
  ∑ q ∈ (pool N Q).filter (fun q => q < 587), work N q
lemma split_charge (N q : ℕ) (hY : 587 ≤ Y) :
    chargeAt Y q * hS N (exp (38/16)) (sq q) =
    (work N q + (if Y ≤ q then work N q else 0) +
      (if q < 587 then work N q else 0))/2 := by
  unfold work chargeAt Square.mulCharge
  split_ifs <;> first | omega | ring
lemma split_bound (hY : 587 ≤ Y) (hQ : Q ≤ Y) (hy : (Y:ℝ) ≤ y+1) :
    Amount N Q (exp (38/16)) y ≤ (topline N Q + topline N Y + gapline N Q)/2 := by
  have hf : (pool N Q).filter (fun q => Y ≤ q) = pool N Y := by
    ext q
    simp only [pool,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hQ.trans h.2⟩,h.2⟩⟩
  refine (combine_cut hY hQ hy).trans (le_of_eq ?_)
  change (∑ q ∈ pool N Q, chargeAt Y q * hS N (exp (38/16)) (sq q)) = _
  rw [sum_congr rfl (fun q _ => split_charge N q hY),←sum_div,sum_add_distrib,sum_add_distrib,
    ←sum_filter,←sum_filter,hf]
  rfl
end ChenLoghat.Rough
end
end

/- LoghatRoughFull -/
section
noncomputable section
namespace ChenLoghat.Rough
open Real Finset SpectralChen.Intervals.Rows
variable {N Q Y : ℕ} {y z : ℝ} {a : Zone}
def Zone.gap (a : Zone) (Q : ℕ) :=
  (a.little 0 (max Q 587):ℝ)/1000000000000 - (a.little 0 Q:ℝ)/1000000000000
def Zone.full (a : Zone) (Q Y : ℕ) : ℝ := (a.after Q + a.after Y + a.gap Q)/2
lemma gap_sum {S : Finset ℕ} (h : ∀ q ∈ S, Q ≤ q ∧ q < 587) (a : Zone) :
    (∑ q ∈ S, (a.billed q:ℝ)/1000000000000) ≤ a.gap Q := by
  have hd : Disjoint S (range Q) :=
    disjoint_left.mpr (fun q hq hr => (h q hq).1.not_gt (mem_range.mp hr))
  have hh : S ∪ range Q ⊆ range (max Q 587) := by
    intro q hq
    obtain hs|hs := mem_union.mp hq
    · exact mem_range.mpr ((h q hs).2.trans_le (le_max_right _ _))
    · exact mem_range.mpr ((mem_range.mp hs).trans_le (le_max_left _ _))
  rw [Zone.gap,le_sub_iff_add_le,←first_cost,←first_cost,←sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg hh (fun q _ _ => by positivity)
lemma gap_bound (hb : 0 < a.b) (hn : 100000000*a.b ≤ N) (hu : log N ≤ a.H) (hl : 47 ≤ Q) :
    gapline N Q ≤ B .first N (exp (38/16)) * a.gap Q := by
  let S := (pool N Q).filter (fun q => q < 587)
  have hs (q : ℕ) (h : q ∈ S) : Nat.Prime q ∧ Q ≤ q ∧ q < 587 := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
    exact ⟨(mem_filter.mp h₃).2.1,h₄,h₂⟩
  have hh (q : ℕ) (h : q ∈ S) : work N q ≤ B .first N (exp (38/16)) * ((a.billed q:ℝ)/1000000000000) := by
    obtain ⟨hp,hq,_⟩ := hs q h
    apply (mul_le_mul_of_nonneg_left (upper (a.mode q) hp (hl.trans hq) (by omega) hu)
      (Square.mulCharge_nonneg q)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (Zone.price_le hp (hl.trans hq) hb hn) (B_pos (by omega) .first (exp (38/16))).le
  refine (sum_le_sum hh).trans ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (gap_sum (fun q h => (hs q h).2) a) (B_pos (by omega) .first (exp (38/16))).le
lemma full_bound (hb : 0 < a.b) (hs : 0 < a.s) (hr : a.s^2 ≤ 100000000*a.b)
    (hn : 100000000*a.b ≤ N) (hu : log N ≤ a.H) (hQ : 47 ≤ Q) (hY : 587 ≤ Y)
    (hqy : Q ≤ Y) (hY' : Y ≤ 12000) (hz : (exp (38/16)) ≤ z) (hy : (Y:ℝ) ≤ y+1) :
    Amount N Q z y ≤ B .first N (exp (38/16)) * a.full Q Y := by
  refine (both_ge hz N Q y).trans ((split_bound hY hqy hy).trans ?_)
  have hh := add_le_add (add_le_add (subtotal hb hs hr hn hu hQ (hqy.trans hY'))
    (subtotal hb hs hr hn hu (by omega : 47 ≤ Y) hY')) (gap_bound hb hn hu hQ)
  rw [Zone.full,←mul_div_assoc,mul_add,mul_add]
  exact div_le_div_of_nonneg_right hh (by norm_num)
end ChenLoghat.Rough
end
end

/- LoghatSquare32 -/
section
noncomputable section
namespace ChenLoghat.Rough
open Real Finset SpectralChen.Intervals.Rows
variable {N : ℕ} {y z : ℝ}
def a31 : Zone := ⟨32,290000,5380000,9400,12000,12000,12000,12000⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 18000 in
lemma pages31 : a31.pages 12 = 10756784153 := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 18000 in
lemma part31 : a31.little 0 431 = 9404790487 := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 18000 in
lemma start31 : a31.little 0 587 = 9637714725 := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 18000 in
lemma end31 : a31.little 0 12000 = 10756784153 := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 18000 in
lemma y12000 (hy : exp (160/16) ≤ y) : ((12000:ℕ):ℝ) ≤ y+1 := by
  have he : (2.718:ℝ)^10 ≤ exp (160/16) := by
    rw [show (160:ℝ)/16 = ((10:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _
  push_cast
  linarith only [he,hy]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 18000 in
lemma price431 (hl : 31 ≤ log N) (hu : log N ≤ 32)
    (hz : (exp (38/16)) ≤ z) (hy : exp (160/16) ≤ y) (hx : z < 26) :
    Amount N 431 z y ≤ 0.00165 * B .first N z := by
  have hb : 100000000*a31.b ≤ N :=
    below (l:=31) (by norm_num; exact hl) (by decide) (by norm_num [a31])
  have hh := full_bound (a:=a31) (Q:=431) (Y:=12000) (by decide) (by decide) (by decide)
    hb (by norm_num [a31]; exact hu) (by decide) (by decide) (by decide) (by decide) hz (y12000 hy)
  have hk : a31.full 431 12000 ≤ 0.00165 * floorRate 26 := by
    simp only [Zone.full,Zone.after,Zone.gap,Zone.cost,pages31,
      show max 431 (587:ℕ) = 587 by decide,part31,start31,end31]
    norm_num [Zone.tail,a31,floorRate,lowerFactor,prod_range_succ]
  have hn : 4 ≤ N := (by decide : 4 ≤ 100000000*a31.b).trans hb
  refine hh.trans ((mul_le_mul_of_nonneg_left hk (B_pos hn .first (exp (38/16))).le).trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (B_transfer (L:=26) hz (by simpa using hx) N) (by norm_num)
end ChenLoghat.Rough
end
end

/- LoghatSquare33 -/
section
noncomputable section
namespace ChenLoghat.Rough
open Real Finset SpectralChen.Intervals.Rows
variable {N : ℕ} {y z : ℝ}
def a32 : Zone := ⟨33,789000,8870000,12000,12000,12000,12000,12000⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 18000 in
lemma pages32 : a32.pages 12 = 11080546713 := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 18000 in
lemma part32 : a32.little 0 647 = 10080706058 := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 18000 in
lemma end32 : a32.little 0 12000 = 11080546713 := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 18000 in
lemma price647 (hl : 32 ≤ log N) (hu : log N ≤ 33)
    (hz : (exp (38/16)) ≤ z) (hy : exp (160/16) ≤ y) (hx : z < 26) :
    Amount N 647 z y ≤ 0.001233 * B .first N z := by
  have hb : 100000000*a32.b ≤ N :=
    below (l:=32) (by norm_num; exact hl) (by decide) (by norm_num [a32])
  have hh := full_bound (a:=a32) (Q:=647) (Y:=12000) (by decide) (by decide) (by decide)
    hb (by norm_num [a32]; exact hu) (by decide) (by decide) (by decide) (by decide) hz (y12000 hy)
  have hk : a32.full 647 12000 ≤ 0.001233 * floorRate 26 := by
    simp only [Zone.full,Zone.after,Zone.gap,Zone.cost,pages32,
      show max 647 (587:ℕ) = 647 by decide,part32,end32]
    norm_num [Zone.tail,a32,floorRate,lowerFactor,prod_range_succ]
  have hn : 4 ≤ N := (by decide : 4 ≤ 100000000*a32.b).trans hb
  refine hh.trans ((mul_le_mul_of_nonneg_left hk (B_pos hn .first (exp (38/16))).le).trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (B_transfer (L:=26) hz (by simpa using hx) N) (by norm_num)
end ChenLoghat.Rough
end
end

/- LoghatSquare34 -/
section
noncomputable section
namespace ChenLoghat.Rough
open Real Finset SpectralChen.Intervals.Rows
variable {N : ℕ} {y z : ℝ}
def a33 : Zone := ⟨34,2146000,14640000,12000,12000,12000,12000,12000⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 18000 in
lemma pages33 : a33.pages 12 = 11411327956 := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 18000 in
lemma part33 : a33.little 0 827 = 10631714698 := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 18000 in
lemma end33 : a33.little 0 12000 = 11411327956 := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 18000 in
lemma price827 (hl : 33 ≤ log N) (hu : log N ≤ 34)
    (hz : (exp (38/16)) ≤ z) (hy : exp (160/16) ≤ y) (hx : z < 28) :
    Amount N 827 z y ≤ 0.001085 * B .first N z := by
  have hb : 100000000*a33.b ≤ N :=
    below (l:=33) (by norm_num; exact hl) (by decide) (by norm_num [a33])
  have hh := full_bound (a:=a33) (Q:=827) (Y:=12000) (by decide) (by decide) (by decide)
    hb (by norm_num [a33]; exact hu) (by decide) (by decide) (by decide) (by decide) hz (y12000 hy)
  have hk : a33.full 827 12000 ≤ 0.001085 * floorRate 28 := by
    simp only [Zone.full,Zone.after,Zone.gap,Zone.cost,pages33,
      show max 827 (587:ℕ) = 827 by decide,part33,end33]
    norm_num [Zone.tail,a33,floorRate,lowerFactor,prod_range_succ]
  have hn : 4 ≤ N := (by decide : 4 ≤ 100000000*a33.b).trans hb
  refine hh.trans ((mul_le_mul_of_nonneg_left hk (B_pos hn .first (exp (38/16))).le).trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (B_transfer (L:=28) hz (by simpa using hx) N) (by norm_num)
end ChenLoghat.Rough
end
end

/- LoghatSquareGrid -/
section
noncomputable section
namespace ChenLoghat
open Real Finset SpectralChen.Intervals.Rows
theorem squares40_47 {N : ℕ} {y : ℝ} (_he : Even N) (hl : 23 ≤ log N)
    (hu : log N ≤ 30) (hy : exp (102/16) ≤ y) :
    (∑ q ∈ (band N (exp (40/16)) y).filter (fun q => 47 ≤ q), hS N (exp (40/16)) (sq q))/2 +
      (∑ q ∈ outer N y, hS N (exp (40/16)) (sq q)) ≤ 0.012303*B .first N (exp (40/16)) := by
  refine Rough.cheap (L:=13) Rough.cheap47 hl hu (by decide) (by decide)
    (exp_le_exp.mpr (by norm_num)) hy Rough.cut40_upper (by norm_num) ?_
  rw [Rough.floor40]
  norm_num
theorem squares40_61 {N : ℕ} {y : ℝ} (_he : Even N) (hl : 23 ≤ log N)
    (hu : log N ≤ 30) (hy : exp (102/16) ≤ y) :
    (∑ q ∈ (band N (exp (40/16)) y).filter (fun q => 61 ≤ q), hS N (exp (40/16)) (sq q))/2 +
      (∑ q ∈ outer N y, hS N (exp (40/16)) (sq q)) ≤ 0.010015*B .first N (exp (40/16)) := by
  refine Rough.cheap (L:=13) Rough.cheap61 hl hu (by decide) (by decide)
    (exp_le_exp.mpr (by norm_num)) hy Rough.cut40_upper (by norm_num) ?_
  rw [Rough.floor40]
  norm_num
theorem squares40_97 {N : ℕ} {y : ℝ} (_he : Even N) (hl : 23 ≤ log N)
    (hu : log N ≤ 30) (hy : exp (102/16) ≤ y) :
    (∑ q ∈ (band N (exp (40/16)) y).filter (fun q => 97 ≤ q), hS N (exp (40/16)) (sq q))/2 +
      (∑ q ∈ outer N y, hS N (exp (40/16)) (sq q)) ≤ 0.007227*B .first N (exp (40/16)) := by
  refine Rough.cheap (L:=13) Rough.cheap97 hl hu (by decide) (by decide)
    (exp_le_exp.mpr (by norm_num)) hy Rough.cut40_upper (by norm_num) ?_
  rw [Rough.floor40]
  norm_num
theorem squares42_47 {N : ℕ} {y : ℝ} (_he : Even N) (hl : 23 ≤ log N)
    (hu : log N ≤ 30) (hy : exp (102/16) ≤ y) :
    (∑ q ∈ (band N (exp (42/16)) y).filter (fun q => 47 ≤ q), hS N (exp (42/16)) (sq q))/2 +
      (∑ q ∈ outer N y, hS N (exp (42/16)) (sq q)) ≤ 0.013422*B .first N (exp (42/16)) := by
  refine Rough.cheap (L:=14) Rough.cheap47 hl hu (by decide) (by decide)
    (exp_le_exp.mpr (by norm_num)) hy Rough.cut42_upper (by norm_num) ?_
  rw [Rough.floor42]
  norm_num
theorem squares42_61 {N : ℕ} {y : ℝ} (_he : Even N) (hl : 23 ≤ log N)
    (hu : log N ≤ 30) (hy : exp (102/16) ≤ y) :
    (∑ q ∈ (band N (exp (42/16)) y).filter (fun q => 61 ≤ q), hS N (exp (42/16)) (sq q))/2 +
      (∑ q ∈ outer N y, hS N (exp (42/16)) (sq q)) ≤ 0.010926*B .first N (exp (42/16)) := by
  refine Rough.cheap (L:=14) Rough.cheap61 hl hu (by decide) (by decide)
    (exp_le_exp.mpr (by norm_num)) hy Rough.cut42_upper (by norm_num) ?_
  rw [Rough.floor42]
  norm_num
theorem squares42_97 {N : ℕ} {y : ℝ} (_he : Even N) (hl : 23 ≤ log N)
    (hu : log N ≤ 30) (hy : exp (102/16) ≤ y) :
    (∑ q ∈ (band N (exp (42/16)) y).filter (fun q => 97 ≤ q), hS N (exp (42/16)) (sq q))/2 +
      (∑ q ∈ outer N y, hS N (exp (42/16)) (sq q)) ≤ 0.007884*B .first N (exp (42/16)) := by
  refine Rough.cheap (L:=14) Rough.cheap97 hl hu (by decide) (by decide)
    (exp_le_exp.mpr (by norm_num)) hy Rough.cut42_upper (by norm_num) ?_
  rw [Rough.floor42]
  norm_num
theorem squares46_47 {N : ℕ} {y : ℝ} (_he : Even N) (hl : 23 ≤ log N)
    (hu : log N ≤ 30) (hy : exp (102/16) ≤ y) :
    (∑ q ∈ (band N (exp (46/16)) y).filter (fun q => 47 ≤ q), hS N (exp (46/16)) (sq q))/2 +
      (∑ q ∈ outer N y, hS N (exp (46/16)) (sq q)) ≤ 0.014316*B .first N (exp (46/16)) := by
  refine Rough.cheap (L:=18) Rough.cheap47 hl hu (by decide) (by decide)
    (exp_le_exp.mpr (by norm_num)) hy Rough.cut46_upper (by norm_num) ?_
  rw [Rough.floor46]
  norm_num
theorem squares46_61 {N : ℕ} {y : ℝ} (_he : Even N) (hl : 23 ≤ log N)
    (hu : log N ≤ 30) (hy : exp (102/16) ≤ y) :
    (∑ q ∈ (band N (exp (46/16)) y).filter (fun q => 61 ≤ q), hS N (exp (46/16)) (sq q))/2 +
      (∑ q ∈ outer N y, hS N (exp (46/16)) (sq q)) ≤ 0.011654*B .first N (exp (46/16)) := by
  refine Rough.cheap (L:=18) Rough.cheap61 hl hu (by decide) (by decide)
    (exp_le_exp.mpr (by norm_num)) hy Rough.cut46_upper (by norm_num) ?_
  rw [Rough.floor46]
  norm_num
theorem squares46_97 {N : ℕ} {y : ℝ} (_he : Even N) (hl : 23 ≤ log N)
    (hu : log N ≤ 30) (hy : exp (102/16) ≤ y) :
    (∑ q ∈ (band N (exp (46/16)) y).filter (fun q => 97 ≤ q), hS N (exp (46/16)) (sq q))/2 +
      (∑ q ∈ outer N y, hS N (exp (46/16)) (sq q)) ≤ 0.008410*B .first N (exp (46/16)) := by
  refine Rough.cheap (L:=18) Rough.cheap97 hl hu (by decide) (by decide)
    (exp_le_exp.mpr (by norm_num)) hy Rough.cut46_upper (by norm_num) ?_
  rw [Rough.floor46]
  norm_num
end ChenLoghat
end
end

/- LoghatSquare30 -/
section
noncomputable section
namespace ChenLoghat.Rough
open Real Finset SpectralChen.Intervals.Rows
set_option maxRecDepth 16000 in
lemma part239 : a27.little 0 239 = 8136216772 := by decide +kernel
lemma after239 : a27.after 239 ≤ (0.00263759:ℝ) := by
  simp only [Zone.after,Zone.cost,part239,Zone.table27]
  norm_num [Zone.tail,a27]
theorem price239 {N : ℕ} {z y : ℝ} (hl : 29 ≤ log N) (hu : log N ≤ 30)
    (hz : exp (38/16) ≤ z) (hy : exp (102/16) ≤ y) (hx : z < 26) :
    Amount N 239 z y ≤ 0.003784 * B .first N z := by
  refine scale_amount (a:=a27) (L:=26) (by decide) (by decide) (by decide)
    (below (l:=27) (by norm_num; linarith only [hl]) (by decide) (by norm_num [a27]))
    (by norm_num [a27]; exact hu) (by decide) (by decide) hz hy hx (by norm_num) ?_
  exact after239.trans (by norm_num [floorRate,lowerFactor,prod_range_succ])
end ChenLoghat.Rough
end
end

/- LoghatSquare31 -/
section
noncomputable section
namespace ChenLoghat.Rough
open Real Finset SpectralChen.Intervals.Rows
def a30 : Zone := ⟨31,106000,3250000,5600,12000,12000,12000,12000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem Zone.table30 : a30.pages 12 = 10443094931 := by decide +kernel
set_option maxRecDepth 16000 in
lemma part383 : a30.little 0 383 = 9012740358 := by decide +kernel
lemma after383 : a30.after 383 ≤ (0.0017866:ℝ) := by
  simp only [Zone.after,Zone.cost,part383,Zone.table30]
  norm_num [Zone.tail,a30]
theorem price383 {N : ℕ} {z y : ℝ} (hl : 30 ≤ log N) (hu : log N ≤ 31)
    (hz : exp (38/16) ≤ z) (hy : exp (102/16) ≤ y) (hx : z < 26) :
    Amount N 383 z y ≤ 0.002570 * B .first N z := by
  refine scale_amount (a:=a30) (L:=26) (by decide) (by decide) (by decide)
    (below (l:=30) (by norm_num; linarith only [hl]) (by decide) (by norm_num [a30]))
    (by norm_num [a30]; exact hu) (by decide) (by decide) hz hy hx (by norm_num) ?_
  exact after383.trans (by norm_num [floorRate,lowerFactor,prod_range_succ])
end ChenLoghat.Rough
end
end

/- LoghatSquare35 -/
section
noncomputable section
namespace ChenLoghat.Rough
open Real Finset SpectralChen.Intervals.Rows
variable {N : ℕ} {y z : ℝ}
def a34 : Zone := ⟨35,5830000,24140000,12000,12000,12000,12000,12000⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 18000 in
lemma pages34 : a34.pages 12 = 11745066859 := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 18000 in
lemma part34 : a34.little 0 1021 = 11115888703 := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 18000 in
lemma end34 : a34.little 0 12000 = 11745066859 := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 18000 in
lemma price1021 (hl : 34 ≤ log N) (hu : log N ≤ 35)
    (hz : (exp (38/16)) ≤ z) (hy : exp (160/16) ≤ y) (hx : z < 28) :
    Amount N 1021 z y ≤ 0.000989 * B .first N z := by
  have hb : 100000000*a34.b ≤ N :=
    below (l:=34) (by norm_num; exact hl) (by decide) (by norm_num [a34])
  have hh := full_bound (a:=a34) (Q:=1021) (Y:=12000) (by decide) (by decide) (by decide)
    hb (by norm_num [a34]; exact hu) (by decide) (by decide) (by decide) (by decide) hz (y12000 hy)
  have hk : a34.full 1021 12000 ≤ 0.000989 * floorRate 28 := by
    simp only [Zone.full,Zone.after,Zone.gap,Zone.cost,pages34,
      show max 1021 (587:ℕ) = 1021 by decide,part34,end34]
    norm_num [Zone.tail,a34,floorRate,lowerFactor,prod_range_succ]
  have hn : 4 ≤ N := (by decide : 4 ≤ 100000000*a34.b).trans hb
  refine hh.trans ((mul_le_mul_of_nonneg_left hk (B_pos hn .first (exp (38/16))).le).trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (B_transfer (L:=28) hz (by simpa using hx) N) (by norm_num)
end ChenLoghat.Rough
end
end

/- LoghatFrameColumn -/
section
section
open scoped BigOperators
open Finset
namespace Second.Frames
noncomputable section
variable {ι κ : Type*} (rows : Finset ι) (cols : Finset κ)
    (w : ι → ℝ) (u : κ → ι → ℝ)
def synth (v : κ → ℝ) (x : ι) : ℝ := ∑ j ∈ cols, v j * u j x
def moment (s : ι → ℝ) (j : κ) : ℝ := ∑ x ∈ rows, w x * s x * u j x
def energy (s : ι → ℝ) : ℝ := ∑ x ∈ rows, w x * (s x)^2
def gram (j k : κ) : ℝ := ∑ x ∈ rows, w x * u j x * u k x
end
end Second.Frames
end
section
open scoped BigOperators
open Finset
namespace Second.Frames
noncomputable section
def eligible (K N U : ℕ) : Finset ℕ :=
  (range (U+1)).filter fun p => Nat.Prime p ∧ 3 ≤ p ∧ ¬ p ∣ K*N
def labels (K N U : ℕ) : Finset (Finset ℕ) :=
  (eligible K N U).powerset.filter fun d => (∏ p ∈ d, p) ≤ U
def localH (p : ℕ) : ℝ := 1 / Real.sqrt ((p:ℝ)-2)
def colH (d : Finset ℕ) : ℝ := ∏ p ∈ d, localH p
def localColumn (N p n : ℕ) : ℝ :=
  ((if p ∣ n then 0 else 1) - ((p:ℝ)-1) *
      (if p ∣ N-n then 1 else 0)) / Real.sqrt ((p:ℝ)-2)
def column (N : ℕ) (d : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ d, localColumn N p n
theorem prime_mem_label {K N U p : ℕ} {d : Finset ℕ}
    (hd : d ∈ labels K N U) (hp : p ∈ d) :
    p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ K*N ∧ p ≤ U := by
  unfold labels at hd
  have hh := (mem_powerset.mp (mem_filter.mp hd).1) hp
  have hh' := (mem_filter.mp hh)
  exact ⟨hh'.2.1, hh'.2.2.1, hh'.2.2.2, by simpa using hh'.1⟩
theorem colH_pos {K N U : ℕ} {d : Finset ℕ}
    (hd : d ∈ labels K N U) : 0 < colH d := by
  apply prod_pos
  intro p hp
  have h3 : (3:ℝ) ≤ p := by exact_mod_cast (prime_mem_label hd hp).2.1
  exact div_pos zero_lt_one (Real.sqrt_pos.2 (by linarith))
theorem localH_sq {p : ℕ} (hp : 3 ≤ p) :
    (localH p)^2 = 1/((p:ℝ)-2) := by
  have h3 : (3:ℝ) ≤ p := by exact_mod_cast hp
  unfold localH
  rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
end
end Second.Frames
end
section
open scoped BigOperators Classical
open Finset
namespace Second.Frames
noncomputable section
variable (p : ℕ)
def unitColumn (a x : ZMod p) : ℂ :=
  ((1 : DirichletCharacter ℂ p) x -
    ((p:ℂ)-1)*(if a=x then 1 else 0)) / (Real.sqrt ((p:ℝ)-2):ℂ)
def firstCoeff (a : ZMod p) (χ : DirichletCharacter ℂ p) : ℂ :=
  if χ=1 then 0 else -χ a⁻¹ / (Real.sqrt ((p:ℝ)-2):ℂ)
def squareCoeff (a : ZMod p) (χ : DirichletCharacter ℂ p) : ℂ :=
  if χ=1 then 1 else ((p:ℂ)-3)/((p:ℂ)-2)*χ a⁻¹
variable [Fact p.Prime]
theorem character_norm_unit (χ : DirichletCharacter ℂ p) (a : ZMod p)
    (ha : IsUnit a) : ‖χ a‖ = 1 := by
  obtain ⟨a,rfl⟩ := ha
  exact Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity a)
theorem firstCoeff_norm (hp : 3 ≤ p) (a : ZMod p) (ha : IsUnit a)
    (χ : DirichletCharacter ℂ p) :
    ‖firstCoeff p a χ‖ ≤ localH p := by
  have h3 : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hs : 0 < Real.sqrt ((p:ℝ)-2) := Real.sqrt_pos.2 (by linarith)
  unfold firstCoeff localH
  split_ifs
  · simp
  rw [norm_div, norm_neg, character_norm_unit p χ _ (ha.inv), Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hs]
omit [Fact p.Prime] in
theorem firstCoeff_principal (a : ZMod p) : firstCoeff p a 1 = 0 := by
  simp [firstCoeff]
omit [Fact p.Prime] in
theorem squareCoeff_principal (a : ZMod p) : squareCoeff p a 1 = 1 := by simp [squareCoeff]
theorem squareCoeff_norm (hp : 3 ≤ p) (a : ZMod p) (ha : IsUnit a)
    (χ : DirichletCharacter ℂ p) :
    ‖squareCoeff p a χ‖ ≤ 1 := by
  have h3 : (3:ℝ) ≤ p := by exact_mod_cast hp
  unfold squareCoeff
  split_ifs
  · simp
  rw [norm_mul, character_norm_unit p χ _ ha.inv, mul_one, norm_div]
  have hr (k : ℝ) : ‖(p:ℂ)-(k:ℂ)‖ = |(p:ℝ)-k| := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [show (3:ℂ) = ((3:ℝ):ℂ) by norm_num, show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, hr, hr,
    abs_of_nonneg (by linarith), abs_of_pos (by linarith)]
  exact (div_le_one (by linarith)).mpr (by linarith)
theorem unitColumn_expansion (hp : 3 ≤ p) (a x : ZMod p) (ha : IsUnit a) :
    unitColumn p a x = ∑ χ : DirichletCharacter ℂ p, firstCoeff p a χ * χ x := by
  have hs := DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha x
  have htot : (p.totient : ℂ) = (p:ℂ)-1 := by
    rw [Nat.totient_prime Fact.out]
    exact_mod_cast Nat.cast_sub (show 1 ≤ p by omega)
  rw [htot] at hs
  have h3 : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hden : (Real.sqrt ((p:ℝ)-2):ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by linarith : 0 < (p:ℝ)-2)).ne'
  have hs' (χ : DirichletCharacter ℂ p) :
      firstCoeff p a χ * χ x =
        ((if χ=1 then 1 else 0) * χ x - χ a⁻¹ * χ x) /
          (Real.sqrt ((p:ℝ)-2):ℂ) := by
    unfold firstCoeff
    split_ifs with h
    · subst χ
      rw [MulChar.one_apply ha.inv]
      ring
    · ring
  rw [sum_congr rfl (fun χ _ => hs' χ), ← sum_div, sum_sub_distrib, hs]
  have he : (∑ χ : DirichletCharacter ℂ p, (if χ=1 then 1 else 0)*χ x) =
      (1 : DirichletCharacter ℂ p) x := by simp
  rw [he]
  unfold unitColumn
  split_ifs <;> ring
theorem unitColumn_square_expansion (hp : 3 ≤ p) (a x : ZMod p) (ha : IsUnit a) :
    (unitColumn p a x)^2 =
      ∑ χ : DirichletCharacter ℂ p, squareCoeff p a χ * χ x := by
  have hs := DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha x
  have htot : (p.totient : ℂ) = (p:ℂ)-1 := by
    rw [Nat.totient_prime Fact.out]
    exact_mod_cast Nat.cast_sub (show 1 ≤ p by omega)
  rw [htot] at hs
  have h3 : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hden : (p:ℂ)-2 ≠ 0 := by
    exact_mod_cast (show (p:ℝ)-2 ≠ 0 by linarith)
  have hr : (Real.sqrt ((p:ℝ)-2):ℂ)^2 = (p:ℂ)-2 := by
    exact_mod_cast Real.sq_sqrt (by linarith : 0 ≤ (p:ℝ)-2)
  have he (χ : DirichletCharacter ℂ p) :
      squareCoeff p a χ * χ x =
        ((if χ=1 then 1 else 0) * χ x +
          ((p:ℂ)-3)*χ a⁻¹*χ x)/((p:ℂ)-2) := by
    unfold squareCoeff
    split_ifs with h
    · subst χ
      rw [MulChar.one_apply ha.inv]
      field_simp
      ring
    · ring
  rw [sum_congr rfl (fun χ _ => he χ), ← sum_div, sum_add_distrib]
  have hmul : (∑ χ : DirichletCharacter ℂ p, ((p:ℂ)-3)*χ a⁻¹*χ x) =
      ((p:ℂ)-3)*(∑ χ : DirichletCharacter ℂ p, χ a⁻¹*χ x) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro χ _
    ring
  have hone : (∑ χ : DirichletCharacter ℂ p, (if χ=1 then 1 else 0)*χ x) =
      (1 : DirichletCharacter ℂ p) x := by simp
  rw [hmul, hs, hone]
  unfold unitColumn
  rw [div_pow, hr]
  by_cases hx : a=x
  · subst x
    rw [MulChar.one_apply ha]
    simp
    ring
  · rw [ite_eq_right hx]
    by_cases hu : IsUnit x
    · rw [MulChar.one_apply hu]
      simp [hx]
    · rw [MulChar.map_nonunit _ hu]
      simp [hx]
end
end Second.Frames
end
section
open scoped BigOperators Classical
open Finset
namespace Second.Frames
noncomputable section
theorem unitColumn_cast {p N n : ℕ} (hp : Nat.Prime p) (hn : n ≤ N) :
    unitColumn p (N : ZMod p) (n : ZMod p) = (localColumn N p n : ℂ) := by
  let : Fact p.Prime := ⟨hp⟩
  have hunit : IsUnit (n : ZMod p) ↔ ¬ p ∣ n := by
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  have he : (N : ZMod p) = n ↔ p ∣ N-n := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact ⟨fun h => (Nat.modEq_iff_dvd' hn).1 h.symm,
      fun h => ((Nat.modEq_iff_dvd' hn).2 h).symm⟩
  unfold unitColumn localColumn
  push_cast
  simp only [he]
  by_cases h : p ∣ n
  · have hh : ¬ IsUnit (n : ZMod p) := fun hh => hunit.1 hh h
    rw [MulChar.map_nonunit _ hh, ite_eq_left h]
    split_ifs <;> push_cast <;> ring
  · rw [MulChar.one_apply (hunit.2 h), ite_eq_right h]
    split_ifs <;> push_cast <;> ring
end
end Second.Frames
end
section
open scoped BigOperators Classical
open Finset
namespace Second.Frames
noncomputable section
abbrev Family (d e : Finset ℕ) :=
  ∀ p : (d ∪ e : Finset ℕ), DirichletCharacter ℂ p.val
def tensorCoeff (d e : Finset ℕ) (N : ℕ) (χ : Family d e) : ℂ :=
  ∏ p : (d ∪ e : Finset ℕ),
    if p.val ∈ d ∩ e then squareCoeff p.val N (χ p)
    else firstCoeff p.val N (χ p)
def tensorEval (d e : Finset ℕ) (χ : Family d e) (n : ℕ) : ℂ :=
  ∏ p : (d ∪ e : Finset ℕ), χ p n
def tensorPrincipal (d e : Finset ℕ) : Family d e := fun _ => 1
def singleWeight (d e : Finset ℕ) : ℝ :=
  colH ((d ∪ e).filter (fun p => p ∉ d ∩ e))
theorem tensor_principal_coeff (d e : Finset ℕ) (N : ℕ) :
    tensorCoeff d e N (tensorPrincipal d e) = if d=e then 1 else 0 := by
  unfold tensorCoeff tensorPrincipal
  by_cases hd : d=e
  · subst e
    rw [ite_eq_left rfl]
    apply prod_eq_one
    intro p _
    have hp : p.val ∈ d := by simpa using p.property
    simp [hp, squareCoeff]
  · rw [ite_eq_right hd]
    have hnm : ∃ p ∈ d ∪ e, p ∉ d ∩ e := by
      by_contra hh
      apply hd
      ext p
      push Not at hh
      exact ⟨fun hp => (mem_inter.mp (hh p (mem_union_left e hp))).2,
        fun hp => (mem_inter.mp (hh p (mem_union_right d hp))).1⟩
    obtain ⟨p,hp,hni⟩ := hnm
    refine prod_eq_zero (mem_univ ⟨p,hp⟩) ?_
    simp [hni, firstCoeff]
private theorem union_prime_unit {K N U : ℕ} {d e : Finset ℕ}
    (hd : d ∈ labels K N U) (he : e ∈ labels K N U) {p : ℕ}
    (hp : p ∈ d ∪ e) : p.Prime ∧ 3 ≤ p ∧ IsUnit (N : ZMod p) := by
  have hh : p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ K*N ∧ p ≤ U := by
    rcases mem_union.mp hp with h | h
    · exact prime_mem_label hd h
    · exact prime_mem_label he h
  refine ⟨hh.1,hh.2.1,?_⟩
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, hh.1.coprime_iff_not_dvd]
  exact fun h => hh.2.2.1 (dvd_mul_of_dvd_right h K)
theorem tensorCoeff_norm {K N U : ℕ} {d e : Finset ℕ}
    (hd : d ∈ labels K N U) (he : e ∈ labels K N U)
    (χ : Family d e) : ‖tensorCoeff d e N χ‖ ≤ singleWeight d e := by
  unfold tensorCoeff singleWeight colH
  rw [norm_prod]
  have hh := prod_le_prod₀
    (f := fun p : (d ∪ e : Finset ℕ) =>
      ‖if p.val ∈ d ∩ e then squareCoeff p.val N (χ p)
          else firstCoeff p.val N (χ p)‖)
    (g := fun p : (d ∪ e : Finset ℕ) => if p.val ∈ d ∩ e then 1 else localH p.val)
    (s := univ) (fun _ _ => norm_nonneg _) (fun p _ => by
      obtain ⟨hpr,h3,hunit⟩ := union_prime_unit hd he p.property
      let : Fact p.val.Prime := ⟨hpr⟩
      split_ifs
      · exact squareCoeff_norm p.val h3 N hunit (χ p)
      · exact firstCoeff_norm p.val h3 N hunit (χ p))
  refine hh.trans_eq ?_
  rw [prod_coe_sort (d ∪ e) (fun p : ℕ => if p ∈ d ∩ e then 1 else localH p), prod_filter]
  apply prod_congr rfl
  intro p hp
  by_cases hh : p ∈ d ∩ e <;> simp [hh]
theorem tensor_expansion {K N U n : ℕ} {d e : Finset ℕ}
    (hd : d ∈ labels K N U) (he : e ∈ labels K N U) (hn : n ≤ N) :
    ((column N d n * column N e n : ℝ) : ℂ) =
      ∑ χ : Family d e, tensorCoeff d e N χ * tensorEval d e χ n := by
  unfold column
  rw [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod, ← prod_union_inter]
  unfold tensorCoeff tensorEval
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (p : (d ∪ e : Finset ℕ)) (χ : DirichletCharacter ℂ p.val) =>
    (if p.val ∈ d ∩ e then squareCoeff p.val N χ else firstCoeff p.val N χ) * χ n)]
  have hprod : (∏ p ∈ d ∪ e, (localColumn N p n : ℂ)) *
      (∏ p ∈ d ∩ e, (localColumn N p n : ℂ)) =
      ∏ p : (d ∪ e : Finset ℕ), if p.val ∈ d ∩ e then
        (localColumn N p.val n : ℂ)^2 else (localColumn N p.val n : ℂ) := by
    rw [prod_coe_sort (d ∪ e) (fun p : ℕ => if p ∈ d ∩ e then
      (localColumn N p n : ℂ)^2 else (localColumn N p n : ℂ))]
    have hf : d ∩ e = (d ∪ e).filter (fun p => p ∈ d ∩ e) := by
      ext p
      simp only [mem_inter, mem_filter, mem_union]
      tauto
    conv_lhs => rw [hf, prod_filter, ← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    split_ifs <;> ring
  rw [hprod]
  apply prod_congr rfl
  intro p hp
  obtain ⟨hpr,h3,hunit⟩ := union_prime_unit hd he p.property
  let : Fact p.val.Prime := ⟨hpr⟩
  rw [← unitColumn_cast hpr hn]
  by_cases hh : p.val ∈ d ∩ e
  · rw [ite_eq_left hh, unitColumn_square_expansion p.val h3 N n hunit]
    simp [hh]
  · rw [ite_eq_right hh, unitColumn_expansion p.val h3 N n hunit]
    simp [hh]
end
end Second.Frames
end
end

/- LoghatPriceDef -/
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
set_option maxHeartbeats 1200000 in
structure Term where
  p : ℕ
  i : ℕ
  l : ℕ
  a : ℕ
  b : ℕ
  deriving DecidableEq
set_option maxHeartbeats 1200000 in
def coeff : ℕ → ℕ
  | 0 => 8
  | 1 => 6
  | _ => 5
set_option maxHeartbeats 1200000 in
def modulus (b : Bool) (p : ℕ) := if b then p^2 else p
set_option maxHeartbeats 1200000 in
def phi (b : Bool) (p : ℕ) := if b then p*(p-1) else p-1
set_option maxHeartbeats 1200000 in
def Term.valid (r : Term) (b : Bool) : Bool :=
  decide (11 ≤ r.p ∧ r.p < 910 ∧ r.p.Prime ∧
    coeff r.i * 10000000000 ≤ r.a * 5 * phi b r.p ∧
    (modulus b r.p)^2 * (maskList r.i).prod * Finite.prec ≤ Finite.lower r.l 100000 ∧
    coeff r.i * 2^(maskList r.i).length * (4583*r.l) ≤
      r.b + coeff r.i * 2^(maskList r.i).length * 740000000)
set_option maxHeartbeats 1200000 in
def amount (N A D : ℕ) := B .first N Z₀ *
  ((A:ℝ)/10000000000 + rho N*((D:ℝ)/10000000000))
set_option maxHeartbeats 1200000 in
def covers (xs : List Term) (q : ℕ) :=
  decide (q < 11) || !decide q.Prime || (xs.map Term.p).contains q
set_option maxHeartbeats 1200000 in
def check (xs : List Term) (b : Bool) (R A D : ℕ) :=
  xs.all (fun t => t.valid b) && (List.range R).all (covers xs) &&
   decide ((xs.map Term.a).sum = A ∧ (xs.map Term.b).sum = D)
end Prices
end ChenLoghat
end
end
