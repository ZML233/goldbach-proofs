import Conjectures.Goldbach.ZwsAllSpectral.PartA01
import Conjectures.Goldbach.ZwsAllSpectral.Common02
import Conjectures.Goldbach.ZwsAllSpectral.Reflect05
import Conjectures.Goldbach.ZwsAllSpectral.Blend01

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- LoghatPriceCost -/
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
theorem coeff_spec (i : ℕ) : v (maskList i) / (5/16) = (coeff i:ℝ)/5 := by
  cases i with
  | zero => norm_num [coeff,maskList,v,g]
  | succ i => cases i <;> norm_num [coeff,maskList,v,g]
set_option maxHeartbeats 1200000 in
lemma totient_modulus (hp : p.Prime) (b : Bool) :
    (modulus b p).totient = phi b p := by
  cases b
  · exact Nat.totient_prime hp
  · simpa [modulus,phi] using Nat.totient_prime_pow_succ hp 1
set_option maxHeartbeats 1200000 in
lemma log_est {l : ℕ} (hm : 0 < m)
    (h : m^2*(maskList i).prod*Finite.prec ≤ Finite.lower l 100000) :
    log m + log (maskList i).prod/2 ≤ (l:ℝ)/200000 := by
  have hp := list_primes_pos (fun p h => ((mask_ok i).2 p h).1)
  have ht := Finite.log_bound (a:=l) (b:=100000) (x:=m^2*(maskList i).prod)
    (by positivity) (by decide) h
  rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow] at ht
  norm_num only [Nat.cast_ofNat] at ht
  linarith only [ht]
set_option maxHeartbeats 1200000 in
theorem valid_est (h : r.valid b = true) :
    intercept (modulus b r.p) r.i ≤ (r.a:ℝ)/10000000000 ∧
    slope (modulus b r.p) r.i ≤ (r.b:ℝ)/10000000000 := by
  rw [Term.valid,decide_eq_true_eq] at h
  obtain ⟨_,_,hp,ha,hl,hb⟩ := h
  have hm : 0 < modulus b r.p := by
    have := hp.pos
    unfold modulus; split <;> positivity
  have hphi : 0 < ((modulus b r.p).totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  constructor
  · rw [intercept,coeff_spec]
    have he : (coeff r.i:ℝ)*10000000000 ≤ r.a*5*((modulus b r.p).totient:ℝ) := by
      rw [totient_modulus hp]; exact_mod_cast ha
    field_simp
    linarith only [he]
  · have he : (coeff r.i:ℝ)*2^(maskList r.i).length*(4583*r.l) ≤
        r.b + (coeff r.i:ℝ)*2^(maskList r.i).length*740000000 := by exact_mod_cast hb
    rw [slope,coeff_spec]
    have ht := mul_le_mul_of_nonneg_left (log_est hm hl)
      (by positivity : 0 ≤ (coeff r.i:ℝ)*2^(maskList r.i).length)
    linarith only [he,ht]
set_option maxHeartbeats 1200000 in
lemma term_estimate (h : r.valid b = true) (hn : 4 ≤ N) (hL : 21 ≤ log N) :
    hS N Z₀ (modulus b r.p) ≤ amount N r.a r.b := by
  obtain ⟨h₁,h₂⟩ := valid_est h
  rw [Term.valid,decide_eq_true_eq] at h
  obtain ⟨hq,hu,hp,_⟩ := h
  have he : modulus b r.p = r.p ∨ modulus b r.p = r.p^2 := by cases b <;> simp [modulus]
  have ha : log r.p ≤ log N/3 := by
    have ht := Finite.log_bound (a:=7) (b:=1) (x:=910) (by decide) (by decide) (by decide +kernel)
    have hg := log_le_log (Nat.cast_pos.mpr hp.pos : (0:ℝ) < r.p) (Nat.cast_le.mpr hu.le)
    norm_num only [Nat.cast_one,div_one,Nat.cast_ofNat] at ht hg
    linarith only [ht,hg,hL]
  apply (marked_estimate hn hL hp hq ha he r.i).trans
  exact mul_le_mul_of_nonneg_left
    (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by unfold rho; positivity))) (B_pos hn _ _).le
end Prices
end ChenLoghat
end
end

/- LoghatPriceSum -/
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
theorem list_le {s : Finset ℕ} (hn : 4 ≤ N) (hL : 21 ≤ log N)
    (hv : ∀ t ∈ xs, Term.valid t b = true) (hc : ∀ q ∈ s, q ∈ xs.map Term.p) :
    ∑ q ∈ s, hS N Z₀ (modulus b q) ≤ amount N (xs.map Term.a).sum (xs.map Term.b).sum := by
  induction xs generalizing s with
  | nil =>
    have h : s = ∅ := eq_empty_of_forall_notMem (fun q h => by simpa using hc q h)
    simp [h,amount]
  | cons a xs ih =>
    let f (q : ℕ) := hS N Z₀ (modulus b q)
    have hf : ∑ q ∈ s, f q ≤ f a.p + ∑ q ∈ s.erase a.p, f q := by
      by_cases h : a.p ∈ s
      · exact (add_sum_erase _ _ h).symm.le
      · rw [erase_eq_of_notMem h]
        exact le_add_of_nonneg_left (hS_nonneg _ _ _)
    have hh : ∀ q ∈ s.erase a.p, q ∈ xs.map Term.p := by
      intro q hq
      have h := hc q (mem_erase.mp hq).2
      rw [List.map_cons,List.mem_cons] at h
      exact h.resolve_left (mem_erase.mp hq).1
    apply hf.trans
    apply le_trans (add_le_add (term_estimate (hv a List.mem_cons_self) hn hL)
      (ih (fun t ht => hv t (List.mem_cons_of_mem _ ht)) hh))
    simp only [List.map_cons,List.sum_cons,amount,Nat.cast_add]
    exact le_of_eq (by ring)
set_option maxHeartbeats 1200000 in
theorem paid {s : Finset ℕ} (hn : 4 ≤ N) (hL : 21 ≤ log N)
    (h : check xs b R A D = true)
    (hc : ∀ q ∈ s, q.Prime ∧ 11 ≤ q ∧ q < R) :
    ∑ q ∈ s, hS N Z₀ (modulus b q) ≤ amount N A D := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hh⟩,rfl,rfl⟩ := h
  apply list_le hn hL (List.all_eq_true.mp hv)
  intro q hq
  obtain ⟨hp,hl,hu⟩ := hc q hq
  have e := List.all_eq_true.mp hh q (List.mem_range.mpr hu)
  simpa [covers,hp,not_lt.mpr hl] using e
end Prices
end ChenLoghat
end
end

/- LoghatWideEntry -/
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
namespace Wide
open Prices (Term modulus phi totient_modulus)
set_option maxHeartbeats 1200000 in
structure Wheel where
  primes : List ℕ
  den : ℕ
  mul : ℕ → ℕ
  first : ℕ
  last : ℕ
namespace Wheel
variable {w : Wheel}
set_option maxHeartbeats 1200000 in
def picked (w : Wheel) (i : ℕ) := w.primes.drop i
set_option maxHeartbeats 1200000 in
def scale (w : Wheel) := w.den * 2000000000
set_option maxHeartbeats 1200000 in
structure Good (w : Wheel) (z : ℝ) : Prop where
  frame : Frame z w.primes
  den : 0 < w.den
  start : 11 ≤ w.first
  cut : (w.first-1:ℕ) ≤ z ∧ z < w.first
  cap : w.last ≤ 36000
  ratios : ∀ i, ratio w.primes (w.picked i) = (w.mul i:ℝ)/w.den
set_option maxHeartbeats 1200000 in
def valid (w : Wheel) (b : Bool) (r : Term) :=
  decide (w.first ≤ r.p ∧ r.p < w.last ∧
    w.mul r.i * 2000000000 ≤ r.a * phi b r.p ∧
    (modulus b r.p)^2 * (w.picked r.i).prod * Finite.prec ≤ Finite.lower r.l 100000 ∧
    w.mul r.i * 2^(w.picked r.i).length * (4583*r.l) ≤
      r.b + w.mul r.i * 2^(w.picked r.i).length * 740000000)
set_option maxHeartbeats 1200000 in
def bill (w : Wheel) (N : ℕ) (z : ℝ) (A D : ℕ) := B .first N z *
  ((A:ℝ)/w.scale + rho N*((D:ℝ)/w.scale))
set_option maxHeartbeats 1200000 in
lemma Good.entry {b : Bool} {r : Term} (F : w.Good z) (h : w.valid b r = true)
    (hp : Nat.Prime r.p) (hL : 21 ≤ log N) (hz : z ≤ exp (log N/8)) :
    hS N z (modulus b r.p) ≤ w.bill N z r.a r.b := by
  rw [valid,decide_eq_true_eq] at h
  obtain ⟨hq,hu,ha,hl,hb⟩ := h
  have hq' := F.start.trans hq
  let m := modulus b r.p
  have he : m = r.p ∨ m = r.p^2 := by cases b <;> simp [m,modulus]
  have hm : 0 < m := by rcases he with e|e <;> rw [e] <;> positivity
  have hphi : 0 < (m.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  have hrate : log r.p ≤ log N/2 := by
    have ht := Finite.log_bound (a:=21) (b:=2) (x:=36000) (by decide) (by decide) (by decide +kernel)
    have hg := log_le_log (Nat.cast_pos.mpr hp.pos : (0:ℝ) < r.p)
      (Nat.cast_le.mpr (hu.le.trans F.cap))
    norm_num only [Nat.cast_ofNat] at ht hg
    linarith only [ht,hg,hL]
  have hzq : z < r.p := F.cut.2.trans_le (Nat.cast_le.mpr hq)
  have hd := F.den
  have H := F.frame
  have hseg : w.primes = w.primes.take r.i ++ w.picked r.i :=
    (List.take_append_drop _ _).symm
  have Hpos := list_primes_pos (J:=w.picked r.i) (fun t ht =>
    ((H.exact_mask t).mp (List.drop_subset _ _ ht)).1)
  apply (marked H hseg hL hz hp hq' hzq hrate he).trans
  apply mul_le_mul_of_nonneg_left _ (B_pos (le_trans (by decide) (start_size hL)) _ _).le
  apply add_le_add
  · have hh : (w.mul r.i:ℝ) * 2000000000 ≤ r.a * (m.totient:ℝ) := by
      rw [show m.totient = phi b r.p from totient_modulus hp b]; exact_mod_cast ha
    rw [Wide.start,F.ratios,scale,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    linarith only [hh]
  · apply mul_le_mul_of_nonneg_left _ (by unfold rho; positivity)
    have H₁ := Finite.log_bound (a:=r.l) (b:=100000) (x:=m^2*(w.picked r.i).prod)
      (by positivity) (by decide) hl
    rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow] at H₁
    norm_num only [Nat.cast_ofNat] at H₁
    have H₂ : (w.mul r.i:ℝ) * 2^(w.picked r.i).length * (4583*r.l) ≤
        r.b + (w.mul r.i:ℝ) * 2^(w.picked r.i).length * 740000000 := by exact_mod_cast hb
    rw [rate,F.ratios,scale,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    linarith only [H₂,mul_le_mul_of_nonneg_left H₁
      (by positivity : (0:ℝ) ≤ (w.mul r.i:ℝ)*2^(w.picked r.i).length)]
end Wheel
end Wide
end ChenLoghat
end
end

/- LoghatWideBlock -/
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
namespace Wide
open Prices (Term modulus phi totient_modulus)
namespace Wheel
variable {w : Wheel} {b : Bool} {xs : List Term} {L M H A A' D D' : ℕ}
set_option maxHeartbeats 1200000 in
theorem collect {s : Finset ℕ} (F : w.Good z) (hL : 21 ≤ log N) (hz : z ≤ exp (log N/8))
    (hv : ∀ t ∈ xs, w.valid b t = true) (hp : ∀ q ∈ s, q.Prime)
    (hc : ∀ q ∈ s, q ∈ xs.map Term.p) :
    ∑ q ∈ s, hS N z (modulus b q) ≤ w.bill N z (xs.map Term.a).sum (xs.map Term.b).sum := by
  induction xs generalizing s with
  | nil =>
    have h : s = ∅ := eq_empty_of_forall_notMem (fun q h => by simpa using hc q h)
    simp [h,bill]
  | cons a xs ih =>
    have hh : ∀ q ∈ s.erase a.p, q ∈ xs.map Term.p := by
      intro q hq
      have h := hc q (mem_erase.mp hq).2
      rw [List.map_cons,List.mem_cons] at h
      exact h.resolve_left (mem_erase.mp hq).1
    have H₀ := ih (fun t ht => hv t (List.mem_cons_of_mem _ ht))
      (fun q hq => hp q (mem_erase.mp hq).2) hh
    apply le_trans (b:=w.bill N z a.a a.b +
      w.bill N z (xs.map Term.a).sum (xs.map Term.b).sum)
    · by_cases h : a.p ∈ s
      · rw [←add_sum_erase _ _ h]
        exact add_le_add (F.entry (hv a List.mem_cons_self) (hp _ h) hL hz) H₀
      rw [erase_eq_of_notMem h] at H₀
      apply H₀.trans
      apply le_add_of_nonneg_left
      apply mul_nonneg (B_pos (le_trans (by decide) (start_size hL)) _ _).le
      unfold rho; positivity
    simp only [List.map_cons,List.sum_cons,bill,Nat.cast_add]
    exact le_of_eq (by ring)
set_option maxHeartbeats 1200000 in
def reject (q : ℕ) :=
  let g := Nat.gcd q (Nat.factorial 191)
  decide (191 < q ∧ 1 < g) || (decide (q ≤ 191) && !decide q.Prime)
set_option maxHeartbeats 1200000 in
lemma allowed (h : q.Prime) : reject q = false := by
  have hh := (Nat.dvd_prime h).mp (Nat.gcd_dvd_left q (Nat.factorial 191))
  unfold reject
  rcases hh with e|e
  · simp [e,h]
  · have hg := Nat.gcd_dvd_right q (Nat.factorial 191)
    rw [e] at hg
    simp [not_lt.mpr (h.dvd_factorial.mp hg),h]
set_option maxHeartbeats 1200000 in
def check (w : Wheel) (b : Bool) (l h A D : ℕ) (xs : List Term) :=
  xs.all (w.valid b) &&
    (List.range' l (h-l)).all (fun q => reject q || (xs.map Term.p).contains q) &&
    decide ((xs.map Term.a).sum = A ∧ (xs.map Term.b).sum = D)
set_option maxHeartbeats 1200000 in
def Span (w : Wheel) (b : Bool) (l h A D : ℕ) : Prop :=
  ∀ {N : ℕ} {z : ℝ}, w.Good z → 21 ≤ log N → z ≤ exp (log N/8) →
    ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ l ≤ q ∧ q < h) →
      ∑ q ∈ s, hS N z (modulus b q) ≤ w.bill N z A D
set_option maxHeartbeats 1200000 in
theorem paid (h : w.check b L H A D xs = true) : w.Span b L H A D := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hh⟩,rfl,rfl⟩ := h
  intro N z F hL hz s hc
  apply collect F hL hz (List.all_eq_true.mp hv) (fun q h => (hc q h).1)
  intro q hq
  obtain ⟨hp,hl,hu⟩ := hc q hq
  have hmem : q ∈ List.range' L (H-L) := by simp; omega
  have e := List.all_eq_true.mp hh q hmem
  simpa [allowed hp] using e
set_option maxHeartbeats 1200000 in
theorem Span.join (f : w.Span b L M A D) (g : w.Span b M H A' D') :
    w.Span b L H (A+A') (D+D') := by
  intro N z F hL hz s hc
  rw [← sum_filter_add_sum_filter_not s (fun q => q < M)]
  refine le_trans (add_le_add (f F hL hz _ ?_) (g F hL hz _ ?_)) ?_
  · intro q hq
    obtain ⟨hq,hm⟩ := mem_filter.mp hq
    exact ⟨(hc q hq).1,(hc q hq).2.1,hm⟩
  · intro q hq
    obtain ⟨hq,hm⟩ := mem_filter.mp hq
    exact ⟨(hc q hq).1,not_lt.mp hm,(hc q hq).2.2⟩
  · simp only [bill,Nat.cast_add]
    exact le_of_eq (by ring)
end Wheel
end Wide
end ChenLoghat
end
end

/- LoghatWheel47 -/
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
namespace Wide
open Prices (Term modulus phi totient_modulus)
set_option maxHeartbeats 1200000 in
def z47 := exp (47/16)
set_option maxHeartbeats 1200000 in
def wheel47 : Wheel := ⟨[17,13,11,7,5,3],495,(fun | 0 => 495 | 1 => 528 | 2 => 576 | 3 => 640 | 4 => 768 | 5 => 1024 | _ => 2048),
  19,36000⟩
set_option maxHeartbeats 1200000 in
theorem z47_range : 18 ≤ z47 ∧ z47 < 19 := by
  have a := Finite.log_bound (a:=47) (b:=16) (x:=18) (by decide) (by decide) (by decide +kernel)
  have b := Mark.log_lower (x:=(19:ℝ)) (by norm_num) 136
  constructor
  · norm_num at a
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ)<18)).mp (by linarith only [a])
  · rw [z47,←lt_log_iff_exp_lt (by norm_num)]
    norm_num at b
    linarith only [b]
set_option maxHeartbeats 1200000 in
lemma good47 : wheel47.Good z47 := by
  obtain ⟨a,b⟩ := z47_range
  refine ⟨⟨by linarith,by decide,?_⟩,by decide,by decide,by norm_num [wheel47];exact ⟨a,b⟩,
    by decide,?_⟩
  · intro p
    change p ∈ [17,13,11,7,5,3] ↔ _
    constructor
    · intro h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num <;> linarith
    · rintro ⟨hp,hl,hu⟩
      have hu' : p < 19 := by exact_mod_cast hu.trans_lt b
      interval_cases p <;> norm_num at *
  · intro j
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 => norm_num [wheel47,ratio,Wheel.picked,v,g]
    | k+6 =>
      have e : ([17,13,11,7,5,3]:List ℕ).drop (k+6) = [] :=
        List.drop_eq_nil_of_le (by simp)
      norm_num [wheel47,ratio,Wheel.picked,e,v,g]
set_option maxHeartbeats 1200000 in
theorem density47 (N : ℕ) : 495/2048 ≤ V N z47 := by
  rw [show (495:ℝ)/2048 = v wheel47.primes by norm_num [wheel47,v,g]]
  exact good47.frame.minimal N
set_option maxHeartbeats 1200000 in
theorem below47 (hl : 24 ≤ log N) : z47 ≤ exp (log N/8) :=
  exp_le_exp.mpr (by linarith only [hl])
set_option maxHeartbeats 1200000 in
theorem gross47 (he : Even N) (hl : 24 ≤ log N) :
    B .first N z47 * (1 - rho N * 192) ≤ hS N z47 1 := by
  apply main_term good47.frame he (by linarith only [hl]) (below47 hl) (by norm_num)
  have ht := Finite.log_bound (a:=1246) (b:=100) (x:=255255) (by decide) (by decide) (by decide +kernel)
  norm_num at ht
  norm_num [wheel47,v,g]
  linarith only [ht]
end Wide
end ChenLoghat
end
end

/- LoghatWheel40 -/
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
namespace Wide
open Prices (Term modulus phi totient_modulus)
set_option maxHeartbeats 1200000 in
def z40 := exp (40/16)
set_option maxHeartbeats 1200000 in
def wheel40 : Wheel := ⟨[11,7,5,3],9,(fun | 0 => 9 | 1 => 10 | 2 => 12 | 3 => 16 | _ => 32),
  13,36000⟩
set_option maxHeartbeats 1200000 in
theorem z40_range : 12 ≤ z40 ∧ z40 < 13 := by
  have a := Finite.log_bound (a:=40) (b:=16) (x:=12) (by decide) (by decide) (by decide +kernel)
  have b := Mark.log_lower (x:=(13:ℝ)) (by norm_num) 118
  constructor
  · norm_num at a
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ)<12)).mp (by linarith only [a])
  · rw [z40,←lt_log_iff_exp_lt (by norm_num)]
    norm_num at b
    linarith only [b]
set_option maxHeartbeats 1200000 in
lemma good40 : wheel40.Good z40 := by
  obtain ⟨a,b⟩ := z40_range
  refine ⟨⟨by linarith,by decide,?_⟩,by decide,by decide,by norm_num [wheel40];exact ⟨a,b⟩,
    by decide,?_⟩
  · intro p
    change p ∈ [11,7,5,3] ↔ _
    constructor
    · intro h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl <;> norm_num <;> linarith
    · rintro ⟨hp,hl,hu⟩
      have hu' : p < 13 := by exact_mod_cast hu.trans_lt b
      interval_cases p <;> norm_num at *
  · intro j
    match j with
    | 0 | 1 | 2 | 3 => norm_num [wheel40,ratio,Wheel.picked,v,g]
    | k+4 =>
      have e : ([11,7,5,3]:List ℕ).drop (k+4) = [] :=
        List.drop_eq_nil_of_le (by simp)
      norm_num [wheel40,ratio,Wheel.picked,e,v,g]
set_option maxHeartbeats 1200000 in
theorem density40 (N : ℕ) : 9/32 ≤ V N z40 := by
  rw [show (9:ℝ)/32 = v wheel40.primes by norm_num [wheel40,v,g]]
  exact good40.frame.minimal N
set_option maxHeartbeats 1200000 in
theorem below40 (hl : 21 ≤ log N) : z40 ≤ exp (log N/8) :=
  exp_le_exp.mpr (by linarith only [hl])
set_option maxHeartbeats 1200000 in
theorem gross40 (he : Even N) (hl : 21 ≤ log N) :
    B .first N z40 * (1 - rho N * 31) ≤ hS N z40 1 := by
  apply main_term good40.frame he hl (below40 hl) (by norm_num)
  have ht := Finite.log_bound (a:=71) (b:=10) (x:=1155) (by decide) (by decide) (by decide +kernel)
  norm_num at ht
  norm_num [wheel40,v,g]
  linarith only [ht]
end Wide
end ChenLoghat
end
end

/- LoghatWheel45 -/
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
namespace Wide
open Prices (Term modulus phi totient_modulus)
set_option maxHeartbeats 1200000 in
def z45 := exp (45/16)
set_option maxHeartbeats 1200000 in
def wheel45 : Wheel := ⟨[13,11,7,5,3],33,(fun | 0 => 33 | 1 => 36 | 2 => 40 | 3 => 48 | 4 => 64 | _ => 128),
  17,36000⟩
set_option maxHeartbeats 1200000 in
theorem z45_range : 16 ≤ z45 ∧ z45 < 17 := by
  have a := Finite.log_bound (a:=45) (b:=16) (x:=16) (by decide) (by decide) (by decide +kernel)
  have b := Mark.log_lower (x:=(17:ℝ)) (by norm_num) 131
  constructor
  · norm_num at a
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ)<16)).mp (by linarith only [a])
  · rw [z45,←lt_log_iff_exp_lt (by norm_num)]
    norm_num at b
    linarith only [b]
set_option maxHeartbeats 1200000 in
lemma good45 : wheel45.Good z45 := by
  obtain ⟨a,b⟩ := z45_range
  refine ⟨⟨by linarith,by decide,?_⟩,by decide,by decide,by norm_num [wheel45];exact ⟨a,b⟩,
    by decide,?_⟩
  · intro p
    change p ∈ [13,11,7,5,3] ↔ _
    constructor
    · intro h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;> norm_num <;> linarith
    · rintro ⟨hp,hl,hu⟩
      have hu' : p < 17 := by exact_mod_cast hu.trans_lt b
      interval_cases p <;> norm_num at *
  · intro j
    match j with
    | 0 | 1 | 2 | 3 | 4 => norm_num [wheel45,ratio,Wheel.picked,v,g]
    | k+5 =>
      have e : ([13,11,7,5,3]:List ℕ).drop (k+5) = [] :=
        List.drop_eq_nil_of_le (by simp)
      norm_num [wheel45,ratio,Wheel.picked,e,v,g]
set_option maxHeartbeats 1200000 in
theorem density45 (N : ℕ) : 33/128 ≤ V N z45 := by
  rw [show (33:ℝ)/128 = v wheel45.primes by norm_num [wheel45,v,g]]
  exact good45.frame.minimal N
set_option maxHeartbeats 1200000 in
theorem below45 (hl : 23 ≤ log N) : z45 ≤ exp (log N/8) :=
  exp_le_exp.mpr (by linarith only [hl])
set_option maxHeartbeats 1200000 in
theorem gross45 (he : Even N) (hl : 23 ≤ log N) :
    B .first N z45 * (1 - rho N * 77) ≤ hS N z45 1 := by
  apply main_term good45.frame he (by linarith only [hl]) (below45 hl) (by norm_num)
  have ht := Finite.log_bound (a:=962) (b:=100) (x:=15015) (by decide) (by decide) (by decide +kernel)
  norm_num at ht
  norm_num [wheel45,v,g]
  linarith only [ht]
end Wide
end ChenLoghat
end
end

/- LoghatAllowance -/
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
namespace Wide
open Prices (Term modulus phi totient_modulus)
namespace Allowance
set_option maxHeartbeats 1200000 in
structure Line where
  base : ℕ
  slope : ℕ
  cost : ℕ
set_option maxHeartbeats 1200000 in
def Line.pays (t : Line) (z : ℝ) : Prop :=
  ∀ {N q m : ℕ}, 21 ≤ log N → z ≤ exp (log N/8) → q.Prime → 11 ≤ q →
    z < q → log q ≤ log N/2 → (m=q ∨ m=q^2) →
    hS N z m ≤ B .first N z * ((t.base:ℝ)/10000000000/m.totient +
      rho N * (((t.slope:ℝ) * log m + t.cost)/10000000000))
set_option maxHeartbeats 1200000 in
structure Plan where
  first : ℕ
  menu : ℕ → Line
set_option maxHeartbeats 1200000 in
structure Good (w : Plan) (z : ℝ) : Prop where
  start : 11 ≤ w.first
  cut : z < w.first
  pays : ∀ i : ℕ, (w.menu i).pays z
set_option maxHeartbeats 1200000 in
def valid (w : Plan) (b : Bool) (r : Term) :=
  decide (w.first ≤ r.p ∧ r.p < 36000 ∧
    (w.menu r.i).base ≤ r.a * phi b r.p ∧
    modulus b r.p * Finite.prec ≤ Finite.lower r.l 100000 ∧
    (w.menu r.i).slope * r.l + (w.menu r.i).cost * 100000 ≤ r.b * 100000)
set_option maxHeartbeats 1200000 in
def bill (N : ℕ) (z : ℝ) (A D : ℕ) := B .first N z *
  ((A:ℝ)/10000000000 + rho N*((D:ℝ)/10000000000))
variable {w : Plan}
set_option maxHeartbeats 1200000 in
lemma Good.entry {b : Bool} {r : Term} (F : Good w z) (h : valid w b r = true)
    (hp : Nat.Prime r.p) (hL : 21 ≤ log N) (hz : z ≤ exp (log N/8)) :
    hS N z (modulus b r.p) ≤ bill N z r.a r.b := by
  rw [valid,decide_eq_true_eq] at h
  obtain ⟨hq,hu,ha,hl,hb⟩ := h
  have hq' := F.start.trans hq
  let m := modulus b r.p
  have he : m = r.p ∨ m = r.p^2 := by cases b <;> simp [m,modulus]
  have hm : 0 < m := by rcases he with e|e <;> rw [e] <;> positivity
  have hphi : 0 < (m.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  have hrate : log r.p ≤ log N/2 := by
    have ht := Finite.log_bound (a:=21) (b:=2) (x:=36000) (by decide) (by decide) (by decide +kernel)
    have hg := log_le_log (Nat.cast_pos.mpr hp.pos : (0:ℝ) < r.p) (Nat.cast_le.mpr hu.le)
    norm_num only [Nat.cast_ofNat] at ht hg
    linarith only [ht,hg,hL]
  have hzq : z < r.p := F.cut.trans_le (Nat.cast_le.mpr hq)
  apply (F.pays r.i hL hz hp hq' hzq hrate he).trans
  apply mul_le_mul_of_nonneg_left _ (B_pos (le_trans (by decide) (start_size hL)) _ _).le
  apply add_le_add
  · have hh : ((w.menu r.i).base:ℝ) ≤ r.a * (m.totient:ℝ) := by
      rw [show m.totient = phi b r.p from totient_modulus hp b]; exact_mod_cast ha
    rw [div_le_iff₀ hphi]
    linarith only [hh]
  · apply mul_le_mul_of_nonneg_left _ (by unfold rho; positivity)
    have H₁ := Finite.log_bound (a:=r.l) (b:=100000) (x:=m) hm (by decide) hl
    norm_num only [Nat.cast_ofNat] at H₁
    have H₂ : ((w.menu r.i).slope:ℝ) * r.l + (w.menu r.i).cost * 100000 ≤ r.b * 100000 := by
      exact_mod_cast hb
    linarith only [H₂,mul_le_mul_of_nonneg_left H₁ (Nat.cast_nonneg (α:=ℝ) (w.menu r.i).slope)]
end Allowance
end Wide
end ChenLoghat
end
end

/- LoghatAllowanceBlock -/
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
namespace Wide
open Prices (Term modulus phi totient_modulus)
namespace Allowance
open Wheel (reject allowed)
variable {w : Plan} {b : Bool} {xs : List Term} {L M H A A' D D' : ℕ}
set_option maxHeartbeats 1200000 in
theorem collect {s : Finset ℕ} (F : Good w z) (hL : 21 ≤ log N) (hz : z ≤ exp (log N/8))
    (hv : ∀ t ∈ xs, valid w b t = true) (hp : ∀ q ∈ s, q.Prime)
    (hc : ∀ q ∈ s, q ∈ xs.map Term.p) :
    ∑ q ∈ s, hS N z (modulus b q) ≤ bill N z (xs.map Term.a).sum (xs.map Term.b).sum := by
  induction xs generalizing s with
  | nil =>
    have h : s = ∅ := eq_empty_of_forall_notMem (fun q h => by simpa using hc q h)
    simp [h,bill]
  | cons a xs ih =>
    have hh : ∀ q ∈ s.erase a.p, q ∈ xs.map Term.p := by
      intro q hq
      have h := hc q (mem_erase.mp hq).2
      rw [List.map_cons,List.mem_cons] at h
      exact h.resolve_left (mem_erase.mp hq).1
    have H₀ := ih (fun t ht => hv t (List.mem_cons_of_mem _ ht))
      (fun q hq => hp q (mem_erase.mp hq).2) hh
    apply le_trans (b:=bill N z a.a a.b +
      bill N z (xs.map Term.a).sum (xs.map Term.b).sum)
    · by_cases h : a.p ∈ s
      · rw [←add_sum_erase _ _ h]
        exact add_le_add (F.entry (hv a List.mem_cons_self) (hp _ h) hL hz) H₀
      rw [erase_eq_of_notMem h] at H₀
      apply H₀.trans
      apply le_add_of_nonneg_left
      apply mul_nonneg (B_pos (le_trans (by decide) (start_size hL)) _ _).le
      unfold rho; positivity
    simp only [List.map_cons,List.sum_cons,bill,Nat.cast_add]
    exact le_of_eq (by ring)
set_option maxHeartbeats 1200000 in
def check (w : Plan) (b : Bool) (l h A D : ℕ) (xs : List Term) :=
  xs.all (valid w b) &&
    (List.range' l (h-l)).all (fun q => reject q || (xs.map Term.p).contains q) &&
    decide ((xs.map Term.a).sum = A ∧ (xs.map Term.b).sum = D)
set_option maxHeartbeats 1200000 in
def Span (w : Plan) (b : Bool) (l h A D : ℕ) : Prop :=
  ∀ {N : ℕ} {z : ℝ}, Good w z → 21 ≤ log N → z ≤ exp (log N/8) →
    ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ l ≤ q ∧ q < h) →
      ∑ q ∈ s, hS N z (modulus b q) ≤ bill N z A D
set_option maxHeartbeats 1200000 in
theorem paid (h : check w b L H A D xs = true) : Span w b L H A D := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hh⟩,rfl,rfl⟩ := h
  intro N z F hL hz s hc
  apply collect F hL hz (List.all_eq_true.mp hv) (fun q h => (hc q h).1)
  intro q hq
  obtain ⟨hp,hl,hu⟩ := hc q hq
  have hmem : q ∈ List.range' L (H-L) := by simp; omega
  have e := List.all_eq_true.mp hh q hmem
  simpa [allowed hp] using e
set_option maxHeartbeats 1200000 in
theorem Span.join (f : Span w b L M A D) (g : Span w b M H A' D') :
    Span w b L H (A+A') (D+D') := by
  intro N z F hL hz s hc
  rw [← sum_filter_add_sum_filter_not s (fun q => q < M)]
  refine le_trans (add_le_add (f F hL hz _ ?_) (g F hL hz _ ?_)) ?_
  · intro q hq
    obtain ⟨hq,hm⟩ := mem_filter.mp hq
    exact ⟨(hc q hq).1,(hc q hq).2.1,hm⟩
  · intro q hq
    obtain ⟨hq,hm⟩ := mem_filter.mp hq
    exact ⟨(hc q hq).1,not_lt.mp hm,(hc q hq).2.2⟩
  · simp only [bill,Nat.cast_add]
    exact le_of_eq (by ring)
end Allowance
end Wide
end ChenLoghat
end
end

/- LoghatFar -/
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
namespace Wide
open Prices (Term modulus phi totient_modulus)
namespace Allowance
set_option maxHeartbeats 1200000 in
def farValid (w : Plan) (b : Bool) (r : Term) :=
  decide (w.first ≤ r.p ∧ r.p < 3000000 ∧
    (w.menu r.i).base ≤ r.a * phi b r.p ∧
    modulus b r.p * Finite.prec ≤ Finite.lower r.l 100000 ∧
    (w.menu r.i).slope * r.l + (w.menu r.i).cost * 100000 ≤ r.b * 100000)
variable {w : Plan}
set_option maxHeartbeats 1200000 in
lemma Good.farEntry {b : Bool} {r : Term} (F : Good w z) (h : farValid w b r = true)
    (hp : Nat.Prime r.p) (hL : 30 ≤ log N) (hz : z ≤ exp (log N/8)) :
    hS N z (modulus b r.p) ≤ bill N z r.a r.b := by
  have h30 := hL
  replace hL : 21 ≤ log N := by linarith
  rw [farValid,decide_eq_true_eq] at h
  obtain ⟨hq,hu,ha,hl,hb⟩ := h
  have hq' := F.start.trans hq
  let m := modulus b r.p
  have he : m = r.p ∨ m = r.p^2 := by cases b <;> simp [m,modulus]
  have hm : 0 < m := by rcases he with e|e <;> rw [e] <;> positivity
  have hphi : 0 < (m.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  have hrate : log r.p ≤ log N/2 := by
    have ht := Finite.log_bound (a:=30) (b:=2) (x:=3000000) (by decide) (by decide) (by decide +kernel)
    have hg := log_le_log (Nat.cast_pos.mpr hp.pos : (0:ℝ) < r.p) (Nat.cast_le.mpr hu.le)
    norm_num only [Nat.cast_ofNat] at ht hg
    linarith only [ht,hg,h30]
  have hzq : z < r.p := F.cut.trans_le (Nat.cast_le.mpr hq)
  apply (F.pays r.i hL hz hp hq' hzq hrate he).trans
  apply mul_le_mul_of_nonneg_left _ (B_pos (le_trans (by decide) (start_size (N:=N) (by linarith only [hL]))) _ _).le
  apply add_le_add
  · have hh : ((w.menu r.i).base:ℝ) ≤ r.a * (m.totient:ℝ) := by
      rw [show m.totient = phi b r.p from totient_modulus hp b]; exact_mod_cast ha
    rw [div_le_iff₀ hphi]
    linarith only [hh]
  · apply mul_le_mul_of_nonneg_left _ (by unfold rho; positivity)
    have H₁ := Finite.log_bound (a:=r.l) (b:=100000) (x:=m) hm (by decide) hl
    norm_num only [Nat.cast_ofNat] at H₁
    have H₂ : ((w.menu r.i).slope:ℝ) * r.l + (w.menu r.i).cost * 100000 ≤ r.b * 100000 := by
      exact_mod_cast hb
    linarith only [H₂,mul_le_mul_of_nonneg_left H₁ (Nat.cast_nonneg (α:=ℝ) (w.menu r.i).slope)]
open Wheel (reject allowed)
variable {b : Bool} {xs : List Term} {L M H A A' D D' : ℕ}
set_option maxHeartbeats 1200000 in
theorem farCollect {s : Finset ℕ} (F : Good w z) (hL : 30 ≤ log N) (hz : z ≤ exp (log N/8))
    (hv : ∀ t ∈ xs, farValid w b t = true) (hp : ∀ q ∈ s, q.Prime)
    (hc : ∀ q ∈ s, q ∈ xs.map Term.p) :
    ∑ q ∈ s, hS N z (modulus b q) ≤ bill N z (xs.map Term.a).sum (xs.map Term.b).sum := by
  induction xs generalizing s with
  | nil =>
    have h : s = ∅ := eq_empty_of_forall_notMem (fun q h => by simpa using hc q h)
    simp [h,bill]
  | cons a xs ih =>
    have hh : ∀ q ∈ s.erase a.p, q ∈ xs.map Term.p := by
      intro q hq
      have h := hc q (mem_erase.mp hq).2
      rw [List.map_cons,List.mem_cons] at h
      exact h.resolve_left (mem_erase.mp hq).1
    have H₀ := ih (fun t ht => hv t (List.mem_cons_of_mem _ ht))
      (fun q hq => hp q (mem_erase.mp hq).2) hh
    apply le_trans (b:=bill N z a.a a.b +
      bill N z (xs.map Term.a).sum (xs.map Term.b).sum)
    · by_cases h : a.p ∈ s
      · rw [←add_sum_erase _ _ h]
        exact add_le_add (F.farEntry (hv a List.mem_cons_self) (hp _ h) hL hz) H₀
      rw [erase_eq_of_notMem h] at H₀
      apply H₀.trans
      apply le_add_of_nonneg_left
      apply mul_nonneg (B_pos (le_trans (by decide) (start_size (N:=N) (by linarith only [hL]))) _ _).le
      unfold rho; positivity
    simp only [List.map_cons,List.sum_cons,bill,Nat.cast_add]
    exact le_of_eq (by ring)
set_option maxHeartbeats 1200000 in
def farCheck (w : Plan) (b : Bool) (l h A D : ℕ) (xs : List Term) :=
  xs.all (farValid w b) &&
    (List.range' l (h-l)).all (fun q => reject q || (xs.map Term.p).contains q) &&
    decide ((xs.map Term.a).sum = A ∧ (xs.map Term.b).sum = D)
set_option maxHeartbeats 1200000 in
def FarSpan (w : Plan) (b : Bool) (l h A D : ℕ) : Prop :=
  ∀ {N : ℕ} {z : ℝ}, Good w z → 30 ≤ log N → z ≤ exp (log N/8) →
    ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ l ≤ q ∧ q < h) →
      ∑ q ∈ s, hS N z (modulus b q) ≤ bill N z A D
set_option maxHeartbeats 1200000 in
theorem farPaid (h : farCheck w b L H A D xs = true) : FarSpan w b L H A D := by
  simp only [farCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hh⟩,rfl,rfl⟩ := h
  intro N z F hL hz s hc
  apply farCollect F hL hz (List.all_eq_true.mp hv) (fun q h => (hc q h).1)
  intro q hq
  obtain ⟨hp,hl,hu⟩ := hc q hq
  have hmem : q ∈ List.range' L (H-L) := by simp; omega
  have e := List.all_eq_true.mp hh q hmem
  simpa [allowed hp] using e
set_option maxHeartbeats 1200000 in
theorem FarSpan.join (f : FarSpan w b L M A D) (g : FarSpan w b M H A' D') :
    FarSpan w b L H (A+A') (D+D') := by
  intro N z F hL hz s hc
  rw [← sum_filter_add_sum_filter_not s (fun q => q < M)]
  refine le_trans (add_le_add (f F hL hz _ ?_) (g F hL hz _ ?_)) ?_
  · intro q hq
    obtain ⟨hq,hm⟩ := mem_filter.mp hq
    exact ⟨(hc q hq).1,(hc q hq).2.1,hm⟩
  · intro q hq
    obtain ⟨hq,hm⟩ := mem_filter.mp hq
    exact ⟨(hc q hq).1,not_lt.mp hm,(hc q hq).2.2⟩
  · simp only [bill,Nat.cast_add]
    exact le_of_eq (by ring)
end Allowance
end Wide
end ChenLoghat
end
end

/- LoghatMark -/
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
namespace Wide
open Prices (Term modulus phi totient_modulus)
namespace Allowance
set_option maxHeartbeats 1200000 in
def markDue (N : ℕ) (z : ℝ) (q : ℕ) : ℝ :=
  hS N z q + B .first N z * (if q ∣ N then 1/((q:ℝ)-1) else 0)
set_option maxHeartbeats 1200000 in
lemma inactive_sieve (hp : p.Prime) (hd : p ∣ N) : hS N z p = 0 := by
  refine sum_eq_zero fun n hn => ?_
  refine ite_eq_right fun he => ?_
  have hh := mem_rows.mp hn
  have h₀ : p ∣ n := by
    rw [← Nat.sub_sub_self hh.1.le]
    exact Nat.dvd_sub hd he
  have ha := Nat.dvd_gcd h₀ hd
  rw [hh.2.2.1.gcd_eq_one] at ha
  exact hp.not_dvd_one ha
set_option maxHeartbeats 1200000 in
def markValid (w : Plan) (r : Term) :=
  farValid w false r && decide (10000000000 ≤ r.a * (r.p - 1))
variable {w : Plan}
set_option maxHeartbeats 1200000 in
lemma Good.markEntry {r : Term} (F : Good w z) (h : markValid w r = true)
    (hp : Nat.Prime r.p) (hL : 30 ≤ log N) (hz : z ≤ exp (log N/8)) :
    markDue N z r.p ≤ bill N z r.a r.b := by
  rw [markValid,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold markDue
  by_cases hd : r.p ∣ N
  · rw [ite_eq_left hd,inactive_sieve hp hd,zero_add]
    apply mul_le_mul_of_nonneg_left _ (B_pos (le_trans (by decide)
      (start_size (N:=N) (by linarith only [hL]))) _ _).le
    apply le_add_of_le_of_nonneg _ (by unfold rho; positivity)
    have hh : 10000000000 ≤ (r.a:ℝ) * ↑(r.p - 1) := by exact_mod_cast h.2
    rw [Nat.cast_sub hp.one_le,Nat.cast_one] at hh
    have h₁ : 1 < (r.p:ℝ) := by exact_mod_cast hp.one_lt
    rw [div_le_div_iff₀ (by linarith only [h₁]) (by norm_num)]
    linarith only [hh]
  rw [ite_eq_right hd,mul_zero,add_zero]
  exact F.farEntry h.1 hp hL hz
set_option maxHeartbeats 1200000 in
theorem sum_due {T s : Finset ℕ} (hn : 4 ≤ N)
    (h : T ⊆ s) (hp : ∀ q ∈ s, q.Prime) :
    (∑ q ∈ s, hS N z q) + B .first N z * inactiveMark N T ≤
      ∑ q ∈ s, markDue N z q := by
  simp only [markDue,sum_add_distrib,← mul_sum]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (B_pos hn _ _).le
  apply sum_le_sum_of_subset_of_nonneg h
  intro q hq _
  have hh : 1 < (q:ℝ) := by exact_mod_cast (hp q hq).one_lt
  exact ite_nonneg (div_nonneg zero_le_one (sub_pos.mpr hh).le) le_rfl
set_option maxHeartbeats 1200000 in
def reject (q : ℕ) :=
  let g := Nat.gcd q (Nat.factorial 521)
  decide (521 < q ∧ 1 < g) || (decide (q ≤ 521) && !decide q.Prime)
set_option maxHeartbeats 1200000 in
lemma allowed (h : q.Prime) : reject q = false := by
  have hh := (Nat.dvd_prime h).mp (Nat.gcd_dvd_left q (Nat.factorial 521))
  unfold reject
  rcases hh with e|e
  · simp [e,h]
  · have hg := Nat.gcd_dvd_right q (Nat.factorial 521)
    rw [e] at hg
    simp [not_lt.mpr (h.dvd_factorial.mp hg),h]
variable {xs : List Term} {L M H A A' D D' : ℕ}
set_option maxHeartbeats 1200000 in
theorem markCollect {s : Finset ℕ} (F : Good w z) (hL : 30 ≤ log N) (hz : z ≤ exp (log N/8))
    (hv : ∀ t ∈ xs, markValid w t = true) (hp : ∀ q ∈ s, q.Prime)
    (hc : ∀ q ∈ s, q ∈ xs.map Term.p) :
    ∑ q ∈ s, markDue N z q ≤ bill N z (xs.map Term.a).sum (xs.map Term.b).sum := by
  induction xs generalizing s with
  | nil =>
    have h : s = ∅ := eq_empty_of_forall_notMem (fun q h => by simpa using hc q h)
    simp [h,bill]
  | cons a xs ih =>
    have hh : ∀ q ∈ s.erase a.p, q ∈ xs.map Term.p := by
      intro q hq
      have h := hc q (mem_erase.mp hq).2
      rw [List.map_cons,List.mem_cons] at h
      exact h.resolve_left (mem_erase.mp hq).1
    have H₀ := ih (fun t ht => hv t (List.mem_cons_of_mem _ ht))
      (fun q hq => hp q (mem_erase.mp hq).2) hh
    apply le_trans (b:=bill N z a.a a.b +
      bill N z (xs.map Term.a).sum (xs.map Term.b).sum)
    · by_cases h : a.p ∈ s
      · rw [←add_sum_erase _ _ h]
        exact add_le_add (F.markEntry (hv a List.mem_cons_self) (hp _ h) hL hz) H₀
      rw [erase_eq_of_notMem h] at H₀
      apply H₀.trans
      apply le_add_of_nonneg_left
      apply mul_nonneg (B_pos (le_trans (by decide) (start_size (N:=N) (by linarith only [hL]))) _ _).le
      unfold rho; positivity
    simp only [List.map_cons,List.sum_cons,bill,Nat.cast_add]
    exact le_of_eq (by ring)
set_option maxHeartbeats 1200000 in
def markCheck (w : Plan) (l h A D : ℕ) (xs : List Term) :=
  xs.all (markValid w) &&
    (List.range' l (h-l)).all (fun q => reject q || (xs.map Term.p).contains q) &&
    decide ((xs.map Term.a).sum = A ∧ (xs.map Term.b).sum = D)
set_option maxHeartbeats 1200000 in
def MarkSpan (w : Plan) (l h A D : ℕ) : Prop :=
  ∀ {N : ℕ} {z : ℝ}, Good w z → 30 ≤ log N → z ≤ exp (log N/8) →
    ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ l ≤ q ∧ q < h) →
      ∑ q ∈ s, markDue N z q ≤ bill N z A D
set_option maxHeartbeats 1200000 in
theorem markPaid (h : markCheck w L H A D xs = true) : MarkSpan w L H A D := by
  simp only [markCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hh⟩,rfl,rfl⟩ := h
  intro N z F hL hz s hc
  apply markCollect F hL hz (List.all_eq_true.mp hv) (fun q h => (hc q h).1)
  intro q hq
  obtain ⟨hp,hl,hu⟩ := hc q hq
  have hmem : q ∈ List.range' L (H-L) := by simp; omega
  have e := List.all_eq_true.mp hh q hmem
  simpa [allowed hp] using e
set_option maxHeartbeats 1200000 in
theorem MarkSpan.join (f : MarkSpan w L M A D) (g : MarkSpan w M H A' D') :
    MarkSpan w L H (A+A') (D+D') := by
  intro N z F hL hz s hc
  rw [← sum_filter_add_sum_filter_not s (fun q => q < M)]
  refine le_trans (add_le_add (f F hL hz _ ?_) (g F hL hz _ ?_)) ?_
  · intro q hq
    obtain ⟨hq,hm⟩ := mem_filter.mp hq
    exact ⟨(hc q hq).1,(hc q hq).2.1,hm⟩
  · intro q hq
    obtain ⟨hq,hm⟩ := mem_filter.mp hq
    exact ⟨(hc q hq).1,not_lt.mp hm,(hc q hq).2.2⟩
  · simp only [bill,Nat.cast_add]
    exact le_of_eq (by ring)
end Allowance
end Wide
end ChenLoghat
end
end

/- LoghatTable28 -/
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
namespace Wide
open Prices (Term)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def plan28 : Allowance.Plan := ⟨19,fun
  | 0 => ⟨11722558924,80270704917,195148159367⟩
  | 1 => ⟨10889337824,127147953851,394111831939⟩
  | 2 => ⟨10372166107,190195220114,690976673903⟩
  | 3 => ⟨15515151517,28442375759,15569266454⟩
  | 4 => ⟨10688215490,143792010776,518494125999⟩
  | 5 => ⟨10057912459,225919370776,965277493659⟩
  | 6 => ⟨12929292931,47403959597,72057367131⟩
  | _ => ⟨10006734008,265659690237,1310511920796⟩⟩
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_0 : List Term :=
  [⟨19,7,294444,555929668,2092730939118⟩,
  ⟨23,5,313550,457177840,1673647680728⟩,
  ⟨29,5,336730,359211160,1726015790874⟩,
  ⟨31,5,343399,335263749,1741082353711⟩,
  ⟨37,5,361092,279386458,1781054267982⟩,
  ⟨41,5,371358,251447812,1804247150586⟩,
  ⟨43,5,376121,239474107,1815007690216⟩,
  ⟨47,5,385015,218650271,1835100959053⟩,
  ⟨53,5,397030,193421394,1862245171451⟩,
  ⟨59,5,407754,173412284,1886472764773⟩,
  ⟨61,5,411088,167631875,1894004916595⟩,
  ⟨67,5,420470,152392614,1915200671961⟩,
  ⟨71,5,426268,143684464,1928299477079⟩,
  ⟨73,5,429046,139693229,1934575517199⟩,
  ⟨79,5,436945,128947596,1952420888297⟩,
  ⟨83,5,441885,122657470,1963581305213⟩,
  ⟨89,5,448864,114294460,1979348218099⟩,
  ⟨97,5,457472,104769922,1998795357536⟩,
  ⟨101,5,461513,100579125,2007924759309⟩,
  ⟨103,5,463473,98606985,2012352778976⟩,
  ⟨107,5,467283,94885967,2020960307003⟩,
  ⟨109,5,469135,93128820,2025144333749⟩,
  ⟨113,5,472739,89802790,2033286467872⟩,
  ⟨127,5,484419,79824703,2059673850379⟩,
  ⟨131,2,487520,79785894,1618216411003⟩,
  ⟨137,2,491999,76265928,1626735254912⟩,
  ⟨139,2,493448,75160624,1629491183652⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_0 : Allowance.Span plan28 false 19 147 4925487209 50817616467326 :=
  Allowance.paid (xs:=terms28_0) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_1 : List Term :=
  [⟨149,4,500395,72217673,1238022158322⟩,
  ⟨151,4,501728,71254770,1239938905826⟩,
  ⟨157,4,505625,68514202,1245542480486⟩,
  ⟨163,4,509376,65976639,1250936118810⟩,
  ⟨167,4,511800,64386841,1254421637151⟩,
  ⟨173,4,515330,62140788,1259497495131⟩,
  ⟨179,1,518739,61176056,1053677856267⟩,
  ⟨181,1,519850,60496322,1055090470034⟩,
  ⟨191,1,525228,57312305,1061928486992⟩,
  ⟨193,1,526270,56715302,1063253368671⟩,
  ⟨197,1,528321,55557847,1065861173205⟩,
  ⟨199,1,529331,54996656,1067145367539⟩,
  ⟨211,1,535186,51853990,1074589880237⟩,
  ⟨223,1,540718,49051072,1081623705044⟩,
  ⟨227,1,542496,48182911,1083884395663⟩,
  ⟨229,1,543373,47760254,1084999483218⟩,
  ⟨233,1,545104,46936801,1087200414299⟩,
  ⟨239,1,547647,45753521,1090433786766⟩,
  ⟨241,1,548480,45372241,1091492929221⟩,
  ⟨251,1,552546,43557352,1096662765025⟩,
  ⟨257,1,554908,42536476,1099665999695⟩,
  ⟨263,1,557216,41562359,1102600574470⟩,
  ⟨269,1,559472,40631858,1105469032309⟩,
  ⟨271,1,560212,40330881,1106409927167⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_1 : Allowance.Span plan28 false 147 275 1294275117 26960348411548 :=
  Allowance.paid (xs:=terms28_1) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_2 : List Term :=
  [⟨277,1,562402,39454123,1109194467357⟩,
  ⟨281,1,563836,38890493,1111017769015⟩,
  ⟨283,1,564545,38614674,1111919248008⟩,
  ⟨293,1,568018,37292253,1116335096445⟩,
  ⟨307,1,572685,35586072,1122269091451⟩,
  ⟨311,1,573980,35126897,1123915657453⟩,
  ⟨313,1,574621,34901724,1124730675838⟩,
  ⟨317,1,575891,34459930,1126345454852⟩,
  ⟨331,0,580212,35522906,660888421781⟩,
  ⟨337,0,582009,34888569,662330886348⟩,
  ⟨347,0,584933,33880229,664678001760⟩,
  ⟨349,0,585508,33685515,665139558313⟩,
  ⟨353,0,586647,33302725,666053841642⟩,
  ⟨359,0,588333,32744578,667407205727⟩,
  ⟨367,0,590537,32028850,669176372063⟩,
  ⟨373,0,592158,31512256,670477560190⟩,
  ⟨379,0,593754,31012061,671758680640⟩,
  ⟨383,0,594804,30687328,672601523042⟩,
  ⟨389,0,596358,30212781,673848929796⟩,
  ⟨397,0,598394,29602422,675483241349⟩,
  ⟨401,0,599397,29306398,676288356519⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_2 : Allowance.Span plan28 false 275 403 712712784 17641860039589 :=
  Allowance.paid (xs:=terms28_2) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_3 : List Term :=
  [⟨409,0,601372,28731763,677873702941⟩,
  ⟨419,0,603788,28044400,679813043172⟩,
  ⟨421,0,604264,27910855,680195131727⟩,
  ⟨431,0,606611,27261765,682079085172⟩,
  ⟨433,0,607074,27135554,682450738535⟩,
  ⟨439,0,608450,26763834,683555263435⟩,
  ⟨443,0,609357,26521627,684283318729⟩,
  ⟨449,0,610703,26166427,685363762417⟩,
  ⟨457,0,612469,25707367,686781343066⟩,
  ⟨461,0,613340,25483824,687480500905⟩,
  ⟨463,0,613773,25373505,687828073058⟩,
  ⟨467,0,614633,25155706,688518401120⟩,
  ⟨479,0,617171,24524182,690555671611⟩,
  ⟨487,0,618827,24120492,691884954484⟩,
  ⟨491,0,619645,23923590,692541568850⟩,
  ⟨499,0,621261,23539275,693838743442⟩,
  ⟨503,0,622060,23351712,694480106374⟩,
  ⟨509,0,623245,23075904,695431314227⟩,
  ⟨521,0,625576,22543383,697302424359⟩,
  ⟨523,0,625959,22457010,697609861159⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_3 : Allowance.Span plan28 false 403 531 507792175 13759867008783 :=
  Allowance.paid (xs:=terms28_3) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_4 : List Term :=
  [⟨541,0,629342,21708443,700325419106⟩,
  ⟨547,0,630445,21469889,701210804981⟩,
  ⟨557,0,632257,21083740,702665310155⟩,
  ⟨563,0,633328,20858646,703525009404⟩,
  ⟨569,0,634389,20638308,704376681583⟩,
  ⟨571,0,634739,20565893,704657629051⟩,
  ⟨577,0,635785,20351665,705497260624⟩,
  ⟨587,0,637503,20004367,706876311335⟩,
  ⟨593,0,638520,19801620,707692664404⟩,
  ⟨599,0,639527,19602942,708500990402⟩,
  ⟨601,0,639860,19537599,708768291849⟩,
  ⟨607,0,640853,19344157,709565379949⟩,
  ⟨613,0,641837,19154509,710355243686⟩,
  ⟨617,0,642487,19030129,710877003268⟩,
  ⟨619,0,642811,18968542,711137080352⟩,
  ⟨631,0,644731,18607237,712678277886⟩,
  ⟨641,0,646303,18316499,713940133367⟩,
  ⟨643,0,646615,18259438,714190577967⟩,
  ⟨647,0,647235,18146377,714688256337⟩,
  ⟨653,6,648158,19830204,379309923576⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_4 : Allowance.Span plan28 false 531 659 395280204 13830838249282 :=
  Allowance.paid (xs:=terms28_4) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_5 : List Term :=
  [⟨659,6,649073,19649382,379743669807⟩,
  ⟨661,6,649376,19589838,379887303804⟩,
  ⟨673,6,651175,19240020,380740101037⟩,
  ⟨677,6,651768,19126173,381021206518⟩,
  ⟨683,6,652650,18957908,381439309441⟩,
  ⟨691,6,653814,18738106,381991091531⟩,
  ⟨701,6,655251,18470419,382672286430⟩,
  ⟨709,6,656386,18261714,383210321372⟩,
  ⟨719,6,657787,18007372,383874450846⟩,
  ⟨727,6,658893,17808944,384398738639⟩,
  ⟨733,6,659715,17662969,384788399187⟩,
  ⟨739,6,660530,17519368,385174741458⟩,
  ⟨743,6,661070,17424924,385430722839⟩,
  ⟨751,6,662141,17239058,385938419247⟩,
  ⟨757,6,662937,17102240,386315754765⟩,
  ⟨761,6,663464,17012228,386565573632⟩,
  ⟨769,6,664510,16835017,387061419050⟩,
  ⟨773,6,665028,16747789,387306971560⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_5 : Allowance.Span plan28 false 659 787 325393469 6907560481163 :=
  Allowance.paid (xs:=terms28_5) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_6 : List Term :=
  [⟨787,6,666823,16449483,388157872635⟩,
  ⟨797,6,668086,16242831,388756584645⟩,
  ⟨809,6,669580,16001601,389464799801⟩,
  ⟨811,6,669827,15962091,389581887581⟩,
  ⟨821,6,671053,15767431,390163060126⟩,
  ⟨823,6,671296,15729067,390278251748⟩,
  ⟨827,6,671781,15652898,390508160952⟩,
  ⟨829,6,672023,15615089,390622878534⟩,
  ⟨839,6,673222,15428751,391191252010⟩,
  ⟨853,6,674876,15175227,391975313501⟩,
  ⟨857,6,675344,15104315,392197164032⟩,
  ⟨859,6,675577,15069106,392307615258⟩,
  ⟨863,6,676042,14999180,392528043670⟩,
  ⟨877,6,677651,14759467,393290773380⟩,
  ⟨881,6,678106,14692379,393506461396⟩,
  ⟨883,6,678333,14659063,393614068385⟩,
  ⟨887,6,678785,14592882,393828334282⟩,
  ⟨907,6,681015,14270743,394885442581⟩,
  ⟨911,6,681455,14208015,395094020003⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_6 : Allowance.Span plan28 false 787 915 290379619 7441951984520 :=
  Allowance.paid (xs:=terms28_6) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_7 : List Term :=
  [⟨919,6,682329,14084198,395508330610⟩,
  ⟨929,6,683411,13932428,396021241453⟩,
  ⟨937,6,684269,13813348,396427967426⟩,
  ⟨941,6,684695,13754567,396629908294⟩,
  ⟨947,6,685330,13667329,396930923438⟩,
  ⟨953,6,685962,13581191,397230516462⟩,
  ⟨967,6,687420,13384362,397921666193⟩,
  ⟨971,6,687833,13329168,398117444546⟩,
  ⟨977,6,688449,13247227,398409452937⟩,
  ⟨983,6,689061,13166287,398699565170⟩,
  ⟨991,6,689872,13059892,399084011283⟩,
  ⟨997,6,690476,12981218,399370331198⟩,
  ⟨1009,6,691672,12826680,399937282555⟩,
  ⟨1013,6,692068,12775982,400125002235⟩,
  ⟨1019,6,692658,12700681,400404685597⟩,
  ⟨1021,6,692854,12675778,400497597358⟩,
  ⟨1031,6,693829,12552712,400959785964⟩,
  ⟨1033,6,694023,12528385,401051749645⟩,
  ⟨1039,6,694602,12455967,401326218571⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_7 : Allowance.Span plan28 false 915 1043 250517400 7574653680935 :=
  Allowance.paid (xs:=terms28_7) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_8 : List Term :=
  [⟨1049,6,695560,12337112,401780348504⟩,
  ⟨1051,6,695750,12313613,401870416028⟩,
  ⟨1061,6,696697,12197447,402319331525⟩,
  ⟨1063,6,696886,12174476,402408925009⟩,
  ⟨1069,6,697448,12106080,402675335262⟩,
  ⟨1087,6,699118,11905427,403466981387⟩,
  ⟨1091,6,699485,11861737,403640953919⟩,
  ⟨1093,6,699669,11840012,403728177204⟩,
  ⟨1097,6,700034,11796801,403901201657⟩,
  ⟨1103,6,700579,11732571,404159553237⟩,
  ⟨1109,6,701122,11669037,404416956737⟩,
  ⟨1117,6,701841,11585388,404757791207⟩,
  ⟨1123,6,702376,11523434,405011402391⟩,
  ⟨1129,6,702909,11462140,405264065495⟩,
  ⟨1151,6,704839,11242864,406178961915⟩,
  ⟨1153,6,705013,11223345,406261444805⟩,
  ⟨1163,6,705876,11126759,406670540976⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_8 : Allowance.Span plan28 false 1043 1171 200098243 6868512387258 :=
  Allowance.paid (xs:=terms28_8) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_9 : List Term :=
  [⟨1171,6,706562,11050678,406995732139⟩,
  ⟨1181,6,707412,10957028,407398665796⟩,
  ⟨1187,6,707919,10901597,407639003871⟩,
  ⟨1193,6,708423,10846723,407877919827⟩,
  ⟨1201,6,709091,10774411,408194578277⟩,
  ⟨1213,6,710086,10667734,408666247675⟩,
  ⟨1217,6,710415,10632643,408822206703⟩,
  ⟨1223,6,710907,10580437,409055434184⟩,
  ⟨1229,6,711396,10528741,409287239546⟩,
  ⟨1231,6,711559,10511621,409364508000⟩,
  ⟨1237,6,712045,10460593,409594891244⟩,
  ⟨1249,6,713010,10360011,410052339454⟩,
  ⟨1259,6,713808,10277658,410430623052⟩,
  ⟨1277,6,715227,10132675,411103285238⟩,
  ⟨1279,6,715384,10116818,411177709455⟩,
  ⟨1283,6,715696,10085252,411325609809⟩,
  ⟨1289,6,716163,10038271,411546986300⟩,
  ⟨1291,6,716318,10022708,411620462438⟩,
  ⟨1297,6,716781,9976307,411839942770⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_9 : Allowance.Span plan28 false 1171 1299 198921906 7781993385778 :=
  Allowance.paid (xs:=terms28_9) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_10 : List Term :=
  [⟨1301,6,717089,9945610,411985946966⟩,
  ⟨1303,6,717243,9930333,412058949064⟩,
  ⟨1307,6,717549,9899919,412204005180⟩,
  ⟨1319,6,718463,9809783,412637277371⟩,
  ⟨1321,6,718615,9794919,412709331389⟩,
  ⟨1327,6,719068,9750598,412924071326⟩,
  ⟨1361,6,721598,9506834,414123391504⟩,
  ⟨1367,6,722038,9465076,414331968926⟩,
  ⟨1373,6,722476,9423683,414539598270⟩,
  ⟨1381,6,723057,9369053,414815015275⟩,
  ⟨1399,6,724352,9248422,415428896552⟩,
  ⟨1409,6,725064,9182737,415766412744⟩,
  ⟨1423,6,726053,9092330,416235237904⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_10 : Allowance.Span plan28 false 1299 1427 124419297 5379760102471 :=
  Allowance.paid (xs:=terms28_10) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_11 : List Term :=
  [⟨1427,6,726333,9066826,416367968991⟩,
  ⟨1429,6,726474,9054127,416434808574⟩,
  ⟨1433,6,726753,9028836,416567065621⟩,
  ⟨1439,6,727171,8991164,416765214173⟩,
  ⟨1447,6,727725,8941420,417027832109⟩,
  ⟨1451,6,728001,8916754,417158667037⟩,
  ⟨1453,6,728139,8904472,417224084501⟩,
  ⟨1459,6,728551,8867828,417419388815⟩,
  ⟨1471,6,729370,8795438,417807627244⟩,
  ⟨1481,6,730048,8736009,418129026090⟩,
  ⟨1483,6,730183,8724220,418193021436⟩,
  ⟨1487,6,730452,8700736,418320538087⟩,
  ⟨1489,6,730587,8689041,418384533432⟩,
  ⟨1493,6,730855,8665746,418511576044⟩,
  ⟨1499,6,731256,8631037,418701665922⟩,
  ⟨1511,6,732053,8562446,419079475480⟩,
  ⟨1523,6,732844,8494937,419454440801⟩,
  ⟨1531,6,733368,8450519,419702837549⟩,
  ⟨1543,6,734149,8384756,420073062473⟩,
  ⟨1549,6,734537,8352257,420256989837⟩,
  ⟨1553,6,734795,8330730,420379292052⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_11 : Allowance.Span plan28 false 1427 1555 183289299 8781959116268 :=
  Allowance.paid (xs:=terms28_11) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_12 : List Term :=
  [⟨1559,6,735180,8298648,420561797297⟩,
  ⟨1567,6,735692,8256254,420804505570⟩,
  ⟨1571,6,735947,8235219,420925385667⟩,
  ⟨1579,6,736455,8193469,421166197782⟩,
  ⟨1583,6,736708,8172752,421286129799⟩,
  ⟨1597,6,737589,8101061,421703758683⟩,
  ⟨1601,6,737839,8080809,421822268582⟩,
  ⟨1607,6,738213,8050619,421999559391⟩,
  ⟨1609,6,738337,8040606,422058340301⟩,
  ⟨1613,6,738586,8020654,422176376161⟩,
  ⟨1619,6,738957,7990911,422352244851⟩,
  ⟨1621,6,739080,7981046,422410551721⟩,
  ⟨1627,6,739450,7951595,422585946372⟩,
  ⟨1637,6,740063,7902991,422876532644⟩,
  ⟨1657,6,741277,7807545,423452016713⟩,
  ⟨1663,6,741638,7779358,423623145007⟩,
  ⟨1667,6,741879,7760681,423737388550⟩,
  ⟨1669,6,741998,7751375,423793799262⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_12 : Allowance.Span plan28 false 1555 1683 144375593 7599335944353 :=
  Allowance.paid (xs:=terms28_12) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_13 : List Term :=
  [⟨1693,6,743426,7641427,424470727805⟩,
  ⟨1697,6,743662,7623404,424582601150⟩,
  ⟨1699,6,743780,7614425,424638537822⟩,
  ⟨1709,6,744367,7569844,424916799065⟩,
  ⟨1721,6,745067,7517031,425248626782⟩,
  ⟨1723,6,745183,7508301,425303615375⟩,
  ⟨1733,6,745761,7464950,425577610262⟩,
  ⟨1741,6,746222,7430629,425796142515⟩,
  ⟨1747,6,746566,7405094,425959212136⟩,
  ⟨1753,6,746909,7379734,426121807718⟩,
  ⟨1759,6,747251,7354547,426283929260⟩,
  ⟨1777,6,748269,7280008,426766501568⟩,
  ⟨1783,6,748606,7255496,426926252912⟩,
  ⟨1787,6,748830,7239246,427032437782⟩,
  ⟨1789,6,748942,7231149,427085530216⟩,
  ⟨1801,6,749610,7182941,427402188667⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_13 : Allowance.Span plan28 false 1683 1811 118698226 6814112521035 :=
  Allowance.paid (xs:=terms28_13) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_14 : List Term :=
  [⟨1811,6,750164,7143256,427664806603⟩,
  ⟨1823,6,750824,7096210,427977672736⟩,
  ⟨1831,6,751262,7065188,428185302079⟩,
  ⟨1847,6,752132,7003951,428597716528⟩,
  ⟨1861,6,752887,6951233,428955616423⟩,
  ⟨1867,6,753209,6928882,429108257172⟩,
  ⟨1871,6,753423,6914061,429209701646⟩,
  ⟨1873,6,753530,6906674,429260423883⟩,
  ⟨1877,6,753744,6891948,429361868356⟩,
  ⟨1879,6,753850,6884608,429412116553⟩,
  ⟨1889,6,754381,6848143,429663831579⟩,
  ⟨1901,6,755014,6804892,429963898643⟩,
  ⟨1907,6,755329,6783470,430113221116⟩,
  ⟨1913,6,755643,6762183,430262069549⟩,
  ⟨1931,6,756580,6699116,430706244650⟩,
  ⟨1933,6,756683,6692181,430755070729⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_14 : Allowance.Span plan28 false 1811 1939 110375996 6869197818245 :=
  Allowance.paid (xs:=terms28_14) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_15 : List Term :=
  [⟨1949,6,757508,6637215,431146153396⟩,
  ⟨1951,6,757610,6630407,431194505434⟩,
  ⟨1973,6,758732,6556437,431726377861⟩,
  ⟨1979,6,759035,6536549,431870011859⟩,
  ⟨1987,6,759439,6510218,432061523855⟩,
  ⟨1993,6,759740,6490609,432204209774⟩,
  ⟨1997,6,759941,6477602,432299491733⟩,
  ⟨1999,6,760041,6471118,432346895692⟩,
  ⟨2003,6,760241,6458189,432441703611⟩,
  ⟨2011,6,760639,6432485,432630371371⟩,
  ⟨2017,6,760937,6413340,432771635170⟩,
  ⟨2027,6,761432,6381685,433006284770⟩,
  ⟨2029,6,761530,6375391,433052740651⟩,
  ⟨2039,6,762022,6344109,433285968132⟩,
  ⟨2053,6,762706,6300826,433610211215⟩,
  ⟨2063,6,763192,6270269,433840594459⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_15 : Allowance.Span plan28 false 1939 2067 103286449 6919488678983 :=
  Allowance.paid (xs:=terms28_15) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_16 : List Term :=
  [⟨2069,6,763483,6252076,433978539981⟩,
  ⟨2081,6,764061,6216007,434252534868⟩,
  ⟨2083,6,764157,6210036,434298042669⟩,
  ⟨2087,6,764349,6198128,434389058272⟩,
  ⟨2089,6,764445,6192191,434434566073⟩,
  ⟨2099,6,764922,6162676,434660682960⟩,
  ⟨2111,6,765492,6127627,434930885530⟩,
  ⟨2113,6,765587,6121825,434975919291⟩,
  ⟨2129,6,766341,6075796,435333345147⟩,
  ⟨2131,6,766435,6070091,435377904869⟩,
  ⟨2137,6,766716,6053040,435511109995⟩,
  ⟨2141,6,766903,6041726,435599755400⟩,
  ⟨2143,6,766997,6036085,435644315122⟩,
  ⟨2153,6,767462,6008036,435864743534⟩,
  ⟨2161,6,767833,5985784,436040612224⟩,
  ⟨2179,6,768663,5936315,436434065089⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_16 : Allowance.Span plan28 false 2067 2195 97687439 6961726081024 :=
  Allowance.paid (xs:=terms28_16) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_17 : List Term :=
  [⟨2203,6,769758,5871614,436953138446⟩,
  ⟨2207,6,769939,5860967,437038939613⟩,
  ⟨2213,6,770211,5845070,437167878383⟩,
  ⟨2221,6,770572,5824006,437339006677⟩,
  ⟨2237,6,771290,5782332,437679367107⟩,
  ⟨2239,6,771379,5777164,437721556631⟩,
  ⟨2243,6,771557,5766857,437805935679⟩,
  ⟨2251,6,771913,5746353,437974693775⟩,
  ⟨2267,6,772622,5705778,438310787849⟩,
  ⟨2269,6,772710,5700747,438352503333⟩,
  ⟨2273,6,772886,5690710,438435934302⟩,
  ⟨2281,6,773237,5670743,438602322201⟩,
  ⟨2287,6,773500,5655859,438726994614⟩,
  ⟨2293,6,773762,5641053,438851192988⟩,
  ⟨2297,3,773936,6757471,235695051709⟩,
  ⟨2309,3,774457,6722337,235843236486⟩,
  ⟨2311,3,774544,6716516,235867981353⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_17 : Allowance.Span plan28 false 2195 2323 100735577 6838366521146 :=
  Allowance.paid (xs:=terms28_17) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_18 : List Term :=
  [⟨2333,3,775492,6653153,236137615075⟩,
  ⟨2339,3,775748,6636079,236210427557⟩,
  ⟨2341,3,775834,6630407,236234888001⟩,
  ⟨2347,3,776090,6613450,236307700483⟩,
  ⟨2351,3,776260,6602193,236356052521⟩,
  ⟨2357,3,776515,6585379,236428580579⟩,
  ⟨2371,3,777107,6546478,236596959444⟩,
  ⟨2377,3,777360,6529946,236668918655⟩,
  ⟨2381,3,777528,6518972,236716701846⟩,
  ⟨2383,3,777612,6513498,236740593442⟩,
  ⟨2389,3,777864,6497133,236812268228⟩,
  ⟨2393,3,778031,6486268,236859766996⟩,
  ⟨2399,3,778281,6470039,236930872935⟩,
  ⟨2411,3,778780,6437823,237072800390⟩,
  ⟨2417,3,779029,6421835,237143621906⟩,
  ⟨2423,3,779277,6405926,237214158998⟩,
  ⟨2437,3,779853,6369110,237377987082⟩,
  ⟨2441,3,780017,6358669,237424632579⟩,
  ⟨2447,3,780262,6343071,237494316399⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_18 : Allowance.Span plan28 false 2323 2451 123619429 4498728863116 :=
  Allowance.paid (xs:=terms28_18) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_19 : List Term :=
  [⟨2459,3,780752,6312104,237633684040⟩,
  ⟨2467,3,781076,6291627,237725837338⟩,
  ⟨2473,3,781319,6276356,237794952311⟩,
  ⟨2477,3,781481,6266217,237841028960⟩,
  ⟨2503,3,782525,6201100,238137967363⟩,
  ⟨2521,3,783242,6156807,238341899197⟩,
  ⟨2531,3,783637,6132471,238454246581⟩,
  ⟨2539,3,783953,6113141,238544124488⟩,
  ⟨2543,3,784110,6103522,238588779018⟩,
  ⟨2549,3,784346,6089149,238655903025⟩,
  ⟨2551,3,784425,6084374,238678372502⟩,
  ⟨2557,3,784659,6070091,238744927661⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_19 : Allowance.Span plan28 false 2451 2579 74096959 2859141722484 :=
  Allowance.paid (xs:=terms28_19) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_20 : List Term :=
  [⟨2579,3,785516,6018290,238988678822⟩,
  ⟨2591,3,785980,5990406,239120651445⟩,
  ⟨2593,3,786058,5985784,239142836498⟩,
  ⟨2609,3,786673,5949062,239317757109⟩,
  ⟨2617,3,786979,5930869,239404790779⟩,
  ⟨2621,3,787132,5921814,239448307614⟩,
  ⟨2633,3,787588,5894815,239578004847⟩,
  ⟨2647,3,788119,5863625,239729033863⟩,
  ⟨2657,3,788496,5841549,239836261619⟩,
  ⟨2659,3,788571,5837153,239857593401⟩,
  ⟨2663,3,788721,5828382,239900256965⟩,
  ⟨2671,3,789021,5810919,239985584092⟩,
  ⟨2677,3,789246,5797890,240049579437⟩,
  ⟨2683,3,789470,5784919,240113290359⟩,
  ⟨2687,3,789619,5776304,240155669499⟩,
  ⟨2689,3,789693,5772006,240176716857⟩,
  ⟨2693,3,789842,5763430,240219095997⟩,
  ⟨2699,3,790064,5750613,240282238071⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_20 : Allowance.Span plan28 false 2579 2707 105517830 4315306347274 :=
  Allowance.paid (xs:=terms28_20) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_21 : List Term :=
  [⟨2707,3,790360,5733612,240366427503⟩,
  ⟨2711,3,790508,5725149,240408522219⟩,
  ⟨2713,3,790582,5720927,240429569578⟩,
  ⟨2719,3,790802,5708298,240492142804⟩,
  ⟨2729,3,791170,5687373,240596810747⟩,
  ⟨2731,3,791243,5683206,240617573681⟩,
  ⟨2741,3,791608,5662465,240721388353⟩,
  ⟨2749,3,791900,5645980,240804440090⟩,
  ⟨2753,3,792045,5637774,240845681535⟩,
  ⟨2767,3,792552,5609238,240989884380⟩,
  ⟨2777,3,792913,5589032,241092561356⟩,
  ⟨2789,3,793344,5564976,241215147996⟩,
  ⟨2791,3,793416,5560987,241235626507⟩,
  ⟨2797,3,793631,5549053,241296777614⟩,
  ⟨2801,3,793774,5541126,241337450212⟩,
  ⟨2803,3,793845,5537171,241357644299⟩,
  ⟨2819,3,794414,5505732,241519481417⟩,
  ⟨2833,3,794910,5478514,241660555600⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_21 : Allowance.Span plan28 false 2707 2835 101140613 4336987685891 :=
  Allowance.paid (xs:=terms28_21) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_22 : List Term :=
  [⟨2837,3,795051,5470787,241700659350⟩,
  ⟨2843,3,795262,5459237,241760672763⟩,
  ⟨2851,3,795543,5443913,241840595839⟩,
  ⟨2857,3,795753,5432477,241900324828⟩,
  ⟨2861,3,795893,5424879,241940144154⟩,
  ⟨2879,3,796520,5390950,242118477850⟩,
  ⟨2887,3,796798,5376006,242197547655⟩,
  ⟨2897,3,797144,5357442,242295958275⟩,
  ⟨2903,3,797350,5346366,242354549569⟩,
  ⟨2909,3,797557,5335335,242413425287⟩,
  ⟨2917,3,797832,5320697,242491641820⟩,
  ⟨2927,3,798174,5302513,242588914745⟩,
  ⟨2939,3,798583,5280855,242705244062⟩,
  ⟨2953,3,799058,5255811,242840345347⟩,
  ⟨2957,3,799194,5248699,242879026978⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_22 : Allowance.Span plan28 false 2835 2963 80445967 3634027528522 :=
  Allowance.paid (xs:=terms28_22) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_23 : List Term :=
  [⟨2963,3,799396,5238067,242936480577⟩,
  ⟨2969,3,799599,5227477,242994218600⟩,
  ⟨2971,3,799666,5223957,243013274991⟩,
  ⟨2999,3,800604,5175168,243280064476⟩,
  ⟨3001,3,800671,5171718,243299120868⟩,
  ⟨3011,3,801003,5154536,243393549555⟩,
  ⟨3019,3,801269,5140872,243469206275⟩,
  ⟨3023,3,801401,5134068,243506750211⟩,
  ⟨3037,3,801863,5110393,243638153987⟩,
  ⟨3041,3,801995,5103669,243675697923⟩,
  ⟨3049,3,802257,5090273,243750216947⟩,
  ⟨3061,3,802650,5070311,243861995484⟩,
  ⟨3067,3,802846,5060389,243917742541⟩,
  ⟨3079,3,803237,5040661,244028952230⟩,
  ⟨3083,3,803366,5034118,244065642895⟩,
  ⟨3089,3,803561,5024337,244121105527⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_23 : Allowance.Span plan28 false 2963 3091 82000014 3896952173087 :=
  Allowance.paid (xs:=terms28_23) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_24 : List Term :=
  [⟨3109,3,804206,4992005,244304558851⟩,
  ⟨3119,3,804527,4975995,244395858877⟩,
  ⟨3121,3,804591,4972805,244414061998⟩,
  ⟨3137,3,805103,4947434,244559686961⟩,
  ⟨3163,3,805928,4906753,244794336561⟩,
  ⟨3167,3,806055,4900554,244830458379⟩,
  ⟨3169,3,806118,4897460,244848377075⟩,
  ⟨3181,3,806496,4878979,244955889256⟩,
  ⟨3187,3,806684,4869791,245009360922⟩,
  ⟨3191,3,806809,4863684,245044913892⟩,
  ⟨3203,3,807185,4845457,245151857225⟩,
  ⟨3209,3,807372,4836394,245205044467⟩,
  ⟨3217,3,807621,4824364,245275865983⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_24 : Allowance.Span plan28 false 3091 3219 63711675 3182790270447 :=
  Allowance.paid (xs:=terms28_24) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_25 : List Term :=
  [⟨3221,3,807745,4818371,245311134529⟩,
  ⟨3229,3,807993,4806429,245381671621⟩,
  ⟨3251,3,808672,4773893,245574795352⟩,
  ⟨3253,3,808734,4770957,245592429625⟩,
  ⟨3257,3,808857,4765096,245627413747⟩,
  ⟨3259,3,808918,4762171,245644763597⟩,
  ⟨3271,3,809286,4744695,245749431539⟩,
  ⟨3299,3,810138,4704413,245991760581⟩,
  ⟨3301,3,810199,4701562,246009110430⟩,
  ⟨3307,3,810380,4693029,246060591130⟩,
  ⟨3313,3,810561,4684527,246112071830⟩,
  ⟨3319,3,810742,4676056,246163552531⟩,
  ⟨3323,3,810863,4670425,246197967805⟩,
  ⟨3329,3,811043,4662005,246249164082⟩,
  ⟨3331,3,811103,4659205,246266229507⟩,
  ⟨3343,3,811463,4642476,246368622060⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_25 : Allowance.Span plan28 false 3219 3347 75535310 3934300709966 :=
  Allowance.paid (xs:=terms28_25) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_26 : List Term :=
  [⟨3347,3,811582,4636926,246402468487⟩,
  ⟨3359,3,811940,4620355,246504292192⟩,
  ⟨3361,3,812000,4617605,246521357618⟩,
  ⟨3371,3,812297,4603903,246605831474⟩,
  ⟨3373,3,812356,4601172,246622612475⟩,
  ⟨3389,3,812830,4579443,246757429336⟩,
  ⟨3391,3,812889,4576741,246774210338⟩,
  ⟨3407,3,813359,4555242,246907889504⟩,
  ⟨3413,3,813535,4547231,246957948085⟩,
  ⟨3433,3,814119,4520732,247124051560⟩,
  ⟨3449,3,814584,4499754,247256308607⟩,
  ⟨3457,3,814816,4489338,247322294919⟩,
  ⟨3461,3,814932,4484148,247355288075⟩,
  ⟨3463,3,814990,4481558,247371784653⟩,
  ⟨3467,3,815105,4476386,247404493385⟩,
  ⟨3469,3,815163,4473804,247420989963⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_26 : Allowance.Span plan28 false 3347 3475 72764338 3951309250671 :=
  Allowance.paid (xs:=terms28_26) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_27 : List Term :=
  [⟨3491,3,815795,4445603,247600745778⟩,
  ⟨3499,3,816024,4435435,247665878818⟩,
  ⟨3511,3,816366,4420272,247763151743⟩,
  ⟨3517,3,816537,4412728,247811788206⟩,
  ⟨3527,3,816821,4400214,247892564553⟩,
  ⟨3529,3,816877,4397719,247908492283⟩,
  ⟨3533,3,816991,4392739,247940916592⟩,
  ⟨3539,3,817160,4385289,247988984207⟩,
  ⟨3541,3,817217,4382812,248005196361⟩,
  ⟨3547,3,817386,4375396,248053263976⟩,
  ⟨3557,3,817668,4363091,248133471476⟩,
  ⟨3559,3,817724,4360639,248149399206⟩,
  ⟨3571,3,818061,4345981,248245250012⟩,
  ⟨3581,3,818340,4333842,248324604241⟩,
  ⟨3583,3,818396,4331422,248340531971⟩,
  ⟨3593,3,818675,4319363,248419886199⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_27 : Allowance.Span plan28 false 3475 3603 70102545 3968244125622 :=
  Allowance.paid (xs:=terms28_27) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_28 : List Term :=
  [⟨3607,3,819064,4302594,248530527041⟩,
  ⟨3613,3,819230,4295447,248577741385⟩,
  ⟨3617,3,819341,4290695,248609312422⟩,
  ⟨3623,3,819506,4283587,248656242342⟩,
  ⟨3631,3,819727,4274147,248719099992⟩,
  ⟨3637,3,819892,4267094,248766029912⟩,
  ⟨3643,3,820057,4260064,248812959832⟩,
  ⟨3659,3,820495,4241431,248937537438⟩,
  ⟨3671,3,820822,4227562,249030544007⟩,
  ⟨3673,3,820877,4225260,249046187314⟩,
  ⟨3677,3,820986,4220662,249077189503⟩,
  ⟨3691,3,821366,4204649,249185270531⟩,
  ⟨3697,3,821528,4197823,249231347180⟩,
  ⟨3701,3,821636,4193285,249262064946⟩,
  ⟨3709,3,821852,4184238,249323500477⟩,
  ⟨3719,3,822122,4172984,249400294892⟩,
  ⟨3727,3,822336,4164024,249461161576⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_28 : Allowance.Span plan28 false 3603 3731 72005546 4232627010790 :=
  Allowance.paid (xs:=terms28_28) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_29 : List Term :=
  [⟨3733,3,822497,4157329,249506953801⟩,
  ⟨3739,3,822658,4150656,249552746026⟩,
  ⟨3761,3,823245,4126371,249719702772⟩,
  ⟨3767,3,823404,4119796,249764926149⟩,
  ⟨3769,3,823457,4117610,249780000608⟩,
  ⟨3779,3,823722,4106711,249855372904⟩,
  ⟨3793,3,824092,4091549,249960609694⟩,
  ⟨3797,3,824197,4087237,249990474189⟩,
  ⟨3803,3,824355,4080787,250035413143⟩,
  ⟨3821,3,824827,4061558,250169661156⟩,
  ⟨3823,3,824880,4059433,250184735615⟩,
  ⟨3833,3,825141,4048840,250258970216⟩,
  ⟨3847,3,825505,4034101,250362500464⟩,
  ⟨3851,3,825609,4029910,250392080535⟩,
  ⟨3853,3,825661,4027818,250406870570⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_29 : Allowance.Span plan28 false 3731 3859 61299706 3749941017842 :=
  Allowance.paid (xs:=terms28_29) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_30 : List Term :=
  [⟨3863,3,825920,4017388,250480536323⟩,
  ⟨3877,3,826282,4002878,250583497723⟩,
  ⟨3881,3,826385,3998751,250612793371⟩,
  ⟨3889,3,826591,3990523,250671384665⟩,
  ⟨3907,3,827053,3972134,250802788441⟩,
  ⟨3911,3,827155,3968070,250831799664⟩,
  ⟨3917,3,827309,3961990,250875600923⟩,
  ⟨3919,3,827360,3959968,250890106534⟩,
  ⟨3923,3,827462,3955929,250919117757⟩,
  ⟨3929,3,827615,3949886,250962634592⟩,
  ⟨3931,3,827665,3947876,250976855780⟩,
  ⟨3943,3,827970,3935858,251063605026⟩,
  ⟨3947,3,828072,3931869,251092616250⟩,
  ⟨3967,3,828577,3912041,251236250247⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_30 : Allowance.Span plan28 false 3859 3987 55505161 3511999587296 :=
  Allowance.paid (xs:=terms28_30) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_31 : List Term :=
  [⟨3989,3,829130,3890460,251393536585⟩,
  ⟨4001,3,829430,3878788,251478863712⟩,
  ⟨4003,3,829480,3876850,251493084900⟩,
  ⟨4007,3,829580,3872979,251521527276⟩,
  ⟨4013,3,829730,3867187,251564190840⟩,
  ⟨4019,3,829879,3861412,251606569980⟩,
  ⟨4021,3,829929,3859491,251620791167⟩,
  ⟨4027,3,830078,3853739,251663170307⟩,
  ⟨4049,3,830623,3832795,251818181255⟩,
  ⟨4051,3,830672,3830902,251832118019⟩,
  ⟨4057,3,830820,3825235,251874212735⟩,
  ⟨4073,3,831214,3810205,251986275696⟩,
  ⟨4079,3,831361,3804599,252028085988⟩,
  ⟨4091,3,831655,3793436,252111706573⟩,
  ⟨4093,3,831704,3791582,252125643337⟩,
  ⟨4099,3,831850,3786031,252167169206⟩,
  ⟨4111,3,832143,3774977,252250505367⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_31 : Allowance.Span plan28 false 3987 4115 65210668 4280535632943 :=
  Allowance.paid (xs:=terms28_31) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_32 : List Term :=
  [⟨4127,3,832531,3760338,252360861785⟩,
  ⟨4129,3,832580,3758516,252374798549⟩,
  ⟨4133,3,832676,3754877,252402103230⟩,
  ⟨4139,3,832821,3749433,252443344674⟩,
  ⟨4153,3,833159,3736790,252539479904⟩,
  ⟨4157,3,833255,3733194,252566784585⟩,
  ⟨4159,3,833303,3731398,252580436926⟩,
  ⟨4177,3,833735,3715315,252703307989⟩,
  ⟨4201,3,834308,3694084,252866282802⟩,
  ⟨4211,3,834546,3685310,252933975656⟩,
  ⟨4217,3,834688,3680065,252974363830⟩,
  ⟨4219,3,834736,3678320,252988016170⟩,
  ⟨4229,3,834973,3669620,253055424601⟩,
  ⟨4231,3,835020,3667885,253068792517⟩,
  ⟨4241,3,835256,3659234,253135916524⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_32 : Allowance.Span plan28 false 4115 4243 55674379 3790993889742 :=
  Allowance.paid (xs:=terms28_32) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_33 : List Term :=
  [⟨4243,3,835303,3657509,253149284441⟩,
  ⟨4253,3,835538,3648907,253216124024⟩,
  ⟨4259,3,835679,3643766,253256227774⟩,
  ⟨4261,3,835726,3642055,253269595690⟩,
  ⟨4271,3,835961,3633525,253336435273⟩,
  ⟨4273,3,836008,3631824,253349803190⟩,
  ⟨4283,3,836241,3623343,253416073925⟩,
  ⟨4289,3,836381,3618273,253455893251⟩,
  ⟨4297,3,836568,3611535,253509080494⟩,
  ⟨4327,3,837263,3586490,253706755006⟩,
  ⟨4337,3,837494,3578218,253772456894⟩,
  ⟨4339,3,837540,3576568,253785540386⟩,
  ⟨4349,3,837771,3568343,253851242274⟩,
  ⟨4357,3,837954,3561789,253903291822⟩,
  ⟨4363,3,838092,3556890,253942542301⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_33 : Allowance.Span plan28 false 4243 4371 54139035 3802920346745 :=
  Allowance.paid (xs:=terms28_33) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_34 : List Term :=
  [⟨4373,3,838321,3548754,254007675341⟩,
  ⟨4391,3,838732,3534204,254124573505⟩,
  ⟨4397,3,838868,3529380,254163255137⟩,
  ⟨4409,3,839141,3519772,254240902822⟩,
  ⟨4421,3,839413,3510216,254318266084⟩,
  ⟨4423,3,839458,3508628,254331065153⟩,
  ⟨4441,3,839864,3494404,254446541199⟩,
  ⟨4447,3,839999,3489688,254484938406⟩,
  ⟨4451,3,840089,3486551,254510536545⟩,
  ⟨4457,3,840224,3481857,254548933752⟩,
  ⟨4463,3,840358,3477175,254587046535⟩,
  ⟨4481,3,840761,3463204,254701669310⟩,
  ⟨4483,3,840805,3461659,254714183955⟩,
  ⟨4493,3,841028,3453952,254777610453⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_34 : Allowance.Span plan28 false 4371 4499 48959444 3561957198197 :=
  Allowance.paid (xs:=terms28_34) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_35 : List Term :=
  [⟨4507,3,841339,3443221,254866066242⟩,
  ⟨4513,3,841472,3438642,254903894601⟩,
  ⟨4517,3,841561,3435596,254929208316⟩,
  ⟨4519,3,841605,3434076,254941722961⟩,
  ⟨4523,3,841694,3431038,254967036675⟩,
  ⟨4547,3,842223,3412924,255117496843⟩,
  ⟨4549,3,842267,3411423,255130011489⟩,
  ⟨4561,3,842530,3402446,255204814937⟩,
  ⟨4567,3,842662,3397975,255242358873⟩,
  ⟨4583,3,843011,3386110,255341622764⟩,
  ⟨4591,3,843186,3380208,255391396922⟩,
  ⟨4597,3,843316,3375795,255428372010⟩,
  ⟨4603,3,843447,3371394,255465631523⟩,
  ⟨4621,3,843837,3358258,255576556788⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_35 : Allowance.Span plan28 false 4499 4627 47679106 3572506190944 :=
  Allowance.paid (xs:=terms28_35) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_36 : List Term :=
  [⟨4637,3,844183,3346668,255674967408⟩,
  ⟨4639,3,844226,3345225,255687197630⟩,
  ⟨4643,3,844312,3342342,255711658073⟩,
  ⟨4649,3,844441,3338028,255748348738⟩,
  ⟨4651,3,844484,3336592,255760578959⟩,
  ⟨4657,3,844613,3332292,255797269624⟩,
  ⟨4663,3,844742,3328004,255833960289⟩,
  ⟨4673,3,844956,3320881,255894826973⟩,
  ⟨4679,3,845084,3316621,255931233214⟩,
  ⟨4691,3,845341,3308135,256004330119⟩,
  ⟨4703,3,845596,3299692,256076858178⟩,
  ⟨4721,3,845978,3287109,256185508053⟩,
  ⟨4723,3,846020,3285717,256197453851⟩,
  ⟨4729,3,846147,3281547,256233575668⟩,
  ⟨4733,3,846232,3278773,256257751687⟩,
  ⟨4751,3,846612,3266348,256365832715⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_36 : Allowance.Span plan28 false 4627 4755 53013974 4095361351179 :=
  Allowance.paid (xs:=terms28_36) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_37 : List Term :=
  [⟨4759,3,846780,3260856,256413615907⟩,
  ⟨4783,3,847283,3244491,256556681057⟩,
  ⟨4787,3,847366,3241779,256580288229⟩,
  ⟨4789,3,847408,3240425,256592234026⟩,
  ⟨4793,3,847492,3237720,256616125622⟩,
  ⟨4799,3,847617,3233671,256651678592⟩,
  ⟨4801,3,847658,3232324,256663339966⟩,
  ⟨4813,3,847908,3224263,256734445905⟩,
  ⟨4817,3,847991,3221585,256758053077⟩,
  ⟨4831,3,848281,3212247,256840535967⟩,
  ⟨4861,3,848900,3192419,257016594273⟩,
  ⟨4871,3,849106,3185863,257075185567⟩,
  ⟨4877,3,849229,3181943,257110169689⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_37 : Allowance.Span plan28 false 4755 4883 41909586 3337608947877 :=
  Allowance.paid (xs:=terms28_37) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_38 : List Term :=
  [⟨4889,3,849475,3174131,257180137933⟩,
  ⟨4903,3,849761,3165066,257261483128⟩,
  ⟨4909,3,849883,3161197,257296182826⟩,
  ⟨4919,3,850087,3154769,257354205273⟩,
  ⟨4931,3,850330,3147090,257423320246⟩,
  ⟨4933,3,850371,3145814,257434981620⟩,
  ⟨4937,3,850452,3143265,257458019944⟩,
  ⟨4943,3,850573,3139448,257492435219⟩,
  ⟨4951,3,850735,3134375,257538511868⟩,
  ⟨4957,3,850856,3130580,257572927142⟩,
  ⟨4967,3,851058,3124276,257630380742⟩,
  ⟨4969,3,851098,3123018,257641757692⟩,
  ⟨4973,3,851178,3120506,257664511592⟩,
  ⟨4987,3,851459,3111744,257744434668⟩,
  ⟨4993,3,851580,3108004,257778849943⟩,
  ⟨4999,3,851700,3104273,257812980794⟩,
  ⟨5003,3,851780,3101790,257835734695⟩,
  ⟨5009,3,851900,3098074,257869865545⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_38 : Allowance.Span plan28 false 4883 5011 56387420 4635990720870 :=
  Allowance.paid (xs:=terms28_38) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_39 : List Term :=
  [⟨5011,3,851940,3096837,257881242496⟩,
  ⟨5021,3,852139,3090668,257937842823⟩,
  ⟨5023,3,852179,3089437,257949219774⟩,
  ⟨5039,3,852497,3079626,258039666529⟩,
  ⟨5051,3,852735,3072308,258107359383⟩,
  ⟨5059,3,852893,3067448,258152298337⟩,
  ⟨5077,3,853248,3056571,258253268771⟩,
  ⟨5081,3,853327,3054164,258275738248⟩,
  ⟨5087,3,853445,3050561,258309300251⟩,
  ⟨5099,3,853680,3043381,258376139834⟩,
  ⟨5101,3,853720,3042187,258387516784⟩,
  ⟨5107,3,853837,3038612,258420794364⟩,
  ⟨5113,3,853955,3035046,258454356367⟩,
  ⟨5119,3,854072,3031488,258487633947⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_39 : Allowance.Span plan28 false 5011 5139 42848334 3615032377908 :=
  Allowance.paid (xs:=terms28_39) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_40 : List Term :=
  [⟨5147,3,854617,3014993,258642644895⟩,
  ⟨5153,3,854734,3011482,258675922474⟩,
  ⟨5167,3,855005,3003321,258753001313⟩,
  ⟨5171,3,855083,3000997,258775186366⟩,
  ⟨5179,3,855237,2996360,258818987624⟩,
  ⟨5189,3,855430,2990585,258873881410⟩,
  ⟨5197,3,855584,2985980,258917682668⟩,
  ⟨5209,3,855815,2979100,258983384556⟩,
  ⟨5227,3,856160,2968839,259081510753⟩,
  ⟨5231,3,856236,2966569,259103126958⟩,
  ⟨5233,3,856275,2965435,259114219485⟩,
  ⟨5237,3,856351,2963169,259135835690⟩,
  ⟨5261,3,856808,2949649,259265817348⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_40 : Allowance.Span plan28 false 5139 5267 38796479 3366141201540 :=
  Allowance.paid (xs:=terms28_40) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_41 : List Term :=
  [⟨5273,3,857036,2942935,259330665964⟩,
  ⟨5279,3,857150,2939590,259363090273⟩,
  ⟨5281,3,857188,2938476,259373898376⟩,
  ⟨5297,3,857490,2929599,259459794350⟩,
  ⟨5303,3,857603,2926283,259491934235⟩,
  ⟨5309,3,857716,2922976,259524074120⟩,
  ⟨5323,3,857980,2915286,259599161992⟩,
  ⟨5333,3,858167,2909819,259652349234⟩,
  ⟨5347,3,858430,2902199,259727152682⟩,
  ⟨5351,3,858504,2900029,259748200041⟩,
  ⟨5381,3,859063,2883858,259907192921⟩,
  ⟨5387,3,859175,2880645,259939048382⟩,
  ⟨5393,3,859286,2877440,259970619419⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_41 : Allowance.Span plan28 false 5267 5395 37869135 3375087181989 :=
  Allowance.paid (xs:=terms28_41) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_42 : List Term :=
  [⟨5399,3,859397,2874241,260002190456⟩,
  ⟨5407,3,859545,2869988,260044285172⟩,
  ⟨5413,3,859656,2866806,260075856209⟩,
  ⟨5417,3,859730,2864689,260096903567⟩,
  ⟨5419,3,859767,2863631,260107427246⟩,
  ⟨5431,3,859988,2857303,260170284897⟩,
  ⟨5437,3,860099,2854149,260201855934⟩,
  ⟨5441,3,860172,2852050,260222618868⟩,
  ⟨5443,3,860209,2851002,260233142547⟩,
  ⟨5449,3,860319,2847862,260264429161⟩,
  ⟨5471,3,860722,2836408,260379051935⟩,
  ⟨5477,3,860832,2833301,260410338548⟩,
  ⟨5479,3,860868,2832266,260420577803⟩,
  ⟨5483,3,860941,2830200,260441340738⟩,
  ⟨5501,3,861269,2820937,260534631730⟩,
  ⟨5503,3,861305,2819912,260544870986⟩,
  ⟨5507,3,861378,2817863,260565633920⟩,
  ⟨5519,3,861596,2811735,260627638299⟩,
  ⟨5521,3,861632,2810716,260637877554⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_42 : Allowance.Span plan28 false 5395 5523 54015059 4945980955570 :=
  Allowance.paid (xs:=terms28_42) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_43 : List Term :=
  [⟨5527,3,861741,2807665,260668879744⟩,
  ⟨5531,3,861813,2805634,260689358254⟩,
  ⟨5557,3,862282,2792504,260822752997⟩,
  ⟨5563,3,862390,2789492,260853470763⟩,
  ⟨5569,3,862498,2786486,260884188528⟩,
  ⟨5573,3,862569,2784486,260904382615⟩,
  ⟨5581,3,862713,2780494,260945339636⟩,
  ⟨5591,3,862892,2775520,260996251489⟩,
  ⟨5623,3,863463,2759722,261158657454⟩,
  ⟨5639,3,863747,2751890,261239433802⟩,
  ⟨5641,3,863782,2750914,261249388633⟩,
  ⟨5647,3,863888,2747990,261279537551⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_43 : Allowance.Span plan28 false 5523 5651 33332797 3131691641466 :=
  Allowance.paid (xs:=terms28_43) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_44 : List Term :=
  [⟨5651,3,863959,2746045,261299731638⟩,
  ⟨5653,3,863995,2745073,261309970893⟩,
  ⟨5657,3,864065,2743132,261329880557⟩,
  ⟨5659,3,864101,2742162,261340119812⟩,
  ⟨5669,3,864277,2737324,261390178393⟩,
  ⟨5683,3,864524,2730580,261460431061⟩,
  ⟨5689,3,864629,2727699,261490295556⟩,
  ⟨5693,3,864700,2725783,261510489643⟩,
  ⟨5701,3,864840,2721957,261550308969⟩,
  ⟨5711,3,865015,2717190,261600083126⟩,
  ⟨5717,3,865120,2714338,261629947621⟩,
  ⟨5737,3,865470,2704873,261729495936⟩,
  ⟨5741,3,865539,2702989,261749121175⟩,
  ⟨5743,3,865574,2702047,261759076007⟩,
  ⟨5749,3,865679,2699227,261788940501⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_44 : Allowance.Span plan28 false 5651 5779 40860419 3922938070888 :=
  Allowance.paid (xs:=terms28_44) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_45 : List Term :=
  [⟨5779,3,866199,2685212,261936840855⟩,
  ⟨5783,3,866268,2683354,261956466094⟩,
  ⟨5791,3,866407,2679647,261996000997⟩,
  ⟨5801,3,866579,2675027,262044921883⟩,
  ⟨5807,3,866682,2672262,262074217530⟩,
  ⟨5813,3,866786,2669504,262103797601⟩,
  ⟨5821,3,866923,2665834,262142763656⟩,
  ⟨5827,3,867026,2663089,262172059303⟩,
  ⟨5839,3,867232,2657615,262230650597⟩,
  ⟨5843,3,867300,2655795,262249991412⟩,
  ⟨5849,3,867403,2653070,262279287059⟩,
  ⟨5851,3,867437,2652163,262288957467⟩,
  ⟨5857,3,867540,2649446,262318253114⟩,
  ⟨5861,3,867608,2647637,262337593930⟩,
  ⟨5867,3,867710,2644929,262366605153⟩,
  ⟨5869,3,867744,2644028,262376275561⟩,
  ⟨5879,3,867915,2639530,262424912023⟩,
  ⟨5881,3,867949,2638632,262434582431⟩,
  ⟨5897,3,868220,2631471,262511661269⟩,
  ⟨5903,3,868322,2628796,262540672493⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_45 : Allowance.Span plan28 false 5779 5907 53137041 5244786510428 :=
  Allowance.paid (xs:=terms28_45) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_46 : List Term :=
  [⟨5923,3,868660,2619918,262636807723⟩,
  ⟨5927,3,868728,2618150,262656148538⟩,
  ⟨5939,3,868930,2612859,262713602137⟩,
  ⟨5953,3,869166,2606713,262780726144⟩,
  ⟨5981,3,869635,2594507,262914120886⟩,
  ⟨5987,3,869735,2591907,262942563262⟩,
  ⟨6007,3,870069,2583276,263037560797⟩,
  ⟨6011,3,870135,2581556,263056332765⟩,
  ⟨6029,3,870434,2573848,263141375469⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_46 : Allowance.Span plan28 false 5907 6035 23382734 2365879237721 :=
  Allowance.paid (xs:=terms28_46) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_47 : List Term :=
  [⟨6037,3,870567,2570436,263179203828⟩,
  ⟨6043,3,870666,2567884,263207361780⟩,
  ⟨6047,3,870732,2566185,263226133748⟩,
  ⟨6053,3,870831,2563641,263254291700⟩,
  ⟨6067,3,871062,2557724,263319993588⟩,
  ⟨6073,3,871161,2555197,263348151540⟩,
  ⟨6079,3,871260,2552674,263376309492⟩,
  ⟨6089,3,871424,2548481,263422954989⟩,
  ⟨6091,3,871457,2547644,263432340973⟩,
  ⟨6101,3,871621,2543468,263478986469⟩,
  ⟨6113,3,871818,2538474,263535017949⟩,
  ⟨6121,3,871949,2535156,263572277461⟩,
  ⟨6131,3,872112,2531020,263618638534⟩,
  ⟨6133,3,872144,2530195,263627740094⟩,
  ⟨6143,3,872307,2526075,263674101167⟩,
  ⟨6151,3,872437,2522789,263711076255⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_47 : Allowance.Span plan28 false 6035 6163 40757043 4214984579567 :=
  Allowance.paid (xs:=terms28_47) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_48 : List Term :=
  [⟨6163,3,872632,2517876,263766538888⟩,
  ⟨6173,3,872795,2513797,263812899960⟩,
  ⟨6197,3,873183,2504060,263923256378⟩,
  ⟨6199,3,873215,2503252,263932357938⟩,
  ⟨6203,3,873279,2501637,263950561059⟩,
  ⟨6211,3,873408,2498415,263987251724⟩,
  ⟨6217,3,873505,2496003,264014840828⟩,
  ⟨6221,3,873569,2494398,264033043949⟩,
  ⟨6229,3,873698,2491194,264069734613⟩,
  ⟨6247,3,873986,2484015,264151648656⟩,
  ⟨6257,3,874146,2480044,264197156457⟩,
  ⟨6263,3,874242,2477668,264224461137⟩,
  ⟨6269,3,874338,2475296,264251765818⟩,
  ⟨6271,3,874370,2474506,264260867378⟩,
  ⟨6277,3,874465,2472141,264287887635⟩,
  ⟨6287,3,874624,2468208,264333111013⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_48 : Allowance.Span plan28 false 6163 6291 39852510 4225197383431 :=
  Allowance.paid (xs:=terms28_48) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_49 : List Term :=
  [⟨6299,3,874815,2463505,264387435951⟩,
  ⟨6301,3,874847,2462723,264396537511⟩,
  ⟨6311,3,875005,2458820,264441476465⟩,
  ⟨6317,3,875100,2456484,264468496722⟩,
  ⟨6323,3,875195,2454153,264495516978⟩,
  ⟨6329,3,875290,2451826,264522537235⟩,
  ⟨6337,3,875417,2448730,264558659053⟩,
  ⟨6343,3,875511,2446414,264585394886⟩,
  ⟨6353,3,875669,2442562,264630333840⟩,
  ⟨6359,3,875763,2440257,264657069673⟩,
  ⟨6361,3,875795,2439490,264666171233⟩,
  ⟨6367,3,875889,2437190,264692907066⟩,
  ⟨6373,3,875983,2434896,264719642899⟩,
  ⟨6379,3,876077,2432605,264746378733⟩,
  ⟨6389,3,876234,2428797,264791033263⟩,
  ⟨6397,3,876359,2425759,264826586232⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_49 : Allowance.Span plan28 false 6291 6419 39124211 4233586177740 :=
  Allowance.paid (xs:=terms28_49) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_50 : List Term :=
  [⟨6421,3,876733,2416691,264932960718⟩,
  ⟨6427,3,876827,2414434,264959696551⟩,
  ⟨6449,3,877169,2406196,265056969476⟩,
  ⟨6451,3,877200,2405450,265065786612⟩,
  ⟨6469,3,877478,2398756,265144856417⟩,
  ⟨6473,3,877540,2397274,265162490690⟩,
  ⟨6481,3,877664,2394314,265197759236⟩,
  ⟨6491,3,877818,2390625,265241560495⟩,
  ⟨6521,3,878279,2379625,265372679847⟩,
  ⟨6529,3,878401,2376709,265407379545⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_50 : Allowance.Span plan28 false 6419 6547 23980074 2651542139587 :=
  Allowance.paid (xs:=terms28_50) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_51 : List Term :=
  [⟨6547,3,878677,2370173,265485880502⟩,
  ⟨6551,3,878738,2368726,265503230352⟩,
  ⟨6553,3,878768,2368003,265511763064⟩,
  ⟨6563,3,878921,2364394,265555279899⟩,
  ⟨6569,3,879012,2362234,265581162461⟩,
  ⟨6571,3,879043,2361515,265589979598⟩,
  ⟨6577,3,879134,2359361,265615862160⟩,
  ⟨6581,3,879195,2357926,265633212009⟩,
  ⟨6599,3,879468,2351494,265710859695⟩,
  ⟨6607,3,879589,2348646,265745274969⟩,
  ⟨6619,3,879770,2344387,265796755669⟩,
  ⟨6637,3,880042,2338028,265874118932⟩,
  ⟨6653,3,880283,2332405,265942665057⟩,
  ⟨6659,3,880373,2330303,265968263195⟩,
  ⟨6661,3,880403,2329603,265976795908⟩,
  ⟨6673,3,880583,2325413,266027992184⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_51 : Allowance.Span plan28 false 6547 6675 37612611 4251519095654 :=
  Allowance.paid (xs:=terms28_51) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_52 : List Term :=
  [⟨6679,3,880673,2323324,266053590323⟩,
  ⟨6689,3,880822,2319850,266095969462⟩,
  ⟨6691,3,880852,2319156,266104502175⟩,
  ⟨6701,3,881002,2315695,266147165739⟩,
  ⟨6703,3,881032,2315004,266155698452⟩,
  ⟨6709,3,881121,2312933,266181012166⟩,
  ⟨6719,3,881270,2309490,266223391306⟩,
  ⟨6733,3,881478,2304687,266282551447⟩,
  ⟨6737,3,881538,2303319,266299616873⟩,
  ⟨6761,3,881893,2295141,266400587307⟩,
  ⟨6763,3,881923,2294462,266409120020⟩,
  ⟨6779,3,882159,2289046,266476244026⟩,
  ⟨6781,3,882188,2288371,266484492315⟩,
  ⟨6791,3,882336,2285001,266526587031⟩,
  ⟨6793,3,882365,2284328,266534835320⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_52 : Allowance.Span plan28 false 6675 6803 34559807 3994375363962 :=
  Allowance.paid (xs:=terms28_52) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_53 : List Term :=
  [⟨6803,3,882512,2280970,266576645613⟩,
  ⟨6823,3,882806,2274282,266660266197⟩,
  ⟨6827,3,882865,2272950,266677047199⟩,
  ⟨6829,3,882894,2272284,266685295488⟩,
  ⟨6833,3,882952,2270954,266701792066⟩,
  ⟨6841,3,883069,2268298,266735069646⟩,
  ⟨6857,3,883303,2263004,266801624805⟩,
  ⟨6863,3,883390,2261025,266826369672⟩,
  ⟨6869,3,883478,2259050,266851398963⟩,
  ⟨6871,3,883507,2258392,266859647252⟩,
  ⟨6883,3,883681,2254454,266909136985⟩,
  ⟨6899,3,883914,2249225,266975407721⟩,
  ⟨6907,3,884030,2246620,267008400877⟩,
  ⟨6911,3,884087,2245319,267024613031⟩,
  ⟨6917,3,884174,2243371,267049357898⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_53 : Allowance.Span plan28 false 6803 6931 33920198 4002342073413 :=
  Allowance.paid (xs:=terms28_53) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_54 : List Term :=
  [⟨6947,3,884607,2233682,267172513385⟩,
  ⟨6949,3,884636,2233039,267180761674⟩,
  ⟨6959,3,884780,2229830,267221718695⟩,
  ⟨6961,3,884808,2229189,267229682560⟩,
  ⟨6967,3,884894,2227269,267254143003⟩,
  ⟨6971,3,884952,2225991,267270639581⟩,
  ⟨6977,3,885038,2224076,267295100024⟩,
  ⟨6983,3,885124,2222165,267319560468⟩,
  ⟨6991,3,885238,2219622,267351984776⟩,
  ⟨6997,3,885324,2217718,267376445219⟩,
  ⟨7001,3,885381,2216451,267392657373⟩,
  ⟨7013,3,885553,2212658,267441578260⟩,
  ⟨7019,3,885638,2210766,267465754279⟩,
  ⟨7027,3,885752,2208249,267498178587⟩,
  ⟨7039,3,885923,2204484,267546815050⟩,
  ⟨7043,3,885979,2203231,267562742780⟩,
  ⟨7057,3,886178,2198860,267619343108⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_54 : Allowance.Span plan28 false 6931 7059 37717280 4545199618822 :=
  Allowance.paid (xs:=terms28_54) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_55 : List Term :=
  [⟨7069,3,886348,2195127,267667695147⟩,
  ⟨7079,3,886489,2192025,267707798897⟩,
  ⟨7103,3,886828,2184618,267804218551⟩,
  ⟨7109,3,886912,2182774,267828110146⟩,
  ⟨7121,3,887081,2179095,267876177761⟩,
  ⟨7127,3,887165,2177260,267900069357⟩,
  ⟨7129,3,887193,2176649,267908033222⟩,
  ⟨7151,3,887501,2169952,267995635739⟩,
  ⟨7159,3,887613,2167527,268027491200⟩,
  ⟨7177,3,887864,2162090,268098881563⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_55 : Allowance.Span plan28 false 7059 7187 21787117 2678814111583 :=
  Allowance.paid (xs:=terms28_55) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_56 : List Term :=
  [⟨7187,3,888003,2159081,268138416466⟩,
  ⟨7193,3,888087,2157280,268162308061⟩,
  ⟨7207,3,888281,2153088,268217486270⟩,
  ⟨7211,3,888337,2151894,268233414001⟩,
  ⟨7213,3,888365,2151297,268241377866⟩,
  ⟨7219,3,888448,2149509,268264985038⟩,
  ⟨7229,3,888586,2146535,268304235516⟩,
  ⟨7237,3,888697,2144162,268335806553⟩,
  ⟨7243,3,888780,2142385,268359413725⟩,
  ⟨7247,3,888835,2141203,268375057032⟩,
  ⟨7253,3,888918,2139431,268398664204⟩,
  ⟨7283,3,889330,2130617,268515846792⟩,
  ⟨7297,3,889522,2126529,268570456153⟩,
  ⟨7307,3,889659,2123618,268609422208⟩,
  ⟨7309,3,889687,2123037,268617386073⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_56 : Allowance.Span plan28 false 7187 7315 32139666 4025344275958 :=
  Allowance.paid (xs:=terms28_56) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_57 : List Term :=
  [⟨7321,3,889851,2119557,268664031570⟩,
  ⟨7331,3,889987,2116665,268702713201⟩,
  ⟨7333,3,890014,2116088,268710392642⟩,
  ⟨7349,3,890232,2111480,268772397021⟩,
  ⟨7351,3,890260,2110905,268780360887⟩,
  ⟨7369,3,890504,2105749,268849760283⟩,
  ⟨7393,3,890829,2098912,268942198005⟩,
  ⟨7411,3,891073,2093813,269011597401⟩,
  ⟨7417,3,891153,2092119,269034351302⟩,
  ⟨7433,3,891369,2087615,269095786834⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_57 : Allowance.Span plan28 false 7315 7443 21052903 2688563589146 :=
  Allowance.paid (xs:=terms28_57) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_58 : List Term :=
  [⟨7451,3,891611,2082571,269164617383⟩,
  ⟨7457,3,891691,2080895,269187371284⟩,
  ⟨7459,3,891718,2080337,269195050725⟩,
  ⟨7477,3,891959,2075328,269263596851⟩,
  ⟨7481,3,892013,2074219,269278955734⟩,
  ⟨7487,3,892093,2072556,269301709634⟩,
  ⟨7489,3,892120,2072003,269309389076⟩,
  ⟨7499,3,892253,2069239,269347217435⟩,
  ⟨7507,3,892360,2067034,269377650778⟩,
  ⟨7517,3,892493,2064284,269415479137⟩,
  ⟨7523,3,892573,2062637,269438233038⟩,
  ⟨7529,3,892652,2060993,269460702515⟩,
  ⟨7537,3,892758,2058805,269490851433⟩,
  ⟨7541,3,892812,2057713,269506210316⟩,
  ⟨7547,3,892891,2056077,269528679793⟩,
  ⟨7549,3,892918,2055532,269536359234⟩,
  ⟨7559,3,893050,2052812,269573903170⟩,
  ⟨7561,3,893076,2052269,269581298188⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_58 : Allowance.Span plan28 false 7443 7571 37195304 4848957275724 :=
  Allowance.paid (xs:=terms28_58) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_59 : List Term :=
  [⟨7573,3,893235,2049017,269626521565⟩,
  ⟨7577,3,893288,2047935,269641596025⟩,
  ⟨7583,3,893367,2046314,269664065501⟩,
  ⟨7589,3,893446,2044696,269686534978⟩,
  ⟨7591,3,893472,2044157,269693929996⟩,
  ⟨7603,3,893630,2040931,269738868950⟩,
  ⟨7607,3,893683,2039857,269753943409⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_59 : Allowance.Span plan28 false 7571 7621 14312907 1887805460424 :=
  Allowance.paid (xs:=terms28_59) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem primes28 : Allowance.Span plan28 false 19 7621 12282698336 375115147773733 :=
  (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join cost28_0 (Allowance.Span.join cost28_1 cost28_2)) (Allowance.Span.join (Allowance.Span.join cost28_3 cost28_4) (Allowance.Span.join cost28_5 cost28_6))) (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join cost28_7 cost28_8) (Allowance.Span.join cost28_9 cost28_10)) (Allowance.Span.join (Allowance.Span.join cost28_11 cost28_12) (Allowance.Span.join cost28_13 cost28_14)))) (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join cost28_15 (Allowance.Span.join cost28_16 cost28_17)) (Allowance.Span.join (Allowance.Span.join cost28_18 cost28_19) (Allowance.Span.join cost28_20 cost28_21))) (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join cost28_22 cost28_23) (Allowance.Span.join cost28_24 cost28_25)) (Allowance.Span.join (Allowance.Span.join cost28_26 cost28_27) (Allowance.Span.join cost28_28 cost28_29))))) (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join cost28_30 (Allowance.Span.join cost28_31 cost28_32)) (Allowance.Span.join (Allowance.Span.join cost28_33 cost28_34) (Allowance.Span.join cost28_35 cost28_36))) (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join cost28_37 cost28_38) (Allowance.Span.join cost28_39 cost28_40)) (Allowance.Span.join (Allowance.Span.join cost28_41 cost28_42) (Allowance.Span.join cost28_43 cost28_44)))) (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join cost28_45 (Allowance.Span.join cost28_46 cost28_47)) (Allowance.Span.join (Allowance.Span.join cost28_48 cost28_49) (Allowance.Span.join cost28_50 cost28_51))) (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join cost28_52 cost28_53) (Allowance.Span.join cost28_54 cost28_55)) (Allowance.Span.join (Allowance.Span.join cost28_56 cost28_57) (Allowance.Span.join cost28_58 cost28_59))))))
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms28_sq : List Term :=
  [⟨19,0,588888,34276489,667852708139⟩,
  ⟨23,0,627099,23167113,698524947195⟩,
  ⟨29,6,673460,15922775,391304073433⟩,
  ⟨31,6,686798,13902466,397626813565⟩,
  ⟨37,6,722184,9706677,414401178707⟩,
  ⟨41,6,742715,7883716,424133685652⟩,
  ⟨43,6,752241,7159077,428649386844⟩,
  ⟨47,6,770030,5980247,437082077216⟩,
  ⟨53,3,794059,5629591,241418510983⟩,
  ⟨59,3,815508,4533943,247519116159⟩,
  ⟨61,3,822175,4239113,249415369351⟩,
  ⟨67,3,840939,3508628,254752296738⟩,
  ⟨71,3,852536,3121761,258050759055⟩,
  ⟨73,3,858092,2951894,259631017452⟩,
  ⟨79,3,873890,2517876,264124343975⟩,
  ⟨83,3,883769,2279629,266934166276⟩,
  ⟨89,3,897728,1980995,270904437508⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost28_sq : Allowance.Span plan28 true 19 97 148761990 6172324888248 :=
  Allowance.paid (xs:=terms28_sq) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem squares28 : Allowance.Span plan28 true 19 97 148761990 6172324888248 := cost28_sq
end Wide
end ChenLoghat
end
end

/- LoghatOrdinary28 -/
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
namespace Wide
open Prices (Term modulus phi totient_modulus)
set_option maxHeartbeats 1200000 in
def y28 := exp (143/16)
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
lemma y28_cap : y28 < 7621 := by
  have h := Mark.log_lower (x:=(7621:ℝ)) (by norm_num) 413
  rw [show (2:ℝ)^413=((2:ℝ)^7)^59 by rw [←pow_mul]] at h
  norm_num at h
  rw [y28,← lt_log_iff_exp_lt (by norm_num)]
  linarith only [h]
set_option maxHeartbeats 1200000 in
lemma band28 (hq : q ∈ band N z47 y28) : q.Prime ∧ 19 ≤ q ∧ q < 7621 := by
  obtain ⟨h,hb⟩ := mem_filter.mp hq
  obtain ⟨_,hp,hl⟩ := mem_filter.mp h
  have h₁ : 18 < q := by exact_mod_cast (z47_range.1.trans_lt hl)
  exact ⟨hp,h₁,by exact_mod_cast hb.trans_lt y28_cap⟩
set_option maxHeartbeats 1200000 in
theorem ordinary28 (hplan : Allowance.Good plan28 z47) (hn : 4 ≤ N) (_he : Even N) (hl : 27 ≤ log N) (hu : log N ≤ 28) :
    hDebit N z47 y28 ≤ B .first N z47 * (0.62999 + rho N * 19065) := by
  let s := band N z47 y28
  have hL : 21 ≤ log N := by linarith only [hl]
  have h₁ := primes28 hplan hL (below47 (by linarith only [hl])) s fun _ h => band28 h
  have h₂ := squares28 hplan hL (below47 (by linarith only [hl])) (s.filter (fun q => q < 97)) (by
    intro q hq
    obtain ⟨h,hu⟩ := mem_filter.mp hq
    exact ⟨(band28 h).1,(band28 h).2.1,hu⟩)
  have h₃ := Rough.cheap (z:=z47) (y:=y28) (c:=0.008410) (N:=N) (L:=19)
    Rough.cheap97 (by linarith only [hl]) (by linarith only [hu])
    (by decide) (by decide) (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by norm_num))
    (by simpa using z47_range.2) (by norm_num)
    (by norm_num [Rough.floorRate,Rough.lowerFactor,prod_range_succ])
  change (∑ q ∈ s, hS N z47 q) ≤ Allowance.bill N z47 12282698336 375115147773733 at h₁
  change (∑ q ∈ s.filter (fun q => q < 97), hS N z47 (sq q)) ≤
    Allowance.bill N z47 148761990 6172324888248 at h₂
  change (∑ q ∈ s.filter (fun q => 97 ≤ q), hS N z47 (sq q))/2 +
      (∑ q ∈ outer N y28, hS N z47 (sq q)) ≤ 0.008410*B .first N z47 at h₃
  have h₄ := sum_filter_add_sum_filter_not s (fun q => q < 97) (fun q => hS N z47 (sq q))
  simp only [not_lt] at h₄
  unfold hDebit
  simp only [Allowance.bill,Nat.cast_ofNat] at h₁ h₂
  have h₅ := (B_pos hn .first z47).le
  have h₆ := mul_nonneg h₅ (show 0 ≤ rho N by unfold rho; positivity)
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]
end Wide
end ChenLoghat
end
end

/- LoghatProfile -/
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
namespace Wide
open Prices (Term modulus phi totient_modulus)
namespace Allowance
open Mixed (main alpha beta poly disc)
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
def Fits (t : Line) (P I J : List ℕ) (k : ℕ) : Prop :=
  v I/v P * Mixed.main k J ≤ (t.base:ℝ)/10000000000 ∧
  ∀ m : ℕ, v I/v P * Mixed.rate I J k m (-0.37) ≤
    ((t.slope:ℝ) * log m + t.cost)/10000000000
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
lemma logPrice3 : log (3:ℝ) ≤ 109862/100000 := by
  have h := Finite.log_bound (a:=109862) (b:=100000) (x:=3) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  linarith only [h]
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
lemma logPrice5 : log (5:ℝ) ≤ 160944/100000 := by
  have h := Finite.log_bound (a:=160944) (b:=100000) (x:=5) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  linarith only [h]
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
lemma logPrice7 : log (7:ℝ) ≤ 194592/100000 := by
  have h := Finite.log_bound (a:=194592) (b:=100000) (x:=7) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  linarith only [h]
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
lemma logPrice11 : log (11:ℝ) ≤ 239790/100000 := by
  have h := Finite.log_bound (a:=239790) (b:=100000) (x:=11) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  linarith only [h]
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
lemma logPrice13 : log (13:ℝ) ≤ 256495/100000 := by
  have h := Finite.log_bound (a:=256495) (b:=100000) (x:=13) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  linarith only [h]
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
lemma logPrice15 : log (15:ℝ) ≤ 270806/100000 := by
  have h := Finite.log_bound (a:=270806) (b:=100000) (x:=15) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  linarith only [h]
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
lemma logPrice17 : log (17:ℝ) ≤ 283322/100000 := by
  have h := Finite.log_bound (a:=283322) (b:=100000) (x:=17) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  linarith only [h]
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
lemma logPrice105 : log (105:ℝ) ≤ 465397/100000 := by
  have h := Finite.log_bound (a:=465397) (b:=100000) (x:=105) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  linarith only [h]
end Allowance
end Wide
end ChenLoghat
end
end

/- LoghatProfile28Part0 -/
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
namespace Wide
open Prices (Term modulus phi totient_modulus)
namespace Allowance
open Mixed (main alpha beta poly disc)
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
theorem fits28_0 : Fits (plan28.menu 0) wheel47.primes [3] [11, 7, 5] 2 := by
  constructor
  · norm_num [plan28,wheel47,v,g,Mixed.main,poly]
  · intro m
    norm_num [plan28,wheel47,v,g,Mixed.rate,alpha,beta,poly,disc]
    linarith only [log_natCast_nonneg m,logPrice3,logPrice11,logPrice7,logPrice5]
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
theorem fits28_1 : Fits (plan28.menu 1) wheel47.primes [3] [13, 11, 7, 5] 2 := by
  constructor
  · norm_num [plan28,wheel47,v,g,Mixed.main,poly]
  · intro m
    norm_num [plan28,wheel47,v,g,Mixed.rate,alpha,beta,poly,disc]
    linarith only [log_natCast_nonneg m,logPrice3,logPrice13,logPrice11,logPrice7,logPrice5]
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
theorem fits28_2 : Fits (plan28.menu 2) wheel47.primes [3] [17, 13, 11, 7, 5] 2 := by
  constructor
  · norm_num [plan28,wheel47,v,g,Mixed.main,poly]
  · intro m
    norm_num [plan28,wheel47,v,g,Mixed.rate,alpha,beta,poly,disc]
    linarith only [log_natCast_nonneg m,logPrice3,logPrice17,logPrice13,logPrice11,logPrice7,logPrice5]
end Allowance
end Wide
end ChenLoghat
end
end

/- LoghatProfile28Part1 -/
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
namespace Wide
open Prices (Term modulus phi totient_modulus)
namespace Allowance
open Mixed (main alpha beta poly disc)
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
theorem fits28_3 : Fits (plan28.menu 3) wheel47.primes [5, 3] [] 0 := by
  constructor
  · norm_num [plan28,wheel47,v,g,Mixed.main,poly]
  · intro m
    norm_num [plan28,wheel47,v,g,Mixed.rate,alpha,beta,poly,disc]
    linarith only [log_natCast_nonneg m,logPrice15]
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
theorem fits28_4 : Fits (plan28.menu 4) wheel47.primes [5, 3] [13, 11, 7] 2 := by
  constructor
  · norm_num [plan28,wheel47,v,g,Mixed.main,poly]
  · intro m
    norm_num [plan28,wheel47,v,g,Mixed.rate,alpha,beta,poly,disc]
    linarith only [log_natCast_nonneg m,logPrice15,logPrice13,logPrice11,logPrice7]
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
theorem fits28_5 : Fits (plan28.menu 5) wheel47.primes [5, 3] [17, 13, 11, 7] 2 := by
  constructor
  · norm_num [plan28,wheel47,v,g,Mixed.main,poly]
  · intro m
    norm_num [plan28,wheel47,v,g,Mixed.rate,alpha,beta,poly,disc]
    linarith only [log_natCast_nonneg m,logPrice15,logPrice17,logPrice13,logPrice11,logPrice7]
end Allowance
end Wide
end ChenLoghat
end
end

/- LoghatProfile28Part2 -/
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
namespace Wide
open Prices (Term modulus phi totient_modulus)
namespace Allowance
open Mixed (main alpha beta poly disc)
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
theorem fits28_6 : Fits (plan28.menu 6) wheel47.primes [7, 5, 3] [] 0 := by
  constructor
  · norm_num [plan28,wheel47,v,g,Mixed.main,poly]
  · intro m
    norm_num [plan28,wheel47,v,g,Mixed.rate,alpha,beta,poly,disc]
    linarith only [log_natCast_nonneg m,logPrice105]
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
theorem fits28_7 : Fits (plan28.menu 7) wheel47.primes [7, 5, 3] [17, 13, 11] 2 := by
  constructor
  · norm_num [plan28,wheel47,v,g,Mixed.main,poly]
  · intro m
    norm_num [plan28,wheel47,v,g,Mixed.rate,alpha,beta,poly,disc]
    linarith only [log_natCast_nonneg m,logPrice105,logPrice17,logPrice13,logPrice11]
end Allowance
end Wide
end ChenLoghat
end
end
