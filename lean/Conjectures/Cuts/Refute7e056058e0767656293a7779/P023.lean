import Conjectures.Cuts.Refute7e056058e0767656293a7779.P009
import Conjectures.Cuts.Refute7e056058e0767656293a7779.P017
import Conjectures.Cuts.Refute7e056058e0767656293a7779.P021

/-!
Rate bounds for the two experiments in §6 of Hexagon 2612.02598v2.
We use the same rejection tolerance in both experiments. The exponent
controlling the change of each marginal is smaller in the second one.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Star
open Params

def Large (p : ℕ) := 1000000000 ≤ p

variable {p i j n : ℕ}

lemma Large.one (h : Large p) : 1 ≤ p := by unfold Large at h; omega

lemma Large.big (h : Large p) (i : ℕ) (hi : 1 ≤ i := by decide) :
    1000000000 ≤ sc p i := by
  refine le_trans ?_ (le_sc h.one hi)
  exact_mod_cast (show (1000000000:ℕ) ≤ p from h)

lemma Large.mono (h : Large p) (hij : i ≤ j) : sc p i ≤ sc p j :=
  sc_mono h.one hij

lemma Large.absorb (h : Large p) (hij : i < j) (hn : n ≤ 1000 := by decide) :
    (sc p i)^n ≤ sc p j :=
  sc_pow_le h.one hij (by unfold Large at h; omega)

lemma Large.mult (h : Large p) {c : ℝ} (hij : i < j) (hc : c ≤ 1000000000 := by norm_num)
    (hi : 1 ≤ i := by decide) (hn : n ≤ 999 := by decide) :
    c * (sc p i)^n ≤ sc p j := by
  refine (mul_le_mul_of_nonneg_right (hc.trans (h.big _ hi)) (pow_nonneg (sc_pos ..).le _)).trans ?_
  rw [← pow_succ']
  exact h.absorb hij (by omega)

lemma Large.times (h : Large p) {c : ℝ} (hij : i < j) (hc : c ≤ 1000000000 := by norm_num)
    (hi : 1 ≤ i := by decide) : c * sc p i ≤ sc p j := by
  simpa only [pow_one] using h.mult (n:=1) hij hc hi

lemma Large.exp_off (h : Large p) (hij : i < j) 
    {x : ℝ} (hx : x ≤ 0) : Real.exp (x-sc p j) ≤ 1 / (sc p i)^2 := by
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, ← one_div]
  refine (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr hx)).trans ?_
  exact one_div_le_one_div_of_le (pow_pos (sc_pos ..) _) ((h.absorb hij).trans
    (by linarith [Real.add_one_le_exp (sc p j)]))

def eps (p : ℕ) := 1 / sc p 175
def rate (p : ℕ) := 1 / (10 * sc p 175)
def loss (p : ℕ) := 1 / sc p 164
def sep (p : ℕ) := Real.exp (-sc p 10)
def K (p : ℕ) := sc p 169
def cut (p : ℕ) := sc p 190
def change (p : ℕ) := expCost (sc p 3) (rate p) (loss p)
def amount (p : ℕ) (b : ℝ) := expAmount (sc p 3) b (rate p) (loss p)

lemma eps_pos (p : ℕ) : 0 < eps p := one_div_pos.mpr (sc_pos ..)
lemma rate_pos (p : ℕ) : 0 < rate p := one_div_pos.mpr (mul_pos (by norm_num) (sc_pos ..))
lemma loss_pos (p : ℕ) : 0 < loss p := one_div_pos.mpr (sc_pos ..)
lemma sep_pos (p : ℕ) : 0 < sep p := Real.exp_pos _
lemma sep_le (p : ℕ) : sep p ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sc_pos ..).le)

lemma Large.rsmall (h : Large p) : rate p < 1/100 := by
  apply one_div_lt_one_div_of_lt (by norm_num)
  linarith [h.big 175]

lemma Large.lsmall (h : Large p) : loss p < 1/100 := by
  apply one_div_lt_one_div_of_lt (by norm_num)
  linarith [h.big 164]

lemma Large.esmall (h : Large p) : eps p ≤ 1/100 := by
  apply one_div_le_one_div_of_le (by norm_num)
  linarith [h.big 175]

lemma Large.monitor (h : Large p) :
    expMonitor (sc p 3) (rate p) (loss p) ≤ sc p 176 := by
  have hm := h.mono (i:=3) (j:=175) (by decide)
  have hl := h.mono (i:=164) (j:=175) (by decide)
  have he := sc_one p 175
  have hp := sc_pos p 3
  have hq := sc_pos p 164
  have hr := sc_pos p 175
  unfold expMonitor
  refine (div_le_div_of_nonneg_right (Real.log_le_self (by
    have := loss_pos p
    positivity)) (div_nonneg (rate_pos p).le (by norm_num))).trans ?_
  calc
    _ = 32*(sc p 3+1)^2 * sc p 164 * (20000*10*sc p 175) := by
      unfold rate loss
      field_simp
    _ ≤ 32*(sc p 175+sc p 175)^2 * sc p 175 * (20000*10*sc p 175) := by gcongr
    _ = 25600000 * (sc p 175)^4 := by ring
    _ ≤ _ := h.mult (by decide)

lemma Large.change_le (h : Large p) : change p ≤ sc p 180 := by
  have ht := sc_pos p 3
  have hu := sc_one p 176
  have hv := h.mono (i:=3) (j:=176) (by decide)
  unfold change expCost
  refine (mul_le_mul_of_nonneg_left h.monitor (by positivity)).trans ?_
  calc
    _ ≤ (10*(sc p 176)^2+sc p 176+2)*sc p 176 := by gcongr
    _ ≤ 13*(sc p 176)^3 := by
      nlinarith [(show 0 ≤ sc p 176 * (sc p 176 - 1)^2 from
        mul_nonneg (sc_pos ..).le (sq_nonneg _))]
    _ ≤ _ := h.mult (by decide)

lemma Large.amount_le (h : Large p) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ sc p 415) :
    amount p b ≤ sc p 417 := by
  let s := sc p 415
  have hs : 1 ≤ s := sc_one ..
  have hsp : 0 < s := sc_pos ..
  have ht : sc p 3 ≤ s := h.mono (by decide)
  have hm : expMonitor (sc p 3) (rate p) (loss p) ≤ s :=
    h.monitor.trans (h.mono (by decide))
  have hcost : expCost (sc p 3) (rate p) (loss p) ≤ s :=
    h.change_le.trans (h.mono (by decide))
  have hbig : b+expCost (sc p 3) (rate p) (loss p) ≤ 2*s := by linarith
  have hrate := rate_pos p
  have hr : 1 / rate p ≤ 10*s := by
    rw [rate,one_div_one_div]
    exact mul_le_mul_of_nonneg_left (h.mono (by decide)) (by norm_num)
  have hlog : Real.log (10000/rate p) ≤ 100000*s := by
    apply (Real.log_le_self (by positivity)).trans
    rw [div_eq_mul_one_div]
    linarith
  have hnn : 0 ≤ expMonitor (sc p 3) (rate p) (loss p) := by
    apply div_nonneg _ (div_nonneg hrate.le (by norm_num))
    apply Real.log_nonneg
    rw [le_div_iff₀ (loss_pos p)]
    nlinarith [h.lsmall,sq_nonneg (sc p 3+1),sc_one p 3]
  have hbc : 0 ≤ b + expCost (sc p 3) (rate p) (loss p) := by
    exact add_nonneg hb (mul_nonneg (by have := sc_pos p 3; positivity) hnn)
  have hw : 4*(b + expCost (sc p 3) (rate p) (loss p))/rate p ≤ 80*s^2 := by
    rw [div_eq_mul_one_div]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hbig (by norm_num)) hr
      (by positivity) (by positivity)).trans (by apply le_of_eq; ring)
  have hlast : 0 ≤ 2 * (b + expCost (sc p 3) (rate p) (loss p)) + Real.log (10000/rate p) := by
    exact add_nonneg (by positivity) (Real.log_nonneg
      ((le_div_iff₀ hrate).2 (by linarith [h.rsmall])))
  have hr1 : 1+rate p/10000 ≤ 2 := by linarith [h.rsmall]
  have ht0 := sc_pos p 3
  unfold amount expAmount
  dsimp only
  calc
    _ ≤ s + s + 2*(2*(80*s^2)+s^2*s)+(80*s^2)*(2*(2*s)+100000*s)+1 := by gcongr
    _ ≤ 10000000*s^3 := by
      have h' : s^2 ≤ s^3 := pow_le_pow_right₀ hs (by decide)
      have h'' : s ≤ s^2 := by nlinarith
      linarith
    _ ≤ _ := h.mult (i:=415) (by decide)

lemma Large.retain_cut (h : Large p) {x : ℝ} (hx : x ≤ sc p 3) :
    8*x/K p ≤ loss p := by
  rw [K,loss,div_le_div_iff₀ (sc_pos ..) (sc_pos ..), one_mul]
  calc
    _ ≤ 8*sc p 164*sc p 164 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hx.trans (h.mono (by decide))) (by norm_num)) (sc_pos ..).le
    _ = 8*(sc p 164)^2 := by ring
    _ ≤ _ := h.mult (by decide)

lemma Large.prob_log (h : Large p) {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1)
    (hp : Real.exp (-(sc p 640 * Real.exp (sc p 10))) ≤ w) :
    Real.log (2+Real.log (1/w)) ≤ sc p 499 := by
  have h1 : Real.log (1/w) ≤ sc p 640 * Real.exp (sc p 10) := by
    rw [one_div, Real.log_inv, neg_le]
    exact Real.le_log_iff_exp_le hw |>.2 hp
  have h0 : 0 ≤ Real.log (1/w) := Real.log_nonneg ((le_div_iff₀ hw).2 (by linarith))
  have h2 : 1 ≤ sc p 640 * Real.exp (sc p 10) :=
    one_le_mul_of_one_le_of_one_le (sc_one ..) (Real.one_le_exp (sc_pos ..).le)
  have h3 : 0 < 2+Real.log (1/w) := by linarith
  refine (Real.log_le_log h3 (show _ ≤ 3 * (sc p 640 * Real.exp (sc p 10)) by linarith)).trans ?_
  rw [Real.log_mul (by norm_num) (mul_pos (sc_pos ..) (Real.exp_pos _)).ne',
    Real.log_mul (sc_pos ..).ne' (Real.exp_pos _).ne', Real.log_exp]
  have hl : Real.log (sc p 640) ≤ sc p 11 :=
    (sc_log_le p 640).trans ((pow_le_pow_left₀ (by positivity)
      (le_sc h.one (i:=10) (by decide)) 640).trans (h.absorb (by decide)))
  have ht : 3 * sc p 11 ≤ sc p 499 := h.times (by decide)
  linarith [h.big 11,h.mono (i:=10) (j:=11) (by decide),
    Real.log_le_self (by norm_num : (0:ℝ) ≤ 3)]

lemma Large.index_budget (h : Large p) {n : ℕ} (hn : 610 ≤ n) :
    (4 * sc p 600 + 20) / sc p n ≤ rate p := by
  rw [rate,div_le_div_iff₀ (sc_pos ..) (mul_pos (by norm_num) (sc_pos ..)),one_mul]
  have h1 := sc_one p 600
  calc
    _ ≤ (24*sc p 600) * (10 * sc p 600) := by
      have hp := sc_pos p 175
      gcongr
      · linarith
      · exact h.mono (by decide)
    _ = 240 * sc p 600 ^ 2 := by ring
    _ ≤ _ := h.mult (by omega)

lemma Large.shift_budget (h : Large p) {u v : ℕ} (hu : 1 ≤ u) (hv : u < v)
    (hw : 175 ≤ u) : 2 * (sc p u / sc p v) ≤ rate p := by
  rw [rate,← mul_div_assoc,div_le_div_iff₀ (sc_pos ..)
    (mul_pos (by norm_num) (sc_pos ..)),one_mul]
  have h0 := sc_pos p u
  calc
    _ ≤ 2*sc p u*(10*sc p u) := by gcongr; exact h.mono hw
    _ = 20 * sc p u ^ 2 := by ring
    _ ≤ _ := h.mult hv (by norm_num) hu

lemma Large.exp_rate (h : Large p) {x : ℝ} (hx : x ≤ rate p) :
    Real.exp x ≤ 1 + 2 * rate p := by
  have hp := rate_pos p
  have hr := h.rsmall
  refine (Real.exp_le_exp.mpr hx).trans ?_
  have he := Real.abs_exp_sub_one_sub_id_le
    (show |rate p| ≤ 1 by rw [abs_of_pos hp];linarith)
  nlinarith [(abs_le.mp he).2]

lemma Large.self_rate (h : Large p) {x : ℝ} (hx : x ≤ rate p) :
    (1 + rate p) * Real.exp x ≤ 1 + eps p := by
  have hp := rate_pos p
  have he : eps p = 10 * rate p := by unfold eps rate; have := sc_pos p 175; field_simp
  rw [he]
  refine (mul_le_mul_of_nonneg_left (h.exp_rate hx) (by positivity)).trans ?_
  nlinarith [h.rsmall]

lemma Large.pair_rate (h : Large p) {x y c : ℝ} (hx : x ≤ rate p) (hy : y ≤ rate p)
    (hc : c ≤ 4) : c * Real.exp x * Real.exp y ≤ 10 := by
  have hx' : Real.exp x ≤ 3/2 := by linarith [h.exp_rate hx,h.rsmall]
  have hy' : Real.exp y ≤ 3/2 := by linarith [h.exp_rate hy,h.rsmall]
  exact (mul_le_mul (mul_le_mul hc hx' (Real.exp_pos _).le (by norm_num)) hy'
    (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

lemma Large.deficit (h : Large p) {n : ℕ} (hn : 610 ≤ n) {a : ℝ} (ha : a ≤ 1) :
    a / sc p n ≤ rate p / 1000 := by
  rw [rate,div_div,div_le_div_iff₀ (sc_pos ..)
    (mul_pos (mul_pos (by norm_num) (sc_pos ..)) (by norm_num))]
  have h0 := sc_pos p 175
  calc
    _ ≤ 1 * (10 * sc p 175 * 1000) := by gcongr
    _ = 10000 * sc p 175 := by ring
    _ ≤ _ := by rw [one_mul]; exact h.times (by omega)

lemma Large.amount_div (h : Large p) {n : ℕ} (hn : 610 ≤ n) {b : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ sc p 415) {a : ℝ} (ha : 0 < a) :
    amount p b / (a/sc p n) ≤ sc p (n+1) / a := by
  rw [div_div_eq_mul_div]
  apply div_le_div_of_nonneg_right _ ha.le
  refine (mul_le_mul_of_nonneg_right
    ((h.amount_le hb hb').trans (h.mono (j:=n) (by omega))) (sc_pos ..).le).trans ?_
  rw [← sq]
  exact h.absorb (by omega)

def meet (p : ℕ) := Real.exp (-(sc p 640 * Real.exp (sc p 10)))

lemma Large.amount_min (h : Large p) {n : ℕ} (hn : 610 ≤ n) (hn' : n ≤ 630) {b : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ sc p 415) :
    meet p ≤ Real.exp (-(amount p b / (sep p / sc p n))) := by
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  refine (h.amount_div hn hb hb' (sep_pos p)).trans ?_
  rw [sep, Real.exp_neg, div_inv_eq_mul]
  exact mul_le_mul_of_nonneg_right (h.mono (by omega)) (Real.exp_pos _).le

end R3.Star

end

/-! The accepted-path entropy summation from Sections 5 and 7 of
Hexagon 2612.02598v2. A pointwise logarithmic bound restores missing mass. -/

noncomputable section
open scoped Classical
open Finset
namespace R3

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

private lemma restore_log {a p q u : ℝ}
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hpq : q ≤ p) (hu : 0 < u) :
    q * Real.log (p/a) ≤ p * Real.log (p/a) + u*a + (p-q)/u := by
  have hp : 0 ≤ p := hq.trans hpq
  have hc := sub_nonneg.mpr hpq
  rcases hp.eq_or_lt with he | hp
  · subst p
    have : q = 0 := le_antisymm hpq hq
    simp [this, mul_nonneg hu.le ha]
  rcases ha.eq_or_lt with he | ha
  · subst a
    simpa using div_nonneg hc hu.le
  have hlog : -Real.log (p/a) ≤ u*a/p + 1/u := by
    have e1 := Real.log_le_sub_one_of_pos (show 0 < u*a/p by positivity)
    have e2 := Real.log_le_sub_one_of_pos (show 0 < 1/u by positivity)
    rw [Real.log_div (by positivity) hp.ne', Real.log_mul hu.ne' ha.ne'] at e1
    rw [Real.log_div one_ne_zero hu.ne', Real.log_one] at e2
    rw [Real.log_div hp.ne' ha.ne']
    linarith
  have hi : (p-q)*(-Real.log (p/a)) ≤ u*a + (p-q)/u := by
    refine (mul_le_mul_of_nonneg_left hlog hc).trans ?_
    rw [mul_add, ← mul_div_assoc, ← mul_div_assoc, mul_one]
    apply add_le_add_left
    rw [div_le_iff₀ hp]
    nlinarith [mul_nonneg hq (mul_nonneg hu.le ha.le)]
  linarith

theorem path_entropy_sum {P : Prob (I → V)} {A : (I → V) → ℝ}
    (B : PathBundle I V) (u : B.Ω → (I → V) → ℝ) (r : B.Ω → ℝ)
    {ζ : ℝ} (hz : 0 ≤ ζ) (ha : ∀ x, 0 ≤ A x)
    (_hu : ∀ z, Mask (u z)) (hs : ∀ x, ∑ z, u z x ≤ 1)
    (hd : ∀ z x, B.w z * (B.Q z).w x ≤ u z x * P.w x)
    (hr : ∀ z, r z ≤ (B.Q z).avg (fun x => Real.log (P.w x / A x)) +
      (∑ x, A x * u z x)/B.w z - 1 + ζ) :
    ∑ z, B.w z * r z ≤
      (∑ x, B.xi x * Real.log (P.w x / A x)) + (∑ x, A x) - B.wsum + ζ := by
  have hxi : ∀ x, B.xi x ≤ P.w x := PathBundle.xi_le_of hs hd
  have hm := PathBundle.wsum_le_of hxi
  let f := fun x => Real.log (P.w x / A x)
  have hw : ∑ z, (∑ x, A x * u z x) ≤ ∑ x, A x := by
    rw [sum_comm]
    exact sum_le_sum fun x _ => by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (ha x) (hs x)
  calc
    _ ≤ ∑ z, (B.w z * (B.Q z).avg f + (∑ x, A x * u z x) - B.w z + B.w z * ζ) := by
      refine sum_le_sum fun z _ => (mul_le_mul_of_nonneg_left (hr z) (B.pos z).le).trans_eq ?_
      rw [mul_add, mul_sub, mul_add, mul_one, mul_div_cancel₀ _ (B.pos z).ne']
    _ = (∑ x, B.xi x * f x) + (∑ z, ∑ x, A x * u z x) - B.wsum + B.wsum * ζ := by
      rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, B.xi_test, ← sum_mul]
      rfl
    _ ≤ _ := by
      exact add_le_add (sub_le_sub (add_le_add_right hw _) le_rfl) (mul_le_of_le_one_left hz hm)


theorem path_entropy_restore {P : Prob (I → V)} {A : (I → V) → ℝ}
    (B : PathBundle I V) (u : B.Ω → (I → V) → ℝ) (r : B.Ω → ℝ)
    {ζ χ : ℝ} (hz : 0 ≤ ζ) (hz' : ζ ≤ 1/10) (hc : 0 < χ)
    (ha : ∀ x, 0 ≤ A x) (hm : ∑ x, A x ≤ 1+ζ) (hw : 1-4*χ ≤ B.wsum)
    (_hu : ∀ z, Mask (u z)) (hs : ∀ x, ∑ z, u z x ≤ 1)
    (hd : ∀ z x, B.w z * (B.Q z).w x ≤ u z x * P.w x)
    (hr : ∀ z, r z ≤ (B.Q z).avg (fun x => Real.log (P.w x / A x)) +
      (∑ x, A x * u z x)/B.w z - 1 + ζ) :
    ∑ z, B.w z * r z ≤ P.avg (fun x => Real.log (P.w x / A x)) +
      6*Real.sqrt χ + 4*χ + 3*ζ := by
  let t := Real.sqrt χ
  have ht : 0 < t := Real.sqrt_pos.mpr hc
  have ht2 : t^2 = χ := Real.sq_sqrt hc.le
  have hxi : ∀ x, B.xi x ≤ P.w x := PathBundle.xi_le_of hs hd
  have hrest : (∑ x, B.xi x * Real.log (P.w x / A x)) ≤
      P.avg (fun x => Real.log (P.w x / A x)) + 6*t := by
    refine le_trans (sum_le_sum (s := univ)
      (fun x _ => restore_log (ha x) (B.xi_nonneg x) (hxi x) ht)) ?_
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_div,
      sum_sub_distrib, P.total, B.xi_total]
    have ht' : (1 - B.wsum) / t ≤ 4 * t := by
      rw [div_le_iff₀ ht]
      nlinarith
    unfold Prob.avg
    nlinarith [mul_le_mul_of_nonneg_left hm ht.le]
  apply (path_entropy_sum B u r hz ha _hu hs hd hr).trans
  change _ ≤ _ + 6 * t + 4 * χ + 3 * ζ
  linarith


end R3

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer

open Exposure

private lemma clip_replace {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
    (π : I → Prob V) {i j : I} (hij : i ≠ j)
    {f : (I → V) → ℝ} (hf : Depends {i,j} f) :
    (Prob.pi π).avg f =
    (π i).avg (fun x => (π j).avg fun y => f (fun k => if k = i then x else y)) := by
  have he (x : I → V) : f x = f (fun k => if k = i then x i else x j) := by
    apply hf
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl|rfl <;> simp [Ne.symm hij]
  have he' (x y : I → V) : f (splice {i} x y) =
      f (fun k => if k = i then x i else y j) := by
    simpa only [splice, mem_singleton, ite_true, ite_eq_right (Ne.symm hij)]
      using he (splice {i} x y)
  rw [← Prob.avg_pi_splice π {i}]
  simp only [he']
  rw [Prob.avg_pi_apply π i (fun x => (Prob.pi π).avg fun y =>
    f (fun k => if k = i then x else y j))]
  congr 1
  funext x
  exact Prob.avg_pi_apply π j (fun y => f (fun k => if k = i then x else y))

theorem clip_power {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    {π ν : I → Prob V} {K U : Fac I V} {i j : I} (hij : i ≠ j)
    {e : Finset I} (he : e = {i,j}) (hk : Depends e (K e)) (hu : Depends e (U e))
    (hn : ∀ x, 0 ≤ K e x) (hbase : π i = ν i) (G : V → Prop) (R : ℝ)
    (hr : 0 ≤ R) (hshift : ∀ x, G x → (π j).w x ≤ Real.exp R * (ν j).w x)
    (hl : ∀ x, U e x ≤ if G (x j) then K e x else 0)
    {d a : I → ℝ} {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 2)
    (hd : ∀ v ∈ e, 0 ≤ d v ∧ d v ≤ 1/2 ∧ d v ≤ a v)
    (hsmall : d j * R ≤ 1/2) (h : RectPower ν K e d c) :
    RectPower π U e a 4 := by
  subst e
  have hi := hd i (by simp)
  have hj := hd j (by simp)
  have hc4 : c * Real.exp (d j * R) ≤ 4 := by
    have hex : Real.exp (d j * R) ≤ 2 := by
      apply (Real.exp_le_exp.mpr hsmall).trans
      apply (Real.exp_bound_div_one_sub_of_interval ((mul_nonneg hj.1 hr).trans hsmall)
        (by norm_num)).trans
      norm_num
    exact (mul_le_mul hc' hex (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have cmp (l : I) (hl' : l ∈ ({i,j} : Finset I)) (A : V → Prop) :
      (π l).mass A ^ (1-d l) ≤ (π l).mass A ^ (1-a l) := by
    rcases ((π l).mass_nonneg A).eq_or_lt with h0|h0
    · rw [← h0, Real.zero_rpow (by linarith [(hd l hl').2.1] : 1-d l ≠ 0)]
      exact Real.rpow_nonneg le_rfl _
    exact Real.rpow_le_rpow_of_exponent_ge h0 ((π l).mass_le_one A)
      (by linarith [(hd l hl').2.2])
  have ho (A B : V → Prop) :
      (Prob.pi π).avg (fun x => if A (x i) ∧ B (x j) then U {i,j} x else 0) ≤
        4 * (π i).mass A ^ (1-a i) * (π j).mass B ^ (1-a j) := by
    let F := restrictRatio (ν j) (π j) R (fun y => B y ∧ G y)
    have mF : Mask F := by
      intro y
      unfold F restrictRatio
      split
      · next hy =>
          have hp := (π j).nn y
          have hn' := (ν j).nn y
          refine ⟨by positivity, div_le_one_of_le₀ ?_ (Real.exp_pos _).le⟩
          exact div_le_of_le_mul₀ hn' (Real.exp_pos _).le (hshift y hy.2)
      norm_num
    have key (y : V) : (ν j).w y * F y * Real.exp R =
        if B y ∧ G y then (π j).w y else 0 := by
      unfold F restrictRatio
      split
      · next hbg =>
          rcases ((ν j).nn y).eq_or_lt with h0|h0
          · have hq := hshift y hbg.2
            rw [← h0, mul_zero] at hq
            simp [← h0, le_antisymm hq ((π j).nn y)]
          field_simp
      simp
    have mf : (ν j).avg F ≤ (π j).mass B / Real.exp R := by
      rw [le_div_iff₀ (Real.exp_pos _)]
      unfold Prob.avg Prob.mass
      rw [sum_mul]
      apply sum_le_sum
      intro y _
      rw [key]
      by_cases hB : B y <;> by_cases hG : G y <;> simp [hB,hG, (π j).nn y]
    let g (x : I → V) := if A (x i) then K {i,j} x else 0
    have hg : Depends {i,j} (fun x => g x * F (x j)) := by
      intro x y hxy
      dsimp only [g]
      rw [hxy i (by simp), hxy j (by simp), hk x y hxy]
    have hq := mask_lift (Prob.pi ν) (ν j) (fun x => x j) g
      (c := c * (ν i).mass A ^ (1-d i)) (d := 1-d j) (r := 0)
      (mul_nonneg hc (Real.rpow_nonneg ((ν i).mass_nonneg _) _))
      (by linarith) (by linarith)
      (fun D => by simpa only [g, ← ite_and, and_comm, add_zero] using h i j hij rfl A D)
      F mF
    rw [add_zero, ← hbase] at hq
    have hp := Real.rpow_nonneg ((π i).mass_nonneg A) (1-d i)
    have hp' := Real.rpow_nonneg ((π i).mass_nonneg A) (1-a i)
    have hq' := Real.rpow_nonneg ((π j).mass_nonneg B) (1-d j)
    calc
      _ ≤ (Prob.pi ν).avg (fun x => g x * F (x j)) * Real.exp R := by
        rw [clip_replace π hij (pair_test A B hu), clip_replace ν hij hg,
          ← hbase, ← Prob.avg_mul]
        apply Prob.avg_mono
        intro x
        rw [← Prob.avg_mul]
        apply sum_le_sum
        intro y _
        let z : I → V := fun k => if k = i then x else y
        have hz : z j = y := ite_eq_right (Ne.symm hij)
        change (π j).w y * (if A (z i) ∧ B (z j) then U {i,j} z else 0) ≤
          (ν j).w y * (g z * F (z j) * Real.exp R)
        rw [hz, mul_assoc (g z), mul_left_comm _ (g z), ← mul_assoc ((ν j).w y), key, mul_comm (g z)]
        have hh := hl z
        rw [hz] at hh
        by_cases ha : A (z i) <;> by_cases hb : B y <;> by_cases hG : G y <;>
          simp [g,ha,hb,hG] at hh ⊢ <;>
          first | exact mul_le_mul_of_nonneg_left hh ((π j).nn _) | exact mul_nonpos_of_nonneg_of_nonpos ((π j).nn _) hh
      _ ≤ c * (π i).mass A ^ (1-d i) * ((π j).mass B / Real.exp R) ^ (1-d j) *
            Real.exp R :=
        mul_le_mul_of_nonneg_right (hq.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ((ν j).avg_nonneg (fun x => (mF x).1)) mf (by linarith))
          (mul_nonneg hc hp))) (Real.exp_pos _).le
      _ = c * Real.exp (d j * R) * (π i).mass A ^ (1-d i) * (π j).mass B ^ (1-d j) := by
        simpa using rescale ((π i).mass_nonneg A) ((π j).mass_nonneg B) 0 R (d i) (d j) c
      _ ≤ _ := mul_le_mul (mul_le_mul hc4 (cmp i (by simp) A) hp (by norm_num))
        (cmp j (by simp) B) hq' (by positivity)
  intro u v huv he A B
  have hu' : u = i ∨ u = j := by
    have hm : u ∈ ({i,j} : Finset I) := he.symm ▸ (by simp : u ∈ ({u,v} : Finset I))
    simpa using hm
  have hv' : v = i ∨ v = j := by
    have hm : v ∈ ({i,j} : Finset I) := he.symm ▸ (by simp : v ∈ ({u,v} : Finset I))
    simpa using hm
  rcases hu' with rfl|rfl <;> rcases hv' with rfl|rfl
  · contradiction
  · exact ho A B
  · simpa only [and_comm, mul_right_comm (4 : ℝ)] using ho B A
  contradiction

end R3.Transfer

end

/-! The same pair experiment is used twice, with different deficits. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Star
open Params

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p i j n : ℕ} {χ b : ℝ}
variable {a : I → ℝ} {π : I → Prob V} {P Q : Prob (I → V)}
variable {E : Finset (Finset I)} {e : Finset I} {S₀ S : Finset I}
variable {H : I → (I → V) → ℝ} {B : PathBundle I V}

def valid (p : ℕ) (a : I → ℝ) := ∀ i, sep p ≤ a i ∧ a i ≤ 1

omit [Fintype I] [DecidableEq I] in
lemma valid.pos (h : valid p a) (i : I) : 0 < a i :=
  (sep_pos p).trans_le (h i).1

lemma to_kernel (P : Prob (I → V)) : starKernel P = kernel P := by
  funext e x
  rw [starKernel,kernel,Prob.within_pi]

lemma kernel_pos {x : I → V} (hx : 0 < Q.w x) (e : Finset I) :
    0 < starKernel Q e x := by
  rw [starKernel,Prob.within_pi]
  exact div_pos (Q.within_pos _ hx) (prod_pos fun i _ => hx.trans_le (Q.marg_ge i x))

lemma kernel_bound {L : ℝ} (h : Q.dom L (Prob.pi Q.marg)) (E : Finset (Finset I)) :
    BoundedFac (starKernel Q) E L := by
  intro e _
  constructor
  · intro x y hxy
    have hh (R : Prob (I → V)) : R.within e x = R.within e y := by
      unfold Prob.within
      congr 1
      funext z
      exact propext ⟨fun h i hi => (h i hi).trans (hxy i hi),fun h i hi =>
        (h i hi).trans (hxy i hi).symm⟩
    rw [starKernel,starKernel,hh,hh (Prob.pi Q.marg)]
  intro x
  unfold starKernel
  have h₀ (R : Prob (I → V)) : 0 ≤ R.within e x := R.mass_nonneg _
  refine ⟨div_nonneg (h₀ _) (h₀ _), ?_⟩
  rcases (h₀ (Prob.pi Q.marg)).eq_or_lt with he | he
  · rw [← he,div_zero]
    exact (Real.exp_pos _).le
  rw [div_le_iff₀ he]
  unfold Prob.within Prob.mass
  rw [← Prob.avg_const_mul]
  unfold Prob.avg
  refine sum_le_sum fun y _ => ?_
  dsimp only
  split
  · simpa only [mul_one,one_mul,mul_comm] using h y
  · simp

lemma power_to_test (hp : Large p) (hn : 610 ≤ n)
    (ha : valid p a) (he : e.card = 2)
    (hq : PairPower Q e (fun i => a i / sc p n) (1+rate p)) :
    KU Q.marg (starKernel Q) e (1+eps p) (sc p 600) := by
  have hr := rate_pos p
  have hs := hp.rsmall
  have hb := sc_pos p n
  have hv : ∀ i, 0 ≤ a i / sc p n ∧ a i / sc p n ≤ 1/2 :=
    fun i => ⟨div_nonneg (ha.pos i).le hb.le, (hp.deficit hn (ha i).2).trans (by linarith)⟩
  refine power_to_ku he (by positivity) (by linarith) (sc_one ..) (fun i _ => hv i) ?_
    (pair_to_rect he hq (fun _ => rfl))
  apply hp.self_rate
  have hj : (∑ i ∈ e, a i / sc p n) ≤ 2 / sc p n := by
    calc
      _ ≤ ∑ _i ∈ e, 1/sc p n := sum_le_sum fun i _ =>
        div_le_div_of_nonneg_right (ha i).2 hb.le
      _ = _ := by rw [sum_const,nsmul_eq_mul,he];push_cast;ring
  have hm := sc_pos p 600
  refine (mul_le_mul_of_nonneg_right hj (by positivity)).trans ?_
  convert hp.index_budget hn using 1
  ring

structure Step (p n : ℕ) (a : I → ℝ) (π : I → Prob V)
    (P : Prob (I → V)) (E : Finset (Finset I)) (S₀ S : Finset I)
    (H : I → (I → V) → ℝ) (b : ℝ) (B : PathBundle I V) : Prop where
  masks : B.Masks E
  lower : 1-2*loss p ≤ B.wsum
  exactLaw : ∀ z x, B.w z * (B.Q z).w x = B.lik E z x * P.w x
  fixed : ∀ z i, i ∉ S₀ → B.single z i = (fun _ => 1) ∧ (B.Q z).marg i = π i
  prob : ∀ z, meet p ≤ B.w z
  marginal : ∀ z i, ((B.Q z).marg i).dom (sc p (n+1) / a i) (π i)
  power : ∀ z, ∀ e ∈ E, PairPower (B.Q z) e (fun i => a i / sc p n) (1+rate p)
  cap : ∀ z, (B.Q z).dom (b+sc p 180) (Prob.pi (B.Q z).marg)
  lift : ∀ z (x : I → V) (g : ℝ), 0 ≤ g → P.w x ≤ (Prob.pi π).w x * g →
    (B.Q z).w x ≤ Real.exp (sc p 180) * (Prob.pi (B.Q z).marg).w x * g
  cuts : ∀ z, ∀ v ∈ S, ∃ U : (I → V) → ℝ, Depends (univ.erase v) U ∧
      (Prob.pi (B.Q z).marg).avg U ≤ K p ∧ ∀ x, 0 ≤ U x ∧
        (B.Q z).w x ≤ Real.exp (cut p+change p) * H v x *
          (Prob.pi (B.Q z).marg).w x * U x

namespace Step
variable (s : Step p n a π P E S₀ S H b B)
include s

lemma dom : B.Dom P E := fun z x => (s.exactLaw z x).le

lemma prob_le (z : B.Ω) : B.w z ≤ 1 :=
  (B.w_le z).trans (s.dom.wsum_le s.masks)

lemma ku (hp : Large p) (hn : 610 ≤ n) (ha : valid p a)
    (z : B.Ω) (he : e ∈ E) (he' : e.card = 2) :
    KU (B.Q z).marg (starKernel (B.Q z)) e (1+eps p) (sc p 600) :=
  power_to_test hp hn ha he' (s.power z e he)

end Step


def Engine (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] : Prop :=
  ∀ {π : I → Prob V} {P : Prob (I → V)} {E : Finset (Finset I)}
    {S₀ S : Finset I} {H W : I → (I → V) → ℝ} {d : I → ℝ} {t b c ρ τ δ K : ℝ},
    ExpInput π P E S₀ S H W d t b c ρ τ δ K →
    ∃ B : PathBundle I V, ExpOutput π P E S₀ S H d t b c ρ τ δ K B

lemma run_step (go : Engine I V) (hp : Large p) (ha : valid p a)
    (hs : Fintype.card I ≤ scN p 3) (hn : 610 ≤ n) (hn' : n ≤ 630) (hb : 1 ≤ b)
    (hb' : b ≤ sc p 415) (he : ∀ e ∈ E, e.card = 2 ∧ e ⊆ S₀)
    (hcap : P.dom b (Prob.pi π))
    (htilt : ∃ f : (I → V) → ℝ, Depends S₀ f ∧ ∀ x, P.w x = (Prob.pi π).w x * f x)
    {W : I → (I → V) → ℝ}
    (hw : ∀ v ∈ S, Depends (univ.erase v) (W v) ∧ (Prob.pi π).avg (W v) ≤ 8 ∧
      ∀ x, 0 ≤ H v x ∧ 0 ≤ W v x ∧
        P.w x ≤ Real.exp (cut p) * H v x * (Prob.pi π).w x * W v x) :
    ∃ B, Step p n a π P E S₀ S H b B := by
  have hs' : (Fintype.card I:ℝ) ≤ sc p 3 := by unfold sc;exact_mod_cast hs
  have h0 := sc_pos p n
  have hi : ExpInput π P E S₀ S H W (fun i => a i / sc p n)
      (sc p 3) b (cut p) (rate p) (loss p) (sep p / sc p n) (K p) :=
    ⟨sc_one .., hs', hb, rate_pos _, hp.rsmall, loss_pos _, hp.lsmall,
     div_pos (sep_pos p) h0, (div_le_one h0).2 ((sep_le _).trans (sc_one ..)),
     fun i => ⟨div_le_div_of_nonneg_right (ha i).1 h0.le,hp.deficit hn (ha i).2⟩,
     sc_one ..,he,hcap,htilt,hw⟩
  obtain ⟨B,h⟩ := go hi
  have hb₀ := zero_le_one.trans hb
  refine ⟨B,h.masks,?_,h.exactLaw,h.fixed,?_,?_,h.power,?_,?_,h.cuts⟩
  · refine le_trans ?_ h.lower
    have hS : (S.card:ℝ) ≤ sc p 3 :=
      (Nat.cast_le.mpr (card_le_univ S)).trans hs'
    linarith only [hp.retain_cut hS]
  · exact fun z => (hp.amount_min hn hn' hb₀ hb').trans (h.prob z)
  · intro z i x
    exact (h.marginal z i x).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (hp.amount_div hn hb₀ hb' (ha.pos i))) ((π i).nn x))
  · intro z x
    exact (h.cap z x).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (add_le_add_right hp.change_le b)) (Prob.nn _ x))
  · intro z x g hg hpx
    rcases ((B.Q z).nn x).eq_or_lt with heq|hx
    · rw [← heq]
      exact mul_nonneg (mul_nonneg (Real.exp_pos ..).le (Prob.nn _ _)) hg
    have hP : 0 < P.w x := by
      have hpos := (mul_pos (B.pos z) hx).trans_eq (h.exactLaw z x)
      exact pos_of_mul_pos_right hpos ((h.masks.lik_mask z) x).1
    have hπ := pos_of_mul_pos_right (hP.trans_le (hcap x)) (Real.exp_pos _).le
    apply (mul_le_mul_iff_left₀ hπ).mp
    refine (h.transfer z x).trans ?_
    calc
      _ ≤ Real.exp (sc p 180) * ((Prob.pi π).w x * g) * (Prob.pi (B.Q z).marg).w x :=
        mul_le_mul_of_nonneg_right (mul_le_mul (Real.exp_le_exp.mpr hp.change_le) hpx
          (P.nn _) (Real.exp_pos _).le) (Prob.nn ..)
      _ = _ := by ring

lemma full_tilt {b : ℝ} (h : P.dom b (Prob.pi π)) :
    ∃ f : (I → V) → ℝ, Depends univ f ∧ ∀ x, P.w x = (Prob.pi π).w x * f x := by
  refine ⟨fun x => P.w x / (Prob.pi π).w x, fun x y he => ?_, ?_⟩
  · rw [show x = y from funext fun i => he i (mem_univ i)]
  · intro x
    rcases eq_or_ne (Prob.pi π |>.w x) 0 with hx|hx
    · simpa [hx] using le_antisymm (show P.w x ≤ 0 by simpa [hx] using h x) (P.nn x)
    · exact (mul_div_cancel₀ (P.w x) hx).symm

end R3.Star

end

/-! Upper tests on the old graph and on the masks used in a separating cut. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Star
open Params

variable {p m u : ℕ}
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {ν π : I → Prob V} {Q : Prob (I → V)}
variable {E : Finset (Finset I)} {e : Finset I} {K' : Fac I V}

omit [DecidableEq I] in
lemma Large.card (hp : Large p) (hs : Fintype.card I ≤ scN p 3)
    (he : ∀ e ∈ E, e.card = 2) : (E.card : ℝ) ≤ sc p 4 := by
  have hh : E ⊆ pairs univ :=
    fun e h => mem_powersetCard.mpr ⟨subset_univ _,he e h⟩
  have ht : E.card ≤ (Fintype.card I)^2 := by
    refine (card_le_card hh).trans ?_
    rw [pairs,card_powersetCard,card_univ]
    exact Nat.choose_le_pow ..
  refine le_trans ?_ (hp.absorb (i:=3) (n:=2) (by decide))
  unfold sc
  exact_mod_cast ht.trans (Nat.pow_le_pow_left hs _)

omit [Fintype I] [Fintype V] [DecidableEq I] in
lemma nonneg_prod {L : ℝ} (hb : BoundedFac K' E L) (x : I → V) :
    0 ≤ mulF K' E x := prod_nonneg fun e he => (hb e he).2 x |>.1

omit [Fintype I] [Fintype V] [DecidableEq I] in
lemma upper_prod {L : ℝ} (hb : BoundedFac K' E L) (x : I → V) :
    mulF K' E x ≤ Real.exp (E.card*L) := by
  refine (Finset.prod_le_prod₀ (s:=E) (fun e he => ((hb e he).2 x).1)
    (fun e he => ((hb e he).2 x).2)).trans_eq ?_
  rw [← Real.exp_sum,sum_const,nsmul_eq_mul]

omit [Fintype I] [Fintype V] [DecidableEq I] in
lemma large_factors {L L' : ℝ} (hb : BoundedFac K' E L) (hl : L ≤ L') :
    BoundedFac K' E L' :=
  fun e he => ⟨(hb e he).1,fun x => ⟨((hb e he).2 x).1,
    ((hb e he).2 x).2.trans (Real.exp_le_exp.mpr hl)⟩⟩

lemma ku_up {l l' h h' : ℝ} (hku : KU π K' e l h) (hl : l ≤ l') (hh : h' ≤ h) :
    KU π K' e l' h' := by
  intro f hf
  exact (hku f hf).trans (add_le_add (mul_le_mul_of_nonneg_right hl (prod_nonneg fun i hi =>
    (π i).avg_nonneg fun v => (hf i hi v).1)) (Real.exp_le_exp.mpr (neg_le_neg hh)))

lemma ku_shift {a : I → ℝ} {c : ℝ} (hp : Large p)
    (hm : 610 ≤ m) (hu : 175 ≤ u) (hum : u < m)
    (ha : valid p a) (hc : 0 ≤ c) (hc' : c ≤ 4)
    (he : e.card = 2) (hd : Depends e (K' e))
    (hs : ∀ i ∈ e, (ν i).dom (sc p u/a i) (π i))
    (h : RectPower π K' e (fun i => a i/sc p m) c) :
    KU ν K' e 10 (sc p 500) := by
  have hx := sc_pos p m
  have hv (i : I) (_hi : i ∈ e) : 0 ≤ a i/sc p m ∧ a i/sc p m ≤ 1/2 :=
    ⟨div_nonneg (ha.pos i).le hx.le,(hp.deficit hm (ha i).2).trans
      (by linarith [hp.rsmall])⟩
  have h1 : (∑ i ∈ e, (a i/sc p m)*(sc p u/a i)) ≤ rate p := by
    calc
      _ = ∑ _i ∈ e, sc p u/sc p m := sum_congr rfl fun i _ => by
        have := ha.pos i
        field_simp
      _ = 2 * (sc p u/sc p m) := by rw [sum_const,nsmul_eq_mul,he];norm_num
      _ ≤ _ := hp.shift_budget (by omega) hum hu
  have h2 : (∑ i ∈ e, a i/sc p m)*(2*sc p 500+10) ≤ rate p := by
    have hs' : (∑ i ∈ e, a i/sc p m) ≤ 2/sc p m := by
      refine le_trans (b:=∑ _i ∈ e, 1/sc p m)
        (sum_le_sum fun i _ => div_le_div_of_nonneg_right (ha i).2 hx.le) ?_
      rw [sum_const,nsmul_eq_mul,he]
      push_cast
      exact le_of_eq (by ring)
    have h0 := sc_pos p 500
    refine (mul_le_mul hs' (show 2*sc p 500+10 ≤ 2*sc p 600+10 from by
      gcongr;exact hp.mono (by decide)) (by positivity) (by positivity)).trans ?_
    convert hp.index_budget hm using 1
    ring
  have out := power_shift he hd hc hv hs h
  have hsmall : c * Real.exp (∑ i ∈ e, (a i/sc p m)*(sc p u/a i)) ≤ 10 := by
    simpa using hp.pair_rate h1 (rate_pos p).le hc'
  exact power_to_ku he (by positivity) hsmall (sc_one ..) hv (hp.pair_rate h1 h2 hc') out

lemma Large.delete_error (hp : Large p) {d : ℝ} (_hd : 0 ≤ d) (hd' : d ≤ sc p 4) :
    d * Real.exp (d * sc p 421 - sc p 500 + sc p 430) ≤ 1/8 := by
  have he : d * sc p 421 - sc p 500 + sc p 430 ≤ 0-sc p 440 := by
    have h1 := hd'.trans (hp.mono (j:=440) (by decide))
    have h2 := hp.mono (i:=421) (j:=440) (by decide)
    have h3 := hp.mono (i:=430) (j:=440) (by decide)
    have h4 : 3 * sc p 440 ^ 2 ≤ sc p 500 := hp.mult (by decide)
    have h5 : d * sc p 421 ≤ sc p 440 ^ 2 := by
      rw [sq];exact mul_le_mul h1 h2 (sc_pos ..).le (sc_pos ..).le
    nlinarith only [h3,h4,h5,sc_one p 440]
  have ht := (Real.exp_le_exp.mpr he).trans (hp.exp_off (i:=4) (by decide) le_rfl)
  have h4 := sc_pos p 4
  refine (mul_le_mul hd' ht (Real.exp_pos _).le h4.le).trans ?_
  field_simp
  linarith [hp.big 4]

lemma mask_delete [Nonempty V] (hp : Large p) (hs : Fintype.card I ≤ scN p 3)
    (he : ∀ e ∈ E, e.card = 2) (hb : BoundedFac K' E (sc p 421))
    {l : ℝ} (hl : 1 ≤ l) (hku : ∀ e ∈ E, KU ν K' e l (sc p 500))
    (W : (I → V) → ℝ) {S : Finset I} (hd : Depends S W)
    (hn : ∀ x, 0 ≤ W x) (hw : ∀ x, W x ≤ Real.exp (sc p 430))
    (hf : ∀ e ∈ E, ¬ e ⊆ S) :
    (Prob.pi ν).avg (fun x => mulF K' E x * W x) ≤
      l^E.card * ((Prob.pi ν).avg W + 1/8) := by
  let P := Prob.pi ν
  let s := Real.exp (sc p 430)
  have sp : 0 < s := Real.exp_pos _
  have h := graph_delete ν K' E ∅ l (sc p 421) (sc p 500)
    (fun _ : Unit => S) (fun _ x => W x/s) (empty_subset _)
    he hb hl (sc_pos ..).le (fun e h => hku e (mem_sdiff.mp h).1)
    (fun _ => ⟨fun x y h => congrArg (· / s) (hd _ _ h),
      fun x => ⟨div_nonneg (hn _) sp.le,(div_le_one sp).mpr (hw x)⟩⟩)
    (fun _ e h => hf e (mem_sdiff.mp h).1)
  simp only [Fintype.prod_unique, sdiff_empty, mulF, prod_empty,one_mul] at h
  have ho (f : (I → V) → ℝ) :
      P.avg (fun x => f x * W x) = P.avg (fun x => f x * (W x/s)) * s := by
    rw [← P.avg_mul]
    congr 1
    funext x
    rw [mul_assoc,div_mul_cancel₀ _ sp.ne']
  have hw' : P.avg (fun x => W x/s) * s = P.avg W := by
    rw [← P.avg_mul]
    simp only [div_mul_cancel₀ _ sp.ne']
  have hv : 0 ≤ l := zero_le_one.trans hl
  rw [ho]
  refine (mul_le_mul_of_nonneg_right h sp.le).trans ?_
  rw [mul_assoc,add_mul,hw',mul_assoc]
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (pow_nonneg hv _)
  unfold s
  rw [← Real.exp_add]
  exact hp.delete_error (by positivity) (hp.card hs he)


lemma Large.priced (hp : Large p) {d : ℕ} (hd : (d:ℝ) ≤ sc p 4) :
    (10:ℝ)^d * (K p + 1/8) ≤ Real.exp (sc p 172) := by
  have h1 : (d:ℝ) ≤ sc p 169 := hd.trans (hp.mono (by decide))
  refine (mul_le_mul
      (pow_le_pow_left₀ (by norm_num) (show (10:ℝ) ≤ Real.exp 10 by
        linarith [Real.add_one_le_exp 10]) d)
      (show K p + 1/8 ≤ Real.exp (sc p 169) by
        unfold K; linarith [Real.add_one_le_exp (sc p 169)])
      (by unfold K;have := sc_pos p 169;positivity)
      (by positivity)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  exact Real.exp_le_exp.mpr ((show _ ≤ 11 * sc p 169 by linarith).trans (hp.times (by decide)))

lemma Large.accurate (hp : Large p) {d : ℕ} (hd : (d:ℝ) ≤ sc p 4) :
    (1+eps p)^d * (1+1/8) ≤ 2 := by
  have he : (d:ℝ) * eps p ≤ 1/10 := by
    rw [eps,← mul_div_assoc,mul_one,div_le_div_iff₀ (sc_pos ..) (by norm_num)]
    linarith [show 10 * sc p 4 ≤ sc p 175 from hp.times (by decide)]
  have h1 := eps_pos p
  have h2 : 1+eps p ≤ Real.exp (eps p) := by linarith [Real.add_one_le_exp (eps p)]
  have h3 : Real.exp (1/10) ≤ 3/2 := by
    linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (by norm_num : |(1:ℝ)/10| ≤ 1))).2]
  have hx := pow_le_pow_left₀ (by positivity) h2 d
  rw [← Real.exp_nat_mul] at hx
  linarith [hx.trans ((Real.exp_le_exp.mpr he).trans h3)]

lemma unmasked [Nonempty V] (hp : Large p) (hs : Fintype.card I ≤ scN p 3)
    (he : ∀ e ∈ E, e.card = 2) (hb : BoundedFac K' E (sc p 421))
    {l : ℝ} (hl : 1 ≤ l) (hku : ∀ e ∈ E, KU ν K' e l (sc p 500)) :
    (Prob.pi ν).avg (mulF K' E) ≤ l^E.card * (1 + 1/8) := by
  have h := mask_delete hp hs he hb hl hku (fun _ => 1) (S:=∅)
    (fun _ _ _ => rfl) (fun _ => zero_le_one)
    (fun _ => Real.one_le_exp (sc_pos ..).le) (by
      intro e h h'
      have := he e h
      rw [subset_empty.mp h'] at this
      simp at this)
  simpa only [mul_one,Prob.avg_const] using h

lemma old_mass [Nonempty V] (hp : Large p) (hs : Fintype.card I ≤ scN p 3)
    (he : ∀ e ∈ E, e.card = 2)
    (hc : Q.dom (sc p 420) (Prob.pi Q.marg))
    (hku : ∀ e ∈ E, KU Q.marg (starKernel Q) e (1+eps p) (sc p 600)) :
    (Prob.pi Q.marg).avg (mulF (starKernel Q) E) ≤ 2 :=
  (unmasked hp hs he (large_factors (kernel_bound hc E) (hp.mono (by decide)))
    (by linarith [eps_pos p] : 1 ≤ 1+eps p)
    (fun e h => ku_up (hku e h) le_rfl (hp.mono (by decide)))).trans
      (hp.accurate (hp.card hs he))

def priceKernel (Q : Prob (I → V)) : Fac I V := fun e x => 1 + starKernel Q e x

lemma price_dom (hp : Large p) (hc : Q.dom (sc p 420) (Prob.pi Q.marg)) :
    BoundedFac (priceKernel Q) E (sc p 421) := by
  intro e he
  obtain ⟨hd,hb⟩ := kernel_bound hc E e he
  refine ⟨fun x y hxy => congrArg (1+·) (hd x y hxy),?_⟩
  intro x
  have h0 := (hb x).1
  unfold priceKernel
  refine ⟨by positivity,?_⟩
  have h1 := Real.one_le_exp (sc_pos p 420).le
  have h2 : 2 * sc p 420 ≤ sc p 421 := hp.times (by decide)
  calc
    _ ≤ Real.exp 1 * Real.exp (sc p 420) := by
      nlinarith only [(hb x).2,h1,Real.add_one_le_exp 1]
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [sc_one p 420])

lemma price_test (hp : Large p)
    (h : KU Q.marg (starKernel Q) e (1+eps p) (sc p 600)) :
    KU Q.marg (priceKernel Q) e 10 (sc p 500) := by
  intro f hf
  have hm : (Prob.pi Q.marg).avg (maskOne e f) =
      ∏ i ∈ e, (Q.marg i).avg (f i) := Prob.avg_pi_prod ..
  have h0 : 0 ≤ ∏ i ∈ e, (Q.marg i).avg (f i) :=
    prod_nonneg fun i hi => (Q.marg i).avg_nonneg fun x => (hf i hi x).1
  simp only [priceKernel,add_mul,one_mul,Prob.avg_add,hm]
  have hu := ku_up h (l':=9) (h':=sc p 500) (by linarith [hp.esmall]) (hp.mono (by decide)) f hf
  linarith only [hu,h0]

lemma priced_mass [Nonempty V] (hp : Large p) (hs : Fintype.card I ≤ scN p 3)
    (he : ∀ e ∈ E, e.card = 2)
    (hc : Q.dom (sc p 420) (Prob.pi Q.marg))
    (hku : ∀ e ∈ E, KU Q.marg (starKernel Q) e (1+eps p) (sc p 600)) :
    (Prob.pi Q.marg).avg (mulF (priceKernel Q) E) ≤ Real.exp (sc p 172) := by
  refine (unmasked hp hs he (price_dom hp hc) (by norm_num : (1:ℝ) ≤ 10)
    (fun e h => price_test hp (hku e h))).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add_left (sc_one p 169) (1/8))
    (by positivity)).trans (hp.priced (hp.card hs he))

end R3.Star

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Fitting
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {Q : Prob (I → V)} {O S : Finset I} {E : Finset (Finset I)}
  {m M : ℝ} {i j : I} {f : (I → V) → ℝ}

theorem Setup.old_link_lower (s : Setup Q O E m M)
    (hS : S ∈ roots O E) (ho : O = univ.erase i) (hi : i ∈ S)
    (hjo : j ∈ O) (hjs : j ∉ S) (he : ({i,j} : Finset I) ∈ E)
    (hf : Cap M S f) :
    (1-(m^120)⁻¹)*(independent Q).avg (fun x => kernel Q O x * f x) -
      Real.exp (-(M^17)) ≤
    (independent Q).avg (fun x => kernel Q O x * kernel Q {i,j} x * f x) := by
  have hiO : i ∉ O := by rw [ho]; exact notMem_erase _ _
  have hcard : S.card ≤ 2 := by
    rcases rt_cases hS with h|h|⟨k,h⟩|h
    · rw [h]
      simp
    · exact (hiO (h ▸ hi)).elim
    · simp [h]
    · exact (s.two h).le
  have hsmall : (O ∩ S).card ≤ 1 := by
    have hsub : O ∩ S ⊆ S.erase i := by
      intro k hk
      have h := mem_inter.mp hk
      exact mem_erase.mpr ⟨fun heq => hiO (heq ▸ h.1), h.2⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem hi] at hc
    omega
  have heq : (independent Q).avg (fun x => kernel Q O x * f x) = (independent Q).avg f := by
    rw [ker_shrink Q _ hf.1]
    exact avg_congr _ fun x hx => by rw [ker_one Q hx hsmall,one_mul]
  rw [heq]
  let T := O ∩ (({i,j}:Finset I) ∪ S)
  have ht : T ⊆ O := inter_subset_left
  have hj : j ∈ T := mem_inter.mpr ⟨hjo,mem_union_left _ (by simp)⟩
  have hb : T.card ≤ 2 := by
    have hsub : T ⊆ insert j (O ∩ S) := by
      intro k hk
      have ⟨hk₁,hk₂⟩ := mem_inter.mp hk
      rcases mem_union.mp hk₂ with hh|hh
      · rcases mem_insert.mp hh with hik|hjk
        · exact (hiO (hik ▸ hk₁)).elim
        exact mem_insert.mpr (Or.inl (mem_singleton.mp hjk))
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hk₁,hh⟩)
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
  have hx : (independent Q).avg (fun x => kernel Q O x * kernel Q {i,j} x * f x) =
      (independent Q).avg (fun x => kernel Q T x * (kernel Q {i,j} x * f x)) := by
    simp_rw [mul_assoc]
    exact ker_shrink Q O (dep_mul_union (Opt.kernel_dep Q {i,j}) hf.1)
  rw [hx]
  have hne : ¬ ({i,j}:Finset I) ⊆ S := fun hh => hjs (hh (by simp))
  by_cases hc : T.card ≤ 1
  · have ha : ({ {i,j} } : Finset (Finset I)) ⊆ E ∪ pairs O :=
      singleton_subset_iff.mpr (mem_union_left _ he)
    refine (s.rooted_cap hf ha (fun e he' => by rwa [mem_singleton.mp he'])).trans_eq ?_
    apply avg_congr
    intro x hpos
    rw [ker_one Q hpos hc,one_mul,mulF,prod_singleton]
  · have hT : T ∈ pairs O := mem_powersetCard.mpr ⟨ht,by omega⟩
    have ha : ({T,{i,j}} : Finset (Finset I)) ⊆ E ∪ pairs O :=
      Finset.insert_subset (mem_union_right _ hT) (singleton_subset_iff.mpr (mem_union_left _ he))
    have hs : ∀ e ∈ ({T,{i,j}} : Finset (Finset I)), ¬ e ⊆ S := by
      intro e he'
      rcases mem_insert.mp he' with rfl|he'
      · exact fun hh => hjs (hh hj)
      rwa [mem_singleton.mp he']
    have hdist : T ≠ {i,j} := by
      intro he'
      exact hiO (ht (by rw [he']; simp))
    refine (s.rooted_cap hf ha hs).trans_eq ?_
    apply avg_congr
    intro x _
    rw [mulF,prod_pair hdist,mul_assoc]

end R3.Fitting

end

/-! The conditional centre attached to a section of a nonnegative mask.
Here the only free variable is the centre. This is the final case of
the lower marginal estimate from §3, Hexagon 2612.02598v2. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Fitting
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

section Reweight
variable {π : Prob V} {g : V → ℝ}

def reweight (π : Prob V) (g : V → ℝ) : Prob V :=
  if h : (∀ x, 0 ≤ g x) ∧ 0 < π.avg g then
    normalized (fun x => π.w x*g x) (fun x => mul_nonneg (π.nn x) (h.1 x)) h.2
  else π

lemma rw_avg (hg : ∀ x, 0 ≤ g x) (f : V → ℝ) :
    π.avg g * (reweight π g).avg f = π.avg (fun x => g x * f x) := by
  rcases (π.avg_nonneg hg).eq_or_lt with hh|hh
  · rw [← hh,zero_mul]
    symm
    apply sum_eq_zero
    intro x _
    have hw : π.w x*g x ≤ π.avg g :=
      single_le_sum (f:=fun x => π.w x*g x)
        (fun x _ => mul_nonneg (π.nn x) (hg x)) (mem_univ x)
    rw [← mul_assoc,le_antisymm (hw.trans_eq hh.symm) (mul_nonneg (π.nn x) (hg x)),zero_mul]
  · rw [reweight,dite_eq_left (show (∀ x, 0 ≤ g x) ∧ 0 < π.avg g from ⟨hg,hh⟩)]
    change π.avg g * (∑ x, π.w x*g x/π.avg g*f x) = ∑ x, π.w x * (g x*f x)
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    change π.avg g * (π.w x*g x / π.avg g * f x) = _
    rw [← mul_assoc,mul_div_cancel₀ _ hh.ne',mul_assoc]

end Reweight

variable {Q : Prob (I → V)} {i j : I} {O S : Finset I}
  {E A : Finset (Finset I)} {m M : ℝ} {f : (I → V) → ℝ}

def sectionAt (i : I) (f : (I → V) → ℝ) (x : I → V) (w : V) :=
  f (Function.update x i w)

def total (Q : Prob (I → V)) (i : I) (f : (I → V) → ℝ) (x : I → V) :=
  (Q.marg i).avg (sectionAt i f x)

def tilt (Q : Prob (I → V)) (i : I) (f : (I → V) → ℝ) (x : I → V) :=
  reweight (Q.marg i) (sectionAt i f x)

omit [Fintype I] [Fintype V] in
lemma sec_dep (hf : Depends S f) (i : I) : Depends (S.erase i) (sectionAt i f) := by
  intro x y he
  funext w
  apply hf
  intro j hj
  by_cases h : j = i
  · simp [h]
  simp [Function.update_of_ne h,he j (mem_erase.mpr ⟨h,hj⟩)]

lemma tilt_dep (Q : Prob (I → V)) (hf : Depends S f) (i : I) :
    Depends (S.erase i) (tilt Q i f) :=
  fun x y h => congrArg (reweight _) (sec_dep hf i x y h)

lemma total_dep (Q : Prob (I → V)) (hf : Depends S f) (i : I) :
    Depends (S.erase i) (total Q i f) :=
  fun x y h => congrArg (Prob.avg _) (sec_dep hf i x y h)

lemma total_bd (Q : Prob (I → V)) (i : I) (hf : Cap M S f) (x : I → V) :
    0 ≤ total Q i f x ∧ total Q i f x ≤ Real.exp M :=
  ⟨(Q.marg i).avg_nonneg fun _ => (hf.2 _).1,(Q.marg i).avg_le fun _ => (hf.2 _).2⟩

omit [Fintype I] [Fintype V] in
lemma update_splice (x y : I → V) (i : I) :
    Function.update x i (y i) = splice {i} y x := by
  funext j
  by_cases h : j = i
  · simp [h,splice]
  simp [h,splice]

lemma tilt_change (Q : Prob (I → V)) {H : (I → V) → ℝ} (hH : Depends (univ.erase i) H)
    (hn : ∀ x, 0 ≤ f x) (g : (I → V) → ℝ) :
    (independent Q).avg (fun x => H x * f x * g x) =
      (independent Q).avg (fun x =>
        H x * total Q i f x * (tilt Q i f x).avg (sectionAt i g x)) := by
  rw [← Prob.avg_pi_splice Q.marg {i} (fun x => H x * f x * g x),Prob.avg_comm]
  apply avg_congr
  intro x _
  rw [mul_assoc,total,tilt,rw_avg (show ∀ w, 0 ≤ sectionAt i f x w from fun w => hn _)]
  rw [← Prob.avg_pi_apply Q.marg i,← Prob.avg_const_mul]
  apply avg_congr
  intro y _
  simp only [sectionAt,update_splice]
  rw [hH (splice {i} y x) x (fun j hj => by simp [splice,(mem_erase.mp hj).1]),mul_assoc]

lemma total_change (Q : Prob (I → V)) {H : (I → V) → ℝ} (hH : Depends (univ.erase i) H)
    (hn : ∀ x, 0 ≤ f x) :
    (independent Q).avg (fun x => H x * f x) =
      (independent Q).avg (fun x => H x * total Q i f x) := by
  have hs (x : I → V) : sectionAt i (fun _ => (1:ℝ)) x = fun _ => 1 := rfl
  simpa only [hs,Prob.avg_one,mul_one] using tilt_change Q hH hn (fun _ => 1)

lemma row_singleton_eq (Q : Prob (I → V)) (hj : j ∈ leaves A i) (hne : i ≠ j)
    (x : I → V) :
    sectionAt i (kernel Q {i,j}) x = fun w => row Q A i j w (x j) := by
  funext w
  rw [row,ite_eq_left hj,sectionAt,← link_eq Q i j (Function.update x i w)]
  simp [Ne.symm hne]

lemma Scale.tilt_error (s : Scale m M) :
    Real.exp M * Real.exp (-(M^200)) ≤ Real.exp (-(M^30)) * Real.exp (-(M^160)) := by
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have h1 := s.large_pow (by decide : 1 < 200) (by norm_num : (3:ℝ) ≤ 100)
  rw [pow_one] at h1
  have h2 := s.large_pow (by decide : 30 < 200) (by norm_num : (3:ℝ) ≤ 100)
  have h3 := s.large_pow (by decide : 160 < 200) (by norm_num : (3:ℝ) ≤ 100)
  linarith only [h1,h2,h3]

lemma Setup.tilt_upper (s : Setup Q O E m M) (ha : A ⊆ E ∪ pairs O)
    (hf : Cap M S f) {x : I → V} (hx : Real.exp (-(M^30)) ≤ total Q i f x) :
    PairStar.Upper (tilt Q i f x) Q.marg (row Q A i) ((m^200)⁻¹) (M^160) := by
  intro j u v hu hv
  let g := sectionAt i f x
  let π := Q.marg i
  let b := Real.exp M
  let l := 1+(m^200)⁻¹
  let d := (Q.marg j).avg v
  let z := fun w => (Q.marg j).avg (fun y => row Q A i j w y * u w * v y)
  let a := fun w => g w * u w / b
  have hp : 0 < b := Real.exp_pos _
  have hn (w : V) : 0 ≤ g w := (hf.2 _).1
  have hg : Mask a := by
    intro w
    refine ⟨div_nonneg (mul_nonneg (hn w) (hu w).1) hp.le,(div_le_one hp).mpr ?_⟩
    exact (mul_le_of_le_one_right (hn w) (hu w).2).trans (hf.2 _).2
  have hupp := s.row_upper ha i j a v hg hv
  have h1 : π.avg (fun w => (Q.marg j).avg (fun y => row Q A i j w y * a w * v y)) * b =
      π.avg (fun w => g w * z w) := by
    rw [← Prob.avg_mul]
    apply avg_congr
    intro w _
    unfold z a
    rw [← Prob.avg_mul,← Prob.avg_const_mul]
    apply avg_congr
    intro y _
    field_simp
  have h2 : π.avg a * b = π.avg (fun w => g w*u w) := by
    rw [← Prob.avg_mul]
    exact avg_congr _ fun w _ => div_mul_cancel₀ _ hp.ne'
  have hh := mul_le_mul_of_nonneg_right hupp hp.le
  change π.avg (fun w => (Q.marg j).avg (fun y => row Q A i j w y * a w * v y)) * b ≤
    (l * π.avg a * d + Real.exp (-(M^200))) * b at hh
  rw [h1,add_mul,show l * π.avg a * d * b = l * (π.avg a*b) * d by ring,h2] at hh
  change (reweight π g).avg z ≤ l * (reweight π g).avg u * d + Real.exp (-(M^160))
  have hz : 0 < π.avg g := (Real.exp_pos _).trans_le hx
  apply le_of_mul_le_mul_left _ hz
  rw [rw_avg hn, mul_add,show π.avg g * (l * (reweight π g).avg u * d) =
      l * (π.avg g * (reweight π g).avg u) * d by ring,rw_avg hn]
  exact hh.trans (add_le_add le_rfl ((mul_comm _ b).le.trans
    (s.toScale.tilt_error.trans (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le))))

end R3.Fitting

end

/-! Bounding bad degrees in each tilted star. The old marginal is
retained as a mask in the single-edge deletion from §3 of
Hexagon 2612.02598v2. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Fitting
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {Q : Prob (I → V)} {i j : I} {O S : Finset I}
  {E A : Finset (Finset I)} {m M : ℝ} {f : (I → V) → ℝ}

def weight (Q : Prob (I → V)) (O : Finset I) (i : I)
    (f : (I → V) → ℝ) (x : I → V) :=
  kernel Q O x * total Q i f x

def leafDegree (Q : Prob (I → V)) (A : Finset (Finset I)) (i : I)
    (f : (I → V) → ℝ) (j : I) (x : I → V) :=
  (tilt Q i f x).avg (fun w => row Q A i j w (x j))

def leafBad (Q : Prob (I → V)) (A : Finset (Finset I)) (i : I)
    (f : (I → V) → ℝ) (j : I) (m : ℝ) (x : I → V) : Prop :=
  leafDegree Q A i f j x < 1-(m^60)⁻¹

def bit {α : Type} (P : α → Prop) (x : α) : ℝ := if P x then 1 else 0

lemma bit_mask {α : Type} (P : α → Prop) : Mask (bit P) := by
  intro x
  unfold bit
  split <;> norm_num

lemma weight_nn (Q : Prob (I → V)) (O : Finset I) (i : I) (hf : Cap M S f) (x : I → V) :
    0 ≤ weight Q O i f x := mul_nonneg (Opt.kernel_nn _ _ _) (total_bd _ _ hf x).1

lemma weight_sum (Q : Prob (I → V)) (ho : O = univ.erase i) (hf : Cap M S f) :
    (independent Q).avg (weight Q O i f) =
      (independent Q).avg (fun x => kernel Q O x * f x) := by
  subst O
  exact (total_change Q (Opt.kernel_dep _ _) (fun x => (hf.2 x).1)).symm

lemma leafBad_dep (Q : Prob (I → V)) (A : Finset (Finset I)) (m : ℝ)
    (ho : O = univ.erase i) (hf : Depends S f) (hjo : j ∈ O) :
    Depends O (bit (leafBad Q A i f j m)) := by
  intro x y he
  have hsub : S.erase i ⊆ O := by
    rw [ho]
    exact erase_subset_erase _ (subset_univ _)
  have hx := tilt_dep Q hf i x y (fun l hl => he l (hsub hl))
  have h : leafDegree Q A i f j x = leafDegree Q A i f j y := by
    unfold leafDegree
    rw [hx,he j hjo]
  simp only [bit,leafBad,h]
  congr 1

lemma Setup.member (s : Setup Q O E m M)
    (hS : S ∈ roots O E) (ho : O = univ.erase i) (hi : i ∈ S)
    (hj : j ∈ leaves (E.erase S) i) :
    j ∈ O ∧ j ∉ S ∧ ({i,j} : Finset I) ∈ E := by
  obtain ⟨hne,he⟩ := mem_erase.mp (leaf_iff.mp hj)
  have hne' := s.leaf_ne ((erase_subset S E).trans subset_union_left) hj
  exact ⟨by rw [ho];simp [Ne.symm hne'],
    fun h => hne (s.edge_eq he hS (by simp [insert_subset_iff,hi,h])),he⟩

lemma degree_change (Q : Prob (I → V)) (ho : O = univ.erase i)
    (hf : Cap M S f) (hj : j ∈ leaves A i) (hne : i ≠ j)
    {u : (I → V) → ℝ} (hu : Depends O u) :
    (independent Q).avg (fun x => weight Q O i f x * leafDegree Q A i f j x * u x) =
      (independent Q).avg (fun x => kernel Q O x * u x * f x * kernel Q {i,j} x) := by
  have hd : Depends (univ.erase i) (fun x => kernel Q O x * u x) := by
    rw [← ho]
    exact dep_mul (Opt.kernel_dep _ _) hu
  rw [tilt_change Q hd (fun x => (hf.2 x).1) (kernel Q {i,j})]
  apply avg_congr
  intro x _
  rw [row_singleton_eq Q hj hne]
  unfold weight leafDegree
  ring

lemma Setup.masked_degree [Nonempty V] (s : Setup Q O E m M)
    (hS : S ∈ roots O E) (ho : O = univ.erase i) (hi : i ∈ S) (hf : Cap M S f)
    (hj : j ∈ leaves (E.erase S) i) {u : (I → V) → ℝ} (hu : Depends O u) (hmask : Mask u) :
    (independent Q).avg (fun x => weight Q O i f x * leafDegree Q (E.erase S) i f j x * u x) ≤
      (1+(m^120)⁻¹)*(independent Q).avg (fun x => weight Q O i f x * u x) +
      Real.exp (-(M^40)) := by
  obtain ⟨hjo,hjs,he⟩ := s.member hS ho hi hj
  have hne : i ≠ j := fun h => hjs (h ▸ hi)
  have hcap : Cap M O (fun x => kernel Q O x * u x) := by
    refine ⟨dep_mul (Opt.kernel_dep _ _) hu,fun x => ?_⟩
    have hc := (s.kc O (mem_insert_self ..)).2 x
    exact ⟨mul_nonneg hc.1 (hmask x).1,
      (mul_le_of_le_one_right hc.1 (hmask x).2).trans hc.2⟩
  have hed : ({({i,j} : Finset I)} : Finset (Finset I)) ⊆ E ∪ pairs O :=
    singleton_subset_iff.mpr (mem_union_left _ he)
  have hdel := s.remove hed (empty_subset _) hf hcap (cap_const s.toScale.Mp.le)
    (fun e h => by
      have heq : e = ({i,j}:Finset I) := by simpa using h
      subst e
      exact ⟨fun h => hjs (h (by simp)),s.free _ he,by simp⟩)
  rw [degree_change Q ho hf hj hne hu]
  have hd : Depends (univ.erase i) (fun x => kernel Q O x * u x) := by
    rw [← ho]
    exact hcap.1
  have hw : (independent Q).avg (fun x => weight Q O i f x * u x) =
      (independent Q).avg (fun x => kernel Q O x * u x * f x) := by
    rw [total_change Q hd (fun x => (hf.2 x).1)]
    apply avg_congr
    intro x _
    unfold weight
    ring
  rw [hw]
  simp only [integral3,mulF,prod_empty,prod_singleton,mul_one,one_mul] at hdel
  refine le_trans (le_of_eq ?_) (hdel.trans_eq ?_)
  · apply avg_congr
    intro x _
    ring
  · congr 2
    apply avg_congr
    intro x _
    ring

lemma Setup.deg_min (s : Setup Q O E m M)
    (hS : S ∈ roots O E) (ho : O = univ.erase i) (hi : i ∈ S) (hf : Cap M S f)
    (hj : j ∈ leaves (E.erase S) i) :
    (1-(m^120)⁻¹)*(independent Q).avg (weight Q O i f) - Real.exp (-(M^17)) ≤
      (independent Q).avg (fun x => weight Q O i f x * leafDegree Q (E.erase S) i f j x) := by
  obtain ⟨hjo,hjs,he⟩ := s.member hS ho hi hj
  have hne : i ≠ j := fun h => hjs (h ▸ hi)
  have hw := degree_change Q ho hf hj hne (dep_const O 1)
  simp only [mul_one] at hw
  rw [hw,weight_sum Q ho hf]
  refine (s.old_link_lower hS ho hi hjo hjs he hf).trans_eq ?_
  exact avg_congr _ fun _ _ => by ring

private lemma solve_bad {x b y z d a v u : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h1 : (1-d)*x-v ≤ y)
    (h2 : y-z ≤ (1+d)*(x-b)+u)
    (h3 : z ≤ (1-a)*b) (h4 : u ≤ v) :
    a*b ≤ 2*d*x+2*v := by
  linarith [mul_nonneg hd hb]

lemma Scale.leaf_cost (s : Scale m M) {x b y z : ℝ} (hb : 0 ≤ b)
    (h1 : (1-(m^120)⁻¹)*x-Real.exp (-(M^17)) ≤ y)
    (h2 : y-z ≤ (1+(m^120)⁻¹)*(x-b)+Real.exp (-(M^40)))
    (h3 : z ≤ (1-(m^60)⁻¹)*b) :
    b ≤ 2*(m^60)⁻¹*x+Real.exp (-(M^16)) := by
  have hp := s.mp
  have h4 : Real.exp (-(M^40)) ≤ Real.exp (-(M^17)) :=
    Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_right₀ s.Mo (by decide)))
  have h := solve_bad hb (by positivity) h1 h2 h3 h4
  have hc : 2*m^60 ≤ M := (s.small_pow (by decide : 60 < 500)
    (by norm_num : (2:ℝ) ≤ 100)).trans s.far
  have hh := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ m^60)
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul,mul_add] at hh
  refine hh.trans (add_le_add ?_ ?_)
  · exact le_of_eq (by field_simp)
  · rw [← mul_assoc,mul_comm _ (2:ℝ)]
    exact s.exp_shrink (by decide) (by decide) hc

lemma bit_mul_le {α : Type} {a c : ℝ} {P : α → Prop} {x : α} (h : P x → a < c) :
    a * bit P x ≤ c * bit P x := by
  unfold bit
  split
  next hx => simpa only [mul_one] using (h hx).le
  next => simp

lemma leaf_inequality (Q : Prob (I → V)) (A : Finset (Finset I)) (i : I)
    (f : (I → V) → ℝ) (j : I) (m : ℝ) (x : I → V) :
    leafDegree Q A i f j x * bit (leafBad Q A i f j m) x ≤
    (1-(m^60)⁻¹) * bit (leafBad Q A i f j m) x := by
  apply bit_mul_le
  unfold leafBad
  exact id

lemma Setup.leaf_charge [Nonempty V] (s : Setup Q O E m M)
    (hS : S ∈ roots O E) (ho : O = univ.erase i) (hi : i ∈ S) (hf : Cap M S f)
    (hj : j ∈ leaves (E.erase S) i) :
    (independent Q).avg (fun x => weight Q O i f x * bit (leafBad Q (E.erase S) i f j m) x) ≤
      2*(m^60)⁻¹*(independent Q).avg (weight Q O i f) + Real.exp (-(M^16)) := by
  have h := s.member hS ho hi hj
  let π := independent Q
  let w := weight Q O i f
  let g := leafDegree Q (E.erase S) i f j
  let b := bit (leafBad Q (E.erase S) i f j m)
  have hb : Mask b := bit_mask _
  have hd : Depends O b := leafBad_dep Q _ m ho hf.1 h.1
  have hg : Mask (fun x => 1-b x) :=
    fun x => ⟨sub_nonneg.mpr (hb x).2,sub_le_self _ (hb x).1⟩
  have hn : 0 ≤ π.avg (fun x => w x*b x) :=
    π.avg_nonneg fun x => mul_nonneg (weight_nn _ _ _ hf x) (hb x).1
  have h1 := s.deg_min hS ho hi hf hj
  have h2 := s.masked_degree hS ho hi hf hj (dep_sub (dep_const _ 1) hd) hg
  have drop (r : (I → V) → ℝ) :
      π.avg (fun x => r x*(1-b x)) = π.avg r - π.avg (fun x => r x*b x) := by
    simp only [mul_sub,mul_one,Prob.avg_sub]
  have h2' : π.avg (fun x => w x*g x) - π.avg (fun x => w x*g x*b x) ≤
      (1+(m^120)⁻¹) * (π.avg w - π.avg (fun x => w x*b x)) + Real.exp (-(M^40)) := by
    rw [← drop (fun x => w x*g x),← drop w]
    exact h2
  have h3 : π.avg (fun x => w x*g x*b x) ≤
      (1-(m^60)⁻¹) * π.avg (fun x => w x*b x) := by
    rw [← Prob.avg_const_mul]
    apply π.avg_mono
    intro x
    have he : g x * b x ≤ (1-(m^60)⁻¹)*b x := by
      exact leaf_inequality Q (E.erase S) i f j m x
    exact (le_of_eq (mul_assoc (w x) (g x) (b x))).trans
      ((mul_le_mul_of_nonneg_left he (weight_nn _ _ _ hf x)).trans_eq (by ring))
  exact s.toScale.leaf_cost hn h1 h2' h3

end R3.Fitting

end

/- Simultaneous concentration of replicated scores. A single weighted
inequality pays for failed masks and the upper tail of the truncated sum. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure
open Params
namespace Concentration

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] {A : OptProblem I V}
  {p k : ℕ} {Z : OptResult A} {a : ℝ} {χ : I → I}

private def blocks (A : OptProblem I V) := A.edges ∪ A.faces

private def localScore (p k : ℕ) (Z : OptResult A) (x : I → V) (e : Finset I) :=
  if e ∈ A.edges then Z.d e x else Real.log (Z.F (energy p k) e x)

private def Clean (p k : ℕ) (Z : OptResult A) (a : ℝ) (χ : I → I) (x : I → V) :=
  validScores p k Z x ∧ ∀ U : Finset I, U.card ≤ 3 → Set.InjOn χ U → ¬ BadLow p k Z a χ U x

private lemma prod_nn (Z : OptResult A) (D : ℝ) (x : I → V) : 0 ≤ product Z D x :=
  mul_nonneg (prod_nonneg fun _ _ => K_nn _ _ _) (prod_nonneg fun _ _ => F_nn _ _ _ _)

private lemma size (h : Post p k Z) : Fintype.card I ≤ t p := by
  rw [← h.sz]
  exact Nat.le_of_succ_le Z.good.size

private lemma num_blocks (h : Post p k Z) (ht : (1 : ℝ) ≤ t p) :
    ((blocks A).card:ℝ) ≤ 2 * (t p:ℝ)^3 := by
  have h₁ := edges_size Z.good
  rw [h.sz] at h₁
  have h₂ : A.faces.card ≤ (Fintype.card I)^3 := by
    apply (card_le_card (show A.faces ⊆ triples univ from filter_subset ..)).trans
    rw [triples,card_powersetCard,card_univ]
    exact Nat.choose_le_pow _ _
  have h₃ : (A.faces.card:ℝ) ≤ (t p:ℝ)^3 := by
    exact_mod_cast h₂.trans (Nat.pow_le_pow_left (size h) _)
  apply (Nat.cast_le.mpr (card_union_le A.edges A.faces)).trans
  rw [Nat.cast_add,two_mul]
  exact add_le_add (h₁.trans (pow_le_pow_right₀ ht (by decide))) h₃

private lemma degree (e : Finset I) (he : e ∈ blocks A) : e.card ≤ 3 := by
  rcases mem_union.mp he with h|h
  · exact (mem_powersetCard.mp (mem_filter.mp h).1).2.le.trans (by decide)
  · exact (mem_powersetCard.mp (mem_filter.mp h).1).2.le

private lemma disj (A : OptProblem I V) : Disjoint A.edges A.faces := by
  apply disjoint_left.mpr
  intro e he hf
  exact (by decide : (2:ℕ) ≠ 3) (((mem_powersetCard.mp (mem_filter.mp he).1).2).symm.trans
    (mem_powersetCard.mp (mem_filter.mp hf).1).2)

private lemma eval (Z : OptResult A) (p k : ℕ) (x : I → V) (m : I → I) :
    evalScore (blocks A) (localScore p k Z x) m = reps Z (energy p k) m x := by
  rw [evalScore,blocks,sum_union (disj A),reps]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun e he => by rw [localScore,ite_eq_left he]
  · exact sum_congr rfl fun e he => by rw [localScore,ite_eq_right (disjoint_right.mp (disj A) he)]

private lemma clipped (Z : OptResult A) (p k : ℕ) (x : I → V) :
    clippedSum p k Z x = ∑ e ∈ blocks A, clip p (localScore p k Z x e) := by
  rw [blocks,sum_union (disj A),clippedSum]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun e he => by rw [localScore,ite_eq_left he]
  · exact sum_congr rfl fun e he => by rw [localScore,ite_eq_right (disjoint_right.mp (disj A) he)]

private lemma floor {x : I → V} (h : validScores p k Z x) :
    ∀ e ∈ blocks A, -floorCost p ≤ localScore p k Z x e := by
  intro e he
  have hc := degree e he
  rcases mem_union.mp he with he|he
  · rw [localScore,ite_eq_left he]
    exact ((h e hc (mem_filter.mp he).2).2.1 he).2.2
  · rw [localScore,ite_eq_right (disjoint_right.mp (disj A) he)]
    exact ((h e hc (mem_filter.mp he).2).2.2 he).2

private lemma clip_nn (p : ℕ) (z : ℝ) : 0 ≤ clip p z + floorCost p := by
  apply neg_le_iff_add_nonneg.mp
  apply le_min
  · exact (neg_nonpos.mpr (sq_nonneg _)).trans (sc_pos _ _).le
  · exact le_max_left ..

private lemma floor_sum (h : Post p k Z) (ht : (1:ℝ) ≤ t p) (x : I → V) :
    clippedSum p k Z x + ((blocks A).card:ℝ)*floorCost p =
      ∑ e ∈ blocks A, (clip p (localScore p k Z x e) + floorCost p) ∧
    0 ≤ clippedSum p k Z x + 2*(t p:ℝ)^3*(t p:ℝ)^2 := by
  have he : clippedSum p k Z x + ((blocks A).card:ℝ)*floorCost p =
      ∑ e ∈ blocks A, (clip p (localScore p k Z x e) + floorCost p) := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,clipped]
  refine ⟨he,le_trans ?_ (add_le_add_right
    (mul_le_mul_of_nonneg_right (num_blocks h ht) (sq_nonneg _)) _)⟩
  change 0 ≤ clippedSum p k Z x + ((blocks A).card:ℝ) * floorCost p
  rw [he]
  exact sum_nonneg fun _ _ => clip_nn _ _

private lemma unclip (h : Post p k Z) (s : ScoreScale p k) {x : I → V}
    (hx : validScores p k Z x) (hm : clippedSum p k Z x ≤ Z.E + (t p:ℝ)^108) :
    clippedSum p k Z x = ∑ e ∈ blocks A, localScore p k Z x e := by
  have ht : (1:ℝ) ≤ t p := by exact_mod_cast le_trans (by decide : 1 ≤ 1000) s.big
  rw [clipped]
  apply sum_congr rfl
  intro e he
  have hh := single_le_sum (s:=blocks A)
    (f:=fun e => clip p (localScore p k Z x e) + floorCost p)
    (fun _ _ => clip_nn _ _) he
  rw [← (floor_sum h ht x).1] at hh
  rw [clip,max_eq_right (floor hx e he)]
  apply min_eq_right
  by_contra! hc
  have heq : clip p (localScore p k Z x e) = sc p 9 :=
    min_eq_left (hc.le.trans (le_max_right ..))
  rw [heq] at hh
  have hD : ((blocks A).card:ℝ) * floorCost p ≤ 2*(t p:ℝ)^3*(t p:ℝ)^2 :=
    mul_le_mul_of_nonneg_right (num_blocks h ht) (sq_nonneg _)
  have hj : 0 ≤ floorCost p := sq_nonneg _
  linarith only [s.cut,h.cost,hm,hD,hh,hj]

private lemma total (Z : OptResult A) (p k : ℕ) (x : I → V) (χ : I → I) :
    reps Z (energy p k) (collapse χ ∅) x = ∑ e ∈ blocks A, localScore p k Z x e := by
  rw [← eval,evalScore]
  apply sum_congr rfl
  intro e _
  have h : Copies.mult (collapse χ ∅) e = 1 := by
    apply prod_eq_one
    intro i _
    have he : Copies.fiber (collapse χ ∅) i = {i} := by
      ext j
      simp [Copies.fiber_iff,collapse]
    simp [he]
  rw [h,one_mul]

private lemma strong_low {x : I → V} (hc : Clean p k Z a χ x) (U : Finset I)
    (hu : U.card ≤ 3) (hi : Set.InjOn χ U) :
    Z.E - debit a U - (t p:ℝ)^5 ≤ reps Z (energy p k) (collapse χ U) x :=
  le_of_not_gt fun hlt => hc.2 U hu hi ⟨fun S h₁ h₂ _ => hc.1 S h₁ h₂,hlt⟩

private lemma spread_bound {u a d : ℝ} (hu : 1000 ≤ u) (ha : 1 ≤ a) (hd : d ≤ 2*u^3) :
    8*(1+u)^3*(u^3 * (a+u^5+u^108+d*u^2)) ≤ u^132*(1+a) := by
  have h₁ : 1 ≤ u := by linarith only [hu]
  have hp : 0 < u := by linarith only [hu]
  have hx : 1 ≤ u^108 := one_le_pow₀ h₁
  have hy : u^5 ≤ u^108 := pow_le_pow_right₀ h₁ (by decide)
  have hb : a + u^5 + u^108 + d*u^2 ≤ 5*u^108*(1+a) := by
    have h₂ := mul_le_mul_of_nonneg_right hd (sq_nonneg u)
    have h₃ := mul_le_mul_of_nonneg_right hx (show 0 ≤ a by linarith)
    linarith only [h₂,h₃,hx,hy,ha]
  have hm : 1 + u ≤ 2*u := by linarith only [h₁]
  calc
    _ ≤ 8*(1+u)^3*(u^3*(5*u^108*(1+a))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)
    _ ≤ 8*(2*u)^3*(u^3*(5*u^108*(1+a))) := by gcongr
    _ = 320*u^114*(1+a) := by ring
    _ ≤ u^18*u^114*(1+a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((show (320:ℝ) ≤ u by linarith).trans (le_self_pow₀ h₁ (by decide))) (by positivity))
        (by positivity)
    _ = _ := by rw [← pow_add]

private lemma profiles [Nonempty I] (h : Post p k Z) (s : ScoreScale p k)
    (ha : 1 ≤ a) {x : I → V} (hc : Clean p k Z a χ x)
    (hm : clippedSum p k Z x ≤ Z.E + (t p:ℝ)^108) :
    Z.E - 1 - (t p:ℝ)^5 ≤ clippedSum p k Z x ∧ EveryProfile p k Z a χ x := by
  have ht : (1000:ℝ) ≤ t p := by exact_mod_cast s.big
  have h₁ : (1:ℝ) ≤ t p := by linarith
  have he := unclip h s hc.1 hm
  have hl : ∀ U : Finset I, U.card ≤ 3 → Set.InjOn χ U →
      Z.E - a - (t p:ℝ)^5 ≤ evalScore (blocks A) (localScore p k Z x) (collapse χ U) := by
    intro U hu hi
    rw [eval]
    have hd : debit a U ≤ a := by
      unfold debit
      split
      · exact ha
      · exact le_rfl
    exact (sub_le_sub (sub_le_sub_left hd _) le_rfl).trans
      (strong_low hc U hu hi)
  constructor
  · have hl₀ := strong_low hc ∅ (by simp) (by simp)
    rw [total,← he,debit,ite_eq_left rfl] at hl₀
    exact hl₀
  · intro U hu
    refine ⟨fun S h₁ h₂ _ => hc.1 S h₁ h₂,?_⟩
    rw [← eval]
    refine (score_upper χ (blocks A) (localScore p k Z x) (t p) (size h)
      Z.E a (floorCost p) ((t p:ℝ)^5) ((t p:ℝ)^108) ha (sq_nonneg _)
      (by positivity) (by positivity) (fun e he => degree e he) (floor hc.1)
      (he.ge.trans hm) hl U hu).trans ?_
    exact spread_bound ht ha (num_blocks h h₁)

private def suspects (χ : I → I) :=
  ((univ : Finset I).powerset.filter fun U => U.card ≤ 3).filter (fun U : Finset I => Set.InjOn χ U)

private lemma suspects_card (h : Post p k Z) (χ : I → I) :
    ((suspects χ).card:ℝ) ≤ (1+(t p:ℝ))^3 := by
  have he := Scores.small_card (univ : Finset I)
  rw [card_univ] at he
  have hn : (suspects χ).card ≤ (1+t p)^3 :=
    (card_le_card (filter_subset ..)).trans
      (he.trans (Nat.pow_le_pow_left (Nat.add_le_add_left (size h) _) _))
  exact_mod_cast hn

private lemma exceptional (h : Post p k Z) (hl : LowBound p k Z a χ)
    (hi : (Prob.pi Z.ν).avg (fun x => if validScores p k Z x then 0 else product Z (energy p k) x)
      ≤ (sc p 10)⁻¹) :
    (Prob.pi Z.ν).avg (fun x => if Clean p k Z a χ x then 0 else product Z (energy p k) x)
      ≤ (1+(1+(t p:ℝ))^3) * (sc p 10)⁻¹ := by
  let bad (U : Finset I) (x : I → V) :=
    if BadLow p k Z a χ U x then product Z (energy p k) x else 0
  have hn (U : Finset I) (x : I → V) : 0 ≤ bad U x := by
    unfold bad
    split
    · exact prod_nn ..
    · exact le_rfl
  let bad₀ (x : I → V) := if validScores p k Z x then 0 else product Z (energy p k) x
  refine le_trans ((Prob.pi Z.ν).avg_mono
    (g:=fun x => bad₀ x + ∑ U ∈ suspects χ, bad U x) ?_) ?_
  · intro x
    have hsum : 0 ≤ ∑ U ∈ suspects χ, bad U x := sum_nonneg fun _ _ => hn _ _
    by_cases hx : validScores p k Z x
    · rw [show bad₀ x = 0 from ite_eq_left hx,zero_add]
      split
      · exact hsum
      next he =>
        have hf : ¬ ∀ U : Finset I, U.card ≤ 3 → Set.InjOn χ U → ¬ BadLow p k Z a χ U x :=
          fun hu => he ⟨hx,hu⟩
        push Not at hf
        obtain ⟨U,hu,hi,hb⟩ := hf
        have hm : U ∈ suspects χ := mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_powerset.mpr (subset_univ _),hu⟩,hi⟩
        exact le_trans (le_of_eq (show product Z (energy p k) x = bad U x from (ite_eq_left hb).symm))
          (single_le_sum (f:=fun u => bad u x) (fun _ _ => hn _ _) hm)
    · rw [ite_eq_right (show ¬ Clean p k Z a χ x from fun hh => hx hh.1)]
      exact (le_of_eq (show product Z (energy p k) x = bad₀ x from (ite_eq_right hx).symm)).trans
        (le_add_of_nonneg_right hsum)
  · rw [Prob.avg_add,Prob.avg_sum _ (suspects χ) bad,add_mul,one_mul]
    apply add_le_add hi
    refine (sum_le_sum (g:=fun _ => (sc p 10)⁻¹) ?_).trans ?_
    · intro U hu
      exact hl U (mem_filter.mp (mem_filter.mp hu).1).2 (mem_filter.mp hu).2
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (suspects_card h χ) (inv_nonneg.mpr (sc_pos _ _).le)

private lemma markov_point {T J D v c E B : ℝ} {C H : Prop}
    (hT : 0 ≤ T) (hJ : 0 ≤ J) (hv : 0 ≤ v)
    (hc : 0 ≤ c + D) (hb : E + T + D + 1 ≤ B)
    (h : C → c ≤ E+T → E-1-J ≤ c ∧ H) :
    T * (if H then 0 else v) ≤
      v*c - v*E + v*(1+J) + B*(if C then 0 else v) := by
  have hz : 0 ≤ v * (1 + J) := by positivity
  have hb' : (if H then 0 else v) ≤ v := by
    split
    · exact hv
    · exact le_rfl
  have ht := mul_le_mul_of_nonneg_left hb' hT
  by_cases he : C
  · rw [ite_eq_left he,mul_zero,add_zero]
    rcases le_or_gt c (E+T) with hm|hm
    · obtain ⟨hl,hh⟩ := h he hm
      rw [ite_eq_left hh,mul_zero]
      linarith only [mul_le_mul_of_nonneg_left hl hv]
    · linarith only [ht,hz,mul_le_mul_of_nonneg_left hm.le hv]
  · rw [ite_eq_right he]
    have hl : T ≤ c-E+B := by linarith only [hc,hb]
    linarith only [ht,hz,mul_le_mul_of_nonneg_left hl hv]

private lemma budget_bad (hp : 1 ≤ p) (hh : 9 * sc p 9 ^ 4 ≤ sc p 10) :
    sc p 9 * ((1+(1+(t p:ℝ))^3) * (sc p 10)⁻¹) ≤ 1 := by
  have hx : (t p:ℝ) ≤ sc p 9 := sc_mono hp (by decide : 3 ≤ 9)
  have hy : 1 ≤ sc p 9 := sc_one _ _
  have hz : 1 ≤ sc p 9 ^ 3 := one_le_pow₀ hy
  have hl : 1 + (t p:ℝ) ≤ 2 * sc p 9 := by linarith only [hx,hy]
  rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (sc_pos _ _),one_mul]
  apply le_trans _ hh
  have h₁ := pow_le_pow_left₀ (by positivity) hl 3
  have h₂ : 1+(1+(t p:ℝ))^3 ≤ 9 * sc p 9 ^ 3 := by linarith only [h₁,hz]
  exact (mul_le_mul_of_nonneg_left h₂ (sc_pos _ _).le).trans_eq (by ring)

private lemma expectation_bound {E q L : ℝ} (hL : 1 ≤ L) (he : |E| ≤ L)
    (h : |q-1| ≤ L⁻¹) : q ≤ 2 ∧ E - q*E ≤ 1 := by
  have hL' := zero_lt_one.trans_le hL
  have hu := (abs_le.mp h).2
  have hb := inv_le_one_of_one_le₀ hL
  constructor
  · linarith only [hu,hb]
  have ht : |(1-q)*E| ≤ L⁻¹ * L := by
    rw [abs_mul,abs_sub_comm]
    exact mul_le_mul h he (abs_nonneg _) (inv_nonneg.mpr hL'.le)
  rw [inv_mul_cancel₀ hL'.ne'] at ht
  simpa only [sub_mul, one_mul] using (le_abs_self _).trans ht

private lemma budget_main {u : ℝ} (hu : 1000 ≤ u) :
    9 + 2*u^5 ≤ u^108 * (1/u^100) := by
  have h₁ : 1 ≤ u := by linarith only [hu]
  have hp : 0 < u := zero_lt_one.trans_le h₁
  have he : u^108 * (1/u^100) = u^8 := by
    rw [show (108:ℕ) = 8 + 100 by decide,pow_add,mul_assoc,one_div,mul_inv_cancel₀ (by positivity),mul_one]
  rw [he]
  have ha : 1 ≤ u^5 := one_le_pow₀ h₁
  have hb : 11 ≤ u^3 := (show 11 ≤ u by linarith).trans (le_self_pow₀ h₁ (by decide))
  linarith only [ha,mul_le_mul_of_nonneg_right hb (pow_nonneg hp.le 5)]

private lemma finish_estimate {T J tol' w E y q r : ℝ} (ht : 0 < T) (hj : 0 ≤ J)
    (hm : 9+2*J ≤ T*tol') (h : T*w ≤ y-q*E+q*(1+J)+r) (hy : y ≤ E+5)
    (hr : r ≤ 1) (hw : q ≤ 2 ∧ E-q*E ≤ 1) : w ≤ tol' := by
  have hb : y-q*E+q*(1+J)+r ≤ 9+2*J := by
    linarith only [hy,hw.2,hr,mul_le_mul_of_nonneg_right hw.1 (show 0 ≤ 1+J by positivity)]
  exact (mul_le_mul_iff_right₀ ht).mp (h.trans (hb.trans hm))

private lemma integrate {X : Type} [Fintype X] (P : Prob X)
    (w c : X → ℝ) (C H : X → Prop) (u E B : ℝ) (hu : 1000 ≤ u)
    (hn : ∀ x, 0 ≤ w x) (hc : ∀ x, 0 ≤ c x + 2*u^3*u^2)
    (hb : E + u^108 + 2*u^3*u^2 + 1 ≤ B)
    (hgood : ∀ x, C x → c x ≤ E+u^108 → E-1-u^5 ≤ c x ∧ H x)
    (hcost : P.avg (fun x => w x * c x) ≤ E+5)
    (hf : B * P.avg (fun x => if C x then 0 else w x) ≤ 1)
    (hw : P.avg w ≤ 2 ∧ E-P.avg w * E ≤ 1) :
    P.avg (fun x => if H x then 0 else w x) ≤ 1/u^100 := by
  have hpos : 0 < u := by linarith only [hu]
  have h := P.avg_mono (fun x => markov_point (C:=C x) (H:=H x)
    (by positivity : 0 ≤ u^108) (by positivity : 0 ≤ u^5) (hn x)
      (hc x) hb (hgood x))
  rw [P.avg_const_mul,P.avg_add,P.avg_add,P.avg_sub,P.avg_mul,P.avg_mul,P.avg_const_mul] at h
  exact finish_estimate (T:=u^108) (J:=u^5) (by positivity) (by positivity)
    (budget_main hu) h hcost hf hw

private lemma concentrate [Nonempty I] (hp : 1 ≤ p) (hs : 9 * sc p 9 ^ 4 ≤ sc p 10)
    (h : Post p k Z) (s : ScoreScale p k) (ha : 1 ≤ a) (hl : LowBound p k Z a χ)
    (hw : |(Prob.pi Z.ν).avg (product Z (energy p k))-1| ≤ (sc p 20)⁻¹)
    (hc : (Prob.pi Z.ν).avg (fun x => product Z (energy p k) x * clippedSum p k Z x) ≤ Z.E+5)
    (hi : (Prob.pi Z.ν).avg (fun x => if validScores p k Z x then 0 else product Z (energy p k) x)
      ≤ (sc p 10)⁻¹) :
    (Prob.pi Z.ν).avg (fun x => if EveryProfile p k Z a χ x then 0 else
        product Z (energy p k) x) ≤ tol p := by
  have ht : (1000:ℝ) ≤ t p := by exact_mod_cast s.big
  have he : |Z.E| ≤ sc p 20 := by
    apply abs_le.mpr
    exact ⟨(neg_le_neg (sc_one p 20)).trans h.lower,
      h.cost.trans (s.energy_le.trans (sc_mono hp (by decide)))⟩
  refine integrate _ (product Z (energy p k)) (clippedSum p k Z) (Clean p k Z a χ)
    (EveryProfile p k Z a χ) (t p) Z.E (sc p 9) ht (prod_nn _ _)
    (fun x => (floor_sum h (by linarith only [ht]) x).2) ?_
    (fun _ => profiles h s ha) hc ?_ (expectation_bound (sc_one _ _) he hw)
  · exact (add_le_add_left (add_le_add_left (add_le_add_left h.cost _) _) _).trans s.cut
  · exact (mul_le_mul_of_nonneg_left (exceptional h hl hi) (sc_pos _ _).le).trans
      (budget_bad hp hs)

end Concentration

theorem concentration_at : ∀ᶠ p : ℕ in atTop,
    ProjectionAt p → ClipAt p → ConcentrationAt p := by
  filter_upwards [eventually_ge_atTop 1,sc_absorb (by decide : 9 < 10) 9 4,
    score_scale] with p hp hs hscale
  intro hproj hclip I V fi di ni fv nv A Z k hk hk' h he a χ ha hl
  obtain ⟨hc,hi⟩ := hclip Z hk hk' h he
  exact Concentration.concentrate hp hs h (hscale k hk') ha hl
    (hproj Z hk hk' h he).1 hc hi

end R3.Pressure

end

/-! Integrating out copied slots and separating the multiplicative
factors according to their unique incident copy. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure.Ins
open Params PacketAttach

variable {q n a : ℕ} {L : Finset (Role q n)} {r : Role q n} {i₀ : Fin a}
  {V : Type} {u : Pos q n a}

def meld (r : Role q n) (z : Pos q n a → V) (x : Fin a → V) (i : Pos q n a) : V :=
  match i with
  | .inl (s,j) => if s=r then x j else z i
  | .inr _ => z i

@[simp] lemma meld_slot (r : Role q n) (z : Pos q n a → V) (x : Fin a → V)
    (j : Fin a) : meld r z x (slot r j) = x j := by simp [meld,slot]

lemma meld_out (z : Pos q n a → V) (x : Fin a → V)
    (hu : u ∉ leavesOf r a) : meld r z x u = z u := by
  cases u with
  | inr _ => rfl
  | inl t =>
    rcases t with ⟨s,j⟩
    have hs : s ≠ r := fun h => hu (h ▸ slot_in ..)
    simp [meld,hs]

lemma meld_eq (r : Role q n) (w z : Pos q n a → V) :
    meld r z (w ∘ slot r) = splice (leavesOf r a) w z := by
  funext i
  by_cases h : i ∈ leavesOf r a
  · obtain ⟨j,_,rfl⟩ := mem_image.mp h
    rw [meld_slot,splice,ite_eq_left (slot_in ..)]
    rfl
  rw [meld_out z _ h,splice,ite_eq_right h]

lemma agree_single (z : Pos q n a → V) (x : Fin a → V) (j : Fin a)
    (hu : u ∈ one r i₀) :
    Function.update z (slot r i₀) (x j) u =
      meld r z x (Equiv.swap (slot r i₀) (slot r j) u) := by
  rcases mem_insert.mp hu with rfl | hh
  · rw [Function.update_self,Equiv.swap_apply_left,meld_slot]
  have hn := mem_compl.mp hh
  have h₁ : u ≠ slot r i₀ := fun eq => hn (eq ▸ slot_in ..)
  have h₂ : u ≠ slot r j := fun eq => hn (eq ▸ slot_in ..)
  rw [Function.update_of_ne h₁, Equiv.swap_apply_of_ne_of_ne h₁ h₂,meld_out z x hn]

lemma map_swap (hr : r ∈ L) (i₀ j : Fin a) (u : Pos q n a) :
    insertMap L r i₀ (Equiv.swap (slot r i₀) (slot r j) u) = insertMap L r i₀ u := by
  by_cases h : u = slot r i₀
  · rw [h,Equiv.swap_apply_left,on_slot hr,on_slot hr]
  by_cases h' : u = slot r j
  · rw [h',Equiv.swap_apply_right,on_slot hr,on_slot hr]
  rw [Equiv.swap_apply_of_ne_of_ne h h']

lemma map_swap_image (hr : r ∈ L) (i₀ j : Fin a) (e : Finset (Pos q n a)) :
    (e.image (Equiv.swap (slot r i₀) (slot r j))).image (insertMap L r i₀) =
      e.image (insertMap L r i₀) := by
  rw [image_image]
  exact image_congr fun u _ => map_swap hr i₀ j u

variable {e : Finset (Pos q n a)} {E T : Finset (Finset (Pos q n a))}

lemma retained_swap (hr : r ∈ L) (j : Fin a)
    (he : e ∈ Copies.retained (insertMap L r i₀) E) :
    e.image (Equiv.swap (slot r i₀) (slot r j)) ∈ Copies.retained (insertMap L r i₀) E := by
  obtain ⟨h₁,h₂⟩ := Copies.retained_iff.mp he
  refine Copies.retained_iff.mpr ⟨?_,?_⟩
  · rwa [map_swap_image hr]
  · intro x hx y hy hxy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [map_swap hr,map_swap hr] at hxy
    rw [h₂ ha hb hxy]

lemma retained_unique (hr : r ∈ L) (he : e ∈ Copies.retained (insertMap L r i₀) E)
    {j l : Fin a} (hj : slot r j ∈ e) (hl : slot r l ∈ e) : j = l := by
  apply slot_inj r
  exact (Copies.retained_iff.mp he).2 hj hl ((on_slot hr j).trans (on_slot hr l).symm)

lemma single_slots (j : Fin a) (r : Role q n) {u : Pos q n a}
    (hu : u ∈ one r j) : u = slot r j ∨ u ∉ leavesOf r a := by
  exact (mem_insert.mp hu).imp_right mem_compl.mp

lemma retained_one (hr : r ∈ L) {j : Fin a}
    (he : e ∈ Copies.retained (insertMap L r i₀) E) (hj : slot r j ∈ e) :
    e ⊆ one r j := by
  intro u hu
  by_cases hl : u ∈ leavesOf r a
  · obtain ⟨l,_,rfl⟩ := mem_image.mp hl
    rw [retained_unique hr he hu hj]
    exact mem_insert_self ..
  exact mem_insert_of_mem (mem_compl.mpr hl)

lemma one_swap_image (hr : r ∈ L) (E : Finset (Finset (Pos q n a))) (i₀ j : Fin a) :
    (arms (slot r i₀) (pattern L r i₀ E)).image
      (Finset.image (Equiv.swap (slot r i₀) (slot r j))) =
      arms (slot r j) (Copies.retained (insertMap L r i₀) E) := by
  ext e
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    obtain ⟨hP,hi⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨retained_swap hr j (mem_filter.mp hP).1,
      mem_image.mpr ⟨slot r i₀,hi,Equiv.swap_apply_left ..⟩⟩
  intro h
  obtain ⟨he,hj⟩ := mem_filter.mp h
  have h₀ := retained_swap hr j he
  have hs : slot r i₀ ∈ e.image (Equiv.swap (slot r i₀) (slot r j)) :=
    mem_image.mpr ⟨slot r j,hj,Equiv.swap_apply_right ..⟩
  refine mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_filter.mpr
    ⟨h₀,retained_one hr h₀ hs⟩,hs⟩,?_⟩
  rw [image_image]
  have hi : (Equiv.swap (slot r i₀) (slot r j)) ∘ (Equiv.swap (slot r i₀) (slot r j)) = id := by
    funext y
    simp
  rw [hi,image_id]

lemma rest_empty (he : e ∈ rest (slot r i₀) (pattern L r i₀ E))
    {u : Pos q n a} (hu : u ∈ e) : u ∉ leavesOf r a := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp he
  exact (single_slots i₀ r ((mem_filter.mp h₁).2 hu)).resolve_left (fun eq => h₂ (eq ▸ hu))

lemma split_index (L : Finset (Role q n)) (r : Role q n) (i₀ : Fin a)
    (E : Finset (Finset (Pos q n a))) :
    let R := Copies.retained (insertMap L r i₀) E
    R = rest (slot r i₀) (pattern L r i₀ E) ∪
      univ.biUnion (fun j => arms (slot r j) R) := by
  intro R
  ext e
  constructor
  · intro he
    by_cases hn : ∃ j, slot r j ∈ e
    · obtain ⟨j,hj⟩ := hn
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨he,hj⟩⟩)
    have hsub : e ⊆ one r i₀ := by
      intro u hu
      refine mem_insert_of_mem (mem_compl.mpr ?_)
      intro hm
      obtain ⟨j,_,rfl⟩ := mem_image.mp hm
      exact hn ⟨j,hu⟩
    exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨he,hsub⟩,fun h => hn ⟨_,h⟩⟩)
  intro he
  rcases mem_union.mp he with he|he
  · exact (mem_filter.mp (mem_filter.mp he).1).1
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
  exact (mem_filter.mp hj).1

variable [Fintype V] [Nonempty V] {A : OptProblem (Pos q n a) V}

lemma prior_meld (Z : OptResult A) (L : Finset (Role q n)) (r : Role q n) (i₀ : Fin a)
    (ξ : Fin a → Prob V) (f : (Pos q n a → V) → ℝ) :
    (Prob.pi (insertPrior Z L r i₀ ξ)).avg f =
      (Prob.pi ξ).avg (fun x => (Prob.pi (Z.ν ∘ insertMap L r i₀)).avg
        (fun z => f (meld r z x))) := by
  let μ := insertPrior Z L r i₀ ξ
  let δ := Z.ν ∘ insertMap L r i₀
  let h (x : Fin a → V) := (Prob.pi δ).avg (fun z => f (meld r z x))
  have hc : μ ∘ slot r = ξ := by funext j; simp [μ,slot,insertPrior]
  have hf : Depends univ h := fun x y e => congrArg h (funext fun j => e j (mem_univ _))
  have hs := avg_comp_injOn μ (slot_inj r).injOn hf
  rw [hc] at hs
  refine (Prob.avg_pi_splice μ (leavesOf r a) f).symm.trans (Eq.trans ?_ hs.symm)
  apply congrArg (Prob.pi μ).avg
  funext w
  have heq : ∀ i ∈ (leavesOf r a)ᶜ, μ i = δ i := by
    intro i hi
    have hn := mem_compl.mp hi
    cases i with
    | inr _ => rfl
    | inl u =>
      obtain ⟨s,j⟩ := u
      have hsr : s ≠ r := fun e => hn (e ▸ slot_in ..)
      simp [μ,δ,insertPrior,hsr]
  have hd : Depends (leavesOf r a)ᶜ (fun z => f (splice (leavesOf r a) w z)) := by
    intro x y hxy
    apply congrArg f
    funext i
    by_cases hi : i ∈ leavesOf r a
    · simp [splice,hi]
    · simp [splice,hi,hxy _ (mem_compl.mpr hi)]
  rw [avg_same heq hd]
  unfold h
  simp only [meld_eq]


variable {K F : Fac (Pos q n a) V} {L₁ L₂ : ℝ}

omit [Fintype V] in
lemma single_factor (hr : r ∈ L) (hk : BoundedFac K E L₁)
    (he : e ∈ pattern L r i₀ E)
    (x : Fin a → V) (z : Pos q n a → V) (j : Fin a) :
    let m := insertMap L r i₀
    relabelFac m K (e.image (Equiv.swap (slot r i₀) (slot r j))) (meld r z x) =
      relabelFac m K e (Function.update z (slot r i₀) (x j)) := by
  intro m
  let sw := Equiv.swap (slot r i₀) (slot r j)
  let w := Function.update z (slot r i₀) (x j)
  obtain ⟨h₁,h₂⟩ := mem_filter.mp he
  obtain ⟨hd,hi⟩ := Copies.retained_iff.mp (retained_swap hr j h₁)
  have h : ∀ i ∈ e.image sw, fillFrom m e w (m i) = meld r z x i := by
    intro i h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    unfold m sw
    rw [map_swap hr,fillFrom_apply (Copies.retained_iff.mp h₁).2 _ hu]
    exact agree_single z x j (h₂ hu)
  rw [relabel_eq (hk _ hd).1 hi _ _ h,map_swap_image hr]
  rfl

omit [Fintype V] in
lemma branch_prod (hr : r ∈ L) (hk : BoundedFac K E L₁)
    (i₀ : Fin a) (x : Fin a → V) (z : Pos q n a → V) (j : Fin a) :
    let m := insertMap L r i₀
    mulF (relabelFac m K) (arms (slot r j) (Copies.retained m E)) (meld r z x) =
      mulF (relabelFac m K) (arms (slot r i₀) (pattern L r i₀ E))
        (Function.update z (slot r i₀) (x j)) := by
  dsimp only
  rw [← one_swap_image hr E i₀ j,mulF,mulF,
    prod_image (Finset.image_injective (Equiv.swap _ _).injective).injOn]
  exact prod_congr rfl fun e he => single_factor hr hk (mem_filter.mp he).1 x z j

omit [Fintype V] in
lemma copies_prod (hr : r ∈ L) (hk : BoundedFac K E L₁)
    (i₀ : Fin a) (x : Fin a → V) (z : Pos q n a → V) :
    let m := insertMap L r i₀
    let g := relabelFac m K
    let P := pattern L r i₀ E
    mulF g (Copies.retained m E) (meld r z x) =
      mulF g (rest (slot r i₀) P) z *
      ∏ j, mulF g (arms (slot r i₀) P) (Function.update z (slot r i₀) (x j)) := by
  intro m g P
  let R := Copies.retained m E
  let C := rest (slot r i₀) P
  let S := fun j => arms (slot r j) R
  have hC : Disjoint C (univ.biUnion S) := by
    refine disjoint_left.mpr ?_
    intro e he hj
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hj
    exact rest_empty he (mem_filter.mp hj).2 (slot_in ..)
  have hS : (↑(univ : Finset (Fin a)) : Set (Fin a)).PairwiseDisjoint S := by
    intro j _ l _ hjl
    apply disjoint_left.mpr
    intro e hj hl
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
    exact hjl (retained_unique hr h₁ h₂ (mem_filter.mp hl).2)
  have hsplit : R = C ∪ univ.biUnion S := split_index L r i₀ E
  change mulF g R (meld r z x) = _
  rw [hsplit,mulF,prod_union hC,prod_biUnion hS]
  congr 1
  · refine prod_congr rfl ?_
    intro e he
    apply relabel_depends
    exact fun u hu => meld_out z x (rest_empty he hu)
  · exact prod_congr rfl fun j _ => branch_prod hr hk i₀ x z j

omit [Fintype V] in
lemma full_prod (hr : r ∈ L) (hk : BoundedFac K E L₁) (hf : BoundedFac F T L₂)
    (i₀ : Fin a) (x : Fin a → V) (z : Pos q n a → V) :
    let m := insertMap L r i₀
    let K' := relabelFac m K
    let F' := relabelFac m F
    let P := pattern L r i₀ E
    let Q := pattern L r i₀ T
    mulF K' (Copies.retained m E) (meld r z x) *
      mulF F' (Copies.retained m T) (meld r z x) =
      base K' F' P Q (slot r i₀) z *
        ∏ j, arm K' F' P Q (slot r i₀) z (x j) := by
  dsimp only
  rw [copies_prod hr hk i₀ x z,copies_prod hr hf i₀ x z]
  simp only [base,arm,prod_mul_distrib]
  ring

omit [Fintype V] [Nonempty V] in
lemma meld_oldAt {y : Pos q n a} (hr : r ∈ L) (hy : y ∈ future a L)
    (j : Fin a) (z : Pos q n a → V) (x : Fin a → V)
    (h : u ∈ univ.image (insertMap L r i₀)) :
    oldAt r i₀ j y (meld r z x) u =
    oldAt r i₀ i₀ y (Function.update z (slot r i₀) (x j)) u := by
  rw [oldAt_self]
  have hy' := not_leaf hr hy
  have hyx : y ≠ slot r i₀ := by
    intro he
    exact hy' (he ▸ slot_in ..)
  have hx : fstY q n a ≠ slot r i₀ := by simp [fstY,slot]
  have hv : meld r z x (.inl (r,j)) = x j := meld_slot r z x j
  unfold oldAt
  rw [hv, Function.update_of_ne hyx, meld_out z x hy']
  rw [show (Sum.inl (r,i₀) : Pos q n a) = slot r i₀ by rfl]
  rw [carrier hr] at h
  rcases mem_insert.mp h with rfl | h
  · rw [Function.update_of_ne hx,Function.update_self,Function.update_self]
  obtain ⟨hu,ho⟩ := mem_inter.mp h
  have hne : u ≠ fstY q n a := by
    intro he
    exact (mem_sdiff.mp (fstY_mem a L)).2 (he ▸ ho)
  rw [Function.update_of_ne hne]
  rcases single_slots i₀ r hu with rfl|hs
  · rw [Function.update_self,Function.update_self]
  have h₁ : u ≠ slot r i₀ := fun he => hs (he ▸ slot_in ..)
  rw [Function.update_of_ne h₁, Function.update_of_ne hne, meld_out z x hs, Function.update_of_ne h₁]

end R3.Pressure.Ins

end

/-! Integration of the conditional star exceptions. The mask's section
and the coordinates of the retained leaves are disjoint, so the latter
can be redrawn independently. See §3 of Hexagon 2612.02598v2. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Fitting
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {Q : Prob (I → V)} {i j : I} {O S R : Finset I}
  {E A : Finset (Finset I)} {m M : ℝ} {f : (I → V) → ℝ}

omit [Fintype I] [DecidableEq I] in
lemma bad_dep (π : Prob V) (U : I → V → V → ℝ) (S : Finset I) (b : ℝ) (n : ℕ) :
    Depends S (badStar π U S b n) := by
  intro x y hxy
  have he : PairStar.Z π U S x = PairStar.Z π U S y := by
    apply avg_congr
    intro w _
    exact prod_congr rfl fun j hj => by rw [hxy j hj]
  apply propext
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨fun j hj => ?_,by rwa [← he]⟩
    rw [← hxy j hj]
    exact h j hj
  · rintro ⟨h,h'⟩
    refine ⟨fun j hj => ?_,by rwa [he]⟩
    rw [hxy j hj]
    exact h j hj

lemma detach (ν : I → Prob V) (π : (I → V) → Prob V) (z : (I → V) → ℝ)
    (U : I → V → V → ℝ) (b : ℝ) (n : ℕ)
    (hπ : Depends R π) (hz : Depends R z) (hdis : Disjoint R S) :
    (Prob.pi ν).avg (fun x => z x * bit (badStar (π x) U S b n) x) =
    (Prob.pi ν).avg (fun x => z x * (Prob.pi ν).mass (badStar (π x) U S b n)) := by
  rw [← Prob.avg_pi_splice ν R (fun x => z x * bit (badStar (π x) U S b n) x)]
  apply avg_congr
  intro x _
  change _ = z x * (Prob.pi ν).avg (bit (badStar (π x) U S b n))
  rw [← Prob.avg_const_mul]
  apply avg_congr
  intro y _
  have h1 (j) (hj : j ∈ R) : splice R x y j = x j := by simp [splice,hj]
  have h2 (j) (hj : j ∈ S) : splice R x y j = y j := by
    have hn : j ∉ R := fun h => disjoint_left.mp hdis h hj
    simp [splice,hn]
  rw [hz _ _ h1,hπ _ _ h1]
  unfold bit
  have he := bad_dep (π x) U S b n _ _ h2
  congr 2

lemma Scale.mass_star (s : Scale m M) :
    Real.exp M *
      (Real.exp (-(M^30)) + Real.exp M * Real.exp (-(M^20))) ≤
    Real.exp (-(M^17)) := by
  have h1 : Real.exp M*Real.exp (-(M^30)) ≤ Real.exp (-(M^18)) := by
    simpa using s.ExpCost (by decide : 1 ≤ 18) (by decide : 1 ≤ 18)
      (by decide : 18 < 30)
  have h2 : Real.exp M*Real.exp M ≤ Real.exp (M^2) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith [s.coarse]
  have h3 := (mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(M^20))).le).trans
    (s.ExpCost (by decide : 1 ≤ 18) (by decide : 2 ≤ 18) (by decide : 18 < 20))
  have h4 := s.exp_shrink (by decide : 1 ≤ 17) (by decide : 17 < 18)
    (by linarith [s.coarse] : 2 ≤ M)
  rw [mul_add,← mul_assoc]
  linarith only [h1,h3,h4]

def exception (Q : Prob (I → V)) (A : Finset (Finset I)) (i : I) (f : (I → V) → ℝ)
    (m : ℝ) (x : I → V) :=
  badStar (tilt Q i f x) (row Q A i) (leaves A i) ((m^60)⁻¹) (Fintype.card I+1) x

lemma Setup.star_error (s : Setup Q O E m M) (ha : A ⊆ E ∪ pairs O)
    (hf : Cap M S f) (hd : Disjoint (S.erase i) (leaves A i)) :
    (independent Q).avg (fun x => weight Q O i f x * bit (exception Q A i f m) x) ≤
      Real.exp (-(M^17)) := by
  let π := independent Q
  let z := total Q i f
  let T := row Q A i
  let bad (x : I → V) := badStar (tilt Q i f x) T (leaves A i) ((m^60)⁻¹) (Fintype.card I+1)
  have h1 : π.avg (fun x => z x * bit (exception Q A i f m) x) =
      π.avg (fun x => z x * π.mass (bad x)) := by
    have ht := detach Q.marg (tilt Q i f) z T ((m^60)⁻¹) (Fintype.card I+1)
      (tilt_dep Q hf.1 i) (total_dep Q hf.1 i) hd
    refine Eq.trans ?_ ht
    apply avg_congr
    intro x _
    change z x * bit (exception Q A i f m) x = z x * bit (bad x) x
    unfold bit
    split <;> split <;> first | rfl | contradiction
  have h2 : π.avg (fun x => z x * π.mass (bad x)) ≤
      Real.exp (-(M^30)) + Real.exp M * Real.exp (-(M^20)) := by
    apply π.avg_le
    intro x
    have hz : 0 ≤ z x ∧ z x ≤ Real.exp M := total_bd _ _ hf _
    rcases le_total (Real.exp (-(M^30))) (z x) with h|h
    · have hu := s.tilt_upper ha hf h
      have hh : π.mass (bad x) ≤ Real.exp (-(M^20)) :=
        s.star_test ha i (tilt Q i f x) (s.toScale.inv_le (by decide))
          ((s.toScale.inv_small (by decide)).trans (by norm_num)) hu
      exact (mul_le_mul hz.2 hh (π.mass_nonneg _) (Real.exp_pos _).le).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
    · exact ((mul_le_of_le_one_right hz.1 (π.mass_le_one _)).trans h).trans
        (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (h1.trans_le h2) (Real.exp_pos M).le).trans
    s.toScale.mass_star)
  rw [← Prob.avg_const_mul]
  apply Prob.avg_mono
  intro x
  rw [weight,mul_assoc]
  refine mul_le_mul_of_nonneg_right ((s.kc O (mem_insert_self ..)).2 x).2 ?_
  exact mul_nonneg (total_bd _ _ hf x).1 (bit_mask _ _).1

lemma star_point_charge {π : Prob V} {U : I → V → V → ℝ} (S : Finset I)
    (hu : ∀ j w z, 0 ≤ U j w z) {b c : ℝ} (hc : 0 ≤ c)
    (n : ℕ) (hn : (10*(n:ℝ))^5*b ≤ c)
    (x : I → V) (r : I → ℝ) (hr : ∀ j, 0 ≤ r j)
    (hbad : ∀ j ∈ S, π.avg (fun w => U j w (x j)) < 1-b → r j = 1)
    (e : ℝ) (he : 0 ≤ e) (he' : badStar π U S b n x → e = 1) :
    1-c ≤ PairStar.Z π U S x + (∑ j ∈ S, r j) + e := by
  have h0 : 0 ≤ PairStar.Z π U S x := π.avg_nonneg fun w =>
    prod_nonneg fun j _ => hu j w (x j)
  have h1 := sum_nonneg (s := S) (fun j _ => hr j)
  by_cases h : badStar π U S b n x
  · linarith [he' h]
  by_cases hdeg : ∀ j ∈ S, 1-b ≤ π.avg (fun w => U j w (x j))
  · exact (goodStar_lower hdeg h hn).trans
      ((le_add_of_nonneg_right h1).trans (le_add_of_nonneg_right he))
  push Not at hdeg
  obtain ⟨j,hj,hlt⟩ := hdeg
  have h2 : r j ≤ ∑ k ∈ S, r k := single_le_sum (fun _ _ => hr _) hj
  linarith [hbad j hj hlt]

lemma star_weight_charge {α J : Type} [Fintype α] (ν : Prob α) (S : Finset J)
    (z f e : α → ℝ) (d : J → α → ℝ) {c b u v : ℝ}
    (hz : ∀ x, 0 ≤ z x)
    (h : ∀ x, 1-c ≤ f x + (∑ j ∈ S, d j x) + e x)
    (he : ν.avg (fun x => z x*e x) ≤ u)
    (hd : ∀ j ∈ S, ν.avg (fun x => z x*d j x) ≤ b*ν.avg z + v) :
    (1-c)*ν.avg z ≤ ν.avg (fun x => z x*f x) + S.card*(b*ν.avg z+v) + u := by
  have h1 := ν.avg_mono (f:=fun x => z x*(1-c))
    (g:=fun x => z x*(f x + (∑ j ∈ S, d j x) + e x))
    (fun x => mul_le_mul_of_nonneg_left (h x) (hz x))
  simp only [mul_add,mul_sum,ν.avg_add,ν.avg_sum] at h1
  rw [Prob.avg_mul,mul_comm] at h1
  refine h1.trans (add_le_add (add_le_add le_rfl ?_) he)
  exact (sum_le_sum hd).trans_eq (by rw [sum_const,nsmul_eq_mul])

lemma Scale.combine_star (s : Scale m M) {n x y : ℝ} (hx : 0 ≤ x) (hn : n ≤ m)
    (h : (1-(m^50)⁻¹)*x ≤ y + n*(2*(m^60)⁻¹*x + Real.exp (-(M^16))) +
      Real.exp (-(M^17))) :
    (1-(m^40)⁻¹)*x - Real.exp (-(M^10)) ≤ y := by
  have hp := s.mp
  have h1 : (m^50)⁻¹ + n*(2*(m^60)⁻¹) ≤ (m^40)⁻¹ := by
    have hm : m*(2*(m^60)⁻¹) = 2*(m^59)⁻¹ := by field_simp
    have h2 := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 2*(m^60)⁻¹)
    have h3 := s.inv_factor (by decide : 40 < 50) (by norm_num : (3:ℝ) ≤ 100)
    have h4 := s.inv_le (by decide : 50 ≤ 59)
    linarith only [h2,hm,h3,h4]
  have h2 : n*Real.exp (-(M^16)) + Real.exp (-(M^17)) ≤ Real.exp (-(M^10)) := by
    have h3 : n+1 ≤ M := by nlinarith [s.big,s.pw (by decide : 2 ≤ 500)]
    have h4 := s.exp_shrink (by decide : 1 ≤ 10) (by decide : 10 < 16) h3
    have h5 := Real.exp_le_exp.mpr
      (neg_le_neg (pow_le_pow_right₀ s.Mo (by decide : 16 ≤ 17)))
    linarith only [h4,h5]
  linarith only [h,h2,mul_le_mul_of_nonneg_right h1 hx]

def starMean (Q : Prob (I → V)) (A : Finset (Finset I)) (i : I) (f : (I → V) → ℝ)
    (x : I → V) :=
  PairStar.Z (tilt Q i f x) (row Q A i) (leaves A i) x

lemma bit_true {α : Type} {p : α → Prop} {x : α} (h : p x) : bit p x = 1 :=
  ite_eq_left h

lemma Setup.star_floor [Nonempty V] (s : Setup Q O E m M)
    (hS : S ∈ roots O E) (ho : O = univ.erase i) (hi : i ∈ S) (hf : Cap M S f) :
    (1-(m^40)⁻¹)*(independent Q).avg (weight Q O i f) - Real.exp (-(M^10)) ≤
      (independent Q).avg (fun x => weight Q O i f x * starMean Q (E.erase S) i f x) := by
  let A := E.erase S
  let L := leaves A i
  let π := independent Q
  let w := weight Q O i f
  let d := fun j => bit (leafBad Q A i f j m)
  let h := bit (exception Q A i f m)
  have ha : A ⊆ E ∪ pairs O := (erase_subset _ _).trans subset_union_left
  have hdis : Disjoint (S.erase i) L := by
    rw [disjoint_left]
    exact fun _ hs hj => (s.member hS ho hi hj).2.1 (mem_erase.mp hs).2
  have hmass : π.avg (fun x => w x*h x) ≤ Real.exp (-(M^17)) := s.star_error ha hf hdis
  have hn : (L.card:ℝ) ≤ m := (Nat.cast_le.mpr (card_le_univ L)).trans s.size
  have hx : 0 ≤ π.avg w := π.avg_nonneg (weight_nn _ _ _ hf)
  refine s.toScale.combine_star hx hn ?_
  refine star_weight_charge π L w (starMean Q A i f) h d (weight_nn _ _ _ hf) ?_
    hmass (fun j hj => s.leaf_charge hS ho hi hf hj)
  intro x
  have hp := s.toScale.mp
  have htol : (10*((Fintype.card I+1:ℕ):ℝ))^5*(m^60)⁻¹ ≤ (m^50)⁻¹ :=
    s.toScale.star_loss (i:=50) s.star_count
  refine star_point_charge (b:=(m^60)⁻¹) (π:=tilt Q i f x) (U:=row Q A i) L
    (fun j w y => (s.row_cap ha i j w y).1)
    (by positivity) (Fintype.card I + 1)
    htol x (fun j => d j x)
    (fun j => (bit_mask _ _).1) ?_ _ (bit_mask _ _).1 ?_
  · intro j _ hlt
    apply bit_true
    unfold leafBad leafDegree
    assumption
  · intro hb
    apply bit_true
    unfold exception
    exact hb

end R3.Fitting

end

/-! The event used in the weighted trial is the intersection of the
leaf event, all copied profile tests, and every blue-triple exclusion. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure.Ins
open Params PacketAttach

variable {q n a p k : ℕ} {L : Finset (Role q n)} {r : Role q n}
  {V : Type} [Fintype V] {A : OptProblem (Pos q n a) V}

abbrev Mark (A : OptProblem (Pos q n a) V) :=
  {ij : Fin a × Fin a // ij.1 ≠ ij.2} × ↥A.future

def blocked (A : OptProblem (Pos q n a) V) (c : Finset V → Bool)
    (z : Pos q n a → V) (x : Fin a → V) (u : Mark A) : ℝ :=
  blueMark c (z u.2) (x u.1.val.1) (x u.1.val.2)

def passes (p k : ℕ) (Z : OptResult A) (L : Finset (Role q n)) (r : Role q n)
    (i₀ : Fin a) (z : Pos q n a → V) (x : Fin a → V) : Prop :=
  ∀ j, ticket p k Z L r i₀ j z (x j) = 1

lemma mk_card (A : OptProblem (Pos q n a) V) (ht : Fintype.card (Pos q n a) ≤ t p)
    (ha : a ≤ t p) : Fintype.card (Mark A) ≤ (t p)^3 := by
  have h₁ : Fintype.card {ij : Fin a × Fin a // ij.1 ≠ ij.2} ≤ t p * t p :=
    (Fintype.card_subtype_le _).trans
      (by rw [Fintype.card_prod,Fintype.card_fin]; exact Nat.mul_le_mul ha ha)
  have h₂ : Fintype.card (↥A.future) ≤ t p := by
    rw [Fintype.card_coe]
    exact (card_le_univ _).trans ht
  unfold Mark
  rw [Fintype.card_prod,show (t p)^3=t p*t p*t p by ring]
  exact Nat.mul_le_mul h₁ h₂

private lemma allMask_one {Y : Type} (S : Finset Y) (P : Y → Prop) :
    allMask S P = 1 ↔ ∀ i ∈ S, P i := by
  unfold allMask
  split <;> simp_all

private lemma profile_iff (hr : r ∈ L) (hA : A.future = future a L)
    (Z : OptResult A) (i₀ : Fin a) (z : Pos q n a → V) (x : Fin a → V) :
    (∀ (j : Fin a) y, y ∈ A.future →
      profile Z (energy p k) (floorCost p) 1 (spread p 1)
        (insertMap L r i₀) (oldAt r i₀ j y (meld r z x))) ↔ passes p k Z L r i₀ z x := by
  have he (j : Fin a) (y : Pos q n a) (hy : y ∈ A.future) :
      pass p k Z L r i₀ (oldAt r i₀ j y (meld r z x)) =
        pass p k Z L r i₀ (oldAt r i₀ i₀ y (Function.update z (slot r i₀) (x j))) :=
    profile_depends Z _ _ _ _ _ _ _ (fun _ hu => meld_oldAt hr (hA ▸ hy) j z x hu)
  unfold passes ticket check
  simp only [allMask_one]
  constructor
  · intro h j y hy
    rw [← he j y hy]
    exact h j y hy
  intro h j y hy
  exact (he j y hy).mpr (h j y hy)

private lemma clear_iff (hr : r ∈ L) (hA : A.future = future a L)
    (c : Finset V → Bool) (z : Pos q n a → V) (x : Fin a → V) :
    (∀ (j l : Fin a), j ≠ l → ∀ y ∈ A.future,
      blueMark c (meld r z x y) (meld r z x (.inl (r,j))) (meld r z x (.inl (r,l))) = 0)
      ↔ ∀ u : Mark A, blocked A c z x u = 0 := by
  have hs (j : Fin a) : meld r z x (.inl (r,j)) = x j := meld_slot r z x j
  constructor
  · intro h u
    obtain ⟨⟨⟨j,l⟩,hj⟩,⟨y,hy⟩⟩ := u
    have h' := h j l hj y hy
    rw [meld_out _ _ (not_leaf hr (hA ▸ hy)),hs,hs] at h'
    exact h'
  intro h j l hj y hy
  rw [meld_out _ _ (not_leaf hr (hA ▸ hy)),hs,hs]
  exact h (⟨(j,l),hj⟩,⟨y,hy⟩)

lemma event_iff (hr : r ∈ L) (hA : A.future = future a L)
    (Z : OptResult A) (c : Finset V → Bool) (i₀ : Fin a) (F : (Fin a → V) → Prop)
    (z : Pos q n a → V) (x : Fin a → V) :
    insertEvent p k Z c L r i₀ F (meld r z x) ↔
      F x ∧ passes p k Z L r i₀ z x ∧ ∀ u : Mark A, blocked A c z x u = 0 := by
  rw [insertEvent,show (fun j : Fin a => meld r z x (.inl (r,j))) = x
    from funext (meld_slot r z x)]
  exact and_congr_right fun _ => and_congr (profile_iff hr hA Z i₀ z x) (clear_iff hr hA c z x)

private lemma tickets_zero (Z : OptResult A) (i₀ : Fin a)
    (z : Pos q n a → V) (x : Fin a → V) (h : ¬ passes p k Z L r i₀ z x) :
    (∏ j, ticket p k Z L r i₀ j z (x j)) = 0 := by
  unfold passes at h
  obtain ⟨j,hj⟩ := not_forall.mp h
  apply prod_eq_zero (mem_univ j)
  unfold ticket check allMask at hj ⊢
  split <;> simp_all

private lemma marks_zero (c : Finset V → Bool)
    (z : Pos q n a → V) (x : Fin a → V)
    (h : ¬∀ u : Mark A, blocked A c z x u = 0) :
    (∏ u : Mark A, (1 - blocked A c z x u)) = 0 := by
  obtain ⟨j,hj⟩ := not_forall.mp h
  apply prod_eq_zero (mem_univ j)
  unfold blocked blueMark at hj ⊢
  split <;> simp_all

variable [Nonempty V]

def result (p k : ℕ) (Z : OptResult A) (c : Finset V → Bool)
    (L : Finset (Role q n)) (r : Role q n) (i₀ : Fin a)
    (x : Fin a → V) (z : Pos q n a → V) : ℝ :=
  let m := insertMap L r i₀
  let K' := relabelFac m Z.K
  let F' := relabelFac m (Z.F (energy p k))
  let P := pattern L r i₀ A.edges
  let Q := pattern L r i₀ A.faces
  let X := slot r i₀
  base K' F' P Q X z * PairStar.val (factor K' F' P Q X (ticket p k Z L r i₀)) univ x z *
      ∏ u : Mark A, (1 - blocked A c z x u)

lemma result_eq (hr : r ∈ L) (Z : OptResult A)
    (hz : Family p Z.ν Z.K (Z.F (energy p k)) A.edges A.faces)
    (c : Finset V → Bool) (i₀ : Fin a) (z : Pos q n a → V) (x : Fin a → V) :
    let m := insertMap L r i₀
    result p k Z c L r i₀ x z =
      (mulF (relabelFac m Z.K) (Copies.retained m A.edges) (meld r z x) *
      mulF (relabelFac m (Z.F (energy p k))) (Copies.retained m A.faces) (meld r z x)) *
      (∏ j, ticket p k Z L r i₀ j z (x j)) * ∏ u : Mark A, (1 - blocked A c z x u) := by
  dsimp only
  rw [full_prod hr hz.capK hz.capF i₀ x z]
  unfold result
  simp only [PairStar.val, factor, prod_mul_distrib,mul_assoc]


lemma weight_meld (hr : r ∈ L) (hA : A.future = future a L)
    (Z : OptResult A) (hz : Family p Z.ν Z.K (Z.F (energy p k)) A.edges A.faces)
    (c : Finset V → Bool) (E : Fin q → V → V → Prop) (C : Finset (Role q n))
    (gate : Gate q n a V) (i₀ : Fin a) (ξ : Fin a → Prob V)
    (F : (Fin a → V) → Prop) (W : Fin a → Fin a → V → V → ℝ)
    (z : Pos q n a → V) (x : Fin a → V) :
    let B := install p Z c E L C gate r i₀ ξ
    weight Z (energy p k) B (insertMap L r i₀) (insertPairs r W)
        (insertEvent p k Z c L r i₀ F) (meld r z x) =
      (if F x then pairProd W x else 0) * result p k Z c L r i₀ x z := by
  intro B
  have hb : B.future = A.future := rfl
  have he := event_iff (p:=p) (k:=k) hr hA Z c i₀ F z x
  unfold weight
  by_cases hv : F x
  · rw [ite_eq_left hv]
    have hcost := result_eq hr Z hz c i₀ z x
    dsimp only at hcost
    rw [hcost]
    by_cases hg : passes p k Z L r i₀ z x
    · have heq : (∏ j, ticket p k Z L r i₀ j z (x j)) = 1 :=
        prod_eq_one (fun j _ => hg j)
      rw [heq,mul_one]
      by_cases hn : ∀ u : Mark A, blocked A c z x u = 0
      · rw [ite_eq_left (he.mpr ⟨hv,hg,hn⟩)]
        have hn' : (∏ u : Mark A, (1 - blocked A c z x u)) = 1 :=
          prod_eq_one (fun u _ => by rw [hn u,sub_zero])
        rw [hn', mul_one,insert_pairs_prod Z hr (hb.trans hA) i₀ W _ (insert_subset hA hb r i₀),
          show (fun j : Fin a => meld r z x (.inl (r,j))) = x from funext (meld_slot r z x)]
        ring
      · rw [ite_eq_right (fun h => hn (he.mp h).2.2),marks_zero c z x hn,mul_zero,mul_zero]
    · rw [ite_eq_right (fun h => hg (he.mp h).2.1),tickets_zero Z i₀ z x hg,mul_zero,
        zero_mul,mul_zero]
  · rw [ite_eq_right (fun h => hv (he.mp h).1),ite_eq_right hv,zero_mul]

lemma full_average (hr : r ∈ L) (hA : A.future = future a L)
    (Z : OptResult A) (hz : Family p Z.ν Z.K (Z.F (energy p k)) A.edges A.faces)
    (c : Finset V → Bool) (E : Fin q → V → V → Prop) (C : Finset (Role q n))
    (gate : Gate q n a V) (i₀ : Fin a) (ξ : Fin a → Prob V)
    (F : (Fin a → V) → Prop) (W : Fin a → Fin a → V → V → ℝ) :
    let B := install p Z c E L C gate r i₀ ξ
    B.prior.avg (weight Z (energy p k) B (insertMap L r i₀) (insertPairs r W)
        (insertEvent p k Z c L r i₀ F)) =
      (Prob.pi ξ).avg (fun x => (if F x then pairProd W x else 0) *
        (Prob.pi (Z.ν ∘ insertMap L r i₀)).avg (result p k Z c L r i₀ x)) := by
  intro B
  let H := weight Z (energy p k) B (insertMap L r i₀) (insertPairs r W)
    (insertEvent p k Z c L r i₀ F)
  change (Prob.pi (insertPrior Z L r i₀ ξ)).avg H = _
  rw [prior_meld]
  congr 1
  funext x
  rw [← Prob.avg_const_mul]
  congr 1
  exact funext fun z => weight_meld hr hA Z hz c E C gate i₀ ξ F W z x

end R3.Pressure.Ins

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion
open Params

theorem norm_two {p : ℕ} {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    (ν : I → Prob V) (K : Fac I V) (E : Finset (Finset I)) (hp : 1000 ≤ p)
    (hs : (E.card:ℝ) ≤ (t p:ℝ)^2) (hc : ∀ e ∈ E, e.card = 2)
    (hk : BoundedFac K E (cap p))
    (hu : ∀ e ∈ E, KU ν K e (1+delta p) (sc p 500)) :
    (Prob.pi ν).avg (mulF K E) ≤ 2 := by
  have hd := drop_ready hp
  obtain ⟨b,hb,hb',hB,hH⟩ := hd.middle
  have h₂ : (E.card:ℝ) ≤ (sc p 4)^2 :=
    hs.trans (pow_le_pow_left₀ (sc_pos p 3).le (sc_mono (by omega) (by decide : 3 ≤ 4)) _)
  have h₃ : ((∅ : Finset (Finset I)).card:ℝ) ≤ (sc p 4)^3 := by
    rw [card_empty,Nat.cast_zero]
    exact pow_nonneg (sc_pos _ _).le _
  have h₁ : Mask (fun _ : I → V => (1:ℝ)) := fun _ => ⟨zero_le_one,le_rfl⟩
  have h₀ : Depends (∅ : Finset I) (fun _ : I → V => (1:ℝ)) := fun _ _ _ => rfl
  have hn (e : Finset I) (he : e ∈ E) : ¬e ⊆ ∅ := by
    intro hm
    have h := hc _ he
    simp [subset_empty.mp hm] at h
  have he := product_delete_exp ν K K E ∅ ∅ ∅ (1+(sc p 40)⁻¹) (sc p 400) (sc p 9)
    (sc p 60) (sc p 500) b b ∅ ∅ _ _ (empty_subset _) (empty_subset _)
    ⟨hc,by simp⟩ (by simp [SimpleScopes]) hk (by simp [BoundedFac])
    hd.lam hd.lam' hd.capK hd.capF hu (by simp) h₀ h₁ h₀ h₁ hn (by simpa using hn)
    (by simp) hb (by have := hd.capF; exact le_trans (by gcongr) hB)
    (by have := hd.capF; have := hd.capK; exact le_trans (by gcongr) hH)
  simp only [sdiff_empty,card_empty,Nat.add_zero,mulF,prod_empty,mul_one,Prob.avg_one] at he
  have hpow := hd.power E.card (h₂.trans (le_add_of_nonneg_right (pow_nonneg (sc_pos _ _).le _)))
  exact he.trans (by linarith only [hpow,hb',drop_margin hp])

end R3.Promotion

end

/-! The remaining single-centre projection and assembly of the marginal
fitting estimate, adapted from §3 of Hexagon 2612.02598v2. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Fitting
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {Q : Prob (I → V)} {i : I} {O S : Finset I}
  {E A : Finset (Finset I)} {m M : ℝ} {f : (I → V) → ℝ}

lemma Setup.only_star (s : Setup Q O E m M) (hA : A ⊆ E) (ho : O = univ.erase i)
    (x : I → V) :
    sectionAt i (mulF (kernel Q) A) x = PairStar.val (row Q A i) (leaves A i) x := by
  have hr : A ⊆ E ∪ pairs O := hA.trans subset_union_left
  have hem : without A i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he,hi⟩ := mem_filter.mp he
    apply s.free e (hA he)
    rw [ho]
    intro j hj
    exact mem_erase.mpr ⟨fun heq => hi (heq ▸ hj),mem_univ _⟩
  funext w
  rw [sectionAt,s.incident hr i,hem,show mulF (kernel Q) ∅ (Function.update x i w) = 1
    by simp [mulF],one_mul,Function.update_self]
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Ne.symm (s.leaf_ne hr hj))]

lemma Setup.single_centre [Nonempty V] (s : Setup Q O E m M)
    (hS : S ∈ roots O E) (ho : O = univ.erase i) (hi : i ∈ S)
    (hf : Depends S f) (hm : Mask f) :
    (1-(m^40)⁻¹)*Q.avg f - Real.exp (-(M^10)) ≤ W (graph Q O E) f := by
  let g := fun x => localK Q E S x * f x
  let A := E.erase S
  have hg : Cap M S g := s.local_cap hm hf
  have hc : (independent Q).avg (weight Q O i g) = Q.avg f := by
    rw [weight_sum Q ho hg,ker_shrink Q O hg.1]
    refine Eq.trans ?_ (ker_test Q hf)
    apply avg_congr
    intro x hx
    unfold g
    rw [← mul_assoc,s.toFrame.recover_root hS hx]
  have ht : (independent Q).avg (fun x => weight Q O i g x * starMean Q A i g x) =
      W (graph Q O E) f := by
    have hdep : Depends (univ.erase i) (kernel Q O) := by rw [← ho];exact Opt.kernel_dep _ _
    have h := tilt_change Q hdep (fun x => (hg.2 x).1) (mulF (kernel Q) A)
    refine Eq.trans ?_ (h.symm.trans ?_)
    · apply avg_congr
      intro x _
      rw [s.only_star (show A ⊆ E from erase_subset _ _) ho x]
      rfl
    · rw [W_graph]
      apply avg_congr
      intro x _
      unfold g A
      rw [remove_local Q E S]
      ring
  exact (hc ▸ s.star_floor hS ho hi hg).trans_eq ht

lemma single_compl (h : (univ \ O).card = 1) :
    ∃ i, O = univ.erase i := by
  obtain ⟨i,hi⟩ := card_eq_one.mp h
  refine ⟨i,?_⟩
  ext j
  have he : j ∈ univ \ O ↔ j ∈ ({i} : Finset I) := by rw [hi]
  simp at he ⊢
  tauto

lemma Setup.low [Nonempty V] (s : Setup Q O E m M) : Low Q O E m M := by
  intro U hu f hf hm
  rcases s.kind with ho|ho
  · subst O
    exact s.no_old_bound hu hf hm
  obtain ⟨i,hi⟩ := single_compl ho
  by_cases h : i ∈ U
  · exact s.single_centre hu hi h hf hm
  have hsub : U ⊆ O := by
    rw [hi]
    intro j hj
    exact mem_erase.mpr ⟨fun he => h (he ▸ hj),mem_univ _⟩
  exact s.inside hsub hf hm

theorem kernel_ready : KernelReady := by
  intro I V _ _ _ _ Q O E m M s
  exact s.ready s.low

end R3.Fitting

end

/-! Uniform transfer of the packet mass to a copied trial.
This uses the product estimate only as a hypothesis. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure
open Params
namespace Ins
open PacketAttach

variable {q n a p k : ℕ} {L : Finset (Role q n)} {r : Role q n}
  {V : Type} [Fintype V] [Nonempty V] {A : OptProblem (Pos q n a) V}

private lemma charge {Z : OptResult A} (hr : r ∈ L) (hA : A.future = future a L)
    (c : Finset V → Bool) (i₀ : Fin a) (ξ : Fin a → Prob V)
    (F : (Fin a → V) → Prop) (W : Fin a → Fin a → V → V → ℝ)
    (E : Fin q → V → V → Prop) (hpacket : Packet p k Z c E r i₀ ξ F W)
    (v : Mark A) :
    let m := insertMap L r i₀
    let M := packetMask F W (cap p)
    (Prob.pi ξ).avg (fun x => M x *
      response ((Z.ν ∘ m) v.2) (pairAt (relabelFac m Z.K) (slot r i₀) v.2)
        (blueMark c) (x v.1.val.1) (x v.1.val.2)) ≤
        5 * cost p * (Prob.pi ξ).avg M := by
  dsimp only
  simp only [tag_price hr hA v.2.property Z i₀ (blueMark c)]
  have he : cost p = leafCost p := by unfold cost leafCost; rw [one_div]; norm_num
  rw [he]
  exact hpacket.2.2.2 _ _ v.1.property

private lemma transfer (hp : Size p) (hP : ProductEstimate p) (hpkt : Estimate p)
    {Z : OptResult A} (hk : k ≤ p)
    (hz : Family p Z.ν Z.K (Z.F (energy p k)) A.edges A.faces)
    (hr : r ∈ L) (hA : A.future = future a L)
    (c : Finset V → Bool) (E : Fin q → V → V → Prop)
    (i₀ : Fin a) (ξ : Fin a → Prob V) (F : (Fin a → V) → Prop)
    (W : Fin a → Fin a → V → V → ℝ) (hpacket : Packet p k Z c E r i₀ ξ F W)
    (hd : ∀ j v, 0 < (ξ j).w v → 1-small p ≤ leafDensity p k Z L r i₀ v)
    (ht : ∀ j, OptTests p k Z (Function.update Z.ν (slot r i₀) (ξ j))) :
    Real.exp (-(dCost p k))/8 ≤ (Prob.pi ξ).avg
      (fun x => (if F x then pairProd W x else 0) *
        (Prob.pi (Z.ν ∘ insertMap L r i₀)).avg (result p k Z c L r i₀ x)) := by
  let m := insertMap L r i₀
  let K := relabelFac m Z.K
  let B := relabelFac m (Z.F (energy p k))
  let P := pattern L r i₀ A.edges
  let Q := pattern L r i₀ A.faces
  let X := slot r i₀
  let R := dCost p k + (a:ℝ)^2*cap p + 10
  have hf : Family p (Z.ν ∘ m) K B P Q :=
    (hz.retain m hz.size).trimmed (one r i₀)
  have ht' (j : Fin a) : Tests p (Function.update (Z.ν ∘ m) X (ξ j)) K B P Q :=
    shifted_tests hz m (fun _ hu => map_eq_slot hr hu) ⟨(ht j).ku,(ht j).fu⟩
  have ha : a ≤ t p := by
    have hle := Fintype.card_le_of_injective (slot (a:=a) r) (slot_inj r)
    rw [Fintype.card_fin] at hle
    exact hle.trans hz.size
  have hR₁ : 1 ≤ R := by
    have h0 : 0 < cap p := sc_pos _ _
    unfold R
    linarith only [d_one p k, mul_nonneg (sq_nonneg (a:ℝ)) h0.le]
  have hR₂ : R ≤ errorExp p + 10 := add_le_add (hp.expn k hk a ha) le_rfl
  have hW : Mask (packetMask F W (cap p)) :=
    packetMask_mask F (sc_mono hp.pos (by decide : 280 ≤ 400)) hpacket.2.1
  have hmember (v : Mark A) : v.2.val ≠ X ∧ {X,v.2.val} ∈ P ∧ v.1.val.1 ≠ v.1.val.2 := by
    obtain ⟨hn,he⟩ := tag_scope hr hA v.2.property i₀
    exact ⟨hn,he,v.1.property⟩
  apply packetMask_gain (Prob.pi ξ) F W (cap p) (dCost p k)
    (fun x => (Prob.pi (Z.ν ∘ m)).avg (result p k Z c L r i₀ x)) hpacket.2.2.1
  exact hpkt (Z.ν ∘ m) ξ K B P Q X (ticket p k Z L r i₀) (packetMask F W (cap p))
    (fun v : Mark A => v.2.val) (fun v => v.1.val.1) (fun v => v.1.val.2)
    (fun _ => blueMark c) R hz.size (by simpa using ha) (mk_card A hz.size ha)
    hR₁ hR₂ hf.simple hf.capK hf.capF hf.tests ht'
    (fun _ z v => check_bd (p:=p) (k:=k) Z L r i₀ (Function.update z X v)) hW hmember
    (fun _ y v w => blueMark_bd c y v w) (center_close hp.toScale hP hf X)
    hd (charge hr hA c i₀ ξ F W E hpacket)

end Ins

def InsertMassAt (p : ℕ) : Prop :=
  ∀ {q n a k : ℕ} {V : Type} [Fintype V] [Nonempty V]
    {A : OptProblem (Pos q n a) V} (Z : OptResult A),
    1 ≤ k → k ≤ p → 2 ≤ a → Post p k Z → OptEstimates p k Z →
    ∀ (c : Finset V → Bool) (E : Fin q → V → V → Prop)
      (L C : Finset (Role q n)) (gate : Gate q n a V) (r : Role q n) (i₀ : Fin a),
    r ∈ L → A.future = future a L → A.α (slot r i₀) = alphaOne p k →
    GoodMass p k Z L {r} 1 →
    ∃ S : V → Prop, (Z.ν (slot r i₀)).mass (fun x => ¬ S x) ≤ leafTol p ∧
      ∀ ξ : Fin a → Prob V,
      (∀ i, (ξ i).dom (rCost p k + 2) (Z.ν (slot r i₀))) →
      (∀ i x, 0 < (ξ i).w x → S x) →
      ∀ F W, Packet p k Z c E r i₀ ξ F W →
        let B := install p Z c E L C gate r i₀ ξ
        Real.exp (-(dCost p k))/8 ≤ B.prior.avg
          (weight Z (energy p k) B (insertMap L r i₀)
            (insertPairs r W) (insertEvent p k Z c L r i₀ F))

theorem insert_mass : ∀ᶠ p : ℕ in atTop, ProductEstimate p → InsertMassAt p := by
  filter_upwards [Ins.sizes,PacketAttach.packet_attach] with p hp hpkt
  intro hP q n a k V _ _ A Z _ hk _ hZ ho c E L C gate r i₀ hr hA hrate hgood
  have hz := Ins.opt_family hZ ho (hp.face k hk)
  obtain ⟨S,hS,hpass,hshift⟩ := Ins.screen hp hP hz ho hr hA hgood i₀ hrate
  refine ⟨S,hS,?_⟩
  intro ξ hdom hs F W hpacket
  dsimp only
  rw [Ins.full_average hr hA Z hz c E C gate i₀ ξ F W]
  exact Ins.transfer hp hP hpkt hk hz hr hA c E i₀ ξ F W hpacket
    (fun j v hv => hpass v (hs j v hv)) (fun j => hshift _ (hdom j) (hs j))

end R3.Pressure

end
