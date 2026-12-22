import Conjectures.Goldbach.ZwsAllSpectral.Blend01
import Conjectures.Goldbach.ZwsAllSpectral.PartB02
import Conjectures.Goldbach.ZwsAllSpectral.PartB03b
import Conjectures.Goldbach.ZwsAllSpectral.PartB03
import Conjectures.Goldbach.ZwsAllSpectral.PartB04
import Conjectures.Goldbach.ZwsAllSpectral.PartA01
import Conjectures.Goldbach.ZwsAllSpectral.PartB01
import Conjectures.Goldbach.ZwsAll.Batch30
import Conjectures.Goldbach.ZwsAllSpectral.PartB03c

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- LoghatBlendLocal -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
namespace Blend
open SpectralChen.Intervals.Rows.Ordered
variable {c : Cell} {Z v : ℝ} {r s t : ℕ}
set_option maxHeartbeats 1200000 in
theorem Region.local_bound (h : Region c N Z v) {K : ℕ → ℕ → ℝ}
    (hK : ∀ q ∈ shortPrimes N Z v, ∀ m, 0 ≤ K q m)
    (hF : ∀ t ∈ rows .first N (exp Z), ∀ q ∈ shortPrimes N Z v,
      ∀ r ∈ c.long, ∀ s ∈ c.long, q*r*s = N-t →
      ChenLoghat.weight N t ≠ 0 → ChenLoghat.weight N t / 4 ≤ K q (N-t)) :
    charge N (exp Z) (ramp c) ≤ ∑ q ∈ shortPrimes N Z v, flow1 c q (K q) := by
  let F : ℕ → ℕ → ℝ := fun q m =>
    if ∃ r ∈ c.long, ∃ s ∈ c.long, q*r*s = m then K q m else ChenLoghat.weight N (N-m) / 4
  have hf : ∀ q ∈ shortPrimes N Z v, ∀ m, 0 ≤ F q m := by
    intro q hq m
    exact ite_nonneg (hK q hq m) (div_nonneg (ChenLoghat.weight_nonneg _ _) (by norm_num))
  have ht : ∀ t ∈ rows .first N (exp Z), ∀ q ∈ shortPrimes N Z v,
      ChenLoghat.weight N t ≠ 0 → ChenLoghat.weight N t / 4 ≤ F q (N-t) := by
    intro t ht q hq hw
    unfold F
    split
    · rename_i he
      obtain ⟨r,hr,s,hs,he⟩ := he
      exact hF t ht q hq r hr s hs he hw
    rw [Nat.sub_sub_self (mem_rows.mp ht).1.le]
  apply (h.mixed hf ht).trans_eq
  refine sum_congr rfl fun q _ => sum_congr rfl fun r hr => sum_congr rfl fun s hs => ?_
  dsimp only [F]
  rw [ite_eq_left (show ∃ u ∈ c.long, ∃ w ∈ c.long, q*u*w = q*r*s from ⟨r,hr,s,hs,rfl⟩)]
set_option maxHeartbeats 1200000 in
theorem Region.local_split (h : Region c N Z v) {w : ℝ} {K : ℕ → ℕ → ℝ} {H : ℕ → ℝ}
    (hw : w ≤ v) (hK : ∀ q ∈ shortPrimes N Z w, ∀ m, 0 ≤ K q m)
    (hF : ∀ t ∈ rows .first N (exp Z), ∀ q ∈ shortPrimes N Z w,
      ∀ r ∈ c.long, ∀ s ∈ c.long, q*r*s = N-t →
      ChenLoghat.weight N t ≠ 0 → ChenLoghat.weight N t / 4 ≤ K q (N-t))
    (hH : Target N (exp Z) H) :
    charge N (exp Z) (ramp c) ≤
      (∑ q ∈ shortPrimes N Z w, flow1 c q (K q)) + moment c N (wing N Z w v) H := by
  let F : ℕ → ℕ → ℝ := fun q => if log q ≤ w then K q else shadow c N H
  have hs : (shortPrimes N Z v).filter (fun q : ℕ => log q ≤ w) = shortPrimes N Z w := by
    ext q
    simp only [shortPrimes,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2.2⟩,fun h => ⟨⟨h.1,h.2.1.trans hw,h.2.2⟩,h.2.1⟩⟩
  apply le_of_le_of_eq (h.local_bound (K:=F) ?_ ?_)
  · unfold moment wing
    rw [←hs,sum_filter,sum_filter,←sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    unfold F
    by_cases he : log q ≤ w
    · simp [he,not_lt.mpr he]
    simp [he,lt_of_not_ge he]
  · intro q hq m
    unfold F
    split
    · rename_i h'
      exact hK q (by rw [←hs];exact mem_filter.mpr ⟨hq,h'⟩) _
    exact shadow_nonneg hH.1 _ _ _
  intro t ht q hq r hr s hs' he hn
  unfold F
  split
  · rename_i h'
    exact hF t ht q (by rw [←hs];exact mem_filter.mpr ⟨hq,h'⟩) r hr s hs' he hn
  exact hH.shadow_bound h.upper ht hn
end Blend
end ChenLoghat
end
end

/- LoghatFrameBill -/
section
noncomputable section
namespace Second.Frames.Window
open Finset Real
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (g g_pos)
open ChenLoghat.Wide.Mixed (poly poly_zero poly_sandwich main)
open scoped Classical
variable {p q n m N : ℕ} {s : Finset ℕ} {P : List ℕ} {c : Board}
open SpectralChen.Intervals.Rows (rows mem_rows)
open ChenLoghat.Blend (shortPrimes flow1 shadow shadow_nonneg)
open ChenLoghat.WindowWide (kernel kernel_nonneg)
variable {t r l U : ℕ} {cap : ℝ}
set_option maxHeartbeats 2100000 in
structure Setup (c : Board) (N : ℕ) (s : Finset ℕ) (P : List ℕ) (U : ℕ) (cap : ℝ) : Prop where
  unique : P.Nodup
  primes : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ p ≤ U ∧ p ∉ s
  base : ∀ p ∈ s, p.Prime ∧ 3 ≤ p ∧ p ≤ U ∧ (p:ℝ) ≤ c.z
  cut : (U:ℝ) ≤ exp (c.window.Y-c.window.h)
  limit : 4*U ≤ N
  positive : 1 ≤ cap
  repr : ∀ q ∈ c.short N, cap * c.gain q = adjust P q
set_option maxHeartbeats 2100000 in
def trial (N : ℕ) (s : Finset ℕ) (P : List ℕ) (n : ℕ) :=
  if n ≤ N ∧ (N-n).Coprime (level s) then markup N n P / retain N P else 0
set_option maxHeartbeats 2100000 in
def bill (c : Board) (N : ℕ) (s : Finset ℕ) (P : List ℕ) (q n : ℕ) :=
  adjust P q * shadow c.window N (trial N s P) n
namespace Setup
variable (h : Setup c N s P U cap)
include h
set_option maxHeartbeats 2100000 in
lemma three : ∀ p ∈ P, 3 ≤ p := fun p hp => (h.primes p hp).2.1
set_option maxHeartbeats 2100000 in
lemma trial_nonneg (n : ℕ) : 0 ≤ trial N s P n := by
  unfold trial
  split
  · rename_i he
    exact div_nonneg (markup_nonneg h.three he.1) (retain_pos N h.three).le
  exact le_rfl
set_option maxHeartbeats 2100000 in
lemma bill_nonneg (q n : ℕ) : 0 ≤ bill c N s P q n :=
  mul_nonneg (zero_le_one.trans (adjust_at_least h.three q))
    (shadow_nonneg h.trial_nonneg _ _ _)
set_option maxHeartbeats 2100000 in
lemma long_min (hr : r ∈ c.long) : U < r := by
  exact_mod_cast (show (U:ℝ) < r from h.cut.trans_lt (c.window.long_gt hr))
set_option maxHeartbeats 2100000 in
lemma unit {t : ℕ} (ht : t.Prime) (hlt : U < t) : t.Coprime (level s) := by
  rw [level,Nat.coprime_prod_right_iff]
  intro p hp
  have hh := h.base p hp
  exact (Nat.coprime_primes ht hh.1).mpr (hh.2.2.1.trans_lt hlt).ne'
set_option maxHeartbeats 2100000 in
lemma paid {r l t : ℕ} (ht : t ∈ rows .first N c.z)
    (hq : q ∈ c.short N) (hr : r ∈ c.long) (hl : l ∈ c.long)
    (hm : q*r*l = N-t) (hw : ChenLoghat.weight N t ≠ 0) :
    1 ≤ adjust P q * trial N s P (N-t) := by
  obtain ⟨hlt,hp,_⟩ := mem_rows.mp ht
  have hU : U < t := by have := h.limit;have := (ChenLoghat.weight_support hw).1;omega
  have hd := h.unit hp hU
  have hn : ¬ q ∣ N := (mem_filter.mp hq).2.2
  have hdiv : q ∣ N-t := by rw [←hm,mul_assoc];exact dvd_mul_right _ _
  have hrp := (mem_filter.mp hr).2.1
  have hlp := (mem_filter.mp hl).2.1
  have h₁ : ∀ p ∈ P, p ≠ q → ¬ p ∣ N-t := by
    rw [←hm]
    exact isolated (fun p h' => ⟨(h.primes p h').1,
      (h.primes p h').2.2.1.trans_lt (h.long_min hr),
      (h.primes p h').2.2.1.trans_lt (h.long_min hl)⟩) (c.short_prime N q hq) hrp hlp
  have h₂ : ∀ p ∈ P, ¬ p ∣ N-(N-t) := by
    rw [Nat.sub_sub_self hlt.le]
    exact product_avoid (fun p h' => ⟨(h.primes p h').1,(h.primes p h').2.2.1.trans_lt hU⟩) hp
  rw [trial,Nat.sub_sub_self hlt.le,ite_eq_left ⟨Nat.sub_le N t,hd⟩,←mul_div_assoc,
    one_le_div (retain_pos N h.three)]
  exact retained_bound h.unique h.three (Nat.sub_le N t) hn hdiv h₁ h₂
set_option maxHeartbeats 2100000 in
lemma covers (hb : log N ≤ c.b) (ht : t ∈ rows .first N c.z)
    (hq : q ∈ c.short N) (hr : r ∈ c.long) (hl : l ∈ c.long)
    (hm : q*r*l = N-t) (hw : ChenLoghat.weight N t ≠ 0) :
    ChenLoghat.weight N t / 4 ≤ bill c N s P q (N-t) := by
  obtain ⟨hlt,hp,_⟩ := mem_rows.mp ht
  have h₀ := ChenLoghat.WindowWide.weight_le c.bpos hb hlt hp
  have h₁ := h.paid ht hq hr hl hm hw
  have hk := kernel_nonneg c.window.bmin.le ((↑(N-t:ℕ):ℝ)/N)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg c.bpos.le hk)
  unfold bill ChenLoghat.Blend.shadow
  change ChenLoghat.weight N t / 4 ≤ adjust P q *
    (c.b / 4 * kernel c.b ((↑(N-t:ℕ):ℝ)/N) * trial N s P (N-t))
  linarith only [h₀,h₂]
end Setup
end Second.Frames.Window
end
end

/- LoghatFrameLabels -/
section
noncomputable section
namespace Second.Frames.Window
open Finset Real
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (g g_pos)
open ChenLoghat.Wide.Mixed (poly poly_zero poly_sandwich main)
open scoped Classical
variable {p q n m N : ℕ} {s : Finset ℕ} {P : List ℕ} {c : Board}
variable {d : Finset ℕ} {U : ℕ} {cap : ℝ}
set_option maxHeartbeats 2100000 in
lemma outside {s : Finset ℕ} (h : ∀ p ∈ s, p.Prime)
    (hp : p.Prime) (hne : p ∉ s) : p.Coprime (level s) := by
  rw [level,Nat.coprime_prod_right_iff]
  intro q hq
  exact (Nat.coprime_primes hp (h q hq)).mpr (fun he => hne (he ▸ hq))
set_option maxHeartbeats 2100000 in
lemma level_empty : level ∅ = 1 := by simp [level]
set_option maxHeartbeats 2100000 in
lemma level_single : level {p} = p := by simp [level]
set_option maxHeartbeats 2100000 in
lemma level_pair (h : p ≠ q) : level {p,q} = p*q := by simp [level,h]
set_option maxHeartbeats 2100000 in
lemma cancel_one (hp : p.Prime) (h₃ : 3 ≤ p) (ha : ¬ p ∣ N) :
    factor N p * localH p * (p.totient:ℝ) = 1 := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast h₃
  have h₁ : (p:ℝ)-1 ≠ 0 := by linarith
  have h₂ : 0 < (p:ℝ)-2 := by linarith
  have ht : √((p:ℝ)-2) ≠ 0 := (Real.sqrt_pos.mpr h₂).ne'
  rw [factor,ite_eq_right ha,localH,Nat.totient_prime hp,Nat.cast_sub hp.pos,Nat.cast_one]
  field_simp
set_option maxHeartbeats 2100000 in
lemma cancel_weight (d : Finset ℕ) (hd : ∀ p ∈ d, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N) :
    (∏ p ∈ d, factor N p) * singleWeight d ∅ * ((level d).totient:ℝ) = 1 := by
  rw [show singleWeight d ∅ = ∏ p ∈ d, localH p by simp [singleWeight,colH]]
  induction d using Finset.induction_on with
  | empty => simp [level]
  | @insert p d hm ih =>
    have he : ∀ p ∈ d, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N := fun p hp =>
      hd p (mem_insert_of_mem hp)
    obtain ⟨hp,h₃,ha⟩ := hd p (mem_insert_self _ _)
    have hu := outside (fun _ h => (he _ h).1) hp hm
    have hl : level (insert p d) = p*level d := by simp [level,hm]
    rw [prod_insert hm,prod_insert hm,hl,Nat.totient_mul hu,Nat.cast_mul]
    convert congrArg₂ (· * ·) (cancel_one hp h₃ ha) (ih he) using 1 <;> ring
namespace Setup
variable (h : Setup c N s P U cap)
include h
set_option maxHeartbeats 2100000 in
lemma sample_unit : ∀ i ∈ c.sample N, (Cell.prod i).Coprime (level s) := by
  intro i hi
  obtain ⟨hq,hs⟩ := mem_product.mp hi
  obtain ⟨hr,ht⟩ := mem_product.mp hs
  have hp := c.short_prime N _ hq
  have hqz : c.z < (i.1:ℝ) := (mem_filter.mp (mem_filter.mp hq).1).2.2
  have hq' := outside (fun p hp => (h.base p hp).1) hp
    (fun h' => hqz.not_ge (h.base _ h').2.2.2)
  unfold Cell.prod
  exact (hq'.mul_left (h.unit (mem_filter.mp hr).2.1 (h.long_min hr))).mul_left
    (h.unit (mem_filter.mp ht).2.1 (h.long_min ht))
set_option maxHeartbeats 2100000 in
lemma long_coprime (hd : d ⊆ P.toFinset) :
    ∀ r ∈ c.long, r.Coprime (level s*level (d∪∅)) := by
  intro r hr
  have hp := (mem_filter.mp hr).2.1
  have hu := h.long_min hr
  rw [union_empty,Nat.coprime_mul_iff_right]
  refine ⟨h.unit hp hu,?_⟩
  rw [level,Nat.coprime_prod_right_iff]
  intro p hh
  have hm := h.primes p (List.mem_toFinset.mp (hd hh))
  exact (Nat.coprime_primes hp hm.1).mpr (hm.2.2.1.trans_lt hu).ne'
set_option maxHeartbeats 2100000 in
lemma label (hd : d ⊆ P.toFinset) (hl : level d ≤ U^2)
    (ha : ∀ p ∈ d, ¬ p ∣ N) : d ∈ labels (level s) N (U^2) := by
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,hl⟩
  intro p hp
  obtain ⟨hpr,h3,hU,hns⟩ := h.primes p (List.mem_toFinset.mp (hd hp))
  have hc := outside (fun p hp => (h.base p hp).1) hpr hns
  have htt : p ≤ U^2 := hU.trans (Nat.le_self_pow (by decide) _)
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le htt),hpr,h3,
    fun hh => (hpr.dvd_mul.mp hh).elim (hpr.coprime_iff_not_dvd.mp hc) (ha _ hp)⟩
end Setup
end Second.Frames.Window
end
end

/- LoghatFrameEval -/
section
noncomputable section
namespace Second.Frames.Window
open Finset Real
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (g g_pos)
open ChenLoghat.Wide.Mixed (poly poly_zero poly_sandwich main)
open scoped Classical
variable {p q n m N : ℕ} {s : Finset ℕ} {P : List ℕ} {c : Board}
open SpectralChen.Intervals.Rows.Ordered.Cell (Triple)
open ChenLoghat.Blend (shadow flow1)
open ChenLoghat.WindowWide (kernel)
set_option maxHeartbeats 2100000 in
def eval (c : Board) (N : ℕ) (s : Finset ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ c.sample N, maskedWeight c N (level s) (baseAlpha s N) i * f (Cell.prod i)
set_option maxHeartbeats 2100000 in
lemma eval_sum (c : Board) (N : ℕ) (s : Finset ℕ) (P : List ℕ) (f : ℕ → ℕ → ℝ) :
    eval c N s (fun n => (P.map (fun p => f p n)).sum) =
      (P.map fun p => eval c N s (f p)).sum := by
  induction P with
  | nil => simp [eval]
  | cons p P ih =>
    simp only [List.map_cons,List.sum_cons,eval,mul_add,sum_add_distrib] at ih ⊢
    rw [ih]
set_option maxHeartbeats 2100000 in
lemma eval_pairs (c : Board) (N : ℕ) (s : Finset ℕ) (P : List ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    eval c N s (fun n => pairs (fun p q => f p q n) P) =
      pairs (fun p q => eval c N s (f p q)) P := by
  induction P with
  | nil => simp [pairs,eval]
  | cons p P ih =>
    change eval c N s (fun n => (P.map (fun q => f p q n)).sum + pairs (fun a b => f a b n) P) = _
    have hh := eval_sum c N s P (f p)
    simp only [eval,mul_add,sum_add_distrib] at ih hh ⊢
    rw [ih,hh,pairs]
set_option maxHeartbeats 2100000 in
lemma eval_add (c : Board) (N : ℕ) (s : Finset ℕ) (f h : ℕ → ℝ) :
    eval c N s (fun n => f n + h n) = eval c N s f + eval c N s h := by
  simp only [eval,mul_add,sum_add_distrib]
set_option maxHeartbeats 2100000 in
lemma eval_const (c : Board) (N : ℕ) (s : Finset ℕ) (a : ℝ) :
    eval c N s (fun _ => a) = a * jointGram c N s ∅ ∅ := by
  simp only [eval,jointGram,gram,column,prod_empty,mul_one,mul_sum]
  exact sum_congr rfl fun _ _ => mul_comm _ _
set_option maxHeartbeats 2100000 in
lemma eval_lin (c : Board) (N : ℕ) (s : Finset ℕ) (p : ℕ) (a : ℝ) :
    eval c N s (fun n => a * deviation N n p) =
      a * (factor N p * jointGram c N s {p} ∅) := by
  simp only [eval,jointGram,gram,column,prod_empty,prod_singleton,mul_sum,deviation]
  exact sum_congr rfl fun _ _ => by ring
set_option maxHeartbeats 2100000 in
lemma eval_pair (c : Board) (N : ℕ) (s : Finset ℕ) (h : p ≠ q) :
    eval c N s (fun n => deviation N n p * deviation N n q) =
      factor N p * factor N q * jointGram c N s {p,q} ∅ := by
  simp only [eval,jointGram,gram,column,prod_empty,prod_pair h,mul_sum,deviation]
  exact sum_congr rfl fun _ _ => by ring
set_option maxHeartbeats 2100000 in
lemma split_markup (c : Board) (N : ℕ) (s : Finset ℕ) (P : List ℕ) :
    eval c N s (fun n => markup N n P) =
      main 2 P * jointGram c N s ∅ ∅ +
        lin P (1-σ P) (fun p => factor N p * jointGram c N s {p} ∅) +
        pairs (fun p q => eval c N s
          (fun n => deviation N n p * deviation N n q)) P := by
  have he : (fun n => markup N n P) = fun n =>
      main 2 P + lin P (1-σ P) (deviation N n) +
      pairs (fun p q => deviation N n p * deviation N n q) P := by
    funext n;exact translated P (deviation N n)
  rw [he,eval_add,eval_add,eval_const,
    eval_pairs c N s P (fun p q n => deviation N n p * deviation N n q)]
  unfold lin
  rw [eval_sum c N s P (fun p n => (1-σ P+g p) * deviation N n p)]
  simp_rw [eval_lin]
set_option maxHeartbeats 2100000 in
lemma alpha_pos (N : ℕ) (hs : ∀ p ∈ s, 3 ≤ p) : 0 < baseAlpha s N := by
  apply prod_pos
  intro p hp
  have hh : (3:ℝ) ≤ p := by exact_mod_cast hs p hp
  unfold maskAlpha
  split
  · exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  exact one_pos
set_option maxHeartbeats 2100000 in
lemma trial_eq (hN : 0 < N) (hs : ∀ p ∈ s, 3 ≤ p)
    (hP : ∀ p ∈ P, 3 ≤ p) (c : Board) :
    c.L N (trial N s P) = baseAlpha s N * ((N:ℝ)/6) / retain N P *
      eval c N s (fun n => markup N n P) := by
  have ha := alpha_pos N hs
  have hR := retain_pos N hP
  unfold Board.L eval
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hn : Cell.prod i ≤ N
  · unfold trial maskedWeight
    simp only [hn,true_and]
    split
    · field_simp
    simp
  rw [c.density_zero hN (not_le.mp hn).le]
  simp [maskedWeight,c.density_zero hN (not_le.mp hn).le]
set_option maxHeartbeats 2100000 in
lemma Setup.sum_bill {U : ℕ} {cap : ℝ} (h : Setup c N s P U cap) (hN : 0 < N) :
    (∑ q ∈ c.short N, flow1 c.window q (bill c N s P q)) =
      cap * (baseAlpha s N * ((N:ℝ)/6) / retain N P *
        eval c N s (fun n => markup N n P)) := by
  rw [←trial_eq hN (fun _ hp => (h.base _ hp).2.1) h.three c,Board.expand,mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [←mul_assoc,h.repr q hq]
  simp only [bill,flow1,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end Second.Frames.Window
end
end

/- LoghatFrameShelf -/
section
noncomputable section
namespace Second.Frames.Window
open Finset Real
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (g g_pos)
open ChenLoghat.Wide.Mixed (poly poly_zero poly_sandwich main)
open scoped Classical
variable {p q n m N : ℕ} {s : Finset ℕ} {P : List ℕ} {c : Board}
open SpectralChen.Intervals.Fourier (mass spacing)
variable {U : ℕ} {cap : ℝ}
set_option maxHeartbeats 2100000 in
structure Shelf (c : Board) (N : ℕ) (s : Finset ℕ) (a B J u β : ℝ)
    (R₂ R₄ : Finset s → ℝ) : Prop where
  npos : 0 < N
  zstart : 2 ≤ c.z
  lower : a ≤ log N
  bnn : 0 ≤ B
  jnn : 0 ≤ J
  unn : 0 ≤ u
  βnn : 0 ≤ β
  r2 : ∀ t, 2*J ≤ R₂ t
  r4 : ∀ t, 0 ≤ R₄ t
  moments2 : ∀ t : Finset s, (∑ ψ : DirichletCharacter ℂ (level (blockPrimes t)),
    (B+J*log (ψ.conductor:ℝ))^2) ≤ ((level (blockPrimes t)).totient:ℝ)*(R₂ t)^2
  moments4 : ∀ t : Finset s, (∑ ψ : DirichletCharacter ℂ (level (blockPrimes t)),
    (B+J*log (ψ.conductor:ℝ))^4) ≤ ((level (blockPrimes t)).totient:ℝ)*(R₄ t)^2
  control : ∀ d, c.T5 d J B
  mass_le : mass (c.short N) ≤ u
  spacing_le : spacing (c.short N) c.Q ≤ β * exp c.endpoint
set_option maxHeartbeats 2100000 in
def expense (c : Board) (a J u β : ℝ) (R₂ R₄ : Finset s → ℝ) (k : ℕ) :=
  (3*c.b/2)*exp (-a/2)*fullBlockCost J u β c.endpoint R₂ R₄ k
variable {a B J u β : ℝ} {R₂ R₄ : Finset s → ℝ} {d : Finset ℕ}
namespace Shelf
variable (x : Shelf c N s a B J u β R₂ R₄) (h : Setup c N s P U cap)
include x in
set_option maxHeartbeats 2100000 in
lemma r2nn (t : Finset s) : 0 ≤ R₂ t :=
  le_trans (mul_nonneg (by norm_num) x.jnn) (x.r2 t)
include x h in
set_option maxHeartbeats 2100000 in
lemma expense_nn (k : ℕ) : 0 ≤ expense c a J u β R₂ R₄ k := by
  exact mul_nonneg (mul_nonneg (by have := c.bpos;positivity) (exp_pos _).le)
    (fullBlockCost_nonneg (fun p hp => (h.base p hp).2.1) x.jnn x.r2nn _)
include x h in
set_option maxHeartbeats 2100000 in
lemma entries (hU : 1 ≤ U) (hd : d ⊆ P.toFinset) (hl : level d ≤ U^2) :
    |(∏ p ∈ d, factor N p) * jointGram c N s d ∅ -
      (if d = ∅ then principalOrdered c N ∅ else 0)| ≤
        expense c a J u β R₂ R₄ (level d) := by
  by_cases ha : ∀ p ∈ d, ¬ p ∣ N
  · have h0 : (∅:Finset ℕ) ∈ labels (level s) N (U^2) :=
      h.label (empty_subset _) (by rw [level_empty];exact one_le_pow₀ hU) (by simp)
    have hb := full_joint_bound c c.response x.npos (fun p hp => (h.base p hp).1)
      (fun p hp => (h.base p hp).2.1) (h.label hd hl ha) h0 x.zstart
      x.lower x.bnn x.jnn x.unn x.βnn R₂ R₄ x.r2 x.r2nn x.r4 x.moments2 x.moments4
      h.sample_unit (h.long_coprime hd) x.control x.mass_le x.spacing_le
    have hc : ∀ p ∈ d, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N := fun p hp =>
      ⟨(h.primes p (List.mem_toFinset.mp (hd hp))).1,
        h.three p (List.mem_toFinset.mp (hd hp)),ha p hp⟩
    have hh : 0 ≤ ∏ p ∈ d, factor N p :=
      prod_nonneg fun p hp => factor_nonneg N (hc p hp).2.1
    have he : (if d = ∅ then principalOrdered c N ∅ else 0) =
        (∏ p ∈ d, factor N p) * (if d = ∅ then principalOrdered c N d else 0) := by
      by_cases he : d = ∅ <;> simp [he]
    rw [he,←mul_sub,abs_mul,abs_of_nonneg hh]
    apply (mul_le_mul_of_nonneg_left hb hh).trans_eq
    rw [union_empty]
    have hw := cancel_weight d hc
    have eq := congrArg (· * expense c a J u β R₂ R₄ (level d)) hw
    rw [one_mul] at eq
    refine Eq.trans ?_ eq
    unfold expense
    ring
  push Not at ha
  obtain ⟨p,hp,ha⟩ := ha
  have he : d ≠ ∅ := nonempty_iff_ne_empty.mp ⟨p,hp⟩
  have hz : (∏ q ∈ d, factor N q) = 0 := prod_eq_zero hp (by simp [factor,ha])
  rw [hz,zero_mul,ite_eq_right he,sub_zero,abs_zero]
  exact x.expense_nn h _
end Shelf
end Second.Frames.Window
end
end

/- LoghatFrameTariff -/
section
noncomputable section
namespace Second.Frames.Window
open Finset Real
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (g g_pos)
open ChenLoghat.Wide.Mixed (poly poly_zero poly_sandwich main)
open scoped Classical
variable {p q n m N : ℕ} {s : Finset ℕ} {P : List ℕ} {c : Board}
variable {U : ℕ} {cap a B J u β : ℝ} {R₂ R₄ : Finset s → ℝ}
variable {f f' : ℕ → ℕ → ℝ}
set_option maxHeartbeats 2100000 in
lemma pairs_mono (hd : P.Nodup)
    (he : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → f p q ≤ f' p q) :
    pairs f P ≤ pairs f' P := by
  induction P with
  | nil => exact le_rfl
  | cons p P ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    rw [pairs,pairs]
    refine add_le_add ?_ (ih hd (fun r hr t ht => he r (by simp [hr]) t (by simp [ht])))
    exact List.sum_le_sum fun q hq => he p (by simp) q (by simp [hq]) (by rintro rfl; exact hn hq)
set_option maxHeartbeats 2100000 in
def tariff (P : List ℕ) (E : ℕ → ℝ) :=
  main 2 P * E 1 + lin P (1-σ P) E + pairs (fun p q => E (p*q)) P
namespace Shelf
variable (x : Shelf c N s a B J u β R₂ R₄) (h : Setup c N s P U cap)
include x h
set_option maxHeartbeats 2100000 in
theorem diagonal (hU : 1 ≤ U) :
    jointGram c N s ∅ ∅ ≤ principalOrdered c N ∅ + expense c a J u β R₂ R₄ 1 := by
  have hh := x.entries h hU (d:=∅) (empty_subset _) (by rw [level_empty];exact one_le_pow₀ hU)
  rw [prod_empty,one_mul,ite_eq_left rfl,level_empty] at hh
  linarith only [(abs_le.mp hh).2]
set_option maxHeartbeats 2100000 in
theorem singleton (hU : 1 ≤ U) (hp : p ∈ P) :
    factor N p * jointGram c N s {p} ∅ ≤ expense c a J u β R₂ R₄ p := by
  have hd : ({p}:Finset ℕ) ⊆ P.toFinset := singleton_subset_iff.mpr (List.mem_toFinset.mpr hp)
  have hh := x.entries h hU hd
    (by rw [level_single]; exact (h.primes _ hp).2.2.1.trans (Nat.le_self_pow (by decide) _))
  simp only [prod_singleton,singleton_ne_empty,ite_false,sub_zero,level_single] at hh
  exact (le_abs_self _).trans hh
set_option maxHeartbeats 2100000 in
theorem off_diag (hU : 1 ≤ U) (hp : p ∈ P) (hq : q ∈ P) (he : p ≠ q) :
    eval c N s (fun n => deviation N n p * deviation N n q) ≤
      expense c a J u β R₂ R₄ (p*q) := by
  have hd : ({p,q}:Finset ℕ) ⊆ P.toFinset := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact List.mem_toFinset.mpr hp
    exact List.mem_toFinset.mpr hq
  have hh := x.entries h hU hd
    (by rw [level_pair he,pow_two];exact Nat.mul_le_mul (h.primes _ hp).2.2.1 (h.primes _ hq).2.2.1)
  simp only [prod_pair he,insert_ne_empty,ite_false,sub_zero,level_pair he] at hh
  rw [eval_pair c N s he]
  exact (le_abs_self _).trans hh
set_option maxHeartbeats 2100000 in
theorem bonferroni (hU : 1 ≤ U) (hσ : σ P ≤ 1) :
    eval c N s (fun n => markup N n P) ≤
      main 2 P * principalOrdered c N ∅ + tariff P (expense c a J u β R₂ R₄) := by
  rw [split_markup,tariff,← add_assoc,← add_assoc,← mul_add]
  refine add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (x.diagonal h hU) (main_nonneg2 h.three)) ?_)
    (pairs_mono h.unique (fun _ hp _ hq he => x.off_diag h hU hp hq he))
  unfold lin
  exact List.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (x.singleton h hU hp)
    (add_nonneg (sub_nonneg.mpr hσ) (g_pos (h.three p hp)).1.le)
end Shelf
end Second.Frames.Window
end
end

/- LoghatFrameCalculate -/
section
noncomputable section
namespace Second.Frames.Window
open Finset Real
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (g g_pos)
open ChenLoghat.Wide.Mixed (poly poly_zero poly_sandwich main)
open scoped Classical
variable {p q n m N : ℕ} {s : Finset ℕ} {P : List ℕ} {c : Board}
variable {E F : ℕ → ℝ}
set_option maxHeartbeats 2100000 in
theorem tariff_mono (hd : P.Nodup) (h3 : ∀ p ∈ P, 3 ≤ p) (hs : σ P ≤ 1)
    (h : ∀ d : ℕ, 0 < d → E d ≤ F d) : tariff P E ≤ tariff P F := by
  have pos : ∀ p ∈ P, 0 < p := fun p hp => lt_of_lt_of_le (by decide) (h3 p hp)
  unfold tariff
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (h 1 one_pos) (main_nonneg2 h3)) ?_) (pairs_mono hd (fun p hp q hq _ =>
      h _ (Nat.mul_pos (pos p hp) (pos q hq))))
  unfold lin
  exact List.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (h p (pos p hp))
    (add_nonneg (sub_nonneg.mpr hs) (g_pos (h3 p hp)).1.le)
set_option maxHeartbeats 2100000 in
lemma scaleSum (b : ℝ) (P : List ℕ) (F : ℕ → ℝ) :
    b * (P.map F).sum = (P.map (fun x => b * F x)).sum := by
  induction P with
  | nil => simp
  | cons p P ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]
set_option maxHeartbeats 2100000 in
theorem pairs_scale (P : List ℕ) (b : ℝ) (f : ℕ → ℕ → ℝ) :
    pairs (fun p q => b * f p q) P = b * pairs f P := by
  induction P with
  | nil => simp [pairs]
  | cons p P ih =>
    rw [pairs,pairs,ih,mul_add]
    rw [scaleSum]
set_option maxHeartbeats 2100000 in
theorem tariff_scale (P : List ℕ) (b : ℝ) (f : ℕ → ℝ) :
    tariff P (fun l => b * f l) = b * tariff P f := by
  have h : lin P (1-σ P) (fun l => b * f l) = b * lin P (1-σ P) f := by
    unfold lin
    rw [scaleSum]
    exact congrArg List.sum (List.map_congr_left fun p _ => by ring)
  unfold tariff
  rw [h,pairs_scale P b (fun p q => f (p*q))]
  ring
namespace RatFee
set_option maxHeartbeats 2100000 in
def gQ (p : ℕ) : ℚ := 1/((p:ℚ)-1)
set_option maxHeartbeats 2100000 in
def sigma (P : List ℕ) : ℚ := (P.map gQ).sum
set_option maxHeartbeats 2100000 in
def principal : List ℕ → ℚ
  | [] => 1
  | p::P => principal P - gQ p * (1 - sigma P)
set_option maxHeartbeats 2100000 in
def cross (X : ℕ → ℚ) : List ℕ → ℚ
  | [] => 0
  | p::P => (P.map (fun q => X (p*q))).sum + cross X P
set_option maxHeartbeats 2100000 in
def total (P : List ℕ) (X : ℕ → ℚ) :=
  principal P * X 1 + (P.map fun p => (1 - sigma P + gQ p) * X p).sum + cross X P
set_option maxHeartbeats 2100000 in
lemma sigma_cast (P : List ℕ) : (sigma P:ℝ) = σ P := by
  unfold sigma σ
  rw [short_cast_map_sum]
  unfold gQ g
  push_cast
  rfl
set_option maxHeartbeats 2100000 in
lemma principal_cast (P : List ℕ) : (principal P:ℝ) = main 2 P := by
  induction P with
  | nil => simp [principal,main,poly]
  | cons p P ih =>
    rw [principal,Rat.cast_sub,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,sigma_cast,ih]
    unfold main
    rw [List.map_cons,poly,poly_one]
    simp only [gQ,g,σ]
    push_cast
    rfl
set_option maxHeartbeats 2100000 in
lemma cross_cast (P : List ℕ) (X : ℕ → ℚ) :
    (cross X P:ℝ) = pairs (fun p q => (X (p*q):ℝ)) P := by
  induction P with
  | nil => simp [cross,pairs]
  | cons p P ih => rw [cross,Rat.cast_add,ih,pairs,short_cast_map_sum]
set_option maxHeartbeats 2100000 in
theorem total_cast (P : List ℕ) (X : ℕ → ℚ) :
    (total P X:ℝ) = tariff P (fun p => (X p:ℝ)) := by
  unfold total tariff lin
  rw [Rat.cast_add,Rat.cast_add,Rat.cast_mul,principal_cast,cross_cast,short_cast_map_sum]
  simp only [Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_one,sigma_cast,gQ,g]
  push_cast
  rfl
end RatFee
end Second.Frames.Window
end
end

/- LoghatFrameFare -/
section
noncomputable section
namespace Second.Frames.Window
open Finset Real
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (g g_pos)
open ChenLoghat.Wide.Mixed (poly poly_zero poly_sandwich main)
open scoped Classical
variable {p q n m N : ℕ} {s : Finset ℕ} {P : List ℕ} {c : Board}
open SpectralChen.Resolvent
open SpectralChen.Intervals.Rows
open ChenLoghat (inactiveMark)
open ChenLoghat.Blend (flow1)
variable {I K D : List ℕ} {U : ℕ} {cap E M a b₀ J u β : ℝ}
variable {R₂ R₄ : Finset s → ℝ}
set_option maxHeartbeats 2100000 in
theorem calibrated (hn : 4 ≤ N) (h : Setup c N K.toFinset (D++I) U cap)
    (hf : ChenLoghat.Wide.Frame c.z (I++K)) (he : 2*E ≤ v D)
    (hx : cap * eval c N K.toFinset (fun n => markup N n (D++I)) ≤ v I * E) :
    (∑ q ∈ c.short N, flow1 c.window q (bill c N K.toFinset (D++I) q)) ≤
      B .first N c.z * (E + inactiveMark N D.toFinset / 2) := by
  have hd := (List.nodup_append.mp h.unique).1
  have hD : ∀ p ∈ D, 3 ≤ p := fun p hp => h.three p (List.mem_append_left I hp)
  have hDI := retain_pos N h.three
  have h₁ := retain_pos N hD
  have hα := alpha_pos N (s:=K.toFinset) (fun _ hp => (h.base _ hp).2.1)
  have h₂ := unscale N D hf
  have h₃ : baseAlpha K.toFinset N * ((N:ℝ)/6) / retain N (D++I) * (v I * E) =
      B .first N c.z * (E / retain N D) := by
    rw [B]
    field_simp
    linear_combination E*h₂
  rw [h.sum_bill (by omega),mul_left_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (extra N hd hD he) (B_pos hn _ _).le)
  exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq h₃
set_option maxHeartbeats 2100000 in
theorem Shelf.paid (x : Shelf c N s a b₀ J u β R₂ R₄) (h : Setup c N s P U cap)
    (hU : 1 ≤ U) (hσ : σ P ≤ 1)
    (hM : cap * (c.L N (fun _ => 1)/((N:ℝ)/6)) ≤ M)
    (hE : main 2 P * M + cap * tariff P (expense c a J u β R₂ R₄) ≤ E) :
    cap * eval c N s (fun n => markup N n P) ≤ E := by
  have hc : 0 ≤ cap := zero_le_one.trans h.positive
  have h₁ := principalOrdered_le c N ∅ (le_refl _)
  have h₂ := (mul_le_mul_of_nonneg_left h₁ hc).trans hM
  apply le_trans (mul_le_mul_of_nonneg_left (x.bonferroni h hU hσ) hc)
  rw [mul_add,mul_left_comm]
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left h₂ (main_nonneg2 h.three)) le_rfl) hE
end Second.Frames.Window
end
end

/- LoghatFrameBound -/
section
noncomputable section
namespace Second.Frames.Window
open Finset Real
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (g g_pos)
open ChenLoghat.Wide.Mixed (poly poly_zero poly_sandwich main)
open scoped Classical
variable {p q n m N : ℕ} {s : Finset ℕ} {P : List ℕ} {c : Board}
open SpectralChen.Intervals.Fourier (mass spacing)
open Second.Early ShortBesselRow
variable {a : ℝ} {r : ShortBesselRow}
set_option maxHeartbeats 2100000 in
theorem known_shelf (hr : r.good) (hn : 0 < N) (hz : 2 ≤ c.z) (ha : a ≤ log N)
    (hc : ∀ d, c.T5 d (r.H:ℝ) (r.C:ℝ))
    (hm : mass (c.short N) ≤ (r.S:ℝ))
    (hs : spacing (c.short N) c.Q ≤ (r.T:ℝ)*exp c.endpoint) :
    Shelf c N shortBase a (r.C:ℝ) (r.H:ℝ) (r.S:ℝ) (r.T:ℝ)
      (shortBlockMoment r 2) (shortBlockMoment r 4) := by
  refine ⟨hn,hz,ha,?_,?_,?_,?_,short_moment_floor r hr,shortBlockMoment_nonneg r 4,
    short_blockMoment_read r hr 2 (Or.inl rfl),short_blockMoment_read r hr 4 (Or.inr rfl),
    hc,hm,hs⟩
  all_goals
    simp only [C,H,S,T]
    push_cast
    positivity
set_option maxHeartbeats 2100000 in
theorem bound_expense (hr : r.good) (hc : c.endpoint = (r.endLog:ℝ))
    (hd : P.Nodup) (h3 : ∀ p ∈ P, 3 ≤ p) (hs : σ P ≤ 1) (a : ℝ) :
    tariff P (expense c a (r.H:ℝ) (r.S:ℝ) (r.T:ℝ)
        (shortBlockMoment r 2) (shortBlockMoment r 4)) ≤
      ((3*c.b/2)*exp (-a/2)*2.42) * tariff P (fun l => (r.cost l:ℝ)) := by
  rw [←tariff_scale]
  refine tariff_mono hd h3 hs fun d h => ?_
  rw [expense,hc,rawBlock_eq,←mul_assoc]
  have hh := c.bpos
  exact mul_le_mul_of_nonneg_left
    (short_cost_read r hr (fun i => (hr.1 i).2.2) h) (by positivity)
end Second.Frames.Window
end
end

/- LoghatFrameCash -/
section
noncomputable section
namespace Second.Frames.Window
open Finset Real
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (g g_pos)
open ChenLoghat.Wide.Mixed (poly poly_zero poly_sandwich main)
open scoped Classical
variable {p q n m N : ℕ} {s : Finset ℕ} {P : List ℕ} {c : Board}
namespace Proof35
set_option maxHeartbeats 16000000 in
theorem cost_checked : RatFee.total ps datum.cost ≤ 3734012 / 1000 := by decide +kernel
set_option maxHeartbeats 2100000 in
theorem total35 : tariff ps (fun l => (datum.cost l:ℝ)) ≤ 3734.012 := by
  rw [← RatFee.total_cast]
  have h := (Rat.cast_le (K:=ℝ)).mpr cost_checked
  norm_num at h ⊢
  exact h
set_option maxHeartbeats 2100000 in
theorem ps_sigma : σ ps ≤ 1 := by
  rw [← RatFee.sigma_cast]
  exact_mod_cast (show RatFee.sigma ps ≤ 1 from by decide +kernel)
set_option maxHeartbeats 2100000 in
theorem ps_main : main 2 ps ≤ 0.689397 := by
  rw [← RatFee.principal_cast]
  have h := (Rat.cast_le (K:=ℝ)).mpr
    (show RatFee.principal ps ≤ 689397/1000000 from by decide +kernel)
  norm_num at h ⊢
  exact h
end Proof35
end Second.Frames.Window
end
end

/- LoghatFrameFund -/
section
noncomputable section
namespace Second.Frames.Window
open Finset Real
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (g g_pos)
open ChenLoghat.Wide.Mixed (poly poly_zero poly_sandwich main)
open scoped Classical
variable {p q n m N : ℕ} {s : Finset ℕ} {P : List ℕ} {c : Board}
open SpectralChen.Intervals.Rows
open SpectralChen.Resolvent
open Second.Early ShortBesselRow
open ChenLoghat (rho)
open ChenLoghat.Blend (flow1)
namespace Proof35
set_option maxHeartbeats 2100000 in
def limit (N : ℕ) (M : ℝ) := 0.88985*M + 105840 * rho N
set_option maxHeartbeats 2100000 in
theorem allowance (h : Setup c N shortBase ps 41 (28/27)) (hn : 0 < N)
    (he : c.endpoint = (datum.endLog:ℝ)) (hb : c.b ≤ 35) :
    tariff ps (expense c (log N) (datum.H:ℝ) (datum.S:ℝ) (datum.T:ℝ)
        (shortBlockMoment datum 2) (shortBlockMoment datum 4)) ≤
      (3*35/2)*(rho N/6)*2.42*3734.012 := by
  have hA := bound_expense certified he h.unique h.three ps_sigma (log N)
  have hL : exp (-(log N)/2) = rho N/6 := by
    rw [neg_div,exp_neg,exp_half,exp_log (by positivity),rho]
    ring
  rw [hL] at hA
  have hpos : 0 ≤ rho N := by unfold rho; positivity
  have h₀ := c.bpos
  refine hA.trans ((mul_le_mul_of_nonneg_left total35 (by positivity)).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [hb]) (by positivity)) (by norm_num)) (by norm_num)
set_option maxHeartbeats 2100000 in
theorem funded {M : ℝ} (hm : 0 ≤ M) (h : Setup c N shortBase ps 41 (28/27))
    (he : c.endpoint = (datum.endLog:ℝ)) (hb : c.b ≤ 35) (hv : 0.774739 ≤ v inside)
    (x : Shelf c N shortBase (log N) (datum.C:ℝ) (datum.H:ℝ)
      (datum.S:ℝ) (datum.T:ℝ) (shortBlockMoment datum 2) (shortBlockMoment datum 4))
    (hp : 28/27*(c.L N (fun _ => 1)/((N:ℝ)/6)) ≤ M) :
    28/27 * eval c N shortBase (fun n => markup N n ps) ≤ v inside * limit N M := by
  apply x.paid h (by decide) ps_sigma hp
  have hρ : 0 ≤ rho N := by unfold rho; positivity
  have h₁ := allowance h x.npos he hb
  have h₂ := mul_le_mul_of_nonneg_right ps_main hm
  have h₃ := mul_le_mul_of_nonneg_right hv (show 0 ≤ limit N M by unfold limit; positivity)
  unfold limit at h₃ ⊢
  linarith only [h₁,h₂,h₃,hρ,hm]
end Proof35
end Second.Frames.Window
end
end

/- LoghatBlendCompare -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
namespace Blend
variable {G : ℕ → ℝ} {y : ℝ}
set_option maxHeartbeats 1200000 in
lemma square_ceiling (h : Gate G y) (hzy : z ≤ y) (N : ℕ) :
    (∑ p ∈ outer N z, (1+G p)*hS N z (sq p)) ≤
      (∑ p ∈ band N z y, hS N z (sq p)) + 2*∑ p ∈ outer N y, hS N z (sq p) := by
  have he : (outer N z).filter (fun p : ℕ => ¬ (p:ℝ) ≤ y) = outer N y := by
    ext p
    simp only [outer,mem_filter,not_le]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,
      fun h => ⟨⟨h.1,h.2.1,hzy.trans_lt h.2.2⟩,h.2.2⟩⟩
  rw [←sum_filter_add_sum_filter_not (outer N z) (fun p : ℕ => (p:ℝ) ≤ y),he,mul_sum]
  refine add_le_add (le_of_eq (sum_congr rfl fun p hp => ?_)) (sum_le_sum fun p _ => ?_)
  · rw [h.vanishes p (mem_filter.mp hp).2,add_zero,one_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [h.bound p]) (hS_nonneg _ _ _)
set_option maxHeartbeats 1200000 in
theorem debit_bound (h : Gate G y) (hzy : z ≤ y) (N : ℕ) :
    debit N z G ≤ (∑ p ∈ outer N z, (1-G p)*hS N z p)/2 +
      (∑ p ∈ band N z y, hS N z (sq p))/2 + ∑ p ∈ outer N y, hS N z (sq p) := by
  rw [debit,← sum_div,sum_add_distrib]
  linarith only [square_ceiling h hzy N]
end Blend
end ChenLoghat
end
end

/- LoghatOrdinary29 -/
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
def y29 := exp (149/16)
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
lemma y29_cap : y29 < 11083 := by
  have h := Mark.log_lower (x:=(11083:ℝ)) (by norm_num) 430
  rw [show (2:ℝ)^430=((2:ℝ)^10)^43 by rw [←pow_mul]] at h
  norm_num at h
  rw [y29,← lt_log_iff_exp_lt (by norm_num)]
  linarith only [h]
set_option maxHeartbeats 1200000 in
lemma band29 (hq : q ∈ band N z50 y29) : q.Prime ∧ 23 ≤ q ∧ q < 11083 := by
  obtain ⟨h,hb⟩ := mem_filter.mp hq
  obtain ⟨_,hp,hl⟩ := mem_filter.mp h
  have h₁ : 22 < q := by exact_mod_cast (z50_range.1.trans_lt hl)
  exact ⟨hp,h₁,by exact_mod_cast hb.trans_lt y29_cap⟩
set_option maxHeartbeats 1200000 in
theorem ordinary29 (hplan : Allowance.Good plan29 z50) (hn : 4 ≤ N) (_he : Even N) (hl : 28 ≤ log N) (hu : log N ≤ 29) :
    hDebit N z50 y29 ≤ B .first N z50 * (0.64629 + rho N * 29296) := by
  let s := band N z50 y29
  have hL : 21 ≤ log N := by linarith only [hl]
  have h₁ := primes29 hplan hL (below50 (by linarith only [hl])) s fun _ h => band29 h
  have h₂ := squares29 hplan hL (below50 (by linarith only [hl])) (s.filter (fun q => q < 97)) (by
    intro q hq
    obtain ⟨h,hu⟩ := mem_filter.mp hq
    exact ⟨(band29 h).1,(band29 h).2.1,hu⟩)
  have h₃ := Rough.cheap (z:=z50) (y:=y29) (c:=0.008905) (N:=N) (L:=23)
    Rough.cheap97 (by linarith only [hl]) (by linarith only [hu])
    (by decide) (by decide) (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by norm_num))
    (by simpa using z50_range.2) (by norm_num)
    (by norm_num [Rough.floorRate,Rough.lowerFactor,prod_range_succ])
  change (∑ q ∈ s, hS N z50 q) ≤ Allowance.bill N z50 12628928572 579496680168853 at h₁
  change (∑ q ∈ s.filter (fun q => q < 97), hS N z50 (sq q)) ≤
    Allowance.bill N z50 118652941 6412175831977 at h₂
  change (∑ q ∈ s.filter (fun q => 97 ≤ q), hS N z50 (sq q))/2 +
      (∑ q ∈ outer N y29, hS N z50 (sq q)) ≤ 0.008905*B .first N z50 at h₃
  have h₄ := sum_filter_add_sum_filter_not s (fun q => q < 97) (fun q => hS N z50 (sq q))
  simp only [not_lt] at h₄
  unfold hDebit
  simp only [Allowance.bill,Nat.cast_ofNat] at h₁ h₂
  have h₅ := (B_pos hn .first z50).le
  have h₆ := mul_nonneg h₅ (show 0 ≤ rho N by unfold rho; positivity)
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]
end Wide
end ChenLoghat
end
end

/- LoghatTable30PartA -/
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
def plan30 : Allowance.Plan := ⟨29,fun
  | 0 => ⟨22946778713,21033017368,1⟩
  | 1 => ⟨13003174605,89039773522,216464680979⟩
  | 2 => ⟨12078929351,141038066457,437163880807⟩
  | 3 => ⟨11505259883,210972849202,766459335757⟩
  | 4 => ⟨17210084035,31549526052,17267925815⟩
  | 5 => ⟨11855835669,159500381701,575134156570⟩
  | 6 => ⟨11156676005,250599638171,1070725791286⟩
  | 7 => ⟨10594957985,367683434847,1747451400745⟩
  | 8 => ⟨10178830322,512922793408,2636803217375⟩
  | 9 => ⟨14341736696,52582543419,79926995473⟩
  | _ => ⟨10043591849,668858361936,4037693341284⟩⟩
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_0 : List Term :=
  [⟨29,10,336730,358699709,6289940103432⟩,
  ⟨31,10,343399,334786395,6334546267589⟩,
  ⟨37,8,361092,282745287,4488926390548⟩,
  ⟨41,8,371358,254470759,4541583044520⟩,
  ⟨43,8,376121,242353103,4566013557170⟩,
  ⟨47,8,385015,221278921,4611632910415⟩,
  ⟨53,8,397030,195746737,4673260584043⟩,
  ⟨59,8,407754,175497075,4728266424408⟩,
  ⟨61,8,411088,169647173,4745367270341⟩,
  ⟨67,8,420470,154224702,4793489686818⟩,
  ⟨71,8,426268,145411862,4823228950380⟩,
  ⟨73,8,429046,141372644,4837477945581⟩,
  ⟨79,8,436945,130497825,4877993717032⟩,
  ⟨83,8,441885,124132078,4903332103026⟩,
  ⟨89,8,448864,115668527,4939128984778⟩,
  ⟨97,8,457472,106029483,4983281378835⟩,
  ⟨101,8,461513,101788304,5004008588917⟩,
  ⟨103,8,463473,99792455,5014061875667⟩,
  ⟨107,8,467283,96026702,5033604234096⟩,
  ⟨109,8,469135,94248429,5043103564230⟩,
  ⟨113,8,472739,90882414,5061589301705⟩,
  ⟨127,7,484419,84086969,3528579818997⟩,
  ⟨131,7,487520,81499677,3539981682312⟩,
  ⟨137,7,491999,77904103,3556450223358⟩,
  ⟨139,7,493448,76775058,3561777956329⟩,
  ⟨149,7,500395,71587554,3587320924548⟩,
  ⟨151,7,501728,70633054,3592222144735⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_0 : Allowance.Span plan30 false 29 157 4097786999 125660169633810 :=
  Allowance.paid (xs:=terms30_0) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_1 : List Term :=
  [⟨157,7,505625,67916398,3606550768191⟩,
  ⟨163,7,509376,65400976,3620342573832⟩,
  ⟨167,7,511800,63825049,3629255220292⟩,
  ⟨173,7,515330,61598593,3642234445543⟩,
  ⟨179,7,518739,59522236,3654768773836⟩,
  ⟨181,7,519850,58860878,3658853736798⟩,
  ⟨191,6,525228,58719348,2386945258859⟩,
  ⟨193,6,526270,58107688,2389556507089⟩,
  ⟨197,6,528321,56921817,2394696305668⟩,
  ⟨199,6,529331,56346849,2397227362013⟩,
  ⟨211,6,535186,53127029,2411899970828⟩,
  ⟨223,6,540718,50255298,2425763142812⟩,
  ⟨227,6,542496,49365824,2430218804379⟩,
  ⟨229,6,543373,48932790,2432416563205⟩,
  ⟨233,6,545104,48089121,2436754442942⟩,
  ⟨239,6,547647,46876790,2443127191741⟩,
  ⟨241,6,548480,46486151,2445214686727⟩,
  ⟨251,6,552546,44626705,2455404068015⟩,
  ⟨257,6,554908,43580766,2461323231468⟩,
  ⟨263,6,557216,42582733,2467107071117⟩,
  ⟨269,6,559472,41629389,2472760598955⟩,
  ⟨271,6,560212,41321023,2474615036277⟩,
  ⟨277,6,562402,40422740,2480103168353⟩,
  ⟨281,6,563836,39845272,2483696767164⟩,
  ⟨283,6,564545,39562681,2485473518599⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_1 : Allowance.Span plan30 false 157 285 1283924144 68186309214703 :=
  Allowance.paid (xs:=terms30_1) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_2 : List Term :=
  [⟨293,3,568018,39401575,1964823094338⟩,
  ⟨307,3,572685,37598889,1974669197210⟩,
  ⟨311,3,573980,37113742,1977401295607⟩,
  ⟨313,3,574621,36875833,1978753631571⟩,
  ⟨317,5,575891,37518468,1493682499752⟩,
  ⟨331,5,580212,35926775,1500574511246⟩,
  ⟨337,5,582009,35285226,1503440733105⟩,
  ⟨347,5,584933,34265422,1508104524266⟩,
  ⟨349,5,585508,34068494,1509021651460⟩,
  ⟨353,5,586647,33681352,1510838360808⟩,
  ⟨359,5,588333,33116860,1513527537243⟩,
  ⟨367,5,590537,32392994,1517042925656⟩,
  ⟨373,5,592158,31870526,1519628426844⟩,
  ⟨379,5,593754,31364645,1522174052935⟩,
  ⟨383,5,594804,31036220,1523848806943⟩,
  ⟨389,5,596358,30556278,1526327442875⟩,
  ⟨397,2,598394,30502347,1281127208202⟩,
  ⟨401,2,599397,30197324,1282541820009⟩,
  ⟨409,2,601372,29605219,1285327321821⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_2 : Allowance.Span plan30 false 285 413 642378189 29892855041891 :=
  Allowance.paid (xs:=terms30_2) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_3 : List Term :=
  [⟨419,2,603788,28896961,1288734801507⟩,
  ⟨421,2,604264,28759356,1289406142703⟩,
  ⟨431,2,606611,28090534,1292716306123⟩,
  ⟨433,2,607074,27960485,1293369312371⟩,
  ⟨439,2,608450,27577465,1295309996165⟩,
  ⟨443,2,609357,27327895,1296589211428⟩,
  ⟨449,2,610703,26961896,1298487583802⟩,
  ⟨457,2,612469,26488881,1300978316056⟩,
  ⟨461,2,613340,26258543,1302206757615⟩,
  ⟨463,2,613773,26144869,1302817452443⟩,
  ⟨467,2,614633,25920450,1304030379814⟩,
  ⟨479,2,617171,25269727,1307609925941⟩,
  ⟨487,2,618827,24853765,1309945516321⟩,
  ⟨491,2,619645,24650877,1311099207705⟩,
  ⟨499,2,621261,24254879,1313378382859⟩,
  ⟨503,2,622060,24061613,1314505277010⟩,
  ⟨509,2,623245,23777420,1316176578097⟩,
  ⟨521,2,625576,23228711,1319464175427⟩,
  ⟨523,2,625959,23139712,1320004351221⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_3 : Allowance.Span plan30 false 413 541 493624039 24776829674608 :=
  Allowance.paid (xs:=terms30_3) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_4 : List Term :=
  [⟨541,2,629342,22368388,1324775669009⟩,
  ⟨547,2,630445,22122582,1326331318882⟩,
  ⟨557,2,632257,21724694,1328886928647⟩,
  ⟨563,2,633328,21492757,1330397446338⟩,
  ⟨569,2,634389,21265721,1331893860223⟩,
  ⟨571,2,634739,21191105,1332387493456⟩,
  ⟨577,2,635785,20970364,1333862751631⟩,
  ⟨587,2,637503,20612508,1336285785613⟩,
  ⟨593,2,638520,20403597,1337720142749⟩,
  ⟨599,2,639527,20198879,1339140396078⟩,
  ⟨601,2,639860,20131549,1339610052839⟩,
  ⟨607,2,640853,19932227,1341010560839⟩,
  ⟨613,2,641837,19736813,1342398375413⟩,
  ⟨617,2,642487,19608652,1343315122845⟩,
  ⟨619,2,642811,19545194,1343772086180⟩,
  ⟨631,2,644731,19172904,1346480017056⟩,
  ⟨641,2,646303,18873328,1348697135461⟩,
  ⟨643,2,646615,18814532,1349137174228⟩,
  ⟨647,2,647235,18698034,1350011610240⟩,
  ⟨653,2,648158,18525966,1351313391594⟩,
  ⟨659,2,649073,18357036,1352603889902⟩,
  ⟨661,2,649376,18301409,1353031235243⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_4 : Allowance.Span plan30 false 541 669 442048239 29483062444466 :=
  Allowance.paid (xs:=terms30_4) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_5 : List Term :=
  [⟨673,2,651175,17974598,1355568510059⟩,
  ⟨677,2,651768,17868239,1356404865793⟩,
  ⟨683,2,652650,17711041,1357648821539⟩,
  ⟨691,2,653814,17505695,1359290504633⟩,
  ⟨701,2,655251,17255614,1361317221648⟩,
  ⟨709,2,656386,17060635,1362918003702⟩,
  ⟨719,1,657787,18110272,802156736037⟩,
  ⟨727,1,658893,17910709,803141515932⟩,
  ⟨733,1,659715,17763900,803873422870⟩,
  ⟨739,1,660530,17619478,804599097024⟩,
  ⟨743,1,661070,17524495,805079911801⟩,
  ⟨751,1,662141,17337567,806033527776⟩,
  ⟨757,1,662937,17199967,806742284373⟩,
  ⟨761,1,663464,17109441,807211523980⟩,
  ⟨769,1,664510,16931217,808142880011⟩,
  ⟨773,1,665028,16843491,808604106037⟩,
  ⟨787,1,666823,16543480,810202369972⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_5 : Allowance.Span plan30 false 669 797 296269839 17018935303187 :=
  Allowance.paid (xs:=terms30_5) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_6 : List Term :=
  [⟨797,1,668086,16335647,811326942312⟩,
  ⟨809,1,669580,16093038,812657196528⟩,
  ⟨811,1,669827,16053302,812877124769⟩,
  ⟨821,1,671053,15857531,813968752392⟩,
  ⟨823,1,671296,15818948,814185119042⟩,
  ⟨827,1,671781,15742343,814616961943⟩,
  ⟨829,1,672023,15704318,814832438195⟩,
  ⟨839,1,673222,15516915,815900025080⟩,
  ⟨853,1,674876,15261943,817372742934⟩,
  ⟨857,1,675344,15190625,817789449074⟩,
  ⟨859,1,675577,15155216,817996911746⟩,
  ⟨863,1,676042,15084890,818410946693⟩,
  ⟨877,1,677651,14843807,819843596649⟩,
  ⟨881,1,678106,14776335,820248727619⟩,
  ⟨883,1,678333,14742829,820450847904⟩,
  ⟨887,1,678785,14676270,820853307681⟩,
  ⟨907,1,681015,14352290,822838894630⟩,
  ⟨911,1,681455,14289203,823230669634⟩,
  ⟨919,1,682329,14164679,824008877254⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_6 : Allowance.Span plan30 false 797 925 289660129 15533409532079 :=
  Allowance.paid (xs:=terms30_6) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_7 : List Term :=
  [⟨929,1,683411,14012042,824972287604⟩,
  ⟨937,1,684269,13892281,825736248861⟩,
  ⟨941,1,684695,13833165,826115558296⟩,
  ⟨947,1,685330,13745428,826680960858⟩,
  ⟨953,1,685962,13658797,827243692226⟩,
  ⟨967,1,687420,13460844,828541892124⟩,
  ⟨971,1,687833,13405335,828909626389⟩,
  ⟨977,1,688449,13322925,829458111394⟩,
  ⟨983,1,689061,13241523,830003034808⟩,
  ⟨991,1,689872,13134520,830725147371⟩,
  ⟨997,1,690476,13055397,831262947603⟩,
  ⟨1009,1,691672,12899975,832327863295⟩,
  ⟨1013,1,692068,12848987,832680460798⟩,
  ⟨1019,1,692658,12773256,833205795462⟩,
  ⟨1021,1,692854,12748211,833380313418⟩,
  ⟨1031,1,693829,12624442,834248451209⟩,
  ⟨1033,1,694023,12599976,834421188370⟩,
  ⟨1039,1,694602,12527144,834936728659⟩,
  ⟨1049,1,695560,12407610,835789729689⟩,
  ⟨1051,1,695750,12383976,835958905259⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_7 : Allowance.Span plan30 false 925 1053 262575834 16616598943693 :=
  Allowance.paid (xs:=terms30_7) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_8 : List Term :=
  [⟨1061,1,696697,12267146,836802111914⟩,
  ⟨1063,1,696886,12244044,836970397086⟩,
  ⟨1069,1,697448,12175258,837470800613⟩,
  ⟨1087,1,699118,11973458,838957764831⟩,
  ⟨1091,1,699485,11929518,839284540800⟩,
  ⟨1093,1,699669,11907670,839448373983⟩,
  ⟨1097,1,700034,11864211,839773369156⟩,
  ⟨1103,1,700579,11799614,840258635922⟩,
  ⟨1109,1,701122,11735718,840742121892⟩,
  ⟨1117,1,701841,11651591,841382317864⟩,
  ⟨1123,1,702376,11589283,841858680652⟩,
  ⟨1129,1,702909,11527638,842333262645⟩,
  ⟨1151,1,704839,11307109,844051730274⟩,
  ⟨1153,1,705013,11287478,844206659480⟩,
  ⟨1163,1,705876,11190340,844975072726⟩,
  ⟨1171,1,706562,11113825,845585885572⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_8 : Allowance.Span plan30 false 1053 1181 187563901 13454101725410 :=
  Allowance.paid (xs:=terms30_8) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_9 : List Term :=
  [⟨1181,1,707412,11019640,846342723647⟩,
  ⟨1187,1,707919,10963891,846794155299⟩,
  ⟨1193,1,708423,10908704,847242915757⟩,
  ⟨1201,1,709091,10835979,847837701444⟩,
  ⟨1213,1,710086,10728692,848723647191⟩,
  ⟨1217,1,710415,10693401,849016588046⟩,
  ⟨1223,1,710907,10640896,849454663732⟩,
  ⟨1229,1,711396,10588905,849890068224⟩,
  ⟨1231,1,711559,10571687,850035203055⟩,
  ⟨1237,1,712045,10520368,850467936354⟩,
  ⟨1249,1,713010,10419211,851327170169⟩,
  ⟨1259,1,713808,10336387,852037707561⟩,
  ⟨1277,1,715227,10190576,853301181948⟩,
  ⟨1279,1,715384,10174629,853440974392⟩,
  ⟨1283,1,715696,10142882,853718778486⟩,
  ⟨1289,1,716163,10095633,854134594228⟩,
  ⟨1291,1,716318,10079981,854272605877⟩,
  ⟨1297,1,716781,10033314,854684860028⟩,
  ⟨1301,1,717089,10002443,854959102531⟩,
  ⟨1303,1,717243,9987078,855096223782⟩,
  ⟨1307,1,717549,9956489,855368685489⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_9 : Allowance.Span plan30 false 1181 1309 218890786 17878147487240 :=
  Allowance.paid (xs:=terms30_9) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_10 : List Term :=
  [⟨1319,1,718463,9865839,856182509019⟩,
  ⟨1321,1,718615,9850890,856317849475⟩,
  ⟨1327,1,719068,9806316,856721199649⟩,
  ⟨1361,1,721598,9561158,858973905919⟩,
  ⟨1367,1,722038,9519162,859365680922⟩,
  ⟨1373,1,722476,9477533,859755675130⟩,
  ⟨1381,1,723057,9422591,860272996214⟩,
  ⟨1399,1,724352,9301270,861426061282⟩,
  ⟨1409,1,725064,9235210,862060024469⟩,
  ⟨1423,1,726053,9144286,862940627829⟩,
  ⟨1427,1,726333,9118636,863189939195⟩,
  ⟨1429,1,726474,9105865,863315485276⟩,
  ⟨1433,1,726753,9080430,863563906244⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_10 : Allowance.Span plan30 false 1309 1437 122489186 11184085860623 :=
  Allowance.paid (xs:=terms30_10) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_11 : List Term :=
  [⟨1439,1,727171,9042542,863936092497⟩,
  ⟨1447,1,727725,8992514,864429372842⟩,
  ⟨1451,9,728001,9890853,462728437389⟩,
  ⟨1453,9,728139,9877230,462801001299⟩,
  ⟨1459,9,728551,9836583,463017641378⟩,
  ⟨1471,9,729370,9756284,463448292409⟩,
  ⟨1481,9,730048,9690363,463804802053⟩,
  ⟨1483,9,730183,9677286,463875788487⟩,
  ⟨1487,9,730452,9651236,464017235528⟩,
  ⟨1489,9,730587,9638264,464088221962⟩,
  ⟨1493,9,730855,9612425,464229143178⟩,
  ⟨1499,9,731256,9573924,464439999178⟩,
  ⟨1511,9,732053,9497839,464859082049⟩,
  ⟨1523,9,732844,9422955,465275009967⟩,
  ⟨1531,9,733368,9373685,465550542495⟩,
  ⟨1543,9,734149,9300738,465961212159⟩,
  ⟨1549,9,734537,9264688,466165232427⟩,
  ⟨1553,9,734795,9240810,466300895389⟩,
  ⟨1559,9,735180,9205223,466503338181⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_11 : Allowance.Span plan30 false 1437 1565 180545442 9625431340867 :=
  Allowance.paid (xs:=terms30_11) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_12 : List Term :=
  [⟨1567,9,735692,9158198,466772560804⟩,
  ⟨1571,9,735947,9134865,466906646289⟩,
  ⟨1579,9,736455,9088554,467173765610⟩,
  ⟨1583,9,736708,9065574,467306799445⟩,
  ⟨1597,9,737589,8986051,467770051652⟩,
  ⟨1601,9,737839,8963586,467901508011⟩,
  ⟨1607,9,738213,8930098,468098166723⟩,
  ⟨1609,9,738337,8918991,468163369077⟩,
  ⟨1613,9,738586,8896859,468294299610⟩,
  ⟨1619,9,738957,8863867,468489380846⟩,
  ⟨1621,9,739080,8852924,468554057375⟩,
  ⟨1627,9,739450,8820257,468748612785⟩,
  ⟨1637,9,740063,8766343,469070943776⟩,
  ⟨1657,9,741277,8660470,469709295854⟩,
  ⟨1663,9,741638,8629204,469899118835⟩,
  ⟨1667,9,741879,8608486,470025842765⟩,
  ⟨1669,9,741998,8598164,470088415992⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_12 : Allowance.Span plan30 false 1565 1693 150942491 7962972835449 :=
  Allowance.paid (xs:=terms30_12) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_13 : List Term :=
  [⟨1693,9,743426,8476204,470839294712⟩,
  ⟨1697,9,743662,8456213,470963389514⟩,
  ⟨1699,9,743780,8446253,471025436915⟩,
  ⟨1709,9,744367,8396802,471334096445⟩,
  ⟨1721,9,745067,8338220,471702174249⟩,
  ⟨1723,9,745183,8328535,471763170000⟩,
  ⟨1733,9,745761,8280449,472067097100⟩,
  ⟨1741,9,746222,8242378,472309502626⟩,
  ⟨1747,9,746566,8214054,472490386575⟩,
  ⟨1753,9,746909,8185923,472670744699⟩,
  ⟨1759,9,747251,8157985,472850576997⟩,
  ⟨1777,9,748269,8075303,473385867289⟩,
  ⟨1783,9,748606,8048113,473563070461⟩,
  ⟨1787,9,748830,8030088,473680855358⟩,
  ⟨1789,9,748942,8021106,473739747807⟩,
  ⟨1801,9,749610,7967632,474090999197⟩,
  ⟨1811,9,750164,7923612,474382306487⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_13 : Allowance.Span plan30 false 1693 1821 139588870 8032858716431 :=
  Allowance.paid (xs:=terms30_13) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_14 : List Term :=
  [⟨1823,9,750824,7871426,474729351274⟩,
  ⟨1831,9,751262,7837015,474959662814⟩,
  ⟨1847,9,752132,7769089,475417130942⟩,
  ⟨1861,9,752887,7710612,475814129145⟩,
  ⟨1867,9,753209,7685819,475983444934⟩,
  ⟨1871,9,753423,7669378,476095971577⟩,
  ⟨1873,9,753530,7661185,476152234899⟩,
  ⟨1877,9,753744,7644849,476264761542⟩,
  ⟨1879,9,753850,7636708,476320499038⟩,
  ⟨1889,9,754381,7596259,476599712343⟩,
  ⟨1901,9,755014,7548283,476932559843⟩,
  ⟨1907,9,755329,7524521,477098194855⟩,
  ⟨1913,9,755643,7500909,477263304041⟩,
  ⟨1931,9,756580,7430952,477756002473⟩,
  ⟨1933,9,756683,7423260,477810162493⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_14 : Allowance.Span plan30 false 1821 1949 114510265 7145197122213 :=
  Allowance.paid (xs:=terms30_14) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_15 : List Term :=
  [⟨1949,9,757508,7362288,478243968476⟩,
  ⟨1951,9,757610,7354737,478297602670⟩,
  ⟨1973,9,758732,7272686,478887578807⟩,
  ⟨1979,9,759035,7250626,479046903914⟩,
  ⟨1987,9,759439,7221419,479259337389⟩,
  ⟨1993,9,759740,7199668,479417610845⟩,
  ⟨1997,9,759941,7185239,479523301757⟩,
  ⟨1999,9,760041,7178047,479575884301⟩,
  ⟨2003,9,760241,7163705,479681049388⟩,
  ⟨2011,9,760639,7135193,479890327910⟩,
  ⟨2017,9,760937,7113957,480047023890⟩,
  ⟨2027,9,761432,7078844,480307307480⟩,
  ⟨2029,9,761530,7071863,480358838372⟩,
  ⟨2039,9,762022,7037163,480617544486⟩,
  ⟨2053,9,762706,6989151,480977209083⟩,
  ⟨2063,9,763192,6955256,481232760244⟩,
  ⟨2069,9,763483,6935076,481385775445⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_15 : Allowance.Span plan30 false 1949 2077 121504918 8156750024457 :=
  Allowance.paid (xs:=terms30_15) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_16 : List Term :=
  [⟨2081,9,764061,6895066,481689702546⟩,
  ⟨2083,9,764157,6888443,481740181788⟩,
  ⟨2087,9,764349,6875234,481841140271⟩,
  ⟨2089,9,764445,6868648,481891619513⟩,
  ⟨2099,9,764922,6835909,482142438245⟩,
  ⟨2111,9,765492,6797032,482442158742⟩,
  ⟨2113,9,765587,6790596,482492112159⟩,
  ⟨2129,9,766341,6739538,482888584536⟩,
  ⟨2131,9,766435,6733210,482938012127⟩,
  ⟨2137,9,766716,6714297,483085769074⟩,
  ⟨2141,9,766903,6701747,483184098430⟩,
  ⟨2143,9,766997,6695489,483233526021⟩,
  ⟨2153,9,767462,6664376,483478034848⟩,
  ⟨2161,9,767833,6639693,483673116084⟩,
  ⟨2179,9,768663,6584820,484109551194⟩,
  ⟨2203,9,769758,6513051,484685330045⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_16 : Allowance.Span plan30 false 2077 2205 107937149 7725515375623 :=
  Allowance.paid (xs:=terms30_16) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_17 : List Term :=
  [⟨2207,9,769939,6501241,484780504448⟩,
  ⟨2213,9,770211,6483607,484923528966⟩,
  ⟨2221,9,770572,6460242,485113351948⟩,
  ⟨2237,9,771290,6414015,485490894610⟩,
  ⟨2239,9,771379,6408283,485537693074⟩,
  ⟨2243,9,771557,6396850,485631290001⟩,
  ⟨2251,9,771913,6374106,485818483855⟩,
  ⟨2267,9,772622,6329099,486191294088⟩,
  ⟨2269,9,772710,6323518,486237566726⟩,
  ⟨2273,9,772886,6312385,486330112003⟩,
  ⟨2281,9,773237,6290236,486514676730⟩,
  ⟨2287,9,773500,6273726,486652968819⟩,
  ⟨2293,9,773762,6257303,486790735083⟩,
  ⟨2297,9,773936,6246401,486882228709⟩,
  ⟨2309,9,774457,6213925,487156183760⟩,
  ⟨2311,9,774544,6208545,487201930573⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_17 : Allowance.Span plan30 false 2205 2333 101493482 7777253443393 :=
  Allowance.paid (xs:=terms30_17) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_18 : List Term :=
  [⟨2333,9,775492,6149973,487700413084⟩,
  ⟨2339,9,775748,6134191,487835024396⟩,
  ⟨2341,9,775834,6128948,487880245383⟩,
  ⟨2347,9,776090,6113273,488014856694⟩,
  ⟨2351,9,776260,6102867,488104247018⟩,
  ⟨2357,9,776515,6087325,488238332504⟩,
  ⟨2371,9,777107,6051366,488549621161⟩,
  ⟨2377,9,777360,6036085,488682654995⟩,
  ⟨2381,9,777528,6025940,488770993668⟩,
  ⟨2383,9,777612,6020881,488815163005⟩,
  ⟨2389,9,777864,6005753,488947671014⟩,
  ⟨2393,9,778031,5995710,489035483862⟩,
  ⟨2399,9,778281,5980708,489166940220⟩,
  ⟨2411,9,778780,5950929,489429327112⟩,
  ⟨2417,9,779029,5936150,489560257645⟩,
  ⟨2423,9,779277,5921444,489690662353⟩,
  ⟨2437,9,779853,5887413,489993537803⟩,
  ⟨2441,9,780017,5877761,490079773174⟩,
  ⟨2447,9,780262,5863343,490208600405⟩,
  ⟨2459,9,780752,5834718,490466254868⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_18 : Allowance.Span plan30 false 2333 2461 120104778 9779170060364 :=
  Allowance.paid (xs:=terms30_18) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_19 : List Term :=
  [⟨2467,9,781076,5815790,490636622309⟩,
  ⟨2473,9,781319,5801674,490764397889⟩,
  ⟨2477,9,781481,5792301,490849581610⟩,
  ⟨2503,9,782525,5732109,491398543363⟩,
  ⟨2521,9,783242,5691166,491775560199⟩,
  ⟨2531,9,783637,5668671,491983261246⟩,
  ⟨2539,9,783953,5650803,492149422083⟩,
  ⟨2543,9,784110,5641911,492231976676⟩,
  ⟨2549,9,784346,5628626,492356071479⟩,
  ⟨2551,9,784425,5624211,492397611688⟩,
  ⟨2557,9,784659,5611009,492520654840⟩,
  ⟨2579,9,785516,5563126,492971287237⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_19 : Allowance.Span plan30 false 2461 2589 68221397 5902034990619 :=
  Allowance.paid (xs:=terms30_19) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_20 : List Term :=
  [⟨2591,9,785980,5537351,493215270238⟩,
  ⟨2593,9,786058,5533078,493256284622⟩,
  ⟨2609,9,786673,5499133,493579667264⟩,
  ⟨2617,9,786979,5482316,493740569847⟩,
  ⟨2621,9,787132,5473946,493821021138⟩,
  ⟨2633,9,787588,5448989,494060797536⟩,
  ⟨2647,9,788119,5420158,494340010842⟩,
  ⟨2657,9,788496,5399751,494538247031⟩,
  ⟨2659,9,788571,5395688,494577683938⟩,
  ⟨2663,9,788721,5387580,494656557753⟩,
  ⟨2671,9,789021,5371437,494814305384⟩,
  ⟨2677,9,789246,5359394,494932616106⟩,
  ⟨2683,9,789470,5347404,495050401003⟩,
  ⟨2687,9,789619,5339441,495128748993⟩,
  ⟨2689,9,789693,5335468,495167660075⟩,
  ⟨2693,9,789842,5327540,495246008065⟩,
  ⟨2699,9,790064,5315692,495362741311⟩,
  ⟨2707,9,790360,5299977,495518385640⟩,
  ⟨2711,9,790508,5292154,495596207804⟩,
  ⟨2713,9,790582,5288251,495635118886⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_20 : Allowance.Span plan30 false 2589 2717 107854748 9892238303476 :=
  Allowance.paid (xs:=terms30_20) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_21 : List Term :=
  [⟨2719,9,790802,5276578,495750800482⟩,
  ⟨2729,9,791170,5257235,495944304242⟩,
  ⟨2731,9,791243,5253384,495982689498⟩,
  ⟨2741,9,791608,5234211,496174615782⟩,
  ⟨2749,9,791900,5218973,496328156809⟩,
  ⟨2753,9,792045,5211387,496404401497⟩,
  ⟨2767,9,792552,5185010,496670994992⟩,
  ⟨2777,9,792913,5166332,496860817973⟩,
  ⟨2789,9,793344,5144095,497087448736⟩,
  ⟨2791,9,793416,5140408,497125308167⟩,
  ⟨2797,9,793631,5129377,497238360635⟩,
  ⟨2801,9,793774,5122049,497313553672⟩,
  ⟨2803,9,793845,5118393,497350887278⟩,
  ⟨2819,9,794414,5089332,497650081950⟩,
  ⟨2833,9,794910,5064173,497910891365⟩,
  ⟨2837,9,795051,5057030,497985032752⟩,
  ⟨2843,9,795262,5046354,498095981918⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_21 : Allowance.Span plan30 false 2717 2845 87714321 8447874327748 :=
  Allowance.paid (xs:=terms30_21) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_22 : List Term :=
  [⟨2851,9,795543,5032189,498243738865⟩,
  ⟨2857,9,795753,5021617,498354162206⟩,
  ⟨2861,9,795893,5014594,498427777767⟩,
  ⟨2879,9,796520,4983231,498757470315⟩,
  ⟨2887,9,796798,4969417,498903649785⟩,
  ⟨2897,9,797144,4952258,499085585385⟩,
  ⟨2903,9,797350,4942019,499193905425⟩,
  ⟨2909,9,797557,4931822,499302751290⟩,
  ⟨2917,9,797832,4918292,499447353284⟩,
  ⟨2927,9,798174,4901483,499627185583⟩,
  ⟨2939,9,798583,4881463,499842248185⟩,
  ⟨2953,9,799058,4858312,500092015266⟩,
  ⟨2957,9,799194,4851738,500163527526⟩,
  ⟨2963,9,799396,4841910,500269744263⟩,
  ⟨2969,9,799599,4832122,500376486826⟩,
  ⟨2971,9,799666,4828868,500411717130⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_22 : Allowance.Span plan30 false 2845 2973 78761335 7990499319101 :=
  Allowance.paid (xs:=terms30_22) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_23 : List Term :=
  [⟨2999,9,800604,4783769,500904941388⟩,
  ⟨3001,9,800671,4780579,500940171692⟩,
  ⟨3011,9,801003,4764697,501114745736⟩,
  ⟨3019,9,801269,4752067,501254615301⟩,
  ⟨3023,9,801401,4745777,501324024259⟩,
  ⟨3037,9,801863,4723893,501566955609⟩,
  ⟨3041,9,801995,4717677,501636364567⟩,
  ⟨3049,9,802257,4705295,501774130830⟩,
  ⟨3061,9,802650,4686843,501980780226⟩,
  ⟨3067,9,802846,4677671,502083842011⟩,
  ⟨3079,9,803237,4659434,502289439756⟩,
  ⟨3083,9,803366,4653387,502357271237⟩,
  ⟨3089,9,803561,4644345,502459807197⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_23 : Allowance.Span plan30 false 2973 3101 61295434 6521687089809 :=
  Allowance.paid (xs:=terms30_23) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_24 : List Term :=
  [⟨3109,9,804206,4614459,502798964602⟩,
  ⟨3119,9,804527,4599659,502967754566⟩,
  ⟨3121,9,804591,4596711,503001407394⟩,
  ⟨3137,9,805103,4573258,503270630016⟩,
  ⟨3163,9,805928,4535654,503704435999⟩,
  ⟨3167,9,806055,4529924,503771215830⟩,
  ⟨3169,9,806118,4527064,503804342832⟩,
  ⟨3181,9,806496,4509981,504003104846⟩,
  ⟨3187,9,806684,4501487,504101960028⟩,
  ⟨3191,9,806809,4495843,504167688207⟩,
  ⟨3203,9,807185,4478994,504365398570⟩,
  ⟨3209,9,807372,4470617,504463727926⟩,
  ⟨3217,9,807621,4459496,504594658459⟩,
  ⟨3221,9,807745,4453956,504659860813⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_24 : Allowance.Span plan30 false 3101 3229 63347103 7053675150088 :=
  Allowance.paid (xs:=terms30_24) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_25 : List Term :=
  [⟨3229,9,807993,4442918,504790265521⟩,
  ⟨3251,9,808672,4412843,505147300991⟩,
  ⟨3253,9,808734,4410129,505179902168⟩,
  ⟨3257,9,808857,4404711,505244578696⟩,
  ⟨3259,9,808918,4402007,505276654048⟩,
  ⟨3271,9,809286,4385853,505470157807⟩,
  ⟨3299,9,810138,4348617,505918161077⟩,
  ⟨3301,9,810199,4345981,505950236429⟩,
  ⟨3307,9,810380,4338094,506045410832⟩,
  ⟨3313,9,810561,4330235,506140585236⟩,
  ⟨3319,9,810742,4322405,506235759640⟩,
  ⟨3323,9,810863,4317200,506299384517⟩,
  ⟨3329,9,811043,4309417,506394033095⟩,
  ⟨3331,9,811103,4306828,506425582621⟩,
  ⟨3343,9,811463,4291364,506614879778⟩,
  ⟨3347,9,811582,4286234,506677453004⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_25 : Allowance.Span plan30 false 3229 3357 69654836 8093810345460 :=
  Allowance.paid (xs:=terms30_25) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_26 : List Term :=
  [⟨3359,9,811940,4270917,506865698510⟩,
  ⟨3361,9,812000,4268375,506897248036⟩,
  ⟨3371,9,812297,4255709,507053418190⟩,
  ⟨3373,9,812356,4253185,507084441890⟩,
  ⟨3389,9,812830,4233099,507333683146⟩,
  ⟨3391,9,812889,4230601,507364706847⟩,
  ⟨3407,9,813359,4210728,507611844801⟩,
  ⟨3413,9,813535,4203323,507704390077⟩,
  ⟨3433,9,814119,4178828,508011472131⟩,
  ⟨3449,9,814584,4159437,508255980958⟩,
  ⟨3457,9,814816,4149809,508377972458⟩,
  ⟨3461,9,814932,4145011,508438968209⟩,
  ⟨3463,9,814990,4142617,508469466084⟩,
  ⟨3467,9,815105,4137836,508529936009⟩,
  ⟨3469,9,815163,4135449,508560433884⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_26 : Allowance.Span plan30 false 3357 3485 62974924 7616559661230 :=
  Allowance.paid (xs:=terms30_26) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_27 : List Term :=
  [⟨3491,9,815795,4109381,508892755559⟩,
  ⟨3499,9,816024,4099982,509013169583⟩,
  ⟨3511,9,816366,4085965,509193001881⟩,
  ⟨3517,9,816537,4078993,509282918031⟩,
  ⟨3527,9,816821,4067424,509432252454⟩,
  ⟨3529,9,816877,4065119,509461698678⟩,
  ⟨3533,9,816991,4060515,509521642778⟩,
  ⟨3539,9,817160,4053629,509610507276⟩,
  ⟨3541,9,817217,4051339,509640479326⟩,
  ⟨3547,9,817386,4044483,509729343824⟩,
  ⟨3557,9,817668,4033110,509877626597⟩,
  ⟨3559,9,817724,4030843,509907072821⟩,
  ⟨3571,9,818061,4017294,510084275992⟩,
  ⟨3581,9,818340,4006072,510230981289⟩,
  ⟨3583,9,818396,4003835,510260427513⟩,
  ⟨3593,9,818675,3992689,510407132809⟩,
  ⟨3607,9,819064,3977188,510611678903⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_27 : Allowance.Span plan30 false 3485 3613 68777861 8665156965314 :=
  Allowance.paid (xs:=terms30_27) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_28 : List Term :=
  [⟨3613,9,819230,3970581,510698965925⟩,
  ⟨3617,9,819341,3966189,510757332548⟩,
  ⟨3623,9,819506,3959619,510844093745⟩,
  ⟨3631,9,819727,3950892,510960301166⟩,
  ⟨3637,9,819892,3944373,511047062362⟩,
  ⟨3643,9,820057,3937874,511133823559⟩,
  ⟨3659,9,820495,3920650,511364135099⟩,
  ⟨3671,9,820822,3907831,511536080016⟩,
  ⟨3673,9,820877,3905702,511565000415⟩,
  ⟨3677,9,820986,3901452,511622315387⟩,
  ⟨3691,9,821366,3886650,511822129052⟩,
  ⟨3697,9,821528,3880341,511907312773⟩,
  ⟨3701,9,821636,3876146,511964101920⟩,
  ⟨3709,9,821852,3867783,512077680213⟩,
  ⟨3719,9,822122,3857380,512219653081⟩,
  ⟨3727,9,822336,3849098,512332179724⟩,
  ⟨3733,9,822497,3842910,512416837618⟩,
  ⟨3739,9,822658,3836741,512501495513⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_28 : Allowance.Span plan30 false 3613 3741 70262212 9208770500116 :=
  Allowance.paid (xs:=terms30_28) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_29 : List Term :=
  [⟨3761,9,823245,3814292,512810155043⟩,
  ⟨3767,9,823404,3808215,512893761287⟩,
  ⟨3769,9,823457,3806194,512921630035⟩,
  ⟨3779,9,823722,3796119,513060973775⟩,
  ⟨3793,9,824092,3782104,513255529186⟩,
  ⟨3797,9,824197,3778119,513310740857⟩,
  ⟨3803,9,824355,3772156,513393821275⟩,
  ⟨3821,9,824827,3754382,513642010880⟩,
  ⟨3823,9,824880,3752417,513669879628⟩,
  ⟨3833,9,825141,3742625,513807120066⟩,
  ⟨3847,9,825505,3729001,513998520525⟩,
  ⟨3851,9,825609,3725127,514053206370⟩,
  ⟨3853,9,825661,3723193,514080549292⟩,
  ⟨3863,9,825920,3713552,514216738080⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_29 : Allowance.Span plan30 false 3741 3869 52697496 7189114636299 :=
  Allowance.paid (xs:=terms30_29) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_30 : List Term :=
  [⟨3877,9,826282,3700139,514407086887⟩,
  ⟨3881,9,826385,3696324,514461246907⟩,
  ⟨3889,9,826591,3688719,514569566946⟩,
  ⟨3907,9,827053,3671720,514812498297⟩,
  ⟨3911,9,827155,3667964,514866132491⟩,
  ⟨3917,9,827309,3662344,514947109608⟩,
  ⟨3919,9,827360,3660474,514973926705⟩,
  ⟨3923,9,827462,3656741,515027560899⟩,
  ⟨3929,9,827615,3651155,515108012191⟩,
  ⟨3931,9,827665,3649297,515134303462⟩,
  ⟨3943,9,827970,3638188,515294680220⟩,
  ⟨3947,9,828072,3634500,515348314414⟩,
  ⟨3967,9,828577,3616172,515613856258⟩,
  ⟨3989,9,829130,3596223,515904637723⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_30 : Allowance.Span plan30 false 3869 3997 51189960 7210468933008 :=
  Allowance.paid (xs:=terms30_30) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_31 : List Term :=
  [⟨4001,9,829430,3585435,516062385354⟩,
  ⟨4003,9,829480,3583643,516088676625⟩,
  ⟨4007,9,829580,3580065,516141259169⟩,
  ⟨4013,9,829730,3574711,516220132984⟩,
  ⟨4019,9,829879,3569372,516298480974⟩,
  ⟨4021,9,829929,3567597,516324772245⟩,
  ⟨4027,9,830078,3562280,516403120235⟩,
  ⟨4049,9,830623,3542920,516689695097⟩,
  ⟨4051,9,830672,3541170,516715460543⟩,
  ⟨4057,9,830820,3535932,516793282707⟩,
  ⟨4073,9,831214,3522038,517000457928⟩,
  ⟨4079,9,831361,3516856,517077754267⟩,
  ⟨4091,9,831655,3506538,517232346945⟩,
  ⟨4093,9,831704,3504824,517258112391⟩,
  ⟨4099,9,831850,3499692,517334882904⟩,
  ⟨4111,9,832143,3489474,517488949757⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_31 : Allowance.Span plan30 false 3997 4125 56682547 8267129770125 :=
  Allowance.paid (xs:=terms30_31) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_32 : List Term :=
  [⟨4127,9,832531,3475943,517692970025⟩,
  ⟨4129,9,832580,3474258,517718735471⟩,
  ⟨4133,9,832676,3470895,517769214713⟩,
  ⟨4139,9,832821,3465862,517845459401⟩,
  ⟨4153,9,833159,3454176,518023188398⟩,
  ⟨4157,9,833255,3450851,518073667639⟩,
  ⟨4159,9,833303,3449192,518098907260⟩,
  ⟨4177,9,833735,3434324,518326063848⟩,
  ⟨4201,9,834308,3414700,518627361822⟩,
  ⟨4211,9,834546,3406589,518752508275⟩,
  ⟨4217,9,834688,3401741,518827175487⟩,
  ⟨4219,9,834736,3400128,518852415108⟩,
  ⟨4229,9,834973,3392086,518977035735⟩,
  ⟨4231,9,835020,3390482,519001749531⟩,
  ⟨4241,9,835256,3382486,519125844333⟩,
  ⟨4243,9,835303,3380891,519150558129⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_32 : Allowance.Span plan30 false 4125 4253 54844604 8294862855175 :=
  Allowance.paid (xs:=terms30_32) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_33 : List Term :=
  [⟨4253,9,835538,3372940,519274127106⟩,
  ⟨4259,9,835679,3368187,519348268492⟩,
  ⟨4261,9,835726,3366605,519372982287⟩,
  ⟨4271,9,835961,3358721,519496551264⟩,
  ⟨4273,9,836008,3357149,519521265060⟩,
  ⟨4283,9,836241,3349308,519643782386⟩,
  ⟨4289,9,836381,3344622,519717397947⟩,
  ⟨4297,9,836568,3338394,519815727303⟩,
  ⟨4327,9,837263,3315242,520181175980⟩,
  ⟨4337,9,837494,3307597,520302641655⟩,
  ⟨4339,9,837540,3306072,520326829625⟩,
  ⟨4349,9,837771,3298468,520448295300⟩,
  ⟨4357,9,837954,3292410,520544521355⟩,
  ⟨4363,9,838092,3287881,520617085265⟩,
  ⟨4373,9,838321,3280361,520737499289⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_33 : Allowance.Span plan30 false 4253 4381 49943957 7799348150314 :=
  Allowance.paid (xs:=terms30_33) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_34 : List Term :=
  [⟨4391,9,838732,3266911,520953613543⟩,
  ⟨4397,9,838868,3262452,521025125802⟩,
  ⟨4409,9,839141,3253571,521168676145⟩,
  ⟨4421,9,839413,3244737,521311700663⟩,
  ⟨4423,9,839458,3243270,521335362808⟩,
  ⟨4441,9,839864,3230121,521548847934⟩,
  ⟨4447,9,839999,3225762,521619834368⟩,
  ⟨4451,9,840089,3222863,521667158657⟩,
  ⟨4457,9,840224,3218523,521738145090⟩,
  ⟨4463,9,840358,3214195,521808605699⟩,
  ⟨4481,9,840761,3201281,522020513349⟩,
  ⟨4483,9,840805,3199853,522043649668⟩,
  ⟨4493,9,841028,3192729,522160908739⟩,
  ⟨4507,9,841339,3182809,522324440449⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_34 : Allowance.Span plan30 false 4381 4509 45159077 7302726582914 :=
  Allowance.paid (xs:=terms30_34) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_35 : List Term :=
  [⟨4513,9,841472,3178577,522394375232⟩,
  ⟨4517,9,841561,3175762,522441173696⟩,
  ⟨4519,9,841605,3174356,522464310015⟩,
  ⟨4523,9,841694,3171548,522511108479⟩,
  ⟨4547,9,842223,3154804,522789270133⟩,
  ⟨4549,9,842267,3153417,522812406452⟩,
  ⟨4561,9,842530,3145118,522950698542⟩,
  ⟨4567,9,842662,3140985,523020107499⟩,
  ⟨4583,9,843011,3130017,523203620575⟩,
  ⟨4591,9,843186,3124562,523295640026⟩,
  ⟨4597,9,843316,3120483,523363997333⟩,
  ⟨4603,9,843447,3116414,523432880465⟩,
  ⟨4621,9,843837,3104273,523637952384⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_35 : Allowance.Span plan30 false 4509 4637 40890316 6798317540831 :=
  Allowance.paid (xs:=terms30_35) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_36 : List Term :=
  [⟨4637,9,844183,3093559,523819887984⟩,
  ⟨4639,9,844226,3092225,523842498478⟩,
  ⟨4643,9,844312,3089560,523887719465⟩,
  ⟨4649,9,844441,3085572,523955550946⟩,
  ⟨4651,9,844484,3084245,523978161440⟩,
  ⟨4657,9,844613,3080270,524045992921⟩,
  ⟨4663,9,844742,3076306,524113824402⟩,
  ⟨4673,9,844956,3069722,524226351045⟩,
  ⟨4679,9,845084,3065784,524293656701⟩,
  ⟨4691,9,845341,3057940,524428793837⟩,
  ⟨4703,9,845596,3050136,524562879323⟩,
  ⟨4721,9,845978,3038504,524763744639⟩,
  ⟨4723,9,846020,3037217,524785829307⟩,
  ⟨4729,9,846147,3033363,524852609137⟩,
  ⟨4733,9,846232,3030799,524897304299⟩,
  ⟨4751,9,846612,3019313,525097117964⟩,
  ⟨4759,9,846780,3014237,525185456637⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_36 : Allowance.Span plan30 false 4637 4765 52018752 8914737378525 :=
  Allowance.paid (xs:=terms30_36) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_37 : List Term :=
  [⟨4783,9,847283,2999109,525449946830⟩,
  ⟨4787,9,847366,2996602,525493590341⟩,
  ⟨4789,9,847408,2995351,525515675010⟩,
  ⟨4793,9,847492,2992850,525559844346⟩,
  ⟨4799,9,847617,2989108,525625572525⟩,
  ⟨4801,9,847658,2987862,525647131368⟩,
  ⟨4813,9,847908,2980411,525778587727⟩,
  ⟨4817,9,847991,2977936,525822231238⟩,
  ⟨4831,9,848281,2969304,525974720614⟩,
  ⟨4861,9,848900,2950975,526300206557⟩,
  ⟨4871,9,849106,2944916,526408526597⟩,
  ⟨4877,9,849229,2941292,526473203125⟩,
  ⟨4889,9,849475,2934071,526602556182⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_37 : Allowance.Span plan30 false 4765 4893 38659787 6836651792460 :=
  Allowance.paid (xs:=terms30_37) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_38 : List Term :=
  [⟨4903,9,849761,2925691,526752942256⟩,
  ⟨4909,9,849883,2922115,526817092959⟩,
  ⟨4919,9,850087,2916173,526924361348⟩,
  ⟨4931,9,850330,2909075,527052136928⟩,
  ⟨4933,9,850371,2907895,527073695771⟩,
  ⟨4937,9,850452,2905539,527116287631⟩,
  ⟨4943,9,850573,2902011,527179912509⟩,
  ⟨4951,9,850735,2897321,527265096229⟩,
  ⟨4957,9,850856,2893813,527328721107⟩,
  ⟨4967,9,851058,2887986,527434937844⟩,
  ⟨4969,9,851098,2886824,527455970862⟩,
  ⟨4973,9,851178,2884501,527498036896⟩,
  ⟨4987,9,851459,2876402,527645793843⟩,
  ⟨4993,9,851580,2872945,527709418721⟩,
  ⟨4999,9,851700,2869496,527772517773⟩,
  ⟨5003,9,851780,2867201,527814583808⟩,
  ⟨5009,9,851900,2863766,527877682860⟩,
  ⟨5011,9,851940,2862623,527898715877⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_38 : Allowance.Span plan30 false 4893 5021 52051377 9492617905222 :=
  Allowance.paid (xs:=terms30_38) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_39 : List Term :=
  [⟨5021,9,852139,2856920,528003355139⟩,
  ⟨5023,9,852179,2855782,528024388156⟩,
  ⟨5039,9,852497,2846713,528191600644⟩,
  ⟨5051,9,852735,2839948,528316747098⟩,
  ⟨5059,9,852893,2835457,528399827516⟩,
  ⟨5077,9,853248,2825402,528586495545⟩,
  ⟨5081,9,853327,2823177,528628035755⟩,
  ⟨5087,9,853445,2819846,528690083156⟩,
  ⟨5099,9,853680,2813209,528813652133⟩,
  ⟨5101,9,853720,2812106,528834685150⟩,
  ⟨5107,9,853837,2808801,528896206726⟩,
  ⟨5113,9,853955,2805505,528958254127⟩,
  ⟨5119,9,854072,2802216,529019775703⟩,
  ⟨5147,9,854617,2786968,529306350565⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_39 : Allowance.Span plan30 false 5021 5149 39532050 7400669457413 :=
  Allowance.paid (xs:=terms30_39) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_40 : List Term :=
  [⟨5153,4,854734,3340467,286932451821⟩,
  ⟨5167,4,855005,3331414,287017951036⟩,
  ⟨5171,4,855083,3328837,287042559667⟩,
  ⟨5179,4,855237,3323694,287091145937⟩,
  ⟨5189,4,855430,3317287,287152036522⟩,
  ⟨5197,4,855584,3312180,287200622792⟩,
  ⟨5209,4,855815,3304548,287273502197⟩,
  ⟨5227,4,856160,3293166,287382348062⟩,
  ⟨5231,4,856236,3290648,287406325702⟩,
  ⟨5233,4,856275,3289390,287418630017⟩,
  ⟨5237,4,856351,3286877,287442607657⟩,
  ⟨5261,4,856808,3271880,287586788991⟩,
  ⟨5273,4,857036,3264432,287658721911⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_40 : Allowance.Span plan30 false 5149 5277 42954820 3734605692312 :=
  Allowance.paid (xs:=terms30_40) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_41 : List Term :=
  [⟨5279,4,857150,3260721,287694688370⟩,
  ⟨5281,4,857188,3259486,287706677190⟩,
  ⟨5297,4,857490,3249639,287801956759⟩,
  ⟨5303,4,857603,3245961,287837607723⟩,
  ⟨5309,4,857716,3242292,287873258688⟩,
  ⟨5323,4,857980,3233763,287956549436⟩,
  ⟨5333,4,858167,3227698,288015547050⟩,
  ⟨5347,4,858430,3219246,288098522304⟩,
  ⟨5351,4,858504,3216839,288121868953⟩,
  ⟨5381,4,859063,3198901,288298230804⟩,
  ⟨5387,4,859175,3195337,288333566273⟩,
  ⟨5393,4,859286,3191782,288368586247⟩,
  ⟨5399,4,859397,3188234,288403606221⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_41 : Allowance.Span plan30 false 5277 5405 41929899 3744510666018 :=
  Allowance.paid (xs:=terms30_41) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_42 : List Term :=
  [⟨5407,4,859545,3183516,288450299519⟩,
  ⟨5413,4,859656,3179986,288485319493⟩,
  ⟨5417,4,859730,3177638,288508666142⟩,
  ⟨5419,4,859767,3176465,288520339467⟩,
  ⟨5431,4,859988,3169445,288590063920⟩,
  ⟨5437,4,860099,3165947,288625083893⟩,
  ⟨5441,4,860172,3163619,288648115048⟩,
  ⟨5443,4,860209,3162456,288659788372⟩,
  ⟨5449,4,860319,3158973,288694492851⟩,
  ⟨5471,4,860722,3146268,288821637441⟩,
  ⟨5477,4,860832,3142821,288856341919⟩,
  ⟨5479,4,860868,3141673,288867699749⟩,
  ⟨5483,4,860941,3139381,288890730903⟩,
  ⟨5501,4,861269,3129107,288994213348⟩,
  ⟨5503,4,861305,3127969,289005571178⟩,
  ⟨5507,4,861378,3125697,289028602332⟩,
  ⟨5519,4,861596,3118899,289097380298⟩,
  ⟨5521,4,861632,3117769,289108738128⟩,
  ⟨5527,4,861741,3114384,289143127111⟩,
  ⟨5531,4,861813,3112131,289165842770⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_42 : Allowance.Span plan30 false 5405 5533 62954144 5776162053882 :=
  Allowance.paid (xs:=terms30_42) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_43 : List Term :=
  [⟨5557,4,862282,3097568,289313810047⟩,
  ⟨5563,4,862390,3094226,289347883535⟩,
  ⟨5569,4,862498,3090892,289381957023⟩,
  ⟨5573,4,862569,3088673,289404357187⟩,
  ⟨5581,4,862713,3084245,289449788504⟩,
  ⟨5591,4,862892,3078728,289506262156⟩,
  ⟨5623,4,863463,3061204,289686409950⟩,
  ⟨5639,4,863747,3052516,289776010604⟩,
  ⟨5641,4,863782,3051434,289787052938⟩,
  ⟨5647,4,863888,3048191,289820495436⟩,
  ⟨5651,4,863959,3046033,289842895599⟩,
  ⟨5653,4,863995,3044955,289854253428⟩,
  ⟨5657,4,864065,3042802,289876338097⟩,
  ⟨5659,4,864101,3041726,289887695926⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_43 : Allowance.Span plan30 false 5533 5661 42923193 4054935210430 :=
  Allowance.paid (xs:=terms30_43) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_44 : List Term :=
  [⟨5669,4,864277,3036360,289943223092⟩,
  ⟨5683,4,864524,3028878,290021150421⟩,
  ⟨5689,4,864629,3025683,290054277424⟩,
  ⟨5693,4,864700,3023557,290076677587⟩,
  ⟨5701,4,864840,3019313,290120846924⟩,
  ⟨5711,4,865015,3014026,290176058594⟩,
  ⟨5717,4,865120,3010862,290209185597⟩,
  ⟨5737,4,865470,3000364,290319608938⟩,
  ⟨5741,4,865539,2998273,290341378111⟩,
  ⟨5743,4,865574,2997229,290352420445⟩,
  ⟨5749,4,865679,2994100,290385547447⟩,
  ⟨5779,4,866199,2978554,290549604983⟩,
  ⟨5783,4,866268,2976494,290571374156⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_44 : Allowance.Span plan30 false 5661 5789 39103693 3773121353719 :=
  Allowance.paid (xs:=terms30_44) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_45 : List Term :=
  [⟨5791,4,866407,2972381,290615227997⟩,
  ⟨5801,4,866579,2967256,290669493182⟩,
  ⟨5807,4,866682,2964190,290701989193⟩,
  ⟨5813,4,866786,2961130,290734800701⟩,
  ⟨5821,4,866923,2957060,290778023551⟩,
  ⟨5827,4,867026,2954014,290810519563⟩,
  ⟨5839,4,867232,2947942,290875511587⟩,
  ⟨5843,4,867300,2945924,290896965264⟩,
  ⟨5849,4,867403,2942901,290929461276⟩,
  ⟨5851,4,867437,2941895,290940188115⟩,
  ⟨5857,4,867540,2938881,290972684127⟩,
  ⟨5861,4,867608,2936875,290994137805⟩,
  ⟨5867,4,867710,2933871,291026318321⟩,
  ⟨5869,4,867744,2932871,291037045160⟩,
  ⟨5879,4,867915,2927881,291090994850⟩,
  ⟨5881,4,867949,2926886,291101721689⟩,
  ⟨5897,4,868220,2918943,291187220904⟩,
  ⟨5903,4,868322,2915975,291219401421⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_45 : Allowance.Span plan30 false 5789 5917 52986876 5236581704706 :=
  Allowance.paid (xs:=terms30_45) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_46 : List Term :=
  [⟨5923,4,868660,2906127,291326038819⟩,
  ⟨5927,4,868728,2904166,291347492497⟩,
  ⟨5939,4,868930,2898297,291411222539⟩,
  ⟨5953,4,869166,2891480,291485679421⟩,
  ⟨5981,4,869635,2877941,291633646698⟩,
  ⟨5987,4,869735,2875056,291665196224⟩,
  ⟨6007,4,870069,2865482,291770571641⟩,
  ⟨6011,4,870135,2863575,291791394328⟩,
  ⟨6029,4,870434,2855024,291885727411⟩,
  ⟨6037,4,870567,2851240,291927688281⟩,
  ⟨6043,4,870666,2848409,291958922311⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_46 : Allowance.Span plan30 false 5917 6045 31636797 3208203580170 :=
  Allowance.paid (xs:=terms30_46) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_47 : List Term :=
  [⟨6047,4,870732,2846524,291979744999⟩,
  ⟨6053,4,870831,2843702,292010979029⟩,
  ⟨6067,4,871062,2837139,292083858435⟩,
  ⟨6073,4,871161,2834336,292115092465⟩,
  ⟨6079,4,871260,2831538,292146326496⟩,
  ⟨6089,4,871424,2826887,292198067719⟩,
  ⟨6091,4,871457,2825958,292208479062⟩,
  ⟨6101,4,871621,2821326,292260220285⟩,
  ⟨6113,4,871818,2815787,292322372852⟩,
  ⟨6121,4,871949,2812106,292363702731⟩,
  ⟨6131,4,872112,2807518,292415128458⟩,
  ⟨6133,4,872144,2806603,292425224306⟩,
  ⟨6143,4,872307,2802033,292476650034⟩,
  ⟨6151,4,872437,2798388,292517664418⟩,
  ⟨6163,4,872632,2792939,292579185994⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_47 : Allowance.Span plan30 false 6045 6173 42302784 4384102697283 :=
  Allowance.paid (xs:=terms30_47) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_48 : List Term :=
  [⟨6173,4,872795,2788413,292630611721⟩,
  ⟨6197,4,873183,2777613,292753023882⟩,
  ⟨6199,4,873215,2776716,292763119730⟩,
  ⟨6203,4,873279,2774925,292783311427⟩,
  ⟨6211,4,873408,2771351,292824010316⟩,
  ⟨6217,4,873505,2768676,292854613356⟩,
  ⟨6221,4,873569,2766895,292874805053⟩,
  ⟨6229,4,873698,2763341,292915503941⟩,
  ⟨6247,4,873986,2755377,293006366576⟩,
  ⟨6257,4,874146,2750973,293056845818⟩,
  ⟨6263,4,874242,2748337,293087133363⟩,
  ⟨6269,4,874338,2745706,293117420908⟩,
  ⟨6271,4,874370,2744830,293127516756⟩,
  ⟨6277,4,874465,2742206,293157488806⟩,
  ⟨6287,4,874624,2737844,293207652553⟩,
  ⟨6299,4,874815,2732627,293267912147⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_48 : Allowance.Span plan30 false 6173 6301 44145830 4687427336353 :=
  Allowance.paid (xs:=terms30_48) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_49 : List Term :=
  [⟨6301,4,874847,2731760,293278007996⟩,
  ⟨6311,4,875005,2727431,293327856247⟩,
  ⟨6317,4,875100,2724840,293357828297⟩,
  ⟨6323,4,875195,2722254,293387800346⟩,
  ⟨6329,4,875290,2719672,293417772396⟩,
  ⟨6337,4,875417,2716239,293457840294⟩,
  ⟨6343,4,875511,2713669,293487496849⟩,
  ⟨6353,4,875669,2709397,293537345100⟩,
  ⟨6359,4,875763,2706840,293567001654⟩,
  ⟨6361,4,875795,2705989,293577097503⟩,
  ⟨6367,4,875889,2703438,293606754057⟩,
  ⟨6373,4,875983,2700893,293636410612⟩,
  ⟨6379,4,876077,2698352,293666067166⟩,
  ⟨6389,4,876234,2694128,293715599922⟩,
  ⟨6397,4,876359,2690758,293755036830⟩,
  ⟨6421,4,876733,2680699,293873032057⟩,
  ⟨6427,4,876827,2678196,293902688611⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_49 : Allowance.Span plan30 false 6301 6429 46024555 4990551635937 :=
  Allowance.paid (xs:=terms30_49) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_50 : List Term :=
  [⟨6449,4,877169,2669058,294010587991⟩,
  ⟨6451,4,877200,2668231,294020368344⟩,
  ⟨6469,4,877478,2660805,294108076026⟩,
  ⟨6473,4,877540,2659161,294127636732⟩,
  ⟨6481,4,877664,2655878,294166758145⟩,
  ⟨6491,4,877818,2651785,294215344415⟩,
  ⟨6521,4,878279,2639584,294360787730⟩,
  ⟨6529,4,878401,2636349,294399278152⟩,
  ⟨6547,4,878677,2629100,294486354843⟩,
  ⟨6551,4,878738,2627494,294505600054⟩,
  ⟨6553,4,878768,2626692,294515064912⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_50 : Allowance.Span plan30 false 6429 6557 29124137 3236915857344 :=
  Allowance.paid (xs:=terms30_50) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_51 : List Term :=
  [⟨6563,4,878921,2622689,294563335687⟩,
  ⟨6569,4,879012,2620293,294592045756⟩,
  ⟨6571,4,879043,2619496,294601826109⟩,
  ⟨6577,4,879134,2617106,294630536177⟩,
  ⟨6581,4,879195,2615515,294649781388⟩,
  ⟨6599,4,879468,2608379,294735911595⟩,
  ⟨6607,4,879589,2605221,294774086521⟩,
  ⟨6619,4,879770,2600497,294831191163⟩,
  ⟨6637,4,880042,2593443,294917005874⟩,
  ⟨6653,4,880283,2587205,294993040232⟩,
  ⟨6659,4,880373,2584873,295021434805⟩,
  ⟨6661,4,880403,2584097,295030899663⟩,
  ⟨6673,4,880583,2579450,295087688810⟩,
  ⟨6679,4,880673,2577132,295116083383⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_51 : Allowance.Span plan30 false 6557 6685 36415396 4127544867163 :=
  Allowance.paid (xs:=terms30_51) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_52 : List Term :=
  [⟨6689,4,880822,2573279,295163092177⟩,
  ⟨6691,4,880852,2572509,295172557035⟩,
  ⟨6701,4,881002,2568670,295219881324⟩,
  ⟨6703,4,881032,2567903,295229346182⟩,
  ⟨6709,4,881121,2565606,295257425260⟩,
  ⟨6719,4,881270,2561787,295304434054⟩,
  ⟨6733,4,881478,2556460,295370057068⟩,
  ⟨6737,4,881538,2554942,295388986784⟩,
  ⟨6761,4,881893,2545871,295500987601⟩,
  ⟨6763,4,881923,2545118,295510452459⟩,
  ⟨6779,4,882159,2539110,295584909341⟩,
  ⟨6781,4,882188,2538361,295594058703⟩,
  ⟨6791,4,882336,2534623,295640752002⟩,
  ⟨6793,4,882365,2533876,295649901364⟩,
  ⟨6803,4,882512,2530151,295696279168⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_52 : Allowance.Span plan30 false 6685 6813 38288266 4431283120522 :=
  Allowance.paid (xs:=terms30_52) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_53 : List Term :=
  [⟨6823,4,882806,2522733,295789034774⟩,
  ⟨6827,4,882865,2521255,295807648994⟩,
  ⟨6829,4,882894,2520517,295816798357⟩,
  ⟨6833,4,882952,2519041,295835097082⟩,
  ⟨6841,4,883069,2516095,295872010028⟩,
  ⟨6857,4,883303,2510223,295945835919⟩,
  ⟨6863,4,883390,2508028,295973284006⟩,
  ⟨6869,4,883478,2505837,296001047589⟩,
  ⟨6871,4,883507,2505107,296010196952⟩,
  ⟨6883,4,883681,2500739,296065093127⟩,
  ⟨6899,4,883914,2494939,296138603523⟩,
  ⟨6907,4,884030,2492049,296175200973⟩,
  ⟨6911,4,884087,2490606,296193184203⟩,
  ⟨6917,4,884174,2488445,296220632291⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_53 : Allowance.Span plan30 false 6813 6941 35095614 4143843667818 :=
  Allowance.paid (xs:=terms30_53) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_54 : List Term :=
  [⟨6947,4,884607,2477698,296357241738⟩,
  ⟨6949,4,884636,2476984,296366391101⟩,
  ⟨6959,4,884780,2473424,296411822418⟩,
  ⟨6961,4,884808,2472714,296420656286⟩,
  ⟨6967,4,884894,2470584,296447788878⟩,
  ⟨6971,4,884952,2469166,296466087603⟩,
  ⟨6977,4,885038,2467042,296493220196⟩,
  ⟨6983,4,885124,2464922,296520352788⟩,
  ⟨6991,4,885238,2462101,296556319248⟩,
  ⟨6997,4,885324,2459990,296583451840⟩,
  ⟨7001,4,885381,2458584,296601435070⟩,
  ⟨7013,4,885553,2454376,296655700255⟩,
  ⟨7019,4,885638,2452278,296682517352⟩,
  ⟨7027,4,885752,2449486,296718483812⟩,
  ⟨7039,4,885923,2445309,296772433501⟩,
  ⟨7043,4,885979,2443920,296790101236⟩,
  ⟨7057,4,886178,2439071,296852884793⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_54 : Allowance.Span plan30 false 6941 7069 41837649 5041696888115 :=
  Allowance.paid (xs:=terms30_54) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_55 : List Term :=
  [⟨7069,4,886348,2434930,296906518987⟩,
  ⟨7079,4,886489,2431490,296951003819⟩,
  ⟨7103,4,886828,2423273,297057956712⟩,
  ⟨7109,4,886912,2421228,297084458314⟩,
  ⟨7121,4,887081,2417147,297137777013⟩,
  ⟨7127,4,887165,2415112,297164278615⟩,
  ⟨7129,4,887193,2414434,297173112482⟩,
  ⟨7151,4,887501,2407005,297270285022⟩,
  ⟨7159,4,887613,2404315,297305620491⟩,
  ⟨7177,4,887864,2398284,297384809802⟩,
  ⟨7187,4,888003,2394947,297428663643⟩,
  ⟨7193,4,888087,2392949,297455165245⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_55 : Allowance.Span plan30 false 7069 7197 28955114 3566319650145 :=
  Allowance.paid (xs:=terms30_55) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_56 : List Term :=
  [⟨7207,4,888281,2388300,297516371325⟩,
  ⟨7211,4,888337,2386975,297534039060⟩,
  ⟨7213,4,888365,2386313,297542872927⟩,
  ⟨7219,4,888448,2384329,297569059034⟩,
  ⟨7229,4,888586,2381030,297612597380⟩,
  ⟨7237,4,888697,2378398,297647617354⟩,
  ⟨7243,4,888780,2376427,297673803460⟩,
  ⟨7247,4,888835,2375116,297691155700⟩,
  ⟨7253,4,888918,2373151,297717341806⟩,
  ⟨7283,4,889330,2363374,297847325854⟩,
  ⟨7297,4,889522,2358839,297907900944⟩,
  ⟨7307,4,889659,2355610,297951123794⟩,
  ⟨7309,4,889687,2354965,297959957662⟩,
  ⟨7321,4,889851,2351105,298011698884⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_56 : Allowance.Span plan30 false 7197 7325 33213932 4168182865184 :=
  Allowance.paid (xs:=terms30_56) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_57 : List Term :=
  [⟨7331,4,889987,2347897,298054606240⟩,
  ⟨7333,4,890014,2347257,298063124612⟩,
  ⟨7349,4,890232,2342146,298131902579⟩,
  ⟨7351,4,890260,2341509,298140736446⟩,
  ⟨7369,4,890504,2335788,298217717290⟩,
  ⟨7393,4,890829,2328205,298320253249⟩,
  ⟨7411,4,891073,2322549,298397234093⟩,
  ⟨7417,4,891153,2320670,298422473714⟩,
  ⟨7433,4,891369,2315674,298490620690⟩,
  ⟨7451,4,891611,2310079,298566970543⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_57 : Allowance.Span plan30 false 7325 7453 23311774 2982805639456 :=
  Allowance.paid (xs:=terms30_57) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_58 : List Term :=
  [⟨7457,4,891691,2308220,298592210164⟩,
  ⟨7459,4,891718,2307601,298600728536⟩,
  ⟨7477,4,891959,2302045,298676762894⟩,
  ⟨7481,4,892013,2300814,298693799638⟩,
  ⟨7487,4,892093,2298970,298719039259⟩,
  ⟨7489,4,892120,2298356,298727557631⟩,
  ⟨7499,4,892253,2295290,298769518500⟩,
  ⟨7507,4,892360,2292844,298803276493⟩,
  ⟨7517,4,892493,2289793,298845237363⟩,
  ⟨7523,4,892573,2287967,298870476984⟩,
  ⟨7529,4,892652,2286143,298895401109⟩,
  ⟨7537,4,892758,2283717,298928843607⟩,
  ⟨7541,4,892812,2282505,298945880351⟩,
  ⟨7547,4,892891,2280690,298970804476⟩,
  ⟨7549,4,892918,2280086,298979322848⟩,
  ⟨7559,4,893050,2277069,299020968223⟩,
  ⟨7561,4,893076,2276467,299029171100⟩,
  ⟨7573,4,893235,2272859,299079334846⟩,
  ⟨7577,4,893288,2271659,299096056095⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_58 : Allowance.Span plan30 false 7453 7581 43493095 5678244390117 :=
  Allowance.paid (xs:=terms30_58) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_59 : List Term :=
  [⟨7583,4,893367,2269861,299120980220⟩,
  ⟨7589,4,893446,2268066,299145904346⟩,
  ⟨7591,4,893472,2267469,299154107223⟩,
  ⟨7603,4,893630,2263889,299203955474⟩,
  ⟨7607,4,893683,2262699,299220676723⟩,
  ⟨7621,4,893867,2258542,299278727851⟩,
  ⟨7639,4,894103,2253219,299353184732⟩,
  ⟨7643,4,894155,2252040,299369590486⟩,
  ⟨7649,4,894234,2250273,299394514611⟩,
  ⟨7669,4,894495,2244404,299476858874⟩,
  ⟨7673,4,894547,2243234,299493264628⟩,
  ⟨7681,4,894651,2240897,299526076135⟩,
  ⟨7687,4,894729,2239148,299550684765⟩,
  ⟨7691,4,894781,2237983,299567090519⟩,
  ⟨7699,4,894885,2235657,299599902026⟩,
  ⟨7703,4,894937,2234496,299616307779⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_59 : Allowance.Span plan30 false 7581 7709 36021877 4790071826392 :=
  Allowance.paid (xs:=terms30_59) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms30_60 : List Term :=
  [⟨7717,4,895119,2230442,299673727917⟩,
  ⟨7723,4,895196,2228709,299698021052⟩,
  ⟨7727,4,895248,2227555,299714426806⟩,
  ⟨7741,4,895429,2223526,299771531448⟩,
  ⟨7753,4,895584,2220084,299820433213⟩,
  ⟨7757,4,895636,2218939,299836838967⟩,
  ⟨7759,4,895661,2218367,299844726348⟩,
  ⟨7789,4,896047,2209821,299966507519⟩,
  ⟨7793,4,896099,2208687,299982913272⟩,
  ⟨7817,4,896406,2201905,300079770317⟩,
  ⟨7823,4,896483,2200216,300104063452⟩,
  ⟨7829,4,896560,2198529,300128356587⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem cost30_60 : Allowance.Span plan30 false 7709 7837 26586780 3598621316898 :=
  Allowance.paid (xs:=terms30_60) (by decide +kernel)
end Wide
end ChenLoghat
end
end

/- WideTrivial -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Wide
open Real MeasureTheory SmoothingLimit
theorem trivial {u A B v : ℝ} (hu : 11 ≤ u) (huA : u < A) (hAB : A ≤ B)
    (hBv : B < v) (hv : v/u ≤ 2) (τ : ℝ) {z : ℂ} {j : ℕ} (hz : z.re ≤ -(2*(j:ℝ))) :
    ‖smoothlimit_laplace (smoothlimit_window u A B v τ) z‖ ≤ (1/240:ℝ)*(1/2:ℝ)^j := by
  have hu0 : 0 < u := by linarith
  have huv : u < v := by linarith
  let c := (1/240:ℝ)*(1/2:ℝ)^j / u
  let g := (Set.Icc u v).indicator fun _ => c
  have hi : Integrable g := (integrableOn_const (s := Set.Icc u v)
    (by simp : volume (Set.Icc u v) ≠ ⊤)).integrable_indicator measurableSet_Icc
  have h (x : ℝ) :
      ‖smoothlimit_window u A B v τ x * Complex.exp (z*x)‖ ≤ g x := by
    by_cases hx : x ∈ Set.Icc u v
    · rw [show g x = c from Set.indicator_of_mem hx _, smoothlimit_window,
        norm_mul,norm_mul,Complex.norm_exp,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs]
      have hub : 0 ≤ smoothlimit_ramp u A B v x ∧ smoothlimit_ramp u A B v x ≤ 1/u := by
        unfold smoothlimit_ramp
        rw [max_eq_right hx.1]
        have hx0 := hu0.trans_le hx.1
        refine ⟨div_nonneg (mul_nonneg (le_max_left _ _) (le_max_left _ _)) hx0.le,
          div_le_div₀ (by norm_num) ?_ hu0 hx.1⟩
        exact (mul_le_of_le_one_left (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))).trans
          (max_le zero_le_one (min_le_left _ _))
      rw [abs_of_nonneg hub.1]
      have he : exp ((-((1/2:ℂ)+(τ:ℂ)*Complex.I) * (x:ℂ)).re) ≤ 1/240 := by
        refine (exp_le_exp.mpr (show _ ≤ -(5.5:ℝ) by norm_num; linarith [hx.1])).trans ?_
        rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
        have h₁ : (240:ℝ) ≤ exp 5.5 := by
          apply (log_le_iff_le_exp (by norm_num)).mp
          have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<240/2^8)
          rw [log_div (by norm_num) (by norm_num),log_pow] at hl
          push_cast at hl
          linarith only [log_two_lt_d9,hl]
        linarith
      have he' : exp ((z * (x:ℂ)).re) ≤ (1/2:ℝ)^j := by
        rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
        have hj : z.re*x ≤ (j:ℝ)*(-1) :=
          (mul_le_mul_of_nonneg_right hz (hu0.trans_le hx.1).le).trans
            (by nlinarith [hx.1,show 0 ≤ (j:ℝ) by positivity])
        refine (exp_le_exp.mpr hj).trans ?_
        rw [exp_nat_mul,exp_neg]
        exact pow_le_pow_left₀ (by positivity)
          (by rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith [exp_one_gt_d9]) _
      exact (mul_le_mul (mul_le_mul hub.2 he (exp_pos _).le (by positivity)) he'
        (exp_pos _).le (by positivity)).trans_eq (by unfold c; ring)
    have he : smoothlimit_window u A B v τ x = 0 := by
      by_contra hn
      exact hx (smoothlimit_window_support huA hBv (subset_closure hn))
    simp [g,hx,he]
  refine (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall h)).trans ?_
  unfold g
  rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc_of_le huv.le,
    smul_eq_mul]
  unfold c
  rw [← mul_div_assoc,div_le_iff₀ hu0,mul_comm _ u]
  exact mul_le_mul_of_nonneg_right (by linarith [(div_le_iff₀ hu0).mp hv]) (by positivity)
theorem trivial_bound {u A B v : ℝ} (hu : 11 ≤ u) (huA : u < A) (hAB : A ≤ B)
    (hBv : B < v) (hv : v ≤ 2*u) (τ : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖∑' j, smoothlimit_laplace (smoothlimit_window u A B v τ)
      (GoldbachR581.dirichletTrivialZero χ j)‖ ≤ 1/120 := by
  have hv' : v/u ≤ 2 := (div_le_iff₀ (by linarith : 0 < u)).mpr (by linarith)
  have hm (j : ℕ) := trivial hu huA hAB hBv hv' τ
    (show (GoldbachR581.dirichletTrivialZero χ j).re ≤ -(2*(j:ℝ)) by
      unfold GoldbachR581.dirichletTrivialZero
      split_ifs <;> simp [Complex.mul_re])
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (1/240)
  have hs := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hm hg.summable
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hm hg.summable).trans_eq
    (hg.tsum_eq.trans (by norm_num)))
end SpectralChen.Intervals.Rows.Ordered.Wide
end
end

/- WidePrice -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Wide
open Real SmoothingLimit
open Shift (K density density_sum mass_one_wide)
lemma one_price {a b D C : ℝ} (ha : a ≤ C) (hb : b ≤ C) (hc : 0 < C)
    (hprod : a*b ≤ D^2) : a+b ≤ C + D^2/C := by
  rw [add_comm C,← sub_le_iff_le_add,le_div_iff₀ hc]
  nlinarith only [hprod,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
lemma one_kernel {x r M R D J : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r)
    (h₀ : x ≤ M) (h₁ : r*x ≤ D) (h₂ : r^2*x ≤ R)
    (hm0 : 0 < M) (hr0 : 0 < R)
    (hmj : M+D^2/M ≤ 2*J) (hrj : R+D^2/R ≤ 2*J) :
    x ≤ 2*J*(1/(1+r^2)) := by
  have hprod : x*(r^2*x) ≤ D^2 := by
    rw [show x*(r^2*x) = (r*x)^2 by ring]
    exact pow_le_pow_left₀ (mul_nonneg hr hx) h₁ 2
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),
    show x*(1+r^2) = x+r^2*x by ring]
  rcases le_total (r^2*x) x with h|h
  · exact (one_price h₀ (h.trans h₀) hm0 hprod).trans hmj
  · exact (one_price (h.trans h₂) h₂ hr0 hprod).trans hrj
structure Price (c : Cell) (M R J : ℝ) : Prop where
  lo : 11 ≤ c.lo
  order : c.Y ≤ c.U
  hi : c.hi ≤ 2*c.lo
  cap : log (c.hi/c.lo) - c.h/(2*c.Y) - c.h/(2*c.hi) ≤ M
  pm : 0 < M
  decay : 4/c.h/c.lo + 5/c.lo^2 ≤ R
  pr : 0 < R
  m : M+(2/c.lo)^2/M ≤ 2*J
  r : R+(2/c.lo)^2/R ≤ 2*J
variable {c : Cell} {M R J : ℝ}
lemma Price.domination (h : Price c M R J) (τ : ℝ) {ρ : ℂ} (hρ : ρ.re = 1/2) :
    ‖smoothlimit_laplace (smoothlimit_window c.lo c.Y c.U c.hi τ) ρ‖ ≤
      2*J*K 1 τ ρ := by
  have hu : 0 < c.lo := by linarith only [h.lo]
  have ha : c.lo < c.Y := by unfold Cell.lo; linarith only [c.hpos]
  have hb : c.U < c.hi := by unfold Cell.hi; linarith only [c.hpos]
  have ha' : c.Y-c.lo = c.h := by unfold Cell.lo; ring
  have hb' : c.hi-c.U = c.h := by unfold Cell.hi; ring
  have hm := ramp_laplace hu ha h.order hb τ hρ
  obtain ⟨_,h₁,h₂⟩ := smoothlimit_window_envelopes (τ:=τ) hu ha h.order hb hρ
  rw [ha',hb'] at hm h₂
  rw [show (2:ℝ)/c.h+2/c.h = 4/c.h by ring] at h₂
  simpa only [K,one_pow,sq_abs] using one_kernel (norm_nonneg _) (abs_nonneg _)
    (hm.trans h.cap) h₁ (h₂.trans h.decay) h.pm h.pr h.m h.r
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
theorem Price.critical (h : Price c M R J) (τ : ℝ) (hq : q ≠ 1)
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖∑' ρ, GoldbachR581.dirichletCriticalZeroTerm χ
      (smoothlimit_laplace (smoothlimit_window c.lo c.Y c.U c.hi τ)) ρ‖ ≤
      J*log ((q:ℝ)*(4+|τ|)) + 1.4*J := by
  classical
  let W := smoothlimit_laplace (smoothlimit_window c.lo c.Y c.U c.hi τ)
  have hd := (density_sum hp (by norm_num : (0:ℝ)<1) τ).mul_left (2*J)
  have hm (z : ℂ) : ‖GoldbachR581.dirichletCriticalZeroTerm χ W z‖ ≤
      2*J*density χ 1 τ z := by
    rw [← smoothlimit_gm_term_eq,norm_mul,density,mul_left_comm (2*J)]
    by_cases hz : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
    · exact mul_le_mul_of_nonneg_left (h.domination τ (smoothlimit_gm_line grh hp hz))
        (norm_nonneg _)
    simp [smoothlimit_gm_multiplicity,hz]
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm hd
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hm hd).trans ?_)
  rw [tsum_mul_left]
  have hpj : 0 ≤ 2*J := le_trans (add_nonneg h.pm.le (div_nonneg (sq_nonneg _) h.pm.le)) h.m
  exact (mul_le_mul_of_nonneg_left (mass_one_wide hq hp grh τ) hpj).trans_eq (by ring)
theorem Price.window (h : Price c M R J) (τ : ℝ) (hq : q ≠ 1)
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ)
      (smoothlimit_window c.lo c.Y c.U c.hi τ)‖ ≤
      J*log ((q:ℝ)*(4+|τ|)) + 1.4*J + 1/120 := by
  have hu : 0 < c.lo := by linarith only [h.lo]
  have ha : c.lo < c.Y := by unfold Cell.lo; linarith only [c.hpos]
  have hb : c.U < c.hi := by unfold Cell.hi; linarith only [c.hpos]
  rw [smoothlimit_gm_window_formula grh hp hu ha h.order hb τ,ite_eq_right hq,zero_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  exact (add_le_add (trivial_bound h.lo ha h.order hb h.hi τ χ)
    (h.critical τ hq grh hp)).trans_eq (by ring)
end SpectralChen.Intervals.Rows.Ordered.Wide
end
end

/- WideT5 -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real SmoothingLimit SignedReflection.Targets SpectralChen.Intervals.Fourier
theorem wide_power (c : Cell) {q i j : ℕ} (g : GRH) (hu : 11 ≤ c.lo) (h : c.Y ≤ c.U) (hi : 80 ≤ i) (hj : i ≤ j)
    (hi' : (i:ℝ)/16 ≤ c.lo) (hj' : c.hi ≤ (j:ℝ)/16)
    (χ : DirichletCharacter ℂ q) (τ : ℝ) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ)
      (smoothlimit_window c.lo c.Y c.U c.hi τ) -
      twist c.long (c.smooth τ) χ‖ ≤ (Shell.M i j:ℝ)/10^9/2 + 0.182 := by
  have hl : 0 < c.lo := by linarith
  have hh : c.lo ≤ c.hi := by unfold lo Cell.hi; linarith [c.hpos]
  rw [c.weighted_finite h,twist,long,sum_filter,Cell.hi,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun n _ =>
    c.weighted_supported_fine hl h χ τ n)).trans ?_)
  exact Micro.power_cost_fine g (by linarith) hi hj hi' hj'
theorem wide_T5 (c : Cell) (g : SignedReflection.Targets.GRH) {i j : ℕ} {M R J B : ℝ}
    (hu : 11 ≤ c.lo) (h : c.Y ≤ c.U) (hv : c.hi ≤ 2*c.lo)
    (hi : 80 ≤ i) (hj : i ≤ j)
    (hi' : (i:ℝ)/16 ≤ c.lo) (hj' : c.hi ≤ (j:ℝ)/16)
    (hm : log (c.hi/c.lo) - c.h/(2*c.Y) - c.h/(2*c.hi) ≤ M)
    (hm0 : 0<M) (hr : 4/c.h/c.lo + 5/c.lo^2 ≤ R) (hr0 : 0<R)
    (hmj : M+(2/c.lo)^2/M ≤ 2*J) (hrj : R+(2/c.lo)^2/R ≤ 2*J)
    (hb : 1.4*J + 0.182 + 1/120 + (Shell.M i j:ℝ)/10^9/2 ≤ B)
    (d : ℕ) : c.T5 d J B := by
  classical
  have hp : SpectralChen.Intervals.Rows.Ordered.Wide.Price c M R J :=
    ⟨hu,h,hv,hm,hm0,hr,hr0,hmj,hrj⟩
  intro τ f hf χ hχ
  obtain ⟨hf',hf⟩ := mem_erase.mp hf
  have : NeZero f := ⟨(Nat.pos_of_mem_divisors hf).ne'⟩
  have hw := hp.window τ hf' (χ:=χ) g.complete (mem_filter.mp hχ).2
  have he := c.wide_power g hu h hi hj hi' hj' χ τ
  rw [norm_sub_rev] at he
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he hw).trans (by linarith only [hb]))
end SpectralChen.Intervals.Rows.Ordered.Cell
end
end

/- WideRows -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Real Finset SignedReflection.Targets
lemma wide_grid (c : Cell) (g : GRH) {A H V L M R J B : ℝ} {i j m : ℕ}
    (hy : c.Y=A) (hh : c.h=H) (hv : c.hi≤V) (h : c.Y≤c.U)
    (hu : 11 ≤ A-H) (huv : V ≤ 2*(A-H))
    (hi : 80 ≤ i) (hj : i ≤ j) (hi' : (i:ℝ)/16 ≤ A-H) (hj' : V ≤ (j:ℝ)/16)
    (hl : 0 ≤ L) (hl' : V/(A-H) ≤ ∑ i ∈ range 10, L^i / (Nat.factorial i:ℝ))
    (hm : L - H/(2*A) - H/(2*V) ≤ M)
    (hm0 : 0<M) (hr : 4/H/(A-H) + 5/(A-H)^2 ≤ R) (hr0 : 0<R)
    (hmj : M+(2/(A-H))^2/M ≤ 2*J) (hrj : R+(2/(A-H))^2/R ≤ 2*J)
    (hij : Shell.M i j ≤ m)
    (hb : 1.4*J + 0.182 + 1/120 + (m:ℝ)/10^9/2 ≤ B)
    (d : ℕ) : c.T5 d J B := by
  have hx : c.lo = A-H := by rw [lo,hy,hh]
  have h₀ : 0 < A-H := by linarith
  have hh₀ := c.hpos
  have h₁ : 0 < c.hi := by unfold Cell.hi; linarith only [h,hy,hh,hh₀,h₀]
  have h₃ : log (c.hi/c.lo) ≤ L := by
    rw [hx,log_le_iff_le_exp (by positivity)]
    exact (div_le_div_of_nonneg_right hv h₀.le).trans
      (hl'.trans (sum_le_exp_of_nonneg hl 10))
  have h₄ : c.h/(2*V) ≤ c.h/(2*c.hi) := div_le_div_of_nonneg_left hh₀.le
    (by positivity) (by linarith)
  have h₅ : (Shell.M i j:ℝ) ≤ m := by exact_mod_cast hij
  refine c.wide_T5 g (hx.symm ▸ hu) h (hv.trans (by rw [hx];exact huv))
    hi hj (by rw [hx];exact hi') (hv.trans hj') ?_ hm0 ?_ hr0
    (by rw [hx];exact hmj) (by rw [hx];exact hrj) ?_ d
  · rw [hy,hh]
    rw [hh] at h₄
    linarith only [h₃,h₄,hm]
  · rwa [hh,hx]
  · linarith only [h₅,hb]
set_option maxHeartbeats 800000 in
theorem wide_T5_35 (c : Cell) (g : GRH) (hy : c.Y=778/64) (hh : c.h=44/64)
    (hv : c.hi≤20.61925) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.3006 0.9024 := by
  have hs : Shell.M 183 330 ≤ 582400013 := by decide +kernel
  refine c.wide_grid g (L:=0.586600) (M:=0.541652) (R:=0.545321) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxHeartbeats 800000 in
theorem wide_T5_44 (c : Cell) (g : GRH) (hy : c.Y=978/64) (hh : c.h=36/64)
    (hv : c.hi≤25.36925) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.2754 0.8479 := by
  have hs : Shell.M 235 406 ≤ 544011045 := by decide +kernel
  refine c.wide_grid g (L:=0.544416) (M:=0.514925) (R:=0.506213) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
set_option maxHeartbeats 800000 in
theorem wide_T5_53 (c : Cell) (g : GRH) (hy : c.Y=1194/64) (hh : c.h=36/64)
    (hv : c.hi≤30.36925) (h : c.Y≤c.U) (d : ℕ) : c.T5 d 0.2592 0.8141 := by
  have hs : Shell.M 289 486 ≤ 521575840 := by decide +kernel
  refine c.wide_grid g (L:=0.517865) (M:=0.493529) (R:=0.408288) hy hh hv h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ d
  all_goals norm_num [sum_range_succ,Nat.factorial]
end SpectralChen.Intervals.Rows.Ordered.Cell
end
end
