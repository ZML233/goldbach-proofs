import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part04Plan
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part11Ball
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part01Matrix
-- SPDX-License-Identifier: Apache-2.0

-- Gains
namespace ShiftFactor.Plan
open Real
noncomputable section

variable (p : Plan) {m k n : ℕ}

lemma gain_nonneg : 0 ≤ p.gain :=
  mul_nonneg (sub_nonneg.mpr p.hle) (log_nonneg (by exact_mod_cast p.cpos))

lemma gain_at_point :
    (4-p.ε)*log p.base + log 2 ≤ (4-p.η)*(1-4*p.η)*p.gain := by
  have hc : 1 ≤ (p.C:ℝ) := by exact_mod_cast p.cpos
  have hl := log_nonneg hc
  have hx : 4-p.ε/2 ≤ (4-p.η)*(1-4*p.η)*(1-p.η) := by
    linarith only [mul_nonneg (sq_nonneg p.η) (by linarith [p.hle] : 0 ≤ 21-4*p.η),
      p.hsmall,p.hpos]
  unfold gain base
  rw [Nat.cast_mul,log_mul (by norm_num) (by linarith)]
  norm_num
  have hb : log 8 ≤ 8 := log_le_self (by norm_num)
  have h2 : log 2 ≤ 2 := log_le_self (by norm_num)
  linarith only [p.loglarge,hb,h2,mul_nonneg p.epos.le (log_nonneg (by norm_num : (1:ℝ) ≤ 8)),
    mul_le_mul_of_nonneg_right hx hl]

lemma gain_many (hk : (k:ℝ) ≤ p.η*m) :
    (4-p.ε)*log p.base * m + (m:ℝ)*log 2 ≤ (4-p.η)*((m:ℝ)-4*k)*p.gain := by
  have h1 : (1-4*p.η)*m ≤ (m:ℝ)-4*k := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith [p.hle] : 0 ≤ 4-p.η)
  linarith only [mul_le_mul_of_nonneg_right p.gain_at_point (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_right h2 p.gain_nonneg]

lemma unit_cost :
    log p.unit * (2-p.ε) ≤ (4-p.ε)*log p.base * p.t := by
  unfold unit
  rw [Nat.cast_pow,log_pow]
  unfold sizePow
  push_cast
  have h : 0 ≤ log p.base := log_nonneg (by exact_mod_cast p.base_large.le)
  have ht : 2*((p.t:ℝ)+2)*(2-p.ε) ≤ (4-p.ε)*p.t := by linarith [p.room,p.epos]
  linarith only [mul_le_mul_of_nonneg_right ht h]

lemma log_decay (hn : 0 < n) :
    log n * (2-p.ε) ≤ log p.unit * 2 + (4-p.ε)*log p.base * p.count (p.level n) := by
  have h := Real.log_le_log (by positivity) (p.block_le n)
  rw [log_pow,Nat.cast_add_one] at h
  have h1 := mul_le_mul_of_nonneg_right h (by linarith [p.esmall] : 0 ≤ 2-p.ε)
  have h2 := mul_le_mul_of_nonneg_right p.unit_cost (Nat.cast_nonneg (α:=ℝ) (p.level n))
  have hu : 0 ≤ log p.unit := log_nonneg (by exact_mod_cast p.unit_large.le)
  unfold count
  rw [Nat.cast_mul]
  linarith only [h1,h2,mul_nonneg p.epos.le hu]

theorem decay (hn : 0 < n) (hm : m = p.count (p.level n)) (hk : (k:ℝ) ≤ p.η*m) :
    (2:ℝ)^m * exp (-(4-p.η)*((m:ℝ)-4*k)*p.gain) ≤
      (p.unit:ℝ)^2 * (n:ℝ)^((-2:ℝ)+p.ε) := by
  have hu : 0 < p.unit := lt_trans Nat.zero_lt_one p.unit_large
  rw [Real.rpow_def_of_pos (by positivity),←log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_exp,log_exp]
  have h := p.log_decay hn
  rw [←hm] at h
  norm_num
  linarith only [h,p.gain_many hk]

end
end ShiftFactor.Plan

-- Unhit
namespace ShiftFactor.Plan
open Finset Polynomial Filter
open scoped Classical
noncomputable section

variable (p : Plan) {K : Type} [Field K] [Fintype K] [DecidableEq K]

def inventory (H : K[X]) (n : ℕ) :=
  packets H (p.width (p.level n)) p.C (p.count (p.level n))

def Sparse (n k : ℕ) (H A B : K[X]) := few (p.inventory H n) k H A B

def unhit (H : K[X]) (n k : ℕ) (M : K[X] → K[X] → ℝ) :=
  mask (p.Sparse n k H) M

def cost := 2*(p.unit:ℝ)^2

lemma cost_pos : 0 < p.cost := by
  have hh : 0 < p.unit := lt_trans Nat.zero_lt_one p.unit_large
  unfold cost
  positivity

theorem supplies (K : Type) [Field K] [Fintype K] [DecidableEq K] {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H ≠ 0 → H.natDegree ≤ n →
    ∀ a b : ℕ, a+b=n → c*n ≤ a → c*n ≤ b →
    Coverage H (p.inventory H n) a b p.η p.gain := by
  have hq : 1 < (Fintype.card K:ℝ) := by exact_mod_cast Fintype.one_lt_card (α:=K)
  filter_upwards [p.eventual_fits hc,p.eventual_ample hq,p.eventual_exp hq]
    with n hf hs he H hH hd a b hab ha hb
  let j := p.level n
  have hu : (2*(16*p.count j*p.C)+1)*p.degree j ≤ min a b := by
    apply le_min
    · exact_mod_cast hf.trans ha
    · exact_mod_cast hf.trans hb
  have hd' : p.degree j ≤ n := by
    refine le_trans (Nat.le_mul_of_pos_left _
      (Nat.succ_pos (2*(16*p.count j*p.C)))) (hu.trans ?_)
    omega
  exact accumulates (d:=p.degree j) (m:=p.count j)
    ⟨hH,hd,p.width_pos j,p.hpos,p.hle,hs⟩ p.cpos le_rfl hd' he hu

theorem unhit_bound {H : K[X]} {n a b k : ℕ}
    (cov : Coverage H (p.inventory H n) a b p.η p.gain)
    (hn : 0 < n) (hab : a+b=n) (hk : (k:ℝ) ≤ p.η*p.count (p.level n))
    {M : K[X] → K[X] → ℝ} (hM : ∀ A B, |M A B| ≤ 1) :
    rect (monics K a) (monics K b) (p.unhit H n k M) ≤
      p.cost * rectScale (Fintype.card K) n p.ε := by
  refine (rect_few hM).trans ((cov.total k).trans ?_)
  rw [hab]
  have hl := p.decay hn rfl hk
  have hr := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ 2*(Fintype.card K:ℝ)^(2*n) by positivity)
  unfold cost rectScale
  linarith only [hr]

theorem unhit_eventually (K : Type) [Field K] [Fintype K] [DecidableEq K] {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H ≠ 0 → H.natDegree ≤ n →
    ∀ a b k : ℕ, a+b=n → c*n ≤ a → c*n ≤ b → (k:ℝ) ≤ p.η*p.count (p.level n) →
    ∀ M : K[X] → K[X] → ℝ, (∀ A B, |M A B| ≤ 1) →
      rect (monics K a) (monics K b) (p.unhit H n k M) ≤
        p.cost * rectScale (Fintype.card K) n p.ε := by
  filter_upwards [p.supplies K hc,eventually_ge_atTop 1] with n hn h1 H hH hd a b k hab ha hb hk M hm
  exact p.unhit_bound (hn H hH hd a b hab ha hb) h1 hab hk hm

end
end ShiftFactor.Plan

-- Tangent
/-! A first variation of the fourth moment leaves three unmasked entries.
This avoids testing the large-factor term against arbitrary complex vectors. -/
namespace ShiftFactor
open Finset
open scoped Classical
noncomputable section

variable {ι κ : Type*}

def mixed (J : Finset κ) (M L : ι → κ → ℝ) (i a : ι) := ∑ j ∈ J, L i j * M a j
def linear (I : Finset ι) (J : Finset κ) (M L : ι → κ → ℝ) :=
  ∑ i ∈ I, ∑ a ∈ I, row J M i a * mixed J M L i a

lemma swap_pairs (I : Finset ι) (J : Finset κ) (f : ι → ι → κ → κ → ℝ) :
    ∑ i ∈ I, ∑ a ∈ I, ∑ j ∈ J, ∑ b ∈ J, f i a j b =
    ∑ j ∈ J, ∑ b ∈ J, ∑ i ∈ I, ∑ a ∈ I, f i a j b := by
  have he : (∑ u ∈ I ×ˢ I, ∑ v ∈ J ×ˢ J, f u.1 u.2 v.1 v.2) =
      ∑ v ∈ J ×ˢ J, ∑ u ∈ I ×ˢ I, f u.1 u.2 v.1 v.2 := sum_comm
  simpa only [sum_product] using he

lemma mixed_sum (I : Finset ι) (J : Finset κ) (M L : ι → κ → ℝ) :
    ∑ i ∈ I, ∑ a ∈ I, (mixed J M L i a)^2 =
    ∑ j ∈ J, ∑ b ∈ J, row I (flip M) j b * row I (flip L) j b := by
  simp only [mixed,sq,sum_mul_sum,row,flip]
  rw [sum_comm]
  simp_rw [show ∀ a : ι, ∀ j : κ, ∀ b : κ, ∀ i : ι,
    L i j * M a j * (L i b * M a b) = M a j * M a b * (L i j * L i b)
      from fun _ _ _ _ => by ring]
  exact swap_pairs I J (fun a i j b => M a j*M a b*(L i j*L i b))

lemma rect_flip (I : Finset ι) (J : Finset κ) (M : ι → κ → ℝ) :
    rect I J M = rect J I (flip M) := by
  simpa only [rect,mixed,row,sq] using mixed_sum I J M M

lemma mixed_le (I : Finset ι) (J : Finset κ) (M L : ι → κ → ℝ) :
    2 * ∑ i ∈ I, ∑ a ∈ I, (mixed J M L i a)^2 ≤ rect I J M + rect I J L := by
  rw [mixed_sum,rect_flip I J M,rect_flip I J L]
  simp only [rect,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun a _ => ?_
  nlinarith only [sq_nonneg (row I (flip M) i a - row I (flip L) i a)]

theorem linear_le (I : Finset ι) (J : Finset κ) (M L : ι → κ → ℝ) :
    4*linear I J M L ≤ 3*rect I J M + rect I J L := by
  have h : 2*linear I J M L ≤ rect I J M + ∑ i ∈ I, ∑ a ∈ I, (mixed J M L i a)^2 := by
    simp only [rect,linear,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun a _ => ?_
    nlinarith only [sq_nonneg (row J M i a - mixed J M L i a)]
  linarith only [h,mixed_le I J M L]

lemma linear_decomp (I : Finset ι) (J : Finset κ) (M L H : ι → κ → ℝ)
    (hh : ∀ i j, M i j = L i j + H i j) :
    rect I J M = linear I J M L + linear I J M H := by
  simp only [linear,rect,←sum_add_distrib,←mul_add]
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
  rw [sq]
  congr 1
  unfold mixed row
  rw [←sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [←add_mul,←hh]

theorem tangent (I : Finset ι) (J : Finset κ) (M L H : ι → κ → ℝ)
    (hh : ∀ i j, M i j = L i j + H i j) :
    rect I J M ≤ rect I J L + 4*linear I J M H := by
  linarith only [linear_decomp I J M L H hh,linear_le I J M L]

end
end ShiftFactor

-- Coupling
namespace ShiftFactor
open Finset
open scoped Classical
noncomputable section
variable {ι κ : Type*}

def cross (I : Finset ι) (J : Finset κ) (M H : ι → κ → ℝ) (a : ι) (b : κ) :=
  ∑ i ∈ I, ∑ j ∈ J, M i b * M a j * H i j

lemma linear_cross (I : Finset ι) (J : Finset κ) (M H : ι → κ → ℝ) :
    linear I J M H = ∑ a ∈ I, ∑ b ∈ J, M a b * cross I J M H a b := by
  unfold linear cross row mixed
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem rectangle_mask {I : Finset ι} {J : Finset κ} {M : ι → κ → ℝ}
    {P : ι → κ → Prop} {U : ℝ} (hm : ∀ a b, |M a b| ≤ 1)
    (hs : ∀ a ∈ I, ∀ b ∈ J, |cross I J M (mask (fun i j => ¬ P i j) M) a b| ≤ U) :
    rect I J M ≤ rect I J (mask P M) + 4*(I.card*J.card*U) := by
  let H := mask (fun i j => ¬ P i j) M
  have he : ∀ i j, M i j = mask P M i j + H i j := by
    intro i j
    by_cases h : P i j <;> simp [mask,H,h]
  refine (tangent I J M (mask P M) H he).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  rw [linear_cross]
  calc
    _ ≤ ∑ _a ∈ I, ∑ _b ∈ J, U := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hm a b) (abs_nonneg _)).trans
        (by rw [one_mul];exact hs a ha b hb)
    _ = _ := by simp [mul_assoc]

end
end ShiftFactor

-- Scale
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section

lemma scale_pow (q n : ℕ) (ε : ℝ) :
    (goodScale q n ε)^4 = rectScale q n (4*ε) := by
  unfold goodScale rectScale
  rw [mul_pow,←Real.rpow_mul_natCast (by positivity),←Real.rpow_mul_natCast (by positivity),
    show (n:ℝ)/2 * (↑(4:ℕ):ℝ) = ↑(2*n : ℕ) by push_cast; ring,
    Real.rpow_natCast,show -(1:ℝ)/2+ε = ε-(1:ℝ)/2 by ring,
    show (ε-1/2)*(↑(4:ℕ) : ℝ) = -2+4*ε by push_cast;ring]

lemma scale_mono {q n : ℕ} {ε δ : ℝ} (hn : 1 ≤ n) (hed : ε ≤ δ) :
    rectScale q n ε ≤ rectScale q n δ := by
  unfold rectScale
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)) (by positivity)

lemma scale_le {q n : ℕ} {D ε : ℝ} (hD : 0 < D) (hn : 1 ≤ n) (he : 0 < ε) :
    D * rectScale q n ε ≤ ((D+1)*goodScale q n ε)^4 := by
  rw [mul_pow,scale_pow]
  apply mul_le_mul _ (scale_mono hn (by linarith)) (by unfold rectScale; positivity) (by positivity)
  exact (le_add_of_nonneg_right zero_le_one).trans
    (le_self_pow₀ (by linarith) (by decide : 4 ≠ 0))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem full_consequences {n a : ℕ} {s : K} {h : K[X]} {D ε : ℝ} {lam : Bool}
    (hD : 0 < D) (hn : 1 ≤ n) (he : 0 < ε)
    (hw : full lam n a s h ≤ D * rectScale (Fintype.card K) n ε) :
    normBound (monics K a) (monics K (n-a)) (kernel lam s h)
      ((D+1) * (Fintype.card K : ℝ)^((n:ℝ)/2) * (n:ℝ)^(-(1:ℝ)/2+ε)) ∧
    full lam n a s h ≤ (D+1) * (Fintype.card K : ℝ)^(2*n) * (n:ℝ)^((-2:ℝ)+ε) := by
  constructor
  · rw [mul_assoc]
    exact normBound_of_rect (by positivity) (hw.trans (scale_le hD hn he))
  · rw [mul_assoc]
    exact hw.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by unfold rectScale; positivity))

end
end ShiftFactor

-- Diagonals
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section

lemma small_pow {q : ℕ} (hq : 2 ≤ q) (a : ℕ) :
    (a:ℝ)^2 ≤ 4*(q:ℝ)^a := by
  have hq' : 2 ≤ (q:ℝ) := by exact_mod_cast hq
  have hw : (a:ℝ)^2 ≤ 4*(2:ℝ)^a ∧ (a:ℝ)+1 ≤ (2:ℝ)^a := by
    induction a with
    | zero => norm_num
    | succ a ih =>
      rw [Nat.cast_succ,pow_succ (2:ℝ) a]
      constructor <;> linarith [ih.1,ih.2, (Nat.cast_nonneg (α := ℝ) a)]
  exact hw.1.trans (by gcongr)

lemma small_monom {q a n : ℕ} {c : ℝ} (hq : 2 ≤ q) (hc : 0 < c) (ha : c*n ≤ a)
    (han : a ≤ n) (hn : 1 ≤ n) :
    (q:ℝ)^a*((q:ℝ)^(n-a))^2 ≤ 4/c^2 * rectScale q n 0 := by
  have hq' : 0 < q := by omega
  have he : (c*n)^2 ≤ 4*(q:ℝ)^a :=
    (pow_le_pow_left₀ (by positivity) ha 2).trans (small_pow hq a)
  have hne : (n:ℝ) ≠ 0 := by positivity
  unfold rectScale
  rw [add_zero,Real.rpow_neg (by positivity),Real.rpow_two,
    show (q:ℝ)^(2*n) = ((q:ℝ)^a * (q:ℝ)^(n-a))^2 by rw [←pow_add,Nat.add_sub_of_le han,
      mul_comm 2 n,pow_mul]]
  field_simp
  nlinarith only [he]

variable {K : Type} [Field K]

lemma shape.le {n a : ℕ} {c : ℝ} {s : K} {h : K[X]}
    (h0 : shape c n a s h) (hc : 0 < c) : a ≤ n := by
  have h1 := h0.2.1
  have h2 : (a:ℝ) ≤ n := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact_mod_cast h2

variable [Fintype K] [DecidableEq K]

theorem full_of_partial {n a : ℕ} {s : K} {h : K[X]} {D ε c : ℝ} {lam : Bool}
    (hc : 0 < c) (hn : 1 ≤ n) (he : 0 < ε) (h0 : shape c n a s h)
    (hw : partialSum lam n a s h ≤ D * rectScale (Fintype.card K) n ε) :
    full lam n a s h ≤ (D+4/c^2) * rectScale (Fintype.card K) n ε := by
  rw [add_mul]
  refine (rect_le _ _ _ (fun i _ j _ => kernel_small lam s h i j)).trans (add_le_add hw ?_)
  rw [monics_card,monics_card,Nat.cast_pow,Nat.cast_pow]
  exact (small_monom Fintype.one_lt_card hc h0.1 (h0.le hc) hn).trans
    (mul_le_mul_of_nonneg_left (scale_mono hn he.le) (by positivity))

end
end ShiftFactor
