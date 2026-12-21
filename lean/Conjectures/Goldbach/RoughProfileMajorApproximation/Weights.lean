import Mathlib

/-! # Logarithmic weights, moving shape and prime measures -/

section RPShapePart

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical BigOperators
namespace RPM

def a₀ : ℝ := 1 / 1000000

def lift (k : ℕ) (y : Fin k → ℝ) (i : Fin (k+1)) : ℝ :=
  if h : i.val < k then y ⟨i.val,h⟩ else 1 - ∑ j, y j

def v {k : ℕ} (x : Fin (k+1) → ℝ) : ℝ :=
  ∑ J ∈ (Finset.univ : Finset (Fin (k+1))).powerset,
    (-1:ℝ)^J.card * (max (1-2*(∑ i ∈ J, x i)) 0)^2

def jfun (t : ℝ) : ℝ := (0.2 * min (t/0.249) 1 + 1.6*t)^2

def shape {k : ℕ} (i : ℕ) (x : Fin (k+1) → ℝ) : ℝ :=
  if ∀ j, a₀ ≤ x j then
    if i = 3 then jfun (Finset.univ.inf' Finset.univ_nonempty x)
    else if i = 0 ∨ (i = 1 ↔ ∃ j, 1 / 2 ≤ x j) then max (v x) 0 else 0
  else 0

def density (k i : ℕ) (y : Fin k → ℝ) : ℝ :=
  shape i (lift k y) / (((k+1).factorial : ℝ) * ∏ j, lift k y j)

def mass (k i : ℕ) : ℝ := ∫ y, density k i y

end RPM
end

end RPShapePart

section RPNatPart

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical BigOperators
namespace RPM


def rank (n : ℕ) := n.primeFactorsList.length
def W (n : ℕ) : ℝ := max (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d:ℝ) *
    (max (1-2*Real.log (d:ℝ)/Real.log (n:ℝ)) 0)^2) 0
def J (m : ℕ) : ℝ :=
  let x := Real.log (m.minFac:ℝ) / Real.log (m:ℝ)
  (0.2*min (x/0.249) 1 + 1.6*x)^2
def big (n : ℕ) := n ≤ (n.primeFactors.sup id)^2
def f (i n : ℕ) : ℝ :=
  if i = 3 then (if rank n = 2 then J n else 0)
  else if ((i = 0 ∧ rank n = 2) ∨
    (rank n = 3 ∧ ((i = 1 ∧ big n) ∨ (i = 2 ∧ ¬big n)))) then W n else 0
def atoms (X : ℕ) := (Finset.Icc 2 (2*X)).filter (fun n : ℕ =>
    Squarefree n ∧ (n:ℝ)^(0.000001:ℝ) ≤ (n.minFac:ℝ))
def rnk (i : ℕ) : ℕ := if i = 0 ∨ i = 3 then 1 else 2
def e (t : ℝ) := Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)
def F (i X : ℕ) (t : ℝ) := ∑ n ∈ atoms X, (f i n:ℂ) * e (n*t)
def D (X : ℕ) (β : ℝ) :=
  ∑ n ∈ Finset.Icc (2:ℕ) (2*X), e (n*β)/((Real.log (n:ℝ)):ℂ)

lemma rnk_le (i : ℕ) : rnk i ≤ 2 := by unfold rnk;split <;> decide

end RPM
end

end RPNatPart

section RPKernelPart

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical BigOperators
namespace RPM


def kernel {k : ℕ} (i : ℕ) (A B : ℝ) (u : Fin (k+1) → ℝ) : ℝ :=
  let s := ∑ j, u j
  if A < s ∧ s ≤ B then
    Real.exp s * shape i (fun j => u j / s) / (((k+1).factorial:ℝ) * ∏ j, u j)
  else 0

end RPM
end

end RPKernelPart

section RPDecayPart

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical BigOperators
namespace RPM

open Real

def bot (X : ℕ) := log (X:ℝ) / 3000000
def top (X : ℕ) := log (2*(X:ℝ))

lemma log_large (d : ℝ) : ∀ᶠ X : ℕ in atTop, d ≤ log (X:ℝ) :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop d)

lemma bot_large (d : ℝ) : ∀ᶠ X : ℕ in atTop, d ≤ bot X := by
  filter_upwards [log_large (3000000*d)] with X h
  unfold bot
  linarith

lemma top_le {X : ℕ} (hx : 2 ≤ X) : top X ≤ 2 * log (X:ℝ) := by
  have h : (2:ℝ) ≤ X := by exact_mod_cast hx
  rw [top, log_mul (by norm_num) (by linarith)]
  linarith [log_le_log (by norm_num : (0:ℝ) < 2) h]

lemma bot_le {X : ℕ} (hx : 2 ≤ X) : bot X ≤ top X := by
  have h : (2:ℝ) ≤ X := by exact_mod_cast hx
  rw [bot, top, log_mul (by norm_num) (by linarith)]
  linarith [log_natCast_nonneg X, log_pos one_lt_two]

lemma sq_major {X : ℕ} {t : ℝ} (h : 3000000 ≤ bot X) (ht : bot X ≤ t) :
    log (X:ℝ) ≤ t^2 := by
  have hy : 3000000 ≤ t := le_trans h ht
  unfold bot at ht
  nlinarith

lemma sqrt_decay (C c : ℝ) (hc : 0 < c) (n : ℕ) :
    ∀ᶠ t : ℝ in atTop, C * exp (-c * √t) * t^n ≤ 1 := by
  have hs := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2*n : ℕ) : ℝ) c hc
  have hu := (hs.comp tendsto_sqrt_atTop).const_mul C
  rw [mul_zero] at hu
  filter_upwards [hu.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop (0:ℝ)] with t h ht
  change C * ((√t)^((2*n : ℕ) : ℝ) * exp (-c * √t)) < 1 at h
  rw [rpow_natCast, pow_mul, sq_sqrt ht] at h
  linarith

lemma exp_saving (c : ℝ) (hc : 0 < c) (n : ℕ) :
    ∀ᶠ t : ℝ in atTop, t^n * exp (-c*t) ≤ 1 := by
  have hs := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) c hc
  filter_upwards [hs.eventually (gt_mem_nhds zero_lt_one)] with t h
  simpa only [rpow_natCast] using h.le

end RPM
end

end RPDecayPart

section RPDistrPart

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical BigOperators
namespace RPM

open Real Finset
open scoped ENNReal

def pts (X q a : ℕ) := (Ioc ⌊exp (bot X)⌋₊ ⌊exp (top X)⌋₊).filter
    fun p : ℕ => p.Prime ∧ p ≡ a [MOD q]

def pw (p : ℕ) := (p:ℝ)⁻¹ * log p

def disc (X q a : ℕ) : Measure ℝ :=
  ∑ p ∈ pts X q a, ENNReal.ofReal (pw p) • Measure.dirac (log p)

def cont (X q : ℕ) : Measure ℝ :=
  ENNReal.ofReal (q.totient : ℝ)⁻¹ • volume.restrict (Set.Ioc (bot X) (top X))

lemma mem_pts {X q a p : ℕ} : p ∈ pts X q a ↔
    (exp (bot X) < p ∧ (p:ℝ) ≤ exp (top X)) ∧ p.Prime ∧ p ≡ a [MOD q] := by
  simp only [pts, mem_filter, mem_Ioc, Nat.floor_lt (exp_pos _).le,
    Nat.le_floor_iff (exp_pos _).le]

lemma pw_nonneg (p : ℕ) : 0 ≤ pw p :=
  mul_nonneg (by positivity) (log_natCast_nonneg _)

instance disc_fin (X q a : ℕ) : IsFiniteMeasure (disc X q a) := by
  constructor
  rw [disc, sum_apply]
  exact ENNReal.sum_lt_top.mpr (fun i _ => by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))

instance cont_fin (X q : ℕ) : IsFiniteMeasure (cont X q) := by
  constructor
  rw [cont, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [volume_Ioc]; exact ENNReal.ofReal_lt_top)

lemma disc_real (X q a : ℕ) (s : Set ℝ) :
    (disc X q a).real s = ∑ p ∈ (pts X q a).filter (fun p : ℕ => log (p:ℝ) ∈ s), pw p := by
  rw [disc, measureReal_def, sum_apply, ENNReal.toReal_sum (by
    intro i _
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), sum_filter]
  apply sum_congr rfl
  intro p _
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pw_nonneg _), Set.indicator]
  split <;> simp

lemma disc_Iic (X q a : ℕ) (v : ℝ) :
    (disc X q a).real (Set.Iic v) =
      ∑ p ∈ Ioc ⌊exp (bot X)⌋₊ ⌊exp (min (top X) v)⌋₊, (p : ℝ)⁻¹ *
        (if p.Prime ∧ p ≡ a [MOD q] then log (p:ℝ) else 0) := by
  rw [disc_real]
  simp_rw [mul_ite, mul_zero]
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [mem_filter, mem_pts, Set.mem_Iic, mem_Ioc, Nat.floor_lt (exp_pos _).le,
    Nat.le_floor_iff (exp_pos _).le]
  by_cases hp : p.Prime
  · have h : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    rw [← log_le_iff_le_exp h, ← log_le_iff_le_exp h, le_min_iff]
    tauto
  · simp [hp]

lemma cont_real (X q : ℕ) (s : Set ℝ) (hs : MeasurableSet s) :
    (cont X q).real s = volume.real (Set.Ioc (bot X) (top X) ∩ s) * (q.totient : ℝ)⁻¹ := by
  rw [cont, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), Measure.restrict_apply hs, Set.inter_comm, mul_comm]
  rfl

lemma cont_Iic (X q : ℕ) (v : ℝ) :
    (cont X q).real (Set.Iic v) = max (min (top X) v - bot X) 0 * (q.totient : ℝ)⁻¹ := by
  rw [cont_real _ _ _ measurableSet_Iic, Set.Ioc_inter_Iic, volume_real_Ioc]

lemma point_mem {X q a p : ℕ} (h : p ∈ pts X q a) :
    log p ∈ Set.Ioc (bot X) (top X) := by
  have g := (mem_pts.mp h).1
  have hp := (exp_pos (bot X)).trans g.1
  exact ⟨(lt_log_iff_exp_lt hp).mpr g.1, (log_le_iff_le_exp hp).mpr g.2⟩

end RPM
end

end RPDistrPart
