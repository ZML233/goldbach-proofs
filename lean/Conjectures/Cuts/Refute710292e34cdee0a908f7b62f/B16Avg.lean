import Mathlib
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.A17Base

noncomputable section
open MeasureTheory Filter Finset V17
open scoped Classical ComplexConjugate
namespace A16

def angle (K : ℕ) (x : X K) (n : ℕ) : ℝ :=
  let P := (range (K+1)).filter Nat.Prime
  let r := n / (∏ p ∈ P, p ^ n.factorization p)
  let b := fun j : ℕ => x (Fin.ofNat (K+1) j)
  2 * Real.pi * ((∑ p ∈ P, (n.factorization p : ℝ) * b p) +
    if r = 1 then 0 else b r)

lemma angle_eq {K n : ℕ} (x : X K) (hn : n ∈ Icc 1 K) :
    angle K x n = 2 * Real.pi * arg K x n := by
  obtain ⟨hn, hnK⟩ := mem_Icc.mp hn
  have hprod : (∏ p ∈ range (K+1) with Nat.Prime p, p ^ n.factorization p) = n := by
    refine Eq.trans ?_ (Nat.prod_pow_prime_multiplicity n (by omega) (K+1) (by omega))
    exact prod_congr rfl fun p hp => by rw [Nat.factorization_def n (mem_filter.mp hp).2]
  unfold angle arg
  dsimp only
  rw [hprod,Nat.div_self hn,ite_eq_left rfl,add_zero]
  congr 1
  rw [sum_filter]
  let f := fun p : ℕ => (n.factorization p : ℝ) * x (Fin.ofNat (K+1) p)
  have he : (∑ p ∈ range (K+1), if p.Prime then f p else 0) = ∑ p ∈ range (K+1), f p := by
    refine sum_congr rfl fun p _ => ?_
    split
    · rfl
    · rename_i hp
      simp [f, Nat.factorization_eq_zero_of_not_prime n hp]
  rw [he, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp [f, Fin.ofNat, Nat.mod_eq_of_lt i.isLt]

lemma e_sub (x y : ℝ) : e (x-y) = e x * conj (e y) := by
  simp [e, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  ring

lemma e_abs (x : ℝ) : ‖e x‖ = 1 := by simp [e, Complex.norm_exp]

lemma grid_orth {p : ℕ} {i j : ℤ} (hij : |i-j| < (p:ℤ)) :
    ∑ r ∈ grid p, e (i * (2*Real.pi*r/p)) * conj (e (j * (2*Real.pi*r/p))) =
      if i = j then (p:ℂ) else 0 := by
  simpa only [Int.cast_sub, sub_mul, e_sub, sub_eq_zero] using grid_sum_e hij

lemma grid_energy {ι : Type*} (s : Finset ι) (p : ℕ) (f : ι → ℤ)
    (hf : ∀ i ∈ s, ∀ j ∈ s, |f i - f j| < (p:ℤ))
    (hinj : Set.InjOn f s) (v : ι → ℂ) :
    ∑ r ∈ grid p, ‖∑ i ∈ s, v i * e (f i * (2*Real.pi*r/p))‖^2 =
      (p:ℝ) * ∑ i ∈ s, ‖v i‖^2 := by
  have hsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.sq_norm]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sum, Complex.ofReal_natCast]
  simp_rw [hsq, map_sum, map_mul]
  let E := fun i r => e (((f i:ℤ):ℝ)*(2*Real.pi*(r:ℤ)/p))
  calc
    _ = ∑ r ∈ grid p, ∑ i ∈ s, ∑ j ∈ s,
          v i * conj (v j) * (E i r * conj (E j r)) := by
      refine sum_congr rfl fun r _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by unfold E; ring
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_comm, sum_eq_single_of_mem i hi]
      · rw [← mul_sum, grid_orth (hf i hi i hi), ite_eq_left rfl, mul_comm]
      · intro j hj hji
        rw [← mul_sum, grid_orth (hf i hi j hj), ite_eq_right (fun h => hji (hinj hi hj h).symm), mul_zero]


abbrev unitLaw := volume.restrict (Set.Icc (0:ℝ) 1)

lemma rotate_integral (b : ℝ) (f : ℝ → ℝ) :
    (∫ y, f (Int.fract (b+y)) ∂unitLaw) = ∫ y, f y ∂unitLaw := by
  let g := fun y : ℝ => f (Int.fract y)
  have hg : Function.Periodic g 1 := fun y => by simp [g, Int.fract_add_one]
  change (∫ y in Set.Icc (0:ℝ) 1, g (b+y)) = ∫ y in Set.Icc (0:ℝ) 1, f y
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_left, add_zero, hg.intervalIntegral_add_eq b 0,
    zero_add, intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc,
    integral_Icc_eq_integral_Ico]
  apply setIntegral_congr_fun measurableSet_Ico
  exact fun y hy => by simp [g, Int.fract_eq_self.mpr hy]

lemma rotate_unit (b : ℝ) :
    MeasurePreserving (fun y : ℝ => Int.fract (b+y)) unitLaw unitLaw := by
  let f := fun y : ℝ => Int.fract (b+y)
  have hf : Measurable f := Measurable.fract (by fun_prop)
  refine ⟨hf, ?_⟩
  ext s hs
  rw [Measure.map_apply hf hs]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← measureReal_def, ← measureReal_def, ← integral_indicator_one (hs.preimage hf),
    ← integral_indicator_one hs]
  have he : (f ⁻¹' s).indicator (1 : ℝ → ℝ) = fun y => s.indicator (1 : ℝ → ℝ) (f y) := by
    funext y
    simp [Set.indicator]
  rw [he]
  exact rotate_integral b _

def shift (K : ℕ) (ε : ℝ) (x y : X K) : X K := fun i =>
  if i.val ∈ mid K ε then y i else Int.fract (arg K x i.val + y i)

def couple (K : ℕ) (ε : ℝ) (p : Ω K) := (p.1,shift K ε p.1 p.2)

lemma shift_preserving (K : ℕ) (ε : ℝ) (x : X K) :
    MeasurePreserving (shift K ε x) (μ K) (μ K) := by
  rw [μ_eq_pi]
  let f := fun (i : Fin (K+1)) (y : ℝ) =>
    if i.val ∈ mid K ε then y else Int.fract (arg K x i.val+y)
  refine measurePreserving_pi (f := f) (fun _ => unitLaw) (fun _ => unitLaw) ?_
  intro i
  by_cases hi : i.val ∈ mid K ε
  · simp only [f, ite_eq_left hi]
    exact MeasurePreserving.id _
  · simp only [f, ite_eq_right hi]
    exact rotate_unit _

lemma couple_preserving (K : ℕ) (ε : ℝ) :
    MeasurePreserving (couple K ε) (law K) (law K) := by
  refine (MeasurePreserving.id (μ K)).skew_product (g := shift K ε) ?_
    (Eventually.of_forall fun x => (shift_preserving K ε x).map_eq)
  apply Measurable.of_eval
  intro i
  by_cases hi : i.val ∈ mid K ε
  · simp only [Function.uncurry, shift, ite_eq_left hi]
    fun_prop
  · simp only [Function.uncurry, shift, ite_eq_right hi, arg]
    apply Measurable.fract
    fun_prop

end A16

namespace A16
def twist (K : ℕ) (ε : ℝ) (y : X K) (n : ℕ) :=
  2 * Real.pi * (if n ∈ mid K ε then y (Fin.ofNat (K+1) n) / (h K)^2
    else y (Fin.ofNat (K+1) n))

def twistedF (G : ℂ → ℂ) (K : ℕ) (α : ℕ → ℝ) (z : ℂ) :=
  rr K z + ∑ n ∈ Icc 1 K, 2 * Complex.cos (theta G z +
    (α n : ℂ) - z * (Real.log n:ℂ)) / (Real.sqrt n:ℂ)

lemma cos_fract (a b : ℂ) (t : ℝ) :
    Complex.cos (a + ((2*Real.pi*t:ℝ):ℂ) - b) =
      Complex.cos (a + ((2*Real.pi*Int.fract t:ℝ):ℂ) - b) := by
  have hh : a + ((2*Real.pi*t:ℝ):ℂ) - b =
       (a + ((2*Real.pi*Int.fract t:ℝ):ℂ) - b) + (⌊t⌋:ℂ) * (2*Real.pi) := by
    unfold Int.fract
    push_cast
    ring
  rw [hh, Complex.cos_add_int_mul_two_pi]

set_option maxHeartbeats 800000 in
lemma twistedF_eq (G : ℂ → ℂ) (K : ℕ) (ε : ℝ) (x y : X K) :
    twistedF G K (angle K x + twist K ε y) =
      F G K (draw K ε (couple K ε (x,y))) := by
  funext z
  unfold twistedF F
  refine congrArg (fun w : ℂ => rr K z + w) ?_
  refine sum_congr rfl fun n hn => ?_
  let t := arg K x n + (if n ∈ mid K ε then y (Fin.ofNat (K+1) n) / (h K)^2
    else y (Fin.ofNat (K+1) n))
  have hval : (Fin.ofNat (K+1) n).val = n :=
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
  have hv : draw K ε (couple K ε (x,y)) (Fin.ofNat (K+1) n) = Int.fract t := by
    by_cases hm : n ∈ mid K ε <;> simp only [draw, couple, shift, t, hval, hm, ↓reduceIte]
  have he : (angle K x + twist K ε y) n = 2*Real.pi*t := by
    rw [Pi.add_apply, angle_eq x hn, twist, ← mul_add]
  rw [he, hv, cos_fract]

def proj (K : ℕ) (ε c : ℝ) (W : ℕ → ℕ → ℂ) (r : ℤ) :=
  (∑ k ∈ range (M K ε), ∑ i ∈ range (M K ε),
     e (-(u K ε i k * a K c r)) * W i k) / ((M K ε:ℂ)*P K)

lemma row_energy {K : ℕ} {ε : ℝ} (hh : h K ≠ 0) (hmp : M K ε ≤ P K)
    (c : ℝ) (W : ℕ → ℕ → ℂ) (k : ℕ) :
    ∑ r ∈ grid (P K), ‖∑ i ∈ range (M K ε),
      e (-(u K ε i k * a K c r)) * W i k‖^2 =
        (P K:ℝ) * ∑ i ∈ range (M K ε), ‖W i k‖^2 := by
  let f := fun i : ℕ => (k:ℤ) - 4*(M K ε:ℤ) - i
  let v := fun i : ℕ => e (-(u K ε i k*c)) * W i k
  have hf : ∀ i ∈ range (M K ε), ∀ j ∈ range (M K ε), |f i - f j| < (P K:ℤ) := by
    simp only [f, mem_range, abs_lt]
    omega
  have hi : Set.InjOn f (range (M K ε)) := by
    intro i _ j _ hij
    unfold f at hij
    omega
  have hr (i : ℕ) (r : ℤ) :
      e (-(u K ε i k * a K c r)) * W i k =
        v i * e (f i * (2*Real.pi*r/P K)) := by
    have harg : -(u K ε i k * a K c r) =
        -(u K ε i k*c) + f i * (2*Real.pi*r/P K) := by
      unfold f
      push_cast
      linarith [grid_u_mul_sub hh ε c r i k]
    rw [harg]
    unfold v e
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  simp_rw [hr]
  rw [grid_energy _ _ _ hf hi v]
  simp [v, e_abs]

lemma proj_bessel {K : ℕ} {ε : ℝ} (hh : h K ≠ 0) (hmp : M K ε ≤ P K)
    (hm : 0 < M K ε) (c : ℝ) (W : ℕ → ℕ → ℂ) :
    ((M K ε:ℝ)*P K) * (∑ r ∈ grid (P K), ‖proj K ε c W r‖^2) ≤
      ∑ k ∈ range (M K ε), ∑ i ∈ range (M K ε), ‖W i k‖^2 := by
  let S := fun r k => ∑ i ∈ range (M K ε), e (-(u K ε i k * a K c r)) * W i k
  have hr (r : ℤ) : ‖∑ k ∈ range (M K ε), S r k‖^2 ≤
      (M K ε:ℝ)*∑ k ∈ range (M K ε), ‖S r k‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    simpa only [card_range] using sq_sum_le_card_mul_sum_sq (s := range (M K ε))
      (f := fun k => ‖S r k‖)
  have hp := hm.trans_le hmp
  have hpos : 0 < (M K ε:ℝ)*P K := by positivity
  simp only [proj, norm_div, norm_mul, Complex.norm_natCast, div_pow, ← sum_div]
  rw [← mul_div_assoc, sq ((M K ε:ℝ)*P K), mul_div_mul_left _ _ hpos.ne',
    div_le_iff₀ hpos]
  refine (sum_le_sum (fun r _ => hr r)).trans ?_
  rw [← mul_sum, sum_comm]
  unfold S
  simp_rw [row_energy hh hmp c W, ← mul_sum]
  exact le_of_eq (by ring)

end A16
