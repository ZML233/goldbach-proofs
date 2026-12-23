import Mathlib
import Conjectures.TriangleLogSaving.Pf10.Defs
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.SiegelWalfisz
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.ArithmeticProgressions

namespace Pf10
noncomputable section

open scoped BigOperators Classical
open Finset
open LixiangAnalyticNumberTheory.PrimeDistribution
open LixiangAnalyticNumberTheory.AnalyticTools.Summation

lemma eAdd_zero : eAdd 0 = 1 := by
  simp [eAdd]

lemma eAdd_add (x y : ℝ) : eAdd (x + y) = eAdd x * eAdd y := by
  unfold eAdd
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eAdd_int (n : ℤ) : eAdd (n : ℝ) = 1 := by
  unfold eAdd
  have h : (2 * Real.pi * Complex.I * ((n : ℝ) : ℂ)) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma eAdd_nat (n : ℕ) : eAdd (n : ℝ) = 1 := by
  exact_mod_cast eAdd_int (n : ℤ)

lemma norm_eAdd (x : ℝ) : ‖eAdd x‖ = 1 := by
  unfold eAdd
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma norm_exp_real_I_sub_one (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (t / 2)| := by
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, Complex.sin_ofReal_im, Complex.I_im,
      Complex.one_re, Complex.sub_im, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_im, Complex.one_im]
    have htrig : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at this
      linarith [Real.sin_sq_add_cos_sq (t / 2)]
    have hsc := Real.sin_sq_add_cos_sq t
    rw [mul_pow, sq_abs]
    nlinarith
  nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1), abs_nonneg (Real.sin (t / 2))]

lemma eAdd_sub_one_le (x : ℝ) : ‖eAdd x - 1‖ ≤ 2 * Real.pi * |x| := by
  unfold eAdd
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, norm_exp_real_I_sub_one]
  have hs : |Real.sin (2 * Real.pi * x / 2)| ≤ |2 * Real.pi * x / 2| := Real.abs_sin_le_abs
  rw [show 2 * Real.pi * x / 2 = Real.pi * x by ring, abs_mul, abs_of_pos Real.pi_pos] at hs
  rw [show 2 * Real.pi * x / 2 = Real.pi * x by ring]
  linarith

lemma eAdd_sub_le (x y : ℝ) : ‖eAdd x - eAdd y‖ ≤ 2 * Real.pi * |x - y| := by
  have he : eAdd x - eAdd y = eAdd y * (eAdd (x - y) - 1) := by
    rw [mul_sub, mul_one, ← eAdd_add, add_sub_cancel]
  rw [he, norm_mul, norm_eAdd, one_mul]
  exact eAdd_sub_one_le (x - y)

lemma eAdd_conj (x : ℝ) : starRingEnd ℂ (eAdd x) = eAdd (-x) := by
  unfold eAdd
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

lemma eAdd_mul_conj (x y : ℝ) : eAdd x * starRingEnd ℂ (eAdd y) = eAdd (x - y) := by
  rw [eAdd_conj, ← eAdd_add, sub_eq_add_neg]

lemma norm_moebius_le_one (q : ℕ) : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)

private lemma intervalIntegrable_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := hf i (mem_insert_self i s)
    have h2 := ih (fun j hj => hf j (mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using h1.add h2

private lemma integral_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := hf i (mem_insert_self i s)
    have hs := fun j hj => hf j (mem_insert_of_mem hj)
    have h2 := intervalIntegrable_finset_sum_c s f hs
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add h1 h2, ih hs]

private lemma intervalIntegrable_eAdd (c α₀ : ℝ) :
    IntervalIntegrable (fun α : ℝ => eAdd (α * c)) MeasureTheory.volume α₀ (α₀ + 1) := by
  apply Continuous.intervalIntegrable
  unfold eAdd
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))

private lemma eAdd_int_ortho (k : ℤ) (α₀ : ℝ) :
    (∫ α in α₀..α₀ + 1, eAdd (α * (k : ℝ))) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [eAdd_zero]
  · rw [ite_eq_right hk]
    let w : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hw : w ≠ 0 := by
      dsimp only [w]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun α => Complex.exp (w * (α : ℂ)) / w
    have hFeq : ∀ α : ℝ, Complex.exp (w * (α : ℂ)) = eAdd (α * (k : ℝ)) := by
      intro α; unfold eAdd; congr 1; dsimp only [w]; push_cast; ring
    have hderiv : ∀ α ∈ Set.uIcc α₀ (α₀ + 1), HasDerivAt F (eAdd (α * (k : ℝ))) α := by
      intro α _
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 α := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => w * (t : ℂ)) w α := by
        simpa [mul_one] using h1.const_mul w
      have h3 : HasDerivAt (fun t : ℝ => Complex.exp (w * (t : ℂ)))
          (Complex.exp (w * (α : ℂ)) * w) α := h2.cexp
      have h4 : HasDerivAt F (Complex.exp (w * (α : ℂ)) * w / w) α := h3.div_const w
      have hval : Complex.exp (w * (α : ℂ)) * w / w = eAdd (α * (k : ℝ)) := by
        rw [mul_div_cancel_right₀ _ hw, hFeq]
      rwa [hval] at h4
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (intervalIntegrable_eAdd (k : ℝ) α₀)]
    dsimp only [F]
    rw [hFeq, hFeq, add_mul, one_mul, eAdd_add, eAdd_int, mul_one, sub_self]

lemma parseval_fExp (Y c d : ℕ) (α₀ : ℝ) :
    (∫ α in α₀..α₀ + 1, ‖fExp Y c d α‖ ^ 2) = ∑ x ∈ Ioc c d, (fSub Y x) ^ 2 := by
  have hnorm : ∀ α : ℝ, (((‖fExp Y c d α‖ ^ 2 : ℝ) : ℂ)) =
      ∑ x ∈ Ioc c d, ∑ y ∈ Ioc c d,
        (((fSub Y x * fSub Y y : ℝ) : ℂ) * eAdd (α * (((x : ℤ) - (y : ℤ) : ℤ) : ℝ))) := by
    intro α
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    unfold fExp
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [map_mul, Complex.conj_ofReal]
    rw [mul_mul_mul_comm, eAdd_mul_conj]
    have he : α * (x : ℝ) - α * (y : ℝ) = α * (((x : ℤ) - (y : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    rw [he]; push_cast; ring
  have hcast : (((∫ α in α₀..α₀ + 1, ‖fExp Y c d α‖ ^ 2) : ℝ) : ℂ) =
      ∫ α in α₀..α₀ + 1, (((‖fExp Y c d α‖ ^ 2 : ℝ) : ℂ)) :=
    (intervalIntegral.integral_ofReal (f := fun α => ‖fExp Y c d α‖ ^ 2)).symm
  have hcalc : (((∫ α in α₀..α₀ + 1, ‖fExp Y c d α‖ ^ 2) : ℝ) : ℂ) =
      ((∑ x ∈ Ioc c d, (fSub Y x) ^ 2 : ℝ) : ℂ) := by
    rw [hcast]
    simp_rw [hnorm]
    rw [integral_finset_sum_c _ _ (fun x _ => intervalIntegrable_finset_sum_c _ _
      (fun y _ => (intervalIntegrable_eAdd _ α₀).const_mul _))]
    trans (∑ x ∈ Ioc c d, ((fSub Y x) ^ 2 : ℂ))
    · apply Finset.sum_congr rfl
      intro x hx
      rw [integral_finset_sum_c _ _ (fun y _ => (intervalIntegrable_eAdd _ α₀).const_mul _)]
      trans (∑ y ∈ Ioc c d, if ((x : ℤ) - (y : ℤ)) = 0 then ((fSub Y x * fSub Y y : ℝ) : ℂ) else 0)
      · apply Finset.sum_congr rfl
        intro y _
        rw [intervalIntegral.integral_const_mul, eAdd_int_ortho ((x : ℤ) - (y : ℤ)) α₀]
        split_ifs <;> simp
      · rw [Finset.sum_eq_single x]
        · simp [sq]
        · intro y _ hyx
          have hne : (x : ℤ) - (y : ℤ) ≠ 0 := by omega
          simp [hne]
        · intro hx'; exact (hx' hx).elim
    · push_cast; rfl
  exact Complex.ofReal_injective hcalc

lemma abel_Ioc_from (bseq f : ℕ → ℂ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Ioc a b, bseq k * f k =
      (∑ i ∈ Ioc a b, bseq i) * f b -
        ∑ k ∈ Ico a b, (∑ i ∈ Ioc a k, bseq i) * (f (k + 1) - f k) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ioc_succ_top hab, ih, Finset.sum_Ico_succ_top hab, Finset.sum_Ioc_succ_top hab]
    ring

lemma abel_Ioc_from_real (bseq f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Ioc a b, bseq k * f k =
      (∑ i ∈ Ioc a b, bseq i) * f b -
        ∑ k ∈ Ico a b, (∑ i ∈ Ioc a k, bseq i) * (f (k + 1) - f k) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ioc_succ_top hab, ih, Finset.sum_Ico_succ_top hab, Finset.sum_Ioc_succ_top hab]
    ring

lemma exp_neg_sqrt_mul_pow_le (γ K : ℝ) (hγ : 0 < γ) (_hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      Real.exp (-γ * Real.sqrt (Real.log x)) * (Real.log x) ^ K ≤ C := by
  let n : ℕ := ⌈2 * K⌉₊
  have hn : 2 * K ≤ (n : ℝ) := Nat.le_ceil (2 * K)
  refine ⟨(n.factorial : ℝ) / γ ^ n, by positivity, ?_⟩
  intro x hx
  have hlog_ge1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < x)]
    linarith [Real.exp_one_lt_d9]
  let s : ℝ := Real.sqrt (Real.log x)
  have hs1 : 1 ≤ s := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hs_pos : 0 < s := by linarith
  have hpow1 : (Real.log x) ^ K ≤ s ^ n := by
    rw [show Real.log x = s ^ 2 by exact (Real.sq_sqrt (by linarith)).symm,
      ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le, ← Real.rpow_natCast s n]
    exact Real.rpow_le_rpow_of_exponent_le hs1 (by push_cast; linarith)
  have hexp : (γ * s) ^ n / (n.factorial : ℝ) ≤ Real.exp (γ * s) :=
    Real.pow_div_factorial_le_exp (γ * s) (by positivity) n
  have hsn : s ^ n ≤ (n.factorial : ℝ) / γ ^ n * Real.exp (γ * s) := by
    have hγn : (0 : ℝ) < γ ^ n := by positivity
    rw [mul_pow] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp (show 0 ≤ (n.factorial : ℝ) / γ ^ n by positivity)
    have heq : (n.factorial : ℝ) / γ ^ n * (γ ^ n * s ^ n / (n.factorial : ℝ)) = s ^ n := by
      field_simp [hγn.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
    rwa [heq] at hmul
  calc
    Real.exp (-γ * s) * (Real.log x) ^ K ≤ Real.exp (-γ * s) * s ^ n :=
      mul_le_mul_of_nonneg_left hpow1 (Real.exp_pos _).le
    _ ≤ Real.exp (-γ * s) * ((n.factorial : ℝ) / γ ^ n * Real.exp (γ * s)) :=
      mul_le_mul_of_nonneg_left hsn (Real.exp_pos _).le
    _ = (n.factorial : ℝ) / γ ^ n * (Real.exp (-γ * s) * Real.exp (γ * s)) := by ring
    _ = (n.factorial : ℝ) / γ ^ n := by rw [← Real.exp_add]; simp

lemma log_pow_le_rpow (a K : ℝ) (ha : 0 < a) (_hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x → (Real.log x) ^ K ≤ C * x ^ a := by
  let n : ℕ := ⌈K⌉₊
  have hn : K ≤ (n : ℝ) := Nat.le_ceil K
  refine ⟨(n.factorial : ℝ) / a ^ n, by positivity, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; linarith [Real.exp_one_lt_d9]
  have h1 : (Real.log x) ^ K ≤ (Real.log x) ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 hn
  have h2 := Real.pow_div_factorial_le_exp (a * Real.log x) (by positivity) n
  have hexp : Real.exp (a * Real.log x) = x ^ a := by
    rw [Real.rpow_def_of_pos hx0]; congr 1; ring
  rw [hexp, mul_pow] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (n.factorial : ℝ) / a ^ n by positivity)
  have heq : (n.factorial : ℝ) / a ^ n * (a ^ n * (Real.log x) ^ n / (n.factorial : ℝ)) =
      (Real.log x) ^ n := by
    field_simp [(by positivity : a ^ n ≠ 0), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  rw [heq] at h3
  exact h1.trans h3

private lemma ramanujan_sum_coprime (q : ℕ) (hq : 1 ≤ q) :
    ∑ r ∈ (range q).filter (fun r => r.Coprime q), eAdd ((r : ℝ) / (q : ℝ)) =
      (ArithmeticFunction.moebius q : ℂ) := by
  let c : ℕ → ℂ := fun d => ∑ r ∈ (range d).filter (fun r => r.Coprime d), eAdd ((r : ℝ) / (d : ℝ))
  have hsum_all : ∀ n : ℕ, 1 ≤ n → ∑ r ∈ range n, eAdd ((r : ℝ) / (n : ℝ)) = if n = 1 then 1 else 0 := by
    intro n hn
    by_cases h1 : n = 1
    · subst h1; simp [eAdd_zero]
    · rw [ite_eq_right h1]
      let ζ : ℂ := eAdd (1 / (n : ℝ))
      have hterm : ∀ r : ℕ, eAdd ((r : ℝ) / (n : ℝ)) = ζ ^ r := by
        intro r; induction r with
        | zero => simp [eAdd_zero]
        | succ r ih =>
          rw [pow_succ, ← ih]; dsimp only [ζ]; rw [← eAdd_add]; congr 1; push_cast; ring
      simp_rw [hterm]
      have hζn : ζ ^ n = 1 := by
        rw [← hterm n, div_self (Nat.cast_ne_zero.mpr (by omega))]
        exact eAdd_nat 1
      have hζne : ζ ≠ 1 := by
        intro he
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
        have hsin := norm_exp_real_I_sub_one (2 * Real.pi / (n : ℝ))
        have hz : ζ = Complex.exp (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
          dsimp only [ζ]; unfold eAdd; congr 1; push_cast; ring
        rw [← hz, he, sub_self, norm_zero] at hsin
        have hpos : 0 < Real.sin (2 * Real.pi / (n : ℝ) / 2) := by
          apply Real.sin_pos_of_pos_of_lt_pi
          · positivity
          · rw [show 2 * Real.pi / (n : ℝ) / 2 = Real.pi / n by ring]
            exact div_lt_self Real.pi_pos (by linarith)
        linarith [abs_of_pos hpos]
      have hgeom := mul_geom_sum ζ n
      rw [hζn, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζne)
  have hpart : ∀ n : ℕ, 1 ≤ n → ∑ d ∈ n.divisors, c d = if n = 1 then 1 else 0 := by
    intro n hn
    rw [← hsum_all n hn]
    have hbij : ∑ r ∈ range n, eAdd ((r : ℝ) / (n : ℝ)) =
        ∑ d ∈ n.divisors, ∑ r ∈ (range n).filter (fun r => n / Nat.gcd r n = d),
          eAdd ((r : ℝ) / (n : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := range n) (t := n.divisors) (g := fun r => n / Nat.gcd r n)]
      intro r _
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right r n), by omega⟩
    rw [hbij]
    apply Finset.sum_congr rfl
    intro d hd
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    let g := n / d
    have hg_pos : 0 < g := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd_pos
    have hgd : g * d = n := Nat.div_mul_cancel hdn
    have hgcd_of : ∀ r : ℕ, n / Nat.gcd r n = d → Nat.gcd r n = g := by
      intro r hr
      have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_right r n)
      rw [hr] at hmul
      exact Nat.eq_of_mul_eq_mul_left hd_pos (by rw [hmul, mul_comm, hgd])
    dsimp only [c]
    apply Finset.sum_nbij' (fun t => g * t) (fun r => r / g)
    · intro t ht
      simp only [mem_filter, mem_range] at ht ⊢
      refine ⟨(Nat.mul_lt_mul_of_pos_left ht.1 hg_pos).trans_eq hgd, ?_⟩
      have hgcd : Nat.gcd (g * t) n = g := by
        rw [← hgd, Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one ht.2, mul_one]
      rw [hgcd]
      exact Nat.div_eq_of_eq_mul_right hg_pos hgd.symm
    · intro r hr
      simp only [mem_filter, mem_range] at hr ⊢
      have hg_eq := hgcd_of r hr.2
      have hrg : g * (r / g) = r := Nat.mul_div_cancel' (hg_eq ▸ Nat.gcd_dvd_left r n)
      refine ⟨Nat.div_lt_of_lt_mul (hgd ▸ hr.1), ?_⟩
      change Nat.gcd (r / g) d = 1
      have : Nat.gcd (g * (r / g)) (g * d) = g := by rw [hrg, hgd, hg_eq]
      rw [Nat.gcd_mul_left] at this
      exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using this)
    · intro t _
      exact Nat.mul_div_cancel_left t hg_pos
    · intro r hr
      simp only [mem_filter, mem_range] at hr
      exact Nat.mul_div_cancel' ((hgcd_of r hr.2) ▸ Nat.gcd_dvd_left r n)
    · intro t _
      congr 1
      have h2 : (n : ℝ) = (g : ℝ) * (d : ℝ) := by exact_mod_cast hgd.symm
      rw [Nat.cast_mul, h2]
      field_simp [Nat.cast_ne_zero.mpr hg_pos.ne']
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq (f := c)
    (g := fun n => if n = 1 then (1 : ℂ) else 0)).mp (fun n hn => by
      simpa [Nat.pos_iff_ne_zero] using hpart n (Nat.pos_of_ne_zero hn.ne'))
  have hq_inv := hinv q (by omega)
  simp only [c] at hq_inv
  have heq : (∑ x ∈ q.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) •
      (if x.2 = 1 then (1 : ℂ) else 0)) = (ArithmeticFunction.moebius q : ℂ) := by
    rw [Finset.sum_eq_single (q, 1)]
    · simp [zsmul_eq_mul]
    · intro x hx hne
      have h2 : x.2 ≠ 1 := by
        intro hx2; apply hne
        have hm := Nat.mem_divisorsAntidiagonal.mp hx
        ext
        · simpa [hx2] using hm.1
        · exact hx2
      simp [h2]
    · intro hmem; exact (hmem (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one q, by omega⟩)).elim
  rw [← hq_inv, heq]

lemma ramanujan_sum_int (q : ℕ) (hq : 1 ≤ q) (k : ℤ) (hk : Int.gcd k q = 1) :
    ∑ r ∈ (range q).filter (fun r => r.Coprime q), eAdd ((k : ℝ) * (r : ℝ) / (q : ℝ)) =
      (ArithmeticFunction.moebius q : ℂ) := by
  rw [← ramanujan_sum_coprime q hq]
  have hq_pos : (0 : ℤ) < q := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hk
  let fwd : ℕ → ℕ := fun r => ((k * (r : ℤ)) % (q : ℤ)).toNat
  let bwd : ℕ → ℕ := fun s => ((u * (s : ℤ)) % (q : ℤ)).toNat
  have hmod_cast : ∀ z : ℤ, ((z % (q : ℤ)).toNat : ℤ) = z % (q : ℤ) :=
    fun z => Int.toNat_of_nonneg (Int.emod_nonneg z hq_pos.ne')
  have hcop_mod : ∀ z : ℤ, Int.gcd z q = 1 → ((z % (q : ℤ)).toNat).Coprime q := by
    intro z hz
    have hcop_z : IsCoprime z (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hz
    obtain ⟨a, b, hab⟩ := hcop_z
    have hdiv : z = (q : ℤ) * (z / (q : ℤ)) + z % (q : ℤ) := (Int.mul_ediv_add_emod z q).symm
    have hcop_m : IsCoprime (z % (q : ℤ)) (q : ℤ) := ⟨a, a * (z / (q : ℤ)) + b, by
      calc a * (z % (q : ℤ)) + (a * (z / (q : ℤ)) + b) * (q : ℤ)
          = a * ((q : ℤ) * (z / (q : ℤ)) + z % (q : ℤ)) + b * (q : ℤ) := by ring
        _ = a * z + b * (q : ℤ) := by rw [← hdiv]
        _ = 1 := hab⟩
    have hg : Int.gcd (z % (q : ℤ)) q = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop_m
    rw [← hmod_cast z, Int.gcd_natCast_natCast] at hg
    exact hg
  apply Finset.sum_nbij' fwd bwd
  · intro r hr
    simp only [mem_filter, mem_range] at hr ⊢
    refine ⟨?_, hcop_mod _ (Int.isCoprime_iff_gcd_eq_one.mp
      ((Int.isCoprime_iff_gcd_eq_one.mpr hk).mul_left
        (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Nat.Coprime] using hr.2))))⟩
    dsimp only [fwd]
    have := Int.emod_lt_of_pos (k * (r : ℤ)) hq_pos
    have := Int.emod_nonneg (k * (r : ℤ)) hq_pos.ne'
    omega
  · intro s hs
    simp only [mem_filter, mem_range] at hs ⊢
    have hu : Int.gcd u q = 1 := Int.isCoprime_iff_gcd_eq_one.mp ⟨k, v, by linarith⟩
    refine ⟨?_, hcop_mod _ (Int.isCoprime_iff_gcd_eq_one.mp
      ((Int.isCoprime_iff_gcd_eq_one.mpr hu).mul_left
        (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Nat.Coprime] using hs.2))))⟩
    dsimp only [bwd]
    have := Int.emod_lt_of_pos (u * (s : ℤ)) hq_pos
    have := Int.emod_nonneg (u * (s : ℤ)) hq_pos.ne'
    omega
  · intro r hr
    simp only [mem_filter, mem_range] at hr
    dsimp only [bwd, fwd]
    rw [hmod_cast]
    have hcong : (u * ((k * (r : ℤ)) % (q : ℤ))) % (q : ℤ) = (r : ℤ) % (q : ℤ) := by
      have h1 : u * ((k * (r : ℤ)) % (q : ℤ)) ≡ u * (k * (r : ℤ)) [ZMOD (q : ℤ)] :=
        Int.ModEq.mul_left u (Int.mod_modEq _ _)
      have h2 : u * (k * (r : ℤ)) ≡ (r : ℤ) [ZMOD (q : ℤ)] :=
        Int.modEq_iff_dvd.mpr ⟨v * (r : ℤ), by linear_combination -(r : ℤ) * huv⟩
      exact h1.trans h2
    rw [hcong, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hr.1)]
    exact Int.toNat_natCast r
  · intro s hs
    simp only [mem_filter, mem_range] at hs
    dsimp only [fwd, bwd]
    rw [hmod_cast]
    have hcong : (k * ((u * (s : ℤ)) % (q : ℤ))) % (q : ℤ) = (s : ℤ) % (q : ℤ) := by
      have h1 : k * ((u * (s : ℤ)) % (q : ℤ)) ≡ k * (u * (s : ℤ)) [ZMOD (q : ℤ)] :=
        Int.ModEq.mul_left k (Int.mod_modEq _ _)
      have h2 : k * (u * (s : ℤ)) ≡ (s : ℤ) [ZMOD (q : ℤ)] :=
        Int.modEq_iff_dvd.mpr ⟨v * (s : ℤ), by linear_combination -(s : ℤ) * huv⟩
      exact h1.trans h2
    rw [hcong, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hs.1)]
    exact Int.toNat_natCast s
  · intro r _
    dsimp only [fwd]
    let m : ℤ := (k * (r : ℤ)) / (q : ℤ)
    have hdiv : k * (r : ℤ) = (q : ℤ) * m + ((k * (r : ℤ)) % (q : ℤ)).toNat := by
      rw [hmod_cast]
      exact (Int.mul_ediv_add_emod (k * (r : ℤ)) (q : ℤ)).symm
    have heq : (k : ℝ) * (r : ℝ) / (q : ℝ) =
        (m : ℝ) + (((k * (r : ℤ)) % (q : ℤ)).toNat : ℝ) / (q : ℝ) := by
      have hcast : (k : ℝ) * (r : ℝ) =
          (q : ℝ) * (m : ℝ) + (((k * (r : ℤ)) % (q : ℤ)).toNat : ℝ) := by
        exact_mod_cast hdiv
      rw [hcast]
      field_simp [Nat.cast_ne_zero.mpr (by omega : q ≠ 0)]
    rw [heq, eAdd_add, eAdd_int, one_mul]

private lemma intervalIntegrable_inv_log {x y : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) MeasureTheory.volume x y := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.inv₀ (Real.continuousOn_log.mono (fun t ht => by
    simp only [Set.mem_uIcc] at ht
    have ht2 : 2 ≤ t := by rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    exact ne_of_gt (by linarith)))
  intro t ht
  simp only [Set.mem_uIcc] at ht
  have ht2 : 2 ≤ t := by rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  exact (Real.log_pos (by linarith)).ne'

lemma liSum_sub_logIntegral_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    |(∑ j ∈ Ioc a b, (Real.log (j : ℝ))⁻¹) -
      (logIntegral (b : ℝ) - logIntegral (a : ℝ))| ≤ 2 := by
  have hint_eq : logIntegral (b : ℝ) - logIntegral (a : ℝ) =
      ∫ t in (a : ℝ)..(b : ℝ), (Real.log t)⁻¹ := by
    unfold logIntegral
    have ha_r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hb_r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (ha.trans hab)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_log le_rfl ha_r)
      (intervalIntegrable_inv_log ha_r hb_r)
    linarith
  rw [hint_eq]
  have hstep : ∀ n : ℕ, a ≤ n →
      0 ≤ (∫ t in (a : ℝ)..(n : ℝ), (Real.log t)⁻¹) - (∑ j ∈ Ioc a n, (Real.log (j : ℝ))⁻¹) ∧
      (∫ t in (a : ℝ)..(n : ℝ), (Real.log t)⁻¹) - (∑ j ∈ Ioc a n, (Real.log (j : ℝ))⁻¹) ≤
        (Real.log (a : ℝ))⁻¹ - (Real.log (n : ℝ))⁻¹ := by
    intro n han
    induction n, han using Nat.le_induction with
    | base => simp
    | succ n han ih =>
      have ha_r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (ha.trans han)
      have hn1 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hcont_an := intervalIntegrable_inv_log ha_r hn2
      have hcont_step := intervalIntegrable_inv_log hn2 hn1
      have hlen : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      have hlo : (Real.log ((n + 1 : ℕ) : ℝ))⁻¹ ≤
          ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (Real.log t)⁻¹ := by
        have h1 : (∫ _t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (Real.log ((n + 1 : ℕ) : ℝ))⁻¹) =
            (Real.log ((n + 1 : ℕ) : ℝ))⁻¹ := by simp
        rw [← h1]
        apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hcont_step
        intro t ht
        exact inv_anti₀ (Real.log_pos (by linarith [ht.1]))
          (Real.log_le_log (by linarith [ht.1]) ht.2)
      have hhi : (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (Real.log t)⁻¹) ≤
          (Real.log (n : ℝ))⁻¹ := by
        have h1 : (∫ _t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (Real.log (n : ℝ))⁻¹) =
            (Real.log (n : ℝ))⁻¹ := by simp
        rw [← h1]
        apply intervalIntegral.integral_mono_on (by linarith) hcont_step intervalIntegrable_const
        intro t ht
        exact inv_anti₀ (Real.log_pos (by linarith))
          (Real.log_le_log (by linarith) ht.1)
      have hadd := (intervalIntegral.integral_add_adjacent_intervals hcont_an hcont_step).symm
      rw [hadd, Finset.sum_Ioc_succ_top han]
      constructor <;> linarith [ih.1, ih.2]
  have hb := hstep b hab
  have ha_log : (Real.log (a : ℝ))⁻¹ ≤ 2 := by
    have hloga : (1 / 2 : ℝ) ≤ Real.log (a : ℝ) :=
      (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
        (Real.log_le_log (by norm_num) (by exact_mod_cast ha))
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  have hb_nn : 0 ≤ (Real.log (b : ℝ))⁻¹ :=
    inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega)))
  rw [abs_le]; constructor <;> linarith [hb.1, hb.2]

lemma prime_card_Ioc_eq_piAP_sub {a b q r : ℕ} (hab : a ≤ b) :
    (((Ioc a b).filter (fun p => p.Prime ∧ p ≡ r [MOD q])).card : ℝ) =
      piAP (b : ℝ) q r - piAP (a : ℝ) q r := by
  have hunion : Icc 1 b = Icc 1 a ∪ Ioc a b := by
    ext x; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  have hdisj : Disjoint (Icc 1 a) (Ioc a b) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [mem_Icc, mem_Ioc] at hx1 hx2; omega
  unfold piAP primeCountingAP
  simp only [Nat.floor_natCast]
  rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint
    (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
  push_cast; ring

private lemma logIntegral_le_four_div_log {x : ℝ} (hx : Real.exp 4 ≤ x) :
    logIntegral x ≤ 4 * x / Real.log x := by
  have hx2 : 2 ≤ x := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hx0 : 0 < x := by linarith
  have hlog_ge4 : 4 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hlog_pos : 0 < Real.log x := by linarith
  have hsqrt_ge2 : 2 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]; linarith [Real.add_one_le_exp (4 : ℝ)]
  have hsqrt_le : Real.sqrt x ≤ x := by
    have := Real.sqrt_le_sqrt (show x ≤ x ^ 2 by nlinarith)
    simpa [Real.sqrt_sq hx0.le] using this
  unfold logIntegral
  rw [(intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_log le_rfl hsqrt_ge2)
    (intervalIntegrable_inv_log hsqrt_ge2 hx2)).symm]
  have h1 : (∫ t in (2 : ℝ)..Real.sqrt x, (Real.log t)⁻¹) ≤ 2 * Real.sqrt x := by
    have hbd := intervalIntegral.integral_mono_on hsqrt_ge2
      (intervalIntegrable_inv_log le_rfl hsqrt_ge2) intervalIntegrable_const
      (fun t ht => inv_anti₀ (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) ht.1))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hbd
    have hinv2 : (Real.log 2)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (Real.log_pos (by norm_num))]; linarith [Real.log_two_gt_d9]
    nlinarith
  have hsqrt_log : 2 * Real.sqrt x ≤ 2 * x / Real.log x := by
    rw [le_div_iff₀ hlog_pos]
    have hsq4_pos : 0 < Real.sqrt (Real.sqrt x) := by positivity
    have hlt := Real.log_le_sub_one_of_pos hsq4_pos
    have hlog_le : Real.log x ≤ Real.sqrt x := by
      have h4 : Real.log x = 4 * Real.log (Real.sqrt (Real.sqrt x)) := by
        rw [Real.log_sqrt (by positivity), Real.log_sqrt hx0.le]; ring
      nlinarith [Real.sq_sqrt (show 0 ≤ Real.sqrt x by positivity)]
    nlinarith [Real.mul_self_sqrt hx0.le]
  have h2 : (∫ t in Real.sqrt x..x, (Real.log t)⁻¹) ≤ 2 * x / Real.log x := by
    have hbd : (∫ t in Real.sqrt x..x, (Real.log t)⁻¹) ≤
        ∫ _t in Real.sqrt x..x, (Real.log x / 2)⁻¹ :=
      intervalIntegral.integral_mono_on hsqrt_le
        (intervalIntegrable_inv_log hsqrt_ge2 hx2) intervalIntegrable_const
        (fun t ht => by
          have heq_l : Real.log x / 2 = Real.log (Real.sqrt x) := by
            rw [Real.log_sqrt hx0.le]
          rw [heq_l]
          exact inv_anti₀ (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) ht.1))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hbd
    have heq : (x - Real.sqrt x) * (Real.log x / 2)⁻¹ = 2 * (x - Real.sqrt x) / Real.log x := by
      field_simp [hlog_pos.ne']
    rw [heq] at hbd
    exact hbd.trans (div_le_div_of_nonneg_right (by linarith) hlog_pos.le)
  have hadd : 2 * x / Real.log x + 2 * x / Real.log x = 4 * x / Real.log x := by ring
  linarith

private lemma isD_card_le {Y c d : ℕ} (hd : d ≤ Y) :
    ((Ioc c d).filter (isD Y)).card ≤
      ∑ p₁ ∈ (Ioc ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ ⌊Real.sqrt (Y : ℝ)⌋₊).filter Nat.Prime,
        ((Ioc 1 (Y / p₁)).filter Nat.Prime).card := by
  let P₁ := (Ioc ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ ⌊Real.sqrt (Y : ℝ)⌋₊).filter Nat.Prime
  let S := P₁.biUnion fun p₁ =>
    ((Ioc 1 (Y / p₁)).filter Nat.Prime).image (fun p₂ => p₁ * p₂)
  have hsub : (Ioc c d).filter (isD Y) ⊆ S := by
    intro x hx
    simp only [mem_filter, mem_Ioc] at hx
    obtain ⟨p₁, p₂, hp₁, hp₂, hcube, hlt, hxeq⟩ := hx.2
    refine mem_biUnion.mpr ⟨p₁, ?_, mem_image.mpr ⟨p₂, ?_, hxeq.symm⟩⟩
    · simp only [P₁, mem_filter, mem_Ioc]
      refine ⟨⟨?_, ?_⟩, hp₁⟩
      · rw [Nat.floor_lt (by positivity)]
        calc (Y : ℝ) ^ (1 / 3 : ℝ) < ((p₁ : ℝ) ^ 3) ^ (1 / 3 : ℝ) :=
              Real.rpow_lt_rpow (Nat.cast_nonneg Y) (by exact_mod_cast hcube) (by norm_num)
          _ = (p₁ : ℝ) := by
              rw [← Real.rpow_natCast (p₁ : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg p₁)]; norm_num
      · apply Nat.le_floor
        rw [Real.le_sqrt (Nat.cast_nonneg p₁) (Nat.cast_nonneg Y)]
        have : p₁ * p₁ ≤ Y := (Nat.mul_le_mul_left p₁ hlt.le).trans (hxeq.symm.le.trans (hx.1.2.trans hd))
        exact_mod_cast (by simpa [sq] using this)
    · simp only [mem_filter, mem_Ioc]
      refine ⟨⟨hp₂.one_lt, (Nat.le_div_iff_mul_le hp₁.pos).mpr ?_⟩, hp₂⟩
      rw [mul_comm, ← hxeq]; exact hx.1.2.trans hd
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))

lemma fExp_L2_le_log :
    ∃ C : ℝ, 0 < C ∧ ∃ Y₀ : ℕ, 1025 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
    ∀ c d : ℕ, Y / 4 ≤ c → c ≤ d → d ≤ Y → ∀ α₀ : ℝ,
      (∫ α in α₀..α₀ + 1, ‖fExp Y c d α‖ ^ 2) ≤ C * (Y : ℝ) / Real.log Y := by
  obtain ⟨Csw, hCsw, γ, hγ, hsw⟩ := siegelWalfisz_piAP_sub_logIntegral siegelWalfisz 0 le_rfl
  obtain ⟨K, hK, hKbd⟩ := exp_neg_sqrt_mul_pow_le γ 1 hγ zero_le_one
  let Cp' : ℝ := 4 + Csw * K
  have hCp' : 0 < Cp' := by positivity
  have hpi_bd : ∀ t : ℝ, Real.exp 4 ≤ t →
      (((Ioc 1 ⌊t⌋₊).filter Nat.Prime).card : ℝ) ≤ Cp' * t / Real.log t := by
    intro t hexp4
    have ht2 : 2 ≤ t := by linarith [Real.add_one_le_exp (4 : ℝ)]
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
    have hpi_eq : (((Ioc 1 ⌊t⌋₊).filter Nat.Prime).card : ℝ) = piAP t 1 0 := by
      unfold piAP primeCountingAP
      have hs : (Ioc 1 ⌊t⌋₊).filter Nat.Prime =
          (Icc 1 ⌊t⌋₊).filter (fun p => p.Prime ∧ p ≡ 0 [MOD 1]) := by
        ext p; simp only [mem_filter, mem_Ioc, mem_Icc, Nat.modEq_one, and_true]
        exact ⟨fun h => ⟨⟨by omega, h.1.2⟩, h.2⟩, fun h => ⟨⟨h.2.one_lt, h.1.2⟩, h.2⟩⟩
      rw [hs]
    have hsw_t := hsw t 1 0 ht2 le_rfl (by simp) (by simp)
    simp only [Nat.totient_one, Nat.cast_one, div_one] at hsw_t
    have hli := logIntegral_le_four_div_log hexp4
    have hK_t : Real.exp (-γ * Real.sqrt (Real.log t)) * Real.log t ≤ K := by
      simpa [Real.rpow_one] using hKbd t (by linarith [Real.add_one_le_exp (4 : ℝ)])
    have herr : Csw * t * Real.exp (-γ * Real.sqrt (Real.log t)) ≤ Csw * K * t / Real.log t := by
      rw [le_div_iff₀ hlog_pos]
      have := mul_le_mul_of_nonneg_left hK_t (by positivity : 0 ≤ Csw * t)
      linarith
    rw [hpi_eq]
    have hadd : 4 * t / Real.log t + Csw * K * t / Real.log t = Cp' * t / Real.log t := by
      dsimp only [Cp']; ring
    linarith [(abs_le.mp hsw_t).2, hli, herr, hadd]
  let Y₀ : ℕ := max 1025 (⌈Real.exp 18⌉₊ + 10)
  refine ⟨(1 + 1 / kappa) ^ 2 * (18 * Cp' ^ 2), by have := kappa_pos; positivity, Y₀, le_max_left _ _, ?_⟩
  intro Y hY c d _hc _hcd hd α₀
  rw [parseval_fExp]
  have hY_exp18 : Real.exp 18 ≤ (Y : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by have := (le_max_right _ _).trans hY; omega))
  have hY_pos : (0 : ℝ) < Y := (Real.exp_pos 18).trans_le hY_exp18
  have hlogY_ge12 : 12 ≤ Real.log (Y : ℝ) := by
    have := (Real.le_log_iff_exp_le hY_pos).mpr hY_exp18; linarith
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  have hsq_le : ∑ x ∈ Ioc c d, (fSub Y x) ^ 2 ≤
      (1 + 1 / kappa) ^ 2 * (((Ioc c d).filter (isD Y)).card : ℝ) := by
    have hterm : ∀ x ∈ Ioc c d, (fSub Y x) ^ 2 ≤
        if isD Y x then (1 + 1 / kappa) ^ 2 else 0 := by
      intro x _
      split_ifs with hD
      · have h := abs_fSub_le Y x
        exact sq_le_sq.mpr (h.trans_eq (abs_of_pos (by have := kappa_pos; positivity : 0 < 1 + 1 / kappa)).symm)
      · have hT : ¬ isT Y x := fun ⟨p₁, p₂, hp₁, hp₂, h1, _, h2, h3⟩ =>
          hD ⟨p₁, p₂, hp₁, hp₂, h1, h2, h3⟩
        simp [fSub, hD, hT]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  let L : ℕ := ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊
  let U : ℕ := ⌊Real.sqrt (Y : ℝ)⌋₊
  have hL_ge_exp4 : Real.exp 4 ≤ (L : ℝ) := by
    have hr : Real.exp 6 ≤ (Y : ℝ) ^ (1 / 3 : ℝ) := by
      calc Real.exp 6 = (Real.exp 18) ^ (1 / 3 : ℝ) := by rw [← Real.exp_mul]; norm_num
        _ ≤ (Y : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (Real.exp_pos 18).le hY_exp18 (by norm_num)
    have hgap : Real.exp 4 + 2 ≤ Real.exp 6 := by
      have h1 : Real.exp 4 * Real.exp 2 = Real.exp 6 := by rw [← Real.exp_add]; norm_num
      have he2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have he4 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
      nlinarith
    linarith [Nat.lt_floor_add_one ((Y : ℝ) ^ (1 / 3 : ℝ))]
  have hL_le_U : L ≤ U := by
    apply Nat.floor_mono
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (18 : ℝ)]) (by norm_num)
  have hL_pos_nat : 1 ≤ L := by
    have : (1 : ℝ) ≤ (L : ℝ) := by linarith [Real.add_one_le_exp (4 : ℝ)]
    exact_mod_cast this
  have hinner : ∀ p₁ ∈ (Ioc L U).filter Nat.Prime,
      (((Ioc 1 (Y / p₁)).filter Nat.Prime).card : ℝ) ≤
        2 * Cp' * (Y : ℝ) / Real.log (Y : ℝ) * (1 / (p₁ : ℝ)) := by
    intro p₁ hp₁
    simp only [mem_filter, mem_Ioc] at hp₁
    have hp₁_pos : (0 : ℝ) < p₁ := by exact_mod_cast hp₁.2.pos
    have hp₁_le : (p₁ : ℝ) ≤ Real.sqrt (Y : ℝ) :=
      (Nat.cast_le.mpr hp₁.1.2).trans (Nat.floor_le (Real.sqrt_nonneg _))
    have hq_ge_sqrt : Real.sqrt (Y : ℝ) ≤ (Y : ℝ) / (p₁ : ℝ) := by
      rw [le_div_iff₀ hp₁_pos]
      exact (mul_le_mul_of_nonneg_left hp₁_le (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hY_pos.le)
    have hq_exp4 : Real.exp 4 ≤ (Y : ℝ) / (p₁ : ℝ) := by
      have h6 : Real.exp 6 ≤ Real.sqrt (Y : ℝ) := by
        rw [Real.le_sqrt (Real.exp_pos 6).le hY_pos.le, ← Real.exp_nat_mul]; norm_num
        exact (Real.exp_le_exp.mpr (by norm_num : (12 : ℝ) ≤ 18)).trans hY_exp18
      exact (Real.exp_le_exp.mpr (by norm_num : (4 : ℝ) ≤ 6)).trans (h6.trans hq_ge_sqrt)
    have hfl_eq : ⌊(Y : ℝ) / (p₁ : ℝ)⌋₊ = Y / p₁ := by
      have hlt : Y < (Y / p₁ + 1) * p₁ := by
        have := Nat.lt_div_mul_add hp₁.2.pos (a := Y); linarith
      rw [Nat.floor_eq_iff (by positivity)]
      exact ⟨(le_div_iff₀ hp₁_pos).mpr (by exact_mod_cast Nat.div_mul_le_self Y p₁),
        (div_lt_iff₀ hp₁_pos).mpr (by exact_mod_cast hlt)⟩
    have hbd := hpi_bd ((Y : ℝ) / (p₁ : ℝ)) hq_exp4
    rw [hfl_eq] at hbd
    have hlog_ge : Real.log (Y : ℝ) / 2 ≤ Real.log ((Y : ℝ) / (p₁ : ℝ)) := by
      rw [← Real.log_sqrt hY_pos.le]; exact Real.log_le_log (by positivity) hq_ge_sqrt
    refine hbd.trans ?_
    rw [show 2 * Cp' * (Y : ℝ) / Real.log (Y : ℝ) * (1 / (p₁ : ℝ)) =
        Cp' * ((Y : ℝ) / (p₁ : ℝ)) / (Real.log (Y : ℝ) / 2) by field_simp]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_ge
  have hprime_recip : ∑ p₁ ∈ (Ioc L U).filter Nat.Prime, (1 : ℝ) / (p₁ : ℝ) ≤ 9 * Cp' := by
    let bseq : ℕ → ℝ := fun k => if k.Prime then 1 else 0
    have hrew : ∑ p₁ ∈ (Ioc L U).filter Nat.Prime, (1 : ℝ) / (p₁ : ℝ) =
        ∑ k ∈ Ioc L U, bseq k * (1 / (k : ℝ)) := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro k _; dsimp only [bseq]; split_ifs <;> simp
    rw [hrew, abel_Ioc_from_real bseq (fun k => 1 / (k : ℝ)) hL_le_U]
    have hpart_le : ∀ k : ℕ, L ≤ k → k ≤ U →
        (∑ i ∈ Ioc L k, bseq i) ≤ Cp' * (k : ℝ) / Real.log (k : ℝ) := by
      intro k hLk _
      have hsub : (∑ i ∈ Ioc L k, bseq i) ≤ (((Ioc 1 k).filter Nat.Prime).card : ℝ) := by
        dsimp only [bseq]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast Finset.card_le_card (fun p hp => by
          simp only [mem_filter, mem_Ioc] at hp ⊢; exact ⟨⟨hp.2.one_lt, hp.1.2⟩, hp.2⟩)
      have hbd := hpi_bd (k : ℝ) (hL_ge_exp4.trans (Nat.cast_le.mpr hLk))
      rw [Nat.floor_natCast] at hbd; exact hsub.trans hbd
    have hU_term : (∑ i ∈ Ioc L U, bseq i) * (1 / (U : ℝ)) ≤ Cp' := by
      have hU_exp4 : Real.exp 4 ≤ (U : ℝ) := hL_ge_exp4.trans (Nat.cast_le.mpr hL_le_U)
      have hU_pos : (0 : ℝ) < U := (Real.exp_pos 4).trans_le hU_exp4
      have hlogU : 1 ≤ Real.log (U : ℝ) := by
        linarith [(Real.le_log_iff_exp_le hU_pos).mpr hU_exp4]
      calc (∑ i ∈ Ioc L U, bseq i) * (1 / (U : ℝ))
          ≤ (Cp' * (U : ℝ) / Real.log (U : ℝ)) * (1 / (U : ℝ)) :=
            mul_le_mul_of_nonneg_right (hpart_le U hL_le_U le_rfl) (by positivity)
        _ = Cp' / Real.log (U : ℝ) := by field_simp
        _ ≤ Cp' := div_le_self hCp'.le hlogU
    have hmid_term : -(∑ k ∈ Ico L U, (∑ i ∈ Ioc L k, bseq i) *
        (1 / ((k + 1 : ℕ) : ℝ) - 1 / (k : ℝ))) ≤ 8 * Cp' := by
      rw [← Finset.sum_neg_distrib]
      have hterm : ∀ k ∈ Ico L U,
          -((∑ i ∈ Ioc L k, bseq i) * (1 / ((k + 1 : ℕ) : ℝ) - 1 / (k : ℝ))) ≤
            (4 * Cp' / Real.log (Y : ℝ)) * (1 / (k : ℝ)) := by
        intro k hk
        simp only [mem_Ico] at hk
        have hk_pos : (0 : ℝ) < k := (Real.exp_pos 4).trans_le (hL_ge_exp4.trans (Nat.cast_le.mpr hk.1))
        have hdiff : -(1 / ((k + 1 : ℕ) : ℝ) - 1 / (k : ℝ)) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
          push_cast; field_simp; ring
        rw [show -((∑ i ∈ Ioc L k, bseq i) * (1 / ((k + 1 : ℕ) : ℝ) - 1 / (k : ℝ))) =
            (∑ i ∈ Ioc L k, bseq i) * (-(1 / ((k + 1 : ℕ) : ℝ) - 1 / (k : ℝ))) by ring, hdiff]
        have hlogk : Real.log (Y : ℝ) / 4 ≤ Real.log (k : ℝ) := by
          have hk_ge_y13 : (Y : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (k : ℝ) := by
            have := hL_ge_exp4.trans (Nat.cast_le.mpr hk.1)
            have hfl := Nat.lt_floor_add_one ((Y : ℝ) ^ (1 / 3 : ℝ))
            have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by linarith [Real.add_one_le_exp (4 : ℝ)]
            linarith [show (L : ℝ) ≤ k by exact_mod_cast hk.1]
          have h1 : Real.log (Y : ℝ) / 3 - Real.log 2 ≤ Real.log (k : ℝ) := by
            calc Real.log (Y : ℝ) / 3 - Real.log 2 = Real.log ((Y : ℝ) ^ (1 / 3 : ℝ) / 2) := by
                  rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hY_pos]; ring
              _ ≤ Real.log (k : ℝ) := Real.log_le_log (by positivity) hk_ge_y13
          linarith [Real.log_two_lt_d9]
        have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
        calc (∑ i ∈ Ioc L k, bseq i) * (1 / ((k : ℝ) * ((k : ℝ) + 1)))
            ≤ (Cp' * (k : ℝ) / Real.log (k : ℝ)) * (1 / ((k : ℝ) * ((k : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_right (hpart_le k hk.1 hk.2.le) (by positivity)
          _ = Cp' / (Real.log (k : ℝ) * ((k : ℝ) + 1)) := by field_simp
          _ ≤ Cp' / ((Real.log (Y : ℝ) / 4) * (k : ℝ)) :=
              div_le_div_of_nonneg_left hCp'.le (by positivity)
                (mul_le_mul hlogk (by linarith) hk_pos.le hlogk_pos.le)
          _ = (4 * Cp' / Real.log (Y : ℝ)) * (1 / (k : ℝ)) := by field_simp
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      have hharm : ∑ k ∈ Ico L U, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (Y : ℝ) := by
        have hsub : Ico L U ⊆ Icc 1 U := fun k hk => by
          simp only [mem_Ico, mem_Icc] at hk ⊢; omega
        have h1 : ∑ k ∈ Ico L U, (1 : ℝ) / (k : ℝ) ≤ ∑ k ∈ Icc 1 U, (k : ℝ)⁻¹ := by
          simp_rw [one_div]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        have h2 := sum_inv_le_one_add_log (x := (U : ℝ))
          (by exact_mod_cast (hL_pos_nat.trans hL_le_U))
        rw [Nat.floor_natCast] at h2
        have h3 : Real.log (U : ℝ) ≤ Real.log (Y : ℝ) := by
          apply Real.log_le_log (by exact_mod_cast (hL_pos_nat.trans hL_le_U))
          have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by linarith [Real.add_one_le_exp (18 : ℝ)]
          have hsq : Real.sqrt (Y : ℝ) ≤ (Y : ℝ) := by
            have := Real.sqrt_le_sqrt (show (Y : ℝ) ≤ (Y : ℝ) ^ 2 by nlinarith)
            simpa [Real.sqrt_sq hY_pos.le] using this
          exact (Nat.floor_le (Real.sqrt_nonneg _)).trans hsq
        linarith
      calc (4 * Cp' / Real.log (Y : ℝ)) * ∑ k ∈ Ico L U, (1 : ℝ) / (k : ℝ)
          ≤ (4 * Cp' / Real.log (Y : ℝ)) * (2 * Real.log (Y : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 8 * Cp' := by field_simp; ring
    linarith
  have hD_bd : (((Ioc c d).filter (isD Y)).card : ℝ) ≤
      18 * Cp' ^ 2 * (Y : ℝ) / Real.log (Y : ℝ) := by
    have hc_real : (((Ioc c d).filter (isD Y)).card : ℝ) ≤
        ∑ p₁ ∈ (Ioc L U).filter Nat.Prime, (((Ioc 1 (Y / p₁)).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast isD_card_le (Y := Y) (c := c) (d := d) hd
    refine hc_real.trans ((Finset.sum_le_sum hinner).trans ?_)
    rw [← Finset.mul_sum]
    calc 2 * Cp' * (Y : ℝ) / Real.log (Y : ℝ) *
          ∑ p₁ ∈ (Ioc L U).filter Nat.Prime, (1 : ℝ) / (p₁ : ℝ)
        ≤ 2 * Cp' * (Y : ℝ) / Real.log (Y : ℝ) * (9 * Cp') :=
          mul_le_mul_of_nonneg_left hprime_recip (by positivity)
      _ = 18 * Cp' ^ 2 * (Y : ℝ) / Real.log (Y : ℝ) := by ring
  refine hsq_le.trans ?_
  calc (1 + 1 / kappa) ^ 2 * (((Ioc c d).filter (isD Y)).card : ℝ)
      ≤ (1 + 1 / kappa) ^ 2 * (18 * Cp' ^ 2 * (Y : ℝ) / Real.log (Y : ℝ)) :=
        mul_le_mul_of_nonneg_left hD_bd (by positivity)
    _ = (1 + 1 / kappa) ^ 2 * (18 * Cp' ^ 2) * (Y : ℝ) / Real.log (Y : ℝ) := by ring

noncomputable def wSub (Y m : ℕ) : ℝ :=
  (∑ p ∈ (Ioc ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ m).filter (fun p => p.Prime ∧ p ^ 2 < m),
    (1 : ℝ) / ((p : ℝ) * Real.log ((m : ℝ) / (p : ℝ)))) -
  (∑ p ∈ (Ioc ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ m).filter (fun p => p.Prime ∧ p ^ 5 ≤ Y ^ 2 ∧ p ^ 2 < m),
    (1 : ℝ) / ((p : ℝ) * Real.log ((m : ℝ) / (p : ℝ)))) / kappa

noncomputable def vF (Y c d : ℕ) (β : ℝ) : ℂ :=
  ∑ m ∈ Ioc c d, (wSub Y m : ℂ) * eAdd (β * (m : ℝ))

private lemma hasDerivAt_log_ratio (m : ℕ) (hm : 2 ≤ m) {u : ℝ} (hu1 : 1 < u) (hum : u < (m : ℝ)) :
    HasDerivAt (fun t : ℝ => (Real.log (m : ℝ))⁻¹ *
        Real.log (Real.log t / (Real.log (m : ℝ) - Real.log t)))
      ((u * Real.log u * Real.log ((m : ℝ) / u))⁻¹) u := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hu_pos : 0 < u := by linarith
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hlogu_pos : 0 < Real.log u := Real.log_pos hu1
  have hdiff_pos : 0 < Real.log (m : ℝ) - Real.log u := sub_pos.mpr (Real.log_lt_log hu_pos hum)
  have h1 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu_pos.ne'
  have h2 : HasDerivAt (fun t : ℝ => Real.log (m : ℝ) - Real.log t) (-u⁻¹) u := by
    have := (hasDerivAt_const u (Real.log (m : ℝ))).sub h1
    rwa [zero_sub] at this
  have h3 := h1.div h2 hdiff_pos.ne'
  have h4 := (h3.log (div_pos hlogu_pos hdiff_pos).ne').const_mul (Real.log (m : ℝ))⁻¹
  convert h4 using 1
  simp only [Pi.div_apply]
  rw [Real.log_div hm_pos.ne' hu_pos.ne']
  field_simp [hu_pos.ne', hlogm_pos.ne', hlogu_pos.ne', hdiff_pos.ne']
  ring

private lemma abs_log_ratio_sub_le {s s₀ : ℝ}
    (hs : s ∈ Set.Icc (1 / 4 : ℝ) (3 / 5)) (hs₀ : s₀ ∈ Set.Icc (1 / 4 : ℝ) (3 / 5)) :
    |Real.log (s / (1 - s)) - Real.log (s₀ / (1 - s₀))| ≤ 6 * |s - s₀| := by
  let f : ℝ → ℝ := fun t => Real.log (t / (1 - t))
  have hderiv : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 5), HasDerivAt f (1 / (t * (1 - t))) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have h1t_pos : 0 < 1 - t := by linarith [ht.2]
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      have := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      rwa [zero_sub] at this
    have hdiv := (hasDerivAt_id t).div hsub h1t_pos.ne'
    have hlog := hdiv.log (div_pos ht_pos h1t_pos).ne'
    have hlog' : HasDerivAt f
        ((1 * (1 - t) - t * -1) / (1 - t) ^ 2 / (t / (1 - t))) t := by
      simpa only [f, Pi.div_apply, id_eq] using hlog
    convert hlog' using 1
    field_simp [ht_pos.ne', h1t_pos.ne']
    ring
  have hbound : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 5), ‖deriv f t‖ ≤ 6 := by
    intro t ht
    rw [(hderiv t ht).deriv, Real.norm_eq_abs, abs_of_pos (by
      have : 0 < t := by linarith [ht.1]
      have : 0 < 1 - t := by linarith [ht.2]
      positivity)]
    rw [div_le_iff₀ (by
      have : 0 < t := by linarith [ht.1]
      have : 0 < 1 - t := by linarith [ht.2]
      positivity)]
    nlinarith [ht.1, ht.2]
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun t ht => (hderiv t ht).differentiableAt) hbound
    (convex_Icc (1 / 4 : ℝ) (3 / 5)) hs₀ hs
  simpa [Real.norm_eq_abs, f] using hmv

private lemma sum_right_sub_integral_le {L U : ℕ} {B : ℝ} {φ : ℝ → ℝ}
    (hL2 : 2 ≤ L) (hLU : L ≤ U) (hB : 0 ≤ B)
    (hφ_diff : ∀ u ∈ Set.Icc (L : ℝ) (U : ℝ), DifferentiableAt ℝ φ u)
    (hφ_deriv_bd : ∀ u ∈ Set.Icc (L : ℝ) (U : ℝ), ‖deriv φ u‖ ≤ B / u ^ 2) :
    |(∑ k ∈ Ico L U, φ ((k + 1 : ℕ) : ℝ)) - ∫ u in (L : ℝ)..(U : ℝ), φ u| ≤ B := by
  have hφ_cont : ContinuousOn φ (Set.Icc (L : ℝ) (U : ℝ)) :=
    fun u hu => (hφ_diff u hu).continuousAt.continuousWithinAt
  have hint_sum_aux : ∀ n : ℕ, L ≤ n → n ≤ U →
      (∫ u in (L : ℝ)..(n : ℝ), φ u) =
        ∑ k ∈ Ico L n, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), φ u := by
    intro n hLn
    induction n, hLn using Nat.le_induction with
    | base => intro _; simp
    | succ n hLn ih =>
      intro hnU
      have h1 : IntervalIntegrable φ MeasureTheory.volume (L : ℝ) (n : ℝ) :=
        (hφ_cont.mono (Set.Icc_subset_Icc le_rfl
          (Nat.cast_le.mpr (le_trans (Nat.le_succ n) hnU)))).intervalIntegrable_of_Icc
          (Nat.cast_le.mpr hLn)
      have h2 : IntervalIntegrable φ MeasureTheory.volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
        (hφ_cont.mono (Set.Icc_subset_Icc (Nat.cast_le.mpr hLn)
          (Nat.cast_le.mpr hnU))).intervalIntegrable_of_Icc (by push_cast; linarith)
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
        Finset.sum_Ico_succ_top hLn, ← ih (Nat.le_of_succ_le hnU)]
  rw [hint_sum_aux U hLU le_rfl, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hcell : ∀ k ∈ Ico L U,
      |φ ((k + 1 : ℕ) : ℝ) - ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), φ u| ≤
        2 * B * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
    intro k hk
    simp only [mem_Ico] at hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hkU1 : ((k + 1 : ℕ) : ℝ) ≤ (U : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hk.2)
    have hLk_r : (L : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk.1
    have hsub_int : IntervalIntegrable φ MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
      (hφ_cont.mono (Set.Icc_subset_Icc hLk_r hkU1)).intervalIntegrable_of_Icc
        (by push_cast; linarith)
    have hc_eq : φ ((k + 1 : ℕ) : ℝ) =
        ∫ _u in (k : ℝ)..((k + 1 : ℕ) : ℝ), φ ((k + 1 : ℕ) : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
    rw [hc_eq, ← intervalIntegral.integral_sub intervalIntegrable_const hsub_int]
    have hbd_u : ∀ u ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        ‖φ ((k + 1 : ℕ) : ℝ) - φ u‖ ≤ B / (k : ℝ) ^ 2 := by
      intro u hu
      have hseg : ∀ v ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
          ‖deriv φ v‖ ≤ B / (k : ℝ) ^ 2 := by
        intro v hv
        have hv_mem : v ∈ Set.Icc (L : ℝ) (U : ℝ) := ⟨hLk_r.trans hv.1, hv.2.trans hkU1⟩
        exact (hφ_deriv_bd v hv_mem).trans
          (div_le_div_of_nonneg_left hB (sq_pos_of_pos hk_pos) (pow_le_pow_left₀ hk_pos.le hv.1 2))
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
        (fun v (hv : v ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) =>
          hφ_diff v ⟨hLk_r.trans hv.1, hv.2.trans hkU1⟩)
        hseg (convex_Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) hu ⟨by push_cast; linarith, le_rfl⟩
      have hlen : ‖((k + 1 : ℕ) : ℝ) - u‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.2)]; push_cast; linarith [hu.1]
      exact hmv.trans ((mul_le_mul_of_nonneg_left hlen (div_nonneg hB (sq_nonneg _))).trans_eq (mul_one _))
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (k : ℝ)) (b := ((k + 1 : ℕ) : ℝ)) (C := B / (k : ℝ) ^ 2)
      (fun u hu => hbd_u u (by rw [Set.uIoc_of_le (by push_cast; linarith)] at hu; exact ⟨hu.1.le, hu.2⟩))
    rw [Real.norm_eq_abs, show |((k + 1 : ℕ) : ℝ) - (k : ℝ)| = 1 by push_cast; norm_num, mul_one] at hint_bd
    have htel : 1 / (k : ℝ) ^ 2 ≤ 2 * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
      push_cast
      have he : 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
        field_simp; ring
      rw [he, mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hk_pos) (by positivity)]
      nlinarith [hk1]
    refine hint_bd.trans ?_
    calc B / (k : ℝ) ^ 2 = B * (1 / (k : ℝ) ^ 2) := by ring
      _ ≤ B * (2 * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left htel hB
      _ = 2 * B * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by ring
  refine (Finset.sum_le_sum hcell).trans ?_
  rw [← Finset.mul_sum]
  have htel_sum_aux : ∀ n : ℕ, L ≤ n →
      ∑ k ∈ Ico L n, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
        1 / (L : ℝ) - 1 / (n : ℝ) := by
    intro n hLn
    induction n, hLn using Nat.le_induction with
    | base => simp
    | succ n hLn ih => rw [Finset.sum_Ico_succ_top hLn, ih]; ring
  rw [htel_sum_aux U hLU]
  have hL_ge2 : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hsub_le : 1 / (L : ℝ) - 1 / (U : ℝ) ≤ 1 / 2 := by
    have h0 : 0 ≤ 1 / (U : ℝ) := by positivity
    have h1 : 1 / (L : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hL_ge2
    linarith
  exact (mul_le_mul_of_nonneg_left hsub_le (by positivity)).trans_eq (by ring)

private lemma integral_inv_mul_log_mul_log {m L U : ℕ}
    (hm2 : 2 ≤ m) (hL2 : 2 ≤ L) (hLU : L ≤ U) (hU_sq : (U : ℝ) ^ 2 ≤ (m : ℝ))
    (hcont : ContinuousOn (fun u : ℝ => (u * Real.log u * Real.log ((m : ℝ) / u))⁻¹)
      (Set.Icc (L : ℝ) (U : ℝ))) :
    (∫ u in (L : ℝ)..(U : ℝ), (u * Real.log u * Real.log ((m : ℝ) / u))⁻¹) =
      (Real.log (m : ℝ))⁻¹ *
        (Real.log (Real.log (U : ℝ) / (Real.log (m : ℝ) - Real.log (U : ℝ))) -
         Real.log (Real.log (L : ℝ) / (Real.log (m : ℝ) - Real.log (L : ℝ)))) := by
  have hLU_r : (L : ℝ) ≤ (U : ℝ) := Nat.cast_le.mpr hLU
  have hUr : (2 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (hL2.trans hLU)
  have hU_lt_m : (U : ℝ) < (m : ℝ) := by
    have : (U : ℝ) < (U : ℝ) ^ 2 := by nlinarith
    exact this.trans_le hU_sq
  have hF_deriv : ∀ u ∈ Set.uIcc (L : ℝ) (U : ℝ),
      HasDerivAt (fun t : ℝ => (Real.log (m : ℝ))⁻¹ *
        Real.log (Real.log t / (Real.log (m : ℝ) - Real.log t)))
        ((u * Real.log u * Real.log ((m : ℝ) / u))⁻¹) u := by
    intro u hu
    rw [Set.uIcc_of_le hLU_r] at hu
    have hu1 : 1 < u := lt_of_lt_of_le (by exact_mod_cast (show 1 < L by omega)) hu.1
    exact hasDerivAt_log_ratio m hm2 hu1 (hu.2.trans_lt hU_lt_m)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont.intervalIntegrable_of_Icc hLU_r)]
  ring

private lemma abs_prime_inv_log_sub_integral {Y m L U : ℕ}
    (hsw_err : ∀ t : ℝ, (L : ℝ) ≤ t → t ≤ (U : ℝ) →
      |piAP t 1 0 - logIntegral t| ≤ t / (Real.log (Y : ℝ)) ^ 2)
    (hlog_sq_le_L : 4 * (Real.log (Y : ℝ)) ^ 2 ≤ (L : ℝ))
    (hY_pos : 0 < (Y : ℝ)) (hlogY : 12 ≤ Real.log (Y : ℝ))
    (hm_lo : (Y : ℝ) / 4 ≤ (m : ℝ)) (hm_hi : (m : ℝ) ≤ (Y : ℝ))
    (hL_lo : (Y : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (L : ℝ)) (hL2 : 2 ≤ L)
    (hLU : L ≤ U) (hU_sq : (U : ℝ) ^ 2 ≤ (m : ℝ)) :
    |(∑ p ∈ (Ioc L U).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * Real.log ((m : ℝ) / (p : ℝ)))) -
      (Real.log (m : ℝ))⁻¹ *
        (Real.log (Real.log (U : ℝ) / (Real.log (m : ℝ) - Real.log (U : ℝ))) -
         Real.log (Real.log (L : ℝ) / (Real.log (m : ℝ) - Real.log (L : ℝ))))| ≤
      700 / (Real.log (Y : ℝ)) ^ 2 := by
  have hm2 : 2 ≤ m := by
    have hUr : (2 : ℝ) ≤ U := by exact_mod_cast (hL2.trans hLU)
    exact_mod_cast (by nlinarith : (2 : ℝ) ≤ m)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  have hlogm_ge : Real.log (Y : ℝ) / 2 ≤ Real.log (m : ℝ) := by
    have h4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
    have h1 : Real.log (Y : ℝ) - Real.log 4 ≤ Real.log (m : ℝ) := by
      rw [← Real.log_div hY_pos.ne' (by norm_num)]; exact Real.log_le_log (by positivity) hm_lo
    linarith
  have hlog_mp_lo : ∀ t : ℝ, (L : ℝ) ≤ t → t ≤ (U : ℝ) →
      Real.log (Y : ℝ) / 4 ≤ Real.log ((m : ℝ) / t) := by
    intro t htL htU
    have ht_pos : 0 < t := lt_of_lt_of_le (by exact_mod_cast (show 0 < L by omega)) htL
    have ht_sqrt : t ≤ Real.sqrt (m : ℝ) :=
      htU.trans ((Real.le_sqrt (Nat.cast_nonneg U) hm_pos.le).mpr hU_sq)
    have hsq : Real.sqrt (m : ℝ) ≤ (m : ℝ) / t := by
      rw [le_div_iff₀ ht_pos]
      exact (mul_le_mul_of_nonneg_left ht_sqrt (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hm_pos.le)
    calc Real.log (Y : ℝ) / 4 ≤ Real.log (m : ℝ) / 2 := by linarith
      _ = Real.log (Real.sqrt (m : ℝ)) := (Real.log_sqrt hm_pos.le).symm
      _ ≤ Real.log ((m : ℝ) / t) := Real.log_le_log (by positivity) hsq
  have hlogt_lo : ∀ t : ℝ, (L : ℝ) ≤ t → Real.log (Y : ℝ) / 4 ≤ Real.log t := by
    intro t htL
    have h1 : Real.log (Y : ℝ) / 3 - Real.log 2 ≤ Real.log t := by
      calc Real.log (Y : ℝ) / 3 - Real.log 2 = Real.log ((Y : ℝ) ^ (1 / 3 : ℝ) / 2) := by
            rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hY_pos]; ring
        _ ≤ Real.log t := Real.log_le_log (by positivity) (hL_lo.trans htL)
    linarith [Real.log_two_lt_d9]
  let f : ℕ → ℝ := fun k => 1 / ((k : ℝ) * Real.log ((m : ℝ) / (k : ℝ)))
  let bseq : ℕ → ℝ := fun k => (if k.Prime then 1 else 0) - (Real.log (k : ℝ))⁻¹
  have hsum_eq : (∑ p ∈ (Ioc L U).filter Nat.Prime, f p) -
      (∑ k ∈ Ioc L U, (Real.log (k : ℝ))⁻¹ * f k) = ∑ k ∈ Ioc L U, bseq k * f k := by
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; dsimp only [bseq]; split_ifs <;> ring
  have hpart_bd : ∀ k : ℕ, L ≤ k → k ≤ U →
      |∑ i ∈ Ioc L k, bseq i| ≤ 4 * (k : ℝ) / (Real.log (Y : ℝ)) ^ 2 := by
    intro k hLk hkU
    have hrew : ∑ i ∈ Ioc L k, bseq i =
        (piAP (k : ℝ) 1 0 - piAP (L : ℝ) 1 0) - ∑ i ∈ Ioc L k, (Real.log (i : ℝ))⁻¹ := by
      dsimp only [bseq]; rw [Finset.sum_sub_distrib]; congr 1
      rw [← prime_card_Ioc_eq_piAP_sub (a := L) (b := k) (q := 1) (r := 0) hLk,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hs : (Ioc L k).filter Nat.Prime = (Ioc L k).filter (fun p => p.Prime ∧ p ≡ 0 [MOD 1]) := by
        ext p; simp [Nat.modEq_one]
      rw [hs]
    rw [hrew]
    have h1 := hsw_err (k : ℝ) (by exact_mod_cast hLk) (by exact_mod_cast hkU)
    have h2 := hsw_err (L : ℝ) le_rfl (by exact_mod_cast hLU)
    have h3 := liSum_sub_logIntegral_le hL2 hLk
    have hL_le_k : (L : ℝ) ≤ (k : ℝ) := by exact_mod_cast hLk
    have h2_le_k : (2 : ℝ) ≤ (k : ℝ) / (Real.log (Y : ℝ)) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hsplit : (piAP (k : ℝ) 1 0 - piAP (L : ℝ) 1 0) - ∑ i ∈ Ioc L k, (Real.log (i : ℝ))⁻¹ =
        ((piAP (k : ℝ) 1 0 - logIntegral (k : ℝ)) - (piAP (L : ℝ) 1 0 - logIntegral (L : ℝ))) -
        ((∑ i ∈ Ioc L k, (Real.log (i : ℝ))⁻¹) - (logIntegral (k : ℝ) - logIntegral (L : ℝ))) := by ring
    rw [hsplit]
    have htri : |((piAP (k : ℝ) 1 0 - logIntegral (k : ℝ)) -
          (piAP (L : ℝ) 1 0 - logIntegral (L : ℝ))) -
        ((∑ i ∈ Ioc L k, (Real.log (i : ℝ))⁻¹) - (logIntegral (k : ℝ) - logIntegral (L : ℝ)))| ≤
        |piAP (k : ℝ) 1 0 - logIntegral (k : ℝ)| + |piAP (L : ℝ) 1 0 - logIntegral (L : ℝ)| +
        |(∑ i ∈ Ioc L k, (Real.log (i : ℝ))⁻¹) - (logIntegral (k : ℝ) - logIntegral (L : ℝ))| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    have hL_div : (L : ℝ) / (Real.log (Y : ℝ)) ^ 2 ≤ (k : ℝ) / (Real.log (Y : ℝ)) ^ 2 := by gcongr
    have hsum_eq' : (k : ℝ) / (Real.log (Y : ℝ)) ^ 2 + (k : ℝ) / (Real.log (Y : ℝ)) ^ 2 +
        2 * ((k : ℝ) / (Real.log (Y : ℝ)) ^ 2) = 4 * (k : ℝ) / (Real.log (Y : ℝ)) ^ 2 := by ring
    linarith
  have hstep1 : |∑ k ∈ Ioc L U, bseq k * f k| ≤ 160 / (Real.log (Y : ℝ)) ^ 2 := by
    rw [abel_Ioc_from_real bseq f hLU]
    have hU_pos : (0 : ℝ) < U := by exact_mod_cast (show 0 < U by omega)
    have hU_bd : |(∑ i ∈ Ioc L U, bseq i) * f U| ≤ 16 / (Real.log (Y : ℝ)) ^ 2 := by
      rw [abs_mul]
      have hfU : |f U| ≤ 4 / ((U : ℝ) * Real.log (Y : ℝ)) := by
        dsimp only [f]
        have hl := hlog_mp_lo (U : ℝ) (by exact_mod_cast hLU) le_rfl
        have hmp_pos : 0 < Real.log ((m : ℝ) / (U : ℝ)) := by linarith
        rw [abs_of_pos (by positivity)]
        exact (one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left hl hU_pos.le)).trans_eq (by field_simp)
      calc |∑ i ∈ Ioc L U, bseq i| * |f U|
          ≤ (4 * (U : ℝ) / (Real.log (Y : ℝ)) ^ 2) * (4 / ((U : ℝ) * Real.log (Y : ℝ))) :=
            mul_le_mul (hpart_bd U hLU le_rfl) hfU (abs_nonneg _) (by positivity)
        _ = 16 / (Real.log (Y : ℝ)) ^ 3 := by field_simp; ring
        _ ≤ 16 / (Real.log (Y : ℝ)) ^ 2 := by
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have hmid_bd : |∑ k ∈ Ico L U, (∑ i ∈ Ioc L k, bseq i) * (f (k + 1) - f k)| ≤
        144 / (Real.log (Y : ℝ)) ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ k ∈ Ico L U,
          |(∑ i ∈ Ioc L k, bseq i) * (f (k + 1) - f k)| ≤
            (72 / (Real.log (Y : ℝ)) ^ 3) * (1 / (k : ℝ)) := by
        intro k hk
        simp only [mem_Ico] at hk
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        have hlk1 := hlog_mp_lo (k : ℝ) (by exact_mod_cast hk.1) (by exact_mod_cast hk.2.le)
        have hlk2 := hlog_mp_lo ((k + 1 : ℕ) : ℝ) (by exact_mod_cast (show L ≤ k + 1 by omega))
          (by exact_mod_cast hk.2)
        set A := Real.log ((m : ℝ) / (k : ℝ))
        set B := Real.log ((m : ℝ) / ((k + 1 : ℕ) : ℝ))
        have hA_pos : 0 < A := by linarith
        have hB_pos : 0 < B := by linarith
        have hAB_eq : A - B = Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
          dsimp only [A, B]; rw [← Real.log_div (by positivity) (by positivity)]; congr 1
          field_simp [hm_pos.ne', hk_pos.ne']
        have hAB_nn : 0 ≤ A - B := by
          rw [hAB_eq]; exact Real.log_nonneg (by rw [le_div_iff₀ hk_pos]; push_cast; linarith)
        have hAB_le : A - B ≤ 1 / (k : ℝ) := by
          rw [hAB_eq]
          exact (Real.log_le_sub_one_of_pos (div_pos (by positivity) hk_pos)).trans
            (by push_cast; field_simp [hk_pos.ne']; linarith)
        have hf_diff : |f (k + 1) - f k| ≤ 18 / ((k : ℝ) ^ 2 * Real.log (Y : ℝ)) := by
          dsimp only [f]
          have hsp : 1 / (((k + 1 : ℕ) : ℝ) * B) - 1 / ((k : ℝ) * A) =
              (1 / ((k : ℝ) * B) - 1 / ((k : ℝ) * A)) -
              (1 / ((k : ℝ) * B) - 1 / (((k + 1 : ℕ) : ℝ) * B)) := by ring
          rw [hsp]
          have h1 : |1 / ((k : ℝ) * B) - 1 / ((k : ℝ) * A)| ≤
              16 / ((k : ℝ) ^ 2 * (Real.log (Y : ℝ)) ^ 2) := by
            have he : 1 / ((k : ℝ) * B) - 1 / ((k : ℝ) * A) = (A - B) / ((k : ℝ) * A * B) := by
              field_simp
            rw [he, abs_of_nonneg (div_nonneg hAB_nn (by positivity))]
            calc (A - B) / ((k : ℝ) * A * B)
                ≤ (1 / (k : ℝ)) / ((k : ℝ) * (Real.log (Y : ℝ) / 4) * (Real.log (Y : ℝ) / 4)) :=
                  div_le_div₀ (by positivity) hAB_le (by positivity)
                    (mul_le_mul (mul_le_mul_of_nonneg_left hlk1 hk_pos.le) hlk2 (by positivity) (by positivity))
              _ = 16 / ((k : ℝ) ^ 2 * (Real.log (Y : ℝ)) ^ 2) := by field_simp; ring
          have h2 : |1 / ((k : ℝ) * B) - 1 / (((k + 1 : ℕ) : ℝ) * B)| ≤
              4 / ((k : ℝ) ^ 2 * Real.log (Y : ℝ)) := by
            have he : 1 / ((k : ℝ) * B) - 1 / (((k + 1 : ℕ) : ℝ) * B) =
                1 / ((k : ℝ) * ((k : ℝ) + 1) * B) := by push_cast; field_simp; ring
            rw [he, abs_of_pos (by positivity)]
            exact (one_div_le_one_div_of_le (by positivity)
              (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : (k : ℝ) ≤ k + 1) hk_pos.le)
                hlk2 (by positivity) (by positivity))).trans_eq (by field_simp)
          have h1' : 16 / ((k : ℝ) ^ 2 * (Real.log (Y : ℝ)) ^ 2) ≤
              14 / ((k : ℝ) ^ 2 * Real.log (Y : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hkL : 0 < (k : ℝ) ^ 2 * Real.log (Y : ℝ) := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hlogY hkL.le]
          have hadd' : 14 / ((k : ℝ) ^ 2 * Real.log (Y : ℝ)) + 4 / ((k : ℝ) ^ 2 * Real.log (Y : ℝ)) =
              18 / ((k : ℝ) ^ 2 * Real.log (Y : ℝ)) := by ring
          exact (abs_sub _ _).trans (by linarith)
        rw [abs_mul]
        calc |∑ i ∈ Ioc L k, bseq i| * |f (k + 1) - f k|
            ≤ (4 * (k : ℝ) / (Real.log (Y : ℝ)) ^ 2) * (18 / ((k : ℝ) ^ 2 * Real.log (Y : ℝ))) :=
              mul_le_mul (hpart_bd k hk.1 hk.2.le) hf_diff (abs_nonneg _) (by positivity)
          _ = (72 / (Real.log (Y : ℝ)) ^ 3) * (1 / (k : ℝ)) := by field_simp; ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      have hharm : ∑ k ∈ Ico L U, (1 : ℝ) / (k : ℝ) ≤ 2 * Real.log (Y : ℝ) := by
        have hsub : Ico L U ⊆ Icc 1 U := fun k hk => by simp only [mem_Ico, mem_Icc] at hk ⊢; omega
        have h1 : ∑ k ∈ Ico L U, (1 : ℝ) / (k : ℝ) ≤ ∑ k ∈ Icc 1 U, (k : ℝ)⁻¹ := by
          simp_rw [one_div]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        have h2 := sum_inv_le_one_add_log (x := (U : ℝ)) (by exact_mod_cast (show 1 ≤ U by omega))
        rw [Nat.floor_natCast] at h2
        have h3 : Real.log (U : ℝ) ≤ Real.log (Y : ℝ) := by
          apply Real.log_le_log hU_pos
          have hUr : (1 : ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
          exact (by nlinarith : (U : ℝ) ≤ m).trans hm_hi
        linarith
      calc (72 / (Real.log (Y : ℝ)) ^ 3) * ∑ k ∈ Ico L U, (1 : ℝ) / (k : ℝ)
          ≤ (72 / (Real.log (Y : ℝ)) ^ 3) * (2 * Real.log (Y : ℝ)) :=
            mul_le_mul_of_nonneg_left hharm (by positivity)
        _ = 144 / (Real.log (Y : ℝ)) ^ 2 := by field_simp; ring
    have hsum160 : 16 / (Real.log (Y : ℝ)) ^ 2 + 144 / (Real.log (Y : ℝ)) ^ 2 =
        160 / (Real.log (Y : ℝ)) ^ 2 := by ring
    exact (abs_sub _ _).trans (by linarith)
  let φ : ℝ → ℝ := fun u => (u * Real.log u * Real.log ((m : ℝ) / u))⁻¹
  have hφ_deriv : ∀ u ∈ Set.Icc (L : ℝ) (U : ℝ),
      HasDerivAt φ (-(Real.log u * Real.log ((m : ℝ) / u) +
        (Real.log ((m : ℝ) / u) - Real.log u)) /
        (u ^ 2 * (Real.log u * Real.log ((m : ℝ) / u)) ^ 2)) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le (by exact_mod_cast (show 0 < L by omega)) hu.1
    have hl1 : 0 < Real.log u := by linarith [hlogt_lo u hu.1]
    have hl2 : 0 < Real.log ((m : ℝ) / u) := by linarith [hlog_mp_lo u hu.1 hu.2]
    have hd1 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu_pos.ne'
    have hd2 : HasDerivAt (fun t : ℝ => Real.log ((m : ℝ) / t)) (-u⁻¹) u := by
      have he : (fun t : ℝ => Real.log ((m : ℝ) / t)) =ᶠ[nhds u]
          fun t : ℝ => Real.log (m : ℝ) - Real.log t := by
        filter_upwards [Ioi_mem_nhds hu_pos] with t ht
        exact Real.log_div hm_pos.ne' ht.ne'
      have hsub : HasDerivAt (fun t : ℝ => Real.log (m : ℝ) - Real.log t) (-u⁻¹) u := by
        have := (hasDerivAt_const u (Real.log (m : ℝ))).sub hd1
        rwa [zero_sub] at this
      exact hsub.congr_of_eventuallyEq he
    have h1p : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log u + u * u⁻¹) u :=
      (hasDerivAt_id u).mul hd1
    have h2p : HasDerivAt (fun t : ℝ => t * Real.log t * Real.log ((m : ℝ) / t))
        ((1 * Real.log u + u * u⁻¹) * Real.log ((m : ℝ) / u) + u * Real.log u * -u⁻¹) u :=
      h1p.mul hd2
    have hinv : HasDerivAt φ
        (-((1 * Real.log u + u * u⁻¹) * Real.log ((m : ℝ) / u) + u * Real.log u * -u⁻¹) /
          (u * Real.log u * Real.log ((m : ℝ) / u)) ^ 2) u :=
      h2p.inv (by positivity : u * Real.log u * Real.log ((m : ℝ) / u) ≠ 0)
    convert hinv using 1
    field_simp [hu_pos.ne', hl1.ne', hl2.ne']
    ring
  have hφ_deriv_bd : ∀ u ∈ Set.Icc (L : ℝ) (U : ℝ),
      ‖deriv φ u‖ ≤ 512 / (u ^ 2 * (Real.log (Y : ℝ)) ^ 2) := by
    intro u hu
    rw [(hφ_deriv u hu).deriv, Real.norm_eq_abs]
    have hu_pos : 0 < u := lt_of_lt_of_le (by exact_mod_cast (show 0 < L by omega)) hu.1
    have hl1 := hlogt_lo u hu.1
    have hl2 := hlog_mp_lo u hu.1 hu.2
    have hl1_pos : 0 < Real.log u := by linarith
    have hl2_pos : 0 < Real.log ((m : ℝ) / u) := by linarith
    have hl1_hi : Real.log u ≤ Real.log (Y : ℝ) := by
      apply Real.log_le_log hu_pos
      have hUr : (1 : ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
      exact hu.2.trans ((by nlinarith : (U : ℝ) ≤ m).trans hm_hi)
    have hl2_hi : Real.log ((m : ℝ) / u) ≤ Real.log (Y : ℝ) := by
      apply Real.log_le_log (div_pos hm_pos hu_pos)
      have hLr : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
      exact (div_le_self hm_pos.le (by linarith [hu.1])).trans hm_hi
    have hnum : |-(Real.log u * Real.log ((m : ℝ) / u) + (Real.log ((m : ℝ) / u) - Real.log u))| ≤
        2 * (Real.log (Y : ℝ)) ^ 2 := by
      rw [abs_neg]
      have h1 : |Real.log u * Real.log ((m : ℝ) / u)| ≤ (Real.log (Y : ℝ)) ^ 2 := by
        rw [abs_of_pos (mul_pos hl1_pos hl2_pos)]; nlinarith
      have h2 : |Real.log ((m : ℝ) / u) - Real.log u| ≤ Real.log (Y : ℝ) := by
        rw [abs_le]; constructor <;> linarith
      exact (abs_add_le _ _).trans (by nlinarith)
    have hden : u ^ 2 * ((Real.log (Y : ℝ)) ^ 4 / 256) ≤
        u ^ 2 * (Real.log u * Real.log ((m : ℝ) / u)) ^ 2 := by
      have hg : (Real.log (Y : ℝ)) ^ 2 / 16 ≤ Real.log u * Real.log ((m : ℝ) / u) := by nlinarith
      have hg2 : (Real.log (Y : ℝ)) ^ 4 / 256 ≤ (Real.log u * Real.log ((m : ℝ) / u)) ^ 2 := by
        nlinarith [sq_nonneg (Real.log (Y : ℝ))]
      exact mul_le_mul_of_nonneg_left hg2 (sq_nonneg u)
    rw [abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hu_pos) (sq_pos_of_pos (mul_pos hl1_pos hl2_pos)))]
    exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq (by field_simp; ring)
  have hφ_cont : ContinuousOn φ (Set.Icc (L : ℝ) (U : ℝ)) :=
    fun u hu => (hφ_deriv u hu).differentiableAt.continuousAt.continuousWithinAt
  have hstep2 : |(∑ k ∈ Ioc L U, (Real.log (k : ℝ))⁻¹ * f k) -
      ∫ u in (L : ℝ)..(U : ℝ), φ u| ≤ 512 / (Real.log (Y : ℝ)) ^ 2 := by
    have hrew : ∑ k ∈ Ioc L U, (Real.log (k : ℝ))⁻¹ * f k =
        ∑ k ∈ Ico L U, φ ((k + 1 : ℕ) : ℝ) := by
      apply Finset.sum_nbij' (fun k => k - 1) (fun k => k + 1)
      · intro k hk; simp only [mem_Ioc, mem_Ico] at hk ⊢; omega
      · intro k hk; simp only [mem_Ico, mem_Ioc] at hk ⊢; omega
      · intro k hk; simp only [mem_Ioc] at hk; omega
      · intro k _; omega
      · intro k hk
        simp only [mem_Ioc] at hk
        dsimp only [φ, f]
        have hk1 : ((k - 1 + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast (show k - 1 + 1 = k by omega)
        rw [hk1]; field_simp
    rw [hrew]
    exact sum_right_sub_integral_le hL2 hLU (by positivity)
      (fun u hu => (hφ_deriv u hu).differentiableAt)
      (fun u hu => (hφ_deriv_bd u hu).trans_eq (by ring))
  have hstep3 : (∫ u in (L : ℝ)..(U : ℝ), φ u) =
      (Real.log (m : ℝ))⁻¹ *
        (Real.log (Real.log (U : ℝ) / (Real.log (m : ℝ) - Real.log (U : ℝ))) -
         Real.log (Real.log (L : ℝ) / (Real.log (m : ℝ) - Real.log (L : ℝ)))) :=
    integral_inv_mul_log_mul_log hm2 hL2 hLU hU_sq hφ_cont
  have hdiff_eq :
      (∑ p ∈ (Ioc L U).filter Nat.Prime, f p) -
        (Real.log (m : ℝ))⁻¹ *
          (Real.log (Real.log (U : ℝ) / (Real.log (m : ℝ) - Real.log (U : ℝ))) -
           Real.log (Real.log (L : ℝ) / (Real.log (m : ℝ) - Real.log (L : ℝ)))) =
      (∑ k ∈ Ioc L U, bseq k * f k) +
      ((∑ k ∈ Ioc L U, (Real.log (k : ℝ))⁻¹ * f k) - ∫ u in (L : ℝ)..(U : ℝ), φ u) := by
    rw [← hsum_eq, hstep3]; ring
  rw [hdiff_eq]
  have h700 : 160 / (Real.log (Y : ℝ)) ^ 2 + 512 / (Real.log (Y : ℝ)) ^ 2 ≤
      700 / (Real.log (Y : ℝ)) ^ 2 := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  exact (abs_add_le _ _).trans ((add_le_add hstep1 hstep2).trans h700)

private lemma abs_log_ratio_diff_le {a b a₀ b₀ eps C : ℝ}
    (ha : a ∈ Set.Icc (1 / 4 : ℝ) (3 / 5)) (hb : b ∈ Set.Icc (1 / 4 : ℝ) (3 / 5))
    (ha₀ : a₀ ∈ Set.Icc (1 / 4 : ℝ) (3 / 5)) (hb₀ : b₀ ∈ Set.Icc (1 / 4 : ℝ) (3 / 5))
    (hea : |a - a₀| ≤ eps) (heb : |b - b₀| ≤ eps)
    (hconst : Real.log (a₀ / (1 - a₀)) - Real.log (b₀ / (1 - b₀)) = C) :
    |Real.log (a / (1 - a)) - Real.log (b / (1 - b)) - C| ≤ 12 * eps := by
  have h1 := abs_log_ratio_sub_le ha ha₀
  have h2 := abs_log_ratio_sub_le hb hb₀
  have hsp : Real.log (a / (1 - a)) - Real.log (b / (1 - b)) - C =
      (Real.log (a / (1 - a)) - Real.log (a₀ / (1 - a₀))) -
      (Real.log (b / (1 - b)) - Real.log (b₀ / (1 - b₀))) := by linarith
  rw [hsp]
  calc |(Real.log (a / (1 - a)) - Real.log (a₀ / (1 - a₀))) -
          (Real.log (b / (1 - b)) - Real.log (b₀ / (1 - b₀)))|
      ≤ |Real.log (a / (1 - a)) - Real.log (a₀ / (1 - a₀))| +
        |Real.log (b / (1 - b)) - Real.log (b₀ / (1 - b₀))| := abs_sub _ _
    _ ≤ 6 * |a - a₀| + 6 * |b - b₀| := add_le_add h1 h2
    _ ≤ 6 * eps + 6 * eps := add_le_add (mul_le_mul_of_nonneg_left hea (by norm_num))
        (mul_le_mul_of_nonneg_left heb (by norm_num))
    _ = 12 * eps := by ring

private lemma wSub_abs_le {Y m : ℕ}
    (hsw_err : ∀ t : ℝ, (Y : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ t →
      |piAP t 1 0 - logIntegral t| ≤ t / (Real.log (Y : ℝ)) ^ 2)
    (hlog_sq_le_half : 4 * (Real.log (Y : ℝ)) ^ 2 ≤ (Y : ℝ) ^ (1 / 3 : ℝ) / 2)
    (hY40 : Real.exp 40 ≤ (Y : ℝ))
    (hm_lo : (Y : ℝ) / 4 ≤ (m : ℝ)) (hm_hi : (m : ℝ) ≤ (Y : ℝ)) :
    |wSub Y m| ≤ 3200 / (Real.log (Y : ℝ)) ^ 2 := by
  have hY_pos : (0 : ℝ) < Y := (Real.exp_pos 40).trans_le hY40
  have hlogY : 40 ≤ Real.log (Y : ℝ) := (Real.le_log_iff_exp_le hY_pos).mpr hY40
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  have hm_pos : (0 : ℝ) < m := (by positivity : (0 : ℝ) < (Y : ℝ) / 4).trans_le hm_lo
  have hm_ge2 : 2 ≤ m := by
    have : (2 : ℝ) ≤ (Y : ℝ) / 4 := by linarith [Real.add_one_le_exp (40 : ℝ)]
    exact_mod_cast (this.trans hm_lo)
  let L : ℕ := ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊
  let UD : ℕ := ⌊Real.sqrt ((m - 1 : ℕ) : ℝ)⌋₊
  let UT : ℕ := ⌊(Y : ℝ) ^ (2 / 5 : ℝ)⌋₊
  have hY13_ge : Real.exp 13 ≤ (Y : ℝ) ^ (1 / 3 : ℝ) := by
    calc Real.exp 13 ≤ (Real.exp 40) ^ (1 / 3 : ℝ) := by
          rw [← Real.exp_mul]; exact Real.exp_le_exp.mpr (by norm_num)
      _ ≤ (Y : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (Real.exp_pos 40).le hY40 (by norm_num)
  have hL_lo : (Y : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (L : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((Y : ℝ) ^ (1 / 3 : ℝ))
    linarith [Real.add_one_le_exp (13 : ℝ)]
  have hL_hi : (L : ℝ) ≤ (Y : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hL2 : 2 ≤ L := by
    have : (2 : ℝ) ≤ (L : ℝ) := by linarith [Real.add_one_le_exp (13 : ℝ)]
    exact_mod_cast this
  have hUT_lo : (Y : ℝ) ^ (2 / 5 : ℝ) / 2 ≤ (UT : ℝ) := by
    have h1 : (Y : ℝ) ^ (1 / 3 : ℝ) ≤ (Y : ℝ) ^ (2 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (40 : ℝ)]) (by norm_num)
    linarith [Nat.lt_floor_add_one ((Y : ℝ) ^ (2 / 5 : ℝ)), Real.add_one_le_exp (13 : ℝ)]
  have hUT_hi : (UT : ℝ) ≤ (Y : ℝ) ^ (2 / 5 : ℝ) := Nat.floor_le (by positivity)
  have hL_le_UT : L ≤ UT := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (40 : ℝ)]) (by norm_num))
  have hUT_sq_lt : UT ^ 2 < m := by
    have h1 : (UT : ℝ) ^ 2 ≤ (Y : ℝ) ^ (4 / 5 : ℝ) := by
      calc (UT : ℝ) ^ 2 ≤ ((Y : ℝ) ^ (2 / 5 : ℝ)) ^ 2 := by gcongr
        _ = (Y : ℝ) ^ (4 / 5 : ℝ) := by
            rw [← Real.rpow_natCast ((Y : ℝ) ^ (2 / 5 : ℝ)) 2, ← Real.rpow_mul hY_pos.le]; norm_num
    have hY15 : (4 : ℝ) < (Y : ℝ) ^ (1 / 5 : ℝ) := by
      have : Real.exp 8 ≤ (Y : ℝ) ^ (1 / 5 : ℝ) := by
        calc Real.exp 8 = (Real.exp 40) ^ (1 / 5 : ℝ) := by rw [← Real.exp_mul]; norm_num
          _ ≤ (Y : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (Real.exp_pos 40).le hY40 (by norm_num)
      linarith [Real.add_one_le_exp (8 : ℝ)]
    have hmul : (Y : ℝ) ^ (4 / 5 : ℝ) * (Y : ℝ) ^ (1 / 5 : ℝ) = (Y : ℝ) := by
      rw [← Real.rpow_add hY_pos]; norm_num
    have h2 : (Y : ℝ) ^ (4 / 5 : ℝ) < (Y : ℝ) / 4 := by
      nlinarith [show 0 < (Y : ℝ) ^ (4 / 5 : ℝ) by positivity]
    exact_mod_cast (h1.trans_lt (h2.trans_le hm_lo))
  have hUT_le_UD : UT ≤ UD :=
    Nat.le_floor ((Real.le_sqrt (Nat.cast_nonneg UT) (Nat.cast_nonneg _)).mpr
      (by exact_mod_cast (show UT ^ 2 ≤ m - 1 by omega)))
  have hUD_sq_le : (UD : ℝ) ^ 2 ≤ (m : ℝ) := by
    calc (UD : ℝ) ^ 2 ≤ (Real.sqrt ((m - 1 : ℕ) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg UD) (Nat.floor_le (Real.sqrt_nonneg _)) 2
      _ = ((m - 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      _ ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
  have hD_eq : (Ioc L m).filter (fun p => p.Prime ∧ p ^ 2 < m) = (Ioc L UD).filter Nat.Prime := by
    ext p; simp only [mem_filter, mem_Ioc, UD]
    constructor
    · intro ⟨⟨hp1, _⟩, hp, hsq⟩
      exact ⟨⟨hp1, Nat.le_floor ((Real.le_sqrt (Nat.cast_nonneg p) (Nat.cast_nonneg _)).mpr
        (by exact_mod_cast (show p ^ 2 ≤ m - 1 by omega)))⟩, hp⟩
    · intro ⟨⟨hp1, hp2⟩, hp⟩
      have hsr : (p : ℝ) ^ 2 ≤ ((m - 1 : ℕ) : ℝ) :=
        (pow_le_pow_left₀ (Nat.cast_nonneg p)
          ((Nat.cast_le.mpr hp2).trans (Nat.floor_le (Real.sqrt_nonneg _))) 2).trans_eq
          (Real.sq_sqrt (Nat.cast_nonneg _))
      have hsq : p ^ 2 ≤ m - 1 := by exact_mod_cast hsr
      have hple : p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
      exact ⟨⟨hp1, by omega⟩, hp, by omega⟩
  have hT_eq : (Ioc L m).filter (fun p => p.Prime ∧ p ^ 5 ≤ Y ^ 2 ∧ p ^ 2 < m) =
      (Ioc L UT).filter Nat.Prime := by
    ext p; simp only [mem_filter, mem_Ioc, UT]
    constructor
    · intro ⟨⟨hp1, _⟩, hp, h5, _⟩
      refine ⟨⟨hp1, Nat.le_floor ?_⟩, hp⟩
      calc (p : ℝ) = ((p : ℝ) ^ 5) ^ (1 / 5 : ℝ) := by
            rw [← Real.rpow_natCast (p : ℝ) 5, ← Real.rpow_mul (Nat.cast_nonneg p)]; norm_num
        _ ≤ ((Y : ℝ) ^ 2) ^ (1 / 5 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast h5) (by norm_num)
        _ = (Y : ℝ) ^ (2 / 5 : ℝ) := by
            rw [← Real.rpow_natCast (Y : ℝ) 2, ← Real.rpow_mul hY_pos.le]; norm_num
    · intro ⟨⟨hp1, hp2⟩, hp⟩
      have h5r : (p : ℝ) ^ 5 ≤ (Y : ℝ) ^ 2 := by
        calc (p : ℝ) ^ 5 ≤ ((Y : ℝ) ^ (2 / 5 : ℝ)) ^ 5 :=
              pow_le_pow_left₀ (Nat.cast_nonneg p)
                ((Nat.cast_le.mpr hp2).trans (Nat.floor_le (by positivity))) 5
          _ = (Y : ℝ) ^ 2 := by
              rw [← Real.rpow_natCast ((Y : ℝ) ^ (2 / 5 : ℝ)) 5, ← Real.rpow_mul hY_pos.le]; norm_num
      have hsq : p ^ 2 < m := (Nat.pow_le_pow_left hp2 2).trans_lt hUT_sq_lt
      exact ⟨⟨hp1, by have := hp.one_lt.le; nlinarith⟩, hp, by exact_mod_cast h5r, hsq⟩
  have hD_ap := abs_prime_inv_log_sub_integral (Y := Y) (m := m) (L := L) (U := UD)
    (fun t htL _ => hsw_err t (hL_lo.trans htL)) (hlog_sq_le_half.trans hL_lo) hY_pos (by linarith)
    hm_lo hm_hi hL_lo hL2 (hL_le_UT.trans hUT_le_UD) hUD_sq_le
  have hT_ap := abs_prime_inv_log_sub_integral (Y := Y) (m := m) (L := L) (U := UT)
    (fun t htL _ => hsw_err t (hL_lo.trans htL)) (hlog_sq_le_half.trans hL_lo) hY_pos (by linarith)
    hm_lo hm_hi hL_lo hL2 hL_le_UT (by exact_mod_cast hUT_sq_lt.le)
  have hlogm_lo : Real.log (Y : ℝ) - 2 ≤ Real.log (m : ℝ) := by
    have h4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
    have h1 : Real.log (Y : ℝ) - Real.log 4 ≤ Real.log (m : ℝ) := by
      rw [← Real.log_div hY_pos.ne' (by norm_num)]; exact Real.log_le_log (by positivity) hm_lo
    linarith
  have hlogm_hi : Real.log (m : ℝ) ≤ Real.log (Y : ℝ) := Real.log_le_log hm_pos hm_hi
  have hlogm_pos : 0 < Real.log (m : ℝ) := by linarith
  have h2div : 2 / Real.log (Y : ℝ) ≤ 1 / 20 := by
    rw [div_le_div_iff₀ hlogY_pos (by norm_num)]; linarith
  have h2mul_ge1 : 1 ≤ 2 / Real.log (Y : ℝ) * Real.log (m : ℝ) := by
    rw [show 2 / Real.log (Y : ℝ) * Real.log (m : ℝ) = 2 * Real.log (m : ℝ) / Real.log (Y : ℝ) by ring,
      le_div_iff₀ hlogY_pos]
    linarith
  have hsL_lo : 1 / 3 - 2 / Real.log (Y : ℝ) ≤ Real.log (L : ℝ) / Real.log (m : ℝ) := by
    have hl : Real.log (Y : ℝ) / 3 - 1 ≤ Real.log (L : ℝ) := by
      have := Real.log_le_log (by positivity) hL_lo
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hY_pos] at this
      linarith [Real.log_two_lt_d9]
    rw [le_div_iff₀ hlogm_pos]; linarith
  have hsL_hi : Real.log (L : ℝ) / Real.log (m : ℝ) ≤ 1 / 3 + 2 / Real.log (Y : ℝ) := by
    have hl : Real.log (L : ℝ) ≤ Real.log (Y : ℝ) / 3 := by
      have := Real.log_le_log (by exact_mod_cast (show 0 < L by omega)) hL_hi
      rw [Real.log_rpow hY_pos] at this; linarith
    rw [div_le_iff₀ hlogm_pos]; linarith
  have hsUD_lo : 1 / 2 - 2 / Real.log (Y : ℝ) ≤ Real.log (UD : ℝ) / Real.log (m : ℝ) := by
    have hUD_lo : Real.sqrt (m : ℝ) / 2 ≤ (UD : ℝ) := by
      have hm1 : (m : ℝ) / 2 ≤ ((m - 1 : ℕ) : ℝ) := by
        have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm_ge2
        rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp; linarith
      have hsq : Real.sqrt (m : ℝ) / Real.sqrt 2 ≤ Real.sqrt ((m - 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_div hm_pos.le]; exact Real.sqrt_le_sqrt hm1
      have hs2 : Real.sqrt 2 < (3 / 2 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have he40 : (400 : ℝ) ≤ Real.exp 40 := by
        have h := Real.pow_div_factorial_le_exp (40 : ℝ) (by norm_num) 2
        norm_num at h; linarith
      have hsm : (10 : ℝ) ≤ Real.sqrt (m : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hm_pos.le]; linarith
      have hfrac : Real.sqrt (m : ℝ) / (3 / 2 : ℝ) ≤ Real.sqrt (m : ℝ) / Real.sqrt 2 :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by norm_num)) hs2.le
      have hfl : Real.sqrt ((m - 1 : ℕ) : ℝ) < (UD : ℝ) + 1 :=
        Nat.lt_floor_add_one (Real.sqrt ((m - 1 : ℕ) : ℝ))
      linarith
    have hl : Real.log (m : ℝ) / 2 - 1 ≤ Real.log (UD : ℝ) := by
      have := Real.log_le_log (by positivity) hUD_lo
      rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hm_pos.le] at this
      linarith [Real.log_two_lt_d9]
    rw [le_div_iff₀ hlogm_pos]; linarith
  have hsUD_hi : Real.log (UD : ℝ) / Real.log (m : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hlogm_pos]
    have hUD_pos : (0 : ℝ) < UD := by exact_mod_cast (show 0 < UD by omega)
    have hsub_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    have := Real.log_le_log hUD_pos
      ((Nat.floor_le (Real.sqrt_nonneg _)).trans (Real.sqrt_le_sqrt hsub_le))
    rw [Real.log_sqrt hm_pos.le] at this; linarith
  have hsUT_lo : 2 / 5 - 2 / Real.log (Y : ℝ) ≤ Real.log (UT : ℝ) / Real.log (m : ℝ) := by
    have hl : 2 * Real.log (Y : ℝ) / 5 - 1 ≤ Real.log (UT : ℝ) := by
      have := Real.log_le_log (by positivity) hUT_lo
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hY_pos] at this
      linarith [Real.log_two_lt_d9]
    rw [le_div_iff₀ hlogm_pos]; linarith
  have hsUT_hi : Real.log (UT : ℝ) / Real.log (m : ℝ) ≤ 2 / 5 + 2 / Real.log (Y : ℝ) := by
    have hl : Real.log (UT : ℝ) ≤ 2 * Real.log (Y : ℝ) / 5 := by
      have := Real.log_le_log (by exact_mod_cast (show 0 < UT by omega)) hUT_hi
      rw [Real.log_rpow hY_pos] at this; linarith
    rw [div_le_iff₀ hlogm_pos]; linarith
  have hlog_eq : ∀ u : ℝ,
      Real.log (Real.log u / (Real.log (m : ℝ) - Real.log u)) =
      Real.log ((Real.log u / Real.log (m : ℝ)) / (1 - Real.log u / Real.log (m : ℝ))) := by
    intro u; congr 1; field_simp [hlogm_pos.ne']
  have h2pos : 0 ≤ 2 / Real.log (Y : ℝ) := div_nonneg (by norm_num) hlogY_pos.le
  have hL_mem : Real.log (L : ℝ) / Real.log (m : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 5) :=
    ⟨by linarith only [hsL_lo, h2div], by linarith only [hsL_hi, h2div]⟩
  have hUD_mem : Real.log (UD : ℝ) / Real.log (m : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 5) :=
    ⟨by linarith only [hsUD_lo, h2div], by linarith only [hsUD_hi]⟩
  have hUT_mem : Real.log (UT : ℝ) / Real.log (m : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 5) :=
    ⟨by linarith only [hsUT_lo, h2div], by linarith only [hsUT_hi, h2div]⟩
  have h24_le_48 : 12 * (2 / Real.log (Y : ℝ)) ≤ 48 / Real.log (Y : ℝ) := by
    rw [show 12 * (2 / Real.log (Y : ℝ)) = 24 / Real.log (Y : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hlogY_pos.le
  have hlogD_main : |Real.log (Real.log (UD : ℝ) / (Real.log (m : ℝ) - Real.log (UD : ℝ))) -
      Real.log (Real.log (L : ℝ) / (Real.log (m : ℝ) - Real.log (L : ℝ))) - Real.log 2| ≤
      48 / Real.log (Y : ℝ) := by
    rw [hlog_eq, hlog_eq]
    have h := abs_log_ratio_diff_le hUD_mem hL_mem
      (a₀ := 1 / 2) (b₀ := 1 / 3) (eps := 2 / Real.log (Y : ℝ)) (C := Real.log 2)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (abs_le.mpr ⟨by linarith only [hsUD_lo], by linarith only [hsUD_hi, h2pos]⟩)
      (abs_le.mpr ⟨by linarith only [hsL_lo], by linarith only [hsL_hi]⟩)
      (by rw [← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num)
    exact h.trans h24_le_48
  have hlogT_main : |Real.log (Real.log (UT : ℝ) / (Real.log (m : ℝ) - Real.log (UT : ℝ))) -
      Real.log (Real.log (L : ℝ) / (Real.log (m : ℝ) - Real.log (L : ℝ))) - Real.log (4 / 3)| ≤
      48 / Real.log (Y : ℝ) := by
    rw [hlog_eq, hlog_eq]
    have h := abs_log_ratio_diff_le hUT_mem hL_mem
      (a₀ := 2 / 5) (b₀ := 1 / 3) (eps := 2 / Real.log (Y : ℝ)) (C := Real.log (4 / 3))
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (abs_le.mpr ⟨by linarith only [hsUT_lo], by linarith only [hsUT_hi]⟩)
      (abs_le.mpr ⟨by linarith only [hsL_lo], by linarith only [hsL_hi]⟩)
      (by rw [← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num)
    exact h.trans h24_le_48
  have hk_pos : 0 < kappa := kappa_pos
  have hinv_k : kappa⁻¹ ≤ 3 := by
    rw [inv_le_iff_one_le_mul₀ hk_pos]
    unfold kappa
    rw [mul_div_assoc', le_div_iff₀ (Real.log_pos (by norm_num))]
    have h1 : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)
      rw [show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.log_inv] at h; linarith
    linarith [Real.log_two_lt_d9]
  have hcancel : Real.log 2 - Real.log (4 / 3) / kappa = 0 := by
    unfold kappa
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)).ne',
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    ring
  have hlogm_inv : (Real.log (m : ℝ))⁻¹ ≤ 2 / Real.log (Y : ℝ) := by
    rw [inv_le_iff_one_le_mul₀ hlogm_pos,
      show 2 / Real.log (Y : ℝ) * Real.log (m : ℝ) = 2 * Real.log (m : ℝ) / Real.log (Y : ℝ) by ring,
      le_div_iff₀ hlogY_pos]
    linarith
  unfold wSub
  rw [hD_eq, hT_eq]
  set SD := ∑ p ∈ (Ioc L UD).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * Real.log ((m : ℝ) / (p : ℝ)))
  set ST := ∑ p ∈ (Ioc L UT).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * Real.log ((m : ℝ) / (p : ℝ)))
  set ID := Real.log (Real.log (UD : ℝ) / (Real.log (m : ℝ) - Real.log (UD : ℝ))) -
      Real.log (Real.log (L : ℝ) / (Real.log (m : ℝ) - Real.log (L : ℝ)))
  set IT := Real.log (Real.log (UT : ℝ) / (Real.log (m : ℝ) - Real.log (UT : ℝ))) -
      Real.log (Real.log (L : ℝ) / (Real.log (m : ℝ) - Real.log (L : ℝ)))
  have hsplit : SD - ST / kappa =
      ((SD - (Real.log (m : ℝ))⁻¹ * ID) - (ST - (Real.log (m : ℝ))⁻¹ * IT) / kappa) +
      (Real.log (m : ℝ))⁻¹ * ((ID - Real.log 2) - (IT - Real.log (4 / 3)) / kappa) := by
    have : (ID - Real.log 2) - (IT - Real.log (4 / 3)) / kappa =
        ID - IT / kappa - (Real.log 2 - Real.log (4 / 3) / kappa) := by ring
    rw [this, hcancel, sub_zero]; ring
  rw [hsplit]
  have hbT : |(ST - (Real.log (m : ℝ))⁻¹ * IT) / kappa| ≤ 2100 / (Real.log (Y : ℝ)) ^ 2 := by
    rw [abs_div, abs_of_pos hk_pos, div_eq_mul_inv]
    exact (mul_le_mul hT_ap hinv_k (by positivity) (by positivity)).trans_eq (by ring)
  have hbM : |(Real.log (m : ℝ))⁻¹ * ((ID - Real.log 2) - (IT - Real.log (4 / 3)) / kappa)| ≤
      384 / (Real.log (Y : ℝ)) ^ 2 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hlogm_pos)]
    have h1 : |(IT - Real.log (4 / 3)) / kappa| ≤ 144 / Real.log (Y : ℝ) := by
      rw [abs_div, abs_of_pos hk_pos, div_eq_mul_inv]
      exact (mul_le_mul hlogT_main hinv_k (by positivity) (by positivity)).trans_eq (by ring)
    have h2 : |(ID - Real.log 2) - (IT - Real.log (4 / 3)) / kappa| ≤ 192 / Real.log (Y : ℝ) :=
      (abs_sub _ _).trans (by
        have := add_le_add hlogD_main h1
        rw [show 48 / Real.log (Y : ℝ) + 144 / Real.log (Y : ℝ) = 192 / Real.log (Y : ℝ) by ring] at this
        exact this)
    exact (mul_le_mul hlogm_inv h2 (abs_nonneg _) (by positivity)).trans_eq (by field_simp; ring)
  have h12 : |SD - (Real.log (m : ℝ))⁻¹ * ID| + |(ST - (Real.log (m : ℝ))⁻¹ * IT) / kappa| +
      |(Real.log (m : ℝ))⁻¹ * ((ID - Real.log 2) - (IT - Real.log (4 / 3)) / kappa)| ≤
      3200 / (Real.log (Y : ℝ)) ^ 2 := by
    have hsum : 700 / (Real.log (Y : ℝ)) ^ 2 + 2100 / (Real.log (Y : ℝ)) ^ 2 +
        384 / (Real.log (Y : ℝ)) ^ 2 ≤ 3200 / (Real.log (Y : ℝ)) ^ 2 := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    linarith [hD_ap, hbT, hbM]
  exact (abs_add_le _ _).trans ((add_le_add_left (abs_sub _ _) _).trans h12)

theorem norm_vF_le :
    ∃ C : ℝ, 0 < C ∧ ∃ Y₀ : ℕ, 1025 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
    ∀ c d : ℕ, Y / 4 ≤ c → c ≤ d → d ≤ Y → ∀ β : ℝ,
      ‖vF Y c d β‖ ≤ C * (Y : ℝ) / (Real.log Y) ^ 2 := by
  obtain ⟨Csw, hCsw, γ, hγ, hsw⟩ := siegelWalfisz_piAP_sub_logIntegral siegelWalfisz 0 le_rfl
  obtain ⟨K, hK, hKbd⟩ := exp_neg_sqrt_mul_pow_le (γ / 2) 3 (by positivity) (by norm_num)
  obtain ⟨Kl, hKl, hKlbd⟩ := log_pow_le_rpow (1 / 6 : ℝ) 2 (by norm_num) (by norm_num)
  let Y₀ : ℕ := max 1025 (max (⌈Real.exp 40⌉₊ + 10)
    (max (⌈Real.exp (Csw * K)⌉₊ + 10) (⌈(8 * Kl) ^ (6 : ℕ)⌉₊ + 10)))
  refine ⟨3200, by norm_num, Y₀, le_max_left _ _, ?_⟩
  intro Y hY c d hc _hcd hd β
  have hY40 : Real.exp 40 ≤ (Y : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by
      have := (le_max_left _ _).trans ((le_max_right _ _).trans hY); omega))
  have hY_CK : Real.exp (Csw * K) ≤ (Y : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by
      have := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hY))
      omega))
  have hY_Kl : (8 * Kl) ^ (6 : ℕ) ≤ (Y : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by
      have := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hY))
      omega))
  have hY_pos : (0 : ℝ) < Y := (Real.exp_pos 40).trans_le hY40
  have hlogY : 40 ≤ Real.log (Y : ℝ) := (Real.le_log_iff_exp_le hY_pos).mpr hY40
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  have hsw_CK : Csw * K ≤ Real.log (Y : ℝ) := (Real.le_log_iff_exp_le hY_pos).mpr hY_CK
  have hlog_sq_le_half : 4 * (Real.log (Y : ℝ)) ^ 2 ≤ (Y : ℝ) ^ (1 / 3 : ℝ) / 2 := by
    have h1 := hKlbd (Y : ℝ) (by linarith [Real.add_one_le_exp (40 : ℝ)])
    rw [Real.rpow_two] at h1
    have h2 : 8 * Kl ≤ (Y : ℝ) ^ (1 / 6 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hY_Kl (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_natCast (8 * Kl) 6, ← Real.rpow_mul (by positivity)] at this
      norm_num at this; exact this
    have h3 : (Y : ℝ) ^ (1 / 6 : ℝ) * (Y : ℝ) ^ (1 / 6 : ℝ) = (Y : ℝ) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hY_pos]; norm_num
    nlinarith [show 0 < (Y : ℝ) ^ (1 / 6 : ℝ) by positivity]
  have hsw_err : ∀ t : ℝ, (Y : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ t →
      |piAP t 1 0 - logIntegral t| ≤ t / (Real.log (Y : ℝ)) ^ 2 := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
    have hlogt_ge : Real.log (Y : ℝ) / 4 ≤ Real.log t := by
      have := Real.log_le_log (by positivity) ht
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hY_pos] at this
      linarith [Real.log_two_lt_d9]
    have ht2 : 2 ≤ t := by
      have h1 : (2 : ℝ) ≤ Real.log t := by linarith
      exact (by linarith [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans
        ((Real.le_log_iff_exp_le ht_pos).mp h1)
    have hsw_t := hsw t 1 0 ht2 le_rfl (by simp) (by simp)
    simp only [Nat.totient_one, Nat.cast_one, div_one] at hsw_t
    have hsqrt : Real.sqrt (Real.log (Y : ℝ)) / 2 ≤ Real.sqrt (Real.log t) := by
      calc Real.sqrt (Real.log (Y : ℝ)) / 2 = Real.sqrt (Real.log (Y : ℝ) / 4) := by
            rw [Real.sqrt_div hlogY_pos.le, show Real.sqrt 4 = 2 by norm_num]
        _ ≤ Real.sqrt (Real.log t) := Real.sqrt_le_sqrt hlogt_ge
    have hexp_le : Real.exp (-γ * Real.sqrt (Real.log t)) ≤
        Real.exp (-(γ / 2) * Real.sqrt (Real.log (Y : ℝ))) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hprod_le : Real.exp (-(γ / 2) * Real.sqrt (Real.log (Y : ℝ))) *
        (Real.log (Y : ℝ)) ^ (3 : ℕ) ≤ K := by
      have h := hKbd (Y : ℝ) (by linarith [Real.add_one_le_exp (40 : ℝ)])
      rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    have hcoef : Csw * Real.exp (-(γ / 2) * Real.sqrt (Real.log (Y : ℝ))) *
        (Real.log (Y : ℝ)) ^ 2 ≤ 1 := by
      have hmul : Csw * Real.exp (-(γ / 2) * Real.sqrt (Real.log (Y : ℝ))) *
          (Real.log (Y : ℝ)) ^ 3 ≤ Csw * K := by
        have := mul_le_mul_of_nonneg_left hprod_le hCsw.le; linarith
      nlinarith
    refine hsw_t.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ Csw * t * (Real.log (Y : ℝ)) ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hcoef ht_pos.le
    linarith
  unfold vF
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m ∈ Ioc c d, ‖(wSub Y m : ℂ) * eAdd (β * (m : ℝ))‖
      = ∑ m ∈ Ioc c d, |wSub Y m| := by
        apply Finset.sum_congr rfl; intro m _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_eAdd, mul_one]
    _ ≤ ∑ _m ∈ Ioc c d, 3200 / (Real.log (Y : ℝ)) ^ 2 := by
        apply Finset.sum_le_sum; intro m hm
        simp only [mem_Ioc] at hm
        have hm_lo : (Y : ℝ) / 4 ≤ (m : ℝ) := by
          have hm_nat : (Y / 4 + 1 : ℕ) ≤ m := by omega
          have hdiv : Y ≤ (Y / 4 + 1) * 4 := by
            have := Nat.lt_div_mul_add (by decide : 0 < 4) (a := Y); omega
          have hdiv_r : (Y : ℝ) ≤ ((Y / 4 + 1 : ℕ) : ℝ) * 4 := by exact_mod_cast hdiv
          have hm_r : ((Y / 4 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_nat
          linarith
        exact wSub_abs_le hsw_err hlog_sq_le_half hY40 hm_lo (by exact_mod_cast (hm.2.trans hd))
    _ = ((Ioc c d).card : ℝ) * (3200 / (Real.log (Y : ℝ)) ^ 2) := by simp
    _ ≤ (Y : ℝ) * (3200 / (Real.log (Y : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by rw [Nat.card_Ioc]; omega : (Ioc c d).card ≤ Y))
          (by positivity)
    _ = 3200 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2 := by ring

end
end Pf10
