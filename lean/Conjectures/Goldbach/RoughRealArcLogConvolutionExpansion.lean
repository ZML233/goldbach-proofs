import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.GrhPrimeAP
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev

/- The site GRH module and the verified estimates of GrhProgressionError
and CaiGrhPrimeAP supply the one-dimensional prime estimate.
One coordinate at a time is then integrated out. The polynomial recursion
keeps both endpoints. Fourier orthogonality and a bound on the number of
tuples of any given product control the tail of the geometric sum. -/

section
open Finset
noncomputable section
namespace RA
open scoped Classical
def e (t : ℝ) := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
def L (N : ℕ) := Real.log N
def B (N : ℕ) (η : ℝ) := (Icc 1 N).filter (fun p : ℕ => p.Prime ∧ (N:ℝ)^η ≤ (p:ℝ))
def h {k : ℕ} (p : Fin k → ℕ) := ∏ i, p i
def wt {k : ℕ} (N : ℕ) (j : Fin k → ℕ) (p : Fin k → ℕ) :=
  ∏ i, (Real.log (p i) / L N) ^ (1 + j i)
def grid (N : ℕ) (η : ℝ) (k : ℕ) :=
  Fintype.piFinset (fun _ : Fin k => B N η)
def A {k : ℕ} (N : ℕ) (η : ℝ) (j : Fin k → ℕ) (s : ℝ) :=
  L N * Real.exp (-(L N)*s) *
    ∑ p ∈ grid N η k, if (h p : ℝ) ≤ Real.exp (L N * s) then wt N j p else 0
def model {k : ℕ} (l η : ℝ) (j : Fin k → ℕ) (y : ℝ) :=
  let D := fun r : Fin k → ℕ => k - 1 + ∑ i, r i
  let W := fun r : Fin k → ℕ =>
    ∏ i, (((j i).descFactorial (r i) : ℝ) * η ^ (j i - r i))
  ∑ r ∈ Fintype.piFinset (fun i : Fin k => range (j i + 1)), W r *
    ((∑ s ∈ range (D r + 1),
       (y^s / (s.factorial : ℝ)) * (-(l⁻¹))^(D r - s)) -
     Real.exp (-l*y) * (-(l⁻¹))^(D r))
def Single (C : ℝ) : Prop :=
  ∀ N : ℕ, 16 ≤ N → ∀ η s : ℝ, 0 < η → η ≤ 1/2 → η ≤ s → s ≤ 1 → ∀ j : ℕ,
    |(∑ p ∈ B N η, if (p:ℝ) ≤ Real.exp (L N*s) then
      Real.log p * (Real.log p / L N)^j else 0) -
      (∫ x in η..s, L N * Real.exp (L N*x) * x^j)| ≤
      C * Real.exp (L N*s) * (N:ℝ)^(-η/3)
def tail {k : ℕ} (j : Fin (k+1) → ℕ) := fun i : Fin k => j i.succ
def T (N : ℕ) (η : ℝ) (k : ℕ) := (grid N η k).filter (fun p => h p ≤ N)
def R {k : ℕ} (N : ℕ) (η : ℝ) (j : Fin k → ℕ) (β : ℝ) :=
  ∑ p ∈ T N η k, (wt N j p : ℂ) * e ((h p:ℝ)*β)
def P (N : ℕ) (η β : ℝ) :=
  ∑ p ∈ B N η, ((Real.log p / L N : ℝ) : ℂ) * e ((p:ℝ)*β)
def G (N : ℕ) (β : ℝ) := ∑ n ∈ Icc 1 N, e ((n:ℝ)*β)
end RA
end
end

section
open Finset
noncomputable section
namespace RA
open scoped Classical

def progression (q a X : ℕ) :=
  (range (X + 1)).filter (fun p => p.Prime ∧ p % q = a % q)

def Theta (n : ℕ) := ∑ p ∈ progression 1 1 n, Real.log p

def ThetaLaw (C : ℝ) : Prop :=
  ∀ n : ℕ, |Theta n - n| ≤ C * (n:ℝ)^((2:ℝ)/3)

lemma of_theta (h :
    ∃ C : ℝ, 0 < C ∧ ∀ q a X n : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X → n ≤ X →
      |(∑ p ∈ progression q a n, Real.log p) - (n:ℝ)/(q.totient:ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ThetaLaw C := by
  obtain ⟨C,hC,hθ⟩ := h
  refine ⟨576*C+1,by positivity,?_⟩
  intro n
  by_cases hn : 2 ≤ n
  · have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0:ℝ) < n := by linarith
    have hp := hθ 1 1 n n one_pos (by simp) hn le_rfl
    simp only [Nat.totient_one, Nat.cast_one, div_one, mul_one] at hp
    refine hp.trans ?_
    have h0 := Real.log_nonneg (show (1:ℝ) ≤ 2 * n by linarith)
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0 ((1:ℝ)/12))
    rw [Real.log_rpow hn0] at h1
    have h2' : Real.log (2 * (n:ℝ)) ≤ 24 * (n:ℝ)^((1:ℝ)/12) := by
      rw [Real.log_mul (by norm_num) hn0.ne']
      linarith [Real.log_le_log (by norm_num) h2]
    have he : Real.sqrt n * ((n:ℝ)^((1:ℝ)/12))^2 = (n:ℝ)^((2:ℝ)/3) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_add hn0]
      norm_num
    calc
      _ ≤ C * Real.sqrt n * (24 * (n:ℝ)^((1:ℝ)/12))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h2' _) (by positivity)
      _ = 576*C * (n:ℝ)^((2:ℝ)/3) := by rw [← he]; ring
      _ ≤ _ := by gcongr; linarith
  · have ht : Theta n = 0 := by
      apply sum_eq_zero
      intro p hp
      obtain ⟨hp, hp', _⟩ := mem_filter.mp hp
      have := mem_range.mp hp
      have := hp'.two_le
      omega
    have hl : n ≤ 1 := by omega
    rw [ht]
    interval_cases n
    · norm_num
    · norm_num; linarith

end RA
end
end

section
open Finset
noncomputable section
namespace RA
open scoped Classical

lemma prime_slice {N n : ℕ} (η : ℝ) (hn : n ≤ N) (hN : 16 ≤ N) :
    (∑ p ∈ B N η, if p ≤ n then Real.log p else 0) =
      Theta n - Theta (min n (⌈(N:ℝ)^η⌉₊ - 1)) := by
  let d := min n (⌈(N:ℝ)^η⌉₊ - 1)
  have hd : d ≤ n := min_le_left _ _
  have hk : 0 < ⌈(N:ℝ)^η⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have he : (B N η).filter (fun p => p ≤ n) = progression 1 1 n \ progression 1 1 d := by
    ext p
    simp only [mem_filter, B, mem_Icc, ← Nat.ceil_le, mem_sdiff, progression, mem_range,
      Nat.mod_one, and_true, d]
    by_cases hp : p.Prime
    · have := hp.pos
      simp only [hp, true_and, and_true]
      omega
    · simp [hp]
  have hs : progression 1 1 d ⊆ progression 1 1 n :=
    filter_subset_filter _ (range_mono (Nat.add_le_add_right hd 1))
  rw [← sum_filter, he, sum_sdiff_eq_sub hs]
  rfl

lemma small_cutoff {N : ℕ} (η : ℝ) (hN : 16 ≤ N) :
    ((⌈(N:ℝ)^η⌉₊ - 1 : ℕ):ℝ) < (N:ℝ)^η ∧
      (N:ℝ)^η ≤ ((⌈(N:ℝ)^η⌉₊ - 1 : ℕ):ℝ) + 1 := by
  have hk : 0 < ⌈(N:ℝ)^η⌉₊ := Nat.ceil_pos.mpr (by positivity)
  rw [Nat.cast_sub (show 1 ≤ ⌈(N:ℝ)^η⌉₊ from hk), Nat.cast_one]
  constructor
  · linarith [Nat.ceil_lt_add_one (show (0:ℝ) ≤ (N:ℝ)^η from by positivity)]
  · linarith [Nat.le_ceil ((N:ℝ)^η)]

def pre (N : ℕ) (η t : ℝ) :=
  ∑ p ∈ B N η, if (p:ℝ) ≤ Real.exp (L N*t) then Real.log p else 0

def area (N : ℕ) (η t : ℝ) := Real.exp (L N*t) - Real.exp (L N*η)

lemma pre_err {C : ℝ} (hc : 0 < C) (hθ : ThetaLaw C) {N : ℕ} (hN : 16 ≤ N)
    {η t s : ℝ} (hη : 0 < η) (ht : η ≤ t) (hts : t ≤ s) (hs : s ≤ 1) :
    |pre N η t - area N η t| ≤
      2*(C+1) * Real.exp (L N*s) * (N:ℝ)^(-η/3) := by
  have hn : (16:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hn0 : (0:ℝ) < N := by linarith
  have hl : 0 < L N := Real.log_pos (by linarith)
  let X := Real.exp (L N*s)
  let Y := Real.exp (L N*t)
  let Z := (N:ℝ)^η
  have he : Z = Real.exp (L N*η) := Real.rpow_def_of_pos hn0 _
  have hsη := ht.trans hts
  have hX : 1 ≤ X := Real.one_le_exp (mul_nonneg hl.le (hη.le.trans hsη))
  have hY : 0 < Y := Real.exp_pos _
  have hZY : Z ≤ Y := by
    rw [he]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hl.le)
  have hYX : Y ≤ X := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hts hl.le)
  have hXN : X ≤ N := by
    simpa [X, L, Real.exp_log hn0] using
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hl.le))
  let n := ⌊Y⌋₊
  let d := ⌈Z⌉₊ - 1
  have hnY : (n:ℝ) ≤ Y := Nat.floor_le hY.le
  have hYn : Y ≤ (n:ℝ) + 1 := (Nat.lt_floor_add_one Y).le
  obtain ⟨hdZ,hZd⟩ := small_cutoff η hN
  have hdn : d ≤ n := (Nat.le_floor_iff hY.le).2 (hdZ.le.trans hZY)
  have hnN : n ≤ N := by exact_mod_cast hnY.trans (hYX.trans hXN)
  have hp : pre N η t = Theta n - Theta d := by
    unfold pre
    simp_rw [← Nat.le_floor_iff (show 0 ≤ Real.exp (L N*t) from hY.le)]
    rw [prime_slice η hnN hN, min_eq_right hdn]
  have hbound : ∀ m : ℕ, ∀ T : ℝ, (m:ℝ) ≤ T → T ≤ (m:ℝ)+1 → T ≤ X →
      |Theta m - T| ≤ (C+1) * X^((2:ℝ)/3) := by
    intro m T h₁ h₂ h₃
    have he' : |(m:ℝ) - T| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h₄ := Real.rpow_le_rpow (Nat.cast_nonneg m) (h₁.trans h₃)
      (show (0:ℝ) ≤ 2/3 by norm_num)
    rw [add_mul,one_mul]
    exact (abs_sub_le _ (m:ℝ) _).trans (add_le_add
      ((hθ m).trans (mul_le_mul_of_nonneg_left h₄ hc.le))
      (he'.trans (Real.one_le_rpow hX (by norm_num))))
  have hpay : X^((2:ℝ)/3) ≤ X * (N:ℝ)^(-η/3) := by
    unfold X
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, Real.rpow_def_of_pos hn0,
      ← Real.exp_add, Real.exp_le_exp]
    unfold L at *
    nlinarith [mul_le_mul_of_nonneg_left hsη hl.le]
  rw [hp, area, ← he, sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add (hbound n Y hnY hYn hYX)
    (hbound d Z hdZ.le hZd (hZY.trans hYX))).trans ?_)
  rw [← two_mul, ← mul_assoc, mul_assoc (2*(C+1))]
  exact mul_le_mul_of_nonneg_left hpay (by positivity)
end RA
end
end

section
open Finset MeasureTheory
noncomputable section
namespace RA
open scoped Classical

private def dp (j : ℕ) (x : ℝ) := (j:ℝ)*x^(j-1)

private lemma pow_area (j : ℕ) (a b : ℝ) :
    (∫ x in a..b, dp j x) = b^j - a^j := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_pow j x)
    (by unfold dp; exact Continuous.intervalIntegrable (by fun_prop) ..)

private lemma pow_step (j : ℕ) {a b u : ℝ} (hab : a ≤ b) (hau : a ≤ u) :
    (∫ x in a..b, if u ≤ x then dp j x else 0) =
      if u ≤ b then b^j - u^j else 0 := by
  have e : (fun x => if u ≤ x then dp j x else 0) = (Set.Ici u).indicator (dp j) := by
    ext x
    simp [Set.indicator]
  have h : Set.Icc a b ∩ Set.Ici u = Set.Icc u b := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_Icc,Set.mem_Ici]
    exact ⟨fun ⟨⟨_,h⟩,h'⟩ => ⟨h',h⟩,fun ⟨h,h'⟩ => ⟨⟨hau.trans h,h'⟩,h⟩⟩
  rw [e, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Ici, h]
  split_ifs with hub
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hub, pow_area]
  · rw [Set.Icc_eq_empty_of_lt (lt_of_not_ge hub), setIntegral_empty]

private lemma step_mono {N p : ℕ} (hl : 0 < L N) (hp : 1 ≤ p) :
    Monotone (fun x => if (p:ℝ) ≤ Real.exp (L N*x) then Real.log p else 0) := by
  intro x y hxy
  have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hl.le)
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp)
  dsimp
  split_ifs <;> linarith

private lemma pre_int {N : ℕ} (hl : 0 < L N) (η s : ℝ) (j : ℕ) :
    IntervalIntegrable (fun x => pre N η x * dp j x) volume η s := by
  apply IntervalIntegrable.mul_continuousOn
  · apply Monotone.intervalIntegrable
    intro x y hxy
    exact sum_le_sum fun p hp => step_mono hl (mem_Icc.mp (mem_filter.mp hp).1).1 hxy
  · unfold dp; fun_prop

private lemma pre_step {N p : ℕ} {η s : ℝ} (hl : 0 < L N)
    (hηs : η ≤ s) (hp : p ∈ B N η) (j : ℕ) :
    (if (p:ℝ) ≤ Real.exp (L N*s) then Real.log p * (Real.log p / L N)^j else 0) =
      (if (p:ℝ) ≤ Real.exp (L N*s) then Real.log p else 0) * s^j -
        ∫ x in η..s, (if (p:ℝ) ≤ Real.exp (L N*x) then Real.log p else 0) * dp j x := by
  obtain ⟨hp,_,hpη⟩ := mem_filter.mp hp
  obtain ⟨hp,hpN⟩ := mem_Icc.mp hp
  have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpos : (0:ℝ) < p := by positivity
  let u := Real.log p / L N
  have hu : η ≤ u := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn0 η) hpη
    rw [Real.log_rpow hn0] at h
    exact (le_div_iff₀ hl).2 h
  have he (x : ℝ) : (p:ℝ) ≤ Real.exp (L N*x) ↔ u ≤ x := by
    rw [← Real.log_le_iff_le_exp hpos, mul_comm, ← div_le_iff₀ hl]
  have hi (x : ℝ) :
      (if (p:ℝ) ≤ Real.exp (L N*x) then Real.log p else 0) * dp j x =
        Real.log p * (if u ≤ x then dp j x else 0) := by
    simp only [he x, ite_mul, mul_ite, zero_mul, mul_zero]
  simp_rw [hi]
  rw [intervalIntegral.integral_const_mul, pow_step j hηs hu]
  simp only [he s]
  split_ifs <;> (try unfold u) <;> ring

private lemma discrete_area {N : ℕ} {η s : ℝ} (hl : 0 < L N) (hηs : η ≤ s) (j : ℕ) :
    (∑ p ∈ B N η, if (p:ℝ) ≤ Real.exp (L N*s) then
      Real.log p * (Real.log p / L N)^j else 0) =
      pre N η s * s^j - ∫ x in η..s, pre N η x * dp j x := by
  unfold pre
  simp_rw [sum_mul]
  rw [intervalIntegral.integral_finsetSum, ← sum_sub_distrib]
  · exact sum_congr rfl (fun p hp => pre_step hl hηs hp j)
  · intro p hp
    exact (step_mono hl (mem_Icc.mp (mem_filter.mp hp).1).1).intervalIntegrable.mul_continuousOn
      (by unfold dp; fun_prop)

private lemma continuous_area (N : ℕ) (η s : ℝ) (j : ℕ) :
    (∫ x in η..s, L N * Real.exp (L N*x) * x^j) =
      area N η s * s^j - ∫ x in η..s, area N η x * dp j x := by
  have h : ∀ x ∈ Set.uIcc η s, HasDerivAt (area N η) (L N * Real.exp (L N*x)) x := by
    intro x _
    unfold area
    simpa [mul_comm] using (((hasDerivAt_id' x).const_mul (L N)).exp.sub_const
      (Real.exp (L N*η)))
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u' := fun x => L N * Real.exp (L N*x)) (v := fun x => x^j) (v' := dp j)
    h (fun x _ => hasDerivAt_pow j x)
    (Continuous.intervalIntegrable (by fun_prop) ..)
    (Continuous.intervalIntegrable (by unfold dp; fun_prop) ..)
  rw [show area N η η = 0 from sub_self _,zero_mul,sub_zero] at hi
  rw [hi, sub_sub_cancel]

theorem single_of_theta (h : ∃ C : ℝ, 0 < C ∧ ThetaLaw C) :
    ∃ C : ℝ, 0 < C ∧ Single C := by
  obtain ⟨C,hc,hθ⟩ := h
  refine ⟨4*(C+1),by positivity,?_⟩
  intro N hN η s hη _ hηs hs j
  have hl : 0 < L N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let E := 2*(C+1) * Real.exp (L N*s) * (N:ℝ)^(-η/3)
  have he : 0 ≤ E := by unfold E; positivity
  have hb : ∀ t ∈ Set.Icc η s, |pre N η t - area N η t| ≤ E :=
    fun _ ht => pre_err hc hθ hN hη ht.1 ht.2 hs
  have hsp : 0 ≤ s := hη.le.trans hηs
  have hs1 : s^j ≤ 1 := pow_le_one₀ hsp hs
  have hJ :
      |∫ x in η..s, (pre N η x - area N η x) * dp j x| ≤ E := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (g := fun x => E * dp j x) hηs ?_ (Continuous.intervalIntegrable
        (by unfold dp; fun_prop) ..)).trans ?_
    · filter_upwards with x hx
      have hx0 := hη.trans hx.1
      have hd : 0 ≤ dp j x := by unfold dp; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_right (hb x ⟨hx.1.le,hx.2⟩) hd
    · rw [intervalIntegral.integral_const_mul, pow_area]
      exact mul_le_of_le_one_right he ((sub_le_self _ (pow_nonneg hη.le _)).trans hs1)
  simp_rw [sub_mul] at hJ
  rw [intervalIntegral.integral_sub (pre_int hl η s j) (Continuous.intervalIntegrable
    (by unfold area dp; fun_prop) ..)] at hJ
  rw [discrete_area hl hηs, continuous_area, sub_sub_sub_comm, ← sub_mul]
  refine (abs_sub _ _).trans ((add_le_add (show _ ≤ E from ?_) hJ).trans ?_)
  · rw [abs_mul, abs_of_nonneg (pow_nonneg hsp _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hs1).trans (hb s ⟨hηs,le_rfl⟩)
  · unfold E; exact le_of_eq (by ring)
end RA
end
end

section
noncomputable section
namespace RA
open Finset
open scoped Classical

private lemma abel_id (f g : ℕ → ℂ) (T : ℕ) (hT : 1 ≤ T) :
    (∑ i ∈ Icc 1 T, f i * g i) =
      (∑ i ∈ Icc 1 T, f i) * g T -
      ∑ i ∈ Ico 1 T, (∑ n ∈ Icc 1 i, f n) * (g (i+1) - g i) := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ T ht ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega),
      sum_Ico_succ_top ht, ih]
    ring

private lemma abel_est (f g : ℕ → ℂ) (T : ℕ) (hT : 1 ≤ T) (D : ℝ)
    (hD : 0 ≤ D) (hf : ∀ i ≤ T, ‖∑ n ∈ Icc 1 i, f n‖ ≤ D) (hg : ‖g T‖ ≤ 1) :
    ‖∑ i ∈ Icc 1 T, f i * g i‖ ≤
      D * (1 + ∑ i ∈ Ico 1 T, ‖g (i+1) - g i‖) := by
  rw [abel_id f g T hT, mul_add, mul_sum]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (hf T le_rfl) hg (norm_nonneg _) hD
  · refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hf i (mem_Ico.mp hi).2.le) (norm_nonneg _)

private lemma phase_unit (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma phase_inc (h i : ℕ) (β : ℝ) :
    ‖e ((h:ℝ)*(i+1:ℕ)*β) - e ((h:ℝ)*i*β)‖ ≤ 8*h*|β| := by
  have hadd (x y : ℝ) : e (x+y) = e x * e y := by
    rw [e, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
    rfl
  rw [show (h:ℝ)*(i+1:ℕ)*β = (h:ℝ)*i*β + (h:ℝ)*β by push_cast; ring,
      hadd, ← mul_sub_one, norm_mul, phase_unit, one_mul, e, mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg Real.two_pi_pos.le, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg h), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (Nat.cast_nonneg _)) (abs_nonneg _)

private def dW (N : ℕ) (η : ℝ) (n : ℕ) : ℝ :=
  (if n ∈ B N η then Real.log n else 0) - 1

private lemma sum_dW (N i : ℕ) (η : ℝ) (hN : 16 ≤ N) (hi : i ≤ N) :
    (∑ n ∈ Icc 1 i, dW N η n) =
      Theta i - Theta (min i (⌈(N:ℝ)^η⌉₊ - 1)) - i := by
  have he : (Icc 1 i).filter (fun n => n ∈ B N η) = (B N η).filter (fun n => n ≤ i) := by
    ext n
    simp only [mem_filter, mem_Icc, B]
    tauto
  unfold dW
  rw [sum_sub_distrib, ← sum_filter, he, sum_filter, prime_slice η hi hN, sum_const,
    nsmul_eq_mul, Nat.card_Icc]
  simp

private lemma prefix_geo {C : ℝ} (hc : 0 < C) (hθ : ThetaLaw C)
    {N : ℕ} (hN : 16 ≤ N) {η : ℝ} (hη : η ≤ 1/2) (i : ℕ) (hi : i ≤ N) :
    ‖∑ n ∈ Icc 1 i, (dW N η n : ℂ)‖ ≤ (2*C+1) * (N:ℝ)^((2:ℝ)/3) := by
  let d := min i (⌈(N:ℝ)^η⌉₊ - 1)
  let U := (N:ℝ)^((2:ℝ)/3)
  have e : ∀ t : ℕ, t ≤ N → |Theta t - t| ≤ C * U := by
    intro t ht
    exact (hθ t).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast ht) (by norm_num)) hc.le)
  have hdi : d ≤ i := min_le_left _ _
  have hd : (d:ℝ) ≤ U := by
    have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    refine le_trans (Nat.cast_le.mpr (show d ≤ ⌈(N:ℝ)^η⌉₊-1 from min_le_right _ _)) ?_
    exact (small_cutoff η hN).1.le.trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
  have he : |Theta d| ≤ C*U + U := by
    have h := abs_sub_le (Theta d) (d:ℝ) 0
    rw [sub_zero,sub_zero,abs_of_nonneg (show (0:ℝ) ≤ d from Nat.cast_nonneg d)] at h
    exact h.trans (add_le_add (e d (hdi.trans hi)) hd)
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sum_dW N i η hN hi,
    sub_right_comm]
  refine (abs_sub _ _).trans ((add_le_add (e i hi) he).trans ?_)
  unfold U
  exact le_of_eq (by ring)

private lemma geo_id (N : ℕ) (η β : ℝ) (hN : 16 ≤ N) :
    (L N:ℂ)*P N η β - G N β =
      ∑ n ∈ Icc 1 N, (dW N η n:ℂ) * e ((n:ℝ)*β) := by
  have hL : (L N:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast (show 1 < N by omega))).ne'
  have he : (Icc 1 N).filter (fun n => n ∈ B N η) = B N η := by
    ext n
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  unfold G P dW
  simp_rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul,
    apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul]
  rw [sum_sub_distrib, ← sum_filter, he, mul_sum]
  refine congrArg (· - _) (sum_congr rfl (fun n _ => ?_))
  rw [Complex.ofReal_div, ← mul_assoc, mul_div_cancel₀ _ hL]

theorem geo_of_theta (h : ∃ C : ℝ, 0 < C ∧ ThetaLaw C) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 16 ≤ N → ∀ η Q β : ℝ, 0 < η → η ≤ 1/2 → 1 ≤ Q →
      Q^8 ≤ (N:ℝ) → |β| ≤ Q/N →
      ‖(L N:ℂ)*P N η β - G N β‖ ≤ C * (N:ℝ)^((2:ℝ)/3) * Q := by
  obtain ⟨C,hc,hθ⟩ := h
  refine ⟨9*(2*C+1),by positivity,?_⟩
  intro N hN η Q β _ hη hQ _ hb
  rw [geo_id N η β hN]
  have hn : (0:ℝ) < N := by positivity
  have hd : 0 ≤ (2*C+1) * (N:ℝ)^((2:ℝ)/3) := by positivity
  refine (abel_est (fun n => (dW N η n:ℂ)) (fun n => e ((n:ℝ)*β)) N (by omega)
    _ hd (prefix_geo hc hθ hN hη) (phase_unit _).le).trans ?_
  have hi (i : ℕ) : ‖e (((i+1:ℕ):ℝ)*β) - e ((i:ℝ)*β)‖ ≤ 8*|β| := by
    simpa only [Nat.cast_one,one_mul,mul_one] using phase_inc 1 i β
  have hsum := sum_le_sum (s := Ico 1 N) (fun i _ => hi i)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico] at hsum
  have hm : ((N-1:ℕ):ℝ)*(8*|β|) ≤ 8*Q := by
    calc
      _ ≤ (N:ℝ)*(8*|β|) := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
      _ = 8*(|β| * N) := by ring
      _ ≤ 8*Q := mul_le_mul_of_nonneg_left ((le_div_iff₀ hn).mp hb) (by norm_num)
  calc
    _ ≤ (2*C+1) * (N:ℝ)^((2:ℝ)/3) * (9*Q) :=
      mul_le_mul_of_nonneg_left (by linarith [hsum.trans hm]) hd
    _ = _ := by ring

end RA
end
end

section
namespace RA
theorem theta_bound : ∃ C : ℝ, 0 < C ∧ ThetaLaw C := by
  apply of_theta
  apply CaiGrhPrimeAP.grh_thetaAP_error_le_of_le
  exact Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re

theorem single_bound : ∃ C : ℝ, 0 < C ∧ Single C := single_of_theta theta_bound

theorem geo_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 16 ≤ N → ∀ η Q β : ℝ, 0 < η → η ≤ 1/2 → 1 ≤ Q →
      Q^8 ≤ (N:ℝ) → |β| ≤ Q/N →
      ‖(L N:ℂ)*P N η β - G N β‖ ≤ C * (N:ℝ)^((2:ℝ)/3) * Q :=
  geo_of_theta theta_bound

end RA
end

section
noncomputable section
namespace RA.Disc
open AnalyticNumberTheory.PrimeDistribution Finset Real

-- Apply the verified first Mertens estimate from lixiang90's
-- AnalyticNumberTheory.PrimeDistribution.Chebyshev.
lemma mer (N : ℕ) (hN : 2 ≤ N) (B : Finset ℕ) (hB : B ⊆ Nat.primesLE N) (d : ℕ) :
    (∑ p ∈ B, (log (p : ℝ) / log N)^(1+d) / (p : ℝ)) ≤ exp (mertensOneBound / log N) := by
  have hm : (1 : ℝ) < N := by exact_mod_cast hN
  have hl := Real.log_pos hm
  have he := (le_abs_self _).trans (abs_mertens_one_sub_log_le hm.le)
  rw [Nat.floor_natCast] at he
  calc
    _ ≤ ∑ p ∈ B, log (p : ℝ) / (p : ℝ) / log N := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hpN,hpr⟩ := Nat.mem_primesLE.mp (hB hp)
      have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_lt.le
      rw [div_right_comm (log (p : ℝ)) (p : ℝ)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine pow_le_of_le_one (div_nonneg (log_nonneg h1) hl.le) ?_ (by omega)
      exact (div_le_one hl).mpr (log_le_log (by linarith) (by exact_mod_cast hpN))
    _ ≤ ∑ p ∈ Nat.primesLE N, log (p : ℝ) / (p : ℝ) / log N := by
      refine sum_le_sum_of_subset_of_nonneg hB (fun p hp _ ↦ ?_)
      have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le
      exact div_nonneg (div_nonneg (log_nonneg h1) (by positivity)) hl.le
    _ ≤ mertensOneBound / log N + 1 := by
      rw [← sum_div, ← sub_le_iff_le_add, div_sub_one hl.ne']
      exact div_le_div_of_nonneg_right he hl.le
    _ ≤ _ := add_one_le_exp _

lemma positiveL {N : ℕ} (hN : 16 ≤ N) : 0 < L N :=
  log_pos (by exact_mod_cast (show 1 < N by omega))

lemma bound_wt {N k : ℕ} {η : ℝ} (hN : 16 ≤ N) (j : Fin k → ℕ) {x : Fin k → ℕ}
    (hx : x ∈ grid N η k) : 0 ≤ wt N j x := by
  refine prod_nonneg fun i _ ↦ pow_nonneg (div_nonneg (log_nonneg ?_) (positiveL hN).le) _
  exact_mod_cast (mem_Icc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1).1

lemma prime_floor {N : ℕ} {η : ℝ} (hN : 16 ≤ N) {p : ℕ} (hp : p ∈ B N η) :
    exp (L N * η) ≤ (p : ℝ) := by
  rw [L, ← Real.rpow_def_of_pos (by exact_mod_cast (show 0 < N by omega))]
  exact (mem_filter.mp hp).2.2

lemma lower_h {N k : ℕ} {η : ℝ} (hN : 16 ≤ N) {x : Fin k → ℕ}
    (hx : x ∈ grid N η k) : exp (L N * (k * η)) ≤ (h x : ℝ) := by
  rw [mul_left_comm, Real.exp_nat_mul, h, Nat.cast_prod]
  calc
    _ = ∏ _i : Fin k, exp (L N * η) := by simp
    _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le) fun i _ ↦
      prime_floor hN (Fintype.mem_piFinset.mp hx i)

lemma all_mass {N k : ℕ} (η : ℝ) (hN : 16 ≤ N) (j : Fin k → ℕ) :
    (∑ x ∈ grid N η k, wt N j x / (h x : ℝ)) ≤ exp (2 * mertensOneBound) ^ k := by
  let f (i : Fin k) (p : ℕ) := (log (p : ℝ) / log N)^(1+j i) / (p : ℝ)
  have hB : B N η ⊆ Nat.primesLE N := by
    intro p hp
    obtain ⟨hp',hpr,_⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(mem_Icc.mp hp').2, hpr⟩
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2)
    (show (2 : ℝ) ≤ N by exact_mod_cast (show 2 ≤ N by omega))
  have hl' : 1/2 ≤ log N := by linarith [Real.log_two_gt_d9]
  have h₀ (i : Fin k) (p : ℕ) (hp : p ∈ B N η) : 0 ≤ f i p := by
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    exact div_nonneg (pow_nonneg (div_nonneg (log_nonneg h1) (by linarith)) _) (Nat.cast_nonneg p)
  calc
    _ = ∏ i, ∑ p ∈ B N η, f i p := by
      rw [prod_univ_sum (fun _ : Fin k ↦ B N η) f]
      exact sum_congr rfl fun x _ ↦ by rw [wt, h, Nat.cast_prod, ← prod_div_distrib]; rfl
    _ ≤ ∏ _i : Fin k, exp (2 * mertensOneBound) := by
      refine prod_le_prod₀ (fun i _ ↦ sum_nonneg (h₀ i)) fun i _ ↦ ?_
      refine le_trans (mer N (by omega) (B N η) hB (j i)) ?_
      rw [Real.exp_le_exp, div_le_iff₀ (by linarith : 0 < log N)]
      linarith only [mul_le_mul_of_nonneg_left hl' mertensOneBound_pos.le]
    _ = _ := by simp

lemma sum_more {N k : ℕ} {η : ℝ} (f : (Fin (k+1) → ℕ) → ℝ) :
    (∑ p ∈ grid N η (k+1), f p) =
      ∑ x ∈ grid N η k, ∑ p ∈ B N η, f (Fin.cons p x) := by
  rw [← sum_product']
  refine sum_bij' (fun v _ ↦ (Fin.tail v, v 0)) (fun t _ ↦ Fin.cons t.2 t.1) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    exact mem_product.mpr (Fin.mem_piFinset_iff_zero_tail.mp hv).symm
  · rintro ⟨x,p⟩ ht
    rw [grid, Fin.mem_piFinset_iff_zero_tail, Fin.cons_zero, Fin.tail_cons]
    exact (mem_product.mp ht).symm
  · intro v _
    exact Fin.cons_self_tail _
  · rintro ⟨x,p⟩ _
    simp only [Fin.cons_zero, Fin.tail_cons]
  · intro v _
    rw [Fin.cons_self_tail]

end RA.Disc
end
end

section
noncomputable section
namespace RA.Disc
open MeasureTheory Finset Real
open scoped Classical

def raw (N : ℕ) (η t : ℝ) (d : ℕ) :=
  ∑ p ∈ B N η, if (p:ℝ) ≤ exp (L N * t) then
      log p * (log p / L N)^d else 0

def density (N d : ℕ) (x : ℝ) := L N * exp (L N*x) * x^d
def slice (N d : ℕ) (t : ℝ) := (Set.Iic t).indicator (density N d)

lemma slice_integrable (N d : ℕ) (t : ℝ) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (slice N d t) volume a b := by
  have h : Continuous (density N d) := by unfold density; fun_prop
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    (h.intervalIntegrable a b)).indicator measurableSet_Iic

lemma slice_error {C : ℝ} (hc : 0 < C) (hs : Single C)
    {N : ℕ} (hN : 16 ≤ N) {η t b : ℝ} (he : 0 < η) (he' : η ≤ 1/2)
    (heb : η ≤ b) (htb : t ≤ b) (hb : b ≤ 1) (d : ℕ) :
    |raw N η t d - (∫ y in η..b, slice N d t y)| ≤
      C * exp (L N * t) * (N:ℝ)^(-η/3) := by
  rw [intervalIntegral.integral_of_le heb]
  unfold slice
  rw [MeasureTheory.setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic, inf_eq_right.mpr htb]
  rcases le_or_gt η t with h|h
  · rw [← intervalIntegral.integral_of_le h]
    exact hs N hN η t he he' h (htb.trans hb) d
  have hz : raw N η t d = 0 := by
    refine sum_eq_zero fun p hp ↦ ite_eq_right ?_
    exact not_le.mpr (lt_of_lt_of_le
      (exp_lt_exp.mpr (mul_lt_mul_of_pos_left h (positiveL hN))) (prime_floor hN hp))
  rw [Set.Ioc_eq_empty_of_le h.le, setIntegral_empty, hz, sub_zero, abs_zero]
  positivity

def top {k : ℕ} (N : ℕ) (s : ℝ) (x : Fin k → ℕ) :=
  s - log (h x) / L N

def factor {k : ℕ} (N : ℕ) (s : ℝ) (j : Fin k → ℕ) (x : Fin k → ℕ) :=
  wt N j x * exp (-(L N) * s)

lemma ht_pos {N k : ℕ} (hN : 16 ≤ N) {η : ℝ} {x : Fin k → ℕ} (hx : x ∈ grid N η k) :
    0 < (h x : ℝ) := (exp_pos _).trans_le (lower_h hN hx)

lemma top_le {N k : ℕ} (hN : 16 ≤ N) {η s : ℝ} {x : Fin k → ℕ}
    (hx : x ∈ grid N η k) : top N s x ≤ s - k * η := by
  refine sub_le_sub_left ((le_div_iff₀ (positiveL hN)).mpr ?_) _
  rw [mul_comm, Real.le_log_iff_exp_le (ht_pos hN hx)]
  exact lower_h hN hx

lemma exp_top {N k : ℕ} (hN : 16 ≤ N) {η : ℝ} (s : ℝ) {x : Fin k → ℕ}
    (hx : x ∈ grid N η k) : exp (L N * top N s x) = exp (L N * s) / h x := by
  rw [top, mul_sub, mul_div_cancel₀ _ (positiveL hN).ne', exp_sub, exp_log (ht_pos hN hx)]

lemma cut_equiv {N k : ℕ} (hN : 16 ≤ N) {η : ℝ} (s y : ℝ) {x : Fin k → ℕ}
    (hx : x ∈ grid N η k) : (h x : ℝ) ≤ exp (L N * (s - y)) ↔ y ≤ top N s x := by
  rw [← Real.log_le_iff_le_exp (ht_pos hN hx), top, le_sub_comm, div_le_iff₀ (positiveL hN),
    mul_comm (s-y)]

lemma decomp {N k : ℕ} {η : ℝ} (hN : 16 ≤ N) (s : ℝ) (j : Fin (k+1) → ℕ) :
    A N η j s =
      ∑ x ∈ grid N η k, factor N s (tail j) x * raw N η (top N s x) (j 0) := by
  rw [A, sum_more, mul_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [raw, mul_sum, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  have hh : h (Fin.cons p x : Fin (k+1) → ℕ) = p * h x := by
    simp [h, Fin.prod_univ_succ]
  have hw : wt N j (Fin.cons p x) =
      (log p / L N)^(1+j 0) * wt N (tail j) x := by
    simp [wt, tail, Fin.prod_univ_succ]
  simp only [hh, Nat.cast_mul, hw, exp_top hN s hx, le_div_iff₀ (ht_pos hN hx)]
  split
  · have hl := positiveL hN
    rw [factor, pow_add, pow_one]
    field_simp
  · simp

lemma density_decomp {N k : ℕ} {η : ℝ} (hN : 16 ≤ N) (s : ℝ) (j : Fin (k+1) → ℕ) :
    (fun y : ℝ ↦ y^(j 0) * A N η (tail j) (s-y)) =
      fun y ↦ ∑ x ∈ grid N η k,
        factor N s (tail j) x * slice N (j 0) (top N s x) y := by
  funext y
  rw [A, mul_sum, mul_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  simp only [slice, Set.indicator_apply, Set.mem_Iic, cut_equiv hN s y hx]
  split
  · rw [factor, density, show -(L N)*(s-y) = -(L N)*s + L N*y by ring, exp_add]
    ring
  · simp

end RA.Disc
end
end

section
noncomputable section
namespace RA
open Finset MeasureTheory Real
open AnalyticNumberTheory.PrimeDistribution
open scoped Classical
namespace Disc

lemma one_error {C : ℝ} (hc : 0 < C) (hs : Single C)
    {N k : ℕ} (hN : 16 ≤ N) {η s : ℝ} (he : 0 < η) (he' : η ≤ 1/2)
    (hlo : η ≤ s - k*η) (hhi : s - k*η ≤ 1) (j : Fin (k+1) → ℕ)
    {x : Fin k → ℕ} (hx : x ∈ grid N η k) :
    |factor N s (tail j) x * raw N η (top N s x) (j 0) -
      (∫ y in η..(s-k*η), factor N s (tail j) x * slice N (j 0) (top N s x) y)| ≤
      wt N (tail j) x / (h x : ℝ) * (C * (N : ℝ)^(-η/3)) := by
  have hf : 0 ≤ factor N s (tail j) x := mul_nonneg (bound_wt hN _ hx) (exp_pos _).le
  rw [intervalIntegral.integral_const_mul, ← mul_sub, abs_mul, abs_of_nonneg hf]
  refine le_trans (mul_le_mul_of_nonneg_left
    (slice_error hc hs hN he he' hlo (top_le hN hx) hhi (j 0)) hf) ?_
  apply le_of_eq
  rw [factor, exp_top hN s hx, neg_mul, exp_neg]
  have hx0 := ht_pos hN hx
  field_simp

end Disc

-- First replace one coordinate at a time. Conditional on every other
-- coordinate, the upper limit is s - log(h)/L. Its exponential exactly
-- supplies the inverse product h⁻¹ in the total error.
open Disc in
theorem disc_step {C : ℝ} (hc : 0 < C) (hs : Single C) (k : ℕ) (_hk : 1 ≤ k) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N : ℕ), 16 ≤ N → ∀ η s : ℝ, 0 < η → η ≤ 1/2 →
      ((k:ℝ)+1)*η ≤ s → s ≤ 1 → ∀ j : Fin (k+1) → ℕ,
      IntervalIntegrable (fun x => x^(j 0) * A N η (tail j) (s-x)) volume η (s-k*η) ∧
      |A N η j s - (∫ x in η..(s-k*η), x^(j 0) * A N η (tail j) (s-x))| ≤
        D * (N:ℝ)^(-η/3) := by
  refine ⟨exp (2 * mertensOneBound) ^ k * C, by positivity, ?_⟩
  intro N hN η s he he' h1 h2 j
  have hlo : η ≤ s - k*η := by linarith
  have hhi : s - k*η ≤ 1 := (sub_le_self _ (by positivity)).trans h2
  let f (x : Fin k → ℕ) (y : ℝ) :=
    factor N s (tail j) x * slice N (j 0) (top N s x) y
  have hint : ∀ x ∈ grid N η k, IntervalIntegrable (f x) volume η (s-k*η) :=
    fun x _ ↦ (slice_integrable N (j 0) (top N s x) hlo).const_mul _
  rw [density_decomp hN s j]
  constructor
  · convert IntervalIntegrable.sum _ hint using 1
    funext y
    exact (Finset.sum_apply y _ f).symm
  · rw [decomp hN, intervalIntegral.integral_finsetSum hint, ← sum_sub_distrib]
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine le_trans (sum_le_sum fun x hx ↦ one_error hc hs hN he he' hlo hhi j hx) ?_
    rw [← sum_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (all_mass η hN (tail j)) (by positivity)

end RA
end
end

section
noncomputable section
namespace RA.Model
open Finset
open scoped Classical

def power (d : ℕ) (y : ℝ) := y^d / (d.factorial : ℝ)

-- At index zero we use the initial exponential density. Each subsequent
-- index is its primitive with value zero at the origin.
def K (l : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun y => l * Real.exp (-l*y)
  | d+1 => fun y =>
    (∑ s ∈ range (d+1), power s y * (-(l⁻¹))^(d-s)) -
      Real.exp (-l*y) * (-(l⁻¹))^d

lemma Kcont (l : ℝ) (d : ℕ) : Continuous (K l d) := by
  cases d <;> simp only [K, power] <;> fun_prop

lemma pcont (d : ℕ) : Continuous (power d) := by
  unfold power
  fun_prop

lemma pder (d : ℕ) (x : ℝ) : HasDerivAt (power (d+1)) (power d x) x := by
  have hd : (d.factorial:ℝ) ≠ 0 := by positivity
  convert ((hasDerivAt_id' x).pow (d+1)).div_const ((d+1).factorial : ℝ) using 1
  · funext t; simp [power]
  simp only [power, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel, mul_one]
  field_simp

lemma Kone (l y : ℝ) : K l 1 y = 1 - Real.exp (-l*y) := by simp [K, power]

lemma Krec (l : ℝ) (hl : 0 < l) (d : ℕ) (y : ℝ) :
    K l (d+1) y = power d y - l⁻¹ * K l d y := by
  cases d with
  | zero =>
    rw [Kone, K]
    simp [power, hl.ne']
  | succ d =>
    have he : (∑ s ∈ range (d+1), power s y * (-(l⁻¹))^(d+1-s)) =
        (∑ s ∈ range (d+1), power s y * (-(l⁻¹))^(d-s)) * (-(l⁻¹)) := by
      rw [sum_mul]
      refine sum_congr rfl fun s hs => ?_
      have hs' := mem_range.mp hs
      rw [show d+1-s=d-s+1 by omega, pow_succ, mul_assoc]
    simp only [K]
    rw [sum_range_succ, he, Nat.sub_self, pow_zero, pow_succ]
    ring

lemma Kzero (l : ℝ) (hl : 0 < l) (d : ℕ) : K l (d+1) 0 = 0 := by
  induction d with
  | zero => simp [Kone]
  | succ d ih => rw [Krec _ hl, ih]; simp [power]

lemma Kder (l : ℝ) (hl : 0 < l) (d : ℕ) (y : ℝ) :
    HasDerivAt (K l (d+1)) (K l d y) y := by
  induction d with
  | zero =>
    rw [show K l (0+1) = fun t => 1 - Real.exp (-l*t) by funext t; exact Kone l t]
    convert (((hasDerivAt_id' y).const_mul (-l)).exp.const_sub 1) using 1
    rw [K]
    ring
  | succ d ih =>
    rw [show K l (d+1+1) = fun t => power (d+1) t - l⁻¹ * K l (d+1) t by
          funext t; exact Krec l hl (d+1) t]
    convert (pder d y).sub (ih.const_mul (l⁻¹)) using 1
    exact Krec l hl d y

lemma Kconv (l y : ℝ) (hl : 0 < l) (d r : ℕ) :
    (∫ x in (0:ℝ)..y, power r x * K l d (y-x)) = K l (d+r+1) y := by
  induction r generalizing d with
  | zero =>
    have hv (x : ℝ) : HasDerivAt (fun t => -K l (d+1) (y-t)) (K l d (y-x)) x := by
      simpa only [Function.comp_def, mul_neg, mul_one, neg_neg] using!
        ((Kder l hl d (y-x)).comp x ((hasDerivAt_id' x).const_sub y)).neg
    have hcont : Continuous (fun x => K l d (y-x)) :=
      (Kcont _ _).comp (continuous_const.sub continuous_id')
    simp only [show power 0 = fun _ => 1 by funext z; simp [power], one_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hv x)
      (hcont.intervalIntegrable _ _), sub_self, Kzero _ hl]
    simp
  | succ r ih =>
    have hv (x : ℝ) : HasDerivAt (fun t => -K l (d+1) (y-t)) (K l d (y-x)) x := by
      simpa only [Function.comp_def, mul_neg, mul_one, neg_neg] using!
        ((Kder l hl d (y-x)).comp x ((hasDerivAt_id' x).const_sub y)).neg
    have hcont : Continuous (fun x => K l d (y-x)) :=
      (Kcont _ _).comp (continuous_const.sub continuous_id')
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => pder r x)
      (fun x _ => hv x) ((pcont r).intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
      sub_self, Kzero _ hl]
    simp only [show power (r+1) 0 = 0 by simp [power], neg_zero, mul_zero, zero_mul,
      zero_sub, mul_neg, intervalIntegral.integral_neg, neg_neg]
    rw [ih (d+1), show d+1+r+1=d+(r+1)+1 by omega]

def coef (η : ℝ) (j r : ℕ) := (j.descFactorial r : ℝ) * η^(j-r)

lemma expand_pow (η x : ℝ) (j : ℕ) :
    (η+x)^j = ∑ r ∈ range (j+1), coef η j r * power r x := by
  rw [add_comm, add_pow]
  refine sum_congr rfl fun r _ => ?_
  rw [coef, power, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hr : (r.factorial:ℝ) ≠ 0 := by positivity
  field_simp

lemma binom (l η y : ℝ) (hl : 0 < l) (d j : ℕ) :
    (∫ x in (0:ℝ)..y, (η+x)^j * K l d (y-x)) =
      ∑ r ∈ range (j+1), coef η j r * K l (d+r+1) y := by
  simp only [expand_pow η _ j, sum_mul, mul_assoc]
  have hh (r : ℕ) : Continuous (fun x => coef η j r * (power r x * K l d (y-x))) :=
    continuous_const.mul ((pcont r).mul ((Kcont l d).comp (continuous_const.sub continuous_id')))
  rw [intervalIntegral.integral_finsetSum (fun r _ => (hh r).intervalIntegrable _ _)]
  refine sum_congr rfl fun r _ => ?_
  rw [intervalIntegral.integral_const_mul, Kconv _ _ hl]

end RA.Model
end
end

section
noncomputable section
namespace RA
open Finset
open scoped Classical

namespace Model

def idx {k : ℕ} (j : Fin k → ℕ) :=
  Fintype.piFinset (fun i : Fin k => range (j i + 1))

def W {k : ℕ} (η : ℝ) (j r : Fin k → ℕ) := ∏ i, coef η (j i) (r i)

def deg {k : ℕ} (r : Fin k → ℕ) := k - 1 + ∑ i, r i

lemma as_sum {k : ℕ} (l η : ℝ) (j : Fin k → ℕ) (y : ℝ) :
    model l η j y = ∑ r ∈ idx j, W η j r * K l (deg r+1) y := by
  simp only [model, K, power, W, coef, deg, idx]

lemma as_one (l η y : ℝ) (j : Fin 1 → ℕ) :
    model l η j y = ∑ r ∈ range (j 0 + 1), coef η (j 0) r * K l (0+r+1) y := by
  rw [as_sum]
  apply sum_bij' (fun r _ => r 0) (fun n _ (_ : Fin 1) => n)
  · exact fun r hr => Fintype.mem_piFinset.mp hr 0
  · intro n hn
    refine Fintype.mem_piFinset.mpr fun i => ?_
    rw [Subsingleton.elim i 0]
    exact hn
  · intro r _
    funext i
    rw [Subsingleton.elim i 0]
  · exact fun _ _ => rfl
  · intro r _
    simp only [W, deg, Fin.prod_univ_one, Fin.sum_univ_one, Nat.sub_self]

lemma as_step {k : ℕ} (hk : 1 ≤ k) (l η y : ℝ) (j : Fin (k+1) → ℕ) :
    model l η j y = ∑ r ∈ idx (tail j), ∑ n ∈ range (j 0 + 1),
      W η (tail j) r * (coef η (j 0) n * K l (deg r+1+n+1) y) := by
  rw [as_sum, ← sum_product']
  let back := fun u : (Fin k → ℕ) × ℕ => Fin.cons (α := fun _ => ℕ) u.2 u.1
  apply sum_bij' (fun r _ => (tail r,r 0)) (fun u _ => back u)
  · intro r hr
    have hm := Fintype.mem_piFinset.mp hr
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => hm i.succ), hm 0⟩
  · intro u hu
    obtain ⟨hr,hn⟩ := mem_product.mp hu
    refine Fintype.mem_piFinset.mpr fun i => ?_
    refine Fin.cases ?_ (fun t => ?_) i
    · simpa only [back, Fin.cons_zero] using hn
    · simpa only [back, Fin.cons_succ, tail] using Fintype.mem_piFinset.mp hr t
  · exact fun r _ => Fin.cons_self_tail r
  · intro u _
    have ht : tail (back u) = u.1 := by
      funext t
      simp [tail, back]
    simp only [ht, back, Fin.cons_zero, Prod.mk.eta]
  · intro r _
    have hdeg : deg r+1 = deg (tail r)+1+r 0+1 := by
      unfold deg
      rw [Fin.sum_univ_succ]
      change k+1-1 + (r 0 + ∑ i : Fin k, r i.succ) + 1 =
        k-1 + (∑ i : Fin k, r i.succ) + 1 + r 0 + 1
      omega
    have hw : W η j r = coef η (j 0) (r 0) * W η (tail j) (tail r) :=
      Fin.prod_univ_succ (fun i => coef η (j i) (r i))
    rw [hdeg, hw]
    ring

end Model

open Model

theorem model_cont {k : ℕ} (l η : ℝ) (j : Fin k → ℕ) : Continuous (model l η j) := by
  simp_rw [show model l η j = fun y => ∑ r ∈ idx j, W η j r * K l (deg r+1) y by
    funext y; exact as_sum l η j y]
  exact continuous_finsetSum _ fun r _ => continuous_const.mul (Kcont l (deg r+1))

theorem model_one (l η y : ℝ) (j : Fin 1 → ℕ) (hl : 0 < l) (_he : 0 ≤ η) (_hy : 0 ≤ y) :
    model l η j y = ∫ x in (0:ℝ)..y, l * Real.exp (l*(x-y)) * (η+x)^(j 0) := by
  rw [as_one, ← binom _ _ _ hl 0 (j 0)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [mul_comm, K]
  simp only [show -l*(y-x) = l*(x-y) by ring]

theorem model_step {k : ℕ} (hk : 1 ≤ k) (l η y : ℝ) (j : Fin (k+1) → ℕ)
    (hl : 0 < l) (_he : 0 ≤ η) (_hy : 0 ≤ y) :
    model l η j y = ∫ x in (0:ℝ)..y, (η+x)^(j 0) * model l η (tail j) (y-x) := by
  rw [as_step hk]
  have hcont (r : Fin k → ℕ) :
      Continuous (fun x => (η+x)^(j 0) * (W η (tail j) r * K l (deg r+1) (y-x))) :=
    ((continuous_const.add continuous_id').pow _).mul
      (continuous_const.mul ((Kcont l (deg r+1)).comp (continuous_const.sub continuous_id')))
  simp only [as_sum, mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun r _ => (hcont r).intervalIntegrable _ _)]
  refine sum_congr rfl fun r _ => ?_
  simp_rw [mul_left_comm ((η+_)^(j 0)) (W η (tail j) r)]
  rw [intervalIntegral.integral_const_mul, binom _ _ _ hl, mul_sum]

end RA
end
end

section
noncomputable section
namespace RA
open Finset Real
open scoped Classical

namespace Model

private lemma lpos {N : ℕ} (hN : 16 ≤ N) : 0 < L N :=
  Real.log_pos (by exact_mod_cast (show 1 < N by omega))

private lemma A_one (N : ℕ) (hN : 16 ≤ N) (η s : ℝ) (j : Fin 1 → ℕ) :
    A N η j s = exp (-L N*s) * ∑ p ∈ B N η, if (p:ℝ) ≤ exp (L N*s) then
      Real.log p * (Real.log p / L N)^(j 0) else 0 := by
  have hl := lpos hN
  rw [A, mul_sum, mul_sum]
  apply sum_bij' (fun p _ => p 0) (fun n _ (_ : Fin 1) => n)
  · exact fun p hp => Fintype.mem_piFinset.mp hp 0
  · exact fun n hn => Fintype.mem_piFinset.mpr (fun _ => hn)
  · intro p _
    funext i
    rw [Subsingleton.elim i 0]
  · exact fun _ _ => rfl
  · intro p _
    simp only [h, wt, Fin.prod_univ_one, mul_ite, mul_zero, pow_add, pow_one]
    apply if_congr Iff.rfl _ rfl
    field_simp

private lemma shift_integral (η t : ℝ) (f : ℝ → ℝ) :
    (∫ x in η..t, f x) = ∫ x in (0:ℝ)..(t-η), f (η+x) := by
  rw [intervalIntegral.integral_comp_add_left, add_zero, add_sub_cancel]

private lemma shift_one (l η s : ℝ) (j : Fin 1 → ℕ) (hl : 0 < l) (he : 0 < η) (hs : η ≤ s) :
    model l η j (s-η) =
      exp (-l*s) * ∫ x in η..s, l * exp (l*x) * x^(j 0) := by
  rw [model_one _ _ _ _ hl he.le (sub_nonneg.mpr hs), shift_integral η s, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [show l*(x-(s-η)) = -l*s + l*(η+x) by ring, exp_add]
  ring

private lemma shift_step {k : ℕ} (hk : 1 ≤ k) (l η s : ℝ) (j : Fin (k+1) → ℕ)
    (hl : 0 < l) (he : 0 < η) (hs : ((k:ℝ)+1)*η ≤ s) :
    model l η j (s-((k:ℝ)+1)*η) =
      ∫ x in η..(s-k*η), x^(j 0) * model l η (tail j) (s-x-k*η) := by
  rw [model_step hk _ _ _ _ hl he.le (sub_nonneg.mpr hs), shift_integral η (s-k*η),
    show s-((k:ℝ)+1)*η = s-k*η-η by ring]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [show s-k*η-η-x = s-(η+x)-k*η by ring]

lemma one {C : ℝ} (hs : Single C) (N : ℕ) (hN : 16 ≤ N) (η s : ℝ)
    (he : 0 < η) (he' : η ≤ 1/2) (hs₁ : η ≤ s) (hs₂ : s ≤ 1) (j : Fin 1 → ℕ) :
    |A N η j s - model (L N) η j (s-η)| ≤ C * (N:ℝ)^(-η/3) := by
  rw [A_one N hN, shift_one _ _ _ _ (lpos hN) he hs₁, ← mul_sub,
    abs_mul, abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (hs N hN η s he he' hs₁ hs₂ (j 0))
    (exp_pos _).le).trans_eq ?_
  rw [neg_mul, exp_neg]
  have h := exp_pos (L N*s)
  field_simp

lemma lift {k N : ℕ} {D η s : ℝ} (hk : 1 ≤ k) (hN : 16 ≤ N) (hD : 0 < D)
    (he : 0 < η) (hs₁ : ((k:ℝ)+1)*η ≤ s) (hs₂ : s ≤ 1) (j : Fin (k+1) → ℕ)
    (ih : ∀ y : ℝ, (k:ℝ)*η ≤ y → y ≤ 1 →
      |A N η (tail j) y - model (L N) η (tail j) (y-k*η)| ≤ D * (N:ℝ)^(-η/3))
    (hi : IntervalIntegrable (fun x => x^(j 0) * A N η (tail j) (s-x))
      MeasureTheory.volume η (s-k*η)) :
    |(∫ x in η..(s-k*η), x^(j 0) * A N η (tail j) (s-x)) -
      model (L N) η j (s-((k:ℝ)+1)*η)| ≤ D * (N:ℝ)^(-η/3) := by
  have hlow : η ≤ s-k*η := by linarith
  have hhigh : s-k*η ≤ 1 := (sub_le_self _ (by positivity)).trans hs₂
  have hcont : Continuous (fun x => x^(j 0) * model (L N) η (tail j) (s-x-k*η)) :=
    (continuous_id'.pow _).mul ((model_cont (L N) η (tail j)).comp
      ((continuous_const.sub continuous_id').sub continuous_const))
  rw [shift_step hk _ _ _ _ (lpos hN) he hs₁,
    ← intervalIntegral.integral_sub hi (hcont.intervalIntegrable _ _), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := D * (N:ℝ)^(-η/3)) ?_).trans ?_
  · intro x hx
    rw [Set.uIoc_of_le hlow] at hx
    have hx0 : 0 < x := he.trans hx.1
    have hx1 : x ≤ 1 := hx.2.trans hhigh
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0.le _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hx0.le hx1)).trans
      (ih (s-x) (by linarith [hx.2]) (by linarith))
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  exact mul_le_of_le_one_right (by positivity) (by linarith)

end Model

theorem model_approx {C : ℝ} (hc : 0 < C) (hs : Single C) (k : ℕ) (hk : 1 ≤ k) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N : ℕ), 16 ≤ N → ∀ η s : ℝ, 0 < η → η ≤ 1/2 →
      (k:ℝ)*η ≤ s → s ≤ 1 → ∀ j : Fin k → ℕ,
      |A N η j s - model (L N) η j (s-k*η)| ≤ D * (N:ℝ)^(-η/3) := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨C,hc,?_⟩
    intro N hN η s he he' h₁ h₂ j
    simp only [Nat.cast_one, one_mul] at h₁ ⊢
    exact Model.one hs N hN η s he he' h₁ h₂ j
  | succ k hk ih =>
    obtain ⟨D,hD,h⟩ := ih
    obtain ⟨E,hE,hstep⟩ := disc_step hc hs k hk
    refine ⟨E+D, by positivity, ?_⟩
    intro N hN η s he he' h₁ h₂ j
    simp only [Nat.cast_add, Nat.cast_one] at h₁ ⊢
    obtain ⟨hi,hd⟩ := hstep N hN η s he he' h₁ h₂ j
    have h' := Model.lift hk hN hD he h₁ h₂ j
      (fun y h₁' h₂' => h N hN η y he he' h₁' h₂' (tail j)) hi
    rw [add_mul E D]
    exact (abs_sub_le (A N η j s) (∫ x in η..(s-k*η), x^(j 0) * A N η (tail j) (s-x))
      (model (L N) η j (s-((k:ℝ)+1)*η))).trans (add_le_add hd h')

end RA
end
end

section
open Finset MeasureTheory
noncomputable section
namespace RA
open scoped Classical ComplexConjugate
def coeff {k : ℕ} (N : ℕ) (η : ℝ) (j : Fin k → ℕ) (m : ℕ) :=
  ∑ p ∈ (T N η k).filter (fun p => h p = m), wt N j p

lemma t_mem {k N : ℕ} {p : Fin k → ℕ} {η : ℝ} (hp : p ∈ T N η k) (i : Fin k) :
    p i ∈ Icc 1 N ∧ (p i).Prime :=
  (mem_filter.mp ((Fintype.mem_piFinset.mp (mem_filter.mp hp).1) i)).imp_right And.left

lemma t_hits {k N : ℕ} {η : ℝ} : ∀ p ∈ T N η k, h p ∈ Icc 1 N := by
  intro p hp
  exact mem_Icc.mpr ⟨prod_pos (fun i _ => (t_mem hp i).2.pos), (mem_filter.mp hp).2⟩

lemma wt_mem {k N : ℕ} {p : Fin k → ℕ} {η : ℝ} (j : Fin k → ℕ) (hN : 16 ≤ N)
    (hp : p ∈ T N η k) : wt N j p ∈ Set.Icc (0:ℝ) 1 := by
  have hL : 0 < L N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have aux (i : Fin k) : Real.log (p i) / L N ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨ha,hb⟩ := mem_Icc.mp (t_mem hp i).1
    exact ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast ha)) hL.le,
      (div_le_one hL).mpr (Real.log_le_log (by positivity) (by exact_mod_cast hb))⟩
  exact ⟨prod_nonneg (fun i _ => pow_nonneg (aux i).1 _),
    prod_le_one₀ (fun i _ => pow_nonneg (aux i).1 _)
      (fun i _ => pow_le_one₀ (aux i).1 (aux i).2)⟩

lemma freq_bound {k N : ℕ} (hN : 16 ≤ N) (η : ℝ) (j : Fin k → ℕ) (m : ℕ) :
    coeff N η j m ∈ Set.Icc (0:ℝ) ((k^k : ℕ):ℝ) := by
  let S := (T N η k).filter fun p => h p = m
  change (∑ p ∈ S, wt N j p) ∈ _
  have hs : S.card ≤ k^k := by
    rcases S.eq_empty_or_nonempty with h0 | ⟨p,hp⟩
    · simp [h0]
    have incl : S ⊆ Fintype.piFinset (fun _ : Fin k => univ.image p) := by
      intro x hx
      obtain ⟨hx',hxm⟩ := mem_filter.mp hx
      obtain ⟨hp',hpm⟩ := mem_filter.mp hp
      refine Fintype.mem_piFinset.mpr fun i => ?_
      have hi := (t_mem hx' i).2
      have hd : x i ∣ h p := hpm.trans hxm.symm ▸ dvd_prod_of_mem x (mem_univ i)
      obtain ⟨a,ha,hd'⟩ := (hi.prime.dvd_finsetProd_iff p).mp hd
      exact mem_image.mpr ⟨a,ha,((Nat.prime_dvd_prime_iff_eq hi (t_mem hp' a).2).mp hd').symm⟩
    refine (card_le_card incl).trans ?_
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left (card_image_le.trans (by simp)) _
  refine ⟨sum_nonneg fun p hp => (wt_mem j hN (mem_filter.mp hp).1).1, ?_⟩
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun p hp => (wt_mem j hN (mem_filter.mp hp).1).2).trans ?_
  simpa using (Nat.cast_le.mpr hs : (S.card:ℝ) ≤ ((k^k:ℕ):ℝ))

lemma freq_id {k N : ℕ} (η : ℝ) (j : Fin k → ℕ) (β : ℝ) :
    R N η j β = ∑ m ∈ Icc 1 N, (coeff N η j m : ℂ) * e (m*β) := by
  unfold R
  rw [← sum_fiberwise_of_maps_to t_hits]
  refine sum_congr rfl fun m _ => ?_
  rw [coeff, Complex.ofReal_sum, sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

lemma freq_total {k N : ℕ} (η : ℝ) (j : Fin k → ℕ) :
    (∑ m ∈ Icc 1 N, coeff N η j m) = ∑ p ∈ T N η k, wt N j p :=
  sum_fiberwise_of_maps_to t_hits _

lemma e_mul (a b : ℝ) : e a * e b = e (a+b) := by
  simp only [e, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma e_unit (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma e_star (x : ℝ) : conj (e x) = e (-x) := by
  rw [e, ← Complex.exp_conj]
  simp [e,map_ofNat]
lemma e_cont : Continuous e := by unfold e; fun_prop
lemma R_cont {k N : ℕ} (η : ℝ) (j : Fin k → ℕ) : Continuous (R N η j) := by
  unfold R e; fun_prop
lemma P_cont (N : ℕ) (η : ℝ) : Continuous (P N η) := by
  unfold P e; fun_prop
lemma G_cont (N : ℕ) : Continuous (G N) := by
  unfold G e; fun_prop

end RA
end
end

section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace RA

lemma orth (m n : ℕ) :
    (∫ x in (-1/2:ℝ)..(1/2:ℝ), e (m*x) * e (-(n*x))) = if m=n then 1 else 0 := by
  by_cases h : m = n
  · subst m
    simp_rw [e_mul, add_neg_cancel]
    norm_num [e, intervalIntegral.integral_const]
  simp only [ite_eq_right h]
  let c := ((m:ℂ)-n) * (2 * Real.pi * Complex.I)
  have hc : c ≠ 0 := by
    have he : (m:ℂ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero he (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero)
  have hp : Complex.exp c = 1 := by
    simpa only [c,Int.cast_sub, Int.cast_natCast] using
      Complex.exp_int_mul_two_pi_mul_I ((m:ℤ)-n)
  have ha (x : ℝ) : e (m*x) * e (-(n*x)) = Complex.exp (c*x) := by
    rw [e_mul, e]
    congr 1
    unfold c
    push_cast
    ring
  simp_rw [ha]
  rw [integral_exp_mul_complex hc]
  rw [show c * (↑((1:ℝ)/2) : ℂ) = c + c * ↑((-1:ℝ)/2) by push_cast; ring,
      Complex.exp_add,hp,one_mul,sub_self,zero_div]

def series (N : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℂ := ∑ m ∈ Icc 1 N, (a m:ℂ)*e (m*x)

lemma ortho_eval (N : ℕ) (a b : ℕ → ℝ) :
    (∫ x in (-1/2:ℝ)..(1/2:ℝ), series N a x * conj (series N b x)) =
      ((∑ m ∈ Icc 1 N, a m * b m : ℝ) : ℂ) := by
  have cont (m n : ℕ) : Continuous fun x : ℝ =>
      (a m:ℂ) * (b n : ℂ) * (e (m*x) * e (-(n*x))) := by unfold e; fun_prop
  have ex (x : ℝ) : series N a x * conj (series N b x) =
      ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N,
        (a m:ℂ) * (b n : ℂ) * (e (m*x) * e (-(n*x))) := by
    unfold series
    rw [map_sum, Finset.sum_mul_sum]
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    rw [map_mul,Complex.conj_ofReal,e_star]
    ring
  simp_rw [ex]
  rw [Complex.ofReal_sum, intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun m hm => ?_
    rw [intervalIntegral.integral_finsetSum (fun n _ => (cont m n).intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_const_mul,orth,mul_ite,mul_zero,mul_one]
    rw [sum_ite_eq, ite_eq_left hm, Complex.ofReal_mul]
  · exact fun m _ => (continuous_finsetSum _ fun n _ => cont m n).intervalIntegrable _ _

lemma full_eval {k : ℕ} (N : ℕ) (η : ℝ) (j : Fin k → ℕ) :
    (∫ x in (-1/2:ℝ)..(1/2:ℝ), R N η j x * conj (G N x)) =
      ((∑ p ∈ T N η k, wt N j p : ℝ) : ℂ) := by
  have e1 : R N η j = series N (coeff N η j) := funext (freq_id η j)
  have e2 : G N = series N (fun _ => 1) := by ext; simp [G,series]
  rw [e1,e2,ortho_eval]
  simp only [mul_one,freq_total]

lemma eval_sq {k N : ℕ} (hN : 16 ≤ N) (η : ℝ) (j : Fin k → ℕ) :
    (∫ x in (-1/2:ℝ)..(1/2:ℝ), ‖R N η j x‖^2) ≤ ((k^k:ℕ):ℝ)^2*N := by
  have he : (∫ x in (-1/2:ℝ)..(1/2:ℝ), ‖R N η j x‖^2) =
      ∑ m ∈ Icc 1 N, coeff N η j m * coeff N η j m := by
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [Complex.sq_norm,← Complex.mul_conj]
    rw [show R N η j = series N (coeff N η j) from funext (freq_id η j)]
    exact ortho_eval N _ _
  rw [he]
  refine (sum_le_sum (g := fun _ => ((k^k:ℕ):ℝ)^2) (fun m _ => ?_)).trans ?_
  · rw [← sq]
    exact pow_le_pow_left₀ (freq_bound hN η j m).1 (freq_bound hN η j m).2 _
  · simp [sum_const, Nat.card_Icc, mul_comm]
end RA
end
end

section
open Finset intervalIntegral
open scoped ComplexConjugate
noncomputable section
namespace RA

lemma cross {k N : ℕ} (hN : 16 ≤ N) (η : ℝ) (j : Fin k → ℕ)
    {Q C a b : ℝ} (hQ : 0 < Q) (ha : -1/2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2)
    (F : ℝ → ℂ) (hf : Continuous F) (he : (∫ x in a..b, ‖F x‖^2) ≤ C*N/Q) :
    ‖∫ x in a..b, R N η j x * F x‖ ≤ (((k^k:ℕ):ℝ)^2 + C) * N / Real.sqrt Q := by
  have hr := R_cont (N:=N) η j
  have h1 : Continuous (fun x => ‖R N η j x‖^2) := hr.norm.pow 2
  have h2 : Continuous (fun x => ‖F x‖^2) := hf.norm.pow 2
  have r2 := (integral_mono_interval ha hab hb (Filter.Eventually.of_forall fun x => sq_nonneg _)
    (h1.intervalIntegrable (-1/2) (1/2))).trans (eval_sq hN η j)
  have h3 : Continuous fun x => Real.sqrt Q * ‖R N η j x * F x‖ :=
    continuous_const.mul (hr.mul hf).norm
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hQ), mul_comm]
  calc
    _ ≤ Real.sqrt Q * ∫ x in a..b, ‖R N η j x * F x‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm hab) (by positivity)
    _ ≤ ∫ x in a..b, ‖R N η j x‖^2 + Q * ‖F x‖^2 := by
      rw [← integral_const_mul]
      refine integral_mono_on hab (h3.intervalIntegrable _ _)
        ((h1.add (continuous_const.mul h2)).intervalIntegrable _ _) ?_
      intro x _
      rw [norm_mul]
      have t := sq_nonneg (‖R N η j x‖ - Real.sqrt Q * ‖F x‖)
      rw [sub_sq, mul_pow, Real.sq_sqrt hQ.le] at t
      nlinarith only [t, show 0 ≤ Real.sqrt Q * ‖R N η j x‖ * ‖F x‖ by positivity]
    _ ≤ _ := by
      rw [integral_add (h1.intervalIntegrable _ _) ((show Continuous (fun x => Q * ‖F x‖^2) from continuous_const.mul h2).intervalIntegrable _ _),
        integral_const_mul, add_mul]
      exact add_le_add r2 ((mul_le_mul_of_nonneg_left he hQ.le).trans_eq (by field_simp))

def power (N : ℕ) := (N:ℝ)^((2:ℝ)/3)

lemma power_spec {N : ℕ} {Q : ℝ} (hN : 16 ≤ N) (hq : 1 ≤ Q) (hQ : Q^8 ≤ (N:ℝ)) :
    1 ≤ power N ∧ 0 < Q/N ∧ Q/N ≤ 1/2 ∧ Q^4 * power N ^ 2 ≤ (N:ℝ)^2 := by
  have hN' : (16:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hq' := zero_lt_one.trans_le hq
  have he : power N ^ 3 = (N:ℝ)^2 := by
    unfold power
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hl : Q^4 ≤ power N := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by unfold power; positivity)
    rw [he,← pow_mul]
    refine (pow_le_pow_right₀ hq (show 4*3 ≤ 8*2 by decide)).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hQ _
  refine ⟨(one_le_pow₀ hq).trans hl, by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < (N:ℝ))]
    have h := (pow_le_pow_right₀ hq (show 2 ≤ 8 by decide)).trans hQ
    nlinarith [sq_nonneg (Q-2)]
  · exact (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans_eq (by rw [← he];ring)

lemma near_sq {N : ℕ} {Q K : ℝ} (hN : 16 ≤ N) (hq : 1 ≤ Q) (hQ : Q^8 ≤ (N:ℝ))
    (F : ℝ → ℂ) (hc : Continuous F)
    (hf : ∀ x : ℝ, |x| ≤ Q/N → ‖F x‖ ≤ K * power N * Q) :
    (∫ x in (-(Q/N):ℝ)..(Q/N), ‖F x‖^2) ≤ (2*K^2)*N/Q := by
  obtain ⟨_,ht,_,he⟩ := power_spec hN hq hQ
  have h0 := zero_lt_one.trans_le hq
  have mp : (∫ x in (-(Q/N):ℝ)..(Q/N), ‖F x‖^2) ≤
      ∫ _x in (-(Q/N):ℝ)..(Q/N), (K * power N * Q)^2 := by
    apply integral_mono_on (by linarith) ((hc.norm.pow 2).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
    exact fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hf x (abs_le.mpr hx)) _
  refine mp.trans ?_
  rw [integral_const, smul_eq_mul]
  have hn : 0 < (N:ℝ) := by positivity
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg K)]
end RA
end
end

section
open Finset MeasureTheory
noncomputable section
namespace RA
open scoped Classical ComplexConjugate
open Real

private lemma g_range (N : ℕ) (x : ℝ) :
    G N x = ∑ i ∈ range N, e (((i+1 : ℕ) : ℝ)*x) := by
  rw [G, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact sum_congr rfl fun i _ ↦ by rw [Nat.add_comm 1]

private lemma g_neg (N : ℕ) (x : ℝ) : G N (-x) = conj (G N x) := by
  simp only [G, map_sum, e_star, mul_neg]

theorem g_shift (N : ℕ) (β : ℝ) :
    ‖G N β * e (-(N:ℝ)*β) - conj (G N β)‖ ≤ 2 := by
  let f (i : ℕ) := e (-((i:ℝ)*β))
  have h : G N β * e (-(N:ℝ)*β) = ∑ i ∈ range N, f i := by
    rw [g_range, sum_mul, ← sum_range_reflect f]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.mp hi
    unfold f
    rw [e_mul, Nat.cast_sub (by omega : i ≤ N-1), Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast
    congr 1
    ring
  have h' : conj (G N β) = ∑ i ∈ range N, f (i+1) := by
    rw [g_range, map_sum]
    exact sum_congr rfl fun i _ ↦ e_star _
  rw [h, h', ← sum_sub_distrib, sum_range_sub' f]
  exact (norm_sub_le _ _).trans (by simp [f, e_unit]; norm_num)

private lemma g_tel (N : ℕ) (x : ℝ) :
    ‖G N x‖ * ‖e (-x) - 1‖ ≤ 2 := by
  let f (i : ℕ) := e ((i:ℝ)*x)
  have h : G N x * (e (-x) - 1) = f 0 - f N := by
    rw [g_range, sum_mul, ← sum_range_sub' f]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sub, mul_one, e_mul]
    simp only [f, Nat.cast_succ]
    congr 2
    ring
  rw [← norm_mul, h]
  exact (norm_sub_le _ _).trans (by simp [f, e_unit]; norm_num)

private lemma g_sin (x : ℝ) (hx : |x| ≤ 1/2) : 4 * |x| ≤ ‖e x - 1‖ := by
  have hp := Real.pi_pos
  have hm : |π*x| ≤ π/2 := by
    rw [abs_mul, abs_of_pos hp]
    linarith [mul_le_mul_of_nonneg_left hx hp.le]
  have h := Real.mul_abs_le_abs_sin hm
  rw [abs_mul, abs_of_pos hp, show 2 / π * (π * |x|) = 2 * |x| by field_simp] at h
  rw [e, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * π * x / 2 = π * x by ring, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

private lemma g_point (N : ℕ) (x : ℝ) (h0 : 0 < x) (hx : x ≤ 1/2) :
    ‖G N x‖ ≤ x⁻¹ := by
  have hs := g_sin (-x) (by rwa [abs_neg, abs_of_pos h0])
  rw [abs_neg, abs_of_pos h0] at hs
  have h := (mul_le_mul_of_nonneg_left hs (norm_nonneg (G N x))).trans (g_tel N x)
  rw [← one_div, le_div_iff₀ h0]
  linarith

theorem g_tail (N : ℕ) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1/2) :
    (∫ x in t..(1/2:ℝ), ‖G N x‖^2) ≤ 1/t ∧
    (∫ x in (-1/2:ℝ)..(-t), ‖G N x‖^2) ≤ 1/t := by
  have hs : 0 ∉ Set.uIcc t (1/2 : ℝ) := by
    rw [Set.uIcc_of_le ht']
    exact fun h ↦ ht.not_ge h.1
  have hpos : (∫ x in t..(1/2:ℝ), ‖G N x‖^2) ≤ 1/t := by
    have hi : IntervalIntegrable (fun x : ℝ ↦ x ^ (-2 : ℤ)) volume t (1/2) := by
      apply ContinuousOn.intervalIntegrable
      exact continuousOn_id.zpow₀ (-2) (fun x hx ↦ Or.inl (show x ≠ 0 by rintro rfl; exact hs hx))
    refine le_trans (intervalIntegral.integral_mono_on ht'
      (((G_cont N).norm.pow 2).intervalIntegrable _ _) hi ?_) ?_
    · intro x hx
      rw [zpow_neg, zpow_two, ← sq, ← inv_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (g_point N x (ht.trans_le hx.1) hx.2) _
    · rw [integral_zpow (Or.inr ⟨by decide, hs⟩)]
      norm_num [one_div]
      linarith
  refine ⟨hpos, ?_⟩
  have hneg := intervalIntegral.integral_comp_neg (a := t) (b := (1/2:ℝ))
    (fun x ↦ ‖G N x‖^2)
  simp only [g_neg, RCLike.norm_conj] at hneg
  rwa [neg_div, ← hneg]

end RA
end
end

section
noncomputable section
namespace RA
open Finset intervalIntegral
open scoped Classical ComplexConjugate

def Err (N : ℕ) (η x : ℝ) :=
  (L N : ℂ) * P N η x * e (-(N:ℝ)*x) - conj (G N x)

lemma err_cont (N : ℕ) (η : ℝ) : Continuous (Err N η) := by
  unfold Err
  have hp := P_cont N η
  have hg := G_cont N
  have he := e_cont
  fun_prop

lemma err_est {N : ℕ} {η Q C : ℝ} (hN : 16 ≤ N) (hq : 1 ≤ Q) (hQ : Q^8 ≤ (N:ℝ))
    (hx : ∀ x : ℝ, |x| ≤ Q/N → ‖(L N:ℂ)*P N η x - G N x‖ ≤ C * power N * Q) :
    (∫ x in (-(Q/N):ℝ)..(Q/N), ‖Err N η x‖^2) ≤ (2*(C+2)^2)*N/Q := by
  refine near_sq hN hq hQ _ (err_cont N η) ?_
  intro x h
  unfold Err
  refine (norm_sub_le_norm_sub_add_norm_sub _ (G N x * e (-(N:ℝ)*x)) _).trans ?_
  rw [← sub_mul, norm_mul,e_unit,mul_one]
  refine (add_le_add (hx x h) (g_shift N x)).trans ?_
  nlinarith only [one_le_mul_of_one_le_of_one_le (power_spec hN hq hQ).1 hq]

def large (k : ℕ) (C : ℝ) : ℝ :=
  (((k^k:ℕ):ℝ)^2 + 2*(C+2)^2) + (((k^k:ℕ):ℝ)^2 + 1) + (((k^k:ℕ):ℝ)^2 + 1)

theorem arc_error {k N : ℕ} {η Q C : ℝ} (j : Fin k → ℕ)
    (hN : 16 ≤ N) (hq : 1 ≤ Q) (hQ : Q^8 ≤ (N:ℝ))
    (hx : ∀ x : ℝ, |x| ≤ Q/N → ‖(L N:ℂ)*P N η x - G N x‖ ≤ C * power N * Q) :
    ‖(L N:ℂ) * (∫ x in (-Q/(N:ℝ))..(Q/N), R N η j x * P N η x * e (-(N:ℝ)*x)) -
      ((∑ p ∈ T N η k, wt N j p : ℝ) : ℂ)‖ ≤ large k C * N / Real.sqrt Q := by
  obtain ⟨_,ht,ht',_⟩ := power_spec hN hq hQ
  have h0 := zero_lt_one.trans_le hq
  let t := Q/(N:ℝ)
  let f := fun x => R N η j x * conj (G N x)
  have hcg : Continuous fun x => conj (G N x) := (G_cont N).star
  have hcf : Continuous f := (R_cont η j).mul hcg
  have hfull : (∫ x in (-1/2:ℝ)..(-t), f x) + (∫ x in (-t)..t, f x) +
      (∫ x in t..(1/2:ℝ), f x) = ((∑ p ∈ T N η k, wt N j p : ℝ) : ℂ) := by
    rw [integral_add_adjacent_intervals (hcf.intervalIntegrable _ _) (hcf.intervalIntegrable _ _),
      integral_add_adjacent_intervals (hcf.intervalIntegrable _ _) (hcf.intervalIntegrable _ _)]
    exact full_eval N η j
  have hmid : (L N:ℂ) * (∫ x in (-Q/(N:ℝ))..(Q/N), R N η j x * P N η x * e (-(N:ℝ)*x)) =
      (∫ x in (-t)..t, R N η j x * Err N η x) + (∫ x in (-t)..t, f x) := by
    rw [neg_div, ← integral_const_mul, ← integral_add
      (show IntervalIntegrable (fun x => R N η j x * Err N η x) MeasureTheory.volume (-t) t from
        ((R_cont η j).mul (err_cont N η)).intervalIntegrable _ _)
        (hcf.intervalIntegrable _ _)]
    refine integral_congr fun x _ => ?_
    unfold f Err
    ring
  obtain ⟨hr,hl⟩ := g_tail N t ht ht'
  have h1 := cross hN η j (C := 1) h0 (a := -1/2) (b := -t) le_rfl
    (by unfold t; linarith) (by unfold t; linarith) _ hcg
    (by simpa [t, div_div_eq_mul_div, one_div] using hl)
  have h2 := cross hN η j (C := 1) h0 (a := t) (b := 1/2)
    (by unfold t; linarith) ht' le_rfl _ hcg
    (by simpa [t, div_div_eq_mul_div, one_div] using hr)
  have h3 := cross hN η j h0 (a := -t) (b := t) (by unfold t; linarith)
    (by unfold t; linarith) ht' _ (err_cont N η) (err_est hN hq hQ hx)
  rw [hmid, ← hfull, show ∀ a b c d : ℂ, a+b-(c+b+d)=a-c-d by intros;ring]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add h3 h1)) h2).trans_eq
    (by unfold large; ring))

end RA
end
end

section
noncomputable section
namespace RA
open Finset
open scoped Classical

lemma A_eq {k N : ℕ} (hN : 16 ≤ N) (η : ℝ) (j : Fin k → ℕ) :
    A N η j 1 = L N/N * ∑ p ∈ T N η k, wt N j p := by
  have he : Real.exp (L N) = (N:ℝ) := Real.exp_log (by positivity)
  simp only [A, mul_one, Real.exp_neg,he,Nat.cast_le,T, sum_filter, div_eq_mul_inv]

theorem fourier : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
      ∀ η Q : ℝ, 0 < η → η ≤ 1/2 → 1 ≤ Q → Q^8 ≤ (N:ℝ) → ∀ j : Fin k → ℕ,
      ‖(((L N^2/N:ℝ):ℂ)*(∫ β in (-Q/(N : ℝ))..(Q/(N : ℝ)),
        R N η j β * P N η β * e (-(N:ℝ)*β))) - (A N η j 1 : ℂ)‖ ≤
          C * (L N / Real.sqrt Q) := by
  intro k _hk
  obtain ⟨C,hC,hg⟩ := geo_bound
  refine ⟨large k C, by unfold large; positivity, ?_⟩
  intro N hN η Q he he' hq hQ j
  have hn : 0 < (N:ℝ) := by positivity
  have hL : 0 ≤ L N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have ha := arc_error (η := η) (C := C) j hN hq hQ (fun x => hg N hN η Q x he he' hq hQ)
  have had := mul_le_mul_of_nonneg_left ha (show 0 ≤ L N/N by positivity)
  rw [A_eq hN, Complex.ofReal_mul,show (L N^2/N : ℝ) = L N/N * L N by ring,
    Complex.ofReal_mul, mul_assoc, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ L N / N)]
  exact had.trans_eq (by field_simp)
end RA
end
end

section
open RA in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.RoughRealArcLogConvolutionExpansion
 : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, 16 ≤ N → ∀ η Q : ℝ, 0 < η → η ≤ 1/2 → (k : ℝ) * η ≤ 1 →
      1 ≤ Q → Q^8 ≤ (N : ℝ) →
    ∀ j : Fin k → ℕ,
    let L := Real.log N
    let B := (Finset.Icc 1 N).filter (fun p : ℕ => Nat.Prime p ∧ (N : ℝ)^η ≤ (p : ℝ))
    let T := (Fintype.piFinset (fun _ : Fin k => B)).filter (fun p : Fin k → ℕ => (∏ i, p i) ≤ N)
    let R := fun β : ℝ => ∑ p ∈ T,
      ((∏ i, (Real.log (p i) / L) ^ (1 + j i) : ℝ) : ℂ) * e (((∏ i, p i : ℕ) : ℝ) * β)
    let P := fun β : ℝ => ∑ p ∈ B, ((Real.log p / L : ℝ) : ℂ) * e ((p : ℝ) * β)
    let I := ∫ β in (-Q/(N : ℝ))..(Q/(N : ℝ)), R β * P β * e (-(N : ℝ) * β)
    let Y := 1 - (k : ℝ) * η
    let D := fun r : Fin k → ℕ => k - 1 + ∑ i, r i
    let W := fun r : Fin k → ℕ =>
      ∏ i, (((j i).descFactorial (r i) : ℝ) * η ^ (j i - r i))
    let M := ∑ r ∈ Fintype.piFinset (fun i : Fin k => Finset.range (j i + 1)), W r *
      ((∑ s ∈ Finset.range (D r + 1),
         (Y^s / (s.factorial : ℝ)) * (-(L⁻¹))^(D r - s)) -
       (N : ℝ)^(-Y) * (-(L⁻¹))^(D r))
    ‖(((L^2 / (N : ℝ) : ℝ) : ℂ) * I) - (M : ℂ)‖ ≤
      C * ((N : ℝ)^(-η/3) + L / Real.sqrt Q)) := by
  intro e₁ k hk
  obtain ⟨C,hC,hs⟩ := RA.single_bound
  obtain ⟨D,hD,happrox⟩ := model_approx hC hs k hk
  obtain ⟨E,hE,hf⟩ := RA.fourier k hk
  refine ⟨D+E, by positivity, ?_⟩
  intro N hN η Q he he' hη hQ hQ' j L₁ B₁ T₁ R₁ P₁ I₁ Y D₁ W₁ M
  have hn : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hl : 0 < L N := Real.log_pos hn
  have hexp : (N:ℝ)^(-Y) = Real.exp (-(L N)*Y) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hn), L, mul_neg, neg_mul]
  have hm : M = model (L N) η j (1 - (k:ℝ)*η) := by
    unfold M
    rw [hexp]
    rfl
  have hm' : ‖(A N η j 1 : ℂ) - (M : ℂ)‖ ≤ D * (N:ℝ)^(-η/3) := by
    rw [hm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact happrox N hN η 1 he he' hη le_rfl j
  have h₁ : ‖(((L₁^2/N : ℝ) : ℂ) * I₁) - (A N η j 1 : ℂ)‖ ≤ E * (L N / Real.sqrt Q) :=
    hf N hN η Q he he' hQ hQ' j
  refine (norm_sub_le_norm_sub_add_norm_sub _ (A N η j 1 : ℂ) _).trans
    ((add_le_add h₁ hm').trans ?_)
  change E * (L N / Real.sqrt Q) + D * (N:ℝ)^(-η/3) ≤
    (D+E) * ((N:ℝ)^(-η/3) + L N / Real.sqrt Q)
  rw [mul_add, add_comm (E * _)]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE.le) (by positivity))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD.le) (by positivity))
end
