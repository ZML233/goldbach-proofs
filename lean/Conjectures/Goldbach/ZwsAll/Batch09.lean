import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.Goldbach.ZwsAll.Batch04
import Conjectures.Goldbach.ZwsAll.BetaSharp
import Conjectures.Goldbach.ZwsAll.Batch07

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- Chen.Estimates.Common.ReciprocalMangoldt -/
section
noncomputable section
namespace SignedReflection.Reciprocal
open Real Finset
open scoped ArithmeticFunction

variable {m : ℕ} {a b : ℝ}

set_option maxHeartbeats 600000 in
lemma factorial_identity (m : ℕ) :
    (∑ d ∈ Ioc 0 m, ((m/d:ℕ):ℝ) * Λ d) = ∑ n ∈ Ioc 0 m, log n := by
  have he (d : ℕ) :
      ((m/d:ℕ):ℝ)*Λ d = ∑ n ∈ Ioc 0 m, if d ∣ n then Λ d else 0 := by
    have hs : (Ioc 0 m).filter (fun n => d ∣ n) =
        (range m.succ).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
      ext n
      simp only [mem_filter, mem_range,mem_Ioc,Nat.lt_succ_iff,Nat.pos_iff_ne_zero]
      tauto
    rw [← sum_filter,sum_const,nsmul_eq_mul,hs,Nat.card_multiples']
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨h,h'⟩ := mem_Ioc.mp hn
  have hs : (Ioc 0 m).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    rw [mem_filter,mem_Ioc,Nat.mem_divisors]
    exact ⟨fun hs => ⟨hs.2,h.ne'⟩, fun hd =>
      ⟨⟨Nat.pos_of_dvd_of_pos hd.1 h,(Nat.le_of_dvd h hd.1).trans h'⟩,hd.1⟩⟩
  rw [← sum_filter,hs,ArithmeticFunction.vonMangoldt_sum]

set_option maxHeartbeats 600000 in
def mangoldtMoment (m : ℕ) := ∑ d ∈ Ioc 0 m, Λ d / d

set_option maxHeartbeats 600000 in
lemma mangoldtMoment_lower (hm : 0 < m) : log m - 1 ≤ mangoldtMoment m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ hm'
  rw [mul_sub,mul_one,mangoldtMoment,mul_sum]
  apply (le_sum_log_nat m).trans
  rw [← factorial_identity]
  refine sum_le_sum fun d hd => ?_
  have hd₀ := (mem_Ioc.mp hd).1
  have hd' : (0:ℝ) < d := by exact_mod_cast hd₀
  rw [← mul_div_assoc,le_div_iff₀ hd']
  have h : (↑(m/d:ℕ):ℝ)*d ≤ m := by exact_mod_cast Nat.div_mul_le_self m d
  linarith only [mul_le_mul_of_nonneg_right h (ArithmeticFunction.vonMangoldt_nonneg (n := d))]

set_option maxHeartbeats 600000 in
lemma mangoldtMoment_upper (hm : 65536 ≤ m) : mangoldtMoment m ≤ log m + 0.8 := by
  have h : (65536:ℝ) ≤ m := by exact_mod_cast hm
  have hm' : (0:ℝ) < m := by linarith
  have hm₁ : (1:ℝ) ≤ m := by linarith
  have hl : log m ≤ 0.1 * √m := by
    have hs : 256 ≤ √(m:ℝ) := (le_sqrt (by norm_num) hm'.le).mpr (by linarith)
    have hs' := log_le_sub_one_of_pos (show 0 < √(m:ℝ)/128 by positivity)
    rw [log_div (by positivity) (by norm_num),log_sqrt hm'.le, show (128:ℝ) = 2^7 by norm_num,
      log_pow] at hs'
    push_cast at hs'
    linarith only [hs,hs',log_two_lt_d9]
  have hp : Chebyshev.psi m ≤ 1.6*m := by
    have hp := Chebyshev.psi_le hm₁
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow] at hp
    push_cast at hp
    linarith only [hp,mul_le_mul_of_nonneg_right hl (sqrt_nonneg (m:ℝ)),
      mul_le_mul_of_nonneg_right log_two_lt_d9.le hm'.le,sq_sqrt hm'.le,hm']
  have hs := sum_log_le hm₁
  rw [Nat.floor_natCast] at hs
  have he : (m:ℝ)*mangoldtMoment m ≤ (∑ n ∈ Ioc 0 m, log n) + Chebyshev.psi m := by
    rw [mangoldtMoment,mul_sum,← factorial_identity,Chebyshev.psi,Nat.floor_natCast,← sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    have hd₀ := (mem_Ioc.mp hd).1
    have hd' : (0:ℝ) < d := by exact_mod_cast hd₀
    have hdiv : (m:ℝ) ≤ d*((↑(m/d:ℕ):ℝ)+1) := by exact_mod_cast (Nat.lt_mul_div_succ m hd₀).le
    rw [← mul_div_assoc,div_le_iff₀ hd']
    linarith only [mul_le_mul_of_nonneg_right hdiv (ArithmeticFunction.vonMangoldt_nonneg (n := d))]
  apply le_of_mul_le_mul_left _ hm'
  have hx : √(m:ℝ) ≤ m := by nlinarith only [sq_sqrt hm'.le,h]
  linarith only [he,hp,hs,hl,hx,h]

set_option maxHeartbeats 600000 in
lemma square_sum (ha : 17 ≤ a) (hab : a ≤ b) :
    (∑ d ∈ Ioc ⌊exp a⌋₊ ⌊exp b⌋₊, Λ d / d) ≤ b-a+1.9 := by
  have hx : 65536 ≤ ⌊exp a⌋₊ := by
    apply Nat.le_floor
    norm_num
    apply (log_le_iff_le_exp (by norm_num)).mp
    rw [show (65536:ℝ) = 2^16 by norm_num,log_pow]
    push_cast
    linarith only [ha,log_two_lt_d9]
  have hsub := Nat.floor_mono (exp_le_exp.mpr hab)
  have h₁ := mangoldtMoment_lower (show 0 < ⌊exp a⌋₊ by omega)
  have h₂ := mangoldtMoment_upper (hx.trans hsub)
  have h₃ : log ⌊exp b⌋₊ ≤ b := (log_le_iff_le_exp
    (by exact_mod_cast (show 0 < ⌊exp b⌋₊ by omega))).mpr (Nat.floor_le (exp_pos _).le)
  have h₄ : a - 0.1 ≤ log ⌊exp a⌋₊ := by
    have h₀ : (65536:ℝ) ≤ ⌊exp a⌋₊ := by exact_mod_cast hx
    have h := log_le_sub_one_of_pos (show 0 < exp a/(⌊exp a⌋₊:ℝ) by
      exact div_pos (exp_pos _) (by linarith))
    rw [log_div (exp_pos _).ne' (by linarith),log_exp] at h
    have hh : exp a/(⌊exp a⌋₊:ℝ) ≤ 1.1 :=
      (div_le_iff₀ (by linarith : (0:ℝ)<⌊exp a⌋₊)).mpr (by linarith [Nat.lt_floor_add_one (exp a)])
    linarith only [hh,h]
  have hd : Ioc 0 ⌊exp b⌋₊ \ Ioc 0 ⌊exp a⌋₊ = Ioc ⌊exp a⌋₊ ⌊exp b⌋₊ := by
    ext n; simp only [mem_sdiff,mem_Ioc]; omega
  rw [← hd,sum_sdiff_eq_sub (Ioc_subset_Ioc_right hsub)]
  unfold mangoldtMoment at h₁ h₂
  linarith only [h₁,h₂,h₃,h₄]

end SignedReflection.Reciprocal
end
end

/- Chen.Estimates.Common.ReciprocalPowers -/
section
noncomputable section
namespace SignedReflection.Reciprocal
open Real Finset SpectralChen.Intervals.Rows.Ordered
open scoped ArithmeticFunction
variable {u v : ℝ} {p : ℕ}

set_option maxHeartbeats 800000 in
private lemma exp_saving (hu : 35.8 ≤ u) : exp (-u/6) ≤ 0.003 := by
  have hh : 340 ≤ exp (u/6) := calc
    _ ≤ (2.7:ℝ)^5 * (1+0.96+0.96^2/2) := by norm_num
    _ ≤ (exp 1)^5 * exp 0.96 := by
      gcongr
      · linarith only [exp_one_gt_d9]
      · have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.96) 3
        norm_num [sum_range_succ] at h
        linarith only [h]
    _ = exp (↑(5:ℕ)*1+0.96) := by rw [exp_add,exp_nat_mul]
    _ ≤ _ := exp_le_exp.mpr (by norm_num; linarith only [hu])
  rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith only [hh]

set_option maxHeartbeats 800000 in
private lemma geometric_factor (hp : p.Prime) : exp (-log p/3) ≤ 0.8 := by
  have h : 0.23 ≤ log p/3 := by
    have ht := log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hp.two_le : (2:ℝ) ≤ p)
    linarith only [ht,log_two_gt_d9]
  have hh := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.23) 3).trans (exp_le_exp.mpr h)
  norm_num [sum_range_succ] at hh
  rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith only [hh]

set_option maxHeartbeats 800000 in
def highPower (p k : ℕ) : ℝ := 0.003 * (log p / p) * 0.8^k

set_option maxHeartbeats 800000 in
private lemma high_pos (p k : ℕ) : 0 ≤ highPower p k := by
  have := log_natCast_nonneg p
  unfold highPower
  positivity

set_option maxHeartbeats 800000 in
private lemma power_saving (hu : 35.8 ≤ u) (hp : p.Prime) (k : ℕ)
    (h : u < log (↑(p^(k+3):ℕ):ℝ)) :
    Powers.error (p^(k+3)) ≤ highPower p k := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hp₀ := hp.pos
  have hn : 0 < (↑(p^(k+3):ℕ):ℝ) := by positivity
  have ho : 1/√(↑(p^(k+3):ℕ):ℝ) ≤ exp (-u/6) * (1/(p:ℝ)) * exp (-log p/3)^k := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_div one_ne_zero (by positivity),log_one,log_sqrt hn.le,log_mul (by positivity)
      (by positivity),log_pow,log_mul (by positivity) (by positivity),log_exp,log_exp,
      log_div one_ne_zero hp'.ne', log_one,Nat.cast_pow,log_pow]
    rw [Nat.cast_pow,log_pow] at h
    push_cast at h ⊢
    linarith only [h]
  unfold Powers.error
  split
  · exact high_pos _ _
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),ArithmeticFunction.vonMangoldt_apply_prime hp]
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_right (exp_saving hu)
    (by positivity : 0 ≤ 1/(p:ℝ))) (pow_le_pow_left₀ (exp_pos _).le (geometric_factor hp) k)
      (by positivity) (by positivity)
  unfold highPower
  have h₂ := mul_le_mul_of_nonneg_left (ho.trans h₁) (log_natCast_nonneg p)
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [h₂]

set_option maxHeartbeats 800000 in
private lemma sum_delta {m : ℕ} (s : Finset ℕ) (f : ℕ → ℝ) (idx : ℕ → ℕ)
    (hf : ∀ k, 0 ≤ f k) :
    (∑ n ∈ range (m+1), ∑ k ∈ s, if n = idx k then f k else 0) ≤ ∑ k ∈ s, f k := by
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [sum_ite_eq']
  split
  · exact le_rfl
  · exact hf k

set_option maxHeartbeats 800000 in
lemma power_cost_fine (hu : 35.8 ≤ u) (hv : u ≤ v) :
    (∑ n ∈ range (⌊exp v⌋₊+1), if u < log n then Powers.error n else 0) ≤
      (v-u)/2 + 1.9 + 0.01*v := by
  let m := ⌊exp v⌋₊
  let M := ⌊exp (v/3)⌋₊
  let I := Ioc ⌊exp (u/2)⌋₊ ⌊exp (v/2)⌋₊
  let sq := fun n : ℕ => ∑ d ∈ I, if n = d^2 then Λ d / d else 0
  let big := fun n : ℕ => ∑ p ∈ Powers.bases M,
    ∑ k ∈ range m, if n = p^(k+3) then highPower p k else 0
  have hsq (d : ℕ) : 0 ≤ Λ d / d :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hs₀ (n : ℕ) : 0 ≤ sq n := sum_nonneg fun d _ => ite_nonneg (hsq d) le_rfl
  have hb₀ (n : ℕ) : 0 ≤ big n :=
    sum_nonneg fun p _ => sum_nonneg fun k _ => ite_nonneg (high_pos p k) le_rfl
  have point (n : ℕ) (hn : n ∈ range (m+1)) :
      (if u < log n then Powers.error n else 0) ≤ sq n + big n := by
    have hpos := add_nonneg (hs₀ n) (hb₀ n)
    split
    case isFalse => exact hpos
    rename_i hlog
    by_cases h : Powers.error n = 0
    · rwa [h]
    have hnp : ¬ n.Prime := fun hp => h (ite_eq_left hp)
    have hvn : Λ n ≠ 0 := fun he => h (by simp [Powers.error,he])
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hvn)
    have hk₂ : 2 ≤ k := by
      by_contra! hlt
      have he : k = 1 := by omega
      exact hnp (by simpa [he] using hp)
    have hn' : p^k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hn)
    have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
    have hp₀ := hp.pos
    have hupper := (log_le_iff_le_exp (by positivity : 0 < (↑(p^k:ℕ):ℝ))).mpr
      ((Nat.cast_le.mpr hn').trans (Nat.floor_le (exp_pos v).le))
    rw [Nat.cast_pow,log_pow] at hupper
    by_cases e : k = 2
    · subst k
      rw [Nat.cast_pow,log_pow] at hlog
      push_cast at hlog hupper
      have hpi : p ∈ I := mem_Ioc.mpr ⟨(Nat.floor_lt (exp_pos _).le).mpr
        ((lt_log_iff_exp_lt hp').mp (by linarith only [hlog])),
        Nat.le_floor ((log_le_iff_le_exp hp').mp (by linarith only [hupper]))⟩
      apply le_add_of_le_of_nonneg _ (hb₀ _)
      refine le_trans ?_ (single_le_sum (f := fun d => if p^2 = d^2 then Λ d / d else 0)
        (fun d _ => ite_nonneg (hsq d) le_rfl) hpi)
      rw [Powers.error,ite_eq_right hnp,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
        Nat.cast_pow,sqrt_sq hp'.le,ite_eq_left rfl]
    have hk₃ : 3 ≤ k := by omega
    have hpm : p ∈ Powers.bases M := by
      have he : (3:ℝ) ≤ k := by exact_mod_cast hk₃
      have hl : log p ≤ v/3 := by
        linarith only [hupper,mul_le_mul_of_nonneg_right he (log_natCast_nonneg p)]
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,Nat.le_floor
        ((log_le_iff_le_exp hp').mp hl)⟩,hp⟩
    have hkm : k-3 ∈ range m := mem_range.mpr (by have := Nat.lt_pow_self (n:=k) hp.one_lt; omega)
    apply le_add_of_nonneg_of_le (hs₀ _) _
    let term (q j : ℕ) := if p^k = q^(j+3) then highPower q j else 0
    have ht (q j : ℕ) : 0 ≤ term q j := ite_nonneg (high_pos q j) le_rfl
    refine le_trans ?_ (single_le_sum (f := fun q => ∑ j ∈ range m, term q j)
      (fun q _ => sum_nonneg fun j _ => ht q j) hpm)
    refine le_trans ?_ (single_le_sum (f := term p) (fun j _ => ht p j) hkm)
    have h := power_saving hu hp (k-3) (by rwa [Nat.sub_add_cancel hk₃])
    rw [Nat.sub_add_cancel hk₃] at h
    simpa only [term,Nat.sub_add_cancel hk₃,ite_true] using h
  have h₁ : (∑ n ∈ range (m+1), sq n) ≤ v/2-u/2+1.9 :=
    (sum_delta I (fun d => Λ d/d) (fun d => d^2) hsq).trans
      (square_sum (by linarith) (by linarith))
  have h₂ : (∑ n ∈ range (m+1), big n) ≤ 0.01*v := by
    unfold big
    rw [sum_comm]
    have hj (p : ℕ) (_ : p ∈ Powers.bases M) :
        (∑ n ∈ range (m+1), ∑ k ∈ range m, if n = p^(k+3) then highPower p k else 0)
          ≤ 0.015*(log p/p) := by
      apply le_trans (sum_delta _ (highPower p) (fun k => p^(k+3)) (high_pos p))
      unfold highPower
      rw [← mul_sum,geom_sum_eq (by norm_num : (0.8:ℝ) ≠ 1)]
      have h : ((0.8:ℝ)^m-1)/(0.8-1) ≤ 5 := by
        rw [div_le_iff_of_neg (by norm_num : (0.8:ℝ)-1 < 0)]
        linarith only [show 0 ≤ (0.8:ℝ)^m by positivity]
      linarith only [mul_le_mul_of_nonneg_left h (div_nonneg (log_natCast_nonneg p)
        (Nat.cast_nonneg p))]
    have hM : 0 < M := Nat.floor_pos.mpr (one_le_exp_iff.mpr (by linarith))
    have hlog : log M ≤ v/3 := (log_le_iff_le_exp (by exact_mod_cast hM)).mpr
      (Nat.floor_le (exp_pos _).le)
    apply le_trans (sum_le_sum hj)
    rw [← mul_sum]
    linarith only [Powers.avg M hM,hlog]
  apply le_trans (sum_le_sum point)
  rw [sum_add_distrib]
  linarith only [h₁,h₂]

set_option maxHeartbeats 800000 in
theorem power_cost (hu : 35.8 ≤ u) (hv : u ≤ v) (hv' : v ≤ 1.81*u) :
    (∑ n ∈ range (⌊exp v⌋₊+1), if u < log n then Powers.error n else 0) ≤ 0.53*u := by
  linarith only [power_cost_fine hu hv,hu,hv']

end SignedReflection.Reciprocal
end
end

/- SpectralChen.Reflection.GlobalOrderedMiddlePower -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Middle
open Real Finset SignedReflection.Reciprocal
open scoped ArithmeticFunction
variable {u v a b : ℝ} {p : ℕ}

set_option maxHeartbeats 800000 in
lemma square_sum (ha : 9.5 ≤ a) (hb : 12 ≤ b) (hab : a ≤ b) :
    (∑ d ∈ Ioc ⌊exp a⌋₊ ⌊exp b⌋₊, Λ d / d) ≤ b-a+1.9 := by
  have hy : 65536 ≤ ⌊exp b⌋₊ := by
    apply Nat.le_floor
    norm_num
    apply (log_le_iff_le_exp (by norm_num)).mp
    rw [show (65536:ℝ) = 2^16 by norm_num,log_pow]
    push_cast
    linarith only [hb,log_two_lt_d9]
  have hx : 8192 ≤ ⌊exp a⌋₊ := by
    apply Nat.le_floor
    norm_num
    apply (log_le_iff_le_exp (by norm_num)).mp
    rw [show (8192:ℝ) = 2^13 by norm_num,log_pow]
    push_cast
    linarith only [ha,log_two_lt_d9]
  have hsub := Nat.floor_mono (exp_le_exp.mpr hab)
  have h₁ := mangoldtMoment_lower (show 0 < ⌊exp a⌋₊ by omega)
  have h₂ := mangoldtMoment_upper hy
  have h₃ : log ⌊exp b⌋₊ ≤ b := (log_le_iff_le_exp
    (by exact_mod_cast (show 0 < ⌊exp b⌋₊ by omega))).mpr (Nat.floor_le (exp_pos _).le)
  have h₄ : a - 0.1 ≤ log ⌊exp a⌋₊ := by
    have h₀ : (8192:ℝ) ≤ ⌊exp a⌋₊ := by exact_mod_cast hx
    have h := log_le_sub_one_of_pos (show 0 < exp a/(⌊exp a⌋₊:ℝ) by
      exact div_pos (exp_pos _) (by linarith))
    rw [log_div (exp_pos _).ne' (by linarith),log_exp] at h
    have hh : exp a/(⌊exp a⌋₊:ℝ) ≤ 1.1 :=
      (div_le_iff₀ (by linarith : (0:ℝ)<⌊exp a⌋₊)).mpr (by linarith [Nat.lt_floor_add_one (exp a)])
    linarith only [hh,h]
  have hd : Ioc 0 ⌊exp b⌋₊ \ Ioc 0 ⌊exp a⌋₊ = Ioc ⌊exp a⌋₊ ⌊exp b⌋₊ := by
    ext n; simp only [mem_sdiff,mem_Ioc]; omega
  rw [← hd,sum_sdiff_eq_sub (Ioc_subset_Ioc_right hsub)]
  unfold mangoldtMoment at h₁ h₂
  linarith only [h₁,h₂,h₃,h₄]

set_option maxHeartbeats 800000 in
private lemma exp_saving (hu : 19 ≤ u) : exp (-u/6) ≤ 0.05 := by
  have hh : 20 ≤ exp (u/6) := calc
    _ ≤ (2.718:ℝ)^3 := by norm_num
    _ ≤ (exp 1)^3 := pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) 3
    _ ≤ _ := by rw [← exp_nat_mul,exp_le_exp]; norm_num; linarith
  rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith only [hh]

set_option maxHeartbeats 800000 in
private lemma geometric_factor (hp : p.Prime) : exp (-log p/3) ≤ 0.8 := by
  have h : 0.23 ≤ log p/3 := by
    have ht := log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hp.two_le : (2:ℝ) ≤ p)
    linarith only [ht,log_two_gt_d9]
  have hh := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.23) 3).trans (exp_le_exp.mpr h)
  norm_num [sum_range_succ] at hh
  rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith only [hh]

set_option maxHeartbeats 800000 in
def highPower (p k : ℕ) : ℝ := 0.05 * (log p / p) * 0.8^k

set_option maxHeartbeats 800000 in
private lemma high_pos (p k : ℕ) : 0 ≤ highPower p k := by
  have := log_natCast_nonneg p
  unfold highPower
  positivity

set_option maxHeartbeats 800000 in
private lemma power_saving (hu : 19 ≤ u) (hp : p.Prime) (k : ℕ)
    (h : u < log (↑(p^(k+3):ℕ):ℝ)) :
    Powers.error (p^(k+3)) ≤ highPower p k := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hp₀ := hp.pos
  have hn : 0 < (↑(p^(k+3):ℕ):ℝ) := by positivity
  have ho : 1/√(↑(p^(k+3):ℕ):ℝ) ≤ exp (-u/6) * (1/(p:ℝ)) * exp (-log p/3)^k := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_div one_ne_zero (by positivity),log_one,log_sqrt hn.le,log_mul (by positivity)
      (by positivity),log_pow,log_mul (by positivity) (by positivity),log_exp,log_exp,
      log_div one_ne_zero hp'.ne', log_one,Nat.cast_pow,log_pow]
    rw [Nat.cast_pow,log_pow] at h
    push_cast at h ⊢
    linarith only [h]
  unfold Powers.error
  split
  · exact high_pos _ _
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),ArithmeticFunction.vonMangoldt_apply_prime hp]
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_right (exp_saving hu)
    (by positivity : 0 ≤ 1/(p:ℝ))) (pow_le_pow_left₀ (exp_pos _).le (geometric_factor hp) k)
      (by positivity) (by positivity)
  unfold highPower
  have h₂ := mul_le_mul_of_nonneg_left (ho.trans h₁) (log_natCast_nonneg p)
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [h₂]

set_option maxHeartbeats 800000 in
private lemma sum_delta {m : ℕ} (s : Finset ℕ) (f : ℕ → ℝ) (idx : ℕ → ℕ)
    (hf : ∀ k, 0 ≤ f k) :
    (∑ n ∈ range (m+1), ∑ k ∈ s, if n = idx k then f k else 0) ≤ ∑ k ∈ s, f k := by
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [sum_ite_eq']
  split
  · exact le_rfl
  · exact hf k

set_option maxHeartbeats 800000 in
lemma power_cost_fine (hu : 19 ≤ u) (hv₀ : 24 ≤ v) (hv : u ≤ v) :
    (∑ n ∈ range (⌊exp v⌋₊+1), if u < log n then Powers.error n else 0) ≤
      (v-u)/2 + 1.9 + 0.17*v := by
  let m := ⌊exp v⌋₊
  let M := ⌊exp (v/3)⌋₊
  let I := Ioc ⌊exp (u/2)⌋₊ ⌊exp (v/2)⌋₊
  let sq := fun n : ℕ => ∑ d ∈ I, if n = d^2 then Λ d / d else 0
  let big := fun n : ℕ => ∑ p ∈ Powers.bases M,
    ∑ k ∈ range m, if n = p^(k+3) then highPower p k else 0
  have hsq (d : ℕ) : 0 ≤ Λ d / d :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hs₀ (n : ℕ) : 0 ≤ sq n := sum_nonneg fun d _ => ite_nonneg (hsq d) le_rfl
  have hb₀ (n : ℕ) : 0 ≤ big n :=
    sum_nonneg fun p _ => sum_nonneg fun k _ => ite_nonneg (high_pos p k) le_rfl
  have point (n : ℕ) (hn : n ∈ range (m+1)) :
      (if u < log n then Powers.error n else 0) ≤ sq n + big n := by
    have hpos := add_nonneg (hs₀ n) (hb₀ n)
    split
    case isFalse => exact hpos
    rename_i hlog
    by_cases h : Powers.error n = 0
    · rwa [h]
    have hnp : ¬ n.Prime := fun hp => h (ite_eq_left hp)
    have hvn : Λ n ≠ 0 := fun he => h (by simp [Powers.error,he])
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hvn)
    have hk₂ : 2 ≤ k := by
      by_contra! hlt
      have he : k = 1 := by omega
      exact hnp (by simpa [he] using hp)
    have hn' : p^k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hn)
    have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
    have hp₀ := hp.pos
    have hupper := (log_le_iff_le_exp (by positivity : 0 < (↑(p^k:ℕ):ℝ))).mpr
      ((Nat.cast_le.mpr hn').trans (Nat.floor_le (exp_pos v).le))
    rw [Nat.cast_pow,log_pow] at hupper
    by_cases e : k = 2
    · subst k
      rw [Nat.cast_pow,log_pow] at hlog
      push_cast at hlog hupper
      have hpi : p ∈ I := mem_Ioc.mpr ⟨(Nat.floor_lt (exp_pos _).le).mpr
        ((lt_log_iff_exp_lt hp').mp (by linarith only [hlog])),
        Nat.le_floor ((log_le_iff_le_exp hp').mp (by linarith only [hupper]))⟩
      apply le_add_of_le_of_nonneg _ (hb₀ _)
      refine le_trans ?_ (single_le_sum (f := fun d => if p^2 = d^2 then Λ d / d else 0)
        (fun d _ => ite_nonneg (hsq d) le_rfl) hpi)
      rw [Powers.error,ite_eq_right hnp,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
        Nat.cast_pow,sqrt_sq hp'.le,ite_eq_left rfl]
    have hk₃ : 3 ≤ k := by omega
    have hpm : p ∈ Powers.bases M := by
      have he : (3:ℝ) ≤ k := by exact_mod_cast hk₃
      have hl : log p ≤ v/3 := by
        linarith only [hupper,mul_le_mul_of_nonneg_right he (log_natCast_nonneg p)]
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,Nat.le_floor
        ((log_le_iff_le_exp hp').mp hl)⟩,hp⟩
    have hkm : k-3 ∈ range m := mem_range.mpr (by have := Nat.lt_pow_self (n:=k) hp.one_lt; omega)
    apply le_add_of_nonneg_of_le (hs₀ _) _
    let term (q j : ℕ) := if p^k = q^(j+3) then highPower q j else 0
    have ht (q j : ℕ) : 0 ≤ term q j := ite_nonneg (high_pos q j) le_rfl
    refine le_trans ?_ (single_le_sum (f := fun q => ∑ j ∈ range m, term q j)
      (fun q _ => sum_nonneg fun j _ => ht q j) hpm)
    refine le_trans ?_ (single_le_sum (f := term p) (fun j _ => ht p j) hkm)
    have h := power_saving hu hp (k-3) (by rwa [Nat.sub_add_cancel hk₃])
    rw [Nat.sub_add_cancel hk₃] at h
    simpa only [term,Nat.sub_add_cancel hk₃,ite_true] using h
  have h₁ : (∑ n ∈ range (m+1), sq n) ≤ v/2-u/2+1.9 :=
    (sum_delta I (fun d => Λ d/d) (fun d => d^2) hsq).trans
      (square_sum (by linarith) (by linarith) (by linarith))
  have h₂ : (∑ n ∈ range (m+1), big n) ≤ 0.17*v := by
    unfold big
    rw [sum_comm]
    have hj (p : ℕ) (_ : p ∈ Powers.bases M) :
        (∑ n ∈ range (m+1), ∑ k ∈ range m, if n = p^(k+3) then highPower p k else 0)
          ≤ 0.25*(log p/p) := by
      apply le_trans (sum_delta _ (highPower p) (fun k => p^(k+3)) (high_pos p))
      unfold highPower
      rw [← mul_sum,geom_sum_eq (by norm_num : (0.8:ℝ) ≠ 1)]
      have h : ((0.8:ℝ)^m-1)/(0.8-1) ≤ 5 := by
        rw [div_le_iff_of_neg (by norm_num : (0.8:ℝ)-1 < 0)]
        linarith only [show 0 ≤ (0.8:ℝ)^m by positivity]
      linarith only [mul_le_mul_of_nonneg_left h (div_nonneg (log_natCast_nonneg p)
        (Nat.cast_nonneg p))]
    have hM : 0 < M := Nat.floor_pos.mpr (one_le_exp_iff.mpr (by linarith))
    have hlog : log M ≤ v/3 := (log_le_iff_le_exp (by exact_mod_cast hM)).mpr
      (Nat.floor_le (exp_pos _).le)
    apply le_trans (sum_le_sum hj)
    rw [← mul_sum]
    linarith only [Powers.avg M hM,hlog,hv₀]
  apply le_trans (sum_le_sum point)
  rw [sum_add_distrib]
  linarith only [h₁,h₂]

set_option maxHeartbeats 800000 in
theorem power_cost (hu : 19 ≤ u) (hv₀ : 24 ≤ v) (hv : u ≤ v) (hv' : v ≤ 1.7*u) :
    (∑ n ∈ range (⌊exp v⌋₊+1), if u < log n then Powers.error n else 0) ≤ 0.75*u := by
  linarith only [power_cost_fine hu hv₀ hv,hu,hv']

end SpectralChen.Intervals.Rows.Ordered.Middle
end
end

/- SpectralChen.Reflection.GlobalOrderedZeros -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Zeros
open Real MeasureTheory SmoothingLimit

theorem critical {u v : ℝ} (hu : 1500 ≤ u) (hv : 3/2 ≤ v/u) (hv' : v/u ≤ 2)
    {q : ℕ} (hq : 0 < q) (τ : ℝ) :
    spectrum_bound q τ (log (v/u)) (2/u) (4/u+5/u^2) ≤
      log ((q:ℝ)*(4+|τ|)) + 11 := by
  let H := log (v/u)
  let a := 2/u
  let b := 4/u+5/u^2
  let x := a/H
  let y := max x (b/a)
  let J := H*x + a*log (y/x) + b/y
  have hu0 : 0 < u := by linarith
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/750 := (div_le_iff₀ hu0).mpr (by linarith)
  have hb : 0 < b := by unfold b; positivity
  have hH : 1/4 ≤ H := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (3/2:ℝ)⁻¹)
    rw [log_inv] at h
    exact le_trans (by norm_num at h; linarith) (log_le_log (by norm_num) hv)
  have hH' : H ≤ 3/4 :=
    (log_le_log (by linarith : 0 < v/u) hv').trans (by linarith [log_two_lt_d9])
  have h0 : 0 < H := by linarith
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := hx.trans_le (le_max_left _ _)
  have hy' : y ≤ 3 := by
    refine max_le ((div_le_iff₀ h0).mpr (by linarith)) ((div_le_iff₀ ha).mpr ?_)
    unfold b a
    field_simp
    linarith
  have ht : b / y ≤ a := (div_le_iff₀ hy).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp (le_max_right _ _))
  have hm : a*log (y/x) ≤ 0.085 := by
    have hl := log_le_sub_one_of_pos (by positivity : 0 < y/x/2^5)
    rw [log_div (by positivity) (by norm_num),log_pow] at hl
    norm_num at hl
    have he : a * (y/x/32) = y*H/32 := by unfold x; field_simp
    have h := mul_le_mul_of_nonneg_left
      (show log (y/x) ≤ y/x/32+4 by linarith [log_two_lt_d9]) ha.le
    rw [mul_add,he] at h
    linarith [mul_le_mul hy' hH' h0.le (by norm_num)]
  have hj : J ≤ 0.1 := by
    have he : H*x = a := by unfold x; field_simp
    unfold J
    linarith
  have hl : log (1+y/4) ≤ 1 := by linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+y/4)]
  have hl0 := log_nonneg (by linarith : 1 ≤ 1+y/4)
  have hjl := mul_le_mul hj hl hl0 (by norm_num)
  have hp := add_nonneg (log_natCast_nonneg q) (log_nonneg (by linarith [abs_nonneg τ] :
    1 ≤ 4+|τ|))
  rw [log_mul hq0.ne' (by positivity)]
  change (0.637 * J + H)*(log q + log (4+|τ|)) + 13*H + 0.887*J +
    0.637*(J*log (1+y/4)+b/y) ≤ _
  linarith only [mul_le_mul_of_nonneg_right
    (show 0.637 * J + H ≤ 1 by linarith) hp,hH',hj,hjl,ht,ha']

theorem trivial {u A B v : ℝ} (hu : 1500 ≤ u) (huA : u < A) (hAB : A ≤ B)
    (hBv : B < v) (hv : v/u ≤ 2) (τ : ℝ) {z : ℂ} {j : ℕ} (hz : z.re ≤ -(2*(j:ℝ))) :
    ‖smoothlimit_laplace (smoothlimit_window u A B v τ) z‖ ≤ (1/2:ℝ)^j := by
  have hu0 : 0 < u := by linarith
  have huv : u < v := by linarith
  let c := (1/2:ℝ)^j / u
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
      have he : exp ((-((1/2:ℂ)+(τ:ℂ)*Complex.I) * (x:ℂ)).re) ≤ 1 := by
        rw [exp_le_one_iff]
        norm_num
        linarith [hx.1]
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

theorem window {u A B v : ℝ} (hu : 1500 ≤ u) (hA : A-u = 1) (hAB : A ≤ B)
    (hB : v-B = 1) (hv : 3/2 ≤ v/u) (hv' : v/u ≤ 2) (τ : ℝ)
    {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ) (smoothlimit_window u A B v τ)‖ ≤
      log ((q:ℝ)*(4+|τ|)) + 13 := by
  classical
  have hu0 : 0 < u := by linarith
  have huA : u < A := by linarith
  have hBv : B < v := by linarith
  let w := smoothlimit_window u A B v τ
  have he := smoothlimit_gm_window_formula grh hp hu0 huA hAB hBv τ
  have hc := smoothlimit_gm_window_charge grh hp hu0 huA hAB hBv τ
  have ht : ‖∑' j, smoothlimit_laplace w (GoldbachR581.dirichletTrivialZero χ j)‖ ≤ 2 := by
    have hm (j : ℕ) := trivial hu huA hAB hBv hv' τ
      (show (GoldbachR581.dirichletTrivialZero χ j).re ≤ -(2*(j:ℝ)) by
        unfold GoldbachR581.dirichletTrivialZero
        split_ifs <;> simp [Complex.mul_re])
    have hg := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have hs := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hm hg.summable
    exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hm hg.summable).trans_eq
      (hg.tsum_eq.trans (by norm_num)))
  have hz := (norm_tsum_le_tsum_norm hc.1).trans hc.2
  rw [hA,hB,show (2:ℝ)/1+2/1=4 by norm_num] at hz
  have hx := hz.trans (critical hu hv hv' (NeZero.pos q) τ)
  rw [he,ite_eq_right hq,zero_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  exact (add_le_add ht hx).trans_eq (by ring)

end SpectralChen.Intervals.Rows.Ordered.Zeros
end
end

/- SpectralChen.Reflection.GlobalOrderedPrime -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real SmoothingLimit SpectralChen.Intervals.Fourier
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)

variable (c : Cell) {q n : ℕ}

def lo := c.Y - c.h
def hi := c.U + c.h

theorem ramp (h : c.Y ≤ c.U) (x : ℝ) :
    smoothlimit_ramp c.lo c.Y c.U c.hi x = c.G x / max c.lo x := by
  have hp := c.hpos
  unfold smoothlimit_ramp G lo hi
  rw [show x-(c.Y-c.h) = x-c.Y+c.h by ring,show c.U+c.h-x = c.U-x+c.h by ring,
    show c.Y-(c.Y-c.h) = c.h by ring,add_sub_cancel_left]
  rcases le_total x c.Y with hx|hx
  · have hu : 1 ≤ (c.U-x+c.h)/c.h := (le_div_iff₀ hp).mpr (by linarith)
    rw [min_eq_left hu,max_eq_right zero_le_one,mul_one,← min_assoc,
      min_eq_left ((min_le_left _ _).trans hu)]
  have hl : 1 ≤ (x-c.Y+c.h)/c.h := (le_div_iff₀ hp).mpr (by linarith)
  rw [min_eq_left hl,max_eq_right zero_le_one,one_mul,← min_assoc,min_eq_left hl]

theorem zero_of_outside {x : ℝ} (h : ¬(c.lo < x ∧ x < c.hi)) : c.G x = 0 := by
  unfold G
  apply max_eq_left
  refine (min_le_right _ _).trans ?_
  by_cases hx : c.lo < x
  · have hu : c.hi ≤ x := le_of_not_gt fun he => h ⟨hx,he⟩
    unfold hi at hu
    exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) c.hpos.le)
  unfold lo at hx
  exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) c.hpos.le)

def weighted (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) :=
  smoothlimit_gm_coefficient χ n * smoothlimit_window c.lo c.Y c.U c.hi τ (log n)

theorem weighted_eq (h : c.Y ≤ c.U) (χ : DirichletCharacter ℂ q) (τ : ℝ)
    (hn : 0 < n) :
    c.weighted χ τ n = χ n * vonMangoldt n *
      ((c.G (log n) / max c.lo (log n):ℝ):ℂ) * Fourier.mellin τ n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [weighted,smoothlimit_gm_coefficient,smoothlimit_window,c.ramp h,mellin_eq,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0),
    Complex.ofReal_log hn'.le,Complex.ofReal_natCast,line]
  push_cast
  rw [mul_comm (Complex.log _)]
  ring

theorem weighted_finite (h : c.Y ≤ c.U) (χ : DirichletCharacter ℂ q) (τ : ℝ) :
    smoothlimit_primeSum (smoothlimit_gm_coefficient χ)
      (smoothlimit_window c.lo c.Y c.U c.hi τ) =
      ∑ n ∈ range (⌊exp c.hi⌋₊+1), c.weighted χ τ n := by
  apply tsum_eq_sum
  intro n hn
  have hp : ⌊exp c.hi⌋₊ < n := by simp at hn; omega
  have hn' : 0 < n := by omega
  have hout : ¬ (c.lo < log n ∧ log n < c.hi) := fun hs =>
    hp.not_ge (Nat.le_floor ((log_lt_iff_lt_exp (by exact_mod_cast hn' : 0 < (n:ℝ))).mp hs.2).le)
  change c.weighted χ τ n = 0
  rw [c.weighted_eq h χ τ hn',c.zero_of_outside hout,zero_div,Complex.ofReal_zero,mul_zero,zero_mul]

theorem weighted_prime (hu : 0 < c.lo) (h : c.Y ≤ c.U) (χ : DirichletCharacter ℂ q)
    (τ : ℝ) (hp : n.Prime) :
    c.weighted χ τ n =
      if (n.Prime ∧ c.lo < log n ∧ log n < c.hi) then c.smooth τ n * χ n else 0 := by
  rw [c.weighted_eq h χ τ hp.pos,vonMangoldt_apply_prime hp]
  by_cases hx : c.lo < log n ∧ log n < c.hi
  · rw [ite_eq_left ⟨hp,hx⟩,max_eq_right hx.1.le,Complex.ofReal_div,smooth]
    have hn : (log n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hu.trans hx.1).ne'
    field_simp
  simp [hx,c.zero_of_outside hx]

theorem weighted_error (hu : 0 < c.lo) (h : c.Y ≤ c.U) (χ : DirichletCharacter ℂ q)
    (τ : ℝ) (n : ℕ) :
    ‖c.weighted χ τ n -
      (if n.Prime ∧ c.lo < log n ∧ log n < c.hi then c.smooth τ n * χ n else 0)‖ ≤
      Powers.error n / c.lo := by
  by_cases hp : n.Prime
  · simp only [c.weighted_prime hu h χ τ hp,sub_self,norm_zero,Powers.error,
      ite_eq_left hp,zero_div,le_refl]
  have hΛ : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  have hz := (c.G_bounds (log n)).1
  have hh : 0 < max c.lo (log n) := hu.trans_le (le_max_left _ _)
  rw [ite_eq_right (fun he => hp he.1),sub_zero,Powers.error,ite_eq_right hp]
  by_cases hn : n = 0
  · subst n
    simp [weighted,smoothlimit_gm_coefficient]
  rw [c.weighted_eq h χ τ (Nat.pos_of_ne_zero hn),norm_mul,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hΛ,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),Fourier.mellin_norm]
  have hw : c.G (log n) / max c.lo (log n) ≤ 1 / c.lo :=
    div_le_div₀ (by norm_num) (c.G_bounds _).2 hu (le_max_left _ _)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_of_le_one_left hΛ (χ.norm_le_one _)) hw (by positivity) hΛ) (by positivity)).trans_eq ?_
  ring

theorem weighted_difference (hu : 0 < c.lo) (h : c.Y ≤ c.U) (hv : c.hi / c.lo ≤ 2)
    (χ : DirichletCharacter ℂ q) (τ : ℝ) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ)
      (smoothlimit_window c.lo c.Y c.U c.hi τ) -
      twist c.long (c.smooth τ) χ‖ ≤ 16 := by
  have hh : 0 < c.hi := by unfold lo at hu; unfold hi; linarith [c.hpos]
  let m := ⌊exp c.hi⌋₊
  have hm : 0 < m := Nat.le_floor (by simpa using one_le_exp_iff.mpr hh.le)
  rw [c.weighted_finite h,twist,long,sum_filter,hi,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun n _ =>
    c.weighted_error hu h χ τ n)).trans ?_)
  rw [← sum_div,div_le_iff₀ hu]
  have hl := log_le_log (Nat.cast_pos.mpr hm) (Nat.floor_le (exp_pos c.hi).le)
  rw [log_exp] at hl
  change (∑ i ∈ range (m+1), Powers.error i) ≤ 16*c.lo
  linarith only [Powers.sum_error m hm,hl,(div_le_iff₀ hu).mp hv]

theorem tail_T5 (grh : smoothlimit_grh) (hh : c.h = 1) (hu : 1500 ≤ c.lo)
    (h : c.Y ≤ c.U) (hv : 3/2 ≤ c.hi/c.lo) (hv' : c.hi/c.lo ≤ 2) (d : ℕ) :
    c.T5 d 1 30 := by
  classical
  intro τ f hf χ hχ
  obtain ⟨hf',hf⟩ := mem_erase.mp hf
  have : NeZero f := ⟨(Nat.pos_of_mem_divisors hf).ne'⟩
  have hb := Zeros.window hu (show c.Y-c.lo = 1 by unfold lo; linarith) h
    (show c.hi-c.U = 1 by unfold hi; linarith) hv hv' τ hf' (χ := χ) grh
    (mem_filter.mp hχ).2
  have he := c.weighted_difference (by linarith) h hv' χ τ
  rw [norm_sub_rev] at he
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he hb).trans (by linarith))

end SpectralChen.Intervals.Rows.Ordered.Cell
end
end

/- SpectralChen.Reflection.GlobalOrderedGRH -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Real SmoothingLimit

variable {N d : ℕ} {L : ℝ}

theorem infinite_T5 (grh : smoothlimit_grh) (hl : 4600 ≤ L) (d : ℕ) :
    (infinite L hl).T5 d 1 30 := by
  have hu : 1500 ≤ (infinite L hl).lo := by simp only [lo,infinite]; linarith
  have hu' : 0 < (infinite L hl).lo := by linarith
  refine (infinite L hl).tail_T5 grh rfl hu ?_ ((le_div_iff₀ hu').mpr ?_)
    ((div_le_iff₀ hu').mpr ?_) d
  all_goals simp only [lo,hi,U,infinite]; linarith

theorem infinite_price (hl : 4600 ≤ L) (hd : log d ≤ L/2) :
    Moment.price (30+1*log d) 1 ≤ (1/10)*L^2 := by
  have h0 := log_natCast_nonneg d
  have h : 30 + log d ≤ 0.51*L := by linarith
  have hs := pow_le_pow_left₀ (by linarith : 0 ≤ 30+log d) h 2
  unfold Moment.price
  nlinarith only [h,hs,hl,show 4600*L ≤ L^2 by nlinarith]

theorem infinite_joint (N d : ℕ) (hl : 4600 ≤ L) (hd : log d ≤ L/2) :
    (infinite L hl).cost N d * Moment.price (30+1*log d) 1 ≤
      L^2 * (1.16 + 2*√(exp (L/3)/d)) := by
  have hcost : 0 ≤ (infinite L hl).cost N d := sqrt_nonneg _
  refine (mul_le_mul_of_nonneg_left (infinite_price hl hd) hcost).trans
    ((mul_le_mul_of_nonneg_right (cost_bound N d hl) (by positivity : (0:ℝ) ≤ 1/10*L^2)).trans ?_)
  linarith only [sq_nonneg L,mul_nonneg (sq_nonneg L) (sqrt_nonneg (exp (L/3)/d))]

theorem infinite_error (grh : smoothlimit_grh)
    (hl : 4600 ≤ log N) (hd : d ∣ P (exp (0.19*log N))) (hc : N.Coprime d)
    (hs : (d:ℝ) ≤ √(N:ℝ)) :
    let c := infinite (log N) hl
    |c.L N (residue N d) - c.L N (reference d)| / ((N:ℝ)/6) ≤
      (3*log N / (2*√(N:ℝ))) * (log N)^2 * (1.16 + 2*√(exp (log N/3)/d)) := by
  intro c
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hl
    norm_num at hl
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hL : 0 < log N := by linarith
  have hD : 2 ≤ exp (0.19 * log N) := by linarith [add_one_le_exp (0.19*log N)]
  have hY : exp (0.19 * log N) ≤ exp (c.Y-c.h) := exp_le_exp.mpr (by
    change 0.19 * log N ≤ log N / 3 - 1
    linarith)
  have hd' : log d ≤ log N / 2 := by
    have ho := modulus_odd hd
    have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by obtain ⟨k,hk⟩ := ho; omega)
    simpa [Real.log_sqrt hN.le] using log_le_log hd0 hs
  have he := c.T8_T9 hn (infinite_z _ hl) hD hY hd hc (by norm_num) (by norm_num)
    (infinite_T5 grh hl d)
  refine (div_le_div_of_nonneg_right he (by positivity : 0 ≤ (N:ℝ)/6)).trans ?_
  trans (3*log N/(2*√(N:ℝ))) * (c.cost N d * Moment.price (30+1*log d) 1)
  · apply le_of_eq
    rw [show c.b = log N from rfl]
    have hs' := sqrt_pos.mpr hN
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring
  rw [mul_assoc (3*log N/(2*√(N:ℝ))) ((log N)^2)]
  exact mul_le_mul_of_nonneg_left (infinite_joint N d hl hd') (by positivity)

end SpectralChen.Intervals.Rows.Ordered.Cell
end
end

/- SpectralChen.Reflection.GlobalOrderedTrivialCost -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift
open Real MeasureTheory SmoothingLimit

theorem trivial {u A B v : ℝ} (hu : 35.8 ≤ u) (huA : u < A) (hAB : A ≤ B)
    (hBv : B < v) (hv : v/u ≤ 2) (τ : ℝ) {z : ℂ} {j : ℕ} (hz : z.re ≤ -(2*(j:ℝ))) :
    ‖smoothlimit_laplace (smoothlimit_window u A B v τ) z‖ ≤ (1/2000:ℝ)*(1/2:ℝ)^j := by
  have hu0 : 0 < u := by linarith
  have huv : u < v := by linarith
  let c := (1/2000:ℝ)*(1/2:ℝ)^j / u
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
      have he : exp ((-((1/2:ℂ)+(τ:ℂ)*Complex.I) * (x:ℂ)).re) ≤ 1/2000 := by
        refine (exp_le_exp.mpr (show _ ≤ -(11:ℝ) by norm_num; linarith [hx.1])).trans ?_
        rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
        have h₁ : (2000:ℝ) ≤ exp 11 := by
          rw [show (11:ℝ)=(↑(11:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
          exact (show (2000:ℝ) ≤ 2^11 by norm_num).trans
            (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 11)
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

theorem trivial_bound {u A B v : ℝ} (hu : 35.8 ≤ u) (huA : u < A) (hAB : A ≤ B)
    (hBv : B < v) (hv : v ≤ 1.81*u) (τ : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖∑' j, smoothlimit_laplace (smoothlimit_window u A B v τ)
      (GoldbachR581.dirichletTrivialZero χ j)‖ ≤ 0.001 := by
  have hv' : v/u ≤ 2 := (div_le_iff₀ (by linarith : 0 < u)).mpr (by linarith)
  have hm (j : ℕ) := trivial hu huA hAB hBv hv' τ
    (show (GoldbachR581.dirichletTrivialZero χ j).re ≤ -(2*(j:ℝ)) by
      unfold GoldbachR581.dirichletTrivialZero
      split_ifs <;> simp [Complex.mul_re])
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (1/2000)
  have hs := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hm hg.summable
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hm hg.summable).trans_eq
    (hg.tsum_eq.trans (by norm_num)))

end SpectralChen.Intervals.Rows.Ordered.Shift
end
end

/- SpectralChen.Reflection.GlobalOrderedFinite -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered
open Finset Real SmoothingLimit SpectralChen.Intervals.Fourier

namespace Shift

theorem critical_finite {u A B v : ℝ} (hu : 35.8 ≤ u) (hA : A-u = 1/64)
    (hAB : A ≤ B) (hB : v-B = 1/64) (hv : v ≤ 1.81*u) (τ : ℝ)
    {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖∑' ρ, GoldbachR581.dirichletCriticalZeroTerm χ
      (smoothlimit_laplace (smoothlimit_window u A B v τ)) ρ‖ ≤
      0.5*log ((q:ℝ)*(4+|τ|)) + 0.04 := by
  classical
  let W := smoothlimit_laplace (smoothlimit_window u A B v τ)
  have h₁ := (density_sum hp (by norm_num : (0:ℝ)<3/2) τ).mul_left 0.9
  have h₂ := (density_sum hp (by norm_num : (0:ℝ)<128) τ).mul_left 0.1
  have hm (z : ℂ) : ‖GoldbachR581.dirichletCriticalZeroTerm χ W z‖ ≤
      0.9*density χ (3/2) τ z + 0.1*density χ 128 τ z := by
    rw [← smoothlimit_gm_term_eq,norm_mul,density,density,mul_left_comm (0.9:ℝ),
      mul_left_comm (0.1:ℝ),← mul_add]
    by_cases hz : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
    · exact mul_le_mul_of_nonneg_left
        (window_domination hu hA hAB hB hv τ (smoothlimit_gm_line grh hp hz)) (norm_nonneg _)
    simp [smoothlimit_gm_multiplicity,hz]
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm (h₁.add h₂)
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hm (h₁.add h₂)).trans ?_)
  rw [h₁.tsum_add h₂,tsum_mul_left,tsum_mul_left]
  exact mass_pair hq hp grh τ

theorem finite_window {u A B v : ℝ} (hu : 35.8 ≤ u) (hA : A-u = 1/64)
    (hAB : A ≤ B) (hB : v-B = 1/64) (hv : v ≤ 1.81*u) (τ : ℝ)
    {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ) (smoothlimit_window u A B v τ)‖ ≤
      0.5*log ((q:ℝ)*(4+|τ|)) + 0.041 := by
  have hu0 : 0 < u := by linarith
  have huA : u < A := by linarith
  have hBv : B < v := by linarith
  rw [smoothlimit_gm_window_formula grh hp hu0 huA hAB hBv τ,ite_eq_right hq,zero_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  exact (add_le_add (trivial_bound hu huA hAB hBv hv τ χ)
    (critical_finite hu hA hAB hB hv τ hq grh hp)).trans_eq (by ring)

end Shift

namespace Cell
variable (c : Cell) {q : ℕ}

theorem weighted_supported (hu : 0 < c.lo) (h : c.Y ≤ c.U) (χ : DirichletCharacter ℂ q)
    (τ : ℝ) (n : ℕ) :
    ‖c.weighted χ τ n -
      (if n.Prime ∧ c.lo < log n ∧ log n < c.hi then c.smooth τ n * χ n else 0)‖ ≤
      (if c.lo < log n then Powers.error n else 0) / c.lo := by
  by_cases he : c.lo < log n
  · rw [ite_eq_left he]
    exact c.weighted_error hu h χ τ n
  rw [ite_eq_right (fun hf => he hf.2.1),ite_eq_right he]
  rcases eq_or_ne n 0 with rfl|hn
  · simp [weighted,smoothlimit_gm_coefficient]
  rw [c.weighted_eq h χ τ (Nat.pos_of_ne_zero hn),c.zero_of_outside (fun hf => he hf.1)]
  simp

theorem weighted_finite_error (hu : 35.8 ≤ c.lo) (h : c.Y ≤ c.U) (hv : c.hi ≤ 1.81*c.lo)
    (χ : DirichletCharacter ℂ q) (τ : ℝ) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ)
      (smoothlimit_window c.lo c.Y c.U c.hi τ) -
      twist c.long (c.smooth τ) χ‖ ≤ 0.53 := by
  have hl : 0 < c.lo := by linarith
  have hh : c.lo ≤ c.hi := by unfold lo hi; linarith [c.hpos]
  rw [c.weighted_finite h,twist,long,sum_filter,hi,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun n _ =>
    c.weighted_supported hl h χ τ n)).trans ?_)
  rw [← sum_div,div_le_iff₀ hl]
  exact SignedReflection.Reciprocal.power_cost hu hh hv

theorem finite_T5 (grh : smoothlimit_grh) (hh : c.h = 1/64) (hu : 35.8 ≤ c.lo)
    (h : c.Y ≤ c.U) (hv : c.hi ≤ 1.81*c.lo) (d : ℕ) :
    c.T5 d 0.5 0.60 := by
  classical
  intro τ f hf χ hχ
  obtain ⟨hf',hf⟩ := mem_erase.mp hf
  have : NeZero f := ⟨(Nat.pos_of_mem_divisors hf).ne'⟩
  have hb := Shift.finite_window hu (show c.Y-c.lo = 1/64 by unfold lo; linarith) h
    (show c.hi-c.U = 1/64 by unfold hi; linarith) hv τ hf' (χ := χ) grh
    (mem_filter.mp hχ).2
  have he := c.weighted_finite_error hu h hv χ τ
  rw [norm_sub_rev] at he
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he hb).trans (by linarith))

end Cell
end SpectralChen.Intervals.Rows.Ordered
end
end

/- SpectralChen.Reflection.GlobalOrderedMiddleTrivial -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Middle
open Real MeasureTheory SmoothingLimit

theorem trivial {u A B v : ℝ} (hu : 15 ≤ u) (huA : u < A) (hAB : A ≤ B)
    (hBv : B < v) (hv : v/u ≤ 2) (τ : ℝ) {z : ℂ} {j : ℕ} (hz : z.re ≤ -(2*(j:ℝ))) :
    ‖smoothlimit_laplace (smoothlimit_window u A B v τ) z‖ ≤ (1/1000:ℝ)*(1/2:ℝ)^j := by
  have hu0 : 0 < u := by linarith
  have huv : u < v := by linarith
  let c := (1/1000:ℝ)*(1/2:ℝ)^j / u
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
      have he : exp ((-((1/2:ℂ)+(τ:ℂ)*Complex.I) * (x:ℂ)).re) ≤ 1/1000 := by
        refine (exp_le_exp.mpr (show _ ≤ -(7:ℝ) by norm_num; linarith [hx.1])).trans ?_
        rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
        have h₁ : (1000:ℝ) ≤ exp 7 := by
          rw [show (7:ℝ)=(↑(7:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
          exact (show (1000:ℝ) ≤ 2.7^7 by norm_num).trans
            (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 7)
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

theorem trivial_bound {u A B v : ℝ} (hu : 15 ≤ u) (huA : u < A) (hAB : A ≤ B)
    (hBv : B < v) (hv : v ≤ 1.81*u) (τ : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖∑' j, smoothlimit_laplace (smoothlimit_window u A B v τ)
      (GoldbachR581.dirichletTrivialZero χ j)‖ ≤ 0.002 := by
  have hv' : v/u ≤ 2 := (div_le_iff₀ (by linarith : 0 < u)).mpr (by linarith)
  have hm (j : ℕ) := trivial hu huA hAB hBv hv' τ
    (show (GoldbachR581.dirichletTrivialZero χ j).re ≤ -(2*(j:ℝ)) by
      unfold GoldbachR581.dirichletTrivialZero
      split_ifs <;> simp [Complex.mul_re])
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (1/1000)
  have hs := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hm hg.summable
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hm hg.summable).trans_eq
    (hg.tsum_eq.trans (by norm_num)))

end SpectralChen.Intervals.Rows.Ordered.Middle
end
end

/- SpectralChen.Reflection.GlobalOrderedMiddleHeight -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Middle
open Real SmoothingLimit
open Shift (term weighted euler term_sum sum_two euler_two mass mass_bound log_pi)
variable {q : ℕ} {s L A B : ℝ}

theorem euler_large (χ : DirichletCharacter ℂ q) (t : ℝ) (hs : 78 ≤ s) :
    ‖euler χ s t‖ ≤ 0.02 := by
  have he (n : ℕ) : ‖term χ s t n‖ ≤ 0.02 * ‖term χ 2 t n‖ := by
    rcases n with _ | _ | n
    · simp [term,weighted,SmoothingLimit.smoothlimit_gm_coefficient]
    · simp [term,weighted,SmoothingLimit.smoothlimit_gm_coefficient]
    let x := (↑(n+2:ℕ):ℝ)
    have h := log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ x by unfold x; push_cast; linarith)
    have h' : exp (-((s-2))*log x) ≤ 0.02 := by
      rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      nlinarith [add_one_le_exp ((s-2)*log x),log_two_gt_d9]
    rw [term,term,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg
      (exp_pos _).le,Real.norm_of_nonneg (exp_pos _).le]
    change ‖_‖ * exp (-s*log x) ≤ 0.02 * (‖_‖ * exp (-2*log x))
    rw [show -s*log x = -(s-2)*log x + -2*log x by ring,exp_add,mul_left_comm (0.02:ℝ)]
    gcongr
  have h := term_sum χ (by linarith : (1:ℝ)<s) t
  refine (norm_tsum_le_tsum_norm h).trans ((h.tsum_le_tsum he ((term_sum χ
    (by norm_num : (1:ℝ)<2) t).mul_left _)).trans ?_)
  rw [tsum_mul_left]
  linarith [sum_two χ t]

theorem mass_pair [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive)
    (grh : smoothlimit_grh) (t : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (hb' : B ≤ 0.24)
    (hl : 78 ≤ L) (hl' : L ≤ 88) :
    A*mass χ (3/2) t + B*mass χ L t ≤ (A+B)/2 * log ((q:ℝ)*(4+|t|)) + 0.21 := by
  have h₁ := mass_bound hq hp grh (by norm_num : (2:ℝ) ≤ 2) t
  have h₂ := mass_bound hq hp grh (by linarith : (2:ℝ) ≤ L+1/2) t
  rw [show (2:ℝ)-1/2 = 3/2 by norm_num,show (2:ℝ)+2 = 4 by norm_num] at h₁
  rw [add_sub_cancel_right] at h₂
  have he := log_le_log (by linarith [abs_nonneg t] : (0:ℝ)<L+1/2+2+|t|)
    (show L+1/2+2+|t| ≤ (2:ℝ)^5*(4+|t|) by linarith [abs_nonneg t])
  rw [log_mul (by positivity) (by positivity),log_pow] at he
  push_cast at he
  have hq0 : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [log_mul hq0.ne' (by positivity)]
  have hm : mass χ (3/2) t ≤ (log q+log (4+|t|))/2 := by
    linarith only [h₁,log_pi,euler_two χ t]
  have hn : mass χ L t ≤ (log q+log (4+|t|))/2 + 0.85 := by
    linarith only [h₂,he,log_pi,log_two_lt_d9,euler_large χ t (by linarith : 78 ≤ L+1/2)]
  linarith only [mul_le_mul_of_nonneg_left hm ha,mul_le_mul_of_nonneg_left hn hb,hb']

end SpectralChen.Intervals.Rows.Ordered.Middle
end
end
