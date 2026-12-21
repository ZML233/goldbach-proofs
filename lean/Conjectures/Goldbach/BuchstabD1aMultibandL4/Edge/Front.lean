import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Cell
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Separate

/- SPDX-License-Identifier: Apache-2.0
Adapted from L1 LocalTiles and FIGold.ArithmeticSums, Goldbach-Proofs contributors.
We need the bound at the scale H / log² H for an untwisted comparison function. -/
noncomputable section
namespace L4Edge
open WangS7 Filter Finset ArithmeticFunction FIGold Goldbach.Dyadic2k.HighModulus
open scoped ArithmeticFunction.zeta Classical
open private WangS7.moduli_below_target from Conjectures.Goldbach.BuchstabD1aMultibandL1.LocalTiles

theorem front_error (J : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2^k ≤ 2*L → L ≤ 2^k →
      ∀ w : ArithmeticFunction ℝ,
      (∀ r ∈ WangS7.r7High k, |w r| ≤ (J+1:ℝ)*(r.divisors.card : ℝ)^J) →
      ∀ B : ArithmeticFunction ℝ, R3Cofactor L B 2 →
      |weightedError (WangS7.r7Above (49999/100000) k) w
        (fun r => FIGold.apCentered L r (B * r7Long (2^k) (ζ : ArithmeticFunction ℝ)))| ≤
          ε * ((2^k:ℕ):ℝ)/(Real.log (2^k:ℕ))^2 := by
  filter_upwards [r7_typeI_log_saving J 2 he] with k hk L hL hlo hle w hw B hb
  have hpos : 0 < L := by
    have h : 0 < (2:ℕ)^k := by positivity
    omega
  have hs : r7Above (49999/100000) k ⊆ oddInterval 0 (WangS7.hbMax k) := by
    intro r hr
    obtain ⟨hr,ho⟩ := mem_filter.mp hr
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hr
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_le _ |>.trans_lt hl,hu⟩,ho⟩
  have hf : WangS7.TypePointwise k (fun r => apCentered L r
      (B * r7Long (2^k) (ζ : ArithmeticFunction ℝ))) :=
    fun _ hr => WangS7.type_pointwise hL hpos hle hr r3_zeta_increasing hb
  rw [mul_div_assoc]
  exact hk _ hf _ hs w (fun r hr => hw r ((r7_modulus_ranges k).2.2 hr))

private theorem ap_scale (S : Finset ℕ) (w : ℕ → ℝ) (L : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    weightedError S w (FIGold.apSum L (fun n => x*f n)) =
      x * weightedError S w (FIGold.apSum L f) := by
  unfold weightedError apSum
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [mul_sum,mul_assoc]
  exact sum_congr rfl fun n _ => mul_left_comm _ _ _

theorem sparse_error (J b : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2^k ≤ 2*L → L ≤ 2^k →
      ∀ w : ArithmeticFunction ℝ,
      (∀ r ∈ WangS7.r7High k, |w r| ≤ (J+1:ℝ)*(r.divisors.card : ℝ)^J) →
      ∀ f g : ℕ → ℝ, (∀ n ∈ Ico 1 L, |f n| ≤ (n.divisors.card:ℝ)^b) →
      (∀ n ∈ Ico 1 (2^k), |g n| ≤ (n.divisors.card:ℝ)^b) →
      (∀ n ∈ Ico 1 L, Odd n → r3Core (2^k) (r3Power J b) n →
        ((2^k:ℕ):ℝ) / (Real.log (2^k:ℕ))^(r3Power J b) < ((L-n:ℕ):ℝ) → g n = f n) →
      |weightedError (WangS7.r7Above (49999/100000) k) w (FIGold.apSum L f) -
        weightedError (WangS7.r7Above (49999/100000) k) w (FIGold.apSum L g)| ≤
          ε * ((2^k:ℕ):ℝ)/(Real.log (2^k:ℕ))^2 := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  filter_upwards [ht.eventually (ap_eventually_transfer J b he),
    WangS7.moduli_below_target,ht.eventually_gt_atTop 1] with k hk hm hh L _ hlo hle w hw f g hf hg heq
  let H : ℕ := 2^k
  let x := Real.log H
  have hx : 0 < x := Real.log_pos (by exact_mod_cast hh)
  let A := ar (fun n => if n < L then x * f n else 0)
  have hc : ∀ n ∈ Ioc 0 H, |A n| ≤ x * (n.divisors.card:ℝ)^b := by
    intro n hn
    unfold A
    rw [ar_apply (mem_Ioc.mp hn).1]
    split
    next h =>
      rw [abs_mul,abs_of_pos hx]
      exact mul_le_mul_of_nonneg_left (hf n (mem_Ico.mpr ⟨(mem_Ioc.mp hn).1,h⟩)) hx.le
    next => rw [abs_zero]; positivity
  have hn : r3Near H x b A A := ⟨hx.le,fun n h => ⟨hc n h,hc n h,fun _ => rfl⟩⟩
  have hu (n : ℕ) (hn : n ∈ Ico 1 L) : A n = x*f n := by
    unfold A
    rw [ar_apply (mem_Ico.mp hn).1,ite_eq_left (mem_Ico.mp hn).2]
  have hv : APValid H L (r3Power J b) b A (fun n => x*g n) := by
    refine ⟨?_,∅,by simp only [card_empty,Nat.cast_zero]; positivity,?_⟩
    · intro n hn'
      rw [abs_mul,abs_of_pos hx]
      exact mul_le_mul_of_nonneg_left (hg _ hn') hx.le
    · intro n hn' ho hcore hfar _
      change x * g n = A n
      rw [hu n hn',heq n hn' ho hcore hfar]
  have hpos : 0 < L := by omega
  have Hf := hk L hpos hle _ w A A _ (hm L hlo)
    (fun r h => hw r ((r7_modulus_ranges k).2.2 h)) hn hv
  have ha : (fun r => apCentered L r A) = apSum L (fun n => x*f n) := by
    funext r
    exact sum_congr rfl fun n h => congrArg (· * apKernel L r n) (hu n (mem_filter.mp h).1)
  rw [ha,ap_scale,ap_scale,← mul_sub,abs_mul,abs_of_pos hx] at Hf
  apply (mul_le_mul_iff_right₀ hx).mp
  refine Hf.trans_eq ?_
  change ε * ((H:ℝ)/x) = x * (ε * (H:ℝ)/x^2)
  field_simp

end L4Edge
end
