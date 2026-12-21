import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.LowTransfer
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums

/- Low moduli for the auxiliary weight W.  The sharp product cutoff
   is retained in the sparse difference, not in the character sums. -/
noncomputable section
namespace L4Edge
open Filter Goldbach.Dyadic2k.HighModulus
open private FIGold.ap_sparse_finite from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums

namespace Low
theorem log_cost (b : ℕ) :
    ∀ᶠ H : ℕ in atTop, R6Up H ((1+Real.log H)^b) r6ι := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [ht.eventually (abl_eventually_logPower_mul_le_rpow b
    (C:=2^b) (by positivity) r6_ιpos),
    ht.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)] with H h hlog
  have hz := Real.log_natCast_nonneg H
  refine ⟨by positivity,le_trans ?_ h⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem fixed_cost (C : ℝ) (hC : 0 < C) :
    ∀ᶠ H : ℕ in atTop, R6Up H C r6ι := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((tendsto_rpow_atTop r6_ιpos).eventually_ge_atTop C)] with H h
  exact ⟨hC.le,h⟩

theorem eventually_budget (J : ℕ) {C : ℝ} (hC : 0 < C)
    (htau : ∀ᶠ H : ℕ in atTop, ∀ n : ℕ, R6Up H n 10 → R6Up H ((r3Tau n:ℝ)^J) r6ι) :
    ∀ᶠ H : ℕ in atTop, Budget H J C := by
  filter_upwards [r6_large, fixed_cost C hC, fixed_cost ((J:ℝ)+1) (by positivity),
    fixed_cost 600000 (by norm_num), log_cost 1,log_cost (r3Loss J 0),log_cost (r3Loss J 3),
    htau] with H hh hc hj hf hl h₀ h₃ ht
  have : R6Large H := hh
  refine ⟨hc,hl.of_le (Real.log_natCast_nonneg _) ?_,hj,hf,
    ht H ((height H).raise (by norm_num)),h₀,h₃⟩
  rw [pow_one]
  linarith

theorem finish {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, (H:ℝ)^(0.9999997:ℝ) ≤ ε * H / (Real.log H)^2 := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [ht.eventually_gt_atTop 1, ht.eventually
    (abl_eventually_logPower_mul_le_rpow 2 (C:=ε⁻¹) (by positivity)
    (η:=0.0000003) (by norm_num))] with H hH h
  have hl := Real.log_pos hH
  rw [le_div_iff₀ (by positivity : 0 < Real.log H^2)]
  have he := (inv_mul_le_iff₀ hε).mp h
  calc
    _ ≤ (H:ℝ)^(0.9999997:ℝ) * (ε * (H:ℝ)^(0.0000003:ℝ)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = ε * H := by
      rw [mul_left_comm,← Real.rpow_add (zero_lt_one.trans hH),
        show (0.9999997:ℝ) + 0.0000003 = 1 by norm_num,Real.rpow_one]

end Low

theorem low_error (hgrh : DirichletGRH)
    {m : ℝ} (hm : 1/3 < m) (hm' : m ≤ 0.361)
    (J : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2^k ≤ 2*L → L ≤ 2^k →
    ∀ w : ArithmeticFunction ℝ,
      (∀ r ∈ oddInterval 0 ⌊((2^k:ℕ):ℝ)^(0.49999:ℝ)⌋₊,
        |w r| ≤ ((J:ℝ)+1)*(r.divisors.card : ℝ)^J) →
      |weightedError (oddInterval 0 ⌊((2^k:ℕ):ℝ)^(0.49999:ℝ)⌋₊)
        w (FIGold.apSum L (W L m))| ≤ ε * ((2^k:ℕ):ℝ)/(Real.log (2^k:ℕ))^2 := by
  obtain ⟨C,hC,htw⟩ := Dyadic2k.P3star.grh_prime_interval_nonprincipal hgrh
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  filter_upwards [ht.eventually r6_large, ht.eventually_ge_atTop 3,
    ht.eventually (Low.eventually_budget J hC (r6_tau_slow J)), ht.eventually (Low.finish hε)]
    with k hh hk hb hf L _ hlo hu w hw
  have : R6Large (2^k) := hh
  have sp : Low.SparseBound := @FIGold.ap_sparse_finite
  exact (Low.combined sp hb htw hC ⟨by omega,hm,hm'⟩ hu hlo hw).trans hf

end L4Edge
end
