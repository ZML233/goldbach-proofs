import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.BaseMomentWalk
import Conjectures.Goldbach.FerrLagBalancedClass.ParityTotal
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ContractMeans

/- The finite Fourier expansion and kernel average follow
   Goldbach Proofs RAliasNodes and RAliasRemainder. The indexing
   law may be any finite family of translations. -/
noncomputable section
open Finset GBLin.Alias GoldbachLiLiuCanonicalPrefix Five.Contract Five.Base
open scoped BigOperators Classical ComplexConjugate
namespace LagBalanced.Moment
open LagBalanced.Quartic

variable {Q : ℕ} [NeZero Q] {I L : Type} [Fintype I] [Fintype L]

def spec (v : I → ZMod Q) (q a : ℕ) : ℂ := 𝔼 i, slotChar q a (v i)
def corr (v : I → ZMod Q) (r : ℕ) : ℝ :=
  𝔼 i, 𝔼 j, baseWeight Q ((r : ZMod Q) + v i - v j)
def mass (v : I → ZMod Q) (q : ℕ) : ℝ :=
  (∑ a ∈ openNumerators q, ‖spec v q a‖^2) / (q.totient:ℝ)^2

theorem corr_sum (v : I → ZMod Q) (hs : Squarefree Q) (r : ℕ) :
    (corr v r : ℂ) = ∑ q ∈ Q.divisors, ∑ a ∈ openNumerators q,
      kernelCoeff q a r * ((‖spec v q a‖^2:ℝ):ℂ) := by
  simp_rw [corr, Complex.ofReal_expect, baseWeight_fourier hs, expect_sum_comm]
  refine sum_congr rfl fun q hq => sum_congr rfl fun a _ => ?_
  have hd := Nat.dvd_of_mem_divisors hq
  have hc : (𝔼 i, conj (slotChar q a (v i))) = conj (spec v q a) := by
    rw [spec, expect_eq_sum_div_card, expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]
  simp_rw [slotChar_sub hd, slotChar_add hd, slotChar_natCast hd, ← mul_expect]
  rw [hc, ← expect_mul, ← mul_expect, kernelCoeff]
  rw [show ((‖spec v q a‖ ^ 2 : ℝ) : ℂ) = spec v q a * conj (spec v q a) by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]]
  unfold spec
  ring

theorem corr_mean (v : I → ZMod Q) (hs : Squarefree Q) :
    (∑ r ∈ openNumerators Q, corr v r) / (Q.totient : ℝ) = ∑ q ∈ Q.divisors, mass v q := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast, corr_sum v hs]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_comm, sum_div, mass, sum_div, Complex.ofReal_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_mul, mul_div_right_comm, kernelCoeff_mean hs (Nat.dvd_of_mem_divisors hq) ha,
    Complex.ofReal_div, one_div, inv_mul_eq_div]
  simp only [Complex.ofReal_pow, Complex.ofReal_natCast]

theorem mass_sum (v : I → ZMod Q) (hs : Squarefree Q) :
    (𝔼 x, d2 (baseWeight Q) v x ^ 2) = ∑ q ∈ Q.divisors, mass v q := by
  rw [← corr_mean v hs, ← baseWeight_mean (corr v)]
  simp only [corr, ZMod.natCast_zmod_val, sq]
  exact dual (baseWeight Q) (d2 (baseWeight Q) v) v

def pair (v : I → ZMod Q) (w : L → ZMod Q) (p : I × L) := v p.1 + w p.2

theorem pair_d2 (v : I → ZMod Q) (w : L → ZMod Q) (x : ZMod Q) :
    d2 (baseWeight Q) (pair v w) x = d2 (d2 (baseWeight Q) w) v x := by
  simp only [d2, prod_mean, pair, sub_add_eq_sub_sub]

theorem pair_spec (v : I → ZMod Q) (w : L → ZMod Q) {q : ℕ} (hd : q ∣ Q) (a : ℕ) :
    spec (pair v w) q a = spec v q a * spec w q a := by
  unfold spec
  rw [← univ_product_univ, expect_product, Fintype.expect_mul_expect]
  simp only [pair, slotChar_add hd]

theorem mass_one [Nonempty I] (v : I → ZMod Q) : mass v 1 = 1 := by
  have ho : openNumerators 1 = {0} := by
    rw [GoldbachLiLiuCanonicalPrefix.openNumerators, range_one]
    simp
  have hv (i : I) : slotChar 1 0 (v i) = 1 := by
    rw [slotChar_std (one_dvd Q)]
    simp
  simp [mass, ho, spec, hv]

theorem wmean : (𝔼 x, baseWeight Q x) = 1 := by
  have hc : (openNumerators Q).card = Q.totient := by
    unfold openNumerators
    simpa only [Nat.coprime_comm] using (Nat.totient_eq_card_coprime Q).symm
  have hp : (Q.totient:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos Q)).ne'
  have hb := baseWeight_mean (Q := Q) (fun _ => 1)
  simp only [mul_one, sum_const, hc, nsmul_eq_mul, div_self hp] at hb
  exact hb

theorem pair_variance [Nonempty I] (v : I → ZMod Q) (hs : Squarefree Q) :
    (𝔼 x, (d2 (baseWeight Q) v x - 1)^2) = ∑ q ∈ Q.divisors.erase 1, mass v q := by
  have hm : 1 ∈ Q.divisors := Nat.mem_divisors.mpr ⟨one_dvd Q,NeZero.ne Q⟩
  have hmean : (𝔼 x, d2 (baseWeight Q) v x) = 1 := by rw [d2_mean,wmean]
  simp only [sub_sq, mul_one, one_pow, expect_add_distrib, expect_sub_distrib,
    Fintype.expect_const, ← mul_expect, hmean, mass_sum v hs]
  rw [← add_sum_erase _ _ hm, mass_one]
  ring

end LagBalanced.Moment
