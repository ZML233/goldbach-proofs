import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A019Clusters
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A023Paths
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A027PrimeTwist

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.PrimeTwist.Comparison
/-!
# Spectral domination for the four-step path argument

The error matrix is the real part of a nonnegative combination of
rank-one matrices. Its quadratic form is bounded for arbitrary signed
inputs via the same grid estimate as in the expansion argument.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Paths
variable {ι : Type*} [Fintype ι] {P : Finset ℕ} {m : ℕ} {Y M Q : ℝ}
  {x : ι → ℝ} {E : ι → ι → Finset (ℕ × ℕ)}

/-- The kernel of the residual prime multiplier. -/
def errorMatrix (Y : ℝ) (P : Finset ℕ) (m : ℕ) (x : ι → ℝ) (i j : ι) : ℝ :=
  (4 * Y / ((m : ℝ) ^ 2 * (P.card : ℝ) ^ 2)) * gramKernel m x (residual P) i j

theorem errorMatrix_form (Y : ℝ) (P : Finset ℕ) (m : ℕ) (x f : ι → ℝ) :
    form (1 / Y) (errorMatrix Y P m x) univ univ f f =
      ((1 / Y) ^ 2 * (4 * Y / ((m : ℝ) ^ 2 * (P.card : ℝ) ^ 2))) *
        ∑ z ∈ grid m, residual P z * energy univ x f z := by
  rw [← gram_identity, form]
  simp only [avg, errorMatrix, mul_assoc, ← mul_sum]
  ring

theorem errorMatrix_small (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hx : Configuration univ x Y M) (hN : 0 < (P.card : ℝ))
    (h : PrimeBound 1 m P (576000 * (P.card : ℝ) ^ ((2 : ℝ) / 3))) :
    SmallForm (1 / Y) (discrepancyConst * M * (P.card : ℝ) ^ (-(2 : ℝ) / 3))
      (errorMatrix Y P m x) := by
  intro f
  have hm₀ : 0 < (m : ℝ) := hY.trans_le hm
  have hn : 0 ≤ ∑ z ∈ grid m, residual P z * energy univ x f z :=
    sum_nonneg fun z _ => mul_nonneg (residual_nonneg _ _) (energy_nonneg _ _ _ _)
  have hgrid : ∑ z ∈ grid m, residual P z * energy univ x f z ≤
      (2 * (576000 * (P.card : ℝ) ^ ((2 : ℝ) / 3)) ^ 2) *
        (((5121 * (m : ℝ)) ^ 2 * (4 * M)) * ∑ i, f i ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_energy_le hY hm hx f) (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun z hz =>
      mul_le_mul_of_nonneg_right (residual_le h hz) (energy_nonneg _ _ _ _)
  rw [errorMatrix_form, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hgrid (by positivity)).trans ?_
  rw [dot_sq, avg, square_prime_error hN]
  unfold discrepancyConst
  apply le_of_eq
  field_simp
  ring

theorem entrywise_comparison (hY : 0 < Y) (hQ : 0 < Q) (hm : Y ≤ (m : ℝ))
    (hm₂ : (m : ℝ) ≤ 2 * Y) (hx : Configuration univ x Y M)
    (hN : 0 < ((dyadicPrimes Q).card : ℝ)) (hE : Located univ univ E x x Q 1)
    (i j : ι) :
    ((E i j).card : ℝ) * Y / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      arithmeticConst + errorMatrix Y (dyadicPrimes Q) m x i j := by
  have hm₀ : 0 < (m : ℝ) := hY.trans_le hm
  have hloc : ∀ ⦃p q : ℕ⦄, (p,q) ∈ E i j →
      p ∈ dyadicPrimes Q ∧ q ∈ dyadicPrimes Q ∧ |(p : ℝ) * x i - q * x j| ≤ Q := by
    intro p q hpq
    simpa only [one_mul] using hE i (mem_univ _) j (mem_univ _) hpq
  have h := prime_edge_split hQ hY hm₂ (hx.scale i (mem_univ _)).1
    (hx.scale j (mem_univ _)).1 (E i j) hloc
  let F := fun t : ℝ => t * Y / ((m : ℝ) ^ 2 * ((dyadicPrimes Q).card : ℝ) ^ 2)
  have hmono : Monotone F := fun _ _ hst =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hst hY.le) (by positivity)
  have hh := hmono h
  have hl : F (((E i j).card : ℝ) * (m : ℝ) ^ 2) =
      ((E i j).card : ℝ) * Y / ((dyadicPrimes Q).card : ℝ) ^ 2 := by
    unfold F
    field_simp
  rw [hl] at hh
  refine hh.trans ?_
  calc
    _ = arithmeticConst * (Y / m) + errorMatrix Y (dyadicPrimes Q) m x i j := by
      unfold F arithmeticConst errorMatrix gramKernel
      field_simp
      ring
    _ ≤ _ := add_le_add
      (mul_le_of_le_one_right arithmeticConst_pos.le ((div_le_one hm₀).mpr hm)) le_rfl

/-- The precise majorant used in the weighted path lemma. -/
theorem majorant_of_prime_bound (hY : 0 < Y) (hQ : 0 < Q) (hm : Y ≤ (m : ℝ))
    (hm₂ : (m : ℝ) ≤ 2 * Y) (hx : Configuration univ x Y M)
    (hN : 0 < ((dyadicPrimes Q).card : ℝ)) (hE : Located univ univ E x x Q 1)
    (h : PrimeBound 1 m (dyadicPrimes Q)
      (576000 * ((dyadicPrimes Q).card : ℝ) ^ ((2 : ℝ) / 3))) :
    Majorant (1 / Y) arithmeticConst
      (discrepancyConst * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3))
      (fun i j => ((E i j).card : ℝ) * Y / ((dyadicPrimes Q).card : ℝ) ^ 2) := by
  have hM := hx.density.nonneg
  have hC := discrepancyConst_pos
  exact ⟨by unfold arithmeticConst; norm_num, by positivity,
    errorMatrix Y (dyadicPrimes Q) m x, entrywise_comparison hY hQ hm hm₂ hx hN hE,
    errorMatrix_small hY hm hx hN h⟩

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Majorant
/-!
# The spectral input to the labelled path lemma

The threshold on the ambient scale is independent of the finite type of
vertices. The estimate holds for every prescribed subset of edges.
Separation implies a unit interval multiplicity of at most two.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ErdosGRH ArrayChowla.Paths

theorem tendsto_dyadic_card (hGRH : DirichletLNonvanishingRightOfHalf) :
    Tendsto (fun Q : ℝ => ((dyadicPrimes Q).card : ℝ)) atTop atTop := by
  refine tendsto_atTop.mpr fun A => ?_
  let B := max A 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hsmall := Real.isLittleO_log_id_atTop.def (show 0 < 1 / (8 * B) by positivity)
  filter_upwards [eventually_ge_atTop 2, eventually_dyadic_lower hGRH, hsmall] with Q hQ hN h
  have hQ₀ : 0 < Q := by linarith
  have hlog : 0 < Real.log Q := Real.log_pos (by linarith)
  change ‖Real.log Q‖ ≤ 1 / (8 * B) * ‖Q‖ at h
  rw [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg hQ₀.le, div_mul_eq_mul_div,
    one_mul, le_div_iff₀ (by positivity)] at h
  have hh : 8 * B ≤ Q / Real.log Q := (le_div_iff₀ hlog).mpr (by linarith)
  exact (le_max_left A 1).trans (by linarith [hh.trans hN] : B ≤ ((dyadicPrimes Q).card : ℝ))

theorem eventually_absorb_discrepancy (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Q : ℝ in atTop, 0 < ((dyadicPrimes Q).card : ℝ) ∧
      discrepancyConst * 2 * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) ≤
        ((dyadicPrimes Q).card : ℝ) ^ (-(1 : ℝ) / 3) := by
  have ht := tendsto_dyadic_card hGRH
  have hp := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp ht
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    hp.eventually (eventually_ge_atTop (discrepancyConst * 2))] with Q hQ h
  refine ⟨hQ, ?_⟩
  let n := ((dyadicPrimes Q).card : ℝ)
  change discrepancyConst * 2 ≤ n ^ ((1 : ℝ) / 3) at h
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ n ^ (-(2 : ℝ) / 3))).trans ?_
  rw [← Real.rpow_add (show 0 < n from hQ), show (1 : ℝ) / 3 + -2 / 3 = -1 / 3 by ring]

theorem separation_localBound {ι : Type*} (S : Finset ι) {x : ι → ℝ}
    (hsep : ∀ i j, i ≠ j → 1 ≤ |x i - x j|) : LocalBound S x 2 := by
  classical
  have hhalf : ∀ a : ℝ, (S.filter fun i => a ≤ x i ∧ x i ≤ a + 1 / 2).card ≤ 1 := by
    intro a
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨_, hi₁, hi₂⟩ := mem_filter.mp hi
    obtain ⟨_, hj₁, hj₂⟩ := mem_filter.mp hj
    by_contra hij
    have hlt : |x i - x j| < 1 := by rw [abs_lt]; constructor <;> linarith
    exact (hsep i j hij).not_gt hlt
  intro a
  let L := S.filter fun i => a ≤ x i ∧ x i ≤ a + 1 / 2
  let R := S.filter fun i => a + 1 / 2 ≤ x i ∧ x i ≤ a + 1 / 2 + 1 / 2
  have hsub : S.filter (fun i => a ≤ x i ∧ x i ≤ a + 1) ⊆ L ∪ R := by
    intro i hi
    obtain ⟨hi, hi₁, hi₂⟩ := mem_filter.mp hi
    rcases le_total (x i) (a + 1 / 2) with h | h
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hi, hi₁, h⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hi, h, by linarith⟩))
  exact_mod_cast (card_le_card hsub).trans
    ((card_union_le L R).trans (Nat.add_le_add (hhalf a) (hhalf (a + 1 / 2))))

/-- Any one-separated configuration in the ambient band admits the prescribed
comparison. The normalization matches the kernels in the path argument. -/
theorem eventually_majorant (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y →
      ∀ {ι : Type*} [Fintype ι] (x : ι → ℝ) (E : ι → ι → Finset (ℕ × ℕ)),
      (∀ i, Y / 10 ≤ x i ∧ x i ≤ 10 * Y) →
      (∀ i j, i ≠ j → 1 ≤ |x i - x j|) →
      (∀ ⦃i j p q⦄, (p,q) ∈ E i j → p ∈ dyadicPrimes Q ∧ q ∈ dyadicPrimes Q) →
      (∀ ⦃i j p q⦄, (p,q) ∈ E i j → |(p : ℝ) * x i - q * x j| ≤ Q) →
      Majorant (1 / Y) arithmeticConst (((dyadicPrimes Q).card : ℝ) ^ (-(1 : ℝ) / 3))
        (fun i j => ((E i j).card : ℝ) * Y / ((dyadicPrimes Q).card : ℝ) ^ 2) := by
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp (eventually_absorb_discrepancy hGRH)
  filter_upwards [eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop Q₀),
    eventually_norm_twisted_prime_expansion hGRH 2 (by norm_num)] with Y hY hYlog hY₀ hprime
  intro Q hQmin hQmax ι inst x E hscale hsep hl he
  have hQlog : Real.log Y ≤ Q := by
    refine le_trans ?_ hQmin
    simpa using pow_le_pow_right₀ (show 1 ≤ Real.log Y by linarith) (show 1 ≤ 44 by decide)
  have hQ : 2 ≤ Q := hYlog.trans hQlog
  obtain ⟨hN, hε⟩ := hQ₀ Q (hY₀.trans hQlog)
  have hY₁ : 1 ≤ Y := by linarith
  obtain ⟨hm, _, hm₂, htime⟩ :=
    grid_control hY₁ (show Y⁻¹ ≤ 1 by exact inv_le_one_of_one_le₀ hY₁) le_rfl
  have hx : Configuration univ x Y 2 := ⟨fun i _ => hscale i, separation_localBound _ hsep⟩
  have hE : Located univ univ E x x Q 1 := by
    intro i _ j _ p q h
    exact ⟨(hl h).1, (hl h).2, by simpa only [one_mul] using he h⟩
  have hb : PrimeBound 1 ⌈Y / 1⌉₊ (dyadicPrimes Q)
      (576000 * ((dyadicPrimes Q).card : ℝ) ^ ((2 : ℝ) / 3)) := by
    intro χ z hz
    have h₁ : ((1 : ℕ) : ℝ) ≤ Y ^ (2 : ℝ) := by
      rw [Nat.cast_one]
      exact Real.one_le_rpow hY₁ (by norm_num)
    exact hprime Q hQmin hQmax 1 h₁ χ (time z) (by rw [Real.rpow_two]; exact htime z hz)
  rw [mul_one] at hm₂
  have h := majorant_of_prime_bound (by linarith) (by linarith) hm hm₂ hx hN hE hb
  obtain ⟨A, hA, hsmall⟩ := h.error
  refine ⟨h.Cpos, by positivity, A, hA, fun f => ?_⟩
  exact (hsmall f).trans (mul_le_mul_of_nonneg_right hε
    (dot_nonneg (by positivity : 0 ≤ 1 / Y) univ f))

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Shifted
/-!
# Uniform estimates on translated frequency grids

The mean square is unchanged after translating the grid and multiplying
the vertex coefficients by the resulting phases. Only the diagonal of
the auxiliary frequency set contributes a principal term.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {ι κ γ : Type*} {S : Finset ι} {T : Finset κ} {P : Finset ℕ}
  {x : ι → ℝ} {y : κ → ℝ} {u : γ → ℝ} {v : γ → ι → ℂ} {w : γ → κ → ℂ}
  {L : Finset γ} {m : ℕ} {Y Q M B : ℝ}

theorem series_translate (S : Finset ι) (v : ι → ℂ) (x : ι → ℝ) (s t : ℝ) :
    series S v x (s + t) = series S (fun i => v i * osc t (x i)) x s := by
  refine sum_congr rfl fun i _ => ?_
  rw [osc_add_left]
  ring

theorem diffWeight_norm {k l : γ} {i : ι} (hk : ‖v k i‖ ≤ 1) (hl : ‖v l i‖ ≤ 1) :
    ‖diffWeight v k l i‖ ≤ 1 := by
  rw [diffWeight, norm_mul, norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) hl).trans hk

theorem shifted_product (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (u : γ → ℝ) (k l : γ) (hw : ∀ i ∈ S, ‖diffWeight v k l i‖ ≤ 1)
    (hv : ∀ j ∈ T, ‖diffWeight w k l j‖ ≤ 1) :
    ∑ z ∈ grid m, ‖series S (diffWeight v k l) (Real.log ∘ x) (diffTime u k l z)‖ *
      ‖series T (diffWeight w k l) (Real.log ∘ y) (diffTime u k l z)‖ ≤
      ((5121 * (m : ℝ)) ^ 2 * (4 * M)) * Real.sqrt ((S.card : ℝ) * T.card) := by
  simp_rw [diffTime, add_sub_assoc, series_translate]
  refine mean_product hY hm hS hT ?_ ?_
  · intro i hi
    rw [norm_mul, norm_osc, mul_one]
    exact hw i hi
  · intro j hj
    rw [norm_mul, norm_osc, mul_one]
    exact hv j hj

theorem dyadic_card_le (hQ : 1 ≤ Q) : ((dyadicPrimes Q).card : ℝ) ≤ 3 * Q := by
  have hQ₀ : 0 < Q := by linarith
  have hcard : (dyadicPrimes Q).card ≤ ⌈2 * Q⌉₊ := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    exact Nat.sub_le _ _
  exact (Nat.cast_le.mpr hcard).trans ((Nat.ceil_lt_add_one (by positivity)).le.trans
    (by linarith))

def diagCoeff (P : Finset ℕ) (k l : γ) : ℝ :=
  if k = l then 18432 * (P.card : ℝ) ^ 2 else 0

theorem diagCoeff_nonneg (P : Finset ℕ) (k l : γ) : 0 ≤ diagCoeff P k l := by
  unfold diagCoeff
  split <;> positivity

def ShiftBound (P : Finset ℕ) (m : ℕ) (L : Finset γ) (u : γ → ℝ) (B : ℝ) : Prop :=
  ∀ k ∈ L, ∀ l ∈ L, ∀ z ∈ grid m,
    ‖primeSum P (1 : DirichletCharacter ℂ 1) (diffTime u k l z)‖ ^ 2 ≤
      2 * B ^ 2 + diagCoeff P k l * tailWeight (time z)

/-- Uniformity hypotheses for the translated prime sums. -/
structure FrequencyControl (m : ℕ) (L : Finset γ) (u : γ → ℝ) (Y Z : ℝ) : Prop where
  upper : ∀ k ∈ L, ∀ l ∈ L, ∀ z ∈ grid m, |diffTime u k l z| ≤ Z
  lower : ∀ k ∈ L, ∀ l ∈ L, k ≠ l → ∀ z ∈ grid m, Y ≤ |diffTime u k l z|

theorem shiftBound_of_control {Z : ℝ} (hQ : 1 ≤ Q) (hQY : Q ≤ Y)
    (hN : 0 < ((dyadicPrimes Q).card : ℝ))
    (hF : FrequencyControl m L u Y Z)
    (hp : ∀ t : ℝ, |t| ≤ Z →
      ‖primeSum (dyadicPrimes Q) (1 : DirichletCharacter ℂ 1) t‖ ≤
        96 * ((dyadicPrimes Q).card : ℝ) / (1 + |t|) +
          576000 * ((dyadicPrimes Q).card : ℝ) ^ ((2 : ℝ) / 3)) :
    ShiftBound (dyadicPrimes Q) m L u
      (600000 * ((dyadicPrimes Q).card : ℝ) ^ ((2 : ℝ) / 3)) := by
  intro k hk l hl z hz
  have h := hp _ (hF.upper k hk l hl z hz)
  let n := ((dyadicPrimes Q).card : ℝ)
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast (show 1 ≤ (dyadicPrimes Q).card by exact_mod_cast hN)
  have hn₂ : 1 ≤ n ^ ((2 : ℝ) / 3) := Real.one_le_rpow hn (by norm_num)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  by_cases he : k = l
  · subst l
    simp only [diffTime, add_sub_cancel_right, diagCoeff, ite_true, tailWeight]
    calc
      _ ≤ 2 * (576000 * n ^ ((2 : ℝ) / 3)) ^ 2 + 2 * (96 * n / (1 + |time z|)) ^ 2 := by
        change (96 * n / (1 + |time z|) + 576000 * n ^ ((2 : ℝ) / 3)) ^ 2 ≤ _
        nlinarith [sq_nonneg (576000 * n ^ ((2 : ℝ) / 3) - 96 * n / (1 + |time z|))]
      _ ≤ _ := by
        refine add_le_add ?_ (le_of_eq (by unfold n; rw [div_pow]; ring))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) 2) (by norm_num)
  · have hsep := hF.lower k hk l hl he z hz
    have hmain : 96 * n / (1 + |diffTime u k l z|) ≤ 288 := by
      rw [div_le_iff₀ (by positivity)]
      unfold n
      linarith [dyadic_card_le hQ]
    simp only [diagCoeff, he, ite_false, zero_mul, add_zero]
    have hsum : 96 * n / (1 + |diffTime u k l z|) + 576000 * n ^ ((2 : ℝ) / 3) ≤
        600000 * n ^ ((2 : ℝ) / 3) := by linarith
    exact (pow_le_pow_left₀ (by positivity) hsum 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Detection
/-!
# Simultaneous phase detection estimate

An edge is retained if its logarithmic displacement belongs to a short
interval and each auxiliary phase is close to one. The main term is
reduced by the number of auxiliary frequencies. The error term is
uniform in that number.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {ι κ γ : Type*} {S : Finset ι} {T : Finset κ} {P : Finset ℕ}
  {x : ι → ℝ} {y : κ → ℝ} {u : γ → ℝ} {v : γ → ι → ℂ} {w : γ → κ → ℂ}
  {L : Finset γ} {m : ℕ} {Y Q M B θ : ℝ} {E : Finset ((ι × ℕ) × (κ × ℕ))}

/-- Conditions on the tested edges, including membership in both vertex sets. -/
structure Detected (E : Finset ((ι × ℕ) × (κ × ℕ))) (S : Finset ι) (T : Finset κ)
    (P : Finset ℕ) (m : ℕ) (L : Finset γ) (θ : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (u : γ → ℝ) (v : γ → ι → ℂ) (w : γ → κ → ℂ) : Prop where
  sub : E ⊆ (S ×ˢ P) ×ˢ (T ×ˢ P)
  near : ∀ e ∈ E, (m : ℝ) * |pairLog x e.1 - pairLog y e.2 - θ| ≤ 64
  phase : ∀ e ∈ E, ∀ k ∈ L, 1 / 2 ≤ (markPhase x y u v w k e.1 e.2).re

/-- Estimate for one ordered pair of the auxiliary frequencies. -/
theorem grid_pair_bound (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (hv : ∀ k ∈ L, ∀ i ∈ S, ‖v k i‖ ≤ 1) (hw : ∀ k ∈ L, ∀ j ∈ T, ‖w k j‖ ≤ 1)
    (h : ShiftBound P m L u B) {k l : γ} (hk : k ∈ L) (hl : l ∈ L) :
    ∑ z ∈ grid m,
      ‖series S (diffWeight v k l) (Real.log ∘ x) (diffTime u k l z)‖ *
      ‖series T (diffWeight w k l) (Real.log ∘ y) (diffTime u k l z)‖ *
      ‖primeSum P (1 : DirichletCharacter ℂ 1) (diffTime u k l z)‖ ^ 2 ≤
        2 * B ^ 2 * (((5121 * (m : ℝ)) ^ 2 * (4 * M)) * Real.sqrt ((S.card : ℝ) * T.card)) +
        diagCoeff P k l * ((S.card : ℝ) * T.card * (131072 * (m : ℝ))) := by
  have hc := diagCoeff_nonneg P k l
  have hv' : ∀ i ∈ S, ‖diffWeight v k l i‖ ≤ 1 :=
    fun i hi => diffWeight_norm (hv k hk i hi) (hv l hl i hi)
  have hw' : ∀ j ∈ T, ‖diffWeight w k l j‖ ≤ 1 :=
    fun j hj => diffWeight_norm (hw k hk j hj) (hw l hl j hj)
  let F := fun z => ‖series S (diffWeight v k l) (Real.log ∘ x) (diffTime u k l z)‖ *
    ‖series T (diffWeight w k l) (Real.log ∘ y) (diffTime u k l z)‖
  have hF : ∀ z, F z ≤ (S.card : ℝ) * T.card := fun z =>
    mul_le_mul (norm_series_le hv' _ _) (norm_series_le hw' _ _) (norm_nonneg _) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ z ∈ grid m, (2 * B ^ 2 * F z +
        diagCoeff P k l * (((S.card : ℝ) * T.card) * tailWeight (time z))) := by
      refine sum_le_sum fun z hz => ?_
      refine (mul_le_mul_of_nonneg_left (h k hk l hl z hz) (by positivity)).trans ?_
      rw [mul_add, mul_comm _ (2 * B ^ 2), mul_left_comm _ (diagCoeff P k l)]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hF z) (tailWeight_nonneg _)) hc)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (shifted_product hY hm hS hT u k l hv' hw') (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (grid_tail m) (by positivity)) hc)

theorem sum_diagCoeff (L : Finset γ) (P : Finset ℕ) (A D : ℝ) :
    ∑ k ∈ L, ∑ l ∈ L, (A + diagCoeff P k l * D) =
      (L.card : ℝ) ^ 2 * A + (L.card : ℝ) * (18432 * (P.card : ℝ) ^ 2) * D := by
  have h : ∀ k ∈ L, ∑ l ∈ L, (A + diagCoeff P k l * D) =
      (L.card : ℝ) * A + 18432 * (P.card : ℝ) ^ 2 * D := by
    intro k hk
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul]
    simp [diagCoeff, hk]
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
  ring

theorem detected_raw (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hS : Configuration S x Y M) (hT : Configuration T y Y M) (hP : ∀ p ∈ P, p ≠ 0)
    (hv : ∀ k ∈ L, ∀ i ∈ S, ‖v k i‖ ≤ 1) (hw : ∀ k ∈ L, ∀ j ∈ T, ‖w k j‖ ≤ 1)
    (h : ShiftBound P m L u B) (hE : Detected E S T P m L θ x y u v w) :
    (E.card : ℝ) * ((m : ℝ) ^ 2 * (L.card : ℝ) ^ 2) ≤
      16 * ((L.card : ℝ) ^ 2 *
        (2 * B ^ 2 * (((5121 * (m : ℝ)) ^ 2 * (4 * M)) * Real.sqrt ((S.card : ℝ) * T.card))) +
        (L.card : ℝ) * (18432 * (P.card : ℝ) ^ 2) *
          ((S.card : ℝ) * T.card * (131072 * (m : ℝ)))) := by
  rw [← nsmul_eq_mul, ← sum_const]
  calc
    _ ≤ 16 * ∑ e ∈ E, testKernel m L θ x y u v w e.1 e.2 := by
      rw [mul_sum]
      exact sum_le_sum fun e he => testKernel_large (hE.near e he) (hE.phase e he)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (sum_le_sum_of_subset_of_nonneg hE.sub
        (fun _ _ _ => testKernel_nonneg _ _ _ _ _ _ _ _ _ _)).trans ?_
      refine (testKernel_sum_le hP m L θ S T x y u v w).trans ?_
      rw [← sum_diagCoeff]
      exact sum_le_sum fun k hk => sum_le_sum fun l hl => grid_pair_bound hY hm hS hT hv hw h hk hl

def detectionError : ℝ := 16 * 2 * 600000 ^ 2 * 5121 ^ 2 * 4

def detectionMain : ℝ := 16 * 18432 * 131072

theorem detected_count (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hS : Configuration S x Y M) (hT : Configuration T y Y M) (hP : ∀ p ∈ P, p ≠ 0)
    (hN : 0 < (P.card : ℝ)) (hL : L.Nonempty)
    (hv : ∀ k ∈ L, ∀ i ∈ S, ‖v k i‖ ≤ 1) (hw : ∀ k ∈ L, ∀ j ∈ T, ‖w k j‖ ≤ 1)
    (h : ShiftBound P m L u (600000 * (P.card : ℝ) ^ ((2 : ℝ) / 3)))
    (hE : Detected E S T P m L θ x y u v w) :
    (E.card : ℝ) / (P.card : ℝ) ^ 2 ≤
      detectionError * M * (P.card : ℝ) ^ (-(2 : ℝ) / 3) * Real.sqrt ((S.card : ℝ) * T.card) +
      detectionMain * ((S.card : ℝ) * T.card) / (m * (L.card : ℝ)) := by
  have hm₀ : 0 < (m : ℝ) := hY.trans_le hm
  have hL₀ : 0 < (L.card : ℝ) := by exact_mod_cast card_pos.mpr hL
  have hsq : (600000 * (P.card : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 =
      (600000 : ℝ) ^ 2 * (P.card : ℝ) ^ 2 * (P.card : ℝ) ^ (-(2 : ℝ) / 3) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hN.le, mul_assoc, ← Real.rpow_two (P.card : ℝ),
      ← Real.rpow_add hN]
    congr 2
    norm_num
  rw [div_le_iff₀ (by positivity), ← mul_le_mul_iff_of_pos_right
    (show 0 < (m : ℝ) ^ 2 * (L.card : ℝ) ^ 2 by positivity)]
  refine (detected_raw hY hm hS hT hP hv hw h hE).trans (le_of_eq ?_)
  rw [hsq]
  unfold detectionError detectionMain
  field_simp

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Displacement
/-!
# Counts in short intervals of logarithmic displacement

The frequency bounds are uniform over all vertex sets, labels, centers
and auxiliary phases. The center and vertex marks need no size bound.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ErdosGRH

variable {ι κ γ : Type*} {S : Finset ι} {T : Finset κ}
  {x : ι → ℝ} {y : κ → ℝ} {u : γ → ℝ} {v : γ → ι → ℂ} {w : γ → κ → ℂ}
  {L : Finset γ} {m : ℕ} {Y Q M Z θ ε c : ℝ} {E : Finset ((ι × ℕ) × (κ × ℕ))}

theorem detectionMain_pos : 0 < detectionMain := by unfold detectionMain; positivity

theorem detectionError_pos : 0 < detectionError := by unfold detectionError; positivity

/-- The arithmetic parameters needed for simultaneous finite tests. -/
structure PrimeQuality (Y Q Z : ℝ) : Prop where
  one_le_Q : 1 ≤ Q
  Q_le_Y : Q ≤ Y
  pos : 0 < ((dyadicPrimes Q).card : ℝ)
  bound : ∀ t : ℝ, |t| ≤ Z →
    ‖primeSum (dyadicPrimes Q) (1 : DirichletCharacter ℂ 1) t‖ ≤
      96 * ((dyadicPrimes Q).card : ℝ) / (1 + |t|) +
        576000 * ((dyadicPrimes Q).card : ℝ) ^ ((2 : ℝ) / 3)

theorem eventually_primeQuality (hGRH : DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → PrimeQuality Y Q (Y ^ C) := by
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp
    ((tendsto_dyadic_card hGRH).eventually (eventually_gt_atTop 0))
  filter_upwards [eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop Q₀),
    eventually_norm_twisted_prime_expansion hGRH C hC] with Y hY hYlog hY₀ hprime
  intro Q hQmin hQmax
  have hQlog : Real.log Y ≤ Q := by
    refine le_trans ?_ hQmin
    simpa using pow_le_pow_right₀ hYlog (show 1 ≤ 44 by decide)
  refine ⟨hYlog.trans hQlog, hQmax, hQ₀ Q (hY₀.trans hQlog), ?_⟩
  intro t ht
  have h₁ : ((1 : ℕ) : ℝ) ≤ Y ^ C := by simpa using Real.one_le_rpow hY hC
  simpa only [primeSum, ite_true] using hprime Q hQmin hQmax 1 h₁ 1 t ht

theorem PrimeQuality.one_le_Y (hp : PrimeQuality Y Q Z) : 1 ≤ Y :=
  hp.one_le_Q.trans hp.Q_le_Y

theorem PrimeQuality.Y_pos (hp : PrimeQuality Y Q Z) : 0 < Y :=
  zero_lt_one.trans_le hp.one_le_Y

theorem PrimeQuality.detect (hp : PrimeQuality Y Q Z) (hm : Y ≤ (m : ℝ))
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (hL : L.Nonempty) (hF : FrequencyControl m L u Y Z)
    (hv : ∀ k ∈ L, ∀ i ∈ S, ‖v k i‖ ≤ 1) (hw : ∀ k ∈ L, ∀ j ∈ T, ‖w k j‖ ≤ 1)
    (hE : Detected E S T (dyadicPrimes Q) m L θ x y u v w) :
    (E.card : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      detectionError * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      detectionMain * ((S.card : ℝ) * T.card) / (m * (L.card : ℝ)) :=
  detected_count hp.Y_pos hm hS hT (fun _ h => (mem_dyadicPrimes.mp h).2.2.ne_zero)
    hp.pos hL hv hw (shiftBound_of_control hp.one_le_Q hp.Q_le_Y hp.pos hF hp.bound) hE

/-- The displacement of a quadruple of endpoints and labels. -/
def displacement (Y : ℝ) (x : ι → ℝ) (y : κ → ℝ) (e : (ι × ℕ) × (κ × ℕ)) : ℝ :=
  Y * (pairLog y e.2 - pairLog x e.1)

theorem log_near_of_displacement {e : (ι × ℕ) × (κ × ℕ)}
    (hY : 0 < Y) (hm : (m : ℝ) * ε ≤ 64 * Y)
    (hd : |displacement Y x y e - c| ≤ ε) :
    (m : ℝ) * |pairLog x e.1 - pairLog y e.2 - - (c / Y)| ≤ 64 := by
  have hid : Y * (pairLog x e.1 - pairLog y e.2 - - (c / Y)) =
      -(displacement Y x y e - c) := by
    unfold displacement
    field_simp
    ring
  have ht := congrArg abs hid
  rw [abs_mul, abs_of_pos hY, abs_neg] at ht
  rw [← mul_le_mul_iff_of_pos_right hY, mul_assoc, mul_comm _ Y, ht]
  exact (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)).trans hm

theorem PrimeQuality.short_interval (hp : PrimeQuality Y Q Z) (hZ : Y ^ 2 ≤ Z)
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (hε₀ : Y⁻¹ ≤ ε) (hε₁ : ε ≤ 1)
    (hsub : E ⊆ (S ×ˢ dyadicPrimes Q) ×ˢ (T ×ˢ dyadicPrimes Q))
    (hd : ∀ e ∈ E, |displacement Y x y e - c| ≤ ε) :
    (E.card : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      detectionError * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      detectionMain * ((S.card : ℝ) * T.card) * ε / Y := by
  obtain ⟨hm, hm₁, hm₂, htime⟩ := grid_control hp.one_le_Y hε₀ hε₁
  have hF : FrequencyControl ⌈Y / ε⌉₊ ({()} : Finset Unit) (fun _ => 0) Y Z := by
    refine ⟨fun k _ l _ z hz => ?_, fun k _ l _ h => (h (Subsingleton.elim _ _)).elim⟩
    simpa [diffTime] using (htime z hz).trans hZ
  have hE : Detected E S T (dyadicPrimes Q) ⌈Y / ε⌉₊ {()} (-(c / Y)) x y
      (fun _ => 0) (fun _ _ => 1) (fun _ _ => 1) := by
    refine ⟨hsub, fun e he => log_near_of_displacement hp.Y_pos
      (hm₂.trans (by linarith [hp.Y_pos])) (hd e he), ?_⟩
    intro e he k hk
    norm_num [markPhase, osc]
  refine (hp.detect hm hS hT (singleton_nonempty ()) hF
    (by intros; simp) (by intros; simp) hE).trans (add_le_add le_rfl ?_)
  simp only [card_singleton, Nat.cast_one, mul_one]
  rw [div_le_div_iff₀ (hp.Y_pos.trans_le hm) hp.Y_pos, mul_assoc _ ε, mul_comm ε]
  exact mul_le_mul_of_nonneg_left hm₁ (mul_nonneg detectionMain_pos.le (by positivity))

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.StripFrequencies
/-!
# Separated frequencies for a thin strip

Distinct pairs of multipliers give separated slopes. If their integer
vectors coincide, a large scalar coefficient supplies separation. If
they differ, horizontal irrationality supplies it.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} [Fintype α] {B : ℕ} {L : Finset ℕ}
  {h : ℕ → ℝ} {k : ℕ → α → ℤ} {W ℓ : α → ℝ} {a R H Y Z : ℝ}

/-- A nondegenerate normal to the strip. The last condition follows from
either the Euclidean or the supremum norm normalization. -/
structure StripNormal (a : ℝ) (ℓ : α → ℝ) : Prop where
  scalar : |a| ≤ 1
  coord : ∀ t, |ℓ t| ≤ 1
  large : 1 / 2 ≤ |a| ∨ ∃ t, 1 ≤ ((Fintype.card α : ℝ) + 1) * |ℓ t|

/-- A finite family of integer linear forms stays away from zero. -/
def HorizontalGap (W : α → ℝ) (R : ℝ) : Prop :=
  ∀ m : α → ℤ, m ≠ 0 → (∀ t, |(m t : ℝ)| ≤ 2 * R + 2) →
    2 * R + 1 ≤ |∑ t, (m t : ℝ) * W t|

def stripSlope (a : ℝ) (W : α → ℝ) (h : ℕ → ℝ) (k : ℕ → α → ℤ) (i : ℕ) : ℝ :=
  h i * a + ∑ t, (k i t : ℝ) * W t

def stripTime (Y a : ℝ) (W : α → ℝ) (h : ℕ → ℝ) (k : ℕ → α → ℤ) (i : ℕ) : ℝ :=
  -(2 * Real.pi * Y) * stripSlope a W h k i

theorem Approximations.slope_bound (A : Approximations L h k ℓ B R)
    (hB : 0 < B) (hn : StripNormal a ℓ) (hW : ∀ t, |W t| ≤ H)
    {i : ℕ} (hi : i ∈ L) :
    |stripSlope a W h k i| ≤ R + Fintype.card α * ((R + 1) * H) := by
  unfold stripSlope
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hn.scalar).trans (A.height _ hi)
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun t _ => ?_
    rw [abs_mul]
    exact mul_le_mul (A.coord hB hn.coord hi t) (hW t) (abs_nonneg _)
      ((abs_nonneg _).trans (A.coord hB hn.coord hi t))

theorem Approximations.slope_sep (A : Approximations L h k ℓ B R)
    (hB : 3 * ((Fintype.card α : ℝ) + 1) ≤ B) (hn : StripNormal a ℓ)
    (hg : HorizontalGap W R) {i j : ℕ} (hi : i ∈ L) (hj : j ∈ L) (hij : i ≠ j) :
    1 / 2 ≤ |stripSlope a W h k i - stripSlope a W h k j| := by
  have hB₀ : 0 < B := by
    have hh : (0 : ℝ) < B := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)]
    exact_mod_cast hh
  by_cases he : k i = k j
  · have hlarge : 1 / 2 ≤ |a| := by
      rcases hn.large with ha | ⟨t, ht⟩
      · exact ha
      · linarith [mul_le_mul_of_nonneg_right hB (abs_nonneg (ℓ t)), A.same_coord hi hj hij he t]
    rw [stripSlope, stripSlope, he, add_sub_add_right_eq_sub, ← sub_mul, abs_mul]
    exact hlarge.trans (le_mul_of_one_le_left (abs_nonneg _) (A.sep _ hi _ hj hij))
  · have hm : (k i - k j) ≠ 0 := sub_ne_zero.mpr he
    have hmk : ∀ t, |((k i - k j) t : ℝ)| ≤ 2 * R + 2 := by
      intro t
      rw [Pi.sub_apply, Int.cast_sub]
      exact (abs_sub _ _).trans (by linarith [A.coord hB₀ hn.coord hi t, A.coord hB₀ hn.coord hj t])
    have hdiff := hg _ hm hmk
    simp only [Pi.sub_apply, Int.cast_sub, sub_mul, sum_sub_distrib] at hdiff
    have hs : |h i * a - h j * a| ≤ 2 * R := by
      rw [← sub_mul, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hn.scalar).trans
        ((abs_sub _ _).trans (by linarith [A.height _ hi, A.height _ hj]))
    have hid :
        (∑ t, (k i t : ℝ) * W t) - ∑ t, (k j t : ℝ) * W t =
          stripSlope a W h k i - stripSlope a W h k j - (h i * a - h j * a) := by
      unfold stripSlope
      ring
    rw [hid] at hdiff
    linarith [hdiff.trans (abs_sub _ _)]

theorem central_grid_time (hY : 1 ≤ Y) {z : ℕ × ℕ} (hz : z ∈ grid ⌈Y⌉₊) :
    |time z| ≤ Y := by
  obtain ⟨hk, hl⟩ := mem_product.mp hz
  have hk' : (z.1 : ℝ) < Y := Nat.lt_ceil.mp (mem_range.mp hk)
  have hl' : (z.2 : ℝ) < Y := Nat.lt_ceil.mp (mem_range.mp hl)
  rw [time, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) z.1, Nat.cast_nonneg (α := ℝ) z.2]

theorem Approximations.control (A : Approximations L h k ℓ B R)
    (hB : 3 * ((Fintype.card α : ℝ) + 1) ≤ B) (hn : StripNormal a ℓ)
    (hg : HorizontalGap W R) (hW : ∀ t, |W t| ≤ H) (hY : 1 ≤ Y)
    (hZ : Y + 16 * Y * (R + Fintype.card α * ((R + 1) * H)) ≤ Z) :
    FrequencyControl ⌈Y⌉₊ L (stripTime Y a W h k) Y Z := by
  have hB₀ : 0 < B := by
    have hh : (0 : ℝ) < B := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)]
    exact_mod_cast hh
  have hY₀ : 0 < Y := by linarith
  have ht : ∀ i ∈ L,
      |stripTime Y a W h k i| ≤ 8 * Y * (R + Fintype.card α * ((R + 1) * H)) := by
    intro i hi
    rw [stripTime, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi * Y)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) hY₀.le)
      (A.slope_bound hB₀ hn hW hi) (abs_nonneg _) (by positivity)
  refine ⟨?_, ?_⟩
  · intro i hi j hj z hz
    unfold diffTime
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith [central_grid_time hY hz, ht i hi, ht j hj]
  · intro i hi j hj hij z hz
    have hsep : 2 * Y ≤ |stripTime Y a W h k i - stripTime Y a W h k j| := by
      rw [stripTime, stripTime, ← mul_sub, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < 2 * Real.pi * Y)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (A.slope_sep hB hn hg hi hj hij)
        (by positivity))
      nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le hY₀.le]
    rw [show stripTime Y a W h k i - stripTime Y a W h k j =
      diffTime (stripTime Y a W h k) i j z - time z by unfold diffTime; ring] at hsep
    linarith [hsep.trans (abs_sub _ _), central_grid_time hY hz]

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.StripPhases
/-!
# Detecting a strip by its phases

The additive discrepancy consists of the scalar incidence error and
the approximation error against the bounded lift. Horizontal integer
multiples contribute exactly one.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α ι κ : Type*} [Fintype α] {B : ℕ} {L : Finset ℕ}
  {h : ℕ → ℝ} {k : ℕ → α → ℤ} {W ℓ : α → ℝ} {a R K Y Δ τ b : ℝ}

/-- A point in a thin strip of the displacement and the lifted torus point.
The coordinate bound holds for the lift used in the incidence. -/
def InStrip (a : ℝ) (ℓ W : α → ℝ) (K τ b Δ : ℝ) : Prop :=
  ∃ v : α → ℝ, (∀ t, |v t| ≤ K) ∧ (∀ t, ∃ m : ℤ, v t + W t * Δ = (m : ℝ)) ∧
    |b + a * Δ - ∑ t, ℓ t * v t| ≤ τ

theorem osc_integer (n : ℤ) : osc (2 * Real.pi) n = 1 := by
  rw [osc, ← Complex.exp_int_mul_two_pi_mul_I n]
  congr 1
  push_cast
  ring

theorem osc_near_integer {x : ℝ} {n : ℤ} (hx : |x - n| ≤ 1 / 16) :
    1 / 2 ≤ (osc (2 * Real.pi) x).re := by
  have he : osc (2 * Real.pi) x = osc (2 * Real.pi) (x - n) := by
    rw [osc_sub, osc_integer, map_one, mul_one]
  have hu : ‖osc (2 * Real.pi) (x - n) - 1‖ ≤ 1 / 2 := by
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := (x - n) * (2 * Real.pi))).trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans (by linarith [Real.pi_lt_four])
  have hr := (Complex.abs_re_le_norm _).trans hu
  rw [sub_re, one_re, abs_le] at hr
  rw [he]
  linarith [hr.1]

theorem Approximations.vector_error (A : Approximations L h k ℓ B R)
    (hK : 1 ≤ K) (hB : 32 * ((Fintype.card α : ℝ) + 1) * K ≤ B)
    {i : ℕ} (hi : i ∈ L) {v : α → ℝ} (hv : ∀ t, |v t| ≤ K) :
    |∑ t, (h i * ℓ t - (k i t : ℝ)) * v t| ≤ 1 / 32 := by
  have hK₀ : 0 < K := by linarith
  have hB₀ : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB
  rw [← mul_le_mul_iff_of_pos_left hB₀]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hB₀.le).trans ?_
  rw [mul_sum]
  refine le_trans (b := ∑ _ : α, K) (sum_le_sum fun t _ => ?_) ?_
  · rw [abs_mul, ← mul_assoc]
    exact (mul_le_of_le_one_left (abs_nonneg _) (A.close i hi t)).trans (hv t)
  · rw [sum_const, card_univ, nsmul_eq_mul]
    linarith

theorem Approximations.phase (A : Approximations L h k ℓ B R)
    (hK : 1 ≤ K) (hB : 32 * ((Fintype.card α : ℝ) + 1) * K ≤ B)
    (hτ : R * τ ≤ 1 / 32) {i : ℕ} (hi : i ∈ L) (he : InStrip a ℓ W K τ b Δ) :
    1 / 2 ≤ (osc (2 * Real.pi) (h i * b + stripSlope a W h k i * Δ)).re := by
  obtain ⟨v, hv, hm, herr⟩ := he
  choose m hm using hm
  refine osc_near_integer (n := ∑ t, k i t * m t) ?_
  have hid :
      h i * b + stripSlope a W h k i * Δ - ((∑ t, k i t * m t : ℤ) : ℝ) =
      h i * (b + a * Δ - ∑ t, ℓ t * v t) + ∑ t, (h i * ℓ t - (k i t : ℝ)) * v t := by
    simp only [stripSlope, Int.cast_sum, Int.cast_mul, ← hm, mul_add, add_mul, sum_mul,
      mul_sub, sub_mul, mul_sum, sum_add_distrib, sum_sub_distrib, mul_assoc]
    ring
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hur := mul_le_mul (A.height _ hi) herr (abs_nonneg _) ((abs_nonneg _).trans (A.height _ hi))
  linarith [hur.trans hτ, A.vector_error hK hB hi hv]

def stripMark (h : ℕ → ℝ) (b : ι → ℝ) (i : ℕ) (s : ι) : ℂ :=
  osc (2 * Real.pi) (h i * b s)

theorem stripMark_phase (Y a : ℝ) (W : α → ℝ) (h : ℕ → ℝ) (k : ℕ → α → ℤ)
    (x : ι → ℝ) (y : κ → ℝ) (b : ι → ℝ) (c : κ → ℝ) (i : ℕ)
    (e : (ι × ℕ) × (κ × ℕ)) :
    markPhase x y (stripTime Y a W h k) (stripMark h b) (stripMark h c) i e.1 e.2 =
      osc (2 * Real.pi)
        (h i * (b e.1.1 - c e.2.1) + stripSlope a W h k i * displacement Y x y e) := by
  have hu : ∀ z, osc (stripTime Y a W h k i) z =
      osc (2 * Real.pi) (-(Y * stripSlope a W h k i) * z) := by
    intro z
    unfold stripTime osc
    congr 1
    push_cast
    ring
  rw [markPhase, stripMark, stripMark, hu, hu, ← osc_add, ← osc_add, ← osc_sub]
  congr 1
  unfold displacement
  ring

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Strip
/-!
# Counting incidences with a thin strip

The estimate applies directly to a strip with arbitrary real vertex
marks. Simultaneous approximation gives as many translated frequencies
as needed at polynomial cost. The prime-sum error is independent of that
number.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α ι κ : Type*} [Fintype α] {B J : ℕ} {x b : ι → ℝ} {y c : κ → ℝ}
  {S : Finset ι} {T : Finset κ} {E : Finset ((ι × ℕ) × (κ × ℕ))}
  {W ℓ : α → ℝ} {a R K H Y Z Q M τ C : ℝ}

/-- The direct strip estimate. Only a polynomial-size frequency window
is needed, and the main term gains a factor of the requested cardinality. -/
theorem PrimeQuality.strip_count (hp : PrimeQuality Y Q Z)
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (hK : 1 ≤ K) (hB : 32 * ((Fintype.card α : ℝ) + 1) * K ≤ B) (hJ : 0 < J)
    (hR : (B : ℝ) ^ Fintype.card α * J ≤ R)
    (hτ : R * τ ≤ 1 / 32) (hn : StripNormal a ℓ)
    (hg : HorizontalGap W R) (hW : ∀ t, |W t| ≤ H)
    (hZ : Y + 16 * Y * (R + Fintype.card α * ((R + 1) * H)) ≤ Z)
    (hsub : E ⊆ (S ×ˢ dyadicPrimes Q) ×ˢ (T ×ˢ dyadicPrimes Q))
    (hd : ∀ e ∈ E, |displacement Y x y e| ≤ 32)
    (he : ∀ e ∈ E, InStrip a ℓ W K τ (b e.1.1 - c e.2.1) (displacement Y x y e)) :
    (E.card : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      detectionError * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      detectionMain * ((S.card : ℝ) * T.card) / (Y * (J : ℝ)) := by
  have hB₁ : 3 * ((Fintype.card α : ℝ) + 1) ≤ B :=
    (show 3 * ((Fintype.card α : ℝ) + 1) ≤ 32 * ((Fintype.card α : ℝ) + 1) by
      linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)]).trans
      ((le_mul_of_one_le_right (by positivity) hK).trans hB)
  have hB₀ : 0 < B := by
    have hh : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB₁
    exact_mod_cast hh
  obtain ⟨L, h, k, hL, A₀⟩ := exists_approximations ℓ hB₀ hJ
  have A : Approximations L h k ℓ B R :=
    ⟨A₀.sep, fun i hi => (A₀.height i hi).trans hR, A₀.close⟩
  have hF := A.control hB₁ hn hg hW hp.one_le_Y hZ
  have hY := hp.Y_pos
  have hm : (⌈Y⌉₊ : ℝ) * 32 ≤ 64 * Y :=
    by linarith [Nat.ceil_lt_add_one hY.le, hp.one_le_Y]
  have hE : Detected E S T (dyadicPrimes Q) ⌈Y⌉₊ L (-(0 / Y)) x y
      (stripTime Y a W h k) (stripMark h b) (stripMark h c) := by
    refine ⟨hsub, fun e h => log_near_of_displacement hY hm (by simpa using hd e h), ?_⟩
    intro e hedge i hi
    rw [stripMark_phase]
    exact A.phase hK hB hτ hi (he e hedge)
  refine (hp.detect (Nat.le_ceil Y) hS hT (card_pos.mp (hJ.trans_le hL)) hF
    (by simp [stripMark]) (by simp [stripMark]) hE).trans (add_le_add le_rfl ?_)
  exact div_le_div_of_nonneg_left (mul_nonneg detectionMain_pos.le (by positivity))
    (by positivity) (mul_le_mul (Nat.le_ceil Y) (Nat.cast_le.mpr hL)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem strip_frequency_window (r : ℕ) (hY : 64 ≤ Y) (hr : (r : ℝ) ≤ Y)
    (hR : 0 ≤ R) (hRY : R ≤ Y) (hC : 0 ≤ C) :
    Y + 16 * Y * (R + r * ((R + 1) * Y ^ C)) ≤ Y ^ (C + 4) := by
  have hY₁ : 1 ≤ Y := by linarith
  have hY₀ : 0 < Y := by linarith
  have hH : 1 ≤ Y ^ C := Real.one_le_rpow hY₁ hC
  have hA : R + r * ((R + 1) * Y ^ C) ≤ 3 * Y ^ 2 * Y ^ C := by
    calc
      _ ≤ Y + Y * ((Y + 1) * Y ^ C) := by gcongr
      _ ≤ Y * (Y * Y ^ C) + Y * ((2 * Y) * Y ^ C) := by
        exact add_le_add (le_mul_of_one_le_right hY₀.le (one_le_mul_of_one_le_of_one_le hY₁ hH))
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hY₀.le)
      _ = _ := by ring
  rw [Real.rpow_add hY₀, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc
    _ ≤ Y ^ 3 * Y ^ C + 16 * Y * (3 * Y ^ 2 * Y ^ C) := by
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left hA (by positivity))
      exact (show Y ≤ Y ^ 3 by simpa using pow_le_pow_right₀ hY₁ (show 1 ≤ 3 by decide)).trans
        (le_mul_of_one_le_right (by positivity) hH)
    _ = 49 * (Y ^ 3 * Y ^ C) := by ring
    _ ≤ Y * (Y ^ 3 * Y ^ C) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.StripEdges
/-!
# Displacement and strip estimates for labelled graphs

The graph convention preserves each distinct ordered pair of prime labels,
including when many pairs occur between two fixed vertices.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift

variable {α ι : Type*} [Fintype α] {B J : ℕ} {X b c : ι → ℝ}
  {S T : Finset ι} {E : Edges ι} {P : Finset ℕ}
  {W ℓ : α → ℝ} {a R K H Y Z Q ε d τ C : ℝ}

/-- Quadruples with a retained pair of labels. -/
def labelQuad (S T : Finset ι) (P : Finset ℕ) (E : Edges ι) :
    Finset ((ι × ℕ) × (ι × ℕ)) :=
  ((S ×ˢ P) ×ˢ (T ×ˢ P)).filter fun e => (e.1.2, e.2.2) ∈ E e.1.1 e.2.1

theorem labelQuad_card (hp : Positions E X P Y Q) (S T : Finset ι) :
    (labelQuad S T P E).card = ∑ i ∈ S, ∑ j ∈ T, (E i j).card := by
  have h : ∀ i j, E i j = (P ×ˢ P).filter (fun e => e ∈ E i j) := by
    intro i j
    ext ⟨p,q⟩
    exact ⟨fun he => mem_filter.mpr ⟨mem_product.mpr (hp.labels he), he⟩,
      fun he => (mem_filter.mp he).2⟩
  refine Eq.trans ?_ (sum_congr rfl (fun i _ => sum_congr rfl fun j _ =>
    congrArg Finset.card (h i j).symm))
  simp only [labelQuad, card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

theorem positions_config (hp : Positions E X P Y Q) (S : Finset ι) :
    Configuration S X Y 2 := by
  refine ⟨fun i _ => ?_, separation_localBound _ hp.sep⟩
  constructor <;> linarith [(hp.scale i).1, (hp.scale i).2, hp.hY]

/-- The signed displacement in the comparison of local charts. -/
def delta (Y : ℝ) (X : ι → ℝ) (i j : ι) (p q : ℕ) : ℝ :=
  Y * Real.log ((q * X j) / (p * X i))

theorem delta_eq (hp : Positions E X P Y Q) {i j : ι} {p q : ℕ} (he : (p,q) ∈ E i j) :
    delta Y X i j p q = displacement Y X X ((i,p),(j,q)) := by
  obtain ⟨hp', hq'⟩ := hp.labels he
  have hp₀ : 0 < (p : ℝ) := hp.qpos.trans_le (hp.band p hp').1
  have hq₀ : 0 < (q : ℝ) := hp.qpos.trans_le (hp.band q hq').1
  have hi := hp.xpos i
  have hj := hp.xpos j
  simp only [delta, displacement, pairLog, Real.log_div (by positivity : (q : ℝ) * X j ≠ 0)
    (by positivity : (p : ℝ) * X i ≠ 0), Real.log_mul hq₀.ne' hj.ne', Real.log_mul hp₀.ne' hi.ne']
  ring

theorem delta_small (hp : Positions E X P Y Q) {i j : ι} {p q : ℕ} (he : (p,q) ∈ E i j) :
    |delta Y X i j p q| ≤ 1 / 10 := by
  obtain ⟨hp', hq'⟩ := hp.labels he
  have hY := hp.ypos
  have hQ := hp.qpos
  have h₁ : Q * Y ≤ p * X i :=
    mul_le_mul (hp.band p hp').1 (hp.scale i).1 hY.le (hQ.trans_le (hp.band p hp').1).le
  have h₂ : Q * Y ≤ q * X j :=
    mul_le_mul (hp.band q hq').1 (hp.scale j).1 hY.le (hQ.trans_le (hp.band q hq').1).le
  have h0 : 0 < Q * Y := by positivity
  rw [delta, abs_mul, abs_of_pos hY, Real.log_div (h0.trans_le h₂).ne' (h0.trans_le h₁).ne',
    abs_sub_comm]
  refine (mul_le_mul_of_nonneg_left ((abs_log_sub_le h0 h₁ h₂).trans
    (div_le_div_of_nonneg_right (hp.loc he) h0.le)) hY.le).trans ?_
  exact le_of_eq (by field_simp)

theorem PrimeQuality.label_short (hp : PrimeQuality Y Q Z) (hZ : Y ^ 2 ≤ Z)
    (hpos : Positions E X (dyadicPrimes Q) Y Q) (hε₀ : Y⁻¹ ≤ ε) (hε₁ : ε ≤ 1)
    (hd : ∀ i ∈ S, ∀ j ∈ T, ∀ ⦃p q⦄, (p,q) ∈ E i j → |delta Y X i j p q - d| ≤ ε) :
    ((∑ i ∈ S, ∑ j ∈ T, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      detectionError * 2 * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      detectionMain * ((S.card : ℝ) * T.card) * ε / Y := by
  rw [← labelQuad_card hpos]
  refine hp.short_interval (c := d) hZ (positions_config hpos S) (positions_config hpos T)
    hε₀ hε₁ (filter_subset _ _) ?_
  rintro ⟨⟨i,p⟩,j,q⟩ he
  obtain ⟨he', hpq⟩ := mem_filter.mp he
  obtain ⟨hi, hj⟩ := mem_product.mp he'
  rw [← delta_eq hpos hpq]
  exact hd _ (mem_product.mp hi).1 _ (mem_product.mp hj).1 hpq

theorem PrimeQuality.label_strip (hp : PrimeQuality Y Q Z)
    (hpos : Positions E X (dyadicPrimes Q) Y Q)
    (hK : 1 ≤ K) (hB : 32 * ((Fintype.card α : ℝ) + 1) * K ≤ B) (hJ : 0 < J)
    (hR : (B : ℝ) ^ Fintype.card α * J ≤ R)
    (hτ : R * τ ≤ 1 / 32) (hn : StripNormal a ℓ)
    (hg : HorizontalGap W R) (hW : ∀ t, |W t| ≤ H)
    (hZ : Y + 16 * Y * (R + Fintype.card α * ((R + 1) * H)) ≤ Z)
    (he : ∀ i ∈ S, ∀ j ∈ T, ∀ ⦃p q⦄, (p,q) ∈ E i j →
      InStrip a ℓ W K τ (b i - c j) (delta Y X i j p q)) :
    ((∑ i ∈ S, ∑ j ∈ T, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      detectionError * 2 * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      detectionMain * ((S.card : ℝ) * T.card) / (Y * (J : ℝ)) := by
  rw [← labelQuad_card hpos]
  refine hp.strip_count (b := b) (c := c) (positions_config hpos S) (positions_config hpos T)
    hK hB hJ hR hτ hn hg hW hZ (filter_subset _ _) ?_ ?_
  · rintro ⟨⟨i,p⟩,j,q⟩ h
    have hpq := (mem_filter.mp h).2
    rw [← delta_eq hpos hpq]
    exact (delta_small hpos hpq).trans (by norm_num)
  · rintro ⟨⟨i,p⟩,j,q⟩ h
    obtain ⟨he', hpq⟩ := mem_filter.mp h
    obtain ⟨hi, hj⟩ := mem_product.mp he'
    rw [← delta_eq hpos hpq]
    exact he _ (mem_product.mp hi).1 _ (mem_product.mp hj).1 hpq

/-- Cost per vertex of the two endpoint sets. -/
def stripCost (Q : ℝ) (J : ℕ) : ℝ :=
  detectionError * 2 * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) +
    detectionMain * 2 / (J : ℝ)

theorem stripCost_nonneg (Q : ℝ) (J : ℕ) : 0 ≤ stripCost Q J := by
  unfold stripCost
  have hx := detectionError_pos
  have hy := detectionMain_pos
  positivity

theorem PrimeQuality.strip_charge (hp : PrimeQuality Y Q Z)
    (hpos : Positions E X (dyadicPrimes Q) Y Q)
    (hK : 1 ≤ K) (hB : 32 * ((Fintype.card α : ℝ) + 1) * K ≤ B) (hJ : 0 < J)
    (hR : (B : ℝ) ^ Fintype.card α * J ≤ R)
    (hτ : R * τ ≤ 1 / 32) (hn : StripNormal a ℓ)
    (hg : HorizontalGap W R) (hW : ∀ t, |W t| ≤ H)
    (hZ : Y + 16 * Y * (R + Fintype.card α * ((R + 1) * H)) ≤ Z)
    (he : ∀ i ∈ S, ∀ j ∈ T, ∀ ⦃p q⦄, (p,q) ∈ E i j →
      InStrip a ℓ W K τ (b i - c j) (delta Y X i j p q)) :
    ((∑ i ∈ S, ∑ j ∈ T, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      stripCost Q J * ((S.card : ℝ) + T.card) := by
  refine (PrimeQuality.label_strip hp hpos hK hB hJ hR hτ hn hg hW hZ he).trans ?_
  rw [stripCost, add_mul]
  have hx := detectionError_pos
  have hy := detectionMain_pos
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_
  · rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [show 0 ≤ (S.card : ℝ) * T.card by positivity]⟩
  · have hY := hp.Y_pos
    have ht := hpos.card_bound T
    calc
      _ ≤ detectionMain * (((S.card : ℝ) + T.card) * (2 * Y)) / (Y * (J : ℝ)) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul (le_add_of_nonneg_right (Nat.cast_nonneg _)) ht
            (Nat.cast_nonneg _) (by positivity)) hy.le) (by positivity)
      _ = _ := by field_simp

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.StripBudget
/-!
# A uniform budget for the strip tests

A single choice works simultaneously for all subgraphs and real
coefficients. Height and polynomial frequency conditions occur explicitly.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift ErdosGRH

variable {α ι : Type*} [Fintype α] {J : ℕ} {X b c : ι → ℝ}
  {S T : Finset ι} {E : Edges ι} {W ℓ : α → ℝ} {a R K Y Q τ C : ℝ}

def cellCount (r : ℕ) (K : ℝ) : ℕ := ⌈32 * ((r : ℝ) + 1) * K⌉₊

/-- A single budget is sufficient for every coefficient and every bin. -/
structure StripBudget (W : α → ℝ) (Y Q K R : ℝ) (J : ℕ) : Prop where
  unit : 1 ≤ K
  count : 0 < J
  height : (cellCount (Fintype.card α) K : ℝ) ^ Fintype.card α * J ≤ R
  gap : HorizontalGap W R
  frequency : ∃ Z H : ℝ, PrimeQuality Y Q Z ∧ (∀ t, |W t| ≤ H) ∧
    Y + 16 * Y * (R + Fintype.card α * ((R + 1) * H)) ≤ Z

theorem StripBudget.R_nonneg (h : StripBudget W Y Q K R J) : 0 ≤ R :=
  le_trans (by positivity) h.height

theorem StripBudget.charge (h : StripBudget W Y Q K R J)
    (hpos : Positions E X (dyadicPrimes Q) Y Q)
    (hτ : R * τ ≤ 1 / 32) (hn : StripNormal a ℓ)
    (he : ∀ i ∈ S, ∀ j ∈ T, ∀ ⦃p q⦄, (p,q) ∈ E i j →
      InStrip a ℓ W K τ (b i - c j) (delta Y X i j p q)) :
    ((∑ i ∈ S, ∑ j ∈ T, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      stripCost Q J * ((S.card : ℝ) + T.card) := by
  obtain ⟨Z, H, hz, hw, hw'⟩ := h.frequency
  exact PrimeQuality.strip_charge hz hpos h.unit (Nat.le_ceil _) h.count h.height hτ hn h.gap hw hw' he

theorem eventually_stripBudget (hGRH : DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q K R : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → 1 ≤ K → R ≤ Y →
    ∀ {α : Type*} [Fintype α] (W : α → ℝ) (J : ℕ), (Fintype.card α : ℝ) ≤ Y → 0 < J →
      (cellCount (Fintype.card α) K : ℝ) ^ Fintype.card α * J ≤ R →
      HorizontalGap W R → (∀ t, |W t| ≤ Y ^ C) → StripBudget W Y Q K R J := by
  filter_upwards [eventually_ge_atTop 64,
    eventually_primeQuality hGRH (C + 4) (by linarith)] with Y hY hp
  intro Q K R hQ₁ hQ₂ hK hRY α _ W J hα hJ hR hg hW
  exact ⟨hK, hJ, hR, hg, Y ^ (C + 4), Y ^ C, hp Q hQ₁ hQ₂, hW,
    strip_frequency_window _ hY hα (le_trans (by positivity) hR) hRY hC⟩

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.StripLayer
/-!
# A layer of consecutive coefficients

An arbitrarily large upper coefficient can be replaced by the center
of an additive bin. The normalized error depends only on that width and
the chosen normal. No bound on the lower coefficient is needed.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift

variable {α ι : Type*} [Fintype α] {J : ℕ} {X U A : ι → ℝ}
  {S T : Finset ι} {E : Edges ι} {W L v : α → ℝ} {a R K Y Q D b Δ : ℝ}

/-- A valid lifted representative of the edge displacement. -/
def EdgeLift (W : α → ℝ) (K Δ : ℝ) (v : α → ℝ) : Prop :=
  (∀ t, |v t| ≤ K) ∧ (∀ t, ∃ m : ℤ, v t + W t * Δ = (m : ℝ))

/-- A test of two consecutive real coefficients. The upper coefficient
moves by at most D across an edge. The lower one then transforms by a
linear function of the displacement up to error D. -/
structure LayerTest (W L : α → ℝ) (K R D Δ b x y : ℝ) : Prop where
  move : |x - y| ≤ D
  large : 128 * (R + 1) * D ≤ |x| ∨ ∃ t, 128 * (R + 1) * D ≤ |L t|
  edge : ∃ v, EdgeLift W K Δ v ∧ |b + y * Δ - ∑ t, L t * v t| ≤ D

theorem exists_strip_normal (a : ℝ) (L : α → ℝ) {M : ℝ} (hM : 0 < M)
    (hl : M ≤ |a| ∨ ∃ t, M ≤ |L t|) :
    ∃ s : ℝ, M ≤ s ∧ StripNormal (a / s) (fun t => L t / s) := by
  let F := insert |a| (univ.image fun t => |L t|)
  have ha : |a| ∈ F := mem_insert_self _ _
  have hv : ∀ t, |L t| ∈ F := fun t =>
    mem_insert_of_mem (mem_image_of_mem _ (mem_univ t))
  let s := F.max' ⟨_, ha⟩
  have hmax : ∀ x ∈ F, x ≤ s := fun x hx => le_max' _ _ hx
  have hs : M ≤ s := hl.elim (fun h => h.trans (hmax _ ha))
    (fun ⟨t, ht⟩ => ht.trans (hmax _ (hv t)))
  have hs₀ := hM.trans_le hs
  refine ⟨s, hs, ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hs₀]
    exact (div_le_one hs₀).mpr (hmax _ ha)
  · intro t
    rw [abs_div, abs_of_pos hs₀]
    exact (div_le_one hs₀).mpr (hmax _ (hv t))
  · have sm : s ∈ F := max'_mem _ _
    rcases mem_insert.mp sm with h | h
    · left
      rw [abs_div, abs_of_pos hs₀, ← h, div_self hs₀.ne']
      norm_num
    · obtain ⟨t, _, ht⟩ := mem_image.mp h
      refine Or.inr ⟨t, ?_⟩
      rw [abs_div, abs_of_pos hs₀, ht, div_self hs₀.ne', mul_one]
      linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)]

theorem LayerTest.normal {x y : ℝ} (he : LayerTest W L K R D Δ b x y)
    (hD : 0 < D) (hR : 0 ≤ R) (ha : |x - a| ≤ D) :
    ∃ s : ℝ, 96 * (R + 1) * D ≤ s ∧ StripNormal (a / s) (fun t => L t / s) := by
  refine exists_strip_normal _ _ (by positivity) ?_
  have hh : 96 * (R + 1) * D + D ≤ 128 * (R + 1) * D := by nlinarith
  rcases he.large with hx | ⟨t, ht⟩
  · left
    have hm : |x| ≤ |x - a| + |a| := by simpa using abs_add_le (x - a) a
    linarith
  · exact Or.inr ⟨t, by linarith⟩

theorem LayerTest.strip {x y s u w : ℝ} (he : LayerTest W L K R D Δ (u - w) x y)
    (hs : 0 < s) (hΔ : |Δ| ≤ 1) (ha : |x - a| ≤ D) :
    InStrip (a / s) (fun t => L t / s) W K (3 * D / s) (u / s - w / s) Δ := by
  obtain ⟨v, ⟨hv, hm⟩, h⟩ := he.edge
  refine ⟨v, hv, hm, ?_⟩
  have hya : |a - y| ≤ 2 * D :=
    (show |a - y| ≤ |a - x| + |x - y| by
      simpa using abs_add_le (a - x) (x - y)).trans (by rw [abs_sub_comm a]; linarith [he.move])
  have hid :
      u / s - w / s + a / s * Δ - ∑ t, L t / s * v t =
        ((u - w + y * Δ - ∑ t, L t * v t) + (a - y) * Δ) / s := by
    simp_rw [div_mul_eq_mul_div, ← sum_div]
    ring
  rw [hid, abs_div, abs_of_pos hs]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hs.le
  rw [abs_mul]
  linarith [(mul_le_of_le_one_right (abs_nonneg (a - y)) hΔ).trans hya]

theorem StripBudget.layer_bin (h : StripBudget W Y Q K R J)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hD : 0 < D)
    (ha : ∀ i ∈ S, |A i - a| ≤ D)
    (he : ∀ i ∈ S, ∀ j ∈ T, ∀ ⦃p q⦄, (p,q) ∈ E i j →
      LayerTest W L K R D (delta Y X i j p q) (U i - U j) (A i) (A j)) :
    ((∑ i ∈ S, ∑ j ∈ T, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      stripCost Q J * ((S.card : ℝ) + T.card) := by
  by_cases hn : ∃ i ∈ S, ∃ j ∈ T, (E i j).Nonempty
  · obtain ⟨i, hi, j, hj, ⟨p, q⟩, hpq⟩ := hn
    obtain ⟨s, hs, hs'⟩ :=
      (he i hi j hj hpq).normal hD h.R_nonneg (ha i hi)
    have hR := h.R_nonneg
    have hs₀ : 0 < s := lt_of_lt_of_le (by positivity) hs
    have hτ : R * (3 * D / s) ≤ 1 / 32 := by
      rw [← mul_div_assoc, div_le_iff₀ hs₀]
      nlinarith
    refine h.charge (b := fun i => U i / s) (c := fun j => U j / s) hp hτ hs' ?_
    exact fun x hx y hy _ _ hxy =>
      (he x hx y hy hxy).strip hs₀ ((delta_small hp hxy).trans (by norm_num)) (ha x hx)
  · have hzero : ∑ i ∈ S, ∑ j ∈ T, (E i j).card = 0 := by
      refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => card_eq_zero.mpr ?_
      exact not_nonempty_iff_eq_empty.mp (fun hE => hn ⟨i, hi, j, hj, hE⟩)
    rw [hzero, Nat.cast_zero, zero_div]
    exact mul_nonneg (stripCost_nonneg _ _) (by positivity)

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.StripBins
/-!
# Summing strip estimates over additive bins

Each edge starts in exactly one bin. Its endpoint lies in an enlarged
bin, with overlap at most five in the sum over all centers.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift

variable {α ι : Type*} [Fintype α] {J : ℕ} {X U A : ι → ℝ}
  {V : Finset ι} {E : Edges ι} {W L : α → ℝ} {a b R K Y Q D : ℝ}

def binIndex (D a : ℝ) : ℤ := ⌊a / D⌋

theorem bin_center (hD : 0 < D) (a : ℝ) :
    |a - (binIndex D a : ℝ) * D| ≤ D := by
  have h₁ := (le_div_iff₀ hD).mp (Int.floor_le (a / D))
  have h₂ := (div_lt_iff₀ hD).mp (Int.lt_floor_add_one (a / D))
  rw [binIndex, abs_le]
  constructor <;> linarith

theorem bin_neighbors (hD : 0 < D) (hne : |a - b| ≤ D) :
    binIndex D a ∈ Icc (binIndex D b - 2) (binIndex D b + 2) := by
  have hab : |a / D - b / D| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_pos hD]
    exact (div_le_one hD).mpr hne
  rw [abs_le] at hab
  have h₁ := Int.floor_le (a / D)
  have h₂ := Int.floor_le (b / D)
  have h₃ := Int.lt_floor_add_one (a / D)
  have h₄ := Int.lt_floor_add_one (b / D)
  unfold binIndex
  refine mem_Icc.mpr ⟨?_, ?_⟩
  · exact_mod_cast (show (⌊b / D⌋ : ℝ) - 2 ≤ (⌊a / D⌋ : ℝ) by linarith)
  · exact_mod_cast (show (⌊a / D⌋ : ℝ) ≤ (⌊b / D⌋ : ℝ) + 2 by linarith)

/-- The enlarged bins have overlap at most five, uniformly in the
range of the function being binned. -/
theorem neighbor_sum (V : Finset ι) (f : ι → ℤ) (L : Finset ℤ) :
    ∑ n ∈ L, ((V.filter fun i => n ∈ Icc (f i - 2) (f i + 2)).card : ℝ) ≤
      5 * (V.card : ℝ) := by
  simp only [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter, Nat.cast_ite, Nat.cast_zero]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, mul_one]
  have hs : (L.filter fun n => n ∈ Icc (f i - 2) (f i + 2)) ⊆
      Icc (f i - 2) (f i + 2) := fun _ hn => (mem_filter.mp hn).2
  have hcard : (Icc (f i - 2) (f i + 2)).card = 5 := by rw [Int.card_Icc]; omega
  exact_mod_cast (card_le_card hs).trans hcard.le

theorem StripBudget.layer_sum (h : StripBudget W Y Q K R J)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hD : 0 < D)
    (he : ∀ i ∈ V, ∀ j ∈ V, ∀ ⦃p q⦄, (p,q) ∈ E i j →
      LayerTest W L K R D (delta Y X i j p q) (U i - U j) (A i) (A j)) :
    ((∑ i ∈ V, ∑ j ∈ V, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      6 * stripCost Q J * (V.card : ℝ) := by
  let f := fun i => binIndex D (A i)
  let I := V.image f
  let S := fun n => V.filter fun i => f i = n
  let T := fun n => V.filter fun i => n ∈ Icc (f i - 2) (f i + 2)
  have hI : ∀ i ∈ V, f i ∈ I := fun i hi => mem_image_of_mem _ hi
  have hsum : ∑ i ∈ V, ∑ j ∈ V, (E i j).card =
      ∑ n ∈ I, ∑ i ∈ S n, ∑ j ∈ T n, (E i j).card := by
    rw [← sum_fiberwise_of_maps_to hI]
    refine sum_congr rfl fun n _ => sum_congr rfl fun i hi => ?_
    obtain ⟨hi', hni⟩ := mem_filter.mp hi
    symm
    refine sum_subset (filter_subset _ _) fun j hj hj' => card_eq_zero.mpr ?_
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨⟨p,q⟩, hpq⟩
    apply hj'
    refine mem_filter.mpr ⟨hj, ?_⟩
    rw [← hni]
    exact bin_neighbors hD (he i hi' j hj hpq).move
  have hS : ∑ n ∈ I, ((S n).card : ℝ) = V.card := by
    simp only [S, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    exact sum_fiberwise_of_maps_to hI _
  have hT : ∑ n ∈ I, ((T n).card : ℝ) ≤ 5 * V.card := neighbor_sum V f I
  rw [hsum, Nat.cast_sum, sum_div]
  calc
    _ ≤ ∑ n ∈ I, stripCost Q J * (((S n).card : ℝ) + (T n).card) := by
      refine sum_le_sum fun n _ => h.layer_bin (a := (n : ℝ) * D) (U := U) (A := A)
        (L := L) hp hD ?_ ?_
      · intro i hi
        rw [← (mem_filter.mp hi).2]
        exact bin_center hD _
      · exact fun i hi j hj _ _ hpq => he i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hpq
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, hS]
      exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hT) (stripCost_nonneg _ _)).trans
        (le_of_eq (by ring))

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ChartEdge
/-!
# From a chart edge to a coefficient layer

For degree two the prescribed slope enters the next coefficient.
At larger degrees the affine drift drops out of both tested coefficients.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Polynomial

variable {α : Type*} [Fintype α] {d : ℕ} {p q : ℝ[X]}
  {W L : α → ℝ} {K F Δ R : ℝ}

/-- Translated local charts agree up to an affine correction, with
the slope fixed by a lift of the displacement. -/
def ChartEdge (d : ℕ) (W L : α → ℝ) (K F Δ : ℝ) (p q : ℝ[X]) : Prop :=
  ∃ (v : α → ℝ) (b : ℝ), EdgeLift W K Δ v ∧ ∀ i ∈ range (d + 1),
    |p.eval (i : ℝ) - q.eval ((i : ℝ) - Δ) - b - (∑ t, L t * v t) * i| ≤ F

def coefficientLoss (d : ℕ) : ℝ :=
  1 + (d : ℝ) * rowWeight d d + rowWeight d (d - 1)

theorem coefficientLoss_pos (d : ℕ) : 0 < coefficientLoss d := by
  have ht := rowWeight_nonneg d d
  have hn := rowWeight_nonneg d (d-1)
  unfold coefficientLoss
  positivity

def upperCoeff (d : ℕ) (p : ℝ[X]) : ℝ := d * p.coeff d

def lowerCoeff (d : ℕ) (p : ℝ[X]) : ℝ := p.coeff (d-1)

def rowAt (d : ℕ) (L : α → ℝ) : α → ℝ := if d = 2 then L else 0

theorem ChartEdge.upper (h : ChartEdge d W L K F Δ p q)
    (hd : 2 ≤ d) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (hF : 0 < F) :
    |upperCoeff d p - upperCoeff d q| ≤ coefficientLoss d * F := by
  obtain ⟨v, b, _, hh⟩ := h
  let e := chartError p q Δ (∑ t, L t * v t) b
  have he : ∀ i ∈ range (d+1), |e.eval (i : ℝ)| ≤ F := by
    simpa only [e, chartError_eval] using hh
  have ht := interpolate_coeff (chartError_degree hd hp hq) he d
  rw [chartError_top hd hq] at ht
  rw [upperCoeff, upperCoeff, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by unfold coefficientLoss; linarith [rowWeight_nonneg d (d-1)])
    hF.le

theorem ChartEdge.layer (h : ChartEdge d W L K F Δ p q)
    (hd : 2 ≤ d) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (hF : 0 < F)
    (hl : 128 * (R + 1) * (coefficientLoss d * F) ≤ |upperCoeff d p| ∨
      ∃ t, 128 * (R + 1) * (coefficientLoss d * F) ≤ |rowAt d L t|) :
    LayerTest W (rowAt d L) K R (coefficientLoss d * F) Δ
      (lowerCoeff d p - lowerCoeff d q) (upperCoeff d p) (upperCoeff d q) := by
  refine ⟨h.upper hd hp hq hF, hl, ?_⟩
  obtain ⟨v, b, hv, hh⟩ := h
  refine ⟨v, hv, ?_⟩
  let e := chartError p q Δ (∑ t, L t * v t) b
  have he : ∀ i ∈ range (d+1), |e.eval (i : ℝ)| ≤ F := by
    simpa only [e, chartError_eval] using hh
  have ht := interpolate_coeff (chartError_degree hd hp hq) he (d-1)
  rw [chartError_next hd hq] at ht
  have hid : ∑ t, rowAt d L t * v t = if d = 2 then ∑ t, L t * v t else 0 := by
    by_cases h : d = 2 <;> simp [rowAt, h]
  rw [hid]
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ hF.le)
  exact le_add_of_nonneg_left (by have := rowWeight_nonneg d d; positivity)

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ChartDrop
/-!
# Lowering the degree of a translated chart

Once both top coefficients are small, removing them changes the
sampled edge error by a controlled amount. The sampling range decreases
by one, so all translated evaluation points remain in the previous range.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Polynomial

variable {α : Type*} [Fintype α] {d : ℕ} {p q : ℝ[X]}
  {W L : α → ℝ} {K F Δ R A x : ℝ}

def withoutTop (d : ℕ) (p : ℝ[X]) := p - C (p.coeff d) * X ^ d

theorem degree_withoutTop (hp : p.natDegree ≤ d) : (withoutTop d p).natDegree ≤ d-1 := by
  have hd : (C (p.coeff d) * X ^ d).natDegree ≤ d :=
    (natDegree_C_mul_le _ _).trans (by simp)
  refine natDegree_le_pred ((natDegree_sub_le_iff_left hd).mpr hp) ?_
  simp [withoutTop, coeff_C_mul]

theorem eval_withoutTop (d : ℕ) (p : ℝ[X]) (x : ℝ) :
    (withoutTop d p).eval x = p.eval x - p.coeff d * x ^ d := by
  simp [withoutTop]

theorem eval_top_le (hd : 1 ≤ d) (ha : |upperCoeff d p| ≤ A) (hx : |x| ≤ d) :
    |p.coeff d * x ^ d| ≤ A * (d : ℝ) ^ d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [upperCoeff, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at ha
  have hp := (le_mul_of_one_le_left (abs_nonneg _) hd').trans ha
  rw [abs_mul, abs_pow]
  exact mul_le_mul hp (pow_le_pow_left₀ (abs_nonneg _) hx d)
    (by positivity) ((abs_nonneg _).trans hp)

def chartCutoff (d : ℕ) (R F : ℝ) : ℝ := 130 * (R + 1) * (coefficientLoss d * F)

def nextError (d : ℕ) (R F : ℝ) : ℝ :=
  F + 2 * chartCutoff d R F * (d : ℝ) ^ d

theorem chartCutoff_pos (hR : 0 ≤ R) (hF : 0 < F) (d : ℕ) :
    0 < chartCutoff d R F := by
  have := coefficientLoss_pos d
  unfold chartCutoff
  positivity

theorem nextError_pos (hR : 0 ≤ R) (hF : 0 < F) (d : ℕ) :
    0 < nextError d R F := by
  have := chartCutoff_pos hR hF d
  unfold nextError
  positivity

theorem ChartEdge.lower (h : ChartEdge d W L K F Δ p q)
    (hd : 1 ≤ d) (hΔ : |Δ| ≤ 1)
    (hp : |upperCoeff d p| ≤ chartCutoff d R F)
    (hq : |upperCoeff d q| ≤ chartCutoff d R F) :
    ChartEdge (d-1) W L K (nextError d R F) Δ (withoutTop d p) (withoutTop d q) := by
  obtain ⟨v, b, hv, he⟩ := h
  refine ⟨v, b, hv, ?_⟩
  intro i hi
  have hi' : (i : ℝ) + 1 ≤ d := by
    have := mem_range.mp hi
    exact_mod_cast (show i+1 ≤ d by omega)
  have hi₁ : |(i : ℝ)| ≤ d := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    linarith
  have hi₂ : |(i : ℝ) - Δ| ≤ d := (abs_sub _ _).trans
    (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith)
  have hx := eval_top_le hd hp hi₁
  have hy := eval_top_le hd hq hi₂
  have hei := he i (mem_range.mpr (by have := mem_range.mp hi; omega))
  rw [eval_withoutTop, eval_withoutTop, nextError, abs_le]
  rw [abs_le] at hx hy hei
  constructor <;> linarith

end ArrayChowla.PrimeTwist.Spectrum
end
