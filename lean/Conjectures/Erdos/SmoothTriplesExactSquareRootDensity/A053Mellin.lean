import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A027PrimeTwist
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A033Mellin

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Mellin.Factors
/-! # Exact cofactorization with an extended convolution -/

noncomputable section
open Finset ArrayChowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace ArrayChowla.Mellin
variable {rowTag : ℕ} [σ₀ : ArrayChowla.Signal rowTag]
open MarkedArithmetic Levels.Band

variable {Y Q P H X : ℝ} {S T : Finset ℕ} {q j : ℕ}

/-- Truncate only the cofactor variable. -/
def shortMark (T : Finset ℕ) (Y : ℝ) (n : ℕ) : ℝ :=
  (mass T)⁻¹ * ∑ p ∈ T, if p ∣ n ∧ n / p ∈ block Y 4 then (1:ℝ) else 0

/-- The cofactor Dirichlet polynomial has these coefficients. -/
def coeff (S : Finset ℕ) (j : ℕ) (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) : ℂ :=
  signalAt n * χ n * (ν S j n:ℂ) * osc τ (Real.log n)

def extended (S T : Finset ℕ) (Y : ℝ) (j : ℕ)
    (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) : ℂ :=
  coeff S j χ τ n * (shortMark T Y n:ℂ)

def primeSum (T : Finset ℕ) (χ : DirichletCharacter ℂ q) (τ : ℝ) : ℂ :=
  ∑ p ∈ T, χ p * osc τ (Real.log p)

/-- The prime polynomial carrying the exact dilation phases. -/
def rotatedSum (T : Finset ℕ) (χ : DirichletCharacter ℂ q) (τ : ℝ) : ℂ :=
  ∑ p ∈ T, rot p * χ p * osc τ (Real.log p)

def cofactor (S : Finset ℕ) (Y : ℝ) (j : ℕ) (χ : DirichletCharacter ℂ q) (τ : ℝ) : ℂ :=
  ∑ n ∈ block Y 4, coeff S j χ τ n

omit σ₀ in
theorem nu_nonneg (S : Finset ℕ) (j n : ℕ) : 0 ≤ ν S j n := by
  have h : 0 ≤ mass S := sum_nonneg (fun _ _ => by positivity)
  refine mul_nonneg (by positivity : 0 ≤ (mass S)⁻¹ ^ j) ?_
  exact sum_nonneg (fun _ _ => by split <;> simp)

omit σ₀ in
theorem shortMark_bounds (T : Finset ℕ) (Y : ℝ) (n : ℕ) :
    0 ≤ shortMark T Y n ∧ shortMark T Y n ≤ mark T n := by
  have h : 0 ≤ mass T := sum_nonneg (fun _ _ => by positivity)
  refine ⟨mul_nonneg (inv_nonneg.mpr h) (sum_nonneg (fun _ _ => by split <;> simp)),
    mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => ?_) (inv_nonneg.mpr h)⟩
  split_ifs <;> norm_num
  tauto

theorem coeff_bound (χ : DirichletCharacter ℂ q) (S : Finset ℕ) (j : ℕ)
    (τ : ℝ) {n : ℕ} (_hn : 0 < n) : ‖coeff S j χ τ n‖ ≤ ν S j n := by
  simp only [coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_osc,
    mul_one, abs_of_nonneg (nu_nonneg _ _ _)]
  exact mul_le_of_le_one_left (nu_nonneg _ _ _)
    ((mul_le_of_le_one_left (norm_nonneg _) (signalAt_bound _)).trans (χ.norm_le_one _))

theorem extended_bound (χ : DirichletCharacter ℂ q) (S T : Finset ℕ) (Y : ℝ)
    (j : ℕ) (τ : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖extended S T Y j χ τ n‖ ≤ ν S j n * mark T n := by
  obtain ⟨hl,hu⟩ := shortMark_bounds T Y n
  rw [extended, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl]
  exact mul_le_mul (coeff_bound χ S j τ hn) hu hl (nu_nonneg _ _ _)

theorem extended_eq (hT : BandBounds T P Q H) (hY : 0 < Y)
    (S : Finset ℕ) (j : ℕ) (χ : DirichletCharacter ℂ q) (τ : ℝ)
    {n : ℕ} (hn : Q*Y ≤ (n:ℝ) ∧ (n:ℝ) ≤ 3*(Q*Y)) :
    extended S T Y j χ τ n = tagged S T j n * χ n * (n:ℂ)^((τ:ℂ)*Complex.I) := by
  have hq : 0 < Q := by linarith [hT.ppos,hT.ple]
  have hn' : n ≠ 0 := Nat.ne_of_gt (Nat.cast_pos.mp ((mul_pos hq hY).trans_le hn.1))
  have he : shortMark T Y n = mark T n := by
    unfold shortMark mark
    congr 1
    refine sum_congr rfl fun p hp => ?_
    by_cases hd : p ∣ n
    · rw [ite_eq_left hd]
      refine ite_eq_left ⟨hd, ?_⟩
      have hpos : (0:ℝ) < p := Nat.cast_pos.mpr (hT.prime p hp).pos
      obtain ⟨hp₁,hp₂⟩ := hT.span p hp
      have he : (p:ℝ) * (↑(n/p):ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' hd
      rw [mem_block (by positivity)]
      constructor
      · apply le_of_mul_le_mul_left _ hpos
        rw [he]
        nlinarith [hn.1]
      apply le_of_mul_le_mul_left _ hpos
      rw [he]
      nlinarith [hn.2]
    simp [hd]
  rw [extended, he, tagged, coeff, osc_log_nat τ hn']
  ring
end ArrayChowla.Mellin
end

-- Chowla.Mellin.Prime
/-! # Prime polynomial estimate normalized by reciprocal mass -/

noncomputable section
open Finset ArrayChowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace ArrayChowla.Mellin
open MarkedArithmetic Levels.Band PrimeTwist Filter

variable {S T : Finset ℕ} {P Q H X U : ℝ}

theorem card_bounds (hT : BandBounds T P Q H) :
    Q / H ≤ (T.card:ℝ) ∧ (mass T)⁻¹ * T.card ≤ 2*Q := by
  have hq : 0 < Q := by linarith [hT.ppos,hT.ple]
  have h := hT.mass_pos
  constructor
  · calc
      _ ≤ Q * mass T := by rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left hT.mass hq.le
      _ ≤ ∑ _p ∈ T, (1:ℝ) := by
        rw [mass, mul_sum]
        refine sum_le_sum fun p hp => ?_
        have hp' := (hT.prime p hp).pos
        rw [mul_one_div, div_le_iff₀ (by positivity), one_mul]
        exact (hT.span p hp).1
      _ = _ := by simp
  rw [inv_mul_le_iff₀ h]
  calc
    _ = ∑ _p ∈ T, (1:ℝ) := by simp
    _ ≤ mass T * (2*Q) := by
      rw [mass, sum_mul]
      refine sum_le_sum fun p hp => ?_
      have hp' := (hT.prime p hp).pos
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul]
      exact (hT.span p hp).2.le

theorem card_power_bound (hT : BandBounds T P Q H) (hU : 0 < U)
    (hH : H ≤ U) (hQ : U^7 ≤ Q) :
    (T.card:ℝ)^((2:ℝ)/3) ≤ (T.card:ℝ) / U^2 := by
  have h₀ : 0 < H := zero_lt_one.trans_le hT.hpos
  have hc : U^6 ≤ (T.card:ℝ) := by
    refine le_trans ?_ (card_bounds hT).1
    rw [le_div_iff₀ h₀]
    exact (mul_le_mul_of_nonneg_left hH (by positivity : (0:ℝ) ≤ U^6)).trans
      (by rw [← pow_succ]; exact hQ)
  have hc₃ : U^2 ≤ (T.card:ℝ)^((1:ℝ)/3) := by
    have he : (U^6)^((1:ℝ)/3) = U^2 := by
      rw [← Real.rpow_natCast_mul hU.le]
      norm_num
    exact he.ge.trans (Real.rpow_le_rpow (by positivity) hc (by norm_num))
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hc₃ (by positivity :
    (0:ℝ) ≤ (T.card:ℝ)^((2:ℝ)/3))).trans ?_
  have hc' : (0:ℝ) < T.card := lt_of_lt_of_le (by positivity) hc
  rw [← Real.rpow_add hc', show (2:ℝ)/3 + 1/3 = 1 by norm_num, Real.rpow_one]

/-- Normalized prime polynomial estimate uniformly through polynomial heights. -/
theorem prime_bound (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ X : ℝ in atTop, ∀ {P Q H U : ℝ}, BandBounds (dyadicPrimes Q) P Q H →
      0 < U → H ≤ U → U^7 ≤ Q → Real.log X ^ 44 ≤ Q → Q ≤ X →
      ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X^C → ∀ (χ : DirichletCharacter ℂ q) (s : ℝ),
        |s| ≤ X^C → (mass (dyadicPrimes Q))⁻¹ * ‖primeSum (dyadicPrimes Q) χ s‖ ≤
          10^7 * Q * (1 / (1 + |s|) + 1 / U^2) := by
  filter_upwards [eventually_norm_twisted_prime_expansion hGRH C hC] with X hX
  intro P Q H U hT hU hH hQ hL hQ' q _ hq χ s hs
  let T := dyadicPrimes Q
  have hm : 0 < mass T := hT.mass_pos
  have hx : 0 < Q := by linarith [hT.ple,hT.ppos]
  have he : primeSum T χ s = ∑ p ∈ T, χ p * (p:ℂ)^((s:ℂ)*Complex.I) := by
    refine sum_congr rfl fun p hp => ?_
    rw [osc_log_nat s (hT.prime p hp).ne_zero]
  have hp : ‖primeSum T χ s‖ ≤
      (T.card:ℝ) * (96 / (1 + |s|) + 576000 / U^2) := by
    rw [he, mul_add]
    refine (hX Q hL hQ' q hq χ s hs).trans (add_le_add ?_ ?_)
    · split
      · exact le_of_eq (by dsimp only [T]; ring)
      positivity
    refine (mul_le_mul_of_nonneg_left (card_power_bound hT hU hH hQ)
      (by norm_num : (0:ℝ) ≤ 576000)).trans ?_
    exact le_of_eq (by dsimp only [T]; ring)
  refine (mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hm.le)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (card_bounds hT).2 (by positivity :
      (0:ℝ) ≤ 96 / (1 + |s|) + 576000 / U^2)).trans ?_
  field_simp
  nlinarith [abs_nonneg s, sq_nonneg U]

end ArrayChowla.Mellin
end

-- Chowla.Mellin.Localization
/-! # Localization on disjoint subintervals by finite Mellin samples -/

noncomputable section
open Finset ArrayChowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace ArrayChowla.Mellin

open Real

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ} {X Q : ℝ} {m : ℕ}

/-- Translate the whole support away from the cut of the Mellin circle. -/
def pos (X : ℝ) (n : ℕ) := 128*π + (Real.log n - Real.log X)

theorem pos_bound (hX : 0 < X) {n : ℕ} (hn : n ∈ block X 8) :
    |pos X n - 128*π| ≤ 16 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast block_pos hX hn
  obtain ⟨hl,hu⟩ := (mem_block (by positivity)).mp hn
  rw [pos, add_sub_cancel_left, abs_le]
  constructor
  · rw [neg_le, neg_sub]
    exact (log_sub_le hX hn').trans ((div_le_iff₀ hn').mpr (by linarith))
  exact (log_sub_le hn' hX).trans ((div_le_iff₀ hX).mpr (by linarith))

theorem common_node (hX : 0 < X) (hQ : 1 ≤ Q) (hm : X ≤ m*Q)
    {n y j : ℕ} (hn : n ∈ block X 8) (hy : y ∈ block X 8)
    (hnj : m * |pos X n - node m j| < Q) (hyj : m * |pos X y - node m j| < Q) :
    |(n:ℝ) - y| ≤ 16*Q^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast block_pos hX hn
  have hy' : (0:ℝ) < y := by exact_mod_cast block_pos hX hy
  have hnm := ((mem_block (by positivity)).mp hn).2
  have hym := ((mem_block (by positivity)).mp hy).2
  have hlog : m * |Real.log n - Real.log y| ≤ 2*Q := by
    rw [show Real.log n - Real.log y = (pos X n - node m j) - (pos X y - node m j)
      by unfold pos; ring]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (Nat.cast_nonneg m)).trans ?_
    linarith
  refine (abs_sub_le_log hn' hy' hnm hym).trans ?_
  calc
    _ ≤ 8 * (m * Q) * |Real.log n - Real.log y| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (abs_nonneg _)
    _ ≤ 16*Q^2 := by linarith only [mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ Q)]

/-- Label each grid node by the value of the test at any incident integer. -/
theorem Windows.labels (h : Windows A B X) (hX : 0 < X) (hQ : 1 ≤ Q)
    (hm : X ≤ m*Q) {c : ι → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1) :
    ∃ v : ℕ → ℂ, (∀ j ∈ range m, ‖v j‖ ≤ 1) ∧
      ∀ n ∈ block X 8, n ∉ edges A B Q →
        ‖test A B c n - smooth m v (pos X n)‖ ≤ 67108864 / Q := by
  classical
  have hp : 0 < m := Nat.pos_of_ne_zero fun he => by simp [he, hX.not_ge] at hm
  have H (j : ℕ) : ∃ w : ℂ, ‖w‖ ≤ 1 ∧
      ∀ n ∈ block X 8, n ∉ edges A B Q → m * |pos X n - node m j| < Q →
      w = test A B c n := by
    by_cases he : ∃ y ∈ block X 8, m * |pos X y - node m j| < Q
    · obtain ⟨y,hy,hj⟩ := he
      refine ⟨test A B c y, h.norm_test hc _, fun n hn he hnj => ?_⟩
      exact (h.stable c he (common_node hX hQ hm hn hy hnj hj)).symm
    exact ⟨0, by simp, fun n hn _ hnj => (he ⟨n, hn, hnj⟩).elim⟩
  let v := fun j => (H j).choose
  have hv : ∀ j ∈ range m, ‖v j‖ ≤ 1 := fun j _ => (H j).choose_spec.1
  refine ⟨v, hv, fun n hn he => ?_⟩
  exact smooth_close hp hQ (pos_bound hX hn) hv (h.norm_test hc _)
    (fun j _ => (H j).choose_spec.2 n hn he)

theorem sq_error (hX : 0 < X) (hQ : 1 ≤ Q) (hs : A.card * Q^5 ≤ X)
    {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 2)
    (he : ∀ n ∈ block X 8, n ∉ edges A B Q → ‖g n‖ ≤ 67108864 / Q) :
    ∑ n ∈ block X 8, ‖g n‖^2 ≤ 10^18 * X / Q^2 := by
  have hq : 0 < Q := by linarith
  let E := edges A B Q
  calc
    _ ≤ ∑ n ∈ block X 8, ((67108864 / Q)^2 + if n ∈ E then 4 else 0) := by
      refine sum_le_sum fun n hn => ?_
      split
      · exact (pow_le_pow_left₀ (norm_nonneg _) (hg n) 2).trans (by linarith [sq_nonneg (67108864 / Q)])
      · rename_i h'
        rw [add_zero]
        exact pow_le_pow_left₀ (norm_nonneg _) (he n hn h') 2
    _ ≤ (8*X) * (67108864 / Q)^2 + (66 * X / Q^3) * 4 := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hs' : ((block X 8).filter (fun n => n ∈ E)) ⊆ E :=
        fun _ h => (mem_filter.mp h).2
      exact add_le_add (mul_le_mul_of_nonneg_right (block_size hX _ (by norm_num)) (by positivity))
        (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hs')).trans
          (edges_size hQ hs)) (by norm_num))
    _ ≤ _ := by
      field_simp
      linarith

/-- From a weighted spectral estimate to maximal interval sums. -/
theorem Windows.localize (h : Windows A B X) (hX : 0 < X) (hQ : 1 ≤ Q)
    (hs : A.card * Q^5 ≤ X) (hm : X ≤ m*Q) (a : ℕ → ℂ) {U E : ℝ}
    (hU : 0 ≤ U) (hE : 0 ≤ E)
    (ha : ∑ n ∈ block X 8, ‖a n‖^2 ≤ X*U^2)
    (hd : ∑ z ∈ grid m, ‖series (block X 8) a (pos X) (time z)‖^2 ≤ m*E^2) :
    (∑ i ∈ A, ‖∑ n ∈ B i, a n‖) ≤ E + 10^9 * X * U / Q := by
  have hp : 0 < m := Nat.pos_of_ne_zero fun he => by simp [he, hX.not_ge] at hm
  have hq : 0 < Q := by linarith
  obtain ⟨c,hc,he⟩ := h.choose_test hX a
  obtain ⟨v,hv,hv'⟩ := h.labels hX hQ hm hc
  let g := fun n => test A B c n - smooth m v (pos X n)
  have hg (n : ℕ) : ‖g n‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    linarith [h.norm_test hc n, smooth_norm m hv (pos X n)]
  have hv'' := sq_error hX hQ hs hg hv'
  have he' : ‖∑ n ∈ block X 8, a n * g n‖ ≤ 10^9 * X * U / Q := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (norm_sum_product_sq_le _ a g).trans
      ((mul_le_mul ha hv'' (by positivity) (by positivity)).trans ?_)
    exact le_of_eq (by ring)
  rw [← he, show (∑ n ∈ block X 8, a n * test A B c n) =
      (∑ n ∈ block X 8, a n * smooth m v (pos X n)) +
      ∑ n ∈ block X 8, a n * g n by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun n _ => by unfold g; ring]
  exact (norm_add_le _ _).trans (add_le_add (adjoint_bound hp _ a _ hv hE hd) he')

end ArrayChowla.Mellin
end

-- Chowla.Mellin.Products
/-! # The finite Mellin transform of the extended marked sequence -/

noncomputable section
open Finset ArrayChowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace ArrayChowla.Mellin

variable {rowTag : ℕ} [σ₀ : ArrayChowla.Signal rowTag]
open MarkedArithmetic Levels.Band

variable {Y Q P H D X : ℝ} {S T : Finset ℕ} {q j : ℕ}

omit σ₀ in
theorem nu_mul (hS : BandBounds S P D H) (hT : BandBounds T P Q H)
    (hd : Disjoint S T) {p : ℕ} (hp : p ∈ T) (j n : ℕ) :
    ν S j (p*n) = ν S j n := by
  unfold ν Levels.Band.count
  congr 1
  refine sum_congr rfl fun v _ => ?_
  have hc : Nat.Coprime (∏ i, (v i : ℕ)) p := by
    refine Nat.Coprime.prod_left fun i _ => ?_
    apply (Nat.coprime_primes (hS.prime _ (v i).property) (hT.prime _ hp)).mpr
    exact fun he => disjoint_left.mp hd (v i).property (he.symm ▸ hp)
  simp only [hc.dvd_mul_left]

theorem coeff_mul (act : Acts T) (hS : BandBounds S P D H) (hT : BandBounds T P Q H)
    (hd : Disjoint S T) {p : ℕ} (hp : p ∈ T) {n : ℕ} (hn : 0 < n)
    (j : ℕ) (χ : DirichletCharacter ℂ q) (s : ℝ) :
    coeff S j χ s (p*n) = (rot p * χ p * osc s (Real.log p)) * coeff S j χ s n := by
  have hp' := (hT.prime _ hp).pos
  rw [coeff, act p hp, nu_mul hS hT hd hp, Nat.cast_mul, map_mul,
    Nat.cast_mul, Real.log_mul (by positivity) (by positivity), osc_add, coeff]
  ring

omit σ₀ in
theorem shortMark_sum (hT : BandBounds T P Q H) (hY : 0 < Y) (f : ℕ → ℂ) :
    (∑ n ∈ block (Q*Y) 8, f n * (shortMark T Y n:ℂ)) =
      ((mass T:ℂ))⁻¹ * ∑ p ∈ T, ∑ k ∈ block Y 4, f (p*k) := by
  have hq : 0 < Q := by linarith [hT.ppos,hT.ple]
  simp only [shortMark, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum,
    apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  simp_rw [mul_left_comm (f _ : ℂ) ((mass T:ℂ))⁻¹, ← mul_sum]
  congr 1
  simp_rw [mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter]
  symm
  have hp' := (hT.prime p hp).pos
  refine sum_bij (fun k _ => p*k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    refine mem_filter.mpr ⟨?_,dvd_mul_right _ _, by rwa [Nat.mul_div_cancel_left k hp']⟩
    obtain ⟨hl,hu⟩ := hT.span p hp
    obtain ⟨h1,h2⟩ := (mem_block (by positivity)).mp hk
    rw [mem_block (by positivity), Nat.cast_mul]
    exact ⟨by linarith [mul_le_mul hl h1 (by positivity) (by positivity)],
      by linarith [mul_le_mul hu.le h2 (by positivity) (by positivity)]⟩
  · intro i _ k _ he
    exact Nat.eq_of_mul_eq_mul_left hp' he
  intro n hn
  obtain ⟨_,hd,hk⟩ := mem_filter.mp hn
  exact ⟨n/p,hk,Nat.mul_div_cancel' hd⟩

theorem shortMark_factor (act : Acts T) (hS : BandBounds S P D H) (hT : BandBounds T P Q H)
    (hd : Disjoint S T) (hY : 0 < Y)
    (j : ℕ) (χ : DirichletCharacter ℂ q) (s : ℝ) :
    (∑ n ∈ block (Q*Y) 8, extended S T Y j χ s n) =
      ((mass T:ℂ))⁻¹ * rotatedSum T χ s * cofactor S Y j χ s := by
  unfold extended
  rw [shortMark_sum hT hY, rotatedSum, cofactor, mul_assoc, sum_mul]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [coeff_mul act hS hT hd hp (block_pos hY hn)]

theorem transform_factor (act : Acts T) (hS : BandBounds S P D H) (hT : BandBounds T P Q H)
    (hd : Disjoint S T) (hY : 0 < Y)
    (j : ℕ) (χ : DirichletCharacter ℂ q) (τ t : ℝ) :
    ‖series (block (Q*Y) 8) (extended S T Y j χ τ) (pos (Q*Y)) t‖ =
      (mass T)⁻¹ * ‖rotatedSum T χ (τ+t)‖ * ‖cofactor S Y j χ (τ+t)‖ := by
  have he : series (block (Q*Y) 8) (extended S T Y j χ τ) (pos (Q*Y)) t =
      osc t (128*Real.pi - Real.log (Q*Y)) *
      ∑ n ∈ block (Q*Y) 8, extended S T Y j χ (τ+t) n := by
    rw [series, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [show pos (Q*Y) n = (128*Real.pi - Real.log (Q*Y)) + Real.log n by unfold pos; ring,
      osc_add]
    simp only [extended, coeff, osc_add_left]
    ring
  rw [he, shortMark_factor act hS hT hd hY, norm_mul, norm_osc, one_mul, norm_mul, norm_mul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.mass_pos.le]

theorem coeff_series (S : Finset ℕ) (Y : ℝ) (j : ℕ) (χ : DirichletCharacter ℂ q)
    (τ t : ℝ) :
    cofactor S Y j χ (τ+t) =
      series (block Y 4) (coeff S j χ τ) (fun i => Real.log i) t := by
  simp only [cofactor, coeff, osc_add_left, series, mul_assoc]

end ArrayChowla.Mellin
end

-- Chowla.Mellin.Finite
/-! # Maximal interval sums from finite Mellin estimates -/

noncomputable section
open Finset ArrayChowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace ArrayChowla.Mellin

variable {rowTag : ℕ} [σ₀ : ArrayChowla.Signal rowTag]
open Levels.Band MarkedArithmetic

variable {S T : Finset ℕ} {P D H Q Y U τ : ℝ} {q j m : ℕ} {ι : Type*}

theorem cofactor_energy (hY : 0 < Y) (hm : Y ≤ (m:ℝ)) (χ : DirichletCharacter ℂ q)
    (τ : ℝ) (hmom : ∑ n ∈ block Y 4, ν S j n ^ 2 ≤ Y*U^2) :
    ∑ z ∈ grid m, ‖cofactor S Y j χ (τ + time z)‖^2 ≤ 10^9 * (m:ℝ)^2 * (Y*U^2) := by
  have hs (n : ℕ) (hn : n ∈ block Y 4) : Y/10 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 10*Y := by
    obtain ⟨hl,hu⟩ := (mem_block (by positivity)).mp hn
    constructor <;> linarith
  simp_rw [coeff_series]
  refine (weighted_energy _ _ hY hm hs).trans
    (mul_le_mul_of_nonneg_left (le_trans ?_ hmom) (by positivity))
  exact sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (coeff_bound χ S j τ
    (block_pos hY hi)) _

theorem windowed_character (act : Acts T) (hS : BandBounds S P D H) (hT : BandBounds T P Q H)
    (hd : Disjoint S T) (hY : 1 ≤ Y) (hU : 1 ≤ U) (hQ : U^2 ≤ Q)
    (hm : Y ≤ (m:ℝ)) (hm' : (m:ℝ) ≤ 2*Y)
    (χ : DirichletCharacter ℂ q)
    (hmom : ∑ n ∈ block Y 4, ν S j n ^ 2 ≤ Y*U^2)
    (hw : ∑ n ∈ block (Q*Y) 8, (ν S j n * mark T n)^2 ≤ (Q*Y)*U^2)
    (hp : ∀ i ∈ grid m, ∀ z ∈ grid m,
      (mass T)⁻¹ * ‖primeSum T (1 : DirichletCharacter ℂ 1) (time i - time z)‖ ≤
      10^7 * Q * (1/(1+|time i - time z|) + 1/U^4))
    (hl : ∀ z ∈ grid m, ‖cofactor S Y j χ (τ + time z)‖ ≤ 8*Y/U^4)
    {A : Finset ι} {B : ι → Finset ℕ}
    (win : Windows A B (Q*Y)) (hs : A.card * Q^5 ≤ Q*Y) :
    ∑ i ∈ A, ‖∑ n ∈ B i, tagged S T j n * χ n *
      (n:ℂ)^((τ:ℂ)*Complex.I)‖ ≤ (Q*Y)*(10^20/U) := by
  have hq := hT.ppos.trans hT.ple
  have hq' := zero_lt_one.trans_le hq
  have hy := zero_lt_one.trans_le hY
  have hu := zero_lt_one.trans_le hU
  let a := extended S T Y j χ τ
  have ha : ∑ n ∈ block (Q*Y) 8, ‖a n‖^2 ≤ Q*Y*U^2 := by
    refine le_trans (sum_le_sum fun n hn => ?_) hw
    exact pow_le_pow_left₀ (norm_nonneg _) (extended_bound χ S T Y j τ
      (block_pos (mul_pos hq' hy) hn)) 2
  have he : ∑ z ∈ grid m, ‖series (block (Q*Y) 8) a (pos (Q*Y)) (time z)‖^2 ≤
      m * (10^16 * (Q*Y)/U)^2 := by
    dsimp only [a]
    simp_rw [transform_factor act hS hT hd hy]
    let e (z : ℕ × ℕ) (p : ℕ) := osc (τ + time z) (Real.log p)
    refine grid_estimate hq' hU hy hm' (inv_nonneg.mpr hT.mass_pos.le)
      (card_bounds hT).2 (fun p => rot p * χ p) e
      (fun z => ‖cofactor S Y j χ (τ + time z)‖) ?_ ?_
      (fun z hz => pow_le_pow_left₀ (norm_nonneg _) (hl z hz) 2)
      (cofactor_energy hy hm χ τ hmom)
    · intro p _
      rw [norm_mul,norm_rot,one_mul]
      exact χ.norm_le_one _
    intro i hi z hz
    have hker : waveKernel T e i z =
        primeSum T (1 : DirichletCharacter ℂ 1) (time i - time z) := by
      refine sum_congr rfl fun p _ => ?_
      dsimp only [e]
      rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul, ← osc_sub_left, add_sub_add_left_eq_sub]
    rw [hker, neg_add_eq_sub, abs_sub_comm]
    exact hp i hi z hz
  have hx : Q*Y ≤ m*Q := by rw [mul_comm Q]; exact mul_le_mul_of_nonneg_right hm hq'.le
  refine le_trans ?_ ((win.localize (by positivity) hq hs hx a hu.le (by positivity :
    0 ≤ 10^16 * (Q*Y)/U) ha he).trans ?_)
  · apply le_of_eq
    exact sum_congr rfl fun i hi => congrArg norm
      (sum_congr rfl fun n hn => (extended_eq hT hy S j χ τ (win.bounds i hi n hn)).symm)
  field_simp
  linarith

end ArrayChowla.Mellin
end
