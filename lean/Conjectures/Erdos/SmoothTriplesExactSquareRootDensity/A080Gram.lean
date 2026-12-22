import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A010MarkedArithmetic
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A054Gram
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A061Waves

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Gram.LawWeight
/-! # The outer mark in the ordinary-law problem

It uses an unweighted average of prime kernels, not the reciprocal-mass
normalization used in the auxiliary bands. Its first moment is exactly
one, and its diagonal variance costs at most twice the lower endpoint
divided by the number of primes.
-/

noncomputable section
noncomputable section
open Finset Function
open scoped BigOperators ComplexConjugate

namespace ArrayChowla.Gram
open Erase (periodMean modulus modulus_pos dvd_modulus)
open Levels Levels.Band Levels.Harmonic
open Law (primes markMean markMean_nonneg mem_primes)

variable {H p q : ℕ}

def oldPeriod (H : ℕ) := modulus (primes H)

def oldBound (H : ℕ) : ℝ := 1 + 2*(H:ℝ)/(primes H).card

lemma old_prime (H p : ℕ) (hp : p ∈ primes H) : p.Prime := (mem_primes.mp hp).2

lemma old_pos (H : ℕ) : 0 < oldPeriod H := modulus_pos (old_prime H)

lemma old_periodic (H : ℕ) : Periodic (markMean H 0) (oldPeriod H) := by
  intro z
  simp only [markMean,expect_eq_sum_div_card]
  congr 1
  exact sum_congr rfl fun p h => by simp [Erase.mark, oldPeriod, ← Nat.dvd_add_iff_left (dvd_modulus h)]

lemma mark_as_hit (p z : ℕ) : Erase.mark p z = p * hit p z := by
  simp only [Erase.mark,hit]
  split <;> simp

lemma pm_kernel (hp : 0 < p) : periodMean p (Erase.mark p) = 1 := by
  have he : Erase.mark p = fun z => p * hit p z := funext (mark_as_hit p)
  rw [he,pm_mul,pm_hit hp,mul_one_div,div_self (by positivity)]

lemma kernel_periodic (p : ℕ) : Periodic (Erase.mark p) p := by
  intro n
  simp [Erase.mark]

lemma old_mean (hs : (primes H).Nonempty) : periodMean (oldPeriod H) (markMean H 0) = 1 := by
  have hc : 0 < (primes H).card := card_pos.mpr hs
  have hh (p : ℕ) (h : p ∈ primes H) : periodMean (oldPeriod H) (Erase.mark p) = 1 :=
    (pm_multiple (old_pos H) (dvd_modulus h) (kernel_periodic p)).trans
      (pm_kernel (old_prime H p h).pos)
  have he : markMean H 0 = fun z => (∑ p ∈ primes H, Erase.mark p z) *
      ((primes H).card:ℝ)⁻¹ := by
    funext z
    simp only [markMean,expect_eq_sum_div_card,div_eq_mul_inv]
  rw [he,pm_mul',pm_sum _ _ Erase.mark, sum_congr rfl hh, sum_const, nsmul_eq_mul,
    mul_one, mul_inv_cancel₀ (by positivity)]

private lemma old_pair (h : p ∈ primes H) (k : q ∈ primes H) :
    periodMean (oldPeriod H) (fun z => Erase.mark p z * Erase.mark q z) ≤
      1 + (if p = q then 2*(H:ℝ) else 0) := by
  have hp := old_prime H p h
  have hq := old_prime H q k
  by_cases he : p = q
  · subst q
    have heq : (fun z => Erase.mark p z * Erase.mark p z) =
        fun z => (p:ℝ) * Erase.mark p z := by
      funext z
      simp only [Erase.mark]
      split <;> simp
    rw [heq,pm_mul,pm_multiple (old_pos H) (dvd_modulus h) (kernel_periodic p),
      pm_kernel hp.pos,ite_eq_left rfl]
    have he : (p:ℝ) < 2*H := by exact_mod_cast (mem_primes.mp h).1.2
    linarith
  · have hc := (Nat.coprime_primes hp hq).mpr he
    have hd := hc.mul_dvd_of_dvd_of_dvd (dvd_modulus h) (dvd_modulus k)
    have hh : Periodic (fun z => Erase.mark p z * Erase.mark q z) (p*q) := by
      intro z
      simp only [Erase.mark, ← Nat.dvd_add_iff_left (dvd_mul_right p q),
        ← Nat.dvd_add_iff_left (dvd_mul_left q p)]
    rw [pm_multiple (old_pos H) hd hh, pm_independent hp.pos hq.pos hc
      (kernel_periodic p) (kernel_periodic q), pm_kernel hp.pos, pm_kernel hq.pos,
      ite_eq_right he,add_zero,one_mul]

lemma old_second (hs : (primes H).Nonempty) :
    periodMean (oldPeriod H) (fun z => markMean H 0 z ^ 2) ≤ oldBound H := by
  have hc : 0 < (primes H).card := card_pos.mpr hs
  have he (z : ℕ) : markMean H 0 z ^ 2 =
      (∑ p ∈ primes H, ∑ q ∈ primes H, Erase.mark p z * Erase.mark q z) *
        (((primes H).card:ℝ)⁻¹)^2 := by
    rw [markMean,expect_eq_sum_div_card, div_eq_mul_inv, mul_pow,sq (∑ _ ∈ _, _),sum_mul_sum]
  simp_rw [he]
  rw [pm_mul',pm_sum _ _ (fun p z => ∑ q ∈ primes H, Erase.mark p z * Erase.mark q z)]
  calc
    _ ≤ (∑ p ∈ primes H, ∑ q ∈ primes H, ((1:ℝ) +
        (if p = q then 2*(H:ℝ) else 0))) * (((primes H).card:ℝ)⁻¹)^2 := by
      refine mul_le_mul_of_nonneg_right (sum_le_sum fun p h => ?_) (sq_nonneg _)
      rw [pm_sum _ _ (fun q z => Erase.mark p z * Erase.mark q z)]
      exact sum_le_sum fun q k => old_pair h k
    _ = (((primes H).card:ℝ)^2 + (primes H).card * (2*(H:ℝ))) *
        (((primes H).card:ℝ)⁻¹)^2 := by
      simp only [sum_add_distrib]
      congr 2
      · simp [sq]
      · rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun p h => by simp [h]
    _ = _ := by unfold oldBound; field_simp

lemma old_harmonic {S : Finset ℕ} (hw : Window S 256) (hs : (primes H).Nonempty) :
    ∑ n ∈ S, markMean H 0 n / (n:ℝ) ≤ 9 := by
  have hc : 0 < (primes H).card := card_pos.mpr hs
  have h (p : ℕ) (hp : p ∈ primes H) :
      ∑ n ∈ S, Erase.mark p n / (n:ℝ) ≤ 9 := by
    have hpp := (old_prime H p hp).pos
    have hh := Ladder.window_multiples (j := 8) hw hpp
    have he : (∑ n ∈ S, Erase.mark p n / (n:ℝ)) =
        (p:ℝ) * ∑ n ∈ S, (if p ∣ n then (1:ℝ) else 0) / (n:ℝ) := by
      rw [mul_sum]
      exact sum_congr rfl fun n _ => by rw [mark_as_hit,hit,mul_div_assoc]
    rw [he]
    refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq ?_
    rw [mul_div_cancel₀ _ (by positivity)]
    norm_num
  have he (n : ℕ) : markMean H 0 n / (n:ℝ) =
      (∑ p ∈ primes H, Erase.mark p n / (n:ℝ)) / (primes H).card := by
    rw [markMean,expect_eq_sum_div_card,div_right_comm,sum_div]
  simp_rw [he]
  rw [← sum_div,sum_comm,div_le_iff₀ (by positivity)]
  exact (sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])

end ArrayChowla.Gram
end
end

-- Chowla.Gram.WeightedProduct
/-! # Weighted off-diagonal estimates on the shorter-prime scale

The old mark can stay in the Gram pairing. Its second moment is used
only for clipping. Keep the covering mesh separate from the entropy
parameter so the mesh may improve arbitrarily slowly.
-/

noncomputable section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace ArrayChowla.Gram
open Erase (periodMean modulus modulus_pos)
open Levels Levels.Band Levels.Harmonic
open Law (primes markMean markMean_nonneg)

variable {H h : ℕ} {P Q : Finset ℕ} {R ρ r : ℝ} {W : Waves} {d : ℕ}

/-- Product of the second centered mark and the old weight. -/
def oldGap (H : ℕ) (Q : Finset ℕ) (z : ℕ) := gap Q z * markMean H 0 z

lemma oldGap_periodic (H : ℕ) (Q : Finset ℕ) :
    Periodic (oldGap H Q) (modulus Q * oldPeriod H) := by
  have h₁ : Periodic (gap Q) (modulus Q * oldPeriod H) := by
    simpa only [nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] using (gap_periodic Q).nsmul (oldPeriod H)
  have h₂ : Periodic (markMean H 0) (modulus Q * oldPeriod H) := by
    simpa only [nsmul_eq_mul,Nat.cast_id] using (old_periodic H).nsmul (modulus Q)
  exact fun z => congrArg₂ (· * ·) (h₁ z) (h₂ z)

lemma oldGap_abs (hq : ∀ p ∈ Q, Nat.Prime p) (hs : Q.Nonempty)
    (hH : (primes H).Nonempty) (hd : Disjoint Q (primes H)) :
    periodMean (modulus Q * oldPeriod H) (fun y => |oldGap H Q y|) ≤ 2 := by
  have he : (fun y => |oldGap H Q y|) = (fun y => |gap Q y| * markMean H 0 y) := by
    funext y
    rw [oldGap,abs_mul,abs_of_nonneg (markMean_nonneg H 0 _)]
  have hf : Periodic (fun y => |gap Q y|) (modulus Q) :=
    fun y => congrArg abs (gap_periodic Q y)
  rw [he,pm_independent (modulus_pos hq) (old_pos H)
    (coprime_moduli hq (old_prime H) hd) hf (old_periodic H),old_mean hH,mul_one]
  exact pm_gap_abs hq hs

lemma oldGap_sq (hq : ∀ p ∈ Q, Nat.Prime p) (hs : Q.Nonempty)
    (hH : (primes H).Nonempty) (hd : Disjoint Q (primes H)) :
    periodMean (modulus Q * oldPeriod H) (fun y => (oldGap H Q y)^2) ≤
      oldBound H / mass Q := by
  have hf : Periodic (fun y => gap Q y ^ 2) (modulus Q) :=
    fun y => congrArg (· ^ 2) (gap_periodic Q y)
  have hg : Periodic (fun y => markMean H 0 y ^ 2) (oldPeriod H) :=
    fun y => congrArg (· ^ 2) (old_periodic H y)
  simp only [oldGap,mul_pow]
  rw [pm_independent (modulus_pos hq) (old_pos H)
    (coprime_moduli hq (old_prime H) hd) hf hg]
  exact (mul_le_mul (pm_gap_sq hq hs) (old_second hH)
    (pm_nonneg fun _ => sq_nonneg _) (by have := mass_pos hq hs; positivity)).trans_eq (by ring)

/-- Weighted diagonal, using the old mark just once. -/
lemma oldGap_diagonal (hq : ∀ p ∈ Q, Nat.Prime p) (hs : Q.Nonempty)
    (hH : (primes H).Nonempty) (hd : Disjoint Q (primes H)) :
    periodMean (modulus Q * oldPeriod H) (fun y => gap Q y ^ 2 * markMean H 0 y) ≤
      1 / mass Q := by
  have hf : Periodic (fun y => gap Q y ^ 2) (modulus Q) :=
    fun y => congrArg (· ^ 2) (gap_periodic Q y)
  rw [pm_independent (modulus_pos hq) (old_pos H)
    (coprime_moduli hq (old_prime H) hd) hf (old_periodic H), old_mean hH, mul_one]
  exact pm_gap_sq hq hs

/-- The mesh may be fixed first and R subsequently taken as large as needed. -/
def LooseNet (W : Waves) (h : ℕ) (R ρ : ℝ) : Prop :=
  ∃ D : Finset Word, Net W h D ρ ∧ Real.log (4 * (D.card:ℝ)^2) ≤ R

lemma loose_price (hr : 1 ≤ R) (hd : Real.log (4 * (d:ℝ)) ≤ R) :
    blockPrice d (1/R^8) (2*ρ) (R^2) (R^2) 2 R ≤ 8/R + 8*ρ := by
  have h : 0 < R := zero_lt_one.trans_le hr
  unfold blockPrice rowPrice
  calc
    _ ≤ 2*R/R^2 + 4*R^2*(1/R^8)*(R^2)^2 + 2*(2*ρ*2 + R/R^2) := by gcongr
    _ = 4/R + 4/R^2 + 8*ρ := by field_simp; ring
    _ ≤ 8/R + 8*ρ := by
      gcongr
      field_simp
      linarith

lemma old_mass_le (hq : ∀ p ∈ Q, Nat.Prime p) (hs : Q.Nonempty)
    (hm : oldBound H / mass Q ≤ R) : (mass Q)⁻¹ ≤ R := by
  have hh : 1 ≤ oldBound H := le_add_of_nonneg_right (by positivity)
  rw [← one_div]
  exact (div_le_div_of_nonneg_right hh (mass_pos hq hs).le).trans hm

theorem weighted_envelope (hn : LooseNet W h R ρ) (hh : 0 < h) (hr : 1 ≤ R)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hm : oldBound H / mass P ≤ R) (hl : ∀ p ∈ P, 2/(p:ℝ)+1/(h:ℝ) ≤ 1/R^9)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs' : Q.Nonempty)
    (hm' : oldBound H / mass Q ≤ R) (hd : Disjoint P Q)
    (hH : (primes H).Nonempty) (hd₁ : Disjoint P (primes H)) (hd₂ : Disjoint Q (primes H)) :
    HasEnvelope (products W) h (fun n => ((gap P n * oldGap H Q n:ℝ):ℂ))
      (modulus P * (modulus Q * oldPeriod H)) (8/R + 8*ρ) := by
  obtain ⟨D,hD,hcard⟩ := hn
  obtain ⟨E,he,hn'⟩ := hD.products
  have hpos : 0 < E.card := card_pos.mpr hn'.nonempty
  have hc : Real.log (4 * (E.card:ℝ)) ≤ R :=
    (Real.log_le_log (by positivity : (0:ℝ) < 4*E.card)
      (mul_le_mul_of_nonneg_left (show (E.card:ℝ) ≤ (D.card:ℝ)^2 by exact_mod_cast he)
        (by norm_num))).trans hcard
  have h : 0 < R := zero_lt_one.trans_le hr
  have ht : R^2 * (1/R^8 * R^2) ≤ 1 := by
    rw [show R^2 * (1/R^8 * R^2) = 1/R^4 by field_simp]
    exact div_le_self zero_le_one (one_le_pow₀ hr)
  exact (independent_envelope hn' hh hp hs (Nat.mul_pos (modulus_pos hq) (old_pos H))
    ((coprime_moduli hp hq hd).mul_right (coprime_moduli hp (old_prime H) hd₁))
    (oldGap_periodic H Q) (by positivity) (scale_row hr hp (old_mass_le hp hs hm) hl)
    (by positivity) (by positivity) ht (oldGap_abs hq hs' hH hd₂)
    ((oldGap_sq hq hs' hH hd₂).trans hm')).mono (loose_price hr hc)

end ArrayChowla.Gram
end
end

-- Chowla.Gram.WeightedPair
/-! # The old mark as a density in the harmonic pairing -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace ArrayChowla.Gram
open Erase (periodMean modulus modulus_pos)
open Levels Levels.Band Levels.Harmonic
open Law (primes markMean markMean_nonneg)

variable {H h q : ℕ} {P Q : Finset ℕ} {X R ρ : ℝ} {W : Waves}
  {a b : Word}

lemma periodic_harmonic {g : ℕ → ℝ} (hq : 0 < q) (hx : (q:ℝ) ≤ X)
    (hg : Periodic g q) (hn : ∀ z, 0 ≤ g z) :
    (∑ n ∈ window X, harmonicWeight n * g n) ≤ 512 * periodMean q g := by
  have hh : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hX : 0 < X := by linarith
  have hsub : window X ⊆ range (⌈X*16⌉₊+1) := by
    intro n h
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Iic.mp (mem_filter.mp h).1))
  have hbound (n : ℕ) (h : n ∈ window X) : harmonicWeight n ≤ 16 / X := by
    have hn' := (window_bound hX).positive n h
    rw [harmonicWeight, ← one_div, div_le_div_iff₀ (by positivity) hX]
    linarith only [(mem_window.mp h).1]
  have hlen : (↑(⌈X*16⌉₊+1):ℝ)+q ≤ 32*X := by
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ X*16 by positivity)]
  calc
    _ ≤ ∑ n ∈ window X, 16 / X * g n :=
      sum_le_sum fun n h => mul_le_mul_of_nonneg_right (hbound n h) (hn n)
    _ ≤ ∑ n ∈ range (⌈X*16⌉₊+1), 16 / X * g n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => mul_nonneg (by positivity) (hn n))
    _ ≤ 16 / X * (32*X * periodMean q g) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((range_bound hq hg hn _).trans (mul_le_mul_of_nonneg_right hlen (pm_nonneg hn)))
        (by positivity)
    _ = _ := by field_simp; ring

def weightedMeasure (H n : ℕ) : ℝ := harmonicWeight n * markMean H 0 n

lemma weighted_nonneg (H n : ℕ) : 0 ≤ weightedMeasure H n :=
  mul_nonneg (harmonic_nonneg _) (markMean_nonneg H 0 n)

def signs {rowTag : ℕ} [σ₀ : Signal rowTag] : Word := signalAt

/-- The paired vector has uniformly bounded norm even for a very
small reciprocal mass of the old band. -/
lemma signs_energy {rowTag : ℕ} [σ₀ : Signal rowTag] (hX : 0 < X) (hH : (primes H).Nonempty) :
    ∑ n ∈ window X, weightedMeasure H n * ‖signs n‖^2 ≤ 100 := by
  apply le_trans _ (le_trans (old_harmonic (window_bound hX) hH) (by norm_num))
  refine sum_le_sum fun n _ => ?_
  have hu : ‖signs n‖ ≤ 1 := by
    exact signalAt_bound n
  apply (mul_le_of_le_one_right (weighted_nonneg H n)
    (pow_le_one₀ (norm_nonneg _) hu)).trans
  rw [weightedMeasure,harmonicWeight,← div_eq_inv_mul]

lemma weighted_pair {rowTag : ℕ} [σ₀ : Signal rowTag] (H : ℕ) (X : ℝ) (a : Word) :
    pair (window X) (weightedMeasure H) signs a =
      pair (window X) harmonicWeight (Wave.weighted H) a := by
  refine sum_congr rfl fun n _ => ?_
  simp only [signs, Wave.weighted, weightedMeasure,Complex.ofReal_mul]
  ring

lemma weighted_pair_two (H : ℕ) (P Q : Finset ℕ) (ha : InWindow X 4 a) :
    pair (window X) (weightedMeasure H) (timesGap P a) (timesGap Q b) =
      ip (fun n => ((gap P n * oldGap H Q n : ℝ):ℂ)) (product a b) := by
  rw [ip, tsum_eq_sum (s := window X) (fun n hn => by simp [product,on_window ha n hn])]
  refine sum_congr rfl fun n _ => ?_
  simp only [timesGap,weightedMeasure,harmonicWeight,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_mul,map_mul,Complex.conj_ofReal,starRingEnd_self_apply,product,oldGap]
  ring

lemma weighted_diagonal {w : ℝ} (hh : 0 < h) (hH : (primes H).Nonempty)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty) (hd : Disjoint P (primes H))
    (hl : ((modulus P * oldPeriod H:ℕ):ℝ) ≤ X) (hw : w ≤ mass P)
    (ha : W.Aligned h 1 a) :
    w * ‖pair (window X) (weightedMeasure H) (timesGap P a) (timesGap P a)‖ ≤ 768 := by
  have hm := mass_pos hp hs
  let g (z : ℕ) := gap P z ^ 2 * markMean H 0 z
  have hper : Periodic g (modulus P * oldPeriod H) := by
    have h₁ : Periodic (gap P) (modulus P * oldPeriod H) := by
      simpa only [nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] using (gap_periodic P).nsmul (oldPeriod H)
    have h₂ : Periodic (markMean H 0) (modulus P * oldPeriod H) := by
      simpa only [nsmul_eq_mul,Nat.cast_id] using (old_periodic H).nsmul (modulus P)
    intro z
    simp only [g,h₁ z,h₂ z]
  have hsum := periodic_harmonic (Nat.mul_pos (modulus_pos hp) (old_pos H)) hl hper
    (fun z => mul_nonneg (sq_nonneg _) (markMean_nonneg H 0 z))
  apply le_trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  rw [norm_pair_self (fun n _ => weighted_nonneg H n)]
  have hh' (n : ℕ) : weightedMeasure H n * ‖timesGap P a n‖^2 ≤ harmonicWeight n * g n := by
    rw [timesGap,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (ha.bound hh n)))
      (weighted_nonneg H n)).trans
    unfold weightedMeasure g
    exact le_of_eq (by ring)
  calc
    _ ≤ mass P * (512 * periodMean (modulus P * oldPeriod H) g) :=
      mul_le_mul_of_nonneg_left ((sum_le_sum (fun n _ => hh' n)).trans hsum) hm.le
    _ ≤ mass P * (512 * (1 / mass P)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (oldGap_diagonal hp hs hH hd) (by norm_num)) hm.le
    _ = 512 := by field_simp
    _ ≤ 768 := by norm_num

/-- Off-diagonal cost with a free approximation mesh. -/
def weightedPrice (R ρ : ℝ) : ℝ := 3072 * (8/R + 8*ρ)

lemma weighted_off (hn : LooseNet W (3*h) R ρ) (hh : 0 < h) (hr : 1 ≤ R)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hm : oldBound H / mass P ≤ R) (hl : ∀ p ∈ P, 2/(p:ℝ)+1/((3*h:ℕ):ℝ) ≤ 1/R^9)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs' : Q.Nonempty)
    (hm' : oldBound H / mass Q ≤ R) (hd : Disjoint P Q)
    (hH : (primes H).Nonempty) (hd₁ : Disjoint P (primes H)) (hd₂ : Disjoint Q (primes H))
    (hqX : ((modulus P * (modulus Q * oldPeriod H):ℕ):ℝ) ≤ X/32) (hX : 64*(h:ℝ) ≤ X)
    (h₁ : InWindow X 4 a) (ha : W.Aligned h 1 a) (hb : W.Aligned h 1 b) :
    ‖pair (window X) (weightedMeasure H) (timesGap P a) (timesGap Q b)‖ ≤
      weightedPrice R ρ := by
  rw [weighted_pair_two _ _ _ h₁]
  exact (weighted_envelope hn (by positivity) hr hp hs hm hl hq hs' hm' hd hH hd₁ hd₂).aligned
    hh (Nat.mul_pos (modulus_pos hp) (Nat.mul_pos (modulus_pos hq) (old_pos H))) hqX hX
    (product_window h₁ b) (product_aligned ha hb)

end ArrayChowla.Gram
end
end

-- Chowla.Gram.Weighted
/-! # Simultaneous removal with the old prime weight in place

The reciprocal-mass condition includes the second moment of the old
mark. All periods are held fixed before passing to large centers.
-/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Finset Function Filter

namespace ArrayChowla.Gram
open Erase (modulus)
open Levels Levels.Band Levels.Harmonic
open Law (primes mem_primes)

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {P Q : ι → Finset ℕ}
  {W : Waves} {X Y R ρ ε : ℝ} {h k H : ℕ}

/-- Size hypotheses in the short-prime regime. -/
structure Auxiliary (s : Finset ι) (P : ι → Finset ℕ) (H : ℕ) (R : ℝ) : Prop where
  reciprocal : ∀ i ∈ s, oldBound H / mass (P i) ≤ R
  lower : ∀ i ∈ s, ∀ p ∈ P i, 3*R^9 ≤ (p:ℝ)
  upper : ∀ i ∈ s, ∀ p ∈ P i, p < H

/-- Covering hypotheses at the two lengths. -/
structure WeightedWindows (W : Waves) (H h k : ℕ) (R ρ : ℝ) : Prop where
  scale : 1 ≤ R
  length : 3*R^9 ≤ H
  first : H ≤ h
  second : H ≤ k
  net : LooseNet W (3*h) R ρ
  net' : LooseNet W (3*k) R ρ

lemma Auxiliary.separate (hp : Auxiliary s P H R) (i : ι) (hi : i ∈ s) :
    Disjoint (P i) (primes H) :=
  disjoint_left.mpr fun p h h' => (hp.upper i hi p h).not_ge (mem_primes.mp h').1.1

lemma Auxiliary.rows (hp : Auxiliary s P H R) (hr : 1 ≤ R)
    (hl : 3*R^9 ≤ H) (hh : H ≤ h) (i : ι) (hi : i ∈ s) :
    ∀ p ∈ P i, 2/(p:ℝ)+1/((3*h:ℕ):ℝ) ≤ 1/R^9 := by
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hpos : 0 < 3*R^9 := by positivity
  have hu : 3*R^9 ≤ ((3*h:ℕ):ℝ) := hl.trans (by exact_mod_cast (show H ≤ 3*h by omega))
  intro p hm
  apply (add_le_add (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hpos
    (hp.lower i hi p hm)) (one_div_le_one_div_of_le hpos hu)).trans
  exact le_of_eq (by field_simp; ring)

def Room (s : Finset ι) (P : ι → Finset ℕ) (H : ℕ) (X : ℝ) : Prop :=
  (∀ i ∈ s, ((modulus (P i) * oldPeriod H:ℕ):ℝ) ≤ X) ∧
  ∀ i ∈ s, ∀ j ∈ s,
    ((modulus (P i) * (modulus (P j) * oldPeriod H):ℕ):ℝ) ≤ X/32

lemma Room.mono (ha : Room s P H X) (h : X ≤ Y) : Room s P H Y :=
  ⟨fun i hi => (ha.1 i hi).trans h,
    fun i hi j hj => (ha.2 i hi j hj).trans (div_le_div_of_nonneg_right h (by norm_num))⟩

lemma eventually_room (s : Finset ι) (P : ι → Finset ℕ) (H : ℕ) :
    ∀ᶠ X : ℝ in atTop, Room s P H X := by
  unfold Room
  apply Eventually.and
  · exact (eventually_all_finset s).mpr fun i _ => eventually_ge_atTop _
  · refine (eventually_all_finset s).mpr fun i _ =>
      (eventually_all_finset s).mpr fun j _ => ?_
    filter_upwards [eventually_ge_atTop
      (((modulus (P i) * (modulus (P j) * oldPeriod H):ℕ):ℝ) * 32)] with X h
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<32)).mpr h

lemma weighted_control {rowTag : ℕ} [σ₀ : Signal rowTag] (hw : ∀ i ∈ s, 0 ≤ w i) (hp : Bands s P w)
    (hc : Auxiliary s P H R) (hr : 1 ≤ R) (hl : 3*R^9 ≤ H) (hh : H ≤ h)
    (hn : LooseNet W (3*h) R ρ) (hH : (primes H).Nonempty)
    (hx : 64*(h:ℝ) ≤ X) (hroom : Room s P H X) :
    Control s w ε (100 * (768 + weightedPrice R ρ * ∑ i ∈ s, w i))
      (fun i => Removes W (Wave.weighted H) (P i) X h ε) := by
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hh' : 0 < h := by
    have hH' : 0 < H := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 3*R^9) hl)
    exact hH'.trans_le hh
  have hX : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hρ : 0 ≤ ρ := by obtain ⟨_,hnet,_⟩ := hn; exact hnet.nonneg
  have hδ : 0 ≤ weightedPrice R ρ := by unfold weightedPrice; positivity
  refine control_of_pair (Valid := fun i => Valid W (P i) X h) hw hδ
    (by norm_num) (by norm_num) (fun n _ => weighted_nonneg H n) (signs_energy hX hH) ?_ ?_ ?_
  · rintro i hi _ ⟨a,_,ha,rfl⟩
    exact weighted_diagonal hh' hH (hp.prime i hi) (hp.nonempty i hi) (hc.separate i hi)
      (hroom.1 i hi) (hp.weight i hi) ha
  · rintro i hi j hj hne _ _ ⟨a,wa,ha,rfl⟩ ⟨b,_,hb,rfl⟩
    exact weighted_off hn hh' hr (hp.prime i hi) (hp.nonempty i hi) (hc.reciprocal i hi)
      (hc.rows hr hl hh i hi) (hp.prime j hj) (hp.nonempty j hj) (hc.reciprocal j hj)
      (hp.disjoint hi hj hne) hH (hc.separate i hi) (hc.separate j hj)
      (hroom.2 i hi j hj) hx wa ha hb
  · intro i _
    obtain ⟨a,ha,hb⟩ := witness W (P i) X ε h (Wave.weighted H)
    exact ⟨a,ha,by rw [weighted_pair]; exact hb⟩


/-- Four simultaneous weighted removals for every sufficiently large
first center and all second centers at least as large. -/
theorem weightedFour (hw : ∀ i ∈ s, 0 ≤ w i) (he : 0 ≤ ε)
    (hp : Bands s P w) (hq : Bands s Q w)
    (hc : WeightedWindows W H h k R ρ) (hH : (primes H).Nonempty)
    (hl : Auxiliary s P H R) (hl' : Auxiliary s Q H R)
    (hb : 4 * (100 * (768 + weightedPrice R ρ * ∑ i ∈ s, w i)) < (∑ i ∈ s, w i) * ε^2) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, X ≤ Y → ∀ {rowTag : ℕ} [_σ : Signal rowTag], ∃ i ∈ s,
      Removes W (Wave.weighted H) (P i) X h ε ∧
      Removes W (Wave.weighted H) (Q i) X h ε ∧
      Removes W (Wave.weighted H) (P i) Y k ε ∧
      Removes W (Wave.weighted H) (Q i) Y k ε := by
  filter_upwards [eventually_room s P H, eventually_room s Q H,
    eventually_ge_atTop (64*(h:ℝ)), eventually_ge_atTop (64*(k:ℝ))] with X hpX hqX hh hk
  intro Y hXY rowTag σ₀
  exact select_four hw he
    (weighted_control hw hp hl hc.scale hc.length hc.first hc.net hH hh hpX)
    (weighted_control hw hq hl' hc.scale hc.length hc.first hc.net hH hh hqX)
    (weighted_control hw hp hl hc.scale hc.length hc.second hc.net' hH
      (hk.trans hXY) (hpX.mono hXY))
    (weighted_control hw hq hl' hc.scale hc.length hc.second hc.net' hH
      (hk.trans hXY) (hqX.mono hXY)) hb

/-- A convenient sufficient condition on the total available mass and
the two tunable error parameters. -/
lemma weighted_budget {S : ℝ} (hS : 0 < S) (h₁ : 10^6 < S*ε^2)
    (h₂ : 10^8/R ≤ ε^2) (h₃ : 10^8*ρ ≤ ε^2) :
    4 * (100 * (768 + weightedPrice R ρ * S)) < S * ε^2 := by
  unfold weightedPrice
  have ha := mul_le_mul_of_nonneg_left h₂ hS.le
  have hb := mul_le_mul_of_nonneg_left h₃ hS.le
  simp only [div_eq_mul_inv] at ha ⊢
  linarith only [ha,hb,h₁]

end ArrayChowla.Gram
end
end

-- Chowla.Gram.Choice
/-! # The selected prime bands for the weighted change of length -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Filter Finset

namespace ArrayChowla.Gram
open Levels Levels.Band Levels.Harmonic Ladder
open Law (primes)
open Raise (Relative AtomNet)

/-- At each fixed mesh the logarithmic covering number grows at most
like some power of the logarithm of the block length. -/
structure PolyNet (W : Waves) : Prop where
  relative : Relative W
  cover : ∀ η : ℝ, 0 < η → ∃ A : ℕ,
    ∀ᶠ h : ℕ in atTop, AtomNet W h η (Real.log h ^ A)

/-- Selected bands for changing lengths from H to B*H through a
common upper length (C*B)*H. -/
structure Choice {rowTag : ℕ} [σ₀ : Signal rowTag] (W : Waves) (B H : ℕ) (X δ : ℝ) (L : ℕ) (κ : ℝ)
    (C : ℕ) (P Q : Finset ℕ) : Prop where
  base : 2 ≤ C
  large : Real.log H ^ L ≤ (C:ℝ)
  small : (↑(2*(C*B)):ℝ) ≤ (H:ℝ)^(1/100:ℝ)
  prime : ∀ p ∈ P, Nat.Prime p
  prime' : ∀ q ∈ Q, Nat.Prime q
  nonempty : P.Nonempty
  nonempty' : Q.Nonempty
  separate : Disjoint P Q
  range : ∀ p ∈ P, C*B < p ∧ (p:ℝ) < (↑(C*B):ℝ) * (2:ℝ)^(width δ)
  range' : ∀ q ∈ Q, C < q ∧ (q:ℝ) < (C:ℝ) * (2:ℝ)^(width δ)
  coprime : ∀ p ∈ P, p.Coprime ((C*B)*H)
  coprime' : ∀ q ∈ Q, q.Coprime ((C*B)*H)
  dense : ((primes (C*B)).card:ℝ) ≤ κ * P.card
  cap : ∀ p ∈ P, weight P p * (primes (C*B)).card ≤ κ
  count : (↑(C*B):ℝ) ≤ 8 * Real.log (↑(C*B):ℝ) * (primes (C*B)).card
  remove : Removes W (Wave.weighted H) P X H (goal δ)
  cross₁ : Removes W (Wave.weighted H) Q X H (goal δ)
  cross₂ : Removes W (Wave.weighted H) P ((B:ℝ)*X) (B*H) (goal δ)
  remove' : Removes W (Wave.weighted H) Q ((B:ℝ)*X) (B*H) (goal δ)

variable {W : Waves} {h : ℕ} {η R A : ℝ}

/-- The relative atom dictionary supplies the moving product dictionary. -/
lemma loose_of_atom (hw : Relative W) (hn : AtomNet W h η A) (hη : 0 ≤ η)
    (hR : Real.log 4 + 2*A ≤ R) : LooseNet W h R η := by
  obtain ⟨D,hd,hcard,hm,hclose⟩ := hn
  have hD : 0 < D.card := card_pos.mpr hd
  refine ⟨D, ⟨hd,hη,fun d hd v _ => W.bound (hm d hd) v,?_⟩,?_⟩
  · intro z a ha
    obtain ⟨d,hd,hc⟩ := hclose _ (hw.read_mem z ha)
    refine ⟨d,hd,fun v hv => ?_⟩
    rw [norm_sub_rev]
    exact hc v (mem_range.mp hv)
  · rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,Nat.cast_ofNat]
    linarith

lemma small_of_atom (hw : Relative W) (hn : AtomNet W h η A) (hη : 0 ≤ η)
    (hR : Real.log 4 + 2*A ≤ R) (he : η ≤ 1/R) : SmallNet W h R := by
  obtain ⟨D,hd,hc⟩ := loose_of_atom hw hn hη hR
  exact ⟨D,η,hd,he,hc⟩

end ArrayChowla.Gram
end
end

-- Chowla.Gram.PrimeSupply
/-! # Counts for the auxiliary prime bands

Omit primes dividing the actual upper block length. Their total log
mass costs at most the logarithm of that length.
-/

noncomputable section
noncomputable section
open Filter Finset
open Real (log)

namespace ArrayChowla.Gram
open Ladder Levels Levels.Band
open Law (primes mem_primes)

variable {x M : ℕ} {ξ : ℝ}

/-- The upper count suffices without a narrow-interval error term. -/
lemma dyadic_upper (hx : 0 < x) : ((primes x).card:ℝ) * log x ≤ 4*x := by
  let S := Nat.primesLE (2*x)
  have hsub : primes x ⊆ S := by
    intro p h
    exact Nat.mem_primesLE.mpr ⟨(mem_primes.mp h).1.2.le, (mem_primes.mp h).2⟩
  have ht : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ = ∑ _p ∈ primes x, log x := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ p ∈ primes x, log p := sum_le_sum fun p h =>
      Real.log_le_log (by positivity) (Nat.cast_le.mpr (mem_primes.mp h).1.1)
    _ ≤ ∑ p ∈ S, log p := sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
    _ = Chebyshev.theta (↑(2*x):ℝ) := (Chebyshev.theta_eq_sum_primesLE_log _).symm
    _ ≤ log 4 * (↑(2*x):ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ ≤ 4*x := by
      push_cast
      linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) x)]

/-- A dyadic lower bound from the same theta input as the narrow count. -/
lemma dyadic_lower (hθ : Theta) :
    ∀ᶠ x : ℕ in atTop, (x:ℝ) ≤ 8*log x*(primes x).card := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hθ
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hn.eventually_ge_atTop N, hn.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 4] with x hN' hx hl
  change 4 ≤ log (x:ℝ) at hl
  have hpos : 0 < (x:ℝ) := by linarith
  let y := 3*(x:ℝ)/2
  have hxy : (x:ℝ) ≤ y := by unfold y; linarith
  have hy : y < 2*x := by unfold y; linarith
  have hclose {z : ℝ} (hz : (x:ℝ) ≤ z) : |Chebyshev.theta z - z| ≤ z/16 := by
    have hh := hl.trans (Real.log_le_log hpos hz)
    exact (hN z (hN'.trans hz)).trans (div_le_div_of_nonneg_left
      (hpos.le.trans hz) (by norm_num) (by nlinarith))
  have hmass : (x:ℝ)/4 ≤ Chebyshev.theta y - Chebyshev.theta x := by
    have h₁ := (abs_le.mp (hclose le_rfl)).2
    have h₂ := (abs_le.mp (hclose hxy)).1
    unfold y at *
    linarith
  let S := Nat.primesLE x
  let T := Nat.primesLE ⌊y⌋₊
  have hsub : S ⊆ T := by
    intro p hp
    obtain ⟨h,hp⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨h.trans (Nat.le_floor hxy),hp⟩
  have hd : T \ S ⊆ primes x := by
    intro p h
    obtain ⟨ht,hs⟩ := mem_sdiff.mp h
    obtain ⟨hpy,hp⟩ := Nat.mem_primesLE.mp ht
    have hlt : x < p := lt_of_not_ge (fun hh => hs (Nat.mem_primesLE.mpr ⟨hh,hp⟩))
    have hu : (p:ℝ) < 2*x := ((Nat.le_floor_iff (hpos.le.trans hxy)).mp hpy).trans_lt hy
    exact mem_primes.mpr ⟨⟨hlt.le,by exact_mod_cast hu⟩,hp⟩
  have hu : Chebyshev.theta y - Chebyshev.theta x ≤
      (primes x).card * (2 * log x) := by
    rw [Chebyshev.theta_eq_sum_primesLE y,Chebyshev.theta_eq_sum_primesLE_log x,
      ← sum_sdiff_eq_sub hsub]
    refine (sum_le_sum_of_subset_of_nonneg hd (fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (old_prime x p hp).one_le))).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    have h₁ := (old_prime x p hp).pos
    have h₂ : (p:ℝ) < 2*x := by exact_mod_cast (mem_primes.mp hp).1.2
    have h₃ := Real.log_le_log (by positivity : 0 < (p:ℝ))
      (show (p:ℝ) ≤ (x:ℝ)^2 by nlinarith)
    simpa using h₃
  linarith only [hu,hmass]

/-- Open narrow interval, before excluding prime divisors of M. -/
def strip (x : ℕ) (ξ : ℝ) : Finset ℕ :=
  (primes x).filter (fun p => x < p ∧ (p:ℝ) < x*(2:ℝ)^ξ)

/-- The selected band omits all divisors of the upper block length. -/
def band (x M : ℕ) (ξ : ℝ) : Finset ℕ := strip x ξ \ M.primeFactors

lemma strip_subset (x : ℕ) (ξ : ℝ) : strip x ξ ⊆ primes x :=
  filter_subset _ _

lemma band_subset (x M : ℕ) (ξ : ℝ) : band x M ξ ⊆ primes x :=
  sdiff_subset.trans (strip_subset x ξ)

lemma band_range (x M : ℕ) (ξ : ℝ) (p : ℕ) (hp : p ∈ band x M ξ) :
    x < p ∧ (p:ℝ) < x*(2:ℝ)^ξ :=
  by
    have h := (mem_sdiff.mp hp).1
    rw [strip, mem_filter] at h
    exact h.2

lemma band_prime (x M : ℕ) (ξ : ℝ) (p : ℕ) (hp : p ∈ band x M ξ) : p.Prime :=
  old_prime x p (band_subset x M ξ hp)

lemma band_coprime (hM : 0 < M) (x : ℕ) (ξ : ℝ) (p : ℕ) (hp : p ∈ band x M ξ) :
    p.Coprime M := by
  have hh := band_prime x M ξ p hp
  exact hh.coprime_iff_not_dvd.mpr (fun hd => (mem_sdiff.mp hp).2
    (Nat.mem_primeFactors.mpr ⟨hh,hd,hM.ne'⟩))

lemma eventually_strip (hθ : Theta) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∀ᶠ x : ℕ in atTop, (x:ℝ)*ξ ≤ 32 * (strip x ξ).card * log x := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hh := (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop (100/ξ)
  filter_upwards [hn.eventually hθ.count,hh] with x hc hlog
  change 100/ξ ≤ log (x:ℝ) at hlog
  have hl : 1 ≤ log (x:ℝ) := le_trans ((le_div_iff₀ hξ).mpr (by linarith)) hlog
  apply hc ξ _ ((div_le_iff₀ (by positivity : 0 < log (x:ℝ)^2)).mpr ?_) hξ'
  · intro p hp h₁ h₂
    have hu : (p:ℝ) < 2*x := h₂.trans_le (by
      rw [mul_comm (2:ℝ) (x:ℝ)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hξ')
    have hlt : x < p := by exact_mod_cast h₁
    exact mem_filter.mpr ⟨mem_primes.mpr ⟨⟨hlt.le,by exact_mod_cast hu⟩,hp⟩,hlt,h₂⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hξ).mp (hlog.trans (le_self_pow₀ hl (by decide)))

lemma removed_log (hx : 0 < x) (hM : 0 < M) (ξ : ℝ) :
    ((strip x ξ ∩ M.primeFactors).card:ℝ) * log x ≤ log M := by
  let S := strip x ξ ∩ M.primeFactors
  have hsub : S ⊆ M.primeFactors := inter_subset_right
  have prodpos : 0 < ∏ p ∈ M.primeFactors, (p:ℝ) :=
    prod_pos fun p hp => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  calc
    _ = ∑ _p ∈ S, log x := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ p ∈ S, log p := sum_le_sum fun p hp =>
      Real.log_le_log (by positivity) (Nat.cast_le.mpr
        (mem_primes.mp (strip_subset x ξ (mem_inter.mp hp).1)).1.1)
    _ ≤ ∑ p ∈ M.primeFactors, log p :=
      sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    _ = log (∏ p ∈ M.primeFactors, (p:ℝ)) := by
      rw [Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    _ ≤ log M := Real.log_le_log prodpos (by
      rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr (Nat.le_of_dvd hM (Nat.prod_primeFactors_dvd M)))

lemma band_count (hx : 0 < x) (hM : 0 < M)
    (hc : (x:ℝ)*ξ ≤ 32*(strip x ξ).card*log x) (hcost : 64*log M ≤ x*ξ) :
    (x:ℝ)*ξ ≤ 64 * (band x M ξ).card * log x := by
  have hcard : ((band x M ξ).card:ℝ) + (strip x ξ ∩ M.primeFactors).card =
      (strip x ξ).card := by exact_mod_cast card_sdiff_add_card_inter (strip x ξ) M.primeFactors
  linarith only [congrArg (fun t => t*log x) hcard, hc, hcost, removed_log hx hM ξ]

end ArrayChowla.Gram
end
end

-- Chowla.Gram.Density
/-! # From a short-interval prime count to densities and reciprocal masses -/

noncomputable section
noncomputable section
open Finset
open Real (log)

namespace ArrayChowla.Gram
open Levels Levels.Band
open Law (primes mem_primes)

structure Dense (P : Finset ℕ) (x : ℕ) (ξ : ℝ) : Prop where
  base : 2 ≤ x
  pos : 0 < ξ
  subset : P ⊆ primes x
  count : (x:ℝ)*ξ ≤ 64*(P.card:ℝ)*log x

namespace Dense

variable {P : Finset ℕ} {x k H : ℕ} {ξ R : ℝ} (hp : Dense P x ξ)
include hp

lemma x_pos : 0 < x := lt_of_lt_of_le (by decide) hp.base

lemma log_pos : 0 < log (x:ℝ) :=
  Real.log_pos (by exact_mod_cast hp.base)

lemma prime (p : ℕ) (h : p ∈ P) : p.Prime := old_prime x p (hp.subset h)

lemma nonempty : P.Nonempty := by
  have hx := hp.x_pos
  have he := hp.pos
  have hc := hp.count
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero,zero_mul] at hc
  exact (not_lt_of_ge hc) (by positivity)

lemma positive : 0 < mass P := mass_pos hp.prime hp.nonempty

lemma small : mass P ≤ 1 := by
  have hx := hp.x_pos
  have hc : P.card ≤ x := by
    apply le_trans (card_le_card (hp.subset.trans (filter_subset _ _)))
    rw [Nat.card_Ico]
    omega
  calc
    _ ≤ ∑ _p ∈ P, 1/(x:ℝ) := sum_le_sum fun p h =>
      one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (mem_primes.mp (hp.subset h)).1.1)
    _ = (P.card:ℝ) / x := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ 1 := (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hc)

lemma count_le_mass : (P.card:ℝ) ≤ 2*x*mass P := by
  rw [mass,mul_sum]
  calc
    _ = ∑ _p ∈ P, (1:ℝ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun p h => ?_
      have hh := (hp.prime p h).pos
      rw [mul_one_div,le_div_iff₀ (by positivity),one_mul]
      exact_mod_cast (mem_primes.mp (hp.subset h)).1.2.le

lemma mass_lower : ξ ≤ 128*mass P*log x := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp.x_pos : 0 < (x:ℝ))
  linarith only [hp.count,mul_le_mul_of_nonneg_right hp.count_le_mass hp.log_pos.le]

lemma reciprocal (hx : x ≤ H) (hR : 128 * oldBound H * log H ≤ R * ξ) :
    oldBound H / mass P ≤ R := by
  have hu : ξ ≤ 128*mass P*log H := hp.mass_lower.trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hp.x_pos)
      (Nat.cast_le.mpr hx)) (by have := hp.positive; positivity))
  have h : 0 ≤ oldBound H := by unfold oldBound; positivity
  rw [div_le_iff₀ hp.positive]
  apply le_of_mul_le_mul_right _ hp.pos
  linarith only [mul_le_mul_of_nonneg_left hu h,
    mul_le_mul_of_nonneg_left hR hp.positive.le]

lemma lower_weight (hk : 0 < k) (hl : log x ≤ 2*(k:ℝ)) :
    ξ / (256*k) ≤ mass P := by
  rw [div_le_iff₀ (by positivity)]
  linarith only [hp.mass_lower,mul_le_mul_of_nonneg_left hl hp.positive.le]

lemma density : ((primes x).card:ℝ) ≤ (256/ξ)*P.card := by
  have h := hp.pos
  rw [div_mul_eq_mul_div,le_div_iff₀ h]
  apply le_of_mul_le_mul_right _ hp.log_pos
  linarith only [hp.count,mul_le_mul_of_nonneg_right (dyadic_upper hp.x_pos) h.le]

lemma density' : ((primes x).card:ℝ) ≤ (512/ξ)*P.card := by
  have h := hp.pos
  exact hp.density.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by norm_num) h.le) (Nat.cast_nonneg _))

lemma cap (p : ℕ) (h : p ∈ P) : weight P p * (primes x).card ≤ 512/ξ := by
  have hh := (hp.prime p h).pos
  have hd := hp.positive
  have hv : (x:ℝ) ≤ p := Nat.cast_le.mpr (mem_primes.mp (hp.subset h)).1.1
  have hc : (P.card:ℝ) ≤ 2*((p:ℝ)*mass P) := by
    linarith only [hp.count_le_mass,mul_le_mul_of_nonneg_right hv hd.le]
  have he := hp.pos
  rw [weight, one_div, inv_mul_le_iff₀ (by positivity)]
  linarith only [hp.density,mul_le_mul_of_nonneg_left hc
    (show 0 ≤ 256/ξ by positivity),show 512/ξ = 2*(256/ξ) by ring,
    show ((p:ℝ)*mass P)*(512/ξ) = (256/ξ)*(2*((p:ℝ)*mass P)) by ring]

end Dense
end ArrayChowla.Gram
end
end

-- Chowla.Gram.Grid
/-! # A finite logarithmic supply of disjoint dyadic slots

Begin at an exponent close to (log log H)². For any fixed number of
doublings the last slot remains below H to any fixed positive power.
The first slot exceeds every fixed power of log H.
-/

noncomputable section
noncomputable section
open Filter Finset
open Real (log)

namespace ArrayChowla.Gram

/-- Lower weight common to the two matched families. -/
def slotWeight (ξ : ℝ) (k : ℕ) : ℝ := ξ / (256*k)

lemma slot_block {m : ℕ} (hm : 0 < m) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ξ/512 ≤ ∑ k ∈ Ico m (2*m), slotWeight ξ k := by
  calc
    _ = ∑ _k ∈ Ico m (2*m), ξ / (256*(↑(2*m):ℝ)) := by
      rw [sum_const, Nat.card_Ico,show 2*m-m = m by omega,nsmul_eq_mul]
      push_cast
      field_simp; ring
    _ ≤ _ := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
      have hh := hm.trans_le h₁
      exact div_le_div_of_nonneg_left hξ (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₂.le) (by norm_num))

lemma slot_sum {m : ℕ} (hm : 0 < m) {ξ : ℝ} (hξ : 0 ≤ ξ) (J : ℕ) :
    (J:ℝ)*(ξ/512) ≤ ∑ k ∈ Ico m (2^J*m), slotWeight ξ k := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hh : 0 < 2^J*m := by positivity
    have hlo : m ≤ 2^J*m := Nat.le_mul_of_pos_left _ (by positivity)
    rw [pow_succ',mul_assoc,← sum_Ico_consecutive _ hlo (by omega : 2^J*m ≤ 2*(2^J*m)),
      Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih (slot_block hh hξ)

def firstSlot (H : ℕ) : ℕ := ⌈log (log H)^2⌉₊

def slots (H J : ℕ) := Ico (firstSlot H) (2^J * firstSlot H)

lemma log_atTop : Tendsto (fun H : ℕ => log H) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma loglog_atTop : Tendsto (fun H : ℕ => log (log H)) atTop atTop :=
  Real.tendsto_log_atTop.comp log_atTop

lemma firstSlot_atTop : Tendsto firstSlot atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [loglog_atTop.eventually_ge_atTop m, loglog_atTop.eventually_ge_atTop 1]
    with H h h'
  exact_mod_cast h.trans ((le_self_pow₀ h' (by decide : 2 ≠ 0)).trans
    (Nat.le_ceil (log (log (H:ℝ))^2)))

lemma eventually_slot_sum {ξ ε : ℝ} (hξ : 0 < ξ) (he : 0 < ε) :
    ∃ J : ℕ, ∀ᶠ H : ℕ in atTop, 10^6 < (∑ k ∈ slots H J, slotWeight ξ k)*ε^2 := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (10^6 / (ξ/512 * ε^2))
  have h := (div_lt_iff₀ (by positivity : 0 < ξ/512*ε^2)).mp hJ
  rw [← mul_assoc] at h
  refine ⟨J,?_⟩
  filter_upwards [firstSlot_atTop.eventually_gt_atTop 0] with H hH
  exact h.trans_le (mul_le_mul_of_nonneg_right (slot_sum hH hξ.le J) (sq_nonneg _))

lemma slot_power_lower (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ k : ℕ, firstSlot H ≤ k → log H ^ A ≤ (↑(2^k:ℕ):ℝ) := by
  filter_upwards [log_atTop.eventually_gt_atTop 0,
    loglog_atTop.eventually_ge_atTop (2*A)] with H hH hl
  intro k hk
  have h : log (log (H:ℝ))^2 ≤ k :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
  have hl' : 0 ≤ log (log (H:ℝ)) := le_trans (by positivity) hl
  have hlog : 1/2 ≤ log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  rw [← Real.log_le_log_iff (pow_pos hH A) (by positivity), Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow,Real.log_pow]
  linarith only [h,mul_le_mul_of_nonneg_right hl hl',
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)]

lemma slot_power_upper {B : ℕ} (hb : 0 < B) (J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ k ∈ slots H J, (↑(2*(2^k*B)):ℝ) ≤ (H:ℝ)^(1/100:ℝ) := by
  let K : ℝ := 2^J
  have hK : 0 < K := by unfold K; positivity
  have hh := (Real.isLittleO_pow_log_id_atTop (n := 2)).def (show 0 < 1/(200*K) by positivity)
  filter_upwards [eventually_gt_atTop 0, log_atTop.eventually hh,
    log_atTop.eventually_ge_atTop (200 * (log 2 + log B + K)),
    log_atTop.eventually_ge_atTop 0] with H hH hlog hlarge hpos
  intro k hmem
  change ‖log (log (H:ℝ))^2‖ ≤ 1/(200*K)*‖log (H:ℝ)‖ at hlog
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg hpos] at hlog
  have hk : (k:ℝ) ≤ K * (firstSlot H:ℝ) := by
    unfold K
    exact_mod_cast (mem_Ico.mp hmem).2.le
  have he : (firstSlot H:ℝ) ≤ log (log H)^2 + 1 :=
    (Nat.ceil_lt_add_one (sq_nonneg _)).le
  have h₁ := hk.trans (mul_le_mul_of_nonneg_left he hK.le)
  have h₂ : K * log (log H)^2 ≤ log H / 200 := by
    apply (mul_le_mul_of_nonneg_left hlog hK.le).trans
    exact le_of_eq (by field_simp)
  have h₃ : (k:ℝ) * log 2 ≤ k :=
    mul_le_of_le_one_right (by positivity)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  rw [← Real.log_le_log_iff (by positivity) (by positivity)]
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_rpow (by positivity)]
  linarith only [h₁,h₂,h₃,hlarge]

end ArrayChowla.Gram
end
end

-- Chowla.Gram.Growth
/-! # The common entropy and moment scale at two fixed-ratio lengths -/

noncomputable section
noncomputable section
open Filter Finset
open Real (log)

namespace ArrayChowla.Gram
open Ladder Levels
open Law (primes)

variable {W : Waves} {B H h A : ℕ} {ξ ε ρ : ℝ}

lemma old_supply (hθ : Theta) :
    ∀ᶠ H : ℕ in atTop, (primes H).Nonempty ∧ oldBound H ≤ 17*log H := by
  filter_upwards [dyadic_lower hθ, eventually_gt_atTop 0, log_atTop.eventually_ge_atTop 1]
    with H hc hh hl
  have hs : (primes H).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, card_empty,Nat.cast_zero,mul_zero] at hc
    exact (not_lt_of_ge hc) (by positivity)
  have hpos : 0 < (primes H).card := card_pos.mpr hs
  refine ⟨hs, ?_⟩
  have he : 2*(H:ℝ)/(primes H).card ≤ 16*log H := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  unfold oldBound
  linarith

lemma eventually_log_power (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, 3 * (log H ^ A)^9 ≤ H := by
  have hs := (Real.isLittleO_pow_log_id_atTop (n := A*9)).def
    (show (0:ℝ) < 1/3 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hs,log_atTop.eventually_ge_atTop 0]
    with H ht hl
  change ‖log (H:ℝ)^(A*9)‖ ≤ 1/3 * ‖(H:ℝ)‖ at ht
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),pow_mul] at ht
  linarith only [ht]

private lemma compare_mesh (hH : 1 ≤ log (H:ℝ)) (h₂ : 0 < h)
    (hu : h ≤ H^2) (hl : log 4 + 2*(2:ℝ)^A ≤ log H) :
    log 4 + 2*log h ^ A ≤ log H ^ (A+3) := by
  have hb : log (h:ℝ) ≤ 2*log H := by
    have ht := Real.log_le_log (by positivity : 0 < (h:ℝ))
      (by exact_mod_cast hu : (h:ℝ) ≤ (H:ℝ)^2)
    simpa using ht
  have hn : 0 ≤ log (h:ℝ) := Real.log_nonneg (by exact_mod_cast h₂)
  have he := pow_le_pow_left₀ hn hb A
  rw [mul_pow] at he
  have hlog : 0 ≤ log 4 := Real.log_nonneg (by norm_num)
  calc
    _ ≤ (log 4 + 2*(2:ℝ)^A) * log H ^ A := by
      linarith only [he,le_mul_of_one_le_right hlog (one_le_pow₀ hH (n := A))]
    _ ≤ log H * log H ^ A := mul_le_mul_of_nonneg_right hl (by positivity)
    _ ≤ _ := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hH (by omega)

lemma eventually_loose (hnet : PolyNet W) (hρ : 0 < ρ) (hB : 0 < B) :
    ∃ A : ℕ, 3 ≤ A ∧ ∀ᶠ H : ℕ in atTop,
      LooseNet W (3*H) (log H ^ A) ρ ∧ LooseNet W (3*(B*H)) (log H ^ A) ρ := by
  obtain ⟨M,hM⟩ := hnet.cover ρ hρ
  obtain ⟨N,hN⟩ := eventually_atTop.mp hM
  refine ⟨M+3,by omega,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0,eventually_ge_atTop (3*B),
    log_atTop.eventually_ge_atTop 1,log_atTop.eventually_ge_atTop (log 4+2*(2:ℝ)^M)]
    with H hn hh hb hl hd
  have h (k : ℕ) (hk : H ≤ k) (hk' : k ≤ H^2) :
      LooseNet W k (log H^(M+3)) ρ :=
    loose_of_atom hnet.relative (hN _ (hn.trans hk)) hρ.le
      (compare_mesh hl (hh.trans_le hk) hk' hd)
  have h₁ : 3*H ≤ 3*(B*H) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hB)
  have h₂ : 3*(B*H) ≤ H^2 := by rw [← mul_assoc,sq]; exact Nat.mul_le_mul_right H hb
  exact ⟨h _ (by omega) (h₁.trans h₂), h _ (by omega) h₂⟩

/-- A single exponent A suffices for both nets and the moment allowance.
The mesh is fixed at a value dictated by the requested removal error. -/
theorem eventually_parameters (hθ : Theta) (hnet : PolyNet W) (hB : 0 < B)
    (hξ : 0 < ξ) (he : 0 < ε) :
    ∃ (A : ℕ) (ρ : ℝ), 10^8*ρ ≤ ε^2 ∧
      ∀ᶠ H : ℕ in atTop, WeightedWindows W H H (B*H) (log H ^ A) ρ ∧
        (primes H).Nonempty ∧ 128 * oldBound H * log H ≤ log H ^ A * ξ ∧
        10^8/(log H ^ A) ≤ ε^2 := by
  let ρ := ε^2 / 10^8
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨A,hA,hmesh⟩ := eventually_loose hnet hρ hB
  refine ⟨A,ρ,by unfold ρ; linarith,?_⟩
  filter_upwards [hmesh, eventually_log_power A, old_supply hθ,
    log_atTop.eventually_ge_atTop 1,log_atTop.eventually_ge_atTop (2176/ξ),
    log_atTop.eventually_ge_atTop (10^8/ε^2)] with H hn hh ho hl hlarge he'
  have hpos : 0 < log (H:ℝ) := zero_lt_one.trans_le hl
  have hR : 1 ≤ log (H:ℝ)^A := one_le_pow₀ hl
  refine ⟨⟨hR,hh,le_rfl,Nat.le_mul_of_pos_left H hB,hn.1,hn.2⟩,ho.1,?_,?_⟩
  · have h₁ : (2176:ℝ) ≤ log H * ξ := (div_le_iff₀ hξ).mp hlarge
    have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (log H))
    have h₃ := mul_le_mul_of_nonneg_right ho.2 hpos.le
    have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl hA) hξ.le
    linarith only [h₂,h₃,h₄]
  · have h₁ := he'.trans (le_self_pow₀ hl (show A ≠ 0 by omega))
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < ε^2)).mp h₁

end ArrayChowla.Gram
end
end

-- Chowla.Gram.Slot
/-! # Uniformly valid paired bands throughout the finite schedule -/

noncomputable section
noncomputable section
open Filter Finset
open Real (log)

namespace ArrayChowla.Gram
open Ladder Levels Levels.Band
open Law (primes mem_primes)

def first (B H : ℕ) (ξ : ℝ) (k : ℕ) := band (2^k*B) ((2^k*B)*H) ξ

def second (B H : ℕ) (ξ : ℝ) (k : ℕ) := band (2^k) ((2^k*B)*H) ξ

/-- All numerical conditions required of one matched pair. -/
structure Slot (B H : ℕ) (ξ R : ℝ) (L k : ℕ) : Prop where
  kpos : 0 < k
  base : 2 ≤ 2^k
  large : log H ^ L ≤ (↑(2^k:ℕ):ℝ)
  small : (↑(2*(2^k*B)):ℝ) ≤ (H:ℝ)^(1/100:ℝ)
  below : 2*(2^k*B) ≤ H
  above : 3*R^9 ≤ (↑(2^k:ℕ):ℝ)
  slope : log (↑(2^k*B):ℝ) ≤ 2*k
  dense : Dense (first B H ξ k) (2^k*B) ξ
  dense' : Dense (second B H ξ k) (2^k) ξ
  count : (↑(2^k*B):ℝ) ≤ 8 * log (↑(2^k*B):ℝ) * (primes (2^k*B)).card

variable {B H k L J : ℕ} {ξ R : ℝ}

private lemma slot_log (hB : 0 < B) (hk : B ≤ k) :
    log (↑(2^k*B):ℝ) ≤ 2*k := by
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  have ht : log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) k),
    Real.log_le_self (Nat.cast_nonneg (α:=ℝ) B), Nat.cast_le (α:=ℝ) |>.mpr hk]

private lemma slot_cost (hB : 0 < B) (hH : 0 < H) (hu : 2^k*B ≤ H)
    (hξ : 0 < ξ) (hlog : 128/ξ ≤ log H)
    (hl : log H ^ 2 ≤ (↑(2^k:ℕ):ℝ)) :
    64*log (↑((2^k*B)*H):ℝ) ≤ (↑(2^k:ℕ):ℝ)*ξ := by
  have h₁ := Real.log_le_log (by positivity : 0 < (↑(2^k*B):ℝ)) (Nat.cast_le.mpr hu)
  rw [Nat.cast_mul _ H,Real.log_mul (by positivity) (by positivity)]
  have h₂ := (div_le_iff₀ hξ).mp hlog
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Real.log_nonneg (by exact_mod_cast hH : (1:ℝ) ≤ H))
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_right hl hξ.le]

theorem eventually_slots (hθ : Theta) (hB : 0 < B) (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (J L A : ℕ) : ∀ᶠ H : ℕ in atTop, ∀ k ∈ slots H J, Slot B H ξ (log H ^ A) L k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_strip hθ hξ hξ').and (dyadic_lower hθ))
  filter_upwards [firstSlot_atTop.eventually_ge_atTop B,slot_power_lower L,
    slot_power_lower 1,slot_power_lower 2, slot_power_lower (A*9+1), slot_power_upper hB J,
    log_atTop.eventually_ge_atTop 3, log_atTop.eventually_ge_atTop (128/ξ),
    log_atTop.eventually_ge_atTop N,eventually_gt_atTop 0] with
    H hJ hL h₁ h₂ hA hub hlog ht hn hH
  intro k hk
  have he := (mem_Ico.mp hk).1
  have hBk : B ≤ k := hJ.trans he
  have hkp : 0 < k := hB.trans_le hBk
  have hp : 2 ≤ 2^k := le_self_pow₀ (by decide) hkp.ne'
  have hx : N ≤ 2^k := by
    have hh := hn.trans (by simpa only [pow_one] using h₁ k he : log H ≤ (↑(2^k:ℕ):ℝ))
    exact_mod_cast hh
  have hx' : 2^k ≤ 2^k*B := Nat.le_mul_of_pos_right _ hB
  have hu : 2*(2^k*B) ≤ H := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH : (1:ℝ) ≤ H)
      (by norm_num : (1/100:ℝ) ≤ 1)
    rw [Real.rpow_one] at hh
    exact_mod_cast (hub k hk).trans hh
  have hv := slot_cost hB hH (by omega : 2^k*B ≤ H) hξ ht (h₂ k he)
  have hv' := hv.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx') hξ.le)
  obtain ⟨hc,hd⟩ := hN _ (hx.trans hx')
  obtain ⟨hc',_⟩ := hN _ hx
  refine ⟨hkp,hp,hL k he,hub k hk,hu,?_,slot_log hB hBk,
    ⟨hp.trans hx',hξ,band_subset ..,band_count (by positivity) (by positivity) hc hv'⟩,
    ⟨hp,hξ,band_subset ..,band_count (by positivity) (by positivity) hc' hv⟩,hd⟩
  apply le_trans _ (hA k he)
  rw [pow_succ' (log (H:ℝ)) (A*9),pow_mul]
  have hpos : 0 < log (H:ℝ) := by linarith
  exact mul_le_mul_of_nonneg_right hlog (by positivity)

end ArrayChowla.Gram
end
end

-- Chowla.Gram.Families
/-! # Simultaneous admissibility of the two prime families -/

noncomputable section
noncomputable section
open Filter Finset
open Real (log)

namespace ArrayChowla.Gram
open Ladder Levels Levels.Band
open Law (primes mem_primes)

variable {B H k L : ℕ} {ξ R : ℝ} {s : Finset ℕ}

lemma dyadic_disjoint {P Q : Finset ℕ} {x y : ℕ}
    (hp : P ⊆ primes x) (hq : Q ⊆ primes y) (hxy : 2*x ≤ y) : Disjoint P Q :=
  disjoint_left.mpr fun _ h h' =>
    (mem_primes.mp (hp h)).1.2.not_ge (hxy.trans (mem_primes.mp (hq h')).1.1)

lemma Slot.separate (hB : 2 ≤ B) : Disjoint (first B H ξ k) (second B H ξ k) :=
  (dyadic_disjoint (band_subset ..) (band_subset ..)
    (show 2*2^k ≤ 2^k*B by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hB)).symm

lemma family_disjoint (P : ℕ → Finset ℕ) (B : ℕ)
    (hp : ∀ i ∈ s, P i ⊆ primes (2^i*B)) : Set.PairwiseDisjoint (↑s) P := by
  have he (i j : ℕ) (h : i < j) : 2*(2^i*B) ≤ 2^j*B := by
    rw [← Nat.mul_assoc, ← pow_succ']
    exact Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide) h)
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact dyadic_disjoint (hp i hi) (hp j hj) (he i j h)
  · exact (dyadic_disjoint (hp j hj) (hp i hi) (he j i h)).symm

lemma paired_bands (hB : 0 < B) (h : ∀ i ∈ s, Slot B H ξ R L i) :
    Bands s (first B H ξ) (slotWeight ξ) ∧ Bands s (second B H ξ) (slotWeight ξ) := by
  constructor
  · exact ⟨fun i hi => (h i hi).dense.prime, fun i hi => (h i hi).dense.nonempty,
      fun i hi => (h i hi).dense.small,
      family_disjoint _ B (fun i hi => (h i hi).dense.subset),
      fun i hi => (h i hi).dense.lower_weight (h i hi).kpos (h i hi).slope⟩
  · refine ⟨fun i hi => (h i hi).dense'.prime, fun i hi => (h i hi).dense'.nonempty,
      fun i hi => (h i hi).dense'.small,
      family_disjoint _ 1 (fun i hi => by simpa using (h i hi).dense'.subset), ?_⟩
    intro i hi
    refine (h i hi).dense'.lower_weight (h i hi).kpos (le_trans ?_ (h i hi).slope)
    exact Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hB))

lemma paired_auxiliary (hB : 0 < B) (h : ∀ i ∈ s, Slot B H ξ R L i)
    (hr : 128 * oldBound H * log H ≤ R*ξ) :
    Auxiliary s (first B H ξ) H R ∧ Auxiliary s (second B H ξ) H R := by
  have h₁ (i : ℕ) : 2^i ≤ 2^i*B := Nat.le_mul_of_pos_right _ hB
  have h₂ (i : ℕ) (hi : i ∈ s) : 2^i*B ≤ H :=
    (Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans (h i hi).below
  constructor
  · refine ⟨fun i hi => (h i hi).dense.reciprocal (h₂ i hi) hr, ?_, ?_⟩
    · intro i hi p hp
      have hlow := (mem_primes.mp ((h i hi).dense.subset hp)).1.1
      exact (h i hi).above.trans (Nat.cast_le.mpr ((h₁ i).trans hlow))
    · intro i hi p hp
      exact (mem_primes.mp ((h i hi).dense.subset hp)).1.2.trans_le (h i hi).below
  · refine ⟨fun i hi => (h i hi).dense'.reciprocal ((h₁ i).trans (h₂ i hi)) hr, ?_, ?_⟩
    · intro i hi p hp
      have hlow := (mem_primes.mp ((h i hi).dense'.subset hp)).1.1
      exact (h i hi).above.trans (Nat.cast_le.mpr hlow)
    · intro i hi p hp
      exact (mem_primes.mp ((h i hi).dense'.subset hp)).1.2.trans_le
        ((Nat.mul_le_mul_left 2 (h₁ i)).trans (h i hi).below)

end ArrayChowla.Gram
end
end

-- Chowla.Gram.Schedule
/-! # A simultaneous schedule for weighted removal

Fix any integer ratio B at least two. First choose a small fixed mesh.
The prime bands then grow with H and remain disjoint within each family.
Only the threshold for the harmonic centers depends on their periods.
-/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Filter Finset
open Real (log)

namespace ArrayChowla.Gram
open Ladder Levels Levels.Band Levels.Harmonic

variable {W : Waves} {B H L k : ℕ} {δ R X : ℝ}

private lemma choice_at_slot {rowTag : ℕ} [σ₀ : Signal rowTag] (hB : 2 ≤ B) (hH : 0 < H)
    (hs : Slot B H (width δ) R L k)
    (ha : Removes W (Wave.weighted H) (first B H (width δ) k) X H (goal δ))
    (hb : Removes W (Wave.weighted H) (second B H (width δ) k) X H (goal δ))
    (hc : Removes W (Wave.weighted H) (first B H (width δ) k) ((B:ℝ)*X) (B*H) (goal δ))
    (hd : Removes W (Wave.weighted H) (second B H (width δ) k) ((B:ℝ)*X) (B*H) (goal δ)) :
    Choice W B H X δ L (512/width δ) (2^k)
      (first B H (width δ) k) (second B H (width δ) k) := by
  have hM : 0 < 2^k*B*H := by positivity
  exact ⟨hs.base, hs.large, hs.small, hs.dense.prime, hs.dense'.prime, hs.dense.nonempty,
    hs.dense'.nonempty, Slot.separate hB, band_range _ _ _, band_range _ _ _,
    band_coprime hM _ _, band_coprime hM _ _, hs.dense.density', hs.dense.cap, hs.count,
    ha,hb,hc,hd⟩

/-- Explicit constant for the comparison with the full dyadic band. -/
theorem schedule_explicit (hθ : Theta) (hnet : PolyNet W) (hB : 2 ≤ B)
    (hd : Small δ) (L : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ {rowTag : ℕ} [_σ : Signal rowTag], ∃ (C : ℕ) (P Q : Finset ℕ),
      Choice W B H X δ L (512/width δ) C P Q := by
  have hB' : 0 < B := by omega
  have hξ : 0 < width δ := pow_pos hd.pos _
  have he := goal_pos δ
  obtain ⟨A,ρ,hρ,hpar⟩ := eventually_parameters hθ hnet hB' hξ he
  obtain ⟨J,hJ⟩ := eventually_slot_sum hξ he
  filter_upwards [hpar, hJ, eventually_slots hθ hB' hξ hd.width_one J L A,
    eventually_gt_atTop 0] with H hp hsum hs hH
  obtain ⟨hwin,hpr,hr,hR⟩ := hp
  obtain ⟨hp,hq⟩ := paired_bands hB' hs
  obtain ⟨hl,hl'⟩ := paired_auxiliary hB' hs hr
  have hw (i : ℕ) (_ : i ∈ slots H J) : 0 ≤ slotWeight (width δ) i :=
    div_nonneg hξ.le (by positivity)
  have hS : 0 < ∑ i ∈ slots H J, slotWeight (width δ) i :=
    pos_of_mul_pos_left ((show (0:ℝ)<10^6 by norm_num).trans hsum) (sq_nonneg _)
  have hb := weighted_budget hS hsum hR hρ
  filter_upwards [weightedFour hw he.le hp hq hwin hpr hl hl' hb,
    eventually_gt_atTop 0] with X hsel hX
  have hx : X ≤ (B:ℝ)*X := le_mul_of_one_le_left hX.le (by exact_mod_cast hB')
  intro rowTag σ₀
  obtain ⟨k,hk,ha,hb,hc,hd⟩ := @hsel _ hx _ σ₀
  exact ⟨_,_,_,choice_at_slot hB hH (hs k hk) ha hb hc hd⟩

/-- Simultaneous choices after H, then the first center X, are large. -/
theorem schedule (hθ : Theta) (hnet : PolyNet W) (hB : 2 ≤ B) (hd : Small δ) (L : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ H : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ {rowTag : ℕ} [_σ : Signal rowTag],
      ∃ (C : ℕ) (P Q : Finset ℕ), Choice W B H X δ L κ C P Q :=
  ⟨512 / width δ, div_pos (by norm_num) (pow_pos hd.pos _),
    schedule_explicit hθ hnet hB hd L⟩

end ArrayChowla.Gram
end
end

-- Chowla.Waves.Short
/-! # Estimating the square of a lowered test -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace ArrayChowla.Wave
open Levels Levels.Harmonic Raise


open Law Band Ladder

variable {H h : ℕ} {S P : Finset ℕ} {W : Waves} {a : Word} {X Y k δ : ℝ}

theorem lowered_center {rowTag : ℕ} [σ₀ : Signal rowTag] (hp : ∀ p ∈ P, p ≤ H) (hH : 0 < H)
    (hX : H * Y ≤ X) (ha : InWindow X 4 a) (hs : Supported (U P a) 256) :
    ∃ y, Y ≤ y ∧ InWindow y 4 (U P a) := by
  by_cases h : ∃ n, U P a n ≠ 0
  · let m := Nat.find h
    have hm : U P a m ≠ 0 := Nat.find_spec h
    obtain ⟨s,hw,hs⟩ := hs
    have mem (n) (hn : U P a n ≠ 0) : n ∈ s := by
      by_contra h'
      exact hn (hs n h')
    refine ⟨16 * (m:ℝ), ?_, ?_⟩
    · have h₁ : ∃ p ∈ P, a (p*m) ≠ 0 := by
        by_contra! hf
        exact hm (sum_eq_zero fun p hp => by rw [hf p hp, smul_zero, smul_zero])
      obtain ⟨p,hp',hv⟩ := h₁
      have hl := (ha _ hv).1
      norm_num at hl
      have hpH : (p:ℝ) ≤ H := by exact_mod_cast hp p hp'
      apply le_of_mul_le_mul_left _ (show 0 < (H:ℝ) by positivity)
      linarith only [hX,hl,mul_le_mul_of_nonneg_right hpH (Nat.cast_nonneg (α := ℝ) m)]

    · intro n hn
      have hlow : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n from Nat.find_min' h hn)
      have hu : (n:ℝ) ≤ 256*m := by exact_mod_cast hw.ratio n (mem n hn) m (mem m hm)
      norm_num
      constructor <;> linarith
  · push Not at h
    exact ⟨Y, le_rfl, fun n hn => False.elim (hn (h n))⟩

theorem scale_product (a : Word) (k : ℝ) :
    Gram.product (k • a) (k • a) = (k^2) • Gram.product a a := by
  funext n
  simp only [Gram.product, Pi.smul_apply, Complex.real_smul, map_mul,Complex.conj_ofReal,
    Complex.ofReal_pow]
  ring


variable {R ρ : ℝ}

theorem prime_envelope (hR : 1 ≤ R) (hnet : Gram.LooseNet W (3*h) R ρ)
    (hh : 3*R^9 ≤ h) (hl : h ≤ H) (hp : (primes H).Nonempty)
    (hm : (mass (primes H))⁻¹ ≤ R) :
    Gram.HasEnvelope (Gram.products W) (3*h) (primeError H)
      (Erase.modulus (primes H)) (8/R + 8*ρ) := by
  obtain ⟨D,hD,hcard⟩ := hnet
  obtain ⟨E,he,hn⟩ := hD.products
  have hepos : 0 < E.card := card_pos.mpr hn.nonempty
  have hc : Real.log (4 * (E.card:ℝ)) ≤ R :=
    (Real.log_le_log (by positivity : (0:ℝ) < 4*E.card)
      (mul_le_mul_of_nonneg_left (show (E.card:ℝ) ≤ (D.card:ℝ)^2 by exact_mod_cast he)
        (by norm_num))).trans hcard
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have ht : R^2 * (1/R^8 * R^2) ≤ 1 := by
    rw [show R^2 * (1/R^8 * R^2) = 1/R^4 by field_simp]
    exact div_le_self zero_le_one (one_le_pow₀ hR)

  have hpos : 0 < h := by
    have hw : 0 < (h:ℝ) := lt_of_lt_of_le (by positivity) hh
    exact_mod_cast hw
  have hs := Gram.scale_row hR primes_prime hm
    (Gram.scale_large hR hh (fun p h => hl.trans (mem_primes.mp h).1.1))
  have h := (Gram.independent_envelope hn (by positivity) primes_prime hp
    (q := 1) (b := fun _ => 1) (by decide) (Nat.coprime_one_right _)
    (fun _ => rfl) (by positivity) hs (by positivity) (by positivity) ht
    (B := 2) (C := R) (by norm_num [Erase.periodMean]) (by simpa [Erase.periodMean] using hR)).mono
    (Gram.loose_price hR hc)
  simp only [mul_one] at h
  exact h


theorem weighted_energy (hR : 1 ≤ R) (hnet : Gram.LooseNet W (3*h) R ρ)
    (hh : 3*R^9 ≤ h) (hl : h ≤ H) (hp : (primes H).Nonempty)
    (hm : (mass (primes H))⁻¹ ≤ R) (hk : 0 < k)
    (hY : 64 * (h:ℝ) ≤ Y) (hq : 32 * (Erase.modulus (primes H):ℝ) ≤ Y)
    (ha : InWindow Y 4 a) (hw : W.Aligned h k a) :
    ‖ip (primeError H) (Gram.product a a)‖ ≤ k^2 * (3072 * (8/R + 8*ρ)) := by
  have he := prime_envelope hR hnet hh hl hp hm
  have hpos : 0 < R := zero_lt_one.trans_le hR
  have hr : 0 < h := by
    have : 0 < (h:ℝ) := lt_of_lt_of_le (by positivity) hh
    exact_mod_cast this
  have hunit := hw.scale (inv_nonneg.mpr hk.le)
  rw [inv_mul_cancel₀ hk.ne'] at hunit
  have hu := he.aligned hr (Erase.modulus_pos primes_prime) (by linarith) hY
    (Gram.product_window (ha.scale k⁻¹) _) (Gram.product_aligned hunit hunit)
  rw [scale_product,ip_real_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),inv_pow] at hu
  exact (inv_mul_le_iff₀ (by positivity : 0 < k^2)).mp hu


/-- These bounds involve the auxiliary weight at H. The inner band P can be
chosen after the short length and the two lower centers are fixed. -/
structure ShortData (W : Waves) (H h : ℕ) (δ R ρ : ℝ) : Prop where
  delta : 0 < δ
  one : 1 ≤ R
  mesh_pos : 0 ≤ ρ
  mesh : Gram.LooseNet W (3*h) R ρ
  length : 3*R^9 ≤ h
  le : h ≤ H
  nonempty : (primes H).Nonempty
  inverse : (mass (primes H))⁻¹ ≤ R
  cost : (2*Real.exp (Real.sqrt (z δ)))^2 * (3072*(8/R + 8*ρ)) ≤ (δ/200)^2

theorem ShortData.bound {rowTag : ℕ} [σ₀ : Signal rowTag] (D : ShortData W H h δ R ρ) (hp : ∀ p ∈ P, p.Prime)
    (hne : P.Nonempty) (hs : ∀ p ∈ P, p*h ≤ H) (hX : H * Y ≤ X)
    (hY : 64 * (h:ℝ) ≤ Y) (hq : 32 * (Erase.modulus (primes H):ℝ) ≤ Y) :
    ∀ {a : Word} {k : ℝ}, 1 ≤ k → k ≤ Real.exp (Real.sqrt (z δ)) →
      InWindow X 4 a → W.Aligned H k a → Supported (U P a) 256 →
      (ip (weighted H) (U P a)).re ≤ 10 * size (U P a) + δ/24 := by
  intro a k hk hk' ha hc hu
  have hρ := D.mesh_pos
  have hr := D.one
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hh : 0 < h := by
    have : 0 < (h:ℝ) := lt_of_lt_of_le (by positivity) D.length
    exact_mod_cast this

  have hH := hh.trans_le D.le
  have hp' : ∀ p ∈ P, p ≤ H :=
    fun p h => (Nat.le_mul_of_pos_right p hh).trans (hs p h)
  obtain ⟨y,hy,hv⟩ := lowered_center hp' hH hX ha hu
  have hlow := hc.lower_two hH (fun p _ => weight_nonneg P p) (sum_weight hp hne)
    (fun p h => ⟨(hp p h).pos,hs p h⟩)
  rw [lowerAverage_band] at hlow
  have hk₀ := zero_lt_one.trans_le hk
  have he := weighted_energy D.one D.mesh D.length D.le D.nonempty D.inverse
    (show 0 < 2*k by positivity) (hY.trans hy) (hq.trans hy) hv hlow
  refine weighted_norm D.delta hu D.nonempty (he.trans (le_trans ?_ D.cost))
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hk' (by norm_num)) 2)
    (by positivity)

end ArrayChowla.Wave
end
end
