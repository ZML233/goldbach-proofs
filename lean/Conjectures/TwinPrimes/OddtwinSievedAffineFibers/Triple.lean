import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure01

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Goldbach.DswFourMarginReflectionRectangle.SignedMain,
signed_triple_congr_bound, in the Goldbach proof library (Apache-2.0).
Original file credits Changlong Du and Contributors, copyright (c) 2026,
under the MIT License. Here the convolution acts on the uncentered sum.
The short products are bounded individually and the tail by divisor counts.
-/

open scoped BigOperators Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin OddTwin.AsymmetricRough OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure

namespace FruitG1Affine.Triple

section

variable {F : Type*} [Field F]

/-- Every copy of a prime in K consumes at least one degree. -/
theorem smooth_dvd_pow {D₀ K : F[X]} (hK : isSmooth D₀ K) :
    K ∣ D₀ ^ K.natDegree := by
  have hS : ∀ p ∈ factorSet K, p.Monic ∧ Irreducible p := by
    intro p hp
    have h := (mem_factorSet hK.1.ne_zero).mp hp
    exact ⟨h.2.1, h.1⟩
  have hsub : factorSet K ⊆ factorSet K := fun _ hp => hp
  calc
    K = ∏ p ∈ factorSet K, p ^ (normalizedFactors K).count p :=
      (eq_prod_prime_pow_of_subset hS hK.1 hsub).symm
    _ ∣ ∏ p ∈ factorSet K, D₀ ^ ((normalizedFactors K).count p * p.natDegree) := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      exact pow_dvd_pow_of_dvd_of_le (hK.2 p hp)
        (Nat.le_mul_of_pos_right _ (hS p hp).2.natDegree_pos)
    _ = D₀ ^ K.natDegree := by
      rw [Finset.prod_pow_eq_pow_sum, ← natDegree_eq_sum_count_mul_natDegree hS hK.1 hsub]

variable [Fintype F]

/-- Unnormalized signed product with a fixed smooth multiplier. -/
noncomputable def shortSum (d_J c : ℕ) (T₀ K h Q : F[X]) : ℂ :=
  ∑ C : M F c, (OddTwin.moebius F C.val : ℂ) *
    ∑ J : M F d_J, if Q ∣ (T₀ * K) * (J.val * C.val) - h then (1 : ℂ) else 0

private theorem shortSum_eq (d_J c : ℕ) (T₀ K h Q : F[X]) :
    shortSum d_J c T₀ K h Q =
      ∑ C : M F c, (OddTwin.moebius F C.val : ℂ) *
        ∑ J : M F d_J, if Q ∣ T₀ * J.val * (K * C.val) - h then (1 : ℂ) else 0 := by
  unfold shortSum
  refine Finset.sum_congr rfl fun C _ => congrArg (fun z : ℂ => (OddTwin.moebius F C.val : ℂ) * z) ?_
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [show (T₀ * K) * (J.val * C.val) = T₀ * J.val * (K * C.val) by ac_rfl]

set_option maxHeartbeats 1000000 in
/-- Remove the coprimality condition before applying any norm. -/
theorem signed_triple_eq {R' : ℕ} (d_J c' : ℕ) {D₀ : F[X]} (hD₀ : D₀ ≠ 0)
    (T₀ h : F[X]) (Q_set : Finset (M F R')) (μ_wt : M F R' → ℂ) :
    (∑ Q ∈ Q_set, μ_wt Q *
        ∑ C' : M F c', (if IsCoprime C'.val D₀ then (OddTwin.moebius F C'.val : ℂ) else 0) *
          ∑ J' : M F d_J, if Q.val ∣ T₀ * J'.val * C'.val - h then (1 : ℂ) else 0) =
      ∑ s ∈ range (c' + 1),
        ∑ K ∈ (univ : Finset (M F s)).filter (fun K => isSmooth D₀ K.val),
          ∑ Q ∈ Q_set, μ_wt Q * shortSum d_J (c' - s) T₀ K.val h Q.val := by
  let W (Q : M F R') (f : F[X]) : ℂ :=
    ∑ J' : M F d_J, if Q.val ∣ T₀ * J'.val * f - h then (1 : ℂ) else 0
  have hconv (Q : M F R') :
      (∑ C' : M F c', (if IsCoprime C'.val D₀ then (OddTwin.moebius F C'.val : ℂ) else 0) *
        W Q C'.val) =
      ∑ s ∈ range (c' + 1),
        ∑ K ∈ (univ : Finset (M F s)).filter (fun K => isSmooth D₀ K.val),
          shortSum d_J (c' - s) T₀ K.val h Q.val := by
    have hrewrite :
        (∑ C' : M F c', (if IsCoprime C'.val D₀ then (OddTwin.moebius F C'.val : ℂ) else 0) *
          W Q C'.val) =
          ∑ C' : M F c', coprimeMoebiusM (R := ℂ) D₀ C'.val * W Q C'.val := by
      refine Finset.sum_congr rfl fun C' _ => ?_
      simp only [coprimeMoebiusM, C'.2.1, true_and]
    rw [hrewrite, coprimeMoebiusM_eq_dirConv_smoothInd_moebiusM hD₀,
      sum_M_dirConv_mul c' (smoothInd D₀) (moebiusM (F := F) (R := ℂ)) (W Q)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun K _ => ?_
    by_cases hK : isSmooth D₀ K.val
    · rw [if_pos hK, shortSum_eq]
      refine Finset.sum_congr rfl fun C'' _ => ?_
      unfold smoothInd moebiusM
      rw [if_pos hK, if_pos C''.2.1, one_mul]
    · rw [if_neg hK]
      refine Finset.sum_eq_zero fun C'' _ => ?_
      unfold smoothInd
      rw [if_neg hK, zero_mul, zero_mul]
  change (∑ Q ∈ Q_set, μ_wt Q *
    ∑ C' : M F c', (if IsCoprime C'.val D₀ then (OddTwin.moebius F C'.val : ℂ) else 0) *
      W Q C'.val) = _
  simp_rw [hconv]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]

private theorem norm_sum_const_le {ι : Type*} {S : Finset ι} {f : ι → ℂ}
    (A : ℝ) (ha : ∀ i ∈ S, ‖f i‖ ≤ A) :
    ‖∑ i ∈ S, f i‖ ≤ (S.card : ℝ) * A := by
  calc
    _ ≤ ∑ _i ∈ S, A := norm_sum_le_of_le S ha
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

omit [Fintype F] in
private theorem norm_moebius_le (C : F[X]) : ‖(OddTwin.moebius F C : ℂ)‖ ≤ 1 := by
  by_cases hsq : Squarefree C
  · unfold OddTwin.moebius
    rw [hsq.moebius_eq]
    simp
  · simp [hsq, OddTwin.moebius, UniqueFactorizationMonoid.moebius]

/-- For fixed inputs each contributing modulus is a monic divisor of the shift. -/
private theorem modulus_sum_le {R' : ℕ} {Q_set : Finset (M F R')} {μ_wt : M F R' → ℂ}
    (hμ : ∀ Q ∈ Q_set, ‖μ_wt Q‖ ≤ 1) {P : F[X]} (hP : P ≠ 0) (C : F[X]) :
    ‖∑ Q ∈ Q_set, if Q.val ∣ P then μ_wt Q * (OddTwin.moebius F C : ℂ) else 0‖ ≤
      ((monicDivisors P).card : ℝ) := by
  have hcard : (Q_set.filter (fun Q => Q.val ∣ P)).card ≤ (monicDivisors P).card := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun Q hQ => ?_)
      (fun _ _ _ _ heq => Subtype.ext heq)
    exact (mem_monicDivisors_iff hP).mpr ⟨Q.2.1, (mem_filter.mp hQ).2⟩
  rw [← Finset.sum_filter]
  refine (norm_sum_const_le 1 ?_).trans ?_
  · intro Q hQ
    rw [norm_mul]
    exact (mul_le_mul (hμ Q (mem_filter.mp hQ).1) (norm_moebius_le C)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [mul_one]
    exact_mod_cast hcard

set_option maxHeartbeats 1000000 in
/-- Tail estimate at one multiplier. Summing the moduli last costs at most A per pair. -/
theorem large_factor_bound {R' d_J c' s n_deg : ℕ} (hs : s ≤ c') (K : M F s)
    {T₀ h : F[X]} {Q_set : Finset (M F R')} {μ_wt : M F R' → ℂ}
    (hμ : ∀ Q ∈ Q_set, ‖μ_wt Q‖ ≤ 1)
    (hne_deg : ∀ (J' : M F d_J) (C' : M F c'),
      T₀ * J'.val * C'.val - h ≠ 0 ∧ (T₀ * J'.val * C'.val - h).natDegree ≤ n_deg)
    {A : ℝ} (hdiv : ∀ P : F[X], P ≠ 0 → P.natDegree ≤ n_deg →
      ((monicDivisors P).card : ℝ) ≤ A) :
    ‖∑ Q ∈ Q_set, μ_wt Q * shortSum d_J (c' - s) T₀ K.val h Q.val‖ ≤
      A * (Fintype.card F : ℝ) ^ (d_J + (c' - s)) := by
  have hexpand :
      (∑ Q ∈ Q_set, μ_wt Q * shortSum d_J (c' - s) T₀ K.val h Q.val) =
        ∑ Q ∈ Q_set, ∑ C'' : M F (c' - s), ∑ J' : M F d_J,
          if Q.val ∣ T₀ * J'.val * (K.val * C''.val) - h then
            μ_wt Q * (OddTwin.moebius F C''.val : ℂ) else 0 := by
    simp only [shortSum_eq, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [hexpand, Finset.sum_comm]
  refine (norm_sum_const_le ((Fintype.card F : ℝ) ^ d_J * A) ?_).trans_eq ?_
  · intro C'' _
    let C' : M F c' := ⟨K.val * C''.val, K.2.1.mul C''.2.1, by
      rw [K.2.1.natDegree_mul C''.2.1, K.2.2, C''.2.2]
      omega⟩
    rw [Finset.sum_comm]
    refine (norm_sum_const_le A ?_).trans_eq ?_
    · intro J' _
      obtain ⟨hP, hdeg⟩ := hne_deg J' C'
      exact (modulus_sum_le hμ hP C''.val).trans (hdiv _ hP hdeg)
    · rw [Finset.card_univ, card_M, Nat.cast_pow]
  · rw [Finset.card_univ, card_M, Nat.cast_pow, pow_add]
    ring

/-- The number of possible moduli cancels the normalization of a short product. -/
theorem small_factor_bound {R' d_J c : ℕ} (hR : R' ≤ d_J + c)
    {T₀ K h : F[X]} {Q_set : Finset (M F R')} {μ_wt : M F R' → ℂ}
    (hμ : ∀ Q ∈ Q_set, ‖μ_wt Q‖ ≤ 1) {U : ℝ} (hU : 0 ≤ U)
    (hsmall : ∀ Q ∈ Q_set, ‖shortSum d_J c T₀ K h Q.val‖ ≤
      U * (Fintype.card F : ℝ) ^ (d_J + c - R')) :
    ‖∑ Q ∈ Q_set, μ_wt Q * shortSum d_J c T₀ K h Q.val‖ ≤
      U * (Fintype.card F : ℝ) ^ (d_J + c) := by
  have hcard : (Q_set.card : ℝ) ≤ (Fintype.card F : ℝ) ^ R' := by
    exact_mod_cast (Finset.card_le_univ Q_set).trans_eq (card_M F R')
  refine (norm_sum_const_le (U * (Fintype.card F : ℝ) ^ (d_J + c - R')) ?_).trans ?_
  · intro Q hQ
    rw [norm_mul]
    exact (mul_le_mul (hμ Q hQ) (hsmall Q hQ) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hR]

set_option maxHeartbeats 1500000 in
/-- Finite bound with separate divisor and smooth-count budgets A and B. -/
theorem signed_triple_mass_bound {R' d_J c' S_cut n_deg : ℕ}
    (hSc : S_cut ≤ c') (hR : R' + S_cut ≤ d_J + c')
    {D₀ T₀ h : F[X]} (hD₀ : D₀ ≠ 0)
    {Q_set : Finset (M F R')} {μ_wt : M F R' → ℂ}
    (hμ : ∀ Q ∈ Q_set, ‖μ_wt Q‖ ≤ 1)
    (hne_deg : ∀ (J' : M F d_J) (C' : M F c'),
      T₀ * J'.val * C'.val - h ≠ 0 ∧ (T₀ * J'.val * C'.val - h).natDegree ≤ n_deg)
    {A B U : ℝ} (hA : 1 ≤ A)
    (hdiv : ∀ P : F[X], P ≠ 0 → P.natDegree ≤ n_deg → ((monicDivisors P).card : ℝ) ≤ A)
    (hsm : ∀ s ≤ c', (smoothCount D₀ s : ℝ) ≤ B)
    (hU : 0 ≤ U)
    (hsmall : ∀ s ≤ S_cut, ∀ K : F[X], K.Monic → K.natDegree = s → K ∣ D₀ ^ K.natDegree →
      ∀ Q ∈ Q_set, ‖shortSum d_J (c' - s) T₀ K h Q.val‖ ≤
        U * (Fintype.card F : ℝ) ^ (d_J + (c' - s) - R')) :
    ‖∑ Q ∈ Q_set, μ_wt Q *
        ∑ C' : M F c', (if IsCoprime C'.val D₀ then (OddTwin.moebius F C'.val : ℂ) else 0) *
          ∑ J' : M F d_J, if Q.val ∣ T₀ * J'.val * C'.val - h then (1 : ℂ) else 0‖ ≤
      ((c' : ℝ) + 1) * (B * A) * (Fintype.card F : ℝ) ^ (d_J + c') *
        (U + (Fintype.card F : ℝ) ^ (-(S_cut : ℝ))) := by
  let q : ℝ := Fintype.card F
  have hq1 : 1 ≤ q := (show 1 < q from Nat.one_lt_cast.mpr (Fintype.one_lt_card (α := F))).le
  have hq : 0 < q := zero_lt_one.trans_le hq1
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  let V := q ^ (d_J + c') * (U + q ^ (-(S_cut : ℝ)))
  have hV : 0 ≤ V := by
    unfold V
    positivity
  rw [signed_triple_eq d_J c' hD₀ T₀ h Q_set μ_wt]
  refine (norm_sum_const_le (B * (A * V)) ?_).trans_eq ?_
  · intro s hs
    have hsc : s ≤ c' := Nat.le_of_lt_succ (mem_range.mp hs)
    refine (norm_sum_const_le (A * V) ?_).trans
      (mul_le_mul_of_nonneg_right (hsm s hsc) (mul_nonneg hA0 hV))
    intro K hK
    by_cases hs_cut : s ≤ S_cut
    · have hpow := smooth_dvd_pow (mem_filter.mp hK).2
      have hR' : R' ≤ d_J + (c' - s) := by
        rw [← Nat.add_sub_assoc (hs_cut.trans hSc)]
        omega
      have hshort := hsmall s hs_cut K.val K.2.1 K.2.2 hpow
      refine (small_factor_bound hR' hμ hU hshort).trans ?_
      refine le_trans ?_ (le_mul_of_one_le_left hV hA)
      unfold V
      rw [mul_comm U]
      exact mul_le_mul (pow_le_pow_right₀ hq1 (show d_J + (c' - s) ≤ d_J + c' by omega))
        (le_add_of_nonneg_right (Real.rpow_nonneg hq.le _)) hU (pow_nonneg hq.le _)
    · refine (large_factor_bound hsc K hμ hne_deg hdiv).trans (mul_le_mul_of_nonneg_left ?_ hA0)
      calc
        q ^ (d_J + (c' - s)) ≤ q ^ (d_J + c') * q ^ (-(S_cut : ℝ)) := by
          rw [Real.rpow_neg hq.le, Real.rpow_natCast, ← div_eq_mul_inv,
            le_div_iff₀ (pow_pos hq S_cut), ← pow_add]
          exact pow_le_pow_right₀ hq1 (by omega)
        _ ≤ V := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hU) (pow_nonneg hq.le _)
  · rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
    dsimp only [V, q]
    ring

end

set_option maxHeartbeats 1500000 in
/-- Uniform signed congruence bound from a normalized bound on short products. -/
theorem signed_triple_congr_bound {F : Type*} [Field F] [Fintype F]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∃ b : ℕ, 0 < C ∧
      ∀ {R' d_J c' S_cut n_deg : ℕ},
        S_cut ≤ c' → R' + S_cut ≤ d_J + c' → d_J + c' ≤ n_deg →
        ∀ {D₀ T₀ h : F[X]}, D₀.Monic → D₀.natDegree ≤ n_deg →
        ∀ {Q_set : Finset (M F R')} {μ_wt : M F R' → ℂ},
          (∀ Q ∈ Q_set, ‖μ_wt Q‖ ≤ 1) →
          (∀ (J' : M F d_J) (C' : M F c'),
            T₀ * J'.val * C'.val - h ≠ 0 ∧ (T₀ * J'.val * C'.val - h).natDegree ≤ n_deg) →
          ∀ {U : ℝ}, 0 ≤ U →
          (∀ s ≤ S_cut, ∀ K : F[X], K.Monic → K.natDegree = s → K ∣ D₀ ^ K.natDegree →
            ∀ Q ∈ Q_set,
              ‖∑ C'' : M F (c' - s), (OddTwin.moebius F C''.val : ℂ) *
                ∑ J' : M F d_J, if Q.val ∣ (T₀ * K) * (J'.val * C''.val) - h
                  then (1 : ℂ) else 0‖ ≤
                U * (Fintype.card F : ℝ) ^ (d_J + (c' - s) - R')) →
          ‖∑ Q ∈ Q_set, μ_wt Q *
              ∑ C' : M F c', (if IsCoprime C'.val D₀ then (OddTwin.moebius F C'.val : ℂ) else 0) *
                ∑ J' : M F d_J, if Q.val ∣ T₀ * J'.val * C'.val - h then (1 : ℂ) else 0‖ ≤
            C * ((n_deg : ℝ) + 1) ^ b *
              (Fintype.card F : ℝ) ^ (ε * (n_deg : ℝ)) *
              (Fintype.card F : ℝ) ^ (d_J + c') *
              (U + (Fintype.card F : ℝ) ^ (-(S_cut : ℝ))) := by
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by
    unfold δ
    positivity
  obtain ⟨Csm, hCsm, hsm⟩ := smoothCount_le_rpow (F := F) hδ
  obtain ⟨Cdiv, hCdiv, hdiv⟩ := card_monicDivisors_le_rpow (F := F) hδ
  refine ⟨Csm * (Cdiv + 1), 1, by positivity, ?_⟩
  intro R' d_J c' S_cut n_deg hSc hR hn D₀ T₀ h hD₀ hDdeg Q_set μ_wt hμ hne_deg U hU hsmall
  let q : ℝ := Fintype.card F
  have hq1 : 1 ≤ q := (show 1 < q from Nat.one_lt_cast.mpr (Fintype.one_lt_card (α := F))).le
  have hq : 0 < q := zero_lt_one.trans_le hq1
  let A := (Cdiv + 1) * q ^ (δ * (n_deg : ℝ))
  let B := Csm * q ^ (δ * (2 * (n_deg : ℝ)))
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hCdiv.le)
    (Real.one_le_rpow hq1 (by positivity))
  have hA' (P : F[X]) (hP : P ≠ 0) (hp : P.natDegree ≤ n_deg) :
      ((monicDivisors P).card : ℝ) ≤ A := by
    refine (hdiv P hP).trans ?_
    unfold A
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_le_rpow_of_exponent_le hq1
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hp) hδ.le))
      (Real.rpow_nonneg hq.le _) (by positivity)
  have hB' (s : ℕ) (hs : s ≤ c') : (smoothCount D₀ s : ℝ) ≤ B := by
    have hdeg : ((s + D₀.natDegree : ℕ) : ℝ) ≤ 2 * (n_deg : ℝ) := by
      exact_mod_cast (show s + D₀.natDegree ≤ 2 * n_deg by omega)
    exact (hsm D₀ hD₀.ne_zero s).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq1 (mul_le_mul_of_nonneg_left hdeg hδ.le)) hCsm.le)
  have hBA : B * A = Csm * (Cdiv + 1) * q ^ (ε * (n_deg : ℝ)) := by
    dsimp only [B, A]
    have hexp : δ * (2 * (n_deg : ℝ)) + δ * (n_deg : ℝ) = ε * (n_deg : ℝ) := by
      unfold δ
      ring
    rw [mul_mul_mul_comm, ← Real.rpow_add hq, hexp]
  have hfinite := signed_triple_mass_bound hSc hR hD₀.ne_zero hμ hne_deg hA hA' hB' hU hsmall
  refine hfinite.trans ?_
  rw [hBA, pow_one]
  have hcn : (c' : ℝ) + 1 ≤ (n_deg : ℝ) + 1 := by
    exact_mod_cast (show c' + 1 ≤ n_deg + 1 by omega)
  rw [← mul_assoc ((c' : ℝ) + 1), mul_comm ((c' : ℝ) + 1)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact mul_le_mul_of_nonneg_left hcn (by positivity)

end FruitG1Affine.Triple
end
