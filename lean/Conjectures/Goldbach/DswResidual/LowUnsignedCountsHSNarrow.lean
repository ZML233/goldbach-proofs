import Conjectures.Goldbach.DswResidual.LowUnsignedCountsHSDefs
import Conjectures.Goldbach.DswResidual.LowUnsignedCountsHSStrip
import Conjectures.TwinPrimes.OddtwinEightBoxSecondVariable.Tail

-- Copy of OddtwinLowUnsignedCounts.HSNarrow by zcxiaobao; module and space names changed only (HalfSelected to HalfSelectedLow).
/- SPDX-License-Identifier: Apache-2.0
Source: CGandGameEngineLearner/goldbach-proofs, OddtwinHalfSelectedSwitch (PR #13068,
a399d7a2791003b33ef914a740fd632ef1fedd6a), contributor kanfanle233.
Adapted for this proof with local module references and names. -/

namespace HalfSelectedLow
open Hat

open EightSecondProof OddGoldbach DswLeastPrime Polynomial Finset
open scoped Classical

noncomputable section


section
variable {F : Type} [Field F] [Fintype F]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma series_inverse (s : Fˣ) (h : Polynomial F) :
    sing (-C ((s : F)⁻¹) * h) = sing h := by
  have hu : IsUnit (-C ((s : F)⁻¹) : Polynomial F) :=
    (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero s.ne_zero))).neg
  unfold sing
  refine tprod_congr fun π => ?_
  simp only [hu.dvd_mul_left]

private def summand (n y : ℕ) (f g : Multiset ℕ → ℝ) (P Q : Polynomial F) :=
  if Q.Monic ∧ Q.natDegree = n ∧ Squarefree (P * Q) ∧
      (∀ j ∈ typ P, y < j) ∧ (∀ j ∈ typ Q, y < j)
  then f (typ P) * g (typ Q) else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma emp_inverse {p : ℕ} [CharP F p] (hp : 3 ≤ p) {n : ℕ} (κ : ℝ)
    (s : Fˣ) (h : Polynomial F)
    (f g : Multiset ℕ → ℝ)
    (hh : h ≠ 0 ∧ h - C (1 - (s : F)) * X^n ∈ degreeLT F n) :
    emp κ n s h f g = emp κ n s⁻¹ (-C ((s : F)⁻¹) * h) g f := by
  let _ : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
  have hv := mem_vectors.mpr (mem_degreeLT.mp hh.2)
  have hv' := mem_vectors.mpr (mem_degreeLT.mp (good_inverse s h hh).2)
  unfold emp
  rw [series_inverse]
  congr 1
  let a := dswG (s : F) h
  let b := dswG (↑(s⁻¹) : F) (-C ((s : F)⁻¹) * h)
  have hi : (↑(s⁻¹) : F) = (s : F)⁻¹ := by simp
  have ba (P : Polynomial F) : b (a P) = P := by
    dsimp only [a, b, dswG]
    rw [hi, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ s.ne_zero, map_one,
      one_mul, neg_mul, add_neg_cancel_right]
  have ab (P : Polynomial F) : a (b P) = P := by
    dsimp only [a, b, dswG]
    rw [hi, neg_mul, ← sub_eq_add_neg, ← mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ s.ne_zero,
      map_one, one_mul, sub_add_cancel]
  refine (TubeSieve.mon_sum n (fun P => summand n (y κ n) f g P (a P))).trans
    (Eq.trans ?_ (TubeSieve.mon_sum n (fun Q => summand n (y κ n) g f Q (b Q))).symm)
  rw [← monics_eq_mon hp n]
  refine Finset.sum_bij' (fun P _ => a P) (fun Q _ => b Q)
    (fun _ hP => G_mem_monics hv hP) (fun _ hQ => G_mem_monics hv' hQ)
    (fun P _ => ba P) (fun Q _ => ab Q) ?_
  intro P hP
  have hm := mem_monics.mp hP
  have ha : (a P).Monic ∧ (a P).natDegree = n := mem_monics.mp (G_mem_monics hv hP)
  rw [ba, summand, summand, mul_comm (a P) P, mul_comm (g (typ (a P)))]
  exact if_congr
    ⟨fun t => ⟨hm.1, hm.2, t.2.2.1, t.2.2.2.2, t.2.2.2.1⟩,
     fun t => ⟨ha.1, ha.2, t.2.2.1, t.2.2.2.2, t.2.2.2.1⟩⟩ rfl rfl

end


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
lemma emp_inv {F : Type} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ)
    (hh : Hat.good n s h) :
    emp κ n s h f g = emp κ n s⁻¹ (-C ((s : F)⁻¹) * h) g f := by
  have hp : 3 ≤ ringChar F := by
    have hmin := (CharP.char_is_prime F (ringChar F)).two_le
    have hn : ringChar F ≠ 2 := by
      intro he
      apply h2
      have heq := CharP.cast_eq_zero F (ringChar F)
      rw [he] at heq
      simpa using heq
    omega
  exact emp_inverse hp κ s h f g hh

private def countWeight (x : Multiset ℕ) : ℝ := 2 ^ x.card

private def large (κ : ℝ) (x : Multiset ℕ) : ℝ :=
  if (κ⁻¹ ^ 12) ^ 8 < countWeight x then countWeight x else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma large_bound {F : Type} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) (h : Polynomial F), good n s h →
        emp κ n s h (large κ) countWeight ≤ ε := by
  obtain ⟨k,hk,hb⟩ :=
    OddtwinEightTail.high_omega_tail_vanish (F := F) (TubeSieve.parity h2)
      (by norm_num : (0 : ℝ) ≤ 1)
      (f := fun _ => countWeight) (g := fun _ => countWeight)
      (fun _ m => by
        rw [one_mul]
        exact (abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^m.card)).le)
      (fun _ m => (abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^m.card)).le) he
  refine ⟨k,hk,fun κ hκ hκk => ?_⟩
  filter_upwards [hb κ hκ hκk] with n hn
  intro s h hh
  refine le_trans (le_of_eq ?_) (hn s h hh.1)
  unfold emp
  rw [show Hat.sing h = TubeSieve.sing h from TubeSieve.series_eq h]
  change (n : ℝ)^2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * _ = _
  congr 1
  refine (TubeSieve.mon_sum n (fun X =>
    let Y := C (s : F) * X + h
    if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
        (∀ j ∈ Hat.typ X, Hat.y κ n < j) ∧ (∀ j ∈ Hat.typ Y, Hat.y κ n < j)
    then large κ (Hat.typ X) * countWeight (Hat.typ Y) else 0)).trans ?_
  refine sum_congr rfl fun X _ => ?_
  dsimp only [Hat.typ, Hat.y, TubeSieve.shape, TubeSieve.cutoff, large, countWeight]
  simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  by_cases hv : (κ⁻¹ ^ 12)^8 <
      (2 : ℝ)^((UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree).card
  · simp only [hv, and_true, ↓reduceIte] <;> exact if_congr Iff.rfl rfl rfl
  · simp only [hv, and_false, ↓reduceIte, zero_mul, ite_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma emp_dom {F : Type} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (hh : good n s h)
    (f g b : Multiset ℕ → ℝ) (L : ℝ)
    (hb : ∀ x y, |f x * g y| ≤ large κ x * countWeight y +
      countWeight x * large κ y + L * b x) :
    |emp κ n s h f g| ≤ emp κ n s h (large κ) countWeight +
      emp κ n s h countWeight (large κ) + L * emp κ n s h b (fun _ => 1) := by
  have hsing : 0 < Hat.sing h := by
    change 0 < TubeSieve.series h
    rw [TubeSieve.series_eq]
    exact TubeSieve.sing_pos (TubeSieve.parity h2) hh.1
  have hc : 0 ≤ (n : ℝ)^2 / ((Fintype.card F : ℝ)^n * Hat.sing h) := by positivity
  unfold emp
  rw [abs_mul, abs_of_nonneg hc, ← mul_add, mul_left_comm L, ← mul_add]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) hc
  rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  dsimp only
  split
  · rw [mul_one]
    exact hb _ _
  · simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma trunc_bound (κ : ℝ) (n : ℕ) (f g : Multiset ℕ → ℝ)
    (hf : ∀ m, |f m| ≤ (2 : ℝ)^m.card) (hg : ∀ m, |g m| ≤ (2 : ℝ)^m.card)
    (hs : ∀ m, f m ≠ 0 → ∃ U : Finset ↥(mLabels m),
      1/2 - κ^256 < mass n m U ∧ mass n m U ≤ 1/2) (x y : Multiset ℕ) :
    |f x * g y| ≤ large κ x * countWeight y + countWeight x * large κ y +
      ((κ⁻¹ ^ 12)^8)^2 * stripBit κ n x := by
  have hw (m) : 0 ≤ countWeight m := by unfold countWeight; positivity
  have hl (m) : 0 ≤ large κ m := by
    unfold large
    split
    · exact hw m
    · exact le_rfl
  have ht : 0 ≤ stripBit κ n x := by unfold stripBit; split <;> norm_num
  have hb : |f x * g y| ≤ countWeight x * countWeight y := by
    rw [abs_mul]
    exact mul_le_mul (hf x) (hg y) (abs_nonneg _) (hw x)
  by_cases hx : (κ⁻¹ ^ 12)^8 < countWeight x
  · rw [show large κ x = countWeight x from ite_eq_left hx]
    exact hb.trans ((le_add_of_nonneg_right (mul_nonneg (hw x) (hl y))).trans
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) ht)))
  by_cases hy : (κ⁻¹ ^ 12)^8 < countWeight y
  · rw [show large κ y = countWeight y from ite_eq_left hy]
    exact hb.trans ((le_add_of_nonneg_left (mul_nonneg (hl x) (hw y))).trans
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) ht)))
  refine le_add_of_nonneg_of_le (add_nonneg (mul_nonneg (hl x) (hw y))
    (mul_nonneg (hw x) (hl y))) ?_
  by_cases hfx : f x = 0
  · rw [hfx,zero_mul,abs_zero]
    exact mul_nonneg (sq_nonneg _) ht
  rw [stripBit, ite_eq_left (hs x hfx), mul_one, sq]
  exact hb.trans (mul_le_mul (le_of_not_gt hx) (le_of_not_gt hy) (hw y)
    ((hw x).trans (le_of_not_gt hx)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
lemma narrow (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (f : ℝ → ℕ → Multiset ℕ → ℝ) (g : ℕ → Multiset ℕ → ℝ)
    (hf : ∀ κ n m, |f κ n m| ≤ (2 : ℝ)^m.card)
    (hg : ∀ n m, |g n m| ≤ (2 : ℝ)^m.card)
    (hs : ∀ κ n m, f κ n m ≠ 0 → ∃ U : Finset ↥(mLabels m),
      1/2 - κ^256 < mass n m U ∧ mass n m U ≤ 1/2) :
    Vanish (F := F) (fun κ n s h => emp κ n s h (f κ n) (g n)) := by
  intro ε hε
  obtain ⟨kt,hkt,ht⟩ := large_bound h2 (by positivity : 0 < ε/3)
  obtain ⟨ks,hks,hb⟩ := strip_bound h2 (by positivity : 0 < ε/3)
  refine ⟨min kt ks, lt_min hkt hks, fun κ hκ hkk => ?_⟩
  obtain ⟨hkt',hks'⟩ := le_min_iff.mp hkk
  filter_upwards [ht κ hκ hkt', hb κ hκ hks'] with n htn hbn
  intro s h hh
  refine (emp_dom h2 κ n s h hh (f κ n) (g n) (stripBit κ n)
    (((κ⁻¹ ^ 12)^8)^2) (trunc_bound κ n (f κ n) (g n) (hf κ n) (hg n) (hs κ n))).trans ?_
  have hrev : emp κ n s h countWeight (large κ) ≤ ε/3 := by
    rw [emp_inv h2 κ n s h countWeight (large κ) hh]
    exact htn s⁻¹ _ (good_inverse s h hh)
  have hsmall : ((κ⁻¹ ^ 12)^8)^2 * emp κ n s h (stripBit κ n) (fun _ => 1) ≤ ε/3 := by
    refine (mul_le_mul_of_nonneg_left (hbn s h hh) (sq_nonneg _)).trans_eq ?_
    have hc : ((κ⁻¹ ^ 12)^8)^2 * κ^192 = 1 := by
      rw [← pow_mul, ← pow_mul]
      change (κ⁻¹)^192 * κ^192 = 1
      rw [← mul_pow, inv_mul_cancel₀ hκ.ne', one_pow]
    rw [mul_left_comm, hc, mul_one]
  linarith only [htn s h hh, hrev, hsmall]

end
end HalfSelectedLow
