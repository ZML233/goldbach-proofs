import Conjectures.TwinPrimes.OddtwinBoxWeightExtension.Tail
import Conjectures.TwinPrimes.OddtwinEightBoxSecondVariable

namespace BoxDual

open Polynomial Finset FqtShort TubeSieve
open scoped Classical

noncomputable section

def tail (K : ℝ) (x y : Multiset ℕ) : ℝ :=
  (if K < (8 : ℝ)^x.card then (8 : ℝ)^x.card * 2^y.card else 0) +
  (if K < (8 : ℝ)^y.card then (8 : ℝ)^y.card * 2^x.card else 0)

private def oneSide (K : ℝ) (x y : Multiset ℕ) : ℝ :=
  if K < (8 : ℝ)^x.card then (8 : ℝ)^x.card * 2^y.card else 0

variable {F : Type} [Field F] [Fintype F]

private def tailTerm (n y : ℕ) (f : Multiset ℕ → Multiset ℕ → ℝ) (P Q : F[X]) : ℝ :=
  if Q.Monic ∧ Q.natDegree = n ∧ Squarefree (P * Q) ∧
      (∀ j ∈ shape P, y < j) ∧ (∀ j ∈ shape Q, y < j)
  then 12 * f (shape P) (shape Q) else 0

private def total (n y : ℕ) (s : Fˣ) (h : F[X]) (f : Multiset ℕ → Multiset ℕ → ℝ) : ℝ :=
  (n : ℝ)^2 / (orderF F ^ n * sing h) *
    ∑ P ∈ mon F n, tailTerm n y f P (C (s : F) * P + h)

private lemma total_tail (K : ℝ) (n y : ℕ) (s : Fˣ) (h : F[X]) :
    total n y s h (tail K) =
      total n y s h (oneSide K) + total n y s h (fun x z => oneSide K z x) := by
  unfold total
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun P _ => ?_
  unfold tailTerm oneSide tail
  rw [ite_add_ite, zero_add, mul_add (12 : ℝ)]

omit [Fintype F] in
private lemma tailTerm_oneSide (K : ℝ) (n y : ℕ) (P Q : F[X]) :
    tailTerm n y (oneSide K) P Q =
      if Q.Monic ∧ Q.natDegree = n ∧ Squarefree (P * Q) ∧
          (∀ j ∈ shape P, y < j) ∧ (∀ j ∈ shape Q, y < j) ∧
          K < (8 : ℝ) ^ (shape P).card
      then |12 * (8 : ℝ) ^ (shape P).card * 2 ^ (shape Q).card| else 0 := by
  unfold tailTerm oneSide
  rw [abs_of_nonneg (by positivity : 0 ≤ 12 * (8 : ℝ) ^ (shape P).card * 2 ^ (shape Q).card),
    mul_assoc]
  by_cases hK : K < (8 : ℝ) ^ (shape P).card
  · simp only [hK, ↓reduceIte, and_true]
  · simp [hK]

open EightSecondProof OddGoldbach DswLeastPrime in
private lemma total_swap {p : ℕ} [CharP F p] (hp : 3 ≤ p) {n : ℕ} (y : ℕ)
    (s : Fˣ) (h : F[X]) (f : Multiset ℕ → Multiset ℕ → ℝ)
    (hh : h ≠ 0 ∧ h - C (1 - (s : F)) * X^n ∈ degreeLT F n) :
    total n y s h (fun x z => f z x) = total n y s⁻¹ (-C ((s : F)⁻¹) * h) f := by
  let _ : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
  have hv := mem_vectors.mpr (mem_degreeLT.mp hh.2)
  have hv' := mem_vectors.mpr (mem_degreeLT.mp (good_inverse s h hh).2)
  have hs : TubeSieve.sing (-C ((s : F)⁻¹) * h) = TubeSieve.sing h := by
    simpa [TubeSieve.translate] using TubeSieve.trans_sing s h
  unfold total
  rw [hs]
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
  change (∑ P ∈ mon F n, tailTerm n y (fun x z => f z x) P (a P)) =
    ∑ Q ∈ mon F n, tailTerm n y f Q (b Q)
  rw [← monics_eq_mon hp n]
  refine Finset.sum_bij' (fun P _ => a P) (fun Q _ => b Q)
    (fun _ hP => G_mem_monics hv hP) (fun _ hQ => G_mem_monics hv' hQ)
    (fun P _ => ba P) (fun Q _ => ab Q) ?_
  intro P hP
  have hm := mem_monics.mp hP
  have ha : (a P).Monic ∧ (a P).natDegree = n := mem_monics.mp (G_mem_monics hv hP)
  rw [ba, tailTerm, tailTerm, mul_comm (a P) P]
  exact if_congr
    ⟨fun t => ⟨hm.1, hm.2, t.2.2.1, t.2.2.2.2, t.2.2.2.1⟩,
     fun t => ⟨ha.1, ha.2, t.2.2.1, t.2.2.2.2, t.2.2.2.1⟩⟩ rfl rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem tail_bound (h2ne : (2 : F) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n : ℕ in Filter.atTop, ∀ (s : Fˣ) (h : F[X]), h ≠ 0 →
        h - C (1 - (s : F)) * X^n ∈ degreeLT F n →
        (n : ℝ)^2 / (orderF F ^ n * sing h) *
          (∑ X ∈ mon F n,
            let Y := C (s : F) * X + h
            if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
                (∀ j ∈ shape X, cutoff κ n < j) ∧ (∀ j ∈ shape Y, cutoff κ n < j)
            then 12 * tail ((κ⁻¹ ^ 516)^8) (shape X) (shape Y) else 0) ≤ ε := by
  have hp : 3 ≤ ringChar F := by
    have hp2 := (CharP.char_is_prime F (ringChar F)).two_le
    have hn : ringChar F ≠ 2 := by
      intro h'
      apply h2ne
      have heq := CharP.cast_eq_zero F (ringChar F)
      rw [h'] at heq
      simpa using heq
    omega
  obtain ⟨k, hk, hbound⟩ :=
    BoxWeightTail.high_omega_tail_vanish (F := F) (TubeSieve.parity h2ne)
      (by norm_num : (0 : ℝ) ≤ 12)
      (f := fun _ _ m => 12 * (8 : ℝ)^m.card) (g := fun _ m => (2 : ℝ)^m.card)
      (fun _ _ m => (abs_of_nonneg (by positivity : 0 ≤ 12 * (8 : ℝ)^m.card)).le)
      (fun _ m => (abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^m.card)).le)
      (by positivity : 0 < ε / 2)
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [hbound κ hκ hκk] with n hn
  let K := (κ⁻¹ ^ 516)^8
  have hside : ∀ (s : Fˣ) (h : F[X]), h ≠ 0 →
      total n (cutoff κ n) s h (oneSide K) ≤ ε / 2 := by
    intro s h hh
    refine le_trans (le_of_eq ?_) (hn s h hh)
    unfold total
    congr 1
    refine sum_congr rfl fun P _ => ?_
    exact tailTerm_oneSide K n (cutoff κ n) P (C (s : F) * P + h)
  intro s h hh hdeg
  change total n (cutoff κ n) s h (tail K) ≤ ε
  rw [total_tail, total_swap (n := n) hp (cutoff κ n) s h (oneSide K) ⟨hh, hdeg⟩]
  have hh' := (EightSecondProof.good_inverse (n := n) s h ⟨hh, hdeg⟩).1
  exact (add_le_add (hside s h hh) (hside s⁻¹ _ hh')).trans_eq (add_halves ε)

end
end BoxDual
