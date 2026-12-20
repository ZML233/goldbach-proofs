import Conjectures.BenGreen.U4Dilation.MeanFit
import Conjectures.BenGreen.U4Dilation.Incidence

namespace GreenDilation
noncomputable section
open Finset
open scoped Classical BigOperators

lemma half_small {ι : Type} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) {r : ℝ} (h : (𝔼 i ∈ s, f i) ≤ r) :
    s.card ≤ 2 * (s.filter fun i => f i ≤ 2*r).card := by
  let B := s.filter fun i => ¬f i ≤ 2*r
  have hr := (expect_nonneg (s := s) fun i _ => hf i).trans h
  rw [expect_eq_sum_div_card, div_le_iff₀ (Nat.cast_pos.mpr hs.card_pos)] at h
  by_contra! hn
  have hb : s.card < 2 * B.card := by
    have ht := card_filter_add_card_filter_not (s := s) (fun i => f i ≤ 2*r)
    unfold B
    omega
  have hb' : B.Nonempty := card_pos.mp (by omega)
  have hh : ∑ _i ∈ B, 2*r < ∑ i ∈ s, f i :=
    (sum_lt_sum_of_nonempty hb' fun i hi => lt_of_not_ge (mem_filter.mp hi).2).trans_le
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => hf i)
  rw [sum_const, nsmul_eq_mul] at hh
  have hh' : (s.card : ℝ) < 2 * B.card := by exact_mod_cast hb
  linarith only [h, hh, mul_le_mul_of_nonneg_left hh'.le hr]

variable {p n : ℕ} [Fact p.Prime] {P r : ℝ}

def goodSamples (M : V p n → Mat p n) (D : Finset (V p n)) (c : ZMod p)
    (U : Submodule (ZMod p) (V p n)) (L : U →ₗ[ZMod p] Mat p n) (r : ℝ) (v : U) :=
  (reps D c v.val).filter fun x => rk (sampleMat M c x - L v) ≤ 4 * r

lemma many_samples (M : V p n → Mat p n) (D : Finset (V p n)) (c : ZMod p)
    (U : Submodule (ZMod p) (V p n)) (L : U →ₗ[ZMod p] Mat p n) (hP : 2 ≤ P)
    (hu : (Fintype.card (V p n) : ℝ) ≤ P * Fintype.card U)
    (hr : ∀ v : U, (Fintype.card (V p n) : ℝ)^3 ≤ P * (reps D c v.val).card)
    (hL : (𝔼 v : U, loss (sampleMat M c) (reps D c v.val) (L v)) ≤ r) :
    (Fintype.card (V p n) : ℝ)^4 ≤
      4 * P^2 * (univ.sigma (goodSamples M D c U L r)).card := by
  let f (v : U) := loss (sampleMat M c) (reps D c v.val) (L v)
  let A := univ.filter (fun v : U => f v ≤ 2*r)
  let B := goodSamples M D c U L r
  let N := (Fintype.card (V p n) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have h0 : 0 < P := by linarith
  have ha : (Fintype.card U : ℝ) ≤ 2 * A.card := by
    have h := half_small univ_nonempty f (fun _ => expect_nonneg fun _ _ => rk_nonneg _) hL
    rw [card_univ] at h
    exact_mod_cast h
  have h1 (v : U) (hv : v ∈ A) : N^3 ≤ P * (2 * (B v).card) := by
    have hn : (reps D c v.val).Nonempty := by
      by_contra! he
      have h := hr v
      rw [he, card_empty, Nat.cast_zero, mul_zero] at h
      exact (pow_pos hN 3).not_ge h
    have h := half_small hn (fun x => rk (sampleMat M c x - L v)) (fun _ => rk_nonneg _)
      (show f v ≤ 2*r from (mem_filter.mp hv).2)
    rw [show 2 * (2*r) = 4*r by ring] at h
    exact (hr v).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h) h0.le)
  have h2 := sum_le_sum h1
  rw [sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum] at h2
  rw [card_sigma, Nat.cast_sum]
  change N^4 ≤ 4 * P^2 * ∑ v, ((B v).card : ℝ)
  calc
    _ = N * N^3 := by ring
    _ ≤ P * (2 * A.card) * N^3 :=
      mul_le_mul_of_nonneg_right (hu.trans (mul_le_mul_of_nonneg_left ha h0.le)) (by positivity)
    _ = 2*P*(A.card*N^3) := by ring
    _ ≤ 2*P*(P*(2 * ∑ v ∈ A, ((B v).card : ℝ))) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 4*P^2 * ∑ v ∈ A, ((B v).card : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg fun _ =>
      Nat.cast_nonneg _) (by positivity)

end
end GreenDilation
