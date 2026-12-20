import Conjectures.BenGreen.U4Dilation.Many
import Conjectures.BenGreen.U4Dilation.Peaks
import Conjectures.BenGreen.U4Dilation.SmallGraph

namespace GreenDilation
noncomputable section
open Finset
open scoped Classical BigOperators

variable {X : Type} [Fintype X] [Nonempty X] [DecidableEq X] {K : ℝ}

omit [Nonempty X] in
lemma count_flip (H : Finset X) (B : X → Finset X) :
    ∑ h ∈ H, ((univ.filter fun m => h ∈ B m).card : ℝ) =
      ∑ m, ((H.filter fun h => h ∈ B m).card : ℝ) := by
  simp only [← sum_boole]
  rw [sum_comm]

lemma prune_rows (hk : 2 ≤ K) {H : Finset X} (B : X → Finset X)
    (hH : (Fintype.card X : ℝ) ≤ K * H.card)
    (hB : ∀ m, K^50 * (B m).card ≤ (Fintype.card X : ℝ)) :
    ∃ H' ⊆ H, (Fintype.card X : ℝ) ≤ K^2 * H'.card ∧
      ∀ h ∈ H', K^40 * (univ.filter fun m => h ∈ B m).card ≤ (Fintype.card X : ℝ) := by
  let N := (Fintype.card X : ℝ)
  let f (h : X) := ((univ.filter fun m => h ∈ B m).card : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have h0 : 0 < K := by linarith
  have hn := dense_ne hH
  have h1 : K^50 * (∑ h ∈ H, f h) ≤ N*N := by
    unfold f
    rw [count_flip, mul_sum]
    have ht (m : X) : K^50 * ((H.filter fun h => h ∈ B m).card : ℝ) ≤ N := by
      have hs : (H.filter fun h => h ∈ B m) ⊆ B m := fun _ h => (mem_filter.mp h).2
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hs))
        (by positivity)).trans (hB m)
    exact (sum_le_sum (s := univ) fun m _ => ht m).trans_eq (by
      rw [sum_const,nsmul_eq_mul,card_univ])
  have h2 : (𝔼 h ∈ H, f h) ≤ N / K^49 := by
    rw [expect_eq_sum_div_card, div_le_div_iff₀ (Nat.cast_pos.mpr hn.card_pos) (by positivity)]
    apply le_of_mul_le_mul_left _ h0
    calc
      _ = K^50 * ∑ h ∈ H, f h := by ring
      _ ≤ N * N := h1
      _ ≤ N * (K * H.card) := mul_le_mul_of_nonneg_left hH hN.le
      _ = _ := by ring
  let A := H.filter fun h => f h ≤ 2 * (N / K^49)
  have ha : (H.card : ℝ) ≤ 2 * A.card := by
    exact_mod_cast half_small hn f (fun _ => Nat.cast_nonneg _) h2
  refine ⟨A, filter_subset _ _, ?_, ?_⟩
  · refine hH.trans ((mul_le_mul_of_nonneg_left ha h0.le).trans ?_)
    rw [← mul_assoc, sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk h0.le) (by positivity)
  intro x hx
  have hle : f x ≤ 2 * (N / K^49) := (mem_filter.mp hx).2
  refine (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ K^40)).trans ?_
  have ht : 2 ≤ K^9 := hk.trans (base_le hk (by decide))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (by positivity :
    0 ≤ N / K^49)) (by positivity : 0 ≤ K^40)).trans_eq (by field_simp; rfl)

lemma dense_columns (hk : 2 ≤ K) {H : Finset X} (S : X → Finset X)
    (hH : (Fintype.card X : ℝ) ≤ K^2 * H.card)
    (hS : ∀ h ∈ H, (Fintype.card X : ℝ) ≤ K * (S h).card) :
    ∃ A : Finset X, (Fintype.card X : ℝ) ≤ K^4 * A.card ∧
      ∀ m ∈ A, (Fintype.card X : ℝ) ≤ K^4 * (H.filter fun h => m ∈ S h).card := by
  let N := (Fintype.card X : ℝ)
  let d (m : X) := ((H.filter fun h => m ∈ S h).card : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have h0 : 0 < K := by linarith
  have h1 : N * N ≤ K^3 * (∑ m, d m) := by
    have hh : ∑ m, d m = ∑ h ∈ H, ((S h).card : ℝ) := by
      simp only [d, ← sum_boole]
      rw [sum_comm]
      simp
    have ht := sum_le_sum hS
    rw [sum_const,nsmul_eq_mul,← mul_sum] at ht
    rw [hh]
    calc
      _ ≤ K^2 * H.card * N := mul_le_mul_of_nonneg_right hH hN.le
      _ = K^2 * (H.card * N) := by ring
      _ ≤ K^2 * (K * ∑ h ∈ H, ((S h).card : ℝ)) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by ring
  have h2 : 2 * (K^4)⁻¹ ≤ 𝔼 m, d m / N := by
    rw [Fintype.expect_eq_sum_div_card, ← sum_div]
    change _ ≤ (_ / N) / N
    rw [div_div, le_div_iff₀ (by positivity)]
    calc
      _ ≤ K * (K^4)⁻¹ * (K^3 * ∑ m, d m) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hk (by positivity)) h1
          (by positivity) (by positivity)
      _ = _ := by field_simp
  have hl (m : X) : d m / N ≤ 1 :=
    (div_le_one hN).mpr (Nat.cast_le.mpr (card_le_univ _))
  have hd := dense_high _ (by positivity) hl h2
  rw [inv_mul_le_iff₀ (by positivity)] at hd
  refine ⟨_,hd,fun m hm => ?_⟩
  have hm' : (K^4)⁻¹ ≤ d m / N := (mem_filter.mp hm).2
  rw [le_div_iff₀ hN, inv_mul_le_iff₀ (by positivity)] at hm'
  exact hm'

end
end GreenDilation
