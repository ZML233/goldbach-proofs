import Conjectures.BenGreen.U4Dilation.Moment
import Conjectures.BenGreen.U4Dilation.Energy

namespace GreenDilation
noncomputable section
open Finset
open scoped BigOperators Classical ComplexConjugate Pointwise
open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Reflect

variable {p n : ℕ} [Fact p.Prime] {q : ℝ}

lemma dense_high {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (hf : ∀ i, f i ≤ 1) (h : 2*t ≤ 𝔼 i, f i) :
    t * Fintype.card X ≤ ((univ.filter fun i => t ≤ f i).card : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card, le_div_iff₀ (by positivity)] at h
  let A := univ.filter fun i => t ≤ f i
  let B := univ.filter fun i => ¬ t ≤ f i
  have h1 : (∑ i ∈ A, f i) ≤ (A.card : ℝ) := by
    simpa using sum_le_sum (s := A) (fun i _ => hf i)
  have h2 : (∑ i ∈ B, f i) ≤ (Fintype.card X : ℝ) * t := by
    refine (sum_le_sum (s := B) fun i hi => (not_le.mp (mem_filter.mp hi).2).le).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ B) ht
  have he : (∑ i ∈ A, f i) + (∑ i ∈ B, f i) = ∑ i, f i :=
    sum_filter_add_sum_filter_not _ _ _
  change _ ≤ (A.card : ℝ)
  linarith only [h,h1,h2,he]

private lemma best_peak (hp : 5 ≤ p) {g : V p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    (m : V p n) : ∃ a, (∑ ξ, (‖wigner g m ξ‖^2)^2) ≤ ‖wigner g m a‖ := by
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun ξ => ‖wigner g m ξ‖) univ_nonempty
  refine ⟨a, ?_⟩
  calc
    _ ≤ ∑ ξ, (‖wigner g m ξ‖^2) * ‖wigner g m a‖ := by
      apply sum_le_sum
      intro ξ hξ
      rw [sq (‖wigner g m ξ‖^2)]
      have hl := sq_le (norm_nonneg _) (wigner_norm_le_one hg m ξ)
      exact mul_le_mul_of_nonneg_left (hl.trans (ha ξ hξ)) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (wigner_parseval_le_one hp hg m)

lemma peak_graph (hp : 5 ≤ p) {g : V p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    (hq : 2 ≤ q) (h : 2*q⁻¹ ≤ u3Avg g) :
    ∃ (D : Finset (V p n)) (φ : V p n → V p n),
      (Fintype.card (V p n) : ℝ) ≤ q * D.card ∧
      ∀ m ∈ D, q⁻¹ ≤ ‖wigner g m (φ m)‖ := by
  have h0 : 0 < q := by linarith
  choose φ hφ using best_peak hp hg
  let f (m : V p n) := ‖wigner g m (φ m)‖
  have hh : 2*q⁻¹ ≤ 𝔼 m, f m := by
    rw [moment hp] at h
    exact h.trans (expect_le_expect fun m _ => hφ m)
  have hd := dense_high f (by positivity) (fun m => wigner_norm_le_one hg m _) hh
  rw [inv_mul_le_iff₀ h0] at hd
  exact ⟨_, φ, hd, fun _ hm => (mem_filter.mp hm).2⟩

def rawFourth (f : V p n → ℂ) : ℝ :=
  ((((p : ℂ) ^ n) ^ (3 + 2 : ℕ))⁻¹ * ∑ x : V p n, ∑ h : Fin 4 → V p n, deriv4 f h x).re

theorem peak_rows (hp : 5 ≤ p) {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (hq : 2 ≤ q) (h : 4*q⁻¹ ≤ rawFourth f) :
    ∃ H : Finset (V p n), (Fintype.card (V p n) : ℝ) ≤ q * H.card ∧
    ∀ h ∈ H, ∃ (D : Finset (V p n)) (φ : V p n → V p n),
      (Fintype.card (V p n) : ℝ) ≤ q * D.card ∧
      ∀ m ∈ D, q⁻¹ ≤ ‖wigner (centeredDeriv f h) m (φ m)‖ := by
  have h0 : 0 < q := by linarith
  let u (a : V p n) := u3Avg (centeredDeriv f a)
  have he : 2 * (2*q⁻¹) ≤ 𝔼 a, u a := by
    rw [Fintype.expect_eq_sum_div_card, cardVR, div_eq_inv_mul, ← mul_assoc,
      show (2:ℝ)*2 = 4 by norm_num]
    exact h.trans_eq (avg_u3Avg_centeredDeriv_eq_u4 hp f).symm
  have hd := dense_high u (by positivity) (fun a => u3Avg_le_one (centeredDeriv_norm_le hf a)) he
  have hd' := (mul_le_mul_of_nonneg_right (by linarith [inv_pos.mpr h0] : q⁻¹ ≤ 2*q⁻¹)
    (Nat.cast_nonneg _)).trans hd
  rw [inv_mul_le_iff₀ h0] at hd'
  exact ⟨_,hd', fun _ ha => peak_graph hp (centeredDeriv_norm_le hf _) hq (mem_filter.mp ha).2⟩

end
end GreenDilation
