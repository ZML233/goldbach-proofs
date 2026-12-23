import Conjectures.TriangleLogSaving.By12.Layout
import Conjectures.TriangleLogSaving.By12.Split
import Conjectures.TriangleLogSaving.By12.Frame
import Conjectures.TriangleLogSaving.By12.Color
import Conjectures.TriangleLogSaving.By12.EnergyBound
import Conjectures.TriangleLogSaving.By12.Density

noncomputable section
namespace BY
open scoped Classical
open Finset

variable {r k n m d : ℕ}

private theorem cancel_mass_eq (P : Finset ℕ) (s : ℕ) :
    mass P s = (P.card.descFactorial s : ℝ) := by
  unfold mass Pick
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]

private theorem cancel_mass (P : Finset ℕ) (s d : ℕ) (hk : 2*(s+d) ≤ P.card) :
    mass P s * (P.card / (2:ℝ))^d ≤ mass P (s+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hm : (P.card : ℝ) / 2 ≤ ((P.card - (s+d) : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
      exact_mod_cast (show P.card ≤ (P.card - (s+d)) * 2 by omega)
    have hs : mass P (s+d+1) = mass P (s+d) * ((P.card - (s+d) : ℕ) : ℝ) := by
      rw [cancel_mass_eq, cancel_mass_eq, Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
    rw [pow_succ, ← mul_assoc, ← Nat.add_assoc, hs]
    exact mul_le_mul (ih (by omega)) hm (by positivity) (Nat.cast_nonneg _)

private theorem cancel_block (w : Layout m d → Lab r) (hw : arranged w)
    (t : Pick (Q n) d) {A : ℝ} (hA : Energy (Q n) m A) :
    |∑ y : Pick (Q n) m, ∑ x : Pick (Q n) m, ∑ z : Pick (Q n) m,
       if Function.Injective (lay x z y t) then word w (fun i => (lay x z y t i).val) else 0|
       ≤ (4:ℝ)^m * A := by
  obtain ⟨f, g, h, hf, hg, hh, he⟩ := word_factor w hw t
  simp_rw [he]
  simpa only [boxSum, mul_sum] using box_le hA f g h hf hg hh

private theorem cancel_one {v : Fin k → Lab r} (hv : witness v m)
    (hk : 2*k ≤ (Q n).card) {A R : ℝ} (hA : Energy (Q n) m A) (hR : 0 < R)
    (h : (4:ℝ)^m * A ≤ ((Q n).card / (2:ℝ))^(3*m) * ((m:ℝ)*R)^(2*m)) :
    |corr (Q n) v| ≤ ((m:ℝ)*R)^(2*m) := by
  obtain ⟨hle, w, hw, he⟩ := split_word hv n
  have hp : 0 < mass (Q n) k := by
    rw [cancel_mass_eq]
    exact_mod_cast (Nat.descFactorial_pos.mpr (show k ≤ (Q n).card by omega))
  have hm := cancel_mass (Q n) (k-3*m) (3*m) (by omega)
  rw [Nat.sub_add_cancel hle] at hm
  unfold corr
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm _ (mass (Q n) k), he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _t : Pick (Q n) (k-3*m), (4:ℝ)^m * A :=
      sum_le_sum fun t _ => cancel_block w hw t hA
    _ = mass (Q n) (k-3*m) * ((4:ℝ)^m * A) := by
      rw [sum_const, nsmul_eq_mul, card_univ, mass]
    _ ≤ mass (Q n) (k-3*m) * (((Q n).card / (2:ℝ))^(3*m) * ((m:ℝ)*R)^(2*m)) :=
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hm (by positivity)

theorem can_cancel (hs : Sieve) (c η : ℝ) (hc : 0 < c) (he : 0 < η)
    (hh : η < 1/2) (t : ℝ) (ht : 0 < t) :
    ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → valid c η n k →
      ∃ R : ℝ, 0 < R ∧ (k:ℝ) * R ≤ t ∧ ∀ r : ℕ, Cancel n k r R := by
  obtain ⟨C, hC, hA⟩ := energy_bound hs he
  obtain ⟨N, hN⟩ := saving c η C hc he hh hC t ht
  refine ⟨N, fun n k hn hv => ?_⟩
  obtain ⟨hn1, hk, R, hR, htR, hb⟩ := hN n k hn hv
  refine ⟨R, hR, htR, fun r v m hm hw => ?_⟩
  have hmk := (split_word hw n).1
  exact cancel_one hw hk (hA n m hn1) hR (hb m hm (by omega))

end BY
end
