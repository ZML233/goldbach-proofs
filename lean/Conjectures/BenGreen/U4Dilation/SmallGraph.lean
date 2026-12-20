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

lemma dense_ne {X : Type} [Fintype X] [Nonempty X] {S : Finset X} {A : ℝ}
    (h : (Fintype.card X : ℝ) ≤ A * S.card) : S.Nonempty := by
  by_contra! he
  rw [he, card_empty, Nat.cast_zero, mul_zero] at h
  exact (by positivity : (0:ℝ) < Fintype.card X).not_ge h

lemma restrict_pairs {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {D : Finset X} {φ : X → Y} {T : Finset (X × Y)} (ht : T ⊆ pairs D φ) :
    ∃ S ⊆ D, pairs S φ = T := by
  refine ⟨D.filter (fun x => (x,φ x) ∈ T), filter_subset _ _, ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hx).2
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (ht hz)
    exact mem_pairs (mem_filter.mpr ⟨hx,hz⟩)

theorem peak_chunk (hp : 5 ≤ p) {g : V p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    (hq : 2 ≤ q) (D : Finset (V p n)) (φ : V p n → V p n)
    (hd : (Fintype.card (V p n) : ℝ) ≤ q * D.card)
    (hφ : ∀ x ∈ D, q⁻¹ ≤ ‖wigner g x (φ x)‖) :
    ∃ S ⊆ D, Chunk (q^128) S φ := by
  have h0 : 0 < q := by linarith
  obtain ⟨T,hT,ht,hdiff⟩ := PFRLogM.Inverse.bsg (S := pairs D φ) ((dense_ne hd).image (fun x => (x,φ x)))
    (by positivity) (graph_energy hp hg hq D φ hd hφ)
  obtain ⟨S,hS,rfl⟩ := restrict_pairs hT
  rw [card_pairs, card_pairs] at ht
  rw [card_pairs] at hdiff
  have hsize : (Fintype.card (V p n) : ℝ) ≤ q^128 * S.card := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4), inv_mul_le_iff₀ (by positivity)] at ht
    calc
      _ ≤ q * (q^9 * ((S.card : ℝ) * 4)) := hd.trans (mul_le_mul_of_nonneg_left ht h0.le)
      _ = (4*q^10) * S.card := by ring
      _ ≤ (q^2*q^10) * S.card := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by nlinarith only [hq]) (by positivity)) (by positivity)
      _ ≤ _ := by
        rw [← pow_add]
        exact mul_le_mul_of_nonneg_right (base_pow hq (by decide)) (by positivity)
  refine ⟨S,hS,dense_ne hsize, hsize,hdiff.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [inv_pow, div_inv_eq_mul, ← pow_mul]
  have h14 : (16384:ℝ) ≤ q^14 := by convert two_pow_le hq 14 using 1; norm_num
  refine (mul_le_mul_of_nonneg_right h14 (by positivity : 0 ≤ q^(9*10))).trans ?_
  rw [← pow_add]
  exact base_pow hq (by decide)

end
end GreenDilation
