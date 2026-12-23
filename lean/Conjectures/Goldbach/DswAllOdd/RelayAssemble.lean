import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Band
import Conjectures.Goldbach.DswAllOdd.RelayPrime
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Margin
import Conjectures.Goldbach.DswAllOdd.RelayRows
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Rect
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Assemble in CGandGameEngineLearner/goldbach-proofs.
-- Reuse the compatible small-band interface verified with DswResidual.


section
open scoped Classical Polynomial
open DswCubicOT.RoughDiscrepancy Filter FruitG1Affine.PrimeBand

namespace FruitG1Affine.Reduction

variable {F : Type} [Field F] [Fintype F] {τ δ : ℝ}

def Marked (F : Type) [Field F] [Fintype F] (τ δ a b l e : ℝ) : Prop :=
  Uniform F τ δ (fun κ n s h => Hat.D κ n s h
    (Zc n (1/3) (Set.Ico l e)) (Zc n (1/3) (Set.Ico a b)))

lemma of_vanish {f : ℝ → ℕ → Fˣ → Polynomial F → ℝ} (h : Hat.Vanish f) :
    Uniform F τ δ f := by
  intro ε hε
  obtain ⟨k, hk, h⟩ := h ε hε
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [h κ hκ hκk] with n hn s h hg _
  exact hn s h hg

lemma Uniform.add {f g : ℝ → ℕ → Fˣ → Polynomial F → ℝ}
    (hf : Uniform F τ δ f) (hg : Uniform F τ δ g) :
    Uniform F τ δ (fun κ n s h => f κ n s h + g κ n s h) := by
  intro ε hε
  obtain ⟨k, hk, hfk⟩ := hf (ε/2) (half_pos hε)
  obtain ⟨j, hj, hgj⟩ := hg (ε/2) (half_pos hε)
  refine ⟨min k j, lt_min hk hj, fun κ hκ hn => ?_⟩
  filter_upwards [hfk κ hκ (hn.trans (min_le_left _ _)),
    hgj κ hκ (hn.trans (min_le_right _ _))] with n h1 h2 s h hgood hs
  exact (abs_add_le _ _).trans ((add_le_add (h1 s h hgood hs)
    (h2 s h hgood hs)).trans_eq (add_halves ε))

private lemma z_split {a x b : ℝ} (ha : a < x) (hb : x < b) (n : ℕ) :
    Zc n (1/3) (Set.Ico a b) = fun m =>
      Zc n (1/3) (Set.Ico a x) m + Zc n (1/3) (Set.Ico x b) m := by
  funext m
  unfold Zc
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  dsimp only
  generalize (∑ i ∈ S, partWeight n m i) = t
  by_cases h : t < x
  · simp only [Set.mem_Ico, h.trans hb, h, not_le.mpr h, and_true,
      ite_false, add_zero]
  · have ht := le_of_not_gt h
    simp only [Set.mem_Ico, ha.le.trans ht, ht, h, true_and, and_false, ite_false, zero_add]

theorem marked_tiles (F : Type) [Field F] [Fintype F] (τ δ : ℝ) :
    Tiles (Marked F τ δ) := by
  constructor
  · intro a b l e h
    unfold Marked at h ⊢
    convert h using 1
    funext κ n s k
    unfold Hat.D
    rw [add_comm]
  · intro a x b l e ha hb h h'
    unfold Marked at h h' ⊢
    convert Uniform.add h h' using 1
    funext κ n s k
    rw [z_split ha hb, Compress.grid_add]

theorem marked_estimates (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    (τ δ : ℝ) : Estimates F τ δ (Marked F τ δ) := by
  have h2 : (2:F) ≠ 0 := by
    apply Ring.two_ne_zero
    intro he
    have hd := (FiniteField.even_card_iff_char_two (F := F)).mp he
    have ho' := Nat.odd_iff.mp ho
    omega
  constructor
  · intro r ha hb
    have hv := Rows.rows F h2 ha hb
    unfold Marked
    have eq :
        (fun κ n s h => Hat.D κ n (s : Fˣ) h
          (Zc n (1/3) (Set.Ico (1/3) (19/40))) (Zc n (1/3) (Set.Ico (1/3) r))) =
        (fun κ n s h => Hat.D κ n (s : Fˣ) h
          (Zc n (1/3) (Set.Ico (1/3) r)) (Zc n (1/3) mid)) := by
      funext κ n s h
      unfold Hat.D mid
      rw [add_comm]
    rw [eq]
    exact of_vanish hv
  · intro a b l e ha hab hb hl hle he hmin
    exact of_vanish (Rect.minimal F h2 ha hab hb hl hle he hmin)
  · intro h625 a b l e ha hab hal hbe hle he hw
    exact of_vanish (Rect.wedge F h625 ha hab hal hbe hle he hw)
  · intro a b l e ha hab hal hbe hle he hd
    exact of_vanish (Rect.wedge_char F (ringChar F) (odd_char_lower F ho) ha hab hal hbe hle he hd)
  · intro a b l e ha hab hb hl hle he hready
    exact rect_bound F ho ha hab hb hl hle he hready
  · intro a b l e ha hab hal hbe hle he h4 h9
    exact of_vanish (Margin.upper F ho ha hab hal hbe hle he h4 h9)

def CornerControl (F : Type) [Field F] [Fintype F] (τ δ : ℝ) : Prop :=
  ∃ ρ : ℝ, mesh τ ≤ ρ ∧ ρ < τ ∧ ρ ≤ 1/25 ∧ Corner (Marked F τ δ) (Fintype.card F) (ringChar F) ρ

theorem sieve_at (ho : Odd (Fintype.card F)) (ht : 0 < τ) (hd : 0 < δ)
    (hc : CornerControl F τ δ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (s : Fˣ) (h : Polynomial F),
      Good n s h → Small τ δ n h → rel n s h ≤ ε := by
  have H := (marked_estimates F ho τ δ).band (marked_tiles F τ δ) ho ht hd hc
  obtain ⟨k, hk, hpk⟩ := prime_to_mid F ho (ε/2) (half_pos hε)
  obtain ⟨j, hj, hm⟩ := H (ε/2) (half_pos hε)
  have hκ := lt_min hk hj
  filter_upwards [hpk (min k j) hκ (min_le_left _ _),
    hm (min k j) hκ (min_le_right _ _)] with n hn hn' s h hh hs
  exact (hn s h hh).trans ((add_le_add le_rfl (hn' s h hh hs)).trans_eq (add_halves ε))

theorem sieve_wide (ho : Odd (Fintype.card F)) (ht : critical (Fintype.card F) (ringChar F) < τ)
    (hd : 0 < δ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (s : Fˣ) (h : Polynomial F),
      Good n s h → Small τ δ n h → rel n s h ≤ ε := by
  have ht' : 0 < τ := by linarith [(critical_bounds (Fintype.card F) (ringChar F)).1]
  exact sieve_at ho ht' hd (corner_wide _ _ _ (odd_char_lower F ho) ht) ε hε

theorem sieve_of_corner (ho : Odd (Fintype.card F))
    (hc : ∀ τ δ : ℝ, 0 < τ → τ ≤ critical (Fintype.card F) (ringChar F) → 0 < δ → CornerControl F τ δ) :
    Sieved F := by
  intro τ ε δ ht he hd
  rcases lt_or_ge (critical (Fintype.card F) (ringChar F)) τ with hw | hw
  · exact sieve_wide ho hw hd ε he
  · exact sieve_at ho ht hd (hc τ δ ht hw hd) ε he

end FruitG1Affine.Reduction
end
