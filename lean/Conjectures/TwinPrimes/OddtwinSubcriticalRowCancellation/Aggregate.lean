import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.Rect

namespace SubCompress
open Hat Finset
open scoped Classical

private lemma uniform_sum {F : Type} [Field F] (A : ℝ) {m : ℕ}
    (Q : Fin m → ℝ → ℕ → Fˣ → Polynomial F → ℝ)
    (hQ : ∀ i, ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |Q i κ n s h| ≤ A) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |∑ i, Q i κ n s h| ≤ m*A := by
  induction m with
  | zero =>
    refine ⟨1, one_pos, fun _ _ _ => Filter.Eventually.of_forall fun _ _ _ _ => ?_⟩
    simp
  | succ m ih =>
    obtain ⟨u, hu, h₀⟩ := hQ 0
    obtain ⟨v, hv, h₁⟩ := ih (fun i => Q i.succ) (fun i => hQ i.succ)
    refine ⟨min u v, lt_min hu hv, fun κ hκ hk => ?_⟩
    obtain ⟨hu', hv'⟩ := le_min_iff.mp hk
    filter_upwards [h₀ κ hκ hu', h₁ κ hκ hv'] with n hn hn' s h hh
    rw [Fin.sum_univ_succ, Nat.cast_succ]
    exact (abs_add_le _ _).trans ((add_le_add (hn s h hh) (hn' s h hh)).trans_eq
      (by ring))

set_option maxHeartbeats 800000 in
lemma van_grid {F : Type} [Field F] {H : ℝ → ℕ → Fˣ → Polynomial F → ℝ}
    (C : ℝ) (hC : 0 < C)
    (h : ∀ M : ℕ, 100 ≤ M →
      ∃ P Q : Fin M → ℝ → ℕ → Fˣ → Polynomial F → ℝ,
        H = (fun κ n s h => ∑ i, (P i κ n s h + Q i κ n s h)) ∧
        (∀ i, Vanish (P i)) ∧
        (∀ i, ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
          ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |Q i κ n s h| ≤ C/(M:ℝ)^2 + ε)) :
    Vanish H := by
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (max (100:ℝ) (4*C/ε))
  obtain ⟨hM₁, hM₂⟩ := max_lt_iff.mp hM
  have hM₀ : 0 < (M:ℝ) := by linarith
  obtain ⟨P, Q, heq, hp, hq⟩ := h M (by exact_mod_cast hM₁.le)
  obtain ⟨u, hu, hu'⟩ := van_sum P hp _ (half_pos hε)
  obtain ⟨v, hv, hv'⟩ := uniform_sum (C/(M:ℝ)^2 + ε/(4*M)) Q
    (fun i => hq i _ (by positivity))
  refine ⟨min u v, lt_min hu hv, fun κ hκ hk => ?_⟩
  obtain ⟨huκ, hvκ⟩ := le_min_iff.mp hk
  filter_upwards [hu' κ hκ huκ, hv' κ hκ hvκ] with n hn hn' s h hh
  have hcost : (M:ℝ)*(C/(M:ℝ)^2 + ε/(4*M)) ≤ ε/2 := by
    rw [div_lt_iff₀ hε] at hM₂
    calc
      _ = C / (M:ℝ) + ε / 4 := by field_simp
      _ ≤ ε/4 + ε/4 := add_le_add (by
        rw [div_le_iff₀ hM₀]
        linarith only [hM₂]) le_rfl
      _ = ε/2 := by ring
  simp only [heq, sum_add_distrib]
  exact (abs_add_le _ _).trans ((add_le_add (hn s h hh)
    ((hn' s h hh).trans hcost)).trans_eq (add_halves ε))

end SubCompress
