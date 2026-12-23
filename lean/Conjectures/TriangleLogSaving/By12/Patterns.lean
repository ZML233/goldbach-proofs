import Conjectures.TriangleLogSaving.By12.Layout

noncomputable section
namespace BY
open scoped Classical
open Finset

variable {r k m : ℕ}

private theorem patterns_free {v : Fin k → Lab r} (hw : ¬ witness v m) :
    freeSet (univ.filter (fun u => 2*m ≤ freq v u)) := by
  intro u hu w hw'
  by_contra he
  apply hw
  refine ⟨u, (mem_filter.mp hu).2, ?_⟩
  have hf : 2*m ≤ freq v w := (mem_filter.mp hw').2
  have hmf : m ≤ freq v w := by omega
  refine hmf.trans (card_le_card ?_)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, by rw [(mem_filter.mp hi).2]; exact he⟩

private theorem patterns_few (v : Fin k → Lab r) (H : Finset (Lab r))
    (hH : ∀ u, u ∉ H → freq v u ≤ 2*m) :
    (univ.filter fun i => v i ∉ H).card ≤ 2*m * Fintype.card (Lab r) := by
  let s := univ.filter fun i => v i ∉ H
  refine (card_le_mul_card_image (f := v) s (2*m) ?_).trans
    (Nat.mul_le_mul_left _ (card_le_univ _))
  intro u hu
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
  refine le_trans ?_ (hH (v i) (mem_filter.mp hi).2)
  exact card_le_card (filter_subset_filter _ (subset_univ _))

-- Count pairs of a frequent label and an outside position in both orders.
private theorem patterns_half (v : Fin k → Lab r) (H : Finset (Lab r))
    (hc : H.card = sizeD r)
    (ht : ∀ u : Lab r, u ∉ H → 2 * (H.filter (fun w => touch w u ≠ 0)).card = sizeD r)
    (s : Finset (Fin k)) (hs : ∀ i ∈ s, v i ∉ H) :
    ∃ u ∈ H, s.card ≤ 2 * (s.filter fun i => touch u (v i) ≠ 0).card := by
  have hp : H.Nonempty := card_pos.mp (by rw [hc]; unfold sizeD; positivity)
  have he :
      (∑ u ∈ H, 2 * (s.filter fun i => touch u (v i) ≠ 0).card) =
      ∑ _u ∈ H, s.card := by
    rw [← mul_sum]
    change 2 * (∑ u ∈ H, (s.bipartiteAbove (fun w i => touch w (v i) ≠ 0) u).card) = _
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, mul_sum]
    calc
      _ = ∑ _i ∈ s, sizeD r := sum_congr rfl (fun i hi => ht (v i) (hs i hi))
      _ = _ := by rw [sum_const, sum_const, hc, smul_eq_mul, smul_eq_mul, mul_comm]
  exact exists_le_of_sum_le hp he.ge

theorem classify_word (hg : ∀ H : Finset (Lab r), freeSet H →
       H.card ≤ sizeD r ∧ (H.card = sizeD r → ∀ u : Lab r, u ∉ H →
          2 * (H.filter (fun w => touch w u ≠ 0)).card = sizeD r))
    (L : ℕ) (hL : 1 ≤ L) :
    ∃ T K : ℕ, 1 ≤ T ∧ ∀ k : ℕ, K ≤ k → ∀ v : Fin k → Lab r, active v →
      (∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ k ≤ T*m ∧ witness v m) ∨
      (∃ H : Finset (Lab r), H.card < sizeD r ∧ L * (univ.filter fun i => v i ∉ H).card ≤ k) ∨
      (∃ H : Finset (Lab r), H.card = sizeD r ∧
        ∃ s : ℕ, 1 ≤ s ∧ (univ.filter fun i => v i ∉ H).card = s ∧
          ∃ m : ℕ, m ≤ s ∧ s ≤ 2*m ∧ witness v m) := by
  let B := L * 2 * Fintype.card (Lab r)
  have hB : 0 < B := Nat.mul_pos (Nat.mul_pos hL (by decide)) Fintype.card_pos
  refine ⟨2*B, B, by omega, ?_⟩
  intro k hk v hv
  let m := k / B
  have hm : 1 ≤ m := Nat.div_pos hk hB
  by_cases hw : witness v m
  · refine Or.inl ⟨m, hm, Nat.div_le_self _ _, ?_, hw⟩
    have h₁ := Nat.mod_add_div k B
    have h₂ := Nat.mod_lt k hB
    have h₃ := Nat.le_mul_of_pos_right B hm
    rw [mul_assoc, two_mul]
    exact h₁.ge.trans (Nat.add_le_add_right (h₂.le.trans h₃) _)
  right
  let H := univ.filter (fun u => 2*m ≤ freq v u)
  have hf : freeSet H := patterns_free hw
  obtain ⟨hle, hfull⟩ := hg H hf
  rcases lt_or_eq_of_le hle with hc | hc
  · refine Or.inl ⟨H, hc, ?_⟩
    have hout : ∀ u, u ∉ H → freq v u ≤ 2*m := by
      intro u hu
      exact (not_le.mp (fun h => hu (mem_filter.mpr ⟨mem_univ _, h⟩))).le
    calc
      _ ≤ L * (2*m * Fintype.card (Lab r)) := Nat.mul_le_mul_left _ (patterns_few v H hout)
      _ = B * m := by unfold B; ac_rfl
      _ ≤ k := Nat.mul_div_le _ _
  let s := univ.filter fun i => v i ∉ H
  have hs : 1 ≤ s.card := by
    obtain ⟨i, j, hij⟩ := hv
    apply card_pos.mpr
    by_cases hi : v i ∈ H
    · exact ⟨j, mem_filter.mpr ⟨mem_univ _, fun hj => hij (hf _ hi _ hj)⟩⟩
    · exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨u, hu, hhalf⟩ := patterns_half v H hc (hfull hc) s (fun _ h => (mem_filter.mp h).2)
  let d := (s.filter fun i => touch u (v i) ≠ 0).card
  have hd : d ≤ neigh v u := card_le_card (filter_subset_filter _ (subset_univ _))
  have hfreq : 2*m ≤ freq v u := (mem_filter.mp hu).2
  have hdm : d ≤ m := le_of_not_gt (fun h => hw ⟨u, hfreq, h.le.trans hd⟩)
  exact Or.inr ⟨H, hc, s.card, hs, rfl, d, card_filter_le _ _, hhalf,
    u, (Nat.mul_le_mul_left 2 hdm).trans hfreq, hd⟩

end BY
end
