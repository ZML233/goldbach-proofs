import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.GeometryBase

namespace Drift.Geom
open Finset

private def start (W : ℕ) (c : ℤ) : ℕ := (c - 10*W).toNat

private theorem covered {W y : ℕ} {c r : ℤ} (hr : r ≤ 10*W) (hy : near r c y) :
    start W c ≤ y ∧ y ≤ start W c + 100*W := by
  unfold near at hy
  unfold start
  omega

/-- Each positive layer consists of at most two bands per shift index. -/
theorem cover {t : ℕ} {X : ℤ} {C : ℕ → ℤ} (h : Scale t X C) :
    ∃ B : Finset ℕ, B.card * 101 ≤ t^5 ∧
      ∀ (i : ℕ), i < 64*t^2 → ∀ y : ℕ, band (2^(t^2)) X C i (y : ℤ) →
        ∃ b ∈ B, b ≤ y ∧ y ≤ b+100*2^(t^2) := by
  let W : ℕ := 2^(t^2)
  let d (j : ℕ) (s : ℤ) := C j + 2^j*s*W
  let pair (j : ℕ) (s : ℤ) : Finset ℕ := {start W (X + d j s), start W (X - d j s)}
  let layer (j : ℕ) := (Icc (-10:ℤ) 10).biUnion (pair j)
  let P := (range (64*t^2)).biUnion layer
  refine ⟨insert (start W X) P, ?_, ?_⟩
  · have hs (j : ℕ) : (layer j).card ≤ 42 := by
      unfold layer
      apply card_biUnion_le.trans
      have ha := sum_le_card_nsmul (Icc (-10:ℤ) 10) (fun s => (pair j s).card) 2
        (fun _ _ => card_le_two)
      rw [Int.card_Icc] at ha
      exact ha
    have hp : P.card ≤ 64*t^2*42 := by
      unfold P
      apply card_biUnion_le.trans
      have ha := sum_le_card_nsmul (range (64*t^2)) (fun j => (layer j).card) 42
        (fun j _ => hs j)
      rw [card_range, smul_eq_mul] at ha
      exact ha
    have hu := card_insert_le (start W X) P
    have hc := h.cost
    omega
  · intro i hi y hy
    have hw := h.width
    cases i with
    | zero =>
      exact ⟨_, mem_insert_self _ _, covered le_rfl hy⟩
    | succ j =>
      obtain ⟨s, hs, hpos | hneg⟩ := hy
      · refine ⟨start W (X + d j s), mem_insert_of_mem ?_, covered (by omega) hpos⟩
        exact mem_biUnion.mpr ⟨j, mem_range.mpr (by omega),
          mem_biUnion.mpr ⟨s, hs, mem_insert_self _ _⟩⟩
      · refine ⟨start W (X - d j s), mem_insert_of_mem ?_, covered (by omega) hneg⟩
        exact mem_biUnion.mpr ⟨j, mem_range.mpr (by omega),
          mem_biUnion.mpr ⟨s, hs, mem_insert_of_mem (mem_singleton_self _)⟩⟩

/-- In the unshifted positive band, take a point congruent to one modulo 210. -/
theorem level_one {t : ℕ} {X : ℤ} {C : ℕ → ℤ} (h : Scale t X C) :
    ∃ y : ℕ, Source y ∧ band (2^(t^2)) X C 1 y := by
  let z := X + C 0
  have hz : 0 ≤ z := by
    have hb := h.bottom
    have hf := h.floor 0 (Nat.zero_le _)
    have hg := h.zone
    have hw : (100 : ℤ) ≤ 2^(t^2) := by exact_mod_cast h.width
    unfold z
    omega
  let y := (z.toNat / 210) * 210 + 1
  refine ⟨y, ⟨?_, ?_⟩, 0, by decide, Or.inl ?_⟩
  · unfold y
    omega
  · rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
    have hm : y % 105 = 1 := by unfold y; omega
    rw [hm]
    decide
  · simp only [pow_zero, mul_zero, zero_mul, add_zero]
    change near (3 * ((2^(t^2) : ℕ) : ℤ)) z y
    have hw := h.width
    unfold near y
    omega

end Drift.Geom
