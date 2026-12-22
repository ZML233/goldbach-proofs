import Conjectures.TriangleLogSaving.Je05.Red
import Conjectures.TriangleLogSaving.Je05.Main

namespace Je05
open Finset

/-- same as `Fz` of the certificates -/
def FzG (a b c x : ℕ) : ℤ :=
  (∑ i ∈ range 173, K x i) - Aw a * K x a - Aw b * K x b - Aw c * K x c

lemma FzG_cast (a b c x : ℕ) : (FzG a b c x : ℝ) =
    (∑ i ∈ range 173, (K x i : ℝ)) - Aw a * K x a - Aw b * K x b - Aw c * K x c := by
  unfold FzG
  push_cast
  ring

theorem core1_of_certs
    (hNo : ∀ (pa pb k : ℕ), ((pa = 1 ∧ pb = 2 ∧ k = 0) ∨ (pa = 0 ∧ pb = 2 ∧ k = 1) ∨
      (pa = 0 ∧ pb = 1 ∧ k = 2)) → ∀ (y : ℕ), y < 171 → ∀ (e : ℕ), e < 173 → prt e = k →
      ∀ (x : ℕ), x < 171 → FzG (pt y pa) (pt y pb) e x ≠ 0)
    (hU : ∀ (pa pb k : ℕ), ((pa = 1 ∧ pb = 2 ∧ k = 0) ∨ (pa = 0 ∧ pb = 2 ∧ k = 1) ∨
      (pa = 0 ∧ pb = 1 ∧ k = 2)) → ∀ (y : ℕ), y < 171 → ∀ (z : ℕ), z ∈ cl (pt y pa) →
      meets (pt z k) (pt y pb) = true → ∀ (e : ℕ), e < 173 → prt e = k → pt z k ≠ e →
      ∀ (s : ℝ), ((range 171).filter (fun x => (FzG (pt y pa) (pt y pb) (pt z k) x : ℝ) +
        s * ((K x e : ℝ) - K x (pt z k)) = 0)).card ≤ 3) :
    Core1Prop := by
  intro e he Bad hB heB hpw d δ hδ htot hc
  have hD : (Delta : ℝ) ≠ 0 := by unfold Delta; norm_num
  obtain ⟨pa, pb, k, y, hcase, hy, hek, hform⟩ :=
    core1_reduce e he Bad hB heB hpw d δ hδ htot hc
  rcases hform with hF | ⟨z, hz, hm, hzne, τ, hF⟩
  · have hemp : (range 171).filter (fun x => d x = 0) = ∅ := by
      rw [filter_eq_empty_iff]
      intro x hx hdx
      have hx' := mem_range.1 hx
      have h1 := hF x hx'
      rw [← FzG_cast, hdx, mul_zero] at h1
      have h2 := (mul_eq_zero.1 h1.symm).resolve_left hδ
      exact hNo pa pb k hcase y hy e he hek x hx' (by exact_mod_cast h2)
    rw [hemp, card_empty]
    exact Nat.zero_le _
  · refine le_trans (card_le_card ?_) (hU pa pb k hcase y hy z hz hm e he hek hzne (τ / δ))
    intro x hx
    rw [mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have h1 := hF x (mem_range.1 hx.1)
    rw [← FzG_cast, hx.2, mul_zero] at h1
    have h2 : δ * ((FzG (pt y pa) (pt y pb) (pt z k) x : ℝ) +
        τ / δ * ((K x e : ℝ) - K x (pt z k))) = 0 := by
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ τ hδ]
      exact h1.symm
    exact (mul_eq_zero.1 h2).resolve_left hδ

end Je05
