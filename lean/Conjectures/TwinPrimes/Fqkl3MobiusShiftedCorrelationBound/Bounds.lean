import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Kl3Mill
theorem radius_bounds (p r : ℝ) (hp : 3 ≤ p) (hr : 17 ≤ r) :
    let l := 1/(p-1)
    let ρ := l + 3/20
    let δ := 21*l/(10*r)
    let X := r*δ
    let Y := (r-1)*δ
    let τ := 5*l/4
    0 < δ ∧ 0 < Y ∧ Y < X ∧ 2*l < X ∧ 6*l < X + 2*Y ∧
      l + max 0 (X-2*l) + max 0 (Y-2*l) < τ ∧
      X+τ < 3*ρ ∧ (X+τ)/p < 3*(3/(4*(p-1))) ∧
      τ/p < l ∧ τ < ρ ∧ ρ < l+1/4 ∧ p*l - ρ = 17/20 := by
  intro l ρ δ X Y τ
  have hr0 : 0 < r := by linarith
  have hp0 : 0 < p := by linarith
  have hs : 0 < p-1 := by linarith
  have hl : 0 < l := by unfold l; positivity
  have hpl : p*l = l+1 := by unfold l; field_simp; ring
  have hu : l ≤ 1/2 := by nlinarith
  have hd : 0 < δ := by unfold δ; positivity
  have hx : X = 21*l/10 := by unfold X δ; field_simp
  have hy : Y = X - δ := by unfold Y X; ring
  have hδ : 17*δ ≤ X := mul_le_mul_of_nonneg_right hr hd.le
  have hx' : max 0 (X-2*l) ≤ l/10 := max_le (by linarith) (by linarith)
  have hy' : max 0 (Y-2*l) ≤ l/10 := max_le (by linarith) (by linarith)
  have h3 : 3/(4*(p-1)) = 3/4*l := by unfold l; field_simp
  unfold τ ρ
  rw [h3, div_lt_iff₀ hp0, div_lt_iff₀ hp0]
  refine ⟨hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem gauge_decay {p : ℝ} (hp : 3 ≤ p) {m : ℕ} (hm : 1 ≤ m) :
    (m:ℝ)+1-17/20*p^m ≤ -(m:ℝ)/20-1/2 := by
  induction m, hm using Nat.le_induction with
  | base => rw [pow_one]; linarith
  | succ n hn ih =>
    have he : (3:ℝ) ≤ p^n := hp.trans (le_self_pow₀ (by linarith) (by omega))
    rw [pow_succ,Nat.cast_succ]
    nlinarith

end Kl3Mill
