import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Bsd.ClosurePathAdvance : (by classical exact ∀ {P : ℝ → ℝ → Prop} {b g : ℝ → ℝ}, (∀ {t x : ℝ}, (∀ ε > 0, P t (x - ε)) → P t x) → (∀ {s x t y : ℝ}, 0 ≤ s → P s x → s ≤ t → y ≤ x + (t - s) * g s → P t y) → (∀ (s t : ℝ), 0 ≤ s → s ≤ t → b t ≤ b s + (t - s) * g t) → ∀ {s x t : ℝ}, 0 ≤ s → P s x → s ≤ t → P t (x + (b t - b s))) := by
  intro P b g close step hb s x t hs hp hst
  apply close
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 ((t-s)*(g t-g s)/ε))
  obtain ⟨hn0,hn1⟩ := max_lt_iff.mp hn
  let d := (t-s) / (n:ℝ)
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hst) hn0.le
  let u := fun k : ℕ => s + k*d
  have hu : ∀ k : ℕ, 0 ≤ u k := fun k => add_nonneg hs (mul_nonneg (Nat.cast_nonneg _) hd)
  have hu' (k : ℕ) : u (k+1) - u k = d := by unfold u; push_cast; ring
  have H (k : ℕ) : P (u k) (x + (b (u k)-b s) + d*(g s-g (u k))) := by
    induction k with
    | zero => simpa [u] using hp
    | succ k ih =>
      have hk : u k ≤ u (k+1) := sub_nonneg.mp (by rw [hu']; exact hd)
      apply step (hu k) ih hk
      have h := hb _ _ (hu k) hk
      rw [hu'] at h ⊢
      linarith
  have hut : u n = t := by
    unfold u d
    rw [mul_div_cancel₀ _ hn0.ne']
    ring
  have h := H n
  rw [hut] at h
  apply step (hs.trans hst) h (le_refl t)
  have hsmall : d * (g t-g s) < ε := by
    unfold d
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ hn0).mpr (by linarith [(div_lt_iff₀ hε).mp hn1])
  linarith
