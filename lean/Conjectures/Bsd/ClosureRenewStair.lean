import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Use the supporting lines for H on a uniform mesh. Changes of slope telescope, so the error is bounded by the mesh times an endpoint difference. -/

theorem Conjectures.Bsd.ClosureRenewStair : (by classical exact ∀ {L : Type*} [LE L] {a b : L} {P : L → Prop} {h K : ℝ} (d e : ℝ → L → ℝ) (m H : ℝ → ℝ) (hi : ℝ → L), 0 ≤ h → 0 ≤ K → P a → P b → (∀ {x y : L}, P x → P y → x ≤ y → ∀ t : ℝ, ∃ z, P z ∧ e t y - e t x ≤ K * (d t z - d t x)) → (∀ t : ℝ, P (hi t)) → (∀ t : ℝ, a ≤ hi t) → (∀ t : ℝ, hi t ≤ b) → (∀ s t : ℝ, s ≤ t → hi t ≤ hi s) → (∀ t : ℝ, ∀ {z : L}, P z → d t z - d t a ≤ H t) → Filter.Tendsto H Filter.atTop (nhds 0) → (∀ s t : ℝ, d s (hi t) - d s a = H t + (t - s) * m t) → (∀ s t : ℝ, s ≤ t → e s (hi s) - e s a ≤ e t (hi s) - e t a + h * ((t - s) * m s)) → ∀ t : ℝ, e t b - e t a ≤ h * H t) := by
  classical
  intro L _ a b P h K d e m H hi hh hK ha hb control hp hlo hhi hreverse hcap hlim hline hstep
  let G := fun s => e s (hi s) - e s a - h * H s
  have touch (t : ℝ) : d t (hi t) - d t a = H t := by
    simpa using hline t t
  have bound {x y : L} (hx : P x) (hy : P y) (hle : x ≤ y) (t : ℝ) :
      e t y - e t x ≤ K * (H t - (d t x - d t a)) := by
    obtain ⟨z, hz, hz'⟩ := control hx hy hle t
    exact hz'.trans (mul_le_mul_of_nonneg_left (by linarith only [hcap t hz]) hK)
  have step (s t : ℝ) (hst : s ≤ t) :
      G s ≤ G t + h * (t - s) * (m s - m t) := by
    have hv := bound (hp t) (hp s) (hreverse s t hst) t
    rw [touch] at hv
    have hw := hcap s (hp t)
    rw [hline] at hw
    have hu := mul_le_mul_of_nonneg_left hw hh
    dsimp only [G]
    linarith only [hv, hu, hstep s t hst]
  have chain (s r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
      G s ≤ G (s + n * r) + h * r * (m s - m (s + n * r)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      have hv := step (s + n * r) (s + (n + 1 : ℝ) * r) (by linarith only [hr])
      linarith only [ih, hv]
  have inc (s t : ℝ) (hst : s ≤ t) : G s ≤ G t := by
    by_contra! bad
    have hgap : 0 < G s - G t := sub_pos.mpr bad
    obtain ⟨n, hn⟩ := exists_nat_gt (h * (t - s) * (m s - m t) / (G s - G t))
    have hn' : h * (t - s) * (m s - m t) < ((n : ℝ) + 1) * (G s - G t) :=
      (div_lt_iff₀ hgap).mp (lt_trans hn (lt_add_one _))
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    have hv := chain s ((t - s) / (n + 1 : ℝ)) (div_nonneg (sub_nonneg.mpr hst) hpos.le) (n+1)
    have heq : s + ((n+1 : ℕ) : ℝ) * ((t-s)/(n+1 : ℝ)) = t := by
      rw [Nat.cast_succ, mul_div_cancel₀ _ hpos.ne']
      ring
    rw [heq] at hv
    have hw : h * ((t-s) / (n+1:ℝ)) * (m s - m t) < G s - G t := by
      rw [← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ hpos, mul_comm (G s - G t)]
      exact hn'
    linarith only [hv, hw]
  intro s
  have hzero : G s ≤ 0 := by
    have lim : Filter.Tendsto (fun t => (K - h) * H t) Filter.atTop (nhds 0) := by
      simpa using hlim.const_mul (K - h)
    apply ge_of_tendsto lim
    filter_upwards [Filter.eventually_ge_atTop s] with t hst
    apply (inc s t hst).trans
    dsimp only [G]
    have hv := bound ha (hp t) (hlo t) t
    linarith only [hv]
  have hv := bound (hp s) hb (hhi s) s
  rw [touch] at hv
  dsimp only [G] at hzero
  linarith only [hv, hzero]

