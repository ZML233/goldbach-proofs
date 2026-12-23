import Mathlib

namespace BinMax
open Set Filter

theorem grid_argmax (f : ℝ → ℝ) (score : ℕ → ℕ → ℝ) (θ : ℝ) (k : ℕ → ℕ)
    (hfc : ContinuousOn f (Icc 0 1)) (ht : θ ∈ Icc 0 1)
    (huniq : ∀ x ∈ Icc 0 1, x ≠ θ → f x < f θ)
    (approx : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ j ≤ n, |score n j - f ((j : ℝ) / n)| < ε)
    (hmax : ∀ n, k n ≤ n ∧ ∀ j ≤ n, score n j ≤ score n (k n)) :
    Tendsto (fun n => (k n : ℝ) / n) atTop (nhds θ) := by
  let j (n : ℕ) := ⌊θ * (n : ℝ)⌋₊
  have hj (n : ℕ) : j n ≤ n := Nat.floor_le_of_le <| mul_le_of_le_one_left (by positivity) ht.2
  have hgrid (n a : ℕ) (ha : a ≤ n) : (a : ℝ) / n ∈ Icc (0 : ℝ) 1 := by
    by_cases h : n = 0
    · simp [h]
    · have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      exact ⟨by positivity, (div_le_one hp).mpr (by exact_mod_cast ha)⟩
  have hjlim : Tendsto (fun n : ℕ => (j n : ℝ) / n) atTop (nhds θ) :=
    (tendsto_nat_floor_mul_div_atTop ht.1).comp tendsto_natCast_atTop_atTop
  have fjlim : Tendsto (fun n : ℕ => f ((j n : ℝ) / n)) atTop (nhds (f θ)) :=
    (hfc θ ht).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
      ⟨hjlim, Eventually.of_forall fun n => hgrid n _ (hj n)⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let B : Set ℝ := Icc 0 1 ∩ {x | ε ≤ dist x θ}
  by_cases hn : B.Nonempty
  · have hc : IsCompact B := isCompact_Icc.inter_right (isClosed_le continuous_const
        (continuous_id.dist continuous_const))
    obtain ⟨y, hy, hymax⟩ := hc.exists_isMaxOn hn (hfc.mono fun x hx => hx.1)
    have hlt : f y < f θ := huniq y hy.1 (by
      intro e
      have hd : ε ≤ dist y θ := hy.2
      simp [e, not_le.mpr hε] at hd)
    let δ := (f θ - f y) / 4
    have hd : 0 < δ := by dsimp [δ]; linarith
    filter_upwards [approx δ hd, fjlim.eventually (lt_mem_nhds (show f θ - δ < f θ by linarith))] with n ha hb
    by_contra! far
    have hm : (k n : ℝ) / n ∈ B := ⟨hgrid n _ (hmax n).1, far⟩
    have hsmall : f ((k n : ℝ) / n) ≤ f y := hymax hm
    have h1 := (abs_lt.mp (ha (j n) (hj n))).1
    have h2 := (abs_lt.mp (ha (k n) (hmax n).1)).2
    have h3 := (hmax n).2 (j n) (hj n)
    change f θ - δ < f ((j n : ℝ) / n) at hb
    dsimp [δ] at h1 h2 hb
    linarith
  · exact Eventually.of_forall fun n => lt_of_not_ge fun h =>
      hn ⟨_, hgrid n _ (hmax n).1, h⟩

end BinMax
