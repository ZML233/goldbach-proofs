import Mathlib

theorem Conjectures.Bsd.ClosureExtrealEnergyArithmetic : (by
  classical
  exact
    let nn : WithTop ℝ → ENNReal := WithTop.map Real.toNNReal;
        (∀ (a b : WithTop ℝ), a ≤ b → nn a ≤ nn b) ∧
        (∀ (a b : WithTop ℝ), 0 ≤ a → 0 ≤ b → nn (a + b) = nn a + nn b) ∧
        (∀ {a b c d : WithTop ℝ} {s : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
          a + b + (s : WithTop ℝ) ≤ c + d → a + b ≤ c + d →
            nn a + nn b + ENNReal.ofReal s ≤ nn c + nn d) ∧
        (∀ (x r l m n s t y : ℝ) (z : EReal),
          (((x + (s * l + s ^ 2 * n / 2)) + y * (r + s * m + t * l + s * t * n) : ℝ) : EReal) ≤
              z + (((s + y * t) * (l + y * m) + (s + y * t) ^ 2 * n / 2 : ℝ) : EReal) →
            (((x + (y * r - y ^ 2 * (t * m + t ^ 2 * n / 2))) : ℝ) : EReal) ≤ z)) := by
  let nn : WithTop ℝ → ENNReal := WithTop.map Real.toNNReal
  have mono : ∀ a b, a ≤ b → nn a ≤ nn b := by
    intro a b hab
    induction a with
    | top => rw [top_le_iff.mp hab]
    | coe a =>
      induction b with
      | top => exact le_top
      | coe b => exact WithTop.coe_le_coe.mpr (Real.toNNReal_le_toNNReal (WithTop.coe_le_coe.mp hab))
  have plus : ∀ a b, 0 ≤ a → 0 ≤ b → nn (a+b) = nn a + nn b := by
    intro a b ha hb
    induction a with
    | top => rw [WithTop.top_add]; exact (WithTop.top_add _).symm
    | coe a =>
      induction b with
      | top => rw [WithTop.add_top]; exact (WithTop.add_top _).symm
      | coe b =>
        rw [← WithTop.coe_add]
        unfold nn
        rw [WithTop.map_coe, WithTop.map_coe, WithTop.map_coe,
          Real.toNNReal_add (by exact_mod_cast ha) (by exact_mod_cast hb)]
        rfl
  refine ⟨mono, plus, ?_, ?_⟩
  · intro a b c d s ha hb hc hd h₁ h₂
    rw [← plus a b ha hb, ← plus c d hc hd]
    rcases le_total s 0 with h | h
    · rw [ENNReal.ofReal_eq_zero.mpr h, add_zero]
      exact mono _ _ h₂
    · have hs : (0 : WithTop ℝ) ≤ s := by exact_mod_cast h
      rw [show ENNReal.ofReal s = nn (s : WithTop ℝ) from rfl, ← plus _ _ (add_nonneg ha hb) hs]
      exact mono _ _ h₁
  · intro x r l m n s t y z h
    induction z with
    | bot => rw [EReal.bot_add, le_bot_iff] at h; exact (EReal.coe_ne_bot _ h).elim
    | top => exact le_top
    | coe z =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
      rw [EReal.coe_le_coe_iff]
      linarith only [h]
