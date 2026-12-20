import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Weighted

/- Uniform small-modulus estimate on the whole prime interval.
   The dyadic normalization is adapted from
   PortWangSieveS1BaseCountLowerPremise/Combination.lean
   (Goldbach-Proofs contributors, Apache-2.0). -/
noncomputable section
namespace L2cCurve
open Finset Filter WangSieve Goldbach.Dyadic2k.HighModulus
open Dyadic2k.RI (oddModuli oddTotientMass)

theorem low_expansion {N k D : ℕ} {w : Weight}
    (hD : D ≤ lowCutoff k) (hs : ∀ d, w d ≠ 0 → Odd d ∧ d ≤ D ∧ Nat.Coprime N d) :
    FIGold.upperSum N w =
      (N:ℝ) * oddTotientMass D w +
        weightedError (FIGold.smallMods k N) w (progressionError N) := by
  rw [FIGold.upper_expansion N D _ (fun d hd =>
    ⟨(hs d hd).1,(hs d hd).2.1⟩)]
  congr 1
  change weightedError (oddModuli D) w (progressionError N) = _
  let S := (oddModuli D).filter (Nat.Coprime N)
  have hsub : S ⊆ FIGold.smallMods k N := by
    intro d hd
    obtain ⟨hd,hc⟩ := mem_filter.mp hd
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hd).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu.trans hD⟩,(mem_filter.mp hd).2⟩,hc⟩
  trans weightedError S w (progressionError N)
  · symm
    apply sum_subset (filter_subset _ _)
    intro d hd hn
    have hw : w d = 0 := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hd,(hs d h).2.2⟩)
    rw [hw,zero_mul]
  · apply sum_subset hsub
    intro d hd hn
    have hw : w d = 0 := by
      by_contra h
      obtain ⟨ho,hu,hc⟩ := hs d h
      have hl := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
      exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu⟩,ho⟩,hc⟩)
    rw [hw,zero_mul]

theorem low_block_scale {N k : ℕ} (hN : 1 < N) (hl : 2^k ≤ 2*N) (hu : N ≤ 2^k) :
    Goldbach.Dyadic2k.HighModulus.scale k ≤ 4 * base N := by
  have hn : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have h := mul_le_mul_of_nonneg_right (sing_half N) (Nat.cast_nonneg N (α := ℝ))
  refine (FIGold.upper_scale_le hN hl hu).trans ?_
  unfold base
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [h]) hn.le

theorem low_any (hgrh : DirichletGRH) {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D : ℕ, D ≤ ⌊(N:ℝ)^(499/1000:ℝ)⌋₊ →
      ∀ w : Weight, (∀ n, |w n| ≤ 1) →
        (∀ n, w n ≠ 0 → Odd n ∧ n ≤ D ∧ Nat.Coprime N n) →
        |FIGold.upperSum N w - (N:ℝ)*oddTotientMass D w| ≤ e * base N := by
  have he' : 0 < e/4 := by positivity
  filter_upwards [FIGold.upper_clog_tendsto.eventually (FIGold.low_estimate hgrh 0 _ he'),
    eventually_gt_atTop 1] with N hap hN heven D hD w hb hs
  obtain ⟨hl,hu⟩ := FIGold.upper_clog_bounds hN
  have hd : D ≤ lowCutoff (Nat.clog 2 N) := hD.trans
    (Nat.floor_mono (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)))
  have h₁ := hap N heven hl hu w (fun d _ => by simpa using hb d)
  have h₂ := mul_le_mul_of_nonneg_left (low_block_scale hN hl hu) he'.le
  rw [low_expansion hd hs,add_sub_cancel_left]
  exact h₁.trans (h₂.trans_eq (by ring))

theorem low_full (hgrh : DirichletGRH) {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ w : Weight, (∀ n, |w n| ≤ 1) →
      (∀ n, w n ≠ 0 → Nat.Coprime N n) →
      (∀ n, w n ≠ 0 → Odd n ∧ (n:ℝ) ≤ (N:ℝ)^(0.4949:ℝ)) →
      |FIGold.upperSum N w - (N:ℝ)*oddTotientMass ⌊(N:ℝ)^(0.4949:ℝ)⌋₊ w| ≤ e * base N := by
  filter_upwards [low_any hgrh he,eventually_ge_atTop 1] with N h hN hev w hb hc hs
  exact h hev _ (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hN : (1:ℝ) ≤ N) (by norm_num))) w hb
    (fun n hn => ⟨(hs n hn).1,Nat.le_floor (hs n hn).2,hc n hn⟩)

end L2cCurve
end
