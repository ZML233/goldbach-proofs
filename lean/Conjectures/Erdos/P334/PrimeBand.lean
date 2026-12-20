import Mathlib
import Main
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs
import Conjectures.Goldbach.KcTargetLem23CharacterSumsV2

/- Independent interface for the prime-band hypothesis in Proposition 3.3.
   The short prime-sum bridge below adapts cpow_It_exp and hypP_of_grh from
   Conjectures.Goldbach.KcTargetThm16Interval.BilinearSharp.Part1, lines 998–1003
   and 1384–1432, using the character-sum primitives of KcTargetLem23CharacterSumsV2.
   This avoids importing the unused rough Möbius and Perron modules.
   No assumption on the first bilinear coefficient is used. -/
namespace PD334

open Filter KcThm26 Complex

lemma cpow_It_exp (p : ℕ) (hp : 0 < p) (t : ℝ) :
    Complex.exp ((Real.log (p : ℝ) : ℂ) * (t : ℂ) * Complex.I) = (p : ℂ) ^ (I * (t : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne')]
  congr 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p)]
  ring

theorem hypP_of_grh (hGRH : Goldbach.GRH) (A₀ A₁ θ₂ : ℝ)
    (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (hθ₂' : θ₂ < 1 / 2) :
    ∃ N_P : ℕ, ∀ N : ℕ, N_P ≤ N → 3 ≤ N →
      ∀ lam₁ : ℝ, 6 * (A₁ + 4) * Real.log (Real.log (N : ℝ)) ≤ lam₁ →
        lam₁ ≤ (Real.log (N : ℝ)) ^ θ₂ → HypP N A₀ A₁ lam₁ := by
  have hGRH' : Goldbach.GRH := hGRH
  obtain ⟨C, hC, hb⟩ := KcCharacterSums.prime_interval_twist hGRH'
  set K : ℝ := A₀ + 4 with hKdef
  set D : ℝ := 4 * C * K ^ 2 with hDdef
  have hK : 0 < K := by rw [hKdef]; linarith
  have hD : 0 ≤ D := by rw [hDdef]; positivity
  have he : ∀ᶠ N : ℕ in atTop, max 5 (Real.sqrt D) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp he
  refine ⟨N₀, fun N hN hN3 lam₁ hlamlo hlamhi κ hκ hκhi _ χ hχ t ht P₀ hPlo hPhi u v hPu hvP => ?_⟩
  have hL5 : 5 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans (hN₀ N hN)
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hP0 : 0 ≤ P₀ := le_trans (by positivity) hPlo
  rcases lt_or_ge v u with hvu | huv
  · rw [Finset.Icc_eq_empty (by omega), Finset.filter_empty, Finset.sum_empty, norm_zero]
    positivity
  have hsD : Real.sqrt D ≤ Real.log (N : ℝ) := (le_max_right _ _).trans (hN₀ N hN)
  have hconst : 4 * C * K ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by
    have hh := Real.sq_sqrt hD
    dsimp [D] at hsD hh
    nlinarith [Real.sqrt_nonneg (4 * C * K ^ 2)]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hkreal : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hlamlo' : (A₁ + 4) / (1 - max ((1 + (1 / 2 : ℝ)) / 2) (5 / 6)) *
      Real.log (Real.log (N : ℝ)) ≤ lam₁ := by
    have hsimp : (A₁ + 4) / (1 - max ((1 + (1 / 2 : ℝ)) / 2) (5 / 6)) = 6 * (A₁ + 4) := by
      have hm : max ((1 + (1 / 2 : ℝ)) / 2) (5 / 6) = 5 / 6 := max_eq_right (by norm_num)
      rw [hm]; ring
    rwa [hsimp]
  have hp := KcCharacterFinal.parameter_bounds (β := (1 / 2 : ℝ)) (by norm_num) hA₀ hA₁ hθ₂' hL5
    hNpos rfl hlamlo' hlamhi hPlo hPhi hkreal hκhi
  have hell0 : 0 ≤ Real.log (6 * ((N * κ : ℕ) : ℝ) * P₀) := by
    simpa only [Nat.cast_mul] using hp.2.2.2.1
  have hell : Real.log (6 * ((N * κ : ℕ) : ℝ) * P₀) ≤ K * Real.log (N : ℝ) := by
    simpa only [Nat.cast_mul, K] using hp.2.2.2.2
  have hsum_eq : ∑ p ∈ (Finset.Icc u v).filter Nat.Prime,
        χ (p : ZMod (N * κ)) * ((p : ℂ) ^ (Complex.I * (t : ℂ))) =
      ∑ p ∈ (Finset.Icc u v).filter Nat.Prime,
        χ (p : ZMod (N * κ)) * Complex.exp ((Real.log (p : ℝ) : ℂ) * (t : ℂ) * Complex.I) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [cpow_It_exp p (Finset.mem_filter.mp hp).2.pos t]
  rw [hsum_eq]
  exact (hb (N * κ) χ hχ P₀ hp.2.1 u v huv hPu hvP.le t).trans
    (KcCharacterFinal.scalar_bound hC hK hL5 hA₁ hconst hp.1 hell0 hell (abs_nonneg t) ht)



theorem grh_input : Goldbach.GRH := by
  intro modulus _ character s hleft hright hz
  exact LFunction_eq_zero_re modulus character s hleft hright hz

theorem hypP_eventually (A₀ A₁ θ : ℝ) (h₀ : 0 < A₀) (h₁ : 0 < A₁)
    (hθ : θ < 1 / 2) :
    ∀ᶠ N : ℕ in atTop, ∀ w : ℝ,
      6 * (A₁ + 4) * Real.log (Real.log (N : ℝ)) ≤ w →
      w ≤ Real.log (N : ℝ) ^ θ → KcThm26.HypP N A₀ A₁ w := by
  obtain ⟨N₀, hp⟩ :=
    hypP_of_grh grh_input A₀ A₁ θ h₀ h₁ hθ
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 3] with N hN h3
  intro w hl hu
  exact hp N hN h3 w hl hu

/-- For the marked family it suffices to require a larger first-band constant. -/
theorem hypP_of_family (A₀ A₁ θ B : ℝ) (h₀ : 0 < A₀) (h₁ : 0 < A₁)
    (hθ : θ < 1 / 2) (hB : 6 * (A₁ + 4) ≤ B) :
    ∀ᶠ N : ℕ in atTop, ∀ (k : ℕ) (w : ℕ → ℝ), 1 ≤ k →
      Family N k w B θ → KcThm26.HypP N A₀ A₁ (w 1) := by
  have hl : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hypP_eventually A₀ A₁ θ h₀ h₁ hθ, hl] with N hp hlog
  intro k w hk hw
  rcases hw with ⟨hfirst, hlast, hsep⟩
  have hlow := (mul_le_mul_of_nonneg_right hB (Real.log_nonneg hlog)).trans hfirst
  have hpos : 0 ≤ w 1 :=
    le_trans (mul_nonneg (by linarith : 0 ≤ 6 * (A₁ + 4)) (Real.log_nonneg hlog)) hlow
  have hinc : ∀ j : ℕ, 1 ≤ j → j ≤ k → w 1 ≤ w j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hj ih =>
      intro hjk
      have hprev := ih (by omega)
      linarith [hsep j hj (by omega)]
  exact hp (w 1) hlow ((hinc k hk le_rfl).trans hlast)

end PD334
