import Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows.Inputs
import Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows.Count
import Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows.Inner
import Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows.Agg

noncomputable section
open Finset Filter
open scoped Classical
namespace Lay

theorem total :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ η K : ℝ, 0 < η → η ≤ 1/2 → 0 ≤ K →
    ∀ (W a b : ℝ → ℝ) (R : ℝ → ℝ → ℝ), Good K W a b R →
    (∀ p ∈ P N η, ∀ t ∈ I,
      |(p:ℝ) * B N W a b R p t - W (X N p) * max (t - (p:ℝ)^2/N) 0 / (1-X N p)
        - t * J a b R (X N p)| ≤ C * (1+K) / (η^2*L N)) ∧
    (lip K W → lip K a → lip K b → (∀ y ∈ I, lip K (fun x => R x y)) →
      ∀ t ∈ I, |(∑ p ∈ P N η, B N W a b R p t) -
          t * (∫ x in Set.Icc η (1/2), (W x / (1-x) + J a b R x) / x)| ≤
          C * (1+K) / (η^3*L N)) := by
  obtain ⟨C,hc,hN⟩ := inputs
  obtain ⟨N₀,h0⟩ := eventually_atTop.1 hN
  let D := 600*C^2
  have cp : 0 < C := by linarith
  have hd : 1 ≤ D := by unfold D; nlinarith
  have dp : 0 < D := by linarith
  refine ⟨D*(1+C)+1000*C,by positivity,N₀,?_⟩
  intro N hn _ η K he he' hk W a b R hw
  obtain ⟨h,hpi,hq,hs⟩ := h0 N hn
  have hl := h.lp
  have local_est (p : ℕ) (hp : p ∈ P N η) (t : ℝ) (ht : t ∈ I) :
      |(p:ℝ) * B N W a b R p t - W (X N p) * max (t - (p:ℝ)^2/N) 0 / (1-X N p)
        - t * J a b R (X N p)| ≤ D * (1+K) / (η^2*L N) := by
    have e₁ := raw_error h he he' hp hc hpi hw ht
    have e₂ := count_main h hc hpi he he' hp ht hw (mass_Q h he hs hp)
    have e₃ := inner_error h hc hq he he' hp hk hw
    have ea : 6*C / (η^2*L N) + 10*C^2 / (η*L N) + 500*C*(1+K)/(η^2*L N) ≤
        D*(1+K)/(η^2*L N) := by
      unfold D
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) hk,mul_nonneg
        (sub_nonneg.mpr (show C ≤ C^2 by nlinarith)) hk,
        mul_nonneg (sq_nonneg C) (sub_nonneg.mpr he')]
    have e₄ := mul_le_of_le_one_left (by positivity : 0 ≤ 500*C*(1+K)/(η^2*L N)) ht.2
    have te := (mul_le_mul_of_nonneg_left e₃ ht.1).trans e₄
    rw [← abs_of_nonneg ht.1,← abs_mul] at te
    obtain ⟨e1,e2⟩ := abs_le.mp e₁
    obtain ⟨e3,e4⟩ := abs_le.mp e₂
    obtain ⟨e5,e6⟩ := abs_le.mp te
    exact abs_le.mpr ⟨by linarith only [e1,e3,e5,ea], by linarith only [e2,e4,e6,ea]⟩
  constructor
  · intro p hp t ht
    exact (local_est p hp t ht).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)) (by positivity))
  · intro hW ha hb hR t ht
    exact aggregate h hc hd hpi hq he he' hk hw hW ha hb hR ht (mass_P h he hs)
      (fun p hp => local_est p hp t ht)

end Lay
