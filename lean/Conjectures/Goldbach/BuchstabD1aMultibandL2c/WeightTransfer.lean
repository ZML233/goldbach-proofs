import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Compare

/- The shorter upper tail controls the defect of the lower seed.
   The proof takes limits in N first, then in the common tolerance k. -/
noncomputable section
namespace L2cCurve
open Finset Filter WangSieve Dyadic2k.RI
open private WangSieve.upper_ready from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Sieve
open scoped Topology

variable {X : ℕ → Finset ℕ} {T : ℕ → ℕ → ℝ} {a b : Weight}
  {k η z g V θ : ℝ} {N : ℕ} {u : Bool} {P : ℕ → ℝ}

theorem ratio_split (hN : 1 < N) (hη : η ≤ z) :
    densityRatio z N * base N = (N:ℝ) *
      (rosserDensityProduct (primeSet η N) * rosserDensityProduct (band η z N)) := by
  rw [density_split hN.le hη,densityRatio_eq hN]

theorem priced_main (hN : 1 < N) (hv : ValidR g u) (hη : η ≤ cutR g)
    (hV : 0 ≤ V) (hp : 0 ≤ P N) (hk : 0 < k) (hs : SeedPair η k N a b)
    (hr : Along u (densityLimit (cutR g) * rawR N η θ g u)
        (changed u (feeR g u) k * rosserDensityProduct (band η (cutR g) N))) :
    Along u (mainValue P V N θ b (tail N η (cutR g) θ u))
      (V * P N * densityRatio (cutR g) N * basic u (feeR g u) k /
        densityLimit (cutR g) * base N) := by
  have hd : 0 < densityLimit (cutR g) := actual.limit_pos _ hv.bounds.1
  exact scale_basic hV (Nat.cast_nonneg N) hp (ratio_split hN hη)
    (basic_bound hd (density_nonneg η N) (density_band_nonneg _ _ _) (feeR_nonneg hv)
      hk hs.massU hs.massV hr)

theorem priced_loss (hN : 1 < N) (hη : η ≤ 6/1000)
    (hV : 0 ≤ V) (hp : 0 ≤ P N) (hk : 0 < k) (hs : SeedPair η k N a b)
    (hr : oddTotientMass ⌊(N:ℝ)^(25/1000:ℝ)⌋₊ (corr N η) ≤
      rosserDensityProduct (band η (6/1000) N) * (upperThree + k)) :
    mainValue P V N (25/1000) b (corr N η) - mainValue P V N (25/1000) a (corr N η) ≤
      V * P N * densityRatio (6/1000) N * loss upperThree k * base N :=
  scale_loss hV (Nat.cast_nonneg N) hp (density_band_nonneg _ _ _) upperThree_pos hk
    hs.massL hs.massU hs.massLU (ratio_split hN hη) hr

private theorem guard (h : u = false → Dist X T P V (6/1000) (25/1000) true)
    (hk : 0 < k) (hη : 0 < η) (hsmall : η < 1/10^10) :
    ∀ᶠ N : ℕ in atTop, u = false → Even N → ∀ a : Weight, Seed η N a →
      |weighted X T N a (corr N η) - mainValue P V N (25/1000) a (corr N η)| ≤ k * base N := by
  by_cases hu : u = false
  · have hs : η < min (6/1000) (1/10^10) := lt_min (hsmall.trans (by norm_num)) hsmall
    exact (h hu η hη hs k hk).mono fun _ ht _ => ht
  exact Eventually.of_forall fun _ h' => (hu h').elim

theorem transfer : Transfer := by
  intro X T P V p₀ g θ u hv hθ hV hP _ hready hdist hcorr e he
  obtain ⟨hz,hz',_,_⟩ := hv.bounds
  have hd : 0 < densityLimit (cutR g) := actual.limit_pos _ hz
  have hzt : cutR g < θ :=
    lt_of_le_of_lt ((min_le_right _ _).trans (by linarith [hv.1] : g/2 ≤ g)) hθ
  have hr := densityRatio_tendsto hz (hz'.trans (by norm_num))
  have hc := densityRatio_tendsto (by norm_num : (0:ℝ) < 6/1000) (by norm_num)
  obtain ⟨k,hk,hmodel⟩ := choose_model u V (feeR g u) upperThree hd hP hr hc he
  obtain ⟨η,hη,hsmall,hs⟩ := small_seed hk hz
  have hηz := (lt_min_iff.mp hsmall).1.le
  have htiny := (lt_min_iff.mp hsmall).2
  have hηc : η ≤ 6/1000 := htiny.le.trans (by norm_num)
  filter_upwards [hmodel,hs,hready,hdist η hη hsmall k hk,guard hcorr hk hη htiny,
    rowR_eventually (sub_pos.mpr hθ) hk hv,WangSieve.upper_ready hz.le hzt,lower_ready hz hzt,
    WangSieve.upper_ready (by norm_num : (0:ℝ) ≤ 6/1000) (by norm_num : (6:ℝ)/1000 < 25/1000),
    band_upper_mass (by norm_num : (0:ℝ) < 6/1000)
      (by norm_num : (6:ℝ)/1000*3 < 25/1000) hk,
    eventually_gt_atTop 1] with N htarget hseed hready' hd' hc' hprice hup hlo hcmp hcost hN
  intro heven
  obtain ⟨a,b,hpair⟩ := hseed
  obtain ⟨hp,hT⟩ := hready' heven
  have hb := base_pos universal_half hN
  have hmain := priced_main hN hv hηz hV hp hk hpair (hprice η θ (by linarith))
  have herr := hd' heven b hpair.upper
  refine along_trans ?_ htarget
  cases u
  · have he₁ := hc' rfl heven b hpair.upper
    have he₂ := hc' rfl heven a hpair.lower
    have hloss := priced_loss hN hηc hV hp hk hpair (hcost η)
    have heq : cutR g = 7/100 := (fullR (hv.2.2 rfl)).1
    have hl := hlo η
    rw [heq] at hl
    have hx := lower_compare hN.le (hηz.trans hz') hT hpair hl (hcmp η)
    rw [← heq] at hx
    exact model_lower hb hx herr he₁ he₂ hmain hloss
  · have hx := upper_compare hN.le hηz hz' hT hpair (hup η)
    exact model_upper (C := densityRatio (6/1000) N) (w := upperThree) hb hx herr hmain

end L2cCurve
end
