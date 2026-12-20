import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.Routing
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.CoreVolume
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.WeightTransfer
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MainPrice

/- Prime mass in the central interval is retained exactly until the
   limit. This avoids multiplying a prime number theorem error by an
   uncontrolled family of seed masses. -/
noncomputable section
namespace L2cCurve
open Finset Filter WangSieve L2cAlt Goldbach.Dyadic2k.HighModulus
open L2c07.Ordered (T P P_nn P_tendsto vol_nn)
open scoped Classical Topology

variable {l : Box} {g : ℝ} {u mix : Bool} {X : ℕ → Finset ℕ} {F : ℕ → ℝ}

theorem auxiliary_cap (h : Leaf l g u mix) (hu : u = false) :
    amount l (25/1000) ≤ 0.4949 := by
  have he : g + center l ≤ 0.595 := by
    cases h.mode with
    | low he => linarith only [he]
    | zone H he _ hc _ => linarith only [he,hc]
    | good H he _ hc _ => linarith only [he,hc]
    | bb H he _ hc _ => linarith only [he,hc]
  unfold amount
  linarith only [he,h.lower hu,(upper_total h.adm h.fine).2]

theorem priced_ready (l : Box) (hx : ∀ N, X N ⊆ primeInputs N)
    (hf : ∀ᶠ N in atTop, 0 ≤ F N) : Ready X (T l) F := by
  filter_upwards [hf] with N h _
  refine ⟨h,fun p hp => ⟨mem_range.mp (mem_filter.mp (hx N hp)).1,?_⟩⟩
  exact Nat.cast_nonneg _

theorem priced_limits (ha : Admissible l) :
    Tendsto (P l) atTop (𝓝 (vol l)) ∧
    Tendsto (corePrice l) atTop (𝓝 (0.99899 * vol l)) ∧
    Tendsto (rimPrice l) atTop (𝓝 (0.00101 * vol l)) := by
  have h : Tendsto (P l) atTop (𝓝 (vol l)) :=
    P_tendsto (fun _ _ h₁ h₂ h₃ => BB.Main.tendsto_marks h₁ h₂ h₃) ha.2.2
  have hc : Tendsto (corePrice l) atTop (𝓝 (0.99899 * vol l)) := volume_tendsto.mul h
  refine ⟨h,hc,?_⟩
  rw [show 0.00101 * vol l = vol l - 0.99899 * vol l by ring]
  exact h.sub hc

theorem all_prices (expand : ExpandBB) (hgrh : DirichletGRH) : Requested := by
  intro l g u mix h
  have hv : ValidR g u :=
    ⟨h.pos,by linarith only [h.cap],fun hu => by linarith only [h.lower hu]⟩
  have hg : g < g+0.000002 := by linarith
  have hn : 0 ≤ vol l := vol_nn h.adm.2.2
  obtain ⟨hp,hc,hr⟩ := priced_limits h.adm
  have aux (hu : u = false) := low_dists (u:=true) hgrh h.adm
    (by norm_num : (6:ℝ)/1000 ≤ 7/100) (auxiliary_cap h hu)
  cases mix with
  | false =>
    exact transfer hv hg zero_le_one hp hn
      (priced_ready l (fun _ => Subset.rfl) (Eventually.of_forall (P_nn l)))
      (main_dist hgrh h) (fun hu => (aux hu).1)
  | true =>
    have hv₀ : ∀ᶠ N : ℕ in atTop, 0 ≤ fraction N ∧ fraction N ≤ 1 :=
      ((volume_tendsto.eventually_const_le (by norm_num : (0:ℝ) < 0.99899)).and
        (volume_tendsto.eventually_le_const (by norm_num : (0.99899:ℝ) < 1)))
    have hr₀ : Ready remainder (T l) (rimPrice l) := by
      apply priced_ready l (fun _ => sdiff_subset)
      filter_upwards [hv₀] with N hN
      exact sub_nonneg.mpr (mul_le_of_le_one_left (P_nn _ _) hN.2)
    have hc₀ : Ready BB.Count.pool (T l) (corePrice l) := by
      apply priced_ready l BB.Count.pool_subset
      filter_upwards [hv₀] with N hN
      exact mul_nonneg hN.1 (P_nn _ _)
    change Estimate BB.Count.pool (T l) 0.99899 (vol l) g u ∧ _
    constructor
    · have h' := transfer hv hg zero_le_one hc (by positivity) hc₀
        (mixed_dist expand hgrh h) (fun hu => (aux hu).2)
      simpa only [Estimate,one_mul] using h'
    intro hv'
    let r := 0.49478 - center l
    have hc' : amount l (r+0.000002) ≤ 0.4949 := by
      unfold amount r
      linarith only [(upper_total h.adm h.fine).2]
    have hd := rim_dist (low_dists (u:=u) hgrh h.adm (min_le_left (7/100:ℝ) (r/2)) hc')
    have h' := transfer hv' (by linarith : r < r+0.000002) zero_le_one hr (by positivity) hr₀
      hd (fun hu => rim_dist (aux hu))
    simpa only [Estimate,one_mul] using h'

end L2cCurve
end
