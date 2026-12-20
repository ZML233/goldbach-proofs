import Conjectures.Erdos.P451.Assembly
import Conjectures.Erdos.P451.Height

/-!
Erdős problem 451.

The Fourier and small-frequency strategy follows Adam Henriksson,
Short intervals for the prime avoidance problem of Erdős, Sections 2–4,
https://zenodo.org/records/25166155. For the height input we use the
uniform linear forms result in Conjectures.Erdos.P943.Part052, proved
in the verified community library. The lower band is removed by an
integer multiplier and only support is needed in the upper band.
-/

theorem Conjectures.Erdos.P451 : (
letI := Classical.propDecidable;
let nk (k : ℕ) : ℕ :=
  sInf {n : ℕ | 2 * k < n ∧ ∀ p : ℕ, Nat.Prime p → k < p → p < 2 * k →
    ¬ (p ∣ ∏ i ∈ Finset.Icc 1 k, (n - i))};
∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in Filter.atTop, (nk k : ℝ) ≤ Real.exp (ε * (k : ℝ))
) := by
  dsimp only
  intro ε hε
  filter_upwards [Erdos451.prime_avoidance Erdos451.height_bound ε hε] with k hk
  obtain ⟨n, hn, hp, hu⟩ := hk
  refine le_trans ?_ hu
  apply Nat.cast_le.mpr
  exact Nat.sInf_le ⟨hn, hp⟩
