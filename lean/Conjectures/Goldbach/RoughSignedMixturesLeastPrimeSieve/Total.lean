import Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve.Row
import Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve.Counts
import Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve.Budget

noncomputable section
open Finset Filter
open scoped Classical
namespace QMix


theorem total : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 4 ≤ N → Even N →
    ∀ (k : ℕ) (s c : ℕ → Fin k → ℝ), (∀ p ∈ P N, Fit N p (s p) (c p)) →
    (∑ p ∈ P N, max (Actual N p (s p) (c p) / Y N - D (s p) (c p) / ((p:ℝ)-2)) 0) ≤
      C * cost N := by
  obtain ⟨C,hc,hz⟩ := z_estimate
  obtain ⟨B₀,hb₀,hpair⟩ := pairing
  obtain ⟨J,hj,hcount⟩ := counts
  let B := B₀+C
  have hb : 1 ≤ B := by unfold B; linarith
  have h0 := SelTr.sPos 1
  refine ⟨(18+4*B)*J + 128*C^2*J/SelTr.S 1 + 128/SelTr.S 1, by positivity, ?_⟩
  apply eventually_atTop.1
  filter_upwards [hz,small C hc,log_lim.eventually (eventually_ge_atTop 1)] with N hz' hs hl
  intro hn he k s c hf
  have g : Good N := ⟨hn,he,hl⟩
  obtain ⟨hi,ht,hp⟩ := hcount N g
  apply le_trans _ (budget g hj hb hc hi ht hp)
  refine sum_le_sum fun p h => row g hc (hz' g) (hs g) h (hf p h) hb ?_
  exact hpair N C g hc (hz' g) (hs g).coeff p h

end QMix
