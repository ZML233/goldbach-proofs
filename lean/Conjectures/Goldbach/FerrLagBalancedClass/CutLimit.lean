import Conjectures.Goldbach.FerrLagBalancedClass.CutPhysical
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.EdgeLimitBounds

/- As in Goldbach Proofs EdgeLimit, use the full periods in a dyadic block.
   The prime endpoints must be selected anew for each residue class. -/
noncomputable section
open Filter
namespace LagBalanced.Pivot

theorem limit {Q d : ℕ} [NeZero Q] [NeZero d]
    (ho : Odd Q) (hp : 2^d ≡ 1 [MOD Q]) (hd₂ : 2 ∣ d) (ht₃ : 3 ∣ Q)
    (h : FittedWheel Q d ht₃) : OrderedEstimate := by
  have hQ := NeZero.pos Q
  have hd := NeZero.pos d
  let c : ℝ := 0.0005 / (4 * Q * (2 * (d:ℝ))^5)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp h
  filter_upwards [Five.Line.edge_rounding Q d K] with n hr he r hr₀ hne
  let L := Nat.log 2 n / 20
  let T := n / (2*Q)
  let m := L / d
  obtain ⟨hk, ht, hm, ha, hlog, hn, hl, hs, hcost, ht', hm'⟩ := hr
  have : NeZero T := ⟨ht.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  have hready : Good Q T d m ht₃ := hK T hk m ha hlog
  have hn' : (n:ℝ) ≤ 4 * Q * (T:ℝ) := by exact_mod_cast ht'
  have hl' : (L:ℝ) ≤ 2 * d * (m:ℝ) := by exact_mod_cast hm'
  calc
    _ ≤ c * (4 * Q * (T:ℝ)) * (2 * d * (m:ℝ))^5 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hn' hc.le)
        (pow_le_pow_left₀ (by positivity) hl' 5) (by positivity) (by positivity)
    _ = 0.0005 * (T:ℝ) * (m:ℝ)^5 := by
      unfold c
      field_simp
    _ ≤ ordered n L r := physical n Q T d m L r ho hp hd₂ ht₃ hready hr₀ hne he hn hl hs hcost


end LagBalanced.Pivot
