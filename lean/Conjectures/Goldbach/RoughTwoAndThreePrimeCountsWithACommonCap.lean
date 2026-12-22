import Conjectures.Goldbach.RoughTwoAndThreePrimeCountsWithACommonCap.Bad
import Conjectures.Goldbach.RoughTwoAndThreePrimeCountsWithACommonCap.Compare
import Conjectures.Goldbach.RoughTwoAndThreePrimeCountsWithACommonCap.Dist

-- Uses the public least-prime layer theorem of allezgavin.
-- Vol by GPT-6.3 Astra and Sand by GPT-6.2 Sol in Codex.
open CapRow Finset Filter in
theorem Conjectures.Goldbach.RoughTwoAndThreePrimeCountsWithACommonCap : (by
  classical
  exact
    let a := fun j : ℕ => ∑ k ∈ Finset.Icc 1 j,
      (1:ℝ)/(2^(j-k+1)*(k:ℝ))
    let P := fun (m : ℕ) (t : ℝ) => ∑ j ∈ Finset.Icc 1 m,
      a j * t^(j+1)/((j:ℝ)+1)
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 4 ≤ M ∧ ∀ N ≥ M,
    ∀ (m : ℕ) (b : ℝ), 1 ≤ m → 1/3 ≤ b → b ≤ 2/5 →
    let t := 3-1/b
    let B := (Finset.Ico 2 N).filter (fun n : ℕ =>
      Squarefree n ∧ (n.primeFactors.card = 2 ∨ n.primeFactors.card = 3) ∧
      ∀ p ∈ n.primeFactors, (p:ℝ) ≤ (N:ℝ)^b)
    let X := Real.log (N:ℝ)*(B.card:ℝ)/(N:ℝ)
    P m t - ε ≤ X ∧ X ≤ P m t + t^(m+2)/((m:ℝ)+2) + ε) := by
  intro A P ε he
  let δ := min (ε/100) (1/100)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/100 := min_le_right ..
  have hε : δ ≤ ε/100 := min_le_left ..
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    ((bad_bound hd hd' hd).and (CapRow.dist hd))
  refine ⟨max 4 M,le_max_left ..,?_⟩
  intro N hN m b hm hb hb' t B X
  have hn : 4 ≤ N := (le_max_left ..).trans hN
  obtain ⟨⟨hs,he'⟩,hc⟩ := hM N ((le_max_right ..).trans hN)
  obtain ⟨hlo,hhi⟩ := sandwich hn hd hd' hs hb hb'
  obtain ⟨hp,hq⟩ := CapRow.compare hb hb' hm
  have hx := CapRow.shift hb hb' hd hd'
  have h₁ := (abs_le.mp (hc hn b (by linarith))).1
  have h₂ := (abs_le.mp (hc hn (b+δ) (by linarith))).2
  change poly m (3-1/b)-ε ≤ Real.log N*((base N b).card:ℝ)/(N:ℝ) ∧
    Real.log N*((base N b).card:ℝ)/(N:ℝ) ≤
      poly m (3-1/b)+(3-1/b)^(m+2)/((m:ℝ)+2)+ε
  constructor
  · linarith only [hlo,hp,h₁,hε,he]
  · linarith only [hhi,he',hq,hx,h₂,hε,he]
