import Conjectures.TriangleLogSaving.Bi02.Bound
import Conjectures.TriangleLogSaving.Bi02.Growth
import Conjectures.TriangleLogSaving.Bi02.Series

/-!
# BI02. Total variation of the generalized prime-power weights

The common zero divisor gives a nonvanishing analytic quotient. Its logarithmic
derivative has logarithmic growth on a strip starting strictly between θ and 1/4.
Recover the coefficients at 4, move each integral to the left edge and exploit
the near-orthogonality of the first N frequencies over an interval of length N^6.
The coefficient gap converts the square bound into the required variation bound.
The argument in fact needs no additional hypothesis on the location of the zeros.
-/

open VariationBI

theorem Conjectures.TriangleLogSaving.Bi02 : (open scoped Classical in
RiemannHypothesis →
let d : (ℕ → Bool) → ℕ → ℕ := fun P n =>
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card
let A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)
let J : (ℕ → Bool) → ℂ → ℝ → ℂ := fun P s x => ((A P x - x : ℝ):ℂ)*(x:ℂ)^(-s-1)
let F : (ℕ → Bool) → ℂ → ℂ := fun P s =>
  s+s*(s-1)*(∫ x in Set.Ici (1:ℝ), J P s x)
let Z : ℂ → ℂ := fun s => if s = 1 then 1 else (s-1)*riemannZeta s
∀ (P : ℕ → Bool) (θ C : ℝ), 0 < θ → θ < 1/4 → 0 < C →
  (∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ C*x^θ) →
  (∀ s : ℂ, θ < s.re →
    MeasureTheory.IntegrableOn (J P s) (Set.Ici (1:ℝ)) ∧
    AnalyticAt ℂ (F P) s ∧ AnalyticAt ℂ Z s ∧
    analyticOrderAt (F P) s = analyticOrderAt Z s) →
  let L : ℕ → ℝ := fun n =>
    ∑ p ∈ Finset.Icc 2 n, if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0
  ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 2 ≤ N →
    (∑ n ∈ Finset.Icc 1 N, |L n - (ArithmeticFunction.vonMangoldt n : ℝ)|) ≤ B*Real.sqrt N) := by
  intro _ d A J F Z P θ C hθ hθ' hC hA hF
  let σ := (θ + 1/4) / 2
  have hσ : θ < σ := by unfold σ; linarith
  have hσ' : σ < 1/4 := by unfold σ; linarith
  obtain ⟨H, K, hK, hH, hb⟩ := growthBI P θ C σ hθ hθ' hC hA hF hσ hσ'
  obtain ⟨hsum, heq⟩ := seriesBI P θ C hθ hθ' hC hA H hH
  let D := fun s : ℂ => -(deriv H s / H s)
  have hd (s : ℂ) (hs : σ ≤ s.re) (_ : s.re ≤ 4) : DifferentiableAt ℂ D s := by
    obtain ⟨ha, hn, _⟩ := hH s (hσ.trans_le hs)
    exact (ha.deriv.differentiableAt.div ha.differentiableAt hn).neg
  have hg (s : ℂ) (hs : σ ≤ s.re) (hs' : s.re ≤ 4) : ‖D s‖ ≤ K * height |s.im| := by
    rw [show D s = -(deriv H s / H s) from rfl, norm_neg]
    exact hb s hs hs'
  exact variationBI P D σ K (hθ.trans hσ) hσ' hK hd hg hsum heq
