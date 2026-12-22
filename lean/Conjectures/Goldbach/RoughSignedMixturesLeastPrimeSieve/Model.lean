import Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve.Apx

noncomputable section
open Finset
open scoped Classical

namespace QMix

private theorem weighted_bound {k : ℕ} {c : Fin k → ℝ} {a : Fin k → Fin k → ℝ}
    {v : ℝ} (hv : 0 ≤ v) (hc : (∑ i, |c i|) ≤ 1)
    (ha : ∀ i j, |a i j| ≤ v) :
    |∑ i, ∑ j, c i * c j * a i j| ≤ v := by
  calc
    _ ≤ ∑ i, ∑ j, |c i| * |c j| * v := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro i _
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro j _
      rw [abs_mul, abs_mul]
      gcongr
      exact ha i j
    _ = (∑ i, |c i|) * (∑ j, |c j|) * v := by
      simp only [sum_mul, mul_sum]
      exact sum_comm
    _ ≤ 1*1*v := by
      gcongr
    _ = v := by ring

private theorem model_expand {N p k : ℕ} (s c : Fin k → ℝ) :
    Model N p s c = ∑ i, ∑ j, c i * c j * MainPair N p (s i) (s j) := by
  unfold Model V MainPair
  simp only [pow_two, sum_mul, mul_sum]
  rw [sum_comm (s := range (N+1))]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro r _
  ring

theorem model_bound {N p k : ℕ} {s c : Fin k → ℝ} {B : ℝ} (g : Good N)
    (hp : p ∈ P N) (hf : Fit N p s c) (hB : 1 ≤ B)
    (hm : ∀ u v : ℝ, adm N p u → adm N p v → Match N p u v B) :
    |D s c| ≤ 1 ∧
    Model N p s c ≤ Y N * L N / ((p:ℝ)-2) * (D s c + B * Err N) := by
  refine ⟨?_, ?_⟩
  · unfold D
    apply weighted_bound zero_le_one hf.1
    intro i j
    rw [abs_of_nonneg (le_min (hf.2 i).1 (hf.2 j).1)]
    exact (min_le_left _ _).trans (adm.le g (hf.2 i))
  let K := Y N * L N / ((p:ℝ)-2)
  have hK : 0 ≤ K := by
    have := ypositive g
    have := g.logpos
    have := ppm hp
    unfold K
    positivity
  have hErr : 0 ≤ Err N := by
    have := g.A1
    unfold Err
    positivity
  have h := weighted_bound (c := c)
    (a := fun i j => MainPair N p (s i) (s j) - K * min (s i) (s j))
    (show 0 ≤ K * (B * Err N) by positivity) hf.1
    (fun i j => hm (s i) (s j) (hf.2 i) (hf.2 j))
  have heq : Model N p s c - K * D s c =
      ∑ i, ∑ j, c i * c j * (MainPair N p (s i) (s j) - K * min (s i) (s j)) := by
    rw [model_expand, D]
    simp only [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [← heq] at h
  change Model N p s c ≤ K * (D s c + B * Err N)
  linarith [le_abs_self (Model N p s c - K * D s c)]

end QMix
