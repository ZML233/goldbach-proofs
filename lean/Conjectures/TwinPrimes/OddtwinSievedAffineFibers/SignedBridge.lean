import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Witness

section
open FruitG1Affine.Reduction

set_option maxHeartbeats 2000000 in
theorem FruitG1Affine.signed_of_sieve
    (hSieve : ∀ (F : Type) [Field F] [Fintype F], Odd (Fintype.card F) →
      (1087 ≤ Fintype.card F ∨ Fintype.card F = 625) → Sieved F) : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], Odd (Fintype.card F) → (1087 ≤ Fintype.card F ∨ Fintype.card F = 625) →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let near := fun (τ : ℝ) (n N m d : ℕ) =>
      0 < N ∧ N ≤ n ∧ n ≤ 2*N ∧ 2 ≤ m ∧ m ≤ N ∧ d < m ∧
      ∃ u v : ℝ, (1/3 ≤ u ∧ u ≤ v ∧ v ≤ 4*u-1 ∧ v ≤ (3-2*u)/5 ∧
        (if Fintype.card F = 625 then 1 ≤ 5*v-3*u else 3/8 ≤ v)) ∧
        |(d:ℝ)/N-u| ≤ τ ∧ |1-(m:ℝ)/N-v| ≤ τ
    let budget := fun n : ℕ =>
      let box := (Finset.range (2*n+1)).biUnion (fun i => (Finset.univ : Finset (Fin i → F)).image (enc i))
      let A := box.sup (fun T => (box.filter (fun K => K ∣ T^K.natDegree)).card)
      let B := box.sup (fun Z => (box.filter (fun K => K ∣ Z)).card)
      ((1+A : ℕ) : ℝ) * ((1+B : ℕ) : ℝ)
    let μ := fun Y : Polynomial F => UniqueFactorizationMonoid.moebius Y
    let raw := fun (N m d : ℕ) (g h T K : Polynomial F) =>
      (∑ J : Fin d → F, ∑ C : Fin (N-d) → F,
        if g ∣ T*K*(enc _ J * enc _ C)-h then (μ (enc _ C) : ℝ) else 0) / q^(N-m)
    let mass := fun (K : ℝ) (b n : ℕ) (η : ℝ) =>
      K*((n:ℝ)+1)^b*q^(η*(n:ℝ))*budget n
    ∀ τ ε η : ℝ, 0 < τ → 0 < ε → 0 < η →
      ∃ K : ℝ, ∃ b : ℕ, 0 < K ∧
        ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) (h : Polynomial F), good n s h →
          let cnt := ((Finset.univ : Finset (Fin n → F)).filter
            (fun x => Irreducible (enc n x) ∧ Irreducible (Polynomial.C (s:F)*enc n x+h))).card
          ∃ I : ℕ, ∃ (N m d : Fin I → ℕ) (g T L : Fin I → Polynomial F) (c : Fin I → ℝ),
            (∀ i, near τ n (N i) (m i) (d i) ∧ 2*d i ≤ N i ∧ (g i).Monic ∧ Squarefree (g i) ∧
              (g i).natDegree=m i ∧ IsCoprime (T i * L i) (g i) ∧ IsCoprime h (g i)) ∧
            (∑ i, |c i|) ≤ mass K b n η ∧ (∑ i, |c i|) ≤ mass K b n (1/100) ∧
            |(n:ℝ)^2 * (cnt:ℝ) / (q^n*sing h) - 1| ≤ ε +
              |∑ i, c i * raw (N i) (m i) (d i) (g i) h (T i) (L i)|) := by
  classical
  intro F _ _ ho hsize q series encode good near budget μ raw mass τ ε η hτ hε hη
  have hq : 2 < Fintype.card F := by omega
  let δ : ℝ := min η (1/100)
  have hδ : 0 < δ := lt_min hη (by norm_num)
  refine ⟨scale F, 2, scale_pos hq, ?_⟩
  filter_upwards [hSieve F ho hsize τ ε δ hτ hε hδ] with n hn
  intro s h hh cnt
  have hηb : allowance F n δ ≤ mass (scale F) 2 n η :=
    allowance_le hq n (min_le_left _ _)
  have hcap : allowance F n δ ≤ mass (scale F) 2 n (1/100) :=
    allowance_le hq n (min_le_right _ _)
  by_cases hs : Small τ δ n h
  · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
      Fin.elim0, fun i => Fin.elim0 i, ?_, ?_, ?_⟩
    · rw [Finset.univ_eq_empty, Finset.sum_empty]
      exact (allowance_pos hq n δ).le.trans hηb
    · rw [Finset.univ_eq_empty, Finset.sum_empty]
      exact (allowance_pos hq n δ).le.trans hcap
    · exact (hn s h hh hs).trans (le_add_of_nonneg_right (abs_nonneg _))
  obtain ⟨N, m, d, g, T, hg, hT, hbound⟩ := extract_product hq hh hs
  obtain ⟨hnear, hd, hmon, hsq, hdeg, hcop⟩ := hg
  refine ⟨1, fun _ => N, fun _ => m, fun _ => d, fun _ => g, fun _ => T,
    fun _ => 1, fun _ => allowance F n δ,
    fun _ => ⟨hnear, hd, hmon, hsq, hdeg, hT, hcop⟩, ?_, ?_, ?_⟩
  · simpa only [Fin.sum_univ_one, abs_of_pos (allowance_pos hq n δ)] using hηb
  · simpa only [Fin.sum_univ_one, abs_of_pos (allowance_pos hq n δ)] using hcap
  · rw [Fin.sum_univ_one]
    exact hbound.trans (le_add_of_nonneg_left hε.le)
end
