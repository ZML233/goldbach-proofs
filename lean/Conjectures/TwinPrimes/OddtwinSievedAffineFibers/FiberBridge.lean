import Mathlib
import Conjectures.TwinPrimes.OddtwinCoprimeMeanDecay
import Conjectures.TwinPrimes.OddtwinScaledSignedCentering

section
set_option maxHeartbeats 4000000 in
theorem FruitG1Affine.fibers_of_signed (hSigned : (by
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
              |∑ i, c i * raw (N i) (m i) (d i) (g i) h (T i) (L i)|)) : (by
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
    let gap := fun (N m d : ℕ) (g a : Polynomial F) =>
      let wt := fun Y : Polynomial F =>
        ∑ x : Fin (N-d) → F, if enc _ x ∣ Y then (μ (enc _ x):ℝ) else 0
      let phi : ℝ := ((Finset.univ : Finset (Fin m → F)).filter (fun r =>
        IsCoprime (∑ i : Fin m, Polynomial.C (r i) * Polynomial.X^(i:ℕ)) g)).card
      let main := ∑ x : Fin N → F, if g ∣ enc _ x - a then wt (enc _ x) else 0
      let avg := ∑ x : Fin N → F, if IsCoprime (enc _ x) g then wt (enc _ x) else 0
      |main - avg / phi| / q^(N-m)
    ∀ τ ε η : ℝ, 0 < τ → 0 < ε → 0 < η →
      ∃ K : ℝ, ∃ b : ℕ, 0 < K ∧
        ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) (h : Polynomial F), good n s h →
          let cnt := ((Finset.univ : Finset (Fin n → F)).filter
            (fun x => Irreducible (enc n x) ∧ Irreducible (Polynomial.C (s:F)*enc n x+h))).card
          ∃ I : ℕ, ∃ (N m d : Fin I → ℕ) (g a : Fin I → Polynomial F) (w : Fin I → ℝ),
            (∀ i, near τ n (N i) (m i) (d i) ∧ (g i).Monic ∧ Squarefree (g i) ∧
              (g i).natDegree=m i ∧ IsCoprime (a i) (g i) ∧ 0 ≤ w i) ∧
            (∑ i, w i) ≤ K*((n:ℝ)+1)^b*q^(η*(n:ℝ))*budget n ∧
            |(n:ℝ)^2 * (cnt:ℝ) / (q^n*sing h) - 1| ≤ ε +
              ∑ i, w i * gap (N i) (m i) (d i) (g i) (a i)) := by
  classical
  intro F _ _ ho hq q sing enc good near budget μ gap τ ε η hτ hε hη
  have hε' := half_pos hε
  obtain ⟨K, b, hK, signed⟩ := hSigned F ho hq τ (ε / 2) η hτ hε' hη
  have mean := Conjectures.TwinPrimes.OddtwinCoprimeMeanDecay F ho hq K b (ε / 2) hK hε'
  refine ⟨K, b, hK, ?_⟩
  filter_upwards [signed, mean] with n hn hmn
  intro s h hh cnt
  obtain ⟨I, N, m, d, g, T, L, c, hparams, hmass, hcap, herr⟩ := hn s h hh
  let U := K * ((n:ℝ)+1)^b * q^((1/100:ℝ)*(n:ℝ)) * budget n
  obtain ⟨a, ha, hc⟩ := Conjectures.TwinPrimes.OddtwinScaledSignedCentering
    F ho hq τ (ε / 2) U n h hτ hε' hmn I N m d g T L c hparams hcap
  refine ⟨I, N, m, d, g, a, (fun i => |c i|), ?_, hmass, ?_⟩
  · intro i
    obtain ⟨hnear, -, hmon, hsf, hdeg, -, -⟩ := hparams i
    exact ⟨hnear, hmon, hsf, hdeg, (ha i).1, abs_nonneg _⟩
  · exact herr.trans ((add_le_add_right hc (ε / 2)).trans_eq
      (by rw [← add_assoc, add_halves]))
end
