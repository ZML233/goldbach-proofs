import Conjectures.TwinPrimes.OddmarkZeroMark
import Conjectures.TwinPrimes.OddmarkWeightedProducts
import Conjectures.TwinPrimes.OddmarkProductMean

theorem Conjectures.TwinPrimes.OddmarkMarkAssembly : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let mu : Polynomial F → ℤ := fun f => UniqueFactorizationMonoid.moebius f
      let gamma : ℕ → ℕ → Polynomial F → ℝ := fun N d Y =>
        ∑ C : Fin (N - d) → F, if mkM (N - d) C ∣ Y then (mu (mkM (N - d) C) : ℝ) else 0
(∀ (N m d : ℕ) (g a : Polynomial F),
        2 ≤ m → m < N → 0 < d → d < m →
        g.Monic → Squarefree g → g.natDegree = m → IsCoprime a g → a.natDegree < m →
        let phi : ℝ := ((Finset.univ : Finset (Fin m → F)).filter
          (fun r => IsCoprime (mkV m r) g)).card
        let atRes := ∑ C : Fin (N-d) → F, ∑ B : Fin d → F,
          if g ∣ mkM _ C * mkM _ B - a then (mu (mkM _ C) : ℝ) else 0
        let totCop := (∑ C : Fin (N-d) → F, if IsCoprime (mkM _ C) g then (mu (mkM _ C) : ℝ) else 0) *
          (((Finset.univ : Finset (Fin d → F)).filter (fun B => IsCoprime (mkM _ B) g)).card : ℝ)
        let C1 : ℝ := ((∑ j ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ (d - j) * m.choose j * (N - d + j + m - 2).choose (2 * m - 2)) -
          (if d = m - 1 then ((N - 1).choose (m - 1) : ℤ) else 0) : ℤ)
        let C2 : ℝ := (((m - 1).choose d * (N + m - 2).choose (2 * m - 3) : ℕ) : ℝ)
        |atRes - totCop / phi| ≤
          2 * (C1 + C2 * Real.sqrt q) * q ^ (((N - m : ℕ) : ℝ) / 2)) →
      ((∀ (N m : ℕ) (g a : Polynomial F),
        2 ≤ m → m ≤ N → g.Monic → Squarefree g → g.natDegree = m → IsCoprime a g →
        let phi : ℝ := ((Finset.univ : Finset (Fin m → F)).filter
          (fun r => IsCoprime (mkV m r) g)).card
        let atRes : ℝ := ∑ Y : Fin N → F, if g ∣ mkM N Y - a then (mu (mkM N Y) : ℝ) else 0
        let totCop : ℝ := ∑ Y : Fin N → F, if IsCoprime (mkM N Y) g then (mu (mkM N Y) : ℝ) else 0
        let C1 : ℝ := ((N + m - 2).choose (2 * m - 2) : ℝ)
        let C2 : ℝ := ((N + m - 2).choose (2 * m - 3) : ℝ)
        |atRes - totCop / phi| ≤ 2 * (C1 + C2 * Real.sqrt q) * q ^ (((N - m : ℕ) : ℝ) / 2)) →
      ((∀ (N m d : ℕ) (g a : Polynomial F),
        2 ≤ m → m = N → d < m →
        g.Monic → Squarefree g → g.natDegree = m → IsCoprime a g →
        let phi : ℝ := ((Finset.univ : Finset (Fin m → F)).filter
          (fun r => IsCoprime (mkV m r) g)).card
        let atRes : ℝ := ∑ Y : Fin N → F, if g ∣ mkM N Y - a then gamma N d (mkM N Y) else 0
        let totCop : ℝ := ∑ Y : Fin N → F, if IsCoprime (mkM N Y) g then gamma N d (mkM N Y) else 0
        let C1 : ℝ := ((∑ j ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ (d - j) * m.choose j * (N - d + j + m - 2).choose (2 * m - 2)) -
          (if d = m - 1 then ((N - 1).choose (m - 1) : ℤ) else 0) : ℤ)
        let C2 : ℝ := (((m - 1).choose d * (N + m - 2).choose (2 * m - 3) : ℕ) : ℝ)
        |atRes - totCop / phi| ≤
          2 * (C1 + C2 * Real.sqrt q) * q ^ (((N - m : ℕ) : ℝ) / 2)) →
      (∀ (N m d : ℕ) (g a : Polynomial F),
        2 ≤ m → m ≤ N → d < m →
        g.Monic → Squarefree g → g.natDegree = m → IsCoprime a g →
        let phi : ℝ := ((Finset.univ : Finset (Fin m → F)).filter
          (fun r => IsCoprime (mkV m r) g)).card
        let atRes : ℝ := ∑ Y : Fin N → F, if g ∣ mkM N Y - a then gamma N d (mkM N Y) else 0
        let totCop : ℝ := ∑ Y : Fin N → F, if IsCoprime (mkM N Y) g then gamma N d (mkM N Y) else 0
        let C1 : ℝ := ((∑ j ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ (d - j) * m.choose j * (N - d + j + m - 2).choose (2 * m - 2)) -
          (if d = m - 1 then ((N - 1).choose (m - 1) : ℤ) else 0) : ℤ)
        let C2 : ℝ := (((m - 1).choose d * (N + m - 2).choose (2 * m - 3) : ℕ) : ℝ)
        |atRes - totCop / phi| ≤
          2 * (C1 + C2 * Real.sqrt q) * q ^ (((N - m : ℕ) : ℝ) / 2))))) := by
  classical
  intro F _ _ ho q mkV mkM mu gamma pos zero edge N m d g a hm hmn hd hg hs he ha
  rcases hmn.eq_or_lt with h | h
  · exact edge N m d g a hm h hd hg hs he ha
  by_cases hz : d = 0
  · subst d
    have hw (Y : Fin N → F) : gamma N 0 (mkM N Y) = (mu (mkM N Y) : ℝ) :=
      Conjectures.TwinPrimes.OddmarkZeroMark F ho N (mkM N Y)
        (OddMonic15.spec Y).1 (OddMonic15.spec Y).2
    have hne : 0 ≠ m - 1 := by omega
    simpa [hw, hne] using zero N m g a hm h.le hg hs he ha
  have hne : g ≠ 1 := by
    intro e
    rw [e, Polynomial.natDegree_one] at he
    omega
  have hr : (a %ₘ g).natDegree < m :=
    (Polynomial.natDegree_modByMonic_lt a hg hne).trans_eq he
  have hc : IsCoprime (a %ₘ g) g := by
    obtain ⟨u, v, huv⟩ := ha
    refine ⟨u, v + u * (a /ₘ g), ?_⟩
    rw [Polynomial.modByMonic_eq_sub_mul_div]
    linear_combination huv
  have congruence (P : Polynomial F) : g ∣ P - (a %ₘ g) ↔ g ∣ P - a := by
    rw [Polynomial.modByMonic_eq_sub_mul_div,
      show P - (a - g * (a /ₘ g)) = P - a + g * (a /ₘ g) by ring]
    exact dvd_add_left (dvd_mul_right g _)
  have hdn : d ≤ N := by omega
  let w := fun P : Polynomial F => if g ∣ P - a then (1 : ℝ) else 0
  have atClass := Conjectures.TwinPrimes.OddmarkWeightedProducts F ho N d w hdn
  simp only [w, mul_ite, mul_one, mul_zero] at atClass
  have total := Conjectures.TwinPrimes.OddmarkProductMean F ho N d g hdn
  have est := pos N m d g (a %ₘ g) hm h (by omega) hd hg hs he hc hr
  simp only [congruence] at est
  dsimp only
  rw [atClass, total]
  exact est
