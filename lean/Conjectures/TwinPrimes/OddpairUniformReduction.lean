import Mathlib

open Polynomial

private theorem witnessForDegree (F : Type) [Field F] (m : ℕ) (hm : 2 ≤ m) :
    ∃ g : Polynomial F, g.Monic ∧ Squarefree g ∧ g.natDegree = m := by
  by_cases h : (m : F) = 0
  · refine ⟨X^m - X, monic_X_pow_sub ?_, Separable.squarefree ?_, natDegree_X_pow_sub_X hm⟩
    · rw [degree_X]
      exact_mod_cast (show 1 < m from hm)
    · unfold Polynomial.Separable
      rw [map_sub, derivative_X_pow, h, map_zero, zero_mul, derivative_X, zero_sub]
      exact ⟨0, -1, by simp⟩
  exact ⟨X^m - C (1 : F), monic_X_pow_sub_C _ (by omega),
    (separable_X_pow_sub_C 1 h one_ne_zero).squarefree, natDegree_X_pow_sub_C _⟩

private theorem normalizedEstimate (q : ℝ) (hq : 0 < q) (k : ℕ) {a b : ℝ}
    (h : a ≤ b * q ^ ((k : ℝ) / 2)) :
    a / q ^ k ≤ b * q ^ (-(k : ℝ) / 2) := by
  rw [show -(k : ℝ) / 2 = (k : ℝ) / 2 - k by ring, Real.rpow_sub hq,
    Real.rpow_natCast, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (pow_nonneg hq.le k)

theorem Conjectures.TwinPrimes.OddpairUniformReduction : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) → (1087 ≤ Fintype.card F ∨ Fintype.card F = 625) →
      let q : ℝ := (Fintype.card F : ℝ)
      let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
        if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
        else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let mu : Polynomial F → ℤ := fun f => UniqueFactorizationMonoid.moebius f
      let gamma : ℕ → ℕ → Polynomial F → ℝ := fun N d Y =>
        ∑ C : Fin (N - d) → F, if mkM (N - d) C ∣ Y then (mu (mkM (N - d) C) : ℝ) else 0
      let err := fun (N m d : ℕ) =>
        let C1 : ℝ := ((∑ j ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ (d - j) * m.choose j * (N - d + j + m - 2).choose (2 * m - 2)) -
          (if d = m - 1 then ((N - 1).choose (m - 1) : ℤ) else 0) : ℤ)
        let C2 : ℝ := (((m - 1).choose d * (N + m - 2).choose (2 * m - 3) : ℕ) : ℝ)
        2 * (C1 + C2 * Real.sqrt q) * q ^ (-((N - m : ℕ) : ℝ) / 2)
      let region := fun (u v : ℝ) =>
        1/3 ≤ u ∧ u ≤ v ∧ v ≤ 4*u-1 ∧ v ≤ (3-2*u)/5 ∧
          (if Fintype.card F = 625 then 1 ≤ 5*v-3*u else 3/8 ≤ v)
      let cells := fun n : ℕ =>
        ((Finset.Ico 2 n) ×ˢ (Finset.range (n+1))).filter (fun p =>
          p.2 < p.1 ∧ region ((p.2:ℝ)/n) (1-(p.1:ℝ)/n))
      let gap := fun (N m d : ℕ) (g a : Polynomial F) =>
        let phi : ℝ := ((Finset.univ : Finset (Fin m → F)).filter
          (fun r => IsCoprime (mkV m r) g)).card
        let atRes : ℝ := ∑ Y : Fin N → F, if g ∣ mkM N Y - a then gamma N d (mkM N Y) else 0
        let totCop : ℝ := ∑ Y : Fin N → F, if IsCoprime (mkM N Y) g then gamma N d (mkM N Y) else 0
        |atRes - totCop / phi| / q^(N-m)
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
          2 * (C1 + C2 * Real.sqrt q) * q ^ (((N - m : ℕ) : ℝ) / 2)) →
      (∀ (n I : ℕ) (G R : ℕ → ℕ → Fin I → Polynomial F) (w : ℕ → ℕ → Fin I → ℝ)
          (B δ : ℝ), 0 ≤ B → 0 ≤ δ →
        (∀ p ∈ cells n, (∑ t, |w p.1 p.2 t|) ≤ B ∧
          ∀ t, (G p.1 p.2 t).Monic ∧ Squarefree (G p.1 p.2 t) ∧
            (G p.1 p.2 t).natDegree = p.1 ∧ IsCoprime (R p.1 p.2 t) (G p.1 p.2 t)) →
        let encode : (Fin n → F) → Polynomial F := fun f =>
          Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)
        ∀ (slope : Fˣ) (h : Polynomial F),
          h ≠ 0 → h - Polynomial.C (1 - (slope : F)) * Polynomial.X ^ n ∈ Polynomial.degreeLT F n →
          let cnt : ℕ := ((Finset.univ : Finset (Fin n → F)).filter
            (fun f => Irreducible (encode f) ∧ Irreducible (Polynomial.C (slope : F) * encode f + h))).card
          let rel := |(n : ℝ) ^ 2 * (cnt : ℝ) / (q ^ n * sing h) - 1|
          rel ≤ δ + (∑ p ∈ cells n, ∑ t, |w p.1 p.2 t| *
            gap n p.1 p.2 (G p.1 p.2 t) (R p.1 p.2 t)) →
          rel ≤ δ + B * ∑ p ∈ cells n, err n p.1 p.2)) := by
  classical
  intro F _ _ _ _ q sing mkV mkM mu gamma err region cells gap H n I G R w B δ _ _ hw
    encode slope h _ _ cnt rel hr
  have hq : 0 < q := by unfold q; positivity
  apply hr.trans
  apply add_le_add_right
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨hmn, hd⟩ := Finset.mem_filter.mp hp
  obtain ⟨hm, hnm⟩ := Finset.mem_Ico.mp (Finset.mem_product.mp hmn).1
  have bound (g a : Polynomial F) (hg : g.Monic) (hs : Squarefree g)
      (he : g.natDegree = p.1) (ha : IsCoprime a g) :
      gap n p.1 p.2 g a ≤ err n p.1 p.2 :=
    normalizedEstimate q hq (n - p.1) (H n p.1 p.2 g a hm hnm.le hd.1 hg hs he ha)
  obtain ⟨u, hu, su, eu⟩ := witnessForDegree F p.1 hm
  have hpos : 0 ≤ err n p.1 p.2 := by
    apply le_trans _ (bound u 1 hu su eu isCoprime_one_left)
    unfold gap
    exact div_nonneg (abs_nonneg _) (pow_nonneg hq.le _)
  obtain ⟨hw1, hw2⟩ := hw p hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw1 hpos)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  obtain ⟨hg, hs, he, ha⟩ := hw2 t
  exact bound _ _ hg hs he ha
