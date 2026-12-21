import Mathlib

private lemma rsme_rough_eq (j : ℕ → ℕ) (z a b c d : ℕ) (ha : 0 < a)
    (hra : ∀ p : ℕ, p.Prime → p ∣ a → z ≤ j p) (hsb : ∀ p : ℕ, p.Prime → p ∣ b → j p < z)
    (hrc : ∀ p : ℕ, p.Prime → p ∣ c → z ≤ j p) (hsd : ∀ p : ℕ, p.Prime → p ∣ d → j p < z)
    (h : a * b = c * d) : a = c ∧ b = d := by
  have had : Nat.Coprime a d := by
    by_contra hn
    obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.1 hn
    exact absurd (hra p hp h1) (not_le.2 (hsd p hp h2))
  have hcb : Nat.Coprime c b := by
    by_contra hn
    obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.1 hn
    exact absurd (hrc p hp h1) (not_le.2 (hsb p hp h2))
  have h1 : a ∣ c := had.dvd_of_dvd_mul_right ⟨b, h.symm⟩
  have h2 : c ∣ a := hcb.dvd_of_dvd_mul_right ⟨d, h⟩
  have h3 : a = c := Nat.dvd_antisymm h1 h2
  refine ⟨h3, ?_⟩
  rw [← h3] at h
  exact Nat.eq_of_mul_eq_mul_left ha h

private lemma rsme_key (e u v C Bh Bt : ℝ) (he0 : 0 ≤ e) (he : e ≤ Bh) (hBh : Bh ≤ Bt)
    (hBC : Bh ≤ C) (hC : 0 ≤ C) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv1 : -C ≤ v)
    (hv2 : v + Bt ≤ C) : |e + u * v| ≤ C := by
  rw [abs_le]
  rcases le_total 0 v with hv | hv
  · have h1 : 0 ≤ u * v := mul_nonneg hu0 hv
    have h2 : u * v ≤ v := by nlinarith
    constructor <;> linarith
  · have h1 : u * v ≤ 0 := by nlinarith
    have h2 : v ≤ u * v := by nlinarith
    constructor <;> linarith

theorem Conjectures.Goldbach.RoughSignedModulusEnvelope : (by
  classical
  exact ∀ (T : Finset (ℕ × ℕ)) (j : ℕ → ℕ) (z : ℕ) (R : Finset ℕ)
      (a e v : ℕ → ℝ) (u : ℕ × ℕ → ℝ) (C : ℝ),
    let B := fun h : ℕ =>
      ∑ r ∈ R, if ∀ p : ℕ, p.Prime → p ∣ h → j p < r then a r else 0
    (∀ t ∈ T, 0 < t.1 ∧ 0 < t.2 ∧
      (∀ p : ℕ, p.Prime → p ∣ t.1 → z ≤ j p) ∧
      (∀ p : ℕ, p.Prime → p ∣ t.2 → j p < z)) →
    (∀ r ∈ R, 0 ≤ a r) →
    (∑ r ∈ R, a r) ≤ C →
    (∀ h : ℕ, 0 ≤ e h ∧ e h ≤ B h) →
    (∀ t ∈ T, 0 ≤ u t ∧ u t ≤ 1 ∧ -C ≤ v t.1 ∧ v t.1 + B t.1 ≤ C) →
    Set.InjOn (fun t : ℕ × ℕ => t.1 * t.2) (↑T : Set (ℕ × ℕ)) ∧
      ∀ h : ℕ, |e h + ∑ t ∈ T.filter (fun t => t.1 * t.2 = h), u t * v t.1| ≤ C) := by
  classical
  intro T j z R a e v u C B hT ha hC he hv
  have hinj : Set.InjOn (fun t : ℕ × ℕ => t.1 * t.2) (↑T : Set (ℕ × ℕ)) := by
    intro s hs t ht hst
    have hs' := hT s (Finset.mem_coe.1 hs)
    have ht' := hT t (Finset.mem_coe.1 ht)
    have hst' : s.1 * s.2 = t.1 * t.2 := hst
    have h12 := rsme_rough_eq j z s.1 s.2 t.1 t.2 hs'.1 hs'.2.2.1 hs'.2.2.2
      ht'.2.2.1 ht'.2.2.2 hst'
    exact Prod.ext h12.1 h12.2
  refine ⟨hinj, ?_⟩
  intro h
  have hBsum : ∀ h : ℕ, B h ≤ C := by
    intro h
    refine le_trans ?_ hC
    dsimp only [B]
    apply Finset.sum_le_sum
    intro r hr
    split_ifs
    · exact le_refl _
    · exact ha r hr
  have hC0 : 0 ≤ C := le_trans (Finset.sum_nonneg ha) hC
  by_cases hex : ∃ t ∈ T, t.1 * t.2 = h
  · obtain ⟨t, htT, hth⟩ := hex
    have hsum : ∑ s ∈ T.filter (fun s => s.1 * s.2 = h), u s * v s.1 = u t * v t.1 := by
      apply Finset.sum_eq_single t
      · intro s hs hne
        exfalso
        apply hne
        rw [Finset.mem_filter] at hs
        exact hinj (Finset.mem_coe.2 hs.1) (Finset.mem_coe.2 htT)
          (by show s.1 * s.2 = t.1 * t.2; rw [hs.2, hth])
      · intro hn
        exact absurd (Finset.mem_filter.2 ⟨htT, hth⟩) hn
    rw [hsum]
    have hBm : B h ≤ B t.1 := by
      dsimp only [B]
      apply Finset.sum_le_sum
      intro r hr
      by_cases hc : ∀ p : ℕ, p.Prime → p ∣ h → j p < r
      · have hc' : ∀ p : ℕ, p.Prime → p ∣ t.1 → j p < r :=
          fun p hp hd => hc p hp (dvd_trans hd ⟨t.2, hth.symm⟩)
        rw [if_pos hc, if_pos hc']
      · rw [if_neg hc]
        split_ifs
        · exact ha r hr
        · exact le_refl _
    obtain ⟨hu0, hu1, hv1, hv2⟩ := hv t htT
    exact rsme_key (e h) (u t) (v t.1) C (B h) (B t.1) (he h).1 (he h).2 hBm (hBsum h) hC0
      hu0 hu1 hv1 hv2
  · have hsum : ∑ s ∈ T.filter (fun s => s.1 * s.2 = h), u s * v s.1 = 0 :=
      Finset.sum_eq_zero (fun s hs =>
        absurd ⟨s, (Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2⟩ hex)
    rw [hsum, add_zero, abs_le]
    exact ⟨by linarith [(he h).1], le_trans (he h).2 (hBsum h)⟩
