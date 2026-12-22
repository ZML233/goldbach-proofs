import Mathlib

namespace ClosureCrystalFogDescendProof

private lemma nonarch_sub {v : AbsoluteValue ℂ ℝ} (hna : IsNonarchimedean v) (a b : ℂ) :
    v (a - b) ≤ max (v a) (v b) := by
  rw [sub_eq_add_neg, ← v.map_neg b]
  exact hna a (-b)

private lemma nonarch_add_eq_left {v : AbsoluteValue ℂ ℝ} (hna : IsNonarchimedean v)
    {a b : ℂ} (hlt : v b < v a) :
    v (a + b) = v a := by
  have hle : v (a + b) ≤ v a := by
    have h1 := hna a b
    have h2 : max (v a) (v b) = v a := max_eq_left (le_of_lt hlt)
    linarith
  have hge : v a ≤ max (v (a + b)) (v b) := by
    have h1 := nonarch_sub hna (a + b) b
    simpa only [add_sub_cancel_right] using h1
  by_contra hne
  have hlt2 : v (a + b) < v a := lt_of_le_of_ne hle hne
  have hmax_lt : max (v (a + b)) (v b) < v a := max_lt hlt2 hlt
  linarith

private lemma nonarch_sub_eq_left {v : AbsoluteValue ℂ ℝ} (hna : IsNonarchimedean v)
    {a b : ℂ} (hlt : v b < v a) :
    v (a - b) = v a := by
  rw [sub_eq_add_neg]
  apply nonarch_add_eq_left hna
  rwa [v.map_neg]

private lemma schur_sum_eq {I : Type*} [DecidableEq I]
    (S : Finset I) {i₀ : I} (hi₀ : i₀ ∈ S)
    (row row₀ : I → ℂ) (c : ℂ) (hc : c * row₀ i₀ = row i₀) (z : I → ℂ) :
    ∑ i ∈ S.erase i₀, (row i - c * row₀ i) * z i =
      (∑ i ∈ S, row i * z i) - c * (∑ i ∈ S, row₀ i * z i) := by
  have h1 := (Finset.add_sum_erase S (fun i => row i * z i) hi₀).symm
  have h2 := (Finset.add_sum_erase S (fun i => row₀ i * z i) hi₀).symm
  rw [h1, h2]
  have hsub : ∑ i ∈ S.erase i₀, (row i - c * row₀ i) * z i =
      (∑ i ∈ S.erase i₀, row i * z i) - c * (∑ i ∈ S.erase i₀, row₀ i * z i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  rw [hsub]
  have hcancel : c * (row₀ i₀ * z i₀) = row i₀ * z i₀ := by
    rw [← mul_assoc, hc]
  linear_combination hcancel

private lemma descend_ind {v : AbsoluteValue ℂ ℝ} (hna : IsNonarchimedean v)
    {J R I : Type*} [Fintype J] [Fintype R] (K : Subfield ℂ)
    (hcard : Fintype.card J < Fintype.card R) (s : R → ℂ)
    (hs_le : ∀ t, v (s t) ≤ 1) (hs_mem : ∀ t, s t ∈ K)
    (hs_sep : ∀ t t', t ≠ t' → v (s t - s t') = 1) :
    ∀ (n : ℕ) (S : Finset I), S.card = n →
      ∀ (A : J → I → ℂ), (∀ j i, A j i ∈ K) →
        ∀ (x : I → ℂ), (∀ j, v (∑ i ∈ S, A j i * x i) ≤ 1) →
          ∃ y : I → ℂ, (∀ i, y i ∈ K) ∧
            (∀ j, v (∑ i ∈ S, A j i * y i) ≤ 1) ∧
            (∀ j, v (∑ i ∈ S, A j i * x i) = 1 → v (∑ i ∈ S, A j i * y i) = 1) := by
  classical
  intro n
  induction n with
  | zero =>
      intro S hScard A _ x _
      have hSempty : S = ∅ := Finset.card_eq_zero.mp hScard
      subst hSempty
      refine ⟨fun _ => 0, fun _ => K.zero_mem, ?_, ?_⟩
      · intro j
        simp
      · intro j hj
        simp at hj
  | succ n ih =>
      intro S hScard A hAK x hx
      by_cases hall0 : ∀ (j : J) (i : I), i ∈ S → A j i = 0
      · refine ⟨fun _ => 0, fun _ => K.zero_mem, ?_, ?_⟩
        · intro j
          simp
        · intro j hj
          have hsum0 : ∑ i ∈ S, A j i * x i = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            rw [hall0 j i hi, zero_mul]
          rw [hsum0, map_zero] at hj
          norm_num at hj
      · push Not at hall0
        rcases hall0 with ⟨j₁, i₁, hi₁S, hne₁⟩
        let P : Finset (J × I) := Finset.univ ×ˢ S
        have hP_ne : P.Nonempty := ⟨(j₁, i₁), Finset.mem_product.mpr ⟨Finset.mem_univ j₁, hi₁S⟩⟩
        rcases Finset.exists_max_image P (fun p => v (A p.1 p.2)) hP_ne with ⟨p₀, hp₀P, hmaxP⟩
        let j₀ : J := p₀.1
        let i₀ : I := p₀.2
        have hi₀S : i₀ ∈ S := (Finset.mem_product.mp hp₀P).2
        have hmax : ∀ (j : J) (i : I), i ∈ S → v (A j i) ≤ v (A j₀ i₀) := by
          intro j i hi
          exact hmaxP (j, i) (Finset.mem_product.mpr ⟨Finset.mem_univ j, hi⟩)
        have hAj₀i₀_pos : 0 < v (A j₀ i₀) :=
          lt_of_lt_of_le (v.pos hne₁) (hmax j₁ i₁ hi₁S)
        have hAj₀i₀_ne : A j₀ i₀ ≠ 0 := by
          intro h0
          rw [h0, map_zero] at hAj₀i₀_pos
          linarith
        let u₀ : ℂ := ∑ i ∈ S, A j₀ i * x i
        have hu₀_le : v u₀ ≤ 1 := hx j₀
        let c : J → ℂ := fun j => A j i₀ / A j₀ i₀
        have hcK : ∀ j, c j ∈ K := fun j => K.div_mem (hAK j i₀) (hAK j₀ i₀)
        have hcv : ∀ j, v (c j) ≤ 1 := by
          intro j
          dsimp only [c]
          rw [map_div₀]
          exact (div_le_one hAj₀i₀_pos).mpr (hmax j i₀ hi₀S)
        have hcmul : ∀ j, c j * A j₀ i₀ = A j i₀ := by
          intro j
          dsimp only [c]
          exact div_mul_cancel₀ (A j i₀) hAj₀i₀_ne
        let S' : Finset I := S.erase i₀
        have hS'card : S'.card = n := by
          dsimp only [S']
          rw [Finset.card_erase_of_mem hi₀S, hScard]
          omega
        let A' : J → I → ℂ := fun j i => A j i - c j * A j₀ i
        have hA'K : ∀ j i, A' j i ∈ K :=
          fun j i => K.sub_mem (hAK j i) (K.mul_mem (hcK j) (hAK j₀ i))
        have hx' : ∀ j, v (∑ i ∈ S', A' j i * x i) ≤ 1 := by
          intro j
          have hschur := schur_sum_eq S hi₀S (A j) (A j₀) (c j) (hcmul j) x
          dsimp only [S', A']
          rw [hschur]
          have h1 := nonarch_sub hna (∑ i ∈ S, A j i * x i) (c j * u₀)
          have h2 : v (c j * u₀) ≤ 1 := by
            rw [map_mul]
            nlinarith [hcv j, v.nonneg u₀, hu₀_le]
          exact le_trans h1 (max_le (hx j) h2)
        rcases ih S' hS'card A' hA'K x hx' with ⟨y', hy'K, hy'le, hy'eq⟩
        let w' : J → ℂ := fun j => ∑ i ∈ S', A' j i * y' i
        let Bad : J → R → Prop := fun j t =>
          v (∑ i ∈ S, A j i * x i) = 1 ∧ v (c j) = 1 ∧ v (w' j + c j * s t) ≠ 1
        have hBad_uniq : ∀ (j : J) (t₁ t₂ : R), Bad j t₁ → Bad j t₂ → t₁ = t₂ := by
          intro j t₁ t₂ hb₁ hb₂
          by_contra hne
          have hle₁ : v (w' j + c j * s t₁) ≤ 1 := by
            have h1 := hna (w' j) (c j * s t₁)
            have h2 : v (c j * s t₁) ≤ 1 := by
              rw [map_mul, hb₁.2.1, one_mul]
              exact hs_le t₁
            exact le_trans h1 (max_le (hy'le j) h2)
          have hle₂ : v (w' j + c j * s t₂) ≤ 1 := by
            have h1 := hna (w' j) (c j * s t₂)
            have h2 : v (c j * s t₂) ≤ 1 := by
              rw [map_mul, hb₂.2.1, one_mul]
              exact hs_le t₂
            exact le_trans h1 (max_le (hy'le j) h2)
          have hlt₁ : v (w' j + c j * s t₁) < 1 := lt_of_le_of_ne hle₁ hb₁.2.2
          have hlt₂ : v (w' j + c j * s t₂) < 1 := lt_of_le_of_ne hle₂ hb₂.2.2
          have hdiff_eq : (w' j + c j * s t₁) - (w' j + c j * s t₂) = c j * (s t₁ - s t₂) := by
            ring
          have hdiff_one : v ((w' j + c j * s t₁) - (w' j + c j * s t₂)) = 1 := by
            rw [hdiff_eq, map_mul, hb₁.2.1, hs_sep t₁ t₂ hne, mul_one]
          have hdiff_lt : v ((w' j + c j * s t₁) - (w' j + c j * s t₂)) < 1 :=
            lt_of_le_of_lt (nonarch_sub hna _ _) (max_lt hlt₁ hlt₂)
          linarith
        have hex_good : ∃ t₀ : R, ∀ j : J, ¬ Bad j t₀ := by
          by_contra hall_bad
          push Not at hall_bad
          let badJ : R → J := fun t => Classical.choose (hall_bad t)
          rcases Fintype.exists_ne_map_eq_of_card_lt badJ hcard with ⟨t₁, t₂, hne, hmap⟩
          have hb₁ : Bad (badJ t₁) t₁ := Classical.choose_spec (hall_bad t₁)
          have hb₂ : Bad (badJ t₁) t₂ := by
            rw [hmap]
            exact Classical.choose_spec (hall_bad t₂)
          exact hne (hBad_uniq (badJ t₁) t₁ t₂ hb₁ hb₂)
        rcases hex_good with ⟨t₀, hgood⟩
        let y : I → ℂ := fun i =>
          if i = i₀ then (s t₀ - ∑ k ∈ S', A j₀ k * y' k) / A j₀ i₀ else y' i
        have hyK : ∀ i, y i ∈ K := by
          intro i
          dsimp only [y]
          by_cases hi : i = i₀
          · simp only [hi, ↓reduceIte]
            apply K.div_mem _ (hAK j₀ i₀)
            apply K.sub_mem (hs_mem t₀)
            apply Subfield.sum_mem K
            intro k _
            exact K.mul_mem (hAK j₀ k) (hy'K k)
          · simp only [hi, ↓reduceIte]
            exact hy'K i
        have hy_on_S' : ∀ k ∈ S', y k = y' k := by
          intro k hk
          have hne : k ≠ i₀ := (Finset.mem_erase.mp hk).1
          dsimp only [y]
          simp only [hne, ↓reduceIte]
        have hsum_j₀ : ∑ i ∈ S, A j₀ i * y i = s t₀ := by
          rw [← Finset.add_sum_erase S (fun i => A j₀ i * y i) hi₀S]
          have htail : ∑ k ∈ S.erase i₀, A j₀ k * y k = ∑ k ∈ S', A j₀ k * y' k := by
            refine Finset.sum_congr rfl ?_
            intro k hk
            rw [hy_on_S' k hk]
          rw [htail]
          have hyi₀ : y i₀ = (s t₀ - ∑ k ∈ S', A j₀ k * y' k) / A j₀ i₀ := by
            dsimp only [y]
            simp only [↓reduceIte]
          rw [hyi₀, mul_div_cancel₀ _ hAj₀i₀_ne, sub_add_cancel]
        have hsum_all : ∀ j : J, ∑ i ∈ S, A j i * y i = w' j + c j * s t₀ := by
          intro j
          have hschur := schur_sum_eq S hi₀S (A j) (A j₀) (c j) (hcmul j) y
          have hw'_eq : ∑ i ∈ S.erase i₀, (A j i - c j * A j₀ i) * y i = w' j := by
            refine Finset.sum_congr rfl ?_
            intro k hk
            rw [hy_on_S' k hk]
          rw [hw'_eq, hsum_j₀] at hschur
          linear_combination -hschur
        refine ⟨y, hyK, ?_, ?_⟩
        · intro j
          rw [hsum_all j]
          have h1 := hna (w' j) (c j * s t₀)
          have h2 : v (c j * s t₀) ≤ 1 := by
            rw [map_mul]
            nlinarith [hcv j, v.nonneg (s t₀), hs_le t₀]
          exact le_trans h1 (max_le (hy'le j) h2)
        · intro j hj1
          rw [hsum_all j]
          by_cases hcj1 : v (c j) = 1
          · by_contra hne1
            exact hgood j ⟨hj1, hcj1, hne1⟩
          · have hcj_lt : v (c j) < 1 := lt_of_le_of_ne (hcv j) hcj1
            have hcu₀_lt : v (c j * u₀) < 1 := by
              rw [map_mul]
              by_cases hu₀0 : v u₀ = 0
              · rw [hu₀0, mul_zero]
                norm_num
              · have hu₀_pos : 0 < v u₀ := lt_of_le_of_ne (v.nonneg u₀) (Ne.symm hu₀0)
                have h1 : v (c j) * v u₀ ≤ v (c j) * 1 :=
                  mul_le_mul_of_nonneg_left hu₀_le (v.nonneg (c j))
                linarith
            have hx'_one : v (∑ i ∈ S', A' j i * x i) = 1 := by
              have hschur := schur_sum_eq S hi₀S (A j) (A j₀) (c j) (hcmul j) x
              dsimp only [S', A']
              rw [hschur]
              rw [nonarch_sub_eq_left hna (by simpa only [hj1] using hcu₀_lt)]
              exact hj1
            have hw'_one : v (w' j) = 1 := hy'eq j hx'_one
            have hcst_lt : v (c j * s t₀) < v (w' j) := by
              rw [hw'_one, map_mul]
              have h1 : v (c j) * v (s t₀) ≤ v (c j) * 1 :=
                mul_le_mul_of_nonneg_left (hs_le t₀) (v.nonneg (c j))
              linarith
            rw [nonarch_add_eq_left hna hcst_lt, hw'_one]

end ClosureCrystalFogDescendProof

theorem Conjectures.Bsd.ClosureCrystalFogDescend : (by classical exact ∀ {v : AbsoluteValue ℂ ℝ}, IsNonarchimedean v → ∀ {J R I : Type*} [Fintype J] [Fintype R] (K : Subfield ℂ) (hcard : Fintype.card J < Fintype.card R) (s : R → ℂ), (∀ t, v (s t) ≤ 1) → (∀ t, s t ∈ K) → (∀ t t', t ≠ t' → v (s t - s t') = 1) → ∀ (S : Finset I) (A : J → I → ℂ), (∀ j i, A j i ∈ K) → ∀ (x : I → ℂ), (∀ j, v (∑ i ∈ S, A j i * x i) ≤ 1) → ∃ y : I → ℂ, (∀ i, y i ∈ K) ∧ (∀ j, v (∑ i ∈ S, A j i * y i) ≤ 1) ∧ (∀ j, v (∑ i ∈ S, A j i * x i) = 1 → v (∑ i ∈ S, A j i * y i) = 1)) := by
  intro v hna J R I _ _ K hcard s hs_le hs_mem hs_sep S A hAK x hx
  exact ClosureCrystalFogDescendProof.descend_ind hna K hcard s hs_le hs_mem hs_sep
    S.card S rfl A hAK x hx
