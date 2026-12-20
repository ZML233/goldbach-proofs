import Mathlib

theorem Conjectures.Goldbach.Hpz28mShiftSkip : (by
  classical
  exact
    ∀ (S : Finset ℕ) (h : S.Nonempty) (a : ℚ) (b c : ℕ → ℚ), 0 ≤ a →
      let v := fun t : ℤ => S.inf' h (fun i => a * (t : ℚ)^2 + b i * (t : ℚ) + c i)
      ∀ l t u : ℤ, l ≤ t → t ≤ u →
        min (v l) (v u) - a * ((((u-l)^2 / 4 : ℤ)) : ℚ) ≤ v t) := by
  classical
  intro S h a b c ha
  let v : ℤ → ℚ := fun t => S.inf' h (fun i => a * (t : ℚ)^2 + b i * (t : ℚ) + c i)
  change ∀ l t u : ℤ, l ≤ t → t ≤ u →
    min (v l) (v u) - a * ((((u-l)^2 / 4 : ℤ)) : ℚ) ≤ v t
  intro l t u hlt htu
  let f : ℕ → ℤ → ℚ := fun i s => a * (s : ℚ)^2 + b i * (s : ℚ) + c i
  have hv : ∀ s, v s = S.inf' h (fun i => f i s) := fun s => rfl
  by_cases hlu : l = u
  · subst u
    have ht : t = l := le_antisymm htu hlt
    subst t
    simp [min_self]
  · have hDposI : 0 < u - l := by omega
    have hDqpos : 0 < (u : ℚ) - (l : ℚ) := by
      have h1 : (0:ℚ) < ((u - l : ℤ) : ℚ) := by exact_mod_cast hDposI
      simpa using h1
    have hDne : (u : ℚ) - (l : ℚ) ≠ 0 := ne_of_gt hDqpos
    let α : ℚ := (t : ℚ) - (l : ℚ)
    let β : ℚ := (u : ℚ) - (t : ℚ)
    have hltQ : (l : ℚ) ≤ (t : ℚ) := by exact_mod_cast hlt
    have htuQ : (t : ℚ) ≤ (u : ℚ) := by exact_mod_cast htu
    have hα_nonneg : 0 ≤ α := by dsimp only [α]; linarith
    have hβ_nonneg : 0 ≤ β := by dsimp only [β]; linarith
    have hαβsum : α + β = (u : ℚ) - (l : ℚ) := by dsimp only [α, β]; ring
    have hsum_w : β / ((u : ℚ) - (l : ℚ)) + α / ((u : ℚ) - (l : ℚ)) = 1 := by
      field_simp [hDne]
      linarith [hαβsum]
    have hprod_le_int : (t-l)*(u-t) ≤ (u-l)^2 / 4 := by
      rw [Int.le_ediv_iff_mul_le (by norm_num : (0:ℤ) < 4)]
      have hsumI : (t-l)+(u-t) = u-l := by ring
      nlinarith [sq_nonneg ((t-l)-(u-t)), hsumI]
    have hprod_le_Q : α * β ≤ ((((u-l)^2 / 4 : ℤ)) : ℚ) := by
      have hcast : ((((t-l)*(u-t) : ℤ)) : ℚ) ≤ ((((u-l)^2 / 4 : ℤ)) : ℚ) := by
        exact_mod_cast hprod_le_int
      have hαβ_cast : ((((t-l)*(u-t) : ℤ)) : ℚ) = α * β := by
        dsimp only [α, β]
        push_cast
        ring
      rwa [hαβ_cast] at hcast
    have haprod : a * (α * β) ≤ a * ((((u-l)^2 / 4 : ℤ)) : ℚ) :=
      mul_le_mul_of_nonneg_left hprod_le_Q ha
    have key : ∀ i ∈ S,
        min (v l) (v u) - a * ((((u-l)^2 / 4 : ℤ)) : ℚ) ≤ f i t := by
      intro i hi
      have hvl : v l ≤ f i l := by
        rw [hv l]
        exact Finset.inf'_le (fun j => f j l) hi
      have hvu : v u ≤ f i u := by
        rw [hv u]
        exact Finset.inf'_le (fun j => f j u) hi
      have hmin_f : min (v l) (v u) ≤ min (f i l) (f i u) :=
        le_min (le_trans (min_le_left _ _) hvl) (le_trans (min_le_right _ _) hvu)
      have hweighted_ge : min (f i l) (f i u) ≤
          (β / ((u : ℚ) - (l : ℚ))) * f i l +
            (α / ((u : ℚ) - (l : ℚ))) * f i u := by
        by_cases hcase : f i l ≤ f i u
        · have hmin : min (f i l) (f i u) = f i l := min_eq_left hcase
          rw [hmin]
          have hc : 0 ≤ α / ((u : ℚ) - (l : ℚ)) := div_nonneg hα_nonneg (le_of_lt hDqpos)
          have hd : 0 ≤ (α / ((u : ℚ) - (l : ℚ))) * (f i u - f i l) :=
            mul_nonneg hc (by linarith)
          have heq : (β / ((u : ℚ) - (l : ℚ))) * f i l +
              (α / ((u : ℚ) - (l : ℚ))) * f i u =
              f i l + (α / ((u : ℚ) - (l : ℚ))) * (f i u - f i l) := by
            linear_combination (f i l) * hsum_w
          linarith
        · have hcase' : f i u ≤ f i l := by linarith
          have hmin : min (f i l) (f i u) = f i u := min_eq_right hcase'
          rw [hmin]
          have hc : 0 ≤ β / ((u : ℚ) - (l : ℚ)) := div_nonneg hβ_nonneg (le_of_lt hDqpos)
          have hd : 0 ≤ (β / ((u : ℚ) - (l : ℚ))) * (f i l - f i u) :=
            mul_nonneg hc (by linarith)
          have heq : (β / ((u : ℚ) - (l : ℚ))) * f i l +
              (α / ((u : ℚ) - (l : ℚ))) * f i u =
              f i u + (β / ((u : ℚ) - (l : ℚ))) * (f i l - f i u) := by
            linear_combination (f i u) * hsum_w
          linarith
      have hinterp : f i t =
          (β / ((u : ℚ) - (l : ℚ))) * f i l +
            (α / ((u : ℚ) - (l : ℚ))) * f i u - a * (α * β) := by
        dsimp only [f, α, β]
        push_cast
        field_simp [hDne]
        ring
      linarith
    rw [hv t, Finset.le_inf'_iff]
    exact key

