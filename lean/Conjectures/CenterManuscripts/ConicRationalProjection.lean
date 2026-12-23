import Mathlib

theorem Conjectures.CenterManuscripts.ConicRationalProjection : (by
  classical
  exact ∀ a b c : ℚ, a ≠ 0 → b ≠ 0 → c ≠ 0 → (∃ x : ℚ × ℚ × ℚ, x ≠ 0 ∧ a*x.1^2+b*x.2.1^2+c*x.2.2^2 = 0) → {p : ℚ × ℚ | a*p.1^2+b*p.2^2+c = 0}.Infinite) := by
  classical
  intro a b c ha hb hc ⟨⟨x1, x2, x3⟩, hne, heq⟩
  by_cases hx3 : x3 = 0
  · have h12 : a * x1 ^ 2 + b * x2 ^ 2 = 0 := by simpa [hx3] using heq
    have hx2 : x2 ≠ 0 := by
      intro h0
      have : x1 = 0 := by
        have : a * x1 ^ 2 = 0 := by simpa [h0] using h12
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left ha)
      exact hne (by simp [this, h0, hx3])
    set r : ℚ := x1 / x2
    have hr : r ≠ 0 := by
      intro hr0
      have hx1 : x1 = 0 := (div_eq_zero_iff.mp hr0).resolve_right hx2
      have : b * x2 ^ 2 = 0 := by simpa [hx1] using h12
      exact hx2 (sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left hb))
    have hbr : b = -a * r ^ 2 := by
      have : a * (x1 / x2) ^ 2 + b = 0 := by
        have h := congrArg (· / x2 ^ 2) h12
        field_simp [hx2] at h ⊢
        linarith
      linarith [this]
    let φ : ℕ → ℚ × ℚ := fun n =>
      let t : ℚ := (n : ℚ) + 1
      ((t - c / (a * t)) / 2, (-c / (a * t) - t) / (2 * r))
    have hmem : ∀ n : ℕ, φ n ∈ {p : ℚ × ℚ | a * p.1 ^ 2 + b * p.2 ^ 2 + c = 0} := by
      intro n
      have ht : ((n : ℚ) + 1) ≠ 0 := by positivity
      show a * (((n : ℚ) + 1 - c / (a * ((n : ℚ) + 1))) / 2) ^ 2 +
        b * ((-c / (a * ((n : ℚ) + 1)) - ((n : ℚ) + 1)) / (2 * r)) ^ 2 + c = 0
      rw [hbr]
      field_simp [ha, hr, ht]
      ring
    have hinj : Function.Injective φ := by
      intro m n hmn
      have hsm := congrArg (fun p : ℚ × ℚ => p.1 - r * p.2) hmn
      simp only [φ] at hsm
      field_simp [hr] at hsm
      have hm : (m : ℚ) + 1 > 0 := by positivity
      have hn : (n : ℚ) + 1 > 0 := by positivity
      have hfac : 2 * a * ((m : ℚ) + 1) * ((n : ℚ) + 1) * ((m : ℚ) - (n : ℚ)) = 0 := by linarith
      have h2a : 2 * a * ((m : ℚ) + 1) * ((n : ℚ) + 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) (ne_of_gt hm)) (ne_of_gt hn)
      have h1 : (m : ℚ) - (n : ℚ) = 0 := (mul_eq_zero.mp hfac).resolve_left h2a
      exact_mod_cast (by linarith : (m : ℚ) = (n : ℚ))
    exact Set.infinite_of_injective_forall_mem hinj hmem
  · set x0 : ℚ := x1 / x3
    set y0 : ℚ := x2 / x3
    have h0 : a * x0 ^ 2 + b * y0 ^ 2 + c = 0 := by
      simp only [x0, y0]
      field_simp [hx3]
      linarith [heq]
    have hxy0 : x0 ≠ 0 ∨ y0 ≠ 0 := by
      by_contra h
      push_neg at h
      exact hc (by simpa [h.1, h.2] using h0)
    let good : Set ℚ := {t : ℚ | a + b * t ^ 2 ≠ 0 ∧ a * x0 + b * t * y0 ≠ 0}
    have hbad_fin : (goodᶜ : Set ℚ).Finite := by
      have h1 : {t : ℚ | a + b * t ^ 2 = 0}.Finite := by
        by_cases hs : ∃ s : ℚ, s ^ 2 = -a / b
        · obtain ⟨s, hs⟩ := hs
          refine (({s, -s} : Set ℚ).toFinite).subset ?_
          intro t ht
          change a + b * t ^ 2 = 0 at ht
          have ht2 : t ^ 2 = -a / b := by
            field_simp [hb]; linarith
          have : t ^ 2 = s ^ 2 := by rw [ht2, hs]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with rfl | rfl <;> simp
        · refine Set.finite_empty.subset ?_
          intro t ht
          change a + b * t ^ 2 = 0 at ht
          have ht2 : t ^ 2 = -a / b := by field_simp [hb]; linarith
          exact (hs ⟨t, ht2⟩).elim
      have h2 : {t : ℚ | a * x0 + b * t * y0 = 0}.Finite := by
        by_cases hy0 : y0 = 0
        · have hx0 : x0 ≠ 0 := by rcases hxy0 with hx | hy; exact hx; exact (hy hy0).elim
          refine Set.finite_empty.subset ?_
          intro t ht
          have : a * x0 = 0 := by simpa [hy0] using ht
          exact (mul_ne_zero ha hx0) this
        · refine (Set.finite_singleton (-a * x0 / (b * y0))).subset ?_
          intro t ht
          change a * x0 + b * t * y0 = 0 at ht
          show t = -a * x0 / (b * y0)
          field_simp [hb, hy0]
          linarith
      refine (h1.union h2).subset ?_
      intro t ht
      simp only [good, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_not] at ht
      exact ht
    have hgood_inf : good.Infinite := by
      have : (Set.univ : Set ℚ).Infinite := Set.infinite_univ
      exact this.diff hbad_fin |> fun h => by simpa [Set.diff_compl] using h
    let s : ℚ → ℚ := fun t => -2 * (a * x0 + b * t * y0) / (a + b * t ^ 2)
    let ψ : ℚ → ℚ × ℚ := fun t => (x0 + s t, y0 + t * s t)
    have hmem : ∀ t ∈ good, ψ t ∈ {p : ℚ × ℚ | a * p.1 ^ 2 + b * p.2 ^ 2 + c = 0} := by
      intro t ⟨hd, _⟩
      show a * (x0 + s t) ^ 2 + b * (y0 + t * s t) ^ 2 + c = 0
      dsimp only [s]
      field_simp [hd]
      nlinarith [h0]
    have hinj : Set.InjOn ψ good := by
      intro t1 ⟨hd1, hn1⟩ t2 ⟨hd2, hn2⟩ h12
      have hx : s t1 = s t2 := by
        have := congrArg Prod.fst h12
        dsimp only [ψ] at this; linarith
      have hy : t1 * s t1 = t2 * s t2 := by
        have := congrArg Prod.snd h12
        dsimp only [ψ] at this; linarith
      have hs1 : s t1 ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hn1) hd1
      rw [hx] at hy
      exact mul_right_cancel₀ (hx ▸ hs1) hy
    exact hgood_inf.image hinj |>.mono (by rintro _ ⟨t, ht, rfl⟩; exact hmem t ht)
