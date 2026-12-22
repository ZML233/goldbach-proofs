import Mathlib

theorem Conjectures.Bsd.ClosureDecayLimit : (
by classical exact ∀ {J ι : Type*} [Fintype J] {l : Filter ι} [Filter.NeBot l] {b k : ℝ} {w : J → ℝ} {F : ι → ℝ → ℝ} {G : ι → J → ℝ → ℝ} {f : ℝ → ℝ} {g : J → ℝ → ℝ} {d : ℝ}, (∀ᶠ i in l, ContinuousOn (F i) (Set.Ici 0) ∧ AntitoneOn (F i) (Set.Ici 0) ∧ (∀ j : J, AntitoneOn (G i j) (Set.Ici 0)) ∧ (∀ x : ℝ, 0 ≤ x → ∀ b' : ℝ, b - k * F i x + (∑ j : J, w j * (F i x - G i j x)) < b' → ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), F i (x + h) - F i x ≤ h * b')) → (∀ j : J, 0 ≤ w j) → (∀ x : ℝ, 0 ≤ x → Filter.Tendsto (fun i : ι => F i x) l (nhds (f x))) → (∀ j : J, ∀ x : ℝ, 0 ≤ x → Filter.Tendsto (fun i : ι => G i j x) l (nhds (g j x))) → HasDerivAt f d 0 → (∀ j : J, ContinuousAt (g j) 0) → d ≤ b - k * f 0 + (∑ j : J, w j * (f 0 - g j 0))
) := by
  intro J ι _ l _ b k w F G f g d hev hw hF hG hd hg
  have hsec : ∀ t : ℝ, 0 < t → f t - f 0 ≤
      t * (b - min (k * f 0) (k * f t) + ∑ j : J, w j * (f 0 - g j t)) := by
    intro t ht
    have hev2 : ∀ᶠ i in l, F i t - F i 0 ≤
        t * (b - min (k * F i 0) (k * F i t) + ∑ j : J, w j * (F i 0 - G i j t)) := by
      filter_upwards [hev] with i hi
      obtain ⟨hc, ha, hga, hup⟩ := hi
      set C := b - min (k * F i 0) (k * F i t) + ∑ j : J, w j * (F i 0 - G i j t) with hC
      have hcx : ∀ x : ℝ, 0 ≤ x → x ≤ t →
          b - k * F i x + ∑ j : J, w j * (F i x - G i j x) ≤ C := by
        intro x hx0 hxt
        have h1 : F i x ≤ F i 0 := ha (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx0) hx0
        have h2 : F i t ≤ F i x := ha (Set.mem_Ici.2 hx0) (Set.mem_Ici.2 ht.le) hxt
        have h3 : min (k * F i 0) (k * F i t) ≤ k * F i x := by
          rcases le_total 0 k with hk | hk
          · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left h2 hk)
          · exact (min_le_left _ _).trans (mul_le_mul_of_nonpos_left h1 hk)
        have h4 : ∑ j : J, w j * (F i x - G i j x) ≤ ∑ j : J, w j * (F i 0 - G i j t) := by
          apply Finset.sum_le_sum
          intro j _
          have h5 : G i j t ≤ G i j x := hga j (Set.mem_Ici.2 hx0) (Set.mem_Ici.2 ht.le) hxt
          exact mul_le_mul_of_nonneg_left (by linarith) (hw j)
        rw [hC]
        linarith
      have hbound : ∀ x ∈ Set.Ico (0 : ℝ) t, ∀ r, (fun _ : ℝ => C) x < r →
          ∃ᶠ z in nhdsWithin x (Set.Ioi x), slope (F i) x z < r := by
        intro x hx r hr
        have hr' : C < r := hr
        have hcx' := hcx x hx.1 hx.2.le
        have hE := hup x hx.1 ((C + r) / 2) (by linarith)
        have htend : Filter.Tendsto (fun z : ℝ => z - x) (nhdsWithin x (Set.Ioi x))
            (nhdsWithin 0 (Set.Ioi 0)) := by
          apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
          · have h0 : Filter.Tendsto (fun z : ℝ => z - x) (nhds x) (nhds (x - x)) :=
              Filter.Tendsto.sub Filter.tendsto_id tendsto_const_nhds
            rw [sub_self] at h0
            exact h0.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with z hz
            exact sub_pos.2 (Set.mem_Ioi.1 hz)
        have hE2 := htend.eventually hE
        apply Filter.Eventually.frequently
        filter_upwards [hE2, self_mem_nhdsWithin] with z hz1 hz2
        have hz : 0 < z - x := sub_pos.2 hz2
        rw [show x + (z - x) = z by ring] at hz1
        rw [slope_def_field, div_lt_iff₀ hz]
        have h6 : (z - x) * ((C + r) / 2) < (z - x) * r := mul_lt_mul_of_pos_left (by linarith) hz
        linarith
      have hB' : ∀ x ∈ Set.Ico (0 : ℝ) t,
          HasDerivWithinAt (fun x => F i 0 + C * x) ((fun _ : ℝ => C) x) (Set.Ici x) x := by
        intro x _
        have h7 : HasDerivAt (fun x => F i 0 + C * x) C x := by
          simpa using ((hasDerivAt_id x).const_mul C).const_add (F i 0)
        exact h7.hasDerivWithinAt
      have key := image_le_of_liminf_slope_right_le_deriv_boundary (f := F i) (a := 0) (b := t)
        (hc.mono Set.Icc_subset_Ici_self) (B := fun x => F i 0 + C * x) (B' := fun _ => C)
        (by simp) (by fun_prop) hB' hbound (Set.right_mem_Icc.2 ht.le)
      have key' : F i t ≤ F i 0 + C * t := key
      linarith
    have hL : Filter.Tendsto (fun i => F i t - F i 0) l (nhds (f t - f 0)) :=
      (hF t ht.le).sub (hF 0 le_rfl)
    have hR : Filter.Tendsto
        (fun i => t * (b - min (k * F i 0) (k * F i t) + ∑ j : J, w j * (F i 0 - G i j t))) l
        (nhds (t * (b - min (k * f 0) (k * f t) + ∑ j : J, w j * (f 0 - g j t)))) := by
      apply Filter.Tendsto.const_mul
      apply Filter.Tendsto.add
      · exact tendsto_const_nhds.sub (((hF 0 le_rfl).const_mul k).min ((hF t ht.le).const_mul k))
      · apply tendsto_finsetSum
        intro j _
        exact ((hF 0 le_rfl).sub (hG j t ht.le)).const_mul (w j)
    exact le_of_tendsto_of_tendsto hL hR hev2
  have hslope := hd.tendsto_slope_zero_right
  have hRlim : Filter.Tendsto
      (fun t => b - min (k * f 0) (k * f t) + ∑ j : J, w j * (f 0 - g j t))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (b - min (k * f 0) (k * f 0) + ∑ j : J, w j * (f 0 - g j 0))) := by
    apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
    apply Filter.Tendsto.add
    · exact tendsto_const_nhds.sub (tendsto_const_nhds.min (hd.continuousAt.tendsto.const_mul k))
    · apply tendsto_finsetSum
      intro j _
      exact (tendsto_const_nhds.sub (hg j).tendsto).const_mul (w j)
  have hle := le_of_tendsto_of_tendsto hslope hRlim (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have h8 := hsec t ht'
    rw [zero_add, smul_eq_mul, inv_mul_le_iff₀ ht']
    exact h8)
  rw [min_self] at hle
  exact hle
