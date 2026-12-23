import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomSeedC10C13 : (by classical exact ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] {D : Set E} {x : E} {f : E → F} {df : E → E →L[ℝ] F}, (∀ {y : E} {t : ℝ}, y ∈ D → 0 ≤ t → t • y ∈ D) → Submodule.span ℝ D = ⊤ → Filter.Eventually (fun y => ContinuousAt f y) (nhds x) → Filter.Eventually (fun y => ∀ v ∈ D, HasDerivWithinAt (fun t : ℝ => f (y + t • v)) (df y v) (Set.Ici 0) 0) (nhds x) → ContinuousAt df x → HasStrictFDerivAt f (df x) x) := by
  classical
  intro E F _ _ _ _ _ D x f df hD_cone hD_span hcont hderiv hcont_df
  -- Step 1: Extract a finite basis of E contained in D.
  obtain ⟨s, hsD, hspan_s, hli_s⟩ := exists_linearIndependent ℝ D
  let b : Module.Basis s ℝ E := Module.Basis.mk hli_s (by rw [Subtype.range_coe, hspan_s, hD_span])
  have : Finite s := b.linearIndependent.finite
  let _ : Fintype s := Fintype.ofFinite s
  let n := Fintype.card s
  let e : Fin n ≃ s := (Fintype.equivFin s).symm
  let b' : Module.Basis (Fin n) ℝ E := b.reindex e.symm
  have hb'D : ∀ i : Fin n, b' i ∈ D := by
    intro i
    simp only [b', Module.Basis.reindex_apply, Equiv.symm_symm]
    have hbe : b (e i) = (e i : E) := Module.Basis.mk_apply hli_s _ (e i)
    rw [hbe]
    exact hsD (e i).2
  -- Step 2: Uniform coordinate bound ∑ i, |b'.repr h i| * ‖b' i‖ ≤ C * ‖h‖.
  let L : Fin n → E →L[ℝ] ℝ := fun i => (b'.coord i).toContinuousLinearMap
  let C : ℝ := ∑ i : Fin n, ‖L i‖ * ‖b' i‖
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hcoord_bound : ∀ h : E, ∑ i : Fin n, |b'.repr h i| * ‖b' i‖ ≤ C * ‖h‖ := by
    intro h
    calc ∑ i : Fin n, |b'.repr h i| * ‖b' i‖
        = ∑ i : Fin n, ‖L i h‖ * ‖b' i‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [L, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin n, (‖L i‖ * ‖h‖) * ‖b' i‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm (L i) h) (norm_nonneg _)
      _ = C * ‖h‖ := by
          simp only [C, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
  -- Step 3: 1D mean value inequality along any cone direction w ∈ D.
  have hmvt : ∀ {r ε : ℝ} {y w : E},
      (∀ z ∈ Metric.ball x r, ContinuousAt f z) →
      (∀ z ∈ Metric.ball x r, ∀ v ∈ D,
        HasDerivWithinAt (fun t : ℝ => f (z + t • v)) (df z v) (Set.Ici 0) 0) →
      (∀ z ∈ Metric.ball x r, ‖df z - df x‖ ≤ ε) →
      y ∈ Metric.ball x r → w ∈ D → y + w ∈ Metric.ball x r →
      ‖f (y + w) - f y - df x w‖ ≤ ε * ‖w‖ := by
    intro r ε y w hcf hdf hbdf hy hw hyw
    let g : ℝ → F := fun t => f (y + t • w) - df x (t • w)
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, y + t • w ∈ Metric.ball x r := by
      intro t ht
      have := (convex_ball x r) hy hyw (show 0 ≤ 1 - t by linarith [ht.2]) ht.1 (by ring)
      convert this using 1
      simp only [smul_add, sub_smul, one_smul]
      abel
    have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
      intro t ht
      have hf_c : ContinuousAt (fun s : ℝ => f (y + s • w)) t :=
        ContinuousAt.comp (g := f) (f := fun s : ℝ => y + s • w)
          (hcf _ (hseg t ht)) (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
      have hl_c : ContinuousAt (fun s : ℝ => df x (s • w)) t :=
        ContinuousAt.comp (g := df x) (f := fun s : ℝ => s • w)
          (df x).continuous.continuousAt (continuousAt_id.smul continuousAt_const)
      exact (hf_c.sub hl_c).continuousWithinAt
    have hg_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        HasDerivWithinAt g ((df (y + t • w) - df x) w) (Set.Ici t) t := by
      intro t ht
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_of_lt ht.2⟩
      have hshift : HasDerivWithinAt (fun u : ℝ => f ((y + t • w) + u • w))
          (df (y + t • w) w) (Set.Ici 0) (t - t) := by
        simpa [sub_self] using hdf _ (hseg t ht_mem) w hw
      have hsub : HasDerivWithinAt (fun s : ℝ => s - t) 1 (Set.Ici t) t :=
        ((hasDerivAt_id t).sub_const t).hasDerivWithinAt
      have hmaps : Set.MapsTo (fun s : ℝ => s - t) (Set.Ici t) (Set.Ici 0) :=
        fun s hs => show 0 ≤ s - t from sub_nonneg.mpr hs
      have hcomp := HasDerivWithinAt.scomp t
        (h := fun s : ℝ => s - t) hshift hsub hmaps
      have hcomp' : HasDerivWithinAt (fun s : ℝ => f (y + s • w))
          (df (y + t • w) w) (Set.Ici t) t := by
        convert hcomp using 1
        · ext s; congr 1; simp [sub_smul]
        · simp
      have hlin : HasDerivWithinAt (fun s : ℝ => df x (s • w)) (df x w) (Set.Ici t) t := by
        have h1 : HasDerivAt (fun s : ℝ => s • w) ((1 : ℝ) • w) t := (hasDerivAt_id t).smul_const w
        have h2 : HasDerivAt (fun s : ℝ => df x (s • w)) (df x ((1 : ℝ) • w)) t :=
          (df x).hasFDerivAt.comp_hasDerivAt t h1
        simpa using h2.hasDerivWithinAt
      simpa only [g, sub_apply] using hcomp'.fun_sub hlin
    have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖(df (y + t • w) - df x) w‖ ≤ ε * ‖w‖ := by
      intro t ht
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_of_lt ht.2⟩
      exact le_trans (ContinuousLinearMap.le_opNorm _ w)
        (mul_le_mul_of_nonneg_right (hbdf _ (hseg t ht_mem)) (norm_nonneg w))
    have hres := norm_image_sub_le_of_norm_deriv_right_le_segment
      hg_cont hg_deriv hbound 1 (by norm_num)
    have heq : f (y + w) - f y - df x w = g 1 - g 0 := by simp [g]; abel
    rw [heq]
    simpa using hres
  -- Step 4: Verify HasStrictFDerivAt via isLittleO_iff.
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let ε' : ℝ := ε / (C + 1)
  have hε'_pos : 0 < ε' := div_pos hε (by linarith)
  have hball_df : Filter.Eventually (fun z => ‖df z - df x‖ ≤ ε') (nhds x) := by
    have := hcont_df.tendsto
    rw [Metric.tendsto_nhds] at this
    filter_upwards [this ε' hε'_pos] with z hz
    rw [dist_eq_norm] at hz
    exact le_of_lt hz
  have hall : Filter.Eventually (fun z =>
      ContinuousAt f z ∧
      (∀ v ∈ D, HasDerivWithinAt (fun t : ℝ => f (z + t • v)) (df z v) (Set.Ici 0) 0) ∧
      ‖df z - df x‖ ≤ ε') (nhds x) :=
    hcont.and (hderiv.and hball_df)
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hall
  have hcf : ∀ z ∈ Metric.ball x r, ContinuousAt f z := fun z hz => (hr hz).1
  have hdf : ∀ z ∈ Metric.ball x r, ∀ v ∈ D,
      HasDerivWithinAt (fun t : ℝ => f (z + t • v)) (df z v) (Set.Ici 0) 0 := fun z hz => (hr hz).2.1
  have hbdf : ∀ z ∈ Metric.ball x r, ‖df z - df x‖ ≤ ε' := fun z hz => (hr hz).2.2
  let δ : ℝ := r / (1 + 2 * C)
  have hδ_pos : 0 < δ := div_pos hr_pos (by linarith)
  have hprod : Metric.ball x δ ×ˢ Metric.ball x δ ∈ nhds (x, x) :=
    prod_mem_nhds (Metric.ball_mem_nhds x hδ_pos) (Metric.ball_mem_nhds x hδ_pos)
  filter_upwards [hprod] with p hp
  set y : E := p.2
  set h : E := p.1 - p.2
  have hp1_eq : p.1 = y + h := by simp [y, h]
  have hy_δ : ‖y - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hp.2
  have hyh_δ : ‖y + h - x‖ < δ := by simpa [hp1_eq, Metric.mem_ball, dist_eq_norm] using hp.1
  have hh_lt : ‖h‖ < 2 * δ := by
    calc ‖h‖ = ‖(y + h - x) - (y - x)‖ := by congr 1; abel
      _ ≤ ‖y + h - x‖ + ‖y - x‖ := norm_sub_le _ _
      _ < δ + δ := add_lt_add hyh_δ hy_δ
      _ = 2 * δ := by ring
  let c : Fin n → ℝ := fun i => b'.repr h i
  let u : ℕ → E := fun k => y + ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), c i • b' i
  have hu_mem : ∀ k : ℕ, u k ∈ Metric.ball x r := by
    intro k
    rw [Metric.mem_ball, dist_eq_norm]
    have hsum_le : ‖∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), c i • b' i‖ ≤ C * ‖h‖ := by
      calc ‖∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), c i • b' i‖
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), ‖c i • b' i‖ := norm_sum_le _ _
        _ = ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), |c i| * ‖b' i‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ i : Fin n, |c i| * ‖b' i‖ :=
            Finset.sum_le_univ_sum_of_nonneg (fun i => mul_nonneg (abs_nonneg _) (norm_nonneg _))
        _ ≤ C * ‖h‖ := hcoord_bound h
    calc ‖u k - x‖ = ‖(y - x) + ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), c i • b' i‖ := by
          congr 1; simp [u]; abel
      _ ≤ ‖y - x‖ + ‖∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), c i • b' i‖ := norm_add_le _ _
      _ ≤ ‖y - x‖ + C * ‖h‖ := by linarith
      _ < δ + C * (2 * δ) := by
          have : C * ‖h‖ ≤ C * (2 * δ) := mul_le_mul_of_nonneg_left (le_of_lt hh_lt) hC_nonneg
          linarith
      _ = r := by
          simp only [δ]
          field_simp
  have hu_step : ∀ i : Fin n, u ((i : ℕ) + 1) = u (i : ℕ) + c i • b' i := by
    intro i
    simp only [u]
    have hfilt : Finset.univ.filter (fun j : Fin n => (j : ℕ) < (i : ℕ) + 1) =
        insert i (Finset.univ.filter (fun j : Fin n => (j : ℕ) < (i : ℕ))) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hj
        by_cases hji : j = i
        · exact Or.inl hji
        · exact Or.inr (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) (fun h' => hji (Fin.ext h')))
      · rintro (rfl | hj)
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt hj
    have hni : i ∉ Finset.univ.filter (fun j : Fin n => (j : ℕ) < (i : ℕ)) := by simp
    rw [hfilt, Finset.sum_insert hni]
    abel
  have hu_0 : u 0 = y := by simp [u]
  have hu_n : u n = y + h := by
    simp only [u]
    have : Finset.univ.filter (fun i : Fin n => (i : ℕ) < n) = Finset.univ := by
      ext i; exact iff_of_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩) (Finset.mem_univ _)
    rw [this]
    congr 1
    exact b'.sum_repr h
  have hstep_bound : ∀ i : Fin n,
      ‖f (u ((i : ℕ) + 1)) - f (u (i : ℕ)) - df x (c i • b' i)‖ ≤ ε' * (|c i| * ‖b' i‖) := by
    intro i
    by_cases hci : 0 ≤ c i
    · have hwD : c i • b' i ∈ D := hD_cone (hb'D i) hci
      have h1 := hmvt hcf hdf hbdf (hu_mem i) hwD (by rw [← hu_step i]; exact hu_mem ((i : ℕ) + 1))
      rw [← hu_step i] at h1
      simpa [norm_smul, Real.norm_eq_abs] using h1
    · push Not at hci
      have hneg : 0 ≤ -c i := by linarith
      have hwD : (-c i) • b' i ∈ D := hD_cone (hb'D i) hneg
      have hadd : u ((i : ℕ) + 1) + (-c i) • b' i = u (i : ℕ) := by
        rw [hu_step i]; simp [neg_smul]
      have h1 := hmvt hcf hdf hbdf (hu_mem ((i : ℕ) + 1)) hwD (by rw [hadd]; exact hu_mem i)
      rw [hadd] at h1
      have heq : ‖f (u ((i : ℕ) + 1)) - f (u (i : ℕ)) - df x (c i • b' i)‖ =
          ‖f (u (i : ℕ)) - f (u ((i : ℕ) + 1)) - df x ((-c i) • b' i)‖ := by
        rw [← norm_neg]
        congr 1
        simp [neg_smul]
        abel
      rw [heq]
      simpa [norm_smul, Real.norm_eq_abs] using h1
  have htel : f (u n) - f (u 0) - df x h =
      ∑ i : Fin n, (f (u ((i : ℕ) + 1)) - f (u (i : ℕ)) - df x (c i • b' i)) := by
    have hsum1 : ∑ i : Fin n, (f (u ((i : ℕ) + 1)) - f (u (i : ℕ))) = f (u n) - f (u 0) :=
      Fin.sum_univ_eq_sum_range (fun k => f (u (k + 1)) - f (u k)) n ▸
        Finset.sum_range_sub (fun k => f (u k)) n
    have hsum2 : ∑ i : Fin n, df x (c i • b' i) = df x h := by
      rw [← map_sum]
      congr 1
      exact b'.sum_repr h
    rw [Finset.sum_sub_distrib, hsum1, hsum2]
  rw [hp1_eq, ← hu_n, ← hu_0, htel]
  calc ‖∑ i : Fin n, (f (u ((i : ℕ) + 1)) - f (u (i : ℕ)) - df x (c i • b' i))‖
      ≤ ∑ i : Fin n, ‖f (u ((i : ℕ) + 1)) - f (u (i : ℕ)) - df x (c i • b' i)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n, ε' * (|c i| * ‖b' i‖) := Finset.sum_le_sum (fun i _ => hstep_bound i)
    _ = ε' * ∑ i : Fin n, |c i| * ‖b' i‖ := by rw [← Finset.mul_sum]
    _ ≤ ε' * (C * ‖h‖) := mul_le_mul_of_nonneg_left (hcoord_bound h) (le_of_lt hε'_pos)
    _ ≤ ε * ‖h‖ := by
        have : ε' * C ≤ ε := by
          simp only [ε']
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
        nlinarith [norm_nonneg h]
