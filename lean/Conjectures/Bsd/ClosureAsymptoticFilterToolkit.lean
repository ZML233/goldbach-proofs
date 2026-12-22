import Mathlib

theorem Conjectures.Bsd.ClosureAsymptoticFilterToolkit : (by
  classical
  exact
    (∀ {x y z : ℕ → ℝ} {c : ℝ}, Filter.Tendsto x (Filter.hyperfilter ℕ : Filter ℕ) (nhds (0 : ℝ)) →
          Filter.Tendsto y (Filter.hyperfilter ℕ : Filter ℕ) (nhds c) → c ≤ 0 →
          Filter.Tendsto z (Filter.hyperfilter ℕ : Filter ℕ) (nhds (0 : ℝ)) →
          ∃ δ : ℕ → ℝ, (∀ i, 0 ≤ δ i) ∧ Filter.Tendsto δ (Filter.hyperfilter ℕ : Filter ℕ) (nhds (0 : ℝ)) ∧
            ∀ i, x i ≤ δ i ∧ ∀ r ∈ Set.Icc (0 : ℝ) 2, y i + r * z i ≤ δ i) ∧
        (∀ {ι : Type*} {l : Filter ι} {x : ι → ℝ} {r : ℝ} {b : ℝ → ℝ},
          Filter.Tendsto b (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : ℝ)) →
          (∀ t > 0, ∃ bi : ι → ℝ, Filter.Tendsto bi l (nhds (b t)) ∧
            ∀ᶠ i in l, dist (x i) r ≤ bi i) →
          Filter.Tendsto x l (nhds r)) ∧
        (∀ {ι : Type*} {κ : Type*} {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
          (U : Ultrafilter ι) (F : Filter κ), Filter.NeBot F →
          (∃ n : ι → ℕ, Filter.Tendsto n (U : Filter ι) Filter.atTop) →
          ∀ {P : κ → ι → Prop} {f : κ → ι → α} {g : κ → α} {a : α},
            (∀ k, ∀ᶠ i in (U : Filter ι), P k i) →
            (∀ k, Filter.Tendsto (f k) (U : Filter ι) (nhds (g k))) →
            Filter.Tendsto g F (nhds a) →
            ∃ d : ι → κ, (∀ᶠ i in (U : Filter ι), P (d i) i) ∧
              Filter.Tendsto (fun i => f (d i) i) (U : Filter ι) (nhds a))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x y z c hx hy hc hz
    refine ⟨fun i => max |x i| (y i + 2 * |z i|), fun i => le_max_of_le_left (abs_nonneg _),
      ?_, fun i => ⟨le_max_of_le_left (le_abs_self _), ?_⟩⟩
    · simpa only [abs_zero, mul_zero, add_zero, max_eq_left hc] using
        hx.abs.max (hy.add (hz.abs.const_mul 2))
    · intro r hr
      exact le_max_of_le_right (add_le_add_right
        (mul_le_mul_of_nonneg_left (le_abs_self _) hr.1 |>.trans
          (mul_le_mul_of_nonneg_right hr.2 (abs_nonneg _))) _)
  · intro ι l x r b hb h
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨t, ht, hbt⟩ := (eventually_mem_nhdsWithin.and (hb.eventually (gt_mem_nhds hε))).exists
    obtain ⟨bi, hbi, hi⟩ := h t ht
    filter_upwards [hi, hbi.eventually (gt_mem_nhds hbt)] with i hi' hi''
    exact lt_of_le_of_lt hi' hi''
  · intro ι κ α _ _ U F hF hn P f g a hp hf hg
    obtain ⟨n, hn⟩ := hn
    obtain ⟨B, hB⟩ := Filter.exists_antitone_basis (nhds a)
    have hK (j : ℕ) : ∃ k, B j ∈ nhds (g k) := by
      obtain ⟨k, hk⟩ := (hg.eventually (Filter.eventually_mem_set.mpr
        (interior_mem_nhds.mpr (hB.mem j)))).exists
      exact ⟨k, mem_interior_iff_mem_nhds.mp hk⟩
    choose k hk using hK
    let Q (i : ι) (j : ℕ) := P (k j) i ∧ f (k j) i ∈ B j
    let m (i : ι) := Nat.findGreatest (Q i) (n i)
    have good (j : ℕ) : ∀ᶠ i in (U : Filter ι), j ≤ m i ∧ Q i (m i) := by
      filter_upwards [hn.eventually (Filter.eventually_ge_atTop j), hp (k j),
        (hf (k j)).eventually (Filter.eventually_mem_set.mpr (hk j))] with i hi hi' hi''
      have hq : Q i j := ⟨hi', hi''⟩
      exact ⟨Nat.le_findGreatest hi hq, Nat.findGreatest_spec hi hq⟩
    refine ⟨fun i => k (m i), (good 0).mono (fun i hi => hi.2.1), ?_⟩
    rw [Filter.tendsto_def]
    intro s hs
    obtain ⟨j, hj⟩ := hB.mem_iff.mp hs
    exact (good j).mono fun i hi => hj (hB.antitone hi.1 hi.2.2)
