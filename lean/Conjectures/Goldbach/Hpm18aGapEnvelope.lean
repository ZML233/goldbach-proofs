import Mathlib

private lemma exists_assignment (l u : ℤ → ℤ) (E : Finset ℤ) :
    ∀ R : ℤ, (∀ d ∈ E, l d ≤ u d) →
      (∑ d ∈ E, l d) ≤ R → R ≤ (∑ d ∈ E, u d) →
      ∃ g : ℤ → ℤ, (∀ d ∈ E, l d ≤ g d ∧ g d ≤ u d) ∧ (∑ d ∈ E, g d) = R := by
  induction E using Finset.induction_on with
  | empty =>
      intro R hbound hRl hRu
      have hR : R = 0 := by
        rw [Finset.sum_empty] at hRl hRu
        omega
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro d hd
        simp at hd
      · simp [hR]
  | insert a s ha ih =>
      intro R hbound hRl hRu
      rw [Finset.sum_insert ha] at hRl hRu
      have hsu : (∑ d ∈ s, l d) ≤ (∑ d ∈ s, u d) :=
        Finset.sum_le_sum (fun d hd => hbound d (Finset.mem_insert_of_mem hd))
      let x : ℤ := max (l a) (R - ∑ d ∈ s, u d)
      have hxsl : l a ≤ x := le_max_left _ _
      have hxsu : x ≤ u a := by
        apply max_le
        · exact hbound a (Finset.mem_insert_self a s)
        · linarith
      have hrem_l : (∑ d ∈ s, l d) ≤ R - x := by
        have h1 : l a ≤ R - (∑ d ∈ s, l d) := by linarith
        have h2 : R - (∑ d ∈ s, u d) ≤ R - (∑ d ∈ s, l d) := by linarith
        have hx : x ≤ R - (∑ d ∈ s, l d) := max_le h1 h2
        linarith
      have hrem_u : R - x ≤ (∑ d ∈ s, u d) := by
        have hx2 : R - (∑ d ∈ s, u d) ≤ x := le_max_right _ _
        linarith
      obtain ⟨g', hg'b, hg's⟩ := ih (R - x)
        (fun d hd => hbound d (Finset.mem_insert_of_mem hd)) hrem_l hrem_u
      let g : ℤ → ℤ := fun z => if z = a then x else g' z
      refine ⟨g, ?_, ?_⟩
      · intro d hd
        by_cases hda : d = a
        · subst d
          have hga : g a = x := by
            dsimp only [g]
            rw [ite_eq_left rfl]
          rw [hga]
          exact ⟨hxsl, hxsu⟩
        · have hd' : d ∈ s := by
            rcases Finset.mem_insert.mp hd with h | h
            · exact (hda h).elim
            · exact h
          have hgd : g d = g' d := by simp [g, hda]
          rw [hgd]
          exact hg'b d hd'
      · have hsum_s : (∑ d ∈ s, g d) = (∑ d ∈ s, g' d) := by
          apply Finset.sum_congr rfl
          intro d hd
          have hne : d ≠ a := by
            intro h
            subst h
            exact ha hd
          simp [g, hne]
        rw [Finset.sum_insert ha, hsum_s, hg's]
        have hga : g a = x := by
          dsimp only [g]
          rw [ite_eq_left rfl]
        rw [hga]
        ring

private lemma mul_le_max_endpoints (a l u x : ℤ) (hlx : l ≤ x) (hxu : x ≤ u) :
    a * x ≤ max (a * l) (a * u) := by
  by_cases h : 0 ≤ a
  · have h1 : a * x ≤ a * u := mul_le_mul_of_nonneg_left hxu h
    exact le_trans h1 (le_max_right _ _)
  · have h' : a ≤ 0 := le_of_not_ge h
    have h1 : a * x ≤ a * l := mul_le_mul_of_nonpos_left hlx h'
    exact le_trans h1 (le_max_left _ _)

theorem Conjectures.Goldbach.Hpm18aGapEnvelope : (by
  classical
  exact
    ∀ (D : Finset ℤ) (c l u : ℤ → ℤ) (s : ℤ),
    let ok := fun f : ℤ → ℤ => (∀ d ∈ D, l d ≤ f d ∧ f d ≤ u d) ∧ (∑ d ∈ D, f d) = s
    let cost := fun f : ℤ → ℤ => ∑ d ∈ D, c d * f d
    (∃ f, ok f) → ∃ (g : ℤ → ℤ) (t : ℤ), ok g ∧
      cost g = t*s + (∑ d ∈ D, max ((c d-t)*l d) ((c d-t)*u d)) ∧
      ∀ f, ok f → cost f ≤ cost g) := by
  classical
  intro D c l u s
  dsimp only
  let ok : (ℤ → ℤ) → Prop := fun f => (∀ d ∈ D, l d ≤ f d ∧ f d ≤ u d) ∧ (∑ d ∈ D, f d) = s
  let cost : (ℤ → ℤ) → ℤ := fun f => ∑ d ∈ D, c d * f d
  change (∃ f, ok f) → ∃ (g : ℤ → ℤ) (t : ℤ), ok g ∧
      cost g = t*s + (∑ d ∈ D, max ((c d-t)*l d) ((c d-t)*u d)) ∧
      ∀ f, ok f → cost f ≤ cost g
  intro hfeas
  by_cases hD : D = ∅
  · obtain ⟨f0, hf0⟩ := hfeas
    have hs : s = 0 := by
      have h := hf0.2
      rw [hD] at h
      simpa using h.symm
    refine ⟨fun _ => 0, 0, ?_, ?_⟩
    · constructor
      · intro d hd
        simp [hD] at hd
      · simp [hD, hs]
    · constructor
      · simp [cost, hD, hs]
      · intro f hf
        simp [cost, hD]
  have hDne : D.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    exact hD
  obtain ⟨f0, hf0⟩ := hfeas
  have hl_le_u : ∀ d ∈ D, l d ≤ u d := by
    intro d hd
    have h := hf0.1 d hd
    exact le_trans h.1 h.2
  have hsum_l_le_s : (∑ d ∈ D, l d) ≤ s := by
    calc
      (∑ d ∈ D, l d) ≤ ∑ d ∈ D, f0 d :=
        Finset.sum_le_sum (fun d hd => (hf0.1 d hd).1)
      _ = s := hf0.2
  have hsum_s_le_u : s ≤ ∑ d ∈ D, u d := by
    calc
      s = ∑ d ∈ D, f0 d := hf0.2.symm
      _ ≤ ∑ d ∈ D, u d :=
        Finset.sum_le_sum (fun d hd => (hf0.1 d hd).2)
  let T : Finset ℤ := D.image c
  have hTne : T.Nonempty := by
    rcases hDne with ⟨d, hd⟩
    exact ⟨c d, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩
  let M : ℤ := T.max' hTne
  have hMmem : M ∈ T := Finset.max'_mem T hTne
  have hc_le_M : ∀ d ∈ D, c d ≤ M := by
    intro d hd
    exact Finset.le_max' T (c d) (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
  let A : ℤ → ℤ := fun t => ∑ d ∈ D, if t < c d then u d else l d
  let B : ℤ → ℤ := fun t => ∑ d ∈ D, if t ≤ c d then u d else l d
  let S0 : Finset ℤ := (insert (M + 1) T).filter (fun t => A t ≤ s)
  have hA_M1 : A (M + 1) = ∑ d ∈ D, l d := by
    dsimp only [A]
    apply Finset.sum_congr rfl
    intro d hd
    have hle := hc_le_M d hd
    have hnot : ¬ (M + 1 < c d) := by omega
    rw [ite_eq_right hnot]
  have hM1_mem : M + 1 ∈ insert (M + 1) T := Finset.mem_insert_self _ _
  have hM1_S0 : M + 1 ∈ S0 := by
    apply Finset.mem_filter.mpr
    exact ⟨hM1_mem, by rw [hA_M1]; exact hsum_l_le_s⟩
  have hS0ne : S0.Nonempty := ⟨M + 1, hM1_S0⟩
  let t : ℤ := S0.min' hS0ne
  have ht_mem : t ∈ S0 := Finset.min'_mem S0 hS0ne
  have ht_A : A t ≤ s := (Finset.mem_filter.mp ht_mem).2
  have hsum_three (a b cc : ℤ → ℤ) :
      (∑ d ∈ D, if t < c d then a d else if c d < t then b d else cc d) =
        (∑ d ∈ D.filter (fun d => t < c d), a d) +
        (∑ d ∈ D.filter (fun d => c d < t), b d) +
        (∑ d ∈ D.filter (fun d => c d = t), cc d) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases h1 : t < c d
    · have h2 : ¬ c d < t := by omega
      have h3 : c d ≠ t := by omega
      simp [h1, h2, h3]
    · by_cases h2 : c d < t
      · have h3 : c d ≠ t := by omega
        simp [h1, h2, h3]
      · have h3 : c d = t := by omega
        simp [h3]
  have hA_M : A M = ∑ d ∈ D, l d := by
    dsimp only [A]
    apply Finset.sum_congr rfl
    intro d hd
    have hle := hc_le_M d hd
    have hnot : ¬ (M < c d) := by omega
    rw [ite_eq_right hnot]
  have hM_S0 : M ∈ S0 := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_insert_of_mem hMmem, by rw [hA_M]; exact hsum_l_le_s⟩
  have ht_le_M : t ≤ M := Finset.min'_le S0 M hM_S0
  have ht_mem_T : t ∈ T := by
    have hmem : t ∈ insert (M + 1) T := (Finset.mem_filter.mp ht_mem).1
    rcases Finset.mem_insert.mp hmem with h | h
    · omega
    · exact h
  have hBA : ∀ x : ℤ, B x = A (x - 1) := by
    intro x
    dsimp only [B, A]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases h : x ≤ c d
    · have h' : x - 1 < c d := by omega
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : ¬ (x - 1 < c d) := by omega
      rw [ite_eq_right h, ite_eq_right h']
  have hBt : s ≤ B t := by
    rw [hBA t]
    let Tlt : Finset ℤ := T.filter (fun p => p < t)
    by_cases hlt : Tlt.Nonempty
    · let p : ℤ := Tlt.max' hlt
      have hp_mem : p ∈ Tlt := Finset.max'_mem Tlt hlt
      have hp_T : p ∈ T := (Finset.mem_filter.mp hp_mem).1
      have hp_lt_t : p < t := (Finset.mem_filter.mp hp_mem).2
      have hp_not_S0 : p ∉ S0 := by
        intro hpS
        have hle : t ≤ p := Finset.min'_le S0 p hpS
        omega
      have hp_not_le : ¬ A p ≤ s := by
        intro hle
        apply hp_not_S0
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_insert_of_mem hp_T, hle⟩
      have hp_gt : s < A p := lt_of_not_ge hp_not_le
      have hno : ∀ q ∈ T, p < q → t ≤ q := by
        intro q hq hpq
        by_contra hqt
        have hq_lt_t : q < t := lt_of_not_ge hqt
        have hq_mem : q ∈ Tlt := Finset.mem_filter.mpr ⟨hq, hq_lt_t⟩
        have hq_le_p : q ≤ p := Finset.le_max' Tlt q hq_mem
        omega
      have hAeq : A (t - 1) = A p := by
        dsimp only [A]
        apply Finset.sum_congr rfl
        intro d hd
        have hcd_T : c d ∈ T := Finset.mem_image.mpr ⟨d, hd, rfl⟩
        have hiff : p < c d ↔ t - 1 < c d := by
          constructor
          · intro hpc
            have hle : t ≤ c d := hno (c d) hcd_T hpc
            omega
          · intro htc
            omega
        by_cases hpc : p < c d
        · have htc : t - 1 < c d := hiff.mp hpc
          rw [ite_eq_left hpc, ite_eq_left htc]
        · have htc : ¬ (t - 1 < c d) := by
            intro h
            exact hpc (hiff.mpr h)
          rw [ite_eq_right hpc, ite_eq_right htc]
      rw [hAeq]
      exact le_of_lt hp_gt
    · have hA_u : A (t - 1) = ∑ d ∈ D, u d := by
        dsimp only [A]
        apply Finset.sum_congr rfl
        intro d hd
        have hcd_T : c d ∈ T := Finset.mem_image.mpr ⟨d, hd, rfl⟩
        have hnot_lt : ¬ c d < t := by
          intro h
          have hmem : c d ∈ Tlt := Finset.mem_filter.mpr ⟨hcd_T, h⟩
          exact hlt ⟨c d, hmem⟩
        have hlt' : t - 1 < c d := by omega
        rw [ite_eq_left hlt']
      rw [hA_u]
      exact hsum_s_le_u
  let D1 : Finset ℤ := D.filter (fun d => t < c d)
  let D2 : Finset ℤ := D.filter (fun d => c d < t)
  let E : Finset ℤ := D.filter (fun d => c d = t)
  let R : ℤ := s - A t + ∑ d ∈ E, l d
  have hA_sum : A t = (∑ d ∈ D1, u d) + (∑ d ∈ D2, l d) + (∑ d ∈ E, l d) := by
    dsimp only [A, D1, D2, E]
    have h := hsum_three u l l
    have hAeq : (∑ d ∈ D, if t < c d then u d else l d) =
        (∑ d ∈ D, if t < c d then u d else if c d < t then l d else l d) := by
      apply Finset.sum_congr rfl
      intro d hd
      by_cases h : t < c d
      · simp [h]
      · simp [h]
    rw [hAeq, h]
  have hB_sum : B t = (∑ d ∈ D1, u d) + (∑ d ∈ D2, l d) + (∑ d ∈ E, u d) := by
    dsimp only [B, D1, D2, E]
    have h := hsum_three u l u
    have hBeq : (∑ d ∈ D, if t ≤ c d then u d else l d) =
        (∑ d ∈ D, if t < c d then u d else if c d < t then l d else u d) := by
      apply Finset.sum_congr rfl
      intro d hd
      by_cases h1 : t < c d
      · have hle : t ≤ c d := le_of_lt h1
        simp [h1, hle]
      · by_cases h2 : c d < t
        · have hle : ¬ t ≤ c d := by omega
          simp [h1, h2, hle]
        · have h3 : c d = t := by omega
          simp [h3]
    rw [hBeq, h]
  have hR_lower : (∑ d ∈ E, l d) ≤ R := by
    dsimp only [R]
    linarith [ht_A]
  have hR_upper : R ≤ (∑ d ∈ E, u d) := by
    have hdiff : B t - A t = (∑ d ∈ E, u d) - (∑ d ∈ E, l d) := by
      rw [hB_sum, hA_sum]
      ring
    dsimp only [R]
    linarith [hBt, hdiff]
  have hE_sub : ∀ d ∈ E, l d ≤ u d := by
    intro d hd
    exact hl_le_u d (Finset.mem_filter.mp hd).1
  obtain ⟨gc, hgc_bounds, hgc_sum⟩ :=
    exists_assignment l u E R hE_sub hR_lower hR_upper
  let g : ℤ → ℤ := fun d => if t < c d then u d else if c d < t then l d else gc d
  have hgbounds : ∀ d ∈ D, l d ≤ g d ∧ g d ≤ u d := by
    intro d hd
    by_cases hgt : t < c d
    · have hgd : g d = u d := by simp [g, hgt]
      rw [hgd]
      exact ⟨hl_le_u d hd, le_rfl⟩
    · by_cases hlt : c d < t
      · have hgd : g d = l d := by simp [g, hgt, hlt]
        rw [hgd]
        exact ⟨le_rfl, hl_le_u d hd⟩
      · have heq : c d = t := by omega
        have hdE : d ∈ E := Finset.mem_filter.mpr ⟨hd, heq⟩
        have hgd : g d = gc d := by simp [g, hgt, hlt]
        rw [hgd]
        exact hgc_bounds d hdE
  have hsum_g1 : (∑ d ∈ D, g d) =
      (∑ d ∈ D1, u d) + (∑ d ∈ D2, l d) + (∑ d ∈ E, gc d) := by
    dsimp only [g, D1, D2, E]
    exact hsum_three u l gc
  have hsum_g2 : (∑ d ∈ D, g d) = s := by
    calc
      (∑ d ∈ D, g d) = (∑ d ∈ D1, u d) + (∑ d ∈ D2, l d) + (∑ d ∈ E, gc d) := hsum_g1
      _ = (∑ d ∈ D1, u d) + (∑ d ∈ D2, l d) + R := by rw [hgc_sum]
      _ = s := by
        dsimp only [R]
        linarith [hA_sum]
  have hcost_formula : ∀ f : ℤ → ℤ, (∑ d ∈ D, f d) = s →
      cost f = t*s + ∑ d ∈ D, (c d - t) * f d := by
    intro f hfsum
    dsimp only [cost]
    calc
      (∑ d ∈ D, c d * f d) = ∑ d ∈ D, (t * f d + (c d - t) * f d) := by
        apply Finset.sum_congr rfl
        intro d hd
        ring
      _ = (∑ d ∈ D, t * f d) + ∑ d ∈ D, (c d - t) * f d := by
        rw [Finset.sum_add_distrib]
      _ = t * (∑ d ∈ D, f d) + ∑ d ∈ D, (c d - t) * f d := by
        rw [← Finset.mul_sum]
      _ = t*s + ∑ d ∈ D, (c d - t) * f d := by
        rw [hfsum]
  have hterm : ∀ d ∈ D, (c d - t) * g d = max ((c d - t) * l d) ((c d - t) * u d) := by
    intro d hd
    by_cases hgt : t < c d
    · have hgd : g d = u d := by simp [g, hgt]
      have hle : (c d - t) * l d ≤ (c d - t) * u d :=
        mul_le_mul_of_nonneg_left (hl_le_u d hd) (by omega)
      rw [hgd, max_eq_right hle]
    · by_cases hlt : c d < t
      · have hgd : g d = l d := by simp [g, hgt, hlt]
        have hle : (c d - t) * u d ≤ (c d - t) * l d :=
          mul_le_mul_of_nonpos_left (hl_le_u d hd) (by omega)
        rw [hgd, max_eq_left hle]
      · have heq : c d = t := by omega
        have hzero : c d - t = 0 := by omega
        simp [g, hgt, hlt, hzero]
  have hcost_g : cost g = t*s + ∑ d ∈ D, max ((c d - t) * l d) ((c d - t) * u d) := by
    rw [hcost_formula g hsum_g2]
    congr 1
    apply Finset.sum_congr rfl
    intro d hd
    exact hterm d hd
  have hopt : ∀ f, ok f → cost f ≤ cost g := by
    intro f hf
    have hcost_f := hcost_formula f hf.2
    have hle : (∑ d ∈ D, (c d - t) * f d) ≤
        ∑ d ∈ D, max ((c d - t) * l d) ((c d - t) * u d) := by
      apply Finset.sum_le_sum
      intro d hd
      have hbd := hf.1 d hd
      exact mul_le_max_endpoints (c d - t) (l d) (u d) (f d) hbd.1 hbd.2
    rw [hcost_f, hcost_g]
    linarith [hle]
  refine ⟨g, t, ?_⟩
  constructor
  · exact ⟨hgbounds, hsum_g2⟩
  · constructor
    · exact hcost_g
    · exact hopt
