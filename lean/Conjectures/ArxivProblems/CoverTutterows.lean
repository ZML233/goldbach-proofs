import Mathlib

theorem Conjectures.ArxivProblems.CoverTutterows : (∀ n : ℕ,
letI := Classical.propDecidable
let U := (Finset.univ : Finset (Fin n))
let S := U.powerset
let hit := fun (H : Finset (Finset (Fin n))) (X : Finset (Fin n)) => ∃ E ∈ H, E ⊆ X
∀ (H B : Finset (Finset (Fin n))) (d : ℕ) (δ : ℝ), 0 < δ → δ < 1 → B.Nonempty →
(∀ I ∈ S, ¬hit H I → ∃ R ∈ B, (I ∩ R).card ≤ d ∧ ¬hit H ((U \ R) ∪ I)) →
∃ f g : Finset (Fin n) → Finset (Fin n), ∀ I ∈ S, ¬hit H I →
 f I ⊆ I ∧ I ⊆ g (f I) ∧ ((f I).card:ℝ)*δ ≤ 2*(Real.log B.card + d * Real.log 2) ∧
 ∃ T ⊆ g (f I), (T.card:ℝ) ≤ δ*(g (f I)).card ∧ ¬hit H (g (f I) \ T)) := by
  classical
  intro n
  letI := Classical.propDecidable
  intro U S hit H B d δ hδ _hδ1 hb h
  let good (F R : Finset (Fin n)) := ¬ hit H ((U \ R) ∪ F)
  let w (F R : Finset (Fin n)) : ℝ :=
    if good F R then (1/2:ℝ)^(F ∩ R).card else 0
  let W (F : Finset (Fin n)) := ∑ R ∈ B, w F R
  let P (F : Finset (Fin n)) := W F * Real.exp (F.card * δ / 2)
  let c (F : Finset (Fin n)) (i : Fin n) (R : Finset (Fin n)) : ℝ :=
    if i ∈ R \ F then w F R else 0
  let g (F : Finset (Fin n)) := U.filter fun i => (∑ R ∈ B, c F i R) ≤ δ * W F
  have hw (F R) : 0 ≤ w F R := by unfold w; split <;> positivity
  have hW (F) : 0 ≤ W F := Finset.sum_nonneg fun R _ => hw F R
  have hm (I : Finset (Fin n)) : ∃ F ⊆ I, ∀ J ⊆ I, P F ≤ P J := by
    obtain ⟨F,hf,hm⟩ := Finset.exists_min_image I.powerset P ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
    exact ⟨F, Finset.mem_powerset.mp hf, fun J hj => hm J (Finset.mem_powerset.mpr hj)⟩
  choose f hf hmin using hm
  refine ⟨f,g,?_⟩
  intro I hi hn
  let F := f I
  have hF : F ⊆ I := hf I
  obtain ⟨R₀,hR₀,hcard,hgood⟩ := h I hi hn
  have hg₀ : good F R₀ := by
    rintro ⟨E,he,hs⟩
    exact hgood ⟨E,he,hs.trans (Finset.union_subset_union (Finset.Subset.refl _) hF)⟩
  have hl : (1/2:ℝ)^d ≤ W F := by
    refine le_trans ?_ (Finset.single_le_sum (f := w F) (fun R _ => hw F R) hR₀)
    unfold w; rw [if_pos hg₀]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      ((Finset.card_le_card (Finset.inter_subset_inter hF (Finset.Subset.refl R₀))).trans hcard)
  have hpos : 0 < W F := lt_of_lt_of_le (by positivity) hl
  refine ⟨hF,?_,?_,?_⟩
  · intro i hi'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    by_cases hif : i ∈ F
    · change i ∈ f I at hif; simpa [c,hif] using (mul_nonneg hδ.le (hW F))
    have hstep : W (insert i F) + (∑ R ∈ B, c F i R) / 2 ≤ W F := by
      unfold W
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro R _
      have mono : good (insert i F) R → good F R := by
        rintro hh ⟨E,he,hs⟩
        exact hh ⟨E,he,hs.trans (Finset.union_subset_union (Finset.Subset.refl _)
          (Finset.subset_insert _ _))⟩
      by_cases hg : good (insert i F) R
      · by_cases hr : i ∈ R
        · have eq : insert i F ∩ R = insert i (F ∩ R) := by ext; simp; grind
          simp only [c, w, if_pos hg, if_pos (mono hg), eq,
            Finset.card_insert_of_notMem (show i ∉ F ∩ R by simp [hif]),
            if_pos (Finset.mem_sdiff.mpr ⟨hr,hif⟩), pow_succ]
          linarith
        · have eq : insert i F ∩ R = F ∩ R := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert]
            grind
          simp [c,w,hg,mono hg,eq,hr]
      · have z : w (insert i F) R = 0 := if_neg hg
        rw [z]
        unfold c
        split <;> linarith [hw F R]
    have hpi : P F ≤ P (insert i F) := hmin I _ (Finset.insert_subset hi' hF)
    unfold P at hpi
    rw [Finset.card_insert_of_notMem hif, Nat.cast_add, Nat.cast_one,
      show ((F.card:ℝ)+1)*δ/2 = δ/2 + F.card*δ/2 by ring, Real.exp_add, ← mul_assoc] at hpi
    have hq := le_of_mul_le_mul_right hpi (Real.exp_pos _)
    have hr := mul_le_mul_of_nonneg_right hq (Real.exp_pos (-(δ/2))).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hr
    have ha := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(δ/2))) hpos.le
    linarith
  · have hp : P F ≤ P ∅ := hmin I _ (Finset.empty_subset _)
    have he : W ∅ ≤ B.card := by
      calc
        _ ≤ ∑ _R ∈ B, (1:ℝ) := by
          apply Finset.sum_le_sum
          intro R _
          simp only [w,Finset.empty_inter,Finset.card_empty,pow_zero]
          split <;> norm_num
        _ = _ := by simp
    have hh : (1/2:ℝ)^d * Real.exp (F.card*δ/2) ≤ B.card := by
      refine le_trans (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le) (hp.trans ?_)
      simpa [P] using he
    have hx := Real.log_le_log (by positivity) hh
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_div (by norm_num)
      (by norm_num), Real.log_one, Real.log_exp] at hx
    change (F.card:ℝ) * δ ≤ _
    linarith
  · let T (R : Finset (Fin n)) := (g F).filter fun i => i ∈ R \ F
    have ha : ∑ R ∈ B, (T R).card * w F R ≤ (δ * (g F).card) * W F := by
      calc
        _ = ∑ R ∈ B, ∑ i ∈ g F, c F i R := by
          apply Finset.sum_congr rfl
          intro R _
          simp only [c, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,T]
        _ = ∑ i ∈ g F, ∑ R ∈ B, c F i R := Finset.sum_comm
        _ ≤ ∑ _i ∈ g F, δ * W F :=
          Finset.sum_le_sum fun i hi' => (Finset.mem_filter.mp hi').2
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring
    have hex : ∃ R ∈ B, good F R ∧ ((T R).card:ℝ) ≤ δ * (g F).card := by
      by_contra! hbad
      have he : (δ * (g F).card) * W F < ∑ R ∈ B, (T R).card * w F R := by
        unfold W
        rw [Finset.mul_sum]
        refine Finset.sum_lt_sum ?_ ⟨R₀,hR₀,?_⟩
        · intro R hr
          by_cases hg : good F R
          · exact mul_le_mul_of_nonneg_right (hbad R hr hg).le (hw F R)
          · simp [w,hg]
        · exact mul_lt_mul_of_pos_right (hbad R₀ hR₀ hg₀) (by simp [w,hg₀] <;> positivity)
      exact (not_lt_of_ge ha) he
    obtain ⟨R,_,hg,ht⟩ := hex
    refine ⟨T R, Finset.filter_subset _ _, ht, ?_⟩
    rintro ⟨E,he,hs⟩
    apply hg
    refine ⟨E,he,hs.trans ?_⟩
    intro i hi'
    obtain ⟨hi1,hi2⟩ := Finset.mem_sdiff.mp hi'
    refine Finset.mem_union.mpr ?_
    by_cases hif : i ∈ F
    · exact Or.inr hif
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hr =>
        hi2 (Finset.mem_filter.mpr ⟨hi1, Finset.mem_sdiff.mpr ⟨hr,hif⟩⟩)⟩)
