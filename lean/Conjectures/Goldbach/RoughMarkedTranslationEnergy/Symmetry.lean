import Conjectures.Goldbach.RoughMarkedTranslationEnergy.Core

noncomputable section
open Finset MeasureTheory HingeSpace Filter
open scoped Classical ENNReal Topology
namespace QMark

/- The coordinate reflection and reindexing adapt wquietshadow's
RoughAbsoluteSimplexMajorant to a marked quadratic density. -/
def marked (f : ℝ → ℝ) (d : ℝ) (k : ℕ) (i : Fin (k+1)) :=
  mass k 1 (fun x => (U f k x)^2 * b d (x i))
def mkVal (f : ℝ → ℝ) (d : ℝ) (k : ℕ) (i : Fin (k+1)) :=
  ∫⁻ y, ENNReal.ofReal (marked f d k i y)

lemma mkMeas {f : ℝ → ℝ} (hf : ContinuousOn f D) (d : ℝ) (k : ℕ) (i : Fin (k+1)) :
    Measurable (marked f d k i) := by
  unfold marked
  rw [massCut f k (fun x z => z^2 * b d (x i))]
  exact massMeas (((cutMeas hf k).pow_const 2).mul ((bmeas d).comp (measurable_pi_apply i)))

lemma mkNN (f : ℝ → ℝ) (d : ℝ) (k : ℕ) (i : Fin (k+1)) (y : Fin k → ℝ) :
    0 ≤ marked f d k i y := massNN (fun _ => mul_nonneg (sq_nonneg _) (le_max_right _ _)) y

private lemma Uperm (f : ℝ → ℝ) {k : ℕ} (x : Fin (k + 1) → ℝ)
    (σ : Equiv.Perm (Fin (k + 1))) : U f k (x ∘ σ) = U f k x := by
  unfold U
  refine Finset.sum_nbij (fun J => J.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro J _; exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  · intro J1 _ J2 _ h; exact Finset.map_injective σ.toEmbedding h
  · intro K _
    refine ⟨K.map σ.symm.toEmbedding, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    ext i; simp
  · intro J _
    rw [Finset.card_map, Finset.sum_map]
    rfl

set_option maxHeartbeats 900000 in
lemma mkLast {f : ℝ → ℝ} (hf : ContinuousOn f D) (d : ℝ) (k : ℕ) (j : Fin (k+1)) :
    mkVal f d k j = mkVal f d k (Fin.last k) := by
  by_cases hj : j = Fin.last k
  · rw [hj]
  · have hlt : j.val < k := by
      have := j.isLt
      have hne : j.val ≠ k := fun h => hj (Fin.ext h)
      omega
    let j0 : Fin k := ⟨j.val, hlt⟩
    rcases k with _ | m
    · exact (Nat.not_lt_zero _ hlt).elim
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j0
    have he : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j0
    let A := fun y => ENNReal.ofReal (marked f d (m+1) j y)
    let B := fun y => ENNReal.ofReal (marked f d (m+1) (Fin.last (m+1)) y)
    have hA_meas : Measurable A := (mkMeas hf d _ _).ennreal_ofReal
    have hB_meas : Measurable B := (mkMeas hf d _ _).ennreal_ofReal
    change (∫⁻ y, A y) = ∫⁻ y, B y
    have hA1 : (∫⁻ y, A y) = ∫⁻ p : ℝ × (Fin m → ℝ), A (e.symm p) :=
      (he.symm.lintegral_comp_emb e.symm.measurableEmbedding A).symm
    have hB1 : (∫⁻ y, B y) = ∫⁻ p : ℝ × (Fin m → ℝ), B (e.symm p) :=
      (he.symm.lintegral_comp_emb e.symm.measurableEmbedding B).symm
    rw [hA1, hB1, Measure.volume_eq_prod,
        MeasureTheory.lintegral_prod_symm (fun p => A (e.symm p)) (hA_meas.comp e.symm.measurable).aemeasurable,
        MeasureTheory.lintegral_prod_symm (fun p => B (e.symm p)) (hB_meas.comp e.symm.measurable).aemeasurable]
    apply lintegral_congr
    intro r
    have hshift := MeasureTheory.lintegral_sub_left_eq_self (μ := volume)
      (fun s : ℝ => A (e.symm (s, r))) (1 - ∑ i : Fin m, r i)
    rw [← hshift]
    apply lintegral_congr
    intro s
    let y1 := e.symm (1 - ∑ i : Fin m, r i - s, r)
    let y2 := e.symm (s, r)
    let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap j (Fin.last (m + 1))
    have hsum_ins : ∀ (t : ℝ), (∑ i : Fin (m + 1), e.symm (t, r) i) = t + ∑ i : Fin m, r i := by
      intro t
      simp [e]
    have hswap_lift : up (m + 1) 1 y1 = (up (m + 1) 1 y2) ∘ σ := by
      ext i
      simp only [Function.comp_apply, σ]
      by_cases hi1 : i = j
      · rw [hi1, Equiv.swap_apply_left]
        have h1 : up (m + 1) 1 y1 j = 1 - ∑ i' : Fin m, r i' - s := by
          simp only [up, hlt, ↓reduceDIte, y1, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          exact @Fin.insertNth_apply_same m (fun _ => ℝ) j0 (1 - ∑ i' : Fin m, r i' - s) r
        have h2 : up (m + 1) 1 y2 (Fin.last (m + 1)) = 1 - ∑ i' : Fin m, r i' - s := by
          simp only [up, Fin.val_last, lt_self_iff_false, ↓reduceDIte, y2]
          rw [hsum_ins s]; ring
        rw [h1, h2]
      · by_cases hi2 : i = Fin.last (m + 1)
        · rw [hi2, Equiv.swap_apply_right]
          have h1 : up (m + 1) 1 y1 (Fin.last (m + 1)) = s := by
            simp only [up, Fin.val_last, lt_self_iff_false, ↓reduceDIte, y1]
            rw [hsum_ins]; ring
          have h2 : up (m + 1) 1 y2 j = s := by
            simp only [up, hlt, ↓reduceDIte, y2, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
            exact @Fin.insertNth_apply_same m (fun _ => ℝ) j0 s r
          rw [h1, h2]
        · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
          have hilt : i.val < m + 1 := by
            have := i.isLt
            have hne : i.val ≠ m + 1 := fun h => hi2 (Fin.ext h)
            omega
          let i0 : Fin (m + 1) := ⟨i.val, hilt⟩
          have hi0ne : i0 ≠ j0 := fun h => hi1 (Fin.ext (by simpa [i0, j0] using congrArg Fin.val h))
          obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hi0ne
          simp only [up, hilt, ↓reduceDIte, y1, y2, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          change @Fin.insertNth m (fun _ => ℝ) j0 (1 - ∑ i' : Fin m, r i' - s) r i0 =
            @Fin.insertNth m (fun _ => ℝ) j0 s r i0
          rw [← hq, @Fin.insertNth_apply_succAbove m (fun _ => ℝ) j0,
              @Fin.insertNth_apply_succAbove m (fun _ => ℝ) j0]
    have hall_iff : (∀ i, 0 < up (m + 1) 1 y1 i) ↔ (∀ i, 0 < up (m + 1) 1 y2 i) := by
      rw [hswap_lift]
      constructor
      · intro h i; simpa using h (σ.symm i)
      · intro h i; exact h (σ i)
    have hpr : ∏ i, up (m+1) 1 y1 i = ∏ i, up (m+1) 1 y2 i := by
      rw [hswap_lift]
      exact Equiv.prod_comp σ _
    change ENNReal.ofReal (marked f d (m+1) j y1) =
      ENNReal.ofReal (marked f d (m+1) (Fin.last (m+1)) y2)
    unfold marked mass
    dsimp
    rw [if_congr hall_iff rfl rfl, hpr, hswap_lift, Uperm]
    simp [σ]

end QMark
