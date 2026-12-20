import Mathlib.Data.Fintype.EquivFin
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part109
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part110
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part111

noncomputable section WrapFile2091
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def SparseFourierBound (n : ℕ) (p : ℝ≥0∞) (α : ℝ) (D : ℕ) (C : ℝ≥0∞) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∀ T : Finset (Space n),
    (∀ z ∈ T, ∀ w ∈ T, z ≠ w → R ^ D * (T.card : ℝ) ^ D ≤ dist z w) →
    ∀ f : Space n → ℂ, Measurable f → Integrable f →
      (∀ x, (∀ z ∈ T, x ∉ ball z R) → f x = 0) →
        eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          C * ENNReal.ofReal (R ^ α) * eLpNorm f p volume

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sparseFourierBound_unit_ball_cover {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα : 0 ≤ α) {D : ℕ} (hD : 0 < D) {C : ℝ≥0∞}
    (hSparse : SparseFourierBound n p α D C)
    (E : Finset (Space n)) (M N : ℕ) (hM : 1 ≤ M) (hcard : E.card ≤ M) (hN : 0 < N)
    {f : Space n → ℂ} (hf : Measurable f) (hfi : Integrable f)
    (hfs : ∀ x, (∀ e ∈ E, x ∉ ball e 1) → f x = 0) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ENNReal.ofReal (3 * N * (M : ℝ) ^ (1 / (N : ℝ))) *
        (C * ENNReal.ofReal ((5 * (4 * ((M : ℝ) + 1)) ^ ((3 * D + 1) ^ N)) ^ α)) *
          eLpNorm f p volume := by
  classical
  obtain ⟨K, T, c, hcount, hTE, hsep, hcover, hR⟩ :=
    unit_ball_sparse_cover E M N D hM hcard hN hD
  let S (i : Fin N × Fin (K + 1)) := (T i.1).filter (fun z ↦ c i.1 z = i.2)
  let R (j : Fin N) := 5 * sparseScale M D j
  let Rmax : ℝ := 5 * (4 * ((M : ℝ) + 1)) ^ ((3 * D + 1) ^ N)
  let U (i : Fin N × Fin (K + 1)) := ⋃ z ∈ S i, ball z (R i.1)
  have hUm : ∀ i, MeasurableSet (U i) := by
    intro i
    exact (isOpen_iUnion fun z ↦ isOpen_iUnion fun _ ↦ isOpen_ball).measurableSet
  have hRi (j : Fin N) : 1 ≤ R j := by
    have H := sparseScale_ge_four M D j
    dsimp [R]
    linarith
  have hSi (i : Fin N × Fin (K + 1)) : (S i).card ≤ M :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans
      ((Finset.card_le_card (hTE i.1)).trans hcard)
  have hSsep (i : Fin N × Fin (K + 1)) : ∀ z ∈ S i, ∀ w ∈ S i,
      z ≠ w → (R i.1) ^ D * ((S i).card : ℝ) ^ D ≤ dist z w := by
    intro z hz w hw hzw
    have hz' := Finset.mem_filter.mp hz
    have hw' := Finset.mem_filter.mp hw
    have H := hsep i.1 z hz'.1 w hw'.1 hzw (hz'.2.trans hw'.2.symm)
    apply le_trans _ H
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (le_trans zero_le_one (hRi i.1)) D)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hSi i) D
  have H := fourier_bound_of_finite_cover Finset.univ U hUm
    (fun i ↦ C * ENNReal.ofReal ((R i.1) ^ α)) hp (fun i _ g hgm hgi hgs ↦ by
      apply hSparse (R i.1) (hRi i.1) (S i) (hSsep i) g hgm hgi
      intro x hx
      apply hgs x
      simp only [U, mem_iUnion, not_exists]
      exact hx) hf hfi (fun x hx ↦ by
        apply hfs x
        intro e he hxe
        obtain ⟨j, y, hy, hxy⟩ := hcover x ⟨e, he, hxe⟩
        apply hx (j, c j y) (Finset.mem_univ _)
        change x ∈ ⋃ z ∈ S (j, c j y), ball z (R j)
        exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hy, rfl⟩, hxy⟩⟩)
  have hsum : (∑ i : Fin N × Fin (K + 1), C * ENNReal.ofReal ((R i.1) ^ α)) ≤
      ((N * (K + 1) : ℕ) : ℝ≥0∞) * (C * ENNReal.ofReal (Rmax ^ α)) := by
    calc
      _ ≤ ∑ _i : Fin N × Fin (K + 1), C * ENNReal.ofReal (Rmax ^ α) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul le_rfl _ zero_le zero_le
        apply ENNReal.ofReal_le_ofReal
        exact Real.rpow_le_rpow (le_trans zero_le_one (hRi i.1)) (hR i.1) hα
      _ = _ := by simp [Fintype.card_prod, nsmul_eq_mul]
  have hcountE : ((N * (K + 1) : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal (3 * N * (M : ℝ) ^ (1 / (N : ℝ))) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcount
  exact H.trans (mul_le_mul (hsum.trans (mul_le_mul hcountE le_rfl zero_le zero_le)) le_rfl zero_le zero_le)

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2091

noncomputable section WrapFile2093
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem unit_ball_small_loss_of_sparse {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {D : ℕ} (hD : 0 < D)
    (hSparse : ∀ α > (0 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ SparseFourierBound n p α D C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ E : Finset (Space n), ∀ M : ℕ, 1 ≤ M → E.card ≤ M →
      ∀ f : Space n → ℂ, Measurable f → Integrable f →
        (∀ x, (∀ e ∈ E, x ∉ ball e 1) → f x = 0) →
          eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
            A * ENNReal.ofReal ((M : ℝ) ^ ε) * eLpNorm f p volume := by
  obtain ⟨N, hN, α, hα, hgap⟩ := exists_sparse_cover_loss hε D
  obtain ⟨C, hCt, hC⟩ := hSparse α hα
  let k : ℕ := (3 * D + 1) ^ N
  let A : ℝ := 3 * N * (5 * (8 : ℝ) ^ k) ^ α
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨C * ENNReal.ofReal A, ENNReal.mul_ne_top hCt ENNReal.ofReal_ne_top, ?_⟩
  intro E M hM hcard f hf hfi hfs
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : 0 < (M : ℝ) := by linarith
  have HG := sparse_cover_growth_bound hMR hα.le N k
  have HP : (M : ℝ) ^ (1 / (N : ℝ) + (k : ℝ) * α) ≤ (M : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hMR hgap.le
  calc
    _ ≤ ENNReal.ofReal (3 * N * (M : ℝ) ^ (1 / (N : ℝ))) *
        (C * ENNReal.ofReal ((5 * (4 * ((M : ℝ) + 1)) ^ k) ^ α)) * eLpNorm f p volume :=
      sparseFourierBound_unit_ball_cover hp hα.le hD hC E M N hM hcard hN hf hfi hfs
    _ = (C * ENNReal.ofReal ((3 * N * (M : ℝ) ^ (1 / (N : ℝ))) *
        (5 * (4 * ((M : ℝ) + 1)) ^ k) ^ α)) * eLpNorm f p volume := by
      have he : ENNReal.ofReal ((3 * N * (M : ℝ) ^ (1 / (N : ℝ))) *
          (5 * (4 * ((M : ℝ) + 1)) ^ k) ^ α) =
          ENNReal.ofReal (3 * N * (M : ℝ) ^ (1 / (N : ℝ))) *
            ENNReal.ofReal ((5 * (4 * ((M : ℝ) + 1)) ^ k) ^ α) :=
        ENNReal.ofReal_mul (by positivity)
      rw [he]
      ring
    _ ≤ (C * ENNReal.ofReal (A * (M : ℝ) ^ (1 / (N : ℝ) + (k : ℝ) * α))) *
        eLpNorm f p volume := by
      apply mul_le_mul _ le_rfl zero_le zero_le
      apply mul_le_mul le_rfl _ zero_le zero_le
      exact ENNReal.ofReal_le_ofReal HG
    _ ≤ (C * ENNReal.ofReal (A * (M : ℝ) ^ ε)) * eLpNorm f p volume := by
      apply mul_le_mul _ le_rfl zero_le zero_le
      apply mul_le_mul le_rfl _ zero_le zero_le
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left HP hA)
    _ = _ := by
      rw [ENNReal.ofReal_mul hA]
      ring

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2093

noncomputable section WrapFile2094
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bounded_phases_of_unit_ball_loss {n : ℕ} {p ε : ℝ} (hp : 0 < p)
    (_ : 0 < ε) {A : ℝ≥0∞} (hAt : A ≠ ⊤)
    (hbound : ∀ E : Finset (Space n), ∀ M : ℕ, 1 ≤ M → E.card ≤ M →
      ∀ f : Space n → ℂ, Measurable f → Integrable f →
        (∀ x, (∀ e ∈ E, x ∉ ball e 1) → f x = 0) →
          eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
            A * ENNReal.ofReal ((M : ℝ) ^ ε) * eLpNorm f (ENNReal.ofReal p) volume) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ E : Finset (Space n),
      (∀ z ∈ E, ∀ w ∈ E, z ≠ w → 1 ≤ dist z w) →
      ∀ a : Space n → ℂ, (∀ z ∈ E, ‖a z‖ ≤ 1) →
        eLpNorm (finitePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          B * ENNReal.ofReal ((E.card : ℝ) ^ (ε + 1 / p)) := by
  let V := volume (ball (0 : Space n) (1 / 4))
  let c := ENNReal.ofReal (V.toReal / 2)
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hVp : 0 < V := measure_ball_pos volume _ (by norm_num)
  have hcp : 0 < c := ENNReal.ofReal_pos.mpr (by
    exact div_pos (ENNReal.toReal_pos hVp.ne' hVt) (by norm_num))
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨c⁻¹ * A * V ^ (1 / p), ?_, ?_⟩
  · apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hcp.ne') hAt)
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hVt
  intro E hsep a ha
  by_cases he : E.Nonempty
  · have hM : 1 ≤ E.card := he.card_pos
    have HM : 0 < (E.card : ℝ) := by exact_mod_cast he.card_pos
    have H := hbound E E.card hM le_rfl (separatedBumpSum E a)
      (measurable_separatedBumpSum E a) (integrable_separatedBumpSum E a) (by
        intro x hx
        apply separatedBumpSum_eq_zero
        intro z hz hxz
        exact hx z hz (ball_subset_ball (by norm_num) hxz))
    have HL := eLpNorm_finitePhaseSum_le_bumps E a (ENNReal.ofReal p)
    have HN := eLpNorm_separatedBumpSum_le hp E a hsep ha
    have HP : ENNReal.ofReal ((E.card : ℝ) ^ ε) *
        ((E.card : ℝ≥0∞) * V) ^ (1 / p) =
        V ^ (1 / p) * ENNReal.ofReal ((E.card : ℝ) ^ (ε + 1 / p)) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      have hcN : (E.card : ℝ≥0∞) = ENNReal.ofReal (E.card : ℝ) := by simp
      rw [hcN, ENNReal.ofReal_rpow_of_pos HM,
        Real.rpow_add HM, ENNReal.ofReal_mul (by positivity)]
      ring
    calc
      _ = c⁻¹ * (c * eLpNorm (finitePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hcp.ne' hct, one_mul]
      _ ≤ c⁻¹ * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (separatedBumpSum E a)) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
        gcongr
        exact HL
      _ ≤ c⁻¹ * (A * ENNReal.ofReal ((E.card : ℝ) ^ ε) *
          eLpNorm (separatedBumpSum E a) (ENNReal.ofReal p) volume) := by gcongr
      _ ≤ c⁻¹ * (A * ENNReal.ofReal ((E.card : ℝ) ^ ε) *
          ((E.card : ℝ≥0∞) * V) ^ (1 / p)) := by gcongr
      _ = _ := by rw [mul_assoc A, HP]; ring
  · have he0 : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    subst E
    have hP : finitePhaseSum (∅ : Finset (Space n)) a = 0 := by
      funext x
      simp [finitePhaseSum]
    rw [hP, eLpNorm_zero]
    exact zero_le

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2094

noncomputable section WrapFile2103
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sparse_bound_implies_lattice_bound {n : ℕ} {p q : ℝ}
    (hq : 1 ≤ q) (hqp : q < p) {D : ℕ} (hD : 0 < D)
    (hSparse : ∀ α > (0 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      SparseFourierBound n (ENNReal.ofReal p) α D C) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ E : Finset (Fin n → ℤ), ∀ a : (Fin n → ℤ) → ℂ,
      eLpNorm (latticePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)) := by
  have hq0 : 0 < q := by linarith
  have hp : 1 ≤ p := hq.trans hqp.le
  have hp0 : 0 < p := hq0.trans hqp
  have hgap : 0 < 1 / q - 1 / p := sub_pos.mpr (one_div_lt_one_div_of_lt hq0 hqp)
  let ε : ℝ := (1 / q - 1 / p) / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hs : 0 ≤ ε + 1 / p := by positivity
  have hqs : q * (ε + 1 / p) < 1 := by
    have H : ε + 1 / p < 1 / q := by dsimp [ε]; linarith
    have H' := mul_lt_mul_of_pos_left H hq0
    simpa only [mul_one_div_cancel hq0.ne'] using H'
  have hpE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  obtain ⟨A, hAt, hA⟩ := unit_ball_small_loss_of_sparse hpE hD hSparse hε
  obtain ⟨B, hBt, hB⟩ := bounded_phases_of_unit_ball_loss hp0 hε hAt hA
  refine ⟨phaseInterpolationConstant q (ε + 1 / p) B,
    phaseInterpolationConstant_ne_top hBt, ?_⟩
  apply latticePhaseSum_bound_of_separated
  intro E hsep a
  apply finitePhaseSum_strong_bound E hp hq0 hs hqs _ a
  intro S hSE b hb
  exact hB S (fun z hz w hw hzw ↦ hsep z (hSE hz) w (hSE hw) hzw) b hb

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2103

noncomputable section WrapFile2074
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_rpow_bound {N : ℕ} (a b : Fin N → ℝ≥0∞) (D : ℝ≥0∞)
    {p : ℝ} (hp : 0 < p) (h : ∀ i, a i ≤ D * b i) :
    (∑ i, a i ^ p) ^ (1 / p) ≤ D * (∑ i, b i ^ p) ^ (1 / p) := by
  calc
    _ ≤ (∑ i, (D * b i) ^ p) ^ (1 / p) := by
      apply ENNReal.rpow_le_rpow _ (by positivity)
      exact Finset.sum_le_sum (fun i _ ↦ ENNReal.rpow_le_rpow (h i) hp.le)
    _ = (D ^ p * ∑ i, b i ^ p) ^ (1 / p) := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      rw [Finset.mul_sum]
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp.ne', ENNReal.rpow_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem disjoint_indicator_Lp_sum_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {N : ℕ} (s : Fin N → Set X) (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (fun i j ↦ Disjoint (s i) (s j)))
    {f : X → ℂ} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    (∑ i, eLpNorm ((s i).indicator f) (ENNReal.ofReal p) μ ^ p) ^ (1 / p) ≤
      eLpNorm f (ENNReal.ofReal p) μ := by
  have hi (i : Fin N) : eLpNorm ((s i).indicator f) (ENNReal.ofReal p) μ ^ p =
      ∫⁻ x, ‖(s i).indicator f x‖ₑ ^ p ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top
      (hf.indicator (hs i)).aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  simp_rw [hi]
  rw [← MeasureTheory.lintegral_finsetSum _ (fun i _ ↦ (hf.indicator (hs i)).enorm.pow_const p),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  exact lintegral_mono (sum_indicator_enorm_rpow_le s hd f hp)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sparsePiece_Lp_sum_le {n N : ℕ} (u : SchwartzMap (Space n) ℂ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (hu : ∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖)
    (z : Fin N → Space n)
    (hd : Pairwise (fun i j ↦ Disjoint (ball (z i) R) (ball (z j) R)))
    {f : Space n → ℂ} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    (∑ i, eLpNorm (sparsePiece u R (z i) f) (ENNReal.ofReal p) volume ^ p) ^ (1 / p) ≤
      ENNReal.ofReal c⁻¹ * eLpNorm f (ENNReal.ofReal p) volume := by
  apply (finite_rpow_bound _ _ (ENNReal.ofReal c⁻¹) hp
    (fun i ↦ eLpNorm_sparsePiece_le u hc hR hu (z i) hf _)).trans
  exact mul_le_mul' le_rfl (disjoint_indicator_Lp_sum_le volume (fun i ↦ ball (z i) R)
    (fun _ ↦ measurableSet_ball) hd hf hp)

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2074

noncomputable section WrapFile2067
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_finite_fourier {n N : ℕ} (g : Fin N → Space n → ℂ)
    (hg : ∀ i, Integrable (g i)) :
    Measurable (fun p : Fin N × Space n ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (g p.1) p.2) := by
  exact measurable_from_prod_countable_right (fun i ↦ (continuous_angularFourier (hg i)).measurable)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_finite_fourier {n N : ℕ} (g : Fin N → Space n → ℂ)
    (hg : ∀ i, Integrable (g i)) (ν : Measure (Space n)) [IsFiniteMeasure ν] :
    Integrable (fun p : Fin N × Space n ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (g p.1) p.2) (Measure.count.prod ν) := by
  let M : ℝ := ∑ i, ∫ x, ‖g i x‖
  apply (integrable_const M).mono' (measurable_finite_fourier g hg).aestronglyMeasurable
  filter_upwards [] with p
  exact (norm_angularFourier_le_integral_norm (g p.1) p.2).trans
    (Finset.single_le_sum (f := fun i : Fin N ↦ ∫ x, ‖g i x‖)
      (fun i _ ↦ integral_nonneg (fun x ↦ norm_nonneg (g i x))) (Finset.mem_univ p.1))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integralKernel_finite_sum {n N : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1) {R : ℝ} (hR : 0 < R)
    (z : Fin N → Space n) (ν : Measure (Space n)) [IsFiniteMeasure ν]
    {f : Fin N × Space n → ℂ} (hf : Integrable f (Measure.count.prod ν)) (ω : Space n) :
    integralKernel (Measure.count.prod ν) (indexedLocalizedKernel u R z) f ω =
      ∑ i, ∫ ξ, localizedFourierKernel u R (z i) ω ξ * f (i, ξ) ∂ν := by
  have hi := integrable_kernel_mul (Measure.count.prod ν)
    (measurable_indexedLocalizedKernel u hR z) (norm_indexedLocalizedKernel_le u hu hR z) hf ω
  rw [integralKernel, integral_prod _ hi]
  simp only [integral_count, indexedLocalizedKernel]

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2067

noncomputable section WrapFile2075
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sparse_annulus_measure_le {n : ℕ} {R : ℝ} (hR : 1 ≤ R) :
    volume (sphericalAnnulus (n := n) ((2 * R)⁻¹)) ≤ volume (closedBall (0 : Space n) 2) := by
  exact measure_mono (sphericalAnnulus_subset_closedBall (by have := (sparse_annulus_width hR).2; linarith))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sparse_annulus_finite {n : ℕ} {R : ℝ} (hR : 1 ≤ R) :
    IsFiniteMeasure (volume.restrict (sphericalAnnulus (n := n) ((2 * R)⁻¹))) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact (sparse_annulus_measure_le hR).trans_lt (measure_closedBall_lt_top)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sparse_fourier_identity {n N : ℕ} (u : SchwartzMap (Space n) ℂ)
    {c R : ℝ} (hc : 0 < c) (hR : 1 ≤ R)
    (hu : ∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖)
    (hF : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hFs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    (z : Fin N → Space n)
    (hd : Pairwise (fun i j ↦ Disjoint (ball (z i) R) (ball (z j) R)))
    {f : Space n → ℂ} (hfm : Measurable f) (hfi : Integrable f)
    (hfs : ∀ x, (∀ i, x ∉ ball (z i) R) → f x = 0)
    (ω : Space n) (hω : ‖ω‖ = 1) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω = (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
      integralKernel (Measure.count.prod (volume.restrict (sphericalAnnulus ((2 * R)⁻¹))))
        (indexedLocalizedKernel u R z)
        (fun p : Fin N × Space n ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (sparsePiece u R (z p.1) f) p.2) ω := by
  let g (i : Fin N) := sparsePiece u R (z i) f
  let ν := volume.restrict (sphericalAnnulus (n := n) ((2 * R)⁻¹))
  have : IsFiniteMeasure ν := sparse_annulus_finite hR
  have hR0 : 0 < R := by linarith
  have hg (i : Fin N) : Integrable (g i) := integrable_sparsePiece u hc hR0 hu (z i) hfm hfi
  have hrecover (i : Fin N) : (fun x ↦ g i (x - z i) * u (R⁻¹ • (x - z i))) = (ball (z i) R).indicator f := by
    funext x
    exact sparsePiece_recover u hc hR0 hu (z i) f x
  calc
    _ = OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ ∑ i, (ball (z i) R).indicator f x) ω := by
      congr 1
      funext x
      exact (sum_ball_indicators_eq z R hd f hfs x).symm
    _ = ∑ i, OAI.Analysis.Fourier.LocalSmoothing.angularFourier ((ball (z i) R).indicator f) ω :=
      angularFourier_sum Finset.univ _ (fun i _ ↦ hfi.indicator measurableSet_ball) ω
    _ = ∑ i, (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
        ∫ ξ, localizedFourierKernel u R (z i) ω ξ * OAI.Analysis.Fourier.LocalSmoothing.angularFourier (g i) ξ ∂ν := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← hrecover i]
      exact localizedFourierKernel_annulus_reconstruction (hg i) u hFs hR0 (z i) ω hω
    _ = (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
        ∑ i, ∫ ξ, localizedFourierKernel u R (z i) ω ξ * OAI.Analysis.Fourier.LocalSmoothing.angularFourier (g i) ξ ∂ν := by
      rw [Finset.smul_sum]
    _ = _ := by
      congr 1
      exact (integralKernel_finite_sum u hF hR0 z ν (integrable_finite_fourier g hg ν) ω).symm

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2075

noncomputable section WrapFile2076
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_sparse_input_norm (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : SchwartzMap (Space n) ℂ) (c : ℝ), 0 < c →
      (∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖) → ∀ (N : ℕ) (R : ℝ), 1 ≤ R →
      ∀ z : Fin N → Space n,
      Pairwise (fun i j ↦ Disjoint (ball (z i) R) (ball (z j) R)) →
      ∀ f : Space n → ℂ, Measurable f → Integrable f →
      eLpNorm (fun p : Fin N × Space n ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (sparsePiece u R (z p.1) f) p.2)
        (ENNReal.ofReal (restrictionInputExponent n))
        (Measure.count.prod (volume.restrict (sphericalAnnulus ((2 * R)⁻¹)))) ≤
      C * ENNReal.ofReal ((2 * R)⁻¹) ^ (1 / restrictionInputExponent n) *
        ENNReal.ofReal (R ^ ε) * ENNReal.ofReal c⁻¹ *
        eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume := by
  obtain ⟨C, hC, HC⟩ := localSmoothing_thin_annulus hls hn hε
  refine ⟨C, hC, ?_⟩
  intro u c hc hu N R hR z hd f hfm hfi
  let g (i : Fin N) := sparsePiece u R (z i) f
  let ν := volume.restrict (sphericalAnnulus (n := n) ((2 * R)⁻¹))
  have : IsFiniteMeasure ν := sparse_annulus_finite hR
  have hR0 : 0 < R := by linarith
  have hp : 0 < restrictionInputExponent n := lt_trans zero_lt_one (restrictionInputExponent_bounds hn).1
  have hgi (i : Fin N) : Integrable (g i) := integrable_sparsePiece u hc hR0 hu (z i) hfm hfi
  have hgm (i : Fin N) : Measurable (g i) := measurable_sparsePiece u R (z i) hfm
  have H := eLpNorm_finite_family_bound ν (measurable_finite_fourier g hgi) hp
    (fun i ↦ eLpNorm (g i) (ENNReal.ofReal (restrictionInputExponent n)) volume)
    (C * ENNReal.ofReal ((2 * R)⁻¹) ^ (1 / restrictionInputExponent n) * ENNReal.ofReal (R ^ ε))
    (fun i ↦ HC R hR (g i) (hgm i) (hgi i) (sparsePiece_support u R (z i) f)
      ((2 * R)⁻¹) (sparse_annulus_width hR).1 (sparse_annulus_width hR).2)
  apply H.trans
  calc
    _ ≤ (C * ENNReal.ofReal ((2 * R)⁻¹) ^ (1 / restrictionInputExponent n) * ENNReal.ofReal (R ^ ε)) *
        (ENNReal.ofReal c⁻¹ * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume) :=
      mul_le_mul' le_rfl (sparsePiece_Lp_sum_le u hc hR0 hu z hd hfm hp)
    _ = _ := by ring

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2076

noncomputable section WrapFile2077
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_sparse_restriction_indexed (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (N : ℕ) (R : ℝ), 1 ≤ R →
      ∀ z : Fin N → Space n,
      (∀ i j, i ≠ j → R ^ (16 * n) * (N : ℝ) ^ (16 * n) ≤ dist (z i) (z j)) →
      ∀ f : Space n → ℂ, Measurable f → Integrable f →
      (∀ x, (∀ i, x ∉ ball (z i) R) → f x = 0) →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal (restrictionInputExponent n)) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume := by
  obtain ⟨u, c, hc, hu, hr, hF, hFs⟩ := sparse_cutoff_exists n
  obtain ⟨hp, hp2⟩ := restrictionInputExponent_bounds hn
  let V := volume (closedBall (0 : Space n) 2)
  have hV : V ≠ ⊤ := (measure_closedBall_lt_top).ne
  obtain ⟨A, hA, HA⟩ := sparse_integralKernel_bound hn u hF hr hFs hp hp2 hV
  obtain ⟨B, hB, HB⟩ := localSmoothing_sparse_input_norm hls hn hε
  let t : ℝ := ((2 * Real.pi) ^ n)⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  let C := ENNReal.ofReal t * A * B * ENNReal.ofReal c⁻¹
  refine ⟨C, ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA) hB) ENNReal.ofReal_ne_top, ?_⟩
  intro N R hR z hsep f hfm hfi hfs
  let ν := volume.restrict (sphericalAnnulus (n := n) ((2 * R)⁻¹))
  have : IsFiniteMeasure ν := sparse_annulus_finite hR
  let g (i : Fin N) := sparsePiece u R (z i) f
  let G : Fin N × Space n → ℂ := fun p ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (g p.1) p.2
  let T := integralKernel (Measure.count.prod ν) (indexedLocalizedKernel u R z) G
  have hR0 : 0 < R := by linarith
  have hgi (i : Fin N) : Integrable (g i) := integrable_sparsePiece u hc hR0 hu (z i) hfm hfi
  have hGm : Measurable G := measurable_finite_fourier g hgi
  have hGi : Integrable G (Measure.count.prod ν) := integrable_finite_fourier g hgi ν
  have hd := sparse_balls_disjoint hn hR z hsep
  have Hop := HA N R hR z hsep ν inferInstance Measure.restrict_le_self
    (by simpa only [ν, Measure.restrict_apply_univ] using sparse_annulus_measure_le (n := n) hR) G hGm hGi
  have Hin := HB u c hc hu N R hR z hd f hfm hfi
  have heq : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f =ᵐ[OAI.Analysis.Fourier.Restriction.sphereMeasure n] fun ω ↦ t • T ω := by
    filter_upwards [OAI.OMeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ω hω
    exact sparse_fourier_identity u hc hR hu hF hFs z hd hfm hfi hfs ω hω
  have hscale : ENNReal.ofReal R ^ (1 / restrictionInputExponent n) *
      ENNReal.ofReal ((2 * R)⁻¹) ^ (1 / restrictionInputExponent n) ≤ 1 := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.ofReal_mul hR0.le, show R * (2 * R)⁻¹ = (1 / 2 : ℝ) by field_simp]
    simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow
      (by norm_num : ENNReal.ofReal (1 / 2 : ℝ) ≤ 1) (by positivity : 0 ≤ 1 / restrictionInputExponent n)
  rw [eLpNorm_congr_ae heq]
  change eLpNorm (t • T) (ENNReal.ofReal (restrictionInputExponent n)) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos ht]
  calc
    _ ≤ ENNReal.ofReal t * (A * ENNReal.ofReal R ^ (1 / restrictionInputExponent n) *
        eLpNorm G (ENNReal.ofReal (restrictionInputExponent n)) (Measure.count.prod ν)) :=
      mul_le_mul' le_rfl Hop
    _ ≤ ENNReal.ofReal t * (A * ENNReal.ofReal R ^ (1 / restrictionInputExponent n) *
        (B * ENNReal.ofReal ((2 * R)⁻¹) ^ (1 / restrictionInputExponent n) * ENNReal.ofReal (R ^ ε) *
          ENNReal.ofReal c⁻¹ * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl Hin)
    _ = (C * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume) *
        (ENNReal.ofReal R ^ (1 / restrictionInputExponent n) *
          ENNReal.ofReal ((2 * R)⁻¹) ^ (1 / restrictionInputExponent n)) := by dsimp [C]; ring
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul' le_rfl hscale

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2077

noncomputable section WrapFile2107
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal BigOperators RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def latticeAverage {n : ℕ} (E : Finset (Fin n → ℤ)) (f : Space n → ℂ) (ξ : Space n) : ℂ :=
  ∫ y in OAI.Analysis.Fourier.WavePackets.unitCell n, Complex.exp (-Complex.I * ((inner ℝ y ξ : ℝ) : ℂ)) *
    latticePhaseSum E (fun k ↦ f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)) ξ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_latticeAverage_integrand {n : ℕ} (E : Finset (Fin n → ℤ))
    {f : Space n → ℂ} (hf : Measurable f) :
    Measurable (fun z : Space n × Space n ↦
      Complex.exp (-Complex.I * ((inner ℝ z.2 z.1 : ℝ) : ℂ)) *
        latticePhaseSum E (fun k ↦ f (OAI.Analysis.Fourier.WavePackets.integerVector k + z.2)) z.1) := by
  unfold latticePhaseSum
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_latticeAverage {n : ℕ} (E : Finset (Fin n → ℤ))
    {f : Space n → ℂ} (hf : Measurable f) : Measurable (latticeAverage E f) :=
  (measurable_latticeAverage_integrand E hf).stronglyMeasurable.integral_prod_right'.measurable

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_latticeAverage_le {n : ℕ} {q : ℝ} (hq : 1 ≤ q) {C : ℝ≥0∞}
    (hbound : ∀ E : Finset (Fin n → ℤ), ∀ a : (Fin n → ℤ) → ℂ,
      eLpNorm (latticePhaseSum E a) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)))
    (E : Finset (Fin n → ℤ)) {f : Space n → ℂ} (hf : Measurable f) :
    eLpNorm (latticeAverage E f) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      C * eLpNorm f (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := by linarith
  let F : Space n × Space n → ℂ := fun z ↦
    Complex.exp (-Complex.I * ((inner ℝ z.2 z.1 : ℝ) : ℂ)) *
      latticePhaseSum E (fun k ↦ f (OAI.Analysis.Fourier.WavePackets.integerVector k + z.2)) z.1
  have hFm : Measurable F := measurable_latticeAverage_integrand E hf
  have Havg := eLpNorm_average_rpow_le (OAI.Analysis.Fourier.Restriction.sphereMeasure n)
    (volume.restrict (OAI.Analysis.Fourier.WavePackets.unitCell n)) hFm hq
  have Hslice (y : Space n) :
      eLpNorm (fun ξ ↦ F (ξ, y)) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ^ q ≤
      C ^ q * ∑ k ∈ E, ‖f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ₑ ^ q := by
    have he : eLpNorm (fun ξ ↦ F (ξ, y)) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) =
        eLpNorm (latticePhaseSum E (fun k ↦ f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)))
          (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
      apply eLpNorm_congr_norm_ae
        (hFm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (by
          rw [← finitePhaseSum_integerVector]
          exact (continuous_finitePhaseSum _ _).aestronglyMeasurable)
      filter_upwards [] with ξ
      simp [F, Complex.norm_exp]
    rw [he]
    have H := ENNReal.rpow_le_rpow (hbound E (fun k ↦ f (OAI.Analysis.Fourier.WavePackets.integerVector k + y))) hq0.le
    have hs0 : 0 ≤ ∑ k ∈ E, ‖f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ ^ q := by positivity
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
      ← Real.rpow_mul hs0, one_div_mul_cancel hq0.ne', Real.rpow_one] at H
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at H
    have heq (z : ℂ) : ENNReal.ofReal (‖z‖ ^ q) = ‖z‖ₑ ^ q := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) hq0.le, ofReal_norm]
    simpa only [heq] using H
  have Hmass : (∫⁻ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
      ∑ k ∈ E, ‖f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ₑ ^ q) ≤ ∫⁻ x, ‖f x‖ₑ ^ q := by
    rw [MeasureTheory.lintegral_finsetSum _ (fun k _ ↦ by fun_prop)]
    rw [OAI.Analysis.Fourier.WavePackets.lintegral_eq_tsum_unitCell (fun x ↦ ‖f x‖ₑ ^ q)]
    exact ENNReal.sum_le_tsum E
  have Hpow : eLpNorm (latticeAverage E f) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ^ q ≤
      C ^ q * eLpNorm f (ENNReal.ofReal q) volume ^ q := by
    rw [OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hq0 hf.aestronglyMeasurable]
    calc
      _ ≤ ∫⁻ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
          eLpNorm (fun ξ ↦ F (ξ, y)) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ^ q := Havg
      _ ≤ ∫⁻ y in OAI.Analysis.Fourier.WavePackets.unitCell n, C ^ q *
          ∑ k ∈ E, ‖f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ₑ ^ q := lintegral_mono Hslice
      _ = C ^ q * ∫⁻ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
          ∑ k ∈ E, ‖f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ₑ ^ q := by
        apply lintegral_const_mul''
        fun_prop
      _ ≤ _ := mul_le_mul le_rfl Hmass zero_le zero_le
  have H := ENNReal.rpow_le_rpow Hpow (one_div_nonneg.mpr hq0.le)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] using H

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2107

noncomputable section WrapFile2110
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeAverage_eq_sum_cell_integrals {n : ℕ} (E : Finset (Fin n → ℤ))
    {f : Space n → ℂ} (hf : Integrable f) (ξ : Space n) :
    latticeAverage E f ξ = ∑ k ∈ E, ∫ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
      Complex.exp (-Complex.I * ((inner ℝ (OAI.Analysis.Fourier.WavePackets.integerVector k + y) ξ : ℝ) : ℂ)) *
        f (OAI.Analysis.Fourier.WavePackets.integerVector k + y) := by
  unfold latticeAverage latticePhaseSum
  simp_rw [Finset.mul_sum]
  have he (k : Fin n → ℤ) (y : Space n) :
      Complex.exp (-Complex.I * ((inner ℝ y ξ : ℝ) : ℂ)) *
        (f (OAI.Analysis.Fourier.WavePackets.integerVector k + y) *
          Complex.exp (-Complex.I * ((inner ℝ (OAI.Analysis.Fourier.WavePackets.integerVector k) ξ : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * ((inner ℝ (OAI.Analysis.Fourier.WavePackets.integerVector k + y) ξ : ℝ) : ℂ)) *
        f (OAI.Analysis.Fourier.WavePackets.integerVector k + y) := by
    simp only [inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  simp_rw [he]
  apply integral_finsetSum
  intro k hk
  exact ((measurePreserving_add_left volume (OAI.Analysis.Fourier.WavePackets.integerVector k)).integrable_comp_of_integrable
    (angularFourier_integrand_integrable hf ξ)).integrableOn

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tendsto_latticeAverage {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f) (ξ : Space n) :
    Tendsto (fun N ↦ latticeAverage (latticeBox n N) f ξ)
      atTop (𝓝 (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ)) := by
  have H := tendsto_unitCell_integral_boxes (angularFourier_integrand_integrable hf ξ)
  simpa only [← latticeAverage_eq_sum_cell_integrals _ hf ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier] using H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem restriction_of_lattice_bound_measurable {n : ℕ} {q : ℝ}
    (hq : 1 ≤ q) {C : ℝ≥0∞}
    (hbound : ∀ E : Finset (Fin n → ℤ), ∀ a : (Fin n → ℤ) → ℂ,
      eLpNorm (latticePhaseSum E a) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)))
    {f : Space n → ℂ} (hfm : Measurable f) (hfi : Integrable f) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      C * eLpNorm f (ENNReal.ofReal q) volume := by
  apply OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_le_of_tendsto_pointwise (OAI.Analysis.Fourier.Restriction.sphereMeasure n)
    (fun N ↦ (measurable_latticeAverage (latticeBox n N) hfm).aestronglyMeasurable)
    (continuous_angularFourier hfi).aestronglyMeasurable
    (tendsto_latticeAverage hfi) (by linarith)
  intro N
  exact eLpNorm_latticeAverage_le hq hbound _ hfm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem restriction_of_lattice_bound {n : ℕ} {q : ℝ}
    (hq : 1 ≤ q) {C : ℝ≥0∞}
    (hbound : ∀ E : Finset (Fin n → ℤ), ∀ a : (Fin n → ℤ) → ℂ,
      eLpNorm (latticePhaseSum E a) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)))
    {f : Space n → ℂ} (hfi : Integrable f) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      C * eLpNorm f (ENNReal.ofReal q) volume := by
  let g := hfi.aestronglyMeasurable.mk f
  have heq : f =ᵐ[volume] g := hfi.aestronglyMeasurable.ae_eq_mk
  have H := restriction_of_lattice_bound_measurable hq hbound
    hfi.aestronglyMeasurable.measurable_mk (hfi.congr heq)
  have hF : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f = OAI.Analysis.Fourier.LocalSmoothing.angularFourier g := funext (angularFourier_congr_ae heq)
  rwa [← hF, ← eLpNorm_congr_ae heq] at H

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2110

noncomputable section WrapFile2111
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sparse_bound_implies_restriction {n : ℕ} {p q : ℝ}
    (hq : 1 ≤ q) (hqp : q < p) {D : ℕ} (hD : 0 < D)
    (hSparse : ∀ α > (0 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      SparseFourierBound n (ENNReal.ofReal p) α D C) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Space n → ℂ, Integrable f →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * eLpNorm f (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := by linarith
  obtain ⟨C, hCt, hC⟩ := sparse_bound_implies_lattice_bound hq hqp hD hSparse
  have hexp : 0 ≤ 1 / q - 1 / p :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hq0 hqp.le)
  refine ⟨C * (OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ) ^ (1 / q - 1 / p), ?_, ?_⟩
  · exact ENNReal.mul_ne_top hCt
      (ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top _ _))
  · intro f hf
    exact restriction_of_lattice_bound hq
      (lattice_bound_lower_output hq0 hqp.le hC) hf

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2111

noncomputable section WrapFile2112
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_sparseFourierBound (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      SparseFourierBound n (ENNReal.ofReal (restrictionInputExponent n)) ε (16 * n) C := by
  classical
  obtain ⟨C, hC, HC⟩ := localSmoothing_sparse_restriction_indexed hls hn hε
  refine ⟨C, hC, ?_⟩
  intro R hR T hsep f hfm hfi hfs
  let e : Fin T.card ≃ ↥T := T.equivFin.symm
  let z : Fin T.card → Space n := fun i ↦ (e i).val
  refine HC T.card R hR z ?_ f hfm hfi ?_
  · intro i j hij
    apply hsep (z i) (e i).property (z j) (e j).property
    intro heq
    exact hij (e.injective (Subtype.ext heq))
  · intro x hx
    apply hfs x
    intro y hy
    have H := hx (T.equivFin ⟨y, hy⟩)
    simpa only [z, e, Equiv.symm_apply_apply] using H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_global_restriction (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 1 ≤ q) (hqc : q < restrictionInputExponent n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Space n → ℂ, Integrable f →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * eLpNorm f (ENNReal.ofReal q) volume := by
  exact sparse_bound_implies_restriction hq hqc (by omega : 0 < 16 * n)
    (fun ε hε ↦ localSmoothing_sparseFourierBound hls hn hε)

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2112

noncomputable section WrapFile2114
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphericalExtension_bound_of_restriction {n : ℕ} {p : ℝ} (hp : 1 < p)
    {C : ℝ≥0∞} (hCt : C ≠ ⊤)
    (hrestriction : ∀ f : Space n → ℂ, Integrable f →
      MemLp f (ENNReal.ofReal (p / (p - 1))) volume →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal (p / (p - 1))) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * eLpNorm f (ENNReal.ofReal (p / (p - 1))) volume)
    {g : Space n → ℂ} (hg : MemLp g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) :
    MemLp (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal p) volume ∧
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal p) volume ≤
        C * eLpNorm g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  have hgp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    exact_mod_cast ENNReal.ofReal_le_ofReal hp.le
  have hgi : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
    memLp_one_iff_integrable.mp (hg.mono_exponent hgp)
  have hEg : AEStronglyMeasurable (OAI.Analysis.Fourier.Restriction.sphericalExtension g) volume :=
    (continuous_sphericalExtension hgi).aestronglyMeasurable
  have H : eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal p) volume ≤
      C * eLpNorm g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    apply eLpNorm_le_of_integrable_pairing hp hEg (norm_sphericalExtension_le g)
    intro f hfi hfp
    have hfs : Integrable (fun x ↦ star (f x)) := by
      exact memLp_one_iff_integrable.mp (memLp_one_iff_integrable.mpr hfi).star
    have hfsp : MemLp (fun x ↦ star (f x)) (ENNReal.ofReal (p / (p - 1))) volume := hfp.star
    have hr := hrestriction (fun x ↦ star (f x)) hfs hfsp
    have hrm : MemLp (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x)))
        (ENNReal.ofReal (p / (p - 1))) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
      hr.trans_lt (ENNReal.mul_lt_top hCt.lt_top hfsp)
    rw [integral_sphericalExtension_pairing hfi hgi]
    have hpq : p.HolderConjugate (p / (p - 1)) :=
      (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
    calc
      _ ≤ eLpNorm g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) *
          eLpNorm (fun ω ↦ star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x)) ω))
            (ENNReal.ofReal (p / (p - 1))) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
        OAI.Analysis.Fourier.BochnerRiesz.enorm_integral_mul_le_eLpNorm (OAI.Analysis.Fourier.Restriction.sphereMeasure n) hg.aestronglyMeasurable
          hrm.star.aestronglyMeasurable hpq
      _ = eLpNorm g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) *
          eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x)))
            (ENNReal.ofReal (p / (p - 1))) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
        rw [show (fun ω ↦ star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x)) ω)) =
          star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x))) from rfl, eLpNorm_star]
      _ ≤ eLpNorm g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) *
          (C * eLpNorm (fun x ↦ star (f x)) (ENNReal.ofReal (p / (p - 1))) volume) := by
        exact mul_le_mul le_rfl hr zero_le zero_le
      _ = (C * eLpNorm g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) *
          eLpNorm f (ENNReal.ofReal (p / (p - 1))) volume := by
        rw [show (fun x ↦ star (f x)) = star f from rfl, eLpNorm_star]
        simp only [mul_left_comm, mul_assoc]
  exact ⟨H.trans_lt (ENNReal.mul_lt_top hCt.lt_top hg), H⟩

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2114

noncomputable section WrapFile2125
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem restriction_dual_exponent {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs : OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n < s) :
    1 < s ∧ 1 ≤ s / (s - 1) ∧ s / (s - 1) < restrictionInputExponent n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : 1 < s := by have := (OAI.OMeasureTheory.Kakeya.criticalExponent_gt_two hn).trans hs; linarith
  refine ⟨hs1, ?_, ?_⟩
  · apply (le_div_iff₀ (by linarith : 0 < s - 1)).mpr
    linarith
  · unfold restrictionInputExponent
    apply (div_lt_div_iff₀ (by linarith : 0 < s - 1) (by linarith : 0 < (n : ℝ) + 1)).mpr
    have H : 2 * (n : ℝ) < s * ((n : ℝ) - 1) := by
      apply (div_lt_iff₀ (by linarith : 0 < (n : ℝ) - 1)).mp
      exact hs
    nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_sphericalRestrictionConjecture (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing) :
    OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture := by
  apply sphericalRestriction_of_diagonal
  intro n hn s hs
  obtain ⟨hs1, hq1, hqc⟩ := restriction_dual_exponent hn hs
  obtain ⟨C, hC, HC⟩ := localSmoothing_global_restriction hls hn hq1 hqc
  refine ⟨C.toReal + 1, by positivity, ?_⟩
  intro g hg
  have H := (sphericalExtension_bound_of_restriction hs1 hC (fun f hf _ ↦ HC f hf) hg).2
  apply H.trans
  apply mul_le_mul' _ le_rfl
  calc
    C = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hC).symm
    _ ≤ ENNReal.ofReal (C.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_kakeyaMaximalConjecture (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing) :
    OAI.OMeasureTheory.Kakeya.KakeyaMaximalConjecture :=
  OAI.OMeasureTheory.Kakeya.restriction_implies_kakeyaMaximal (localSmoothing_sphericalRestrictionConjecture hls)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_kakeyaConjecture (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing) :
    OAI.OMeasureTheory.Kakeya.KakeyaConjecture :=
  OAI.OMeasureTheory.Kakeya.kakeyaMaximal_implies_kakeya (localSmoothing_kakeyaMaximalConjecture hls)

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2125

noncomputable section WrapFile2126
open OAI.Analysis.Fourier

noncomputable section
namespace OAI.OMeasureTheory.Kakeya

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem kakeya_maximal : KakeyaMaximalConjecture :=
  Restriction.localSmoothing_kakeyaMaximalConjecture LocalSmoothing.euclidean_local_smoothing

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem kakeya : KakeyaConjecture :=
  kakeyaMaximal_implies_kakeya kakeya_maximal

end OAI.OMeasureTheory.Kakeya
end
end WrapFile2126
