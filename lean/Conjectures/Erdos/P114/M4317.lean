import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace EHP
theorem exists_separated_heights_in_cells (E : Set ℝ) (N : ℕ) (w δ : ℝ)
    (hw : 0<w) (_hδ : 0≤δ) (hE : E ⊆ Ioo 0 ((N:ℝ)*w))
    (hmass : ENNReal.ofReal ((N:ℝ)*δ) < volume E) :
    ∃ a∈E, ∃ b∈E, δ < b-a ∧ b-a ≤ w := by
  classical
  let piece (i : Fin N) := E ∩ Icc ((i.val:ℝ)*w) (((i.val:ℝ)+1)*w)
  have hcover : E ⊆ ⋃ i, piece i := by
    intro x hx
    obtain ⟨hx0,hxN⟩ := hE hx
    have hf : ⌊x/w⌋₊ < N :=
      (Nat.floor_lt (div_nonneg hx0.le hw.le)).mpr ((div_lt_iff₀ hw).mpr hxN)
    refine mem_iUnion.mpr ⟨⟨_,hf⟩,hx,?_,?_⟩
    · exact (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg hx0.le hw.le))
    · exact ((div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (x/w))).le
  by_contra hnone
  have hpiece (i : Fin N) : volume (piece i) ≤ ENNReal.ofReal δ := by
    apply (Real.volume_le_diam _).trans
    apply Metric.ediam_le_of_forall_dist_le
    intro x hx y hy
    obtain ⟨hxE,hxlo,hxhi⟩ := hx
    obtain ⟨hyE,hylo,hyhi⟩ := hy
    have hxy : x-y ≤ w := by linarith only [hxhi,hylo]
    have hyx : y-x ≤ w := by linarith only [hyhi,hxlo]
    rw [Real.dist_eq,abs_le]
    constructor
    · by_contra! hlt
      exact hnone ⟨x,hxE,y,hyE,by linarith only [hlt],hyx⟩
    · exact le_of_not_gt (fun hlt => hnone ⟨y,hyE,x,hxE,hlt,hxy⟩)
  apply (not_le_of_gt hmass)
  calc
    volume E ≤ volume (⋃ i, piece i) := measure_mono hcover
    _ ≤ ∑ i, volume (piece i) := measure_iUnion_fintype_le volume piece
    _ ≤ ∑ _i : Fin N, ENNReal.ofReal δ := Finset.sum_le_sum (fun i _ => hpiece i)
    _ = ENNReal.ofReal ((N:ℝ)*δ) := by
      simp [ENNReal.ofReal_mul (Nat.cast_nonneg N),nsmul_eq_mul]
theorem exists_two_large_degree_heights (E : Set ℝ) (k : ℕ) (hk : 0<k)
    (hE : E ⊆ Ioo 0 (1/16:ℝ)) (hmass : ENNReal.ofReal (1/256:ℝ) ≤ volume E) :
    ∃ a∈E, ∃ b∈E,
      (1:ℝ)/(6144*k) < b-a ∧ b-a ≤ (1/6:ℝ)/(16*k) := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  apply exists_separated_heights_in_cells E (6*k) ((1/6:ℝ)/(16*k)) (1/(6144*k))
    (by positivity) (by positivity)
  · have hlen : ((6*k:ℕ):ℝ)*((1/6:ℝ)/(16*k))=1/16 := by
      push_cast
      field_simp
    rwa [hlen]
  · refine lt_of_lt_of_le ?_ hmass
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1/256)).mpr
    push_cast
    field_simp
    linarith only [hkR]
end EHP
