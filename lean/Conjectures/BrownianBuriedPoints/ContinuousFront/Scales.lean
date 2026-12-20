import Conjectures.BrownianBuriedPoints.ContinuousFront.DiskChance

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation
variable {P : Measure F} [IsProbabilityMeasure P] {k n : ℕ} {R : ℝ}

def weight (i : Fin k) := 1 + (i.val:ℝ)/k
lemma weight_bounds (i : Fin k) : weight i ∈ Ico (1:ℝ) 2 := by
  have hi : (i.val:ℝ) < k := by exact_mod_cast i.isLt
  have hk : 0 < (k:ℝ) := (Nat.cast_nonneg _).trans_lt hi
  unfold weight
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith [(div_lt_one hk).mpr hi]⟩

lemma weight_pos (i : Fin k) : 0 < weight i := zero_lt_one.trans_le (weight_bounds i).1

lemma weight_inj (i j : Fin k) (h : weight i = weight j) : i = j := by
  have hk : (k:ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt i.isLt)).ne'
  apply Fin.ext
  exact_mod_cast (div_left_inj₀ hk).mp (add_left_cancel h : (i.val:ℝ)/k = (j.val:ℝ)/k)

def weightSet (k : ℕ) :=
  Set.range (fun z : Fin k × Fin k => weight z.1 / weight z.2) \ {(1:ℝ)}

lemma weightSet_finite (k : ℕ) : (weightSet k).Finite := (finite_range _).sdiff

def sizeAt (R : ℝ) (i : Fin n × Fin k) := R / 5000^(i.1.val) * weight i.2

lemma size_pos (hR : 0 < R) (i : Fin n × Fin k) : 0 < sizeAt R i :=
  mul_pos (by positivity) (weight_pos _)

lemma size_bounds (hR : 0 < R) (i : Fin n × Fin k) :
    R / 5000^n ≤ sizeAt R i ∧ sizeAt R i < 2*R := by
  let r := R / (5000:ℝ)^i.1.val
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ R := div_le_self hR.le (one_le_pow₀ (by norm_num))
  exact ⟨(div_le_div_of_nonneg_left hR.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) i.1.isLt.le)).trans
      (le_mul_of_one_le_right hr.le (weight_bounds _).1),
    (mul_lt_mul_of_pos_left (weight_bounds i.2).2 hr).trans_le (by linarith)⟩

lemma size_gap (hR : 0 < R) {i j : Fin n × Fin k} (h : i.1.val < j.1.val) :
    4 * sizeAt R j < sizeAt R i := by
  have h1 : R / 5000^j.1.val ≤ R / 5000^(i.1.val+1) :=
    div_le_div_of_nonneg_left hR.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) h)
  rw [pow_succ,← div_div] at h1
  have hj := mul_lt_mul_of_pos_left (weight_bounds j.2).2 (by positivity : 0 < R/5000^j.1.val)
  have hi := le_mul_of_one_le_right (by positivity : 0 ≤ R/5000^i.1.val) (weight_bounds i.2).1
  unfold sizeAt
  linarith [show 0 < R/5000^i.1.val by positivity]

lemma size_ratios (hR : 0 < R) : ratios (sizeAt (n := n) (k := k) R) (weightSet k) := by
  intro i j hne h
  have hi := size_pos hR i
  rcases lt_trichotomy i.1.val j.1.val with he|he|he
  · exact False.elim (((le_div_iff₀ hi).mp h.1).not_gt (by linarith [size_gap hR he]))
  swap
  · exact False.elim (((div_le_iff₀ hi).mp h.2).not_gt (size_gap hR he))
  rw [sizeAt,sizeAt,← he,mul_div_mul_left _ _ (by positivity)]
  refine ⟨⟨(j.2,i.2),rfl⟩,fun h' => hne (Prod.ext (Fin.ext he.symm) ?_)⟩
  exact weight_inj _ _ ((div_eq_one_iff_eq (weight_pos i.2).ne').mp h')

lemma size_chance (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {p : ℝ} (hp : p < (P.prod P).real framed) (k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/32 ∧ ∀ n : ℕ, ∀ R : ℝ, 0 < R →
      diskChance (P.prod P) p ε (sizeAt (n := n) (k := k) R) := by
  obtain ⟨ε,hε,hε',hp'⟩ := clearFrame_pos hB hp (weightSet_finite k) (fun h => h.2 rfl)
  exact ⟨ε,hε,hε',fun _ _ hR =>
    scale_clearFrame hB (size_pos hR) (size_ratios hR) hp'⟩

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
