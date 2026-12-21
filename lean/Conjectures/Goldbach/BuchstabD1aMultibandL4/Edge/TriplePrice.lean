import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.LastPrime
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Tariff

noncomputable section
namespace L4Edge.Mass

variable {m x y z : ℝ}

theorem span_pos (hm : 1/3 < m) : 0 < span m := by
  unfold span delta
  linarith

theorem floor_pos (hu : m ≤ 0.361) : 0.07 < floorExp m := by
  unfold floorExp delta
  linarith

theorem order (hm : 1/3 < m) :
    floorExp m < pivot m ∧ pivot m < upperThird m ∧ upperThird m < m := by
  unfold floorExp pivot upperThird span delta
  constructor
  · linarith
  constructor <;> linarith

private theorem top (hm : 1/3 < m) (hx : x ≤ m) : rate m x ≤ 4/3 := by
  refine max_le (by norm_num) ((div_le_iff₀ (span_pos hm)).mpr ?_)
  unfold pivot
  linarith

private theorem low (hm : 1/3 < m) (hx : x ≤ pivot m) : rate m x = 0 :=
  max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (span_pos hm).le)

private theorem full (hm : 1/3 < m) (hx : pivot m ≤ x) :
    rate m x = 2*(x-pivot m)/span m :=
  max_eq_right (div_nonneg (by linarith) (span_pos hm).le)

theorem triple (hm : 1/3 < m) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z < m)
    (ht : x + y + z ≤ 1) (hp : 0 < rate m x + rate m y + rate m z - 2) :
    (x < pivot m ∧ upperThird m ≤ y ∧ rate m x + rate m y + rate m z - 2 ≤ 2/3) ∨
    (pivot m ≤ x ∧ rate m x + rate m y + rate m z - 2 ≤ 2*delta/span m) := by
  rcases lt_or_ge x (pivot m) with h|h
  · have hl := low hm h.le
    have hu := top hm hz.le
    refine Or.inl ⟨h,?_,by linarith [top hm (hyz.trans hz.le)]⟩
    by_contra! hbad
    have he : rate m y ≤ 2/3 := by
      refine max_le (by norm_num) ((div_le_iff₀ (span_pos hm)).mpr ?_)
      unfold pivot
      unfold upperThird at hbad
      linarith
    linarith
  · refine Or.inr ⟨h,?_⟩
    rw [full hm h,full hm (h.trans hxy),full hm ((h.trans hxy).trans hyz),
      ← add_div,← add_div]
    have hs := span_pos hm
    field_simp
    unfold pivot span
    linarith

end L4Edge.Mass
end
