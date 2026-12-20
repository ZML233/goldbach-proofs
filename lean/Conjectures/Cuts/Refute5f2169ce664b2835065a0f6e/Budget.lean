import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Mismatch

namespace Winding
open Real Finset
noncomputable section

variable {N : ℕ} {L ω r : ℝ}

/- Set h after measuring the actual disagreement. The cost then pays
for a fixed multiple of the r-strips and tends to zero relative to N. -/
lemma choose_h (s : Size N L ω r) (hs : Slow N L ω) (est : Estimates N L ω) :
    ∃ h : ℝ, 0 < h ∧ h ≤ r ∧ h < 1/10 ∧
      (1/(1/4) + log N) * mismatch N L ω * (1/4) * N / h^2 = r*N := by
  obtain ⟨hm,hm'⟩ := mismatch_bound s hs est
  have lp := s.lp
  have rp := s.rp
  have hp : 0 < 4 + log N := by linarith [Real.log_natCast_nonneg N]
  let q := (4 + log N) * mismatch N L ω * (1/4) / r
  have qp : 0 < q := by unfold q; positivity
  have hq : q ≤ r^2 := by
    unfold q
    rw [div_le_iff₀ rp]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' hp.le)
      (by norm_num : (0:ℝ) ≤ 1/4)).trans
    field_simp
    linarith only [s.large,hp]
  have hr : √q ≤ r := (Real.sqrt_le_iff).mpr ⟨rp.le,hq⟩
  refine ⟨√q,Real.sqrt_pos.mpr qp,hr,by linarith [s.rs],?_⟩
  rw [Real.sq_sqrt qp.le, div_eq_iff qp.ne',show (1:ℝ)/(1/4) = 4 by norm_num]
  unfold q
  field_simp

lemma paid_strips (s : Size N L ω r) :
    ((strips N ω r).card:ℝ) ≤ 20*(r*N) := by
  have h := strips_card s s.margin
  linarith [mul_pos s.rp s.xp]

end
end Winding
