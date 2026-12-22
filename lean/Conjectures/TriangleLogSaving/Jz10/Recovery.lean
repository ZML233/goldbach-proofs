import Conjectures.TriangleLogSaving.Jz10.Weights
import Conjectures.TriangleLogSaving.Jz10.Rank

open Finset Puncture
namespace TwoHoles

open scoped Classical

lemma reading_formula (w : ℕ → ℝ) (i : ℕ) :
    reading (row i) w = (∑ x ∈ D, w x) - 2 * ∑ x ∈ row i, w x := by
  have eq (x : ℕ) : (if x ∈ row i then -w x else w x) =
      w x - 2 * (if x ∈ row i then w x else 0) := by split <;> ring
  unfold reading
  simp_rw [eq]
  rw [sum_sub_distrib,← mul_sum,sum_ite_mem,inter_eq_right.mpr (row_sub i)]

lemma exceptional_only {e : ℕ} (he : e ∈ I) (w u : ℕ → ℝ) (hp : ∀ x ∈ D, 0 < w x ∧ 0 < u x)
    (hs : ∀ U ∈ H.erase (row e), TwoHoles.sq U w = TwoHoles.sq U u)
    (a : e ≠ 77) (b : e ≠ 174) : ∀ x ∈ D, w x = u x := by
  let d := liftD (fun x => w x - u x)
  let A := active e d
  have sub : A ⊆ I := act_in e d
  have bal (i : ℕ) (hi : i ∈ A) : balanced (fun x => w x + u x) i := by
    obtain ⟨h,k⟩ := mem_filter.mp hi
    obtain ⟨ne,m⟩ := mem_erase.mp h
    have r := hs _ (survives he m ne)
    unfold TwoHoles.sq at r
    rw [sq_eq_sq_iff_eq_or_eq_neg,reading_formula,reading_formula] at r
    change score (liftD (fun x => w x - u x)) i ≠ 0 at k
    rw [score_eq,reading_formula,sum_sub_distrib,sum_sub_distrib] at k
    unfold balanced
    rw [sum_add_distrib,sum_add_distrib]
    rcases r with r|r
    · exact (k (by linarith only [r])).elim
    · linarith only [r]
  have fam := compatible (fun i hi => add_pos (hp i hi).1 (hp i hi).2) sub bal
  have ne : e ∉ A := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
  have hd : Drops d := drops _
  have sup : Supported d (insert e A) := by
    intro i hi hn
    by_contra z
    obtain ⟨n,t⟩ := not_or.mp (mt mem_insert.mpr hn)
    exact t (mem_filter.mpr ⟨mem_erase.mpr ⟨n,hi⟩,z⟩)
  have dd : ∀ x ∈ I, d x = 0 := by
    rcases fam.bound.eq_or_lt with n|n
    · exact four hd he a b fam ne n sup
    · exact three hd (insert_subset_iff.mpr ⟨he,sub⟩) (by rw [card_insert_of_notMem ne]; omega) sup
  intro x hx
  have f := dd x (subD hx)
  simpa only [d,lift_kept hx,sub_eq_zero] using f

theorem exactly (e : ℕ) (he : e ∈ I) : clashAt e ↔ e = 77 ∨ e = 174 := by
  constructor
  · rintro ⟨w,u,hp,⟨x,hx,ne⟩,hs⟩
    by_contra! h
    exact ne (exceptional_only he w u hp hs h.1 h.2 x hx)
  · rintro (rfl|rfl)
    · exact exceptional c77
    · exact exceptional c174

end TwoHoles
