import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.MatchingMean

namespace Drift.Matching

open Finset GN06.Translate GN06.Translate.Bounded GN06.Translate.Bounds
open scoped Classical
noncomputable section

variable {S : Finset ℕ} {m z r : ℕ} {d : ℝ} {α : Type*}

/-- A uniform bound for the change caused by one coordinate.
The weight of an individual edge is at most m^7. -/
def cost (m : ℕ) : ℝ := 101 * (m:ℝ)^7

def Ready (S : Finset ℕ) (m r : ℕ) (d : ℝ) : Prop :=
  2 * (r:ℝ) * S.card * cost m ^ 2 ≤ d ^ 2

theorem ready_bound (hs : Ready S m r d) :
    2 * (r:ℝ) * (∑ _q ∈ S, cost m ^ 2) ≤ d^2 := by
  rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  exact hs

theorem upper_tail {A : Sheet α} (hd : 0 < d)
    (hc : ∀ q ∈ S, ∀ u ∈ levels m q, ((A.bad q u).card:ℝ) ≤ cost m)
    (hs : Ready S m r d)
    (hm : ∑ θ ∈ cube S (levels m), A.score (fun _ => 0) θ ≤ d * (cube S (levels m)).card) :
    Likely S (levels m) (fun _ => 0) (fun v => ((A.pass S v).card:ℝ) ≤ 2*d) r := by
  let f := A.score (P := S) (fun _ => 0)
  have hneg : Changes S (levels m) (fun θ => -f θ) (fun _ => cost m) := by
    intro p hp θ hθ ψ hψ he
    rw [neg_sub_neg]
    exact A.changes (fun _ => 0) hc p hp ψ hψ θ hθ (fun q hq h => (he q hq h).symm)
  by_cases he : (cube S (levels m)).Nonempty
  · have hv : -d ≤ avg (cube S (levels m)) (fun θ => -f θ) := by
      rw [avg,sum_neg_distrib,le_div_iff₀ (Nat.cast_pos.mpr he.card_pos),neg_mul]
      exact neg_le_neg hm
    unfold Likely missed
    apply le_trans _ (hneg.bits hd (ready_bound hs))
    apply Nat.mul_le_mul_right
    apply card_le_card
    intro θ hθ
    obtain ⟨ht, hb⟩ := mem_filter.mp hθ
    have hf : 2*d < f θ := lt_of_not_ge hb
    exact mem_filter.mpr ⟨ht, by linarith⟩
  · simp [Likely, missed, not_nonempty_iff_eq_empty.mp he]

theorem lower_tail {A : Sheet α} (hd : 0 < d)
    (hc : ∀ q ∈ S, ∀ u ∈ levels m q, ((A.bad q u).card:ℝ) ≤ cost m)
    (hs : Ready S m r d)
    (hm : 4*d * (cube S (levels m)).card ≤ ∑ θ ∈ cube S (levels m), A.score (fun _ => 0) θ) :
    Likely S (levels m) (fun _ => 0) (fun v => 2*d ≤ ((A.pass S v).card:ℝ)) r := by
  unfold Likely missed
  simp only [not_le]
  apply (A.changes (fun _ => 0) hc).half (by linarith : 0 < 2*d)
  · exact (ready_bound hs).trans (by nlinarith)
  · rwa [show 2 * (2*d) = 4*d by ring]

/-- If the missed fraction is below 1/m, even a prescribed source can be active. -/
theorem choose_zero {E : (ℕ → ℕ) → Prop}
    (hz : z ∈ S) (hm : 0 < m) (hr : m < 2^r)
    (hl : Likely S (levels m) (fun _ => 0) E r) :
    ∃ v : ℕ → ℕ, v z = 0 ∧ E v := by
  let F : ℕ → Finset ℕ := fun q => if q = z then {0} else levels m q
  have hpos : 0 < (cube S F).card := by
    refine card_pos.mpr (pi_nonempty.mpr ?_)
    intro q _
    unfold F
    split
    · exact ⟨0, mem_singleton_self _⟩
    · exact ⟨0,mem_range.mpr hm⟩
  have eq : (cube S F).card * m = (cube S (levels m)).card := by
    rw [cube,card_pi,cube,card_pi,← prod_erase_mul S (fun q => (F q).card) hz,
      ← prod_erase_mul S (fun q => (levels m q).card) hz]
    have aux : (∏ q ∈ S.erase z, (F q).card) = ∏ q ∈ S.erase z, (levels m q).card :=
      prod_congr rfl fun q hq => by simp [F, (mem_erase.mp hq).1]
    rw [aux,show F z = {0} by simp [F],card_singleton,mul_one,levels,card_range]
  by_contra! hn
  have sub : cube S F ⊆ missed S (levels m) (fun _ => 0) E := by
    intro θ hθ
    have key : θ z hz = 0 := by
      have he := mem_pi.mp hθ z hz
      simpa [F] using he
    refine mem_missed.mpr ⟨mem_pi.mpr ?_, hn _ ((extend_mem _ hz).trans key)⟩
    intro q hq
    by_cases he : q = z
    · subst q
      rw [key]
      exact mem_range.mpr hm
    · have he' := mem_pi.mp hθ q hq
      simpa [F, he] using he'
  have hle := (Nat.mul_le_mul_right (2^r) (card_le_card sub)).trans hl
  rw [← eq] at hle
  exact (Nat.not_le.mpr hr) (Nat.le_of_mul_le_mul_left hle hpos)

end
end Drift.Matching
