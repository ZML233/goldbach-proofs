import Conjectures.TriangleLogSaving.Jy16.Blocks
import Conjectures.TriangleLogSaving.Jy16.Tests

open Finset
namespace PositiveCollision

-- Concentrate mass at 5 so the first line is balanced. Perturb in the
-- difference of the first two line indicators. Only the second line detects it.
def exceptional : Cut := {6,11,14,24}
def middle (x : ℕ) : ℤ := if x = 5 then 328 else 2
def delta (x : ℕ) : ℤ :=
  if x ∈ ({5,12,22} : Cut) then 1 else if x ∈ ({11,14,24} : Cut) then -1 else 0
def leftW (x : ℕ) := middle x + delta x
def rightW (x : ℕ) := middle x - delta x
def sample (U : Cut) (w : ℕ → ℤ) := (668 - 2 * ∑ x ∈ U, w x) ^ 2

set_option maxHeartbeats 4000000 in
theorem collision {H : Rows} (sub : H ⊆ (range 171).powerset) (b : base ⊆ H)
    (shape : ∀ U ∈ H, U ∈ base ∨ core ⊆ U ∨ Disjoint core U) :
    ∃ w v : ℕ → ℝ, (∀ x ∈ range 171, 0 < w x ∧ 0 < v x) ∧
      (H.filter fun U => (lin (range 171) U w)^2 ≠ (lin (range 171) U v)^2).card = 1 := by
  have tw : ∑ x ∈ range 171, leftW x = 668 := by decide +kernel
  have tv : ∑ x ∈ range 171, rightW x = 668 := by decide +kernel
  have nice : ∀ U ∈ base, (sample U leftW ≠ sample U rightW ↔ U = exceptional) := by
    decide +kernel
  have hit : exceptional ∈ base := by decide +kernel
  have vanish (x : ℕ) (hx : x ∉ core) : delta x = 0 := by
    simp only [core,mem_insert,mem_singleton,not_or] at hx
    simp [delta,hx.1,hx.2.2.2.1,hx.2.2.1,hx.2.2.2.2.1,
      hx.2.2.2.2.2.2.2.2.2.1,hx.2.2.2.2.2.2.2.2.2.2.1]
  have calcSq (U : Cut) (hu : U ∈ H) (w : ℕ → ℤ) (tot : ∑ x ∈ range 171, w x = 668) :
      (lin (range 171) U (fun x => (w x : ℝ)))^2 = (sample U w : ℝ) := by
    rw [lin_eq (mem_powerset.mp (sub hu)), ← Int.cast_sum,tot,sample]
    push_cast
    rfl
  refine ⟨fun i => (leftW i : ℝ), fun i => (rightW i : ℝ), ?_, ?_⟩
  · intro x _
    have both : 0 < leftW x ∧ 0 < rightW x := by
      unfold leftW rightW middle delta
      split_ifs <;> omega
    change 0 < (leftW x : ℝ) ∧ 0 < (rightW x : ℝ)
    exact_mod_cast both
  apply card_eq_one.mpr
  refine ⟨exceptional, ?_⟩
  ext U
  rw [mem_filter, mem_singleton]
  by_cases hu : U ∈ H
  · rw [calcSq U hu leftW tw,calcSq U hu rightW tv,Ne,Int.cast_inj,
      and_iff_right hu]
    by_cases u : U ∈ base
    · exact nice U u
    have zero : ∑ x ∈ U, delta x = 0 := by
      rcases (shape U hu).resolve_left u with h|h
      · rw [← sum_subset h (fun i _ hi => vanish i hi)]
        decide +kernel
      · exact sum_eq_zero fun i hi => vanish i (fun hc => disjoint_left.mp h hc hi)
    have eq : sample U leftW = sample U rightW := by
      simp only [sample,leftW,rightW,sum_add_distrib,sum_sub_distrib,zero,add_zero,sub_zero]
    exact iff_of_false (not_not.mpr eq) (fun e => u (e.symm ▸ hit))
  · exact iff_of_false (fun h => hu h.1) (fun e => hu (e.symm ▸ b hit))

end PositiveCollision
