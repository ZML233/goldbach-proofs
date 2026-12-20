import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcComparison
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointTablesAll

/-! A single theorem from the verified prime-sum dependency suffices.
The proof works at s = 32 and chooses the starting index only after
the constants in that theorem have been fixed. -/

namespace GN06
open ColumnGraph.Concrete

theorem blocked_origin (h : Arc.Character) :
    ∃ n x : ℕ, 16384 ≤ n ∧ Even n ∧ Valid n x ∧ n ≤ 4*x ∧ 2*x < n ∧
      ∀ inc : Bool, ¬ Path n inc (Nat.log 2 n) x := by
  obtain ⟨i,hp⟩ := Arc.primeComparison h 32
  exact JointWindows.witness le_rfl hp (Joint.windows 32 i)

theorem resolution (h : Arc.Character) : ¬ Frozen := by
  obtain ⟨i,hp⟩ := Arc.primeComparison h 32
  exact JointWindows.refute le_rfl hp (Joint.windows 32 i)

end GN06
