import Mathlib
import Conjectures.ArxivProblems.KendallPerfect.Small
import Conjectures.ArxivProblems.KendallPerfect.Seven
import Conjectures.ArxivProblems.KendallPerfect.TwoBits
import Conjectures.ArxivProblems.KendallPerfect.Growth
import Conjectures.ArxivProblems.KendallPerfect.P11Closed
import Conjectures.ArxivProblems.KendallPerfect.P13Closed
import Conjectures.ArxivProblems.KendallPerfect.P17Short
import Conjectures.ArxivProblems.KendallPerfect.P19Short

theorem Conjectures.ArxivProblems.KendallPerfect : (by
  classical
  exact
    ∀ p : ℕ, p.Prime → 3 ≤ p → ¬ ∃ C : Finset (Equiv.Perm (Fin (2*p))), ∀ π : Equiv.Perm (Fin (2*p)), ∃! c, c ∈ C ∧ (π=c ∨ ∃ i j : Fin (2*p), i.val+1=j.val ∧ π=c*Equiv.swap i j)) := by
  intro p hprime hp
  rintro ⟨C,hc⟩
  have h := Kendall.Growing.reduced rfl hp hprime C hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Kendall.six hc
  · exact Kendall.ten hc
  · exact Kendall.fourteen hc
  · exact Kendall.Weights.Case11.eliminated hc
  · exact Kendall.Weights.Case13.eliminated hc
  · exact Kendall.Profile.Case17.eliminated hc
  · exact Kendall.Profile.Case19.eliminated hc
  · exact Kendall.forty_six hc
