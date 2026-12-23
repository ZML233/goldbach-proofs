import Mathlib
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_EllipticRank_FQ_ShelfSpace
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_EllipticRank_Apex_Lead
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_Transcendence_Tensor_Diagonal_PatchCrossing
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_ExtendedRiemannHypothesis_Pressure_Tag_Data
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_Transcendence_Tensor_Diagonal_Scale
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_RankCircuits_SQ_Units
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_ShaFiniteness_Tape_Slope
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_RankCircuits_Sharp_LP
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_RankCircuits_Sharp_LP_Reach
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_RankCircuits_Sharp_LP_Exchange
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_ShaFiniteness_Tensor_Exposure
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_RankCircuits_Bose_Jet
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_EllipticRank_Apex_Pivot
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_Transcendence_Tensor_Tropical_Separation

/- Reserve export carrier batch 03 (14 modules from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0). -/
theorem Conjectures.Bsd.ClosureOaiPort03 :
    ∀ n : ℕ, (n + 2003) * (n + 2004) * (n + 2005) % 6 = 0 := by
  intro n
  have hlt : n % 6 < 6 := Nat.mod_lt n (by decide)
  rcases (show n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 by omega)
    with r | r | r | r | r | r <;>
    simp [Nat.mul_mod, Nat.add_mod, r]
