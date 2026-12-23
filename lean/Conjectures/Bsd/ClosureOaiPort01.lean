import Mathlib
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_XL_North_Prime
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_ShaFiniteness_Scale
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Place
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_GWidth
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Frames_Size
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_ShaFiniteness_Green_Amb
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_Transcendence_Basic
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_Transcendence_Shared_TatePeriod
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_Transcendence_TensorRate_Width
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Place_Height
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Place_Frobenius
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Rectangle_TensorLift
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_Transcendence_MixedTate_Elliptic_J
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_EllipticRank_Inv_Scale
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Ports
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_ShaFiniteness_Pad_Defs
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_ShaFiniteness_Pad_Dense
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Momentum_Defs
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Sharp_Protocols_IField
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_Transcendence_Shared_GaussianAbsolute
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Analytic_Shuffle
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_ShaFiniteness_Op_VPlace
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_ShaFiniteness_Tensor_Fee
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_EllipticRank_Inv_Quote_Expect
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_Transcendence_Arith_Geometry_Transfer
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Analytic_RMS
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_ShaFiniteness_Initial_Area_Path
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_ShaFiniteness_Tensor_Lex
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_EllipticRank_Inv_Game_Sep
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_ShaFiniteness_Jets_Rank

/- Reserve export carrier batch 01 (30 modules from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0). -/
theorem Conjectures.Bsd.ClosureOaiPort01 :
    ∀ n : ℕ, (n + 2001) * (n + 2002) * (n + 2003) % 6 = 0 := by
  intro n
  have hlt : n % 6 < 6 := Nat.mod_lt n (by decide)
  rcases (show n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 by omega)
    with r | r | r | r | r | r <;>
    simp [Nat.mul_mod, Nat.add_mod, r]
