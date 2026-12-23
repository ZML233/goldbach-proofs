import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.CenterManuscripts.QuadGramIdentity : (by
  classical
  exact ∀ p q u v P : ℝ, (p^2*P-u^2)*(q^2*P-v^2) = (p*q*P-u*v)^2 - (p*v-q*u)^2*P) := by
  intro p q u v P
  ring
