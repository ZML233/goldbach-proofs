import Conjectures.Cuts.Refute7e056058e0767656293a7779.P022
import Conjectures.Cuts.Refute7e056058e0767656293a7779.P028

/-!
A sub-double-exponential upper bound along the powers of two.
Our splitting argument follows the mathematical approach of the AI-generated
manuscript submitted by Ryan Alweiss, An upper bound for diagonal two-colour
Ramsey numbers of triples, Hexagon 2612.02598v2, sections 1 to 13.
We use discrete finite laws, a compact potential fit, and a local termination
argument. Only an unbounded sequence of clique sizes is needed.
-/
open Filter

namespace R3

theorem splitting : Splitting := by
  have hc : ∀ᶠ p : ℕ in atTop, Pressure.ComparisonAt p := by
    filter_upwards [Pressure.comparison_given,opt_at] with p hp h
    exact hp h
  have hi : ∀ᶠ p : ℕ in atTop, Pressure.InsertionAt p := by
    filter_upwards [Pressure.insertion_given,opt_at,hc] with p hp h h'
    exact hp h h'
  exact Site.splitting opt_at hc hi Promotion.promotion_at certified_at

theorem upper_bound : Growth := diagonal splitting

end R3

theorem Conjectures.Cuts.Refute7e056058e0767656293a7779 : ¬ ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let hr (r n : ℕ) := sInf {m : ℕ | ∀ c : Finset (Fin m) → Bool,
  ∃ S : Finset (Fin m), S.card = n ∧ ∃ color, ∀ e : Finset (Fin m), e ⊆ S → e.card = r → c e = color};
open Real Filter in
∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (2 : ℝ) ^ (c * n) ≤ hr 3 n
)) := by
  exact R3.reject564 R3.upper_bound
