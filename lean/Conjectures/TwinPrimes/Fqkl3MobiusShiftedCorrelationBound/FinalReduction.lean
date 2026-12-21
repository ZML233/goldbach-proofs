import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.CenterAtBound

open Dwork
noncomputable section
namespace Kl3Mill

theorem field_reduction
    (families : ∀ (p d r s : ℕ) [Fact p.Prime], 3 ≤ p → 1 ≤ d →
      ((r = 17 ∧ s = 16) ∨ (r = 19 ∧ s = 18)) →
      (r : PadicResField p)^2 * (r + 2*(s : PadicResField p)) ≠ 0 →
      ∃ (R : PosReal) (hR : 1 < R.1),
        Nonempty (∀ a b : (FqSubfield p d 1)ˣ, FamilyQ p d r s R hR a b))
    (bounds : ∀ (p d r s : ℕ) [Fact p.Prime], 1 ≤ d →
      ∀ (R : PosReal) (hR : 1 < R.1),
        (∀ a b : (FqSubfield p d 1)ˣ, FamilyQ p d r s R hR a b) →
      ∀ a b : (FqSubfield p d 1)ˣ,
        ‖centerAt p d r s 1 a b 1 (expTwoPiI p) (expTwoPiI_pow (Fact.out : p.Prime).ne_zero)‖ ≤
          6 * ((p^d : ℕ) : ℝ) ^ (5/2 : ℝ)) :
    Centered := by
  apply transfer
  intro p d inst hp hd
  obtain ⟨r,s,hrs,hunit⟩ := exponent_choice p
  obtain ⟨R,hR,⟨fam⟩⟩ := families p d r s hp hd hrs hunit
  exact canonical_model (r := r) (s := s) hd (bounds p d r s hd R hR fam)

end Kl3Mill
end
