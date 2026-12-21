import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.FiniteFieldModel
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.BaseTransport
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- The finite field identification uses Dwork.FiniteFieldModel from the verified
   Deligne1977 development, based on Google DeepMind formal-papers, Apache-2.0. -/
noncomputable section
open scoped Classical
open Dwork
namespace Kl3Mill

def rootChar (p d : ℕ) [h : Fact p.Prime] : AddChar (FqSubfield p d 1) ℂ :=
  canonicalAddChar p d 1 (expTwoPiI p) (expTwoPiI_pow h.out.ne_zero)

lemma rootChar_ne_one (p d : ℕ) [h : Fact p.Prime] : rootChar p d ≠ 1 :=
  canonicalAddChar_ne_one p d 1 (expTwoPiI_pow h.out.ne_zero) (expTwoPiI_ne_one h.out.one_lt)

def ModelEstimate (p d : ℕ) [Fact p.Prime] : Prop :=
  ∀ a b : (FqSubfield p d 1)ˣ,
    let q : ℕ := p^d
    ‖completed (rootChar p d) a b + (q:ℂ) + (q:ℂ)^2‖ ≤ 6 * (q:ℝ) ^ (5/2 : ℝ)

lemma scale_five_halves {q : ℝ} (hq : 0 < q) :
    6 * q ^ (5/2 : ℝ) = 6*q*q*Real.sqrt q := by
  rw [show (5/2 : ℝ) = 1/2 + 1 + 1 by norm_num,
    Real.rpow_add_one hq.ne', Real.rpow_add_one hq.ne', Real.sqrt_eq_rpow]
  ring

theorem transfer (h : ∀ p d : ℕ, ∀ [Fact p.Prime], 3 ≤ p → 1 ≤ d → ModelEstimate p d) :
    Centered := by
  intro E _ _ ho
  obtain ⟨p, _, d, hp, hc⟩ := FiniteField.card' E
  have : Fact p.Prime := ⟨hp⟩
  have hd : 1 ≤ (d : ℕ) := d.pos
  have hodd : Odd p := by
    rw [hc, Nat.odd_pow_iff (Nat.ne_of_gt hd)] at ho
    exact ho
  have h3 : 3 ≤ p := by
    have h2 := hp.two_le
    obtain ⟨t,ht⟩ := hodd
    omega
  let e : E ≃+* FqSubfield p (d:ℕ) 1 :=
    FiniteField.ringEquivOfCardEq (by rw [hc,card_fqSubfield p d 1 hd le_rfl,mul_one])
  let ψ := rootChar p (d:ℕ)
  refine ⟨ψ.compAddMonoidHom e.toAddMonoidHom, ?_, ?_⟩
  · intro hφ
    apply rootChar_ne_one p (d:ℕ)
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    exact congrArg (fun u : AddChar E ℂ => u y) hφ
  intro a b ha hb q
  have hq : 0 < q := by unfold q; positivity
  rw [completed_ringEquiv, ← scale_five_halves hq]
  simp only [q, Complex.ofReal_natCast, hc]
  exact h p (d:ℕ) h3 hd (Units.mk0 (e a) ((map_ne_zero e).2 ha))
    (Units.mk0 (e b) ((map_ne_zero e).2 hb))

end Kl3Mill
end
