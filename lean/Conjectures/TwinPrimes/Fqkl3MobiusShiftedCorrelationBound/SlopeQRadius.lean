import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.SlopeFieldTransfer
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.RadiusDefs
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.OverFrob

/- q-step semisimplicity from local irreducibility. Adapted from the
approved PrimeGap186Kloosterman2Correlation.Radius, source derivation
FriedlanderIwaniec1985Tau3Ap58over115 (Apache-2.0). -/
noncomputable section
namespace Kl3Mill
open Dwork Dwork.Birch
open scoped BigOperators Matrix Polynomial

theorem semisimple_of_no_stable_Q {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (e : ℕ) (he : 1 ≤ e)
    {r_c : PosReal} (hr_c : 1 < r_c.1)
    (G : Matrix (Fin n) (Fin n) (TateDisk p (PosReal.pow r_c (p^e))))
    (A_p : Matrix (Fin n) (Fin n) (TateDisk p r_c))
    (hAp0 : (A_p.map TateDisk.evalZero).det ≠ 0)
    (hFrob : ∀ i j, TateDisk.D (A_p i j) +
      ((p^e : ℕ) : ℂ_[p]) • ∑ k, TateDisk.frob (p^e) (Nat.pow_pos (Fact.out : p.Prime).pos) (G i k) * A_p k j =
      ∑ k, A_p i k * TateDisk.restrict (PosReal.le_pow hr_c.le ((Nat.pow_pos (Fact.out : p.Prime).pos : 1 ≤ p^e)))
        (G k j))
    (hno : NoStable G) :
    IsDiffSemisimple (DiffMod.ofMatrix (overconvergentFieldDeriv p)
      (-(G.map (ofTateDiskField (p := p)
        (PosReal.one_lt_pow hr_c (Nat.pow_pos (Fact.out : p.Prime).pos)))))) := by
  have hp : p.Prime := Fact.out
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let hr₁ := PosReal.one_lt_pow hr_c ((Nat.pow_pos hp.pos : 0 < p^e))
  let A := A_p.map (ofTateDiskField (p := p) hr_c)
  have hA := unit_of_invertible_constant hr_c A_p hAp0
  refine semisimple_of_no_intertwined _ A (frobOverQ p e) ((p^e : ℕ) : ℂ_[p])
    (deriv_frobOverQ p e) hA (over_frob_odeQ e hr_c G A_p hFrob) ?_
  intro W hne hW hF
  let d := Module.finrank (OverconvergentField p) W
  have hd : d ≠ 0 := fun h => hne (Submodule.finrank_eq_zero.mp h)
  let c : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
  obtain ⟨I, M, hcols, hsub, hrep⟩ := exists_pivot_basis_matrix W (d := d) rfl
  obtain ⟨hu, heq⟩ := pivot_intertwined (frobOverQ p e) A hA W hF I M hcols hsub hrep
  have hboost := unit_intertwined_formalQ hr_c e he A_p I M hu heq
  let x := fun i => (hboost i c).choose
  have hx : toOver p hr₁ ∘ x = fun i => M i c := by
    ext i
    apply toFormalField_injective p
    rw [Function.comp_apply, toOver_formal]
    exact (hboost i c).choose_spec
  refine top_of_disk_column hr₁ G hno W hW x ?_ (hx.symm ▸ hcols c)
  intro h
  have hpiv : M (I c) c = 1 := by
    simpa using congrFun (congrFun hsub c) c
  have hz := congrFun hx (I c)
  rw [hpiv, h, Function.comp_apply, Pi.zero_apply, map_zero] at hz
  exact zero_ne_one hz

end Kl3Mill
