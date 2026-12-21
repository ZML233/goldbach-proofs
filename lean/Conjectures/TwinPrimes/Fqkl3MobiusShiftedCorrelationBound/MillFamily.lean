import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillSeed
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillTrace
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.GroupedNine
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillBlock
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillSemisimple
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.SlopeBasis
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.SlopePath

/- Assembly of the centered q-Frobenius family on the two monomial paths.
   Uses the normalizations of PrimeGap186Kloosterman2Correlation.Family
   based on gfhdhytghd and Google DeepMind formal-papers, Apache-2.0. -/
open Dwork Dwork.Birch Dwork.Birch.Split
noncomputable section
namespace Kl3Mill
open Cut
variable {p d r s : ℕ} [Fact p.Prime] {R : PosReal}

private lemma path_origin (hr : r ≠ 0) (hs : s ≠ 0) (a b : ℂ_[p]) :
    (pathG p r s R a b).map TateDisk.evalZero = conn (r:ℂ_[p]) (s:ℂ_[p]) 0 0 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pathG, conn, TateDisk.evalZero, hr, hs]

private lemma restricted_ode {hR : 1 < R.1} {H : MillNine p r s} {a b : ℂ_[p]}
    (hq : 2 ≤ p^d) (F : GroupedNine d H hR a b) :
    Direct.Compatible hR (p^d) hq (cut6 F.M) (pathG p r s (R.pow (p^d)) a b) :=
  Cut.ode_cut6 r s hR (p^d) hq (millVar _ r a) (millVar _ s b) F.M
    (quotient_zero F.quot) F.ode

private lemma buildFamily (hp : 3 ≤ p) (hd : 1 ≤ d)
    (hrs : (r = 17 ∧ s = 16) ∨ (r = 19 ∧ s = 18))
    (hunit : (r : PadicResField p)^2 * (r+2*(s : PadicResField p)) ≠ 0)
    (hR : 1 < R.1) (hrad : R.pow (p^d) = millB p r)
    (a b : (FqSubfield p d 1)ˣ) {H : MillNine p r s}
    (F : GroupedNine d H hR (Nine.liftU a) (Nine.liftU b)) :
    Nonempty (FamilyQ p d r s R hR a b) := by
  have hq : 2 ≤ p^d := (Fact.out : p.Prime).two_le.trans
    (le_self_pow₀ (Fact.out : p.Prime).one_le (by omega))
  have hg := Cut.grade F
  have he := restricted_ode hq F
  have ht : (R.pow (p^d)).1 = (p:ℝ) ^ (21 * (1 / ((p:ℝ)-1)) / (10*(r:ℝ))) := by
    rw [hrad, millB_val, delta_eq p (by omega)]
    rfl
  have hn : ((p^d : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hss := path_ss hp hd hrs hunit hR ht _ _ (Nine.norm_liftU a) (Nine.norm_liftU b)
    (cut6 F.M) (hg.det_ne_zero hn) he
  obtain ⟨U,V,hu,hv,hL,hU,hV⟩ := path_basis (K := ℂ_[p]) hrs
  have hg' : Graded wt6 ((p^d : ℕ) : ℂ_[p])
      ((rotate U V (cut6 F.M)).map TateDisk.evalZero) := by
    rw [rotate_map]
    exact rotate_grade hg hu hU hV
  let G := pathG p r s (R.pow (p^d)) (Nine.liftU a) (Nine.liftU b)
  refine ⟨{ G := rotate U V G
            M := rotate U V (cut6 F.M)
            hG0 := ?_
            hM0_lower := fun i j hij hw => hg'.zero hij hw
            hM0_diag := hg'.diag
            hode := rotate_ode hv hR (p^d) hq he
            hss := ?_
            htrace := ?_ }⟩
  · have hz : (rotate U V G).map TateDisk.evalZero = L6 := by
      unfold G
      rw [rotate_map, path_origin (r := r) (s := s) (by omega) (by omega), rotate_self, hL]
    exact fun i j => congrFun (congrFun hz i) j
  · rw [rotate_map]
    exact rotate_ss _ hu hv hss
  · intro m hm z
    rw [rotate_trace hu hv]
    exact centered hd a b F m hm z

theorem makeFamilyQ {p d r s : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hd : 1 ≤ d)
    (hrs : (r = 17 ∧ s = 16) ∨ (r = 19 ∧ s = 18))
    (hunit : (r : PadicResField p)^2 * (r+2*(s : PadicResField p)) ≠ 0) :
    ∃ (R : PosReal) (hR : 1 < R.1), Nonempty (∀ a b : (FqSubfield p d 1)ˣ, FamilyQ p d r s R hR a b) := by
  obtain ⟨R,hR,hrad⟩ := group_radius p r d
  let H := buildNine p r s hp hrs (buildSeed p hp)
  have hf (a : (FqSubfield p d 1)ˣ) : Nine.liftU a ^ (p^d) = Nine.liftU a := by
    simpa only [mul_one] using Nine.close_liftU hd le_rfl a
  exact ⟨R,hR,⟨fun a b => Classical.choice (buildFamily hp hd hrs hunit hR hrad a b
    (groupNine hd H hR hrad _ _ (Nine.norm_liftU a) (Nine.norm_liftU b) (hf a) (hf b)))⟩⟩

end Kl3Mill
end
