import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.QPower
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.QTrace
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.QEuler
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.QZeta
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.QGrowth
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.BirchRoots

/- Adapted for prime-power fields from PrimeGap186Kloosterman2Correlation
   (BirchMomentBound, BirchUpper, BirchRoots), based on gfhdhytghd's
   FriedlanderIwaniec1985Tau3Ap58over115 at f4c721348ad9eaa771f94ca31ca511989fca50c4.
   The underlying Dwork theory is from yanshaokai's verified Kl3 formalization
   at 63445203fd0c05cb0e0198d20674c852ec5d0b94. Portions derive from
   Google DeepMind formal-papers, Apache-2.0.
   https://github.com/google-deepmind/formal-papers/tree/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/
open Dwork Dwork.Birch
noncomputable section
namespace Kl3Mill.Moments

variable {p d r s : ℕ} [Fact p.Prime] {R : PosReal} {hR : 1 < R.1}

/-- At the parameter 1 the iterated Frobenius traces are ordinary power traces. -/
lemma power_trace {a b : (FqSubfield p d 1)ˣ} (H : FamilyQ p d r s R hR a b) (m : ℕ) (hm : 1 ≤ m) :
    Matrix.trace ((H.M.map (TateDisk.eval (1 : ℂ_[p])
      ((norm_one (α := ℂ_[p])).le.trans hR.le))) ^ m) =
      -centerAt p d r s m a b 1 (dworkTheta p 1) dworkTheta_one_pow_p := by
  have h0 : ‖(1 : ℂ_[p])‖ ≤ 1 := norm_one.le
  have hpow : ∀ m : ℕ, frobMatIter hR (p^d) H.M m 1 h0 =
      (H.M.map (TateDisk.eval (1 : ℂ_[p]) (h0.trans hR.le))) ^ m := by
    intro m
    induction m with
    | zero => rw [frobMatIter_zero, pow_zero]
    | succ m ih =>
      rw [frobMatIter_succ, ih, pow_succ']
      simp only [one_pow]
  have htrace := H.htrace m hm 1
  change Matrix.trace (frobMatIter hR (p^d) H.M m (teichLift p 1) _) = _ at htrace
  have hzpow (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) (h : z = 1) :
      frobMatIter hR (p^d) H.M m z hz =
      (H.M.map (TateDisk.eval (1 : ℂ_[p]) (h0.trans hR.le))) ^ m := by
    subst z
    exact hpow m
  exact (congrArg Matrix.trace
    (hzpow (teichLift p 1) (norm_teichLift_le_one _) teichLift_one)).symm.trans htrace

theorem complex_roots
    {n : ℕ} (r s : ℕ) (a b : (FqSubfield p d 1)ˣ)
    {ω_p : ℂ_[p]} (hω_p : ω_p ^ p = 1) (hω_p1 : ω_p ≠ 1)
    {ω_c : ℂ} (hω_c : ω_c ^ p = 1) (hω_c1 : ω_c ≠ 1)
    (M₀ : Matrix (Fin n) (Fin n) ℂ_[p])
    (htrace : ∀ m : ℕ, 1 ≤ m →
      Matrix.trace (M₀ ^ m) = - centerAt p d r s m a b 1 ω_p hω_p) :
    ∃ α : Fin n → ℂ, ∀ m : ℕ, 1 ≤ m →
      ∑ i : Fin n, (α i) ^ m = - centerAt p d r s m a b 1 ω_c hω_c := by
  refine cyclotomic_matrix_trace
    (fun {_} _ m ω hω => - centerAt p d r s m a b 1 ω hω) ?_
    hω_p hω_p1 hω_c hω_c1 M₀ htrace
  intro K F _ _ ι ζ hζ ω hω hιω m
  have hchar : ι.toMonoidHom.compAddChar (canonicalAddChar p d m ζ hζ) =
      canonicalAddChar p d m ω hω := by ext x; simp [canonicalAddChar_apply, hιω]
  simp only [centerAt, C, B, map_neg, map_add, map_one, map_natCast, map_pow, map_sum,
    map_mul, RingHom.map_hyperKloostermanSum, hchar, canonicalAddChar_apply, hιω]

theorem moment_bound (hd : 1 ≤ d) (a b : (FqSubfield p d 1)ˣ) (k : ℕ) (hk : 1 ≤ k)
    (H : ∀ a b : (FqSubfield p d 1)ˣ, FamilyQ p d r s R hR a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ, ∀ m : ℕ, 1 ≤ m →
      (momentQ p d r s a b k m : ℝ) ≤
        C * ((m + 1 : ℝ) ^ (e + 1)) * (((p^d : ℕ) : ℝ) ^ (5 * k + 1)) ^ m := by
  let N := 6 ^ (2 * k)
  let e : (Fin (2 * k) → Fin 6) ≃ Fin N := Fintype.equivFinOfCardEq (by simp [N])
  let E := Fintype.equivFin (Fin N × (ZMod p)ˣ)
  let M := fun c : (ZMod p)ˣ => powerM e (H (twist c a) (twist c b))
  let G := fun c : (ZMod p)ˣ => powerG e (H (twist c a) (twist c b))
  have hq := two_le_prime_pow p hd
  have hc := Direct.compatible_blocks E hR (p^d) hq M G (fun c =>
    compatible_power e hd (H (twist c a) (twist c b)))
  have hpure := Direct.pure_blocks E hR (p^d) hq (((p^d : ℕ) : ℂ_[p]) ^ (5*k)) M G
    (fun c => pure_power e hd hk (H (twist c a) (twist c b)))
  let B : ℝ := ((p^d : ℕ) : ℝ) ^ (2 + 14 * k)
  have hB : 1 ≤ B := one_le_pow₀ (by exact_mod_cast (show 1 ≤ p^d by omega))
  have hA (m : ℕ) : (momentQ p d r s a b k m : ℝ) ≤ B ^ m := by
    simpa [B] using (Int.cast_le (R := ℝ)).mpr (moment_le p d r s hd a b k m)
  obtain ⟨D,F,h0,hder,heq,habs,hle⟩ := zeta_data (momentQ p d r s a b k)
    (moment_nonneg p d r s a b k) B hB hA (euler_approx p d r s hd a b k)
  exact growth (p^d) hq (5*k) hR (Direct.blocks E M) (Direct.blocks E G) hc hpure
    (momentQ p d r s a b k) D F (fun _ hm _ hζ => trace_sum e hd a b H E hm hζ)
    h0 hder heq ⟨B, hB, habs⟩ hle (moment_nonneg p d r s a b k)

end Kl3Mill.Moments

namespace Kl3Mill
open Moments

theorem centeredQ {p d r s : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    {R : PosReal} (hR : 1 < R.1)
    (fam : ∀ a b : (FqSubfield p d 1)ˣ, FamilyQ p d r s R hR a b)
    (a b : (FqSubfield p d 1)ˣ) :
    ‖centerAt p d r s 1 a b 1 (expTwoPiI p) (expTwoPiI_pow (Fact.out : p.Prime).ne_zero)‖ ≤
      6 * ((p^d : ℕ) : ℝ) ^ (5/2 : ℝ) := by
  have hp : p.Prime := Fact.out
  have hp' : (0 : ℝ) < ((p^d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos hp.pos)
  obtain ⟨α, hα⟩ := complex_roots r s a b
    (dworkTheta_one_pow_p (p := p)) (dworkTheta_one_ne_one (p := p))
    (expTwoPiI_pow hp.ne_zero) (expTwoPiI_ne_one hp.one_lt) _ (power_trace (fam a b))

  have h := hα 1 le_rfl
  simp only [pow_one] at h
  rw [← norm_neg, ← h]
  have hsum : ‖∑ i, α i‖ ≤ ((6 : ℕ) : ℝ) * ((p^d : ℕ) : ℝ) ^ (5/2 : ℝ) := by
    apply first_sum α hp'
    intro k hk
    obtain ⟨C, hC, e, hM⟩ := Moments.moment_bound hd a b k hk fam
    refine ⟨C, hC, e+1, fun m hm => ?_⟩
    rw [hα m hm, norm_neg]
    exact (norm_centerAt_pow (r := r) (s := s) (a := a) (b := b) (k := k)
      (expTwoPiI_pow hp.ne_zero) (expTwoPiI_ne_one hp.one_lt) hm 1).trans (hM m hm)
  simpa only [Nat.cast_ofNat] using hsum

end Kl3Mill
end
