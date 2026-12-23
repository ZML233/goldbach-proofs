import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.LongWindow
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.Gram01

/- SPDX-License-Identifier: Apache-2.0
   The pair and averaged energy inequalities are adapted from
   xiao-qiu-qiu, OddtwinSignedSieveProducts/Cusp.lean, commit
   17e32bd8b4538ac3c0867bbf017eb38c4cfea56f. Keep the common multiplier
   J independent of the two primes and allow the longer first frequency. -/
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final Conjectures.Goldbach.DswProp26Analytic
open Filter FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp

noncomputable section
namespace FruitG1.Long
variable {F : Type} [Field F] [Fintype F] {n z Y H b k r s c V B d f K : ℕ}
    {u v e : ℝ} {h W : F[X]} {ψ : AddChar F ℂ}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 9300 in
lemma pair_sum (hl : LeftGain.LeftBound ψ n e) (hr : RightBound ψ n e)
    (hz : z ≤ n) (ht : 0 < H) (hhz : H < z) (hb : b < z) (hw : 3*b ≤ 2*z+H) (htame : b ≤ 2*(z-H))
    (hrs : r+s < b) (hsk : s ≤ k) (hk : k < z)
    (hf : f+2*r+1 = z+H+(b-s)) (hh : h ≠ 0) (hd : h.natDegree+K = n+1)
    (heq : k-s+1+K+f+h.natDegree = 2*d)
    (J : M F r → F[X])
    (L : M F z × M F z → M F r → F[X])
    (hL : ∀ p D, L p D = p.1.val*p.2.val*J D)
    (hs : ∀ p ∈ modPairs z h, ∀ D, (L p D).Monic ∧
      p.1.val*p.2.val ∣ L p D ∧ IsCoprime (L p D) h) :
    ‖∑ p ∈ modPairs z h, ∑ D : M F r,
      pairing ψ (L p D) h d (k-s) (weight ψ p.1.val p.2.val D.val H (b-s) f)‖^2 ≤
      (Fintype.card F:ℝ)^(2*z+r) *
        ((Fintype.card F:ℝ)^((n:ℝ)+1+max 0 (((n:ℝ)+1+3*k)/2-2*z)+2*e) *
        (Fintype.card F:ℝ)^(((2*z+f+2*H+(b-s)-r+(b-s-2*(z-H)):ℕ):ℝ)+100*e)) := by
  let R := (Fintype.card F:ℝ)^((n:ℝ)+1+max 0 (((n:ℝ)+1+3*k)/2-2*z)+2*e)
  have hq : 1 < (Fintype.card F:ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hu (p : M F z × M F z) (hp : p ∈ modPairs z h) (D : M F r) :
      ‖rightGram ψ (L p D) h (k-s) K‖ ≤ R := by
    obtain ⟨hm,hdv,hc⟩ := hs p hp D
    have hdeg := natDegree_le_of_dvd hdv hm.ne_zero
    rw [p.1.2.1.natDegree_mul p.2.2.1,p.1.2.2,p.2.2.2] at hdeg
    refine (hr _ _ _ _ hm hh hc hd (by omega) (by omega)).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    refine add_le_add (add_le_add le_rfl ?_) le_rfl
    apply max_le_max le_rfl
    rw [Nat.cast_sub hsk]
    have h₂ : (z:ℝ)+z ≤ (L p D).natDegree := by exact_mod_cast hdeg
    linarith only [h₂,Nat.cast_nonneg s (α := ℝ)]
  have hv := hl (b := b-s) (r := r) (f := f) hz ht hhz (by omega)
    (by omega) hf (Or.inr ⟨by omega,by omega⟩) h J
  have hv' : (∑ a ∈ modPairs z h, ∑ D : M F r, ‖leftGram (L a D)
      (weight ψ a.1.val a.2.val D.val H (b-s) f)‖) ≤
      (Fintype.card F:ℝ)^(((2*z+f+2*H+(b-s)-r+(b-s-2*(z-H)):ℕ):ℝ)+100*e) := by
    simp_rw [hL]
    exact hv
  apply (cauchy_two _ _ _
    (fun p D => ‖leftGram (L p D) (weight ψ p.1.val p.2.val D.val H (b-s) f)‖)
    (K := R) (fun p hp D _ =>
      (paired_bound ψ (hs p hp D).1 hh (hs p hp D).2.2 heq _).trans
        (mul_le_mul_of_nonneg_right (hu p hp D) (norm_nonneg _)))).trans
  have hn : 0 ≤ R := by unfold R; positivity
  refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hv' hn) (by positivity) (by positivity)
  rw [card_univ,card_M,Nat.cast_pow,pow_add]
  exact mul_le_mul_of_nonneg_right (modPairs_card z h) (by positivity)

omit [Fintype F] in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 9300 in
lemma cut_lengths (hlen : Long.Lengths n z Y H V W.natDegree b k)
    (hrs : r+s < b) (hsk : s ≤ k) (hd : h.natDegree ≤ n) :
    ∃ d f K : ℕ, d+(r+s) = 2*z+W.natDegree+Y ∧ f+2*r+1 = z+H+(b-s) ∧
      h.natDegree+K = n+1 ∧ k-s+1+K+f+h.natDegree = 2*d := by
  obtain ⟨_,_,_,_,_,_,hj,_,_,_,hb,_,ha⟩ := hlen
  refine ⟨2*z+W.natDegree+Y-(r+s),z+H+(b-s)-(2*r+1),n+1-h.natDegree,?_⟩
  omega


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 9300 in
lemma averaged_energy (hψ : ψ ≠ 1) (hw : W.Monic) (hh : h ≠ 0)
    (hl : Long.Lengths n z Y H V W.natDegree b k) :
    (Fintype.card F:ℝ)^k * energy ψ z Y H V W h ≤
      (Fintype.card F:ℝ)^k * (((monicDivisors h).card:ℝ) *
        (Fintype.card F:ℝ)^(z+Y+(V+(k+1))+H)) +
      ((Fintype.card F:ℝ)^b)⁻¹ *
        ((Fintype.card F:ℝ)^k * ‖central ψ z Y H W h‖ + ‖mainTerm ψ z Y H b k W h‖) := by
  have hd := hl.dual
  have hv := hl.low
  have hs := sum_le_sum (s := univ) (fun C (_ : C ∈ (univ : Finset (M F k))) =>
    CommonEnergy.energy_bound (v := V) (Y := Y) (g := k+1) (b := b) hw hh hψ hl.pos hl.short
      (by omega) hl.mult (by omega) (by omega) C)
  rw [sum_add_distrib,sum_const,sum_const,card_univ,card_M,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_pow,← mul_sum,← Complex.re_sum,average_off hψ hw] at hs
  apply hs.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Complex.re_le_norm _).trans
  apply (norm_add_le _ _).trans_eq
  rw [norm_mul,norm_pow,Complex.norm_natCast]



end FruitG1.Long
end
