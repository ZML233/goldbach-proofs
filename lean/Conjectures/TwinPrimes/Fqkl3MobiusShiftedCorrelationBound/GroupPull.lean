import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.GroupRadius

/- Pull back and restrict simultaneously on the common disk. The evaluation
   proof follows DiskFrobenius.eval_frob from the verified Deligne1977 modules
   based on Google DeepMind formal-papers under Apache-2.0. -/
open Dwork
noncomputable section
namespace Kl3Mill.Group
variable {p : ℕ} [Fact p.Prime] {R S T : PosReal} {k l : ℕ}

def pull (k : ℕ) (hk : 0 < k) (h : (R.pow k).1 ≤ S.1) :
    TateDisk p S →ₐ[ℂ_[p]] TateDisk p R :=
  (TateDisk.frob k hk).comp (TateDisk.restrict h)

lemma coeff_pull (hk : 0 < k) (h : (R.pow k).1 ≤ S.1) (f : TateDisk p S) (j : ℕ) :
    (pull k hk h f).coeff j = if k ∣ j then f.coeff (j/k) else 0 := rfl

lemma zero_pull (hk : 0 < k) (h : (R.pow k).1 ≤ S.1) (f : TateDisk p S) :
    TateDisk.evalZero (pull k hk h f) = TateDisk.evalZero f := by
  simp [coeff_pull]

lemma D_pull (hk : 0 < k) (h : (R.pow k).1 ≤ S.1) (f : TateDisk p S) :
    TateDisk.D (pull k hk h f) = (k : ℂ_[p]) • pull k hk h (TateDisk.D f) := by
  refine TateDisk.ext fun j => ?_
  simp only [TateDisk.coeff_D, TateDisk.coeff_smul, coeff_pull]
  split_ifs with hj
  · rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hj]
  · simp

lemma one_pull (h : (R.pow 1).1 ≤ S.1) (hr : R.1 ≤ S.1) (f : TateDisk p S) :
    pull 1 (by decide) h f = TateDisk.restrict hr f := by
  refine TateDisk.ext fun j => ?_
  simp [coeff_pull]

lemma pull_restrict (hk : 0 < k) (h : (R.pow k).1 ≤ S.1)
    (hst : S.1 ≤ T.1) (hst' : (R.pow k).1 ≤ T.1) (f : TateDisk p T) :
    pull k hk h (TateDisk.restrict hst f) = pull k hk hst' f := by
  refine TateDisk.ext fun j => ?_
  simp only [coeff_pull,TateDisk.coeff_restrict]

lemma pull_frob (hk : 0 < k) (hl : 0 < l) (h : (R.pow k).1 ≤ S.1)
    {m : ℕ} (hm : 0 < m) (he : m = k*l) (ht : (R.pow m).1 ≤ (S.pow l).1)
    (f : TateDisk p (S.pow l)) :
    pull k hk h (TateDisk.frob l hl f) = pull m hm ht f := by
  subst m
  refine TateDisk.ext fun j => ?_
  rw [coeff_pull, coeff_pull]
  by_cases hd : k ∣ j
  · obtain ⟨x,rfl⟩ := hd
    rw [ite_eq_left (dvd_mul_right k x), Nat.mul_div_cancel_left _ hk, TateDisk.coeff_frob]
    simp only [Nat.mul_dvd_mul_iff_left hk, Nat.mul_div_mul_left _ _ hk]
  · rw [ite_eq_right hd, ite_eq_right (fun hkl => hd (dvd_trans (dvd_mul_right k l) hkl))]

lemma pull_top (hk : 0 < k) (h : (R.pow k).1 ≤ (R.pow k).1) (f : TateDisk p (R.pow k)) :
    pull k hk h f = TateDisk.frob k hk f := by
  exact TateDisk.ext fun _ => rfl

lemma eval_pull (hk : 0 < k) (h : (R.pow k).1 ≤ S.1)
    (z : ℂ_[p]) (hz : ‖z‖ ≤ R.1) (hz' : ‖z^k‖ ≤ S.1) (f : TateDisk p S) :
    TateDisk.eval z hz (pull k hk h f) = TateDisk.eval (z^k) hz' f := by
  change ∑' j : ℕ, (pull k hk h f).coeff j * z ^ j = ∑' m : ℕ, f.coeff m * (z ^ k) ^ m
  have hinj : Function.Injective (fun m : ℕ => k * m) := fun _ _ e => Nat.eq_of_mul_eq_mul_left hk e
  rw [← hinj.tsum_eq (f := fun j : ℕ => (pull k hk h f).coeff j * z ^ j)]
  · refine tsum_congr fun m => ?_
    rw [coeff_pull, ite_eq_left (dvd_mul_right k m), Nat.mul_div_cancel_left m hk, pow_mul]
  · intro n hn
    by_cases hd : k ∣ n
    · obtain ⟨m, rfl⟩ := hd; exact ⟨m, rfl⟩
    · simp [coeff_pull, hd] at hn

end Kl3Mill.Group
end
