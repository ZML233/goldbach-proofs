import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.FrobeniusDescent

/- Iterated Frobenius on the overconvergent and formal fraction fields.
The p-step constructions are from the approved PrimeGap186Kloosterman2Correlation.OverFrob
and Deligne1977HyperKloostermanKl3PrimeBound.FrobeniusDescent (Google DeepMind
formal-papers, Apache-2.0). -/
noncomputable section
namespace Kl3Mill
open Dwork

def iterAlg {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (f : A →ₐ[K] A) : ℕ → A →ₐ[K] A
  | 0 => AlgHom.id K A
  | n+1 => f.comp (iterAlg f n)

variable (p : ℕ) [Fact p.Prime]

def frobFormalQ (d : ℕ) : FormalField p →ₐ[ℂ_[p]] FormalField p := iterAlg (frobFormal p) d

lemma frobFormalQ_zero (x : FormalField p) : frobFormalQ p 0 x = x := rfl
lemma frobFormalQ_succ (d : ℕ) (x : FormalField p) :
    frobFormalQ p (d+1) x = frobFormal p (frobFormalQ p d x) := rfl
lemma frobFormalQ_algebraMap (d : ℕ) (f : PowerSeries ℂ_[p]) :
    frobFormalQ p d (algebraMap (PowerSeries ℂ_[p]) (FormalField p) f) =
      algebraMap (PowerSeries ℂ_[p]) (FormalField p) (iterAlg (frobPS p) d f) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [frobFormalQ_succ, ih, frobFormal_algebraMap]
    rfl

lemma coeff_iter_frobPS (d : ℕ) (f : PowerSeries ℂ_[p]) (k : ℕ) :
    PowerSeries.coeff k (iterAlg (frobPS p) d f) =
      if p^d ∣ k then PowerSeries.coeff (k / p^d) f else 0 := by
  induction d generalizing k with
  | zero => simp [iterAlg]
  | succ d ih =>
    change PowerSeries.coeff k (frobPS p (iterAlg (frobPS p) d f)) = _
    rw [coeff_frobPS]
    by_cases h : p ∣ k
    · rw [if_pos h, ih]
      have heq : p^d ∣ k/p ↔ p^(d+1) ∣ k := by
        rw [Nat.dvd_div_iff_mul_dvd h, pow_succ']
      by_cases h' : p^(d+1) ∣ k
      · rw [if_pos (heq.mpr h'), if_pos h', Nat.div_div_eq_div_mul, pow_succ']
      · rw [if_neg (fun h'' => h' (heq.mp h'')), if_neg h']
    · rw [if_neg h, if_neg]
      exact fun h' => h (dvd_trans (dvd_mul_right p (p^d)) (pow_succ' p d ▸ h'))

lemma descend_frobQ_of_tateDisk_frac (d : ℕ) {ρ : PosReal} {x : FormalField p}
    (hx : frobFormalQ p d x ∈ Set.range (tateFracToFormal p ρ)) :
    x ∈ Set.range (tateFracToFormal p (ρ.pow (p^d))) := by
  induction d generalizing ρ with
  | zero =>
    have he : ρ.pow (p^0) = ρ := Subtype.ext (by simp)
    rwa [he, frobFormalQ_zero] at *
  | succ d ih =>
    rw [frobFormalQ_succ] at hx
    have h := ih (descend_frob_of_tateDisk_frac hx)
    have he : (ρ.pow p).pow (p^d) = ρ.pow (p^(d+1)) := by
      apply Subtype.ext
      simp only [PosReal.pow_val, ← pow_mul, pow_succ']
    rwa [he] at h

end Kl3Mill
