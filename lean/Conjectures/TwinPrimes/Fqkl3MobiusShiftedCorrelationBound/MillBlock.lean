import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.GroupSpec
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.SixMap

/- Iteration and centering after grouping. Adapted from the verified
   PrimeGap186Kloosterman2Correlation.SixIter based on gfhdhytghd and
   Google DeepMind formal-papers, Apache-2.0. -/
open Dwork Dwork.Birch Dwork.Birch.Split
noncomputable section
namespace Kl3Mill.Cut
variable {p : ℕ} [Fact p.Prime] {R : PosReal} (hR : 1 < R.1) (q : ℕ)
variable {A : Matrix I9 I9 (TateDisk p R)} {Z : Matrix (Fin 3) (Fin 3) ℂ_[p]}

lemma quotient_eval
    (hQ : quotient * A = Z.map (algebraMap ℂ_[p] (TateDisk p R)) * quotient)
    (f : TateDisk p R →ₐ[ℂ_[p]] ℂ_[p]) :
    quotient * A.map f = Z * quotient := by
  have h := congrArg (fun M => Matrix.map M f.toRingHom) hQ
  have hf : (Z.map (algebraMap ℂ_[p] (TateDisk p R))).map f.toRingHom = Z := by
    ext i j
    exact f.commutes (Z i j)
  simp only [Matrix.map_mul, quotient_map, hf] at h
  exact h

lemma quotient_block
    (hQ : quotient * A = Z.map (algebraMap ℂ_[p] (TateDisk p R)) * quotient)
    (r : ℕ) (s : ℂ_[p]) (hs : ‖s‖ ≤ 1) :
    quotient * blockIter hR q A r s hs = Z ^ r * quotient := by
  induction r with
  | zero => rw [blockIter, pow_zero, Matrix.mul_one, Matrix.one_mul]
  | succ r ih =>
    rw [blockIter, ← Matrix.mul_assoc, quotient_eval hQ, Matrix.mul_assoc, ih, pow_succ',
      Matrix.mul_assoc]

lemma cut6_block
    (hQ : quotient * A = Z.map (algebraMap ℂ_[p] (TateDisk p R)) * quotient)
    (r : ℕ) (s : ℂ_[p]) (hs : ‖s‖ ≤ 1) :
    cut6 (blockIter hR q A r s hs) = frobMatIter hR q (cut6 A) r s hs := by
  induction r with
  | zero => rw [blockIter, cut6_one, frobMatIter_zero]
  | succ r ih =>
    rw [blockIter, cut6_mul (quotient_zero (quotient_block hR q hQ r s hs)), ih, frobMatIter_succ]
    exact congrArg (· * _) (cut6_map (TateDisk.eval (s ^ (q ^ r))
      (by rw [norm_pow]; exact (pow_le_one₀ (norm_nonneg _) hs).trans hR.le)).toRingHom A).symm

theorem trace_block
    (hQ : quotient * A = Z.map (algebraMap ℂ_[p] (TateDisk p R)) * quotient)
    (hZ : Graded Fin.val (q : ℂ_[p]) Z) (r : ℕ) (s : ℂ_[p]) (hs : ‖s‖ ≤ 1) :
    Matrix.trace (blockIter hR q A r s hs) =
      Matrix.trace (frobMatIter hR q (cut6 A) r s hs) +
        (1 + (q : ℂ_[p]) ^ r + ((q : ℂ_[p]) ^ r) ^ 2) := by
  rw [trace_split, cut6_block hR q hQ, cut3, quotient_block hR q hQ, Matrix.mul_assoc,
    quotient_lift3, Matrix.mul_one, (hZ.pow r).trace3]


variable {d r s : ℕ} {H : MillNine p r s} {hR : 1 < R.1}

lemma grade {a b : ℂ_[p]} (F : GroupedNine d H hR a b) :
    Graded wt6 ((p^d : ℕ) : ℂ_[p]) ((cut6 F.M).map TateDisk.evalZero) := by
  rw [show (cut6 F.M).map TateDisk.evalZero = cut6 (F.M.map TateDisk.evalZero)
    from cut6_map TateDisk.evalZero.toRingHom F.M]
  exact F.grade.cut6_grade

lemma centered (hd : 1 ≤ d) (a b : (FqSubfield p d 1)ˣ)
    (F : GroupedNine d H hR (teichLift p (a : FqSubfield p d 1).1)
      (teichLift p (b : FqSubfield p d 1).1))
    (m : ℕ) (hm : 1 ≤ m) (z : (FqSubfield p d m)ˣ) :
    Matrix.trace (frobMatIter hR (p^d) (cut6 F.M) m (teichLift p (z : FqSubfield p d m).1)
      (norm_teichLift_le_one _)) = -centerAt p d r s m a b z (dworkTheta p 1) dworkTheta_one_pow_p := by
  have hz : Graded Fin.val ((p^d : ℕ) : ℂ_[p]) (H.Z ^ d) := by
    rw [Nat.cast_pow]
    exact H.gradeZ.pow d
  have ht := trace_block hR (p^d) F.quot hz m (teichLift p (z : FqSubfield p d m).1)
    (norm_teichLift_le_one _)
  rw [F.iter, H.trace hd hm a b z] at ht
  rw [centerAt, Dwork.Birch.C, card_fqSubfield p d m hd hm, pow_mul p d m, Nat.cast_pow]
  rw [eq_sub_of_add_eq ht.symm]
  ring

end Kl3Mill.Cut
end
