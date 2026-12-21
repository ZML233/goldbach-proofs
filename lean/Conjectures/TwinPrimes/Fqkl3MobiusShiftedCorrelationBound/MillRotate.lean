import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillCut

/- Constant conjugation of the six-dimensional system. Uses the graded
   matrix calculus of PrimeGap186Kloosterman2Correlation.SixGrade, based
   on gfhdhytghd and Google DeepMind formal-papers, Apache-2.0. -/
open Dwork Dwork.Birch Dwork.Birch.Split
noncomputable section
namespace Kl3Mill.Cut
abbrev M6 (S : Type*) := Matrix (Fin 6) (Fin 6) S

section Algebra
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
variable (U V : M6 K)

def rotate (M : M6 A) : M6 A :=
  U.map (algebraMap K A) * M * V.map (algebraMap K A)

lemma rotate_map (f : A →ₐ[K] B) (M : M6 A) :
    (rotate U V M).map f = rotate U V (M.map f) := by
  have hn (X : M6 K) :
      (X.map (algebraMap K A)).map f = X.map (algebraMap K B) := Matrix.ext fun i j => f.commutes _
  rw [rotate, Matrix.map_mul, Matrix.map_mul, hn, hn, rotate]

lemma rotate_self (M : M6 K) : rotate U V M = U * M * V := by
  have hn (X : M6 K) : X.map (algebraMap K K) = X := rfl
  rw [rotate, hn, hn]

variable {U V}
lemma rotate_mul (hv : V * U = 1) (M N : M6 A) :
    rotate U V (M * N) = rotate U V M * rotate U V N := by
  have he : V.map (algebraMap K A) * U.map (algebraMap K A) = 1 := by
    rw [← Matrix.map_mul, hv, Matrix.map_one _ (map_zero _) (map_one _)]
  simp only [rotate, mul_assoc]
  rw [← mul_assoc (V.map _) (U.map _), he, one_mul]

lemma rotate_one (hu : U * V = 1) : rotate U V (1 : M6 A) = 1 := by
  rw [rotate, mul_one, ← Matrix.map_mul, hu, Matrix.map_one _ (map_zero _) (map_one _)]

lemma rotate_grade {t : K} {M : M6 K} (hM : Graded wt6 t M) (hu : U * V = 1)
    (hU : ∀ i j, wt6 i ≠ wt6 j → U i j = 0)
    (hV : ∀ i j, wt6 i ≠ wt6 j → V i j = 0) :
    Graded wt6 t (rotate U V M) := by
  rw [rotate_self]
  exact hM.cut U V hu (fun i j h => Classical.byContradiction fun he => h (hU i j he))
    (fun i j h => Classical.byContradiction fun he => h (hV i j he))
end Algebra

variable {p : ℕ} [Fact p.Prime] {R : PosReal} {U V : M6 ℂ_[p]}

private lemma D_mul (X Y : M6 (TateDisk p R)) :
    (X * Y).map TateDisk.D = X.map TateDisk.D * Y + X * Y.map TateDisk.D := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, TateDisk.D_mul, Matrix.add_apply,
    Finset.sum_add_distrib]

lemma D_rotate (M : M6 (TateDisk p R)) :
    (rotate U V M).map TateDisk.D = rotate U V (M.map TateDisk.D) := by
  have hc (X : M6 ℂ_[p]) : (X.map (algebraMap ℂ_[p] (TateDisk p R))).map TateDisk.D = 0 :=
    Matrix.ext fun _ _ => TateDisk.D_algebraMap _
  rw [rotate, D_mul, D_mul, hc, hc, zero_mul, zero_add, mul_zero, add_zero, rotate]

lemma rotate_ode (hv : V * U = 1) (hR : 1 < R.1) (q : ℕ) (hq : 2 ≤ q)
    {M : M6 (TateDisk p R)} {G : M6 (TateDisk p (R.pow q))}
    (h : Direct.Compatible hR q hq M G) :
    Direct.Compatible hR q hq (rotate U V M) (rotate U V G) := by
  let f := TateDisk.frob (p := p) (r := R) q (by omega)
  let g := TateDisk.restrict (p := p) (PosReal.le_pow hR.le (show 1 ≤ q by omega))
  have he : M.map TateDisk.D + (q : ℂ_[p]) • (G.map f * M) = M * G.map g :=
    Matrix.ext fun i j => h i j
  have ha (X Y : M6 (TateDisk p R)) : rotate U V (X + (q : ℂ_[p]) • Y) =
      rotate U V X + (q : ℂ_[p]) • rotate U V Y := by
    simp only [rotate, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have ht := congrArg (rotate U V) he
  rw [ha, ← D_rotate, rotate_mul hv, rotate_mul hv, ← rotate_map, ← rotate_map] at ht
  exact fun i j => congrFun (congrFun ht i) j

lemma rotate_iter (hu : U * V = 1) (hv : V * U = 1) (hR : 1 < R.1) (q : ℕ)
    (M : M6 (TateDisk p R)) (m : ℕ) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    frobMatIter hR q (rotate U V M) m z hz = rotate U V (frobMatIter hR q M m z hz) := by
  induction m with
  | zero => rw [frobMatIter_zero, frobMatIter_zero, rotate_one hu]
  | succ m ih => rw [frobMatIter_succ, frobMatIter_succ, rotate_map, ih, rotate_mul hv]

lemma rotate_trace (hu : U * V = 1) (hv : V * U = 1) (hR : 1 < R.1) (q : ℕ)
    (M : M6 (TateDisk p R)) (m : ℕ) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    Matrix.trace (frobMatIter hR q (rotate U V M) m z hz) = Matrix.trace (frobMatIter hR q M m z hz) := by
  rw [rotate_iter hu hv, rotate_self, Matrix.trace_mul_comm, ← mul_assoc, hv, one_mul]

end Kl3Mill.Cut
end
