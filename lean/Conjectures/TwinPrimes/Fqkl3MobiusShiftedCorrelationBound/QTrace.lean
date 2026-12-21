import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.QMoment
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.DirectFrob
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.TwoChainPurity

/- Adapted for prime-power fields from PrimeGap186Kloosterman2Correlation
   (DirectTrace), based on gfhdhytghd's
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

open scoped BigOperators Matrix

variable {p : ℕ} [Fact p.Prime]

private lemma iter_tensor_reindex {N n M q : ℕ} {R : PosReal} (hR : 1 < R.1)
    (eIdx : (Fin M → Fin n) ≃ Fin N)
    (A : Fin M → Matrix (Fin n) (Fin n) (TateDisk p R)) (r : ℕ) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    frobMatIter hR q ((tensorMatrixProd A).reindex eIdx eIdx) r z hz =
      (tensorMatrixProd (fun i => frobMatIter hR q (A i) r z hz)).reindex eIdx eIdx := by
  induction r with
  | zero =>
    simp only [frobMatIter_zero, tensorMatrixProd_one]
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  | succ r ih =>
    rw [frobMatIter_succ, ih]
    simp_rw [frobMatIter_succ]
    have hreidx_mul : ∀ X Y : Matrix (Fin M → Fin n) (Fin M → Fin n) ℂ_[p],
        (X * Y).reindex eIdx eIdx = X.reindex eIdx eIdx * Y.reindex eIdx eIdx := fun X Y => by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      exact (Equiv.sum_comp eIdx.symm (fun k => X (eIdx.symm i) k * Y k (eIdx.symm j))).symm
    rw [← tensorMatrixProd_mul, hreidx_mul]
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      tensorMatrixProd_apply, map_prod]

private lemma reindex_teich {d m N : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {R : PosReal} (hR : 1 < R.1)
    (A : Matrix (Fin N) (Fin N) (TateDisk p R))
    {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ ((p^d)^m - 1)) :
    (∑ z : (FqSubfield p d m)ˣ, Matrix.trace (frobMatIter hR (p^d) A m
       (teichLift p (z : FqSubfield p d m).1) (norm_teichLift_le_one _))) =
    ∑ t : Fin ((p^d)^m - 1), Matrix.trace
      (frobMatIter hR (p^d) A m (ζ ^ t.1)
          (norm_pow_le_one_of_isPrimitiveRoot
            (one_le_pow_sub_one (two_le_prime_pow p hd) hm) hζ t.1)) := by
  have hz : IsPrimitiveRoot ζ (p ^ (d*m) - 1) := by rwa [pow_mul]
  obtain ⟨eU, heU⟩ := exists_teichLift_units_equiv hd hm hz
  let eFin : (FqSubfield p d m)ˣ ≃ Fin ((p^d)^m - 1) := eU.trans (finCongr (by rw [pow_mul]))
  have heFin (z : (FqSubfield p d m)ˣ) :
      ζ ^ (eFin z).1 = teichLift p (z : FqSubfield p d m).1 := by
    simp only [eFin, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    exact (heU z).symm
  rw [← eFin.sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 2
  exact (heFin z).symm

variable {d r s k N : ℕ} {R : PosReal} {hR : 1 < R.1}
    (e : (Fin (2 * k) → Fin 6) ≃ Fin N)

def powerM {a b : (FqSubfield p d 1)ˣ} (H : FamilyQ p d r s R hR a b) :
    Matrix (Fin N) (Fin N) (TateDisk p R) :=
  (tensorMatrixProd (fun _ : Fin (2 * k) => H.M)).reindex e e

def powerG {a b : (FqSubfield p d 1)ˣ} (H : FamilyQ p d r s R hR a b) :
    Matrix (Fin N) (Fin N) (TateDisk p (R.pow (p^d))) :=
  (tensorMatrixSum (fun _ : Fin (2 * k) => H.G)).reindex e e

theorem compatible_power (hd : 1 ≤ d) {a b : (FqSubfield p d 1)ˣ}
    (H : FamilyQ p d r s R hR a b) :
    Direct.Compatible hR (p^d) (two_le_prime_pow p hd) (powerM e H) (powerG e H) :=
  tensorMatrixProd_reindex_ode (p^d) (two_le_prime_pow p hd) R hR e
    (fun _ => H.G) (fun _ => H.M) (fun _ => H.hode)

theorem pure_power (hd : 1 ≤ d) (hk : 1 ≤ k) {a b : (FqSubfield p d 1)ˣ}
    (H : FamilyQ p d r s R hR a b) :
    Direct.PureAt hR (p^d) (two_le_prime_pow p hd) (((p^d : ℕ) : ℂ_[p]) ^ (5*k))
      (powerM e H) (powerG e H) := by
  intro v hv hD μ hμ
  exact Dwork.Birch.eigenvalue_eq_of_dwork_tensor_frob hk (p^d) (two_le_prime_pow p hd)
    R hR e (fun _ => H.G) (fun _ => H.M) (fun _ => H.hG0)
    (fun _ => H.hM0_lower) (fun _ => H.hM0_diag) (fun _ => H.hode) (fun _ => H.hss)
    v hv hD hμ

theorem trace_power {a b : (FqSubfield p d 1)ˣ} (H : FamilyQ p d r s R hR a b)
    {m : ℕ} (hm : 1 ≤ m) (z : (FqSubfield p d m)ˣ) :
    Matrix.trace (frobMatIter hR (p^d) (powerM e H) m (teichLift p (z : FqSubfield p d m).1)
      (norm_teichLift_le_one _)) =
      centerAt p d r s m a b z (dworkTheta p 1) dworkTheta_one_pow_p ^ (2 * k) := by
  have ht : ∀ X : Matrix (Fin (2*k) → Fin 6) (Fin (2*k) → Fin 6) ℂ_[p],
      Matrix.trace (X.reindex e e) = Matrix.trace X :=
    fun X => e.symm.sum_comp (fun u => X u u)
  unfold powerM
  rw [iter_tensor_reindex, ht, trace_tensorMatrixProd]
  simp only [H.htrace m hm z, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [pow_mul, pow_mul, neg_sq]

theorem trace_sum (hd : 1 ≤ d) (a b : (FqSubfield p d 1)ˣ)
    (H : ∀ a b : (FqSubfield p d 1)ˣ, FamilyQ p d r s R hR a b)
    {L : ℕ} (E : Fin N × (ZMod p)ˣ ≃ Fin L)
    {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ ((p^d)^m - 1)) :
    (momentQ p d r s a b k m : ℂ_[p]) = ∑ t : Fin ((p^d)^m - 1), Matrix.trace
      (frobMatIter hR (p^d)
        (Direct.blocks E (fun c => powerM e (H (twist c a) (twist c b)))) m (ζ ^ t.1)
          (norm_pow_le_one_of_isPrimitiveRoot
            (one_le_pow_sub_one (two_le_prime_pow p hd) hm) hζ t.1)) := by
  rw [← reindex_teich hd hm hR _ hζ,
    ← sum_centerAt_pow (ω := dworkTheta p 1) dworkTheta_one_pow_p
      dworkTheta_one_ne_one hm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Direct.iter_blocks, Direct.trace_blocks]
  exact Finset.sum_congr rfl fun c _ => (trace_power e (H (twist c a) (twist c b)) hm z).symm

end Kl3Mill.Moments
end
