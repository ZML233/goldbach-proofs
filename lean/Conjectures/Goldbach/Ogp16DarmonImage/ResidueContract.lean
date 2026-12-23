import Conjectures.Goldbach.Ogp16DarmonImage.ResidueDual
import Conjectures.Goldbach.Ogp16DarmonImage.ResidueFiber

noncomputable section
namespace Large
open Matrix NumberField Module

variable {κ : Type} [Fintype κ] [DecidableEq κ]
    {L : Type} [Field L] {j : Matrix κ κ ℝ}
    {R : Subring (RingOfIntegers L)}
    {k : Type} [Field k] {p : ℕ}

namespace Residual

variable {ι : Type} [Fintype ι] [Fact p.Prime] [Algebra (ZMod p) k]
    {B : Basis ι ℤ (RingOfIntegers L)} {D : ι → R} {w : ℕ} {e : R ≃+* RM.End j}
    (π : RingOfIntegers L →+* k)

lemma expand (p : ℕ) [Algebra (ZMod p) k] (B : Basis ι ℤ (RingOfIntegers L))
    (x : RingOfIntegers L) :
    ∑ i, ((B.repr x i : ℤ) : ZMod p) • π (B i) = π x := by
  simpa only [map_sum, map_zsmul, Int.cast_smul_eq_zsmul] using congrArg π (B.sum_repr x)

lemma bound_degree [Finite k] (B : Basis ι ℤ (RingOfIntegers L)) (hs : Function.Surjective π) :
    finrank (ZMod p) k ≤ Fintype.card ι := by
  let f : (ι → ZMod p) →ₗ[ZMod p] k :=
    { toFun := fun x => ∑ i, x i • π (B i)
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum,
        smul_smul, smul_eq_mul] }
  have surj : Function.Surjective f := by
    intro z
    obtain ⟨x, rfl⟩ := hs z
    exact ⟨fun i => (B.repr x i : ℤ), expand π p B x⟩
  simpa only [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_le_finrank_of_surjective surj

def weighted (B : Basis ι ℤ (RingOfIntegers L)) (D : ι → R) (l : k →ₗ[ZMod p] ZMod p) : R :=
  ∑ i, (l (π (B i))).val • D i

variable {M : Type} [AddCommGroup M] [Module (ZMod p) M]

lemma weighted_apply (l : k →ₗ[ZMod p] ZMod p) (F : R →+ M) :
    F (weighted π B D l) = ∑ i, l (π (B i)) • F (D i) := by
  rw [weighted, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (R := ZMod p), ZMod.natCast_zmod_val]

lemma contract (data : DualData B D w e) (l : k →ₗ[ZMod p] ZMod p) (F : R →+ M) (t : R) :
    ∑ i, l (π (B i)) • F (D i * t) =
      ∑ j, l (π t.val * π (B j)) • F (D j) := by
  have zsm (n : ℤ) (x : M) : n • x = (n : ZMod p) • x := (Int.cast_smul_eq_zsmul ..).symm
  simp only [data.mult, map_sum, map_zsmul, Finset.smul_sum, zsm, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, ← map_mul, ← expand π p B (t.val * B j), map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

lemma weighted_annihilates (data : DualData B D w e) (l : k →ₗ[ZMod p] ZMod p)
    {t : R} (ht : π t.val = 0) : redMat p e (weighted π B D l * t) = 0 := by
  let f : R →+ Matrix κ κ (ZMod p) :=
    (redHom p e).toAddMonoidHom.comp (AddMonoidHom.mulRight t)
  change f (weighted π B D l) = 0
  rw [weighted_apply]
  change ∑ i, l (π (B i)) • (redHom p e).toAddMonoidHom (D i * t) = 0
  rw [contract π data l (redHom p e).toAddMonoidHom t]
  simp [ht]

lemma pi_contract (data : DualData B D w e) (hs : Function.Surjective (fun r : R => π r.val))
    (l : k →ₗ[ZMod p] ZMod p) (z : k) :
    ∑ i, l (z * π (B i)) • π (D i).val =
      ∑ i, l (π (B i)) • (π (D i).val * z) := by
  obtain ⟨t, rfl⟩ := hs z
  let F := (π.comp R.subtype).toAddMonoidHom
  have h := contract π data l F t
  have hF (r : R) : F r = π r.val := rfl
  simpa only [hF, Subring.coe_mul, map_mul] using h.symm

lemma weighted_pi [Finite k] (data : DualData B D w e)
    (hs : Function.Surjective (fun r : R => π r.val)) :
    π (weighted π B D (Algebra.trace (ZMod p) k)).val = (w : k) := by
  let C := Module.finBasis (ZMod p) k
  have ht (z : k) : Algebra.trace (ZMod p) k z = ∑ j, C.coord j (C j * z) := by
    rw [Algebra.trace_eq_matrix_trace C, Matrix.trace]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, mul_comm]
    rfl
  calc
    _ = ∑ i, Algebra.trace (ZMod p) k (π (B i)) • π (D i).val :=
      weighted_apply π (Algebra.trace (ZMod p) k) (π.comp R.subtype).toAddMonoidHom
    _ = ∑ j, ∑ i, C.coord j (C j * π (B i)) • π (D i).val := by
      simp only [ht, Finset.sum_smul]
      exact Finset.sum_comm
    _ = ∑ j, ∑ i, C.coord j (π (B i)) • (π (D i).val * C j) := by
      exact Finset.sum_congr rfl fun j _ => pi_contract π data hs _ _
    _ = ∑ i, π (D i).val * π (B i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [← C.sum_repr (π (B i)), Finset.mul_sum]
      simp only [mul_smul_comm, Basis.coord_apply]
    _ = (w : k) := by simpa only [map_sum, map_mul, map_natCast] using congrArg π data.unit

lemma weighted_trace [Finite k] (data : DualData B D w e) :
    (redMat p e (weighted π B D (Algebra.trace (ZMod p) k))).trace =
      (2 * (w : ZMod p)) * finrank (ZMod p) k := by
  let T := Algebra.trace (ZMod p) k
  let F := (redHom p e).toAddMonoidHom
  have tr (i : ι) : (F (D i)).trace =
      (2 * (w : ZMod p)) * (((B.repr 1 i) : ℤ) : ZMod p) := by
    change (redMat p e (D i)).trace = _
    simpa [redMat, Matrix.trace] using congrArg (Int.cast : ℤ → ZMod p) (data.tr i)
  change (F (weighted π B D T)).trace = _
  rw [weighted_apply, Matrix.trace_sum]
  calc
    _ = (2 * (w : ZMod p)) * T (∑ i, ((B.repr 1 i : ℤ) : ZMod p) • π (B i)) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.trace_smul, tr, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, mul_assoc]
    _ = _ := by
      rw [expand, map_one, show T 1 = (finrank (ZMod p) k : ZMod p) from ?_]
      simpa [T] using (Algebra.trace_algebraMap (R := ZMod p) (S := k) 1)

end Residual
end Large
end
