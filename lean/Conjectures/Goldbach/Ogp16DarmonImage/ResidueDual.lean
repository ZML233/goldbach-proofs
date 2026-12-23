import Conjectures.Goldbach.Ogp16DarmonImage.ResidueDefs

noncomputable section
namespace Large
open Matrix NumberField Module

variable {κ : Type} [Fintype κ] [DecidableEq κ]
    {L : Type} [Field L] {j : Matrix κ κ ℝ}
    {R : Subring (RingOfIntegers L)}
    {k : Type} [Field k] {p : ℕ}

namespace Residual

variable [NumberField L]

lemma rank_two_trace (φ : L →ₐ[ℚ] Matrix κ κ ℚ) (card : Fintype.card κ = 2 * finrank ℚ L)
    (t : L) : (φ t).trace = 2 * Algebra.trace ℚ L t := by
  let ρ : L →ₐ[ℚ] Module.End ℚ (κ → ℚ) := Matrix.toLinAlgEquiv'.toAlgHom.comp φ
  let : Module L (κ → ℚ) := Module.compHom _ ρ.toRingHom
  have tower : IsScalarTower ℚ L (κ → ℚ) := by
    apply IsScalarTower.of_algebraMap_smul
    intro r v
    change ρ (algebraMap ℚ L r) v = r • v
    rw [ρ.commutes]
    rfl
  have dim : finrank L (κ → ℚ) = 2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < finrank ℚ L from Module.finrank_pos)
    rw [Module.finrank_mul_finrank, Module.finrank_fintype_fun_eq_card, card, mul_comm]
  have : Module.Finite L (κ → ℚ) := Module.Finite.of_restrictScalars_finite ℚ _ _
  let b : (κ → ℚ) ≃ₗ[L] L × L := LinearEquiv.ofFinrankEq _ _ (by
    rw [dim, Module.finrank_prod, Module.finrank_self])
  let c := b.restrictScalars ℚ
  let f := Algebra.lmul ℚ L t
  have he : c.conj (φ t).toLin' = f.prodMap f := by
    apply LinearMap.ext
    intro v
    change b (t • b.symm v) = t • v
    rw [map_smul, b.apply_symm_apply]
  rw [← Matrix.trace_toLin'_eq, ← LinearMap.trace_conj' _ c, he,
    LinearMap.trace_prodMap', two_mul, Algebra.trace_apply]

abbrev Idx (L : Type) [Field L] [NumberField L] := Free.ChooseBasisIndex ℤ (RingOfIntegers L)

theorem clear_dual (L : Type) [Field L] [NumberField L] :
    ∃ d : ℕ, 0 < d ∧ ∀ i : Idx L, ∃ x : RingOfIntegers L,
      algebraMap (RingOfIntegers L) L x = d • (integralBasis L).traceDual i := by
  classical
  have exists_mul (i : Idx L) :
      ∃ m : ℕ, 0 < m ∧ ∃ s : RingOfIntegers L,
        algebraMap (RingOfIntegers L) L s = m • (integralBasis L).traceDual i := by
    have hx : IsAlgebraic ℤ ((integralBasis L).traceDual i) :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ L).mpr (.of_finite ℚ _)
    obtain ⟨m, s, hm, he⟩ := hx.exists_nsmul_eq (RingOfIntegers L)
    exact ⟨m, Nat.pos_of_ne_zero hm, s, he.symm⟩
  choose m hm s hs using exists_mul
  refine ⟨∏ i, m i, Finset.prod_pos (fun i _ => hm i), fun i => ?_⟩
  obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  exact ⟨t • s i, by rw [map_nsmul, hs, ← mul_smul, ht, mul_comm]⟩

variable {ι : Type} [Fintype ι]

structure DualData (B : Basis ι ℤ (RingOfIntegers L)) (D : ι → R) (w : ℕ)
    (e : R ≃+* RM.End j) : Prop where
  unit : ∑ i, (D i).val * B i = w
  mult : ∀ (t : R) (i : ι), D i * t = ∑ l, B.repr (t.val * B l) i • D l
  tr : ∀ i, (e (D i)).val.trace = 2 * (w : ℤ) * B.repr 1 i

lemma dual_product [DecidableEq ι] (B : Basis ι ℚ L) (t : L) (i : ι) :
    B.traceDual i * t = ∑ l, B.repr (t * B l) i • B.traceDual l := by
  conv_lhs => rw [← B.traceDual.sum_repr (B.traceDual i * t)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Basis.traceDual_repr_apply, Algebra.traceForm_apply, RM.TraceProjection.repr_eq_trace,
    mul_assoc, mul_comm (B.traceDual i)]

theorem dual_data (e : R ≃+* RM.End j) (card : Fintype.card κ = 2 * finrank ℚ L)
    (hR : RM.Full R) (D : Idx L → R) (w : ℕ)
    (hD : ∀ i, algebraMap R L (D i) = w • (integralBasis L).traceDual i) :
    DualData (RingOfIntegers.basis L) D w e := by
  classical
  constructor
  · apply FaithfulSMul.algebraMap_injective (RingOfIntegers L) L
    have hh (i : Idx L) : algebraMap (RingOfIntegers L) L (D i).val =
        w • (integralBasis L).traceDual i := hD i
    rw [map_sum, map_natCast]
    simp only [map_mul, hh, ← integralBasis_apply, smul_mul_assoc]
    rw [← Finset.smul_sum, RM.TraceProjection.dual_sum, nsmul_eq_mul, mul_one]
  · intro t i
    apply FaithfulSMul.algebraMap_injective R L
    have ht : algebraMap R L t = algebraMap (RingOfIntegers L) L t.val := rfl
    rw [map_mul, hD, smul_mul_assoc, dual_product, ht, Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_zsmul, hD, integralBasis_apply, ← map_mul, integralBasis_repr_apply,
      smul_comm w, eq_intCast, Int.cast_smul_eq_zsmul]
  · intro i
    obtain ⟨φ, hφ⟩ := RM.extension hR e
    have hs := rank_two_trace φ card (algebraMap R L (D i))
    rw [hφ, hD, map_nsmul] at hs
    have ht : Algebra.trace ℚ L ((integralBasis L).traceDual i) =
        (((RingOfIntegers.basis L).repr 1 i : ℤ) : ℚ) := by
      have hr := NumberField.integralBasis_repr_apply L 1 i
      rw [map_one, RM.TraceProjection.repr_eq_trace, one_mul] at hr
      exact hr
    have tr (z : Matrix κ κ ℤ) : (RM.rat z).trace = (z.trace : ℚ) := by
      simp [RM.rat, Matrix.trace]
    rw [ht, tr, nsmul_eq_mul, ← mul_assoc] at hs
    exact_mod_cast hs

end Residual
end Large
end
