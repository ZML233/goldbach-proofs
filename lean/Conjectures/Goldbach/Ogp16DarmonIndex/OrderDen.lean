import Conjectures.Goldbach.Ogp16DarmonIndex.OrderExtension

noncomputable section
namespace RM
open NumberField Matrix Polynomial

variable {κ : Type} [Fintype κ] [DecidableEq κ]
    {L : Type} [Field L] [NumberField L]
    {j : Matrix κ κ ℝ} {R : Subring (RingOfIntegers L)}

namespace TraceDen

-- Each eigenvalue satisfies a monic integer relation for the matrix.
theorem complex_trace {A : Matrix κ κ ℂ} (h : IsIntegral ℤ A) : IsIntegral ℤ A.trace := by
  cases isEmpty_or_nonempty κ with
  | inl hκ => simpa [Matrix.trace] using (isIntegral_zero : IsIntegral ℤ (0 : ℂ))
  | inr hκ =>
    rw [Matrix.trace_eq_sum_roots_charpoly]
    apply IsIntegral.multiset_sum
    intro x hx
    have hs : x ∈ spectrum ℂ A :=
      Matrix.mem_spectrum_of_isRoot_charpoly (Polynomial.isRoot_of_mem_roots hx)
    obtain ⟨p, hm, hp⟩ := h
    change aeval A p = 0 at hp
    have hs' : eval x (p.map (algebraMap ℤ ℂ)) ∈
        spectrum ℂ (aeval A (p.map (algebraMap ℤ ℂ))) :=
      spectrum.subset_polynomial_aeval _ _ ⟨x, hs, rfl⟩
    rw [eval_map_algebraMap, aeval_map_algebraMap, hp, spectrum.zero_eq,
      Set.mem_singleton_iff] at hs'
    exact ⟨p, hm, hs'⟩

theorem rational_trace {A : Matrix κ κ ℚ} (h : IsIntegral ℤ A) :
    ∃ m : ℤ, (m : ℚ) = A.trace := by
  suffices IsIntegral ℤ A.trace from IsIntegrallyClosed.isIntegral_iff.mp this
  apply (isIntegral_algebraMap_iff (B := ℂ)).mp
  rw [AddMonoidHom.map_trace]
  exact complex_trace (h.map ((algebraMap ℚ ℂ).mapMatrix (m := κ)).toIntAlgHom)

-- Clearing a denominator in the order clears the trace of its image.
theorem trace_div {n : ℕ} {a : RingOfIntegers L} {r : R} (hr : r.val = n • a)
    (e : R ≃+* End j) (φ : L →ₐ[ℚ] Matrix κ κ ℚ)
    (hφ : ∀ b : R, φ (algebraMap R L b) = rat (e b).val) :
    (n : ℤ) ∣ (e r).val.trace := by
  let z := algebraMap (RingOfIntegers L) L a
  have hz : IsIntegral ℤ z := a.isIntegral.algebraMap
  obtain ⟨m, hm⟩ := rational_trace (hz.map φ)
  refine ⟨m, ?_⟩
  apply Int.cast_injective (α := ℚ)
  have eq : rat (e r).val = n • φ z := by
    rw [← hφ]
    change φ (algebraMap (RingOfIntegers L) L r.val) = _
    rw [hr, map_nsmul, map_nsmul]
  rw [Int.cast_mul, Int.cast_natCast, hm]
  change Int.castRingHom ℚ (e r).val.trace = _
  rw [AddMonoidHom.map_trace]
  change (rat (e r).val).trace = _
  rw [eq, trace_smul, nsmul_eq_mul]

theorem saturated {n : ℕ} (hn : 0 < n) {T : Matrix κ κ ℤ}
    (hT : n • T ∈ End j) : T ∈ End j := by
  change IsComplexTorusHom j j (n • T) at hT
  change IsComplexTorusHom j j T
  unfold IsComplexTorusHom at *
  have hm : (n • T).map (Int.cast : ℤ → ℝ) = n • T.map (Int.cast : ℤ → ℝ) := by
    exact Matrix.map_smul _ _ (fun a ↦ by simp [nsmul_eq_mul]) T
  rw [hm, Matrix.mul_smul, Matrix.smul_mul] at hT
  apply smul_right_injective (Matrix κ κ ℝ) (show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne')
  simpa only [Nat.cast_smul_eq_nsmul] using hT

end TraceDen

-- Apply the trace projector to each transposed matrix unit. The trace then
-- extracts one prescribed entry, without any choice of a basis of the order.
theorem order_den (h : Full R) (e : R ≃+* End j) {N : ℕ}
    (den : Matrix.HasTraceDenominator (End j) N) :
    ∀ a : RingOfIntegers L, N • a ∈ R := by
  obtain ⟨φ, hφ⟩ := extension h e
  obtain ⟨n, hn, hr⟩ := h
  intro a
  let r : R := ⟨n • a, hr a⟩
  let B := (e r).val
  have hd (Y : Matrix κ κ ℤ) (hY : Y ∈ End j) : (n : ℤ) ∣ (Y * B).trace := by
    obtain ⟨u, hu⟩ := e.surjective ⟨Y, hY⟩
    have hmul : (u * r).val = n • (u.val * a) := by
      change u.val * (n • a) = _
      rw [mul_smul_comm]
    have ht := TraceDen.trace_div hmul e φ hφ
    rw [map_mul, hu] at ht
    exact ht
  have coord (i k : κ) : ∃ t : ℤ, (N • B) i k = n • t := by
    obtain ⟨Y, hY, hy⟩ := den.exists_projection (Matrix.single k i 1)
    have hentry := hd Y hY
    rw [hy B (e r).property, trace_single_mul, one_smul] at hentry
    obtain ⟨t, ht⟩ := hentry
    exact ⟨t, by rw [Matrix.smul_apply, nsmul_eq_mul, nsmul_eq_mul, ht]⟩
  choose T hT using coord
  have hT' : n • T = N • B := by
    ext i k
    exact (hT i k).symm
  have hmem : T ∈ End j :=
    TraceDen.saturated hn (hT'.symm ▸ (End j).toAddSubgroup.nsmul_mem (e r).property N)
  obtain ⟨u, hu⟩ := e.surjective ⟨T, hmem⟩
  have hu' : n • u = N • r := by
    apply e.injective
    rw [map_nsmul, map_nsmul, hu]
    exact Subtype.ext hT'
  have hval : u.val = N • a := by
    have he : n • u.val = N • (n • a) := congrArg Subtype.val hu'
    rw [smul_comm N n, nsmul_eq_mul, nsmul_eq_mul] at he
    exact mul_left_cancel₀ (show (n : RingOfIntegers L) ≠ 0 by exact_mod_cast hn.ne') he
  exact hval ▸ u.property

end RM
end
