import Conjectures.Goldbach.Ogp15Cyclic.CycBase

noncomputable section
namespace Cyc
open Matrix Polynomial

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ}

namespace LowTrace

theorem torus_pow {z : Matrix κ κ ℤ} (hz : IsComplexTorusHom j j z) (r : ℕ) :
    IsComplexTorusHom j j (z ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact isComplexTorusHom_one j
  | succ r ih => rw [pow_succ]; exact ih.mul hz

theorem torus_aeval {z : Matrix κ κ ℤ} (hz : IsComplexTorusHom j j z) (p : ℤ[X]) :
    IsComplexTorusHom j j (aeval z p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial r a =>
    rw [aeval_monomial, ← Algebra.smul_def]
    exact (torus_pow hz r).smul a

theorem map_eval {R : Type} [CommRing R] (f : ℤ →+* R) (p : ℤ[X]) (z : Matrix κ κ ℤ) :
    f.mapMatrix (aeval z p) = aeval (f.mapMatrix z) (p.map f) :=
  map_aeval_eq_aeval_map (RingHom.ext_int _ _) p z

-- Every positive-degree factor contributes a complex spectral value.
theorem factor_kills
    (hdiv : ∀ a : Matrix κ κ ℤ, IsComplexTorusHom j j a → a ≠ 0 → a.det ≠ 0)
    {z : Matrix κ κ ℤ} (hz : IsComplexTorusHom j j z)
    {p : ℤ[X]} (hp : 0 < p.natDegree) (hd : p ∣ z.charpoly) :
    aeval z p = 0 := by
  let f := Int.castRingHom ℂ
  have inj : Function.Injective f := Int.cast_injective
  have pos : (p.map f).degree ≠ 0 := by
    intro e
    have e' : (p.map f).natDegree = 0 := natDegree_eq_of_degree_eq_some e
    rw [natDegree_map_eq_of_injective inj] at e'
    exact hp.ne' e'
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (p.map f) pos
  have sp : c ∈ spectrum ℂ (f.mapMatrix z) := by
    apply Matrix.mem_spectrum_of_isRoot_charpoly
    rw [RingHom.mapMatrix_apply, Matrix.charpoly_map]
    exact hc.dvd (Polynomial.map_dvd f hd)
  have zero : 0 ∈ spectrum ℂ (f.mapMatrix (aeval z p)) := by
    rw [map_eval]
    exact spectrum.subset_polynomial_aeval _ _ ⟨c, sp, hc⟩
  by_contra hn
  apply (spectrum.zero_notMem_iff ℂ).mpr _ zero
  rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
  exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff f inj).mpr (hdiv _ (torus_aeval hz p) hn))

variable [Nontrivial κ]

-- If the characteristic polynomial is irreducible, the first k powers are independent.
theorem reducible_charpoly
    (hsmall : ∀ f : κ → Matrix κ κ ℤ, (∀ i, IsComplexTorusHom j j (f i)) →
      ¬ LinearIndependent ℤ f)
    {z : Matrix κ κ ℤ} (hz : IsComplexTorusHom j j z) : ¬ Irreducible z.charpoly := by
  intro hi
  let f := algebraMap ℤ ℚ
  let a := f.mapMatrix z
  have ha : Irreducible a.charpoly := by
    rw [show a = z.map f from rfl, Matrix.charpoly_map]
    exact z.charpoly_monic.irreducible_iff_irreducible_map_fraction_map.mp hi
  have hmin := minpoly.eq_of_irreducible_of_monic ha a.aeval_self_charpoly a.charpoly_monic
  let e : κ ≃ Fin (minpoly ℚ a).natDegree :=
    Fintype.equivFinOfCardEq (by rw [← hmin, Matrix.charpoly_natDegree_eq_dim])
  have li : LinearIndependent ℚ (fun i : κ ↦ a ^ (e i).val) :=
    (linearIndependent_pow (K := ℚ) a).comp e e.injective
  have li' : LinearIndependent ℤ (fun i : κ ↦ a ^ (e i).val) :=
    li.restrict_scalars (by simpa only [zsmul_eq_mul, mul_one] using
      (Int.cast_injective (α := ℚ)))
  apply hsmall (fun i ↦ z ^ (e i).val) (fun i ↦ torus_pow hz _)
  apply LinearIndependent.of_comp (f.mapMatrix (m := κ)).toIntAlgHom.toLinearMap
  change LinearIndependent ℤ (fun i : κ ↦ f.mapMatrix (z ^ (e i).val))
  simp only [map_pow]
  exact li'

theorem derivative_kills
    (hdiv : ∀ a : Matrix κ κ ℤ, IsComplexTorusHom j j a → a ≠ 0 → a.det ≠ 0)
    (hsmall : ∀ f : κ → Matrix κ κ ℤ, (∀ i, IsComplexTorusHom j j (f i)) →
      ¬ LinearIndependent ℤ f)
    {z : Matrix κ κ ℤ} (hz : IsComplexTorusHom j j z) :
    aeval z (derivative z.charpoly) = 0 := by
  have hne : z.charpoly ≠ 1 := by
    intro e
    have h := z.charpoly_natDegree_eq_dim
    rw [e, natDegree_one] at h
    exact Fintype.card_pos.ne h
  have hr := reducible_charpoly hsmall hz
  rw [z.charpoly_monic.irreducible_iff_lt_natDegree_lt hne] at hr
  push Not at hr
  obtain ⟨p, hm, hi, hd⟩ := hr
  obtain ⟨q, he⟩ := hd
  have hq : q ≠ 0 := right_ne_zero_of_mul (he ▸ z.charpoly_monic.ne_zero)
  have hp := Finset.mem_Ioc.mp hi
  have hqpos : 0 < q.natDegree := by
    have he' := congrArg Polynomial.natDegree he
    rw [Polynomial.natDegree_mul hm.ne_zero hq] at he'
    omega
  have h1 := factor_kills hdiv hz hp.1 (show p ∣ z.charpoly from ⟨q, he⟩)
  have h2 := factor_kills hdiv hz hqpos (show q ∣ z.charpoly from ⟨p, he.trans (mul_comm p q)⟩)
  rw [he, derivative_mul, map_add, map_mul, map_mul, h1, h2, mul_zero, zero_mul, add_zero]

-- Multiplication by the rank-one matrix evaluates polynomials at its trace.
theorem rank_one {R : Type} [CommRing R] (v w : κ → R)
    (hd : aeval (vecMulVec v w) (derivative (vecMulVec v w).charpoly) = 0) :
    (vecMulVec v w).trace ^ Fintype.card κ = 0 := by
  let a := vecMulVec v w
  let t := v ⬝ᵥ w
  let r := Fintype.card κ - 1
  have hk : r + 1 = Fintype.card κ := Nat.sub_add_cancel Fintype.card_pos
  have hsq : a * a = t • a := by
    dsimp only [a, t]
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul, dotProduct_comm w v]
  have hpoly : a.charpoly = X ^ r * (X - C t) := by
    dsimp only [a]
    rw [Matrix.charpoly_vecMulVec, mul_sub, ← pow_succ, hk, smul_eq_C_mul, mul_comm (C t)]
  change aeval a (derivative a.charpoly) = 0 at hd
  have h := congrArg (fun x : Matrix κ κ R ↦ x * a) hd
  rw [hpoly, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
    mul_one, map_add, map_mul, map_sub, aeval_X, aeval_C, map_pow (aeval a), aeval_X, Matrix.add_mul,
    Matrix.mul_assoc, Matrix.sub_mul, ← Algebra.smul_def, hsq, sub_self, Matrix.mul_zero,
    zero_add, Matrix.zero_mul] at h
  have hp (m : ℕ) : a ^ m * a = t ^ m • a := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, smul_mul_assoc, hsq, ← mul_smul, pow_succ]
  have htr := congrArg Matrix.trace h
  rw [hp, trace_smul, smul_eq_mul, show a.trace = t from trace_vecMulVec v w,
    ← pow_succ, hk, trace_zero] at htr
  rw [trace_vecMulVec]
  exact htr

omit [Nontrivial κ] in
theorem derivative_map_kills {R : Type} [CommRing R] (f : ℤ →+* R)
    {z : Matrix κ κ ℤ} (hd : aeval z (derivative z.charpoly) = 0) :
    aeval (f.mapMatrix z) (derivative (f.mapMatrix z).charpoly) = 0 := by
  have hm : (f.mapMatrix z).charpoly = z.charpoly.map f := z.charpoly_map f
  rw [hm, derivative_map, ← map_eval, hd, map_zero]

theorem eval_trace {R : Type} [CommRing R] (f : ℤ →+* R) {z : Matrix κ κ ℤ} (hd : aeval z (derivative z.charpoly) = 0)
    {n : ℕ} (hr : ∃ v w : κ → ℤ, ∃ y : Matrix κ κ ℤ, z = vecMulVec v w + n • y)
    (hn : (n : R) = 0) : f (z.trace ^ Fintype.card κ) = 0 := by
  have hd' := derivative_map_kills f hd
  obtain ⟨v, w, y, he⟩ := hr
  have hm : f.mapMatrix z = vecMulVec (f ∘ v) (f ∘ w) := by
    rw [he, map_add, map_nsmul]
    have hy : n • f.mapMatrix y = 0 := by
      ext i j
      rw [Matrix.smul_apply, nsmul_eq_mul, hn, zero_mul, Matrix.zero_apply]
    rw [hy, add_zero]
    ext i j
    exact map_mul f (v i) (w j)
  rw [hm] at hd'
  have htr : f z.trace = (f.mapMatrix z).trace := by
    simp [trace, RingHom.mapMatrix_apply, diag_apply]
  rw [map_pow, htr, hm]
  exact rank_one _ _ hd'

end LowTrace

variable [Nontrivial κ]

theorem low_trace_strong
    (hdiv : ∀ z : Matrix κ κ ℤ, IsComplexTorusHom j j z → z ≠ 0 → z.det ≠ 0)
    (hsmall : ∀ f : κ → Matrix κ κ ℤ, (∀ i, IsComplexTorusHom j j (f i)) →
      ¬ LinearIndependent ℤ f)
    {z : Matrix κ κ ℤ} (hz : IsComplexTorusHom j j z)
    {n : ℕ} (hr : ∃ v w : κ → ℤ, ∃ y : Matrix κ κ ℤ, z = vecMulVec v w + n • y) :
    (n : ℤ) ∣ z.trace ^ Fintype.card κ :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (LowTrace.eval_trace (Int.castRingHom (ZMod n)) (LowTrace.derivative_kills hdiv hsmall hz)
      hr (ZMod.natCast_self n))

theorem low_trace
    (hdiv : ∀ z : Matrix κ κ ℤ, IsComplexTorusHom j j z → z ≠ 0 → z.det ≠ 0)
    (hsmall : ∀ f : κ → Matrix κ κ ℤ, (∀ i, IsComplexTorusHom j j (f i)) →
      ¬ LinearIndependent ℤ f)
    {z : Matrix κ κ ℤ} (hz : IsComplexTorusHom j j z)
    {n : ℕ} (hr : ∃ v w : κ → ℤ, ∃ y : Matrix κ κ ℤ, z = vecMulVec v w + n • y) :
    (n : ℤ) ∣ z.trace ^ (2 * Fintype.card κ) := by
  rw [two_mul, pow_add]
  exact dvd_mul_of_dvd_left (low_trace_strong hdiv hsmall hz hr) _

end Cyc
end
