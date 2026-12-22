import Mathlib
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book108GlobalClassFieldTheory

/-
For the two slopes b/a = 5 and 7 it suffices to represent each D
of 2-adic order 1 or 3 as t⁴ plus two squares. Write P = X⁴ − D.

In Q(θ), θ⁴ = D, match the signs of θ at infinity and the norm class
of (θ − A)⁷ above 2. Each prescription on its own gives the nonidentity
class in the same quotient of order two. The product is trivial.
Multiplying by a Gaussian norm then gives an integral s(θ) with the
required signs, dyadic precision and norm conditions at all odd places.

Choose a septic g = s + P h. At real roots of g we have P < 0.
At odd places we arrange that every common residue root of g and P
is simple for both, so that lifting a root of P transfers the norm
condition on s. Above 2 the roots are close enough to A directly.
An odd-degree factor of g gives a point by the cyclic Hasse norm
principle. Taking the complementary factor of P + Z² + W² after
reducing Z and W lowers the odd degree until it reaches one.

The class field theory input is the verified Mihailescu development,
in particular its index formula and cyclic Hasse norm principle.
The task points to Colliot-Thélène, Sansuc and Swinnerton-Dyer,
J. reine angew. Math. 374 (1987), DOI 10.1515/crll.1987.374.72.
-/

section Quartic

open Polynomial AdjoinRoot NumberField
open scoped NumberField

namespace Sun24

theorem quartic_irred (D : ℚ) (hD : 0 < D) (hns : ∀ x : ℚ, x ^ 2 ≠ D) :
    Irreducible (X ^ 4 - C D) := by
  have hi : Irreducible (X ^ 2 - C D) := irreducible_X_pow_sub_C_of_prime Nat.prime_two hns
  let _ : Fact (Irreducible (X ^ 2 - C D)) := ⟨hi⟩
  refine irreducible_X_pow_mul_sub_C (n := 2) hi
    (irreducible_X_pow_sub_C_of_prime Nat.prime_two ?_)
  intro r hr
  have he := congrArg (Algebra.norm ℚ) hr
  rw [map_pow] at he
  have he' := he.trans (norm_root_X_pow_sub_C (a := D) (by decide : 2 ≠ 0))
  nlinarith [sq_nonneg (Algebra.norm ℚ r)]

variable {K : Type} [Field K] [NumberField K]

theorem quartic_properties (B : PowerBasis ℚ K) (D : ℤ)
    (hp : minpoly ℚ B.gen = X ^ 4 - C (D : ℚ)) :
    B.dim = 4 ∧ B.gen ^ 4 = (D : K) ∧ IsIntegral ℤ B.gen := by
  have hs := minpoly.aeval ℚ B.gen
  rw [hp] at hs
  have h4 : B.gen ^ 4 = (D : K) := by simpa [sub_eq_zero] using hs
  refine ⟨?_, h4, X ^ 4 - C D, monic_X_pow_sub_C _ (by decide), ?_⟩
  · rw [← B.natDegree_minpoly, hp, natDegree_X_pow_sub_C]
  · change aeval B.gen (X ^ 4 - C D) = 0
    rw [map_sub, map_pow, aeval_X, aeval_C, h4]
    simp

theorem quartic_norm (B : PowerBasis ℚ K) (D : ℤ)
    (hp : minpoly ℚ B.gen = X ^ 4 - C (D : ℚ)) (A : ℤ) :
    Algebra.norm ℚ (B.gen - (A : K)) = (A : ℚ) ^ 4 - D := by
  classical
  have dim := (quartic_properties B D hp).1
  have hn : Algebra.norm ℚ (-1 : K) = 1 := by
    have h := Algebra.norm_algebraMap (S := K) (-1 : ℚ)
    rw [map_neg, map_one, B.finrank, dim] at h
    norm_num at h
    exact h
  have hmul : B.gen - (A : K) =
      -1 * (algebraMap ℚ K (A : ℚ) - B.gen) := by simp
  rw [hmul, map_mul, hn, one_mul, Algebra.norm_eq_matrix_det B.basis,
    map_sub, AlgHom.commutes]
  change (Matrix.scalar _ (A : ℚ) - Algebra.leftMulMatrix B.basis B.gen).det = _
  rw [← Matrix.eval_charpoly, charpoly_leftMulMatrix, hp]
  simp

theorem quartic_order (B : PowerBasis ℚ K) (D : ℤ)
    (hp : minpoly ℚ B.gen = X ^ 4 - C (D : ℚ)) (z : 𝓞 K) :
    ∃ f : Polynomial ℤ, aeval B.gen f = ((4 : K) ^ 4 * D ^ 3) * (z : K) := by
  obtain ⟨dim, -, hint⟩ := quartic_properties B D hp
  have he : Algebra.norm ℚ B.gen = -(D : ℚ) := by simpa using quartic_norm B D hp 0
  have h4 : Algebra.norm ℚ (4 : K) = 4 ^ 4 := by
    simpa [B.finrank, dim] using Algebra.norm_algebraMap (S := K) (4 : ℚ)
  have hd : Algebra.discr ℚ B.basis = -((4 : ℚ) ^ 4 * D ^ 3) := by
    rw [Algebra.discr_powerBasis_eq_norm, B.finrank, dim, hp]
    simp only [map_sub, derivative_X_pow, derivative_C, sub_zero, map_mul,
      aeval_X, map_pow, Nat.cast_ofNat, map_ofNat, h4, he]
    norm_num
    ring
  have hz := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := B) hint z.property
  rw [hd, Algebra.smul_def, map_neg, map_mul, map_pow, map_pow, map_intCast,
    map_ofNat, neg_mul, Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨f, hf⟩ := hz
  exact ⟨-f, by rw [map_neg]; exact (congrArg Neg.neg hf).trans (neg_neg _)⟩

theorem quartic_embedding (B : PowerBasis ℚ K) (D : ℤ)
    (hp : minpoly ℚ B.gen = X ^ 4 - C (D : ℚ))
    {F : Type} [Field F] [CharZero F] (x : F) (hx : x ^ 4 = (D : F)) :
    ∃ φ : K →+* F, φ B.gen = x := by
  have ha : aeval x (minpoly ℚ B.gen) = 0 := by simp [hp, hx]
  exact ⟨(B.lift x ha).toRingHom, B.lift_gen x ha⟩

end Sun24

end Quartic

section Norm

open NumberField IsDedekindDomain
open scoped NumberField TensorProduct

namespace Sun24

variable {F : Type} [Field F]

def TwoSq (x : F) : Prop := ∃ a b : F, x = a ^ 2 + b ^ 2

theorem TwoSq.mul {x y : F} (hx : TwoSq x) (hy : TwoSq y) : TwoSq (x * y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  exact ⟨a*c-b*d, a*d+b*c, by ring⟩

theorem TwoSq.sq (x : F) : TwoSq (x ^ 2) := ⟨x, 0, by ring⟩

theorem TwoSq.inv {x : F} (hx : TwoSq x) : TwoSq x⁻¹ := by
  have hu := (TwoSq.sq x⁻¹).mul hx
  by_cases h : x = 0
  · subst x
    simpa using hu
  rw [pow_two, mul_assoc, inv_mul_cancel₀ h, mul_one] at hu
  exact hu

theorem TwoSq.div {x y : F} (hx : TwoSq x) (hy : TwoSq y) : TwoSq (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

theorem TwoSq.map {x : F} (hx : TwoSq x) {L : Type} [Field L] (f : F →+* L) :
    TwoSq (f x) := by
  obtain ⟨a,b,rfl⟩ := hx
  exact ⟨f a, f b, by rw [map_add, map_pow, map_pow]⟩

theorem TwoSq.one : TwoSq (1 : F) := ⟨1, 0, by ring⟩

theorem twoSq_of_minus_one [CharZero F] (h : IsSquare (-1 : F)) (x : F) :
    TwoSq x := by
  obtain ⟨i,hi⟩ := h
  refine ⟨(x+1)/2, i*((x-1)/2), ?_⟩
  rw [mul_pow, show i ^ 2 = -1 by rw [pow_two, ← hi]]
  ring

theorem quad_norm {a b : F} (z : QuadraticAlgebra F a b) :
    Algebra.norm F z = z.norm := by
  rw [Algebra.norm_apply, ← QuadraticAlgebra.det_toLinearMap_eq_norm]
  rfl

theorem gaussian_norm (z : QuadraticAlgebra F (-1) 0) :
    Algebra.norm F z = z.re ^ 2 + z.im ^ 2 := by
  rw [quad_norm, QuadraticAlgebra.norm_def]
  ring

theorem norm_range_iff (u : Fˣ) :
    u ∈ (Units.map (Algebra.norm F : QuadraticAlgebra F (-1) 0 →* F)).range ↔
      TwoSq (u : F) := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val.re, x.val.im, gaussian_norm x.val⟩
  · rintro ⟨x,y,h⟩
    let z : QuadraticAlgebra F (-1) 0 := ⟨x,y⟩
    have hz : Algebra.norm F z = (u : F) := (gaussian_norm z).trans h.symm
    have hu : IsUnit z := by
      rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, ← quad_norm, hz]
      exact u.isUnit
    exact ⟨hu.unit, Units.ext hz⟩

theorem tensor_norm_iff (K : Type) [Field K] [Algebra K F] (u : Fˣ) :
    u ∈ (Units.map (Algebra.norm F :
      (F ⊗[K] QuadraticAlgebra K (-1) 0) →* F)).range ↔ TwoSq (u : F) := by
  let e : (F ⊗[K] QuadraticAlgebra K (-1) 0) ≃ₐ[F] QuadraticAlgebra F (-1) 0 := by
    have shift (a b : F) (ha : a = -1) (hb : b = 0) :
        QuadraticAlgebra F a b ≃ₐ[F] QuadraticAlgebra F (-1) 0 := by
      subst a b
      exact AlgEquiv.refl
    exact (QuadraticAlgebra.baseChangeEquiv F (-1 : K) 0).trans
      (shift _ _ (by simp) (by simp))
  rw [← norm_range_iff]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨Units.map e.toAlgHom.toMonoidHom x, Units.ext
      (Algebra.norm_eq_of_algEquiv e x.val)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨Units.map e.symm.toAlgHom.toMonoidHom x, Units.ext
      (Algebra.norm_eq_of_algEquiv e.symm x.val)⟩

variable {K : Type} [Field K] [NumberField K]

theorem rational_norm_twoSq (x y : K) : TwoSq (Algebra.norm ℚ (x^2 + y^2)) := by
  let _ : Fact (¬ IsSquare (-1 : ℚ)) := ⟨by
    rintro ⟨a, ha⟩
    nlinarith [sq_nonneg a]⟩
  let E := QuadraticAlgebra ℚ (-1) 0
  let L := QuadraticAlgebra K (algebraMap ℚ K (-1)) (algebraMap ℚ K 0)
  let _ : Algebra E L := QuadraticAlgebra.algebra K (-1 : ℚ) 0
  let t : L := ⟨x,y⟩
  have hn : Algebra.norm K t = x^2 + y^2 := by
    rw [quad_norm, QuadraticAlgebra.norm_def]
    simp only [t, map_neg, map_one, map_zero]
    ring
  rw [← hn, Algebra.norm_norm, ← Algebra.norm_norm (S := E)]
  exact ⟨_, _, gaussian_norm (Algebra.norm E t)⟩

theorem norm_congr_one (m : ℤ) (z : 𝓞 K) :
    m ∣ Algebra.norm ℤ (1 + (m : 𝓞 K) * z) - 1 := by
  classical
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  let f : ℤ →+* ℤ ⧸ Ideal.span {m} := Ideal.Quotient.mk _
  rw [← Ideal.mem_span_singleton]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f _ = 0
  have hm : f m = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [map_sub, map_one, Algebra.norm_eq_matrix_det b, map_add, map_one, map_mul,
    map_intCast, f.map_det]
  have hc : (m : ℤ ⧸ Ideal.span {m}) = 0 := by
    rw [← map_intCast f, Int.cast_id]
    exact hm
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  have hm' : (m : Matrix ι ι (ℤ ⧸ Ideal.span {m})) = 0 := by
    rw [← map_intCast (algebraMap (ℤ ⧸ Ideal.span {m})
      (Matrix ι ι (ℤ ⧸ Ideal.span {m}))), hc, map_zero]
  rw [map_add, map_one, map_mul, map_intCast, hm', zero_mul, add_zero, Matrix.det_one, sub_self]

open NumberField.InfinitePlace

theorem positive_norm (x : K) (h : ∀ f : K →+* ℝ, 0 < f x) (hx : x ≠ 0) :
    0 < Algebra.norm ℚ x := by
  classical
  have heq : (Algebra.norm ℚ x : ℂ) = ((|Algebra.norm ℚ x| : ℝ) : ℂ) := by
    rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, ← eq_ratCast (algebraMap ℚ ℂ),
      Algebra.norm_eq_prod_embeddings ℚ ℂ,
      ← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun f ↦ f x)
        (fun f ↦ f x) (by intro f; simp [RingHom.equivRatAlgHom_apply]),
      ← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun f ↦ f x), Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hf : (Finset.univ.filter fun f : K →+* ℂ ↦ InfinitePlace.mk f = v) =
        {v.embedding, ComplexEmbedding.conjugate v.embedding} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      conv_lhs => rhs; rw [← mk_embedding v]
      rw [mk_eq_iff, ComplexEmbedding.conjugate, star_involutive.eq_iff]
    rw [hf]
    by_cases hr : v.IsReal
    · have hv := InfinitePlace.isReal_iff.mp hr
      rw [ComplexEmbedding.isReal_iff.mp hv, Finset.insert_eq_of_mem (by simp),
        Finset.prod_singleton, hr.mult_eq_one, pow_one, ← norm_embedding_eq,
        ← hv.coe_embedding_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h _)]
    · have hn : v.embedding ≠ ComplexEmbedding.conjugate v.embedding := by
        rw [ne_eq, eq_comm, ← ComplexEmbedding.isReal_iff, ← InfinitePlace.isReal_iff]
        exact hr
      rw [Finset.prod_pair hn, ComplexEmbedding.conjugate_coe_eq,
        Complex.mul_conj', (not_isReal_iff_isComplex.mp hr).mult_eq_two,
        ← norm_embedding_eq, Complex.ofReal_pow]
  have hr : (Algebra.norm ℚ x : ℝ) = |(Algebra.norm ℚ x : ℝ)| := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_ratCast, Rat.cast_abs] using heq
  have hp : (0 : ℝ) < Algebra.norm ℚ x := by
    rw [hr]
    exact abs_pos.mpr (by exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hx))
  exact_mod_cast hp

end Sun24

end Norm

section Parity

namespace Sun24

-- Clearing both denominators adds only a square factor.
private theorem clear_norm_denominators (w : ℤ)
    (hw : ∃ x y : ℚ, (w : ℚ) = x ^ 2 + y ^ 2) :
    ∃ d : ℕ, d ≠ 0 ∧ ∃ a b : ℕ, w.natAbs * d ^ 2 = a ^ 2 + b ^ 2 := by
  obtain ⟨x, y, hxy⟩ := hw
  have hwq : 0 ≤ (w : ℚ) := by
    rw [hxy]
    positivity
  have hw0 : 0 ≤ w := by exact_mod_cast hwq
  refine ⟨x.den * y.den, mul_ne_zero x.den_ne_zero y.den_ne_zero,
    (x.num * y.den : ℤ).natAbs, (y.num * x.den : ℤ).natAbs, ?_⟩
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Int.natCast_natAbs,
    abs_of_nonneg hw0, sq_abs]
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [hxy, ← Rat.mul_den_eq_num x, ← Rat.mul_den_eq_num y]
  ring

private theorem even_norm_factor {w : ℤ} {p : ℕ}
    (hp : p ∈ w.natAbs.primeFactors) (hp4 : Nat.mod p 4 = 3)
    (hw : ∃ x y : ℚ, (w : ℚ) = x ^ 2 + y ^ 2) :
    Even (multiplicity p w.natAbs) := by
  obtain ⟨hprime, hdiv, hw0⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨d, hd, hrep⟩ := clear_norm_denominators w hw
  have hp' : p ∈ (w.natAbs * d ^ 2).primeFactors :=
    Nat.mem_primeFactors.mpr
      ⟨hprime, dvd_mul_of_dvd_left hdiv _, mul_ne_zero hw0 (pow_ne_zero 2 hd)⟩
  have hv := Nat.eq_sq_add_sq_iff.mp hrep p hp' hp4
  rw [Nat.padicValNat_def, Nat.multiplicity_mul hw0 (pow_ne_zero 2 hd),
    Nat.multiplicity_pow, Nat.even_add] at hv
  exact hv.mpr (even_two_mul _)

theorem norm_parity (n : ℚ)
    (hl : ∀ p : ℕ, p.Prime → Nat.ModEq 4 p 3 →
      ∃ (z : ℤ) (x y : ℚ), ¬ (p : ℤ) ∣ z ∧ (z : ℚ) = n * (x ^ 2 + y ^ 2))
    (m : ℤ) (hm : ∃ (k : ℕ) (h : ℤ), m = 2 ^ k * (4 * h + 1))
    (he : ∃ x y : ℚ, (m : ℚ) = n * (x ^ 2 + y ^ 2)) : 0 < n := by
  obtain ⟨k, h, hm⟩ := hm
  obtain ⟨x, y, hxy⟩ := he
  have hmabs : m.natAbs = 2 ^ k * (4 * h + 1).natAbs := by
    rw [hm, Int.natAbs_mul, Int.natAbs_pow]
    rfl
  have hcore : ∃ a b : ℕ, (4 * h + 1).natAbs = a ^ 2 + b ^ 2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro p hp hp4
    obtain ⟨hprime, hdiv, hc0⟩ := Nat.mem_primeFactors.mp hp
    have : Fact p.Prime := ⟨hprime⟩
    have hp2 : p ≠ 2 := by omega
    obtain ⟨z, u, v, hpz, hz⟩ := hl p hprime hp4
    have hnd : ¬ p ∣ z.natAbs := fun hd => hpz (Int.natCast_dvd.mpr hd)
    have hz0 : z.natAbs ≠ 0 := by
      intro hzero
      apply hnd
      rw [hzero]
      exact dvd_zero _
    have htwo : (2 : ℕ) ^ k ≠ 0 := by positivity
    have hpmz : p ∈ (m * z).natAbs.primeFactors := by
      rw [Int.natAbs_mul, hmabs, Nat.mem_primeFactors]
      exact ⟨hprime, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdiv _) _,
        mul_ne_zero (mul_ne_zero htwo hc0) hz0⟩
    -- The two representations supply a common square factor n² in the product.
    have hv := even_norm_factor hpmz hp4
      ⟨n * (x * u - y * v), n * (x * v + y * u), by
        rw [Int.cast_mul, hxy, hz]
        ring⟩
    rw [Int.natAbs_mul, hmabs, Nat.multiplicity_mul (mul_ne_zero htwo hc0) hz0,
      Nat.multiplicity_mul htwo hc0, multiplicity_prime_prime_pow k hp2,
      multiplicity_eq_zero_of_not_dvd hnd, zero_add, add_zero] at hv
    rwa [Nat.padicValNat_def]
  obtain ⟨a, b, hab⟩ := hcore
  have hpos : 0 < 4 * h + 1 := by
    by_contra! hn
    have hab' : |4 * h + 1| = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
      rw [← Int.natCast_natAbs, hab, Nat.cast_add, Nat.cast_pow, Nat.cast_pow]
    rw [abs_of_nonpos hn] at hab'
    have ha := Int.sq_emod_four (a : ℤ)
    have hb := Int.sq_emod_four (b : ℤ)
    omega
  have hmpos : 0 < m := by
    rw [hm]
    exact mul_pos (by positivity) hpos
  have hmq : 0 < (m : ℚ) := by exact_mod_cast hmpos
  rw [hxy] at hmq
  exact pos_of_mul_pos_left hmq (by positivity)

end Sun24

end Parity

section Approx

open NumberField IsDedekindDomain
open scoped NumberField

namespace Sun24

/-- Weak approximation in a finite product of completions at distinct prime ideals. -/
private theorem dense_finite_completions {K : Type} [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) [Finite S] :
    DenseRange (fun x : K => fun v : S => algebraMap K (v.1.adicCompletion K) x) := by
  let w (v : S) := (FinitePlace.mk v.1).val
  have hw (v : S) : (w v).IsNontrivial := by
    obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff v.1.asIdeal).mp v.1.ne_bot
    refine ⟨(a : K), ?_, ((FinitePlace.norm_lt_one_iff_mem K v.1 a).mpr ha).ne⟩
    exact (FaithfulSMul.algebraMap_eq_zero_iff (𝓞 K) K).not.mpr ha0
  have hsep : Pairwise fun v u : S => ¬(w v).IsEquiv (w u) := by
    intro v u hne heq
    apply hne
    apply Subtype.ext
    apply HeightOneSpectrum.ext
    apply SetLike.ext
    intro a
    rw [← FinitePlace.norm_lt_one_iff_mem K v.1, ← FinitePlace.norm_lt_one_iff_mem K u.1]
    exact heq.lt_one_iff (x := (a : K))
  let e (v : S) (x : WithAbs (w v)) := algebraMap K (v.1.adicCompletion K) x.ofAbs
  have hd (v : S) : DenseRange (e v) := by
    apply (v.1.denseRange_algebraMap K).mono
    rintro _ ⟨x, rfl⟩
    exact ⟨WithAbs.toAbs (w v) x, rfl⟩
  have hc (v : S) : Continuous (e v) := by
    suffices Isometry (e v) from this.continuous
    apply Isometry.of_dist_eq
    intro x y
    dsimp only [e]
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    rfl
  exact (DenseRange.piMap hd).comp (AbsoluteValue.denseRange_algebraMap_pi hw hsep)
    (Continuous.piMap hc)

/-- Approximate both coordinates in the open set where the scaled error has norm below one. -/
private theorem approx_norm_at_places {K : Type} [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) [Finite S] (d a m : K)
    (hl : ∀ v : S, ∃ x y : v.1.adicCompletion K,
      algebraMap K (v.1.adicCompletion K) a =
        algebraMap K (v.1.adicCompletion K) d * (x ^ 2 + y ^ 2)) :
    ∃ x y : K, ∀ v : S, v.1.valuation K ((d * (x ^ 2 + y ^ 2) - a) / m) ≤ 1 := by
  choose x y hxy using hl
  let V := (v : S) → v.1.adicCompletion K
  let e (v : S) := algebraMap K (v.1.adicCompletion K)
  let f (v : S) (p : V × V) := (e v d * (p.1 v ^ 2 + p.2 v ^ 2) - e v a) / e v m
  let U : Set (V × V) := ⋂ v : S, {p | ‖f v p‖ < 1}
  have hU : IsOpen U := by
    refine isOpen_iInter_of_finite fun v => isOpen_lt ?_ continuous_const
    dsimp only [f]
    fun_prop
  have hmem : (x, y) ∈ U := by
    refine Set.mem_iInter.mpr fun v => ?_
    change ‖f v (x, y)‖ < 1
    simp only [f, e, hxy v, sub_self, zero_div, norm_zero, zero_lt_one]
  have hd := dense_finite_completions S
  obtain ⟨⟨r, s⟩, hrs⟩ := (hd.prodMap hd).exists_mem_open hU ⟨_, hmem⟩
  refine ⟨r, s, fun v => ?_⟩
  have h : ‖e v ((d * (r ^ 2 + s ^ 2) - a) / m)‖ < 1 := by
    rw [map_div₀, map_sub, map_mul, map_add, map_pow, map_pow]
    exact Set.mem_iInter.mp hrs v
  rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation', ← Valued.toNormedField.norm_le_one_iff]
  exact h.le

/-- Local integrality at primes dividing m makes the denominator ideal coprime to m. -/
private theorem clear_local_denominator {K : Type} [Field K] [NumberField K]
    (m : 𝓞 K) (hm : m ≠ 0) (q : K)
    (hq : ∀ v : HeightOneSpectrum (𝓞 K), m ∈ v.asIdeal → v.valuation K q ≤ 1) :
    ∃ b c u : 𝓞 K, b + m * c = 1 ∧ (u : K) = (b : K) * q := by
  let D := (1 : Submodule (𝓞 K) K).colon {q}
  have hD (b : 𝓞 K) : b ∈ D ↔ ∃ u : 𝓞 K, (u : K) = (b : K) * q := by
    simp only [D, Submodule.mem_colon_singleton, Algebra.smul_def, Submodule.mem_one,
      RingOfIntegers.coe_eq_algebraMap]
  have hc : IsCoprime D (Ideal.span {m}) := by
    apply Ideal.coprime_of_no_prime_ge
    intro P hDP hmp hP
    have hmP : m ∈ P := hmp (Ideal.mem_span_singleton.mpr (dvd_refl m))
    have hP0 : P ≠ ⊥ := by
      intro he
      rw [he, Ideal.mem_bot] at hmP
      exact hm hmP
    let v : HeightOneSpectrum (𝓞 K) := ⟨P, hP, hP0⟩
    obtain ⟨a, b, hab⟩ := v.exists_primeCompl_mul_eq_of_integer q (hq v hmP)
    have hb : b.1 ∉ v.asIdeal := b.2
    exact hb (hDP ((hD b.1).mpr ⟨a, hab.symm.trans (mul_comm ..)⟩))
  obtain ⟨b, hb, t, ht, hbt⟩ := hc.exists
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ht
  obtain ⟨u, hu⟩ := (hD b).mp hb
  exact ⟨b, c, u, hbt, hu⟩

theorem integral_norm_approx {K : Type} [Field K] [NumberField K]
    (d : K) (a : 𝓞 K) (M : ℤ) (hM : M ≠ 0)
    (hl : ∀ v : HeightOneSpectrum (𝓞 K), (M : 𝓞 K) ∈ v.asIdeal →
      ∃ x y : v.adicCompletion K,
        algebraMap K (v.adicCompletion K) (a : K) =
          algebraMap K (v.adicCompletion K) d * (x ^ 2 + y ^ 2)) :
    ∃ (x y : K) (z : 𝓞 K), d * (x ^ 2 + y ^ 2) = (a : K) + (M : K) * (z : K) := by
  have hm : (M : 𝓞 K) ≠ 0 := Int.cast_ne_zero.mpr hM
  let S := {v : HeightOneSpectrum (𝓞 K) | (M : 𝓞 K) ∈ v.asIdeal}
  have hS : S.Finite := by
    simp only [S, ← Ideal.dvd_span_singleton]
    apply Ideal.finite_factors
    exact mt Ideal.span_singleton_eq_bot.mp hm
  let : Finite S := hS
  obtain ⟨x, y, hxy⟩ := approx_norm_at_places S d (a : K) (M : K) fun v => hl v.1 v.2
  let q := (d * (x ^ 2 + y ^ 2) - (a : K)) / (M : K)
  obtain ⟨b, c, u, hbc, hu⟩ := clear_local_denominator (M : 𝓞 K) hm q
    fun v hv => hxy ⟨v, hv⟩
  have hbcK : (b : K) + (M : K) * (c : K) = 1 := by
    simpa only [map_add, map_mul, map_intCast, map_one, RingOfIntegers.coe_eq_algebraMap]
      using congrArg (algebraMap (𝓞 K) K) hbc
  have hq : d * (x ^ 2 + y ^ 2) - (a : K) = q * (M : K) :=
    (div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hM : (M : K) ≠ 0)).symm
  refine ⟨(b : K) * x, (b : K) * y, b * u - c * (b + 1) * a, ?_⟩
  change d * (((b : K) * x) ^ 2 + ((b : K) * y) ^ 2) =
    (a : K) + (M : K) * ((b : K) * (u : K) - (c : K) * ((b : K) + 1) * (a : K))
  rw [hu]
  linear_combination (b : K) ^ 2 * hq + ((b : K) + 1) * (a : K) * hbcK

end Sun24

end Approx

section Obstruction

open NumberField IsDedekindDomain
open scoped NumberField

namespace Sun24

variable {K : Type} [Field K] [NumberField K]

def OddNorm (x : K) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∉ v.asIdeal →
    TwoSq (algebraMap K (v.adicCompletion K) x)

def EvenNorm (x : K) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal →
    TwoSq (algebraMap K (v.adicCompletion K) x)

def Compatible (u v : K) : Prop :=
  ∃ d : K, d ≠ 0 ∧ OddNorm d ∧ EvenNorm (d / v) ∧ ∀ f : K →+* ℝ, 0 < f (d / u)

theorem local_divide_norm {d a : K} (hd : d ≠ 0) (v : HeightOneSpectrum (𝓞 K))
    (h : TwoSq (algebraMap K (v.adicCompletion K) (a / d))) :
    ∃ x y : v.adicCompletion K, algebraMap K (v.adicCompletion K) a =
      algebraMap K (v.adicCompletion K) d * (x ^ 2 + y ^ 2) := by
  obtain ⟨x,y,hxy⟩ := h
  refine ⟨x,y,?_⟩
  rw [← hxy, ← map_mul, mul_div_cancel₀ _ hd]

omit [NumberField K] in
theorem odd_not_two {p : ℕ} (hp : Odd p) (v : HeightOneSpectrum (𝓞 K))
    (hv : (p : 𝓞 K) ∈ v.asIdeal) : (2 : 𝓞 K) ∉ v.asIdeal := by
  intro h2
  obtain ⟨r,hr⟩ := hp
  have haux : (p : 𝓞 K) - 2*r = 1 := by rw [hr]; push_cast; ring
  have h1 := v.asIdeal.sub_mem hv (v.asIdeal.mul_mem_right (r : 𝓞 K) h2)
  rw [haux] at h1
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

theorem odd_certificate {d : K} (hd : d ≠ 0) (ho : OddNorm d) (p : ℕ) (hp : Odd p) :
    ∃ (x y : K) (z : 𝓞 K), d * (x ^ 2 + y ^ 2) = 1 + (p : K) * (z : K) := by
  have h0 : (p : ℤ) ≠ 0 := by obtain ⟨r,hr⟩ := hp; omega
  have hh := integral_norm_approx d 1 p h0
  simp only [RingOfIntegers.coe_eq_algebraMap, map_one, Int.cast_natCast] at hh
  apply hh
  intro v hv
  apply local_divide_norm (a := 1) hd v
  rw [one_div, map_inv₀]
  exact (ho v (odd_not_two hp v hv)).inv

private theorem mult_transfer {d : K} (x y : K) (m : ℤ) (z : 𝓞 K)
    (he : d * (x ^ 2 + y ^ 2) = 1 + (m : K) * (z : K)) :
    ∃ (c : ℤ) (u v : ℚ), m ∣ c - 1 ∧ (c : ℚ) = Algebra.norm ℚ d * (u ^ 2 + v ^ 2) := by
  obtain ⟨u,v,h⟩ := rational_norm_twoSq x y
  refine ⟨_, u, v, norm_congr_one m z, ?_⟩
  rw [Algebra.coe_norm_int, ← h, ← map_mul, he]
  simp [RingOfIntegers.coe_eq_algebraMap]

theorem norm_sign {x b : K} (hx : x ≠ 0) (hb : b ≠ 0) (ho : OddNorm x)
    (hd : EvenNorm (x / b)) (sg : ℤ) (hs : sg = 1 ∨ sg = -1)
    (c : ℤ) (hc : ∃ (k : ℕ) (h : ℤ), c = 2^k * (4*h+1))
    (he : (c : ℚ) = sg * Algebra.norm ℚ b) :
    0 < (sg : ℚ) * Algebra.norm ℚ x := by
  have hfour : ∃ (m : ℤ) (u v : ℚ), 4 ∣ m - 1 ∧
      (m : ℚ) = Algebra.norm ℚ (x / b) * (u^2+v^2) := by
    obtain ⟨u,v,z,h⟩ := integral_norm_approx (x / b) 1 4 (by decide) (by
      intro w hw
      apply local_divide_norm (div_ne_zero hx hb) w
      rw [RingOfIntegers.coe_eq_algebraMap, map_one, one_div, map_inv₀]
      apply TwoSq.inv
      apply hd w
      have hm : (2 : 𝓞 K) * 2 ∈ w.asIdeal := by
        rw [show (2 : 𝓞 K) * 2 = 4 by norm_num]
        simpa using hw
      exact (w.isPrime.mem_or_mem hm).elim id id)
    exact mult_transfer u v 4 z (by simpa using h)
  obtain ⟨m,u,v,hm,hm'⟩ := hfour
  apply norm_parity _ _ (c * m)
  · obtain ⟨k,j,rfl⟩ := hc
    obtain ⟨t,ht⟩ := hm
    rw [show m = 4*t+1 by omega]
    exact ⟨k,4*j*t+j+t,by ring⟩
  · refine ⟨u,v,?_⟩
    rw [Int.cast_mul, he, hm', div_eq_mul_inv, map_mul, Algebra.norm_inv]
    have hnb : Algebra.norm ℚ b ≠ 0 := Algebra.norm_ne_zero_iff.mpr hb
    field_simp
  · intro p hprime h3
    have hodd : Odd p := by
      apply hprime.odd_of_ne_two
      intro hp
      subst p
      exact absurd h3 (by decide)
    obtain ⟨r,s,z,h⟩ := odd_certificate hx ho p hodd
    obtain ⟨j,a,b',hj,hj'⟩ :=
      mult_transfer (d := x) r s p z (by simpa using h)
    have hnj : ¬ (p : ℤ) ∣ j := by
      intro hdj
      have he1 : (p : ℤ) ∣ 1 := by
        simpa using dvd_sub hdj hj
      exact hprime.ne_one (Nat.eq_one_of_dvd_one (by exact_mod_cast he1))
    refine ⟨sg*j,a,b',?_,?_⟩
    · rcases hs with rfl|rfl <;> simpa using hnj
    · rw [Int.cast_mul, hj', mul_assoc]

theorem no_arch_only {u : K} (hu : Algebra.norm ℚ u < 0) : ¬ Compatible u 1 := by
  rintro ⟨d,hd,ho,he,hr⟩
  have hu0 : u ≠ 0 := Algebra.norm_ne_zero_iff.mp hu.ne
  have hp := positive_norm (d/u) hr (div_ne_zero hd hu0)
  have hq := norm_sign hd one_ne_zero ho he 1 (.inl rfl) 1 ⟨0,0,by norm_num⟩ (by simp)
  rw [div_eq_mul_inv, map_mul, Algebra.norm_inv, ← div_eq_mul_inv] at hp
  norm_num at hq
  exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos hq.le hu.le)) hp

theorem no_dyadic_only {b : K} (hb : b ≠ 0) (c : ℤ)
    (hc : ∃ (k : ℕ) (h : ℤ), c = 2^k * (4*h+1))
    (he : (c : ℚ) = -Algebra.norm ℚ b) : ¬ Compatible 1 b := by
  rintro ⟨d,hd,ho,hv,hr⟩
  have hp := positive_norm (d/1) hr (div_ne_zero hd one_ne_zero)
  have hq := norm_sign hd hb ho hv (-1) (.inr rfl) c hc (by simpa using he)
  simp only [div_one] at hp
  norm_num at hq
  exact (not_lt_of_ge hp.le) hq

end Sun24

end Obstruction

section Selection

open Polynomial NumberField IsDedekindDomain
open scoped NumberField

namespace Sun24

theorem core_shift (D : ℕ)
    (hD : ∃ h : ℕ, Odd h ∧ (D = 2*h ∨ D = 8*h)) :
    ∃ (A : ℤ) (e : ℕ) (j : ℤ), (∃ k : ℕ, A = 2^k) ∧
      e ≤ 3 ∧ (D : ℤ) - A^4 = 2^e * (4*j+1) := by
  obtain ⟨h,⟨l,hl⟩,hf⟩ := hD
  rcases hf with rfl|rfl
  · refine ⟨1,0,l,⟨0,by norm_num⟩,by decide,?_⟩
    rw [hl]
    push_cast
    ring
  · obtain ⟨r,hr⟩ : ∃ r : ℕ, l = 2*r ∨ l = 2*r+1 := ⟨l/2, by omega⟩
    rcases hr with rfl|rfl
    · refine ⟨4,3,(r : ℤ)-8,⟨2,by norm_num⟩,by decide,?_⟩
      rw [hl]
      push_cast
      ring
    · refine ⟨2,3,r,⟨1,by norm_num⟩,by decide,?_⟩
      rw [hl]
      push_cast
      ring

variable {K : Type} [Field K] [NumberField K]

theorem patch_parameters (B : PowerBasis ℚ K) (D A : ℤ) (e : ℕ) (j : ℤ)
    (hD : 0 < D) (hp : minpoly ℚ B.gen = X ^ 4 - C (D : ℚ))
    (hDA : D - A^4 = 2^e * (4*j + 1))
    (patch : ∀ u v : K, u ≠ 0 → v ≠ 0 → ¬ Compatible u 1 → ¬ Compatible 1 v →
      Compatible u v) :
    Compatible B.gen ((B.gen - (A : K))^7) := by
  have hu : Algebra.norm ℚ B.gen < 0 := by
    have hz : Algebra.norm ℚ B.gen = -(D : ℚ) := by simpa using quartic_norm B D hp 0
    rw [hz]
    exact neg_neg_of_pos (by exact_mod_cast hD)
  have hz : D - A^4 ≠ 0 := by
    rw [hDA]
    exact mul_ne_zero (by positivity) (by omega)
  have hv : ((B.gen - (A : K))^7) ≠ 0 := by
    apply pow_ne_zero
    apply (Algebra.norm_ne_zero_iff (R := ℚ)).mp
    rw [quartic_norm B D hp]
    exact_mod_cast (show A^4 - D ≠ 0 by omega)
  refine patch _ _ (Algebra.norm_ne_zero_iff.mp hu.ne) hv (no_arch_only hu) ?_
  apply no_dyadic_only hv ((D-A^4)^7)
  · have hc : (4*j+1)^7 ≡ 1 [ZMOD 4] := by
      have h1 : (4*j+1) ≡ 1 [ZMOD 4] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-j, by ring⟩
      simpa using h1.pow 7
    obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp hc.symm
    rw [hDA, mul_pow, ← pow_mul]
    exact ⟨e*7, q, by rw [show 4*q+1 = (4*j+1)^7 by omega]⟩
  · rw [map_pow, quartic_norm B D hp]
    push_cast
    ring

private theorem scaled_nonzero (d : K) (M : ℤ) (hM : M ≠ 0)
    (a : 𝓞 K)
    (h : ∃ (x y : K) (z : 𝓞 K), d*(x^2+y^2) = (a : K) + (M : K)*(z : K)) :
    ∃ (x y : K) (z : 𝓞 K), x^2+y^2 ≠ 0 ∧
      d*(x^2+y^2) = (a : K) + (M : K)*(z : K) := by
  obtain ⟨x,y,z,he⟩ := h
  by_cases hn : x^2+y^2 = 0
  · rw [hn,mul_zero] at he
    obtain ⟨p,q,hq,hpq⟩ := IsFractionRing.div_surjective (𝓞 K) d
    have hq' : (q : K) ≠ 0 := by
      exact (FaithfulSMul.algebraMap_eq_zero_iff (𝓞 K) K).not.mpr
        (nonZeroDivisors.ne_zero hq)
    have hdp : d * (q : K) = p := ((div_eq_iff hq').mp hpq).symm
    refine ⟨(M : K)*q, 0, z + (M : 𝓞 K)*p*q, ?_, ?_⟩
    · rw [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
      exact pow_ne_zero _ (mul_ne_zero (Int.cast_ne_zero.mpr hM) hq')
    · simp only [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_intCast]
      linear_combination ((M : K)^2*(q : K)) * hdp + he
  exact ⟨x,y,z,hn,he⟩

private theorem image_unit (v : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K)
    (ha : a ∉ v.asIdeal) :
    IsUnit (algebraMap (𝓞 K) (v.adicCompletionIntegers K) a) := by
  rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one,
    HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact v.valuation_eq_one_iff_notMem.mpr ha

theorem integral_seed (t : 𝓞 K) (D A : ℤ) (hD : 0 < D)
    (hA : ∃ k : ℕ, A = 2^k) (ht : t^4 = (D : 𝓞 K))
    (hc : Compatible (t : K) (((t : K) - (A : K))^7))
    (unitNorm : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∉ v.asIdeal →
      ∀ a : v.adicCompletionIntegers K, IsUnit a → TwoSq (a : v.adicCompletion K)) :
    ∃ z : 𝓞 K, let w := ((t : K) - (A : K))^7 + (2:K)^50 * D^4 * (z : K)
               w ≠ 0 ∧ OddNorm w ∧ ∀ f : K →+* ℝ, 0 < f (t : K) * f w := by
  obtain ⟨d,hd,ho,hv,hr⟩ := hc
  let M : ℤ := 2 ^ 50 * D^4
  let a : 𝓞 K := (t - (A : 𝓞 K))^7
  have hm : M ≠ 0 := by unfold M; positivity
  have hl (v : HeightOneSpectrum (𝓞 K)) (h : (M : 𝓞 K) ∈ v.asIdeal) :
      TwoSq (algebraMap K (v.adicCompletion K) ((a : K)/d)) := by
    by_cases h2 : (2 : 𝓞 K) ∈ v.asIdeal
    · have hi := (hv v h2).inv
      rw [← map_inv₀, inv_div] at hi
      simpa only [a, RingOfIntegers.coe_eq_algebraMap, map_pow, map_sub,
        map_intCast] using hi
    have hDt : (D : 𝓞 K) ∈ v.asIdeal := by
      simp only [M, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at h
      exact v.isPrime.mem_of_pow_mem 4 ((v.isPrime.mem_or_mem h).resolve_left
        (fun h' ↦ h2 (v.isPrime.mem_of_pow_mem 50 h')))
    have ha : a ∉ v.asIdeal := by
      intro hh
      have ht' := v.isPrime.mem_of_pow_mem 4 (ht.symm ▸ hDt : t^4 ∈ v.asIdeal)
      have ha' := v.asIdeal.sub_mem ht' (v.isPrime.mem_of_pow_mem 7 hh)
      rw [sub_sub_cancel] at ha'
      obtain ⟨k,hk⟩ := hA
      rw [hk, Int.cast_pow, Int.cast_ofNat] at ha'
      exact h2 (v.isPrime.mem_of_pow_mem _ ha')
    rw [map_div₀]
    exact (unitNorm v h2 _ (image_unit v a ha)).div (ho v h2)
  obtain ⟨x,y,z,hn,he⟩ := scaled_nonzero d M hm a
    (integral_norm_approx d a M hm fun v h ↦ local_divide_norm hd v (hl v h))
  have he' : d * (x^2+y^2) =
      ((t : K) - (A : K))^7 + (2:K)^50 * D^4 * (z : K) := by
    simpa only [M,a,RingOfIntegers.coe_eq_algebraMap,map_sub,map_pow,map_intCast,
      Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using he
  refine ⟨z,?_⟩
  dsimp only
  rw [← he']
  refine ⟨mul_ne_zero hd hn, ?_, ?_⟩
  · intro v h2
    rw [map_mul]
    exact (ho v h2).mul ((show TwoSq (x^2+y^2) from ⟨x,y,rfl⟩).map _)
  · intro f
    have hpos := hr f
    rw [map_div₀] at hpos
    have hxy : 0 < f (x^2+y^2) := by
      refine lt_of_le_of_ne ?_ (fun h ↦ hn (f.injective (h.symm.trans (map_zero f).symm)))
      rw [map_add,map_pow,map_pow]
      positivity
    have htd : 0 < f (t : K) * f d := by
      rw [mul_comm, mul_pos_iff]
      exact div_pos_iff.mp hpos
    rw [map_mul, ← mul_assoc]
    exact mul_pos htd hxy

end Sun24

end Selection

section Local

namespace Sun24

open NumberField IsDedekindDomain IsLocalRing Polynomial
open scoped NumberField

section LocalAlgebra

-- The sets of possible limits are nested compact cosets.
open scoped Pointwise in
private theorem complete_of_compact (R : Type) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    [CompactSpace R] : IsAdicComplete (maximalIdeal R) R where
  prec' f hf := by
    let S (n : ℕ) : Set R := f n +ᵥ ((maximalIdeal R ^ n : Ideal R) : Set R)
    have hsub (n : ℕ) : S (n + 1) ⊆ S n := by
      apply (Set.vadd_set_subset_vadd_set_iff.mpr (Ideal.pow_le_pow_right n.le_succ)).trans
      simpa [S] using (hf n.le_succ).symm
    have hc (n : ℕ) : IsClosed (S n) :=
      (IsNoetherianRing.isClosed_ideal (maximalIdeal R ^ n)).vadd (f n)
    obtain ⟨x, hx⟩ := (hc 0).isCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      S hsub (by simp [S]) hc
    refine ⟨x, fun n ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := Set.mem_iInter.mp hx n
    simpa [SModEq.sub_mem] using hy

variable {R : Type} [CommRing R] [IsLocalRing R] [HenselianRing R (maximalIdeal R)]

-- One monic equation suffices in both residue characteristics.
private theorem lift_quadratic (a b : R) (x : ResidueField R)
    (hx : x ^ 2 + residue R b * x = residue R a) (hd : 2 * x + residue R b ≠ 0) :
    ∃ t : R, t ^ 2 + b * t = a := by
  obtain ⟨r, hr⟩ := residue_surjective x
  let f : R[X] := X ^ 2 + (C b * X - C a)
  have hm : f.Monic := by
    apply monic_X_pow_add
    exact lt_of_le_of_lt (degree_sub_le _ _)
      (max_lt (lt_of_le_of_lt (degree_C_mul_X_le b) (by norm_num))
        (lt_of_le_of_lt degree_C_le (by norm_num)))
  have hf : f.eval r ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp only [f, eval_add, eval_pow, eval_X, eval_sub, eval_mul, eval_C,
      map_add, map_pow, map_sub, map_mul, hr, ← add_sub_assoc, hx, sub_self]
  have hu : IsUnit (residue R (f.derivative.eval r)) := by
    rw [isUnit_iff_ne_zero]
    simpa only [f, map_add, derivative_X_sq, map_sub, derivative_C_mul_X, derivative_C,
      sub_zero, eval_add, eval_mul, eval_C, eval_X, eval_ofNat, map_mul, map_ofNat, hr] using hd
  obtain ⟨t, ht, _⟩ := HenselianRing.is_henselian (I := maximalIdeal R) f hm r hf hu
  refine ⟨t, ?_⟩
  simpa only [IsRoot.def, f, eval_add, eval_pow, eval_X, eval_sub, eval_mul,
    eval_C, ← add_sub_assoc, sub_eq_zero] using ht

private theorem lift_square (h2 : (2 : ResidueField R) ≠ 0)
    (a : R) (x : ResidueField R) (hx : x ^ 2 = residue R a) (hne : x ≠ 0) :
    ∃ t : R, t ^ 2 = a := by
  simpa only [zero_mul, add_zero] using
    lift_quadratic a 0 x (by simpa using hx) (by simpa using mul_ne_zero h2 hne)

private theorem finite_sum_squares {F : Type} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    ∃ x y : F, x ≠ 0 ∧ x ^ 2 + y ^ 2 = a := by
  let := Fintype.ofFinite F
  have hchar : ringChar F ≠ 2 := by
    intro h
    apply h2
    simpa only [Nat.cast_ofNat] using (ringChar.spec F 2).mpr (by rw [h])
  obtain ⟨x, y, h⟩ := FiniteField.exists_root_sum_quadratic
    (degree_X_pow 2) (degree_X_pow_sub_C two_pos a) (FiniteField.odd_card_of_char_ne_two hchar)
  simp only [eval_pow, eval_X, eval_sub, eval_C, ← add_sub_assoc, sub_eq_zero] at h
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by
      intro hy
      apply ha
      simpa [hx, hy] using h.symm
    exact ⟨y, x, hy, (add_comm _ _).trans h⟩
  exact ⟨x, y, hx, h⟩

private theorem unit_sum_squares [Finite (ResidueField R)] (h2 : (2 : ResidueField R) ≠ 0)
    (a : R) (ha : IsUnit a) : ∃ u w : R, a = u ^ 2 + w ^ 2 := by
  obtain ⟨x, y, hx, h⟩ := finite_sum_squares h2 (residue R a)
    ((residue_ne_zero_iff_isUnit a).mpr ha)
  obtain ⟨w, hw⟩ := residue_surjective y
  have hsq : x ^ 2 = residue R (a - w ^ 2) := by
    rw [map_sub, map_pow, hw, ← h, add_sub_cancel_right]
  obtain ⟨u, hu⟩ := lift_square h2 _ x hsq hx
  exact ⟨u, w, by rw [hu, sub_add_cancel]⟩

private theorem dyadic_square (h2 : (2 : ResidueField R) = 0) (a : R) :
    ∃ x : R, 1 + 8 * a = x ^ 2 := by
  obtain ⟨t, ht⟩ := lift_quadratic (2 * a) 1 0
    (by rw [map_mul, map_ofNat, h2]; ring) (by simp)
  refine ⟨1 + 2 * t, ?_⟩
  linear_combination -4 * ht

private theorem split_identity {F : Type} [Field F] [CharZero F] (i a : F)
    (hi : i ^ 2 = -1) : ∃ x y : F, a = x ^ 2 + y ^ 2 := by
  refine ⟨(a + 1) / 2, i * ((a - 1) / 2), ?_⟩
  rw [mul_pow, hi]
  ring

end LocalAlgebra

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

private theorem residue_base_ne_zero (a : 𝓞 K) :
    residue (v.adicCompletionIntegers K) (algebraMap (𝓞 K) (v.adicCompletionIntegers K) a) ≠ 0 ↔
      a ∉ v.asIdeal := by
  rw [residue_ne_zero_iff_isUnit, HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  change Valued.v ((algebraMap (𝓞 K) K a : K) : v.adicCompletion K) = 1 ↔ _
  rw [v.valuedAdicCompletion_eq_valuation', v.valuation_eq_one_iff_notMem]

theorem residue_two_ne_zero :
    (2 : ResidueField (v.adicCompletionIntegers K)) ≠ 0 ↔ (2 : 𝓞 K) ∉ v.asIdeal := by
  simpa only [map_ofNat] using residue_base_ne_zero v 2

-- Approximate an integral element first in K and then in the global integer ring.
set_option maxHeartbeats 300000 in
private theorem approximate_integer (x : v.adicCompletionIntegers K) :
    ∃ a : 𝓞 K, Valued.v ((algebraMap (𝓞 K) K a : v.adicCompletion K) - x.val) < 1 := by
  have ho : IsOpen {z : v.adicCompletion K | Valued.v.restrict (z - x.val) < 1} :=
    (Valued.isOpen_ball (v.adicCompletion K) 1).preimage
      (show Continuous (fun z : v.adicCompletion K ↦ z - x.val) from continuous_id.sub continuous_const)
  obtain ⟨k, hk⟩ := (v.denseRange_algebraMap K).exists_mem_open ho ⟨x.val, by simp⟩
  change Valued.v.restrict ((k : v.adicCompletion K) - x.val) < 1 at hk
  rw [Valuation.restrict_lt_one_iff] at hk
  have hint : v.valuation K k ≤ 1 := by
    rw [← v.valuedAdicCompletion_eq_valuation']
    simpa only [sub_add_cancel] using Valued.v.map_add_le hk.le
      (show Valued.v x.val ≤ 1 from x.property)
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hint 1
  have hclose : Valued.v ((algebraMap (𝓞 K) K a : v.adicCompletion K) -
      (k : v.adicCompletion K)) < 1 := by
    rw [← v.valuedAdicCompletion_eq_valuation'] at ha
    change Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a - k)) < 1 at ha
    rw [map_sub] at ha
    exact ha
  refine ⟨a, ?_⟩
  simpa only [sub_add_sub_cancel] using Valued.v.map_add_lt hclose hk

private theorem finite_residue : Finite (ResidueField (v.adicCompletionIntegers K)) := by
  let f := (residue (v.adicCompletionIntegers K)).comp
    (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
  have hker : ∀ a ∈ v.asIdeal, f a = 0 := by
    intro a ha
    exact not_ne_iff.mp fun h ↦ (residue_base_ne_zero v a).mp h ha
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := residue_surjective y
    obtain ⟨a, ha⟩ := approximate_integer v x
    refine ⟨a, ?_⟩
    rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact (Valuation.mem_maximalIdeal_iff (v.adicCompletion K) Valued.v
      (a := algebraMap (𝓞 K) (v.adicCompletionIntegers K) a - x)).mpr ha
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  exact Finite.of_surjective _ (Ideal.Quotient.lift_surjective_of_surjective v.asIdeal hker hsurj)

theorem completion_henselian :
    HenselianRing (v.adicCompletionIntegers K) (maximalIdeal (v.adicCompletionIntegers K)) := by
  have : CompactSpace (v.adicCompletionIntegers K) :=
    (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
      (K := v.adicCompletion K)).mpr
        ⟨(Valued.isClosed_integer (v.adicCompletion K)).isComplete.completeSpace_coe,
          inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers K)), finite_residue v⟩
  have := complete_of_compact (v.adicCompletionIntegers K)
  infer_instance

theorem odd_unit_norm (h2 : (2 : 𝓞 K) ∉ v.asIdeal) (a : v.adicCompletionIntegers K)
    (ha : IsUnit a) :
    ∃ x y : v.adicCompletion K, (a : v.adicCompletion K) = x ^ 2 + y ^ 2 := by
  have := completion_henselian v
  have := finite_residue v
  obtain ⟨x, y, h⟩ := unit_sum_squares ((residue_two_ne_zero v).mpr h2) a ha
  refine ⟨x, y, ?_⟩
  simpa only [map_add, map_pow, ValuationSubring.subtype_apply] using
    congrArg (v.adicCompletionIntegers K).subtype h

theorem eight_square (h2 : (2 : 𝓞 K) ∈ v.asIdeal) (a : v.adicCompletionIntegers K) :
    ∃ x : v.adicCompletion K, 1 + 8 * (a : v.adicCompletion K) = x ^ 2 := by
  have := completion_henselian v
  have hz : (2 : ResidueField (v.adicCompletionIntegers K)) = 0 :=
    not_ne_iff.mp fun h ↦ (residue_two_ne_zero v).mp h h2
  obtain ⟨x, h⟩ := dyadic_square hz a
  refine ⟨x, ?_⟩
  simpa only [map_add, map_one, map_mul, map_ofNat, map_pow, ValuationSubring.subtype_apply] using
    congrArg (v.adicCompletionIntegers K).subtype h

theorem split_norm (h : ∃ i : ResidueField (v.adicCompletionIntegers K), i ^ 2 = -1)
    (h2 : (2 : 𝓞 K) ∉ v.asIdeal) (a : v.adicCompletion K) :
    ∃ x y : v.adicCompletion K, a = x ^ 2 + y ^ 2 := by
  have := completion_henselian v
  obtain ⟨i, hi⟩ := h
  have hne : i ≠ 0 := by
    intro he
    simp [he] at hi
  obtain ⟨j, hj⟩ := lift_square ((residue_two_ne_zero v).mpr h2) (-1) i (by simpa using hi) hne
  let : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  apply split_identity (j : v.adicCompletion K) a
  simpa only [map_pow, map_neg, map_one, ValuationSubring.subtype_apply] using
    congrArg (v.adicCompletionIntegers K).subtype hj

end Sun24

end Local

section Seed

open NumberField IsDedekindDomain Polynomial
open scoped NumberField

namespace Sun24

variable {K : Type} [Field K] [NumberField K]

private theorem integral_polynomial (B : PowerBasis ℚ K) (D A : ℤ)
    (hp : minpoly ℚ B.gen = X ^ 4 - C (D : ℚ)) (z : 𝓞 K) :
    ∃ s u : Polynomial ℤ, s.natDegree ≤ 3 ∧ u.natDegree ≤ 3 ∧
      (C (2^42 : ℤ) ∣ s + (X^4 - C D) * u - (X - C A)^7) ∧
      (D ∣ s.eval 0 - (-A)^7) ∧
      aeval B.gen s = (B.gen - (A : K))^7 + (2:K)^50 * D^4 * (z : K) := by
  let P := X^4 - C D
  let Q := (X - C A)^7
  have hmon : P.Monic := monic_X_pow_sub_C _ (by decide)
  have hdeg : P.natDegree = 4 := by rw [show P = X^4 - C D by rfl, natDegree_X_pow_sub_C]
  have hn : P ≠ 1 := by
    intro hc
    rw [hc, natDegree_one] at hdeg
    exact absurd hdeg (by decide)
  obtain ⟨f,hf⟩ := quartic_order B D hp z
  let v := modByMonic f P
  let r := modByMonic Q P
  let u := divByMonic Q P
  let s := r + C (2^42 * D) * v
  have hd (q : Polynomial ℤ) : (modByMonic q P).natDegree ≤ 3 := by
    have hh := natDegree_modByMonic_lt q hmon hn
    rw [hdeg] at hh
    exact Nat.le_of_lt_succ hh
  have he : r + P * u = Q := modByMonic_add_div Q P
  have hr : r.eval 0 + (-D) * u.eval 0 = (-A)^7 := by
    simpa [P,Q] using congrArg (eval 0) he
  refine ⟨s,u,?_,?_,?_,?_,?_⟩
  · apply (natDegree_add_le _ _).trans
    exact max_le (hd Q) ((natDegree_C_mul_le _ v).trans (hd f))
  · rw [show u = divByMonic Q P by rfl, natDegree_divByMonic Q hmon, hdeg]
    unfold Q
    rw [natDegree_pow, natDegree_X_sub_C]
  · refine ⟨C D * v, ?_⟩
    change r + C (2 ^ 42 * D) * v + P*u - Q = _
    rw [← he, map_mul]
    ring
  · refine ⟨u.eval 0 + 2^42*v.eval 0, ?_⟩
    unfold s
    rw [eval_add, eval_mul, eval_C]
    linear_combination hr
  · have unmod (q : Polynomial ℤ) : aeval B.gen (modByMonic q P) = aeval B.gen q := by
      have h0 : aeval B.gen P = 0 := by
        simp [P,(quartic_properties B D hp).2.1]
      rw [modByMonic_eq_sub_mul_div, map_sub, map_mul, h0, zero_mul, sub_zero]
    change aeval B.gen (modByMonic Q P + C (2^42 * D) * modByMonic f P) = _
    rw [map_add, map_mul, unmod, unmod, hf, aeval_C]
    unfold Q
    rw [map_pow, map_sub, aeval_X, aeval_C]
    simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    congr 1
    ring

theorem get_seed (B : PowerBasis ℚ K) (D A : ℤ) (hD : 0 < D)
    (hA : ∃ k : ℕ, A = 2^k)
    (hp : minpoly ℚ B.gen = X ^ 4 - C (D : ℚ))
    (hc : Compatible B.gen ((B.gen - (A : K))^7)) :
    ∃ s u : Polynomial ℤ, s.natDegree ≤ 3 ∧ u.natDegree ≤ 3 ∧
      (C (2^42 : ℤ) ∣ s + (X^4 - C D) * u - (X - C A)^7) ∧
      (D ∣ s.eval 0 - (-A)^7) ∧
      aeval B.gen s ≠ 0 ∧ OddNorm (aeval B.gen s) ∧
      ∀ x : ℝ, x^4 = (D : ℝ) → 0 < x * aeval x s := by
  obtain ⟨-,h4,hint⟩ := quartic_properties B D hp
  let t : 𝓞 K := ⟨B.gen,hint⟩
  have ht : t^4 = (D : 𝓞 K) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [map_pow,map_intCast]
    exact h4
  obtain ⟨z,hz,ho,hr⟩ := integral_seed t D A hD hA ht hc (fun v => odd_unit_norm v)
  obtain ⟨s,u,hs,hu,h2,hd,he⟩ := integral_polynomial B D A hp z
  refine ⟨s,u,hs,hu,h2,hd,by rw [he]; exact hz,by rw [he]; exact ho,?_⟩
  intro x hx
  obtain ⟨φ,rfl⟩ := quartic_embedding B D hp x hx
  rw [show aeval (φ B.gen) s = φ (aeval B.gen s) from
    aeval_algHom_apply φ.toIntAlgHom _ _, he]
  exact hr φ

end Sun24

end Seed

section Lift

open Polynomial IsLocalRing

namespace Sun24

theorem eval_integer_map {R S : Type} [CommRing R] [CommRing S]
    [Algebra ℤ R] [Algebra ℤ S] (f : R →+* S)
    (x : R) (g : Polynomial ℤ) : aeval (f x) g = f (aeval x g) := by
  simpa only [Polynomial.map_id] using
    (map_aeval_eq_aeval_map (φ := RingHom.id ℤ) (ψ := f) (Subsingleton.elim _ _) g x).symm

private theorem lift_fourth {R : Type} [CommRing R] [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] (D : ℤ) (a : R)
    (h2 : (2 : ResidueField R) ≠ 0) (ha : residue R a ≠ 0)
    (hp : residue R a ^ 4 = (D : ResidueField R)) :
    ∃ b : R, b ^ 4 = D ∧ residue R b = residue R a := by
  let f : Polynomial R := X ^ 4 - C (D : R)
  have hmem : f.eval a ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp [f,hp]
  have hunit : IsUnit (residue R (f.derivative.eval a)) := by
    have h4 : (4 : ResidueField R) ≠ 0 := by
      rw [show (4 : ResidueField R) = 2 * 2 by norm_num]
      exact mul_ne_zero h2 h2
    rw [isUnit_iff_ne_zero]
    simpa only [f, derivative_sub, derivative_X_pow, derivative_C, sub_zero,
      eval_mul, eval_ofNat, eval_pow, eval_X, map_mul, map_ofNat, map_pow, Nat.cast_ofNat,
      show 4 - 1 = (3 : ℕ) by decide] using mul_ne_zero h4 (pow_ne_zero 3 ha)
  obtain ⟨b,hb,hba⟩ := HenselianRing.is_henselian (I := maximalIdeal R)
    f (monic_X_pow_sub_C _ (by decide)) a hmem hunit
  refine ⟨b,?_,?_⟩
  · simpa [IsRoot.def, f, sub_eq_zero] using hb
  · rwa [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]

private theorem local_quotient {R : Type} [CommRing R] [IsLocalRing R]
    (a b : R) (g : Polynomial ℤ) (hg : aeval a g = 0)
    (hd : aeval (residue R a) g.derivative = 1)
    (hab : residue R b = residue R a) :
    ∃ u : R, IsUnit u ∧ aeval b g = (b-a)*u := by
  let f := g.map (algebraMap ℤ R)
  have hf : f.IsRoot a := by
    rw [IsRoot.def, show f = g.map (algebraMap ℤ R) by rfl, eval_map]
    exact hg
  obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr hf
  refine ⟨q.eval b,?_,?_⟩
  · have hu : residue R (f.derivative.eval a) = 1 := by
      rw [show f = g.map (algebraMap ℤ R) by rfl, derivative_map, eval_map]
      exact (eval_integer_map (residue R) a g.derivative).symm.trans hd
    rw [hq, derivative_mul, derivative_sub, derivative_X, derivative_C] at hu
    simp only [sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C,
      sub_self, zero_mul, add_zero] at hu
    rw [← residue_ne_zero_iff_isUnit, ← eval₂_at_apply, hab, eval₂_at_apply, hu]
    exact one_ne_zero
  · change eval₂ (algebraMap ℤ R) b g = _
    rw [← eval_map, ← show f = g.map (algebraMap ℤ R) by rfl, hq, eval_mul, eval_sub, eval_X, eval_C]

private theorem integral_odd_case {L : Type} [Field L] [Algebra ℤ L] (R : ValuationSubring L)
    [HenselianRing R (maximalIdeal R)] (D : ℤ) (g : Polynomial ℤ) (a : R)
    (h2 : (2 : ResidueField R) ≠ 0)
    (hunit : ∀ u : R, IsUnit u → TwoSq (u : L))
    (hsimple : ∀ x : ResidueField R, x^4 = D → aeval x g = 0 →
      x ≠ 0 ∧ aeval x g.derivative = 1)
    (hroot : ∀ b : L, b^4 = D → TwoSq (aeval b g)) (hg : aeval a g = 0) :
    TwoSq ((D : L) - (a : L)^4) := by
  by_cases hu : IsUnit ((D : R) - a ^ 4)
  · have h := hunit _ hu
    change TwoSq (R.subtype ((D : R) - a^4)) at h
    rw [map_sub, map_pow, map_intCast] at h
    exact h
  have ha : residue R a ^ 4 = (D : ResidueField R) := by
    rw [← residue_ne_zero_iff_isUnit, not_not, map_sub, map_pow, map_intCast,
      sub_eq_zero] at hu
    exact hu.symm
  obtain ⟨hn,hd⟩ := hsimple _ ha (by rw [eval_integer_map (residue R), hg, map_zero])
  obtain ⟨b,hb,he⟩ := lift_fourth D a h2 hn ha
  obtain ⟨u,hu,hg'⟩ := local_quotient a b g hg hd he
  have hb' : (R.subtype b)^4 = (D : L) := by rw [← map_pow, hb, map_intCast]
  have hx := hroot _ hb'
  rw [eval_integer_map, hg', map_mul] at hx
  have hy := hx.div (hunit _ hu)
  have hnu : R.subtype u ≠ 0 := (hu.map R.subtype).ne_zero
  change TwoSq (R.subtype (b - a) * R.subtype u / R.subtype u) at hy
  rw [mul_div_cancel_right₀ _ hnu] at hy
  have hunit' : IsUnit ((b+a)*(b^2+a^2)) := by
    rw [← residue_ne_zero_iff_isUnit, map_mul, map_add, map_add, map_pow, map_pow, he,
      ← two_mul, ← two_mul]
    exact mul_ne_zero (mul_ne_zero h2 hn) (mul_ne_zero h2 (pow_ne_zero _ hn))
  have hprod := hy.mul (hunit _ hunit')
  change TwoSq (R.subtype (b - a) * R.subtype ((b+a)*(b^2+a^2))) at hprod
  rw [← map_mul, show (b-a)*((b+a)*(b^2+a^2)) = b^4 - a^4 by ring,
    hb, map_sub, map_intCast, map_pow] at hprod
  exact hprod

theorem odd_local_cover {L : Type} [Field L] [Algebra ℤ L] (R : ValuationSubring L)
    [HenselianRing R (maximalIdeal R)] (D : ℤ) (g : Polynomial ℤ)
    (h2 : (2 : ResidueField R) ≠ 0)
    (hunit : ∀ u : R, IsUnit u → TwoSq (u : L))
    (hsimple : ∀ x : ResidueField R, x^4 = D → aeval x g = 0 →
      x ≠ 0 ∧ aeval x g.derivative = 1)
    (hroot : ∀ b : L, b^4 = D → TwoSq (aeval b g))
    (t : L) (ht : aeval t g = 0) : TwoSq ((D : L) - t^4) := by
  by_cases h : t ∈ R
  · let a : R := ⟨t,h⟩
    have ha : aeval a g = 0 := by
      apply R.subtype_injective
      rw [← eval_integer_map, map_zero]
      exact ht
    exact integral_odd_case R D g a h2 hunit hsimple hroot ha
  have ht0 : t ≠ 0 := by rintro rfl; exact h R.zero_mem
  let a : R := ⟨t⁻¹,(R.mem_or_inv_mem t).resolve_left h⟩
  have ha : residue R a = 0 := by
    rw [residue_eq_zero_iff, ← R.coe_mem_nonunits_iff]
    exact R.inv_mem_nonunits_iff.mpr (.inr h)
  have hu : IsUnit ((D : R) * a^4 - 1) := by
    rw [← residue_ne_zero_iff_isUnit]
    simp [ha]
  have hres := (hunit _ hu).mul (TwoSq.sq (t^2))
  change TwoSq (R.subtype ((D : R) * a^4 - 1) * (t^2)^2) at hres
  rw [map_sub, map_mul, map_intCast, map_pow, map_one, show R.subtype a = t⁻¹ by rfl,
    show ((D : L) * t⁻¹ ^ 4 - 1) * (t^2)^2 = (D : L) - t^4 by field_simp] at hres
  exact hres

end Sun24

end Lift

section Dyadic

namespace Sun24

open NumberField IsDedekindDomain Polynomial
open scoped NumberField

section RootBound

variable {F Γ : Type} [Field F] [Algebra ℤ F] [LinearOrderedCommGroupWithZero Γ]

private theorem dyadic_eval_bound (ν : Valuation F Γ) (q : Polynomial ℤ)
    (hq : q.natDegree ≤ 7) (t : F) (M : Γ) (hM : 1 ≤ M) (ht : ν t ≤ M) :
    ν (aeval t q) ≤ M ^ 7 := by
  rw [aeval_def, eval₂_eq_sum_range]
  apply ν.map_sum_le
  intro i hi
  have hi7 : i ≤ 7 := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hq
  have hc : ν (q.coeff i : F) ≤ 1 :=
    (ν.mem_integer_iff _).mp (intCast_mem ν.integer _)
  rw [eq_intCast (algebraMap ℤ F), map_mul, map_pow]
  exact (mul_le_of_le_one_left zero_le hc).trans
    ((pow_le_pow_left₀ zero_le ht i).trans (pow_le_pow_right₀ hM hi7))

-- A seventh root of the error gains six powers of two.
private theorem dyadic_root_bound (ν : Valuation F Γ) (h2 : ν (2 : F) < 1)
    (A : ℤ) (g : Polynomial ℤ) (hdeg : g.natDegree ≤ 7)
    (hg : C (2 ^ 42 : ℤ) ∣ g - (X - C A) ^ 7)
    (t : F) (ht : aeval t g = 0) :
    ν t ≤ 1 ∧ ν (t - (A : F)) ≤ ν (2 : F) ^ 6 := by
  obtain ⟨q, hq⟩ := hg
  have hdegq : q.natDegree ≤ 7 := by
    rw [← natDegree_C_mul (p := q) (show (2 : ℤ) ^ 42 ≠ 0 by norm_num), ← hq]
    refine (natDegree_sub_le _ _).trans (max_le hdeg ?_)
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hroot : -((t - (A : F)) ^ 7) = (2 : F) ^ 42 * aeval t q := by
    have h := congrArg (aeval t) hq
    rw [map_sub, ht, zero_sub, map_pow, map_sub, aeval_X, aeval_C,
      eq_intCast (algebraMap ℤ F) A, map_mul, aeval_C, map_pow, map_ofNat] at h
    exact h
  have hval := congrArg ν hroot
  rw [ν.map_neg, map_pow, map_mul, map_pow] at hval
  have bound (M : Γ) (hM : 1 ≤ M) (hm : ν t ≤ M) :
      ν (t - (A : F)) ≤ ν (2 : F) ^ 6 * M := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le (show (7 : ℕ) ≠ 0 by decide)).mp ?_
    rw [hval, mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (dyadic_eval_bound ν q hdegq t M hM hm) zero_le
  have hint : ν t ≤ 1 := by
    by_contra! h
    have ha : ν (A : F) ≤ 1 := (ν.mem_integer_iff _).mp (intCast_mem ν.integer _)
    have hle := bound (ν t) h.le le_rfl
    rw [ν.map_sub_eq_of_lt_left (ha.trans_lt h)] at hle
    exact hle.not_gt (mul_lt_of_lt_one_left (zero_lt_one.trans h)
      (pow_lt_one₀ zero_le h2 (by decide)))
  exact ⟨hint, by simpa only [mul_one] using bound 1 le_rfl hint⟩

end RootBound

-- Transfer the fourth-power error in the integer ring before taking a square root.
private theorem dyadic_shape {R : Type} [CommRing R]
    (D A : ℤ) (e : ℕ) (he : e ≤ 3) (j : ℤ)
    (hd : D - A ^ 4 = 2 ^ e * (4 * j + 1))
    (r : R) (hr : (2 : R) ^ 6 ∣ r - (A : R)) :
    ∃ b y : R, (D : R) - r ^ 4 = 2 ^ e * (1 + 8 * b + y ^ 2) := by
  obtain ⟨q, hq⟩ := dvd_trans hr (sub_dvd_pow_sub_pow r (A : R) 4)
  obtain ⟨k, y, hj⟩ : ∃ k y : ℤ, 4 * j + 1 = 1 + 8 * k + y ^ 2 := by
    have h : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 := by omega
    rcases h with h | h
    · exact ⟨j / 2, 0, by norm_num; omega⟩
    · exact ⟨j / 2, 2, by norm_num; omega⟩
  have hpow : (2 : R) ^ 6 = 2 ^ e * 8 * 2 ^ (3 - e) := by
    rw [show (8 : R) = 2 ^ 3 by norm_num, ← pow_add, ← pow_add,
      show e + 3 + (3 - e) = 6 by omega]
  refine ⟨(k : R) - 2 ^ (3 - e) * q, (y : R), ?_⟩
  calc
    (D : R) - r ^ 4 = ((D - A ^ 4 : ℤ) : R) - (r ^ 4 - (A : R) ^ 4) := by
      push_cast
      ring
    _ = _ := by
      rw [hd, hj, hq, hpow]
      push_cast
      ring

private theorem dyadic_scale {R : Type} [CommRing R] (e : ℕ) (x y : R) :
    ∃ a b : R, 2 ^ e * (x ^ 2 + y ^ 2) = a ^ 2 + b ^ 2 := by
  induction e with
  | zero => exact ⟨x, y, by rw [pow_zero, one_mul]⟩
  | succ e ih =>
    obtain ⟨a, b, hab⟩ := ih
    refine ⟨a + b, a - b, ?_⟩
    rw [pow_succ', mul_assoc, hab]
    ring

theorem dyadic_cover {E : Type} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) (h2 : (2 : 𝓞 E) ∈ v.asIdeal)
    (hsq : ∀ a : v.adicCompletionIntegers E, ∃ x : v.adicCompletion E,
      1 + 8 * (a : v.adicCompletion E) = x ^ 2)
    (D A : ℤ) (e : ℕ) (he : e ≤ 3) (j : ℤ)
    (hd : D - A ^ 4 = 2 ^ e * (4 * j + 1))
    (g : Polynomial ℤ) (hdeg : g.natDegree ≤ 7)
    (hg : C (2 ^ 42 : ℤ) ∣ g - (X - C A) ^ 7)
    (t : v.adicCompletion E) (ht : aeval t g = 0) :
    ∃ x y : v.adicCompletion E, (D : v.adicCompletion E) - t ^ 4 = x ^ 2 + y ^ 2 := by
  have hv2 : Valued.v (2 : v.adicCompletion E) < 1 := by
    have h := (v.valuation_lt_one_iff_mem (K := E) (2 : 𝓞 E)).mpr h2
    rw [← v.valuedAdicCompletion_eq_valuation'] at h
    change Valued.v (algebraMap E (v.adicCompletion E) (algebraMap (𝓞 E) E 2)) < 1 at h
    simpa only [map_ofNat] using h
  obtain ⟨hint, hnear⟩ := dyadic_root_bound Valued.v hv2 A g hdeg hg t ht
  have hring := HeightOneSpectrum.adicCompletionIntegers.integers E v
  obtain ⟨r, hr⟩ := hring.exists_of_le_one hint
  have hdiv : (2 : v.adicCompletionIntegers E) ^ 6 ∣ r - (A : v.adicCompletionIntegers E) := by
    apply hring.dvd_of_le
    rw [map_sub, hr, map_intCast, map_pow, map_ofNat, map_pow]
    exact hnear
  obtain ⟨b, y, hshape⟩ := dyadic_shape D A e he j hd r hdiv
  have hmap := congrArg (algebraMap (v.adicCompletionIntegers E) (v.adicCompletion E)) hshape
  simp only [map_sub, map_intCast, map_pow, map_mul, map_add, map_one, map_ofNat, hr] at hmap
  obtain ⟨x, hx⟩ := hsq b
  change 1 + 8 * algebraMap (v.adicCompletionIntegers E) (v.adicCompletion E) b = x ^ 2 at hx
  rw [hmap, hx]
  exact dyadic_scale e x _

end Sun24

end Dyadic

section Transport

open NumberField IsDedekindDomain
open scoped NumberField

namespace Sun24

/-- Multiply by the same sum of squares once more, then divide both coordinates by it. -/
private theorem cancel_transport_squares {F : Type} [Field F] {d x y a b : F}
    (hne : d * (x ^ 2 + y ^ 2) ≠ 0) (h : d * (x ^ 2 + y ^ 2) = a ^ 2 + b ^ 2) :
    ∃ r s : F, d = r ^ 2 + s ^ 2 := by
  have hxy := right_ne_zero_of_mul hne
  obtain ⟨r, s, hrs⟩ := sq_add_sq_mul h (rfl : x ^ 2 + y ^ 2 = x ^ 2 + y ^ 2)
  refine ⟨r / (x ^ 2 + y ^ 2), s / (x ^ 2 + y ^ 2), ?_⟩
  rw [div_pow, div_pow, ← add_div, ← hrs, mul_assoc, ← sq (x ^ 2 + y ^ 2),
    mul_div_cancel_right₀ _ (pow_ne_zero 2 hxy)]

/-- The residue characteristic times an algebraic integer has valuation less than one. -/
private theorem transport_small_error {K E : Type} [Field K] [NumberField K]
    [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E))
    (φ : K →+* v.adicCompletion E) (p : ℕ) (hp : (p : 𝓞 E) ∈ v.asIdeal) (z : 𝓞 K) :
    Valued.v ((p : v.adicCompletion E) * φ (z : K)) < 1 := by
  have hpv : Valued.v (p : v.adicCompletion E) < 1 := by
    have h : Valued.v (algebraMap (𝓞 E) (v.adicCompletion E) (p : 𝓞 E)) < 1 :=
      (HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := E) (v := v) (p : 𝓞 E)).trans_lt
        ((v.valuation_lt_one_iff_mem (K := E) _).mpr hp)
    simpa only [map_natCast] using h
  have hz : IsIntegral (v.adicCompletionIntegers E) (φ (z : K)) :=
    IsIntegral.map_of_comp_eq (algebraMap ℤ (v.adicCompletionIntegers E)) φ
      (Subsingleton.elim _ _) z.isIntegral_coe
  have hzv : Valued.v (φ (z : K)) ≤ 1 :=
    (HeightOneSpectrum.adicCompletionIntegers.integers E v).isIntegral_iff_v_le_one.mp hz
  rw [map_mul]
  exact (mul_le_of_le_one_right zero_le hzv).trans_lt hpv

theorem transport_certificate {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    (d : K)
    (hc : ∀ p : ℕ, Odd p → ∃ (x y : K) (z : 𝓞 K),
      d * (x ^ 2 + y ^ 2) = 1 + (p : K) * (z : K))
    (v : HeightOneSpectrum (𝓞 E)) (h2 : (2 : 𝓞 E) ∉ v.asIdeal)
    (unitNorm : ∀ a : v.adicCompletionIntegers E, IsUnit a →
      ∃ x y : v.adicCompletion E, (a : v.adicCompletion E) = x ^ 2 + y ^ 2)
    (φ : K →+* v.adicCompletion E) :
    ∃ x y : v.adicCompletion E, φ d = x ^ 2 + y ^ 2 := by
  have : Finite (𝓞 E ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let p := ringChar (𝓞 E ⧸ v.asIdeal)
  have hp : Nat.Prime p := CharP.prime_ringChar (𝓞 E ⧸ v.asIdeal)
  have hpv : (p : 𝓞 E) ∈ v.asIdeal := Ideal.natCast_mem_of_charP_quotient p v.asIdeal
  have hodd : Odd p := hp.odd_of_ne_two fun he => h2 (by simpa [he] using hpv)
  obtain ⟨x, y, z, h⟩ := hc p hodd
  have hφ := congrArg φ h
  simp only [map_mul, map_add, map_pow, map_one, map_natCast] at hφ
  have hval : Valued.v (φ d * (φ x ^ 2 + φ y ^ 2)) = 1 := by
    rw [hφ]
    exact Valued.v.map_one_add_of_lt (transport_small_error v φ p hpv z)
  let u : v.adicCompletionIntegers E := ⟨φ d * (φ x ^ 2 + φ y ^ 2), hval.le⟩
  have hu : IsUnit u :=
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hval
  obtain ⟨a, b, hab⟩ := unitNorm u hu
  have hne : φ d * (φ x ^ 2 + φ y ^ 2) ≠ 0 := fun he => hu.ne_zero (Subtype.ext he)
  exact cancel_transport_squares hne hab

end Sun24

end Transport

section Interpolate

namespace Sun24

open Polynomial

-- A single Bezout identity gives both congruences without raising the degree.
private theorem cubic_crt (B N M : ℤ) (hc : IsCoprime M (B * N))
    (u t : Polynomial ℤ) (hu : u.natDegree ≤ 3) (ht : t.natDegree ≤ 3) :
    ∃ h₀ : Polynomial ℤ, h₀.natDegree ≤ 3 ∧ C N ∣ h₀ - u ∧ C M ∣ C B * h₀ - t := by
  obtain ⟨a, b, hab⟩ := hc
  have hbez := congrArg (C : ℤ →+* Polynomial ℤ) hab
  simp only [map_add, map_mul, map_one] at hbez
  let v := t - C B * u
  have hv : v.natDegree ≤ 3 :=
    (natDegree_sub_le _ _).trans (max_le ht ((natDegree_C_mul_le B u).trans hu))
  refine ⟨u + C (N * b) * v, natDegree_add_le_of_degree_le hu
    ((natDegree_C_mul_le _ _).trans hv), ?_, ?_⟩
  · exact ⟨C b * v, by rw [add_sub_cancel_left, map_mul, mul_assoc]⟩
  · refine ⟨-(C a * v), ?_⟩
    rw [map_mul]
    dsimp only [v]
    linear_combination (t - C B * u) * hbez

-- The quotient is needed only where f is nonpositive. This compact set
-- misses the boundary, even when f has no uniform sign away from it.
private theorem compact_multiplier (d : ℝ) (hd : 1 ≤ d) (L : ℤ) (hL : 0 < L)
    (f : ℝ → ℝ) (hf : Continuous f) (hb : ∀ y : ℝ, 1 - d * y ^ 4 = 0 → 0 < f y) :
    ∃ k : ℤ, ∀ y : ℝ, 0 ≤ 1 - d * y ^ 4 →
      0 < f y + ((k * L : ℤ) : ℝ) * (1 - d * y ^ 4) := by
  let g : ℝ → ℝ := fun y => 1 - d * y ^ 4
  have hg : Continuous g := by unfold g; fun_prop
  have hK : IsCompact {y | 0 ≤ g y} := by
    refine (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
      (isClosed_le continuous_const hg) ?_
    intro y hy
    change 0 ≤ 1 - d * y ^ 4 at hy
    have h4 : y ^ 4 ≤ 1 :=
      (le_mul_of_one_le_left (by positivity) hd).trans (sub_nonneg.mp hy)
    constructor <;> nlinarith [sq_nonneg (y ^ 2 - 1), sq_nonneg (y - 1), sq_nonneg (y + 1)]
  let bad := {y | 0 ≤ g y} ∩ {y | f y ≤ 0}
  have hbad : IsCompact bad := hK.inter_right (isClosed_le hf continuous_const)
  have hgpos : ∀ y ∈ bad, 0 < g y := by
    intro y hy
    exact lt_of_le_of_ne hy.1 fun he => (not_lt_of_ge hy.2) (hb y he.symm)
  have hratio : ContinuousOn (fun y => -f y / g y) bad :=
    hf.neg.continuousOn.div hg.continuousOn fun y hy => (hgpos y hy).ne'
  obtain ⟨B, hB⟩ := hbad.bddAbove_image hratio
  have hLR : 0 < (L : ℝ) := by exact_mod_cast hL
  obtain ⟨k, hk⟩ := exists_int_gt (max B 0 / (L : ℝ))
  have hlarge : max B 0 < ((k * L : ℤ) : ℝ) := by
    rw [Int.cast_mul]
    exact (div_lt_iff₀ hLR).mp hk
  refine ⟨k, fun y hy => ?_⟩
  change 0 < f y + ((k * L : ℤ) : ℝ) * g y
  by_cases hfy : f y ≤ 0
  · have hmem : y ∈ bad := ⟨hy, hfy⟩
    have hr : -f y / g y ≤ B := hB ⟨y, hmem, rfl⟩
    have hlt := (div_lt_iff₀ (hgpos y hmem)).mp ((hr.trans (le_max_left B 0)).trans_lt hlarge)
    linarith only [hlt]
  · exact add_pos_of_pos_of_nonneg (lt_of_not_ge hfy)
      (mul_nonneg ((le_max_right B 0).trans hlarge.le) hy)

private theorem reflect_seven_eval (p : Polynomial ℤ) (hp : p.natDegree ≤ 7)
    (x : ℝ) (hx : x ≠ 0) :
    aeval x⁻¹ (reflect 7 p) * x ^ 7 = aeval x p := by
  let _ := invertibleOfNonzero hx
  simpa only [aeval_def, invOf_eq_inv] using
    eval₂_reflect_mul_pow (algebraMap ℤ ℝ) x 7 p hp

private theorem reflected_correction (p : Polynomial ℤ) (D n : ℤ) (y : ℝ) :
    aeval y (reflect 7 (p + (X ^ 4 - C D) * (C n * X ^ 3))) =
      aeval y (reflect 7 p) + (n : ℝ) * (1 - (D : ℝ) * y ^ 4) := by
  have he : (X ^ 4 - C D) * (C n * X ^ 3) = C n * X ^ 7 - C (D * n) * X ^ 3 := by
    rw [map_mul]
    ring
  rw [he, reflect_add, reflect_sub, reflect_C_mul_X_pow, reflect_C_mul_X_pow,
    revAt_le (show 7 ≤ 7 by decide), revAt_le (show 3 ≤ 7 by decide)]
  simp only [show 7 - 7 = (0 : ℕ) by decide, show 7 - 3 = (4 : ℕ) by decide,
    map_add, map_sub, map_mul, map_pow, map_one, aeval_C, aeval_X, pow_zero]
  change aeval y (reflect 7 p) + ((n : ℝ) * 1 - (D : ℝ) * (n : ℝ) * y ^ 4) = _
  ring

-- In the reciprocal coordinate, zero represents infinity. Strict positivity
-- there proves at the same time that the seventh coefficient survives.
private theorem positive_septic (D L : ℤ) (hD : 0 < D) (hL : 0 < L)
    (p : Polynomial ℤ) (hp : p.natDegree ≤ 7)
    (hb : ∀ x : ℝ, x ^ 4 = (D : ℝ) → 0 < x * aeval x p) :
    ∃ k : ℤ, (p + (X ^ 4 - C D) * (C (k * L) * X ^ 3)).natDegree = 7 ∧
      ∀ x : ℝ, aeval x (p + (X ^ 4 - C D) * (C (k * L) * X ^ 3)) = 0 →
        x ^ 4 < (D : ℝ) := by
  have hDR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ D by omega)
  have hboundary : ∀ y : ℝ, 1 - (D : ℝ) * y ^ 4 = 0 → 0 < aeval y (reflect 7 p) := by
    intro y hy
    have hx : (y⁻¹) ^ 4 = (D : ℝ) := by
      rw [inv_pow]
      exact inv_eq_of_mul_eq_one_left (sub_eq_zero.mp hy).symm
    have hn : y⁻¹ ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide : 4 ≠ 0)] at hx
      linarith
    have he := reflect_seven_eval p hp y⁻¹ hn
    rw [inv_inv] at he
    refine pos_of_mul_pos_left ?_ (show 0 ≤ (y⁻¹) ^ 8 by positivity)
    calc
      0 < y⁻¹ * aeval y⁻¹ p := hb _ hx
      _ = aeval y (reflect 7 p) * (y⁻¹) ^ 8 := by rw [← he]; ring
  obtain ⟨k, hk⟩ := compact_multiplier _ hDR L hL
    (fun y => aeval y (reflect 7 p)) (reflect 7 p).continuous_aeval hboundary
  let q := p + (X ^ 4 - C D) * (C (k * L) * X ^ 3)
  have hq : q.natDegree ≤ 7 :=
    natDegree_add_le_of_degree_le hp (natDegree_mul_le_of_le
      (natDegree_X_pow_sub_C (n := 4) D).le (natDegree_C_mul_X_pow_le (k * L) 3))
  have hpos : ∀ y : ℝ, 0 ≤ 1 - (D : ℝ) * y ^ 4 → 0 < aeval y (reflect 7 q) := by
    intro y hy
    unfold q
    rw [reflected_correction]
    exact hk y hy
  refine ⟨k, eq_natDegree_of_le_mem_support hq (mem_support_iff.mpr ?_), ?_⟩
  · intro hz
    have hzero := hpos 0 (by norm_num)
    rw [← coeff_zero_eq_aeval_zero', coeff_reflect, revAt_zero, hz, map_zero] at hzero
    exact lt_irrefl _ hzero
  · intro x hx
    apply lt_of_not_ge
    intro hxD
    have h4 : 0 < x ^ 4 := (zero_lt_one.trans_le hDR).trans_le hxD
    have hn : x ≠ 0 := by rintro rfl; norm_num at h4
    have hg : 0 ≤ 1 - (D : ℝ) * (x⁻¹) ^ 4 := by
      rw [inv_pow, ← div_eq_mul_inv]
      exact sub_nonneg.mpr ((div_le_one h4).mpr hxD)
    exact (mul_ne_zero (hpos _ hg).ne' (pow_ne_zero 7 hn))
      ((reflect_seven_eval q hq x hn).trans hx)

theorem interpolate (D A M : ℤ) (hD : 0 < D) (hM : 0 < M) (hc : IsCoprime M (4 * D))
    (s u : Polynomial ℤ) (hs : s.natDegree ≤ 3) (hu : u.natDegree ≤ 3)
    (h2 : C (2 ^ 42 : ℤ) ∣ s + (X ^ 4 - C D) * u - (X - C A) ^ 7)
    (hr : ∀ x : ℝ, x ^ 4 = (D : ℝ) → 0 < x * aeval x s) :
    ∃ h : Polynomial ℤ, (s + (X ^ 4 - C D) * h).natDegree = 7 ∧
      (C (2 ^ 42 : ℤ) ∣ s + (X ^ 4 - C D) * h - (X - C A) ^ 7) ∧
      (C M ∣ C (4 * D) * h - X * (1 - derivative s)) ∧
      ∀ x : ℝ, aeval x (s + (X ^ 4 - C D) * h) = 0 → x ^ 4 < (D : ℝ) := by
  have hc2 : IsCoprime M 2 := hc.of_isCoprime_of_dvd_right ⟨2 * D, by ring⟩
  have hcrt : IsCoprime M ((4 * D) * 2 ^ 42) := hc.mul_right hc2.pow_right
  have hd : (derivative s).natDegree ≤ 2 := (natDegree_derivative_le s).trans (by omega)
  have ht : (1 - derivative s).natDegree ≤ 2 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) hd)
  obtain ⟨h₀, hdeg, ⟨w, hw⟩, ⟨z, hz⟩⟩ := cubic_crt _ _ _ hcrt u
    (X * (1 - derivative s)) hu (natDegree_mul_le_of_le natDegree_X_le ht)
  have hp : (s + (X ^ 4 - C D) * h₀).natDegree ≤ 7 :=
    natDegree_add_le_of_degree_le (hs.trans (by decide))
      (natDegree_mul_le_of_le (natDegree_X_pow_sub_C (n := 4) D).le hdeg)
  have hb : ∀ x : ℝ, x ^ 4 = (D : ℝ) → 0 < x * aeval x (s + (X ^ 4 - C D) * h₀) := by
    intro x hx
    have hzero : aeval x (X ^ 4 - C D) = 0 := by
      rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
      exact hx
    rw [map_add, map_mul, hzero, zero_mul, add_zero]
    exact hr x hx
  obtain ⟨k, hk, hroots⟩ := positive_septic D (2 ^ 42 * M) hD (by positivity) _ hp hb
  let n := k * (2 ^ 42 * M)
  let h := h₀ + C n * X ^ 3
  have hn : C n = C k * (C (2 ^ 42 : ℤ) * C M) := by
    unfold n
    rw [map_mul, map_mul]
  have he : s + (X ^ 4 - C D) * h =
      s + (X ^ 4 - C D) * h₀ + (X ^ 4 - C D) * (C n * X ^ 3) := by
    unfold h
    rw [mul_add, add_assoc]
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · rw [he, hk]
  · obtain ⟨v, hv⟩ := h2
    refine ⟨v + (X ^ 4 - C D) * (w + C k * C M * X ^ 3), ?_⟩
    rw [he, hn]
    linear_combination hv + (X ^ 4 - C D) * hw
  · refine ⟨z + C (4 * D) * (C k * C (2 ^ 42 : ℤ) * X ^ 3), ?_⟩
    unfold h
    rw [hn]
    linear_combination hz
  · rw [he]
    exact hroots

end Sun24

end Interpolate

section Singular

namespace Sun24

open Polynomial

-- Moving one common prime at a time into a power of b keeps all other factors.
private theorem strip_common_primes (n b : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ Nat.Coprime m b ∧ ∃ k : ℕ, n ∣ b ^ k * m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hc : Nat.Coprime n b
    · exact ⟨n, hn, hc, 0, by simp⟩
    obtain ⟨p, hp, ⟨r, rfl⟩, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hr : 0 < r := Nat.pos_of_ne_zero fun h => by simp [h] at hn
    obtain ⟨m, hm, hmb, k, hk⟩ := ih r (lt_mul_of_one_lt_left hr hp.one_lt) hr
    refine ⟨m, hm, hmb, k + 1, ?_⟩
    rw [pow_succ', mul_assoc]
    exact mul_dvd_mul hpb hk

private theorem coprime_multiple (r b : ℤ) (hr : r ≠ 0) (hb : 0 < b) :
    ∃ M : ℤ, 0 < M ∧ IsCoprime M b ∧ ∃ k : ℕ, r ∣ b ^ k * M := by
  obtain ⟨m, hm, hc, k, hk⟩ := strip_common_primes r.natAbs b.natAbs (Int.natAbs_pos.mpr hr)
  have hb' : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg hb.le
  refine ⟨m, by exact_mod_cast hm, ?_, k, ?_⟩
  · simpa only [hb'] using hc.isCoprime
  · have hdiv : (r.natAbs : ℤ) ∣ (b.natAbs : ℤ) ^ k * (m : ℤ) := by exact_mod_cast hk
    rw [hb'] at hdiv
    exact Int.dvd_natAbs_self.trans hdiv

-- Over the rationals the resultant is nonzero, while over every field
-- a common root annihilates the integral Bezout identity for the resultant.
theorem avoid_bad_prime (D : ℤ) (hD : 0 < D) (s : Polynomial ℤ)
    (hc : IsCoprime (X ^ 4 - C (D : ℚ)) (s.map (algebraMap ℤ ℚ))) :
    ∃ M : ℤ, 0 < M ∧ IsCoprime M (4 * D) ∧
      ∀ (F : Type) [Field F] (x : F), (4 : F) * (D : F) ≠ 0 →
        x ^ 4 = (D : F) → aeval x s = 0 → (M : F) = 0 := by
  let f : Polynomial ℤ := X ^ 4 - C D
  have hf : f.natDegree ≠ 0 := by
    unfold f
    rw [natDegree_X_pow_sub_C]
    decide
  have hmap : IsCoprime (f.map (algebraMap ℤ ℚ)) (s.map (algebraMap ℤ ℚ)) := by
    unfold f
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    exact hc
  have hr : resultant f s ≠ 0 := by
    have hi : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
    have hq := resultant_ne_zero _ _ hmap
    rw [resultant_map_map, natDegree_map_eq_of_injective hi, natDegree_map_eq_of_injective hi] at hq
    intro h
    exact hq (by rw [h, map_zero])
  obtain ⟨M, hM, hMc, k, a, ha⟩ := coprime_multiple _ (4 * D) hr (by positivity)
  obtain ⟨p, q, _, _, hpq⟩ := exists_mul_add_mul_eq_C_resultant f s le_rfl le_rfl (Or.inl hf)
  refine ⟨M, hM, hMc, ?_⟩
  intro F _ x h4D hx hs
  have hfx : aeval x f = 0 := by
    unfold f
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
    exact hx
  have hres : (↑(resultant f s) : F) = 0 := by
    have he := congrArg (aeval x : Polynomial ℤ →ₐ[ℤ] F) hpq
    rw [map_add, map_mul, map_mul, hfx, hs, zero_mul, zero_mul, zero_add, aeval_C] at he
    exact he.symm
  have hprod : (↑((4 * D) ^ k * M) : F) = 0 := by
    rw [ha, Int.cast_mul, hres, zero_mul]
  rw [Int.cast_mul, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] at hprod
  exact (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero k h4D)

theorem simple_intersection (D M A : ℤ) (s h : Polynomial ℤ)
    (hA : ∃ k : ℕ, A = 2 ^ k)
    (hs : (D : ℤ) ∣ s.eval 0 - (-A) ^ 7)
    (hp : ∀ (F : Type) [Field F] (x : F), (4 : F) * (D : F) ≠ 0 →
      x ^ 4 = (D : F) → aeval x s = 0 → (M : F) = 0)
    (hd : C M ∣ C (4 * D) * h - X * (1 - derivative s))
    (F : Type) [Field F] (x : F) (h2 : (2 : F) ≠ 0)
    (hx : x ^ 4 = (D : F)) (hg : aeval x (s + (X ^ 4 - C D) * h) = 0) :
    x ≠ 0 ∧ aeval x (derivative (s + (X ^ 4 - C D) * h)) = 1 := by
  have hf : aeval x (X ^ 4 - C D) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
    exact hx
  rw [map_add, map_mul, hf, zero_mul, add_zero] at hg
  -- At zero only the constant term of s is needed.
  have hxn : x ≠ 0 := by
    intro hx0
    subst x
    have hd0 : (D : F) = 0 := hx.symm.trans (by norm_num)
    rw [← coeff_zero_eq_aeval_zero', coeff_zero_eq_eval_zero] at hg
    change (↑(s.eval 0) : F) = 0 at hg
    have ha : (A : F) ≠ 0 := by
      obtain ⟨k, rfl⟩ := hA
      rw [Int.cast_pow, Int.cast_ofNat]
      exact pow_ne_zero k h2
    obtain ⟨c, hc⟩ := hs
    have he : (↑(s.eval 0 - (-A) ^ 7) : F) = 0 := by
      rw [hc, Int.cast_mul, hd0, zero_mul]
    rw [Int.cast_sub, Int.cast_pow, Int.cast_neg, hg, zero_sub, neg_eq_zero] at he
    exact pow_ne_zero 7 (neg_ne_zero.mpr ha) he
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hD : (D : F) ≠ 0 := by rw [← hx]; exact pow_ne_zero 4 hxn
  have hm := hp F x (mul_ne_zero h4 hD) hx hg
  have he := aeval_eq_zero_of_dvd_aeval_eq_zero (x := x) hd (by rw [aeval_C]; exact hm)
  have hcoef : aeval x (C (4 * D)) = 4 * x ^ 4 := by
    rw [aeval_C, map_mul, map_ofNat]
    exact congrArg (fun z : F => 4 * z) hx.symm
  rw [map_sub, map_mul, hcoef, map_mul, aeval_X, map_sub, map_one, sub_eq_zero] at he
  have hder : aeval x (derivative (X ^ 4 - C D)) = 4 * x ^ 3 := by
    simp only [derivative_sub, derivative_C, sub_zero, derivative_X_pow, map_mul,
      map_pow, aeval_X, Nat.cast_ofNat, map_ofNat, show 4 - 1 = (3 : ℕ) by decide]
  refine ⟨hxn, ?_⟩
  rw [derivative_add, derivative_mul, map_add, map_add, map_mul, hder, map_mul, hf,
    zero_mul, add_zero]
  apply mul_left_cancel₀ hxn
  linear_combination he

end Sun24

end Singular

section Descent

namespace Sun24

open Polynomial

-- The two top coefficients have the same sign when the degrees coincide.
private theorem add_square_top (p q : Polynomial ℚ) (hp : 0 < p.leadingCoeff) :
    0 < (p + q ^ 2).leadingCoeff ∧
      (p + q ^ 2).natDegree = max p.natDegree (2 * q.natDegree) := by
  by_cases hq : q = 0
  · subst q
    simp [hp]
  have hsq : 0 < (q ^ 2).leadingCoeff := by
    rw [leadingCoeff_pow]
    exact sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hq)
  have hsum := add_pos hp hsq
  constructor
  · rcases lt_trichotomy p.degree (q ^ 2).degree with h | h | h
    · rw [leadingCoeff_add_of_degree_lt h]
      exact hsq
    · rw [leadingCoeff_add_of_degree_eq h hsum.ne']
      exact hsum
    · rw [leadingCoeff_add_of_degree_lt' h]
      exact hp
  · have hdeg := degree_add_eq_of_leadingCoeff_add_ne_zero hsum.ne'
    rw [← natDegree_pow]
    refine le_antisymm (natDegree_add_le _ _) (max_le ?_ ?_)
    · apply natDegree_le_natDegree
      rw [hdeg]
      exact le_max_left _ _
    · apply natDegree_le_natDegree
      rw [hdeg]
      exact le_max_right _ _

private theorem descent_top (D : ℚ) (z w : Polynomial ℚ) :
    0 < (X ^ 4 - C D + z ^ 2 + w ^ 2).leadingCoeff ∧
      (X ^ 4 - C D + z ^ 2 + w ^ 2).natDegree =
        2 * max 2 (max z.natDegree w.natDegree) := by
  have h : 0 < (X ^ 4 - C D).leadingCoeff := by
    rw [leadingCoeff_X_pow_sub_C (by decide)]
    exact one_pos
  obtain ⟨hp, hz⟩ := add_square_top _ z h
  obtain ⟨hpos, hw⟩ := add_square_top _ w hp
  refine ⟨hpos, ?_⟩
  rw [hw, hz, natDegree_X_pow_sub_C]
  omega

private theorem square_remainder (p g : Polynomial ℚ) (hg : g.natDegree ≠ 0) :
    ∃ r : Polynomial ℚ, r.natDegree < g.natDegree ∧ g ∣ p ^ 2 - r ^ 2 := by
  refine ⟨_, natDegree_mod_lt p hg, ?_⟩
  refine dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ 2)
  exact ⟨p / g, by rw [EuclideanDomain.mod_eq_sub_mul_div, sub_sub_cancel]⟩

theorem odd_descent (D : ℚ) (g z w : Polynomial ℚ) (hg : Odd g.natDegree)
    (hd : g ∣ X ^ 4 - C D + z ^ 2 + w ^ 2) :
    ∃ a r s : ℚ, D = a ^ 4 + r ^ 2 + s ^ 2 := by
  by_cases hlin : g.natDegree = 1
  · obtain ⟨a, ha⟩ := exists_root_of_natDegree_eq_one hlin
    have he := (ha.dvd hd).eq_zero
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_C] at he
    exact ⟨a, z.eval a, w.eval a, by linarith only [he]⟩
  have hg3 : 3 ≤ g.natDegree := by
    rw [Nat.odd_iff] at hg
    omega
  have hg0 : g.natDegree ≠ 0 := by omega
  obtain ⟨u, hu, hzu⟩ := square_remainder z g hg0
  obtain ⟨v, hv, hwv⟩ := square_remainder w g hg0
  have hred : g ∣ X ^ 4 - C D + u ^ 2 + v ^ 2 := by
    apply (dvd_sub_right hd).mp
    rw [add_sub_add_comm, add_sub_add_left_eq_sub]
    exact dvd_add hzu hwv
  -- The new divisor is the complementary factor of the reduced polynomial.
  obtain ⟨q, hq⟩ := hred
  obtain ⟨hpos, hdeg⟩ := descent_top D u v
  rw [hq] at hpos hdeg
  have hne : g * q ≠ 0 := leadingCoeff_ne_zero.mp hpos.ne'
  rw [natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)] at hdeg
  have heven : Even (g.natDegree + q.natDegree) := by
    rw [hdeg, two_mul]
    exact ⟨max 2 (max u.natDegree v.natDegree), rfl⟩
  have hodd := (Nat.even_add'.mp heven).mp hg
  have hlt : q.natDegree < g.natDegree := by omega
  exact odd_descent D q u v hodd ⟨g, hq.trans (mul_comm g q)⟩
termination_by g.natDegree
decreasing_by exact hlt

theorem odd_factor (g : Polynomial ℚ) (hg : Odd g.natDegree) :
    ∃ f : Polynomial ℚ, Irreducible f ∧ Odd f.natDegree ∧ f ∣ g := by
  induction g using WfDvdMonoid.induction_on_irreducible with
  | zero => simp at hg
  | unit u hu => simp [natDegree_eq_zero_of_isUnit hu] at hg
  | mul a i ha hi ih =>
    rw [natDegree_mul hi.ne_zero ha] at hg
    rcases Nat.even_or_odd i.natDegree with he | ho
    · obtain ⟨f, hf, hfodd, hfa⟩ := ih ((Nat.odd_add'.mp hg).mpr he)
      exact ⟨f, hf, hfodd, dvd_mul_of_dvd_right hfa i⟩
    · exact ⟨i, hi, ho, dvd_mul_right _ _⟩

end Sun24

end Descent

section OddPoint

namespace Sun24

open Polynomial NumberField IsDedekindDomain
open scoped NumberField

-- The integer coefficients have the same image under both routes to F.
private theorem adjoin_root_image {F : Type} [Field F] [Algebra ℤ F]
    {g : Polynomial ℤ} {f : Polynomial ℚ}
    (hd : f ∣ g.map (algebraMap ℤ ℚ)) (φ : AdjoinRoot f →+* F) :
    aeval (φ (AdjoinRoot.root f)) g = 0 := by
  have hroot : aeval (AdjoinRoot.root f) g = 0 :=
    (AdjoinRoot.aeval_eq_of_algebra f g).trans (AdjoinRoot.mk_eq_zero.mpr hd)
  have h := map_aeval_eq_aeval_map (φ := RingHom.id ℤ) (ψ := φ)
    (Subsingleton.elim _ _) g (AdjoinRoot.root f)
  rw [hroot, map_zero, Polynomial.map_id] at h
  exact h.symm

-- Lift both squares to polynomial representatives in the quotient by f.
private theorem descend_adjoin_root (D : ℤ) {f : Polynomial ℚ} [Fact (Irreducible f)]
    (ho : Odd f.natDegree) (h : TwoSq ((D : AdjoinRoot f) - AdjoinRoot.root f ^ 4)) :
    ∃ a r s : ℚ, (D : ℚ) = a ^ 4 + r ^ 2 + s ^ 2 := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨z, hz⟩ := AdjoinRoot.mk_surjective u
  obtain ⟨w, hw⟩ := AdjoinRoot.mk_surjective v
  apply odd_descent (D : ℚ) f z w ho
  apply AdjoinRoot.mk_eq_zero.mp
  have hD : AdjoinRoot.mk f (C (D : ℚ)) = (D : AdjoinRoot f) :=
    map_intCast ((AdjoinRoot.mk f).comp C) D
  rw [map_add, map_add, map_sub, map_pow, AdjoinRoot.mk_X, hD, map_pow, map_pow,
    hz, hw, add_assoc, ← huv]
  ring

theorem rational_from_odd (D : ℤ) (g : Polynomial ℤ) (hg : Odd g.natDegree)
    (hr : ∀ t : ℝ, aeval t g = 0 → t ^ 4 < (D : ℝ))
    (hl : ∀ (E : Type) [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E))
      (t : v.adicCompletion E), aeval t g = 0 → TwoSq ((D : v.adicCompletion E) - t ^ 4))
    (hs : ∀ (K : Type) [Field K] [NumberField K] (x : K),
      (∀ f : K →+* ℝ, 0 < f x) →
      (∀ v : HeightOneSpectrum (𝓞 K), TwoSq (algebraMap K (v.adicCompletion K) x)) →
      TwoSq x) :
    ∃ a r s : ℚ, (D : ℚ) = a ^ 4 + r ^ 2 + s ^ 2 := by
  have hgQ : Odd (g.map (algebraMap ℤ ℚ)).natDegree := by
    rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)]
    exact hg
  obtain ⟨f, hf, ho, hd⟩ := odd_factor _ hgQ
  let _ : Fact (Irreducible f) := ⟨hf⟩
  apply descend_adjoin_root D ho
  refine hs (AdjoinRoot f) _ ?_ ?_
  · intro φ
    rw [map_sub, map_intCast, map_pow, sub_pos]
    exact hr _ (adjoin_root_image hd φ)
  · intro v
    rw [map_sub, map_intCast, map_pow]
    exact hl (AdjoinRoot f) v _ (adjoin_root_image hd
      (algebraMap (AdjoinRoot f) (v.adicCompletion (AdjoinRoot f))))

end Sun24

end OddPoint

section Endpoint

namespace Sun24

private theorem twice_odd_nonsquare (h : ℕ) (hh : Odd h) (x : ℚ) :
    x ^ 2 ≠ ((2 * h : ℕ) : ℚ) := by
  intro hx
  have hs : IsSquare (2 * h) := Rat.isSquare_natCast_iff.mp
    ⟨x, by rw [← pow_two]; exact hx.symm⟩
  obtain ⟨n, hn⟩ := hs
  obtain ⟨k, hk⟩ := hh
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n <;>
    rw [hm] at hn <;> ring_nf at hn <;> omega

theorem core_nonsquare (D : ℕ)
    (hd : ∃ h : ℕ, Odd h ∧ (D = 2 * h ∨ D = 8 * h)) (x : ℚ) :
    x ^ 2 ≠ (D : ℚ) := by
  rcases hd with ⟨h, hh, hd | hd⟩
  · rw [hd]
    exact twice_odd_nonsquare h hh x
  · intro hx
    apply twice_odd_nonsquare h hh (x / 2)
    rw [div_pow, hx, hd]
    push_cast
    ring

private def Covered (n : ℚ) : Prop :=
  ∃ a b y z w : ℚ, 0 < a ∧ 0 < b ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧
    n = a ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧ b ^ 2 = a ^ 2 + 24 * y

private theorem split_square (t : ℚ) (ht : t ≠ 0) :
    ∃ z w : ℚ, 0 < z ∧ 0 < w ∧ t ^ 2 = z ^ 2 + w ^ 2 := by
  have ht' := abs_pos.mpr ht
  refine ⟨3 * |t| / 5, 4 * |t| / 5, by positivity, by positivity, ?_⟩
  simp only [div_pow, mul_pow, sq_abs]
  ring

private theorem positive_pair (x y : ℚ) (h : x ^ 2 + y ^ 2 ≠ 0) :
    ∃ z w : ℚ, 0 < z ∧ 0 < w ∧ x ^ 2 + y ^ 2 = z ^ 2 + w ^ 2 := by
  by_cases hx : x = 0
  · subst x
    have hy : y ≠ 0 := by
      intro he
      apply h
      simp [he]
    simpa using split_square y hy
  by_cases hy : y = 0
  · subst y
    simpa using split_square x hx
  exact ⟨|x|, |y|, abs_pos.mpr hx, abs_pos.mpr hy, by rw [sq_abs, sq_abs]⟩

private theorem cover_nonzero (n a x y c k : ℚ)
    (hc : 0 < c) (hk : 0 < k) (hk2 : k ^ 2 = 1 + 24 * c)
    (ha : a ≠ 0) (hp : x ^ 2 + y ^ 2 ≠ 0)
    (he : n = (1 + c ^ 2) * a ^ 4 + x ^ 2 + y ^ 2) : Covered n := by
  obtain ⟨z, w, hz, hw, hzw⟩ := positive_pair x y hp
  have ha' := abs_pos.mpr ha
  refine ⟨|a|, k * |a|, c * |a| ^ 2, z, w, ha', by positivity, by positivity,
    hz, hw, ?_, ?_⟩
  · have ha4 : |a| ^ 4 = a ^ 4 := by
      calc
        |a| ^ 4 = (|a| ^ 2) ^ 2 := by ring
        _ = a ^ 4 := by rw [sq_abs]; ring
    calc
      n = (1 + c ^ 2) * a ^ 4 + (x ^ 2 + y ^ 2) := by rw [he, add_assoc]
      _ = _ := by rw [hzw, ha4, sq_abs]; ring
  · rw [mul_pow, hk2]
    ring

-- Starting from a two-square representation, introduce a positive fourth power.
private theorem cover_sum (n x y : ℚ) (hn : 0 < n) (he : n = x ^ 2 + y ^ 2) :
    Covered n := by
  let a := 2 * n / (n + 4)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha2 : a < 2 := by
    dsimp [a]
    apply (div_lt_iff₀ (by positivity : 0 < n + 4)).mpr
    linarith
  have hid : n * (1 - a / 2) = 2 * a := by
    dsimp [a]
    have hden : n + 4 ≠ 0 := by positivity
    field_simp
    ring
  let u := 1 - a ^ 2 / 2
  let v := a * (1 - a / 2)
  have hv : 0 < v := mul_pos ha (by linarith)
  let p := x * u - y * v
  let q := x * v + y * u
  have hnorm : p ^ 2 + q ^ 2 = n * (u ^ 2 + v ^ 2) := by
    dsimp [p, q]
    rw [he]
    ring
  have hp : p ^ 2 + q ^ 2 ≠ 0 := by
    rw [hnorm]
    positivity
  refine cover_nonzero n a p q 1 5 (by norm_num) (by norm_num) (by norm_num)
    ha.ne' hp ?_
  rw [add_assoc, hnorm]
  dsimp [u, v]
  linear_combination a ^ 3 * hid

-- The same multiplier scales the fourth power and the two-square norm.
private theorem lift_core (n : ℚ) (hn : 0 < n) (D : ℕ)
    (hd : ∃ h : ℕ, Odd h ∧ (D = 2 * h ∨ D = 8 * h))
    (rep : ∃ a r s : ℚ, (D : ℚ) = a ^ 4 + r ^ 2 + s ^ 2)
    (c k t p q : ℚ) (hc : 0 < c) (hk : 0 < k) (ht : 0 < t)
    (hk2 : k ^ 2 = 1 + 24 * c) (hscale : (1 + c ^ 2) * t ^ 4 = p ^ 2 + q ^ 2)
    (hnD : n = (1 + c ^ 2) * t ^ 4 * (D : ℚ)) : Covered n := by
  obtain ⟨a, r, s, he⟩ := rep
  let x := p * r + q * s
  let y := q * r - p * s
  have hxy : x ^ 2 + y ^ 2 = (1 + c ^ 2) * t ^ 4 * (r ^ 2 + s ^ 2) := by
    dsimp [x, y]
    rw [hscale]
    ring
  have he' : n = (1 + c ^ 2) * (t * a) ^ 4 + x ^ 2 + y ^ 2 := by
    rw [hnD, he, add_assoc ((1 + c ^ 2) * (t * a) ^ 4), hxy]
    ring
  by_cases ha : a = 0
  · apply cover_sum n x y hn
    simpa [ha] using he'
  have hrs : r ^ 2 + s ^ 2 ≠ 0 := by
    intro hzero
    apply core_nonsquare D hd (a ^ 2)
    rw [he, add_assoc, hzero]
    ring
  have hp : x ^ 2 + y ^ 2 ≠ 0 := by
    rw [hxy]
    exact mul_ne_zero (by positivity) hrs
  exact cover_nonzero n (t * a) x y c k hc hk hk2 (mul_ne_zero ht.ne' ha) hp he'

private theorem split_sixteen (n : ℕ) :
    Odd n ∨ (∃ h : ℕ, Odd h ∧ (n = 2 * h ∨ n = 8 * h)) ∨
    (∃ h : ℕ, Odd h ∧ n = 4 * h) ∨ ∃ m : ℕ, n = 16 * m := by
  rcases Nat.even_or_odd n with ⟨u, hu⟩ | hn
  · rcases Nat.even_or_odd u with ⟨v, hv⟩ | ho
    · rcases Nat.even_or_odd v with ⟨w, hw⟩ | ho
      · rcases Nat.even_or_odd w with ⟨m, hm⟩ | ho
        · exact Or.inr (Or.inr (Or.inr ⟨m, by omega⟩))
        · exact Or.inr (Or.inl ⟨w, ho, Or.inr (by omega)⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨v, ho, by omega⟩))
    · exact Or.inr (Or.inl ⟨u, ho, Or.inl (by omega)⟩)
  · exact Or.inl hn

private theorem cover_sixteen (n : ℚ) (h : Covered n) : Covered (16 * n) := by
  obtain ⟨a, b, y, z, w, ha, hb, hy, hz, hw, he, hrel⟩ := h
  refine ⟨2 * a, 2 * b, 4 * y, 4 * z, 4 * w, by positivity, by positivity,
    by positivity, by positivity, by positivity, ?_, ?_⟩
  · rw [he]
    ring
  · rw [mul_pow, hrel]
    ring

theorem from_core
    (solve : ∀ D : ℕ, (∃ h : ℕ, Odd h ∧ (D = 2 * h ∨ D = 8 * h)) →
      ∃ a r s : ℚ, (D : ℚ) = a ^ 4 + r ^ 2 + s ^ 2) :
    ∀ N : ℕ, 1 ≤ N →
      ∃ a b y z w : ℚ, 0 < a ∧ 0 < b ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧
        (N : ℚ) = a ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧ b ^ 2 = a ^ 2 + 24 * y := by
  change ∀ N : ℕ, 1 ≤ N → Covered (N : ℚ)
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hn
    have hnq : 0 < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
    rcases split_sixteen N with ho | ⟨h, ho, he⟩ | ⟨h, ho, he⟩ | ⟨m, hm⟩
    · have hd : ∃ h : ℕ, Odd h ∧ (8 * N = 2 * h ∨ 8 * N = 8 * h) :=
        ⟨N, ho, Or.inr rfl⟩
      refine lift_core N hnq (8 * N) hd (solve _ hd) 1 5 (1 / 2) (1 / 4) (1 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      push_cast
      ring
    · have hd : ∃ h : ℕ, Odd h ∧ (125 * N = 2 * h ∨ 125 * N = 8 * h) := by
        refine ⟨125 * h, Odd.mul (show Odd 125 from ⟨62, rfl⟩) ho, ?_⟩
        rcases he with he | he
        · left
          rw [he]
          ring
        · right
          rw [he]
          ring
      refine lift_core N hnq (125 * N) hd (solve _ hd) 2 7 (1 / 5) (1 / 25) (2 / 25)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      push_cast
      ring
    · have hd : ∃ u : ℕ, Odd u ∧ (2 * h = 2 * u ∨ 2 * h = 8 * u) :=
        ⟨h, ho, Or.inl rfl⟩
      refine lift_core N hnq (2 * h) hd (solve _ hd) 1 5 1 1 1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      rw [he]
      push_cast
      ring
    · have hsmall : Covered (m : ℚ) := ih m (by omega) (by omega)
      rw [hm]
      push_cast
      exact cover_sixteen m hsmall

end Sun24

end Endpoint

section Fibre

open Polynomial NumberField IsDedekindDomain
open scoped NumberField

namespace Sun24

private theorem odd_fibre {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    (B : PowerBasis ℚ K) (D : ℤ) (hp : minpoly ℚ B.gen = X^4 - C (D : ℚ))
    (s h : Polynomial ℤ) (hs : aeval B.gen s ≠ 0) (ho : OddNorm (aeval B.gen s))
    (hsi : ∀ (F : Type) [Field F] (x : F), (2 : F) ≠ 0 → x^4 = (D : F) →
      aeval x (s + (X^4 - C D)*h) = 0 →
      x ≠ 0 ∧ aeval x (derivative (s + (X^4 - C D)*h)) = 1)
    (v : HeightOneSpectrum (𝓞 E)) (hv : (2 : 𝓞 E) ∉ v.asIdeal)
    (t : v.adicCompletion E) (ht : aeval t (s + (X^4 - C D)*h) = 0) :
    TwoSq ((D : v.adicCompletion E) - t^4) := by
  have := completion_henselian v
  have h2 := (residue_two_ne_zero v).mpr hv
  have : CharZero (v.adicCompletion E) :=
    charZero_of_injective_algebraMap (algebraMap E (v.adicCompletion E)).injective
  refine odd_local_cover (v.adicCompletionIntegers E) D _ h2 (odd_unit_norm v hv)
    (fun x => hsi _ x h2) ?_ t ht
  intro b hb
  obtain ⟨φ,hφ⟩ := quartic_embedding B D hp b hb
  have hφs : aeval b s = φ (aeval B.gen s) := by
    rw [← hφ]
    exact eval_integer_map φ _ _
  rw [map_add,map_mul,map_sub,map_pow,aeval_X,aeval_C,eq_intCast,hb,
    sub_self,zero_mul,add_zero,hφs]
  exact transport_certificate _ (odd_certificate hs ho) v hv (odd_unit_norm v hv) φ

private theorem produce_point {K : Type} [Field K] [NumberField K] (B : PowerBasis ℚ K)
    (D A : ℤ) (e : ℕ) (j : ℤ) (hD : 0 < D) (hA : ∃ k : ℕ, A = 2^k)
    (he : e ≤ 3) (hd : D - A^4 = 2^e * (4*j+1))
    (hp : minpoly ℚ B.gen = X^4 - C (D : ℚ))
    (patch : ∀ u v : K, u ≠ 0 → v ≠ 0 → ¬ Compatible u 1 → ¬ Compatible 1 v →
      Compatible u v)
    (hasse : ∀ (L : Type) [Field L] [NumberField L] (x : L),
      (∀ f : L →+* ℝ, 0 < f x) →
      (∀ v : HeightOneSpectrum (𝓞 L), TwoSq (algebraMap L (v.adicCompletion L) x)) →
      TwoSq x) : ∃ a r w : ℚ, (D : ℚ) = a ^ 4 + r ^ 2 + w ^ 2 := by
  have hc := patch_parameters B D A e j hD hp hd patch
  obtain ⟨s,u,hs,hu,h2,hc0,hne,ho,hr⟩ := get_seed B D A hD hA hp hc
  have hcop : IsCoprime (X^4-C (D : ℚ)) (s.map (algebraMap ℤ ℚ)) := by
    rw [← hp, (minpoly.irreducible B.isIntegral_gen).coprime_iff_not_dvd]
    intro hdv
    have h := aeval_eq_zero_of_dvd_aeval_eq_zero hdv (minpoly.aeval ℚ B.gen)
    exact hne (by simpa only [aeval_map_algebraMap] using h)
  obtain ⟨M,hM,hMD,hm⟩ := avoid_bad_prime D hD s hcop
  obtain ⟨h,h7,hg,hh,hr'⟩ := interpolate D A M hD hM hMD s u hs hu h2 hr
  let g := s + (X^4-C D)*h
  have hdeg : g.natDegree = 7 := h7
  apply rational_from_odd D g (by rw [hdeg]; decide) hr' _ hasse
  intro E _ _ v t ht
  by_cases hv : (2 : 𝓞 E) ∈ v.asIdeal
  · exact dyadic_cover v hv (eight_square v hv) D A e he j hd g hdeg.le hg t ht
  · exact odd_fibre B D hp s h hne ho
      (simple_intersection D M A s h hA hc0 hm hh) v hv t ht

theorem core_from_norms
    (patch : ∀ (K : Type) [Field K] [NumberField K] (u v : K), u ≠ 0 → v ≠ 0 →
      ¬ Compatible u 1 → ¬ Compatible 1 v → Compatible u v)
    (hasse : ∀ (K : Type) [Field K] [NumberField K] (x : K),
      (∀ f : K →+* ℝ, 0 < f x) →
      (∀ v : HeightOneSpectrum (𝓞 K), TwoSq (algebraMap K (v.adicCompletion K) x)) →
      TwoSq x)
    (D : ℕ) (hd : ∃ h : ℕ, Odd h ∧ (D = 2*h ∨ D = 8*h)) :
    ∃ a r w : ℚ, (D : ℚ) = a ^ 4 + r ^ 2 + w ^ 2 := by
  have hD : 0 < (D : ℤ) := by
    obtain ⟨h,⟨k,hk⟩,hD⟩ := hd
    omega
  let q := X^4 - C (D : ℚ)
  have hi : Irreducible q :=
    quartic_irred D (by exact_mod_cast hD) (core_nonsquare D hd)
  let _ : Fact (Irreducible q) := ⟨hi⟩
  let B := AdjoinRoot.powerBasis hi.ne_zero
  have hp : minpoly ℚ B.gen = X^4 - C ((D : ℤ) : ℚ) := by
    rw [Int.cast_natCast]
    exact AdjoinRoot.minpoly_powerBasis_gen_of_monic
      (f := q) (monic_X_pow_sub_C _ (by decide)) _
  obtain ⟨A,e,j,ha,he,heq⟩ := core_shift D hd
  simpa only [Int.cast_natCast] using
    produce_point B D A e j hD ha he heq hp (patch (AdjoinRoot q)) hasse

end Sun24

end Fibre

section Law

open NumberField IsDedekindDomain
open scoped NumberField TensorProduct

namespace Sun24

/-- The index formula and the local norm criterion in the tensor formulation. -/
def CyclicNormLaw : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)],
    (RelativeIdeleGroup.Cohomology.ideleClassNorm K L).range.index = Module.finrank K L ∧
    ∀ u : Kˣ,
      (∀ v : InfinitePlace K,
        IdeleGroup.infiniteComponent v (IdeleGroup.principalIdele K u) ∈
          (Units.map (Algebra.norm v.Completion :
            (v.Completion ⊗[K] L) →* v.Completion)).range) →
      (∀ v : HeightOneSpectrum (𝓞 K),
        IdeleGroup.finiteComponent v (IdeleGroup.principalIdele K u) ∈
          (Units.map (Algebra.norm (v.adicCompletion K) :
            (v.adicCompletion K ⊗[K] L) →* v.adicCompletion K)).range) →
      u ∈ (Units.map (Algebra.norm K : L →* K)).range

end Sun24

end Law

section Arch

open NumberField
open NumberField.InfinitePlace.Completion

namespace Sun24

private theorem twoSq_of_arch_image {F L : Type} [Field F] [Field L]
    (e : F ≃+* L) {y : F} (h : TwoSq (e y)) : TwoSq y := by
  have h' : TwoSq (e.symm (e y)) := h.map e.symm.toRingHom
  rwa [e.symm_apply_apply] at h'

theorem arch_norm_iff {K : Type} [Field K] [NumberField K] (x : K) (hx : x ≠ 0) :
    (∀ v : InfinitePlace K, TwoSq (algebraMap K v.Completion x)) ↔
      (∀ f : K →+* ℝ, 0 < f x) := by
  constructor
  · intro h f
    let φ := Complex.ofRealHom.comp f
    have hφ : ComplexEmbedding.IsReal φ := by
      apply ComplexEmbedding.isReal_iff.mpr
      ext1 y
      rw [ComplexEmbedding.conjugate_coe_eq]
      exact Complex.conj_ofReal (f y)
    let v := InfinitePlace.mk φ
    have hv : v.IsReal := InfinitePlace.isReal_mk_iff.mpr hφ
    have he : extensionEmbeddingOfIsReal hv (algebraMap K v.Completion x) = f x := by
      apply Complex.ofReal_injective
      rw [extensionEmbeddingOfIsReal_apply]
      calc
        _ = v.embedding x := extensionEmbedding_coe v (WithAbs.toAbs v.1 x)
        _ = φ x := DFunLike.congr_fun (InfinitePlace.embedding_mk_eq_of_isReal hφ) x
        _ = _ := rfl
    have hf := (h v).map (extensionEmbeddingOfIsReal hv)
    rw [he] at hf
    obtain ⟨a, b, hab⟩ := hf
    refine lt_of_le_of_ne ?_ ((map_ne_zero f).mpr hx).symm
    rw [hab]
    exact add_nonneg (sq_nonneg a) (sq_nonneg b)
  · intro h v
    rcases v.isReal_or_isComplex with hv | hv
    · let e := ringEquivRealOfIsReal hv
      have hp : 0 < e (algebraMap K v.Completion x) :=
        h (e.toRingHom.comp (algebraMap K v.Completion))
      apply twoSq_of_arch_image e
      rw [← Real.sq_sqrt hp.le]
      exact TwoSq.sq _
    · apply twoSq_of_arch_image (ringEquivComplexOfIsComplex hv)
      exact twoSq_of_minus_one ⟨Complex.I, Complex.I_mul_I.symm⟩ _

end Sun24

end Arch

section Idele

open NumberField IsDedekindDomain
open scoped NumberField TensorProduct

namespace Sun24

variable {K : Type} [Field K] [NumberField K]

private noncomputable def markedIdele (u v : Kˣ) : IdeleGroup K := by
  classical
  let f (w : HeightOneSpectrum (𝓞 K)) : (w.adicCompletion K)ˣ :=
    if (2 : 𝓞 K) ∈ w.asIdeal then (IdeleGroup.principalIdele K v).2 w else 1
  refine ⟨(IdeleGroup.principalIdele K u).1, f, ?_⟩
  filter_upwards [(IdeleGroup.principalIdele K v).2.property] with w hw
  change f w ∈ (w.adicCompletionIntegers K).units
  unfold f
  split
  · exact hw
  · exact Subgroup.one_mem _

open scoped Classical in
private theorem marked_fin (u v : Kˣ) (w : HeightOneSpectrum (𝓞 K)) :
    (IdeleGroup.finiteComponent w (markedIdele u v)).val =
      if (2 : 𝓞 K) ∈ w.asIdeal then algebraMap K (w.adicCompletion K) v.val else 1 := by
  classical
  change (if (2 : 𝓞 K) ∈ w.asIdeal then
    IdeleGroup.finiteComponent w (IdeleGroup.principalIdele K v) else 1).val = _
  split
  · exact IdeleGroup.finiteComponent_principalIdele v w
  · rfl

private theorem marked_inf (u v : Kˣ) (w : InfinitePlace K) :
    (IdeleGroup.infiniteComponent w (markedIdele u v)).val =
      algebraMap K w.Completion u.val :=
  IdeleGroup.infiniteComponent_principalIdele u w

private theorem marked_product (u v : Kˣ) :
    markedIdele u v = markedIdele u 1 * markedIdele 1 v := by
  classical
  apply Prod.ext
  · change (IdeleGroup.principalIdele K u).1 =
      (IdeleGroup.principalIdele K u).1 * (IdeleGroup.principalIdele K 1).1
    rw [map_one, Prod.fst_one, mul_one]
  · apply Subtype.ext
    funext w
    apply Units.ext
    change (IdeleGroup.finiteComponent w (markedIdele u v)).val =
      (IdeleGroup.finiteComponent w (markedIdele u 1) *
        IdeleGroup.finiteComponent w (markedIdele 1 v)).val
    rw [Units.val_mul, marked_fin, marked_fin, marked_fin]
    simp

private theorem class_lift
    (L : Type) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    (a : IdeleGroup K)
    (ha : QuotientGroup.mk' (IdeleGroup.principalSubgroup K) a ∈
      (RelativeIdeleGroup.classNorm K L).range) :
    ∃ d : Kˣ, IdeleGroup.principalIdele K d / a ∈
      (RelativeIdeleGroup.norm K L).range := by
  obtain ⟨b,hb⟩ := ha
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective b
  have hh : a / RelativeIdeleGroup.norm K L y ∈ IdeleGroup.principalSubgroup K :=
    QuotientGroup.eq_iff_div_mem.mp hb.symm
  obtain ⟨d,hd⟩ := hh
  refine ⟨d,y⁻¹,?_⟩
  rw [hd,map_inv]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm a, mul_assoc, mul_inv_cancel, mul_one]

private theorem matching_signs (u v : Kˣ)
    [Fact (¬ IsSquare (-1 : K))] [NumberField (QuadraticAlgebra K (-1) 0)]
    (ha : QuotientGroup.mk' (IdeleGroup.principalSubgroup K) (markedIdele u v) ∈
      (RelativeIdeleGroup.classNorm K (QuadraticAlgebra K (-1) 0)).range) :
    Compatible u.val v.val := by
  classical
  let L := QuadraticAlgebra K (-1) 0
  obtain ⟨d, y, hy⟩ := class_lift L _ ha
  have hfin (w : HeightOneSpectrum (𝓞 K)) :
      TwoSq (algebraMap K (w.adicCompletion K) d.val /
        (IdeleGroup.finiteComponent w (markedIdele u v)).val) := by
    have hr := (tensor_norm_iff K (IdeleGroup.finiteComponent w
      (IdeleGroup.principalIdele K d / markedIdele u v))).mp (by
        rw [← hy, RelativeIdeleGroup.finiteComponent_norm]
        exact ⟨RelativeIdeleGroup.finiteComponent (K := K) (L := L) w y, rfl⟩)
    rw [map_div, Units.val_div_eq_div_val, IdeleGroup.finiteComponent_principalIdele] at hr
    exact hr
  refine ⟨d, d.ne_zero, ?_, ?_, ?_⟩
  · intro w hw
    have hr := hfin w
    rw [marked_fin, ite_eq_right hw, div_one] at hr
    exact hr
  · intro w hw
    have hr := hfin w
    rw [marked_fin, ite_eq_left hw] at hr
    rw [map_div₀]
    exact hr
  · apply (arch_norm_iff _ (div_ne_zero d.ne_zero u.ne_zero)).mp
    intro w
    have hr := (tensor_norm_iff K (IdeleGroup.infiniteComponent w
      (IdeleGroup.principalIdele K d / markedIdele u v))).mp (by
        rw [← hy, RelativeIdeleGroup.infiniteComponent_norm]
        exact ⟨RelativeIdeleGroup.infiniteComponent (K := K) (L := L) w y, rfl⟩)
    rw [map_div, Units.val_div_eq_div_val, IdeleGroup.infiniteComponent_principalIdele,
      marked_inf] at hr
    rw [map_div₀]
    exact hr

private theorem pair_of_nontrivial_classes {G : Type} [Group G]
    (h : Nat.card G = 2) (x y : G) (hx : x ≠ 1) (hy : y ≠ 1) : x*y = 1 := by
  have hn := (Nat.card_eq_two_iff' (1 : G)).mp h
  have he := hn.unique (show x⁻¹ ≠ 1 by simpa using hx) hy
  rw [← he, mul_inv_cancel]

theorem patch_by_index [Fact (¬ IsSquare (-1 : K))]
    [NumberField (QuadraticAlgebra K (-1) 0)]
    (hc : (RelativeIdeleGroup.classNorm K (QuadraticAlgebra K (-1) 0)).range.index = 2)
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : ¬ Compatible a 1) (h2 : ¬ Compatible 1 b) : Compatible a b := by
  let u := Units.mk0 a ha
  let v := Units.mk0 b hb
  let _ : IsMulCommutative (IdeleClassGroup K) := ⟨⟨fun x y ↦ mul_comm x y⟩⟩
  let N := (RelativeIdeleGroup.classNorm K (QuadraticAlgebra K (-1) 0)).range
  let π := (QuotientGroup.mk' N).comp (QuotientGroup.mk' (IdeleGroup.principalSubgroup K))
  have hπ (x y : Kˣ) (he : π (markedIdele x y) = 1) : Compatible x.val y.val :=
    matching_signs x y ((QuotientGroup.eq_one_iff _).mp he)
  apply hπ u v
  rw [marked_product, map_mul]
  exact pair_of_nontrivial_classes (G := IdeleClassGroup K ⧸ N) hc _ _
    (fun he ↦ h1 (hπ u 1 he)) (fun he ↦ h2 (hπ 1 v he))

end Sun24

end Idele

section Gaussian

open NumberField IsDedekindDomain
open scoped NumberField TensorProduct

namespace Sun24

theorem gaussian_patch (law : CyclicNormLaw)
    (K : Type) [Field K] [NumberField K] (u v : K) (hu : u ≠ 0) (hv : v ≠ 0)
    (h1 : ¬ Compatible u 1) (h2 : ¬ Compatible 1 v) : Compatible u v := by
  by_cases h : IsSquare (-1 : K)
  · exfalso
    apply h1
    refine ⟨1,one_ne_zero,?_,?_,?_⟩
    · intro w _
      rw [map_one]
      exact TwoSq.one
    · intro w _
      rw [div_one,map_one]
      exact TwoSq.one
    · intro f
      obtain ⟨i,hi⟩ := h
      have hh := congrArg f hi
      rw [map_neg,map_one,map_mul] at hh
      nlinarith [sq_nonneg (f i)]
  let _ : Fact (¬ IsSquare (-1 : K)) := ⟨h⟩
  let _ : NumberField (QuadraticAlgebra K (-1) 0) :=
    NumberField.of_module_finite K _
  apply patch_by_index _ u v hu hv h1 h2
  exact (law K (QuadraticAlgebra K (-1) 0)).1.trans
    (QuadraticAlgebra.finrank_eq_two _ _)

theorem gaussian_hasse (law : CyclicNormLaw)
    (K : Type) [Field K] [NumberField K] (x : K)
    (hr : ∀ f : K →+* ℝ, 0 < f x)
    (hf : ∀ v : HeightOneSpectrum (𝓞 K), TwoSq (algebraMap K (v.adicCompletion K) x)) :
    TwoSq x := by
  by_cases hz : x = 0
  · exact ⟨0,0,by simp [hz]⟩
  by_cases h : IsSquare (-1 : K)
  · exact twoSq_of_minus_one h x
  let _ : Fact (¬ IsSquare (-1 : K)) := ⟨h⟩
  let _ : NumberField (QuadraticAlgebra K (-1) 0) :=
    NumberField.of_module_finite K _
  let u := Units.mk0 x hz
  apply (norm_range_iff u).mp
  apply (law K (QuadraticAlgebra K (-1) 0)).2
  · intro w
    apply (tensor_norm_iff K _).mpr
    rw [IdeleGroup.infiniteComponent_principalIdele]
    exact (arch_norm_iff x hz).mpr hr w
  · intro w
    apply (tensor_norm_iff K _).mpr
    rw [IdeleGroup.finiteComponent_principalIdele]
    exact hf w

end Sun24

end Gaussian

section Reciprocity

open GlobalClassFieldTheory.ClassFieldAxiom

namespace Sun24

theorem cyclic_norm_law : CyclicNormLaw := by
  intro K L _ _ _ _ _ _ _ _
  refine ⟨relativeIdeleClassNorm_index_eq_finrank_cyclic K L, ?_⟩
  intro u hi hf
  change u ∈ globalFieldNormSubgroup K L
  rw [hasseNormPrinciple_cyclic]
  change IdeleGroup.principalIdele K u ∈ allPlaceLocalNormCondition (K := K) (L := L)
  rw [← relativeIdeleNorm_range_eq_allPlaceLocalNormCondition]
  exact (mem_relativeIdeleNorm_range_iff_localTensorNorms (K := K) (L := L) _).mpr ⟨hi,hf⟩

end Sun24

end Reciprocity

theorem Conjectures.Oeis.Sun24AllPositiveRationalCoverage : (by
  classical
  exact ∀ N : ℕ, 1 ≤ N →
    ∃ a b y z w : ℚ, 0 < a ∧ 0 < b ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧
      (N : ℚ) = a ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧ b ^ 2 = a ^ 2 + 24 * y) := by
  exact Sun24.from_core
    (Sun24.core_from_norms (Sun24.gaussian_patch Sun24.cyclic_norm_law)
      (Sun24.gaussian_hasse Sun24.cyclic_norm_law))
