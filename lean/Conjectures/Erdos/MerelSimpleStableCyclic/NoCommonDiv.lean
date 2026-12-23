import Conjectures.Goldbach.Ogp15Cyclic.CycBase

namespace Cyc

def MatDiv {κ : Type} [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) : Prop :=
  ∀ z : Matrix κ κ ℤ, IsComplexTorusHom j j z → z ≠ 0 → z.det ≠ 0

end Cyc

/-!
Common rational kernel of the commutators in an integral matrix ring.
Scalar extension uses the finite-dimensional base change results of
Lib.LinearAlgebra.BaseChange in lsernau/abc-lean (6b1a33c1a329, Apache-2.0).
-/

noncomputable section
namespace Cyc.DivCase

open Matrix Submodule

variable {I : Type} [Fintype I] [DecidableEq I]
    (S : Set (Matrix I I ℤ))

abbrev generatedReal : Subalgebra ℝ (Matrix I I ℝ) :=
  Algebra.adjoin ℝ ((fun z : Matrix I I ℤ => z.map (Int.cast : ℤ → ℝ)) '' S)

def common : Submodule ℚ (I → ℚ) :=
  ⨅ a : Subring.closure S, ⨅ b : Subring.closure S,
    ((a.val * b.val - b.val * a.val).map (Int.cast : ℤ → ℚ)).mulVecLin.ker

theorem mem_common {x : I → ℚ} :
    x ∈ common S ↔ ∀ a ∈ Subring.closure S, ∀ b ∈ Subring.closure S,
      (a * b - b * a).map (Int.cast : ℤ → ℚ) *ᵥ x = 0 := by
  simp only [common, mem_iInf, LinearMap.mem_ker, mulVecLin_apply, Subtype.forall]

theorem common_keeps (w : Matrix I I ℤ) (hw : w ∈ Subring.centralizer S)
    (x : I → ℚ) (hx : x ∈ common S) : w.map (Int.cast : ℤ → ℚ) *ᵥ x ∈ common S := by
  have le : Subring.closure S ≤ Subring.centralizer {w} := by
    refine Subring.closure_le.mpr fun a ha b hb => ?_
    have eq : b = w := hb
    rw [eq]
    exact (hw a ha).symm
  refine (mem_common S).mpr fun a ha b hb => ?_
  have comm : (a * b - b * a) * w = w * (a * b - b * a) :=
    (le (sub_mem (mul_mem ha hb) (mul_mem hb ha)) w rfl).symm
  rw [mulVec_mulVec, ← map_mul_intCast, comm, map_mul_intCast, ← mulVec_mulVec,
    (mem_common S).mp hx a ha b hb, mulVec_zero]

private theorem mem_common_real {x : I → ℝ} :
    x ∈ (common S).realSpan ↔ ∀ a ∈ Subring.closure S, ∀ b ∈ Subring.closure S,
      (a.map (Int.cast : ℤ → ℝ) * b.map (Int.cast : ℤ → ℝ) -
       b.map (Int.cast : ℤ → ℝ) * a.map (Int.cast : ℤ → ℝ)) *ᵥ x = 0 := by
  have cast (m : Matrix I I ℤ) :
      (m.map (Int.cast : ℤ → ℚ)).map (algebraMap ℚ ℝ) = m.map (Int.cast : ℤ → ℝ) :=
    map_intCast_map_ratCast m
  simp only [common, realSpan, piBaseChange_iInf, piBaseChange_ker,
    mem_iInf, LinearMap.mem_ker, mulVecLin_apply, Subtype.forall, cast]
  simp only [Matrix.map_sub _ Int.cast_sub, map_mul_intCast]

private theorem int_mem_generated {a : Matrix I I ℤ} (ha : a ∈ Subring.closure S) :
    a.map (Int.cast : ℤ → ℝ) ∈ generatedReal S := by
  let f := (Int.castRingHom ℝ).mapMatrix (m := I)
  have le : Subring.closure S ≤ (generatedReal S).toSubring.comap f :=
    Subring.closure_le.mpr fun t ht => Algebra.subset_adjoin ⟨t, ht, rfl⟩
  exact le ha

private theorem generated_le :
    (generatedReal S).toSubmodule ≤
      span ℝ ((fun z : Matrix I I ℤ => z.map (Int.cast : ℤ → ℝ)) ''
        (Subring.closure S : Set (Matrix I I ℤ))) := by
  let f := (Int.castRingHom ℝ).mapMatrix (m := I)
  rw [generatedReal, Algebra.adjoin_eq_span]
  apply span_mono
  change Submonoid.closure (f '' S) ≤ (Subring.closure S).toSubmonoid.map f.toMonoidHom
  exact Submonoid.closure_le.mpr (Set.image_mono Subring.subset_closure)

private theorem commute_on_vector (x : I → ℝ) (b : Matrix I I ℝ)
    (base : ∀ z ∈ Subring.closure S, z.map (Int.cast : ℤ → ℝ) *ᵥ b *ᵥ x =
      b *ᵥ z.map (Int.cast : ℤ → ℝ) *ᵥ x)
    (a : Matrix I I ℝ) (ha : a ∈ generatedReal S) :
    a *ᵥ b *ᵥ x = b *ᵥ a *ᵥ x := by
  have mem := generated_le S ha
  clear ha
  induction mem using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨z, hz, rfl⟩ := hm
    exact base z hz
  | zero => simp
  | add m n _ _ im in' => simp only [add_mulVec, mulVec_add, im, in']
  | smul c m _ im => simp only [smul_mulVec, mulVec_smul, im]

theorem mem_common_real_iff {x : I → ℝ} :
    x ∈ (common S).realSpan ↔ ∀ a ∈ generatedReal S, ∀ b ∈ generatedReal S,
      (a * b - b * a) *ᵥ x = 0 := by
  rw [mem_common_real]
  simp only [sub_mulVec, sub_eq_zero, ← mulVec_mulVec]
  constructor
  · intro h a ha b hb
    refine commute_on_vector S x b (fun z hz => ?_) a ha
    exact (commute_on_vector S x _ (fun t ht => h t ht z hz) b hb).symm
  · intro h a ha b hb
    exact h _ (int_mem_generated S ha) _ (int_mem_generated S hb)

theorem common_complex (J : Matrix I I ℝ)
    (lie_mem : ∀ v ∈ generatedReal S, v * J - J * v ∈ generatedReal S)
    (x : I → ℝ) (hx : x ∈ (common S).realSpan) : J *ᵥ x ∈ (common S).realSpan := by
  have h := (mem_common_real_iff S).mp hx
  refine (mem_common_real_iff S).mpr fun a ha b hb => ?_
  have jacobi : (a * b - b * a) * J =
      J * (a * b - b * a) +
      ((a * J - J * a) * b - b * (a * J - J * a)) +
      (a * (b * J - J * b) - (b * J - J * b) * a) := by noncomm_ring
  rw [mulVec_mulVec, jacobi, add_mulVec, add_mulVec, ← mulVec_mulVec,
    h a ha b hb, h _ (lie_mem a ha) b hb, h a ha _ (lie_mem b hb),
    mulVec_zero, add_zero, add_zero]

theorem generated_comm_of_common_top (top : common S = ⊤) :
    ∀ a ∈ generatedReal S, ∀ b ∈ generatedReal S, a * b = b * a := by
  intro a ha b hb
  apply sub_eq_zero.mp
  refine Matrix.ext_iff_mulVec.mpr fun x => ?_
  have mem : x ∈ (common S).realSpan := by simp [top, realSpan]
  rw [zero_mulVec]
  exact (mem_common_real_iff S).mp mem a ha b hb

end Cyc.DivCase
end

/-!
From nonsingularity of nonzero endomorphisms and a separating family of copies
to the absence of proper invariant rational complex subspaces.
The projection theorem is from New.Shimura.CMTorsion.AntilinearSubtorus
in lsernau/abc-lean (6b1a33c1a329, Apache-2.0).
-/

noncomputable section
namespace Cyc.DivCase
open Matrix

section Copies
variable {I κ : Type} [Fintype I] [Fintype κ] [DecidableEq κ]
    {j : Matrix κ κ ℝ} {J : Matrix I I ℝ}

theorem copies_kill (hs : Cyc.MatDiv j) (copies : Copies j J)
    {q D : Matrix I I ℤ} (hq : IsComplexTorusHom J J q) (ne : q ≠ 0)
    (kill : ∀ e : Matrix I I ℤ, IsComplexTorusHom J J e → D * (e * q) = 0) :
    D = 0 := by
  by_contra hD
  apply ne
  refine copies q fun a₀ b₀ ha₀ hb₀ => ?_
  by_contra h₀
  let B := b₀ * q * a₀
  have hm : B.det ≠ 0 := hs _ ((hb₀.mul hq).mul ha₀) h₀
  apply hD
  refine copies D fun a b ha _ => ?_
  have annihilate : D * a * B = 0 := by
    calc D * a * B = D * ((a * b₀) * q) * a₀ := by simp only [B, Matrix.mul_assoc]
      _ = 0 := by rw [kill _ (ha.mul hb₀), Matrix.zero_mul]
  have gone : B.det • (D * a) = 0 := by
    calc B.det • (D * a) = D * a * (B * B.adjugate) := by
            rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
      _ = 0 := by rw [← Matrix.mul_assoc, annihilate, Matrix.zero_mul]
  have vanish : D * a = 0 := (smul_eq_zero.mp gone).resolve_left hm
  rw [Matrix.mul_assoc, vanish, Matrix.mul_zero]

end Copies

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {τ : SiegelSpace ι} {j : Matrix κ κ ℝ} {N : ℕ}
    {C : Subring (Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)}

theorem invariant_dichotomy (hs : Cyc.MatDiv j) (copies : Copies j τ.complexStructure)
    (h : τ.IsAveragingRing N C) (K : Submodule ℚ (ι ⊕ ι → ℚ))
    (keeps : ∀ w ∈ C, ∀ x ∈ K, w.map (Int.cast : ℤ → ℚ) *ᵥ x ∈ K)
    (complex : ∀ x ∈ K.realSpan, τ.complexStructure *ᵥ x ∈ K.realSpan) :
    K = ⊥ ∨ K = ⊤ := by
  obtain ⟨q, hq, fixes⟩ := h.exists_isProjection_of_invariant_subtorus keeps complex
  by_cases z : q = 0
  · left
    obtain ⟨P, hP, hid⟩ := K.exists_projection_of_isDedekindDomain ℤ
    have vanish : N • P = 0 := ((fixes P).mpr hP).symm.trans (by rw [z, zero_mul])
    have hzero : P = 0 := (smul_eq_zero.mp vanish).resolve_left h.pos.ne'
    apply eq_bot_iff.mpr
    intro x hx
    simpa [hzero] using (hid x hx).symm
  · right
    have onto := (fixes q).mp hq.mul_self
    have all : q - N • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) = 0 := by
      refine copies_kill hs copies hq.hom z fun e he => ?_
      rw [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero]
      refine (fixes _).mpr fun x => ?_
      rw [map_mul_intCast, ← mulVec_mulVec]
      exact keeps e (h.le he) _ (onto x)
    simpa [Submodule.eq_top_iff'] using (fixes 1).mp (by rw [mul_one, sub_eq_zero.mp all])

end Cyc.DivCase
end

/-!
A nontrivial displacement of two Siegel complex structures cannot
generate a commutative algebra stable under the indicated derivation.
The identity for J times the displacement is adapted from
New.Shimura.CMTorsion in lsernau/abc-lean, 6b1a33c1a329
(Apache-2.0, Copyright 2026 Anthropic, PBC).
-/

noncomputable section
namespace Cyc.DivCase

open Matrix SiegelSpace

private theorem zero_of_gram {I : Type} [Fintype I]
    {G u : Matrix I I ℝ} (hp : G.PosDef) (hz : uᵀ * G * u = 0) : u = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [zero_mulVec]
  by_contra h
  have pos : 0 < star x ⬝ᵥ ((uᴴ * G * u) *ᵥ x) := by
    simpa only [star_mulVec, dotProduct_mulVec, vecMul_vecMul] using
      hp.dotProduct_mulVec_pos h
  simp [conjTranspose_eq_transpose_of_trivial, hz] at pos

variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ τ' : SiegelSpace ι}

theorem eq_of_commuting_displacement
    (A : Subalgebra ℝ (Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))
    (u_mem : τ.complexStructure - τ'.complexStructure ∈ A)
    (lie_mem : ∀ v ∈ A, v * τ.complexStructure - τ.complexStructure * v ∈ A)
    (comm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : τ = τ' := by
  let u := τ.complexStructure - τ'.complexStructure
  have ju : τ.complexStructure * u ∈ A := by
    have he : τ.complexStructure * u =
        (2⁻¹ : ℝ) • (u * u - (u * τ.complexStructure - τ.complexStructure * u)) := by
      simp only [u, mul_sub, sub_mul, complexStructure_mul_self]
      module
    rw [he]
    exact A.smul_mem (sub_mem (mul_mem u_mem u_mem) (lie_mem u u_mem)) _
  have flip : τ'.complexStructure * u = -(u * τ.complexStructure) := by
    simp only [u, mul_sub, sub_mul, complexStructure_mul_self]
    abel
  have zero : (τ.complexStructure + τ'.complexStructure) * (u * u) = 0 := by
    rw [add_mul, ← mul_assoc, ← mul_assoc τ'.complexStructure, flip,
      neg_mul, mul_assoc u, comm u u_mem _ ju, add_neg_cancel]
  have sq : u * u = 0 := by
    apply (τ.posDef_polarizationForm.add τ'.posDef_polarizationForm).isUnit.mul_right_inj.mp
    rw [mul_zero, polarizationForm, polarizationForm, ← mul_add, mul_assoc, zero, mul_zero]
  have skew : uᵀ * Matrix.J ι ℝ = -(Matrix.J ι ℝ * u) := by
    simp only [u, transpose_sub, sub_mul, transpose_complexStructure_mul_J, mul_sub]
    abel
  have kill : u * (τ.complexStructure * u) = 0 := by
    rw [comm u u_mem _ ju, mul_assoc, sq, mul_zero]
  have gram : uᵀ * τ.polarizationForm * u = 0 := by
    rw [polarizationForm, ← mul_assoc, skew, neg_mul, neg_mul,
      mul_assoc, mul_assoc, kill, mul_zero, neg_zero]
  exact complexStructure_injective (sub_eq_zero.mp (zero_of_gram τ.posDef_polarizationForm gram))

end Cyc.DivCase
end

namespace Cyc.DivCase

open Matrix

theorem no_common {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {τ τ' : SiegelSpace ι} {j : Matrix κ κ ℝ} {S : Set (Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)} {N : ℕ}
    (hne : τ ≠ τ') (hs : Cyc.MatDiv j) (copies : Copies j τ.complexStructure)
    (h : τ.IsAveragingRing N (Subring.centralizer S))
    (u_mem : τ.complexStructure - τ'.complexStructure ∈ generatedReal S)
    (lie_mem : ∀ v ∈ generatedReal S,
      v * τ.complexStructure - τ.complexStructure * v ∈ generatedReal S)
    (x : ι ⊕ ι → ℚ)
    (hx : ∀ a ∈ Subring.closure S, ∀ b ∈ Subring.closure S,
      (a * b - b * a).map (Int.cast : ℤ → ℚ) *ᵥ x = 0) : x = 0 := by
  obtain bot | top := invariant_dichotomy hs copies h (common S)
    (common_keeps S) (common_complex S _ lie_mem)
  · have mem := (mem_common S).mpr hx
    simpa [bot] using mem
  · exact (hne (eq_of_commuting_displacement (generatedReal S) u_mem lie_mem
      (generated_comm_of_common_top S top))).elim

end Cyc.DivCase
