import Conjectures.Erdos.MerelAllDimensions.M071

noncomputable section
namespace Subq
open Matrix Module

variable {I : Type} [Fintype I] [DecidableEq I] {N p : ℕ}
  {C : Subring (Matrix I I ℤ)}

theorem inner_inv {F : Type} [Field F] (A : Matrix I I F) :
    ∃ X : Matrix I I F, A * X * A = A := by
  let f := A.mulVecLin
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨l,hl⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  refine ⟨LinearMap.toMatrix' (g.comp l), ext_iff_mulVec.2 fun x ↦ ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  have h : l (f x) = f.rangeRestrict x :=
    LinearMap.congr_fun hl (f.rangeRestrict x)
  change f (g (l (f x))) = f x
  rw [h]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict x))

theorem mod_inv [Fact p.Prime] (A : Matrix I I ℤ) :
    ∃ X Z : Matrix I I ℤ, A * X * A = A + p • Z := by
  obtain ⟨Y, hy⟩ := inner_inv (A.map (Int.cast : ℤ → ZMod p))
  let X : Matrix I I ℤ := Y.map fun a ↦ (a.val : ℤ)
  have hx : X.map (Int.cast : ℤ → ZMod p) = Y := by ext; simp [X]
  have hz (i j) : ∃ t : ℤ, (A * X * A - A) i j = p * t := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    have h : (A * X * A).map (Int.cast : ℤ → ZMod p) = A.map (Int.cast : ℤ → ZMod p) := by
      rw [map_mul_intCast, map_mul_intCast, hx, hy]
    rw [Matrix.sub_apply, Int.cast_sub, sub_eq_zero]
    exact congrFun (congrFun h i) j
  choose Z hZ using hz
  refine ⟨X,Matrix.of Z,?_⟩
  ext i j
  simpa [add_comm, nsmul_eq_mul] using sub_eq_iff_eq_add.mp (show
    (A * X * A) i j - A i j = (p : ℤ) * Z i j from hZ i j)

theorem trace_regular (den : HasTraceDenominator C N) {x y : Matrix I I ℤ} (hx : x ∈ C)
    (hy : y ∈ C) (test : ∀ w ∈ C, (x * w).trace = (y * w).trace) : x = y := by
  ext i j
  obtain ⟨e, he, eq⟩ := den.exists_projection (single j i 1)
  have h := test e he
  rw [trace_mul_comm x, trace_mul_comm y, eq _ hx, eq _ hy, trace_single_mul, trace_single_mul,
    one_smul, one_smul] at h
  exact mul_left_cancel₀ (by exact_mod_cast den.pos.ne' : (N : ℤ) ≠ 0) h

theorem trace_inv [Fact p.Prime] (den : HasTraceDenominator C N)
    (A : Matrix I I ℤ) (ha : A ∈ C) :
    ∃ Y ∈ C, ∃ Z, A * Y * A = N • A + p • Z := by
  obtain ⟨X,W,hw⟩ := mod_inv (p := p) A
  obtain ⟨Y,hy,ty⟩ := den.exists_projection X
  obtain ⟨Z,hz,tz⟩ := den.exists_projection W
  refine ⟨Y,hy,Z,trace_regular den (mul_mem (mul_mem ha hy) ha)
    (add_mem (nsmul_mem ha _) (nsmul_mem hz _)) ?_⟩
  intro w h
  have cycle (B : Matrix I I ℤ) : (A * B * A * w).trace = (B * (A * w * A)).trace := by
    rw [Matrix.mul_assoc A B, Matrix.mul_assoc A, trace_mul_comm A]
    simp only [Matrix.mul_assoc]
  rw [cycle, ty _ (mul_mem (mul_mem ha h) ha), ← cycle, hw]
  simp only [Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, tz _ h]
  simp only [nsmul_eq_mul]
  ring

end Subq
end
