import Mathlib

open Matrix Module
private theorem block_rank {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℚ) (B : Matrix (Fin n) (Fin m) ℚ)
    (C : Matrix (Fin m) (Fin n) ℚ) (D : Matrix (Fin m) (Fin m) ℚ)
    (h : IsUnit A.det) :
    (fromBlocks A B C D).rank = n + (D - C * A⁻¹ * B).rank := by
  let L := fromBlocks A B C D
  let P := D - C * A⁻¹ * B
  have eq (x : Fin n ⊕ Fin m → ℚ) : L *ᵥ x = 0 ↔
      x ∘ Sum.inl = - (A⁻¹ *ᵥ (B *ᵥ (x ∘ Sum.inr))) ∧ P *ᵥ (x ∘ Sum.inr) = 0 := by
    unfold L P
    rw [fromBlocks_mulVec]
    constructor
    · intro he
      have top : A *ᵥ (x ∘ Sum.inl) + B *ᵥ (x ∘ Sum.inr) = 0 := by
        funext i; exact congrFun he (Sum.inl i)
      have bot : C *ᵥ (x ∘ Sum.inl) + D *ᵥ (x ∘ Sum.inr) = 0 := by
        funext i; exact congrFun he (Sum.inr i)
      have he' := congrArg (fun t => A⁻¹ *ᵥ t) (eq_neg_of_add_eq_zero_left top)
      rw [mulVec_mulVec,nonsing_inv_mul A h,one_mulVec,mulVec_neg] at he'
      refine ⟨he',?_⟩
      rw [he',mulVec_neg,add_comm,← sub_eq_add_neg] at bot
      rw [sub_mulVec,← mulVec_mulVec,← mulVec_mulVec]
      exact bot
    · rintro ⟨he, hp⟩
      rw [sub_mulVec,← mulVec_mulVec,← mulVec_mulVec] at hp
      rw [he,mulVec_neg,mulVec_mulVec,mul_nonsing_inv A h,one_mulVec,neg_add_cancel,
        mulVec_neg,add_comm,← sub_eq_add_neg,hp]
      funext i
      cases i <;> rfl
  let p : LinearMap.ker L.mulVecLin →ₗ[ℚ] LinearMap.ker P.mulVecLin :=
    { toFun := fun x => ⟨x.val ∘ Sum.inr,(eq x.val).mp x.property |>.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have bij : Function.Bijective p := by
    constructor
    · intro x y he
      have he' : x.val ∘ Sum.inr = y.val ∘ Sum.inr := congrArg Subtype.val he
      apply Subtype.ext
      funext i
      cases i with
      | inl j =>
        have a := ((eq x.val).mp x.property).1
        have b := ((eq y.val).mp y.property).1
        rw [he'] at a
        exact congrFun (a.trans b.symm) j
      | inr j => exact congrFun he' j
    · intro y
      let x := Sum.elim (- (A⁻¹ *ᵥ (B *ᵥ y.val))) y.val
      exact ⟨⟨x,(eq x).mpr ⟨rfl,y.property⟩⟩,rfl⟩
  have he := (LinearEquiv.ofBijective p bij).finrank_eq
  have hL := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
  have hP := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [finrank_pi,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,he] at hL
  rw [finrank_pi,Fintype.card_fin] at hP
  change L.rank = n + P.rank
  unfold Matrix.rank
  omega

theorem Conjectures.Goldbach.Hpp18mScaledResidual : (by
  classical
  exact
    ∀ (n m : ℕ) (H : Matrix (Fin n) (Fin n) ℤ) (X : Matrix (Fin n) (Fin m) ℤ)
      (Y : Matrix (Fin m) (Fin m) ℤ),
      let G := (Matrix.fromBlocks H X X.transpose Y).map (fun z : ℤ => (z : ℚ))
      let R := (H.det • Y - X.transpose * H.adjugate * X).map (fun z : ℤ => (z : ℚ))
      G.PosSemidef → 0 < H.det → R.PosSemidef ∧ G.rank = n + R.rank) := by

  classical
  intro n m H X Y G R hg hd
  let φ := Int.castRingHom ℚ
  let A := H.map φ
  let B := X.map φ
  let D := Y.map φ
  have det : A.det = (H.det : ℚ) := (φ.map_det H).symm
  have pos : 0 < A.det := by rw [det]; exact_mod_cast hd
  have unit := isUnit_iff_ne_zero.mpr pos.ne'
  have eg : G = fromBlocks A B (B.transpose) D := by
    ext i j; cases i <;> cases j <;> rfl
  have adj : H.adjugate.map φ = A.adjugate := φ.map_adjugate H
  have hh : A.det • A⁻¹ = A.adjugate := by
    rw [Matrix.nonsing_inv_apply _ unit, smul_smul]
    have hu : A.det * (↑unit.unit⁻¹ : ℚ) = 1 := unit.unit.val_inv
    rw [hu,one_smul]
  have er : R = A.det • (D - B.transpose * A⁻¹ * B) := by
    have e : R = A.det • D - (X.transpose * H.adjugate * X).map φ := by
      ext i j
      change ((↑(H.det * Y i j - (X.transpose * H.adjugate * X) i j)) : ℚ) =
        A.det * (Y i j : ℚ) - ((X.transpose * H.adjugate * X) i j : ℚ)
      rw [Int.cast_sub,Int.cast_mul,det]
    rw [e, Matrix.map_mul, Matrix.map_mul, adj, ← hh, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    rfl
  rw [eg] at hg
  rw [eg,er]
  have ha : A.PosSemidef := hg.submatrix Sum.inl
  have pd := ha.posDef_iff_det_ne_zero.mpr pos.ne'
  letI : Invertible A := Matrix.invertibleOfIsUnitDet A unit
  have ps : (D - B.transpose * A⁻¹ * B).PosSemidef := by
    have sh := Matrix.PosDef.fromBlocks₁₁ B D pd
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at sh
    exact sh.mp hg
  refine ⟨ps.smul pos.le,?_⟩
  rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero pos.ne')]
  exact block_rank _ _ _ _ unit
