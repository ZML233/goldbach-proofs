import Mathlib

-- SPDX-License-Identifier: Apache-2.0

/-!
Adapted from Conjectures.BenGreen.U4Rank. We use arbitrary finite index
types and record which subspaces and matrix corrections are available.
-/
noncomputable section
namespace BGFixed.Side
open scoped BigOperators Matrix

variable {K : Type} [Field K]

abbrev Column (m K : Type) := m → K

def colSpace {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n K) : Submodule K (Column m K) :=
  LinearMap.range A.mulVecLin

def rowSpace {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n K) : Submodule K (Column n K) :=
  LinearMap.range Aᵀ.mulVecLin

lemma finrank_sup_le {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (U W : Submodule K V) :
    Module.finrank K (U ⊔ W : Submodule K V) ≤ Module.finrank K U + Module.finrank K W := by
  have := Submodule.finrank_sup_add_finrank_inf_eq U W
  omega

lemma mulVecLin_injective {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    Function.Injective (Matrix.mulVecLin : Matrix m n K → (Column n K →ₗ[K] Column m K)) := by
  intro A B h
  ext r c
  have hv := congr_fun (LinearMap.congr_fun h (Pi.single c 1)) r
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hv

lemma mulVecLin_toMatrix' {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (f : Column n K →ₗ[K] Column m K) :
    (LinearMap.toMatrix' f).mulVecLin = f := by
  apply LinearMap.ext
  intro x
  funext r
  exact congr_fun (LinearMap.congr_fun (Matrix.toLin'_toMatrix' f) x) r

lemma rank_eq_finrank_colSpace {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n K) :
    Matrix.rank A = Module.finrank K (colSpace A) := rfl

lemma rank_eq_finrank_rowSpace {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n K) :
    Matrix.rank A = Module.finrank K (rowSpace A) := by
  rw [← Matrix.rank_transpose]
  rfl

lemma colSpace_mul_eq_map {l m n : Type} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (P : Matrix l m K)
    (A : Matrix m n K) :
    colSpace (P * A) = Submodule.map P.mulVecLin (colSpace A) := by
  unfold colSpace
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]

lemma colSpace_mul_le {l m n : Type} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix l m K)
    (B : Matrix m n K) :
    colSpace (A * B) ≤ colSpace A := by
  rw [colSpace_mul_eq_map]
  rintro _ ⟨y, -, rfl⟩
  exact ⟨y, rfl⟩

lemma rowSpace_mul_le {l m n : Type} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix l m K)
    (B : Matrix m n K) :
    rowSpace (A * B) ≤ rowSpace B := by
  unfold rowSpace
  rw [Matrix.transpose_mul]
  exact colSpace_mul_le Bᵀ Aᵀ

lemma rank_mul_le_left {l m n : Type} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix l m K)
    (B : Matrix m n K) :
    Matrix.rank (A * B) ≤ Matrix.rank A :=
  Submodule.finrank_mono (colSpace_mul_le A B)

lemma rank_mul_le_right {l m n : Type} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix l m K)
    (B : Matrix m n K) :
    Matrix.rank (A * B) ≤ Matrix.rank B := by
  rw [rank_eq_finrank_rowSpace (A * B), rank_eq_finrank_rowSpace B]
  exact Submodule.finrank_mono (rowSpace_mul_le A B)

lemma colSpace_add_le {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A B : Matrix m n K) :
    colSpace (A + B) ≤ colSpace A ⊔ colSpace B := by
  rintro _ ⟨v, rfl⟩
  rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
  exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩

lemma rank_add_le {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A B : Matrix m n K) :
    Matrix.rank (A + B) ≤ Matrix.rank A + Matrix.rank B := by
  rw [rank_eq_finrank_colSpace, rank_eq_finrank_colSpace, rank_eq_finrank_colSpace]
  exact (Submodule.finrank_mono (colSpace_add_le A B)).trans (finrank_sup_le _ _)

lemma colSpace_neg_eq {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n K) :
    colSpace (-A) = colSpace A := by
  ext x
  simp only [colSpace, LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.neg_mulVec]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨-y, by simp [Matrix.mulVec_neg]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨-y, by simp [Matrix.mulVec_neg]⟩

lemma rank_neg_eq {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n K) :
    Matrix.rank (-A) = Matrix.rank A := by
  rw [rank_eq_finrank_colSpace, rank_eq_finrank_colSpace, colSpace_neg_eq]

lemma rank_smul_eq {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {c : K} (hc : c ≠ 0) (A : Matrix m n K) :
    Matrix.rank (c • A) = Matrix.rank A := by
  have h : colSpace (c • A) = colSpace A := by
    ext x
    simp only [colSpace, LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨c • y, by simp [Matrix.mulVec_smul]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨c⁻¹ • y, by simp [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc]⟩
  rw [rank_eq_finrank_colSpace, rank_eq_finrank_colSpace, h]

lemma rank_sub_le {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A B : Matrix m n K) :
    Matrix.rank (A - B) ≤ Matrix.rank A + Matrix.rank B := by
  rw [sub_eq_add_neg]
  calc Matrix.rank (A + -B) ≤ Matrix.rank A + Matrix.rank (-B) := rank_add_le A (-B)
    _ = Matrix.rank A + Matrix.rank B := by rw [rank_neg_eq]

lemma rank_eq_zero_iff {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n K) :
    Matrix.rank A = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [rank_eq_finrank_colSpace, Submodule.finrank_eq_zero] at h
    have hlin : A.mulVecLin = 0 := LinearMap.range_eq_bot.mp h
    exact mulVecLin_injective (by simpa using hlin)
  · rintro rfl
    simp [Matrix.rank]

lemma colSpace_smul_le {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (c : K) (A : Matrix m n K) :
    colSpace (c • A) ≤ colSpace A := by
  rintro _ ⟨v, rfl⟩
  rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec]
  exact Submodule.smul_mem _ c ⟨v, rfl⟩

lemma colSpace_sub_le {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A B : Matrix m n K) :
    colSpace (A - B) ≤ colSpace A ⊔ colSpace B := by
  rw [sub_eq_add_neg]
  simpa [colSpace_neg_eq] using colSpace_add_le A (-B)

lemma rowSpace_sub_le {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A B : Matrix m n K) :
    rowSpace (A - B) ≤ rowSpace A ⊔ rowSpace B := by
  unfold rowSpace
  rw [Matrix.transpose_sub]
  exact colSpace_sub_le Aᵀ Bᵀ

lemma projDim_def_add_inf {m : Type} [Fintype m] [DecidableEq m] (U S : Submodule K (Column m K)) :
    Module.finrank K (Submodule.map U.mkQ S) + Module.finrank K (S ⊓ U : Submodule K (Column m K)) =
      Module.finrank K S := by
  have h := LinearMap.finrank_range_add_finrank_ker (U.mkQ.domRestrict S)
  have hrange : LinearMap.range (U.mkQ.domRestrict S) = Submodule.map U.mkQ S := by
    ext x
    simp [Submodule.mem_map]
  have hker : Module.finrank K (LinearMap.ker (U.mkQ.domRestrict S)) =
      Module.finrank K (S ⊓ U : Submodule K (Column m K)) := by
    have e : LinearMap.ker (U.mkQ.domRestrict S) ≃ₗ[K] (S ⊓ U : Submodule K (Column m K)) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, (Submodule.Quotient.mk_eq_zero U).mp x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, (Submodule.Quotient.mk_eq_zero U).mpr y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  rw [hrange, hker] at h
  exact h

lemma finrank_map_eq_mkQ_of_ker {l m : Type} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] (f : Column m K →ₗ[K] Column l K)
    (U : Submodule K (Column m K)) (hker : LinearMap.ker f = U) (S : Submodule K (Column m K)) :
    Module.finrank K (Submodule.map f S) = Module.finrank K (Submodule.map U.mkQ S) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  have hrange : LinearMap.range (f.domRestrict S) = Submodule.map f S := by
    ext x
    simp [Submodule.mem_map]
  have hker1 : Module.finrank K (LinearMap.ker (f.domRestrict S)) =
      Module.finrank K (S ⊓ U : Submodule K (Column m K)) := by
    have e : LinearMap.ker (f.domRestrict S) ≃ₗ[K] (S ⊓ U : Submodule K (Column m K)) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, by rw [← hker]; exact x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y =>
          ⟨⟨y.1, y.2.1⟩, by change f y.1 = 0; rw [← LinearMap.mem_ker, hker]; exact y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  rw [hrange, hker1] at h1
  have h2 := projDim_def_add_inf U S
  omega

lemma finrank_map_of_injective {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V]
    (g : V →ₗ[K] W) (hg : Function.Injective g) (T : Submodule K V) :
    Module.finrank K (Submodule.map g T) = Module.finrank K T := by
  have h := LinearMap.finrank_range_add_finrank_ker (g.domRestrict T)
  have hrange : LinearMap.range (g.domRestrict T) = Submodule.map g T := by
    ext x
    simp [Submodule.mem_map]
  have hker : LinearMap.ker (g.domRestrict T) = ⊥ := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_bot,
      Subtype.ext_iff, ZeroMemClass.coe_zero]
    exact ⟨fun h0 => hg (by simpa using h0), fun h0 => by simp [h0]⟩
  rw [hrange, hker, finrank_bot, add_zero] at h
  exact h

lemma finrank_map_inf_eq_mkQ_of_ker {l m : Type} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] (f : Column m K →ₗ[K] Column l K)
    (U : Submodule K (Column m K)) (hker : LinearMap.ker f = U)
    (S₁ S₂ : Submodule K (Column m K)) :
    Module.finrank K (Submodule.map f S₁ ⊓ Submodule.map f S₂ : Submodule K (Column l K)) =
      Module.finrank K (Submodule.map U.mkQ S₁ ⊓ Submodule.map U.mkQ S₂ :
        Submodule K ((Column m K) ⧸ U)) := by
  let g : (Column m K ⧸ U) →ₗ[K] Column l K := U.liftQ f (by rw [← hker])
  have hg_inj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker, Submodule.mkQ_map_self]
  have hcomp : ∀ S : Submodule K (Column m K),
      Submodule.map f S = Submodule.map g (Submodule.map U.mkQ S) := by
    intro S
    rw [← Submodule.map_comp]
    have hfg : g.comp U.mkQ = f := Submodule.liftQ_mkQ U f (by rw [← hker])
    rw [hfg]
  rw [hcomp S₁, hcomp S₂, ← Submodule.map_inf _ hg_inj]
  exact finrank_map_of_injective g hg_inj _

lemma finrank_le_mkQ_add_mkQ_add_inf {m : Type} [Fintype m] [DecidableEq m] (W U₁ U₂ : Submodule K (Column m K)) :
    Module.finrank K W ≤
      Module.finrank K (Submodule.map U₁.mkQ W) +
      Module.finrank K (Submodule.map U₂.mkQ W) +
      Module.finrank K (U₁ ⊓ U₂ : Submodule K (Column m K)) := by
  have h1 := projDim_def_add_inf U₁ W
  have h2 := projDim_def_add_inf U₂ W
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ U₁) (W ⊓ U₂)
  have hle1 : Module.finrank K ((W ⊓ U₁) ⊔ (W ⊓ U₂) : Submodule K (Column m K)) ≤ Module.finrank K W :=
    Submodule.finrank_mono (sup_le inf_le_left inf_le_left)
  have hle2 : Module.finrank K ((W ⊓ U₁) ⊓ (W ⊓ U₂) : Submodule K (Column m K)) ≤
      Module.finrank K (U₁ ⊓ U₂ : Submodule K (Column m K)) :=
    Submodule.finrank_mono (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
  omega

lemma exists_proj_ker {m : Type} [Fintype m] [DecidableEq m] (U : Submodule K (Column m K)) :
    ∃ P : Matrix m m K,
      P * P = P ∧ LinearMap.ker P.mulVecLin = U ∧ colSpace (1 - P) = U := by
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  let q := Submodule.projectionOnto W U hUW.symm
  let f : Column m K →ₗ[K] Column m K := W.subtype.comp q
  let P : Matrix m m K := LinearMap.toMatrix' f
  have hP : P.mulVecLin = f := mulVecLin_toMatrix' f
  have hq_left : ∀ w ∈ W, (q w : Column m K) = w := fun w hw =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hUW.symm ⟨w, hw⟩)
  have hq_right : ∀ u ∈ U, (q u : Column m K) = 0 := fun u hu =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_right hUW.symm ⟨u, hu⟩)
  have hf_id : f.comp f = f := by
    apply LinearMap.ext
    intro x
    exact hq_left (q x : Column m K) (q x).2
  have hPP : P * P = P := by
    apply mulVecLin_injective
    rw [Matrix.mulVecLin_mul, hP, hf_id]
  have hker : LinearMap.ker P.mulVecLin = U := by
    rw [hP]
    ext x
    simp only [LinearMap.mem_ker, f, LinearMap.comp_apply, Submodule.coe_subtype]
    constructor
    · intro hx
      have htop : x ∈ W ⊔ U := by rw [hUW.symm.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp htop with ⟨w, hw, u, hu, rfl⟩
      have hqw : (q (w + u) : Column m K) = w := by
        have hadd : (q (w + u) : Column m K) = (q w : Column m K) + (q u : Column m K) := by
          simp [map_add]
        rw [hadd, hq_left w hw, hq_right u hu, add_zero]
      rw [hqw] at hx
      rw [hx, zero_add]
      exact hu
    · intro hx
      exact hq_right x hx
  have hcol : colSpace (1 - P) = U := by
    ext x
    simp only [colSpace, LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      rw [← hker, LinearMap.mem_ker]
      have hsub : (1 - P).mulVecLin y = y - P.mulVecLin y := by simp
      rw [hsub, map_sub, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hPP, sub_self]
    · intro hx
      refine ⟨x, ?_⟩
      have hPx : P.mulVecLin x = 0 := by rw [← LinearMap.mem_ker, hker]; exact hx
      simp [hPx]
  exact ⟨P, hPP, hker, hcol⟩

def projMat {m : Type} [Fintype m] [DecidableEq m] (U : Submodule K (Column m K)) : Matrix m m K :=
  Classical.choose (exists_proj_ker U)

lemma projMat_ker {m : Type} [Fintype m] [DecidableEq m] (U : Submodule K (Column m K)) :
    LinearMap.ker (projMat U).mulVecLin = U :=
  (Classical.choose_spec (exists_proj_ker U)).2.1

lemma projMat_one_sub_colSpace {m : Type} [Fintype m] [DecidableEq m] (U : Submodule K (Column m K)) :
    colSpace (1 - projMat U) = U :=
  (Classical.choose_spec (exists_proj_ker U)).2.2

lemma rank_one_sub_projMat {m : Type} [Fintype m] [DecidableEq m] (U : Submodule K (Column m K)) :
    Matrix.rank (1 - projMat U) = Module.finrank K U := by
  rw [rank_eq_finrank_colSpace]
  exact congrArg (fun S : Submodule K (Column m K) => Module.finrank K S) (projMat_one_sub_colSpace U)

lemma projMat_mul_eq_of_le {m : Type} [Fintype m] [DecidableEq m] {U₁ U₂ : Submodule K (Column m K)} (h : U₁ ≤ U₂) :
    projMat U₂ * projMat U₁ = projMat U₂ := by
  apply mulVecLin_injective
  apply LinearMap.ext
  intro x
  rw [Matrix.mulVecLin_mul, LinearMap.comp_apply]
  have hmem : x - (projMat U₁).mulVecLin x ∈ U₂ := by
    have h1 : x - (projMat U₁).mulVecLin x ∈ colSpace (1 - projMat U₁) := ⟨x, by simp⟩
    rw [projMat_one_sub_colSpace] at h1
    exact h h1
  have h0 : (projMat U₂).mulVecLin (x - (projMat U₁).mulVecLin x) = 0 := by
    rw [← LinearMap.mem_ker, projMat_ker]
    exact hmem
  rw [map_sub, sub_eq_zero] at h0
  exact h0.symm

end BGFixed.Side

end

/-!
Adapted from Conjectures.BenGreen.U4Rank. We use arbitrary finite index
types and record which subspaces and matrix corrections are available.
-/
noncomputable section
namespace BGFixed.Side
open scoped BigOperators Matrix

variable {K : Type} [Field K]

lemma exists_three_way_proj {m : Type} [Fintype m] [DecidableEq m] (A B : Submodule K (Column m K)) :
    ∃ P₀ P₁ P₂ : Matrix m m K,
      P₀ + P₁ + P₂ = 1 ∧
      colSpace P₀ ≤ B ∧
      colSpace P₁ ≤ A ∧
      LinearMap.ker (P₁ + P₂).mulVecLin = B ∧
      LinearMap.ker P₂.mulVecLin = A ⊔ B ∧
      (P₁ + P₂) * P₁ = P₁ ∧
      P₁ * (P₁ + P₂) = P₁ := by
  obtain ⟨A₁sub, hA₁sub⟩ := Submodule.exists_isCompl ((A ⊓ B).comap A.subtype)
  let A₁ : Submodule K (Column m K) := Submodule.map A.subtype A₁sub
  have hA₁_le : A₁ ≤ A := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hA₁_disj : Disjoint A₁ B := by
    rw [Submodule.disjoint_def]
    intro x hxA₁ hxB
    rcases hxA₁ with ⟨y, hy1, rfl⟩
    have hy2 : y ∈ (A ⊓ B).comap A.subtype := ⟨y.2, hxB⟩
    have hy0 : y = 0 := by
      have hbot := hA₁sub.inf_eq_bot
      have hmem : y ∈ (A ⊓ B).comap A.subtype ⊓ A₁sub := ⟨hy2, hy1⟩
      rw [hbot] at hmem
      exact hmem
    simp [hy0]
  have hBA₁ : B ⊔ A₁ = A ⊔ B := by
    apply le_antisymm
    · exact sup_le le_sup_right (hA₁_le.trans le_sup_left)
    · refine sup_le ?_ le_sup_left
      intro x hxA
      have htop : (⟨x, hxA⟩ : A) ∈ (A ⊓ B).comap A.subtype ⊔ A₁sub := by
        rw [hA₁sub.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp htop with ⟨u, hu, v, hv, huv⟩
      have hx : x = u.1 + v.1 := congrArg Subtype.val huv.symm
      rw [hx]
      exact Submodule.add_mem_sup hu.2 ⟨v, hv, rfl⟩
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (A ⊔ B)
  have hB_compl : IsCompl B (A₁ ⊔ W) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxB hxAW
      rcases Submodule.mem_sup.mp hxAW with ⟨a, ha, w, hw, rfl⟩
      have hwAB : w ∈ A ⊔ B := by
        have h1 : a + w - a ∈ A ⊔ B :=
          Submodule.sub_mem _ (Submodule.mem_sup_right hxB) (Submodule.mem_sup_left (hA₁_le ha))
        simpa using h1
      have hw0 : w = 0 := Submodule.disjoint_def.mp hW.disjoint w hwAB hw
      subst hw0
      rw [add_zero] at hxB ⊢
      exact Submodule.disjoint_def.mp hA₁_disj a ha hxB
    · rw [codisjoint_iff, ← sup_assoc, hBA₁, hW.sup_eq_top]
  let q₀ := Submodule.projectionOnto B (A₁ ⊔ W) hB_compl
  let q₂ := Submodule.projectionOnto W (A ⊔ B) hW.symm
  let f₀ : Column m K →ₗ[K] Column m K := B.subtype.comp q₀
  let f₂ : Column m K →ₗ[K] Column m K := W.subtype.comp q₂
  let f₁ : Column m K →ₗ[K] Column m K := LinearMap.id - f₀ - f₂
  let P₀ : Matrix m m K := LinearMap.toMatrix' f₀
  let P₁ : Matrix m m K := LinearMap.toMatrix' f₁
  let P₂ : Matrix m m K := LinearMap.toMatrix' f₂
  have hP₀ : P₀.mulVecLin = f₀ := mulVecLin_toMatrix' f₀
  have hP₁ : P₁.mulVecLin = f₁ := mulVecLin_toMatrix' f₁
  have hP₂ : P₂.mulVecLin = f₂ := mulVecLin_toMatrix' f₂
  have hf₀_B : ∀ b ∈ B, f₀ b = b := fun b hb =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hB_compl ⟨b, hb⟩)
  have hf₀_AW : ∀ y ∈ A₁ ⊔ W, f₀ y = 0 := fun y hy =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_right hB_compl ⟨y, hy⟩)
  have hf₂_AB : ∀ y ∈ A ⊔ B, f₂ y = 0 := fun y hy =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_right hW.symm ⟨y, hy⟩)
  have hf₂_W : ∀ w ∈ W, f₂ w = w := fun w hw =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hW.symm ⟨w, hw⟩)
  have hdecomp : ∀ x : Column m K, ∃ b ∈ B, ∃ a ∈ A₁, ∃ w ∈ W, x = b + a + w := by
    intro x
    have hx1 : x ∈ (A ⊔ B) ⊔ W := by rw [hW.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx1 with ⟨u, hu, w, hw, rfl⟩
    rw [← hBA₁] at hu
    rcases Submodule.mem_sup.mp hu with ⟨b, hb, a, ha, rfl⟩
    exact ⟨b, hb, a, ha, w, hw, rfl⟩
  have hf₁_eval : ∀ x : Column m K, f₁ x ∈ A₁ := by
    intro x
    rcases hdecomp x with ⟨b, hb, a, ha, w, hw, rfl⟩
    have h0 : f₀ (b + a + w) = b := by
      rw [map_add, map_add, hf₀_B b hb, hf₀_AW a (Submodule.mem_sup_left ha),
        hf₀_AW w (Submodule.mem_sup_right hw), add_zero, add_zero]
    have h2 : f₂ (b + a + w) = w := by
      rw [map_add, map_add, hf₂_AB b (Submodule.mem_sup_right hb),
        hf₂_AB a (Submodule.mem_sup_left (hA₁_le ha)), hf₂_W w hw, zero_add, zero_add]
    have h1 : f₁ (b + a + w) = a := by
      simp only [f₁, LinearMap.sub_apply, LinearMap.id_apply, h0, h2]
      abel
    rw [h1]
    exact ha
  refine ⟨P₀, P₁, P₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply mulVecLin_injective
    apply LinearMap.ext
    intro x
    simp only [Matrix.mulVecLin_add, Matrix.mulVecLin_one, LinearMap.add_apply, hP₀, hP₁, hP₂,
      f₁, LinearMap.sub_apply, LinearMap.id_apply]
    abel
  · rintro _ ⟨x, rfl⟩
    rw [hP₀]
    exact (q₀ x).2
  · rintro _ ⟨x, rfl⟩
    rw [hP₁]
    exact hA₁_le (hf₁_eval x)
  · ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_add, hP₁, hP₂, f₁,
      LinearMap.sub_apply, LinearMap.id_apply, sub_add_cancel, sub_eq_zero]
    constructor
    · intro hx
      rw [hx]
      exact (q₀ x).2
    · intro hx
      exact (hf₀_B x hx).symm
  · rw [hP₂]
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx
      rcases hdecomp x with ⟨b, hb, a, ha, w, hw, rfl⟩
      have h2 : f₂ (b + a + w) = w := by
        rw [map_add, map_add, hf₂_AB b (Submodule.mem_sup_right hb),
          hf₂_AB a (Submodule.mem_sup_left (hA₁_le ha)), hf₂_W w hw, zero_add, zero_add]
      rw [h2] at hx
      rw [hx, add_zero]
      exact Submodule.add_mem _ (Submodule.mem_sup_right hb) (Submodule.mem_sup_left (hA₁_le ha))
    · intro hx
      exact hf₂_AB x hx
  · apply mulVecLin_injective
    apply LinearMap.ext
    intro x
    have h12 : (P₁ + P₂).mulVecLin = LinearMap.id - f₀ := by
      rw [Matrix.mulVecLin_add, hP₁, hP₂]
      simp [f₁]
    rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, hP₁, h12]
    simp only [LinearMap.sub_apply, LinearMap.id_apply]
    rw [hf₀_AW (f₁ x) (Submodule.mem_sup_left (hf₁_eval x)), sub_zero]
  · apply mulVecLin_injective
    apply LinearMap.ext
    intro x
    have h12 : (P₁ + P₂).mulVecLin = LinearMap.id - f₀ := by
      rw [Matrix.mulVecLin_add, hP₁, hP₂]
      simp [f₁]
    rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, hP₁, h12]
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub]
    have hf₀_id : f₀ (f₀ x) = f₀ x := hf₀_B _ (q₀ x).2
    have hf₂_f₀ : f₂ (f₀ x) = 0 := hf₂_AB _ (Submodule.mem_sup_right (q₀ x).2)
    change f₁ x - (f₀ x - f₀ (f₀ x) - f₂ (f₀ x)) = f₁ x
    rw [hf₀_id, hf₂_f₀]
    abel

def spnDist {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n K)
    (U : Submodule K (Column m K)) (V : Submodule K (Column n K)) : ℕ :=
  Matrix.rank (projMat U * A * (projMat V)ᵀ)

lemma rank_left_proj_eq {l m n : Type} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n K)
    {U : Submodule K (Column m K)} {P₁ P₂ : Matrix l m K}
    (h1 : LinearMap.ker P₁.mulVecLin = U) (h2 : LinearMap.ker P₂.mulVecLin = U) :
    Matrix.rank (P₁ * A) = Matrix.rank (P₂ * A) := by
  rw [rank_eq_finrank_colSpace, rank_eq_finrank_colSpace,
    colSpace_mul_eq_map P₁ A, colSpace_mul_eq_map P₂ A,
    finrank_map_eq_mkQ_of_ker P₁.mulVecLin U h1,
    finrank_map_eq_mkQ_of_ker P₂.mulVecLin U h2]

lemma spnDist_eq_rank_of_ker {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n K)
    {U : Submodule K (Column m K)} {V : Submodule K (Column n K)}
    {P : Matrix m m K} {Q : Matrix n n K}
    (hP : LinearMap.ker P.mulVecLin = U) (hQ : LinearMap.ker Q.mulVecLin = V) :
    spnDist A U V = Matrix.rank (P * A * Qᵀ) := by
  unfold spnDist
  have h1 : Matrix.rank (projMat U * (A * (projMat V)ᵀ)) = Matrix.rank (P * (A * (projMat V)ᵀ)) :=
    rank_left_proj_eq (A * (projMat V)ᵀ) (projMat_ker U) hP
  have h2 : Matrix.rank (P * A * (projMat V)ᵀ) = Matrix.rank (P * A * Qᵀ) := by
    rw [← Matrix.rank_transpose (P * A * (projMat V)ᵀ), ← Matrix.rank_transpose (P * A * Qᵀ),
      Matrix.transpose_mul (P * A) (projMat V)ᵀ, Matrix.transpose_mul (P * A) Qᵀ,
      Matrix.transpose_transpose, Matrix.transpose_transpose]
    exact rank_left_proj_eq (P * A)ᵀ (projMat_ker V) hQ
  rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h2]

lemma spnDist_transpose {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n K)
    (U : Submodule K (Column m K)) (V : Submodule K (Column n K)) :
    spnDist Aᵀ V U = spnDist A U V := by
  unfold spnDist
  rw [← Matrix.rank_transpose (projMat U * A * (projMat V)ᵀ),
    Matrix.transpose_mul (projMat U * A) (projMat V)ᵀ, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

lemma spnDist_add_le {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A B : Matrix m n K)
    (U : Submodule K (Column m K)) (V : Submodule K (Column n K)) :
    spnDist (A + B) U V ≤ spnDist A U V + spnDist B U V := by
  unfold spnDist
  rw [Matrix.mul_add, Matrix.add_mul]
  exact rank_add_le _ _

lemma spnDist_sub_le {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A B : Matrix m n K)
    (U : Submodule K (Column m K)) (V : Submodule K (Column n K)) :
    spnDist (A - B) U V ≤ spnDist A U V + spnDist B U V := by
  unfold spnDist
  rw [Matrix.mul_sub, Matrix.sub_mul]
  exact rank_sub_le _ _

lemma spnDist_smul {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {c : K} (hc : c ≠ 0) (A : Matrix m n K)
    (U : Submodule K (Column m K)) (V : Submodule K (Column n K)) :
    spnDist (c • A) U V = spnDist A U V := by
  unfold spnDist
  rw [Matrix.mul_smul, Matrix.smul_mul, rank_smul_eq hc]

lemma spnDist_le_rank {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n K)
    (U : Submodule K (Column m K)) (V : Submodule K (Column n K)) :
    spnDist A U V ≤ Matrix.rank A := by
  unfold spnDist
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

lemma spnDist_mono {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n K)
    {U₁ U₂ : Submodule K (Column m K)} {V₁ V₂ : Submodule K (Column n K)}
    (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) :
    spnDist A U₂ V₂ ≤ spnDist A U₁ V₁ := by
  unfold spnDist
  have hPU : projMat U₂ * projMat U₁ = projMat U₂ := projMat_mul_eq_of_le hU
  have hQV : (projMat V₁)ᵀ * (projMat V₂)ᵀ = (projMat V₂)ᵀ := by
    rw [← Matrix.transpose_mul, projMat_mul_eq_of_le hV]
  have heq : projMat U₂ * A * (projMat V₂)ᵀ =
      projMat U₂ * (projMat U₁ * A * (projMat V₁)ᵀ) * (projMat V₂)ᵀ := by
    calc projMat U₂ * A * (projMat V₂)ᵀ
        = (projMat U₂ * projMat U₁) * A * ((projMat V₁)ᵀ * (projMat V₂)ᵀ) := by rw [hPU, hQV]
      _ = projMat U₂ * (projMat U₁ * A * (projMat V₁)ᵀ) * (projMat V₂)ᵀ := by
          simp only [Matrix.mul_assoc]
  rw [heq]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

lemma spnDist_eq_zero_of_colSpace_le {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n K)
    {U : Submodule K (Column m K)} (h : colSpace A ≤ U) (V : Submodule K (Column n K)) :
    spnDist A U V = 0 := by
  unfold spnDist
  have h0 : projMat U * A = 0 := by
    apply mulVecLin_injective
    apply LinearMap.ext
    intro x
    rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, Matrix.mulVecLin_zero, LinearMap.zero_apply]
    rw [← LinearMap.mem_ker, projMat_ker]
    exact h ⟨x, rfl⟩
  rw [h0, Matrix.zero_mul]
  simp [Matrix.rank]

lemma spnDist_eq_zero_of_rowSpace_le {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n K)
    (U : Submodule K (Column m K)) {V : Submodule K (Column n K)} (h : rowSpace A ≤ V) :
    spnDist A U V = 0 := by
  rw [← spnDist_transpose]
  exact spnDist_eq_zero_of_colSpace_le Aᵀ h U

lemma spnDist_proj_le {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (M : Matrix m n K)
    (P₀ : Matrix m m K) (Q₀ : Matrix n n K)
    (X : Submodule K (Column m K)) (Y : Submodule K (Column n K)) :
    spnDist (P₀ * M * Q₀ᵀ) (Submodule.map P₀.mulVecLin X) (Submodule.map Q₀.mulVecLin Y) ≤
      spnDist M X Y := by
  unfold spnDist
  set P' := projMat (Submodule.map P₀.mulVecLin X)
  set Q' := projMat (Submodule.map Q₀.mulVecLin Y)
  have hP' : P' * P₀ * projMat X = P' * P₀ := by
    apply mulVecLin_injective
    apply LinearMap.ext
    intro x
    simp only [Matrix.mulVecLin_mul, LinearMap.comp_apply]
    have hmem : P₀.mulVecLin (x - (projMat X).mulVecLin x) ∈ Submodule.map P₀.mulVecLin X := by
      have h1 : x - (projMat X).mulVecLin x ∈ colSpace (1 - projMat X) := ⟨x, by simp⟩
      rw [projMat_one_sub_colSpace] at h1
      exact ⟨x - (projMat X).mulVecLin x, h1, rfl⟩
    have h0 : P'.mulVecLin (P₀.mulVecLin (x - (projMat X).mulVecLin x)) = 0 := by
      rw [← LinearMap.mem_ker, projMat_ker]
      exact hmem
    rw [map_sub, map_sub, sub_eq_zero] at h0
    exact h0.symm
  have hQ' : Q' * Q₀ * projMat Y = Q' * Q₀ := by
    apply mulVecLin_injective
    apply LinearMap.ext
    intro x
    simp only [Matrix.mulVecLin_mul, LinearMap.comp_apply]
    have hmem : Q₀.mulVecLin (x - (projMat Y).mulVecLin x) ∈ Submodule.map Q₀.mulVecLin Y := by
      have h1 : x - (projMat Y).mulVecLin x ∈ colSpace (1 - projMat Y) := ⟨x, by simp⟩
      rw [projMat_one_sub_colSpace] at h1
      exact ⟨x - (projMat Y).mulVecLin x, h1, rfl⟩
    have h0 : Q'.mulVecLin (Q₀.mulVecLin (x - (projMat Y).mulVecLin x)) = 0 := by
      rw [← LinearMap.mem_ker, projMat_ker]
      exact hmem
    rw [map_sub, map_sub, sub_eq_zero] at h0
    exact h0.symm
  have hQ'T : (projMat Y)ᵀ * Q₀ᵀ * Q'ᵀ = Q₀ᵀ * Q'ᵀ := by
    calc (projMat Y)ᵀ * Q₀ᵀ * Q'ᵀ
        = (Q' * Q₀ * projMat Y)ᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Q' * Q₀)ᵀ := by rw [hQ']
      _ = Q₀ᵀ * Q'ᵀ := Matrix.transpose_mul Q' Q₀
  have heq : P' * (P₀ * M * Q₀ᵀ) * Q'ᵀ =
      (P' * P₀) * (projMat X * M * (projMat Y)ᵀ) * (Q₀ᵀ * Q'ᵀ) := by
    calc P' * (P₀ * M * Q₀ᵀ) * Q'ᵀ
        = (P' * P₀) * M * (Q₀ᵀ * Q'ᵀ) := by simp only [Matrix.mul_assoc]
      _ = (P' * P₀ * projMat X) * M * ((projMat Y)ᵀ * Q₀ᵀ * Q'ᵀ) := by rw [hP', hQ'T]
      _ = (P' * P₀) * (projMat X * M * (projMat Y)ᵀ) * (Q₀ᵀ * Q'ᵀ) := by
          simp only [Matrix.mul_assoc]
  rw [heq]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

lemma rank_le_of_colSpace_rowSpace_spnDist {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (M : Matrix m n K)
    {A X : Submodule K (Column m K)} {B Y : Submodule K (Column n K)}
    (hA : colSpace M ≤ A) (hB : rowSpace M ≤ B) :
    Matrix.rank M ≤ Module.finrank K (A ⊓ X : Submodule K (Column m K)) +
      Module.finrank K (B ⊓ Y : Submodule K (Column n K)) + spnDist M X Y := by
  set P := projMat X
  set Q := projMat Y
  have h1 : Matrix.rank (M * Qᵀ) =
      spnDist M X Y + Module.finrank K (colSpace (M * Qᵀ) ⊓ X : Submodule K (Column m K)) := by
    have hsp : spnDist M X Y = Module.finrank K (Submodule.map X.mkQ (colSpace (M * Qᵀ))) := by
      unfold spnDist
      rw [Matrix.mul_assoc, rank_eq_finrank_colSpace, colSpace_mul_eq_map (projMat X) (M * Qᵀ),
        finrank_map_eq_mkQ_of_ker (projMat X).mulVecLin X (projMat_ker X)]
    rw [rank_eq_finrank_colSpace (M * Qᵀ), hsp]
    exact (projDim_def_add_inf X (colSpace (M * Qᵀ))).symm
  have h1' : Module.finrank K (colSpace (M * Qᵀ) ⊓ X : Submodule K (Column m K)) ≤
      Module.finrank K (A ⊓ X : Submodule K (Column m K)) :=
    Submodule.finrank_mono (inf_le_inf_right X ((colSpace_mul_le M Qᵀ).trans hA))
  have h2 : Matrix.rank M =
      Matrix.rank (M * Qᵀ) + Module.finrank K (rowSpace M ⊓ Y : Submodule K (Column n K)) := by
    have hMQ : Matrix.rank (M * Qᵀ) = Module.finrank K (Submodule.map Y.mkQ (rowSpace M)) := by
      rw [← Matrix.rank_transpose (M * Qᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
        rank_eq_finrank_colSpace, colSpace_mul_eq_map Q Mᵀ,
        finrank_map_eq_mkQ_of_ker Q.mulVecLin Y (projMat_ker Y)]
      rfl
    rw [rank_eq_finrank_rowSpace M, hMQ]
    exact (projDim_def_add_inf Y (rowSpace M)).symm
  have h2' : Module.finrank K (rowSpace M ⊓ Y : Submodule K (Column n K)) ≤
      Module.finrank K (B ⊓ Y : Submodule K (Column n K)) :=
    Submodule.finrank_mono (inf_le_inf_right Y hB)
  omega

lemma rank_le_four_spnDist {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (M : Matrix m n K)
    (A₁ A₂ A₃ : Submodule K (Column m K)) (B₁ B₂ : Submodule K (Column n K)) :
    Matrix.rank M ≤
      spnDist M A₁ B₁ + spnDist M A₃ B₁ + spnDist M A₁ B₂ + spnDist M A₂ B₂ +
      Module.finrank K (A₁ ⊓ A₃ : Submodule K (Column m K)) +
      Module.finrank K (A₁ ⊓ A₂ : Submodule K (Column m K)) +
      Module.finrank K (B₁ ⊓ B₂ : Submodule K (Column n K)) := by
  have hrow : Matrix.rank M ≤
      Matrix.rank (M * (projMat B₁)ᵀ) + Matrix.rank (M * (projMat B₂)ᵀ) +
      Module.finrank K (B₁ ⊓ B₂ : Submodule K (Column n K)) := by
    have h := finrank_le_mkQ_add_mkQ_add_inf (rowSpace M) B₁ B₂
    rw [← rank_eq_finrank_rowSpace M] at h
    have hb : ∀ B : Submodule K (Column n K),
        Module.finrank K (Submodule.map B.mkQ (rowSpace M)) = Matrix.rank (M * (projMat B)ᵀ) := by
      intro B
      rw [← Matrix.rank_transpose (M * (projMat B)ᵀ), Matrix.transpose_mul,
        Matrix.transpose_transpose, rank_eq_finrank_colSpace,
        colSpace_mul_eq_map (projMat B) Mᵀ,
        finrank_map_eq_mkQ_of_ker (projMat B).mulVecLin B (projMat_ker B)]
      rfl
    rw [hb B₁, hb B₂] at h
    exact h
  have hcol : ∀ (U₁ U₂ : Submodule K (Column m K)) (B : Submodule K (Column n K)),
      Matrix.rank (M * (projMat B)ᵀ) ≤
        spnDist M U₁ B + spnDist M U₂ B + Module.finrank K (U₁ ⊓ U₂ : Submodule K (Column m K)) := by
    intro U₁ U₂ B
    have h := finrank_le_mkQ_add_mkQ_add_inf (colSpace (M * (projMat B)ᵀ)) U₁ U₂
    rw [← rank_eq_finrank_colSpace] at h
    have ha : ∀ U : Submodule K (Column m K),
        Module.finrank K (Submodule.map U.mkQ (colSpace (M * (projMat B)ᵀ))) = spnDist M U B := by
      intro U
      unfold spnDist
      rw [Matrix.mul_assoc, rank_eq_finrank_colSpace,
        colSpace_mul_eq_map (projMat U) (M * (projMat B)ᵀ),
        finrank_map_eq_mkQ_of_ker (projMat U).mulVecLin U (projMat_ker U)]
    rw [ha U₁, ha U₂] at h
    exact h
  have hc1 := hcol A₁ A₃ B₁
  have hc2 := hcol A₁ A₂ B₂
  omega

end BGFixed.Side

end

/-!
The projection properties used by the matrix contraction. A small
loss in the dimensions of the kernels is permitted. The loss for the
nested block representation will be estimated over the whole grid.
-/
noncomputable section
namespace BGFixed.Side
open scoped BigOperators Matrix
open Module

variable {K I J : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev SpaceOf (K I : Type) [Field K] := Submodule K (Column I K)
abbrev Rdim (A : SpaceOf K I) : ℝ := finrank K A
abbrev Rrank (M : Matrix I J K) : ℝ := M.rank
def nullSpace (P : Matrix I I K) := LinearMap.ker P.mulVecLin

structure Covers (ε : ℝ) (B U : SpaceOf K I) : Prop where
  le : U ≤ B
  loss : Rdim B - Rdim U ≤ ε * Rdim B

structure Split (ε : ℝ) (A B : SpaceOf K I) (P Q : Matrix I I K) : Prop where
  image : colSpace P ≤ A
  small : Covers ε B (nullSpace (P+Q))
  large : Covers ε (A ⊔ B) (nullSpace Q)
  proj : (P+Q)*P = P
  proj' : P*(P+Q) = P
  close : Rrank (1-(P+Q)) ≤ Rdim B

structure Geometry (K I : Type) [Field K] [Fintype I] [DecidableEq I] (ε : ℝ) where
  keep : SpaceOf K I → Prop
  action : Matrix I I K → Prop
  bot : keep ⊥
  sup : ∀ {A B}, keep A → keep B → keep (A ⊔ B)
  split : ∀ {A B}, keep A → keep B → ∃ P Q, action P ∧ action (P+Q) ∧ Split ε A B P Q

variable {ε : ℝ}

lemma Geometry.cut (G : Geometry K I ε) {A} (hA : G.keep A) :
    ∃ P, G.action P ∧ Covers ε A (nullSpace P) ∧ Rrank (1-P) ≤ Rdim A := by
  obtain ⟨P,Q,_,h,h'⟩ := G.split G.bot hA
  exact ⟨_,h,h'.small,h'.close⟩

structure Rules (U : Geometry K I ε) (V : Geometry K J ε) where
  input : Matrix I J K → Prop
  valid : Matrix I J K → Prop
  included : ∀ {M}, input M → valid M
  cols : ∀ {M}, input M → U.keep (colSpace M)
  rows : ∀ {M}, input M → V.keep (rowSpace M)
  plus : ∀ {M N}, input M → input N → input (M+N)
  minus : ∀ {M N}, input M → input N → input (M-N)
  apply : ∀ {M P Q}, valid M → U.action P → V.action Q → valid (P*M*Qᵀ)
  sub : ∀ {M N}, valid M → valid N → valid (M-N)
  scale : ∀ {M}, valid M → ∀ c : K, valid (c • M)

variable {U : Geometry K I ε} {V : Geometry K J ε}

def Rules.T (R : Rules U V) : Rules V U where
  input M := R.input Mᵀ
  valid M := R.valid Mᵀ
  included h := R.included h
  cols {M} h := by simpa only [rowSpace,Matrix.transpose_transpose,colSpace] using R.rows h
  rows h := R.cols h
  plus {M N} h h' := by rw [Matrix.transpose_add]; exact R.plus h h'
  minus {M N} h h' := by rw [Matrix.transpose_sub]; exact R.minus h h'
  apply {M P Q} h hp hq := by
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,← Matrix.mul_assoc]
    exact R.apply h hq hp
  sub {M N} h h' := by rw [Matrix.transpose_sub]; exact R.sub h h'
  scale {M} h c := by rw [Matrix.transpose_smul]; exact R.scale h c

lemma rank_quot_formula (M : Matrix I J K) (A : SpaceOf K I) :
    Matrix.rank (projMat A * M) + finrank K A =
      finrank K (colSpace M ⊔ A : SpaceOf K I) := by
  rw [rank_eq_finrank_colSpace,colSpace_mul_eq_map,
    finrank_map_eq_mkQ_of_ker _ _ (projMat_ker A)]
  have := projDim_def_add_inf A (colSpace M)
  have := Submodule.finrank_sup_add_finrank_inf_eq (colSpace M) A
  omega

lemma spn_shrink_left (M : Matrix I J K) {A A' : SpaceOf K I} (B : SpaceOf K J)
    (ha : Covers ε A A') :
    (spnDist M A' B : ℝ) ≤ spnDist M A B + ε * Rdim A := by
  have h : spnDist M A' B + finrank K A' ≤ spnDist M A B + finrank K A := by
    unfold spnDist
    rw [Matrix.mul_assoc,Matrix.mul_assoc,rank_quot_formula,rank_quot_formula]
    exact Submodule.finrank_mono (sup_le_sup_left ha.le _)
  have h' : (spnDist M A' B : ℝ) + Rdim A' ≤ spnDist M A B + Rdim A := by
    unfold Rdim
    exact_mod_cast h
  linarith only [h',ha.loss]

lemma spn_shrink (M : Matrix I J K) {A A' : SpaceOf K I} {B B' : SpaceOf K J}
    (ha : Covers ε A A') (hb : Covers ε B B') :
    (spnDist M A' B' : ℝ) ≤ spnDist M A B + ε * (Rdim A + Rdim B) := by
  have h := spn_shrink_left Mᵀ A hb
  rw [spnDist_transpose,spnDist_transpose] at h
  linarith only [spn_shrink_left M B' ha,h]

end BGFixed.Side

end
