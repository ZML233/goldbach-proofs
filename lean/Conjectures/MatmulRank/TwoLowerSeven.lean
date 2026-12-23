import Mathlib
/- The two-by-two matrix multiplication lower bound, via rank and
   the nondegenerate polar form of the determinant. -/
open Matrix BigOperators
namespace TwoSeven
abbrev M (F : Type*) := Matrix (Fin 2) (Fin 2) F
abbrev I := Fin 2 × Fin 2
variable {F : Type*} [Field F]
def slice (A : M F) : Matrix I I F := fun x y => A x.1 y.1 * if x.2=y.2 then 1 else 0
theorem slice_mul (A B : M F) : slice (A * B) = slice A * slice B := by
  classical
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [slice, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite, ite_mul, Finset.sum_mul]
theorem slice_one : slice (1 : M F) = 1 := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [slice,Matrix.one_apply,Prod.ext_iff]
  split <;> split <;> simp_all
theorem rank_full (A : M F) (h : A.det ≠ 0) : (slice A).rank = 4 := by
  have H : slice A * slice A⁻¹ = 1 := by rw [← slice_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),slice_one]
  simpa using Matrix.rank_of_det_ne_zero (Matrix.det_ne_zero_of_right_inverse H)
theorem rank_nonzero (A : M F) (h : A ≠ 0) : 2 ≤ (slice A).rank := by
  classical
  have hex : ∃i j, A i j ≠ 0 := by
    by_contra! H
    exact h (Matrix.ext fun i j => by simp [H i j])
  obtain ⟨i,j,hij⟩ := hex
  have H : (slice A).submatrix (fun k : Fin 2 => (i,k)) (fun l : Fin 2 => (j,l)) =
      Matrix.diagonal (fun _ : Fin 2=>A i j) := by
    ext k l
    by_cases hkl : k=l <;> simp [slice,Matrix.diagonal_apply,hkl]
  have hh := Matrix.rank_submatrix_le (slice A) (fun k : Fin 2 => (i,k)) (fun l : Fin 2 => (j,l))
  rw [H, Matrix.rank_diagonal] at hh
  simpa [hij] using hh

theorem rank_support [DecidableEq F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix I ι F) (V : Matrix ι I F) (u : ι→F) :
    (W * Matrix.diagonal u * V).rank ≤ Fintype.card {i // u i ≠ 0} := by
  classical
  calc
    _ ≤ (W * Matrix.diagonal u).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (Matrix.diagonal u).rank := Matrix.rank_mul_le_right _ _
    _ = _ := Matrix.rank_diagonal _
theorem rank_support' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix I ι F) (V : Matrix ι I F) (u : ι→F) (s : Finset ι)
    (h : ∀ x, x∉s→u x=0) :
    (W * Matrix.diagonal u * V).rank ≤ s.card := by
  classical
  apply (rank_support W V u).trans
  let f : {i // u i ≠ 0} → s := fun i => ⟨i.val,by by_contra H; exact i.property (h i.val H)⟩
  simpa using Fintype.card_le_of_injective f (fun a b e=>Subtype.ext (congrArg (fun z : s => z.val) e))

theorem shared_columns {A : M F} (h : A ≠ 0) (W : Matrix I (Fin 2) F) (V : Matrix (Fin 2) I F)
    (he : slice A = W * V) :
    (∀ j : Fin 2,∃ x,(slice A).mulVec x = W.col j) ∧
    (∀ j : Fin 2,∃ y, Matrix.vecMul y (slice A) = V.row j) := by
  classical
  have hlow : 2 ≤ (W * V).rank := he ▸ rank_nonzero A h
  have w2 : W.rank = 2 := by
    refine le_antisymm ?_ (hlow.trans (Matrix.rank_mul_le_left W V))
    simpa using Matrix.rank_le_card_width W
  have v2 : V.rank = 2 := by
    refine le_antisymm ?_ (hlow.trans (Matrix.rank_mul_le_right W V))
    simpa using Matrix.rank_le_card_height V
  constructor
  · intro j
    have hv : Function.Surjective V.mulVec := Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using v2)
    obtain ⟨x,hx⟩ := hv (Pi.single j (1:F))
    refine ⟨x,?_⟩
    rw [he,← Matrix.mulVec_mulVec,hx]
    ext i
    fin_cases j <;> simp [Matrix.mulVec_apply,dotProduct,Matrix.col,Pi.single_apply]
  · intro j
    have hw : Function.Surjective (fun x => Matrix.vecMul x W) := Matrix.vecMul_surjective_iff_rank_eq_card.mpr (by simpa using w2)
    obtain ⟨y,hy⟩ := hw (Pi.single j (1:F))
    refine ⟨y,?_⟩
    change Matrix.vecMul y W = Pi.single j (1:F) at hy
    rw [he,← Matrix.vecMul_vecMul,hy]
    ext i
    fin_cases j <;> simp [Matrix.vecMul_apply,dotProduct,Matrix.row,Matrix.col,Pi.single_apply]

theorem shared_nonzero {A : M F} (h : A ≠ 0) (W : Matrix I (Fin 2) F) (V : Matrix (Fin 2) I F)
    (he : slice A = W * V) (j : Fin 2) : W.col j ≠ 0 ∧ V.row j ≠ 0 := by
  classical
  have hlow : 2 ≤ (W * V).rank := he ▸ rank_nonzero A h
  have w2 : W.rank = 2 := by
    exact le_antisymm (by simpa using Matrix.rank_le_card_width W) (hlow.trans (Matrix.rank_mul_le_left W V))
  have v2 : V.rank = 2 := by
    exact le_antisymm (by simpa using Matrix.rank_le_card_height V) (hlow.trans (Matrix.rank_mul_le_right W V))
  constructor
  · intro hj
    obtain ⟨y,hy⟩ := Matrix.vecMul_surjective_iff_rank_eq_card.mpr (by simpa using w2) (Pi.single j (1:F))
    have H := congrFun hy j
    simp [Matrix.vecMul_apply, Matrix.col, dotProduct, show ∀ i,W i j=0 from fun i=> congrFun hj i] at H
  · intro hj
    obtain ⟨y,hy⟩ := Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using v2) (Pi.single j (1:F))
    have H := congrFun hy j
    simp [Matrix.mulVec_apply, Matrix.row, dotProduct, show ∀ i,V j i=0 from fun i=> congrFun hj i] at H
end TwoSeven

open Matrix BigOperators Module
namespace TwoSeven
variable {F : Type*} [Field F]
def polar (A B : M F) : F := A 0 0 * B 1 1 + A 1 1 * B 0 0 - A 0 1 * B 1 0 - A 1 0 * B 0 1
def dualPolar (A : M F) : Module.Dual F (M F) where
  toFun := polar A
  map_add' X Y := by simp [polar]; ring
  map_smul' r X := by simp [polar]; ring
noncomputable def gramLin (B : Basis (Fin 4) F (M F)) : M F →ₗ[F] (Fin 4→F) where
  toFun A i := polar A (B i)
  map_add' X Y := by ext i; simp [polar]; ring
  map_smul' r X := by ext i; simp [polar]; ring

theorem gramLin_ker (B : Basis (Fin 4) F (M F)) : LinearMap.ker (gramLin B) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro A hA
  have hz : dualPolar A = 0 := by
    apply B.ext
    intro i
    exact congrFun hA i
  have h1 := LinearMap.congr_fun hz (Matrix.single 1 1 (1:F))
  have h2 := LinearMap.congr_fun hz (Matrix.single 0 0 (1:F))
  have h3 := LinearMap.congr_fun hz (Matrix.single 1 0 (1:F))
  have h4 := LinearMap.congr_fun hz (Matrix.single 0 1 (1:F))
  simp [dualPolar,polar,Matrix.single_apply] at h1 h2 h3 h4
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all

noncomputable def Gram (B : Basis (Fin 4) F (M F)) : Matrix (Fin 4) (Fin 4) F := fun i j=>polar (B i) (B j)
theorem gram_det (B : Basis (Fin 4) F (M F)) : (Gram B).det ≠ 0 := by
  classical
  have LI : LinearIndependent F (Gram B).row := B.linearIndependent.map' (gramLin B) (gramLin_ker B)
  have h := LI.rank_matrix
  have surj := Matrix.vecMul_surjective_iff_rank_eq_card.mpr h
  choose v hv using surj
  let Q : Matrix (Fin 4) (Fin 4) F := fun i j=>v (fun k=>if i=k then 1 else 0) j
  have hQ : Q * Gram B = 1 := by
    ext i j
    have e := congrFun (hv (fun k=>if i=k then 1 else 0)) j
    rw [Matrix.mul_apply]
    simpa [Matrix.mul_apply, Matrix.vecMul_apply,dotProduct,Matrix.col,Q,Matrix.one_apply] using e
  exact Matrix.det_ne_zero_of_left_inverse hQ

theorem isotropic_card (B : Basis (Fin 4) F (M F)) (s : Finset (Fin 4))
    (h : ∀ i∈s,∀ j∈s, polar (B i) (B j)=0) : s.card ≤ 2 := by
  classical
  let D : Matrix (Fin 4) (Fin 4) F := Matrix.diagonal fun i => if i∈s then 1 else 0
  have rankD : D.rank = s.card := by
    change (Matrix.diagonal (fun i : Fin 4=>if i∈s then (1:F) else 0)).rank=s.card
    rw [Matrix.rank_diagonal]
    exact Fintype.card_of_subtype s (by simp)
  have hz : D * (Gram B * D) = 0 := by
    ext i j
    by_cases hi : i∈s <;> by_cases hj : j∈s <;> simp [D,Gram,hi,hj,h]
  have H := Matrix.rank_add_rank_le_card_of_mul_eq_zero hz
  rw [rankD,Matrix.rank_mul_eq_right_of_det_ne_zero (Gram B) D (gram_det B),rankD] at H
  simp only [Fintype.card_fin] at H
  omega

theorem polar_diag (A : M F) (h : A.det=0) : polar A A=0 := by
  rw [Matrix.det_fin_two] at h
  unfold polar
  linear_combination 2*h

theorem polar_from_cancel (A B : M F) (a b : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hA : A.det=0) (hB : B.det=0)
    (hC : (b • A - a • B).det=0) : polar A B=0 := by
  rw [Matrix.det_fin_two] at hA hB hC
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hC
  have H : a*b*polar A B=0 := by
    unfold polar
    linear_combination b^2*hA+a^2*hB-hC
  exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero ha hb)

end TwoSeven

open Matrix
namespace TwoSeven
variable {F : Type*} [Field F]

theorem minor_zero (A : M F) (h : A.det=0) (i r j k : Fin 2) :
    A r k * A i j = A i k * A r j := by
  rw [Matrix.det_fin_two] at h
  have zero : (⟨0,by decide⟩ : Fin 2)=0 := rfl
  have one : (⟨1,by decide⟩ : Fin 2)=1 := rfl
  fin_cases i <;> fin_cases r <;> fin_cases j <;> fin_cases k <;> simp only [zero,one] <;>
    first | rfl | exact mul_comm _ _ | linear_combination h | linear_combination -h

theorem slice_mulVec_col (A : M F) (x : I→F) (k : Fin 2) (i : Fin 2) :
    (slice A).mulVec x (i,k) = A.mulVec (fun j=>x (j,k)) i := by
  classical
  simp [slice,Matrix.mulVec_apply,Matrix.row,dotProduct,Fintype.sum_prod_type,ite_mul,mul_ite]
theorem slice_vecMul_row (A : M F) (y : I→F) (k : Fin 2) (j : Fin 2) :
    Matrix.vecMul y (slice A) (j,k) = Matrix.vecMul (fun i=>y (i,k)) A j := by
  classical
  simp [slice,Matrix.vecMul_apply,Matrix.col,dotProduct,Fintype.sum_prod_type,mul_ite,eq_comm]

theorem image_relation (A : M F) (hA : A.det=0) (x : Fin 2→F) (r i j : Fin 2) :
    A.mulVec x r * A i j = A.mulVec x i * A r j := by
  simp only [Matrix.mulVec_apply,Matrix.row,dotProduct,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have h := minor_zero A hA i r j k
  linear_combination (x k)*h
theorem row_relation (A : M F) (hA : A.det=0) (y : Fin 2→F) (s i j : Fin 2) :
    Matrix.vecMul y A s * A i j = Matrix.vecMul y A j * A i s := by
  simp only [Matrix.vecMul_apply,Matrix.col,Matrix.transpose_apply,dotProduct,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have h := minor_zero A hA i k j s
  linear_combination (y k)*h

theorem outer_identity (A : M F) (hA : A.det=0)
    (w v : Fin 2→F) (x y : Fin 2→F) (hw : A.mulVec x=w) (hv : Matrix.vecMul y A=v)
    (r s i j : Fin 2) :
    (w r * v s) * A i j = (w i * v j)*A r s := by
  have H := image_relation A hA x r i j
  rw [hw] at H
  have E := row_relation A hA y s r j
  rw [hv] at E
  calc
    _ = v s*(w r*A i j) := by ring
    _ = w i*(v s*A r j) := by rw [H];ring
    _ = _ := by rw [E];ring

theorem common_line (A B : M F) (dA : A.det=0) (dB : B.det=0) (nB : B≠0)
    (w v : I→F) (nw : w≠0) (nv : v≠0) (xa xb ya yb : I→F)
    (aw : (slice A).mulVec xa=w) (bw : (slice B).mulVec xb=w)
    (av : Matrix.vecMul ya (slice A)=v) (bv : Matrix.vecMul yb (slice B)=v) :
    ∃ c : F, A=c • B := by
  classical
  obtain ⟨⟨r,k⟩,hk⟩ : ∃ z : I,w z≠0 := by
    by_contra! h
    exact nw (funext h)
  obtain ⟨⟨s,l⟩,hl⟩ : ∃ z : I,v z≠0 := by
    by_contra! h
    exact nv (funext h)
  let w' : Fin 2→F := fun i=>w (i,k)
  let v' : Fin 2→F := fun j=>v (j,l)
  have ha1 : A.mulVec (fun j=>xa (j,k))=w' := by
    funext i; rw [← slice_mulVec_col,aw ]
  have hb1 : B.mulVec (fun j=>xb (j,k))=w' := by
    funext i; rw [← slice_mulVec_col,bw ]
  have ha2 : Matrix.vecMul (fun i=>ya (i,l)) A=v' := by
    funext j; rw [← slice_vecMul_row,av ]
  have hb2 : Matrix.vecMul (fun i=>yb (i,l)) B=v' := by
    funext j; rw [← slice_vecMul_row,bv ]
  let z := w' r*v' s
  have nz : z≠0 := mul_ne_zero hk hl
  have H i j := outer_identity A dA w' v' _ _ ha1 ha2 r s i j
  have K i j := outer_identity B dB w' v' _ _ hb1 hb2 r s i j
  have Bnz : B r s≠0 := by
    intro hr
    apply nB
    ext i j
    have h := K i j
    rw [hr,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left nz
  refine ⟨A r s / B r s, ?_⟩
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul]
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff_mul_eq Bnz).mpr
  -- rewrite the two outer-product equations at a common denominator
  apply (mul_left_cancel₀ nz)
  dsimp only [z]
  linear_combination B r s * H i j - A r s * K i j
end TwoSeven


namespace TwoSeven

theorem support_split {F : Type*} [Field F] [DecidableEq F]
    (a b : Fin 4 → F) (cover : ∀ i, a i ≠ 0 ∨ b i ≠ 0)
    (ha : (Finset.univ.filter (fun i => a i ≠ 0)).card ≤ 2)
    (hb : (Finset.univ.filter (fun i => b i ≠ 0)).card ≤ 2) :
    ∃ i j, i ≠ j ∧ a i ≠ 0 ∧ a j ≠ 0 ∧ b i = 0 ∧ b j = 0 := by
  let A := Finset.univ.filter (fun i => a i ≠ 0)
  let B := Finset.univ.filter (fun i => b i ≠ 0)
  have hu : A ∪ B = Finset.univ := by
    ext i
    simp [A, B, cover i]
  have hc := Finset.card_union_add_card_inter A B
  rw [hu] at hc
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  change A.card ≤ 2 at ha
  change B.card ≤ 2 at hb
  have hA : A.card = 2 := by omega
  have hAB : (A ∩ B).card = 0 := by omega
  have he : A ∩ B = ∅ := Finset.card_eq_zero.mp hAB
  obtain ⟨i, j, hij, hijset⟩ := Finset.card_eq_two.mp hA
  have hi : i ∈ A := by rw [hijset]; simp
  have hj : j ∈ A := by rw [hijset]; simp
  have bz (k : Fin 4) (hk : k ∈ A) : b k = 0 := by
    by_contra h
    have hkb : k ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    have hk' := Finset.mem_inter.mpr ⟨hk, hkb⟩
    rw [he] at hk'
    simpa using hk'
  exact ⟨i, j, hij, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2,
    bz i hi, bz j hj⟩

end TwoSeven

open Matrix Module
namespace TwoSeven
variable {F : Type*} [Field F]
abbrev J := Fin 4 ⊕ Fin 2
noncomputable def factorW (W : Matrix I J F) (i : Fin 4) : Matrix I (Fin 2) F :=
  fun x j=> W x (if j=0 then .inl i else .inr 0)
noncomputable def factorV (V : Matrix J I F) (i : Fin 4) (a : F) : Matrix (Fin 2) I F :=
  fun j x=>if j=0 then V (.inl i) x else a*V (.inr 0) x

theorem retained_factor (U : J → Module.Dual F (M F)) (W : Matrix I J F) (V : Matrix J I F)
    (B : Basis (Fin 4) F (M F)) (h : ∀ i j,U (.inl i) (B j)=if i=j then 1 else 0)
    (eqn : ∀ A,slice A=W * diagonal (fun q=>U q A)*V) (i : Fin 4)
    (ha : U (.inr 0) (B i) ≠ 0) (hb : U (.inr 1) (B i)=0) :
    W.col (.inr 0) ≠ 0 ∧ V.row (.inr 0) ≠ 0 ∧
      ∃ x y, (slice (B i)).mulVec x=W.col (.inr 0) ∧ Matrix.vecMul y (slice (B i))=V.row (.inr 0) := by
  let X := factorW W i
  let Y := factorV V i (U (.inr 0) (B i))
  have E : slice (B i) = X * Y := by
    rw [eqn]
    ext x y
    rw [Matrix.mul_apply,Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Fintype.sum_sum_type,h,Fin.sum_univ_two,factorW,factorV,X,Y]
    simp [hb,ite_mul,mul_assoc]
  have nz := shared_nonzero (B.linearIndependent.ne_zero i) X Y E (1:Fin 2)
  have facts := shared_columns (B.linearIndependent.ne_zero i) X Y E
  obtain ⟨x,hx⟩ := facts.1 1
  obtain ⟨y,hy⟩ := facts.2 1
  have Wz : W.col (.inr 0) ≠ 0 := by
    exact nz.1
  have Vz : V.row (.inr 0) ≠ 0 := by
    intro e
    apply nz.2
    funext z
    simp [Y,factorV,Matrix.row,show V (.inr 0) z=0 from congrFun e z]
  have H : Matrix.vecMul y (slice (B i)) = (U (.inr 0) (B i)) • V.row (.inr 0) := hy
  refine ⟨Wz,Vz,x,(U (.inr 0) (B i))⁻¹ • y,hx,?_⟩
  rw [Matrix.smul_vecMul,H,smul_smul,inv_mul_cancel₀ ha,one_smul]

theorem no_normalized_six (U : J → Module.Dual F (M F)) (W : Matrix I J F) (V : Matrix J I F)
    (B : Basis (Fin 4) F (M F)) (h : ∀ i j,U (.inl i) (B j)=if i=j then 1 else 0)
    (eqn : ∀ A,slice A=W * diagonal (fun q=>U q A)*V) : False := by
  classical
  have bound (A : M F) (s : Finset J) (H : ∀ q,q ∉ s → U q A=0) :
      (slice A).rank ≤ s.card := by
    rw [eqn]
    exact rank_support' W V _ s H
  have determinant (i : Fin 4) : (B i).det=0 := by
    by_contra H
    have L : (slice (B i)).rank ≤ ({Sum.inl i,Sum.inr 0,Sum.inr 1}:Finset J).card := by
      apply bound
      intro q hq
      cases q with
      | inl k =>
        rw [h]
        have Hki : k ≠ i := by
          intro e;subst k;exact hq (by simp)
        simp [Hki]
      | inr e => fin_cases e <;> exact False.elim (hq (by simp))
    rw [rank_full _ H] at L
    have T : ({Sum.inl i,Sum.inr 0,Sum.inr 1}:Finset J).card  ≤  3 := by
      exact (Finset.card_insert_le _ _).trans (by
        exact Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    omega
  have cover (i : Fin 4) : U (.inr 0) (B i) ≠ 0 ∨ U (.inr 1) (B i) ≠ 0 := by
    by_contra! H
    have L : (slice (B i)).rank ≤ ({Sum.inl i}:Finset J).card := by
      apply bound
      intro q hq
      cases q with
      | inl k =>
        rw [h]
        have Hki : k ≠ i := by intro e;subst k;exact hq (by simp)
        simp [Hki]
      | inr e => fin_cases e
                 · exact H.1
                 · exact H.2
    have L₂ := rank_nonzero (B i) (B.linearIndependent.ne_zero i)
    simp at L
    omega
  have other : ∀ e d : Fin 2, d ≠ (if e=0 then 1 else 0)  →  d=e := by decide +kernel
  have support_polar (e : Fin 2) (i j : Fin 4) (hi : U (.inr e) (B i) ≠ 0)
      (hj : U (.inr e) (B j) ≠ 0) : polar (B i) (B j)=0 := by
    by_cases hij : i=j
    · subst j; exact polar_diag _ (determinant i)
    let a := U (.inr e) (B i)
    let b := U (.inr e) (B j)
    let A : M F := b • B i - a • B j
    have H : (slice A).rank  ≤  ({Sum.inl i,Sum.inl j,Sum.inr (if e=0 then 1 else 0)}:Finset J).card := by
      apply bound
      intro q hq
      cases q with
      | inl k =>
        have ki : k ≠ i := by intro E;subst k;exact hq (by simp)
        have kj : k ≠ j := by intro E;subst k;exact hq (by simp)
        simp [A,h,ki,kj]
      | inr d =>
        have ne : d ≠ (if e=0 then 1 else 0) := by
          intro E;subst d;exact hq (by simp)
        have same : d=e := other e d ne
        subst d
        simp [A,a,b,mul_comm]
    have T : ({Sum.inl i,Sum.inl j,Sum.inr (if e=0 then 1 else 0)}:Finset J).card  ≤  3 := by
      exact (Finset.card_insert_le _ _).trans (by
        exact Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    have hdet : A.det=0 := by
      by_contra n
      rw [rank_full _ n] at H
      omega
    exact polar_from_cancel (B i) (B j) a b hi hj (determinant i) (determinant j) hdet
  have size (e : Fin 2) : (Finset.univ.filter (fun i=>U (.inr e) (B i) ≠ 0)).card ≤ 2 := by
    apply isotropic_card B
    intro i hi j hj
    exact support_polar e i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  obtain ⟨i,j,hij,hi,hj,zi,zj⟩ := support_split
    (fun i=>U (.inr 0) (B i)) (fun i=>U (.inr 1) (B i)) cover (size 0) (size 1)
  obtain ⟨nw,nv,x,y,hw,hv⟩ := retained_factor U W V B h eqn i hi zi
  obtain ⟨_,_,x',y',hw',hv'⟩ := retained_factor U W V B h eqn j hj zj
  obtain ⟨c,H⟩ := common_line (B i) (B j) (determinant i) (determinant j) (B.linearIndependent.ne_zero j)
    (W.col (.inr 0)) (V.row (.inr 0)) nw nv x x' y y' hw hw' hv hv'
  have eq := congrArg (U (.inl i)) H
  simp [h,hij] at eq
end TwoSeven

open Matrix BigOperators
namespace TwoSeven
variable {F : Type*} [Field F]

private def asDual {r : ℕ} (u : Fin r → Fin 2 → Fin 2 → F) (q : Fin r) :
    Module.Dual F (M F) where
  toFun A := ∑ i, ∑ j, u q i j * A i j
  map_add' A B := by simp [Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

private theorem asDual_slice {r : ℕ}
    (u v w : Fin r → Fin 2 → Fin 2 → F)
    (h : ∀ (i i' j j' k k' : Fin 2),
      ∑ q : Fin r, u q i j * v q j' k * w q i' k' =
        if i = i' ∧ j = j' ∧ k = k' then 1 else 0)
    (A : M F) (x y : I) :
    slice A x y = ∑ q, w q x.1 x.2 * asDual u q A * v q y.1 y.2 := by
  symm
  calc
    _ = ∑ q : Fin r, ∑ i : Fin 2, ∑ j : Fin 2,
      A i j * (u q i j * v q y.1 y.2 * w q x.1 x.2) := by
      simp only [asDual,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i : Fin 2, ∑ j : Fin 2,
      A i j * (∑ q : Fin r, u q i j * v q y.1 y.2 * w q x.1 x.2) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp only [h,slice]
      rcases x with ⟨a,b⟩
      rcases y with ⟨c,d⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        simp [Fin.sum_univ_two]

private theorem pad_sum {r : ℕ} (hr : r ≤ 6) (f : Fin r → F) :
    (∑ q : Fin 6, if hq : q.val < r then f ⟨q.val,hq⟩ else 0) = ∑ q, f q := by
  classical
  let e : Fin r ↪ Fin 6 := ⟨Fin.castLE hr, fun x y h => Fin.ext (congrArg (fun q : Fin 6 => q.val) h)⟩
  calc
    _ = ∑ q ∈ (Finset.univ : Finset (Fin r)).map e,
        if hq : q.val < r then f ⟨q.val,hq⟩ else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro q hq hn
      have qr : ¬ q.val < r := by
        intro hq'
        apply hn
        exact Finset.mem_map.mpr ⟨⟨q.val,hq'⟩,Finset.mem_univ _,Fin.ext rfl⟩
      simp [qr]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro q _
      change (if hq : q.val < r then f ⟨q.val,hq⟩ else 0) = f q
      simp [q.isLt]

theorem normalized {r : ℕ} (hr : r ≤ 6)
    (u v w : Fin r → Fin 2 → Fin 2 → F)
    (h : ∀ (i i' j j' k k' : Fin 2),
      ∑ q : Fin r, u q i j * v q j' k * w q i' k' =
        if i = i' ∧ j = j' ∧ k = k' then 1 else 0) :
    ∃ (U : Fin 4 ⊕ Fin 2 → Module.Dual F (M F))
      (W : Matrix I (Fin 4 ⊕ Fin 2) F) (V : Matrix (Fin 4 ⊕ Fin 2) I F)
      (B : Module.Basis (Fin 4) F (M F)),
      (∀ i j, U (.inl i) (B j) = if i = j then 1 else 0) ∧
      ∀ A, slice A = W * Matrix.diagonal (fun q => U q A) * V := by
  classical
  let U : Fin 6 → Module.Dual F (M F) := fun q => if hq : q.val < r then asDual u ⟨q.val,hq⟩ else 0
  let W : Matrix I (Fin 6) F := fun x q => if hq : q.val < r then w ⟨q.val,hq⟩ x.1 x.2 else 0
  let V : Matrix (Fin 6) I F := fun q y => if hq : q.val < r then v ⟨q.val,hq⟩ y.1 y.2 else 0
  have formula (A : M F) (x y : I) : slice A x y = ∑ q, W x q * U q A * V q y := by
    rw [asDual_slice u v w h]
    rw [← pad_sum hr (fun q => w q x.1 x.2 * asDual u q A * v q y.1 y.2)]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : q.val < r <;> simp [U,W,V,hq]
  have span : Submodule.span F (Set.range U) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro A ha
    by_contra! hh
    have zero (q : Fin 6) : U q A = 0 := hh _ (Set.mem_range_self q)
    apply ha
    ext i j
    have hh' := formula A (i,0) (j,0)
    simpa [zero,slice] using hh'
  have dim : Module.finrank F ↥(Submodule.span F (Set.range U)) = 4 := by
    rw [span,finrank_top,Subspace.dual_finrank_eq]
    simp [Module.finrank_matrix]
  obtain ⟨g,mem,full,ind⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range U)
  let s : Fin 4 → Module.Dual F (M F) := g ∘ (finCongr dim.symm)
  have smem (i : Fin 4) : s i ∈ Set.range U := mem _
  have sinj : LinearIndependent F s := ind.comp _ (finCongr dim.symm).injective
  have stop : Submodule.span F (Set.range s) = ⊤ := by
    have er : Set.range s = Set.range g := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨_,rfl⟩
      · rintro ⟨i,rfl⟩
        exact ⟨(finCongr dim.symm).symm i, by simp [s]⟩
    rw [er,full,span]
  choose f hf using smem
  have fi : Function.Injective f := by
    intro x y e
    apply sinj.injective
    rw [←hf x,←hf y,e]
  let fE := Equiv.ofInjective f fi
  have cf : Fintype.card (↥(Set.range f)) = 4 := by
    simpa using (Fintype.card_congr fE).symm
  have cc : Fintype.card {q : Fin 6 // q ∉ Set.range f} = 2 := by
    rw [Fintype.card_subtype_compl, cf]
    decide
  let fc := (Fintype.equivFinOfCardEq cc).symm
  let e : Fin 4 ⊕ Fin 2 ≃ Fin 6 :=
    (Equiv.sumCongr fE fc).trans (Equiv.Set.sumCompl (Set.range f))
  let b : Module.Basis (Fin 4) F (Module.Dual F (M F)) := Module.Basis.mk sinj stop.ge
  let B := b.dualBasis.map (Module.evalEquiv F (M F)).symm
  have row (i : Fin 4) : U (e (.inl i)) = b i := by
    change U (f i) = b i
    rw [hf]
    simp [b]
  let W' : Matrix I (Fin 4 ⊕ Fin 2) F := fun x q => W x (e q)
  let V' : Matrix (Fin 4 ⊕ Fin 2) I F := fun q y => V (e q) y
  refine ⟨U ∘ e, W', V', B, ?_, ?_⟩
  · intro i j
    change U (e (.inl i)) ((Module.evalEquiv F (M F)).symm (b.dualBasis j)) = _
    rw [row,Module.apply_evalEquiv_symm_apply,Module.Basis.dualBasis_apply_self]
  · intro A
    ext x y
    have diag (q : Fin 4 ⊕ Fin 2) : (W' * Matrix.diagonal (fun q => (U ∘ e) q A)) x q =
        W' x q * (U ∘ e) q A := Matrix.mul_diagonal _ _ _ _
    rw [formula A x y,Matrix.mul_apply]
    calc
      _ = ∑ q : Fin 4 ⊕ Fin 2, W x (e q) * U (e q) A * V (e q) y :=
        (Fintype.sum_equiv e (fun q=>W x (e q) * U (e q) A * V (e q) y)
          (fun q=>W x q * U q A * V q y) (fun q=>rfl)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro q _
        change W' x q * (U ∘ e) q A * V' q y =
          (W' * Matrix.diagonal (fun q => (U ∘ e) q A)) x q * V' q y
        rw [diag]

end TwoSeven


theorem Conjectures.MatmulRank.TwoLowerSeven : (by
  exact
    let MM : (R : Type) → [CommRing R] → ℕ → ℕ → ℕ → ℕ → Prop :=
      fun R _ n m p r => ∃ (U : Fin r → Fin n → Fin m → R) (V : Fin r → Fin m → Fin p → R) (W : Fin r → Fin n → Fin p → R),
        ∀ (i i' : Fin n) (j j' : Fin m) (k k' : Fin p),
          ∑ q : Fin r, U q i j * V q j' k * W q i' k' = if i = i' ∧ j = j' ∧ k = k' then 1 else 0
    ∀ (F : Type) [Field F] (r : ℕ), MM F 2 2 2 r → 7 ≤ r) := by
  dsimp only
  intro F _ r h
  by_contra! hr
  obtain ⟨u,v,w,h⟩ := h
  obtain ⟨U,W,V,B,hB,eqn⟩ := TwoSeven.normalized (by omega : r ≤ 6) u v w h
  exact TwoSeven.no_normalized_six U W V B hB eqn
