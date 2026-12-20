import Mathlib
import Conjectures.BenGreen.GowersFixed.Analysis
import Conjectures.BenGreen.GowersFixed.Polynomials

-- SPDX-License-Identifier: Apache-2.0

/-! Two consecutive coefficients of each summand can be recovered for free. -/
noncomputable section
namespace BGFixed.Side
open Finset Function Module Matrix
open scoped Classical BigOperators

variable {K X I J L : Type} [Field K]

variable {m N : ℕ} {t : Fin N → K} {V W : Type} [AddCommGroup V]
  [AddCommGroup W] [Module K W]

def triple (x : K) (j : Fin m) (u v w : W) :=
  x^(2*j.val) • u + x^(2*j.val+1) • v + x^(2*j.val+2) • w

lemma extract_triple (ht : Injective t) (hn : 2*m < N) {u v w : Fin m → W}
    (h : ∀ i, (∑ j, triple (t i) j (u j) (v j) (w j)) = 0) (k : ℕ) :
    ∑ j : Fin m, ((if 2*j.val = k then u j else 0) +
      (if 2*j.val+1 = k then v j else 0) + (if 2*j.val+2 = k then w j else 0)) = 0 := by
  obtain ⟨c,hc⟩ := Line.extract_weights ht k
  have he : ∑ i, c i • (∑ j, triple (t i) j (u j) (v j) (w j)) = 0 := by simp [h]
  simp only [smul_sum] at he
  rw [sum_comm] at he
  refine Eq.trans (sum_congr rfl ?_) he
  intro j _
  simp only [triple,smul_add,smul_smul,sum_add_distrib,← sum_smul,hc _ (by omega : 2*j.val < N),
    hc _ (by omega : 2*j.val+1 < N), hc _ (by omega : 2*j.val+2 < N),
    ite_smul, one_smul,zero_smul]

lemma pairs_inj (ht : Injective t) (hn : 2*m < N)
    (U B C : V → W) (hC : C 0 = 0) (hUB : ∀ v, U v = 0 → B v = 0 → v = 0)
    {x : Fin m → V}
    (h : ∀ i, ∑ j, triple (t i) j (U (x j)) (B (x j)) (C (x j)) = 0) :
    x = 0 := by
  have hc := extract_triple ht hn (u := fun j => U (x j)) (v := fun j => B (x j))
    (w := fun j => C (x j)) h
  have hh : ∀ k : ℕ, ∀ j : Fin m, j.val < k → x j = 0 := by
    intro k
    induction k with
    | zero => exact fun _ hj => False.elim (Nat.not_lt_zero _ hj)
    | succ k ih =>
      intro j hj
      apply hUB
      · have he := hc (2*j.val)
        rw [sum_eq_single j] at he
        · simpa using he
        · intro l _ hne
          have hlj : l.val ≠ j.val := fun he => hne (Fin.ext he)
          rw [ite_eq_right (by omega : 2*l.val ≠ 2*j.val),
            ite_eq_right (by omega : 2*l.val+1 ≠ 2*j.val),zero_add,zero_add]
          split
          · rw [ih _ (by omega),hC]
          · rfl
        · simp
      · have he := hc (2*j.val+1)
        rw [sum_eq_single j] at he
        · simpa using he
        · intro l _ hne
          have hlj : l.val ≠ j.val := fun he => hne (Fin.ext he)
          simp only [ite_eq_right (by omega : 2*l.val ≠ 2*j.val+1),
            ite_eq_right (by omega : 2*l.val+1 ≠ 2*j.val+1),
            ite_eq_right (by omega : 2*l.val+2 ≠ 2*j.val+1),zero_add]
        · simp
  exact funext fun j => hh _ _ j.isLt

end BGFixed.Side

end

/-! Dimension facts for finite block matrices. -/
noncomputable section
namespace BGFixed.Side
open Finset Function Module Matrix
open scoped Classical BigOperators

variable {K X I J L : Type} [Field K]

lemma bd_apply [Fintype J] [Fintype X] [DecidableEq X] (M : X → Matrix I J K)
    (v : J × X → K) (i : I) (x : X) :
    (blockDiagonal M).mulVecLin v (i,x) = (M x).mulVecLin (fun j => v (j,x)) i := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    blockDiagonal_apply]

lemma rank_bd [Fintype J] [Fintype X] [DecidableEq X] (M : X → Matrix I J K) :
    (blockDiagonal M).rank = ∑ x, (M x).rank := by
  let R := LinearMap.range (blockDiagonal M).mulVecLin
  let S := fun x => LinearMap.range (M x).mulVecLin
  have h (v : R) (x : X) : (fun i => v.val (i,x)) ∈ S x := by
    obtain ⟨v,w,rfl⟩ := v
    exact ⟨fun j => w (j,x),funext fun i => (bd_apply M w i x).symm⟩
  let D : R →ₗ[K] ((x : X) → S x) :=
    { toFun := fun v x => ⟨_,h v x⟩
      map_add' := by intro v w; rfl
      map_smul' := by intro c v; rfl }
  have hD : Bijective D := by
    constructor
    · intro v w he
      apply Subtype.ext
      funext ⟨i,x⟩
      exact congrFun (congrArg Subtype.val (congrFun he x)) i
    · intro y
      choose v hv using fun x => (y x).property
      let w := fun j : J × X => v j.2 j.1
      refine ⟨(blockDiagonal M).mulVecLin.rangeRestrict w,?_⟩
      funext x
      apply Subtype.ext
      funext i
      exact (bd_apply M w i x).trans (congrFun (hv x) i)
  have hb := (LinearEquiv.ofBijective D hD).finrank_eq
  rw [finrank_pi_fintype] at hb
  exact hb

def upper (A B : Matrix I J K) := fromBlocks A B 0 A
def polar (A B : Matrix I J K) := fromBlocks B A A 0

lemma upper_mul [Fintype J] (A B : Matrix I J K) (C D : Matrix J L K) :
    upper A B * upper C D = upper (A*C) (A*D+B*C) := by
  simp [upper,fromBlocks_multiply]

lemma upper_polar [Fintype J] (A B : Matrix I J K) (C D : Matrix J L K) :
    upper A B * polar C D = polar (A*C) (A*D+B*C) := by
  simp [upper,polar,fromBlocks_multiply]

lemma polar_upper [Fintype J] (A B : Matrix I J K) (C D : Matrix L J K) :
    polar A B * (upper C D)ᵀ = polar (A*Cᵀ) (B*Cᵀ+A*Dᵀ) := by
  simp [upper,polar,fromBlocks_multiply,fromBlocks_transpose]

lemma upper_eq_rank [Fintype J] (A B : Matrix I J K) :
    (upper A B).rank = (polar A B).rank := by
  have he : polar A B = (upper A B).reindex (Equiv.refl _) (Equiv.sumComm J J) := by
    ext (i|i) (j|j) <;> rfl
  rw [he,rank_reindex]

lemma polar_lower [Fintype J] (A B : Matrix I J K) :
    B.rank ≤ (polar A B).rank :=
  Matrix.rank_submatrix_le (polar A B) Sum.inl Sum.inl

end BGFixed.Side

end

/-! A determinant-free bound on the two-by-two linearization of a matrix pencil. -/
noncomputable section
namespace BGFixed.Side
open Finset Function Module Matrix
open scoped Classical BigOperators

variable {K X I J L : Type} [Field K]

variable {m N : ℕ} {t : Fin N → K}

def combine (x : K) (j : Fin m) : ((J ⊕ J) → K) →ₗ[K] (J → K) where
  toFun y := x^(2*j.val) • (y ∘ Sum.inl) + x^(2*j.val+1) • (y ∘ Sum.inr)
  map_add' := by intro v w; funext i; simp; ring
  map_smul' := by intro c v; funext i; simp; ring

variable [Fintype J]

lemma combine_eq (A B : Matrix I J K) (x : K) (j : Fin m) (y : J ⊕ J → K) :
    (A + x • B).mulVecLin (combine x j y) =
      triple x j (((polar A B).mulVecLin y) ∘ Sum.inr)
        (((polar A B).mulVecLin y) ∘ Sum.inl) (B.mulVecLin (y ∘ Sum.inr)) := by
  change (A + x • B) *ᵥ (x^(2*j.val) • (y ∘ Sum.inl) + x^(2*j.val+1) • (y ∘ Sum.inr)) = _
  simp only [add_mulVec,smul_mulVec,mulVec_add,mulVec_smul,smul_add,smul_smul,
    polar,triple,Matrix.mulVecLin_apply,fromBlocks_mulVec,zero_mulVec,add_zero]
  change _ = x^(2*j.val) • (A *ᵥ (y ∘ Sum.inl)) +
    x^(2*j.val+1) • (B *ᵥ (y ∘ Sum.inl) + A *ᵥ (y ∘ Sum.inr)) +
    x^(2*j.val+2) • (B *ᵥ (y ∘ Sum.inr))
  rw [← pow_succ,← pow_succ,smul_add]
  abel

lemma polar_sum [Fintype I] (A B : Matrix I J K) (ht : Injective t) (hn : 2*m < N) :
    m * (polar A B).rank ≤ ∑ i, (A + t i • B).rank := by
  let R := (polar A B).mulVecLin
  obtain ⟨S,hS⟩ := R.rangeRestrict.exists_rightInverse_of_surjective R.range_rangeRestrict
  let P := fun x : K =>
    ∑ j : Fin m, (combine x j).comp (S.comp
      (LinearMap.proj j : (Fin m → LinearMap.range R) →ₗ[K] LinearMap.range R))
  let F := LinearMap.pi fun i =>
    (A + t i • B).mulVecLin.rangeRestrict.comp (P (t i))
  have hF : Injective F := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    let U := fun v : LinearMap.range R => v.val ∘ Sum.inr
    let H := fun v : LinearMap.range R => v.val ∘ Sum.inl
    let C := fun v : LinearMap.range R => B.mulVecLin (S v ∘ Sum.inr)
    have hC : C 0 = 0 := by
      rw [show C 0 = B.mulVecLin (S 0 ∘ Sum.inr) by rfl,map_zero]
      exact map_zero B.mulVecLin
    have hUH (v) (hu : U v = 0) (hh : H v = 0) : v = 0 := by
      apply Subtype.ext
      funext i
      cases i with
      | inl i => exact congrFun hh i
      | inr i => exact congrFun hu i
    refine pairs_inj ht hn U H C hC hUH ?_
    intro i
    have he : (A + t i • B).mulVecLin (P (t i) x) = 0 :=
      congrArg Subtype.val (congrFun hx i)
    simp only [P,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,map_sum,combine_eq] at he
    have hy (v : LinearMap.range R) : (polar A B).mulVecLin (S v) = v.val :=
      congrArg Subtype.val (LinearMap.congr_fun hS v)
    simp only [hy] at he
    exact he
  have he := LinearMap.finrank_le_finrank_of_injective hF
  rw [finrank_pi_fintype,finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at he
  exact he

end BGFixed.Side

end

/-! Sample over the anchor. For each direction the rank loss is at most 2/q. -/
noncomputable section
namespace BGFixed.Side
open Finset Function Module Matrix
open scoped Classical BigOperators

variable {K X I J L : Type} [Field K]

def double (I : Type) : (I ⊕ I) ≃ I × Bool where
  toFun := Sum.elim (fun i => (i,false)) (fun i => (i,true))
  invFun := fun x => if x.2 then Sum.inr x.1 else Sum.inl x.1
  left_inv := by rintro (i|i) <;> rfl
  right_inv := by rintro ⟨i,_|_⟩ <;> rfl

lemma rank_double [Fintype J] (A : Matrix I J K) :
    (upper A 0).rank = 2 * A.rank := by
  have he : upper A 0 = (blockDiagonal (fun _ : Bool => A)).reindex
      (double I).symm (double J).symm := by
    ext (i|i) (j|j) <;> rfl
  rw [he,rank_reindex,rank_bd,sum_const,card_univ,Fintype.card_bool,smul_eq_mul]

lemma upper_unit [Fintype I] [DecidableEq I] {A : Matrix I I K}
    (hA : IsUnit A) (B : Matrix I I K) : IsUnit (upper A B) := by
  obtain ⟨C,hC⟩ := isUnit_iff_exists_inv.mp hA
  refine isUnit_iff_exists_inv.mpr ⟨upper C (-(C*B*C)),?_⟩
  rw [upper_mul,Matrix.mul_neg,← Matrix.mul_assoc,← Matrix.mul_assoc,hC,Matrix.one_mul,
    neg_add_cancel,upper,fromBlocks_one]

variable [Fintype K] [AddCommGroup X] [Module K X] [Fintype X] [Fintype I] [Fintype J]

lemma polar_avg (F : X →ₗ[K] Matrix I J K) (u : X) :
    ((Fintype.card K : ℝ) - 2) * (∑ a, ((polar (F a) (F u)).rank : ℝ)) ≤
    (Fintype.card K : ℝ) * (∑ a, (2:ℝ) * (F a).rank) := by
  let q := Fintype.card K
  let m := (q-1)/2
  have hq : 0 < q := Fintype.card_pos
  have hm : 2*m < Fintype.card K := by change 2*m < q; unfold m; omega
  let t := (Fintype.equivFin K).symm
  have h (a : X) : (m : ℝ) * (polar (F a) (F u)).rank ≤
      ∑ v : K, ((F (a+v • u)).rank : ℝ) := by
    have he := polar_sum (F a) (F u) t.injective hm
    rw [Fintype.sum_equiv t _ (fun v => (F (a+v • u)).rank)
      (fun i => by simp)] at he
    exact_mod_cast he
  have h' := sum_le_sum (s := univ) fun a _ => h a
  have he (v : K) : (∑ a, ((F (a+v • u)).rank : ℝ)) = ∑ a, ((F a).rank : ℝ) :=
    Fintype.sum_equiv (Equiv.addRight (v • u)) _ _ (fun _ => rfl)
  rw [← mul_sum,sum_comm] at h'
  simp only [he,sum_const,card_univ,nsmul_eq_mul] at h'
  have hl : (Fintype.card K:ℝ) - 2 ≤ 2*m := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show q ≤ 2*m+2 by unfold m; omega)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans ?_
  rw [mul_assoc,mul_left_comm (Fintype.card K:ℝ)]
  exact mul_le_mul_of_nonneg_left h' (by norm_num)

end BGFixed.Side

end

/-! Block indices, constant matrices and the iterated linearization. -/
noncomputable section
namespace BGFixed.Side
open Finset Function Module Matrix
open scoped Classical BigOperators

variable {K X I J L : Type} [Field K]

abbrev doubleIdx (X I : Type) := (I ⊕ I) × (X × X)

abbrev Big (X I : Type) : ℕ → Type := Nat.rec I (fun _ B => doubleIdx X B)

instance bigFin [Fintype X] [Fintype I] : (d : ℕ) → Fintype (Big X I d)
  | 0 => ‹Fintype I›
  | d+1 =>
    let _ := bigFin d
    inferInstanceAs (Fintype (doubleIdx X (Big X I d)))

instance bigDec [DecidableEq X] [DecidableEq I] : (d : ℕ) → DecidableEq (Big X I d)
  | 0 => ‹DecidableEq I›
  | d+1 =>
    let _ := bigDec d
    inferInstanceAs (DecidableEq (doubleIdx X (Big X I d)))

abbrev Wide (X I J K : Type) (d : ℕ) := Matrix (Big X I d) (Big X J d) K
abbrev Fam (X I J K : Type) (d : ℕ) := Tup d X → Matrix I J K

variable [DecidableEq X] {d : ℕ}

def ico : (d : ℕ) → Fam X I J K d → Wide X I J K d
  | 0, F => F Fin.elim0
  | d+1, F => blockDiagonal fun p : X × X =>
      upper (ico d (fun u => F (Fin.cons p.1 u))) 0

def linz : (d : ℕ) → Fam X I J K d → Wide X I J K d
  | 0, F => F Fin.elim0
  | d+1, F => blockDiagonal fun p : X × X =>
      polar (linz d (fun u => F (Fin.cons p.1 u))) (linz d (fun u => F (Fin.cons p.2 u)))

def incline : (d : ℕ) → Fam X I J K d → Wide X I J K d
  | 0, F => F Fin.elim0
  | d+1, F => blockDiagonal fun p : X × X =>
      upper (incline d (fun u => F (Fin.cons p.1 u))) (incline d (fun u => F (Fin.cons p.2 u)))

lemma ico_one [DecidableEq I] (d : ℕ) :
    ico d (1 : Fam X I I K d) = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [ico]
    have he : ico d (fun _ : Tup d X => (1 : Matrix I I K)) = 1 := ih
    simp only [Pi.one_apply,he,upper,fromBlocks_one]
    exact blockDiagonal_one

lemma ico_mul [Fintype J] [Fintype X] (F : Fam X I J K d) (G : Fam X J L K d) :
    ico d (fun a => F a * G a) = ico d F * ico d G := by
  induction d with
  | zero => rfl
  | succ d ih =>
    erw [ico,ico,ico,← blockDiagonal_mul]
    congr 1
    funext p
    rw [ih (fun u => F (Fin.cons p.1 u)) (fun u => G (Fin.cons p.1 u))]
    simp [upper_mul]

lemma ico_add (F G : Fam X I J K d) : ico d (F+G) = ico d F + ico d G := by
  induction d with
  | zero => rfl
  | succ d ih =>
    erw [ico,ico,ico,← blockDiagonal_add]
    congr 1
    funext p
    simp only [Pi.add_apply,upper,fromBlocks_add,add_zero,← ih]
    rfl

end BGFixed.Side

end

/-! Linearity and transpose symmetry of iterated blocks. -/
noncomputable section
namespace BGFixed.Side
open Finset Function Module Matrix
open scoped Classical BigOperators

variable {K X I J L : Type} [Field K]
variable [DecidableEq X] {d : ℕ}

def face (F : Fam X I J K (d+1)) (x : X) : Fam X I J K d :=
  fun u => F (Fin.cons x u)

lemma linz_add (F G : Fam X I J K d) : linz d (F+G) = linz d F + linz d G := by
  induction d with
  | zero => rfl
  | succ d ih =>
    erw [linz,linz,linz,← blockDiagonal_add]
    congr 1
    funext p
    simp only [Pi.add_apply,polar,fromBlocks_add,add_zero,← ih]
    rfl

lemma incl_add (F G : Fam X I J K d) : incline d (F+G) = incline d F + incline d G := by
  induction d with
  | zero => rfl
  | succ d ih =>
    erw [incline,incline,incline,← blockDiagonal_add]
    congr 1
    funext p
    simp only [Pi.add_apply,upper,fromBlocks_add,add_zero,← ih]
    rfl

lemma linz_scale (c : K) (F : Fam X I J K d) : linz d (c • F) = c • linz d F := by
  induction d with
  | zero => rfl
  | succ d ih =>
    erw [linz,linz,← blockDiagonal_smul]
    congr 1
    funext p
    simp only [Pi.smul_apply,polar,fromBlocks_smul,smul_zero,← ih]
    rfl

lemma linz_sub (F G : Fam X I J K d) : linz d (F-G) = linz d F - linz d G := by
  rw [sub_eq_add_neg,← neg_one_smul K G,linz_add,linz_scale,neg_one_smul,sub_eq_add_neg]

lemma linz_T (F : Fam X I J K d) :
    (linz d F)ᵀ = linz d (fun x => (F x)ᵀ) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    erw [linz,linz,blockDiagonal_transpose]
    simp only [polar,fromBlocks_transpose,transpose_zero,ih]

def linzMap (d : ℕ) : Fam X I J K d →ₗ[K] Wide X I J K d where
  toFun := linz d
  map_add' := linz_add
  map_smul' := linz_scale

lemma ico_zero : ico d (0 : Fam X I J K d) = 0 := by
  exact add_left_cancel (a := ico d (0 : Fam X I J K d)) (by rw [← ico_add,add_zero,add_zero])

lemma linz_zero : linz d (0 : Fam X I J K d) = 0 := map_zero (linzMap d)

lemma incl_zero : incline d (0 : Fam X I J K d) = 0 := by
  exact add_left_cancel (a := incline d (0 : Fam X I J K d)) (by rw [← incl_add,add_zero,add_zero])

lemma incl_right [Fintype X] [Fintype J] (F : Fam X I J K d) (A : Matrix J L K) :
    incline d (fun x => F x * A) = incline d F * ico d (fun _ => A) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    erw [incline,incline,ico,← blockDiagonal_mul]
    congr 1
    funext p
    rw [ih (fun u => F (Fin.cons p.1 u)),ih (fun u => F (Fin.cons p.2 u))]
    simp [upper_mul]
    rfl

omit [DecidableEq X]

lemma face_add [AddCommGroup X] (F : Fam X I J K (d+1)) (hF : Multi F)
    (x y : X) : face F (x+y) = face F x + face F y :=
  funext fun u => hF.head u _ _

lemma face_lin [AddCommGroup X] [Module K X] {F : Fam X I J K (d+1)}
    (hF : Slots K univ F) :
    ∃ L : X →ₗ[K] Fam X I J K d, ∀ x, L x = face F x := by
  refine ⟨{ toFun := face F
            map_add' := face_add F hF.multi
            map_smul' := ?_ }, fun x => rfl⟩
  intro c x
  funext u
  simpa only [face,Fin.update_cons_zero,Pi.smul_apply,RingHom.id_apply] using
    hF.smul (Fin.cons x u) 0 (mem_univ _) c x

lemma face_slots [AddCommGroup X] [Module K X] {F : Fam X I J K (d+1)}
    (hF : Slots K univ F) (x : X) : Slots K univ (face F x) := by
  constructor
  · intro u v h
    exact congrArg _ (funext fun i => h i (mem_univ _))
  · exact fun u i _ => hF.multi.slice x u i
  · intro u i _ c y
    simpa only [face,Fin.cons_update] using hF.smul (Fin.cons x u) i.succ (mem_univ _) c y

end BGFixed.Side

end

/-! Rank overhead for the simultaneous linearization of any number of slots. -/
noncomputable section
namespace BGFixed.Side
open Finset Function Module Matrix
open scoped Classical BigOperators

variable {K X I J L : Type} [Field K]
variable [DecidableEq X] {d : ℕ}

variable [Fintype X] [Fintype J]

lemma rank_bd_real {Y : Type} [Fintype Y] [DecidableEq Y] (M : Y → Matrix I J K) :
    ((blockDiagonal M).rank : ℝ) = ∑ y, ((M y).rank : ℝ) := by
  rw [rank_bd,Nat.cast_sum]

lemma ico_rank (F : Fam X I J K d) :
    (ico d F).rank = (2*Fintype.card X)^d * ∑ x, (F x).rank := by
  induction d with
  | zero =>
    rw [pow_zero,one_mul]
    let _ : Unique (Tup 0 X) := inferInstance
    rw [Fintype.sum_unique]
    exact congrArg (fun x => (F x).rank) (Subsingleton.elim _ _)
  | succ d ih =>
    erw [ico,rank_bd]
    simp only [rank_double,ih,Fintype.sum_prod_type,sum_const,card_univ,smul_eq_mul]
    have he : (∑ x, (F x).rank) = ∑ a, ∑ x, (F (Fin.cons a x)).rank := by
      let e := Fin.consEquiv (fun _ : Fin (d+1) => X)
      exact ((Fintype.sum_equiv e (fun p => (F (e p)).rank) _ fun _ => rfl).symm).trans
        (Fintype.sum_prod_type (fun p => (F (e p)).rank))
    rw [he,pow_succ]
    simp only [← mul_sum]
    ring

variable [Fintype K] [AddCommGroup X] [Module K X] [Fintype I]

abbrev qF (K : Type) [Fintype K] : ℝ := Fintype.card K

omit [DecidableEq X] in
lemma step_rank (hK : 4 ≤ qF K) (F : X →ₗ[K] Matrix I J K) (u : X) :
    ∑ a, ((polar (F a) (F u)).rank : ℝ) ≤
      (1 + 4 / qF K) * ∑ a, (2:ℝ) * (F a).rank := by
  have hq : 0 < qF K := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < qF K - 2 by linarith)
  refine (polar_avg F u).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  change qF K ≤ _
  field_simp
  nlinarith

lemma multi_rank (hK : 4 ≤ qF K) {F : Fam X I J K d} (hF : Slots K univ F) :
    ((linz d F).rank : ℝ) ≤ (1 + 4 / qF K)^d * (ico d F).rank := by
  induction d with
  | zero => rw [pow_zero,one_mul]; exact le_rfl
  | succ d ih =>
    obtain ⟨G,hG⟩ := face_lin hF
    let P := (linzMap (X := X) (I := I) (J := J) (K := K) d).comp G
    have hP (a) : P a = linz d (fun u => F (Fin.cons a u)) := by
      simp only [P,LinearMap.comp_apply,hG]
      rfl
    erw [linz,ico,rank_bd_real,rank_bd_real]
    simp only [Fintype.sum_prod_type,rank_double,Nat.cast_mul,Nat.cast_ofNat,← hP]
    rw [sum_comm,sum_comm (s := univ) (t := univ) (f := fun a (_ : X) =>
      (2:ℝ)*(ico d (fun u => F (Fin.cons a u))).rank),mul_sum]
    refine sum_le_sum fun u _ => (step_rank hK P u).trans ?_
    rw [pow_succ',mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by unfold qF; positivity)
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [hP,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ih (face_slots hF a)) (by norm_num)

end BGFixed.Side

end

/-! The algebra of block upper triangular changes of coordinates. -/
noncomputable section
namespace BGFixed.Side
open Finset Function Module Matrix
open scoped Classical BigOperators

variable {K X I J L : Type} [Field K]
variable [DecidableEq X] {d : ℕ}
variable [AddCommGroup X]

def Act : (d : ℕ) → Fam X I J K d → Wide X I J K d → Prop
  | 0, F, M => M = F Fin.elim0
  | d+1, F, M => ∃ (A : X → Wide X I J K d) (B : X → X → Wide X I J K d),
      (∀ a, Act d (face F a) (A a)) ∧
      (∀ a u, ∃ G, Act d G (B a u)) ∧
      (∀ a u v, B a (u+v) = B a u + B a v) ∧
      M = blockDiagonal fun p : X × X => upper (A p.1) (B p.1 p.2)

variable {F G : Fam X I J K d} {M N : Wide X I J K d}

lemma Act.zeros (d : ℕ) : Act d (0 : Fam X I J K d) 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Act]
    refine ⟨0,0,fun _ => ih,fun _ _ => ⟨_,ih⟩,by simp,?_⟩
    simp [upper]
    exact blockDiagonal_zero.symm

lemma act_const (F : Fam X I J K d) : Act d F (ico d F) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Act]
    exact ⟨fun a => ico d (face F a),0,fun _ => ih _,fun _ _ => ⟨_,Act.zeros d⟩,by simp,rfl⟩

lemma act_input (hF : Multi F) : Act d F (incline d F) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Act]
    refine ⟨fun a => incline d (face F a),fun _ u => incline d (face F u),
      fun a => ih (hF.slice a),fun _ u => ⟨_,ih (hF.slice u)⟩,?_,rfl⟩
    intro a u v
    dsimp only
    rw [face_add F hF,incl_add]

lemma Act.add (hM : Act d F M) (hN : Act d G N) : Act d (F+G) (M+N) := by
  induction d with
  | zero => rw [Act] at *; rw [hM,hN]; rfl
  | succ d ih =>
    rw [Act] at hM hN ⊢
    obtain ⟨A,B,hA,hB,hb,rfl⟩ := hM
    obtain ⟨C,D,hC,hD,hd,rfl⟩ := hN
    refine ⟨A+C,B+D,fun a => ih (hA a) (hC a),?_,?_,?_⟩
    · intro a u
      obtain ⟨P,hP⟩ := hB a u
      obtain ⟨Q,hQ⟩ := hD a u
      exact ⟨_,ih hP hQ⟩
    · intro a u v
      simp only [Pi.add_apply,hb,hd]
      abel
    · erw [← blockDiagonal_add]
      congr 1
      funext p
      simp only [Pi.add_apply,upper,fromBlocks_add,add_zero]

lemma Act.mul [Fintype X] [Fintype J] {G : Fam X J L K d} {N : Wide X J L K d}
    (hM : Act d F M) (hN : Act d G N) : Act d (fun a => F a * G a) (M*N) := by
  induction d with
  | zero => rw [Act] at *; rw [hM,hN]
  | succ d ih =>
    rw [Act] at hM hN ⊢
    obtain ⟨A,B,hA,hB,hb,rfl⟩ := hM
    obtain ⟨C,D,hC,hD,hd,rfl⟩ := hN
    refine ⟨fun a => A a * C a,fun a u => A a * D a u + B a u * C a,
      fun a => ih (hA a) (hC a),?_,?_,?_⟩
    · intro a u
      obtain ⟨P,hP⟩ := hB a u
      obtain ⟨Q,hQ⟩ := hD a u
      exact ⟨_,(ih (hA a) hQ).add (ih hP (hC a))⟩
    · intro a u v
      dsimp only
      rw [hd,hb,Matrix.mul_add,Matrix.add_mul]
      abel
    · erw [← blockDiagonal_mul]
      simp only [upper_mul]

end BGFixed.Side

end

/-! Inversion at a fixed anchor and the reversal of the block columns. -/
noncomputable section
namespace BGFixed.Side
open Finset Function Module Matrix
open scoped Classical BigOperators

variable {K X I J L : Type} [Field K]
variable [DecidableEq X] {d : ℕ}

variable [DecidableEq I] [Fintype I] [Fintype X]

lemma unit_bd {Y : Type} [Fintype Y] [DecidableEq Y] (M : Y → Matrix I I K)
    (h : ∀ y, IsUnit (M y)) : IsUnit (blockDiagonal M) := by
  choose N hN using fun y => isUnit_iff_exists_inv.mp (h y)
  apply isUnit_iff_exists_inv.mpr
  refine ⟨blockDiagonal N,?_⟩
  rw [← blockDiagonal_mul]
  simp only [hN]
  exact blockDiagonal_one

omit [Fintype I] [Fintype X] in
lemma act_one [AddCommGroup X] (d : ℕ) : Act d (1 : Fam X I I K d) 1 := by
  rw [← ico_one d]
  exact act_const _

lemma Act.unit [AddCommGroup X] {M : Wide X I I K d} (h : Act d 1 M) : IsUnit M := by
  induction d with
  | zero =>
    rw [Act] at h
    rw [h]
    exact isUnit_one
  | succ d ih =>
    rw [Act] at h
    obtain ⟨A,B,hA,_,_,rfl⟩ := h
    exact unit_bd _ fun p => upper_unit (ih (hA p.1)) _

lemma Act.power [AddCommGroup X] {M : Wide X I I K d} (h : Act d 1 M) (n : ℕ) :
    Act d 1 (M^n) := by
  induction n with
  | zero => rw [pow_zero]; exact act_one d
  | succ n ih =>
    rw [pow_succ]
    have he := ih.mul h
    simp only [Pi.one_apply,Matrix.one_mul] at he
    exact he

lemma Act.inverse [AddCommGroup X] [Finite K] {M : Wide X I I K d} (h : Act d 1 M) :
    ∃ N : Wide X I I K d, Act d 1 N ∧ M * N = 1 ∧ N * M = 1 := by
  obtain ⟨U,hU⟩ := h.unit
  obtain ⟨n,hn,he⟩ := (isOfFinOrder_of_finite U).exists_pow_eq_one
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hx : M^(n+1) = 1 := by
    rw [← hU,← Units.val_pow_eq_pow_val,he,Units.val_one]
  exact ⟨M^n,h.power n,(pow_succ' _ _).symm.trans hx,(pow_succ _ _).symm.trans hx⟩

def revM (X I K : Type) [DecidableEq X] [DecidableEq I] [Field K] :
    (d : ℕ) → Wide X I I K d
  | 0 => (1 : Matrix I I K)
  | d+1 => blockDiagonal fun _ : X × X =>
      fromBlocks 0 (revM X I K d) (revM X I K d) 0

omit [Fintype I] [DecidableEq I] in
lemma rev_swap [DecidableEq J] [Fintype J] (F : Fam X I J K d) :
    linz d F * revM X J K d = incline d F ∧ incline d F * revM X J K d = linz d F := by
  induction d with
  | zero =>
    change F Fin.elim0 * (1 : Matrix J J K) = _ ∧ F Fin.elim0 * (1 : Matrix J J K) = _
    rw [Matrix.mul_one]
    exact ⟨rfl,rfl⟩
  | succ d ih =>
    constructor
    · erw [linz,revM,incline,← blockDiagonal_mul]
      simp only [polar,upper,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,
        zero_add,(ih _).1]
    · erw [incline,revM,linz,← blockDiagonal_mul]
      simp only [polar,upper,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,
        zero_add,(ih _).2]

end BGFixed.Side

end

/-! The coefficient data form a module for left and transposed right actions. -/
noncomputable section
namespace BGFixed.Side
open Finset Function Module Matrix
open scoped Classical BigOperators

variable {K X I J L : Type} [Field K]
variable [DecidableEq X] {d : ℕ}
variable [AddCommGroup X]

def Polar : (d : ℕ) → Wide X I J K d → Prop
  | 0, _ => True
  | d+1, M => ∃ (A : X → Wide X I J K d) (B : X → X → Wide X I J K d),
      (∀ a, Polar d (A a)) ∧ (∀ a u, Polar d (B a u)) ∧
      (∀ a u v, B a (u+v) = B a u + B a v) ∧
      M = blockDiagonal fun p : X × X => polar (A p.1) (B p.1 p.2)

variable {M N : Wide X I J K d}

lemma polar_input {F : Fam X I J K d} (hF : Multi F) : Polar d (linz d F) := by
  induction d with
  | zero => exact True.intro
  | succ d ih =>
    rw [Polar]
    refine ⟨fun a => linz d (face F a),fun _ u => linz d (face F u),
      fun a => ih (hF.slice a),fun _ u => ih (hF.slice u),?_,rfl⟩
    intro a u v
    dsimp only
    rw [face_add F hF,linz_add]

lemma Polar.T (h : Polar d M) : Polar d Mᵀ := by
  induction d with
  | zero => exact True.intro
  | succ d ih =>
    rw [Polar] at h ⊢
    obtain ⟨A,B,hA,hB,hb,rfl⟩ := h
    refine ⟨fun a => (A a)ᵀ,fun a u => (B a u)ᵀ,fun a => ih (hA a),
      fun a u => ih (hB a u),?_,?_⟩
    · intro a u v
      simp only [hb,transpose_add]
    · erw [blockDiagonal_transpose]
      simp only [polar,fromBlocks_transpose,transpose_zero]

lemma Polar.plus (h : Polar d M) (g : Polar d N) : Polar d (M+N) := by
  induction d with
  | zero => exact True.intro
  | succ d ih =>
    rw [Polar] at h g ⊢
    obtain ⟨A,B,hA,hB,hb,rfl⟩ := h
    obtain ⟨C,D,hC,hD,hd,rfl⟩ := g
    refine ⟨A+C,B+D,fun a => ih (hA a) (hC a),fun a u => ih (hB a u) (hD a u),?_,?_⟩
    · intro a u v
      simp only [Pi.add_apply,hb,hd]
      abel
    · erw [← blockDiagonal_add]
      congr 1
      funext p
      simp only [Pi.add_apply,polar,fromBlocks_add,add_zero]

lemma Polar.scale (h : Polar d M) (c : K) : Polar d (c • M) := by
  induction d with
  | zero => exact True.intro
  | succ d ih =>
    rw [Polar] at h ⊢
    obtain ⟨A,B,hA,hB,hb,rfl⟩ := h
    refine ⟨c • A,c • B,fun a => ih (hA a),fun a u => ih (hB a u),?_,?_⟩
    · intro a u v
      simp only [Pi.smul_apply,hb,smul_add]
    · erw [← blockDiagonal_smul]
      congr 1
      funext p
      simp only [Pi.smul_apply,polar,fromBlocks_smul,smul_zero]

lemma Polar.minus (h : Polar d M) (g : Polar d N) : Polar d (M-N) := by
  rw [sub_eq_add_neg,← neg_one_smul K N]
  exact h.plus (g.scale _)

lemma Polar.act [Fintype X] [Fintype J] {F : Fam X I J K d} {P : Wide X J L K d}
    (h : Polar d P) (g : Act d F M) : Polar d (M*P) := by
  induction d with
  | zero => exact True.intro
  | succ d ih =>
    rw [Polar] at h ⊢
    rw [Act] at g
    obtain ⟨A,B,hA,hB,hb,rfl⟩ := g
    obtain ⟨C,D,hC,hD,hd,rfl⟩ := h
    refine ⟨fun a => A a * C a,fun a u => A a * D a u + B a u * C a,
      fun a => ih (hC a) (hA a),?_,?_,?_⟩
    · intro a u
      obtain ⟨F',hF'⟩ := hB a u
      exact (ih (hD a u) (hA a)).plus (ih (hC a) hF')
    · intro a u v
      dsimp only
      rw [hd,hb,Matrix.mul_add,Matrix.add_mul]
      abel
    · erw [← blockDiagonal_mul]
      simp only [upper_polar]

lemma Polar.both [Fintype X] [Fintype I] [Fintype J] {P : Wide X I I K d} {Q : Wide X J J K d}
    {F : Fam X I I K d} {G : Fam X J J K d} (h : Polar d M)
    (hP : Act d F P) (hQ : Act d G Q) : Polar d (P*M*Qᵀ) := by
  have hh := (((h.act hP).T).act hQ).T
  rw [transpose_mul,transpose_transpose] at hh
  exact hh

end BGFixed.Side

end

/-! Reading the highest coefficient of a polar block. -/
noncomputable section
namespace BGFixed.Side
open Finset Function Module Matrix
open scoped Classical BigOperators

variable {K X I J L : Type} [Field K]
variable [DecidableEq X] {d : ℕ}

def atIndex : (d : ℕ) → Tup d X → Tup d X → I → Big X I d
  | 0, _, _, i => i
  | d+1, a, u, i => (Sum.inl (atIndex d (Fin.tail a) (Fin.tail u) i),a 0,u 0)

def take (M : Wide X I J K d) (a u : Tup d X) : Matrix I J K :=
  M.submatrix (atIndex d a u) (atIndex d a u)

omit [DecidableEq X] in
lemma take_add (M N : Wide X I J K d) (a u : Tup d X) :
    take (M+N) a u = take M a u + take N a u := rfl

omit [DecidableEq X] in
lemma take_sub (M N : Wide X I J K d) (a u : Tup d X) :
    take (M-N) a u = take M a u - take N a u := rfl

lemma take_cons (A : X → Wide X I J K d) (B : X → X → Wide X I J K d)
    (x y : X) (a u : Tup d X) :
    take (d := d+1) (blockDiagonal (fun p : X × X => polar (A p.1) (B p.1 p.2)))
      (Fin.cons x a) (Fin.cons y u) = take (B x y) a u := by
  ext i j
  simp [take,submatrix_apply,atIndex,blockDiagonal_apply,polar]

lemma take_linz (F : Fam X I J K d) (a u : Tup d X) : take (linz d F) a u = F u := by
  induction d with
  | zero => rw [Subsingleton.elim u Fin.elim0]; rfl
  | succ d ih =>
    obtain ⟨⟨x,a⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (d+1) => X)).surjective a
    obtain ⟨⟨y,u⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (d+1) => X)).surjective u
    exact (take_cons (fun x => linz d (face F x)) (fun _ y => linz d (face F y))
      x y a u).trans (ih _ _ _)

lemma Polar.read [AddCommGroup X] {M : Wide X I J K d} (h : Polar d M) (a : Tup d X) :
    Multi (take M a) := by
  induction d with
  | zero => exact fun _ i => i.elim0
  | succ d ih =>
    obtain ⟨⟨x,a⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (d+1) => X)).surjective a
    rw [Polar] at h
    obtain ⟨A,B,_,hB,hb,rfl⟩ := h
    change Multi (take (d := d+1) _ (Fin.cons x a))
    apply multi_cons
    · intro u y z
      simp only [take_cons,hb,take_add]
    · intro y
      have he : (fun u => take (d := d+1)
          (blockDiagonal (fun p : X × X => polar (A p.1) (B p.1 p.2)))
          (Fin.cons x a) (Fin.cons y u)) = take (B x y) a :=
        funext fun u => take_cons A B x y a u
      rw [he]
      exact ih (hB x y) a

omit [DecidableEq X] in
lemma sum_cons {U : Type} [AddCommMonoid U] [Fintype X] (f : Tup (d+1) X → U) :
    (∑ z, f z) = ∑ x, ∑ u, f (Fin.cons x u) := by
  let e := Fin.consEquiv (fun _ : Fin (d+1) => X)
  exact (Fintype.sum_equiv e (fun p => f (e p)) f fun _ => rfl).symm.trans
    (Fintype.sum_prod_type (fun p => f (e p)))

lemma Polar.rank_read [AddCommGroup X] [Fintype X] [Fintype J]
    {M : Wide X I J K d} (h : Polar d M) :
    (∑ a, ∑ u, (take M a u).rank) ≤ M.rank := by
  induction d with
  | zero =>
    rw [Fintype.sum_unique,Fintype.sum_unique]
    exact le_rfl
  | succ d ih =>
    rw [Polar] at h
    obtain ⟨A,B,_,hB,_,rfl⟩ := h
    erw [rank_bd,Fintype.sum_prod_type,sum_cons]
    refine sum_le_sum fun x _ => ?_
    simp only [sum_cons (d := d) (X := X),take_cons]
    rw [sum_comm]
    exact sum_le_sum fun y _ => (ih (hB x y)).trans (polar_lower _ _)

end BGFixed.Side

end
