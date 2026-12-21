import Conjectures.Erdos.Oai14OrderTriple.Column
import Conjectures.Erdos.Oai14OrderTriple.Dilation

/-
SPDX-License-Identifier: Apache-2.0
Telescoping products on an unordered finite type with distinct real ranks.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
lemma sweep (w f : D → ℝ) (s : Finset D) (h : Set.InjOn w s) :
    ∑ i ∈ s, (f i - 1) * ∏ j ∈ s with w j < w i, f j = (∏ i ∈ s, f i) - 1 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · simp
    obtain ⟨i,hi,hmax⟩ := exists_max_image s w hne
    have h₀ : ∀ j ∈ s, j ≠ i → w j < w i :=
      fun j hj ne => (hmax j hj).lt_of_ne (fun e => ne (h hj hi e))
    have h₁ : s.filter (fun j => w j < w i) = s.erase i := by
      ext j
      simp only [mem_filter,mem_erase]
      exact ⟨fun h => ⟨fun e => (ne_of_lt h.2) (congrArg w e),h.1⟩,
        fun h => ⟨h.2,h₀ j h.2 h.1⟩⟩
    have h₂ (j : D) (hj : j ∈ s.erase i) :
        s.filter (fun k => w k < w j) = (s.erase i).filter (fun k => w k < w j) := by
      ext k
      simp only [mem_filter,mem_erase]
      refine ⟨fun a => ⟨⟨?_,a.1⟩,a.2⟩,fun a => ⟨a.1.2,a.2⟩⟩
      rintro rfl
      exact (hmax j (mem_of_mem_erase hj)).not_gt a.2
    rw [← add_sum_erase _ _ hi,← mul_prod_erase _ _ hi,h₁]
    refine congrArg (_ + ·) (sum_congr rfl fun j hj => congrArg (_ * ·)
      (congrArg (fun t => ∏ k ∈ t, f k) (h₂ j hj))) |>.trans ?_
    rw [ih (s.erase i) (erase_ssubset hi) (h.mono (erase_subset i s))]
    ring

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
Finite unions of separated intervals in disjoint copies of the real line.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
structure Line (D : Type) where
  a : D → ℝ
  b : D → ℝ
  pos : ∀ i, a i < b i
  same : D → D → Prop
  eqv : Equivalence same
  sep : ∀ {i j}, same i j → i ≠ j → b i < a j ∨ b j < a i

namespace Line
variable (A : Line D) {i j k : D}

def w (i : D) := A.b i - A.a i
lemma wp (i : D) : 0 < A.w i := sub_pos.mpr (A.pos i)
def lt (i j : D) := A.same i j ∧ A.b i < A.b j
lemma lt_ne (h : A.lt i j) : i ≠ j := fun e => (ne_of_lt h.2) (congrArg A.b e)
lemma gap (h : A.lt i j) : A.b i < A.a j :=
  (A.sep h.1 (A.lt_ne h)).resolve_right (not_lt.mpr ((A.pos i).trans h.2).le)
lemma lt_trans (h : A.lt i j) (l : A.lt j k) : A.lt i k :=
  ⟨A.eqv.trans h.1 l.1,h.2.trans l.2⟩
@[simp] lemma lt_self (i : D) : ¬ A.lt i i := fun h => lt_irrefl _ h.2
lemma trich (h : A.same i j) (e : i ≠ j) : A.lt i j ∨ A.lt j i := by
  exact (A.sep h e).imp (fun l => ⟨h,l.trans (A.pos j)⟩)
    (fun l => ⟨A.eqv.symm h,l.trans (A.pos i)⟩)
lemma unique_end (h : A.same i j) (e : A.b i = A.b j) : i = j := by
  by_contra hn
  exact (A.trich h hn).elim (fun t => t.2.ne e) (fun t => t.2.ne e.symm)

def rev : Line D where
  a i := -A.b i
  b i := -A.a i
  pos i := neg_lt_neg (A.pos i)
  same := A.same
  eqv := A.eqv
  sep h e := (A.sep h e).symm.imp neg_lt_neg neg_lt_neg

@[simp] lemma rev_lt : A.rev.lt i j ↔ A.lt j i := by
  constructor
  · intro h
    exact ⟨A.eqv.symm h.1,(neg_lt_neg_iff.mp (A.rev.gap h)).trans (A.pos i)⟩
  · intro h
    exact ⟨A.eqv.symm h.1,neg_lt_neg ((A.pos j).trans (A.gap h))⟩
@[simp] lemma rev_w (i : D) : A.rev.w i = A.w i := by simp [rev,w,sub_eq_neg_add,add_comm]

def ratio (i j : D) := (A.b i - A.a j) / (A.b i - A.b j)
lemma ratio_pos (h : A.same i j) (e : i ≠ j) : 0 < A.ratio i j := by
  rcases A.trich h e with h|h
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (A.gap h)) (sub_neg.mpr h.2)
  · exact div_pos (sub_pos.mpr ((A.pos j).trans h.2)) (sub_pos.mpr h.2)

lemma ratio_sub (h : A.same i j) (e : i ≠ j) :
    A.ratio i j - 1 = A.w j / (A.b i - A.b j) := by
  have ht := sub_ne_zero.mpr (mt (A.unique_end h) e)
  unfold ratio w
  field_simp
  ring

end Line

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
The two triangular eigenbases normalized to unit diagonal.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
namespace Line
variable (A : Line D) {i j k : D}
variable [Fintype D]

def front (i : D) := ∏ j with A.lt j i, A.ratio i j
def back (i : D) := ∏ j with A.lt i j, A.ratio i j
def α (i : D) := A.w i * A.front i
def F (i : D) := A.α i / A.back i

lemma front_pos (i : D) : 0 < A.front i := by
  refine prod_pos fun j hj => ?_
  have h := (mem_filter.mp hj).2
  exact A.ratio_pos (A.eqv.symm h.1) (A.lt_ne h).symm
lemma back_pos (i : D) : 0 < A.back i := by
  refine prod_pos fun j hj => ?_
  have h := (mem_filter.mp hj).2
  exact A.ratio_pos h.1 (A.lt_ne h)
lemma α_pos (i : D) : 0 < A.α i := mul_pos (A.wp i) (A.front_pos i)
lemma F_pos (i : D) : 0 < A.F i := div_pos (A.α_pos i) (A.back_pos i)

def mid (i j : D) := univ.filter fun k => A.lt i k ∧ A.lt k j
def past (i j : D) := ∏ k ∈ A.mid i j, A.ratio i k
def future (i j : D) := ∏ k ∈ A.mid i j, A.ratio j k

def H : Matrix D D ℝ := Matrix.of fun i j =>
  (if i = j then 1 else 0) +
    if A.lt i j then (A.ratio i j - 1) * A.past i j else 0
def V : Matrix D D ℝ := Matrix.of fun i j =>
  (if i = j then 1 else 0) +
    if A.lt i j then A.w j / (A.b j - A.b i) * A.future i j else 0
def B : Matrix D D ℝ := diagonal A.b +
  Matrix.of fun i j => if A.lt i j then A.w j else 0

@[simp] lemma H_diag (i : D) : A.H i i = 1 := by simp [H]
@[simp] lemma V_diag (i : D) : A.V i i = 1 := by simp [V]
lemma H_order (h : A.H i j ≠ 0) : i = j ∨ A.lt i j := by
  by_contra! hn
  exact h (by simp [H,hn.1,hn.2])
lemma V_order (h : A.V i j ≠ 0) : i = j ∨ A.lt i j := by
  by_contra! hn
  exact h (by simp [V,hn.1,hn.2])
lemma H_same (h : A.H i j ≠ 0) : A.same i j :=
  (A.H_order h).elim (fun e => e ▸ A.eqv.refl i) And.left
lemma V_same (h : A.V i j ≠ 0) : A.same i j :=
  (A.V_order h).elim (fun e => e ▸ A.eqv.refl i) And.left

@[simp] lemma mem_mid : k ∈ A.mid i j ↔ A.lt i k ∧ A.lt k j := by simp [mid]

end Line

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
Row sums and endpoint eigenvalues from triangular product differences.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
namespace Line
variable (A : Line D) {i j k : D}
variable [Fintype D]

lemma H_partial (s : Finset D) (hi : i ∈ s) (hs : ∀ j ∈ s, ∀ k, A.lt k j → k ∈ s) :
    ∑ j ∈ s, A.H i j = ∏ j ∈ s with A.lt i j, A.ratio i j := by
  let t := s.filter (A.lt i)
  have sub {j} (h : j ∈ t) := (mem_filter.mp h).2
  have inj : Set.InjOn A.b t := fun _ hj _ hk =>
    A.unique_end (A.eqv.trans (A.eqv.symm (sub hj).1) (sub hk).1)
  have eq (j : D) (hj : j ∈ t) :
      A.mid i j = t.filter (fun k => A.b k < A.b j) := by
    ext k
    rw [mem_mid,mem_filter]
    refine ⟨fun h => ⟨mem_filter.mpr ⟨hs j (mem_filter.mp hj).1 k h.2,h.1⟩,h.2.2⟩,?_⟩
    intro h
    exact ⟨sub h.1,A.eqv.trans (A.eqv.symm (sub h.1).1) (sub hj).1,h.2⟩
  simp only [H,of_apply,sum_add_distrib,sum_ite_eq,hi,ite_true,← sum_filter]
  have he := sum_congr (s₁:=t) rfl (fun j hj =>
    congrArg (fun u => (A.ratio i j - 1) * ∏ k ∈ u, A.ratio i k) (eq j hj))
  exact (congrArg (1 + ·) (he.trans (sweep _ _ _ inj))).trans (by ring)

lemma H_one : A.H *ᵥ (fun _ => 1) = A.back := by
  funext i
  simp only [mulVec,dotProduct,mul_one]
  exact A.H_partial _ (mem_univ i) (fun _ _ _ _ => mem_univ _)

lemma H_before (i j : D) : ∑ k with A.lt k j, A.H i k =
    if A.lt i j then A.past i j else 0 := by
  split
  next h =>
    rw [A.H_partial (i:=i) (univ.filter fun k => A.lt k j) (mem_filter.mpr ⟨mem_univ _,h⟩)
      (fun _ h' _ l => mem_filter.mpr ⟨mem_univ _,A.lt_trans l (mem_filter.mp h').2⟩)]
    simp [past,mid,filter_filter,and_comm]
  next h =>
    refine sum_eq_zero fun k hk => ?_
    by_contra hn
    rcases A.H_order hn with rfl|hh
    · exact h (mem_filter.mp hk).2
    · exact h (A.lt_trans hh (mem_filter.mp hk).2)

lemma HB : A.H * A.B = diagonal A.b * A.H := by
  ext i j
  rw [B,Matrix.mul_add,Matrix.add_apply,mul_diagonal,diagonal_mul,Matrix.mul_apply]
  simp only [of_apply,mul_ite,mul_zero,← sum_filter,← sum_mul,H_before]
  by_cases h : A.lt i j
  · have ht := sub_ne_zero.mpr h.2.ne
    simp only [H,of_apply,ite_eq_right (A.lt_ne h),ite_eq_left h,A.ratio_sub h.1 (A.lt_ne h)]
    field_simp
    ring
  · by_cases e : i = j
    · subst j
      simp
    · simp [H,h,e]

end Line

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
The weighted column sums give the residues before diagonal normalization.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
namespace Line
variable (A : Line D) {i j k : D}
variable [Fintype D]

lemma wV (i j : D) : A.w i * A.V i j =
    (if i = j then A.w j else 0) +
    if A.lt i j then A.w j * ((A.ratio j i - 1) * A.future i j) else 0 := by
  by_cases e : i = j
  · subst i
    simp
  by_cases h : A.lt i j
  · simp only [V,of_apply,ite_eq_left h,ite_eq_right e,zero_add,
      A.ratio_sub (A.eqv.symm h.1) (Ne.symm e)]
    ring
  · simp [V,e,h]

lemma V_partial (s : Finset D) (hj : j ∈ s) (hs : ∀ i ∈ s, ∀ k, A.lt i k → k ∈ s) :
    ∑ i ∈ s, A.w i * A.V i j = A.w j * ∏ i ∈ s with A.lt i j, A.ratio j i := by
  let t := s.filter (fun i => A.lt i j)
  have sub {i} (h : i ∈ t) := (mem_filter.mp h).2
  have inj : Set.InjOn (fun i => -A.b i) t := fun _ hi _ hk e =>
    A.unique_end (A.eqv.trans (sub hi).1 (A.eqv.symm (sub hk).1)) (neg_injective e)
  have eq (i : D) (hi : i ∈ t) :
      A.mid i j = t.filter (fun k => -A.b k < -A.b i) := by
    ext k
    rw [mem_mid,mem_filter,neg_lt_neg_iff]
    refine ⟨fun h => ⟨mem_filter.mpr ⟨hs i (mem_filter.mp hi).1 k h.1,h.2⟩,h.1.2⟩,?_⟩
    intro h
    exact ⟨⟨A.eqv.trans (sub hi).1 (A.eqv.symm (sub h.1).1),h.2⟩,sub h.1⟩
  simp only [wV,sum_add_distrib,sum_ite_eq',hj,ite_true,← sum_filter,← mul_sum]
  have he := sum_congr (s₁:=t) rfl (fun i hi =>
    congrArg (fun u => (A.ratio j i - 1) * ∏ k ∈ u, A.ratio j k) (eq i hi))
  change A.w j + A.w j * (∑ i ∈ t, (A.ratio j i - 1) * ∏ k ∈ A.mid i j, A.ratio j k) = _
  rw [he,sweep _ _ _ inj]
  unfold t
  ring

lemma V_w : A.Vᵀ *ᵥ A.w = A.α := by
  funext j
  simp only [mulVec,dotProduct,transpose_apply,mul_comm _ (A.w _)]
  exact A.V_partial _ (mem_univ j) (fun _ _ _ _ => mem_univ _)

lemma V_after (i j : D) : ∑ k with A.lt i k, A.w k * A.V k j =
    if A.lt i j then A.w j * A.future i j else 0 := by
  split
  next h =>
    rw [A.V_partial (j:=j) (univ.filter (A.lt i)) (mem_filter.mpr ⟨mem_univ _,h⟩)
      (fun _ h' _ l => mem_filter.mpr ⟨mem_univ _,A.lt_trans (mem_filter.mp h').2 l⟩)]
    simp [future,mid,filter_filter]
  next h =>
    refine sum_eq_zero fun k hk => mul_eq_zero_of_right _ ?_
    by_contra hn
    rcases A.V_order hn with rfl|hh
    · exact h (mem_filter.mp hk).2
    · exact h (A.lt_trans (mem_filter.mp hk).2 hh)

lemma BV : A.B * A.V = A.V * diagonal A.b := by
  ext i j
  rw [B,Matrix.add_mul,Matrix.add_apply,diagonal_mul,mul_diagonal,Matrix.mul_apply]
  simp only [of_apply,ite_mul,zero_mul,← sum_filter,V_after]
  by_cases h : A.lt i j
  · have ht := sub_ne_zero.mpr h.2.ne'
    simp only [V,of_apply,ite_eq_right (A.lt_ne h),ite_eq_left h]
    field_simp
    ring
  · by_cases e : i = j
    · subst j
      simp
    · simp [V,h,e]

end Line

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
Locality by components and biorthogonality for the triangular bases.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
namespace Line
variable (A : Line D) {i j k : D}
variable [Fintype D]

def Local (M : Matrix D D ℝ) := ∀ i j, M i j ≠ 0 → A.same i j

variable {A} {M N : Matrix D D ℝ}
lemma Local.mul (h : A.Local M) (g : A.Local N) : A.Local (M * N) := by
  intro i j hn
  obtain ⟨k,_,hc⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ k, M i k * N k j ≠ 0 from hn)
  exact A.eqv.trans (h i k (left_ne_zero_of_mul hc)) (g k j (right_ne_zero_of_mul hc))
omit [Fintype D] in
lemma Local.tr (h : A.Local M) : A.Local Mᵀ := fun i j hn => A.eqv.symm (h j i hn)
omit [Fintype D] in
lemma Local.sub (h : A.Local M) (g : A.Local N) : A.Local (M-N) := by
  intro i j hn
  by_contra hs
  exact hn (by simp [not_imp_comm.mp (h i j) hs,not_imp_comm.mp (g i j) hs])
variable (A)
omit [Fintype D] in
lemma loc_diag (v : D → ℝ) : A.Local (diagonal v) := by
  intro i j hn
  by_cases e : i = j
  · exact e ▸ A.eqv.refl i
  · exact False.elim (hn (diagonal_apply_ne _ e))
lemma loc_H : A.Local A.H := fun _ _ => A.H_same
lemma loc_V : A.Local A.V := fun _ _ => A.V_same

lemma diagonal_only (h : A.Local M) (he : diagonal A.b * M = M * diagonal A.b)
    (hn : i ≠ j) : M i j = 0 := by
  by_contra hh
  have ht := congrArg (fun Z => Z i j) he
  simp only [diagonal_mul,mul_diagonal] at ht
  exact hn (A.unique_end (h i j hh) (mul_right_cancel₀ hh (ht.trans (mul_comm _ _))))

lemma HV : A.H * A.V = 1 := by
  have he : diagonal A.b * (A.H * A.V) = A.H * A.V * diagonal A.b := by
    rw [← Matrix.mul_assoc,← A.HB,Matrix.mul_assoc,A.BV,Matrix.mul_assoc]
  ext i j
  by_cases hn : i = j
  · subst j
    rw [Matrix.mul_apply,sum_eq_single_of_mem i (mem_univ i),H_diag,V_diag,mul_one,one_apply_eq]
    intro k _ hn
    by_contra hm
    have ha := (A.H_order (left_ne_zero_of_mul hm)).resolve_left (Ne.symm hn)
    have hb := (A.V_order (right_ne_zero_of_mul hm)).resolve_left hn
    exact A.lt_self i (A.lt_trans ha hb)
  · exact (A.diagonal_only (A.loc_H.mul A.loc_V) he hn).trans (one_apply_ne hn).symm

lemma VH : A.V * A.H = 1 := mul_eq_one_comm.mp A.HV

end Line

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
The common metric is forced by its one-vector and its self-adjoint endpoint operator.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
namespace Line
variable (A : Line D) {i j k : D}
variable [Fintype D]

def form : Matrix D D ℝ := A.Hᵀ * diagonal A.F * A.H

lemma form_symm : A.formᵀ = A.form := by
  rw [form,transpose_mul,transpose_mul,diagonal_transpose,transpose_transpose,Matrix.mul_assoc]
lemma loc_form : A.Local A.form := (A.loc_H.tr.mul (A.loc_diag _)).mul A.loc_H
lemma form_one : A.form *ᵥ (fun _ => 1) = A.w := by
  have he : diagonal A.F *ᵥ A.back = A.α := by
    funext i
    rw [mulVec_diagonal,F,div_mul_cancel₀ _ (A.back_pos i).ne']
  rw [form,← mulVec_mulVec,A.H_one,← mulVec_mulVec,he,← A.V_w,mulVec_mulVec,
    ← transpose_mul,A.VH,transpose_one,one_mulVec]
lemma form_B : A.form * A.B = A.Bᵀ * A.form := by
  have he := congrArg Matrix.transpose A.HB
  rw [transpose_mul,transpose_mul,diagonal_transpose] at he
  have hc : diagonal A.b * diagonal A.F = diagonal A.F * diagonal A.b := by
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]; simp [mul_comm]
  rw [form,Matrix.mul_assoc,A.HB,← Matrix.mul_assoc A.Bᵀ,← Matrix.mul_assoc A.Bᵀ,he]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc (diagonal A.F) (diagonal A.b),← hc]

lemma unique_form {M : Matrix D D ℝ} (h : A.Local M)
    (he : M * A.B = A.Bᵀ * M) (hw : M *ᵥ (fun _ => 1) = A.w) : M = A.form := by
  let Y := A.Vᵀ * M * A.V
  have hy : A.Local Y := (A.loc_V.tr.mul h).mul A.loc_V
  have hyb : diagonal A.b * Y = Y * diagonal A.b := by
    have ht := congrArg Matrix.transpose A.BV
    rw [transpose_mul,transpose_mul,diagonal_transpose] at ht
    unfold Y
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← ht,Matrix.mul_assoc A.Vᵀ _ M,← he,
      Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,A.BV,Matrix.mul_assoc]
  have hv : A.V *ᵥ A.back = (fun _ => 1) := by
    rw [← A.H_one,mulVec_mulVec,A.VH,one_mulVec]
  have ha : Y *ᵥ A.back = A.α := by
    unfold Y
    rw [← mulVec_mulVec,hv,← mulVec_mulVec,hw,A.V_w]
  have hd : Y = diagonal A.F := by
    ext i j
    by_cases e : i = j
    · subst j
      rw [diagonal_apply_eq,F,eq_div_iff (A.back_pos i).ne',← ha,mulVec,dotProduct,
        sum_eq_single_of_mem i (mem_univ _)]
      intro k _ ne
      rw [A.diagonal_only hy hyb (Ne.symm ne),zero_mul]
    · exact (A.diagonal_only hy hyb e).trans (diagonal_apply_ne _ e).symm
  rw [form,← hd]
  unfold Y
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,A.VH,transpose_one,
    Matrix.one_mul,Matrix.mul_assoc,A.VH,Matrix.mul_one]

end Line

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
Reflection preserves the metric by the rank-one relation in every component.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
namespace Line
variable (A : Line D) {i j k : D}
variable [Fintype D]

omit [Fintype D] in
lemma B_mirror (i j : D) :
    (A.B + A.rev.B) i j = if A.same i j then A.w j else 0 := by
  by_cases e : i = j
  · subst j
    simp [B,A.eqv.refl,w,rev]
    ring
  simp only [B,Matrix.add_apply,diagonal_apply_ne _ e,of_apply,zero_add,rev_lt,rev_w]
  by_cases h : A.same i j
  · rcases A.trich h e with l|l
    · simp [h,l,show ¬ A.lt j i from fun q => A.lt_self _ (A.lt_trans l q)]
    · simp [h,l,show ¬ A.lt i j from fun q => A.lt_self _ (A.lt_trans l q)]
  · simp [lt,h,mt A.eqv.symm h]

lemma form_pair (i j : D) :
    (A.form * (A.B + A.rev.B)) i j = if A.same i j then A.w i * A.w j else 0 := by
  have h : ∑ k, A.form i k = A.w i := by
    simpa [mulVec,dotProduct] using congrFun A.form_one i
  rw [Matrix.mul_apply,← h,sum_mul,ite_sum_zero]
  refine sum_congr rfl fun k _ => ?_
  rw [B_mirror]
  by_cases e : A.form i k = 0
  · simp [e]
  have he := A.loc_form i k e
  have hl : A.same k j ↔ A.same i j :=
    ⟨A.eqv.trans he,A.eqv.trans (A.eqv.symm he)⟩
  simp [hl,mul_ite]

lemma mirror : A.rev.form = A.form := by
  symm
  apply A.rev.unique_form A.loc_form _ (by rw [A.form_one]; exact funext fun _ => (A.rev_w _).symm)
  have h : (A.form * (A.B + A.rev.B))ᵀ = A.form * (A.B + A.rev.B) := by
    ext i j
    have he : A.same i j ↔ A.same j i := ⟨A.eqv.symm,A.eqv.symm⟩
    simp [form_pair,he,mul_comm]
  rw [transpose_mul,transpose_add,A.form_symm,Matrix.add_mul,Matrix.mul_add,A.form_B] at h
  exact (add_left_cancel h).symm

end Line

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
Triangular square roots and their explicit inverses.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
namespace Line
variable (A : Line D) {i j k : D}
variable [Fintype D]

def d (i : D) := √(A.F i)
lemma dp (i : D) : 0 < A.d i := sqrt_pos.mpr (A.F_pos i)
lemma d_sq (i : D) : A.d i ^ 2 = A.F i := sq_sqrt (A.F_pos i).le
def Z := diagonal A.d * A.H
def Y := A.V * diagonal fun i => (A.d i)⁻¹

lemma ZY : A.Z * A.Y = 1 := by
  have hd : (fun i => A.d i * (A.d i)⁻¹) = fun _ => 1 :=
    funext fun i => mul_inv_cancel₀ (A.dp i).ne'
  rw [Z,Y,Matrix.mul_assoc,← Matrix.mul_assoc A.H,A.HV,Matrix.one_mul,
    diagonal_mul_diagonal,hd,diagonal_one]
lemma YZ : A.Y * A.Z = 1 := mul_eq_one_comm.mp A.ZY

lemma ZtZ : A.Zᵀ * A.Z = A.form := by
  have hd : (fun i => A.d i * A.d i) = A.F :=
    funext fun i => (pow_two _).symm.trans (A.d_sq i)
  rw [Z,transpose_mul,diagonal_transpose,← Matrix.mul_assoc,Matrix.mul_assoc A.Hᵀ,
    diagonal_mul_diagonal,hd,form]
lemma ZtZ' : A.rev.Zᵀ * A.rev.Z = A.form := A.rev.ZtZ.trans A.mirror

def Rising (M : Matrix D D ℝ) := ∀ i j, M i j ≠ 0 → i = j ∨ A.lt i j
lemma Z_rising : A.Rising A.Z := by
  intro i j h
  rw [Z,diagonal_mul] at h
  exact A.H_order (right_ne_zero_of_mul h)
lemma Y_rising : A.Rising A.Y := by
  intro i j h
  rw [Y,mul_diagonal] at h
  exact A.V_order (left_ne_zero_of_mul h)
@[simp] lemma Z_diag (i : D) : A.Z i i = A.d i := by rw [Z,diagonal_mul,A.H_diag,mul_one]
@[simp] lemma Y_diag (i : D) : A.Y i i = (A.d i)⁻¹ := by rw [Y,mul_diagonal,A.V_diag,one_mul]

end Line

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
Assemble the triangular factors in the same order within each sign.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
structure Side (A : Line D) where
  neg : D → Bool
  ord : ∀ {i j}, A.lt i j → neg i = false → neg j = true → False

namespace Side
variable {A : Line D} (s : Side A) {i j k : D}

def keep (M N : Matrix D D ℝ) : Matrix D D ℝ :=
  Matrix.of fun i j => if s.neg i = s.neg j then
    if s.neg i then M i j else N i j else 0
def cut (M : Matrix D D ℝ) : Matrix D D ℝ :=
  Matrix.of fun i j => if s.neg i = s.neg j then 0 else M i j
def cross (M N : Matrix D D ℝ) : Matrix D D ℝ :=
  Matrix.of fun i j => if s.neg i = s.neg j then 0 else
    if s.neg i then M i j else N i j

variable {M N M' N' : Matrix D D ℝ}
lemma left_zero (h : A.Rising M) (a : s.neg i = false) (b : s.neg j = true) : M i j = 0 := by
  by_contra hn
  rcases h _ _ hn with rfl|l
  · simp [a] at b
  · exact s.ord l a b
lemma right_zero (h : A.rev.Rising N) (a : s.neg i = true) (b : s.neg j = false) : N i j = 0 := by
  by_contra hn
  rcases h _ _ hn with rfl|l
  · simp [a] at b
  · exact s.ord (A.rev_lt.mp l) b a

variable [Fintype D]
lemma keep_mul (h' : A.Rising M') (l' : A.rev.Rising N') :
    s.keep M N * s.keep M' N' = s.keep (M*M') (N*N') := by
  ext i j
  rw [Matrix.mul_apply]
  conv_rhs => rw [keep,of_apply,Matrix.mul_apply,Matrix.mul_apply]
  cases a : s.neg i <;> cases b : s.neg j <;> simp only [ite_true,ite_false,
    Bool.false_eq_true,Bool.true_eq_false]
  · refine sum_congr rfl fun k _ => ?_
    cases c : s.neg k
    · simp [keep,a,b,c]
    · simp [keep,a,b,c,s.right_zero l' c b]
  · refine sum_eq_zero fun k _ => ?_
    cases c : s.neg k <;> simp [keep,a,b,c]
  · refine sum_eq_zero fun k _ => ?_
    cases c : s.neg k <;> simp [keep,a,b,c]
  · refine sum_congr rfl fun k _ => ?_
    cases c : s.neg k
    · simp [keep,a,b,c,s.left_zero h' c b]
    · simp [keep,a,b,c]

lemma down_mul (h : A.Rising M) (l : A.rev.Rising N) :
    s.keep N M * s.keep N' M' = s.keep (N*N') (M*M') := by
  ext i j
  rw [Matrix.mul_apply]
  conv_rhs => rw [keep,of_apply,Matrix.mul_apply,Matrix.mul_apply]
  cases a : s.neg i <;> cases b : s.neg j <;> simp only [ite_true,ite_false,
    Bool.false_eq_true,Bool.true_eq_false]
  · refine sum_congr rfl fun k _ => ?_
    cases c : s.neg k
    · simp [keep,a,b,c]
    · simp [keep,a,b,c,s.left_zero h a c]
  · refine sum_eq_zero fun k _ => ?_
    cases c : s.neg k <;> simp [keep,a,b,c]
  · refine sum_eq_zero fun k _ => ?_
    cases c : s.neg k <;> simp [keep,a,b,c]
  · refine sum_congr rfl fun k _ => ?_
    cases c : s.neg k
    · simp [keep,a,b,c,s.right_zero l a c]
    · simp [keep,a,b,c]

end Side

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
Identities on the two signed blocks of the upper and lower square roots.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
namespace Side
variable {A : Line D} (s : Side A) {i j k : D}
variable [Fintype D]

def R := s.keep A.Z A.rev.Z
def L := s.keep A.rev.Z A.Z
def U := s.keep A.Y A.rev.Y
def J := s.keep A.rev.Y A.Y
def W := s.cross A.Z A.rev.Z
def G := s.keep A.form A.form
def O := s.cut A.form

omit [Fintype D] in
lemma keep_one : s.keep 1 1 = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [keep]
  · simp [keep,one_apply_ne h]

omit [Fintype D] in
lemma trans_keep (M N : Matrix D D ℝ) : (s.keep M N)ᵀ = s.keep Mᵀ Nᵀ := by
  ext i j
  by_cases h : s.neg i = s.neg j
  · simp [keep,h]
  · simp [keep,h,Ne.symm h]

lemma UR : s.U * s.R = 1 := by
  rw [U,R,s.keep_mul A.Z_rising A.rev.Z_rising,A.YZ,A.rev.YZ,s.keep_one]
lemma RU : s.R * s.U = 1 := mul_eq_one_comm.mp s.UR
lemma LJ : s.L * s.J = 1 := by
  rw [L,J,s.down_mul A.Z_rising A.rev.Z_rising,A.ZY,A.rev.ZY,s.keep_one]
lemma JL : s.J * s.L = 1 := mul_eq_one_comm.mp s.LJ
lemma RtR : s.Rᵀ * s.R = s.G := by
  rw [R,trans_keep,s.keep_mul A.Z_rising A.rev.Z_rising,A.ZtZ,A.ZtZ',G]

lemma G_add_O : s.G + s.O = A.form := by
  ext i j
  by_cases h : s.neg i = s.neg j <;> simp [G,O,keep,cut,h]
lemma O_symm : s.Oᵀ = s.O := by
  have h : s.Gᵀ = s.G := by rw [G,trans_keep,A.form_symm]
  rw [eq_sub_of_add_eq' s.G_add_O,transpose_sub,h,A.form_symm]

end Side

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
Opposite signs contribute exactly the off-diagonal part of the common form.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
namespace Side
variable {A : Line D} (s : Side A) {i j k : D}
variable [Fintype D]

lemma RtW : s.Rᵀ * s.W = s.O := by
  ext i j
  rw [Matrix.mul_apply,O,cut,of_apply]
  by_cases h : s.neg i = s.neg j
  · rw [ite_eq_left h]
    refine sum_eq_zero fun k _ => ?_
    by_cases l : s.neg k = s.neg j <;> simp [R,W,keep,cross,h,l]
  rw [ite_eq_right h]
  cases a : s.neg i
  · have b : s.neg j = true := by simp [a] at h; exact h
    rw [← A.ZtZ',Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    cases c : s.neg k
    · simp [R,W,keep,cross,c,a,b]
    · simp [R,W,keep,cross,c,a,b,s.right_zero A.rev.Z_rising c a]
  · have b : s.neg j = false := by simp [a] at h; exact h
    rw [← A.ZtZ,Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    cases c : s.neg k
    · simp [R,W,keep,cross,c,a,b,s.left_zero A.Z_rising c a]
    · simp [R,W,keep,cross,c,a,b]

lemma WtR : s.Wᵀ * s.R = s.O := by
  rw [← transpose_transpose s.R,← transpose_mul,s.RtW,s.O_symm]

lemma norm_blocks : s.Lᵀ * s.L + s.Wᵀ * s.W = s.G := by
  ext i j
  rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply,← sum_add_distrib,G,keep,of_apply]
  by_cases h : s.neg i = s.neg j
  · simp only [h,ite_true,ite_self]
    cases b : s.neg j
    · rw [← A.ZtZ,Matrix.mul_apply]
      refine sum_congr rfl fun k _ => ?_
      cases c : s.neg k <;> simp [L,W,keep,cross,c,h,b]
    · rw [← A.ZtZ',Matrix.mul_apply]
      refine sum_congr rfl fun k _ => ?_
      cases c : s.neg k <;> simp [L,W,keep,cross,c,h,b]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun k _ => ?_
    cases a : s.neg i <;> cases b : s.neg j <;> cases c : s.neg k <;>
      simp [L,W,keep,cross,a,b,c] at *

end Side

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
Real node identities for the two triangular coordinates and their coupling.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
namespace Side
variable {A : Line D} (s : Side A) {i j k : D}
variable [Fintype D]

def C := -(s.W * s.U)
def T := s.L * s.U
def invT := s.R * s.J
def adj := s.T * s.C * s.invT

lemma T_inv : s.T * s.invT = 1 := by
  rw [T,invT,Matrix.mul_assoc,← Matrix.mul_assoc s.U,s.UR,Matrix.one_mul,s.LJ]
lemma inv_T : s.invT * s.T = 1 := mul_eq_one_comm.mp s.T_inv

lemma sandwich (M : Matrix D D ℝ) :
    s.Uᵀ * (s.Rᵀ * M) = M := by
  rw [← Matrix.mul_assoc,← transpose_mul,s.RU,transpose_one,Matrix.one_mul]
lemma C_eq : s.C = -(s.Uᵀ * s.O * s.U) := by rw [C,← s.RtW,s.sandwich]
lemma C_symm : s.Cᵀ = s.C := by
  rw [C_eq,transpose_neg,transpose_mul,transpose_mul,transpose_transpose,s.O_symm,Matrix.mul_assoc]

lemma isometry : s.C * s.C + s.Tᵀ * s.T = 1 := by
  calc
    _ = s.Cᵀ * s.C + s.Tᵀ * s.T := by rw [s.C_symm]
    _ = s.Uᵀ * (s.Lᵀ * s.L + s.Wᵀ * s.W) * s.U := by
      rw [C,T,transpose_neg,neg_mul_neg,transpose_mul,transpose_mul,Matrix.mul_add,Matrix.add_mul]
      simp only [Matrix.mul_assoc,add_comm]
    _ = 1 := by rw [s.norm_blocks,← s.RtR,s.sandwich,s.RU]

lemma adj_match : s.C * s.Tᵀ = s.Tᵀ * s.adj := by
  have ht : s.Tᵀ * s.T = 1 - s.C * s.C := eq_sub_of_add_eq' s.isometry
  have hm : s.C * (s.Tᵀ * s.T) = s.Tᵀ * s.T * s.C := by
    rw [ht,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_assoc]
  calc
    _ = s.C * (s.Tᵀ * s.T) * s.invT := by
      simp only [Matrix.mul_assoc,s.T_inv,Matrix.mul_one]
    _ = _ := by rw [hm,adj]; simp only [Matrix.mul_assoc]

lemma adj_symm : s.adjᵀ = s.adj := by
  have he := congrArg Matrix.transpose s.adj_match
  rw [transpose_mul,transpose_mul,transpose_transpose,s.C_symm] at he
  rw [← Matrix.mul_one s.adjᵀ,← s.T_inv,← Matrix.mul_assoc,← he]
  rfl

end Side

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
The real block matrices yield a Hermite node over the complex numbers.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
open Hermite
def cx (M : Matrix D D ℝ) : Matrix D D ℂ := M.map Complex.ofReal
@[simp] lemma cx_val (M : Matrix D D ℝ) (i j : D) : cx M i j = M i j := rfl
lemma cx_real (M : Matrix D D ℝ) : RealEntries (cx M) := fun i j => by simp
@[simp] lemma cx_one : cx (1 : Matrix D D ℝ) = 1 := by
  ext i j
  by_cases e : i = j
  · subst j
    simp
  · simp [Matrix.one_apply_ne e]
@[simp] lemma cx_tr (M : Matrix D D ℝ) : cx Mᵀ = (cx M)ᵀ := rfl
@[simp] lemma cx_neg (M : Matrix D D ℝ) : cx (-M) = -cx M := by ext; simp
@[simp] lemma cx_add (M N : Matrix D D ℝ) : cx (M+N) = cx M+cx N := by ext; simp
@[simp] lemma cx_mul [Fintype D] (M N : Matrix D D ℝ) :
    cx (M*N) = cx M*cx N := by ext; simp [Matrix.mul_apply]

namespace Side
variable {A : Line D} (s : Side A) {i j k : D}

variable [Fintype D]
def node : Node D where
  C := cx s.C
  T := cx s.T
  D := cx s.adj
  rc := cx_real _
  rt := cx_real _
  rd := cx_real _
  sc := congrArg cx s.C_symm
  sd := congrArg cx s.adj_symm
  inv := ⟨⟨cx s.T,cx s.invT,by rw [← cx_mul,s.T_inv,cx_one],
    by rw [← cx_mul,s.inv_T,cx_one]⟩,rfl⟩
  iso := by simpa only [cx_one,cx_mul,cx_tr,cx_add] using congrArg cx s.isometry
  matchD := by simpa only [cx_mul,cx_tr] using congrArg cx s.adj_match

end Side

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
Pass from the two real pivots to a normalized complex pair with arbitrary positive column scales.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
namespace Side
variable {A : Line D} (s : Side A) {i j k : D}
open Cascade Hermite
variable [Fintype D]
variable (t : D → ℝ) (μ : D → ℂ)

def tildeL (i : D) := if s.neg i then A.rev.d i else A.d i
def tildeR (i : D) := if s.neg i then A.d i else A.rev.d i
lemma tildeL_pos (i : D) : 0 < s.tildeL i := by
  unfold tildeL; split
  · exact A.rev.dp i
  · exact A.dp i
lemma tildeR_pos (i : D) : 0 < s.tildeR i := by
  unfold tildeR; split
  · exact A.dp i
  · exact A.rev.dp i

lemma L_diag (i : D) : s.L i i = s.tildeL i := by simp [L,keep,tildeL]
lemma U_diag (i : D) : s.U i i = (s.tildeR i)⁻¹ := by simp [U,keep,tildeR,apply_ite Inv.inv]
def scale := diagonal fun i => (t i : ℂ)
def unscale := diagonal fun i => ((t i : ℂ))⁻¹
variable (ht : ∀ i, 0 < t i)
include ht in
lemma scale_one : scale t * unscale t = 1 := by
  rw [scale,unscale,diagonal_mul_diagonal]
  have he : (fun i => (t i : ℂ) * (t i : ℂ)⁻¹) = fun _ => 1 := funext fun i =>
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ht i).ne')
  rw [he,diagonal_one]

def pair (ht : ∀ i, 0 < t i) : BasisPair D where
  node := s.node
  L := cx s.L * scale t
  U := unscale t * cx s.U
  R := cx s.R * scale t
  μ := μ
  ℓ i := s.tildeL i * t i
  u i := (t i)⁻¹ * (s.tildeR i)⁻¹
  lp i := mul_pos (s.tildeL_pos i) (ht i)
  up i := mul_pos (inv_pos.mpr (ht i)) (inv_pos.mpr (s.tildeR_pos i))
  ld i := by rw [scale,mul_diagonal,cx_val,s.L_diag,Complex.ofReal_mul]
  ud i := by rw [unscale,diagonal_mul,cx_val,s.U_diag,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_inv]
  factor := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (scale t),scale_one t ht,Matrix.one_mul,← cx_mul]
    rfl
  cancel := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (cx s.U),← cx_mul,s.UR,cx_one,Matrix.one_mul]
    exact mul_eq_one_comm.mp (scale_one t ht)

end Side

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
Support and triangular order of the normalized factors.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
namespace Side
variable {A : Line D} (s : Side A) {i j k : D}
open Cascade Hermite OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal
variable {K X : Type} [Field K] {env : Env X} (P : Mux K env Unit D 1) (m : D → Bool)

structure Compatible : Prop where
  same : ∀ i j, A.same i j → (group P m).together i j
  neg : ∀ i j, A.lt i j → s.neg i = true → s.neg j = true → (P.base i).lo < (P.base j).lo
  pos : ∀ i j, A.lt i j → s.neg i = false → s.neg j = false → (P.base j).lo < (P.base i).lo

variable {P m s} (h : s.Compatible P m)
include h
variable {M N : Matrix D D ℝ}
lemma Compatible.keep (l : A.Local M) (r : A.Local N) :
    (group P m).Block (cx (s.keep M N)) := by
  intro i j he
  have hn : ¬ A.same i j := fun a => he (h.same i j a)
  simp [Side.keep,not_imp_comm.mp (l i j) hn,not_imp_comm.mp (r i j) hn]

lemma Compatible.cross (l : A.Local M) (r : A.Local N) :
    (group P m).Sparse (cx (s.cross M N)) := by
  intro i j he
  by_cases e : i = j
  · subst j; simp [Side.cross]
  have hn : ¬ A.same i j := fun a => he ((h.same i j a).resolve_left e)
  simp [Side.cross,not_imp_comm.mp (l i j) hn,not_imp_comm.mp (r i j) hn]

lemma Compatible.up (l : A.Rising M) (r : A.rev.Rising N)
    (hn : s.keep M N i j ≠ 0) : i = j ∨ (P.base i).lo < (P.base j).lo := by
  by_cases e : i = j
  · exact .inl e
  right
  have hs : s.neg i = s.neg j := by by_contra ne; exact hn (by simp [Side.keep,ne])
  cases a : s.neg j
  · have hm : N i j ≠ 0 := by simpa [Side.keep,hs,a] using hn
    exact h.pos _ _ (A.rev_lt.mp ((r i j hm).resolve_left e)) a (hs.trans a)
  · have hm : M i j ≠ 0 := by simpa [Side.keep,hs,a] using hn
    exact h.neg _ _ ((l i j hm).resolve_left e) (hs.trans a) a

lemma Compatible.down (l : A.Rising M) (r : A.rev.Rising N)
    (hn : s.keep N M i j ≠ 0) : i = j ∨ (P.base j).lo < (P.base i).lo := by
  by_cases e : i = j
  · exact .inl e
  right
  have hs : s.neg i = s.neg j := by by_contra ne; exact hn (by simp [Side.keep,ne])
  cases a : s.neg j
  · have hm : M i j ≠ 0 := by simpa [Side.keep,hs,a] using hn
    exact h.pos _ _ ((l i j hm).resolve_left e) (hs.trans a) a
  · have hm : N i j ≠ 0 := by simpa [Side.keep,hs,a] using hn
    exact h.neg _ _ (A.rev_lt.mp ((r i j hm).resolve_left e)) a (hs.trans a)

end Side

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
The signed endpoints satisfy the full alignment condition on one page.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
namespace Side
variable {A : Line D} (s : Side A) {i j k : D}
open Cascade Hermite OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal
variable {K X : Type} [Field K] {env : Env X} (P : Mux K env Unit D 1) (m : D → Bool)

variable [Fintype D] (t : D → ℝ) (μ : D → ℂ) (ht : ∀ i, 0 < t i)
lemma aligned (h : s.Compatible P m) :
    (s.pair t μ ht).Aligned P m := by
  have hz : A.Local A.Z := (A.loc_diag _).mul A.loc_H
  have hz' : A.Local A.rev.Z := (A.rev.loc_diag _).mul A.rev.loc_H
  have hy : A.Local A.Y := A.loc_V.mul (A.loc_diag _)
  have hy' : A.Local A.rev.Y := A.rev.loc_V.mul (A.rev.loc_diag _)
  have hR : (group P m).Block (cx s.R) := h.keep hz hz'
  have hL : (group P m).Block (cx s.L) := h.keep hz' hz
  have hU : (group P m).Block (cx s.U) := h.keep hy hy'
  have hJ : (group P m).Block (cx s.J) := h.keep hy' hy
  have hW : (group P m).Sparse (cx s.W) := h.cross hz hz'
  have hC : (group P m).Sparse (cx s.C) := by
    rw [C,cx_neg,cx_mul]
    exact (hW.mul hU).neg
  have hT : (group P m).Block (cx s.T) := by rw [T,cx_mul]; exact hL.mul hU
  have hD : (group P m).Sparse (cx s.adj) := by
    rw [adj,invT,cx_mul,cx_mul,cx_mul]
    exact (hT.mul_sparse hC).mul (hR.mul hJ)
  refine ⟨?_,?_,hC,hD,hT,hR.mul (Sectors.diag _),hL.mul (Sectors.diag _),
    (Sectors.diag _).mul hU⟩
  · intro i j hn
    apply h.down A.Z_rising A.rev.Z_rising
    intro he
    exact hn (by simp [pair,scale,mul_diagonal,L,he])
  · intro i j hn
    apply h.up A.Y_rising A.rev.Y_rising
    intro he
    exact hn (by simp [pair,unscale,diagonal_mul,U,he])

end Side

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
The Gaussian objective is the real part of the signed Gram form.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
namespace Side
variable {A : Line D} (s : Side A) {i j k : D}
open Cascade Hermite
variable [Fintype D]
variable (t : D → ℝ) (μ : D → ℂ)

def twist (i j : D) := decide (s.neg i = s.neg j)
def bill (x : D → ℂ) : ℂ :=
  ∑ i, ∑ j, (A.form i j : ℂ) * (OrderTriple.Noise.side (s.twist i j) (x i) * x j)
lemma bill_eq (x : D → ℂ) :
    star x ⬝ᵥ (cx s.G *ᵥ x) + x ⬝ᵥ (cx s.O *ᵥ x) = s.bill x := by
  simp only [bill,dotProduct,mulVec,Finset.mul_sum,← sum_add_distrib,Pi.star_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : s.neg i = s.neg j <;> simp [G,O,keep,cut,e,twist,OrderTriple.Noise.side] <;> ring

lemma gramG (x : D → ℂ) :
    star (cx s.R *ᵥ x) ⬝ᵥ cx s.R *ᵥ x = star x ⬝ᵥ cx s.G *ᵥ x := by
  rw [(cx_real _).mv,← s.RtR,cx_mul,← mulVec_mulVec,cx_tr,transp ((cx s.R)ᵀ),
    transpose_transpose]

lemma gramO (x : D → ℂ) :
    cx s.R *ᵥ x ⬝ᵥ s.node.C *ᵥ cx s.R *ᵥ x = -(x ⬝ᵥ cx s.O *ᵥ x) := by
  change _ ⬝ᵥ cx s.C *ᵥ _ = _
  rw [mulVec_mulVec,← cx_mul,C,neg_mul,Matrix.mul_assoc,s.UR,Matrix.mul_one,cx_neg,
    neg_mulVec,dotProduct_neg,← s.RtW,cx_mul,cx_tr,← mulVec_mulVec,transp ((cx s.R)ᵀ),
    transpose_transpose]

lemma energy_eq (ht : ∀ i, 0 < t i) (x : D → ℂ) :
    (s.pair t μ ht).energy x = (s.bill (scale t *ᵥ x)).re / 2 := by
  simp only [BasisPair.energy,pair,← mulVec_mulVec,Hermite.sq,s.gramG,s.gramO,Complex.neg_re,
    sub_neg_eq_add,← Complex.add_re,bill_eq]

end Side

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
Pair moments for sums of all angular perturbations on each coordinate.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
open Noise
lemma act_add (b : Bool) (x y : ℂ) : side b (x+y) = side b x + side b y := by
  cases b <;> simp [side]
lemma act_mul (b : Bool) (x y : ℂ) : side b (x*y) = side b x * side b y := by
  cases b <;> simp [side,star_mul']
lemma act_sum {ι : Type} [Fintype ι] (b : Bool) (x : ι → ℂ) :
    side b (∑ i, x i) = ∑ i, side b (x i) := by cases b <;> simp [side,star_sum]

variable {E : Type} [Fintype E] [d : DecidableEq E]

lemma first_moment (i : E) (b : Bool) :
    (𝔼 z : E → Fin 4, side b (unit (z i))) = 0 := by
  have hd : d = fun i j => Classical.propDecidable (i = j) := Subsingleton.elim _ _
  subst d
  exact (avg_at i (fun a => side b (unit a))).trans (unit_side b)
lemma pair_moment (i j : E) (b : Bool) :
    (𝔼 z : E → Fin 4, side b (unit (z i)) * unit (z j)) =
      if i = j then if b then 1 else 0 else 0 := by
  have hd : d = fun i j => Classical.propDecidable (i = j) := Subsingleton.elim _ _
  subst d
  cases b
  · simpa [side_false] using unit_cov i j false false
  · simpa [side_false] using unit_cov i j true false

variable (I : D → Type) [∀ i, Fintype (I i)]
def jitter (a : D → ℂ) (z : (Σ i, I i) → Fin 4) (i : D) :=
  ∑ k : I i, a i * unit (z ⟨i,k⟩)

variable [Fintype D]
lemma jitter_zero (a : D → ℂ) (i : D) (b : Bool) :
    (𝔼 z, side b (jitter I a z i)) = 0 := by
  simp only [jitter,act_sum,act_mul,expect_sum_comm,← mul_expect,first_moment,mul_zero,sum_const_zero]

lemma jitter_pair (a : D → ℂ) (i j : D) (b : Bool) :
    (𝔼 z, side b (jitter I a z i) * jitter I a z j) =
      if i = j then if b then (Fintype.card (I i) : ℂ) * (star (a i) * a i) else 0 else 0 := by
  simp only [jitter,act_sum,act_mul,sum_mul,mul_sum]
  simp only [mul_mul_mul_comm (side b (a i)) _ (a j)]
  simp only [expect_sum_comm,← mul_expect,pair_moment]
  by_cases e : i = j
  · subst j
    cases b <;> simp [side]
  · have hs (k : I i) (l : I j) : (⟨i,k⟩ : Σ d, I d) ≠ ⟨j,l⟩ :=
      fun h => e (congrArg Sigma.fst h)
    simp [hs,e]

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
The noise-free charge of a coherent vector and the exact diagonal correction from independent letters.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
namespace Side
variable {A : Line D} (s : Side A) {i j k : D}

open Noise
def Coherent (x : D → ℂ) := ∀ i j, A.same i j →
  x j = if s.neg i = s.neg j then x i else star (x i)

variable [Fintype D] {x : D → ℂ}

lemma pure (h : s.Coherent x) : (s.bill x).re = ∑ i, A.w i * ‖x i‖ ^ 2 := by
  rw [bill,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  have hw : (∑ j, A.form i j) = A.w i := by simpa [mulVec,dotProduct] using congrFun A.form_one i
  rw [← hw,sum_mul,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hn : A.form i j = 0
  · simp [hn]
  have e : side (s.twist i j) (x i) * x j = x i * star (x i) := by
    rw [h _ _ (A.loc_form _ _ hn)]
    by_cases l : s.neg i = s.neg j <;> simp [twist,side,l,mul_comm]
  rw [e,Complex.star_def,Complex.mul_conj,Complex.re_ofReal_mul,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

variable (I : D → Type) [∀ i, Fintype (I i)] (a : D → ℂ)

lemma charged (x : D → ℂ) (i j : D) :
    (𝔼 z, side (s.twist i j) (x i + jitter I a z i) * (x j + jitter I a z j)) =
    side (s.twist i j) (x i) * x j +
      if i = j then (Fintype.card (I i) : ℂ) * (star (a i) * a i) else 0 := by
  have hz : (𝔼 z, jitter I a z j) = 0 := jitter_zero I a j false
  simp only [act_add,add_mul,mul_add,expect_add_distrib,Fintype.expect_const,
    ← mul_expect,← expect_mul,jitter_pair,jitter_zero,hz,mul_zero,zero_mul,add_zero,zero_add]
  by_cases e : i = j
  · subst j; simp [twist]
  · simp [e]

lemma bill_average (x : D → ℂ) :
    (𝔼 z, s.bill (x + jitter I a z)) = s.bill x +
      ∑ i, (A.form i i : ℂ) * (Fintype.card (I i) * (star (a i) * a i)) := by
  simp only [bill,Pi.add_apply,expect_sum_comm,← mul_expect,charged]
  simp only [mul_add,
    sum_add_distrib,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]

lemma total_average (h : s.Coherent x) :
    (𝔼 z, (s.bill (x + jitter I a z)).re) =
    ∑ i, (A.w i * ‖x i‖ ^ 2 + A.form i i * (Fintype.card (I i) * ‖a i‖ ^ 2)) := by
  rw [← OrderTriple.Noise.avg_re,bill_average,Complex.add_re,s.pure h,Complex.re_sum,sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm (star (a i)),Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.re_ofReal_mul,← Complex.ofReal_natCast,Complex.re_ofReal_mul,Complex.ofReal_re]

end Side

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
A formula for the price of any coherent collection of windows.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
namespace Side
variable {A : Line D} (s : Side A) {i j k : D}
open Cascade Hermite OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal
variable {K X : Type} [Field K] {env : Env X} (P : Mux K env Unit D 1) (m : D → Bool)
open BasisPair Noise
open OAI.NumberTheory.Beal.Sensor
variable (η : D → ℝ) (τ : K →+* ℂ)
variable [Fintype D] (t : D → ℝ) (μ : D → ℂ)

def signal (x : X) (i : D) := (t i : ℂ) * (τ ((P.win i).x x) - μ i)
def letters (i : D) := (t i : ℂ) * amplitude P m τ η i
lemma input_eq (ht : ∀ i, 0 < t i) (x : X) (z : Toss P) :
    scale t *ᵥ (s.pair t μ ht).input P m η τ x z =
    signal P τ t μ x + jitter P.Piece (letters P m η τ t) z := by
  funext i
  simp only [scale,mulVec_diagonal,input,perturb,pair,Pi.add_apply,signal,jitter,
    letters,mul_sub,mul_add,Finset.mul_sum,mul_assoc]
  ring

variable [Fintype X]
def rms2 (i : D) := 𝔼 x, ‖τ ((P.win i).x x) - μ i‖^2
def charge (i : D) :=
  (A.w i * (t i ^ 2 * rms2 P τ μ i) + A.form i i *
    (Fintype.card (P.Piece i) * (t i ^ 2 * ‖amplitude P m τ η i‖ ^ 2)))/2

omit [Fintype D] [Fintype X] in
lemma unify {Z : Type} {a : Fintype Z} {f : Z → ℝ} {u : ℝ}
    (he : (letI := a; 𝔼 z, f z) = u) (b : Fintype Z) : (letI := b; 𝔼 z, f z) = u := by
  cases Subsingleton.elim a b
  exact he

variable [Nonempty X]
lemma price_eq (ht : ∀ i, 0 < t i) (hs : ∀ x, s.Coherent (signal P τ t μ x)) :
    (s.pair t μ ht).price P m η τ = ∑ i, charge (A:=A) P m η τ t μ i := by
  have ha (x : X) := s.total_average P.Piece (letters P m η τ t) (hs x)
  have hb (x : X) := unify (ha x) (inferInstance : Fintype (Toss P))
  simp only [price,energy_eq,input_eq,div_eq_mul_inv,← expect_mul,
    hb,expect_sum_comm,expect_add_distrib,Fintype.expect_const,
    ← mul_expect]
  simp only [charge,rms2,signal,letters,norm_mul,Complex.norm_real,mul_pow,Real.norm_eq_abs,
    sq_abs,← mul_expect,div_eq_mul_inv,← sum_mul]

end Side

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
Primitive single endpoint cost and the identity of the two weighted logarithmic pivots.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
namespace Side
variable {A : Line D} (s : Side A) {i j k : D}

open Hermite
def p (i : D) := if s.neg i then - A.a i else A.b i
def q (i : D) := if s.neg i then - A.b i else A.a i
lemma width (i : D) : s.p i - s.q i = A.w i := by
  cases h : s.neg i <;> simp [p,q,Line.w,h]; ring

variable [Fintype D]
lemma log_d (i : D) : log (A.d i) = log (A.F i)/2 := by
  rw [Line.d,Real.log_sqrt (A.F_pos i).le]
lemma weighted_log (i : D) :
    s.p i * log (s.tildeL i) - s.q i * log (s.tildeR i) =
      (A.b i * log (A.F i) - A.a i * log (A.rev.F i))/2 := by
  cases h : s.neg i <;> simp only [p,q,tildeL,tildeR,h,ite_true,ite_false,
    Bool.false_eq_true,log_d] <;> ring

def endpoint (i : D) := (Energy.F (s.p i) - Energy.F (s.q i) +
  (-eulerMascheroniConstant) * A.w i -
  (A.b i * log (A.F i) - A.a i * log (A.rev.F i))) / 2

lemma endpoint_eq (i : D) : s.endpoint i =
    (s.p i * log (s.p i) - s.q i * log (s.q i) +
      (-eulerMascheroniConstant) * (s.p i - s.q i))/2 -
      (s.p i * log (s.tildeL i) - s.q i * log (s.tildeR i)) := by
  rw [s.width,s.weighted_log]
  unfold endpoint Energy.F
  ring

end Side

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
Normalize the diagonal charge by the channel mass and the signal scale.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
namespace Side
variable {A : Line D} (s : Side A) {i j k : D}
open Cascade Hermite OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal
variable {K X : Type} [Field K] {env : Env X} (P : Mux K env Unit D 1) (m : D → Bool)
open BasisPair Noise
open OAI.NumberTheory.Beal.Sensor
variable (η : D → ℝ) (τ : K →+* ℂ)
variable [Fintype D] (t : D → ℝ) (μ : D → ℂ)

open OAI.NumberTheory.Beal.PowerPrice
variable (r : Factor) (c Z : D → ℝ)
structure Calibrated : Prop where
  cpos : ∀ i, 0 < c i
  ppos : ∀ i, 0 < s.p i
  weight : ∀ i, P.weight i = c i * s.p i
  ratio : ∀ i, s.q i = r.val * s.p i

def shrink (i : D) := √(c i) / Z i

omit [Fintype D] in
lemma shrink_pos (hc : ∀ i, 0 < c i) (hz : ∀ i, 0 < Z i) (i : D) :
    0 < shrink c Z i := div_pos (sqrt_pos.mpr (hc i)) (hz i)

def dues (i : D) := (if m i then η i else 0) + log ‖τ (P.win i).d‖

omit [Fintype D] in
lemma logarithms {p d l u c z r : ℝ} (hp : 0 < p) (hl : 0 < l) (hu : 0 < u)
    (hc : 0 < c) (hz : 0 < z) (hr : 0 < r) :
    (1-r)*(c*p*(baseRate 0 - d - log ((l * (√c / z)) / √(c*p)))) -
      r*(c*p)*log (((√c / z)⁻¹ * u⁻¹) * (√r * (l * (√c / z)))) =
    c * (((p * log p - r*p * log (r*p) + (-eulerMascheroniConstant)*(p-r*p))/2 -
      (p * log l - r*p * log u)) + (p-r*p) * (log z - d)) := by
  simp (disch := positivity) only [log_mul,log_div,log_inv,log_sqrt,baseRate]
  ring

lemma step_eq (h : s.Calibrated P r c) (hz : ∀ i, 0 < Z i) (i : D) :
    (s.pair (shrink c Z) μ (shrink_pos c Z h.cpos hz)).stepFee P m r η τ i =
    c i * (s.endpoint i + A.w i * (log (Z i) - dues P m η τ i)) := by
  rw [stepFee,firstFee,BasisPair.first,BasisPair.step,h.weight,endpoint_eq,← s.width i,h.ratio]
  simp only [pair,shrink,dues]
  convert logarithms (d:=dues P m η τ i) (h.ppos i) (s.tildeL_pos i) (s.tildeR_pos i)
    (h.cpos i) (hz i) r.property using 1
  unfold dues
  ring
  rfl

end Side

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
Expand the weighted product of pivots into a sum over increasing pairs.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
namespace Line
variable (A : Line D) {i j k : D}
variable [Fintype D]

def Flat (c : D → ℝ) := ∀ i j, A.same i j → c i = c j

lemma log_F (i : D) :
    log (A.F i) = log (A.w i) +
      (∑ j with A.lt j i, log (A.ratio i j)) - ∑ j with A.lt i j, log (A.ratio i j) := by
  rw [F,log_div (A.α_pos i).ne' (A.back_pos i).ne',α,
    log_mul (A.wp i).ne' (A.front_pos i).ne',front,back,log_prod,log_prod]
  · intro j hj
    have l := (mem_filter.mp hj).2
    exact (A.ratio_pos l.1 (A.lt_ne l)).ne'
  · intro j hj
    have l := (mem_filter.mp hj).2
    exact (A.ratio_pos (A.eqv.symm l.1) (A.lt_ne l).symm).ne'

def pairGain (i j : D) :=
  A.b j * log (A.ratio j i) - A.b i * log (A.ratio i j)

def lead (c : D → ℝ) := ∑ i, c i * A.b i * log (A.F i)
lemma lead_eq {c : D → ℝ} (hc : A.Flat c) : A.lead c =
    (∑ i, c i * A.b i * log (A.w i)) +
    ∑ i, ∑ j with A.lt i j, c i * A.pairGain i j := by
  simp only [lead,log_F,mul_sub,mul_add,mul_sum,sum_sub_distrib,sum_add_distrib]
  have he : ∑ i, ∑ j with A.lt j i, c i * A.b i * log (A.ratio i j) =
      ∑ i, ∑ j with A.lt i j, c i * A.b j * log (A.ratio j i) := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split
    next h => rw [hc _ _ h.1]
    rfl
  rw [he,add_sub_assoc,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold pairGain
  ring

end Line

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
Combine a pair of forward and reversed pivots into the four-endpoint kernel.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
namespace Line
variable (A : Line D) {i j k : D}

def kernel (i j : D) :=
  Energy.F (A.b j - A.a i) - Energy.F (A.b j - A.b i) -
  Energy.F (A.a j - A.a i) + Energy.F (A.a j - A.b i)

lemma pair_kernel (h : A.lt i j) : A.pairGain i j + A.rev.pairGain j i = A.kernel i j := by
  have h₁ := A.pos i
  have h₂ := A.gap h
  have h₃ := A.pos j
  have ha : A.ratio i j = (A.a j - A.b i) / (A.b j - A.b i) := by
    rw [ratio,← neg_sub (A.a j),← neg_sub (A.b j),neg_div_neg_eq]
  have hb : A.rev.ratio i j = (A.b j - A.a i) / (A.a j - A.a i) := by
    simp only [ratio,rev,neg_sub_neg]
  have hc : A.rev.ratio j i = (A.a j - A.b i) / (A.a j - A.a i) := by
    simp only [ratio,rev,neg_sub_neg]
    rw [← neg_sub (A.a j),← neg_sub (A.a j),neg_div_neg_eq]
  rw [pairGain,pairGain,ha,hb,hc,ratio]
  simp (disch := linarith) only [kernel,Energy.F,log_div,rev]
  ring

variable [Fintype D] {c : D → ℝ}
lemma paired_lead (hc : A.Flat c) : A.lead c + A.rev.lead c =
    (∑ i, c i * Energy.F (A.w i)) +
    ∑ i, ∑ j with A.lt i j, c i * A.kernel i j := by
  rw [A.lead_eq hc,A.rev.lead_eq hc,add_add_add_comm]
  congr 1
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [rev_w,Energy.F,show A.rev.b i = -A.a i from rfl,w]
    ring
  · have he : ∑ i, ∑ j with A.rev.lt i j, c i * A.rev.pairGain i j =
        ∑ i, ∑ j with A.lt i j, c i * A.rev.pairGain j i := by
      simp only [sum_filter,rev_lt]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      split
      next h => rw [hc _ _ h.1]
      rfl
    rw [he,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_add,A.pair_kernel (mem_filter.mp hj).2]

end Line

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
Collapse both sums of logarithmic pivots, allowing distinct weights on different components.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
namespace Side
variable {A : Line D} (s : Side A) {i j k : D}

def single (i : D) := (Energy.F (s.p i) - Energy.F (s.q i) +
  (-eulerMascheroniConstant) * A.w i - Energy.F (A.w i))/2

variable [Fintype D] (c : D → ℝ)
def premium := (∑ i, c i * s.single i) -
  (∑ i, ∑ j with A.lt i j, c i * A.kernel i j)/2

lemma premium_eq (hc : A.Flat c) :
    ∑ i, c i * s.endpoint i = s.premium c := by
  have ht : ∑ i, c i * s.endpoint i =
      (∑ i, c i * s.single i) + ((∑ i, c i * Energy.F (A.w i)) -
        (A.lead c + A.rev.lead c))/2 := by
    simp only [Line.lead,← sum_add_distrib,← sum_sub_distrib,sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [endpoint,single,show A.rev.b i = -A.a i from rfl]
    ring
  rw [ht,A.paired_lead hc,premium]
  ring

lemma form_nonneg (i : D) : 0 ≤ A.form i i := by
  rw [← A.ZtZ,Matrix.mul_apply]
  exact sum_nonneg fun j _ => mul_self_nonneg _

end Side

end OrderTriple.Pivots
end

/-
SPDX-License-Identifier: Apache-2.0
Exact price of a separated family, with no dimension-dependent loss hidden in the signal term.
-/
noncomputable section
namespace OrderTriple.Pivots
open Matrix Finset Real
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type}
namespace Side
variable {A : Line D} (s : Side A) {i j k : D}
open Cascade Hermite OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal
variable {K X : Type} [Field K] {env : Env X} (P : Mux K env Unit D 1) (m : D → Bool)
open BasisPair Noise
open OAI.NumberTheory.Beal.Sensor
variable (η : D → ℝ) (τ : K →+* ℂ)
variable [Fintype D] (t : D → ℝ) (μ : D → ℂ)

variable [Fintype X] [Nonempty X] (r : Factor) (c Z : D → ℝ)

def extras (i : D) := A.w i * (log (Z i) - dues P m η τ i) +
    (A.w i * rms2 P τ μ i + A.form i i * (Fintype.card (P.Piece i) *
      ‖amplitude P m τ η i‖ ^ 2)) / (2 * Z i ^ 2)

def fare := s.premium c + ∑ i, c i * extras (A:=A) P m η τ μ Z i
structure Admissible : Prop where
  order : s.Compatible P m
  cal : s.Calibrated P r c
  flat : A.Flat c
  pos : ∀ i, 0 < Z i
  coherent : ∀ x, s.Coherent (signal P τ (shrink c Z) μ x)

variable {s P m τ μ r c Z}
def Admissible.basis (h : s.Admissible P m τ μ r c Z) :=
  s.pair (shrink c Z) μ (shrink_pos c Z h.cal.cpos h.pos)
variable (h : s.Admissible P m τ μ r c Z)
include h
omit [Fintype X] [Nonempty X] in
lemma Admissible.aligned : h.basis.Aligned P m := s.aligned P m _ _ _ h.order

lemma Admissible.exact :
    h.basis.charge P m r η τ = s.fare P m η τ μ c Z := by
  rw [basis,BasisPair.charge,s.price_eq _ _ _ _ _ _ _ h.coherent,fare,← s.premium_eq c h.flat,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [s.step_eq P m η τ μ r c Z h.cal h.pos,Side.charge,extras,shrink,div_pow,
    sq_sqrt (h.cal.cpos i).le]
  ring

end Side

end OrderTriple.Pivots
end
