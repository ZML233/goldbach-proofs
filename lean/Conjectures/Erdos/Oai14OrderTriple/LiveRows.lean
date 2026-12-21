import Conjectures.Erdos.Oai14OrderTriple.Ledger
import Mathlib.LinearAlgebra.Matrix.Block

/-
SPDX-License-Identifier: Apache-2.0
Trim a matrix to a level, keeping identity rows in the complement.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
def trim (b : I → ℕ) (l : ℕ) (M : Matrix I J K) (e : I ≃ J) : Matrix I I K :=
  of fun i j => if l < b i then M i (e j) else (1 : Matrix I I K) i j

omit [Fintype I] [Fintype J] [DecidableEq J] in
lemma trim_apply (b : I → ℕ) (l : ℕ) (M : Matrix I J K) (e : I ≃ J) (i j : I) :
    trim b l M e i j = if l < b i then M i (e j) else (1 : Matrix I I K) i j := rfl

omit [Fintype I] in
lemma trim_one (b : I → ℕ) (l : ℕ) :
    trim b l (1 : Matrix I I K) (Equiv.refl I) = 1 := by
  ext i j; rw [trim_apply]; split <;> rfl

omit [DecidableEq U] [Fintype U] in
lemma trim_mul (b : I → ℕ) (q : J → ℕ) (l : ℕ) (M : Matrix I J K) (N : Matrix J U K)
    (e : I ≃ J) (d : J ≃ U) (he : ∀ i, b i = q (e i))
    (h : ∀ i j, M i j ≠ 0 → b i ≤ q j) :
    trim b l (M*N) (e.trans d) = trim b l M e * (trim q l N d).submatrix e e := by
  ext i k
  rw [Matrix.mul_apply,trim_apply]
  by_cases hi : l < b i
  · rw [ite_eq_left hi,Matrix.mul_apply,← Equiv.sum_comp e (fun j => M i j * N j _)]
    refine sum_congr rfl fun j _ => ?_
    rw [trim_apply,ite_eq_left hi,submatrix_apply,trim_apply]
    by_cases hz : M i (e j) = 0
    · rw [hz,zero_mul,zero_mul]
    rw [ite_eq_left (hi.trans_le (h _ _ hz))]; rfl
  rw [ite_eq_right hi,sum_eq_single i]
  · rw [trim_apply,ite_eq_right hi,one_apply_eq,one_mul,submatrix_apply,trim_apply,
      ite_eq_right (by rwa [← he])]
    rw [Matrix.one_apply,Matrix.one_apply]; simp only [e.injective.eq_iff]
  · intro j _ hj
    rw [trim_apply,ite_eq_right hi,one_apply_ne hj.symm,zero_mul]
  simp

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Composition of filtered rectangular matrices.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
def compose (P : Passage K b q) (S : Passage K q r) : Passage K b r where
  via := P.via*S.via
  rev := S.rev*P.rev
  right := by rw [← Matrix.mul_assoc,Matrix.mul_assoc P.via,S.right,Matrix.mul_one,P.right]
  left := by rw [← Matrix.mul_assoc,Matrix.mul_assoc S.rev,P.left,Matrix.mul_one,S.left]
  support i k h := by
    rw [Matrix.mul_apply] at h
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero h
    exact (P.support i j (left_ne_zero_of_mul hj)).trans (S.support j k (right_ne_zero_of_mul hj))
  reverse k i h := by
    rw [Matrix.mul_apply] at h
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero h
    exact (S.reverse k j (left_ne_zero_of_mul hj)).trans (P.reverse j i (right_ne_zero_of_mul hj))

lemma trim_ne (P : Passage K b q) (l : ℕ) (e : I ≃ J) (he : ∀ i, b i = q (e i)) :
    (trim b l P.via e).det ≠ 0 := by
  have h := congrArg Matrix.det (trim_mul b q l P.via P.rev e e.symm he P.support)
  rw [P.right,Equiv.self_trans_symm,trim_one,Matrix.det_one,Matrix.det_mul] at h
  exact left_ne_zero_of_mul (h.symm.trans_ne one_ne_zero)

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Determinant of the full trimmed matrix and the restricted determinant.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
def restrict (e : I ≃ J) (he : ∀ i, b i = q (e i)) (l : ℕ) : Belt b l ≃ Belt q l :=
  e.subtypeEquiv (fun i => by rw [he])

omit [Fintype J] [DecidableEq J] in
lemma trim_det (l : ℕ) (M : Matrix I J K) (e : I ≃ J) (he : ∀ i, b i = q (e i)) :
    (trim b l M e).det = (cutMatrix M (restrict e he l)).det := by
  rw [twoBlockTriangular_det _ (fun i => l < b i)]
  · have hh : (trim b l M e).toSquareBlockProp (fun i => ¬ l < b i) = 1 := by
      ext i j
      change trim b l M e i.val j.val = _
      rw [trim_apply,ite_eq_right i.property,Matrix.one_apply,Matrix.one_apply]
      simp only [Subtype.val_injective.eq_iff]
    rw [hh,det_one,mul_one]
    congr 1
    ext i j
    change trim b l M e i.val j.val = M i.val (e j.val)
    rw [trim_apply,ite_eq_left i.property]
  intro i hi j hj
  rw [trim_apply,ite_eq_right hi,Matrix.one_apply_ne]
  exact fun e => hi (e.symm ▸ hj)

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Multiplication, products and signs for averaged log determinants.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
@[simp] lemma unit_log : atInfinity (1:K) = 0 := by simp [atInfinity]

lemma times_log {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    atInfinity (a*b) = atInfinity a + atInfinity b := by
  rw [atInfinity,atInfinity,atInfinity,← expect_add_distrib]
  congr 1
  funext σ
  rw [map_mul,norm_mul,log_mul (norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr ha))
      (norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr hb))]

omit [Fintype I] [DecidableEq I] in
lemma prod_log (s : Finset I) (f : I → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    atInfinity (∏ i ∈ s, f i) = ∑ i ∈ s, atInfinity (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h : ∀ j ∈ s, f j ≠ 0 := fun j hj => hf _ (mem_insert_of_mem hj)
    rw [prod_insert hi,sum_insert hi,times_log (hf _ (mem_insert_self ..))
      (prod_ne_zero_iff.mpr h),ih h]

lemma perm_log (M : Matrix I I K) (e : Equiv.Perm I) :
    atInfinity (M.submatrix id e).det = atInfinity M.det := by
  rw [Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h|h <;> simp [h,atInfinity]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
A filtration isomorphism preserving averaged volume at every level.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
structure Lift {I J : Type} (K : Type) [Field K] [NumberField K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (b : I → ℕ) (q : J → ℕ) extends Passage K b q where
  tag : I ≃ J
  aligned : ∀ i, b i = q (tag i)
  clean : ∀ l, atInfinity (trim b l via tag).det = 0

namespace Lift
variable (P : Lift K b q) (S : Lift K q r)

def trans : Lift K b r where
  toPassage := compose P.toPassage S.toPassage
  tag := P.tag.trans S.tag
  aligned i := (P.aligned i).trans (S.aligned _)
  clean l := by
    change atInfinity (trim b l (P.via*S.via) _).det = 0
    rw [trim_mul b q _ _ _ _ _ P.aligned P.support,det_mul,det_submatrix_equiv_self,
      times_log (trim_ne P.toPassage l _ P.aligned) (trim_ne S.toPassage l _ S.aligned),
      P.clean,S.clean,add_zero]

def refl (K : Type) [Field K] [NumberField K] (b : I → ℕ) : Lift K b b where
  via := 1
  rev := 1
  right := Matrix.one_mul _
  left := Matrix.one_mul _
  support i j h := le_of_eq (congrArg b (of_not_not fun hn => h (one_apply_ne hn)))
  reverse i j h := le_of_eq (congrArg b (of_not_not fun hn => h (one_apply_ne hn)))
  tag := Equiv.refl _
  aligned _ := rfl
  clean l := by rw [trim_one,det_one,unit_log]
end Lift

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Relabelling cannot change the archimedean volume.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
omit [Fintype J] [DecidableEq J] in
lemma cut_log (M : Matrix I J K) (e : I ≃ J) (he : ∀ i, b i = q (e i))
    {l : ℕ} (d : Belt b l ≃ Belt q l) :
    atInfinity (cutMatrix M d).det = atInfinity (trim b l M e).det := by
  rw [trim_det (q:=q) _ _ _ he]
  let f := restrict e he l
  have h : cutMatrix M d = (cutMatrix M f).submatrix id (d.trans f.symm) := by
    ext i j
    change M i.val (d j).val = M i.val (f (f.symm (d j))).val
    rw [f.apply_symm_apply]
  rw [h,perm_log]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Direct sums preserve the filtered volume condition.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {V : Type} [Fintype V] [DecidableEq V] {s : V → ℕ}
def Lift.pair (P : Lift K b q) (S : Lift K r s) :
    Lift K (Sum.elim b r) (Sum.elim q s) where
  via := fromBlocks P.via 0 0 S.via
  rev := fromBlocks P.rev 0 0 S.rev
  right := by rw [fromBlocks_multiply]; simp [P.right,S.right]
  left := by rw [fromBlocks_multiply]; simp [P.left,S.left]
  support i j h := by
    rcases i with i|i <;> rcases j with j|j
    · exact P.support i j h
    · exact False.elim (h rfl)
    · exact False.elim (h rfl)
    · exact S.support i j h
  reverse i j h := by
    rcases i with i|i <;> rcases j with j|j
    · exact P.reverse i j h
    · exact False.elim (h rfl)
    · exact False.elim (h rfl)
    · exact S.reverse i j h
  tag := Equiv.sumCongr P.tag S.tag
  aligned i := by cases i with
    | inl i => exact P.aligned i
    | inr i => exact S.aligned i
  clean l := by
    have he : trim (Sum.elim b r) l (fromBlocks P.via 0 0 S.via) (Equiv.sumCongr P.tag S.tag) =
        fromBlocks (trim b l P.via P.tag) 0 0 (trim r l S.via S.tag) := by
      ext i j
      cases i <;> cases j <;> simp [trim_apply,Matrix.one_apply]
    rw [he,det_fromBlocks_zero₂₁,times_log (trim_ne P.toPassage l _ P.aligned)
        (trim_ne S.toPassage l _ S.aligned),P.clean,S.clean,add_zero]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Relabel an order list by a permutation of the active indices.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
def swapBy (K : Type) [Field K] (e : I ≃ J) : Matrix I J K :=
  (1 : Matrix J J K).submatrix e id

omit [Fintype I] [Fintype J] [NumberField K] in
lemma swap_eq (e : I ≃ J) : swapBy K e = (1 : Matrix I I K).submatrix id e.symm := by
  ext i j; simp [swapBy,Matrix.one_apply,e.eq_symm_apply]

omit [NumberField K] [Fintype I] [DecidableEq U] [Fintype U] [DecidableEq I] in
lemma swap_mul (e : I ≃ J) (M : Matrix J U K) : swapBy K e * M = M.submatrix e id := by
  rw [swapBy,← submatrix_id_id M,← submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.one_mul,
    submatrix_id_id]

omit [NumberField K] [Fintype J] [DecidableEq U] [Fintype U] in
lemma mul_swap (e : I ≃ J) (M : Matrix U I K) : M * swapBy K e = M.submatrix id e.symm := by
  rw [swap_eq,← submatrix_id_id M,← submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.mul_one,
    submatrix_id_id]

def Lift.rename (K : Type) [Field K] [NumberField K] (e : I ≃ J)
    (he : ∀ i, b i = q (e i)) : Lift K b q where
  via := swapBy K e
  rev := swapBy K e.symm
  right := by rw [swap_mul,swap_eq,submatrix_submatrix]; simp
  left := by rw [swap_mul,swap_eq,submatrix_submatrix]; simp
  support i j h := by
    have h' : e i = j := of_not_not fun hn => h (one_apply_ne hn)
    exact le_of_eq ((he i).trans (congrArg q h'))
  reverse j i h := by
    have h' : e.symm j = i := of_not_not fun hn => h (one_apply_ne hn)
    exact le_of_eq ((he i).trans (congrArg q (e.symm_apply_eq.mp h').symm)).symm
  tag := e
  aligned := he
  clean l := by
    have h : trim b l (swapBy K e) e = 1 := by
      ext i j; simp [trim_apply,swapBy,Matrix.one_apply]
    rw [h,det_one,unit_log]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Determinant of a family of independent matrices.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {T : Type} [Fintype T] [DecidableEq T] {A F : T → Type}
  [∀ t, Fintype (A t)] [∀ t, DecidableEq (A t)]
  [∀ t, Fintype (F t)] [∀ t, DecidableEq (F t)]
  {c : ∀ t, A t → ℕ} {d : ∀ t, F t → ℕ}
def piece (A : T → Type) (t : T) : A t ≃ {i : Σ t, A t // i.fst = t} where
  toFun i := ⟨⟨t,i⟩,rfl⟩
  invFun i := i.property ▸ i.val.snd
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨k,i⟩,h⟩; change k = t at h; subst k; rfl

omit [NumberField K] in
lemma block_prod (M : ∀ t : T, Matrix (A t) (A t) K) :
    (blockDiagonal' M).det = ∏ t, (M t).det := by
  let _ := LinearOrder.lift' _ (Fintype.equivFin T).injective
  have h : (blockDiagonal' M).BlockTriangular Sigma.fst := by
    intro i j hij
    rw [blockDiagonal'_apply,dite_eq_right (ne_of_gt hij)]
  rw [h.det_fintype]
  refine prod_congr rfl fun t _ => ?_
  rw [← det_submatrix_equiv_self (piece A t)]
  congr 1
  ext i j
  change blockDiagonal' M ⟨t,i⟩ ⟨t,j⟩ = _
  simp

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Filtering an independent family block by block.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {T : Type} [Fintype T] [DecidableEq T] {A F : T → Type}
  [∀ t, Fintype (A t)] [∀ t, DecidableEq (A t)]
  [∀ t, Fintype (F t)] [∀ t, DecidableEq (F t)]
  {c : ∀ t, A t → ℕ} {d : ∀ t, F t → ℕ}
def whole {β : Type} (g : ∀ t, A t → β) (i : Σ t, A t) : β := g i.fst i.snd

omit [NumberField K] [Fintype T] [∀ t, Fintype (A t)] [∀ t, Fintype (F t)]
    [∀ t, DecidableEq (F t)] in
lemma block_trim (M : ∀ t, Matrix (A t) (F t) K) (e : ∀ t, A t ≃ F t) (l : ℕ) :
    trim (whole c) l (blockDiagonal' M) (Equiv.sigmaCongrRight e) =
      blockDiagonal' (fun t => trim (c t) l (M t) (e t)) := by
  ext ⟨k,i⟩ ⟨m,j⟩
  by_cases h : k = m
  · subst m
    simp [trim_apply,whole,Matrix.one_apply]
  have he : (⟨k,i⟩ : Σ t, A t) ≠ ⟨m,j⟩ := fun z => h (congrArg Sigma.fst z)
  simp [trim_apply,he,blockDiagonal'_apply',h]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Parallel application of changes of face.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {T : Type} [Fintype T] [DecidableEq T] {A F : T → Type}
  [∀ t, Fintype (A t)] [∀ t, DecidableEq (A t)]
  [∀ t, Fintype (F t)] [∀ t, DecidableEq (F t)]
  {c : ∀ t, A t → ℕ} {d : ∀ t, F t → ℕ}
def Lift.many (P : ∀ t : T, Lift K (c t) (d t)) : Lift K (whole c) (whole d) where
  via := blockDiagonal' (fun t => (P t).via)
  rev := blockDiagonal' (fun t => (P t).rev)
  right := by
    rw [← blockDiagonal'_mul]
    simp only [Passage.right]
    exact blockDiagonal'_one
  left := by
    rw [← blockDiagonal'_mul]
    simp only [Passage.left]
    exact blockDiagonal'_one
  support := by
    rintro ⟨k,i⟩ ⟨m,j⟩ h
    by_cases e : k = m
    · subst m
      apply (P k).support i j
      simpa using h
    simp [blockDiagonal'_apply',e] at h
  reverse := by
    rintro ⟨k,i⟩ ⟨m,j⟩ h
    by_cases e : k = m
    · subst m
      apply (P k).reverse i j
      simpa using h
    simp [blockDiagonal'_apply',e] at h
  tag := Equiv.sigmaCongrRight (fun t => (P t).tag)
  aligned i := (P i.fst).aligned i.snd
  clean l := by
    rw [block_trim,block_prod,prod_log]
    · exact sum_eq_zero fun t _ => (P t).clean l
    exact fun t _ => trim_ne (P t).toPassage l _ (P t).aligned

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
A level-compatible off-diagonal addition with unit determinant.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
def Lift.shear (M : Matrix I J K) (h : ∀ i j, M i j ≠ 0 → b i ≤ q j) :
    Lift K (Sum.elim b q) (Sum.elim b q) where
  via := fromBlocks 1 M 0 1
  rev := fromBlocks 1 (-M) 0 1
  right := by rw [fromBlocks_multiply]; simp
  left := by rw [fromBlocks_multiply]; simp
  support := by
    rintro (i|i) (j|j) hn
    · exact le_of_eq (congrArg b (of_not_not fun e => hn (one_apply_ne e)))
    · exact h i j hn
    · exact False.elim (hn rfl)
    exact le_of_eq (congrArg q (of_not_not fun e => hn (one_apply_ne e)))
  reverse := by
    rintro (i|i) (j|j) hn
    · exact le_of_eq (congrArg b (of_not_not fun e => hn (one_apply_ne e)))
    · apply h i j; simpa using hn
    · exact False.elim (hn rfl)
    exact le_of_eq (congrArg q (of_not_not fun e => hn (one_apply_ne e)))
  tag := Equiv.refl _
  aligned _ := rfl
  clean l := by
    let A := Matrix.of fun i j => if l < b i then M i j else 0
    have he : trim (Sum.elim b q) l (fromBlocks 1 M 0 1) (Equiv.refl _) =
        (fromBlocks 1 A 0 1 : Matrix (I ⊕ J) (I ⊕ J) K) := by
      ext i j
      cases i <;> cases j <;> simp [trim_apply,Matrix.one_apply,A]
    rw [he,det_fromBlocks_zero₂₁,det_one,det_one,one_mul,unit_log]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
A two-line exchange when the left and right orders are reversed.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {g : I → ℕ}
def Lift.flip (K : Type) [Field K] [NumberField K] (h : ∀ i, g i ≤ b i) :
    Lift K (Sum.elim g b) (Sum.elim b g) where
  via := fromBlocks 1 1 (-1) 0
  rev := fromBlocks 0 (-1) 1 1
  right := by rw [fromBlocks_multiply]; simp
  left := by rw [fromBlocks_multiply]; simp
  support := by
    rintro (i|i) (j|j) hn <;> simp [Matrix.one_apply] at hn <;> subst j
    · exact h i
    · exact le_rfl
    exact le_rfl
  reverse := by
    rintro (i|i) (j|j) hn <;> simp [Matrix.one_apply] at hn <;> subst j
    · exact le_rfl
    · exact le_rfl
    exact h i
  tag := Equiv.sumComm I I
  aligned i := by cases i <;> rfl
  clean l := by
    let A := Matrix.of fun i j => if l < g i then (1 : Matrix I I K) i j else 0
    let f := fun i => if l < b i then (-1 : K) else 1
    have he : trim (Sum.elim g b) l (fromBlocks 1 1 (-1) 0)
        (Equiv.sumComm I I) = (fromBlocks 1 A 0 (diagonal f) : Matrix (I ⊕ I) (I ⊕ I) K) := by
      ext i j
      cases i with
      | inl i => cases j <;> simp [trim_apply,Matrix.one_apply,A]
      | inr i =>
        cases j with
        | inl j => simp [trim_apply]
        | inr j =>
          by_cases hji : i = j
          · subst j; simp [trim_apply,f]
          simp [trim_apply,hji]
    rw [he,det_fromBlocks_zero₂₁,det_one,one_mul,det_diagonal,prod_log]
    · refine sum_eq_zero fun i _ => ?_
      unfold f; split <;> simp [atInfinity]
    intro i _
    unfold f; split <;> simp

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Relabel a filtration isomorphism on the two index types.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {V : Type} [Fintype V] [DecidableEq V] {s : V → ℕ}
def Lift.pull (P : Lift K b q) (e : U ≃ I) (d : V ≃ J)
    (hb : ∀ i, r i = b (e i)) (hq : ∀ j, s j = q (d j)) : Lift K r s where
  via := P.via.submatrix e d
  rev := P.rev.submatrix d e
  right := by rw [submatrix_mul_equiv,P.right,submatrix_one_equiv]
  left := by rw [submatrix_mul_equiv,P.left,submatrix_one_equiv]
  support i j h := by rw [hb,hq]; exact P.support _ _ h
  reverse i j h := by rw [hb,hq]; exact P.reverse _ _ h
  tag := (e.trans P.tag).trans d.symm
  aligned i := by simp only [hb,hq,Equiv.trans_apply,d.apply_symm_apply,P.aligned]
  clean l := by
    have he : trim r l (P.via.submatrix e d) ((e.trans P.tag).trans d.symm) =
        (trim b l P.via P.tag).submatrix e e := by
      ext i j
      simp [trim_apply,hb,Matrix.one_apply]
    rw [he,det_submatrix_equiv_self,P.clean]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Frame bounds over the ground field, under every complex embedding.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable {D E w : ℝ} {M : Matrix I J K} {N : Matrix J U K}
def Modest {I J : Type} (M : Matrix I J K) (D : ℝ) := ∀ σ : K →+* ℂ, Controls (M.map σ) D

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma Modest.mono (h : Modest M D) (hle : D ≤ E) : Modest M E :=
  fun σ => (h σ).widen hle

omit [Fintype I] [Fintype U] [DecidableEq I] [DecidableEq U] [DecidableEq J] in
lemma mapped_mul {L : Type} [Field L] (σ : K →+* L) (M : Matrix I J K) (N : Matrix J U K) :
    (M*N).map σ = M.map σ * N.map σ := by
  ext i j; exact σ.map_matrix_mul M N i j

omit [Fintype I] [Fintype U] [DecidableEq I] [DecidableEq U] [DecidableEq J] in
lemma Modest.mul (h : Modest M D) (h' : Modest N E) (hc : (Fintype.card J:ℝ) ≤ exp w) :
    Modest (M*N) (D+E+w) := by
  intro σ; rw [mapped_mul]; exact (h σ).mul (h' σ) hc

structure Hinge {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Matrix I J K) (D : ℝ) where
  back : Matrix J I K
  left : back * M = 1
  right : M * back = 1
  small : Modest M D
  small' : Modest back D

def Hinge.mono (h : Hinge M D) (hle : D ≤ E) : Hinge M E :=
  ⟨h.back,h.left,h.right,h.small.mono hle,h.small'.mono hle⟩

def Hinge.mul (h : Hinge M D) (h' : Hinge N E) (hc : (Fintype.card J:ℝ) ≤ exp w) :
    Hinge (M*N) (D+E+w) where
  back := h'.back * h.back
  left := by rw [← Matrix.mul_assoc,Matrix.mul_assoc h'.back,h.left,Matrix.mul_one,h'.left]
  right := by rw [← Matrix.mul_assoc,Matrix.mul_assoc M,h'.right,Matrix.mul_one,h.right]
  small := h.small.mul h'.small hc
  small' := (h'.small'.mul h.small' hc).mono (by rw [add_comm E])

def Hinge.view (h : Hinge M D) (σ : K →+* ℂ) : Regular (M.map σ) D where
  inv := h.back.map σ
  left := by rw [← mapped_mul,h.left,Matrix.map_one _ (map_zero σ) (map_one σ)]
  right := by rw [← mapped_mul,h.right,Matrix.map_one _ (map_zero σ) (map_one σ)]
  ok := h.small σ
  back := h.small' σ

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Changes of labels and elementary off-diagonal operations.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable {D E w : ℝ} {M : Matrix I J K} {N : Matrix J U K}
omit [Fintype I] in
lemma modest_one (K : Type) [Field K] (h : 0 ≤ D) : Modest (1 : Matrix I I K) D := by
  intro σ i j
  by_cases hij : i = j
  · simpa [hij] using one_le_exp h
  simp [hij,(exp_pos _).le]

omit [Fintype I] [Fintype J] [DecidableEq I] in
lemma modest_swap (K : Type) [Field K] (e : I ≃ J) (h : 0 ≤ D) :
    Modest (swapBy K e) D := fun σ i j => modest_one K h σ (e i) j

def Hinge.rename (K : Type) [Field K] (e : I ≃ J) (h : 0 ≤ D) :
    Hinge (swapBy K e) D where
  back := swapBy K e.symm
  left := by rw [swap_mul,swap_eq,submatrix_submatrix]; simp
  right := by rw [swap_mul,swap_eq,submatrix_submatrix]; simp
  small := modest_swap K e h
  small' := modest_swap K e.symm h

def Hinge.unit (K : Type) [Field K] (I : Type) [Fintype I] [DecidableEq I] (h : 0 ≤ D) :
    Hinge (1 : Matrix I I K) D :=
  ⟨1,Matrix.one_mul _,Matrix.one_mul _,modest_one K h,modest_one K h⟩

omit [Fintype I] [Fintype J] in
lemma modest_shear (h : 0 ≤ D) (hm : Modest M D) :
    Modest (fromBlocks (1 : Matrix I I K) M 0 (1 : Matrix J J K)) D := by
  rintro σ (i|i) (j|j)
  · exact modest_one K h σ i j
  · exact hm σ i j
  · simp [le_of_lt (exp_pos _)]
  · exact modest_one K h σ i j

def Hinge.shear (h : 0 ≤ D) (hm : Modest M D) :
    Hinge (fromBlocks (1 : Matrix I I K) (-M) 0 (1 : Matrix J J K)) D where
  back := fromBlocks 1 M 0 1
  left := by rw [fromBlocks_multiply]; simp
  right := by rw [fromBlocks_multiply]; simp
  small := modest_shear h (by
    intro σ i j; simpa using hm σ i j)
  small' := modest_shear h hm

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Parallel changes of coordinates take the same uniform bound.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable {D E w : ℝ} {M : Matrix I J K} {N : Matrix J U K}
variable {V : Type} [Fintype V] [DecidableEq V] {R : Matrix U V K}

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] in
lemma Modest.pair (h : Modest M D) (g : Modest R D) : Modest (fromBlocks M 0 0 R) D := by
  rintro σ (i|i) (j|j)
  · exact h σ i j
  · simp [le_of_lt (exp_pos _)]
  · simp [le_of_lt (exp_pos _)]
  · exact g σ i j

def Hinge.pair (h : Hinge M D) (g : Hinge R D) : Hinge (fromBlocks M 0 0 R) D where
  back := fromBlocks h.back 0 0 g.back
  left := by rw [fromBlocks_multiply]; simp [h.left,g.left]
  right := by rw [fromBlocks_multiply]; simp [h.right,g.right]
  small := h.small.pair g.small
  small' := h.small'.pair g.small'

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform bounds persist for finite families of changes of coordinates.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {T : Type} [Fintype T] [DecidableEq T] {A F : T → Type}
  [∀ t, Fintype (A t)] [∀ t, DecidableEq (A t)]
  [∀ t, Fintype (F t)] [∀ t, DecidableEq (F t)]
  {c : ∀ t, A t → ℕ} {d : ∀ t, F t → ℕ}
variable {D : ℝ} {M : ∀ t, Matrix (A t) (F t) K}
omit [NumberField K] [Fintype T] [∀ t, Fintype (A t)] [∀ t, Fintype (F t)]
    [∀ t, DecidableEq (A t)] [∀ t, DecidableEq (F t)] in
lemma Modest.many (h : ∀ t, Modest (M t) D) : Modest (blockDiagonal' M) D := by
  rintro σ ⟨t,i⟩ ⟨k,j⟩
  by_cases e : t = k
  · subst k
    simpa using h t σ i j
  simp [blockDiagonal'_apply',e,le_of_lt (exp_pos _)]

def Hinge.many (h : ∀ t, Hinge (M t) D) : Hinge (blockDiagonal' M) D where
  back := blockDiagonal' fun t => (h t).back
  left := by rw [← blockDiagonal'_mul]; simp only [Hinge.left]; exact blockDiagonal'_one
  right := by rw [← blockDiagonal'_mul]; simp only [Hinge.right]; exact blockDiagonal'_one
  small := Modest.many fun t => (h t).small
  small' := Modest.many fun t => (h t).small'

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Permutations do not change entrywise bounds.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable {D E w : ℝ} {M : Matrix I J K} {N : Matrix J U K}
variable {V : Type} [Fintype V] [DecidableEq V]
def Hinge.pull (h : Hinge M D) (e : U ≃ I) (d : V ≃ J) : Hinge (M.submatrix e d) D where
  back := h.back.submatrix d e
  left := by rw [submatrix_mul_equiv,h.left,submatrix_one_equiv]
  right := by rw [submatrix_mul_equiv,h.right,submatrix_one_equiv]
  small := fun σ i j => h.small σ (e i) (d j)
  small' := fun σ i j => h.small' σ (d i) (e j)

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Active rows with a chosen basis at each slot. Stamps order the subquotients.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
structure Space (K Ω I : Type) where
  ord : Ω → I → ℕ
  face : Ω → Matrix I I K

namespace Space

def plain (K : Type) [Field K] (q : Ω → I → ℕ) : Space K Ω I := ⟨q,fun _ => 1⟩

def plus (A : Space K Ω I) (B : Space K Ω J) : Space K Ω (I ⊕ J) where
  ord ω := Sum.elim (A.ord ω) (B.ord ω)
  face ω := fromBlocks (A.face ω) 0 0 (B.face ω)

def family {T : Type} [DecidableEq T] {F : T → Type}
    (A : ∀ t, Space K Ω (F t)) : Space K Ω (Σ t, F t) where
  ord ω := whole fun t => (A t).ord ω
  face ω := blockDiagonal' fun t => (A t).face ω

end Space

structure Step {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (X : Space K Ω I) (Y : Space K Ω J) (s : J → ℤ) (D : ℝ) where
  coord : Matrix I J K
  tame : Hinge coord D
  link : ∀ ω, Lift K (Y.ord ω) (X.ord ω)
  lead : ∀ ω i j, s i ≤ s j → ((link ω).via * X.face ω * coord) i j = Y.face ω i j

def Step.refl (X : Space K Ω I) (s : I → ℤ) (h : 0 ≤ D) : Step X X s D where
  coord := 1
  tame := Hinge.unit _ _ h
  link ω := Lift.refl _ _
  lead ω i j _ := by change ((1:Matrix I I K) * X.face ω * (1:Matrix I I K)) i j = _; simp

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Changing labels and widening upper bounds.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
def Step.weaken (A : Step X Y y D) (h : D ≤ E) : Step X Y y E :=
  { A with tame := A.tame.mono h }

def Step.stamp (A : Step X Y y D) (s : J → ℤ)
    (h : ∀ i j, s i ≤ s j → y i ≤ y j) : Step X Y s D :=
  { A with lead := fun ω i j hij => A.lead ω i j (h i j hij) }

def Step.rename (e : J ≃ I) (y : J → ℤ) (h : 0 ≤ D)
    (ho : ∀ ω j, Y.ord ω j = X.ord ω (e j))
    (hf : ∀ ω i j, X.face ω (e i) (e j) = Y.face ω i j) : Step X Y y D where
  coord := swapBy K e.symm
  tame := Hinge.rename _ _ h
  link ω := Lift.rename K e (ho ω)
  lead ω i j _ := by
    change (swapBy K e * X.face ω * swapBy K e.symm) i j = _
    rw [swap_mul,mul_swap]
    exact hf ω i j

def Step.initialPart (A : Step X Y 0 D) (B : Step Y Z z E)
    (hc : (Fintype.card J:ℝ) ≤ exp w) : Step X Z z (D+E+w) where
  coord := A.coord * B.coord
  tame := A.tame.mul B.tame hc
  link ω := (B.link ω).trans (A.link ω)
  lead ω i j hij := by
    have he : (A.link ω).via * X.face ω * A.coord = Y.face ω :=
      Matrix.ext fun i j => A.lead ω i j le_rfl
    change ((B.link ω).via * (A.link ω).via * X.face ω * (A.coord * B.coord)) i j = _
    rw [← Matrix.mul_assoc _ A.coord,Matrix.mul_assoc _ _ (X.face ω),
       Matrix.mul_assoc _ _ A.coord,he]
    exact B.lead ω i j hij

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Direct sum of two row constructions.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {V : Type} [Fintype V] [DecidableEq V] {W : Space K Ω V} {v : V → ℤ}
def Step.pair (A : Step X Y y D) (B : Step Z W v D) :
    Step (X.plus Z) (Y.plus W) (Sum.elim y v) D where
  coord := fromBlocks A.coord 0 0 B.coord
  tame := A.tame.pair B.tame
  link ω := (A.link ω).pair (B.link ω)
  lead ω i j h := by
    change (fromBlocks (A.link ω).via 0 0 (B.link ω).via *
       fromBlocks (X.face ω) 0 0 (Z.face ω) * fromBlocks A.coord 0 0 B.coord) i j =
        fromBlocks (Y.face ω) 0 0 (W.face ω) i j
    simp only [fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]
    rcases i with i|i <;> rcases j with j|j
    · exact A.lead ω i j h
    · rfl
    · rfl
    exact B.lead ω i j h

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Make independent changes to a family of spaces.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {T : Type} [Fintype T] [DecidableEq T] {A F : T → Type}
  [∀ t, Fintype (A t)] [∀ t, DecidableEq (A t)]
  [∀ t, Fintype (F t)] [∀ t, DecidableEq (F t)]
  {c : ∀ t, A t → ℕ} {d : ∀ t, F t → ℕ}
variable {Ω : Type} {D : ℝ} {X : ∀ t, Space K Ω (A t)}
   {Y : ∀ t, Space K Ω (F t)} {y : ∀ t, F t → ℤ}
def Step.many (B : ∀ t, Step (X t) (Y t) (y t) D) :
    Step (Space.family X) (Space.family Y) (whole y) D where
  coord := blockDiagonal' fun t => (B t).coord
  tame := Hinge.many fun t => (B t).tame
  link ω := Lift.many fun t => (B t).link ω
  lead := by
    rintro ω ⟨k,i⟩ ⟨m,j⟩ h
    change (blockDiagonal' (fun t => ((B t).link ω).via) *
      blockDiagonal' (fun t => (X t).face ω) *
      blockDiagonal' (fun t => (B t).coord)) _ _ = blockDiagonal' (fun t => (Y t).face ω) _ _
    rw [← blockDiagonal'_mul,← blockDiagonal'_mul]
    by_cases e : k = m
    · subst m
      simpa using (B k).lead ω i j h
    simp [blockDiagonal'_apply',e]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Refining a common filtration while retaining its earlier blocks.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
def Step.refine (A : Step X Y y D) (B : Step Y Z z E)
    (hc : (Fintype.card J:ℝ) ≤ exp w)
    (h : ∀ ω i j k l, z i ≤ z j → (B.link ω).via i k ≠ 0 → B.coord l j ≠ 0 → y k ≤ y l) :
    Step X Z z (D+E+w) where
  coord := A.coord * B.coord
  tame := A.tame.mul B.tame hc
  link ω := (B.link ω).trans (A.link ω)
  lead ω i j hij := by
    change ((B.link ω).via * (A.link ω).via * X.face ω * (A.coord * B.coord)) i j = _
    rw [← Matrix.mul_assoc _ A.coord,Matrix.mul_assoc _ _ (X.face ω),
        Matrix.mul_assoc _ _ A.coord,← B.lead ω i j hij,Matrix.mul_apply,Matrix.mul_apply]
    refine sum_congr rfl fun l _ => ?_
    by_cases hl : B.coord l j = 0
    · rw [hl,mul_zero,mul_zero]
    congr 1
    rw [Matrix.mul_apply,Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : (B.link ω).via i k = 0
    · rw [hk,zero_mul,zero_mul]
    rw [A.lead ω k l (h ω i j k l hij hk hl)]

def Step.relabel (A : Step X Y y D) (e : U ≃ J) (h : 0 ≤ D)
    (ho : ∀ ω j, Z.ord ω j = Y.ord ω (e j))
    (hf : ∀ ω i j, Y.face ω (e i) (e j) = Z.face ω i j)
    (hs : ∀ i j, z i ≤ z j → y (e i) ≤ y (e j))
    (hc : (Fintype.card J:ℝ) ≤ exp w) : Step X Z z (D+D+w) := by
  apply A.refine (Step.rename e z h ho hf) hc
  intro ω i j k l hij hk hl
  have e₁ : e i = k := of_not_not fun u => hk (one_apply_ne u)
  have e₂ : e.symm l = j := of_not_not fun u => hl (one_apply_ne u)
  rw [← e₁,e.symm_apply_eq.mp e₂]
  exact hs i j hij

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Allowed local configurations in a simultaneous comparison.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {a₁ a₂ b₁ b₂ : I → ℕ} {A B U₀ : Matrix I I K}

def SwitchAt (A B U₀ : Matrix I I K) (a₁ a₂ b₁ b₂ : I → ℕ) : Prop :=
  (a₂ = a₁ ∧ b₂ = b₁ ∧ ∃ V : Matrix I I K, V * B = A * U₀ ∧
    ∀ i j, V i j ≠ 0 → a₁ i ≤ b₁ j) ∨
  (a₂ = b₁ ∧ b₂ = a₁ ∧ A * U₀ = B ∧ ∀ i, b₁ i ≤ a₁ i)

def splitStamp (I J : Type) : I ⊕ J → ℤ := Sum.elim (fun _ => 0) (fun _ => 1)

lemma compare_slot (h : SwitchAt A B U₀ a₁ a₂ b₁ b₂) :
    ∃ P : Lift K (Sum.elim a₂ b₂) (Sum.elim a₁ b₁),
      ∀ i j, splitStamp I I i ≤ splitStamp I I j →
        (P.via * fromBlocks A 0 0 B * fromBlocks (1 : Matrix I I K) (-U₀) 0 (1 : Matrix I I K)) i j =
          fromBlocks A 0 0 B i j := by
  rcases h with ⟨rfl,rfl,V,hv,hs⟩|⟨rfl,rfl,he,hs⟩
  · refine ⟨Lift.shear V hs,?_⟩
    intro i j _
    simp [fromBlocks_multiply,hv,Lift.shear]
  refine ⟨Lift.flip K hs,?_⟩
  intro i j hij
  cases i <;> cases j <;> simp [splitStamp,fromBlocks_multiply,he,Lift.flip] at hij ⊢

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Exchanges with a single coordinate change shared across slots.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X Y Z W : Space K Ω I} {V : Matrix I I K}
def Step.exchange (hd : 0 ≤ D) (hv : Modest V D)
    (ha : X.face = Z.face) (hb : Y.face = W.face)
    (hs : ∀ ω, SwitchAt (X.face ω) (Y.face ω) V
      (X.ord ω) (Z.ord ω) (Y.ord ω) (W.ord ω)) :
    Step (X.plus Y) (Z.plus W) (splitStamp I I) D where
  coord := fromBlocks 1 (-V) 0 1
  tame := Hinge.shear hd hv
  link ω := (compare_slot (hs ω)).choose
  lead ω i j hij := by
    have he : (Z.plus W).face ω = fromBlocks (X.face ω) 0 0 (Y.face ω) := by
      simp only [Space.plus,ha,hb]
    rw [he]
    exact (compare_slot (hs ω)).choose_spec i j hij

def scalar (K I : Type) [Field K] [DecidableEq I] (a : Ω → ℕ) : Space K Ω I :=
  Space.plain K fun ω _ => a ω

def Step.compare {a b c d : Ω → ℕ} (K I : Type) [Field K] [NumberField K]
    [Fintype I] [DecidableEq I] (hd : 0 ≤ D)
    (hc : ∀ ω, c ω = min (a ω) (b ω)) (hf : ∀ ω, d ω = max (a ω) (b ω)) :
    Step ((scalar K I a).plus (scalar K I b)) ((scalar K I c).plus (scalar K I d))
      (splitStamp I I) D := by
  refine Step.exchange hd (modest_one K hd) ?_ ?_ ?_
  · rfl
  · rfl
  intro ω
  rcases le_total (a ω) (b ω) with h|h
  · left
    exact ⟨funext fun _ => (hc ω).trans (min_eq_left h),
      funext fun _ => (hf ω).trans (max_eq_right h),1,rfl,fun _ _ _ => h⟩
  right
  exact ⟨funext fun _ => (hc ω).trans (min_eq_right h),
    funext fun _ => (hf ω).trans (max_eq_left h),Matrix.one_mul _,fun _ => h⟩

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Free changes of index on spaces of rows.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
structure Same {I J : Type} (X : Space K Ω I) (Y : Space K Ω J) where
  e : I ≃ J
  ord : ∀ ω i, X.ord ω i = Y.ord ω (e i)
  face : ∀ ω i j, X.face ω i j = Y.face ω (e i) (e j)

def Same.refl (X : Space K Ω I) : Same X X :=
  ⟨Equiv.refl _,fun _ _ => rfl,fun _ _ _ => rfl⟩

def Same.trans (a : Same X Y) (b : Same Y Z) : Same X Z :=
  ⟨a.e.trans b.e,fun ω i => (a.ord ω i).trans (b.ord ω _),
    fun ω i j => (a.face ω i j).trans (b.face ω _ _)⟩

def Same.symm (a : Same X Y) : Same Y X :=
  ⟨a.e.symm,fun ω i => by rw [a.ord,a.e.apply_symm_apply],
    fun ω i j => by rw [a.face,a.e.apply_symm_apply,a.e.apply_symm_apply]⟩

def Same.plain {f : Ω → I → ℕ} {g : Ω → J → ℕ} (K : Type) [Field K]
    (e : I ≃ J) (h : ∀ ω i, f ω i = g ω (e i)) :
    Same (Space.plain K f) (Space.plain K g) where
  e := e
  ord := h
  face := fun _ i j => by simp [Space.plain,Matrix.one_apply]

variable {V : Type} {W : Space K Ω V}
def Same.pair (a : Same X Y) (b : Same Z W) : Same (X.plus Z) (Y.plus W) where
  e := Equiv.sumCongr a.e b.e
  ord := by
    rintro ω (i|i)
    · exact a.ord ω i
    exact b.ord ω i
  face := by
    rintro ω (i|i) (j|j)
    · exact a.face ω i j
    · rfl
    · rfl
    exact b.face ω i j

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Associativity and exchange isomorphisms on ordinary direct sums.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
def Same.comm (X : Space K Ω I) (Y : Space K Ω J) :
    Same (X.plus Y) (Y.plus X) where
  e := Equiv.sumComm _ _
  ord := by rintro ω (i|i) <;> rfl
  face := by rintro ω (i|i) (j|j) <;> rfl

def Same.assoc (X : Space K Ω I) (Y : Space K Ω J) (Z : Space K Ω U) :
    Same ((X.plus Y).plus Z) (X.plus (Y.plus Z)) where
  e := Equiv.sumAssoc _ _ _
  ord := by rintro ω ((i|i)|i) <;> rfl
  face := by rintro ω ((i|i)|i) ((j|j)|j) <;> rfl

def Same.cross {V : Type} (X : Space K Ω I) (Y : Space K Ω J)
    (Z : Space K Ω U) (W : Space K Ω V) :
    Same ((X.plus Y).plus (Z.plus W)) ((X.plus Z).plus (Y.plus W)) :=
  (Same.assoc X Y _).trans <| (Same.pair (Same.refl X)
    ((Same.assoc Y Z W).symm.trans <| ((Same.comm Y Z).pair (Same.refl W)).trans
        (Same.assoc Z Y W))).trans (Same.assoc X Z _).symm

def empty (K Ω : Type) [Field K] : Space K Ω Empty :=
  Space.plain K 0

def Same.unit (X : Space K Ω I) : Same X (X.plus (empty K Ω)) where
  e := (Equiv.sumEmpty I Empty).symm
  ord := fun _ _ => rfl
  face := fun _ _ _ => rfl

def Same.zero (X : Space K Ω I) : Same X ((empty K Ω).plus X) :=
  (Same.unit X).trans (Same.comm ..)

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Relabel both sides of a row program at no cost.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {V : Type} [Fintype V] [DecidableEq V] {W : Space K Ω V} {v : V → ℤ}

def Step.pull (A : Step X Y y D) (a : Same Z X) (b : Same W Y)
    (h : ∀ i j, v i ≤ v j → y (b.e i) ≤ y (b.e j)) : Step Z W v D where
  coord := A.coord.submatrix a.e b.e
  tame := A.tame.pull _ _
  link ω := (A.link ω).pull b.e a.e (b.ord ω) (a.ord ω)
  lead ω i j hij := by
    have he : Z.face ω = (X.face ω).submatrix a.e a.e := Matrix.ext (a.face ω)
    change ((A.link ω).via.submatrix b.e a.e * Z.face ω * A.coord.submatrix a.e b.e) i j = _
    rw [he,submatrix_mul_equiv,submatrix_mul_equiv,submatrix_apply,
        A.lead ω _ _ (h i j hij),b.face]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Finite lists of permitted input packets or terminal lines and their total charges.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
structure Deck {Ω : Type} (ι₀ : (Ω → ℕ) → ℝ → Prop) where
  I : Type
  size : Fintype I
  dec : DecidableEq I
  ord : I → Ω → ℕ
  fee : I → ℝ
  valid : ∀ i, ι₀ (ord i) (fee i)

namespace Deck

instance instFin (P : Deck ι₀) : Fintype P.I := P.size
instance instDec (P : Deck ι₀) : DecidableEq P.I := P.dec

def rows (K : Type) [Field K] (P : Deck ι₀) : Space K Ω P.I :=
  Space.plain K fun ω i => P.ord i ω

def count (P : Deck ι₀) : ℝ := Fintype.card P.I
def total (P : Deck ι₀) : ℝ := ∑ i, P.fee i

def nil (ι₀ : (Ω → ℕ) → ℝ → Prop) : Deck ι₀ :=
  ⟨Empty,inferInstance,inferInstance,Empty.elim,Empty.elim,fun i => nomatch i⟩

def simple {a : Ω → ℕ} (h : ι₀ a c) : Deck ι₀ :=
  ⟨Unit,inferInstance,inferInstance,fun _ => a,fun _ => c,fun _ => h⟩

def add (P Q : Deck ι₀) : Deck ι₀ where
  I := P.I ⊕ Q.I
  size := inferInstance
  dec := inferInstance
  ord := Sum.elim P.ord Q.ord
  fee := Sum.elim P.fee Q.fee
  valid := by
    rintro (i|i)
    · exact P.valid i
    exact Q.valid i

def combine (K : Type) [Field K] (P Q : Deck ι₀) :
    Same ((P.add Q).rows K) ((P.rows K).plus (Q.rows K)) where
  e := Equiv.refl _
  ord := by rintro ω (i|i) <;> rfl
  face := by
    intro ω i j
    exact congrArg (fun A : Matrix (P.I ⊕ Q.I) (P.I ⊕ Q.I) K => A i j) fromBlocks_one.symm

lemma count_add (P Q : Deck ι₀) : (P.add Q).count = P.count + Q.count := by
  change (Fintype.card (P.I ⊕ Q.I) : ℝ) = _
  rw [Fintype.card_sum,Nat.cast_add]; rfl

lemma total_add (P Q : Deck ι₀) : (P.add Q).total = P.total + Q.total := by
  change (∑ i : P.I ⊕ Q.I, Sum.elim P.fee Q.fee i) = _
  rw [Fintype.sum_sum_type]; rfl
end Deck

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
A program with a single space available for subsequent operations.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
def label {J : Type} (I : Type) (s : J → ℤ) : I ⊕ J → ℤ :=
  Sum.elim (fun _ => 0) s

structure Program {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (ι₀ ρ : (Ω → ℕ) → ℝ → Prop) (X : Space K Ω I) (Y : Space K Ω J) (p c D : ℝ) where
  P : Deck ι₀
  R : Deck ρ
  stamp : R.I → ℤ
  act : Step (X.plus (P.rows K)) (Y.plus (R.rows K)) (label J stamp) D
  pos : 1 ≤ D
  size : (Fintype.card I : ℝ) + P.count ≤ exp D
  amount : P.count ≤ p
  cost : P.total + R.total ≤ c

def Runs (ι₀ ρ : (Ω → ℕ) → ℝ → Prop) (X : Space K Ω I) (Y : Space K Ω J) (p c D : ℝ) :=
  Nonempty (Program ι₀ ρ X Y p c D)

lemma Runs.mono (h : Runs ι₀ ρ X Y p c D) (hp : p ≤ q') (hf : c ≤ d) (he : D ≤ E) :
    Runs ι₀ ρ X Y q' d E := by
  obtain ⟨A⟩ := h
  exact ⟨⟨A.P,A.R,A.stamp,A.act.weaken he,A.pos.trans he,
    A.size.trans (exp_le_exp.mpr he),A.amount.trans hp,A.cost.trans hf⟩⟩

lemma Runs.same (h : Runs ι₀ ρ X Y p c D) {V : Type} [Fintype V] [DecidableEq V]
    {W : Space K Ω V} (a : Same Z X) (b : Same W Y) : Runs ι₀ ρ Z W p c D := by
  obtain ⟨A⟩ := h
  refine ⟨⟨A.P,A.R,A.stamp,A.act.pull (a.pair (Same.refl _)) (b.pair (Same.refl _)) ?_,
    A.pos,?_,A.amount,A.cost⟩⟩
  · rintro (i|i) (j|j) h <;> exact h
  rw [Fintype.card_congr a.e]
  exact A.size

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Room for inserting a finer filtration.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
def radius (x : I → ℤ) : ℤ := (∑ i, |x i|) + 1

omit [DecidableEq I] in
lemma radius_pos (x : I → ℤ) : 0 < radius x := add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => abs_nonneg _) one_pos

omit [DecidableEq I] in
lemma radius_gt (x : I → ℤ) (i : I) : |x i| < radius x := by
  have h : |x i| ≤ ∑ k, |x k| := single_le_sum (fun k _ => abs_nonneg (x k)) (mem_univ i)
  unfold radius; omega

omit [DecidableEq I] in
lemma stamp_left {i : I} {m : ℤ} (h : x i ≤ radius x * m) : 0 ≤ m := by
  by_contra! hm
  have hh := mul_le_mul_of_nonneg_left (show m ≤ -1 by omega) (radius_pos x).le
  rw [mul_neg_one] at hh
  have hi := abs_lt.mp (radius_gt x i)
  omega

omit [DecidableEq I] in
lemma stamp_right {i : I} {m : ℤ} (h : radius x * m ≤ x i) : m ≤ 0 := by
  by_contra! hm
  have hh := mul_le_mul_of_nonneg_left (show 1 ≤ m by omega) (radius_pos x).le
  rw [mul_one] at hh
  have hi := abs_lt.mp (radius_gt x i)
  omega

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Replace the active stamp by a finer construction, preserving every other line.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {V : Type} [Fintype V] [DecidableEq V] {W : Space K Ω V} {v : V → ℤ}

def Step.insert (A : Step X (Y.plus Z) (label J z) D)
    (B : Step Y W v E) (hE : 0 ≤ E) (hc : (Fintype.card (J ⊕ U):ℝ) ≤ exp w) :
    Step X (W.plus Z) (Sum.elim v (fun i => radius v * z i)) (D+E+w) := by
  apply A.refine (B.pair (Step.refl Z (fun i => radius v * z i) hE)) hc
  intro ω i j k l hij hk hl
  have he : label J z k = label V z i := by
    rcases i with i|i <;> rcases k with k|k
    · rfl
    · exact False.elim (hk rfl)
    · exact False.elim (hk rfl)
    have he : i = k := of_not_not fun hn => hk (one_apply_ne hn)
    subst k; rfl
  have hf : label J z l = label V z j := by
    rcases j with j|j <;> rcases l with l|l
    · rfl
    · exact False.elim (hl rfl)
    · exact False.elim (hl rfl)
    have he : l = j := of_not_not fun hn => hl (one_apply_ne hn)
    subst l; rfl
  rw [he,hf]
  rcases i with i|i <;> rcases j with j|j
  · exact le_rfl
  · exact stamp_left (x:=v) (i:=i) (m:=z j) hij
  · exact stamp_right (x:=v) (i:=j) (m:=z i) hij
  exact le_of_mul_le_mul_left (show radius v * z i ≤ radius v * z j from hij) (radius_pos v)

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Size estimates when composing or adding finite programs.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
lemma add_exp (hD : 1 ≤ D) (hE : 1 ≤ E) : exp D + exp E ≤ exp (D+E) := by
  have h₂ : 2 ≤ exp D := by linarith [add_one_le_exp D]
  have h₃ : 2 ≤ exp E := by linarith [add_one_le_exp E]
  rw [exp_add]
  nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₃)]

lemma Program.card [Nonempty Ω] (A : Program ι₀ ρ X Y p c D) :
    (Fintype.card J:ℝ) + A.R.count = Fintype.card I + A.P.count := by
  have he := Fintype.card_congr ((A.act.link (Classical.arbitrary Ω)).tag)
  rw [Fintype.card_sum,Fintype.card_sum] at he
  unfold Deck.count
  exact_mod_cast he

lemma Program.joinSize {V : Type} [Fintype V] [DecidableEq V] {W : Space K Ω V}
    (A : Program ι₀ ρ X Y p c D) (B : Program ι₀ ρ Z W q' d E) :
    (Fintype.card (I ⊕ U) : ℝ) + (A.P.add B.P).count ≤ exp (D+E) := by
  rw [Fintype.card_sum,Nat.cast_add,Deck.count_add]
  linarith [add_exp A.pos B.pos,A.size,B.size]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Run two programs in parallel, keeping both live spaces at stamp zero.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
lemma Runs.pair {V : Type} [Fintype V] [DecidableEq V] {W : Space K Ω V}
    (h : Runs ι₀ ρ X Y p c D) (g : Runs ι₀ ρ Z W q' d E) :
    Runs ι₀ ρ (X.plus Z) (Y.plus W) (p+q') (c+d) (D+E) := by
  obtain ⟨A⟩ := h
  obtain ⟨B⟩ := g
  let a := ((Same.refl (X.plus Z)).pair (Deck.combine K A.P B.P)).trans (Same.cross ..)
  let b := ((Same.refl (Y.plus W)).pair (Deck.combine K A.R B.R)).trans (Same.cross ..)
  let t : (A.R.add B.R).I → ℤ := Sum.elim A.stamp B.stamp
  have he : ∀ i, Sum.elim (label J A.stamp) (label V B.stamp) (b.e i) = label (J ⊕ V) t i := by
    rintro ((i|i)|i)
    · rfl
    · rfl
    change A.R.I ⊕ B.R.I at i
    cases i <;> rfl
  have ha := A.act.weaken (show D ≤ D+E by linarith [B.pos])
  have hb := B.act.weaken (show E ≤ D+E by linarith [A.pos])
  refine ⟨⟨A.P.add B.P,A.R.add B.R,t,(ha.pair hb).pull a b ?_,?_,A.joinSize B,?_,?_⟩⟩
  · intro i j hij; rwa [he,he]
  · linarith [A.pos,B.pos]
  · rw [Deck.count_add]; exact add_le_add A.amount B.amount
  rw [Deck.total_add,Deck.total_add]
  linarith [A.cost,B.cost]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Set aside an extra untouched space for the next operation.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {V : Type} [Fintype V] [DecidableEq V] {W : Space K Ω V}
def Step.extend (A : Step X (Y.plus Z) (label J z) D)
    (W : Space K Ω V) (hd : 0 ≤ D) :
    Step (X.plus W) ((Y.plus W).plus Z) (label (J ⊕ V) z) D := by
  let b := (Same.assoc Y W Z).trans <|
    ((Same.refl Y).pair (Same.comm W Z)).trans (Same.assoc Y Z W).symm
  have he : ∀ i, Sum.elim (label J z) (0 : V → ℤ) (b.e i) = label (J ⊕ V) z i := by
    rintro ((i|i)|i) <;> rfl
  apply (A.pair (Step.refl W 0 hd)).pull (Same.refl _) b
  intro i j hij; rwa [he,he]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Sequential composition with later packets reserved at the common tier.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
lemma Runs.thenDo [Nonempty Ω] (h : Runs ι₀ ρ X Y p c D) (g : Runs ι₀ ρ Y Z q' d E) :
    Runs ι₀ ρ X Z (p+q') (c+d) (D+E+(D+E)) := by
  obtain ⟨A⟩ := h
  obtain ⟨B⟩ := g
  have hd : 0 ≤ D := by linarith [A.pos]
  have he : 0 ≤ E := by linarith [B.pos]
  have hc : (Fintype.card ((J ⊕ B.P.I) ⊕ A.R.I):ℝ) ≤ exp (D+E) := by
    rw [Fintype.card_sum,Fintype.card_sum,Nat.cast_add,Nat.cast_add]
    change (Fintype.card J:ℝ) + B.P.count + A.R.count ≤ _
    linarith [add_exp A.pos B.pos,A.size,B.size,A.card,Nat.cast_nonneg (α:=ℝ) (Fintype.card J)]
  let C := (A.act.extend (B.P.rows K) hd).insert B.act he hc
  let a := ((Same.refl X).pair (Deck.combine K A.P B.P)).trans (Same.assoc ..).symm
  let b := ((Same.refl Z).pair (Deck.combine K B.R A.R)).trans (Same.assoc ..).symm
  let f := fun i => radius (label U B.stamp) * A.stamp i
  let t : (B.R.add A.R).I → ℤ := Sum.elim B.stamp f
  have ht : ∀ i, Sum.elim (label U B.stamp) f (b.e i) = label U t i := by
    rintro (i|i)
    · rfl
    change B.R.I ⊕ A.R.I at i
    cases i <;> rfl
  refine ⟨⟨A.P.add B.P,B.R.add A.R,t,C.pull a b ?_,?_,?_,?_,?_⟩⟩
  · intro i j hij; exact (ht i).le.trans (hij.trans (ht j).ge)
  · linarith [A.pos]
  · rw [Deck.count_add]
    apply le_trans _ (exp_le_exp.mpr (show D+E ≤ D+E+(D+E) by linarith))
    linarith [add_exp A.pos B.pos,A.size,B.size,Nat.cast_nonneg (α:=ℝ) (Fintype.card J)]
  · rw [Deck.count_add]; exact add_le_add A.amount B.amount
  rw [Deck.total_add,Deck.total_add]
  linarith [A.cost,B.cost]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Empty and singleton decks.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
@[simp] lemma Deck.count_nil (ι₀ : (Ω → ℕ) → ℝ → Prop) : (Deck.nil ι₀).count = 0 := by
  change (Fintype.card Empty:ℝ) = 0; simp

@[simp] lemma Deck.total_nil (ι₀ : (Ω → ℕ) → ℝ → Prop) : (Deck.nil ι₀).total = 0 := by
  change (∑ i : Empty, Empty.elim i : ℝ) = 0; simp

@[simp] lemma Deck.count_simple {a : Ω → ℕ} (h : ι₀ a c) : (Deck.simple h).count = 1 := by
  change (Fintype.card Unit:ℝ) = 1; simp

@[simp] lemma Deck.total_simple {a : Ω → ℕ} (h : ι₀ a c) : (Deck.simple h).total = c := by
  change (∑ _ : Unit, c) = c; simp

def Deck.skip (ι₀ : (Ω → ℕ) → ℝ → Prop) (X : Space K Ω I) :
    Same (X.plus ((Deck.nil ι₀).rows K)) X where
  e := Equiv.sumEmpty I Empty
  ord := by rintro ω (i|i); rfl; exact Empty.elim i
  face := by
    rintro ω (i|i) (j|j)
    · rfl
    · exact Empty.elim j
    · exact Empty.elim i
    exact Empty.elim j

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Starting and ending live spaces with arbitrary decks of lines.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
lemma Runs.ofStep (A : Step X Y 0 D) (hd : 1 ≤ D) (hc : (Fintype.card I:ℝ) ≤ exp D) :
    Runs ι₀ ρ X Y 0 0 D := by
  refine ⟨⟨Deck.nil _,Deck.nil _,0,A.pull (Deck.skip _ _) (Deck.skip _ _) ?_,hd,?_,?_,?_⟩⟩
  · exact fun _ _ _ => le_rfl
  · simpa using hc
  · simp
  simp

lemma Runs.self (X : Space K Ω I) (hd : 1 ≤ D) (hc : (Fintype.card I:ℝ) ≤ exp D) :
    Runs ι₀ ρ X X 0 0 D :=
  Runs.ofStep (Step.refl _ _ (zero_le_one.trans hd)) hd hc

lemma Runs.start (P : Deck ι₀) (hd : 1 ≤ D) (hc : P.count ≤ exp D) :
    Runs ι₀ ρ (empty K Ω) (P.rows K) P.count P.total D := by
  let A := Step.refl (P.rows K) 0 (zero_le_one.trans hd)
  refine ⟨⟨P,Deck.nil _,0,A.pull (Same.zero _).symm (Deck.skip _ _) ?_,hd,?_,le_rfl,?_⟩⟩
  · exact fun _ _ _ => le_rfl
  · simpa using hc
  simp

lemma Runs.finish (R : Deck ρ) {t : R.I → ℤ} (A : Step X (R.rows K) t D)
    (hd : 1 ≤ D) (hc : (Fintype.card I:ℝ) ≤ exp D) :
    Runs ι₀ ρ X (empty K Ω) 0 R.total D := by
  refine ⟨⟨Deck.nil _,R,t,A.pull (Deck.skip _ _) (Same.zero _).symm ?_,hd,?_,?_,?_⟩⟩
  · rintro (i|i) (j|j) h
    · exact i.elim
    · exact i.elim
    · exact j.elim
    exact h
  · simpa using hc
  · simp
  simp

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Making one source and consuming one scalar order.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a : Ω → ℕ}
lemma Runs.beginLine (h : ι₀ a c) :
    Runs ι₀ ρ (empty K Ω) (scalar K Unit a) 1 c 1 := by
  have he : (Deck.simple h).count ≤ exp 1 := by rw [Deck.count_simple]; exact one_le_exp zero_le_one
  have ha := Runs.start (K:=K) (ρ:=ρ) (Deck.simple h) le_rfl he
  rw [Deck.count_simple,Deck.total_simple] at ha
  exact ha

lemma Runs.endLine (h : ρ a c) :
    Runs ι₀ ρ (scalar K Unit a) (empty K Ω) 0 c 1 := by
  let A := Step.refl ((Deck.simple h).rows K) 0 (show (0:ℝ) ≤ 1 by norm_num)
  have he : (Fintype.card (Deck.simple h).I:ℝ) ≤ exp 1 := by
    change (Fintype.card Unit:ℝ) ≤ _
    simp
  have ha := Runs.finish (ι₀:=ι₀) _ A le_rfl he
  rw [Deck.total_simple] at ha
  exact ha

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Absorb the active block after a two-block step. Keep the passive block live.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
lemma Runs.absorb [Nonempty Ω] (k : ℤ)
    (A : Step X (Y.plus Z) (label J fun _ => k) D)
    (hd : 1 ≤ D) (hs : (Fintype.card I : ℝ) ≤ exp D)
    (g : Runs ι₀ ρ Y (empty K Ω) p c E) :
    Runs ι₀ ρ X Z p c (D+E+(D+E)) := by
  obtain ⟨B⟩ := g
  have h : (Fintype.card J:ℝ) + Fintype.card U = Fintype.card I := by
    have hc := Fintype.card_congr ((A.link (Classical.arbitrary Ω)).tag)
    rw [Fintype.card_sum] at hc
    exact_mod_cast hc
  have hc : (Fintype.card ((J ⊕ B.P.I) ⊕ U):ℝ) ≤ exp (D+E) := by
    rw [Fintype.card_sum,Fintype.card_sum,Nat.cast_add,Nat.cast_add]
    change (Fintype.card J:ℝ) + B.P.count + Fintype.card U ≤ _
    linarith [add_exp hd B.pos,B.size,Nat.cast_nonneg (α:=ℝ) (Fintype.card J)]
  let C := (A.extend (B.P.rows K) (zero_le_one.trans hd)).insert B.act (zero_le_one.trans B.pos) hc
  let b := (Same.comm Z (B.R.rows K)).trans ((Same.zero _).pair (Same.refl Z))
  let m := radius (label Empty B.stamp) * k
  let t := fun i => B.stamp i - m
  have ht : ∀ i, Sum.elim (label Empty B.stamp) (fun _ : U => m) (b.e i) = label U t i + m := by
    rintro (i|i)
    · exact (zero_add m).symm
    exact (sub_add_cancel (B.stamp i) m).symm
  refine ⟨⟨B.P,B.R,t,C.pull (Same.refl _) b ?_,?_,?_,B.amount,B.cost⟩⟩
  · intro i j hij; exact (ht i).le.trans ((add_le_add_left hij m).trans (ht j).ge)
  · linarith [B.pos]
  apply le_trans _ (exp_le_exp.mpr (show D+E ≤ D+E+(D+E) by linarith [B.pos]))
  linarith [add_exp hd B.pos,B.size,Nat.cast_nonneg (α:=ℝ) (Fintype.card J)]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Choice of continuing block in a two-block exchange.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable [Nonempty Ω]

lemma Runs.keepRight (A : Step X (Y.plus Z) (splitStamp J U) D)
    (hd : 1 ≤ D) (hs : (Fintype.card I : ℝ) ≤ exp D)
    (g : Runs ι₀ ρ Y (empty K Ω) p c E) :
    Runs ι₀ ρ X Z p c (D+E+(D+E)) := Runs.absorb 1 A hd hs g

lemma Runs.keepLeft (A : Step X (Y.plus Z) (splitStamp J U) D)
    (hd : 1 ≤ D) (hs : (Fintype.card I : ℝ) ≤ exp D)
    (g : Runs ι₀ ρ Z (empty K Ω) p c E) :
    Runs ι₀ ρ X Y p c (D+E+(D+E)) := by
  apply Runs.absorb (-1) _ hd hs g
  apply A.pull (Same.refl X) (Same.comm Z Y)
  rintro (i|i) (j|j) hij
  · exact le_rfl
  · norm_num [label] at hij
  · exact (show (0:ℤ) ≤ 1 by norm_num)
  exact le_rfl

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Assemble decks over a finite index set.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {T : Type} [Fintype T] [DecidableEq T] {A F : T → Type}
  [∀ t, Fintype (A t)] [∀ t, DecidableEq (A t)]
  [∀ t, Fintype (F t)] [∀ t, DecidableEq (F t)]
  {c : ∀ t, A t → ℕ} {d : ∀ t, F t → ℕ}
variable {Ω : Type} {D : ℝ} {X : ∀ t, Space K Ω (A t)}
   {Y : ∀ t, Space K Ω (F t)} {y : ∀ t, F t → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p c : T → ℝ}
def Deck.gather (P : T → Deck ι₀) : Deck ι₀ where
  I := Σ t, (P t).I
  size := inferInstance
  dec := inferInstance
  ord := whole (fun t => (P t).ord)
  fee := whole (fun t => (P t).fee)
  valid i := (P i.fst).valid i.snd

def Deck.pieces (K : Type) [Field K] (P : T → Deck ι₀) :
    Same ((Deck.gather P).rows K) (Space.family fun t => (P t).rows K) where
  e := Equiv.refl _
  ord := fun _ _ => rfl
  face := by
    intro ω i j
    let L := Σ t, (P t).I
    exact congrArg (fun A : Matrix L L K => A i j)
      (blockDiagonal'_one (m':=fun t => (P t).I)).symm

lemma Deck.count_gather (P : T → Deck ι₀) :
    (Deck.gather P).count = ∑ t, (P t).count := by
  change (Fintype.card (Σ t, (P t).I) : ℝ) = _
  rw [Fintype.card_sigma,Nat.cast_sum]; rfl

lemma Deck.total_gather (P : T → Deck ι₀) :
    (Deck.gather P).total = ∑ t, (P t).total := by
  change (∑ i : Σ t, (P t).I, (P i.fst).fee i.snd) = _
  rw [Fintype.sum_sigma]; rfl

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Distributivity of direct sums over finite families.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {T : Type} [Fintype T] [DecidableEq T] {A F : T → Type}
  [∀ t, Fintype (A t)] [∀ t, DecidableEq (A t)]
  [∀ t, Fintype (F t)] [∀ t, DecidableEq (F t)]
  {c : ∀ t, A t → ℕ} {d : ∀ t, F t → ℕ}
variable {Ω : Type} {D : ℝ} {X : ∀ t, Space K Ω (A t)}
   {Y : ∀ t, Space K Ω (F t)} {y : ∀ t, F t → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p c : T → ℝ}
def weave (A F : T → Type) : ((Σ t, A t) ⊕ (Σ t, F t)) ≃ (Σ t, A t ⊕ F t) where
  toFun := Sum.elim (fun i => ⟨i.fst,.inl i.snd⟩) (fun i => ⟨i.fst,.inr i.snd⟩)
  invFun i := Sum.elim (fun j => .inl ⟨i.fst,j⟩) (fun j => .inr ⟨i.fst,j⟩) i.snd
  left_inv := by rintro (⟨_,_⟩|⟨_,_⟩) <;> rfl
  right_inv := by rintro ⟨_,_|_⟩ <;> rfl

def Same.weaveRows (X : ∀ t, Space K Ω (A t)) (Y : ∀ t, Space K Ω (F t)) :
    Same ((Space.family X).plus (Space.family Y)) (Space.family fun t => (X t).plus (Y t)) where
  e := weave A F
  ord := by rintro ω (i|i) <;> rfl
  face := by
    rintro ω (⟨t,i⟩|⟨t,i⟩) (⟨k,j⟩|⟨k,j⟩) <;> by_cases he : t = k
    all_goals try subst k
    all_goals simp [weave,Space.plus,Space.family,blockDiagonal'_apply', *]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Parallel composition with a shared bound for all coordinate maps.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {T : Type} [Fintype T] [DecidableEq T] {A F : T → Type}
  [∀ t, Fintype (A t)] [∀ t, DecidableEq (A t)]
  [∀ t, Fintype (F t)] [∀ t, DecidableEq (F t)]
  {c : ∀ t, A t → ℕ} {d : ∀ t, F t → ℕ}
variable {Ω : Type} {D : ℝ} {X : ∀ t, Space K Ω (A t)}
   {Y : ∀ t, Space K Ω (F t)} {y : ∀ t, F t → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p c : T → ℝ}
lemma Runs.many {w : ℝ} (h : ∀ t, Runs ι₀ ρ (X t) (Y t) (p t) (c t) D)
    (hd : 1 ≤ D) (hw : 0 ≤ w) (ht : (Fintype.card T:ℝ) ≤ exp w) :
    Runs ι₀ ρ (Space.family X) (Space.family Y) (∑ t, p t) (∑ t, c t) (D+w) := by
  let B := fun t => (h t).some
  let P := fun t => (B t).P
  let R := fun t => (B t).R
  let a := ((Same.refl (Space.family X)).pair (Deck.pieces K P)).trans (Same.weaveRows ..)
  let b := ((Same.refl (Space.family Y)).pair (Deck.pieces K R)).trans (Same.weaveRows ..)
  let s : (Deck.gather R).I → ℤ := whole fun t => (B t).stamp
  have he : ∀ i, whole (fun t => label (F t) (B t).stamp) (b.e i) = label (Σ t, F t) s i := by
    rintro (i|i) <;> rfl
  let U := Step.many (fun t => (B t).act)
  refine ⟨⟨Deck.gather P,Deck.gather R,s,
    (U.weaken (le_add_of_nonneg_right hw)).pull a b ?_,by linarith,?_,?_,?_⟩⟩
  · intro i j hij
    exact (he i).le.trans (hij.trans (he j).ge)
  · rw [Fintype.card_sigma,Nat.cast_sum,Deck.count_gather,← sum_add_distrib,exp_add]
    apply le_trans (sum_le_sum (fun t _ => (B t).size))
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left ht (exp_pos _).le
  · rw [Deck.count_gather]
    exact sum_le_sum fun t _ => (B t).amount
  rw [Deck.total_gather,Deck.total_gather,← sum_add_distrib]
  exact sum_le_sum fun t _ => (B t).cost

end OrderTriple.Exchange
end
