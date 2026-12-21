import Conjectures.Erdos.Oai14OrderTriple.Volume
import Conjectures.Erdos.Oai14Beal.JetsPart03

/-
SPDX-License-Identifier: Apache-2.0
Reduction modulo a single parameter. Clear a row by column
operations of determinant one after a permutation of the columns.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField Real
open scoped Classical Matrix

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {κ β : Type} {U : P.Space κ} {s : Slot p K} {m n : ℕ}

def sweep (x : Fin (n+1) → P.R) : Matrix (Fin (n+1)) (Fin (n+1)) P.R :=
  1 - Matrix.of fun i j => if i = 0 then x j else 0

lemma det_sweep {x : Fin (n+1) → P.R} (hx : x 0 = 0) : (sweep (P:=P) x).det = 1 := by
  have hu : (sweep (P:=P) x).IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [sweep,show i ≠ 0 from (lt_of_le_of_lt (Fin.zero_le _) h).ne',h.ne']
  rw [Matrix.det_of_isUpperTriangular hu]
  refine Finset.prod_eq_one fun i _ => ?_
  by_cases hi : i = 0 <;> simp [sweep,hi,hx]

lemma mul_sweep (M : Matrix (Fin (n+1)) (Fin (n+1)) P.R) (x : Fin (n+1) → P.R) (i j) :
    (M * sweep (P:=P) x) i j = M i j - M i 0*x j := by
  rw [sweep,mul_sub,mul_one,Matrix.sub_apply,Matrix.mul_apply]
  simp [mul_ite]

lemma sweep_det (s : Slot p K) (M : Matrix (Fin (n+1)) (Fin (n+1)) P.R)
    (h : ∀ j, j ≠ 0 → P.ev s (M 0 j) = 0) :
    P.ev s M.det =
      P.ev s (M 0 0) * P.ev s (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero,map_sum,Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simp
  intro j _ hj
  simp only [map_mul,h j hj,mul_zero,zero_mul]

lemma pivot_column (M : Matrix (Fin (n+1)) (Fin (n+1)) P.R) (h : P.ev s M.det ≠ 0) :
    ∃ B : Matrix (Fin (n+1)) (Fin (n+1)) P.R, ∃ x : Fin (n+1) → P.R,
      x 0 = 0 ∧ (∀ j, j ≠ 0 → P.ev s ((B * sweep (P:=P) x) 0 j) = 0) ∧
      ‖P.ev s B.det‖ = ‖P.ev s M.det‖ ∧ ∀ j, ∃ l, ∀ i, B i j = M i l := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun j => ‖P.ev s (M 0 j)‖) Finset.univ_nonempty
  let e := Equiv.swap 0 j
  let B := M.submatrix id e
  have h₀ : B 0 0 = M 0 j := by simp [B,e]
  have hn : P.ev s (B 0 0) ≠ 0 := by
    rw [h₀]
    intro he
    have hz (k) : P.ev s (M 0 k) = 0 :=
      norm_le_zero_iff.mp ((hj k (Finset.mem_univ _)).trans_eq (by rw [he,norm_zero]))
    apply h
    rw [Matrix.det_succ_row_zero,map_sum]
    exact Finset.sum_eq_zero fun k _ => by simp [hz]
  let x (k : Fin (n+1)) := if k = 0 then 0 else
    P.teich s.1 (P.ev s (B 0 k) / P.ev s (B 0 0))
  refine ⟨B,x,by simp [x],?_,?_,fun k => ⟨e k,fun _ => rfl⟩⟩
  · intro k hk
    have hx : ‖P.ev s (B 0 k) / P.ev s (B 0 0)‖ ≤ 1 := by
      rw [norm_div]
      apply (div_le_one (norm_pos_iff.mpr hn)).mpr
      rw [h₀]; exact hj (e k) (Finset.mem_univ _)
    rw [mul_sweep,map_sub,map_mul,show x k = _ from ite_eq_right hk,
      P.ev_teich _ s.2 _ hx,mul_div_cancel₀ _ hn,sub_self]
  unfold B
  rw [Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h'|h' <;> simp [h']

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
A square matrix supplies a chain on its cokernel at a single
layer. The chain costs the valuation of its determinant.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField Real
open scoped Classical Matrix

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {κ β : Type} {U : P.Space κ} {s : Slot p K} {m n : ℕ}

lemma steps_finite (hs : s.1 ≤ m) (v : Fin n → κ → P.R)
    (M : Matrix (Fin n) (Fin n) P.R) (hn : P.ev s M.det ≠ 0)
    (hk : ∀ i, P.eta s • v i ∈ U)
    (hy : ∀ j, (∑ i,M i j • v i) ∈ U) :
    P.Steps m U (U ⊔ Submodule.span P.R (Set.range v)) (P.w s M.det) := by
  induction n with
  | zero =>
    rw [Matrix.det_fin_zero,show P.w s 1 = 0 by simp [w]]
    exact .start (sup_le le_rfl (Submodule.span_le.mpr (by rintro _ ⟨i,_⟩; exact Fin.elim0 i)))
  | succ n ih =>
    obtain ⟨B,x,hx,hb,he,hp⟩ := pivot_column M hn
    let A := B * sweep (P:=P) x
    let D := A.submatrix Fin.succ Fin.succ
    have hd : ‖P.ev s M.det‖ = ‖P.ev s (A 0 0 * D.det)‖ := by
      have ht : A.det = B.det := by unfold A; rw [Matrix.det_mul,det_sweep hx,mul_one]
      rw [← he,← ht,sweep_det s A hb,map_mul]
    have hf : P.ev s (A 0 0 * D.det) ≠ 0 :=
      norm_ne_zero_iff.mp (hd.symm.trans_ne (norm_ne_zero_iff.mpr hn))
    rw [map_mul] at hf
    have hB (j) : (∑ i,B i j • v i) ∈ U := by
      obtain ⟨l,hl⟩ := hp j
      simp_rw [hl]; exact hy l
    have hA (j) : A 0 j • v 0 + ∑ i : Fin n, A i.succ j • v i.succ ∈ U := by
      rw [← Fin.sum_univ_succ (fun i => A i j • v i)]
      have ht := U.sub_mem (hB j) (U.smul_mem (x j) (hB 0))
      rw [Finset.smul_sum,← Finset.sum_sub_distrib] at ht
      simp only [A,mul_sweep,sub_smul,mul_comm _ (x j),mul_smul]
      exact ht
    have hD (j : Fin n) : (∑ i,D i j • v i.succ) ∈ U := by
      obtain ⟨z,hz⟩ := (P.ker s (A 0 j.succ)).mp (hb _ (Fin.succ_ne_zero j))
      have hm : A 0 j.succ • v 0 ∈ U := by
        rw [hz,mul_comm,mul_smul]
        exact U.smul_mem _ (hk _)
      exact (U.add_mem_iff_right hm).mp (hA j.succ)
    let S := Submodule.span P.R (Set.range fun i : Fin n => v i.succ)
    have hi := ih (fun i => v i.succ) D (right_ne_zero_of_mul hf) (fun i => hk i.succ) hD
    have hl : A 0 0 • v 0 ∈ U ⊔ S := by
      have hm : (∑ i : Fin n,A i.succ 0 • v i.succ) ∈ S :=
        S.sum_mem fun i _ => S.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
      exact ((U ⊔ S).add_mem_iff_left (Submodule.mem_sup_right hm)).mp
        (Submodule.mem_sup_left (hA 0))
    have hw : P.w s M.det = P.w s (A 0 0 * D.det) := by rw [w,w,hd]
    rw [hw,P.w_mul (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf),add_comm (P.w s (A 0 0))]
    refine hi.step (v 0) s hs _ (left_ne_zero_of_mul hf) (Submodule.mem_sup_left (hk _)) hl ?_
    refine sup_le (le_sup_left.trans le_sup_left) (Submodule.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    | succ i =>
      exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨i,rfl⟩))

lemma steps_matrix [Fintype β] [DecidableEq β] (hs : s.1 ≤ m) (v : β → κ → P.R)
    (M : Matrix β β P.R) (hn : P.ev s M.det ≠ 0)
    (hk : ∀ i, P.eta s • v i ∈ U) (hy : ∀ j, (∑ i,M i j • v i) ∈ U) :
    P.Steps m U (U ⊔ Submodule.span P.R (Set.range v)) (P.w s M.det) := by
  let e := (Fintype.equivFin β).symm
  let H := M.submatrix e e
  have he : H.det = M.det := Matrix.det_submatrix_equiv_self e M
  have hv : Set.range (v ∘ e) = Set.range v := by rw [Set.range_comp,e.surjective.range_eq,Set.image_univ]
  rw [← he,← hv]
  apply steps_finite hs _ _ (he ▸ hn) (fun _ => hk _)
  intro j
  have hx := hy (e j)
  rw [← Equiv.sum_comp e] at hx
  exact hx

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
Read the change of basis one level at a time. At level l the
only active rows are those with more than l layers at that slot.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField Real
open scoped Classical Matrix

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {κ β : Type} {U : P.Space κ} {s : Slot p K} {m n : ℕ}

variable [Fintype κ] {a : κ → Slot p K} {q : κ → ℕ} {H : Matrix κ κ P.R} {l : ℕ}

abbrev Active (a : κ → Slot p K) (q : κ → ℕ) (s : Slot p K) (l : ℕ) :=
  {i // a i = s ∧ l < q i}

def level {R : Type} (a : κ → Slot p K) (q : κ → ℕ) (s : Slot p K) (l : ℕ)
    (H : Matrix κ κ R) : Matrix (Active a q s l) (Active a q s l) R :=
  H.submatrix Subtype.val Subtype.val

def detWeight (P : Prism p K) (a : κ → Slot p K) (q : κ → ℕ)
    (H : Matrix κ κ P.R) (s : Slot p K) (l : ℕ) :=
  P.w s (level a q s l H).det

structure Preserves (P : Prism p K) (a : κ → Slot p K) (q : κ → ℕ)
    (H : Matrix κ κ P.R) : Prop where
  slot (i j) : H i j ≠ 0 → a i = a j
  order (i j) : H i j ≠ 0 → q i ≤ q j
  det (s : Slot p K) (l : ℕ) : P.ev s (level a q s l H).det ≠ 0

omit [Fintype κ] in
lemma has_one (P : Prism p K) (a : κ → Slot p K) (q : κ → ℕ) (i : κ) :
    Pi.single i (P.eta (a i)^q i) ∈ P.relations a q := by
  intro k
  by_cases h : k = i
  · subst k; rw [Pi.single_eq_same]
  rw [Pi.single_eq_of_ne h]; exact dvd_zero _

lemma linear_sum (R : Type) [CommRing R] (x : κ → R) (r : R) :
    (∑ i,x i • (Pi.single i r : κ → R)) = r • x := by
  ext k
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · simp [mul_comm]
  intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]

lemma Preserves.one (h : P.Preserves a q H) (s : Slot p K) (l : ℕ)
    (hz : P.relations a q ≤ U) (hu : H.mulVecLin.range ≤ U) (j : Active a q s l) :
    (∑ i : Active a q s l, level a q s l H i j •
      (Pi.single i.val (P.eta s ^ l) : κ → P.R)) ∈ U := by
  let f (i : κ) := H i j.val • (Pi.single i (P.eta s ^ l) : κ → P.R)
  have hc : (∑ i, f i) ∈ U := by
    have he : (∑ i, f i) = (P.eta s ^ l) • H.col j.val :=
      linear_sum _ (H.col j.val) _
    rw [he]
    exact U.smul_mem _ (hu ⟨_,Matrix.mulVec_single_one H j.val⟩)
  let b (i : κ) := a i = s ∧ l < q i
  have ht : (∑ i : {i // ¬ b i}, f i.val) ∈ U := by
    refine U.sum_mem fun i _ => ?_
    by_cases he : H i.val j.val = 0
    · simp [f,he]
    have ha := (h.slot _ _ he).trans j.property.1
    have hq : q i.val ≤ l := le_of_not_gt (fun e => i.property ⟨ha,e⟩)
    refine U.smul_mem _ (hz ?_)
    intro k
    by_cases hk : k = i.val
    · subst k; rw [Pi.single_eq_same,ha]; exact pow_dvd_pow _ hq
    rw [Pi.single_eq_of_ne hk]; exact dvd_zero _
  rw [← Fintype.sum_subtype_add_sum_subtype b f] at hc
  exact (U.add_mem_iff_left ht).mp hc

lemma Preserves.step (h : P.Preserves a q H) (hs : s.1 ≤ m)
    (hz : P.relations a q ≤ U) (hu : H.mulVecLin.range ≤ U)
    (hk : ∀ i, a i = s → Pi.single i (P.eta s^(l+1)) ∈ U) :
    ∃ V ≥ U, P.Steps m U V (P.detWeight a q H s l) ∧
      ∀ i, a i = s → Pi.single i (P.eta s^l) ∈ V := by
  let v (i : Active a q s l) := (Pi.single i.val (P.eta s^l) : κ → P.R)
  have hn (i) : P.eta s • v i ∈ U := by
    unfold v; rw [← Pi.single_smul,smul_eq_mul,← pow_succ']
    exact hk i.val i.property.1
  refine ⟨_,le_sup_left,steps_matrix hs v _ (h.det s l) hn (h.one s l hz hu),fun i hi => ?_⟩
  by_cases hl : l < q i
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨i,hi,hl⟩,rfl⟩)
  refine Submodule.mem_sup_left (hz ?_)
  intro k
  by_cases he : k = i
  · subst k; rw [Pi.single_eq_same,hi]; exact pow_dvd_pow _ (le_of_not_gt hl)
  rw [Pi.single_eq_of_ne he]; exact dvd_zero _

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
Summing the single-layer estimates gives the cost of a change
preserving the order filtration, for arbitrary multiplicities.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField Real
open scoped Classical Matrix

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {κ β : Type} {U : P.Space κ} {s : Slot p K} {m n : ℕ}

variable [Fintype κ] {a : κ → Slot p K} {q : κ → ℕ} {H : Matrix κ κ P.R} {l : ℕ}

def changeWeight (P : Prism p K) (a : κ → Slot p K) (q : κ → ℕ) (H : Matrix κ κ P.R)
    (S : Finset (Slot p K)) (n : ℕ) :=
  ∑ t ∈ S, ∑ l ∈ Finset.range n, P.detWeight a q H t l

lemma Preserves.descent (h : P.Preserves a q H) (hs : s.1 ≤ m)
    (hz : P.relations a q ≤ U) (hu : H.mulVecLin.range ≤ U)
    (hk : ∀ i, a i = s → Pi.single i (P.eta s^n) ∈ U) :
    ∃ V ≥ U, P.Steps m U V (∑ l ∈ Finset.range n, P.detWeight a q H s l) ∧
      ∀ i, a i = s → Pi.single i (1:P.R) ∈ V := by
  induction n generalizing U with
  | zero => rw [Finset.range_zero,Finset.sum_empty]; exact ⟨U,le_rfl,.start le_rfl,by simpa using hk⟩
  | succ n ih =>
    obtain ⟨V,hV,hv,hk'⟩ := h.step hs hz hu hk
    obtain ⟨W,hW,hw,hw'⟩ := ih (hz.trans hV) (hu.trans hV) hk'
    rw [Finset.sum_range_succ,add_comm]
    exact ⟨W,hV.trans hW,hv.comp hw,hw'⟩

lemma Preserves.many (h : P.Preserves a q H) {S : Finset (Slot p K)}
    (hs : ∀ s ∈ S, s.1 ≤ m) (hn : ∀ i,q i ≤ n)
    (hz : P.relations a q ≤ U) (hu : H.mulVecLin.range ≤ U) :
    ∃ V ≥ U, P.Steps m U V (P.changeWeight a q H S n) ∧
      ∀ i, a i ∈ S → Pi.single i (1:P.R) ∈ V := by
  induction S using Finset.induction_on with
  | empty =>
    rw [changeWeight,Finset.sum_empty]
    exact ⟨U,le_rfl,.start le_rfl,by simp⟩
  | insert t S ht ih =>
    obtain ⟨V,hV,hv,hk⟩ := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
    have hi (i) (he : a i = t) : Pi.single i (P.eta t^n) ∈ V := by
      refine hV (hz ?_)
      intro k
      by_cases hk : k = i
      · subst k; rw [Pi.single_eq_same,he]; exact pow_dvd_pow _ (hn _)
      rw [Pi.single_eq_of_ne hk]; exact dvd_zero _
    obtain ⟨W,hW,hw,hw'⟩ :=
      h.descent (hs t (Finset.mem_insert_self ..)) (hz.trans hV) (hu.trans hV) hi
    rw [changeWeight,Finset.sum_insert ht,add_comm]
    refine ⟨W,hV.trans hW,hv.comp hw,fun i h' => ?_⟩
    exact (Finset.mem_insert.mp h').elim (hw' i) (fun z => hW (hk i z))

lemma Preserves.steps (h : P.Preserves a q H) {S : Finset (Slot p K)}
    (hs : ∀ s ∈ S, s.1 ≤ m) (hn : ∀ i,q i ≤ n) (ha : ∀ i,a i ∈ S) :
    P.Steps m (P.relations a q ⊔ H.mulVecLin.range) ⊤ (P.changeWeight a q H S n) := by
  obtain ⟨V,_,hv,hk⟩ := h.many hs hn (le_sup_left (b:=H.mulVecLin.range)) le_sup_right
  refine hv.weaken ?_ le_rfl
  intro x _
  have h' := V.sum_mem (t:=Finset.univ) (fun i _ => V.smul_mem (x i) (hk i (ha i)))
  rwa [linear_sum,one_smul] at h'

lemma Preserves.det_product (h : P.Preserves a q H) (s : Slot p K) (n : ℕ) :
    P.w s (∏ l ∈ Finset.range n, (level a q s l H).det) =
      ∑ l ∈ Finset.range n, P.detWeight a q H s l := P.w_prod _ _ _ (fun j _ => h.det s j)

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
Matrix multiplication and the order-preserving property on
products of jet probes.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Coeff
variable {R : Type} [CommRing R] {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
  (C : Coeff u R X)

omit [∀ i, Finite (X i)] [Fintype κ] in
lemma sum_rep (s : Finset κ) (a : κ → R) :
    ∀ᶠ i in u, C.rep (∑ j ∈ s,a j) i = ∑ j ∈ s,C.rep (a j) i := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact C.zero
  | insert j s hj ih =>
    filter_upwards [ih,C.add (a j) (∑ k ∈ s,a k)] with i hi ha
    rw [Finset.sum_insert hj,ha,hi,Finset.sum_insert hj]

lemma array_mul (Q : BProbe L I (Vec X κ)) (A : Matrix κ α R) (B : Matrix α β R) :
    Q.pull (C.array (A*B).col) = (Q.pull (C.array A.col)).pull (C.array B.col) := by
  rw [pull_pull]
  refine pull_congr _ ?_
  have he : ∀ᶠ i in u, ∀ k j,
      C.rep ((A*B) k j) i = ∑ l, C.rep (A k l) i * C.rep (B l j) i := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun j => ?_
    have hh : ∀ᶠ i in u, ∀ l, C.rep (A k l * B l j) i =
        C.rep (A k l) i * C.rep (B l j) i := eventually_all.mpr fun _ => C.mul .. 
    filter_upwards [C.sum_rep Finset.univ (fun l => A k l*B l j),hh] with i hi h
    rw [Matrix.mul_apply,hi]; exact Finset.sum_congr rfl fun _ _ => h _
  filter_upwards [he] with i hi x
  ext k
  simp only [AddMonoidHom.comp_apply,array_apply,Matrix.col_apply,hi,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

lemma array_le (P : BProbe L I (Vec X κ)) (A : α → κ → R) (Q : α → BProbe L I X)
    (h : ∀ j, P.pull (C.col (A j)) ≤ Q j) :
    P.pull (C.array A) ≤ product Q := by
  let f (j : α) := fun i => (C.col (A j) i).comp (pick X j i)
  have he : C.array A = ∑ j,f j := by
    funext i; rw [Finset.sum_apply]; rfl
  rw [he]
  suffices hh : ∀ s : Finset α, P.pull (∑ j ∈ s, f j) ≤ product Q from hh _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,pull_zero]; exact bot_le
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    refine (pull_add_le P _ _).trans (sup_le ?_ ih)
    unfold f
    rw [← pull_pull]
    exact (pull_mono _ (h _)).trans (Finset.le_sup (f:=fun i => (Q i).pull (pick X i))
      (Finset.mem_univ j))

end Coeff

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {H : Matrix κ κ P.R} {g : Strip b} {D : Band}

lemma pull_filtered (h : P.Preserves s q H) (hq : ∀ i, 2*q i ≤ b.n) (g : Strip b) :
    (T.jets I s q g).pull (T.C.array H.col) ≤ T.jets I s q g := by
  refine T.C.array_le _ _ _ fun j => ?_
  rw [jets,Coeff.product_col]
  refine Finset.sup_le fun i _ => ?_
  by_cases he : H i j = 0
  · rw [Matrix.col_apply,he,Coeff.star_zero]
    exact bot_le
  exact (T.C.star_le (T.stable_jet I _ _ _) _).trans (by
    rw [h.slot i j he]
    exact T.jet_incr I _ (h.order i j he) (by have := hq j; omega) g)

lemma change_rows (h : P.Preserves s q H)
    (hs : ∀ i, (s i).1 ≤ b.shifts) (hq : ∀ i, 2*q i ≤ b.n)
    {S : Finset (Slot p K)} {n : ℕ}
    (hv : ∀ t ∈ S,t.1 ≤ b.shifts) (hn : ∀ i,q i ≤ n) (ha : ∀ i,s i ∈ S)
    (hg : g.On D) (A : Matrix κ α P.R) :
    ((T.jets I s q g).pull (T.C.array A.col)).cap ≤
      ((T.jets I s q g).pull (T.C.array (H*A).col)).cap + D.width * P.changeWeight s q H S n := by
  have hc := h.steps hv hn ha
  rw [Matrix.range_mulVecLin] at hc
  have hl := T.target_lower I hs hq H.col hc hg
  have ht := pull_loss_mono (T.C.array A.col) (T.pull_filtered I h hq g)
  rw [T.jets_cap I hs hq] at ht
  rw [T.C.array_mul]
  linarith only [ht,hl]

end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
Once the gap to an earlier block exceeds the finite pivot sum,
its columns belong to the leading image modulo the final orders.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField Real
open scoped Classical Matrix

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {κ β : Type} {U : P.Space κ} {s : Slot p K} {m n : ℕ}

def Comparable (P : Prism p K) : Prop :=
  ∀ (u v : P.R), P.isTeich u → P.isTeich v → ∀ i, P.ev i u ≠ 0 →
    P.ev i v ≠ 0 → P.w i u ≤ P.w i v → u ∣ v

lemma comparable [IsGalois ℚ K] (F : Fontaine p) :
    (F.prism K).Comparable := by
  rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ ⟨m,σ⟩ hn hn' hw
  let P := F.prism K
  have h₁ : P.isTeich (F.incl K x) := ⟨x,hx,rfl⟩
  have h₂ : P.isTeich (F.incl K y) := ⟨y,hy,rfl⟩
  rw [P.teich_w h₁ (m,σ) (0,σ),P.teich_w h₂ (m,σ) (0,σ)] at hw
  have nz (z : F.A) (hz : z ∈ F.T) (h : F.ev m σ (F.incl K z) ≠ 0) : F.θ z ≠ 0 := by
    intro e
    exact h (by rw [F.T_zero_of hz e,map_zero,map_zero])
  change -log ‖F.ev 0 σ (F.incl K x)‖ / (p.val:ℝ)^0 ≤
    -log ‖F.ev 0 σ (F.incl K y)‖ / (p.val:ℝ)^0 at hw
  rw [F.ev_incl,F.ev_incl,F.atShift_T _ hx,F.atShift_T _ hy,pow_zero,pow_zero,
    pow_one,pow_one,div_one,div_one,neg_le_neg_iff] at hw
  exact map_dvd (F.incl K) (F.T_dvd hx hy ((log_le_log_iff
    (norm_pos_iff.mpr (nz y hy hn')) (norm_pos_iff.mpr (nz x hx hn))).mp hw))

variable {a : κ → Slot p K} {q : κ → ℕ} {l : ℕ} {d : ℝ}
lemma Stair.absorb (h : P.Stair m (P.relations a q) ⊤ U l d)
    (hc : P.Comparable) {v : P.R} (hv : P.isTeich v) (hn : v ≠ 0)
    (hw : ∀ i, d ≤ P.w i v) (x : κ → P.R) (hx : ∀ i, v ∣ x i) : x ∈ U := by
  obtain ⟨t,ht,htn,htw,hU⟩ := h.sat
  let i : Slot p K := (0, Classical.ofNonempty)
  have hd := hc t v ht hv i (htn _) (P.teich_ne hv hn _) ((htw _).trans_le (hw _))
  choose y hy using fun k => hd.trans (hx k)
  exact (show x = t • y from funext hy).symm ▸ hU y Submodule.mem_top

def Accepts (P : Prism p K) (d : ℝ) (x : κ → P.R) : Prop :=
  ∃ v, P.isTeich v ∧ v ≠ 0 ∧ (∀ i, d ≤ P.w i v) ∧ ∀ k, v ∣ x k

lemma Stair.accept (h : P.Stair m (P.relations a q) ⊤ U l d)
    (hc : P.Comparable) {x : κ → P.R} (hx : P.Accepts d x) : x ∈ U := by
  obtain ⟨_,hv,hn,hw,hd⟩ := hx
  exact h.absorb hc hv hn hw x hd

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
A matrix of readings is a join over its rows. Upper bounds add
across blocks, and any sufficiently shifted columns are absorbed.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Coeff
variable {R : Type} [CommRing R] {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
  (C : Coeff u R X)

def vectorForm (a : α → R) (i : ι) : Vec X α i →+ X i :=
  ∑ j,(C.act (a j) i).comp (pick X j i)

omit [∀ i, Finite (X i)] in
lemma vectorForm_eval (a : α → R) (i : ι) (x : Vec X α i) :
    C.vectorForm a i x = ∑ j,C.rep (a j) i*x j := by
  exact map_sum (AddMonoidHom.eval x) (fun j => (C.act (a j) i).comp (pick X j i)) _

lemma product_array (Q : κ → BProbe L I X) (A : α → κ → R) :
    (product Q).pull (C.array A) =
      Finset.univ.sup fun k => (Q k).pull (C.vectorForm fun j => A j k) := by
  rw [product,pull_finset_sup]
  refine Finset.sup_congr rfl fun k _ => ?_
  rw [pull_pull]
  exact pull_congr _ (Eventually.of_forall fun i x => (C.array_apply A i x k).trans
    (C.vectorForm_eval _ _ x).symm)

end Coeff

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band} {d : ℝ}

lemma cap_groups {δ : Type} [Fintype δ] {γ : δ → Type} [∀ k, Fintype (γ k)]
    (A : α → κ → P.R) (f : ∀ k, γ k → κ) (hf : ∀ i, ∃ k j, f k j = i) :
    ((T.jets I s q g).pull (T.C.array A)).cap ≤
    ∑ k, ((T.jets I (s ∘ f k) (q ∘ f k) g).pull (T.C.array fun j => A j ∘ f k)).cap := by
  let Q := fun k => (T.jets I (s ∘ f k) (q ∘ f k) g).pull (T.C.array fun j => A j ∘ f k)
  refine (cap_mono ?_).trans (cap_finset_sup_le Finset.univ Q)
  rw [jets,T.C.product_array]
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨k,j,rfl⟩ := hf i
  refine le_trans ?_ (Finset.le_sup (f:=Q) (Finset.mem_univ k))
  dsimp only [Q]
  rw [jets,T.C.product_array]
  exact Finset.le_sup (f:=fun a => (T.jet I ((s ∘ f k) a) ((q ∘ f k) a) g).pull
    (T.C.vectorForm (fun l => (A l ∘ f k) a))) (Finset.mem_univ j)

lemma leading_cost (hs : ∀ i, (s i).1 ≤ b.shifts) (hq : ∀ i, 2*q i ≤ b.n)
    (hc : P.Comparable) {B : Matrix κ β P.R} (hB : P.Full s B)
    (hr : P.Route s B.mulVecLin.range q 0 d) :
    ∃ D₀ ≥ d, ∀ {g : Strip b} {D : Band}, g.High D D₀ →
      ∀ (A : α → κ → P.R), (∀ j, A j ∈ B.mulVecLin.range ∨ P.Accepts D₀ (A j)) →
      ((T.jets I s q g).pull (T.C.array A)).cap ≤ (∑ i,(q i:ℝ))*g.area-D.width*d := by
  obtain ⟨d',hd,ht⟩ := hr.matrix hs hB
  refine ⟨d',hd,fun {g D} hg A hA => ?_⟩
  have hu (j) : A j ∈ P.relations s q ⊔ B.mulVecLin.range :=
    (hA j).elim Submodule.mem_sup_right (ht.accept hc)
  exact (T.target_bound I hs hq ht hg A hu).trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hd D.width_pos.le) _)

end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
For a single scalar input, the route contribution is the
quadratic contact form, including arbitrary multiplicities.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField Real
open scoped Classical Matrix

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {κ β : Type} {U : P.Space κ} {s : Slot p K} {m n : ℕ}

variable {a : κ → Slot p K} {q : κ → ℕ} {H : Matrix κ κ P.R} {l : ℕ}

lemma eta_powers {S : Finset κ} (hi : Function.Injective a) {x : P.R}
    (hx : ∀ i ∈ S, P.eta (a i)^q i ∣ x) :
    ∏ i ∈ S, P.eta (a i)^q i ∣ x := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp
  | insert i S hm ih =>
    obtain ⟨y,rfl⟩ := hx i (Finset.mem_insert_self ..)
    rw [Finset.prod_insert hm]
    refine mul_dvd_mul_left _ (ih fun k hk => ?_)
    have hn : P.ev (a k) (P.eta (a i)^q i) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero _ (P.ev_eta_ne (hi.ne (by rintro rfl; contradiction)))
    exact cancel_scale hn (hx k (Finset.mem_insert_of_mem hk))

def ones (P : Prism p K) (κ : Type) : Matrix κ Unit P.R := Matrix.of fun _ _ => 1

lemma ones_full (P : Prism p K) (hi : Function.Injective a) : P.Full a (P.ones κ) := by
  intro i
  refine ⟨fun _ => 1,by simp [ones,Matrix.mulVec,dotProduct],
    fun k he hn => (hn (hi he)).elim⟩

variable [Fintype κ]

lemma ones_claim (P : Prism p K) (hi : Function.Injective a) (q : κ → ℕ) (i : κ) :
    P.Claim a (P.ones κ).mulVecLin.range q i (P.interaction a (count q) i) := by
  rintro _ ⟨x,rfl⟩ hz z he hn
  have hx (k) : (P.ones κ).mulVecLin x k = x () := by
    change (P.ones κ *ᵥ x) k = _
    simp [ones,Matrix.mulVec,dotProduct]
  rw [hx] at he
  let S := Finset.univ.erase i
  have hd (j) (hj : j ∈ S) : P.eta (a j)^q j ∣ z := by
    have hn' : P.ev (a j) (P.eta (a i)^q i) ≠ 0 := by
      rw [map_pow]; exact pow_ne_zero _ (P.ev_eta_ne (hi.ne (Finset.mem_erase.mp hj).1))
    exact cancel_scale hn' (by rw [← he,← hx j]; exact hz j)
  obtain ⟨y,hy⟩ := eta_powers hi hd
  have hp (k) (hk : k ∈ S) : P.ev (a i) (P.eta (a k)^q k) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero _ (P.ev_eta_ne (hi.ne (Finset.mem_erase.mp hk).1.symm))
  rw [hy,map_mul] at hn
  rw [hy,P.w_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),P.w_prod _ _ _ hp]
  refine le_add_of_le_of_nonneg (le_of_eq ?_) (P.w_nonneg ..)
  have hh := Finset.sum_erase_add Finset.univ (fun k => count q k * P.link (a i) (a k))
    (Finset.mem_univ i)
  rw [P.link_self,mul_zero,add_zero] at hh
  simp only [P.w_pow]
  exact hh.symm

lemma ones_tail (P : Prism p K) (hi : Function.Injective a) {t : κ → ℕ} (ht : t ≤ q) :
    P.Route a (P.ones κ).mulVecLin.range q t
      (P.quadratic a (count q) - P.quadratic a (count t)) := by
  by_cases he : t = q
  · rw [he,sub_self]; exact .finish
  have hex : ∃ i, t i < q i := by
    by_contra! hn; exact he (le_antisymm ht hn)
  obtain ⟨i,h⟩ := hex
  have hr := P.ones_tail hi (bump_le ht h)
  rw [P.quadratic_bump] at hr
  exact (Route.add h (P.ones_claim hi _ i) hr).lower (le_of_eq (by ring))
termination_by (∑ k,q k) - ∑ k,t k
decreasing_by
  have ha := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => bump_le ht h k)
  rw [sum_bump] at ha ⊢
  omega

lemma ones_route (P : Prism p K) (hi : Function.Injective a) (q : κ → ℕ) :
    P.Route a (P.ones κ).mulVecLin.range q 0 (P.quadratic a (count q)) := by
  simpa only [count_zero,quadratic_zero,sub_zero] using
    P.ones_tail hi (show 0 ≤ q from fun _ => Nat.zero_le _)

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
The correction by a diagonal matrix splits into independent
coordinate kernels, including when the coordinates have different depths.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Coeff
variable {R : Type} [CommRing R] {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
  (C : Coeff u R X)

lemma array_one [DecidableEq κ] (Q : BProbe L I (Vec X κ)) :
    Q.pull (C.array (1 : Matrix κ κ R).col) = Q := by
  refine (pull_congr Q (g:=fun i => AddMonoidHom.id (Vec X κ i)) ?_).trans (pull_id _)
  filter_upwards [C.zero,C.one] with i h₀ h₁ x
  ext k
  simp only [array_apply,Matrix.col_apply,AddMonoidHom.id_apply]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · simp [h₁]
  intro j _ hj; simp [hj.symm,h₀]

lemma diagonal_product [DecidableEq κ] (Q : κ → BProbe L I X) (a : κ → R) :
    (product Q).pull (C.array (Matrix.diagonal a).col) =
      product (fun j => C.star (a j) (Q j)) := by
  rw [product_array,product]
  refine Finset.sup_congr rfl fun j _ => ?_
  rw [star,pull_pull]
  refine pull_congr _ ?_
  filter_upwards [C.zero] with i h₀ x
  rw [vectorForm_eval,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [Matrix.col_apply,Matrix.diagonal_apply_eq]; rfl
  intro k _ hk
  rw [Matrix.col_apply,Matrix.diagonal_apply_ne _ hk.symm,h₀,zero_mul]

lemma diagonal_kernel [DecidableEq κ] (Q : κ → BProbe L I X) (a : κ → R) :
    (product Q).correctBy (C.array (Matrix.diagonal a).col) =
      product (fun j => C.ker (a j) (Q j)) := by
  symm
  apply eq_of_cap_le
  · refine (le_correctBy _).mpr ⟨product_mono fun _ => C.ker_le _ _,?_⟩
    rw [diagonal_product]
    apply cap_eq_zero.mp
    simp [cap_product]
  rw [cap_correctBy,diagonal_product,cap_product,cap_product,cap_product,← Finset.sum_sub_distrib]
  simp only [cap_ker,loss,le_refl]

lemma product_stable (Q : BProbe L I X) (hQ : Q.Stable) (A : Matrix κ α R) :
    (product (fun _ : κ => Q)).pull (C.array A.col) ≤ product (fun _ : α => Q) := by
  refine C.array_le _ _ _ fun j => ?_
  rw [product_col]
  exact Finset.sup_le fun _ _ => C.star_le hQ _

lemma diagonal_bound [DecidableEq κ] {Q : BProbe L I (Vec X κ)} {R₀ : κ → BProbe L I X}
    {Y : κ → BProbe L I X} (h : Q ≤ product R₀) (a : κ → R)
    (hk : ∀ i, C.ker (a i) (R₀ i) ≤ Y i) :
    Q.defect (product Y) ≤ (Q.pull (C.array (Matrix.diagonal a).col)).cap := by
  let M := C.array (Matrix.diagonal a).col
  have hc := correctBy_le M Q
  have he : Q.correctBy M ≤ (product R₀).correctBy M :=
    (le_correctBy _).mpr ⟨hc.trans h,pull_correctBy ..⟩
  rw [show M = C.array (Matrix.diagonal a).col from rfl,C.diagonal_kernel] at he
  have hv := cap_mono (le_inf hc (he.trans (product_mono hk)))
  rw [cap_correctBy] at hv
  rw [defect_inf]
  exact sub_le_comm.mp hv

end Coeff

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
The conditional cost of aligned jets is bounded by the pull on
shifted columns. The flag matrix may be any integral basis.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

lemma low_kernel {a : P.R} (u : Slot p K) {f : Strip b}
    (ha : P.isTeich a) (hn : a ≠ 0) (hf : f ≤ g) (ho : g.On D)
    (hh : f.High D (P.w u a)) :
    T.C.ker a (T.F I g) ≤ T.F I f := by
  have hg : g.High D (P.w u a) :=
    ⟨ho,fun r hr => (hh.2 r hr).trans (mul_le_mul_of_nonneg_left (hf r) (D.mem_pos hr).le)⟩
  have he : T.C.ker a (T.F I f) = T.C.ker a (T.F I g) := by
    refine eq_of_cap_le (T.C.ker_mono _ (T.F_mono I hf)) ?_
    rw [Coeff.cap_ker,Coeff.cap_ker,Coeff.loss,Coeff.loss,
      T.star_F I u ha hn,T.star_F I u ha hn,T.cap_F,T.cap_F,T.cap_F,T.cap_F,
      ← mul_sub,← mul_sub,← mul_sub,← mul_sub,
      Strip.area_sub_tilt_eq hh (P.w_nonneg ..),Strip.area_sub_tilt_eq hg (P.w_nonneg ..)]
  rw [← he]
  exact T.C.ker_le _ _

lemma master_le (s : κ → Slot p K) (q : κ → ℕ) (g : Strip b) (A : Matrix κ α P.R) :
    (T.jets I s q g).pull (T.C.array A.col) ≤
      Coeff.product (fun _ : α => T.F I g) := by
  refine T.C.array_le _ _ _ fun j => T.jets_col I _ _ _ _

lemma diagonal_defect [DecidableEq α] (u : Slot p K) (ho : g.On D)
    (a : α → P.R) (ha : ∀ j, P.isTeich (a j)) (hn : ∀ j, a j ≠ 0)
    (f : α → Strip b) (hf : ∀ j,f j ≤ g) (hh : ∀ j,(f j).High D (P.w u (a j)))
    (A : Matrix κ α P.R) :
    ((T.jets I s q g).pull (T.C.array A.col)).defect (Coeff.product (fun j => T.F I (f j))) ≤
      ((T.jets I s q g).pull (T.C.array (A * Matrix.diagonal a).col)).cap := by
  rw [T.C.array_mul]
  exact T.C.diagonal_bound (T.master_le I _ _ _ _) a fun j =>
    T.low_kernel I u (ha j) (hn j) (hf j) ho (hh j)

lemma basis_defect [DecidableEq α] (u : Slot p K) (ho : g.On D)
    (a : α → P.R) (ha : ∀ j, P.isTeich (a j)) (hn : ∀ j, a j ≠ 0)
    (f : α → Strip b) (hf : ∀ j,f j ≤ g) (hh : ∀ j,(f j).High D (P.w u (a j)))
    (A : Matrix κ α P.R) {F B : Matrix α α P.R} (hB : B * F = 1) :
    ((T.jets I s q g).pull (T.C.array A.col)).defect
      ((Coeff.product (fun j => T.F I (f j))).pull (T.C.array F.col)) ≤
      ((T.jets I s q g).pull (T.C.array (A * B * Matrix.diagonal a).col)).cap := by
  have he := defect_pull_le (T.C.array F.col)
    ((T.jets I s q g).pull (T.C.array (A*B).col)) (Coeff.product (fun j => T.F I (f j)))
  rw [← T.C.array_mul,Matrix.mul_assoc,hB,Matrix.mul_one] at he
  exact he.trans (T.diagonal_defect I u ho a ha hn f hf hh _)

end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
Contact of a single scalar packet including inactive slots.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

open Prism

lemma mixed_pos (hs : ∀ i, (s i).1 ≤ b.shifts) (q : κ → ℕ) (g : Strip b) :
    T.mixed I Finset.univ s q g =
      T.mixed I (Finset.univ.filter fun i => 0 < q i) s q g := by
  refine le_antisymm (Finset.sup_le fun i hi => ?_) (Finset.sup_mono (Finset.filter_subset ..))
  by_cases h : 0 < q i
  · exact Finset.le_sup (f:=fun i => T.jet I (s i) (q i) g) (Finset.mem_filter.mpr ⟨hi,h⟩)
  rw [Nat.eq_zero_of_not_pos h,T.jet_zero I (hs _)]
  exact bot_le

lemma sum_orders (q : κ → ℕ) (d : κ → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => 0 < q i), (q i:ℝ) * d i = ∑ i,(q i:ℝ) * d i := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by
    by_cases h : 0 < q i
    · simp [h]
    simp [Nat.eq_zero_of_not_pos h]

lemma crossing_quadratic [LinearOrder κ] (P : Prism p K) (s : κ → Slot p K) (q : κ → ℕ) :
    P.crossing (Finset.univ.filter fun i => 0 < q i) s q = P.quadratic s (count q) := by
  let S := Finset.univ.filter fun i => 0 < q i
  let f (i j : κ) := (q i:ℝ) * ((q j:ℝ) * P.link (s i) (s j))
  have eq := pair_sum S f
    (fun i j => by dsimp [f]; rw [P.link_comm,mul_left_comm]) (fun i => by simp [f])
  unfold f S at eq
  simp_rw [← Finset.mul_sum, sum_orders] at eq
  rw [quadratic,bilinear]
  simp only [interaction,count]
  rw [eq,mul_div_cancel_left₀ _ two_ne_zero]
  simp only [crossing,Prism.link,w_pow,← Finset.mul_sum,sum_orders]

lemma cap_packet [LinearOrder κ] (hs : ∀ i, (s i).1 ≤ b.shifts)
    (hj : ∀ i, 2 * q i ≤ b.n) (inj : Function.Injective s)
    {a : P.R} (ha : ∀ i, P.ev (s i) a ≠ 0)
    (hg : g.High D (P.quadratic s (count q) + P.toll Finset.univ s q a)) :
    (T.C.star a (T.mixed I Finset.univ s q g)).cap =
      (∑ i, (q i : ℝ)) * g.area - D.width * (P.quadratic s (count q) + P.toll Finset.univ s q a) := by
  have ht : P.toll (Finset.univ.filter fun i => 0 < q i) s q a = P.toll Finset.univ s q a :=
    sum_orders q _
  have hc := crossing_quadratic P s q
  have hq : ∑ i ∈ Finset.univ.filter (fun i => 0 < q i), (q i:ℝ) = ∑ i, (q i:ℝ) := by
    simpa only [mul_one] using sum_orders q (fun _ => 1)
  rw [T.mixed_pos I hs, T.cap_star_mixed_order I (fun i _ => hs i) (fun i _ => hj i)
    (fun _ hi => (Finset.mem_filter.mp hi).2) inj.injOn (fun i _ => ha i) (by rw [ht,hc]; exact hg),
    hc,ht,hq]


end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
Independent coordinates give the sum of the scalar jet capacities.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

open Coeff Prism

def takeCoords (e : α → β) (i : ι) : Vec T.X β i →+ Vec T.X α i :=
  AddMonoidHom.pi fun j => pick T.X (e j) i

omit [Fintype α] [Fintype β] in
lemma take_surj {e : α → β} (he : Function.Injective e) (i : ι) :
    Function.Surjective (T.takeCoords e i) := by
  intro x
  refine ⟨Function.extend e x 0, funext fun j => ?_⟩
  exact he.extend_apply x 0 j

lemma row_pick [DecidableEq β] (j : β) (a : P.R) :
    ∀ᶠ i in u, ∀ x : Vec T.X β i, T.C.vectorForm (fun l => if l = j then a else 0) i x =
      T.C.act a i (x j) := by
  filter_upwards [T.C.zero] with i hi x
  rw [T.C.vectorForm_eval,Finset.sum_eq_single j]
  · simp only [ite_true,act_apply]
  · intro l _ h; simp [h,hi]
  simp

lemma packet_pull [DecidableEq β] (e : α → β) (s : κ → Slot p K) (q : α → κ → ℕ)
    (a : P.R) (g : Strip b) {A : Matrix (α × κ) β P.R}
    (hA : ∀ z j, A z j = if j = e z.1 then a else 0) :
    (T.jets I (fun z : α × κ => s z.2) (fun z => q z.1 z.2) g).pull (T.C.array A.col) =
      (product (fun j => T.C.star a (T.mixed I Finset.univ s (q j) g))).pull (T.takeCoords e) := by
  rw [jets,T.C.product_array,Finset.univ_product_univ.symm,Finset.sup_product_left,
    product,pull_finset_sup]
  refine Finset.sup_congr rfl fun j _ => ?_
  rw [mixed,T.C.star_finset_sup,pull_finset_sup,pull_finset_sup]
  refine Finset.sup_congr rfl fun k _ => ?_
  simp only [Coeff.star,pull_pull,Matrix.col_apply,hA]
  exact pull_congr _ (T.row_pick (e j) a)

def scalarCost (P : Prism p K) (s : κ → Slot p K) (q : α → κ → ℕ) (a : P.R) : ℝ :=
  ∑ j, (P.quadratic s (count (q j)) + P.toll Finset.univ s (q j) a)

lemma packet_cost [LinearOrder κ] [DecidableEq β] {e : α → β} (he : Function.Injective e)
    (hs : ∀ i, (s i).1 ≤ b.shifts) {q : α → κ → ℕ} (hj : ∀ j i, 2 * q j i ≤ b.n)
    (inj : Function.Injective s) {a : P.R} (ha : ∀ i, P.ev (s i) a ≠ 0)
    (hg : ∀ j, g.High D (P.quadratic s (count (q j)) + P.toll Finset.univ s (q j) a))
    {A : Matrix (α × κ) β P.R} (hA : ∀ z j, A z j = if j = e z.1 then a else 0) :
    ((T.jets I (fun z : α × κ => s z.2) (fun z => q z.1 z.2) g).pull (T.C.array A.col)).cap =
      (∑ z : α × κ,(q z.1 z.2:ℝ))*g.area - D.width*scalarCost P s q a := by
  rw [T.packet_pull I e s q a g hA, cap_pull _ _ (Eventually.of_forall (T.take_surj he)),
    cap_product,scalarCost,Finset.mul_sum,Fintype.sum_prod_type,Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => T.cap_packet I hs (hj j) inj ha (hg j)


end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
An exponent independent of the initial segment and the upper strip kills the information shared with a bounded tap.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

open Coeff
omit [Fintype κ] in
lemma star_prod {Q : BProbe L I T.X} (a c : κ → P.R)
    (h : ∀ j,T.C.star (a j) Q = T.C.star (c j) Q) (S : Finset κ) :
    T.C.star (∏ j ∈ S,a j) Q = T.C.star (∏ j ∈ S,c j) Q := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj,Finset.prod_insert hj,Coeff.star_mul,Coeff.star_mul,
      h,T.C.star_swap,ih,T.C.star_swap]

lemma digits {Q : BProbe L I T.X} (hs : ∀ i, (s i).1 ≤ b.shifts)
    (hj : ∀ i, 2*q i ≤ b.n) (hQ : Q ≤ T.mixed I Finset.univ s q g)
    {f : Strip b} (hf : Q ≤ T.F I f) (e : κ → ℕ)
    (hl : ∀ i, f.Low (e i * threshold p (s i).1)) {l : ℕ} (hb : ∑ i,e i*q i ≤ l) :
    T.C.star ((p.val : P.R)^l) Q = ⊥ := by
  let a := (p.val : P.R)
  let t (i) := P.teich (s i).1 p.val
  let c i := (a^e i - (t i)^e i)^q i
  have hc (i) : P.eta (s i)^q i ∣ c i := by
    have h : P.eta (s i) ∣ a - t i := (P.xi_def (s i).1) ▸ P.eta_dvd_xi (s i)
    exact pow_dvd_pow_of_dvd (h.trans (sub_dvd_pow_sub_pow ..)) _
  have he i : T.C.star (a^(e i*q i)) Q = T.C.star (c i) Q := by
    rw [pow_mul]
    have hd : t i^e i ∣ (a^e i)^q i - c i :=
      (dvd_of_eq (sub_sub_cancel (a^e i) (t i^e i)).symm).trans (sub_dvd_pow_sub_pow ..)
    exact T.C.star_congr (T.C.kill_dvd (T.C.kill_down hf
      (T.kill_teich_p_pow I _ _ (hl i))) hd)
  refine T.C.kill_dvd (a:=a^(∑ i,e i*q i)) ?_ (pow_dvd_pow _ hb)
  rw [← Finset.prod_pow_eq_pow_sum,T.star_prod I _ c he]
  refine T.C.kill_down hQ ?_
  rw [mixed,T.C.star_finset_sup]
  exact le_bot_iff.mp (Finset.sup_le fun i hi => (T.C.kill_dvd (T.kill_any I (hs i) (hj i) g)
    ((hc i).trans (Finset.dvd_prod_of_mem c hi))).le)


end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
Transferring the digit bound to arbitrary matrices of readings.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

open Coeff
lemma array_scalar (A : Matrix κ α P.R) (Q : BProbe L I (Vec T.X κ))
    (v : α → P.R) :
    (Q.pull (T.C.array A.col)).pull (T.C.col v) = Q.pull (T.C.col (A *ᵥ v)) := by
  rw [pull_pull]
  refine pull_congr _ ?_
  have he : ∀ᶠ i in u, ∀ k, T.C.rep ((A *ᵥ v) k) i =
      ∑ j, T.C.rep (A k j) i * T.C.rep (v j) i := by
    refine eventually_all.mpr fun k => ?_
    have hh : ∀ᶠ i in u, ∀ j, T.C.rep (A k j * v j) i =
        T.C.rep (A k j) i * T.C.rep (v j) i := eventually_all.mpr fun _ => T.C.mul .. 
    filter_upwards [T.C.sum_rep Finset.univ (fun j => A k j * v j),hh] with i hi h
    rw [Matrix.mulVec,dotProduct,hi]
    exact Finset.sum_congr rfl fun _ _ => h _
  filter_upwards [he] with i hi x
  ext k
  simp only [AddMonoidHom.comp_apply,array_apply,Matrix.col_apply,col_apply,hi,
    Finset.sum_mul,mul_assoc]

lemma digit_columns {Q : BProbe L I (Vec T.X α)} (hs : ∀ i, (s i).1 ≤ b.shifts)
    (hj : ∀ i, 2*q i ≤ b.n) (A : Matrix κ α P.R)
    (hQ : Q ≤ (T.jets I s q g).pull (T.C.array A.col)) {f : Strip b}
    (hf : Q ≤ product (fun _ : α => T.F I f)) (e : κ → ℕ)
    (hl : ∀ i, f.Low (e i * threshold p (s i).1)) {l : ℕ} (hb : ∑ i,e i*q i ≤ l)
    (v : α → P.R) : ((p.val : P.R)^l) • v ∈ T.C.nullCols Q := by
  rw [mem_nullCols,col_smul]
  refine T.digits I hs hj (g:=g) ((pull_mono _ hQ).trans ?_) ((pull_mono _ hf).trans ?_) e hl hb
  · rw [T.array_scalar,jets,T.C.product_col]
    exact Finset.sup_mono_fun fun i _ => T.C.star_le (T.stable_jet I _ _ _) _
  rw [T.C.product_col]
  exact Finset.sup_le fun _ _ => T.C.star_le (T.stable_F I _) _

def timesNat (X : ι → Type) [∀ i, AddCommGroup (X i)] (d : ℕ) (i : ι) : X i →+ X i :=
  d • AddMonoidHom.id _

lemma nsmul_pull (Q : BProbe L I (Vec T.X α)) (d : ℕ)
    (h : ∀ v : α → P.R, (d:P.R) • v ∈ T.C.nullCols Q) :
    Q.pull (timesNat _ d) = ⊥ := by
  let m (j : α) := (d:P.R) • (1 : Matrix α α P.R).col j
  refine (pull_congr Q ?_).trans (T.C.kill_array Q (m:=m) fun _ => h _)
  have hd := T.compatible (d : 𝓞 K)
  simp only [map_natCast] at hd
  filter_upwards [T.C.zero,hd] with i h₀ h₁ x
  ext k
  rw [array_apply,Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · change d • x k = _
    simp [m,h₁,nsmul_eq_mul]
  intro j _ hj; simp [m,hj.symm,h₀]


end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
Finite literal coordinates retain full capacity on every simple master strip.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

open Coeff

abbrev Residues (K : Type) [Field K] (α : Type) (n : ℕ) (_ : ι) := α → ModO K n

def literals (α : Type) (i : ι) : Residues K α (p.val^b.n) i →+ Vec T.X α i :=
  AddMonoidHom.pi fun k => (T.lit i).comp (Pi.evalAddMonoidHom _ k)

def reduceAll {n m : ℕ} [NeZero n] [NeZero m] (K : Type) [Field K] (α : Type)
    (hd : m ∣ n) (i : ι) : Residues K α n i →+ Residues K α m i :=
  AddMonoidHom.pi fun k => (down hd i).comp (Pi.evalAddMonoidHom _ k)

lemma lit_product (Q : α → BProbe L I T.X) :
    (product Q).pull (T.literals α) = product (fun j => (Q j).pull T.lit) := by
  rw [product,pull_finset_sup,product]
  refine Finset.sup_congr rfl fun j _ => ?_
  rw [pull_pull,pull_pull]
  rfl

lemma literal_cap (hs : g.Simple) {Q : BProbe L I (Vec T.X α)}
    (hQ : Q ≤ product (fun _ => T.F I g)) :
    (Q.pull (T.literals α)).cap = Q.cap := by
  apply cap_pull_sub _ hQ
  rw [T.lit_product,cap_product,cap_product]
  exact Finset.sum_congr rfl fun _ _ => T.cap_lit_F I hs

lemma literal_ceil {t : ℝ} (ht : 0 ≤ t) (hc : ∀ r, 0 < r → g r ≤ t)
    {Q : BProbe L I (Vec T.X α)} (hQ : Q ≤ product (fun _ => T.F I g)) :
    (Q.pull (T.literals α)).Ceil t := by
  refine Ceil.pull (Ceil.of_le ?_ hQ) ht _
  exact ceil_finset_sup ht fun _ _ => (T.ceil_F I g hc).pull ht _

lemma literal_kill {Q : BProbe L I (Vec T.X α)} {l : ℕ}
    (h : Q.pull (timesNat _ l) = ⊥) :
    (Q.pull (T.literals α)).pull (timesNat _ l) = ⊥ := by
  suffices (Q.pull (T.literals α)).pull (timesNat _ l) = (Q.pull (timesNat _ l)).pull
      (T.literals α) by rw [this,h,pull_bot]
  rw [pull_pull,pull_pull]
  exact pull_congr _ (Eventually.of_forall fun i x => map_nsmul (T.literals α i) l x)

omit [Fintype α] [NumberField K] in
lemma reduce_surj {n m : ℕ} [NeZero n] [NeZero m] (hd : m ∣ n) :
    ∀ᶠ (i : ι) in u, Function.Surjective (reduceAll K α hd i) := by
  filter_upwards [surj_down (K:=K) hd] with i hi x
  choose y hy using fun j => hi (x j)
  exact ⟨y,funext hy⟩

omit [Fintype α] [NumberField K] in
lemma reduce_kernel {n m : ℕ} [NeZero n] [NeZero m] (hd : m ∣ n) (i : ι)
    (x : Residues K α n i) (hx : reduceAll K α hd i x = 0) :
    ∃ z, timesNat (Residues K α n) m i z = x := by
  choose z hz using fun j => down_ker hd i (x j) (congrFun hx j)
  refine ⟨z,funext fun j => ?_⟩
  change m • z j = x j
  rw [nsmul_eq_mul,← map_natCast (modO n)]
  exact hz j


end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform descent and a capacity certificate for the common probe.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

open Coeff

lemma descend_meet (hs : ∀ i, (s i).1 ≤ b.shifts) (hj : ∀ i, 2*q i ≤ b.n)
    (A : Matrix κ α P.R) {Y : BProbe L I (Vec T.X α)} {f : Strip b}
    (hf : Y ≤ product (fun _ => T.F I f)) (hf' : f.Simple)
    {t : ℝ} (ht : 0 ≤ t) (hc : ∀ r, 0 < r → f r ≤ t)
    (e : κ → ℕ) (hl : ∀ i, f.Low (e i * threshold p (s i).1))
    {l : ℕ} (hb : ∑ i,e i*q i ≤ l) (hn : l ≤ b.n) :
    let M := (T.jets I s q g).pull (T.C.array A.col)
    ∃ Q : BProbe L I (Residues K α (p.val^l)), Q.Ceil t ∧
      Q.pull (reduceAll K α (pow_dvd_pow p.val hn)) ≤ M.pull (T.literals α) ∧
      Q.pull (reduceAll K α (pow_dvd_pow p.val hn)) ≤ Y.pull (T.literals α) ∧
      Q.cap = M.cap - M.defect Y := by
  intro M
  let J := M ⊓ Y
  have hJ : J ≤ product (fun _ => T.F I f) := inf_le_right.trans hf
  have hk : J.pull (timesNat _ (p.val^l)) = ⊥ := by
    apply T.nsmul_pull I
    rw [Nat.cast_pow]
    exact T.digit_columns I hs hj A (g:=g) inf_le_left hJ e hl hb
  have hd := pow_dvd_pow p.val hn
  have hsurj := reduce_surj (K:=K) (α:=α) (u:=u) hd
  obtain ⟨Q,hQ,hcQ⟩ := exists_descend ht (T.literal_ceil I ht hc hJ) _ hsurj _
    (T.literal_kill I hk) (reduce_kernel hd)
  refine ⟨Q,hcQ,hQ.le.trans (pull_mono _ inf_le_left),hQ.le.trans (pull_mono _ inf_le_right),?_⟩
  rw [← cap_pull _ Q hsurj,hQ,T.literal_cap I hf' hJ,defect_inf,sub_sub_cancel]

lemma taps_bound (F : Matrix α β P.R) {f : Strip b}
    (t : α → Strip b) (ht : ∀ j,t j ≤ f) :
    (product fun j => T.F I (t j)).pull (T.C.array F.col) ≤
      product (fun _ => T.F I f) := by
  apply T.C.array_le
  intro k
  rw [T.C.product_col]
  exact Finset.sup_le fun i _ => (T.C.star_le (T.stable_F I _) _).trans (T.F_mono I (ht i))


end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/
/- OAI/NumberTheory/Beal/Jets/Lower.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Filter NumberField Build

namespace Build

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {v : FinPlace K} {κ : ℝ}

private def reindex (v : FinPlace K) : Gal(K/ℚ) ≃ (K →+* ℂ_[v.resPrime]) :=
  Equiv.ofBijective (emb v) (by
    classical
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun σ τ h => ?_, ?_⟩
    · apply inv_injective
      ext x
      apply v.embedding.injective
      exact (algebraMap _ ℂ_[v.resPrime]).injective (DFunLike.congr_fun h x)
    · rw [NumberField.Embeddings.card, ← Nat.card_eq_fintype_card,
        IsGalois.card_aut_eq_finrank])

variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)

private def ghost (s : Slot v.resPrime K) (I : Sector) (g : Strip b) :
    BProbe Z.series I (X Z b) :=
  if hs : s.1 ≤ b.shifts then
    ((high Z hκ b hs).heights I g).pull
      (fun j => (listen Z b s.1 ((reindex v).symm s.2) j).toAddMonoidHom)
  else ⊥

variable {Z hκ b}
variable {s : Slot v.resPrime K}

private lemma ghost_tracks (hs : s.1 ≤ b.shifts) (I : Sector) :
    Tracks ((ghost Z hκ b) s I) := by
  unfold ghost
  simp only [dite_eq_left hs]
  exact ((high Z hκ b hs).tracks I).pull _

private lemma ghost_le (hs : s.1 ≤ b.shifts) (I : Sector) (g : Strip b) :
    (ghost Z hκ b) s I g ≤ (mainProbe Z hκ b) I g := by
  refine BProbe.le_iff.mpr fun W x hx => ?_
  obtain ⟨ht,hb⟩ := has_main.mp hx
  rw [ghost, dite_eq_left hs, BProbe.has_pull]
  let τ := (reindex v).symm s.2
  refine ⟨ht, (World.has_sum (d := Finset.univ) (fun i _ =>
    (high Z hκ b hs).has_mul (fun j => branch Z b τ j (Over.basis K i))
      (has_late Z hκ b hs g (hb i)))).congr
    (Eventually.of_forall fun j => funext fun ω => ?_)⟩
  change _ = listen Z b _ _ _ _
  rw [Finset.sum_apply, Finset.sum_apply, listen_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

variable {P : Prism v.resPrime K} {C : Coeff Z.U P.R (X Z b)}

private lemma ghost_killed (hC : Placed Z b C) (hs : s.1 ≤ b.shifts)
    (I : Sector) (g : Strip b) :
    ((ghost Z hκ b) s I g).pull (C.act (P.eta s)) = ⊥ := by
  rw [ghost, dite_eq_left hs, BProbe.pull_pull]
  let τ := (reindex v).symm s.2
  have he : emb v τ = s.2 := (reindex v).apply_symm_apply _
  have h := hC.eta s.1 τ
  rw [he, Prod.mk.eta] at h
  refine (BProbe.pull_congr _ (h.mono fun j hj x => ?_)).trans (BProbe.pull_zero _)
  change listen Z b s.1 τ j (C.rep _ j * x) = 0
  rw [map_mul, hj, zero_mul]

variable (hκ)

private def assemble (hC : Placed Z b C) : Frame Z.series P b where
  X := X Z b
  literal := lit Z b
  C := C
  compatible := hC.compatibility
  F := (mainProbe Z hκ b)
  cap_F _ _ := cap_main
  ceil_F _ _ := tracks_main.ceil
  sup_F _ := tracks_main.sup
  cool_F _ := tracks_main.cool
  interp_F _ := tracks_main.curved
  saturate _ _ _ _ hD hg _ := saturate_main hD hg
  stable _ _ := stable_main
  teich := teich_main hC
  gate a := gate_main a
  ghost := (ghost Z hκ b)
  ghost_le := ghost_le
  ghost_killed := ghost_killed hC
  sup_ghost hs I := (ghost_tracks hs I).sup
  interp_ghost hs I := (ghost_tracks hs I).curved
  cap_ghost_le hs I g := by
    rw [ghost, dite_eq_left hs]
    apply (BProbe.cap_pull_le ..).trans
    simp [Project.cap]
  le_cap_ghost hs I _ _ _ hD hg _ := by
    rw [ghost, dite_eq_left hs]
    exact le_cap_high Z hκ b hs I hD hg _

private lemma realized (hC : Placed Z b C) : Realized (assemble hκ hC) := by
  intro n hn τ g W c x ht ha
  let l (j : Z.ι) (z : 𝓞 K) := lit Z b j (modO _ z)
  let y := τ⁻¹ • x
  let z : W.Val Z.R := fun j ω => Z.glob j (y j ω)
  change W.Has (((ghost Z hκ b) (n, emb v τ) c.J g).raw.focus c.I 0) (fun j ω => l j (x j ω)) ↔ _
  have ty : W.Typed c.I y := ht.map (fun _ => (τ⁻¹ • ·))
  have ay : W.At 0 y := ha.map (fun _ => (τ⁻¹ • ·))
  have em : (reindex v).symm (emb v τ) = τ := (reindex v).symm_apply_apply τ
  rw [ghost, dite_eq_left (show (n, emb v τ).1 ≤ b.shifts from hn), em, BProbe.raw_pull,
      ← Probe.pull_focus _ _ _ c.le, World.has_pull,
      and_iff_right (World.has_tap.mpr ⟨ht.map l, ha.map l⟩)]
  have e : (fun j ω => (listen Z b n τ j).toAddMonoidHom (l j (x j ω))) =
      fun j ω => (Red.mk _).toAddMonoidHom (z j ω) := by
    funext j ω
    change listen _ _ _ _ _ (lit _ _ _ (modO _ _)) = _
    rw [lit_modO, listen_r, branch_def]
    rfl
  rw [e]
  have hp := (high Z hκ b hn).has_focus c g z
  rw [and_iff_right (World.has_tap.mpr ⟨ty.map _,ay.map _⟩)] at hp
  rw [← hp]
  exact ⟨fun h => ⟨ty,ay,h⟩, fun h => h.has⟩

end Build

theorem available_of_lifts (pro : Profiles) {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {v : FinPlace K} {P : Prism v.resPrime K} (hP : P.Lifts) : Available v P := by
  let := pro
  intro κ Z hκ b
  obtain ⟨_,hC⟩ := place Z b hP
  exact ⟨_, realized hκ hC⟩

end OAI.NumberTheory.Beal.Jets

end
end
/-
SPDX-License-Identifier: Apache-2.0
Every concrete Witt prism admits a common family of frames.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Filter NumberField

lemma Fontaine.available (pro : Profiles) {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] {v : FinPlace K} (F : Fontaine v.resPrime) :
    Available v (F.prism K) := available_of_lifts pro (F.lifts K)

lemma Available.supply {K : Type} [Field K] [NumberField K] {v : FinPlace K}
    {P : Prism v.resPrime K} (h : Available v P) {κ : ℝ}
    (Z : ScaledModel v κ) (hk : 0 < κ) : P.Supply := by
  refine ⟨Z.ι,Z.U,Z.series,fun b => ?_⟩
  obtain ⟨T,_⟩ := h Z hk b
  exact ⟨T⟩

end OAI.NumberTheory.Beal.Jets
end
