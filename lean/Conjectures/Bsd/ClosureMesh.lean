import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Find
import Mathlib.Order.Interval.Finset.Nat
open Finset
private theorem orderedMesh (S : Finset ℝ) (a b : ℝ) (ha : a ∈ S) (hb : b ∈ S) (ab : a<b) :
    ∃ n : ℕ, ∃ x : ℕ → ℝ, 0<n ∧ (∀ i < n, x i < x (i+1)) ∧
      (∀ i ≤ n, x i ∈ S) ∧ (∀ y ∈ S, ∃ i ≤ n, x i=y) ∧
      (∀ y ∈ S, x 0 ≤ y ∧ y ≤ x n) ∧
      (∀ i < n, ∀ y ∈ S, x i < y → x (i+1) ≤ y) := by
  have h : 1<S.card := one_lt_card.mpr ⟨a,ha,b,hb,ab.ne⟩
  let n := S.card-1
  let e := S.orderEmbOfFin (show S.card=n+1 by omega)
  let x (i : ℕ) := if p : i≤n then e ⟨i,by omega⟩ else 0
  have eq (i : ℕ) (hi : i≤n) : x i=e ⟨i,by omega⟩ := dite_eq_left hi
  have mono (i j : ℕ) (hi : i<j) (hj : j≤n) : x i<x j := by
    rw [eq i (by omega),eq j hj]; exact e.strictMono hi
  have all (y : ℝ) (hy : y ∈ S) : ∃ i ≤ n, x i=y := by
    have hr : Set.range e = ↑S := range_orderEmbOfFin S _
    obtain ⟨i,rfl⟩ := (show y ∈ Set.range e from hr.symm ▸ hy)
    exact ⟨i.val,by omega,eq _ (by omega)⟩
  refine ⟨n,x,by omega,fun i hi => mono _ _ (by omega) hi,?_,all,?_,?_⟩
  · intro i hi; rw [eq i hi]; exact orderEmbOfFin_mem _ _ _
  · intro y hy; obtain ⟨i,hi,rfl⟩ := all y hy
    constructor
    · rcases (Nat.zero_le i).eq_or_lt with a|a
      · rw [a]
      exact (mono _ _ a hi).le
    · rcases hi.eq_or_lt with a|a
      · rw [a]
      exact (mono _ _ a le_rfl).le
  · intro i hi y hy lt
    obtain ⟨j,hj,rfl⟩ := all y hy
    rcases lt_trichotomy j i with a|a|a
    · exact (lt_asymm lt (mono _ _ a hi.le)).elim
    · exact (lt_irrefl _ (a ▸ lt)).elim
    · rcases Nat.succ_le_of_lt a |>.eq_or_lt with b|b
      · rw [← b]
      exact (mono _ _ b hj).le

theorem Conjectures.Bsd.ClosureMesh : (by
  classical
  exact
    ∀ {L : Type*} [PartialOrder L] [BoundedOrder L]
        {Pι : Type*} {Qι : Type*} [Fintype Pι] [LinearOrder Pι] [DecidableEq Pι]
        [Fintype Qι] [LinearOrder Qι] [DecidableEq Qι]
        (plo phi : Pι → L)
        (ple : ∀ i, plo i ≤ phi i)
        (pdisj : ∀ {i j : Pι}, i < j → phi i ≤ plo j)
        (ptel : ∀ f : L → ℝ, ∑ i, (f (phi i) - f (plo i)) = f ⊤ - f ⊥)
        (qlo qhi : Qι → L)
        (qle : ∀ i, qlo i ≤ qhi i)
        (qdisj : ∀ {i j : Qι}, i < j → qhi i ≤ qlo j)
        (qtel : ∀ f : L → ℝ, ∑ i, (f (qhi i) - f (qlo i)) = f ⊤ - f ⊥)
        (Qstrict : Finset Qι)
        (hQstrict : ∀ i : Qι, i ∈ Qstrict ↔ qlo i < qhi i)
        (parent : Qι → Pι)
        (hmono : ∀ i j : Qι, i ∈ Qstrict → j ∈ Qstrict → i ≤ j → parent i ≤ parent j)
        (hlo : ∀ i : Qι, i ∈ Qstrict → plo (parent i) ≤ qlo i)
        (hhi : ∀ i : Qι, i ∈ Qstrict → qhi i ≤ phi (parent i))
        (htel : ∀ (j : Pι) (f : L → ℝ),
          ∑ i ∈ Qstrict.filter (fun i => parent i = j), (f (qhi i) - f (qlo i)) =
            f (phi j) - f (plo j))
        {V : Type*} [Zero V] (f : V → L → ℝ) (v : Pι → V),
      (∀ (S : Set ℝ), S.Finite → ∀ (a b : ℝ) {ε : ℝ}, 0 < ε →
          ∃ (n : ℕ) (x : ℕ → ℝ), 0 < n ∧ (∀ i < n, x i < x (i + 1)) ∧
            x 0 < a ∧ b < x n ∧ (∀ s ∈ S, ∃ i ≤ n, x i = s) ∧
            (∀ i < n, x (i + 1) - x i ≤ ε)) ∧
        (∀ (S : Set ℝ), S.Finite →
          ∃ (n : ℕ) (x : ℕ → ℝ), 0 < n ∧ (∀ i < n, x i < x (i + 1)) ∧
            ((∀ r ∈ S, 0 ≤ r) → x 0 = 0) ∧
            (∀ r ∈ S, (∃ i ≤ n, x i = r) ∧ r ≤ x n - 1)) ∧
        (∃ w : Qι → V, (∀ i, w i ∈ insert 0 (Set.range v)) ∧
          ∑ i, (f (w i) (qhi i) - f (w i) (qlo i)) =
            ∑ j, (f (v j) (phi j) - f (v j) (plo j)))) := by
  intro L _ _ P Q _ _ _ _ _ _ plo phi _ _ _ qlo qhi qle _ _ S hs p _ _ _ ht V _ f v
  refine ⟨?_,?_,?_⟩
  · intro T hT a b ε he
    let W := insert a (insert b hT.toFinset)
    have ne : W.Nonempty := ⟨a,by simp [W]⟩
    let l := W.min' ne - 1
    obtain ⟨N,hN⟩ := exists_nat_gt ((W.max' ne-l)/ε)
    let g := fun i : ℕ => l+i*ε
    have top : W.max' ne < g N := by unfold g; linarith [(div_lt_iff₀ he).mp hN]
    let Z := W ∪ (range (N+1)).image g
    have h (i : ℕ) (hi : i≤N) : g i ∈ Z := mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hi)))
    have l0 : g 0 < W.min' ne := by unfold g l; push_cast; linarith
    have ab := W.min'_le _ (show a ∈ W by simp [W])
    have bb := W.le_max' _ (show b ∈ W by simp [W])
    have aa := W.le_max' _ (show a ∈ W by simp [W])
    obtain ⟨n,x,hn,up,mem,cover,bounds,gap⟩ :=
      orderedMesh Z (g 0) (g N) (h _ (by omega)) (h _ le_rfl) (by linarith)
    refine ⟨n,x,hn,up,by linarith [(bounds _ (h 0 (by omega))).1],
      by linarith [(bounds _ (h N le_rfl)).2],fun s h => cover s (by simp [Z,W,h]),?_⟩
    have box (y : ℝ) (hy : y ∈ Z) : g 0 ≤ y ∧ y ≤ g N := by
      rcases mem_union.mp hy with t|t
      · exact ⟨l0.le.trans (W.min'_le y t),(W.le_max' y t).trans top.le⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp t
      have a : (i:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
      unfold g
      constructor <;> gcongr <;> first | assumption | simp
    intro i hi
    have ex : ∃ k, x i < g k := ⟨N,lt_of_lt_of_le (up i hi) (box _ (mem _ hi)).2⟩
    let k := Nat.find ex
    have lt : x i < g k := Nat.find_spec ex
    have le : k≤N := Nat.find_min' ex (lt_of_lt_of_le (up i hi) (box _ (mem _ hi)).2)
    have kp : 0<k := Nat.pos_of_ne_zero fun e => by
      rw [e] at lt
      exact (not_lt_of_ge (box _ (mem i hi.le)).1) lt
    have prev : g (k-1) ≤ x i := le_of_not_gt (Nat.find_min ex (show k-1<k by omega))
    have next := gap i hi _ (h k le) lt
    unfold g at prev next
    rw [Nat.cast_sub kp,Nat.cast_one] at prev
    linarith
  · intro T hT
    let W := insert (0:ℝ) hT.toFinset
    have ne : W.Nonempty := ⟨0,by simp [W]⟩
    let b := W.max' ne + 1
    have pos : 0<b := by unfold b; linarith [W.le_max' _ (show 0 ∈ W by simp [W])]
    obtain ⟨n,x,hn,up,mem,cover,bounds,_⟩ :=
      orderedMesh (insert b W) 0 b (by simp [W]) (by simp) pos
    refine ⟨n,x,hn,up,?_,?_⟩
    · intro h
      refine le_antisymm (bounds 0 (by simp [W])).1 ?_
      have m := mem 0 (by omega)
      simp [W] at m
      rcases m with t|t|t
      · exact t.symm ▸ pos.le
      · exact t.ge
      · exact h _ t
    · intro r hr
      exact ⟨cover _ (by simp [W,hr]),by have a := (bounds b (by simp)).2; unfold b at a; linarith [W.le_max' r (by simp [W,hr])]⟩
  · refine ⟨fun i => v (p i),fun i => Set.mem_insert_of_mem _ ⟨p i,rfl⟩,?_⟩
    rw [← sum_subset (subset_univ S) (by
      intro i _ n
      have e := (qle i).eq_of_not_lt (fun lt => n ((hs i).mpr lt))
      rw [e,sub_self]),← sum_fiberwise S p]
    refine sum_congr rfl fun j _ => ?_
    rw [← ht j (f (v j))]
    exact sum_congr rfl fun i hi => by dsimp; rw [(mem_filter.mp hi).2]
