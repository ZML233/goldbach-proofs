import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open Finset

private lemma insideInterval {h : ℕ} (e : Fin (h+1) → ℝ) (he : Monotone e)
    (u : Fin (h+1)) (A : Finset (Fin h)) :
    ∀ v : Fin (h+1), u ≤ v → (∀ i ∈ A, u ≤ i.castSucc ∧ i.succ ≤ v) →
    (∑ i ∈ A, (e i.succ - e i.castSucc)) ≤ e v - e u := by
  induction A using Finset.induction_on_max with
  | empty =>
    intro v uv _
    rw [sum_empty]
    exact sub_nonneg.mpr (he uv)
  | insert j A ord ih =>
    intro v _ bound
    have ne : j ∉ A := fun h => (lt_irrefl j) (ord j h)
    have b := bound j (mem_insert_self _ _)
    have x := ih j.castSucc b.1 (fun i hi => ⟨(bound i (mem_insert_of_mem hi)).1,
      show i.val + 1 ≤ j.val from ord i hi⟩)
    have y := he b.2
    rw [sum_insert ne]
    linarith


theorem Conjectures.Goldbach.Hpz82sCharge : (by
  classical
  exact
    ∀ (h m : ℕ) (e : Fin (h+1) → ℝ) (u v : Fin m → Fin (h+1)) (b : Fin m → ℝ),
      Monotone e → (∀ j, 0 ≤ b j ∧ e (v j) - e (u j) ≤ b j) →
      let hit := fun (i : Fin h) j => u j ≤ i.castSucc ∧ i.succ ≤ v j
      let gap := fun i : Fin h => e i.succ - e i.castSucc
      (∀ i, 0 < gap i → ∃ j, hit i j) →
      ∀ w : Fin h → ℝ, (∀ i, 0 ≤ w i) →
        ∃ (S : Finset (Fin h)) (z : ↥S → Fin m), Function.Injective z ∧
          (∀ i, hit i.val (z i)) ∧ (∑ i, w i * gap i) ≤ ∑ i : ↥S, w i.val * b (z i)) := by
  classical
  intro h m e u v b he hb hit gap cover w hw
  have nn (i : Fin h) : 0 ≤ gap i := sub_nonneg.mpr (he (show i.val ≤ i.val+1 from Nat.le_succ _))
  let T := univ.filter fun i : Fin h => 0 < gap i
  have cut : (∑ i, w i * gap i) = ∑ i ∈ T, w i * gap i := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have e0 : gap i = 0 := le_antisymm
      (le_of_not_gt (fun p => hn (mem_filter.mpr ⟨hi,p⟩))) (nn i)
    rw [e0,mul_zero]
  rw [cut]
  rcases T.eq_empty_or_nonempty with empty|ne
  · refine ⟨∅,fun i => False.elim (Finset.notMem_empty _ i.property),?_,?_,?_⟩
    · intro i; exact False.elim (Finset.notMem_empty _ i.property)
    · intro i; exact False.elim (Finset.notMem_empty _ i.property)
    · simp [empty]
  obtain ⟨i0,hi0⟩ := ne
  obtain ⟨j0,_⟩ := cover i0 (mem_filter.mp hi0).2
  have pick : ∀ i, ∃ j, i ∈ T → hit i j := by
    intro i
    by_cases a : i ∈ T
    · obtain ⟨j,hj⟩ := cover i (mem_filter.mp a).2
      exact ⟨j,fun _ => hj⟩
    · exact ⟨j0,fun h => False.elim (a h)⟩
  choose f hf using pick
  let J := T.image f
  let A (j : Fin m) := T.filter fun i => f i = j
  have reps : ∀ j, ∃ i, j ∈ J → i ∈ A j ∧ ∀ k ∈ A j, w k ≤ w i := by
    intro j
    by_cases a : j ∈ J
    · obtain ⟨i,p,q⟩ := mem_image.mp a
      obtain ⟨k,r,s⟩ := exists_max_image (A j) w ⟨i,mem_filter.mpr ⟨p,q⟩⟩
      exact ⟨k,fun _ => ⟨r,s⟩⟩
    · exact ⟨i0,fun h => False.elim (a h)⟩
  choose g hg using reps
  have left (j) (hj : j ∈ J) : f (g j) = j := (mem_filter.mp (hg j hj).1).2
  have ginj : Set.InjOn g J := by
    intro i hi j hj e
    rw [← left i hi, ← left j hj, e]
  let S := J.image g
  have right (i) (hi : i ∈ S) : g (f i) = i := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [left j hj]
  refine ⟨S,fun i => f i.val,?_,?_,?_⟩
  · intro i k eq
    apply Subtype.ext
    exact (right _ i.property).symm.trans ((congrArg g eq).trans (right _ k.property))
  · intro i
    apply hf
    obtain ⟨j,hj,e⟩ := mem_image.mp i.property
    rw [← e]
    exact (mem_filter.mp (hg j hj).1).1
  · have single (j) (hj : j ∈ J) :
        (∑ i ∈ A j, w i * gap i) ≤ w (g j) * b j := by
      have hits (i) (hi : i ∈ A j) : u j ≤ i.castSucc ∧ i.succ ≤ v j := by
        obtain ⟨a,c⟩ := mem_filter.mp hi
        rw [← c]
        exact hf i a
      have both := hits _ (hg j hj).1
      have uv : u j ≤ v j := le_trans both.1 (le_trans (show (g j).val ≤ (g j).val+1 from Nat.le_succ _) both.2)
      calc
        _ ≤ ∑ i ∈ A j, w (g j) * gap i :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ((hg j hj).2 i hi) (nn i)
        _ = w (g j) * ∑ i ∈ A j, gap i := (mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((insideInterval e he (u j) (A j) (v j) uv hits).trans (hb j).2) (hw _)
    have map : ∀ i ∈ T, f i ∈ J := fun _ hi => mem_image_of_mem f hi
    calc
      _ = ∑ j ∈ J, ∑ i ∈ A j, w i * gap i :=
        (sum_fiberwise_of_maps_to map (fun i => w i * gap i)).symm
      _ ≤ ∑ j ∈ J, w (g j) * b j := sum_le_sum single
      _ = ∑ i ∈ S, w i * b (f i) := by
        rw [show S = J.image g from rfl,sum_image ginj]
        exact sum_congr rfl (fun j hj => by rw [left j hj])
      _ = _ := (sum_attach S (fun i => w i * b (f i))).symm
