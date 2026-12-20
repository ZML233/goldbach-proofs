import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin

theorem Conjectures.Goldbach.Hpz77mComponents : (by
  classical
  exact
    ∀ (n t : ℕ) (f : Fin (n+1) → Fin (n+1)),
      ((∃ q : Fin t → Fin (n+1) × Fin (n+1),
        ∀ x : Fin (n+1) → ℤ,
          ((∀ j, x (q j).1 = x (q j).2) ↔
            (∀ i k, f i = f k → x i = x k))) ↔
        n+1 ≤ (Finset.univ.image f).card + t)) := by
  classical
  intro n t f
  let V := Fin (n+1)
  let U := (Finset.univ : Finset V)
  constructor
  · rintro ⟨q,h⟩
    have build (S : Finset (Fin t)) : ∃ g : V → V,
        U.card ≤ (U.image g).card + S.card ∧ ∀ j ∈ S, g (q j).1 = g (q j).2 := by
      induction S using Finset.induction_on with
      | empty => exact ⟨id,by simp⟩
      | @insert j S m ih =>
        obtain ⟨g,b,a⟩ := ih
        let x := g (q j).1
        let y := g (q j).2
        let r := fun i => if i=x then y else i
        have sub : U.image g ⊆ insert x (U.image (r ∘ g)) := by
          intro v hv
          obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
          by_cases e : g i = x
          · simp [e]
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,hi,by simp [r,e]⟩)
        refine ⟨r ∘ g,?_,?_⟩
        · have l := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
          rw [Finset.card_insert_of_notMem m]
          omega
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl|e
        · change r x = r y
          simp [r]
        simp [a i e]
    obtain ⟨g,b,a⟩ := build Finset.univ
    have eq (i j) (e : f i = f j) : g i = g j := by
      have v := (h (fun i => ((g i).val:ℤ))).mp (fun l => by rw [a l (Finset.mem_univ _)]) i j e
      exact Fin.ext (by exact_mod_cast v)
    let W := U.image f
    have ex (y : V) : ∃ i, y ∈ W → f i = y := by
      by_cases l : y ∈ W
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp l
        exact ⟨i,fun _ => rfl⟩
      exact ⟨y,fun u => (l u).elim⟩
    choose r hr using ex
    have sub : U.image g ⊆ W.image (g ∘ r) := by
      intro y hy
      obtain ⟨i,m,rfl⟩ := Finset.mem_image.mp hy
      have u : f i ∈ W := Finset.mem_image_of_mem _ m
      exact Finset.mem_image.mpr ⟨f i,u,eq _ _ (hr _ u)⟩
    have l := (Finset.card_le_card sub).trans Finset.card_image_le
    simpa [U,W,V] using b.trans (Nat.add_le_add_right l _)
  intro count
  let W := U.image f
  have ex (y : V) : ∃ i, y ∈ W → f i = y := by
    by_cases l : y ∈ W
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp l
      exact ⟨i,fun _ => rfl⟩
    exact ⟨y,fun u => (l u).elim⟩
  choose r hr using ex
  have rf (i) : f (r (f i)) = f i := hr _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  let S := U \ W.image r
  have small : S.card ≤ t := by
    have inj : Set.InjOn r ↑W := fun i hi j hj e =>
      (hr i hi).symm.trans ((congrArg f e).trans (hr j hj))
    unfold S
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_image_of_injOn inj,
      Finset.card_univ,Fintype.card_fin]
    exact Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm t];exact count)
  let e := S.equivFin
  let g := fun j : Fin t => if l : j.val < S.card then (e.symm ⟨j.val,l⟩).val else 0
  refine ⟨fun j => (g j,r (f (g j))),?_⟩
  intro x
  constructor
  · intro a
    have form (i) : x i = x (r (f i)) := by
      by_cases m : i ∈ W.image r
      · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp m
        rw [hr _ hy]
      have u : i ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,m⟩
      let j := e ⟨i,u⟩
      let k : Fin t := ⟨j.val,j.isLt.trans_le small⟩
      have l : g k = i := by
        change (if h : j.val < S.card then (e.symm ⟨j.val,h⟩).val else 0) = i
        rw [dite_eq_left j.isLt]
        exact congrArg Subtype.val (e.symm_apply_apply ⟨i,u⟩)
      have v : x (g k) = x (r (f (g k))) := a k
      rwa [l] at v
    exact fun i j h => (form i).trans (by rw [h];exact (form j).symm)
  exact fun h j => h _ _ (rf _).symm
