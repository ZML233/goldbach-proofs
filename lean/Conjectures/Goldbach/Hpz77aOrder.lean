import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin

theorem Conjectures.Goldbach.Hpz77aOrder : (by
  classical
  exact
    ∀ (n : ℕ) (w H : Fin n → Fin n → ℕ),
      ((∃ S : Finset (Fin n), S.Nonempty ∧ ∃ f : Fin n → Fin n,
        Set.BijOn f (↑S : Set (Fin n)) (↑S : Set (Fin n)) ∧
        ∀ i ∈ S, H i (f i) < w i (f i)) ↔
       (∀ p : Equiv.Perm (Fin n), ∃ i j : Fin n, p j ≤ p i ∧ H i j < w i j))) := by
  classical
  intro n w H
  constructor
  · rintro ⟨S,ne,f,b,e⟩ p
    obtain ⟨i,hi,m⟩ := Finset.exists_max_image S p ne
    exact ⟨i,f i,m _ (b.mapsTo hi),e i hi⟩
  intro all
  by_contra! none
  have sink (T : Finset (Fin n)) (ne : T.Nonempty) :
      ∃ i ∈ T, ∀ j ∈ T, w i j ≤ H i j := by
    by_contra! h
    have choose' (i) : ∃ j, i ∈ T → j ∈ T ∧ H i j < w i j := by
      by_cases m : i ∈ T
      · obtain ⟨j,z⟩ := h i m
        exact ⟨j,fun _ => z⟩
      exact ⟨i,fun a => (m a).elim⟩
    choose f hf using choose'
    let P := T.powerset.filter fun S => S.Nonempty ∧ S.image f ⊆ S
    have t : T ∈ P := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),ne,?_⟩
      intro i hi
      obtain ⟨j,m,rfl⟩ := Finset.mem_image.mp hi
      exact (hf j m).1
    obtain ⟨S,hs,mini⟩ := Finset.exists_min_image P Finset.card ⟨_,t⟩
    obtain ⟨m,a,b⟩ := Finset.mem_filter.mp hs
    have sub := Finset.mem_powerset.mp m
    have u : S.image f ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (b.trans sub),a.image f,Finset.image_mono f b⟩
    have eq := Finset.eq_of_subset_of_card_le b (mini _ u)
    have bj : Set.BijOn f ↑S ↑S := by
      have e : f '' (↑S : Set (Fin n)) = ↑S := by rw [← Finset.coe_image,eq]
      exact ⟨Set.mapsTo_iff_image_subset.mpr e.subset,Finset.card_image_iff.mp (congrArg Finset.card eq),e.symm.subset⟩
    obtain ⟨i,hi,l⟩ := none S a f bj
    exact l.not_gt (hf i (sub hi)).2
  have sort (T : Finset (Fin n)) : ∃ p : Fin n → ℕ, Set.InjOn p ↑T ∧
      (∀ i ∈ T, p i < T.card) ∧ ∀ i ∈ T, ∀ j ∈ T, H i j < w i j → p i < p j := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      rcases T.eq_empty_or_nonempty with rfl|ne
      · exact ⟨fun _ => 0,by simp⟩
      obtain ⟨a,ha,stop⟩ := sink T ne
      obtain ⟨p,inj,bd,lt⟩ := ih (T.erase a) (Finset.erase_ssubset ha)
      have card := Finset.card_erase_add_one ha
      have small (i) (m : i ∈ T) (l : i ≠ a) := bd i (Finset.mem_erase.mpr ⟨l,m⟩)
      refine ⟨fun i => if i=a then (T.erase a).card else p i,?_,?_,?_⟩
      · intro i hi j hj e
        dsimp only at e
        split_ifs at e with u v v
        · exact u.trans v.symm
        · exact ((small j hj v).ne e.symm).elim
        · exact ((small i hi u).ne e).elim
        exact inj (Finset.mem_erase.mpr ⟨u,hi⟩) (Finset.mem_erase.mpr ⟨v,hj⟩) e
      · intro i hi
        dsimp only
        split
        · omega
        next l => have := small i hi l;omega
      · intro i hi j hj e
        have u : i ≠ a := by rintro rfl;exact (stop j hj).not_gt e
        dsimp only
        rw [ite_eq_right u]
        split_ifs with v
        · exact small i hi u
        exact lt i (Finset.mem_erase.mpr ⟨u,hi⟩) j (Finset.mem_erase.mpr ⟨v,hj⟩) e
  obtain ⟨p,inj,bd,lt⟩ := sort Finset.univ
  let g := fun i => (⟨p i,by simpa using bd i (Finset.mem_univ _)⟩ : Fin n)
  have gi : Function.Injective g := fun _ _ h =>
    inj (Finset.mem_univ _) (Finset.mem_univ _) (congrArg Fin.val h)
  obtain ⟨i,j,m,l⟩ := all (Equiv.ofBijective g (Finite.injective_iff_bijective.mp gi))
  exact (lt i (Finset.mem_univ _) j (Finset.mem_univ _) l).not_ge m
