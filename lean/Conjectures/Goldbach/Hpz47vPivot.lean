import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem Conjectures.Goldbach.Hpz47vPivot : (by
  classical
  exact
    ∀ (L R : Finset ℕ) (a d k : ℕ),
      let T := (L.powersetCard a) ×ˢ (R.powersetCard (d+1))
      (∑ z ∈ T.filter (fun z => (z.1 ∩ z.2).card = k), ((L ∩ z.2) \ z.1).card) =
        ∑ i ∈ L ∩ R, ((((L.erase i).powersetCard a) ×ˢ ((R.erase i).powersetCard d)).filter
          (fun z => (z.1 ∩ z.2).card = k)).card) := by
  classical
  intro L R a d k T
  let F := T.filter (fun z => (z.1 ∩ z.2).card = k)
  have eq (z : Finset ℕ × Finset ℕ) (hz : z ∈ F) :
      ((L ∩ z.2) \ z.1).card =
        ∑ i ∈ L ∩ R, if i ∈ z.2 ∧ i ∉ z.1 then 1 else 0 := by
    have h := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2).1
    rw [Finset.sum_boole,Nat.cast_id]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    have : i ∈ z.2 → i ∈ R := fun a => h a
    grind
  rw [Finset.sum_congr rfl eq,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_boole,Nat.cast_id]
  have hiR := (Finset.mem_inter.mp hi).2
  apply Finset.card_bij' (fun z _ => (z.1,z.2.erase i)) (fun z _ => (z.1,insert i z.2))
  · intro z hz
    simp [Finset.insert_erase (Finset.mem_filter.mp hz).2.1]
  · intro z hz
    have h := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2).1
    have y : i ∉ z.2 := fun t => (Finset.mem_erase.mp (h t)).1 rfl
    simp [y]
  · intro z hz
    simp only [F,T,Finset.mem_filter,Finset.mem_product,Finset.mem_powersetCard] at hz ⊢
    obtain ⟨⟨⟨⟨l,c⟩,⟨r,b⟩⟩,h⟩,y,x⟩ := hz
    have e : z.1 ∩ z.2.erase i = z.1 ∩ z.2 := by ext; simp; grind
    rw [e,Finset.card_erase_of_mem y,b]
    exact ⟨⟨⟨fun j hj => Finset.mem_erase.mpr ⟨fun e => x (e ▸ hj),l hj⟩,c⟩,
      ⟨Finset.erase_subset_erase _ r,rfl⟩⟩,h⟩
  · intro z hz
    simp only [F,T,Finset.mem_filter,Finset.mem_product,Finset.mem_powersetCard] at hz ⊢
    obtain ⟨⟨⟨l,c⟩,⟨r,b⟩⟩,h⟩ := hz
    have x : i ∉ z.1 := fun t => (Finset.mem_erase.mp (l t)).1 rfl
    have y : i ∉ z.2 := fun t => (Finset.mem_erase.mp (r t)).1 rfl
    have e : z.1 ∩ insert i z.2 = z.1 ∩ z.2 := by ext; simp; grind
    rw [e,Finset.card_insert_of_notMem y,b]
    exact ⟨⟨⟨⟨l.trans (Finset.erase_subset _ _),c⟩,
      ⟨Finset.insert_subset hiR (r.trans (Finset.erase_subset _ _)),rfl⟩⟩,h⟩,
      Finset.mem_insert_self _ _,x⟩
