import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Choose
open Finset
set_option maxHeartbeats 2500000 in

theorem Conjectures.Goldbach.TmPairExclusionReconfiguration : (by
  exact
    ∀ (n : ℕ) (F : Fin n → Bool → Fin n → Bool → Prop) (x y : Fin n → Bool),
      let good := fun z : Fin n → Bool => ∀ i j, ¬ F i (z i) j (z j)
      let step := fun u v : Fin n → Bool =>
        ∃ i, u i ≠ v i ∧ ∀ j, j ≠ i → u j = v j
      let path := fun t : ℕ => ∃ z : ℕ → Fin n → Bool,
        z 0 = x ∧ z t = y ∧ (∀ i, i ≤ t → good (z i)) ∧
          (∀ i, i < t → step (z i) (z (i+1)))
      let d := ((List.finRange n).filter (fun i => x i != y i)).length
      let orderable := ∃ ord : Fin n → ℕ, ∀ i j, i ≠ j → x i ≠ y i → x j ≠ y j →
        (F i (y i) j (x j) ∨ F j (x j) i (y i)) → ord j < ord i
      good x → good y → ((∃ t, path t) ↔ orderable) ∧ (orderable → path d)) := by
  classical
  intro n F x y good step path d orderable gx gy
  have build : orderable → path d := by
    rintro ⟨r,hr⟩
    let D := ((List.finRange n).filter (fun i => x i != y i)).toFinset
    have md (i : Fin n) : i ∈ D ↔ x i ≠ y i := by simp [D]
    let mask (S : Finset (Fin n)) (i : Fin n) := if i ∈ S then y i else x i
    let init (S : Finset (Fin n)) := ∀ i ∈ S, ∀ j ∈ D, r j < r i → j ∈ S
    have valid (S : Finset (Fin n)) (sub : S ⊆ D) (hs : init S) : good (mask S) := by
      intro i j h
      unfold mask at h
      split_ifs at h with hi hj hj
      · exact gy i j h
      · by_cases eq : x j=y j
        · rw [eq] at h
          exact gy i j h
        exact hj (hs i hi j ((md j).mpr eq)
          (hr i j (fun e => hj (e ▸ hi)) ((md i).mp (sub hi)) eq (.inl h)))
      · by_cases eq : x i=y i
        · rw [eq] at h
          exact gy i j h
        exact hi (hs j hj i ((md i).mpr eq)
          (hr j i (fun e => hi (e ▸ hj)) ((md j).mp (sub hj)) eq (.inr h)))
      · exact gx i j h
    have go (S : Finset (Fin n)) (sub : S ⊆ D) (hs : init S) :
        ∃ z : ℕ → Fin n → Bool, z 0=x ∧ z S.card=mask S ∧
          (∀ i, i ≤ S.card → good (z i)) ∧ (∀ i, i < S.card → step (z i) (z (i+1))) := by
      induction S using Finset.strongInductionOn with
      | _ S ih =>
        rcases S.eq_empty_or_nonempty with e|ne
        · subst S
          exact ⟨fun _ => x,rfl,by funext i;simp [mask],fun _ _ => gx,by simp⟩
        obtain ⟨a,ha,maxa⟩ := exists_max_image S r ne
        let U := S.erase a
        have hu : init U := by
          intro i hi j hj lt
          have ii := (mem_erase.mp hi).2
          exact mem_erase.mpr ⟨fun eq => (not_le.mpr lt) (eq.symm ▸ maxa i ii),hs i ii j hj lt⟩
        obtain ⟨z,h0,hend,hg,hw⟩ := ih U (erase_ssubset ha) (Subset.trans (erase_subset _ _) sub) hu
        have card : U.card+1=S.card := card_erase_add_one ha
        rw [← card]
        refine ⟨fun t => if t ≤ U.card then z t else mask S,by simp [h0],by simp,?_,?_⟩
        · intro i hi
          dsimp only
          split
          next h => exact hg _ h
          next => exact valid S sub hs
        · intro i hi
          dsimp only
          rw [ite_eq_left (by omega)]
          split
          next h => exact hw i (by omega)
          next h =>
            rw [show i=U.card by omega,hend]
            refine ⟨a,?_,?_⟩
            · simpa [mask,U,ha] using (md a).mp (sub ha)
            · intro j hj
              simp [mask,U,hj]
    have last : mask D=y := by
      funext i
      unfold mask
      split
      · rfl
      next h => exact not_not.mp (mt (md i).mpr h)
    have hd : D.card=d := List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)
    have p := go D (Subset.refl _) (fun _ _ _ hj _ => hj)
    rw [last,hd] at p
    exact p
  refine ⟨⟨?_,fun h => ⟨d,build h⟩⟩,build⟩
  rintro ⟨t,z,h0,hend,hg,hs⟩
  have ex (j : Fin n) : ∃ i, z i j = y j := ⟨t,by rw [hend]⟩
  let r (j : Fin n) := Nat.find (ex j)
  have spec (j : Fin n) : z (r j) j=y j := Nat.find_spec (ex j)
  refine ⟨r,?_⟩
  intro i j ne xi xj bad
  have ti : r i ≤ t := Nat.find_min' (ex i) (by rw [hend])
  have pi : 0 < r i := by
    by_contra! h
    have e := spec i
    rw [show r i=0 by omega,h0] at e
    exact xi e
  have sub : r i-1+1=r i := by omega
  obtain ⟨k,hk,rest⟩ := hs (r i-1) (by omega)
  rw [sub] at rest
  have ik : i=k := by
    by_contra h
    exact Nat.find_min (ex i) (show r i-1 < r i by omega) ((rest i h).trans (spec i))
  have changed : z (r i) j ≠ x j := by
    intro e
    rcases bad with b|b
    · exact hg _ ti i j (by rw [spec i,e];exact b)
    · exact hg _ ti j i (by rw [spec i,e];exact b)
  have eq : z (r i) j = y j := by
    cases ex' : x j <;> cases ey : y j <;> cases ez : z (r i) j <;> simp [ex',ey,ez] at xj changed ⊢
  have t' : r j ≤ r i-1 := Nat.find_min' (ex j) ((rest j (by rw [← ik];exact ne.symm)).trans eq)
  omega
