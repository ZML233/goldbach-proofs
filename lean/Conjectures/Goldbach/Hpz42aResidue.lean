import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Powerset

open Finset
set_option maxHeartbeats 600000 in

theorem Conjectures.Goldbach.Hpz42aResidue : (by
  classical
  exact
    ∀ (T P : Finset ℕ) (N : ℕ → Finset ℕ) (w : ℕ → ℚ) (B : ℚ) (k : ℕ),
      0 < k → (∀ p ∈ P, 0 < p ∧ 0 ≤ w p) →
      (∀ i ∈ T, N i ⊆ T.erase i) →
      let bad := fun S : Finset ℕ => ∑ p ∈ P.filter (fun p =>
        ¬ ∃ a : ℕ, a ≠ 0 ∧ ∀ x ∈ S, x % p = a), w p
      (∀ i ∈ T, ∀ j ∈ N i, bad {i,j} ≤ B) →
      (∑ i ∈ T, (N i).card.choose k) ≤
        (k+1) * (((T.powersetCard (k+1)).filter (fun S => bad S ≤ k*B)).card)) := by
  classical
  intro T P N w B k hk hw hn bad hb
  let G := fun (p : ℕ) (S : Finset ℕ) => ∃ a : ℕ, a ≠ 0 ∧ ∀ x ∈ S, x % p = a
  let c := fun (S : Finset ℕ) (p : ℕ) => if ¬ G p S then w p else 0
  have cost (S : Finset ℕ) : bad S = ∑ p ∈ P, c S p := by
    dsimp only [bad]
    rw [sum_filter]
  have bound (i : ℕ) (hi : i ∈ T) (X : Finset ℕ) (hx : X ⊆ N i)
      (hxk : X.card = k) : bad (insert i X) ≤ k*B := by
    calc
      _ ≤ ∑ j ∈ X, bad {i,j} := by
        simp only [cost]
        rw [sum_comm (s := X)]
        apply sum_le_sum
        intro p hp
        have nn (j : ℕ) (_ : j ∈ X) : 0 ≤ c {i,j} p := by
          unfold c
          split
          · exact (hw p hp).2
          · exact le_rfl
        by_cases he : G p (insert i X)
        · apply le_trans _ (sum_nonneg nn)
          simp [c,he]
        have hex : ∃ j ∈ X, ¬ G p {i,j} := by
          by_contra h
          have hg (j : ℕ) (hj : j ∈ X) : G p {i,j} := by
            by_contra hn'
            exact h ⟨j,hj,hn'⟩
          obtain ⟨j,hj⟩ := card_pos.mp (hxk.symm ▸ hk : 0 < X.card)
          obtain ⟨a,ha,ha'⟩ := hg j hj
          apply he
          refine ⟨a,ha,?_⟩
          intro x hmem
          rcases mem_insert.mp hmem with rfl | hx'
          · exact ha' _ (mem_insert_self _ _)
          obtain ⟨b,_,h'⟩ := hg x hx'
          exact (h' x (by simp)).trans ((h' i (by simp)).symm.trans (ha' i (by simp)))
        obtain ⟨j,hj,hbad⟩ := hex
        exact le_trans (show c (insert i X) p ≤ c {i,j} p by simp [c,he,hbad])
          (single_le_sum nn hj)
      _ ≤ ∑ _j ∈ X, B := sum_le_sum fun j hj => hb i hi j (hx hj)
      _ = k*B := by rw [sum_const,hxk,nsmul_eq_mul]
  let C := (T.powersetCard (k+1)).filter (fun S => bad S ≤ k*B)
  let L : Finset (Σ _ : ℕ, Finset ℕ) := T.sigma (fun i => (N i).powersetCard k)
  let R : Finset (Σ _ : Finset ℕ, ℕ) := C.sigma (fun S => S)
  let f : (Σ _ : ℕ, Finset ℕ) → (Σ _ : Finset ℕ, ℕ) := fun z => ⟨insert z.1 z.2,z.1⟩
  let g : (Σ _ : Finset ℕ, ℕ) → (Σ _ : ℕ, Finset ℕ) := fun z => ⟨z.2,z.1.erase z.2⟩
  have back (z) (hz : z ∈ L) : g (f z) = z := by
    rcases z with ⟨i,X⟩
    simp only [L,mem_sigma,mem_powersetCard] at hz
    have hu : i ∉ X := fun hh => (mem_erase.mp (hn i hz.1 (hz.2.1 hh))).1 rfl
    simp only [g,f,erase_insert hu]
  calc
    _ = L.card := by simp only [L,card_sigma,card_powersetCard]
    _ ≤ R.card := by
      refine card_le_card_of_injOn f ?_ (fun u hu v hv he =>
        (back u hu).symm.trans ((congrArg g he).trans (back v hv)))
      rintro ⟨i,X⟩ hz
      change (⟨i,X⟩ : Σ _ : ℕ, Finset ℕ) ∈ L at hz
      simp only [L,mem_sigma,mem_powersetCard] at hz
      obtain ⟨hi,hx,hxk⟩ := hz
      have hu : i ∉ X := fun hh => (mem_erase.mp (hn i hi (hx hh))).1 rfl
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,
        bound i hi X hx hxk⟩,mem_insert_self _ _⟩
      · exact insert_subset hi ((hx.trans (hn i hi)).trans (erase_subset _ _))
      · exact (card_insert_of_notMem hu).trans (by rw [hxk])
    _ = (k+1)*C.card := by
      dsimp only [R]
      rw [card_sigma, sum_const_nat (m := k+1) (fun S hS =>
        (mem_powersetCard.mp (mem_filter.mp hS).1).2), Nat.mul_comm]
