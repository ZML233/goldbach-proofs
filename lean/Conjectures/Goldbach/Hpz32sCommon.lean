import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset

theorem Conjectures.Goldbach.Hpz32sCommon : (by
  classical
  exact
    ∀ (n k : ℕ) (Q : Finset ℕ) (F : Fin n → Finset (Finset ℕ)), 0 < n →
      (∀ i, F i ⊆ Q.powersetCard (k+1)) →
      (∑ C ∈ Q.powersetCard k, ∏ i : Fin n, ((F i).filter (fun S => C ⊆ S)).card) =
        ((Fintype.piFinset F).filter (fun f =>
          (∃ i j, f i ≠ f j) ∧ ∃ C ∈ Q.powersetCard k, ∀ i, C ⊆ f i)).card +
        (k+1) * ((Q.powersetCard (k+1)).filter (fun S => ∀ i, S ∈ F i)).card) := by
  classical
  intro n k Q F hn hF
  let i₀ : Fin n := ⟨0,hn⟩
  let P := Fintype.piFinset F
  let G (f : Fin n → Finset ℕ) := (Q.powersetCard k).filter (fun C => ∀ i, C ⊆ f i)
  let V (f : Fin n → Finset ℕ) := ∃ i j, f i ≠ f j
  let H (f : Fin n → Finset ℕ) := ∃ C ∈ Q.powersetCard k, ∀ i, C ⊆ f i
  have prop : ∀ f ∈ P, ∀ i, f i ⊆ Q ∧ (f i).card = k+1 := by
    intro f hf i
    exact mem_powersetCard.mp (hF i (Fintype.mem_piFinset.mp hf i))
  have con : ∀ f : Fin n → Finset ℕ, ¬V f → ∀ i, f i = f i₀ := by
    intro f h i
    exact Classical.byContradiction fun e => h ⟨i,i₀,e⟩
  have hc : (P.filter (fun f => ¬V f)).card =
      ((Q.powersetCard (k+1)).filter (fun S => ∀ i, S ∈ F i)).card := by
    refine card_bij (fun f _ => f i₀) ?_ ?_ ?_
    · intro f hf
      obtain ⟨hf,h⟩ := mem_filter.mp hf
      refine mem_filter.mpr ⟨mem_powersetCard.mpr (prop f hf i₀),?_⟩
      intro i
      rw [← con f h i]
      exact Fintype.mem_piFinset.mp hf i
    · intro f hf g hg e
      funext i
      exact (con f (mem_filter.mp hf).2 i).trans (e.trans (con g (mem_filter.mp hg).2 i).symm)
    · intro S h
      refine ⟨fun _ => S, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (mem_filter.mp h).2,?_⟩,rfl⟩
      rintro ⟨i,j,hij⟩
      exact hij rfl
  have hg : ∀ f ∈ P, (G f).card =
      (if V f ∧ H f then 1 else 0) + (if ¬V f then k+1 else 0) := by
    intro f hf
    by_cases hv : V f
    · by_cases hh : H f
      · simp only [hv,hh,and_self,ite_true,not_true_eq_false,ite_false,add_zero]
        obtain ⟨C,hC,hsub⟩ := hh
        obtain ⟨i,j,hne⟩ := hv
        have hlt : (f i ∩ f j).card < k+1 := by
          by_contra! h
          apply hne
          exact (eq_of_subset_of_card_le inter_subset_left ((prop f hf i).2.le.trans h)).symm.trans
            (eq_of_subset_of_card_le inter_subset_right ((prop f hf j).2.le.trans h))
        refine card_eq_one.mpr ⟨C,?_⟩
        ext D
        rw [mem_singleton]
        constructor
        · intro hd
          obtain ⟨hd,hs⟩ := mem_filter.mp hd
          have hd' := (mem_powersetCard.mp hd).2
          have hc' := (mem_powersetCard.mp hC).2
          exact (eq_of_subset_of_card_le (subset_inter (hs i) (hs j)) (by omega)).trans
            (eq_of_subset_of_card_le (subset_inter (hsub i) (hsub j)) (by omega)).symm
        · rintro rfl
          exact mem_filter.mpr ⟨hC,hsub⟩
      · have he : G f = ∅ := filter_eq_empty_iff.mpr (fun C hC hs => hh ⟨C,hC,hs⟩)
        simp [he,hv,hh]
    · have he : G f = (f i₀).powersetCard k := by
        ext C
        simp only [G,mem_filter,mem_powersetCard]
        constructor
        · exact fun h => ⟨h.2 i₀,h.1.2⟩
        · rintro ⟨hs,hk⟩
          refine ⟨⟨hs.trans (prop f hf i₀).1,hk⟩,fun i => ?_⟩
          rw [con f hv i]
          exact hs
      simp only [he,card_powersetCard,(prop f hf i₀).2,Nat.choose_succ_self_right]
      simp [hv]
  calc
    _ = ∑ C ∈ Q.powersetCard k, ∑ f ∈ P, if ∀ i, C ⊆ f i then 1 else 0 := by
      refine sum_congr rfl fun C _ => ?_
      have he : P.filter (fun f => ∀ i, C ⊆ f i) =
          Fintype.piFinset (fun i => (F i).filter (fun S => C ⊆ S)) := by
        ext f
        simp only [P,mem_filter,Fintype.mem_piFinset,forall_and]
      rw [sum_boole,he,Fintype.card_piFinset,Nat.cast_id]
    _ = ∑ f ∈ P, (G f).card := by
      rw [sum_comm]
      refine sum_congr rfl fun f _ => ?_
      rw [sum_boole,Nat.cast_id]
    _ = _ := by
      rw [sum_congr rfl hg, sum_add_distrib, sum_boole, Nat.cast_id, ← sum_filter,
        sum_const, hc, nsmul_eq_mul, Nat.cast_id, mul_comm]
