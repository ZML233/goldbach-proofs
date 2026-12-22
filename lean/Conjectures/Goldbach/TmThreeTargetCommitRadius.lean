import Mathlib

/- Construct binary centers by adjusting a coordinate median. -/

section
namespace UT
def dist {n : ℕ} (x y : Fin n → Bool) := (Finset.univ.filter fun i => x i ≠ y i).card
end UT
end

section
namespace UT
open Finset

private lemma dsum {n : ℕ} (x y : Fin n → Bool) :
    dist x y = ∑ i, if x i ≠ y i then (1 : ℕ) else 0 := by
  rw [dist,← sum_filter]
  simp

theorem med {n : ℕ} (x y z : Fin n → Bool) :
    ∃ m : Fin n → Bool, dist m x + dist m y = dist x y ∧
      dist m x + dist m z = dist x z ∧ dist m y + dist m z = dist y z := by
  refine ⟨fun i => if x i = y i then x i else z i, ?_, ?_, ?_⟩
  all_goals
    rw [dsum,dsum,dsum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases x i <;> cases y i <;> cases z i <;> decide

theorem tri {n : ℕ} (x y z : Fin n → Bool) :
    dist x z ≤ dist y x + dist y z := by
  rw [dsum,dsum,dsum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  cases x i <;> cases y i <;> cases z i <;> decide

end UT
end

section
namespace UT
open Finset
theorem changeDist {n r : ℕ} (m x : Fin n → Bool) (h : r ≤ dist m x) :
    ∃ c, dist c x ≤ r ∧ dist m c + r ≤ dist m x := by
  let S := univ.filter (fun i => m i ≠ x i)
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq (s:=S) h
  let c := fun i => if i ∈ T then m i else x i
  refine ⟨c, ?_, ?_⟩
  · rw [← he]
    apply card_le_card
    intro i hi
    by_contra hn
    simp [c,hn] at hi
  · have hc : dist m c ≤ (S \ T).card := by
      apply card_le_card
      intro i hi
      by_cases hiT : i ∈ T
      · simp [c,hiT] at hi
      · simpa [S,c,hiT] using hi
    have := card_sdiff_add_card_eq_card ht
    change _ ≤ S.card
    omega
theorem conv {n : ℕ} (x y : Fin n → Bool) :
    ((List.finRange n).filter (fun i => decide (x i ≠ y i))).length = dist x y := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext i
  simp
end UT
end

section
namespace UT
open Finset

private def row (i : Fin 4) (j : Fin 3) : Bool := decide (i.val ≠ 0 ∧ i.val ≠ j.val+1)

private lemma pairs : ∀ i j : Fin 4, i ≠ j →
    (∑ k : Fin 3, if row i k ≠ row j k then 1 else 0) = (2:ℕ) := by decide

private lemma cols : ∀ (k : Fin 3) (b : Bool),
    (∑ i : Fin 4, if b ≠ row i k then 1 else 0) = (2:ℕ) := by decide

private lemma countD {n : ℕ} (x y : Fin n → Bool) :
    dist x y = ∑ i : Fin n, if x i ≠ y i then 1 else 0 := by
  rw [← sum_filter]
  simp [dist]

theorem four : ∀ h : ℕ, 1 ≤ h → ∃ X : Fin 4 → Fin (3*h) → Bool,
      (∀ i j, i ≠ j → dist (X i) (X j) = 2*h) ∧
      (∀ c : Fin (3*h) → Bool, ∃ i, 3*h ≤ 2 * dist c (X i)) := by
  intro h _
  let e : Fin 3 × Fin h ≃ Fin (3*h) := finProdFinEquiv
  let X (i : Fin 4) (k : Fin (3*h)) := row i (e.symm k).1
  refine ⟨X,?_,?_⟩
  · intro i j hij
    rw [countD,← Equiv.sum_comp e,Fintype.sum_prod_type]
    simp only [X,Equiv.symm_apply_apply,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      ← mul_sum,pairs i j hij]
    exact Nat.mul_comm _ _
  · intro c
    have hs : ∑ i, dist c (X i) = 3*h*2 := by
      simp_rw [countD]
      rw [sum_comm]
      simp only [X,cols,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    by_contra! hbad
    have hv : (∑ i, 2 * dist c (X i)) < ∑ _ : Fin 4, 3*h :=
      sum_lt_sum_of_nonempty univ_nonempty fun i _ => hbad i
    rw [← mul_sum,hs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hv
    omega
end UT
end

section
theorem Conjectures.Goldbach.TmThreeTargetCommitRadius : (by
  exact
    let dist := fun {n : ℕ} (x y : Fin n → Bool) =>
      ((List.finRange n).filter (fun i => decide (x i ≠ y i))).length
    (∀ (n r : ℕ) (x y z : Fin n → Bool),
      (∃ c : Fin n → Bool, dist c x ≤ r ∧ dist c y ≤ r ∧ dist c z ≤ r) ↔
      dist x y ≤ 2*r ∧ dist x z ≤ 2*r ∧ dist y z ≤ 2*r) ∧
    (∀ h : ℕ, 1 ≤ h → ∃ X : Fin 4 → Fin (3*h) → Bool,
      (∀ i j, i ≠ j → dist (X i) (X j) = 2*h) ∧
      (∀ c : Fin (3*h) → Bool, ∃ i, 3*h ≤ 2 * dist c (X i)))) := by
  dsimp only
  simp only [UT.conv]
  refine ⟨?_,UT.four⟩
  intro n r x y z
  constructor
  · rintro ⟨c,hx,hy,hz⟩
    have := UT.tri x c y
    have := UT.tri x c z
    have := UT.tri y c z
    omega
  rintro ⟨hxy,hxz,hyz⟩
  obtain ⟨m,e,f,g⟩ := UT.med x y z
  by_cases hx : r ≤ UT.dist m x
  · obtain ⟨c,u,v⟩ := UT.changeDist m x hx
    have := UT.tri c m y
    have := UT.tri c m z
    exact ⟨c,u,by omega,by omega⟩
  by_cases hy : r ≤ UT.dist m y
  · obtain ⟨c,u,v⟩ := UT.changeDist m y hy
    have := UT.tri c m x
    have := UT.tri c m z
    exact ⟨c,by omega,u,by omega⟩
  by_cases hz : r ≤ UT.dist m z
  · obtain ⟨c,u,v⟩ := UT.changeDist m z hz
    have := UT.tri c m x
    have := UT.tri c m y
    exact ⟨c,by omega,by omega,u⟩
  exact ⟨m,by omega,by omega,by omega⟩
end
