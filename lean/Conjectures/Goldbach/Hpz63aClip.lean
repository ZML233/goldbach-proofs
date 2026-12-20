import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin

theorem Conjectures.Goldbach.Hpz63aClip : (by
  classical
  exact
    ∀ (m n c g r K : ℕ) (E : Finset (Fin m × Fin n)) (col : Fin m × Fin n → Fin c)
      (grp : Fin c → Fin g) (s : Fin g → ℕ) (X : Finset (Fin m)) (Y : Finset (Fin n)),
      let F := E.filter fun e => e.1 ∉ X ∧ e.2 ∉ Y
      (∀ R : Finset (Fin c), R.card ≤ r →
        (∀ j, (R.filter fun i => grp i = j).card ≤ s j) →
        K ≤ (F.filter fun e => col e ∉ R).card) ↔
      ∃ (t : ℕ) (u : Fin g → ℕ),
        K + r*t + (∑ j, s j * u j) ≤
          ∑ i : Fin c, min (t + u (grp i)) (F.filter fun e => col e = i).card) := by
  classical
  intro m n c g r K E col grp s X Y F
  let w := fun i => (F.filter fun e => col e = i).card
  let C := fun (R : Finset (Fin c)) j => (R.filter fun i => grp i = j).card
  have fiber (R : Finset (Fin c)) :
      (∑ i ∈ Rᶜ, w i) = (F.filter fun e => col e ∉ R).card := by
    have a (i) : w i = ∑ e ∈ F, if col e=i then 1 else 0 := by rw [← Finset.sum_filter];simp [w]
    simp_rw [a]
    rw [Finset.sum_comm]
    have z : (F.filter fun e => col e ∉ R).card = ∑ e ∈ F, if col e ∉ R then 1 else 0 := by
      rw [← Finset.sum_filter];simp
    rw [z]
    simp
  have prices (R : Finset (Fin c)) (t) (u : Fin g → ℕ) :
      (∑ i ∈ R, (t+u (grp i))) = R.card*t + ∑ j, C R j*u j := by
    rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul]
    have a (j) : C R j*u j = ∑ i ∈ R, if grp i=j then u j else 0 := by
      rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    simp_rw [a]
    rw [Finset.sum_comm]
    simp
  constructor
  · intro H
    let T := (Finset.univ : Finset (Fin c)).powerset.filter (fun R => R.card ≤ r ∧ ∀ j, C R j ≤ s j)
    obtain ⟨R,mem,top⟩ := Finset.exists_max_image T (fun R => ∑ i ∈ R, w i) ⟨∅,by simp [T,C]⟩
    obtain ⟨bd,cap⟩ := (Finset.mem_filter.mp mem).2
    have opt (A : Finset (Fin c)) (ha : A.card ≤ r) (hc : ∀ j, C A j ≤ s j) :
        (∑ i ∈ A, w i) ≤ ∑ i ∈ R, w i := top A (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.subset_univ _),ha,hc⟩)
    have ins (A : Finset (Fin c)) (i) (h : i ∉ A) (j) :
        C (insert i A) j = C A j + if grp i = j then 1 else 0 := by
      unfold C
      rw [Finset.filter_insert]
      split
      · rw [Finset.card_insert_of_notMem (by simp [h])]
      simp
    have swap (i) (hi : i ∈ R) (l) (hl : l ∉ R)
        (cond : grp i = grp l ∨ C R (grp l) < s (grp l)) : w l ≤ w i := by
      have m : l ∉ R.erase i := fun h => hl (Finset.mem_of_mem_erase h)
      have z (j) := ins (R.erase i) i (Finset.notMem_erase _ _) j
      simp only [Finset.insert_erase hi] at z
      have v := opt (insert l (R.erase i)) (by
        rw [Finset.card_insert_of_notMem m,Finset.card_erase_of_mem hi]
        have := Finset.card_pos.mpr ⟨i,hi⟩
        omega) (by
          intro j
          rw [ins _ l m]
          have u := cap j
          have b := z j
          by_cases h : grp l = j
          · subst j
            rcases cond with eq|lt
            · rw [eq] at b
              omega
            split <;> omega
          simp [h]
          omega)
      rw [Finset.sum_insert m] at v
      have a := Finset.sum_erase_add R w hi
      omega
    let A := Rᶜ.filter fun i => C R (grp i) < s (grp i)
    let t := A.sup w
    let B := fun j => Rᶜ.filter fun i => grp i=j
    let u := fun j => (B j).sup w - t
    have paid : R.card*t = r*t := by
      rcases bd.eq_or_lt with e|lt
      · rw [e]
      have z : t ≤ 0 := by
        apply Finset.sup_le
        intro i hi
        obtain ⟨m,h⟩ := Finset.mem_filter.mp hi
        have e := Finset.mem_compl.mp m
        have v := opt (insert i R) (by rw [Finset.card_insert_of_notMem e];omega) (by
          intro j
          rw [ins R i e]
          by_cases k : grp i = j
          · subst j
            simp
            omega
          simpa [k] using cap j)
        rw [Finset.sum_insert e] at v
        omega
      simp [Nat.eq_zero_of_le_zero z]
    have p (j) : C R j*u j = s j*u j := by
      rcases (cap j).eq_or_lt with e|lt
      · rw [e]
      have l : (B j).sup w ≤ t := by
        apply Finset.sup_le
        intro i hi
        obtain ⟨m,h⟩ := Finset.mem_filter.mp hi
        exact Finset.le_sup (f := w) (show i ∈ A from Finset.mem_filter.mpr ⟨m,by rwa [h]⟩)
      simp [u,Nat.sub_eq_zero_of_le l]
    have low (i) (hi : i ∈ R) : t + u (grp i) ≤ w i := by
      have a : t ≤ w i := by
        apply Finset.sup_le
        intro l hl
        obtain ⟨m,h⟩ := Finset.mem_filter.mp hl
        exact swap i hi l (Finset.mem_compl.mp m) (.inr h)
      have b : (B (grp i)).sup w ≤ w i := by
        apply Finset.sup_le
        intro l hl
        obtain ⟨m,h⟩ := Finset.mem_filter.mp hl
        exact swap i hi l (Finset.mem_compl.mp m) (.inl h.symm)
      unfold u
      omega
    have high (i) (hi : i ∈ Rᶜ) : w i ≤ t+u (grp i) := by
      have l : w i ≤ (B (grp i)).sup w := Finset.le_sup (f := w) (Finset.mem_filter.mpr ⟨hi,rfl⟩)
      unfold u
      omega
    refine ⟨t,u,?_⟩
    rw [← Finset.sum_add_sum_compl R,
      Finset.sum_congr rfl (fun i hi => min_eq_left (low i hi)),
      Finset.sum_congr (s₁ := Rᶜ) rfl (fun i hi => min_eq_right (high i hi)),prices,paid,fiber]
    simp_rw [p]
    have := H R bd cap
    omega
  rintro ⟨t,u,h⟩ R bd cap
  rw [← Finset.sum_add_sum_compl R] at h
  have a := Finset.sum_le_sum (s := R) (fun i _ => min_le_left (t+u (grp i)) (w i))
  have b := Finset.sum_le_sum (s := Rᶜ) (fun i _ => min_le_right (t+u (grp i)) (w i))
  rw [prices] at a
  rw [fiber] at b
  have f := Finset.sum_le_sum (s := Finset.univ) (fun j _ => Nat.mul_le_mul_right (u j) (cap j))
  have e := Nat.mul_le_mul_right t bd
  change K + r*t + (∑ j, s j*u j) ≤ (∑ i ∈ R, min (t+u (grp i)) (w i)) +
    ∑ i ∈ Rᶜ, min (t+u (grp i)) (w i) at h
  unfold C at a
  omega
