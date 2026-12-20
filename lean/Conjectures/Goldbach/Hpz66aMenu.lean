import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz66aMenu : (by
  classical
  exact
    ∀ (n : ℕ) (a b : Fin n → Fin 3 → ℚ),
      (∀ i, a i 0 = 0 ∧ b i 0 = 0) →
      (∀ i j, 0 ≤ a i j ∧ (j ≠ 0 → 0 < b i j)) →
      let A := fun p : Fin n → Fin 3 => ∑ i, a i (p i)
      let B := fun p : Fin n → Fin 3 => ∑ i, b i (p i)
      ∃ R : Finset (Fin n → Fin 3), R.card ≤ 2*n+1 ∧
        ∀ u v : ℚ, 0 < u → 0 < v →
          ∀ p : Fin n → Fin 3,
            (∀ q, (u+A q)^2 / (v+B q) ≤ (u+A p)^2 / (v+B p)) →
            ∃ r ∈ R, A r = A p ∧ B r = B p) := by
  classical

  have expose :
    ∀ (n : ℕ) (a b : Fin n → Fin 3 → ℚ),
      (∀ i, a i 0 = 0 ∧ b i 0 = 0) →
      (∀ i j, 0 ≤ a i j ∧ (j ≠ 0 → 0 < b i j)) →
      let A := fun p : Fin n → Fin 3 => ∑ i, a i (p i)
      let B := fun p : Fin n → Fin 3 => ∑ i, b i (p i)
      ∀ u v : ℚ, 0 < u → 0 < v →
        ∀ p : Fin n → Fin 3,
          (∀ q, (u+A q)^2 / (v+B q) ≤ (u+A p)^2 / (v+B p)) →
          let t := (u+A p)/(v+B p)
          ∀ i j, a i j ≠ a i (p i) ∨ b i j ≠ b i (p i) →
            2*a i j - t*b i j < 2*a i (p i) - t*b i (p i) := by
  
    intro n a b z pos A B u v hu hv p top t i j diff
    let q := Function.update p i j
    have bp (p) : 0 < v+B p := by
      apply add_pos_of_pos_of_nonneg hv
      apply Finset.sum_nonneg
      intro k _
      by_cases h : p k = 0
      · rw [h,(z k).2]
      exact ((pos k _).2 h).le
    have ap : 0 < u+A p := add_pos_of_pos_of_nonneg hu (Finset.sum_nonneg fun k _ => (pos k _).1)
    have eq (f : Fin n → Fin 3 → ℚ) :
        (∑ k, f k (q k)) = (∑ k, f k (p k)) + (f i j-f i (p i)) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),← Finset.sum_erase_add Finset.univ
        (fun k => f k (p k)) (Finset.mem_univ i)]
      have s (k) (h : k ∈ Finset.univ.erase i) : f k (q k) = f k (p k) := by
        simp [q,(Finset.mem_erase.mp h).1]
      rw [Finset.sum_congr rfl s]
      simp [q]
      ring
    have h := (div_le_div_iff₀ (bp q) (bp p)).mp (top q)
    have e : A q = A p+(a i j-a i (p i)) := eq a
    have f : B q = B p+(b i j-b i (p i)) := eq b
    rw [e,f] at h
    have t1 : t*(v+B p)=u+A p := div_mul_cancel₀ _ (bp p).ne'
    have l : (u+A p)*(2*(a i j-a i (p i))-t*(b i j-b i (p i)))+(a i j-a i (p i))^2 ≤ 0 := by
      apply le_of_mul_le_mul_right _ (bp p)
      linarith [congrArg (fun r => (u+A p)*(b i j-b i (p i))*r) t1]
    by_contra! k
    have r : 0 ≤ 2*(a i j-a i (p i))-t*(b i j-b i (p i)) := by linarith
    have m := mul_nonneg ap.le r
    have a1 : a i j = a i (p i) := by nlinarith
    have t2 : 0 < t := div_pos ap (bp p)
    have a2 : b i j = b i (p i) := by
      have s := (mul_eq_zero.mp (show (u+A p)*(2*(a i j-a i (p i))-t*(b i j-b i (p i))) = 0 by
        linarith [sq_nonneg (a i j-a i (p i))])).resolve_left ap.ne'
      nlinarith
    exact diff.elim (fun h => h a1) (fun h => h a2)
  have sweep :
    ∀ (n : ℕ) (a b : Fin n → Fin 3 → ℚ),
      let S := fun (t : ℚ) i j => 2*a i j - t*b i j
      let W := fun p : Fin n → Fin 3 => ∃ t : ℚ, 0 < t ∧
        ∀ i j, S t i j ≤ S t i (p i) ∧ (S t i j = S t i (p i) → p i ≤ j)
      (Finset.univ.filter W).card ≤ 2*n+1 := by
  
    intro n a b S W
    let I := Finset.univ.filter W
    let F := fun i j => Finset.univ.filter (fun k => b i k < b i j)
    let R := fun p : Fin n → Fin 3 => ∑ i, (F i (p i)).card
    have bd (i j) : (F i j).card ≤ 2 := by
      have sub : F i j ⊆ Finset.univ.erase j := by
        intro k h
        exact Finset.mem_erase.mpr ⟨fun e => (Finset.mem_filter.mp h).2.ne (congrArg (b i) e),Finset.mem_univ _⟩
      simpa using Finset.card_le_card sub
    have cmp (p q : Fin n → Fin 3) (t u : ℚ) (h : t ≤ u)
        (hp : ∀ i j, S t i j ≤ S t i (p i) ∧ (S t i j = S t i (p i) → p i ≤ j))
        (hq : ∀ i j, S u i j ≤ S u i (q i) ∧ (S u i j = S u i (q i) → q i ≤ j))
        (eq : R p = R q) : p = q := by
      have strict (i) (ne : p i ≠ q i) : b i (q i) < b i (p i) := by
        have l := hp i (q i)
        have r := hq i (p i)
        unfold S at l r
        by_contra! bad
        have e := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr bad)
        exact ne (le_antisymm (l.2 (by linarith [l.1,r.1])) (r.2 (by linarith [l.1,r.1])))
      have rank (i) (ne : p i ≠ q i) : (F i (q i)).card < (F i (p i)).card := by
        apply Finset.card_lt_card
        refine ⟨?_,?_⟩
        · intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2.trans (strict i ne)⟩
        intro s
        have l := s (show q i ∈ F i (p i) from Finset.mem_filter.mpr ⟨Finset.mem_univ _,strict i ne⟩)
        exact lt_irrefl _ (Finset.mem_filter.mp l).2
      funext i
      by_contra ne
      apply eq.not_gt
      apply Finset.sum_lt_sum _ ⟨i,Finset.mem_univ _,rank i ne⟩
      intro j _
      by_cases e : p j=q j
      · rw [e]
      exact (rank j e).le
    have inj : Set.InjOn R ↑I := by
      intro p m q l eq
      obtain ⟨t,_,hp⟩ := (Finset.mem_filter.mp m).2
      obtain ⟨u,_,hq⟩ := (Finset.mem_filter.mp l).2
      rcases le_total t u with z|z
      · exact cmp p q t u z hp hq eq
      exact (cmp q p u t z hq hp eq.symm).symm
    have sub : I.image R ⊆ Finset.range (2*n+1) := by
      apply Finset.image_subset_iff.mpr
      intro p _
      apply Finset.mem_range.mpr
      apply Nat.lt_succ_of_le
      apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => bd i (p i))).trans
      simp [mul_comm]
    have l := Finset.card_le_card sub
    rw [Finset.card_image_of_injOn inj,Finset.card_range] at l
    exact l
  intro n a b z h A B
  let S := fun (t : ℚ) i j => 2*a i j-t*b i j
  let W := fun p : Fin n → Fin 3 => ∃ t : ℚ, 0 < t ∧
    ∀ i j, S t i j ≤ S t i (p i) ∧ (S t i j = S t i (p i) → p i ≤ j)
  refine ⟨Finset.univ.filter W,sweep n a b,?_⟩
  intro u v hu hv p top
  let t := (u+A p)/(v+B p)
  have pp : 0 < t := by
    apply div_pos (add_pos_of_pos_of_nonneg hu (Finset.sum_nonneg fun i _ => (h i _).1))
    apply add_pos_of_pos_of_nonneg hv
    apply Finset.sum_nonneg
    intro i _
    by_cases k : p i = 0
    · rw [k,(z i).2]
    exact ((h i _).2 k).le
  let F := fun i => Finset.univ.filter (fun j => a i j = a i (p i) ∧ b i j = b i (p i))
  have non (i) : (F i).Nonempty := ⟨p i,by simp [F]⟩
  let r := fun i => (F i).min' (non i)
  have eq (i) : a i (r i) = a i (p i) ∧ b i (r i) = b i (p i) :=
    (Finset.mem_filter.mp (Finset.min'_mem (F i) (non i))).2
  refine ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,pp,?_⟩,
    Finset.sum_congr rfl (fun i _ => (eq i).1),Finset.sum_congr rfl (fun i _ => (eq i).2)⟩
  intro i j
  by_cases m : j ∈ F i
  · obtain ⟨x,y⟩ := (Finset.mem_filter.mp m).2
    refine ⟨?_,fun _ => Finset.min'_le _ _ m⟩
    unfold S
    rw [x,y,(eq i).1,(eq i).2]
  have d : a i j ≠ a i (p i) ∨ b i j ≠ b i (p i) := by
    by_contra! k
    exact m (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩)
  have l : S t i j < S t i (p i) := expose n a b z h u v hu hv p top i j d
  have e : S t i (r i) = S t i (p i) := by unfold S;rw [(eq i).1,(eq i).2]
  rw [e]
  exact ⟨l.le,fun k => (l.ne k).elim⟩
