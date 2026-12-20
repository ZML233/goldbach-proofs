import Mathlib

theorem Conjectures.Goldbach.Hpj18vResiduePotential : (by
  classical
  exact
    ∀ (M q n : ℕ) (f : ℕ → ℕ), 0 < q → (∀ i < n, f i ≤ M) →
    let a := (∑ i ∈ Finset.range n, f i) % q
    let b := (∑ i ∈ Finset.range n, (f i)^2) % q
    ∃ (d : ℕ) (g : ℕ → ℕ) (P : ℕ → ℕ → ℕ),
      d < q^2 ∧ d ≤ ((Finset.range n).filter (fun i => 0 < f i)).card ∧
      (∀ i < d, 0 < g i ∧ g i ≤ M) ∧
      (∑ i ∈ Finset.range d, g i) % q = a ∧ (∑ i ∈ Finset.range d, (g i)^2) % q = b ∧
      P 0 0 = 0 ∧ P a b = d ∧
      ∀ x < q, ∀ y < q, ∀ j : ℕ, 0 < j → j ≤ M →
        P ((x+j) % q) ((y+j^2) % q) ≤ P x y + 1) := by
  classical
  dsimp only
  intro M q n f hq hf
  let A := fun (g : ℕ → ℕ) t => (∑ i ∈ Finset.range t, g i) % q
  let B := fun (g : ℕ → ℕ) t => (∑ i ∈ Finset.range t, (g i)^2) % q
  let W := fun x y t => t = n + 1 ∨ ∃ g : ℕ → ℕ,
    (∀ i < t, 0 < g i ∧ g i ≤ M) ∧ A g t = x ∧ B g t = y
  have ex (x y : ℕ) : ∃ t, W x y t := ⟨n+1,Or.inl rfl⟩
  let P := fun x y => Nat.find (ex x y)
  have mn (x y t : ℕ) (h : W x y t) : P x y ≤ t := Nat.find_min' (ex x y) h
  have sp (x y : ℕ) : W x y (P x y) := Nat.find_spec (ex x y)
  have zero : P 0 0 = 0 := Nat.eq_zero_of_le_zero
    (mn 0 0 0 (Or.inr ⟨f,by simp,by simp [A],by simp [B]⟩))
  have aeq (g : ℕ → ℕ) (t : ℕ) : A g (t+1) = (A g t + g t) % q := by
    unfold A
    rw [Finset.sum_range_succ,Nat.mod_add_mod]
  have beq (g : ℕ → ℕ) (t : ℕ) : B g (t+1) = (B g t + (g t)^2) % q := by
    unfold B
    rw [Finset.sum_range_succ,Nat.mod_add_mod]
  have step (x y j : ℕ) (hj : 0 < j) (hm : j ≤ M) :
      P ((x+j) % q) ((y+j^2) % q) ≤ P x y + 1 := by
    let t := P x y
    rcases sp x y with h | ⟨g,hg,hx,hy⟩
    · exact (mn _ _ (n+1) (Or.inl rfl)).trans (by omega)
    let z := fun i => if i = t then j else g i
    have hz : z t = j := ite_eq_left rfl
    have he (i : ℕ) (hi : i ∈ Finset.range t) : z i = g i :=
      ite_eq_right (Finset.mem_range.mp hi).ne
    have ha : A z t = x :=
      (congrArg (fun a => a % q) (Finset.sum_congr rfl he)).trans hx
    have hb : B z t = y := by
      unfold B
      refine Eq.trans ?_ hy
      exact congrArg (fun a => a % q) (Finset.sum_congr rfl fun i hi => congrArg (·^2) (he i hi))
    apply mn
    refine Or.inr ⟨z,?_,?_,?_⟩
    · intro i hi
      by_cases hit : i = t
      · rw [hit,hz]; exact ⟨hj,hm⟩
      · have hil : i < t := by change i < t+1 at hi; omega
        rw [he i (Finset.mem_range.mpr hil)]
        exact hg i hil
    · change A z (t+1) = _
      rw [aeq,ha,hz]
    · change B z (t+1) = _
      rw [beq,hb,hz]
  let cnt := fun t => ((Finset.range t).filter (fun i => 0 < f i)).card
  have cost (t : ℕ) (ht : t ≤ n) : P (A f t) (B f t) ≤ cnt t := by
    induction t with
    | zero => simp [A,B,zero]
    | succ t ih =>
      have h := ih (by omega)
      rw [aeq,beq]
      have he : cnt (t+1) = cnt t + if 0 < f t then 1 else 0 := by
        simp only [cnt,Finset.card_filter,Finset.sum_range_succ]
      rw [he]
      split
      next hpos => exact (step _ _ _ hpos (hf t ht)).trans (Nat.add_le_add_right h _)
      next hn =>
        have h0 : f t = 0 := by omega
        simpa [h0,A,B] using h
  let d := P (A f n) (B f n)
  have cd : d ≤ cnt n := cost n le_rfl
  have cn : cnt n ≤ n := (Finset.card_filter_le _ _).trans (Finset.card_range n).le
  obtain ⟨g,hg,ha,hb⟩ : ∃ g : ℕ → ℕ, (∀ i < d, 0 < g i ∧ g i ≤ M) ∧
      A g d = A f n ∧ B g d = B f n :=
    (sp _ _).resolve_left (by change d ≠ n+1; omega)
  refine ⟨d,g,P,?_,cd,hg,ha,hb,zero,rfl,fun x _ y _ => step x y⟩
  let D := fun i => P (A g i) (B g i)
  have jump (i : ℕ) (hi : i < d) : D (i+1) ≤ D i + 1 := by
    dsimp only [D]
    rw [aeq,beq]
    exact step _ _ _ (hg i hi).1 (hg i hi).2
  have dist (i j : ℕ) (h : i ≤ j) (hj : j ≤ d) : D j + i ≤ D i + j := by
    induction j,h using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      have := ih (by omega)
      have := jump j hj
      omega
  have endD : D d = d := by unfold D; rw [ha,hb]
  have startD : D 0 = 0 := by simp [D,A,B,zero]
  have exactD (i : ℕ) (hi : i ≤ d) : D i = i := by
    have h1 := dist 0 i (Nat.zero_le _) hi
    have h2 := dist i d hi le_rfl
    omega
  have small : (Finset.range (d+1)).card ≤
      (Finset.range q ×ˢ Finset.range q).card := by
    refine Finset.card_le_card_of_injOn (fun i => (A g i,B g i)) ?_ ?_
    · exact fun i _ => Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq),
        Finset.mem_range.mpr (Nat.mod_lt _ hq)⟩
    · intro i hi j hj h
      have h1 := exactD i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      have h2 := exactD j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      exact h1.symm.trans ((congrArg (fun z : ℕ × ℕ => P z.1 z.2) h).trans h2)
  rw [Finset.card_product,Finset.card_range,Finset.card_range,← pow_two] at small
  exact small
