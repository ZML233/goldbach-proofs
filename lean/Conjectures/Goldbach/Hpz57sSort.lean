import Mathlib

theorem Conjectures.Goldbach.Hpz57sSort : (by
  classical
  exact
    ∀ (X : Finset ℕ) (R : ℕ → ℕ → Prop) (n : ℕ) (w : ℕ → ℕ → ℚ) (d : ℚ)
        (A : ℕ → Finset ℕ),
      let I := Finset.range n
      let ok := fun S : Finset ℕ => S ⊆ X ∧ ∀ i ∈ S, ∀ j ∈ X, R i j → j ∈ S
      let p := fun i => (I.filter (fun t => i ∈ A t)).card
      let B := fun t => X.filter (fun i => t < p i)
      let k := fun i => (I.filter (fun t => p i ≤ t ∧ i ∈ A t)).card
      0 ≤ d → (∀ t ∈ I, ok (A t)) →
      (∀ t : ℕ, t+1 < n → ∀ i ∈ X, w (t+1) i + d ≤ w t i) →
      (∀ t ∈ I, ok (B t)) ∧
      (∑ t ∈ I, ∑ i ∈ A t, w t i) + d * (∑ i ∈ X, (k i : ℚ)^2) ≤
        ∑ t ∈ I, ∑ i ∈ B t, w t i) := by
  classical
  intro X R n w d A I ok p B k hd hok hw
  have hclose (t : ℕ) : ok (B t) := by
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro i hi j hj hij
    have he : p i ≤ p j := Finset.card_le_card (by
      intro s hs
      obtain ⟨hs, hi'⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨hs, (hok s hs).2 i hi' j hj hij⟩)
    exact Finset.mem_filter.mpr ⟨hj, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 he⟩
  refine ⟨fun t _ => hclose t, ?_⟩
  have transpose (C : ℕ → Finset ℕ) (hc : ∀ t ∈ I, ok (C t)) :
      (∑ t ∈ I, ∑ i ∈ C t, w t i) =
      ∑ i ∈ X, ∑ t ∈ I with i ∈ C t, w t i := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm (s := X)]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext i
    exact (Finset.mem_filter.trans (and_iff_right_of_imp (fun h => (hc t ht).1 h))).symm
  rw [transpose A hok, transpose B (fun t _ => hclose t), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  let f (t : ℕ) := w t i
  have drop (x y : ℕ) (hxy : x ≤ y) (hy : y < n) :
      f y + d * ((y : ℚ) - x) ≤ f x := by
    induction y, hxy using Nat.le_induction with
    | base => simp
    | succ y _ ih =>
      push_cast
      have ht : f (y+1) + d ≤ f y := hw y hy i hi
      linarith [ih (by omega)]
  -- Match the earliest hole to the latest excess. With r pairs left
  -- the distance of this pair is at least 2r - 1.
  have span (E L : Finset ℕ) (eq : E.card = L.card)
      (he : ∀ t ∈ E, t < p i) (hl : ∀ t ∈ L, p i ≤ t ∧ t < n) :
      (∑ y ∈ L, f y) + d * (L.card : ℚ)^2 ≤ ∑ x ∈ E, f x := by
    induction E using Finset.strongInductionOn generalizing L with
    | _ E ih =>
      rcases E.eq_empty_or_nonempty with h|h
      · subst E
        have : L = ∅ := Finset.card_eq_zero.mp eq.symm
        simp [this]
      obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image E id h
      obtain ⟨y,hy,hmax⟩ := Finset.exists_max_image L id
        (Finset.card_pos.mp (eq ▸ Finset.card_pos.mpr h))
      have e : E.card ≤ p i - x := by
        rw [← Nat.card_Ico]
        exact Finset.card_le_card fun t ht => Finset.mem_Ico.mpr ⟨hmin t ht,he t ht⟩
      have l : L.card ≤ y + 1 - p i := by
        rw [← Nat.card_Ico]
        exact Finset.card_le_card fun t ht =>
          Finset.mem_Ico.mpr ⟨(hl t ht).1,Nat.lt_succ_of_le (hmax t ht)⟩
      have hi' := ih (E.erase x) (Finset.erase_ssubset hx) (L.erase y)
        (by rw [Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hy, eq])
        (fun t ht => he t (Finset.mem_of_mem_erase ht))
        (fun t ht => hl t (Finset.mem_of_mem_erase ht))
      have h1 := he x hx
      have h2 := hl y hy
      have dist : 2 * (L.card : ℚ) + x ≤ (y : ℚ) + 1 := by
        exact_mod_cast (show 2 * L.card + x ≤ y + 1 by omega)
      rw [Finset.card_erase_of_mem hy, Nat.cast_sub (Finset.card_pos.mpr ⟨y,hy⟩), Nat.cast_one] at hi'
      rw [← Finset.add_sum_erase L f hy, ← Finset.add_sum_erase E f hx]
      linarith only [hi', mul_le_mul_of_nonneg_left dist hd, drop x y (by omega) h2.2]
  let T := I.filter (fun t => i ∈ A t)
  let P := Finset.range (p i)
  have hp : p i ≤ n := (Finset.card_le_card (Finset.filter_subset _ _)).trans
    (le_of_eq (Finset.card_range n))
  have hb : I.filter (fun t => i ∈ B t) = P := by
    ext t
    simp only [I,B,P,Finset.mem_filter,Finset.mem_range,hi,true_and]
    omega
  have hk : k i = (T \ P).card := by
    unfold k
    congr 1
    ext t
    simp [P,T]
    tauto
  rw [hb, hk]
  have gap := span (P \ T) (T \ P)
    (Finset.card_sdiff_comm (by exact Finset.card_range (p i)))
    (fun t ht => Finset.mem_range.mp (Finset.mem_sdiff.mp ht).1)
    (fun t ht => ⟨Nat.le_of_not_lt (fun h => (Finset.mem_sdiff.mp ht).2 (Finset.mem_range.mpr h)),
      Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).1⟩)
  have split (S U : Finset ℕ) :
      (∑ t ∈ S \ U, f t) + ∑ t ∈ S ∩ U, f t = ∑ t ∈ S, f t := by
    have eq : S \ U = S \ (S ∩ U) := by ext; simp
    rw [eq, Finset.sum_sdiff Finset.inter_subset_left]
  have s := split T P
  rw [Finset.inter_comm] at s
  change (∑ t ∈ T, f t) + d * ((T \ P).card : ℚ)^2 ≤ ∑ t ∈ P, f t
  linarith only [s,split P T,gap]
