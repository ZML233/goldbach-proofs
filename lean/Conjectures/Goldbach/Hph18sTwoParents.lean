import Mathlib

theorem Conjectures.Goldbach.Hph18sTwoParents : (by
  classical
  exact
    ∀ (n : ℕ) (X R : Finset ℕ), (∀ x ∈ X, 2 ≤ x ∧ x+2 ≤ n) →
    let B := fun p : ℕ => X.filter (fun x => (p < x ∧ p ∣ x) ∨ (p < n-x ∧ p ∣ n-x))
    (∀ p ∈ R, Nat.Prime p ∧ p^2 ≤ n) →
    (∀ p : ℕ, Nat.Prime p → p^2 ≤ n → p ∉ R → B p = ∅) →
    let G := X.filter (fun x => Nat.Prime x ∧ Nat.Prime (n-x))
    let C := fun p : ℕ => if p = 0 then (∅ : Finset ℕ) else B p
    ∀ f g : ℕ → ℕ,
    (∀ p ∈ R, f p = 0 ∨ (f p ∈ R ∧ f p < p)) →
    (∀ p ∈ R, g p = 0 ∨ (g p ∈ R ∧ g p < p)) →
    X.card + (∑ p ∈ R, (B p ∩ (C (f p) ∪ C (g p))).card) ≤
      G.card + ∑ p ∈ R, (B p).card) := by
  classical
  intro n X R hX B hR hMissing G C f g hf hg
  let Good (x : ℕ) := Nat.Prime x ∧ Nat.Prime (n-x)
  let E (p x : ℕ) := x ∈ B p ∧ (x ∈ C (f p) ∨ x ∈ C (g p))
  have count (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
      (∑ y ∈ S, if P y then (1 : ℕ) else 0) = (S.filter P).card := by
    rw [← Finset.sum_filter]
    simp
  have swap (P : ℕ → ℕ → Prop) [DecidableRel P] :
      (∑ p ∈ R, (X.filter (P p)).card) =
        ∑ x ∈ X, (R.filter (fun p => P p x)).card := by
    simp_rw [← count]
    exact Finset.sum_comm
  have marks : (∑ p ∈ R, (B p).card) =
      ∑ x ∈ X, (R.filter (fun p => x ∈ B p)).card := by
    rw [← swap (fun p x => x ∈ B p)]
    apply Finset.sum_congr rfl
    intro p hp
    congr 1
    ext x
    simp [B]
  have edges : (∑ p ∈ R, (B p ∩ (C (f p) ∪ C (g p))).card) =
      ∑ x ∈ X, (R.filter (fun p => E p x)).card := by
    rw [← swap E]
    apply Finset.sum_congr rfl
    intro p hp
    congr 1
    ext x
    have hx : x ∈ B p → x ∈ X := fun h => (Finset.mem_filter.mp h).1
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_filter, E]
    tauto
  have row (x : ℕ) (hx : x ∈ X) :
      1 + (R.filter (fun p => E p x)).card ≤
        (if Good x then 1 else 0) + (R.filter (fun p => x ∈ B p)).card := by
    let P := R.filter (fun p => x ∈ B p)
    let Q := R.filter (fun p => E p x)
    have hsub : Q ⊆ P := by
      intro p hp
      obtain ⟨hp', h⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hp', h.1⟩
    by_cases hGood : Good x
    · simp only [hGood, ite_true]
      exact Nat.add_le_add_left (Finset.card_le_card hsub) 1
    · have hx' := hX x hx
      have hn : P.Nonempty := by
        obtain ⟨y, hy, hyn, hyNot, hSide⟩ :
            ∃ y : ℕ, 2 ≤ y ∧ y ≤ n ∧ ¬ Nat.Prime y ∧ (y = x ∨ y = n-x) := by
          by_cases hxp : Nat.Prime x
          · exact ⟨n-x, by omega, Nat.sub_le _ _, fun hy => hGood ⟨hxp,hy⟩, Or.inr rfl⟩
          · exact ⟨x, hx'.1, by omega, hxp, Or.inl rfl⟩
        let p := y.minFac
        have hp : Nat.Prime p := Nat.minFac_prime (by omega)
        have hpSq : p^2 ≤ n := (Nat.minFac_sq_le_self (by omega) hyNot).trans hyn
        have hpLt : p < y := (Nat.not_prime_iff_minFac_lt hy).mp hyNot
        have hpDvd : p ∣ y := Nat.minFac_dvd y
        have hB : x ∈ B p := by
          apply Finset.mem_filter.mpr
          refine ⟨hx, ?_⟩
          rcases hSide with rfl | rfl
          · exact Or.inl ⟨hpLt, hpDvd⟩
          · exact Or.inr ⟨hpLt, hpDvd⟩
        have hpR : p ∈ R := by
          by_contra hNot
          rw [hMissing p hp hpSq hNot] at hB
          exact Finset.notMem_empty x hB
        exact ⟨p, Finset.mem_filter.mpr ⟨hpR, hB⟩⟩
      let m := P.min' hn
      have hm : m ∈ P := Finset.min'_mem P hn
      have hmNot : m ∉ Q := by
        intro hmem
        obtain ⟨hmR, _, hh⟩ := Finset.mem_filter.mp hmem
        have noParent (j : ℕ) (h : j = 0 ∨ (j ∈ R ∧ j < m)) (hc : x ∈ C j) : False := by
          rcases h with hZ | ⟨hParent, hLt⟩
          · simp [C, hZ] at hc
          · have hNZ := (hR j hParent).1.ne_zero
            have hBparent : x ∈ B j := by simpa [C, hNZ] using hc
            have hParentP : j ∈ P := Finset.mem_filter.mpr ⟨hParent,hBparent⟩
            exact (not_lt_of_ge (Finset.min'_le P j hParentP)) hLt
        exact hh.elim (noParent (f m) (hf m hmR)) (noParent (g m) (hg m hmR))
      have hSubErase : Q ⊆ P.erase m := fun p hp =>
        Finset.mem_erase.mpr ⟨(fun eq => hmNot (eq ▸ hp)), hsub hp⟩
      have hCard := Finset.card_le_card hSubErase
      rw [Finset.card_erase_of_mem hm] at hCard
      have hPos := Finset.card_pos.mpr hn
      simp only [hGood, ite_false, zero_add]
      change 1 + Q.card ≤ P.card
      omega
  change X.card + (∑ p ∈ R, (B p ∩ (C (f p) ∪ C (g p))).card) ≤
    (X.filter Good).card + ∑ p ∈ R, (B p).card
  rw [edges, marks, ← count X Good]
  calc
    _ = ∑ x ∈ X, (1 + (R.filter (fun p => E p x)).card) := by
      rw [Finset.sum_add_distrib]
      simp
    _ ≤ ∑ x ∈ X, ((if Good x then 1 else 0) + (R.filter (fun p => x ∈ B p)).card) :=
      Finset.sum_le_sum row
    _ = _ := Finset.sum_add_distrib
