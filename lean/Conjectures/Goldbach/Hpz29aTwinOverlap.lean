import Mathlib

theorem Conjectures.Goldbach.Hpz29aTwinOverlap : (by
  classical
  exact
    ∀ (R : Finset ℕ) (u v : ℕ), u < v →
      let N := fun p => R.filter (fun q => p+q = u ∨ p+q = v)
      let z := fun X : Finset ℕ => (X.biUnion N).card
      ∀ X : Finset ℕ,
        z X + (X.filter (fun p => p+(v-u) ∈ X ∧ ∃ q ∈ R, p+q = u)).card =
        ∑ p ∈ X, (N p).card) := by
  classical
  intro R u v huv N z X
  set S := X.biUnion N
  set deg : ℕ → ℕ := fun q => (X.filter (fun p => q ∈ N p)).card
  have hdouble : ∑ p ∈ X, (N p).card = ∑ q ∈ S, deg q := by
    calc ∑ p ∈ X, (N p).card
        = ∑ p ∈ X, (S.filter (fun q => q ∈ N p)).card := by
          refine Finset.sum_congr rfl fun p hp => ?_
          congr 1; ext q
          simp only [Finset.mem_filter, S, Finset.mem_biUnion]
          exact ⟨fun hq => ⟨⟨p, hp, hq⟩, hq⟩, fun h => h.2⟩
      _ = ∑ p ∈ X, ∑ q ∈ S, if q ∈ N p then 1 else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ q ∈ S, ∑ p ∈ X, if q ∈ N p then 1 else 0 := Finset.sum_comm
      _ = ∑ q ∈ S, deg q := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hdeg_bounds : ∀ q ∈ S, 1 ≤ deg q ∧ deg q ≤ 2 := by
    intro q hq
    constructor
    · rcases Finset.mem_biUnion.mp hq with ⟨p, hp, hqp⟩
      exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hqp⟩⟩
    · have hsub : X.filter (fun p => q ∈ N p) ⊆ {u - q, v - q} := by
        intro p hp
        have hqp := (Finset.mem_filter.mp hp).2
        have hsum := (Finset.mem_filter.mp hqp).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hsum with h1 | h2
        · left; omega
        · right; omega
      exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  have hsum_deg : ∑ q ∈ S, deg q = S.card + (S.filter (fun q => deg q = 2)).card := by
    have hsplit : ∀ q ∈ S, deg q = 1 + if deg q = 2 then 1 else 0 := by
      intro q hq
      have ⟨h1, h2⟩ := hdeg_bounds q hq
      split_ifs <;> omega
    calc ∑ q ∈ S, deg q
        = ∑ q ∈ S, (1 + if deg q = 2 then 1 else 0) := Finset.sum_congr rfl hsplit
      _ = (∑ _q ∈ S, 1) + ∑ q ∈ S, if deg q = 2 then 1 else 0 := Finset.sum_add_distrib
      _ = S.card + (S.filter (fun q => deg q = 2)).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const,
            smul_eq_mul, mul_one]
  have hbij : (X.filter (fun p => p + (v - u) ∈ X ∧ ∃ q ∈ R, p + q = u)).card =
      (S.filter (fun q => deg q = 2)).card := by
    apply Finset.card_bij (fun p _ => u - p)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpX, hp2X, q, hqR, hpq⟩
      have hqu : q = u - p := by omega
      subst hqu
      have hqNp : u - p ∈ N p := Finset.mem_filter.mpr ⟨hqR, Or.inl hpq⟩
      have hqNp2 : u - p ∈ N (p + (v - u)) := Finset.mem_filter.mpr ⟨hqR, Or.inr (by omega)⟩
      have hqS : u - p ∈ S := Finset.mem_biUnion.mpr ⟨p, hpX, hqNp⟩
      refine Finset.mem_filter.mpr ⟨hqS, ?_⟩
      have hle2 := (hdeg_bounds (u - p) hqS).2
      have hne : p ≠ p + (v - u) := by omega
      have h2le : 2 ≤ deg (u - p) := by
        have hpair : ({p, p + (v - u)} : Finset ℕ) ⊆ X.filter (fun x => u - p ∈ N x) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_filter.mpr ⟨hpX, hqNp⟩
          · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_filter.mpr ⟨hp2X, hqNp2⟩
        calc 2 = ({p, p + (v - u)} : Finset ℕ).card := (Finset.card_pair hne).symm
          _ ≤ deg (u - p) := Finset.card_le_card hpair
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_filter.mp hp₁ with ⟨_, _, q₁, _, h1⟩
      rcases Finset.mem_filter.mp hp₂ with ⟨_, _, q₂, _, h2⟩
      omega
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqS, hdeg2⟩
      rcases Finset.mem_biUnion.mp hqS with ⟨p₀, _, hqp₀⟩
      have hqR : q ∈ R := (Finset.mem_filter.mp hqp₀).1
      have hqu : q ≤ u := by
        by_contra hgt
        have hsub1 : X.filter (fun p => q ∈ N p) ⊆ {v - q} := by
          intro p hp
          have hsum := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2).2
          simp only [Finset.mem_singleton]
          rcases hsum with h1 | h2 <;> omega
        have hle1 : deg q ≤ 1 := le_trans (Finset.card_le_card hsub1) (by simp)
        omega
      have hsub2 : X.filter (fun p => q ∈ N p) ⊆ {u - q, v - q} := by
        intro p hp
        have hsum := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hsum with h1 | h2
        · left; omega
        · right; omega
      have heq_set : X.filter (fun p => q ∈ N p) = {u - q, v - q} := by
        apply Finset.eq_of_subset_of_card_le hsub2
        have hle2 : ({u - q, v - q} : Finset ℕ).card ≤ 2 := Finset.card_le_two
        have hdeg2' : (X.filter (fun p => q ∈ N p)).card = 2 := hdeg2
        omega
      have hp1_mem : u - q ∈ X :=
        (Finset.mem_filter.mp (heq_set ▸ Finset.mem_insert_self (u - q) {v - q})).1
      have hp2_mem : v - q ∈ X :=
        (Finset.mem_filter.mp (heq_set ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (v - q)))).1
      refine ⟨u - q, Finset.mem_filter.mpr ⟨hp1_mem, ?_, q, hqR, by omega⟩, by omega⟩
      have : u - q + (v - u) = v - q := by omega
      rw [this]; exact hp2_mem
  rw [hdouble, hsum_deg, hbij]
