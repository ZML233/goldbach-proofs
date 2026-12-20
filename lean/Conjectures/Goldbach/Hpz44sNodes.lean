import Mathlib

theorem Conjectures.Goldbach.Hpz44sNodes : (by
  classical
  exact
    ∀ (l u h : ℕ), l ≤ u → u ≤ 2^h →
      let B := fun p : ℕ × ℕ => Finset.Ico (p.2 * 2^p.1) ((p.2+1) * 2^p.1)
      ∃ S : Finset (ℕ × ℕ), S.biUnion B = Finset.Ico l u ∧
        (∀ p ∈ S, p.1 ≤ h) ∧
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint (B p) (B q)) ∧
        ∀ j : ℕ, (S.filter (fun p => p.1 = j)).card ≤ 2) := by
  classical
  intro l u h hl hu B
  have mem (x j t : ℕ) : x ∈ B (j,t) ↔ x / 2^j = t := by
    have hp : 0 < (2:ℕ)^j := Nat.pow_pos (by decide)
    change x ∈ Finset.Ico (t*2^j) ((t+1)*2^j) ↔ _
    rw [Finset.mem_Ico, ← Nat.le_div_iff_mul_le hp, ← Nat.div_lt_iff_lt_mul hp]
    omega
  have aux (r j a b : ℕ) (hb : b ≤ 2^r) :
      ∃ S : Finset (ℕ × ℕ),
        (∀ x, x ∈ S.biUnion B ↔ a ≤ x / 2^j ∧ x / 2^j < b) ∧
        (∀ p ∈ S, j ≤ p.1 ∧ p.1 ≤ j+r) ∧
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint (B p) (B q)) ∧
        ∀ i : ℕ, (S.filter (fun p => p.1 = i)).card ≤ 2 := by
    induction r generalizing j a b with
    | zero =>
      simp only [pow_zero] at hb
      by_cases ha : a < b
      · refine ⟨{(j,0)}, ?_, by simp, by simp, ?_⟩
        · intro x
          simp only [Finset.singleton_biUnion, mem]
          omega
        · intro i
          exact le_trans (Finset.card_filter_le _ _) (by simp)
      · exact ⟨∅, fun x => by simp; omega, by simp, by simp, by simp⟩
    | succ r ih =>
      rw [pow_succ] at hb
      obtain ⟨S,hs,hr,hd,hc⟩ := ih (j+1) ((a+1)/2) (b/2) (by omega)
      let L : Finset (ℕ × ℕ) := {(j,a),(j,b-1)}
      let E := L.filter fun p => a ≤ p.2 ∧ p.2 < b ∧
        ¬ ((a+1)/2 ≤ p.2/2 ∧ p.2/2 < b/2)
      have hE : ∀ p ∈ E, p.1 = j := by
        intro p hp
        have h := (Finset.mem_filter.mp hp).1
        simp only [L, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl <;> rfl
      have hS (x : ℕ) : x ∈ S.biUnion B ↔
          (a+1)/2 ≤ x / 2^j / 2 ∧ x / 2^j / 2 < b/2 := by
        rw [hs, pow_succ, Nat.div_div_eq_div_mul]
      have cross : ∀ p ∈ E, ∀ q ∈ S, Disjoint (B p) (B q) := by
        rintro ⟨i,t⟩ hp q hq
        have hij : i = j := hE _ hp
        subst i
        refine Finset.disjoint_left.mpr fun x hx hy => ?_
        have hh := (hS x).mp (Finset.mem_biUnion.mpr ⟨q,hq,hy⟩)
        rw [(mem x j t).mp hx] at hh
        exact (Finset.mem_filter.mp hp).2.2.2 hh
      refine ⟨E ∪ S, ?_, ?_, ?_, ?_⟩
      · intro x
        rw [Finset.union_biUnion, Finset.mem_union, hS]
        constructor
        · rintro (hx|hx)
          · obtain ⟨⟨i,t⟩,hp,hx⟩ := Finset.mem_biUnion.mp hx
            have hij : i = j := hE _ hp
            subst i
            rw [(mem x j t).mp hx]
            exact ⟨(Finset.mem_filter.mp hp).2.1,(Finset.mem_filter.mp hp).2.2.1⟩
          · omega
        · intro hx
          by_cases hmid : (a+1)/2 ≤ x/2^j/2 ∧ x/2^j/2 < b/2
          · exact Or.inr hmid
          left
          refine Finset.mem_biUnion.mpr ⟨(j,x/2^j),Finset.mem_filter.mpr ⟨?_,hx.1,hx.2,hmid⟩,
            (mem _ _ _).mpr rfl⟩
          have hends : x/2^j = a ∨ x/2^j = b-1 := by omega
          simp [L,hends]
      · intro p hp
        rcases Finset.mem_union.mp hp with he|hs'
        · rw [hE p he]; omega
        · have := hr p hs'; omega
      · intro p hp q hq hne
        rcases Finset.mem_union.mp hp with pe|ps <;> rcases Finset.mem_union.mp hq with qe|qs
        · refine Finset.disjoint_left.mpr fun x hx hy => hne ?_
          have ep : x/2^j = p.2 := by rw [← hE p pe]; exact (mem x p.1 p.2).mp hx
          have eq : x/2^j = q.2 := by rw [← hE q qe]; exact (mem x q.1 q.2).mp hy
          exact Prod.ext ((hE p pe).trans (hE q qe).symm) (ep.symm.trans eq)
        · exact cross p pe q qs
        · exact (cross q qe p ps).symm
        · exact hd p ps q qs hne
      · intro i
        by_cases hij : i = j
        · have hlc : L.card ≤ 2 := by
            exact le_trans (Finset.card_insert_le _ _) (by simp)
          apply le_trans (Finset.card_le_card ?_) hlc
          intro p hp
          obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
          rcases Finset.mem_union.mp hp with he'|hs'
          · exact (Finset.mem_filter.mp he').1
          · have := hr p hs'; omega
        · apply le_trans (Finset.card_le_card ?_) (hc i)
          intro p hp
          obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
          refine Finset.mem_filter.mpr ⟨?_, he⟩
          exact (Finset.mem_union.mp hp).resolve_left fun h => hij (he.symm.trans (hE p h))
  obtain ⟨S,hs,hr,hd,hc⟩ := aux h 0 l u hu
  refine ⟨S, ?_,fun p hp => by simpa using (hr p hp).2, hd,hc⟩
  ext x
  simp [hs, Finset.mem_Ico]

