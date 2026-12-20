import Mathlib

theorem Conjectures.Goldbach.Hpz26vOddGap : (by
  classical
  exact
    ∀ (E T : Finset (Finset ℕ)),
      (∀ e ∈ E, e.card = 2) →
      (∀ t ∈ T, t.card = 3 ∧ t.powersetCard 2 ⊆ E) →
      let edges := fun U : Finset (Finset ℕ) => U.biUnion (fun t => t.powersetCard 2)
      ∀ X : Finset ℕ, (∀ e ∈ E, e ⊆ X) → (∀ t ∈ T, t ⊆ X) →
      ∀ U ⊆ T,
      let m := fun e : Finset ℕ => (U.filter (fun t => e ⊆ t)).card
      let O := X.filter (fun i => Odd (E.filter (fun e => i ∈ e)).card)
      let L := E \ edges U
      let load := fun i => ∑ e ∈ E.filter (fun e => i ∈ e), Nat.dist (m e) 1
      6*(U.card + L.card) = 2*E.card + O.card + 2*L.card + 2*(∑ i ∈ X, load i / 2)) := by
  classical
  intro E T hE hT edges X hEX hTX U hUT m O L load
  let deg (i : ℕ) := E.filter (fun e => i ∈ e)
  have hswap (A : Finset (Finset ℕ)) :
      (∑ e ∈ A, m e) = ∑ t ∈ U, (A.filter fun e => e ⊆ t).card := by
    change (∑ e ∈ A, (U.filter fun t => e ⊆ t).card) = _
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have hflt (t : Finset ℕ) (ht : t ∈ U) : E.filter (fun e => e ⊆ t) = t.powersetCard 2 := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₂, hE e h₁⟩, fun h =>
      ⟨(hT t (hUT ht)).2 (Finset.mem_powersetCard.mpr h), h.1⟩⟩
  have htri (t : Finset ℕ) (ht : t ∈ U) : (t.powersetCard 2).card = 3 := by
    rw [Finset.card_powersetCard, (hT t (hUT ht)).1]
    decide
  have hmass : (∑ e ∈ E, m e) = 3 * U.card := by
    rw [hswap]
    calc
      (∑ t ∈ U, (E.filter fun e => e ⊆ t).card) = ∑ _t ∈ U, 3 :=
        Finset.sum_congr rfl fun t ht => by rw [hflt t ht, htri t ht]
      _ = _ := by simp [Nat.mul_comm]
  have hzero (e : Finset ℕ) (he : e ∈ E) : m e = 0 ↔ e ∉ edges U := by
    constructor
    · intro hz hu
      obtain ⟨t, ht, hte⟩ := Finset.mem_biUnion.mp hu
      have ht' : t ∈ U.filter (fun t => e ⊆ t) :=
        Finset.mem_filter.mpr ⟨ht, (Finset.mem_powersetCard.mp hte).1⟩
      have heq : U.filter (fun t => e ⊆ t) = ∅ := Finset.card_eq_zero.mp hz
      simp [heq] at ht'
    · intro hu
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨ht', het⟩ := Finset.mem_filter.mp ht
      exact hu (Finset.mem_biUnion.mpr ⟨t, ht', Finset.mem_powersetCard.mpr ⟨het, hE e he⟩⟩)
  have hL : E.filter (fun e => m e = 0) = L := by
    ext e
    simp only [L, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun ⟨he, hz⟩ => ⟨he, (hzero e he).mp hz⟩,
      fun ⟨he, hn⟩ => ⟨he, (hzero e he).mpr hn⟩⟩
  have hdist (A : Finset (Finset ℕ)) :
      (∑ e ∈ A, Nat.dist (m e) 1) + A.card =
      (∑ e ∈ A, m e) + 2 * (A.filter (fun e => m e = 0)).card := by
    calc
      _ = ∑ e ∈ A, (Nat.dist (m e) 1 + 1) := by simp [Finset.sum_add_distrib]
      _ = ∑ e ∈ A, (m e + 2 * (if m e = 0 then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : m e = 0 <;> simp [Nat.dist, he] <;> omega
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
        simp
  have htotal : (∑ i ∈ X, load i) = 2 * ∑ e ∈ E, Nat.dist (m e) 1 := by
    change (∑ i ∈ X, ∑ e ∈ E.filter (fun e => i ∈ e), Nat.dist (m e) 1) = _
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    rw [← Finset.sum_filter]
    have he' : X.filter (fun i => i ∈ e) = e := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun hi => ⟨hEX e he hi, hi⟩⟩
    simp [he', hE e he]
  have hloc (t : Finset ℕ) (ht : t ∈ U) (i : ℕ) :
      ((t.powersetCard 2).filter fun e => i ∈ e).card = if i ∈ t then 2 else 0 := by
    by_cases hi : i ∈ t
    · have heq : (t.powersetCard 2).filter (fun e => i ∉ e) =
          (t.erase i).powersetCard 2 := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨h₁, h₂⟩, h₃⟩
          exact ⟨fun j hj => Finset.mem_erase.mpr ⟨fun e => h₃ (e ▸ hj), h₁ hj⟩, h₂⟩
        · rintro ⟨h₁, h₂⟩
          exact ⟨⟨h₁.trans (Finset.erase_subset _ _), h₂⟩, fun h => (Finset.mem_erase.mp (h₁ h)).1 rfl⟩
      have hr := Finset.card_filter_add_card_filter_not (s := t.powersetCard 2) (fun e => i ∈ e)
      rw [heq, htri t ht, Finset.card_powersetCard, Finset.card_erase_of_mem hi,
        (hT t (hUT ht)).1] at hr
      simp [hi]
      have hval : (3-1 : ℕ).choose 2 = 1 := by decide
      omega
    · have heq : (t.powersetCard 2).filter (fun e => i ∈ e) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨he', hie⟩ := Finset.mem_filter.mp he
        exact hi ((Finset.mem_powersetCard.mp he').1 hie)
      simp [heq, hi]
  have hlocal (i : ℕ) : (∑ e ∈ deg i, m e) = 2 * (U.filter fun t => i ∈ t).card := by
    rw [hswap]
    have heq (t : Finset ℕ) (ht : t ∈ U) :
        (deg i).filter (fun e => e ⊆ t) = (t.powersetCard 2).filter (fun e => i ∈ e) := by
      rw [← hflt t ht]
      ext e
      simp only [deg, Finset.mem_filter]
      tauto
    calc
      _ = ∑ t ∈ U, (if i ∈ t then 2 else 0) :=
        Finset.sum_congr rfl fun t ht => by rw [heq t ht, hloc t ht]
      _ = _ := by rw [← Finset.sum_filter]; simp [Nat.mul_comm]
  have hmod (i : ℕ) : Nat.mod (load i) 2 = if Odd (deg i).card then 1 else 0 := by
    have he := hdist (deg i)
    rw [hlocal] at he
    change load i + (deg i).card =
      2 * (U.filter fun t => i ∈ t).card + 2 * ((deg i).filter (fun e => m e = 0)).card at he
    have hl := Nat.mod_add_div (load i) 2
    have hld := Nat.mod_lt (load i) (by decide : 0 < 2)
    have hg := Nat.mod_add_div (deg i).card 2
    change Nat.mod (load i) 2 + 2*(load i/2) = load i at hl
    change Nat.mod (load i) 2 < 2 at hld
    change Nat.mod (deg i).card 2 + 2*((deg i).card / 2) = (deg i).card at hg
    by_cases h : Odd (deg i).card
    · have hp := Nat.odd_iff.mp h
      change Nat.mod (deg i).card 2 = 1 at hp
      simp [h]
      omega
    · have hp := Nat.not_odd_iff.mp h
      change Nat.mod (deg i).card 2 = 0 at hp
      simp [h]
      omega
  have hO : (∑ i ∈ X, (if Odd (deg i).card then 1 else 0 : ℕ)) = O.card := by
    rw [← Finset.sum_filter]
    simp [O, deg]
  have hfinal : (∑ i ∈ X, load i) = 2 * (∑ i ∈ X, load i / 2) + O.card := by
    calc
      _ = ∑ i ∈ X, (2 * (load i / 2) + (if Odd (deg i).card then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← hmod i]
        exact (Nat.mod_add_div (load i) 2).symm.trans (Nat.add_comm _ _)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hO]
  have hglobal := hdist E
  rw [hmass, hL] at hglobal
  omega

