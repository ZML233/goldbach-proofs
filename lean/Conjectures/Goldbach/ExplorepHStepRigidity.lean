import Mathlib

theorem Conjectures.Goldbach.ExplorepHStepRigidity : (by
  classical
  exact ∀ N : ℕ, 4 ≤ N → Even N →
    let G := (Finset.range N).filter (fun x => 3 < x ∧ 2*x < N ∧ x.Prime ∧ (N-x).Prime)
    let E := fun h : ℕ => G.filter (fun x => x+h ∈ G)
    ∀ h : ℕ, 0 < h → (E h).card + 1 = G.card →
    ∃ a ∈ G, G = (Finset.range G.card).image (fun j => a+j*h)) := by
  classical
  intro N hN heven
  dsimp only
  intro h hh hcard
  set G : Finset ℕ := (Finset.range N).filter (fun x => 3 < x ∧ 2*x < N ∧ x.Prime ∧ (N-x).Prime) with hG
  set E : Finset ℕ := G.filter (fun x => x+h ∈ G) with hE
  have hEcard : E.card + 1 = G.card := by
    rw [hE]
    exact hcard
  have hGpos : 0 < G.card := by omega
  have hne : G.Nonempty := Finset.card_pos.mp hGpos
  set a : ℕ := G.min' hne with ha_def
  have ha : a ∈ G := Finset.min'_mem G hne
  have hmin : ∀ x ∈ G, a ≤ x := by
    intro x hx
    exact Finset.min'_le G x hx
  set P : Finset ℕ := G.filter (fun y => y - h ∈ G) with hP
  have hPcard : P.card = E.card := by
    refine Finset.card_bij (fun y _ => y - h) ?_ ?_ ?_
    · intro y hy
      have hyG : y ∈ G := (Finset.mem_filter.mp hy).1
      have hyh : y - h ∈ G := (Finset.mem_filter.mp hy).2
      rw [hE]
      refine Finset.mem_filter.mpr ⟨hyh, ?_⟩
      have h3 : 3 < y - h := (Finset.mem_filter.mp hyh).2.1
      have hle : h ≤ y := by omega
      have hadd : (y - h) + h = y := Nat.sub_add_cancel hle
      rw [hadd]
      exact hyG
    · intro y1 hy1 y2 hy2 heq
      have hyh1 : y1 - h ∈ G := (Finset.mem_filter.mp hy1).2
      have hyh2 : y2 - h ∈ G := (Finset.mem_filter.mp hy2).2
      have h3a : 3 < y1 - h := (Finset.mem_filter.mp hyh1).2.1
      have h3b : 3 < y2 - h := (Finset.mem_filter.mp hyh2).2.1
      have h1 : h ≤ y1 := by omega
      have h2 : h ≤ y2 := by omega
      rw [← Nat.sub_add_cancel h1, ← Nat.sub_add_cancel h2, heq]
    · intro b hb
      rw [hE] at hb
      obtain ⟨hbG, hbhG⟩ := Finset.mem_filter.mp hb
      refine ⟨b + h, ?_, ?_⟩
      · rw [hP]
        refine Finset.mem_filter.mpr ⟨hbhG, ?_⟩
        have hsub : b + h - h = b := Nat.add_sub_cancel b h
        rw [hsub]
        exact hbG
      · exact Nat.add_sub_cancel b h
  have hPsub : P ⊆ G := Finset.filter_subset _ _
  have hGPcard : (G \ P).card = 1 := by
    rw [Finset.card_sdiff_of_subset hPsub, hPcard]
    omega
  have haGP : a ∈ G \ P := by
    have ha3 : 3 < a := (Finset.mem_filter.mp ha).2.1
    refine Finset.mem_sdiff.mpr ⟨ha, ?_⟩
    intro hmem
    rw [hP] at hmem
    have h2 : a - h ∈ G := (Finset.mem_filter.mp hmem).2
    have hlt : a - h < a := by omega
    have hle := hmin (a - h) h2
    omega
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hGPcard
  have hab : a = b := by
    rw [hb] at haGP
    simpa using haGP
  have hGP : G \ P = {a} := by
    rw [hb, ← hab]
  have hpred : ∀ x ∈ G, x ≠ a → x - h ∈ G := by
    intro x hx hxa
    have hxnot : x ∉ G \ P := by
      intro hmem
      rw [hGP] at hmem
      simp only [Finset.mem_singleton] at hmem
      exact hxa hmem
    have hxP : x ∈ P := by
      by_contra hxP
      exact hxnot (Finset.mem_sdiff.mpr ⟨hx, hxP⟩)
    exact (Finset.mem_filter.mp hxP).2
  have hchain : ∀ x ∈ G, ∃ k : ℕ, x = a + k*h := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      intro hx
      by_cases hxa : x = a
      · exact ⟨0, by simp [hxa]⟩
      · have hxh : x - h ∈ G := hpred x hx hxa
        have hlt : x - h < x := by
          have h3 : 3 < x - h := (Finset.mem_filter.mp hxh).2.1
          omega
        obtain ⟨k, hk⟩ := ih (x - h) hlt hxh
        refine ⟨k+1, ?_⟩
        have h3 : 3 < x - h := (Finset.mem_filter.mp hxh).2.1
        have hle : h ≤ x := by omega
        have hxeq : x = a + k*h + h := by omega
        rw [hxeq, add_mul, one_mul]
        omega
  set K : Finset ℕ := (Finset.range N).filter (fun k => a + k*h ∈ G) with hK
  have hKmem : ∀ k : ℕ, k ∈ K ↔ a + k*h ∈ G := by
    intro k
    rw [hK]
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hk
      exact hk.2
    · intro hk
      refine ⟨?_, hk⟩
      have hlt : a + k*h < N := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hle : k ≤ k*h := Nat.le_mul_of_pos_right k hh
      omega
  have hGimg : G = K.image (fun k => a + k*h) := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := hchain x hx
      refine Finset.mem_image.mpr ⟨k, ?_, hk.symm⟩
      rw [hKmem, ← hk]
      exact hx
    · intro hx
      obtain ⟨k, hkK, rfl⟩ := Finset.mem_image.mp hx
      exact (hKmem k).mp hkK
  have hKdown : ∀ k ∈ K, k = 0 ∨ k - 1 ∈ K := by
    intro k hk
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · right
      rw [hKmem] at hk ⊢
      have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hmul : 0 < k*h := Nat.mul_pos hkpos hh
      have hne : a + k*h ≠ a := by omega
      have hp := hpred (a + k*h) hk hne
      have hkeq : k = (k - 1) + 1 := by omega
      have hcalc : a + k*h - h = a + (k-1)*h := by
        conv_lhs => rw [hkeq]
        rw [add_mul, one_mul]
        omega
      rw [hcalc] at hp
      exact hp
  have hKlt : ∀ k ∈ K, k < K.card := by
    intro k hk
    have hstep : ∀ d, d ≤ k → k - d ∈ K := by
      intro d hd
      induction d with
      | zero => simpa using hk
      | succ d ih =>
        have hdk : d < k := by omega
        have hmem : k - d ∈ K := ih (by omega)
        have hne : k - d ≠ 0 := by omega
        have hdwn := hKdown (k - d) hmem
        rcases hdwn with h0 | h
        · omega
        · have heq : k - (d + 1) = k - d - 1 := by omega
          rw [heq]
          exact h
    have hsub : Finset.range (k+1) ⊆ K := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hjk : j ∈ K := by
        have hh1 := hstep (k - j) (by omega)
        have heq : k - (k - j) = j := by omega
        rwa [heq] at hh1
      exact hjk
    have hc := Finset.card_le_card hsub
    rw [Finset.card_range] at hc
    omega
  have hKsub : K ⊆ Finset.range K.card := by
    intro k hk
    rw [Finset.mem_range]
    exact hKlt k hk
  have hKrange : K = Finset.range K.card := by
    apply Finset.eq_of_subset_of_card_le hKsub
    rw [Finset.card_range]
  have hKcard : K.card = G.card := by
    rw [hGimg]
    have hinj : Function.Injective (fun k : ℕ => a + k*h) := by
      intro x y hxy
      change a + x*h = a + y*h at hxy
      have hmul : x*h = y*h := by omega
      exact Nat.mul_right_cancel hh hmul
    rw [Finset.card_image_of_injective K hinj]
  refine ⟨a, ha, ?_⟩
  conv_lhs => rw [hGimg]
  rw [hKrange, hKcard]
