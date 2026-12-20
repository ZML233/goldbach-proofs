import Mathlib

private lemma pressure_card_inter_union (A D E : Finset ℕ) (hDE : Disjoint D E) :
    (A ∩ (D ∪ E)).card = (A ∩ D).card + (A ∩ E).card := by
  have hde : Disjoint (A ∩ D) (A ∩ E) := by
    rw [Finset.disjoint_left]
    intro x hxD hxE
    exact (Finset.disjoint_left.mp hDE) (Finset.mem_inter.mp hxD).2 (Finset.mem_inter.mp hxE).2
  have hset : A ∩ (D ∪ E) = (A ∩ D) ∪ (A ∩ E) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  rw [hset, Finset.card_union_of_disjoint hde]

private lemma pressure_sum_deg_eq_sum_inter (A : Finset ℕ) (J : Finset (Finset ℕ)) :
    (∑ x ∈ A, (J.filter (fun E => x ∈ E)).card) =
      ∑ E ∈ J, (A ∩ E).card := by
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro E _
  rw [← Finset.sum_filter]
  congr 1

private lemma pressure_sum_inter_card_eq_filters (A : Finset ℕ) (J : Finset (Finset ℕ))
    (hJcard : ∀ E ∈ J, E.card = 2) :
    (∑ E ∈ J, (A ∩ E).card) =
      (J.filter (fun E => (A ∩ E).card = 1)).card +
        2 * (J.filter (fun E => (A ∩ E).card = 2)).card := by
  have hpoint : ∀ E ∈ J, (A ∩ E).card =
      (if (A ∩ E).card = 1 then 1 else 0) +
        2 * (if (A ∩ E).card = 2 then 1 else 0) := by
    intro E hE
    have hle : (A ∩ E).card ≤ 2 := by
      calc
        (A ∩ E).card ≤ E.card := Finset.card_le_card Finset.inter_subset_right
        _ = 2 := hJcard E hE
    have hcases : (A ∩ E).card = 0 ∨ (A ∩ E).card = 1 ∨ (A ∩ E).card = 2 := by
      omega
    rcases hcases with h | h | h <;> simp [h]
  have hif1 : (∑ E ∈ J, if (A ∩ E).card = 1 then (1 : ℕ) else 0) =
      (J.filter (fun E => (A ∩ E).card = 1)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hif2 : (∑ E ∈ J, if (A ∩ E).card = 2 then (1 : ℕ) else 0) =
      (J.filter (fun E => (A ∩ E).card = 2)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  calc
    (∑ E ∈ J, (A ∩ E).card)
      = ∑ E ∈ J, ((if (A ∩ E).card = 1 then 1 else 0) +
          2 * (if (A ∩ E).card = 2 then 1 else 0)) := Finset.sum_congr rfl hpoint
    _ = (∑ E ∈ J, if (A ∩ E).card = 1 then (1 : ℕ) else 0) +
          2 * (∑ E ∈ J, if (A ∩ E).card = 2 then (1 : ℕ) else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (J.filter (fun E => (A ∩ E).card = 1)).card +
          2 * (J.filter (fun E => (A ∩ E).card = 2)).card := by
        rw [hif1, hif2]

private lemma pressure_filter_subsets_eq_inter_two (A : Finset ℕ) (J : Finset (Finset ℕ))
    (hJcard : ∀ E ∈ J, E.card = 2) :
    (J.filter (fun E => E ⊆ A)).card =
      (J.filter (fun E => (A ∩ E).card = 2)).card := by
  congr 1
  ext E
  by_cases hEJ : E ∈ J
  · have hE2 := hJcard E hEJ
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_, hsub⟩
      refine ⟨hEJ, ?_⟩
      have heq : A ∩ E = E := by
        ext x
        constructor
        · intro hx; exact (Finset.mem_inter.mp hx).2
        · intro hx; exact Finset.mem_inter.mpr ⟨hsub hx, hx⟩
      rw [heq, hE2]
    · rintro ⟨_, hcard⟩
      refine ⟨hEJ, ?_⟩
      have heq : A ∩ E = E :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      rw [← heq]
      exact Finset.inter_subset_left
  · simp [Finset.mem_filter, hEJ]

private lemma pressure_filter_union_eq_inter_one (A : Finset ℕ) (D : Finset ℕ) (J : Finset (Finset ℕ))
    (hJ : ∀ E ∈ J, E.card = 2 ∧ Disjoint E D) (hg1 : (A ∩ D).card = 1) :
    (J.filter (fun E => (A ∩ (D ∪ E)).card = 2)).card =
      (J.filter (fun E => (A ∩ E).card = 1)).card := by
  congr 1
  ext E
  by_cases hEJ : E ∈ J
  · have hE := hJ E hEJ
    have hcard := pressure_card_inter_union A D E hE.2.symm
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_, ht⟩
      refine ⟨hEJ, ?_⟩
      rw [hcard, hg1] at ht
      omega
    · rintro ⟨_, hi⟩
      refine ⟨hEJ, ?_⟩
      rw [hcard, hg1]
      omega
  · simp [Finset.mem_filter, hEJ]

private lemma pressure_filter_union_eq_disjoint (A : Finset ℕ) (D : Finset ℕ) (J : Finset (Finset ℕ))
    (hJ : ∀ E ∈ J, E.card = 2 ∧ Disjoint E D) (hg2 : (A ∩ D).card = 2) :
    (J.filter (fun E => (A ∩ (D ∪ E)).card = 2)).card =
      (J.filter (fun E => Disjoint E A)).card := by
  congr 1
  ext E
  by_cases hEJ : E ∈ J
  · have hE := hJ E hEJ
    have hcard := pressure_card_inter_union A D E hE.2.symm
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_, ht⟩
      refine ⟨hEJ, ?_⟩
      have hzero : (A ∩ E).card = 0 := by
        rw [hcard, hg2] at ht
        omega
      rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm]
      exact Finset.card_eq_zero.mp hzero
    · rintro ⟨_, hdisj⟩
      refine ⟨hEJ, ?_⟩
      have hinter : A ∩ E = ∅ := by
        rw [Finset.inter_comm]
        exact Finset.disjoint_iff_inter_eq_empty.mp hdisj
      have hzero : (A ∩ E).card = 0 := by rw [hinter]; simp
      rw [hcard, hg2, hzero]
  · simp [Finset.mem_filter, hEJ]

theorem Conjectures.Goldbach.Hpz65aPressure : (by
  classical
  exact
    ∀ (D : Finset ℕ) (F J : Finset (Finset ℕ)), D.card = 2 →
      (∀ A ∈ F, A.card = 4) → (∀ E ∈ J, E.card = 2 ∧ Disjoint E D) →
      let H := fun E : Finset ℕ => (F.filter fun A => (A ∩ (D ∪ E)).card = 2).card
      let G := fun j : ℕ => F.filter fun A => (A ∩ D).card = j
      let d := fun x : ℕ => (J.filter (fun E => x ∈ E)).card
      let u := fun A : Finset ℕ => ∑ x ∈ A, d x
      let e := fun A : Finset ℕ => (J.filter (fun E => E ⊆ A)).card
      ∀ L Δ : ℕ, (∀ E ∈ J, L ≤ H E) → (∀ x, d x ≤ Δ) →
        L * J.card + 2 * (∑ A ∈ G 1, e A) +
          (∑ A ∈ G 2, (J.filter (fun E => ¬Disjoint E A)).card) ≤
          6 * (G 0).card + 3 * Δ * (G 1).card + (G 2).card * J.card) := by
  classical
  intro D F J hD hF hJ
  dsimp only
  intro L Δ hH hDelta
  let c : Finset ℕ → ℕ := fun A => (J.filter fun E => (A ∩ (D ∪ E)).card = 2).card
  let e : Finset ℕ → ℕ := fun A => (J.filter fun E => E ⊆ A).card
  let inc : Finset ℕ → ℕ := fun A => (J.filter fun E => ¬Disjoint E A).card
  let dd : ℕ → ℕ := fun x => (J.filter fun E => x ∈ E).card
  let G0 : Finset (Finset ℕ) := F.filter fun A => (A ∩ D).card = 0
  let G1 : Finset (Finset ℕ) := F.filter fun A => (A ∩ D).card = 1
  let G2 : Finset (Finset ℕ) := F.filter fun A => (A ∩ D).card = 2
  change L * J.card + 2 * (∑ A ∈ G1, e A) + (∑ A ∈ G2, inc A) ≤
    6 * G0.card + 3 * Δ * G1.card + G2.card * J.card
  have hdouble :
      (∑ E ∈ J, (F.filter fun A => (A ∩ (D ∪ E)).card = 2).card) =
        ∑ A ∈ F, c A := by
    simp only [c]
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  have hL : L * J.card ≤ ∑ E ∈ J, (F.filter fun A => (A ∩ (D ∪ E)).card = 2).card := by
    calc
      L * J.card = ∑ E ∈ J, L := by
        rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ E ∈ J, (F.filter fun A => (A ∩ (D ∪ E)).card = 2).card := by
        exact Finset.sum_le_sum fun E hE => hH E hE
  have hgmem : ∀ A ∈ F, (A ∩ D).card ∈ ({0, 1, 2} : Finset ℕ) := by
    intro A _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hle : (A ∩ D).card ≤ 2 := by
      calc
        (A ∩ D).card ≤ D.card := Finset.card_le_card Finset.inter_subset_right
        _ = 2 := hD
    omega
  have hsplit : (∑ A ∈ F, c A) =
      (∑ A ∈ G0, c A) + (∑ A ∈ G1, c A) + (∑ A ∈ G2, c A) := by
    have hfiber := Finset.sum_fiberwise_of_maps_to (s := F)
      (t := ({0, 1, 2} : Finset ℕ)) (g := fun A => (A ∩ D).card) (f := c) hgmem
    simpa [G0, G1, G2, add_assoc] using hfiber.symm
  have h0 : (∑ A ∈ G0, c A) ≤ 6 * G0.card := by
    have hpt : ∀ A ∈ G0, c A ≤ 6 := by
      intro A hA
      rw [Finset.mem_filter] at hA
      obtain ⟨hAF, hg0⟩ := hA
      have hA4 := hF A hAF
      have hc_le_e : c A ≤ e A := by
        dsimp [c, e]
        apply Finset.card_le_card
        intro E hE
        rw [Finset.mem_filter] at hE ⊢
        obtain ⟨hEJ, hcond⟩ := hE
        have hEdata := hJ E hEJ
        refine ⟨hEJ, ?_⟩
        have hcard := hcond
        rw [pressure_card_inter_union A D E hEdata.2.symm, hg0, zero_add] at hcard
        have heq : A ∩ E = E :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        rw [← heq]
        exact Finset.inter_subset_left
      have he_le : e A ≤ 6 := by
        dsimp [e]
        have hsub : J.filter (fun E => E ⊆ A) ⊆ A.powersetCard 2 := by
          intro E hE
          rw [Finset.mem_filter] at hE
          rw [Finset.mem_powersetCard]
          exact ⟨hE.2, (hJ E hE.1).1⟩
        have hcardle := Finset.card_le_card hsub
        rw [Finset.card_powersetCard, hA4] at hcardle
        norm_num at hcardle
        exact hcardle
      exact le_trans hc_le_e he_le
    calc
      (∑ A ∈ G0, c A) ≤ ∑ A ∈ G0, 6 := Finset.sum_le_sum hpt
      _ = 6 * G0.card := by rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
  have h1 : (∑ A ∈ G1, c A) + 2 * (∑ A ∈ G1, e A) ≤ 3 * Δ * G1.card := by
    have hsum : (∑ A ∈ G1, c A) + 2 * (∑ A ∈ G1, e A) =
        ∑ A ∈ G1, (c A + 2 * e A) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [hsum]
    calc
      (∑ A ∈ G1, (c A + 2 * e A)) ≤ ∑ A ∈ G1, 3 * Δ := by
        refine Finset.sum_le_sum ?_
        intro A hA
        rw [Finset.mem_filter] at hA
        obtain ⟨hAF, hg1⟩ := hA
        have hA4 := hF A hAF
        have hc1 : c A = (J.filter fun E => (A ∩ E).card = 1).card := by
          dsimp [c]
          exact pressure_filter_union_eq_inter_one A D J hJ hg1
        have he2 : e A = (J.filter fun E => (A ∩ E).card = 2).card := by
          dsimp [e]
          exact pressure_filter_subsets_eq_inter_two A J (fun E hE => (hJ E hE).1)
        have hsumdeg := pressure_sum_inter_card_eq_filters A J (fun E hE => (hJ E hE).1)
        have hc2e : c A + 2 * e A = ∑ x ∈ A, dd x := by
          rw [hc1, he2, ← hsumdeg]
          exact (pressure_sum_deg_eq_sum_inter A J).symm
        have hdzero : ∀ x ∈ A ∩ D, dd x = 0 := by
          intro x hx
          have hxD : x ∈ D := (Finset.mem_inter.mp hx).2
          dsimp [dd]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro E hE hxE
          exact (Finset.disjoint_left.mp (hJ E hE).2) hxE hxD
        have hu_filter : (∑ x ∈ A, dd x) =
            ∑ x ∈ A.filter (fun x => x ∉ D), dd x := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl ?_
          intro x hx
          by_cases hxD : x ∈ D
          · have hxAD : x ∈ A ∩ D := Finset.mem_inter.mpr ⟨hx, hxD⟩
            simp [hxD, hdzero x hxAD]
          · simp [hxD]
        have hfilt_card : (A.filter (fun x => x ∉ D)).card = 3 := by
          have hset : A.filter (fun x => x ∉ D) = A \ D := by
            ext x
            simp [Finset.mem_sdiff]
          rw [hset, Finset.card_sdiff]
          have hinter : (D ∩ A).card = 1 := by
            rw [Finset.inter_comm]
            exact hg1
          rw [hinter, hA4]
        have hupper : (∑ x ∈ A, dd x) ≤ 3 * Δ := by
          rw [hu_filter]
          calc
            (∑ x ∈ A.filter (fun x => x ∉ D), dd x) ≤
                ∑ x ∈ A.filter (fun x => x ∉ D), Δ :=
              Finset.sum_le_sum fun x _ => hDelta x
            _ = 3 * Δ := by
              rw [Finset.sum_const, hfilt_card, Nat.nsmul_eq_mul]
        rw [hc2e]
        exact hupper
      _ = 3 * Δ * G1.card := by rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
  have h2 : (∑ A ∈ G2, c A) + (∑ A ∈ G2, inc A) ≤ G2.card * J.card := by
    have hsum : (∑ A ∈ G2, c A) + (∑ A ∈ G2, inc A) =
        ∑ A ∈ G2, (c A + inc A) := by
      rw [← Finset.sum_add_distrib]
    rw [hsum]
    have hpt : ∀ A ∈ G2, c A + inc A = J.card := by
      intro A hA
      rw [Finset.mem_filter] at hA
      obtain ⟨_, hg2⟩ := hA
      have hc2 : c A = (J.filter fun E => Disjoint E A).card := by
        dsimp [c]
        exact pressure_filter_union_eq_disjoint A D J hJ hg2
      have hpart := Finset.card_filter_add_card_filter_not (s := J) (p := fun E => Disjoint E A)
      dsimp [inc]
      rw [hc2]
      exact hpart
    exact le_of_eq (by
      calc
        (∑ A ∈ G2, (c A + inc A)) = ∑ A ∈ G2, J.card := Finset.sum_congr rfl hpt
        _ = G2.card * J.card := by rw [Finset.sum_const, Nat.nsmul_eq_mul])
  have hSbound : (∑ A ∈ F, c A) + 2 * (∑ A ∈ G1, e A) + (∑ A ∈ G2, inc A) ≤
      6 * G0.card + 3 * Δ * G1.card + G2.card * J.card := by
    rw [hsplit]
    have hre :
        (∑ A ∈ G0, c A) + (∑ A ∈ G1, c A) + (∑ A ∈ G2, c A) +
            2 * (∑ A ∈ G1, e A) + (∑ A ∈ G2, inc A) =
          (∑ A ∈ G0, c A) + ((∑ A ∈ G1, c A) + 2 * (∑ A ∈ G1, e A)) +
            ((∑ A ∈ G2, c A) + (∑ A ∈ G2, inc A)) := by
      ring
    rw [hre]
    have hcomb := add_le_add h0 (add_le_add h1 h2)
    nlinarith [hcomb]
  have hmono : L * J.card + 2 * (∑ A ∈ G1, e A) + (∑ A ∈ G2, inc A) ≤
      (∑ A ∈ F, c A) + 2 * (∑ A ∈ G1, e A) + (∑ A ∈ G2, inc A) := by
    exact add_le_add (add_le_add (le_trans hL (le_of_eq hdouble)) le_rfl) le_rfl
  exact le_trans hmono hSbound