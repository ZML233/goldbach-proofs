import Mathlib

theorem Conjectures.Goldbach.Hpz69aRoots : (by
  classical
  exact
    ∀ (J : Finset ℕ) (a p : ℕ → ℕ) (v : ℕ → ℚ), (∀ i ∈ J, 0 ≤ v (a i)) →
      let W := J.filter fun i => p i ∈ J ∧ p i < i ∧ a (p i) = a i
      let L := (∑ x ∈ J.image a, v x) + ∑ i ∈ W, v (a i)
      let R := ∑ i ∈ J, v (a i)
      L ≤ R ∧ (L = R ↔ (∀ x ∈ J.image a, 0 < v x →
        ∃! i, i ∈ J ∧ i ∉ W ∧ a i = x))) := by
  classical
  intro J a p v hv
  dsimp only
  let W : Finset ℕ := J.filter (fun i => p i ∈ J ∧ p i < i ∧ a (p i) = a i)
  change (∑ x ∈ J.image a, v x) + (∑ i ∈ W, v (a i)) ≤ ∑ i ∈ J, v (a i) ∧
    ((∑ x ∈ J.image a, v x) + (∑ i ∈ W, v (a i)) = ∑ i ∈ J, v (a i) ↔
      ∀ x ∈ J.image a, 0 < v x → ∃! i, i ∈ J ∧ i ∉ W ∧ a i = x)
  let Fiber : ℕ → Finset ℕ := fun x => J.filter (fun i => a i = x)
  let Bad : ℕ → Finset ℕ := fun x => W.filter (fun i => a i = x)
  have hFib_mem : ∀ x i, i ∈ Fiber x ↔ i ∈ J ∧ a i = x := by
    intro x i
    simp only [Fiber, Finset.mem_filter]
  have hBad_mem : ∀ x i, i ∈ Bad x ↔ i ∈ W ∧ a i = x := by
    intro x i
    simp only [Bad, Finset.mem_filter]
  have hDiff_mem : ∀ x i, i ∈ Fiber x \ Bad x ↔ i ∈ J ∧ i ∉ W ∧ a i = x := by
    intro x i
    rw [Finset.mem_sdiff, hFib_mem, hBad_mem]
    tauto
  have hR : ∑ i ∈ J, v (a i) = ∑ x ∈ J.image a, ((Fiber x).card : ℚ) * v x := by
    have h := Finset.sum_fiberwise_of_maps_to (s := J) (t := J.image a) (g := a)
      (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩) (fun i => v (a i))
    rw [← h]
    apply Finset.sum_congr rfl
    intro x hx
    have hconst : ∑ i ∈ J.filter (fun i => a i = x), v (a i) =
        ∑ i ∈ J.filter (fun i => a i = x), v x := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    rw [show (J.filter (fun i => a i = x)) = Fiber x from rfl]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hWsum : ∑ i ∈ W, v (a i) = ∑ x ∈ J.image a, ((Bad x).card : ℚ) * v x := by
    have h := Finset.sum_fiberwise_of_maps_to (s := W) (t := J.image a) (g := a)
      (fun i hi => by
        have hiJ : i ∈ J := (Finset.mem_filter.mp hi).1
        exact Finset.mem_image.mpr ⟨i, hiJ, rfl⟩)
      (fun i => v (a i))
    rw [← h]
    apply Finset.sum_congr rfl
    intro x hx
    have hconst : ∑ i ∈ W.filter (fun i => a i = x), v (a i) =
        ∑ i ∈ W.filter (fun i => a i = x), v x := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    rw [show (W.filter (fun i => a i = x)) = Bad x from rfl]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hL' : (∑ x ∈ J.image a, v x) + (∑ i ∈ W, v (a i)) =
      ∑ x ∈ J.image a, (v x + ((Bad x).card : ℚ) * v x) := by
    rw [hWsum, ← Finset.sum_add_distrib]
  have hRL : (∑ i ∈ J, v (a i)) - ((∑ x ∈ J.image a, v x) + (∑ i ∈ W, v (a i))) =
      ∑ x ∈ J.image a, v x * (((Fiber x).card : ℚ) - 1 - (Bad x).card) := by
    rw [hR, hL', ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  have hBadFib : ∀ x, Bad x ⊆ Fiber x := by
    intro x i hi
    rw [hFib_mem]
    have h1 := (hBad_mem x i).mp hi
    have hiJ : i ∈ J := (Finset.mem_filter.mp h1.1).1
    exact ⟨hiJ, h1.2⟩
  have hcard : ∀ x ∈ J.image a, (Bad x).card + 1 ≤ (Fiber x).card := by
    intro x hx
    obtain ⟨i0, hi0, hi0eq⟩ := Finset.mem_image.mp hx
    have hne : (Fiber x).Nonempty := ⟨i0, (hFib_mem x i0).mpr ⟨hi0, hi0eq⟩⟩
    let m := (Fiber x).min' hne
    have hm_mem : m ∈ Fiber x := Finset.min'_mem _ _
    have hm_not_bad : m ∉ Bad x := by
      intro hmB
      have hmB' := (hBad_mem x m).mp hmB
      have hWparts := (Finset.mem_filter.mp hmB'.1).2
      obtain ⟨hpmJ, hpm_lt, hpa⟩ := hWparts
      have hpm_fib : p m ∈ Fiber x :=
        (hFib_mem x (p m)).mpr ⟨hpmJ, by rw [hpa, hmB'.2]⟩
      have hle : m ≤ p m := Finset.min'_le _ _ hpm_fib
      omega
    have hsub : insert m (Bad x) ⊆ Fiber x := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyB
      · exact hm_mem
      · exact hBadFib x hyB
    have hc1 : (insert m (Bad x)).card = (Bad x).card + 1 :=
      Finset.card_insert_of_notMem hm_not_bad
    have hc2 : (insert m (Bad x)).card ≤ (Fiber x).card := Finset.card_le_card hsub
    omega
  have hvim : ∀ x ∈ J.image a, 0 ≤ v x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hv i hi
  have hcnn : ∀ x ∈ J.image a, 0 ≤ ((Fiber x).card : ℚ) - 1 - (Bad x).card := by
    intro x hx
    have hc := hcard x hx
    have hcast : ((Bad x).card : ℚ) + 1 ≤ ((Fiber x).card : ℚ) := by exact_mod_cast hc
    linarith
  have key : ∀ x ∈ J.image a,
      (v x * (((Fiber x).card : ℚ) - 1 - (Bad x).card) = 0 ↔
        (0 < v x → ∃! i, i ∈ J ∧ i ∉ W ∧ a i = x)) := by
    intro x hx
    have hvx := hvim x hx
    have hc0 : ((Fiber x).card : ℚ) - 1 - (Bad x).card = 0 ↔
        (Fiber x).card = (Bad x).card + 1 := by
      constructor
      · intro h
        have h1 : ((Fiber x).card : ℚ) = ((Bad x).card : ℚ) + 1 := by linarith
        exact_mod_cast h1
      · intro h
        have h1 : ((Fiber x).card : ℚ) = ((Bad x).card : ℚ) + 1 := by exact_mod_cast h
        linarith
    have hunique : (Fiber x).card = (Bad x).card + 1 ↔
        ∃! i, i ∈ J ∧ i ∉ W ∧ a i = x := by
      have hsub : Bad x ⊆ Fiber x := hBadFib x
      have hdiff : (Fiber x \ Bad x).card = (Fiber x).card - (Bad x).card :=
        Finset.card_sdiff_of_subset hsub
      have hcard1 : (Fiber x \ Bad x).card = 1 ↔ (Fiber x).card = (Bad x).card + 1 := by
        rw [hdiff]
        have hle : (Bad x).card ≤ (Fiber x).card := Finset.card_le_card hsub
        omega
      rw [← hcard1, Finset.card_eq_one]
      constructor
      · rintro ⟨i, hi⟩
        have himem : i ∈ Fiber x \ Bad x := by rw [hi]; simp
        refine ⟨i, (hDiff_mem x i).mp himem, ?_⟩
        intro j hj
        have hjmem : j ∈ Fiber x \ Bad x := (hDiff_mem x j).mpr hj
        rw [hi] at hjmem
        simpa using hjmem
      · rintro ⟨i, hi, huniq⟩
        refine ⟨i, ?_⟩
        ext j
        rw [Finset.mem_singleton]
        constructor
        · intro hjmem
          exact huniq j ((hDiff_mem x j).mp hjmem)
        · intro h
          rw [h]
          exact (hDiff_mem x i).mpr hi
    rw [mul_eq_zero]
    constructor
    · intro h
      intro hpos
      rcases h with h | h
      · linarith
      · exact hunique.mp (hc0.mp h)
    · intro H
      by_cases hv0 : v x = 0
      · exact Or.inl hv0
      · right
        have hpos : 0 < v x := lt_of_le_of_ne hvx (Ne.symm hv0)
        exact hc0.mpr (hunique.mpr (H hpos))
  constructor
  · have hsum_nonneg : 0 ≤ ∑ x ∈ J.image a, v x * (((Fiber x).card : ℚ) - 1 - (Bad x).card) := by
      apply Finset.sum_nonneg
      intro x hx
      exact mul_nonneg (hvim x hx) (hcnn x hx)
    linarith [hRL]
  · have hzeroiff : (∑ i ∈ J, v (a i)) - ((∑ x ∈ J.image a, v x) + (∑ i ∈ W, v (a i))) = 0 ↔
        ∀ x ∈ J.image a, v x * (((Fiber x).card : ℚ) - 1 - (Bad x).card) = 0 := by
      rw [hRL]
      exact Finset.sum_eq_zero_iff_of_nonneg (fun x hx => mul_nonneg (hvim x hx) (hcnn x hx))
    have h1 : ((∑ x ∈ J.image a, v x) + (∑ i ∈ W, v (a i)) = ∑ i ∈ J, v (a i)) ↔
        (∑ i ∈ J, v (a i)) - ((∑ x ∈ J.image a, v x) + (∑ i ∈ W, v (a i))) = 0 :=
      eq_comm.trans sub_eq_zero.symm
    rw [h1, hzeroiff]
    constructor
    · intro H x hx
      exact (key x hx).mp (H x hx)
    · intro H x hx
      exact (key x hx).mpr (H x hx)
