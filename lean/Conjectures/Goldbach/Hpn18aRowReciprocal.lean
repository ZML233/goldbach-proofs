import Mathlib

theorem Conjectures.Goldbach.Hpn18aRowReciprocal : (by
  classical
  exact
    ∀ (A X : Finset ℕ) (F : ℕ → Finset ℕ) (w : ℕ → ℚ),
    (∀ x ∈ X, 0 ≤ w x) →
    let n := fun x => (A.filter (fun a => x ∈ F a)).card
    let M := fun a => ∑ x ∈ X ∩ F a, w x
    let D := fun a => ∑ b ∈ A, ∑ x ∈ X ∩ (F a ∩ F b), w x
    let k := fun a => max 1 ⌊D a / M a⌋₊
    let L := fun a => ((2*(k a : ℚ)+1)*M a - D a) / ((k a : ℚ)*(k a + 1 : ℚ))
    let H := ∑ x ∈ X.filter (fun x => n x = 0), w x
    let U := (∑ x ∈ X, w x) - ∑ a ∈ A, L a
    ((∑ x ∈ X, w x) - ∑ a ∈ A, M a) ≤ H ∧ H ≤ U ∧
      ((H = U) ↔ (∀ a ∈ A, ∀ x ∈ X ∩ F a, 0 < w x → n x = k a ∨ n x = k a + 1))) := by
  classical
  intro A X F w hw
  dsimp only
  let n := fun x => (A.filter (fun a => x ∈ F a)).card
  let M := fun a => ∑ x ∈ X ∩ F a, w x
  let D := fun a => ∑ b ∈ A, ∑ x ∈ X ∩ (F a ∩ F b), w x
  let k := fun a => max 1 ⌊D a / M a⌋₊
  let L := fun a => ((2 * (k a : ℚ) + 1) * M a - D a) / ((k a : ℚ) * (k a + 1 : ℚ))
  let H := ∑ x ∈ X.filter (fun x => n x = 0), w x
  let U := (∑ x ∈ X, w x) - ∑ a ∈ A, L a
  change ((∑ x ∈ X, w x) - ∑ a ∈ A, M a) ≤ H ∧ H ≤ U ∧
    ((H = U) ↔ (∀ a ∈ A, ∀ x ∈ X ∩ F a, 0 < w x → n x = k a ∨ n x = k a + 1))
  have hn_pos : ∀ a ∈ A, ∀ x ∈ X ∩ F a, 1 ≤ n x := by
    intro a ha x hx
    have hxf : x ∈ F a := (Finset.mem_inter.mp hx).2
    exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hxf⟩⟩
  have hk_ge1 : ∀ a : ℕ, 1 ≤ k a := fun a => le_max_left 1 _
  have hD_eq : ∀ a : ℕ, D a = ∑ x ∈ X ∩ F a, (n x : ℚ) * w x := by
    intro a
    dsimp [D]
    have hinner : ∀ b : ℕ,
        (∑ x ∈ X ∩ (F a ∩ F b), w x) = ∑ x ∈ X ∩ F a, if x ∈ F b then w x else 0 := by
      intro b
      have hset : X ∩ (F a ∩ F b) = (X ∩ F a).filter (fun x => x ∈ F b) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_filter, and_assoc]
      rw [hset, Finset.sum_filter]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsub_H : (∑ x ∈ X, w x) - H = ∑ a ∈ A, ∑ x ∈ X ∩ F a, w x / (n x : ℚ) := by
    have hsplit : (∑ x ∈ X, w x) =
        H + ∑ x ∈ X.filter (fun x => n x ≠ 0), w x := by
      have hdisj : Disjoint (X.filter (fun x => n x = 0)) (X.filter (fun x => n x ≠ 0)) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : X.filter (fun x => n x = 0) ∪ X.filter (fun x => n x ≠ 0) = X := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter]
        by_cases h0 : n x = 0 <;> simp [h0]
      dsimp [H]
      rw [← Finset.sum_union hdisj, hunion]
    have hrhs :
        (∑ a ∈ A, ∑ x ∈ X ∩ F a, w x / (n x : ℚ)) =
          ∑ x ∈ X.filter (fun x => n x ≠ 0), w x := by
      have hinner : ∀ a : ℕ,
          (∑ x ∈ X ∩ F a, w x / (n x : ℚ)) =
            ∑ x ∈ X, if x ∈ F a then w x / (n x : ℚ) else 0 := by
        intro a
        have hset : X ∩ F a = X.filter (fun x => x ∈ F a) := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_filter]
        rw [hset, Finset.sum_filter]
      simp_rw [hinner]
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      change (n x : ℚ) * (w x / (n x : ℚ)) = if n x ≠ 0 then w x else 0
      by_cases h0 : n x = 0
      · simp [h0]
      · have hne : (n x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h0
        simp [h0, mul_div_cancel₀ _ hne]
    rw [hrhs]
    linarith
  have hlower : (∑ x ∈ X, w x) - ∑ a ∈ A, M a ≤ H := by
    have hle : (∑ x ∈ X, w x) - H ≤ ∑ a ∈ A, M a := by
      rw [hsub_H]
      refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun x hx => ?_
      have hxX : x ∈ X := (Finset.mem_inter.mp hx).1
      have hn1 : (1 : ℚ) ≤ (n x : ℚ) := by exact_mod_cast hn_pos a ha x hx
      exact div_le_self (hw x hxX) hn1
    linarith
  let gap : ℕ → ℕ → ℚ := fun a x =>
    w x * (((n x : ℚ) - (k a : ℚ)) * ((n x : ℚ) - ((k a : ℚ) + 1))) /
      ((n x : ℚ) * (k a : ℚ) * ((k a : ℚ) + 1))
  have hgap_nonneg : ∀ a ∈ A, ∀ x ∈ X ∩ F a, 0 ≤ gap a x := by
    intro a ha x hx
    have hxX : x ∈ X := (Finset.mem_inter.mp hx).1
    have hwx : 0 ≤ w x := hw x hxX
    have hn_gt0 : (0 : ℚ) < (n x : ℚ) := by
      have : 0 < n x := lt_of_lt_of_le Nat.zero_lt_one (hn_pos a ha x hx)
      exact_mod_cast this
    have hk_gt0 : (0 : ℚ) < (k a : ℚ) := by
      have : 0 < k a := lt_of_lt_of_le Nat.zero_lt_one (hk_ge1 a)
      exact_mod_cast this
    have hden_pos : 0 < (n x : ℚ) * (k a : ℚ) * ((k a : ℚ) + 1) := by positivity
    have hprod_nonneg : 0 ≤ ((n x : ℚ) - (k a : ℚ)) * ((n x : ℚ) - ((k a : ℚ) + 1)) := by
      rcases le_or_gt (n x) (k a) with hle | hgt
      · have h1 : (n x : ℚ) ≤ (k a : ℚ) := by exact_mod_cast hle
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have h1 : (k a : ℚ) + 1 ≤ (n x : ℚ) := by
          have : k a + 1 ≤ n x := hgt
          exact_mod_cast this
        exact mul_nonneg (by linarith) (by linarith)
    dsimp [gap]
    exact div_nonneg (mul_nonneg hwx hprod_nonneg) (le_of_lt hden_pos)
  have hgap_zero_iff : ∀ a ∈ A, ∀ x ∈ X ∩ F a,
      gap a x = 0 ↔ (0 < w x → n x = k a ∨ n x = k a + 1) := by
    intro a ha x hx
    have hxX : x ∈ X := (Finset.mem_inter.mp hx).1
    have hwx : 0 ≤ w x := hw x hxX
    have hn_gt0 : (0 : ℚ) < (n x : ℚ) := by
      have : 0 < n x := lt_of_lt_of_le Nat.zero_lt_one (hn_pos a ha x hx)
      exact_mod_cast this
    have hk_gt0 : (0 : ℚ) < (k a : ℚ) := by
      have : 0 < k a := lt_of_lt_of_le Nat.zero_lt_one (hk_ge1 a)
      exact_mod_cast this
    have hden_ne : ((n x : ℚ) * (k a : ℚ) * ((k a : ℚ) + 1)) ≠ 0 := by positivity
    dsimp [gap]
    rw [div_eq_zero_iff]
    simp only [hden_ne, or_false, mul_eq_zero, sub_eq_zero]
    have heq1 : ((n x : ℚ) = (k a : ℚ)) ↔ n x = k a := Nat.cast_inj
    have heq2 : ((n x : ℚ) = (k a : ℚ) + 1) ↔ n x = k a + 1 := by
      rw [← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj]
    rw [heq1, heq2]
    constructor
    · intro h hpos
      rcases h with hw0 | hnk
      · linarith
      · exact hnk
    · intro h
      rcases eq_or_lt_of_le hwx with hw0 | hpos
      · exact Or.inl hw0.symm
      · exact Or.inr (h hpos)
  have hrow_diff : ∀ a ∈ A,
      (∑ x ∈ X ∩ F a, w x / (n x : ℚ)) - L a = ∑ x ∈ X ∩ F a, gap a x := by
    intro a ha
    have hk_gt0 : (0 : ℚ) < (k a : ℚ) := by
      have : 0 < k a := lt_of_lt_of_le Nat.zero_lt_one (hk_ge1 a)
      exact_mod_cast this
    have hLa : L a =
        ∑ x ∈ X ∩ F a,
          w x * ((2 * (k a : ℚ) + 1 - (n x : ℚ)) / ((k a : ℚ) * ((k a : ℚ) + 1))) := by
      dsimp [L]
      rw [hD_eq a]
      dsimp [M]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [hLa, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hn_gt0 : (0 : ℚ) < (n x : ℚ) := by
      have : 0 < n x := lt_of_lt_of_le Nat.zero_lt_one (hn_pos a ha x hx)
      exact_mod_cast this
    have hn_ne : (n x : ℚ) ≠ 0 := ne_of_gt hn_gt0
    have hk_ne : (k a : ℚ) ≠ 0 := ne_of_gt hk_gt0
    have hk1_ne : ((k a : ℚ) + 1) ≠ 0 := by linarith
    dsimp [gap]
    field_simp [hn_ne, hk_ne, hk1_ne]
    ring
  have hUH : U - H = ∑ a ∈ A, ∑ x ∈ X ∩ F a, gap a x := by
    calc
      U - H = ((∑ x ∈ X, w x) - H) - ∑ a ∈ A, L a := by
            dsimp [U]
            ring
      _ = (∑ a ∈ A, ∑ x ∈ X ∩ F a, w x / (n x : ℚ)) - ∑ a ∈ A, L a := by rw [hsub_H]
      _ = ∑ a ∈ A, ((∑ x ∈ X ∩ F a, w x / (n x : ℚ)) - L a) := by
            rw [← Finset.sum_sub_distrib]
      _ = ∑ a ∈ A, ∑ x ∈ X ∩ F a, gap a x :=
            Finset.sum_congr rfl fun a ha => hrow_diff a ha
  have houter_nonneg : ∀ a ∈ A, 0 ≤ ∑ x ∈ X ∩ F a, gap a x :=
    fun a ha => Finset.sum_nonneg fun x hx => hgap_nonneg a ha x hx
  have hupper : H ≤ U := by
    have h0 : 0 ≤ U - H := by
      rw [hUH]
      exact Finset.sum_nonneg houter_nonneg
    linarith
  refine ⟨hlower, hupper, ?_⟩
  have heq_iff : H = U ↔ U - H = 0 := by
    constructor <;> intro h <;> linarith
  rw [heq_iff, hUH, Finset.sum_eq_zero_iff_of_nonneg houter_nonneg]
  constructor
  · intro hall a ha x hx
    have hrow0 := hall a ha
    have hx0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y hy => hgap_nonneg a ha y hy)).mp hrow0 x hx
    exact (hgap_zero_iff a ha x hx).mp hx0
  · intro hall a ha
    refine Finset.sum_eq_zero fun x hx => ?_
    exact (hgap_zero_iff a ha x hx).mpr (hall a ha x hx)
