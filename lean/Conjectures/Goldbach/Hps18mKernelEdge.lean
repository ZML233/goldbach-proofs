import Mathlib

theorem Conjectures.Goldbach.Hps18mKernelEdge : (by
  classical
  exact
    ∀ (S : Finset ℚ) (d : ℕ) (w : ℚ → ℚ) (K : ℚ → Polynomial ℚ),
      (∀ z ∈ S, 0 ≤ w z) → (∀ t, (K t).natDegree ≤ d) →
      (∀ t : ℚ, ∀ p : Polynomial ℚ, p.natDegree ≤ d →
        (∑ z ∈ S, w z * (K t).eval z * p.eval z) = p.eval t) →

    ∀ x ∈ S, ∀ a : ℚ, 0 < a → a ≤ w x →
      let r := fun z => w z - (if z = x then a else 0)
      a * (K x).eval x ≤ 1 ∧
      ((a * (K x).eval x = 1) ↔ (S.filter (fun z => 0 < r z)).card ≤ d)) := by
  classical
  intro S d w K hw hKdeg hrep x hx a ha haw r
  have hr_nonneg : ∀ z ∈ S, 0 ≤ r z := by
    intro z hz
    dsimp only [r]
    split_ifs with hzx
    · subst hzx; linarith
    · linarith [hw z hz]
  have hrep_Kx : (∑ z ∈ S, w z * (K x).eval z * (K x).eval z) = (K x).eval x :=
    hrep x (K x) (hKdeg x)
  have hsplit : (∑ z ∈ S, r z * ((K x).eval z) ^ 2) + a * ((K x).eval x) ^ 2 = (K x).eval x := by
    have h1 : ∑ z ∈ S, w z * ((K x).eval z) ^ 2 =
        (∑ z ∈ S, r z * ((K x).eval z) ^ 2) + a * ((K x).eval x) ^ 2 := by
      have hterm : ∑ z ∈ S, (w z - r z) * ((K x).eval z) ^ 2 = a * ((K x).eval x) ^ 2 := by
        have hsub : ∀ z ∈ S, (w z - r z) * ((K x).eval z) ^ 2 =
            if z = x then a * ((K x).eval x) ^ 2 else 0 := by
          intro z _
          dsimp only [r]
          split_ifs with hzx
          · subst hzx; ring
          · ring
        rw [Finset.sum_congr rfl hsub, Finset.sum_ite_eq', if_pos hx]
      calc ∑ z ∈ S, w z * ((K x).eval z) ^ 2
          = ∑ z ∈ S, (r z * ((K x).eval z) ^ 2 + (w z - r z) * ((K x).eval z) ^ 2) := by
            refine Finset.sum_congr rfl fun z _ => by ring
        _ = (∑ z ∈ S, r z * ((K x).eval z) ^ 2) + ∑ z ∈ S, (w z - r z) * ((K x).eval z) ^ 2 :=
            Finset.sum_add_distrib
        _ = (∑ z ∈ S, r z * ((K x).eval z) ^ 2) + a * ((K x).eval x) ^ 2 := by rw [hterm]
    calc (∑ z ∈ S, r z * ((K x).eval z) ^ 2) + a * ((K x).eval x) ^ 2
        = ∑ z ∈ S, w z * ((K x).eval z) ^ 2 := h1.symm
      _ = ∑ z ∈ S, w z * (K x).eval z * (K x).eval z := by
          refine Finset.sum_congr rfl fun z _ => by ring
      _ = (K x).eval x := hrep_Kx
  have hsum_r_nonneg : 0 ≤ ∑ z ∈ S, r z * ((K x).eval z) ^ 2 :=
    Finset.sum_nonneg fun z hz => mul_nonneg (hr_nonneg z hz) (sq_nonneg _)
  have hKx_nonneg : 0 ≤ (K x).eval x := by
    have : 0 ≤ a * ((K x).eval x) ^ 2 := mul_nonneg (le_of_lt ha) (sq_nonneg _)
    linarith
  have hle1 : a * (K x).eval x ≤ 1 := by
    by_cases hKx0 : (K x).eval x = 0
    · rw [hKx0, mul_zero]; norm_num
    · have hKx_pos : 0 < (K x).eval x := lt_of_le_of_ne hKx_nonneg (Ne.symm hKx0)
      have hmul : (a * (K x).eval x) * (K x).eval x ≤ 1 * (K x).eval x := by
        nlinarith
      exact le_of_mul_le_mul_right hmul hKx_pos
  refine ⟨hle1, ?_⟩
  constructor
  · intro heq
    have hKx_ne : (K x).eval x ≠ 0 := by
      intro h0; rw [h0, mul_zero] at heq; norm_num at heq
    have hKx_poly_ne : K x ≠ 0 := fun h0 => hKx_ne (by simp [h0])
    have hsum_zero : ∑ z ∈ S, r z * ((K x).eval z) ^ 2 = 0 := by
      have : a * ((K x).eval x) ^ 2 = (K x).eval x := by
        calc a * ((K x).eval x) ^ 2 = (a * (K x).eval x) * (K x).eval x := by ring
          _ = 1 * (K x).eval x := by rw [heq]
          _ = (K x).eval x := one_mul _
      linarith
    have hroots : ∀ z ∈ S.filter (fun z => 0 < r z), z ∈ (K x).roots.toFinset := by
      intro z hz
      rw [Finset.mem_filter] at hz
      have hterm0 : r z * ((K x).eval z) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun y hy =>
          mul_nonneg (hr_nonneg y hy) (sq_nonneg _))).mp hsum_zero z hz.1
      have heval0 : (K x).eval z = 0 := by
        rcases mul_eq_zero.mp hterm0 with hrz | hsq
        · linarith [hz.2]
        · exact sq_eq_zero_iff.mp hsq
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hKx_poly_ne]
      exact heval0
    calc (S.filter (fun z => 0 < r z)).card
        ≤ (K x).roots.toFinset.card := Finset.card_le_card hroots
      _ ≤ (K x).roots.card := Multiset.toFinset_card_le _
      _ ≤ (K x).natDegree := Polynomial.card_roots' (K x)
      _ ≤ d := hKdeg x
  · intro hcard
    set T := S.filter (fun z => 0 < r z)
    let p : Polynomial ℚ := ∏ z ∈ T, (Polynomial.X - Polynomial.C z)
    have hp_monic : p.Monic := Polynomial.monic_prod_of_monic _ _ (fun z _ => Polynomial.monic_X_sub_C z)
    have hp_deg : p.natDegree ≤ d := by
      have hdeg : p.natDegree = T.card := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun z _ => Polynomial.monic_X_sub_C z)]
        simp
      omega
    have hp_eval : ∀ t : ℚ, p.eval t = ∏ z ∈ T, (t - z) := by
      intro t
      simp [p, Polynomial.eval_prod]
    have hx_not_mem : x ∉ T := by
      intro hxT
      have hall_zero : ∀ t : ℚ, p.eval t = 0 := by
        intro t
        rw [← hrep t p hp_deg]
        refine Finset.sum_eq_zero fun z hz => ?_
        by_cases hrz : 0 < r z
        · have hzT : z ∈ T := Finset.mem_filter.mpr ⟨hz, hrz⟩
          have hpz : p.eval z = 0 := by
            rw [hp_eval]
            exact Finset.prod_eq_zero hzT (sub_self z)
          simp [hpz]
        · have hrz0 : r z = 0 := le_antisymm (not_lt.mp hrz) (hr_nonneg z hz)
          have hzx : z ≠ x := fun h => hrz (h ▸ (Finset.mem_filter.mp hxT).2)
          have hwz0 : w z = 0 := by
            dsimp only [r] at hrz0
            rw [if_neg hzx, sub_zero] at hrz0
            exact hrz0
          simp [hwz0]
      have hp_zero : p = 0 := Polynomial.funext fun t => by simp [hall_zero t]
      exact hp_monic.ne_zero hp_zero
    have hwx_eq_a : w x = a := by
      have hnot : ¬ 0 < r x := fun h => hx_not_mem (Finset.mem_filter.mpr ⟨hx, h⟩)
      have hrx0 : r x = 0 := le_antisymm (not_lt.mp hnot) (hr_nonneg x hx)
      dsimp only [r] at hrx0
      rw [if_pos rfl] at hrx0
      linarith
    have hpx_ne : p.eval x ≠ 0 := by
      rw [hp_eval, Finset.prod_ne_zero_iff]
      intro z hz
      exact sub_ne_zero.mpr (fun h => hx_not_mem (h ▸ hz))
    have hrep_p : p.eval x = a * (K x).eval x * p.eval x := by
      have hterm : ∀ z ∈ S, w z * (K x).eval z * p.eval z =
          if z = x then a * (K x).eval x * p.eval x else 0 := by
        intro z hz
        split_ifs with hzx
        · subst hzx; rw [hwx_eq_a]
        · by_cases hrz : 0 < r z
          · have hzT : z ∈ T := Finset.mem_filter.mpr ⟨hz, hrz⟩
            have hpz : p.eval z = 0 := by
              rw [hp_eval]
              exact Finset.prod_eq_zero hzT (sub_self z)
            simp [hpz]
          · have hrz0 : r z = 0 := le_antisymm (not_lt.mp hrz) (hr_nonneg z hz)
            dsimp only [r] at hrz0
            rw [if_neg hzx, sub_zero] at hrz0
            simp [hrz0]
      calc p.eval x
          = ∑ z ∈ S, w z * (K x).eval z * p.eval z := (hrep x p hp_deg).symm
        _ = ∑ z ∈ S, (if z = x then a * (K x).eval x * p.eval x else 0) :=
            Finset.sum_congr rfl hterm
        _ = a * (K x).eval x * p.eval x := by rw [Finset.sum_ite_eq', if_pos hx]
    have hmul : (a * (K x).eval x) * p.eval x = 1 * p.eval x := by linarith
    exact mul_right_cancel₀ hpx_ne hmul
