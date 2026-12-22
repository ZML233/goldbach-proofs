import Mathlib

namespace BsdBandEulerAux

private lemma geom_sum_mul_one_sub (r : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, r ^ n) * (1 - r) = 1 - r ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

private lemma finset_prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i ^ r) = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hs0
    rw [ih hs0, ← Real.mul_rpow ha0 hprod0]

private lemma exists_pow_gt_real {c y : ℝ} (hc : 1 < c) : ∃ N : ℕ, y < c ^ N := by
  have hd : 0 < c - 1 := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (y / (c - 1))
  refine ⟨N, ?_⟩
  have h1 : y < (N : ℝ) * (c - 1) := (div_lt_iff₀ hd).mp hN
  have h2 : 1 + (N : ℝ) * (c - 1) ≤ (1 + (c - 1)) ^ N :=
    one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ c - 1) N
  have h3 : (1 + (c - 1)) ^ N = c ^ N := by ring_nf
  linarith

private lemma exists_pow_mul_gt {α : Type*} (X : α → ℝ) (V : Finset α)
    {c x : ℝ} (hc : 1 < c) (hx : 0 < x) :
    ∃ N : ℕ, ∀ a ∈ V, X a < c ^ N * x := by
  classical
  induction V using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨N₁, hN₁⟩ := ih
    obtain ⟨N₂, hN₂⟩ := exists_pow_gt_real (y := X a / x) hc
    refine ⟨max N₁ N₂, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · have hpow : c ^ N₂ ≤ c ^ max N₁ N₂ := pow_le_pow_right₀ hc.le (le_max_right N₁ N₂)
      have hgt : X b / x < c ^ max N₁ N₂ := lt_of_lt_of_le hN₂ hpow
      exact (div_lt_iff₀ hx).mp hgt
    · have hpow : c ^ N₁ ≤ c ^ max N₁ N₂ := pow_le_pow_right₀ hc.le (le_max_left N₁ N₂)
      exact lt_of_lt_of_le (hN₁ b hbs) (mul_le_mul_of_nonneg_right hpow hx.le)

private lemma sum_band_le {α : Type*} [DecidableEq α] (f X : α → ℝ) (V : Finset α)
    (hf : ∀ a, 0 ≤ f a)
    {c C s x : ℝ} (hc : 1 < c) (hs : s < 0) (hx : 0 < x)
    (hband : ∀ y : ℝ, 0 < y → ∀ W : Finset α, W ⊆ V →
      (∀ a ∈ W, X a ∈ Set.Ico y (c * y)) → ∑ a ∈ W, f a ≤ C) :
    ∀ N : ℕ, ∀ U : Finset α, U ⊆ V →
      (∀ a ∈ U, x ≤ X a ∧ X a < c ^ N * x) →
      ∑ a ∈ U, f a * X a ^ s ≤ C * x ^ s * ∑ n ∈ Finset.range N, (c ^ s) ^ n := by
  intro N
  induction N with
  | zero =>
    intro U _ hU
    have hempty : U = ∅ := by
      ext a
      simp only [Finset.notMem_empty, iff_false]
      intro ha
      have h := hU a ha
      simp only [pow_zero, one_mul] at h
      linarith
    simp [hempty]
  | succ N ih =>
    intro U hUV hU
    let U₁ := U.filter (fun a => X a < c ^ N * x)
    let U₂ := U.filter (fun a => ¬ X a < c ^ N * x)
    have hsplit : ∑ a ∈ U, f a * X a ^ s =
        (∑ a ∈ U₁, f a * X a ^ s) + ∑ a ∈ U₂, f a * X a ^ s :=
      (Finset.sum_filter_add_sum_filter_not U (fun a => X a < c ^ N * x)
        (fun a => f a * X a ^ s)).symm
    have h1 : ∑ a ∈ U₁, f a * X a ^ s ≤ C * x ^ s * ∑ n ∈ Finset.range N, (c ^ s) ^ n := by
      refine ih U₁ ((Finset.filter_subset _ _).trans hUV) fun a ha => ?_
      have ha' := Finset.mem_filter.mp ha
      exact ⟨(hU a ha'.1).1, ha'.2⟩
    have h2 : ∑ a ∈ U₂, f a * X a ^ s ≤ C * x ^ s * (c ^ s) ^ N := by
      have hc0 : 0 < c := by linarith
      have hy_pos : 0 < c ^ N * x := mul_pos (pow_pos hc0 N) hx
      have hU2_mem : ∀ a ∈ U₂, X a ∈ Set.Ico (c ^ N * x) (c * (c ^ N * x)) := by
        intro a ha
        have ha' := Finset.mem_filter.mp ha
        have hlt := (hU a ha'.1).2
        rw [pow_succ', mul_assoc] at hlt
        exact ⟨le_of_not_gt ha'.2, hlt⟩
      have hsum_f : ∑ a ∈ U₂, f a ≤ C :=
        hband (c ^ N * x) hy_pos U₂ ((Finset.filter_subset _ _).trans hUV) hU2_mem
      have hpow_eq : (c ^ N * x) ^ s = x ^ s * (c ^ s) ^ N := by
        rw [Real.mul_rpow (pow_nonneg hc0.le N) hx.le, ← Real.rpow_natCast c N,
          ← Real.rpow_mul hc0.le, mul_comm (N : ℝ) s, Real.rpow_mul hc0.le,
          Real.rpow_natCast, mul_comm]
      have hterm : ∀ a ∈ U₂, f a * X a ^ s ≤ f a * (x ^ s * (c ^ s) ^ N) := by
        intro a ha
        have hge : c ^ N * x ≤ X a := (hU2_mem a ha).1
        have hr : X a ^ s ≤ (c ^ N * x) ^ s :=
          Real.rpow_le_rpow_of_nonpos hy_pos hge hs.le
        rw [hpow_eq] at hr
        exact mul_le_mul_of_nonneg_left hr (hf a)
      have hxs_nn : 0 ≤ x ^ s * (c ^ s) ^ N := by
        have h1 : 0 ≤ x ^ s := Real.rpow_nonneg hx.le s
        have h2 : 0 ≤ (c ^ s) ^ N := pow_nonneg (Real.rpow_nonneg hc0.le s) N
        positivity
      calc ∑ a ∈ U₂, f a * X a ^ s
          ≤ ∑ a ∈ U₂, f a * (x ^ s * (c ^ s) ^ N) := Finset.sum_le_sum hterm
        _ = (∑ a ∈ U₂, f a) * (x ^ s * (c ^ s) ^ N) := (Finset.sum_mul _ _ _).symm
        _ ≤ C * (x ^ s * (c ^ s) ^ N) := mul_le_mul_of_nonneg_right hsum_f hxs_nn
        _ = C * x ^ s * (c ^ s) ^ N := by ring
    rw [hsplit, Finset.sum_range_succ, mul_add]
    linarith

private lemma part1 {α : Type*} (f X : α → ℝ) (V : Finset α)
    (hf : ∀ a, 0 ≤ f a) (_hX : ∀ a, 0 < X a)
    {c C : ℝ} (hc : 1 < c)
    (hband : ∀ x : ℝ, 0 < x → ∀ W : Finset α, W ⊆ V →
      (∀ a ∈ W, X a ∈ Set.Ico x (c * x)) → ∑ a ∈ W, f a ≤ C)
    {s : ℝ} (hs : s < 0) (x : ℝ) (hx : 0 < x) (hVx : ∀ a ∈ V, x ≤ X a) :
    (∑ a ∈ V, f a * X a ^ s) * (1 - c ^ s) ≤ C * x ^ s := by
  classical
  have hC0 : 0 ≤ C := by
    have h0 := hband 1 one_pos ∅ (Finset.empty_subset V) (by simp)
    simpa using h0
  obtain ⟨N, hN⟩ := exists_pow_mul_gt X V hc hx
  have hsum := sum_band_le f X V hf hc hs hx hband N V (Finset.Subset.refl V)
    (fun a ha => ⟨hVx a ha, hN a ha⟩)
  have hcs_lt : c ^ s < 1 := Real.rpow_lt_one_of_one_lt_of_neg hc hs
  have h1sub : 0 < 1 - c ^ s := by linarith
  have hcs_nn : 0 ≤ c ^ s := Real.rpow_nonneg (by linarith) s
  have hxs_nn : 0 ≤ x ^ s := Real.rpow_nonneg hx.le s
  calc (∑ a ∈ V, f a * X a ^ s) * (1 - c ^ s)
      ≤ (C * x ^ s * ∑ n ∈ Finset.range N, (c ^ s) ^ n) * (1 - c ^ s) :=
        mul_le_mul_of_nonneg_right hsum h1sub.le
    _ = C * x ^ s * ((∑ n ∈ Finset.range N, (c ^ s) ^ n) * (1 - c ^ s)) := by ring
    _ = C * x ^ s * (1 - (c ^ s) ^ N) := by rw [geom_sum_mul_one_sub]
    _ ≤ C * x ^ s * 1 := by
        have hpow_nn : 0 ≤ (c ^ s) ^ N := pow_nonneg hcs_nn N
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC0 hxs_nn)
    _ = C * x ^ s := mul_one _

private lemma one_le_finset_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma part2 {t : Nat.Primes → ℂ} {S : Set Nat.Primes}
    (h : ∃ c : ℝ, 1 < c ∧ ∃ C : ℝ, ∀ x : ℝ, 0 < x →
      ∀ V : Finset (Finset Nat.Primes),
        (∀ s ∈ V, (∀ q ∈ s, q ∈ S) ∧ (∏ q ∈ s, (q : ℝ)) ∈ Set.Ico x (c * x)) →
        (∑ s ∈ V, ∏ q ∈ s, (‖t q‖ ^ 2 / (q : ℝ))) ≤ C) :
    ∃ c : ℝ, 1 < c ∧ ∃ C : ℝ, ∀ x : ℝ, 1 < x →
      ∀ V : Finset Nat.Primes, (∀ q ∈ V, q ∈ S) →
        (∏ q ∈ V, (1 + ‖t q‖ ^ 2 * (q : ℝ) ^ (-x))) * (1 - c ^ (1 - x)) ≤ C := by
  classical
  obtain ⟨c, hc, C, hband⟩ := h
  refine ⟨c, hc, C, fun x hx V hVS => ?_⟩
  let f : Finset Nat.Primes → ℝ := fun A => ∏ q ∈ A, (‖t q‖ ^ 2 / (q : ℝ))
  let X : Finset Nat.Primes → ℝ := fun A => ∏ q ∈ A, (q : ℝ)
  have hq_ge1 : ∀ q : Nat.Primes, (1 : ℝ) ≤ (q : ℝ) := fun q => by
    have h2 : 2 ≤ (q : ℕ) := q.prop.two_le
    exact_mod_cast (show 1 ≤ (q : ℕ) by omega)
  have hq_pos : ∀ q : Nat.Primes, (0 : ℝ) < (q : ℝ) := fun q => lt_of_lt_of_le zero_lt_one (hq_ge1 q)
  have hf_nn : ∀ A, 0 ≤ f A := fun A =>
    Finset.prod_nonneg fun q _ => div_nonneg (sq_nonneg _) (hq_pos q).le
  have hX_pos : ∀ A, 0 < X A := fun A =>
    Finset.prod_pos fun q _ => hq_pos q
  have hX_ge1 : ∀ A, 1 ≤ X A := fun A =>
    one_le_finset_prod_real A (fun q : Nat.Primes => (q : ℝ)) fun q _ => hq_ge1 q
  have hprod_eq : ∏ q ∈ V, (1 + ‖t q‖ ^ 2 * (q : ℝ) ^ (-x)) =
      ∑ A ∈ V.powerset, f A * X A ^ (1 - x) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    dsimp only [f, X]
    rw [← finset_prod_rpow_eq A (fun q : Nat.Primes => (q : ℝ)) (1 - x) (fun q _ => (hq_pos q).le),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    have hqp : (0 : ℝ) < (q : ℝ) := hq_pos q
    have hpow : (q : ℝ) ^ (-x) = (q : ℝ)⁻¹ * (q : ℝ) ^ (1 - x) := by
      rw [← Real.rpow_neg_one (q : ℝ), ← Real.rpow_add hqp]
      congr 1; ring
    rw [hpow, div_eq_mul_inv]
    ring
  rw [hprod_eq]
  have hres := part1 f X V.powerset hf_nn hX_pos hc
    (fun y hy W hWV hWI => hband y hy W fun A hA =>
      ⟨fun q hq => hVS q (Finset.mem_powerset.mp (hWV hA) hq), hWI A hA⟩)
    (show 1 - x < 0 by linarith) 1 one_pos (fun A _ => hX_ge1 A)
  simpa using hres

end BsdBandEulerAux

theorem Conjectures.Bsd.ClosureBandEuler : (by
  classical
  exact
    (∀ {α : Type*} (f X : α → ℝ) (V : Finset α), (∀ a, 0 ≤ f a) → (∀ a, 0 < X a) →
          ∀ {c C : ℝ}, 1 < c →
          (∀ x : ℝ, 0 < x → ∀ W : Finset α, W ⊆ V →
            (∀ a ∈ W, X a ∈ Set.Ico x (c * x)) → ∑ a ∈ W, f a ≤ C) →
          ∀ {s : ℝ}, s < 0 → ∀ x : ℝ, 0 < x → (∀ a ∈ V, x ≤ X a) →
            (∑ a ∈ V, f a * X a ^ s) * (1 - c ^ s) ≤ C * x ^ s) ∧
        (∀ {t : Nat.Primes → ℂ} {S : Set Nat.Primes},
          (∃ c : ℝ, 1 < c ∧ ∃ C : ℝ, ∀ x : ℝ, 0 < x →
            ∀ V : Finset (Finset Nat.Primes),
              (∀ s ∈ V, (∀ q ∈ s, q ∈ S) ∧ (∏ q ∈ s, (q : ℝ)) ∈ Set.Ico x (c * x)) →
              (∑ s ∈ V, ∏ q ∈ s, (‖t q‖ ^ 2 / (q : ℝ))) ≤ C) →
          ∃ c : ℝ, 1 < c ∧ ∃ C : ℝ, ∀ x : ℝ, 1 < x →
            ∀ V : Finset Nat.Primes, (∀ q ∈ V, q ∈ S) →
              (∏ q ∈ V, (1 + ‖t q‖ ^ 2 * (q : ℝ) ^ (-x))) * (1 - c ^ (1 - x)) ≤ C)) := by
  exact ⟨fun f X V hf hX c C hc hband s hs x hx hVx =>
    BsdBandEulerAux.part1 f X V hf hX hc hband hs x hx hVx,
    fun h => BsdBandEulerAux.part2 h⟩
