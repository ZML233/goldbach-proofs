import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private noncomputable def mkV {F : Type} [Field F] (n : ℕ) (c : Fin n → F) : Polynomial F :=
  ∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)

private lemma mkV_coeff {F : Type} [Field F] (n : ℕ) (c : Fin n → F) (j : ℕ) :
    (mkV n c).coeff j = if h : j < n then c ⟨j, h⟩ else 0 := by
  unfold mkV
  have hsum : ∀ (s : Finset (Fin n)) (g : Fin n → Polynomial F),
      (∑ k ∈ s, g k).coeff j = ∑ k ∈ s, (g k).coeff j := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Polynomial.coeff_add, ih, Finset.sum_cons]
  rw [hsum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro b _ hb
      have : j ≠ (b : ℕ) := fun h' => hb (Fin.ext h'.symm)
      simp [this]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · apply Finset.sum_eq_zero
    intro b _
    have : j ≠ (b : ℕ) := fun h' => h (h' ▸ b.isLt)
    simp [this]

private lemma mkV_injective {F : Type} [Field F] (n : ℕ) :
    Function.Injective (mkV (F := F) n) := by
  intro c₁ c₂ h
  funext k
  have hk := congrArg (fun p => p.coeff k) h
  simpa [mkV_coeff, k.isLt] using hk

private lemma mkV_sub {F : Type} [Field F] (n : ℕ) (c₁ c₂ : Fin n → F) :
    mkV n c₁ - mkV n c₂ = mkV n (c₁ - c₂) := by
  ext j
  simp only [Polynomial.coeff_sub, mkV_coeff, Pi.sub_apply]
  split_ifs <;> simp

private lemma mkV_coeff_self {F : Type} [Field F] (n : ℕ) (p : Polynomial F)
    (hp : ∀ j, n ≤ j → p.coeff j = 0) :
    mkV n (fun k => p.coeff k) = p := by
  ext j
  rw [mkV_coeff]
  split_ifs with h
  · rfl
  · exact (hp j (Nat.le_of_not_lt h)).symm

private lemma mkV_coeff_eq_zero {F : Type} [Field F] (n : ℕ) (c : Fin n → F) {j : ℕ} (hj : n ≤ j) :
    (mkV n c).coeff j = 0 := by
  rw [mkV_coeff, dite_eq_right_iff]
  intro h
  exact absurd hj (not_le_of_gt h)

private lemma natDegree_mkV_lt {F : Type} [Field F] (n : ℕ) (c : Fin n → F)
    (hc : mkV n c ≠ 0) : (mkV n c).natDegree < n := by
  by_contra h
  have hle : n ≤ (mkV n c).natDegree := Nat.le_of_not_lt h
  have h0 : (mkV n c).leadingCoeff = 0 := by
    rw [Polynomial.leadingCoeff]
    exact mkV_coeff_eq_zero n c hle
  exact Polynomial.leadingCoeff_ne_zero.mpr hc h0

private lemma coeff_mul_mkV_eq_zero {F : Type} [Field F] (r i : ℕ) (Q₀ : Polynomial F)
    (hdeg : Q₀.natDegree = r) (a : Fin (i - r) → F) {j : ℕ} (hj : i ≤ j) :
    (Q₀ * mkV (i - r) a).coeff j = 0 := by
  by_cases ha : mkV (i - r) a = 0
  · simp [ha]
  · have hlt : (mkV (i - r) a).natDegree < i - r := natDegree_mkV_lt (i - r) a ha
    have hri : r < i := by omega
    have hmul : (Q₀ * mkV (i - r) a).natDegree < j := by
      have hle := Polynomial.natDegree_mul_le (p := Q₀) (q := mkV (i - r) a)
      omega
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hmul

private lemma modByMonic_eq_iff_dvd_sub {F : Type} [Field F] (Q₀ : Polynomial F)
    (hQ₀ : Q₀.Monic) (p₁ p₂ : Polynomial F) :
    Q₀ ∣ (p₁ - p₂) ↔ p₁ %ₘ Q₀ = p₂ %ₘ Q₀ := by
  have h1 := Polynomial.modByMonic_add_div p₁ Q₀
  have h2 := Polynomial.modByMonic_add_div p₂ Q₀
  constructor
  · intro hdvd
    have hdvd_rem : Q₀ ∣ (p₁ %ₘ Q₀ - p₂ %ₘ Q₀) := by
      have hEq : p₁ %ₘ Q₀ - p₂ %ₘ Q₀ = (p₁ - p₂) - Q₀ * (p₁ /ₘ Q₀ - p₂ /ₘ Q₀) := by
        linear_combination h1 - h2
      rw [hEq]
      exact dvd_sub hdvd (dvd_mul_right Q₀ _)
    by_cases hQ1 : Q₀.degree = 0
    · have hQone : Q₀ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ₀
        (by
          have : Q₀.natDegree = 0 := by
            rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero]
            exact le_of_eq hQ1
          exact this)
      simp [hQone]
    · by_contra hne
      have hsub_ne : p₁ %ₘ Q₀ - p₂ %ₘ Q₀ ≠ 0 := sub_ne_zero.mpr hne
      have hlt1 : (p₁ %ₘ Q₀).degree < Q₀.degree := Polynomial.degree_modByMonic_lt p₁ hQ₀
      have hlt2 : (p₂ %ₘ Q₀).degree < Q₀.degree := Polynomial.degree_modByMonic_lt p₂ hQ₀
      have hlt : (p₁ %ₘ Q₀ - p₂ %ₘ Q₀).degree < Q₀.degree :=
        lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hlt1 hlt2)
      have hle : Q₀.degree ≤ (p₁ %ₘ Q₀ - p₂ %ₘ Q₀).degree :=
        Polynomial.degree_le_of_dvd hdvd_rem hsub_ne
      exact not_lt_of_ge hle hlt
  · intro heq
    refine ⟨p₁ /ₘ Q₀ - p₂ /ₘ Q₀, ?_⟩
    linear_combination -h1 + h2 + heq

private lemma real_sq_sum_le {α : Type*} (s : Finset α) (a : α → ℝ) :
    (∑ x ∈ s, a x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, a x ^ 2 := by
  have h0 : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (a x - a y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (a x - a y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, a x ^ 2 - (∑ x ∈ s, a x) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.mul_sum]
    ring
  linarith

theorem Conjectures.TwinPrimes.Fqgl2TesterGramOverlapBound : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (r i : ℕ) (Q₀ : Polynomial F),
      Odd (Fintype.card F) → Q₀.Monic → Q₀.natDegree = r →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : (Fin i → F) → Polynomial F := fun c =>
        ∑ k : Fin i, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)
      let overlap : (Fin i → F) → (Fin i → F) → ℝ := fun m₁ m₂ =>
        if Q₀ ∣ (mkV m₁ - mkV m₂) then (1 : ℝ) else 0
      (∀ f : (Fin i → F) → ℂ,
        (∑ m₁ : Fin i → F, ∑ m₂ : Fin i → F, (overlap m₁ m₂ : ℂ) * f m₁ * starRingEnd ℂ (f m₂)).re ≤
          q ^ (i - r : ℕ) * ∑ m : Fin i → F, ‖f m‖ ^ 2) ∧
      (r ≤ i →
        (∑ m₁ : Fin i → F, ∑ m₂ : Fin i → F, (overlap m₁ m₂ : ℂ) * (1 : ℂ) * starRingEnd ℂ (1 : ℂ)).re =
          q ^ (i - r : ℕ) * ∑ _m : Fin i → F, ‖(1 : ℂ)‖ ^ 2)) := by
  classical
  intro F _ _ r i Q₀ _ hQ₀ hdeg q mkV_loc overlap
  have hmkV_eq : mkV_loc = mkV i := rfl
  let rem : (Fin i → F) → Polynomial F := fun m => mkV i m %ₘ Q₀
  let U : Finset (Polynomial F) := Finset.univ.image rem
  let fiber : Polynomial F → Finset (Fin i → F) := fun u => Finset.univ.filter (fun m => rem m = u)
  let K : Finset (Fin i → F) := Finset.univ.filter (fun c => Q₀ ∣ mkV i c)
  have hK_card : K.card = Fintype.card F ^ (i - r) := by
    let φ : (Fin (i - r) → F) → (Fin i → F) := fun a k => (Q₀ * mkV (i - r) a).coeff k
    have hφ_mkV : ∀ a, mkV i (φ a) = Q₀ * mkV (i - r) a := by
      intro a
      exact mkV_coeff_self i (Q₀ * mkV (i - r) a) (fun j hj => coeff_mul_mkV_eq_zero r i Q₀ hdeg a hj)
    have hφ_inj : Function.Injective φ := by
      intro a₁ a₂ h
      have h1 : Q₀ * mkV (i - r) a₁ = Q₀ * mkV (i - r) a₂ := by
        rw [← hφ_mkV a₁, ← hφ_mkV a₂, h]
      exact mkV_injective (i - r) (mul_left_cancel₀ hQ₀.ne_zero h1)
    have hK_eq : K = Finset.univ.image φ := by
      ext c
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h, hh⟩
        by_cases h0 : h = 0
        · refine ⟨0, ?_⟩
          apply mkV_injective i
          rw [hφ_mkV, hh, h0, mul_zero]
          have hmk0 : mkV (i - r) (0 : Fin (i - r) → F) = 0 := by
            ext j
            simp [mkV_coeff]
          rw [hmk0, mul_zero]
        · have hne : mkV i c ≠ 0 := by
            rw [hh]
            exact mul_ne_zero hQ₀.ne_zero h0
          have hlt : (mkV i c).natDegree < i := natDegree_mkV_lt i c hne
          have hdeg_mul : (mkV i c).natDegree = r + h.natDegree := by
            rw [hh, Polynomial.natDegree_mul hQ₀.ne_zero h0, hdeg]
          have hh_lt : h.natDegree < i - r := by omega
          refine ⟨fun k => h.coeff k, ?_⟩
          apply mkV_injective i
          rw [hφ_mkV, hh]
          congr 1
          exact mkV_coeff_self (i - r) h (fun j hj =>
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hh_lt hj))
      · rintro ⟨a, rfl⟩
        rw [hφ_mkV]
        exact dvd_mul_right Q₀ _
    rw [hK_eq, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  have hfiber_card : ∀ u ∈ U, (fiber u).card = Fintype.card F ^ (i - r) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨m₀, _, rfl⟩
    have hfib_eq : fiber (rem m₀) = K.image (fun c => c + m₀) := by
      ext m
      simp only [fiber, K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hrem
        refine ⟨m - m₀, ?_, sub_add_cancel m m₀⟩
        rw [← mkV_sub]
        exact (modByMonic_eq_iff_dvd_sub Q₀ hQ₀ (mkV i m) (mkV i m₀)).mpr hrem
      · rintro ⟨c, hc, rfl⟩
        apply (modByMonic_eq_iff_dvd_sub Q₀ hQ₀ (mkV i (c + m₀)) (mkV i m₀)).mp
        rw [mkV_sub, add_sub_cancel_right]
        exact hc
    rw [hfib_eq, Finset.card_image_of_injective _ (add_left_injective m₀), hK_card]
  have hgram_eq : ∀ f : (Fin i → F) → ℂ,
      (∑ m₁ : Fin i → F, ∑ m₂ : Fin i → F, (overlap m₁ m₂ : ℂ) * f m₁ * starRingEnd ℂ (f m₂)).re =
        ∑ u ∈ U, ‖∑ m ∈ fiber u, f m‖ ^ 2 := by
    intro f
    have hsum_c :
        (∑ m₁ : Fin i → F, ∑ m₂ : Fin i → F, (overlap m₁ m₂ : ℂ) * f m₁ * starRingEnd ℂ (f m₂)) =
          ∑ u ∈ U, (∑ m ∈ fiber u, f m) * starRingEnd ℂ (∑ m ∈ fiber u, f m) := by
      have hinner : ∀ m₁ : Fin i → F,
          (∑ m₂ : Fin i → F, (overlap m₁ m₂ : ℂ) * f m₁ * starRingEnd ℂ (f m₂)) =
            f m₁ * ∑ m₂ ∈ fiber (rem m₁), starRingEnd ℂ (f m₂) := by
        intro m₁
        have hstep : ∀ m₂ : Fin i → F,
            (overlap m₁ m₂ : ℂ) * f m₁ * starRingEnd ℂ (f m₂) =
              if rem m₂ = rem m₁ then f m₁ * starRingEnd ℂ (f m₂) else 0 := by
          intro m₂
          simp only [overlap, hmkV_eq, modByMonic_eq_iff_dvd_sub Q₀ hQ₀]
          split_ifs with h1 h2 h2
          · simp
          · exact absurd h1.symm h2
          · exact absurd h2.symm h1
          · simp
        simp_rw [hstep]
        rw [← Finset.sum_filter, ← Finset.mul_sum]
      simp_rw [hinner]
      rw [← Finset.sum_fiberwise_of_maps_to (g := rem) (t := U)
        (fun m _ => Finset.mem_image_of_mem rem (Finset.mem_univ m))]
      apply Finset.sum_congr rfl
      intro u _
      have hcongr : ∑ m₁ ∈ fiber u, f m₁ * ∑ m₂ ∈ fiber (rem m₁), starRingEnd ℂ (f m₂) =
          ∑ m₁ ∈ fiber u, f m₁ * ∑ m₂ ∈ fiber u, starRingEnd ℂ (f m₂) := by
        apply Finset.sum_congr rfl
        intro m₁ hm₁
        rw [(Finset.mem_filter.mp hm₁).2]
      rw [hcongr, ← Finset.sum_mul, map_sum]
    rw [hsum_c, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  constructor
  · intro f
    rw [hgram_eq f]
    calc
      ∑ u ∈ U, ‖∑ m ∈ fiber u, f m‖ ^ 2
        ≤ ∑ u ∈ U, (∑ m ∈ fiber u, ‖f m‖) ^ 2 := by
          apply Finset.sum_le_sum
          intro u _
          have h1 : ‖∑ m ∈ fiber u, f m‖ ≤ ∑ m ∈ fiber u, ‖f m‖ := norm_sum_le _ _
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ ∑ u ∈ U, ((fiber u).card : ℝ) * ∑ m ∈ fiber u, ‖f m‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro u _
          exact real_sq_sum_le (fiber u) (fun m => ‖f m‖)
      _ = ∑ u ∈ U, q ^ (i - r : ℕ) * ∑ m ∈ fiber u, ‖f m‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro u hu
          rw [hfiber_card u hu, Nat.cast_pow]
      _ = q ^ (i - r : ℕ) * ∑ u ∈ U, ∑ m ∈ fiber u, ‖f m‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = q ^ (i - r : ℕ) * ∑ m : Fin i → F, ‖f m‖ ^ 2 := by
          rw [Finset.sum_fiberwise_of_maps_to (g := rem) (t := U)
            (fun m _ => Finset.mem_image_of_mem rem (Finset.mem_univ m))]
  · intro _
    rw [hgram_eq (fun _ => (1 : ℂ))]
    calc
      ∑ u ∈ U, ‖∑ _m ∈ fiber u, (1 : ℂ)‖ ^ 2
        = ∑ u ∈ U, ((fiber u).card : ℝ) ^ 2 := by
          apply Finset.sum_congr rfl
          intro u _
          simp
      _ = ∑ u ∈ U, q ^ (i - r : ℕ) * ((fiber u).card : ℝ) := by
          apply Finset.sum_congr rfl
          intro u hu
          rw [sq, hfiber_card u hu, Nat.cast_pow]
      _ = q ^ (i - r : ℕ) * ∑ u ∈ U, ∑ _m ∈ fiber u, ‖(1 : ℂ)‖ ^ 2 := by
          rw [← Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro u _
          simp
      _ = q ^ (i - r : ℕ) * ∑ _m : Fin i → F, ‖(1 : ℂ)‖ ^ 2 := by
          rw [Finset.sum_fiberwise_of_maps_to (g := rem) (t := U)
            (fun m _ => Finset.mem_image_of_mem rem (Finset.mem_univ m))]
