import Mathlib

theorem Conjectures.Goldbach.ExplorepDOctantWeightedDefect : (by
  classical
  exact ∀ N : ℕ, Even N → 24 ≤ N →
    let P := (Finset.range N).filter fun p => 11 < p ∧ 2*p < N ∧ p.Prime ∧ (N-p).Prime
    let R := fun m : ℕ => (Finset.range m).filter fun i => i ≠ 0 ∧ i ≠ N % m
    let X := R 5
    let Y := R 7
    let Z := R 11
    let T := fun x y z : ℕ => (P.filter fun p => p % 5 = x ∧ p % 7 = y ∧ p % 11 = z).card
    let B := fun (f : ℕ → ℕ → ℕ → ℤ) (x y z a b c : ℕ) =>
      f x y z * f a y z * f x b z * f x y c * f a b z * f a y c * f x b c * f a b c
    let L := fun (f : ℕ → ℕ → ℕ → ℤ) => ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, B f x y z a b c
    let t := fun x y z : ℕ => (T x y z : ℤ)
    let u := fun x y z : ℕ => if T x y z % 2 = 0 then t x y z else -t x y z
    0 ≤ L u ∧ L u ≤ L t ∧ (L u = L t ↔ (∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, ∀ a ∈ X, ∀ b ∈ Y, ∀ c ∈ Z, 0 < B t x y z a b c → 0 < B u x y z a b c))) := by
  classical
  intro N _ _ P R X Y Z T B L t u
  have ht_nn : ∀ x y z : ℕ, 0 ≤ t x y z := fun x y z => Int.natCast_nonneg _
  have hu_le : ∀ x y z : ℕ, u x y z ≤ t x y z := by
    intro x y z; dsimp [u]; split_ifs <;> linarith [ht_nn x y z]
  have hu_abs : ∀ x y z : ℕ, |u x y z| = t x y z := by
    intro x y z; dsimp [u]; split_ifs
    · exact abs_of_nonneg (ht_nn x y z)
    · rw [abs_neg]; exact abs_of_nonneg (ht_nn x y z)
  have hBt_nn : ∀ x y z a b c : ℕ, 0 ≤ B t x y z a b c := by
    intro x y z a b c; dsimp [B]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (ht_nn _ _ _) (ht_nn _ _ _)) (ht_nn _ _ _)) (ht_nn _ _ _))
      (ht_nn _ _ _)) (ht_nn _ _ _)) (ht_nn _ _ _)) (ht_nn _ _ _)
  have hB_abs : ∀ x y z a b c : ℕ, |B u x y z a b c| = B t x y z a b c := by
    intro x y z a b c; dsimp [B]
    simp only [abs_mul, hu_abs]
  have hB_le : ∀ x y z a b c : ℕ, B u x y z a b c ≤ B t x y z a b c := by
    intro x y z a b c
    calc B u x y z a b c ≤ |B u x y z a b c| := le_abs_self _
      _ = B t x y z a b c := hB_abs x y z a b c
  have hL_nn : 0 ≤ L u := by
    let g : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ := fun y z b c x =>
      u x y z * u x b z * u x y c * u x b c
    have hstep : L u = ∑ y ∈ Y, ∑ z ∈ Z, ∑ b ∈ Y, ∑ c ∈ Z, (∑ x ∈ X, g y z b c x) ^ 2 := by
      have h1 : ∀ y ∈ Y, ∀ z ∈ Z, ∀ b ∈ Y, ∀ c ∈ Z,
          (∑ x ∈ X, g y z b c x) ^ 2 = ∑ x ∈ X, ∑ a ∈ X, g y z b c x * g y z b c a := by
        intro y _ z _ b _ c _
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      rw [Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun z hz =>
        Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc => h1 y hy z hz b hb c hc]
      trans ∑ x ∈ X, ∑ a ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ b ∈ Y, ∑ c ∈ Z, g y z b c x * g y z b c a
      · dsimp only [L, B]
        refine Finset.sum_congr rfl fun x _ => ?_
        trans ∑ y ∈ Y, ∑ a ∈ X, ∑ z ∈ Z, ∑ b ∈ Y, ∑ c ∈ Z, g y z b c x * g y z b c a
        · refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ =>
            Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
          dsimp [g]; ring
        · rw [Finset.sum_comm]
      · -- swap (x, a) past (y, z, b, c) via sum_comm!
        let F := fun x a y z b c => g y z b c x * g y z b c a
        change ∑ x ∈ X, ∑ a ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ b ∈ Y, ∑ c ∈ Z, F x a y z b c =
          ∑ y ∈ Y, ∑ z ∈ Z, ∑ b ∈ Y, ∑ c ∈ Z, ∑ x ∈ X, ∑ a ∈ X, F x a y z b c
        calc ∑ x ∈ X, ∑ a ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ b ∈ Y, ∑ c ∈ Z, F x a y z b c
            = ∑ x ∈ X, ∑ y ∈ Y, ∑ a ∈ X, ∑ z ∈ Z, ∑ b ∈ Y, ∑ c ∈ Z, F x a y z b c :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ y ∈ Y, ∑ x ∈ X, ∑ a ∈ X, ∑ z ∈ Z, ∑ b ∈ Y, ∑ c ∈ Z, F x a y z b c :=
              Finset.sum_comm
          _ = ∑ y ∈ Y, ∑ x ∈ X, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, F x a y z b c :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ y ∈ Y, ∑ z ∈ Z, ∑ x ∈ X, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, F x a y z b c :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ y ∈ Y, ∑ z ∈ Z, ∑ x ∈ X, ∑ b ∈ Y, ∑ a ∈ X, ∑ c ∈ Z, F x a y z b c :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ y ∈ Y, ∑ z ∈ Z, ∑ b ∈ Y, ∑ x ∈ X, ∑ a ∈ X, ∑ c ∈ Z, F x a y z b c :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ y ∈ Y, ∑ z ∈ Z, ∑ b ∈ Y, ∑ x ∈ X, ∑ c ∈ Z, ∑ a ∈ X, F x a y z b c :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ y ∈ Y, ∑ z ∈ Z, ∑ b ∈ Y, ∑ c ∈ Z, ∑ x ∈ X, ∑ a ∈ X, F x a y z b c :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hstep]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL_le : L u ≤ L t :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ =>
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
        hB_le x y z a b c
  refine ⟨hL_nn, hL_le, ?_⟩
  constructor
  · intro heq x hx y hy z hz a ha b hb c hc hpos
    have hdiff : ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z,
        (B t x y z a b c - B u x y z a b c) = 0 := by
      dsimp only [L] at heq
      simp_rw [Finset.sum_sub_distrib]
      linarith
    have hnn : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, ∀ a ∈ X, ∀ b ∈ Y, ∀ c ∈ Z,
        0 ≤ B t x y z a b c - B u x y z a b c :=
      fun x _ y _ z _ a _ b _ c _ => sub_nonneg.mpr (hB_le x y z a b c)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx =>
      Finset.sum_nonneg fun y hy => Finset.sum_nonneg fun z hz =>
      Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb =>
      Finset.sum_nonneg fun c hc => hnn x hx y hy z hz a ha b hb c hc).mp hdiff x hx
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun y hy =>
      Finset.sum_nonneg fun z hz => Finset.sum_nonneg fun a ha =>
      Finset.sum_nonneg fun b hb => Finset.sum_nonneg fun c hc =>
      hnn x hx y hy z hz a ha b hb c hc).mp h1 y hy
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun z hz =>
      Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb =>
      Finset.sum_nonneg fun c hc => hnn x hx y hy z hz a ha b hb c hc).mp h2 z hz
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun a ha =>
      Finset.sum_nonneg fun b hb => Finset.sum_nonneg fun c hc =>
      hnn x hx y hy z hz a ha b hb c hc).mp h3 a ha
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun b hb =>
      Finset.sum_nonneg fun c hc => hnn x hx y hy z hz a ha b hb c hc).mp h4 b hb
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun c hc =>
      hnn x hx y hy z hz a ha b hb c hc).mp h5 c hc
    linarith
  · intro hall
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy =>
      Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun a ha =>
      Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc => ?_
    have hnn := hBt_nn x y z a b c
    rcases hnn.eq_or_lt with h0 | hp
    · have habs := hB_abs x y z a b c
      rw [← h0] at habs
      rw [abs_eq_zero.mp habs, ← h0]
    · have hup := hall x hx y hy z hz a ha b hb c hc hp
      have habs := hB_abs x y z a b c
      rwa [abs_of_pos hup] at habs
