import Mathlib

theorem Conjectures.Goldbach.Hpz80mCones : (by
  classical
  exact
    let K := fun x : Fin 5 → ℤ => ∀ j : ℕ, j ≤ 2 →
      ∑ i : Fin 5, (i.val : ℤ)^j * x i = 0
    let B := fun x y : Fin 5 → ℤ => ∀ i, min 0 (x i) ≤ y i ∧ y i ≤ max 0 (x i)
    let A := fun x : Fin 5 → ℤ => K x ∧ ∀ y, K y → B x y → y = 0 ∨ y = x
    ∀ p q : Fin 5 → ℤ, K (q-p) →
      ∃ (u v : Fin 5 → ℤ) (a b : ℕ), A u ∧ A v ∧ B (q-p) u ∧ B (q-p) v ∧
        ∀ i, q i - p i = (a : ℤ) * u i + (b : ℤ) * v i) := by
  classical
  dsimp only
  set K : (Fin 5 → ℤ) → Prop :=
    fun x => ∀ j : ℕ, j ≤ 2 → ∑ i : Fin 5, (i.val : ℤ) ^ j * x i = 0
  set B : (Fin 5 → ℤ) → (Fin 5 → ℤ) → Prop :=
    fun x y => ∀ i, min 0 (x i) ≤ y i ∧ y i ≤ max 0 (x i)
  set A : (Fin 5 → ℤ) → Prop :=
    fun x => K x ∧ ∀ y, K y → B x y → y = 0 ∨ y = x
  -- Parametrization of K by (s, t) = (x 3, x 4)
  let vec : ℤ → ℤ → (Fin 5 → ℤ) := fun s t i =>
    match i with
    | ⟨0, _⟩ => -s - 3 * t
    | ⟨1, _⟩ => 3 * s + 8 * t
    | ⟨2, _⟩ => -3 * s - 6 * t
    | ⟨3, _⟩ => s
    | ⟨4, _⟩ => t
  have hK_vec : ∀ s t : ℤ, K (vec s t) := by
    intro s t j hj
    interval_cases j <;> simp [Fin.sum_univ_five, vec] <;> ring
  have hK_char : ∀ x : Fin 5 → ℤ, K x → x = vec (x 3) (x 4) := by
    intro x hx
    have h0 : x 0 + x 1 + x 2 + x 3 + x 4 = 0 := by
      have := hx 0 (by omega)
      simp only [Fin.sum_univ_five, pow_zero, one_mul] at this
      linarith
    have h1 : x 1 + 2 * x 2 + 3 * x 3 + 4 * x 4 = 0 := by
      have := hx 1 (by omega)
      simp only [Fin.sum_univ_five, pow_one, Fin.val_zero, Fin.val_one, Fin.val_two] at this
      norm_num at this
      linarith
    have h2 : x 1 + 4 * x 2 + 9 * x 3 + 16 * x 4 = 0 := by
      have := hx 2 (by omega)
      simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two] at this
      norm_num at this
      linarith
    have hx0 : x 0 = -x 3 - 3 * x 4 := by omega
    have hx1 : x 1 = 3 * x 3 + 8 * x 4 := by omega
    have hx2 : x 2 = -3 * x 3 - 6 * x 4 := by omega
    funext i
    fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
    · rfl
    · rfl
  have hvec_zero : vec 0 0 = 0 := by
    funext i
    fin_cases i <;> rfl
  have hvec_neg : ∀ s t : ℤ, -vec s t = vec (-s) (-t) := by
    intro s t
    funext i
    fin_cases i <;> dsimp only [vec, Pi.neg_apply] <;> ring
  have hK_neg : ∀ x, K x → K (-x) := by
    intro x hx
    rw [hK_char x hx, hvec_neg]
    exact hK_vec _ _
  have hB_neg : ∀ x y, B (-x) (-y) ↔ B x y := by
    intro x y
    constructor <;> intro h i <;> have hi := h i <;>
      simp only [Pi.neg_apply] at hi ⊢ <;> omega
  have hA_zero : A 0 := by
    refine ⟨by rw [← hvec_zero]; exact hK_vec 0 0, fun y _ hB => Or.inl ?_⟩
    funext i
    have hi := hB i
    change min 0 0 ≤ y i ∧ y i ≤ max 0 0 at hi
    change y i = 0
    omega
  have hB_zero : ∀ x, B x 0 := by
    intro x i
    change min 0 (x i) ≤ 0 ∧ 0 ≤ max 0 (x i)
    omega
  have hA_neg : ∀ x, A x → A (-x) := by
    intro x ⟨hKx, hprim⟩
    refine ⟨hK_neg x hKx, fun y hKy hB => ?_⟩
    have hB' : B x (-y) := by
      have := (hB_neg x (-y)).mp (by simpa using hB)
      exact this
    rcases hprim (-y) (hK_neg y hKy) hB' with h0 | heq
    · left
      have : -(-y) = -(0 : Fin 5 → ℤ) := congrArg Neg.neg h0
      simpa using this
    · right
      have : -(-y) = -x := congrArg Neg.neg heq
      simpa using this
  -- Helper to prove primitivity A (vec s t) from an omega check on (s', t')
  have hprim_of_box : ∀ s t : ℤ,
      (∀ s' t' : ℤ,
        min 0 (-s - 3 * t) ≤ -s' - 3 * t' ∧ -s' - 3 * t' ≤ max 0 (-s - 3 * t) →
        min 0 (3 * s + 8 * t) ≤ 3 * s' + 8 * t' ∧ 3 * s' + 8 * t' ≤ max 0 (3 * s + 8 * t) →
        min 0 (-3 * s - 6 * t) ≤ -3 * s' - 6 * t' ∧ -3 * s' - 6 * t' ≤ max 0 (-3 * s - 6 * t) →
        min 0 s ≤ s' ∧ s' ≤ max 0 s →
        min 0 t ≤ t' ∧ t' ≤ max 0 t →
        (s' = 0 ∧ t' = 0) ∨ (s' = s ∧ t' = t)) →
      A (vec s t) := by
    intro s t hcheck
    refine ⟨hK_vec s t, fun y hKy hB => ?_⟩
    have hy := hK_char y hKy
    have h0 := hB 0
    have h1 := hB 1
    have h2 := hB 2
    have h3 := hB 3
    have h4 := hB 4
    rw [hy] at h0 h1 h2 h3 h4
    dsimp only [vec] at h0 h1 h2 h3 h4
    rcases hcheck (y 3) (y 4) h0 h1 h2 h3 h4 with ⟨hs0, ht0⟩ | ⟨hss, htt⟩
    · left; rw [hy, hs0, ht0, hvec_zero]
    · right; rw [hy, hss, htt]
  have hA0 : A (vec 1 0) := hprim_of_box 1 0 (by intro s' t' _ _ _ _ _; omega)
  have hA1 : A (vec 0 1) := hprim_of_box 0 1 (by intro s' t' _ _ _ _ _; omega)
  have hA2 : A (vec (-1) 1) := hprim_of_box (-1) 1 (by intro s' t' _ _ _ _ _; omega)
  have hA3 : A (vec (-2) 1) := hprim_of_box (-2) 1 (by intro s' t' _ _ _ _ _; omega)
  have hA4 : A (vec (-5) 2) := hprim_of_box (-5) 2 (by
    intro s' t' h0 h1 h2 h3 h4
    have ht1 : 0 ≤ t' := by omega
    have ht2 : t' ≤ 2 := by omega
    interval_cases t' <;> omega)
  have hA5 : A (vec (-8) 3) := hprim_of_box (-8) 3 (by
    intro s' t' h0 h1 h2 h3 h4
    have ht1 : 0 ≤ t' := by omega
    have ht2 : t' ≤ 3 := by omega
    interval_cases t' <;> omega)
  have hA6 : A (vec (-3) 1) := hprim_of_box (-3) 1 (by
    intro s' t' h0 h1 h2 h3 h4
    have ht1 : 0 ≤ t' := by omega
    have ht2 : t' ≤ 1 := by omega
    interval_cases t' <;> omega)
  have hA7 : A (vec (-1) 0) := by
    have := hA_neg (vec 1 0) hA0
    simpa [hvec_neg] using this
  -- Helper: from a conic combination with no coordinate sign cancellation, build the existential witness
  have hcone_finish : ∀ (z u v : Fin 5 → ℤ) (a b : ℕ),
      A u → A v →
      (∀ i, (0 ≤ u i ∧ 0 ≤ v i) ∨ (u i ≤ 0 ∧ v i ≤ 0)) →
      (∀ i, z i = (a : ℤ) * u i + (b : ℤ) * v i) →
      ∃ (u' v' : Fin 5 → ℤ) (a' b' : ℕ), A u' ∧ A v' ∧ B z u' ∧ B z v' ∧
        ∀ i, z i = (a' : ℤ) * u' i + (b' : ℤ) * v' i := by
    intro z u v a b hu hv hsame hsum
    by_cases ha0 : a = 0
    · by_cases hb0 : b = 0
      · refine ⟨0, 0, 0, 0, hA_zero, hA_zero, hB_zero z, hB_zero z, fun i => ?_⟩
        have hi := hsum i
        rw [ha0, hb0] at hi
        simpa using hi
      · refine ⟨0, v, 0, b, hA_zero, hv, hB_zero z, ?_, fun i => ?_⟩
        · intro i
          have hi := hsum i
          rw [ha0] at hi
          simp only [Nat.cast_zero, zero_mul, zero_add] at hi
          have hb1 : (1 : ℤ) ≤ (b : ℤ) := by omega
          rcases le_or_gt 0 (v i) with hv0 | hv0
          · have : v i ≤ (b : ℤ) * v i := by nlinarith
            omega
          · have : (b : ℤ) * v i ≤ v i := by nlinarith
            omega
        · have := hsum i; rw [ha0] at this; simpa using this
    · by_cases hb0 : b = 0
      · refine ⟨u, 0, a, 0, hu, hA_zero, ?_, hB_zero z, fun i => ?_⟩
        · intro i
          have hi := hsum i
          rw [hb0] at hi
          simp only [Nat.cast_zero, zero_mul, add_zero] at hi
          have ha1 : (1 : ℤ) ≤ (a : ℤ) := by omega
          rcases le_or_gt 0 (u i) with hu0 | hu0
          · have : u i ≤ (a : ℤ) * u i := by nlinarith
            omega
          · have : (a : ℤ) * u i ≤ u i := by nlinarith
            omega
        · have := hsum i; rw [hb0] at this; simpa using this
      · refine ⟨u, v, a, b, hu, hv, ?_, ?_, hsum⟩
        · intro i
          have hi := hsum i
          have ha1 : (1 : ℤ) ≤ (a : ℤ) := by omega
          have hb1 : (1 : ℤ) ≤ (b : ℤ) := by omega
          rcases hsame i with ⟨hu0, hv0⟩ | ⟨hu0, hv0⟩
          · have : u i ≤ (a : ℤ) * u i + (b : ℤ) * v i := by nlinarith
            omega
          · have : (a : ℤ) * u i + (b : ℤ) * v i ≤ u i := by nlinarith
            omega
        · intro i
          have hi := hsum i
          have ha1 : (1 : ℤ) ≤ (a : ℤ) := by omega
          have hb1 : (1 : ℤ) ≤ (b : ℤ) := by omega
          rcases hsame i with ⟨hu0, hv0⟩ | ⟨hu0, hv0⟩
          · have : v i ≤ (a : ℤ) * u i + (b : ℤ) * v i := by nlinarith
            omega
          · have : (a : ℤ) * u i + (b : ℤ) * v i ≤ v i := by nlinarith
            omega
  -- Solve for any z = vec s t with t ≥ 0 using the 7 unimodular cones
  have hnonneg : ∀ (s t : ℤ), 0 ≤ t →
      ∃ (u v : Fin 5 → ℤ) (a b : ℕ), A u ∧ A v ∧ B (vec s t) u ∧ B (vec s t) v ∧
        ∀ i, vec s t i = (a : ℤ) * u i + (b : ℤ) * v i := by
    intro s t ht
    by_cases hc0 : 0 ≤ s
    · refine hcone_finish (vec s t) (vec 1 0) (vec 0 1) s.toNat t.toNat hA0 hA1 ?_ ?_
      · intro i; fin_cases i <;> dsimp only [vec] <;> omega
      · intro i; fin_cases i <;> dsimp only [vec] <;> omega
    · by_cases hc1 : -t ≤ s
      · refine hcone_finish (vec s t) (vec 0 1) (vec (-1) 1) (s + t).toNat (-s).toNat hA1 hA2 ?_ ?_
        · intro i; fin_cases i <;> dsimp only [vec] <;> omega
        · intro i; fin_cases i <;> dsimp only [vec] <;> omega
      · by_cases hc2 : -2 * t ≤ s
        · refine hcone_finish (vec s t) (vec (-1) 1) (vec (-2) 1) (s + 2 * t).toNat (-s - t).toNat
            hA2 hA3 ?_ ?_
          · intro i; fin_cases i <;> dsimp only [vec] <;> omega
          · intro i; fin_cases i <;> dsimp only [vec] <;> omega
        · by_cases hc3 : -5 * t ≤ 2 * s
          · refine hcone_finish (vec s t) (vec (-2) 1) (vec (-5) 2)
              (2 * s + 5 * t).toNat (-s - 2 * t).toNat hA3 hA4 ?_ ?_
            · intro i; fin_cases i <;> dsimp only [vec] <;> omega
            · intro i; fin_cases i <;> dsimp only [vec] <;> omega
          · by_cases hc4 : -8 * t ≤ 3 * s
            · refine hcone_finish (vec s t) (vec (-5) 2) (vec (-8) 3)
                (3 * s + 8 * t).toNat (-2 * s - 5 * t).toNat hA4 hA5 ?_ ?_
              · intro i; fin_cases i <;> dsimp only [vec] <;> omega
              · intro i; fin_cases i <;> dsimp only [vec] <;> omega
            · by_cases hc5 : -3 * t ≤ s
              · refine hcone_finish (vec s t) (vec (-8) 3) (vec (-3) 1)
                  (s + 3 * t).toNat (-3 * s - 8 * t).toNat hA5 hA6 ?_ ?_
                · intro i; fin_cases i <;> dsimp only [vec] <;> omega
                · intro i; fin_cases i <;> dsimp only [vec] <;> omega
              · refine hcone_finish (vec s t) (vec (-3) 1) (vec (-1) 0)
                  t.toNat (-s - 3 * t).toNat hA6 hA7 ?_ ?_
                · intro i; fin_cases i <;> dsimp only [vec] <;> omega
                · intro i; fin_cases i <;> dsimp only [vec] <;> omega
  -- Main proof for arbitrary p, q with K (q - p)
  intro p q hKqp
  have hqp : q - p = vec ((q - p) 3) ((q - p) 4) := hK_char (q - p) hKqp
  set s : ℤ := (q - p) 3
  set t : ℤ := (q - p) 4
  rcases le_or_gt 0 t with ht | ht
  · rcases hnonneg s t ht with ⟨u, v, a, b, hu, hv, hBu, hBv, hsum⟩
    refine ⟨u, v, a, b, hu, hv, ?_, ?_, fun i => ?_⟩
    · rwa [hqp]
    · rwa [hqp]
    · have hi : (q - p) i = vec s t i := congrFun hqp i
      simpa [Pi.sub_apply] using hi.trans (hsum i)
  · rcases hnonneg (-s) (-t) (by omega) with ⟨u, v, a, b, hu, hv, hBu, hBv, hsum⟩
    refine ⟨-u, -v, a, b, hA_neg u hu, hA_neg v hv, ?_, ?_, fun i => ?_⟩
    · rw [hqp]
      intro i
      have hi := hBu i
      have hni : (-vec s t) i = vec (-s) (-t) i := congrFun (hvec_neg s t) i
      simp only [Pi.neg_apply] at hni ⊢
      omega
    · rw [hqp]
      intro i
      have hi := hBv i
      have hni : (-vec s t) i = vec (-s) (-t) i := congrFun (hvec_neg s t) i
      simp only [Pi.neg_apply] at hni ⊢
      omega
    · have hi : (q - p) i = vec s t i := congrFun hqp i
      have hni : (-vec s t) i = vec (-s) (-t) i := congrFun (hvec_neg s t) i
      have hsi := hsum i
      simp only [Pi.sub_apply, Pi.neg_apply] at hi hni ⊢
      linarith
