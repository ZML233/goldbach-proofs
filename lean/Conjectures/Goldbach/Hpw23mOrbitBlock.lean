import Mathlib

theorem Conjectures.Goldbach.Hpw23mOrbitBlock : (by
  classical
  exact
    ∀ (n m : ℕ) (A : Fin n → Fin m → Fin n → ℚ),
      0 < m → (∀ i a j, 0 ≤ A i a j) →
      ((¬ ∃ w : Fin n → ℚ, (∀ i, 0 < w i) ∧
        ∀ i a, (∑ j, A i a j * w j) < w i) ↔
      (∃ x : Fin n → ℚ, x ≠ 0 ∧ (∀ i, 0 ≤ x i) ∧
        ∀ i, ∃ a, x i ≤ ∑ j, A i a j * x j))) := by
  classical
  have hmain : ∀ (n : ℕ) {α : Type} [Fintype α] [Nonempty α] (A : Fin n → α → Fin n → ℚ),
      (∀ i a j, 0 ≤ A i a j) →
      (∃ w : Fin n → ℚ, (∀ i, 0 < w i) ∧ ∀ i a, (∑ j, A i a j * w j) < w i) ∨
      (∃ x : Fin n → ℚ, x ≠ 0 ∧ (∀ i, 0 ≤ x i) ∧ ∀ i, ∃ a, x i ≤ ∑ j, A i a j * x j) := by
    intro n
    induction n with
    | zero =>
      intro α _ _ A _
      left
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro α _ _ A hA
      by_cases hself : ∃ b : α, 1 ≤ A 0 b 0
      · right
        obtain ⟨b₀, hb₀⟩ := hself
        let x : Fin (k + 1) → ℚ := Fin.cons 1 (fun _ => 0)
        refine ⟨x, ?_, ?_, ?_⟩
        · intro h0
          have h1 : x 0 = 0 := congr_fun h0 0
          simp only [x, Fin.cons_zero] at h1
          norm_num at h1
        · intro i
          refine Fin.cases ?_ ?_ i
          · simp only [x, Fin.cons_zero]
            norm_num
          · intro j
            simp only [x, Fin.cons_succ]
            norm_num
        · intro i
          refine Fin.cases ?_ ?_ i
          · refine ⟨b₀, ?_⟩
            rw [Fin.sum_univ_succ]
            simp only [x, Fin.cons_zero, Fin.cons_succ, mul_one, mul_zero, Finset.sum_const_zero, add_zero]
            exact hb₀
          · intro j
            refine ⟨b₀, ?_⟩
            simp only [x, Fin.cons_succ]
            refine Finset.sum_nonneg (fun r _ => mul_nonneg (hA j.succ b₀ r) ?_)
            refine Fin.cases ?_ ?_ r
            · simp only [x, Fin.cons_zero]; norm_num
            · intro r'; simp only [x, Fin.cons_succ]; norm_num
      · have hlt1 : ∀ b : α, A 0 b 0 < 1 := by
          intro b
          by_contra hge
          exact hself ⟨b, le_of_not_gt hge⟩
        have hden : ∀ b : α, 0 < 1 - A 0 b 0 := fun b => sub_pos.mpr (hlt1 b)
        let c : α → Fin k → ℚ := fun b j => A 0 b j.succ / (1 - A 0 b 0)
        have hc : ∀ b j, 0 ≤ c b j := fun b j => div_nonneg (hA 0 b j.succ) (le_of_lt (hden b))
        let A' : Fin k → α × α → Fin k → ℚ :=
          fun i p j => A i.succ p.1 j.succ + A i.succ p.1 0 * c p.2 j
        have hA' : ∀ i p j, 0 ≤ A' i p j := fun i p j => by
          dsimp only [A']
          linarith [hA i.succ p.1 j.succ, mul_nonneg (hA i.succ p.1 0) (hc p.2 j)]
        rcases ih A' hA' with ⟨w', hw'pos, hw'lt⟩ | ⟨x', hx'ne, hx'nonneg, hx'ge⟩
        · left
          obtain ⟨bstar, _, hbstar⟩ := Finset.exists_max_image (Finset.univ : Finset α)
            (fun b => ∑ j : Fin k, c b j * w' j) Finset.univ_nonempty
          let Mlo : ℚ := ∑ j : Fin k, c bstar j * w' j
          have hMlo_nonneg : 0 ≤ Mlo :=
            Finset.sum_nonneg (fun j _ => mul_nonneg (hc bstar j) (le_of_lt (hw'pos j)))
          have hMlo_ge : ∀ b : α, ∑ j : Fin k, c b j * w' j ≤ Mlo :=
            fun b => hbstar b (Finset.mem_univ b)
          have hgap_pos : ∀ (i : Fin k) (a : α),
              0 < w' i - (A i.succ a 0 * Mlo + ∑ j : Fin k, A i.succ a j.succ * w' j) := by
            intro i a
            have hlt := hw'lt i (a, bstar)
            have heq : ∑ j : Fin k, A' i (a, bstar) j * w' j =
                A i.succ a 0 * Mlo + ∑ j : Fin k, A i.succ a j.succ * w' j := by
              simp only [A', Mlo, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
              rw [add_comm]
              congr 1
              refine Finset.sum_congr rfl (fun j _ => by ring)
            linarith
          have hex_eps : ∃ ε : ℚ, 0 < ε ∧ ∀ (i : Fin k) (a : α),
              A i.succ a 0 * ε < w' i - (A i.succ a 0 * Mlo + ∑ j : Fin k, A i.succ a j.succ * w' j) := by
            rcases Nat.eq_zero_or_pos k with rfl | hk
            · exact ⟨1, by norm_num, fun i => Fin.elim0 i⟩
            · have hne : (Finset.univ : Finset (Fin k × α)).Nonempty :=
                ⟨(⟨0, hk⟩, Classical.arbitrary α), Finset.mem_univ _⟩
              obtain ⟨⟨i0, a0⟩, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin k × α))
                (fun p : Fin k × α => w' p.1 - (A p.1.succ p.2 0 * Mlo + ∑ j : Fin k, A p.1.succ p.2 j.succ * w' j))
                hne
              let gmin : ℚ := w' i0 - (A i0.succ a0 0 * Mlo + ∑ j : Fin k, A i0.succ a0 j.succ * w' j)
              have hgmin_pos : 0 < gmin := hgap_pos i0 a0
              let D : ℚ := 1 + ∑ i : Fin k, ∑ a : α, A i.succ a 0
              have hD_pos : 0 < D := by
                have hsum0 : 0 ≤ ∑ i : Fin k, ∑ a : α, A i.succ a 0 :=
                  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun a _ => hA i.succ a 0))
                linarith
              refine ⟨gmin / D, div_pos hgmin_pos hD_pos, ?_⟩
              intro i a
              have hle_D : A i.succ a 0 < D := by
                have h1 : A i.succ a 0 ≤ ∑ a' : α, A i.succ a' 0 :=
                  Finset.single_le_sum (fun a' _ => hA i.succ a' 0) (Finset.mem_univ a)
                have h2 : ∑ a' : α, A i.succ a' 0 ≤ ∑ i' : Fin k, ∑ a' : α, A i'.succ a' 0 :=
                  Finset.single_le_sum (fun i' _ => Finset.sum_nonneg (fun a' _ => hA i'.succ a' 0)) (Finset.mem_univ i)
                linarith
              have hmul : A i.succ a 0 * (gmin / D) < D * (gmin / D) :=
                mul_lt_mul_of_pos_right hle_D (div_pos hgmin_pos hD_pos)
              rw [mul_div_cancel₀ _ (ne_of_gt hD_pos)] at hmul
              have hgle : gmin ≤ w' i - (A i.succ a 0 * Mlo + ∑ j : Fin k, A i.succ a j.succ * w' j) :=
                hmin (i, a) (Finset.mem_univ (i, a))
              linarith
          obtain ⟨ε, hεpos, hεlt⟩ := hex_eps
          let w0 : ℚ := Mlo + ε
          refine ⟨Fin.cons w0 w', ?_, ?_⟩
          · intro i
            refine Fin.cases ?_ ?_ i
            · simp only [Fin.cons_zero, w0]
              linarith
            · intro j
              simp only [Fin.cons_succ]
              exact hw'pos j
          · intro i a
            refine Fin.cases ?_ ?_ i
            · rw [Fin.sum_univ_succ]
              simp only [Fin.cons_zero, Fin.cons_succ]
              have h0 : ∑ j : Fin k, c a j * w' j < w0 := lt_of_le_of_lt (hMlo_ge a) (by linarith)
              have h1 := mul_lt_mul_of_pos_left h0 (hden a)
              rw [Finset.mul_sum] at h1
              have h2 : ∑ j : Fin k, (1 - A 0 a 0) * (c a j * w' j) = ∑ j : Fin k, A 0 a j.succ * w' j := by
                refine Finset.sum_congr rfl (fun j _ => ?_)
                simp only [c]
                rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt (hden a))]
              rw [h2] at h1
              linarith
            · intro i'
              rw [Fin.sum_univ_succ]
              simp only [Fin.cons_zero, Fin.cons_succ]
              have hstep := hεlt i' a
              have hmul_eq : A i'.succ a 0 * w0 = A i'.succ a 0 * Mlo + A i'.succ a 0 * ε := by
                simp only [w0]; ring
              linarith
        · right
          obtain ⟨bstar, _, hbstar⟩ := Finset.exists_max_image (Finset.univ : Finset α)
            (fun b => ∑ j : Fin k, c b j * x' j) Finset.univ_nonempty
          let x0 : ℚ := ∑ j : Fin k, c bstar j * x' j
          have hx0_nonneg : 0 ≤ x0 :=
            Finset.sum_nonneg (fun j _ => mul_nonneg (hc bstar j) (hx'nonneg j))
          have hx0_ge : ∀ b : α, ∑ j : Fin k, c b j * x' j ≤ x0 :=
            fun b => hbstar b (Finset.mem_univ b)
          refine ⟨Fin.cons x0 x', ?_, ?_, ?_⟩
          · intro h0
            apply hx'ne
            funext i
            have h1 := congr_fun h0 i.succ
            simpa only [Fin.cons_succ, Pi.zero_apply] using h1
          · intro i
            refine Fin.cases ?_ ?_ i
            · simpa only [Fin.cons_zero] using hx0_nonneg
            · intro j
              simpa only [Fin.cons_succ] using hx'nonneg j
          · intro i
            refine Fin.cases ?_ ?_ i
            · refine ⟨bstar, ?_⟩
              rw [Fin.sum_univ_succ]
              simp only [Fin.cons_zero, Fin.cons_succ]
              have h1 : (1 - A 0 bstar 0) * x0 = ∑ j : Fin k, A 0 bstar j.succ * x' j := by
                simp only [x0, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun j _ => ?_)
                simp only [c]
                rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt (hden bstar))]
              linarith
            · intro i'
              obtain ⟨⟨a, b⟩, hab⟩ := hx'ge i'
              refine ⟨a, ?_⟩
              rw [Fin.sum_univ_succ]
              simp only [Fin.cons_zero, Fin.cons_succ]
              have heq : ∑ j : Fin k, A' i' (a, b) j * x' j =
                  (∑ j : Fin k, A i'.succ a j.succ * x' j) + A i'.succ a 0 * (∑ j : Fin k, c b j * x' j) := by
                simp only [A', add_mul, Finset.sum_add_distrib, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl (fun j _ => by ring)
              have hle : A i'.succ a 0 * (∑ j : Fin k, c b j * x' j) ≤ A i'.succ a 0 * x0 :=
                mul_le_mul_of_nonneg_left (hx0_ge b) (hA i'.succ a 0)
              linarith
  intro n m A hm hA
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  constructor
  · intro hnw
    rcases hmain n A hA with hw | hx
    · exact False.elim (hnw hw)
    · exact hx
  · rintro ⟨x, hxne, hxnonneg, hxge⟩ ⟨w, hwpos, hwlt⟩
    have hex : ∃ i : Fin n, x i ≠ 0 := by
      by_contra hall
      apply hxne
      funext i
      by_contra hi
      exact hall ⟨i, hi⟩
    obtain ⟨i1, hi1⟩ := hex
    obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
      (fun i => x i / w i) ⟨i1, Finset.mem_univ i1⟩
    let M : ℚ := x i0 / w i0
    have hxi1_pos : 0 < x i1 := lt_of_le_of_ne (hxnonneg i1) (Ne.symm hi1)
    have hMpos : 0 < M := lt_of_lt_of_le (div_pos hxi1_pos (hwpos i1)) (hi0 i1 (Finset.mem_univ i1))
    have hxle : ∀ j : Fin n, x j ≤ M * w j := by
      intro j
      exact (div_le_iff₀ (hwpos j)).mp (hi0 j (Finset.mem_univ j))
    obtain ⟨a, ha⟩ := hxge i0
    have hsum1 : ∑ j : Fin n, A i0 a j * x j ≤ ∑ j : Fin n, A i0 a j * (M * w j) :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hxle j) (hA i0 a j))
    have hsum2 : ∑ j : Fin n, A i0 a j * (M * w j) = M * ∑ j : Fin n, A i0 a j * w j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    have hsum3 : M * ∑ j : Fin n, A i0 a j * w j < M * w i0 :=
      mul_lt_mul_of_pos_left (hwlt i0 a) hMpos
    have hxi0 : x i0 = M * w i0 := (div_mul_cancel₀ (x i0) (ne_of_gt (hwpos i0))).symm
    linarith
