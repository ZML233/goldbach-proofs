import Mathlib

private def s3Anchors : Fin 9 → Fin 10 × Fin 10 :=
  ![(0,0),(1,1),(2,2),(2,3),(3,0),(4,4),(5,5),(2,6),(6,0)]

private def s3Table (x : Fin 9) : Fin 3 → Fin 10 :=
  ![⟨x.val / 3, by omega⟩, ⟨x.val % 3, by omega⟩,
    ⟨((x.val / 3) + (x.val % 3)) % 3, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]

private theorem s3_table_pair :
    ∀ a e : Fin 3, a ≠ e → ∀ u v : Fin 3,
      ∃ x : Fin 9, (s3Table x a).val = u.val ∧ (s3Table x e).val = v.val := by
  decide

private theorem s3_table_small : ∀ (x : Fin 9) (a : Fin 3), (s3Table x a).val < 3 := by
  decide

private theorem s3_anchor_injective : Function.Injective s3Anchors := by
  change ∀ x y : Fin 9, s3Anchors x = s3Anchors y → x = y
  decide

private theorem s3_anchor_facts (L : Fin 3 → Fin 10 × Fin 10 → Fin 10)
    (hPair : ∀ a e : Fin 3, a ≠ e → Function.Injective (fun p => (L a p, L e p)))
    (hAnchor : ∀ (x : Fin 9) (a : Fin 3), L a (s3Anchors x) = s3Table x a) :
    (∀ p, (((L 0 p).val < 3 ∧ (L 1 p).val < 3) → (L 2 p).val < 3) ∧
      (((L 0 p).val < 3 ∧ (L 2 p).val < 3) → (L 1 p).val < 3) ∧
      (((L 1 p).val < 3 ∧ (L 2 p).val < 3) → (L 0 p).val < 3)) ∧
    (Finset.univ.filter fun p => (L 0 p).val < 3 ∧ (L 1 p).val < 3 ∧ (L 2 p).val < 3) =
      Finset.univ.image s3Anchors ∧
    (Finset.univ.filter fun p => (L 0 p).val < 3 ∧ (L 1 p).val < 3 ∧ (L 2 p).val < 3).card = 9 := by
  have small (x : Fin 9) (a : Fin 3) : (L a (s3Anchors x)).val < 3 := by
    rw [hAnchor x a]
    exact s3_table_small x a
  have locate (p : Fin 10 × Fin 10) (a e : Fin 3) (hne : a ≠ e)
      (ha : (L a p).val < 3) (he : (L e p).val < 3) : ∃ x, s3Anchors x = p := by
    obtain ⟨x, hx, hy⟩ := s3_table_pair a e hne ⟨_, ha⟩ ⟨_, he⟩
    refine ⟨x, hPair a e hne (Prod.ext ?_ ?_)⟩
    · exact (hAnchor x a).trans (Fin.ext hx)
    · exact (hAnchor x e).trans (Fin.ext hy)
  have closure (p : Fin 10 × Fin 10) (a e f : Fin 3) (hne : a ≠ e)
      (hs : (L a p).val < 3 ∧ (L e p).val < 3) : (L f p).val < 3 := by
    obtain ⟨x, rfl⟩ := locate p a e hne hs.1 hs.2
    exact small x f
  have blockEq :
      (Finset.univ.filter fun p => (L 0 p).val < 3 ∧ (L 1 p).val < 3 ∧ (L 2 p).val < 3) =
        Finset.univ.image s3Anchors := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · exact fun hp => locate p 0 1 (by decide) hp.1 hp.2.1
    · rintro ⟨x, rfl⟩
      exact ⟨small x 0, small x 1, small x 2⟩
  refine ⟨fun p => ⟨closure p 0 1 2 (by decide), closure p 0 2 1 (by decide),
    closure p 1 2 0 (by decide)⟩, blockEq, ?_⟩
  rw [blockEq, Finset.card_image_of_injective _ s3_anchor_injective]
  decide

private theorem farDegree (f g h : Fin 10 → Fin 10)
    (hf : Function.Bijective f) (hg : Function.Bijective g) (hh : Function.Bijective h)
    (hc : ∀ x, ((((f x).val < 3 ∧ (g x).val < 3) → (h x).val < 3) ∧
      (((f x).val < 3 ∧ (h x).val < 3) → (g x).val < 3) ∧
      (((g x).val < 3 ∧ (h x).val < 3) → (f x).val < 3))) :
    (Finset.univ.filter (fun x => 3 ≤ (f x).val ∧ 3 ≤ (g x).val ∧ 3 ≤ (h x).val)).card =
      1 + 2 * (Finset.univ.filter (fun x => (f x).val < 3 ∧ (g x).val < 3 ∧
        (h x).val < 3)).card := by
  classical
  have smallCard (q : Fin 10 → Fin 10) (hq : Function.Bijective q) :
      (Finset.univ.filter (fun x => (q x).val < 3)).card = 3 := by
    have count : (Finset.univ.filter (fun x => (q x).val < 3)).card =
        (Finset.Iio (3 : Fin 10)).card := by
      refine Finset.card_bij (fun x _ => q x) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hx).2
      · intro x _ y _ he
        exact hq.1 he
      · intro y hy
        obtain ⟨x, rfl⟩ := hq.2 y
        have hy' : q x < (3 : Fin 10) := Finset.mem_Iio.mp hy
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'⟩, rfl⟩
    exact count.trans (by decide)
  have pointCount (x : Fin 10) :
      (if 3 ≤ (f x).val ∧ 3 ≤ (g x).val ∧ 3 ≤ (h x).val then 1 else 0) +
        (if (f x).val < 3 then 1 else 0) +
        (if (g x).val < 3 then 1 else 0) +
        (if (h x).val < 3 then 1 else 0) =
      1 + 2 * (if (f x).val < 3 ∧ (g x).val < 3 ∧ (h x).val < 3 then 1 else 0 : ℕ) := by
    have cx := hc x
    simp only [← Nat.not_lt]
    by_cases h0 : (f x).val < 3 <;> by_cases h1 : (g x).val < 3 <;>
      by_cases h2 : (h x).val < 3 <;> simp [h0, h1, h2] at cx ⊢
  have summed := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 10))) rfl
    (fun x _ => pointCount x)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one, Nat.cast_id, Finset.card_univ,
    Fintype.card_fin, smallCard f hf, smallCard g hg, smallCard h hh] at summed
  omega

/-- 0/1 indicator of a cell, used as a linear-arithmetic atom. -/
private def ind (P : Prop) [Decidable P] : ℕ := if P then 1 else 0

private theorem ite_eq_ind (P : Prop) [Decidable P] : (if P then 1 else 0 : ℕ) = ind P := rfl

private theorem card_fin10 (P : Fin 10 → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (if P 0 then 1 else 0) + (if P 1 then 1 else 0) + (if P 2 then 1 else 0) +
      (if P 3 then 1 else 0) + (if P 4 then 1 else 0) + (if P 5 then 1 else 0) +
      (if P 6 then 1 else 0) + (if P 7 then 1 else 0) + (if P 8 then 1 else 0) +
      (if P 9 then 1 else 0) := by
  rw [Finset.card_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  omega

private theorem s3_count_core0 (far : Fin 10 × Fin 10 → Prop) [DecidablePred far]
    (hr0 : (Finset.univ.filter fun c => far (0,c)).card = 3)
    (hr1 : (Finset.univ.filter fun c => far (1,c)).card = 3)
    (hr3 : (Finset.univ.filter fun c => far (3,c)).card = 3)
    (hr4 : (Finset.univ.filter fun c => far (4,c)).card = 3)
    (hr5 : (Finset.univ.filter fun c => far (5,c)).card = 3)
    (hr6 : (Finset.univ.filter fun c => far (6,c)).card = 3)
    (hc1 : (Finset.univ.filter fun b => far (b,1)).card = 3)
    (hc2 : (Finset.univ.filter fun b => far (b,2)).card = 3)
    (hc3 : (Finset.univ.filter fun b => far (b,3)).card = 3)
    (hc4 : (Finset.univ.filter fun b => far (b,4)).card = 3)
    (hc5 : (Finset.univ.filter fun b => far (b,5)).card = 3)
    (hc6 : (Finset.univ.filter fun b => far (b,6)).card = 3)
    (a00 : ¬ far (0,0)) (a11 : ¬ far (1,1)) (a22 : ¬ far (2,2)) (a23 : ¬ far (2,3))
    (a30 : ¬ far (3,0)) (a44 : ¬ far (4,4)) (a55 : ¬ far (5,5)) (a26 : ¬ far (2,6))
    (a60 : ¬ far (6,0))
    (f10 : far (1,0)) (f40 : far (4,0)) (f50 : far (5,0))
    (f21 : far (2,1)) (f24 : far (2,4)) (f25 : far (2,5))
    (hlateRow : ∀ b c : Fin 10, 7 ≤ b.val → c ≠ 0 → ¬ far (b, c))
    (hlateCol : ∀ b c : Fin 10, 7 ≤ c.val → b ≠ 2 → ¬ far (b, c)) :
        (∀ b : Fin 10, (b = 0 ∨ b = 3 ∨ b = 6) →
      (Finset.univ.filter (fun c : Fin 10 => (c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) ∧ far (b, c))).card = 3) := by
  have l07 (b : Fin 10) (hb : b ≠ 2) : ¬ far (b,7) := hlateCol b 7 (by decide) hb
  have l08 (b : Fin 10) (hb : b ≠ 2) : ¬ far (b,8) := hlateCol b 8 (by decide) hb
  have l09 (b : Fin 10) (hb : b ≠ 2) : ¬ far (b,9) := hlateCol b 9 (by decide) hb
  have l7 (c : Fin 10) (hc : c ≠ 0) : ¬ far (7,c) := hlateRow 7 c (by decide) hc
  have l8 (c : Fin 10) (hc : c ≠ 0) : ¬ far (8,c) := hlateRow 8 c (by decide) hc
  have l9 (c : Fin 10) (hc : c ≠ 0) : ¬ far (9,c) := hlateRow 9 c (by decide) hc
  simp only [card_fin10] at hr0 hr1 hr3 hr4 hr5 hr6 hc1 hc2 hc3 hc4 hc5 hc6
  simp only [a00, a11, a22, a23, a30, a44, a55, a26, a60, f10, f40, f50, f21, f24, f25, l07, l08, l09, l7, l8, l9, Fin.reduceEq, false_or, or_false, true_and, false_and, true_or, or_true, ite_false, ite_true, ne_eq, not_true_eq_false, not_false_eq_true, and_false, and_true, Prod.mk.injEq] at hr0 hr1 hr3 hr4 hr5 hr6 hc1 hc2 hc3 hc4 hc5 hc6
  simp only [ite_eq_ind] at hr0 hr1 hr3 hr4 hr5 hr6 hc1 hc2 hc3 hc4 hc5 hc6
  rintro x (rfl | rfl | rfl) <;> rw [card_fin10] <;> simp only [a00, a11, a22, a23, a30, a44, a55, a26, a60, f10, f40, f50, f21, f24, f25, l07, l08, l09, l7, l8, l9, Fin.reduceEq, false_or, or_false, true_and, false_and, true_or, or_true, ite_false, ite_true, ne_eq, not_true_eq_false, not_false_eq_true, and_false, and_true, Prod.mk.injEq] <;>
      simp only [ite_eq_ind] <;> linarith

private theorem s3_count_core1 (far : Fin 10 × Fin 10 → Prop) [DecidablePred far]
    (hr0 : (Finset.univ.filter fun c => far (0,c)).card = 3)
    (hr1 : (Finset.univ.filter fun c => far (1,c)).card = 3)
    (hr3 : (Finset.univ.filter fun c => far (3,c)).card = 3)
    (hr4 : (Finset.univ.filter fun c => far (4,c)).card = 3)
    (hr5 : (Finset.univ.filter fun c => far (5,c)).card = 3)
    (hr6 : (Finset.univ.filter fun c => far (6,c)).card = 3)
    (hc1 : (Finset.univ.filter fun b => far (b,1)).card = 3)
    (hc2 : (Finset.univ.filter fun b => far (b,2)).card = 3)
    (hc3 : (Finset.univ.filter fun b => far (b,3)).card = 3)
    (hc4 : (Finset.univ.filter fun b => far (b,4)).card = 3)
    (hc5 : (Finset.univ.filter fun b => far (b,5)).card = 3)
    (hc6 : (Finset.univ.filter fun b => far (b,6)).card = 3)
    (a00 : ¬ far (0,0)) (a11 : ¬ far (1,1)) (a22 : ¬ far (2,2)) (a23 : ¬ far (2,3))
    (a30 : ¬ far (3,0)) (a44 : ¬ far (4,4)) (a55 : ¬ far (5,5)) (a26 : ¬ far (2,6))
    (a60 : ¬ far (6,0))
    (f10 : far (1,0)) (f40 : far (4,0)) (f50 : far (5,0))
    (f21 : far (2,1)) (f24 : far (2,4)) (f25 : far (2,5))
    (hlateRow : ∀ b c : Fin 10, 7 ≤ b.val → c ≠ 0 → ¬ far (b, c))
    (hlateCol : ∀ b c : Fin 10, 7 ≤ c.val → b ≠ 2 → ¬ far (b, c)) :
    (∀ b : Fin 10, (b = 1 ∨ b = 4 ∨ b = 5) →
      (Finset.univ.filter (fun c : Fin 10 => (c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) ∧ c ≠ b ∧ far (b, c))).card = 2) := by
  have l07 (b : Fin 10) (hb : b ≠ 2) : ¬ far (b,7) := hlateCol b 7 (by decide) hb
  have l08 (b : Fin 10) (hb : b ≠ 2) : ¬ far (b,8) := hlateCol b 8 (by decide) hb
  have l09 (b : Fin 10) (hb : b ≠ 2) : ¬ far (b,9) := hlateCol b 9 (by decide) hb
  have l7 (c : Fin 10) (hc : c ≠ 0) : ¬ far (7,c) := hlateRow 7 c (by decide) hc
  have l8 (c : Fin 10) (hc : c ≠ 0) : ¬ far (8,c) := hlateRow 8 c (by decide) hc
  have l9 (c : Fin 10) (hc : c ≠ 0) : ¬ far (9,c) := hlateRow 9 c (by decide) hc
  simp only [card_fin10] at hr0 hr1 hr3 hr4 hr5 hr6 hc1 hc2 hc3 hc4 hc5 hc6
  simp only [a00, a11, a22, a23, a30, a44, a55, a26, a60, f10, f40, f50, f21, f24, f25, l07, l08, l09, l7, l8, l9, Fin.reduceEq, false_or, or_false, true_and, false_and, true_or, or_true, ite_false, ite_true, ne_eq, not_true_eq_false, not_false_eq_true, and_false, and_true, Prod.mk.injEq] at hr0 hr1 hr3 hr4 hr5 hr6 hc1 hc2 hc3 hc4 hc5 hc6
  simp only [ite_eq_ind] at hr0 hr1 hr3 hr4 hr5 hr6 hc1 hc2 hc3 hc4 hc5 hc6
  rintro x (rfl | rfl | rfl) <;> rw [card_fin10] <;> simp only [a00, a11, a22, a23, a30, a44, a55, a26, a60, f10, f40, f50, f21, f24, f25, l07, l08, l09, l7, l8, l9, Fin.reduceEq, false_or, or_false, true_and, false_and, true_or, or_true, ite_false, ite_true, ne_eq, not_true_eq_false, not_false_eq_true, and_false, and_true, Prod.mk.injEq] <;>
      simp only [ite_eq_ind] <;> linarith

private theorem s3_count_core2 (far : Fin 10 × Fin 10 → Prop) [DecidablePred far]
    (hr0 : (Finset.univ.filter fun c => far (0,c)).card = 3)
    (hr1 : (Finset.univ.filter fun c => far (1,c)).card = 3)
    (hr3 : (Finset.univ.filter fun c => far (3,c)).card = 3)
    (hr4 : (Finset.univ.filter fun c => far (4,c)).card = 3)
    (hr5 : (Finset.univ.filter fun c => far (5,c)).card = 3)
    (hr6 : (Finset.univ.filter fun c => far (6,c)).card = 3)
    (hc1 : (Finset.univ.filter fun b => far (b,1)).card = 3)
    (hc2 : (Finset.univ.filter fun b => far (b,2)).card = 3)
    (hc3 : (Finset.univ.filter fun b => far (b,3)).card = 3)
    (hc4 : (Finset.univ.filter fun b => far (b,4)).card = 3)
    (hc5 : (Finset.univ.filter fun b => far (b,5)).card = 3)
    (hc6 : (Finset.univ.filter fun b => far (b,6)).card = 3)
    (a00 : ¬ far (0,0)) (a11 : ¬ far (1,1)) (a22 : ¬ far (2,2)) (a23 : ¬ far (2,3))
    (a30 : ¬ far (3,0)) (a44 : ¬ far (4,4)) (a55 : ¬ far (5,5)) (a26 : ¬ far (2,6))
    (a60 : ¬ far (6,0))
    (f10 : far (1,0)) (f40 : far (4,0)) (f50 : far (5,0))
    (f21 : far (2,1)) (f24 : far (2,4)) (f25 : far (2,5))
    (hlateRow : ∀ b c : Fin 10, 7 ≤ b.val → c ≠ 0 → ¬ far (b, c))
    (hlateCol : ∀ b c : Fin 10, 7 ≤ c.val → b ≠ 2 → ¬ far (b, c)) :
    (∀ c : Fin 10, (c = 2 ∨ c = 3 ∨ c = 6) →
      (Finset.univ.filter (fun b : Fin 10 => (b = 0 ∨ b = 1 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6) ∧ far (b, c))).card = 3) := by
  have l07 (b : Fin 10) (hb : b ≠ 2) : ¬ far (b,7) := hlateCol b 7 (by decide) hb
  have l08 (b : Fin 10) (hb : b ≠ 2) : ¬ far (b,8) := hlateCol b 8 (by decide) hb
  have l09 (b : Fin 10) (hb : b ≠ 2) : ¬ far (b,9) := hlateCol b 9 (by decide) hb
  have l7 (c : Fin 10) (hc : c ≠ 0) : ¬ far (7,c) := hlateRow 7 c (by decide) hc
  have l8 (c : Fin 10) (hc : c ≠ 0) : ¬ far (8,c) := hlateRow 8 c (by decide) hc
  have l9 (c : Fin 10) (hc : c ≠ 0) : ¬ far (9,c) := hlateRow 9 c (by decide) hc
  simp only [card_fin10] at hr0 hr1 hr3 hr4 hr5 hr6 hc1 hc2 hc3 hc4 hc5 hc6
  simp only [a00, a11, a22, a23, a30, a44, a55, a26, a60, f10, f40, f50, f21, f24, f25, l07, l08, l09, l7, l8, l9, Fin.reduceEq, false_or, or_false, true_and, false_and, true_or, or_true, ite_false, ite_true, ne_eq, not_true_eq_false, not_false_eq_true, and_false, and_true, Prod.mk.injEq] at hr0 hr1 hr3 hr4 hr5 hr6 hc1 hc2 hc3 hc4 hc5 hc6
  simp only [ite_eq_ind] at hr0 hr1 hr3 hr4 hr5 hr6 hc1 hc2 hc3 hc4 hc5 hc6
  rintro x (rfl | rfl | rfl) <;> rw [card_fin10] <;> simp only [a00, a11, a22, a23, a30, a44, a55, a26, a60, f10, f40, f50, f21, f24, f25, l07, l08, l09, l7, l8, l9, Fin.reduceEq, false_or, or_false, true_and, false_and, true_or, or_true, ite_false, ite_true, ne_eq, not_true_eq_false, not_false_eq_true, and_false, and_true, Prod.mk.injEq] <;>
      simp only [ite_eq_ind] <;> linarith

private theorem s3_count_core3 (far : Fin 10 × Fin 10 → Prop) [DecidablePred far]
    (hr0 : (Finset.univ.filter fun c => far (0,c)).card = 3)
    (hr1 : (Finset.univ.filter fun c => far (1,c)).card = 3)
    (hr3 : (Finset.univ.filter fun c => far (3,c)).card = 3)
    (hr4 : (Finset.univ.filter fun c => far (4,c)).card = 3)
    (hr5 : (Finset.univ.filter fun c => far (5,c)).card = 3)
    (hr6 : (Finset.univ.filter fun c => far (6,c)).card = 3)
    (hc1 : (Finset.univ.filter fun b => far (b,1)).card = 3)
    (hc2 : (Finset.univ.filter fun b => far (b,2)).card = 3)
    (hc3 : (Finset.univ.filter fun b => far (b,3)).card = 3)
    (hc4 : (Finset.univ.filter fun b => far (b,4)).card = 3)
    (hc5 : (Finset.univ.filter fun b => far (b,5)).card = 3)
    (hc6 : (Finset.univ.filter fun b => far (b,6)).card = 3)
    (a00 : ¬ far (0,0)) (a11 : ¬ far (1,1)) (a22 : ¬ far (2,2)) (a23 : ¬ far (2,3))
    (a30 : ¬ far (3,0)) (a44 : ¬ far (4,4)) (a55 : ¬ far (5,5)) (a26 : ¬ far (2,6))
    (a60 : ¬ far (6,0))
    (f10 : far (1,0)) (f40 : far (4,0)) (f50 : far (5,0))
    (f21 : far (2,1)) (f24 : far (2,4)) (f25 : far (2,5))
    (hlateRow : ∀ b c : Fin 10, 7 ≤ b.val → c ≠ 0 → ¬ far (b, c))
    (hlateCol : ∀ b c : Fin 10, 7 ≤ c.val → b ≠ 2 → ¬ far (b, c)) :
    (∀ c : Fin 10, (c = 1 ∨ c = 4 ∨ c = 5) →
      (Finset.univ.filter (fun b : Fin 10 => (b = 0 ∨ b = 1 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6) ∧ b ≠ c ∧ far (b, c))).card = 2) := by
  have l07 (b : Fin 10) (hb : b ≠ 2) : ¬ far (b,7) := hlateCol b 7 (by decide) hb
  have l08 (b : Fin 10) (hb : b ≠ 2) : ¬ far (b,8) := hlateCol b 8 (by decide) hb
  have l09 (b : Fin 10) (hb : b ≠ 2) : ¬ far (b,9) := hlateCol b 9 (by decide) hb
  have l7 (c : Fin 10) (hc : c ≠ 0) : ¬ far (7,c) := hlateRow 7 c (by decide) hc
  have l8 (c : Fin 10) (hc : c ≠ 0) : ¬ far (8,c) := hlateRow 8 c (by decide) hc
  have l9 (c : Fin 10) (hc : c ≠ 0) : ¬ far (9,c) := hlateRow 9 c (by decide) hc
  simp only [card_fin10] at hr0 hr1 hr3 hr4 hr5 hr6 hc1 hc2 hc3 hc4 hc5 hc6
  simp only [a00, a11, a22, a23, a30, a44, a55, a26, a60, f10, f40, f50, f21, f24, f25, l07, l08, l09, l7, l8, l9, Fin.reduceEq, false_or, or_false, true_and, false_and, true_or, or_true, ite_false, ite_true, ne_eq, not_true_eq_false, not_false_eq_true, and_false, and_true, Prod.mk.injEq] at hr0 hr1 hr3 hr4 hr5 hr6 hc1 hc2 hc3 hc4 hc5 hc6
  simp only [ite_eq_ind] at hr0 hr1 hr3 hr4 hr5 hr6 hc1 hc2 hc3 hc4 hc5 hc6
  rintro x (rfl | rfl | rfl) <;> rw [card_fin10] <;> simp only [a00, a11, a22, a23, a30, a44, a55, a26, a60, f10, f40, f50, f21, f24, f25, l07, l08, l09, l7, l8, l9, Fin.reduceEq, false_or, or_false, true_and, false_and, true_or, or_true, ite_false, ite_true, ne_eq, not_true_eq_false, not_false_eq_true, and_false, and_true, Prod.mk.injEq] <;>
      simp only [ite_eq_ind] <;> linarith

private theorem s3_count_core4 (far : Fin 10 × Fin 10 → Prop) [DecidablePred far]
    (hr0 : (Finset.univ.filter fun c => far (0,c)).card = 3)
    (hr1 : (Finset.univ.filter fun c => far (1,c)).card = 3)
    (hr3 : (Finset.univ.filter fun c => far (3,c)).card = 3)
    (hr4 : (Finset.univ.filter fun c => far (4,c)).card = 3)
    (hr5 : (Finset.univ.filter fun c => far (5,c)).card = 3)
    (hr6 : (Finset.univ.filter fun c => far (6,c)).card = 3)
    (hc1 : (Finset.univ.filter fun b => far (b,1)).card = 3)
    (hc2 : (Finset.univ.filter fun b => far (b,2)).card = 3)
    (hc3 : (Finset.univ.filter fun b => far (b,3)).card = 3)
    (hc4 : (Finset.univ.filter fun b => far (b,4)).card = 3)
    (hc5 : (Finset.univ.filter fun b => far (b,5)).card = 3)
    (hc6 : (Finset.univ.filter fun b => far (b,6)).card = 3)
    (a00 : ¬ far (0,0)) (a11 : ¬ far (1,1)) (a22 : ¬ far (2,2)) (a23 : ¬ far (2,3))
    (a30 : ¬ far (3,0)) (a44 : ¬ far (4,4)) (a55 : ¬ far (5,5)) (a26 : ¬ far (2,6))
    (a60 : ¬ far (6,0))
    (f10 : far (1,0)) (f40 : far (4,0)) (f50 : far (5,0))
    (f21 : far (2,1)) (f24 : far (2,4)) (f25 : far (2,5))
    (hlateRow : ∀ b c : Fin 10, 7 ≤ b.val → c ≠ 0 → ¬ far (b, c))
    (hlateCol : ∀ b c : Fin 10, 7 ≤ c.val → b ≠ 2 → ¬ far (b, c)) :
    ((({(0,2),(0,3),(0,6),(3,2),(3,3),(3,6),(6,2),(6,3),(6,6)} : Finset (Fin 10 × Fin 10)).filter far).card =
        3 + (({(1,4),(1,5),(4,1),(4,5),(5,1),(5,4)} : Finset (Fin 10 × Fin 10)).filter far).card ∧
     (({(0,1),(0,4),(0,5),(3,1),(3,4),(3,5),(6,1),(6,4),(6,5)} : Finset (Fin 10 × Fin 10)).filter far).card +
        (({(1,4),(1,5),(4,1),(4,5),(5,1),(5,4)} : Finset (Fin 10 × Fin 10)).filter far).card = 6 ∧
     (({(1,2),(1,3),(1,6),(4,2),(4,3),(4,6),(5,2),(5,3),(5,6)} : Finset (Fin 10 × Fin 10)).filter far).card +
        (({(1,4),(1,5),(4,1),(4,5),(5,1),(5,4)} : Finset (Fin 10 × Fin 10)).filter far).card = 6) := by
  have l07 (b : Fin 10) (hb : b ≠ 2) : ¬ far (b,7) := hlateCol b 7 (by decide) hb
  have l08 (b : Fin 10) (hb : b ≠ 2) : ¬ far (b,8) := hlateCol b 8 (by decide) hb
  have l09 (b : Fin 10) (hb : b ≠ 2) : ¬ far (b,9) := hlateCol b 9 (by decide) hb
  have l7 (c : Fin 10) (hc : c ≠ 0) : ¬ far (7,c) := hlateRow 7 c (by decide) hc
  have l8 (c : Fin 10) (hc : c ≠ 0) : ¬ far (8,c) := hlateRow 8 c (by decide) hc
  have l9 (c : Fin 10) (hc : c ≠ 0) : ¬ far (9,c) := hlateRow 9 c (by decide) hc
  simp only [card_fin10] at hr0 hr1 hr3 hr4 hr5 hr6 hc1 hc2 hc3 hc4 hc5 hc6
  simp only [a00, a11, a22, a23, a30, a44, a55, a26, a60, f10, f40, f50, f21, f24, f25, l07, l08, l09, l7, l8, l9, Fin.reduceEq, false_or, or_false, true_and, false_and, true_or, or_true, ite_false, ite_true, ne_eq, not_true_eq_false, not_false_eq_true, and_false, and_true, Prod.mk.injEq] at hr0 hr1 hr3 hr4 hr5 hr6 hc1 hc2 hc3 hc4 hc5 hc6
  simp only [ite_eq_ind] at hr0 hr1 hr3 hr4 hr5 hr6 hc1 hc2 hc3 hc4 hc5 hc6
  simp only [Finset.card_filter, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, false_or, or_false, true_and, false_and, true_or, or_true, ite_false, ite_true, ne_eq, not_true_eq_false, not_false_eq_true, and_false, and_true, Prod.mk.injEq, Finset.sum_singleton, a00, a11, a22, a23, a30, a44, a55, a26, a60, f10, f40, f50, f21, f24, f25, l07, l08, l09, l7, l8, l9]
  simp only [ite_eq_ind]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

private theorem s3_count_core (far : Fin 10 × Fin 10 → Prop) [DecidablePred far]
    (hr0 : (Finset.univ.filter fun c => far (0,c)).card = 3)
    (hr1 : (Finset.univ.filter fun c => far (1,c)).card = 3)
    (hr3 : (Finset.univ.filter fun c => far (3,c)).card = 3)
    (hr4 : (Finset.univ.filter fun c => far (4,c)).card = 3)
    (hr5 : (Finset.univ.filter fun c => far (5,c)).card = 3)
    (hr6 : (Finset.univ.filter fun c => far (6,c)).card = 3)
    (hc1 : (Finset.univ.filter fun b => far (b,1)).card = 3)
    (hc2 : (Finset.univ.filter fun b => far (b,2)).card = 3)
    (hc3 : (Finset.univ.filter fun b => far (b,3)).card = 3)
    (hc4 : (Finset.univ.filter fun b => far (b,4)).card = 3)
    (hc5 : (Finset.univ.filter fun b => far (b,5)).card = 3)
    (hc6 : (Finset.univ.filter fun b => far (b,6)).card = 3)
    (a00 : ¬ far (0,0)) (a11 : ¬ far (1,1)) (a22 : ¬ far (2,2)) (a23 : ¬ far (2,3))
    (a30 : ¬ far (3,0)) (a44 : ¬ far (4,4)) (a55 : ¬ far (5,5)) (a26 : ¬ far (2,6))
    (a60 : ¬ far (6,0))
    (f10 : far (1,0)) (f40 : far (4,0)) (f50 : far (5,0))
    (f21 : far (2,1)) (f24 : far (2,4)) (f25 : far (2,5))
    (hlateRow : ∀ b c : Fin 10, 7 ≤ b.val → c ≠ 0 → ¬ far (b, c))
    (hlateCol : ∀ b c : Fin 10, 7 ≤ c.val → b ≠ 2 → ¬ far (b, c)) :
        (∀ b : Fin 10, (b = 0 ∨ b = 3 ∨ b = 6) →
      (Finset.univ.filter (fun c : Fin 10 => (c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) ∧ far (b, c))).card = 3) ∧
    (∀ b : Fin 10, (b = 1 ∨ b = 4 ∨ b = 5) →
      (Finset.univ.filter (fun c : Fin 10 => (c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) ∧ c ≠ b ∧ far (b, c))).card = 2) ∧
    (∀ c : Fin 10, (c = 2 ∨ c = 3 ∨ c = 6) →
      (Finset.univ.filter (fun b : Fin 10 => (b = 0 ∨ b = 1 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6) ∧ far (b, c))).card = 3) ∧
    (∀ c : Fin 10, (c = 1 ∨ c = 4 ∨ c = 5) →
      (Finset.univ.filter (fun b : Fin 10 => (b = 0 ∨ b = 1 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6) ∧ b ≠ c ∧ far (b, c))).card = 2) ∧
    ((({(0,2),(0,3),(0,6),(3,2),(3,3),(3,6),(6,2),(6,3),(6,6)} : Finset (Fin 10 × Fin 10)).filter far).card =
        3 + (({(1,4),(1,5),(4,1),(4,5),(5,1),(5,4)} : Finset (Fin 10 × Fin 10)).filter far).card ∧
     (({(0,1),(0,4),(0,5),(3,1),(3,4),(3,5),(6,1),(6,4),(6,5)} : Finset (Fin 10 × Fin 10)).filter far).card +
        (({(1,4),(1,5),(4,1),(4,5),(5,1),(5,4)} : Finset (Fin 10 × Fin 10)).filter far).card = 6 ∧
     (({(1,2),(1,3),(1,6),(4,2),(4,3),(4,6),(5,2),(5,3),(5,6)} : Finset (Fin 10 × Fin 10)).filter far).card +
        (({(1,4),(1,5),(4,1),(4,5),(5,1),(5,4)} : Finset (Fin 10 × Fin 10)).filter far).card = 6) :=
  ⟨s3_count_core0 far hr0 hr1 hr3 hr4 hr5 hr6 hc1 hc2 hc3 hc4 hc5 hc6 a00 a11 a22 a23 a30 a44 a55 a26 a60 f10 f40 f50 f21 f24 f25 hlateRow hlateCol, s3_count_core1 far hr0 hr1 hr3 hr4 hr5 hr6 hc1 hc2 hc3 hc4 hc5 hc6 a00 a11 a22 a23 a30 a44 a55 a26 a60 f10 f40 f50 f21 f24 f25 hlateRow hlateCol, s3_count_core2 far hr0 hr1 hr3 hr4 hr5 hr6 hc1 hc2 hc3 hc4 hc5 hc6 a00 a11 a22 a23 a30 a44 a55 a26 a60 f10 f40 f50 f21 f24 f25 hlateRow hlateCol, s3_count_core3 far hr0 hr1 hr3 hr4 hr5 hr6 hc1 hc2 hc3 hc4 hc5 hc6 a00 a11 a22 a23 a30 a44 a55 a26 a60 f10 f40 f50 f21 f24 f25 hlateRow hlateCol, s3_count_core4 far hr0 hr1 hr3 hr4 hr5 hr6 hc1 hc2 hc3 hc4 hc5 hc6 a00 a11 a22 a23 a30 a44 a55 a26 a60 f10 f40 f50 f21 f24 f25 hlateRow hlateCol⟩

private abbrev s3Small (L : Fin 3 → Fin 10 × Fin 10 → Fin 10) (p : Fin 10 × Fin 10) :=
  (L 0 p).val < 3 ∧ (L 1 p).val < 3 ∧ (L 2 p).val < 3

private abbrev s3Far (L : Fin 3 → Fin 10 × Fin 10 → Fin 10) (p : Fin 10 × Fin 10) :=
  3 ≤ (L 0 p).val ∧ 3 ≤ (L 1 p).val ∧ 3 ≤ (L 2 p).val

theorem Conjectures.MolsTen.S3TripleTripleForcedFarAndArms : (by
  classical
  let Label : Type := Fin 10
  let Axis : Type := Fin 3
  let Point : Type := Label × Label
  let Levels : Type := Axis → Point → Label
  let IsArray : Levels → Prop := fun L =>
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
  let HasBlock3 : Levels → Prop := fun L =>
    ∀ p : Point, ((((L 0 p).val < 3 ∧ (L 1 p).val < 3) → (L 2 p).val < 3) ∧
      (((L 0 p).val < 3 ∧ (L 2 p).val < 3) → (L 1 p).val < 3) ∧
      (((L 1 p).val < 3 ∧ (L 2 p).val < 3) → (L 0 p).val < 3))
  let Blk3 : Levels → Finset Point := fun L =>
    Finset.univ.filter (fun p : Point => (L 0 p).val < 3 ∧ (L 1 p).val < 3 ∧ (L 2 p).val < 3)
  let z3Val : Fin 9 → Axis → Label := fun x =>
    ![⟨x.val / 3, by omega⟩, ⟨x.val % 3, by omega⟩,
      ⟨((x.val / 3) + (x.val % 3)) % 3, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
  let s3Block66 : Fin 9 → Point := ![(0,0),(1,1),(2,2),(2,3),(3,0),(4,4),(5,5),(2,6),(6,0)]
  let IsFar : Levels → Point → Prop := fun L p =>
    3 ≤ (L 0 p).val ∧ 3 ≤ (L 1 p).val ∧ 3 ≤ (L 2 p).val
  let IsArm : Levels → Point → Prop := fun L p =>
    (L 0 p).val < 3 ∨ (L 1 p).val < 3 ∨ (L 2 p).val < 3
  let forcedFar66 : Finset Point :=
    {(2,0),(2,1),(2,4),(2,5),(2,7),(2,8),(2,9),(1,0),(4,0),(5,0),(7,0),(8,0),(9,0)}
  let DCells : Finset Point := {(1,4),(1,5),(4,1),(4,5),(5,1),(5,4)}
  let ACells : Finset Point := {(0,2),(0,3),(0,6),(3,2),(3,3),(3,6),(6,2),(6,3),(6,6)}
  let BCells : Finset Point := {(0,1),(0,4),(0,5),(3,1),(3,4),(3,5),(6,1),(6,4),(6,5)}
  let CCells : Finset Point := {(1,2),(1,3),(1,6),(4,2),(4,3),(4,6),(5,2),(5,3),(5,6)}
  exact (∀ L : Levels, IsArray L →
    (∀ x : Fin 9, ∀ a : Axis, L a (s3Block66 x) = z3Val x a) →
    HasBlock3 L ∧ Blk3 L = Finset.univ.image s3Block66 ∧ (Blk3 L).card = 9 ∧
    (∀ p : Point, p ∈ forcedFar66 → IsFar L p) ∧
    (∀ p : Point, ((7 ≤ p.1.val ∧ p.2 ≠ 0) ∨ (7 ≤ p.2.val ∧ p.1 ≠ 2)) → IsArm L p ∧ p ∉ Blk3 L) ∧
    (∀ b : Label, (b = 0 ∨ b = 3 ∨ b = 6) →
      (Finset.univ.filter (fun c : Label => (c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) ∧ IsFar L (b, c))).card = 3) ∧
    (∀ b : Label, (b = 1 ∨ b = 4 ∨ b = 5) →
      (Finset.univ.filter (fun c : Label => (c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) ∧ c ≠ b ∧ IsFar L (b, c))).card = 2) ∧
    (∀ c : Label, (c = 2 ∨ c = 3 ∨ c = 6) →
      (Finset.univ.filter (fun b : Label => (b = 0 ∨ b = 1 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6) ∧ IsFar L (b, c))).card = 3) ∧
    (∀ c : Label, (c = 1 ∨ c = 4 ∨ c = 5) →
      (Finset.univ.filter (fun b : Label => (b = 0 ∨ b = 1 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6) ∧ b ≠ c ∧ IsFar L (b, c))).card = 2) ∧
    ((ACells.filter (IsFar L)).card = 3 + (DCells.filter (IsFar L)).card ∧
     (BCells.filter (IsFar L)).card + (DCells.filter (IsFar L)).card = 6 ∧
     (CCells.filter (IsFar L)).card + (DCells.filter (IsFar L)).card = 6))) := by
  dsimp only
  intro L hArray hAnchor
  obtain ⟨hClosed, hBlock, hBlockCard⟩ :=
    s3_anchor_facts L (fun a e h => (hArray.2.2 a e h).1) hAnchor
  refine ⟨hClosed, hBlock, hBlockCard, ?_⟩
  let rowFar (b : Fin 10) := Finset.univ.filter (fun c : Fin 10 => s3Far L (b, c))
  let colFar (c : Fin 10) := Finset.univ.filter (fun b : Fin 10 => s3Far L (b, c))
  let anchors : Finset (Fin 10 × Fin 10) := Finset.univ.image s3Anchors
  let rowBlock (b : Fin 10) := Finset.univ.filter (fun c : Fin 10 => (b, c) ∈ anchors)
  let colBlock (c : Fin 10) := Finset.univ.filter (fun b : Fin 10 => (b, c) ∈ anchors)
  have blockIff (p : Fin 10 × Fin 10) : s3Small L p ↔ p ∈ anchors := by
    change _ ↔ p ∈ Finset.univ.image s3Anchors
    rw [← hBlock]
    simp [s3Small]
  have memRow (b c : Fin 10) : c ∈ rowFar b ↔ s3Far L (b,c) := by simp [rowFar]
  have memCol (b c : Fin 10) : b ∈ colFar c ↔ s3Far L (b,c) := by simp [colFar]
  have rowBij (b : Fin 10) (a : Fin 3) : Function.Bijective (fun c : Fin 10 => L a (b,c)) := by
    constructor
    · intro c d h
      have hp : (b,c) = (b,d) := (hArray.1 a).1 (Prod.ext rfl h)
      exact congrArg Prod.snd hp
    · intro v
      obtain ⟨⟨r,c⟩, hp⟩ := (hArray.1 a).2 (b,v)
      have hr : r = b := congrArg Prod.fst hp
      subst r
      exact ⟨c, congrArg Prod.snd hp⟩
  have colBij (c : Fin 10) (a : Fin 3) : Function.Bijective (fun b : Fin 10 => L a (b,c)) := by
    constructor
    · intro b d h
      have hp : (b,c) = (d,c) := (hArray.2.1 a).1 (Prod.ext rfl h)
      exact congrArg Prod.fst hp
    · intro v
      obtain ⟨⟨b,d⟩, hp⟩ := (hArray.2.1 a).2 (c,v)
      have hd : d = c := congrArg Prod.fst hp
      subst d
      exact ⟨b, congrArg Prod.snd hp⟩
  have rowDegree (b : Fin 10) : (rowFar b).card = 1 + 2 * (rowBlock b).card := by
    have hs : (Finset.univ.filter (fun c : Fin 10 => s3Small L (b,c))) = rowBlock b := by
      ext c
      simp only [rowBlock, Finset.mem_filter, blockIff]
    rw [← hs]
    exact farDegree _ _ _ (rowBij b 0) (rowBij b 1) (rowBij b 2) (fun c => hClosed (b,c))
  have colDegree (c : Fin 10) : (colFar c).card = 1 + 2 * (colBlock c).card := by
    have hs : (Finset.univ.filter (fun b : Fin 10 => s3Small L (b,c))) = colBlock c := by
      ext b
      simp only [colBlock, Finset.mem_filter, blockIff]
    rw [← hs]
    exact farDegree _ _ _ (colBij c 0) (colBij c 1) (colBij c 2) (fun b => hClosed (b,c))
  have rowAvoid (b : Fin 10) : rowFar b ⊆ Finset.univ \ rowBlock b := by
    intro c hc
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hb
    have hs := (blockIff (b,c)).mpr (Finset.mem_filter.mp hb).2
    exact (Nat.not_lt_of_ge ((memRow b c).mp hc).1) hs.1
  have colAvoid (c : Fin 10) : colFar c ⊆ Finset.univ \ colBlock c := by
    intro b hb
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hc
    have hs := (blockIff (b,c)).mpr (Finset.mem_filter.mp hc).2
    exact (Nat.not_lt_of_ge ((memCol b c).mp hb).1) hs.1
  have rowTwo : rowFar 2 = {0,1,4,5,7,8,9} := by
    calc
      rowFar 2 = Finset.univ \ rowBlock 2 :=
        Finset.eq_of_subset_of_card_le (rowAvoid 2) (by rw [rowDegree]; decide)
      _ = _ := by decide
  have colZero : colFar 0 = {1,2,4,5,7,8,9} := by
    calc
      colFar 0 = Finset.univ \ colBlock 0 :=
        Finset.eq_of_subset_of_card_le (colAvoid 0) (by rw [colDegree]; decide)
      _ = _ := by decide
  have highRowBlock : ∀ b : Fin 10, 7 ≤ b.val → rowBlock b = ∅ := by decide
  have highColBlock : ∀ c : Fin 10, 7 ≤ c.val → colBlock c = ∅ := by decide
  have highRowFar (b : Fin 10) (hb : 7 ≤ b.val) : rowFar b = {0} := by
    have hmem : ∀ b : Fin 10, 7 ≤ b.val → b ∈ ({1,2,4,5,7,8,9} : Finset (Fin 10)) := by
      decide
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro c hc
      obtain rfl := Finset.mem_singleton.mp hc
      apply (memRow b 0).mpr
      apply (memCol b 0).mp
      rw [colZero]
      exact hmem b hb
    · rw [rowDegree, highRowBlock b hb]
      decide
  have highColFar (c : Fin 10) (hc : 7 ≤ c.val) : colFar c = {2} := by
    have hmem : ∀ c : Fin 10, 7 ≤ c.val → c ∈ ({0,1,4,5,7,8,9} : Finset (Fin 10)) := by
      decide
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro b hb
      obtain rfl := Finset.mem_singleton.mp hb
      apply (memCol 2 c).mpr
      apply (memRow 2 c).mp
      rw [rowTwo]
      exact hmem c hc
    · rw [colDegree, highColBlock c hc]
      decide
  have awayHighRow (b c : Fin 10) (hb : 7 ≤ b.val) (hc : c ≠ 0) : ¬ s3Far L (b,c) := by
    intro h
    have hm := (memRow b c).mpr h
    rw [highRowFar b hb] at hm
    exact hc (Finset.mem_singleton.mp hm)
  have awayHighCol (b c : Fin 10) (hc : 7 ≤ c.val) (hb : b ≠ 2) : ¬ s3Far L (b,c) := by
    intro h
    have hm := (memCol b c).mpr h
    rw [highColFar c hc] at hm
    exact hb (Finset.mem_singleton.mp hm)
  have noHighRowAnchor (b c : Fin 10) (hb : 7 ≤ b.val) : (b,c) ∉ anchors := by
    intro h
    have hm : c ∈ rowBlock b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    simp [highRowBlock b hb] at hm
  have noHighColAnchor (b c : Fin 10) (hc : 7 ≤ c.val) : (b,c) ∉ anchors := by
    intro h
    have hm : b ∈ colBlock c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    simp [highColBlock c hc] at hm
  have inRowTwo (c : Fin 10) (hc : c ∈ ({0,1,4,5,7,8,9} : Finset (Fin 10))) : s3Far L (2,c) :=
    (memRow 2 c).mp (rowTwo.symm ▸ hc)
  have inColZero (b : Fin 10) (hb : b ∈ ({1,2,4,5,7,8,9} : Finset (Fin 10))) : s3Far L (b,0) :=
    (memCol b 0).mp (colZero.symm ▸ hb)
  have forced :
      ∀ p : Fin 10 × Fin 10, p ∈
        ({(2,0),(2,1),(2,4),(2,5),(2,7),(2,8),(2,9),(1,0),(4,0),(5,0),(7,0),(8,0),(9,0)} :
          Finset (Fin 10 × Fin 10)) → s3Far L p := by
    have cover : ∀ b c : Fin 10, (b,c) ∈
        ({(2,0),(2,1),(2,4),(2,5),(2,7),(2,8),(2,9),(1,0),(4,0),(5,0),(7,0),(8,0),(9,0)} :
          Finset (Fin 10 × Fin 10)) →
        (b = 2 ∧ c ∈ ({0,1,4,5,7,8,9} : Finset (Fin 10))) ∨
        (c = 0 ∧ b ∈ ({1,2,4,5,7,8,9} : Finset (Fin 10))) := by decide
    rintro ⟨b,c⟩ hp
    rcases cover b c hp with ⟨rfl, hh⟩ | ⟨rfl, hh⟩
    · exact inRowTwo c hh
    · exact inColZero b hh
  have notFarAnchor (p : Fin 10 × Fin 10) (hp : p ∈ anchors) : ¬ s3Far L p :=
    fun hf => (Nat.not_lt_of_ge hf.1) ((blockIff p).mpr hp).1
  refine ⟨forced, ?_, ?_⟩
  · rintro ⟨b,c⟩ (⟨hb,hc⟩ | ⟨hc,hb⟩)
    · have hn := awayHighRow b c hb hc
      change ¬ (_ ∧ _ ∧ _) at hn
      constructor
      · omega
      · rw [hBlock]
        exact noHighRowAnchor b c hb
    · have hn := awayHighCol b c hc hb
      change ¬ (_ ∧ _ ∧ _) at hn
      constructor
      · omega
      · rw [hBlock]
        exact noHighColAnchor b c hc
  · exact s3_count_core (s3Far L)
      (show (rowFar 0).card = 3 by rw [rowDegree]; decide)
      (show (rowFar 1).card = 3 by rw [rowDegree]; decide)
      (show (rowFar 3).card = 3 by rw [rowDegree]; decide)
      (show (rowFar 4).card = 3 by rw [rowDegree]; decide)
      (show (rowFar 5).card = 3 by rw [rowDegree]; decide)
      (show (rowFar 6).card = 3 by rw [rowDegree]; decide)
      (show (colFar 1).card = 3 by rw [colDegree]; decide)
      (show (colFar 2).card = 3 by rw [colDegree]; decide)
      (show (colFar 3).card = 3 by rw [colDegree]; decide)
      (show (colFar 4).card = 3 by rw [colDegree]; decide)
      (show (colFar 5).card = 3 by rw [colDegree]; decide)
      (show (colFar 6).card = 3 by rw [colDegree]; decide)
      (notFarAnchor (0,0) (by decide)) (notFarAnchor (1,1) (by decide))
      (notFarAnchor (2,2) (by decide)) (notFarAnchor (2,3) (by decide))
      (notFarAnchor (3,0) (by decide)) (notFarAnchor (4,4) (by decide))
      (notFarAnchor (5,5) (by decide)) (notFarAnchor (2,6) (by decide))
      (notFarAnchor (6,0) (by decide))
      (inColZero 1 (by decide)) (inColZero 4 (by decide)) (inColZero 5 (by decide))
      (inRowTwo 1 (by decide)) (inRowTwo 4 (by decide)) (inRowTwo 5 (by decide))
      awayHighRow awayHighCol
