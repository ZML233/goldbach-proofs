import Mathlib

private lemma factor_avg_le {α β : ℚ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ((1 - α) + (1 - β)) / 2 ≤ (1 - α / 2) * (1 - β / 2) := by
  have : (1 - α / 2) * (1 - β / 2) - ((1 - α) + (1 - β)) / 2 = α * β / 4 := by ring
  linarith [mul_nonneg hα hβ]

private lemma prod_step_pair {n t : ℕ} (htn : t ≠ 2 * n)
    (E : Finset ℕ) (hE : ∀ a ∈ E, 2 * a < t)
    (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (z : ℕ → ℚ) (hz0 : ∀ a, 0 ≤ z a) (hz1 : ∀ a, z a ≤ 1)
    (x : ℕ) (hx : x < n) :
    let y := 2 * n - x
    let G := fun (w : ℕ → ℚ) => ∏ a ∈ E, (1 - (1 - q) * w a * w (t - a))
    let zT := Function.update (Function.update z x 1) y 0
    let zF := Function.update (Function.update z x 0) y 1
    let zH := Function.update (Function.update z x (1 / 2)) y (1 / 2)
    (G zT + G zF) / 2 ≤ G zH := by
  classical
  intro y G zT zF zH
  have hxy : x ≠ y := by omega
  have hfactor_nonneg : ∀ a, 0 ≤ 1 - (1 - q) * z a * z (t - a) := by
    intro a
    have h1 : z a * z (t - a) ≤ 1 := by
      calc z a * z (t - a) ≤ 1 * 1 := mul_le_mul (hz1 a) (hz1 (t - a)) (hz0 _) zero_le_one
        _ = 1 := one_mul 1
    have h2 : (1 - q) * (z a * z (t - a)) ≤ (1 - q) * 1 :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  let hitX := E.filter (fun a => a = x ∨ t - a = x)
  let hitY := E.filter (fun a => a = y ∨ t - a = y)
  have hdisj_hit : Disjoint hitX hitY := by
    rw [Finset.disjoint_left]
    intro a haX haY
    have hX := (Finset.mem_filter.mp haX).2
    have hY := (Finset.mem_filter.mp haY).2
    have ha_lt := hE a (Finset.mem_filter.mp haX).1
    rcases hX with rfl | rfl <;> rcases hY with h | h <;> omega
  have hhitX_card : hitX.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    have ha_lt := hE a (Finset.mem_filter.mp ha).1
    have hb_lt := hE b (Finset.mem_filter.mp hb).1
    rcases (Finset.mem_filter.mp ha).2 with h1 | h1 <;> rcases (Finset.mem_filter.mp hb).2 with h2 | h2 <;> omega
  have hhitY_card : hitY.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    have ha_lt := hE a (Finset.mem_filter.mp ha).1
    have hb_lt := hE b (Finset.mem_filter.mp hb).1
    rcases (Finset.mem_filter.mp ha).2 with h1 | h1 <;> rcases (Finset.mem_filter.mp hb).2 with h2 | h2 <;> omega
  let E0 := E \ (hitX ∪ hitY)
  have hC_nn : 0 ≤ ∏ a ∈ E0, (1 - (1 - q) * z a * z (t - a)) :=
    Finset.prod_nonneg fun a _ => hfactor_nonneg a
  have hE0_eq : ∀ vx vy : ℚ,
      (∏ a ∈ E0, (1 - (1 - q) * (Function.update (Function.update z x vx) y vy) a *
        (Function.update (Function.update z x vx) y vy) (t - a))) =
      ∏ a ∈ E0, (1 - (1 - q) * z a * z (t - a)) := by
    intro vx vy
    refine Finset.prod_congr rfl fun a ha => ?_
    have hnot : a ∉ hitX ∪ hitY := (Finset.mem_sdiff.mp ha).2
    have haE : a ∈ E := (Finset.mem_sdiff.mp ha).1
    have hnotX : ¬ (a = x ∨ t - a = x) := fun h => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haE, h⟩))
    have hnotY : ¬ (a = y ∨ t - a = y) := fun h => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haE, h⟩))
    push Not at hnotX hnotY
    simp [Function.update, hnotX.1, hnotX.2, hnotY.1, hnotY.2]
  have hX_eq : ∃ α : ℚ, 0 ≤ α ∧ ∀ vx vy : ℚ,
      (∏ a ∈ hitX, (1 - (1 - q) * (Function.update (Function.update z x vx) y vy) a *
        (Function.update (Function.update z x vx) y vy) (t - a))) = 1 - α * vx := by
    by_cases hne : hitX.Nonempty
    · obtain ⟨a, ha⟩ := hne
      have hsing : hitX = {a} := by
        ext b; simp only [Finset.mem_singleton]
        exact ⟨fun hb => Finset.card_le_one.mp hhitX_card b hb a ha, fun h => h ▸ ha⟩
      have haE : a ∈ E := (Finset.mem_filter.mp ha).1
      have ha_lt := hE a haE
      have hnotY : a ∉ hitY := Finset.disjoint_left.mp hdisj_hit ha
      have hny : ¬ (a = y ∨ t - a = y) := fun h => hnotY (Finset.mem_filter.mpr ⟨haE, h⟩)
      push Not at hny
      rcases (Finset.mem_filter.mp ha).2 with h1 | h2
      · refine ⟨(1 - q) * z (t - a), mul_nonneg (by linarith) (hz0 _), fun vx vy => ?_⟩
        rw [hsing, Finset.prod_singleton, h1]
        have hsub : t - x ≠ x := by omega
        have hsuby : t - x ≠ y := by omega
        simp [Function.update, hsub, hsuby, hxy]
        ring
      · refine ⟨(1 - q) * z a, mul_nonneg (by linarith) (hz0 _), fun vx vy => ?_⟩
        rw [hsing, Finset.prod_singleton, h2]
        have hsub : a ≠ x := by omega
        simp [Function.update, hsub, hny.1, hxy]
    · refine ⟨0, le_rfl, fun _ _ => ?_⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  have hY_eq : ∃ β : ℚ, 0 ≤ β ∧ ∀ vx vy : ℚ,
      (∏ a ∈ hitY, (1 - (1 - q) * (Function.update (Function.update z x vx) y vy) a *
        (Function.update (Function.update z x vx) y vy) (t - a))) = 1 - β * vy := by
    by_cases hne : hitY.Nonempty
    · obtain ⟨a, ha⟩ := hne
      have hsing : hitY = {a} := by
        ext b; simp only [Finset.mem_singleton]
        exact ⟨fun hb => Finset.card_le_one.mp hhitY_card b hb a ha, fun h => h ▸ ha⟩
      have haE : a ∈ E := (Finset.mem_filter.mp ha).1
      have ha_lt := hE a haE
      have hnotX : a ∉ hitX := Finset.disjoint_right.mp hdisj_hit ha
      have hnx : ¬ (a = x ∨ t - a = x) := fun h => hnotX (Finset.mem_filter.mpr ⟨haE, h⟩)
      push Not at hnx
      rcases (Finset.mem_filter.mp ha).2 with h1 | h2
      · refine ⟨(1 - q) * z (t - a), mul_nonneg (by linarith) (hz0 _), fun vx vy => ?_⟩
        rw [hsing, Finset.prod_singleton, h1]
        have hsub : t - y ≠ y := by omega
        have hsubx : t - y ≠ x := by omega
        simp [Function.update, hsub, hsubx]
        ring
      · refine ⟨(1 - q) * z a, mul_nonneg (by linarith) (hz0 _), fun vx vy => ?_⟩
        rw [hsing, Finset.prod_singleton, h2]
        have hsub : a ≠ y := by omega
        simp [Function.update, hsub, hnx.1]
    · refine ⟨0, le_rfl, fun _ _ => ?_⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  obtain ⟨α, hα, hX⟩ := hX_eq
  obtain ⟨β, hβ, hY⟩ := hY_eq
  have hG : ∀ vx vy : ℚ, G (Function.update (Function.update z x vx) y vy) =
      (∏ a ∈ E0, (1 - (1 - q) * z a * z (t - a))) * (1 - α * vx) * (1 - β * vy) := by
    intro vx vy
    have hunion : E = E0 ∪ (hitX ∪ hitY) := by
      ext a
      simp only [E0, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro ha
        by_cases h : a ∈ hitX ∪ hitY
        · right; exact Finset.mem_union.mp h
        · left; exact ⟨ha, fun hor => h (Finset.mem_union.mpr hor)⟩
      · rintro (⟨ha, _⟩ | (h1 | h2))
        · exact ha
        · exact (Finset.mem_filter.mp h1).1
        · exact (Finset.mem_filter.mp h2).1
    dsimp only [G]
    rw [hunion, Finset.prod_union Finset.sdiff_disjoint, Finset.prod_union hdisj_hit,
      hE0_eq, hX, hY, mul_assoc]
  set C := ∏ a ∈ E0, (1 - (1 - q) * z a * z (t - a))
  dsimp only [zT, zF, zH]
  rw [hG 1 0, hG 0 1, hG (1 / 2) (1 / 2)]
  have havg := factor_avg_le hα hβ
  have hlhs : (C * (1 - α * 1) * (1 - β * 0) + C * (1 - α * 0) * (1 - β * 1)) / 2 =
      C * (((1 - α) + (1 - β)) / 2) := by ring
  have hrhs : C * (1 - α * (1 / 2)) * (1 - β * (1 / 2)) =
      C * ((1 - α / 2) * (1 - β / 2)) := by ring
  rw [hlhs, hrhs]
  exact mul_le_mul_of_nonneg_left havg hC_nn

private noncomputable def assignP (n : ℕ) (P : Finset ℕ) (z : ℕ → ℚ) (c : ℕ → Bool) (a : ℕ) : ℚ :=
  if a ∈ P then if c a then 1 else 0
  else if 2 * n - a ∈ P ∧ a ≤ 2 * n then if c (2 * n - a) then 0 else 1
  else z a

private noncomputable def halfP (n : ℕ) (P : Finset ℕ) (z : ℕ → ℚ) (a : ℕ) : ℚ :=
  if a ∈ P ∨ (2 * n - a ∈ P ∧ a ≤ 2 * n) then (1 / 2 : ℚ) else z a

private lemma avg_le_half_assign {n t : ℕ} (htn : t ≠ 2 * n)
    (E : Finset ℕ) (hE : ∀ a ∈ E, 2 * a < t)
    (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P : Finset ℕ) (hP : ∀ x ∈ P, x < n)
    (z : ℕ → ℚ) (hz0 : ∀ a, 0 ≤ z a) (hz1 : ∀ a, z a ≤ 1) :
    let G := fun (w : ℕ → ℚ) => ∏ a ∈ E, (1 - (1 - q) * w a * w (t - a))
    (∑ c : P → Bool, G (assignP n P z (fun a => if h : a ∈ P then c ⟨a, h⟩ else false))) /
      (2 : ℚ) ^ P.card ≤ G (halfP n P z) := by
  classical
  induction P using Finset.induction_on generalizing z with
  | empty =>
    intro G
    have h1 : assignP n ∅ z (fun _ => false) = z := by ext a; simp [assignP]
    have h2 : halfP n ∅ z = z := by ext a; simp [halfP]
    simp [h1, h2]
  | insert x Q hxQ ih =>
    intro G
    have hxn : x < n := hP x (Finset.mem_insert_self x Q)
    have hQ : ∀ a ∈ Q, a < n := fun a ha => hP a (Finset.mem_insert_of_mem ha)
    let eBool : (↥(insert x Q) → Bool) ≃ Bool × (Q → Bool) :=
      { toFun := fun c => (c ⟨x, Finset.mem_insert_self x Q⟩, fun a => c ⟨a.1, Finset.mem_insert_of_mem a.2⟩)
        invFun := fun ⟨b, c'⟩ a =>
          if h : a.1 = x then b
          else c' ⟨a.1, (Finset.mem_insert.mp a.2).resolve_left h⟩
        left_inv := fun c => by
          ext ⟨a, ha⟩; dsimp only; split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun ⟨b, c'⟩ => by
          apply Prod.ext
          · simp
          · ext ⟨a, ha⟩; have hne : a ≠ x := fun h => hxQ (h ▸ ha); simp [hne] }
    let liftIns := fun (c : ↥(insert x Q) → Bool) (a : ℕ) =>
      if h : a ∈ insert x Q then c ⟨a, h⟩ else false
    let liftQ := fun (c' : Q → Bool) (a : ℕ) =>
      if h : a ∈ Q then c' ⟨a, h⟩ else false
    have hsum_split : (∑ c : ↥(insert x Q) → Bool, G (assignP n (insert x Q) z (liftIns c))) =
        ∑ c' : Q → Bool,
          (G (assignP n (insert x Q) z (liftIns (eBool.symm (true, c')))) +
           G (assignP n (insert x Q) z (liftIns (eBool.symm (false, c'))))) := by
      have heq := Fintype.sum_equiv eBool
        (fun c => G (assignP n (insert x Q) z (liftIns c)))
        (fun p => G (assignP n (insert x Q) z (liftIns (eBool.symm p))))
        (fun c => by simp)
      rw [heq, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool]
      rw [← Finset.sum_add_distrib]
    have hstep_c : ∀ (c' : Q → Bool) (b : Bool),
        assignP n (insert x Q) z (liftIns (eBool.symm (b, c'))) =
        Function.update
          (Function.update (assignP n Q z (liftQ c')) x (if b then 1 else 0))
          (2 * n - x) (if b then 0 else 1) := by
      intro c' b
      ext a
      dsimp only [assignP, Function.update]
      by_cases hay : a = 2 * n - x
      · subst hay
        have hx_not_y : 2 * n - x ∉ insert x Q := by
          intro h
          rcases Finset.mem_insert.mp h with heq | hQ'
          · omega
          · have := hQ _ hQ'; omega
        have hsub : 2 * n - (2 * n - x) = x := by omega
        have hy_le : 2 * n - x ≤ 2 * n := by omega
        simp [hx_not_y, hsub, hy_le, liftIns, eBool]
      · by_cases hax : a = x
        · subst hax
          simp [hay, liftIns, eBool]
        · have hmem_iff : a ∈ insert x Q ↔ a ∈ Q := by simp [hax]
          have hsub_iff : (2 * n - a ∈ insert x Q ∧ a ≤ 2 * n) ↔ (2 * n - a ∈ Q ∧ a ≤ 2 * n) := by
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨(Finset.mem_insert.mp h1).resolve_left ?_, h2⟩
              intro heq; apply hay; omega
            · rintro ⟨h1, h2⟩; exact ⟨Finset.mem_insert_of_mem h1, h2⟩
          simp only [hay, hax, hmem_iff, hsub_iff]
          by_cases haQ : a ∈ Q
          · simp [haQ, liftIns, liftQ, eBool, hax]
          · simp only [haQ, ↓reduceIte]
            by_cases hsubQ : 2 * n - a ∈ Q ∧ a ≤ 2 * n
            · have hne_sub : 2 * n - a ≠ x := by
                intro heq; apply hxQ; rw [← heq]; exact hsubQ.1
              simp [hsubQ, liftIns, liftQ, eBool, hne_sub]
            · simp [hsubQ]
    let z' := Function.update (Function.update z x (1 / 2)) (2 * n - x) (1 / 2)
    have hz'0 : ∀ a, 0 ≤ z' a := by
      intro a; dsimp only [z', Function.update]
      by_cases h1 : a = 2 * n - x
      · simp [h1]
      · by_cases h2 : a = x
        · simp [h2]
        · simp [h1, h2]; exact hz0 a
    have hz'1 : ∀ a, z' a ≤ 1 := by
      intro a; dsimp only [z', Function.update]
      by_cases h1 : a = 2 * n - x
      · simp [h1]; norm_num
      · by_cases h2 : a = x
        · simp [h2]; norm_num
        · simp [h1, h2]; exact hz1 a
    have hupd_eq : ∀ c' : Q → Bool,
        Function.update (Function.update (assignP n Q z (liftQ c')) x (1 / 2)) (2 * n - x) (1 / 2) =
        assignP n Q z' (liftQ c') := by
      intro c'
      ext a
      dsimp only [Function.update, assignP, z']
      by_cases hay : a = 2 * n - x
      · have h1 : a ∉ Q := by intro h; have := hQ _ h; omega
        have h2 : ¬ (2 * n - a ∈ Q ∧ a ≤ 2 * n) := by
          rintro ⟨h, _⟩; exact hxQ (by rwa [show 2 * n - a = x by omega] at h)
        rw [dite_eq_left hay, ite_eq_right h1, ite_eq_right h2, dite_eq_left hay]
      · by_cases hax : a = x
        · have h2 : ¬ (2 * n - a ∈ Q ∧ a ≤ 2 * n) := by
            rintro ⟨h, _⟩; have := hQ _ h; omega
          have ha_notQ : a ∉ Q := hax ▸ hxQ
          rw [dite_eq_right hay, dite_eq_left hax, ite_eq_right ha_notQ, ite_eq_right h2, dite_eq_right hay, dite_eq_left hax]
        · rw [dite_eq_right hay, dite_eq_right hax]
          by_cases haQ : a ∈ Q
          · simp [haQ]
          · simp only [haQ, ↓reduceIte]
            by_cases hsubQ : 2 * n - a ∈ Q ∧ a ≤ 2 * n
            · simp [hsubQ]
            · simp [hsubQ, hay, hax]
    have havg_step : ∀ c' : Q → Bool,
        (G (assignP n (insert x Q) z (liftIns (eBool.symm (true, c')))) +
         G (assignP n (insert x Q) z (liftIns (eBool.symm (false, c'))))) / 2 ≤
        G (assignP n Q z' (liftQ c')) := by
      intro c'
      have hQ0 : ∀ a, 0 ≤ assignP n Q z (liftQ c') a := by
        intro a; dsimp only [assignP]; split_ifs <;> linarith [hz0 a]
      have hQ1 : ∀ a, assignP n Q z (liftQ c') a ≤ 1 := by
        intro a; dsimp only [assignP]; split_ifs <;> linarith [hz1 a]
      rw [hstep_c c' true, hstep_c c' false, ← hupd_eq c']
      exact prod_step_pair htn E hE q hq0 hq1 (assignP n Q z (liftQ c')) hQ0 hQ1 x hxn
    have hhalf_eq : halfP n Q z' = halfP n (insert x Q) z := by
      ext a
      dsimp only [halfP, z', Function.update]
      by_cases hQ_or : a ∈ Q ∨ (2 * n - a ∈ Q ∧ a ≤ 2 * n)
      · have hins_or : a ∈ insert x Q ∨ (2 * n - a ∈ insert x Q ∧ a ≤ 2 * n) := by
          rcases hQ_or with h | ⟨h1, h2⟩
          · left; exact Finset.mem_insert_of_mem h
          · right; exact ⟨Finset.mem_insert_of_mem h1, h2⟩
        rw [ite_eq_left hQ_or, ite_eq_left hins_or]
      · have hins_iff : (a ∈ insert x Q ∨ (2 * n - a ∈ insert x Q ∧ a ≤ 2 * n)) ↔
            (a = x ∨ a = 2 * n - x) := by
          constructor
          · rintro (h | ⟨h1, h2⟩)
            · rcases Finset.mem_insert.mp h with heq | hQ'
              · left; exact heq
              · exact absurd (Or.inl hQ') hQ_or
            · rcases Finset.mem_insert.mp h1 with heq | hQ'
              · right; omega
              · exact absurd (Or.inr ⟨hQ', h2⟩) hQ_or
          · rintro (hax | hay)
            · left; exact hax ▸ Finset.mem_insert_self x Q
            · right; exact ⟨by rw [hay, show 2 * n - (2 * n - x) = x by omega]; exact Finset.mem_insert_self x Q, by omega⟩
        rw [ite_eq_right hQ_or]
        by_cases hay : a = 2 * n - x
        · rw [dite_eq_left hay, ite_eq_left (hins_iff.mpr (Or.inr hay))]; simp
        · by_cases hax : a = x
          · rw [dite_eq_right hay, dite_eq_left hax, ite_eq_left (hins_iff.mpr (Or.inl hax))]; simp
          · rw [dite_eq_right hay, dite_eq_right hax, ite_eq_right (by rw [hins_iff]; push Not; exact ⟨hax, hay⟩)]
    calc (∑ c : ↥(insert x Q) → Bool, G (assignP n (insert x Q) z (liftIns c))) /
            (2 : ℚ) ^ (insert x Q).card
        = (∑ c' : Q → Bool,
            (G (assignP n (insert x Q) z (liftIns (eBool.symm (true, c')))) +
             G (assignP n (insert x Q) z (liftIns (eBool.symm (false, c'))))) / 2) /
            (2 : ℚ) ^ Q.card := by
          rw [hsum_split, Finset.card_insert_of_notMem hxQ, pow_succ, ← Finset.sum_div]
          ring
      _ ≤ (∑ c' : Q → Bool, G (assignP n Q z' (liftQ c'))) / (2 : ℚ) ^ Q.card :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun c' _ => havg_step c') (by positivity)
      _ ≤ G (halfP n Q z') := ih hQ z' hz'0 hz'1
      _ = G (halfP n (insert x Q) z) := by rw [hhalf_eq]

theorem Conjectures.Goldbach.Hpz71mHole : (by
  classical
  exact
    ∀ (n : ℕ) (A T : Finset ℕ) (k : ℕ → ℕ) (q : ℕ → ℚ),
      n ∉ A → (∀ a ∈ A, a ≤ 2*n) → 2*n ∉ T →
      (∀ t ∈ T, 0 < k t ∧ 0 < q t ∧ q t < 1) →
      let R := fun (S : Finset ℕ) (t : ℕ) => (S.filter fun a => 2*a < t ∧ t-a ∈ S).card
      (∑ t ∈ T, ((3+q t)/4)^(R A t) / (q t)^(k t-1)) < 1 →
      ∃ S ⊆ A, A.card ≤ 2*S.card ∧ (∀ a ∈ S, ∀ b ∈ S, a+b ≠ 2*n) ∧
        ∀ t ∈ T, k t ≤ R S t) := by
  classical
  intro n A T k q hnA hAbound h2nT hkT R hbudget
  let P := A.filter (fun x => x < n ∧ 2 * n - x ∈ A)
  have hP_lt : ∀ x ∈ P, x < n := fun x hx => (Finset.mem_filter.mp hx).2.1
  let z0 : ℕ → ℚ := fun a => if a ∈ A then 1 else 0
  let lift : (P → Bool) → ℕ → Bool := fun c a => if h : a ∈ P then c ⟨a, h⟩ else false
  let wOf : (P → Bool) → ℕ → ℚ := fun c => assignP n P z0 (lift c)
  let S_of : (P → Bool) → Finset ℕ := fun c => A.filter (fun a => wOf c a = 1)
  have hw_bit : ∀ c a, wOf c a = 0 ∨ wOf c a = 1 := by
    intro c a; dsimp only [wOf, assignP, z0]; split_ifs <;> simp
  have hmem_S : ∀ c a, a ∈ S_of c ↔ wOf c a = 1 := by
    intro c a
    constructor
    · intro h; exact (Finset.mem_filter.mp h).2
    · intro h
      refine Finset.mem_filter.mpr ⟨?_, h⟩
      dsimp only [wOf, assignP, z0] at h
      split_ifs at h with h1 h2 h3 h4 h5
      · exact (Finset.mem_filter.mp h1).1
      · norm_num at h
      · norm_num at h
      · have hsubP : 2 * n - a ∈ P := h3.1
        have hle : a ≤ 2 * n := h3.2
        have href : 2 * n - (2 * n - a) ∈ A := (Finset.mem_filter.mp hsubP).2.2
        rwa [show 2 * n - (2 * n - a) = a by omega] at href
      · assumption
      · norm_num at h
  have hS_half : ∀ c, A.card ≤ 2 * (S_of c).card := by
    intro c
    have hdrop_inj : (A \ S_of c).card ≤ (S_of c).card := by
      refine Finset.card_le_card_of_injOn (fun a => 2 * n - a) ?_ ?_
      · intro a ha
        have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
        have ha_not : a ∉ S_of c := (Finset.mem_sdiff.mp ha).2
        have hw0 : wOf c a = 0 :=
          (hw_bit c a).resolve_right (fun h1 => ha_not ((hmem_S c a).mpr h1))
        have ha_b : a ≤ 2 * n := hAbound a haA
        show 2 * n - a ∈ S_of c
        rw [hmem_S]
        dsimp only [wOf, assignP, z0] at hw0 ⊢
        by_cases haP : a ∈ P
        · simp only [haP, ↓reduceIte] at hw0
          have hcfalse : lift c a = false := by cases h : lift c a <;> simp_all
          have hnotP : 2 * n - a ∉ P := fun h => by have := hP_lt _ haP; have := hP_lt _ h; omega
          have hsub : 2 * n - (2 * n - a) = a := by omega
          simp [hnotP, hsub, haP, hcfalse]
        · simp only [haP, ↓reduceIte] at hw0
          by_cases hsubP : 2 * n - a ∈ P ∧ a ≤ 2 * n
          · simp only [hsubP, ↓reduceIte] at hw0
            have hctrue : lift c (2 * n - a) = true := by
              cases h : lift c (2 * n - a) <;> simp_all
            simp [hsubP.1, hctrue]
          · simp [hsubP, haA] at hw0
      · intro a ha b hb heq
        dsimp only at heq
        have ha_b := hAbound a (Finset.mem_sdiff.mp ha).1
        have hb_b := hAbound b (Finset.mem_sdiff.mp hb).1
        omega
    have hsplit : (A \ S_of c).card + (S_of c).card = A.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A)
    omega
  have hS_free : ∀ c, ∀ a ∈ S_of c, ∀ b ∈ S_of c, a + b ≠ 2 * n := by
    intro c a ha b hb hsum
    have haA : a ∈ A := (Finset.mem_filter.mp ha).1
    have hbA : b ∈ A := (Finset.mem_filter.mp hb).1
    have ha1 : wOf c a = 1 := (Finset.mem_filter.mp ha).2
    have hb1 : wOf c b = 1 := (Finset.mem_filter.mp hb).2
    have ha_ne_n : a ≠ n := fun h => hnA (h ▸ haA)
    rcases lt_or_gt_of_ne ha_ne_n with hlt | hgt
    · have haP : a ∈ P := Finset.mem_filter.mpr ⟨haA, hlt, by convert hbA using 1; omega⟩
      have hctrue : lift c a = true := by
        dsimp only [wOf, assignP] at ha1; simp only [haP, ↓reduceIte] at ha1
        cases h : lift c a <;> simp_all
      have hb_notP : b ∉ P := fun h => by have := hP_lt _ h; omega
      have hb_sub : 2 * n - b = a := by omega
      have hb_le : b ≤ 2 * n := hAbound b hbA
      dsimp only [wOf, assignP] at hb1
      simp [hb_notP, hb_sub, hb_le, haP, hctrue] at hb1
    · have hbP : b ∈ P := Finset.mem_filter.mpr ⟨hbA, by omega, by convert haA using 1; omega⟩
      have hctrue : lift c b = true := by
        dsimp only [wOf, assignP] at hb1; simp only [hbP, ↓reduceIte] at hb1
        cases h : lift c b <;> simp_all
      have ha_notP : a ∉ P := fun h => by have := hP_lt _ h; omega
      have ha_sub : 2 * n - a = b := by omega
      have ha_le : a ≤ 2 * n := hAbound a haA
      dsimp only [wOf, assignP] at ha1
      simp [ha_notP, ha_sub, ha_le, hbP, hctrue] at ha1
  have hbad_bound : ∀ t ∈ T,
      (((Finset.univ : Finset (P → Bool)).filter (fun c => R (S_of c) t < k t)).card : ℚ) /
        (2 : ℚ) ^ P.card ≤
      ((3 + q t) / 4) ^ (R A t) / (q t) ^ (k t - 1) := by
    intro t ht
    obtain ⟨_, hqpos, hqlt⟩ := hkT t ht
    have htn : t ≠ 2 * n := fun h => h2nT (h ▸ ht)
    let E := A.filter (fun a => 2 * a < t ∧ t - a ∈ A)
    have hE_lt : ∀ a ∈ E, 2 * a < t := fun a ha => (Finset.mem_filter.mp ha).2.1
    have hprod_eq : ∀ c : P → Bool,
        (∏ a ∈ E, (1 - (1 - q t) * wOf c a * wOf c (t - a))) = (q t) ^ (R (S_of c) t) := by
      intro c
      have hsub : (S_of c).filter (fun a => 2 * a < t ∧ t - a ∈ S_of c) =
          E.filter (fun a => wOf c a = 1 ∧ wOf c (t - a) = 1) := by
        ext a
        simp only [E, Finset.mem_filter, hmem_S]
        constructor
        · rintro ⟨ha1, hlt, hb1⟩
          exact ⟨⟨(Finset.mem_filter.mp ((hmem_S c a).mpr ha1)).1, hlt,
            (Finset.mem_filter.mp ((hmem_S c (t - a)).mpr hb1)).1⟩, ha1, hb1⟩
        · rintro ⟨⟨_, hlt, _⟩, ha1, hb1⟩
          exact ⟨ha1, hlt, hb1⟩
      have hterm : ∀ a ∈ E, 1 - (1 - q t) * wOf c a * wOf c (t - a) =
          if wOf c a = 1 ∧ wOf c (t - a) = 1 then q t else 1 := by
        intro a _
        rcases hw_bit c a with ha | ha <;> rcases hw_bit c (t - a) with hb | hb <;>
          simp [ha, hb]
      rw [Finset.prod_congr rfl hterm, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const]
      congr 1
      dsimp only [R]
      rw [hsub]
    have havg := avg_le_half_assign htn E hE_lt (q t) (le_of_lt hqpos) (le_of_lt hqlt)
      P hP_lt z0 (fun a => by dsimp only [z0]; split_ifs <;> norm_num)
      (fun a => by dsimp only [z0]; split_ifs <;> norm_num)
    have hE_prod_nn : ∀ a ∈ E, 0 ≤ 1 - (1 - q t) * halfP n P z0 a * halfP n P z0 (t - a) := by
      intro a _
      have h1 : halfP n P z0 a ≤ 1 := by dsimp only [halfP, z0]; split_ifs <;> norm_num
      have h2 : halfP n P z0 (t - a) ≤ 1 := by dsimp only [halfP, z0]; split_ifs <;> norm_num
      have h1p : 0 ≤ halfP n P z0 a := by dsimp only [halfP, z0]; split_ifs <;> norm_num
      have h2p : 0 ≤ halfP n P z0 (t - a) := by dsimp only [halfP, z0]; split_ifs <;> norm_num
      have hm : halfP n P z0 a * halfP n P z0 (t - a) ≤ 1 := by
        calc halfP n P z0 a * halfP n P z0 (t - a) ≤ 1 * 1 := mul_le_mul h1 h2 h2p zero_le_one
          _ = 1 := one_mul 1
      have hm2 : (1 - q t) * (halfP n P z0 a * halfP n P z0 (t - a)) ≤ (1 - q t) * 1 :=
        mul_le_mul_of_nonneg_left hm (by linarith)
      linarith
    have hG_half : (∏ a ∈ E, (1 - (1 - q t) * halfP n P z0 a * halfP n P z0 (t - a))) ≤
        ((3 + q t) / 4) ^ (R A t) := by
      have hEcard : E.card = R A t := rfl
      rw [← hEcard, ← Finset.prod_const]
      have hstep : ∀ a ∈ E, 1 - (1 - q t) * halfP n P z0 a * halfP n P z0 (t - a) ≤ (3 + q t) / 4 := by
        intro a ha
        have haA : a ∈ A := (Finset.mem_filter.mp ha).1
        have hbA : t - a ∈ A := (Finset.mem_filter.mp ha).2.2
        have h1 : (1 / 2 : ℚ) ≤ halfP n P z0 a := by dsimp only [halfP, z0]; split_ifs <;> simp_all <;> norm_num
        have h2 : (1 / 2 : ℚ) ≤ halfP n P z0 (t - a) := by dsimp only [halfP, z0]; split_ifs <;> simp_all <;> norm_num
        have hm : (1 / 4 : ℚ) ≤ halfP n P z0 a * halfP n P z0 (t - a) := by
          calc (1 / 4 : ℚ) = (1 / 2) * (1 / 2) := by norm_num
            _ ≤ halfP n P z0 a * halfP n P z0 (t - a) := mul_le_mul h1 h2 (by norm_num) (by linarith)
        have hm2 : (1 - q t) * (1 / 4) ≤ (1 - q t) * (halfP n P z0 a * halfP n P z0 (t - a)) :=
          mul_le_mul_of_nonneg_left hm (by linarith)
        linarith
      have hprod_ind : ∀ s : Finset ℕ, s ⊆ E →
          (∏ a ∈ s, (1 - (1 - q t) * halfP n P z0 a * halfP n P z0 (t - a))) ≤
          ∏ _a ∈ s, ((3 + q t) / 4) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s' has' ihs =>
          intro hsub
          rw [Finset.prod_insert has', Finset.prod_insert has']
          have haE : a ∈ E := hsub (Finset.mem_insert_self a s')
          exact mul_le_mul (hstep a haE) (ihs (fun b hb => hsub (Finset.mem_insert_of_mem hb)))
            (Finset.prod_nonneg fun b hb => hE_prod_nn b (hsub (Finset.mem_insert_of_mem hb)))
            (by linarith)
      exact hprod_ind E (Finset.Subset.refl E)
    have hmarkov : (((Finset.univ : Finset (P → Bool)).filter (fun c => R (S_of c) t < k t)).card : ℚ) *
        (q t) ^ (k t - 1) ≤ ∑ c : P → Bool, (q t) ^ (R (S_of c) t) := by
      have h1 : (((Finset.univ : Finset (P → Bool)).filter (fun c => R (S_of c) t < k t)).card : ℚ) *
          (q t) ^ (k t - 1) =
          ∑ _c ∈ Finset.univ.filter (fun c => R (S_of c) t < k t), (q t) ^ (k t - 1) := by simp
      rw [h1]
      calc ∑ _c ∈ Finset.univ.filter (fun c => R (S_of c) t < k t), (q t) ^ (k t - 1)
          ≤ ∑ c ∈ Finset.univ.filter (fun c => R (S_of c) t < k t), (q t) ^ (R (S_of c) t) := by
            refine Finset.sum_le_sum fun c hc => ?_
            have hle : R (S_of c) t ≤ k t - 1 := by
              have := (Finset.mem_filter.mp hc).2; omega
            exact pow_le_pow_of_le_one (le_of_lt hqpos) (le_of_lt hqlt) hle
        _ ≤ ∑ c : P → Bool, (q t) ^ (R (S_of c) t) :=
            Finset.sum_le_univ_sum_of_nonneg (fun c => pow_nonneg (le_of_lt hqpos) _)
    have hqpow_pos : 0 < (q t) ^ (k t - 1) := pow_pos hqpos _
    have hpow2_pos : 0 < (2 : ℚ) ^ P.card := by positivity
    have hsum_eq : (∑ c : P → Bool, (q t) ^ (R (S_of c) t)) / (2 : ℚ) ^ P.card ≤ ((3 + q t) / 4) ^ (R A t) := by
      have heq : (∑ c : P → Bool, (q t) ^ (R (S_of c) t)) =
          ∑ c : P → Bool, ∏ a ∈ E, (1 - (1 - q t) * wOf c a * wOf c (t - a)) :=
        Finset.sum_congr rfl fun c _ => (hprod_eq c).symm
      rw [heq]
      exact havg.trans hG_half
    rw [le_div_iff₀ hqpow_pos]
    calc (((Finset.univ : Finset (P → Bool)).filter (fun c => R (S_of c) t < k t)).card : ℚ) /
            (2 : ℚ) ^ P.card * (q t) ^ (k t - 1)
        = ((((Finset.univ : Finset (P → Bool)).filter (fun c => R (S_of c) t < k t)).card : ℚ) *
            (q t) ^ (k t - 1)) / (2 : ℚ) ^ P.card := by ring
      _ ≤ (∑ c : P → Bool, (q t) ^ (R (S_of c) t)) / (2 : ℚ) ^ P.card :=
          div_le_div_of_nonneg_right hmarkov (le_of_lt hpow2_pos)
      _ ≤ ((3 + q t) / 4) ^ (R A t) := hsum_eq
  let bad := (Finset.univ : Finset (P → Bool)).filter (fun c => ∃ t ∈ T, R (S_of c) t < k t)
  have hbad_lt : (bad.card : ℚ) < (2 : ℚ) ^ P.card := by
    have hunion : bad ⊆ T.biUnion (fun t => Finset.univ.filter (fun c => R (S_of c) t < k t)) := by
      intro c hc
      obtain ⟨t, ht, hlt⟩ := (Finset.mem_filter.mp hc).2
      exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
    have hcard_le : (bad.card : ℚ) ≤
        ∑ t ∈ T, (((Finset.univ : Finset (P → Bool)).filter (fun c => R (S_of c) t < k t)).card : ℚ) := by
      exact_mod_cast (Finset.card_le_card hunion).trans Finset.card_biUnion_le
    have hpow2_pos : 0 < (2 : ℚ) ^ P.card := by positivity
    have hdiv_lt : (bad.card : ℚ) / (2 : ℚ) ^ P.card < 1 := by
      calc (bad.card : ℚ) / (2 : ℚ) ^ P.card
          ≤ (∑ t ∈ T, (((Finset.univ : Finset (P → Bool)).filter (fun c => R (S_of c) t < k t)).card : ℚ)) /
              (2 : ℚ) ^ P.card := div_le_div_of_nonneg_right hcard_le (le_of_lt hpow2_pos)
        _ = ∑ t ∈ T, (((Finset.univ : Finset (P → Bool)).filter (fun c => R (S_of c) t < k t)).card : ℚ) /
              (2 : ℚ) ^ P.card := Finset.sum_div _ _ _
        _ ≤ ∑ t ∈ T, ((3 + q t) / 4) ^ (R A t) / (q t) ^ (k t - 1) :=
            Finset.sum_le_sum fun t ht => hbad_bound t ht
        _ < 1 := hbudget
    exact (div_lt_one hpow2_pos).mp hdiv_lt
  have hbad_lt_nat : bad.card < (Finset.univ : Finset (P → Bool)).card := by
    have hucard : ((Finset.univ : Finset (P → Bool)).card : ℚ) = (2 : ℚ) ^ P.card := by simp
    exact_mod_cast (by rwa [hucard] : (bad.card : ℚ) < (Finset.univ : Finset (P → Bool)).card)
  have hgood_ne : (Finset.univ \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro heq
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp heq)
    omega
  obtain ⟨c, hc⟩ := hgood_ne
  have hc_not_bad : c ∉ bad := (Finset.mem_sdiff.mp hc).2
  refine ⟨S_of c, Finset.filter_subset _ _, hS_half c, hS_free c, ?_⟩
  intro t ht
  by_contra hlt
  push Not at hlt
  exact hc_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, ht, hlt⟩⟩)
