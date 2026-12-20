import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma interval_sum_interp (s : Finset ℕ) (lo hi : ℕ → ℚ)
    (hlo : ∀ j ∈ s, lo j ≤ hi j) (t : ℚ)
    (htL : (∑ j ∈ s, lo j) ≤ t) (htR : t ≤ ∑ j ∈ s, hi j) :
    ∃ g : ℕ → ℚ, (∀ j ∈ s, lo j ≤ g j ∧ g j ≤ hi j) ∧ (∑ j ∈ s, g j) = t := by
  let L : ℚ := ∑ j ∈ s, lo j
  let R : ℚ := ∑ j ∈ s, hi j
  by_cases hLR : L = R
  · refine ⟨lo, fun j hj => ⟨le_rfl, hlo j hj⟩, ?_⟩
    change L = t
    linarith
  · have hne : R - L ≠ 0 := sub_ne_zero.mpr (Ne.symm hLR)
    have hpos : 0 < R - L := lt_of_le_of_ne (by linarith) hne.symm
    let θ : ℚ := (t - L) / (R - L)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hpos.le
    have hθ1 : θ ≤ 1 := by
      have hsub : 1 - θ = (R - t) / (R - L) := by
        dsimp only [θ]
        field_simp [hne]
        ring
      have hnn : 0 ≤ (R - t) / (R - L) := div_nonneg (by linarith) hpos.le
      linarith
    refine ⟨fun j => (1 - θ) * lo j + θ * hi j, ?_, ?_⟩
    · intro j hj
      have hlj := hlo j hj
      constructor
      · have hdiff : (1 - θ) * lo j + θ * hi j - lo j = θ * (hi j - lo j) := by ring
        have hnn : 0 ≤ θ * (hi j - lo j) := mul_nonneg hθ0 (by linarith)
        linarith
      · have hdiff : hi j - ((1 - θ) * lo j + θ * hi j) = (1 - θ) * (hi j - lo j) := by ring
        have hnn : 0 ≤ (1 - θ) * (hi j - lo j) := mul_nonneg (by linarith) (by linarith)
        linarith
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      change (1 - θ) * L + θ * R = t
      dsimp only [θ]
      field_simp [hne]
      ring

private def heapCh (n i : ℕ) : Finset ℕ :=
  ((Finset.range (n + 1)).erase 0).filter (fun j => j / 2 = i)

private lemma mem_heapCh {n i j : ℕ} (hj : j ∈ heapCh n i) :
    1 ≤ j ∧ j ≤ n ∧ j / 2 = i ∧ i < j := by
  simp only [heapCh, Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hj
  omega

private noncomputable def heapSub (n i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n + 1)).filter (fun k => ∃ r : ℕ, k / 2 ^ r = i)

private lemma mem_heapSub {n i k : ℕ} :
    k ∈ heapSub n i ↔ k ≤ n ∧ ∃ r : ℕ, k / 2 ^ r = i := by
  classical
  simp only [heapSub, Finset.mem_filter, Finset.mem_range]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

private lemma self_mem_heapSub {n i : ℕ} (hi : i ≤ n) : i ∈ heapSub n i :=
  mem_heapSub.mpr ⟨hi, 0, by simp⟩

private lemma child_mem_heapSub_of_mem {n j k c : ℕ}
    (hkj : k ∈ heapSub n j) (hc : c ∈ heapCh n k) : c ∈ heapSub n j := by
  obtain ⟨_, hcle, hck, _⟩ := mem_heapCh hc
  obtain ⟨_, r, hr⟩ := mem_heapSub.mp hkj
  refine mem_heapSub.mpr ⟨hcle, r + 1, ?_⟩
  rw [pow_succ', ← Nat.div_div_eq_div_mul, hck, hr]

private lemma not_mem_heapSub_child {n i j : ℕ} (hj : j ∈ heapCh n i) :
    i ∉ heapSub n j := by
  obtain ⟨_, _, _, hij⟩ := mem_heapCh hj
  intro hmem
  obtain ⟨_, r, hr⟩ := mem_heapSub.mp hmem
  have hle : i / 2 ^ r ≤ i := Nat.div_le_self i (2 ^ r)
  omega

private lemma heapSub_disjoint {n i j₁ j₂ : ℕ}
    (hj₁ : j₁ ∈ heapCh n i) (hj₂ : j₂ ∈ heapCh n i) (hne : j₁ ≠ j₂) :
    Disjoint (heapSub n j₁) (heapSub n j₂) := by
  obtain ⟨_, _, h1i, hi1⟩ := mem_heapCh hj₁
  obtain ⟨_, _, h2i, hi2⟩ := mem_heapCh hj₂
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  obtain ⟨_, r₁, hr₁⟩ := mem_heapSub.mp hk₁
  obtain ⟨_, r₂, hr₂⟩ := mem_heapSub.mp hk₂
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have hstep : k / 2 ^ r₂ = j₁ / 2 ^ (r₂ - r₁) := by
      have hadd : r₁ + (r₂ - r₁) = r₂ := by omega
      conv_lhs => rw [← hadd]
      rw [pow_add, ← Nat.div_div_eq_div_mul, hr₁]
    rw [hr₂] at hstep
    have hd : j₁ / 2 ^ (r₂ - r₁) ≤ j₁ / 2 := by
      have hadd : 1 + (r₂ - r₁ - 1) = r₂ - r₁ := by omega
      rw [← hadd, pow_add, pow_one, ← Nat.div_div_eq_div_mul]
      exact Nat.div_le_self _ _
    omega
  · exact hne (hr₁.symm.trans hr₂)
  · have hstep : k / 2 ^ r₁ = j₂ / 2 ^ (r₁ - r₂) := by
      have hadd : r₂ + (r₁ - r₂) = r₁ := by omega
      conv_lhs => rw [← hadd]
      rw [pow_add, ← Nat.div_div_eq_div_mul, hr₂]
    rw [hr₁] at hstep
    have hd : j₂ / 2 ^ (r₁ - r₂) ≤ j₂ / 2 := by
      have hadd : 1 + (r₁ - r₂ - 1) = r₁ - r₂ := by omega
      rw [← hadd, pow_add, pow_one, ← Nat.div_div_eq_div_mul]
      exact Nat.div_le_self _ _
    omega

private lemma mem_heapSub_cases {n i k : ℕ} (hk : k ∈ heapSub n i) :
    k = i ∨ ∃ j ∈ heapCh n i, k ∈ heapSub n j := by
  classical
  by_cases hki : k = i
  · exact Or.inl hki
  · right
    obtain ⟨hk_le, hex⟩ := mem_heapSub.mp hk
    let r := Nat.find hex
    have hr : k / 2 ^ r = i := Nat.find_spec hex
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, pow_zero, Nat.div_one] at hr
      exact hki hr
    let j := k / 2 ^ (r - 1)
    have hj_ne : j ≠ i := by
      intro hjeq
      exact Nat.find_min hex (by omega : r - 1 < r) hjeq
    have hj_div : j / 2 = i := by
      dsimp only [j]
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
      have hsub : r - 1 + 1 = r := by omega
      rw [hsub]
      exact hr
    have hj_le : j ≤ n := le_trans (Nat.div_le_self k _) hk_le
    have hj_pos : 1 ≤ j := by omega
    have hj_ch : j ∈ heapCh n i := by
      simp only [heapCh, Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
      omega
    refine ⟨j, hj_ch, mem_heapSub.mpr ⟨hk_le, r - 1, rfl⟩⟩

private lemma parent_mem_heapSub {n i k : ℕ} (hk : k ∈ heapSub n i) (hne : k ≠ i) :
    k / 2 ∈ heapSub n i := by
  obtain ⟨hk_le, r, hr⟩ := mem_heapSub.mp hk
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero, Nat.div_one] at hr
    exact hne hr
  refine mem_heapSub.mpr ⟨by omega, r - 1, ?_⟩
  rw [Nat.div_div_eq_div_mul, mul_comm, ← pow_succ]
  have hsub : r - 1 + 1 = r := by omega
  rw [hsub]
  exact hr

private lemma heapSub_zero (n : ℕ) : heapSub n 0 = Finset.range (n + 1) := by
  ext k
  rw [mem_heapSub, Finset.mem_range]
  constructor
  · intro h; omega
  · intro hk
    refine ⟨by omega, k + 1, Nat.div_eq_of_lt ?_⟩
    exact lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.lt_pow_self (by omega : 1 < 2)).le

private def treeM (n : ℕ) (w : ℕ → ℚ) (A B : Finset ℕ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | fuel + 1, i =>
    if i ∈ A then -w i
    else if i ∈ B then w i
    else max (-w i) (min (w i) (∑ j ∈ heapCh n i, treeM n w A B fuel j))

private lemma treeM_congr (n : ℕ) (w : ℕ → ℚ) (A B : Finset ℕ) :
    ∀ fuel₁ fuel₂ i, i ≤ n → n + 1 - i ≤ fuel₁ → n + 1 - i ≤ fuel₂ →
      treeM n w A B fuel₁ i = treeM n w A B fuel₂ i := by
  intro fuel₁
  induction fuel₁ with
  | zero =>
    intro fuel₂ i hi h1
    omega
  | succ f₁ ih =>
    intro fuel₂ i hi h1 h2
    cases fuel₂ with
    | zero => omega
    | succ f₂ =>
      simp only [treeM]
      split_ifs
      · rfl
      · rfl
      · congr 2
        apply Finset.sum_congr rfl
        intro j hj
        obtain ⟨_, hj_le, _, hij⟩ := mem_heapCh hj
        exact ih f₂ j hj_le (by omega) (by omega)

private lemma treeM_unfold (n : ℕ) (w : ℕ → ℚ) (A B : Finset ℕ) (i : ℕ) (_hi : i ≤ n) :
    treeM n w A B (n + 1) i =
      if i ∈ A then -w i
      else if i ∈ B then w i
      else max (-w i) (min (w i) (∑ j ∈ heapCh n i, treeM n w A B (n + 1) j)) := by
  conv_lhs => rw [treeM]
  split_ifs
  · rfl
  · rfl
  · congr 2
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨_, hj_le, _, hij⟩ := mem_heapCh hj
    exact treeM_congr n w A B n (n + 1) j hj_le (by omega) (by omega)

private lemma flux_exists : (by
  classical
  exact
    ∀ (n : ℕ) (w : ℕ → ℚ) (A B : Finset ℕ),
      let V := Finset.range (n+1)
      let E := V.erase 0
      A ⊆ V → B ⊆ V → Disjoint A B → (∀ i ∈ E, 0 ≤ w i) →
      ∃ (y f : ℕ → ℚ), (∀ i ∈ V, y i = 0 ∨ y i = 1) ∧
        (∀ i ∈ A, y i = 0) ∧ (∀ i ∈ B, y i = 1) ∧ f 0 = 0 ∧
        (∀ i ∈ V, i ∉ A → i ∉ B →
          f i = ∑ j ∈ E.filter (fun j => j/2 = i), f j) ∧
        ∀ i ∈ E, |f i| ≤ w i ∧
          (y i - y (i/2)) * f i = w i * |y i - y (i/2)|) := by
  classical
  intro n w A B V E hAV hBV hAB hw
  let m : ℕ → ℚ := fun i => treeM n w A B (n + 1) i
  have hm_eq : ∀ i ≤ n, m i =
      if i ∈ A then -w i
      else if i ∈ B then w i
      else max (-w i) (min (w i) (∑ j ∈ heapCh n i, m j)) :=
    fun i hi => treeM_unfold n w A B i hi
  let GoodSub (i : ℕ) (yp t : ℚ) (y f : ℕ → ℚ) : Prop :=
    f i = t ∧
    (∀ k ∈ heapSub n i, y k = 0 ∨ y k = 1) ∧
    (∀ k ∈ heapSub n i, k ∈ A → y k = 0) ∧
    (∀ k ∈ heapSub n i, k ∈ B → y k = 1) ∧
    (∀ k ∈ heapSub n i, k ∉ A → k ∉ B → f k = ∑ j ∈ heapCh n k, f j) ∧
    (∀ k ∈ heapSub n i, k ≠ i → |f k| ≤ w k ∧ (y k - y (k / 2)) * f k = w k * |y k - y (k / 2)|) ∧
    (i ≠ 0 → |f i| ≤ w i ∧ (y i - yp) * f i = w i * |y i - yp|)
  have hSub : ∀ d : ℕ, ∀ i ≤ n, n - i = d → i ≠ 0 →
      (∀ t : ℚ, m i ≤ t → t ≤ max 0 (m i) → ∃ y f, GoodSub i 0 t y f) ∧
      (∀ t : ℚ, min 0 (m i) ≤ t → t ≤ m i → ∃ y f, GoodSub i 1 t y f) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hi hd hi0
      have hiE : i ∈ E := Finset.mem_erase.mpr ⟨hi0, Finset.mem_range.mpr (by omega)⟩
      have hwi : 0 ≤ w i := hw i hiE
      have hch_ih : ∀ j ∈ heapCh n i,
          (∀ t : ℚ, m j ≤ t → t ≤ max 0 (m j) → ∃ y f, GoodSub j 0 t y f) ∧
          (∀ t : ℚ, min 0 (m j) ≤ t → t ≤ m j → ∃ y f, GoodSub j 1 t y f) := by
        intro j hj
        obtain ⟨hj1, hjle, _, hij⟩ := mem_heapCh hj
        exact ih (n - j) (by omega) j hjle rfl (by omega)
      have hGlue : ∀ (yi : ℚ) (yp t : ℚ) (gt : ℕ → ℚ),
          (yi = 0 ∨ yi = 1) →
          (i ∈ A → yi = 0) →
          (i ∈ B → yi = 1) →
          (i ∉ A → i ∉ B → t = ∑ j ∈ heapCh n i, gt j) →
          |t| ≤ w i →
          (yi - yp) * t = w i * |yi - yp| →
          (∀ j ∈ heapCh n i, ∃ yj fj, GoodSub j yi (gt j) yj fj) →
          ∃ y f, GoodSub i yp t y f := by
        intro yi yp t gt hyi hA_i hB_i hcons_i hwt hedge_i hch_sol
        choose yj fj hjgood using hch_sol
        let y : ℕ → ℚ := fun k =>
          if k = i then yi
          else if h : ∃ j ∈ heapCh n i, k ∈ heapSub n j then
            yj (Classical.choose h) (Classical.choose_spec h).1 k
          else 0
        let f : ℕ → ℚ := fun k =>
          if k = i then t
          else if h : ∃ j ∈ heapCh n i, k ∈ heapSub n j then
            fj (Classical.choose h) (Classical.choose_spec h).1 k
          else 0
        have hy_i : y i = yi := by simp [y]
        have hf_i : f i = t := by simp [f]
        have hy_child : ∀ j (hj : j ∈ heapCh n i), ∀ k ∈ heapSub n j, y k = yj j hj k := by
          intro j hj k hk
          have hki : k ≠ i := fun h => not_mem_heapSub_child hj (h ▸ hk)
          have hex : ∃ j' ∈ heapCh n i, k ∈ heapSub n j' := ⟨j, hj, hk⟩
          dsimp only [y]
          simp only [hki, ↓reduceIte, hex, ↓reduceDIte]
          have hjeq : Classical.choose hex = j := by
            by_contra hne
            exact Finset.disjoint_left.mp
              (heapSub_disjoint (Classical.choose_spec hex).1 hj hne)
              (Classical.choose_spec hex).2 hk
          subst hjeq
          rfl
        have hf_child : ∀ j (hj : j ∈ heapCh n i), ∀ k ∈ heapSub n j, f k = fj j hj k := by
          intro j hj k hk
          have hki : k ≠ i := fun h => not_mem_heapSub_child hj (h ▸ hk)
          have hex : ∃ j' ∈ heapCh n i, k ∈ heapSub n j' := ⟨j, hj, hk⟩
          dsimp only [f]
          simp only [hki, ↓reduceIte, hex, ↓reduceDIte]
          have hjeq : Classical.choose hex = j := by
            by_contra hne
            exact Finset.disjoint_left.mp
              (heapSub_disjoint (Classical.choose_spec hex).1 hj hne)
              (Classical.choose_spec hex).2 hk
          subst hjeq
          rfl
        refine ⟨y, f, hf_i, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro k hk
          rcases mem_heapSub_cases hk with rfl | ⟨j, hj, hkj⟩
          · rw [hy_i]; exact hyi
          · rw [hy_child j hj k hkj]; exact (hjgood j hj).2.1 k hkj
        · intro k hk hkA
          rcases mem_heapSub_cases hk with rfl | ⟨j, hj, hkj⟩
          · rw [hy_i]; exact hA_i hkA
          · rw [hy_child j hj k hkj]; exact (hjgood j hj).2.2.1 k hkj hkA
        · intro k hk hkB
          rcases mem_heapSub_cases hk with rfl | ⟨j, hj, hkj⟩
          · rw [hy_i]; exact hB_i hkB
          · rw [hy_child j hj k hkj]; exact (hjgood j hj).2.2.2.1 k hkj hkB
        · intro k hk hknA hknB
          rcases mem_heapSub_cases hk with rfl | ⟨j, hj, hkj⟩
          · rw [hf_i, hcons_i hknA hknB]
            apply Finset.sum_congr rfl
            intro j hj
            obtain ⟨_, hjle, _, _⟩ := mem_heapCh hj
            rw [hf_child j hj j (self_mem_heapSub hjle), (hjgood j hj).1]
          · rw [hf_child j hj k hkj, (hjgood j hj).2.2.2.2.1 k hkj hknA hknB]
            apply Finset.sum_congr rfl
            intro c hc
            rw [hf_child j hj c (child_mem_heapSub_of_mem hkj hc)]
        · intro k hk hki
          rcases mem_heapSub_cases hk with rfl | ⟨j, hj, hkj⟩
          · exact False.elim (hki rfl)
          · by_cases hkj_eq : k = j
            · subst k
              obtain ⟨hj1, hjle, hji, _⟩ := mem_heapCh hj
              rw [hf_child j hj j (self_mem_heapSub hjle), hy_child j hj j (self_mem_heapSub hjle),
                hji, hy_i]
              exact (hjgood j hj).2.2.2.2.2.2 (by omega)
            · have hp_sub : k / 2 ∈ heapSub n j := parent_mem_heapSub hkj hkj_eq
              rw [hf_child j hj k hkj, hy_child j hj k hkj, hy_child j hj (k / 2) hp_sub]
              exact (hjgood j hj).2.2.2.2.2.1 k hkj hkj_eq
        · intro _
          rw [hf_i, hy_i]
          exact ⟨hwt, hedge_i⟩
      by_cases hiA : i ∈ A
      · have hmi : m i = -w i := by rw [hm_eq i hi]; simp [hiA]
        have hiB : i ∉ B := Finset.disjoint_left.mp hAB hiA
        constructor
        · intro t htL htR
          rw [hmi] at htL htR
          have hmax0 : max 0 (-w i) = 0 := max_eq_left (by linarith)
          rw [hmax0] at htR
          exact hGlue 0 0 t m (Or.inl rfl) (fun _ => rfl) (fun h => False.elim (hiB h))
            (fun h => False.elim (h hiA)) (abs_le.mpr ⟨by linarith, by linarith⟩)
            (by simp)
            (fun j hj => (hch_ih j hj).1 (m j) le_rfl (le_max_right _ _))
        · intro t htL htR
          rw [hmi] at htL htR
          have hmin0 : min 0 (-w i) = -w i := min_eq_right (by linarith)
          rw [hmin0] at htL
          have hteq : t = -w i := by linarith
          subst hteq
          exact hGlue 0 1 (-w i) m (Or.inl rfl) (fun _ => rfl) (fun h => False.elim (hiB h))
            (fun h => False.elim (h hiA)) (by rw [abs_neg, abs_of_nonneg hwi])
            (by rw [show (0 : ℚ) - 1 = -1 by ring, abs_neg, show |(1 : ℚ)| = 1 by simp]; ring)
            (fun j hj => (hch_ih j hj).1 (m j) le_rfl (le_max_right _ _))
      · by_cases hiB : i ∈ B
        · have hmi : m i = w i := by rw [hm_eq i hi]; simp [hiA, hiB]
          constructor
          · intro t htL htR
            rw [hmi] at htL htR
            have hmax0 : max 0 (w i) = w i := max_eq_right hwi
            rw [hmax0] at htR
            have hteq : t = w i := by linarith
            subst hteq
            exact hGlue 1 0 (w i) m (Or.inr rfl) (fun h => False.elim (hiA h)) (fun _ => rfl)
              (fun _ h => False.elim (h hiB)) (by rw [abs_of_nonneg hwi])
              (by rw [show (1 : ℚ) - 0 = 1 by ring, show |(1 : ℚ)| = 1 by simp]; ring)
              (fun j hj => (hch_ih j hj).2 (m j) (min_le_right _ _) le_rfl)
          · intro t htL htR
            rw [hmi] at htL htR
            have hmin0 : min 0 (w i) = 0 := min_eq_left hwi
            rw [hmin0] at htL
            exact hGlue 1 1 t m (Or.inr rfl) (fun h => False.elim (hiA h)) (fun _ => rfl)
              (fun _ h => False.elim (h hiB)) (abs_le.mpr ⟨by linarith, by linarith⟩)
              (by simp)
              (fun j hj => (hch_ih j hj).2 (m j) (min_le_right _ _) le_rfl)
        · set raw : ℚ := ∑ j ∈ heapCh n i, m j with hraw_def
          have hmi : m i = max (-w i) (min (w i) raw) := by
            rw [hm_eq i hi]; simp [hiA, hiB, hraw_def]
          have hmi_lo : -w i ≤ m i := by rw [hmi]; exact le_max_left _ _
          have hmi_hi : m i ≤ w i := by rw [hmi]; exact max_le (by linarith) (min_le_left _ _)
          constructor
          · intro t htL htR
            have htw : |t| ≤ w i := abs_le.mpr ⟨by linarith, by
              have : max 0 (m i) ≤ w i := max_le hwi hmi_hi
              linarith⟩
            by_cases hgt : w i < raw
            · have hmi_w : m i = w i := by
                rw [hmi, min_eq_left hgt.le, max_eq_right (by linarith)]
              have hteq : t = w i := by
                rw [hmi_w] at htL htR
                rw [max_eq_right hwi] at htR
                linarith
              subst hteq
              have hL : (∑ j ∈ heapCh n i, min 0 (m j)) ≤ w i :=
                le_trans (Finset.sum_nonpos (fun j _ => min_le_left _ _)) hwi
              obtain ⟨gt, hgt_b, hgt_sum⟩ := interval_sum_interp (heapCh n i)
                (fun j => min 0 (m j)) m (fun j _ => min_le_right _ _) (w i) hL hgt.le
              exact hGlue 1 0 (w i) gt (Or.inr rfl) (fun h => False.elim (hiA h))
                (fun h => False.elim (hiB h)) (fun _ _ => hgt_sum.symm)
                htw (by rw [show (1 : ℚ) - 0 = 1 by ring, show |(1 : ℚ)| = 1 by simp]; ring)
                (fun j hj => (hch_ih j hj).2 (gt j) (hgt_b j hj).1 (hgt_b j hj).2)
            · have hle_w : raw ≤ w i := le_of_not_gt hgt
              have hmi_raw : m i = max (-w i) raw := by rw [hmi, min_eq_right hle_w]
              by_cases hnn : 0 ≤ raw
              · have hmi_eq_raw : m i = raw := by rw [hmi_raw, max_eq_right (by linarith)]
                have hteq : t = raw := by
                  rw [hmi_eq_raw] at htL htR
                  rw [max_eq_right hnn] at htR
                  linarith
                subst hteq
                exact hGlue 0 0 raw m (Or.inl rfl) (fun h => False.elim (hiA h))
                  (fun h => False.elim (hiB h)) (fun _ _ => rfl)
                  htw (by simp)
                  (fun j hj => (hch_ih j hj).1 (m j) le_rfl (le_max_right _ _))
              · have hneg : raw ≤ 0 := le_of_not_ge hnn
                have hmi_le0 : m i ≤ 0 := by rw [hmi_raw]; exact max_le (by linarith) hneg
                have ht0 : t ≤ 0 := by rw [max_eq_left hmi_le0] at htR; exact htR
                have hraw_le : raw ≤ t := le_trans (by rw [hmi_raw]; exact le_max_right _ _) htL
                have hR : t ≤ ∑ j ∈ heapCh n i, max 0 (m j) :=
                  le_trans ht0 (Finset.sum_nonneg (fun j _ => le_max_left _ _))
                obtain ⟨gt, hgt_b, hgt_sum⟩ := interval_sum_interp (heapCh n i)
                  m (fun j => max 0 (m j)) (fun j _ => le_max_right _ _) t hraw_le hR
                exact hGlue 0 0 t gt (Or.inl rfl) (fun h => False.elim (hiA h))
                  (fun h => False.elim (hiB h)) (fun _ _ => hgt_sum.symm)
                  htw (by simp)
                  (fun j hj => (hch_ih j hj).1 (gt j) (hgt_b j hj).1 (hgt_b j hj).2)
          · intro t htL htR
            have htw : |t| ≤ w i := abs_le.mpr ⟨by
              have : -w i ≤ min 0 (m i) := le_min (by linarith) hmi_lo
              linarith, by linarith⟩
            by_cases hlt : raw < -w i
            · have hmi_w : m i = -w i := by
                rw [hmi, min_eq_right (by linarith), max_eq_left hlt.le]
              have hteq : t = -w i := by
                rw [hmi_w] at htL htR
                rw [min_eq_right (by linarith)] at htL
                linarith
              subst hteq
              have hR : -w i ≤ ∑ j ∈ heapCh n i, max 0 (m j) :=
                le_trans (by linarith) (Finset.sum_nonneg (fun j _ => le_max_left _ _))
              obtain ⟨gt, hgt_b, hgt_sum⟩ := interval_sum_interp (heapCh n i)
                m (fun j => max 0 (m j)) (fun j _ => le_max_right _ _) (-w i) hlt.le hR
              exact hGlue 0 1 (-w i) gt (Or.inl rfl) (fun h => False.elim (hiA h))
                (fun h => False.elim (hiB h)) (fun _ _ => hgt_sum.symm)
                htw (by rw [show (0 : ℚ) - 1 = -1 by ring, abs_neg, show |(1 : ℚ)| = 1 by simp]; ring)
                (fun j hj => (hch_ih j hj).1 (gt j) (hgt_b j hj).1 (hgt_b j hj).2)
            · have hge_w : -w i ≤ raw := le_of_not_gt hlt
              have hmi_raw : m i = min (w i) raw := by
                rw [hmi, max_eq_right (le_min (by linarith) hge_w)]
              by_cases hnp : raw ≤ 0
              · have hmi_eq_raw : m i = raw := by rw [hmi_raw, min_eq_right (by linarith)]
                have hteq : t = raw := by
                  rw [hmi_eq_raw] at htL htR
                  rw [min_eq_right hnp] at htL
                  linarith
                subst hteq
                exact hGlue 1 1 raw m (Or.inr rfl) (fun h => False.elim (hiA h))
                  (fun h => False.elim (hiB h)) (fun _ _ => rfl)
                  htw (by simp)
                  (fun j hj => (hch_ih j hj).2 (m j) (min_le_right _ _) le_rfl)
              · have hpos : 0 ≤ raw := le_of_not_ge hnp
                have hmi_ge0 : 0 ≤ m i := by rw [hmi_raw]; exact le_min hwi hpos
                have ht0 : 0 ≤ t := by rw [min_eq_left hmi_ge0] at htL; exact htL
                have ht_raw : t ≤ raw := le_trans htR (by rw [hmi_raw]; exact min_le_right _ _)
                have hL : (∑ j ∈ heapCh n i, min 0 (m j)) ≤ t :=
                  le_trans (Finset.sum_nonpos (fun j _ => min_le_left _ _)) ht0
                obtain ⟨gt, hgt_b, hgt_sum⟩ := interval_sum_interp (heapCh n i)
                  (fun j => min 0 (m j)) m (fun j _ => min_le_right _ _) t hL ht_raw
                exact hGlue 1 1 t gt (Or.inr rfl) (fun h => False.elim (hiA h))
                  (fun h => False.elim (hiB h)) (fun _ _ => hgt_sum.symm)
                  htw (by simp)
                  (fun j hj => (hch_ih j hj).2 (gt j) (hgt_b j hj).1 (hgt_b j hj).2)
  have hch0_ih : ∀ j ∈ heapCh n 0,
      (∀ t : ℚ, m j ≤ t → t ≤ max 0 (m j) → ∃ y f, GoodSub j 0 t y f) ∧
      (∀ t : ℚ, min 0 (m j) ≤ t → t ≤ m j → ∃ y f, GoodSub j 1 t y f) := by
    intro j hj
    obtain ⟨hj1, hjle, _, _⟩ := mem_heapCh hj
    exact hSub (n - j) j hjle rfl (by omega)
  have hRoot : ∃ (y0 : ℚ) (gt : ℕ → ℚ),
      (y0 = 0 ∨ y0 = 1) ∧
      (0 ∈ A → y0 = 0) ∧
      (0 ∈ B → y0 = 1) ∧
      (0 ∉ A → 0 ∉ B → (0 : ℚ) = ∑ j ∈ heapCh n 0, gt j) ∧
      (∀ j ∈ heapCh n 0, ∃ yj fj, GoodSub j y0 (gt j) yj fj) := by
    by_cases h0A : 0 ∈ A
    · have h0B : 0 ∉ B := Finset.disjoint_left.mp hAB h0A
      exact ⟨0, m, Or.inl rfl, fun _ => rfl, fun h => False.elim (h0B h),
        fun h => False.elim (h h0A),
        fun j hj => (hch0_ih j hj).1 (m j) le_rfl (le_max_right _ _)⟩
    · by_cases h0B : 0 ∈ B
      · exact ⟨1, m, Or.inr rfl, fun h => False.elim (h0A h), fun _ => rfl,
          fun _ h => False.elim (h h0B),
          fun j hj => (hch0_ih j hj).2 (m j) (min_le_right _ _) le_rfl⟩
      · by_cases hnn : 0 ≤ ∑ j ∈ heapCh n 0, m j
        · have hL : (∑ j ∈ heapCh n 0, min 0 (m j)) ≤ 0 :=
            Finset.sum_nonpos (fun j _ => min_le_left _ _)
          obtain ⟨gt, hgt_b, hgt_sum⟩ := interval_sum_interp (heapCh n 0)
            (fun j => min 0 (m j)) m (fun j _ => min_le_right _ _) 0 hL hnn
          exact ⟨1, gt, Or.inr rfl, fun h => False.elim (h0A h), fun h => False.elim (h0B h),
            fun _ _ => hgt_sum.symm,
            fun j hj => (hch0_ih j hj).2 (gt j) (hgt_b j hj).1 (hgt_b j hj).2⟩
        · have hneg : ∑ j ∈ heapCh n 0, m j ≤ 0 := le_of_not_ge hnn
          have hR : 0 ≤ ∑ j ∈ heapCh n 0, max 0 (m j) :=
            Finset.sum_nonneg (fun j _ => le_max_left _ _)
          obtain ⟨gt, hgt_b, hgt_sum⟩ := interval_sum_interp (heapCh n 0)
            m (fun j => max 0 (m j)) (fun j _ => le_max_right _ _) 0 hneg hR
          exact ⟨0, gt, Or.inl rfl, fun h => False.elim (h0A h), fun h => False.elim (h0B h),
            fun _ _ => hgt_sum.symm,
            fun j hj => (hch0_ih j hj).1 (gt j) (hgt_b j hj).1 (hgt_b j hj).2⟩
  obtain ⟨y0, gt, hy0, h0A, h0B, h0cons, hch0_sol⟩ := hRoot
  choose yj fj hjgood using hch0_sol
  let y : ℕ → ℚ := fun k =>
    if k = 0 then y0
    else if h : ∃ j ∈ heapCh n 0, k ∈ heapSub n j then
      yj (Classical.choose h) (Classical.choose_spec h).1 k
    else 0
  let f : ℕ → ℚ := fun k =>
    if k = 0 then 0
    else if h : ∃ j ∈ heapCh n 0, k ∈ heapSub n j then
      fj (Classical.choose h) (Classical.choose_spec h).1 k
    else 0
  have hy_0 : y 0 = y0 := by simp [y]
  have hf_0 : f 0 = 0 := by simp [f]
  have hy_child : ∀ j (hj : j ∈ heapCh n 0), ∀ k ∈ heapSub n j, y k = yj j hj k := by
    intro j hj k hk
    have hk0 : k ≠ 0 := fun h => not_mem_heapSub_child hj (h ▸ hk)
    have hex : ∃ j' ∈ heapCh n 0, k ∈ heapSub n j' := ⟨j, hj, hk⟩
    dsimp only [y]
    simp only [hk0, ↓reduceIte, hex, ↓reduceDIte]
    have hjeq : Classical.choose hex = j := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (heapSub_disjoint (Classical.choose_spec hex).1 hj hne)
        (Classical.choose_spec hex).2 hk
    subst hjeq
    rfl
  have hf_child : ∀ j (hj : j ∈ heapCh n 0), ∀ k ∈ heapSub n j, f k = fj j hj k := by
    intro j hj k hk
    have hk0 : k ≠ 0 := fun h => not_mem_heapSub_child hj (h ▸ hk)
    have hex : ∃ j' ∈ heapCh n 0, k ∈ heapSub n j' := ⟨j, hj, hk⟩
    dsimp only [f]
    simp only [hk0, ↓reduceIte, hex, ↓reduceDIte]
    have hjeq : Classical.choose hex = j := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (heapSub_disjoint (Classical.choose_spec hex).1 hj hne)
        (Classical.choose_spec hex).2 hk
    subst hjeq
    rfl
  have hmem_sub0 : ∀ k ∈ V, k ∈ heapSub n 0 := fun k hk => by rw [heapSub_zero]; exact hk
  refine ⟨y, f, ?_, ?_, ?_, hf_0, ?_, ?_⟩
  · intro k hk
    rcases mem_heapSub_cases (hmem_sub0 k hk) with rfl | ⟨j, hj, hkj⟩
    · rw [hy_0]; exact hy0
    · rw [hy_child j hj k hkj]; exact (hjgood j hj).2.1 k hkj
  · intro k hkA
    rcases mem_heapSub_cases (hmem_sub0 k (hAV hkA)) with rfl | ⟨j, hj, hkj⟩
    · rw [hy_0]; exact h0A hkA
    · rw [hy_child j hj k hkj]; exact (hjgood j hj).2.2.1 k hkj hkA
  · intro k hkB
    rcases mem_heapSub_cases (hmem_sub0 k (hBV hkB)) with rfl | ⟨j, hj, hkj⟩
    · rw [hy_0]; exact h0B hkB
    · rw [hy_child j hj k hkj]; exact (hjgood j hj).2.2.2.1 k hkj hkB
  · intro k hk hknA hknB
    change f k = ∑ j ∈ heapCh n k, f j
    rcases mem_heapSub_cases (hmem_sub0 k hk) with rfl | ⟨j, hj, hkj⟩
    · rw [hf_0, h0cons hknA hknB]
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨_, hjle, _, _⟩ := mem_heapCh hj
      rw [hf_child j hj j (self_mem_heapSub hjle), (hjgood j hj).1]
    · rw [hf_child j hj k hkj, (hjgood j hj).2.2.2.2.1 k hkj hknA hknB]
      apply Finset.sum_congr rfl
      intro c hc
      rw [hf_child j hj c (child_mem_heapSub_of_mem hkj hc)]
  · intro k hkE
    have hkV : k ∈ V := (Finset.mem_erase.mp hkE).2
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hkE).1
    rcases mem_heapSub_cases (hmem_sub0 k hkV) with rfl | ⟨j, hj, hkj⟩
    · exact False.elim (hk0 rfl)
    · by_cases hkj_eq : k = j
      · subst k
        obtain ⟨hj1, hjle, hj0, _⟩ := mem_heapCh hj
        rw [hf_child j hj j (self_mem_heapSub hjle), hy_child j hj j (self_mem_heapSub hjle),
          hj0, hy_0]
        exact (hjgood j hj).2.2.2.2.2.2 (by omega)
      · have hp_sub : k / 2 ∈ heapSub n j := parent_mem_heapSub hkj hkj_eq
        rw [hf_child j hj k hkj, hy_child j hj k hkj, hy_child j hj (k / 2) hp_sub]
        exact (hjgood j hj).2.2.2.2.2.1 k hkj hkj_eq
private def heapDepth : ℕ → ℕ
  | 0 => 0
  | k + 1 => heapDepth ((k + 1) / 2) + 1
termination_by k => k

private lemma heapDepth_succ (k : ℕ) (hk : k ≠ 0) :
    heapDepth k = heapDepth (k / 2) + 1 := by
  cases k with
  | zero => exact False.elim (hk rfl)
  | succ m => rw [heapDepth]

private lemma edge_id_le (u v : ℚ) (_hu0 : 0 ≤ u) (_hv1 : v ≤ 1) (huv : u ≤ v) :
    |u - v| + 2 * min (min u (1 - u)) (min v (1 - v)) + |u + v - 1| = 1 := by
  have habs1 : |u - v| = v - u := by
    rw [abs_of_nonpos (by linarith)]
    ring
  by_cases hsum : u + v ≤ 1
  · have habs2 : |u + v - 1| = 1 - u - v := by
      rw [abs_of_nonpos (by linarith)]
      ring
    have hmu : min u (1 - u) = u := min_eq_left (by linarith)
    have hmin : min u (min v (1 - v)) = u := min_eq_left (le_min (by linarith) (by linarith))
    rw [habs1, habs2, hmu, hmin]
    ring
  · have habs2 : |u + v - 1| = u + v - 1 := abs_of_nonneg (by linarith)
    have hmv : min v (1 - v) = 1 - v := min_eq_right (by linarith)
    have hmin : min (min u (1 - u)) (1 - v) = 1 - v :=
      min_eq_right (le_min (by linarith) (by linarith))
    rw [habs1, habs2, hmv, hmin]
    ring

private lemma edge_id (u v : ℚ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |u - v| + 2 * min (min u (1 - u)) (min v (1 - v)) + |u + v - 1| = 1 := by
  rcases le_total u v with hle | hle
  · exact edge_id_le u v hu0 hv1 hle
  · have h := edge_id_le v u hv0 hu1 hle
    rw [abs_sub_comm u v, min_comm (min u (1 - u)) (min v (1 - v)), add_comm u v]
    exact h

private lemma tree_sbp (n : ℕ) (g f : ℕ → ℚ) (hf0 : f 0 = 0) :
    let V := Finset.range (n + 1)
    let E := V.erase 0
    let D := fun (i : ℕ) => f i - ∑ j ∈ E.filter (fun j => j / 2 = i), f j
    (∑ i ∈ V, g i * D i) = ∑ i ∈ E, (g i - g (i / 2)) * f i := by
  intro V E D
  have h1 : (∑ i ∈ V, g i * D i) =
      (∑ i ∈ V, g i * f i) - ∑ i ∈ V, ∑ j ∈ E.filter (fun j => j / 2 = i), g i * f j := by
    have hterm : ∀ i ∈ V, g i * D i = g i * f i - ∑ j ∈ E.filter (fun j => j / 2 = i), g i * f j := by
      intro i _
      dsimp only [D]
      rw [mul_sub, Finset.mul_sum]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have h2 : (∑ i ∈ V, g i * f i) = ∑ i ∈ E, g i * f i := by
    have h0V : 0 ∈ V := Finset.mem_range.mpr (Nat.succ_pos n)
    have hsplit := Finset.add_sum_erase V (fun i => g i * f i) h0V
    rw [hf0, mul_zero, zero_add] at hsplit
    exact hsplit.symm
  have h3 : (∑ i ∈ V, ∑ j ∈ E.filter (fun j => j / 2 = i), g i * f j) =
      ∑ j ∈ E, g (j / 2) * f j := by
    have hfilt : ∀ i ∈ V,
        (∑ j ∈ E.filter (fun j => j / 2 = i), g i * f j) =
          ∑ j ∈ E, if j / 2 = i then g i * f j else 0 := by
      intro i _
      rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl hfilt, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    have hjV : j / 2 ∈ V := by
      have hj_le : j < n + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
      exact Finset.mem_range.mpr (by omega)
    rw [Finset.sum_ite_eq]
    simp [hjV]
  rw [h1, h2, h3, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem Conjectures.Goldbach.Hpz65sPinning : (by
  classical
  exact
    ∀ (n : ℕ) (w : ℕ → ℚ) (A : Finset ℕ),
      let V := Finset.range (n+1)
      let E := V.erase 0
      let ok := fun x : ℕ → ℚ => (∀ i ∈ V, 0 ≤ x i ∧ x i ≤ 1) ∧ (∀ i ∈ A, x i = 0)
      let L := fun x : ℕ → ℚ => ∑ i ∈ E, w i * |x i - x (i/2)|
      let D := fun (f : ℕ → ℚ) (i : ℕ) => f i - ∑ j ∈ E.filter (fun j => j/2 = i), f j
      let r := fun z : ℚ => min z (1-z)
      A ⊆ V → (∀ i ∈ E, 0 ≤ w i) →
      ∃ (p f b : ℕ → ℚ), p 0 = 0 ∧ (∀ i ∈ E, p i = 1 - p (i/2)) ∧
        f 0 = 0 ∧ (∀ i ∈ E, |f i| ≤ w i) ∧ (∀ i ∈ V, i ∉ A → D f i = 0) ∧
        ok b ∧ (∀ i ∈ V, b i = 0 ∨ b i = 1) ∧
        L b = (∑ i ∈ E, w i) - ∑ i ∈ A, p i * D f i ∧
        ∀ x, ok x → L x + 2 * (∑ i ∈ E, w i * min (r (x i)) (r (x (i/2)))) ≤ L b) := by
  classical
  intro n w A V E ok L D r hAV hw
  let p : ℕ → ℚ := fun i => if heapDepth i % 2 = 0 then 0 else 1
  have hp0 : p 0 = 0 := by simp [p, heapDepth]
  have hp01 : ∀ i : ℕ, p i = 0 ∨ p i = 1 := by
    intro i
    dsimp only [p]
    split_ifs <;> simp
  have hp_step : ∀ i ∈ E, p i = 1 - p (i / 2) := by
    intro i hi
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    dsimp only [p]
    rw [heapDepth_succ i hi0]
    by_cases h : heapDepth (i / 2) % 2 = 0
    · have h1 : ¬ ((heapDepth (i / 2) + 1) % 2 = 0) := by omega
      simp only [h, h1, ↓reduceIte]
      ring
    · have h1 : (heapDepth (i / 2) + 1) % 2 = 0 := by omega
      simp only [h, h1, ↓reduceIte]
      ring
  let A₀ : Finset ℕ := A.filter (fun i => p i = 0)
  let A₁ : Finset ℕ := A.filter (fun i => p i = 1)
  have hA₀V : A₀ ⊆ V := Finset.Subset.trans (Finset.filter_subset _ _) hAV
  have hA₁V : A₁ ⊆ V := Finset.Subset.trans (Finset.filter_subset _ _) hAV
  have hDisj : Disjoint A₀ A₁ := by
    rw [Finset.disjoint_left]
    intro i h0 h1
    have hp_0 : p i = 0 := (Finset.mem_filter.mp h0).2
    have hp_1 : p i = 1 := (Finset.mem_filter.mp h1).2
    linarith
  obtain ⟨y, f, hy01, hyA₀, hyA₁, hf0, hfcons, hfedge⟩ :=
    flux_exists n w A₀ A₁ hA₀V hA₁V hDisj hw
  let b : ℕ → ℚ := fun i => if p i = 0 then y i else 1 - y i
  have hDzero : ∀ i ∈ V, i ∉ A → D f i = 0 := by
    intro i hi hiA
    have hi0 : i ∉ A₀ := fun h => hiA (Finset.mem_filter.mp h).1
    have hi1 : i ∉ A₁ := fun h => hiA (Finset.mem_filter.mp h).1
    have hfeq := hfcons i hi hi0 hi1
    dsimp only [D]
    linarith
  have hb01 : ∀ i ∈ V, b i = 0 ∨ b i = 1 := by
    intro i hi
    dsimp only [b]
    rcases hy01 i hi with h | h <;> split_ifs <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (by ring)
    · exact Or.inr rfl
    · exact Or.inl (by ring)
  have hok_b : ok b := by
    refine ⟨?_, ?_⟩
    · intro i hi
      rcases hb01 i hi with h | h <;> rw [h] <;> constructor <;> linarith
    · intro i hiA
      dsimp only [b]
      rcases hp01 i with hp_0 | hp_1
      · simp only [hp_0, ↓reduceIte]
        exact hyA₀ i (Finset.mem_filter.mpr ⟨hiA, hp_0⟩)
      · have hne : p i ≠ 0 := by linarith
        simp only [hne, ↓reduceIte]
        rw [hyA₁ i (Finset.mem_filter.mpr ⟨hiA, hp_1⟩)]
        ring
  have hLb : L b = (∑ i ∈ E, w i) - ∑ i ∈ A, p i * D f i := by
    have hsum_A : (∑ i ∈ A, p i * D f i) = ∑ i ∈ E, (y i - y (i / 2)) * f i := by
      have h1 : (∑ i ∈ A, p i * D f i) = ∑ i ∈ V, y i * D f i := by
        have hsub : (∑ i ∈ A, y i * D f i) = ∑ i ∈ V, y i * D f i := by
          apply Finset.sum_subset hAV
          intro i hiV hiA
          rw [hDzero i hiV hiA, mul_zero]
        rw [← hsub]
        apply Finset.sum_congr rfl
        intro i hiA
        rcases hp01 i with hp_0 | hp_1
        · rw [hp_0, hyA₀ i (Finset.mem_filter.mpr ⟨hiA, hp_0⟩)]
        · rw [hp_1, hyA₁ i (Finset.mem_filter.mpr ⟨hiA, hp_1⟩)]
      rw [h1]
      exact tree_sbp n y f hf0
    have hLb_edge : ∀ i ∈ E, w i * |b i - b (i / 2)| = w i - (y i - y (i / 2)) * f i := by
      intro i hiE
      have hiV : i ∈ V := (Finset.mem_erase.mp hiE).2
      have hipV : i / 2 ∈ V := by
        have hlt := Finset.mem_range.mp hiV
        exact Finset.mem_range.mpr (by omega)
      have hsat := (hfedge i hiE).2
      have hps := hp_step i hiE
      have habs_eq : |b i - b (i / 2)| = 1 - |y i - y (i / 2)| := by
        dsimp only [b]
        rcases hp01 (i / 2) with hpp | hpp
        · have hpi1 : p i = 1 := by linarith
          have hpi_ne : p i ≠ 0 := by linarith
          have h1abs : |(1 : ℚ)| = 1 := by simp
          simp only [hpp, hpi_ne, ↓reduceIte]
          rcases hy01 i hiV with hyi | hyi <;> rcases hy01 (i / 2) hipV with hyp | hyp <;>
            rw [hyi, hyp] <;> simp [h1abs]
        · have hpi0 : p i = 0 := by linarith
          have hpp_ne : p (i / 2) ≠ 0 := by linarith
          have h1abs : |(1 : ℚ)| = 1 := by simp
          simp only [hpi0, hpp_ne, ↓reduceIte]
          rcases hy01 i hiV with hyi | hyi <;> rcases hy01 (i / 2) hipV with hyp | hyp <;>
            rw [hyi, hyp] <;> simp [h1abs]
      rw [habs_eq, mul_sub, mul_one, hsat]
    dsimp only [L]
    rw [Finset.sum_congr rfl hLb_edge, Finset.sum_sub_distrib, hsum_A]
  refine ⟨p, f, b, hp0, hp_step, hf0, fun i hi => (hfedge i hi).1, hDzero, hok_b, hb01, hLb, ?_⟩
  intro x hok_x
  let z : ℕ → ℚ := fun i => if p i = 0 then x i else 1 - x i
  have hsum_Az : (∑ i ∈ A, p i * D f i) = ∑ i ∈ E, (z i - z (i / 2)) * f i := by
    have h1 : (∑ i ∈ A, p i * D f i) = ∑ i ∈ V, z i * D f i := by
      have hsub : (∑ i ∈ A, z i * D f i) = ∑ i ∈ V, z i * D f i := by
        apply Finset.sum_subset hAV
        intro i hiV hiA
        rw [hDzero i hiV hiA, mul_zero]
      rw [← hsub]
      apply Finset.sum_congr rfl
      intro i hiA
      dsimp only [z]
      have hx0 : x i = 0 := hok_x.2 i hiA
      rcases hp01 i with hp_0 | hp_1
      · simp only [hp_0, ↓reduceIte, hx0]
      · simp [hp_1, hx0]
    rw [h1]
    exact tree_sbp n z f hf0
  have hpt : ∀ i ∈ E,
      w i * |x i - x (i / 2)| + 2 * (w i * min (r (x i)) (r (x (i / 2)))) +
        (z i - z (i / 2)) * f i ≤ w i := by
    intro i hiE
    have hiV : i ∈ V := (Finset.mem_erase.mp hiE).2
    have hipV : i / 2 ∈ V := by
      have hlt := Finset.mem_range.mp hiV
      exact Finset.mem_range.mpr (by omega)
    have hwi : 0 ≤ w i := hw i hiE
    have hfi : |f i| ≤ w i := (hfedge i hiE).1
    have hz_abs : |z i - z (i / 2)| = |x i + x (i / 2) - 1| := by
      have hps := hp_step i hiE
      dsimp only [z]
      rcases hp01 (i / 2) with hpp | hpp
      · have hpi1 : p i = 1 := by linarith
        have hpi_ne : p i ≠ 0 := by linarith
        simp only [hpp, hpi_ne, ↓reduceIte]
        have heq : 1 - x i - x (i / 2) = -(x i + x (i / 2) - 1) := by ring
        rw [heq, abs_neg]
      · have hpi0 : p i = 0 := by linarith
        have hpp_ne : p (i / 2) ≠ 0 := by linarith
        simp only [hpi0, hpp_ne, ↓reduceIte]
        have heq : x i - (1 - x (i / 2)) = x i + x (i / 2) - 1 := by ring
        rw [heq]
    have hzf : (z i - z (i / 2)) * f i ≤ w i * |x i + x (i / 2) - 1| := by
      rw [← hz_abs]
      have hfb := abs_le.mp hfi
      by_cases hznn : 0 ≤ z i - z (i / 2)
      · rw [abs_of_nonneg hznn]
        have hm := mul_le_mul_of_nonneg_left hfb.2 hznn
        linarith
      · have hzneg : z i - z (i / 2) ≤ 0 := le_of_not_ge hznn
        rw [abs_of_nonpos hzneg]
        have hm := mul_le_mul_of_nonneg_left hfb.1 (show 0 ≤ -(z i - z (i / 2)) by linarith)
        linarith
    have hid := edge_id (x i) (x (i / 2))
      (hok_x.1 i hiV).1 (hok_x.1 i hiV).2 (hok_x.1 (i / 2) hipV).1 (hok_x.1 (i / 2) hipV).2
    have hmul : w i * (|x i - x (i / 2)| + 2 * min (r (x i)) (r (x (i / 2))) +
        |x i + x (i / 2) - 1|) = w i := by
      dsimp only [r]
      rw [hid, mul_one]
    linarith
  have hsum_le := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
  change L x + 2 * (∑ i ∈ E, w i * min (r (x i)) (r (x (i / 2)))) +
      (∑ i ∈ E, (z i - z (i / 2)) * f i) ≤ ∑ i ∈ E, w i at hsum_le
  rw [hLb, hsum_Az]
  linarith
