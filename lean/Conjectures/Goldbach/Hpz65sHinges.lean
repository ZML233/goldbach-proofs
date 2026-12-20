import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz65sHinges : (by
  classical
  exact
    ∀ (n : ℕ) (x : Fin n → ℚ),
      ∃ (w : Fin (n+1) → ℚ) (a : Fin (n+1) → Fin n → ℤ),
        (∀ k, 0 ≤ w k) ∧ (∑ k, w k) = 1 ∧
        (∀ k i, ⌊x i⌋ ≤ a k i ∧ a k i ≤ ⌈x i⌉) ∧
        (∀ i, (∑ k, w k * (a k i : ℚ)) = x i) ∧
        ∀ i j (t : ℤ), (∑ k, w k * max 0 ((a k i : ℚ) - a k j - t)) =
          max 0 (x i - x j - t)) := by
  classical
  intro n x
  let f : Fin n → ℚ := fun i => x i - (⌊x i⌋ : ℚ)
  have hf0 : ∀ i, 0 ≤ f i := fun i => sub_nonneg.mpr (Int.floor_le (x i))
  have hf1 : ∀ i, f i < 1 := fun i => by
    have hlt := Int.lt_floor_add_one (x i)
    dsimp only [f]
    linarith
  let S : Finset ℚ := insert 0 (insert 1 (Finset.univ.image f))
  set m : ℕ := S.card
  have h0S : (0 : ℚ) ∈ S := Finset.mem_insert_self 0 _
  have h1S : (1 : ℚ) ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
  have hfS : ∀ i, f i ∈ S := fun i =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ i)))
  have hS_bounds : ∀ q ∈ S, 0 ≤ q ∧ q ≤ 1 := by
    intro q hq
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hq
    rcases hq with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨le_refl 0, by norm_num⟩
    · exact ⟨by norm_num, le_refl 1⟩
    · exact ⟨hf0 i, le_of_lt (hf1 i)⟩
  have hm_ge2 : 2 ≤ m := by
    have hpair : ({0, 1} : Finset ℚ) ⊆ S := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact h0S
      · exact h1S
    have hcard_pair : ({0, 1} : Finset ℚ).card = 2 := Finset.card_pair (by norm_num)
    have hle := Finset.card_le_card hpair
    dsimp only [m]
    omega
  have hm_le : m ≤ n + 2 := by
    dsimp only [m, S]
    have h1 : (insert (0 : ℚ) (insert 1 (Finset.univ.image f))).card ≤
        (insert (1 : ℚ) (Finset.univ.image f)).card + 1 := Finset.card_insert_le _ _
    have h2 : (insert (1 : ℚ) (Finset.univ.image f)).card ≤
        (Finset.univ.image f).card + 1 := Finset.card_insert_le _ _
    have h3 : (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at h3
    omega
  let e : Fin m ↪o ℚ := S.orderEmbOfFin rfl
  have he_mem : ∀ r : Fin m, e r ∈ S := fun r => Finset.orderEmbOfFin_mem S rfl r
  have he_surj : ∀ q ∈ S, ∃ r : Fin m, e r = q := by
    intro q hq
    have hrange : Set.range e = (S : Set ℚ) := Finset.range_orderEmbOfFin S rfl
    have hq' : q ∈ Set.range e := by rw [hrange]; exact hq
    exact hq'
  have he0 : e ⟨0, by omega⟩ = 0 := by
    rcases he_surj 0 h0S with ⟨r, hr⟩
    have hle : e ⟨0, by omega⟩ ≤ e r := e.monotone (by change 0 ≤ r.1; omega)
    have hge : 0 ≤ e ⟨0, by omega⟩ := (hS_bounds _ (he_mem _)).1
    linarith
  have he_last : e ⟨m - 1, by omega⟩ = 1 := by
    rcases he_surj 1 h1S with ⟨r, hr⟩
    have hr_le : r ≤ ⟨m - 1, by omega⟩ := by
      change r.1 ≤ m - 1
      omega
    have hle : e r ≤ e ⟨m - 1, by omega⟩ := e.monotone hr_le
    have hge : e ⟨m - 1, by omega⟩ ≤ 1 := (hS_bounds _ (he_mem _)).2
    linarith
  let t : ℕ → ℚ := fun k => if hk : k < m then e ⟨k, hk⟩ else 1
  have ht0 : t 0 = 0 := by
    dsimp only [t]
    have h0lt : 0 < m := by omega
    simp only [h0lt, ↓reduceDIte]
    exact he0
  have ht_top : t (n + 1) = 1 := by
    dsimp only [t]
    by_cases hlt : n + 1 < m
    · simp only [hlt, ↓reduceDIte]
      have heq : (⟨n + 1, hlt⟩ : Fin m) = ⟨m - 1, by omega⟩ := by
        ext
        dsimp only
        omega
      rw [heq]
      exact he_last
    · simp [hlt]
  have ht_mono : ∀ {j k : ℕ}, j ≤ k → t j ≤ t k := by
    intro j k hjk
    dsimp only [t]
    by_cases hj : j < m
    · by_cases hk : k < m
      · simp only [hj, hk, ↓reduceDIte]
        exact e.monotone hjk
      · simp only [hj, hk, ↓reduceDIte]
        exact (hS_bounds _ (he_mem ⟨j, hj⟩)).2
    · have hk : ¬ k < m := by omega
      simp [hj, hk]
  have ht_pos_succ : ∀ k : ℕ, 0 < t (k + 1) := by
    intro k
    dsimp only [t]
    by_cases hk : k + 1 < m
    · simp only [hk, ↓reduceDIte]
      have hlt : e ⟨0, by omega⟩ < e ⟨k + 1, hk⟩ := e.strictMono (by change 0 < k + 1; omega)
      linarith [he0]
    · simp only [hk, ↓reduceDIte]
      norm_num
  let w : Fin (n + 1) → ℚ := fun k => t (k.1 + 1) - t k.1
  let b : Fin (n + 1) → Fin n → ℤ := fun k i => if t (k.1 + 1) ≤ f i then 1 else 0
  let a : Fin (n + 1) → Fin n → ℤ := fun k i => ⌊x i⌋ + b k i
  have hw_nonneg : ∀ k : Fin (n + 1), 0 ≤ w k := fun k =>
    sub_nonneg.mpr (ht_mono (Nat.le_succ k.1))
  have htel : ∀ L : ℕ, (∑ k ∈ Finset.range L, (t (k + 1) - t k)) = t L - t 0 := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hw_sum : (∑ k : Fin (n + 1), w k) = 1 := by
    have h1 : (∑ k : Fin (n + 1), w k) = ∑ k ∈ Finset.range (n + 1), (t (k + 1) - t k) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => t (k + 1) - t k) (n + 1)]
    rw [h1, htel (n + 1), ht_top, ht0, sub_zero]
  have ha_bounds : ∀ (k : Fin (n + 1)) (i : Fin n), ⌊x i⌋ ≤ a k i ∧ a k i ≤ ⌈x i⌉ := by
    intro k i
    dsimp only [a, b]
    by_cases hle : t (k.1 + 1) ≤ f i
    · simp only [hle, ↓reduceIte]
      have hfpos : 0 < f i := lt_of_lt_of_le (ht_pos_succ k.1) hle
      have hlt : (⌊x i⌋ : ℚ) < x i := by
        dsimp only [f] at hfpos
        linarith
      have hceil : ⌊x i⌋ + 1 ≤ ⌈x i⌉ := by
        have h1 : (⌊x i⌋ : ℚ) < (⌈x i⌉ : ℚ) := lt_of_lt_of_le hlt (Int.le_ceil (x i))
        have h2 : ⌊x i⌋ < ⌈x i⌉ := Int.cast_lt.mp h1
        omega
      exact ⟨by omega, hceil⟩
    · simp only [hle, ↓reduceIte, add_zero]
      exact ⟨le_refl _, Int.floor_le_ceil (x i)⟩
  have hsum_a : ∀ i : Fin n, (∑ k : Fin (n + 1), w k * (a k i : ℚ)) = x i := by
    intro i
    rcases he_surj (f i) (hfS i) with ⟨r, hr⟩
    have hr_lt : r.1 < m - 1 := by
      by_contra hge
      have hreq : r = ⟨m - 1, by omega⟩ := by
        ext
        dsimp only
        omega
      rw [hreq, he_last] at hr
      linarith [hf1 i]
    have hr_le_n1 : r.1 ≤ n + 1 := by omega
    have hiff : ∀ k : Fin (n + 1), t (k.1 + 1) ≤ f i ↔ k.1 < r.1 := by
      intro k
      constructor
      · intro hle
        by_contra hge
        have hrk : r.1 < k.1 + 1 := by omega
        by_cases hk : k.1 + 1 < m
        · have htk : t (k.1 + 1) = e ⟨k.1 + 1, hk⟩ := by
            dsimp only [t]; simp [hk]
          have hlt : e r < e ⟨k.1 + 1, hk⟩ := e.strictMono hrk
          linarith
        · have htk : t (k.1 + 1) = 1 := by
            dsimp only [t]; simp [hk]
          linarith [hf1 i]
      · intro hlt
        have hk : k.1 + 1 < m := by omega
        have htk : t (k.1 + 1) = e ⟨k.1 + 1, hk⟩ := by
          dsimp only [t]; simp [hk]
        rw [htk, ← hr]
        exact e.monotone (by change k.1 + 1 ≤ r.1; omega)
    have hsum_b : (∑ k : Fin (n + 1), w k * (b k i : ℚ)) = f i := by
      have hrewrite :
          (∑ k : Fin (n + 1), w k * (b k i : ℚ)) =
          ∑ k ∈ Finset.range (n + 1), if k < r.1 then t (k + 1) - t k else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => if k < r.1 then t (k + 1) - t k else 0) (n + 1)]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [w, b]
        by_cases hk : k.1 < r.1
        · have hk' : t (k.1 + 1) ≤ f i := (hiff k).mpr hk
          simp [hk, hk']
        · have hk' : ¬ t (k.1 + 1) ≤ f i := fun h => hk ((hiff k).mp h)
          simp [hk, hk']
      rw [hrewrite, ← Finset.sum_filter]
      have hfilt : (Finset.range (n + 1)).filter (fun k => k < r.1) = Finset.range r.1 := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt, htel r.1, ht0, sub_zero]
      dsimp only [t]
      have hr_m : r.1 < m := r.2
      simp only [hr_m, ↓reduceDIte]
      exact hr
    have hsplit :
        (∑ k : Fin (n + 1), w k * (a k i : ℚ)) =
        (∑ k : Fin (n + 1), w k) * (⌊x i⌋ : ℚ) + ∑ k : Fin (n + 1), w k * (b k i : ℚ) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [a]
      push_cast
      ring
    rw [hsplit, hw_sum, one_mul, hsum_b]
    dsimp only [f]
    ring
  refine ⟨w, a, hw_nonneg, hw_sum, ha_bounds, hsum_a, ?_⟩
  intro i j t0
  have hsum_diff :
      (∑ k : Fin (n + 1), w k * ((a k i : ℚ) - (a k j : ℚ) - (t0 : ℚ))) =
      x i - x j - (t0 : ℚ) := by
    have h1 :
        (∑ k : Fin (n + 1), w k * ((a k i : ℚ) - (a k j : ℚ) - (t0 : ℚ))) =
        (∑ k : Fin (n + 1), w k * (a k i : ℚ)) -
        (∑ k : Fin (n + 1), w k * (a k j : ℚ)) -
        (∑ k : Fin (n + 1), w k) * (t0 : ℚ) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, hsum_a i, hsum_a j, hw_sum, one_mul]
  set M : ℤ := ⌊x i⌋ - ⌊x j⌋ - t0
  have hD : x i - x j - (t0 : ℚ) = (M : ℚ) + (f i - f j) := by
    dsimp only [M, f]
    push_cast
    ring
  have hdk : ∀ k : Fin (n + 1),
      (a k i : ℚ) - (a k j : ℚ) - (t0 : ℚ) = (M : ℚ) + ((b k i : ℚ) - (b k j : ℚ)) := by
    intro k
    dsimp only [a, M]
    push_cast
    ring
  by_cases hfg : f j ≤ f i
  · have hb_ge0 : ∀ k : Fin (n + 1), (0 : ℚ) ≤ (b k i : ℚ) - (b k j : ℚ) := by
      intro k
      dsimp only [b]
      by_cases hj : t (k.1 + 1) ≤ f j
      · have hi : t (k.1 + 1) ≤ f i := le_trans hj hfg
        simp [hi, hj]
      · by_cases hi : t (k.1 + 1) ≤ f i <;> simp [hi, hj]
    have hb_le1 : ∀ k : Fin (n + 1), (b k i : ℚ) - (b k j : ℚ) ≤ 1 := by
      intro k
      dsimp only [b]
      by_cases hi : t (k.1 + 1) ≤ f i <;> by_cases hj : t (k.1 + 1) ≤ f j <;> simp [hi, hj]
    by_cases hM : 0 ≤ M
    · have hM_q : (0 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
      have hD_ge : 0 ≤ x i - x j - (t0 : ℚ) := by linarith
      have hterm : ∀ k : Fin (n + 1),
          max (0 : ℚ) ((a k i : ℚ) - (a k j : ℚ) - (t0 : ℚ)) =
          (a k i : ℚ) - (a k j : ℚ) - (t0 : ℚ) := by
        intro k
        exact max_eq_right (by linarith [hdk k, hb_ge0 k])
      rw [max_eq_right hD_ge]
      calc
        (∑ k : Fin (n + 1), w k * max 0 ((a k i : ℚ) - (a k j : ℚ) - (t0 : ℚ)))
            = ∑ k : Fin (n + 1), w k * ((a k i : ℚ) - (a k j : ℚ) - (t0 : ℚ)) := by
              refine Finset.sum_congr rfl fun k _ => by rw [hterm k]
        _ = x i - x j - (t0 : ℚ) := hsum_diff
    · have hM_le : M ≤ -1 := by omega
      have hM_q : (M : ℚ) ≤ -1 := by exact_mod_cast hM_le
      have hD_le : x i - x j - (t0 : ℚ) ≤ 0 := by linarith [hf1 i, hf0 j]
      have hterm : ∀ k : Fin (n + 1),
          max (0 : ℚ) ((a k i : ℚ) - (a k j : ℚ) - (t0 : ℚ)) = 0 := by
        intro k
        exact max_eq_left (by linarith [hdk k, hb_le1 k])
      rw [max_eq_left hD_le]
      trans (∑ k : Fin (n + 1), (0 : ℚ))
      · refine Finset.sum_congr rfl fun k _ => by rw [hterm k, mul_zero]
      · simp
  · have hfg' : f i < f j := lt_of_not_ge hfg
    have hb_le0 : ∀ k : Fin (n + 1), (b k i : ℚ) - (b k j : ℚ) ≤ 0 := by
      intro k
      dsimp only [b]
      by_cases hi : t (k.1 + 1) ≤ f i
      · have hj : t (k.1 + 1) ≤ f j := le_trans hi (le_of_lt hfg')
        simp [hi, hj]
      · by_cases hj : t (k.1 + 1) ≤ f j <;> simp [hi, hj]
    have hb_ge_neg1 : ∀ k : Fin (n + 1), (-1 : ℚ) ≤ (b k i : ℚ) - (b k j : ℚ) := by
      intro k
      dsimp only [b]
      by_cases hi : t (k.1 + 1) ≤ f i <;> by_cases hj : t (k.1 + 1) ≤ f j <;> simp [hi, hj]
    by_cases hM : 1 ≤ M
    · have hM_q : (1 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
      have hD_ge : 0 ≤ x i - x j - (t0 : ℚ) := by linarith [hf0 i, hf1 j]
      have hterm : ∀ k : Fin (n + 1),
          max (0 : ℚ) ((a k i : ℚ) - (a k j : ℚ) - (t0 : ℚ)) =
          (a k i : ℚ) - (a k j : ℚ) - (t0 : ℚ) := by
        intro k
        exact max_eq_right (by linarith [hdk k, hb_ge_neg1 k])
      rw [max_eq_right hD_ge]
      calc
        (∑ k : Fin (n + 1), w k * max 0 ((a k i : ℚ) - (a k j : ℚ) - (t0 : ℚ)))
            = ∑ k : Fin (n + 1), w k * ((a k i : ℚ) - (a k j : ℚ) - (t0 : ℚ)) := by
              refine Finset.sum_congr rfl fun k _ => by rw [hterm k]
        _ = x i - x j - (t0 : ℚ) := hsum_diff
    · have hM_le : M ≤ 0 := by omega
      have hM_q : (M : ℚ) ≤ 0 := by exact_mod_cast hM_le
      have hD_le : x i - x j - (t0 : ℚ) ≤ 0 := by linarith
      have hterm : ∀ k : Fin (n + 1),
          max (0 : ℚ) ((a k i : ℚ) - (a k j : ℚ) - (t0 : ℚ)) = 0 := by
        intro k
        exact max_eq_left (by linarith [hdk k, hb_le0 k])
      rw [max_eq_left hD_le]
      trans (∑ k : Fin (n + 1), (0 : ℚ))
      · refine Finset.sum_congr rfl fun k _ => by rw [hterm k, mul_zero]
      · simp
