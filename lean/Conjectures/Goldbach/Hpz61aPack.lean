import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

theorem Conjectures.Goldbach.Hpz61aPack : (by
  classical
  exact
    ∀ (n k q : ℕ) (x : Fin n → ℚ) (Z b u : ℚ),
      2 ≤ k → 0 < b → b ≤ Z → 0 ≤ u → u < b →
      (∀ i, 0 ≤ x i ∧ x i ≤ b) → (∑ i, x i) = (q : ℚ)*b + u →
      (∑ i, (Z-x i)^k) + ((q : ℚ)+1)*Z^k ≤
        (q : ℚ)*(Z-b)^k + (Z-u)^k + (n : ℚ)*Z^k) := by
  classical
  intro n k q x Z b u hk hb hbZ hu hub hx hsum
  have htwo : ∀ (s t δ : ℚ), 0 ≤ s → s ≤ t → t ≤ b → 0 ≤ δ → δ ≤ s → t + δ ≤ b →
      (Z - s) ^ k + (Z - t) ^ k ≤ (Z - (s - δ)) ^ k + (Z - (t + δ)) ^ k := by
    intro s t δ hs hst htb hδ hδs htb'
    set A := Z - t
    set B := Z - s
    have hA_ge : δ ≤ A := by dsimp only [A]; linarith
    have hA_nonneg : 0 ≤ A := by linarith
    have hAB : A ≤ B := by dsimp only [A, B]; linarith
    have hAd : 0 ≤ A - δ := by linarith
    have hB_nonneg : 0 ≤ B := by linarith
    have hBd : 0 ≤ B + δ := by linarith
    have heq1 : Z - (s - δ) = B + δ := by dsimp only [B]; ring
    have heq2 : Z - (t + δ) = A - δ := by dsimp only [A]; ring
    rw [heq1, heq2]
    suffices h : A ^ k - (A - δ) ^ k ≤ (B + δ) ^ k - B ^ k by linarith
    have hdiff : ∀ (X Y : ℚ), X ^ k - Y ^ k =
        (X - Y) * ∑ j ∈ Finset.range k, X ^ j * Y ^ (k - 1 - j) := by
      intro X Y
      have h := geom_sum₂_mul X Y k
      linarith [h]
    rw [hdiff A (A - δ), hdiff (B + δ) B]
    have hs1 : A - (A - δ) = δ := by ring
    have hs2 : B + δ - B = δ := by ring
    rw [hs1, hs2]
    apply mul_le_mul_of_nonneg_left _ hδ
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : A ^ j ≤ (B + δ) ^ j := pow_le_pow_left₀ hA_nonneg (by linarith) j
    have h2 : (A - δ) ^ (k - 1 - j) ≤ B ^ (k - 1 - j) :=
      pow_le_pow_left₀ hAd (by linarith) (k - 1 - j)
    exact mul_le_mul h1 h2 (pow_nonneg hAd _) (pow_nonneg hBd _)
  let interior : (Fin n → ℚ) → Finset (Fin n) := fun y =>
    Finset.univ.filter (fun i => 0 < y i ∧ y i < b)
  suffices hind : ∀ r : ℕ, ∀ y : Fin n → ℚ, (interior y).card = r →
      (∀ i, 0 ≤ y i ∧ y i ≤ b) → (∑ i, y i) = (q : ℚ) * b + u →
      (∑ i, (Z - y i) ^ k) + ((q : ℚ) + 1) * Z ^ k ≤
        (q : ℚ) * (Z - b) ^ k + (Z - u) ^ k + (n : ℚ) * Z ^ k by
    exact hind (interior x).card x rfl hx hsum
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro y hr hy hysum
    by_cases hr2 : 2 ≤ r
    · have hlt1 : 1 < (interior y).card := by omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hlt1
      have hi_prop := (Finset.mem_filter.mp hi).2
      have hj_prop := (Finset.mem_filter.mp hj).2
      have hstep : ∀ (i₀ j₀ : Fin n), i₀ ≠ j₀ →
          0 < y i₀ → y i₀ < b → 0 < y j₀ → y j₀ < b → y i₀ ≤ y j₀ →
          (∑ i, (Z - y i) ^ k) + ((q : ℚ) + 1) * Z ^ k ≤
            (q : ℚ) * (Z - b) ^ k + (Z - u) ^ k + (n : ℚ) * Z ^ k := by
        intro i₀ j₀ hne hi0p hi0b hj0p hj0b hle
        let δ : ℚ := min (y i₀) (b - y j₀)
        have hδ_pos : 0 < δ := lt_min hi0p (by linarith)
        have hδ_le1 : δ ≤ y i₀ := min_le_left _ _
        have hδ_le2 : δ ≤ b - y j₀ := min_le_right _ _
        let y' : Fin n → ℚ := fun t =>
          if t = i₀ then y i₀ - δ else if t = j₀ then y j₀ + δ else y t
        have hy' : ∀ t, 0 ≤ y' t ∧ y' t ≤ b := by
          intro t
          dsimp only [y']
          split_ifs with h1 h2
          · constructor <;> linarith
          · constructor <;> linarith
          · exact hy t
        have hy'_sum : ∑ t, y' t = (q : ℚ) * b + u := by
          rw [← hysum]
          have hpair : ∑ t : Fin n, y' t - ∑ t : Fin n, y t = 0 := by
            rw [← Finset.sum_sub_distrib]
            have hsub : ∀ t ∈ (Finset.univ : Finset (Fin n)),
                y' t - y t = (if t = i₀ then -δ else 0) + (if t = j₀ then δ else 0) := by
              intro t _
              dsimp only [y']
              by_cases h1 : t = i₀
              · subst h1; simp [hne]
              · by_cases h2 : t = j₀
                · subst h2; simp [h1]
                · simp [h1, h2]
            rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib]
            simp
          linarith
        have hpow_le : ∑ t, (Z - y t) ^ k ≤ ∑ t, (Z - y' t) ^ k := by
          have hpair : ∑ t : Fin n, (Z - y' t) ^ k - ∑ t : Fin n, (Z - y t) ^ k =
              ((Z - (y i₀ - δ)) ^ k + (Z - (y j₀ + δ)) ^ k) - ((Z - y i₀) ^ k + (Z - y j₀) ^ k) := by
            rw [← Finset.sum_sub_distrib]
            have hsub : ∀ t ∈ (Finset.univ : Finset (Fin n)),
                (Z - y' t) ^ k - (Z - y t) ^ k =
                (if t = i₀ then (Z - (y i₀ - δ)) ^ k - (Z - y i₀) ^ k else 0) +
                (if t = j₀ then (Z - (y j₀ + δ)) ^ k - (Z - y j₀) ^ k else 0) := by
              intro t _
              dsimp only [y']
              by_cases h1 : t = i₀
              · subst h1; simp [hne]
              · by_cases h2 : t = j₀
                · subst h2; simp [h1]
                · simp [h1, h2]
            rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib]
            simp
            ring
          have h2 := htwo (y i₀) (y j₀) δ hi0p.le hle hj0b.le hδ_pos.le hδ_le1 (by linarith)
          linarith
        have hint_sub : interior y' ⊂ interior y := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro t ht
            simp only [interior, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
            dsimp only [y'] at ht
            split_ifs at ht with h1 h2
            · subst h1; exact ⟨hi0p, hi0b⟩
            · subst h2; exact ⟨hj0p, hj0b⟩
            · exact ht
          · intro heq
            rcases min_cases (y i₀) (b - y j₀) with ⟨hδ1, _⟩ | ⟨hδ2, _⟩
            · have hi0_in : i₀ ∈ interior y' := heq.symm ▸ (by simp [interior, hi0p, hi0b])
              have hval := (Finset.mem_filter.mp hi0_in).2.1
              dsimp only [y'] at hval
              simp [δ, hδ1] at hval
            · have hj0_in : j₀ ∈ interior y' := heq.symm ▸ (by simp [interior, hj0p, hj0b])
              have hval := (Finset.mem_filter.mp hj0_in).2.2
              dsimp only [y'] at hval
              simp [hne.symm, δ, hδ2] at hval
        have hr' : (interior y').card < r := hr ▸ Finset.card_lt_card hint_sub
        have hih := ih (interior y').card hr' y' rfl hy' hy'_sum
        linarith
      rcases le_total (y i) (y j) with hle | hle
      · exact hstep i j hij hi_prop.1 hi_prop.2 hj_prop.1 hj_prop.2 hle
      · exact hstep j i hij.symm hj_prop.1 hj_prop.2 hi_prop.1 hi_prop.2 hle
    · have hr1 : (interior y).card ≤ 1 := by omega
      let Q := Finset.univ.filter (fun i : Fin n => y i = b)
      let O := Finset.univ.filter (fun i : Fin n => y i = 0)
      have hpart : ∀ i : Fin n, i ∈ Q ∨ i ∈ interior y ∨ i ∈ O := by
        intro i
        have h1 := (hy i).1
        have h2 := (hy i).2
        by_cases hb' : y i = b
        · exact Or.inl (by simp [Q, hb'])
        · by_cases h0' : y i = 0
          · exact Or.inr (Or.inr (by simp [O, h0']))
          · exact Or.inr (Or.inl (by simp [interior, lt_of_le_of_ne h1 (Ne.symm h0'), lt_of_le_of_ne h2 hb']))
      have hdisj_QI : Disjoint Q (interior y) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have a1 := (Finset.mem_filter.mp h1).2
        have a2 := (Finset.mem_filter.mp h2).2.2
        linarith
      have hdisj_QO : Disjoint Q O := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have a1 := (Finset.mem_filter.mp h1).2
        have a2 := (Finset.mem_filter.mp h2).2
        linarith
      have hdisj_IO : Disjoint (interior y) O := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have a1 := (Finset.mem_filter.mp h1).2.1
        have a2 := (Finset.mem_filter.mp h2).2
        linarith
      have huniv : Q ∪ interior y ∪ O = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        rcases hpart i with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      have hcard_tot : Q.card + (interior y).card + O.card = n := by
        have h1 : (Q ∪ interior y ∪ O).card = Q.card + (interior y).card + O.card := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_QO, hdisj_IO⟩),
            Finset.card_union_of_disjoint hdisj_QI]
        rw [huniv, Finset.card_univ, Fintype.card_fin] at h1
        exact h1.symm
      have hsum_split : ∑ i : Fin n, y i = (Q.card : ℚ) * b + ∑ i ∈ interior y, y i := by
        rw [← huniv,
          Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_QO, hdisj_IO⟩),
          Finset.sum_union hdisj_QI]
        have hQ : ∑ i ∈ Q, y i = (Q.card : ℚ) * b := by
          rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2,
            Finset.sum_const, nsmul_eq_mul]
        have hO : ∑ i ∈ O, y i = 0 :=
          Finset.sum_eq_zero fun i hi => (Finset.mem_filter.mp hi).2
        rw [hQ, hO, add_zero]
      have hpow_split : ∑ i : Fin n, (Z - y i) ^ k =
          (Q.card : ℚ) * (Z - b) ^ k + (∑ i ∈ interior y, (Z - y i) ^ k) + (O.card : ℚ) * Z ^ k := by
        rw [← huniv,
          Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_QO, hdisj_IO⟩),
          Finset.sum_union hdisj_QI]
        have hQ : ∑ i ∈ Q, (Z - y i) ^ k = (Q.card : ℚ) * (Z - b) ^ k := by
          rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2],
            Finset.sum_const, nsmul_eq_mul]
        have hO : ∑ i ∈ O, (Z - y i) ^ k = (O.card : ℚ) * Z ^ k := by
          rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2, sub_zero],
            Finset.sum_const, nsmul_eq_mul]
        rw [hQ, hO]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr1 with h0 | h1
      · have hemp : interior y = ∅ := Finset.card_eq_zero.mp h0
        rw [hemp, Finset.sum_empty, add_zero] at hsum_split
        have hQeq : Q.card = q ∧ u = 0 := by
          have h1' : (Q.card : ℚ) * b = (q : ℚ) * b + u := hsum_split.symm.trans hysum
          by_cases hlt : Q.card < q
          · have hq1 : ((Q.card : ℚ) + 1) ≤ (q : ℚ) := by exact_mod_cast hlt
            nlinarith
          · by_cases hgt : q < Q.card
            · have hq1 : ((q : ℚ) + 1) ≤ (Q.card : ℚ) := by exact_mod_cast hgt
              nlinarith
            · have heq : Q.card = q := by omega
              rw [heq] at h1'
              exact ⟨heq, by linarith⟩
        rw [hemp, Finset.sum_empty, add_zero] at hpow_split
        rw [hpow_split, hQeq.1, hQeq.2, sub_zero]
        have hOcard : (O.card : ℚ) + (q : ℚ) = (n : ℚ) := by
          have : Q.card + O.card = n := by omega
          rw [hQeq.1] at this
          exact_mod_cast (by omega : O.card + q = n)
        rw [← hOcard]
        ring_nf
        exact le_rfl
      · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
        have hi₀_mem : i₀ ∈ interior y := hi₀ ▸ Finset.mem_singleton_self i₀
        have hi₀_prop := (Finset.mem_filter.mp hi₀_mem).2
        rw [hi₀, Finset.sum_singleton] at hsum_split hpow_split
        have hQeq : Q.card = q ∧ y i₀ = u := by
          have h1' : (Q.card : ℚ) * b + y i₀ = (q : ℚ) * b + u := hsum_split.symm.trans hysum
          by_cases hlt : Q.card < q
          · have hq1 : ((Q.card : ℚ) + 1) ≤ (q : ℚ) := by exact_mod_cast hlt
            nlinarith [hi₀_prop.2]
          · by_cases hgt : q < Q.card
            · have hq1 : ((q : ℚ) + 1) ≤ (Q.card : ℚ) := by exact_mod_cast hgt
              nlinarith [hi₀_prop.1]
            · have heq : Q.card = q := by omega
              rw [heq] at h1'
              exact ⟨heq, by linarith⟩
        rw [hpow_split, hQeq.1, hQeq.2]
        have hOcard : (O.card : ℚ) + (q : ℚ) + 1 = (n : ℚ) := by
          have : Q.card + 1 + O.card = n := by omega
          rw [hQeq.1] at this
          exact_mod_cast (by omega : O.card + q + 1 = n)
        rw [← hOcard]
        ring_nf
        exact le_rfl
