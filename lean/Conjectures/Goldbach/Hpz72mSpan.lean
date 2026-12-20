import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

private def Cfun (q : ℚ) (l : ℕ) : ℚ :=
  ∑ t ∈ Finset.range l, q ^ (min t (l - t))

private lemma Cfun_succ_sub (q : ℚ) (l : ℕ) :
    Cfun q (l + 1) - Cfun q l = q ^ ((l + 1) / 2) := by
  dsimp only [Cfun]
  cases l with
  | zero =>
    simp
  | succ m =>
    set l := m + 1
    set k := (l + 1) / 2
    have hkl : k ≤ l := by dsimp only [k, l]; omega
    have hsplit1 : Finset.range l = Finset.range k ∪ Finset.Ico k l := by
      ext t
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj1 : Disjoint (Finset.range k) (Finset.Ico k l) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rw [Finset.mem_range] at ht1
      rw [Finset.mem_Ico] at ht2
      omega
    have hsplit2 : Finset.range (l + 1) = Finset.range (k + 1) ∪ Finset.Ico (k + 1) (l + 1) := by
      ext t
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj2 : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) (l + 1)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rw [Finset.mem_range] at ht1
      rw [Finset.mem_Ico] at ht2
      omega
    have hlow1 : (∑ t ∈ Finset.range k, q ^ (min t (l - t))) = ∑ t ∈ Finset.range k, q ^ t := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      have hmin : min t (l - t) = t := by dsimp only [k, l] at ht ⊢; omega
      rw [hmin]
    have hlow2 : (∑ t ∈ Finset.range (k + 1), q ^ (min t (l + 1 - t))) =
        (∑ t ∈ Finset.range k, q ^ t) + q ^ k := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.mem_range] at ht
        have hmin : min t (l + 1 - t) = t := by dsimp only [k, l] at ht ⊢; omega
        rw [hmin]
      · have hmin : min k (l + 1 - k) = k := by dsimp only [k, l]; omega
        rw [hmin]
    have hhi1 : (∑ t ∈ Finset.Ico k l, q ^ (min t (l - t))) = ∑ t ∈ Finset.Ico k l, q ^ (l - t) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_Ico] at ht
      have hmin : min t (l - t) = l - t := by dsimp only [k, l] at ht ⊢; omega
      rw [hmin]
    have hhi2 : (∑ t ∈ Finset.Ico (k + 1) (l + 1), q ^ (min t (l + 1 - t))) =
        ∑ u ∈ Finset.Ico k l, q ^ (l - u) := by
      have himg : Finset.Ico (k + 1) (l + 1) = (Finset.Ico k l).image (fun u => u + 1) := by
        ext t
        simp only [Finset.mem_Ico, Finset.mem_image]
        constructor
        · intro ht
          exact ⟨t - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨u, hu, rfl⟩
          omega
      rw [himg, Finset.sum_image (fun u1 _ u2 _ h => by omega)]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mem_Ico] at hu
      have hmin : min (u + 1) (l + 1 - (u + 1)) = l - u := by dsimp only [k, l] at hu ⊢; omega
      rw [hmin]
    rw [hsplit2, Finset.sum_union hdisj2, hlow2, hhi2,
      hsplit1, Finset.sum_union hdisj1, hlow1, hhi1]
    ring

private lemma Cfun_concave {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Cfun q (a - 1) + Cfun q (b + 1) ≤ Cfun q a + Cfun q b := by
  have h1 := Cfun_succ_sub q b
  have h2 := Cfun_succ_sub q (a - 1)
  have ha_eq : a - 1 + 1 = a := by omega
  rw [ha_eq] at h2
  have hexp : a / 2 ≤ (b + 1) / 2 := by omega
  have hpow : q ^ ((b + 1) / 2) ≤ q ^ (a / 2) :=
    pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) hexp
  linarith

private lemma Cfun_sum_min {n c d h b : ℕ} {q : ℚ}
    (hh : h < n) (hb : b < c) (hq0 : 0 < q) (hq1 : q < 1)
    (l : Fin n → ℕ) (hl_bnd : ∀ i, d ≤ l i ∧ l i ≤ d + c)
    (hl_sum : (∑ i : Fin n, l i) = n * d + h * c + b) :
    (h : ℚ) * Cfun q (d + c) + Cfun q (d + b) + ((n - h - 1 : ℕ) : ℚ) * Cfun q d ≤
      ∑ i : Fin n, Cfun q (l i) := by
  classical
  have hsq_le : ∀ g : Fin n → ℕ, (∀ i, d ≤ g i ∧ g i ≤ d + c) →
      (∑ i : Fin n, (g i) ^ 2) ≤ n * (d + c) ^ 2 := by
    intro g hg
    calc
      (∑ i : Fin n, (g i) ^ 2) ≤ ∑ _ : Fin n, (d + c) ^ 2 :=
        Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (hg i).2 2
      _ = n * (d + c) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  suffices hgen : ∀ M : ℕ, ∀ g : Fin n → ℕ,
      (∀ i, d ≤ g i ∧ g i ≤ d + c) →
      (∑ i : Fin n, g i) = n * d + h * c + b →
      n * (d + c) ^ 2 - (∑ i : Fin n, (g i) ^ 2) = M →
      (h : ℚ) * Cfun q (d + c) + Cfun q (d + b) + ((n - h - 1 : ℕ) : ℚ) * Cfun q d ≤
        ∑ i : Fin n, Cfun q (g i) by
    exact hgen (n * (d + c) ^ 2 - ∑ i : Fin n, (l i) ^ 2) l hl_bnd hl_sum rfl
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro g hg_bnd hg_sum hM_eq
    let Smid : Finset (Fin n) := Finset.univ.filter fun i => d < g i ∧ g i < d + c
    by_cases hmid_ge2 : 2 ≤ Smid.card
    · rcases Finset.one_lt_card.mp (by omega : 1 < Smid.card) with ⟨i0, hi0, j0, hj0, hij0⟩
      have hi0_p := (Finset.mem_filter.mp hi0).2
      have hj0_p := (Finset.mem_filter.mp hj0).2
      have hswap : ∀ i j : Fin n, i ≠ j → d < g i → g i ≤ g j → g j < d + c →
          (h : ℚ) * Cfun q (d + c) + Cfun q (d + b) + ((n - h - 1 : ℕ) : ℚ) * Cfun q d ≤
            ∑ k : Fin n, Cfun q (g k) := by
        intro i j hij hdi hle hjd
        let g' : Fin n → ℕ := Function.update (Function.update g i (g i - 1)) j (g j + 1)
        have hg'_i : g' i = g i - 1 := by
          dsimp only [g']
          rw [Function.update_of_ne hij, Function.update_self]
        have hg'_j : g' j = g j + 1 := by
          dsimp only [g']
          rw [Function.update_self]
        have hg'_other : ∀ k : Fin n, k ≠ i → k ≠ j → g' k = g k := by
          intro k hki hkj
          dsimp only [g']
          rw [Function.update_of_ne hkj, Function.update_of_ne hki]
        have hg'_bnd : ∀ k : Fin n, d ≤ g' k ∧ g' k ≤ d + c := by
          intro k
          by_cases hkj : k = j
          · subst hkj; rw [hg'_j]; omega
          · by_cases hki : k = i
            · subst hki; rw [hg'_i]; omega
            · rw [hg'_other k hki hkj]; exact hg_bnd k
        have hpair_sum : ∀ {β : Type} [AddCommMonoid β] (F : ℕ → β),
            (∑ k : Fin n, F (g' k)) =
            F (g i - 1) + F (g j + 1) + ∑ k ∈ (Finset.univ.erase i).erase j, F (g k) := by
          intro β _ F
          have hj_mem : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
            Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ hj_mem, hg'_i, hg'_j]
          have hrest : (∑ k ∈ (Finset.univ.erase i).erase j, F (g' k)) =
              ∑ k ∈ (Finset.univ.erase i).erase j, F (g k) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            rw [hg'_other k hki hkj]
          rw [hrest, add_assoc]
        have hpair_orig : ∀ {β : Type} [AddCommMonoid β] (F : ℕ → β),
            (∑ k : Fin n, F (g k)) =
            F (g i) + F (g j) + ∑ k ∈ (Finset.univ.erase i).erase j, F (g k) := by
          intro β _ F
          have hj_mem : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
            Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ hj_mem, add_assoc]
        have hg'_sum : (∑ k : Fin n, g' k) = n * d + h * c + b := by
          have h1 := hpair_sum (fun x : ℕ => x)
          have h2 := hpair_orig (fun x : ℕ => x)
          omega
        have hsq_strict : (∑ k : Fin n, (g k) ^ 2) < ∑ k : Fin n, (g' k) ^ 2 := by
          rw [hpair_sum (fun x => x ^ 2), hpair_orig (fun x => x ^ 2)]
          have hinc : (g i) ^ 2 + (g j) ^ 2 < (g i - 1) ^ 2 + (g j + 1) ^ 2 := by
            have ha1 : g i = (g i - 1) + 1 := by omega
            set a0 := g i - 1
            have hle0 : a0 < g j := by omega
            rw [ha1]
            nlinarith
          omega
        have hsq_g' := hsq_le g' hg'_bnd
        set M' := n * (d + c) ^ 2 - ∑ k : Fin n, (g' k) ^ 2
        have hM'_lt : M' < M := by omega
        have hih := ih M' hM'_lt g' hg'_bnd hg'_sum rfl
        have hC_le : (∑ k : Fin n, Cfun q (g' k)) ≤ ∑ k : Fin n, Cfun q (g k) := by
          rw [hpair_sum (Cfun q), hpair_orig (Cfun q)]
          have hc := Cfun_concave hq0 hq1 (by omega : 1 ≤ g i) hle
          linarith
        linarith
      by_cases hle : g i0 ≤ g j0
      · exact hswap i0 j0 hij0 hi0_p.1 hle hj0_p.2
      · exact hswap j0 i0 hij0.symm hj0_p.1 (by omega) hi0_p.2
    · let Shi : Finset (Fin n) := Finset.univ.filter fun i => g i = d + c
      let Slo : Finset (Fin n) := Finset.univ.filter fun i => g i = d
      have hdisj1 : Disjoint Shi Smid := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        have a1 := (Finset.mem_filter.mp h1).2
        have a2 := (Finset.mem_filter.mp h2).2
        omega
      have hdisj2 : Disjoint (Shi ∪ Smid) Slo := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        have a2 := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h1a | h1b
        · have a1 := (Finset.mem_filter.mp h1a).2; omega
        · have a1 := (Finset.mem_filter.mp h1b).2; omega
      have hunion : (Shi ∪ Smid) ∪ Slo = Finset.univ := by
        ext i
        simp only [Shi, Smid, Slo, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        have hbnd := hg_bnd i
        omega
      have hcard_total : Shi.card + Smid.card + Slo.card = n := by
        have h1 : ((Shi ∪ Smid) ∪ Slo).card = n := by rw [hunion, Finset.card_univ, Fintype.card_fin]
        rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1] at h1
        exact h1
      have hsum_split : ∀ {β : Type} [AddCommMonoid β] (F : ℕ → β),
          (∑ i : Fin n, F (g i)) =
          Shi.card • F (d + c) + (∑ i ∈ Smid, F (g i)) + Slo.card • F d := by
        intro β _ F
        rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
        have h1 : (∑ i ∈ Shi, F (g i)) = Shi.card • F (d + c) := by
          rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const]
        have h2 : (∑ i ∈ Slo, F (g i)) = Slo.card • F d := by
          rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const]
        rw [h1, h2]
      by_cases hmid0 : Smid.card = 0
      · have hSmid_empty : Smid = ∅ := Finset.card_eq_zero.mp hmid0
        have hsum_nat := hsum_split (fun x : ℕ => x)
        rw [hSmid_empty, Finset.sum_empty, add_zero, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul] at hsum_nat
        have heq_mul : Shi.card * c = h * c + b := by
          have htot : Shi.card * (d + c) + Slo.card * d = n * d + Shi.card * c := by
            have : Shi.card + Slo.card = n := by omega
            calc
              Shi.card * (d + c) + Slo.card * d = (Shi.card + Slo.card) * d + Shi.card * c := by ring
              _ = n * d + Shi.card * c := by rw [this]
          omega
        have hb0 : b = 0 := by
          have hmod : (Shi.card * c) % c = (h * c + b) % c := congrArg (· % c) heq_mul
          rw [Nat.mul_mod_left, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb] at hmod
          exact hmod.symm
        have hShi_eq : Shi.card = h := by
          have hc_pos : 0 < c := by omega
          have h1 : Shi.card * c = h * c := by omega
          exact Nat.eq_of_mul_eq_mul_right hc_pos h1
        have hSlo_eq : Slo.card = (n - h - 1) + 1 := by omega
        have hC_nat := hsum_split (Cfun q)
        rw [hSmid_empty, Finset.sum_empty, add_zero, hShi_eq, hSlo_eq,
          nsmul_eq_mul, nsmul_eq_mul] at hC_nat
        push_cast at hC_nat
        rw [hb0, add_zero]
        linarith
      · have hmid1 : Smid.card = 1 := by omega
        rcases Finset.card_eq_one.mp hmid1 with ⟨i0, hi0_eq⟩
        have hi0_p : d < g i0 ∧ g i0 < d + c := by
          have hmem : i0 ∈ Smid := by rw [hi0_eq]; exact Finset.mem_singleton_self i0
          exact (Finset.mem_filter.mp hmem).2
        set b' := g i0 - d
        have hb'_lt : b' < c := by omega
        have hsum_nat := hsum_split (fun x : ℕ => x)
        rw [hi0_eq, Finset.sum_singleton, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul] at hsum_nat
        have heq_mul : Shi.card * c + b' = h * c + b := by
          have htot : Shi.card * (d + c) + g i0 + Slo.card * d = n * d + Shi.card * c + b' := by
            have h1 : Shi.card + 1 + Slo.card = n := by omega
            have h2 : g i0 = d + b' := by omega
            rw [h2]
            calc
              Shi.card * (d + c) + (d + b') + Slo.card * d
                  = (Shi.card + 1 + Slo.card) * d + Shi.card * c + b' := by ring
              _ = n * d + Shi.card * c + b' := by rw [h1]
          omega
        have hb_eq : b' = b := by
          have hmod : (Shi.card * c + b') % c = (h * c + b) % c := congrArg (· % c) heq_mul
          rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt hb'_lt, Nat.mod_eq_of_lt hb] at hmod
          exact hmod
        have hShi_eq : Shi.card = h := by
          have hc_pos : 0 < c := by omega
          have h1 : Shi.card * c = h * c := by omega
          exact Nat.eq_of_mul_eq_mul_right hc_pos h1
        have hSlo_eq : Slo.card = n - h - 1 := by omega
        have hgi0_eq : g i0 = d + b := by omega
        have hC_nat := hsum_split (Cfun q)
        rw [hi0_eq, Finset.sum_singleton, hShi_eq, hSlo_eq, hgi0_eq,
          nsmul_eq_mul, nsmul_eq_mul] at hC_nat
        linarith

theorem Conjectures.Goldbach.Hpz72mSpan : (by
  classical
  exact
    ∀ (n c d h b : ℕ) (q : ℚ),
      0 < d → h < n → b < c → 0 < q → q < 1 →
      let L := n*d+h*c+b
      let C := fun l : ℕ => ∑ t ∈ Finset.range l, q^(min t (l-t))
      let ok := fun (p : ℕ → ℕ) (f : ℕ → ℚ) =>
        p 0 = 0 ∧ p n = L ∧
        (∀ i < n, p i+d ≤ p (i+1) ∧ p (i+1) ≤ p i+d+c) ∧
        (∀ i ≤ n, 1 ≤ f (p i)) ∧
        ∀ t < L, q*f t ≤ f (t+1) ∧ q*f (t+1) ≤ f t
      IsLeast {s : ℚ | ∃ p f, ok p f ∧ s = ∑ t ∈ Finset.range (L+1), f t}
        (1 + (h:ℚ)*C (d+c) + C (d+b) + ((n-h-1:ℕ):ℚ)*C d)) := by
  classical
  intro n c d h b q hd hh hb hq0 hq1
  dsimp only
  set L : ℕ := n * d + h * c + b
  have hC_eq : ∀ l, (∑ t ∈ Finset.range l, q ^ (min t (l - t))) = Cfun q l := fun _ => rfl
  constructor
  · let lstar : ℕ → ℕ := fun i => if i < h then d + c else if i = h then d + b else d
    let p : ℕ → ℕ := fun k => ∑ i ∈ Finset.range k, lstar i
    have hp0 : p 0 = 0 := by simp [p]
    have hp_step : ∀ i, p (i + 1) = p i + lstar i := fun i => Finset.sum_range_succ lstar i
    have hpn : p n = L := by
      have hsplit : Finset.range n = Finset.range h ∪ insert h (Finset.Ico (h + 1) n) := by
        ext i
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]
        omega
      have hdisj1 : Disjoint (Finset.range h) (insert h (Finset.Ico (h + 1) n)) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        rw [Finset.mem_range] at h1
        simp only [Finset.mem_insert, Finset.mem_Ico] at h2
        omega
      have hnot : h ∉ Finset.Ico (h + 1) n := by simp
      dsimp only [p]
      rw [hsplit, Finset.sum_union hdisj1, Finset.sum_insert hnot]
      have h1 : (∑ i ∈ Finset.range h, lstar i) = h * (d + c) := by
        have hc : (∑ i ∈ Finset.range h, lstar i) = ∑ _ ∈ Finset.range h, (d + c) :=
          Finset.sum_congr rfl fun i hi => by
            have hi' : i < h := Finset.mem_range.mp hi
            dsimp only [lstar]; simp [hi']
        rw [hc, Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
      have h2 : lstar h = d + b := by dsimp only [lstar]; simp
      have h3 : (∑ i ∈ Finset.Ico (h + 1) n, lstar i) = (n - h - 1) * d := by
        have hc : (∑ i ∈ Finset.Ico (h + 1) n, lstar i) = ∑ _ ∈ Finset.Ico (h + 1) n, d :=
          Finset.sum_congr rfl fun i hi => by
            have hi' := Finset.mem_Ico.mp hi
            have h1' : ¬ i < h := by omega
            have h2' : ¬ i = h := by omega
            dsimp only [lstar]; simp [h1', h2']
        rw [hc, Finset.sum_const, Nat.card_Ico, Nat.nsmul_eq_mul]
        have : n - (h + 1) = n - h - 1 := by omega
        rw [this]
      rw [h1, h2, h3]
      dsimp only [L]
      have hn_eq : h + 1 + (n - h - 1) = n := by omega
      calc
        h * (d + c) + (d + b + (n - h - 1) * d)
            = (h + 1 + (n - h - 1)) * d + h * c + b := by ring
        _ = n * d + h * c + b := by rw [hn_eq]
    have hp_strict : StrictMono p := strictMono_nat_of_lt_succ fun i => by
      rw [hp_step i]
      dsimp only [lstar]
      split_ifs <;> omega
    have hidx_ex : ∀ t < L, ∃ i < n, p i ≤ t ∧ t < p (i + 1) := by
      intro t ht
      have hex : ∃ k ≤ n, t < p k := ⟨n, le_refl n, by rw [hpn]; exact ht⟩
      set k := Nat.find hex
      have hk_spec : k ≤ n ∧ t < p k := Nat.find_spec hex
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        have := hk_spec.2
        rw [hk0, hp0] at this
        omega
      refine ⟨k - 1, by omega, ?_, ?_⟩
      · by_contra hlt
        have hlt' : t < p (k - 1) := by omega
        have hle := Nat.find_min' hex ⟨by omega, hlt'⟩
        omega
      · have : k - 1 + 1 = k := by omega
        rw [this]
        exact hk_spec.2
    let f : ℕ → ℚ := fun t =>
      if ht : t < L then
        let i := Classical.choose (hidx_ex t ht)
        q ^ (min (t - p i) (p (i + 1) - t))
      else 1
    have hf_val : ∀ i < n, ∀ k < lstar i, f (p i + k) = q ^ (min k (lstar i - k)) := by
      intro i hi k hk
      have ht_lt : p i + k < L := by
        have h1 : p i + k < p (i + 1) := by rw [hp_step i]; omega
        have h2 : p (i + 1) ≤ p n := hp_strict.monotone (by omega)
        rw [hpn] at h2
        omega
      dsimp only [f]
      simp only [ht_lt, ↓reduceDIte]
      set j := Classical.choose (hidx_ex (p i + k) ht_lt)
      have hj_spec : j < n ∧ p j ≤ p i + k ∧ p i + k < p (j + 1) :=
        Classical.choose_spec (hidx_ex (p i + k) ht_lt)
      have hji : j = i := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : p (j + 1) ≤ p i := hp_strict.monotone (by omega)
          have h2 := hj_spec.2.2
          omega
        · have h1 : p (i + 1) ≤ p j := hp_strict.monotone (by omega)
          have h2 := hj_spec.2.1
          rw [hp_step i] at h1
          omega
      rw [hji, hp_step i]
      congr 1
      omega
    have hf_at_p : ∀ i ≤ n, f (p i) = 1 := by
      intro i hi
      by_cases hin : i = n
      · rw [hin, hpn]
        dsimp only [f]
        simp
      · have hi' : i < n := by omega
        have hl_pos : 0 < lstar i := by dsimp only [lstar]; split_ifs <;> omega
        simpa using hf_val i hi' 0 hl_pos
    refine ⟨p, f, ⟨hp0, hpn, ?_, ?_, ?_⟩, ?_⟩
    · intro i _
      rw [hp_step i]
      dsimp only [lstar]
      split_ifs <;> omega
    · intro i hi
      rw [hf_at_p i hi]
    · intro t ht
      rcases hidx_ex t ht with ⟨i, hi, hle, hlt⟩
      set k := t - p i
      have ht_eq : t = p i + k := by omega
      have hk_lt : k < lstar i := by rw [hp_step i] at hlt; omega
      have hft : f t = q ^ (min k (lstar i - k)) := by rw [ht_eq]; exact hf_val i hi k hk_lt
      have hft1 : f (t + 1) = q ^ (min (k + 1) (lstar i - (k + 1))) := by
        by_cases hlast : k + 1 = lstar i
        · have ht1_eq : t + 1 = p (i + 1) := by rw [hp_step i]; omega
          rw [ht1_eq, hf_at_p (i + 1) (by omega), hlast, Nat.sub_self, min_eq_right (Nat.zero_le _),
            pow_zero]
        · have hk1_lt : k + 1 < lstar i := by omega
          have ht1_eq : t + 1 = p i + (k + 1) := by omega
          rw [ht1_eq]
          exact hf_val i hi (k + 1) hk1_lt
      rw [hft, hft1]
      set e1 := min k (lstar i - k)
      set e2 := min (k + 1) (lstar i - (k + 1))
      have hdiff1 : e2 ≤ e1 + 1 := by dsimp only [e1, e2]; omega
      have hdiff2 : e1 ≤ e2 + 1 := by dsimp only [e1, e2]; omega
      constructor
      · calc
          q * q ^ e1 = q ^ (e1 + 1) := by rw [pow_succ']
          _ ≤ q ^ e2 := pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) hdiff1
      · calc
          q * q ^ e2 = q ^ (e2 + 1) := by rw [pow_succ']
          _ ≤ q ^ e1 := pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) hdiff2
    · rw [Finset.sum_range_succ, ← hpn, hf_at_p n (le_refl n)]
      have hpart : ∀ k : ℕ, k ≤ n → (∑ t ∈ Finset.range (p k), f t) = ∑ i ∈ Finset.range k, Cfun q (lstar i) := by
        intro k
        induction k with
        | zero =>
          intro _
          simp [hp0]
        | succ k ih =>
          intro hk
          rw [hp_step k, Finset.sum_range_add, Finset.sum_range_succ, ih (by omega)]
          congr 1
          dsimp only [Cfun]
          refine Finset.sum_congr rfl fun t ht => ?_
          exact hf_val k (by omega) t (Finset.mem_range.mp ht)
      rw [hpart n (le_refl n)]
      have hsplit : Finset.range n = Finset.range h ∪ insert h (Finset.Ico (h + 1) n) := by
        ext i
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]
        omega
      have hdisj1 : Disjoint (Finset.range h) (insert h (Finset.Ico (h + 1) n)) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        rw [Finset.mem_range] at h1
        simp only [Finset.mem_insert, Finset.mem_Ico] at h2
        omega
      have hnot : h ∉ Finset.Ico (h + 1) n := by simp
      rw [hsplit, Finset.sum_union hdisj1, Finset.sum_insert hnot]
      have h1 : (∑ i ∈ Finset.range h, Cfun q (lstar i)) = (h : ℚ) * Cfun q (d + c) := by
        have hc : (∑ i ∈ Finset.range h, Cfun q (lstar i)) = ∑ _ ∈ Finset.range h, Cfun q (d + c) :=
          Finset.sum_congr rfl fun i hi => by
            have hi' : i < h := Finset.mem_range.mp hi
            dsimp only [lstar]; simp [hi']
        rw [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h2 : Cfun q (lstar h) = Cfun q (d + b) := by dsimp only [lstar]; simp
      have h3 : (∑ i ∈ Finset.Ico (h + 1) n, Cfun q (lstar i)) = ((n - h - 1 : ℕ) : ℚ) * Cfun q d := by
        have hc : (∑ i ∈ Finset.Ico (h + 1) n, Cfun q (lstar i)) =
            ∑ _ ∈ Finset.Ico (h + 1) n, Cfun q d :=
          Finset.sum_congr rfl fun i hi => by
            have hi' := Finset.mem_Ico.mp hi
            have h1' : ¬ i < h := by omega
            have h2' : ¬ i = h := by omega
            dsimp only [lstar]; simp [h1', h2']
        rw [hc, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have : n - (h + 1) = n - h - 1 := by omega
        rw [this]
      rw [h1, h2, h3]
      simp only [hC_eq]
      ring
  · rintro s ⟨p, f, ⟨hp0, hpn, hp_step, hf_ge1, hf_lip⟩, rfl⟩
    have hstep_fwd : ∀ (u k : ℕ), u + k ≤ L → q ^ k * f u ≤ f (u + k) := by
      intro u k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := (hf_lip (u + k) (by omega)).1
        have hmul : q * (q ^ k * f u) ≤ q * f (u + k) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hq0)
        calc
          q ^ (k + 1) * f u = q * (q ^ k * f u) := by rw [pow_succ']; ring
          _ ≤ q * f (u + k) := hmul
          _ ≤ f (u + k + 1) := h2
    have hstep_bwd : ∀ (u k : ℕ), u + k ≤ L → q ^ k * f (u + k) ≤ f u := by
      intro u k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := (hf_lip (u + k) (by omega)).2
        have hmul : q ^ k * (q * f (u + k + 1)) ≤ q ^ k * f (u + k) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg (le_of_lt hq0) k)
        calc
          q ^ (k + 1) * f (u + k + 1) = q ^ k * (q * f (u + k + 1)) := by rw [pow_succ]; ring
          _ ≤ q ^ k * f (u + k) := hmul
          _ ≤ f u := h1
    have hp_mono : ∀ i j, i ≤ j → j ≤ n → p i ≤ p j := by
      intro i j hij hjn
      induction j with
      | zero =>
        have hi0 : i = 0 := by omega
        subst hi0; exact le_refl _
      | succ j ih =>
        by_cases heq : i = j + 1
        · subst heq; exact le_refl _
        · have h1 := ih (by omega) (by omega)
          have h2 := (hp_step j (by omega)).1
          omega
    let l : Fin n → ℕ := fun i => p (i.1 + 1) - p i.1
    have hl_bnd : ∀ i : Fin n, d ≤ l i ∧ l i ≤ d + c := by
      intro i
      have hst := hp_step i.1 i.2
      dsimp only [l]
      omega
    have hl_sum : (∑ i : Fin n, l i) = L := by
      have htel : ∀ k ≤ n, (∑ i ∈ Finset.range k, (p (i + 1) - p i)) = p k := by
        intro k
        induction k with
        | zero => intro _; simp [hp0]
        | succ k ih =>
          intro hk
          rw [Finset.sum_range_succ, ih (by omega)]
          have h1 := (hp_step k (by omega)).1
          omega
      rw [Fin.sum_univ_eq_sum_range (fun i => p (i + 1) - p i) n, htel n (le_refl n), hpn]
    have hseg_sum : ∀ k ≤ n, (∑ i ∈ Finset.range k, Cfun q (p (i + 1) - p i)) ≤
        ∑ t ∈ Finset.range (p k), f t := by
      intro k
      induction k with
      | zero =>
        intro _
        simp [hp0]
      | succ k ih =>
        intro hk
        have hstep_k := (hp_step k (by omega)).1
        have hpk1 : p (k + 1) = p k + (p (k + 1) - p k) := by omega
        rw [Finset.sum_range_succ]
        conv_rhs => rw [hpk1, Finset.sum_range_add]
        refine add_le_add (ih (by omega)) ?_
        dsimp only [Cfun]
        refine Finset.sum_le_sum fun t ht => ?_
        rw [Finset.mem_range] at ht
        have hpk1_leL : p (k + 1) ≤ L := by rw [← hpn]; exact hp_mono (k + 1) n (by omega) (le_refl n)
        have h1 : q ^ t ≤ f (p k + t) := by
          have hf1 := hf_ge1 k (by omega)
          have hfwd := hstep_fwd (p k) t (by omega)
          have hqpow : 0 ≤ q ^ t := pow_nonneg (le_of_lt hq0) t
          nlinarith
        have h2 : q ^ ((p (k + 1) - p k) - t) ≤ f (p k + t) := by
          have hf2 := hf_ge1 (k + 1) (by omega)
          have hbwd := hstep_bwd (p k + t) ((p (k + 1) - p k) - t) (by omega)
          have hend : p k + t + ((p (k + 1) - p k) - t) = p (k + 1) := by omega
          rw [hend] at hbwd
          have hqpow : 0 ≤ q ^ ((p (k + 1) - p k) - t) := pow_nonneg (le_of_lt hq0) _
          nlinarith
        by_cases hmin : t ≤ (p (k + 1) - p k) - t
        · rw [min_eq_left hmin]; exact h1
        · rw [min_eq_right (by omega)]; exact h2
    have htot_le : 1 + ∑ i : Fin n, Cfun q (l i) ≤ ∑ t ∈ Finset.range (L + 1), f t := by
      rw [Finset.sum_range_succ, ← hpn]
      have hfn := hf_ge1 n (le_refl n)
      have hseg := hseg_sum n (le_refl n)
      rw [← Fin.sum_univ_eq_sum_range (fun i => Cfun q (p (i + 1) - p i)) n] at hseg
      change 1 + ∑ i : Fin n, Cfun q (p (i.1 + 1) - p i.1) ≤ (∑ t ∈ Finset.range (p n), f t) + f (p n)
      linarith
    have hmin := Cfun_sum_min hh hb hq0 hq1 l hl_bnd hl_sum
    simp only [hC_eq]
    linarith
